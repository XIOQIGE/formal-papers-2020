module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDiagramProjValid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Per-Site Cell Polygon Geometric Validity for Projective Max Power Diagram

Verifies `cellPoly_geom_valid`: for every site `i < R.size`, `buildCellPolyM` runs in
`≤ 3 * |starSlots fplus i| + 6` ticks and produces a simple convex CCW polygon `poly_i` of length
`≥ 3` whose fan triangulation has strictly positive signed area, pairwise-disjoint `OpenTri`s,
strict interior `ellMax` dominance by site `i`, complete coverage of site `i`'s closed `ellMax`
cell in `OpenTri Δ₁`, and full inclusion of every coplanar dual component incident to `i`.

## Main results
* `cellPoly_geom_valid`: per-site geometric validity and runtime bound of `buildCellPolyM`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: List, fan-triangle & cell-polygon geometry helpers -/

private theorem list_append_getElem! (ps suf : List ℕ) (s : ℕ) (hs : s < (ps ++ suf).length) :
    (ps ++ suf)[s]! = if s < ps.length then ps[s]! else suf[s - ps.length]! := by
  rw [getElem!_pos (ps ++ suf) s hs]
  split_ifs with hlt
  · rw [List.getElem_append_left hlt, getElem!_pos ps s hlt]
  · rw [List.getElem_append_right (by omega),
      getElem!_pos suf (s - ps.length) (by rw [List.length_append] at hs; omega)]

private theorem openDelta_convex_cl {O P : Point2D} {α : ℝ}
    (hO : O ∈ OpenTri (0, 0) (1, 0) (0, 1)) (hP : P ∈ ClosedTri (0, 0) (1, 0) (0, 1))
    (hα0 : 0 < α) (hα1 : α < 1) :
    ((1 - α) * O.1 + α * P.1, (1 - α) * O.2 + α * P.2) ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
  simp only [openTri_eq, closedTri_eq, Set.mem_ofPred_eq, cross2D_eq] at hO hP ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem collinear_strict_between' {O P Q : Point2D}
    (hOP : O ≠ P) (hPQ : P ≠ Q) (hQO : Q ≠ O) (hcol : cross2D O P Q = 0) :
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ O = ((1 - α) * P.1 + α * Q.1, (1 - α) * P.2 + α * Q.2)) ∨
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ P = ((1 - α) * O.1 + α * Q.1, (1 - α) * O.2 + α * Q.2)) ∨
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ Q = ((1 - α) * O.1 + α * P.1, (1 - α) * O.2 + α * P.2)) := by
  have hdx : P.1 - O.1 ≠ 0 ∨ P.2 - O.2 ≠ 0 := by
    by_contra h; push Not at h; exact hOP (Prod.ext (by linarith) (by linarith))
  have hpar : ∃ t : ℝ, Q.1 = O.1 + t * (P.1 - O.1) ∧ Q.2 = O.2 + t * (P.2 - O.2) := by
    simp only [cross2D_eq] at hcol
    rcases hdx with hx | hy
    · refine ⟨(Q.1 - O.1) / (P.1 - O.1), by field_simp [hx]; ring, ?_⟩
      field_simp [hx]; linarith
    · refine ⟨(Q.2 - O.2) / (P.2 - O.2), ?_, by field_simp [hy]; ring⟩
      field_simp [hy]; linarith
  obtain ⟨t, hqx, hqy⟩ := hpar
  have ht0 : t ≠ 0 := fun h ↦ hQO (Prod.ext (by rw [hqx, h]; ring) (by rw [hqy, h]; ring))
  have ht1 : t ≠ 1 := fun h ↦ hPQ (Prod.ext (by rw [hqx, h]; ring) (by rw [hqy, h]; ring)).symm
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · left
    refine ⟨1 / (1 - t), div_pos one_pos (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith),
      Prod.ext ?_ ?_⟩
    · rw [hqx]; field_simp [(by linarith : 1 - t ≠ 0)]; ring
    · rw [hqy]; field_simp [(by linarith : 1 - t ≠ 0)]; ring
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · right; right; exact ⟨t, ht_pos, ht_lt1, Prod.ext (by linarith) (by linarith)⟩
    · right; left
      refine ⟨1 / t, div_pos one_pos ht_pos, (div_lt_one ht_pos).mpr ht_gt1, Prod.ext ?_ ?_⟩
      · rw [hqx]; field_simp [ht_pos.ne']; ring
      · rw [hqy]; field_simp [ht_pos.ne']; ring

private theorem fanTris_getElem_eq (poly : List ℕ) (i : ℕ) (hi : i < (fanTris poly).length) :
    (fanTris poly)[i] = (poly[0]!, poly[i + 1]!, poly[i + 2]!) := by
  match poly with
  | [] => simp [fanTris_nil] at hi
  | [_] => simp [fanTris_singleton] at hi
  | [_, _] => simp [fanTris_pair] at hi
  | v₀ :: v₁ :: v₂ :: rest =>
    cases i with
    | zero => simp [fanTris_cons3]
    | succ m =>
      have hi' : m < (fanTris (v₀ :: v₂ :: rest)).length := by
        simp only [fanTris_cons3, List.length_cons] at hi; omega
      have ih := fanTris_getElem_eq (v₀ :: v₂ :: rest) m hi'
      simp only [fanTris_cons3, List.getElem_cons_succ, ih, List.getElem!_cons_zero]
      rfl

private theorem fanTris_openTri_disjoint_from_apex (V : Array Point2D) (poly : List ℕ)
    (hconv : ∀ b c, 1 ≤ b → b < c → c < poly.length →
      (0 : ℝ) < cross2D V[poly[0]!]! V[poly[b]!]! V[poly[c]!]!) :
    ∀ i₁ i₂ (h1 : i₁ < (fanTris poly).length) (h2 : i₂ < (fanTris poly).length), i₁ ≠ i₂ →
      OpenTri V[(fanTris poly)[i₁].1]! V[(fanTris poly)[i₁].2.1]! V[(fanTris poly)[i₁].2.2]! ∩
      OpenTri V[(fanTris poly)[i₂].1]! V[(fanTris poly)[i₂].2.1]! V[(fanTris poly)[i₂].2.2]! =
        ∅ := by
  have hlt_case : ∀ a b, 1 ≤ a → a < b → b + 1 < poly.length →
      OpenTri V[poly[0]!]! V[poly[a]!]! V[poly[a + 1]!]! ∩
        OpenTri V[poly[0]!]! V[poly[b]!]! V[poly[b + 1]!]! = ∅ := by
    intro a b ha hab hbl
    ext X; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have hneg : cross2D V[poly[0]!]! V[poly[a + 1]!]! X < 0 := by
      have := h1.2.2; rw [cross2D_swap12] at this; linarith
    set P₀ := V[poly[0]!]!; set Pm := V[poly[a + 1]!]!
    set Pb := V[poly[b]!]!; set Pc := V[poly[b + 1]!]!
    have hD : (0 : ℝ) < cross2D P₀ Pb Pc := hconv b (b + 1) (by omega) (by omega) hbl
    have hgb : (0 : ℝ) ≤ cross2D P₀ Pm Pb := by
      rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with heq | hlt
      · have hpm : Pm = Pb := by dsimp only [Pm, Pb]; rw [heq]
        rw [hpm]; simp only [cross2D_eq]; linarith
      · exact (hconv (a + 1) b (by omega) hlt (by omega)).le
    have hgc : (0 : ℝ) < cross2D P₀ Pm Pc := hconv (a + 1) (b + 1) (by omega) (by omega) hbl
    have hsum := cross2D_sum_eq P₀ Pb Pc X
    obtain ⟨hx, hy⟩ := barycentric_coords_eq P₀ Pb Pc X
    have hid : cross2D P₀ Pb Pc * cross2D P₀ Pm X =
        cross2D Pb Pc X * cross2D P₀ Pm P₀ + cross2D Pc P₀ X * cross2D P₀ Pm Pb +
        cross2D P₀ Pb X * cross2D P₀ Pm Pc := by
      have haff : ∀ Q : Point2D, cross2D P₀ Pm Q =
          (-(Pm.2 - P₀.2)) * Q.1 + (Pm.1 - P₀.1) * Q.2 +
          ((Pm.2 - P₀.2) * P₀.1 - (Pm.1 - P₀.1) * P₀.2) := fun Q ↦ by simp only [cross2D_eq]; ring
      rw [haff X, haff P₀, haff Pb, haff Pc]
      linear_combination (Pm.2 - P₀.2) * hx - (Pm.1 - P₀.1) * hy -
        ((Pm.2 - P₀.2) * P₀.1 - (Pm.1 - P₀.1) * P₀.2) * hsum
    have h0 : cross2D P₀ Pm P₀ = 0 := by simp [cross2D_eq]
    rw [h0, mul_zero, zero_add] at hid
    have hpos : 0 < cross2D P₀ Pb Pc * cross2D P₀ Pm X := by
      rw [hid]
      have t1 : 0 ≤ cross2D Pc P₀ X * cross2D P₀ Pm Pb := mul_nonneg h2.2.2.le hgb
      have t2 : 0 < cross2D P₀ Pb X * cross2D P₀ Pm Pc := mul_pos h2.1 hgc
      linarith
    nlinarith
  intro i₁ i₂ h1 h2 hne
  rw [fanTris_getElem_eq poly i₁ h1, fanTris_getElem_eq poly i₂ h2]
  have hlen : (fanTris poly).length = poly.length - 2 := fanTris_length poly
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt_case (i₁ + 1) (i₂ + 1) (by omega) (by omega) (by omega)
  · rw [Set.inter_comm]; exact hlt_case (i₂ + 1) (i₁ + 1) (by omega) (by omega) (by omega)

/-- Common post-processor converting polygon vertex/edge validity into all `fanTris` geometric
guarantees (strict positivity, strict `ellMax` dominance, `OpenTri` disjointness, `ClosedTri`
coverage). -/
private theorem cellPoly_finish {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {V : Array Point2D} {A_top B_top : ℝ}
    (hinj_V : ∀ u < V.size, ∀ v < V.size, V[u]! = V[v]! → u = v)
    {i : ℕ} {poly : List ℕ} (hi : i < R.size) (hlen : 3 ≤ poly.length) (hnd : poly.Nodup)
    (hv_ok : ∀ v ∈ poly, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
      ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]!)
    (hint_dv : ∀ v ∈ poly, V[v]! ∈ OpenTri (0, 0) (1, 0) (0, 1) →
      ∃ f < fplus.size, projDenom A_top B_top (triDualVert R fplus[f]!) ≠ 0 ∧
        V[v]! = projQ A_top B_top (triDualVert R fplus[f]!) ∧
        diagramFn R[i]! (triDualVert R fplus[f]!) =
          diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!))
    (h0_open : V[poly[0]!]! ∈ OpenTri (0, 0) (1, 0) (0, 1))
    (hedges : ∀ r (_hr : r < poly.length),
      IsValidCellEdge R A_top B_top i V[poly[r]!]! V[poly[(r + 1) % poly.length]!]!) :
    (∀ t ∈ fanTris poly,
      t.1 ∈ poly ∧ t.2.1 ∈ poly ∧ t.2.2 ∈ poly ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      0 < cross2D V[t.1]! V[t.2.1]! V[t.2.2]! ∧
      ∀ m < R.size, m ≠ i → ∀ X ∈ OpenTri V[t.1]! V[t.2.1]! V[t.2.2]!,
        ellMax A_top B_top R[m]! X < ellMax A_top B_top R[i]! X) ∧
    (∀ i₁ i₂ (h1 : i₁ < (fanTris poly).length) (h2 : i₂ < (fanTris poly).length), i₁ ≠ i₂ →
      OpenTri V[(fanTris poly)[i₁].1]! V[(fanTris poly)[i₁].2.1]! V[(fanTris poly)[i₁].2.2]! ∩
      OpenTri V[(fanTris poly)[i₂].1]! V[(fanTris poly)[i₂].2.1]! V[(fanTris poly)[i₂].2.2]! =
        ∅) ∧
    (∀ X ∈ OpenTri (0, 0) (1, 0) (0, 1),
      (∀ m < R.size, ellMax A_top B_top R[m]! X ≤ ellMax A_top B_top R[i]! X) →
      ∃ t ∈ fanTris poly, X ∈ ClosedTri V[t.1]! V[t.2.1]! V[t.2.2]!) := by
  set pts := poly.map (fun v ↦ V[v]!)
  have hpts_len : pts.length = poly.length := List.length_map _
  have hpts_nd : pts.Nodup :=
    List.Nodup.map_on (fun a ha b hb h ↦ hinj_V a (hv_ok a ha).1 b (hv_ok b hb).1 h) hnd
  have hmem_p : ∀ r, r < poly.length → poly[r]! ∈ poly := fun r hr ↦ by
    rw [getElem!_pos poly r hr]; exact List.getElem_mem _
  have hfan_pos_bang : ∀ r, 1 ≤ r → r + 1 < poly.length →
      (0 : ℝ) < cross2D V[poly[0]!]! V[poly[r]!]! V[poly[r + 1]!]! := by
    have hpos := cellPoly_fanTris_pos hHull hf_in hf_pos (A := A_top) (B := B_top) (i := i)
      (pts := pts) (by omega) hpts_nd
      (fun P hP ↦ by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hP; exact (hv_ok v hv).2.1)
      (fun P hP ↦ by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hP; exact (hv_ok v hv).2.2)
      (fun P hP hPo ↦ by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hP; exact hint_dv v hv hPo)
      (by simpa [pts, getElem!_pos poly 0 (by omega)] using h0_open)
      (fun r hr ↦ by
        have hr' : r < poly.length := by omega
        have h1 := hedges r hr'
        rw [getElem!_pos poly r hr',
          getElem!_pos poly ((r + 1) % poly.length) (Nat.mod_lt _ (by omega))] at h1
        simpa [pts, hpts_len] using h1)
    intro r hr1 hr2
    have hp := hpos r hr1 (by omega)
    simp only [pts, List.getElem_map] at hp
    rw [getElem!_pos poly 0 (by omega), getElem!_pos poly r (by omega),
      getElem!_pos poly (r + 1) hr2]
    exact hp
  -- All rays `P₀ → P_s` (`2 ≤ s < len`) lie strictly on the CCW side of `P₀ → P₁`:
  have hray_pos : ∀ s, 2 ≤ s → s < poly.length →
      (0 : ℝ) < cross2D V[poly[0]!]! V[poly[1]!]! V[poly[s]!]! := by
    intro s hs2 hsl
    have hm0 := hmem_p 0 (by omega); have hm1 := hmem_p 1 (by omega); have hms := hmem_p s hsl
    have h01 : V[poly[0]!]! ≠ V[poly[1]!]! := fun h ↦ by
      have heq := hinj_V _ (hv_ok _ hm0).1 _ (hv_ok _ hm1).1 h
      rw [getElem!_pos poly 0 (by omega), getElem!_pos poly 1 (by omega)] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
    have h1s : V[poly[1]!]! ≠ V[poly[s]!]! := fun h ↦ by
      have heq := hinj_V _ (hv_ok _ hm1).1 _ (hv_ok _ hms).1 h
      rw [getElem!_pos poly 1 (by omega), getElem!_pos poly s hsl] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
    have hs0 : V[poly[s]!]! ≠ V[poly[0]!]! := fun h ↦ by
      have heq := hinj_V _ (hv_ok _ hms).1 _ (hv_ok _ hm0).1 h
      rw [getElem!_pos poly s hsl, getElem!_pos poly 0 (by omega)] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
    have hnn : (0 : ℝ) ≤ cross2D V[poly[0]!]! V[poly[1]!]! V[poly[s]!]! := by
      have he0 := hedges 0 (by omega)
      have hmod : (0 + 1) % poly.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at he0
      exact he0.2.1 _ (hv_ok _ hms).2.1 (hv_ok _ hms).2.2
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso
      rcases collinear_strict_between' h01 h1s hs0 heq.symm with
        ⟨α, hα0, hα1, hO⟩ | ⟨α, hα0, hα1, hP⟩ | ⟨α, hα0, hα1, hQ⟩
      · obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv _ hm0 h0_open
        rw [hfeq] at hO
        exact h1s (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
          (hv_ok _ hm1).2.2 (hv_ok _ hms).2.2 hO)
      · have h1_open : V[poly[1]!]! ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
          rw [hP]; exact openDelta_convex_cl h0_open (hv_ok _ hms).2.1 hα0 hα1
        obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv _ hm1 h1_open
        rw [hfeq] at hP
        exact hs0.symm (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
          (hv_ok _ hm0).2.2 (hv_ok _ hms).2.2 hP)
      · have hs_open : V[poly[s]!]! ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
          rw [hQ]; exact openDelta_convex_cl h0_open (hv_ok _ hm1).2.1 hα0 hα1
        obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv _ hms hs_open
        rw [hfeq] at hQ
        exact h01 (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
          (hv_ok _ hm0).2.2 (hv_ok _ hm1).2.2 hQ)
  -- Plücker transitivity in the half-plane `{cross2D O P₁ · > 0}` gives `0 < cross2D O P_b P_c`:
  have hconv_apex : ∀ b c, 1 ≤ b → b < c → c < poly.length →
      (0 : ℝ) < cross2D V[poly[0]!]! V[poly[b]!]! V[poly[c]!]! := by
    intro b c hb hbc hcl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ c by omega)
    have hstep : ∀ d, b + 1 + d < poly.length →
        (0 : ℝ) < cross2D V[poly[0]!]! V[poly[b]!]! V[poly[b + 1 + d]!]! := by
      intro d; induction d with
      | zero => intro hd; simp only [Nat.add_zero] at hd ⊢; exact hfan_pos_bang b hb hd
      | succ d ih =>
        intro hd
        by_cases hb1 : b = 1
        · subst hb1; exact hray_pos _ (by omega) hd
        · have hprev := ih (by omega)
          have hnxt := hfan_pos_bang (b + 1 + d) (by omega) (by omega)
          have h1b := hray_pos b (by omega) (by omega)
          have h1m := hray_pos (b + 1 + d) (by omega) (by omega)
          have h1c := hray_pos (b + 1 + (d + 1)) (by omega) hd
          rw [show b + 1 + d + 1 = b + 1 + (d + 1) by omega] at hnxt
          have hplucker :
              cross2D V[poly[0]!]! V[poly[1]!]! V[poly[b + 1 + d]!]! *
                cross2D V[poly[0]!]! V[poly[b]!]! V[poly[b + 1 + (d + 1)]!]! =
              cross2D V[poly[0]!]! V[poly[1]!]! V[poly[b]!]! *
                cross2D V[poly[0]!]! V[poly[b + 1 + d]!]! V[poly[b + 1 + (d + 1)]!]! +
              cross2D V[poly[0]!]! V[poly[1]!]! V[poly[b + 1 + (d + 1)]!]! *
                cross2D V[poly[0]!]! V[poly[b]!]! V[poly[b + 1 + d]!]! := by
            simp only [cross2D_eq]; ring
          nlinarith [mul_pos h1b hnxt, mul_pos h1c hprev]
    exact hstep d hcl
  refine ⟨?_, fanTris_openTri_disjoint_from_apex V poly hconv_apex, ?_⟩
  · intro t ht
    rw [fanTris_mem_iff] at ht
    obtain ⟨r, hr1, hr2, rfl⟩ := ht
    have hm0 := hmem_p 0 (by omega); have hmr := hmem_p r (by omega)
    have hmr1 := hmem_p (r + 1) hr2
    have hpos_t := hfan_pos_bang r hr1 hr2
    have hne0r : poly[0]! ≠ poly[r]! := by
      rw [getElem!_pos poly 0 (by omega), getElem!_pos poly r (by omega)]
      intro h; have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    have hnerr1 : poly[r]! ≠ poly[r + 1]! := by
      rw [getElem!_pos poly r (by omega), getElem!_pos poly (r + 1) hr2]
      intro h; have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    have hner10 : poly[r + 1]! ≠ poly[0]! := by
      rw [getElem!_pos poly (r + 1) hr2, getElem!_pos poly 0 (by omega)]
      intro h; have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    refine ⟨hm0, hmr, hmr1, hne0r, hnerr1, hner10, hpos_t, fun m hm hmi X hX ↦ ?_⟩
    exact ellMax_strict_on_openTri (isMaximalChain_hx_inj hHull.2.1 i m hi hm hmi.symm)
      hpos_t ((hv_ok _ hm0).2.2 m hm) ((hv_ok _ hmr).2.2 m hm) ((hv_ok _ hmr1).2.2 m hm) hX
  · intro X hX hoptX
    have hXcl : X ∈ ClosedTri (0, 0) (1, 0) (0, 1) := ⟨hX.1.le, hX.2.1.le, hX.2.2.le⟩
    exact fanTris_closedTri_cover V poly X hlen (fun r hr ↦ (hedges r hr).2.1 X hXcl hoptX)

/-- Unified validator for any boundary cell `poly = ps ++ suf` (`ps` interior dual vertices
`≥ compOff`, `suf` boundary vertices `< compOff`). -/
private theorem cellPoly_append_valid {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {V : Array Point2D} {A_top B_top : ℝ} {compOff i : ℕ}
    (hinj_V : ∀ u < V.size, ∀ v < V.size, V[u]! = V[v]! → u = v)
    (hi : i < R.size) {ps suf : List ℕ}
    (hps_pos : 0 < ps.length) (hsuf_pos : 0 < suf.length)
    (hlen3 : 3 ≤ ps.length + suf.length)
    (hps_nd : ps.Nodup) (hsuf_nd : suf.Nodup)
    (hps_ge : ∀ v ∈ ps, compOff ≤ v) (hsuf_lt : ∀ v ∈ suf, v < compOff)
    (hps_ok : ∀ v ∈ ps, v < V.size ∧ V[v]! ∈ OpenTri (0, 0) (1, 0) (0, 1) ∧
      V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
      (∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]!) ∧
      ∃ f < fplus.size, projDenom A_top B_top (triDualVert R fplus[f]!) ≠ 0 ∧
        V[v]! = projQ A_top B_top (triDualVert R fplus[f]!) ∧
        diagramFn R[i]! (triDualVert R fplus[f]!) =
          diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!))
    (hsuf_ok : ∀ v ∈ suf, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
      V[v]! ∉ OpenTri (0, 0) (1, 0) (0, 1) ∧
      ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]!)
    (hps_edges : ∀ r, r + 1 < ps.length →
      IsValidCellEdge R A_top B_top i V[ps[r]!]! V[ps[r + 1]!]!)
    (hin_ray : IsValidCellEdge R A_top B_top i V[ps[ps.length - 1]!]! V[suf[0]!]!)
    (hsuf_edges : ∀ s, s + 1 < suf.length →
      IsValidCellEdge R A_top B_top i V[suf[s]!]! V[suf[s + 1]!]!)
    (hout_ray : IsValidCellEdge R A_top B_top i V[suf[suf.length - 1]!]! V[ps[0]!]!) :
    let poly := ps ++ suf
    3 ≤ poly.length ∧ poly.Nodup ∧
    (∀ v ∈ poly, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
      ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]!) ∧
    (∀ t ∈ fanTris poly,
      t.1 ∈ poly ∧ t.2.1 ∈ poly ∧ t.2.2 ∈ poly ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      0 < cross2D V[t.1]! V[t.2.1]! V[t.2.2]! ∧
      ∀ m < R.size, m ≠ i → ∀ X ∈ OpenTri V[t.1]! V[t.2.1]! V[t.2.2]!,
        ellMax A_top B_top R[m]! X < ellMax A_top B_top R[i]! X) ∧
    (∀ i₁ i₂ (h1 : i₁ < (fanTris poly).length) (h2 : i₂ < (fanTris poly).length), i₁ ≠ i₂ →
      OpenTri V[(fanTris poly)[i₁].1]! V[(fanTris poly)[i₁].2.1]! V[(fanTris poly)[i₁].2.2]! ∩
      OpenTri V[(fanTris poly)[i₂].1]! V[(fanTris poly)[i₂].2.1]! V[(fanTris poly)[i₂].2.2]! =
        ∅) ∧
    (∀ X ∈ OpenTri (0, 0) (1, 0) (0, 1),
      (∀ m < R.size, ellMax A_top B_top R[m]! X ≤ ellMax A_top B_top R[i]! X) →
      ∃ t ∈ fanTris poly, X ∈ ClosedTri V[t.1]! V[t.2.1]! V[t.2.2]!) ∧
    (∀ r < poly.length,
      IsValidCellEdge R A_top B_top i V[poly[r]!]! V[poly[(r + 1) % poly.length]!]!) := by
  dsimp only
  set poly := ps ++ suf
  have hplen : poly.length = ps.length + suf.length := List.length_append
  have hlen' : 3 ≤ poly.length := by omega
  have hnd : poly.Nodup := by
    rw [List.nodup_append]
    exact ⟨hps_nd, hsuf_nd, fun a ha b hb h ↦ by
      have := hps_ge a ha; have := hsuf_lt b hb; omega⟩
  have hv_ok : ∀ v ∈ poly, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
      ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]! := by
    intro v hv; rcases List.mem_append.mp hv with h | h
    · have hp := hps_ok v h; exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1⟩
    · have hs := hsuf_ok v h; exact ⟨hs.1, hs.2.1, hs.2.2.2⟩
  have hint_dv : ∀ v ∈ poly, V[v]! ∈ OpenTri (0, 0) (1, 0) (0, 1) →
      ∃ f < fplus.size, projDenom A_top B_top (triDualVert R fplus[f]!) ≠ 0 ∧
        V[v]! = projQ A_top B_top (triDualVert R fplus[f]!) ∧
        diagramFn R[i]! (triDualVert R fplus[f]!) =
          diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) := by
    intro v hv hvo; rcases List.mem_append.mp hv with h | h
    · exact (hps_ok v h).2.2.2.2
    · exact ((hsuf_ok v h).2.2.1 hvo).elim
  have h0_open : V[poly[0]!]! ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
    rw [list_append_getElem! ps suf 0 (by rw [List.length_append]; omega)]
    simp only [hps_pos, ↓reduceIte]
    exact (hps_ok ps[0]! (by rw [getElem!_pos ps 0 hps_pos]; exact List.getElem_mem _)).2.1
  have hedges : ∀ r (_hr : r < poly.length),
      IsValidCellEdge R A_top B_top i V[poly[r]!]! V[poly[(r + 1) % poly.length]!]! := by
    intro r hr
    rw [list_append_getElem! ps suf r hr,
      list_append_getElem! ps suf ((r + 1) % poly.length) (Nat.mod_lt _ (by omega))]
    by_cases h1 : r + 1 < ps.length
    · rw [Nat.mod_eq_of_lt (by omega)]; simp only [show r < ps.length by omega, h1, ↓reduceIte]
      exact hps_edges r h1
    · by_cases h2 : r + 1 = ps.length
      · rw [Nat.mod_eq_of_lt (by omega), h2]
        simp only [show r < ps.length by omega, lt_self_iff_false, ↓reduceIte, Nat.sub_self]
        rw [show r = ps.length - 1 by omega]
        exact hin_ray
      · by_cases h3 : r + 1 < poly.length
        · rw [Nat.mod_eq_of_lt h3]
          simp only [show ¬(r < ps.length) by omega, show ¬(r + 1 < ps.length) by omega, ↓reduceIte,
            show r + 1 - ps.length = (r - ps.length) + 1 by omega]
          exact hsuf_edges (r - ps.length) (by omega)
        · rw [show r + 1 = poly.length by omega, Nat.mod_self]
          simp only [show ¬(r < ps.length) by omega, hps_pos, ↓reduceIte,
            show r - ps.length = suf.length - 1 by omega]
          exact hout_ray
  have hfin := cellPoly_finish hHull hf_in hf_pos hinj_V hi hlen' hnd hv_ok hint_dv h0_open hedges
  exact ⟨hlen', hnd, hv_ok, hfin.1, hfin.2.1, hfin.2.2, hedges⟩

/-! ### Section 2: Per-site cell polygon geometric specification `cellPoly_geom_valid` -/

/-- **Per-Site Cell Polygon Geometric Specification**: for every site `i < R.size`, `poly_i`
satisfies all `cellPoly_fanTris_pos` hypotheses, giving strict CCW positivity, `OpenTri`
disjointness within the cell, strict `ellMax` dominance on every fan `OpenTri`, exact coverage of
every `X ∈ OpenTri Δ₁` maximized by `i`, component membership, and `≤ 3 * |starSlots i| + 6`
build ticks. -/
theorem cellPoly_geom_valid {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    let compOff := 6 + hc.upper.size + hyp.1.size
    let bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
    ∀ i < R.size,
      let res := buildCellPolyM R.size fplus.size compOff twins cc.compId hc.anyFace bt.1 bt.2 i
      let poly := res.ret
      res.time ≤ 3 * (starSlots fplus i).card + 6 ∧
      3 ≤ poly.length ∧
      poly.Nodup ∧
      (∀ v ∈ poly, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
        ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]!) ∧
      (∀ t ∈ fanTris poly,
        t.1 ∈ poly ∧ t.2.1 ∈ poly ∧ t.2.2 ∈ poly ∧
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
        0 < cross2D V[t.1]! V[t.2.1]! V[t.2.2]! ∧
        ∀ m < R.size, m ≠ i → ∀ X ∈ OpenTri V[t.1]! V[t.2.1]! V[t.2.2]!,
          ellMax A_top B_top R[m]! X < ellMax A_top B_top R[i]! X) ∧
      (∀ i₁ i₂ (h1 : i₁ < (fanTris poly).length) (h2 : i₂ < (fanTris poly).length), i₁ ≠ i₂ →
        OpenTri V[(fanTris poly)[i₁].1]! V[(fanTris poly)[i₁].2.1]! V[(fanTris poly)[i₁].2.2]! ∩
        OpenTri V[(fanTris poly)[i₂].1]! V[(fanTris poly)[i₂].2.1]! V[(fanTris poly)[i₂].2.2]! =
          ∅) ∧
      (∀ X ∈ OpenTri (0, 0) (1, 0) (0, 1),
        (∀ m < R.size, ellMax A_top B_top R[m]! X ≤ ellMax A_top B_top R[i]! X) →
        ∃ t ∈ fanTris poly, X ∈ ClosedTri V[t.1]! V[t.2.1]! V[t.2.2]!) ∧
      (∀ c < cc.compVerts.size,
        (∃ p ∈ starSlots fplus i, cc.compId[p.1.1]! = c) → compOff + c ∈ poly) ∧
      (∀ r < poly.length,
        IsValidCellEdge R A_top B_top i V[poly[r]!]! V[poly[(r + 1) % poly.length]!]!) := by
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
  have hcc := buildCoplanarCompsM_spec R fplus twins hf_pos htw_fwd htw_symm
  have hhc := extractHullChainsM_spec hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt_val := hullChains_bdy_tables_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hPV := projVerts_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  dsimp only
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
  have hbt := buildBdyTablesM_spec (k := R.size) (upper := hc.upper) (lower := hc.lower)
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
  set bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
  have hk3 : 3 ≤ R.size := hHull.1
  have hp_pos : 0 < p := hhc.2.1
  have hq'_pos : 0 < q' := hD.2.2.1
  -- Component vertex properties for any `compOff + c` incident to `i`:
  have hcomp_props : ∀ (i c : ℕ), i < R.size →
      (∃ sl ∈ starSlots fplus i, cc.compId[sl.1.1]! = c) →
      compOff + c < V.size ∧
      V[compOff + c]! ∈ OpenTri (0, 0) (1, 0) (0, 1) ∧
      V[compOff + c]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
      (∀ m < R.size, ellMax A_top B_top R[m]! V[compOff + c]! ≤
        ellMax A_top B_top R[i]! V[compOff + c]!) ∧
      ∃ f < fplus.size, projDenom A_top B_top (triDualVert R fplus[f]!) ≠ 0 ∧
        V[compOff + c]! = projQ A_top B_top (triDualVert R fplus[f]!) ∧
        diagramFn R[i]! (triDualVert R fplus[f]!) =
          diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) := by
    intro i c _ ⟨sl, hsl, hcid⟩
    have hf := sl.1.2; have he := sl.2.2
    have hsi : (triEdge fplus[sl.1.1]! sl.2.1).1 = i := (Finset.mem_filter.mp hsl).2
    have hcf := hcc.2.2.2.1 sl.1.1 hf; rw [hcid] at hcf
    have hVc : V[compOff + c]! = projQ A_top B_top (triDualVert R fplus[sl.1.1]!) := by
      rw [hV.2.2.2.2.2.2.2.2.2.2 c hcf.1, hcf.2]
    have hqA : (triDualVert R fplus[sl.1.1]!).1 < A_top + 1 := by
      rw [← hcf.2]; exact hA.2.2.1 c hcf.1
    have hqB : (triDualVert R fplus[sl.1.1]!).2 < B_top + 1 := by
      rw [← hcf.2]; exact hB.2.2 c hcf.1
    have hopen := projQ_mem_openDelta_lt hqA hqB
    have hd := projDenom_pos hqA hqB.le
    have heq_f := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos sl.1.1 hf))
    change diagramFn R[fplus[sl.1.1]!.2.1]! (triDualVert R fplus[sl.1.1]!) =
      diagramFn R[fplus[sl.1.1]!.1]! (triDualVert R fplus[sl.1.1]!) ∧
      diagramFn R[fplus[sl.1.1]!.2.2]! (triDualVert R fplus[sl.1.1]!) =
      diagramFn R[fplus[sl.1.1]!.1]! (triDualVert R fplus[sl.1.1]!) at heq_f
    have htie_i : diagramFn R[i]! (triDualVert R fplus[sl.1.1]!) =
        diagramFn R[fplus[sl.1.1]!.1]! (triDualVert R fplus[sl.1.1]!) := by
      rcases (show sl.2.1 = 0 ∨ sl.2.1 = 1 ∨ sl.2.1 = 2 by omega) with h | h | h
      · rw [h] at hsi; simp only [triEdge_eq] at hsi; rw [← hsi]
      · rw [h] at hsi; simp only [triEdge_eq] at hsi; rw [← hsi]; exact heq_f.1
      · rw [h] at hsi; simp only [triEdge_eq] at hsi; rw [← hsi]; exact heq_f.2
    refine ⟨by rw [hV.2.1]; omega, by rw [hVc]; exact hopen,
      by rw [hVc]; exact ⟨hopen.1.le, hopen.2.1.le, hopen.2.2.le⟩,
      by rw [hVc]; exact ellMax_dualVert_opt hHull hf_in hf_pos hf he hsi hqA hqB,
      sl.1.1, hf, hd.ne', hVc, htie_i⟩
  -- Every boundary/outer vertex `v < compOff` lies outside `OpenTri Δ₁`:
  have hnot_open_lt : ∀ v < compOff, V[v]! ∉ OpenTri (0, 0) (1, 0) (0, 1) := by
    intro v hv ho
    have hx0 : 0 < (V[v]!).1 := by have := ho.2.2; simp only [cross2D_eq] at this; linarith
    have hy0 : 0 < (V[v]!).2 := by have := ho.1; simp only [cross2D_eq] at this; linarith
    have hxy : (V[v]!).1 + (V[v]!).2 < 1 := by
      have := ho.2.1; simp only [cross2D_eq] at this; linarith
    by_cases h6 : v < 6
    · rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hV.2.2.1] at hx0; norm_num at hx0
      · rw [hV.2.2.2.1] at hy0; norm_num at hy0
      · rw [hV.2.2.2.2.1] at hx0; norm_num at hx0
      · rw [hV.2.2.2.2.2.1] at hx0; norm_num at hx0
      · rw [hV.2.2.2.2.2.2.1] at hy0; norm_num at hy0
      · rw [hV.2.2.2.2.2.2.2.1] at hx0; norm_num at hx0
    · by_cases hB' : v < 6 + p
      · have heq : 6 + (v - 6) = v := by omega
        have ha : upperHitA R[hc.upper[v - 6]!.u]! R[hc.upper[v - 6]!.v]! B_top < A_top + 1 := by
          have h1 := hA.2.2.2 (v - 6) (by rw [hH.2.1]; omega)
          rwa [hH.2.2 (v - 6) (by omega)] at h1
        have hy : (V[v]!).2 = 0 := by
          rw [← heq, hV.2.2.2.2.2.2.2.2.1 (v - 6) (by omega)]
          exact (upperBdyPt_coords (B := B_top) ha).1
        linarith
      · have heq : 6 + p + (v - (6 + p)) = v := by omega
        have hs : (V[v]!).1 + (V[v]!).2 = 1 := by
          rw [← heq, hV.2.2.2.2.2.2.2.2.2.1 (v - (6 + p)) (by omega)]
          exact (hD.2.2.2.2.2.2.2.2.2.2 (v - (6 + p)) (by omega)).2.2
        linarith
  -- Direct `V[6 + j]` and `V[6 + p + m]` coordinate/monotonicity helpers:
  have hB_y0 : ∀ j < p, (V[6 + j]!).2 = 0 := fun j hj ↦ by
    have ha : upperHitA R[hc.upper[j]!.u]! R[hc.upper[j]!.v]! B_top < A_top + 1 := by
      have h1 := hA.2.2.2 j (by rw [hH.2.1]; exact hj); rwa [hH.2.2 j hj] at h1
    rw [hV.2.2.2.2.2.2.2.2.1 j hj]; exact (upperBdyPt_coords (B := B_top) ha).1
  have hB_x01 : ∀ j < p, 0 < (V[6 + j]!).1 ∧ (V[6 + j]!).1 < 1 := fun j hj ↦ by
    have ha : upperHitA R[hc.upper[j]!.u]! R[hc.upper[j]!.v]! B_top < A_top + 1 := by
      have h1 := hA.2.2.2 j (by rw [hH.2.1]; exact hj); rwa [hH.2.2 j hj] at h1
    rw [hV.2.2.2.2.2.2.2.2.1 j hj]
    exact ⟨(upperBdyPt_coords (B := B_top) ha).2.1, (upperBdyPt_coords (B := B_top) ha).2.2.1⟩
  have hH_sum1 : ∀ m < q', (V[6 + p + m]!).1 + (V[6 + p + m]!).2 = 1 := fun m hm ↦ by
    rw [hV.2.2.2.2.2.2.2.2.2.1 m hm]; exact (hD.2.2.2.2.2.2.2.2.2.2 m hm).2.2
  have hH_x01 : ∀ m < q', 0 < (V[6 + p + m]!).1 ∧ (V[6 + p + m]!).1 < 1 := fun m hm ↦ by
    rw [hV.2.2.2.2.2.2.2.2.2.1 m hm]
    exact ⟨(hD.2.2.2.2.2.2.2.2.2.2 m hm).1, (hD.2.2.2.2.2.2.2.2.2.2 m hm).2.1⟩
  -- Component-step edges from `walkCellCompsM` are valid bisector edges:
  have hstep_valid : ∀ (i c₁ c₂ f e f' e' : ℕ),
      f < fplus.size → e < 3 → (triEdge fplus[f]! e).1 = i →
      starStep twins f e = some (f', e') →
      c₁ ≠ c₂ → cc.compId[f]! = c₁ → cc.compId[f']! = c₂ →
      IsValidCellEdge R A_top B_top i V[compOff + c₁]! V[compOff + c₂]! := by
    intro i c₁ c₂ f e f' e' hf he hsi hst hne hc1 hc2
    have h1' := htw_fwd f hf ((e + 2) % 3) (by omega) f' e' hst
    have hcf := hcc.2.2.2.1 f hf; rw [hc1] at hcf
    have hcf' := hcc.2.2.2.1 f' h1'.1; rw [hc2] at hcf'
    have hq1A : (triDualVert R fplus[f]!).1 < A_top + 1 := by rw [← hcf.2]; exact hA.2.2.1 c₁ hcf.1
    have hq1B : (triDualVert R fplus[f]!).2 < B_top + 1 := by rw [← hcf.2]; exact hB.2.2 c₁ hcf.1
    have hq2A : (triDualVert R fplus[f']!).1 < A_top + 1 := by
      rw [← hcf'.2]; exact hA.2.2.1 c₂ hcf'.1
    have hq2B : (triDualVert R fplus[f']!).2 < B_top + 1 := by
      rw [← hcf'.2]; exact hB.2.2 c₂ hcf'.1
    have hne_q : triDualVert R fplus[f']! ≠ triDualVert R fplus[f]! := by
      intro hq; rw [← hcf.2, ← hcf'.2] at hq
      exact hne
        (compVerts_injective hHull hf_in hf_pos hf_mem hf_nodup htw c₂ hcf'.1 c₁ hcf.1 hq).symm
    rw [hV.2.2.2.2.2.2.2.2.2.2 c₁ hcf.1, hcf.2, hV.2.2.2.2.2.2.2.2.2.2 c₂ hcf'.1, hcf'.2]
    exact validCellEdge_bisector hHull hf_in hf_pos htw_fwd hf he hsi hst hne_q
      hq1A hq1B hq2A hq2B
  -- Per-site dispatch:
  intro i hi
  change let res := buildCellPolyM R.size fplus.size compOff twins cc.compId hc.anyFace bt.1 bt.2 i
    let poly := res.ret
    res.time ≤ 3 * (starSlots fplus i).card + 6 ∧ 3 ≤ poly.length ∧ poly.Nodup ∧
    (∀ v ∈ poly, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
      ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]!) ∧
    (∀ t ∈ fanTris poly, t.1 ∈ poly ∧ t.2.1 ∈ poly ∧ t.2.2 ∈ poly ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧ 0 < cross2D V[t.1]! V[t.2.1]! V[t.2.2]! ∧
      ∀ m < R.size, m ≠ i → ∀ X ∈ OpenTri V[t.1]! V[t.2.1]! V[t.2.2]!,
        ellMax A_top B_top R[m]! X < ellMax A_top B_top R[i]! X) ∧
    (∀ i₁ i₂ (h1 : i₁ < (fanTris poly).length) (h2 : i₂ < (fanTris poly).length), i₁ ≠ i₂ →
      OpenTri V[(fanTris poly)[i₁].1]! V[(fanTris poly)[i₁].2.1]! V[(fanTris poly)[i₁].2.2]! ∩
      OpenTri V[(fanTris poly)[i₂].1]! V[(fanTris poly)[i₂].2.1]! V[(fanTris poly)[i₂].2.2]! = ∅) ∧
    (∀ X ∈ OpenTri (0, 0) (1, 0) (0, 1),
      (∀ m < R.size, ellMax A_top B_top R[m]! X ≤ ellMax A_top B_top R[i]! X) →
      ∃ t ∈ fanTris poly, X ∈ ClosedTri V[t.1]! V[t.2.1]! V[t.2.2]!) ∧
    (∀ c < cc.compVerts.size,
      (∃ p ∈ starSlots fplus i, cc.compId[p.1.1]! = c) → compOff + c ∈ poly) ∧
    (∀ r < poly.length,
      IsValidCellEdge R A_top B_top i V[poly[r]!]! V[poly[(r + 1) % poly.length]!]!)
  -- Unique outgoing boundary slot classification for site `i`:
  have hout_bdy_case :
      (bt.1[i]! = none ∧ ∀ sl ∈ starSlots fplus i, twins[3 * sl.1.1 + sl.2.1]! ≠ none) ∨
      (∃ j < p, hc.upper[j]!.u = i ∧
        bt.1[i]! = some (hc.upper[j]!.face, hc.upper[j]!.edge, 6 + j) ∧
        ∀ sl ∈ starSlots fplus i, twins[3 * sl.1.1 + sl.2.1]! = none →
          sl.1.1 = hc.upper[j]!.face ∧ sl.2.1 = hc.upper[j]!.edge) ∨
      (∃ j < hc.lower.size, hc.lower[j]!.u = i ∧
        bt.1[i]! = some (hc.lower[j]!.face, hc.lower[j]!.edge, 6 + p + hyp.2[j]!) ∧
        ∀ sl ∈ starSlots fplus i, twins[3 * sl.1.1 + sl.2.1]! = none →
          sl.1.1 = hc.lower[j]!.face ∧ sl.2.1 = hc.lower[j]!.edge) := by
    by_cases hu_ex : ∃ j < p, hc.upper[j]!.u = i
    · obtain ⟨j, hj, hju⟩ := hu_ex
      refine Or.inr (Or.inl ⟨j, hj, hju, ?_, fun sl hsl hnone ↦ ?_⟩)
      · rw [← hju]; exact (hbt.2.2.2.1 j hj).1
      · rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sl.1.1 sl.1.2 sl.2.1 sl.2.2 hnone with
          ⟨j', hj', hf', he'⟩ | ⟨j', hj', hf', he'⟩
        · have hsrc := (Finset.mem_filter.mp hsl).2
          have hed := (hhc.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
          have hu_eq : hc.upper[j']!.u = hc.upper[j]!.u := by
            have h := congrArg Prod.fst hed; rw [hsrc, ← hju] at h; exact h.symm
          have hjj : j' = j := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd hu_eq (ne_of_gt (hbt_val.1 j' j hlt hj).1)
            · exact absurd hu_eq (ne_of_lt (hbt_val.1 j j' hgt hj').1)
          subst hjj; exact ⟨hf'.symm, he'.symm⟩
        · have hsrc := (Finset.mem_filter.mp hsl).2
          have hed := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
          have hu_eq : hc.upper[j]!.u = hc.lower[j']!.u := by
            have h := congrArg Prod.fst hed; rw [hsrc, ← hju] at h; exact h
          exact (hbt_val.2.2.1 j hj j' hj' hu_eq).elim
    · by_cases hl_ex : ∃ j < hc.lower.size, hc.lower[j]!.u = i
      · obtain ⟨j, hj, hju⟩ := hl_ex
        refine Or.inr (Or.inr ⟨j, hj, hju, ?_, fun sl hsl hnone ↦ ?_⟩)
        · rw [← hju]; exact (hbt.2.2.2.2.1 j hj).1
        · rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sl.1.1 sl.1.2 sl.2.1 sl.2.2 hnone with
            ⟨j', hj', hf', he'⟩ | ⟨j', hj', hf', he'⟩
          · have hsrc := (Finset.mem_filter.mp hsl).2
            have hed := (hhc.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
            have hu_eq : hc.upper[j']!.u = hc.lower[j]!.u := by
              have h := congrArg Prod.fst hed; rw [hsrc, ← hju] at h; exact h.symm
            exact (hbt_val.2.2.1 j' hj' j hj hu_eq).elim
          · have hsrc := (Finset.mem_filter.mp hsl).2
            have hed := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
            have hu_eq : hc.lower[j']!.u = hc.lower[j]!.u := by
              have h := congrArg Prod.fst hed; rw [hsrc, ← hju] at h; exact h.symm
            have hjj : j' = j := by
              by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact absurd hu_eq (ne_of_lt (hbt_val.2.1 j' j hlt hj).1)
              · exact absurd hu_eq (ne_of_gt (hbt_val.2.1 j j' hgt hj').1)
            subst hjj; exact ⟨hf'.symm, he'.symm⟩
      · refine Or.inl ⟨hbt.2.2.2.2.2.1 i hi (fun j hj h ↦ hu_ex ⟨j, hj, h⟩)
          (fun j hj h ↦ hl_ex ⟨j, hj, h⟩), fun sl hsl hnone ↦ ?_⟩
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
  -- Shared `ps` properties from any `walkCellCompsM` result `cs`:
  have hps_card_le : ∀ (cs : Array ℕ), cs.toList.Nodup →
      (∀ c, c ∈ cs.toList ↔ ∃ sl ∈ starSlots fplus i, cc.compId[sl.1.1]! = c) →
      cs.size ≤ (starSlots fplus i).card := by
    intro cs hnd_cs hmem_cs
    have hsub : cs.toList.toFinset ⊆ (starSlots fplus i).image (fun p ↦ cc.compId[p.1.1]!) := by
      intro c hc'
      obtain ⟨sl, hsl, rfl⟩ := (hmem_cs c).mp (List.mem_toFinset.mp hc')
      exact Finset.mem_image.mpr ⟨sl, hsl, rfl⟩
    calc cs.size = cs.toList.length := rfl
      _ = cs.toList.toFinset.card := (List.toFinset_card_of_nodup hnd_cs).symm
      _ ≤ ((starSlots fplus i).image (fun p ↦ cc.compId[p.1.1]!)).card := Finset.card_le_card hsub
      _ ≤ (starSlots fplus i).card := Finset.card_image_le
  -- Dispatch on interior vs upper-hull vs lower-hull site `i`:
  rcases hout_bdy_case with ⟨hob_none, hall_tw⟩ | ⟨ju, hju, hju_u, hob_eq, huniq_sl⟩ |
      ⟨jl, hjl, hjl_u, hob_eq, huniq_sl⟩
  · -- **CASE A: Interior site `i`** (`bt.1[i]! = none`):
    have haf := hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi
    set sf := (hc.anyFace[i]!).1; set se := (hc.anyFace[i]!).2
    have hwc := walkCellCompsM_spec hHull hf_in hf_pos hf_mem hf_nodup htw hi
      haf.1 haf.2.1 haf.2.2 le_rfl false hall_tw
    set cs := (walkCellCompsM twins cc.compId false sf se fplus.size).ret
    have hsh := shiftCompsM_spec compOff cs
    have hcs_le := hps_card_le cs hwc.2.1 hwc.2.2.2.1
    have hbp := buildCellPolyM_none R.size fplus.size compOff twins cc.compId hc.anyFace
      bt.1 bt.2 hob_none
    dsimp only at hbp ⊢
    rw [hbp.1, hbp.2]
    set poly := (shiftCompsM compOff cs).ret
    change (4 + (walkCellCompsM twins cc.compId false sf se fplus.size).time +
      (shiftCompsM compOff cs).time ≤ 3 * (starSlots fplus i).card + 6) ∧
      3 ≤ poly.length ∧ poly.Nodup ∧
      (∀ v ∈ poly, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
        ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]!) ∧
      (∀ t ∈ fanTris poly, t.1 ∈ poly ∧ t.2.1 ∈ poly ∧ t.2.2 ∈ poly ∧
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧ 0 < cross2D V[t.1]! V[t.2.1]! V[t.2.2]! ∧
        ∀ m < R.size, m ≠ i → ∀ X ∈ OpenTri V[t.1]! V[t.2.1]! V[t.2.2]!,
          ellMax A_top B_top R[m]! X < ellMax A_top B_top R[i]! X) ∧
      (∀ i₁ i₂ (h1 : i₁ < (fanTris poly).length) (h2 : i₂ < (fanTris poly).length), i₁ ≠ i₂ →
        OpenTri V[(fanTris poly)[i₁].1]! V[(fanTris poly)[i₁].2.1]! V[(fanTris poly)[i₁].2.2]! ∩
        OpenTri V[(fanTris poly)[i₂].1]! V[(fanTris poly)[i₂].2.1]! V[(fanTris poly)[i₂].2.2]! =
          ∅) ∧
      (∀ X ∈ OpenTri (0, 0) (1, 0) (0, 1),
        (∀ m < R.size, ellMax A_top B_top R[m]! X ≤ ellMax A_top B_top R[i]! X) →
        ∃ t ∈ fanTris poly, X ∈ ClosedTri V[t.1]! V[t.2.1]! V[t.2.2]!) ∧
      (∀ c < cc.compVerts.size,
        (∃ p ∈ starSlots fplus i, cc.compId[p.1.1]! = c) → compOff + c ∈ poly) ∧
      (∀ r < poly.length,
        IsValidCellEdge R A_top B_top i V[poly[r]!]! V[poly[(r + 1) % poly.length]!]!)
    have hpoly_eq : poly = cs.toList.map (fun c ↦ compOff + c) := hsh.2
    have hlen3 : 3 ≤ poly.length := by rw [hpoly_eq, List.length_map]; exact (hwc.2.2.2.2.2.2 rfl).1
    have hnd : poly.Nodup := by
      rw [hpoly_eq]; exact List.Nodup.map (fun a b h ↦ by omega) hwc.2.1
    have hv_ok : ∀ v ∈ poly, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
        ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]! := by
      intro v hv; rw [hpoly_eq] at hv; obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hv
      have hcp := hcomp_props i c hi ((hwc.2.2.2.1 c).mp hc')
      exact ⟨hcp.1, hcp.2.2.1, hcp.2.2.2.1⟩
    have hint_dv : ∀ v ∈ poly, V[v]! ∈ OpenTri (0, 0) (1, 0) (0, 1) →
        ∃ f < fplus.size, projDenom A_top B_top (triDualVert R fplus[f]!) ≠ 0 ∧
          V[v]! = projQ A_top B_top (triDualVert R fplus[f]!) ∧
          diagramFn R[i]! (triDualVert R fplus[f]!) =
            diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) := by
      intro v hv _; rw [hpoly_eq] at hv; obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hv
      exact (hcomp_props i c hi ((hwc.2.2.2.1 c).mp hc')).2.2.2.2
    have h0_open : V[poly[0]!]! ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
      have hm : poly[0]! ∈ cs.toList.map (fun c ↦ compOff + c) := by
        rw [← hpoly_eq, getElem!_pos poly 0 (by omega)]; exact List.getElem_mem _
      obtain ⟨c, hc', heq⟩ := List.mem_map.mp hm
      rw [← heq]; exact (hcomp_props i c hi ((hwc.2.2.2.1 c).mp hc')).2.1
    have hedges : ∀ r (_hr : r < poly.length),
        IsValidCellEdge R A_top B_top i V[poly[r]!]! V[poly[(r + 1) % poly.length]!]! := by
      intro r hr
      have hr_cs : r < cs.size := by rw [hpoly_eq, List.length_map] at hr; exact hr
      have hp_get : ∀ s (hs : s < cs.size), poly[s]! = compOff + cs[s]! := fun s hs ↦ by
        rw [getElem!_pos poly s (by rw [hpoly_eq, List.length_map]; exact hs)]
        simp only [hpoly_eq, List.getElem_map, Array.getElem_toList, getElem!_pos cs s hs]
      rw [hp_get r hr_cs]
      by_cases hlast : r + 1 < cs.size
      · rw [Nat.mod_eq_of_lt (by rw [hpoly_eq, List.length_map]; exact hlast), hp_get (r + 1) hlast]
        obtain ⟨hne, f, hf, e, he, f', e', hsi, hst, hc1, hc2⟩ := hwc.2.2.2.2.1 r hlast
        exact hstep_valid i cs[r]! cs[r + 1]! f e f' e' hf he hsi hst hne hc1 hc2
      · have hreq : r = cs.size - 1 := by omega
        rw [show r + 1 = poly.length by rw [hpoly_eq, List.length_map, Array.length_toList]; omega,
          Nat.mod_self,
          hp_get 0 (by omega), hreq]
        obtain ⟨_, hne, f, hf, e, he, f', e', hsi, hst, hc1, hc2⟩ := hwc.2.2.2.2.2.2 rfl
        exact hstep_valid i cs[cs.size - 1]! cs[0]! f e f' e' hf he hsi hst hne hc1 hc2
    have hfin := cellPoly_finish hHull hf_in hf_pos hPV.1 hi hlen3 hnd hv_ok hint_dv h0_open hedges
    have htime_A : 4 + (walkCellCompsM twins cc.compId false sf se fplus.size).time +
        (shiftCompsM compOff cs).time ≤ 3 * (starSlots fplus i).card + 6 := by
      have t1 : (walkCellCompsM twins cc.compId false sf se fplus.size).time ≤
          2 * (starSlots fplus i).card + 2 := hwc.1
      have t2 : (shiftCompsM compOff cs).time = cs.size := hsh.1
      omega
    refine ⟨htime_A,
      hlen3, hnd, hv_ok, hfin.1, hfin.2.1, hfin.2.2,
      fun c _ hex ↦ by rw [hpoly_eq]; exact List.mem_map.mpr ⟨c, (hwc.2.2.2.1 c).mpr hex, rfl⟩,
      hedges⟩
  · -- **CASE B: Outgoing upper-hull boundary site `i = hc.upper[ju]!.u`** (`i > 0`):
    have heu := hhc.2.2.2.2.2.1 ju hju
    have hi_pos : 0 < i := by omega
    have hwc := walkCellCompsM_spec hHull hf_in hf_pos hf_mem hf_nodup htw hi
      heu.2.2.1 heu.2.2.2.1 (by rw [heu.2.2.2.2.1]; exact hju_u) le_rfl true
      ⟨heu.2.2.2.2.2, fun sl hsl hn ↦ by
        obtain ⟨h1, h2⟩ := huniq_sl sl hsl hn; exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
    set cs := (walkCellCompsM twins cc.compId true hc.upper[ju]!.face hc.upper[ju]!.edge
      fplus.size).ret
    have hsh := shiftCompsM_spec compOff cs
    have hcs_le := hps_card_le cs hwc.2.1 hwc.2.2.2.1
    set ps := (shiftCompsM compOff cs).ret
    have hps_eq : ps = cs.toList.map (fun c ↦ compOff + c) := hsh.2
    have hps_len : ps.length = cs.size := by rw [hps_eq, List.length_map]; rfl
    have hps_pos : 0 < ps.length := by rw [hps_len]; exact hwc.2.2.1
    have hps_nd : ps.Nodup := by rw [hps_eq]; exact List.Nodup.map (fun a b h ↦ by omega) hwc.2.1
    have hps_ge : ∀ v ∈ ps, compOff ≤ v := by
      intro v hv; rw [hps_eq] at hv; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv; omega
    have hps_get : ∀ r (hr : r < ps.length), ps[r]! = compOff + cs[r]! := fun r hr ↦ by
      rw [getElem!_pos ps r hr]
      simp only [hps_eq, List.getElem_map, Array.getElem_toList, getElem!_pos cs r (by omega)]
    have hps_ok : ∀ v ∈ ps, v < V.size ∧ V[v]! ∈ OpenTri (0, 0) (1, 0) (0, 1) ∧
        V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
        (∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]!) ∧
        ∃ f < fplus.size, projDenom A_top B_top (triDualVert R fplus[f]!) ≠ 0 ∧
          V[v]! = projQ A_top B_top (triDualVert R fplus[f]!) ∧
          diagramFn R[i]! (triDualVert R fplus[f]!) =
            diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) := by
      intro v hv; rw [hps_eq] at hv; obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hv
      exact hcomp_props i c hi ((hwc.2.2.2.1 c).mp hc')
    have hps_edges : ∀ r, r + 1 < ps.length →
        IsValidCellEdge R A_top B_top i V[ps[r]!]! V[ps[r + 1]!]! := by
      intro r hr; rw [hps_get r (by omega), hps_get (r + 1) hr]
      obtain ⟨hne, f, hf, e, he, f', e', hsi, hst, hc1, hc2⟩ :=
        hwc.2.2.2.2.1 r (by rw [← hps_len]; exact hr)
      exact hstep_valid i cs[r]! cs[r + 1]! f e f' e' hf he hsi hst hne hc1 hc2
    obtain ⟨hcs0, f_in, hf_in_lt, e_in, he_in_lt, hsi_in, hst_none, hcs_last⟩ := hwc.2.2.2.2.2.1 rfl
    have hin_edge_tgt : (triEdge fplus[f_in]! ((e_in + 2) % 3)).2 = i := by
      have := (starTri_geom R fplus f_in he_in_lt).2.2.1; simp only [starTri_eq, hsi_in] at this
      exact congrArg Prod.snd this
    have ha_ju : upperHitA R[hc.upper[ju]!.u]! R[hc.upper[ju]!.v]! B_top < A_top + 1 := by
      have h1 := hA.2.2.2 ju (by rw [hH.2.1]; exact hju); rwa [hH.2.2 ju hju] at h1
    have hcf0 := hcc.2.2.2.1 hc.upper[ju]!.face heu.2.2.1
    have hq0A : (triDualVert R fplus[hc.upper[ju]!.face]!).1 < A_top + 1 := by
      rw [← hcf0.2]; exact hA.2.2.1 _ hcf0.1
    have hq0B : (triDualVert R fplus[hc.upper[ju]!.face]!).2 < B_top + 1 := by
      rw [← hcf0.2]; exact hB.2.2 _ hcf0.1
    have hout_ray : IsValidCellEdge R A_top B_top i V[6 + ju]! V[ps[0]!]! := by
      rw [hps_get 0 hps_pos, hcs0, hV.2.2.2.2.2.2.2.2.1 ju hju,
        hV.2.2.2.2.2.2.2.2.2.2 _ hcf0.1, hcf0.2, ← hju_u]
      exact (validCellEdge_upperRay hHull hf_pos heu.2.2.1 heu.2.2.2.1 heu.1 heu.2.1
        heu.2.2.2.2.1 hq0A hq0B ha_ju).2
    have hv_out_opt : ∀ m < R.size,
        ellMax A_top B_top R[m]! V[6 + ju]! ≤ ellMax A_top B_top R[i]! V[6 + ju]! := by
      rw [hV.2.2.2.2.2.2.2.2.1 ju hju, ← hju_u]
      exact (upperBdyPt_global_max hHull hf_in hf_pos hf_mem htw_none heu.2.2.1 heu.2.2.2.1
        heu.1 heu.2.1 heu.2.2.2.2.1 heu.2.2.2.2.2 hq0B ha_ju).2.2.1
    by_cases hi_last : i = R.size - 1
    · -- **Subcase B1: Corner `i = R.size - 1`** (`ju = 0`, `suf = [6 + p + (q' - 1), 5, 3, 6]`):
      have hju0 : ju = 0 := by
        by_contra hne; have := (hbt_val.1 0 ju (by omega) hju).1
        rw [hhc.2.2.2.1, hju_u] at this; omega
      subst hju0
      have hjl_last := hhc.2.2.2.2.2.2.2.2.2.2.1
      have hl_el_last := hhc.2.2.2.2.2.2.2.2.2.2.2.1 (hc.lower.size - 1) (by omega)
      have hib_eq : bt.2[i]! = some (6 + p + (q' - 1)) := by
        have h := (hbt.2.2.2.2.1 (hc.lower.size - 1) (by omega)).2
        rw [hjl_last, ← hi_last, hD.2.2.2.2.2.2.1] at h; exact h
      have hfin_eq : f_in = hc.lower[hc.lower.size - 1]!.face ∧
          (e_in + 2) % 3 = hc.lower[hc.lower.size - 1]!.edge := by
        rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f_in hf_in_lt ((e_in + 2) % 3) (by omega) hst_none
          with ⟨j', hj', hf', he'⟩ | ⟨j', hj', hf', he'⟩
        · have hv_eq : hc.upper[j']!.v = i := by
            have h := (hhc.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at h
            have h' := congrArg Prod.snd h; rw [hin_edge_tgt] at h'; exact h'.symm
          have := (hhc.2.2.2.2.2.1 j' hj').1; have := (hhc.2.2.2.2.2.1 j' hj').2.1; omega
        · have hv_eq : hc.lower[j']!.v = hc.lower[hc.lower.size - 1]!.v := by
            have h := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at h
            have h' := congrArg Prod.snd h; rw [hin_edge_tgt, hi_last, ← hjl_last] at h'
            exact h'.symm
          have hjj : j' = hc.lower.size - 1 := by
            by_contra hne
            exact absurd hv_eq (ne_of_lt (hbt_val.2.1 j' (hc.lower.size - 1) (by omega)
              (by omega)).2)
          subst hjj; exact ⟨hf'.symm, he'.symm⟩
      have hH_eq : hyp.1[q' - 1]! = lowerHypPt R[hc.lower[hc.lower.size - 1]!.u]!
          R[hc.lower[hc.lower.size - 1]!.v]! := by
        rw [← hD.2.2.2.2.2.2.1]; exact (hD.2.2.2.2.1 (hc.lower.size - 1) (by omega)).2
      have hin_ray : IsValidCellEdge R A_top B_top i V[ps[ps.length - 1]!]!
          V[6 + p + (q' - 1)]! := by
        have hcf_l := hcc.2.2.2.1 hc.lower[hc.lower.size - 1]!.face hl_el_last.2.2.1
        have hqLA : (triDualVert R fplus[hc.lower[hc.lower.size - 1]!.face]!).1 < A_top + 1 := by
          rw [← hcf_l.2]; exact hA.2.2.1 _ hcf_l.1
        have hqLB : (triDualVert R fplus[hc.lower[hc.lower.size - 1]!.face]!).2 < B_top + 1 := by
          rw [← hcf_l.2]; exact hB.2.2 _ hcf_l.1
        rw [hps_get (ps.length - 1) (by omega), hps_len, hcs_last, hfin_eq.1,
          hV.2.2.2.2.2.2.2.2.2.2 _ hcf_l.1, hcf_l.2,
          hV.2.2.2.2.2.2.2.2.2.1 (q' - 1) (by omega), hH_eq, hi_last, ← hjl_last]
        exact (validCellEdge_lowerRay hHull hf_pos hl_el_last.2.2.1 hl_el_last.2.2.2.1
          hl_el_last.1 hl_el_last.2.1 hl_el_last.2.2.2.2.1 hqLA hqLB).1
      have hbp := buildCellPolyM_some R.size fplus.size compOff twins cc.compId hc.anyFace
        bt.1 bt.2 hob_eq hib_eq
      dsimp only at hbp ⊢
      set suf : List ℕ := [6 + p + (q' - 1), 5, 3, 6]
      have hite : (if i = 0 then ps ++ [6 + p + (q' - 1), 4, 6 + 0]
          else if i = R.size - 1 then ps ++ [6 + p + (q' - 1), 5, 3, 6 + 0]
          else if 6 + p + (q' - 1) = 6 + 0 then ps ++ [6 + p + (q' - 1)]
          else ps ++ [6 + p + (q' - 1), 6 + 0]) = ps ++ suf := by
        split_ifs <;> first | omega | rfl
      have hps_id : (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.upper[0]!.face
          hc.upper[0]!.edge fplus.size).ret).ret = ps := rfl
      have htime_ok : 4 + (walkCellCompsM twins cc.compId true hc.upper[0]!.face
          hc.upper[0]!.edge fplus.size).time +
          (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.upper[0]!.face
            hc.upper[0]!.edge fplus.size).ret).time ≤ 3 * (starSlots fplus i).card + 6 := by
        have t1 : (walkCellCompsM twins cc.compId true hc.upper[0]!.face
            hc.upper[0]!.edge fplus.size).time ≤ 2 * (starSlots fplus i).card + 2 := hwc.1
        have t2 : (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.upper[0]!.face
            hc.upper[0]!.edge fplus.size).ret).time = cs.size := hsh.1
        omega
      rw [hbp.1, hbp.2, hps_id, hite]
      have hsuf_nd : suf.Nodup := by
        simp only [suf, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        exact ⟨⟨by have := hp_pos; have := hq'_pos; omega,
                by have := hp_pos; have := hq'_pos; omega,
                by have := hp_pos; have := hq'_pos; omega⟩,
               ⟨by decide, by decide⟩, by decide⟩
      have hsuf_ok : ∀ v ∈ suf, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
          V[v]! ∉ OpenTri (0, 0) (1, 0) (0, 1) ∧
          ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]! := by
        intro v hv
        simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · have hv_lt : 6 + p + (q' - 1) < V.size := by rw [hV.2.1]; omega
          refine ⟨hv_lt, hPV.2.1 _ hv_lt (by omega), hnot_open_lt _ (by omega), fun m hm ↦ ?_⟩
          rw [hV.2.2.2.2.2.2.2.2.2.1 (q' - 1) (by omega), hH_eq, hi_last, ← hjl_last]
          have hgm := lowerHypPt_global_max hHull hf_in hf_pos hf_mem htw_none
            hl_el_last.2.2.1 hl_el_last.2.2.2.1 hl_el_last.1 hl_el_last.2.1
            hl_el_last.2.2.2.2.1 hl_el_last.2.2.2.2.2 (A := A_top) (B := B_top)
          rw [← hgm.2.2.2.2]; exact hgm.2.2.2.1 m hm
        · refine ⟨by rw [hV.2.1]; omega, hPV.2.1 5 (by rw [hV.2.1]; omega) (by omega),
            hnot_open_lt 5 (by omega), fun m hm ↦ ?_⟩
          rw [hV.2.2.2.2.2.2.2.1, hi_last]
          exact ellMax_V2_opt hHull.2.1 (by omega) A_top B_top m hm
        · refine ⟨by rw [hV.2.1]; omega, hPV.2.1 3 (by rw [hV.2.1]; omega) (by omega),
            hnot_open_lt 3 (by omega), fun m hm ↦ ?_⟩
          rw [hV.2.2.2.2.2.1, hi_last]
          have he0 := hhc.2.2.2.2.2.1 0 hp_pos
          have hcf := hcc.2.2.2.1 hc.upper[0]!.face he0.2.2.1
          exact ellMax_V0_opt hHull hf_in hf_pos hf_mem htw_none (by omega)
            he0.2.2.1 he0.2.2.2.1 (by rw [hhc.2.2.2.1] at he0; exact he0.1)
            (by rw [hhc.2.2.2.1] at he0; exact he0.2.2.2.2.1) he0.2.2.2.2.2
            (by rw [← hcf.2]; exact hB.2.2 _ hcf.1)
            (by have h1 := hA.2.2.2 0 (by rw [hH.2.1]; exact hp_pos)
                rw [hH.2.2 0 hp_pos, hhc.2.2.2.1] at h1; exact h1)
            m hm
        · exact ⟨by rw [hV.2.1]; omega, hPV.2.1 6 (by rw [hV.2.1]; omega) (by omega),
            hnot_open_lt 6 (by omega), hv_out_opt⟩
      have hsuf_edges : ∀ s, s + 1 < suf.length →
          IsValidCellEdge R A_top B_top i V[suf[s]!]! V[suf[s + 1]!]! := by
        intro s hs; simp only [suf, List.length_cons, List.length_nil] at hs
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
          simp only [suf, List.getElem!_cons_zero, List.getElem!_cons_succ]
        · exact validCellEdge_bdySeg (Or.inr (Or.inl ⟨hH_sum1 (q' - 1) (by omega),
            by rw [hV.2.2.2.2.2.2.2.1]; norm_num,
            by rw [hV.2.2.2.2.2.2.2.1]; exact (hH_x01 (q' - 1) (by omega)).1⟩))
        · exact validCellEdge_bdySeg (Or.inr (Or.inr ⟨hV.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.1⟩))
        · exact validCellEdge_bdySeg (Or.inl ⟨by rw [hV.2.2.2.2.2.1], hB_y0 0 hp_pos,
            by rw [hV.2.2.2.2.2.1]; exact (hB_x01 0 hp_pos).1⟩)
      have hres := cellPoly_append_valid hHull hf_in hf_pos hPV.1 hi hps_pos (by simp [suf])
        (by simp [suf]) hps_nd hsuf_nd hps_ge
        (fun v hv ↦ by simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hv
                       rcases hv with rfl | rfl | rfl | rfl <;> omega)
        hps_ok hsuf_ok hps_edges hin_ray hsuf_edges hout_ray
      refine ⟨htime_ok,
        hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
        fun c _ hex ↦ List.mem_append_left _ (by rw [hps_eq]; exact List.mem_map.mpr ⟨c,
          (hwc.2.2.2.1 c).mpr hex, rfl⟩),
        hres.2.2.2.2.2.2⟩
    · -- **Subcase B2: Interior upper-hull site** (`0 < ju`, `suf = [6 + (ju - 1), 6 + ju]`):
      have hju_pos : 0 < ju := by
        by_contra h0; push Not at h0; have : ju = 0 := by omega
        subst this; rw [hhc.2.2.2.1] at hju_u; exact hi_last hju_u.symm
      have heu_prev := hhc.2.2.2.2.2.1 (ju - 1) (by omega)
      have hadj_u := hhc.2.2.2.2.2.2.1 (ju - 1) (by omega)
      have hsub : ju - 1 + 1 = ju := by omega
      rw [hsub, hju_u] at hadj_u
      have hib_eq : bt.2[i]! = some (6 + (ju - 1)) := by
        have h := (hbt.2.2.2.1 (ju - 1) (by omega)).2; rw [hadj_u] at h; exact h
      have hfin_eq : f_in = hc.upper[ju - 1]!.face ∧ (e_in + 2) % 3 = hc.upper[ju - 1]!.edge := by
        rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f_in hf_in_lt ((e_in + 2) % 3) (by omega) hst_none
          with ⟨j', hj', hf', he'⟩ | ⟨j', hj', hf', he'⟩
        · have hv_eq : hc.upper[j']!.v = hc.upper[ju - 1]!.v := by
            have h := (hhc.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at h
            have h' := congrArg Prod.snd h; rw [hin_edge_tgt, ← hadj_u] at h'; exact h'.symm
          have hjj : j' = ju - 1 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd hv_eq (ne_of_gt (hbt_val.1 j' (ju - 1) hlt (by omega)).2)
            · exact absurd hv_eq (ne_of_lt (hbt_val.1 (ju - 1) j' hgt hj').2)
          subst hjj; exact ⟨hf'.symm, he'.symm⟩
        · have hv_eq : hc.upper[ju - 1]!.v = hc.lower[j']!.v := by
            have h := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at h
            have h' := congrArg Prod.snd h; rw [hin_edge_tgt, ← hadj_u] at h'; exact h'
          exact (hbt_val.2.2.2.1 (ju - 1) (by omega) j' hj' hv_eq).elim
      have ha_prev : upperHitA R[hc.upper[ju - 1]!.u]! R[hc.upper[ju - 1]!.v]! B_top <
          A_top + 1 := by
        have h1 := hA.2.2.2 (ju - 1) (by rw [hH.2.1]; omega); rwa [hH.2.2 (ju - 1) (by omega)] at h1
      have hcf_p := hcc.2.2.2.1 hc.upper[ju - 1]!.face heu_prev.2.2.1
      have hqPA : (triDualVert R fplus[hc.upper[ju - 1]!.face]!).1 < A_top + 1 := by
        rw [← hcf_p.2]; exact hA.2.2.1 _ hcf_p.1
      have hqPB : (triDualVert R fplus[hc.upper[ju - 1]!.face]!).2 < B_top + 1 := by
        rw [← hcf_p.2]; exact hB.2.2 _ hcf_p.1
      have hin_ray : IsValidCellEdge R A_top B_top i V[ps[ps.length - 1]!]! V[6 + (ju - 1)]! := by
        rw [hps_get (ps.length - 1) (by omega), hps_len, hcs_last, hfin_eq.1,
          hV.2.2.2.2.2.2.2.2.2.2 _ hcf_p.1, hcf_p.2,
          hV.2.2.2.2.2.2.2.2.1 (ju - 1) (by omega), ← hadj_u]
        exact (validCellEdge_upperRay hHull hf_pos heu_prev.2.2.1 heu_prev.2.2.2.1 heu_prev.1
          heu_prev.2.1 heu_prev.2.2.2.2.1 hqPA hqPB ha_prev).1
      have hbp := buildCellPolyM_some R.size fplus.size compOff twins cc.compId hc.anyFace
        bt.1 bt.2 hob_eq hib_eq
      dsimp only at hbp ⊢
      have hi_ne0 : i ≠ 0 := by omega
      have hne_v : 6 + (ju - 1) ≠ 6 + ju := by omega
      rw [hbp.1, hbp.2]; simp only [hi_ne0, hi_last, hne_v, ↓reduceIte]
      have hps_id : (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.upper[ju]!.face
          hc.upper[ju]!.edge fplus.size).ret).ret = ps := rfl
      have htime_ok : 4 + (walkCellCompsM twins cc.compId true hc.upper[ju]!.face
          hc.upper[ju]!.edge fplus.size).time +
          (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.upper[ju]!.face
            hc.upper[ju]!.edge fplus.size).ret).time ≤ 3 * (starSlots fplus i).card + 6 := by
        have t1 : (walkCellCompsM twins cc.compId true hc.upper[ju]!.face
            hc.upper[ju]!.edge fplus.size).time ≤ 2 * (starSlots fplus i).card + 2 := hwc.1
        have t2 : (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.upper[ju]!.face
            hc.upper[ju]!.edge fplus.size).ret).time = cs.size := hsh.1
        omega
      rw [hps_id]
      set suf : List ℕ := [6 + (ju - 1), 6 + ju]
      have hsuf_ok : ∀ v ∈ suf, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
          V[v]! ∉ OpenTri (0, 0) (1, 0) (0, 1) ∧
          ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]! := by
        intro v hv; simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · have hv_lt : 6 + (ju - 1) < V.size := by rw [hV.2.1]; omega
          refine ⟨hv_lt, hPV.2.1 _ hv_lt (by omega), hnot_open_lt _ (by omega), fun m hm ↦ ?_⟩
          rw [hV.2.2.2.2.2.2.2.2.1 (ju - 1) (by omega), ← hadj_u]
          have hgm := upperBdyPt_global_max hHull hf_in hf_pos hf_mem htw_none
            heu_prev.2.2.1 heu_prev.2.2.2.1 heu_prev.1 heu_prev.2.1 heu_prev.2.2.2.2.1
            heu_prev.2.2.2.2.2 hqPB ha_prev
          rw [← hgm.2.2.2]; exact hgm.2.2.1 m hm
        · exact ⟨by rw [hV.2.1]; omega, hPV.2.1 _ (by rw [hV.2.1]; omega) (by omega),
            hnot_open_lt _ (by omega), hv_out_opt⟩
      have hB_step : (V[6 + (ju - 1)]!).1 < (V[6 + ju]!).1 := by
        have hbl : (projBotChain p).length = p + 2 := by simp [projBotChain_eq]
        have hinc := hPV.2.2.2.2.2.2.2.2.2.1 ju (by change ju + 1 < (projBotChain p).length; omega)
        have hg1 : (projBotChain p)[ju]! = 6 + (ju - 1) := by
          rw [getElem!_pos (projBotChain p) ju (by simp [projBotChain_eq]; omega)]
          obtain ⟨m, rfl⟩ : ∃ m, ju = m + 1 := ⟨ju - 1, by omega⟩
          simp only [projBotChain_eq]; rw [List.getElem_append_left (by simp; omega)]; simp
        have hg2 : (projBotChain p)[ju + 1]! = 6 + ju := by
          rw [getElem!_pos (projBotChain p) (ju + 1) (by simp [projBotChain_eq]; omega)]
          simp only [projBotChain_eq]; rw [List.getElem_append_left (by simp; omega)]; simp
        rwa [hg1, hg2] at hinc
      have hsuf_edges : ∀ s, s + 1 < suf.length →
          IsValidCellEdge R A_top B_top i V[suf[s]!]! V[suf[s + 1]!]! := by
        intro s hs; simp only [suf, List.length_cons, List.length_nil] at hs
        have : s = 0 := by omega
        subst this
        exact validCellEdge_bdySeg (Or.inl ⟨hB_y0 (ju - 1) (by omega), hB_y0 ju hju, hB_step⟩)
      have hres := cellPoly_append_valid hHull hf_in hf_pos hPV.1 hi hps_pos (by simp [suf])
        (by simp [suf]; omega) hps_nd (by simp [suf]; omega) hps_ge
        (fun v hv ↦ by simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hv
                       rcases hv with rfl | rfl <;> omega)
        hps_ok hsuf_ok hps_edges hin_ray hsuf_edges hout_ray
      refine ⟨htime_ok,
        hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
        fun c _ hex ↦ List.mem_append_left _ (by rw [hps_eq]; exact List.mem_map.mpr ⟨c,
          (hwc.2.2.2.1 c).mpr hex, rfl⟩),
        hres.2.2.2.2.2.2⟩
  · -- **CASE C: Outgoing lower-hull boundary site `i = hc.lower[jl]!.u`** (`i < R.size - 1`):
    have hel := hhc.2.2.2.2.2.2.2.2.2.2.2.1 jl hjl
    have hi_lt : i < R.size - 1 := by omega
    have hwc := walkCellCompsM_spec hHull hf_in hf_pos hf_mem hf_nodup htw hi
      hel.2.2.1 hel.2.2.2.1 (by rw [hel.2.2.2.2.1]; exact hjl_u) le_rfl true
      ⟨hel.2.2.2.2.2, fun sl hsl hn ↦ by
        obtain ⟨h1, h2⟩ := huniq_sl sl hsl hn; exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
    set cs := (walkCellCompsM twins cc.compId true hc.lower[jl]!.face hc.lower[jl]!.edge
      fplus.size).ret
    have hsh := shiftCompsM_spec compOff cs
    have hcs_le := hps_card_le cs hwc.2.1 hwc.2.2.2.1
    set ps := (shiftCompsM compOff cs).ret
    have hps_eq : ps = cs.toList.map (fun c ↦ compOff + c) := hsh.2
    have hps_len : ps.length = cs.size := by rw [hps_eq, List.length_map]; rfl
    have hps_pos : 0 < ps.length := by rw [hps_len]; exact hwc.2.2.1
    have hps_nd : ps.Nodup := by rw [hps_eq]; exact List.Nodup.map (fun a b h ↦ by omega) hwc.2.1
    have hps_ge : ∀ v ∈ ps, compOff ≤ v := by
      intro v hv; rw [hps_eq] at hv; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv; omega
    have hps_get : ∀ r (hr : r < ps.length), ps[r]! = compOff + cs[r]! := fun r hr ↦ by
      rw [getElem!_pos ps r hr]
      simp only [hps_eq, List.getElem_map, Array.getElem_toList, getElem!_pos cs r (by omega)]
    have hps_ok : ∀ v ∈ ps, v < V.size ∧ V[v]! ∈ OpenTri (0, 0) (1, 0) (0, 1) ∧
        V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
        (∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]!) ∧
        ∃ f < fplus.size, projDenom A_top B_top (triDualVert R fplus[f]!) ≠ 0 ∧
          V[v]! = projQ A_top B_top (triDualVert R fplus[f]!) ∧
          diagramFn R[i]! (triDualVert R fplus[f]!) =
            diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) := by
      intro v hv; rw [hps_eq] at hv; obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hv
      exact hcomp_props i c hi ((hwc.2.2.2.1 c).mp hc')
    have hps_edges : ∀ r, r + 1 < ps.length →
        IsValidCellEdge R A_top B_top i V[ps[r]!]! V[ps[r + 1]!]! := by
      intro r hr; rw [hps_get r (by omega), hps_get (r + 1) hr]
      obtain ⟨hne, f, hf, e, he, f', e', hsi, hst, hc1, hc2⟩ :=
        hwc.2.2.2.2.1 r (by rw [← hps_len]; exact hr)
      exact hstep_valid i cs[r]! cs[r + 1]! f e f' e' hf he hsi hst hne hc1 hc2
    obtain ⟨hcs0, f_in, hf_in_lt, e_in, he_in_lt, hsi_in, hst_none, hcs_last⟩ := hwc.2.2.2.2.2.1 rfl
    have hin_edge_tgt : (triEdge fplus[f_in]! ((e_in + 2) % 3)).2 = i := by
      have := (starTri_geom R fplus f_in he_in_lt).2.2.1; simp only [starTri_eq, hsi_in] at this
      exact congrArg Prod.snd this
    have hcf0 := hcc.2.2.2.1 hc.lower[jl]!.face hel.2.2.1
    have hq0A : (triDualVert R fplus[hc.lower[jl]!.face]!).1 < A_top + 1 := by
      rw [← hcf0.2]; exact hA.2.2.1 _ hcf0.1
    have hq0B : (triDualVert R fplus[hc.lower[jl]!.face]!).2 < B_top + 1 := by
      rw [← hcf0.2]; exact hB.2.2 _ hcf0.1
    have hidx_jl := hD.2.2.2.2.1 jl hjl
    have hout_ray : IsValidCellEdge R A_top B_top i V[6 + p + hyp.2[jl]!]! V[ps[0]!]! := by
      rw [hps_get 0 hps_pos, hcs0, hV.2.2.2.2.2.2.2.2.2.1 _ hidx_jl.1, hidx_jl.2,
        hV.2.2.2.2.2.2.2.2.2.2 _ hcf0.1, hcf0.2, ← hjl_u]
      exact (validCellEdge_lowerRay hHull hf_pos hel.2.2.1 hel.2.2.2.1 hel.1 hel.2.1
        hel.2.2.2.2.1 hq0A hq0B).2
    have hv_out_opt : ∀ m < R.size,
        ellMax A_top B_top R[m]! V[6 + p + hyp.2[jl]!]! ≤
          ellMax A_top B_top R[i]! V[6 + p + hyp.2[jl]!]! := by
      rw [hV.2.2.2.2.2.2.2.2.2.1 _ hidx_jl.1, hidx_jl.2, ← hjl_u]
      exact (lowerHypPt_global_max hHull hf_in hf_pos hf_mem htw_none hel.2.2.1 hel.2.2.2.1
        hel.1 hel.2.1 hel.2.2.2.2.1 hel.2.2.2.2.2 (A := A_top) (B := B_top)).2.2.2.1
    by_cases hi0 : i = 0
    · -- **Subcase C1: Corner `i = 0`** (`jl = 0`, `suf = [6 + (p - 1), 4, 6 + p]`):
      have hjl0 : jl = 0 := by
        by_contra hne; have := (hbt_val.2.1 0 jl (by omega) hjl).1
        rw [hhc.2.2.2.2.2.2.2.2.2.1, hjl_u] at this; omega
      subst hjl0
      have hidx0 : hyp.2[0]! = 0 := hD.2.2.2.2.2.1
      have hu_el_last := hhc.2.2.2.2.2.1 (p - 1) (by omega)
      have hib_eq : bt.2[i]! = some (6 + (p - 1)) := by
        have h := (hbt.2.2.2.1 (p - 1) (by omega)).2
        rw [hhc.2.2.2.2.1, ← hi0] at h; exact h
      have hfin_eq : f_in = hc.upper[p - 1]!.face ∧ (e_in + 2) % 3 = hc.upper[p - 1]!.edge := by
        rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f_in hf_in_lt ((e_in + 2) % 3) (by omega) hst_none
          with ⟨j', hj', hf', he'⟩ | ⟨j', hj', hf', he'⟩
        · have hv_eq : hc.upper[j']!.v = hc.upper[p - 1]!.v := by
            have h := (hhc.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at h
            have h' := congrArg Prod.snd h; rw [hin_edge_tgt, hi0, ← hhc.2.2.2.2.1] at h'
            exact h'.symm
          have hjj : j' = p - 1 := by
            by_contra hne
            exact absurd hv_eq (ne_of_gt (hbt_val.1 j' (p - 1) (by omega) (by omega)).2)
          subst hjj; exact ⟨hf'.symm, he'.symm⟩
        · have hv_eq : hc.lower[j']!.v = 0 := by
            have h := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at h
            have h' := congrArg Prod.snd h; rw [hin_edge_tgt, hi0] at h'; exact h'.symm
          have := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').1; omega
      have ha_last : upperHitA R[hc.upper[p - 1]!.u]! R[hc.upper[p - 1]!.v]! B_top < A_top + 1 := by
        have h1 := hA.2.2.2 (p - 1) (by rw [hH.2.1]; omega); rwa [hH.2.2 (p - 1) (by omega)] at h1
      have hcf_u := hcc.2.2.2.1 hc.upper[p - 1]!.face hu_el_last.2.2.1
      have hqUA : (triDualVert R fplus[hc.upper[p - 1]!.face]!).1 < A_top + 1 := by
        rw [← hcf_u.2]; exact hA.2.2.1 _ hcf_u.1
      have hqUB : (triDualVert R fplus[hc.upper[p - 1]!.face]!).2 < B_top + 1 := by
        rw [← hcf_u.2]; exact hB.2.2 _ hcf_u.1
      have hin_ray : IsValidCellEdge R A_top B_top i V[ps[ps.length - 1]!]! V[6 + (p - 1)]! := by
        rw [hps_get (ps.length - 1) (by omega), hps_len, hcs_last, hfin_eq.1,
          hV.2.2.2.2.2.2.2.2.2.2 _ hcf_u.1, hcf_u.2,
          hV.2.2.2.2.2.2.2.2.1 (p - 1) (by omega), hi0, ← hhc.2.2.2.2.1]
        exact (validCellEdge_upperRay hHull hf_pos hu_el_last.2.2.1 hu_el_last.2.2.2.1
          hu_el_last.1 hu_el_last.2.1 hu_el_last.2.2.2.2.1 hqUA hqUB ha_last).1
      have hbp := buildCellPolyM_some R.size fplus.size compOff twins cc.compId hc.anyFace
        bt.1 bt.2 hob_eq hib_eq
      dsimp only at hbp ⊢
      set suf : List ℕ := [6 + (p - 1), 4, 6 + p]
      have hite : (if i = 0 then ps ++ [6 + (p - 1), 4, 6 + p + hyp.2[0]!]
          else if i = R.size - 1 then ps ++ [6 + (p - 1), 5, 3, 6 + p + hyp.2[0]!]
          else if 6 + (p - 1) = 6 + p + hyp.2[0]! then ps ++ [6 + (p - 1)]
          else ps ++ [6 + (p - 1), 6 + p + hyp.2[0]!]) = ps ++ suf := by
        simp only [hi0, ↓reduceIte, hidx0, Nat.add_zero, suf]
      have hps_id : (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.lower[0]!.face
          hc.lower[0]!.edge fplus.size).ret).ret = ps := rfl
      have htime_ok : 4 + (walkCellCompsM twins cc.compId true hc.lower[0]!.face
          hc.lower[0]!.edge fplus.size).time +
          (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.lower[0]!.face
            hc.lower[0]!.edge fplus.size).ret).time ≤ 3 * (starSlots fplus i).card + 6 := by
        have t1 : (walkCellCompsM twins cc.compId true hc.lower[0]!.face
            hc.lower[0]!.edge fplus.size).time ≤ 2 * (starSlots fplus i).card + 2 := hwc.1
        have t2 : (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.lower[0]!.face
            hc.lower[0]!.edge fplus.size).ret).time = cs.size := hsh.1
        omega
      rw [hbp.1, hbp.2, hps_id, hite]
      have hsuf_nd : suf.Nodup := by
        have hp1 : 1 ≤ p := hp_pos
        simp [suf]
        omega
      have hsuf_ok : ∀ v ∈ suf, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
          V[v]! ∉ OpenTri (0, 0) (1, 0) (0, 1) ∧
          ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]! := by
        intro v hv; simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · have hv_lt : 6 + (p - 1) < V.size := by rw [hV.2.1]; omega
          refine ⟨hv_lt, hPV.2.1 _ hv_lt (by omega), hnot_open_lt _ (by omega), fun m hm ↦ ?_⟩
          rw [hV.2.2.2.2.2.2.2.2.1 (p - 1) (by omega), hi0, ← hhc.2.2.2.2.1]
          have hgm := upperBdyPt_global_max hHull hf_in hf_pos hf_mem htw_none
            hu_el_last.2.2.1 hu_el_last.2.2.2.1 hu_el_last.1 hu_el_last.2.1
            hu_el_last.2.2.2.2.1 hu_el_last.2.2.2.2.2 hqUB ha_last
          rw [← hgm.2.2.2]; exact hgm.2.2.1 m hm
        · refine ⟨by rw [hV.2.1]; omega, hPV.2.1 4 (by rw [hV.2.1]; omega) (by omega),
            hnot_open_lt 4 (by omega), fun m hm ↦ ?_⟩
          rw [hV.2.2.2.2.2.2.1, hi0]; exact ellMax_V1_opt hHull.2.1 (by omega) A_top B_top m hm
        · have hv_lt : 6 + p < V.size := by rw [hV.2.1]; omega
          exact ⟨hv_lt, hPV.2.1 _ hv_lt (by omega), hnot_open_lt _ (by omega),
            by simpa [hidx0] using hv_out_opt⟩
      have hsuf_edges : ∀ s, s + 1 < suf.length →
          IsValidCellEdge R A_top B_top i V[suf[s]!]! V[suf[s + 1]!]! := by
        intro s hs; simp only [suf, List.length_cons, List.length_nil] at hs
        rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;>
          simp only [suf, List.getElem!_cons_zero, List.getElem!_cons_succ]
        · exact validCellEdge_bdySeg (Or.inl ⟨hB_y0 (p - 1) (by omega), by rw [hV.2.2.2.2.2.2.1],
            by rw [hV.2.2.2.2.2.2.1]; exact (hB_x01 (p - 1) (by omega)).2⟩)
        · exact validCellEdge_bdySeg (Or.inr (Or.inl ⟨by rw [hV.2.2.2.2.2.2.1]; norm_num,
            by simpa using hH_sum1 0 hq'_pos,
            by rw [hV.2.2.2.2.2.2.1]; simpa using (hH_x01 0 hq'_pos).2⟩))
      have hres := cellPoly_append_valid hHull hf_in hf_pos hPV.1 hi hps_pos (by simp [suf])
        (by simp [suf]) hps_nd hsuf_nd hps_ge
        (fun v hv ↦ by simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hv
                       rcases hv with rfl | rfl | rfl <;> omega)
        hps_ok hsuf_ok hps_edges hin_ray hsuf_edges
          (by dsimp only [suf, List.length_cons, List.length_nil, List.getElem!_cons_succ,
                List.getElem!_cons_zero]; simpa [hidx0] using hout_ray)
      refine ⟨htime_ok,
        hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
        fun c _ hex ↦ List.mem_append_left _ (by rw [hps_eq]; exact List.mem_map.mpr ⟨c,
          (hwc.2.2.2.1 c).mpr hex, rfl⟩),
        hres.2.2.2.2.2.2⟩
    · -- **Subcase C2: Interior lower-hull site `0 < i < R.size - 1`** (`0 < jl`):
      have hjl_pos : 0 < jl := by
        by_contra h0; push Not at h0; have : jl = 0 := by omega
        subst this; rw [hhc.2.2.2.2.2.2.2.2.2.1] at hjl_u; exact hi0 hjl_u.symm
      have hel_prev := hhc.2.2.2.2.2.2.2.2.2.2.2.1 (jl - 1) (by omega)
      have hadj_l := hhc.2.2.2.2.2.2.2.2.2.2.2.2.1 (jl - 1) (by omega)
      have hsub : jl - 1 + 1 = jl := by omega
      rw [hsub, hjl_u] at hadj_l
      set r_in := hyp.2[jl - 1]!; set r_out := hyp.2[jl]!
      have hr_in_ok := hD.2.2.2.2.1 (jl - 1) (by omega)
      have hib_eq : bt.2[i]! = some (6 + p + r_in) := by
        have h := (hbt.2.2.2.2.1 (jl - 1) (by omega)).2; rw [hadj_l] at h; exact h
      have hfin_eq : f_in = hc.lower[jl - 1]!.face ∧ (e_in + 2) % 3 = hc.lower[jl - 1]!.edge := by
        rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f_in hf_in_lt ((e_in + 2) % 3) (by omega) hst_none
          with ⟨j', hj', hf', he'⟩ | ⟨j', hj', hf', he'⟩
        · have hv_eq : hc.upper[j']!.v = hc.lower[jl - 1]!.v := by
            have h := (hhc.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at h
            have h' := congrArg Prod.snd h; rw [hin_edge_tgt, ← hadj_l] at h'; exact h'.symm
          exact (hbt_val.2.2.2.1 j' hj' (jl - 1) (by omega) hv_eq).elim
        · have hv_eq : hc.lower[j']!.v = hc.lower[jl - 1]!.v := by
            have h := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at h
            have h' := congrArg Prod.snd h; rw [hin_edge_tgt, ← hadj_l] at h'; exact h'.symm
          have hjj : j' = jl - 1 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd hv_eq (ne_of_lt (hbt_val.2.1 j' (jl - 1) hlt (by omega)).2)
            · exact absurd hv_eq (ne_of_gt (hbt_val.2.1 (jl - 1) j' hgt hj').2)
          subst hjj; exact ⟨hf'.symm, he'.symm⟩
      have hcf_p := hcc.2.2.2.1 hc.lower[jl - 1]!.face hel_prev.2.2.1
      have hqPA : (triDualVert R fplus[hc.lower[jl - 1]!.face]!).1 < A_top + 1 := by
        rw [← hcf_p.2]; exact hA.2.2.1 _ hcf_p.1
      have hqPB : (triDualVert R fplus[hc.lower[jl - 1]!.face]!).2 < B_top + 1 := by
        rw [← hcf_p.2]; exact hB.2.2 _ hcf_p.1
      have hin_ray : IsValidCellEdge R A_top B_top i V[ps[ps.length - 1]!]! V[6 + p + r_in]! := by
        rw [hps_get (ps.length - 1) (by omega), hps_len, hcs_last, hfin_eq.1,
          hV.2.2.2.2.2.2.2.2.2.2 _ hcf_p.1, hcf_p.2,
          hV.2.2.2.2.2.2.2.2.2.1 r_in hr_in_ok.1, hr_in_ok.2, ← hadj_l]
        exact (validCellEdge_lowerRay hHull hf_pos hel_prev.2.2.1 hel_prev.2.2.2.1 hel_prev.1
          hel_prev.2.1 hel_prev.2.2.2.2.1 hqPA hqPB).1
      have hv_in_opt : ∀ m < R.size,
          ellMax A_top B_top R[m]! V[6 + p + r_in]! ≤
            ellMax A_top B_top R[i]! V[6 + p + r_in]! := by
        intro m hm
        rw [hV.2.2.2.2.2.2.2.2.2.1 r_in hr_in_ok.1, hr_in_ok.2, ← hadj_l]
        have hgm := lowerHypPt_global_max hHull hf_in hf_pos hf_mem htw_none
          hel_prev.2.2.1 hel_prev.2.2.2.1 hel_prev.1 hel_prev.2.1 hel_prev.2.2.2.2.1
          hel_prev.2.2.2.2.2 (A := A_top) (B := B_top)
        rw [← hgm.2.2.2.2]; exact hgm.2.2.2.1 m hm
      have hadj_idx := hD.2.2.2.2.2.2.2.1 (jl - 1) (by omega)
      rw [hsub] at hadj_idx
      have hbp := buildCellPolyM_some R.size fplus.size compOff twins cc.compId hc.anyFace
        bt.1 bt.2 hob_eq hib_eq
      dsimp only at hbp ⊢
      have hi_nlast : i ≠ R.size - 1 := by omega
      rw [hbp.1, hbp.2]; simp only [hi0, hi_nlast, ↓reduceIte]
      have hps_id : (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.lower[jl]!.face
          hc.lower[jl]!.edge fplus.size).ret).ret = ps := rfl
      have htime_ok : 4 + (walkCellCompsM twins cc.compId true hc.lower[jl]!.face
          hc.lower[jl]!.edge fplus.size).time +
          (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.lower[jl]!.face
            hc.lower[jl]!.edge fplus.size).ret).time ≤ 3 * (starSlots fplus i).card + 6 := by
        have t1 : (walkCellCompsM twins cc.compId true hc.lower[jl]!.face
            hc.lower[jl]!.edge fplus.size).time ≤ 2 * (starSlots fplus i).card + 2 := hwc.1
        have t2 : (shiftCompsM compOff (walkCellCompsM twins cc.compId true hc.lower[jl]!.face
            hc.lower[jl]!.edge fplus.size).ret).time = cs.size := hsh.1
        omega
      rw [hps_id]
      by_cases hsame_v : 6 + p + r_in = 6 + p + r_out
      · -- Collinear lower-hull vertex (`r_in = r_out`, `suf = [6 + p + r_in]`, `2 ≤ ps.length`!):
        have hreq_idx : r_in = r_out := by omega
        have heq_hyp : lowerHypPt R[hc.lower[jl - 1]!.u]! R[i]! =
            lowerHypPt R[i]! R[hc.lower[jl]!.v]! := by
          rcases hadj_idx with ⟨_, he⟩ | ⟨_, _⟩
          · rw [hadj_l, hjl_u] at he; exact he.symm
          · omega
        have hdv_ne : triDualVert R fplus[hc.lower[jl - 1]!.face]! ≠
            triDualVert R fplus[hc.lower[jl]!.face]! :=
          lower_collinear_dualVert_ne hHull hf_pos hel_prev.2.2.1 hel_prev.2.2.2.1
            hel.2.2.1 hel.2.2.2.1 (by rw [← hadj_l]; exact hel_prev.1)
            (by rw [← hjl_u]; exact hel.1) hel.2.1
            (by rw [hel_prev.2.2.2.2.1, hadj_l]) (by rw [hel.2.2.2.2.1, hjl_u]) heq_hyp
        have hcs_ge2 : 2 ≤ cs.size := by
          by_contra hlt2; have hsz1 : cs.size = 1 := by omega
          have h0_eq : cs[0]! = cs[cs.size - 1]! := by rw [hsz1]
          rw [hcs0, hcs_last, hfin_eq.1] at h0_eq
          have h1 := (hcc.2.2.2.1 hc.lower[jl]!.face hel.2.2.1).2
          have h2 := (hcc.2.2.2.1 hc.lower[jl - 1]!.face hel_prev.2.2.1).2
          rw [h0_eq] at h1; exact hdv_ne (h2.symm.trans h1)
        have hite_same : (if 6 + p + r_in = 6 + p + r_out then ps ++ [6 + p + r_in]
            else ps ++ [6 + p + r_in, 6 + p + r_out]) = ps ++ [6 + p + r_in] := by
          split_ifs; rfl
        rw [hite_same]
        set suf : List ℕ := [6 + p + r_in]
        have hsuf_ok : ∀ v ∈ suf, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
            V[v]! ∉ OpenTri (0, 0) (1, 0) (0, 1) ∧
            ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]! := by
          intro v hv; simp only [suf, List.mem_singleton] at hv; subst hv
          have hv_lt : 6 + p + r_in < V.size := by have := hr_in_ok.1; rw [hV.2.1]; omega
          exact ⟨hv_lt, hPV.2.1 _ hv_lt (by omega), hnot_open_lt _ (by have := hr_in_ok.1; omega),
            hv_in_opt⟩
        have hres := cellPoly_append_valid hHull hf_in hf_pos hPV.1 hi hps_pos (by simp [suf])
          (by simp [suf]; omega) hps_nd (by simp [suf]) hps_ge
          (fun v hv ↦ by simp only [suf, List.mem_singleton] at hv; subst hv
                         have := hr_in_ok.1; omega)
          hps_ok hsuf_ok hps_edges hin_ray (fun s hs ↦ by simp [suf] at hs)
          (by simpa [suf, hreq_idx] using hout_ray)
        refine ⟨htime_ok,
          hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
          fun c _ hex ↦ List.mem_append_left _ (by rw [hps_eq]; exact List.mem_map.mpr ⟨c,
            (hwc.2.2.2.1 c).mpr hex, rfl⟩),
          hres.2.2.2.2.2.2⟩
      · -- Non-collinear lower-hull vertex (`r_out = r_in + 1`, `suf = [6+p+r_in, 6+p+r_out]`):
        have hstep_idx : r_out = r_in + 1 ∧
            (V[6 + p + r_out]!).1 < (V[6 + p + r_in]!).1 := by
          rcases hadj_idx with ⟨heq, _⟩ | ⟨hinc, hlt⟩
          · exact (hsame_v (by omega)).elim
          · refine ⟨hinc, ?_⟩
            rw [hV.2.2.2.2.2.2.2.2.2.1 r_out hidx_jl.1, hidx_jl.2,
              hV.2.2.2.2.2.2.2.2.2.1 r_in hr_in_ok.1, hr_in_ok.2]
            exact hlt
        simp only [hsame_v, ↓reduceIte]
        set suf : List ℕ := [6 + p + r_in, 6 + p + r_out]
        have hsuf_ok : ∀ v ∈ suf, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
            V[v]! ∉ OpenTri (0, 0) (1, 0) (0, 1) ∧
            ∀ m < R.size, ellMax A_top B_top R[m]! V[v]! ≤ ellMax A_top B_top R[i]! V[v]! := by
          intro v hv; simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · have hv_lt : 6 + p + r_in < V.size := by have := hr_in_ok.1; rw [hV.2.1]; omega
            exact ⟨hv_lt, hPV.2.1 _ hv_lt (by omega), hnot_open_lt _ (by have := hr_in_ok.1; omega),
              hv_in_opt⟩
          · have hv_lt : 6 + p + r_out < V.size := by have := hidx_jl.1; rw [hV.2.1]; omega
            exact ⟨hv_lt, hPV.2.1 _ hv_lt (by omega), hnot_open_lt _ (by have := hidx_jl.1; omega),
              hv_out_opt⟩
        have hsuf_edges : ∀ s, s + 1 < suf.length →
            IsValidCellEdge R A_top B_top i V[suf[s]!]! V[suf[s + 1]!]! := by
          intro s hs; simp only [suf, List.length_cons, List.length_nil] at hs
          have : s = 0 := by omega
          subst this
          exact validCellEdge_bdySeg (Or.inr (Or.inl ⟨hH_sum1 r_in hr_in_ok.1,
            hH_sum1 r_out hidx_jl.1, hstep_idx.2⟩))
        have hres := cellPoly_append_valid hHull hf_in hf_pos hPV.1 hi hps_pos (by simp [suf])
          (by simp [suf]; omega) hps_nd (by simp [suf]; omega) hps_ge
          (fun v hv ↦ by simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hv
                         rcases hv with rfl | rfl <;> have := hr_in_ok.1 <;>
                           have := hidx_jl.1 <;> omega)
          hps_ok hsuf_ok hps_edges hin_ray hsuf_edges hout_ray
        refine ⟨htime_ok,
          hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
          fun c _ hex ↦ List.mem_append_left _ (by rw [hps_eq]; exact List.mem_map.mpr ⟨c,
            (hwc.2.2.2.1 c).mpr hex, rfl⟩),
          hres.2.2.2.2.2.2⟩

end

end Papers.arxiv_2007_08123
