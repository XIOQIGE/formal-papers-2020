module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxProjGeom
public import Papers.arxiv_2007_08123.MaxDualStar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective Cell Geometry & Boundary Monotonicity for Max Power Diagrams

Develops the geometric and combinatorial verification layer connecting the dual-star component
walk (`MaxDualStar.lean`) and projective algebra (`MaxProjGeom.lean`) to a conforming `PlanarTri`
on `Ω = ((-1, -1), (3, -1), (-1, 3))`:

1. **Boundary Vertices**: `upperHitA`, `upperBdyPt` on `E_bot = [(0, 0), (1, 0)]` (strictly
   increasing `x`-coordinates and global `ellMax` optimality), `lowerHypPt` on
   `E_hyp = [(1, 0), (0, 1)]` (monotone decreasing `x`-coordinates, exact collinearity criterion,
   and global `ellMax` optimality), and corner optimality at `V₀ = (0, 0)`, `V₁ = (1, 0)`,
   `V₂ = (0, 1)`.
2. **Strict Fan Convexity**: `ellMax_eq_three_unique` and `cellPoly_fanTris_pos` proving every
   emitted cell fan triangle is strictly CCW (`cross2D > 0`) and globally `ellMax`-optimal for
   its owner site.

## Main definitions
* `upperHitA`, `upperBdyPt`, `lowerHypPt`: projective boundary intersection points.
* `IsValidCellEdge`: half-plane support and strictness contract for cell polygon edges.

## Main results
* `ellMax_eq_three_unique`: unique solution to a non-collinear 3-site `ellMax` tie on `ℝ²`.
* `upperBdyPt_global_max`, `upperHitA_strict_anti`, `upperBdyPt_fst_lt`.
* `lowerHypPt_global_max`, `lowerHypPt_anti`.
* `ellMax_V0_opt`, `ellMax_V1_opt`, `ellMax_V2_opt`.
* `cellPoly_fanTris_pos`, `validCellEdge_bisector`, `validCellEdge_upperRay`,
  `validCellEdge_lowerRay`, `validCellEdge_bdySeg`.
-/

namespace Papers.arxiv_2007_08123

public section

/-! ### Section 1: Boundary points `upperHitA`, `upperBdyPt`, `lowerHypPt` -/

/-- Horizontal intersection `a` where the bisector of upper-hull edge `(r_u, r_v)` (`v < u`, so
`r_u.2 < r_v.2`) meets the bounding line `b = B + 1`. -/
@[expose] noncomputable def upperHitA (r_u r_v : Point2D) (B : ℝ) : ℝ :=
  (r_v.1 * r_v.2 - r_u.1 * r_u.2 + (r_u.1 - r_v.1) * (B + 1)) / (r_v.2 - r_u.2)

/-- Projective boundary vertex on `E_bot = [(0, 0), (1, 0)]` for upper-hull edge `(r_u, r_v)`. -/
@[expose] noncomputable def upperBdyPt (A B : ℝ) (r_u r_v : Point2D) : Point2D :=
  projQ A B (upperHitA r_u r_v B, B + 1)

/-- Projective hypotenuse limit vertex on `E_hyp = [(1, 0), (0, 1)]` for lower-hull edge
`(r_u, r_v)` (`u < v`, so `r_u.1 < r_v.1` and `r_v.2 < r_u.2`). -/
@[expose] noncomputable def lowerHypPt (r_u r_v : Point2D) : Point2D :=
  let S := (r_v.1 - r_u.1) + (r_u.2 - r_v.2)
  ((r_v.1 - r_u.1) / S, (r_u.2 - r_v.2) / S)

/-- Coordinate formula for `lowerHypPt r_u r_v`. -/
theorem lowerHypPt_eq (r_u r_v : Point2D) :
    lowerHypPt r_u r_v =
      let S := (r_v.1 - r_u.1) + (r_u.2 - r_v.2)
      ((r_v.1 - r_u.1) / S, (r_u.2 - r_v.2) / S) := rfl

/-- Algebraic tie identity at `(upperHitA r_u r_v B, B + 1)`. -/
theorem diagramFn_eq_upperHitA {r_u r_v : Point2D} {B : ℝ} (hy : r_u.2 < r_v.2) :
    diagramFn r_u (upperHitA r_u r_v B, B + 1) = diagramFn r_v (upperHitA r_u r_v B, B + 1) := by
  have hne : r_v.2 - r_u.2 ≠ 0 := by linarith
  simp only [diagramFn_eq, upperHitA]
  field_simp [hne]
  ring

/-- Along any point `q` where `r_u` and `r_v` tie, moving along the bisector ray to
`(upperHitA r_u r_v B, B + 1)` uses exact parameter `lam = (B + 1 - q.2) / (r_v.2 - r_u.2)`. -/
theorem upperHitA_eq_ray_pt {r_u r_v q : Point2D} {B : ℝ} (hy : r_u.2 < r_v.2)
    (htie : diagramFn r_u q = diagramFn r_v q) :
    let lam := (B + 1 - q.2) / (r_v.2 - r_u.2)
    (upperHitA r_u r_v B, B + 1) =
      (q.1 + lam * (r_u.1 - r_v.1), q.2 + lam * (r_v.2 - r_u.2)) := by
  have hne : r_v.2 - r_u.2 ≠ 0 := by linarith
  simp only [diagramFn_eq] at htie
  apply Prod.ext
  · simp only [upperHitA]; field_simp [hne]; linarith [htie]
  · field_simp [hne]; ring

/-- Along the bisector ray `q' = q + lam * (r_u.1 - r_v.1, r_v.2 - r_u.2)`, the difference
`diagramFn s q' - diagramFn r_u q'` decreases by
`lam * cross2D (dual2D r_u) (dual2D r_v) (dual2D s)`. -/
theorem diagramFn_sub_along_ray (r_u r_v s q : Point2D) (lam : ℝ) :
    let q' : Point2D := (q.1 + lam * (r_u.1 - r_v.1), q.2 + lam * (r_v.2 - r_u.2))
    diagramFn s q' - diagramFn r_u q' =
      (diagramFn s q - diagramFn r_u q) -
        lam * cross2D (dual2D r_u) (dual2D r_v) (dual2D s) := by
  simp only [diagramFn_eq, cross2D_eq, dual2D_eq]
  ring

/-- `upperBdyPt A B r_u r_v` lies on open segment `((0, 0), (1, 0))` when `upperHitA < A + 1`. -/
theorem upperBdyPt_coords {A B : ℝ} {r_u r_v : Point2D} (ha : upperHitA r_u r_v B < A + 1) :
    let P := upperBdyPt A B r_u r_v
    P.2 = 0 ∧ 0 < P.1 ∧ P.1 < 1 ∧
    P.1 = (A + 1 - upperHitA r_u r_v B) / (1 + (A + 1 - upperHitA r_u r_v B)) ∧
    0 < projDenom A B (upperHitA r_u r_v B, B + 1) := by
  have hs : 0 < A + 1 - upperHitA r_u r_v B := by linarith
  have hden : 0 < 1 + (A + 1 - upperHitA r_u r_v B) := by linarith
  have hpd : projDenom A B (upperHitA r_u r_v B, B + 1) = 1 + (A + 1 - upperHitA r_u r_v B) := by
    simp only [projDenom_eq]; ring
  refine ⟨?_, ?_, ?_, ?_, by rw [hpd]; exact hden⟩
  · simp only [upperBdyPt, projQ_eq, sub_self, zero_div]
  · simp only [upperBdyPt, projQ_eq, sub_self, add_zero]; exact div_pos hs hden
  · simp only [upperBdyPt, projQ_eq, sub_self, add_zero]
    exact (div_lt_one hden).mpr (by linarith)
  · simp only [upperBdyPt, projQ_eq, sub_self, add_zero]

/-- Strictly smaller `upperHitA` gives strictly larger `x`-coordinate on `E_bot`. -/
theorem upperBdyPt_fst_lt {A B : ℝ} {r₁ r₂ r₃ r₄ : Point2D}
    (ha1 : upperHitA r₁ r₂ B < A + 1) (ha2 : upperHitA r₃ r₄ B < A + 1)
    (hlt : upperHitA r₃ r₄ B < upperHitA r₁ r₂ B) :
    (upperBdyPt A B r₁ r₂).1 < (upperBdyPt A B r₃ r₄).1 := by
  have hc1 := upperBdyPt_coords (A := A) (B := B) ha1
  have hc2 := upperBdyPt_coords (A := A) (B := B) ha2
  rw [hc1.2.2.2.1, hc2.2.2.2.1]
  have hd1 : 0 < 1 + (A + 1 - upperHitA r₁ r₂ B) := by linarith
  have hd2 : 0 < 1 + (A + 1 - upperHitA r₃ r₄ B) := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- For any unmatched upper-hull edge `(u → v)` (`v < u`) on face `f`, both `u` and `v` globally
maximize `diagramFn` at `(upperHitA R[u]! R[v]! B, B + 1)` and `ellMax` at
`upperBdyPt A B R[u]! R[v]!`
whenever `q_f.2 < B + 1` and `upperHitA < A + 1`. -/
theorem upperBdyPt_global_max {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    {f e u v : ℕ} (hf : f < fplus.size) (he : e < 3)
    (hvu : v < u) (hu : u < R.size)
    (hed : triEdge fplus[f]! e = (u, v)) (hnone : twins[3 * f + e]! = none)
    {A B : ℝ} (hqB : (triDualVert R fplus[f]!).2 < B + 1)
    (haA : upperHitA R[u]! R[v]! B < A + 1) :
    let q_hit : Point2D := (upperHitA R[u]! R[v]! B, B + 1)
    let P := upperBdyPt A B R[u]! R[v]!
    (∀ m < R.size, diagramFn R[m]! q_hit ≤ diagramFn R[u]! q_hit) ∧
    diagramFn R[u]! q_hit = diagramFn R[v]! q_hit ∧
    (∀ m < R.size, ellMax A B R[m]! P ≤ ellMax A B R[u]! P) ∧
    ellMax A B R[u]! P = ellMax A B R[v]! P := by
  have hmc := hHull.2.1 v u (by simpa using (by omega : v < R.size)) (by simpa using hu) hvu
  simp only [Array.getElem_toList] at hmc
  rw [← getElem!_pos R v (by omega), ← getElem!_pos R u hu] at hmc
  set q := triDualVert R fplus[f]!
  have heq_f := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f hf))
  change diagramFn R[fplus[f]!.2.1]! q = diagramFn R[fplus[f]!.1]! q ∧
    diagramFn R[fplus[f]!.2.2]! q = diagramFn R[fplus[f]!.1]! q at heq_f
  have huv_tie : diagramFn R[u]! q = diagramFn R[fplus[f]!.1]! q ∧
      diagramFn R[v]! q = diagramFn R[fplus[f]!.1]! q := by
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      simp only [triEdge_eq, Prod.mk.injEq] at hed
    · rw [← hed.1, ← hed.2]; exact ⟨rfl, heq_f.1⟩
    · rw [← hed.1, ← hed.2]; exact ⟨heq_f.1, heq_f.2⟩
    · rw [← hed.1, ← hed.2]; exact ⟨heq_f.2, rfl⟩
  have hray := upperHitA_eq_ray_pt (B := B) hmc.2 (huv_tie.1.trans huv_tie.2.symm)
  set lam := (B + 1 - q.2) / (R[v]!.2 - R[u]!.2)
  have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith [hmc.2])
  have hdiag_max : ∀ m < R.size,
      diagramFn R[m]! (upperHitA R[u]! R[v]! B, B + 1) ≤
        diagramFn R[u]! (upperHitA R[u]! R[v]! B, B + 1) := by
    intro m hm
    have hgm := dualVert_global_max hHull (hf_in f hf) (hf_pos f hf) m hm
    change diagramFn R[m]! q ≤ diagramFn R[fplus[f]!.1]! q at hgm
    have hsup := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf he hnone m hm
    rw [hed] at hsup
    have hdiff := diagramFn_sub_along_ray R[u]! R[v]! R[m]! q lam
    dsimp only at hdiff hray
    rw [← hray] at hdiff
    have hprod : 0 ≤ lam * cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[m]!) :=
      mul_nonneg hlam_pos.le hsup
    linarith [huv_tie.1]
  have htie_hit : diagramFn R[u]! (upperHitA R[u]! R[v]! B, B + 1) =
      diagramFn R[v]! (upperHitA R[u]! R[v]! B, B + 1) := diagramFn_eq_upperHitA hmc.2
  have hpd_pos : 0 < projDenom A B (upperHitA R[u]! R[v]! B, B + 1) :=
    (upperBdyPt_coords haA).2.2.2.2
  refine ⟨hdiag_max, htie_hit, fun m hm ↦ ?_, ?_⟩
  · have h1 := ellMax_sub_eq_diagramFn_sub (A := A) (B := B) R[m]! R[u]!
      (upperHitA R[u]! R[v]! B, B + 1) hpd_pos.ne'
    have h2 := hdiag_max m hm
    have : projDenom A B (upperHitA R[u]! R[v]! B, B + 1) *
        (ellMax A B R[m]! (upperBdyPt A B R[u]! R[v]!) -
          ellMax A B R[u]! (upperBdyPt A B R[u]! R[v]!)) ≤ 0 := by
      dsimp only [upperBdyPt]; linarith
    have := nonpos_of_mul_nonpos_right this hpd_pos
    linarith
  · have h1 := ellMax_sub_eq_diagramFn_sub (A := A) (B := B) R[u]! R[v]!
      (upperHitA R[u]! R[v]! B, B + 1) hpd_pos.ne'
    have h0 : projDenom A B (upperHitA R[u]! R[v]! B, B + 1) *
        (ellMax A B R[u]! (upperBdyPt A B R[u]! R[v]!) -
          ellMax A B R[v]! (upperBdyPt A B R[u]! R[v]!)) = 0 := by
      dsimp only [upperBdyPt]; linarith
    have := (mul_eq_zero.mp h0).resolve_left hpd_pos.ne'
    linarith

/-- Strict anti-monotonicity of `upperHitA` along consecutive upper-hull edges `(u → v)` and
`(v → w)` (`w < v < u`), even when `u, v, w` are collinear in `dual2D`! -/
theorem upperHitA_strict_anti {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    {f₁ e₁ f₂ e₂ u v w : ℕ} (hf₁ : f₁ < fplus.size) (he₁ : e₁ < 3)
    (hf₂ : f₂ < fplus.size) (he₂ : e₂ < 3)
    (hwv : w < v) (hvu : v < u) (hu : u < R.size)
    (hed₁ : triEdge fplus[f₁]! e₁ = (u, v)) (hnone₁ : twins[3 * f₁ + e₁]! = none)
    (hed₂ : triEdge fplus[f₂]! e₂ = (v, w)) (hnone₂ : twins[3 * f₂ + e₂]! = none)
    {B : ℝ} (hq1B : (triDualVert R fplus[f₁]!).2 < B + 1)
    (hq2B : (triDualVert R fplus[f₂]!).2 < B + 1) :
    upperHitA R[v]! R[w]! B < upperHitA R[u]! R[v]! B := by
  have hmc1 := hHull.2.1 v u (by simpa using (by omega : v < R.size)) (by simpa using hu) hvu
  have hmc2 := hHull.2.1 w v (by simpa using (by omega : w < R.size))
    (by simpa using (by omega : v < R.size)) hwv
  simp only [Array.getElem_toList] at hmc1 hmc2
  rw [← getElem!_pos R v (by omega), ← getElem!_pos R u hu] at hmc1
  rw [← getElem!_pos R w (by omega), ← getElem!_pos R v (by omega)] at hmc2
  set A_tmp := max (upperHitA R[u]! R[v]! B) (upperHitA R[v]! R[w]! B) + 1
  have hA1 : upperHitA R[u]! R[v]! B < A_tmp + 1 := by
    have := le_max_left (upperHitA R[u]! R[v]! B) (upperHitA R[v]! R[w]! B)
    dsimp only [A_tmp]; linarith
  have hA2 : upperHitA R[v]! R[w]! B < A_tmp + 1 := by
    have := le_max_right (upperHitA R[u]! R[v]! B) (upperHitA R[v]! R[w]! B)
    dsimp only [A_tmp]; linarith
  have hmax1 := upperBdyPt_global_max hHull hf_in hf_pos hf_mem htw_none hf₁ he₁ hvu hu hed₁ hnone₁
    hq1B (A := A_tmp) hA1
  have hmax2 := upperBdyPt_global_max hHull hf_in hf_pos hf_mem htw_none hf₂ he₂ hwv (by omega)
    hed₂ hnone₂ hq2B (A := A_tmp) hA2
  -- Evaluate `diagramFn R[w]! - diagramFn R[v]!` at `a₁ = upperHitA R[u]! R[v]! B`:
  have hlin : ∀ a : ℝ,
      diagramFn R[w]! (a, B + 1) - diagramFn R[v]! (a, B + 1) =
        (R[v]!.2 - R[w]!.2) * (a - upperHitA R[v]! R[w]! B) := fun a ↦ by
    have hne : R[w]!.2 - R[v]!.2 ≠ 0 := by linarith [hmc2.2]
    simp only [diagramFn_eq, upperHitA]; field_simp [hne]; ring
  have hw_le : diagramFn R[w]! (upperHitA R[u]! R[v]! B, B + 1) ≤
      diagramFn R[v]! (upperHitA R[u]! R[v]! B, B + 1) := by
    have h1 := hmax1.1 w (by omega)
    have h2 := hmax1.2.1
    linarith
  have hle : upperHitA R[v]! R[w]! B ≤ upperHitA R[u]! R[v]! B := by
    have h1 := hlin (upperHitA R[u]! R[v]! B)
    have hneg : R[v]!.2 - R[w]!.2 < 0 := by linarith [hmc2.2]
    nlinarith
  -- Rule out equality `upperHitA R[v]! R[w]! B = upperHitA R[u]! R[v]! B`!
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    set q0 : Point2D := (upperHitA R[u]! R[v]! B, B + 1)
    have htie_uv : diagramFn R[u]! q0 = diagramFn R[v]! q0 := hmax1.2.1
    have htie_vw : diagramFn R[v]! q0 = diagramFn R[w]! q0 := by
      have := hmax2.2.1; rwa [heq] at this
    -- At `q0`, `u, v, w` are ALL tied! Now check `cross2D (dual2D R[w]!) (dual2D R[v]!) (dual2D
    -- R[u]!)`:
    -- By `unpertHull_all_nonneg` on `e₁ = (u, v)`, `0 ≤ cross2D u v w`.
    -- By `unpertHull_all_nonneg` on `e₂ = (v, w)`, `0 ≤ cross2D v w u = cross2D u v w`.
    -- Wait: from `q_hit = q₁ + lam₁ * (x_u - x_v, y_v - y_u)`, `diagramFn R[w]! q0 = diagramFn
    -- R[u]! q0`
    -- forces `cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[w]!) = 0`!
    set q1 := triDualVert R fplus[f₁]!
    have hheq1 := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f₁ hf₁))
    change diagramFn R[fplus[f₁]!.2.1]! q1 = diagramFn R[fplus[f₁]!.1]! q1 ∧
      diagramFn R[fplus[f₁]!.2.2]! q1 = diagramFn R[fplus[f₁]!.1]! q1 at hheq1
    have huv1 : diagramFn R[u]! q1 = diagramFn R[fplus[f₁]!.1]! q1 ∧
        diagramFn R[v]! q1 = diagramFn R[fplus[f₁]!.1]! q1 := by
      rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
        simp only [triEdge_eq, Prod.mk.injEq] at hed₁
      · rw [← hed₁.1, ← hed₁.2]; exact ⟨rfl, hheq1.1⟩
      · rw [← hed₁.1, ← hed₁.2]; exact ⟨hheq1.1, hheq1.2⟩
      · rw [← hed₁.1, ← hed₁.2]; exact ⟨hheq1.2, rfl⟩
    have hray1 := upperHitA_eq_ray_pt (B := B) hmc1.2 (huv1.1.trans huv1.2.symm)
    set lam1 := (B + 1 - q1.2) / (R[v]!.2 - R[u]!.2)
    have hlam1_pos : 0 < lam1 := div_pos (by linarith) (by linarith [hmc1.2])
    have hdiff := diagramFn_sub_along_ray R[u]! R[v]! R[w]! q1 lam1
    dsimp only at hdiff hray1; rw [← hray1] at hdiff
    have hgm := dualVert_global_max hHull (hf_in f₁ hf₁) (hf_pos f₁ hf₁) w (by omega)
    change diagramFn R[w]! q1 ≤ diagramFn R[fplus[f₁]!.1]! q1 at hgm
    have hsup :=
      unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf₁ he₁ hnone₁ w (by omega)
    rw [hed₁] at hsup
    have hzero : lam1 * cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[w]!) = 0 := by
      have : 0 ≤ lam1 * cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[w]!) :=
        mul_nonneg hlam1_pos.le hsup
      linarith [huv1.1]
    have hcol : cross2D (dual2D R[w]!) (dual2D R[v]!) (dual2D R[u]!) = 0 := by
      have h0 := (mul_eq_zero.mp hzero).resolve_left hlam1_pos.ne'
      simp only [cross2D_eq] at h0 ⊢; linarith
    have hstr := collinear_diagramFn_strict_gt hmc2.1 hmc1.1 hmc1.2 hmc2.2 hcol q0
    dsimp only at hstr
    rw [← htie_vw, ← htie_uv] at hstr
    linarith

/-- Properties of `lowerHypPt R[u]! R[v]!` for a lower-hull edge `(u → v)` (`u < v`): lies on the
open hypotenuse `((1, 0), (0, 1))`, with `u` and `v` globally maximizing `ellMax`. -/
theorem lowerHypPt_global_max {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    {f e u v : ℕ} (hf : f < fplus.size) (he : e < 3)
    (huv : u < v) (hv : v < R.size)
    (hed : triEdge fplus[f]! e = (u, v)) (hnone : twins[3 * f + e]! = none) (A B : ℝ) :
    let H := lowerHypPt R[u]! R[v]!
    0 < H.1 ∧ 0 < H.2 ∧ H.1 + H.2 = 1 ∧
    (∀ m < R.size, ellMax A B R[m]! H ≤ ellMax A B R[u]! H) ∧
    ellMax A B R[u]! H = ellMax A B R[v]! H := by
  have hmc := hHull.2.1 u v (by simpa using (by omega : u < R.size)) (by simpa using hv) huv
  simp only [Array.getElem_toList] at hmc
  rw [← getElem!_pos R u (by omega), ← getElem!_pos R v hv] at hmc
  have hS : 0 < (R[v]!.1 - R[u]!.1) + (R[u]!.2 - R[v]!.2) := by linarith [hmc.1, hmc.2]
  refine ⟨div_pos (by linarith [hmc.1]) hS, div_pos (by linarith [hmc.2]) hS, ?_, ?_, ?_⟩
  · simp only [lowerHypPt]; field_simp [hS.ne']
  · intro m hm
    have hsup := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf he hnone m hm
    rw [hed] at hsup
    have hid := ellMax_sub_at_hyp (A := A) (B := B) R[u]! R[v]! R[m]! hS.ne'
    dsimp only at hid
    change ((R[v]!.1 - R[u]!.1) + (R[u]!.2 - R[v]!.2)) *
      (ellMax A B R[u]! (lowerHypPt R[u]! R[v]!) -
        ellMax A B R[m]! (lowerHypPt R[u]! R[v]!)) = _ at hid
    have hnn : 0 ≤ ellMax A B R[u]! (lowerHypPt R[u]! R[v]!) -
        ellMax A B R[m]! (lowerHypPt R[u]! R[v]!) :=
      nonneg_of_mul_nonneg_right (by linarith) hS
    linarith
  · have hid := ellMax_sub_at_hyp (A := A) (B := B) R[u]! R[v]! R[v]! hS.ne'
    dsimp only at hid
    change ((R[v]!.1 - R[u]!.1) + (R[u]!.2 - R[v]!.2)) *
      (ellMax A B R[u]! (lowerHypPt R[u]! R[v]!) -
        ellMax A B R[v]! (lowerHypPt R[u]! R[v]!)) = _ at hid
    have h0 : cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[v]!) = 0 := by
      simp only [cross2D_eq]; ring
    rw [h0] at hid
    have := (mul_eq_zero.mp hid).resolve_left hS.ne'
    linarith

/-- Along two consecutive lower-hull edges `(u → v)` and `(v → w)` (`u < v < w`), `lowerHypPt` has
non-increasing `x`-coordinate (`H_2.1 ≤ H_1.1`), with equality iff `u, v, w` are collinear in
`dual2D`. -/
theorem lowerHypPt_anti {r_u r_v r_w : Point2D}
    (hx1 : r_u.1 < r_v.1) (hx2 : r_v.1 < r_w.1) (hy1 : r_v.2 < r_u.2) (hy2 : r_w.2 < r_v.2)
    (hconv : 0 ≤ cross2D (dual2D r_u) (dual2D r_v) (dual2D r_w)) :
    (lowerHypPt r_v r_w).1 ≤ (lowerHypPt r_u r_v).1 ∧
    (lowerHypPt r_u r_v = lowerHypPt r_v r_w ↔
      cross2D (dual2D r_u) (dual2D r_v) (dual2D r_w) = 0) := by
  set S1 := (r_v.1 - r_u.1) + (r_u.2 - r_v.2)
  set S2 := (r_w.1 - r_v.1) + (r_v.2 - r_w.2)
  have hS1 : 0 < S1 := by dsimp only [S1]; linarith
  have hS2 : 0 < S2 := by dsimp only [S2]; linarith
  have hdiff : (lowerHypPt r_u r_v).1 - (lowerHypPt r_v r_w).1 =
      cross2D (dual2D r_u) (dual2D r_v) (dual2D r_w) / (S1 * S2) := by
    simp only [lowerHypPt, cross2D_eq, dual2D_eq, S1, S2] at hS1 hS2 ⊢
    field_simp [hS1.ne', hS2.ne']; ring
  have hle : (lowerHypPt r_v r_w).1 ≤ (lowerHypPt r_u r_v).1 := by
    have : 0 ≤ (lowerHypPt r_u r_v).1 - (lowerHypPt r_v r_w).1 := by
      rw [hdiff]; exact div_nonneg hconv (mul_pos hS1 hS2).le
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hx := congrArg Prod.fst heq
    rw [sub_eq_zero.mpr hx] at hdiff
    exact (div_eq_zero_iff.mp hdiff.symm).resolve_right (mul_pos hS1 hS2).ne'
  · intro hcol
    have hx : (lowerHypPt r_u r_v).1 = (lowerHypPt r_v r_w).1 := by
      rw [hcol, zero_div] at hdiff; linarith
    have hs1 : (lowerHypPt r_u r_v).1 + (lowerHypPt r_u r_v).2 = 1 := by
      simp only [lowerHypPt]; field_simp [hS1.ne']
    have hs2 : (lowerHypPt r_v r_w).1 + (lowerHypPt r_v r_w).2 = 1 := by
      simp only [lowerHypPt]; field_simp [hS2.ne']
    exact Prod.ext hx (by linarith)

/-- Corner `V₁ = (1, 0)` optimality: `R[0]!` maximizes `ellMax A B` over all `m < R.size`. -/
theorem ellMax_V1_opt {R : Array Point2D} (hchain : IsMaximalChain R.toList) (hk : 0 < R.size)
    (A B : ℝ) : ∀ m < R.size, ellMax A B R[m]! (1, 0) ≤ ellMax A B R[0]! (1, 0) := by
  intro m hm
  simp only [ellMax_eq, mul_one, mul_zero, add_zero, sub_self]
  by_cases hm0 : m = 0
  · subst hm0; exact le_rfl
  · have h := hchain 0 m (by simpa using hk) (by simpa using hm) (by omega)
    simp only [Array.getElem_toList] at h
    rw [← getElem!_pos R 0 hk, ← getElem!_pos R m hm] at h
    linarith [h.2]

/-- Corner `V₂ = (0, 1)` optimality: `R[R.size - 1]!` maximizes `ellMax A B` over all `m < R.size`.
-/
theorem ellMax_V2_opt {R : Array Point2D} (hchain : IsMaximalChain R.toList) (hk : 0 < R.size)
    (A B : ℝ) :
    ∀ m < R.size, ellMax A B R[m]! (0, 1) ≤ ellMax A B R[R.size - 1]! (0, 1) := by
  intro m hm
  simp only [ellMax_eq, mul_one, mul_zero, zero_add, sub_zero, sub_self, add_zero]
  by_cases hml : m = R.size - 1
  · subst hml; exact le_rfl
  · have h := hchain m (R.size - 1) (by simpa using hm) (by simpa using (by omega : R.size -
    1 < R.size))
      (by omega)
    simp only [Array.getElem_toList] at h
    rw [← getElem!_pos R m hm, ← getElem!_pos R (R.size - 1) (by omega)] at h
    linarith [h.1]

/-- Corner `V₀ = (0, 0)` optimality: `R[R.size - 1]!` maximizes `ellMax A B` over all `m < R.size`
whenever `A + 1 > upperHitA` of the first upper-hull edge `(R.size - 1 → v)` and `B + 1` exceeds its
dual vertex's `y`-coordinate. -/
theorem ellMax_V0_opt {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    {f e v : ℕ} (hk : 2 ≤ R.size) (hf : f < fplus.size) (he : e < 3)
    (hv : v < R.size - 1)
    (hed : triEdge fplus[f]! e = (R.size - 1, v)) (hnone : twins[3 * f + e]! = none)
    {A B : ℝ} (hqB : (triDualVert R fplus[f]!).2 < B + 1)
    (haA : upperHitA R[R.size - 1]! R[v]! B < A + 1) :
    ∀ m < R.size, ellMax A B R[m]! (0, 0) ≤ ellMax A B R[R.size - 1]! (0, 0) := by
  have hmax0 := upperBdyPt_global_max hHull hf_in hf_pos hf_mem htw_none hf he hv (by omega)
    hed hnone hqB haA
  intro m hm
  by_cases hml : m = R.size - 1
  · subst hml; exact le_rfl
  · have hmc := hHull.2.1 m (R.size - 1) (by simpa using hm)
      (by simpa using (by omega : R.size - 1 < R.size)) (by omega)
    simp only [Array.getElem_toList] at hmc
    rw [← getElem!_pos R m hm, ← getElem!_pos R (R.size - 1) (by omega)] at hmc
    have h1 := hmax0.1 m hm
    have hid : ellMax A B R[R.size - 1]! (0, 0) - ellMax A B R[m]! (0, 0) =
        (diagramFn R[R.size - 1]! (upperHitA R[R.size - 1]! R[v]! B, B + 1) -
          diagramFn R[m]! (upperHitA R[R.size - 1]! R[v]! B, B + 1)) +
        (R[m]!.2 - R[R.size - 1]!.2) * (A + 1 - upperHitA R[R.size - 1]! R[v]! B) := by
      simp only [ellMax_eq, diagramFn_eq]; ring
    have hpos : 0 < (R[m]!.2 - R[R.size - 1]!.2) * (A + 1 - upperHitA R[R.size - 1]! R[v]! B) :=
      mul_pos (by linarith [hmc.2]) (by linarith)
    linarith

/-! ### Section 2: Uniqueness of 3-site `ellMax` ties & strict cell-fan convexity -/

/-- **Uniqueness of Non-Collinear 3-Site `ellMax` Ties**: if
`cross2D (dual2D r_a) (dual2D r_b) (dual2D r_c) ≠ 0`,
there is at most ONE point `P ∈ ℝ²` where `ellMax A B r_a P = ellMax A B r_b P = ellMax A B r_c P`.
-/
theorem ellMax_eq_three_unique {A B : ℝ} {r_a r_b r_c P₁ P₂ : Point2D}
    (hD : cross2D (dual2D r_a) (dual2D r_b) (dual2D r_c) ≠ 0)
    (h1b : ellMax A B r_b P₁ = ellMax A B r_a P₁)
    (h1c : ellMax A B r_c P₁ = ellMax A B r_a P₁)
    (h2b : ellMax A B r_b P₂ = ellMax A B r_a P₂)
    (h2c : ellMax A B r_c P₂ = ellMax A B r_a P₂) : P₁ = P₂ := by
  have hnot_hyp : ∀ P : Point2D,
      ellMax A B r_b P = ellMax A B r_a P → ellMax A B r_c P = ellMax A B r_a P →
      1 - P.1 - P.2 ≠ 0 := by
    intro P hpb hpc hw0
    have hp2 : P.2 = 1 - P.1 := by linarith
    simp only [ellMax_eq, hp2] at hpb hpc
    have he1 : (r_b.2 - r_a.2) * P.1 + (r_b.1 - r_a.1) * (1 - P.1) = 0 := by linarith
    have he2 : (r_c.2 - r_a.2) * P.1 + (r_c.1 - r_a.1) * (1 - P.1) = 0 := by linarith
    have hdet : cross2D (dual2D r_a) (dual2D r_b) (dual2D r_c) * P.1 = 0 ∧
        cross2D (dual2D r_a) (dual2D r_b) (dual2D r_c) * (1 - P.1) = 0 := by
      simp only [cross2D_eq, dual2D_eq]
      constructor
      · linear_combination (r_c.1 - r_a.1) * he1 - (r_b.1 - r_a.1) * he2
      · linear_combination (r_b.2 - r_a.2) * he2 - (r_c.2 - r_a.2) * he1
    have h0a := (mul_eq_zero.mp hdet.1).resolve_left hD
    have h0b := (mul_eq_zero.mp hdet.2).resolve_left hD
    linarith
  have hw1 : 1 - P₁.1 - P₁.2 ≠ 0 := hnot_hyp P₁ h1b h1c
  have hw2 : 1 - P₂.1 - P₂.2 ≠ 0 := hnot_hyp P₂ h2b h2c
  -- Invert `projQ`: `q_k = (A + 1 - P_k.1 / w_k, B + 1 - P_k.2 / w_k)`:
  let invP (P : Point2D) : Point2D :=
    (A + 1 - P.1 / (1 - P.1 - P.2), B + 1 - P.2 / (1 - P.1 - P.2))
  have hinv_proj : ∀ P : Point2D, 1 - P.1 - P.2 ≠ 0 →
      projDenom A B (invP P) ≠ 0 ∧ projQ A B (invP P) = P := by
    intro P hw
    have hpd : projDenom A B (invP P) = 1 / (1 - P.1 - P.2) := by
      simp only [projDenom_eq, invP]; field_simp [hw]; ring
    refine ⟨by rw [hpd]; exact div_ne_zero one_ne_zero hw, ?_⟩
    apply Prod.ext <;> (simp only [projQ_eq, invP]; field_simp [hw]; ring)
  have hinv1 := hinv_proj P₁ hw1
  have hinv2 := hinv_proj P₂ hw2
  have hdiag1 : diagramFn r_b (invP P₁) = diagramFn r_a (invP P₁) ∧
      diagramFn r_c (invP P₁) = diagramFn r_a (invP P₁) := by
    have hb := ellMax_sub_eq_diagramFn_sub (A := A) (B := B) r_b r_a (invP P₁) hinv1.1
    have hc := ellMax_sub_eq_diagramFn_sub (A := A) (B := B) r_c r_a (invP P₁) hinv1.1
    rw [hinv1.2, h1b, sub_self, mul_zero] at hb
    rw [hinv1.2, h1c, sub_self, mul_zero] at hc
    exact ⟨by linarith, by linarith⟩
  have hdiag2 : diagramFn r_b (invP P₂) = diagramFn r_a (invP P₂) ∧
      diagramFn r_c (invP P₂) = diagramFn r_a (invP P₂) := by
    have hb := ellMax_sub_eq_diagramFn_sub (A := A) (B := B) r_b r_a (invP P₂) hinv2.1
    have hc := ellMax_sub_eq_diagramFn_sub (A := A) (B := B) r_c r_a (invP P₂) hinv2.1
    rw [hinv2.2, h2b, sub_self, mul_zero] at hb
    rw [hinv2.2, h2c, sub_self, mul_zero] at hc
    exact ⟨by linarith, by linarith⟩
  have hq1 := eq_dualVert_of_diagramFn_eq hD hdiag1.1.symm hdiag1.2.symm
  have hq2 := eq_dualVert_of_diagramFn_eq hD hdiag2.1.symm hdiag2.2.symm
  rw [← hinv1.2, ← hinv2.2, hq1, hq2]

/-- An interior dual vertex `P_mid = projQ A B (triDualVert R fplus[f]!)` of site `i` CANNOT be a
strict convex combination of two distinct points `P₁, P₂` where `R[i]!` maximizes `ellMax`. -/
theorem dualVert_not_strict_between {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {A B : ℝ} {i f : ℕ} (hf : f < fplus.size)
    (hpd : projDenom A B (triDualVert R fplus[f]!) ≠ 0)
    (htie_i : diagramFn R[i]! (triDualVert R fplus[f]!) =
      diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!))
    {P₁ P₂ : Point2D} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hopt1 : ∀ m < R.size, ellMax A B R[m]! P₁ ≤ ellMax A B R[i]! P₁)
    (hopt2 : ∀ m < R.size, ellMax A B R[m]! P₂ ≤ ellMax A B R[i]! P₂)
    (hmid : projQ A B (triDualVert R fplus[f]!) =
      ((1 - α) * P₁.1 + α * P₂.1, (1 - α) * P₁.2 + α * P₂.2)) :
    P₁ = P₂ := by
  set a := fplus[f]!.1; set b := fplus[f]!.2.1; set c := fplus[f]!.2.2
  set q := triDualVert R fplus[f]!
  set Pm := projQ A B q
  have htf := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
  have heq := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f hf))
  change diagramFn R[b]! q = diagramFn R[a]! q ∧ diagramFn R[c]! q = diagramFn R[a]! q at heq
  have htie_ell : ∀ m : ℕ, diagramFn R[m]! q = diagramFn R[i]! q →
      ellMax A B R[m]! Pm = ellMax A B R[i]! Pm := by
    intro m hm
    have h1 := ellMax_sub_eq_diagramFn_sub (A := A) (B := B) R[m]! R[i]! q hpd
    rw [hm, sub_self] at h1
    have := (mul_eq_zero.mp h1).resolve_left hpd
    linarith
  have hforce : ∀ m < R.size, diagramFn R[m]! q = diagramFn R[i]! q →
      ellMax A B R[m]! P₁ = ellMax A B R[i]! P₁ ∧
      ellMax A B R[m]! P₂ = ellMax A B R[i]! P₂ := by
    intro m hm hmq
    have haff : (ellMax A B R[i]! Pm - ellMax A B R[m]! Pm) =
        (1 - α) * (ellMax A B R[i]! P₁ - ellMax A B R[m]! P₁) +
        α * (ellMax A B R[i]! P₂ - ellMax A B R[m]! P₂) := by
      have hx := congrArg Prod.fst hmid; have hy := congrArg Prod.snd hmid
      dsimp only at hx hy
      simp only [ellMax_eq, Pm]; rw [hx, hy]; ring
    have hz : ellMax A B R[i]! Pm - ellMax A B R[m]! Pm = 0 := by
      linarith [htie_ell m hmq]
    have h1 : 0 ≤ ellMax A B R[i]! P₁ - ellMax A B R[m]! P₁ := by linarith [hopt1 m hm]
    have h2 : 0 ≤ ellMax A B R[i]! P₂ - ellMax A B R[m]! P₂ := by linarith [hopt2 m hm]
    exact ⟨by nlinarith, by nlinarith⟩
  have ha_eq := hforce a htf.1 htie_i.symm
  have hb_eq := hforce b htf.2.1 (heq.1.trans htie_i.symm)
  have hc_eq := hforce c htf.2.2.1 (heq.2.trans htie_i.symm)
  exact ellMax_eq_three_unique (ne_of_gt (hf_pos f hf))
    (hb_eq.1.trans ha_eq.1.symm) (hc_eq.1.trans ha_eq.1.symm)
    (hb_eq.2.trans ha_eq.2.symm) (hc_eq.2.trans ha_eq.2.symm)

/-- Contract for each directed edge `(P, Q)` of a projective cell polygon of site `i`. -/
@[expose] def IsValidCellEdge (R : Array Point2D) (A B : ℝ) (i : ℕ) (P Q : Point2D) : Prop :=
  P ≠ Q ∧
  (∀ X ∈ ClosedTri (0, 0) (1, 0) (0, 1),
    (∀ m < R.size, ellMax A B R[m]! X ≤ ellMax A B R[i]! X) → 0 ≤ cross2D P Q X) ∧
  (P ∈ OpenTri (0, 0) (1, 0) (0, 1) ∨ Q ∈ OpenTri (0, 0) (1, 0) (0, 1) ∨
    ∀ O ∈ OpenTri (0, 0) (1, 0) (0, 1), 0 < cross2D O P Q)

/-- Any three collinear distinct points `(O, P, Q)` have one lying strictly between the other two.
-/
private theorem collinear_strict_between {O P Q : Point2D}
    (hOP : O ≠ P) (hPQ : P ≠ Q) (hQO : Q ≠ O) (hcol : cross2D O P Q = 0) :
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ O = ((1 - α) * P.1 + α * Q.1, (1 - α) * P.2 + α * Q.2)) ∨
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ P = ((1 - α) * O.1 + α * Q.1, (1 - α) * O.2 + α * Q.2)) ∨
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ Q = ((1 - α) * O.1 + α * P.1, (1 - α) * O.2 + α * P.2)) := by
  simp only [cross2D_eq] at hcol
  -- Pick coordinate where `P - O` is nonzero:
  by_cases hx : P.1 ≠ O.1
  · have hdx : P.1 - O.1 ≠ 0 := sub_ne_zero.mpr hx
    set t := (Q.1 - O.1) / (P.1 - O.1)
    have hqx : Q.1 = (1 - t) * O.1 + t * P.1 := by dsimp only [t]; field_simp [hdx]; ring
    have hqy : Q.2 = (1 - t) * O.2 + t * P.2 := by
      have : (P.1 - O.1) * (Q.2 - ((1 - t) * O.2 + t * P.2)) = 0 := by
        dsimp only [t]; field_simp [hdx]; linear_combination hcol
      linarith [(mul_eq_zero.mp this).resolve_left hdx]
    have ht0 : t ≠ 0 := fun h ↦ hQO (Prod.ext (by rw [hqx, h]; ring) (by rw [hqy, h]; ring))
    have ht1 : t ≠ 1 := fun h ↦ hPQ (Prod.ext (by rw [hqx, h]; ring) (by rw [hqy, h]; ring)).symm
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · left
      refine ⟨1 / (1 -
        t), div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith),
        Prod.ext ?_ ?_⟩
      · rw [hqx]; field_simp [(by linarith : 1 - t ≠ 0)]; ring
      · rw [hqy]; field_simp [(by linarith : 1 - t ≠ 0)]; ring
    · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
      · right; right; exact ⟨t, ht_pos, ht_lt1, Prod.ext hqx hqy⟩
      · right; left
        refine ⟨1 / t, div_pos one_pos ht_pos, (div_lt_one ht_pos).mpr ht_gt1, Prod.ext ?_ ?_⟩
        · rw [hqx]; field_simp [ht_pos.ne']; ring
        · rw [hqy]; field_simp [ht_pos.ne']; ring
  · push Not at hx
    have hdy : P.2 - O.2 ≠ 0 := by
      intro hy; exact hOP (Prod.ext hx.symm (by linarith))
    set t := (Q.2 - O.2) / (P.2 - O.2)
    have hqy : Q.2 = (1 - t) * O.2 + t * P.2 := by dsimp only [t]; field_simp [hdy]; ring
    have hqx : Q.1 = (1 - t) * O.1 + t * P.1 := by
      have : (P.2 - O.2) * (Q.1 - O.1) = 0 := by rw [hx] at hcol; linarith
      have hqo1 : Q.1 = O.1 := by linarith [(mul_eq_zero.mp this).resolve_left hdy]
      rw [hqo1, hx]; ring
    have ht0 : t ≠ 0 := fun h ↦ hQO (Prod.ext (by rw [hqx, h]; ring) (by rw [hqy, h]; ring))
    have ht1 : t ≠ 1 := fun h ↦ hPQ (Prod.ext (by rw [hqx, h]; ring) (by rw [hqy, h]; ring)).symm
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · left
      refine ⟨1 / (1 -
        t), div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith),
        Prod.ext ?_ ?_⟩
      · rw [hqx]; field_simp [(by linarith : 1 - t ≠ 0)]; ring
      · rw [hqy]; field_simp [(by linarith : 1 - t ≠ 0)]; ring
    · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
      · right; right; exact ⟨t, ht_pos, ht_lt1, Prod.ext hqx hqy⟩
      · right; left
        refine ⟨1 / t, div_pos one_pos ht_pos, (div_lt_one ht_pos).mpr ht_gt1, Prod.ext ?_ ?_⟩
        · rw [hqx]; field_simp [ht_pos.ne']; ring
        · rw [hqy]; field_simp [ht_pos.ne']; ring

/-- Convexity of `OpenTri (0, 0) (1, 0) (0, 1)`. -/
private theorem openDelta_convex {P Q : Point2D} {α : ℝ}
    (hP : P ∈ OpenTri (0, 0) (1, 0) (0, 1)) (hQ : Q ∈ OpenTri (0, 0) (1, 0) (0, 1))
    (hα0 : 0 < α) (hα1 : α < 1) :
    ((1 - α) * P.1 + α * Q.1, (1 - α) * P.2 + α * Q.2) ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
  simp only [openTri_eq, Set.mem_ofPred_eq, cross2D_eq] at hP hQ ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Strict Cell-Fan Positivity**: for any cell vertex sequence `pts` (`3 ≤ pts.length`,
`pts.Nodup`) whose vertices lie in `ClosedTri Δ₁`, are globally `ellMax`-optimal for site `i`,
every vertex in `OpenTri Δ₁` is a merged dual vertex of site `i`, `pts[0] ∈ OpenTri Δ₁`, and every
consecutive edge satisfies `IsValidCellEdge`, EVERY fan triangle `(pts[0], pts[r], pts[r+1])`
(`1 ≤ r`, `r + 1 < pts.length`) is strictly CCW (`0 < cross2D pts[0] pts[r] pts[r+1]`). -/
theorem cellPoly_fanTris_pos {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {A B : ℝ} {i : ℕ} {pts : List Point2D} (hlen : 3 ≤ pts.length) (hnd : pts.Nodup)
    (hclosed : ∀ P ∈ pts, P ∈ ClosedTri (0, 0) (1, 0) (0, 1))
    (hopt : ∀ P ∈ pts, ∀ m < R.size, ellMax A B R[m]! P ≤ ellMax A B R[i]! P)
    (hint_dv : ∀ P ∈ pts, P ∈ OpenTri (0, 0) (1, 0) (0, 1) →
      ∃ f < fplus.size, projDenom A B (triDualVert R fplus[f]!) ≠ 0 ∧
        P = projQ A B (triDualVert R fplus[f]!) ∧
        diagramFn R[i]! (triDualVert R fplus[f]!) =
          diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!))
    (h0_open : pts[0]'(by omega) ∈ OpenTri (0, 0) (1, 0) (0, 1))
    (hedges : ∀ r (hr : r < pts.length),
      IsValidCellEdge R A B i pts[r] (pts[(r + 1) % pts.length]'(Nat.mod_lt _ (by omega)))) :
    ∀ r (_hr1 : 1 ≤ r) (hr2 : r + 1 < pts.length),
      (0 : ℝ) < cross2D (pts[0]'(by omega)) (pts[r]'(by omega)) (pts[r + 1]'hr2) := by
  intro r _hr1 hr2
  set O := pts[0]'(by omega)
  set P := pts[r]'(by omega)
  set Q := pts[r + 1]'hr2
  have hO_in : O ∈ pts := List.getElem_mem (by omega)
  have hP_in : P ∈ pts := List.getElem_mem (by omega)
  have hQ_in : Q ∈ pts := List.getElem_mem hr2
  have hOP : O ≠ P := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have hPQ : P ≠ Q := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have hQO : Q ≠ O := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have hedge := hedges r (by omega)
  have hmod : pts[(r + 1) % pts.length]'(Nat.mod_lt _ (by omega)) = Q := by
    congr 1; exact Nat.mod_eq_of_lt hr2
  rw [hmod] at hedge
  have hnn : (0 : ℝ) ≤ cross2D O P Q := by
    rw [cross2D_cyc]
    exact hedge.2.1 O (hclosed O hO_in) (hopt O hO_in)
  rcases hedge.2.2 with hPopen | hQopen | hbdy_pos
  · rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso
      rcases collinear_strict_between hOP hPQ hQO heq.symm with
        ⟨α, hα0, hα1, hO⟩ | ⟨α, hα0, hα1, hP⟩ | ⟨α, hα0, hα1, hQ⟩
      · obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv O hO_in h0_open
        rw [hfeq] at hO
        exact hPQ (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
          (hopt P hP_in) (hopt Q hQ_in) hO)
      · obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv P hP_in hPopen
        rw [hfeq] at hP
        exact hQO.symm (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
          (hopt O hO_in) (hopt Q hQ_in) hP)
      · have hQopen' : Q ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
          rw [hQ]; exact openDelta_convex h0_open hPopen hα0 hα1
        obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv Q hQ_in hQopen'
        rw [hfeq] at hQ
        exact hOP (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
          (hopt O hO_in) (hopt P hP_in) hQ)
  · rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso
      rcases collinear_strict_between hOP hPQ hQO heq.symm with
        ⟨α, hα0, hα1, hO⟩ | ⟨α, hα0, hα1, hP⟩ | ⟨α, hα0, hα1, hQ⟩
      · obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv O hO_in h0_open
        rw [hfeq] at hO
        exact hPQ (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
          (hopt P hP_in) (hopt Q hQ_in) hO)
      · have hPopen' : P ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
          rw [hP]; exact openDelta_convex h0_open hQopen hα0 hα1
        obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv P hP_in hPopen'
        rw [hfeq] at hP
        exact hQO.symm (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
          (hopt O hO_in) (hopt Q hQ_in) hP)
      · obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv Q hQ_in hQopen
        rw [hfeq] at hQ
        exact hOP (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
          (hopt O hO_in) (hopt P hP_in) hQ)
  · exact hbdy_pos O h0_open

/-- Helper: `IsValidCellEdge` for an interior bisector step `starStep twins f e = some (f', e')`
with `compId[f']! ≠ compId[f]!`. -/
theorem validCellEdge_bisector {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {i f e f' e' : ℕ} (hf : f < fplus.size) (he : e < 3)
    (hi : (triEdge fplus[f]! e).1 = i) (hstep : starStep twins f e = some (f', e'))
    (hne_q : triDualVert R fplus[f']! ≠ triDualVert R fplus[f]!)
    {A B : ℝ}
    (hq1A : (triDualVert R fplus[f]!).1 < A + 1) (hq1B : (triDualVert R fplus[f]!).2 < B + 1)
    (hq2A : (triDualVert R fplus[f']!).1 < A + 1) (hq2B : (triDualVert R fplus[f']!).2 < B + 1) :
    IsValidCellEdge R A B i (projQ A B (triDualVert R fplus[f]!))
      (projQ A B (triDualVert R fplus[f']!)) := by
  have hb := bisector_step_nonpos hHull hf_in hf_pos htw_fwd hf he hi hstep
  obtain ⟨hb_lt, _, htie, lam, _, hq'_eq, hlam_neg⟩ := hb
  have hlam : lam < 0 := hlam_neg hne_q
  have hd1 : 0 < projDenom A B (triDualVert R fplus[f]!) := projDenom_pos hq1A hq1B.le
  have hd2 : 0 < projDenom A B (triDualVert R fplus[f']!) := projDenom_pos hq2A hq2B.le
  refine ⟨fun h ↦ hne_q (projQ_inj hd1.ne' hd2.ne' h).symm, fun X _ hopt ↦ ?_,
    Or.inl (projQ_mem_openDelta_lt hq1A hq1B)⟩
  set b := (triEdge fplus[f]! ((e + 2) % 3)).1
  have hid := projQ_cross2D_bisector_eq (A := A) (B := B) htie hd1.ne'
    (by rw [← hq'_eq]; exact hd2.ne') X
  rw [← hq'_eq] at hid
  rw [hid]
  have h1 : ellMax A B R[b]! X - ellMax A B R[i]! X ≤ 0 := by linarith [hopt b hb_lt]
  have h2 : lam / (projDenom A B (triDualVert R fplus[f]!) *
      projDenom A B (triDualVert R fplus[f']!)) < 0 :=
    div_neg_of_neg_of_pos hlam (mul_pos hd1 hd2)
  nlinarith

/-- Helper: `IsValidCellEdge` for upper-hull rays `(P_last → B_j)` (incoming) and `(B_j → P_0)`
(outgoing). -/
theorem validCellEdge_upperRay {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {f e u v : ℕ} (hf : f < fplus.size) (he : e < 3) (hvu : v < u) (hu : u < R.size)
    (hed : triEdge fplus[f]! e = (u, v))
    {A B : ℝ}
    (hqA : (triDualVert R fplus[f]!).1 < A + 1) (hqB : (triDualVert R fplus[f]!).2 < B + 1)
    (haA : upperHitA R[u]! R[v]! B < A + 1) :
    IsValidCellEdge R A B v (projQ A B (triDualVert R fplus[f]!)) (upperBdyPt A B R[u]! R[v]!) ∧
    IsValidCellEdge R A B u (upperBdyPt A B R[u]! R[v]!) (projQ A B (triDualVert R fplus[f]!)) := by
  have hmc := hHull.2.1 v u (by simpa using (by omega : v < R.size)) (by simpa using hu) hvu
  simp only [Array.getElem_toList] at hmc
  rw [← getElem!_pos R v (by omega), ← getElem!_pos R u hu] at hmc
  set q := triDualVert R fplus[f]!
  have heq_f := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f hf))
  change diagramFn R[fplus[f]!.2.1]! q = diagramFn R[fplus[f]!.1]! q ∧
    diagramFn R[fplus[f]!.2.2]! q = diagramFn R[fplus[f]!.1]! q at heq_f
  have htie : diagramFn R[u]! q = diagramFn R[v]! q := by
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      simp only [triEdge_eq, Prod.mk.injEq] at hed
    · rw [← hed.1, ← hed.2]; exact heq_f.1.symm
    · rw [← hed.1, ← hed.2]; linarith
    · rw [← hed.1, ← hed.2]; exact heq_f.2
  have hray := upperHitA_eq_ray_pt (B := B) hmc.2 htie
  set lam := (B + 1 - q.2) / (R[v]!.2 - R[u]!.2)
  have hlam : 0 < lam := div_pos (by linarith) (by linarith [hmc.2])
  have hd1 : 0 < projDenom A B q := projDenom_pos hqA hqB.le
  have hd2 : 0 < projDenom A B (upperHitA R[u]! R[v]! B, B + 1) :=
    (upperBdyPt_coords haA).2.2.2.2
  have hne : projQ A B q ≠ upperBdyPt A B R[u]! R[v]! := by
    intro h; have h1 := projQ_inj hd1.ne' hd2.ne' h
    have hy := congrArg Prod.snd h1; dsimp only at hy; linarith
  have hopen : projQ A B q ∈ OpenTri (0, 0) (1, 0) (0, 1) := projQ_mem_openDelta_lt hqA hqB
  have hid : ∀ X : Point2D, cross2D (projQ A B q) (upperBdyPt A B R[u]! R[v]!) X =
      (lam / (projDenom A B q * projDenom A B (upperHitA R[u]! R[v]! B, B + 1))) *
      (ellMax A B R[v]! X - ellMax A B R[u]! X) := fun X ↦ by
    have h := projQ_cross2D_bisector_eq (A := A) (B := B) htie hd1.ne'
      (by rw [← hray]; exact hd2.ne') X
    dsimp only [upperBdyPt]; rwa [← hray] at h
  have hfac : 0 < lam / (projDenom A B q * projDenom A B (upperHitA R[u]! R[v]! B, B + 1)) :=
    div_pos hlam (mul_pos hd1 hd2)
  refine ⟨⟨hne, fun X _ hopt ↦ ?_, Or.inl hopen⟩, ⟨hne.symm, fun X _ hopt ↦ ?_,
    Or.inr (Or.inl hopen)⟩⟩
  · rw [hid X]; exact mul_nonneg hfac.le (by linarith [hopt u hu])
  · have hswap : cross2D (upperBdyPt A B R[u]! R[v]!) (projQ A B q) X =
        -cross2D (projQ A B q) (upperBdyPt A B R[u]! R[v]!) X := by
      simp only [cross2D_eq]; ring
    rw [hswap, hid X]; nlinarith [hopt v (by omega)]

/-- Helper: `IsValidCellEdge` for lower-hull rays `(P_last → H_j)` (incoming) and `(H_j → P_0)`
(outgoing). -/
theorem validCellEdge_lowerRay {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {f e u v : ℕ} (hf : f < fplus.size) (he : e < 3) (huv : u < v) (hv : v < R.size)
    (hed : triEdge fplus[f]! e = (u, v))
    {A B : ℝ}
    (hqA : (triDualVert R fplus[f]!).1 < A + 1) (hqB : (triDualVert R fplus[f]!).2 < B + 1) :
    IsValidCellEdge R A B v (projQ A B (triDualVert R fplus[f]!)) (lowerHypPt R[u]! R[v]!) ∧
    IsValidCellEdge R A B u (lowerHypPt R[u]! R[v]!) (projQ A B (triDualVert R fplus[f]!)) := by
  have hmc := hHull.2.1 u v (by simpa using (by omega : u < R.size)) (by simpa using hv) huv
  simp only [Array.getElem_toList] at hmc
  rw [← getElem!_pos R u (by omega), ← getElem!_pos R v hv] at hmc
  set q := triDualVert R fplus[f]!
  have heq_f := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f hf))
  change diagramFn R[fplus[f]!.2.1]! q = diagramFn R[fplus[f]!.1]! q ∧
    diagramFn R[fplus[f]!.2.2]! q = diagramFn R[fplus[f]!.1]! q at heq_f
  have htie : diagramFn R[u]! q = diagramFn R[v]! q := by
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      simp only [triEdge_eq, Prod.mk.injEq] at hed
    · rw [← hed.1, ← hed.2]; exact heq_f.1.symm
    · rw [← hed.1, ← hed.2]; linarith
    · rw [← hed.1, ← hed.2]; exact heq_f.2
  have hS : 0 < (R[v]!.1 - R[u]!.1) + (R[u]!.2 - R[v]!.2) := by linarith [hmc.1, hmc.2]
  have hd1 : 0 < projDenom A B q := projDenom_pos hqA hqB.le
  have hopen : projQ A B q ∈ OpenTri (0, 0) (1, 0) (0, 1) := projQ_mem_openDelta_lt hqA hqB
  have hne : projQ A B q ≠ lowerHypPt R[u]! R[v]! := by
    intro h
    have hsum : (lowerHypPt R[u]! R[v]!).1 + (lowerHypPt R[u]! R[v]!).2 = 1 := by
      simp only [lowerHypPt]; field_simp [hS.ne']
    have hlt := hopen.2.1
    rw [h] at hlt; simp only [cross2D_eq] at hlt; linarith
  have hid : ∀ X : Point2D, cross2D (projQ A B q) (lowerHypPt R[u]! R[v]!) X =
      (1 / (projDenom A B q * ((R[v]!.1 - R[u]!.1) + (R[u]!.2 - R[v]!.2)))) *
      (ellMax A B R[v]! X - ellMax A B R[u]! X) := fun X ↦
    projQ_cross2D_hyp_ray_eq (A := A) (B := B) htie hd1.ne' hS.ne' X
  have hfac : 0 < 1 / (projDenom A B q * ((R[v]!.1 - R[u]!.1) + (R[u]!.2 - R[v]!.2))) :=
    div_pos one_pos (mul_pos hd1 hS)
  refine ⟨⟨hne, fun X _ hopt ↦ ?_, Or.inl hopen⟩, ⟨hne.symm, fun X _ hopt ↦ ?_,
    Or.inr (Or.inl hopen)⟩⟩
  · rw [hid X]; exact mul_nonneg hfac.le (by linarith [hopt u (by omega)])
  · have hswap : cross2D (lowerHypPt R[u]! R[v]!) (projQ A B q) X =
        -cross2D (projQ A B q) (lowerHypPt R[u]! R[v]!) X := by
      simp only [cross2D_eq]; ring
    rw [hswap, hid X]; nlinarith [hopt v hv]

/-- Helper: `IsValidCellEdge` for any strictly CCW segment on `E_bot`, `E_hyp`, or `E_left`. -/
theorem validCellEdge_bdySeg {R : Array Point2D} {A B : ℝ} {i : ℕ} {P Q : Point2D}
    (hseg : (P.2 = 0 ∧ Q.2 = 0 ∧ P.1 < Q.1) ∨
      (P.1 + P.2 = 1 ∧ Q.1 + Q.2 = 1 ∧ Q.1 < P.1) ∨
      (P = (0, 1) ∧ Q = (0, 0))) :
    IsValidCellEdge R A B i P Q := by
  rcases hseg with ⟨hp2, hq2, hlt⟩ | ⟨hp, hq, hlt⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt, fun X hX _ ↦ ?_,
      Or.inr (Or.inr fun O hO ↦ ?_)⟩
    · have hX2 : 0 ≤ X.2 := by have := hX.1; simp only [cross2D_eq] at this; linarith
      have : cross2D P Q X = (Q.1 - P.1) * X.2 := by simp only [cross2D_eq, hp2, hq2]; ring
      rw [this]; exact mul_nonneg (by linarith) hX2
    · have hO2 : 0 < O.2 := by have := hO.1; simp only [cross2D_eq] at this; linarith
      have : cross2D O P Q = (Q.1 - P.1) * O.2 := by simp only [cross2D_eq, hp2, hq2]; ring
      rw [this]; exact mul_pos (by linarith) hO2
  · refine ⟨fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt, fun X hX _ ↦ ?_,
      Or.inr (Or.inr fun O hO ↦ ?_)⟩
    · have hX1 : 0 ≤ 1 - X.1 - X.2 := by have := hX.2.1; simp only [cross2D_eq] at this; linarith
      have : cross2D P Q X = (P.1 - Q.1) * (1 - X.1 - X.2) := by
        simp only [cross2D_eq]
        have hp' : P.2 = 1 - P.1 := by linarith
        have hq' : Q.2 = 1 - Q.1 := by linarith
        rw [hp', hq']; ring
      rw [this]; exact mul_nonneg (by linarith) hX1
    · have hO1 : 0 < 1 - O.1 - O.2 := by have := hO.2.1; simp only [cross2D_eq] at this; linarith
      have : cross2D O P Q = (P.1 - Q.1) * (1 - O.1 - O.2) := by
        simp only [cross2D_eq]
        have hp' : P.2 = 1 - P.1 := by linarith
        have hq' : Q.2 = 1 - Q.1 := by linarith
        rw [hp', hq']; ring
      rw [this]; exact mul_pos (by linarith) hO1
  · refine ⟨by intro h; have := congrArg Prod.snd h; norm_num at this,
      fun X hX _ ↦ ?_, Or.inr (Or.inr fun O hO ↦ ?_)⟩
    · have hX1 : 0 ≤ X.1 := by have := hX.2.2; simp only [cross2D_eq] at this; linarith
      simp only [cross2D_eq]; linarith
    · have hO1 : 0 < O.1 := by have := hO.2.2; simp only [cross2D_eq] at this; linarith
      simp only [cross2D_eq]; linarith


end

end Papers.arxiv_2007_08123
