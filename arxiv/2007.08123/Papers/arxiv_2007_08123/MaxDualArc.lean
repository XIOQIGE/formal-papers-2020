module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDualOrbit
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coplanar Arc Contiguity & Interior Dual-Star Vertex Lower Bound

Proves that every coplanar component incident to a site `i < R.size` forms a single contiguous arc
in the `starStep` orbit around `i` (`coplanar_orbit_contiguous`), and that every interior site
visits at least 3 distinct merged dual vertices (`interior_star_ge_three_comps`).

## Main results
* `coplanar_orbit_contiguous`: coplanar faces form contiguous linear/cyclic arcs around `i`.
* `interior_star_ge_three_comps`: every interior site has at least 3 distinct dual vertices.
-/

namespace Papers.arxiv_2007_08123

public section
/-- Tangent linear functional `L_i q P`: every site `m ≠ i` tied with `i` at `q` satisfies
`L_i q (dual2D R[m]!) = (R[i].1 - R[m].1) * (R[i].2 - R[m].2) < 0`. -/
private def coplanarTangent (r_i q P : Point2D) : ℝ :=
  (r_i.1 - q.1) * (P.1 - (dual2D r_i).1) + (r_i.2 - q.2) * (P.2 - (dual2D r_i).2)

private theorem coplanarTangent_neg_of_tie {R : Array Point2D} (hM : IsMaximalChain R.toList)
    {i m : ℕ} (hi : i < R.size) (hm : m < R.size) (hne : m ≠ i) {q : Point2D}
    (htie : diagramFn R[m]! q = diagramFn R[i]! q) :
    coplanarTangent R[i]! q (dual2D R[m]!) < 0 := by
  have hid : coplanarTangent R[i]! q (dual2D R[m]!) =
      (R[i]!.1 - R[m]!.1) * (R[i]!.2 - R[m]!.2) + (diagramFn R[i]! q - diagramFn R[m]! q) := by
    simp only [coplanarTangent, dual2D_eq, diagramFn_eq]; ring
  rw [hid, htie, sub_self, add_zero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hM m i (by simpa using hm) (by simpa using hi) hlt
    simp only [Array.getElem_toList] at h
    rw [← getElem!_pos R m hm, ← getElem!_pos R i hi] at h
    exact mul_neg_of_pos_of_neg (by linarith [h.1]) (by linarith [h.2])
  · have h := hM i m (by simpa using hi) (by simpa using hm) hgt
    simp only [Array.getElem_toList] at h
    rw [← getElem!_pos R i hi, ← getElem!_pos R m hm] at h
    exact mul_neg_of_neg_of_pos (by linarith [h.1]) (by linarith [h.2])

/-- Core wedge-coplanarity lemma: if `O = dual2D R[i]!`, `U = dual2D R[u]!`, `V = dual2D R[v]!`
satisfy `0 < cross2D O U V` and all tie at dual vertex `q = triDualVert R fplus[f₁]!`, and a face
`f_mid` has some point `p ∈ OpenTri(O, U, V) ∩ OpenTri(f_mid)`,
  then `triDualVert R fplus[f_mid]! = q`. -/
private theorem coplanar_of_openTri_inter_wedge {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {f₁ f_mid i u v : ℕ} (hf₁ : f₁ < fplus.size) (hf_m : f_mid < fplus.size)
    (hi : i < R.size) (hu : u < R.size) (hv : v < R.size)
    (hD : 0 < cross2D (dual2D R[i]!) (dual2D R[u]!) (dual2D R[v]!))
    (htie_i : diagramFn R[i]! (triDualVert R fplus[f₁]!) =
      diagramFn R[fplus[f₁]!.1]! (triDualVert R fplus[f₁]!))
    (htie_u : diagramFn R[u]! (triDualVert R fplus[f₁]!) =
      diagramFn R[fplus[f₁]!.1]! (triDualVert R fplus[f₁]!))
    (htie_v : diagramFn R[v]! (triDualVert R fplus[f₁]!) =
      diagramFn R[fplus[f₁]!.1]! (triDualVert R fplus[f₁]!))
    {p : Point2D}
    (hp1 : p ∈ OpenTri (dual2D R[i]!) (dual2D R[u]!) (dual2D R[v]!))
    (hp2 : p ∈ OpenTri (dual2D R[fplus[f_mid]!.1]!) (dual2D R[fplus[f_mid]!.2.1]!)
      (dual2D R[fplus[f_mid]!.2.2]!)) :
    triDualVert R fplus[f_mid]! = triDualVert R fplus[f₁]! := by
  let q := triDualVert R fplus[f₁]!
  let Mq := diagramFn R[fplus[f₁]!.1]! q
  let q' := triDualVert R fplus[f_mid]!
  let M' := diagramFn R[fplus[f_mid]!.1]! q'
  let dp (qv : Point2D) (Mv : ℝ) (P : Point2D) : ℝ := qv.1 * P.1 + qv.2 * P.2 - Mv
  have hdp_sub : ∀ qv Mv s, -s.1 * s.2 - dp qv Mv (dual2D s) = Mv - diagramFn s qv := fun _ _ _ ↦ by
    simp only [dp, dual2D_eq, diagramFn_eq]; ring
  have hM'_glob : ∀ m < R.size, diagramFn R[m]! q' ≤ M' :=
    fun m hm ↦ dualVert_global_max hHull (hf_in f_mid hf_m) (hf_pos f_mid hf_m) m hm
  have hMq_glob : ∀ m < R.size, diagramFn R[m]! q ≤ Mq :=
    fun m hm ↦ dualVert_global_max hHull (hf_in f₁ hf₁) (hf_pos f₁ hf₁) m hm
  have hvert_le : ∀ m < R.size, diagramFn R[m]! q = Mq →
      dp q' M' (dual2D R[m]!) ≤ dp q Mq (dual2D R[m]!) := by
    intro m hm hmq
    have h1 := hdp_sub q' M' R[m]!; have h2 := hdp_sub q Mq R[m]!
    linarith [hM'_glob m hm]
  have hle_p : dp q' M' p ≤ dp q Mq p := by
    have h := affine_le_on_closedTri hD (openTri_subset_closedTri _ _ _ hp1)
      (f₀ := -M') (f₁ := q'.1) (f₂ := q'.2) (g₀ := -Mq) (g₁ := q.1) (g₂ := q.2)
      (by have := hvert_le i hi htie_i; simp only [dp] at this; linarith)
      (by have := hvert_le u hu htie_u; simp only [dp] at this; linarith)
      (by have := hvert_le v hv htie_v; simp only [dp] at this; linarith)
    simp only [dp]; linarith
  set a' := fplus[f_mid]!.1; set b' := fplus[f_mid]!.2.1; set c' := fplus[f_mid]!.2.2
  set A' := dual2D R[a']!; set B' := dual2D R[b']!; set C' := dual2D R[c']!
  have hD' : 0 < cross2D A' B' C' := hf_pos f_mid hf_m
  have heq' := diagramFn_eq_at_dualVert (ne_of_gt hD')
  change diagramFn R[b']! q' = M' ∧ diagramFn R[c']! q' = M' at heq'
  have hsum := cross2D_sum_eq A' B' C' p
  obtain ⟨hx, hy⟩ := barycentric_coords_eq A' B' C' p
  have hid : cross2D A' B' C' * (dp q' M' p - dp q Mq p) =
      cross2D B' C' p * (Mq - diagramFn R[a']! q) +
      cross2D C' A' p * (Mq - diagramFn R[b']! q) +
      cross2D A' B' p * (Mq - diagramFn R[c']! q) := by
    have hA' : dp q' M' A' - dp q Mq A' = Mq - diagramFn R[a']! q := by
      have h1 := hdp_sub q' M' R[a']!; have h2 := hdp_sub q Mq R[a']!; linarith
    have hB' : dp q' M' B' - dp q Mq B' = Mq - diagramFn R[b']! q := by
      have h1 := hdp_sub q' M' R[b']!; have h2 := hdp_sub q Mq R[b']!; linarith [heq'.1]
    have hC' : dp q' M' C' - dp q Mq C' = Mq - diagramFn R[c']! q := by
      have h1 := hdp_sub q' M' R[c']!; have h2 := hdp_sub q Mq R[c']!; linarith [heq'.2]
    rw [← hA', ← hB', ← hC']
    simp only [dp]
    linear_combination -(q'.1 - q.1) * hx - (q'.2 - q.2) * hy - (Mq - M') * hsum
  have htf' := hHull.2.2.2.2.2.1 fplus[f_mid]! (hf_in f_mid hf_m)
  have hd1 : 0 ≤ Mq - diagramFn R[a']! q := by linarith [hMq_glob a' htf'.1]
  have hd2 : 0 ≤ Mq - diagramFn R[b']! q := by linarith [hMq_glob b' htf'.2.1]
  have hd3 : 0 ≤ Mq - diagramFn R[c']! q := by linarith [hMq_glob c' htf'.2.2.1]
  have hprod_le : cross2D A' B' C' * (dp q' M' p - dp q Mq p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hD'.le (by linarith)
  have hzero1 : diagramFn R[a']! q = Mq := by
    have t1 : 0 ≤ cross2D B' C' p * (Mq - diagramFn R[a']! q) := mul_nonneg hp2.2.1.le hd1
    have t2 : 0 ≤ cross2D C' A' p * (Mq - diagramFn R[b']! q) := mul_nonneg hp2.2.2.le hd2
    have t3 : 0 ≤ cross2D A' B' p * (Mq - diagramFn R[c']! q) := mul_nonneg hp2.1.le hd3
    have h0 : cross2D B' C' p * (Mq - diagramFn R[a']! q) = 0 := by linarith
    have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hp2.2.1); linarith
  have hzero2 : diagramFn R[b']! q = Mq := by
    have t1 : 0 ≤ cross2D B' C' p * (Mq - diagramFn R[a']! q) := mul_nonneg hp2.2.1.le hd1
    have t2 : 0 ≤ cross2D C' A' p * (Mq - diagramFn R[b']! q) := mul_nonneg hp2.2.2.le hd2
    have t3 : 0 ≤ cross2D A' B' p * (Mq - diagramFn R[c']! q) := mul_nonneg hp2.1.le hd3
    have h0 : cross2D C' A' p * (Mq - diagramFn R[b']! q) = 0 := by linarith
    have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hp2.2.2); linarith
  have hzero3 : diagramFn R[c']! q = Mq := by
    have t1 : 0 ≤ cross2D B' C' p * (Mq - diagramFn R[a']! q) := mul_nonneg hp2.2.1.le hd1
    have t2 : 0 ≤ cross2D C' A' p * (Mq - diagramFn R[b']! q) := mul_nonneg hp2.2.2.le hd2
    have t3 : 0 ≤ cross2D A' B' p * (Mq - diagramFn R[c']! q) := mul_nonneg hp2.1.le hd3
    have h0 : cross2D A' B' p * (Mq - diagramFn R[c']! q) = 0 := by linarith
    have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hp2.1); linarith
  exact (eq_dualVert_of_diagramFn_eq (ne_of_gt hD') (by linarith) (by linarith)).symm

/-- Helper: along a contiguous `starStep`-chain `L[a .. b]` of total angle `< π` around `O`,
every strictly intermediate triangle `L[m]` (`a ≤ m ≤ b`) shares an interior point with
`OpenTri O U V` where `U` is the outgoing ray of `L[a]` and `V` is the incoming ray of `L[b]`. -/
private theorem starStep_chain_inter_wedge {R : Array Point2D} {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {i : ℕ} {L : List (Fin fplus.size × Fin 3)} (hne : 0 < L.length)
    (hmem : ∀ p ∈ L, p ∈ starSlots fplus i)
    (hchain : ∀ j (hj : j + 1 < L.length),
      starStep twins L[j].1.1 L[j].2.1 = some (L[j + 1].1.1, L[j + 1].2.1))
    (hsum_lt : (L.map fun p ↦
      ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)).sum < Real.pi) :
    let O := dual2D R[i]!
    let U := dual2D R[(starTri fplus L[0].1.1 L[0].2.1).2.1]!
    let V := dual2D R[(starTri fplus L[L.length - 1].1.1 L[L.length - 1].2.1).2.2]!
    0 < cross2D O U V ∧
    ∀ m (hm : m < L.length),
      ∃ p : Point2D, p ∈ OpenTri O U V ∧
        p ∈ OpenTri (dual2D R[fplus[L[m].1.1]!.1]!) (dual2D R[fplus[L[m].1.1]!.2.1]!)
          (dual2D R[fplus[L[m].1.1]!.2.2]!) := by
  set O := dual2D R[i]!
  set U := dual2D R[(starTri fplus L[0].1.1 L[0].2.1).2.1]!
  set V := dual2D R[(starTri fplus L[L.length - 1].1.1 L[L.length - 1].2.1).2.2]!
  -- Express every ray `z_j` in polar coordinates relative to `z_0 = toC U - toC O`!
  let ang : ℕ → ℝ := fun j ↦
    if hj : j < L.length then
      ccwAngle O (dual2D R[(starTri fplus L[j].1.1 L[j].2.1).2.1]!)
        (dual2D R[(starTri fplus L[j].1.1 L[j].2.1).2.2]!)
    else 0
  let pref : ℕ → ℝ := fun k ↦ (List.range k).map ang |>.sum
  have hpos_j : ∀ j (hj : j < L.length),
      0 < cross2D O (dual2D R[(starTri fplus L[j].1.1 L[j].2.1).2.1]!)
        (dual2D R[(starTri fplus L[j].1.1 L[j].2.1).2.2]!) := by
    intro j hj
    have hi_eq : (starTri fplus L[j].1.1 L[j].2.1).1 = i :=
      (Finset.mem_filter.mp (hmem _ (List.getElem_mem hj))).2
    have hg := (starTri_geom R fplus L[j].1.1 L[j].2.2).1
    rw [hi_eq] at hg; change 0 < cross2D (dual2D R[i]!) _ _
    rw [hg]; exact hf_pos L[j].1.1 L[j].1.2
  have hang_pos : ∀ j (hj : j < L.length), 0 < ang j := fun j hj ↦ by
    simp only [ang, hj, ↓reduceDIte]; exact (ccwAngle_bounds (hpos_j j hj)).1
  have hpref_succ : ∀ k, pref (k + 1) = pref k + ang k := fun k ↦ by
    simp [pref, List.range_succ, List.sum_append]
  have hpref_total : pref L.length =
      (L.map fun p ↦ ccwAngle O (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)).sum := by
    have hmap : (List.range L.length).map ang =
        L.map (fun p ↦ ccwAngle O (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
          (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)) := by
      apply List.ext_getElem
      · simp
      · intro j hj1 _; simp only [List.getElem_map, List.getElem_range]
        have hj : j < L.length := by simpa using hj1
        simp only [ang, hj, ↓reduceDIte]
    dsimp only [pref]; rw [hmap]
  have hpref_mono : ∀ a b, a ≤ b → b ≤ L.length → pref a ≤ pref b := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    revert hb
    induction d with
    | zero => intro _; simp
    | succ d ihd =>
      intro hb
      have h1 := ihd (by omega) (by omega)
      have h2 := hang_pos (a + d) (by omega)
      have h3 := hpref_succ (a + d)
      have h4 : a + (d + 1) = (a + d) + 1 := by omega
      rw [h4, h3]; linarith
  -- Rotate all points by `rot := rotAround O U`, sending `O ↦ (0, 0)` and `U ↦ (1, 0)`!
  have hU_ne : toC U - toC O ≠ 0 := (toC_sub_ne_zero (hpos_j 0 hne)).1
  have hden_pos : 0 < (U.1 - O.1) ^ 2 + (U.2 - O.2) ^ 2 := by
    by_contra hle
    exact hU_ne (Complex.ext
      (by simp only [toC_eq, Complex.sub_re, Complex.zero_re]
          nlinarith [sq_nonneg (U.1 - O.1), sq_nonneg (U.2 - O.2)])
      (by simp only [toC_eq, Complex.sub_im, Complex.zero_im]
          nlinarith [sq_nonneg (U.1 - O.1), sq_nonneg (U.2 - O.2)]))
  let rot := rotAround O U
  have hrot_O : rot O = (0, 0) := by simp [rot, rotAround_eq]
  have hrot_U : rot U = (1, 0) := by
    simp only [rot, rotAround_eq, div_self hU_ne, Complex.one_re, Complex.one_im]
  -- Prove by induction on `k ≤ L.length` that the `k`-th ray has complex direction `exp (i * pref
  -- k)`!
  let rayPt : (k : ℕ) → k ≤ L.length → Point2D := fun k hk ↦
    if hlt : k < L.length then dual2D R[(starTri fplus L[k].1.1 L[k].2.1).2.1]!
    else V
  have hray_polar : ∀ k (hk : k ≤ L.length),
      let z := toC (rot (rayPt k hk))
      z ≠ 0 ∧ z = (‖z‖ : ℂ) * Complex.exp ((pref k : ℂ) * Complex.I) := by
    intro k; induction k with
    | zero =>
      intro _
      have hr0 : rot (rayPt 0 (Nat.zero_le _)) = (1, 0) := by
        simp only [rayPt, hne, ↓reduceDIte]; exact hrot_U
      have hz1 : toC (rot (rayPt 0 (Nat.zero_le _))) = 1 := by
        rw [hr0]; exact Complex.ext rfl rfl
      rw [hz1]
      exact ⟨one_ne_zero, by simp [pref]⟩
    | succ k ihk =>
      intro hk
      obtain ⟨hzk_ne, hzk_eq⟩ := ihk (by omega)
      have hkl : k < L.length := by omega
      have hray_k : rayPt k (by omega) = dual2D R[(starTri fplus L[k].1.1 L[k].2.1).2.1]! := by
        simp [rayPt, hkl]
      have hray_k1 : rayPt (k + 1) hk = dual2D R[(starTri fplus L[k].1.1 L[k].2.1).2.2]! := by
        by_cases hlt : k + 1 < L.length
        · simp only [rayPt, hlt, ↓reduceDIte]
          have hp := hmem L[k] (List.getElem_mem hkl)
          have hst := starStep_mem htw_fwd L[k].1.2 L[k].2.2 (Finset.mem_filter.mp hp).2
            (hchain k hlt)
          dsimp only [starTri_eq]; rw [hst.2.2.2]
        · simp only [rayPt, hlt, ↓reduceDIte, V]
          have hLk : L[k] = L[L.length - 1]'(by omega) := by congr 1; omega
          rw [hLk]
      have hpos_rot : 0 < cross2D (rot O) (rot (rayPt k (by omega))) (rot (rayPt (k + 1) hk)) := by
        rw [rotAround_cross2D hU_ne, hray_k, hray_k1]
        exact div_pos (hpos_j k hkl) hden_pos
      have hz0 : toC (rot O) = 0 := by rw [hrot_O]; exact Complex.ext rfl rfl
      have hne_pair := toC_sub_ne_zero hpos_rot
      simp only [hz0, sub_zero] at hne_pair
      have h1 := Complex.norm_mul_exp_arg_mul_I
        (toC (rot (rayPt (k + 1) hk)) / toC (rot (rayPt k (by omega))))
      have harg_eq : (toC (rot (rayPt (k + 1) hk)) / toC (rot (rayPt k (by omega)))).arg =
          ang k := by
        simp only [ang, hkl, ↓reduceDIte, ← hray_k, ← hray_k1]
        rw [← rotAround_ccwAngle (O := O) (A₀ := U) hU_ne]
        change _ = ccwAngle (rot O) (rot (rayPt k (by omega))) (rot (rayPt (k + 1) hk))
        simp only [ccwAngle_eq, hz0, sub_zero]
      rw [harg_eq] at h1
      refine ⟨hne_pair.2, ?_⟩
      set z1 := toC (rot (rayPt k (by omega)))
      set z2 := toC (rot (rayPt (k + 1) hk))
      have hnorm : (‖z2 / z1‖ : ℂ) * (‖z1‖ : ℂ) = (‖z2‖ : ℂ) := by
        have hr : ‖z2 / z1‖ * ‖z1‖ = ‖z2‖ := by
          rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzk_ne)]
        exact_mod_cast hr
      calc z2 = (z2 / z1) * z1 := (div_mul_cancel₀ z2 hzk_ne).symm
        _ = ((‖z2 / z1‖ : ℂ) * Complex.exp ((ang k : ℂ) * Complex.I)) *
            ((‖z1‖ : ℂ) * Complex.exp ((pref k : ℂ) * Complex.I)) := by rw [h1, ← hzk_eq]
        _ = ((‖z2 / z1‖ : ℂ) * (‖z1‖ : ℂ)) *
            (Complex.exp ((pref k : ℂ) * Complex.I) * Complex.exp ((ang k : ℂ) * Complex.I)) := by
              ring
        _ = (‖z2‖ : ℂ) * Complex.exp ((pref (k + 1) : ℂ) * Complex.I) := by
              rw [hnorm, ← Complex.exp_add, hpref_succ]; push_cast; ring_nf
  have hV_ray : rayPt L.length le_rfl = V := by simp [rayPt]
  have hV_pol := hray_polar L.length le_rfl
  rw [hV_ray] at hV_pol
  have hθ_tot_pos : 0 < pref L.length := by
    have h1 := hang_pos 0 hne
    have h2 := hpref_mono 1 L.length hne le_rfl
    have h3 : pref 1 = ang 0 := by simp [pref]
    linarith
  have hθ_tot_lt : pref L.length < Real.pi := by rw [hpref_total]; exact hsum_lt
  -- From `rot V = ‖rot V‖ * exp (i * pref L.length)` with `0 < pref L.length < π`, `cross2D O U V >
  -- 0`!
  have hcross_rot : 0 < cross2D (rot O) (rot U) (rot V) := by
    rw [hrot_O, hrot_U]
    have him := congrArg Complex.im hV_pol.2
    change (rot V).2 = _ at him
    simp only [Complex.exp_mul_I, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add] at him
    have hpos_sin : 0 < Real.sin (pref L.length) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_tot_pos hθ_tot_lt
    have hpos_n : 0 < ‖toC (rot V)‖ := norm_pos_iff.mpr hV_pol.1
    simp only [cross2D_eq]; linarith [mul_pos hpos_n hpos_sin]
  have hcross_OUV : 0 < cross2D O U V := by
    rw [rotAround_cross2D hU_ne] at hcross_rot
    exact (div_pos_iff_of_pos_right hden_pos).mp hcross_rot
  refine ⟨hcross_OUV, fun m hm ↦ ?_⟩
  -- Pick midpoint angle `θ = pref m + ang m / 2 ∈ (0, pref L.length) ⊂ (0, π)`:
  let θ := pref m + ang m / 2
  have hθ0 : 0 < θ := by
    have h1 := hpref_mono 0 m (Nat.zero_le m) (by omega)
    have h0 : pref 0 = 0 := by simp [pref]
    have h2 := hang_pos m hm
    dsimp only [θ]; linarith
  have hθ_tot : θ < pref L.length := by
    have h1 := hpref_mono (m + 1) L.length (by omega) le_rfl
    have h2 := hpref_succ m
    have h3 := hang_pos m hm
    dsimp only [θ]; linarith
  -- Compute `arg0 (toC (rot (rayPt m _)))` = `pref m` (since `0 ≤ pref m < π < 2π`):
  have harg_ray : ∀ k (hk : k ≤ L.length),
      arg0 (toC (rot (rayPt k hk)) - toC (rot O)) = pref k := by
    intro k hk
    have hz0 : toC (rot O) = 0 := by rw [hrot_O]; exact Complex.ext rfl rfl
    rw [hz0, sub_zero]
    have hpk := hray_polar k hk
    have h0 : 0 ≤ pref k := by
      have := hpref_mono 0 k (Nat.zero_le k) hk; simp only [pref, List.range_zero, List.map_nil,
        List.sum_nil] at this; exact this
    have hlt : pref k < Real.pi := lt_of_le_of_lt (hpref_mono k L.length hk le_rfl) hθ_tot_lt
    have hcos : Real.cos (arg0 (toC (rot (rayPt k hk)))) = Real.cos (pref k) := by
      have hp1 := toC_polar (toC (rot (rayPt k hk)))
      have hr := congrArg Complex.re hpk.2
      simp only [Complex.exp_mul_I, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
        add_zero, sub_zero] at hr
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hpk.1) (hp1.1.symm.trans hr)
    have hsin : Real.sin (arg0 (toC (rot (rayPt k hk)))) = Real.sin (pref k) := by
      have hp1 := toC_polar (toC (rot (rayPt k hk)))
      have hi := congrArg Complex.im hpk.2
      simp only [Complex.exp_mul_I, Complex.mul_im, Complex.add_im,
        Complex.ofReal_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
        add_zero, zero_add] at hi
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hpk.1) (hp1.2.symm.trans hi)
    have hexp : Complex.exp ((arg0 (toC (rot (rayPt k hk))) : ℂ) * Complex.I) =
        Complex.exp ((pref k : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    obtain ⟨c, hc⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hc
    simp [Complex.mul_im] at him
    have hb := arg0_bounds (toC (rot (rayPt k hk)))
    have hc0 : c = 0 := by
      by_contra hne_c
      rcases lt_or_gt_of_ne hne_c with hlt_c | hgt_c
      · have : (c : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt_c
        nlinarith [Real.pi_pos, hb.1, hb.2]
      · have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hgt_c
        nlinarith [Real.pi_pos, hb.1, hb.2]
    subst hc0; simp at him; linarith
  -- Apply `sector_trig_strict` to BOTH `rot (O, U, V)` and `rot (L[m])`:
  have harg0 : arg0 (toC (rot U) - toC (rot O)) = 0 := by
    have h := harg_ray 0 (Nat.zero_le _); simp only [rayPt, hne, ↓reduceDIte, pref,
      List.range_zero, List.map_nil, List.sum_nil] at h; exact h
  have hccw_UV : ccwAngle (rot O) (rot U) (rot V) = pref L.length := by
    have h1 := harg_ray L.length le_rfl; rw [hV_ray] at h1
    have hp1 := toC_polar (toC (rot V) - toC (rot O))
    have hp2 := toC_polar_rot hcross_rot
    rw [harg0, zero_add] at hp2
    have hzn : 0 < ‖toC (rot V) - toC (rot O)‖ := norm_pos_iff.mpr (toC_sub_ne_zero hcross_rot).2
    have hcos : Real.cos (pref L.length) = Real.cos (ccwAngle (rot O) (rot U) (rot V)) := by
      rw [← h1]; exact mul_left_cancel₀ hzn.ne' (by rw [← hp1.1, ← hp2.1]; simp [toC_eq])
    have hsin : Real.sin (pref L.length) = Real.sin (ccwAngle (rot O) (rot U) (rot V)) := by
      rw [← h1]; exact mul_left_cancel₀ hzn.ne' (by rw [← hp1.2, ← hp2.2]; simp [toC_eq])
    have hexp : Complex.exp ((pref L.length : ℂ) * Complex.I) =
        Complex.exp ((ccwAngle (rot O) (rot U) (rot V) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    obtain ⟨c, hc⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hc; simp [Complex.mul_im] at him
    have hb := ccwAngle_bounds hcross_rot
    have hc0 : c = 0 := by
      by_contra hne_c
      rcases lt_or_gt_of_ne hne_c with hlt_c | hgt_c
      · have : (c : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt_c
        nlinarith [Real.pi_pos, hb.1, hb.2]
      · have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hgt_c
        nlinarith [Real.pi_pos, hb.1, hb.2]
    subst hc0; simp at him; linarith
  have hpos_rot_m : 0 < cross2D (rot O)
      (rot (dual2D R[(starTri fplus L[m].1.1 L[m].2.1).2.1]!))
      (rot (dual2D R[(starTri fplus L[m].1.1 L[m].2.1).2.2]!)) := by
    rw [rotAround_cross2D hU_ne]; exact div_pos (hpos_j m hm) hden_pos
  obtain ⟨r1, hr1, hs1⟩ := sector_trig_strict hcross_rot
  obtain ⟨r2, hr2, hs2⟩ := sector_trig_strict hpos_rot_m
  let ε := min r1 r2 / 2
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < r1 :=
    lt_of_lt_of_le (by dsimp only [ε]; linarith [lt_min hr1 hr2]) (min_le_left r1 r2)
  have hε2 : ε < r2 :=
    lt_of_lt_of_le (by dsimp only [ε]; linarith [lt_min hr1 hr2]) (min_le_right r1 r2)
  have hq1 : ((rot O).1 + ε * Real.cos θ, (rot O).2 + ε * Real.sin θ) ∈
      OpenTri (rot O) (rot U) (rot V) := by
    refine (hs1 θ hθ0 (by linarith [Real.pi_pos]) ε hε0 hε1).1 (Or.inl ?_)
    rw [harg0, zero_add, hccw_UV]
    exact ⟨hθ0, lt_of_lt_of_le hθ_tot (le_min (by linarith [Real.pi_pos]) le_rfl)⟩
  have hq2 : ((rot O).1 + ε * Real.cos θ, (rot O).2 + ε * Real.sin θ) ∈
      OpenTri (rot O) (rot (dual2D R[(starTri fplus L[m].1.1 L[m].2.1).2.1]!))
        (rot (dual2D R[(starTri fplus L[m].1.1 L[m].2.1).2.2]!)) := by
    refine (hs2 θ hθ0 (by linarith [Real.pi_pos]) ε hε0 hε2).1 (Or.inl ?_)
    have harg_m : arg0 (toC (rot (dual2D R[(starTri fplus L[m].1.1 L[m].2.1).2.1]!)) -
        toC (rot O)) = pref m := by
      have h := harg_ray m (by omega); simp only [rayPt, hm, ↓reduceDIte] at h; exact h
    have hccw_m : ccwAngle (rot O) (rot (dual2D R[(starTri fplus L[m].1.1 L[m].2.1).2.1]!))
        (rot (dual2D R[(starTri fplus L[m].1.1 L[m].2.1).2.2]!)) = ang m := by
      rw [rotAround_ccwAngle hU_ne]; simp only [ang, hm, ↓reduceDIte]
    rw [harg_m, hccw_m]
    have hle2 : pref m + ang m ≤ 2 * Real.pi := by
      have := hpref_mono (m + 1) L.length (by omega) le_rfl
      rw [hpref_succ] at this; linarith [Real.pi_pos]
    exact ⟨by dsimp only [θ]; linarith [hang_pos m hm],
      lt_of_lt_of_le (by dsimp only [θ]; linarith [hang_pos m hm]) (le_min hle2 le_rfl)⟩
  -- Pull back via `invRot`:
  let q : Point2D := ((rot O).1 + ε * Real.cos θ, (rot O).2 + ε * Real.sin θ)
  let p : Point2D := let z := toC O + toC q * (toC U - toC O); (z.re, z.im)
  have hrot_p : rot p = q := by
    have h1 : toC p - toC O = toC q * (toC U - toC O) := by
      apply Complex.ext <;> simp [p, toC_eq]
    simp only [rot, rotAround_eq]; rw [h1, mul_div_cancel_right₀ _ hU_ne]; rfl
  have hrot_open : ∀ X Y Z : Point2D,
      rot p ∈ OpenTri (rot X) (rot Y) (rot Z) → p ∈ OpenTri X Y Z := fun X Y Z h ↦ by
    simp only [openTri_eq, Set.mem_ofPred_eq, rot, rotAround_cross2D hU_ne,
      div_pos_iff_of_pos_right hden_pos] at h; exact h
  refine ⟨p, hrot_open O U V (by rw [hrot_p]; exact hq1), ?_⟩
  have hp_st := hrot_open O (dual2D R[(starTri fplus L[m].1.1 L[m].2.1).2.1]!)
    (dual2D R[(starTri fplus L[m].1.1 L[m].2.1).2.2]!) (by rw [hrot_p]; exact hq2)
  have hi_eq : (starTri fplus L[m].1.1 L[m].2.1).1 = i :=
    (Finset.mem_filter.mp (hmem _ (List.getElem_mem hm))).2
  have hop := (starTri_geom R fplus L[m].1.1 L[m].2.2).2.1
  rw [hi_eq] at hop
  change OpenTri O _ _ = _ at hop
  rwa [hop] at hp_st

/-- Helper: total angle of a `starStep`-chain whose vertices all lie in the closed left half-plane
`0 ≤ cross2D O U_0 P` (i.e. a boundary site's dual star) is at most `π`! -/
private theorem starStep_chain_angle_le_pi {R : Array Point2D} {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {i : ℕ} {L : List (Fin fplus.size × Fin 3)} (hne : 0 < L.length)
    (hmem : ∀ p ∈ L, p ∈ starSlots fplus i)
    (hchain : ∀ j (hj : j + 1 < L.length),
      starStep twins L[j].1.1 L[j].2.1 = some (L[j + 1].1.1, L[j + 1].2.1))
    (hhalf : ∀ j (hj : j < L.length),
      (0 : ℝ) ≤ cross2D (dual2D R[i]!) (dual2D R[(starTri fplus L[0].1.1 L[0].2.1).2.1]!)
        (dual2D R[(starTri fplus L[j].1.1 L[j].2.1).2.2]!)) :
    (L.map fun p ↦
      ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)).sum ≤ Real.pi := by
  -- Induction on `L` prefix length `k` (1 ≤ k ≤ L.length): since `sin (pref k) ≥ 0` at every step
  -- and each step adds `ang k ∈ (0, π)`, `pref k` can NEVER cross `π`!
  set O := dual2D R[i]!
  set U := dual2D R[(starTri fplus L[0].1.1 L[0].2.1).2.1]!
  let ang : ℕ → ℝ := fun j ↦
    if hj : j < L.length then
      ccwAngle O (dual2D R[(starTri fplus L[j].1.1 L[j].2.1).2.1]!)
        (dual2D R[(starTri fplus L[j].1.1 L[j].2.1).2.2]!)
    else 0
  let pref : ℕ → ℝ := fun k ↦ (List.range k).map ang |>.sum
  have hpos_j : ∀ j (hj : j < L.length),
      0 < cross2D O (dual2D R[(starTri fplus L[j].1.1 L[j].2.1).2.1]!)
        (dual2D R[(starTri fplus L[j].1.1 L[j].2.1).2.2]!) := by
    intro j hj
    have hi_eq : (starTri fplus L[j].1.1 L[j].2.1).1 = i :=
      (Finset.mem_filter.mp (hmem _ (List.getElem_mem hj))).2
    have hg := (starTri_geom R fplus L[j].1.1 L[j].2.2).1
    rw [hi_eq] at hg; change 0 < cross2D (dual2D R[i]!) _ _
    rw [hg]; exact hf_pos L[j].1.1 L[j].1.2
  have hU_ne : toC U - toC O ≠ 0 := (toC_sub_ne_zero (hpos_j 0 hne)).1
  have hden_pos : 0 < (U.1 - O.1) ^ 2 + (U.2 - O.2) ^ 2 := by
    by_contra hle
    exact hU_ne (Complex.ext
      (by simp only [toC_eq, Complex.sub_re, Complex.zero_re]
          nlinarith [sq_nonneg (U.1 - O.1), sq_nonneg (U.2 - O.2)])
      (by simp only [toC_eq, Complex.sub_im, Complex.zero_im]
          nlinarith [sq_nonneg (U.1 - O.1), sq_nonneg (U.2 - O.2)]))
  let rot := rotAround O U
  have hrot_O : rot O = (0, 0) := by simp [rot, rotAround_eq]
  have hrot_U : rot U = (1, 0) := by
    simp only [rot, rotAround_eq, div_self hU_ne, Complex.one_re, Complex.one_im]
  let rayPt : (k : ℕ) → k ≤ L.length → Point2D := fun k hk ↦
    if hlt : k < L.length then dual2D R[(starTri fplus L[k].1.1 L[k].2.1).2.1]!
    else dual2D R[(starTri fplus L[L.length - 1].1.1 L[L.length - 1].2.1).2.2]!
  have hray_pol : ∀ k (hk : k ≤ L.length),
      let z := toC (rot (rayPt k hk))
      z ≠ 0 ∧ z = (‖z‖ : ℂ) * Complex.exp ((pref k : ℂ) * Complex.I) := by
    intro k; induction k with
    | zero =>
      intro _
      have hz1 : toC (rot (rayPt 0 (Nat.zero_le _))) = 1 := by
        simp only [rayPt, hne, ↓reduceDIte]; rw [hrot_U]; exact Complex.ext rfl rfl
      rw [hz1]; exact ⟨one_ne_zero, by simp [pref]⟩
    | succ k ihk =>
      intro hk
      obtain ⟨hzk_ne, hzk_eq⟩ := ihk (by omega)
      have hkl : k < L.length := by omega
      have hray_k : rayPt k (by omega) = dual2D R[(starTri fplus L[k].1.1 L[k].2.1).2.1]! := by
        simp [rayPt, hkl]
      have hray_k1 : rayPt (k + 1) hk = dual2D R[(starTri fplus L[k].1.1 L[k].2.1).2.2]! := by
        by_cases hlt : k + 1 < L.length
        · simp only [rayPt, hlt, ↓reduceDIte]
          have hp := hmem L[k] (List.getElem_mem hkl)
          have hst := starStep_mem htw_fwd L[k].1.2 L[k].2.2 (Finset.mem_filter.mp hp).2
            (hchain k hlt)
          dsimp only [starTri_eq]; rw [hst.2.2.2]
        · simp only [rayPt, hlt, ↓reduceDIte]
          have hLk : L[k] = L[L.length - 1]'(by omega) := by congr 1; omega
          rw [hLk]
      have hpos_rot : 0 < cross2D (rot O) (rot (rayPt k (by omega))) (rot (rayPt (k + 1) hk)) := by
        rw [rotAround_cross2D hU_ne, hray_k, hray_k1]; exact div_pos (hpos_j k hkl) hden_pos
      have hz0 : toC (rot O) = 0 := by rw [hrot_O]; exact Complex.ext rfl rfl
      have hne_pair := toC_sub_ne_zero hpos_rot; simp only [hz0, sub_zero] at hne_pair
      have h1 := Complex.norm_mul_exp_arg_mul_I
        (toC (rot (rayPt (k + 1) hk)) / toC (rot (rayPt k (by omega))))
      have harg_eq : (toC (rot (rayPt (k + 1) hk)) / toC (rot (rayPt k (by omega)))).arg =
          ang k := by
        simp only [ang, hkl, ↓reduceDIte, ← hray_k, ← hray_k1]
        rw [← rotAround_ccwAngle (O := O) (A₀ := U) hU_ne]
        change _ = ccwAngle (rot O) (rot (rayPt k (by omega))) (rot (rayPt (k + 1) hk))
        simp only [ccwAngle_eq, hz0, sub_zero]
      rw [harg_eq] at h1
      refine ⟨hne_pair.2, ?_⟩
      set z1 := toC (rot (rayPt k (by omega))); set z2 := toC (rot (rayPt (k + 1) hk))
      have hnorm : (‖z2 / z1‖ : ℂ) * (‖z1‖ : ℂ) = (‖z2‖ : ℂ) := by
        have hr : ‖z2 / z1‖ * ‖z1‖ = ‖z2‖ := by
          rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzk_ne)]
        exact_mod_cast hr
      calc z2 = (z2 / z1) * z1 := (div_mul_cancel₀ z2 hzk_ne).symm
        _ = ((‖z2 / z1‖ : ℂ) * Complex.exp ((ang k : ℂ) * Complex.I)) *
            ((‖z1‖ : ℂ) * Complex.exp ((pref k : ℂ) * Complex.I)) := by rw [h1, ← hzk_eq]
        _ = ((‖z2 / z1‖ : ℂ) * (‖z1‖ : ℂ)) *
            (Complex.exp ((pref k : ℂ) * Complex.I) * Complex.exp ((ang k : ℂ) * Complex.I)) := by
              ring
        _ = (‖z2‖ : ℂ) * Complex.exp ((pref (k + 1) : ℂ) * Complex.I) := by
              rw [hnorm, ← Complex.exp_add, show pref (k + 1) = pref k + ang k by
                simp [pref, List.range_succ, List.sum_append]]
              push_cast; ring_nf
  have hle_pi : ∀ k (hk : k ≤ L.length), pref k ≤ Real.pi := by
    intro k; induction k with
    | zero => intro _; simp [pref, Real.pi_pos.le]
    | succ k ihk =>
      intro hk
      have hkl : k < L.length := by omega
      have hpk : pref k ≤ Real.pi := ihk (by omega)
      have hak := ccwAngle_bounds (hpos_j k hkl)
      have hstep : pref (k + 1) = pref k + ang k := by
        simp [pref, List.range_succ, List.sum_append]
      have hsin_nn : 0 ≤ Real.sin (pref (k + 1)) := by
        have hpol := hray_pol (k + 1) hk
        have hray_k1 : rayPt (k + 1) hk = dual2D R[(starTri fplus L[k].1.1 L[k].2.1).2.2]! := by
          by_cases hlt : k + 1 < L.length
          · simp only [rayPt, hlt, ↓reduceDIte]
            have hp := hmem L[k] (List.getElem_mem hkl)
            have hst := starStep_mem htw_fwd L[k].1.2 L[k].2.2 (Finset.mem_filter.mp hp).2
              (hchain k hlt)
            dsimp only [starTri_eq]; rw [hst.2.2.2]
          · simp only [rayPt, hlt, ↓reduceDIte]
            have hLk : L[k] = L[L.length - 1]'(by omega) := by congr 1; omega
            rw [hLk]
        have hcr : 0 ≤ cross2D (rot O) (rot U) (rot (rayPt (k + 1) hk)) := by
          have hhk : (0 : ℝ) ≤ cross2D O U (dual2D R[(starTri fplus L[k].1.1 L[k].2.1).2.2]!) :=
            hhalf k hkl
          rw [rotAround_cross2D hU_ne, hray_k1]; exact div_nonneg hhk hden_pos.le
        rw [hrot_O, hrot_U] at hcr
        have him := congrArg Complex.im hpol.2
        change (rot (rayPt (k + 1) hk)).2 = _ at him
        simp only [Complex.exp_mul_I, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add] at him
        have hnn : 0 ≤ ‖toC (rot (rayPt (k + 1) hk))‖ * Real.sin (pref (k + 1)) := by
          simp only [cross2D_eq] at hcr; linarith
        exact nonneg_of_mul_nonneg_right hnn (norm_pos_iff.mpr hpol.1)
      by_contra hgt; push Not at hgt
      have hlt2 : pref (k + 1) < 2 * Real.pi := by
        rw [hstep]; simp only [ang, hkl, ↓reduceDIte]; linarith [hak.2]
      have h1 : pref (k + 1) = (pref (k + 1) - Real.pi) + Real.pi := by ring
      rw [h1, Real.sin_add_pi] at hsin_nn
      have hpos_s : 0 < Real.sin (pref (k + 1) - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
  have hmap : (List.range L.length).map ang =
      L.map (fun p ↦ ccwAngle O (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 _; simp only [List.getElem_map, List.getElem_range]
      have hj : j < L.length := by simpa using hj1
      simp only [ang, hj, ↓reduceDIte]
  rw [← hmap]; exact hle_pi L.length le_rfl

private theorem subchain_coplanar_aux {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {i : ℕ} (hi : i < R.size)
    (f₁ : ℕ) (hf₁ : f₁ < fplus.size) (S : List (Fin fplus.size × Fin 3))
    (hSne : 0 < S.length) (hSmem : ∀ p ∈ S, p ∈ starSlots fplus i)
    (hSch : ∀ j (hj : j + 1 < S.length),
      starStep twins S[j].1.1 S[j].2.1 = some (S[j + 1].1.1, S[j + 1].2.1))
    (hSlt : (S.map fun p ↦ ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
      (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)).sum < Real.pi)
    (hti : diagramFn R[i]! (triDualVert R fplus[f₁]!) =
      diagramFn R[fplus[f₁]!.1]! (triDualVert R fplus[f₁]!))
    (htu : diagramFn R[(starTri fplus (S[0]'hSne).1.1 (S[0]'hSne).2.1).2.1]!
      (triDualVert R fplus[f₁]!) =
      diagramFn R[fplus[f₁]!.1]! (triDualVert R fplus[f₁]!))
    (htv : diagramFn R[(starTri fplus (S[S.length - 1]'(by omega)).1.1
        (S[S.length - 1]'(by omega)).2.1).2.2]!
      (triDualVert R fplus[f₁]!) =
      diagramFn R[fplus[f₁]!.1]! (triDualVert R fplus[f₁]!)) :
    ∀ m (hm : m < S.length), triDualVert R fplus[S[m].1.1]! = triDualVert R fplus[f₁]! := by
  intro m hm
  obtain ⟨hD, hhit⟩ := starStep_chain_inter_wedge hf_pos htw_fwd hSne hSmem hSch hSlt
  obtain ⟨p, hp1, hp2⟩ := hhit m hm
  have hu_lt : (starTri fplus S[0].1.1 S[0].2.1).2.1 < R.size := by
    have htf := hHull.2.2.2.2.2.1 fplus[S[0].1.1]! (hf_in S[0].1.1 S[0].1.2)
    rcases (starTri_geom R fplus S[0].1.1 S[0].2.2).2.2.2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
      rw [h]
    · exact htf.2.1
    · exact htf.2.2.1
    · exact htf.1
  have hv_lt : (starTri fplus S[S.length - 1].1.1 S[S.length - 1].2.1).2.2 < R.size := by
    have htf := hHull.2.2.2.2.2.1 fplus[S[S.length - 1].1.1]!
      (hf_in S[S.length - 1].1.1 S[S.length - 1].1.2)
    rcases (starTri_geom R fplus S[S.length - 1].1.1 S[S.length - 1].2.2).2.2.2 with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h]
    · exact htf.2.2.1
    · exact htf.1
    · exact htf.2.1
  exact coplanar_of_openTri_inter_wedge hHull hf_in hf_pos hf₁ S[m].1.2 hi hu_lt hv_lt hD
    hti htu htv hp1 hp2

private theorem face_ties_aux {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (f₁ f : ℕ) (hf₁ : f₁ < fplus.size) (hf : f < fplus.size) (e : ℕ) (he : e < 3)
    (hdv : triDualVert R fplus[f]! = triDualVert R fplus[f₁]!) :
    let q := triDualVert R fplus[f₁]!
    let M := diagramFn R[fplus[f₁]!.1]! q
    let st := starTri fplus f e
    diagramFn R[st.1]! q = M ∧ diagramFn R[st.2.1]! q = M ∧ diagramFn R[st.2.2]! q = M := by
  have heq := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f hf))
  change diagramFn R[fplus[f]!.2.1]! (triDualVert R fplus[f]!) =
      diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) ∧
    diagramFn R[fplus[f]!.2.2]! (triDualVert R fplus[f]!) =
      diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) at heq
  rw [hdv] at heq
  have htf1 := hHull.2.2.2.2.2.1 fplus[f₁]! (hf_in f₁ hf₁)
  have htf := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
  have hle1 := dualVert_global_max hHull (hf_in f₁ hf₁) (hf_pos f₁ hf₁) fplus[f]!.1 htf.1
  have hle2 := dualVert_global_max hHull (hf_in f hf) (hf_pos f hf) fplus[f₁]!.1 htf1.1
  change diagramFn R[fplus[f₁]!.1]! (triDualVert R fplus[f]!) ≤
    diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) at hle2
  rw [hdv] at hle2
  have hm1 : diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f₁]!) =
      diagramFn R[fplus[f₁]!.1]! (triDualVert R fplus[f₁]!) := le_antisymm hle1 hle2
  rcases (starTri_geom R fplus f he).2.2.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    dsimp only <;> rw [h1, h2, h3] <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem coplanar_orbit_contiguous_bdy {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
        triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)))
    {i : ℕ} (hi : i < R.size) :
    ∀ (L : List (Fin fplus.size × Fin 3)) (hLpos : 0 < L.length),
      (∀ p ∈ L, p ∈ starSlots fplus i) →
      twins[3 * (L[0]'hLpos).1.1 + (L[0]'hLpos).2.1]! = none →
      (∀ j (hj : j + 1 < L.length),
        starStep twins L[j].1.1 L[j].2.1 = some (L[j + 1].1.1, L[j + 1].2.1)) →
      ∀ a m b (ha : a < L.length) (hb : b < L.length), a < m → (hmb : m < b) →
        triDualVert R fplus[L[a].1.1]! = triDualVert R fplus[L[b].1.1]! →
        triDualVert R fplus[(L[m]'(by omega)).1.1]! = triDualVert R fplus[L[a].1.1]! := by
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_none : ∀ f < fplus.size, ∀ e < 3, twins[3 * f + e]! = none →
      ∀ f' < fplus.size, ∀ e' < 3,
        triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he h ↦ (htw f hf e he).2.mp h
  have hsubchain_coplanar := subchain_coplanar_aux hHull hf_in hf_pos htw_fwd hi
  have hface_ties := face_ties_aux hHull hf_in hf_pos
  have hslice_ang_lt : ∀ (L : List (Fin fplus.size × Fin 3)) (a b : ℕ),
      a + 1 < b → b < L.length →
      (∀ p ∈ L, p ∈ starSlots fplus i) →
      (L.map fun p ↦ ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)).sum ≤ Real.pi →
      (((L.drop (a + 1)).take (b - (a + 1))).map fun p ↦
        ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
          (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)).sum < Real.pi := by
    intro L a b hab hb hLmem hLle
    let f_ang : (Fin fplus.size × Fin 3) → ℝ := fun p ↦
      ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)
    have hpos_p : ∀ p ∈ L, 0 < f_ang p := fun p hp ↦ by
      have hi_eq : (starTri fplus p.1.1 p.2.1).1 = i := (Finset.mem_filter.mp (hLmem p hp)).2
      have hg := (starTri_geom R fplus p.1.1 p.2.2).1; rw [hi_eq] at hg
      have hpos : 0 < cross2D (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
          (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!) := by
        rw [hg]; exact hf_pos p.1.1 p.1.2
      exact (ccwAngle_bounds hpos).1
    have hsplit : L = L.take (a + 1) ++ (L.drop (a + 1)).take (b - (a + 1)) ++ L.drop b := by
      have h1 : L.drop (a + 1) =
        (L.drop (a + 1)).take (b - (a + 1)) ++ (L.drop (a + 1)).drop (b - (a + 1)) :=
        (List.take_append_drop _ _).symm
      rw [List.drop_drop, show a + 1 + (b - (a + 1)) = b by omega] at h1
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hsum_sp : (L.map f_ang).sum =
        ((L.take (a + 1)).map f_ang).sum +
        (((L.drop (a + 1)).take (b - (a + 1))).map f_ang).sum +
        ((L.drop b).map f_ang).sum := by
      conv_lhs => rw [hsplit]
      simp only [List.map_append, List.sum_append]
    have hpos1 : 0 < ((L.take (a + 1)).map f_ang).sum := by
      have hne1 : L.take (a + 1) ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this; omega
      cases htk : L.take (a + 1) with
      | nil => exact (hne1 htk).elim
      | cons hd tl =>
        have hhd_in : hd ∈ L := List.mem_of_mem_take (by rw [htk]; exact List.mem_cons_self)
        have htl_nn : 0 ≤ (tl.map f_ang).sum := List.sum_nonneg (fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          exact (hpos_p q (List.mem_of_mem_take (by rw [htk]; exact List.mem_cons_of_mem _ hq))).le)
        simp only [List.map_cons, List.sum_cons]; linarith [hpos_p hd hhd_in]
    have hnn3 : 0 ≤ ((L.drop b).map f_ang).sum := List.sum_nonneg (fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact (hpos_p q (List.mem_of_mem_drop hq)).le)
    linarith
  intro L hLpos hLmem hnone0 hLch a m b ha hb ham hmb hdv_ab
  have hhalf : ∀ j (hj : j < L.length),
      (0 : ℝ) ≤ cross2D (dual2D R[i]!) (dual2D R[(starTri fplus L[0].1.1 L[0].2.1).2.1]!)
        (dual2D R[(starTri fplus L[j].1.1 L[j].2.1).2.2]!) := by
    intro j hj
    have h0i : (triEdge fplus[L[0].1.1]! L[0].2.1).1 = i :=
      (Finset.mem_filter.mp (hLmem _ (List.getElem_mem hLpos))).2
    have htf := hHull.2.2.2.2.2.1 fplus[L[j].1.1]! (hf_in L[j].1.1 L[j].1.2)
    have hv_lt : (starTri fplus L[j].1.1 L[j].2.1).2.2 < R.size := by
      rcases (starTri_geom R fplus L[j].1.1 L[j].2.2).2.2.2 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        rw [h]
      · exact htf.2.2.1
      · exact htf.1
      · exact htf.2.1
    have hnn := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none L[0].1.2 L[0].2.2 hnone0
      _ hv_lt
    rw [h0i] at hnn; exact hnn
  have hle_pi := starStep_chain_angle_le_pi hf_pos htw_fwd hLpos hLmem hLch hhalf
  let S := (L.drop (a + 1)).take (b - (a + 1))
  have hSlen : S.length = b - (a + 1) := by simp [S]; omega
  have hSget : ∀ j (hj : j < S.length), S[j] = L[a + 1 + j]'(by omega) := fun j hj ↦ by
    simp [S, List.getElem_take, List.getElem_drop]
  have hSmem : ∀ p ∈ S, p ∈ starSlots fplus i := fun p hp ↦
    hLmem p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
  have hSch : ∀ j (hj : j + 1 < S.length),
      starStep twins S[j].1.1 S[j].2.1 = some (S[j + 1].1.1, S[j + 1].2.1) := by
    intro j hj; rw [hSget j (by omega), hSget (j + 1) hj]
    have hL_eq : L[a + 1 + j + 1]'(by omega) = L[a + 1 + (j + 1)]'(by omega) := by congr 1
    have h := hLch (a + 1 + j) (by omega)
    rwa [hL_eq] at h
  have hSlt := hslice_ang_lt L a b (by omega) hb hLmem hle_pi
  have ht_a := hface_ties L[a].1.1 L[a].1.1 L[a].1.2 L[a].1.2 L[a].2.1 L[a].2.2 rfl
  have ht_b := hface_ties L[a].1.1 L[b].1.1 L[a].1.2 L[b].1.2 L[b].2.1 L[b].2.2 hdv_ab.symm
  have hia : (starTri fplus L[a].1.1 L[a].2.1).1 = i :=
    (Finset.mem_filter.mp (hLmem _ (List.getElem_mem ha))).2
  have hS0_out : (starTri fplus (S[0]'(by omega)).1.1 (S[0]'(by omega)).2.1).2.1 =
      (starTri fplus L[a].1.1 L[a].2.1).2.2 := by
    have h0eq : S[0]'(by omega) = L[a + 1]'(by omega) := hSget 0 (by omega)
    rw [h0eq]
    have hst := starStep_mem htw_fwd L[a].1.2 L[a].2.2 hia (hLch a (by omega))
    exact hst.2.2.2
  have hSl_in : (starTri fplus (S[S.length - 1]'(by omega)).1.1
        (S[S.length - 1]'(by omega)).2.1).2.2 =
      (starTri fplus L[b].1.1 L[b].2.1).2.1 := by
    have hleq : S[S.length - 1]'(by omega) = L[b - 1]'(by omega) := by
      rw [hSget (S.length - 1) (by omega)]; congr 1; omega
    rw [hleq]
    have hhi : (triEdge fplus[L[b - 1].1.1]! L[b - 1].2.1).1 = i :=
      (Finset.mem_filter.mp (hLmem _ (List.getElem_mem (by omega)))).2
    have hstep_b := hLch (b - 1) (by omega)
    have hbeq : L[b - 1 + 1]'(by omega) = L[b] := by congr 1; omega
    rw [hbeq] at hstep_b
    exact (starStep_mem htw_fwd L[b - 1].1.2 L[b - 1].2.2 hhi hstep_b).2.2.2.symm
  have hres := hsubchain_coplanar L[a].1.1 L[a].1.2 S (by omega) hSmem hSch hSlt
    (by rw [← hia]; exact ht_a.1) (by rw [hS0_out]; exact ht_a.2.2)
    (by rw [hSl_in]; exact ht_b.2.1) (m - (a + 1)) (by omega)
  have hmeq : (S[m - (a + 1)]'(by omega)).1.1 = (L[m]'(by omega)).1.1 := by
    have h1 : S[m - (a + 1)]'(by omega) = L[m]'(by omega) := by
      rw [hSget (m - (a + 1)) (by omega)]; congr 1; omega
    exact congrArg (fun p ↦ p.1.1) h1
  rw [← hmeq]; exact hres

private theorem coplanar_orbit_contiguous_int {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
        triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)))
    {i : ℕ} (hi : i < R.size) :
    ∀ (C : List (Fin fplus.size × Fin 3)), C.Nodup → ∀ (hCpos : 0 < C.length),
      (∀ p ∈ C, p ∈ starSlots fplus i) →
      (∀ j (hj : j < C.length),
        starStep twins C[j].1.1 C[j].2.1 =
          some ((C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos)).1.1,
            (C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos)).2.1)) →
      ∀ a b (ha : a < C.length) (hb : b < C.length), a < b →
        triDualVert R fplus[C[a].1.1]! = triDualVert R fplus[C[b].1.1]! →
        (∀ m (hm : m < C.length), a < m → m < b →
          triDualVert R fplus[C[m].1.1]! = triDualVert R fplus[C[a].1.1]!) ∨
        (∀ m (hm : m < C.length), (b < m ∨ m < a) →
          triDualVert R fplus[C[m].1.1]! = triDualVert R fplus[C[a].1.1]!) := by
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have hsubchain_coplanar := subchain_coplanar_aux hHull hf_in hf_pos htw_fwd hi
  have hface_ties := face_ties_aux hHull hf_in hf_pos
  intro C hCnd hCpos hCmem hCch a b ha hb hab hdv_ab
  -- Total cycle angle is EXACTLY `2π` (`≥ 2π` by `dual_star_cycle_angle_ge` and `≤ 2π` by
  -- `total_angle_le`):
  let f_ang : (Fin fplus.size × Fin 3) → ℝ := fun p ↦
    ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
      (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)
  have hC_ge := dual_star_cycle_angle_ge hf_pos htw_fwd hCpos hCmem hCch
  have hC_le : (C.map f_ang).sum ≤ 2 * Real.pi := by
    have hsub : C.toFinset ⊆ starSlots fplus i := fun p hp ↦ hCmem p (List.mem_toFinset.mp hp)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ ↦ by
      have hi_eq : (starTri fplus p.1.1 p.2.1).1 = i := (Finset.mem_filter.mp hp).2
      have hg := (starTri_geom R fplus p.1.1 p.2.2).1; rw [hi_eq] at hg
      have hpos : 0 < cross2D (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
          (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!) := by
        rw [hg]; exact hf_pos p.1.1 p.1.2
      exact (ccwAngle_bounds hpos).1.le)
    rw [List.sum_toFinset _ hCnd] at hle
    exact le_trans hle (dual_star_total_angle_le hHull hf_in hf_pos hf_nodup i)
  have hC_eq : (C.map f_ang).sum = 2 * Real.pi := le_antisymm hC_le hC_ge
  -- Split `C` (rotated by `a`) into `[C[a]]`, `S1 = C[a+1 .. b-1]`, `[C[b]]`, `S2 = C[b+1 ..
  -- a-1]`:
  let Cr := C.rotate a
  have hCr_len : Cr.length = C.length := List.length_rotate C a
  have hCr_get : ∀ k (hk : k < Cr.length), Cr[k] = C[(k + a) % C.length]'(Nat.mod_lt _ hCpos) :=
    fun _ _ ↦ by simp [Cr, List.getElem_rotate]
  let d := b - a
  have hd1 : 1 ≤ d := by omega
  have hd_lt : d < Cr.length := by omega
  let S1 := (Cr.drop 1).take (d - 1)
  let S2 := Cr.drop (d + 1)
  have hS1_len : S1.length = d - 1 := by simp [S1]; omega
  have hS2_len : S2.length = Cr.length - (d + 1) := by simp [S2]
  have hCr_split : Cr = [Cr[0]'(by omega)] ++ S1 ++ [Cr[d]'(by omega)] ++ S2 := by
    have h1 : Cr = Cr.take 1 ++ Cr.drop 1 := (List.take_append_drop 1 Cr).symm
    have h2 : Cr.drop 1 = S1 ++ (Cr.drop 1).drop (d - 1) := (List.take_append_drop _ _).symm
    have h3 : (Cr.drop 1).drop (d - 1) = Cr.drop d := by
      rw [List.drop_drop, show 1 + (d - 1) = d by omega]
    have h4 : Cr.drop d = [Cr[d]'(by omega)] ++ S2 :=
      List.drop_eq_getElem_cons (show d < Cr.length by omega)
    have h5 : Cr.take 1 = [Cr[0]'(by omega)] := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 _
        have hj0 : j = 0 := by simp at hj1; omega
        subst hj0; simp
    rw [List.append_assoc, List.append_assoc, ← h4, ← h3, ← h2, ← h5, ← h1]
  have hsum_all : (S1.map f_ang).sum + (S2.map f_ang).sum +
      f_ang (Cr[0]'(by omega)) + f_ang (Cr[d]'(by omega)) = 2 * Real.pi := by
    have hrot_sum : (Cr.map f_ang).sum = 2 * Real.pi := by
      rw [← hC_eq]; exact ((List.rotate_perm C a).map f_ang).sum_eq
    conv_lhs at hrot_sum => rw [hCr_split]
    simp only [List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton] at hrot_sum
    linarith
  have hpos_f : ∀ p ∈ C, 0 < f_ang p := fun p hp ↦ by
    have hi_eq : (starTri fplus p.1.1 p.2.1).1 = i := (Finset.mem_filter.mp (hCmem p hp)).2
    have hg := (starTri_geom R fplus p.1.1 p.2.2).1; rw [hi_eq] at hg
    have hpos : 0 < cross2D (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!) := by
      rw [hg]; exact hf_pos p.1.1 p.1.2
    exact (ccwAngle_bounds hpos).1
  have hCr_mem : ∀ p ∈ Cr, p ∈ C := fun p hp ↦ List.mem_rotate.mp hp
  have hCr_ch : ∀ j (hj : j < Cr.length),
      starStep twins Cr[j].1.1 Cr[j].2.1 =
        some ((Cr[(j + 1) % Cr.length]'(Nat.mod_lt _ (by omega))).1.1,
          (Cr[(j + 1) % Cr.length]'(Nat.mod_lt _ (by omega))).2.1) := by
    intro j hj
    rw [hCr_get j hj, hCr_get ((j + 1) % Cr.length) (Nat.mod_lt _ (by omega))]
    have h := hCch ((j + a) % C.length) (Nat.mod_lt _ hCpos)
    have hC_eq : C[(((j + a) % C.length) + 1) % C.length]'(Nat.mod_lt _ hCpos) =
        C[((j + 1) % Cr.length + a) % C.length]'(Nat.mod_lt _ hCpos) := by
      congr 1; rw [hCr_len, Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    rwa [hC_eq] at h
  have hCr0 : Cr[0]'(by omega) = C[a] := by
    rw [hCr_get 0 (by omega)]; congr 1; simp [Nat.mod_eq_of_lt ha]
  have hCrd : Cr[d]'(by omega) = C[b] := by
    rw [hCr_get d hd_lt]; congr 1
    rw [show d + a = b by omega, Nat.mod_eq_of_lt hb]
  have hpa := hpos_f (Cr[0]'(by omega)) (hCr_mem _ (List.getElem_mem (by omega)))
  have hpb := hpos_f (Cr[d]'(by omega)) (hCr_mem _ (List.getElem_mem hd_lt))
  -- At least ONE of `(S1.map f_ang).sum` or `(S2.map f_ang).sum` is STRICTLY `< π`!
  -- (Because their sum is `2π - f_ang(a) - f_ang(b) < 2π`!)
  have hor_lt : (S1.map f_ang).sum < Real.pi ∨ (S2.map f_ang).sum < Real.pi := by
    by_contra hboth; push Not at hboth; linarith
  have ht_a := hface_ties C[a].1.1 C[a].1.1 C[a].1.2 C[a].1.2 C[a].2.1 C[a].2.2 rfl
  have ht_b := hface_ties C[a].1.1 C[b].1.1 C[a].1.2 C[b].1.2 C[b].2.1 C[b].2.2 hdv_ab.symm
  rcases hor_lt with hlt1 | hlt2
  · left
    intro m hm ham hmb
    have hS1ne : 0 < S1.length := by omega
    have hS1get : ∀ j (hj : j < S1.length), S1[j] = Cr[1 + j]'(by omega) := fun j hj ↦ by
      simp only [S1, List.getElem_take, List.getElem_drop]
    have hS1mem : ∀ p ∈ S1, p ∈ starSlots fplus i := fun p hp ↦
      hCmem p (hCr_mem p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
    have hS1ch : ∀ j (hj : j + 1 < S1.length),
        starStep twins S1[j].1.1 S1[j].2.1 = some (S1[j + 1].1.1, S1[j + 1].2.1) := by
      intro j hj; rw [hS1get j (by omega), hS1get (j + 1) hj]
      have h := hCr_ch (1 + j) (by omega)
      have hCr_eq : Cr[(1 + j + 1) % Cr.length]'(Nat.mod_lt _ (by omega)) =
          Cr[1 + (j + 1)]'(by omega) := by
        congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rwa [hCr_eq] at h
    have hia : (starTri fplus C[a].1.1 C[a].2.1).1 = i :=
      (Finset.mem_filter.mp (hCmem _ (List.getElem_mem ha))).2
    have hS1_0 : (starTri fplus (S1[0]'hS1ne).1.1 (S1[0]'hS1ne).2.1).2.1 =
        (starTri fplus C[a].1.1 C[a].2.1).2.2 := by
      have h0eq : S1[0]'hS1ne = Cr[1]'(by omega) := hS1get 0 hS1ne
      rw [h0eq]
      have h := hCr_ch 0 (by omega)
      have h1eq : Cr[(0 + 1) % Cr.length]'(Nat.mod_lt _ (by omega)) = Cr[1]'(by omega) := by
        congr 1; exact Nat.mod_eq_of_lt (by omega)
      rw [h1eq, hCr0] at h
      exact (starStep_mem htw_fwd C[a].1.2 C[a].2.2 hia h).2.2.2
    have hS1_last : (starTri fplus (S1[S1.length - 1]'(by omega)).1.1
          (S1[S1.length - 1]'(by omega)).2.1).2.2 =
        (starTri fplus C[b].1.1 C[b].2.1).2.1 := by
      have hleq : S1[S1.length - 1]'(by omega) = Cr[d - 1]'(by omega) := by
        rw [hS1get (S1.length - 1) (by omega)]; congr 1; omega
      rw [hleq]
      have hhi : (triEdge fplus[Cr[d - 1].1.1]! Cr[d - 1].2.1).1 = i :=
        (Finset.mem_filter.mp (hCmem _ (hCr_mem _ (List.getElem_mem (by omega))))).2
      have h := hCr_ch (d - 1) (by omega)
      have hdeq : Cr[(d - 1 + 1) % Cr.length]'(Nat.mod_lt _ (by omega)) = C[b] := by
        rw [← hCrd]; congr 1; rw [show d - 1 + 1 = d by omega, Nat.mod_eq_of_lt hd_lt]
      rw [hdeq] at h
      exact (starStep_mem htw_fwd Cr[d - 1].1.2 Cr[d - 1].2.2 hhi h).2.2.2.symm
    have hres := hsubchain_coplanar C[a].1.1 C[a].1.2 S1 hS1ne hS1mem hS1ch hlt1
      (by rw [← hia]; exact ht_a.1) (by rw [hS1_0]; exact ht_a.2.2)
      (by rw [hS1_last]; exact ht_b.2.1) (m - a - 1) (by omega)
    have hmeq : (S1[m - a - 1]'(by omega)).1.1 = C[m].1.1 := by
      have h1 : S1[m - a - 1]'(by omega) = C[m] := by
        rw [hS1get (m - a - 1) (by omega), hCr_get (1 + (m - a - 1)) (by omega)]
        congr 1; rw [show 1 + (m - a - 1) + a = m by omega, Nat.mod_eq_of_lt hm]
      exact congrArg (fun p ↦ p.1.1) h1
    rw [← hmeq]; exact hres
  · right
    intro m hm hcomp
    have hS2ne : 0 < S2.length := by
      rcases hcomp with h1 | h2 <;> omega
    have hS2get : ∀ j (hj : j < S2.length), S2[j] = Cr[d + 1 + j]'(by omega) := fun j hj ↦ by
      simp only [S2, List.getElem_drop]
    have hS2mem : ∀ p ∈ S2, p ∈ starSlots fplus i := fun p hp ↦
      hCmem p (hCr_mem p (List.mem_of_mem_drop hp))
    have hS2ch : ∀ j (hj : j + 1 < S2.length),
        starStep twins S2[j].1.1 S2[j].2.1 = some (S2[j + 1].1.1, S2[j + 1].2.1) := by
      intro j hj; rw [hS2get j (by omega), hS2get (j + 1) hj]
      have h := hCr_ch (d + 1 + j) (by omega)
      have hCr_eq : Cr[(d + 1 + j + 1) % Cr.length]'(Nat.mod_lt _ (by omega)) =
          Cr[d + 1 + (j + 1)]'(by omega) := by
        congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rwa [hCr_eq] at h
    have hia : (starTri fplus C[a].1.1 C[a].2.1).1 = i :=
      (Finset.mem_filter.mp (hCmem _ (List.getElem_mem ha))).2
    have hib : (starTri fplus C[b].1.1 C[b].2.1).1 = i :=
      (Finset.mem_filter.mp (hCmem _ (List.getElem_mem hb))).2
    have hS2_0 : (starTri fplus (S2[0]'hS2ne).1.1 (S2[0]'hS2ne).2.1).2.1 =
        (starTri fplus C[b].1.1 C[b].2.1).2.2 := by
      have h0eq : S2[0]'hS2ne = Cr[d + 1]'(by omega) := hS2get 0 hS2ne
      rw [h0eq]
      have h := hCr_ch d hd_lt
      have hd1eq : Cr[(d + 1) % Cr.length]'(Nat.mod_lt _ (by omega)) = Cr[d + 1]'(by omega) := by
        congr 1; exact Nat.mod_eq_of_lt (by omega)
      rw [hd1eq, hCrd] at h
      exact (starStep_mem htw_fwd C[b].1.2 C[b].2.2 hib h).2.2.2
    have hS2_last : (starTri fplus (S2[S2.length - 1]'(by omega)).1.1
          (S2[S2.length - 1]'(by omega)).2.1).2.2 =
        (starTri fplus C[a].1.1 C[a].2.1).2.1 := by
      have hleq : S2[S2.length - 1]'(by omega) = Cr[Cr.length - 1]'(by omega) := by
        rw [hS2get (S2.length - 1) (by omega)]; congr 1; omega
      rw [hleq]
      have hhi : (triEdge fplus[Cr[Cr.length - 1].1.1]! Cr[Cr.length - 1].2.1).1 = i :=
        (Finset.mem_filter.mp (hCmem _ (hCr_mem _ (List.getElem_mem (by omega))))).2
      have h := hCr_ch (Cr.length - 1) (by omega)
      have h0eq : Cr[(Cr.length - 1 + 1) % Cr.length]'(Nat.mod_lt _ (by omega)) = C[a] := by
        rw [← hCr0]; congr 1; rw [show Cr.length - 1 + 1 = Cr.length by omega, Nat.mod_self]
      rw [h0eq] at h
      exact (starStep_mem htw_fwd Cr[Cr.length - 1].1.2 Cr[Cr.length - 1].2.2 hhi h).2.2.2.symm
    let idx_m := if b < m then m - b - 1 else C.length - b - 1 + m
    have hidx_lt : idx_m < S2.length := by
      dsimp only [idx_m]; split_ifs <;> rcases hcomp with h1 | h2 <;> omega
    have hres := hsubchain_coplanar C[a].1.1 C[a].1.2 S2 hS2ne hS2mem hS2ch hlt2
      (by rw [← hia]; exact ht_a.1) (by rw [hS2_0]; exact ht_b.2.2)
      (by rw [hS2_last]; exact ht_a.2.1) idx_m hidx_lt
    have hmeq : (S2[idx_m]'hidx_lt).1.1 = C[m].1.1 := by
      have h1 : S2[idx_m]'hidx_lt = C[m] := by
        rw [hS2get idx_m hidx_lt, hCr_get (d + 1 + idx_m) (by omega)]
        congr 1
        dsimp only [idx_m]; split_ifs with hbm
        · rw [show d + 1 + (m - b - 1) + a = m by omega, Nat.mod_eq_of_lt hm]
        · have hma : m < a := by
            rcases hcomp with h1 | h2
            · exact (hbm h1).elim
            · exact h2
          rw [show d + 1 + (C.length - b - 1 + m) + a = m + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      exact congrArg (fun p ↦ p.1.1) h1
    rw [← hmeq]; exact hres

/-- **Coplanar Arc Contiguity**: in the `starStep` orbit `L` of `starSlots fplus i`:
- For a boundary site (linear path), whenever `a < m < b` and
  `triDualVert(L[a]) = triDualVert(L[b])`, then `triDualVert(L[m]) = triDualVert(L[a])`.
- For an interior site (closed cycle), whenever `a < b` and
  `triDualVert(L[a]) = triDualVert(L[b])`, either all `m ∈ (a, b)` or all
  `m ∈ (b, L.length) ∪ [0, a)` have `triDualVert(L[m]) = triDualVert(L[a])`. -/
theorem coplanar_orbit_contiguous {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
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
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)))
    {i : ℕ} (hi : i < R.size) :
    (∀ (L : List (Fin fplus.size × Fin 3)) (hLpos : 0 < L.length),
      (∀ p ∈ L, p ∈ starSlots fplus i) →
      twins[3 * (L[0]'hLpos).1.1 + (L[0]'hLpos).2.1]! = none →
      (∀ j (hj : j + 1 < L.length),
        starStep twins L[j].1.1 L[j].2.1 = some (L[j + 1].1.1, L[j + 1].2.1)) →
      ∀ a m b (ha : a < L.length) (hb : b < L.length), a < m → (hmb : m < b) →
        triDualVert R fplus[L[a].1.1]! = triDualVert R fplus[L[b].1.1]! →
        triDualVert R fplus[(L[m]'(by omega)).1.1]! = triDualVert R fplus[L[a].1.1]!) ∧
    (∀ (C : List (Fin fplus.size × Fin 3)), C.Nodup → ∀ (hCpos : 0 < C.length),
      (∀ p ∈ C, p ∈ starSlots fplus i) →
      (∀ j (hj : j < C.length),
        starStep twins C[j].1.1 C[j].2.1 =
          some ((C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos)).1.1,
            (C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos)).2.1)) →
      ∀ a b (ha : a < C.length) (hb : b < C.length), a < b →
        triDualVert R fplus[C[a].1.1]! = triDualVert R fplus[C[b].1.1]! →
        (∀ m (hm : m < C.length), a < m → m < b →
          triDualVert R fplus[C[m].1.1]! = triDualVert R fplus[C[a].1.1]!) ∨
        (∀ m (hm : m < C.length), (b < m ∨ m < a) →
          triDualVert R fplus[C[m].1.1]! = triDualVert R fplus[C[a].1.1]!)) :=
  ⟨coplanar_orbit_contiguous_bdy hHull hf_in hf_pos hf_mem htw hi,
   coplanar_orbit_contiguous_int hHull hf_in hf_pos hf_nodup htw hi⟩

/-- Every interior site's dual star visits at least 3 distinct coplanar dual vertices! -/
theorem interior_star_ge_three_comps {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {i : ℕ} (hi : i < R.size)
    {C : List (Fin fplus.size × Fin 3)} (hCpos : 0 < C.length)
    (hCmem : ∀ p ∈ C, p ∈ starSlots fplus i)
    (hCch : ∀ j (hj : j < C.length),
      starStep twins C[j].1.1 C[j].2.1 =
        some ((C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos)).1.1,
          (C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos)).2.1)) :
    ∃ (a b c : ℕ) (ha : a < C.length) (hb : b < C.length) (hc : c < C.length),
      triDualVert R fplus[(C[a]'ha).1.1]! ≠ triDualVert R fplus[(C[b]'hb).1.1]! ∧
      triDualVert R fplus[(C[b]'hb).1.1]! ≠ triDualVert R fplus[(C[c]'hc).1.1]! ∧
      triDualVert R fplus[(C[c]'hc).1.1]! ≠ triDualVert R fplus[(C[a]'ha).1.1]! := by
  -- 1. Cannot have all faces in `C` sharing ONE dual vertex `q₀`: all rays lie in open half-plane
  --    `{coplanarTangent R[i]! q₀ < 0}`!
  have hex2 : ∃ (j : ℕ) (hj : j < C.length),
      triDualVert R fplus[(C[j]'hj).1.1]! ≠ triDualVert R fplus[(C[0]'hCpos).1.1]! := by
    by_contra hall; push Not at hall
    set q₀ := triDualVert R fplus[C[0].1.1]!
    -- Every `m = (starTri ... C[j]).2.1` ties with `i` at `q₀`, so `coplanarTangent < 0`!
    -- Choose a unit direction `v = (R[i].1 - q₀.1, R[i].2 - q₀.2) ≠ 0`, then all `dual2D R[m] -
    -- dual2D R[i]`
    -- have negative dot product with `v`, so their rotated `x`-coordinates along `v` are `< 0`,
    -- which forces total angle of `C` to be `< π`, contradicting `dual_star_cycle_angle_ge` (≥ 2π)!
    -- Even simpler: pick the ray with smallest/largest angle? No! Use the exact identity:
    -- Since `L(P) = v.1 * (P.1 - O.1) + v.2 * (P.2 - O.2) < 0` for EVERY vertex of `C`,
    -- `v ≠ (0, 0)`, so `P_j - O` never hits the positive ray `+v`, which means `C` cannot wind
    -- around `O` — specifically, for `z_j = (toC P_j - toC O) / (-toC v)`, every `z_j` has `z_j.re
    -- > 0`!
    -- Therefore EVERY `z_j` has `z_j.arg ∈ (-π/2, π/2)`, and for `0 < cross2D O P_j P_{j+1}`,
    -- `arg (z_{j+1} / z_j) = z_{j+1}.arg - z_j.arg` (since `z_{j+1}.arg - z_j.arg ∈ (-π, π)`!),
    -- so the telescoping sum of `ccwAngle` over `C` equals `0`, contradicting `≥ 2π`!
    have hlt_vert : ∀ j (hj : j < C.length),
        let u := (starTri fplus C[j].1.1 C[j].2.1).2.1
        u < R.size ∧ u ≠ i ∧ diagramFn R[u]! q₀ = diagramFn R[i]! q₀ := by
      intro j hj
      have htf := hHull.2.2.2.2.2.1 fplus[C[j].1.1]! (hf_in C[j].1.1 C[j].1.2)
      have hdv := hall j hj
      have heq := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos C[j].1.1 C[j].1.2))
      change diagramFn R[fplus[C[j].1.1]!.2.1]! (triDualVert R fplus[C[j].1.1]!) =
          diagramFn R[fplus[C[j].1.1]!.1]! (triDualVert R fplus[C[j].1.1]!) ∧
        diagramFn R[fplus[C[j].1.1]!.2.2]! (triDualVert R fplus[C[j].1.1]!) =
          diagramFn R[fplus[C[j].1.1]!.1]! (triDualVert R fplus[C[j].1.1]!) at heq
      rw [hdv] at heq
      have hi_eq : (starTri fplus C[j].1.1 C[j].2.1).1 = i :=
        (Finset.mem_filter.mp (hCmem _ (List.getElem_mem hj))).2
      rcases (starTri_geom R fplus C[j].1.1 C[j].2.2).2.2.2 with
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
        rw [hi_eq] at h1
      · exact ⟨by rw [h2]; exact htf.2.1, by rw [h2, h1]; exact htf.2.2.2.1.symm,
          by rw [h2, h1]; linarith⟩
      · exact ⟨by rw [h2]; exact htf.2.2.1, by rw [h2, h1]; exact htf.2.2.2.2.1.symm,
          by rw [h2, h1]; linarith⟩
      · exact ⟨by rw [h2]; exact htf.1, by rw [h2, h1]; exact htf.2.2.2.2.2.1.symm,
          by rw [h2, h1]; linarith⟩
    let v : ℂ := ⟨q₀.1 - R[i]!.1, q₀.2 - R[i]!.2⟩
    have hv_ne : v ≠ 0 := by
      have h0 := hlt_vert 0 hCpos
      have hneg := coplanarTangent_neg_of_tie hHull.2.1 hi h0.1 h0.2.1 h0.2.2
      intro hv0
      have hx : q₀.1 = R[i]!.1 := sub_eq_zero.mp (congrArg Complex.re hv0)
      have hy : q₀.2 = R[i]!.2 := sub_eq_zero.mp (congrArg Complex.im hv0)
      simp only [coplanarTangent, hx, hy, sub_self, zero_mul, add_zero] at hneg
      linarith
    set O := dual2D R[i]!
    let z : Fin C.length → ℂ := fun j ↦
      (toC (dual2D R[(starTri fplus C[j.1].1.1 C[j.1].2.1).2.1]!) - toC O) / v
    have hz_re_pos : ∀ j : Fin C.length, 0 < (z j).re := by
      intro j
      have hj := hlt_vert j.1 j.2
      have hneg := coplanarTangent_neg_of_tie hHull.2.1 hi hj.1 hj.2.1 hj.2.2
      have hden : 0 < v.re * v.re + v.im * v.im := by
        by_contra hle
        exact hv_ne (Complex.ext
          (by simp only [Complex.zero_re]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])
          (by simp only [Complex.zero_im]; nlinarith [sq_nonneg v.re, sq_nonneg v.im]))
      have hre : (z j).re = (-coplanarTangent R[i]! q₀
          (dual2D R[(starTri fplus C[j.1].1.1 C[j.1].2.1).2.1]!)) / (v.re * v.re +
            v.im * v.im) := by
        simp only [z, Complex.div_re, Complex.normSq_apply, toC_eq, Complex.sub_re, Complex.sub_im,
          coplanarTangent, v]
        ring
      rw [hre]; exact div_pos (by linarith) hden
    have hz_arg_bd : ∀ j : Fin C.length, -(Real.pi / 2) < (z j).arg ∧ (z j).arg < Real.pi / 2 :=
      fun j ↦ abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hz_re_pos j)))
    have hstep_arg : ∀ j : Fin C.length,
        ccwAngle O (dual2D R[(starTri fplus C[j.1].1.1 C[j.1].2.1).2.1]!)
          (dual2D R[(starTri fplus C[j.1].1.1 C[j.1].2.1).2.2]!) =
        (z ⟨(j.1 + 1) % C.length, Nat.mod_lt _ hCpos⟩).arg - (z j).arg := by
      intro j
      have hj_i : (triEdge fplus[C[j.1].1.1]! C[j.1].2.1).1 = i :=
        (Finset.mem_filter.mp (hCmem _ (List.getElem_mem j.2))).2
      have hst := starStep_mem htw_fwd C[j.1].1.2 C[j.1].2.2 hj_i (hCch j.1 j.2)
      set j1 : Fin C.length := ⟨(j.1 + 1) % C.length, Nat.mod_lt _ hCpos⟩
      have hdiv : (toC (dual2D R[(starTri fplus C[j.1].1.1 C[j.1].2.1).2.2]!) - toC O) /
          (toC (dual2D R[(starTri fplus C[j.1].1.1 C[j.1].2.1).2.1]!) - toC O) = z j1 / z j := by
        dsimp only [z, j1, starTri_eq]; rw [hst.2.2.2, div_div_div_cancel_right₀ hv_ne]
      have hz_ne1 : z j1 ≠ 0 := fun h ↦ by have := hz_re_pos j1; rw [h] at this; simp at this
      have hz_ne0 : z j ≠ 0 := fun h ↦ by have := hz_re_pos j; rw [h] at this; simp at this
      have h1 := Complex.norm_mul_exp_arg_mul_I (z j1)
      have h2 := Complex.norm_mul_exp_arg_mul_I (z j)
      have h3 := Complex.norm_mul_exp_arg_mul_I (z j1 / z j)
      have hexp : Complex.exp (((z j1 / z j).arg : ℂ) * Complex.I) =
          Complex.exp ((((z j1).arg - (z j).arg : ℝ) : ℂ) * Complex.I) := by
        have hmul : (‖z j1 / z j‖ : ℂ) * Complex.exp (((z j1 / z j).arg : ℂ) * Complex.I) =
            (‖z j1 / z j‖ : ℂ) * Complex.exp ((((z j1).arg - (z j).arg : ℝ) : ℂ) * Complex.I) := by
          have h12 : z j1 / z j = ((‖z j1‖ : ℂ) / (‖z j‖ : ℂ)) *
              Complex.exp ((((z j1).arg - (z j).arg : ℝ) : ℂ) * Complex.I) := by
            calc z j1 / z j = ((‖z j1‖ : ℂ) * Complex.exp (((z j1).arg : ℂ) * Complex.I)) /
                  ((‖z j‖ : ℂ) * Complex.exp (((z j).arg : ℂ) * Complex.I)) := by rw [h1, h2]
              _ = ((‖z j1‖ : ℂ) / (‖z j‖ : ℂ)) *
                  Complex.exp ((((z j1).arg - (z j).arg : ℝ) : ℂ) * Complex.I) := by
                rw [mul_div_mul_comm, ← Complex.exp_sub, Complex.ofReal_sub, sub_mul]
          conv_lhs => rw [h3, h12]
          congr 1
          exact (by rw [norm_div (z j1) (z j), Complex.ofReal_div] :
            (‖z j1 / z j‖ : ℂ) = (‖z j1‖ : ℂ) / (‖z j‖ : ℂ)).symm
        exact mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr (div_ne_zero hz_ne1 hz_ne0))
          hmul
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have him := congrArg Complex.im hk; simp [Complex.mul_im] at him
      have hb0 := hz_arg_bd j; have hb1 := hz_arg_bd j1
      have hpos_t : 0 < cross2D O (dual2D R[(starTri fplus C[j.1].1.1 C[j.1].2.1).2.1]!)
          (dual2D R[(starTri fplus C[j.1].1.1 C[j.1].2.1).2.2]!) := by
        have hg := (starTri_geom R fplus C[j.1].1.1 C[j.1].2.2).1
        change (starTri fplus C[j.1].1.1 C[j.1].2.1).1 = i at hj_i
        rw [hj_i] at hg
        change 0 < cross2D (dual2D R[i]!) _ _; rw [hg]; exact hf_pos C[j.1].1.1 C[j.1].1.2
      have hba := ccwAngle_bounds hpos_t
      dsimp only [ccwAngle_eq] at hba ⊢; rw [hdiv] at hba ⊢
      have hk0 : k = 0 := by
        by_contra hne_k
        rcases lt_or_gt_of_ne hne_k with hlt_k | hgt_k
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt_k
          nlinarith [Real.pi_pos]
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt_k
          nlinarith [Real.pi_pos]
      subst hk0; simp at him; linarith
    have hsum0 : (C.map fun p ↦ ccwAngle O (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)).sum = 0 := by
      have h1 : (C.map fun p ↦ ccwAngle O (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
          (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)).sum =
          ∑ j : Fin C.length,
            ((z ⟨(j.1 + 1) % C.length, Nat.mod_lt _ hCpos⟩).arg - (z j).arg) := by
        rw [← Fin.sum_univ_getElem (l := C.map _)]
        refine Finset.sum_bij
          (fun (j : Fin (C.map _).length) _ ↦ (⟨j.1, by simpa using j.2⟩ : Fin C.length))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ ↦ ⟨⟨b.1, by simp [b.2]⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ ↦ ?_)
        simp only [List.getElem_map]
        exact hstep_arg ⟨j.1, by simpa using j.2⟩
      rw [h1, Finset.sum_sub_distrib]
      have hbij : (∑ j : Fin C.length, (z ⟨(j.1 + 1) % C.length, Nat.mod_lt _ hCpos⟩).arg) =
          ∑ j : Fin C.length, (z j).arg := by
        refine Finset.sum_bij (fun j _ ↦ ⟨(j.1 + 1) % C.length, Nat.mod_lt _ hCpos⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
        · intro a _ b _ h; simp only [Fin.ext_iff] at h
          apply Fin.ext
          by_cases ha1 : a.1 + 1 < C.length <;> by_cases hb1 : b.1 + 1 < C.length
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h; omega
          · rw [Nat.mod_eq_of_lt ha1, show b.1 + 1 = C.length by omega, Nat.mod_self] at h; omega
          · rw [show a.1 + 1 = C.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at h; omega
          · omega
        · intro b _
          refine ⟨⟨(b.1 + C.length - 1) % C.length, Nat.mod_lt _ hCpos⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp only
          by_cases hb0 : b.1 = 0
          · have h1 : b.1 + C.length - 1 = C.length - 1 := by omega
            have h2 : (C.length - 1) % C.length = C.length - 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, h2, show C.length - 1 + 1 = C.length by omega, Nat.mod_self, hb0]
          · have h1 : b.1 + C.length - 1 = b.1 - 1 + C.length := by omega
            have h2 : (b.1 - 1) % C.length = b.1 - 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, Nat.add_mod_right, h2, show b.1 - 1 + 1 = b.1 by omega, Nat.mod_eq_of_lt b.2]
      linarith
    have hge := dual_star_cycle_angle_ge hf_pos htw_fwd hCpos hCmem hCch
    linarith [Real.pi_pos]
  obtain ⟨j1, hj1, hq1_ne⟩ := hex2
  -- 2. Cannot have ONLY 2 distinct dual vertices `{q₀, q₁}` along `C`:
  by_contra hno3; push Not at hno3
  have hall2 : ∀ (j : ℕ) (hj : j < C.length),
      triDualVert R fplus[(C[j]'hj).1.1]! = triDualVert R fplus[(C[0]'hCpos).1.1]! ∨
      triDualVert R fplus[(C[j]'hj).1.1]! = triDualVert R fplus[(C[j1]'hj1).1.1]! := by
    intro j hj
    by_contra hneither; push Not at hneither
    exact hneither.1 (hno3 0 j1 j hCpos hj1 hj hq1_ne.symm (Ne.symm hneither.2))
  -- Find a transition `t₁` where `q(t₁) = q₀` and `q(t₁+1) = q₁`, and a transition `t₂` where
  -- `q(t₂) = q₁` and `q(t₂+1) = q₀`!
  have hex_trans : ∀ (P : ℕ → Prop), P 0 → ¬P j1 →
      ∃ t < C.length, P t ∧ ¬P ((t + 1) % C.length) := by
    intro P hP0 hPj1
    by_contra hno; push Not at hno
    have hrec : ∀ k, k ≤ j1 → P k := by
      intro k; induction k with
      | zero => intro _; exact hP0
      | succ k ihk =>
        intro hk
        have h := hno k (by omega) (ihk (by omega))
        rwa [Nat.mod_eq_of_lt (by omega)] at h
    exact hPj1 (hrec j1 le_rfl)
  let P0 (k : ℕ) : Prop :=
    if hk : k < C.length then
      triDualVert R fplus[(C[k]'hk).1.1]! = triDualVert R fplus[(C[0]'hCpos).1.1]!
    else False
  obtain ⟨t1, ht1, h1a', h1b'⟩ := hex_trans P0 (by simp only [P0, hCpos, ↓reduceDIte])
    (by simp only [P0, hj1, ↓reduceDIte]; exact hq1_ne)
  have h1a : triDualVert R fplus[(C[t1]'ht1).1.1]! = triDualVert R fplus[(C[0]'hCpos).1.1]! := by
    simpa [P0, ht1] using h1a'
  have h1b : triDualVert R fplus[(C[(t1 + 1) % C.length]'(Nat.mod_lt _ hCpos)).1.1]! ≠
      triDualVert R fplus[(C[0]'hCpos).1.1]! := by
    simpa [P0, Nat.mod_lt _ hCpos] using h1b'
  have h1b_eq : triDualVert R fplus[(C[(t1 + 1) % C.length]'(Nat.mod_lt _ hCpos)).1.1]! =
      triDualVert R fplus[(C[j1]'hj1).1.1]! :=
    (hall2 ((t1 + 1) % C.length) (Nat.mod_lt _ hCpos)).resolve_left h1b
  have hex_trans2 : ∃ (t : ℕ) (ht : t < C.length),
      triDualVert R fplus[(C[t]'ht).1.1]! = triDualVert R fplus[(C[j1]'hj1).1.1]! ∧
      triDualVert R fplus[(C[(t + 1) % C.length]'(Nat.mod_lt _ hCpos)).1.1]! =
        triDualVert R fplus[(C[0]'hCpos).1.1]! := by
    by_contra hno; push Not at hno
    have hrec : ∀ d, triDualVert R fplus[(C[(j1 + d) % C.length]'(Nat.mod_lt _ hCpos)).1.1]! =
        triDualVert R fplus[(C[j1]'hj1).1.1]! := by
      intro d; induction d with
      | zero => simp [Nat.mod_eq_of_lt hj1]
      | succ d ihd =>
        have h := hno ((j1 + d) % C.length) (Nat.mod_lt _ hCpos) ihd
        have hC_eq : C[((j1 + d) % C.length + 1) % C.length]'(Nat.mod_lt _ hCpos) =
            C[(j1 + (d + 1)) % C.length]'(Nat.mod_lt _ hCpos) := by
          congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [hC_eq] at h
        exact (hall2 _ (Nat.mod_lt _ hCpos)).resolve_left h
    have h0 := hrec (C.length - j1)
    have hC0 : C[(j1 + (C.length - j1)) % C.length]'(Nat.mod_lt _ hCpos) = C[0]'hCpos := by
      congr 1; rw [show j1 + (C.length - j1) = C.length by omega, Nat.mod_self]
    rw [hC0] at h0
    exact hq1_ne h0.symm
  obtain ⟨t2, ht2, h2a, h2b⟩ := hex_trans2
  have hb1 := bisector_step_nonpos hHull hf_in hf_pos htw_fwd C[t1].1.2 C[t1].2.2
    (Finset.mem_filter.mp (hCmem _ (List.getElem_mem ht1))).2 (hCch t1 ht1)
  have hb2 := bisector_step_nonpos hHull hf_in hf_pos htw_fwd C[t2].1.2 C[t2].2.2
    (Finset.mem_filter.mp (hCmem _ (List.getElem_mem ht2))).2 (hCch t2 ht2)
  set b1 := (triEdge fplus[C[t1].1.1]! ((C[t1].2.1 + 2) % 3)).1
  set b2 := (triEdge fplus[C[t2].1.1]! ((C[t2].2.1 + 2) % 3)).1
  obtain ⟨lam1, _, hq_1, hneg1⟩ := hb1.2.2.2
  obtain ⟨lam2, _, hq_2, hneg2⟩ := hb2.2.2.2
  rw [h1a, h1b_eq] at hq_1 hneg1
  rw [h2a, h2b] at hq_2 hneg2
  have hl1 : lam1 < 0 := hneg1 hq1_ne
  have hl2 : lam2 < 0 := hneg2 hq1_ne.symm
  -- Adding `q₁ - q₀` and `q₀ - q₁` gives `lam1*(x_i - x_{b1}) + lam2*(x_i - x_{b2}) = 0` and
  -- `lam1*(y_{b1} - y_i) + lam2*(y_{b2} - y_i) = 0`, so `b1, i, b2` are collinear with `i` strictly
  -- between `b1` and `b2`, contradicting `collinear_diagramFn_strict_gt` at `q₀`!
  have hsum_x : lam1 * (R[i]!.1 - R[b1]!.1) + lam2 * (R[i]!.1 - R[b2]!.1) = 0 := by
    have h1 := congrArg Prod.fst hq_1; have h2 :=
      congrArg Prod.fst hq_2; dsimp only at h1 h2; linarith
  have hsum_y : lam1 * (R[b1]!.2 - R[i]!.2) + lam2 * (R[b2]!.2 - R[i]!.2) = 0 := by
    have h1 := congrArg Prod.snd hq_1; have h2 :=
      congrArg Prod.snd hq_2; dsimp only at h1 h2; linarith
  have hcol : cross2D (dual2D R[b1]!) (dual2D R[i]!) (dual2D R[b2]!) = 0 := by
    have h0 : lam1 * cross2D (dual2D R[b1]!) (dual2D R[i]!) (dual2D R[b2]!) = 0 := by
      simp only [cross2D_eq, dual2D_eq]
      linear_combination -(R[b2]!.1 - R[i]!.1) * hsum_y - (R[b2]!.2 - R[i]!.2) * hsum_x
    exact (mul_eq_zero.mp h0).resolve_left (ne_of_lt hl1)
  have htie1 : diagramFn R[i]! (triDualVert R fplus[C[0].1.1]!) =
      diagramFn R[b1]! (triDualVert R fplus[C[0].1.1]!) := by
    have h := hb1.2.2.1; rwa [h1a] at h
  have htie2 : diagramFn R[i]! (triDualVert R fplus[C[0].1.1]!) =
      diagramFn R[b2]! (triDualVert R fplus[C[0].1.1]!) := by
    have h := hb2.2.2.1; rw [h2a] at h
    -- `diagramFn R[i]! q₁ = diagramFn R[b2]! q₁` AND `q₀ = q₁ + lam2*(x_i - x_{b2}, y_{b2} - y_i)`,
    -- so `diagramFn R[i]! q₀ = diagramFn R[b2]! q₀` too!
    have hx2 := congrArg Prod.fst hq_2; have hy2 := congrArg Prod.snd hq_2; dsimp only at hx2 hy2
    simp only [diagramFn_eq] at h ⊢; rw [hx2, hy2]; linear_combination h
  -- Since `lam1 < 0, lam2 < 0` and `lam1*(x_i - x_{b1}) + lam2*(x_i - x_{b2}) = 0`, one of
  -- `b1 < i < b2` or `b2 < i < b1` holds!
  rcases lt_or_gt_of_ne hb1.2.1 with hlt1 | hgt1
  · have h1 := hHull.2.1 b1 i (by simpa using hb1.1) (by simpa using hi) hlt1
    simp only [Array.getElem_toList] at h1
    rw [← getElem!_pos R b1 hb1.1, ← getElem!_pos R i hi] at h1
    have hxb2 : R[i]!.1 < R[b2]!.1 := by nlinarith
    have hlt2 : i < b2 := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · linarith
      · have h2 := hHull.2.1 b2 i (by simpa using hb2.1) (by simpa using hi) hgt
        simp only [Array.getElem_toList] at h2
        rw [← getElem!_pos R b2 hb2.1, ← getElem!_pos R i hi] at h2; linarith
    have h2 := hHull.2.1 i b2 (by simpa using hi) (by simpa using hb2.1) hlt2
    simp only [Array.getElem_toList] at h2
    rw [← getElem!_pos R i hi, ← getElem!_pos R b2 hb2.1] at h2
    have hstr := collinear_diagramFn_strict_gt h1.1 h2.1 h2.2 h1.2 hcol
      (triDualVert R fplus[C[0].1.1]!)
    dsimp only at hstr; rw [← htie1, ← htie2] at hstr; linarith
  · have h1 := hHull.2.1 i b1 (by simpa using hi) (by simpa using hb1.1) hgt1
    simp only [Array.getElem_toList] at h1
    rw [← getElem!_pos R i hi, ← getElem!_pos R b1 hb1.1] at h1
    have hxb2 : R[b2]!.1 < R[i]!.1 := by nlinarith
    have hlt2 : b2 < i := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · linarith
      · have h2 := hHull.2.1 i b2 (by simpa using hi) (by simpa using hb2.1) hgt
        simp only [Array.getElem_toList] at h2
        rw [← getElem!_pos R i hi, ← getElem!_pos R b2 hb2.1] at h2; linarith
    have h2 := hHull.2.1 b2 i (by simpa using hb2.1) (by simpa using hi) hlt2
    simp only [Array.getElem_toList] at h2
    rw [← getElem!_pos R b2 hb2.1, ← getElem!_pos R i hi] at h2
    have hcol' : cross2D (dual2D R[b2]!) (dual2D R[i]!) (dual2D R[b1]!) = 0 := by
      simp only [cross2D_eq] at hcol ⊢; linarith
    have hstr := collinear_diagramFn_strict_gt h2.1 h1.1 h1.2 h2.2 hcol'
      (triDualVert R fplus[C[0].1.1]!)
    dsimp only at hstr; rw [← htie1, ← htie2] at hstr; linarith

end

end Papers.arxiv_2007_08123
