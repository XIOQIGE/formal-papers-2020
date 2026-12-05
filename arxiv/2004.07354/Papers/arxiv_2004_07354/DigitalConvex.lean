module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Crombez, Guilherme D. da Fonseca, Yan
   Gerard, "Efficient Algorithms for Battleship", arXiv:2004.07354,
   https://arxiv.org/abs/2004.07354. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07354.BlaschkeLebesgue
public import Papers.arxiv_2004_07354.HVConvex
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Digital Convex Shapes: Width Shooting Algorithm & `O(log log n)` Complexity (Section 4.2)

This module formalizes Section 4.2 of Crombez, da Fonseca, and Gerard (*Efficient Algorithms for
Battleship*, `arXiv:2004.07354`), together with non-degenerate intended-domain witness theorems
for all main predicates in the paper:

* `width_shooting_at_most_one_per_line` (**Claim 3, `c:dio`, `main.tex:460-462`**): after
  bidirectional ray shooting in a primitive direction `u`, the convex hull of the remaining
  possible positions `P'` contains at most one lattice point on each Diophantine line parallel
  to `u`.
* `card_hullLatticePoints_bidirRaySlice_le_width_add_one`: choosing `u = rot90 v` for a
  width-achieving primitive vector `v`, `|hullLatticePoints P'| ≤ w(P) + 1`.
* `widthBound` & `battleshipComplexity_le_digitalConvex`: the recursive width shooting algorithm
  (incurring `2` misses per step until `|hullLatticePoints P| < 25`, then at most `23` misses).
* `battleshipComplexity_le_digitalConvex`, `digitalConvex_battleshipComplexity_bigO`, and
  `digitalConvex_maxComplexity_isBigO` (**Theorem 3, `t:final`, `main.tex:441-443`**): for every
  digital convex set `S` of `n` points, `c(S) = O(log log n)`.
* Non-degenerate joint non-vacuity witnesses (`witness_parallelogramFree_tromino`,
  `witness_hvConvexPolyomino_cross`, `witness_digitalConvex_grid5x5`).
-/

public section

namespace Papers.arxiv_2004_07354

open Cslib

/-! ### Claim 3 (`c:dio`): at most one lattice point per Diophantine line -/

/-- Rotating a primitive vector by `π/2` preserves primitivity. -/
private theorem isPrimitive_rot90 {v : ℤ × ℤ} (hv : IsPrimitive v) : IsPrimitive (rot90 v) := by
  rw [isPrimitive_iff] at hv ⊢
  simp only [rot90, Int.natAbs_neg]
  rw [Nat.gcd_comm]
  exact hv

/-- If `u` is primitive and `dot (rot90 u) w = 0`, then `w` is an integer multiple of `u`. -/
private theorem exists_smul_eq_of_dot_rot90_eq_zero {u w : ℤ × ℤ} (hu : IsPrimitive u)
    (hdot : dot (rot90 u) w = 0) : ∃ c : ℤ, w = c • u := by
  let M := UnimodularMap.sendingToE1 u hu
  let p₁ : ℤ := (M.apply w).1
  let p₂ : ℤ := (M.apply w).2
  have hw_decomp : w = p₁ • u + p₂ • M.inv.apply (0, 1) := by
    have h1 : M.apply w = p₁ • ((1 : ℤ), (0 : ℤ)) + p₂ • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp [p₁, p₂]
    have h2 := congrArg M.inv.apply h1
    rw [M.inv_apply_apply, M.inv.apply_add, M.inv.apply_smul, M.inv.apply_smul] at h2
    have hu_eq : M.inv.apply (1, 0) = u := by
      rw [← UnimodularMap.sendingToE1_apply u hu, M.inv_apply_apply]
    rwa [hu_eq] at h2
  have hdet_dot : dot (rot90 u) (M.inv.apply (0, 1)) = M.inv.det := by
    have hu_eq : u = M.inv.apply (1, 0) := by
      rw [← UnimodularMap.sendingToE1_apply u hu, M.inv_apply_apply]
    rw [hu_eq]
    exact M.inv.dot_rot90_apply_e1_e2
  have hdot_u : dot (rot90 u) u = 0 := dot_rot90_self u
  have hp2_mul : p₂ * M.inv.det = 0 := by
    have h0 : dot (rot90 u) w = p₁ * dot (rot90 u) u + p₂ * dot (rot90 u) (M.inv.apply (0, 1)) := by
      conv_lhs => rw [hw_decomp]
      rw [dot_add_right, dot_smul_right, dot_smul_right]
    rw [hdot, hdot_u, hdet_dot, mul_zero, zero_add] at h0
    exact h0.symm
  have hdet_ne : M.inv.det ≠ 0 := M.inv.det_ne_zero
  have hp2 : p₂ = 0 := (mul_eq_zero.mp hp2_mul).resolve_right hdet_ne
  refine ⟨p₁, ?_⟩
  rw [hw_decomp, hp2, zero_smul, add_zero]

/-- Translating a convex hull in `ℝ²` by `toReal t`. -/
private theorem image_translate_convexHull (P : Finset (ℤ × ℤ)) (t : ℤ × ℤ) :
    (fun x : ℝ × ℝ ↦ toReal t + x) '' convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) =
      convexHull ℝ (toReal '' ((P.image (fun p ↦ p + t) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := by
  let f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.const ℝ (ℝ × ℝ) (toReal t) + AffineMap.id ℝ (ℝ × ℝ)
  have hf : ∀ x : ℝ × ℝ, f x = toReal t + x := fun x ↦ by simp [f]
  have himg := f.image_convexHull (toReal '' (P : Set (ℤ × ℤ)))
  have h1 : f '' convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) =
      (fun x : ℝ × ℝ ↦ toReal t + x) '' convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
    ext y; simp [hf]
  rw [← h1, himg]
  congr 1
  ext y
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, hf]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p + t, ⟨p, hp, rfl⟩, by rw [toReal_add, add_comm]⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨toReal p, ⟨p, hp, rfl⟩, by rw [toReal_add, add_comm]⟩

/-- **Claim 3 (`c:dio`, `main.tex:460-462`)**: let `S` be digital convex, `u` a primitive lattice
vector, and `P' = bidirRaySlice S P u kPos kNeg` the positions remaining after bidirectional ray
shooting in directions `u` and `-u` (`kPos ≥ 1`, `kNeg ≥ 1`). Then the convex hull of `P'`
contains at most one lattice point on each Diophantine line parallel to `u` (i.e., `dot (rot90 u)`
is injective on `hullLatticePoints P'`). -/
theorem width_shooting_at_most_one_per_line {S P : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S)
    {u : ℤ × ℤ} (hu : IsPrimitive u) {kPos kNeg : ℕ} (hkPos : 1 ≤ kPos) (hkNeg : 1 ≤ kNeg) :
    ∀ z₁ ∈ hullLatticePoints (bidirRaySlice S P u kPos kNeg),
      ∀ z₂ ∈ hullLatticePoints (bidirRaySlice S P u kPos kNeg),
        dot (rot90 u) z₁ = dot (rot90 u) z₂ → z₁ = z₂ := by
  let P' := bidirRaySlice S P u kPos kNeg
  have hno_plus : ∀ a ∈ P', toReal (a + u) ∉ convexHull ℝ (toReal '' (P' : Set (ℤ × ℤ))) := by
    intro a ha hmem
    let t : ℤ × ℤ := ((kPos : ℤ) - 1) • u
    have hsub : P'.image (fun q ↦ q + t) ⊆ S := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_bidirRaySlice.mp hq).2.1 ((kPos : ℤ) - 1) (by omega) (by omega)
    have htrans : toReal (a + (kPos : ℤ) • u) ∈
        convexHull ℝ (toReal '' ((P'.image (fun q ↦ q + t) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := by
      rw [← image_translate_convexHull]
      refine ⟨toReal (a + u), hmem, ?_⟩
      dsimp only
      rw [← toReal_add]
      congr 1
      ext <;> simp [t] <;> ring
    have hSmem : a + (kPos : ℤ) • u ∈ S :=
      isDigitalConvex_iff.mp hS _ (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub))
        htrans)
    exact (mem_bidirRaySlice.mp ha).2.2.1 hSmem
  have hno_minus : ∀ a ∈ P', toReal (a - u) ∉ convexHull ℝ (toReal '' (P' : Set (ℤ × ℤ))) := by
    intro a ha hmem
    let t : ℤ × ℤ := (1 - (kNeg : ℤ)) • u
    have hsub : P'.image (fun q ↦ q + t) ⊆ S := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_bidirRaySlice.mp hq).2.1 (1 - (kNeg : ℤ)) (by omega) (by omega)
    have htrans : toReal (a + (-(kNeg : ℤ)) • u) ∈
        convexHull ℝ (toReal '' ((P'.image (fun q ↦ q + t) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := by
      rw [← image_translate_convexHull]
      refine ⟨toReal (a - u), hmem, ?_⟩
      dsimp only
      rw [← toReal_add]
      congr 1
      ext <;> simp [t] <;> ring
    have hSmem : a + (-(kNeg : ℤ)) • u ∈ S :=
      isDigitalConvex_iff.mp hS _ (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub))
        htrans)
    exact (mem_bidirRaySlice.mp ha).2.2.2 hSmem
  have hcontra : ∀ z₁ ∈ hullLatticePoints P', ∀ z₂ ∈ hullLatticePoints P',
      ∀ c : ℤ, 1 ≤ c → z₂ - z₁ = c • u → False := by
    intro z₁ hz₁ z₂ hz₂ c hc hdiff
    have hz₁_c : toReal z₁ ∈ convexHull ℝ (toReal '' (P' : Set (ℤ × ℤ))) :=
      mem_hullLatticePoints.mp hz₁
    have hz₂_c : toReal z₂ ∈ convexHull ℝ (toReal '' (P' : Set (ℤ × ℤ))) :=
      mem_hullLatticePoints.mp hz₂
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < c)
    let θ : ℝ := 1 / (c : ℝ)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := (div_le_one hc_pos).mpr (by exact_mod_cast hc)
    let q₀ : ℝ × ℝ := (1 - θ) • toReal z₁ + θ • toReal z₂
    have hq₀ : q₀ ∈ convexHull ℝ (toReal '' (P' : Set (ℤ × ℤ))) :=
      (convex_convexHull ℝ _) hz₁_c hz₂_c (by linarith) hθ0 (by ring)
    have hq_diff : q₀ - toReal z₁ = (1 : ℝ) • toReal u := by
      have hz_diff : toReal z₂ - toReal z₁ = (c : ℝ) • toReal u := by
        rw [← toReal_sub, hdiff, toReal_smul]
      have h1 : q₀ - toReal z₁ = θ • (toReal z₂ - toReal z₁) := by
        dsimp only [q₀]; module
      rw [h1, hz_diff, smul_smul]
      congr 1
      dsimp only [θ]
      field_simp
    obtain ⟨a, ha, hshift⟩ :=
      exists_mem_shift_mem_convexHull_of_sub_mem hu (t := 1) (by norm_num) hz₁_c hq₀ hq_diff
    rcases hshift with hplus | hminus
    · rw [one_smul, ← toReal_add] at hplus
      exact hno_plus a ha hplus
    · rw [one_smul, ← toReal_sub] at hminus
      exact hno_minus a ha hminus
  intro z₁ hz₁ z₂ hz₂ hdot
  by_contra hne
  have hdot_sub : dot (rot90 u) (z₂ - z₁) = 0 := by
    rw [dot_sub_right]
    omega
  obtain ⟨c, hc⟩ := exists_smul_eq_of_dot_rot90_eq_zero hu hdot_sub
  rcases lt_trichotomy c 0 with hclt | rfl | hcgt
  · have hrev : z₁ - z₂ = (-c) • u := by
      ext
      · have := congrArg Prod.fst hc; simp at this ⊢; linarith
      · have := congrArg Prod.snd hc; simp at this ⊢; linarith
    exact hcontra z₂ hz₂ z₁ hz₁ (-c) (by omega) hrev
  · simp only [zero_smul] at hc
    exact hne (sub_eq_zero.mp hc).symm
  · exact hcontra z₁ hz₁ z₂ hz₂ c (by omega) hc

/-- After shooting in direction `u = rot90 v`, where `v` is primitive with `dirWidth P v = w(P)`,
the convex hull of `P' = bidirRaySlice S P u kPos kNeg` contains at most `w(P) + 1` lattice
points (`main.tex:488`). -/
theorem card_hullLatticePoints_bidirRaySlice_le_width_add_one {S P : Finset (ℤ × ℤ)}
    (hS : IsDigitalConvex S) {v : ℤ × ℤ} (hv : IsPrimitive v)
    (hvw : dirWidth P v = latticeWidth P) {kPos kNeg : ℕ} (hkPos : 1 ≤ kPos) (hkNeg : 1 ≤ kNeg) :
    (hullLatticePoints (bidirRaySlice S P (rot90 v) kPos kNeg)).card ≤ latticeWidth P + 1 := by
  let u := rot90 v
  let P' := bidirRaySlice S P u kPos kNeg
  by_cases hPne : P.Nonempty
  · have hu : IsPrimitive u := isPrimitive_rot90 hv
    have hinj : Set.InjOn (fun z : ℤ × ℤ ↦ dot v z) (hullLatticePoints P' : Set (ℤ × ℤ)) := by
      intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      have hrot : dot (rot90 u) z₁ = dot (rot90 u) z₂ := by
        have hneg : ∀ z : ℤ × ℤ, dot (rot90 u) z = -dot v z := fun z ↦ dot_rot90_rot90 v z
        rw [hneg, hneg, heq]
      exact width_shooting_at_most_one_per_line hS hu hkPos hkNeg z₁ hz₁ z₂ hz₂ hrot
    let ds := P.image (fun p ↦ dot v p)
    have hds_ne : ds.Nonempty := hPne.image _
    let dmin := ds.min' hds_ne
    let dmax := ds.max' hds_ne
    have hspan : dmax - dmin ≤ (latticeWidth P : ℤ) := by
      obtain ⟨a, ha, had⟩ := Finset.mem_image.mp (Finset.min'_mem ds hds_ne)
      obtain ⟨b, hb, hbd⟩ := Finset.mem_image.mp (Finset.max'_mem ds hds_ne)
      have hdiff : dmax - dmin = dot v (b - a) := by
        dsimp only [dmax, dmin]
        rw [← hbd, ← had, dot_sub_right]
      rw [hdiff, ← hvw]
      exact dot_sub_le_dirWidth ha hb
    have hmem_Icc : ∀ z ∈ hullLatticePoints P', dot v z ∈ Finset.Icc dmin dmax := by
      intro z hz
      have hP'sub : P' ⊆ P := bidirRaySlice_subset S P u kPos kNeg
      have hzP : toReal z ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) :=
        convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hP'sub))
          (mem_hullLatticePoints.mp hz)
      let K : Set (ℝ × ℝ) :=
        {x | (dmin : ℝ) ≤ (v.1 : ℝ) * x.1 + (v.2 : ℝ) * x.2 ∧
          (v.1 : ℝ) * x.1 + (v.2 : ℝ) * x.2 ≤ (dmax : ℝ)}
      have hKconv : Convex ℝ K := by
        rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ s t hs ht hst
        simp only [K, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        have hlin : (v.1 : ℝ) * (s * x.1 + t * y.1) + (v.2 : ℝ) * (s * x.2 + t * y.2) =
            s * ((v.1 : ℝ) * x.1 + (v.2 : ℝ) * x.2) +
            t * ((v.1 : ℝ) * y.1 + (v.2 : ℝ) * y.2) := by ring
        rw [hlin]
        have hs1 := mul_le_mul_of_nonneg_left hx1 hs
        have ht1 := mul_le_mul_of_nonneg_left hy1 ht
        have hs2 := mul_le_mul_of_nonneg_left hx2 hs
        have ht2 := mul_le_mul_of_nonneg_left hy2 ht
        have hdm : s * (dmin : ℝ) + t * (dmin : ℝ) = (dmin : ℝ) := by
          rw [← add_mul, hst, one_mul]
        have hdM : s * (dmax : ℝ) + t * (dmax : ℝ) = (dmax : ℝ) := by
          rw [← add_mul, hst, one_mul]
        exact ⟨by linarith, by linarith⟩
      have hsubK : toReal '' (P : Set (ℤ × ℤ)) ⊆ K := by
        rintro _ ⟨p, hp, rfl⟩
        have h1 : dmin ≤ dot v p := Finset.min'_le ds _ (Finset.mem_image_of_mem _ hp)
        have h2 : dot v p ≤ dmax := Finset.le_max' ds _ (Finset.mem_image_of_mem _ hp)
        rw [dot_eq_sum] at h1 h2
        simp only [K, Set.mem_ofPred_eq, toReal_fst, toReal_snd]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hzK := convexHull_min hsubK hKconv hzP
      simp only [K, Set.mem_ofPred_eq, toReal_fst, toReal_snd] at hzK
      rw [Finset.mem_Icc, dot_eq_sum]
      exact ⟨by exact_mod_cast hzK.1, by exact_mod_cast hzK.2⟩
    have hcard_le : (hullLatticePoints P').card ≤ (Finset.Icc dmin dmax).card :=
      Finset.card_le_card_of_injOn (fun z ↦ dot v z) (fun z hz ↦ hmem_Icc z hz) hinj
    rw [Int.card_Icc] at hcard_le
    have hle_dm : dmin ≤ dmax := Finset.min'_le ds _ (Finset.max'_mem ds hds_ne)
    change (hullLatticePoints P').card ≤ latticeWidth P + 1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hPne
    have hP'empty : P' = ∅ := Finset.subset_empty.mp
      (hPne ▸ bidirRaySlice_subset S P u kPos kNeg)
    have hHempty : hullLatticePoints P' = ∅ := by
      rw [hP'empty, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_hullLatticePoints] at hz
      simp at hz
    rw [hHempty, Finset.card_empty]
    omega

/-! ### Width monotonicity, shrink step, and the Width Shooting Algorithm -/

/-- Directional width is monotone under set inclusion. -/
private theorem dirWidth_mono {P Q : Finset (ℤ × ℤ)} (hPQ : P ⊆ Q) (u : ℤ × ℤ) :
    dirWidth P u ≤ dirWidth Q u := by
  rw [dirWidth_le_iff]
  intro a ha b hb
  exact dot_sub_le_dirWidth (hPQ ha) (hPQ hb)

/-- Lattice width is monotone under set inclusion. -/
theorem latticeWidth_mono {P Q : Finset (ℤ × ℤ)} (hPQ : P ⊆ Q) :
    latticeWidth P ≤ latticeWidth Q := by
  obtain ⟨u, hu, hwu⟩ := exists_dirWidth_eq_latticeWidth Q
  rw [← hwu]
  exact (latticeWidth_le_dirWidth P hu).trans (dirWidth_mono hPQ u)

/-- Key algebraic shrink inequality (`main.tex:489`): for every `m ≥ 25`,
`(Nat.sqrt (4 * m) + 1) ^ 4 ≤ m ^ 3`. -/
private theorem sqrt_four_mul_add_one_pow_four_le {m : ℕ} (hm : 25 ≤ m) :
    (Nat.sqrt (4 * m) + 1) ^ 4 ≤ m ^ 3 := by
  let x : ℝ := Real.sqrt (m : ℝ)
  have hm_r : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx5 : (5 : ℝ) ≤ x := by
    have h25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h25]
    exact Real.sqrt_le_sqrt hm_r
  have hx_sq : x ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
  have hsq_le : ((Nat.sqrt (4 * m) : ℕ) : ℝ) ≤ 2 * x := by
    have hnat : Nat.sqrt (4 * m) ^ 2 ≤ 4 * m := by
      simpa [sq] using Nat.sqrt_le (4 * m)
    have hr : ((Nat.sqrt (4 * m) : ℕ) : ℝ) ^ 2 ≤ (2 * x) ^ 2 := by
      have : (2 * x) ^ 2 = 4 * (m : ℝ) := by linear_combination 4 * hx_sq
      rw [this]
      exact_mod_cast hnat
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (4 * m))]
  have hstep1 : ((Nat.sqrt (4 * m) + 1 : ℕ) : ℝ) ^ 2 ≤ x ^ 3 := by
    have hcubic : (2 * x + 1) ^ 2 ≤ x ^ 3 := by
      have hid : x ^ 3 - (2 * x + 1) ^ 2 = (x - 5) * (x ^ 2 + x + 1) + 4 := by ring
      nlinarith [sq_nonneg x]
    have hcast : ((Nat.sqrt (4 * m) + 1 : ℕ) : ℝ) ≤ 2 * x + 1 := by push_cast; linarith
    have hnn : (0 : ℝ) ≤ ((Nat.sqrt (4 * m) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hstep2 : ((Nat.sqrt (4 * m) + 1 : ℕ) : ℝ) ^ 4 ≤ (m : ℝ) ^ 3 := by
    have hx6 : (x ^ 3) ^ 2 = (m : ℝ) ^ 3 := by
      calc (x ^ 3) ^ 2 = (x ^ 2) ^ 3 := by ring
        _ = (m : ℝ) ^ 3 := by rw [hx_sq]
    have hnn : (0 : ℝ) ≤ ((Nat.sqrt (4 * m) + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
    have hx3_nn : (0 : ℝ) ≤ x ^ 3 := by positivity
    calc ((Nat.sqrt (4 * m) + 1 : ℕ) : ℝ) ^ 4
        = (((Nat.sqrt (4 * m) + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (x ^ 3) ^ 2 := by nlinarith
      _ = (m : ℝ) ^ 3 := hx6
  exact_mod_cast hstep2

/-- For every `m ≥ 25`, `Nat.sqrt (4 * m) + 1 < m` (ensuring termination of the width shooting
recurrence). -/
private theorem sqrt_four_mul_add_one_lt {m : ℕ} (hm : 25 ≤ m) :
    Nat.sqrt (4 * m) + 1 < m := by
  have hpow := sqrt_four_mul_add_one_pow_four_le hm
  by_contra hge
  push Not at hge
  have h4 : m ^ 4 ≤ (Nat.sqrt (4 * m) + 1) ^ 4 := Nat.pow_le_pow_left hge 4
  have hlt : m ^ 3 < m ^ 4 := by
    have : m ^ 4 = m ^ 3 * m := by ring
    rw [this]
    have hm3 : 0 < m ^ 3 := by positivity
    nlinarith
  omega

/-- Uniform algorithm miss budget for the width shooting algorithm when the convex hull of the
current candidate set has at most `m` lattice points: `23` for `m < 25` and `+ 2` per
width-shooting iteration for `m ≥ 25`. -/
def widthBound (m : ℕ) : ℕ :=
  if h : m < 25 then 23
  else widthBound (Nat.sqrt (4 * m) + 1) + 2
termination_by m
decreasing_by
  exact sqrt_four_mul_add_one_lt (Nat.le_of_not_lt h)

private theorem widthBound_of_lt {m : ℕ} (hm : m < 25) : widthBound m = 23 := by
  rw [widthBound]
  simp only [hm, ↓reduceDIte]

private theorem widthBound_of_ge {m : ℕ} (hm : 25 ≤ m) :
    widthBound m = widthBound (Nat.sqrt (4 * m) + 1) + 2 := by
  rw [widthBound]
  have hnot : ¬ m < 25 := Nat.not_lt.mpr hm
  simp only [hnot, ↓reduceDIte]

/-- Correctness and complexity of the Width Shooting Algorithm on any candidate set `P ⊆ S`
for a digital convex ship `S`: there exists a decision tree determining `P` with at most
`widthBound m` misses whenever `|hullLatticePoints P| ≤ m`. -/
private theorem exists_widthShooting_tree {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S) :
    ∀ (m : ℕ) (P : Finset (ℤ × ℤ)), P ⊆ S → (hullLatticePoints P).card ≤ m →
      ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
        DeterminesOn S P T ∧ treeComplexityOn S P T ≤ widthBound m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P hPS hmcard
    by_cases hm : m < 25
    · rw [widthBound_of_lt hm]
      obtain ⟨T, hdet, hcomp⟩ := exists_tree_of_subset S P hPS
      have hPcard : P.card ≤ m :=
        (Finset.card_le_card (subset_hullLatticePoints P)).trans hmcard
      exact ⟨T, hdet, hcomp.trans (by omega)⟩
    · have hm25 : 25 ≤ m := Nat.le_of_not_lt hm
      rw [widthBound_of_ge hm25]
      obtain ⟨v, hv_prim, hvw⟩ := exists_primitive_dirWidth_eq_latticeWidth P
      let u := rot90 v
      have hu_ne : u ≠ 0 := (isPrimitive_rot90 hv_prim).ne_zero
      refine exists_bidirRay_tree hPS hu_ne fun kPos kNeg hkPos hkNeg ↦ ?_
      let P' := bidirRaySlice S P u kPos kNeg
      have hP'S : P' ⊆ S := (bidirRaySlice_subset S P u kPos kNeg).trans hPS
      have hcard_P' : (hullLatticePoints P').card ≤ Nat.sqrt (4 * m) + 1 := by
        have h1 : (hullLatticePoints P').card ≤ latticeWidth P + 1 :=
          card_hullLatticePoints_bidirRaySlice_le_width_add_one hS hv_prim hvw hkPos hkNeg
        have hw_le : latticeWidth P ≤ latticeWidth (hullLatticePoints P) :=
          latticeWidth_mono (subset_hullLatticePoints P)
        have hbl : latticeWidth (hullLatticePoints P) ^ 2 ≤ 4 * (hullLatticePoints P).card :=
          latticeWidth_sq_le_four_mul_card (isDigitalConvex_hullLatticePoints P)
        have hw_sq : latticeWidth P ^ 2 ≤ 4 * m := by
          calc latticeWidth P ^ 2 ≤ latticeWidth (hullLatticePoints P) ^ 2 :=
                Nat.pow_le_pow_left hw_le 2
            _ ≤ 4 * (hullLatticePoints P).card := hbl
            _ ≤ 4 * m := by omega
        have hw_sqrt : latticeWidth P ≤ Nat.sqrt (4 * m) :=
          Nat.le_sqrt.mpr (by simpa [sq] using hw_sq)
        omega
      exact ih (Nat.sqrt (4 * m) + 1) (sqrt_four_mul_add_one_lt hm25) P' hP'S hcard_P'

/-- Explicit `O(log log m)` upper bound on `widthBound m` for `m ≥ 25`:
`widthBound m ≤ 25 + 2 · (log (log m) - log (log 25)) / log (4 / 3)`. -/
private theorem widthBound_le_log_log :
    ∀ {m : ℕ}, 25 ≤ m →
      (widthBound m : ℝ) ≤
        25 + 2 * (Real.log (Real.log (m : ℝ)) - Real.log (Real.log 25)) / Real.log (4 / 3) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog3_gt1 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
    have hlog25_gt1 : 1 < Real.log 25 :=
      lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by norm_num))
    have hlog25_pos : 0 < Real.log 25 := by linarith
    have hm_ge25 : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm_ge : Real.log 25 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm_ge25
    have hlogm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hlog25_pos hlogm_ge
    rw [widthBound_of_ge hm]
    let m' : ℕ := Nat.sqrt (4 * m) + 1
    by_cases hm' : m' < 25
    · rw [widthBound_of_lt hm']
      have hll_ge : Real.log (Real.log 25) ≤ Real.log (Real.log (m : ℝ)) :=
        Real.log_le_log hlog25_pos hlogm_ge
      have hterm_nn :
          0 ≤ 2 * (Real.log (Real.log (m : ℝ)) - Real.log (Real.log 25)) / Real.log (4 / 3) :=
        div_nonneg (by linarith) hlog43_pos.le
      push_cast
      linarith
    · have hm'25 : 25 ≤ m' := Nat.le_of_not_lt hm'
      have hih := ih m' (sqrt_four_mul_add_one_lt hm) hm'25
      have hpow_r : ((m' : ℝ) ^ 4) ≤ (m : ℝ) ^ 3 := by
        exact_mod_cast sqrt_four_mul_add_one_pow_four_le hm
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlog_pow : Real.log ((m' : ℝ) ^ 4) ≤ Real.log ((m : ℝ) ^ 3) :=
        Real.log_le_log (by positivity) hpow_r
      rw [Real.log_pow, Real.log_pow] at hlog_pow
      have hlogm'_le : Real.log (m' : ℝ) ≤ (3 / 4 : ℝ) * Real.log (m : ℝ) := by
        push_cast at hlog_pow
        linarith
      have hlogm'_pos : 0 < Real.log (m' : ℝ) :=
        lt_of_lt_of_le hlog25_pos (Real.log_le_log (by norm_num) (by exact_mod_cast hm'25))
      have hll : Real.log (Real.log (m' : ℝ)) ≤ Real.log ((3 / 4 : ℝ) * Real.log (m : ℝ)) :=
        Real.log_le_log hlogm'_pos hlogm'_le
      have hlog_prod : Real.log ((3 / 4 : ℝ) * Real.log (m : ℝ)) =
          Real.log (Real.log (m : ℝ)) - Real.log (4 / 3) := by
        rw [Real.log_mul (by norm_num) hlogm_pos.ne']
        have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by
          rw [← Real.log_inv]
          norm_num
        linarith
      rw [hlog_prod] at hll
      have hfrac :
          2 * (Real.log (Real.log (m' : ℝ)) - Real.log (Real.log 25)) / Real.log (4 / 3) + 2 ≤
            2 * (Real.log (Real.log (m : ℝ)) - Real.log (Real.log 25)) / Real.log (4 / 3) := by
        have hstep :
            2 * (Real.log (Real.log (m' : ℝ)) - Real.log (Real.log 25)) + 2 * Real.log (4 / 3) ≤
              2 * (Real.log (Real.log (m : ℝ)) - Real.log (Real.log 25)) := by linarith
        have := div_le_div_of_nonneg_right hstep hlog43_pos.le
        rw [add_div, mul_div_cancel_right₀ _ hlog43_pos.ne'] at this
        exact this
      push_cast
      linarith

/-! ### Theorem 3 (`t:final`): `c(S) = O(log log n)` for digital convex sets -/

/-- **Theorem 3 (`t:final`, `main.tex:441-443`)** (explicit bound for `|S| ≥ 25`):
for every digital convex set `S` of `n ≥ 25` points,
`c(S) ≤ 25 + 2 · log (log n) / log (4 / 3)`. -/
theorem battleshipComplexity_le_digitalConvex {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S)
    (hcard : 25 ≤ S.card) :
    (battleshipComplexity S : ℝ) ≤
      25 + 2 * Real.log (Real.log (S.card : ℝ)) / Real.log (4 / 3) := by
  have hH : (hullLatticePoints S).card ≤ S.card := by
    rw [hullLatticePoints_eq_self_of_isDigitalConvex hS]
  obtain ⟨T, hdet, hcomp⟩ := exists_widthShooting_tree hS S.card S (Finset.Subset.refl S) hH
  rw [← treeComplexity_eq_treeComplexityOn] at hcomp
  have hc : battleshipComplexity S ≤ widthBound S.card :=
    battleshipComplexity_le_of_determines (determines_iff_determinesOn.mpr hdet) hcomp
  have hcr : (battleshipComplexity S : ℝ) ≤ (widthBound S.card : ℝ) := by exact_mod_cast hc
  have hll := widthBound_le_log_log hcard
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog25_gt1 : 1 < Real.log 25 :=
    lt_of_lt_of_le ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1)
      (Real.log_le_log (by norm_num) (by norm_num))
  have hll25_nn : 0 ≤ Real.log (Real.log 25) := Real.log_nonneg hlog25_gt1.le
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hdrop :
      2 * (Real.log (Real.log (S.card : ℝ)) - Real.log (Real.log 25)) / Real.log (4 / 3) ≤
        2 * Real.log (Real.log (S.card : ℝ)) / Real.log (4 / 3) :=
    div_le_div_of_nonneg_right (by linarith) hlog43_pos.le
  linarith

/-- **Theorem 3 (`t:final`, `main.tex:441-443`)** (`O(log log n)` uniform bound):
there exists an absolute constant `C > 0` such that every digital convex set `S` of `n ≥ 3`
points satisfies `c(S) ≤ C · log (log n)` (and `c(S) ≤ 1` when `n ≤ 2`). -/
theorem digitalConvex_battleshipComplexity_bigO :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (ℤ × ℤ), IsDigitalConvex S → 3 ≤ S.card →
      (battleshipComplexity S : ℝ) ≤ C * Real.log (Real.log (S.card : ℝ)) := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog3_gt1 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt1
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  let C : ℝ := 25 / Real.log (Real.log 3) + 2 / Real.log (4 / 3)
  refine ⟨C, by positivity, fun S hS h3 ↦ ?_⟩
  have hlogS_ge : Real.log 3 ≤ Real.log (S.card : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h3)
  have hllS_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (S.card : ℝ)) :=
    Real.log_le_log (by linarith) hlogS_ge
  have hllS_pos : 0 < Real.log (Real.log (S.card : ℝ)) := lt_of_lt_of_le hll3_pos hllS_ge
  have hconst_le : 25 ≤ (25 / Real.log (Real.log 3)) * Real.log (Real.log (S.card : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hll3_pos]
    nlinarith
  by_cases h25 : 25 ≤ S.card
  · have hbound := battleshipComplexity_le_digitalConvex hS h25
    have hmul : 2 * Real.log (Real.log (S.card : ℝ)) / Real.log (4 / 3) =
        (2 / Real.log (4 / 3)) * Real.log (Real.log (S.card : ℝ)) := by ring
    dsimp only [C]
    linarith
  · have hc_le : battleshipComplexity S ≤ 23 :=
      (battleshipComplexity_le_card_sub_one S).trans (by omega)
    have hcr : (battleshipComplexity S : ℝ) ≤ 23 := by exact_mod_cast hc_le
    have hterm2 : 0 ≤ (2 / Real.log (4 / 3)) * Real.log (Real.log (S.card : ℝ)) := by positivity
    dsimp only [C]
    linarith

/-- Worst-case Battleship complexity over all digital convex sets of size `n`. -/
noncomputable def maxDigitalConvexComplexity (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℤ × ℤ), IsDigitalConvex S ∧ S.card = n ∧
    battleshipComplexity S = k}

/-- **Theorem 3 (`t:final`, `main.tex:441-443`)** (`Asymptotics.IsBigO` form):
`maxDigitalConvexComplexity n = O(log log n)` as `n → ∞`. -/
theorem digitalConvex_maxComplexity_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (maxDigitalConvexComplexity n : ℝ))
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := digitalConvex_battleshipComplexity_bigO
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog3_gt1 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    (le_of_lt hll3_pos).trans
      (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hn)))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hll_nn]
  have hbdd : BddAbove {k : ℕ | ∃ S : Finset (ℤ × ℤ), IsDigitalConvex S ∧ S.card = n ∧
      battleshipComplexity S = k} := by
    refine ⟨n, ?_⟩
    rintro k ⟨S, _, rfl, rfl⟩
    exact (battleshipComplexity_le_card_sub_one S).trans (Nat.sub_le _ _)
  by_cases hne : {k : ℕ | ∃ S : Finset (ℤ × ℤ), IsDigitalConvex S ∧ S.card = n ∧
      battleshipComplexity S = k}.Nonempty
  · have hmem : maxDigitalConvexComplexity n ∈ {k : ℕ | ∃ S : Finset (ℤ × ℤ),
        IsDigitalConvex S ∧ S.card = n ∧ battleshipComplexity S = k} :=
      Nat.sSup_mem hne hbdd
    obtain ⟨S, hS, hcard, heq⟩ := hmem
    rw [← heq, ← hcard]
    exact hC S hS (hcard ▸ hn)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : maxDigitalConvexComplexity n = 0 := by simp [maxDigitalConvexComplexity, hne]
    rw [h0, Nat.cast_zero]
    positivity

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- Non-degenerate witness for `IsPolyomino`, `IsParallelogramFree`, and the `n - 1` complexity
bound: the 3-cell L-tromino `{(0, 0), (1, 0), (0, 1)}` is a parallelogram-free polyomino with
`c(S) = 2`. -/
theorem witness_parallelogramFree_tromino :
    ∃ S : Finset (ℤ × ℤ), IsPolyomino S ∧ IsParallelogramFree S ∧
      S.card = 3 ∧ battleshipComplexity S = 2 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}
  have hpf : IsParallelogramFree S := by
    rw [isParallelogramFree_iff]
    intro a ha b hb c hc d hd hne hsum
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      simp_all
  have hpoly : IsPolyomino S := by
    rw [isPolyomino_iff]
    refine ⟨⟨(0, 0), by simp [S]⟩, ?_⟩
    rw [isFourConnected_iff]
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have h00 : ((0 : ℤ), (0 : ℤ)) ∈ S := by simp [S]
    have hreach0 : ∀ p (hp : p ∈ S),
        (grid4Graph.induce (S : Set (ℤ × ℤ))).Reachable ⟨p, hp⟩ ⟨(0, 0), h00⟩ := by
      intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((grid4Graph_adj_iff _ _).mpr (by simp))
      · exact SimpleGraph.Adj.reachable ((grid4Graph_adj_iff _ _).mpr (by simp))
    exact (hreach0 u hu).trans (hreach0 v hv).symm
  have hcard : S.card = 3 := by decide
  have hc : battleshipComplexity S = 2 := by
    have := battleshipComplexity_eq_card_sub_one_of_isParallelogramFree hpf
    omega
  exact ⟨S, hpoly, hpf, hcard, hc⟩

/-- Non-degenerate witness for `IsHVConvexPolyomino` (Theorem 2): the 5-cell plus/cross
`{(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}` is a non-rectangular HV-convex polyomino. -/
theorem witness_hvConvexPolyomino_cross :
    ∃ S : Finset (ℤ × ℤ), IsHVConvexPolyomino S ∧ S.card = 5 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
  refine ⟨S, ?_, by decide⟩
  rw [isHVConvexPolyomino_iff]
  refine ⟨?_, isHVConvex_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isPolyomino_iff]
    refine ⟨⟨(0, 0), by simp [S]⟩, ?_⟩
    rw [isFourConnected_iff]
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have h00 : ((0 : ℤ), (0 : ℤ)) ∈ S := by simp [S]
    have hreach0 : ∀ p (hp : p ∈ S),
        (grid4Graph.induce (S : Set (ℤ × ℤ))).Reachable ⟨p, hp⟩ ⟨(0, 0), h00⟩ := by
      intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((grid4Graph_adj_iff _ _).mpr (by simp))
      · exact SimpleGraph.Adj.reachable ((grid4Graph_adj_iff _ _).mpr (by simp))
      · exact SimpleGraph.Adj.reachable ((grid4Graph_adj_iff _ _).mpr (by simp))
      · exact SimpleGraph.Adj.reachable ((grid4Graph_adj_iff _ _).mpr (by simp))
    exact (hreach0 u hu).trans (hreach0 v hv).symm
  · rw [isHConvex_iff]
    intro x₁ x₂ x y h1 h2 hx1 hx2
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2 ⊢
    omega
  · rw [isVConvex_iff]
    intro x y₁ y₂ y h1 h2 hy1 hy2
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2 ⊢
    omega

/-- Non-degenerate witness for `IsDigitalConvex` and all Section 4 inequalities (Lemmas 3–5 and
Theorem 3): the `5 × 5` lattice square `[0, 4] × [0, 4]` is digital convex with `|S| = 25`,
`w(S) = 4`, and `d(S) = 4`. -/
theorem witness_digitalConvex_grid5x5 :
    ∃ S : Finset (ℤ × ℤ), IsDigitalConvex S ∧ S.card = 25 ∧
      latticeWidth S = 4 ∧ latticeDiameter S = 4 := by
  let S : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) 4 ×ˢ Finset.Icc (0 : ℤ) 4
  have hSdc : IsDigitalConvex S := by
    rw [isDigitalConvex_iff_exists_convex]
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 4
    refine ⟨K, (convex_Icc (0 : ℝ) 4).prod (convex_Icc (0 : ℝ) 4), ?_⟩
    intro z
    simp only [K, S, Set.mem_prod, Set.mem_Icc, toReal_fst, toReal_snd, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
        ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
        ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩
  have hcard : S.card = 25 := by decide
  have hw : latticeWidth S = 4 := by
    apply le_antisymm
    · calc latticeWidth S ≤ dirWidth S (1, 0) := latticeWidth_le_dirWidth S (by decide)
        _ ≤ 4 := by
            rw [dirWidth_le_iff]
            intro a ha b hb
            simp only [S, Finset.mem_product, Finset.mem_Icc] at ha hb
            rw [dot_one_zero]
            simp only [Prod.fst_sub]
            omega
    · obtain ⟨u, hu, hwu⟩ := exists_dirWidth_eq_latticeWidth S
      rw [← hwu]
      have h00 : ((0 : ℤ), (0 : ℤ)) ∈ S := by simp [S]
      have h40 : ((4 : ℤ), (0 : ℤ)) ∈ S := by simp [S]
      have h04 : ((0 : ℤ), (4 : ℤ)) ∈ S := by simp [S]
      have h1 := dot_sub_le_dirWidth (u := u) h00 h40
      have h1' := dot_sub_le_dirWidth (u := u) h40 h00
      have h2 := dot_sub_le_dirWidth (u := u) h00 h04
      have h2' := dot_sub_le_dirWidth (u := u) h04 h00
      simp only [dot_eq_sum, Prod.fst_sub, Prod.snd_sub] at h1 h1' h2 h2'
      have hu_ne : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra h0; push Not at h0; exact hu (Prod.ext h0.1 h0.2)
      omega
  have hd : latticeDiameter S = 4 := by
    rw [latticeDiameter_eq_sup_gcd hSdc]
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro ab hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      simp only [S, Finset.mem_product, Finset.mem_Icc] at ha hb
      by_cases h1 : (ab.2.1 - ab.1.1).natAbs = 0
      · rw [h1, Nat.gcd_zero_left]; omega
      · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h1)).trans (by omega)
    · have h00 : ((0 : ℤ), (0 : ℤ)) ∈ S := by simp [S]
      have h40 : ((4 : ℤ), (0 : ℤ)) ∈ S := by simp [S]
      have hmem : (((0 : ℤ), (0 : ℤ)), ((4 : ℤ), (0 : ℤ))) ∈ S ×ˢ S :=
        Finset.mem_product.mpr ⟨h00, h40⟩
      have hsup := Finset.le_sup
        (f := fun ab : (ℤ × ℤ) × (ℤ × ℤ) ↦
          Nat.gcd (ab.2.1 - ab.1.1).natAbs (ab.2.2 - ab.1.2).natAbs)
        hmem
      simpa using hsup
  exact ⟨S, hSdc, hcard, hw, hd⟩

end Papers.arxiv_2004_07354
