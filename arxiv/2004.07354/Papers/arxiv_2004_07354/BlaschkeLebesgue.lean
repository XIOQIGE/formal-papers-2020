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

public import Papers.arxiv_2004_07354.BaranyFuredi

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Blaschke–Lebesgue Inequalities (Lemmas 4 and 5)

This module formalizes the discrete Blaschke–Lebesgue inequalities for digital convex sets from
Section 4.1 of Crombez, da Fonseca, and Gerard (*Efficient Algorithms for Battleship*,
`arXiv:2004.07354`):

* `two_mul_card_ge_diam_mul_width_add_five`: an elementary horizontal-slice lattice-point count
  for triangles (avoiding Pick's topological theorem) giving `d(S) · w(S) + 5 ≤ 2 · |S|` whenever
  `w(S) ≥ 1`.
* `discrete_blaschke_lebesgue` (**Lemma 4, `l:bla`, `main.tex:409-411`**, repaired for `|S| ≥ 3`)
  and `discrete_blaschke_lebesgue_of_width_pos` (for `w(S) ≥ 1`):
  `(3 / 8) w(S)² - (1 / 2) w(S) + 3 ≤ |S|`.
* `discrete_blaschke_lebesgue_counterexample_singleton`,
  `discrete_blaschke_lebesgue_counterexample_pair`, and
  `discrete_blaschke_lebesgue_step_iii_counterexample`: witnesses showing why `|S| ≥ 3` is sharp
  for Lemma 4 and why proof step (iii) (`n ≥ (1/2) d(S) w(S) + 3`) degenerates on the unit
  triangle `{(0,0), (1,0), (0,1)}`.
* `discrete_blaschke_lebesgue_simple` and `latticeWidth_sq_le_four_mul_card`
  (**Lemma 5, `l:bla2`, `main.tex:426-428`**): unconditionally for every digital convex set `S`,
  `(1 / 4) w(S)² ≤ |S|`.
-/

public section

namespace Papers.arxiv_2004_07354

/-! ### Translation invariance of digital convexity and lattice width -/

/-- Translating a finite lattice set preserves digital convexity. -/
theorem isDigitalConvex_translate {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S) (t : ℤ × ℤ) :
    IsDigitalConvex (S.image (fun p ↦ p + t)) := by
  rw [isDigitalConvex_iff_exists_convex] at hS ⊢
  obtain ⟨K, hKconv, hKeq⟩ := hS
  refine ⟨(fun x : ℝ × ℝ ↦ toReal t + x) '' K, hKconv.translate (toReal t), ?_⟩
  intro z
  constructor
  · rintro ⟨x, hxK, hxt⟩
    have hz : toReal (z - t) = x := by
      rw [toReal_sub]
      ext
      · have := congrArg Prod.fst hxt
        simp only [Prod.fst_sub, Prod.fst_add] at this ⊢; linarith
      · have := congrArg Prod.snd hxt
        simp only [Prod.snd_sub, Prod.snd_add] at this ⊢; linarith
    have hmem : z - t ∈ S := (hKeq (z - t)).mp (hz.symm ▸ hxK)
    exact Finset.mem_image.mpr ⟨z - t, hmem, sub_add_cancel z t⟩
  · intro hz
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨toReal p, (hKeq p).mpr hpS, ?_⟩
    rw [toReal_add, add_comm]

/-- Translating a finite lattice set preserves directional width. -/
theorem dirWidth_translate (S : Finset (ℤ × ℤ)) (t u : ℤ × ℤ) :
    dirWidth (S.image (fun p ↦ p + t)) u = dirWidth S u := by
  apply le_antisymm
  · rw [dirWidth_le_iff]
    intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    have hsub : (q + t) - (p + t) = q - p := by ext <;> simp
    rw [hsub]
    exact dot_sub_le_dirWidth hp hq
  · rw [dirWidth_le_iff]
    intro p hp q hq
    have hsub : q - p = (q + t) - (p + t) := by ext <;> simp
    rw [hsub]
    exact dot_sub_le_dirWidth (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq)

/-- Translating a finite lattice set preserves lattice width. -/
theorem latticeWidth_translate (S : Finset (ℤ × ℤ)) (t : ℤ × ℤ) :
    latticeWidth (S.image (fun p ↦ p + t)) = latticeWidth S := by
  apply le_antisymm
  · obtain ⟨u, hu, hwu⟩ := exists_dirWidth_eq_latticeWidth S
    rw [← hwu, ← dirWidth_translate S t u]
    exact latticeWidth_le_dirWidth _ hu
  · obtain ⟨u, hu, hwu⟩ := exists_dirWidth_eq_latticeWidth (S.image (fun p ↦ p + t))
    rw [← hwu, dirWidth_translate]
    exact latticeWidth_le_dirWidth S hu

/-! ### Horizontal-slice lattice point lower bound for triangles -/

/-- The lattice points on horizontal slices `y = 0, 1, ..., h` inside the triangle with vertices
`(0, 0)`, `(d, 0)`, and `(c, h)`. -/
private def upperTriangleFinset (d h : ℕ) (c : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.range (h + 1)).biUnion fun k ↦
    let xLo : ℤ := -((-( (k : ℤ) * c )) / (h : ℤ))
    let xHi : ℤ := ((k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ)) / (h : ℤ)
    (Finset.Icc xLo xHi).image (fun x ↦ (x, (k : ℤ)))

private theorem mem_upperTriangleFinset_iff {d h : ℕ} {c : ℤ} {p : ℤ × ℤ} :
    p ∈ upperTriangleFinset d h c ↔
      ∃ k : ℕ, k ≤ h ∧ p.2 = (k : ℤ) ∧
        -((-( (k : ℤ) * c )) / (h : ℤ)) ≤ p.1 ∧
        p.1 ≤ ((k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ)) / (h : ℤ) := by
  simp only [upperTriangleFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, x, ⟨hxLo, hxHi⟩, rfl⟩
    exact ⟨k, Nat.lt_succ_iff.mp hk, rfl, hxLo, hxHi⟩
  · rintro ⟨k, hk, hp2, hxLo, hxHi⟩
    exact ⟨k, Nat.lt_succ_of_le hk, p.1, ⟨hxLo, hxHi⟩, Prod.ext rfl hp2.symm⟩

/-- Every point of `upperTriangleFinset d h c` lies in the real convex hull of `(0, 0)`, `(d, 0)`,
and `(c, h)`. -/
private theorem upperTriangleFinset_subset_convexHull {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (c : ℤ) {p : ℤ × ℤ} (hp : p ∈ upperTriangleFinset d h c) :
    toReal p ∈ convexHull ℝ ({toReal (0, 0), toReal ((d : ℤ), 0), toReal (c, (h : ℤ))} :
      Set (ℝ × ℝ)) := by
  obtain ⟨k, hkh, hp2, hxLo, hxHi⟩ := mem_upperTriangleFinset_iff.mp hp
  have hh_pos : (0 : ℤ) < (h : ℤ) := by omega
  have hlow_z : (k : ℤ) * c ≤ (h : ℤ) * p.1 := by
    have hneg : -p.1 ≤ (-((k : ℤ) * c)) / (h : ℤ) := by omega
    have hmul : (-p.1) * (h : ℤ) ≤ -((k : ℤ) * c) := (Int.le_ediv_iff_mul_le hh_pos).mp hneg
    linarith
  have hhi_z : (h : ℤ) * p.1 ≤ (k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ) := by
    have hmul : p.1 * (h : ℤ) ≤ (k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ) :=
      (Int.le_ediv_iff_mul_le hh_pos).mp hxHi
    linarith
  let V : Set (ℝ × ℝ) := {toReal (0, 0), toReal ((d : ℤ), 0), toReal (c, (h : ℤ))}
  have h00 : toReal (0, 0) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
  have hd0 : toReal ((d : ℤ), 0) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
  have hch : toReal (c, (h : ℤ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
  rcases eq_or_lt_of_le hkh with hkeq | hklt
  · subst hkeq
    have hpx : p.1 = c := by
      have h1 : (k : ℤ) * p.1 = (k : ℤ) * c := by linarith
      exact mul_left_cancel₀ hh_pos.ne' h1
    have hp_eq : p = (c, (k : ℤ)) := Prod.ext hpx hp2
    rw [hp_eq]
    exact hch
  · have hh_r : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hhk_r : (0 : ℝ) < (h : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (h : ℝ) := by exact_mod_cast hklt
      linarith
    let α : ℝ := (k : ℝ) / (h : ℝ)
    have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg k) hh_r.le
    have hα1 : α ≤ 1 := (div_le_one hh_r).mpr (by exact_mod_cast hkh)
    let pL : ℝ × ℝ := (1 - α) • toReal (0, 0) + α • toReal (c, (h : ℤ))
    let pR : ℝ × ℝ := (1 - α) • toReal ((d : ℤ), 0) + α • toReal (c, (h : ℤ))
    have hpL : pL ∈ convexHull ℝ V :=
      (convex_convexHull ℝ V) h00 hch (by linarith) hα0 (by ring)
    have hpR : pR ∈ convexHull ℝ V :=
      (convex_convexHull ℝ V) hd0 hch (by linarith) hα0 (by ring)
    have hlow_r : (k : ℝ) * (c : ℝ) ≤ (h : ℝ) * (p.1 : ℝ) := by exact_mod_cast hlow_z
    have hhi_r : (h : ℝ) * (p.1 : ℝ) ≤ (k : ℝ) * (c : ℝ) + ((h : ℝ) - (k : ℝ)) * (d : ℝ) := by
      exact_mod_cast hhi_z
    have hpL1 : pL.1 = ((k : ℝ) * (c : ℝ)) / (h : ℝ) := by
      dsimp only [pL, α]; simp only [Prod.fst_add, Prod.smul_fst, toReal_fst, smul_eq_mul]
      push_cast; field_simp; ring
    have hpR1 : pR.1 = ((k : ℝ) * (c : ℝ) + ((h : ℝ) - (k : ℝ)) * (d : ℝ)) / (h : ℝ) := by
      dsimp only [pR, α]; simp only [Prod.fst_add, Prod.smul_fst, toReal_fst, smul_eq_mul]
      push_cast; field_simp; ring
    have hpL2 : pL.2 = (k : ℝ) := by
      dsimp only [pL, α]; simp only [Prod.snd_add, Prod.smul_snd, toReal_snd, smul_eq_mul]
      push_cast; field_simp; ring
    have hpR2 : pR.2 = (k : ℝ) := by
      dsimp only [pR, α]; simp only [Prod.snd_add, Prod.smul_snd, toReal_snd, smul_eq_mul]
      push_cast; field_simp; ring
    have hgap_pos : 0 < pR.1 - pL.1 := by
      rw [hpL1, hpR1]
      have : ((k : ℝ) * (c : ℝ) + ((h : ℝ) - (k : ℝ)) * (d : ℝ)) / (h : ℝ) -
          ((k : ℝ) * (c : ℝ)) / (h : ℝ) = (((h : ℝ) - (k : ℝ)) * (d : ℝ)) / (h : ℝ) := by ring
      rw [this]
      exact div_pos (mul_pos hhk_r hd_r) hh_r
    have hp1_ge : pL.1 ≤ (p.1 : ℝ) := by
      rw [hpL1, div_le_iff₀ hh_r]; linarith
    have hp1_le : (p.1 : ℝ) ≤ pR.1 := by
      rw [hpR1, le_div_iff₀ hh_r]; linarith
    let β : ℝ := ((p.1 : ℝ) - pL.1) / (pR.1 - pL.1)
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) hgap_pos.le
    have hβ1 : β ≤ 1 := (div_le_one hgap_pos).mpr (by linarith)
    have hcomb : (1 - β) • pL + β • pR ∈ convexHull ℝ V :=
      (convex_convexHull ℝ V) hpL hpR (by linarith) hβ0 (by ring)
    have heq : (1 - β) • pL + β • pR = toReal p := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, toReal_fst]
        dsimp only [β]
        field_simp
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, toReal_snd, hpL2, hpR2, hp2]
        push_cast
        ring
    rwa [heq] at hcomb

/-- For `h > 0` and integers `k, m`, pairing floor quotients at `k` and `h - k` loses at most `1`:
`(k * m) / h + ((h - k) * m) / h ≥ m - 1`. -/
private theorem ediv_pair_ge {h : ℤ} (hh : 0 < h) (k m : ℤ) :
    m - 1 ≤ (k * m) / h + ((h - k) * m) / h := by
  have h1 : h * ((k * m) / h) + (k * m) % h = k * m := Int.mul_ediv_add_emod _ _
  have h2 : h * (((h - k) * m) / h) + ((h - k) * m) % h = (h - k) * m := Int.mul_ediv_add_emod _ _
  have hr1 : (k * m) % h < h := Int.emod_lt_of_pos _ hh
  have hr2 : ((h - k) * m) % h < h := Int.emod_lt_of_pos _ hh
  have hsum : h * ((k * m) / h + ((h - k) * m) / h) + ((k * m) % h + ((h - k) * m) % h) =
      h * m := by linarith
  have hstrict : h * (m - 2) < h * ((k * m) / h + ((h - k) * m) / h) := by nlinarith
  have hlt : m - 2 < (k * m) / h + ((h - k) * m) / h := (mul_lt_mul_iff_right₀ hh).mp hstrict
  omega

/-- Elementary horizontal-slice pairing lower bound for lattice triangles (Pick-type bound without
topology): `2 · |upperTriangleFinset d h c| ≥ d · h + d + 4` for all `d ≥ 1`, `h ≥ 1`, `c ∈ ℤ`. -/
private theorem two_mul_card_upperTriangleFinset {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (c : ℤ) :
    d * h + d + 4 ≤ 2 * (upperTriangleFinset d h c).card := by
  let slice : ℕ → Finset (ℤ × ℤ) := fun k ↦
    let xLo : ℤ := -((-((k : ℤ) * c)) / (h : ℤ))
    let xHi : ℤ := ((k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ)) / (h : ℤ)
    (Finset.Icc xLo xHi).image (fun x ↦ (x, (k : ℤ)))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (h + 1)) : Set ℕ) slice := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp₂
    have h2 : (k₂ : ℤ) = (k₁ : ℤ) := congrArg Prod.snd hEq
    exact hne (Int.ofNat.inj h2).symm
  have hcard_eq : (upperTriangleFinset d h c).card =
      ∑ k ∈ Finset.range (h + 1), (slice k).card := by
    change ((Finset.range (h + 1)).biUnion slice).card = _
    exact Finset.card_biUnion hdisj
  have hslice_card : ∀ k : ℕ, k ≤ h →
      ((slice k).card : ℤ) =
        ((k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ)) / (h : ℤ) + 1 -
          (-((-((k : ℤ) * c)) / (h : ℤ))) := by
    intro k hkh
    dsimp only [slice]
    have hinj : Function.Injective (fun x : ℤ ↦ (x, (k : ℤ))) := fun x y hxy ↦
      congrArg Prod.fst hxy
    rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
    have hh_pos : (0 : ℤ) < (h : ℤ) := by omega
    set xLo : ℤ := -((-((k : ℤ) * c)) / (h : ℤ))
    set xHi : ℤ := ((k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ)) / (h : ℤ)
    have hnonneg : 0 ≤ xHi + 1 - xLo := by
      have hdiv1 : (h : ℤ) * ((-((k : ℤ) * c)) / (h : ℤ)) + (-((k : ℤ) * c)) % (h : ℤ) =
          -((k : ℤ) * c) := Int.mul_ediv_add_emod _ _
      have hr1 : (-((k : ℤ) * c)) % (h : ℤ) < (h : ℤ) := Int.emod_lt_of_pos _ hh_pos
      have hdiv2 : (h : ℤ) * xHi +
          ((k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ)) % (h : ℤ) =
          (k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ) := Int.mul_ediv_add_emod _ _
      have hr2 : ((k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ)) % (h : ℤ) < (h : ℤ) :=
        Int.emod_lt_of_pos _ hh_pos
      have hprod_nonneg : (0 : ℤ) ≤ ((h : ℤ) - (k : ℤ)) * (d : ℤ) :=
        mul_nonneg (by omega) (by omega)
      have hxLo_eq : (h : ℤ) * xLo = (k : ℤ) * c + (-((k : ℤ) * c)) % (h : ℤ) := by
        dsimp only [xLo]; linarith
      have hdiff_lt : (h : ℤ) * (xLo - xHi - 1) < (h : ℤ) := by nlinarith
      have hlt : xLo - xHi - 1 < 1 := by
        by_contra hge
        push Not at hge
        have : (h : ℤ) * 1 ≤ (h : ℤ) * (xLo - xHi - 1) :=
          mul_le_mul_of_nonneg_left hge hh_pos.le
        linarith
      omega
    have htoNat : ((xHi + 1 - xLo).toNat : ℤ) = xHi + 1 - xLo := Int.toNat_of_nonneg hnonneg
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using htoNat
  have hslice0 : (slice 0).card = d + 1 := by
    have h0 := hslice_card 0 (Nat.zero_le h)
    have hh_ne : (h : ℤ) ≠ 0 := by omega
    simp only [Nat.cast_zero, zero_mul, sub_zero, neg_zero, Int.zero_ediv, zero_add] at h0
    rw [Int.mul_ediv_cancel_left (d : ℤ) hh_ne] at h0
    omega
  have hsliceH : (slice h).card = 1 := by
    have hH := hslice_card h le_rfl
    have hh_ne : (h : ℤ) ≠ 0 := by omega
    simp only [sub_self, zero_mul, add_zero] at hH
    have hdiv1 : ((h : ℤ) * c) / (h : ℤ) = c := Int.mul_ediv_cancel_left c hh_ne
    have hdiv2 : (-((h : ℤ) * c)) / (h : ℤ) = -c := by
      have : -((h : ℤ) * c) = (h : ℤ) * (-c) := by ring
      rw [this, Int.mul_ediv_cancel_left (-c) hh_ne]
    rw [hdiv1, hdiv2] at hH
    omega
  have hpair : ∀ k : ℕ, 1 ≤ k → k ≤ h - 1 → d ≤ (slice k).card + (slice (h - k)).card := by
    intro k hk1 hkh1
    have h1 := hslice_card k (by omega)
    have h2 := hslice_card (h - k) (by omega)
    have hh_pos : (0 : ℤ) < (h : ℤ) := by omega
    have hcast : ((h - k : ℕ) : ℤ) = (h : ℤ) - (k : ℤ) := by omega
    rw [hcast] at h2
    have hlo_pair :
        -((-((k : ℤ) * c)) / (h : ℤ)) + -((-(((h : ℤ) - (k : ℤ)) * c)) / (h : ℤ)) ≤ c + 1 := by
      have hp := ediv_pair_ge hh_pos (k : ℤ) (-c)
      have h1' : (k : ℤ) * (-c) = -((k : ℤ) * c) := by ring
      have h2' : ((h : ℤ) - (k : ℤ)) * (-c) = -(((h : ℤ) - (k : ℤ)) * c) := by ring
      rw [h1', h2'] at hp
      linarith
    have hhi_pair :
        c + (d : ℤ) - 1 ≤
          ((k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ)) / (h : ℤ) +
          (((h : ℤ) - (k : ℤ)) * c + ((h : ℤ) - ((h : ℤ) - (k : ℤ))) * (d : ℤ)) / (h : ℤ) := by
      set a1 : ℤ := (k : ℤ) * c + ((h : ℤ) - (k : ℤ)) * (d : ℤ)
      set a2 : ℤ := ((h : ℤ) - (k : ℤ)) * c + ((h : ℤ) - ((h : ℤ) - (k : ℤ))) * (d : ℤ)
      have hsum_a : a1 + a2 = (h : ℤ) * (c + (d : ℤ)) := by dsimp only [a1, a2]; ring
      have hd1 : (h : ℤ) * (a1 / (h : ℤ)) + a1 % (h : ℤ) = a1 := Int.mul_ediv_add_emod _ _
      have hd2 : (h : ℤ) * (a2 / (h : ℤ)) + a2 % (h : ℤ) = a2 := Int.mul_ediv_add_emod _ _
      have hr1 : a1 % (h : ℤ) < (h : ℤ) := Int.emod_lt_of_pos _ hh_pos
      have hr2 : a2 % (h : ℤ) < (h : ℤ) := Int.emod_lt_of_pos _ hh_pos
      have hstrict : (h : ℤ) * (c + (d : ℤ) - 2) < (h : ℤ) * (a1 / (h : ℤ) + a2 / (h : ℤ)) := by
        nlinarith
      have hlt : c + (d : ℤ) - 2 < a1 / (h : ℤ) + a2 / (h : ℤ) :=
        (mul_lt_mul_iff_right₀ hh_pos).mp hstrict
      omega
    have htot : (d : ℤ) ≤ ((slice k).card : ℤ) + ((slice (h - k)).card : ℤ) := by linarith
    exact Int.ofNat_le.mp (by exact_mod_cast htot)
  have hsplit : ∑ k ∈ Finset.range (h + 1), (slice k).card =
      (slice 0).card + (slice h).card + ∑ j ∈ Finset.range (h - 1), (slice (j + 1)).card := by
    rw [Finset.sum_range_succ]
    have hrange : h = (h - 1) + 1 := by omega
    conv_lhs => lhs; rw [hrange, Finset.sum_range_succ']
    omega
  let M : ℕ := ∑ j ∈ Finset.range (h - 1), (slice (j + 1)).card
  have hM_ge : (h - 1) * d ≤ 2 * M := by
    have hrefl : M = ∑ j ∈ Finset.range (h - 1), (slice (h - 1 - j)).card := by
      dsimp only [M]
      rw [← Finset.sum_range_reflect (fun j ↦ (slice (j + 1)).card) (h - 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < h - 1 := Finset.mem_range.mp hj
      have hidx : (h - 1) - 1 - j + 1 = h - 1 - j := by omega
      rw [hidx]
    have h2M : 2 * M =
        ∑ j ∈ Finset.range (h - 1), ((slice (j + 1)).card + (slice (h - 1 - j)).card) := by
      rw [two_mul, Finset.sum_add_distrib]
      conv_lhs => rhs; rw [hrefl]
    rw [h2M]
    calc (h - 1) * d = ∑ _j ∈ Finset.range (h - 1), d := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (h - 1), ((slice (j + 1)).card + (slice (h - 1 - j)).card) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjlt : j < h - 1 := Finset.mem_range.mp hj
          have hsub : h - (j + 1) = h - 1 - j := by omega
          rw [← hsub]
          exact hpair (j + 1) (by omega) (by omega)
  have hmul : (h - 1) * d + d = d * h := by
    have : (h - 1 + 1) * d = d * h := by rw [Nat.sub_add_cancel hh, mul_comm]
    linarith
  have hsum_eq : (upperTriangleFinset d h c).card = d + 2 + M := by
    rw [hcard_eq, hsplit, hslice0, hsliceH]
  omega

/-- Pick-type cardinality bound for digital convex sets of positive lattice width:
`d(S) · w(S) + 5 ≤ 2 · |S|`. -/
theorem two_mul_card_ge_diam_mul_width_add_five {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S)
    (hw : 1 ≤ latticeWidth S) :
    latticeDiameter S * latticeWidth S + 5 ≤ 2 * S.card := by
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have h1 : latticeWidth ∅ ≤ dirWidth ∅ (1, 0) := latticeWidth_le_dirWidth ∅ (by decide)
    have h2 : dirWidth ∅ (1, 0) ≤ 0 :=
      dirWidth_le_iff.mpr fun a ha ↦ absurd ha (Finset.notMem_empty a)
    omega
  obtain ⟨a, ha, b, hb, hdiam⟩ := exists_diameter_pair hS hSne
  let d : ℕ := latticeDiameter S
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hdz : d = 0 := by omega
    have hcard_le1 : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      have hg := gcd_sub_le_latticeDiameter hS hp hq
      have hgz : Nat.gcd (q.1 - p.1).natAbs (q.2 - p.2).natAbs = 0 := by omega
      have h1 : (q.1 - p.1).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hgz).1
      have h2 : (q.2 - p.2).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hgz).2
      exact Prod.ext (by omega) (by omega)
    have hdw0 : dirWidth S (1, 0) ≤ 0 := by
      rw [dirWidth_le_iff]
      intro p hp q hq
      have hpq : p = q := Finset.card_le_one.mp hcard_le1 p hp q hq
      subst hpq; rw [sub_self, dot_zero_right]; exact le_rfl
    have := latticeWidth_le_dirWidth S (u := (1, 0)) (by decide)
    omega
  obtain ⟨vx, hvx⟩ : (d : ℤ) ∣ (b.1 - a.1) := by
    dsimp only [d]; rw [← hdiam]; exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨vy, hvy⟩ : (d : ℤ) ∣ (b.2 - a.2) := by
    dsimp only [d]; rw [← hdiam]; exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  let v : ℤ × ℤ := (vx, vy)
  have hprim : IsPrimitive v := by
    rw [isPrimitive_iff]
    have h1 : (b.1 - a.1).natAbs = d * vx.natAbs := by
      rw [hvx, Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : (b.2 - a.2).natAbs = d * vy.natAbs := by
      rw [hvy, Int.natAbs_mul, Int.natAbs_natCast]
    have heq : d = d * Nat.gcd vx.natAbs vy.natAbs := by
      calc d = Nat.gcd (b.1 - a.1).natAbs (b.2 - a.2).natAbs := hdiam.symm
        _ = Nat.gcd (d * vx.natAbs) (d * vy.natAbs) := by rw [h1, h2]
        _ = d * Nat.gcd vx.natAbs vy.natAbs := Nat.gcd_mul_left d _ _
    have hmul : d * 1 = d * Nat.gcd vx.natAbs vy.natAbs := by omega
    exact (Nat.mul_left_cancel (by omega : 0 < d) hmul).symm
  let M := UnimodularMap.sendingToE1 v hprim
  let t : ℤ × ℤ := -(M.apply a)
  let S₀ := S.image M.apply
  let S₁ := S₀.image (fun p ↦ p + t)
  have hS₁_dc : IsDigitalConvex S₁ := isDigitalConvex_translate (M.isDigitalConvex_image hS) t
  have hS₁_card : S₁.card = S.card := by
    have hinj1 : Function.Injective (fun p : ℤ × ℤ ↦ p + t) := fun p q hpq ↦ by
      have := congrArg (fun z ↦ z - t) hpq; simpa using this
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ M.apply_injective]
  have hS₁_w : latticeWidth S₁ = latticeWidth S := by
    rw [latticeWidth_translate, M.latticeWidth_image]
  have h00_mem : (0, 0) ∈ S₁ := by
    refine Finset.mem_image.mpr ⟨M.apply a, Finset.mem_image_of_mem _ ha, ?_⟩
    ext <;> simp [t]
  have hd0_mem : ((d : ℤ), 0) ∈ S₁ := by
    refine Finset.mem_image.mpr ⟨M.apply b, Finset.mem_image_of_mem _ hb, ?_⟩
    have hsub : b - a = (d : ℤ) • v := by ext <;> simp [v, hvx, hvy]
    have hMsub : M.apply b - M.apply a = ((d : ℤ), 0) := by
      rw [← M.apply_sub, hsub, M.apply_smul, UnimodularMap.sendingToE1_apply]
      ext <;> simp
    have : M.apply b + t = M.apply b - M.apply a := by simp [t, sub_eq_add_neg]
    rw [this, hMsub]
  have hS₁_ne : S₁.Nonempty := ⟨(0, 0), h00_mem⟩
  let ys := S₁.image Prod.snd
  have hys_ne : ys.Nonempty := hS₁_ne.image _
  let ymin := ys.min' hys_ne
  let ymax := ys.max' hys_ne
  have hymin_le : ymin ≤ 0 := Finset.min'_le ys 0 (Finset.mem_image.mpr ⟨(0, 0), h00_mem, rfl⟩)
  have hymax_ge : 0 ≤ ymax := Finset.le_max' ys 0 (Finset.mem_image.mpr ⟨(0, 0), h00_mem, rfl⟩)
  obtain ⟨xPt, hxPt, hxPt_y⟩ := Finset.mem_image.mp (Finset.min'_mem ys hys_ne)
  obtain ⟨yPt, hyPt, hyPt_y⟩ := Finset.mem_image.mp (Finset.max'_mem ys hys_ne)
  let h₁ : ℕ := (-ymin).toNat
  let h₂ : ℕ := ymax.toNat
  have hymin_eq : ymin = -(h₁ : ℤ) := by omega
  have hymax_eq : ymax = (h₂ : ℤ) := by omega
  have hw_le_h : latticeWidth S ≤ h₁ + h₂ := by
    have hdw : dirWidth S₁ (0, 1) ≤ h₁ + h₂ := by
      rw [dirWidth_le_iff]
      intro p hp q hq
      have hp_ge : ymin ≤ p.2 := Finset.min'_le ys p.2 (Finset.mem_image_of_mem _ hp)
      have hq_le : q.2 ≤ ymax := Finset.le_max' ys q.2 (Finset.mem_image_of_mem _ hq)
      rw [dot_zero_one]
      simp only [Prod.snd_sub]
      omega
    have h1 := latticeWidth_le_dirWidth S₁ (u := (0, 1)) (by decide)
    omega
  have hupper_sub : ∀ (h : ℕ) (c : ℤ), 1 ≤ h → (c, (h : ℤ)) ∈ S₁ →
      upperTriangleFinset d h c ⊆ S₁ := by
    intro h c hh hch p hp
    have hconv := upperTriangleFinset_subset_convexHull hd_pos hh c hp
    have hsub : ({toReal (0, 0), toReal ((d : ℤ), 0), toReal (c, (h : ℤ))} : Set (ℝ × ℝ)) ⊆
        toReal '' (S₁ : Set (ℤ × ℤ)) := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨(0, 0), h00_mem, rfl⟩
      · exact ⟨((d : ℤ), 0), hd0_mem, rfl⟩
      · exact ⟨(c, (h : ℤ)), hch, rfl⟩
    exact isDigitalConvex_iff.mp hS₁_dc p (convexHull_mono hsub hconv)
  let R : UnimodularMap := ⟨1, 0, 0, -1, Or.inr (by ring)⟩
  have hR_apply : ∀ p : ℤ × ℤ, R.apply p = (p.1, -p.2) := fun p ↦ by
    ext
    · rw [UnimodularMap.apply_fst]; dsimp only [R]; ring
    · rw [UnimodularMap.apply_snd]; dsimp only [R]; ring
  have hlower_sub : ∀ (h : ℕ) (c : ℤ), 1 ≤ h → (c, -(h : ℤ)) ∈ S₁ →
      (upperTriangleFinset d h c).image R.apply ⊆ S₁ := by
    intro h c hh hch p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hS₁R_dc : IsDigitalConvex (S₁.image R.apply) := R.isDigitalConvex_image hS₁_dc
    have h00R : (0, 0) ∈ S₁.image R.apply :=
      Finset.mem_image.mpr ⟨(0, 0), h00_mem, by simp [hR_apply]⟩
    have hd0R : ((d : ℤ), 0) ∈ S₁.image R.apply :=
      Finset.mem_image.mpr ⟨((d : ℤ), 0), hd0_mem, by simp [hR_apply]⟩
    have hchR : (c, (h : ℤ)) ∈ S₁.image R.apply :=
      Finset.mem_image.mpr ⟨(c, -(h : ℤ)), hch, by simp [hR_apply]⟩
    have hconv := upperTriangleFinset_subset_convexHull hd_pos hh c hq
    have hsub : ({toReal (0, 0), toReal ((d : ℤ), 0), toReal (c, (h : ℤ))} : Set (ℝ × ℝ)) ⊆
        toReal '' ((S₁.image R.apply : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨(0, 0), h00R, rfl⟩
      · exact ⟨((d : ℤ), 0), hd0R, rfl⟩
      · exact ⟨(c, (h : ℤ)), hchR, rfl⟩
    have hqR : q ∈ S₁.image R.apply := isDigitalConvex_iff.mp hS₁R_dc q (convexHull_mono hsub hconv)
    obtain ⟨r, hrS₁, hrq⟩ := Finset.mem_image.mp hqR
    have hr_eq : R.apply q = r := by
      rw [← hrq, hR_apply, hR_apply]
      ext <;> simp
    rwa [hr_eq]
  rw [← hS₁_card]
  change d * latticeWidth S + 5 ≤ 2 * S₁.card
  by_cases hh1 : h₁ = 0
  · have hh2_pos : 1 ≤ h₂ := by omega
    have hyPt_eq : (yPt.1, (h₂ : ℤ)) ∈ S₁ := by
      have : (yPt.1, (h₂ : ℤ)) = yPt := Prod.ext rfl (by omega)
      rwa [this]
    have hsub := hupper_sub h₂ yPt.1 hh2_pos hyPt_eq
    have htri := two_mul_card_upperTriangleFinset hd_pos hh2_pos yPt.1
    have hle := Finset.card_le_card hsub
    have hmul : d * latticeWidth S ≤ d * h₂ := Nat.mul_le_mul_left d (by omega)
    omega
  · by_cases hh2 : h₂ = 0
    · have hh1_pos : 1 ≤ h₁ := by omega
      have hxPt_eq : (xPt.1, -(h₁ : ℤ)) ∈ S₁ := by
        have : (xPt.1, -(h₁ : ℤ)) = xPt := Prod.ext rfl (by omega)
        rwa [this]
      have hsub := hlower_sub h₁ xPt.1 hh1_pos hxPt_eq
      have htri := two_mul_card_upperTriangleFinset hd_pos hh1_pos xPt.1
      have hcard_img : ((upperTriangleFinset d h₁ xPt.1).image R.apply).card =
          (upperTriangleFinset d h₁ xPt.1).card :=
        Finset.card_image_of_injective _ R.apply_injective
      have hle := Finset.card_le_card hsub
      have hmul : d * latticeWidth S ≤ d * h₁ := Nat.mul_le_mul_left d (by omega)
      omega
    · have hh1_pos : 1 ≤ h₁ := by omega
      have hh2_pos : 1 ≤ h₂ := by omega
      have hxPt_eq : (xPt.1, -(h₁ : ℤ)) ∈ S₁ := by
        have : (xPt.1, -(h₁ : ℤ)) = xPt := Prod.ext rfl (by omega)
        rwa [this]
      have hyPt_eq : (yPt.1, (h₂ : ℤ)) ∈ S₁ := by
        have : (yPt.1, (h₂ : ℤ)) = yPt := Prod.ext rfl (by omega)
        rwa [this]
      let T₁ := (upperTriangleFinset d h₁ xPt.1).image R.apply
      let T₂ := upperTriangleFinset d h₂ yPt.1
      have hsub1 : T₁ ⊆ S₁ := hlower_sub h₁ xPt.1 hh1_pos hxPt_eq
      have hsub2 : T₂ ⊆ S₁ := hupper_sub h₂ yPt.1 hh2_pos hyPt_eq
      have hsubU : T₁ ∪ T₂ ⊆ S₁ := Finset.union_subset hsub1 hsub2
      have htri1 : d * h₁ + d + 4 ≤ 2 * T₁.card := by
        have hcard1 : T₁.card = (upperTriangleFinset d h₁ xPt.1).card :=
          Finset.card_image_of_injective _ R.apply_injective
        rw [hcard1]
        exact two_mul_card_upperTriangleFinset hd_pos hh1_pos xPt.1
      have htri2 : d * h₂ + d + 4 ≤ 2 * T₂.card :=
        two_mul_card_upperTriangleFinset hd_pos hh2_pos yPt.1
      have hinter_le : (T₁ ∩ T₂).card ≤ d + 1 := by
        have hsubI : T₁ ∩ T₂ ⊆ (Finset.Icc (0 : ℤ) (d : ℤ)).image (fun x ↦ (x, (0 : ℤ))) := by
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_inter.mp hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨k₁, _, hq2, _, _⟩ := mem_upperTriangleFinset_iff.mp hq
          obtain ⟨k₂, _, hp2', hxLo, hxHi⟩ := mem_upperTriangleFinset_iff.mp hp2
          rw [hR_apply] at hp2' hxLo hxHi ⊢
          have hk2z : k₂ = 0 := by omega
          subst hk2z
          have hh2_ne : (h₂ : ℤ) ≠ 0 := by omega
          simp only [Nat.cast_zero, zero_mul, sub_zero, neg_zero, Int.zero_ediv,
            zero_add] at hxLo hxHi hp2'
          rw [Int.mul_ediv_cancel_left (d : ℤ) hh2_ne] at hxHi
          exact Finset.mem_image.mpr ⟨q.1, Finset.mem_Icc.mpr ⟨hxLo, hxHi⟩, Prod.ext rfl hp2'.symm⟩
        have hcard_seg :
            ((Finset.Icc (0 : ℤ) (d : ℤ)).image (fun x ↦ (x, (0 : ℤ)))).card = d + 1 := by
          rw [Finset.card_image_of_injective _ (fun x y hxy ↦ congrArg Prod.fst hxy), Int.card_Icc]
          omega
        exact (Finset.card_le_card hsubI).trans_eq hcard_seg
      have hcard_u := Finset.card_union_add_card_inter T₁ T₂
      have hle_S := Finset.card_le_card hsubU
      have hmul : d * latticeWidth S ≤ d * (h₁ + h₂) := Nat.mul_le_mul_left d hw_le_h
      have hdist : d * (h₁ + h₂) = d * h₁ + d * h₂ := Nat.mul_add d h₁ h₂
      omega

/-! ### Lemma 4 (`l:bla`): counterexamples at `|S| ≤ 2` and sharp repair for `|S| ≥ 3` -/

/-- Boundary counterexample to the literal unguarded statement of Lemma 4 (`l:bla`,
`main.tex:409-411`) at `n = 1`: the singleton `S = {(0, 0)}` is digital convex with `w(S) = 0`,
yet `(3/8) · 0² - (1/2) · 0 + 3 = 3 > 1 = |S|`. -/
theorem discrete_blaschke_lebesgue_counterexample_singleton :
    ∃ S : Finset (ℤ × ℤ), IsDigitalConvex S ∧ S.card = 1 ∧ latticeWidth S = 0 ∧
      ¬ ((3 / 8 : ℝ) * (latticeWidth S : ℝ) ^ 2 - (1 / 2 : ℝ) * (latticeWidth S : ℝ) + 3 ≤
          (S.card : ℝ)) := by
  refine ⟨{(0, 0)}, ?_, by decide, ?_, ?_⟩
  · rw [isDigitalConvex_iff_exists_convex]
    refine ⟨{toReal (0, 0)}, convex_singleton _, ?_⟩
    intro z
    simp only [Set.mem_singleton_iff, Finset.mem_singleton]
    constructor
    · intro h
      have h1 : (z.1 : ℝ) = 0 := by simpa [toReal_fst] using congrArg Prod.fst h
      have h2 : (z.2 : ℝ) = 0 := by simpa [toReal_snd] using congrArg Prod.snd h
      exact Prod.ext (Int.cast_eq_zero.mp h1) (Int.cast_eq_zero.mp h2)
    · rintro rfl; rfl
  · apply le_antisymm
    · calc latticeWidth {(0, 0)} ≤ dirWidth {(0, 0)} (1, 0) :=
            latticeWidth_le_dirWidth _ (by decide)
        _ ≤ 0 := by
            rw [dirWidth_le_iff]
            intro a ha b hb
            rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, sub_self, dot_zero_right]
            exact le_rfl
    · exact Nat.zero_le _
  · have hw0 : latticeWidth {(0, 0)} = 0 := by
      apply le_antisymm
      · calc latticeWidth {(0, 0)} ≤ dirWidth {(0, 0)} (1, 0) :=
              latticeWidth_le_dirWidth _ (by decide)
          _ ≤ 0 := by
              rw [dirWidth_le_iff]
              intro a ha b hb
              rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, sub_self, dot_zero_right]
              exact le_rfl
      · exact Nat.zero_le _
    rw [hw0]
    norm_num

/-- Boundary counterexample to the literal unguarded statement of Lemma 4 (`l:bla`,
`main.tex:409-411`) at `n = 2`: the two-point segment `S = {(0, 0), (1, 0)}` is digital convex
with `w(S) = 0`, yet `(3/8) · 0² - (1/2) · 0 + 3 = 3 > 2 = |S|`. -/
theorem discrete_blaschke_lebesgue_counterexample_pair :
    ∃ S : Finset (ℤ × ℤ), IsDigitalConvex S ∧ S.card = 2 ∧ latticeWidth S = 0 ∧
      ¬ ((3 / 8 : ℝ) * (latticeWidth S : ℝ) ^ 2 - (1 / 2 : ℝ) * (latticeWidth S : ℝ) + 3 ≤
          (S.card : ℝ)) := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
  have hw0 : latticeWidth S = 0 := by
    apply le_antisymm
    · calc latticeWidth S ≤ dirWidth S (0, 1) := latticeWidth_le_dirWidth _ (by decide)
        _ ≤ 0 := by
            rw [dirWidth_le_iff]
            intro a ha b hb
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              simp [dot_zero_one]
    · exact Nat.zero_le _
  refine ⟨S, ?_, by decide, hw0, ?_⟩
  · rw [isDigitalConvex_iff_exists_convex]
    let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0}
    refine ⟨K, ?_, ?_⟩
    · rintro p ⟨hp0, hp1, hp2⟩ q ⟨hq0, hq1, hq2⟩ s t hs ht hst
      simp only [K, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, hp2, hq2]
      refine ⟨by nlinarith, by nlinarith, by ring⟩
    · intro z
      simp only [K, S, Set.mem_ofPred_eq, toReal_fst, toReal_snd, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hz0, hz1, hz2⟩
        have h0 : 0 ≤ z.1 := by exact_mod_cast hz0
        have h1 : z.1 ≤ 1 := by exact_mod_cast hz1
        have h2 : z.2 = 0 := by exact_mod_cast hz2
        have hcases : z.1 = 0 ∨ z.1 = 1 := by omega
        rcases hcases with hx | hx
        · left; exact Prod.ext hx h2
        · right; exact Prod.ext hx h2
      · rintro (rfl | rfl) <;> norm_num
  · rw [hw0]
    have hcard : S.card = 2 := by decide
    rw [hcard]
    norm_num

/-- Counterexample to intermediate proof step (iii) of Lemma 4 (`main.tex:419`,
`n ≥ (1/2) d(S) w(S) + 3`): the unit lattice triangle `S = {(0,0), (1,0), (0,1)}` is digital
convex with `|S| = 3`, `d(S) = 1`, `w(S) = 1`, so `(1/2) d(S) w(S) + 3 = 3.5 > 3` (because the
quadrilateral `xayb` degenerates to a triangle with only `e = 3` boundary lattice points). -/
theorem discrete_blaschke_lebesgue_step_iii_counterexample :
    ∃ S : Finset (ℤ × ℤ), IsDigitalConvex S ∧ S.card = 3 ∧
      latticeDiameter S = 1 ∧ latticeWidth S = 1 ∧
      ¬ ((1 / 2 : ℝ) * (latticeDiameter S : ℝ) * (latticeWidth S : ℝ) + 3 ≤ (S.card : ℝ)) := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}
  have hSdc : IsDigitalConvex S := by
    rw [isDigitalConvex_iff_exists_convex]
    let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
    refine ⟨K, ?_, ?_⟩
    · rintro p ⟨hp1, hp2, hp3⟩ q ⟨hq1, hq2, hq3⟩ s t hs ht hst
      simp only [K, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · intro z
      simp only [K, S, Set.mem_ofPred_eq, toReal_fst, toReal_snd, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hz1, hz2, hz3⟩
        have h1 : 0 ≤ z.1 := by exact_mod_cast hz1
        have h2 : 0 ≤ z.2 := by exact_mod_cast hz2
        have h3 : z.1 + z.2 ≤ 1 := by exact_mod_cast hz3
        have hcases : (z.1 = 0 ∧ z.2 = 0) ∨ (z.1 = 1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ z.2 = 1) := by omega
        rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · left; exact Prod.ext hx hy
        · right; left; exact Prod.ext hx hy
        · right; right; exact Prod.ext hx hy
      · rintro (rfl | rfl | rfl) <;> norm_num
  have hd : latticeDiameter S = 1 := by
    rw [latticeDiameter_eq_sup_gcd hSdc]
    decide
  have hw : latticeWidth S = 1 := by
    apply le_antisymm
    · calc latticeWidth S ≤ dirWidth S (1, 0) := latticeWidth_le_dirWidth S (by decide)
        _ ≤ 1 := by
            rw [dirWidth_le_iff]
            intro a ha b hb
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              simp [dot_one_zero]
    · obtain ⟨u, hu, hwu⟩ := exists_dirWidth_eq_latticeWidth S
      rw [← hwu]
      have h00m : ((0 : ℤ), (0 : ℤ)) ∈ S := by simp [S]
      have h10m : ((1 : ℤ), (0 : ℤ)) ∈ S := by simp [S]
      have h01m : ((0 : ℤ), (1 : ℤ)) ∈ S := by simp [S]
      have h10 := dot_sub_le_dirWidth (u := u) h00m h10m
      have h10' := dot_sub_le_dirWidth (u := u) h10m h00m
      have h01 := dot_sub_le_dirWidth (u := u) h00m h01m
      have h01' := dot_sub_le_dirWidth (u := u) h01m h00m
      simp only [dot_eq_sum, Prod.fst_sub, Prod.snd_sub] at h10 h10' h01 h01'
      by_contra hlt
      have h0 : dirWidth S u = 0 := by omega
      rw [h0] at h10 h10' h01 h01'
      have hu1 : u.1 = 0 := by omega
      have hu2 : u.2 = 0 := by omega
      exact hu (Prod.ext hu1 hu2)
  refine ⟨S, hSdc, by decide, hd, hw, ?_⟩
  have hcard : S.card = 3 := by decide
  rw [hd, hw, hcard]
  norm_num

/-- **Lemma 4 (`l:bla`, `main.tex:409-411`, repaired with the sharp guard `3 ≤ S.card`)**:
for every digital convex set `S` with at least `3` points,
`|S| ≥ (3 / 8) w(S)² - (1 / 2) w(S) + 3`. -/
theorem discrete_blaschke_lebesgue {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S)
    (hcard : 3 ≤ S.card) :
    (3 / 8 : ℝ) * (latticeWidth S : ℝ) ^ 2 - (1 / 2 : ℝ) * (latticeWidth S : ℝ) + 3 ≤
      (S.card : ℝ) := by
  let w : ℕ := latticeWidth S
  have hmain : 3 * w ^ 2 + 24 ≤ 8 * S.card + 4 * w := by
    by_cases hw0 : w = 0
    · rw [hw0]; omega
    · have hw1 : 1 ≤ w := by omega
      have hpick := two_mul_card_ge_diam_mul_width_add_five hS hw1
      have hbf := barany_furedi_width_le hS
      let d : ℕ := latticeDiameter S
      change d * w + 5 ≤ 2 * S.card at hpick
      change w ≤ (4 * d) / 3 + 1 at hbf
      rcases lt_or_ge w 4 with hwlt | hw4
      · interval_cases w
        · -- w = 1
          omega
        · -- w = 2: 2 ≤ (4 d)/3 + 1 ⇒ d ≥ 1 ⇒ 2 |S| ≥ 7 ⇒ |S| ≥ 4
          have hd1 : 1 ≤ d := by omega
          nlinarith
        · -- w = 3: 3 ≤ (4 d)/3 + 1 ⇒ d ≥ 2 ⇒ 2 |S| ≥ 11 ⇒ |S| ≥ 6
          have hd2 : 2 ≤ d := by omega
          nlinarith
      · have h3w : 3 * (w - 1) ≤ 4 * d := by omega
        have hmul : 3 * (w - 1) * w ≤ 4 * d * w := Nat.mul_le_mul_right w h3w
        have h8 : 4 * (d * w) + 20 ≤ 8 * S.card := by omega
        have h3w_eq : 3 * (w - 1) * w + 3 * w = 3 * w ^ 2 := by
          have : (w - 1) * w + w = w * w := by
            calc (w - 1) * w + w = (w - 1 + 1) * w := by ring
              _ = w * w := by rw [Nat.sub_add_cancel (by omega : 1 ≤ w)]
          nlinarith
        nlinarith
  have hmain_r : (3 : ℝ) * (w : ℝ) ^ 2 + 24 ≤ 8 * (S.card : ℝ) + 4 * (w : ℝ) := by
    exact_mod_cast hmain
  dsimp only [w] at hmain_r
  linarith

/-- Corollary of Lemma 4: whenever `1 ≤ latticeWidth S`, `S` automatically has at least `3` points
and satisfies `|S| ≥ (3 / 8) w(S)² - (1 / 2) w(S) + 3`. -/
theorem discrete_blaschke_lebesgue_of_width_pos {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S)
    (hw : 1 ≤ latticeWidth S) :
    (3 / 8 : ℝ) * (latticeWidth S : ℝ) ^ 2 - (1 / 2 : ℝ) * (latticeWidth S : ℝ) + 3 ≤
      (S.card : ℝ) := by
  have hpick := two_mul_card_ge_diam_mul_width_add_five hS hw
  have hcard : 3 ≤ S.card := by omega
  exact discrete_blaschke_lebesgue hS hcard

/-! ### Lemma 5 (`l:bla2`): unconditional simplified discrete Blaschke–Lebesgue bound -/

/-- **Lemma 5 (`l:bla2`, `main.tex:426-428`)** (integer form, unconditional):
for every digital convex set `S`, `w(S)² ≤ 4 · |S|`. -/
theorem latticeWidth_sq_le_four_mul_card {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S) :
    latticeWidth S ^ 2 ≤ 4 * S.card := by
  by_cases hw0 : latticeWidth S = 0
  · rw [hw0]; simp
  · have hbla := discrete_blaschke_lebesgue_of_width_pos hS (Nat.pos_of_ne_zero hw0)
    have hquad : (1 / 4 : ℝ) * (latticeWidth S : ℝ) ^ 2 ≤ (S.card : ℝ) := by
      have hsq : (0 : ℝ) ≤ ((latticeWidth S : ℝ) - 2) ^ 2 := sq_nonneg _
      linarith
    have hmul : ((latticeWidth S ^ 2 : ℕ) : ℝ) ≤ ((4 * S.card : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hmul

/-- **Lemma 5 (`l:bla2`, `main.tex:426-428`)** (unconditional):
for every digital convex set `S`, `(1 / 4) w(S)² ≤ |S|`. -/
theorem discrete_blaschke_lebesgue_simple {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S) :
    (1 / 4 : ℝ) * (latticeWidth S : ℝ) ^ 2 ≤ (S.card : ℝ) := by
  have h := latticeWidth_sq_le_four_mul_card hS
  have hr : ((latticeWidth S : ℝ) ^ 2) ≤ 4 * (S.card : ℝ) := by exact_mod_cast h
  linarith

end Papers.arxiv_2004_07354
