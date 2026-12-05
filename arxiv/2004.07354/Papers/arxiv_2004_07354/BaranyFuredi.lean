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

public import Papers.arxiv_2004_07354.LatticeGeometry

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bárány–Füredi Lattice Width–Diameter Inequality (Lemma 3, `l:Barany`)

This module proves **Lemma 3 (`l:Barany`, `main.tex:402-404`, Bárány–Füredi 2001)** unconditionally
under standard Lean axioms:

* `barany_furedi_width_le`, `barany_furedi_width_le_floor`: for every digital convex set `S`,
  `w(S) ≤ ⌊(4/3) d(S)⌋ + 1`.
* `barany_furedi_sharp`: for every fixed diameter `d ≥ 1`, there exists a digital convex set `S`
  with `d(S) = d` and `w(S) = ⌊(4/3) d⌋ + 1`.
* `barany_furedi_sharp_fails_zero`: at `d = 0`, every digital convex set satisfies `w(S) = 0`,
  refining the tightness claim to `d ≥ 1`.
-/

public section

namespace Papers.arxiv_2004_07354

/-! ### Reduced dual basis and 3-point convex-hull algebra -/

/-- For any finite lattice set `S`, there exists a unimodular map `M` sending
`S` to `S' = S.image M.apply` such that `w₁ = dirWidth S' (1, 0) = w(S)`,
`w₂ = dirWidth S' (0, 1) ≥ w₁`, `dirWidth S' (1, 1) ≥ w₂`, and `dirWidth S' (1, -1) ≥ w₂`. -/
private theorem exists_reduced_dual_unimodular (S : Finset (ℤ × ℤ)) :
    ∃ M : UnimodularMap,
      dirWidth (S.image M.apply) (1, 0) = latticeWidth S ∧
      latticeWidth S ≤ dirWidth (S.image M.apply) (0, 1) ∧
      dirWidth (S.image M.apply) (0, 1) ≤ dirWidth (S.image M.apply) (1, 1) ∧
      dirWidth (S.image M.apply) (0, 1) ≤ dirWidth (S.image M.apply) (1, -1) := by
  classical
  obtain ⟨u₁, hprim₁, hu₁⟩ := exists_primitive_dirWidth_eq_latticeWidth S
  let M₀ := (UnimodularMap.sendingToE1 u₁ hprim₁).inv.transpose
  have hM₀_u1 : M₀.transpose.apply (1, 0) = u₁ := by
    have hT : M₀.transpose = (UnimodularMap.sendingToE1 u₁ hprim₁).inv := by
      dsimp only [M₀]
      exact UnimodularMap.transpose_transpose _
    rw [hT, ← UnimodularMap.sendingToE1_apply u₁ hprim₁, UnimodularMap.inv_apply_apply]
  let S₀ := S.image M₀.apply
  have hw₀ : latticeWidth S₀ = latticeWidth S := M₀.latticeWidth_image S
  have hw_e1 : dirWidth S₀ (1, 0) = latticeWidth S := by
    rw [M₀.dirWidth_image, hM₀_u1, hu₁]
  have hne_set : {w : ℕ | ∃ u : ℤ × ℤ, u.2 ≠ 0 ∧ dirWidth S₀ u = w}.Nonempty :=
    ⟨dirWidth S₀ (0, 1), (0, 1), by decide, rfl⟩
  let w₂ := sInf {w : ℕ | ∃ u : ℤ × ℤ, u.2 ≠ 0 ∧ dirWidth S₀ u = w}
  have hw₂_le : ∀ u : ℤ × ℤ, u.2 ≠ 0 → w₂ ≤ dirWidth S₀ u := fun u hu ↦
    Nat.sInf_le ⟨u, hu, rfl⟩
  have hw_le_w₂ : latticeWidth S ≤ w₂ := by
    obtain ⟨u, hu, hwu⟩ := Nat.sInf_mem hne_set
    have hu0 : u ≠ 0 := fun h ↦ hu (by simp [h])
    dsimp only [w₂]
    rw [← hw₀, ← hwu]
    exact latticeWidth_le_dirWidth S₀ hu0
  have hex_k : ∃ k : ℤ, dirWidth S₀ (k, 1) = w₂ := by
    obtain ⟨u, hu2, hwu⟩ := Nat.sInf_mem hne_set
    have hu_pos : ∃ a : ℤ, ∃ b : ℤ, 0 < b ∧ dirWidth S₀ (a, b) = w₂ := by
      rcases lt_or_gt_of_ne hu2 with hlt | hgt
      · refine ⟨-u.1, -u.2, by omega, ?_⟩
        have : (-u.1, -u.2) = -u := rfl
        rw [this, dirWidth_neg, hwu]
      · exact ⟨u.1, u.2, hgt, hwu⟩
    obtain ⟨a, b, hbpos, hwab⟩ := hu_pos
    let k : ℤ := (2 * a + b) / (2 * b)
    have hrem : 2 * (b * k - a).natAbs ≤ b.natAbs := by
      have hdiv : 2 * b * k + (2 * a + b) % (2 * b) = 2 * a + b :=
        Int.mul_ediv_add_emod (2 * a + b) (2 * b)
      have hmod0 : 0 ≤ (2 * a + b) % (2 * b) := Int.emod_nonneg _ (by omega)
      have hmod1 : (2 * a + b) % (2 * b) < 2 * b := Int.emod_lt_of_pos _ (by omega)
      have hlin : 2 * (b * k - a) = b - (2 * a + b) % (2 * b) := by linarith
      omega
    have hvec : b • (k, (1 : ℤ)) = (a, b) + (b * k - a) • ((1 : ℤ), (0 : ℤ)) := by
      ext <;> simp
    have hsubadd : b.natAbs * dirWidth S₀ (k, 1) ≤
        dirWidth S₀ (a, b) + (b * k - a).natAbs * dirWidth S₀ (1, 0) := by
      have h1 := dirWidth_add_le S₀ (a, b) ((b * k - a) • (1, 0))
      rw [← hvec, dirWidth_smul, dirWidth_smul] at h1
      exact h1
    rw [hwab, hw_e1] at hsubadd
    have hle_w2 : dirWidth S₀ (k, 1) ≤ w₂ := by
      by_cases hb1 : b = 1
      · have hbk : (b * k - a).natAbs = 0 := by omega
        have hbn : b.natAbs = 1 := by omega
        rw [hbk, hbn, one_mul, zero_mul, add_zero] at hsubadd
        exact hsubadd
      · have hb2 : 2 ≤ b.natAbs := by omega
        have h1 : 2 * (b.natAbs * dirWidth S₀ (k, 1)) ≤
            2 * w₂ + (2 * (b * k - a).natAbs) * latticeWidth S := by nlinarith
        have h2 : (2 * (b * k - a).natAbs) * latticeWidth S ≤ b.natAbs * w₂ :=
          Nat.mul_le_mul hrem hw_le_w₂
        have h3 : 2 * w₂ + b.natAbs * w₂ ≤ 2 * (b.natAbs * w₂) := by nlinarith
        have h4 : 2 * b.natAbs * dirWidth S₀ (k, 1) ≤ 2 * b.natAbs * w₂ := by linarith
        exact Nat.le_of_mul_le_mul_left h4 (by omega)
    exact ⟨k, le_antisymm hle_w2 (hw₂_le (k, 1) (by simp))⟩
  obtain ⟨k, hk⟩ := hex_k
  let M₁ : UnimodularMap := ⟨1, 0, k, 1, Or.inl (by ring)⟩
  let M : UnimodularMap :=
    { a := M₁.a * M₀.a + M₁.b * M₀.c
      b := M₁.a * M₀.b + M₁.b * M₀.d
      c := M₁.c * M₀.a + M₁.d * M₀.c
      d := M₁.c * M₀.b + M₁.d * M₀.d
      det_eq := by
        have hcomp :
            (M₁.a * M₀.a + M₁.b * M₀.c) * (M₁.c * M₀.b + M₁.d * M₀.d) -
            (M₁.a * M₀.b + M₁.b * M₀.d) * (M₁.c * M₀.a + M₁.d * M₀.c) =
            (M₁.a * M₁.d - M₁.b * M₁.c) * (M₀.a * M₀.d - M₀.b * M₀.c) := by ring
        rw [hcomp]
        rcases M₁.det_eq with h1 | h1 <;> rcases M₀.det_eq with h0 | h0 <;>
          simp [h1, h0] }
  have hM_apply : ∀ p : ℤ × ℤ, M.apply p = M₁.apply (M₀.apply p) := by
    intro p
    ext
    · rw [UnimodularMap.apply_fst, UnimodularMap.apply_fst, UnimodularMap.apply_fst,
        UnimodularMap.apply_snd]
      dsimp only [M]; ring
    · rw [UnimodularMap.apply_snd, UnimodularMap.apply_snd, UnimodularMap.apply_fst,
        UnimodularMap.apply_snd]
      dsimp only [M]; ring
  have hS_eq : S.image M.apply = S₀.image M₁.apply := by
    ext q
    simp only [S₀, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨M₀.apply p, ⟨p, hp, rfl⟩, (hM_apply p).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, hM_apply p⟩
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · rw [hS_eq, M₁.dirWidth_image]
    have h1 : M₁.transpose.apply (1, 0) = (1, 0) := by
      rw [UnimodularMap.transpose_apply]; ext <;> simp [M₁]
    rw [h1, hw_e1]
  · rw [hS_eq, M₁.dirWidth_image]
    have h2 : M₁.transpose.apply (0, 1) = (k, 1) := by
      rw [UnimodularMap.transpose_apply]; ext <;> simp [M₁]
    rw [h2, hk]
    exact hw_le_w₂
  · rw [hS_eq, M₁.dirWidth_image, M₁.dirWidth_image]
    have h2 : M₁.transpose.apply (0, 1) = (k, 1) := by
      rw [UnimodularMap.transpose_apply]; ext <;> simp [M₁]
    have h3 : M₁.transpose.apply (1, 1) = (k + 1, 1) := by
      rw [UnimodularMap.transpose_apply]
      ext
      · simp [M₁]; ring
      · simp [M₁]
    rw [h2, h3, hk]
    exact hw₂_le (k + 1, 1) (by simp)
  · rw [hS_eq, M₁.dirWidth_image, M₁.dirWidth_image]
    have h2 : M₁.transpose.apply (0, 1) = (k, 1) := by
      rw [UnimodularMap.transpose_apply]; ext <;> simp [M₁]
    have h4 : M₁.transpose.apply (1, -1) = (1 - k, -1) := by
      rw [UnimodularMap.transpose_apply]
      ext
      · simp [M₁]; ring
      · simp [M₁]
    rw [h2, h4, hk]
    exact hw₂_le (1 - k, -1) (by simp)

/-- Pure 3-point real algebra core of the 2D Bárány–Füredi / Mahler transference theorem:
given `r ≥ 1`, `A = (1, a)` (`0 ≤ a`), `B = (b, r)` (`b ≤ 1`), and `E = (e, -q)`
(`e ≤ 1`, `0 ≤ q ≤ r`, `r ≤ e + q`), any centrally symmetric convex set `D` containing `0, A, B, E`
contains at least one of `(3/4, 0)`, `(0, 3/4)`, `(3/4, 3/4)`. -/
private theorem three_quarters_mem_symm_conv {r a b e q : ℝ} (hr : 1 ≤ r)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (he1 : e ≤ 1) (hq0 : 0 ≤ q) (hq_le : q ≤ r) (hqe : r ≤ e + q)
    {D : Set (ℝ × ℝ)} (hD : Convex ℝ D) (hsym : ∀ z ∈ D, -z ∈ D) (h0D : (0 : ℝ × ℝ) ∈ D)
    (hA : ((1 : ℝ), a) ∈ D) (hB : (b, r) ∈ D) (hE : (e, -q) ∈ D) :
    ((3 / 4 : ℝ), (0 : ℝ)) ∈ D ∨ ((0 : ℝ), (3 / 4 : ℝ)) ∈ D ∨
      ((3 / 4 : ℝ), (3 / 4 : ℝ)) ∈ D := by
  have hscale : ∀ z ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • z ∈ D := by
    intro z hz t ht0 ht1
    have := hD h0D hz (sub_nonneg.mpr ht1) ht0 (by ring)
    simpa using this
  have hcomb : ∀ p ∈ D, ∀ p' ∈ D, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 < u + v →
      ((u * p.1 + v * p'.1) / (u + v), (u * p.2 + v * p'.2) / (u + v)) ∈ D := by
    intro p hp p' hp' u v hu hv huv
    have := hD hp hp' (div_nonneg hu huv.le) (div_nonneg hv huv.le) (by field_simp)
    convert this using 1
    ext <;> simp <;> field_simp
  have hnegB : (-b, -r) ∈ D := by simpa using hsym (b, r) hB
  have hnegE : (-e, q) ∈ D := by simpa using hsym (e, -q) hE
  -- Case 1: `b ≤ 0`.
  by_cases hb0 : b ≤ 0
  · let c : ℝ := -b
    have hc0 : 0 ≤ c := by linarith
    by_cases hac : a ≤ c
    · left
      have hpos : 0 < r + a := by linarith
      have hpt := hcomb (1, a) hA (-b, -r) hnegB r a (by linarith) ha0 hpos
      have hy0 : (r * a + a * (-r)) / (r + a) = 0 := by ring
      have hxge : (3 / 4 : ℝ) ≤ (r * 1 + a * (-b)) / (r + a) := by
        rw [le_div_iff₀ hpos]
        nlinarith only [hr, ha0, hac, sq_nonneg (2 * a - 3 / 4)]
      have hpt' : ((r * 1 + a * (-b)) / (r + a), (0 : ℝ)) ∈ D := by rwa [hy0] at hpt
      set x₀ := (r * 1 + a * (-b)) / (r + a)
      have hx0_pos : 0 < x₀ := by linarith
      have hsc := hscale _ hpt' ((3 / 4) / x₀) (div_nonneg (by norm_num) hx0_pos.le)
        ((div_le_one hx0_pos).mpr hxge)
      convert hsc using 1
      ext
      · simp only [Prod.smul_mk, smul_eq_mul]; rw [div_mul_cancel₀ _ hx0_pos.ne']
      · simp
    · right; left
      have hca : c ≤ a := le_of_not_ge hac
      have hpos : 0 < 1 + c := by linarith
      have hpt := hcomb (b, r) hB (1, a) hA 1 c (by norm_num) hc0 hpos
      have hx0 : (1 * b + c * 1) / (1 + c) = 0 := by dsimp only [c]; ring
      have hyge : (3 / 4 : ℝ) ≤ (1 * r + c * a) / (1 + c) := by
        rw [le_div_iff₀ hpos]
        nlinarith only [hr, hc0, hca, sq_nonneg (2 * c - 3 / 4)]
      have hpt' : ((0 : ℝ), (1 * r + c * a) / (1 + c)) ∈ D := by rwa [hx0] at hpt
      set y₀ := (1 * r + c * a) / (1 + c)
      have hy0_pos : 0 < y₀ := by linarith
      have hsc := hscale _ hpt' ((3 / 4) / y₀) (div_nonneg (by norm_num) hy0_pos.le)
        ((div_le_one hy0_pos).mpr hyge)
      convert hsc using 1
      ext
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul]; rw [div_mul_cancel₀ _ hy0_pos.ne']
  · -- Case 2: `b > 0`.
    have hbpos : 0 < b := lt_of_not_ge hb0
    by_cases he0 : e ≤ 0
    · right; left
      have he_eq : e = 0 := by linarith
      have hq_eq : q = r := by linarith
      have h0r : ((0 : ℝ), r) ∈ D := by simpa [he_eq, hq_eq] using hnegE
      have hr_pos : 0 < r := by linarith
      have hsc := hscale _ h0r ((3 / 4) / r) (div_nonneg (by norm_num) hr_pos.le)
        ((div_le_one hr_pos).mpr (by linarith))
      convert hsc using 1
      ext
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul]; rw [div_mul_cancel₀ _ hr_pos.ne']
    · have hepos : 0 < e := lt_of_not_ge he0
      by_cases ha1 : 1 ≤ a
      · -- Subcase 2a: `a ≥ 1`.
        by_cases hdiag : (3 / 4 : ℝ) ≤ ((e + q) * 1 + (a - 1) * e) / ((e + q) + (a - 1))
        · right; right
          have hpos : 0 < (e + q) + (a - 1) := by linarith
          have hpt := hcomb (1, a) hA (e, -q) hE (e + q) (a - 1) (by linarith) (by linarith) hpos
          have heq_xy : ((e + q) * a + (a - 1) * (-q)) / ((e + q) + (a - 1)) =
              ((e + q) * 1 + (a - 1) * e) / ((e + q) + (a - 1)) := by ring
          rw [heq_xy] at hpt
          set t₀ := ((e + q) * 1 + (a - 1) * e) / ((e + q) + (a - 1))
          have ht0_pos : 0 < t₀ := by linarith
          have hsc := hscale _ hpt ((3 / 4) / t₀) (div_nonneg (by norm_num) ht0_pos.le)
            ((div_le_one ht0_pos).mpr hdiag)
          convert hsc using 1
          ext <;> simp only [Prod.smul_mk, smul_eq_mul] <;> rw [div_mul_cancel₀ _ ht0_pos.ne']
        · right; left
          have hpos_d : 0 < (e + q) + (a - 1) := by linarith
          have hlt_d : ((e + q) * 1 + (a - 1) * e) / ((e + q) + (a - 1)) < 3 / 4 :=
            lt_of_not_ge hdiag
          rw [div_lt_iff₀ hpos_d] at hlt_d
          have hpos_y : 0 < e + 1 := by linarith
          have hyge : (3 / 4 : ℝ) ≤ (e * a + 1 * q) / (e + 1) := by
            rw [le_div_iff₀ hpos_y]
            by_contra hlt_y
            push Not at hlt_y
            have h1 : (1 : ℝ) < (a - 1) * (3 - 4 * e) := by linarith
            have h34 : 0 < 3 - 4 * e := by nlinarith only [ha1, h1]
            have h2 : 4 * e * (a - 1) < 3 * e - 1 := by linarith
            have h3 : 4 * e < (3 * e - 1) * (3 - 4 * e) := by nlinarith only [hepos, h34, h1, h2]
            nlinarith only [h3, sq_nonneg (2 * e - 3 / 4)]
          have hpt := hcomb (1, a) hA (-e, q) hnegE e 1 hepos.le (by norm_num) hpos_y
          have hx0 : (e * 1 + 1 * (-e)) / (e + 1) = 0 := by ring
          rw [hx0] at hpt
          set y₀ := (e * a + 1 * q) / (e + 1)
          have hy0_pos : 0 < y₀ := by linarith
          have hsc := hscale _ hpt ((3 / 4) / y₀) (div_nonneg (by norm_num) hy0_pos.le)
            ((div_le_one hy0_pos).mpr hyge)
          convert hsc using 1
          ext
          · simp
          · simp only [Prod.smul_mk, smul_eq_mul]; rw [div_mul_cancel₀ _ hy0_pos.ne']
      · -- Subcase 2b: `0 ≤ a < 1`.
        have ha_le : a ≤ 1 := le_of_not_ge ha1
        by_cases hq_zero : q = 0
        · left
          have he_eq : e = 1 := by linarith
          have hE10 : ((1 : ℝ), (0 : ℝ)) ∈ D := by simpa [he_eq, hq_zero] using hE
          have hsc := hscale _ hE10 (3 / 4) (by norm_num) (by norm_num)
          convert hsc using 1
          ext <;> simp
        · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
          by_cases hx1 : (3 / 4 : ℝ) ≤ (q * 1 + a * e) / (q + a)
          · left
            have hpos : 0 < q + a := by linarith
            have hpt := hcomb (1, a) hA (e, -q) hE q a hqpos.le ha0 hpos
            have hy0 : (q * a + a * (-q)) / (q + a) = 0 := by ring
            rw [hy0] at hpt
            set x₀ := (q * 1 + a * e) / (q + a)
            have hx0_pos : 0 < x₀ := by linarith
            have hsc := hscale _ hpt ((3 / 4) / x₀) (div_nonneg (by norm_num) hx0_pos.le)
              ((div_le_one hx0_pos).mpr hx1)
            convert hsc using 1
            ext
            · simp only [Prod.smul_mk, smul_eq_mul]; rw [div_mul_cancel₀ _ hx0_pos.ne']
            · simp
          · by_cases hy1 : (3 / 4 : ℝ) ≤ (e * r + b * q) / (e + b)
            · right; left
              have hpos : 0 < e + b := by linarith
              have hpt := hcomb (b, r) hB (-e, q) hnegE e b hepos.le hbpos.le hpos
              have hx0 : (e * b + b * (-e)) / (e + b) = 0 := by ring
              rw [hx0] at hpt
              set y₀ := (e * r + b * q) / (e + b)
              have hy0_pos : 0 < y₀ := by linarith
              have hsc := hscale _ hpt ((3 / 4) / y₀) (div_nonneg (by norm_num) hy0_pos.le)
                ((div_le_one hy0_pos).mpr hy1)
              convert hsc using 1
              ext
              · simp
              · simp only [Prod.smul_mk, smul_eq_mul]; rw [div_mul_cancel₀ _ hy0_pos.ne']
            · right; right
              have hpos_x : 0 < q + a := by linarith
              have hpos_y : 0 < e + b := by linarith
              have hpos_t : 0 < (r - b) + (1 - a) := by linarith
              have hlt_x : (q * 1 + a * e) / (q + a) < 3 / 4 := lt_of_not_ge hx1
              have hlt_y : (e * r + b * q) / (e + b) < 3 / 4 := lt_of_not_ge hy1
              rw [div_lt_iff₀ hpos_x] at hlt_x
              rw [div_lt_iff₀ hpos_y] at hlt_y
              have ht1 : (3 / 4 : ℝ) ≤ ((r - b) * 1 + (1 - a) * b) / ((r - b) + (1 - a)) := by
                rw [le_div_iff₀ hpos_t]
                by_contra hlt_t
                push Not at hlt_t
                have hA_in : 3 * a + 3 * b - 4 * a * b < 2 := by linarith
                have h1 : 1 - 3 * a + (4 * a - 1) * e < 0 := by linarith
                have h2 : b < (4 * b - 1) * e := by nlinarith only [hr, hepos, hbpos, hqe, hlt_y]
                have ha_gt : 1 / 4 < a := by nlinarith only [ha0, hepos, he1, h1]
                have hb_gt : 1 / 4 < b := by nlinarith only [hbpos, hepos, h2]
                have hB_in : 3 * a + 3 * b - 8 * a * b < 1 := by
                  have hmul1 :
                      (1 - 3 * a) * (4 * b - 1) + (4 * a - 1) * ((4 * b - 1) * e) < 0 := by
                    have h := mul_lt_mul_of_pos_right h1 (show 0 < 4 * b - 1 by linarith)
                    linarith
                  have hmul2 : (4 * a - 1) * b < (4 * a - 1) * ((4 * b - 1) * e) :=
                    mul_lt_mul_of_pos_left h2 (by linarith)
                  linarith
                let u : ℝ := a - 1 / 2
                let v : ℝ := b - 1 / 2
                have huA : u + v - 4 * u * v < 0 := by dsimp only [u, v]; linarith
                have huB : -(u + v) - 8 * u * v < 0 := by dsimp only [u, v]; linarith
                have huv_pos : 0 < u * v := by linarith
                rcases le_or_gt 0 u with hu0 | hu0
                · have hv0 : 0 ≤ v := by nlinarith only [hu0, huv_pos]
                  have hu_le : u ≤ 1 / 2 := by dsimp only [u]; linarith
                  have hv_le : v ≤ 1 / 2 := by dsimp only [v]; linarith
                  nlinarith only [huA, hu0, hv0, hu_le, hv_le]
                · have hv0 : v < 0 := by nlinarith only [hu0, huv_pos]
                  have hu_gt : -(1 / 4 : ℝ) < u := by dsimp only [u]; linarith
                  have hv_gt : -(1 / 4 : ℝ) < v := by dsimp only [v]; linarith
                  nlinarith only [huB, hu0, hv0, hu_gt, hv_gt]
              have hpt := hcomb (1, a) hA (b, r) hB (r - b) (1 - a)
                (by linarith) (by linarith) hpos_t
              have heq_xy : ((r - b) * a + (1 - a) * r) / ((r - b) + (1 - a)) =
                  ((r - b) * 1 + (1 - a) * b) / ((r - b) + (1 - a)) := by ring
              rw [heq_xy] at hpt
              set t₀ := ((r - b) * 1 + (1 - a) * b) / ((r - b) + (1 - a))
              have ht0_pos : 0 < t₀ := by linarith
              have hsc := hscale _ hpt ((3 / 4) / t₀) (div_nonneg (by norm_num) ht0_pos.le)
                ((div_le_one ht0_pos).mpr ht1)
              convert hsc using 1
              ext <;> simp only [Prod.smul_mk, smul_eq_mul] <;> rw [div_mul_cancel₀ _ ht0_pos.ne']

/-- **Lemma 3 (`l:Barany`, `main.tex:402-404`, Bárány–Füredi 2001)** (upper bound, exact integer
form): for every digital convex set `S`, `w(S) ≤ ⌊(4/3) d(S)⌋ + 1`. -/
theorem barany_furedi_width_le {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S) :
    latticeWidth S ≤ (4 * latticeDiameter S) / 3 + 1 := by
  by_cases hw0 : latticeWidth S = 0
  · omega
  · have hw1 : 1 ≤ latticeWidth S := Nat.pos_of_ne_zero hw0
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      have h1 : latticeWidth ∅ ≤ dirWidth ∅ (1, 0) := latticeWidth_le_dirWidth ∅ (by decide)
      have h2 : dirWidth ∅ (1, 0) ≤ 0 :=
        dirWidth_le_iff.mpr fun a ha ↦ absurd ha (Finset.notMem_empty a)
      omega
    obtain ⟨M, hw_e1, hw_le_w2, hw2_11, hw2_1m1⟩ := exists_reduced_dual_unimodular S
    let S' := S.image M.apply
    have hS'dc : IsDigitalConvex S' := M.isDigitalConvex_image hS
    have hS'ne : S'.Nonempty := hSne.image _
    have hd_eq : latticeDiameter S' = latticeDiameter S := M.latticeDiameter_image S
    obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := exists_pair_dot_sub_eq_dirWidth hS'ne (1, 0)
    let R : UnimodularMap := if 0 ≤ (b₁ - a₁).2 then ⟨1, 0, 0, 1, Or.inl (by ring)⟩
      else ⟨1, 0, 0, -1, Or.inr (by ring)⟩
    let S'' := S'.image R.apply
    have hS''dc : IsDigitalConvex S'' := R.isDigitalConvex_image hS'dc
    have hS''ne : S''.Nonempty := hS'ne.image _
    have hd'' : latticeDiameter S'' = latticeDiameter S := by rw [R.latticeDiameter_image, hd_eq]
    let w : ℕ := latticeWidth S
    let w₂ : ℕ := dirWidth S' (0, 1)
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
    have hw_le_w2' : w ≤ w₂ := hw_le_w2
    have hdw_10 : dirWidth S'' (1, 0) = w := by
      rw [R.dirWidth_image]
      dsimp only [R]; split_ifs
      · have htr : (⟨1, 0, 0, 1, Or.inl (by ring)⟩ : UnimodularMap).transpose.apply (1, 0) =
            (1, 0) := by rw [UnimodularMap.transpose_apply]; ext <;> simp
        rw [htr, hw_e1]
      · have htr : (⟨1, 0, 0, -1, Or.inr (by ring)⟩ : UnimodularMap).transpose.apply (1, 0) =
            (1, 0) := by rw [UnimodularMap.transpose_apply]; ext <;> simp
        rw [htr, hw_e1]
    have hdw_01 : dirWidth S'' (0, 1) = w₂ := by
      rw [R.dirWidth_image]
      dsimp only [R]; split_ifs
      · have htr : (⟨1, 0, 0, 1, Or.inl (by ring)⟩ : UnimodularMap).transpose.apply (0, 1) =
            (0, 1) := by rw [UnimodularMap.transpose_apply]; ext <;> simp
        rw [htr]
      · have hneg : (⟨1, 0, 0, -1, Or.inr (by ring)⟩ : UnimodularMap).transpose.apply (0, 1) =
            -(0, 1) := by rw [UnimodularMap.transpose_apply]; ext <;> simp
        rw [hneg, dirWidth_neg]
    have hdw_1m1 : w₂ ≤ dirWidth S'' (1, -1) := by
      rw [R.dirWidth_image]
      dsimp only [R]; split_ifs
      · have htr : (⟨1, 0, 0, 1, Or.inl (by ring)⟩ : UnimodularMap).transpose.apply (1, -1) =
            (1, -1) := by rw [UnimodularMap.transpose_apply]; ext <;> simp
        rw [htr]; exact hw2_1m1
      · have htr : (⟨1, 0, 0, -1, Or.inr (by ring)⟩ : UnimodularMap).transpose.apply (1, -1) =
            (1, 1) := by rw [UnimodularMap.transpose_apply]; ext <;> simp
        rw [htr]; exact hw2_11
    let K : Set (ℝ × ℝ) := convexHull ℝ (toReal '' (S'' : Set (ℤ × ℤ)))
    let D : Set (ℝ × ℝ) := {z : ℝ × ℝ | ∃ p ∈ K, ∃ q ∈ K, (w : ℝ) • z = q - p}
    have hD_conv : Convex ℝ D := by
      rintro z₁ ⟨p₁, hp₁, q₁, hq₁, h1⟩ z₂ ⟨p₂, hp₂, q₂, hq₂, h2⟩ s t hs ht hst
      refine ⟨s • p₁ + t • p₂, (convex_convexHull ℝ _) hp₁ hp₂ hs ht hst,
              s • q₁ + t • q₂, (convex_convexHull ℝ _) hq₁ hq₂ hs ht hst, ?_⟩
      calc (w : ℝ) • (s • z₁ + t • z₂)
          = s • ((w : ℝ) • z₁) + t • ((w : ℝ) • z₂) := by module
        _ = s • (q₁ - p₁) + t • (q₂ - p₂) := by rw [h1, h2]
        _ = (s • q₁ + t • q₂) - (s • p₁ + t • p₂) := by module
    have hD_sym : ∀ z ∈ D, -z ∈ D := by
      rintro z ⟨p, hp, q, hq, h⟩
      refine ⟨q, hq, p, hp, ?_⟩
      rw [smul_neg, h, neg_sub]
    have h0D : (0 : ℝ × ℝ) ∈ D := by
      obtain ⟨p₀, hp₀⟩ := hS''ne
      refine ⟨toReal p₀, subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩,
              toReal p₀, subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩, by simp⟩
    have hdiff_mem_D : ∀ p ∈ S'', ∀ q ∈ S'', ((1 / (w : ℝ)) • (toReal q - toReal p)) ∈ D := by
      intro p hp q hq
      refine ⟨toReal p, subset_convexHull ℝ _ ⟨p, hp, rfl⟩,
              toReal q, subset_convexHull ℝ _ ⟨q, hq, rfl⟩, ?_⟩
      rw [smul_smul, mul_one_div_cancel hw_pos.ne', one_smul]
    let pA := R.apply a₁
    let qA := R.apply b₁
    have hpA : pA ∈ S'' := Finset.mem_image_of_mem _ ha₁
    have hqA : qA ∈ S'' := Finset.mem_image_of_mem _ hb₁
    have hab₁' : (b₁ - a₁).1 = (w : ℤ) := by
      have h1 : dot (1, 0) (b₁ - a₁) = (w : ℤ) := by rw [hab₁, hw_e1]
      rwa [dot_one_zero] at h1
    have hAx : (qA - pA).1 = (w : ℤ) := by
      dsimp only [pA, qA, R]
      split_ifs <;> {
        simp only [Prod.fst_sub, UnimodularMap.apply_fst, one_mul, zero_mul, add_zero]
        simpa [Prod.fst_sub] using hab₁'
      }
    have hAy : 0 ≤ (qA - pA).2 := by
      dsimp only [pA, qA, R]
      split_ifs with h
      · simp only [Prod.snd_sub, UnimodularMap.apply_snd, zero_mul, one_mul, zero_add]
        exact h
      · simp only [Prod.snd_sub, UnimodularMap.apply_snd, zero_mul, neg_mul, one_mul, zero_add]
        have : (b₁ - a₁).2 < 0 := lt_of_not_ge h
        simp only [Prod.snd_sub] at this
        omega
    obtain ⟨pB, hpB, qB, hqB, hBy⟩ := exists_pair_dot_sub_eq_dirWidth hS''ne (0, 1)
    rw [hdw_01] at hBy
    obtain ⟨pE, hpE, qE, hqE, hExy⟩ := exists_pair_dot_sub_eq_dirWidth hS''ne (1, -1)
    let r : ℝ := (w₂ : ℝ) / (w : ℝ)
    let a : ℝ := ((qA - pA).2 : ℝ) / (w : ℝ)
    let b : ℝ := ((qB - pB).1 : ℝ) / (w : ℝ)
    let e : ℝ := ((qE - pE).1 : ℝ) / (w : ℝ)
    let q : ℝ := -(((qE - pE).2 : ℝ) / (w : ℝ))
    have hA_mem : ((1 : ℝ), a) ∈ D := by
      convert hdiff_mem_D pA hpA qA hqA using 1
      ext
      · simp only [Prod.smul_fst, Prod.fst_sub, toReal_fst, smul_eq_mul]
        have h1 : (qA.1 : ℝ) - (pA.1 : ℝ) = (w : ℝ) := by exact_mod_cast hAx
        rw [h1]; field_simp
      · simp only [Prod.smul_snd, Prod.snd_sub, toReal_snd, smul_eq_mul, a]
        push_cast; ring
    have hB_mem : (b, r) ∈ D := by
      convert hdiff_mem_D pB hpB qB hqB using 1
      ext
      · simp only [Prod.smul_fst, Prod.fst_sub, toReal_fst, smul_eq_mul, b]
        push_cast; ring
      · simp only [Prod.smul_snd, Prod.snd_sub, toReal_snd, smul_eq_mul, r]
        have h2 : (qB.2 : ℝ) - (pB.2 : ℝ) = (w₂ : ℝ) := by
          have : dot (0, 1) (qB - pB) = (w₂ : ℤ) := hBy
          rw [dot_zero_one] at this
          simp only [Prod.snd_sub] at this
          exact_mod_cast this
        rw [h2]; ring
    have hE_mem : (e, -q) ∈ D := by
      convert hdiff_mem_D pE hpE qE hqE using 1
      ext
      · simp only [Prod.smul_fst, Prod.fst_sub, toReal_fst, smul_eq_mul, e]
        push_cast; ring
      · simp only [Prod.smul_snd, Prod.snd_sub, toReal_snd, smul_eq_mul, q, neg_neg]
        push_cast; ring
    have hr : 1 ≤ r := (one_le_div hw_pos).mpr (by exact_mod_cast hw_le_w2')
    have ha0 : 0 ≤ a := div_nonneg (by exact_mod_cast hAy) hw_pos.le
    have hb1 : b ≤ 1 := (div_le_one hw_pos).mpr (by
      have h1 := dot_sub_le_dirWidth (u := (1, 0)) hpB hqB
      rw [hdw_10, dot_one_zero] at h1
      exact_mod_cast h1)
    have he1 : e ≤ 1 := (div_le_one hw_pos).mpr (by
      have h1 := dot_sub_le_dirWidth (u := (1, 0)) hpE hqE
      rw [hdw_10, dot_one_zero] at h1
      exact_mod_cast h1)
    have hqe : r ≤ e + q := by
      have h1 : (w₂ : ℤ) ≤ dot (1, -1) (qE - pE) := by
        rw [hExy]; exact Int.ofNat_le.mpr hdw_1m1
      rw [dot_one_neg_one] at h1
      have h1r : (w₂ : ℝ) ≤ ((qE - pE).1 : ℝ) - ((qE - pE).2 : ℝ) := by exact_mod_cast h1
      have hdiv := div_le_div_of_nonneg_right h1r hw_pos.le
      rw [sub_div] at hdiv
      dsimp only [r, e, q]
      linarith
    have hq0 : 0 ≤ q := by linarith
    have hq_le : q ≤ r := by
      have h1 := dot_sub_le_dirWidth (u := (0, 1)) hqE hpE
      rw [hdw_01, dot_zero_one] at h1
      simp only [Prod.snd_sub] at h1
      have h1r : -((qE - pE).2 : ℝ) ≤ (w₂ : ℝ) := by
        have : -((qE - pE).2) ≤ (w₂ : ℤ) := by simp only [Prod.snd_sub]; omega
        exact_mod_cast this
      dsimp only [q, r]
      rw [← neg_div]
      exact div_le_div_of_nonneg_right h1r hw_pos.le
    have hthree := three_quarters_mem_symm_conv hr ha0 hb1 he1 hq0 hq_le hqe hD_conv hD_sym h0D
      hA_mem hB_mem hE_mem
    have hdiam_ge : (3 * w) / 4 ≤ latticeDiameter S'' := by
      have hfrom_v : ∀ v : ℤ × ℤ, IsPrimitive v →
          ((3 / 4 : ℝ) • toReal v) ∈ D → (3 * w) / 4 ≤ latticeDiameter S'' := by
        intro v hv hmemD
        obtain ⟨p₀, hp₀, q₀, hq₀, hdiff⟩ := hmemD
        have hdiff' : q₀ - p₀ = ((3 / 4 : ℝ) * (w : ℝ)) • toReal v := by
          rw [← hdiff, smul_smul]; ring_nf
        obtain ⟨a₀, ha₀, hshift⟩ := exists_mem_shift_mem_convexHull_of_sub_mem hv
          (by positivity) hp₀ hq₀ hdiff'
        have hle_t : (((3 * w) / 4 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * (w : ℝ) := by
          have hnat : 4 * ((3 * w) / 4) ≤ 3 * w := Nat.mul_div_le (3 * w) 4
          have hr' : (4 : ℝ) * (((3 * w) / 4 : ℕ) : ℝ) ≤ (3 : ℝ) * (w : ℝ) := by exact_mod_cast hnat
          linarith
        rcases hshift with hplus | hminus
        · exact le_latticeDiameter_of_shift_mem_convexHull hS''dc ha₀ hv.ne_zero hle_t hplus
        · have hneg : -v ≠ 0 := neg_ne_zero.mpr hv.ne_zero
          have hminus' : toReal a₀ + ((3 / 4 : ℝ) * (w : ℝ)) • toReal (-v) ∈
              convexHull ℝ (toReal '' (S'' : Set (ℤ × ℤ))) := by
            simpa only [toReal_neg, smul_neg, sub_eq_add_neg] using hminus
          exact le_latticeDiameter_of_shift_mem_convexHull hS''dc ha₀ hneg hle_t hminus'
      rcases hthree with h1 | h2 | h3
      · exact hfrom_v (1, 0) (by rw [isPrimitive_iff]; decide) (by simpa [toReal_mk] using h1)
      · exact hfrom_v (0, 1) (by rw [isPrimitive_iff]; decide) (by simpa [toReal_mk] using h2)
      · exact hfrom_v (1, 1) (by rw [isPrimitive_iff]; decide) (by simpa [toReal_mk] using h3)
    rw [hd''] at hdiam_ge
    omega

/-- **Lemma 3 (`l:Barany`, `main.tex:402-404`, Bárány–Füredi 2001)** (real-floor form):
for every digital convex set `S`, `(w(S) : ℤ) ≤ ⌊(4 / 3 : ℝ) * d(S)⌋ + 1`. -/
theorem barany_furedi_width_le_floor {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S) :
    (latticeWidth S : ℤ) ≤ ⌊(4 / 3 : ℝ) * (latticeDiameter S : ℝ)⌋ + 1 := by
  have hnat := barany_furedi_width_le hS
  have hfloor : (((4 * latticeDiameter S) / 3 : ℕ) : ℤ) ≤
      ⌊(4 / 3 : ℝ) * (latticeDiameter S : ℝ)⌋ := by
    rw [Int.le_floor]
    have hmul : 3 * ((4 * latticeDiameter S) / 3) ≤ 4 * latticeDiameter S :=
      Nat.mul_div_le _ 3
    have hr : (3 : ℝ) * (((4 * latticeDiameter S) / 3 : ℕ) : ℝ) ≤
        (4 : ℝ) * (latticeDiameter S : ℝ) := by exact_mod_cast hmul
    simp only [Int.cast_natCast]
    linarith
  omega

/-! ### Sharpness of Bárány–Füredi for every `d ≥ 1` and boundary note at `d = 0` -/

/-- **Boundary note for Lemma 3 (`l:Barany`, `main.tex:402-404`)**: at diameter `d = 0`, every
digital convex set has `|S| ≤ 1` and hence `w(S) = 0 < 1 = ⌊(4/3) · 0⌋ + 1`, so the tightness
claim holds for all `d ≥ 1` and cannot be attained at `d = 0`. -/
theorem barany_furedi_sharp_fails_zero {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S)
    (hd : latticeDiameter S = 0) :
    latticeWidth S = 0 := by
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hne
    have hgcd := gcd_sub_le_latticeDiameter hS ha hb
    rw [hd] at hgcd
    have h0 : Nat.gcd (b.1 - a.1).natAbs (b.2 - a.2).natAbs = 0 := by omega
    have h1 : b.1 - a.1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).1
    have h2 : b.2 - a.2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).2
    exact hne (Prod.ext (by omega) (by omega))
  have hle : latticeWidth S ≤ dirWidth S (1, 0) := latticeWidth_le_dirWidth S (by decide)
  have hdw0 : dirWidth S (1, 0) ≤ 0 := by
    rw [dirWidth_le_iff]
    intro a ha b hb
    have hab : a = b := Finset.card_le_one.mp hcard a ha b hb
    subst hab
    rw [sub_self, dot_zero_right]
    exact le_rfl
  omega

/-- Lattice points of the convex triangle `conv{(0, 0), (a, b), (c, e)}` with
`a * e - b * c > 0`. -/
private def latticeTriangle (a b c e : ℤ) : Finset (ℤ × ℤ) :=
  let box := Finset.Icc 0 (max a c) ×ˢ Finset.Icc 0 (max b e)
  box.filter (fun p ↦
    0 ≤ e * p.1 - c * p.2 ∧
    0 ≤ a * p.2 - b * p.1 ∧
    (e * p.1 - c * p.2) + (a * p.2 - b * p.1) ≤ a * e - b * c)

private theorem isDigitalConvex_latticeTriangle {a b c e : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hdet : 0 < a * e - b * c) :
    IsDigitalConvex (latticeTriangle a b c e) := by
  rw [isDigitalConvex_iff_exists_convex]
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ |
    0 ≤ (e : ℝ) * p.1 - (c : ℝ) * p.2 ∧
    0 ≤ (a : ℝ) * p.2 - (b : ℝ) * p.1 ∧
    ((e : ℝ) * p.1 - (c : ℝ) * p.2) + ((a : ℝ) * p.2 - (b : ℝ) * p.1) ≤
      (a : ℝ) * (e : ℝ) - (b : ℝ) * (c : ℝ)}
  refine ⟨K, ?_, ?_⟩
  · rintro p ⟨hp1, hp2, hp3⟩ q ⟨hq1, hq2, hq3⟩ s t hs ht hst
    simp only [K, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · have hcomb : (e : ℝ) * (s * p.1 + t * q.1) - (c : ℝ) * (s * p.2 + t * q.2) =
          s * ((e : ℝ) * p.1 - (c : ℝ) * p.2) + t * ((e : ℝ) * q.1 - (c : ℝ) * q.2) := by ring
      rw [hcomb]; nlinarith only [hs, ht, hp1, hq1]
    · have hcomb : (a : ℝ) * (s * p.2 + t * q.2) - (b : ℝ) * (s * p.1 + t * q.1) =
          s * ((a : ℝ) * p.2 - (b : ℝ) * p.1) + t * ((a : ℝ) * q.2 - (b : ℝ) * q.1) := by ring
      rw [hcomb]; nlinarith only [hs, ht, hp2, hq2]
    · have hcomb :
          ((e : ℝ) * (s * p.1 + t * q.1) - (c : ℝ) * (s * p.2 + t * q.2)) +
          ((a : ℝ) * (s * p.2 + t * q.2) - (b : ℝ) * (s * p.1 + t * q.1)) =
          s * (((e : ℝ) * p.1 - (c : ℝ) * p.2) + ((a : ℝ) * p.2 - (b : ℝ) * p.1)) +
          t * (((e : ℝ) * q.1 - (c : ℝ) * q.2) + ((a : ℝ) * q.2 - (b : ℝ) * q.1)) := by ring
      rw [hcomb]
      have hsp := mul_le_mul_of_nonneg_left hp3 hs
      have htq := mul_le_mul_of_nonneg_left hq3 ht
      have hsum : s * ((a : ℝ) * (e : ℝ) - (b : ℝ) * (c : ℝ)) +
          t * ((a : ℝ) * (e : ℝ) - (b : ℝ) * (c : ℝ)) =
          (a : ℝ) * (e : ℝ) - (b : ℝ) * (c : ℝ) := by
        rw [← add_mul, hst, one_mul]
      linarith
  · intro z
    simp only [K, latticeTriangle, Set.mem_ofPred_eq, toReal_fst, toReal_snd, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1z : 0 ≤ e * z.1 - c * z.2 := by exact_mod_cast h1
      have h2z : 0 ≤ a * z.2 - b * z.1 := by exact_mod_cast h2
      have h3z : (e * z.1 - c * z.2) + (a * z.2 - b * z.1) ≤ a * e - b * c := by
        exact_mod_cast h3
      have hzx0 : 0 ≤ z.1 := by
        have h : (a * e - b * c) * z.1 =
            a * (e * z.1 - c * z.2) + c * (a * z.2 - b * z.1) := by ring
        nlinarith only [h, hdet, ha, hc, h1z, h2z]
      have hzy0 : 0 ≤ z.2 := by
        have h : (a * e - b * c) * z.2 =
            b * (e * z.1 - c * z.2) + e * (a * z.2 - b * z.1) := by ring
        nlinarith only [h, hdet, hb, he, h1z, h2z]
      have hzx1 : z.1 ≤ max a c := by
        have h : (a * e - b * c) * z.1 =
            a * (e * z.1 - c * z.2) + c * (a * z.2 - b * z.1) := by ring
        rcases le_total a c with hac | hca
        · rw [max_eq_right hac]
          have hle1 : a * (e * z.1 - c * z.2) ≤ c * (e * z.1 - c * z.2) :=
            mul_le_mul_of_nonneg_right hac h1z
          have hle2 : c * ((e * z.1 - c * z.2) + (a * z.2 - b * z.1)) ≤ c * (a * e - b * c) :=
            mul_le_mul_of_nonneg_left h3z hc
          nlinarith only [h, hdet, hle1, hle2]
        · rw [max_eq_left hca]
          have hle1 : c * (a * z.2 - b * z.1) ≤ a * (a * z.2 - b * z.1) :=
            mul_le_mul_of_nonneg_right hca h2z
          have hle2 : a * ((e * z.1 - c * z.2) + (a * z.2 - b * z.1)) ≤ a * (a * e - b * c) :=
            mul_le_mul_of_nonneg_left h3z ha
          nlinarith only [h, hdet, hle1, hle2]
      have hzy1 : z.2 ≤ max b e := by
        have h : (a * e - b * c) * z.2 =
            b * (e * z.1 - c * z.2) + e * (a * z.2 - b * z.1) := by ring
        rcases le_total b e with hbe | heb
        · rw [max_eq_right hbe]
          have hle1 : b * (e * z.1 - c * z.2) ≤ e * (e * z.1 - c * z.2) :=
            mul_le_mul_of_nonneg_right hbe h1z
          have hle2 : e * ((e * z.1 - c * z.2) + (a * z.2 - b * z.1)) ≤ e * (a * e - b * c) :=
            mul_le_mul_of_nonneg_left h3z he
          nlinarith only [h, hdet, hle1, hle2]
        · rw [max_eq_left heb]
          have hle1 : e * (a * z.2 - b * z.1) ≤ b * (a * z.2 - b * z.1) :=
            mul_le_mul_of_nonneg_right heb h2z
          have hle2 : b * ((e * z.1 - c * z.2) + (a * z.2 - b * z.1)) ≤ b * (a * e - b * c) :=
            mul_le_mul_of_nonneg_left h3z hb
          nlinarith only [h, hdet, hle1, hle2]
      exact ⟨⟨⟨hzx0, hzx1⟩, ⟨hzy0, hzy1⟩⟩, h1z, h2z, h3z⟩
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- Family C extremal triangle for `d = 3 k + 1`: `conv{(0,0), (4k+2, 2k+1), (2k+1, 4k+2)} ∩ ℤ²`
has `d(S) = 3k + 1` and `w(S) = 4k + 2`. -/
private theorem barany_furedi_sharp_mod1 (k : ℕ) :
    ∃ S : Finset (ℤ × ℤ), IsDigitalConvex S ∧
      latticeDiameter S = 3 * k + 1 ∧ latticeWidth S = 4 * k + 2 := by
  let m : ℤ := 2 * (k : ℤ) + 1
  have hm : 1 ≤ m := by omega
  let S := latticeTriangle (2 * m) m m (2 * m)
  have hdc : IsDigitalConvex S :=
    isDigitalConvex_latticeTriangle (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  have hmemS : ∀ p : ℤ × ℤ, p ∈ S ↔ 0 ≤ 2 * p.1 - p.2 ∧ 0 ≤ 2 * p.2 - p.1 ∧ p.1 + p.2 ≤ 3 * m := by
    intro p
    simp only [S, latticeTriangle, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨by nlinarith only [hm, h1], by nlinarith only [hm, h2], by nlinarith only [hm, h3]⟩
    · rintro ⟨h1, h2, h3⟩
      have hmax : max (2 * m) m = 2 * m := max_eq_left (by omega)
      have hmax' : max m (2 * m) = 2 * m := max_eq_right (by omega)
      rw [hmax, hmax']
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        by nlinarith only [hm, h1], by nlinarith only [hm, h2], by nlinarith only [hm, h3]⟩
  have h00 : (0, 0) ∈ S := (hmemS _).mpr ⟨by omega, by omega, by omega⟩
  have hV1 : (2 * m, m) ∈ S := (hmemS _).mpr ⟨by omega, by omega, by omega⟩
  have hV2 : (m, 2 * m) ∈ S := (hmemS _).mpr ⟨by omega, by omega, by omega⟩
  refine ⟨S, hdc, ?_, ?_⟩
  · apply le_antisymm
    · rw [latticeDiameter_eq_sup_gcd hdc, Finset.sup_le_iff]
      intro ab hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨ha1, ha2, ha3⟩ := (hmemS ab.1).mp ha
      obtain ⟨hb1, hb2, hb3⟩ := (hmemS ab.2).mp hb
      let g := Nat.gcd (ab.2.1 - ab.1.1).natAbs (ab.2.2 - ab.1.2).natAbs
      by_cases hg0 : g = 0
      · omega
      · obtain ⟨dx, hdx⟩ : (g : ℤ) ∣ (ab.2.1 - ab.1.1) :=
          Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
        obtain ⟨dy, hdy⟩ : (g : ℤ) ∣ (ab.2.2 - ab.1.2) :=
          Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
        have hgx : g * dx.natAbs ≤ 2 * (2 * k + 1) := by
          have : (ab.2.1 - ab.1.1).natAbs = g * dx.natAbs := by
            rw [hdx, Int.natAbs_mul, Int.natAbs_natCast]
          omega
        have hgy : g * dy.natAbs ≤ 2 * (2 * k + 1) := by
          have : (ab.2.2 - ab.1.2).natAbs = g * dy.natAbs := by
            rw [hdy, Int.natAbs_mul, Int.natAbs_natCast]
          omega
        have hgxy : g * (dx - dy).natAbs ≤ 2 * (2 * k + 1) := by
          have hsub : (ab.2.1 - ab.1.1) - (ab.2.2 - ab.1.2) = (g : ℤ) * (dx - dy) := by
            rw [hdx, hdy]; ring
          have : ((ab.2.1 - ab.1.1) - (ab.2.2 - ab.1.2)).natAbs = g * (dx - dy).natAbs := by
            rw [hsub, Int.natAbs_mul, Int.natAbs_natCast]
          omega
        by_cases hbig : 2 ≤ dx.natAbs ∨ 2 ≤ dy.natAbs ∨ 2 ≤ (dx - dy).natAbs
        · rcases hbig with h | h | h
          · have : g * 2 ≤ g * dx.natAbs := Nat.mul_le_mul_left g h; omega
          · have : g * 2 ≤ g * dy.natAbs := Nat.mul_le_mul_left g h; omega
          · have : g * 2 ≤ g * (dx - dy).natAbs := Nat.mul_le_mul_left g h; omega
        · have hcases : (dy = 0 ∧ (dx = 1 ∨ dx = -1)) ∨ (dx = 0 ∧ (dy = 1 ∨ dy = -1)) ∨
              (dx = 1 ∧ dy = 1) ∨ (dx = -1 ∧ dy = -1) := by
            by_contra hnot
            have h0 : dx = 0 ∧ dy = 0 := by omega
            have h1 : ab.2.1 - ab.1.1 = 0 := by rw [hdx, h0.1, mul_zero]
            have h2 : ab.2.2 - ab.1.2 = 0 := by rw [hdy, h0.2, mul_zero]
            have : g = 0 := by simp [g, h1, h2]
            exact hg0 this
          rcases hcases with ⟨rfl, hdx1⟩ | ⟨rfl, hdy1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hy : ab.2.2 = ab.1.2 := by rw [mul_zero] at hdy; omega
            have hgx' : (ab.2.1 - ab.1.1).natAbs = g := by
              rcases hdx1 with rfl | rfl <;> simp [hdx]
            omega
          · have hx : ab.2.1 = ab.1.1 := by rw [mul_zero] at hdx; omega
            have hgy' : (ab.2.2 - ab.1.2).natAbs = g := by
              rcases hdy1 with rfl | rfl <;> simp [hdy]
            omega
          · have h1 : ab.2.1 - ab.1.1 = (g : ℤ) := by simpa using hdx
            have h2 : ab.2.2 - ab.1.2 = (g : ℤ) := by simpa using hdy
            omega
          · have h1 : ab.2.1 - ab.1.1 = -(g : ℤ) := by simpa using hdx
            have h2 : ab.2.2 - ab.1.2 = -(g : ℤ) := by simpa using hdy
            omega
    · have hL : (((k : ℤ) + 1), m) ∈ S := (hmemS _).mpr ⟨by omega, by omega, by omega⟩
      have hgcd := gcd_sub_le_latticeDiameter hdc hL hV1
      simp only at hgcd
      have hval : Nat.gcd (2 * m - ((k : ℤ) + 1)).natAbs (m - m).natAbs = 3 * k + 1 := by
        simp only [sub_self, Int.natAbs_zero, Nat.gcd_zero_right]
        omega
      omega
  · apply le_antisymm
    · calc latticeWidth S ≤ dirWidth S (1, 0) := latticeWidth_le_dirWidth S (by decide)
        _ ≤ 4 * k + 2 := by
          rw [dirWidth_le_iff]
          intro a ha b hb
          obtain ⟨ha1, ha2, ha3⟩ := (hmemS a).mp ha
          obtain ⟨hb1, hb2, hb3⟩ := (hmemS b).mp hb
          rw [dot_one_zero]
          simp only [Prod.fst_sub]
          omega
    · obtain ⟨u, hu, hwu⟩ := exists_dirWidth_eq_latticeWidth S
      rw [← hwu]
      have h1 := dot_sub_le_dirWidth (u := u) h00 hV1
      have h1' := dot_sub_le_dirWidth (u := u) hV1 h00
      have h2 := dot_sub_le_dirWidth (u := u) h00 hV2
      have h2' := dot_sub_le_dirWidth (u := u) hV2 h00
      have h3 := dot_sub_le_dirWidth (u := u) hV2 hV1
      have h3' := dot_sub_le_dirWidth (u := u) hV1 hV2
      simp only [dot_eq_sum, Prod.fst_sub, Prod.snd_sub, sub_zero,
        zero_sub] at h1 h1' h2 h2' h3 h3'
      have hu_ne : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hu (Prod.ext h.1 h.2)
      have hmax2 : 2 ≤ (2 * u.1 + u.2).natAbs ∨ 2 ≤ (u.1 + 2 * u.2).natAbs ∨
          2 ≤ (u.1 - u.2).natAbs := by omega
      have hm' : m.natAbs = 2 * k + 1 := by omega
      rcases hmax2 with h | h | h
      · have habs : (m * (2 * u.1 + u.2)).natAbs ≤ dirWidth S u := by
          have : m * (2 * u.1 + u.2) ≤ (dirWidth S u : ℤ) ∧
              -(m * (2 * u.1 + u.2)) ≤ (dirWidth S u : ℤ) := ⟨by linarith, by linarith⟩
          omega
        rw [Int.natAbs_mul, hm'] at habs
        nlinarith only [h, habs]
      · have habs : (m * (u.1 + 2 * u.2)).natAbs ≤ dirWidth S u := by
          have : m * (u.1 + 2 * u.2) ≤ (dirWidth S u : ℤ) ∧
              -(m * (u.1 + 2 * u.2)) ≤ (dirWidth S u : ℤ) := ⟨by linarith, by linarith⟩
          omega
        rw [Int.natAbs_mul, hm'] at habs
        nlinarith only [h, habs]
      · have habs : (m * (u.1 - u.2)).natAbs ≤ dirWidth S u := by
          have : m * (u.1 - u.2) ≤ (dirWidth S u : ℤ) ∧
              -(m * (u.1 - u.2)) ≤ (dirWidth S u : ℤ) := ⟨by linarith, by linarith⟩
          omega
        rw [Int.natAbs_mul, hm'] at habs
        nlinarith only [h, habs]

/-- Helper for Family B: given two points `p, q` in the Family B triangle, their horizontal,
vertical, and main-diagonal lattice-step distance is at most `(3 m + 1) / 2`. -/
private theorem familyB_axis_bound {m : ℕ} (hm_pos : 1 ≤ m) {p q : ℤ × ℤ}
    (hp1 : 0 ≤ (2 * (m : ℤ) + 1) * p.1 - ((m : ℤ) + 1) * p.2)
    (hp2 : 0 ≤ (2 * (m : ℤ) + 1) * p.2 - (m : ℤ) * p.1)
    (hq1 : 0 ≤ (2 * (m : ℤ) + 1) * q.1 - ((m : ℤ) + 1) * q.2)
    (hq2 : 0 ≤ (2 * (m : ℤ) + 1) * q.2 - (m : ℤ) * q.1)
    (hq3 : ((m : ℤ) + 1) * q.1 + (m : ℤ) * q.2 ≤ 3 * (m : ℤ) * (m : ℤ) + 3 * (m : ℤ) + 1)
    (hqx : q.1 ≤ 2 * (m : ℤ) + 1) (hqy : q.2 ≤ 2 * (m : ℤ) + 1) :
    (p.2 = q.2 → 2 * (q.1 - p.1) ≤ 3 * (m : ℤ) + 1) ∧
    (p.1 = q.1 → 2 * (q.2 - p.2) ≤ 3 * (m : ℤ) + 1) ∧
    (q.1 - p.1 = q.2 - p.2 → 2 * (q.2 - p.2) ≤ 3 * (m : ℤ) + 1) := by
  set mz : ℤ := (m : ℤ)
  have hm1 : 1 ≤ mz := Int.ofNat_le.mpr hm_pos
  set Δ : ℤ := 3 * mz * mz + 3 * mz + 1
  have hpoly1 : 2 * (Δ * (mz - 1)) ≤ mz * (2 * mz + 1) * (3 * mz + 1) := by
    have : mz * (2 * mz + 1) * (3 * mz + 1) - 2 * (Δ * (mz - 1)) = 5 * mz * mz + 5 * mz + 2 := by
      dsimp only [Δ]; ring
    nlinarith only [this, hm1]
  have hpoly2 : 2 * (Δ * mz) ≤ (mz + 1) * (2 * mz + 1) * (3 * mz + 1) := by
    have : (mz + 1) * (2 * mz + 1) * (3 * mz + 1) - 2 * (Δ * mz) = 5 * mz * mz + 4 * mz + 1 := by
      dsimp only [Δ]; ring
    nlinarith only [this, hm1]
  refine ⟨?_, ?_, ?_⟩
  · -- Horizontal: `p.2 = q.2`
    intro hy
    rcases lt_trichotomy p.2 mz with hlt | heq | hgt
    · have hid : mz * (2 * mz + 1) * (q.1 - p.1) =
          Δ * p.2 - (2 * mz + 1) * ((2 * mz + 1) * q.2 - mz * q.1) -
          mz * ((2 * mz + 1) * p.1 - (mz + 1) * p.2) := by
        rw [← hy]; dsimp only [Δ]; ring
      have hmul : mz * (2 * mz + 1) * (q.1 - p.1) ≤ Δ * (mz - 1) := by
        have hΔpos : 0 ≤ Δ := by dsimp only [Δ]; nlinarith only [hm1]
        have h1 : Δ * p.2 ≤ Δ * (mz - 1) := mul_le_mul_of_nonneg_left (by omega) hΔpos
        nlinarith only [hid, h1, hq2, hp1, hm1]
      have hcoef : 0 < mz * (2 * mz + 1) := by nlinarith only [hm1]
      nlinarith only [hmul, hpoly1, hcoef]
    · have hlo : mz + 1 ≤ 2 * p.1 := by
        by_contra hlt'
        have hp_le : 2 * p.1 ≤ mz := by omega
        have h1' : (mz + 1) * mz ≤ (2 * mz + 1) * p.1 := by rw [heq] at hp1; linarith
        nlinarith only [h1', hp_le, hm1]
      omega
    · have hid : (mz + 1) * (2 * mz + 1) * (q.1 - p.1) =
          Δ * (2 * mz + 1 - p.2) - (2 * mz + 1) * (Δ - ((mz + 1) * q.1 + mz * q.2)) -
          (mz + 1) * ((2 * mz + 1) * p.1 - (mz + 1) * p.2) := by
        rw [← hy]; dsimp only [Δ]; ring
      have hmul : (mz + 1) * (2 * mz + 1) * (q.1 - p.1) ≤ Δ * mz := by
        have hΔpos : 0 ≤ Δ := by dsimp only [Δ]; nlinarith only [hm1]
        have h1 : Δ * (2 * mz + 1 - p.2) ≤ Δ * mz := mul_le_mul_of_nonneg_left (by omega) hΔpos
        nlinarith only [hid, h1, hq3, hp1, hm1]
      have hcoef : 0 < (mz + 1) * (2 * mz + 1) := by nlinarith only [hm1]
      nlinarith only [hmul, hpoly2, hcoef]
  · -- Vertical: `p.1 = q.1`
    intro hx
    rcases lt_trichotomy p.1 (mz + 1) with hlt | heq | hgt
    · have hid : (mz + 1) * (2 * mz + 1) * (q.2 - p.2) =
          Δ * p.1 - (2 * mz + 1) * ((2 * mz + 1) * q.1 - (mz + 1) * q.2) -
          (mz + 1) * ((2 * mz + 1) * p.2 - mz * p.1) := by
        rw [← hx]; dsimp only [Δ]; ring
      have hmul : (mz + 1) * (2 * mz + 1) * (q.2 - p.2) ≤ Δ * mz := by
        have hΔpos : 0 ≤ Δ := by dsimp only [Δ]; nlinarith only [hm1]
        have h1 : Δ * p.1 ≤ Δ * mz := mul_le_mul_of_nonneg_left (by omega) hΔpos
        nlinarith only [hid, h1, hq1, hp2, hm1]
      have hcoef : 0 < (mz + 1) * (2 * mz + 1) := by nlinarith only [hm1]
      nlinarith only [hmul, hpoly2, hcoef]
    · have hlo : mz + 1 ≤ 2 * p.2 := by
        by_contra hlt'
        have hp_le : 2 * p.2 ≤ mz := by omega
        have h2' : mz * (mz + 1) ≤ (2 * mz + 1) * p.2 := by rw [heq] at hp2; linarith
        nlinarith only [h2', hp_le, hm1]
      omega
    · have hid : mz * (2 * mz + 1) * (q.2 - p.2) =
          Δ * (2 * mz + 1 - p.1) - (2 * mz + 1) * (Δ - ((mz + 1) * q.1 + mz * q.2)) -
          mz * ((2 * mz + 1) * p.2 - mz * p.1) := by
        rw [← hx]; dsimp only [Δ]; ring
      have hmul : mz * (2 * mz + 1) * (q.2 - p.2) ≤ Δ * (mz - 1) := by
        have hΔpos : 0 ≤ Δ := by dsimp only [Δ]; nlinarith only [hm1]
        have h1 : Δ * (2 * mz + 1 - p.1) ≤ Δ * (mz - 1) :=
          mul_le_mul_of_nonneg_left (by omega) hΔpos
        nlinarith only [hid, h1, hq3, hp2, hm1]
      have hcoef : 0 < mz * (2 * mz + 1) := by nlinarith only [hm1]
      nlinarith only [hmul, hpoly1, hcoef]
  · -- Diagonal: `q.1 - p.1 = q.2 - p.2`
    intro hdiag
    let c : ℤ := p.1 - p.2
    have hpx_eq : p.1 = p.2 + c := by dsimp only [c]; omega
    have hqx_eq : q.1 = q.2 + c := by dsimp only [c]; omega
    rcases lt_trichotomy c 0 with hlt | heq | hgt
    · have hid : mz * (2 * mz + 1) * (q.2 - p.2) =
          Δ * (mz + c) - mz * (Δ - ((mz + 1) * q.1 + mz * q.2)) -
          (2 * mz + 1) * ((2 * mz + 1) * p.1 - (mz + 1) * p.2) := by
        rw [hpx_eq, hqx_eq]; dsimp only [Δ]; ring
      have hmul : mz * (2 * mz + 1) * (q.2 - p.2) ≤ Δ * (mz - 1) := by
        have hΔpos : 0 ≤ Δ := by dsimp only [Δ]; nlinarith only [hm1]
        have h1 : Δ * (mz + c) ≤ Δ * (mz - 1) := mul_le_mul_of_nonneg_left (by omega) hΔpos
        nlinarith only [hid, h1, hq3, hp1, hm1]
      have hcoef : 0 < mz * (2 * mz + 1) := by nlinarith only [hm1]
      nlinarith only [hmul, hpoly1, hcoef]
    · have hp2_nn : 0 ≤ p.2 := by
        have : (2 * mz + 1) * p.2 - mz * (p.2 + c) = (mz + 1) * p.2 - mz * c := by ring
        rw [hpx_eq] at hp2; rw [heq] at this hp2
        nlinarith only [hp2, hm1]
      have hq2_le : (2 * mz + 1) * q.2 ≤ Δ := by
        rw [hqx_eq, heq, add_zero] at hq3
        linarith
      have hbound : (2 * mz + 1) * (q.2 - p.2) ≤ Δ := by nlinarith only [hp2_nn, hq2_le, hm1]
      by_contra hgt'
      have hge : 3 * mz + 2 ≤ 2 * (q.2 - p.2) := by omega
      have h1 : (2 * mz + 1) * (3 * mz + 2) ≤ 2 * Δ := by nlinarith only [hbound, hge, hm1]
      dsimp only [Δ] at h1
      nlinarith only [h1, hm1]
    · have hid : (mz + 1) * (2 * mz + 1) * (q.2 - p.2) =
          Δ * (mz + 1 - c) - (mz + 1) * (Δ - ((mz + 1) * q.1 + mz * q.2)) -
          (2 * mz + 1) * ((2 * mz + 1) * p.2 - mz * p.1) := by
        rw [hpx_eq, hqx_eq]; dsimp only [Δ]; ring
      have hmul : (mz + 1) * (2 * mz + 1) * (q.2 - p.2) ≤ Δ * mz := by
        have hΔpos : 0 ≤ Δ := by dsimp only [Δ]; nlinarith only [hm1]
        have h1 : Δ * (mz + 1 - c) ≤ Δ * mz := mul_le_mul_of_nonneg_left (by omega) hΔpos
        nlinarith only [hid, h1, hq3, hp2, hm1]
      have hcoef : 0 < (mz + 1) * (2 * mz + 1) := by nlinarith only [hm1]
      nlinarith only [hmul, hpoly2, hcoef]

/-- Family B extremal triangle for `m ≥ 1`: `conv{(0,0), (2m+1, m), (m+1, 2m+1)} ∩ ℤ²` has
`d(S) = (3 m + 1) / 2` and `w(S) = 2 m + 1`. -/
private theorem barany_furedi_sharp_familyB {m : ℕ} (hm_pos : 1 ≤ m) :
    ∃ S : Finset (ℤ × ℤ), IsDigitalConvex S ∧
      latticeDiameter S = (3 * m + 1) / 2 ∧ latticeWidth S = 2 * m + 1 := by
  let mz : ℤ := (m : ℤ)
  have hm1 : 1 ≤ mz := Int.ofNat_le.mpr hm_pos
  let Δ : ℤ := 3 * mz * mz + 3 * mz + 1
  let S := latticeTriangle (2 * mz + 1) mz (mz + 1) (2 * mz + 1)
  have hdet_eq : (2 * mz + 1) * (2 * mz + 1) - mz * (mz + 1) = Δ := by dsimp only [Δ]; ring
  have hdc : IsDigitalConvex S :=
    isDigitalConvex_latticeTriangle (by omega) (by omega) (by omega) (by omega) (by nlinarith)
  have hmemS : ∀ p : ℤ × ℤ, p ∈ S ↔
      0 ≤ (2 * mz + 1) * p.1 - (mz + 1) * p.2 ∧
      0 ≤ (2 * mz + 1) * p.2 - mz * p.1 ∧
      (mz + 1) * p.1 + mz * p.2 ≤ Δ := by
    intro p
    simp only [S, latticeTriangle, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hsum_eq :
        ((2 * mz + 1) * p.1 - (mz + 1) * p.2) + ((2 * mz + 1) * p.2 - mz * p.1) =
          (mz + 1) * p.1 + mz * p.2 := by ring
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨h1, h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have hmax1 : max (2 * mz + 1) (mz + 1) = 2 * mz + 1 := max_eq_left (by omega)
      have hmax2 : max mz (2 * mz + 1) = 2 * mz + 1 := max_eq_right (by omega)
      rw [hmax1, hmax2]
      have hΔpos : 0 < Δ := by dsimp only [Δ]; nlinarith only [hm1]
      have hx0 : 0 ≤ p.1 := by
        have h : Δ * p.1 = (2 * mz + 1) * ((2 * mz + 1) * p.1 - (mz + 1) * p.2) +
            (mz + 1) * ((2 * mz + 1) * p.2 - mz * p.1) := by dsimp only [Δ]; ring
        nlinarith only [h, hΔpos, hm1, h1, h2]
      have hy0 : 0 ≤ p.2 := by
        have h : Δ * p.2 = mz * ((2 * mz + 1) * p.1 - (mz + 1) * p.2) +
            (2 * mz + 1) * ((2 * mz + 1) * p.2 - mz * p.1) := by dsimp only [Δ]; ring
        nlinarith only [h, hΔpos, hm1, h1, h2]
      have hx1 : p.1 ≤ 2 * mz + 1 := by
        have h : Δ * p.1 = (2 * mz + 1) * ((2 * mz + 1) * p.1 - (mz + 1) * p.2) +
            (mz + 1) * ((2 * mz + 1) * p.2 - mz * p.1) := by dsimp only [Δ]; ring
        nlinarith only [h, hsum_eq, hΔpos, hm1, h1, h2, h3]
      have hy1 : p.2 ≤ 2 * mz + 1 := by
        have h : Δ * p.2 = mz * ((2 * mz + 1) * p.1 - (mz + 1) * p.2) +
            (2 * mz + 1) * ((2 * mz + 1) * p.2 - mz * p.1) := by dsimp only [Δ]; ring
        nlinarith only [h, hsum_eq, hΔpos, hm1, h1, h2, h3]
      exact ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, h1, h2, by linarith⟩
  have h00 : (0, 0) ∈ S := (hmemS _).mpr
    ⟨by omega, by omega, by dsimp only [Δ]; nlinarith only [hm1]⟩
  have hV1 : (2 * mz + 1, mz) ∈ S := (hmemS _).mpr
    ⟨by nlinarith only [hm1], by nlinarith only [hm1], by dsimp only [Δ]; nlinarith only [hm1]⟩
  have hV2 : (mz + 1, 2 * mz + 1) ∈ S := (hmemS _).mpr
    ⟨by nlinarith only [hm1], by nlinarith only [hm1], by dsimp only [Δ]; nlinarith only [hm1]⟩
  have hbounds : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ 2 * mz + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * mz + 1 ∧
      -mz ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ mz + 1 := by
    intro p hp
    have hbox := (Finset.mem_filter.mp hp).1
    obtain ⟨hx_mem, hy_mem⟩ := Finset.mem_product.mp hbox
    obtain ⟨hx0, hx1⟩ := Finset.mem_Icc.mp hx_mem
    obtain ⟨hy0, hy1⟩ := Finset.mem_Icc.mp hy_mem
    rw [max_eq_left (by omega : mz + 1 ≤ 2 * mz + 1)] at hx1
    rw [max_eq_right (by omega : mz ≤ 2 * mz + 1)] at hy1
    obtain ⟨h1, h2, _⟩ := (hmemS p).mp hp
    refine ⟨hx0, hx1, hy0, hy1, ?_, ?_⟩
    · have hid : (2 * mz + 1) * (p.1 - p.2) =
          ((2 * mz + 1) * p.1 - (mz + 1) * p.2) - mz * p.2 := by ring
      nlinarith only [hid, h1, hy1, hm1]
    · have hid : (2 * mz + 1) * (p.1 - p.2) =
          (mz + 1) * p.1 - ((2 * mz + 1) * p.2 - mz * p.1) := by ring
      nlinarith only [hid, h2, hx1, hm1]
  refine ⟨S, hdc, ?_, ?_⟩
  · apply le_antisymm
    · rw [latticeDiameter_eq_sup_gcd hdc, Finset.sup_le_iff]
      intro ab hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨ha1, ha2, ha3⟩ := (hmemS ab.1).mp ha
      obtain ⟨hb1, hb2, hb3⟩ := (hmemS ab.2).mp hb
      obtain ⟨hax0, hax1, hay0, hay1, haxy0, haxy1⟩ := hbounds ab.1 ha
      obtain ⟨hbx0, hbx1, hby0, hby1, hbxy0, hbxy1⟩ := hbounds ab.2 hb
      let g := Nat.gcd (ab.2.1 - ab.1.1).natAbs (ab.2.2 - ab.1.2).natAbs
      change g ≤ (3 * m + 1) / 2
      by_cases hg0 : g = 0
      · omega
      · obtain ⟨dx, hdx⟩ : (g : ℤ) ∣ (ab.2.1 - ab.1.1) :=
          Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
        obtain ⟨dy, hdy⟩ : (g : ℤ) ∣ (ab.2.2 - ab.1.2) :=
          Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
        have hgx : g * dx.natAbs ≤ 2 * m + 1 := by
          have h1 : (ab.2.1 - ab.1.1).natAbs = g * dx.natAbs := by
            rw [hdx, Int.natAbs_mul, Int.natAbs_natCast]
          omega
        have hgy : g * dy.natAbs ≤ 2 * m + 1 := by
          have h1 : (ab.2.2 - ab.1.2).natAbs = g * dy.natAbs := by
            rw [hdy, Int.natAbs_mul, Int.natAbs_natCast]
          omega
        have hgxy : g * (dx - dy).natAbs ≤ 2 * m + 1 := by
          have hsub : (ab.2.1 - ab.1.1) - (ab.2.2 - ab.1.2) = (g : ℤ) * (dx - dy) := by
            rw [hdx, hdy]; ring
          have h1 : ((ab.2.1 - ab.1.1) - (ab.2.2 - ab.1.2)).natAbs = g * (dx - dy).natAbs := by
            rw [hsub, Int.natAbs_mul, Int.natAbs_natCast]
          omega
        by_cases hbig : 2 ≤ dx.natAbs ∨ 2 ≤ dy.natAbs ∨ 2 ≤ (dx - dy).natAbs
        · rcases hbig with h | h | h
          · have : g * 2 ≤ g * dx.natAbs := Nat.mul_le_mul_left g h; omega
          · have : g * 2 ≤ g * dy.natAbs := Nat.mul_le_mul_left g h; omega
          · have : g * 2 ≤ g * (dx - dy).natAbs := Nat.mul_le_mul_left g h; omega
        · have hcases : (dy = 0 ∧ (dx = 1 ∨ dx = -1)) ∨ (dx = 0 ∧ (dy = 1 ∨ dy = -1)) ∨
              (dx = 1 ∧ dy = 1) ∨ (dx = -1 ∧ dy = -1) := by
            by_contra hnot
            have h0 : dx = 0 ∧ dy = 0 := by omega
            have h1 : ab.2.1 - ab.1.1 = 0 := by rw [hdx, h0.1, mul_zero]
            have h2 : ab.2.2 - ab.1.2 = 0 := by rw [hdy, h0.2, mul_zero]
            have : g = 0 := by simp [g, h1, h2]
            exact hg0 this
          have hfwd := familyB_axis_bound hm_pos ha1 ha2 hb1 hb2 hb3 hbx1 hby1
          have hbwd := familyB_axis_bound hm_pos hb1 hb2 ha1 ha2 ha3 hax1 hay1
          rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hy : ab.1.2 = ab.2.2 := by rw [mul_zero] at hdy; omega
            have h1 : ab.2.1 - ab.1.1 = (g : ℤ) := by simpa using hdx
            have := hfwd.1 hy
            omega
          · have hy : ab.2.2 = ab.1.2 := by rw [mul_zero] at hdy; omega
            have h1 : ab.1.1 - ab.2.1 = (g : ℤ) := by
              have : ab.2.1 - ab.1.1 = -(g : ℤ) := by simpa using hdx
              omega
            have := hbwd.1 hy
            omega
          · have hx : ab.1.1 = ab.2.1 := by rw [mul_zero] at hdx; omega
            have h2 : ab.2.2 - ab.1.2 = (g : ℤ) := by simpa using hdy
            have := hfwd.2.1 hx
            omega
          · have hx : ab.2.1 = ab.1.1 := by rw [mul_zero] at hdx; omega
            have h2 : ab.1.2 - ab.2.2 = (g : ℤ) := by
              have : ab.2.2 - ab.1.2 = -(g : ℤ) := by simpa using hdy
              omega
            have := hbwd.2.1 hx
            omega
          · have h1 : ab.2.1 - ab.1.1 = (g : ℤ) := by simpa using hdx
            have h2 : ab.2.2 - ab.1.2 = (g : ℤ) := by simpa using hdy
            have := hfwd.2.2 (by omega)
            omega
          · have h1 : ab.1.1 - ab.2.1 = (g : ℤ) := by
              have : ab.2.1 - ab.1.1 = -(g : ℤ) := by simpa using hdx
              omega
            have h2 : ab.1.2 - ab.2.2 = (g : ℤ) := by
              have : ab.2.2 - ab.1.2 = -(g : ℤ) := by simpa using hdy
              omega
            have := hbwd.2.2 (by omega)
            omega
    · let xL : ℤ := ((m / 2 + 1 : ℕ) : ℤ)
      have hxL_mem : (xL, mz) ∈ S := by
        rw [hmemS]
        refine ⟨?_, ?_, ?_⟩
        · have : mz + 1 ≤ 2 * xL := by dsimp only [xL, mz]; omega
          nlinarith only [this, hm1]
        · have : xL ≤ 2 * mz + 1 := by dsimp only [xL, mz]; omega
          nlinarith only [this, hm1]
        · dsimp only [Δ]
          have : xL ≤ 2 * mz + 1 := by dsimp only [xL, mz]; omega
          nlinarith only [this, hm1]
      have hgcd := gcd_sub_le_latticeDiameter hdc hxL_mem hV1
      simp only at hgcd
      have hval : Nat.gcd (2 * mz + 1 - xL).natAbs (mz - mz).natAbs = (3 * m + 1) / 2 := by
        simp only [sub_self, Int.natAbs_zero, Nat.gcd_zero_right]
        dsimp only [xL, mz]
        omega
      omega
  · apply le_antisymm
    · calc latticeWidth S ≤ dirWidth S (1, 0) := latticeWidth_le_dirWidth S (by decide)
        _ ≤ 2 * m + 1 := by
          rw [dirWidth_le_iff]
          intro a ha b hb
          obtain ⟨hax0, hax1, _, _, _, _⟩ := hbounds a ha
          obtain ⟨hbx0, hbx1, _, _, _, _⟩ := hbounds b hb
          rw [dot_one_zero]
          simp only [Prod.fst_sub]
          omega
    · obtain ⟨u, hu, hwu⟩ := exists_dirWidth_eq_latticeWidth S
      rw [← hwu]
      have h1 := dot_sub_le_dirWidth (u := u) h00 hV1
      have h1' := dot_sub_le_dirWidth (u := u) hV1 h00
      have h2 := dot_sub_le_dirWidth (u := u) h00 hV2
      have h2' := dot_sub_le_dirWidth (u := u) hV2 h00
      have h3 := dot_sub_le_dirWidth (u := u) hV2 hV1
      have h3' := dot_sub_le_dirWidth (u := u) hV1 hV2
      simp only [dot_eq_sum, Prod.fst_sub, Prod.snd_sub, sub_zero,
        zero_sub] at h1 h1' h2 h2' h3 h3'
      have hcast : ((2 * m + 1 : ℕ) : ℤ) = 2 * mz + 1 := by dsimp only [mz]; push_cast; ring
      rcases lt_trichotomy u.1 0 with hxlt | hx0 | hxgt
      · rcases lt_trichotomy u.2 0 with hylt | hy0 | hygt
        · have : 2 * mz + 1 ≤ (dirWidth S u : ℤ) := by nlinarith only [h1', hxlt, hylt, hm1]
          exact Int.ofNat_le.mp (by omega)
        · have : 2 * mz + 1 ≤ (dirWidth S u : ℤ) := by
            rw [hy0] at h1'; nlinarith only [h1', hxlt, hm1]
          exact Int.ofNat_le.mp (by omega)
        · have : 2 * mz + 1 ≤ (dirWidth S u : ℤ) := by nlinarith only [h3', hxlt, hygt, hm1]
          exact Int.ofNat_le.mp (by omega)
      · rcases lt_trichotomy u.2 0 with hylt | hy0 | hygt
        · have : 2 * mz + 1 ≤ (dirWidth S u : ℤ) := by
            rw [hx0] at h2'; nlinarith only [h2', hylt, hm1]
          exact Int.ofNat_le.mp (by omega)
        · exact absurd (Prod.ext hx0 hy0) hu
        · have : 2 * mz + 1 ≤ (dirWidth S u : ℤ) := by
            rw [hx0] at h2; nlinarith only [h2, hygt, hm1]
          exact Int.ofNat_le.mp (by omega)
      · rcases lt_trichotomy u.2 0 with hylt | hy0 | hygt
        · have : 2 * mz + 1 ≤ (dirWidth S u : ℤ) := by nlinarith only [h3, hxgt, hylt, hm1]
          exact Int.ofNat_le.mp (by omega)
        · have : 2 * mz + 1 ≤ (dirWidth S u : ℤ) := by
            rw [hy0] at h1; nlinarith only [h1, hxgt, hm1]
          exact Int.ofNat_le.mp (by omega)
        · have : 2 * mz + 1 ≤ (dirWidth S u : ℤ) := by nlinarith only [h1, hxgt, hygt, hm1]
          exact Int.ofNat_le.mp (by omega)

/-- **Lemma 3 (`l:Barany`, `main.tex:402-404`, Bárány–Füredi 2001)** (sharpness for every `d ≥ 1`):
for every positive lattice diameter `d ≥ 1`, there exists a digital convex set `S` with
`d(S) = d` and `w(S) = ⌊(4/3) d⌋ + 1`. -/
theorem barany_furedi_sharp {d : ℕ} (hd : 1 ≤ d) :
    ∃ S : Finset (ℤ × ℤ), IsDigitalConvex S ∧
      latticeDiameter S = d ∧ latticeWidth S = (4 * d) / 3 + 1 := by
  have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · let k := d / 3 - 1
    have hd_eq : d = 3 * k + 3 := by omega
    obtain ⟨S, hdc, hdS, hwS⟩ := barany_furedi_sharp_familyB (m := 2 * k + 2) (by omega)
    exact ⟨S, hdc, by omega, by omega⟩
  · let k := d / 3
    have hd_eq : d = 3 * k + 1 := by omega
    obtain ⟨S, hdc, hdS, hwS⟩ := barany_furedi_sharp_mod1 k
    exact ⟨S, hdc, by omega, by omega⟩
  · let k := d / 3
    have hd_eq : d = 3 * k + 2 := by omega
    obtain ⟨S, hdc, hdS, hwS⟩ := barany_furedi_sharp_familyB (m := 2 * k + 1) (by omega)
    exact ⟨S, hdc, by omega, by omega⟩

end Papers.arxiv_2004_07354
