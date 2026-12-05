module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Spectra of locally
   matrix algebras", arXiv:2011.08264, https://arxiv.org/abs/2011.08264. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08264.SaturatedDensity

import PaperLib.Analysis.OperatorAlgebraClassification.GlimmSupernatural
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Classification of Saturated Subsets of Steinitz Numbers

This module formalizes the boundary-separation analysis and classification theorems from Section 3
(`Classification of saturated subsets of ℕSN`) and Theorem `\label{Th_II.1.11_new}` of Oksana
Bezushchak, *Spectra of locally matrix algebras* (`arXiv:2011.08264`), building on
`Papers.arxiv_2011_08264.SaturatedDensity`:

* **Boundary separation (`Lem_II.1.8_new`)** (`satOpenSet_one_dyadic_eq_satClosedSet`,
  `not_lem_II_1_8_new`, `lem_II_1_8_new_of_finiteExponents`): standard-Lean-axioms refutation of
  the literal statement at `s = dyadicSupernatural`, `r = 1`, together with the sharp repair
  assuming finite prime exponents `∀ p, s p ≠ ⊤`.
* **Classification theorems** (`lem_II_1_9_new_sharp`, `lem_II_1_9_new`, `lem_II_1_10_new`,
  `th_II_1_11_new`): complete classification of all saturated subsets of `TauCeti.Supernatural`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2011.08264`, Sections 2–3):
  * `\label{Lem_II.1.8_new}` (`main.tex:292–299`) — `satOpenSet_one_dyadic_eq_satClosedSet`,
    `not_lem_II_1_8_new`, `lem_II_1_8_new_of_finiteExponents`.
  * `\label{Lem_II.1.9_new}` (`main.tex:303–311`) — `lem_II_1_9_new`, `lem_II_1_9_new_sharp`.
  * `\label{Lem_II.1.10_new}` (`main.tex:315–319`) — `lem_II_1_10_new`.
  * `\label{Th_II.1.11_new}` (`main.tex:145–152`, `main.tex:321`) — `th_II_1_11_new`.

## Formalization Notes

* `\label{Lem_II.1.8_new}` (`main.tex:292`): the lemma fails when `s` has an infinite prime
  exponent (for instance `s = 2^∞`, `u = v = 1`, `r' = 1`, `s' = 2^∞`, where
  `S⁺(1, 2^∞) = S(1, 2^∞)`), proved in `not_lem_II_1_8_new`; `lem_II_1_8_new_of_finiteExponents`
  establishes the sharp repair assuming `∀ p, s p ≠ ⊤`.
-/

public section

namespace Papers.arxiv_2011_08264

open TauCeti (Supernatural)
open TauCeti.Supernatural

section BoundaryAndClassification

/-- For the dyadic Steinitz number `2^∞`, `satOpenSet 1 2^∞ = satClosedSet 1 2^∞`. -/
theorem satOpenSet_one_dyadic_eq_satClosedSet :
    satOpenSet 1 dyadicSupernatural = satClosedSet 1 dyadicSupernatural := by
  ext t
  refine ⟨fun ⟨a, b, hb, hab, ht⟩ ↦ ⟨a, b, hb, hab.le, ht⟩, ?_⟩
  rintro ⟨a, b, hb, hab, rfl⟩
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let two : ℕ+ := ⟨2, by decide⟩
  have h2_mem : b * two ∈ omegaSet dyadicSupernatural := by
    rw [mem_omegaSet_iff, ofNat_mul]
    intro q
    rw [Supernatural.mul_apply]
    by_cases hq : q = p2
    · subst hq; rw [dyadicSupernatural_apply_two]; exact le_top
    · have hndvd : ¬ (q : ℕ) ∣ (two : ℕ) := fun hdvd ↦ hq (Subtype.ext
        (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left (Nat.Prime.ne_one q.2)))
      have h20 : ofNat two q = 0 := by
        rw [ofNat_apply_eq_factorization two q, Nat.factorization_eq_zero_of_not_dvd hndvd,
          Nat.cast_zero]
      rw [h20, add_zero]
      exact le_iff.mp hb q
  have hdiv2 : divNat dyadicSupernatural two = dyadicSupernatural := by
    ext q
    rw [divNat_apply]
    by_cases hq : q = p2
    · subst hq
      have h2p : ofNat two p2 = 1 := by
        rw [ofNat_apply_eq_factorization]
        change ((2 : ℕ).factorization 2 : ℕ∞) = 1
        rw [Nat.Prime.factorization_self Nat.prime_two, Nat.cast_one]
      dsimp only [p2]
      rw [dyadicSupernatural_apply_two, h2p]
      rfl
    · have hndvd : ¬ (q : ℕ) ∣ (two : ℕ) := fun hdvd ↦ hq (Subtype.ext
        (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left (Nat.Prime.ne_one q.2)))
      have h20 : ofNat two q = 0 := by
        rw [ofNat_apply_eq_factorization two q, Nat.factorization_eq_zero_of_not_dvd hndvd,
          Nat.cast_zero]
      rw [h20, tsub_zero]
  refine ⟨a, b * two, h2_mem, ?_, ?_⟩
  · have hcast : (((b * two : ℕ+) : ℕ) : ℝ) = ((b : ℕ) : ℝ) * 2 := by
      exact_mod_cast PNat.mul_coe b two
    rw [hcast]
    linarith [show (0 : ℝ) < ((b : ℕ) : ℝ) from Nat.cast_pos.mpr b.pos]
  · rw [ratMul_def, ratMul_def, mul_comm b two, ← divNat_divNat, hdiv2]

/-- **Standard-Lean-axioms refutation of `Lem_II.1.8_new`** (`main.tex:292`):
When `s` has an infinite prime exponent (`s = dyadicSupernatural`), `satOpenSet (1 / 1) s`
coincides with `satClosedSet 1 s`. -/
theorem not_lem_II_1_8_new :
    ¬ ∀ (u v : ℕ+) (s : Supernatural),
      Nat.Coprime (u : ℕ) (v : ℕ) → ¬ s.IsNatural → v ∈ omegaSet s →
      1 ≤ ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) →
      ∀ (r' : ℝ) (s' : Supernatural), 1 ≤ r' → ¬ s'.IsNatural →
        satOpenSet (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) s ≠ satClosedSet r' s' := by
  intro h
  exact h 1 1 dyadicSupernatural (Nat.coprime_one_left 1)
    (not_isNatural_primePower_top ⟨2, Nat.prime_two⟩) (one_mem_omegaSet dyadicSupernatural)
    (by norm_num) 1 dyadicSupernatural le_rfl
    (not_isNatural_primePower_top ⟨2, Nat.prime_two⟩)
    (by simpa using satOpenSet_one_dyadic_eq_satClosedSet)

/-- **Sharp repair of `Lem_II.1.8_new`** (`main.tex:292–299`): When all prime exponents of `s`
are finite (`∀ p, s p ≠ ⊤`), `satOpenSet (u / v) s` (`v ∈ Ω(s)`) is never equal to any
`satClosedSet r' s'` (`1 ≤ r'`). -/
theorem lem_II_1_8_new_of_finiteExponents {u v : ℕ+} {s : Supernatural}
    (hs_fin : ∀ p, s p ≠ ⊤) (hs_inf : ¬ s.IsNatural) (hv : v ∈ omegaSet s)
    {r' : ℝ} (hr' : 1 ≤ r') (s' : Supernatural) :
    satOpenSet (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) s ≠ satClosedSet r' s' := by
  let r : ℝ := ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)
  intro hEq
  have hs'_closed : s' ∈ satClosedSet r' s' :=
    ⟨1, 1, one_mem_omegaSet s', by simpa using hr', (ratMul_one_one s').symm⟩
  have hs'_open : s' ∈ satOpenSet r s := hEq ▸ hs'_closed
  obtain ⟨a, b, hb, _, hs'eq⟩ := hs'_open
  have hs'_fin : ∀ p, s' p ≠ ⊤ := fun p ↦ hs'eq ▸ ratMul_ne_top hs_fin hb p
  have hs'_inf : ¬ s'.IsNatural := by
    rw [hs'eq, isNatural_ratMul_iff hb]
    exact hs_inf
  let r₂ : ℝ := r * (((b : ℕ) : ℝ) / ((a : ℕ) : ℝ))
  have hr₂_pos : 0 < r₂ := by
    have hu_pos : (0 : ℝ) < ((u : ℕ) : ℝ) := Nat.cast_pos.mpr u.pos
    have hv_pos : (0 : ℝ) < ((v : ℕ) : ℝ) := Nat.cast_pos.mpr v.pos
    have ha_pos : (0 : ℝ) < ((a : ℕ) : ℝ) := Nat.cast_pos.mpr a.pos
    have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
    exact mul_pos (div_pos hu_pos hv_pos) (div_pos hb_pos ha_pos)
  have hiff : ∀ m c : ℕ+, c ∈ omegaSet s' →
      (((m : ℕ) : ℝ) ≤ r' * ((c : ℕ) : ℝ) ↔ ((m : ℕ) : ℝ) < r₂ * ((c : ℕ) : ℝ)) := by
    intro m c hc
    have hrc : RationallyConnected s (ratMul m c s') := by
      refine ⟨m * a, c * b, ?_⟩
      calc
        ofNat (c * b) * ratMul m c s'
            = ofNat b * (ofNat c * ratMul m c s') := by
              rw [ofNat_mul, mul_comm (ofNat c), mul_assoc]
        _ = ofNat b * (ofNat m * s') := by rw [ofNat_mul_ratMul hc]
        _ = ofNat m * (ofNat b * s') := mul_left_comm _ _ _
        _ = ofNat m * (ofNat a * s) := by rw [hs'eq, ofNat_mul_ratMul hb]
        _ = ofNat (m * a) * s := by rw [← mul_assoc, ← ofNat_mul]
    obtain ⟨x, y, _, hy, hxy⟩ := rationallyConnected_iff_reduced.mp hrc
    have hxy_nat : (m * a) * y = x * (c * b) := by
      apply ofNat_mul_right_cancel hs_fin
      calc
        ofNat (m * a * y) * s = ofNat y * (ofNat (m * a) * s) := by
          rw [ofNat_mul, mul_comm _ (ofNat y), mul_assoc]
        _ = ofNat y * (ofNat (c * b) * ratMul m c s') := by
          have h1 : ofNat (c * b) * ratMul m c s' = ofNat (m * a) * s := by
            rw [ofNat_mul, mul_comm (ofNat c), mul_assoc, ofNat_mul_ratMul hc,
              mul_left_comm, hs'eq, ofNat_mul_ratMul hb, ← mul_assoc, ← ofNat_mul]
          rw [h1]
        _ = ofNat (c * b) * (ofNat y * ratMul x y s) := by
          rw [hxy, mul_left_comm]
        _ = ofNat (x * (c * b)) * s := by
          rw [ofNat_mul_ratMul hy, ← mul_assoc, ← ofNat_mul, mul_comm (c * b) x]
    have hxy_real : ((m : ℕ) : ℝ) * ((a : ℕ) : ℝ) * ((y : ℕ) : ℝ) =
        ((x : ℕ) : ℝ) * ((c : ℕ) : ℝ) * ((b : ℕ) : ℝ) := by
      have h1 : (((m * a * y : ℕ+) : ℕ) : ℝ) = (((x * (c * b) : ℕ+) : ℕ) : ℝ) := by
        exact_mod_cast congrArg PNat.val hxy_nat
      push_cast [PNat.mul_coe] at h1
      linarith
    have ha_pos : (0 : ℝ) < ((a : ℕ) : ℝ) := Nat.cast_pos.mpr a.pos
    have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
    have hc_pos : (0 : ℝ) < ((c : ℕ) : ℝ) := Nat.cast_pos.mpr c.pos
    have hy_pos : (0 : ℝ) < ((y : ℕ) : ℝ) := Nat.cast_pos.mpr y.pos
    have hmem_iff : ratMul m c s' ∈ satClosedSet r' s' ↔ ratMul x y s ∈ satOpenSet r s := by
      rw [← hxy, hEq]
    rw [mem_satClosedSet_iff_le_of_finiteExponents hs'_fin hc,
      mem_satOpenSet_iff_lt_of_finiteExponents hs_fin hy] at hmem_iff
    have hscale : ((x : ℕ) : ℝ) < r * ((y : ℕ) : ℝ) ↔ ((m : ℕ) : ℝ) < r₂ * ((c : ℕ) : ℝ) := by
      have hdiv_eq : ((x : ℕ) : ℝ) / ((y : ℕ) : ℝ) =
          (((m : ℕ) : ℝ) / ((c : ℕ) : ℝ)) * (((a : ℕ) : ℝ) / ((b : ℕ) : ℝ)) := by
        field_simp [ha_pos.ne', hb_pos.ne', hc_pos.ne', hy_pos.ne']
        linarith [hxy_real]
      constructor <;> intro hlt
      · have hlt' := (div_lt_iff₀ hy_pos).mpr hlt
        rw [hdiv_eq] at hlt'
        have hmul := mul_lt_mul_of_pos_right hlt' (div_pos hb_pos ha_pos)
        have hm1 : ((m : ℕ) : ℝ) / ((c : ℕ) : ℝ) < r₂ := by
          have hcancel : (((m : ℕ) : ℝ) / ((c : ℕ) : ℝ) *
              (((a : ℕ) : ℝ) / ((b : ℕ) : ℝ))) * (((b : ℕ) : ℝ) / ((a : ℕ) : ℝ)) =
              ((m : ℕ) : ℝ) / ((c : ℕ) : ℝ) := by
            field_simp [ha_pos.ne', hb_pos.ne']
          linarith [hcancel]
        exact (div_lt_iff₀ hc_pos).mp hm1
      · have hm1 := (div_lt_iff₀ hc_pos).mpr hlt
        have hmul := mul_lt_mul_of_pos_right hm1 (div_pos ha_pos hb_pos)
        have hxy_lt : ((x : ℕ) : ℝ) / ((y : ℕ) : ℝ) < r := by
          rw [hdiv_eq]
          have hcancel : r₂ * (((a : ℕ) : ℝ) / ((b : ℕ) : ℝ)) = r := by
            dsimp only [r₂]; field_simp [ha_pos.ne', hb_pos.ne']
          linarith [hcancel]
        exact (div_lt_iff₀ hy_pos).mp hxy_lt
    exact hmem_iff.trans hscale
  have hr'_eq : r' = r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨M, hM⟩ := exists_nat_gt (2 / (r₂ - r'))
      obtain ⟨c, hc, hc_gt⟩ := omegaSet_unbounded_of_not_isNatural hs'_inf M
      have hc_real : 2 / (r₂ - r') < ((c : ℕ) : ℝ) :=
        hM.trans (Nat.cast_lt.mpr hc_gt)
      have hgap : r' * ((c : ℕ) : ℝ) + 2 < r₂ * ((c : ℕ) : ℝ) := by
        have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hc_real
        linarith
      let m₀ : ℕ+ := ⟨Nat.floor (r' * ((c : ℕ) : ℝ)) + 1, Nat.succ_pos _⟩
      have hm_gt : r' * ((c : ℕ) : ℝ) < ((m₀ : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one (r' * ((c : ℕ) : ℝ))
      have hm_lt : ((m₀ : ℕ) : ℝ) < r₂ * ((c : ℕ) : ℝ) := by
        have hfl := Nat.floor_le (mul_nonneg (zero_le_one.trans hr') (Nat.cast_nonneg (c : ℕ)))
        have hm₀_eq : ((m₀ : ℕ) : ℝ) = (Nat.floor (r' * ((c : ℕ) : ℝ)) : ℝ) + 1 := by
          change ((Nat.floor (r' * ((c : ℕ) : ℝ)) + 1 : ℕ) : ℝ) =
            (Nat.floor (r' * ((c : ℕ) : ℝ)) : ℝ) + 1
          push_cast; ring
        linarith
      exact hm_gt.not_ge ((hiff m₀ c hc).mpr hm_lt)
    · obtain ⟨M, hM⟩ := exists_nat_gt (max (2 / (r' - r₂)) (1 / r₂))
      obtain ⟨c, hc, hc_gt⟩ := omegaSet_unbounded_of_not_isNatural hs'_inf M
      have hc_real : max (2 / (r' - r₂)) (1 / r₂) < ((c : ℕ) : ℝ) :=
        hM.trans (Nat.cast_lt.mpr hc_gt)
      have hgap : r₂ * ((c : ℕ) : ℝ) + 2 < r' * ((c : ℕ) : ℝ) := by
        have := (div_lt_iff₀ (sub_pos.mpr hgt)).mp ((le_max_left _ _).trans_lt hc_real)
        linarith
      have hc_large : 1 < r₂ * ((c : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hr₂_pos).mp ((le_max_right _ _).trans_lt hc_real)
        linarith
      have hfl_pos : 0 < Nat.floor (r' * ((c : ℕ) : ℝ)) := by
        rw [Nat.floor_pos]; linarith
      let m₀ : ℕ+ := ⟨Nat.floor (r' * ((c : ℕ) : ℝ)), hfl_pos⟩
      have hm_le : ((m₀ : ℕ) : ℝ) ≤ r' * ((c : ℕ) : ℝ) :=
        Nat.floor_le (mul_nonneg (zero_le_one.trans hr') (Nat.cast_nonneg _))
      have hm_gt : r₂ * ((c : ℕ) : ℝ) < ((m₀ : ℕ) : ℝ) := by
        have hfl := Nat.lt_floor_add_one (r' * ((c : ℕ) : ℝ))
        have hm₀_eq : ((m₀ : ℕ) : ℝ) = (Nat.floor (r' * ((c : ℕ) : ℝ)) : ℝ) := rfl
        linarith
      exact hm_gt.not_ge
        (not_lt.mp fun hlt2 ↦ absurd ((hiff m₀ c hc).mp hm_le) (not_lt.mpr hlt2.le))
  let t : Supernatural := ratMul u v s
  have ht_not : t ∉ satOpenSet r s := by
    rw [mem_satOpenSet_iff_lt_of_finiteExponents hs_fin hv]
    have hv_ne : ((v : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.ne_zero
    have heq : r * ((v : ℕ) : ℝ) = ((u : ℕ) : ℝ) := by
      dsimp only [r]; field_simp [hv_ne]
    rw [heq]; exact lt_irrefl _
  have hrc_t : RationallyConnected s' t := by
    refine ⟨u * b, v * a, ?_⟩
    calc
      ofNat (v * a) * t = ofNat a * (ofNat v * t) := by
        rw [ofNat_mul, mul_comm (ofNat v), mul_assoc]
      _ = ofNat a * (ofNat u * s) := by rw [ofNat_mul_ratMul hv]
      _ = ofNat u * (ofNat a * s) := mul_left_comm _ _ _
      _ = ofNat u * (ofNat b * s') := by rw [hs'eq, ofNat_mul_ratMul hb]
      _ = ofNat (u * b) * s' := by rw [← mul_assoc, ← ofNat_mul]
  obtain ⟨m, c, _, hc, hmc⟩ := rationallyConnected_iff_reduced.mp hrc_t
  have hmc_nat : c * (u * b) = m * (v * a) := by
    apply ofNat_mul_right_cancel hs'_fin
    calc
      ofNat (c * (u * b)) * s' = ofNat c * (ofNat (u * b) * s') := by
        rw [ofNat_mul, mul_assoc]
      _ = ofNat c * (ofNat (v * a) * t) := by
        have h1 : ofNat (v * a) * t = ofNat (u * b) * s' := calc
          ofNat (v * a) * t = ofNat a * (ofNat v * t) := by
            rw [ofNat_mul, mul_comm (ofNat v), mul_assoc]
          _ = ofNat a * (ofNat u * s) := by rw [ofNat_mul_ratMul hv]
          _ = ofNat u * (ofNat a * s) := mul_left_comm _ _ _
          _ = ofNat u * (ofNat b * s') := by rw [hs'eq, ofNat_mul_ratMul hb]
          _ = ofNat (u * b) * s' := by rw [← mul_assoc, ← ofNat_mul]
        rw [h1]
      _ = ofNat (v * a) * (ofNat c * ratMul m c s') := by rw [hmc, mul_left_comm]
      _ = ofNat (m * (v * a)) * s' := by
        rw [ofNat_mul_ratMul hc, ← mul_assoc, ← ofNat_mul, mul_comm (v * a) m]
  have hmc_real : ((c : ℕ) : ℝ) * (((u : ℕ) : ℝ) * ((b : ℕ) : ℝ)) =
      ((m : ℕ) : ℝ) * (((v : ℕ) : ℝ) * ((a : ℕ) : ℝ)) := by
    exact_mod_cast congrArg PNat.val hmc_nat
  have hm_eq : ((m : ℕ) : ℝ) = r' * ((c : ℕ) : ℝ) := by
    have hv_ne : ((v : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.ne_zero
    have ha_ne : ((a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.ne_zero
    rw [hr'_eq]
    dsimp only [r₂, r]
    field_simp [hv_ne, ha_ne]
    linarith [hmc_real]
  have ht_mem : t ∈ satClosedSet r' s' := ⟨m, c, hc, hm_eq.le, hmc⟩
  exact ht_not (hEq ▸ ht_mem)

/-- **Lemma `Lem_II.1.9_new` (with rational denominator witness)** (`main.tex:303–311`):
Let `S` be a finite-type saturated set containing only infinite Steinitz numbers, and `s ∈ S`.
Then either `S = satClosedSet (satDensity S s) s`, or `S = satOpenSet (satDensity S s) s`
with `satDensity S s = u / v` in lowest terms and `v ∈ Ω(s)`. -/
theorem lem_II_1_9_new_sharp {S : Set Supernatural} (hS : IsSaturated S) (hfin : IsFiniteType S)
    (hinf : ∀ t ∈ S, ¬ t.IsNatural) {s : Supernatural} (hs : s ∈ S) :
    S = satClosedSet (satDensity S s) s ∨
      (S = satOpenSet (satDensity S s) s ∧
        ∃ u v : ℕ+, Nat.Coprime (u : ℕ) (v : ℕ) ∧ v ∈ omegaSet s ∧
          satDensity S s = ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) := by
  let r : ℝ := satDensity S s
  have hs_inf : ¬ s.IsNatural := hinf s hs
  have hr1 : 1 ≤ r := (lem_II_1_4_new hS hfin hs hs_inf).1
  have hsub_closed : S ⊆ satClosedSet r s := by
    intro t ht
    obtain ⟨a, b, _, hb, rfl⟩ := rationallyConnected_iff_reduced.mp (hS.2.1 s hs t ht)
    have hle_nat : (a : ℕ) ≤ multBoundNat S s b :=
      (mem_sat_mul_divNat_iff hS hfin hs hb).mp (by rwa [← ratMul_def])
    have hratio := multBoundNat_ratio_le_satDensity hS hfin hs hb
    have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
    have hle_real : ((a : ℕ) : ℝ) ≤ (multBoundNat S s b : ℝ) := by exact_mod_cast hle_nat
    exact ⟨a, b, hb, hle_real.trans ((div_le_iff₀ hb_pos).mp hratio), rfl⟩
  have hopen_sub : satOpenSet r s ⊆ S := by
    rintro _ ⟨a, b, hb, hab, rfl⟩
    have hadd := satDensity_le_ratio_add hS hfin hs hb
    have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
    have hmul := mul_le_mul_of_nonneg_right hadd hb_pos.le
    have hsimp : ((multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) + 1 / ((b : ℕ) : ℝ)) *
        ((b : ℕ) : ℝ) = (multBoundNat S s b : ℝ) + 1 := by
      field_simp [hb_pos.ne']
    have hlt_real : ((a : ℕ) : ℝ) < (multBoundNat S s b : ℝ) + 1 := by linarith
    have hlt_nat : (a : ℕ) < multBoundNat S s b + 1 := by exact_mod_cast hlt_real
    exact (mem_sat_mul_divNat_iff hS hfin hs hb).mpr (Nat.lt_succ_iff.mp hlt_nat)
  by_cases hr_rat : ∃ q : ℚ, (q : ℝ) = r
  · rcases hr_rat with ⟨q, hqr⟩
    have hq_pos : 0 < q := Rat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (hqr ▸ hr1))
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    let u : ℕ+ := ⟨q.num.natAbs, Int.natAbs_pos.mpr hnum_pos.ne'⟩
    let v : ℕ+ := ⟨q.den, q.den_pos⟩
    have hcop : Nat.Coprime (u : ℕ) (v : ℕ) := q.reduced
    have huv : ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) = r := by
      rw [← hqr]
      have hu_eq : ((u : ℕ) : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
      have hq_eq : (q : ℝ) = ((q.num : ℤ) : ℝ) / ((q.den : ℕ) : ℝ) := by
        rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
      rw [hq_eq, ← hu_eq]
      push_cast
      rfl
    have hnot_dvd : ∀ b ∈ omegaSet s, ¬ v ∣ b → ∀ m : ℕ, (m : ℝ) ≠ r * ((b : ℕ) : ℝ) := by
      intro b _ hndvd m hm
      rw [← huv] at hm
      have hv_ne : ((v : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.ne_zero
      have hmul_r : (m : ℝ) * ((v : ℕ) : ℝ) = ((u : ℕ) : ℝ) * ((b : ℕ) : ℝ) := by
        have := congrArg (· * ((v : ℕ) : ℝ)) hm
        field_simp [hv_ne] at this
        linarith
      have hmul_n : m * (v : ℕ) = (u : ℕ) * (b : ℕ) := by exact_mod_cast hmul_r
      have hdvd_nat : (v : ℕ) ∣ (u : ℕ) * (b : ℕ) := ⟨m, by linarith⟩
      exact hndvd (PNat.dvd_iff.mpr (hcop.symm.dvd_of_dvd_mul_left hdvd_nat))
    by_cases hv : v ∈ omegaSet s
    · by_cases hex : ∃ b₀ ∈ omegaSet s, v ∣ b₀ ∧
          (multBoundNat S s b₀ : ℝ) = r * ((b₀ : ℕ) : ℝ)
      · left
        refine le_antisymm hsub_closed ?_
        rintro _ ⟨a, b, hb, hab, rfl⟩
        by_cases hvb : v ∣ b
        · have heq_b := lem_II_1_6_new hS hfin hs huv.symm
            (by simpa only [huv] using hex) b hb hvb
          rw [huv] at heq_b
          have hle_nat : (a : ℕ) ≤ multBoundNat S s b := by
            exact_mod_cast hab.trans heq_b.symm.le
          exact (mem_sat_mul_divNat_iff hS hfin hs hb).mpr hle_nat
        · have hlt : ((a : ℕ) : ℝ) < r * ((b : ℕ) : ℝ) :=
            lt_of_le_of_ne hab (hnot_dvd b hb hvb a)
          exact hopen_sub ⟨a, b, hb, hlt, rfl⟩
      · right
        refine ⟨le_antisymm ?_ hopen_sub, u, v, hcop, hv, huv.symm⟩
        intro t ht
        obtain ⟨a, b, _, hb, rfl⟩ := rationallyConnected_iff_reduced.mp (hS.2.1 s hs t ht)
        have hle_nat : (a : ℕ) ≤ multBoundNat S s b :=
          (mem_sat_mul_divNat_iff hS hfin hs hb).mp (by rwa [← ratMul_def])
        have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
        have hratio : (multBoundNat S s b : ℝ) ≤ r * ((b : ℕ) : ℝ) :=
          (div_le_iff₀ hb_pos).mp (multBoundNat_ratio_le_satDensity hS hfin hs hb)
        have hne_mb : (multBoundNat S s b : ℝ) ≠ r * ((b : ℕ) : ℝ) := by
          by_cases hvb : v ∣ b
          · exact fun hmb ↦ hex ⟨b, hb, hvb, hmb⟩
          · exact hnot_dvd b hb hvb (multBoundNat S s b)
        have hlt_mb : (multBoundNat S s b : ℝ) < r * ((b : ℕ) : ℝ) :=
          lt_of_le_of_ne hratio hne_mb
        have hle_a : ((a : ℕ) : ℝ) ≤ (multBoundNat S s b : ℝ) := by exact_mod_cast hle_nat
        exact ⟨a, b, hb, hle_a.trans_lt hlt_mb, rfl⟩
    · left
      refine le_antisymm hsub_closed ?_
      rintro _ ⟨a, b, hb, hab, rfl⟩
      have hndvd : ¬ v ∣ b := fun hvb ↦ hv (mem_omegaSet_of_dvd hvb hb)
      exact hopen_sub ⟨a, b, hb, lt_of_le_of_ne hab (hnot_dvd b hb hndvd a), rfl⟩
  · left
    refine le_antisymm hsub_closed ?_
    rintro _ ⟨a, b, hb, hab, rfl⟩
    have hne : ((a : ℕ) : ℝ) ≠ r * ((b : ℕ) : ℝ) := by
      intro heq
      apply hr_rat
      refine ⟨((a : ℕ) : ℚ) / ((b : ℕ) : ℚ), ?_⟩
      have hb_ne : ((b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.ne_zero
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      exact (div_eq_iff hb_ne).mpr heq
    exact hopen_sub ⟨a, b, hb, lt_of_le_of_ne hab hne, rfl⟩

/-- **Lemma `Lem_II.1.9_new`** (`main.tex:303`): Let `S` be a finite-type saturated set
containing only infinite Steinitz numbers, and `s ∈ S`. Then
`S = satClosedSet (satDensity S s) s` or `S = satOpenSet (satDensity S s) s`. -/
theorem lem_II_1_9_new {S : Set Supernatural} (hS : IsSaturated S) (hfin : IsFiniteType S)
    (hinf : ∀ t ∈ S, ¬ t.IsNatural) {s : Supernatural} (hs : s ∈ S) :
    S = satClosedSet (satDensity S s) s ∨ S = satOpenSet (satDensity S s) s :=
  (lem_II_1_9_new_sharp hS hfin hinf hs).elim Or.inl fun ⟨h, _⟩ ↦ Or.inr h

/-- **Lemma `Lem_II.1.10_new`** (`main.tex:315`): Every saturated subset `S` consisting solely
of natural Steinitz numbers is either `natIntervalSet n` (`{1, 2, ..., n}`) for some `n : ℕ+`,
or `natSet` (`ℕ`). -/
theorem lem_II_1_10_new {S : Set Supernatural} (hS : IsSaturated S)
    (hnat : ∀ s ∈ S, s.IsNatural) :
    (∃ n : ℕ+, S = natIntervalSet n) ∨ S = natSet := by
  classical
  have hdown : ∀ m : ℕ+, ofNat m ∈ S → ∀ k : ℕ+, k ≤ m → ofNat k ∈ S := by
    intro m hm k hkm
    have h1_div : FinDivides (ofNat 1) (ofNat m) :=
      ⟨m, self_mem_omegaSet_ofNat m, by rw [ofNat_one, mul_one]⟩
    have h1_mem : ofNat 1 ∈ S := hS.2.2.1 _ _ hm h1_div
    have hm1 : ofNat m * ofNat 1 ∈ S := by rwa [ofNat_one, mul_one]
    have hk1 := hS.2.2.2 _ h1_mem m hm1 k hkm
    rwa [ofNat_one, mul_one] at hk1
  by_cases hall : ∀ k : ℕ+, ofNat k ∈ S
  · right
    ext s
    exact ⟨fun hs ↦ hnat s hs, fun hs ↦ by rcases isNatural_def.mp hs with ⟨k, rfl⟩; exact hall k⟩
  · push Not at hall
    rcases hall with ⟨M, hM⟩
    obtain ⟨s₀, hs₀⟩ := hS.1
    obtain ⟨m₀, rfl⟩ := isNatural_def.mp (hnat s₀ hs₀)
    have h1_mem : ofNat 1 ∈ S := hdown m₀ hs₀ 1 m₀.pos
    let T : Finset ℕ :=
      (Finset.Icc 1 (M : ℕ)).filter fun k ↦ ∃ hk : 0 < k, ofNat ⟨k, hk⟩ ∈ S
    have h1T : 1 ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, M.pos⟩, Nat.zero_lt_one, h1_mem⟩
    let n₀ : ℕ := T.max' ⟨1, h1T⟩
    have hn₀_mem : n₀ ∈ T := T.max'_mem ⟨1, h1T⟩
    obtain ⟨hn₀_icc, hn₀_pos, hn₀_S⟩ := Finset.mem_filter.mp hn₀_mem
    let n : ℕ+ := ⟨n₀, hn₀_pos⟩
    have hn_S : ofNat n ∈ S := hn₀_S
    left
    refine ⟨n, ?_⟩
    ext s
    refine ⟨fun hs ↦ ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := isNatural_def.mp (hnat s hs)
      have hk_lt : (k : ℕ) < (M : ℕ) := by
        by_contra hnot
        exact hM (hdown k hs M (not_lt.mp hnot))
      have hkT : (k : ℕ) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨k.pos, hk_lt.le⟩, k.pos, hs⟩
      exact ⟨k, Finset.le_max' T (k : ℕ) hkT, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact hdown n hn_S k hk

/-- **Theorem `Th_II.1.11_new`** (`main.tex:145`): Every saturated subset `S` of
`TauCeti.Supernatural` is one of `natIntervalSet n`, `natSet`, `satInftySet s` (`¬ s.IsNatural`),
`satClosedSet r s` (`¬ s.IsNatural`, `1 ≤ r`), or `satOpenSet (u / v) s` (`¬ s.IsNatural`,
`Nat.Coprime u v`, `v ∈ Ω(s)`, `1 ≤ u / v`). -/
theorem th_II_1_11_new {S : Set Supernatural} (hS : IsSaturated S) :
    ((∃ n : ℕ+, S = natIntervalSet n) ∨ S = natSet) ∨
      (∃ s : Supernatural, ¬ s.IsNatural ∧ S = satInftySet s) ∨
      (∃ (s : Supernatural) (r : ℝ), ¬ s.IsNatural ∧ 1 ≤ r ∧ S = satClosedSet r s) ∨
      (∃ (s : Supernatural) (u v : ℕ+), ¬ s.IsNatural ∧ Nat.Coprime (u : ℕ) (v : ℕ) ∧
        v ∈ omegaSet s ∧ 1 ≤ ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) ∧
        S = satOpenSet (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) s) := by
  obtain ⟨s₀, hs₀⟩ := hS.1
  by_cases hs₀_nat : s₀.IsNatural
  · left
    refine lem_II_1_10_new hS fun t ht ↦ ?_
    obtain ⟨a, b, _, hb, rfl⟩ := rationallyConnected_iff_reduced.mp (hS.2.1 s₀ hs₀ t ht)
    exact (isNatural_ratMul_iff hb).mpr hs₀_nat
  · right
    have hall_inf : ∀ t ∈ S, ¬ t.IsNatural := by
      intro t ht
      obtain ⟨a, b, _, hb, rfl⟩ := rationallyConnected_iff_reduced.mp (hS.2.1 s₀ hs₀ t ht)
      exact (isNatural_ratMul_iff hb).not.mpr hs₀_nat
    by_cases hinf_type : IsInfiniteType S
    · left
      exact ⟨s₀, hs₀_nat, lem_II_1_3_new_part2 hS hinf_type s₀ hs₀⟩
    · right
      have hfin : IsFiniteType S := isFiniteType_iff_not_isInfiniteType.mpr hinf_type
      have hr1 : 1 ≤ satDensity S s₀ := (lem_II_1_4_new hS hfin hs₀ hs₀_nat).1
      rcases lem_II_1_9_new_sharp hS hfin hall_inf hs₀ with
        hclosed | ⟨hopen, u, v, hcop, hv, hr_eq⟩
      · left
        exact ⟨s₀, satDensity S s₀, hs₀_nat, hr1, hclosed⟩
      · right
        rw [hr_eq] at hr1 hopen
        exact ⟨s₀, u, v, hs₀_nat, hcop, hv, hr1, hopen⟩

end BoundaryAndClassification

end Papers.arxiv_2011_08264
