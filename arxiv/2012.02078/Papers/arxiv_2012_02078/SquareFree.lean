/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Aled Walker, "Extremal problems
   for GCDs", arXiv:2012.02078, https://arxiv.org/abs/2012.02078, DOI:
   https://doi.org/10.1017/s0963548321000092. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Primorial
public import Papers.arxiv_2012_02078.MinimalCounterexample

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The Square-Free Variant and Non-Square-Free Counterexample (Section 5 of `arXiv:2012.02078`)

This module formalizes Section 5 of Green and Walker's *Extremal problems for GCDs*:

* elimination of a square-free minimal counterexample via injectivity of `defect N` on square-free
  integers (`Papers.«arxiv-2012.02078».squarefree_not_counterexample`);
* local and global $p$-adic concentration for minimal counterexamples to the square-free bound,
  yielding a square-free base `N`
  (`Papers.«arxiv-2012.02078».squarefree_minimal_counterexample_p`,
  `Papers.«arxiv-2012.02078».squarefree_minimal_counterexample`);
* Theorem 5.1 in scale-free `(0, ∞)` and `[1, ∞)` forms, its crude
  corollary, the deduction of Theorem 1.1 for square-free sets (`Q = 4XY / D^2`),
  and a joint intended-domain non-vacuity witness;
* the Section 5 non-square-free counterexample `Papers.«arxiv-2012.02078».nonSquarefreeSet`
  (defined using Mathlib's `primorial ⌊X⌋₊`), proving `a₁ * a₂ / gcd(a₁, a₂) ^ 2 ≤ X ^ 2` for all
  pairs while `|A| ≫ X log X`, refuting any bound `|A| * |B| ≤ C * X ^ 2` without dyadic-range
  hypotheses.

## Main declarations

* `Papers.«arxiv-2012.02078».squarefree_not_counterexample`
* `Papers.«arxiv-2012.02078».squarefree_minimal_counterexample_p`
* `Papers.«arxiv-2012.02078».squarefree_minimal_counterexample`
* `Papers.«arxiv-2012.02078».squarefree_mainthm_pos`
* `Papers.«arxiv-2012.02078».squarefree_mainthm_at_threshold`
* `Papers.«arxiv-2012.02078».squarefree_mainthm`
* `Papers.«arxiv-2012.02078».squarefree_mainthm_crude`
* `Papers.«arxiv-2012.02078».mainthm_of_squarefree`
* `Papers.«arxiv-2012.02078».squarefree_mainthm_witness`
* `Papers.«arxiv-2012.02078».nonSquarefreePairSet`,
  `Papers.«arxiv-2012.02078».nonSquarefreeSet`
* `Papers.«arxiv-2012.02078».nonSquarefreeSet_ratio_le`
* `Papers.«arxiv-2012.02078».nonSquarefreeSet_card_ge_log`
* `Papers.«arxiv-2012.02078».nonSquarefreeSet_refutes_squarefree_bound`

## Source correspondence

* `main.tex`:
  - Section 5 (lines 284–298): Theorem 5.1 and its
    proof, deduction of Theorem 1.1, and the non-square-free counterexample.

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2012_02078

section SquareFreeElimination

private lemma exists_le_defect_of_squarefree {N : ℕ} {S : Finset ℕ}
    (hS : S.Nonempty) (hNsf : Squarefree N) (hSsf : ∀ x ∈ S, Squarefree x) :
    ∃ a ∈ S, S.card ≤ defect N a := by
  have hinj : Set.InjOn (defect N) (S : Set ℕ) := fun x hx y hy hxy ↦
    eq_of_defect_eq_of_squarefree hNsf (hSsf x hx) (hSsf y hy) hxy
  rcases Finset.mem_image.mp (Finset.max'_mem _ (hS.image (defect N))) with ⟨a, haS, haM⟩
  refine ⟨a, haS, ?_⟩
  have hsub : S.image (defect N) ⊆ Finset.Icc 1 (defect N a) := fun d hd ↦
    Finset.mem_Icc.mpr ⟨by rcases Finset.mem_image.mp hd with ⟨x, _, rfl⟩; exact defect_pos N x,
      haM ▸ Finset.le_max' _ d hd⟩
  calc S.card = (S.image (defect N)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (defect N a)).card := Finset.card_le_card hsub
    _ = defect N a := by simp

/-- Elimination of locally concentrated square-free counterexamples: when `A`, `B`, and `N` are
square-free and `|v_p(a / N)| + |v_p(b / N)| ≤ 1` for all `(a, b) ∈ Ω`, injectivity of
`defect N` yields `|A| * |B| ≤ 16 * δ ^ (-2) * Q`. -/
theorem squarefree_not_counterexample {Q δ : ℝ} {N : ℕ} {A B : Finset ℕ} {Ω : Finset (ℕ × ℕ)}
    (hQ : 0 < Q) (hδ : 0 < δ) (hN : N ≠ 0)
    (hA : ∀ a ∈ A, Squarefree a) (hB : ∀ b ∈ B, Squarefree b) (hNsf : Squarefree N)
    (hΩ : Ω ⊆ A ×ˢ B)
    (hsize : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (Ω.card : ℝ))
    (hratio : ∀ ab ∈ Ω, (ab.1 : ℝ) * (ab.2 : ℝ) / (Nat.gcd ab.1 ab.2 : ℝ) ^ 2 ≤ Q)
    (hval : ∀ ab ∈ Ω, ∀ p, p.Prime →
      |padicValRat p ((ab.1 : ℚ) / (N : ℚ))| + |padicValRat p ((ab.2 : ℚ) / (N : ℚ))| ≤ 1) :
    (A.card : ℝ) * (B.card : ℝ) ≤ 16 * δ ^ (-2 : ℝ) * Q := by
  by_cases hAB0 : A.card = 0 ∨ B.card = 0
  · rcases hAB0 with hA0 | hB0
    · rw [hA0, Nat.cast_zero, zero_mul]; positivity
    · rw [hB0, Nat.cast_zero, mul_zero]; positivity
  push Not at hAB0
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hAB0.1)
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hAB0.2)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  let A_tilde : Finset ℕ := A.filter fun a ↦
    (δ / 4) * (B.card : ℝ) ≤ ((B.filter fun b ↦ (a, b) ∈ Ω).card : ℝ)
  have hA_tilde_card := card_filter_deg_ge hBne hδ hΩ hsize
  have hA_tilde_ne : A_tilde.Nonempty := Finset.card_pos.mp
    (Nat.cast_pos.mp ((by positivity : (0 : ℝ) < (δ / 4) * (A.card : ℝ)).trans_le hA_tilde_card))
  rcases exists_le_defect_of_squarefree hA_tilde_ne hNsf
      (fun x hx ↦ hA x (Finset.mem_filter.mp hx).1) with ⟨a, ha_tilde, ha_def⟩
  let B_tilde : Finset ℕ := B.filter fun b ↦ (a, b) ∈ Ω
  have hB_tilde_card : (δ / 4) * (B.card : ℝ) ≤ (B_tilde.card : ℝ) :=
    (Finset.mem_filter.mp ha_tilde).2
  have hB_tilde_ne : B_tilde.Nonempty := Finset.card_pos.mp
    (Nat.cast_pos.mp ((by positivity : (0 : ℝ) < (δ / 4) * (B.card : ℝ)).trans_le hB_tilde_card))
  rcases exists_le_defect_of_squarefree hB_tilde_ne hNsf
      (fun y hy ↦ hB y (Finset.mem_filter.mp hy).1) with ⟨b, hb_tilde, hb_def⟩
  have hdef_a : (δ / 4) * (A.card : ℝ) ≤ (defect N a : ℝ) :=
    hA_tilde_card.trans (Nat.cast_le.mpr ha_def)
  have hdef_b : (δ / 4) * (B.card : ℝ) ≤ (defect N b : ℝ) :=
    hB_tilde_card.trans (Nat.cast_le.mpr hb_def)
  have habΩ : (a, b) ∈ Ω := (Finset.mem_filter.mp hb_tilde).2
  have hdef_eq := defect_mul_defect_eq_div_gcd_sq (hA a (Finset.mem_filter.mp ha_tilde).1).ne_zero
    (hB b (Finset.mem_filter.mp hb_tilde).1).ne_zero hN (hval (a, b) habΩ)
  have hprod : ((δ / 4) * (A.card : ℝ)) * ((δ / 4) * (B.card : ℝ)) ≤ Q := by
    calc ((δ / 4) * (A.card : ℝ)) * ((δ / 4) * (B.card : ℝ))
        ≤ (defect N a : ℝ) * (defect N b : ℝ) :=
          mul_le_mul hdef_a hdef_b (by positivity) (Nat.cast_nonneg _)
      _ = (a : ℝ) * (b : ℝ) / (Nat.gcd a b : ℝ) ^ 2 := hdef_eq
      _ ≤ Q := hratio (a, b) habΩ
  have hquad : δ ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) ≤ 16 * Q := by linarith
  have hdiv : (A.card : ℝ) * (B.card : ℝ) ≤ 16 * (δ ^ 2)⁻¹ * Q := by
    have hle := (le_div_iff₀' (sq_pos_of_pos hδ)).mpr hquad
    calc (A.card : ℝ) * (B.card : ℝ) ≤ (16 * Q) / δ ^ 2 := hle
      _ = 16 * (δ ^ 2)⁻¹ * Q := by ring
  have hinv : (δ ^ 2)⁻¹ = δ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hδ.le, Real.rpow_natCast]
  rwa [hinv] at hdiv

end SquareFreeElimination

section SquareFreeMainTheorem

private lemma gcdRatioPairsLe_subset_product (A B : Finset ℕ) (Q : ℝ) :
    gcdRatioPairsLe A B Q ⊆ A ×ˢ B := fun ab hab ↦ by
  rw [mem_gcdRatioPairsLe_iff] at hab
  exact Finset.mem_product.mpr ⟨hab.1, hab.2.1⟩

private lemma one_le_gcdRatio_of_ne_zero {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (1 : ℝ) ≤ (x : ℝ) * (y : ℝ) / (Nat.gcd x y : ℝ) ^ 2 := by
  have hg_pos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero hx)
  have hgx : Nat.gcd x y ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.gcd_dvd_left x y)
  have hgy : Nat.gcd x y ≤ y := Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.gcd_dvd_right x y)
  have hsq : (Nat.gcd x y : ℝ) ^ 2 ≤ (x : ℝ) * (y : ℝ) := by
    exact_mod_cast (by rw [sq]; exact Nat.mul_le_mul hgx hgy)
  exact (one_le_div (sq_pos_of_pos (Nat.cast_pos.mpr hg_pos))).mpr hsq

private lemma gcdRatio_div_prime_pow {a b p i j : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime)
    (hai : a.factorization p = i) (hbj : b.factorization p = j) :
    ((a / p ^ i : ℕ) : ℝ) * ((b / p ^ j : ℕ) : ℝ) /
        (Nat.gcd (a / p ^ i) (b / p ^ j) : ℝ) ^ 2 =
      ((a : ℝ) * (b : ℝ) / (Nat.gcd a b : ℝ) ^ 2) *
        (p : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℝ)) := by
  have ha_dvd : p ^ i ∣ a := pow_factorization_dvd ha hp hai.symm.le
  have hb_dvd : p ^ j ∣ b := pow_factorization_dvd hb hp hbj.symm.le
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ha_div : ((a / p ^ i : ℕ) : ℝ) = (a : ℝ) / (p : ℝ) ^ i := by
    rw [Nat.cast_div ha_dvd (Nat.cast_ne_zero.mpr (pow_ne_zero i hp.ne_zero)), Nat.cast_pow]
  have hb_div : ((b / p ^ j : ℕ) : ℝ) = (b : ℝ) / (p : ℝ) ^ j := by
    rw [Nat.cast_div hb_dvd (Nat.cast_ne_zero.mpr (pow_ne_zero j hp.ne_zero)), Nat.cast_pow]
  have hexp : 2 * min i j + ((i : ℤ) - (j : ℤ)).natAbs = i + j := by omega
  have hpow_eq : (p : ℝ) ^ i * (p : ℝ) ^ j =
      (p : ℝ) ^ (2 * min i j) * (p : ℝ) ^ ((i : ℤ) - (j : ℤ)).natAbs := by
    rw [← pow_add, ← pow_add, hexp]
  have h2min : ((p : ℝ) ^ min i j) ^ 2 = (p : ℝ) ^ (2 * min i j) := by
    rw [← pow_mul, mul_comm]
  rw [ha_div, hb_div, gcd_div_prime_pow ha hb hp hai hbj, Real.rpow_neg hpR.le, Real.rpow_natCast]
  field_simp [hpR.ne', (Nat.cast_ne_zero.mpr (Nat.gcd_ne_zero_left ha))]
  rw [h2min, hpow_eq]

/-- Local prime-concentration property of a minimal counterexample to the square-free GCD-ratio
bound: at every prime `p ∈ finsetSupportPrimes (A ∪ B)`, `p` exceeds `smallPrimeThreshold ε` and
`gcdRatioPairsLe A B Q` concentrates near some `(k, k)`. -/
theorem squarefree_minimal_counterexample_p {ε Q δ : ℝ} {A B : Finset ℕ} {p : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hQ : 0 < Q) (hδ0 : 0 < δ)
    (hA : ∀ a ∈ A, Squarefree a) (hB : ∀ b ∈ B, Squarefree b)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdRatioPairsLe A B Q).card : ℝ))
    (hbig : (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
      δ ^ (-2 - ε) * (Q / 4) < (A.card : ℝ) * (B.card : ℝ))
    (hmin : ∀ {Q' δ' : ℝ} {A' B' : Finset ℕ},
      1 ≤ Q' → 0 < δ' → δ' ≤ 1 →
      (∀ a ∈ A', Squarefree a) → (∀ b ∈ B', Squarefree b) →
      δ' * (A'.card : ℝ) * (B'.card : ℝ) ≤ ((gcdRatioPairsLe A' B' Q').card : ℝ) →
      (finsetSupportPrimes (A' ∪ B')).card < (finsetSupportPrimes (A ∪ B)).card →
      (A'.card : ℝ) * (B'.card : ℝ) ≤
        (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A' ∪ B')).card) *
          δ' ^ (-2 - ε) * (Q' / 4))
    (hpP : p ∈ finsetSupportPrimes (A ∪ B)) :
    smallPrimeThreshold ε < p ∧ ∃ k : ℕ,
      (k = 0 ∨ ((A.filter (·.factorization p = k)).Nonempty ∧
        (B.filter (·.factorization p = k)).Nonempty)) ∧
      (((gcdRatioPairsLe A B Q).filter fun ab ↦
        2 ≤ ((ab.1.factorization p : ℤ) - (k : ℤ)).natAbs +
            ((ab.2.factorization p : ℤ) - (k : ℤ)).natAbs).card : ℝ) ≤
        concConst ε * (p : ℝ) ^ (-1 - ε / 3) * ((gcdRatioPairsLe A B Q).card : ℝ) := by
  classical
  have hp : p.Prime := prime_of_mem_finsetSupportPrimes hpP
  have hA0 : ∀ a ∈ A, a ≠ 0 := fun a ha ↦ (hA a ha).ne_zero
  have hB0 : ∀ b ∈ B, b ≠ 0 := fun b hb ↦ (hB b hb).ne_zero
  have hbig' : 1000 * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card *
      δ ^ (-2 - ε) * (Q / 4) < (A.card : ℝ) * (B.card : ℝ) := by
    rwa [pow_add, pow_one] at hbig
  have hAB_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
    (by positivity : 0 < 1000 * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card *
      δ ^ (-2 - ε) * (Q / 4)).trans hbig'
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := pos_of_mul_pos_left hAB_pos (Nat.cast_nonneg _)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := pos_of_mul_pos_right hAB_pos (Nat.cast_nonneg _)
  have hΩ_pos : (0 : ℝ) < ((gcdRatioPairsLe A B Q).card : ℝ) :=
    (mul_pos (mul_pos hδ0 hA_pos) hB_pos).trans_le hsize
  refine local_conc_of_pair_bounds (p₀ := smallPrimeThreshold ε) (R := Q / 4) (M := 1000)
    hε0 hε1 hp hpP (by positivity) (by norm_num) hδ0 hA0 hB0
    (gcdRatioPairsLe_subset_product A B Q) hsize hbig' ?_
  intro i j Ai Bj Abar Bbar Ωij δij hΩij hδij0 hδij1
  let Q' : ℝ := Q * (p : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℝ))
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hAi_prop : ∀ a ∈ Ai, a ≠ 0 ∧ a.factorization p = i := fun a ha ↦
    ⟨hA0 a (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
  have hBj_prop : ∀ b ∈ Bj, b ≠ 0 ∧ b.factorization p = j := fun b hb ↦
    ⟨hB0 b (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩
  have hAbar_sf : ∀ x ∈ Abar, Squarefree x := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have haA := (Finset.mem_filter.mp ha).1
    exact (hA a haA).squarefree_of_dvd
      (Nat.div_dvd_of_dvd (pow_factorization_dvd (hA0 a haA) hp (hAi_prop a ha).2.symm.le))
  have hBbar_sf : ∀ y ∈ Bbar, Squarefree y := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hbB := (Finset.mem_filter.mp hb).1
    exact (hB b hbB).squarefree_of_dvd
      (Nat.div_dvd_of_dvd (pow_factorization_dvd (hB0 b hbB) hp (hBj_prop b hb).2.symm.le))
  have hΩij_map : Ωij.card ≤ (gcdRatioPairsLe Abar Bbar Q').card := by
    refine Finset.card_le_card_of_injOn (fun ab ↦ (ab.1 / p ^ i, ab.2 / p ^ j)) ?_ ?_
    · intro ab hab
      rcases Finset.mem_inter.mp hab with ⟨habΩ, hab_prod⟩
      rcases Finset.mem_product.mp hab_prod with ⟨haAi, hbBj⟩
      rw [Finset.mem_coe, mem_gcdRatioPairsLe_iff]
      rw [mem_gcdRatioPairsLe_iff] at habΩ
      refine ⟨Finset.mem_image_of_mem _ haAi, Finset.mem_image_of_mem _ hbBj, ?_⟩
      rw [gcdRatio_div_prime_pow (hAi_prop ab.1 haAi).1 (hBj_prop ab.2 hbBj).1 hp
        (hAi_prop ab.1 haAi).2 (hBj_prop ab.2 hbBj).2]
      exact mul_le_mul_of_nonneg_right habΩ.2.2 (Real.rpow_nonneg hpR.le _)
    · intro ab₁ h1 ab₂ h2 heq
      have h1_prod := Finset.mem_product.mp (Finset.mem_inter.mp h1).2
      have h2_prod := Finset.mem_product.mp (Finset.mem_inter.mp h2).2
      have hfst : ab₁.1 / p ^ i = ab₂.1 / p ^ i := congrArg Prod.fst heq
      have hsnd : ab₁.2 / p ^ j = ab₂.2 / p ^ j := congrArg Prod.snd heq
      have ha₁_dvd := pow_factorization_dvd (hAi_prop ab₁.1 h1_prod.1).1 hp
        (hAi_prop ab₁.1 h1_prod.1).2.symm.le
      have ha₂_dvd := pow_factorization_dvd (hAi_prop ab₂.1 h2_prod.1).1 hp
        (hAi_prop ab₂.1 h2_prod.1).2.symm.le
      have hb₁_dvd := pow_factorization_dvd (hBj_prop ab₁.2 h1_prod.2).1 hp
        (hBj_prop ab₁.2 h1_prod.2).2.symm.le
      have hb₂_dvd := pow_factorization_dvd (hBj_prop ab₂.2 h2_prod.2).1 hp
        (hBj_prop ab₂.2 h2_prod.2).2.symm.le
      exact Prod.ext
        (by calc ab₁.1 = ab₁.1 / p ^ i * p ^ i := (Nat.div_mul_cancel ha₁_dvd).symm
          _ = ab₂.1 / p ^ i * p ^ i := by rw [hfst]
          _ = ab₂.1 := Nat.div_mul_cancel ha₂_dvd)
        (by calc ab₁.2 = ab₁.2 / p ^ j * p ^ j := (Nat.div_mul_cancel hb₁_dvd).symm
          _ = ab₂.2 / p ^ j * p ^ j := by rw [hsnd]
          _ = ab₂.2 := Nat.div_mul_cancel hb₂_dvd)
  rcases hΩij with ⟨ab0, hab0⟩
  have hab0_inter := Finset.mem_inter.mp hab0
  have hab0_prod := Finset.mem_product.mp hab0_inter.2
  have hQ'1 : 1 ≤ Q' := by
    have h1le := one_le_gcdRatio_of_ne_zero
      (div_prime_pow_ne_zero (hAi_prop ab0.1 hab0_prod.1).1 hp
        (pow_factorization_dvd (hAi_prop ab0.1 hab0_prod.1).1 hp
          (hAi_prop ab0.1 hab0_prod.1).2.symm.le))
      (div_prime_pow_ne_zero (hBj_prop ab0.2 hab0_prod.2).1 hp
        (pow_factorization_dvd (hBj_prop ab0.2 hab0_prod.2).1 hp
          (hBj_prop ab0.2 hab0_prod.2).2.symm.le))
    rw [gcdRatio_div_prime_pow (hAi_prop ab0.1 hab0_prod.1).1 (hBj_prop ab0.2 hab0_prod.2).1 hp
      (hAi_prop ab0.1 hab0_prod.1).2 (hBj_prop ab0.2 hab0_prod.2).2] at h1le
    exact h1le.trans (mul_le_mul_of_nonneg_right
      (mem_gcdRatioPairsLe_iff.mp hab0_inter.1).2.2 (Real.rpow_nonneg hpR.le _))
  have hpair_size : δij * (Abar.card : ℝ) * (Bbar.card : ℝ) ≤
      ((gcdRatioPairsLe Abar Bbar Q').card : ℝ) := by
    have hAi_ne : (Ai.card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab0.1, hab0_prod.1⟩)).ne'
    have hBj_ne : (Bj.card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab0.2, hab0_prod.2⟩)).ne'
    have heq_lhs : δij * (Abar.card : ℝ) * (Bbar.card : ℝ) =
        (δ * (A.card : ℝ) * (B.card : ℝ) / ((gcdRatioPairsLe A B Q).card : ℝ)) *
          (Ωij.card : ℝ) := by
      dsimp [δij]
      rw [card_image_div_prime_pow hp hAi_prop, card_image_div_prime_pow hp hBj_prop]
      field_simp [hΩ_pos.ne', hA_pos.ne', hB_pos.ne', hAi_ne, hBj_ne]
    rw [heq_lhs]
    exact (mul_le_mul ((div_le_one hΩ_pos).mpr hsize) (Nat.cast_le.mpr hΩij_map)
      (Nat.cast_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsupp_lt : (finsetSupportPrimes (Abar ∪ Bbar)).card <
      (finsetSupportPrimes (A ∪ B)).card :=
    (Finset.card_le_card (finsetSupportPrimes_image_div_subset hp (Finset.filter_subset _ A)
      (Finset.filter_subset _ B) hAi_prop hBj_prop)).trans_lt (Finset.card_erase_lt_of_mem hpP)
  have hmin_bd := hmin hQ'1 hδij0 hδij1 hAbar_sf hBbar_sf hpair_size hsupp_lt
  rw [show Q' / 4 = (Q / 4) * (p : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℝ)) by
    dsimp [Q']; ring] at hmin_bd
  rwa [pow_add, pow_one] at hmin_bd

/-- Global structural property of a minimal counterexample to the square-free GCD-ratio bound:
there exist a square-free positive integer `N` and `Ω' ⊆ gcdRatioPairsLe A B Q` with
`|Ω'| ≥ |gcdRatioPairsLe A B Q| / 2` such that `|v_p(a / N)| + |v_p(b / N)| ≤ 1` for all
`(a, b) ∈ Ω'` and all primes `p`. -/
theorem squarefree_minimal_counterexample {ε Q δ : ℝ} {A B : Finset ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hQ : 0 < Q) (hδ0 : 0 < δ)
    (hA : ∀ a ∈ A, Squarefree a) (hB : ∀ b ∈ B, Squarefree b)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdRatioPairsLe A B Q).card : ℝ))
    (hbig : (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
      δ ^ (-2 - ε) * (Q / 4) < (A.card : ℝ) * (B.card : ℝ))
    (hmin : ∀ {Q' δ' : ℝ} {A' B' : Finset ℕ},
      1 ≤ Q' → 0 < δ' → δ' ≤ 1 →
      (∀ a ∈ A', Squarefree a) → (∀ b ∈ B', Squarefree b) →
      δ' * (A'.card : ℝ) * (B'.card : ℝ) ≤ ((gcdRatioPairsLe A' B' Q').card : ℝ) →
      (finsetSupportPrimes (A' ∪ B')).card < (finsetSupportPrimes (A ∪ B)).card →
      (A'.card : ℝ) * (B'.card : ℝ) ≤
        (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A' ∪ B')).card) *
          δ' ^ (-2 - ε) * (Q' / 4)) :
    ∃ N : ℕ, 0 < N ∧ Squarefree N ∧ ∃ Ω' ⊆ gcdRatioPairsLe A B Q,
      ((gcdRatioPairsLe A B Q).card : ℝ) / 2 ≤ (Ω'.card : ℝ) ∧
        ∀ ab ∈ Ω', ∀ p, p.Prime →
          |padicValRat p ((ab.1 : ℚ) / (N : ℚ))| +
            |padicValRat p ((ab.2 : ℚ) / (N : ℚ))| ≤ 1 := by
  rcases global_conc_of_local hε0 (fun a ha ↦ (hA a ha).ne_zero)
      (fun b hb ↦ (hB b hb).ne_zero) (gcdRatioPairsLe_subset_product A B Q)
      (fun p hpP ↦ squarefree_minimal_counterexample_p hε0 hε1 hQ hδ0 hA hB hsize hbig hmin hpP)
    with ⟨N, hN_pos, hN_supp, Ω', hΩ'_sub, hΩ'_card, hval⟩
  have hN_sf : Squarefree N := by
    refine Nat.squarefree_of_factorization_le_one hN_pos.ne' fun p ↦ ?_
    by_cases hpP : p ∈ finsetSupportPrimes (A ∪ B)
    · rcases (hN_supp p).2 hpP with h0 | ⟨⟨a, ha⟩, _⟩
      · omega
      · exact (Finset.mem_filter.mp ha).2 ▸
          (hA a (Finset.mem_filter.mp ha).1).natFactorization_le_one p
    · rw [(hN_supp p).1 hpP]; exact Nat.zero_le 1
  exact ⟨N, hN_pos, hN_sf, Ω', hΩ'_sub, hΩ'_card, hval⟩

/-- Scale-free `(0, ∞)` square-free extremal GCD-ratio bound at threshold
`smallPrimeThreshold ε`. -/
theorem squarefree_mainthm_pos {ε Q δ : ℝ} {A B : Finset ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hQ : 0 < Q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ a ∈ A, Squarefree a) (hB : ∀ b ∈ B, Squarefree b)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdRatioPairsLe A B Q).card : ℝ)) :
    (A.card : ℝ) * (B.card : ℝ) ≤
      (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
        δ ^ (-2 - ε) * (Q / 4) := by
  have hind : ∀ n : ℕ, ∀ {Q δ : ℝ} {A B : Finset ℕ},
      (finsetSupportPrimes (A ∪ B)).card = n →
      0 < Q → 0 < δ → δ ≤ 1 → (∀ a ∈ A, Squarefree a) → (∀ b ∈ B, Squarefree b) →
      δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdRatioPairsLe A B Q).card : ℝ) →
      (A.card : ℝ) * (B.card : ℝ) ≤
        (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
          δ ^ (-2 - ε) * (Q / 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Q δ A B hn hQ hδ0 hδ1 hA hB hsize
      by_contra hbig
      push Not at hbig
      have hmin : ∀ {Q' δ' : ℝ} {A' B' : Finset ℕ},
          1 ≤ Q' → 0 < δ' → δ' ≤ 1 →
          (∀ a ∈ A', Squarefree a) → (∀ b ∈ B', Squarefree b) →
          δ' * (A'.card : ℝ) * (B'.card : ℝ) ≤ ((gcdRatioPairsLe A' B' Q').card : ℝ) →
          (finsetSupportPrimes (A' ∪ B')).card < (finsetSupportPrimes (A ∪ B)).card →
          (A'.card : ℝ) * (B'.card : ℝ) ≤
            (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A' ∪ B')).card) *
              δ' ^ (-2 - ε) * (Q' / 4) :=
        fun hQ' hδ'0 hδ'1 hA' hB' hsize' hlt ↦
          ih _ (hn ▸ hlt) rfl (zero_lt_one.trans_le hQ') hδ'0 hδ'1 hA' hB' hsize'
      rcases squarefree_minimal_counterexample hε0 hε1 hQ hδ0 hA hB hsize hbig hmin with
        ⟨N, hN_pos, hN_sf, Ω', hΩ'_sub, hΩ'_card, hval⟩
      have hnot := squarefree_not_counterexample hQ hδ0 hN_pos.ne' hA hB hN_sf
        (hΩ'_sub.trans (gcdRatioPairsLe_subset_product A B Q)) (by linarith)
        (fun ab hab ↦ (mem_gcdRatioPairsLe_iff.mp (hΩ'_sub hab)).2.2) hval
      have h1000 : (1000 : ℝ) ≤
          (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) :=
        (pow_one _).symm.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
      have hδpow : δ ^ (-2 : ℝ) ≤ δ ^ (-2 - ε) :=
        Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith)
      have hcmp : 16 * δ ^ (-2 : ℝ) * Q ≤
          (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
            δ ^ (-2 - ε) * (Q / 4) := by
        calc 16 * δ ^ (-2 : ℝ) * Q = 64 * δ ^ (-2 : ℝ) * (Q / 4) := by ring
          _ ≤ 1000 * δ ^ (-2 : ℝ) * (Q / 4) := by
            have : (0 : ℝ) ≤ δ ^ (-2 : ℝ) * (Q / 4) := by positivity
            nlinarith
          _ ≤ (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
                δ ^ (-2 - ε) * (Q / 4) := by gcongr
      linarith
  exact hind _ rfl hQ hδ0 hδ1 hA hB hsize

/-- Square-free extremal GCD-ratio bound (`1 ≤ Q`) at the explicit threshold
`smallPrimeThreshold ε`. -/
theorem squarefree_mainthm_at_threshold {ε Q δ : ℝ} {A B : Finset ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hQ : 1 ≤ Q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ a ∈ A, Squarefree a) (hB : ∀ b ∈ B, Squarefree b)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdRatioPairsLe A B Q).card : ℝ)) :
    (A.card : ℝ) * (B.card : ℝ) ≤
      (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
        δ ^ (-2 - ε) * (Q / 4) :=
  squarefree_mainthm_pos hε0 hε1 (zero_lt_one.trans_le hQ) hδ0 hδ1 hA hB hsize

/-- Extremal GCD-ratio bound for square-free finite sets: for `0 < ε < 1`, there exists `p₀ : ℕ`
such that for all square-free `A, B ⊂ ℕ`, `1 ≤ Q`, and `0 < δ ≤ 1`, if at least `δ |A| |B|` pairs
`(a, b) ∈ A × B` satisfy `a * b / gcd(a, b) ^ 2 ≤ Q`, then
`|A| |B| ≤ 1000 ^ (1 + #smallPrimes(p₀, A ∪ B)) * δ ^ (-2 - ε) * (Q / 4)`. -/
theorem squarefree_mainthm :
    ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∃ p₀ : ℕ, ∀ {Q δ : ℝ} {A B : Finset ℕ},
      1 ≤ Q → 0 < δ → δ ≤ 1 →
      (∀ a ∈ A, Squarefree a) → (∀ b ∈ B, Squarefree b) →
      δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdRatioPairsLe A B Q).card : ℝ) →
      (A.card : ℝ) * (B.card : ℝ) ≤
        (1000 : ℝ) ^ (1 + (smallPrimes p₀ (A ∪ B)).card) * δ ^ (-2 - ε) * (Q / 4) :=
  fun hε0 hε1 ↦ ⟨smallPrimeThreshold _, fun hQ hδ0 hδ1 hA hB hsize ↦
    squarefree_mainthm_at_threshold hε0 hε1 hQ hδ0 hδ1 hA hB hsize⟩

/-- Uniform constant form of the square-free GCD-ratio bound:
`|A| * |B| ≤ C(ε) * δ ^ (-2 - ε) * Q` for square-free sets `A, B`. -/
theorem squarefree_mainthm_crude {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ {Q δ : ℝ} {A B : Finset ℕ},
      1 ≤ Q → 0 < δ → δ ≤ 1 →
      (∀ a ∈ A, Squarefree a) → (∀ b ∈ B, Squarefree b) →
      δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdRatioPairsLe A B Q).card : ℝ) →
      (A.card : ℝ) * (B.card : ℝ) ≤ C * δ ^ (-2 - ε) * Q := by
  let p₀ := smallPrimeThreshold ε
  refine ⟨(1000 : ℝ) ^ (1 + p₀) / 4, by positivity, ?_⟩
  intro Q δ A B hQ hδ0 hδ1 hA hB hsize
  have hsub : smallPrimes p₀ (A ∪ B) ⊆ Finset.Icc 1 p₀ := fun p hp ↦ by
    rw [mem_smallPrimes_iff] at hp
    exact Finset.mem_Icc.mpr ⟨(prime_of_mem_finsetSupportPrimes hp.1).one_lt.le, hp.2⟩
  have hpow : (1000 : ℝ) ^ (1 + (smallPrimes p₀ (A ∪ B)).card) ≤ (1000 : ℝ) ^ (1 + p₀) :=
    pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add_left ((Finset.card_le_card hsub).trans_eq (by simp)) 1)
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  calc (A.card : ℝ) * (B.card : ℝ)
      ≤ (1000 : ℝ) ^ (1 + (smallPrimes p₀ (A ∪ B)).card) * δ ^ (-2 - ε) * (Q / 4) :=
        squarefree_mainthm_at_threshold hε0 hε1 hQ hδ0 hδ1 hA hB hsize
    _ ≤ (1000 : ℝ) ^ (1 + p₀) * δ ^ (-2 - ε) * (Q / 4) := by gcongr
    _ = ((1000 : ℝ) ^ (1 + p₀) / 4) * δ ^ (-2 - ε) * Q := by ring

/-- Deduction of the dyadic-interval extremal GCD bound for square-free sets `A, B` by
specializing `squarefree_mainthm_at_threshold` to `Q = 4 * X * Y / D ^ 2`. -/
theorem mainthm_of_squarefree {ε X Y D δ : ℝ} {A B : Finset ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDmin : D ≤ min X Y)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hB : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y)
    (hAsf : ∀ a ∈ A, Squarefree a) (hBsf : ∀ b ∈ B, Squarefree b)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ)) :
    (A.card : ℝ) * (B.card : ℝ) ≤
      (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
        δ ^ (-2 - ε) * (X * Y / D ^ 2) := by
  let Q : ℝ := 4 * X * Y / D ^ 2
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hQ1 : 1 ≤ Q := by
    rw [show Q = 4 * X * Y / D ^ 2 from rfl, one_le_div (sq_pos_of_pos hDpos)]
    have hD2 : D ^ 2 ≤ X * Y := by
      rw [sq]
      exact mul_le_mul (hDmin.trans (min_le_left X Y)) (hDmin.trans (min_le_right X Y))
        hDpos.le (by positivity)
    have hXY : 0 ≤ X * Y := by positivity
    linarith
  have hsub : gcdPairsGe A B D ⊆ gcdRatioPairsLe A B Q := fun ab hab ↦ by
    rw [mem_gcdPairsGe_iff] at hab
    rw [mem_gcdRatioPairsLe_iff]
    refine ⟨hab.1, hab.2.1, ?_⟩
    have hnum : (ab.1 : ℝ) * (ab.2 : ℝ) ≤ 4 * X * Y := by
      calc (ab.1 : ℝ) * (ab.2 : ℝ) ≤ (2 * X) * (2 * Y) :=
            mul_le_mul (hA ab.1 hab.1).2 (hB ab.2 hab.2.1).2 (by positivity) (by positivity)
        _ = 4 * X * Y := by ring
    have hden : D ^ 2 ≤ (Nat.gcd ab.1 ab.2 : ℝ) ^ 2 := by gcongr; exact hab.2.2
    exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hDpos) hden
  have hres := squarefree_mainthm_at_threshold hε0 hε1 hQ1 hδ0 hδ1 hAsf hBsf
    (hsize.trans (Nat.cast_le.mpr (Finset.card_le_card hsub)))
  rwa [show Q / 4 = X * Y / D ^ 2 by dsimp [Q]; ring] at hres

/-- Joint intended-domain non-vacuity witness for `squarefree_mainthm`:
`A = B = {6, 10, 15}`, `Q = 10`, `δ = 7 / 9` (the 7 pairs other than `(6, 10)` and `(10, 6)`
have `a * b / gcd(a, b) ^ 2 ≤ 10`), and `ε = 1 / 2`. -/
theorem squarefree_mainthm_witness :
    ∃ p₀ : ℕ,
      let Q : ℝ := 10
      let δ : ℝ := 7 / 9
      let ε : ℝ := 1 / 2
      let A : Finset ℕ := {6, 10, 15}
      let B : Finset ℕ := {6, 10, 15}
      0 < ε ∧ ε < 1 ∧ 1 ≤ Q ∧ 0 < δ ∧ δ ≤ 1 ∧
        (∀ a ∈ A, Squarefree a) ∧ (∀ b ∈ B, Squarefree b) ∧
        δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdRatioPairsLe A B Q).card : ℝ) ∧
        (A.card : ℝ) * (B.card : ℝ) ≤
          (1000 : ℝ) ^ (1 + (smallPrimes p₀ (A ∪ B)).card) * δ ^ (-2 - ε) * (Q / 4) := by
  rcases squarefree_mainthm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) with ⟨p₀, hp₀⟩
  let Q : ℝ := 10
  let δ : ℝ := 7 / 9
  let A : Finset ℕ := {6, 10, 15}
  have h6 : Squarefree 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.squarefree_mul (by decide)]
    exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have h10 : Squarefree 10 := by
    rw [show (10 : ℕ) = 2 * 5 by decide, Nat.squarefree_mul (by decide)]
    exact ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have h15 : Squarefree 15 := by
    rw [show (15 : ℕ) = 3 * 5 by decide, Nat.squarefree_mul (by decide)]
    exact ⟨Nat.prime_three.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hAsf : ∀ a ∈ A, Squarefree a := fun a ha ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hsub : ((A ×ˢ A).filter fun ab ↦ ab ≠ (6, 10) ∧ ab ≠ (10, 6)) ⊆
      gcdRatioPairsLe A A Q := by
    intro ⟨a, b⟩ hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨ha, hb⟩, hne1, hne2⟩
    rw [mem_gcdRatioPairsLe_iff]
    refine ⟨ha, hb, ?_⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · norm_num [Q]
    · exact absurd rfl hne1
    · norm_num [Q]
    · exact absurd rfl hne2
    · norm_num [Q]
    · norm_num [Q]
    · norm_num [Q]
    · norm_num [Q]
    · norm_num [Q]
  have hcard7 : (7 : ℕ) ≤ (gcdRatioPairsLe A A Q).card :=
    (by decide : 7 = ((A ×ˢ A).filter fun ab ↦ ab ≠ (6, 10) ∧ ab ≠ (10, 6)).card).trans_le
      (Finset.card_le_card hsub)
  have hsize : δ * (A.card : ℝ) * (A.card : ℝ) ≤ ((gcdRatioPairsLe A A Q).card : ℝ) := by
    have hA3 : A.card = 3 := by decide
    have h7 : (7 : ℝ) ≤ ((gcdRatioPairsLe A A Q).card : ℝ) := by exact_mod_cast hcard7
    rw [hA3]
    norm_num [δ] at h7 ⊢
    linarith
  exact ⟨p₀, by norm_num, by norm_num, by norm_num [Q], by norm_num [δ], by norm_num [δ],
    hAsf, hAsf, hsize, hp₀ (by norm_num [Q]) (by norm_num [δ]) (by norm_num [δ]) hAsf hAsf hsize⟩

end SquareFreeMainTheorem

section NonSquareFreeCounterexample

/-- Pairs `(m, n)` of positive square-free coprime integers with `m * n ≤ ⌊X⌋₊`. -/
noncomputable def nonSquarefreePairSet (X : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌊X⌋₊) ×ˢ (Finset.Icc 1 ⌊X⌋₊)).filter fun mn ↦
    mn.1 * mn.2 ≤ ⌊X⌋₊ ∧ Squarefree mn.1 ∧ Squarefree mn.2 ∧ Nat.Coprime mn.1 mn.2

lemma nonSquarefreePairSet_def (X : ℝ) :
    nonSquarefreePairSet X = ((Finset.Icc 1 ⌊X⌋₊) ×ˢ (Finset.Icc 1 ⌊X⌋₊)).filter fun mn ↦
      mn.1 * mn.2 ≤ ⌊X⌋₊ ∧ Squarefree mn.1 ∧ Squarefree mn.2 ∧ Nat.Coprime mn.1 mn.2 := rfl

@[simp, grind =]
lemma mem_nonSquarefreePairSet_iff {X : ℝ} {mn : ℕ × ℕ} :
    mn ∈ nonSquarefreePairSet X ↔
      1 ≤ mn.1 ∧ mn.1 ≤ ⌊X⌋₊ ∧ 1 ≤ mn.2 ∧ mn.2 ≤ ⌊X⌋₊ ∧
        mn.1 * mn.2 ≤ ⌊X⌋₊ ∧ Squarefree mn.1 ∧ Squarefree mn.2 ∧ Nat.Coprime mn.1 mn.2 := by
  simp [nonSquarefreePairSet_def, Finset.mem_Icc, and_assoc]

/-- Non-square-free extremal counterexample set
`A = {primorial ⌊X⌋₊ * m / n : m * n ≤ X, Squarefree m, Squarefree n, Coprime m n}`. -/
noncomputable def nonSquarefreeSet (X : ℝ) : Finset ℕ :=
  (nonSquarefreePairSet X).image fun mn ↦ primorial ⌊X⌋₊ * mn.1 / mn.2

lemma nonSquarefreeSet_def (X : ℝ) :
    nonSquarefreeSet X =
      (nonSquarefreePairSet X).image fun mn ↦ primorial ⌊X⌋₊ * mn.1 / mn.2 := rfl

@[simp, grind =]
lemma mem_nonSquarefreeSet_iff {X : ℝ} {a : ℕ} :
    a ∈ nonSquarefreeSet X ↔
      ∃ m n : ℕ, (m, n) ∈ nonSquarefreePairSet X ∧ primorial ⌊X⌋₊ * m / n = a := by
  simp [nonSquarefreeSet_def]

private lemma dvd_primorial_of_squarefree_le {X : ℝ} {n : ℕ}
    (hn_sf : Squarefree n) (hn_le : n ≤ ⌊X⌋₊) : n ∣ primorial ⌊X⌋₊ := by
  rw [← Nat.prod_primeFactors_of_squarefree hn_sf]
  refine Finset.prod_primes_dvd _ (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).dvd_primorial_iff.mpr ?_
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn_sf.ne_zero)
    (Nat.dvd_of_mem_primeFactors hp)).trans hn_le

private lemma nonSquarefreeSet_injOn (X : ℝ) :
    Set.InjOn (fun mn : ℕ × ℕ ↦ primorial ⌊X⌋₊ * mn.1 / mn.2)
      (nonSquarefreePairSet X : Set (ℕ × ℕ)) := by
  intro mn₁ h1 mn₂ h2 heq
  dsimp only at heq
  rcases mem_nonSquarefreePairSet_iff.mp h1 with ⟨_, _, _, hn1_le, _, _, hn1_sf, hcop1⟩
  rcases mem_nonSquarefreePairSet_iff.mp h2 with ⟨hm2, _, _, hn2_le, _, _, hn2_sf, hcop2⟩
  have hdvd1 : mn₁.2 ∣ primorial ⌊X⌋₊ * mn₁.1 :=
    (dvd_primorial_of_squarefree_le hn1_sf hn1_le).mul_right _
  have hdvd2 : mn₂.2 ∣ primorial ⌊X⌋₊ * mn₂.1 :=
    (dvd_primorial_of_squarefree_le hn2_sf hn2_le).mul_right _
  have hmul : primorial ⌊X⌋₊ * mn₁.1 * mn₂.2 = primorial ⌊X⌋₊ * mn₂.1 * mn₁.2 := by
    calc primorial ⌊X⌋₊ * mn₁.1 * mn₂.2
        = (primorial ⌊X⌋₊ * mn₁.1 / mn₁.2 * mn₁.2) * mn₂.2 := by rw [Nat.div_mul_cancel hdvd1]
      _ = (primorial ⌊X⌋₊ * mn₂.1 / mn₂.2 * mn₂.2) * mn₁.2 := by rw [heq]; ring
      _ = primorial ⌊X⌋₊ * mn₂.1 * mn₁.2 := by rw [Nat.div_mul_cancel hdvd2]
  have hm_eq : mn₁.1 * mn₂.2 = mn₂.1 * mn₁.2 :=
    Nat.eq_of_mul_eq_mul_left (primorial_pos ⌊X⌋₊) (by linarith)
  have hfst : mn₁.1 = mn₂.1 := Nat.dvd_antisymm
    (hcop1.dvd_of_dvd_mul_right ⟨mn₂.2, hm_eq.symm⟩)
    (hcop2.dvd_of_dvd_mul_right ⟨mn₁.2, hm_eq⟩)
  have hsnd : mn₁.2 = mn₂.2 :=
    Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le Nat.zero_lt_one hm2) (hfst ▸ hm_eq).symm
  exact Prod.ext hfst hsnd

/-- Pairwise GCD-ratio upper bound on `nonSquarefreeSet X`:
for all `a₁, a₂ ∈ nonSquarefreeSet X` (`1 ≤ X`), `a₁ * a₂ / gcd(a₁, a₂) ^ 2 ≤ X ^ 2`. -/
theorem nonSquarefreeSet_ratio_le {X : ℝ} (hX : 1 ≤ X) {a₁ a₂ : ℕ}
    (ha₁ : a₁ ∈ nonSquarefreeSet X) (ha₂ : a₂ ∈ nonSquarefreeSet X) :
    (a₁ : ℝ) * (a₂ : ℝ) / (Nat.gcd a₁ a₂ : ℝ) ^ 2 ≤ X ^ 2 := by
  rcases mem_nonSquarefreeSet_iff.mp ha₁ with ⟨m₁, n₁, h1, rfl⟩
  rcases mem_nonSquarefreeSet_iff.mp ha₂ with ⟨m₂, n₂, h2, rfl⟩
  rcases mem_nonSquarefreePairSet_iff.mp h1 with ⟨hm1, _, _, hn1_le, hmn1, _, hn1_sf, _⟩
  rcases mem_nonSquarefreePairSet_iff.mp h2 with ⟨hm2, _, _, hn2_le, hmn2, _, hn2_sf, _⟩
  have hx1_mul : (primorial ⌊X⌋₊ * m₁ / n₁) * n₁ = primorial ⌊X⌋₊ * m₁ :=
    Nat.div_mul_cancel ((dvd_primorial_of_squarefree_le hn1_sf hn1_le).mul_right _)
  have hx2_mul : (primorial ⌊X⌋₊ * m₂ / n₂) * n₂ = primorial ⌊X⌋₊ * m₂ :=
    Nat.div_mul_cancel ((dvd_primorial_of_squarefree_le hn2_sf hn2_le).mul_right _)
  have hx1_ne : primorial ⌊X⌋₊ * m₁ / n₁ ≠ 0 := fun hx0 ↦
    absurd (by rw [← hx1_mul, hx0, zero_mul]) (mul_ne_zero (primorial_pos ⌊X⌋₊).ne' (by omega))
  have hx2_ne : primorial ⌊X⌋₊ * m₂ / n₂ ≠ 0 := fun hx0 ↦
    absurd (by rw [← hx2_mul, hx0, zero_mul]) (mul_ne_zero (primorial_pos ⌊X⌋₊).ne' (by omega))
  have hgcd_ne : Nat.gcd (primorial ⌊X⌋₊ * m₁ / n₁) (primorial ⌊X⌋₊ * m₂ / n₂) ≠ 0 :=
    Nat.gcd_ne_zero_left hx1_ne
  have hm_ne : m₁ * n₁ * m₂ * n₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) hn1_sf.ne_zero) (by omega)) hn2_sf.ne_zero
  have hdvd : (primorial ⌊X⌋₊ * m₁ / n₁) * (primorial ⌊X⌋₊ * m₂ / n₂) ∣
      (m₁ * n₁ * m₂ * n₂) *
        (Nat.gcd (primorial ⌊X⌋₊ * m₁ / n₁) (primorial ⌊X⌋₊ * m₂ / n₂)) ^ 2 := by
    refine (Nat.factorization_le_iff_dvd (mul_ne_zero hx1_ne hx2_ne)
      (mul_ne_zero hm_ne (pow_ne_zero 2 hgcd_ne))).mp fun q ↦ ?_
    rw [Nat.factorization_mul hx1_ne hx2_ne, Nat.factorization_mul hm_ne (pow_ne_zero 2 hgcd_ne),
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by omega) hn1_sf.ne_zero) (by omega))
        hn2_sf.ne_zero,
      Nat.factorization_mul (mul_ne_zero (by omega) hn1_sf.ne_zero) (by omega),
      Nat.factorization_mul (by omega) hn1_sf.ne_zero,
      Nat.factorization_pow, Nat.factorization_gcd hx1_ne hx2_ne]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.inf_apply]
    have hf1 : (primorial ⌊X⌋₊ * m₁ / n₁).factorization q + n₁.factorization q =
        (primorial ⌊X⌋₊).factorization q + m₁.factorization q := by
      have h := congrFun (congrArg DFunLike.coe (congrArg Nat.factorization hx1_mul)) q
      rwa [Nat.factorization_mul hx1_ne hn1_sf.ne_zero,
        Nat.factorization_mul (primorial_pos ⌊X⌋₊).ne' (by omega)] at h
    have hf2 : (primorial ⌊X⌋₊ * m₂ / n₂).factorization q + n₂.factorization q =
        (primorial ⌊X⌋₊).factorization q + m₂.factorization q := by
      have h := congrFun (congrArg DFunLike.coe (congrArg Nat.factorization hx2_mul)) q
      rwa [Nat.factorization_mul hx2_ne hn2_sf.ne_zero,
        Nat.factorization_mul (primorial_pos ⌊X⌋₊).ne' (by omega)] at h
    omega
  have hle_R : ((primorial ⌊X⌋₊ * m₁ / n₁ : ℕ) : ℝ) * ((primorial ⌊X⌋₊ * m₂ / n₂ : ℕ) : ℝ) ≤
      (m₁ * n₁ : ℕ) * (m₂ * n₂ : ℕ) *
        (Nat.gcd (primorial ⌊X⌋₊ * m₁ / n₁) (primorial ⌊X⌋₊ * m₂ / n₂) : ℝ) ^ 2 := by
    have hnat := Nat.le_of_dvd
      (Nat.pos_of_ne_zero (mul_ne_zero hm_ne (pow_ne_zero 2 hgcd_ne))) hdvd
    have hR : (((primorial ⌊X⌋₊ * m₁ / n₁) * (primorial ⌊X⌋₊ * m₂ / n₂) : ℕ) : ℝ) ≤
        (((m₁ * n₁ * m₂ * n₂) *
          (Nat.gcd (primorial ⌊X⌋₊ * m₁ / n₁) (primorial ⌊X⌋₊ * m₂ / n₂)) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hR ⊢
    linarith
  have hgcd_pos :
      (0 : ℝ) < (Nat.gcd (primorial ⌊X⌋₊ * m₁ / n₁) (primorial ⌊X⌋₊ * m₂ / n₂) : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hgcd_ne))
  have hm1n1 : ((m₁ * n₁ : ℕ) : ℝ) ≤ X :=
    (Nat.cast_le.mpr hmn1).trans (Nat.floor_le (zero_le_one.trans hX))
  have hm2n2 : ((m₂ * n₂ : ℕ) : ℝ) ≤ X :=
    (Nat.cast_le.mpr hmn2).trans (Nat.floor_le (zero_le_one.trans hX))
  calc ((primorial ⌊X⌋₊ * m₁ / n₁ : ℕ) : ℝ) * ((primorial ⌊X⌋₊ * m₂ / n₂ : ℕ) : ℝ) /
        (Nat.gcd (primorial ⌊X⌋₊ * m₁ / n₁) (primorial ⌊X⌋₊ * m₂ / n₂) : ℝ) ^ 2
      ≤ ((m₁ * n₁ : ℕ) : ℝ) * ((m₂ * n₂ : ℕ) : ℝ) := (div_le_iff₀ hgcd_pos).mpr hle_R
    _ ≤ X * X := mul_le_mul hm1n1 hm2n2 (Nat.cast_nonneg _) (zero_le_one.trans hX)
    _ = X ^ 2 := (sq X).symm

private def coprimeSix (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (Nat.Coprime · 6)

private def coprimeSixPairs (M : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter fun mn ↦
    mn.1 * mn.2 ≤ M ∧ Nat.Coprime mn.1 6 ∧ Nat.Coprime mn.2 6

private lemma coprime_six_iff_not_dvd {n : ℕ} : Nat.Coprime n 6 ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
  have h2 : Nat.Coprime n 2 ↔ ¬ 2 ∣ n := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
  have h3 : Nat.Coprime n 3 ↔ ¬ 3 ∣ n := by
    rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right, h2, h3]

private lemma sum_coprimeSix_identity (g : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ coprimeSix M, g m + ∑ j ∈ Finset.Icc 1 (M / 2), g (2 * j) +
        ∑ j ∈ Finset.Icc 1 (M / 3), g (3 * j) =
      ∑ m ∈ Finset.Icc 1 M, g m + ∑ j ∈ Finset.Icc 1 (M / 6), g (6 * j) := by
  let A₂ := (Finset.Icc 1 M).filter (2 ∣ ·)
  let A₃ := (Finset.Icc 1 M).filter (3 ∣ ·)
  have hdiff : Finset.Icc 1 M \ (A₂ ∪ A₃) = coprimeSix M := by
    ext m
    simp only [A₂, A₃, coprimeSix, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Icc, coprime_six_iff_not_dvd]
    tauto
  have hinter : A₂ ∩ A₃ = (Finset.Icc 1 M).filter (6 ∣ ·) := by
    ext m
    simp only [A₂, A₃, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hsum_dvd : ∀ d : ℕ, 0 < d →
      ∑ j ∈ Finset.Icc 1 (M / d), g (d * j) =
        ∑ m ∈ (Finset.Icc 1 M).filter (d ∣ ·), g m := by
    intro d hd
    refine Finset.sum_bij (fun j _ ↦ d * j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by nlinarith, (Nat.mul_le_mul_left d hj.2).trans (Nat.mul_div_le M d)⟩,
        dvd_mul_right d j⟩
    · intro j₁ _ j₂ _ h; exact Nat.mul_left_cancel hd h
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      exact ⟨m / d, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) hd, Nat.div_le_div_right hm.1.2⟩,
        Nat.mul_div_cancel' hm.2⟩
  have hsdiff := Finset.sum_sdiff (Finset.union_subset
    (Finset.filter_subset (2 ∣ ·) (Finset.Icc 1 M))
    (Finset.filter_subset (3 ∣ ·) (Finset.Icc 1 M))) (f := g)
  have hunion := Finset.sum_union_inter (s₁ := A₂) (s₂ := A₃) (f := g)
  rw [hdiff] at hsdiff
  rw [hinter, ← hsum_dvd 2 (by decide), ← hsum_dvd 3 (by decide),
    ← hsum_dvd 6 (by decide)] at hunion
  linarith

private lemma coprimeSix_card_bounds (K : ℕ) :
    (K : ℝ) / 3 - 1 / 3 ≤ ((coprimeSix K).card : ℝ) ∧
      ((coprimeSix K).card : ℝ) ≤ (K : ℝ) / 3 + 2 / 3 := by
  have hid := sum_coprimeSix_identity (fun _ ↦ (1 : ℝ)) K
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, add_tsub_cancel_right] at hid
  have hnat : (coprimeSix K).card + K / 2 + K / 3 = K + K / 6 := by exact_mod_cast hid
  have hlo : (K : ℝ) ≤ 3 * ((coprimeSix K).card : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ _)
  have hhi : 3 * ((coprimeSix K).card : ℝ) ≤ (K : ℝ) + 2 :=
    by exact_mod_cast (by omega : _ ≤ K + 2)
  exact ⟨by linarith, by linarith⟩

private lemma log_two_three_six_bounds :
    Real.log 2 < 1 ∧ Real.log 3 < 2 ∧ Real.log 6 < 3 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hexp3 : (6 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]; nlinarith
  exact ⟨(Real.log_lt_log (by norm_num) hexp1).trans_eq (Real.log_exp 1),
    (Real.log_lt_log (by norm_num) hexp2).trans_eq (Real.log_exp 2),
    (Real.log_lt_log (by norm_num) hexp3).trans_eq (Real.log_exp 3)⟩

private lemma harmonic_div_ge_log_sub {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) :
    Real.log (M : ℝ) - Real.log (d : ℝ) ≤ (harmonic (M / d) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdiv : (M : ℝ) / (d : ℝ) ≤ ((M / d + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hdpos]
    exact_mod_cast (by have := Nat.lt_div_mul_add (a := M) hd; linarith : M ≤ (M / d + 1) * d)
  calc Real.log (M : ℝ) - Real.log (d : ℝ)
      = Real.log ((M : ℝ) / (d : ℝ)) := (Real.log_div hMpos.ne' hdpos.ne').symm
    _ ≤ Real.log ((M / d + 1 : ℕ) : ℝ) := Real.log_le_log (div_pos hMpos hdpos) hdiv
    _ ≤ (harmonic (M / d) : ℝ) := log_add_one_le_harmonic (M / d)

private lemma harmonic_div_le_one_add_log {M d : ℕ} (hM : 1 ≤ M) :
    (harmonic (M / d) : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  by_cases h0 : M / d = 0
  · rw [h0, harmonic_zero, Rat.cast_zero]
    linarith [Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ))]
  · have hpos : (0 : ℝ) < ((M / d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (harmonic_le_one_add_log (M / d)).trans (by gcongr; exact Nat.div_le_self M d)

private lemma sumInvCoprimeSix_bounds {M : ℕ} (hM : 1 ≤ M) :
    (1 / 3 : ℝ) * Real.log (M : ℝ) - 2 ≤ (∑ m ∈ coprimeSix M, (m : ℝ)⁻¹) ∧
      (∑ m ∈ coprimeSix M, (m : ℝ)⁻¹) ≤ (1 / 3 : ℝ) * Real.log (M : ℝ) + 3 := by
  have hid := sum_coprimeSix_identity (fun m ↦ (m : ℝ)⁻¹) M
  have hharm : ∀ n : ℕ, (∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹) = (harmonic n : ℝ) := fun n ↦ by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp
  have hscale : ∀ d : ℕ, (∑ j ∈ Finset.Icc 1 (M / d), ((d * j : ℕ) : ℝ)⁻¹) =
      (d : ℝ)⁻¹ * (harmonic (M / d) : ℝ) := fun d ↦ by
    rw [← hharm (M / d), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.cast_mul, mul_inv]
  rw [hscale 2, hscale 3, hscale 6, hharm M] at hid
  have hH_lo : Real.log (M : ℝ) ≤ (harmonic M : ℝ) :=
    (Real.log_le_log (Nat.cast_pos.mpr hM) (by exact_mod_cast Nat.le_succ M)).trans
      (log_add_one_le_harmonic M)
  have hH_hi : (harmonic M : ℝ) ≤ 1 + Real.log (M : ℝ) := harmonic_le_one_add_log M
  have h2_lo := harmonic_div_ge_log_sub hM (by decide : 1 ≤ 2)
  have h3_lo := harmonic_div_ge_log_sub hM (by decide : 1 ≤ 3)
  have h6_lo := harmonic_div_ge_log_sub hM (by decide : 1 ≤ 6)
  have h2_hi := harmonic_div_le_one_add_log (d := 2) hM
  have h3_hi := harmonic_div_le_one_add_log (d := 3) hM
  have h6_hi := harmonic_div_le_one_add_log (d := 6) hM
  have hlogs := log_two_three_six_bounds
  norm_num at hid h2_lo h3_lo h6_lo
  constructor <;> linarith

private lemma coprimeSixPairs_card_eq (M : ℕ) :
    (coprimeSixPairs M).card = ∑ m ∈ coprimeSix M, (coprimeSix (M / m)).card := by
  have heq : coprimeSixPairs M =
      (coprimeSix M).biUnion fun m ↦ (coprimeSix (M / m)).image (fun n ↦ (m, n)) := by
    ext ⟨m, n⟩
    simp only [coprimeSixPairs, coprimeSix, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hm1, _⟩, ⟨hn1, _⟩⟩, hmn, hcm, hcn⟩
      exact ⟨m, ⟨⟨hm1, (Nat.le_mul_of_pos_right m hn1).trans hmn⟩, hcm⟩,
        n, ⟨⟨hn1, (Nat.le_div_iff_mul_le hm1).mpr (by rwa [mul_comm])⟩, hcn⟩, rfl⟩
    · rintro ⟨m', ⟨⟨hm1, hmM⟩, hcm⟩, n', ⟨⟨hn1, hn_div⟩, hcn⟩, hpair⟩
      rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
      have hmn : m' * n' ≤ M := (Nat.mul_le_mul_left m' hn_div).trans (Nat.mul_div_le M m')
      exact ⟨⟨⟨hm1, hmM⟩, ⟨hn1, (Nat.le_mul_of_pos_left n' hm1).trans hmn⟩⟩, hmn, hcm, hcn⟩
  rw [heq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun m _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
      (Prod.ext_iff.mp h).2
  · intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, ha1⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, ha2⟩
    exact hne ((congrArg Prod.fst ha1).trans (congrArg Prod.fst ha2).symm)

private lemma coprimeSixPairs_card_lower (N : ℕ) (hN : 1 ≤ N) :
    (1 / 9 : ℝ) * (N : ℝ) * Real.log (N : ℝ) - (4 / 3 : ℝ) * (N : ℝ) ≤
      ((coprimeSixPairs N).card : ℝ) := by
  rw [coprimeSixPairs_card_eq N, Nat.cast_sum]
  have hterm : ∀ m ∈ coprimeSix N,
      (N : ℝ) / 3 * (m : ℝ)⁻¹ - 2 / 3 ≤ ((coprimeSix (N / m)).card : ℝ) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hdiv_ge : (N : ℝ) / (m : ℝ) - 1 ≤ ((N / m : ℕ) : ℝ) := by
      have hltR : (N : ℝ) < (m : ℝ) * (((N / m : ℕ) : ℝ) + 1) := by
        exact_mod_cast (by have := Nat.lt_div_mul_add (a := N) hm1
                           linarith : N < m * (N / m + 1))
      rw [sub_le_iff_le_add, div_le_iff₀' (Nat.cast_pos.mpr hm1)]
      exact hltR.le
    have hc := (coprimeSix_card_bounds (N / m)).1
    rw [show (N : ℝ) / 3 * (m : ℝ)⁻¹ = ((N : ℝ) / (m : ℝ)) / 3 by ring]
    linarith
  have hsum_ge := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_ge
  have hS := (sumInvCoprimeSix_bounds hN).1
  have hcN : ((coprimeSix N).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma coprimeSixPairs_card_upper (M : ℕ) (hM : 1 ≤ M) :
    ((coprimeSixPairs M).card : ℝ) ≤
      (1 / 9 : ℝ) * (M : ℝ) * Real.log (M : ℝ) + 2 * (M : ℝ) := by
  rw [coprimeSixPairs_card_eq M, Nat.cast_sum]
  have hterm : ∀ m ∈ coprimeSix M,
      ((coprimeSix (M / m)).card : ℝ) ≤ (M : ℝ) / 3 * (m : ℝ)⁻¹ + 2 / 3 := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hdiv_le : ((M / m : ℕ) : ℝ) ≤ (M : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀' (Nat.cast_pos.mpr hm1)]
      exact_mod_cast Nat.mul_div_le M m
    have hc := (coprimeSix_card_bounds (M / m)).2
    rw [show (M : ℝ) / 3 * (m : ℝ)⁻¹ = ((M : ℝ) / (m : ℝ)) / 3 by ring]
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hS := (sumInvCoprimeSix_bounds hM).2
  have hcM := (coprimeSix_card_bounds M).2
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  nlinarith

private lemma coprimeSixPairs_div_prime_sq_upper {N p : ℕ} (hN : 1 ≤ N) (hp : p.Prime) :
    ((coprimeSixPairs (N / p ^ 2)).card : ℝ) ≤
      ((1 / 9 : ℝ) * Real.log (N : ℝ) + 2) * (N : ℝ) / (p : ℝ) ^ 2 := by
  have hpR : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hp.pos)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  by_cases h0 : N / p ^ 2 = 0
  · rw [h0]
    have hemp : coprimeSixPairs 0 = ∅ := by decide
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hM : 1 ≤ N / p ^ 2 := Nat.pos_of_ne_zero h0
    have hMR : ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
      rw [le_div_iff₀ hpR]
      exact_mod_cast (mul_comm _ (p ^ 2) ▸ Nat.mul_div_le N (p ^ 2))
    have hlog_le : Real.log ((N / p ^ 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr (Nat.div_le_self N (p ^ 2)))
    calc ((coprimeSixPairs (N / p ^ 2)).card : ℝ)
        ≤ ((1 / 9 : ℝ) * Real.log ((N / p ^ 2 : ℕ) : ℝ) + 2) * ((N / p ^ 2 : ℕ) : ℝ) := by
          linarith [coprimeSixPairs_card_upper (N / p ^ 2) hM]
      _ ≤ ((1 / 9 : ℝ) * Real.log (N : ℝ) + 2) * ((N : ℝ) / (p : ℝ) ^ 2) :=
          mul_le_mul (by linarith) hMR (Nat.cast_nonneg _) (by positivity)
      _ = ((1 / 9 : ℝ) * Real.log (N : ℝ) + 2) * (N : ℝ) / (p : ℝ) ^ 2 := by ring

private lemma sum_odd_inv_sq_telescope (M : ℕ) :
    ∑ k ∈ Finset.Icc 10 M, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 40 := by
  have hgen : ∀ n : ℕ, ∑ k ∈ Finset.Icc 10 n, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤
      if 10 ≤ n then (1 / 4 : ℝ) * (1 / 10 - 1 / ((n : ℝ) + 1)) else 0 := by
    intro n
    induction n with
    | zero =>
      rw [show Finset.Icc 10 0 = ∅ from by decide, Finset.sum_empty]
      simp
    | succ m ih =>
      by_cases hm : 10 ≤ m + 1
      · have hIcc : Finset.Icc 10 (m + 1) = insert (m + 1) (Finset.Icc 10 m) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        split_ifs
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hstep : (1 : ℝ) / ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2 ≤
            (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := by
          push_cast
          rw [div_le_iff₀ (by positivity)]
          have hmul : (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) *
              (2 * ((m : ℝ) + 1) + 1) ^ 2 =
              ((2 * ((m : ℝ) + 1) + 1) ^ 2) / (4 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
            field_simp [hm1.ne', hm2.ne']; ring
          rw [hmul, le_div_iff₀ (by positivity)]
          nlinarith
        by_cases hm10 : 10 ≤ m
        · split_ifs at ih
          push_cast at ih hstep ⊢
          rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
          linarith
        · have hm9 : m = 9 := by omega
          subst hm9
          rw [show Finset.Icc 10 9 = ∅ from by decide, Finset.sum_empty]
          norm_num
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        split_ifs
        exact le_rfl
  have hM := hgen M
  split_ifs at hM with h10
  · have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith
  · linarith

private lemma sum_prime_ge_five_inv_sq_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 11 / 100 := by
  let S₀ : Finset ℕ := {5, 7, 11, 13, 17, 19}
  let S₁ : Finset ℕ := (Finset.Icc 10 (N / 2)).image fun k ↦ 2 * k + 1
  have hsub : (Finset.Icc 5 N).filter Nat.Prime ⊆ S₀ ∪ S₁ := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp5, hpN⟩, hprime⟩
    rw [Finset.mem_union]
    by_cases hp19 : p ≤ 19
    · exact Or.inl ((by decide : ∀ q ∈ Finset.Icc 5 19, q.Prime → q ∈ S₀) p
        (Finset.mem_Icc.mpr ⟨hp5, hp19⟩) hprime)
    · have hodd : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
      exact Or.inr
        (Finset.mem_image.mpr ⟨p / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
  have hunion : ∑ p ∈ S₀ ∪ S₁, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ p ∈ S₀, (1 : ℝ) / (p : ℝ) ^ 2 + ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) ^ 2 := by
    have h := Finset.sum_union_inter (s₁ := S₀) (s₂ := S₁) (f := fun p ↦ (1 : ℝ) / (p : ℝ) ^ 2)
    have hnn : 0 ≤ ∑ p ∈ S₀ ∩ S₁, (1 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hsum_le : ∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ p ∈ S₀, (1 : ℝ) / (p : ℝ) ^ 2 + ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans hunion
  have hS0 : ∑ p ∈ S₀, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 81 / 1000 := by norm_num [S₀]
  have hS1 : ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 40 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by change 2 * a + 1 = 2 * b + 1 at h; omega)]
    exact sum_odd_inv_sq_telescope (N / 2)
  linarith

private lemma five_le_prime_of_coprime_six {p m : ℕ} (hp : p.Prime)
    (hcm : Nat.Coprime m 6) (hpm : p ∣ m) : 5 ≤ p := by
  rcases hp.eq_two_or_odd with rfl | _
  · exact absurd hpm (coprime_six_iff_not_dvd.mp hcm).1
  · by_cases hp3 : p = 3
    · subst hp3; exact absurd hpm (coprime_six_iff_not_dvd.mp hcm).2
    · have := hp.two_le; omega

private lemma card_coprimeSixPairs_filter_dvd_le {N d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ((coprimeSixPairs N).filter fun mn ↦ d₁ ∣ mn.1 ∧ d₂ ∣ mn.2).card ≤
      (coprimeSixPairs (N / (d₁ * d₂))).card := by
  refine Finset.card_le_card_of_injOn (fun mn ↦ (mn.1 / d₁, mn.2 / d₂)) ?_ ?_
  · intro mn hmn
    simp only [coprimeSixPairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hmn ⊢
    rcases hmn with ⟨⟨⟨⟨hm1, _⟩, ⟨hn1, _⟩⟩, hprod, hcm, hcn⟩, hdvd1, hdvd2⟩
    have hm'1 : 1 ≤ mn.1 / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd1) hd₁
    have hn'1 : 1 ≤ mn.2 / d₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd2) hd₂
    have hmul : (mn.1 / d₁) * (mn.2 / d₂) ≤ N / (d₁ * d₂) := by
      rw [Nat.le_div_iff_mul_le (mul_pos hd₁ hd₂)]
      calc (mn.1 / d₁) * (mn.2 / d₂) * (d₁ * d₂)
          = (mn.1 / d₁ * d₁) * (mn.2 / d₂ * d₂) := by ring
        _ = mn.1 * mn.2 := by rw [Nat.div_mul_cancel hdvd1, Nat.div_mul_cancel hdvd2]
        _ ≤ N := hprod
    exact ⟨⟨⟨hm'1, (Nat.le_mul_of_pos_right _ hn'1).trans hmul⟩,
        ⟨hn'1, (Nat.le_mul_of_pos_left _ hm'1).trans hmul⟩⟩, hmul,
      hcm.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd1),
      hcn.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd2)⟩
  · intro mn₁ h1 mn₂ h2 heq
    have h1d := (Finset.mem_filter.mp h1).2
    have h2d := (Finset.mem_filter.mp h2).2
    have hfst : mn₁.1 / d₁ = mn₂.1 / d₁ := congrArg Prod.fst heq
    have hsnd : mn₁.2 / d₂ = mn₂.2 / d₂ := congrArg Prod.snd heq
    exact Prod.ext
      (by calc mn₁.1 = mn₁.1 / d₁ * d₁ := (Nat.div_mul_cancel h1d.1).symm
        _ = mn₂.1 / d₁ * d₁ := by rw [hfst]
        _ = mn₂.1 := Nat.div_mul_cancel h2d.1)
      (by calc mn₁.2 = mn₁.2 / d₂ * d₂ := (Nat.div_mul_cancel h1d.2).symm
        _ = mn₂.2 / d₂ * d₂ := by rw [hsnd]
        _ = mn₂.2 := Nat.div_mul_cancel h2d.2)

private lemma coprimeSixPairs_sdiff_card_le (X : ℝ) :
    ((coprimeSixPairs ⌊X⌋₊ \ nonSquarefreePairSet X).card : ℝ) ≤
      3 * ∑ p ∈ (Finset.Icc 5 ⌊X⌋₊).filter Nat.Prime,
        ((coprimeSixPairs (⌊X⌋₊ / p ^ 2)).card : ℝ) := by
  let N := ⌊X⌋₊
  let P := (Finset.Icc 5 N).filter Nat.Prime
  let b1 : ℕ → Finset (ℕ × ℕ) := fun p ↦
    (coprimeSixPairs N).filter fun mn ↦ p ^ 2 ∣ mn.1 ∧ 1 ∣ mn.2
  let b2 : ℕ → Finset (ℕ × ℕ) := fun p ↦
    (coprimeSixPairs N).filter fun mn ↦ 1 ∣ mn.1 ∧ p ^ 2 ∣ mn.2
  let b3 : ℕ → Finset (ℕ × ℕ) := fun p ↦ (coprimeSixPairs N).filter fun mn ↦ p ∣ mn.1 ∧ p ∣ mn.2
  have hsub : coprimeSixPairs N \ nonSquarefreePairSet X ⊆
      P.biUnion fun p ↦ b1 p ∪ b2 p ∪ b3 p := by
    intro ⟨m, n⟩ hmn
    rw [Finset.mem_sdiff] at hmn
    rcases hmn with ⟨h6, hnot⟩
    have h6' := h6
    simp only [coprimeSixPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h6
    rcases h6 with ⟨⟨⟨hm1, hmN⟩, ⟨hn1, hnN⟩⟩, hprod, hcm6, hcn6⟩
    rw [mem_nonSquarefreePairSet_iff] at hnot
    have hfail : ¬ Squarefree m ∨ ¬ Squarefree n ∨ ¬ Nat.Coprime m n := by tauto
    rw [Finset.mem_biUnion]
    rcases hfail with hm_ns | hn_ns | hnot_cop
    · rw [Nat.squarefree_iff_prime_squarefree] at hm_ns
      push Not at hm_ns
      rcases hm_ns with ⟨p, hp, hpp⟩
      have hp5 := five_le_prime_of_coprime_six hp hcm6 (dvd_trans (dvd_mul_right p p) hpp)
      have hpN : p ≤ N := (Nat.le_mul_self p).trans ((Nat.le_of_dvd (by omega) hpp).trans hmN)
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpN⟩, hp⟩,
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨h6', by rwa [sq], one_dvd n⟩))⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hn_ns
      push Not at hn_ns
      rcases hn_ns with ⟨p, hp, hpp⟩
      have hp5 := five_le_prime_of_coprime_six hp hcn6 (dvd_trans (dvd_mul_right p p) hpp)
      have hpN : p ≤ N := (Nat.le_mul_self p).trans ((Nat.le_of_dvd (by omega) hpp).trans hnN)
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpN⟩, hp⟩,
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨h6', one_dvd m, by rwa [sq]⟩))⟩
    · have hp : (Nat.gcd m n).minFac.Prime := Nat.minFac_prime hnot_cop
      have hpm : (Nat.gcd m n).minFac ∣ m :=
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left m n)
      have hpn : (Nat.gcd m n).minFac ∣ n :=
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right m n)
      have hp5 := five_le_prime_of_coprime_six hp hcm6 hpm
      have hppN : (Nat.gcd m n).minFac * (Nat.gcd m n).minFac ≤ N :=
        (Nat.le_of_dvd (by positivity) (mul_dvd_mul hpm hpn)).trans hprod
      have hpN : (Nat.gcd m n).minFac ≤ N := (Nat.le_mul_self _).trans hppN
      exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpN⟩, hp⟩,
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h6', hpm, hpn⟩)⟩
  have hcard_nat : (coprimeSixPairs N \ nonSquarefreePairSet X).card ≤
      3 * ∑ p ∈ P, (coprimeSixPairs (N / p ^ 2)).card := by
    calc (coprimeSixPairs N \ nonSquarefreePairSet X).card
        ≤ (P.biUnion fun p ↦ b1 p ∪ b2 p ∪ b3 p).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, (b1 p ∪ b2 p ∪ b3 p).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, (3 * (coprimeSixPairs (N / p ^ 2)).card) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
          have h1 := (card_coprimeSixPairs_filter_dvd_le (N := N) (pow_pos hp_pos 2)
            Nat.zero_lt_one).trans_eq (by rw [mul_one])
          have h2 := (card_coprimeSixPairs_filter_dvd_le (N := N) Nat.zero_lt_one
            (pow_pos hp_pos 2)).trans_eq (by rw [one_mul])
          have h3 := (card_coprimeSixPairs_filter_dvd_le (N := N) hp_pos hp_pos).trans_eq
            (by rw [← sq])
          have h123 : (b1 p ∪ b2 p ∪ b3 p).card ≤ (b1 p).card + (b2 p).card + (b3 p).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          dsimp only [b1, b2, b3] at h123 ⊢
          omega
      _ = 3 * ∑ p ∈ P, (coprimeSixPairs (N / p ^ 2)).card := (Finset.mul_sum _ _ _).symm
  exact_mod_cast hcard_nat

/-- Cardinality lower bound on `nonSquarefreeSet X`:
`|nonSquarefreeSet X| ≫ X log X` for all sufficiently large `X`. -/
theorem nonSquarefreeSet_card_ge_log :
    ∃ c > 0, ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X ≥ X₀,
      c * X * Real.log X ≤ ((nonSquarefreeSet X).card : ℝ) := by
  refine ⟨1 / 100, by norm_num, Real.exp 60, Real.one_le_exp (by norm_num), fun X hX ↦ ?_⟩
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hX
  have hlogX : 60 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 60) hX
    rwa [Real.log_exp] at this
  let N := ⌊X⌋₊
  have hN_ge_half : X / 2 ≤ (N : ℝ) := by
    have hfloor : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    have hX2 : 2 ≤ X := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
      exact (h1.trans (Real.exp_lt_exp.mpr (by norm_num))).le.trans hX
    linarith
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hX1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le (zero_le_one.trans hX1)
  have hlog2 := log_two_three_six_bounds.1
  have hlogN : 59 ≤ Real.log (N : ℝ) := by
    calc (59 : ℝ) = 60 - 1 := by norm_num
      _ ≤ Real.log X - Real.log 2 := by linarith
      _ = Real.log (X / 2) := (Real.log_div (by linarith) (by norm_num)).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hN_ge_half
  have hlogN_half : (1 / 2 : ℝ) * Real.log X ≤ Real.log (N : ℝ) := by
    calc (1 / 2 : ℝ) * Real.log X = Real.log X - (1 / 2 : ℝ) * Real.log X := by ring
      _ ≤ Real.log X - Real.log 2 := by linarith
      _ = Real.log (X / 2) := (Real.log_div (by linarith) (by norm_num)).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hN_ge_half
  have hinj : (nonSquarefreeSet X).card = (nonSquarefreePairSet X).card := by
    rw [nonSquarefreeSet_def, Finset.card_image_of_injOn (nonSquarefreeSet_injOn X)]
  have hsdiff_card : (coprimeSixPairs N).card ≤
      (nonSquarefreePairSet X).card + (coprimeSixPairs N \ nonSquarefreePairSet X).card := by
    have hsplit := Finset.card_inter_add_card_sdiff (coprimeSixPairs N) (nonSquarefreePairSet X)
    have hinter := Finset.card_le_card (Finset.inter_subset_right :
      coprimeSixPairs N ∩ nonSquarefreePairSet X ⊆ nonSquarefreePairSet X)
    omega
  have hlow := coprimeSixPairs_card_lower N hN1
  have hsdiff_up := coprimeSixPairs_sdiff_card_le X
  have hsum_bd : ∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime,
      ((coprimeSixPairs (N / p ^ 2)).card : ℝ) ≤
      ((1 / 9 : ℝ) * Real.log (N : ℝ) + 2) * (N : ℝ) * (11 / 100 : ℝ) := by
    let A : ℝ := ((1 / 9 : ℝ) * Real.log (N : ℝ) + 2) * (N : ℝ)
    calc ∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime, ((coprimeSixPairs (N / p ^ 2)).card : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime, (A * ((1 : ℝ) / (p : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun p hp ↦ (coprimeSixPairs_div_prime_sq_upper hN1
            (Finset.mem_filter.mp hp).2).trans_eq (by dsimp [A]; ring)
      _ = A * ∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ A * (11 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_prime_ge_five_inv_sq_le N) (by positivity)
  have hcard_N : (67 / 900 : ℝ) * (N : ℝ) * Real.log (N : ℝ) - 2 * (N : ℝ) ≤
      ((nonSquarefreeSet X).card : ℝ) := by
    have hsdiff_R : ((coprimeSixPairs N).card : ℝ) ≤
        ((nonSquarefreePairSet X).card : ℝ) +
          ((coprimeSixPairs N \ nonSquarefreePairSet X).card : ℝ) := by exact_mod_cast hsdiff_card
    rw [hinj]; linarith
  have hlin : (1 / 25 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤
      (67 / 900 : ℝ) * (N : ℝ) * Real.log (N : ℝ) - 2 * (N : ℝ) := by
    have h2N : 2 * (N : ℝ) ≤ (2 / 59 : ℝ) * (N : ℝ) * Real.log (N : ℝ) := by nlinarith
    nlinarith [mul_pos hN_pos (by linarith : 0 < Real.log (N : ℝ))]
  calc (1 / 100 : ℝ) * X * Real.log X
      = (1 / 25 : ℝ) * (X / 2) * ((1 / 2 : ℝ) * Real.log X) := by ring
    _ ≤ (1 / 25 : ℝ) * (N : ℝ) * Real.log (N : ℝ) := by gcongr
    _ ≤ ((nonSquarefreeSet X).card : ℝ) := hlin.trans hcard_N

/-- Refutation of any square-free-style bound `|A| * |B| ≤ C * Q` without dyadic-range hypotheses:
for every `C : ℝ`, `A = nonSquarefreeSet X` with `Q = X ^ 2` and `δ = 1` satisfies
`a₁ * a₂ / gcd(a₁, a₂) ^ 2 ≤ X ^ 2` for all pairs while `C * X ^ 2 < |A| ^ 2`. -/
theorem nonSquarefreeSet_refutes_squarefree_bound :
    ∀ C : ℝ, ∃ X : ℝ, 1 ≤ X ∧
      let A := nonSquarefreeSet X
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, (a₁ : ℝ) * (a₂ : ℝ) / (Nat.gcd a₁ a₂ : ℝ) ^ 2 ≤ X ^ 2) ∧
        (1 : ℝ) * (A.card : ℝ) * (A.card : ℝ) ≤ ((gcdRatioPairsLe A A (X ^ 2)).card : ℝ) ∧
          C * X ^ 2 < (A.card : ℝ) * (A.card : ℝ) := by
  intro C
  rcases nonSquarefreeSet_card_ge_log with ⟨c, hc, X₀, hX₀, hcard⟩
  let K : ℝ := (Real.sqrt (max C 0 + 1) + 1) / c
  let X : ℝ := max X₀ (Real.exp K)
  have hX1 : 1 ≤ X := hX₀.trans (le_max_left _ _)
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  have hlogX : K ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos K) (le_max_right X₀ (Real.exp K))
    rwa [Real.log_exp] at this
  have hc_log : Real.sqrt (max C 0 + 1) < c * Real.log X := by
    have hmul : c * K ≤ c * Real.log X := mul_le_mul_of_nonneg_left hlogX hc.le
    have hK : c * K = Real.sqrt (max C 0 + 1) + 1 := by dsimp [K]; field_simp [hc.ne']
    linarith
  have hA_gt : Real.sqrt (max C 0 + 1) * X < ((nonSquarefreeSet X).card : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hc_log hXpos
    have hcardX := hcard X (le_max_left _ _)
    linarith
  have hsq : (max C 0 + 1) * X ^ 2 <
      ((nonSquarefreeSet X).card : ℝ) * ((nonSquarefreeSet X).card : ℝ) := by
    have hpos : 0 < Real.sqrt (max C 0 + 1) * X := by positivity
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ max C 0 + 1)]
  have hratio : ∀ a₁ ∈ nonSquarefreeSet X, ∀ a₂ ∈ nonSquarefreeSet X,
      (a₁ : ℝ) * (a₂ : ℝ) / (Nat.gcd a₁ a₂ : ℝ) ^ 2 ≤ X ^ 2 :=
    fun a₁ ha₁ a₂ ha₂ ↦ nonSquarefreeSet_ratio_le hX1 ha₁ ha₂
  have hfull : (nonSquarefreeSet X) ×ˢ (nonSquarefreeSet X) ⊆
      gcdRatioPairsLe (nonSquarefreeSet X) (nonSquarefreeSet X) (X ^ 2) := fun ab hab ↦ by
    rcases Finset.mem_product.mp hab with ⟨ha₁, ha₂⟩
    exact mem_gcdRatioPairsLe_iff.mpr ⟨ha₁, ha₂, hratio ab.1 ha₁ ab.2 ha₂⟩
  have hpairs : (1 : ℝ) * ((nonSquarefreeSet X).card : ℝ) * ((nonSquarefreeSet X).card : ℝ) ≤
      ((gcdRatioPairsLe (nonSquarefreeSet X) (nonSquarefreeSet X) (X ^ 2)).card : ℝ) := by
    have hcard_le := Finset.card_le_card hfull
    rw [Finset.card_product] at hcard_le
    have hcast : (((nonSquarefreeSet X).card * (nonSquarefreeSet X).card : ℕ) : ℝ) ≤
        ((gcdRatioPairsLe (nonSquarefreeSet X) (nonSquarefreeSet X) (X ^ 2)).card : ℝ) :=
      Nat.cast_le.mpr hcard_le
    push_cast at hcast
    linarith
  have hCX : C * X ^ 2 < (max C 0 + 1) * X ^ 2 := by
    have hX2 : 0 < X ^ 2 := sq_pos_of_pos hXpos
    have : C < max C 0 + 1 := (le_max_left C 0).trans_lt (lt_add_one _)
    nlinarith
  exact ⟨X, hX1, hratio, hpairs, hCX.trans hsq⟩

end NonSquareFreeCounterexample

end Papers.arxiv_2012_02078
