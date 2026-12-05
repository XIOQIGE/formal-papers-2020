module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Zheng, Qian Xiao, "Topological
   $R$-pressure and topological pressure of free semigroup actions", arXiv:2012.15457,
   https://arxiv.org/abs/2012.15457. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15457.RPressureSeparated
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Analysis.MeanInequalities

/-!
# Properties, Factor Invariance, and Product Superadditivity of Free Semigroup $r$-Pressure

This module formalizes Theorems 3.3, 3.4, and 3.5 (`lines 451–650`) of Yinan Zheng and Qian
Xiao, *Topological $R$-pressure and topological pressure of free semigroup actions*
(`arXiv:2012.15457v1`), under standard Lean axioms:

1. **Analytic properties of $P_r$ and $P_r^s$ (`Theorem 3.3`, parts (1)–(9))**:
   `semigroupRPressure_zero_eq_entropy`, `semigroupRPressure_mono`, `semigroupRSepPressure_mono`,
   `semigroupRPressure_ge_entropy_add_iInf`, `semigroupRPressure_le_entropy_add_iSup`,
   `semigroupRPressure_finite_or_const_top`, `semigroupRSepPressureEps_lipschitz`,
   `semigroupRSepPressure_lipschitz`, `semigroupRSepPressure_toReal_dist_le`,
   `semigroupRSepPressureEps_convex`, `semigroupRSepPressure_convex`,
   `semigroupRPressure_add_const`, `semigroupRSepPressure_add_const`,
   `semigroupRSepPressure_add_le`, `semigroupRSepPressure_smul_le_of_one_le`,
   `semigroupRSepPressure_smul_ge_of_le_one`, and `semigroupRSepPressure_abs_bounds`.
2. **Factor map monotonicity and topological conjugacy invariance (`Theorem 3.4`)**:
   `semigroupRPressure_factor_le` and `semigroupRPressure_congr_homeomorph`.
3. **Product free semigroup actions and superadditivity of $P_r^s$ (`Theorem 3.5`)**:
   `prodSemigroupGen`, `prodPotential`, `wordsOfLengthProdEquiv`, `isWordRSeparated_prod`,
   `semigroupRSepPartitionSum_prod_ge`, and `semigroupRSepPressure_prod_ge`.

## Main declarations

All public declarations live in `Papers.«arxiv-2012.15457»`:
- Theorem 3.3: `semigroupRPressure_zero_eq_entropy`, `semigroupRPressure_mono`,
  `semigroupRSepPressure_mono`, `semigroupRPressure_ge_entropy_add_iInf`,
  `semigroupRPressure_le_entropy_add_iSup`, `semigroupRPressure_finite_or_const_top`,
  `semigroupRSepPressureEps_lipschitz`, `semigroupRSepPressure_lipschitz`,
  `semigroupRSepPressure_toReal_dist_le`, `semigroupRSepPressureEps_convex`,
  `semigroupRSepPressure_convex`, `semigroupRPressure_add_const`,
  `semigroupRSepPressure_add_const`, `semigroupRSepPressure_add_le`,
  `semigroupRSepPressure_smul_le_of_one_le`, `semigroupRSepPressure_smul_ge_of_le_one`,
  `semigroupRSepPressure_abs_bounds`.
- Theorem 3.4: `semigroupRPressure_factor_le`, `semigroupRPressure_congr_homeomorph`.
- Theorem 3.5: `prodSemigroupGen`, `prodPotential`, `wordsOfLengthProdEquiv`,
  `isWordRSeparated_prod`, `semigroupRSepPartitionSum_prod_ge`, `semigroupRSepPressure_prod_ge`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.15457v1`), Section 3
(lines 451–650): Theorem 3.3 (lines 452–497), Theorem 3.4 (lines 500–539), and Theorem 3.5
(lines 543–649).
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology

namespace Papers.arxiv_2012_15457

section PrivateHelpers

private lemma exists_abs_le_of_continuous'' {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : C(X, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image φ.continuous).isBounded
  refine ⟨max M 0, le_max_right _ _, fun x ↦ (?_ : |φ x| ≤ M).trans (le_max_left _ _)⟩
  simpa [Real.norm_eq_abs] using hM (φ x) (mem_image_of_mem φ (mem_univ x))

private lemma ereal_coe_add_le_iff'' (c : ℝ) (x y : EReal) :
    (c : EReal) + x ≤ y ↔ x ≤ ((-c : ℝ) : EReal) + y := by
  induction x using EReal.rec with
  | bot => simp
  | top => induction y using EReal.rec <;> simp
  | coe a =>
    induction y using EReal.rec with
    | bot | top => simp
    | coe b =>
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_coe_mul_le_of_zero_le_add_neg {c : ℝ} (hc : c < 0) {x y : EReal}
    (hy : y ≠ ⊥) (h : (0 : EReal) ≤ x + ((-c : ℝ) : EReal) * y) : (c : EReal) * y ≤ x := by
  induction y using EReal.rec with
  | bot => exact absurd rfl hy
  | top => rw [EReal.mul_top_of_neg (EReal.coe_neg'.mpr hc)]; exact bot_le
  | coe r =>
    rw [← EReal.coe_mul] at h ⊢; rw [show (-c * r : ℝ) = -(c * r) by ring] at h
    simpa using (ereal_coe_add_le_iff'' (c * r) 0 x).mpr (by simpa [add_comm] using h)

private lemma coe_mul_ne_bot {t : ℝ} (ht : 0 ≤ t) {x : EReal} (hx : x ≠ ⊥) :
    (t : EReal) * x ≠ ⊥ :=
  (EReal.mul_ne_bot _ _).mpr ⟨.inl (EReal.coe_ne_bot t), .inr hx, .inl (EReal.coe_ne_top t),
    .inl (EReal.coe_nonneg.mpr ht)⟩

private lemma ereal_eq_add_coe_of_le {X : Type*} [TopologicalSpace X] (P : C(X, ℝ) → EReal)
    (hle : ∀ (ψ : C(X, ℝ)) (d : ℝ), P (ψ + ContinuousMap.const X d) ≤ P ψ + (d : EReal))
    (φ : C(X, ℝ)) (c : ℝ) : P (φ + ContinuousMap.const X c) = P φ + (c : EReal) := by
  refine le_antisymm (hle φ c) ?_; rw [add_comm, ereal_coe_add_le_iff'']
  have hback := hle (φ + ContinuousMap.const X c) (-c)
  have heq : (φ + ContinuousMap.const X c) + ContinuousMap.const X (-c) = φ := by ext x; simp
  rwa [heq, add_comm] at hback

private lemma ennreal_log_natCast (m : ℕ) [NeZero m] :
    ENNReal.log (m : ℝ≥0∞) = (Real.log m : EReal) := by
  rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr (NeZero.pos m))]

private lemma expGrowthSup_pow_sub_one (m : ℕ) [NeZero m] (c : ℝ) :
    expGrowthSup (fun n : ℕ ↦ (m : ℝ≥0∞) ^ ((c - 1) * (n : ℝ))) =
      (((c - 1) * Real.log m : ℝ) : EReal) := by
  have heq : (fun n : ℕ ↦ (m : ℝ≥0∞) ^ ((c - 1) * (n : ℝ))) =
      fun n ↦ ((m : ℝ≥0∞) ^ (c - 1)) ^ n :=
    funext fun n ↦ by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  rw [heq, expGrowthSup_pow, ENNReal.log_rpow, ennreal_log_natCast, ← EReal.coe_mul]

private lemma expGrowthSup_rpow_le_of_pos' {u : ℕ → ℝ≥0∞} {a : ℝ} (ha : 0 < a) :
    expGrowthSup (fun n ↦ u n ^ a) ≤ (a : EReal) * expGrowthSup u := by
  rw [expGrowthSup_le_iff]; intro b hb
  induction b using EReal.rec with
  | bot => exact absurd hb not_lt_bot
  | top =>
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn), EReal.exp_top]; exact le_top
  | coe β =>
    have hu_lt : expGrowthSup u < ((a⁻¹ * β : ℝ) : EReal) := by
      by_contra! hle
      have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr ha.le)
      rw [← EReal.coe_mul, mul_inv_cancel_left₀ ha.ne'] at hmul; exact not_le_of_gt hb hmul
    filter_upwards [eventually_le_exp hu_lt] with n hn
    refine (ENNReal.rpow_le_rpow hn ha.le).trans_eq ?_
    rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul, EReal.exp_coe, EReal.exp_coe,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; field_simp [ha.ne']

private lemma expGrowthSup_rpow_of_pos' {u : ℕ → ℝ≥0∞} {a : ℝ} (ha : 0 < a) :
    expGrowthSup (fun n ↦ u n ^ a) = (a : EReal) * expGrowthSup u := by
  refine le_antisymm (expGrowthSup_rpow_le_of_pos' ha) ?_
  have h1 := expGrowthSup_rpow_le_of_pos' (u := fun n ↦ u n ^ a) (inv_pos.mpr ha)
  rw [show (fun n ↦ (u n ^ a) ^ a⁻¹) = u from funext fun n ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ ha.ne', rpow_one]] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr ha.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one, one_mul] at h2

private lemma expGrowthSup_coe_mul_le {u v : ℕ → ℝ≥0∞} {d : ℝ}
    (h : ∀ n : ℕ, u n ≤ EReal.exp ((d : EReal) * (n : EReal)) * v n) :
    expGrowthSup u ≤ (d : EReal) + expGrowthSup v := by
  have hw : expGrowthSup (fun n : ℕ ↦ EReal.exp ((d : EReal) * (n : EReal))) = (d : EReal) :=
    expGrowthSup_exp
  exact (expGrowthSup_monotone h).trans ((expGrowthSup_mul_le
    (.inl (by rw [hw]; exact EReal.coe_ne_bot d))
    (.inl (by rw [hw]; exact EReal.coe_ne_top d))).trans_eq (by rw [hw]))

private lemma expGrowthSup_coe_add_single_le {u v : ℕ → ℝ≥0∞} {d : ℝ}
    (hu : expGrowthSup u = (d : EReal)) : expGrowthSup (u * v) ≤ expGrowthSup v + (d : EReal) :=
  (expGrowthSup_mul_le (.inl (by rw [hu]; exact EReal.coe_ne_bot _))
    (.inl (by rw [hu]; exact EReal.coe_ne_top _))).trans_eq (by rw [hu, add_comm])

private lemma expGrowthSup_coe_add_mul_le {u v₁ v₂ : ℕ → ℝ≥0∞} {d : ℝ}
    (hu : expGrowthSup u = (d : EReal)) (hv₁ : expGrowthSup v₁ ≠ ⊥) (hv₂ : expGrowthSup v₂ ≠ ⊥) :
    expGrowthSup (u * (v₁ * v₂)) ≤ expGrowthSup v₁ + expGrowthSup v₂ + (d : EReal) :=
  (expGrowthSup_coe_add_single_le hu).trans
    (add_le_add_left (expGrowthSup_mul_le (.inl hv₁) (.inr hv₂)) _)

private lemma exists_coe_lt {X : EReal} (hX : X ≠ ⊥) : ∃ x : ℝ, (x : EReal) < X := by
  induction X using EReal.rec with
  | bot => exact absurd rfl hX
  | top => exact ⟨0, EReal.coe_lt_top 0⟩
  | coe x => exact ⟨x - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma ereal_add_le_of_forall_lt {A B P : EReal} (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (h : ∀ a < A, ∀ b < B, a + b ≤ P) : A + B ≤ P := by
  induction P using EReal.rec with
  | top => exact le_top
  | bot =>
    obtain ⟨a, ha⟩ := exists_coe_lt hA; obtain ⟨b, hb⟩ := exists_coe_lt hB
    have hle := h a ha b hb; rw [← EReal.coe_add] at hle
    exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot _)
  | coe p =>
    induction A using EReal.rec with
    | bot => exact absurd rfl hA
    | top =>
      induction B using EReal.rec with
      | bot => exact absurd rfl hB
      | top =>
        have := h ((p + 1 : ℝ) : EReal) (EReal.coe_lt_top _) ((0 : ℝ) : EReal) (EReal.coe_lt_top 0)
        rw [EReal.top_add_top, ← EReal.coe_add, EReal.coe_le_coe_iff] at *; linarith
      | coe β =>
        have := h ((p - β + 2 : ℝ) : EReal) (EReal.coe_lt_top _) ((β - 1 : ℝ) : EReal)
          (EReal.coe_lt_coe_iff.mpr (by linarith))
        rw [EReal.top_add_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at *; linarith
    | coe α =>
      induction B using EReal.rec with
      | bot => exact absurd rfl hB
      | top =>
        have := h ((α - 1 : ℝ) : EReal) (EReal.coe_lt_coe_iff.mpr (by linarith))
          ((p - α + 2 : ℝ) : EReal) (EReal.coe_lt_top _)
        rw [EReal.coe_add_top, ← EReal.coe_add, EReal.coe_le_coe_iff] at *; linarith
      | coe β =>
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have := h ((α - δ / 2 : ℝ) : EReal) (EReal.coe_lt_coe_iff.mpr (by linarith))
          ((β - δ / 2 : ℝ) : EReal) (EReal.coe_lt_coe_iff.mpr (by linarith))
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at this; linarith

private lemma ereal_biSup_add_biSup_le (u v : ℝ → EReal) (P : EReal)
    (h : ∀ ε₁ > (0 : ℝ), ∀ ε₂ > (0 : ℝ), u ε₁ + v ε₂ ≤ P) :
    (⨆ ε₁ > (0 : ℝ), u ε₁) + (⨆ ε₂ > (0 : ℝ), v ε₂) ≤ P := by
  by_cases hA : (⨆ ε₁ > (0 : ℝ), u ε₁) = ⊥; · rw [hA, EReal.bot_add]; exact bot_le
  by_cases hB : (⨆ ε₂ > (0 : ℝ), v ε₂) = ⊥; · rw [hB, EReal.add_bot]; exact bot_le
  refine ereal_add_le_of_forall_lt hA hB fun a ha b hb ↦ ?_
  obtain ⟨ε₁, h₁⟩ := lt_iSup_iff.mp ha; obtain ⟨hε₁, ha'⟩ := lt_iSup_iff.mp h₁
  obtain ⟨ε₂, h₂⟩ := lt_iSup_iff.mp hb; obtain ⟨hε₂, hb'⟩ := lt_iSup_iff.mp h₂
  exact (add_le_add ha'.le hb'.le).trans (h ε₁ hε₁ ε₂ hε₂)

private lemma ennreal_sum_rpow_le_of_one_le {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {c : ℝ}
    (hc : 1 ≤ c) : (∑ i ∈ s, a i ^ c) ≤ (∑ i ∈ s, a i) ^ c := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  set S : ℝ≥0∞ := ∑ i ∈ s, a i
  rcases eq_or_ne S 0 with hS0 | hS0
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [(Finset.sum_eq_zero_iff.mp hS0) i hi, ENNReal.zero_rpow_of_pos hc0]]; exact bot_le
  rcases eq_top_or_lt_top S with hSt | hSt
  · simp [hSt, ENNReal.top_rpow_of_pos hc0]
  have hterm : ∀ i ∈ s, a i ^ c ≤ a i * S ^ (c - 1) := fun i hi ↦ by
    have hdiv : a i / S ≤ 1 :=
      ENNReal.div_le_of_le_mul (by simpa using Finset.single_le_sum (fun _ _ ↦ bot_le) hi)
    have hrp := ENNReal.rpow_le_rpow_of_exponent_ge hdiv hc
    rw [ENNReal.rpow_one, ENNReal.div_rpow_of_nonneg _ _ hc0.le,
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul] at hrp
    have hmul := mul_le_mul_right hrp (S ^ c)
    rw [← mul_assoc, mul_comm (S ^ c) (S ^ c)⁻¹,
      ENNReal.inv_mul_cancel (ENNReal.rpow_pos hS0.bot_lt hSt.ne).ne'
        (ENNReal.rpow_ne_top_of_nonneg hc0.le hSt.ne), one_mul] at hmul
    refine hmul.trans_eq ?_
    rw [← mul_assoc, mul_comm (S ^ c) S⁻¹, mul_assoc, mul_comm (S ^ c) (a i),
      ← mul_assoc, mul_comm S⁻¹ (a i), mul_assoc, ← ENNReal.rpow_neg_one,
      ← ENNReal.rpow_add _ _ hS0 hSt.ne, neg_add_eq_sub]
  calc ∑ i ∈ s, a i ^ c ≤ ∑ i ∈ s, a i * S ^ (c - 1) := Finset.sum_le_sum hterm
    _ = S * S ^ (c - 1) := (Finset.sum_mul _ _ _).symm
    _ = S ^ c := by
        nth_rw 1 [← ENNReal.rpow_one S]; rw [← ENNReal.rpow_add _ _ hS0 hSt.ne, add_sub_cancel]

private lemma ennreal_tsum_rpow_le_of_one_le {ι : Type*} (a : ι → ℝ≥0∞) {c : ℝ} (hc : 1 ≤ c) :
    (∑' i, a i ^ c) ≤ (∑' i, a i) ^ c := by
  rw [tsum_eq_iSup_sum]; exact iSup_le fun s ↦ (ennreal_sum_rpow_le_of_one_le s a hc).trans
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (zero_le_one.trans hc))

private lemma ennreal_tsum_mul_le_rpow {ι : Type*} (a b : ι → ℝ≥0∞) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    (∑' i, a i * b i) ≤ (∑' i, a i ^ p) ^ (1 / p) * (∑' i, b i ^ q) ^ (1 / q) := by
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ (ENNReal.inner_le_Lp_mul_Lq s a b hpq).trans ?_
  exact mul_le_mul (ENNReal.rpow_le_rpow (sum_le_tsum s) (one_div_nonneg.mpr hpq.nonneg))
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (one_div_nonneg.mpr hpq.symm.nonneg)) bot_le bot_le

private lemma wordBirkhoffSum_ge_neg_mul {m : ℕ} {X : Type*} (f : Fin m → X → X) {φ : X → ℝ}
    {M : ℝ} (hM : ∀ x : X, |φ x| ≤ M) {w : Word m} {n : ℕ} (hw : w ∈ wordsOfLength m n)
    (x : X) : -M * (n : ℝ) ≤ wordBirkhoffSum f φ w x := by
  have hlen : (w.length : ℝ) = n := by exact_mod_cast mem_wordsOfLength.mp hw
  rw [show -M * (n : ℝ) = ∑ _k : Fin w.length, (-M) by simp [_root_.nsmul_eq_mul, hlen, mul_comm],
    wordBirkhoffSum_eq_sum_suffixAt]
  exact Finset.sum_le_sum fun k _ ↦ (abs_le.mp (hM (semigroupAct f (w.suffixAt k) x))).1

private lemma wordBirkhoffSum_add_const {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X → X) (ψ : C(X, ℝ)) (d : ℝ) {w : Word m} {n : ℕ} (hw : w ∈ wordsOfLength m n)
    (x : X) :
    wordBirkhoffSum f ((ψ + ContinuousMap.const X d : C(X, ℝ)) : X → ℝ) w x =
      d * (n : ℝ) + wordBirkhoffSum f ψ w x := by
  have hlen : (w.length : ℝ) = n := by exact_mod_cast mem_wordsOfLength.mp hw
  simp only [wordBirkhoffSum_eq_sum_suffixAt, ContinuousMap.add_apply, ContinuousMap.const_apply,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    _root_.nsmul_eq_mul, hlen]; ring

private lemma inv_pow_mul_sum_wordsOfLength_const (m : ℕ) [NeZero m] {n : ℕ} (hn : 1 ≤ n)
    (a : ℝ≥0∞) : a = ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ _w ∈ wordsOfLength m n, a := by
  simp [card_wordsOfLength m hn, ← mul_assoc, ENNReal.inv_mul_cancel
    (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne m)))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m))]

private lemma neg_coe_le_expGrowthSup_of_words {m : ℕ} [NeZero m] {Z : Word m → ℝ≥0∞} {M : ℝ}
    (hZ : ∀ n ≥ 1, ∀ w ∈ wordsOfLength m n, ENNReal.ofReal (Real.exp (-M * (n : ℝ))) ≤ Z w) :
    ((-M : ℝ) : EReal) ≤
      expGrowthSup (fun n ↦ ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, Z w) := by
  refine Frequently.le_expGrowthSup (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe,
    inv_pow_mul_sum_wordsOfLength_const m hn (ENNReal.ofReal (Real.exp (-M * (n : ℝ))))]
  exact mul_le_mul_right (Finset.sum_le_sum (hZ n hn)) _

private lemma semigroupRPressure_ne_bot {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] [NeZero m] (f : Fin m → X → X) (φ : C(X, ℝ)) (r : ℝ) :
    semigroupRPressure f φ r ≠ ⊥ := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous'' φ; obtain ⟨x₀⟩ := ‹Nonempty X›
  have hlb : ((-M : ℝ) : EReal) ≤ semigroupRPressureEps f φ 1 r := by
    rw [semigroupRPressureEps_def]; simp_rw [semigroupRSpanPartitionSum_def]
    refine neg_coe_le_expGrowthSup_of_words fun n _ w hw ↦ le_iInf₂ fun F hF ↦ ?_
    obtain ⟨y, hyF, _⟩ := hF x₀
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (wordBirkhoffSum_ge_neg_mul f hM hw y))).trans (Finset.single_le_sum
        (f := fun x ↦ ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))) (fun _ _ ↦ bot_le) hyF)
  exact ne_of_gt ((EReal.bot_lt_coe (-M)).trans_le (hlb.trans
    (le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦ semigroupRPressureEps f φ ε r) 1 zero_lt_one)))

private lemma semigroupRSepPressureEps_ne_bot {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] [NeZero m] (f : Fin m → X → X) (φ : C(X, ℝ)) (ε r : ℝ) :
    semigroupRSepPressureEps f φ ε r ≠ ⊥ := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous'' φ; obtain ⟨x₀⟩ := ‹Nonempty X›
  have hlb : ((-M : ℝ) : EReal) ≤ semigroupRSepPressureEps f φ ε r := by
    rw [semigroupRSepPressureEps_def]; simp_rw [semigroupRSepPartitionSum_def]
    refine neg_coe_le_expGrowthSup_of_words fun n _ w hw ↦ ?_
    refine (tsum_le_wordRSepPartitionSum φ (isWordRSeparated_singleton f w ε r x₀)).trans' ?_
    rw [tsum_fintype, Fintype.sum_unique]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (wordBirkhoffSum_ge_neg_mul f hM hw x₀))
  exact ne_of_gt ((EReal.bot_lt_coe (-M)).trans_le hlb)

private lemma semigroupRSepPressure_ne_bot {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] [NeZero m] (f : Fin m → X → X) (φ : C(X, ℝ)) (r : ℝ) :
    semigroupRSepPressure f φ r ≠ ⊥ :=
  ne_of_gt ((Ne.bot_lt (semigroupRSepPressureEps_ne_bot f φ 1 r)).trans_le
    (le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦ semigroupRSepPressureEps f φ ε r) 1 zero_lt_one))

private lemma card_suffixes_filter_eq'' {m : ℕ} (w : Word m) (P : Word m → Prop)
    [DecidablePred P] (Q : Fin w.length → Prop) [DecidablePred Q]
    (hPQ : ∀ i : Fin w.length, P (w.suffixAt i) ↔ Q i) :
    (w.suffixes.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun w' hw' ↦ w.suffixEquiv.symm ⟨w',
      Word.mem_suffixes_iff.mp (Finset.mem_filter.mp hw').1⟩) (fun w' hw' ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
    (fun i hi ↦ ⟨w.suffixAt i, Finset.mem_filter.mpr ⟨Word.mem_suffixes_iff.mpr (w.suffixAt_le i),
      (hPQ i).mpr (Finset.mem_filter.mp hi).2⟩, w.suffixEquiv.left_inv i⟩)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ _).mp ?_⟩
    have heq : w.suffixAt (w.suffixEquiv.symm
        ⟨w', Word.mem_suffixes_iff.mp (Finset.mem_filter.mp hw').1⟩) = w' :=
      congrArg Subtype.val (w.suffixEquiv.apply_symm_apply
        ⟨w', Word.mem_suffixes_iff.mp (Finset.mem_filter.mp hw').1⟩)
    rw [heq]; exact (Finset.mem_filter.mp hw').2
  · simpa only [Equiv.apply_symm_apply] using congrArg (fun k ↦ (w.suffixEquiv k).1) h

end PrivateHelpers

/-! ### Part 1: Properties of $P_r$ and $P_r^s$ (Theorem 3.3) -/

section Theorem33

/-- **Theorem 3.3 (1)**: At zero potential `φ = 0` on a compact metric space with continuous
generators, $P_r(f_0, \ldots, f_{m-1}, 0) = h_r(f_0, \ldots, f_{m-1})$. -/
theorem semigroupRPressure_zero_eq_entropy {m : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : Fin m → X → X} (hf : ∀ i, Continuous (f i)) (r : ℝ) :
    semigroupRPressure f (0 : C(X, ℝ)) r = semigroupREntropy f r :=
  semigroupRPressure_zero hf r

/-- **Theorem 3.3 (2a)**: Monotonicity of free semigroup topological $r$-pressure in the
potential: `φ ≤ ψ` implies `P_r(f, φ) ≤ P_r(f, ψ)`. -/
theorem semigroupRPressure_mono {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    (f : Fin m → X → X) {φ ψ : C(X, ℝ)} (hφψ : φ ≤ ψ) (r : ℝ) :
    semigroupRPressure f φ r ≤ semigroupRPressure f ψ r := by
  refine iSup₂_le fun ε hε ↦ (expGrowthSup_monotone fun n ↦ ?_).trans
    (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRPressureEps f ψ ε' r) ε hε)
  rw [semigroupRSpanPartitionSum_def, semigroupRSpanPartitionSum_def]; gcongr with w _
  refine le_iInf₂ fun F hF ↦ (wordRSpanPartitionSum_le (φ : X → ℝ) hF).trans ?_
  gcongr with x _
  exact Finset.sum_le_sum fun w' _ ↦ ContinuousMap.le_def.mp hφψ (semigroupAct f w' x)

/-- Monotonicity of separated $r$-pressure in the potential: `φ ≤ ψ` implies
`P_r^s(f, φ) ≤ P_r^s(f, ψ)`. -/
theorem semigroupRSepPressure_mono {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    (f : Fin m → X → X) {φ ψ : C(X, ℝ)} (hφψ : φ ≤ ψ) (r : ℝ) :
    semigroupRSepPressure f φ r ≤ semigroupRSepPressure f ψ r := by
  refine iSup₂_le fun ε hε ↦ (expGrowthSup_monotone fun n ↦ ?_).trans
    (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRSepPressureEps f ψ ε' r) ε hε)
  rw [semigroupRSepPartitionSum_def, semigroupRSepPartitionSum_def]; gcongr with w _
  refine iSup₂_le fun E hE ↦ (tsum_le_wordRSepPartitionSum (ψ : X → ℝ) hE).trans' ?_
  refine tsum_le_tsum fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  exact Finset.sum_le_sum fun w' _ ↦ ContinuousMap.le_def.mp hφψ (semigroupAct f w' x.1)

/-- **Theorem 3.3 (6a)**: Translation invariance of free semigroup topological $r$-pressure under
adding a constant potential `c`: `P_r(f, φ + c) = P_r(f, φ) + c`. -/
theorem semigroupRPressure_add_const {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    (f : Fin m → X → X) (φ : C(X, ℝ)) (c : ℝ) (r : ℝ) :
    semigroupRPressure f (φ + ContinuousMap.const X c) r =
      semigroupRPressure f φ r + (c : EReal) := by
  refine ereal_eq_add_coe_of_le (fun ψ ↦ semigroupRPressure f ψ r) (fun ψ d ↦ ?_) φ c
  refine iSup₂_le fun ε hε ↦ ?_; rw [semigroupRPressureEps_def]
  refine (expGrowthSup_coe_mul_le (v := fun n ↦ semigroupRSpanPartitionSum f ψ n ε r) (d := d)
    fun n ↦ ?_).trans ?_
  · rw [semigroupRSpanPartitionSum_def, semigroupRSpanPartitionSum_def, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    simp_rw [mul_left_comm _ ((m : ℝ≥0∞) ^ n)⁻¹]; gcongr with w hw
    let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (d * (n : ℝ)))
    have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
    calc wordRSpanPartitionSum f (⇑ψ + ⇑(ContinuousMap.const X d)) w ε r
        = K * (K⁻¹ * wordRSpanPartitionSum f
            ((ψ + ContinuousMap.const X d : C(X, ℝ)) : X → ℝ) w ε r) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hK0 hKt, one_mul]; rfl
      _ ≤ K * wordRSpanPartitionSum f (ψ : X → ℝ) w ε r := by
          rw [wordRSpanPartitionSum_def (φ := (ψ : X → ℝ))]
          refine mul_le_mul_right (le_iInf₂ fun F hF ↦ ?_) K
          have h1 : wordRSpanPartitionSum f
              ((ψ + ContinuousMap.const X d : C(X, ℝ)) : X → ℝ) w ε r ≤
              K * ∑ x ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f ψ w x)) := by
            refine (wordRSpanPartitionSum_le
              ((ψ + ContinuousMap.const X d : C(X, ℝ)) : X → ℝ) hF).trans ?_
            rw [Finset.mul_sum]; gcongr with x _
            rw [wordBirkhoffSum_add_const f ψ d hw x, Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_nonneg _)]
          exact (mul_le_mul_right h1 K⁻¹).trans_eq
            (by rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt, one_mul])
  · rw [add_comm (d : EReal)]; exact add_le_add_left
      (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRPressureEps f ψ ε' r) ε hε) _

/-- **Theorem 3.3 (2b, lower bound)**: On a compact metric space with continuous generators,
$h_r(f_0, \ldots, f_{m-1}) + \inf \varphi \le P_r(f_0, \ldots, f_{m-1}, \varphi)$. -/
theorem semigroupRPressure_ge_entropy_add_iInf {m : ℕ} {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : Fin m → X → X} (hf : ∀ i, Continuous (f i))
    (φ : C(X, ℝ)) (r : ℝ) :
    semigroupREntropy f r + ((sInf (Set.range (φ : X → ℝ)) : ℝ) : EReal) ≤
      semigroupRPressure f φ r := by
  have hle : ContinuousMap.const X (sInf (Set.range (φ : X → ℝ))) ≤ φ := fun x ↦
    csInf_le (isCompact_range φ.continuous).bddBelow (Set.mem_range_self x)
  calc semigroupREntropy f r + ((sInf (Set.range (φ : X → ℝ)) : ℝ) : EReal)
      = semigroupRPressure f
          ((0 : C(X, ℝ)) + ContinuousMap.const X (sInf (Set.range (φ : X → ℝ)))) r := by
        rw [semigroupRPressure_add_const, semigroupRPressure_zero_eq_entropy hf]
    _ ≤ semigroupRPressure f φ r := by
        rw [ContinuousMap.coe_zero, zero_add]; exact semigroupRPressure_mono f hle r

/-- **Theorem 3.3 (2b, upper bound)**: On a compact metric space with continuous generators,
$P_r(f_0, \ldots, f_{m-1}, \varphi) \le h_r(f_0, \ldots, f_{m-1}) + \sup \varphi$. -/
theorem semigroupRPressure_le_entropy_add_iSup {m : ℕ} {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : Fin m → X → X} (hf : ∀ i, Continuous (f i))
    (φ : C(X, ℝ)) (r : ℝ) :
    semigroupRPressure f φ r ≤
      semigroupREntropy f r + ((sSup (Set.range (φ : X → ℝ)) : ℝ) : EReal) := by
  have hle : φ ≤ ContinuousMap.const X (sSup (Set.range (φ : X → ℝ))) := fun x ↦
    le_csSup (isCompact_range φ.continuous).bddAbove (Set.mem_range_self x)
  calc semigroupRPressure f φ r
      ≤ semigroupRPressure f
          ((0 : C(X, ℝ)) + ContinuousMap.const X (sSup (Set.range (φ : X → ℝ)))) r := by
        rw [ContinuousMap.coe_zero, zero_add]; exact semigroupRPressure_mono f hle r
    _ = semigroupREntropy f r + ((sSup (Set.range (φ : X → ℝ)) : ℝ) : EReal) := by
        rw [semigroupRPressure_add_const, semigroupRPressure_zero_eq_entropy hf]

/-- **Theorem 3.3 (3)**: On a nonempty compact metric space with `m ≥ 1`, continuous generators,
and `0 < r`, $P_r(f_0, \ldots, f_{m-1}, \cdot)$ is either finite-valued on all of $C(X, \mathbb{R})$
or identically $+\infty$. -/
theorem semigroupRPressure_finite_or_const_top {m : ℕ} {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [NeZero m] {f : Fin m → X → X} (hf : ∀ i, Continuous (f i))
    {r : ℝ} (hr : 0 < r) :
    (∀ φ : C(X, ℝ), semigroupRPressure f φ r ≠ ⊥ ∧ semigroupRPressure f φ r ≠ ⊤) ∨
      (∀ φ : C(X, ℝ), semigroupRPressure f φ r = ⊤) := by
  have _ := hr
  by_cases htop : semigroupREntropy f r = ⊤
  · right; intro φ; have hge := semigroupRPressure_ge_entropy_add_iInf hf φ r
    rw [htop, EReal.top_add_coe] at hge; exact top_le_iff.mp hge
  · left; intro φ; exact ⟨semigroupRPressure_ne_bot f φ r,
      ne_of_lt ((semigroupRPressure_le_entropy_add_iSup hf φ r).trans_lt
        (EReal.add_lt_top htop (EReal.coe_ne_top _)))⟩

/-- **Theorem 3.3 (4a, scale-`ε` Lipschitz upper bound)**:
`P_r^s(f, φ, ε) ≤ P_r^s(f, ψ, ε) + ‖φ - ψ‖`. -/
theorem semigroupRSepPressureEps_lipschitz {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (f : Fin m → X → X) (φ ψ : C(X, ℝ)) (ε r : ℝ) :
    semigroupRSepPressureEps f φ ε r ≤ semigroupRSepPressureEps f ψ ε r + (‖φ - ψ‖ : EReal) := by
  rw [semigroupRSepPressureEps_def, semigroupRSepPressureEps_def]
  refine (expGrowthSup_coe_mul_le (v := fun n ↦ semigroupRSepPartitionSum f ψ n ε r)
    (d := ‖φ - ψ‖) fun n ↦ ?_).trans_eq (add_comm _ _)
  rw [semigroupRSepPartitionSum_def, semigroupRSepPartitionSum_def, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  simp_rw [mul_left_comm _ ((m : ℝ≥0∞) ^ n)⁻¹]; gcongr with w hw
  refine iSup₂_le fun E hE ↦ ?_
  refine (mul_le_mul_right (tsum_le_wordRSepPartitionSum (ψ : X → ℝ) hE) _).trans' ?_
  rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun x ↦ ?_
  rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hlen : (w.length : ℝ) = n := by exact_mod_cast mem_wordsOfLength.mp hw
  have hsub : wordBirkhoffSum f φ w x.1 - wordBirkhoffSum f ψ w x.1 =
      wordBirkhoffSum f (fun y ↦ (φ - ψ) y) w x.1 := by
    simp only [wordBirkhoffSum_eq_sum_suffixAt, ContinuousMap.sub_apply, Finset.sum_sub_distrib]
  have hsum : ‖φ - ψ‖ * (n : ℝ) = ∑ _k : Fin w.length, ‖φ - ψ‖ := by
    simp [_root_.nsmul_eq_mul, hlen, mul_comm]
  have hdiff : wordBirkhoffSum f φ w x.1 - wordBirkhoffSum f ψ w x.1 ≤ ‖φ - ψ‖ * (n : ℝ) := by
    rw [hsub, hsum, wordBirkhoffSum_eq_sum_suffixAt]
    exact Finset.sum_le_sum fun k _ ↦
      (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (φ - ψ) _)
  linarith

/-- **Theorem 3.3 (4b, Lipschitz upper bound)**:
`P_r^s(f, φ) ≤ P_r^s(f, ψ) + ‖φ - ψ‖`. -/
theorem semigroupRSepPressure_lipschitz {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (f : Fin m → X → X) (φ ψ : C(X, ℝ)) (r : ℝ) :
    semigroupRSepPressure f φ r ≤ semigroupRSepPressure f ψ r + (‖φ - ψ‖ : EReal) :=
  iSup₂_le fun ε hε ↦ (semigroupRSepPressureEps_lipschitz f φ ψ ε r).trans
    (add_le_add_left
      (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRSepPressureEps f ψ ε' r) ε hε) _)

/-- **Theorem 3.3 (4c, finite `toReal` Lipschitz bound)**: When `P_r^s(f, φ) < ⊤` and
`P_r^s(f, ψ) < ⊤` on a nonempty compact space with `m ≥ 1`,
`|(P_r^s(f, φ)).toReal - (P_r^s(f, ψ)).toReal| ≤ ‖φ - ψ‖`. -/
theorem semigroupRSepPressure_toReal_dist_le {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] [NeZero m] (f : Fin m → X → X) {φ ψ : C(X, ℝ)} {r : ℝ}
    (hφ : semigroupRSepPressure f φ r < ⊤) (hψ : semigroupRSepPressure f ψ r < ⊤) :
    |(semigroupRSepPressure f φ r).toReal - (semigroupRSepPressure f ψ r).toReal| ≤ ‖φ - ψ‖ := by
  have h1 := semigroupRSepPressure_lipschitz f φ ψ r
  have h2 : semigroupRSepPressure f ψ r ≤ semigroupRSepPressure f φ r + (‖φ - ψ‖ : EReal) := by
    simpa [norm_sub_rev] using semigroupRSepPressure_lipschitz f ψ φ r
  rw [← EReal.coe_toReal hφ.ne (semigroupRSepPressure_ne_bot f φ r),
    ← EReal.coe_toReal hψ.ne (semigroupRSepPressure_ne_bot f ψ r),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 3.3 (5a, scale-`ε` convexity)**: For `0 ≤ t ≤ 1`,
`P_r^s(f, t • φ + (1 - t) • ψ, ε) ≤ t P_r^s(f, φ, ε) + (1 - t) P_r^s(f, ψ, ε)`. -/
theorem semigroupRSepPressureEps_convex {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] [NeZero m] (f : Fin m → X → X) (φ ψ : C(X, ℝ))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ε r : ℝ) :
    semigroupRSepPressureEps f (t • φ + (1 - t) • ψ) ε r ≤
      (t : EReal) * semigroupRSepPressureEps f φ ε r +
        ((1 - t : ℝ) : EReal) * semigroupRSepPressureEps f ψ ε r := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'; · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'; · simp
  have h1t : 0 < 1 - t := sub_pos.mpr ht1'
  let p : ℝ := 1 / t; let q : ℝ := 1 / (1 - t)
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨one_lt_one_div ht0' ht1', by simp [p, q]⟩
  have hword : ∀ w : Word m, wordRSepPartitionSum f (t • φ + (1 - t) • ψ) w ε r ≤
      wordRSepPartitionSum f φ w ε r ^ t * wordRSepPartitionSum f ψ w ε r ^ (1 - t) := fun w ↦ by
    refine iSup₂_le fun E hE ↦ ?_
    let a : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (t * wordBirkhoffSum f φ w x.1))
    let b : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp ((1 - t) * wordBirkhoffSum f ψ w x.1))
    have hab : ∀ x : E,
        ENNReal.ofReal (Real.exp (wordBirkhoffSum f (t • φ + (1 - t) • ψ) w x.1)) = a x * b x := by
      intro x; have hb : wordBirkhoffSum f (t • φ + (1 - t) • ψ) w x.1 =
          t * wordBirkhoffSum f φ w x.1 + (1 - t) * wordBirkhoffSum f ψ w x.1 := by
        simp only [wordBirkhoffSum_eq_sum_suffixAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, Finset.mul_sum]
      rw [hb, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hap : ∀ x : E,
        a x ^ p = ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) := fun x ↦ by
      dsimp [a, p]; rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2; field_simp [ht0'.ne']
    have hbq : ∀ x : E,
        b x ^ q = ENNReal.ofReal (Real.exp (wordBirkhoffSum f ψ w x.1)) := fun x ↦ by
      dsimp [b, q]; rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2; field_simp [h1t.ne']
    calc ∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f (t • φ + (1 - t) • ψ) w x.1))
        = ∑' x : E, a x * b x := tsum_congr hab
      _ ≤ (∑' x : E, a x ^ p) ^ (1 / p) * (∑' x : E, b x ^ q) ^ (1 / q) :=
          ennreal_tsum_mul_le_rpow a b hpq
      _ = (∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1))) ^ t *
            (∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f ψ w x.1))) ^ (1 - t) := by
          rw [one_div_one_div t, one_div_one_div (1 - t)]; simp_rw [hap, hbq]
      _ ≤ wordRSepPartitionSum f φ w ε r ^ t * wordRSepPartitionSum f ψ w ε r ^ (1 - t) :=
          mul_le_mul (ENNReal.rpow_le_rpow (tsum_le_wordRSepPartitionSum (φ : X → ℝ) hE) ht0'.le)
            (ENNReal.rpow_le_rpow (tsum_le_wordRSepPartitionSum (ψ : X → ℝ) hE) h1t.le)
            bot_le bot_le
  have hpart : ∀ n : ℕ, semigroupRSepPartitionSum f (t • φ + (1 - t) • ψ) n ε r ≤
      semigroupRSepPartitionSum f φ n ε r ^ t * semigroupRSepPartitionSum f ψ n ε r ^ (1 - t) := by
    intro n; rw [semigroupRSepPartitionSum_def, semigroupRSepPartitionSum_def,
      semigroupRSepPartitionSum_def]
    let c : ℝ≥0∞ := ((m : ℝ≥0∞) ^ n)⁻¹
    have hc : c = c ^ t * c ^ (1 - t) := by
      rw [← ENNReal.rpow_add _ _
        (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)))
        (ENNReal.inv_ne_top.mpr (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne m)))),
        add_sub_cancel, ENNReal.rpow_one]
    have hsum_holder :
        (∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f (t • φ + (1 - t) • ψ) w ε r) ≤
          (∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f φ w ε r) ^ t *
            (∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f ψ w ε r) ^ (1 - t) := by
      refine ((Finset.sum_le_sum fun w _ ↦ hword w).trans
        (ENNReal.inner_le_Lp_mul_Lq _ _ _ hpq)).trans_eq ?_
      rw [one_div_one_div t, one_div_one_div (1 - t)]
      congr 2 <;> refine Finset.sum_congr rfl fun w _ ↦ ?_
      · rw [← ENNReal.rpow_mul, show t * p = 1 by dsimp [p]; field_simp [ht0'.ne'],
          ENNReal.rpow_one]
      · rw [← ENNReal.rpow_mul, show (1 - t) * q = 1 by dsimp [q]; field_simp [h1t.ne'],
          ENNReal.rpow_one]
    calc c * ∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f (t • φ + (1 - t) • ψ) w ε r
        ≤ (c ^ t * c ^ (1 - t)) * ((∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f φ w ε r) ^ t *
            (∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f ψ w ε r) ^ (1 - t)) :=
          mul_le_mul' hc.le hsum_holder
      _ = (c * ∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f φ w ε r) ^ t *
            (c * ∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f ψ w ε r) ^ (1 - t) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ ht0'.le, ENNReal.mul_rpow_of_nonneg _ _ h1t.le]; ring
  let u₁ : ℕ → ℝ≥0∞ := fun n ↦ semigroupRSepPartitionSum f φ n ε r ^ t
  let u₂ : ℕ → ℝ≥0∞ := fun n ↦ semigroupRSepPartitionSum f ψ n ε r ^ (1 - t)
  have hu₁ : expGrowthSup u₁ = (t : EReal) * semigroupRSepPressureEps f φ ε r :=
    expGrowthSup_rpow_of_pos' ht0'
  have hu₂ : expGrowthSup u₂ = ((1 - t : ℝ) : EReal) * semigroupRSepPressureEps f ψ ε r :=
    expGrowthSup_rpow_of_pos' h1t
  exact ((expGrowthSup_monotone hpart).trans (expGrowthSup_mul_le
    (.inl (hu₁ ▸ coe_mul_ne_bot ht0'.le (semigroupRSepPressureEps_ne_bot f φ ε r)))
    (.inr (hu₂ ▸ coe_mul_ne_bot h1t.le (semigroupRSepPressureEps_ne_bot f ψ ε r))))).trans_eq
    (by rw [hu₁, hu₂])

/-- **Theorem 3.3 (5b, convexity of $P_r^s$)**: For `0 ≤ t ≤ 1`,
`P_r^s(f, t • φ + (1 - t) • ψ) ≤ t P_r^s(f, φ) + (1 - t) P_r^s(f, ψ)`. -/
theorem semigroupRSepPressure_convex {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] [NeZero m] (f : Fin m → X → X) (φ ψ : C(X, ℝ))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : ℝ) :
    semigroupRSepPressure f (t • φ + (1 - t) • ψ) r ≤
      (t : EReal) * semigroupRSepPressure f φ r +
        ((1 - t : ℝ) : EReal) * semigroupRSepPressure f ψ r :=
  iSup₂_le fun ε hε ↦ (semigroupRSepPressureEps_convex f φ ψ ht0 ht1 ε r).trans
    (add_le_add
      (mul_le_mul_of_nonneg_left
        (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRSepPressureEps f φ ε' r) ε hε)
        (EReal.coe_nonneg.mpr ht0))
      (mul_le_mul_of_nonneg_left
        (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRSepPressureEps f ψ ε' r) ε hε)
        (EReal.coe_nonneg.mpr (sub_nonneg.mpr ht1))))

/-- **Theorem 3.3 (6b)**: Translation invariance of separated $r$-pressure under adding a
constant potential `c`: `P_r^s(f, φ + c) = P_r^s(f, φ) + c`. -/
theorem semigroupRSepPressure_add_const {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    (f : Fin m → X → X) (φ : C(X, ℝ)) (c : ℝ) (r : ℝ) :
    semigroupRSepPressure f (φ + ContinuousMap.const X c) r =
      semigroupRSepPressure f φ r + (c : EReal) := by
  refine ereal_eq_add_coe_of_le (fun ψ ↦ semigroupRSepPressure f ψ r) (fun ψ d ↦ ?_) φ c
  refine iSup₂_le fun ε hε ↦ ?_; rw [semigroupRSepPressureEps_def]
  refine (expGrowthSup_coe_mul_le (v := fun n ↦ semigroupRSepPartitionSum f ψ n ε r) (d := d)
    fun n ↦ ?_).trans ?_
  · rw [semigroupRSepPartitionSum_def, semigroupRSepPartitionSum_def, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    simp_rw [mul_left_comm _ ((m : ℝ≥0∞) ^ n)⁻¹]; gcongr with w hw
    refine iSup₂_le fun E hE ↦ ?_
    refine (mul_le_mul_right (tsum_le_wordRSepPartitionSum (ψ : X → ℝ) hE) _).trans' ?_
    rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun x ↦ ?_
    rw [wordBirkhoffSum_add_const f ψ d hw x.1, ← EReal.coe_natCast, ← EReal.coe_mul,
      EReal.exp_coe, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · rw [add_comm (d : EReal)]; exact add_le_add_left
      (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRSepPressureEps f ψ ε' r) ε hε) _

/-- **Theorem 3.3 (7)**: Subadditivity of separated $r$-pressure up to `log m`:
`P_r^s(f, φ + ψ) ≤ P_r^s(f, φ) + P_r^s(f, ψ) + log m`. -/
theorem semigroupRSepPressure_add_le {m : ℕ} {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [NeZero m] (f : Fin m → X → X) (φ ψ : C(X, ℝ)) (r : ℝ) :
    semigroupRSepPressure f (φ + ψ) r ≤
      semigroupRSepPressure f φ r + semigroupRSepPressure f ψ r + (Real.log m : EReal) := by
  refine iSup₂_le fun ε hε ↦ ?_
  rcases isEmpty_or_nonempty X with hX | hX
  · have hbot : semigroupRSepPressureEps f (φ + ψ) ε r = ⊥ := by
      rw [semigroupRSepPressureEps_def, ← le_bot_iff, expGrowthSup_le_iff]; intro b _
      filter_upwards [eventually_ge_atTop 1] with n _
      have hsum0 : semigroupRSepPartitionSum f (φ + ψ) n ε r = 0 := by
        rw [semigroupRSepPartitionSum_def, mul_eq_zero]; right
        refine Finset.sum_eq_zero fun w _ ↦ ?_; rw [wordRSepPartitionSum_def]
        refine iSup₂_eq_bot.mpr fun E _ ↦ ?_; have : IsEmpty E := ⟨fun x ↦ hX.false x.1⟩; simp
      rw [hsum0]; exact bot_le
    rw [hbot]; exact bot_le
  let u : ℕ → ℝ≥0∞ := fun n ↦ (m : ℝ≥0∞) ^ n
  have hu_sup : expGrowthSup u = (Real.log m : EReal) :=
    expGrowthSup_pow.trans (ennreal_log_natCast m)
  have hpart : ∀ n : ℕ, semigroupRSepPartitionSum f (φ + ψ) n ε r ≤
      u n * (semigroupRSepPartitionSum f φ n ε r * semigroupRSepPartitionSum f ψ n ε r) := by
    intro n
    rw [semigroupRSepPartitionSum_def, semigroupRSepPartitionSum_def, semigroupRSepPartitionSum_def]
    let c : ℝ≥0∞ := ((m : ℝ≥0∞) ^ n)⁻¹
    have huc : u n * (c * c) = c := by
      dsimp [u, c]; rw [← mul_assoc, ENNReal.mul_inv_cancel
        (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne m)))
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)), one_mul]
    have hword : ∀ w : Word m, wordRSepPartitionSum f (φ + ψ) w ε r ≤
        wordRSepPartitionSum f φ w ε r * wordRSepPartitionSum f ψ w ε r := fun w ↦ by
      refine iSup₂_le fun E hE ↦ ?_
      calc ∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f (φ + ψ) w x.1))
          = ∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) *
              ENNReal.ofReal (Real.exp (wordBirkhoffSum f ψ w x.1)) := tsum_congr fun x ↦ by
            simp only [wordBirkhoffSum_eq_sum_suffixAt, Pi.add_apply, Finset.sum_add_distrib,
              Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
        _ ≤ (∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1))) *
              wordRSepPartitionSum f ψ w ε r := by
            rw [← ENNReal.tsum_mul_right]; exact tsum_le_tsum fun x ↦
              mul_le_mul_right ((le_tsum _ x).trans (tsum_le_wordRSepPartitionSum (ψ : X → ℝ) hE)) _
        _ ≤ wordRSepPartitionSum f φ w ε r * wordRSepPartitionSum f ψ w ε r :=
            mul_le_mul_left (tsum_le_wordRSepPartitionSum (φ : X → ℝ) hE) _
    have hsum : (∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f (φ + ψ) w ε r) ≤
        (∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f φ w ε r) *
          (∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f ψ w ε r) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun w hw ↦ (hword w).trans
        (mul_le_mul_right (Finset.single_le_sum
          (f := fun w' ↦ wordRSepPartitionSum f ψ w' ε r) (fun _ _ ↦ bot_le) hw) _)
    calc c * ∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f (φ + ψ) w ε r
        ≤ (u n * (c * c)) * ((∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f φ w ε r) *
            (∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f ψ w ε r)) := mul_le_mul' huc.ge hsum
      _ = u n * ((c * ∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f φ w ε r) *
            (c * ∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f ψ w ε r)) := by ring
  refine ((expGrowthSup_monotone hpart).trans (expGrowthSup_coe_add_mul_le hu_sup
    (semigroupRSepPressureEps_ne_bot f φ ε r) (semigroupRSepPressureEps_ne_bot f ψ ε r))).trans ?_
  exact add_le_add_left (add_le_add
    (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRSepPressureEps f φ ε' r) ε hε)
    (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRSepPressureEps f ψ ε' r) ε hε)) _

/-- **Theorem 3.3 (8a)**: For `1 ≤ c`,
`P_r^s(f, c • φ) ≤ c P_r^s(f, φ) + (c - 1) log m`. -/
theorem semigroupRSepPressure_smul_le_of_one_le {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [NeZero m] (f : Fin m → X → X) (φ : C(X, ℝ)) {c : ℝ} (hc : 1 ≤ c) (r : ℝ) :
    semigroupRSepPressure f (c • φ) r ≤
      (c : EReal) * semigroupRSepPressure f φ r + (((c - 1) * Real.log m : ℝ) : EReal) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  refine iSup₂_le fun ε hε ↦ ?_
  let u : ℕ → ℝ≥0∞ := fun n ↦ (m : ℝ≥0∞) ^ ((c - 1) * (n : ℝ))
  have hpart : ∀ n : ℕ, semigroupRSepPartitionSum f (c • φ) n ε r ≤
      u n * semigroupRSepPartitionSum f φ n ε r ^ c := fun n ↦ by
    rw [semigroupRSepPartitionSum_def, semigroupRSepPartitionSum_def]
    let d : ℝ≥0∞ := ((m : ℝ≥0∞) ^ n)⁻¹
    have hudc : u n * d ^ c = d := by
      dsimp [u, d]
      rw [← ENNReal.rpow_natCast (m : ℝ≥0∞) n, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)]
      congr 1; ring
    have hword : ∀ w : Word m, wordRSepPartitionSum f (c • φ) w ε r ≤
        wordRSepPartitionSum f φ w ε r ^ c := fun w ↦ by
      refine iSup₂_le fun E hE ↦ ?_
      calc ∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f (c • φ) w x.1))
          = ∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) ^ c :=
            tsum_congr fun x ↦ by
              have hb : wordBirkhoffSum f (c • φ) w x.1 = c * wordBirkhoffSum f φ w x.1 := by
                simp only [wordBirkhoffSum_eq_sum_suffixAt, Pi.smul_apply, smul_eq_mul,
                  Finset.mul_sum]
              rw [hb, mul_comm c, Real.exp_mul, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
        _ ≤ (∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1))) ^ c :=
            ennreal_tsum_rpow_le_of_one_le _ hc
        _ ≤ wordRSepPartitionSum f φ w ε r ^ c :=
            ENNReal.rpow_le_rpow (tsum_le_wordRSepPartitionSum (φ : X → ℝ) hE) hc0.le
    calc d * ∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f (c • φ) w ε r
        ≤ (u n * d ^ c) * (∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f φ w ε r) ^ c :=
          mul_le_mul' hudc.ge ((Finset.sum_le_sum fun w _ ↦ hword w).trans
            (ennreal_sum_rpow_le_of_one_le _ _ hc))
      _ = u n * (d * ∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f φ w ε r) ^ c := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hc0.le]; ring
  refine ((expGrowthSup_monotone hpart).trans
    (expGrowthSup_coe_add_single_le (expGrowthSup_pow_sub_one m c))).trans ?_
  rw [expGrowthSup_rpow_of_pos' hc0]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRSepPressureEps f φ ε' r) ε hε)
    (EReal.coe_nonneg.mpr hc0.le)) _

/-- **Theorem 3.3 (8b)**: For `c ≤ 1` on a nonempty compact space with `m ≥ 1`,
`c P_r^s(f, φ) + (c - 1) log m ≤ P_r^s(f, c • φ)`. -/
theorem semigroupRSepPressure_smul_ge_of_le_one {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] [NeZero m] (f : Fin m → X → X) (φ : C(X, ℝ)) {c : ℝ}
    (hc : c ≤ 1) (r : ℝ) :
    (c : EReal) * semigroupRSepPressure f φ r + (((c - 1) * Real.log m : ℝ) : EReal) ≤
      semigroupRSepPressure f (c • φ) r := by
  have hzero_nonneg : (0 : EReal) ≤ semigroupRSepPressure f 0 r := by
    have h0 : (0 : EReal) ≤ semigroupRSepPressureEps f 0 1 r := by
      rw [semigroupRSepPressureEps_def]
      refine Frequently.le_expGrowthSup (Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [EReal.zero_mul, EReal.exp_zero, semigroupRSepPartitionSum_def,
        inv_pow_mul_sum_wordsOfLength_const m hn (1 : ℝ≥0∞)]
      obtain ⟨x₀⟩ := ‹Nonempty X›
      refine mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ ?_) _
      refine (tsum_le_wordRSepPartitionSum (0 : X → ℝ)
        (isWordRSeparated_singleton f w 1 r x₀)).trans' ?_
      rw [tsum_fintype, Fintype.sum_unique]; simp [wordBirkhoffSum_eq_sum_suffixAt]
    exact h0.trans (le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦ semigroupRSepPressureEps f 0 ε r) 1
      zero_lt_one)
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have h1c : 0 < 1 - c := by linarith
    let t : ℝ := 1 / (1 - c)
    have h1t : 1 - t = -c / (1 - c) := by dsimp [t]; field_simp [h1c.ne']; ring
    have hcomb : t • ((c • φ : C(X, ℝ)) : X → ℝ) + (1 - t) • φ = 0 := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.coe_smul, Pi.zero_apply,
        smul_eq_mul, h1t]; dsimp [t]; field_simp [h1c.ne']; ring
    have hconv := semigroupRSepPressure_convex f (c • φ) φ
      (one_div_nonneg.mpr h1c.le) ((div_le_one h1c).mpr (by linarith)) r
    rw [hcomb] at hconv
    have hmul := mul_le_mul_of_nonneg_left (hzero_nonneg.trans hconv) (EReal.coe_nonneg.mpr h1c.le)
    rw [mul_zero,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr h1c.le) (EReal.coe_ne_top _),
      ← mul_assoc, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul,
      show (1 - c) * t = 1 by dsimp [t]; field_simp [h1c.ne'],
      show (1 - c) * (1 - t) = -c by rw [h1t]; field_simp [h1c.ne'],
      EReal.coe_one, one_mul] at hmul
    have hcle :=
      ereal_coe_mul_le_of_zero_le_add_neg hc_neg (semigroupRSepPressure_ne_bot f φ r) hmul
    exact (add_le_add_right (EReal.coe_le_coe_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_natCast_nonneg m))) _).trans
      ((add_zero _).le.trans hcle)
  · simp only [EReal.coe_zero, zero_mul, zero_add, zero_sub, neg_one_mul, zero_smul]
    exact (EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr (Real.log_natCast_nonneg m))).trans hzero_nonneg
  · have hup := semigroupRSepPressure_smul_le_of_one_le f (c • φ) (one_le_one_div hc_pos hc) r
    have hsmul : (1 / c) • ((c • φ : C(X, ℝ)) : X → ℝ) = φ := by ext x; simp [hc_pos.ne']
    rw [hsmul] at hup
    have hmul := mul_le_mul_of_nonneg_left hup (EReal.coe_nonneg.mpr hc_pos.le)
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc_pos.le)
        (EReal.coe_ne_top _), ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul,
      mul_one_div_cancel hc_pos.ne',
      show c * ((1 / c - 1) * Real.log m) = -((c - 1) * Real.log m) by
        field_simp [hc_pos.ne']; ring,
      EReal.coe_one, one_mul, EReal.coe_neg] at hmul
    rw [add_comm, ereal_coe_add_le_iff'', EReal.coe_neg,
      add_comm _ (semigroupRSepPressure f (c • ⇑φ) r)]
    exact hmul

/-- **Theorem 3.3 (9)**: Modulus bounds for separated $r$-pressure on a nonempty compact space
with `m ≥ 1`: `-2 log m - P_r^s(f, |φ|) ≤ P_r^s(f, φ) ≤ P_r^s(f, |φ|)`. -/
theorem semigroupRSepPressure_abs_bounds {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] [NeZero m] (f : Fin m → X → X) (φ : C(X, ℝ)) (r : ℝ) :
    ((-2 * Real.log m : ℝ) : EReal) - semigroupRSepPressure f |φ| r ≤
      semigroupRSepPressure f φ r ∧
      semigroupRSepPressure f φ r ≤ semigroupRSepPressure f |φ| r := by
  let ψ : C(X, ℝ) := ⟨fun x ↦ |φ x|, φ.continuous.abs⟩
  change ((-2 * Real.log m : ℝ) : EReal) - semigroupRSepPressure f ψ r ≤
    semigroupRSepPressure f φ r ∧ semigroupRSepPressure f φ r ≤ semigroupRSepPressure f ψ r
  refine ⟨?_, semigroupRSepPressure_mono f (fun x ↦ le_abs_self (φ x)) r⟩
  have hneg_le : (-1 : ℝ) • ψ ≤ φ := fun x ↦ by
    change (-1 : ℝ) * |φ x| ≤ φ x; linarith [neg_abs_le (φ x)]
  have hscale := semigroupRSepPressure_smul_ge_of_le_one f ψ (c := -1) (by norm_num) r
  have hcoeff : (((-1 - 1) * Real.log m : ℝ) : EReal) = ((-2 * Real.log m : ℝ) : EReal) := by
    congr 1; ring
  rw [EReal.coe_neg, EReal.coe_one, neg_one_mul, hcoeff, add_comm, ← sub_eq_add_neg] at hscale
  exact hscale.trans (semigroupRSepPressure_mono f hneg_le r)

end Theorem33

/-! ### Part 2: Factor Maps and Topological Conjugacy (Theorem 3.4) -/

section Theorem34

private lemma semiconj_semigroupAct {m : ℕ} {X₁ X₂ : Type*} {f : Fin m → X₁ → X₁}
    {g : Fin m → X₂ → X₂} {π : X₁ → X₂} (hπ : ∀ i, π ∘ f i = g i ∘ π) (w : Word m) (x : X₁) :
    π (semigroupAct f w x) = semigroupAct g w (π x) := by
  have hfold : ∀ l : List (Fin m), π (l.foldr f x) = l.foldr g (π x) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih =>
      calc π (f a (l.foldr f x)) = g a (π (l.foldr f x)) := congrFun (hπ a) (l.foldr f x)
        _ = g a (l.foldr g (π x)) := congrArg (g a) ih
  exact hfold w.toList

/-- **Theorem 3.4 (factor inequality)**: If `π : X₁ → X₂` is a continuous surjection from a
compact metric space `X₁` onto a metric space `X₂` semiconjugating `f` to `g`
(`∀ i, π ∘ f i = g i ∘ π`), then `P_r(g, φ) ≤ P_r(f, φ ∘ π)`. -/
theorem semigroupRPressure_factor_le {m : ℕ} {X₁ X₂ : Type*} [MetricSpace X₁] [CompactSpace X₁]
    [MetricSpace X₂] {f : Fin m → X₁ → X₁} {g : Fin m → X₂ → X₂}
    {π : X₁ → X₂} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_conj : ∀ i, π ∘ f i = g i ∘ π) (φ : C(X₂, ℝ)) (r : ℝ) :
    semigroupRPressure g φ r ≤ semigroupRPressure f (φ.comp ⟨π, hπ_cont⟩) r := by
  classical
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hπ_cont) ε hε
  have hword : ∀ w : Word m,
      wordRSpanPartitionSum g φ w ε r ≤
        wordRSpanPartitionSum f (φ.comp ⟨π, hπ_cont⟩) w δ r := fun w ↦ by
    refine le_iInf₂ fun F hF ↦ ?_
    have hF_img : IsWordRSpanning g w ε r ((F.image π : Finset X₂) : Set X₂) := fun y ↦ by
      obtain ⟨x, rfl⟩ := hπ_surj y; obtain ⟨z, hzF, hxz⟩ := hF x
      refine ⟨π z, Finset.mem_coe.mpr (Finset.mem_image_of_mem π (Finset.mem_coe.mp hzF)), ?_⟩
      rw [mem_wordRBall_iff] at hxz ⊢
      refine hxz.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card fun w' hw' ↦ ?_)) (Nat.cast_nonneg w.length))
      obtain ⟨hw'_suf, hw'_dist⟩ := Finset.mem_filter.mp hw'
      refine Finset.mem_filter.mpr ⟨hw'_suf, ?_⟩
      rw [← semiconj_semigroupAct hπ_conj, ← semiconj_semigroupAct hπ_conj]
      exact hδ_uc hw'_dist
    refine (wordRSpanPartitionSum_le (φ := (φ : X₂ → ℝ)) hF_img).trans ?_
    have himg_sum : (∑ y ∈ F.image π, ENNReal.ofReal (Real.exp (wordBirkhoffSum g φ w y))) ≤
        ∑ z ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum g φ w (π z))) := by
      clear hF_img hF
      induction F using Finset.induction_on with
      | empty => simp
      | insert z₀ F₀ hz₀ ih =>
        rw [Finset.image_insert, Finset.sum_insert hz₀]
        by_cases hm : π z₀ ∈ F₀.image π
        · rw [Finset.insert_eq_of_mem hm]; exact ih.trans le_add_self
        · rw [Finset.sum_insert hm]; exact add_le_add_right ih _
    refine himg_sum.trans_eq (Finset.sum_congr rfl fun z _ ↦ ?_)
    simp only [wordBirkhoffSum_eq_sum_suffixAt, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      semiconj_semigroupAct hπ_conj]
  exact (expGrowthSup_monotone fun n ↦
    mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ hword w) _).trans (le_iSup₂
      (f := fun (δ' : ℝ) (_ : 0 < δ') ↦ semigroupRPressureEps f (φ.comp ⟨π, hπ_cont⟩) δ' r) δ hδ)

/-- **Theorem 3.4 (topological conjugacy invariance)**: If `e : X₁ ≃ₜ X₂` is a homeomorphism
conjugating `f` to `g` (`∀ i, e ∘ f i = g i ∘ e`), then `P_r(g, φ) = P_r(f, φ ∘ e)`. -/
theorem semigroupRPressure_congr_homeomorph {m : ℕ} {X₁ X₂ : Type*} [MetricSpace X₁]
    [CompactSpace X₁] [MetricSpace X₂] [CompactSpace X₂] {f : Fin m → X₁ → X₁}
    {g : Fin m → X₂ → X₂} (e : X₁ ≃ₜ X₂) (he : ∀ i, e ∘ f i = g i ∘ e)
    (φ : C(X₂, ℝ)) (r : ℝ) :
    semigroupRPressure g φ r = semigroupRPressure f (φ.comp ⟨e, e.continuous⟩) r := by
  refine le_antisymm (semigroupRPressure_factor_le e.continuous e.surjective he φ r) ?_
  have he_symm : ∀ i, e.symm ∘ g i = f i ∘ e.symm := fun i ↦ by
    ext y; apply e.injective; have hi := congrFun (he i) (e.symm y)
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at hi ⊢; exact hi.symm
  have hback := semigroupRPressure_factor_le e.symm.continuous e.symm.surjective he_symm
    (φ.comp ⟨e, e.continuous⟩) r
  have hcomp : ((φ.comp ⟨e, e.continuous⟩).comp ⟨e.symm, e.symm.continuous⟩ : X₂ → ℝ) = φ := by
    ext y; simp
  rwa [hcomp] at hback

end Theorem34

/-! ### Part 3: Product Free Semigroup Actions and Superadditivity (Theorem 3.5) -/

section Theorem35

/-- Product free semigroup generators `(f₁ × f₂)_p (x₁, x₂) = (f₁ i x₁, f₂ j x₂)` indexed by
`p : Fin (m * k)` via `finProdFinEquiv.symm`. -/
def prodSemigroupGen {m k : ℕ} {X₁ X₂ : Type*} (f₁ : Fin m → X₁ → X₁) (f₂ : Fin k → X₂ → X₂) :
    Fin (m * k) → X₁ × X₂ → X₁ × X₂ :=
  fun p x ↦ (f₁ (finProdFinEquiv.symm p).1 x.1, f₂ (finProdFinEquiv.symm p).2 x.2)

/-- Definitional unfolding of `prodSemigroupGen`. -/
theorem prodSemigroupGen_def {m k : ℕ} {X₁ X₂ : Type*} (f₁ : Fin m → X₁ → X₁)
    (f₂ : Fin k → X₂ → X₂) :
    prodSemigroupGen f₁ f₂ =
      fun p x ↦ (f₁ (finProdFinEquiv.symm p).1 x.1, f₂ (finProdFinEquiv.symm p).2 x.2) := rfl

/-- Evaluation of `prodSemigroupGen`. -/
@[simp, grind =]
theorem prodSemigroupGen_apply {m k : ℕ} {X₁ X₂ : Type*} (f₁ : Fin m → X₁ → X₁)
    (f₂ : Fin k → X₂ → X₂) (p : Fin (m * k)) (x : X₁ × X₂) :
    prodSemigroupGen f₁ f₂ p x =
      (f₁ (finProdFinEquiv.symm p).1 x.1, f₂ (finProdFinEquiv.symm p).2 x.2) := rfl

/-- Continuity of `prodSemigroupGen` when the component generators are continuous. -/
theorem continuous_prodSemigroupGen {m k : ℕ} {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {f₁ : Fin m → X₁ → X₁} {f₂ : Fin k → X₂ → X₂}
    (hf₁ : ∀ i, Continuous (f₁ i)) (hf₂ : ∀ j, Continuous (f₂ j)) (p : Fin (m * k)) :
    Continuous (prodSemigroupGen f₁ f₂ p) :=
  ((hf₁ _).comp continuous_fst).prodMk ((hf₂ _).comp continuous_snd)

/-- Product continuous potential `(φ₁ × φ₂)(x₁, x₂) = φ₁(x₁) + φ₂(x₂)` on `X₁ × X₂`. -/
def prodPotential {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (φ₁ : C(X₁, ℝ)) (φ₂ : C(X₂, ℝ)) : C(X₁ × X₂, ℝ) where
  toFun x := φ₁ x.1 + φ₂ x.2
  continuous_toFun := (φ₁.continuous.comp continuous_fst).add (φ₂.continuous.comp continuous_snd)

/-- Definitional unfolding of `prodPotential`. -/
theorem prodPotential_def {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (φ₁ : C(X₁, ℝ)) (φ₂ : C(X₂, ℝ)) :
    (prodPotential φ₁ φ₂ : X₁ × X₂ → ℝ) = fun x ↦ φ₁ x.1 + φ₂ x.2 := rfl

/-- Evaluation of `prodPotential`. -/
@[simp, grind =]
theorem prodPotential_apply {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (φ₁ : C(X₁, ℝ)) (φ₂ : C(X₂, ℝ)) (x : X₁ × X₂) :
    prodPotential φ₁ φ₂ x = φ₁ x.1 + φ₂ x.2 := rfl

/-- First coordinate projection of a product word in `Word (m * k)`. -/
def wordProdFst {m k : ℕ} (w : Word (m * k)) : Word m :=
  ⟨w.toList.map fun p ↦ (finProdFinEquiv.symm p).1, by simp [w.ne_nil]⟩

/-- Second coordinate projection of a product word in `Word (m * k)`. -/
def wordProdSnd {m k : ℕ} (w : Word (m * k)) : Word k :=
  ⟨w.toList.map fun p ↦ (finProdFinEquiv.symm p).2, by simp [w.ne_nil]⟩

/-- Pairing of two words `w₁ : Word m` and `w₂ : Word k` into `Word (m * k)`. -/
def wordProdZip {m k : ℕ} (w₁ : Word m) (w₂ : Word k) : Word (m * k) :=
  ⟨List.zipWith (fun i j ↦ finProdFinEquiv (i, j)) w₁.toList w₂.toList, by
    cases h₁ : w₁.toList with
    | nil => exact absurd h₁ w₁.ne_nil
    | cons a l₁ => cases h₂ : w₂.toList with
      | nil => exact absurd h₂ w₂.ne_nil
      | cons b l₂ => simp⟩

@[simp, grind =]
theorem length_wordProdFst {m k : ℕ} (w : Word (m * k)) :
    (wordProdFst w).length = w.length := by simp [wordProdFst, List.length_map]; rfl

@[simp, grind =]
theorem length_wordProdSnd {m k : ℕ} (w : Word (m * k)) :
    (wordProdSnd w).length = w.length := by simp [wordProdSnd, List.length_map]; rfl

@[simp, grind =]
theorem length_wordProdZip {m k : ℕ} (w₁ : Word m) (w₂ : Word k) :
    (wordProdZip w₁ w₂).length = min w₁.length w₂.length := by
  simp [wordProdZip, List.length_zipWith]; rfl

@[simp]
theorem wordProdZip_wordProdFst_wordProdSnd {m k : ℕ} (w : Word (m * k)) :
    wordProdZip (wordProdFst w) (wordProdSnd w) = w := by
  apply Word.ext
  change List.zipWith (fun i j ↦ finProdFinEquiv (i, j))
    (w.toList.map fun p ↦ (finProdFinEquiv.symm p).1)
    (w.toList.map fun p ↦ (finProdFinEquiv.symm p).2) = w.toList
  induction w.toList with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, Prod.mk.eta, Equiv.apply_symm_apply]
    exact congrArg (p :: ·) ih

private lemma list_zipWith_fst_snd_of_length_eq {m k : ℕ} :
    ∀ {l₁ : List (Fin m)} {l₂ : List (Fin k)}, l₁.length = l₂.length →
      ((List.zipWith (fun i j ↦ finProdFinEquiv (i, j)) l₁ l₂).map
        fun p ↦ (finProdFinEquiv.symm p).1) = l₁ ∧
      ((List.zipWith (fun i j ↦ finProdFinEquiv (i, j)) l₁ l₂).map
        fun p ↦ (finProdFinEquiv.symm p).2) = l₂
  | [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | a :: l₁, b :: l₂, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    obtain ⟨ih₁, ih₂⟩ := list_zipWith_fst_snd_of_length_eq h
    simp only [List.zipWith_cons_cons, List.map_cons, Equiv.symm_apply_apply]
    exact ⟨congrArg (a :: ·) ih₁, congrArg (b :: ·) ih₂⟩

theorem wordProdFst_wordProdZip {m k : ℕ} {w₁ : Word m} {w₂ : Word k}
    (h : w₁.length = w₂.length) : wordProdFst (wordProdZip w₁ w₂) = w₁ :=
  Word.ext (list_zipWith_fst_snd_of_length_eq h).1

theorem wordProdSnd_wordProdZip {m k : ℕ} {w₁ : Word m} {w₂ : Word k}
    (h : w₁.length = w₂.length) : wordProdSnd (wordProdZip w₁ w₂) = w₂ :=
  Word.ext (list_zipWith_fst_snd_of_length_eq h).2

/-- Bijection between `wordsOfLength (m * k) n` and `wordsOfLength m n × wordsOfLength k n`. -/
def wordsOfLengthProdEquiv (m k n : ℕ) :
    wordsOfLength (m * k) n ≃ wordsOfLength m n × wordsOfLength k n where
  toFun w := (⟨wordProdFst w.1, mem_wordsOfLength.mpr (by simp [mem_wordsOfLength.mp w.2])⟩,
    ⟨wordProdSnd w.1, mem_wordsOfLength.mpr (by simp [mem_wordsOfLength.mp w.2])⟩)
  invFun p := ⟨wordProdZip p.1.1 p.2.1, mem_wordsOfLength.mpr
    (by simp [mem_wordsOfLength.mp p.1.2, mem_wordsOfLength.mp p.2.2])⟩
  left_inv w := Subtype.ext (wordProdZip_wordProdFst_wordProdSnd w.1)
  right_inv p := by
    have hlen : p.1.1.length = p.2.1.length :=
      (mem_wordsOfLength.mp p.1.2).trans (mem_wordsOfLength.mp p.2.2).symm
    exact Prod.ext (Subtype.ext (wordProdFst_wordProdZip hlen))
      (Subtype.ext (wordProdSnd_wordProdZip hlen))

private lemma semigroupAct_prodSemigroupGen {m k : ℕ} {X₁ X₂ : Type*}
    (f₁ : Fin m → X₁ → X₁) (f₂ : Fin k → X₂ → X₂) (w : Word (m * k)) (x : X₁ × X₂) :
    semigroupAct (prodSemigroupGen f₁ f₂) w x =
      (semigroupAct f₁ (wordProdFst w) x.1, semigroupAct f₂ (wordProdSnd w) x.2) := by
  change w.toList.foldr (prodSemigroupGen f₁ f₂) x =
    ((w.toList.map fun p ↦ (finProdFinEquiv.symm p).1).foldr f₁ x.1,
     (w.toList.map fun p ↦ (finProdFinEquiv.symm p).2).foldr f₂ x.2)
  induction w.toList with
  | nil => rfl
  | cons p l ih => simp [ih]

private lemma wordProdFst_suffixAt {m k : ℕ} (w : Word (m * k)) (i : Fin w.length) :
    (wordProdFst w).suffixAt ⟨i.val, by simp [i.isLt]⟩ = wordProdFst (w.suffixAt i) := by
  apply Word.ext
  change (w.toList.map fun p ↦ (finProdFinEquiv.symm p).1).drop
      ((w.toList.map fun p ↦ (finProdFinEquiv.symm p).1).length - (i.val + 1)) =
    (w.toList.drop (w.length - (i.val + 1))).map fun p ↦ (finProdFinEquiv.symm p).1
  rw [List.length_map, List.map_drop]; rfl

private lemma wordProdSnd_suffixAt {m k : ℕ} (w : Word (m * k)) (i : Fin w.length) :
    (wordProdSnd w).suffixAt ⟨i.val, by simp [i.isLt]⟩ = wordProdSnd (w.suffixAt i) := by
  apply Word.ext
  change (w.toList.map fun p ↦ (finProdFinEquiv.symm p).2).drop
      ((w.toList.map fun p ↦ (finProdFinEquiv.symm p).2).length - (i.val + 1)) =
    (w.toList.drop (w.length - (i.val + 1))).map fun p ↦ (finProdFinEquiv.symm p).2
  rw [List.length_map, List.map_drop]; rfl

private lemma wordBirkhoffSum_prod {m k : ℕ} {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (f₁ : Fin m → X₁ → X₁) (f₂ : Fin k → X₂ → X₂)
    (φ₁ : C(X₁, ℝ)) (φ₂ : C(X₂, ℝ)) (w : Word (m * k)) (x : X₁ × X₂) :
    wordBirkhoffSum (prodSemigroupGen f₁ f₂) (prodPotential φ₁ φ₂) w x =
      wordBirkhoffSum f₁ φ₁ (wordProdFst w) x.1 + wordBirkhoffSum f₂ φ₂ (wordProdSnd w) x.2 := by
  rw [wordBirkhoffSum_eq_sum_suffixAt, wordBirkhoffSum_eq_sum_suffixAt,
    wordBirkhoffSum_eq_sum_suffixAt]
  let e₁ : Fin w.length ≃ Fin (wordProdFst w).length :=
    (Fin.castOrderIso (length_wordProdFst w).symm).toEquiv
  let e₂ : Fin w.length ≃ Fin (wordProdSnd w).length :=
    (Fin.castOrderIso (length_wordProdSnd w).symm).toEquiv
  rw [← Equiv.sum_comp e₁ _, ← Equiv.sum_comp e₂ _, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (wordProdFst w).suffixAt (e₁ i) = wordProdFst (w.suffixAt i) := wordProdFst_suffixAt w i
  have h2 : (wordProdSnd w).suffixAt (e₂ i) = wordProdSnd (w.suffixAt i) := wordProdSnd_suffixAt w i
  rw [h1, h2, semigroupAct_prodSemigroupGen, prodPotential_apply]

private lemma card_suffixes_le_prod_of_coord {m k : ℕ} {X₁ X₂ : Type*} [PseudoMetricSpace X₁]
    [PseudoMetricSpace X₂] {f₁ : Fin m → X₁ → X₁} {f₂ : Fin k → X₂ → X₂} (w : Word (m * k))
    {p : ℕ} (u : Word p) (hu : u.length = w.length) (ε : ℝ) (x y : X₁ × X₂)
    (P : Word p → Prop) [DecidablePred P]
    (hP : ∀ i : Fin w.length, P (u.suffixAt ⟨i.val, by omega⟩) →
      ε ≤ dist (semigroupAct (prodSemigroupGen f₁ f₂) (w.suffixAt i) x)
        (semigroupAct (prodSemigroupGen f₁ f₂) (w.suffixAt i) y)) :
    (u.suffixes.filter P).card ≤
      (w.suffixes.filter (fun w' ↦
        ε ≤ dist (semigroupAct (prodSemigroupGen f₁ f₂) w' x)
          (semigroupAct (prodSemigroupGen f₁ f₂) w' y))).card := by
  classical
  rw [card_suffixes_filter_eq'' u P (fun i : Fin u.length ↦ P (u.suffixAt i)) (fun _ ↦ Iff.rfl),
    card_suffixes_filter_eq'' w _ (fun i : Fin w.length ↦
      ε ≤ dist (semigroupAct (prodSemigroupGen f₁ f₂) (w.suffixAt i) x)
        (semigroupAct (prodSemigroupGen f₁ f₂) (w.suffixAt i) y)) (fun _ ↦ Iff.rfl)]
  let e : Fin w.length ≃ Fin u.length := (Fin.castOrderIso hu.symm).toEquiv
  have hcard : (Finset.univ.filter (fun i : Fin u.length ↦ P (u.suffixAt i))).card =
      (Finset.univ.filter (fun i : Fin w.length ↦ P (u.suffixAt (e i)))).card :=
    Finset.card_bij (fun i _ ↦ e.symm i)
      (fun _ hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun i hi ↦ ⟨e i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, by simp⟩)
  rw [hcard]; exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP i (Finset.mem_filter.mp hi).2⟩

/-- The Cartesian product `E₁ ×ˢ E₂` of a `(wordProdFst w, ε, r)`-separated set and a
`(wordProdSnd w, ε, r)`-separated set is `(w, ε, r)`-separated for `prodSemigroupGen f₁ f₂`. -/
theorem isWordRSeparated_prod {m k : ℕ} {X₁ X₂ : Type*} [PseudoMetricSpace X₁]
    [PseudoMetricSpace X₂] {f₁ : Fin m → X₁ → X₁} {f₂ : Fin k → X₂ → X₂} {w : Word (m * k)}
    {ε r : ℝ} {E₁ : Set X₁} {E₂ : Set X₂}
    (hE₁ : IsWordRSeparated f₁ (wordProdFst w) ε r E₁)
    (hE₂ : IsWordRSeparated f₂ (wordProdSnd w) ε r E₂) :
    IsWordRSeparated (prodSemigroupGen f₁ f₂) w ε r (E₁ ×ˢ E₂) := by
  classical
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ hne
  rw [lt_div_iff₀ (Nat.cast_pos.mpr w.length_pos)]
  simp only [ne_eq, Prod.mk.injEq, not_and_or] at hne
  rcases hne with hx₁y₁ | hx₂y₂
  · have h1 := (isWordRSeparated_iff_mul.mp hE₁) x₁ hx₁ y₁ hy₁ hx₁y₁; rw [length_wordProdFst] at h1
    refine h1.trans_le (Nat.cast_le.mpr (card_suffixes_le_prod_of_coord w (wordProdFst w)
      (length_wordProdFst w) ε (x₁, x₂) (y₁, y₂) _ fun i hi ↦ ?_))
    rw [wordProdFst_suffixAt w i] at hi
    rw [semigroupAct_prodSemigroupGen, semigroupAct_prodSemigroupGen, Prod.dist_eq]
    exact hi.trans (le_max_left _ _)
  · have h2 := (isWordRSeparated_iff_mul.mp hE₂) x₂ hx₂ y₂ hy₂ hx₂y₂; rw [length_wordProdSnd] at h2
    refine h2.trans_le (Nat.cast_le.mpr (card_suffixes_le_prod_of_coord w (wordProdSnd w)
      (length_wordProdSnd w) ε (x₁, x₂) (y₁, y₂) _ fun i hi ↦ ?_))
    rw [wordProdSnd_suffixAt w i] at hi
    rw [semigroupAct_prodSemigroupGen, semigroupAct_prodSemigroupGen, Prod.dist_eq]
    exact hi.trans (le_max_right _ _)

/-- Supermultiplicativity of averaged separated partition sums for product actions:
`Q_n^s(f₁, φ₁, ε, r) * Q_n^s(f₂, φ₂, ε, r) ≤ Q_n^s(f₁ × f₂, φ₁ × φ₂, ε, r)`. -/
theorem semigroupRSepPartitionSum_prod_ge {m k : ℕ} {X₁ X₂ : Type*} [PseudoMetricSpace X₁]
    [PseudoMetricSpace X₂] (f₁ : Fin m → X₁ → X₁) (f₂ : Fin k → X₂ → X₂)
    (φ₁ : C(X₁, ℝ)) (φ₂ : C(X₂, ℝ)) (n : ℕ) (ε r : ℝ) :
    semigroupRSepPartitionSum f₁ φ₁ n ε r * semigroupRSepPartitionSum f₂ φ₂ n ε r ≤
      semigroupRSepPartitionSum (prodSemigroupGen f₁ f₂) (prodPotential φ₁ φ₂) n ε r := by
  have hword : ∀ w : Word (m * k),
      wordRSepPartitionSum f₁ φ₁ (wordProdFst w) ε r *
        wordRSepPartitionSum f₂ φ₂ (wordProdSnd w) ε r ≤
      wordRSepPartitionSum (prodSemigroupGen f₁ f₂) (prodPotential φ₁ φ₂) w ε r := fun w ↦ by
    rw [wordRSepPartitionSum_def, wordRSepPartitionSum_def, ENNReal.iSup_mul]
    refine iSup_le fun E₁ ↦ ?_; rw [ENNReal.iSup_mul]; refine iSup_le fun hE₁ ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun E₂ ↦ ?_; rw [ENNReal.mul_iSup]
    refine iSup_le fun hE₂ ↦ ?_
    refine (tsum_le_wordRSepPartitionSum (prodPotential φ₁ φ₂ : X₁ × X₂ → ℝ)
      (isWordRSeparated_prod hE₁ hE₂)).trans' ?_
    let e : E₁ × E₂ ≃ (E₁ ×ˢ E₂ : Set (X₁ × X₂)) :=
      { toFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        invFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_right
      (f := fun x₁ : E₁ ↦ ENNReal.ofReal (Real.exp (wordBirkhoffSum f₁ φ₁ (wordProdFst w) x₁.1)))]
    refine tsum_le_tsum fun x₁ ↦ ?_; rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x₂ ↦ ?_; dsimp [e]
    rw [wordBirkhoffSum_prod, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [semigroupRSepPartitionSum_def, semigroupRSepPartitionSum_def, semigroupRSepPartitionSum_def]
  let c₁ : ℝ≥0∞ := ((m : ℝ≥0∞) ^ n)⁻¹; let c₂ : ℝ≥0∞ := ((k : ℝ≥0∞) ^ n)⁻¹
  let c₁₂ : ℝ≥0∞ := (((m * k : ℕ) : ℝ≥0∞) ^ n)⁻¹
  have hc : c₁ * c₂ = c₁₂ := by
    dsimp [c₁, c₂, c₁₂]; rw [Nat.cast_mul, mul_pow, ENNReal.mul_inv
      (.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)))
      (.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)))]
  have hsum_eq :
      (∑ w₁ ∈ wordsOfLength m n, wordRSepPartitionSum f₁ φ₁ w₁ ε r) *
        (∑ w₂ ∈ wordsOfLength k n, wordRSepPartitionSum f₂ φ₂ w₂ ε r) =
      ∑ w ∈ wordsOfLength (m * k) n,
        wordRSepPartitionSum f₁ φ₁ (wordProdFst w) ε r *
          wordRSepPartitionSum f₂ φ₂ (wordProdSnd w) ε r := by
    rw [Finset.sum_mul_sum, ← Finset.sum_coe_sort (wordsOfLength m n)]
    have hinner :
        (∑ w₁ : wordsOfLength m n, ∑ w₂ ∈ wordsOfLength k n,
            wordRSepPartitionSum f₁ φ₁ w₁.1 ε r * wordRSepPartitionSum f₂ φ₂ w₂ ε r) =
        ∑ p : wordsOfLength m n × wordsOfLength k n,
          wordRSepPartitionSum f₁ φ₁ p.1.1 ε r * wordRSepPartitionSum f₂ φ₂ p.2.1 ε r := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun w₁ _ ↦
        (Finset.sum_coe_sort (wordsOfLength k n) (fun w₂ ↦
          wordRSepPartitionSum f₁ φ₁ w₁.1 ε r * wordRSepPartitionSum f₂ φ₂ w₂ ε r)).symm
    rw [hinner, ← Finset.sum_coe_sort (wordsOfLength (m * k) n)]
    exact (Equiv.sum_comp (wordsOfLengthProdEquiv m k n)
      (fun p : wordsOfLength m n × wordsOfLength k n ↦
        wordRSepPartitionSum f₁ φ₁ p.1.1 ε r * wordRSepPartitionSum f₂ φ₂ p.2.1 ε r)).symm
  calc (c₁ * ∑ w₁ ∈ wordsOfLength m n, wordRSepPartitionSum f₁ φ₁ w₁ ε r) *
          (c₂ * ∑ w₂ ∈ wordsOfLength k n, wordRSepPartitionSum f₂ φ₂ w₂ ε r)
      = (c₁ * c₂) * ((∑ w₁ ∈ wordsOfLength m n, wordRSepPartitionSum f₁ φ₁ w₁ ε r) *
          (∑ w₂ ∈ wordsOfLength k n, wordRSepPartitionSum f₂ φ₂ w₂ ε r)) := by ring
    _ = c₁₂ * ∑ w ∈ wordsOfLength (m * k) n,
          wordRSepPartitionSum f₁ φ₁ (wordProdFst w) ε r *
            wordRSepPartitionSum f₂ φ₂ (wordProdSnd w) ε r := by rw [hc, hsum_eq]
    _ ≤ c₁₂ * ∑ w ∈ wordsOfLength (m * k) n,
          wordRSepPartitionSum (prodSemigroupGen f₁ f₂) (prodPotential φ₁ φ₂) w ε r :=
        mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ hword w) c₁₂

private lemma prod_eps_superadd_bound {m k : ℕ} {X₁ X₂ : Type*} [MetricSpace X₁]
    [MetricSpace X₂] (f₁ : Fin m → X₁ → X₁) (f₂ : Fin k → X₂ → X₂)
    (φ₁ : C(X₁, ℝ)) (φ₂ : C(X₂, ℝ)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    expGrowthSup (fun n ↦
        semigroupRSepPartitionSum f₁ φ₁ n ε r * semigroupRSepPartitionSum f₂ φ₂ n ε r) ≤
      semigroupRSepPressure (prodSemigroupGen f₁ f₂) (prodPotential φ₁ φ₂) r :=
  (expGrowthSup_monotone fun n ↦ semigroupRSepPartitionSum_prod_ge f₁ f₂ φ₁ φ₂ n ε r).trans
    (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦
      semigroupRSepPressureEps (prodSemigroupGen f₁ f₂) (prodPotential φ₁ φ₂) ε' r) ε hε)

/-- **Theorem 3.5**: Superadditivity of separated $r$-pressure under products when one factor's
separated $r$-pressure equals its lower (`liminf`) separated $r$-pressure:
`P_r^s(f₁, φ₁) + P_r^s(f₂, φ₂) ≤ P_r^s(f₁ × f₂, φ₁ × φ₂)`. -/
theorem semigroupRSepPressure_prod_ge {m k : ℕ} {X₁ X₂ : Type*} [MetricSpace X₁]
    [MetricSpace X₂] (f₁ : Fin m → X₁ → X₁) (f₂ : Fin k → X₂ → X₂)
    (φ₁ : C(X₁, ℝ)) (φ₂ : C(X₂, ℝ)) (r : ℝ)
    (hlim : semigroupRSepPressureInf f₁ φ₁ r = semigroupRSepPressure f₁ φ₁ r ∨
      semigroupRSepPressureInf f₂ φ₂ r = semigroupRSepPressure f₂ φ₂ r) :
    semigroupRSepPressure f₁ φ₁ r + semigroupRSepPressure f₂ φ₂ r ≤
      semigroupRSepPressure (prodSemigroupGen f₁ f₂) (prodPotential φ₁ φ₂) r := by
  rcases hlim with h₁ | h₂
  · rw [← h₁, semigroupRSepPressureInf_def, semigroupRSepPressure_def]
    refine ereal_biSup_add_biSup_le _ _ _ fun ε₁ hε₁ ε₂ hε₂ ↦ ?_
    exact ((add_le_add (expGrowthInf_monotone fun n ↦
        semigroupRSepPartitionSum_antitone_eps f₁ φ₁ n r (min_le_left _ _))
      (semigroupRSepPressureEps_antitone_eps f₂ φ₂ r (min_le_right _ _))).trans
      le_expGrowthSup_mul').trans (prod_eps_superadd_bound f₁ f₂ φ₁ φ₂ r (lt_min hε₁ hε₂))
  · rw [← h₂, semigroupRSepPressure_def, semigroupRSepPressureInf_def]
    refine ereal_biSup_add_biSup_le _ _ _ fun ε₁ hε₁ ε₂ hε₂ ↦ ?_
    exact ((add_le_add (semigroupRSepPressureEps_antitone_eps f₁ φ₁ r (min_le_left _ _))
      (expGrowthInf_monotone fun n ↦
        semigroupRSepPartitionSum_antitone_eps f₂ φ₂ n r (min_le_right _ _))).trans
      le_expGrowthSup_mul).trans (prod_eps_superadd_bound f₁ f₂ φ₁ φ₂ r (lt_min hε₁ hε₂))

end Theorem35

end Papers.arxiv_2012_15457
