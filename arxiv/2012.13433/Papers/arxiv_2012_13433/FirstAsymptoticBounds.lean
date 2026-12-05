module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaksei Semchankau, Dmitry Shabanov, Ilya
   Shkredov, "Number of $A+B\ne C$ solutions in abelian groups and application to counting
   independent sets in hypergraphs", arXiv:2012.13433, https://arxiv.org/abs/2012.13433.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13433.FirstAsymptotic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# First Asymptotic Bounds for Sum-Avoiding Triples in Prime and General Abelian Groups

Formalization of Theorems 5 and 7 of `arXiv:2012.13433` (Sections 2 and 3), establishing the
first-order exponential error bound $3 \cdot 4^{|G|} + O((4 - c_*)^{|G|})$ for the number of
sum-avoiding subset triples $(A, B, C)$ ($a + b \ne c$ for all $a \in A, b \in B, c \in C$) in
arbitrary finite abelian groups $G$ and prime-order cyclic groups $\mathbb{Z}/p\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2012_13433.exists_const_sumAvoidingTripleCount_sub_le`
- `Papers.arxiv_2012_13433.exists_const_sumAvoidingTripleCount_zmod_prime_sub_le`

## Source correspondence

- `main.tex` (`arXiv:2012.13433`):
  - Section 2, Theorem 5 (`\label{t:A+B=C}`, line 323, eq. `\eqref{f:A+B=C}`):
    `exists_const_sumAvoidingTripleCount_zmod_prime_sub_le`.
  - Section 3, Theorem 7 (`\label{t:A+B=C,N}`, line 464, eq. `\eqref{f:A+B=C,N}`):
    `exists_const_sumAvoidingTripleCount_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2012_13433

section FirstAsymptotics

private lemma nat_pow_mul_rpow_le_const {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, (n : ℝ) ^ k * ρ ^ n ≤ M := by
  set k' := max 1 k
  have hk'1 : 1 ≤ k' := le_max_left 1 k
  have hk'pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ : ℝ := ρ⁻¹ - 1
  have hδ : 0 < δ := sub_pos.mpr (one_lt_inv₀ hρ0 |>.mpr hρ1)
  have hq_bound : ∀ q : ℕ, ((q : ℝ) + 1) * ρ ^ q ≤ 1 / δ + 1 := by
    intro q
    have hbern : 1 + (q : ℝ) * δ ≤ (1 + δ) ^ q := one_add_mul_le_pow (by linarith) q
    have h1δ : 1 + δ = ρ⁻¹ := by dsimp [δ]; ring
    rw [h1δ, inv_pow] at hbern
    have hρq : 0 < ρ ^ q := pow_pos hρ0 q
    have hmul : (1 + (q : ℝ) * δ) * ρ ^ q ≤ 1 := by
      calc (1 + (q : ℝ) * δ) * ρ ^ q ≤ (ρ ^ q)⁻¹ * ρ ^ q :=
            mul_le_mul_of_nonneg_right hbern hρq.le
        _ = 1 := inv_mul_cancel₀ hρq.ne'
    have hqρ : (q : ℝ) * ρ ^ q ≤ 1 / δ := by
      rw [le_div_iff₀ hδ]; nlinarith
    have hρle1 : ρ ^ q ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    linarith
  set M : ℝ := ((k' : ℝ) * (1 / δ + 1)) ^ k'
  refine ⟨M, by positivity, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero, pow_zero, mul_one]
      simp only [M, k', max_eq_left (Nat.zero_le 1), Nat.cast_one, one_mul, pow_one]
      linarith [one_div_pos.mpr hδ]
    · simp only [Nat.cast_zero, zero_pow hk0, zero_mul]; exact (by positivity : (0 : ℝ) ≤ M)
  set q := n / k'
  have hn_lt : n < k' * (q + 1) := Nat.lt_mul_div_succ n (by omega)
  have hkq_le : k' * q ≤ n := Nat.mul_div_le n k'
  have hn_le_r : (n : ℝ) ≤ (k' : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hn_lt.le
  have hρ_le : ρ ^ n ≤ (ρ ^ q) ^ k' := by
    rw [← pow_mul, mul_comm q k']
    exact pow_le_pow_of_le_one hρ0.le hρ1.le hkq_le
  have hnk_le : (n : ℝ) ^ k ≤ (n : ℝ) ^ k' :=
    pow_le_pow_right₀ (by exact_mod_cast hn) (le_max_right 1 k)
  calc (n : ℝ) ^ k * ρ ^ n
      ≤ (n : ℝ) ^ k' * (ρ ^ q) ^ k' :=
        mul_le_mul hnk_le hρ_le (pow_nonneg hρ0.le _) (by positivity)
    _ ≤ ((k' : ℝ) * ((q : ℝ) + 1)) ^ k' * (ρ ^ q) ^ k' :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_r k') (by positivity)
    _ = ((k' : ℝ) * (((q : ℝ) + 1) * ρ ^ q)) ^ k' := by rw [← mul_pow]; ring
    _ ≤ ((k' : ℝ) * (1 / δ + 1)) ^ k' :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hq_bound q) hk'pos.le) k'

private lemma sum_choose_le_rpow_base {m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {E : ℕ} (hE : (E : ℝ) ≤ r * (m : ℝ)) :
    (∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ)) ≤ (Real.exp 1 / r) ^ (r * (m : ℝ)) := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpow_le : ∀ j ∈ Finset.range (E + 1), r ^ (r * (m : ℝ)) ≤ r ^ j := by
    intro j hj
    have hj_le : (j : ℝ) ≤ r * (m : ℝ) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hE
    rw [← Real.rpow_natCast r j]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hj_le
  have hEm : E ≤ m := by
    have : (E : ℝ) ≤ 1 * (m : ℝ) := hE.trans (mul_le_mul_of_nonneg_right hr1.le hm_nonneg)
    have : (E : ℝ) ≤ (m : ℝ) := by linarith
    exact Nat.cast_le.mp this
  have hsum_le : r ^ (r * (m : ℝ)) * ∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ) ≤
      Real.exp (r * (m : ℝ)) := by
    calc r ^ (r * (m : ℝ)) * ∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ)
        = ∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ) * r ^ (r * (m : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ) * r ^ j :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hpow_le j hj) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * r ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.add_le_add_right hEm 1)) (fun _ _ _ ↦ by positivity)
      _ = (r + 1) ^ m := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [one_pow, mul_one, mul_comm]
      _ ≤ (Real.exp r) ^ m := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) m
      _ = Real.exp ((m : ℝ) * r) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (r * (m : ℝ)) := by ring_nf
  have hr_pos : 0 < r ^ (r * (m : ℝ)) := Real.rpow_pos_of_pos hr0 _
  calc (∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ))
      ≤ Real.exp (r * (m : ℝ)) / r ^ (r * (m : ℝ)) := (le_div_iff₀' hr_pos).mpr hsum_le
    _ = ((Real.exp 1) ^ (r * (m : ℝ))) / r ^ (r * (m : ℝ)) := by
        rw [← Real.exp_mul, one_mul]
    _ = (Real.exp 1 / r) ^ (r * (m : ℝ)) :=
        (Real.div_rpow (Real.exp_pos 1).le hr0.le _).symm

private lemma card_finset_card_le_bound {α : Type*} [Fintype α] (D : ℕ) :
    #((Finset.univ : Finset (Finset α)).filter fun S ↦ #S ≤ D) ≤
      (D + 1) * (Fintype.card α + 1) ^ D := by
  classical
  set M := Fintype.card α
  have hsub : (Finset.univ : Finset (Finset α)).filter (fun S ↦ #S ≤ D) ⊆
      (Finset.range (D + 1)).biUnion (fun k ↦ (Finset.univ : Finset α).powersetCard k) := by
    intro S hS
    rw [Finset.mem_biUnion]
    exact ⟨#S, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  calc #((Finset.univ : Finset (Finset α)).filter fun S ↦ #S ≤ D)
      ≤ #((Finset.range (D + 1)).biUnion (fun k ↦ (Finset.univ : Finset α).powersetCard k)) :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (D + 1), #((Finset.univ : Finset α).powersetCard k) :=
        Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (D + 1), M.choose k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.card_powersetCard, Finset.card_univ]
    _ ≤ ∑ _k ∈ Finset.range (D + 1), (M + 1) ^ D := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc M.choose k ≤ M ^ k := Nat.choose_le_pow M k
          _ ≤ (M + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ M) k
          _ ≤ (M + 1) ^ D := Nat.pow_le_pow_right (by omega) hkD
    _ = (D + 1) * (M + 1) ^ D := by
        simp [Finset.sum_const, Finset.card_range]

private lemma discreteConv_indicator_eq_addConvolution
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (x : G) :
    AddChar.discreteConv (fun y : G ↦ if y ∈ A then (1 : ℂ) else 0)
      (fun y : G ↦ if y ∈ B then (1 : ℂ) else 0) x = (A.addConvolution B x : ℂ) := by
  rw [AddChar.discreteConv_apply, ← Finset.card_add_eq]
  have hsum : ∑ y : G, (if y ∈ A then (1 : ℂ) else 0) * (if x - y ∈ B then (1 : ℂ) else 0) =
      (#{y : G | y ∈ A ∧ x - y ∈ B} : ℂ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hyA : y ∈ A <;> by_cases hyB : x - y ∈ B <;> simp [hyA, hyB]
  rw [hsum]
  congr 1
  refine Finset.card_bij (fun y _ ↦ (y, x - y)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_filter, Finset.mem_product, hy, and_self, add_sub_cancel]
  · intro y₁ _ y₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    refine ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hab.1.1, true_and]
      have hb : x - a = b := by rw [← hab.2]; abel_nf
      rw [hb]; exact hab.1.2
    · ext <;> [rfl; (dsimp; rw [← hab.2]; abel_nf)]

private lemma popularSumset_comm {G : Type*} [AddCommGroup G] [Fintype G]
    (X Y : Finset G) (δ : ℝ) :
    popularSumset X Y δ = popularSumset Y X δ := by
  classical
  ext z
  simp only [mem_popularSumset_iff]
  have hconv : X.addConvolution Y z = Y.addConvolution X z := by
    simp only [← Finset.card_add_eq]
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm]; exact hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · rintro ⟨b, a⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(a, b), ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm]; exact hp.2⟩, rfl⟩
  rw [hconv]

private lemma card_popularSumset_ge_sub {G : Type*} [AddCommGroup G] [Fintype G]
    (X Y : Finset G) {δ : ℝ} (hδ : 0 ≤ δ) :
    (#X : ℝ) * (#Y : ℝ) ≤
      (#(popularSumset X Y δ) : ℝ) * (#X : ℝ) +
        (Fintype.card G : ℝ) * (δ * (Fintype.card G : ℝ)) := by
  classical
  set N := Fintype.card G
  have hsum_conv : ∑ x : G, (X.addConvolution Y x : ℝ) = (#X : ℝ) * (#Y : ℝ) := by
    exact_mod_cast Finset.sum_addConvolution_eq_mul X Y
  have hsplit : ∑ x : G, (X.addConvolution Y x : ℝ) =
      ∑ x ∈ popularSumset X Y δ, (X.addConvolution Y x : ℝ) +
        ∑ x ∈ Finset.univ \ popularSumset X Y δ, (X.addConvolution Y x : ℝ) :=
    (Finset.sum_sdiff (Finset.subset_univ _)).symm.trans (add_comm _ _)
  have h1 : ∑ x ∈ popularSumset X Y δ, (X.addConvolution Y x : ℝ) ≤
      (#(popularSumset X Y δ) : ℝ) * (#X : ℝ) := by
    calc ∑ x ∈ popularSumset X Y δ, (X.addConvolution Y x : ℝ)
        ≤ ∑ _x ∈ popularSumset X Y δ, (#X : ℝ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hle : X.addConvolution Y x ≤ #X := by
            rw [← Finset.card_add_eq]
            have hsub : (X ×ˢ Y).filter (fun p ↦ p.1 + p.2 = x) ⊆
                X.image (fun a ↦ (a, x - a)) := by
              rintro ⟨a, b⟩ hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
              refine ⟨a, hp.1.1, Prod.ext rfl ?_⟩
              rw [← hp.2]; abel_nf
            exact (Finset.card_le_card hsub).trans Finset.card_image_le
          exact_mod_cast hle
      _ = (#(popularSumset X Y δ) : ℝ) * (#X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ x ∈ Finset.univ \ popularSumset X Y δ, (X.addConvolution Y x : ℝ) ≤
      (N : ℝ) * (δ * (N : ℝ)) := by
    calc ∑ x ∈ Finset.univ \ popularSumset X Y δ, (X.addConvolution Y x : ℝ)
        ≤ ∑ _x ∈ Finset.univ \ popularSumset X Y δ, δ * (N : ℝ) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hnot : x ∉ popularSumset X Y δ := (Finset.mem_sdiff.mp hx).2
          exact le_of_not_ge (mt mem_popularSumset_iff.mpr hnot)
      _ = (#(Finset.univ \ popularSumset X Y δ) : ℝ) * (δ * (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (δ * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_univ _) (mul_nonneg hδ (Nat.cast_nonneg N))
  linarith

private lemma exists_sdiff_disjoint_popular_neg
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hN : 0 < Fintype.card G) {X Y Z : Finset G}
    {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    (hdisj : Disjoint Z (popularSumset X Y η)) :
    ∃ X' : Finset G, X' ⊆ X ∧ (#X' : ℝ) ≤ (1 / T) * (Fintype.card G : ℝ) ∧
      Disjoint (popularSumset Z (-Y) (η * T)) (X \ X') := by
  set N := Fintype.card G
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let X' := X.filter fun x ↦ x ∈ popularSumset Z (-Y) (η * T)
  refine ⟨X', Finset.filter_subset _ _, ?_, ?_⟩
  · let Tri := (X ×ˢ (Y ×ˢ Z)).filter fun t ↦ t.1 + t.2.1 = t.2.2
    have hsum_left : ∑ x ∈ X, Z.addConvolution (-Y) x = #Tri := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun t ↦ t.1) (t := X)
        (fun t ht ↦ (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Finset.card_add_eq]
      refine Finset.card_bij (fun p _ ↦ (x, (-p.2, p.1))) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_neg] at hp
        obtain ⟨⟨hp1, y, hy, hy_eq⟩, hsum⟩ := hp
        have hy_neg : -p.2 ∈ Y := by simpa [← hy_eq] using hy
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        refine ⟨⟨⟨hx, hy_neg, hp1⟩, ?_⟩, rfl⟩
        rw [← hy_eq] at hsum ⊢
        simp only [neg_neg] at hsum ⊢
        rw [← hsum]
        abel_nf
      · intro p₁ _ p₂ _ h
        have h1 := Prod.mk.inj (Prod.mk.inj h).2
        exact Prod.ext h1.2 (neg_injective h1.1)
      · rintro ⟨x₀, ⟨y, z⟩⟩ ht
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
        rcases ht with ⟨⟨⟨hxX, hyY, hzZ⟩, hsum⟩, rfl⟩
        refine ⟨(z, -y), ?_, by simp⟩
        dsimp only
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_neg]
        exact ⟨⟨hzZ, ⟨y, hyY, rfl⟩⟩,
          by dsimp only at hsum ⊢
             rw [← hsum]
             abel⟩
    have hsum_right : ∑ z ∈ Z, X.addConvolution Y z = #Tri := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun t ↦ t.2.2) (t := Z)
        (fun t ht ↦
          (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2)]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [← Finset.card_add_eq]
      refine Finset.card_bij (fun p _ ↦ (p.1, (p.2, z))) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨⟨hp.1.1, hp.1.2, hz⟩, hp.2⟩, rfl⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
      · rintro ⟨x, ⟨y, z₀⟩⟩ ht
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
        rcases ht with ⟨⟨⟨hxX, hyY, hzZ⟩, hsum⟩, rfl⟩
        refine ⟨(x, y), ?_, by simp⟩
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hxX, hyY⟩, hsum⟩
    have hlb : (#X' : ℝ) * (η * T * (N : ℝ)) ≤ ∑ x ∈ X, (Z.addConvolution (-Y) x : ℝ) := by
      calc (#X' : ℝ) * (η * T * (N : ℝ))
          = ∑ _x ∈ X', (η * T * (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X', (Z.addConvolution (-Y) x : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ mem_popularSumset_iff.mp (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x ∈ X, (Z.addConvolution (-Y) x : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ Nat.cast_nonneg _)
    have hub : ∑ z ∈ Z, (X.addConvolution Y z : ℝ) ≤ (N : ℝ) * (η * (N : ℝ)) := by
      calc ∑ z ∈ Z, (X.addConvolution Y z : ℝ)
          ≤ ∑ _z ∈ Z, (η * (N : ℝ)) := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            have hnot : z ∉ popularSumset X Y η := Finset.disjoint_left.mp hdisj hz
            exact le_of_not_ge (mt mem_popularSumset_iff.mpr hnot)
        _ = (#Z : ℝ) * (η * (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (η * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_univ _) (mul_nonneg hη.le hNpos.le)
    have heq_sum : ∑ x ∈ X, (Z.addConvolution (-Y) x : ℝ) =
        ∑ z ∈ Z, (X.addConvolution Y z : ℝ) := by
      exact_mod_cast hsum_left.trans hsum_right.symm
    have hden : 0 < η * T * (N : ℝ) := by positivity
    refine le_of_mul_le_mul_right ?_ hden
    calc (#X' : ℝ) * (η * T * (N : ℝ))
        ≤ (N : ℝ) * (η * (N : ℝ)) := by linarith
      _ = (1 / T) * (N : ℝ) * (η * T * (N : ℝ)) := by field_simp [hT.ne']
  · rw [Finset.disjoint_right]
    intro x hx hpop
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hx).1, hpop⟩)

private lemma exists_bohr_cover_avoiding_popular
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hN16 : 16 ≤ Fintype.card G) {X Y Z : Finset G}
    (hX_ge : (1 / 32 : ℝ) * (Fintype.card G : ℝ) ≤ (#X : ℝ))
    {δ₀ : ℝ} (_hδ₀ : 0 ≤ δ₀)
    (hdisj : Disjoint (popularSumset X Y δ₀) Z) :
    let D_Γ : ℕ := ⌊32 / (1 / 2 ^ 70 : ℝ) ^ 2⌋₊
    let ρ_min : ℝ := ((1 / 2 ^ 30 : ℝ) / 6) / max 1 (D_Γ : ℝ)
    let K_cov : ℕ := ⌊1 / (ρ_min / (4 * Real.pi)) ^ D_Γ⌋₊
    ∃ (Γ : Finset (AddChar G ℂ)) (S : Finset G),
      #Γ ≤ D_Γ ∧ #S ≤ K_cov ∧
      let ρ : ℝ := ((1 / 2 ^ 30 : ℝ) / 6) / max 1 (#Γ : ℝ)
      let W : Finset G := S.biUnion (fun s ↦ s +ᵥ AddChar.bohrFinset Γ ρ)
      (#(Z \ W) : ℝ) ≤ (1 / 4000 : ℝ) * (Fintype.card G : ℝ) ∧
      ∃ Y_exc : Finset G, (#Y_exc : ℝ) ≤ (1 / 4000 : ℝ) * (Fintype.card G : ℝ) ∧
        Disjoint (W \ Y_exc) (popularSumset X Y (δ₀ + 1 / 2 ^ 30)) := by
  intro D_Γ ρ_min K_cov
  set N := Fintype.card G
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ_step : ℝ := 1 / 2 ^ 30
  set ε : ℝ := 1 / 2 ^ 70
  have hδ0 : 0 < δ_step := by norm_num
  have hε0 : 0 < ε := by norm_num
  set Γ : Finset (AddChar G ℂ) := AddChar.largeSpectrum X ε
  have hΓ_le : #Γ ≤ D_Γ := by
    have hspec := AddChar.mul_card_largeSpectrum_le (A := X) hε0.le
    have h1 : ε ^ 2 * ((1 / 32 : ℝ) * (N : ℝ)) * (#Γ : ℝ) ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hX_ge (sq_nonneg ε)) (Nat.cast_nonneg _)).trans hspec
    have h2 : (#Γ : ℝ) ≤ 32 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      nlinarith
    exact Nat.le_floor h2
  let indX : G → ℂ := fun x ↦ if x ∈ X then 1 else 0
  let indY : G → ℂ := fun x ↦ if x ∈ Y then 1 else 0
  have hdftX_norm : ∀ χ : AddChar G ℂ, ‖AddChar.dft indX χ‖ = ‖χ.charSum X‖ := by
    intro χ
    rw [dft_eq_sum_mul_conj, AddChar.charSum_def]
    have hsum : ∑ x : G, indX x * star (χ x) = star (∑ x ∈ X, χ x) := by
      rw [star_sum, ← Finset.sum_subset (Finset.subset_univ X) (fun x _ hx ↦ by simp [indX, hx])]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [indX, hx]
    rw [hsum, norm_star]
  have hdftX_sq : ∑ χ : AddChar G ℂ, ‖AddChar.dft indX χ‖ ^ 2 = (N : ℝ) * (#X : ℝ) := by
    have h := AddChar.sum_norm_dft_sq_eq indX
    have hsum : ∑ x : G, ‖indX x‖ ^ 2 = (#X : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ X) (fun x _ hx ↦ by simp [indX, hx])]
      have h1 : ∑ x ∈ X, ‖indX x‖ ^ 2 = ∑ _x ∈ X, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [indX, hx]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum] at h; dsimp [N]; exact h
  have hdftY_sq : ∑ χ : AddChar G ℂ, ‖AddChar.dft indY χ‖ ^ 2 = (N : ℝ) * (#Y : ℝ) := by
    have h := AddChar.sum_norm_dft_sq_eq indY
    have hsum : ∑ x : G, ‖indY x‖ ^ 2 = (#Y : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ Y) (fun x _ hx ↦ by simp [indY, hx])]
      have h1 : ∑ x ∈ Y, ‖indY x‖ ^ 2 = ∑ _x ∈ Y, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [indY, hx]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum] at h; dsimp [N]; exact h
  let g : G → ℂ := fun x ↦
    (N : ℂ)⁻¹ * ∑ χ ∈ Γ, AddChar.dft indX χ * AddChar.dft indY χ * χ x
  let tailHat : AddChar G ℂ → ℂ := fun χ ↦
    if χ ∈ Γ then 0 else AddChar.dft indX χ * AddChar.dft indY χ
  have hdiff_eq : ∀ x : G, (X.addConvolution Y x : ℂ) - g x = AddChar.dftInv tailHat x := by
    intro x
    rw [← discreteConv_indicator_eq_addConvolution,
      fourier_inversion_sum (AddChar.discreteConv indX indY) x, AddChar.dftInv_apply]
    simp only [smul_eq_mul, AddChar.dft_discreteConv_apply]
    rw [← Finset.sum_sdiff (Finset.subset_univ Γ), mul_add, add_sub_cancel_right]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ Γ)) fun χ _ hχ ↦ ?_]
    · refine Finset.sum_congr rfl fun χ hχ ↦ ?_
      have hnot : χ ∉ Γ := (Finset.mem_sdiff.mp hχ).2
      simp [tailHat, hnot]
      ring
    · have hmem : χ ∈ Γ := by
        by_contra hnot
        exact hχ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ χ, hnot⟩)
      simp [tailHat, hmem]
  have hl2_err : ∑ x : G, ‖(X.addConvolution Y x : ℂ) - g x‖ ^ 2 ≤ ε ^ 2 * (N : ℝ) ^ 3 := by
    simp_rw [hdiff_eq]
    have hpars := AddChar.sum_norm_dft_sq_eq (AddChar.dftInv tailHat)
    rw [AddChar.dft_dftInv] at hpars
    have hcard_ne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hsum_eq : ∑ x : G, ‖AddChar.dftInv tailHat x‖ ^ 2 =
        (N : ℝ)⁻¹ * ∑ χ : AddChar G ℂ, ‖tailHat χ‖ ^ 2 := by
      dsimp [N]; rw [hpars]; field_simp [hcard_ne]
    rw [hsum_eq]
    have htail_le : ∑ χ : AddChar G ℂ, ‖tailHat χ‖ ^ 2 ≤
        (ε * (#X : ℝ)) ^ 2 * ((N : ℝ) * (#Y : ℝ)) := by
      have hterm : ∀ χ : AddChar G ℂ,
          ‖tailHat χ‖ ^ 2 ≤ (ε * (#X : ℝ)) ^ 2 * ‖AddChar.dft indY χ‖ ^ 2 := by
        intro χ
        by_cases hχ : χ ∈ Γ
        · have h0 : tailHat χ = 0 := ite_eq_left_iff.mpr fun hnot ↦ absurd hχ hnot
          rw [h0, norm_zero, zero_pow (by norm_num)]
          exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
        · simp only [tailHat, hχ, ↓reduceIte, norm_mul]
          rw [mul_pow]
          have hlt : ‖χ.charSum X‖ < ε * (#X : ℝ) := by
            by_contra hge
            exact hχ (AddChar.mem_largeSpectrum_iff.mpr (not_lt.mp hge))
          rw [hdftX_norm]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2) (sq_nonneg _)
      calc ∑ χ : AddChar G ℂ, ‖tailHat χ‖ ^ 2
          ≤ ∑ χ : AddChar G ℂ, (ε * (#X : ℝ)) ^ 2 * ‖AddChar.dft indY χ‖ ^ 2 :=
            Finset.sum_le_sum fun χ _ ↦ hterm χ
        _ = (ε * (#X : ℝ)) ^ 2 * ∑ χ : AddChar G ℂ, ‖AddChar.dft indY χ‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (ε * (#X : ℝ)) ^ 2 * ((N : ℝ) * (#Y : ℝ)) := by rw [hdftY_sq]
    have hXle : (#X : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ X)
    have hYle : (#Y : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ Y)
    calc (N : ℝ)⁻¹ * ∑ χ : AddChar G ℂ, ‖tailHat χ‖ ^ 2
        ≤ (N : ℝ)⁻¹ * ((ε * (#X : ℝ)) ^ 2 * ((N : ℝ) * (#Y : ℝ))) :=
          mul_le_mul_of_nonneg_left htail_le (inv_nonneg.mpr hNpos.le)
      _ = ((N : ℝ)⁻¹ * (N : ℝ)) * (ε ^ 2 * (#X : ℝ) ^ 2 * (#Y : ℝ)) := by ring
      _ = ε ^ 2 * (#X : ℝ) ^ 2 * (#Y : ℝ) := by rw [inv_mul_cancel₀ hcard_ne, one_mul]
      _ ≤ ε ^ 2 * (N : ℝ) ^ 2 * (N : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hXle 2)
            (sq_nonneg _)) hYle (Nat.cast_nonneg _) (by positivity)
      _ = ε ^ 2 * (N : ℝ) ^ 3 := by ring
  let Y_exc : Finset G := Finset.univ.filter fun x : G ↦
    (δ_step / 3) * (N : ℝ) ≤ ‖(X.addConvolution Y x : ℂ) - g x‖
  have hY_card : (#Y_exc : ℝ) ≤ (1 / 4000 : ℝ) * (N : ℝ) := by
    have hmarkov : (#Y_exc : ℝ) * ((δ_step / 3) * (N : ℝ)) ^ 2 ≤
        ∑ x : G, ‖(X.addConvolution Y x : ℂ) - g x‖ ^ 2 := by
      calc (#Y_exc : ℝ) * ((δ_step / 3) * (N : ℝ)) ^ 2
          = ∑ _x ∈ Y_exc, ((δ_step / 3) * (N : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Y_exc, ‖(X.addConvolution Y x : ℂ) - g x‖ ^ 2 :=
            Finset.sum_le_sum fun x hx ↦
              pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hx).2 2
        _ ≤ ∑ x : G, ‖(X.addConvolution Y x : ℂ) - g x‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hden_pos : 0 < ((δ_step / 3) * (N : ℝ)) ^ 2 := by positivity
    have h1 : (#Y_exc : ℝ) ≤ (9 * ε ^ 2 / δ_step ^ 2) * (N : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hden_pos
      calc (#Y_exc : ℝ) * ((δ_step / 3) * (N : ℝ)) ^ 2
          ≤ ∑ x : G, ‖(X.addConvolution Y x : ℂ) - g x‖ ^ 2 := hmarkov
        _ ≤ ε ^ 2 * (N : ℝ) ^ 3 := hl2_err
        _ = (9 * ε ^ 2 / δ_step ^ 2) * (N : ℝ) * ((δ_step / 3) * (N : ℝ)) ^ 2 := by
            dsimp [δ_step, ε]; ring
    have hconst : 9 * ε ^ 2 / δ_step ^ 2 ≤ (1 / 4000 : ℝ) := by dsimp [δ_step, ε]; norm_num
    nlinarith
  set ρ : ℝ := (δ_step / 6) / max 1 (#Γ : ℝ)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_ge : ρ_min ≤ ρ := by
    dsimp [ρ_min, ρ]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (max_le_max_left 1 (Nat.cast_le.mpr hΓ_le))
  have hg_lip : ∀ (x b : G), b ∈ AddChar.bohrFinset Γ ρ →
      ‖g (x + b) - g x‖ ≤ (δ_step / 6) * (N : ℝ) := by
    intro x b hb
    have hdiff : g (x + b) - g x =
        (N : ℂ)⁻¹ * ∑ χ ∈ Γ, AddChar.dft indX χ * AddChar.dft indY χ * χ x * (χ b - 1) := by
      dsimp [g]; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [χ.map_add_eq_mul]; ring
    have hcs : ∑ χ : AddChar G ℂ, ‖AddChar.dft indX χ‖ * ‖AddChar.dft indY χ‖ ≤ (N : ℝ) ^ 2 := by
      have h1 := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (AddChar G ℂ))
        (fun χ ↦ ‖AddChar.dft indX χ‖) (fun χ ↦ ‖AddChar.dft indY χ‖)
      rw [hdftX_sq, hdftY_sq] at h1
      have hXle : (#X : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ X)
      have hYle : (#Y : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ Y)
      have hN2 : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
      have hcs0 : 0 ≤ ∑ χ : AddChar G ℂ, ‖AddChar.dft indX χ‖ * ‖AddChar.dft indY χ‖ :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hsq_le : (∑ χ : AddChar G ℂ, ‖AddChar.dft indX χ‖ * ‖AddChar.dft indY χ‖) ^ 2 ≤
          ((N : ℝ) ^ 2) ^ 2 := by
        calc (∑ χ : AddChar G ℂ, ‖AddChar.dft indX χ‖ * ‖AddChar.dft indY χ‖) ^ 2
            ≤ ((N : ℝ) * (#X : ℝ)) * ((N : ℝ) * (#Y : ℝ)) := h1
          _ ≤ ((N : ℝ) * (N : ℝ)) * ((N : ℝ) * (N : ℝ)) := by gcongr
          _ = ((N : ℝ) ^ 2) ^ 2 := by ring
      nlinarith
    have hρ_le_d6 : ρ ≤ δ_step / 6 := by
      have hmax1 : (1 : ℝ) ≤ max 1 (#Γ : ℝ) := le_max_left 1 _
      have hdiv : (δ_step / 6) / max 1 (#Γ : ℝ) ≤ δ_step / 6 :=
        div_le_self (by positivity) hmax1
      dsimp [ρ]; linarith
    calc ‖g (x + b) - g x‖
        = (N : ℝ)⁻¹ *
            ‖∑ χ ∈ Γ, AddChar.dft indX χ * AddChar.dft indY χ * χ x * (χ b - 1)‖ := by
          rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (N : ℝ)⁻¹ *
            ∑ χ ∈ Γ, ‖AddChar.dft indX χ * AddChar.dft indY χ * χ x * (χ b - 1)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ χ ∈ Γ, ‖AddChar.dft indX χ‖ * ‖AddChar.dft indY χ‖ * ρ := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun χ hχ ↦ ?_) (inv_nonneg.mpr hNpos.le)
          rw [norm_mul, norm_mul, norm_mul, χ.norm_apply, mul_one]
          exact mul_le_mul_of_nonneg_left
            ((AddChar.mem_bohrFinset_iff.mp hb) χ hχ) (by positivity)
      _ = (N : ℝ)⁻¹ * ρ * ∑ χ ∈ Γ, ‖AddChar.dft indX χ‖ * ‖AddChar.dft indY χ‖ := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (N : ℝ)⁻¹ * ρ * ∑ χ : AddChar G ℂ, ‖AddChar.dft indX χ‖ * ‖AddChar.dft indY χ‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ρ * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((N : ℝ)⁻¹ * (N : ℝ)) * (ρ * (N : ℝ)) := by ring
      _ = ρ * (N : ℝ) := by rw [inv_mul_cancel₀ hNpos.ne', one_mul]
      _ ≤ (δ_step / 6) * (N : ℝ) := mul_le_mul_of_nonneg_right hρ_le_d6 hNpos.le
  set B_half := AddChar.bohrFinset Γ (ρ / 2)
  set B_set := AddChar.bohrFinset Γ ρ
  have hdiff_bohr : ∀ u ∈ B_half, ∀ v ∈ B_half, u - v ∈ B_set := by
    intro u hu v hv
    rw [sub_eq_add_neg]
    have hneg : -v ∈ B_half := by
      refine AddChar.mem_bohrFinset_iff.mpr fun χ hχ ↦ ?_
      have hvχ := (AddChar.mem_bohrFinset_iff.mp hv) χ hχ
      have hmul : χ (-v) - 1 = -(χ (-v) * (χ v - 1)) := by
        rw [mul_sub, mul_one, ← χ.map_add_eq_mul, neg_add_cancel, χ.map_zero_eq_one]; ring
      rw [hmul, norm_neg, norm_mul, χ.norm_apply, one_mul]
      exact hvχ
    have hsub := AddChar.add_bohrFinset_subset Γ (ρ / 2) (ρ / 2)
      (Finset.add_mem_add hu hneg)
    have hhalf : ρ / 2 + ρ / 2 = ρ := by ring
    rwa [hhalf] at hsub
  obtain ⟨T, hT_cov, hT_card⟩ :=
    exists_bohrFinset_cover B_half B_set (AddChar.zero_mem_bohrFinset (by positivity)) hdiff_bohr
  have hT_le_K : #T ≤ K_cov := by
    have hhalf_pos : 0 < ρ / 2 := by positivity
    have hhalf_2pi : ρ / 2 < 2 * Real.pi := by
      have hmax1 : (1 : ℝ) ≤ max 1 (#Γ : ℝ) := le_max_left 1 _
      have hdiv : (δ_step / 6) / max 1 (#Γ : ℝ) ≤ δ_step / 6 :=
        div_le_self (by positivity) hmax1
      dsimp [ρ, δ_step]; linarith [Real.two_le_pi]
    have hvol := card_bohrFinset_ge_div_two_pi_pow Γ hhalf_pos hhalf_2pi
    have hbase_le1 : ρ_min / (4 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; dsimp [ρ_min, δ_step]
      have : ((1 / 2 ^ 30 : ℝ) / 6) / max 1 (D_Γ : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_left (1 : ℝ) (D_Γ : ℝ)]
      linarith [Real.two_le_pi]
    have hbase_le_ρ : ρ_min / (4 * Real.pi) ≤ (ρ / 2) / (2 * Real.pi) := by
      have : (ρ / 2) / (2 * Real.pi) = ρ / (4 * Real.pi) := by ring
      rw [this]; exact div_le_div_of_nonneg_right hρ_ge (by positivity)
    have hpow_le : (ρ_min / (4 * Real.pi)) ^ D_Γ ≤ ((ρ / 2) / (2 * Real.pi)) ^ #Γ :=
      (pow_le_pow_of_le_one (by positivity) hbase_le1 hΓ_le).trans
        (pow_le_pow_left₀ (by positivity) hbase_le_ρ #Γ)
    have hBhalf_lb : (ρ_min / (4 * Real.pi)) ^ D_Γ * (N : ℝ) ≤ (#B_half : ℝ) :=
      (mul_le_mul_of_nonneg_right hpow_le hNpos.le).trans hvol
    have hT_r : (#T : ℝ) * (#B_half : ℝ) ≤ (N : ℝ) := by exact_mod_cast hT_card
    have hcov_pos : 0 < (ρ_min / (4 * Real.pi)) ^ D_Γ := by positivity
    have h1 : (#T : ℝ) ≤ 1 / (ρ_min / (4 * Real.pi)) ^ D_Γ := by
      rw [le_div_iff₀ hcov_pos]; nlinarith
    exact Nat.le_floor h1
  set S := T.filter fun s ↦ ((Z \ Y_exc) ∩ (s +ᵥ B_set)).Nonempty
  set W := S.biUnion (fun s ↦ s +ᵥ B_set)
  refine ⟨Γ, S, hΓ_le, (Finset.card_filter_le _ _).trans hT_le_K, ?_, Y_exc, hY_card, ?_⟩
  · have hZY_sub : Z \ Y_exc ⊆ W := by
      intro z hz
      have hz_univ : z ∈ T.biUnion (fun s ↦ s +ᵥ B_set) := hT_cov ▸ Finset.mem_univ z
      obtain ⟨s, hsT, hz_s⟩ := Finset.mem_biUnion.mp hz_univ
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr
        ⟨hsT, ⟨z, Finset.mem_inter.mpr ⟨hz, hz_s⟩⟩⟩, hz_s⟩
    have hZW_sub : Z \ W ⊆ Y_exc := by
      intro z hz
      obtain ⟨hzZ, hz_notW⟩ := Finset.mem_sdiff.mp hz
      by_contra hz_notY
      exact hz_notW (hZY_sub (Finset.mem_sdiff.mpr ⟨hzZ, hz_notY⟩))
    exact (Nat.cast_le.mpr (Finset.card_le_card hZW_sub)).trans hY_card
  · rw [Finset.disjoint_left]
    intro w hwW hw_pop
    obtain ⟨hw_in, hw_notY⟩ := Finset.mem_sdiff.mp hwW
    obtain ⟨s, hsS, hw_s⟩ := Finset.mem_biUnion.mp hw_in
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_vadd_finset.mp hw_s
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hsS).2
    obtain ⟨hzZY, hz_s⟩ := Finset.mem_inter.mp hz
    obtain ⟨hzZ, hz_notY⟩ := Finset.mem_sdiff.mp hzZY
    obtain ⟨b₂, hb₂, hz_eq⟩ := Finset.mem_vadd_finset.mp hz_s
    have hz_not_pop : z ∉ popularSumset X Y δ₀ := Finset.disjoint_right.mp hdisj hzZ
    have hconv_z : (X.addConvolution Y (s + b₂) : ℝ) < δ₀ * (N : ℝ) := by
      have hlt := lt_of_not_ge (mt mem_popularSumset_iff.mpr hz_not_pop)
      simpa [← hz_eq] using hlt
    have herr_z : ‖(X.addConvolution Y (s + b₂) : ℂ) - g (s + b₂)‖ < (δ_step / 3) * (N : ℝ) := by
      by_contra hle; push Not at hle
      have hmem : z ∈ Y_exc :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hz_eq] using hle⟩
      exact hz_notY hmem
    have herr_w : ‖(X.addConvolution Y (s + b₁) : ℂ) - g (s + b₁)‖ < (δ_step / 3) * (N : ℝ) := by
      by_contra hle; push Not at hle
      exact hw_notY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hlip1 := hg_lip s b₁ hb₁
    have hlip2 := hg_lip s b₂ hb₂
    have hconv_w : (X.addConvolution Y (s + b₁) : ℝ) < (δ₀ + δ_step) * (N : ℝ) := by
      have hnorm_w : ((X.addConvolution Y (s + b₁) : ℝ)) =
          ‖(X.addConvolution Y (s + b₁) : ℂ)‖ := by simp
      have hnorm_z : ((X.addConvolution Y (s + b₂) : ℝ)) =
          ‖(X.addConvolution Y (s + b₂) : ℂ)‖ := by simp
      rw [hnorm_w]
      rw [hnorm_z] at hconv_z
      calc ‖(X.addConvolution Y (s + b₁) : ℂ)‖
          = ‖((X.addConvolution Y (s + b₁) : ℂ) - g (s + b₁)) +
              (g (s + b₁) - g s) - (g (s + b₂) - g s) -
              ((X.addConvolution Y (s + b₂) : ℂ) - g (s + b₂)) +
              (X.addConvolution Y (s + b₂) : ℂ)‖ := by congr 1; ring
        _ ≤ ‖((X.addConvolution Y (s + b₁) : ℂ) - g (s + b₁)) +
              (g (s + b₁) - g s) - (g (s + b₂) - g s) -
              ((X.addConvolution Y (s + b₂) : ℂ) - g (s + b₂))‖ +
              ‖(X.addConvolution Y (s + b₂) : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖((X.addConvolution Y (s + b₁) : ℂ) - g (s + b₁)) +
              (g (s + b₁) - g s) - (g (s + b₂) - g s)‖ +
              ‖(X.addConvolution Y (s + b₂) : ℂ) - g (s + b₂)‖ +
              ‖(X.addConvolution Y (s + b₂) : ℂ)‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖((X.addConvolution Y (s + b₁) : ℂ) - g (s + b₁)) + (g (s + b₁) - g s)‖ +
              ‖g (s + b₂) - g s‖ +
              ‖(X.addConvolution Y (s + b₂) : ℂ) - g (s + b₂)‖ +
              ‖(X.addConvolution Y (s + b₂) : ℂ)‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖(X.addConvolution Y (s + b₁) : ℂ) - g (s + b₁)‖ + ‖g (s + b₁) - g s‖ +
              ‖g (s + b₂) - g s‖ +
              ‖(X.addConvolution Y (s + b₂) : ℂ) - g (s + b₂)‖ +
              ‖(X.addConvolution Y (s + b₂) : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ < (δ_step / 3) * (N : ℝ) + (δ_step / 6) * (N : ℝ) + (δ_step / 6) * (N : ℝ) +
              (δ_step / 3) * (N : ℝ) + δ₀ * (N : ℝ) := by linarith
        _ = (δ₀ + δ_step) * (N : ℝ) := by ring
    exact not_le_of_gt hconv_w (mem_popularSumset_iff.mp hw_pop)

private lemma sum_three_bohr_covers_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hN16 : 16 ≤ Fintype.card G) {W_A W_B W_C : Finset G}
    (hWA_ge : (1 / 32 : ℝ) * (Fintype.card G : ℝ) ≤ (#W_A : ℝ))
    (hWB_ge : (1 / 32 : ℝ) * (Fintype.card G : ℝ) ≤ (#W_B : ℝ))
    (hWC_ge : (1 / 32 : ℝ) * (Fintype.card G : ℝ) ≤ (#W_C : ℝ))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : 16 * δ ≤ 1 / 7)
    (hdisj : Disjoint (popularSumset W_C (-W_A) δ) W_B) :
    (#W_A : ℝ) + (#W_B : ℝ) + (#W_C : ℝ) ≤ (107 / 56 : ℝ) * (Fintype.card G : ℝ) := by
  set N := Fintype.card G
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set P := popularSumset W_C (-W_A) δ
  have hPW_disj : (#P : ℝ) + (#W_B : ℝ) ≤ (N : ℝ) := by
    have hnat : #P + #W_B ≤ N := by
      calc #P + #W_B = #(P ∪ W_B) := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ N := Finset.card_le_univ _
    exact_mod_cast hnat
  have hnegA : #(-W_A) = #W_A := Finset.card_neg W_A
  have hP_ge_A : (#W_A : ℝ) - 32 * δ * (N : ℝ) ≤ (#P : ℝ) := by
    have h1 := card_popularSumset_ge_sub W_C (-W_A) hδ0
    rw [hnegA] at h1
    have hδN : 0 ≤ δ * (N : ℝ) := mul_nonneg hδ0 hNpos.le
    have h2 : (#W_C : ℝ) * (#W_A : ℝ) ≤
        (#P : ℝ) * (#W_C : ℝ) + 32 * (#W_C : ℝ) * (δ * (N : ℝ)) := by
      nlinarith [h1, hWC_ge, hδN]
    have hCpos : (0 : ℝ) < (#W_C : ℝ) := by linarith
    nlinarith
  have hP_ge_C : (#W_C : ℝ) - 32 * δ * (N : ℝ) ≤ (#P : ℝ) := by
    have h1 := card_popularSumset_ge_sub (-W_A) W_C hδ0
    rw [← popularSumset_comm W_C (-W_A) δ, hnegA] at h1
    have hδN : 0 ≤ δ * (N : ℝ) := mul_nonneg hδ0 hNpos.le
    have h2 : (#W_A : ℝ) * (#W_C : ℝ) ≤
        (#P : ℝ) * (#W_A : ℝ) + 32 * (#W_A : ℝ) * (δ * (N : ℝ)) := by
      nlinarith [h1, hWA_ge, hδN]
    have hApos : (0 : ℝ) < (#W_A : ℝ) := by linarith
    nlinarith
  have hBA_le : (#W_B : ℝ) + (#W_A : ℝ) ≤ (9 / 7 : ℝ) * (N : ℝ) := by nlinarith
  have hBC_le : (#W_B : ℝ) + (#W_C : ℝ) ≤ (9 / 7 : ℝ) * (N : ℝ) := by nlinarith
  have hmin_le : (#W_C : ℝ) ≤ (5 / 8 : ℝ) * (N : ℝ) ∨ (#W_A : ℝ) ≤ (5 / 8 : ℝ) * (N : ℝ) := by
    by_contra hboth
    push Not at hboth
    have hWB_ne : W_B.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (#W_B : ℝ) := by linarith
      exact Nat.cast_pos.mp this)
    obtain ⟨b, hb⟩ := hWB_ne
    have hinter_nat : #W_C + #W_A ≤ N + #(W_C ∩ (b +ᵥ W_A)) := by
      have hu := Finset.card_union_add_card_inter W_C (b +ᵥ W_A)
      rw [Finset.card_vadd_finset] at hu
      have hle : #(W_C ∪ (b +ᵥ W_A)) ≤ N := Finset.card_le_univ _
      omega
    have hinter_r : (#W_C : ℝ) + (#W_A : ℝ) ≤ (N : ℝ) + (#(W_C ∩ (b +ᵥ W_A)) : ℝ) := by
      exact_mod_cast hinter_nat
    have hconv_ge : #(W_C ∩ (b +ᵥ W_A)) ≤ W_C.addConvolution (-W_A) b := by
      rw [← Finset.card_add_eq]
      refine Finset.card_le_card_of_injOn (fun z ↦ (z, b - z)) ?_ ?_
      · intro z hz
        obtain ⟨hzC, hzA⟩ := Finset.mem_inter.mp hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hzA
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_neg]
        refine ⟨⟨hzC, ⟨a, ha, ?_⟩⟩, by abel_nf⟩
        have h1 : -a = b - (b +ᵥ a) := by simp only [vadd_eq_add]; abel
        exact h1
      · intro z₁ _ z₂ _ h
        exact (Prod.mk.inj h).1
    have hbP : b ∈ P := by
      rw [mem_popularSumset_iff]
      have hconv_r : (#(W_C ∩ (b +ᵥ W_A)) : ℝ) ≤ (W_C.addConvolution (-W_A) b : ℝ) := by
        exact_mod_cast hconv_ge
      nlinarith
    exact Finset.disjoint_right.mp hdisj hb hbP
  rcases hmin_le with hC58 | hA58 <;> linarith

private theorem card_dense_sumAvoidingTriple_le (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hN16 : 16 ≤ Fintype.card G) :
    let D_Γ : ℕ := ⌊32 / (1 / 2 ^ 70 : ℝ) ^ 2⌋₊
    let ρ_min : ℝ := ((1 / 2 ^ 30 : ℝ) / 6) / max 1 (D_Γ : ℝ)
    let K_cov : ℕ := ⌊1 / (ρ_min / (4 * Real.pi)) ^ D_Γ⌋₊
    (#{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
        t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
          Fintype.card G / 16 < min #t.1 (min #t.2.1 #t.2.2) ∧
          IsSumAvoidingTriple t.1 t.2.1 t.2.2} : ℝ) ≤
      (((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1)) ^ 3 *
        ((Fintype.card G : ℝ) + 1) ^ (3 * (D_Γ + K_cov)) *
        ((2 : ℝ) ^ (489 / 250 : ℝ)) ^ Fintype.card G := by
  intro D_Γ ρ_min K_cov
  set N := Fintype.card G
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let ℱ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    (fun t ↦ t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
      N / 16 < min #t.1 (min #t.2.1 #t.2.2) ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2)
  let ΓSet := (Finset.univ : Finset (Finset (AddChar G ℂ))).filter (fun Γ ↦ #Γ ≤ D_Γ)
  let SSet := (Finset.univ : Finset (Finset G)).filter (fun S ↦ #S ≤ K_cov)
  let PairSet := ΓSet ×ˢ SSet
  let TripleSet := PairSet ×ˢ (PairSet ×ˢ PairSet)
  let W_of : Finset (AddChar G ℂ) × Finset G → Finset G := fun p ↦
    p.2.biUnion (fun s ↦
      s +ᵥ AddChar.bohrFinset p.1 (((1 / 2 ^ 30 : ℝ) / 6) / max 1 (#p.1 : ℝ)))
  have hℱ_sub : ℱ ⊆ TripleSet.biUnion fun q ↦
      ℱ.filter fun t ↦
        (#(W_of q.1) : ℝ) + (#(W_of q.2.1) : ℝ) + (#(W_of q.2.2) : ℝ) ≤
            (48 / 25 : ℝ) * (N : ℝ) ∧
          (#(t.1 \ W_of q.1) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ∧
          (#(t.2.1 \ W_of q.2.1) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ∧
          (#(t.2.2 \ W_of q.2.2) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) := by
    intro ⟨A, B, C⟩ ht
    have hP := (Finset.mem_filter.mp ht).2
    have hmin := hP.2.2.2.1
    dsimp only [N] at hmin
    have hA_ge : (1 / 16 : ℝ) * (N : ℝ) ≤ (#A : ℝ) := by
      have : (N : ℝ) ≤ 16 * (#A : ℝ) := by exact_mod_cast (show N ≤ 16 * #A by omega)
      linarith
    have hB_ge : (1 / 16 : ℝ) * (N : ℝ) ≤ (#B : ℝ) := by
      have : (N : ℝ) ≤ 16 * (#B : ℝ) := by exact_mod_cast (show N ≤ 16 * #B by omega)
      linarith
    have hC_ge : (1 / 16 : ℝ) * (N : ℝ) ≤ (#C : ℝ) := by
      have : (N : ℝ) ≤ 16 * (#C : ℝ) := by exact_mod_cast (show N ≤ 16 * #C by omega)
      linarith
    set δ₀ : ℝ := 1 / 2 ^ 30
    have hdisj0 : Disjoint (popularSumset A B δ₀) C := by
      rw [Finset.disjoint_left]
      intro c hc_pop hcC
      have hnotAB : c ∉ A + B :=
        Finset.disjoint_right.mp ((isSumAvoidingTriple_iff_disjoint A B C).mp hP.2.2.2.2) hcC
      have hconv0 : A.addConvolution B c = 0 := Finset.addConvolution_eq_zero.mpr hnotAB
      have hge := mem_popularSumset_iff.mp hc_pop
      rw [hconv0, Nat.cast_zero] at hge
      have : 0 < δ₀ * (N : ℝ) := by dsimp [δ₀]; positivity
      linarith
    obtain ⟨Γ_C, S_C, hΓC, hSC, hCW, Y_C, hYC, hdisj1⟩ :=
      exists_bohr_cover_avoiding_popular hN16 (by linarith) (by dsimp [δ₀]; norm_num) hdisj0
    set W_C := W_of (Γ_C, S_C)
    set W_C' := W_C \ Y_C
    have hWC'_ge : (1 / 32 : ℝ) * (N : ℝ) ≤ (#W_C' : ℝ) := by
      have hsub : C ⊆ W_C' ∪ (C \ W_C) ∪ Y_C := by
        intro c hc
        by_cases hcW : c ∈ W_C
        · by_cases hcY : c ∈ Y_C
          · exact Finset.mem_union_right _ hcY
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hcW, hcY⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc, hcW⟩))
      have hnat : #C ≤ #W_C' + #(C \ W_C) + #Y_C :=
        (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _))
      have hreal : (#C : ℝ) ≤ (#W_C' : ℝ) + (#(C \ W_C) : ℝ) + (#Y_C : ℝ) := by exact_mod_cast hnat
      dsimp [W_C', W_C, W_of] at hreal hCW ⊢
      linarith
    set δ₁ : ℝ := δ₀ + 1 / 2 ^ 30
    obtain ⟨A', hA'_sub, hA'_le, hdisj_A1⟩ :=
      exists_sdiff_disjoint_popular_neg (by omega) (by dsimp [δ₁, δ₀]; norm_num)
        (by norm_num : (0 : ℝ) < 2000) hdisj1
    set A₁ := A \ A'
    have hA1_ge : (1 / 32 : ℝ) * (N : ℝ) ≤ (#A₁ : ℝ) := by
      have hnat : #A ≤ #A₁ + #A' := by
        have hsub : A ⊆ A₁ ∪ A' := fun a ha ↦ by
          by_cases ha' : a ∈ A'
          · exact Finset.mem_union_right _ ha'
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, ha'⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hreal : (#A : ℝ) ≤ (#A₁ : ℝ) + (#A' : ℝ) := by exact_mod_cast hnat
      linarith
    obtain ⟨Γ_A, S_A, hΓA, hSA, hA1W, Y_A, hYA, hdisj2⟩ :=
      exists_bohr_cover_avoiding_popular hN16 hWC'_ge (by dsimp [δ₁, δ₀]; norm_num) hdisj_A1
    set W_A := W_of (Γ_A, S_A)
    set W_A' := W_A \ Y_A
    have hAW_le : (#(A \ W_A) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) := by
      have hsub : A \ W_A ⊆ A' ∪ (A₁ \ W_A) := by
        intro a ha
        obtain ⟨haA, haW⟩ := Finset.mem_sdiff.mp ha
        by_cases ha' : a ∈ A'
        · exact Finset.mem_union_left _ ha'
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨haA, ha'⟩, haW⟩)
      have hreal : (#(A \ W_A) : ℝ) ≤ (#A' : ℝ) + (#(A₁ \ W_A) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      dsimp [W_A, W_of] at hreal hA1W ⊢
      linarith
    have hWA'_ge : (1 / 32 : ℝ) * (N : ℝ) ≤ (#W_A' : ℝ) := by
      have hsub : A ⊆ W_A' ∪ (A \ W_A) ∪ Y_A := by
        intro a ha
        by_cases haW : a ∈ W_A
        · by_cases haY : a ∈ Y_A
          · exact Finset.mem_union_right _ haY
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haW, haY⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, haW⟩))
      have hreal : (#A : ℝ) ≤ (#W_A' : ℝ) + (#(A \ W_A) : ℝ) + (#Y_A : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _))
      linarith
    set δ₂ : ℝ := δ₁ * 2000 + 1 / 2 ^ 30
    have hdisj2_comm : Disjoint W_A' (popularSumset (-B) W_C' δ₂) := by
      rw [popularSumset_comm]; exact hdisj2
    obtain ⟨B_neg', _, hBneg'_le, hdisj_B1⟩ :=
      exists_sdiff_disjoint_popular_neg (by omega) (by dsimp [δ₂, δ₁, δ₀]; norm_num)
        (by norm_num : (0 : ℝ) < 2000) hdisj2_comm
    set B₁ := B \ ((-B_neg') ∩ B)
    have hB1_ge : (1 / 32 : ℝ) * (N : ℝ) ≤ (#B₁ : ℝ) := by
      have hsub : B ⊆ B₁ ∪ B_neg'.image (- ·) := by
        intro b hb
        by_cases hb' : -b ∈ B_neg'
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-b, hb', neg_neg b⟩)
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, fun hmem ↦ ?_⟩)
          obtain ⟨h1, _⟩ := Finset.mem_inter.mp hmem
          obtain ⟨x, hx, hxb⟩ := Finset.mem_neg.mp h1
          rw [← hxb, neg_neg] at hb'
          exact hb' hx
      have himg_le : (#(B_neg'.image (- ·)) : ℝ) ≤ (1 / 2000 : ℝ) * (N : ℝ) :=
        (Nat.cast_le.mpr Finset.card_image_le).trans hBneg'_le
      have hreal : (#B : ℝ) ≤ (#B₁ : ℝ) + (#(B_neg'.image (- ·)) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith
    have hdisj_negB1 : Disjoint (popularSumset W_A' (-W_C') (δ₂ * 2000)) (-B₁) := by
      refine Finset.disjoint_of_subset_right ?_ hdisj_B1
      intro x hx
      obtain ⟨y, hyB1, rfl⟩ := Finset.mem_neg.mp hx
      obtain ⟨hyB, hy_not⟩ := Finset.mem_sdiff.mp hyB1
      refine Finset.mem_sdiff.mpr
        ⟨Finset.mem_neg.mpr ⟨y, hyB, rfl⟩, fun hy_neg ↦ hy_not ?_⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_neg.mpr ⟨-y, hy_neg, neg_neg y⟩, hyB⟩
    obtain ⟨Γ_B, S_B_neg, hΓB, hSB_neg, hB1W_neg, Y_B_neg, hYB_neg, hdisj3⟩ :=
      exists_bohr_cover_avoiding_popular hN16 hWA'_ge (by dsimp [δ₂, δ₁, δ₀]; norm_num) hdisj_negB1
    let S_B : Finset G := -S_B_neg
    let Y_B : Finset G := -Y_B_neg
    have hSB : #S_B ≤ K_cov := by dsimp [S_B]; rw [Finset.card_neg]; exact hSB_neg
    have hYB : (#Y_B : ℝ) ≤ (1 / 4000 : ℝ) * (Fintype.card G : ℝ) := by
      dsimp [Y_B]; rw [Finset.card_neg]; exact hYB_neg
    set W_B_neg := W_of (Γ_B, S_B_neg)
    set W_B := W_of (Γ_B, S_B)
    have hWB_eq : W_B = -W_B_neg := by
      ext x
      rw [Finset.mem_neg]
      simp only [W_B, W_B_neg, W_of, S_B, Finset.mem_biUnion, Finset.mem_vadd_finset,
        AddChar.mem_bohrFinset_iff, vadd_eq_add]
      constructor
      · rintro ⟨s, hs, b, hb, hsb⟩
        obtain ⟨s', hs', rfl⟩ := Finset.mem_neg.mp hs
        refine ⟨-x, ⟨s', hs', -b, fun ψ hψ ↦ ?_, by rw [← hsb]; abel⟩, neg_neg x⟩
        rw [AddChar.map_neg_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
        exact hb ψ hψ
      · rintro ⟨y, ⟨s', hs', b, hb, hsb⟩, rfl⟩
        refine ⟨-s', Finset.mem_neg.mpr ⟨s', hs', rfl⟩, -b, fun ψ hψ ↦ ?_, by rw [← hsb]; abel⟩
        rw [AddChar.map_neg_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
        exact hb ψ hψ
    set W_B' := W_B \ Y_B
    have hnegWB'_eq : -W_B' = W_B_neg \ Y_B_neg := by
      ext x
      rw [Finset.mem_neg, Finset.mem_sdiff]
      simp only [W_B', Y_B, hWB_eq, Finset.mem_sdiff]
      constructor
      · rintro ⟨z, ⟨hzW, hzY⟩, rfl⟩
        obtain ⟨w, hw, hwx⟩ := Finset.mem_neg.mp hzW
        rw [neg_eq_iff_eq_neg] at hwx
        exact ⟨by rw [← hwx]; exact hw, fun hy ↦ hzY (Finset.mem_neg.mpr ⟨-z, hy, neg_neg z⟩)⟩
      · rintro ⟨hxW, hxY⟩
        refine ⟨-x, ⟨Finset.mem_neg.mpr ⟨x, hxW, rfl⟩, fun h ↦ ?_⟩, neg_neg x⟩
        obtain ⟨y, hy, hyx⟩ := Finset.mem_neg.mp h
        rw [neg_inj] at hyx
        subst hyx
        exact hxY hy
    have hB1W : (#(B₁ \ W_B) : ℝ) ≤ (1 / 4000 : ℝ) * (Fintype.card G : ℝ) := by
      have heq_sdiff : B₁ \ W_B = -((-B₁) \ W_B_neg) := by
        ext x
        rw [Finset.mem_neg, Finset.mem_sdiff]
        simp only [hWB_eq, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxB, hxW⟩
          refine ⟨-x, ⟨Finset.mem_neg.mpr ⟨x, hxB, rfl⟩, fun h ↦ ?_⟩, neg_neg x⟩
          exact hxW (Finset.mem_neg.mpr ⟨-x, h, neg_neg x⟩)
        · rintro ⟨z, ⟨hzB, hzW⟩, rfl⟩
          obtain ⟨y, hy, hyz⟩ := Finset.mem_neg.mp hzB
          rw [neg_eq_iff_eq_neg] at hyz
          subst hyz
          exact ⟨hy, fun h ↦ by
            obtain ⟨w, hw, hwz⟩ := Finset.mem_neg.mp h
            rw [neg_inj] at hwz
            subst hwz
            exact hzW hw⟩
      rw [heq_sdiff, Finset.card_neg]
      exact hB1W_neg
    have hBW_le : (#(B \ W_B) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) := by
      have hsub : B \ W_B ⊆ (B_neg'.image (- ·)) ∪ (B₁ \ W_B) := by
        intro b hb
        obtain ⟨hbB, hbW⟩ := Finset.mem_sdiff.mp hb
        by_cases hb' : -b ∈ B_neg'
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨-b, hb', neg_neg b⟩)
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hbW⟩)
          refine Finset.mem_sdiff.mpr ⟨hbB, fun hmem ↦ ?_⟩
          obtain ⟨x, hx, hxb⟩ := Finset.mem_neg.mp (Finset.mem_inter.mp hmem).1
          rw [← hxb, neg_neg] at hb'
          exact hb' hx
      have himg_le : (#(B_neg'.image (- ·)) : ℝ) ≤ (1 / 2000 : ℝ) * (N : ℝ) :=
        (Nat.cast_le.mpr Finset.card_image_le).trans hBneg'_le
      have hreal : (#(B \ W_B) : ℝ) ≤ (#(B_neg'.image (- ·)) : ℝ) + (#(B₁ \ W_B) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith
    have hWB'_ge : (1 / 32 : ℝ) * (N : ℝ) ≤ (#W_B' : ℝ) := by
      have hsub : B ⊆ W_B' ∪ (B \ W_B) ∪ Y_B := by
        intro b hb
        by_cases hbW : b ∈ W_B
        · by_cases hbY : b ∈ Y_B
          · exact Finset.mem_union_right _ hbY
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbW, hbY⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, hbW⟩))
      have hreal : (#B : ℝ) ≤ (#W_B' : ℝ) + (#(B \ W_B) : ℝ) + (#Y_B : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _))
      linarith
    set δ₃ : ℝ := δ₂ * 2000 + 1 / 2 ^ 30
    have hdisj3_comm : Disjoint (popularSumset (-W_C') (-(-W_A')) δ₃) (-W_B') := by
      rw [neg_neg, popularSumset_comm, hnegWB'_eq]
      exact hdisj3.symm
    have hnegWA'_ge : (1 / 32 : ℝ) * (Fintype.card G : ℝ) ≤ (#(-W_A') : ℝ) := by
      rw [Finset.card_neg]; exact hWA'_ge
    have hnegWB'_ge : (1 / 32 : ℝ) * (Fintype.card G : ℝ) ≤ (#(-W_B') : ℝ) := by
      rw [Finset.card_neg]; exact hWB'_ge
    have hnegWC'_ge : (1 / 32 : ℝ) * (Fintype.card G : ℝ) ≤ (#(-W_C') : ℝ) := by
      rw [Finset.card_neg]; exact hWC'_ge
    have hδ₃_nn : 0 ≤ δ₃ := by dsimp [δ₃, δ₂, δ₁, δ₀]; norm_num
    have hδ₃_le : 16 * δ₃ ≤ 1 / 7 := by dsimp [δ₃, δ₂, δ₁, δ₀]; norm_num
    have hsum_W'_raw :=
      sum_three_bohr_covers_le hN16 hnegWA'_ge hnegWB'_ge hnegWC'_ge hδ₃_nn hδ₃_le hdisj3_comm
    rw [Finset.card_neg, Finset.card_neg, Finset.card_neg] at hsum_W'_raw
    have hsum_W : (#W_A : ℝ) + (#W_B : ℝ) + (#W_C : ℝ) ≤ (48 / 25 : ℝ) * (N : ℝ) := by
      have hWA_u : (#W_A : ℝ) ≤ (#W_A' : ℝ) + (#Y_A : ℝ) := by
        exact_mod_cast (Finset.card_le_card (fun x hx ↦ by
          by_cases hxY : x ∈ Y_A
          · exact Finset.mem_union_right _ hxY
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxY⟩))).trans
          (Finset.card_union_le _ _)
      have hWB_u : (#W_B : ℝ) ≤ (#W_B' : ℝ) + (#Y_B : ℝ) := by
        exact_mod_cast (Finset.card_le_card (fun x hx ↦ by
          by_cases hxY : x ∈ Y_B
          · exact Finset.mem_union_right _ hxY
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxY⟩))).trans
          (Finset.card_union_le _ _)
      have hWC_u : (#W_C : ℝ) ≤ (#W_C' : ℝ) + (#Y_C : ℝ) := by
        exact_mod_cast (Finset.card_le_card (fun x hx ↦ by
          by_cases hxY : x ∈ Y_C
          · exact Finset.mem_union_right _ hxY
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxY⟩))).trans
          (Finset.card_union_le _ _)
      linarith
    have hCW_le : (#(C \ W_C) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) := by
      dsimp [W_C, W_of] at hCW ⊢; linarith
    refine Finset.mem_biUnion.mpr ⟨((Γ_A, S_A), ((Γ_B, S_B), (Γ_C, S_C))),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓA⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSA⟩⟩,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓB⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSB⟩⟩,
          Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓC⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSC⟩⟩⟩⟩,
      Finset.mem_filter.mpr ⟨ht, hsum_W, hAW_le, hBW_le, hCW_le⟩⟩
  have hfiber_le : ∀ q ∈ TripleSet,
      (#(ℱ.filter fun t ↦
        (#(W_of q.1) : ℝ) + (#(W_of q.2.1) : ℝ) + (#(W_of q.2.2) : ℝ) ≤
            (48 / 25 : ℝ) * (N : ℝ) ∧
          (#(t.1 \ W_of q.1) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ∧
          (#(t.2.1 \ W_of q.2.1) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ∧
          (#(t.2.2 \ W_of q.2.2) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ)) : ℝ) ≤
        ((2 : ℝ) ^ (489 / 250 : ℝ)) ^ N := by
    intro q _
    set WA := W_of q.1
    set WB := W_of q.2.1
    set WC := W_of q.2.2
    let ℱ_q := ℱ.filter fun t ↦
      (#WA : ℝ) + (#WB : ℝ) + (#WC : ℝ) ≤ (48 / 25 : ℝ) * (N : ℝ) ∧
        (#(t.1 \ WA) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ∧
        (#(t.2.1 \ WB) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ∧
        (#(t.2.2 \ WC) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ)
    by_cases hW_big : ¬ ((#WA : ℝ) + (#WB : ℝ) + (#WC : ℝ) ≤ (48 / 25 : ℝ) * (N : ℝ))
    · have hemp : ℱ_q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        exact hW_big (Finset.mem_filter.mp ht).2.1
      change (#ℱ_q : ℝ) ≤ _
      rw [hemp, Finset.card_empty, CharP.cast_eq_zero]
      positivity
    push Not at hW_big
    set E_max := ⌊(1 / 1000 : ℝ) * (N : ℝ)⌋₊
    let ESet := (Finset.univ : Finset G).powerset.filter fun E ↦ #E ≤ E_max
    let Cod := (WA.powerset ×ˢ ESet) ×ˢ ((WB.powerset ×ˢ ESet) ×ˢ (WC.powerset ×ˢ ESet))
    have hinj : Set.InjOn (fun t : Finset G × Finset G × Finset G ↦
        ((t.1 ∩ WA, t.1 \ WA), ((t.2.1 ∩ WB, t.2.1 \ WB), (t.2.2 ∩ WC, t.2.2 \ WC))))
        (ℱ_q : Set _) := by
      intro ⟨A₁, B₁, C₁⟩ _ ⟨A₂, B₂, C₂⟩ _ heq
      have h1 := Prod.mk.inj heq
      have hA_p := Prod.mk.inj h1.1
      have h2 := Prod.mk.inj h1.2
      have hB_p := Prod.mk.inj h2.1
      have hC_p := Prod.mk.inj h2.2
      have hA_eq : A₁ = A₂ := by
        rw [← Finset.sdiff_union_inter A₁ WA, ← Finset.sdiff_union_inter A₂ WA, hA_p.1, hA_p.2]
      have hB_eq : B₁ = B₂ := by
        rw [← Finset.sdiff_union_inter B₁ WB, ← Finset.sdiff_union_inter B₂ WB, hB_p.1, hB_p.2]
      have hC_eq : C₁ = C₂ := by
        rw [← Finset.sdiff_union_inter C₁ WC, ← Finset.sdiff_union_inter C₂ WC, hC_p.1, hC_p.2]
      exact Prod.ext hA_eq (Prod.ext hB_eq hC_eq)
    have hmaps : Set.MapsTo (fun t : Finset G × Finset G × Finset G ↦
        ((t.1 ∩ WA, t.1 \ WA), ((t.2.1 ∩ WB, t.2.1 \ WB), (t.2.2 ∩ WC, t.2.2 \ WC))))
        (ℱ_q : Set _) (Cod : Set _) := by
      intro ⟨A, B, C⟩ ht
      have hP := (Finset.mem_filter.mp ht).2.2
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            Nat.le_floor hP.1⟩⟩,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                Nat.le_floor hP.2.1⟩⟩,
          Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
              Nat.le_floor hP.2.2⟩⟩⟩⟩
    have hnat_le : #ℱ_q ≤ (2 ^ #WA * #ESet) * ((2 ^ #WB * #ESet) * (2 ^ #WC * #ESet)) := by
      calc #ℱ_q ≤ #Cod := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = (2 ^ #WA * #ESet) * ((2 ^ #WB * #ESet) * (2 ^ #WC * #ESet)) := by
            simp [Cod, Finset.card_product, Finset.card_powerset]
    have hESet_le : (#ESet : ℝ) ≤ (Real.exp 1 / (1 / 1000 : ℝ)) ^ ((1 / 1000 : ℝ) * (N : ℝ)) := by
      have hmap : ∀ E ∈ ESet, #E ∈ Finset.range (E_max + 1) :=
        fun E hE ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hE).2)
      have hnat : #ESet ≤ ∑ j ∈ Finset.range (E_max + 1), N.choose j := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        have hsub : ESet.filter (fun E ↦ #E = j) ⊆ (Finset.univ : Finset G).powersetCard j := by
          intro E hE
          simp only [ESet, Finset.mem_filter] at hE ⊢
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hE.2⟩
        calc #(ESet.filter fun E ↦ #E = j)
            ≤ #((Finset.univ : Finset G).powersetCard j) := Finset.card_le_card hsub
          _ = N.choose j := by rw [Finset.card_powersetCard, Finset.card_univ]
      have hreal : (#ESet : ℝ) ≤ ∑ j ∈ Finset.range (E_max + 1), (N.choose j : ℝ) := by
        exact_mod_cast hnat
      exact hreal.trans
        (sum_choose_le_rpow_base (by norm_num) (by norm_num) (Nat.floor_le (by positivity)))
    have hη_base : (Real.exp 1 / (1 / 1000 : ℝ)) ^ (1 / 1000 : ℝ) ≤ (2 : ℝ) ^ (12 / 1000 : ℝ) := by
      have hexp1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1 : Real.exp 1 / (1 / 1000 : ℝ) ≤ (2 : ℝ) ^ (12 : ℝ) := by
        have h2 : Real.exp 1 / (1 / 1000 : ℝ) ≤ 2719 := by linarith
        have h3 : (2719 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
        exact h2.trans (by exact_mod_cast h3)
      calc (Real.exp 1 / (1 / 1000 : ℝ)) ^ (1 / 1000 : ℝ)
          ≤ ((2 : ℝ) ^ (12 : ℝ)) ^ (1 / 1000 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (2 : ℝ) ^ (12 / 1000 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hESet_pow : (#ESet : ℝ) ≤ ((2 : ℝ) ^ (12 / 1000 : ℝ)) ^ N := by
      calc (#ESet : ℝ)
          ≤ (Real.exp 1 / (1 / 1000 : ℝ)) ^ ((1 / 1000 : ℝ) * (N : ℝ)) := hESet_le
        _ = ((Real.exp 1 / (1 / 1000 : ℝ)) ^ (1 / 1000 : ℝ)) ^ (N : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]
        _ ≤ ((2 : ℝ) ^ (12 / 1000 : ℝ)) ^ (N : ℝ) :=
            Real.rpow_le_rpow (by positivity) hη_base (Nat.cast_nonneg N)
        _ = ((2 : ℝ) ^ (12 / 1000 : ℝ)) ^ N := Real.rpow_natCast _ N
    have hW_pow : (2 : ℝ) ^ (#WA + #WB + #WC) ≤ ((2 : ℝ) ^ (48 / 25 : ℝ)) ^ N := by
      have hexp : ((#WA + #WB + #WC : ℕ) : ℝ) ≤ (48 / 25 : ℝ) * (N : ℝ) := by
        push_cast; exact hW_big
      calc (2 : ℝ) ^ (#WA + #WB + #WC)
          = (2 : ℝ) ^ ((#WA + #WB + #WC : ℕ) : ℝ) := (Real.rpow_natCast (2 : ℝ) _).symm
        _ ≤ (2 : ℝ) ^ ((48 / 25 : ℝ) * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = ((2 : ℝ) ^ (48 / 25 : ℝ)) ^ (N : ℝ) := Real.rpow_mul (by norm_num) _ _
        _ = ((2 : ℝ) ^ (48 / 25 : ℝ)) ^ N := Real.rpow_natCast _ N
    have hreal_nat : (#ℱ_q : ℝ) ≤
        (2 : ℝ) ^ (#WA + #WB + #WC) * (#ESet : ℝ) ^ 3 := by
      have h1 : (#ℱ_q : ℝ) ≤
          ((2 : ℝ) ^ #WA * (#ESet : ℝ)) * (((2 : ℝ) ^ #WB * (#ESet : ℝ)) *
            ((2 : ℝ) ^ #WC * (#ESet : ℝ))) := by exact_mod_cast hnat_le
      calc (#ℱ_q : ℝ)
          ≤ ((2 : ℝ) ^ #WA * (#ESet : ℝ)) * (((2 : ℝ) ^ #WB * (#ESet : ℝ)) *
              ((2 : ℝ) ^ #WC * (#ESet : ℝ))) := h1
        _ = ((2 : ℝ) ^ #WA * (2 : ℝ) ^ #WB * (2 : ℝ) ^ #WC) * (#ESet : ℝ) ^ 3 := by ring
        _ = (2 : ℝ) ^ (#WA + #WB + #WC) * (#ESet : ℝ) ^ 3 := by rw [pow_add, pow_add]
    change (#ℱ_q : ℝ) ≤ ((2 : ℝ) ^ (489 / 250 : ℝ)) ^ N
    calc (#ℱ_q : ℝ)
        ≤ (2 : ℝ) ^ (#WA + #WB + #WC) * (#ESet : ℝ) ^ 3 := hreal_nat
      _ ≤ ((2 : ℝ) ^ (48 / 25 : ℝ)) ^ N * (((2 : ℝ) ^ (12 / 1000 : ℝ)) ^ N) ^ 3 :=
          mul_le_mul hW_pow (pow_le_pow_left₀ (Nat.cast_nonneg _) hESet_pow 3)
            (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (48 / 25 : ℝ) * ((2 : ℝ) ^ (12 / 1000 : ℝ)) ^ 3) ^ N := by
          rw [← pow_mul, mul_comm N 3, pow_mul, ← mul_pow]
      _ = ((2 : ℝ) ^ (489 / 250 : ℝ)) ^ N := by
          congr 1
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (12 / 1000 : ℝ)) 3, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 1; norm_num
  have hPair_le : (#PairSet : ℝ) ≤
      ((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1) * ((N : ℝ) + 1) ^ (D_Γ + K_cov) := by
    have hΓ_bd := card_finset_card_le_bound (α := AddChar G ℂ) D_Γ
    rw [AddChar.card_eq] at hΓ_bd
    have hS_bd := card_finset_card_le_bound (α := G) K_cov
    have hnat : #PairSet ≤
        ((D_Γ + 1) * (N + 1) ^ D_Γ) * ((K_cov + 1) * (N + 1) ^ K_cov) := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul hΓ_bd hS_bd
    have hreal : (#PairSet : ℝ) ≤
        (((D_Γ : ℝ) + 1) * ((N : ℝ) + 1) ^ D_Γ) * (((K_cov : ℝ) + 1) * ((N : ℝ) + 1) ^ K_cov) := by
      exact_mod_cast hnat
    calc (#PairSet : ℝ)
        ≤ (((D_Γ : ℝ) + 1) * ((N : ℝ) + 1) ^ D_Γ) * (((K_cov : ℝ) + 1) * ((N : ℝ) + 1) ^ K_cov) :=
          hreal
      _ = ((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1) * ((N : ℝ) + 1) ^ (D_Γ + K_cov) := by
          rw [pow_add]; ring
  have hTriple_le : (#TripleSet : ℝ) ≤
      (((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1)) ^ 3 * ((N : ℝ) + 1) ^ (3 * (D_Γ + K_cov)) := by
    have hcard : (#TripleSet : ℝ) = (#PairSet : ℝ) ^ 3 := by
      have : #TripleSet = #PairSet * (#PairSet * #PairSet) := by
        simp [TripleSet, Finset.card_product]
      have h1 : (#TripleSet : ℝ) = (#PairSet : ℝ) * ((#PairSet : ℝ) * (#PairSet : ℝ)) := by
        exact_mod_cast this
      linarith
        [show (#PairSet : ℝ) * ((#PairSet : ℝ) * (#PairSet : ℝ)) = (#PairSet : ℝ) ^ 3 by ring]
    rw [hcard]
    calc (#PairSet : ℝ) ^ 3
        ≤ (((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1) * ((N : ℝ) + 1) ^ (D_Γ + K_cov)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hPair_le 3
      _ = (((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1)) ^ 3 * ((N : ℝ) + 1) ^ (3 * (D_Γ + K_cov)) := by
          rw [mul_pow, ← pow_mul, mul_comm _ 3]
  have hnat_u : #ℱ ≤ ∑ q ∈ TripleSet,
      #(ℱ.filter fun t ↦
        (#(W_of q.1) : ℝ) + (#(W_of q.2.1) : ℝ) + (#(W_of q.2.2) : ℝ) ≤
            (48 / 25 : ℝ) * (N : ℝ) ∧
          (#(t.1 \ W_of q.1) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ∧
          (#(t.2.1 \ W_of q.2.1) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ∧
          (#(t.2.2 \ W_of q.2.2) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ)) :=
    (Finset.card_le_card hℱ_sub).trans Finset.card_biUnion_le
  have hreal_u : (#ℱ : ℝ) ≤ ∑ q ∈ TripleSet,
      (#(ℱ.filter fun t ↦
        (#(W_of q.1) : ℝ) + (#(W_of q.2.1) : ℝ) + (#(W_of q.2.2) : ℝ) ≤
            (48 / 25 : ℝ) * (N : ℝ) ∧
          (#(t.1 \ W_of q.1) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ∧
          (#(t.2.1 \ W_of q.2.1) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ∧
          (#(t.2.2 \ W_of q.2.2) : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ)) : ℝ) := by
    exact_mod_cast hnat_u
  calc (#ℱ : ℝ)
      ≤ ∑ _q ∈ TripleSet, ((2 : ℝ) ^ (489 / 250 : ℝ)) ^ N :=
        hreal_u.trans (Finset.sum_le_sum hfiber_le)
    _ = (#TripleSet : ℝ) * ((2 : ℝ) ^ (489 / 250 : ℝ)) ^ N := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1)) ^ 3 *
          ((N : ℝ) + 1) ^ (3 * (D_Γ + K_cov)) *
          ((2 : ℝ) ^ (489 / 250 : ℝ)) ^ N :=
        mul_le_mul_of_nonneg_right hTriple_le (by positivity)

/-- **First asymptotic in general finite abelian groups** (Theorem 7):
there exist absolute constants `c_star ∈ (0, 4)` and `C_star > 0` such that for every finite
additive abelian group `G`,
`|(sumAvoidingTripleCount G : ℝ) - 3 * 4 ^ Fintype.card G| ≤
  C_star * (4 - c_star) ^ Fintype.card G`. -/
theorem exists_const_sumAvoidingTripleCount_sub_le :
    ∃ c_star > 0, c_star < 4 ∧ ∃ C_star > 0, ∀ (G : Type*) [AddCommGroup G] [Fintype G],
      |(sumAvoidingTripleCount G : ℝ) - 3 * 4 ^ Fintype.card G| ≤
        C_star * (4 - c_star) ^ Fintype.card G := by
  let D_Γ : ℕ := ⌊32 / (1 / 2 ^ 70 : ℝ) ^ 2⌋₊
  let ρ_min : ℝ := ((1 / 2 ^ 30 : ℝ) / 6) / max 1 (D_Γ : ℝ)
  let K_cov : ℕ := ⌊1 / (ρ_min / (4 * Real.pi)) ^ D_Γ⌋₊
  set base₀ : ℝ := (2 : ℝ) ^ (489 / 250 : ℝ)
  have hbase₀_pos : 0 < base₀ := by positivity
  have hbase₀_lt4 : base₀ < 4 := by
    have hlt : (2 : ℝ) ^ (489 / 250 : ℝ) < (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    dsimp [base₀]; linarith
  set c_star : ℝ := min (1 / 10 : ℝ) ((4 - base₀) / 2)
  have hc_pos : 0 < c_star := lt_min (by norm_num) (by linarith)
  have hc_lt4 : c_star < 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set B_star : ℝ := 4 - c_star
  have hB_ge39 : 39 / 10 ≤ B_star := by
    have := min_le_left (1 / 10 : ℝ) ((4 - base₀) / 2); dsimp [B_star]; linarith
  have hB_gt_base₀ : base₀ < B_star := by
    have := min_le_right (1 / 10 : ℝ) ((4 - base₀) / 2); dsimp [B_star]; linarith
  set ρ : ℝ := base₀ / B_star
  have hρ0 : 0 < ρ := div_pos hbase₀_pos (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr hB_gt_base₀
  obtain ⟨M_poly, hM_pos, hM_bd⟩ := nat_pow_mul_rpow_le_const hρ0 hρ1 (3 * (D_Γ + K_cov))
  set C_dense : ℝ :=
    (((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1)) ^ 3 * 2 ^ (3 * (D_Γ + K_cov)) * M_poly
  set C_star : ℝ := max (3 * 8 ^ 16) (4 + C_dense)
  refine ⟨c_star, hc_pos, hc_lt4, C_star, by positivity, fun G _ _ ↦ ?_⟩
  classical
  set N := Fintype.card G
  have hB_pos : 0 < B_star := by linarith
  by_cases hN16 : N < 16
  · have hcnt_le : (sumAvoidingTripleCount G : ℝ) ≤ (8 : ℝ) ^ N := by
      rw [sumAvoidingTripleCount_def]
      have h1 : #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
          IsSumAvoidingTriple t.1 t.2.1 t.2.2} ≤ 8 ^ N :=
        (Finset.card_filter_le _ _).trans_eq (by
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, N]
          rw [← mul_pow, ← mul_pow]; norm_num)
      exact_mod_cast h1
    have h4_le : (3 : ℝ) * 4 ^ N ≤ 3 * (8 : ℝ) ^ N := by
      gcongr; norm_num
    have habs : |(sumAvoidingTripleCount G : ℝ) - 3 * 4 ^ N| ≤ 3 * (8 : ℝ) ^ N := by
      rw [abs_le]
      have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ N := by positivity
      have h8pos : (0 : ℝ) ≤ (8 : ℝ) ^ N := by positivity
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (sumAvoidingTripleCount G)]
    have h8_le : 3 * (8 : ℝ) ^ N ≤ C_star * B_star ^ N := by
      have h1 : 3 * (8 : ℝ) ^ N ≤ 3 * (8 : ℝ) ^ 16 := by
        gcongr; norm_num
      have h2 : 3 * (8 : ℝ) ^ 16 ≤ C_star := le_max_left _ _
      have h3 : 1 ≤ B_star ^ N := one_le_pow₀ (by linarith)
      nlinarith
    exact habs.trans h8_le
  push Not at hN16
  have hlb : (3 : ℝ) * 4 ^ N - 3 * (2 : ℝ) ^ N ≤ (sumAvoidingTripleCount G : ℝ) := by
    have hnat := sumAvoidingTripleCount_ge_empty G
    have h24 : 3 * 2 ^ N ≤ 3 * 4 ^ N := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) N)
    have hcast : ((3 * 4 ^ N - 3 * 2 ^ N + 1 : ℕ) : ℝ) ≤ (sumAvoidingTripleCount G : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_sub h24] at hcast; push_cast at hcast; linarith
  let AllT := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    (fun t ↦ IsSumAvoidingTriple t.1 t.2.1 t.2.2)
  let EmptyT := AllT.filter (fun t ↦ t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅)
  let SmallT := AllT.filter (fun t ↦
    t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧ min #t.1 (min #t.2.1 #t.2.2) ≤ N / 16)
  let DenseT := AllT.filter (fun t ↦
    t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧ N / 16 < min #t.1 (min #t.2.1 #t.2.2))
  have hAll_sub : AllT ⊆ EmptyT ∪ SmallT ∪ DenseT := by
    intro ⟨A, B, C⟩ ht
    simp only [AllT, EmptyT, SmallT, DenseT, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht ⊢
    by_cases hemp : A = ∅ ∨ B = ∅ ∨ C = ∅
    · exact Or.inl (Or.inl ⟨ht, hemp⟩)
    · push Not at hemp
      by_cases hsm : min #A (min #B #C) ≤ N / 16
      · exact Or.inl (Or.inr ⟨ht, hemp.1, hemp.2.1, hemp.2.2, hsm⟩)
      · push Not at hsm; exact Or.inr ⟨ht, hemp.1, hemp.2.1, hemp.2.2, hsm⟩
  have hEmpty_card : (#EmptyT : ℝ) ≤ 3 * (4 : ℝ) ^ N := by
    have heq : EmptyT = (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
        (fun t ↦ (t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅) ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2) := by
      ext t; simp only [EmptyT, AllT, Finset.mem_filter]; tauto
    rw [heq, card_sumAvoidingTriple_has_empty]
    have h1 : 3 * 4 ^ N - 3 * 2 ^ N + 1 ≤ 3 * 4 ^ N := by
      set x := 3 * 2 ^ N; set y := 3 * 4 ^ N
      have hx : 1 ≤ x := Nat.mul_pos (by norm_num) Nat.one_le_two_pow
      have hxy : x ≤ y := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) N)
      omega
    exact_mod_cast h1
  have hSmall_card : (#SmallT : ℝ) ≤ B_star ^ N := by
    have heq : SmallT = (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
        (fun t ↦ t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
          min #t.1 (min #t.2.1 #t.2.2) ≤ N / 16 ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2) := by
      ext t; simp only [SmallT, AllT, Finset.mem_filter]; tauto
    rw [heq]; exact (card_sumAvoidingTriple_min_le_div_sixteen_le G).trans
      (pow_le_pow_left₀ (by norm_num) hB_ge39 N)
  have hDense_card : (#DenseT : ℝ) ≤ C_dense * B_star ^ N := by
    have heq : DenseT = (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
        (fun t ↦ t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
          N / 16 < min #t.1 (min #t.2.1 #t.2.2) ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2) := by
      ext t; simp only [DenseT, AllT, Finset.mem_filter]; tauto
    rw [heq]
    have hd := card_dense_sumAvoidingTriple_le G hN16
    dsimp only at hd
    have hN1_le : ((N : ℝ) + 1) ≤ 2 * (N : ℝ) := by
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      linarith
    have hpow_N1 : ((N : ℝ) + 1) ^ (3 * (D_Γ + K_cov)) ≤
        2 ^ (3 * (D_Γ + K_cov)) * (N : ℝ) ^ (3 * (D_Γ + K_cov)) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hN1_le _
    have hbase_split : base₀ ^ N = ρ ^ N * B_star ^ N := by
      dsimp [ρ]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero N hB_pos.ne')]
    calc (#((Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
            (fun t ↦ t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
              N / 16 < min #t.1 (min #t.2.1 #t.2.2) ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2)) : ℝ)
        ≤ (((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1)) ^ 3 *
            ((N : ℝ) + 1) ^ (3 * (D_Γ + K_cov)) * base₀ ^ N := hd
      _ ≤ (((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1)) ^ 3 *
            (2 ^ (3 * (D_Γ + K_cov)) * (N : ℝ) ^ (3 * (D_Γ + K_cov))) *
            (ρ ^ N * B_star ^ N) := by
          rw [hbase_split]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_N1 (by positivity))
            le_rfl (by positivity) (by positivity)
      _ = (((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1)) ^ 3 * 2 ^ (3 * (D_Γ + K_cov)) *
            ((N : ℝ) ^ (3 * (D_Γ + K_cov)) * ρ ^ N) * B_star ^ N := by ring
      _ ≤ (((D_Γ : ℝ) + 1) * ((K_cov : ℝ) + 1)) ^ 3 * 2 ^ (3 * (D_Γ + K_cov)) *
            M_poly * B_star ^ N :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hM_bd N) (by positivity)) (by positivity)
  have hnat_all : #AllT ≤ #EmptyT + #SmallT + #DenseT :=
    (Finset.card_le_card hAll_sub).trans
      ((Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _))
  have hreal_all : (#AllT : ℝ) ≤ (#EmptyT : ℝ) + (#SmallT : ℝ) + (#DenseT : ℝ) := by
    exact_mod_cast hnat_all
  have hub : (sumAvoidingTripleCount G : ℝ) ≤ 3 * (4 : ℝ) ^ N + (1 + C_dense) * B_star ^ N := by
    rw [sumAvoidingTripleCount_def]
    have hnat_le : #AllT ≤ #EmptyT + #SmallT + #DenseT :=
      (Finset.card_le_card hAll_sub).trans
        ((Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _))
    have hreal_le : (#AllT : ℝ) ≤ (#EmptyT : ℝ) + (#SmallT : ℝ) + (#DenseT : ℝ) := by
      exact_mod_cast hnat_le
    dsimp [AllT] at hreal_le; linarith
  have h2_le_B : (2 : ℝ) ^ N ≤ B_star ^ N := pow_le_pow_left₀ (by norm_num) (by linarith) N
  have hC_ge : 4 + C_dense ≤ C_star := le_max_right _ _
  rw [abs_le]; constructor <;> nlinarith [pow_nonneg hB_pos.le N]

/-- **First asymptotic in prime-order cyclic groups** (Theorem 5): there
exist absolute constants `c_star ∈ (0, 4)` and `C_star > 0` such that for every prime `p`,
`|(sumAvoidingTripleCount (ZMod p) : ℝ) - 3 * 4 ^ p| ≤ C_star * (4 - c_star) ^ p`. -/
theorem exists_const_sumAvoidingTripleCount_zmod_prime_sub_le :
    ∃ c_star > 0, c_star < 4 ∧ ∃ C_star > 0, ∀ (p : ℕ) [Fact (Nat.Prime p)],
      |(sumAvoidingTripleCount (ZMod p) : ℝ) - 3 * 4 ^ p| ≤ C_star * (4 - c_star) ^ p := by
  obtain ⟨c_star, hc_pos, hc_lt4, C_star, hC_pos, hgen⟩ :=
    exists_const_sumAvoidingTripleCount_sub_le
  refine ⟨c_star, hc_pos, hc_lt4, C_star, hC_pos, fun p _ ↦ ?_⟩
  simpa [ZMod.card p] using hgen (ZMod p)

end FirstAsymptotics
end Papers.arxiv_2012_13433
