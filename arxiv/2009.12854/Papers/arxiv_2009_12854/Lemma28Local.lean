module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Papers.arxiv_2009_12854.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import Papers.arxiv_2009_12854.PolyClaims
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Algebraic Setup and Local Multiplicity Analysis for Repaired Lemma 2.8

Formalizes the root setup for `\omega_j, \beta_j, \delta_i`, Valiron characteristic equivalence
for `ratW`, and local principal-part/pole bounds for `hTermL` used in `Lemma28Repaired.lean`,
under standard Lean axioms.
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution

namespace Papers.arxiv_2009_12854


/-! ### Step A: Roots of `IsOmegaRoot`, Distinct `β_j`, Denominator Roots `δ_i`, and Valiron -/

section AlgebraicSetup

private lemma exists_nth_roots {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw : w ≠ 0) :
    ∃ r : Fin m → ℂ, Function.Injective r ∧ ∀ z : ℂ, z ^ m = w ↔ ∃ j : Fin m, r j = z := by
  classical
  set P : ℂ[X] := X ^ m - C w
  have hm0 : m ≠ 0 := by omega
  have hdeg : P.natDegree = m := by
    rw [show P = X ^ m + (-C w) by simp [P, sub_eq_add_neg],
      natDegree_add_eq_left_of_natDegree_lt (by simp; omega)]
    simp
  have hne : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots <| by
    rw [Polynomial.Separable, show P.derivative = C (m : ℂ) * X ^ (m - 1) by
      simp [P, Polynomial.derivative_X_pow]]
    have hcopX : IsCoprime P X := ⟨-C w⁻¹, C w⁻¹ * X ^ (m - 1), by
      have h1 : (X : ℂ[X]) ^ (m - 1) * X = X ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
      calc -C w⁻¹ * P + C w⁻¹ * X ^ (m - 1) * X
          = C (w⁻¹ * w) + C w⁻¹ * (X ^ (m - 1) * X - X ^ m) := by dsimp [P]; rw [map_mul]; ring
        _ = 1 := by rw [h1, sub_self, mul_zero, add_zero, inv_mul_cancel₀ hw, map_one]⟩
    exact IsCoprime.mul_right ⟨0, C (m : ℂ)⁻¹, by
      rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hm0),
        map_one]⟩ hcopX.pow_right
  have hcard : P.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hdeg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  let e : Fin m ≃ P.roots.toFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  refine ⟨fun j ↦ (e j).1, fun i j hij ↦ e.injective (Subtype.ext hij), fun z ↦ ?_⟩
  have hmem : z ∈ P.roots.toFinset ↔ z ^ m = w := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]; simp [P,
      sub_eq_zero]
  rw [← hmem]; exact ⟨fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩, fun ⟨j, hj⟩ ↦ hj ▸ (e j).2⟩

theorem beta_inj_and_ne {a b c d : ℂ} {n m : ℕ} {ω β : Fin m → ℂ}
    (hp : IsPolyParamsCorrected a b c d n m) (hω_inj : Function.Injective ω)
    (hω_root : ∀ z : ℂ, IsOmegaRoot c d n m z ↔ ∃ j : Fin m, ω j = z)
    (hβ_eq : ∀ j : Fin m, β j = a / gammaValCorrected b c n m (ω j)) :
    Function.Injective β ∧ ∀ j : Fin m, β j ≠ 0 ∧ β j ≠ 1 := by
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with
    ⟨hm1, h2mn, hcop, ha0, hb0, hc0, hd0, _, _, hneγ⟩
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnm0 : (n : ℂ) - m ≠ 0 := fun h ↦
    absurd (sub_eq_zero.mp h) (by exact_mod_cast (by omega : n ≠ m))
  set w₀ : ℂ := -(2 * (n : ℂ) * d / (c * ((n : ℂ) - m)))
  have hw₀ : w₀ ≠ 0 := neg_ne_zero.mpr (div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero hn0) hd0) (mul_ne_zero hc0 hnm0))
  have hωm : ∀ k : Fin m, ω k ^ m = w₀ := fun k ↦ by
    have hk := (isOmegaRoot_def c d n m (ω k)).mp ((hω_root (ω k)).mpr ⟨k, rfl⟩)
    dsimp [w₀]; linear_combination hk
  have hγ_ne : ∀ j : Fin m, gammaValCorrected b c n m (ω j) ≠ 0 := fun j ↦
    (ratW_sub_betaCorrected_eq hp ((hω_root (ω j)).mpr ⟨j, rfl⟩)).1
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ⟨by rw [hβ_eq j]; exact div_ne_zero ha0 (hγ_ne j), fun h1 ↦
    hneγ (ω j) ((hω_root (ω j)).mpr ⟨j, rfl⟩) ((div_eq_one_iff_eq (hγ_ne j)).mp (hβ_eq j ▸ h1))⟩⟩
  rw [hβ_eq i, hβ_eq j] at hij
  have hγeq : gammaValCorrected b c n m (ω i) = gammaValCorrected b c n m (ω j) := by
    have h2 := congrArg (· * (gammaValCorrected b c n m (ω i) *
      gammaValCorrected b c n m (ω j))) hij
    field_simp [hγ_ne i, hγ_ne j] at h2; exact h2.symm
  have hωi0 : ω i ≠ 0 := fun h ↦ hw₀ (by rw [← hωm i, h, zero_pow (by omega)])
  have hωj0 : ω j ≠ 0 := fun h ↦ hw₀ (by rw [← hωm j, h, zero_pow (by omega)])
  set N₀ : ℂ := 2 * b * (m : ℂ) * w₀ ^ 2 + c * (m : ℂ) * w₀
  have hγ_form : ∀ k : Fin m, gammaValCorrected b c n m (ω k) = -(N₀ / ((n : ℂ) * ω k ^ n)) :=
    fun k ↦ by rw [gammaValCorrected_def, show ω k ^ (2 * m) = (ω k ^ m) ^ 2 by
      rw [mul_comm, pow_mul], hωm k]
  have hN₀ : N₀ ≠ 0 := fun h0 ↦ hγ_ne i (by rw [hγ_form i, h0, zero_div, neg_zero])
  rw [hγ_form i, hγ_form j] at hγeq
  have hpow_n : ω i ^ n = ω j ^ n := by
    have h3 := congrArg (· * (((n : ℂ) * ω i ^ n) * ((n : ℂ) * ω j ^ n))) (neg_inj.mp hγeq)
    field_simp [hn0, pow_ne_zero n hωi0, pow_ne_zero n hωj0] at h3
    exact h3.symm
  set u : ℂˣ := (isUnit_iff_ne_zero.mpr (div_ne_zero hωi0 hωj0)).unit
  have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
    (orderOf_dvd_of_pow_eq_one (Units.ext (by
      simp [u, div_pow, hpow_n, div_self (pow_ne_zero n hωj0)])))
    (orderOf_dvd_of_pow_eq_one (Units.ext (by simp [u, div_pow, hωm i, hωm j, div_self hw₀]))))
  exact hω_inj ((div_eq_one_iff_eq hωj0).mp (by simpa [u] using congrArg Units.val hu1))

theorem exists_omega_and_beta {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) :
    ∃ (ω β : Fin m → ℂ), Function.Injective ω ∧
      (∀ z : ℂ, IsOmegaRoot c d n m z ↔ ∃ j : Fin m, ω j = z) ∧
      (∀ j : Fin m, β j = a / gammaValCorrected b c n m (ω j)) := by
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, h2mn, _, _, _, hc0, hd0, _, _, _⟩
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnm0 : (n : ℂ) - m ≠ 0 := fun h ↦
    absurd (sub_eq_zero.mp h) (by exact_mod_cast (by omega : n ≠ m))
  obtain ⟨ω, hω_inj, hω_iff⟩ := exists_nth_roots hm1 (neg_ne_zero.mpr (div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero hn0) hd0) (mul_ne_zero hc0 hnm0)))
  exact ⟨ω, fun j ↦ a / gammaValCorrected b c n m (ω j), hω_inj, fun z ↦ by
    rw [isOmegaRoot_def, ← hω_iff z]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩, fun _ ↦ rfl⟩

theorem denom_poly_fac_of_roots {b c d : ℂ} {m : ℕ} {δ : Fin (2 * m) → ℂ}
    (hm : 1 ≤ m) (hb0 : b ≠ 0) (hd0 : d ≠ 0) (hδ_inj : Function.Injective δ)
    (hδ_root : ∀ z : ℂ, b * z ^ (2 * m) + c * z ^ m + d = 0 ↔ ∃ i : Fin (2 * m), δ i = z) :
    (∀ i : Fin (2 * m), δ i ≠ 0) ∧
      C b * X ^ (2 * m) + C c * X ^ m + C d = C b * ∏ i : Fin (2 * m), (X - C (δ i)) := by
  set Q : ℂ[X] := C b * X ^ (2 * m) + C c * X ^ m + C d
  have hQ_lead : (C b * X ^ (2 * m) : ℂ[X]).natDegree = 2 * m := natDegree_C_mul_X_pow (2 * m) b hb0
  have hlt : (C c * X ^ m + C d : ℂ[X]).natDegree < (C b * X ^ (2 * m) : ℂ[X]).natDegree := by
    rw [hQ_lead]; exact (natDegree_add_le _ _).trans_lt (max_lt
      ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)) (by simpa using (by omega : 0 < 2 * m)))
  have hQ_deg : Q.natDegree = 2 * m := by
    rw [show Q = C b * X ^ (2 * m) + (C c * X ^ m + C d) by simp [Q, add_assoc],
      natDegree_add_eq_left_of_natDegree_lt hlt, hQ_lead]
  have hQ_lc : Q.leadingCoeff = b := by
    rw [show Q = (C c * X ^ m + C d) + C b * X ^ (2 * m) by dsimp [Q]; ring,
      leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), leadingCoeff_C_mul_X_pow]
  set P : ℂ[X] := ∏ i : Fin (2 * m), (X - C (δ i))
  have hP_mon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = 2 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  obtain ⟨q, hq⟩ : P ∣ Q := Finset.prod_dvd_of_coprime
    (fun i _ j _ hij ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hδ_inj.ne hij)))) fun i _ ↦ by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simpa [Q] using (hδ_root (δ i)).mpr ⟨i, rfl⟩
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    have : Q = 0 := by rw [hq, h0, mul_zero]
    rw [this, natDegree_zero] at hQ_deg; omega
  have hq_deg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [hQ_deg, Polynomial.natDegree_mul hP_mon.ne_zero hq_ne, hP_deg] at h1; omega
  have hq_lc : q.leadingCoeff = b := by
    have h1 := congrArg Polynomial.leadingCoeff hq
    rw [hQ_lc, Polynomial.leadingCoeff_mul, hP_mon.leadingCoeff, one_mul] at h1; exact h1.symm
  refine ⟨fun i h0 ↦ hd0 ?_, ?_⟩
  · simpa [h0, zero_pow (by omega : 2 * m ≠ 0), zero_pow (by omega : m ≠ 0)] using
      (hδ_root (δ i)).mpr ⟨i, rfl⟩
  · rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg, ← hq_lc, Polynomial.leadingCoeff,
      hq_deg, mul_comm]

theorem exists_denom_roots {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) :
    ∃ δ : Fin (2 * m) → ℂ, Function.Injective δ ∧
      ∀ z : ℂ, b * z ^ (2 * m) + c * z ^ m + d = 0 ↔ ∃ i : Fin (2 * m), δ i = z := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with
    ⟨hm1, _, _, _, hb0, _, hd0, _, hdisc_ne1, _⟩
  have hdisc_ne0 : c ^ 2 - 4 * b * d ≠ 0 := fun h0 ↦ hdisc_ne1 <| by
    rw [div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (by norm_num) hb0) hd0)]; linear_combination h0
  obtain ⟨r₂, _, hr₂⟩ := exists_nth_roots (m := 2) (by omega) hdisc_ne0
  set s : ℂ := r₂ ⟨0, by omega⟩
  have hs : s ^ 2 = c ^ 2 - 4 * b * d := (hr₂ s).mpr ⟨⟨0, by omega⟩, rfl⟩
  have hs0 : s ≠ 0 := fun h ↦ hdisc_ne0 (by rw [← hs, h]; norm_num)
  set u₁ : ℂ := (-c + s) / (2 * b); set u₂ : ℂ := (-c - s) / (2 * b)
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hs0 <| by
    have h1 := congrArg (· * (2 * b)) h
    dsimp [u₁, u₂] at h1; field_simp [mul_ne_zero two_ne_zero hb0] at h1; linear_combination h1 / 2
  have hu_sum : u₁ + u₂ = -c / b := by dsimp [u₁, u₂]; field_simp [hb0]; ring
  have hu_prod : u₁ * u₂ = d / b := by dsimp [u₁, u₂]; field_simp [hb0]; linear_combination -hs
  have hu1_ne : u₁ ≠ 0 := fun h0 ↦ hd0 <|
    (div_eq_zero_iff.mp (by rw [← hu_prod, h0, zero_mul])).resolve_right hb0
  have hu2_ne : u₂ ≠ 0 := fun h0 ↦ hd0 <|
    (div_eq_zero_iff.mp (by rw [← hu_prod, h0, mul_zero])).resolve_right hb0
  have hQ_fac : ∀ z : ℂ, b * z ^ (2 * m) + c * z ^ m + d = b * ((z ^ m - u₁) * (z ^ m - u₂)) :=
    fun z ↦ by
      rw [show z ^ (2 * m) = z ^ m * z ^ m by rw [two_mul, pow_add]]
      have h1 : b * (u₁ + u₂) = -c := by rw [hu_sum]; field_simp [hb0]
      have h2 : b * (u₁ * u₂) = d := by rw [hu_prod]; field_simp [hb0]
      linear_combination (z ^ m) * h1 - h2
  obtain ⟨p₁, hp₁_inj, hp₁_iff⟩ := exists_nth_roots hm1 hu1_ne
  obtain ⟨p₂, hp₂_inj, hp₂_iff⟩ := exists_nth_roots hm1 hu2_ne
  let δ : Fin (2 * m) → ℂ := fun i ↦
    if h : i.val < m then p₁ ⟨i.val, h⟩ else p₂ ⟨i.val - m, by omega⟩
  have hδ_pow : ∀ i : Fin (2 * m), δ i ^ m = if i.val < m then u₁ else u₂ := fun i ↦ by
    dsimp [δ]; split_ifs with h
    · exact (hp₁_iff _).mpr ⟨⟨i.val, h⟩, rfl⟩
    · exact (hp₂_iff _).mpr ⟨⟨i.val - m, by omega⟩, rfl⟩
  refine ⟨δ, fun i j hij ↦ ?_, fun z ↦ ?_⟩
  · by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [δ, hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hp₁_inj hij)
      exact Fin.ext hval
    · have := congrArg (· ^ m) hij; simp only [hδ_pow, hi, hj, ↓reduceIte] at this
      exact absurd this hu_ne
    · have := congrArg (· ^ m) hij; simp only [hδ_pow, hi, hj, ↓reduceIte] at this
      exact absurd this.symm hu_ne
    · simp only [δ, hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hp₂_inj hij)
      dsimp at hval
      exact Fin.ext (by omega)
  · rw [hQ_fac z, mul_eq_zero, mul_eq_zero, or_iff_right hb0, sub_eq_zero, sub_eq_zero,
      hp₁_iff, hp₂_iff]
    refine ⟨fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, by simp [δ, j.isLt, hj]⟩)
        (fun ⟨j, hj⟩ ↦ ⟨⟨m + j.val, by omega⟩, by
          have hlt : ¬ (m + j.val < m) := by omega
          simp [δ, hlt, hj]⟩),
      fun ⟨i, hi⟩ ↦ by
        subst hi
        exact if hi' : i.val < m then Or.inl ⟨⟨i.val, hi'⟩, by simp [δ, hi']⟩
          else Or.inr ⟨⟨i.val - m, by omega⟩, by simp [δ, hi']⟩⟩

theorem ratW_polys_coprime {a b c d : ℂ} {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * m < n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    let P : ℂ[X] := -C a * X ^ n
    let Q : ℂ[X] := C b * X ^ (2 * m) + C c * X ^ m + C d
    P ≠ 0 ∧ Q ≠ 0 ∧ P.natDegree = n ∧ Q.natDegree = 2 * m ∧ IsCoprime P Q := by
  intro P Q
  have hP_deg : P.natDegree = n := by
    rw [show P = C (-a) * X ^ n by simp [P], natDegree_C_mul_X_pow n (-a) (neg_ne_zero.mpr ha)]
  have hQ_lead : (C b * X ^ (2 * m) : ℂ[X]).natDegree = 2 * m := natDegree_C_mul_X_pow (2 * m) b hb
  have hQ_deg : Q.natDegree = 2 * m := by
    rw [show Q = C b * X ^ (2 * m) + (C c * X ^ m + C d) by simp [Q, add_assoc],
      natDegree_add_eq_left_of_natDegree_lt (by
        rw [hQ_lead]; exact (natDegree_add_le _ _).trans_lt (max_lt
          ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))
          (by simpa using (by omega : 0 < 2 * m)))), hQ_lead]
  let Q₁ : ℂ[X] := C b * X ^ (2 * m - 1) + C c * X ^ (m - 1)
  have hXQ1 : Q = X * Q₁ + C d := by
    have h1 : (X : ℂ[X]) ^ (2 * m - 1) * X = X ^ (2 * m) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h2 : (X : ℂ[X]) ^ (m - 1) * X = X ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    dsimp [Q, Q₁]; linear_combination -C b * h1 - C c * h2
  have hcopX : IsCoprime X Q := ⟨-C d⁻¹ * Q₁, C d⁻¹, by
    rw [hXQ1, show (-C d⁻¹ * Q₁) * X + C d⁻¹ * (X * Q₁ + C d) = C (d⁻¹ * d) by
      rw [map_mul]; ring, inv_mul_cancel₀ hd, map_one]⟩
  exact ⟨fun h0 ↦ by rw [h0, natDegree_zero] at hP_deg; omega,
    fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega, hP_deg, hQ_deg, IsCoprime.mul_left
      ⟨-C a⁻¹, 0, by rw [zero_mul, add_zero, neg_mul_neg, ← map_mul, inv_mul_cancel₀ ha, map_one]⟩
      hcopX.pow_left⟩

theorem ratW_comp_valiron {f F : ℂ → ℂ} {a b c d : ℂ} {n m : ℕ}
    (hf : IsTranscendental f) (hm : 1 ≤ m) (hn : 2 * m < n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (hF : F = fun z ↦ ratW a b c d n m (f z)) :
    IsTranscendental F ∧
      (fun r ↦ characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) ∧
      ∀ {R : ℝ → ℝ}, IsSmallError F R → IsSmallError f R := by
  let P : ℂ[X] := -C a * X ^ n; let Q : ℂ[X] := C b * X ^ (2 * m) + C c * X ^ m + C d
  obtain ⟨hP_ne, hQ_ne, hP_deg, hQ_deg, hcop⟩ := ratW_polys_coprime (c := c) hm hn ha hb hd
  have hPQ : F = fun z ↦ P.eval (f z) / Q.eval (f z) := funext fun z ↦ by simp [hF, ratW_def, P, Q]
  have hO := isBigO_characteristic_polynomial_div_comp_sub_of_coprime hP_ne hQ_ne hcop
    hf.meromorphic hf.not_eventuallyEq_codiscrete_const
  rw [← hPQ, hP_deg, hQ_deg, max_eq_left (by exact_mod_cast (by omega : 2 * m ≤ n) :
    ((2 * m : ℕ) : ℝ) ≤ n)] at hO
  obtain ⟨K, hK⟩ := hO.bound
  have h_bounds : ∀ᶠ r in atTop, 0 < characteristic F ⊤ r ∧
      characteristic f ⊤ r ≤ characteristic F ⊤ r ∧
      characteristic F ⊤ r ≤ ((n : ℝ) + 1) * characteristic f ⊤ r := by
    filter_upwards [hK, hf.tendsto_characteristic_top_atTop.eventually_gt_atTop (max K 0)]
      with r hr hT
    rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hr; obtain ⟨h1, h2⟩ := abs_le.mp hr
    have := (le_max_right K 0).trans_lt hT; have := (le_max_left K 0).trans_lt hT
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    exact ⟨by nlinarith, by nlinarith, by linarith⟩
  refine ⟨⟨hPQ ▸ meromorphic_polynomial_div_comp P Q hf.meromorphic, h_bounds.mono fun _ h ↦ h.1,
      squeeze_zero_norm' (a := fun r ↦ Real.log r / characteristic f ⊤ r)
        (by filter_upwards [eventually_ge_atTop (1 : ℝ), h_bounds, hf.2.1] with r hr1 ⟨hTF, hle, _⟩
              hTf
            rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr1) hTF.le)]
            exact div_le_div_of_nonneg_left (Real.log_nonneg hr1) hTf hle) hf.2.2⟩,
    hO, fun {R} hFR ↦ ?_⟩
  rw [isSmallError_def] at hFR ⊢; obtain ⟨E, hE, hbd⟩ := hFR; refine ⟨E, hE, fun ε hε ↦ ?_⟩
  have hC : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [hbd (ε / ((n : ℝ) + 1)) (div_pos hε hC), h_bounds] with r hr ⟨_, _, hle_r⟩ hrE
  exact (hr hrE).trans <| ((mul_le_mul_of_nonneg_left hle_r (div_pos hε hC).le).trans_eq
    (by field_simp [hC.ne']))

end AlgebraicSetup

/-! ### Step B: Local Multiplicity Analysis and Repaired Lemma 2.8 -/

section RepairedLemma28

/-- Logarithmic derivative term `F'' / F' - 2 F' / (F - 1)` appearing in `fnH F G`. -/
noncomputable def hTermL (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)

theorem hTermL_def (F : ℂ → ℂ) (z : ℂ) :
    hTermL F z = deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1) := by
  unfold hTermL; rfl

theorem meromorphic_hTermL {F : ℂ → ℂ} (hF : Meromorphic F) : Meromorphic (hTermL F) :=
  fun z ↦ ((hF.deriv.deriv z).div (hF.deriv z)).sub
    (((Meromorphic.const 2 z).mul (hF.deriv z)).div ((hF z).sub (Meromorphic.const 1 z)))

theorem fnH_eq_sub_hTermL (F G : ℂ → ℂ) : fnH F G = fun z ↦ hTermL F z - hTermL G z :=
  funext fun z ↦ by rw [fnH_def]; rfl

theorem ord_sub_const_ne_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a z : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - a) z ≠ ⊤ := fun ht ↦ hnc ⟨a,
  (((hf.fun_sub (Meromorphic.const a)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
    ⟨z, ht⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩

theorem codiscrete_ne_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℂ) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ c :=
  ((hf.fun_sub (Meromorphic.const c)).meromorphicOn (s := univ)
    |>.codiscreteWithin_setOfPred_ne_zero fun z _ ↦ ord_sub_const_ne_top hf hnc c z).mono
    fun _ ↦ sub_ne_zero.mp

theorem ord_eq_of_valueMultiplicity_coe_pos {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a z : ℂ) {p : ℕ} (hp_pos : 0 < p)
    (hp : valueMultiplicity f (a : WithTop ℂ) z = p) :
    meromorphicOrderAt (fun w ↦ f w - a) z = ((p : ℤ) : WithTop ℤ) := by
  rw [valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def,
    divisor_apply (hf.fun_sub (Meromorphic.const a)).meromorphicOn (mem_univ z)] at hp
  lift meromorphicOrderAt (fun w ↦ f w - a) z to ℤ using ord_sub_const_ne_top hf hf_nc a z with k hk
  simp only [WithTop.untop₀_coe] at hp; exact congrArg (fun l : ℤ ↦ (l : WithTop ℤ)) (by omega)

theorem meromorphicOrderAt_sub_one_at_pole {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {z₀ : ℂ}
    (hp : 0 < valueMultiplicity f ⊤ z₀) :
    meromorphicOrderAt (fun w ↦ f w - 1) z₀ = (-(valueMultiplicity f ⊤ z₀ : ℤ) : WithTop ℤ) := by
  have hnt : meromorphicOrderAt f z₀ ≠ ⊤ := by simpa using ord_sub_const_ne_top hf hf_nc 0 z₀
  lift meromorphicOrderAt f z₀ to ℤ using hnt with k hk
  have hpm_eq : (valueMultiplicity f ⊤ z₀ : ℤ) = -k := by
    rw [valueMultiplicity_top_eq_poleMultiplicity, poleMultiplicity_def,
      divisor_apply hf.meromorphicOn (mem_univ z₀), ← hk, WithTop.untop₀_coe] at hp ⊢; omega
  rw [show (fun w ↦ f w - 1) = f + fun _ ↦ (-1 : ℂ) from funext fun w ↦ sub_eq_add_neg _ _,
    meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-1) z₀)
      ((by rw [← hk]; exact WithTop.coe_lt_coe.mpr (by omega)
        : meromorphicOrderAt f z₀ < 0).trans_le
        analyticAt_const.meromorphicOrderAt_nonneg), ← hk,
    show k = -(valueMultiplicity f ⊤ z₀ : ℤ) by omega]; push_cast; rfl

private lemma logDeriv_principalPart {f : ℂ → ℂ} {z₀ : ℂ} {k : ℤ} (hf : MeromorphicAt f z₀)
    (hord : meromorphicOrderAt f z₀ = (k : WithTop ℤ)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
      logDeriv f =ᶠ[𝓝[≠] z₀] fun z ↦ (k : ℂ) * (z - z₀)⁻¹ + logDeriv g z := by
  obtain ⟨g, hg_an, hg0, hf_eq⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hord
  have hf_eq' : f =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ k * g z :=
    hf_eq.mono fun z hz ↦ by simpa [smul_eq_mul] using hz
  refine ⟨g, hg_an, hg0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hf_eq', hf_eq'.nhdsNE_deriv,
    (hg_an.eventually_analyticAt.and (hg_an.continuousAt.eventually_ne hg0)).filter_mono
      nhdsWithin_le_nhds] with z hne hfz hfd ⟨hga, hgz0⟩
  have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
  have hzd : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ k * g w)
      ((k : ℂ) * (z - z₀) ^ (k - 1) * g z + (z - z₀) ^ k * deriv g z) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ k) ((k : ℂ) * (z - z₀) ^ (k - 1)) z := by
      simpa [Function.comp_def] using
        (hasDerivAt_zpow k (z - z₀) (Or.inl hsub)).comp z ((hasDerivAt_id z).sub_const z₀)
    exact h1.mul hga.differentiableAt.hasDerivAt
  rw [logDeriv_apply, logDeriv_apply, hfd, hzd.deriv, hfz,
    show (z - z₀) ^ (k - 1) = (z - z₀) ^ k * (z - z₀)⁻¹ by rw [zpow_sub₀ hsub, zpow_one,
      div_eq_mul_inv]]
  field_simp [zpow_ne_zero k hsub, hgz0]

private lemma neg_one_le_ord_logDeriv {f : ℂ → ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv f) z₀ := by
  cases ho : meromorphicOrderAt f z₀ with
  | top =>
    rw [meromorphicOrderAt_eq_top_iff.mpr ((meromorphicOrderAt_eq_top_iff.mp ho).mono fun z hz ↦ by
      simp [logDeriv_apply, hz])]; exact le_top
  | coe k =>
    obtain ⟨g, hg_an, hg0, hld⟩ := logDeriv_principalPart hf ho
    have hga : AnalyticAt ℂ (logDeriv g) z₀ :=
      (show logDeriv g = fun z ↦ deriv g z / g z from funext fun z ↦ logDeriv_apply g z) ▸
        hg_an.deriv.div hg_an hg0
    have h1 : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ (k : ℂ) * (z - z₀)⁻¹) z₀ := by
      by_cases hk : (k : ℂ) = 0
      · simp [hk, show (fun _ : ℂ ↦ (0 : ℂ)) = 0 from rfl]
      · rw [show (fun z ↦ (k : ℂ) * (z - z₀)⁻¹) = (fun _ ↦ (k : ℂ)) * (fun x ↦ x - z₀) ^ (-1 : ℤ)
            by ext z; simp,
          meromorphicOrderAt_mul analyticAt_const.meromorphicAt
            ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-1)),
          analyticAt_const.meromorphicOrderAt_eq, analyticAt_const.analyticOrderAt_eq_zero.mpr hk,
          meromorphicOrderAt_zpow_id_sub_const]; simp
    rw [meromorphicOrderAt_congr hld]
    exact (le_min h1 ((WithTop.coe_le_coe.mpr (by norm_num) : ((-1 : ℤ) : WithTop ℤ) ≤ 0).trans
      hga.meromorphicOrderAt_nonneg)).trans (meromorphicOrderAt_add
        (analyticAt_const.meromorphicAt.mul (analyticAt_id.sub analyticAt_const).meromorphicAt.inv)
        hga.meromorphicAt)

theorem hTermL_principal_of_orders {F : ℂ → ℂ} {z₀ : ℂ} {k : ℤ} (hF : Meromorphic F)
    (hk : (k : ℂ) ≠ 0) (h1_ord : meromorphicOrderAt (fun w ↦ F w - 1) z₀ = (k : WithTop ℤ)) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A z₀ ∧
      hTermL F =ᶠ[𝓝[≠] z₀] fun z ↦ (-(k : ℂ) - 1) * (z - z₀)⁻¹ + A z := by
  have hderiv_sub : deriv (fun w ↦ F w - 1) = deriv F := funext fun _ ↦ deriv_sub_const 1
  obtain ⟨g₁, hg₁_an, hg₁0, hg₁_eq⟩ := logDeriv_principalPart (hF.deriv z₀) (by
    rw [← hderiv_sub]
    exact meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) hk h1_ord)
  obtain ⟨g₂, hg₂_an, hg₂0, hg₂_eq⟩ := logDeriv_principalPart
    ((hF.fun_sub (Meromorphic.const 1)) z₀) h1_ord
  have han : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g z₀ → g z₀ ≠ 0 → AnalyticAt ℂ (logDeriv g) z₀ :=
    fun {g} hg hg0 ↦ (show logDeriv g = fun z ↦ deriv g z / g z from funext fun z ↦
      logDeriv_apply g z) ▸ hg.deriv.div hg hg0
  refine ⟨fun z ↦ logDeriv g₁ z - 2 * logDeriv g₂ z,
    (han hg₁_an hg₁0).sub (analyticAt_const.mul (han hg₂_an hg₂0)),
    hg₁_eq.mp (hg₂_eq.mono fun z hz2 hz1 ↦ ?_)⟩
  rw [show hTermL F z = deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1) from rfl,
    ← logDeriv_apply (deriv F) z, mul_div_assoc,
    show deriv F z / (F z - 1) = logDeriv (fun w ↦ F w - 1) z by rw [logDeriv_apply, hderiv_sub],
    hz1, hz2]; simp only [Int.cast_sub, Int.cast_one]; ring

theorem poleMultiplicity_of_principal_part {H A : ℂ → ℂ} {z₀ c : ℂ}
    (hH : Meromorphic H) (hA : AnalyticAt ℂ A z₀)
    (hH_eq : H =ᶠ[𝓝[≠] z₀] fun z ↦ c * (z - z₀)⁻¹ + A z) :
    poleMultiplicity H z₀ = if c = 0 then 0 else 1 := by
  split_ifs with hc
  · have hnn : 0 ≤ meromorphicOrderAt H z₀ := by
      rw [meromorphicOrderAt_congr (hH_eq.mono fun z hz ↦ by simpa [hc] using hz)]
      exact hA.meromorphicOrderAt_nonneg
    rw [poleMultiplicity_def, divisor_apply hH.meromorphicOn (mem_univ z₀)]
    have := WithTop.untop₀_nonneg.mpr hnn; omega
  · have hord_lead : meromorphicOrderAt (fun z ↦ c * (z - z₀)⁻¹) z₀ = (-1 : ℤ) := by
      rw [show (fun z ↦ c * (z - z₀)⁻¹) = (fun _ ↦ c) * (fun x ↦ x - z₀) ^ (-1 : ℤ) by ext z; simp,
        meromorphicOrderAt_mul analyticAt_const.meromorphicAt
          ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-1)),
        analyticAt_const.meromorphicOrderAt_eq, analyticAt_const.analyticOrderAt_eq_zero.mpr hc,
        meromorphicOrderAt_zpow_id_sub_const]; simp
    have hord_H : meromorphicOrderAt H z₀ = (-1 : ℤ) :=
      (meromorphicOrderAt_congr hH_eq).trans ((meromorphicOrderAt_add_eq_left_of_lt
        hA.meromorphicAt (hord_lead ▸ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num))
          hA.meromorphicOrderAt_nonneg)).trans hord_lead)
    rw [poleMultiplicity_def, divisor_apply hH.meromorphicOn (mem_univ z₀),
      hord_H, WithTop.untop₀_coe]; rfl

theorem poleMultiplicity_hTermL_at_pole {F : ℂ → ℂ} (hF : IsTranscendental F) {z₀ : ℂ}
    (hp : 0 < poleMultiplicity F z₀) :
    poleMultiplicity (hTermL F) z₀ = if poleMultiplicity F z₀ = 1 then 0 else 1 := by
  have hp' : 0 < valueMultiplicity F ⊤ z₀ := by rwa [valueMultiplicity_top_eq_poleMultiplicity]
  set k : ℤ := -(valueMultiplicity F ⊤ z₀ : ℤ)
  obtain ⟨A, hA, hA_eq⟩ := hTermL_principal_of_orders hF.meromorphic
    (Int.cast_ne_zero.mpr (by dsimp [k]; omega))
    (meromorphicOrderAt_sub_one_at_pole hF.meromorphic hF.not_eventuallyEq_codiscrete_const hp')
  have hcoeff : -(k : ℂ) - 1 = (poleMultiplicity F z₀ : ℂ) - 1 := by
    dsimp [k]; rw [valueMultiplicity_top_eq_poleMultiplicity]; push_cast; ring
  rw [poleMultiplicity_of_principal_part (meromorphic_hTermL hF.meromorphic) hA
    (hA_eq.mono fun z hz ↦ by rw [hz, hcoeff])]
  have hiff : ((poleMultiplicity F z₀ : ℂ) - 1 = 0) ↔ poleMultiplicity F z₀ = 1 := by
    rw [sub_eq_zero]; exact_mod_cast Iff.rfl
  simp [hiff]

theorem reducedFilterDivisor_nonneg (P : ℕ → Prop) (D : Function.locallyFinsupp ℂ ℤ)
    (z : ℂ) : 0 ≤ reducedFilterDivisor P D z := by
  classical
  simp only [reducedFilterDivisor_apply]
  split_ifs <;> omega

theorem reducedFilterDivisor_ge_two_eq_one {f : ℂ → ℂ} {a : WithTop ℂ} {z : ℂ}
    (h2 : 2 ≤ valueMultiplicity f a z) :
    reducedFilterDivisor (2 ≤ ·) (targetDivisor f a) z = 1 := by
  classical
  simp only [reducedFilterDivisor_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨(valueMultiplicity_pos_iff f a z).mp (by omega),
      (valueMultiplicity_def f a z).symm ▸ h2⟩ h

theorem ord_nonneg_of_pole_zero {f : ℂ → ℂ} (hf : IsTranscendental f) {z : ℂ}
    (hp : poleMultiplicity f z = 0) : 0 ≤ meromorphicOrderAt f z := by
  rw [poleMultiplicity_def, divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)] at hp
  lift meromorphicOrderAt f z to ℤ using (hf.meromorphicOrderAt_ne_top z) with k hk
  simp only [WithTop.untop₀_coe] at hp; exact_mod_cast (by omega : 0 ≤ k)

theorem poleMultiplicity_hTermL_le_of_non_pole_non_one {F : ℂ → ℂ} {m : ℕ}
    (hF : IsTranscendental F) (β : Fin m → ℂ) (z₀ : ℂ)
    (hntop : valueMultiplicity F ⊤ z₀ = 0) (hn1 : valueMultiplicity F 1 z₀ = 0) :
    (poleMultiplicity (hTermL F) z₀ : ℤ) ≤
      reducedFilterDivisor (2 ≤ ·) (targetDivisor F 0) z₀ +
        (∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β j)) z₀) +
        nonTargetDerivDivisor F ({0, 1} ∪ Finset.image β Finset.univ) z₀ := by
  classical
  have h0_nn := reducedFilterDivisor_nonneg (2 ≤ ·) (targetDivisor F 0) z₀
  have hsumβ_nn : 0 ≤ ∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β j)) z₀ :=
    Finset.sum_nonneg fun _ _ ↦ reducedFilterDivisor_nonneg _ _ z₀
  have hntd_nn : 0 ≤ nonTargetDerivDivisor F ({0, 1} ∪ Finset.image β Finset.univ) z₀ := by
    simp only [nonTargetDerivDivisor_apply]; split_ifs <;> omega
  have hF_nn := ord_nonneg_of_pole_zero hF (by rwa [← valueMultiplicity_top_eq_poleMultiplicity])
  have hF1_ord : meromorphicOrderAt (fun w ↦ F w - 1) z₀ = 0 := by
    have hnn : 0 ≤ meromorphicOrderAt (fun w ↦ F w - 1) z₀ :=
      (meromorphicOrderAt_add (hF.meromorphic z₀) (MeromorphicAt.const (-1) z₀)).trans' <|
        le_min hF_nn (analyticAt_const (v := (-1 : ℂ))).meromorphicOrderAt_nonneg
    rw [← WithTop.coe_one, valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def,
      divisor_apply (hF.meromorphic.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z₀)]
      at hn1
    lift meromorphicOrderAt (fun w ↦ F w - 1) z₀ to ℤ using
      ord_sub_const_ne_top hF.meromorphic hF.not_eventuallyEq_codiscrete_const 1 z₀ with k hk
    have hk_nn : 0 ≤ k := WithTop.coe_le_coe.mp (by simpa [← hk] using hnn)
    simp only [WithTop.untop₀_coe] at hn1; exact_mod_cast (by omega : k = 0)
  have hTerm_ge : ∀ {k : WithTop ℤ}, k ≤ 0 →
      k ≤ meromorphicOrderAt (logDeriv (deriv F)) z₀ → k ≤ meromorphicOrderAt (hTermL F) z₀ :=
    fun hk hlog ↦ by
      have h2 : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ -(2 * deriv F z / (F z - 1))) z₀ := by
        rw [show (fun z ↦ -(2 * deriv F z / (F z - 1))) = -((2 : ℂ) • logDeriv (fun w ↦ F w - 1))
          from funext fun z ↦ by
            rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, logDeriv_apply, deriv_sub_const]; ring,
          ← meromorphicOrderAt_neg, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt two_ne_zero]
        exact meromorphicOrderAt_logDeriv_nonneg ((hF.meromorphic.fun_sub (Meromorphic.const 1)) z₀)
          hF1_ord
      rw [show hTermL F = logDeriv (deriv F) + fun z ↦ -(2 * deriv F z / (F z - 1)) from
        funext fun z ↦ by rw [Pi.add_apply, logDeriv_apply, sub_eq_add_neg]; rfl]
      exact (le_min hlog (hk.trans h2)).trans <| meromorphicOrderAt_add
        (hF.meromorphic.deriv z₀).logDeriv
        (((Meromorphic.const 2 z₀).mul (hF.meromorphic.deriv z₀)).div
          ((hF.meromorphic z₀).sub (Meromorphic.const 1 z₀))).neg
  have hd_nn : 0 ≤ meromorphicOrderAt (deriv F) z₀ := by
    obtain ⟨u, hu_an, hu_eq⟩ := (hF.meromorphic z₀).meromorphicOrderAt_nonneg_iff.mp hF_nn
    rw [meromorphicOrderAt_congr hu_eq.nhdsNE_deriv]; exact hu_an.deriv.meromorphicOrderAt_nonneg
  by_cases hd0 : meromorphicOrderAt (deriv F) z₀ = 0
  · have hpm : poleMultiplicity (hTermL F) z₀ = 0 := by
      rw [poleMultiplicity_def,
        divisor_apply (meromorphic_hTermL hF.meromorphic).meromorphicOn (mem_univ z₀)]
      have := WithTop.untop₀_nonneg.mpr (hTerm_ge le_rfl
        (meromorphicOrderAt_logDeriv_nonneg (hF.meromorphic.deriv z₀) hd0)); omega
    rw [hpm]; simp only [Nat.cast_zero]; linarith
  · have hpm_le1 : (poleMultiplicity (hTermL F) z₀ : ℤ) ≤ 1 := by
      have hneg1 := hTerm_ge (WithTop.coe_le_coe.mpr (by norm_num))
        (neg_one_le_ord_logDeriv (hF.meromorphic.deriv z₀))
      rw [poleMultiplicity_def,
        divisor_apply (meromorphic_hTermL hF.meromorphic).meromorphicOn (mem_univ z₀)]
      cases ho : meromorphicOrderAt (hTermL F) z₀ with
      | top => simp
      | coe k => rw [ho] at hneg1; have := WithTop.coe_le_coe.mp hneg1; simp; omega
    have hge2 : ∀ b : ℂ, 0 < valueMultiplicity F b z₀ → 2 ≤ valueMultiplicity F b z₀ :=
      fun b hp ↦ by
      by_contra hlt
      have h1 : valueMultiplicity F b z₀ = 1 := by omega
      have hord_b : meromorphicOrderAt (fun w ↦ F w - b) z₀ = ((1 : ℤ) : WithTop ℤ) := by
        simpa using ord_eq_of_valueMultiplicity_coe_pos hF.meromorphic
          hF.not_eventuallyEq_codiscrete_const b z₀ Nat.one_pos h1
      have hd_sub := meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ)
        (by norm_num : ((1 : ℤ) : ℂ) ≠ 0) hord_b
      rw [show deriv (fun w ↦ F w - b) = deriv F from funext fun _ ↦ deriv_sub_const b,
        sub_self] at hd_sub
      exact hd0 hd_sub
    by_cases h0 : 0 < valueMultiplicity F 0 z₀
    · have h0_eq : reducedFilterDivisor (2 ≤ ·) (targetDivisor F 0) z₀ = 1 :=
        reducedFilterDivisor_ge_two_eq_one
          (by simpa [WithTop.coe_zero] using hge2 0 (by simpa [WithTop.coe_zero] using h0))
      linarith
    · by_cases hβj : ∃ j : Fin m, 0 < valueMultiplicity F (β j) z₀
      · obtain ⟨j, hj⟩ := hβj
        have hsum_ge : 1 ≤ ∑ i : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β i)) z₀ :=
          (reducedFilterDivisor_ge_two_eq_one (hge2 (β j) hj)).symm.trans_le
            (Finset.single_le_sum (fun i _ ↦ reducedFilterDivisor_nonneg _ _ z₀)
              (Finset.mem_univ j))
        linarith
      · push Not at hβj
        have hd_div_pos : 0 < divisor (deriv F) univ z₀ := by
          rw [divisor_apply hF.meromorphic.deriv.meromorphicOn (mem_univ z₀)]
          lift meromorphicOrderAt (deriv F) z₀ to ℤ using (by
            simpa [iteratedDeriv_one] using
              hF.meromorphicOrderAt_iteratedDeriv_ne_top 1 z₀) with k hk
          have hk_nn : 0 ≤ k := WithTop.coe_le_coe.mp (by simpa [← hk] using hd_nn)
          have hk_ne : k ≠ 0 := fun h0 ↦ hd0 (by rw [h0]; rfl)
          simpa [WithTop.untop₀_coe] using (by omega : 0 < k)
        have hntd : nonTargetDerivDivisor F ({0, 1} ∪ Finset.image β Finset.univ) z₀ = 1 := by
          rw [nonTargetDerivDivisor_apply]
          split_ifs with h
          · rfl
          · refine absurd ⟨hd_div_pos, ?_, fun b hb ↦ ?_⟩ h
            · rw [divisor_apply hF.meromorphic.meromorphicOn (mem_univ z₀)]
              exact WithTop.untop₀_nonneg.mpr hF_nn
            · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_image, Finset.mem_univ, true_and] at hb
              rcases hb with (rfl | rfl) | ⟨j, rfl⟩
              · have : valueMultiplicity F 0 z₀ = 0 := by omega
                rw [← WithTop.coe_zero, valueMultiplicity_coe_eq_zeroMultiplicity,
                  zeroMultiplicity_def] at this; omega
              · rw [divisor_apply
                  (hF.meromorphic.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z₀),
                  hF1_ord]; simp
              · have hj0 : valueMultiplicity F (β j) z₀ = 0 := Nat.eq_zero_of_le_zero (hβj j)
                rw [valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def] at hj0; omega
        linarith

end RepairedLemma28

end Papers.arxiv_2009_12854
