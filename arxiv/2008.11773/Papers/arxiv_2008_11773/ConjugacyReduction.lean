module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gvozdevsky, "Commutator lengths in
   general linear group over a skew-field", arXiv:2008.11773 (v3),
   https://arxiv.org/abs/2008.11773, DOI: https://doi.org/10.1007/s10958-022-05975-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2008_11773.LinearGroupNotations
public import Papers.arxiv_2008_11773.PrescribedGauss

import PaperLib.LinearAlgebra.GeneralLinearGroup.DieudonneDeterminant
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Conjugacy Reduction of Diagonal Commutator Budgets

Section 4 (Lemma 10) of Pavel Gvozdevsky, *Commutator lengths in general linear group over
a skew-field* (`arXiv:2008.11773v3`):

1. **Steinberg LDU identity and list splitting**:
   * `exists_mul_isCommutatorProduct_of_add`: splitting a commutator product of length `a + b`
     into a product `y * z` of lengths `a` and `b`.
   * `isUnit_one_add_mul_comm`, `transvectionUnit_mul_symm_ldu_eq`: over any ring `R`, if
     `1 + ξ * ζ` is a unit then `1 + ζ * ξ` is a unit (`(1 + ζ * ξ)⁻¹ = 1 - ζ * (1 + ξ * ζ)⁻¹ * ξ`)
     and `t_{i,j}(ξ) * t_{j,i}(ζ)` factors as a lower transvection, a diagonal matrix, and an
     upper transvection.
2. **Downward induction and tuple-partition conjugacy reduction**:
   * `conjugacyReduction_step`: elementary conjugation step transferring commutator length from
     index `k + 1` to index `k` across all three adjacent-entry cases (`u₁ ∉ U_k`, `v₁ ∉ V_k`,
     and `u₁ ∈ U_k ∧ v₁ ∈ V_k`).
   * `exists_conj_elementary_eq_lower_mul_diag_mul_upper_of_lastDiag`: general tuple-partition
     conjugacy reduction starting from any prescribed Gauss decomposition
     `v₀ * diag(1, ..., 1, τ) * u₀`.
   * `exists_conj_elementary_eq_lower_mul_diag_mul_upper_of_sum_eq_width` and `lemma_conj`:
     Lemma 10, combining Egorchenkova–Gordeev prescribed Gauss decomposition with Dieudonné
     determinant membership to redistribute a commutator budget `d : Fin n → ℕ` across all `n`
     diagonal positions.

## Source correspondence

Anchored to `main.tex` (`arXiv:2008.11773v3`, Section 4, lines 521–550): Lemma 10.

## Formalization notes

The minor typographical slip `d_n ∈ ℕ₀` for `d_i ∈ ℕ₀` on `main.tex` line 521 is handled via
`d : Fin n → ℕ`; see `README.md` (`## Formalization Notes`).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2008_11773

/-! ### 1. List splitting and Steinberg LDU identity -/

section LDUAndSplitting

/-- A product of `a + b` simple commutators splits as `y * z`, where `y` is a product of `a`
commutators and `z` is a product of `b` commutators. -/
theorem exists_mul_isCommutatorProduct_of_add {G : Type*} [Group G] {a b : ℕ} {x : G}
    (hx : Group.IsCommutatorProduct (a + b) x) :
    ∃ y z : G, Group.IsCommutatorProduct a y ∧ Group.IsCommutatorProduct b z ∧ x = y * z := by
  rcases hx with ⟨l, hlen, rfl⟩
  refine ⟨((l.take a).map fun p ↦ ⁅p.1, p.2⁆).prod,
    ((l.drop a).map fun p ↦ ⁅p.1, p.2⁆).prod,
    ⟨l.take a, by simp [hlen], rfl⟩, ⟨l.drop a, by simp [hlen], rfl⟩, ?_⟩
  rw [← List.prod_append, ← List.map_append, List.take_append_drop]

private lemma one_add_mul_mul_one_sub {R : Type*} [Ring R] (ξ ζ : R) {u : Rˣ}
    (hu : (u : R) = 1 + ξ * ζ) :
    (1 + ζ * ξ) * (1 - ζ * (↑u⁻¹ : R) * ξ) = 1 ∧
      (1 - ζ * (↑u⁻¹ : R) * ξ) * (1 + ζ * ξ) = 1 := by
  refine ⟨?_, ?_⟩
  · calc
      (1 + ζ * ξ) * (1 - ζ * (↑u⁻¹ : R) * ξ)
          = (1 + ζ * ξ) * 1 - (1 + ζ * ξ) * (ζ * (↑u⁻¹ : R) * ξ) := mul_sub ..
      _ = 1 + ζ * ξ - (ζ * (↑u⁻¹ : R) * ξ + ζ * ξ * (ζ * (↑u⁻¹ : R) * ξ)) := by
            rw [mul_one, add_mul, one_mul]
      _ = 1 + ζ * ξ - ζ * ((↑u⁻¹ : R) + (ξ * ζ) * (↑u⁻¹ : R)) * ξ := by
            simp only [mul_assoc, mul_add, add_mul]
      _ = 1 + ζ * ξ - ζ * ((1 + ξ * ζ) * (↑u⁻¹ : R)) * ξ := by rw [add_mul, one_mul]
      _ = 1 + ζ * ξ - ζ * ((u : R) * (↑u⁻¹ : R)) * ξ := by rw [hu]
      _ = 1 := by simp
  · calc
      (1 - ζ * (↑u⁻¹ : R) * ξ) * (1 + ζ * ξ)
          = (1 - ζ * (↑u⁻¹ : R) * ξ) + (1 - ζ * (↑u⁻¹ : R) * ξ) * (ζ * ξ) := by
              rw [mul_add, mul_one]
      _ = 1 - ζ * (↑u⁻¹ : R) * ξ + (ζ * ξ - ζ * ((↑u⁻¹ : R) * (ξ * ζ)) * ξ) := by
            simp only [sub_mul, one_mul, mul_assoc]
      _ = 1 + ζ * ξ - ζ * ((↑u⁻¹ : R) + (↑u⁻¹ : R) * (ξ * ζ)) * ξ := by
            simp only [mul_add, add_mul, sub_eq_add_neg]; abel
      _ = 1 + ζ * ξ - ζ * ((↑u⁻¹ : R) * (1 + ξ * ζ)) * ξ := by simp only [mul_add, mul_one]
      _ = 1 + ζ * ξ - ζ * ((↑u⁻¹ : R) * (u : R)) * ξ := by rw [hu]
      _ = 1 := by simp

/-- Over any ring `R`, `1 + ζ * ξ` is a unit whenever `1 + ξ * ζ` is a unit, with inverse
`1 - ζ * (1 + ξ * ζ)⁻¹ * ξ`. -/
theorem isUnit_one_add_mul_comm {R : Type*} [Ring R] {ξ ζ : R} (h1 : IsUnit (1 + ξ * ζ)) :
    IsUnit (1 + ζ * ξ) := by
  have hm := one_add_mul_mul_one_sub ξ ζ h1.unit_spec
  exact ⟨⟨1 + ζ * ξ, 1 - ζ * (↑h1.unit⁻¹ : R) * ξ, hm.1, hm.2⟩, rfl⟩

private lemma single_mul_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (a b : ι) (c : R) (d : ι → R) :
    Matrix.single a b c * Matrix.diagonal d = Matrix.single a b (c * d b) := by
  ext p q
  rw [Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rw [h.2]
  · simp

/-- **Steinberg LDU factorization**: over any ring `R`, for `i ≠ j` and `ξ ζ : R` with
`h1 : IsUnit (1 + ξ * ζ)` and `h2 : IsUnit (1 + ζ * ξ)`,
`t_{i,j}(ξ) * t_{j,i}(ζ)` factors as
`t_{j,i}(ζ * (1 + ξ * ζ)⁻¹) * diag(i ↦ 1 + ξ * ζ, j ↦ (1 + ζ * ξ)⁻¹) * t_{i,j}((1 + ξ * ζ)⁻¹ * ξ)`.
-/
theorem transvectionUnit_mul_symm_ldu_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {i j : ι} (hij : i ≠ j) (ξ ζ : R) (h1 : IsUnit (1 + ξ * ζ)) (h2 : IsUnit (1 + ζ * ξ)) :
    TauCeti.transvectionUnit hij ξ * TauCeti.transvectionUnit hij.symm ζ =
      TauCeti.transvectionUnit hij.symm (ζ * (↑h1.unit⁻¹ : R)) *
        TauCeti.diagGL (fun p ↦ if p = i then h1.unit else if p = j then h2.unit⁻¹ else 1) *
        TauCeti.transvectionUnit hij ((↑h1.unit⁻¹ : R) * ξ) := by
  let u₁ : Rˣ := h1.unit
  let u₂ : Rˣ := h2.unit
  have hu₁ : (u₁ : R) = 1 + ξ * ζ := h1.unit_spec
  have hu₂ : (u₂ : R) = 1 + ζ * ξ := h2.unit_spec
  let d : ι → Rˣ := fun p ↦ if p = i then u₁ else if p = j then u₂⁻¹ else 1
  have hdi : (d i : R) = (u₁ : R) := by simp [d]
  have hdj : (d j : R) = (↑u₂⁻¹ : R) := by simp [d, hij.symm]
  have hu₂_inv_eq : (↑u₂⁻¹ : R) = 1 - ζ * (↑u₁⁻¹ : R) * ξ := by
    have hmul : (u₂ : R) * (1 - ζ * (↑u₁⁻¹ : R) * ξ) = 1 := by
      rw [hu₂]; exact (one_add_mul_mul_one_sub ξ ζ hu₁).1
    calc
      (↑u₂⁻¹ : R) = (↑u₂⁻¹ : R) * ((u₂ : R) * (1 - ζ * (↑u₁⁻¹ : R) * ξ)) := by
        rw [hmul, mul_one]
      _ = 1 - ζ * (↑u₁⁻¹ : R) * ξ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hsum_j : (d j : R) + ζ * (↑u₁⁻¹ : R) * ξ = 1 := by
    rw [hdj, hu₂_inv_eq, sub_add_cancel]
  have hlhs :
      ((TauCeti.transvectionUnit hij ξ * TauCeti.transvectionUnit hij.symm ζ : GL ι R) :
          Matrix ι ι R) =
        1 + Matrix.single i j ξ + Matrix.single j i ζ + Matrix.single i i (ξ * ζ) := by
    rw [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single,
      TauCeti.coe_transvectionUnit_eq_one_add_single]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_same]
    abel
  have hrhs_mid :
      ((TauCeti.diagGL d * TauCeti.transvectionUnit hij ((↑u₁⁻¹ : R) * ξ) : GL ι R) :
          Matrix ι ι R) =
        Matrix.diagonal (fun p ↦ (d p : R)) + Matrix.single i j ξ := by
    rw [Units.val_mul, TauCeti.diagGL_coe, TauCeti.coe_transvectionUnit_eq_one_add_single,
      Matrix.mul_add, Matrix.mul_one]
    have hdiag_single :
        Matrix.diagonal (fun p ↦ (d p : R)) * Matrix.single i j ((↑u₁⁻¹ : R) * ξ) =
          Matrix.single i j ξ := by
      ext p q
      rw [Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
      split_ifs with h
      · rw [← h.1, hdi, ← mul_assoc, Units.mul_inv, one_mul]
      · simp
    rw [hdiag_single]
  have hrhs :
      ((TauCeti.transvectionUnit hij.symm (ζ * (↑u₁⁻¹ : R)) *
          (TauCeti.diagGL d * TauCeti.transvectionUnit hij ((↑u₁⁻¹ : R) * ξ)) : GL ι R) :
          Matrix ι ι R) =
        1 + Matrix.single i j ξ + Matrix.single j i ζ + Matrix.single i i (ξ * ζ) := by
    rw [Units.val_mul, hrhs_mid, TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, single_mul_diagonal, Matrix.single_mul_single_same, hdi,
      mul_assoc ζ (↑u₁⁻¹ : R) (u₁ : R), Units.inv_mul, mul_one, mul_assoc ζ (↑u₁⁻¹ : R) ξ]
    have hdiag_add :
        Matrix.diagonal (fun p ↦ (d p : R)) + Matrix.single j j (ζ * ((↑u₁⁻¹ : R) * ξ)) =
          1 + Matrix.single i i (ξ * ζ) := by
      ext p q
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Matrix.single_apply, Matrix.single_apply]
      by_cases hpq : p = q
      · subst hpq
        by_cases hpi : p = i
        · subst hpi; simp [hij.symm, hdi, hu₁]
        · by_cases hpj : p = j
          · subst hpj; simpa [hij, mul_assoc] using hsum_j
          · simp [d, hpi, hpj, Ne.symm hpi, Ne.symm hpj]
      · have hi' : ¬ (i = p ∧ i = q) := fun h ↦ hpq (h.1.symm.trans h.2)
        have hj' : ¬ (j = p ∧ j = q) := fun h ↦ hpq (h.1.symm.trans h.2)
        simp [hpq, hi', hj']
    calc
      Matrix.diagonal (fun p ↦ (d p : R)) + Matrix.single i j ξ +
          (Matrix.single j i ζ + Matrix.single j j (ζ * ((↑u₁⁻¹ : R) * ξ)))
          = (Matrix.diagonal (fun p ↦ (d p : R)) + Matrix.single j j (ζ * ((↑u₁⁻¹ : R) * ξ))) +
              Matrix.single i j ξ + Matrix.single j i ζ := by abel
      _ = 1 + Matrix.single i j ξ + Matrix.single j i ζ + Matrix.single i i (ξ * ζ) := by
            rw [hdiag_add]; abel
  apply Units.ext
  rw [mul_assoc, hlhs, hrhs]

end LDUAndSplitting

/-! ### 2. Downward conjugacy reduction step -/

section ConjugacyReductionStep

private lemma isCommutatorProduct_one_const {G : Type*} [Group G] (m : ℕ) :
    Group.IsCommutatorProduct m (1 : G) :=
  (Group.isCommutatorProduct_zero_iff.mpr rfl).mono (Nat.zero_le m)

private lemma ne_adjLeft_of_lt {n : ℕ} {k : Fin (n - 1)} {p : Fin n} (hp : p.1 < k.1) :
    p ≠ adjLeft k := fun h ↦ by
  have := congrArg Fin.val h; rw [adjLeft_val] at this; omega

private lemma ne_adjRight_of_lt {n : ℕ} {k : Fin (n - 1)} {p : Fin n} (hp : p.1 < k.1) :
    p ≠ adjRight k := fun h ↦ by
  have := congrArg Fin.val h; rw [adjRight_val] at this; omega

private lemma ne_adjLeft_of_gt {n : ℕ} {k : Fin (n - 1)} {p : Fin n}
    (hp : (adjRight k).1 < p.1) : p ≠ adjLeft k := fun h ↦ by
  have := congrArg Fin.val h; rw [adjLeft_val] at this; rw [adjRight_val] at hp; omega

private lemma ne_adjRight_of_gt {n : ℕ} {k : Fin (n - 1)} {p : Fin n}
    (hp : (adjRight k).1 < p.1) : p ≠ adjRight k := fun h ↦ by
  have := congrArg Fin.val h; rw [adjRight_val] at this hp; omega

private lemma conjugacyReduction_case1 {D : Type*} [DivisionRing D] {n : ℕ}
    (k : Fin (n - 1)) (d : Fin n → ℕ)
    {v₁ u₁' : GL (Fin n) D}
    (hv₁ : v₁ ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu₁' : u₁' ∈ upperAdjZeroSubgroup D k)
    {ζ : D} (hζ : ζ ≠ 0) {ε₁ : Fin n → Dˣ}
    (hε₁_le : ∀ p : Fin n, p.1 ≤ k.1 → ε₁ p = 1)
    (hε₁_right : Group.IsCommutatorProduct
      ((∑ p : Fin n, if p.1 ≤ k.1 then d p else 0) + d (adjRight k)) (ε₁ (adjRight k))) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
        ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
          ∃ ε : Fin n → Dˣ,
            γ⁻¹ * (v₁ * TauCeti.diagGL ε₁ *
                (u₁' * TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ)) * γ =
              v * TauCeti.diagGL ε * u ∧
              (∀ p : Fin n, p.1 < k.1 → ε p = 1) ∧
              Group.IsCommutatorProduct
                (∑ p : Fin n, if p.1 ≤ k.1 then d p else 0) (ε (adjLeft k)) ∧
              Group.IsCommutatorProduct (d (adjRight k)) (ε (adjRight k)) ∧
              (∀ p : Fin n, (adjRight k).1 < p.1 → ε p = ε₁ p) := by
  let i := adjLeft k; let j := adjRight k
  have hij : i ≠ j := adjLeft_ne_adjRight k
  have hji : j ≠ i := adjRight_ne_adjLeft k
  have hlt : i < j := adjLeft_lt_adjRight k
  let S : ℕ := ∑ p : Fin n, if p.1 ≤ k.1 then d p else 0
  have hε₁_right' : Group.IsCommutatorProduct (d j + S) (ε₁ j) := by
    simpa only [Nat.add_comm] using hε₁_right
  obtain ⟨εR, θ, hεR, hθ, hsplit⟩ := exists_mul_isCommutatorProduct_of_add hε₁_right'
  let ζu : Dˣ := Units.mk0 ζ hζ
  let ξ : D := ((θ : D) - 1) * (↑ζu⁻¹ : D)
  let γ : GL (Fin n) D := TauCeti.transvectionUnit hji ξ
  have hγE : γ ∈ TauCeti.elementarySubgroup (Fin n) D :=
    TauCeti.transvectionUnit_mem_elementarySubgroup hji ξ
  have hγ_inv_mem : γ⁻¹ ∈ Matrix.lowerUnitriangularGroup (Fin n) D := by
    rw [TauCeti.transvectionUnit_inv]; exact transvectionUnit_mem_lowerUnitriangularGroup hlt (-ξ)
  have h_xi_zeta : 1 + ξ * ζ = (θ : D) := by
    change 1 + (((θ : D) - 1) * (↑ζu⁻¹ : D)) * (ζu : D) = (θ : D)
    rw [mul_assoc, Units.inv_mul, mul_one, add_sub_cancel]
  have h_zeta_xi : 1 + ζ * ξ = ((ζu * θ * ζu⁻¹ : Dˣ) : D) := by
    change 1 + (ζu : D) * (((θ : D) - 1) * (↑ζu⁻¹ : D)) = (ζu : D) * (θ : D) * (↑ζu⁻¹ : D)
    rw [sub_mul, one_mul, mul_sub, ← mul_assoc (ζu : D) (θ : D), Units.mul_inv, add_sub_cancel]
  have h1 : IsUnit (1 + ζ * ξ) := h_zeta_xi ▸ (ζu * θ * ζu⁻¹).isUnit
  have h2 : IsUnit (1 + ξ * ζ) := h_xi_zeta ▸ θ.isUnit
  have hu1_eq : h1.unit = ζu * θ * ζu⁻¹ := Units.ext (h1.unit_spec.trans h_zeta_xi)
  have hu2_eq : h2.unit = θ := Units.ext (h2.unit_spec.trans h_xi_zeta)
  have hldu := transvectionUnit_mul_symm_ldu_eq hij ζ ξ h1 h2
  let L : GL (Fin n) D := TauCeti.transvectionUnit hij.symm (ξ * (↑h1.unit⁻¹ : D))
  let d₀ : Fin n → Dˣ := fun p ↦ if p = i then h1.unit else if p = j then h2.unit⁻¹ else 1
  let D₀ : GL (Fin n) D := TauCeti.diagGL d₀
  let U₀ : GL (Fin n) D := TauCeti.transvectionUnit hij ((↑h1.unit⁻¹ : D) * ζ)
  let u₂ : GL (Fin n) D := L⁻¹ * u₁' * L
  have hu₂ : u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) D :=
    conj_inv_upperAdjZero_transvectionUnit_lower k hu₁' (ξ * (↑h1.unit⁻¹ : D))
  have hu₁'_mul_L : u₁' * L = L * u₂ := by dsimp only [u₂]; group
  let L' : GL (Fin n) D := TauCeti.diagGL ε₁ * L * (TauCeti.diagGL ε₁)⁻¹
  have hL'_mem : L' ∈ Matrix.lowerUnitriangularGroup (Fin n) D := by
    dsimp only [L', L]
    rw [TauCeti.diagGL_mul_transvectionUnit_mul_diagGL_inv ε₁ hij.symm]
    exact transvectionUnit_mem_lowerUnitriangularGroup hlt _
  have hdiag_L : TauCeti.diagGL ε₁ * L = L' * TauCeti.diagGL ε₁ := by dsimp only [L']; group
  let u₂' : GL (Fin n) D := D₀⁻¹ * u₂ * D₀
  have hu₂' : u₂' ∈ TauCeti.upperUnitriangularGroup (Fin n) D := by
    rw [show u₂' = TauCeti.diagGL d₀⁻¹ * u₂ * (TauCeti.diagGL d₀⁻¹)⁻¹ by
      dsimp only [u₂', D₀]; rw [map_inv, inv_inv]]
    exact diagGL_conj_mem_upperUnitriangularGroup d₀⁻¹ hu₂
  have hu₂_D₀ : u₂ * D₀ = D₀ * u₂' := by dsimp only [u₂']; group
  have hU₀_mem : U₀ ∈ TauCeti.upperUnitriangularGroup (Fin n) D :=
    transvectionUnit_mem_upperUnitriangularGroup hlt _
  let v : GL (Fin n) D := γ⁻¹ * v₁ * L'
  let u : GL (Fin n) D := u₂' * U₀
  let ε : Fin n → Dˣ := fun p ↦ ε₁ p * d₀ p
  have hconj_eq :
      γ⁻¹ * (v₁ * TauCeti.diagGL ε₁ * (u₁' * TauCeti.transvectionUnit hij ζ)) * γ =
        v * TauCeti.diagGL ε * u := by
    have hdiag_mul : TauCeti.diagGL ε₁ * D₀ = TauCeti.diagGL ε := by rw [← map_mul]; rfl
    calc
      γ⁻¹ * (v₁ * TauCeti.diagGL ε₁ * (u₁' * TauCeti.transvectionUnit hij ζ)) * γ
          = γ⁻¹ * v₁ * TauCeti.diagGL ε₁ * u₁' *
              (TauCeti.transvectionUnit hij ζ * TauCeti.transvectionUnit hij.symm ξ) := by
                simp only [γ, mul_assoc]
      _ = γ⁻¹ * v₁ * TauCeti.diagGL ε₁ * u₁' * (L * D₀ * U₀) := by rw [hldu]
      _ = γ⁻¹ * v₁ * TauCeti.diagGL ε₁ * (u₁' * L) * D₀ * U₀ := by simp only [mul_assoc]
      _ = γ⁻¹ * v₁ * (TauCeti.diagGL ε₁ * L) * u₂ * D₀ * U₀ := by
            rw [hu₁'_mul_L]; simp only [mul_assoc]
      _ = (γ⁻¹ * v₁ * L') * TauCeti.diagGL ε₁ * (u₂ * D₀) * U₀ := by
            rw [hdiag_L]; simp only [mul_assoc]
      _ = v * (TauCeti.diagGL ε₁ * D₀) * (u₂' * U₀) := by
            rw [hu₂_D₀]; simp only [v, mul_assoc]
      _ = v * TauCeti.diagGL ε * u := by rw [hdiag_mul]
  refine ⟨γ, hγE, v, mul_mem (mul_mem hγ_inv_mem hv₁) hL'_mem, u, mul_mem hu₂' hU₀_mem,
    ε, hconj_eq, ?_, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only [ε, d₀]
    rw [hε₁_le p (Nat.le_of_lt hp), one_mul,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_adjLeft_of_lt hp)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_adjRight_of_lt hp))]
  · have hεi : ε i = ζu * θ * ζu⁻¹ := by
      simp [ε, d₀, hε₁_le i (by simp [i]), hu1_eq]
    rw [hεi]; exact (isCommutatorProduct_conj_iff ζu).mpr hθ
  · have hεj : ε j = εR := by
      simp only [ε, d₀, hji, ↓reduceIte, hu2_eq]
      rw [show ε₁ j = εR * θ from hsplit, mul_inv_cancel_right]
    rw [hεj]; exact hεR
  · intro p hp
    dsimp only [ε, d₀]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_adjLeft_of_gt hp)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_adjRight_of_gt hp)), mul_one]

private lemma conjugacyReduction_case2 {D : Type*} [DivisionRing D] {n : ℕ}
    (k : Fin (n - 1)) (d : Fin n → ℕ)
    {v₁' u₁ : GL (Fin n) D}
    (hv₁' : v₁' ∈ lowerAdjZeroSubgroup D k)
    (hu₁ : u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    {ζ : D} (hζ : ζ ≠ 0) {ε₁ : Fin n → Dˣ}
    (hε₁_le : ∀ p : Fin n, p.1 ≤ k.1 → ε₁ p = 1)
    (hε₁_right : Group.IsCommutatorProduct
      ((∑ p : Fin n, if p.1 ≤ k.1 then d p else 0) + d (adjRight k)) (ε₁ (adjRight k))) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
        ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
          ∃ ε : Fin n → Dˣ,
            γ⁻¹ * (v₁' * TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ζ *
                TauCeti.diagGL ε₁ * u₁) * γ =
              v * TauCeti.diagGL ε * u ∧
              (∀ p : Fin n, p.1 < k.1 → ε p = 1) ∧
              Group.IsCommutatorProduct
                (∑ p : Fin n, if p.1 ≤ k.1 then d p else 0) (ε (adjLeft k)) ∧
              Group.IsCommutatorProduct (d (adjRight k)) (ε (adjRight k)) ∧
              (∀ p : Fin n, (adjRight k).1 < p.1 → ε p = ε₁ p) := by
  let i := adjLeft k; let j := adjRight k
  have hij : i ≠ j := adjLeft_ne_adjRight k
  have hji : j ≠ i := adjRight_ne_adjLeft k
  have hlt : i < j := adjLeft_lt_adjRight k
  obtain ⟨θc, εR, hθc, hεR, hsplit⟩ := exists_mul_isCommutatorProduct_of_add hε₁_right
  let ζu : Dˣ := Units.mk0 ζ hζ
  let ξ : D := (↑ζu⁻¹ : D) * ((θc : D) - 1)
  let γ : GL (Fin n) D := TauCeti.transvectionUnit hij (-ξ)
  have hγE : γ ∈ TauCeti.elementarySubgroup (Fin n) D :=
    TauCeti.transvectionUnit_mem_elementarySubgroup hij (-ξ)
  have hγ_mem_U : γ ∈ TauCeti.upperUnitriangularGroup (Fin n) D :=
    transvectionUnit_mem_upperUnitriangularGroup hlt (-ξ)
  have hγ_inv : γ⁻¹ = TauCeti.transvectionUnit hij ξ := by
    simp [γ, TauCeti.transvectionUnit_inv]
  have h_zeta_xi : 1 + ζ * ξ = (θc : D) := by
    change 1 + (ζu : D) * ((↑ζu⁻¹ : D) * ((θc : D) - 1)) = (θc : D)
    rw [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel]
  have h_xi_zeta : 1 + ξ * ζ = ((ζu⁻¹ * θc * ζu : Dˣ) : D) := by
    change 1 + ((↑ζu⁻¹ : D) * ((θc : D) - 1)) * (ζu : D) = (↑ζu⁻¹ : D) * (θc : D) * (ζu : D)
    rw [mul_sub, mul_one, sub_mul, Units.inv_mul, add_sub_cancel]
  have h1 : IsUnit (1 + ξ * ζ) := h_xi_zeta ▸ (ζu⁻¹ * θc * ζu).isUnit
  have h2 : IsUnit (1 + ζ * ξ) := h_zeta_xi ▸ θc.isUnit
  have hu1_eq : h1.unit = ζu⁻¹ * θc * ζu := Units.ext (h1.unit_spec.trans h_xi_zeta)
  have hu2_eq : h2.unit = θc := Units.ext (h2.unit_spec.trans h_zeta_xi)
  have hldu := transvectionUnit_mul_symm_ldu_eq hij ξ ζ h1 h2
  let L : GL (Fin n) D := TauCeti.transvectionUnit hij.symm (ζ * (↑h1.unit⁻¹ : D))
  let d₀ : Fin n → Dˣ := fun p ↦ if p = i then h1.unit else if p = j then h2.unit⁻¹ else 1
  let D₀ : GL (Fin n) D := TauCeti.diagGL d₀
  let U₀ : GL (Fin n) D := TauCeti.transvectionUnit hij ((↑h1.unit⁻¹ : D) * ξ)
  let v₁'' : GL (Fin n) D :=
    TauCeti.transvectionUnit hij ξ * v₁' * (TauCeti.transvectionUnit hij ξ)⁻¹
  have hv₁'' : v₁'' ∈ Matrix.lowerUnitriangularGroup (Fin n) D :=
    conj_lowerAdjZero_transvectionUnit_upper k hv₁' ξ
  have hγ_v₁' : γ⁻¹ * v₁' = v₁'' * TauCeti.transvectionUnit hij ξ := by
    dsimp only [v₁'']; rw [hγ_inv]; group
  have hL_mem : L ∈ Matrix.lowerUnitriangularGroup (Fin n) D :=
    transvectionUnit_mem_lowerUnitriangularGroup hlt _
  have hU₀_mem : U₀ ∈ TauCeti.upperUnitriangularGroup (Fin n) D :=
    transvectionUnit_mem_upperUnitriangularGroup hlt _
  let U₀' : GL (Fin n) D := (TauCeti.diagGL ε₁)⁻¹ * U₀ * TauCeti.diagGL ε₁
  have hU₀'_mem : U₀' ∈ TauCeti.upperUnitriangularGroup (Fin n) D := by
    rw [show U₀' = TauCeti.diagGL ε₁⁻¹ * U₀ * (TauCeti.diagGL ε₁⁻¹)⁻¹ by
      dsimp only [U₀']; rw [map_inv, inv_inv]]
    exact diagGL_conj_mem_upperUnitriangularGroup ε₁⁻¹ hU₀_mem
  have hU₀_diag : U₀ * TauCeti.diagGL ε₁ = TauCeti.diagGL ε₁ * U₀' := by
    dsimp only [U₀']; group
  let v : GL (Fin n) D := v₁'' * L
  let u : GL (Fin n) D := U₀' * (u₁ * γ)
  let ε : Fin n → Dˣ := fun p ↦ d₀ p * ε₁ p
  have hconj_eq :
      γ⁻¹ * (v₁' * TauCeti.transvectionUnit hij.symm ζ * TauCeti.diagGL ε₁ * u₁) * γ =
        v * TauCeti.diagGL ε * u := by
    have hdiag_mul : D₀ * TauCeti.diagGL ε₁ = TauCeti.diagGL ε := by rw [← map_mul]; rfl
    calc
      γ⁻¹ * (v₁' * TauCeti.transvectionUnit hij.symm ζ * TauCeti.diagGL ε₁ * u₁) * γ
          = (γ⁻¹ * v₁') * TauCeti.transvectionUnit hij.symm ζ *
              TauCeti.diagGL ε₁ * (u₁ * γ) := by simp only [mul_assoc]
      _ = v₁'' * (TauCeti.transvectionUnit hij ξ * TauCeti.transvectionUnit hij.symm ζ) *
            TauCeti.diagGL ε₁ * (u₁ * γ) := by rw [hγ_v₁']; simp only [mul_assoc]
      _ = v₁'' * (L * D₀ * U₀) * TauCeti.diagGL ε₁ * (u₁ * γ) := by rw [hldu]
      _ = (v₁'' * L) * D₀ * (U₀ * TauCeti.diagGL ε₁) * (u₁ * γ) := by simp only [mul_assoc]
      _ = v * (D₀ * TauCeti.diagGL ε₁) * (U₀' * (u₁ * γ)) := by
            rw [hU₀_diag]; simp only [v, mul_assoc]
      _ = v * TauCeti.diagGL ε * u := by rw [hdiag_mul]
  refine ⟨γ, hγE, v, mul_mem hv₁'' hL_mem, u, mul_mem hU₀'_mem (mul_mem hu₁ hγ_mem_U),
    ε, hconj_eq, ?_, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only [ε, d₀]
    rw [hε₁_le p (Nat.le_of_lt hp), mul_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_adjLeft_of_lt hp)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_adjRight_of_lt hp))]
  · have hεi : ε i = ζu⁻¹ * θc * ζu := by
      simp [ε, d₀, hε₁_le i (by simp [i]), hu1_eq]
    rw [hεi]; exact (isCommutatorProduct_conj_inv_iff ζu).mpr hθc
  · have hεj : ε j = εR := by
      simp only [ε, d₀, hji, ↓reduceIte, hu2_eq]
      rw [show ε₁ j = θc * εR from hsplit, inv_mul_cancel_left]
    rw [hεj]; exact hεR
  · intro p hp
    dsimp only [ε, d₀]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_adjLeft_of_gt hp)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_adjRight_of_gt hp)), one_mul]

/-- **Downward conjugacy reduction step** (Lemma 10, transition `k + 1 → k`):
given `v₁ * diag(ε₁) * u₁` where `ε₁ p = 1` for `p ≤ k` and `ε₁ (k + 1)` is a product of
`(∑_{p ≤ k} d p) + d (k + 1)` commutators, there exists `γ ∈ E(n, D)` conjugating
`v₁ * diag(ε₁) * u₁` to `v * diag(ε) * u` such that `ε p = 1` for `p < k`, `ε k` is a product
of `∑_{p ≤ k} d p` commutators, `ε (k + 1)` is a product of `d (k + 1)` commutators, and
`ε p = ε₁ p` for `k + 1 < p`. -/
theorem conjugacyReduction_step {D : Type*} [DivisionRing D] {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 1)) (d : Fin n → ℕ)
    {v₁ u₁ : GL (Fin n) D}
    (hv₁ : v₁ ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu₁ : u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    {ε₁ : Fin n → Dˣ}
    (hε₁_le : ∀ p : Fin n, p.1 ≤ k.1 → ε₁ p = 1)
    (hε₁_right : Group.IsCommutatorProduct
      ((∑ p : Fin n, if p.1 ≤ k.1 then d p else 0) + d (adjRight k)) (ε₁ (adjRight k))) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
        ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
          ∃ ε : Fin n → Dˣ,
            γ⁻¹ * (v₁ * TauCeti.diagGL ε₁ * u₁) * γ = v * TauCeti.diagGL ε * u ∧
              (∀ p : Fin n, p.1 < k.1 → ε p = 1) ∧
              Group.IsCommutatorProduct
                (∑ p : Fin n, if p.1 ≤ k.1 then d p else 0) (ε (adjLeft k)) ∧
              Group.IsCommutatorProduct (d (adjRight k)) (ε (adjRight k)) ∧
              (∀ p : Fin n, (adjRight k).1 < p.1 → ε p = ε₁ p) := by
  have _ := hn
  let i := adjLeft k; let j := adjRight k
  have hij : i ≠ j := adjLeft_ne_adjRight k
  let S : ℕ := ∑ p : Fin n, if p.1 ≤ k.1 then d p else 0
  by_cases hu₁_mem : u₁ ∈ upperAdjZeroSubgroup D k
  · by_cases hv₁_mem : v₁ ∈ lowerAdjZeroSubgroup D k
    · by_cases hε₁j : ε₁ j = 1
      · refine ⟨1, one_mem _, v₁, hv₁, u₁, hu₁, ε₁, by simp,
          fun p hp ↦ hε₁_le p (Nat.le_of_lt hp), ?_, ?_, fun _ _ ↦ rfl⟩
        · rw [hε₁_le i (by simp [i])]; exact isCommutatorProduct_one_const S
        · rw [hε₁j]; exact isCommutatorProduct_one_const (d j)
      · let t : GL (Fin n) D := TauCeti.transvectionUnit hij (1 : D)
        have htE : t ∈ TauCeti.elementarySubgroup (Fin n) D :=
          TauCeti.transvectionUnit_mem_elementarySubgroup hij 1
        let v₂ : GL (Fin n) D := t⁻¹ * v₁ * t
        have hv₂ : v₂ ∈ Matrix.lowerUnitriangularGroup (Fin n) D :=
          conj_inv_lowerAdjZero_transvectionUnit_upper k hv₁_mem 1
        let u₂' : GL (Fin n) D := t⁻¹ * u₁ * t
        have hu₂' : u₂' ∈ upperAdjZeroSubgroup D k :=
          conj_inv_upperAdjZero_transvectionUnit_upper k hu₁_mem 1
        let ζ : D := 1 - (ε₁ j : D)
        have hζ : ζ ≠ 0 := fun hz ↦ hε₁j (Units.ext (sub_eq_zero.mp hz).symm)
        let tζ : GL (Fin n) D := TauCeti.transvectionUnit hij ζ
        let u₂'' : GL (Fin n) D := tζ * u₂' * tζ⁻¹
        have hu₂'' : u₂'' ∈ upperAdjZeroSubgroup D k := by
          simpa [u₂'', tζ, TauCeti.transvectionUnit_inv] using
            conj_upperAdjZero_transvectionUnit_upper k hu₂' ζ
        have hcomm_t : (TauCeti.diagGL ε₁)⁻¹ * t⁻¹ * TauCeti.diagGL ε₁ * t = tζ := by
          have hconj_t :
              (TauCeti.diagGL ε₁)⁻¹ * t⁻¹ * TauCeti.diagGL ε₁ =
                TauCeti.transvectionUnit hij (-(ε₁ j : D)) := by
            have hi1 : (ε₁⁻¹ i : D) = 1 := by simp [hε₁_le i (by simp [i])]
            have hj1 : (↑(ε₁⁻¹ j)⁻¹ : D) = (ε₁ j : D) := by simp
            have hinv : (TauCeti.diagGL ε₁)⁻¹ * t⁻¹ * TauCeti.diagGL ε₁ =
                TauCeti.diagGL ε₁⁻¹ * TauCeti.transvectionUnit hij (-1 : D) *
                  (TauCeti.diagGL ε₁⁻¹)⁻¹ := by
              simp [t, TauCeti.transvectionUnit_inv]
            rw [hinv, TauCeti.diagGL_mul_transvectionUnit_mul_diagGL_inv ε₁⁻¹ hij (-1 : D),
              hi1, hj1, one_mul, neg_one_mul]
          rw [hconj_t, show t = TauCeti.transvectionUnit hij (1 : D) from rfl,
            transvectionUnit_mul_same]
          dsimp only [tζ, ζ]
          rw [sub_eq_add_neg, add_comm]
        have hstep_conj :
            t⁻¹ * (v₁ * TauCeti.diagGL ε₁ * u₁) * t =
              v₂ * TauCeti.diagGL ε₁ * (u₂'' * tζ) := by
          have hu_swap : tζ * u₂' = u₂'' * tζ := by dsimp only [u₂'']; group
          calc
            t⁻¹ * (v₁ * TauCeti.diagGL ε₁ * u₁) * t
                = (t⁻¹ * v₁ * t) * TauCeti.diagGL ε₁ *
                    ((TauCeti.diagGL ε₁)⁻¹ * t⁻¹ * TauCeti.diagGL ε₁ * t) * (t⁻¹ * u₁ * t) := by
                      group
            _ = v₂ * TauCeti.diagGL ε₁ * (tζ * u₂') := by
                  rw [hcomm_t]; simp only [v₂, u₂', mul_assoc]
            _ = v₂ * TauCeti.diagGL ε₁ * (u₂'' * tζ) := by rw [hu_swap]
        obtain ⟨γ₂, hγ₂E, v, hv, u, hu, ε, hγ₂_eq, h1, h2, h3, h4⟩ :=
          conjugacyReduction_case1 k d hv₂ hu₂'' hζ hε₁_le hε₁_right
        refine ⟨t * γ₂, mul_mem htE hγ₂E, v, hv, u, hu, ε, ?_, h1, h2, h3, h4⟩
        calc
          (t * γ₂)⁻¹ * (v₁ * TauCeti.diagGL ε₁ * u₁) * (t * γ₂)
              = γ₂⁻¹ * (t⁻¹ * (v₁ * TauCeti.diagGL ε₁ * u₁) * t) * γ₂ := by group
          _ = γ₂⁻¹ * (v₂ * TauCeti.diagGL ε₁ * (u₂'' * tζ)) * γ₂ := by rw [hstep_conj]
          _ = v * TauCeti.diagGL ε * u := hγ₂_eq
    · obtain ⟨v₁', hv₁', ζ, rfl⟩ := exists_lowerAdjZero_mul_transvectionUnit k hv₁
      have hζ : ζ ≠ 0 := fun hz ↦ hv₁_mem (by simpa [hz] using hv₁')
      exact conjugacyReduction_case2 k d hv₁' hu₁ hζ hε₁_le hε₁_right
  · obtain ⟨u₁', hu₁', ζ, rfl⟩ := exists_upperAdjZero_mul_transvectionUnit k hu₁
    have hζ : ζ ≠ 0 := fun hz ↦ hu₁_mem (by simpa [hz] using hu₁')
    exact conjugacyReduction_case1 k d hv₁ hu₁' hζ hε₁_le hε₁_right

end ConjugacyReductionStep

/-! ### 3. General tuple-partition theorem and Lemma 10 -/

section LemmaConj

private lemma sum_if_le_succ {n : ℕ} (d : Fin n → ℕ) (m : ℕ) (hm : m + 1 < n) :
    (∑ j : Fin n, if j.1 ≤ m + 1 then d j else 0) =
      (∑ j : Fin n, if j.1 ≤ m then d j else 0) + d ⟨m + 1, hm⟩ := by
  have hpoint : ∀ j : Fin n,
      (if j.1 ≤ m + 1 then d j else 0) =
        (if j.1 ≤ m then d j else 0) + (if j = ⟨m + 1, hm⟩ then d j else 0) := by
    intro j
    by_cases h1 : j.1 ≤ m
    · have hne : j ≠ ⟨m + 1, hm⟩ := fun h ↦ by
        have hv : j.1 = m + 1 := congrArg Fin.val h
        omega
      have h2 : j.1 ≤ m + 1 := by omega
      simp [h1, h2, hne]
    · by_cases heq : j = ⟨m + 1, hm⟩
      · subst heq; simp [h1]
      · have hne : j.1 ≠ m + 1 := fun h ↦ heq (Fin.ext h)
        have h2 : ¬ j.1 ≤ m + 1 := by omega
        simp [h1, h2, heq]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma sum_if_le_zero {n : ℕ} (d : Fin n → ℕ) (hn : 0 < n) :
    (∑ j : Fin n, if j.1 ≤ 0 then d j else 0) = d ⟨0, hn⟩ := by
  have hpoint : ∀ j : Fin n,
      (if j.1 ≤ 0 then d j else 0) = (if j = ⟨0, hn⟩ then d j else 0) := by
    intro j
    by_cases h : j = ⟨0, hn⟩
    · subst h; simp
    · have hne : j.1 ≠ 0 := fun hv ↦ h (Fin.ext hv)
      have hnot : ¬ j.1 ≤ 0 := by omega
      simp [h, hnot]
  simp_rw [hpoint, Finset.sum_ite_eq']
  simp

private lemma prod_ofFn_ite_last {G : Type*} [Monoid G] :
    ∀ (n : ℕ) (_hn : 0 < n) (τ : G),
      (List.ofFn fun i : Fin n ↦ if i.1 + 1 = n then τ else 1).prod = τ
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, τ => by simp
  | n + 2, _, τ => by
    rw [List.ofFn_succ, List.prod_cons, ite_eq_right_iff.mpr (fun h ↦ by simp at h), one_mul]
    simpa only [Fin.val_succ, Nat.add_right_cancel_iff] using
      prod_ofFn_ite_last (n + 1) (Nat.succ_pos n) τ

/-- **General tuple-partition conjugacy reduction**: starting from any prescribed Gauss
decomposition `γ₀⁻¹ * g * γ₀ = v₀ * diag(1, ..., 1, τ) * u₀` (`γ₀ ∈ E(n, D)`, `v₀ ∈ V`, `u₀ ∈ U`)
and any partition `Group.IsCommutatorProduct (∑ i, d i) τ`, there exist `γ ∈ E(n, D)`, `v ∈ V`,
`u ∈ U`, and `ε : Fin n → Dˣ` such that `γ⁻¹ * g * γ = v * diagGL ε * u` and every `ε i` is a
product of `d i` simple commutators in `Dˣ`. -/
theorem exists_conj_elementary_eq_lower_mul_diag_mul_upper_of_lastDiag
    {D : Type*} [DivisionRing D] {n : ℕ} (hn : 2 ≤ n) (g : GL (Fin n) D)
    {γ₀ v₀ u₀ : GL (Fin n) D} {τ : Dˣ}
    (hγ₀ : γ₀ ∈ TauCeti.elementarySubgroup (Fin n) D)
    (hv₀ : v₀ ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu₀ : u₀ ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    (hg : γ₀⁻¹ * g * γ₀ =
      v₀ * TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) * u₀)
    (d : Fin n → ℕ) (hτ : Group.IsCommutatorProduct (∑ i : Fin n, d i) τ) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
        ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
          ∃ ε : Fin n → Dˣ,
            γ⁻¹ * g * γ = v * TauCeti.diagGL ε * u ∧
              ∀ i : Fin n, Group.IsCommutatorProduct (d i) (ε i) := by
  have hdown : ∀ t : ℕ, t ≤ n - 1 →
      ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
        ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
          ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
            ∃ ε : Fin n → Dˣ,
              γ⁻¹ * g * γ = v * TauCeti.diagGL ε * u ∧
                (∀ i : Fin n, i.1 < n - 1 - t → ε i = 1) ∧
                Group.IsCommutatorProduct
                  (∑ j : Fin n, if j.1 ≤ n - 1 - t then d j else 0)
                  (ε ⟨n - 1 - t, by omega⟩) ∧
                (∀ i : Fin n, n - 1 - t < i.1 → Group.IsCommutatorProduct (d i) (ε i)) := by
    intro t
    induction t with
    | zero =>
      intro _
      let ε₀ : Fin n → Dˣ := fun i : Fin n ↦ if i.1 + 1 = n then τ else 1
      refine ⟨γ₀, hγ₀, v₀, hv₀, u₀, hu₀, ε₀, hg, ?_, ?_, fun _ hi ↦ absurd hi (by omega)⟩
      · intro i hi
        dsimp only [ε₀]
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      · have hsum : (∑ j : Fin n, if j.1 ≤ n - 1 - 0 then d j else 0) = ∑ j : Fin n, d j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : j.1 ≤ n - 1 := by omega
          simp only [Nat.sub_zero, hj, ↓reduceIte]
        have hε_last : ε₀ ⟨n - 1 - 0, by omega⟩ = τ := by
          have heq : n - 1 + 1 = n := by omega
          simp only [ε₀, Nat.sub_zero, heq, ↓reduceIte]
        rw [hsum, hε_last]; exact hτ
    | @succ t ih =>
      intro ht
      obtain ⟨γ₁, hγ₁, v₁, hv₁, u₁, hu₁, ε₁, hconj₁, hlt₁, hmid₁, hgt₁⟩ :=
        ih (Nat.le_of_succ_le ht)
      let m : ℕ := n - 1 - (t + 1)
      have hm_lt : m < n - 1 := by dsimp only [m]; omega
      have hsucc_eq : n - 1 - t = m + 1 := by dsimp only [m]; omega
      let k : Fin (n - 1) := ⟨m, hm_lt⟩
      have hle_k : ∀ i : Fin n, i.1 ≤ k.1 → ε₁ i = 1 := fun i hi ↦
        hlt₁ i (by simp only [k] at hi; omega)
      have hright_eq : ε₁ (adjRight k) = ε₁ ⟨n - 1 - t, by omega⟩ := by
        congr 1; exact Fin.ext (by simp [k, adjRight_val, hsucc_eq])
      have hsum_eq :
          (∑ j : Fin n, if j.1 ≤ k.1 then d j else 0) + d (adjRight k) =
            ∑ j : Fin n, if j.1 ≤ n - 1 - t then d j else 0 := by
        rw [hsucc_eq]
        have hright : adjRight k = ⟨m + 1, by omega⟩ := Fin.ext (by simp [k, adjRight_val])
        rw [hright]; exact (sum_if_le_succ d m (by omega : m + 1 < n)).symm
      have hε₁_right : Group.IsCommutatorProduct
          ((∑ j : Fin n, if j.1 ≤ k.1 then d j else 0) + d (adjRight k))
          (ε₁ (adjRight k)) := by
        rw [hsum_eq, hright_eq]; exact hmid₁
      obtain ⟨γ₂, hγ₂, v₂, hv₂, u₂, hu₂, ε₂, hconj₂, hlt₂, hleft₂, hright₂, htail₂⟩ :=
        conjugacyReduction_step hn k d hv₁ hu₁ hle_k hε₁_right
      refine ⟨γ₁ * γ₂, mul_mem hγ₁ hγ₂, v₂, hv₂, u₂, hu₂, ε₂, ?_, hlt₂, ?_, ?_⟩
      · calc
          (γ₁ * γ₂)⁻¹ * g * (γ₁ * γ₂) = γ₂⁻¹ * (γ₁⁻¹ * g * γ₁) * γ₂ := by group
          _ = γ₂⁻¹ * (v₁ * TauCeti.diagGL ε₁ * u₁) * γ₂ := by rw [hconj₁]
          _ = v₂ * TauCeti.diagGL ε₂ * u₂ := hconj₂
      · have hleft_eq : adjLeft k = ⟨m, by omega⟩ := Fin.ext (adjLeft_val k)
        have hleft_sum : (∑ j : Fin n, if j.1 ≤ m then d j else 0) =
            ∑ p : Fin n, if p.1 ≤ k.1 then d p else 0 := rfl
        rw [← hleft_eq, hleft_sum]; exact hleft₂
      · intro i hi
        by_cases heq : i.1 = m + 1
        · rw [show i = adjRight k from Fin.ext (by simp [k, adjRight_val, heq])]; exact hright₂
        · rw [htail₂ i (by simp only [adjRight_val, k]; omega)]
          exact hgt₁ i (by omega)
  obtain ⟨γ, hγ, v, hv, u, hu, ε, hconj, _, h0, hgt⟩ := hdown (n - 1) le_rfl
  refine ⟨γ, hγ, v, hv, u, hu, ε, hconj, fun i ↦ ?_⟩
  have h0_eq : n - 1 - (n - 1) = 0 := Nat.sub_self (n - 1)
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨n - 1 - (n - 1), by omega⟩ := Fin.ext (by simp only [h0_eq, hi0])
    have hsum0 : (∑ j : Fin n, if j.1 ≤ n - 1 - (n - 1) then d j else 0) =
        d ⟨n - 1 - (n - 1), by omega⟩ := by
      simpa only [h0_eq] using sum_if_le_zero d (by omega : 0 < n)
    rw [hi_eq, ← hsum0]; exact h0
  · exact hgt i (by omega)

/-- **Lemma 10** (budget-inequality form): if `2 ≤ n`, `g ∈ E(n, D) \ Z(E(n, D))`,
and `d : Fin n → ℕ` satisfies `divUnitsCommutatorWidth D ≤ ∑ i, d i`, then there exists
`γ ∈ E(n, D)` with `γ⁻¹ * g * γ = v * diagGL ε * u` (`v ∈ V`, `u ∈ U`) where each `ε i` is a
product of `d i` simple commutators in `Dˣ`. -/
theorem exists_conj_elementary_eq_lower_mul_diag_mul_upper_of_sum_eq_width
    {D : Type*} [DivisionRing D] {n : ℕ} (hn : 2 ≤ n) {g : GL (Fin n) D}
    (hgE : g ∈ TauCeti.elementarySubgroup (Fin n) D)
    (hnc : (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
      Subgroup.center (TauCeti.elementarySubgroup (Fin n) D))
    (d : Fin n → ℕ)
    (hd : divUnitsCommutatorWidth D ≤ ((∑ i : Fin n, d i : ℕ) : ℕ∞)) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
        ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
          ∃ ε : Fin n → Dˣ,
            γ⁻¹ * g * γ = v * TauCeti.diagGL ε * u ∧
              ∀ i : Fin n, Group.IsCommutatorProduct (d i) (ε i) := by
  have hg_not_Z : g ∉ Subgroup.center (GL (Fin n) D) := fun h ↦
    hnc ((center_elementarySubgroup_eq hn ⟨g, hgE⟩).mpr h)
  obtain ⟨γ₀, hγ₀, v₀, hv₀, u₀, hu₀, τ, hfac⟩ :=
    exists_conj_elementary_eq_lower_mul_lastDiag_mul_upper hn hg_not_Z
  let lastD : Fin n → Dˣ := fun i : Fin n ↦ if i.1 + 1 = n then τ else 1
  have hdiag_mem : TauCeti.diagGL lastD ∈ TauCeti.elementarySubgroup (Fin n) D := by
    have heq : v₀ * TauCeti.diagGL lastD * u₀ = γ₀⁻¹ * g * γ₀ := hfac.symm
    have heq' : TauCeti.diagGL lastD = v₀⁻¹ * (γ₀⁻¹ * g * γ₀) * u₀⁻¹ := by
      rw [← heq]; group
    rw [heq']
    exact mul_mem (mul_mem (inv_mem (lowerUnitriangularGroup_le_elementarySubgroup n D hv₀))
      (mul_mem (mul_mem (inv_mem hγ₀) hgE) hγ₀))
      (inv_mem (upperUnitriangularGroup_le_elementarySubgroup n D hu₀))
  have hprod_comm : (List.ofFn lastD).prod ∈ _root_.commutator Dˣ :=
    (Matrix.GeneralLinearGroup.diagGL_fin_mem_elementarySubgroup_iff hn lastD).mp hdiag_mem
  have hprod_eq : (List.ofFn lastD).prod = τ := prod_ofFn_ite_last n (by omega) τ
  have hτ_comm : τ ∈ _root_.commutator Dˣ := hprod_eq ▸ hprod_comm
  have hlen_le : Group.commutatorLength ⟨τ, hτ_comm⟩ ≤ ∑ i : Fin n, d i :=
    Nat.cast_le.mp (le_trans (le_divUnitsCommutatorWidth ⟨τ, hτ_comm⟩) hd)
  exact exists_conj_elementary_eq_lower_mul_diag_mul_upper_of_lastDiag
    hn g hγ₀ hv₀ hu₀ hfac d (Group.commutatorLength_le_iff.mp hlen_le)

/-- **Lemma 10** (exact partition form `∑ i, d i = c₀` when
`divUnitsCommutatorWidth D = c₀`): exact Lean formalization of Lemma 10 from `main.tex`. -/
theorem lemma_conj {D : Type*} [DivisionRing D] {n c₀ : ℕ} (hn : 2 ≤ n)
    (hc : divUnitsCommutatorWidth D = (c₀ : ℕ∞))
    {g : GL (Fin n) D} (hgE : g ∈ TauCeti.elementarySubgroup (Fin n) D)
    (hnc : (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
      Subgroup.center (TauCeti.elementarySubgroup (Fin n) D))
    (d : Fin n → ℕ) (hd : ∑ i : Fin n, d i = c₀) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
        ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
          ∃ ε : Fin n → Dˣ,
            γ⁻¹ * g * γ = v * TauCeti.diagGL ε * u ∧
              ∀ i : Fin n, Group.IsCommutatorProduct (d i) (ε i) :=
  exists_conj_elementary_eq_lower_mul_diag_mul_upper_of_sum_eq_width hn hgE hnc d
    (by rw [hd, hc])

end LemmaConj

/-! ### 4. Non-vacuity witness on `GL (Fin 2) ℚ` -/

section Witness

/-- Concrete non-vacuity check for `lemma_conj`: on `GL (Fin 2) ℚ` (where
`divUnitsCommutatorWidth ℚ = 0`), the non-central elementary commutator `⁅t₀₁(1), t₁₀(1)⁆`
admits the `d = ![0, 0]` conjugacy reduction. -/
theorem conjugacyReduction_witness_finTwo_rat :
    let h01 : (0 : Fin 2) ≠ 1 := by decide
    let g := ⁅TauCeti.transvectionUnit h01 (1 : ℚ), TauCeti.transvectionUnit h01.symm (1 : ℚ)⁆
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin 2) ℚ,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin 2) ℚ,
        ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin 2) ℚ,
          ∃ ε : Fin 2 → ℚˣ,
            γ⁻¹ * g * γ = v * TauCeti.diagGL ε * u ∧
              ∀ i : Fin 2, Group.IsCommutatorProduct 0 (ε i) := by
  intro h01 g
  obtain ⟨hgE, _, hgEC, hg_notZ⟩ :=
    commutatorElement_transvectionUnit_notMem_center (n := 2) (R := ℚ) (by decide)
  have hnc : (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin 2) ℚ) ∉
      Subgroup.center (TauCeti.elementarySubgroup (Fin 2) ℚ) := fun h ↦
    hg_notZ ((center_elementarySubgroup_eq (by decide) ⟨g, hgE⟩).mp h)
  have hwidth : divUnitsCommutatorWidth ℚ = (0 : ℕ∞) := by
    rw [divUnitsCommutatorWidth_def, Group.commutatorWidth_eq_zero_iff]
    exact ⟨⟨fun a b ↦ mul_comm a b⟩⟩
  exact lemma_conj (by decide) hwidth hgE hnc (fun _ ↦ 0) (by simp)

end Witness

end Papers.arxiv_2008_11773
