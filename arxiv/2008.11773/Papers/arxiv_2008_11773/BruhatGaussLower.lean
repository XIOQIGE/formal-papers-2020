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

import Mathlib.Tactic.Group
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

/-!
# Bruhat–Gauss Decomposition `GL(n, D) = H U V U` and Bounded Word Reductions

Section 3 Bruhat–Gauss decomposition machinery of Pavel Gvozdevsky, *Commutator lengths in general
linear group over a skew-field* (`arXiv:2008.11773v3`):

1. **Exponent bounds (`lambdaBounds`, `muBounds`, `kappaPow`, `twoUnitBound`)**:
   explicit vector bounds `λ`, `μ`, `κ^p = p μ + (4p - 1) λ`, and `2 e_k`.
2. **Adjacent transvection absorption (Lemma 1)**:
   `exists_hBounded_mul_uv_of_uv_mul_transvectionUnit_upper` and the four-case reduction
   `exists_hBounded_mul_uvu_of_uvu_mul_transvectionUnit`, together with its list-folding form
   `exists_hBounded_mul_uvu_of_uvu_mul_lowerTransvectionList`.
3. **Inductive `V`-factorization and Lemma 2**:
   adjacent lower-transvection factorization `exists_adjLowerList_of_mem_lowerUnitriangularGroup`
   with optimal multiplicity bounds, yielding `exists_hBounded_mul_uvu_of_uvuv`.
4. **Bruhat–Gauss normal form (Lemma 3)**:
   `exists_diag_mul_uvu_of_gl`, decomposing every element of `GL (Fin n) D` as `h * u₁ * v * u₂`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2008.11773v3`, Section 3, lines 331–394, 396, 411):
Lemma 1, Lemma 2, and Lemma 3.
-/

public section

namespace Papers.arxiv_2008_11773

/-! ### Diagonal exponent bounds `λ`, `μ`, `κ^p`, and `2 e_k` -/
section ExponentBounds

/-- Exponent bound `λ` (`λ_0 = 2(n - 1)`, `λ_k = 4(n - 1 - k)` for `k ≥ 1`). -/
def lambdaBounds (n : ℕ) (k : Fin (n - 1)) : ℕ :=
  if k.1 = 0 then 2 * (n - 1) else 4 * (n - 1 - k.1)

/-- Definitional unfolding of `lambdaBounds`. -/
theorem lambdaBounds_def (n : ℕ) (k : Fin (n - 1)) :
    lambdaBounds n k = if k.1 = 0 then 2 * (n - 1) else 4 * (n - 1 - k.1) := by rfl

@[simp] theorem lambdaBounds_of_val_eq_zero {n : ℕ} {k : Fin (n - 1)} (hk : k.1 = 0) :
    lambdaBounds n k = 2 * (n - 1) := by simp [lambdaBounds_def, hk]

@[simp] theorem lambdaBounds_of_pos {n : ℕ} {k : Fin (n - 1)} (hk : 0 < k.1) :
    lambdaBounds n k = 4 * (n - 1 - k.1) := by simp [lambdaBounds_def, hk.ne']

theorem lambdaBounds_zero (m : ℕ) : lambdaBounds (m + 2) ⟨0, by omega⟩ = 2 * (m + 1) := by
  rw [lambdaBounds_of_val_eq_zero rfl]; omega

theorem lambdaBounds_succ {m : ℕ} (k : Fin m) :
    lambdaBounds (m + 2) ⟨k.1 + 1, by omega⟩ = 4 * (m - k.1) := by
  rw [lambdaBounds_of_pos (Nat.succ_pos k.1)]; dsimp; omega

/-- Exponent bound `μ = (6, 3, ..., 3)` (`μ_0 = 6`, `μ_k = 3` for `k ≥ 1`). -/
def muBounds (n : ℕ) (k : Fin (n - 1)) : ℕ := if k.1 = 0 then 6 else 3

/-- Definitional unfolding of `muBounds`. -/
theorem muBounds_def (n : ℕ) (k : Fin (n - 1)) :
    muBounds n k = if k.1 = 0 then 6 else 3 := by rfl

@[simp] theorem muBounds_of_val_eq_zero {n : ℕ} {k : Fin (n - 1)} (hk : k.1 = 0) :
    muBounds n k = 6 := by simp [muBounds_def, hk]

@[simp] theorem muBounds_of_pos {n : ℕ} {k : Fin (n - 1)} (hk : 0 < k.1) :
    muBounds n k = 3 := by simp [muBounds_def, hk.ne']

theorem muBounds_zero (m : ℕ) : muBounds (m + 2) ⟨0, by omega⟩ = 6 := by
  exact muBounds_of_val_eq_zero rfl

theorem muBounds_succ {m : ℕ} (k : Fin m) :
    muBounds (m + 2) ⟨k.1 + 1, by omega⟩ = 3 :=
  muBounds_of_pos (Nat.succ_pos k.1)

/-- Iterated exponent bound `κ^p = p μ + (4 p - 1) λ`. -/
def kappaPow (n p : ℕ) (k : Fin (n - 1)) : ℕ :=
  p * muBounds n k + (4 * p - 1) * lambdaBounds n k

/-- Definitional unfolding of `kappaPow`. -/
theorem kappaPow_def (n p : ℕ) :
    kappaPow n p = fun k ↦ p * muBounds n k + (4 * p - 1) * lambdaBounds n k := by rfl

@[simp] theorem kappaPow_apply (n p : ℕ) (k : Fin (n - 1)) :
    kappaPow n p k = p * muBounds n k + (4 * p - 1) * lambdaBounds n k := by rfl

theorem kappaPow_one_apply (n : ℕ) (k : Fin (n - 1)) :
    kappaPow n 1 k = muBounds n k + 3 * lambdaBounds n k := by simp [kappaPow_apply]

theorem kappaPow_one (n : ℕ) : kappaPow n 1 = muBounds n + 3 * lambdaBounds n := by
  ext k; exact kappaPow_one_apply n k

theorem kappaPow_succ_apply {n p : ℕ} (hp : 1 ≤ p) (k : Fin (n - 1)) :
    kappaPow n (p + 1) k = kappaPow n p k + kappaPow n 1 k + lambdaBounds n k := by
  simp only [kappaPow_apply]
  have hsub1 : 4 * (p + 1) - 1 = 4 * p + 3 := by omega
  have hsub2 : 4 * p - 1 + 4 = 4 * p + 3 := by omega
  rw [hsub1, add_mul, one_mul]
  calc
    p * muBounds n k + muBounds n k + (4 * p + 3) * lambdaBounds n k
        = p * muBounds n k + muBounds n k + (4 * p - 1 + 4) * lambdaBounds n k := by rw [hsub2]
    _ = p * muBounds n k + (4 * p - 1) * lambdaBounds n k +
          (muBounds n k + 3 * lambdaBounds n k) + lambdaBounds n k := by
          rw [add_mul, show 4 * lambdaBounds n k = 3 * lambdaBounds n k + lambdaBounds n k by omega]
          omega

theorem kappaPow_succ {n p : ℕ} (hp : 1 ≤ p) :
    kappaPow n (p + 1) = kappaPow n p + kappaPow n 1 + lambdaBounds n := by
  ext k; exact kappaPow_succ_apply hp k

/-- Single-coordinate bound `2 e_k` sending `k ↦ 2` and `i ≠ k ↦ 0`. -/
def twoUnitBound {n : ℕ} (k : Fin (n - 1)) : Fin (n - 1) → ℕ :=
  fun i ↦ if i = k then 2 else 0

/-- Definitional unfolding of `twoUnitBound`. -/
theorem twoUnitBound_def {n : ℕ} (k : Fin (n - 1)) :
    twoUnitBound k = fun i ↦ if i = k then 2 else 0 := by rfl

@[simp] theorem twoUnitBound_apply {n : ℕ} (k i : Fin (n - 1)) :
    twoUnitBound k i = if i = k then 2 else 0 := by rfl

theorem twoUnitBound_self {n : ℕ} (k : Fin (n - 1)) : twoUnitBound k k = 2 := by simp

theorem twoUnitBound_of_ne {n : ℕ} {k i : Fin (n - 1)} (hik : i ≠ k) :
    twoUnitBound k i = 0 := by simp [hik]

end ExponentBounds

/-! ### Conjugation helpers and Lemma 1 -/
section UVUtLemma

private lemma exists_diagGL_inv {n : ℕ} {R : Type*} [Ring R] {h : GL (Fin n) R}
    (hh : h ∈ TauCeti.diagonalSubgroup (Fin n) R) : ∃ d : Fin n → Rˣ, TauCeti.diagGL d = h⁻¹ :=
  TauCeti.mem_diagonalSubgroup_iff_exists_diagGL.mp
    ((TauCeti.diagonalSubgroup (Fin n) R).inv_mem hh)

private lemma diag_inv_conj_mem_upper {n : ℕ} {R : Type*} [Ring R] {h u : GL (Fin n) R}
    (hh : h ∈ TauCeti.diagonalSubgroup (Fin n) R)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) R) :
    h⁻¹ * u * h ∈ TauCeti.upperUnitriangularGroup (Fin n) R := by
  obtain ⟨d, hd⟩ := exists_diagGL_inv hh
  rw [show h⁻¹ * u * h = TauCeti.diagGL d * u * (TauCeti.diagGL d)⁻¹ by rw [hd, inv_inv]]
  exact diagGL_conj_mem_upperUnitriangularGroup d hu

private lemma diag_inv_conj_mem_lower {n : ℕ} {R : Type*} [Ring R] {h v : GL (Fin n) R}
    (hh : h ∈ TauCeti.diagonalSubgroup (Fin n) R)
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) R) :
    h⁻¹ * v * h ∈ Matrix.lowerUnitriangularGroup (Fin n) R := by
  obtain ⟨d, hd⟩ := exists_diagGL_inv hh
  rw [show h⁻¹ * v * h = TauCeti.diagGL d * v * (TauCeti.diagGL d)⁻¹ by rw [hd, inv_inv]]
  exact diagGL_conj_mem_lowerUnitriangularGroup d hv

private lemma diag_inv_conj_mem_upperAdjZero {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1))
    {h u : GL (Fin n) R} (hh : h ∈ TauCeti.diagonalSubgroup (Fin n) R)
    (hu : u ∈ upperAdjZeroSubgroup R k) :
    h⁻¹ * u * h ∈ upperAdjZeroSubgroup R k := by
  obtain ⟨d, hd⟩ := exists_diagGL_inv hh
  rw [show h⁻¹ * u * h = TauCeti.diagGL d * u * (TauCeti.diagGL d)⁻¹ by rw [hd, inv_inv]]
  exact diagGL_conj_mem_upperAdjZeroSubgroup k d hu

private lemma diag_inv_conj_mem_lowerAdjZero {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1))
    {h v : GL (Fin n) R} (hh : h ∈ TauCeti.diagonalSubgroup (Fin n) R)
    (hv : v ∈ lowerAdjZeroSubgroup R k) :
    h⁻¹ * v * h ∈ lowerAdjZeroSubgroup R k := by
  obtain ⟨d, hd⟩ := exists_diagGL_inv hh
  rw [show h⁻¹ * v * h = TauCeti.diagGL d * v * (TauCeti.diagGL d)⁻¹ by rw [hd, inv_inv]]
  exact diagGL_conj_mem_lowerAdjZeroSubgroup k d hv

private lemma hAdj_pair_mem_twoUnitBound {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1))
    (ε₁ ε₂ : Rˣ) : hAdj k ε₁ * hAdj k ε₂ ∈ hBoundedSet n R (twoUnitBound k) := by
  refine mem_hBoundedSet_iff.mpr ⟨[(k, ε₁), (k, ε₂)], fun i ↦ ?_, by simp⟩
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, beq_iff_eq, Ne.symm hik]

private lemma lowerAdjZero_mul_transvection_entry {n : ℕ} {R : Type*} [Ring R]
    (k : Fin (n - 1)) {v' : GL (Fin n) R} (hv' : v' ∈ lowerAdjZeroSubgroup R k) (η : R) :
    ((v' * TauCeti.transvectionUnit (adjRight_ne_adjLeft k) η : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) (adjRight k) (adjLeft k) = η := by
  obtain ⟨hv'1, hv'2⟩ := mem_lowerAdjZeroSubgroup_iff.mp hv'
  rw [Units.val_mul, matrix_mul_transvectionUnit_apply, hv'2,
    (Matrix.LowerUnitriangularGroup.mem_iff.mp hv'1).apply_diag (adjRight k), zero_add,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]

/-- Auxiliary absorption of an upper adjacent transvection `t_{k, k+1}(ζ)` into `H_{≤ 2e_k} U V`
under the non-vanishing pivot condition `1 + v_{k+1, k} ζ ≠ 0`. -/
theorem exists_hBounded_mul_uv_of_uv_mul_transvectionUnit_upper
    {n : ℕ} {D : Type*} [DivisionRing D] (k : Fin (n - 1)) {u₁ v : GL (Fin n) D}
    (hu₁ : u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D) (ζ : D)
    (h1 : 1 + (v : Matrix (Fin n) (Fin n) D) (adjRight k) (adjLeft k) * ζ ≠ 0) :
    ∃ h ∈ hBoundedSet n D (twoUnitBound k),
      ∃ u' ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
        ∃ v' ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
          u₁ * v * TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ = h * u' * v' := by
  obtain ⟨v', hv', η, rfl⟩ := exists_lowerAdjZero_mul_transvectionUnit k hv
  have h1η : 1 + η * ζ ≠ 0 := by rwa [lowerAdjZero_mul_transvection_entry k hv' η] at h1
  by_cases hη : η = 0
  · subst hη; rw [TauCeti.transvectionUnit_zero, mul_one]
    exact ⟨1, one_mem_hBoundedSet n D _,
      u₁ * TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ,
      (TauCeti.upperUnitriangularGroup (Fin n) D).mul_mem hu₁
        (transvectionUnit_mem_upperUnitriangularGroup (adjLeft_lt_adjRight k) ζ),
      (TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ)⁻¹ * v' *
        TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ,
      conj_inv_lowerAdjZero_transvectionUnit_upper k hv' ζ, by group⟩
  · let η₀ : Dˣ := Units.mk0 η hη
    have h1u : IsUnit (1 + (η₀ : D) * ζ) := isUnit_iff_ne_zero.mpr h1η
    let w := (isUnit_inv_add η₀ ζ h1u).unit
    let ζ' : D := (1 + ζ * (η₀ : D)) * ζ
    let η' : D := ↑h1u.unit⁻¹ * (η₀ : D)
    have hstein := transvectionUnit_mul_symm_eq (adjRight_ne_adjLeft k) η₀ ζ h1u
    rw [show (adjRight_ne_adjLeft k) = (adjLeft_ne_adjRight k).symm from rfl,
      hMat_symm (adjLeft_ne_adjRight k), hMat_symm (adjLeft_ne_adjRight k),
      ← hAdj_def, ← hAdj_def] at hstein
    let h := hAdj k η₀⁻¹ * hAdj k w⁻¹
    have hh : h ∈ hBoundedSet n D (twoUnitBound k) := hAdj_pair_mem_twoUnitBound k η₀⁻¹ w⁻¹
    have hhD : h ∈ TauCeti.diagonalSubgroup (Fin n) D := hBoundedSet_subset_diagonalSubgroup _ hh
    let u₁' := h⁻¹ * u₁ * h
    let v'' := h⁻¹ * v' * h
    let v''' := (TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ')⁻¹ * v'' *
      TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ'
    refine ⟨h, hh, u₁' * TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ',
      (TauCeti.upperUnitriangularGroup (Fin n) D).mul_mem (diag_inv_conj_mem_upper hhD hu₁)
        (transvectionUnit_mem_upperUnitriangularGroup (adjLeft_lt_adjRight k) ζ'),
      v''' * TauCeti.transvectionUnit (adjRight_ne_adjLeft k) η',
      (Matrix.lowerUnitriangularGroup (Fin n) D).mul_mem
        (conj_inv_lowerAdjZero_transvectionUnit_upper k (diag_inv_conj_mem_lowerAdjZero k hhD hv')
          ζ')
        (transvectionUnit_mem_lowerUnitriangularGroup (adjLeft_lt_adjRight k) η'), ?_⟩
    rw [← mul_assoc u₁ v', mul_assoc (u₁ * v'),
      show TauCeti.transvectionUnit (adjRight_ne_adjLeft k) η =
        TauCeti.transvectionUnit (adjRight_ne_adjLeft k) (η₀ : D) from rfl, hstein]
    dsimp only [u₁', v'', v''', h, w, ζ', η']; group

/-- **Lemma 1**: `U V U t_{k+1, k}(ξ) ⊆ H_{≤ 2e_k} U V U`. -/
theorem exists_hBounded_mul_uvu_of_uvu_mul_transvectionUnit
    {n : ℕ} {D : Type*} [DivisionRing D] (k : Fin (n - 1)) {u₁ v u₂ : GL (Fin n) D}
    (hu₁ : u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu₂ : u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) D) (ξ : D) :
    ∃ h ∈ hBoundedSet n D (twoUnitBound k),
      ∃ u₁' ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
        ∃ v' ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
          ∃ u₂' ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
            u₁ * v * u₂ * TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ =
              h * u₁' * v' * u₂' := by
  obtain ⟨u₂', hu₂', ζ, rfl⟩ := exists_upperAdjZero_mul_transvectionUnit k hu₂
  by_cases hζ : ζ = 0
  · subst hζ; rw [TauCeti.transvectionUnit_zero, mul_one]
    exact ⟨1, one_mem_hBoundedSet n D _, u₁, hu₁,
      v * TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ,
      (Matrix.lowerUnitriangularGroup (Fin n) D).mul_mem hv
        (transvectionUnit_mem_lowerUnitriangularGroup (adjLeft_lt_adjRight k) ξ),
      (TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ)⁻¹ * u₂' *
        TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ,
      conj_inv_upperAdjZero_transvectionUnit_lower k hu₂' ξ, by group⟩
  · by_cases h1 : 1 + ζ * ξ ≠ 0
    · let ζ₀ : Dˣ := Units.mk0 ζ hζ
      have h1u : IsUnit (1 + (ζ₀ : D) * ξ) := isUnit_iff_ne_zero.mpr h1
      let w := (isUnit_inv_add ζ₀ ξ h1u).unit
      let ξ' : D := (1 + ξ * (ζ₀ : D)) * ξ
      let ζ' : D := ↑h1u.unit⁻¹ * (ζ₀ : D)
      have hstein := transvectionUnit_mul_symm_eq (adjLeft_ne_adjRight k) ζ₀ ξ h1u
      simp only [← hAdj_def] at hstein
      let h := hAdj k ζ₀ * hAdj k w
      have hh : h ∈ hBoundedSet n D (twoUnitBound k) := hAdj_pair_mem_twoUnitBound k ζ₀ w
      have hhD : h ∈ TauCeti.diagonalSubgroup (Fin n) D := hBoundedSet_subset_diagonalSubgroup _ hh
      let u₁' := h⁻¹ * u₁ * h
      let v' := h⁻¹ * v * h
      let u₂'' := h⁻¹ * u₂' * h
      let u₃ := (TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ')⁻¹ * u₂'' *
        TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ'
      refine ⟨h, hh, u₁', diag_inv_conj_mem_upper hhD hu₁,
        v' * TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ',
        (Matrix.lowerUnitriangularGroup (Fin n) D).mul_mem (diag_inv_conj_mem_lower hhD hv)
          (transvectionUnit_mem_lowerUnitriangularGroup (adjLeft_lt_adjRight k) ξ'),
        u₃ * TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ',
        (TauCeti.upperUnitriangularGroup (Fin n) D).mul_mem
          (conj_inv_upperAdjZero_transvectionUnit_lower k
            (diag_inv_conj_mem_upperAdjZero k hhD hu₂') ξ')
          (transvectionUnit_mem_upperUnitriangularGroup (adjLeft_lt_adjRight k) ζ'), ?_⟩
      rw [← mul_assoc (u₁ * v) u₂', mul_assoc (u₁ * v * u₂'),
        show TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ =
          TauCeti.transvectionUnit (adjLeft_ne_adjRight k) (ζ₀ : D) from rfl, hstein]
      dsimp only [u₁', v', u₂'', u₃, h, w, ξ', ζ']; group
    · by_cases h2 : 1 + (v : Matrix (Fin n) (Fin n) D) (adjRight k) (adjLeft k) * ζ ≠ 0
      · obtain ⟨h, hh, u₁', hu₁', v', hv', huvz⟩ :=
          exists_hBounded_mul_uv_of_uv_mul_transvectionUnit_upper k hu₁ hv ζ h2
        let u₂'' := (TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ)⁻¹ * u₂' *
          TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ
        let u₂''' := (TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ)⁻¹ * u₂'' *
          TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ
        refine ⟨h, hh, u₁', hu₁',
          v' * TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ,
          (Matrix.lowerUnitriangularGroup (Fin n) D).mul_mem hv'
            (transvectionUnit_mem_lowerUnitriangularGroup (adjLeft_lt_adjRight k) ξ),
          u₂''', conj_inv_upperAdjZero_transvectionUnit_lower k
            (conj_inv_upperAdjZero_transvectionUnit_upper k hu₂' ζ) ξ, ?_⟩
        have hstep : u₁ * v * (u₂' * TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ) *
            TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ =
          (u₁ * v * TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ) * u₂'' *
            TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ := by dsimp only [u₂'']; group
        rw [hstep, huvz]; dsimp only [u₂''']; group
      · push Not at h1 h2
        obtain ⟨v', hv', η, rfl⟩ := exists_lowerAdjZero_mul_transvectionUnit k hv
        have hηζ : 1 + η * ζ = 0 := by rwa [lowerAdjZero_mul_transvection_entry k hv' η] at h2
        have hξ : ξ ≠ 0 := fun hξ0 ↦ by simp [hξ0] at h1
        let ξ₀ : Dˣ := Units.mk0 ξ hξ
        have hζ_eq : ζ = -(↑ξ₀⁻¹ : D) := by
          have hmul := congrArg (· * (↑ξ₀⁻¹ : D)) (eq_neg_of_add_eq_zero_right h1)
          rwa [show (ξ : D) = (ξ₀ : D) from rfl, mul_assoc, Units.mul_inv, mul_one,
            neg_one_mul] at hmul
        have hη_eq : η = (ξ₀ : D) := by
          have hmul : η * (-(↑ξ₀⁻¹ : D)) = -1 := hζ_eq ▸ eq_neg_of_add_eq_zero_right hηζ
          have hmul' := congrArg (· * (ξ₀ : D)) (by simpa [mul_neg] using neg_inj.mpr hmul)
          rwa [mul_assoc, inv_mul_cancel₀ ξ₀.ne_zero, mul_one, one_mul] at hmul'
        have hweyl := weylTransvection_eq_symm_inv (adjRight_ne_adjLeft k) ξ₀
        let u₂'' := (TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ)⁻¹ * u₂' *
          TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ
        let u₂''' := (TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ)⁻¹ * u₂'' *
          TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ
        let v'' := (TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ)⁻¹ * v' *
          TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ
        refine ⟨1, one_mem_hBoundedSet n D _,
          u₁ * TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ,
          (TauCeti.upperUnitriangularGroup (Fin n) D).mul_mem hu₁
            (transvectionUnit_mem_upperUnitriangularGroup (adjLeft_lt_adjRight k) ζ),
          v'' * TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ,
          (Matrix.lowerUnitriangularGroup (Fin n) D).mul_mem
            (conj_inv_lowerAdjZero_transvectionUnit_upper k hv' ζ)
            (transvectionUnit_mem_lowerUnitriangularGroup (adjLeft_lt_adjRight k) ξ),
          TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ * u₂''',
          (TauCeti.upperUnitriangularGroup (Fin n) D).mul_mem
            (transvectionUnit_mem_upperUnitriangularGroup (adjLeft_lt_adjRight k) ζ)
            (conj_inv_upperAdjZero_transvectionUnit_lower k
              (conj_inv_upperAdjZero_transvectionUnit_upper k hu₂' ζ) ξ), ?_⟩
        have hre : u₁ * (v' * TauCeti.transvectionUnit (adjRight_ne_adjLeft k) η) *
            (u₂' * TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ) *
            TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ =
          u₁ * v' * (TauCeti.transvectionUnit (adjRight_ne_adjLeft k) η *
            TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ *
            TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ξ) * u₂''' := by
          dsimp only [u₂''', u₂'']; group
        rw [hre, hη_eq, hζ_eq]
        change u₁ * v' * (TauCeti.transvectionUnit (adjRight_ne_adjLeft k) (ξ₀ : D) *
            TauCeti.transvectionUnit (adjLeft_ne_adjRight k) (-(↑ξ₀⁻¹ : D)) *
            TauCeti.transvectionUnit (adjRight_ne_adjLeft k) (ξ₀ : D)) * u₂''' = _
        rw [hweyl]
        have hξv : (ξ₀ : D) = ξ := rfl
        rw [hξv, ← hζ_eq]; dsimp only [v'', u₂''', u₂'']; group

/-- List-folding form of Lemma 1 for any product of adjacent lower transvections. -/
theorem exists_hBounded_mul_uvu_of_uvu_mul_lowerTransvectionList
    {n : ℕ} {D : Type*} [DivisionRing D] (L : List (Fin (n - 1) × D)) :
    ∀ {u₁ v u₂ : GL (Fin n) D},
      u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D →
      v ∈ Matrix.lowerUnitriangularGroup (Fin n) D →
      u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) D →
      ∃ h ∈ hBoundedSet n D (fun i ↦ 2 * L.countP (fun p ↦ p.1 == i)),
        ∃ u₁' ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
          ∃ v' ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
            ∃ u₂' ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
              u₁ * v * u₂ *
                (L.map fun p ↦ TauCeti.transvectionUnit (adjRight_ne_adjLeft p.1) p.2).prod =
                h * u₁' * v' * u₂' := by
  induction L with
  | nil =>
    intro u₁ v u₂ hu₁ hv hu₂; exact ⟨1, one_mem_hBoundedSet n D _, u₁, hu₁, v, hv, u₂, hu₂, by simp⟩
  | cons hd tl ih =>
    intro u₁ v u₂ hu₁ hv hu₂; rcases hd with ⟨k, ξ⟩
    obtain ⟨h₁, hh₁, u₁', hu₁', v', hv', u₂', hu₂', hstep⟩ :=
      exists_hBounded_mul_uvu_of_uvu_mul_transvectionUnit k hu₁ hv hu₂ ξ
    obtain ⟨h₂, hh₂, u₁'', hu₁'', v'', hv'', u₂'', hu₂'', hrest⟩ := ih hu₁' hv' hu₂'
    have hh : h₁ * h₂ ∈ hBoundedSet n D
        (fun i ↦ 2 * ((k, ξ) :: tl).countP (fun p ↦ p.1 == i)) := by
      refine hBoundedSet_mono (fun i ↦ ?_) (mul_mem_hBoundedSet hh₁ hh₂)
      simp only [Pi.add_apply, twoUnitBound_apply, List.countP_cons]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, beq_self_eq_true]; omega
      · simp [hik, beq_iff_eq, Ne.symm hik]
    refine ⟨h₁ * h₂, hh, u₁'', hu₁'', v'', hv'', u₂'', hu₂'', ?_⟩
    rw [List.map_cons, List.prod_cons, ← mul_assoc (u₁ * v * u₂), hstep]
    have hre : h₁ * u₁' * v' * u₂' *
        (tl.map fun p ↦ TauCeti.transvectionUnit (adjRight_ne_adjLeft p.1) p.2).prod =
      h₁ * (u₁' * v' * u₂' *
        (tl.map fun p ↦ TauCeti.transvectionUnit (adjRight_ne_adjLeft p.1) p.2).prod) := by group
    rw [hre, hrest]; group

end UVUtLemma

/-! ### Inductive `V`-factorization and Lemmas 2 and 3 -/
section UVUVAndGLisHUVU

private def adjLowerListProd {n : ℕ} {R : Type*} [Ring R] (L : List (Fin (n - 1) × R)) :
    GL (Fin n) R :=
  (L.map fun p ↦ TauCeti.transvectionUnit (adjRight_ne_adjLeft p.1) p.2).prod

private lemma adjLowerListProd_cons {n : ℕ} {R : Type*} [Ring R] (p : Fin (n - 1) × R)
    (L : List (Fin (n - 1) × R)) :
    adjLowerListProd (p :: L) =
      TauCeti.transvectionUnit (adjRight_ne_adjLeft p.1) p.2 * adjLowerListProd L := by
  simp [adjLowerListProd]

private lemma adjLowerListProd_append {n : ℕ} {R : Type*} [Ring R]
    (L₁ L₂ : List (Fin (n - 1) × R)) :
    adjLowerListProd (L₁ ++ L₂) = adjLowerListProd L₁ * adjLowerListProd L₂ := by
  simp [adjLowerListProd]

private lemma adjLowerListProd_mem_lowerUnitriangularGroup {n : ℕ} {R : Type*} [Ring R]
    (L : List (Fin (n - 1) × R)) :
    adjLowerListProd L ∈ Matrix.lowerUnitriangularGroup (Fin n) R := by
  induction L with
  | nil => exact (Matrix.lowerUnitriangularGroup (Fin n) R).one_mem
  | cons p tl ih =>
    rw [adjLowerListProd_cons]
    exact (Matrix.lowerUnitriangularGroup (Fin n) R).mul_mem
      (transvectionUnit_mem_lowerUnitriangularGroup (adjLeft_lt_adjRight p.1) p.2) ih

private lemma adjLowerListProd_map_castSucc {m : ℕ} {R : Type*} [Ring R]
    (L : List (Fin (m + 1) × R)) :
    adjLowerListProd (n := m + 3) (L.map (Prod.map Fin.castSucc id)) =
      TauCeti.stabilizeGL R (Nat.le_succ (m + 2)) (adjLowerListProd (n := m + 2) L) := by
  induction L with
  | nil => simp [adjLowerListProd]
  | cons p tl ih =>
    rcases p with ⟨k, c⟩
    rw [List.map_cons, adjLowerListProd_cons, adjLowerListProd_cons, map_mul, ih]
    dsimp only [Prod.map_fst, Prod.map_snd]
    congr 1
    rw [TauCeti.stabilizeGL_transvectionUnit (Nat.le_succ (m + 2)) (adjRight_ne_adjLeft k) c]
    have hcongr : ∀ {i₁ i₂ j₁ j₂ : Fin (m + 3)} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂),
        i₁ = i₂ → j₁ = j₂ →
        TauCeti.transvectionUnit h₁ c = TauCeti.transvectionUnit h₂ c := by
      rintro i _ j _ _ _ rfl rfl; rfl
    exact hcongr _ _ (Fin.ext (by simp)) (Fin.ext (by simp))

private def rowFillList {R : Type*} [Ring R] :
    (m : ℕ) → (Fin (m + 1) → R) → List (Fin (m + 1) × R)
  | 0, r => [(0, r 0)]
  | m + 1, r =>
    (Fin.last (m + 1), (1 : R)) ::
      ((rowFillList m (fun j ↦ r j.castSucc)).map (Prod.map Fin.castSucc id) ++
        [(Fin.last (m + 1), r (Fin.last (m + 1)) - 1)])

private lemma rowFillList_countP {R : Type*} [Ring R] :
    ∀ (m : ℕ) (r : Fin (m + 1) → R) (k : Fin (m + 1)),
      (rowFillList m r).countP (fun p ↦ p.1 == k) = if k.1 = 0 then 1 else 2
  | 0, r, k => by rw [Fin.eq_zero k]; simp [rowFillList]
  | m + 1, r, k => by
    simp only [rowFillList, List.countP_cons, List.countP_append, List.countP_map,
      Function.comp_def]
    induction k using Fin.lastCases with
    | last =>
      have hmid : (rowFillList m (fun j ↦ r j.castSucc)).countP
          (fun x ↦ (Prod.map Fin.castSucc id x).1 == Fin.last (m + 1)) = 0 :=
        List.countP_eq_zero.mpr fun p _ hp ↦ (Fin.castSucc_lt_last p.1).ne
          (by simp only [Prod.map_fst, beq_iff_eq] at hp; exact hp)
      rw [hmid]; simp [Fin.val_last]
    | cast j =>
      have hne : Fin.last (m + 1) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      have hmid : (rowFillList m (fun i ↦ r i.castSucc)).countP
          (fun x ↦ (Prod.map Fin.castSucc id x).1 == j.castSucc) =
          (rowFillList m (fun i ↦ r i.castSucc)).countP (fun x ↦ x.1 == j) :=
        List.countP_congr fun x _ ↦ by simp [Fin.castSucc_inj]
      rw [hmid, rowFillList_countP m _ j]
      simp [hne, beq_iff_eq]

private lemma rowFillList_last_row {R : Type*} [Ring R] :
    ∀ (m : ℕ) (r : Fin (m + 1) → R) (j : Fin (m + 1)),
      ((adjLowerListProd (n := m + 2) (rowFillList m r) : GL (Fin (m + 2)) R) :
        Matrix (Fin (m + 2)) (Fin (m + 2)) R) (Fin.last (m + 1)) j.castSucc = r j
  | 0, r, j => by rw [Fin.eq_zero j]; simp [adjLowerListProd, rowFillList]
  | m + 1, r, j => by
    let r' : Fin (m + 1) → R := fun i ↦ r i.castSucc
    let G' : GL (Fin (m + 2)) R := adjLowerListProd (n := m + 2) (rowFillList m r')
    let S : GL (Fin (m + 3)) R := TauCeti.stabilizeGL R (Nat.le_succ (m + 2)) G'
    let t1 := TauCeti.transvectionUnit
      (adjRight_ne_adjLeft (n := m + 3) (Fin.last (m + 1))) (1 : R)
    let t2 := TauCeti.transvectionUnit (adjRight_ne_adjLeft (n := m + 3) (Fin.last (m + 1)))
      (r (Fin.last (m + 1)) - 1)
    have hG_eq : adjLowerListProd (n := m + 3) (rowFillList (m + 1) r) = t1 * S * t2 := by
      rw [rowFillList, adjLowerListProd_cons, adjLowerListProd_append,
        adjLowerListProd_map_castSucc, ← mul_assoc]
      simp [adjLowerListProd, t1, t2, S, G', r']
    have hG'_mem : G' ∈ Matrix.lowerUnitriangularGroup (Fin (m + 2)) R :=
      adjLowerListProd_mem_lowerUnitriangularGroup _
    have ht1S_apply (q : Fin (m + 3)) :
        ((t1 * S : GL (Fin (m + 3)) R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R)
          (Fin.last (m + 2)) q =
        (S : Matrix (Fin (m + 3)) (Fin (m + 3)) R) (Fin.last (m + 2)) q +
          (S : Matrix (Fin (m + 3)) (Fin (m + 3)) R)
            (adjLeft (n := m + 3) (Fin.last (m + 1))) q := by
      rw [Units.val_mul, transvectionUnit_mul_matrix_apply]; simp [adjRight_succ, one_mul]
    have ht1S_last : ((t1 * S : GL (Fin (m + 3)) R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R)
        (Fin.last (m + 2)) (Fin.last (m + 2)) = 1 := by
      rw [ht1S_apply]; simp [S, TauCeti.coe_stabilizeGL_apply, Fin.ext_iff]
    have ht1S_cast (q : Fin (m + 2)) :
        ((t1 * S : GL (Fin (m + 3)) R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R)
          (Fin.last (m + 2)) q.castSucc =
        (G' : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (Fin.last (m + 1)) q := by
      rw [ht1S_apply]
      have hS1 : (S : Matrix (Fin (m + 3)) (Fin (m + 3)) R) (Fin.last (m + 2)) q.castSucc = 0 := by
        simp [S, TauCeti.coe_stabilizeGL_apply, Fin.ext_iff, q.isLt.ne']
      have hS2 : (S : Matrix (Fin (m + 3)) (Fin (m + 3)) R)
          (adjLeft (n := m + 3) (Fin.last (m + 1))) q.castSucc =
          (G' : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (Fin.last (m + 1)) q := by
        simp only [S, TauCeti.coe_stabilizeGL_apply, adjLeft_val, Fin.val_last, Fin.val_castSucc,
          q.isLt, and_self, ↓reduceDIte, Nat.lt_succ_self]; rfl
      rw [hS1, hS2, zero_add]
    have hR_last : adjRight (n := m + 3) (Fin.last (m + 1)) = Fin.last (m + 2) := by ext; simp
    rw [hG_eq, Units.val_mul, matrix_mul_transvectionUnit_apply, ht1S_cast j]
    induction j using Fin.lastCases with
    | last =>
      have heq : (Fin.last (m + 1)).castSucc = adjLeft (n := m + 3) (Fin.last (m + 1)) := by
        ext; simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), hR_last, ht1S_last, one_mul,
        (Matrix.LowerUnitriangularGroup.mem_iff.mp hG'_mem).apply_diag (Fin.last (m + 1))]
      simp
    | cast k =>
      have hne : k.castSucc.castSucc ≠ adjLeft (n := m + 3) (Fin.last (m + 1)) := fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, adjLeft_val, Fin.val_last] at hv; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
      exact rowFillList_last_row m r' k

private lemma exists_adjLowerList_succ {R : Type*} [Ring R] :
    ∀ (m : ℕ) (v : GL (Fin (m + 2)) R),
      v ∈ Matrix.lowerUnitriangularGroup (Fin (m + 2)) R →
      ∃ L : List (Fin (m + 1) × R),
        (∀ k : Fin (m + 1),
          L.countP (fun p ↦ p.1 == k) ≤ if k.1 = 0 then m + 1 else 2 * (m + 1 - k.1)) ∧
        adjLowerListProd (n := m + 2) L = v
  | 0, v, hv => by
    let r : Fin 1 → R := fun _ ↦ (v : Matrix (Fin 2) (Fin 2) R) 1 0
    refine ⟨rowFillList 0 r, fun k ↦ by rw [Fin.eq_zero k]; simp [rowFillList_countP], ?_⟩
    apply Units.ext
    exact (Matrix.LowerUnitriangularGroup.mem_iff.mp
      (adjLowerListProd_mem_lowerUnitriangularGroup (rowFillList 0 r))).ext
      (Matrix.LowerUnitriangularGroup.mem_iff.mp hv) fun i j hji ↦ by
        have hji' : j.1 < i.1 := hji
        have hi : i = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
        have hj : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hi hj; exact rowFillList_last_row 0 r 0
  | m + 1, v, hv => by
    let r : Fin (m + 2) → R := fun j ↦
      (v : Matrix (Fin (m + 3)) (Fin (m + 3)) R) (Fin.last (m + 2)) j.castSucc
    let L₀ := rowFillList (m + 1) r
    let G : GL (Fin (m + 3)) R := adjLowerListProd (n := m + 3) L₀
    have hG_mem : G ∈ Matrix.lowerUnitriangularGroup (Fin (m + 3)) R :=
      adjLowerListProd_mem_lowerUnitriangularGroup _
    let w : GL (Fin (m + 3)) R := v * G⁻¹
    have hw_mem : w ∈ Matrix.lowerUnitriangularGroup (Fin (m + 3)) R :=
      (Matrix.lowerUnitriangularGroup (Fin (m + 3)) R).mul_mem hv
        ((Matrix.lowerUnitriangularGroup (Fin (m + 3)) R).inv_mem hG_mem)
    have hrow_eq : ∀ p : Fin (m + 3),
        (v : Matrix (Fin (m + 3)) (Fin (m + 3)) R) (Fin.last (m + 2)) p =
          (G : Matrix (Fin (m + 3)) (Fin (m + 3)) R) (Fin.last (m + 2)) p := fun p ↦ by
      induction p using Fin.lastCases with
      | last =>
        rw [(Matrix.LowerUnitriangularGroup.mem_iff.mp hv).apply_diag,
          (Matrix.LowerUnitriangularGroup.mem_iff.mp hG_mem).apply_diag]
      | cast j => exact (rowFillList_last_row (m + 1) r j).symm
    have hw_last_row : ∀ q : Fin (m + 3),
        (w : Matrix (Fin (m + 3)) (Fin (m + 3)) R) (Fin.last (m + 2)) q =
          if q = Fin.last (m + 2) then 1 else 0 := fun q ↦ by
      dsimp only [w]; rw [Units.val_mul, Matrix.mul_apply]
      calc
        ∑ p : Fin (m + 3), (v : Matrix (Fin (m + 3)) (Fin (m + 3)) R) (Fin.last (m + 2)) p *
            ((G⁻¹ : GL (Fin (m + 3)) R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R) p q
            = ∑ p : Fin (m + 3), (G : Matrix (Fin (m + 3)) (Fin (m + 3)) R) (Fin.last (m + 2)) p *
                ((G⁻¹ : GL (Fin (m + 3)) R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R) p q :=
              Finset.sum_congr rfl fun p _ ↦ by rw [hrow_eq p]
        _ = ((G * G⁻¹ : GL (Fin (m + 3)) R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R)
              (Fin.last (m + 2)) q := by rw [Units.val_mul, Matrix.mul_apply]
        _ = if q = Fin.last (m + 2) then 1 else 0 := by
              rw [mul_inv_cancel, Units.val_one, Matrix.one_apply]; simp [eq_comm]
    let wSubMat : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
      (w : Matrix (Fin (m + 3)) (Fin (m + 3)) R).submatrix Fin.castSucc Fin.castSucc
    have hwSubMat_mem : wSubMat.IsLowerUnitriangular := (Matrix.isLowerUnitriangular_def _).mpr
      ⟨fun i j hij ↦ (Matrix.LowerUnitriangularGroup.mem_iff.mp hw_mem).isLowerTriangular
        (Fin.castSucc_lt_castSucc_iff.mpr hij),
        fun i ↦ (Matrix.LowerUnitriangularGroup.mem_iff.mp hw_mem).apply_diag i.castSucc⟩
    let wSub : GL (Fin (m + 2)) R := hwSubMat_mem.toGL
    have hw_eq_stab : TauCeti.stabilizeGL R (Nat.le_succ (m + 2)) wSub = w := by
      ext i j; rw [TauCeti.coe_stabilizeGL_apply]
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          simp [(Matrix.LowerUnitriangularGroup.mem_iff.mp hw_mem).apply_diag (Fin.last (m + 2))]
        | cast q =>
          have h0 : ¬ ((Fin.last (m + 2) : Fin (m + 3)).1 < m + 2 ∧ q.castSucc.1 < m + 2) := by
            simp
          rw [dite_eq_right_iff.mpr (fun h ↦ absurd h h0), Matrix.one_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_lt_last q).ne'),
            hw_last_row q.castSucc,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_lt_last q).ne)]
      | cast p =>
        induction j using Fin.lastCases with
        | last =>
          have h0 : ¬ (p.castSucc.1 < m + 2 ∧ (Fin.last (m + 2) : Fin (m + 3)).1 < m + 2) := by
            simp
          rw [dite_eq_right_iff.mpr (fun h ↦ absurd h h0), Matrix.one_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_lt_last p).ne)]
          exact ((Matrix.LowerUnitriangularGroup.mem_iff.mp hw_mem).isLowerTriangular
            (Fin.castSucc_lt_last p)).symm
        | cast q =>
          split_ifs with h1
          · exact congrFun₂ hwSubMat_mem.coe_toGL p q
          · exfalso; exact h1 ⟨p.isLt, q.isLt⟩
    obtain ⟨Lsub, hLsub_cnt, hLsub_prod⟩ := exists_adjLowerList_succ m wSub
      (Matrix.LowerUnitriangularGroup.toGL_mem_lowerUnitriangularGroup hwSubMat_mem)
    refine ⟨Lsub.map (Prod.map Fin.castSucc id) ++ L₀, fun k ↦ ?_, ?_⟩
    · rw [List.countP_append, List.countP_map, Function.comp_def, rowFillList_countP (m + 1) r k]
      induction k using Fin.lastCases with
      | last =>
        have hzero : Lsub.countP (fun x ↦ (Prod.map Fin.castSucc id x).1 == Fin.last (m + 1)) =
            0 := List.countP_eq_zero.mpr fun x _ hx ↦ (Fin.castSucc_lt_last x.1).ne
          (by simp only [Prod.map_fst, beq_iff_eq] at hx; exact hx)
        rw [hzero, zero_add]; simp [Fin.val_last]
      | cast j =>
        have hcnt : Lsub.countP (fun x ↦ (Prod.map Fin.castSucc id x).1 == j.castSucc) =
            Lsub.countP (fun x ↦ x.1 == j) :=
          List.countP_congr fun x _ ↦ by simp [Fin.castSucc_inj]
        rw [hcnt]; have hj := hLsub_cnt j; simp only [Fin.val_castSucc]
        split_ifs with h0 <;> simp only [h0, ↓reduceIte] at hj <;> omega
    · rw [adjLowerListProd_append, adjLowerListProd_map_castSucc, hLsub_prod, hw_eq_stab]
      exact inv_mul_cancel_right v G

/-- Every lower-unitriangular matrix in `GL (Fin n) R` (`2 ≤ n`) factors as a product of adjacent
lower transvections `t_{k+1, k}(ξ)` with at most `n - 1` factors for `k = 0` and at most
`2(n - 1 - k)` factors for `1 ≤ k`. -/
theorem exists_adjLowerList_of_mem_lowerUnitriangularGroup {n : ℕ} {R : Type*} [Ring R]
    (hn : 2 ≤ n) {v : GL (Fin n) R} (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) R) :
    ∃ L : List (Fin (n - 1) × R),
      (∀ k : Fin (n - 1),
        L.countP (fun p ↦ p.1 == k) ≤ if k.1 = 0 then n - 1 else 2 * (n - 1 - k.1)) ∧
      (L.map fun p ↦ TauCeti.transvectionUnit (adjRight_ne_adjLeft p.1) p.2).prod = v := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  exact exists_adjLowerList_succ m v hv

private lemma upperUnitriangular_eq_one_of_subsingleton {n : ℕ} {R : Type*} [Ring R]
    [Subsingleton (Fin n)] {u : GL (Fin n) R}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) R) : u = 1 := by
  apply Units.ext; ext i j
  rw [Subsingleton.elim i j, (TauCeti.UpperUnitriangularGroup.mem_iff.mp hu).apply_diag,
    Units.val_one, Matrix.one_apply_eq]

private lemma lowerUnitriangular_eq_one_of_subsingleton {n : ℕ} {R : Type*} [Ring R]
    [Subsingleton (Fin n)] {v : GL (Fin n) R}
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) R) : v = 1 := by
  apply Units.ext; ext i j
  rw [Subsingleton.elim i j, (Matrix.LowerUnitriangularGroup.mem_iff.mp hv).apply_diag,
    Units.val_one, Matrix.one_apply_eq]

/-- **Lemma 2**: `U V U V ⊆ H_{≤ λ} U V U`. -/
theorem exists_hBounded_mul_uvu_of_uvuv {n : ℕ} {D : Type*} [DivisionRing D]
    {u₁ u₂ : GL (Fin n) D} {v₁ v₂ : GL (Fin n) D}
    (hu₁ : u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    (hv₁ : v₁ ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu₂ : u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    (hv₂ : v₂ ∈ Matrix.lowerUnitriangularGroup (Fin n) D) :
    ∃ h ∈ hBoundedSet n D (lambdaBounds n),
      ∃ u₁' ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
        ∃ v' ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
          ∃ u₂' ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
            u₁ * v₁ * u₂ * v₂ = h * u₁' * v' * u₂' := by
  by_cases hn : 2 ≤ n
  · obtain ⟨L, hL_cnt, hL_prod⟩ := exists_adjLowerList_of_mem_lowerUnitriangularGroup hn hv₂
    obtain ⟨h, hh, u₁', hu₁', v', hv', u₂', hu₂', heq⟩ :=
      exists_hBounded_mul_uvu_of_uvu_mul_lowerTransvectionList L hu₁ hv₁ hu₂
    refine ⟨h, hBoundedSet_mono (fun k ↦ ?_) hh, u₁', hu₁', v', hv', u₂', hu₂', ?_⟩
    · have hk := hL_cnt k
      by_cases hk0 : k.1 = 0
      · simp only [hk0, ↓reduceIte] at hk; simp [hk0]; omega
      · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
        simp only [hk0, ↓reduceIte] at hk; simp [hkpos]; omega
    · rwa [hL_prod] at heq
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    rw [upperUnitriangular_eq_one_of_subsingleton hu₁,
      lowerUnitriangular_eq_one_of_subsingleton hv₁,
      upperUnitriangular_eq_one_of_subsingleton hu₂,
      lowerUnitriangular_eq_one_of_subsingleton hv₂]
    exact ⟨1, one_mem_hBoundedSet n D _, 1,
      (TauCeti.upperUnitriangularGroup (Fin n) D).one_mem,
      1, (Matrix.lowerUnitriangularGroup (Fin n) D).one_mem,
      1, (TauCeti.upperUnitriangularGroup (Fin n) D).one_mem, by simp⟩

/-- **Lemma 3**: every invertible matrix over a division ring `D` factors as
`h * u₁ * v * u₂` with `h ∈ H`, `u₁, u₂ ∈ U`, and `v ∈ V`. -/
theorem exists_diag_mul_uvu_of_gl {n : ℕ} {D : Type*} [DivisionRing D] (g : GL (Fin n) D) :
    ∃ h ∈ TauCeti.diagonalSubgroup (Fin n) D,
      ∃ u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
        ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
          ∃ u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
            g = h * u₁ * v * u₂ := by
  have hg : g ∈ TauCeti.generalElementarySubgroup (Fin n) D := by
    rw [TauCeti.generalElementarySubgroup_eq_top_of_divisionRing]; exact Subgroup.mem_top g
  obtain ⟨h₀, hh₀, e, he, rfl⟩ :=
    TauCeti.mem_generalElementarySubgroup_iff_exists_diagonal_mul_elementary.mp hg
  clear hg
  have he_mem : ∃ h ∈ TauCeti.diagonalSubgroup (Fin n) D,
      ∃ u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
        ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
          ∃ u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
            e = h * u₁ * v * u₂ := by
    rw [TauCeti.elementarySubgroup_def] at he
    induction he using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, j, hij, a, rfl⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨1, (TauCeti.diagonalSubgroup (Fin n) D).one_mem,
          TauCeti.transvectionUnit hij a, transvectionUnit_mem_upperUnitriangularGroup hlt a,
          1, (Matrix.lowerUnitriangularGroup (Fin n) D).one_mem,
          1, (TauCeti.upperUnitriangularGroup (Fin n) D).one_mem, by simp⟩
      · exact ⟨1, (TauCeti.diagonalSubgroup (Fin n) D).one_mem,
          1, (TauCeti.upperUnitriangularGroup (Fin n) D).one_mem,
          TauCeti.transvectionUnit hij a, transvectionUnit_mem_lowerUnitriangularGroup hgt a,
          1, (TauCeti.upperUnitriangularGroup (Fin n) D).one_mem, by simp⟩
    | one =>
      exact ⟨1, (TauCeti.diagonalSubgroup (Fin n) D).one_mem,
        1, (TauCeti.upperUnitriangularGroup (Fin n) D).one_mem,
        1, (Matrix.lowerUnitriangularGroup (Fin n) D).one_mem,
        1, (TauCeti.upperUnitriangularGroup (Fin n) D).one_mem, by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨h₁, hh₁, u₁, hu₁, v₁, hv₁, u₂, hu₂, rfl⟩ := ihx
      obtain ⟨h₂, hh₂, u₃, hu₃, v₂, hv₂, u₄, hu₄, rfl⟩ := ihy
      let u₁' := h₂⁻¹ * u₁ * h₂
      let v₁' := h₂⁻¹ * v₁ * h₂
      let u₂' := h₂⁻¹ * u₂ * h₂
      obtain ⟨h₃, hh₃, u_a, hu_a, v_b, hv_b, u_c, hu_c, huv⟩ :=
        exists_hBounded_mul_uvu_of_uvuv (diag_inv_conj_mem_upper hh₂ hu₁)
          (diag_inv_conj_mem_lower hh₂ hv₁)
          ((TauCeti.upperUnitriangularGroup (Fin n) D).mul_mem
            (diag_inv_conj_mem_upper hh₂ hu₂) hu₃)
          hv₂
      refine ⟨h₁ * h₂ * h₃,
        (TauCeti.diagonalSubgroup (Fin n) D).mul_mem
          ((TauCeti.diagonalSubgroup (Fin n) D).mul_mem hh₁ hh₂)
          (hBoundedSet_subset_diagonalSubgroup _ hh₃),
        u_a, hu_a, v_b, hv_b, u_c * u₄,
        (TauCeti.upperUnitriangularGroup (Fin n) D).mul_mem hu_c hu₄, ?_⟩
      have hpush : h₁ * u₁ * v₁ * u₂ * (h₂ * u₃ * v₂ * u₄) =
          (h₁ * h₂) * (u₁' * v₁' * (u₂' * u₃) * v₂) * u₄ := by
        dsimp only [u₁', v₁', u₂']; group
      rw [hpush, huv]; group
    | inv x _ ihx =>
      obtain ⟨h, hh, u₁, hu₁, v, hv, u₂, hu₂, rfl⟩ := ihx
      have hh_inv : h⁻¹ ∈ TauCeti.diagonalSubgroup (Fin n) D :=
        (TauCeti.diagonalSubgroup (Fin n) D).inv_mem hh
      refine ⟨h⁻¹, hh_inv,
        (h⁻¹)⁻¹ * u₂⁻¹ * h⁻¹,
        diag_inv_conj_mem_upper hh_inv ((TauCeti.upperUnitriangularGroup (Fin n) D).inv_mem hu₂),
        (h⁻¹)⁻¹ * v⁻¹ * h⁻¹,
        diag_inv_conj_mem_lower hh_inv ((Matrix.lowerUnitriangularGroup (Fin n) D).inv_mem hv),
        (h⁻¹)⁻¹ * u₁⁻¹ * h⁻¹,
        diag_inv_conj_mem_upper hh_inv ((TauCeti.upperUnitriangularGroup (Fin n) D).inv_mem hu₁),
        ?_⟩
      group
  obtain ⟨h₁, hh₁, u₁, hu₁, v, hv, u₂, hu₂, rfl⟩ := he_mem
  exact ⟨h₀ * h₁, (TauCeti.diagonalSubgroup (Fin n) D).mul_mem hh₀ hh₁,
    u₁, hu₁, v, hv, u₂, hu₂, by group⟩

end UVUVAndGLisHUVU

/-! ### Non-vacuity witness on `GL (Fin 2) ℚ` -/
section Witness

theorem bruhatGaussLower_witness_finTwo_rat :
    ∃ h ∈ TauCeti.diagonalSubgroup (Fin 2) ℚ, ∃ u₁ ∈ TauCeti.upperUnitriangularGroup (Fin 2) ℚ,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin 2) ℚ,
        ∃ u₂ ∈ TauCeti.upperUnitriangularGroup (Fin 2) ℚ,
          weylTransvection (by decide : (0 : Fin 2) ≠ 1) (1 : ℚˣ) = h * u₁ * v * u₂ :=
  exists_diag_mul_uvu_of_gl _

end Witness

end Papers.arxiv_2008_11773
