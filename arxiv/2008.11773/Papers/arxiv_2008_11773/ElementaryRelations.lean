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

public import PaperLib.LinearAlgebra.GeneralLinearGroup.GeneralElementary
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Elementary Transvections, Diagonal Elements `h_{i,j}(\varepsilon)`, and Steinberg Relations

Section 2.1 and elementary center characterization of Pavel Gvozdevsky, *Commutator lengths in
general linear group over a skew-field* (`arXiv:2008.11773v3`):

1. **Adjacent index embeddings and diagonal elements `h_{i,j}(\varepsilon)`**:
   `adjLeft`, `adjRight` embedding `Fin (n - 1)` into adjacent pairs `(k, k + 1)` in `Fin n`;
   `hMat` ($h_{i,j}(\varepsilon) = \mathrm{diag}(1, \dots, \varepsilon, \dots, \varepsilon^{-1},
   \dots, 1)$) and `hAdj` ($h_{k,k+1}(\varepsilon)$), together with `diagUpdate` and
   `elementarySubgroup` membership via Whitehead's lemma.
2. **Root subgroups `X_{i,j}`**: `rootSubgroup hij` ($X_{i,j} = t_{i,j}(R)$) as the range of
   `TauCeti.transvectionHom hij`.
3. **Steinberg relations (1)–(4)** (`main.tex` lines 244–258):
   - Relation (1): `transvectionUnit_mul_same`.
   - Relation (2): `commutatorElement_transvectionUnit_eq`,
     `commutatorElement_transvectionUnit_eq_reverse`, and
     `commutatorElement_transvectionUnit_eq_one` (note `main.tex` line 250 wrote `j ≠ k` as a
     typographical slip for `j ≠ p`; we prove the valid condition `j ≠ p ∧ i ≠ q`).
   - Relation (3): `transvectionUnit_mul_symm_eq`.
   - Relation (4) (Weyl relation): `weylTransvection_eq_symm_inv`.
4. **Center of `E(n, R)` (`2 ≤ n`)**: `center_elementarySubgroup_eq` and the non-central
   commutator `commutatorElement_transvectionUnit_notMem_center`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2008.11773v3`, Section 2.1, lines 234–265).

## Formalization notes

The variable-name typographical slip `j ≠ k` for `j ≠ p` on `main.tex` line 250 is documented in
`README.md` (`## Formalization Notes`).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2008_11773

/-! ### Adjacent index maps for `Fin (n - 1) → Fin n` -/

section AdjacentIndices

/-- Left index `k : Fin n` associated to an adjacent pair index `k : Fin (n - 1)`. -/
def adjLeft {n : ℕ} (k : Fin (n - 1)) : Fin n :=
  ⟨k.1, by omega⟩

/-- Right index `k + 1 : Fin n` associated to an adjacent pair index `k : Fin (n - 1)`. -/
def adjRight {n : ℕ} (k : Fin (n - 1)) : Fin n :=
  ⟨k.1 + 1, by omega⟩

/-- Definitional unfolding of `adjLeft`. -/
theorem adjLeft_def {n : ℕ} (k : Fin (n - 1)) :
    adjLeft k = (⟨k.1, by omega⟩ : Fin n) := by
  rfl

/-- Definitional unfolding of `adjRight`. -/
theorem adjRight_def {n : ℕ} (k : Fin (n - 1)) :
    adjRight k = (⟨k.1 + 1, by omega⟩ : Fin n) := by
  rfl

@[simp]
theorem adjLeft_val {n : ℕ} (k : Fin (n - 1)) : (adjLeft k).1 = k.1 := by
  rfl

@[simp]
theorem adjRight_val {n : ℕ} (k : Fin (n - 1)) : (adjRight k).1 = k.1 + 1 := by
  rfl

theorem adjLeft_lt_adjRight {n : ℕ} (k : Fin (n - 1)) : adjLeft k < adjRight k :=
  Nat.lt_succ_self k.1

theorem adjLeft_ne_adjRight {n : ℕ} (k : Fin (n - 1)) : adjLeft k ≠ adjRight k :=
  (adjLeft_lt_adjRight k).ne

theorem adjRight_ne_adjLeft {n : ℕ} (k : Fin (n - 1)) : adjRight k ≠ adjLeft k :=
  (adjLeft_lt_adjRight k).ne'

@[simp]
theorem adjLeft_succ {m : ℕ} (k : Fin m) : adjLeft (n := m + 1) k = k.castSucc := by
  rfl

@[simp]
theorem adjRight_succ {m : ℕ} (k : Fin m) : adjRight (n := m + 1) k = k.succ := by
  rfl

theorem lt_adjRight_iff_le {n : ℕ} {k : Fin (n - 1)} {p : Fin n} :
    p < adjRight k ↔ p ≤ adjLeft k := by
  simp only [Fin.lt_def, Fin.le_def, adjRight_val, adjLeft_val]
  omega

theorem adjLeft_lt_iff_le {n : ℕ} {k : Fin (n - 1)} {p : Fin n} :
    adjLeft k < p ↔ adjRight k ≤ p := by
  simp only [Fin.lt_def, Fin.le_def, adjRight_val, adjLeft_val]
  omega

theorem adjLeft_injective {n : ℕ} : Function.Injective (adjLeft (n := n)) := by
  intro a b h
  exact Fin.ext (by simpa only [adjLeft_val] using congrArg Fin.val h)

end AdjacentIndices

/-! ### Diagonal elements `h_{i,j}(ε)` and `h_{k,k+1}(ε)` -/

section HMatrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [Semiring R]

/-- The diagonal matrix `h_{i,j}(ε) ∈ GL ι R` having `ε` at `(i, i)`, `ε⁻¹` at `(j, j)`, and
`1` at all other diagonal positions (`i ≠ j`). -/
def hMat {i j : ι} (_hij : i ≠ j) (ε : Rˣ) : GL ι R :=
  TauCeti.diagGL (fun k ↦ if k = i then ε else if k = j then ε⁻¹ else 1)

/-- Definitional unfolding of `hMat`. -/
theorem hMat_def {i j : ι} (hij : i ≠ j) (ε : Rˣ) :
    hMat hij ε = TauCeti.diagGL (fun k ↦ if k = i then ε else if k = j then ε⁻¹ else 1) := by
  rfl

@[simp]
theorem hMat_apply {i j : ι} (hij : i ≠ j) (ε : Rˣ) (p q : ι) :
    (hMat hij ε : Matrix ι ι R) p q =
      if p = q then (if p = i then (ε : R) else if p = j then (↑ε⁻¹ : R) else 1) else 0 := by
  rw [hMat_def, TauCeti.diagGL_apply]
  split_ifs <;> rfl

theorem hMat_apply_left {i j : ι} (hij : i ≠ j) (ε : Rˣ) :
    (hMat hij ε : Matrix ι ι R) i i = (ε : R) := by
  simp

theorem hMat_apply_right {i j : ι} (hij : i ≠ j) (ε : Rˣ) :
    (hMat hij ε : Matrix ι ι R) j j = (↑ε⁻¹ : R) := by
  simp [hij.symm]

@[simp]
theorem hMat_one {i j : ι} (hij : i ≠ j) : hMat hij (1 : Rˣ) = 1 := by
  apply Units.ext
  ext p q
  simp [Matrix.one_apply]

theorem hMat_mul_diagGL {i j : ι} (hij : i ≠ j) (ε₁ ε₂ : Rˣ) :
    hMat hij ε₁ * hMat hij ε₂ =
      TauCeti.diagGL (fun k ↦ if k = i then ε₁ * ε₂ else if k = j then ε₁⁻¹ * ε₂⁻¹ else 1) := by
  rw [hMat_def, hMat_def, ← map_mul]
  congr 1
  ext k
  simp only [Pi.mul_apply]
  split_ifs <;> simp

theorem hMat_mul_of_commute {i j : ι} (hij : i ≠ j) {ε₁ ε₂ : Rˣ} (hcomm : Commute ε₁ ε₂) :
    hMat hij ε₁ * hMat hij ε₂ = hMat hij (ε₁ * ε₂) := by
  rw [hMat_mul_diagGL, hMat_def]
  congr 1
  ext k
  split_ifs <;> simp [mul_inv_rev, hcomm.inv_inv.eq]

@[simp]
theorem hMat_inv {i j : ι} (hij : i ≠ j) (ε : Rˣ) :
    (hMat hij ε)⁻¹ = hMat hij ε⁻¹ := by
  rw [hMat_def, hMat_def, ← map_inv]
  congr 1
  ext k
  simp only [Pi.inv_apply]
  split_ifs <;> simp

theorem hMat_symm {i j : ι} (hij : i ≠ j) (ε : Rˣ) :
    hMat hij.symm ε = hMat hij ε⁻¹ := by
  apply Units.ext
  ext p q
  rw [hMat_apply, hMat_apply]
  by_cases hpq : p = q
  · subst hpq
    by_cases hpi : p = i
    · subst hpi; simp [hij]
    · by_cases hpj : p = j
      · subst hpj; simp [hpi]
      · simp [hpi, hpj]
  · simp [hpq]

/-- Adjacent diagonal generator `h_{k, k+1}(ε)` in `GL (Fin n) R`. -/
def hAdj {n : ℕ} (k : Fin (n - 1)) (ε : Rˣ) : GL (Fin n) R :=
  hMat (adjLeft_ne_adjRight k) ε

/-- Definitional unfolding of `hAdj`. -/
theorem hAdj_def {n : ℕ} (k : Fin (n - 1)) (ε : Rˣ) :
    hAdj k ε = hMat (adjLeft_ne_adjRight k) ε := by
  rfl

@[simp]
theorem hAdj_apply {n : ℕ} (k : Fin (n - 1)) (ε : Rˣ) (p q : Fin n) :
    (hAdj k ε : Matrix (Fin n) (Fin n) R) p q =
      if p = q then
        (if p = adjLeft k then (ε : R) else if p = adjRight k then (↑ε⁻¹ : R) else 1)
      else 0 :=
  hMat_apply (adjLeft_ne_adjRight k) ε p q

@[simp]
theorem hAdj_one {n : ℕ} (k : Fin (n - 1)) : hAdj k (1 : Rˣ) = 1 :=
  hMat_one (adjLeft_ne_adjRight k)

theorem hAdj_mul_of_commute {n : ℕ} (k : Fin (n - 1)) {ε₁ ε₂ : Rˣ} (hcomm : Commute ε₁ ε₂) :
    hAdj k ε₁ * hAdj k ε₂ = hAdj k (ε₁ * ε₂) :=
  hMat_mul_of_commute (adjLeft_ne_adjRight k) hcomm

@[simp]
theorem hAdj_inv {n : ℕ} (k : Fin (n - 1)) (ε : Rˣ) :
    (hAdj k ε)⁻¹ = hAdj k ε⁻¹ :=
  hMat_inv (adjLeft_ne_adjRight k) ε

end Semiring

section Ring

variable [Ring R]

/-- Factorization of `h_{i,j}(ε)` into single-entry diagonal updates `diagUpdate`. -/
theorem hMat_eq_diagUpdate_mul {i j : ι} (hij : i ≠ j) (ε : Rˣ) :
    hMat hij ε =
      Matrix.GeneralLinearGroup.diagUpdate i ε *
        Matrix.GeneralLinearGroup.diagUpdate j ε⁻¹ := by
  rw [Matrix.GeneralLinearGroup.diagUpdate_eq_diagGL,
    Matrix.GeneralLinearGroup.diagUpdate_eq_diagGL, ← map_mul, hMat_def]
  congr 1
  ext k
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
    · simp [hki, hkj]

theorem hMat_mem_diagonalSubgroup {i j : ι} (hij : i ≠ j) (ε : Rˣ) :
    hMat hij ε ∈ TauCeti.diagonalSubgroup ι R :=
  TauCeti.diagGL_mem_diagonalSubgroup _

theorem hAdj_mem_diagonalSubgroup {n : ℕ} (k : Fin (n - 1)) (ε : Rˣ) :
    hAdj k ε ∈ TauCeti.diagonalSubgroup (Fin n) R :=
  hMat_mem_diagonalSubgroup (adjLeft_ne_adjRight k) ε

end Ring

end HMatrix

/-! ### Root subgroups `X_{i,j}` and elementary matrix multiplication formulas -/

section RootSubgroupAndEntries

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- The root subgroup `X_{i,j} = t_{i,j}(R) ≤ GL ι R` for `i ≠ j`. -/
def rootSubgroup {i j : ι} (hij : i ≠ j) : Subgroup (GL ι R) :=
  (TauCeti.transvectionHom hij).range

/-- Definitional unfolding of `rootSubgroup`. -/
theorem rootSubgroup_def {i j : ι} (hij : i ≠ j) :
    rootSubgroup hij = (TauCeti.transvectionHom (A := R) hij).range := by
  rfl

@[simp]
theorem mem_rootSubgroup_iff {i j : ι} (hij : i ≠ j) {g : GL ι R} :
    g ∈ rootSubgroup hij ↔ ∃ ξ : R, TauCeti.transvectionUnit hij ξ = g := by
  rw [rootSubgroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨Multiplicative.toAdd ξ, (TauCeti.transvectionHom_apply hij ξ).symm⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨Multiplicative.ofAdd ξ, by simp⟩

theorem transvectionUnit_mem_rootSubgroup {i j : ι} (hij : i ≠ j) (ξ : R) :
    TauCeti.transvectionUnit hij ξ ∈ rootSubgroup hij :=
  (mem_rootSubgroup_iff hij).mpr ⟨ξ, rfl⟩

theorem rootSubgroup_le_elementarySubgroup {i j : ι} (hij : i ≠ j) :
    rootSubgroup (R := R) hij ≤ TauCeti.elementarySubgroup ι R := by
  rintro _ h
  obtain ⟨ξ, rfl⟩ := (mem_rootSubgroup_iff hij).mp h
  exact TauCeti.transvectionUnit_mem_elementarySubgroup hij ξ

@[scoped simp]
theorem transvectionUnit_apply {i j : ι} (hij : i ≠ j) (ξ : R) (p q : ι) :
    (TauCeti.transvectionUnit hij ξ : Matrix ι ι R) p q =
      (if p = q then 1 else 0) + (if p = i ∧ q = j then ξ else 0) := by
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  congr 1
  by_cases hpi : p = i
  · subst hpi
    by_cases hqj : q = j
    · subst hqj; simp
    · simp [hqj, Ne.symm hqj]
  · simp [hpi, Ne.symm hpi]

theorem transvectionUnit_mul_matrix_apply {i j : ι} (hij : i ≠ j) (ξ : R)
    (M : Matrix ι ι R) (p q : ι) :
    ((TauCeti.transvectionUnit hij ξ : Matrix ι ι R) * M) p q =
      M p q + (if p = i then ξ * M j q else 0) := by
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mul, Matrix.one_mul,
    Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hpi : p = i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpi h), Finset.sum_eq_single j]
    · simp [hpi]
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpi), Finset.sum_eq_zero]
    intro k _
    simp [Ne.symm hpi]

theorem matrix_mul_transvectionUnit_apply (M : Matrix ι ι R) {i j : ι} (hij : i ≠ j) (ξ : R)
    (p q : ι) :
    (M * (TauCeti.transvectionUnit hij ξ : Matrix ι ι R)) p q =
      M p q + (if q = j then M p i * ξ else 0) := by
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hqj : q = j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqj h), Finset.sum_eq_single i]
    · simp [hqj]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqj), Finset.sum_eq_zero]
    intro k _
    simp [Ne.symm hqj]

end RootSubgroupAndEntries

/-! ### Steinberg relations (1)–(4) and Whitehead's lemma -/

section SteinbergRelations

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- **Steinberg relation (1)**: `t_{i,j}(ξ) * t_{i,j}(ζ) = t_{i,j}(ξ + ζ)`. -/
theorem transvectionUnit_mul_same {i j : ι} (hij : i ≠ j) (ξ ζ : R) :
    TauCeti.transvectionUnit hij ξ * TauCeti.transvectionUnit hij ζ =
      TauCeti.transvectionUnit hij (ξ + ζ) :=
  (TauCeti.transvectionUnit_add hij ξ ζ).symm

/-- **Steinberg relation (2), non-trivial case**: for `j = p` and `i ≠ q`,
`⁅t_{i,j}(ξ), t_{p,q}(ζ)⁆ = t_{i,q}(ξ * ζ)`. -/
theorem commutatorElement_transvectionUnit_eq {i j p q : ι} (hij : i ≠ j) (hpq : p ≠ q)
    (hjp : j = p) (hiq : i ≠ q) (ξ ζ : R) :
    ⁅TauCeti.transvectionUnit hij ξ, TauCeti.transvectionUnit hpq ζ⁆ =
      TauCeti.transvectionUnit hiq (ξ * ζ) := by
  subst hjp
  exact TauCeti.commutatorElement_transvectionUnit hij hpq hiq ξ ζ

/-- **Steinberg relation (2), reverse orientation**: for `q = i` and `j ≠ p`,
`⁅t_{i,j}(ξ), t_{p,q}(ζ)⁆ = t_{p,j}(-(ζ * ξ))`. -/
theorem commutatorElement_transvectionUnit_eq_reverse {i j p q : ι} (hij : i ≠ j) (hpq : p ≠ q)
    (hqi : q = i) (hpj : p ≠ j) (ξ ζ : R) :
    ⁅TauCeti.transvectionUnit hij ξ, TauCeti.transvectionUnit hpq ζ⁆ =
      TauCeti.transvectionUnit hpj (-(ζ * ξ)) := by
  subst hqi
  exact TauCeti.commutatorElement_transvectionUnit_reverse hij hpq hpj ξ ζ

/-- **Steinberg relation (2), commuting case**: for `j ≠ p` and `i ≠ q`,
`⁅t_{i,j}(ξ), t_{p,q}(ζ)⁆ = 1`. -/
theorem commutatorElement_transvectionUnit_eq_one {i j p q : ι} (hij : i ≠ j) (hpq : p ≠ q)
    (hjp : j ≠ p) (hiq : i ≠ q) (ξ ζ : R) :
    ⁅TauCeti.transvectionUnit hij ξ, TauCeti.transvectionUnit hpq ζ⁆ = 1 :=
  commutatorElement_eq_one_iff_commute.mpr
    (TauCeti.commute_transvectionUnit hij hpq hjp hiq.symm ξ ζ)

/-- If `1 + ζ * ξ` is a unit for `ζ : Rˣ`, then `1 + ξ * ζ` is also a unit. -/
theorem isUnit_one_add_mul_symm (ζ : Rˣ) (ξ : R) (h1 : IsUnit (1 + (ζ : R) * ξ)) :
    IsUnit (1 + ξ * (ζ : R)) := by
  have heq : 1 + ξ * (ζ : R) = (↑ζ⁻¹ : R) * (1 + (ζ : R) * ξ) * (ζ : R) := by
    simp only [mul_add, add_mul, mul_one, one_mul, ← mul_assoc, Units.inv_mul]
  rw [heq]
  exact ((ζ⁻¹.isUnit).mul h1).mul ζ.isUnit

/-- If `1 + ζ * ξ` is a unit for `ζ : Rˣ`, then `ζ⁻¹ + ξ` is also a unit. -/
theorem isUnit_inv_add (ζ : Rˣ) (ξ : R) (h1 : IsUnit (1 + (ζ : R) * ξ)) :
    IsUnit ((↑ζ⁻¹ : R) + ξ) := by
  have heq : (↑ζ⁻¹ : R) + ξ = (↑ζ⁻¹ : R) * (1 + (ζ : R) * ξ) := by
    simp [mul_add, ← mul_assoc, Units.inv_mul]
  rw [heq]
  exact ζ⁻¹.isUnit.mul h1

private lemma diagonal_mul_single (d : ι → R) (a b : ι) (c : R) :
    Matrix.diagonal d * Matrix.single a b c = Matrix.single a b (d a * c) := by
  ext p q
  rw [Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rw [h.1]
  · simp

/-- **Steinberg relation (3)**: for `i ≠ j`, `ζ : Rˣ`, `ξ : R` with `1 + ζ * ξ` invertible,
`t_{i,j}(ζ) * t_{j,i}(ξ) = h_{i,j}(ζ) * h_{i,j}(ζ⁻¹ + ξ) * t_{j,i}((1 + ξ * ζ) * ξ) *
t_{i,j}((1 + ζ * ξ)⁻¹ * ζ)`. -/
theorem transvectionUnit_mul_symm_eq {i j : ι} (hij : i ≠ j) (ζ : Rˣ) (ξ : R)
    (h1 : IsUnit (1 + (ζ : R) * ξ)) :
    TauCeti.transvectionUnit hij (ζ : R) * TauCeti.transvectionUnit hij.symm ξ =
      hMat hij ζ * hMat hij (isUnit_inv_add ζ ξ h1).unit *
        TauCeti.transvectionUnit hij.symm ((1 + ξ * (ζ : R)) * ξ) *
        TauCeti.transvectionUnit hij (↑h1.unit⁻¹ * (ζ : R)) := by
  let w : Rˣ := (isUnit_inv_add ζ ξ h1).unit
  have hw_val : (w : R) = (↑ζ⁻¹ : R) + ξ := (isUnit_inv_add ζ ξ h1).unit_spec
  have h1_val : (h1.unit : R) = 1 + (ζ : R) * ξ := h1.unit_spec
  have hzw : (ζ : R) * (w : R) = (h1.unit : R) := by
    rw [hw_val, h1_val, mul_add, Units.mul_inv]
  have hwinv : (↑w⁻¹ : R) = ↑h1.unit⁻¹ * (ζ : R) := by
    have h1_mul : (1 + (ζ : R) * ξ) * (↑h1.unit⁻¹ * (ζ : R)) = (ζ : R) :=
      calc
        (1 + (ζ : R) * ξ) * (↑h1.unit⁻¹ * (ζ : R))
            = (h1.unit : R) * (↑h1.unit⁻¹ * (ζ : R)) := congrArg (· * _) h1_val.symm
        _ = (ζ : R) := by rw [← mul_assoc, Units.mul_inv, one_mul]
    have hmul : (w : R) * (↑h1.unit⁻¹ * (ζ : R)) = 1 := by
      rw [hw_val, show (↑ζ⁻¹ : R) + ξ = (↑ζ⁻¹ : R) * (1 + (ζ : R) * ξ) by
        simp [mul_add, ← mul_assoc], mul_assoc, h1_mul, Units.inv_mul]
    have heq := congrArg ((↑w⁻¹ : R) * ·) hmul
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_one] using heq.symm
  have hzx_comm : (1 + ξ * (ζ : R)) * ξ = ξ * (h1.unit : R) := by
    rw [h1_val]
    simp [add_mul, mul_add, mul_assoc]
  have hj_eq : (↑ζ⁻¹ : R) * (↑w⁻¹ : R) * (1 + ξ * (ζ : R)) = 1 := by
    rw [hwinv, show 1 + ξ * (ζ : R) = (↑ζ⁻¹ : R) * (h1.unit : R) * (ζ : R) by
      rw [h1_val]; simp [mul_add, add_mul, ← mul_assoc]]
    calc
      (↑ζ⁻¹ : R) * (↑h1.unit⁻¹ * (ζ : R)) * ((↑ζ⁻¹ : R) * (h1.unit : R) * (ζ : R))
          = (↑ζ⁻¹ : R) * (↑h1.unit⁻¹ * ((ζ : R) * (↑ζ⁻¹ : R)) * (h1.unit : R)) * (ζ : R) := by
              simp only [mul_assoc]
      _ = (↑ζ⁻¹ : R) * (ζ : R) := by simp [Units.mul_inv, Units.inv_mul]
      _ = 1 := Units.inv_mul ζ
  have hlhs :
      ((TauCeti.transvectionUnit hij (ζ : R) * TauCeti.transvectionUnit hij.symm ξ : GL ι R) :
          Matrix ι ι R) =
        1 + Matrix.single i j (ζ : R) + Matrix.single j i ξ +
          Matrix.single i i ((ζ : R) * ξ) := by
    rw [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single,
      TauCeti.coe_transvectionUnit_eq_one_add_single]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_same]
    abel
  have hrhs_tr :
      ((TauCeti.transvectionUnit hij.symm ((1 + ξ * (ζ : R)) * ξ) *
            TauCeti.transvectionUnit hij (↑h1.unit⁻¹ * (ζ : R)) : GL ι R) : Matrix ι ι R) =
        1 + Matrix.single j i ((1 + ξ * (ζ : R)) * ξ) +
          Matrix.single i j (↑h1.unit⁻¹ * (ζ : R)) +
          Matrix.single j j (ξ * (ζ : R)) := by
    rw [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single,
      TauCeti.coe_transvectionUnit_eq_one_add_single]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.single_mul_single_same, hzx_comm, mul_assoc,
      ← mul_assoc (h1.unit : R), Units.mul_inv, one_mul]
    abel
  let d : ι → R := fun k ↦
    if k = i then (h1.unit : R) else if k = j then (↑ζ⁻¹ : R) * (↑w⁻¹ : R) else 1
  have hdiag : ((hMat hij ζ * hMat hij w : GL ι R) : Matrix ι ι R) = Matrix.diagonal d := by
    rw [hMat_mul_diagGL hij ζ w, TauCeti.diagGL_coe]
    congr 1
    ext k
    dsimp only [d]
    split_ifs <;> simp [hzw]
  apply Units.ext
  rw [hlhs, mul_assoc (hMat hij ζ * hMat hij w), Units.val_mul, hdiag, hrhs_tr]
  simp only [Matrix.mul_add, Matrix.mul_one, diagonal_mul_single]
  have hdi : d i = 1 + (ζ : R) * ξ := by simp [d]
  have hdj : d j = (↑ζ⁻¹ : R) * (↑w⁻¹ : R) := by simp [d, hij.symm]
  have hdj_mul_xi : d j * ((1 + ξ * (ζ : R)) * ξ) = ξ := by
    rw [hdj, ← mul_assoc, hj_eq, one_mul]
  have hdi_mul_zeta : d i * (↑h1.unit⁻¹ * (ζ : R)) = (ζ : R) := by
    simp [d, ← mul_assoc]
  have hdiag_add : Matrix.diagonal d + Matrix.single j j (d j * (ξ * (ζ : R))) =
      1 + Matrix.single i i ((ζ : R) * ξ) := by
    ext p q
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.single_apply, Matrix.single_apply]
    have hsum : d j + d j * (ξ * (ζ : R)) = 1 := by
      calc
        d j + d j * (ξ * (ζ : R)) = d j * (1 + ξ * (ζ : R)) := by rw [mul_add, mul_one]
        _ = 1 := by rw [hdj, hj_eq]
    by_cases hpq : p = q
    · subst hpq
      by_cases hpi : p = i
      · subst hpi
        simp [hij.symm, hdi]
      · by_cases hpj : p = j
        · subst hpj
          simp [hij, hsum]
        · have hdp : d p = 1 := by simp [d, hpi, hpj]
          simp [Ne.symm hpi, Ne.symm hpj, hdp]
    · have h1' : ¬ (j = p ∧ j = q) := fun h ↦ hpq (h.1.symm.trans h.2)
      have h2' : ¬ (i = p ∧ i = q) := fun h ↦ hpq (h.1.symm.trans h.2)
      simp [hpq, h1', h2']
  rw [hdj_mul_xi, hdi_mul_zeta]
  have hrearr :
      Matrix.diagonal d + Matrix.single j i ξ + Matrix.single i j (ζ : R) +
          Matrix.single j j (d j * (ξ * (ζ : R))) =
        (Matrix.diagonal d + Matrix.single j j (d j * (ξ * (ζ : R)))) +
          Matrix.single i j (ζ : R) + Matrix.single j i ξ := by
    abel
  rw [hrearr, hdiag_add]
  abel

/-- Weyl-type three-factor word `w_{i,j}(ξ) = t_{i,j}(ξ) * t_{j,i}(-ξ⁻¹) * t_{i,j}(ξ)` for `i ≠ j`
and `ξ : Rˣ`. -/
def weylTransvection {i j : ι} (hij : i ≠ j) (ξ : Rˣ) : GL ι R :=
  TauCeti.transvectionUnit hij (ξ : R) * TauCeti.transvectionUnit hij.symm (-(↑ξ⁻¹ : R)) *
    TauCeti.transvectionUnit hij (ξ : R)

/-- Definitional unfolding of `weylTransvection`. -/
theorem weylTransvection_def {i j : ι} (hij : i ≠ j) (ξ : Rˣ) :
    weylTransvection hij ξ =
      TauCeti.transvectionUnit hij (ξ : R) * TauCeti.transvectionUnit hij.symm (-(↑ξ⁻¹ : R)) *
        TauCeti.transvectionUnit hij (ξ : R) := by
  rfl

theorem weylTransvection_matrix {i j : ι} (hij : i ≠ j) (ξ : Rˣ) :
    (weylTransvection hij ξ : Matrix ι ι R) =
      1 - Matrix.single i i 1 - Matrix.single j j 1 +
        Matrix.single i j (ξ : R) - Matrix.single j i (↑ξ⁻¹ : R) := by
  rw [weylTransvection_def, Units.val_mul, Units.val_mul,
    TauCeti.coe_transvectionUnit_eq_one_add_single,
    TauCeti.coe_transvectionUnit_eq_one_add_single]
  have h12 :
      (1 + Matrix.single i j (ξ : R)) * (1 + Matrix.single j i (-(↑ξ⁻¹ : R))) =
        1 + Matrix.single i j (ξ : R) - Matrix.single j i (↑ξ⁻¹ : R) -
          Matrix.single i i (1 : R) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_same, mul_neg, Units.mul_inv, ← Matrix.single_neg]
    abel
  rw [h12]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    Matrix.single_mul_single_same, Units.inv_mul, one_mul]
  abel

@[simp]
theorem weylTransvection_apply {i j : ι} (hij : i ≠ j) (ξ : Rˣ) (p q : ι) :
    (weylTransvection hij ξ : Matrix ι ι R) p q =
      (1 : Matrix ι ι R) p q - Matrix.single i i 1 p q - Matrix.single j j 1 p q +
        Matrix.single i j (ξ : R) p q - Matrix.single j i (↑ξ⁻¹ : R) p q := by
  rw [weylTransvection_matrix]
  rfl

theorem weylTransvection_mem_elementarySubgroup {i j : ι} (hij : i ≠ j) (ξ : Rˣ) :
    weylTransvection hij ξ ∈ TauCeti.elementarySubgroup ι R := by
  rw [weylTransvection_def]
  exact mul_mem (mul_mem (TauCeti.transvectionUnit_mem_elementarySubgroup _ _)
    (TauCeti.transvectionUnit_mem_elementarySubgroup _ _))
    (TauCeti.transvectionUnit_mem_elementarySubgroup _ _)

/-- **Steinberg relation (4) (Weyl relation)**:
`t_{i,j}(ξ) * t_{j,i}(-ξ⁻¹) * t_{i,j}(ξ) = t_{j,i}(-ξ⁻¹) * t_{i,j}(ξ) * t_{j,i}(-ξ⁻¹)`. -/
theorem weylTransvection_eq_symm_inv {i j : ι} (hij : i ≠ j) (ξ : Rˣ) :
    TauCeti.transvectionUnit hij (ξ : R) * TauCeti.transvectionUnit hij.symm (-(↑ξ⁻¹ : R)) *
        TauCeti.transvectionUnit hij (ξ : R) =
      TauCeti.transvectionUnit hij.symm (-(↑ξ⁻¹ : R)) * TauCeti.transvectionUnit hij (ξ : R) *
        TauCeti.transvectionUnit hij.symm (-(↑ξ⁻¹ : R)) := by
  rw [← weylTransvection_def hij ξ,
    show TauCeti.transvectionUnit hij.symm (-(↑ξ⁻¹ : R)) * TauCeti.transvectionUnit hij (ξ : R) *
        TauCeti.transvectionUnit hij.symm (-(↑ξ⁻¹ : R)) =
      weylTransvection hij.symm (-ξ⁻¹) from by
        rw [weylTransvection_def]; simp]
  apply Units.ext
  rw [weylTransvection_matrix, weylTransvection_matrix]
  simp only [sub_eq_add_neg, Units.val_neg, inv_neg, inv_inv, ← Matrix.single_neg, neg_neg]
  abel

/-- Whitehead factorization `h_{i,j}(ε) = w_{i,j}(ε) * w_{i,j}(-1)`. -/
theorem hMat_eq_weylTransvection_mul {i j : ι} (hij : i ≠ j) (ε : Rˣ) :
    hMat hij ε = weylTransvection hij ε * weylTransvection hij (-1) := by
  apply Units.ext
  rw [Units.val_mul, weylTransvection_matrix hij ε, weylTransvection_matrix hij (-1)]
  have hmat_prod :
      (1 - Matrix.single i i (1 : R) - Matrix.single j j 1 +
          Matrix.single i j (ε : R) - Matrix.single j i (↑ε⁻¹ : R)) *
        (1 - Matrix.single i i 1 - Matrix.single j j 1 +
          Matrix.single i j (↑(-1 : Rˣ) : R) - Matrix.single j i (↑(-1 : Rˣ)⁻¹ : R)) =
        1 - Matrix.single i i 1 + Matrix.single i i (ε : R) -
          Matrix.single j j 1 + Matrix.single j j (↑ε⁻¹ : R) := by
    simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, ← Matrix.single_neg,
      Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_neg, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, mul_one, one_mul]
    abel
  rw [hmat_prod]
  ext p q; rw [hMat_apply]
  by_cases hpq : p = q
  · subst hpq
    by_cases hpi : p = i
    · subst hpi; simp [hij.symm]
    · by_cases hpj : p = j
      · subst hpj; simp [hpi, Ne.symm hpi]
      · simp [hpi, hpj, Ne.symm hpi, Ne.symm hpj]
  · have hpiq : ¬ (i = p ∧ i = q) := fun h ↦ hpq (h.1.symm.trans h.2)
    have hpjq : ¬ (j = p ∧ j = q) := fun h ↦ hpq (h.1.symm.trans h.2)
    simp [hpq, hpiq, hpjq]

/-- Every `h_{i,j}(ε)` belongs to the elementary subgroup `E(ι, R)` over any ring `R`. -/
theorem hMat_mem_elementarySubgroup {i j : ι} (hij : i ≠ j) (ε : Rˣ) :
    hMat hij ε ∈ TauCeti.elementarySubgroup ι R := by
  rw [hMat_eq_weylTransvection_mul]
  exact mul_mem (weylTransvection_mem_elementarySubgroup hij ε)
    (weylTransvection_mem_elementarySubgroup hij (-1))

/-- Every adjacent `h_{k,k+1}(ε)` belongs to `E(n, R)`. -/
theorem hAdj_mem_elementarySubgroup {n : ℕ} (k : Fin (n - 1)) (ε : Rˣ) :
    hAdj k ε ∈ TauCeti.elementarySubgroup (Fin n) R :=
  hMat_mem_elementarySubgroup (adjLeft_ne_adjRight k) ε

end SteinbergRelations

/-! ### Center of `E(n, R)` and the non-central elementary commutator -/

section ElementaryCenter

private lemma commute_transvection_entry {n : ℕ} {R : Type*} [Ring R] {g : GL (Fin n) R}
    {i j : Fin n} (hij : i ≠ j) (a : R) (hcomm : Commute (TauCeti.transvectionUnit hij a) g)
    (p q : Fin n) :
    (if p = i then a * (g : Matrix (Fin n) (Fin n) R) j q else 0) =
      (if q = j then (g : Matrix (Fin n) (Fin n) R) p i * a else 0) := by
  have hmat := congrArg (fun x : GL (Fin n) R ↦ (x : Matrix (Fin n) (Fin n) R) p q) hcomm.eq
  rw [Units.val_mul, Units.val_mul, transvectionUnit_mul_matrix_apply,
    matrix_mul_transvectionUnit_apply] at hmat
  exact add_left_cancel hmat

theorem center_elementarySubgroup_eq {n : ℕ} {R : Type*} [Ring R] (hn : 2 ≤ n)
    (g : TauCeti.elementarySubgroup (Fin n) R) :
    g ∈ Subgroup.center (TauCeti.elementarySubgroup (Fin n) R) ↔
      (g : GL (Fin n) R) ∈ Subgroup.center (GL (Fin n) R) := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg ⊢
    have hcomm_tr : ∀ {i j : Fin n} (hij : i ≠ j) (a : R),
        Commute (TauCeti.transvectionUnit hij a) (g : GL (Fin n) R) := fun hij a ↦
      congrArg Subtype.val
        (hg ⟨_, TauCeti.transvectionUnit_mem_elementarySubgroup hij a⟩)
    have hoff : ∀ p q : Fin n, p ≠ q →
        ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p q = 0 := fun p q hpq ↦ by
      have h := commute_transvection_entry hpq.symm (1 : R) (hcomm_tr hpq.symm 1) p p
      simp only [hpq, ite_false, ite_true, mul_one] at h
      exact h.symm
    have hdiag_eq : ∀ i j : Fin n,
        ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i i =
          ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) j j := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have h := commute_transvection_entry hij (1 : R) (hcomm_tr hij 1) i j
        simpa only [ite_true, one_mul, mul_one] using h.symm
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let lam0 : R := ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i0 i0
    have hlam_comm : ∀ a : R, a * lam0 = lam0 * a := fun a ↦ by
      have h := commute_transvection_entry hi01 a (hcomm_tr hi01 a) i0 i1
      simp only [ite_true] at h
      rwa [hdiag_eq i1 i0] at h
    intro x
    apply Units.ext
    ext p q
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single q (fun k _ hkq ↦ by rw [hoff k q hkq, mul_zero])
        (fun hq ↦ absurd (Finset.mem_univ q) hq),
      Finset.sum_eq_single p (fun k _ hkp ↦ by rw [hoff p k hkp.symm, zero_mul])
        (fun hp ↦ absurd (Finset.mem_univ p) hp),
      hdiag_eq q i0, hdiag_eq p i0]
    exact hlam_comm ((x : Matrix (Fin n) (Fin n) R) p q)
  · intro hg
    rw [Subgroup.mem_center_iff] at hg ⊢
    exact fun x ↦ Subtype.ext (hg (x : GL (Fin n) R))

private lemma commutator_transvection_entry {n : ℕ} {R : Type*} [Ring R]
    {i0 i1 : Fin n} (h01 : i0 ≠ i1) :
    ((⁅TauCeti.transvectionUnit h01 (1 : R),
        TauCeti.transvectionUnit h01.symm (1 : R)⁆ : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) i0 i1 = -1 := by
  have hcomm : ⁅TauCeti.transvectionUnit h01 (1 : R),
      TauCeti.transvectionUnit h01.symm (1 : R)⁆ =
      TauCeti.transvectionUnit h01 (1 : R) * TauCeti.transvectionUnit h01.symm (1 : R) *
        TauCeti.transvectionUnit h01 (-1 : R) * TauCeti.transvectionUnit h01.symm (-1 : R) := by
    rw [commutatorElement_def, TauCeti.transvectionUnit_inv, TauCeti.transvectionUnit_inv]
  have hab00 : ((TauCeti.transvectionUnit h01 (1 : R) *
      TauCeti.transvectionUnit h01.symm (1 : R) : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) i0 i0 = 1 + 1 := by
    rw [Units.val_mul, transvectionUnit_mul_matrix_apply, transvectionUnit_apply,
      transvectionUnit_apply]
    simp [h01, h01.symm]
  have hab01 : ((TauCeti.transvectionUnit h01 (1 : R) *
      TauCeti.transvectionUnit h01.symm (1 : R) : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) i0 i1 = 1 := by
    rw [Units.val_mul, transvectionUnit_mul_matrix_apply, transvectionUnit_apply,
      transvectionUnit_apply]
    simp [h01, h01.symm]
  rw [hcomm, Units.val_mul, Units.val_mul, matrix_mul_transvectionUnit_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h h01.symm), add_zero,
    matrix_mul_transvectionUnit_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    hab01, hab00, add_mul, one_mul, ← add_assoc, add_neg_cancel, zero_add]

theorem commutatorElement_transvectionUnit_notMem_center {n : ℕ} {R : Type*} [Ring R]
    [Nontrivial R] (hn : 2 ≤ n) :
    let h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    let g2 := ⁅TauCeti.transvectionUnit h01 (1 : R), TauCeti.transvectionUnit h01.symm (1 : R)⁆
    g2 ∈ TauCeti.elementarySubgroup (Fin n) R ∧ g2 ∈ _root_.commutator (GL (Fin n) R) ∧
      (∀ hE : g2 ∈ TauCeti.elementarySubgroup (Fin n) R,
        (⟨g2, hE⟩ : TauCeti.elementarySubgroup (Fin n) R) ∈
          _root_.commutator (TauCeti.elementarySubgroup (Fin n) R)) ∧
      g2 ∉ Subgroup.center (GL (Fin n) R) := by
  intro h01 g2
  have ht01 := TauCeti.transvectionUnit_mem_elementarySubgroup (A := R) h01 1
  have ht10 := TauCeti.transvectionUnit_mem_elementarySubgroup (A := R) h01.symm 1
  refine ⟨by dsimp only [g2]; rw [commutatorElement_def]; exact mul_mem (mul_mem
      (mul_mem ht01 ht10) (inv_mem ht01)) (inv_mem ht10),
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
    fun hE ↦ ?_, fun hZ ↦ ?_⟩
  · have hE : (⟨g2, hE⟩ : TauCeti.elementarySubgroup (Fin n) R) =
        ⁅(⟨TauCeti.transvectionUnit h01 (1 : R), ht01⟩ : TauCeti.elementarySubgroup (Fin n) R),
          (⟨TauCeti.transvectionUnit h01.symm (1 : R), ht10⟩ :
            TauCeti.elementarySubgroup (Fin n) R)⁆ := Subtype.ext rfl
    rw [hE]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · rw [Subgroup.mem_center_iff] at hZ
    have h01_entry : (g2 : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨1, by omega⟩ = -1 :=
      commutator_transvection_entry h01
    have hcomm := commute_transvection_entry h01.symm (1 : R)
      (hZ (TauCeti.transvectionUnit h01.symm 1)) ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, h01_entry] at hcomm
    exact one_ne_zero (neg_eq_zero.mp hcomm.symm)

end ElementaryCenter

/-! ### Non-vacuity witness on `GL (Fin 2) ℚ` -/

section Witness

theorem steinberg_and_weyl_witness_finTwo_rat :
    let h01 : (0 : Fin 2) ≠ 1 := by decide
    let ζ : ℚˣ := ⟨2, 2⁻¹, by norm_num, by norm_num⟩
    let ξ : ℚ := 3
    let h1 : IsUnit (1 + (ζ : ℚ) * ξ) := by norm_num [ζ, ξ]
    (TauCeti.transvectionUnit h01 (ζ : ℚ) * TauCeti.transvectionUnit h01.symm ξ =
        hMat h01 ζ * hMat h01 (isUnit_inv_add ζ ξ h1).unit *
          TauCeti.transvectionUnit h01.symm ((1 + ξ * (ζ : ℚ)) * ξ) *
          TauCeti.transvectionUnit h01 (↑h1.unit⁻¹ * (ζ : ℚ))) ∧
      (hMat h01 ζ ∈ TauCeti.elementarySubgroup (Fin 2) ℚ) := by
  intro h01 ζ ξ h1
  exact ⟨transvectionUnit_mul_symm_eq h01 ζ ξ h1, hMat_mem_elementarySubgroup h01 ζ⟩

end Witness

end Papers.arxiv_2008_11773
