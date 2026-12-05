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
public import PaperLib.LinearAlgebra.Matrix.TriangularGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Bordered Unitriangular Blocks, Transvection Entries, and Center Characterization

This module provides the matrix-level building blocks underlying the prescribed Gauss
decomposition over an arbitrary division ring (`arXiv:2008.11773v3`, citing
Egorchenkova–Gordeev, Theorem 2.1):

1. **Elementary transvection entry formulas**: entrywise evaluation of left multiplication, right
   multiplication, and conjugation by `TauCeti.transvectionUnit`.
2. **Center characterization (`2 ≤ n`)**: an element of `GL (Fin n) R` lies in
   `Subgroup.center (GL (Fin n) R)` if and only if it is a central scalar multiple of `1`.
3. **Bordered blocks and Schur complement**: `succBlockGL`, `firstColUnitGL`, `firstRowUnitGL`,
   their subgroup memberships in `TauCeti.elementarySubgroup`, `Matrix.lowerUnitriangularGroup`,
   and `TauCeti.upperUnitriangularGroup`, conjugation actions by `succBlockGL δ`, and the Schur
   complement factorization `schur_complement_factorization` for matrices with `(0, 0)`-entry `1`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2008_11773`:

* `transvectionUnit_mul_apply`, `mul_transvectionUnit_apply`, `conj_transvectionUnit_apply`,
  `conj_transvectionUnit_apply_first_of_ne`, `conj_transvectionUnit_apply_second_of_ne`,
  `conj_transvectionUnit_apply_same`, `conj_transvectionUnit_apply_of_ne_of_ne`
* `conj_notMem_center`, `mem_center_gl_of_eq_ite_center`,
  `mem_center_and_eq_ite_of_mem_center_gl`, `notMem_center_gl_of_offDiag_ne_zero`
* `succBlockGL`, `succBlockGL_mem_elementarySubgroup`, `succBlockGL_mem_lowerUnitriangularGroup`,
  `succBlockGL_mem_upperUnitriangularGroup`, `succBlockGL_lastDiag`
* `firstColUnitGL`, `firstColUnitGL_mem_lowerUnitriangularGroup`,
  `conj_succBlockGL_firstColUnitGL`
* `firstRowUnitGL`, `firstRowUnitGL_mem_upperUnitriangularGroup`,
  `conj_succBlockGL_firstRowUnitGL`
* `schur_complement_factorization`

## Source correspondence

* E. A. Egorchenkova and N. L. Gordeev, *Products of commutators on a general linear group over
  a division algebra*, J. Math. Sci. **243** (2019), 561–572 (Theorem 2.1), referenced in
  `arXiv:2008.11773v3`.
-/

public section

namespace Papers.arxiv_2008_11773

open Matrix

/-! ### 1. Elementary transvection multiplication and conjugation entry formulas -/

section TransvectionEntries

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- Entrywise formula for left multiplication by `TauCeti.transvectionUnit hij ξ`. -/
theorem transvectionUnit_mul_apply {i j : ι} (hij : i ≠ j) (ξ : R) (M : Matrix ι ι R)
    (p q : ι) :
    ((TauCeti.transvectionUnit hij ξ : Matrix ι ι R) * M) p q =
      M p q + if p = i then ξ * M j q else 0 := by
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mul, Matrix.one_mul,
    Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hpi : p = i
  · subst hpi
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right hpi, Finset.sum_eq_zero]
    intro k _
    simp [Ne.symm hpi]

/-- Entrywise formula for right multiplication by `TauCeti.transvectionUnit hij ξ`. -/
theorem mul_transvectionUnit_apply (M : Matrix ι ι R) {i j : ι} (hij : i ≠ j) (ξ : R)
    (p q : ι) :
    (M * (TauCeti.transvectionUnit hij ξ : Matrix ι ι R)) p q =
      M p q + if q = j then M p i * ξ else 0 := by
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hqj : q = j
  · subst hqj
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hqj, Finset.sum_eq_zero]
    intro k _
    simp [Ne.symm hqj]

/-- Entrywise formula for conjugation by `TauCeti.transvectionUnit hij ξ`. -/
theorem conj_transvectionUnit_apply {i j : ι} (hij : i ≠ j) (ξ : R) (g : GL ι R)
    (p q : ι) :
    (((TauCeti.transvectionUnit hij ξ)⁻¹ * g * TauCeti.transvectionUnit hij ξ : GL ι R) :
        Matrix ι ι R) p q =
      ((g : Matrix ι ι R) p q - if p = i then ξ * (g : Matrix ι ι R) j q else 0) +
        if q = j then
          ((g : Matrix ι ι R) p i - if p = i then ξ * (g : Matrix ι ι R) j i else 0) * ξ
        else 0 := by
  rw [Units.val_mul, Units.val_mul, TauCeti.transvectionUnit_inv, mul_transvectionUnit_apply,
    transvectionUnit_mul_apply, transvectionUnit_mul_apply]
  simp only [neg_mul, sub_eq_add_neg]
  split_ifs <;> abel_nf

/-- Entry `(i, q)` (`q ≠ j`) after conjugating `g` by `TauCeti.transvectionUnit hij ξ`. -/
theorem conj_transvectionUnit_apply_first_of_ne {i j q : ι} (hij : i ≠ j) (ξ : R)
    (g : GL ι R) (hqj : q ≠ j) :
    (((TauCeti.transvectionUnit hij ξ)⁻¹ * g * TauCeti.transvectionUnit hij ξ : GL ι R) :
        Matrix ι ι R) i q =
      (g : Matrix ι ι R) i q - ξ * (g : Matrix ι ι R) j q := by
  rw [conj_transvectionUnit_apply]
  simp [hqj]

/-- Entry `(p, j)` (`p ≠ i`) after conjugating `g` by `TauCeti.transvectionUnit hij ξ`. -/
theorem conj_transvectionUnit_apply_second_of_ne {i j p : ι} (hij : i ≠ j) (ξ : R)
    (g : GL ι R) (hpi : p ≠ i) :
    (((TauCeti.transvectionUnit hij ξ)⁻¹ * g * TauCeti.transvectionUnit hij ξ : GL ι R) :
        Matrix ι ι R) p j =
      (g : Matrix ι ι R) p j + (g : Matrix ι ι R) p i * ξ := by
  rw [conj_transvectionUnit_apply]
  simp [hpi]

/-- Entry `(i, j)` after conjugating `g` by `TauCeti.transvectionUnit hij ξ`. -/
theorem conj_transvectionUnit_apply_same {i j : ι} (hij : i ≠ j) (ξ : R) (g : GL ι R) :
    (((TauCeti.transvectionUnit hij ξ)⁻¹ * g * TauCeti.transvectionUnit hij ξ : GL ι R) :
        Matrix ι ι R) i j =
      (g : Matrix ι ι R) i j - ξ * (g : Matrix ι ι R) j j +
        ((g : Matrix ι ι R) i i - ξ * (g : Matrix ι ι R) j i) * ξ := by
  rw [conj_transvectionUnit_apply]
  simp

/-- Entry `(p, q)` (`p ≠ i`, `q ≠ j`) is unchanged when conjugating `g` by
`TauCeti.transvectionUnit hij ξ`. -/
theorem conj_transvectionUnit_apply_of_ne_of_ne {i j p q : ι} (hij : i ≠ j) (ξ : R)
    (g : GL ι R) (hpi : p ≠ i) (hqj : q ≠ j) :
    (((TauCeti.transvectionUnit hij ξ)⁻¹ * g * TauCeti.transvectionUnit hij ξ : GL ι R) :
        Matrix ι ι R) p q =
      (g : Matrix ι ι R) p q := by
  rw [conj_transvectionUnit_apply]
  simp [hpi, hqj]

end TransvectionEntries

/-! ### 2. Center characterization for `GL (Fin n) R` in rank `n ≥ 2` -/

section Center

/-- Non-centrality in a group is preserved under conjugation. -/
theorem conj_notMem_center {G : Type*} [Group G] {g : G} (hg : g ∉ Subgroup.center G)
    (x : G) :
    x⁻¹ * g * x ∉ Subgroup.center G := by
  intro hmem
  refine hg (Subgroup.mem_center_iff.mpr fun y ↦ ?_)
  have hy := Subgroup.mem_center_iff.mp hmem (x⁻¹ * y * x)
  calc
    y * g = x * ((x⁻¹ * y * x) * (x⁻¹ * g * x)) * x⁻¹ := by group
    _ = x * ((x⁻¹ * g * x) * (x⁻¹ * y * x)) * x⁻¹ := by rw [hy]
    _ = g * y := by group

/-- A matrix in `GL ι R` whose entries equal `if p = q then c else 0` for a central scalar `c`
belongs to `Subgroup.center (GL ι R)`. -/
theorem mem_center_gl_of_eq_ite_center {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {g : GL ι R} {c : R} (hc : c ∈ Subring.center R)
    (hg : ∀ p q : ι, (g : Matrix ι ι R) p q = if p = q then c else 0) :
    g ∈ Subgroup.center (GL ι R) := by
  refine Subgroup.mem_center_iff.mpr fun h ↦ Units.ext (Matrix.ext fun p q ↦ ?_)
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single q, Finset.sum_eq_single p]
  · rw [hg q q, hg p p, ite_eq_left rfl, ite_eq_left rfl, Subring.mem_center_iff.mp hc]
  · intro k _ hkp
    rw [hg p k, ite_eq_right (Ne.symm hkp), zero_mul]
  · intro hp
    exact absurd (Finset.mem_univ p) hp
  · intro k _ hkq
    rw [hg k q, ite_eq_right hkq, mul_zero]
  · intro hq
    exact absurd (Finset.mem_univ q) hq

/-- For `2 ≤ n`, any central element `g ∈ Subgroup.center (GL (Fin n) R)` is a central scalar
multiple of the identity matrix. -/
theorem mem_center_and_eq_ite_of_mem_center_gl {R : Type*} [Ring R] {n : ℕ} (hn : 2 ≤ n)
    {g : GL (Fin n) R} (hg : g ∈ Subgroup.center (GL (Fin n) R)) :
    (g : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨0, by omega⟩ ∈ Subring.center R ∧
      ∀ p q : Fin n,
        (g : Matrix (Fin n) (Fin n) R) p q =
          if p = q then (g : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨0, by omega⟩ else 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by simpa [i0, i1] using congrArg Fin.val h
  have hcomm_tr : ∀ {i j : Fin n} (hij : i ≠ j) (x : R) (p q : Fin n),
      ((g : Matrix (Fin n) (Fin n) R) *
          (TauCeti.transvectionUnit hij x : Matrix (Fin n) (Fin n) R)) p q =
        ((TauCeti.transvectionUnit hij x : Matrix (Fin n) (Fin n) R) *
          (g : Matrix (Fin n) (Fin n) R)) p q := by
    intro i j hij x p q
    have hc := (Subgroup.mem_center_iff.mp hg (TauCeti.transvectionUnit hij x)).symm
    exact congrArg (fun u : GL (Fin n) R ↦ (u : Matrix (Fin n) (Fin n) R) p q) hc
  have hoff : ∀ {p q : Fin n}, p ≠ q → (g : Matrix (Fin n) (Fin n) R) p q = 0 := by
    intro p q hpq
    have hqp : q ≠ p := Ne.symm hpq
    have h := hcomm_tr hqp 1 p p
    rw [mul_transvectionUnit_apply, transvectionUnit_mul_apply, ite_eq_left rfl,
      ite_eq_right hpq, mul_one, add_zero] at h
    simpa using h
  have hdiag_mul : ∀ {i j : Fin n}, i ≠ j → ∀ x : R,
      (g : Matrix (Fin n) (Fin n) R) i i * x = x * (g : Matrix (Fin n) (Fin n) R) j j := by
    intro i j hij x
    have h := hcomm_tr hij x i j
    rw [mul_transvectionUnit_apply, transvectionUnit_mul_apply, ite_eq_left rfl,
      ite_eq_left rfl, hoff hij] at h
    simpa using h
  have hdiag_eq : ∀ p : Fin n,
      (g : Matrix (Fin n) (Fin n) R) p p = (g : Matrix (Fin n) (Fin n) R) i0 i0 := by
    intro p
    by_cases hp : p = i0
    · rw [hp]
    · have h := hdiag_mul hp 1
      simpa using h
  refine ⟨Subring.mem_center_iff.mpr fun x ↦ ?_, fun p q ↦ ?_⟩
  · have h := hdiag_mul h01 x
    rw [hdiag_eq i1] at h
    exact h.symm
  · by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl, hdiag_eq p]
    · rw [ite_eq_right hpq, hoff hpq]

/-- For `2 ≤ n`, any matrix in `GL (Fin n) R` with a nonzero off-diagonal entry is non-central. -/
theorem notMem_center_gl_of_offDiag_ne_zero {R : Type*} [Ring R] {n : ℕ} (hn : 2 ≤ n)
    {g : GL (Fin n) R} {p q : Fin n} (hpq : p ≠ q)
    (hne : (g : Matrix (Fin n) (Fin n) R) p q ≠ 0) :
    g ∉ Subgroup.center (GL (Fin n) R) := by
  intro hg
  have h := (mem_center_and_eq_ite_of_mem_center_gl hn hg).2 p q
  rw [ite_eq_right hpq] at h
  exact hne h

end Center

/-! ### 3. Bordered unitriangular matrices and Schur complement on `Fin (m + 1)` -/

section BorderedBlocks

variable {R : Type*} [Ring R] {m : ℕ}

private def succBlockMat (X : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun p q ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) q) (fun i ↦ Fin.cases 0 (fun j ↦ X i j) q) p

@[simp]
private lemma succBlockMat_zero_zero (X : Matrix (Fin m) (Fin m) R) :
    succBlockMat X 0 0 = 1 := rfl

@[simp]
private lemma succBlockMat_zero_succ (X : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    succBlockMat X 0 j.succ = 0 := rfl

@[simp]
private lemma succBlockMat_succ_zero (X : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    succBlockMat X i.succ 0 = 0 := rfl

@[simp]
private lemma succBlockMat_succ_succ (X : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    succBlockMat X i.succ j.succ = X i j := rfl

private lemma succBlockMat_one :
    succBlockMat (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext p q
  cases p using Fin.cases with
  | zero =>
    cases q using Fin.cases <;> simp [(Fin.succ_ne_zero _).symm]
  | succ i =>
    cases q using Fin.cases <;> simp [Matrix.one_apply, Fin.succ_inj]

private lemma succBlockMat_mul (X Y : Matrix (Fin m) (Fin m) R) :
    succBlockMat (X * Y) = succBlockMat X * succBlockMat Y := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases p using Fin.cases <;> cases q using Fin.cases <;> simp [Matrix.mul_apply]

/-- Embedding `GL (Fin m) R →* GL (Fin (m + 1)) R` sending `g` to the block matrix `1 ⊕ g`. -/
def succBlockGL : GL (Fin m) R →* GL (Fin (m + 1)) R where
  toFun g :=
    { val := succBlockMat (g : Matrix (Fin m) (Fin m) R)
      inv := succBlockMat ((g⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R)
      val_inv := by rw [← succBlockMat_mul, Units.mul_inv, succBlockMat_one]
      inv_val := by rw [← succBlockMat_mul, Units.inv_mul, succBlockMat_one] }
  map_one' := Units.ext succBlockMat_one
  map_mul' x y := Units.ext (succBlockMat_mul _ _)

/-- Entrywise formula for `succBlockGL g`. -/
theorem succBlockGL_apply (g : GL (Fin m) R) (p q : Fin (m + 1)) :
    (succBlockGL g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) p q =
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) q)
        (fun i ↦ Fin.cases 0 (fun j ↦ (g : Matrix (Fin m) (Fin m) R) i j) q) p := by
  rfl

/-- Entry `(0, 0)` of `succBlockGL g` is `1`. -/
@[simp]
theorem succBlockGL_apply_zero_zero (g : GL (Fin m) R) :
    (succBlockGL g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 0 = 1 := by
  rfl

/-- Entry `(0, j.succ)` of `succBlockGL g` is `0`. -/
@[simp]
theorem succBlockGL_apply_zero_succ (g : GL (Fin m) R) (j : Fin m) :
    (succBlockGL g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 j.succ = 0 := by
  rfl

/-- Entry `(i.succ, 0)` of `succBlockGL g` is `0`. -/
@[simp]
theorem succBlockGL_apply_succ_zero (g : GL (Fin m) R) (i : Fin m) :
    (succBlockGL g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ 0 = 0 := by
  rfl

/-- Entry `(i.succ, j.succ)` of `succBlockGL g` equals `(g : Matrix (Fin m) (Fin m) R) i j`. -/
@[simp]
theorem succBlockGL_apply_succ_succ (g : GL (Fin m) R) (i j : Fin m) :
    (succBlockGL g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ j.succ =
      (g : Matrix (Fin m) (Fin m) R) i j := by
  rfl

/-- `succBlockGL` maps `TauCeti.elementarySubgroup (Fin m) R` into
`TauCeti.elementarySubgroup (Fin (m + 1)) R`. -/
theorem succBlockGL_mem_elementarySubgroup {g : GL (Fin m) R}
    (hg : g ∈ TauCeti.elementarySubgroup (Fin m) R) :
    succBlockGL g ∈ TauCeti.elementarySubgroup (Fin (m + 1)) R := by
  have hle : (TauCeti.elementarySubgroup (Fin m) R).map succBlockGL ≤
      TauCeti.elementarySubgroup (Fin (m + 1)) R := by
    refine Subgroup.map_le_iff_le_comap.mpr (TauCeti.elementarySubgroup_le_iff.mpr ?_)
    intro i j hij a
    rw [Subgroup.mem_comap]
    have hsucc : succBlockGL (TauCeti.transvectionUnit hij a) =
        TauCeti.transvectionUnit ((Fin.succ_injective m).ne hij) a := by
      apply Units.ext
      ext p q
      cases p using Fin.cases <;> cases q using Fin.cases <;>
        simp [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.one_apply,
          Matrix.single_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]
    rw [hsucc]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup _ a
  exact hle ⟨g, hg, rfl⟩

/-- `succBlockGL` preserves membership in `Matrix.lowerUnitriangularGroup`. -/
theorem succBlockGL_mem_lowerUnitriangularGroup {v : GL (Fin m) R}
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin m) R) :
    succBlockGL v ∈ Matrix.lowerUnitriangularGroup (Fin (m + 1)) R := by
  rw [Matrix.LowerUnitriangularGroup.mem_iff, Matrix.isLowerUnitriangular_def] at hv ⊢
  refine ⟨fun p q hpq ↦ ?_, fun p ↦ ?_⟩
  · cases p using Fin.cases with
    | zero =>
      cases q using Fin.cases with
      | zero => exact absurd hpq (lt_irrefl 0)
      | succ j => simp
    | succ i =>
      cases q using Fin.cases with
      | zero => exact absurd hpq (Fin.not_lt_zero _)
      | succ j => simpa using hv.1 (Fin.succ_lt_succ_iff.mp hpq)
  · cases p using Fin.cases with
    | zero => simp
    | succ i => simpa using hv.2 i

/-- `succBlockGL` preserves membership in `TauCeti.upperUnitriangularGroup`. -/
theorem succBlockGL_mem_upperUnitriangularGroup {u : GL (Fin m) R}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin m) R) :
    succBlockGL u ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def] at hu ⊢
  refine ⟨fun p q hqp ↦ ?_, fun p ↦ ?_⟩
  · cases p using Fin.cases with
    | zero => exact absurd hqp (Fin.not_lt_zero _)
    | succ i =>
      cases q using Fin.cases with
      | zero => simp
      | succ j => simpa using hu.1 (Fin.succ_lt_succ_iff.mp hqp)
  · cases p using Fin.cases with
    | zero => simp
    | succ i => simpa using hu.2 i

/-- Applying `succBlockGL` to `diag(1, …, 1, τ)` shifts the last diagonal entry `τ` by one. -/
theorem succBlockGL_lastDiag (hm : 1 ≤ m) (τ : Rˣ) :
    succBlockGL (TauCeti.diagGL (fun i : Fin m ↦ if i.1 + 1 = m then τ else 1)) =
      TauCeti.diagGL (fun k : Fin (m + 1) ↦ if k.1 + 1 = m + 1 then τ else 1) := by
  have h0m : 0 ≠ m := by omega
  apply Units.ext
  ext p q
  cases p using Fin.cases with
  | zero =>
    cases q using Fin.cases with
    | zero => simp [TauCeti.diagGL_apply, h0m]
    | succ j => simp [TauCeti.diagGL_apply, (Fin.succ_ne_zero j).symm]
  | succ i =>
    cases q using Fin.cases with
    | zero => simp [TauCeti.diagGL_apply]
    | succ j =>
      simp only [succBlockGL_apply_succ_succ, TauCeti.diagGL_apply, Fin.succ_inj, Fin.val_succ]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]

private def firstColUnitMat (c : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun p q ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) q)
      (fun i ↦ Fin.cases (c i) (fun j ↦ (1 : Matrix (Fin m) (Fin m) R) i j) q) p

@[simp]
private lemma firstColUnitMat_zero_zero (c : Fin m → R) : firstColUnitMat c 0 0 = 1 := rfl

@[simp]
private lemma firstColUnitMat_zero_succ (c : Fin m → R) (j : Fin m) :
    firstColUnitMat c 0 j.succ = 0 := rfl

@[simp]
private lemma firstColUnitMat_succ_zero (c : Fin m → R) (i : Fin m) :
    firstColUnitMat c i.succ 0 = c i := rfl

@[simp]
private lemma firstColUnitMat_succ_succ (c : Fin m → R) (i j : Fin m) :
    firstColUnitMat c i.succ j.succ = (1 : Matrix (Fin m) (Fin m) R) i j := rfl

private lemma firstColUnitMat_zero : firstColUnitMat (0 : Fin m → R) = 1 := by
  ext p q
  cases p using Fin.cases <;> cases q using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]

private lemma firstColUnitMat_add (c d : Fin m → R) :
    firstColUnitMat (c + d) = firstColUnitMat c * firstColUnitMat d := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases p using Fin.cases with
  | zero =>
    cases q using Fin.cases <;> simp
  | succ i =>
    cases q using Fin.cases <;> simp [Matrix.one_apply]

/-- Lower unitriangular element in `GL (Fin (m + 1)) R` with subdiagonal first column `c` and
zeros elsewhere off the diagonal. -/
def firstColUnitGL (c : Fin m → R) : GL (Fin (m + 1)) R where
  val := firstColUnitMat c
  inv := firstColUnitMat (-c)
  val_inv := by rw [← firstColUnitMat_add, add_neg_cancel, firstColUnitMat_zero]
  inv_val := by rw [← firstColUnitMat_add, neg_add_cancel, firstColUnitMat_zero]

/-- Entrywise formula for `firstColUnitGL c`. -/
theorem firstColUnitGL_apply (c : Fin m → R) (p q : Fin (m + 1)) :
    (firstColUnitGL c : Matrix (Fin (m + 1)) (Fin (m + 1)) R) p q =
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) q)
        (fun i ↦ Fin.cases (c i) (fun j ↦ (1 : Matrix (Fin m) (Fin m) R) i j) q) p := by
  rfl

/-- The inverse of `firstColUnitGL c` is `firstColUnitGL (-c)`. -/
@[simp]
theorem firstColUnitGL_inv (c : Fin m → R) :
    (firstColUnitGL c)⁻¹ = firstColUnitGL (-c) := by
  exact Units.ext rfl

/-- `firstColUnitGL 0` is the identity in `GL (Fin (m + 1)) R`. -/
@[simp]
theorem firstColUnitGL_zero :
    firstColUnitGL (0 : Fin m → R) = 1 := by
  exact Units.ext firstColUnitMat_zero

/-- Entry `(0, 0)` of `firstColUnitGL c` is `1`. -/
@[simp]
theorem firstColUnitGL_apply_zero_zero (c : Fin m → R) :
    (firstColUnitGL c : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 0 = 1 := by
  rfl

/-- Entry `(0, j.succ)` of `firstColUnitGL c` is `0`. -/
@[simp]
theorem firstColUnitGL_apply_zero_succ (c : Fin m → R) (j : Fin m) :
    (firstColUnitGL c : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 j.succ = 0 := by
  rfl

/-- Entry `(i.succ, 0)` of `firstColUnitGL c` is `c i`. -/
@[simp]
theorem firstColUnitGL_apply_succ_zero (c : Fin m → R) (i : Fin m) :
    (firstColUnitGL c : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ 0 = c i := by
  rfl

/-- Entry `(i.succ, j.succ)` of `firstColUnitGL c` is `(1 : Matrix (Fin m) (Fin m) R) i j`. -/
@[simp]
theorem firstColUnitGL_apply_succ_succ (c : Fin m → R) (i j : Fin m) :
    (firstColUnitGL c : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ j.succ =
      (1 : Matrix (Fin m) (Fin m) R) i j := by
  rfl

/-- Every `firstColUnitGL c` belongs to `Matrix.lowerUnitriangularGroup (Fin (m + 1)) R`. -/
theorem firstColUnitGL_mem_lowerUnitriangularGroup (c : Fin m → R) :
    firstColUnitGL c ∈ Matrix.lowerUnitriangularGroup (Fin (m + 1)) R := by
  rw [Matrix.LowerUnitriangularGroup.mem_iff, Matrix.isLowerUnitriangular_def]
  refine ⟨fun p q hpq ↦ ?_, fun p ↦ ?_⟩
  · cases p using Fin.cases with
    | zero =>
      cases q using Fin.cases with
      | zero => exact absurd hpq (lt_irrefl 0)
      | succ j => simp
    | succ i =>
      cases q using Fin.cases with
      | zero => exact absurd hpq (Fin.not_lt_zero _)
      | succ j =>
        have hij : i ≠ j := (Fin.succ_lt_succ_iff.mp hpq).ne
        simp [hij]
  · cases p using Fin.cases <;> simp

private lemma succBlockMat_mul_firstColUnitMat (X : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    succBlockMat X * firstColUnitMat c =
      Matrix.of fun p q ↦
        Fin.cases (Fin.cases 1 (fun _ ↦ 0) q)
          (fun i ↦ Fin.cases ((X *ᵥ c) i) (fun j ↦ X i j) q) p := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases p using Fin.cases with
  | zero => cases q using Fin.cases <;> simp
  | succ i =>
    cases q using Fin.cases with
    | zero => simp [Matrix.mulVec, dotProduct]
    | succ j => simp [Matrix.one_apply]

/-- Conjugation action of `succBlockGL δ` on `firstColUnitGL c`. -/
theorem conj_succBlockGL_firstColUnitGL (δ : GL (Fin m) R) (c : Fin m → R) :
    (succBlockGL δ)⁻¹ * firstColUnitGL c * succBlockGL δ =
      firstColUnitGL (((δ⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) *ᵥ c) := by
  apply Units.ext
  change succBlockMat ((δ⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) * firstColUnitMat c *
      succBlockMat (δ : Matrix (Fin m) (Fin m) R) =
    firstColUnitMat (((δ⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) *ᵥ c)
  rw [succBlockMat_mul_firstColUnitMat]
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases p using Fin.cases with
  | zero => cases q using Fin.cases <;> simp
  | succ i =>
    cases q using Fin.cases with
    | zero => simp
    | succ j =>
      have hinv := congrArg (fun M : Matrix (Fin m) (Fin m) R ↦ M i j) δ.inv_mul
      simpa [Matrix.mul_apply] using hinv

private def firstRowUnitMat (r : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun p q ↦
    Fin.cases (Fin.cases 1 (fun j ↦ r j) q)
      (fun i ↦ Fin.cases 0 (fun j ↦ (1 : Matrix (Fin m) (Fin m) R) i j) q) p

@[simp]
private lemma firstRowUnitMat_zero_zero (r : Fin m → R) : firstRowUnitMat r 0 0 = 1 := rfl

@[simp]
private lemma firstRowUnitMat_zero_succ (r : Fin m → R) (j : Fin m) :
    firstRowUnitMat r 0 j.succ = r j := rfl

@[simp]
private lemma firstRowUnitMat_succ_zero (r : Fin m → R) (i : Fin m) :
    firstRowUnitMat r i.succ 0 = 0 := rfl

@[simp]
private lemma firstRowUnitMat_succ_succ (r : Fin m → R) (i j : Fin m) :
    firstRowUnitMat r i.succ j.succ = (1 : Matrix (Fin m) (Fin m) R) i j := rfl

private lemma firstRowUnitMat_zero : firstRowUnitMat (0 : Fin m → R) = 1 := by
  ext p q
  cases p using Fin.cases <;> cases q using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]

private lemma firstRowUnitMat_add (r s : Fin m → R) :
    firstRowUnitMat (r + s) = firstRowUnitMat r * firstRowUnitMat s := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases p using Fin.cases with
  | zero =>
    cases q using Fin.cases with
    | zero => simp
    | succ j => simp [Matrix.one_apply, add_comm]
  | succ i =>
    cases q using Fin.cases <;> simp [Matrix.one_apply]

/-- Upper unitriangular element in `GL (Fin (m + 1)) R` with superdiagonal first row `r` and
zeros elsewhere off the diagonal. -/
def firstRowUnitGL (r : Fin m → R) : GL (Fin (m + 1)) R where
  val := firstRowUnitMat r
  inv := firstRowUnitMat (-r)
  val_inv := by rw [← firstRowUnitMat_add, add_neg_cancel, firstRowUnitMat_zero]
  inv_val := by rw [← firstRowUnitMat_add, neg_add_cancel, firstRowUnitMat_zero]

/-- Entrywise formula for `firstRowUnitGL r`. -/
theorem firstRowUnitGL_apply (r : Fin m → R) (p q : Fin (m + 1)) :
    (firstRowUnitGL r : Matrix (Fin (m + 1)) (Fin (m + 1)) R) p q =
      Fin.cases (Fin.cases 1 (fun j ↦ r j) q)
        (fun i ↦ Fin.cases 0 (fun j ↦ (1 : Matrix (Fin m) (Fin m) R) i j) q) p := by
  rfl

/-- The inverse of `firstRowUnitGL r` is `firstRowUnitGL (-r)`. -/
@[simp]
theorem firstRowUnitGL_inv (r : Fin m → R) :
    (firstRowUnitGL r)⁻¹ = firstRowUnitGL (-r) := by
  exact Units.ext rfl

/-- `firstRowUnitGL 0` is the identity in `GL (Fin (m + 1)) R`. -/
@[simp]
theorem firstRowUnitGL_zero :
    firstRowUnitGL (0 : Fin m → R) = 1 := by
  exact Units.ext firstRowUnitMat_zero

/-- Entry `(0, 0)` of `firstRowUnitGL r` is `1`. -/
@[simp]
theorem firstRowUnitGL_apply_zero_zero (r : Fin m → R) :
    (firstRowUnitGL r : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 0 = 1 := by
  rfl

/-- Entry `(0, j.succ)` of `firstRowUnitGL r` is `r j`. -/
@[simp]
theorem firstRowUnitGL_apply_zero_succ (r : Fin m → R) (j : Fin m) :
    (firstRowUnitGL r : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 j.succ = r j := by
  rfl

/-- Entry `(i.succ, 0)` of `firstRowUnitGL r` is `0`. -/
@[simp]
theorem firstRowUnitGL_apply_succ_zero (r : Fin m → R) (i : Fin m) :
    (firstRowUnitGL r : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ 0 = 0 := by
  rfl

/-- Entry `(i.succ, j.succ)` of `firstRowUnitGL r` is `(1 : Matrix (Fin m) (Fin m) R) i j`. -/
@[simp]
theorem firstRowUnitGL_apply_succ_succ (r : Fin m → R) (i j : Fin m) :
    (firstRowUnitGL r : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ j.succ =
      (1 : Matrix (Fin m) (Fin m) R) i j := by
  rfl

/-- Every `firstRowUnitGL r` belongs to `TauCeti.upperUnitriangularGroup (Fin (m + 1)) R`. -/
theorem firstRowUnitGL_mem_upperUnitriangularGroup (r : Fin m → R) :
    firstRowUnitGL r ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun p q hqp ↦ ?_, fun p ↦ ?_⟩
  · cases p using Fin.cases with
    | zero => exact absurd hqp (Fin.not_lt_zero _)
    | succ i =>
      cases q using Fin.cases with
      | zero => simp
      | succ j =>
        have hij : i ≠ j := (Fin.succ_lt_succ_iff.mp hqp).ne'
        simp [hij]
  · cases p using Fin.cases <;> simp

private lemma firstRowUnitMat_mul_succBlockMat (r : Fin m → R) (Y : Matrix (Fin m) (Fin m) R) :
    firstRowUnitMat r * succBlockMat Y =
      Matrix.of fun p q ↦
        Fin.cases (Fin.cases 1 (fun j ↦ (r ᵥ* Y) j) q)
          (fun i ↦ Fin.cases 0 (fun j ↦ Y i j) q) p := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases p using Fin.cases with
  | zero =>
    cases q using Fin.cases with
    | zero => simp
    | succ j => simp [Matrix.vecMul, dotProduct]
  | succ i =>
    cases q using Fin.cases with
    | zero => simp
    | succ j => simp [Matrix.one_apply]

/-- Conjugation action of `succBlockGL δ` on `firstRowUnitGL r`. -/
theorem conj_succBlockGL_firstRowUnitGL (δ : GL (Fin m) R) (r : Fin m → R) :
    (succBlockGL δ)⁻¹ * firstRowUnitGL r * succBlockGL δ =
      firstRowUnitGL (r ᵥ* (δ : Matrix (Fin m) (Fin m) R)) := by
  apply Units.ext
  change succBlockMat ((δ⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) * firstRowUnitMat r *
      succBlockMat (δ : Matrix (Fin m) (Fin m) R) =
    firstRowUnitMat (r ᵥ* (δ : Matrix (Fin m) (Fin m) R))
  rw [Matrix.mul_assoc, firstRowUnitMat_mul_succBlockMat]
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases p using Fin.cases with
  | zero => cases q using Fin.cases <;> simp
  | succ i =>
    cases q using Fin.cases with
    | zero => simp
    | succ j =>
      have hinv := congrArg (fun M : Matrix (Fin m) (Fin m) R ↦ M i j) δ.inv_mul
      simpa [Matrix.mul_apply] using hinv

/-- Schur complement factorization: if `(A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 0 = 1`, then
`A = firstColUnitGL c * succBlockGL S * firstRowUnitGL r` with `S ∈ GL (Fin m) R` given by
`S i j = A i.succ j.succ - A i.succ 0 * A 0 j.succ`. -/
theorem schur_complement_factorization (A : GL (Fin (m + 1)) R)
    (hA00 : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 0 = 1) :
    ∃ S : GL (Fin m) R,
      A = firstColUnitGL (fun i ↦ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ 0) *
            succBlockGL S *
            firstRowUnitGL (fun j ↦ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 j.succ) ∧
        ∀ i j : Fin m,
          (S : Matrix (Fin m) (Fin m) R) i j =
            (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ j.succ -
              (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ 0 *
                (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 j.succ := by
  let Amat : Matrix (Fin (m + 1)) (Fin (m + 1)) R := A
  let c : Fin m → R := fun i ↦ Amat i.succ 0
  let r : Fin m → R := fun j ↦ Amat 0 j.succ
  let M : GL (Fin (m + 1)) R := (firstColUnitGL c)⁻¹ * A * (firstRowUnitGL r)⁻¹
  have hM_left : ∀ p q : Fin (m + 1),
      (((firstColUnitGL c)⁻¹ * A : GL (Fin (m + 1)) R) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) R) p q =
        Fin.cases (Amat 0 q) (fun i ↦ Amat i.succ q - c i * Amat 0 q) p := by
    intro p q
    rw [Units.val_mul, firstColUnitGL_inv, Matrix.mul_apply, Fin.sum_univ_succ]
    cases p using Fin.cases with
    | zero => simp [Amat]
    | succ i =>
      simp [Amat, Matrix.one_apply, sub_eq_add_neg, add_comm]
  have hM_entries : (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      succBlockMat (Matrix.of fun i j ↦ Amat i.succ j.succ - c i * r j) := by
    ext p q
    dsimp only [M]
    rw [Units.val_mul, firstRowUnitGL_inv, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [hM_left]
    cases p using Fin.cases with
    | zero =>
      cases q using Fin.cases with
      | zero => simp [Amat, hA00]
      | succ j => simp [Amat, Matrix.one_apply, hA00, r]
    | succ i =>
      cases q using Fin.cases with
      | zero => simp [Amat, hA00, c]
      | succ j => simp [Amat, Matrix.one_apply, hA00, c, r]
  let Smat : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ Amat i.succ j.succ - c i * r j
  let Nmat : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i j ↦
      ((M⁻¹ : GL (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ j.succ
  have hSN : Smat * Nmat = 1 := by
    ext i j
    have h1 := congrArg (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) R ↦ X i.succ j.succ) M.mul_inv
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hM_entries] at h1
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj, Smat, Nmat] using h1
  have hNS : Nmat * Smat = 1 := by
    ext i j
    have h1 := congrArg (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) R ↦ X i.succ j.succ) M.inv_mul
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hM_entries] at h1
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj, Smat, Nmat] using h1
  let S : GL (Fin m) R := ⟨Smat, Nmat, hSN, hNS⟩
  have hM_eq : M = succBlockGL S := Units.ext hM_entries
  refine ⟨S, ?_, fun i j ↦ rfl⟩
  dsimp only [M] at hM_eq
  calc
    A = firstColUnitGL c * ((firstColUnitGL c)⁻¹ * A * (firstRowUnitGL r)⁻¹) *
          firstRowUnitGL r := by
      group
    _ = firstColUnitGL c * succBlockGL S * firstRowUnitGL r := by rw [hM_eq]

end BorderedBlocks

end Papers.arxiv_2008_11773
