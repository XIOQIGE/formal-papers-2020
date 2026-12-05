module

public import PaperLib.Algebra.Quaternion.RotationCover
public import PaperLib.NumberTheory.QuadraticForm.LipschitzQuaternion
public import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Hurwitz
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Quaternions, Polar Decompositions, and Lipschitz and Hurwitz Orders

This module formalizes the quaternion algebra, polar decompositions, and integral orders from the
mathematical glossary: real Hamilton quaternions `ℍ[ℝ]` (`ℝ⁴` and `ℂ²` decompositions), norm and
multiplicative inverse laws, multiplicative polar group isomorphisms for `ℍ[ℝ]ˣ`, `ℝˣ`, and
`ℂˣ` onto unit spheres times positive reals, and the Lipschitz and Hurwitz subrings of `ℍ[ℝ]`.

## Main declarations

* `Papers.arxiv_2002_12813.normSq_pos_iff_ne_zero`: positivity of `q^* * q = q * q^* = |q|²` for
  `q ≠ 0` in `ℍ[ℝ]`.
* `Papers.arxiv_2002_12813.inv_eq_normSq_inv_smul_star`: explicit inverse `q⁻¹ = |q|⁻² q^*`.
* `Papers.arxiv_2002_12813.quat_basis_mul_table`,
  `Papers.arxiv_2002_12813.quat_finFour_complexProd_decomp`: quaternion basis multiplication
  table and `ℝ⁴` / `ℂ²` decompositions.
* `Papers.arxiv_2002_12813.posRealUnits`: the multiplicative subgroup `ℝ^\times_+`.
* `Papers.arxiv_2002_12813.quatUnitsPolarEquiv`, `realUnitsPolarEquiv`,
  `complexUnitsPolarEquiv`: multiplicative polar group isomorphisms onto `unitary × posRealUnits`,
  with unit-sphere identifications (`mem_unitary_quat_iff_mem_sphere`,
  `mem_unitary_real_iff`, `mem_unitary_complex_iff_mem_sphere`).
* `Papers.arxiv_2002_12813.mem_lipschitzSubring_real_iff_coords`: integer coordinate
  characterization of Lipschitz quaternions in `ℍ[ℝ]`.
* `Papers.arxiv_2002_12813.two_mem_and_inv_two_notMem_lipschitzSubring`: `lipschitzSubring ℝ`
  is not closed under division in `ℍ[ℝ]`.
* `Papers.arxiv_2002_12813.hurwitzToReal`, `Papers.arxiv_2002_12813.hurwitzSubring`,
  `Papers.arxiv_2002_12813.mem_hurwitzSubring_iff_coords`,
  `Papers.arxiv_2002_12813.lipschitzSubring_le_hurwitzSubring`: Hurwitz quaternion subring in
  `ℍ[ℝ]` and its all-integer / all-half-odd-integer coordinate characterization.

## Source correspondence

Formalizes `main.tex` (`arXiv:2002.12813v1`):
* §3.2.1 (lines 264–314): basis relations (`Quaternion.basisI_sq`, `Quaternion.basisI_mul_basisJ`
  from `LipschitzQuaternion`), `ℝ⁴` and `ℂ²` decompositions (`Quaternion.finFourLinearEquiv`,
  `Quaternion.complexProdLinearEquiv`), norm/inverse, and polar decompositions.
* §3.2.2 (lines 315–320): Lipschitz and Hurwitz subrings of `ℍ[ℝ]`.

## Formalization Notes

* §3.2.1 (line 271): `jk = i = -kh` is a minor letter typo for `jk = i = -kj` (captured by
  `Quaternion.basisJ_mul_basisK` and `Quaternion.basisK_mul_basisJ`).
-/

public section

namespace Papers.arxiv_2002_12813

open scoped Matrix Quaternion

/-! ### 1. Conjugate norm, inverse, and multiplicative polar decompositions -/

private theorem normSq_pos_iff {q : ℍ[ℝ]} : 0 < Quaternion.normSq q ↔ q ≠ 0 := by
  constructor
  · intro h h0
    rw [h0, map_zero] at h
    exact lt_irrefl 0 h
  · intro hne
    have h0 : Quaternion.normSq q ≠ 0 := fun h ↦ hne (Quaternion.normSq_eq_zero.mp h)
    exact lt_of_le_of_ne Quaternion.normSq_nonneg h0.symm

/-- For `q : ℍ[ℝ]`, `q^* * q = q * q^* = |q|²` and `|q|² > 0` if and only if `q ≠ 0`. -/
theorem normSq_pos_iff_ne_zero (q : ℍ[ℝ]) :
    star q * q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) ∧
      q * star q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) ∧
      (0 < Quaternion.normSq q ↔ q ≠ 0) :=
  ⟨Quaternion.star_mul_self q, Quaternion.self_mul_star q, normSq_pos_iff⟩

/-- Every real quaternion `q` has multiplicative inverse `q⁻¹ = (normSq q)⁻¹ • star q`. -/
theorem inv_eq_normSq_inv_smul_star (q : ℍ[ℝ]) :
    q⁻¹ = (Quaternion.normSq q)⁻¹ • star q := by
  rw [Quaternion.inv_def, Algebra.smul_def]

/-- Standard basis multiplication rules in `ℍ[ℝ]`: `i² = j² = k² = -1`, `ij = k = -ji`,
`jk = i = -kj`, and `ki = j = -ik`. -/
theorem quat_basis_mul_table :
    Quaternion.basisI ℝ * Quaternion.basisI ℝ = -1 ∧
      Quaternion.basisJ ℝ * Quaternion.basisJ ℝ = -1 ∧
      Quaternion.basisK ℝ * Quaternion.basisK ℝ = -1 ∧
      Quaternion.basisI ℝ * Quaternion.basisJ ℝ = Quaternion.basisK ℝ ∧
      Quaternion.basisJ ℝ * Quaternion.basisI ℝ = -Quaternion.basisK ℝ ∧
      Quaternion.basisJ ℝ * Quaternion.basisK ℝ = Quaternion.basisI ℝ ∧
      Quaternion.basisK ℝ * Quaternion.basisJ ℝ = -Quaternion.basisI ℝ ∧
      Quaternion.basisK ℝ * Quaternion.basisI ℝ = Quaternion.basisJ ℝ ∧
      Quaternion.basisI ℝ * Quaternion.basisK ℝ = -Quaternion.basisJ ℝ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- Every quaternion `q : ℍ[ℝ]` decomposes over `ℝ⁴` via `Quaternion.finFourLinearEquiv` and
as `z₀ + z₁ j` (`z₀, z₁ ∈ ℂ`) via `Quaternion.complexProdLinearEquiv`. -/
theorem quat_finFour_complexProd_decomp (q : ℍ[ℝ]) :
    q = Quaternion.finFourLinearEquiv ![q.re, q.imI, q.imJ, q.imK] ∧
      q = ((⟨q.re, q.imI⟩ : ℂ) : ℍ[ℝ]) +
        ((⟨q.imJ, q.imK⟩ : ℂ) : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ∧
      Quaternion.complexProdLinearEquiv (⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩) = q := by
  refine ⟨by ext <;> simp, ?_, by ext <;> simp⟩
  rw [← Quaternion.complexProdLinearEquiv_eq_add_mul_j]
  ext <;> simp

/-- The subgroup `ℝ^\times_+` of positive units in `ℝˣ`. -/
def posRealUnits : Subgroup ℝˣ where
  carrier := {u : ℝˣ | 0 < (u : ℝ)}
  one_mem' := by
    change (0 : ℝ) < ((1 : ℝˣ) : ℝ)
    exact zero_lt_one
  mul_mem' {a b} ha hb := by
    change 0 < ((a * b : ℝˣ) : ℝ)
    rw [Units.val_mul]
    exact mul_pos ha hb
  inv_mem' {a} ha := by
    change 0 < ((a⁻¹ : ℝˣ) : ℝ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

/-- Membership characterization for `posRealUnits`: `u ∈ posRealUnits ↔ 0 < (u : ℝ)`. -/
@[simp]
theorem mem_posRealUnits_iff {u : ℝˣ} : u ∈ posRealUnits ↔ 0 < (u : ℝ) :=
  (Iff.rfl)

/-- Construct a positive real unit from `r : ℝ` and `0 < r`. -/
noncomputable def mkPosRealUnit (r : ℝ) (hr : 0 < r) : posRealUnits :=
  ⟨Units.mk0 r hr.ne', by
    rw [mem_posRealUnits_iff, Units.val_mk0]
    exact hr⟩

@[simp]
theorem coe_mkPosRealUnit (r : ℝ) (hr : 0 < r) :
    ((mkPosRealUnit r hr : ℝˣ) : ℝ) = r :=
  (Units.val_mk0 hr.ne')

private theorem norm_pos_of_quat_unit (u : ℍ[ℝ]ˣ) : 0 < ‖(u : ℍ[ℝ])‖ :=
  norm_pos_iff.mpr u.ne_zero

private theorem norm_inv_smul_mem_unitary (u : ℍ[ℝ]ˣ) :
    ‖(u : ℍ[ℝ])‖⁻¹ • (u : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_smul,
    Quaternion.normSq_eq_norm_mul_self]
  have hpos : ‖(u : ℍ[ℝ])‖ ≠ 0 := (norm_pos_of_quat_unit u).ne'
  field_simp [hpos]

/-- Polar group isomorphism `ℍ[ℝ]ˣ ≃* unitary ℍ[ℝ] × posRealUnits` sending `q` to
`(‖q‖⁻¹ • q, ‖q‖)`. -/
noncomputable def quatUnitsPolarEquiv : ℍ[ℝ]ˣ ≃* unitary ℍ[ℝ] × posRealUnits where
  toFun u :=
    (⟨‖(u : ℍ[ℝ])‖⁻¹ • (u : ℍ[ℝ]), norm_inv_smul_mem_unitary u⟩,
      mkPosRealUnit ‖(u : ℍ[ℝ])‖ (norm_pos_of_quat_unit u))
  invFun p :=
    Units.mk0 ((p.2.1 : ℝ) • (p.1 : ℍ[ℝ])) <| by
      have hr_pos : 0 < (p.2.1 : ℝ) := mem_posRealUnits_iff.mp p.2.2
      have hq : (p.1 : ℍ[ℝ]) ≠ 0 := by
        intro h0
        have hn := (Quaternion.mem_unitary_iff_normSq_eq_one (p.1 : ℍ[ℝ])).mp p.1.2
        rw [h0, map_zero] at hn
        exact zero_ne_one hn
      exact smul_ne_zero hr_pos.ne' hq
  left_inv u := by
    apply Units.ext
    rw [Units.val_mk0, coe_mkPosRealUnit, smul_smul,
      mul_inv_cancel₀ (norm_pos_of_quat_unit u).ne', one_smul]
  right_inv := by
    rintro ⟨q, ⟨r, hr⟩⟩
    have hr_pos : 0 < (r : ℝ) := mem_posRealUnits_iff.mp hr
    have hq_norm : ‖(q : ℍ[ℝ])‖ = 1 := by
      have hn := (Quaternion.mem_unitary_iff_normSq_eq_one (q : ℍ[ℝ])).mp q.2
      rw [Quaternion.normSq_eq_norm_mul_self] at hn
      nlinarith [norm_nonneg (q : ℍ[ℝ])]
    have hnorm : ‖(r : ℝ) • (q : ℍ[ℝ])‖ = (r : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hq_norm, mul_one]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Units.ext ?_))
    · dsimp only
      rw [Units.val_mk0, hnorm, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    · dsimp only
      rw [coe_mkPosRealUnit, Units.val_mk0, hnorm]
  map_mul' u v := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Units.ext ?_))
    · dsimp only [Prod.snd_mul, Prod.fst_mul, Submonoid.coe_mul]
      rw [Units.val_mul, norm_mul, mul_inv_rev, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, mul_comm]
    · dsimp only [Prod.snd_mul, Subgroup.coe_mul, Units.val_mul]
      rw [coe_mkPosRealUnit, coe_mkPosRealUnit, coe_mkPosRealUnit, norm_mul]

@[simp]
theorem coe_fst_quatUnitsPolarEquiv (u : ℍ[ℝ]ˣ) :
    ((quatUnitsPolarEquiv u).1 : ℍ[ℝ]) = ‖(u : ℍ[ℝ])‖⁻¹ • (u : ℍ[ℝ]) :=
  (rfl)

@[simp]
theorem coe_snd_quatUnitsPolarEquiv (u : ℍ[ℝ]ˣ) :
    (((quatUnitsPolarEquiv u).2 : ℝˣ) : ℝ) = ‖(u : ℍ[ℝ])‖ :=
  coe_mkPosRealUnit ‖(u : ℍ[ℝ])‖ (norm_pos_of_quat_unit u)

/-- Under `Quaternion.linearIsometryEquivTuple`, the unit quaternion group `unitary ℍ[ℝ]` maps
onto the Euclidean `3`-sphere `S³ ⊂ ℝ⁴`. -/
theorem mem_unitary_quat_iff_mem_sphere (q : ℍ[ℝ]) :
    q ∈ unitary ℍ[ℝ] ↔
      Quaternion.linearIsometryEquivTuple q ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one, mem_sphere_zero_iff_norm,
    LinearIsometryEquiv.norm_map, Quaternion.normSq_eq_norm_mul_self]
  constructor
  · intro h
    nlinarith [norm_nonneg q]
  · intro h
    rw [h, mul_one]

/-- The `0`-sphere `unitary ℝ` consists precisely of `1` and `-1`. -/
theorem mem_unitary_real_iff (x : ℝ) : x ∈ unitary ℝ ↔ x = 1 ∨ x = -1 := by
  rw [Unitary.mem_iff]
  simp only [star_trivial, and_self, ← sq, sq_eq_one_iff]

/-- Polar group isomorphism `ℝˣ ≃* unitary ℝ × posRealUnits` sending `x` to `(|x|⁻¹ x, |x|)`. -/
noncomputable def realUnitsPolarEquiv : ℝˣ ≃* unitary ℝ × posRealUnits where
  toFun u :=
    (⟨|(u : ℝ)|⁻¹ * (u : ℝ), by
        rw [mem_unitary_real_iff]
        rcases lt_or_gt_of_ne u.ne_zero with hneg | hpos
        · right; rw [abs_of_neg hneg]; field_simp [hneg.ne]
        · left; rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩,
      mkPosRealUnit |(u : ℝ)| (abs_pos.mpr u.ne_zero))
  invFun p :=
    Units.mk0 ((p.2.1 : ℝ) * (p.1 : ℝ)) <| by
      have hr_pos : 0 < (p.2.1 : ℝ) := mem_posRealUnits_iff.mp p.2.2
      have h1 : (p.1 : ℝ) ≠ 0 := by
        rcases (mem_unitary_real_iff p.1).mp p.1.2 with h | h <;> linarith
      exact mul_ne_zero hr_pos.ne' h1
  left_inv u := by
    apply Units.ext
    rw [Units.val_mk0, coe_mkPosRealUnit]
    have hne : |(u : ℝ)| ≠ 0 := (abs_pos.mpr u.ne_zero).ne'
    field_simp [hne]
  right_inv := by
    rintro ⟨s, ⟨r, hr⟩⟩
    have hr_pos : 0 < (r : ℝ) := mem_posRealUnits_iff.mp hr
    have hs_abs : |(s : ℝ)| = 1 := by
      rcases (mem_unitary_real_iff s).mp s.2 with h | h <;> simp [h]
    have habs : |(r : ℝ) * (s : ℝ)| = (r : ℝ) := by
      rw [abs_mul, abs_of_pos hr_pos, hs_abs, mul_one]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Units.ext ?_))
    · dsimp only
      rw [Units.val_mk0, habs]
      field_simp [hr_pos.ne']
    · dsimp only
      rw [coe_mkPosRealUnit, Units.val_mk0, habs]
  map_mul' u v := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Units.ext ?_))
    · dsimp only [Prod.fst_mul, Submonoid.coe_mul]
      rw [Units.val_mul, abs_mul, mul_inv_rev]
      ring
    · dsimp only [Prod.snd_mul, Subgroup.coe_mul, Units.val_mul]
      rw [coe_mkPosRealUnit, coe_mkPosRealUnit, coe_mkPosRealUnit, abs_mul]

/-- Polar group isomorphism `ℂˣ ≃* unitary ℂ × posRealUnits` sending `z` to `(‖z‖⁻¹ z, ‖z‖)`. -/
noncomputable def complexUnitsPolarEquiv : ℂˣ ≃* unitary ℂ × posRealUnits where
  toFun u :=
    (⟨((‖(u : ℂ)‖⁻¹ : ℝ) : ℂ) * (u : ℂ), by
        rw [Unitary.mem_iff]
        have hpos : ‖(u : ℂ)‖ ≠ 0 := (norm_pos_iff.mpr u.ne_zero).ne'
        have hconj : star (((‖(u : ℂ)‖⁻¹ : ℝ) : ℂ) * (u : ℂ)) *
            (((‖(u : ℂ)‖⁻¹ : ℝ) : ℂ) * (u : ℂ)) = 1 := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]
          calc (starRingEnd ℂ) (u : ℂ) * ((‖(u : ℂ)‖⁻¹ : ℝ) : ℂ) *
                (((‖(u : ℂ)‖⁻¹ : ℝ) : ℂ) * (u : ℂ))
              = ((‖(u : ℂ)‖⁻¹ : ℝ) : ℂ) ^ 2 * ((u : ℂ) * (starRingEnd ℂ) (u : ℂ)) := by ring
            _ = ((‖(u : ℂ)‖⁻¹ : ℝ) : ℂ) ^ 2 * ((‖(u : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            _ = 1 := by
                push_cast
                field_simp [hpos]
        exact ⟨hconj, by rw [mul_comm]; exact hconj⟩⟩,
      mkPosRealUnit ‖(u : ℂ)‖ (norm_pos_iff.mpr u.ne_zero))
  invFun p :=
    Units.mk0 (((p.2.1 : ℝ) : ℂ) * (p.1 : ℂ)) <| by
      have hr_pos : 0 < (p.2.1 : ℝ) := mem_posRealUnits_iff.mp p.2.2
      have hp1 : (p.1 : ℂ) ≠ 0 := by
        intro h0
        have h := (Unitary.mem_iff.mp p.1.2).1
        rw [h0, mul_zero] at h
        exact zero_ne_one h
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') hp1
  left_inv u := by
    apply Units.ext
    rw [Units.val_mk0, coe_mkPosRealUnit]
    have hpos : (‖(u : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr u.ne_zero).ne'
    push_cast
    field_simp [hpos]
  right_inv := by
    rintro ⟨z, ⟨r, hr⟩⟩
    have hr_pos : 0 < (r : ℝ) := mem_posRealUnits_iff.mp hr
    have hz_norm : ‖(z : ℂ)‖ = 1 := by
      have h := congrArg Complex.re (Unitary.mem_iff.mp z.2).2
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.one_re] at h
      nlinarith [norm_nonneg (z : ℂ)]
    have hnorm : ‖((r : ℝ) : ℂ) * (z : ℂ)‖ = (r : ℝ) := by
      rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, hz_norm, mul_one]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Units.ext ?_))
    · dsimp only
      rw [Units.val_mk0, hnorm]
      have hrC : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast
      field_simp [hrC]
    · dsimp only
      rw [coe_mkPosRealUnit, Units.val_mk0, hnorm]
  map_mul' u v := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Units.ext ?_))
    · dsimp only [Prod.fst_mul, Submonoid.coe_mul]
      rw [Units.val_mul, norm_mul, mul_inv_rev]
      push_cast
      ring
    · dsimp only [Prod.snd_mul, Subgroup.coe_mul, Units.val_mul]
      rw [coe_mkPosRealUnit, coe_mkPosRealUnit, coe_mkPosRealUnit, norm_mul]

/-- The unit circle `unitary ℂ` coincides with `Metric.sphere (0 : ℂ) 1`. -/
theorem mem_unitary_complex_iff_mem_sphere (z : ℂ) :
    z ∈ unitary ℂ ↔ z ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Unitary.mem_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨_, h⟩
    have hre := congrArg Complex.re h
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      Complex.one_re] at hre
    nlinarith [norm_nonneg z]
  · intro hn
    have hmul : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow,
        Complex.ofReal_one]
    exact ⟨by rwa [mul_comm], hmul⟩

/-! ### 2. Lipschitz and Hurwitz subrings of `ℍ[ℝ]` -/

/-- Coordinate characterization of Lipschitz quaternions in `ℍ[ℝ]`:
`q ∈ Quaternion.lipschitzSubring ℝ` if and only if all four coordinates are integers. -/
theorem mem_lipschitzSubring_real_iff_coords (q : ℍ[ℝ]) :
    q ∈ Quaternion.lipschitzSubring ℝ ↔
      (∃ a₀ : ℤ, q.re = a₀) ∧ (∃ a₁ : ℤ, q.imI = a₁) ∧
        (∃ a₂ : ℤ, q.imJ = a₂) ∧ (∃ a₃ : ℤ, q.imK = a₃) := by
  rw [Quaternion.mem_lipschitzSubring_iff_exists_mapRingHom]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z.re, rfl⟩, ⟨z.imI, rfl⟩, ⟨z.imJ, rfl⟩, ⟨z.imK, rfl⟩⟩
  · rintro ⟨⟨a₀, h0⟩, ⟨a₁, h1⟩, ⟨a₂, h2⟩, ⟨a₃, h3⟩⟩
    exact ⟨⟨a₀, a₁, a₂, a₃⟩, by ext <;> simp [h0, h1, h2, h3]⟩

/-- The Lipschitz subring `Quaternion.lipschitzSubring ℝ` is not closed under division in `ℍ[ℝ]`:
`2 ∈ lipschitzSubring ℝ` is nonzero, while `2⁻¹ ∉ lipschitzSubring ℝ`. -/
theorem two_mem_and_inv_two_notMem_lipschitzSubring :
    (2 : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ ∧ (2 : ℍ[ℝ]) ≠ 0 ∧
      (2 : ℍ[ℝ])⁻¹ ∉ Quaternion.lipschitzSubring ℝ := by
  have h2eq : (2 : ℍ[ℝ]) = (1 : ℍ[ℝ]) + 1 := by norm_num
  have h2mem : (2 : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ :=
    h2eq ▸ add_mem (one_mem _) (one_mem _)
  have h2ne : (2 : ℍ[ℝ]) ≠ 0 := by
    intro h0
    rw [h2eq] at h0
    have hre := congrArg QuaternionAlgebra.re h0
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_one,
      QuaternionAlgebra.re_zero] at hre
    linarith
  refine ⟨h2mem, h2ne, fun h ↦ ?_⟩
  obtain ⟨⟨a₀, ha₀⟩, _, _, _⟩ := (mem_lipschitzSubring_real_iff_coords (2 : ℍ[ℝ])⁻¹).mp h
  have hre : ((2 : ℍ[ℝ])⁻¹).re = (1 / 2 : ℝ) := by
    rw [inv_eq_normSq_inv_smul_star]
    have h2 : (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) := rfl
    rw [h2, Quaternion.normSq_coe, Quaternion.star_coe]
    simp only [Quaternion.re_smul, Quaternion.re_coe, smul_eq_mul]
    norm_num
  rw [hre] at ha₀
  have h2a : (2 * a₀ : ℤ) = (1 : ℤ) := by
    exact_mod_cast (by push_cast; linarith : ((2 * a₀ : ℤ) : ℝ) = 1)
  omega

/-- Canonical injective ring homomorphism `HurwitzQuaternion →+* ℍ[ℝ]` obtained by composing
`HurwitzQuaternion.toRatQuaternion` with `Quaternion.mapRingHom (Rat.castHom ℝ)`. -/
noncomputable def hurwitzToReal : HurwitzQuaternion →+* ℍ[ℝ] :=
  (Quaternion.mapRingHom (Rat.castHom ℝ)).comp HurwitzQuaternion.toRatQuaternion

theorem hurwitzToReal_injective : Function.Injective hurwitzToReal :=
  (Quaternion.mapRingHom_injective Rat.cast_injective).comp
    HurwitzQuaternion.toRatQuaternion_injective

@[simp]
theorem hurwitzToReal_star (x : HurwitzQuaternion) :
    hurwitzToReal (star x) = star (hurwitzToReal x) := by
  rw [hurwitzToReal, RingHom.comp_apply, HurwitzQuaternion.toRatQuaternion_star,
    Quaternion.mapRingHom_star]
  rfl

/-- The subring of Hurwitz quaternions inside `ℍ[ℝ]`, consisting of elements whose coordinates are
either all integers or all half-odd integers. -/
noncomputable def hurwitzSubring : Subring ℍ[ℝ] :=
  hurwitzToReal.range

theorem hurwitzSubring_def : hurwitzSubring = hurwitzToReal.range :=
  (rfl)

/-- Coordinate characterization of Hurwitz quaternions in `ℍ[ℝ]`: `q ∈ hurwitzSubring` if and only
if either all four coordinates of `q` are integers, or all four coordinates of `q` are half-odd
integers (`(2 * m + 1) / 2`). -/
theorem mem_hurwitzSubring_iff_coords (q : ℍ[ℝ]) :
    q ∈ hurwitzSubring ↔
      ((∃ a₀ : ℤ, q.re = a₀) ∧ (∃ a₁ : ℤ, q.imI = a₁) ∧
        (∃ a₂ : ℤ, q.imJ = a₂) ∧ (∃ a₃ : ℤ, q.imK = a₃)) ∨
      ((∃ m₀ : ℤ, q.re = (2 * (m₀ : ℝ) + 1) / 2) ∧
        (∃ m₁ : ℤ, q.imI = (2 * (m₁ : ℝ) + 1) / 2) ∧
        (∃ m₂ : ℤ, q.imJ = (2 * (m₂ : ℝ) + 1) / 2) ∧
        (∃ m₃ : ℤ, q.imK = (2 * (m₃ : ℝ) + 1) / 2)) := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx : (hurwitzToReal x).re = (x.a : ℝ) + (x.d : ℝ) / 2 ∧
        (hurwitzToReal x).imI = (x.b : ℝ) + (x.d : ℝ) / 2 ∧
        (hurwitzToReal x).imJ = (x.c : ℝ) + (x.d : ℝ) / 2 ∧
        (hurwitzToReal x).imK = (x.d : ℝ) / 2 := by
      simp [hurwitzToReal]
    rcases Int.even_or_odd x.d with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      refine ⟨⟨x.a + k, ?_⟩, ⟨x.b + k, ?_⟩, ⟨x.c + k, ?_⟩, ⟨k, ?_⟩⟩
      · rw [hx.1, hk]; push_cast; ring
      · rw [hx.2.1, hk]; push_cast; ring
      · rw [hx.2.2.1, hk]; push_cast; ring
      · rw [hx.2.2.2, hk]; push_cast; ring
    · right
      refine ⟨⟨x.a + k, ?_⟩, ⟨x.b + k, ?_⟩, ⟨x.c + k, ?_⟩, ⟨k, ?_⟩⟩
      · rw [hx.1, hk]; push_cast; ring
      · rw [hx.2.1, hk]; push_cast; ring
      · rw [hx.2.2.1, hk]; push_cast; ring
      · rw [hx.2.2.2, hk]; push_cast; ring
  · rintro (⟨⟨a₀, h0⟩, ⟨a₁, h1⟩, ⟨a₂, h2⟩, ⟨a₃, h3⟩⟩ |
      ⟨⟨m₀, h0⟩, ⟨m₁, h1⟩, ⟨m₂, h2⟩, ⟨m₃, h3⟩⟩)
    · refine ⟨⟨a₀ - a₃, a₁ - a₃, a₂ - a₃, 2 * a₃⟩, ?_⟩
      ext <;> simp [hurwitzToReal, h0, h1, h2, h3]
    · refine ⟨⟨m₀ - m₃, m₁ - m₃, m₂ - m₃, 2 * m₃ + 1⟩, ?_⟩
      ext <;> simp [hurwitzToReal, h0, h1, h2, h3] <;> ring

/-- Every Lipschitz quaternion in `ℍ[ℝ]` is a Hurwitz quaternion. -/
theorem lipschitzSubring_le_hurwitzSubring :
    Quaternion.lipschitzSubring ℝ ≤ hurwitzSubring := fun q hq ↦
  (mem_hurwitzSubring_iff_coords q).mpr (Or.inl ((mem_lipschitzSubring_real_iff_coords q).mp hq))

/-- `hurwitzSubring` is closed under quaternion conjugation `star`. -/
theorem star_mem_hurwitzSubring {q : ℍ[ℝ]} (hq : q ∈ hurwitzSubring) :
    star q ∈ hurwitzSubring := by
  rcases hq with ⟨x, rfl⟩
  exact ⟨star x, hurwitzToReal_star x⟩

end Papers.arxiv_2002_12813
