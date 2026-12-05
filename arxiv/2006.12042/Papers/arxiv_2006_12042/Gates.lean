module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelly Garion, Andrew W. Cross, "Synthesis
   of CNOT-Dihedral circuits with optimal number of two qubit gates", arXiv:2006.12042 (v1),
   https://arxiv.org/abs/2006.12042v1, DOI: https://doi.org/10.22331/q-2020-12-07-369. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic

/-!
# Projective Unitary Group and CNOT-Dihedral Quantum Gates

Foundational gate infrastructure for $n$-qubit CNOT-Dihedral circuits:
- Roots of unity $e^{2\pi i / m}$ (`phaseRootCircle`, `phaseRoot`) and their exact orders.
- Monomial unitary matrices (`permPhaseUnitary`) and the projective unitary group
  `projUnitary n := U(2^n) / Z(U(2^n))`, proving that `Subgroup.center` consists of circle scalar
  matrices (`mem_center_unitaryGroup_iff`, `projMk_eq_iff_scalar`).
- Elementary gates $X_i$, $T_i(m)$, $S_i(m) = T_i(m)^2$, $Z_i$, $CX_{i,j}$, and $CS_{i,j}$ inside
  `Matrix.unitaryGroup (Fin n → Bool) ℂ` and `projUnitary n`, together with canonical bridges to
  `QuantumInformation.cnotOp`, `QuantumInformation.pauliSiteX`, `QuantumInformation.pauliSiteZ`,
  `QuantumInformation.pauliXU`, and the explicit $2 \times 2$ / $4 \times 4$ gate matrices.

## Source correspondence

Corresponds to `CNOT_Dihedral_CS_general_paper_final.tex`
(`arXiv:2006.12042v1`), Section 1 (lines 117–169, ) and Section 2 (line 375).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2006_12042

open scoped Matrix MatrixGroups InnerProductSpace

section PhaseRoots

/-- The primitive $m$-th root of unity $e^{2\pi i / m}$ as a point on `Circle`. -/
noncomputable def phaseRootCircle (m : ℕ) : Circle :=
  Circle.exp (2 * Real.pi / m)

/-- Definitional expansion of `phaseRootCircle`. -/
lemma phaseRootCircle_def (m : ℕ) :
    phaseRootCircle m = Circle.exp (2 * Real.pi / m) := by rfl

/-- The complex phase factor $e^{2\pi i / m}$. -/
noncomputable def phaseRoot (m : ℕ) : ℂ :=
  (phaseRootCircle m : ℂ)

/-- Definitional expansion of `phaseRoot`. -/
lemma phaseRoot_def (m : ℕ) :
    phaseRoot m = (Circle.exp (2 * Real.pi / m) : ℂ) := by rfl

/-- Exponential formula $e^{2\pi i / m}$ for `phaseRoot m`. -/
lemma phaseRoot_eq_exp (m : ℕ) :
    phaseRoot m = Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) := by
  rw [phaseRoot_def, Circle.coe_exp]
  congr 1
  push_cast
  ring

@[simp]
lemma phaseRootCircle_pow_self {m : ℕ} (hm : 0 < m) : phaseRootCircle m ^ m = 1 := by
  rw [phaseRootCircle_def, ← Circle.exp_natCast_mul]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [mul_div_cancel₀ _ hm0, Circle.exp_two_pi]

/-- `phaseRootCircle m ^ k = 1` iff `m ∣ k` when `0 < m`. -/
lemma phaseRootCircle_pow_eq_one_iff {m k : ℕ} (hm : 0 < m) :
    phaseRootCircle m ^ k = 1 ↔ m ∣ k := by
  rw [phaseRootCircle_def, ← Circle.exp_natCast_mul, Circle.exp_eq_one]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨z, hz⟩
    have hmul : (k : ℝ) * (2 * Real.pi) = (z * (m : ℝ)) * (2 * Real.pi) := by
      calc (k : ℝ) * (2 * Real.pi)
          = ((k : ℝ) * (2 * Real.pi / m)) * m := by field_simp [hm0]
        _ = (z * (2 * Real.pi)) * m := by rw [hz]
        _ = (z * (m : ℝ)) * (2 * Real.pi) := by ring
    have hkz : (k : ℝ) = (z : ℝ) * (m : ℝ) := mul_right_cancel₀ hpi hmul
    have hki : (k : ℤ) = (m : ℤ) * z :=
      (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ)) (by
        push_cast; rw [mul_comm]; exact hkz)
    exact Int.natCast_dvd.mp ⟨z, hki⟩
  · rintro ⟨q, rfl⟩
    refine ⟨(q : ℤ), ?_⟩
    push_cast
    field_simp [hm0]

/-- The multiplicative order of `phaseRootCircle m` is `m` for `0 < m`. -/
lemma orderOf_phaseRootCircle {m : ℕ} (hm : 0 < m) :
    orderOf (phaseRootCircle m) = m := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (phaseRootCircle_pow_self hm)) ?_
  exact (phaseRootCircle_pow_eq_one_iff hm).mp (pow_orderOf_eq_one _)

/-- `(phaseRootCircle m ^ 2) ^ k = 1` iff `(m / gcd m 2) ∣ k` when `0 < m`. -/
lemma phaseRootCircle_sq_pow_eq_one_iff {m k : ℕ} (hm : 0 < m) :
    (phaseRootCircle m ^ 2) ^ k = 1 ↔ (m / Nat.gcd m 2) ∣ k := by
  rw [← pow_mul, phaseRootCircle_pow_eq_one_iff hm]
  have hd : Nat.gcd m 2 ∣ m := Nat.gcd_dvd_left m 2
  have hd2 : Nat.gcd m 2 ∣ 2 := Nat.gcd_dvd_right m 2
  have hpos : 0 < Nat.gcd m 2 := Nat.gcd_pos_of_pos_left 2 hm
  have hcop : Nat.Coprime (m / Nat.gcd m 2) (2 / Nat.gcd m 2) :=
    Nat.coprime_div_gcd_div_gcd hpos
  have h1 : m = (m / Nat.gcd m 2) * Nat.gcd m 2 := (Nat.div_mul_cancel hd).symm
  have h2 : 2 = (2 / Nat.gcd m 2) * Nat.gcd m 2 := (Nat.div_mul_cancel hd2).symm
  constructor
  · intro h
    have hdvd : (m / Nat.gcd m 2) * Nat.gcd m 2 ∣ ((2 / Nat.gcd m 2) * k) * Nat.gcd m 2 := by
      rw [← h1]
      calc m ∣ 2 * k := h
        _ = (2 / Nat.gcd m 2 * Nat.gcd m 2) * k := by rw [← h2]
        _ = (2 / Nat.gcd m 2 * k) * Nat.gcd m 2 := by ring
    exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_right hpos).mp hdvd)
  · intro h
    have hmul := Nat.mul_dvd_mul_right h 2
    calc m = (m / Nat.gcd m 2) * Nat.gcd m 2 := h1
      _ ∣ (m / Nat.gcd m 2) * 2 := Nat.mul_dvd_mul_left _ hd2
      _ ∣ k * 2 := hmul
      _ = 2 * k := mul_comm k 2

/-- The multiplicative order of `phaseRootCircle m ^ 2` is `m / gcd m 2` for `0 < m`. -/
lemma orderOf_phaseRootCircle_sq {m : ℕ} (hm : 0 < m) :
    orderOf (phaseRootCircle m ^ 2) = m / Nat.gcd m 2 := by
  have hq : (phaseRootCircle m ^ 2) ^ (m / Nat.gcd m 2) = 1 :=
    (phaseRootCircle_sq_pow_eq_one_iff hm).mpr dvd_rfl
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hq) ?_
  exact (phaseRootCircle_sq_pow_eq_one_iff hm).mp (pow_orderOf_eq_one _)

/-- When `m` is even and positive, `phaseRootCircle m ^ (m / 2) = -1`. -/
lemma phaseRootCircle_half_eq_neg_one {m : ℕ} (hm : 0 < m) (heven : Even m) :
    phaseRootCircle m ^ (m / 2) = -1 := by
  obtain ⟨k, hk⟩ := heven
  have hm2 : m = 2 * k := by omega
  have hdiv : m / 2 = k := by omega
  have hkpos : 0 < k := by omega
  rw [hdiv, phaseRootCircle_def, ← Circle.exp_natCast_mul]
  have harg : (k : ℝ) * (2 * Real.pi / m) = Real.pi := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkpos)
    rw [hm2]
    push_cast
    field_simp [hk0]
  rw [harg]
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one, Complex.exp_pi_mul_I]

end PhaseRoots

section PermPhaseUnitary

/-- Monomial matrix with permutation `σ : Equiv.Perm ι` and column phases `φ : ι → Circle`. -/
noncomputable def permPhaseMat {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (φ : ι → Circle) :
    Matrix ι ι ℂ :=
  Matrix.of fun y x ↦ if y = σ x then (φ x : ℂ) else 0

lemma permPhaseMat_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (φ : ι → Circle)
    (y x : ι) :
    permPhaseMat σ φ y x = if y = σ x then (φ x : ℂ) else 0 := by rfl

lemma permPhaseMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ₁ σ₂ : Equiv.Perm ι) (φ₁ φ₂ : ι → Circle) :
    permPhaseMat σ₁ φ₁ * permPhaseMat σ₂ φ₂ =
      permPhaseMat (σ₁ * σ₂) (fun x ↦ φ₁ (σ₂ x) * φ₂ x) := by
  ext y x
  rw [Matrix.mul_apply, permPhaseMat_apply]
  have hterm : ∀ z : ι, permPhaseMat σ₁ φ₁ y z * permPhaseMat σ₂ φ₂ z x =
      if z = σ₂ x then (if y = σ₁ (σ₂ x) then (φ₁ (σ₂ x) : ℂ) * (φ₂ x : ℂ) else 0) else 0 := by
    intro z
    by_cases hz : z = σ₂ x
    · subst hz; simp [permPhaseMat_apply]
    · simp [permPhaseMat_apply, hz]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Equiv.Perm.mul_apply,
    Circle.coe_mul]
  rfl

lemma permPhaseMat_one {ι : Type*} [DecidableEq ι] :
    permPhaseMat (1 : Equiv.Perm ι) (fun _ ↦ 1) = 1 := by
  ext y x
  rw [permPhaseMat_apply, Equiv.Perm.one_apply, Matrix.one_apply, Circle.coe_one]

lemma permPhaseMat_conjTranspose {ι : Type*} [DecidableEq ι]
    (σ : Equiv.Perm ι) (φ : ι → Circle) :
    (permPhaseMat σ φ)ᴴ = permPhaseMat σ⁻¹ (fun x ↦ (φ (σ⁻¹ x))⁻¹) := by
  ext y x
  rw [Matrix.conjTranspose_apply, permPhaseMat_apply, permPhaseMat_apply]
  by_cases h : x = σ y
  · have hy : y = σ⁻¹ x := by rw [h]; simp
    rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h)),
      ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hy)),
      hy, Complex.star_def, Circle.coe_inv, Complex.inv_eq_conj (Circle.norm_coe _)]
  · have hy : y ≠ σ⁻¹ x := fun h' ↦ h (by rw [h']; simp)
    rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')),
      ite_eq_right_iff.mpr (fun h' ↦ False.elim (hy h')), star_zero]

lemma permPhaseMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (φ : ι → Circle) :
    permPhaseMat σ φ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, permPhaseMat_conjTranspose,
    permPhaseMat_mul, mul_inv_cancel]
  convert permPhaseMat_one (ι := ι) using 2
  ext x
  simp

/-- Monomial unitary matrix packaged in `Matrix.unitaryGroup ι ℂ`. -/
noncomputable def permPhaseUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (φ : ι → Circle) : Matrix.unitaryGroup ι ℂ :=
  ⟨permPhaseMat σ φ, permPhaseMat_mem_unitaryGroup σ φ⟩

@[simp, grind =]
lemma coe_permPhaseUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (φ : ι → Circle) :
    (permPhaseUnitary σ φ : Matrix ι ι ℂ) = permPhaseMat σ φ := by rfl

lemma permPhaseUnitary_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    permPhaseUnitary (1 : Equiv.Perm ι) (fun _ ↦ 1) = 1 :=
  Subtype.ext permPhaseMat_one

lemma permPhaseUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ₁ σ₂ : Equiv.Perm ι) (φ₁ φ₂ : ι → Circle) :
    permPhaseUnitary σ₁ φ₁ * permPhaseUnitary σ₂ φ₂ =
      permPhaseUnitary (σ₁ * σ₂) (fun x ↦ φ₁ (σ₂ x) * φ₂ x) :=
  Subtype.ext (permPhaseMat_mul σ₁ σ₂ φ₁ φ₂)

lemma permPhaseUnitary_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (φ : ι → Circle) :
    (permPhaseUnitary σ φ)⁻¹ = permPhaseUnitary σ⁻¹ (fun x ↦ (φ (σ⁻¹ x))⁻¹) :=
  Subtype.ext (permPhaseMat_conjTranspose σ φ)

lemma permPhaseUnitary_pow_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → Circle) (k : ℕ) :
    permPhaseUnitary (1 : Equiv.Perm ι) φ ^ k =
      permPhaseUnitary (1 : Equiv.Perm ι) (fun x ↦ φ x ^ k) := by
  induction k with
  | zero => simp [permPhaseUnitary_one]
  | succ k ih =>
    rw [pow_succ, ih, permPhaseUnitary_mul]
    simp [pow_succ]

lemma permPhaseUnitary_zpow_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → Circle) (k : ℤ) :
    permPhaseUnitary (1 : Equiv.Perm ι) φ ^ k =
      permPhaseUnitary (1 : Equiv.Perm ι) (fun x ↦ φ x ^ k) := by
  cases k with
  | ofNat m => simpa using permPhaseUnitary_pow_diag φ m
  | negSucc m =>
    rw [zpow_negSucc, permPhaseUnitary_pow_diag, permPhaseUnitary_inv]
    simp [zpow_negSucc]

lemma permPhaseUnitary_pow_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hσ : σ * σ = 1) (k : ℕ) :
    permPhaseUnitary σ (fun _ ↦ 1) ^ k =
      permPhaseUnitary (if k % 2 = 0 then 1 else σ) (fun _ ↦ 1) := by
  induction k with
  | zero => simp [permPhaseUnitary_one]
  | succ k ih =>
    rw [pow_succ, ih, permPhaseUnitary_mul]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1, hσ]

lemma permPhaseUnitary_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ₁ σ₂ : Equiv.Perm ι) (φ₁ φ₂ : ι → Circle) :
    permPhaseUnitary σ₁ φ₁ = permPhaseUnitary σ₂ φ₂ ↔ σ₁ = σ₂ ∧ φ₁ = φ₂ := by
  constructor
  · intro h
    have hm := congrArg (fun U : Matrix.unitaryGroup ι ℂ ↦ (U : Matrix ι ι ℂ)) h
    have hσ : σ₁ = σ₂ := by
      ext x
      have hx := congrFun (congrFun hm (σ₁ x)) x
      rw [coe_permPhaseUnitary, coe_permPhaseUnitary, permPhaseMat_apply, permPhaseMat_apply,
        ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' rfl))] at hx
      by_contra hne
      rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hne h'))] at hx
      exact Circle.coe_ne_zero (φ₁ x) hx
    subst hσ
    refine ⟨rfl, funext fun x ↦ ?_⟩
    have hx := congrFun (congrFun hm (σ₁ x)) x
    rw [coe_permPhaseUnitary, coe_permPhaseUnitary, permPhaseMat_apply, permPhaseMat_apply,
      ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' rfl)),
      ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' rfl))] at hx
    exact Circle.ext hx
  · rintro ⟨rfl, rfl⟩; rfl

/-- Scalar unitary matrix `c • 1` as a `permPhaseUnitary`. -/
lemma permPhaseUnitary_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Circle) :
    (permPhaseUnitary (1 : Equiv.Perm ι) (fun _ ↦ c) : Matrix ι ι ℂ) =
      (c : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext y x
  rw [coe_permPhaseUnitary, permPhaseMat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : y = x <;> simp [h]

end PermPhaseUnitary

section ProjectiveUnitary

/-- Projective unitary group $PU(2^n) = U(2^n) / Z(U(2^n))$ on $n$ qubits. -/
abbrev projUnitary (n : ℕ) : Type :=
  Matrix.unitaryGroup (Fin n → Bool) ℂ ⧸
    Subgroup.center (Matrix.unitaryGroup (Fin n → Bool) ℂ)

/-- Quotient homomorphism $U(2^n) \to^* PU(2^n)$ modulo global phase. -/
noncomputable def projMk (n : ℕ) : Matrix.unitaryGroup (Fin n → Bool) ℂ →* projUnitary n :=
  QuotientGroup.mk' (Subgroup.center (Matrix.unitaryGroup (Fin n → Bool) ℂ))

lemma projMk_def (n : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    projMk n U = QuotientGroup.mk' _ U := by rfl

@[simp]
lemma projMk_one (n : ℕ) : projMk n 1 = 1 :=
  map_one (projMk n)

@[simp]
lemma projMk_mul (n : ℕ) (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    projMk n (U * V) = projMk n U * projMk n V :=
  map_mul (projMk n) U V

@[simp]
lemma projMk_inv (n : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    projMk n U⁻¹ = (projMk n U)⁻¹ :=
  map_inv (projMk n) U

@[simp]
lemma projMk_pow (n : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (k : ℕ) :
    projMk n (U ^ k) = projMk n U ^ k :=
  map_pow (projMk n) U k

@[simp]
lemma projMk_zpow (n : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (k : ℤ) :
    projMk n (U ^ k) = projMk n U ^ k :=
  map_zpow (projMk n) U k

lemma projMk_surjective (n : ℕ) : Function.Surjective (projMk n) :=
  QuotientGroup.mk'_surjective _

/-- A matrix unitary lies in the center of `Matrix.unitaryGroup ι ℂ` iff it is a circle scalar
multiple of the identity matrix. -/
theorem mem_center_unitaryGroup_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    U ∈ Subgroup.center (Matrix.unitaryGroup ι ℂ) ↔
      ∃ c : Circle, (U : Matrix ι ι ℂ) = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
  constructor
  · intro hU
    rw [Subgroup.mem_center_iff] at hU
    have hUdiag : ∀ a b : ι, a ≠ b → (U : Matrix ι ι ℂ) a b = 0 := by
      intro a b hab
      let D := permPhaseUnitary (1 : Equiv.Perm ι) (fun y ↦ if y = a then -1 else 1)
      have hcomm := congrArg (fun M : Matrix.unitaryGroup ι ℂ ↦ (M : Matrix ι ι ℂ) a b) (hU D)
      have hL : ((D * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) a b =
          -(U : Matrix ι ι ℂ) a b := by
        change (permPhaseMat 1 (fun y ↦ if y = a then -1 else 1) * (U : Matrix ι ι ℂ)) a b = _
        rw [Matrix.mul_apply]
        have hterm : ∀ k : ι, permPhaseMat (1 : Equiv.Perm ι)
            (fun y ↦ if y = a then -1 else 1) a k * (U : Matrix ι ι ℂ) k b =
            if k = a then -(U : Matrix ι ι ℂ) a b else 0 := by
          intro k
          by_cases hk : k = a
          · subst hk; simp [permPhaseMat_apply]
          · simp [permPhaseMat_apply, hk, Ne.symm hk]
        simp [hterm]
      have hR : ((U * D : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) a b =
          (U : Matrix ι ι ℂ) a b := by
        change ((U : Matrix ι ι ℂ) * permPhaseMat 1 (fun y ↦ if y = a then -1 else 1)) a b = _
        rw [Matrix.mul_apply]
        have hterm : ∀ k : ι, (U : Matrix ι ι ℂ) a k * permPhaseMat (1 : Equiv.Perm ι)
            (fun y ↦ if y = a then -1 else 1) k b =
            if k = b then (U : Matrix ι ι ℂ) a b else 0 := by
          intro k
          by_cases hk : k = b
          · subst hk; simp [permPhaseMat_apply, hab.symm]
          · simp [permPhaseMat_apply, hk]
        simp [hterm]
      rw [hL, hR] at hcomm
      have h2 : (2 : ℂ) * (U : Matrix ι ι ℂ) a b = 0 := by linear_combination -hcomm
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    obtain ⟨x₀⟩ := ‹Nonempty ι›
    have hUconst : ∀ a : ι, (U : Matrix ι ι ℂ) a a = (U : Matrix ι ι ℂ) x₀ x₀ := by
      intro a
      let P := permPhaseUnitary (Equiv.swap a x₀) (fun _ ↦ 1)
      have hcomm := congrArg (fun M : Matrix.unitaryGroup ι ℂ ↦ (M : Matrix ι ι ℂ) a x₀) (hU P)
      have hL : ((P * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) a x₀ =
          (U : Matrix ι ι ℂ) x₀ x₀ := by
        change (permPhaseMat (Equiv.swap a x₀) (fun _ ↦ 1) * (U : Matrix ι ι ℂ)) a x₀ = _
        rw [Matrix.mul_apply]
        have hterm : ∀ k : ι, permPhaseMat (Equiv.swap a x₀) (fun _ ↦ 1) a k *
            (U : Matrix ι ι ℂ) k x₀ =
            if k = x₀ then (U : Matrix ι ι ℂ) x₀ x₀ else 0 := by
          intro k
          by_cases hk : k = x₀
          · subst hk; simp [permPhaseMat_apply]
          · have hne : a ≠ Equiv.swap a x₀ k := fun h ↦ hk <|
              (Equiv.swap a x₀).injective (by simpa using h.symm)
            simp [permPhaseMat_apply, hne, hk]
        simp [hterm]
      have hR : ((U * P : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) a x₀ =
          (U : Matrix ι ι ℂ) a a := by
        change ((U : Matrix ι ι ℂ) * permPhaseMat (Equiv.swap a x₀) (fun _ ↦ 1)) a x₀ = _
        rw [Matrix.mul_apply]
        have hterm : ∀ k : ι, (U : Matrix ι ι ℂ) a k *
            permPhaseMat (Equiv.swap a x₀) (fun _ ↦ 1) k x₀ =
            if k = a then (U : Matrix ι ι ℂ) a a else 0 := by
          intro k
          by_cases hk : k = a
          · subst hk; simp [permPhaseMat_apply]
          · simp [permPhaseMat_apply, hk]
        simp [hterm]
      rw [hL, hR] at hcomm
      exact hcomm.symm
    have hnorm : ‖(U : Matrix ι ι ℂ) x₀ x₀‖ = 1 := by
      have hu := congrArg (fun M : Matrix ι ι ℂ ↦ M x₀ x₀)
        (Matrix.mem_unitaryGroup_iff.mp U.2)
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at hu
      have hterm : ∀ k : ι, (U : Matrix ι ι ℂ) x₀ k * ((U : Matrix ι ι ℂ)ᴴ) k x₀ =
          if k = x₀ then (U : Matrix ι ι ℂ) x₀ x₀ * star ((U : Matrix ι ι ℂ) x₀ x₀) else 0 := by
        intro k
        by_cases hk : k = x₀
        · subst hk; simp [Matrix.conjTranspose_apply]
        · rw [hUdiag x₀ k (Ne.symm hk), zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hu
      have hsq : Complex.normSq ((U : Matrix ι ι ℂ) x₀ x₀) = 1 := by
        rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self, Complex.ofReal_one, mul_comm,
          ← Complex.star_def]
        exact hu
      rw [← Real.sqrt_one, ← hsq, Complex.norm_eq_sqrt_sq_add_sq, Complex.normSq_apply]
      ring_nf
    refine ⟨⟨(U : Matrix ι ι ℂ) x₀ x₀, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
    ext a b
    by_cases hab : a = b
    · subst hab; simp [hUconst a]
    · simp [hUdiag a b hab, hab]
  · rintro ⟨c, hc⟩
    rw [Subgroup.mem_center_iff]
    intro V
    apply Subtype.ext
    simp only [Submonoid.coe_mul, hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]

/-- Two unitaries project to the same element of `projUnitary n` iff they differ by a global
complex scalar factor `λ : ℂ` (automatically of modulus `1`). -/
theorem projMk_eq_iff_scalar (n : ℕ) (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    projMk n U = projMk n V ↔
      ∃ c : ℂ, (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = c • (V : Matrix _ _ ℂ) := by
  rw [projMk_def, projMk_def, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  constructor
  · intro h
    rw [mem_center_unitaryGroup_iff] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨(c : ℂ)⁻¹, ?_⟩
    have hUV : (U⁻¹ * V : Matrix.unitaryGroup (Fin n → Bool) ℂ) =
        ⟨(c : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
          Unitary.smul_mem_of_mem c.coe_mem_unitary
            (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ).2⟩ := Subtype.ext hc
    have hV : (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (c : ℂ) • (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      have := congrArg (fun M : Matrix.unitaryGroup (Fin n → Bool) ℂ ↦
          (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
        (eq_mul_of_inv_mul_eq hUV)
      simpa [Matrix.mul_smul, Matrix.mul_one] using this
    rw [hV, smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero c), one_smul]
  · rintro ⟨c, hc⟩
    have hnorm : ‖c‖ = 1 := by
      have hdet := congrArg Matrix.det hc
      rw [Matrix.det_smul, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hdet
      have hU := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.2)
      have hV := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary V.2)
      rw [hdet, norm_mul, norm_pow, hV, mul_one] at hU
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (pow_ne_zero n two_ne_zero)).mp hU
    let z : Circle := ⟨c⁻¹, mem_sphere_zero_iff_norm.mpr (by simp [hnorm])⟩
    rw [mem_center_unitaryGroup_iff]
    refine ⟨z, ?_⟩
    have hU : ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (z : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      calc ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
          = (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := rfl
        _ = ((c • (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ) *
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by rw [← hc]
        _ = (star c • (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) *
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by rw [Matrix.conjTranspose_smul]
        _ = star c • ((V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by rw [Matrix.smul_mul]
        _ = star c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
          have := Matrix.mem_unitaryGroup_iff'.mp V.2
          rw [Matrix.star_eq_conjTranspose] at this
          rw [this]
        _ = (z : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
          congr 1
          exact (Complex.inv_eq_conj hnorm).symm
    exact hU

lemma projMk_permPhaseUnitary_eq_iff {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n → Bool))
    (φ₁ φ₂ : (Fin n → Bool) → Circle) :
    projMk n (permPhaseUnitary σ₁ φ₁) = projMk n (permPhaseUnitary σ₂ φ₂) ↔
      σ₁ = σ₂ ∧ ∃ c : Circle, ∀ x, φ₁ x = c * φ₂ x := by
  rw [projMk_def, projMk_def, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    mem_center_unitaryGroup_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hinv : (permPhaseUnitary σ₁ φ₁)⁻¹ * permPhaseUnitary σ₂ φ₂ =
        permPhaseUnitary (σ₁⁻¹ * σ₂) (fun x ↦ (φ₁ (σ₁⁻¹ (σ₂ x)))⁻¹ * φ₂ x) := by
      rw [permPhaseUnitary_inv, permPhaseUnitary_mul]
    have hc' : permPhaseUnitary (σ₁⁻¹ * σ₂) (fun x ↦ (φ₁ (σ₁⁻¹ (σ₂ x)))⁻¹ * φ₂ x) =
        permPhaseUnitary 1 (fun _ ↦ c) := by
      apply Subtype.ext
      rw [← hinv, hc, permPhaseUnitary_const]
    obtain ⟨hσ, hφ⟩ := (permPhaseUnitary_eq_iff _ _ _ _).mp hc'
    have hσeq : σ₁ = σ₂ := inv_mul_eq_one.mp hσ
    subst hσeq
    refine ⟨rfl, c⁻¹, fun x ↦ ?_⟩
    have hx := congrFun hφ x
    have hxx : σ₁⁻¹ (σ₁ x) = x := by simp
    rw [hxx] at hx
    have hmul := congrArg (fun z : Circle ↦ φ₁ x * z * c⁻¹) hx
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul.symm
  · rintro ⟨rfl, c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have hinv : (permPhaseUnitary σ₁ φ₁)⁻¹ * permPhaseUnitary σ₁ φ₂ =
        permPhaseUnitary 1 (fun _ ↦ c⁻¹) := by
      rw [permPhaseUnitary_inv, permPhaseUnitary_mul, inv_mul_cancel]
      congr 1
      ext x
      simp [hc x]
    have hval := congrArg (fun M : Matrix.unitaryGroup (Fin n → Bool) ℂ ↦
        (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
      hinv
    rw [permPhaseUnitary_const] at hval
    exact hval

end ProjectiveUnitary

section ElementaryGates

/-- Bitstring permutation induced by $CX_{i,j}$ (`i ≠ j`). -/
def cnotPerm {n : ℕ} {i j : Fin n} (hij : i ≠ j) : Equiv.Perm (Fin n → Bool) :=
  QuantumInformation.ctrlFlipEquiv
    (Finset.notMem_singleton.mpr hij.symm) (Finset.notMem_empty j)

lemma cnotPerm_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    cnotPerm hij x = if x i then QuantumInformation.bitFlip j x else x := by
  rw [cnotPerm, QuantumInformation.ctrlFlipEquiv_apply]
  have hc : QuantumInformation.ctrlCond ({i} : Finset (Fin n)) ∅ x = x i := by
    cases hx : x i <;> simp [QuantumInformation.ctrlCond_def, hx]
  rw [hc]

lemma cnotPerm_mul_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cnotPerm hij * cnotPerm hij = 1 := by
  ext x k
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, cnotPerm_apply]
  by_cases hi : x i
  · have hflip_i : QuantumInformation.bitFlip j x i = true := by
      rw [QuantumInformation.bitFlip_ne x hij, hi]
    simp [hi, hflip_i]
  · simp [hi]

/-- Single-qubit bit-flip unitary $X_i$ in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def gateXU (n : ℕ) (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  permPhaseUnitary (QuantumInformation.bitFlipEquiv i) (fun _ ↦ 1)

/-- Single-qubit phase unitary $T_i(m) = \mathrm{diag}(1, e^{2\pi i / m})$ on qubit `i`. -/
noncomputable def gateTU (n m : ℕ) (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  permPhaseUnitary 1 (fun x ↦ if x i then phaseRootCircle m else 1)

/-- Single-qubit $S_i(m) = T_i(m)^2$ unitary on qubit `i`. -/
noncomputable def gateSU (n m : ℕ) (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  gateTU n m i ^ 2

/-- Single-qubit Pauli-$Z_i$ unitary on qubit `i`. -/
noncomputable def gateZU (n : ℕ) (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  permPhaseUnitary 1 (fun x ↦ if x i then -1 else 1)

/-- Controlled-NOT unitary $CX_{i,j}$ (`i ≠ j`) in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def gateCXU (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  permPhaseUnitary (cnotPerm hij) (fun _ ↦ 1)

/-- Controlled-$S$ unitary $CS_{i,j} = T_i T_j \cdot CX_{i,j} \cdot T_j^{-1} \cdot CX_{i,j}$. -/
noncomputable def gateCSU (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  gateTU n m i * gateTU n m j * gateCXU n hij * (gateTU n m j)⁻¹ * gateCXU n hij

lemma gateXU_def (n : ℕ) (i : Fin n) :
    gateXU n i = permPhaseUnitary (QuantumInformation.bitFlipEquiv i) (fun _ ↦ 1) := by rfl

lemma gateTU_def (n m : ℕ) (i : Fin n) :
    gateTU n m i = permPhaseUnitary 1 (fun x ↦ if x i then phaseRootCircle m else 1) := by rfl

lemma gateSU_def (n m : ℕ) (i : Fin n) :
    gateSU n m i = gateTU n m i ^ 2 := by rfl

lemma gateZU_def (n : ℕ) (i : Fin n) :
    gateZU n i = permPhaseUnitary 1 (fun x ↦ if x i then -1 else 1) := by rfl

lemma gateCXU_def (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    gateCXU n hij = permPhaseUnitary (cnotPerm hij) (fun _ ↦ 1) := by rfl

lemma gateCSU_def (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    gateCSU n m hij =
      gateTU n m i * gateTU n m j * gateCXU n hij * (gateTU n m j)⁻¹ * gateCXU n hij := by rfl

lemma gateSU_eq_permPhaseUnitary (n m : ℕ) (i : Fin n) :
    gateSU n m i = permPhaseUnitary 1 (fun x ↦ if x i then phaseRootCircle m ^ 2 else 1) := by
  rw [gateSU_def, gateTU_def, pow_two, permPhaseUnitary_mul, one_mul]
  congr 1
  ext x
  by_cases hx : x i <;> simp [hx, sq]

private lemma cnotPerm_apply_fst {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    cnotPerm hij x i = x i := by
  rw [cnotPerm_apply]
  split_ifs
  · exact QuantumInformation.bitFlip_ne x hij
  · rfl

private lemma cnotPerm_apply_snd {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    cnotPerm hij x j = xor (x i) (x j) := by
  rw [cnotPerm_apply]
  cases hxi : x i
  · simp
  · simp [QuantumInformation.bitFlip_same]

private lemma cnotPerm_cnotPerm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    cnotPerm hij (cnotPerm hij x) = x := by
  have h := congrArg (fun σ : Equiv.Perm (Fin n → Bool) ↦ σ x) (cnotPerm_mul_self hij)
  simpa [Equiv.Perm.mul_apply] using h

lemma gateCSU_eq_permPhaseUnitary (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    gateCSU n m hij =
      permPhaseUnitary 1 (fun x ↦ if x i && x j then phaseRootCircle m ^ 2 else 1) := by
  rw [gateCSU_def, gateTU_def, gateTU_def, gateCXU_def, permPhaseUnitary_inv]
  simp only [inv_one, Equiv.Perm.one_apply, permPhaseUnitary_mul, one_mul, mul_one,
    cnotPerm_mul_self]
  congr 1
  ext x
  cases hxi : x i <;> cases hxj : x j <;>
    simp [cnotPerm_apply_fst, cnotPerm_apply_snd, hxi, hxj, pow_two]

/-- Canonical bridge: `gateXU` agrees with `QuantumInformation.pauliSiteX`. -/
theorem gateXU_eq_pauliSiteX (n : ℕ) (i : Fin n) :
    gateXU n i = QuantumInformation.pauliSiteX i := by
  apply Subtype.ext
  apply Matrix.toEuclideanLin.injective
  rw [QuantumInformation.toEuclideanLin_pauliSiteX]
  ext ψ a
  rw [QuantumInformation.pauliXOp_apply]
  change (Matrix.toEuclideanLin ((gateXU n i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ).ofLp a = _
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct]
  have hterm : ∀ b : Fin n → Bool,
      ((gateXU n i : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) a b * ψ.ofLp b =
        if b = QuantumInformation.bitFlip i a then ψ.ofLp b else 0 := by
    intro b
    rw [gateXU_def, coe_permPhaseUnitary, permPhaseMat_apply, Circle.coe_one]
    have heq : a = QuantumInformation.bitFlipEquiv i b ↔ b = QuantumInformation.bitFlip i a := by
      simp only [QuantumInformation.bitFlipEquiv_apply]
      constructor
      · intro h; rw [h, QuantumInformation.bitFlip_bitFlip]
      · intro h; rw [h, QuantumInformation.bitFlip_bitFlip]
    by_cases h : a = QuantumInformation.bitFlipEquiv i b
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), one_mul,
        ite_eq_left_iff.mpr (fun h' ↦ absurd (heq.mp h) h')]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), zero_mul,
        ite_eq_right_iff.mpr (fun h' ↦ absurd (heq.mpr h') h)]
  simp [Matrix.row_apply, hterm]

/-- Canonical bridge: `gateZU` agrees with `QuantumInformation.pauliSiteZ`. -/
theorem gateZU_eq_pauliSiteZ (n : ℕ) (i : Fin n) :
    gateZU n i = QuantumInformation.pauliSiteZ i := by
  apply Subtype.ext
  apply Matrix.toEuclideanLin.injective
  rw [QuantumInformation.toEuclideanLin_pauliSiteZ]
  ext ψ a
  rw [QuantumInformation.pauliZOp_apply]
  change (Matrix.toEuclideanLin ((gateZU n i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ).ofLp a = _
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct]
  have hterm : ∀ b : Fin n → Bool,
      ((gateZU n i : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) a b * ψ.ofLp b =
        if b = a then (QuantumInformation.bitSpin (a i) : ℂ) * ψ.ofLp a else 0 := by
    intro b
    rw [gateZU_def, coe_permPhaseUnitary, permPhaseMat_apply, Equiv.Perm.one_apply]
    by_cases h : a = b
    · subst h
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]
      cases ha : a i
      · simp [QuantumInformation.bitSpin_false]
      · simp [QuantumInformation.bitSpin_true]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), zero_mul,
        ite_eq_right_iff.mpr (fun h' ↦ absurd h'.symm h)]
  simp [Matrix.row_apply, hterm]

/-- Canonical bridge: `gateCXU` acts on `QubitSpace n` as `QuantumInformation.cnotOp`. -/
theorem toLinearIsometryEquiv_gateCXU {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (gateCXU n hij) =
      QuantumInformation.cnotOp hij := by
  ext ψ x
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, gateCXU_def, coe_permPhaseUnitary,
    Matrix.mulVec_apply, Matrix.row_apply, dotProduct, permPhaseMat_apply, Circle.coe_one]
  have hc : ∀ y : Fin n → Bool,
      (if x = cnotPerm hij y then (1 : ℂ) else 0) * ψ.ofLp y =
        if y = cnotPerm hij x then ψ.ofLp y else 0 := by
    intro y
    have hinv : x = cnotPerm hij y ↔ y = cnotPerm hij x := by
      constructor
      · intro h; rw [h, cnotPerm_cnotPerm]
      · intro h; rw [h, cnotPerm_cnotPerm]
    by_cases h : x = cnotPerm hij y
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), one_mul,
        ite_eq_left_iff.mpr (fun h' ↦ absurd (hinv.mp h) h')]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), zero_mul,
        ite_eq_right_iff.mpr (fun h' ↦ absurd (hinv.mpr h') h)]
  simp_rw [hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [QuantumInformation.cnotOp_def, QuantumInformation.multiControlledX_apply]
  rfl

/-- Matrix check for $X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ at $n = 1$. -/
theorem reindex_gateXU_one :
    Matrix.reindexRingEquiv ℂ QuantumInformation.singleQubitIndexEquiv
      ((gateXU 1 0 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) : Matrix _ _ ℂ) =
      (QuantumInformation.pauliXU : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [gateXU_eq_pauliSiteX]
  have h := congrArg (fun U : ↥QuantumInformation.pauliGroupOne ↦
      ((U : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
    QuantumInformation.pauliQubitGroupOneMulEquiv_pauliSiteX
  rw [QuantumInformation.coe_pauliQubitGroupOneMulEquiv_apply] at h
  exact h

private lemma sqi_symm_0 : QuantumInformation.singleQubitIndexEquiv.symm 0 = fun _ ↦ false :=
  funext fun _ ↦ rfl

private lemma sqi_symm_1 : QuantumInformation.singleQubitIndexEquiv.symm 1 = fun _ ↦ true :=
  funext fun _ ↦ rfl

/-- Matrix check for $T(m) = \begin{pmatrix} 1 & 0 \\ 0 & e^{2\pi i / m} \end{pmatrix}$ at
$n = 1$. -/
theorem reindex_gateTU_one (m : ℕ) :
    Matrix.reindexRingEquiv ℂ QuantumInformation.singleQubitIndexEquiv
      ((gateTU 1 m 0 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) : Matrix _ _ ℂ) =
      Matrix.diagonal ![1, phaseRoot m] := by
  ext i j
  simp only [Matrix.reindexRingEquiv, gateTU_def, coe_permPhaseUnitary]
  fin_cases i <;> fin_cases j <;>
    simp [permPhaseMat_apply, sqi_symm_0, sqi_symm_1, phaseRoot, funext_iff]

private lemma tqi_symm_0 : QuantumInformation.twoQubitIndexEquiv.symm 0 = ![false, false] :=
  funext fun k ↦ by fin_cases k <;> rfl
private lemma tqi_symm_1 : QuantumInformation.twoQubitIndexEquiv.symm 1 = ![false, true] :=
  funext fun k ↦ by fin_cases k <;> rfl
private lemma tqi_symm_2 : QuantumInformation.twoQubitIndexEquiv.symm 2 = ![true, false] :=
  funext fun k ↦ by fin_cases k <;> rfl
private lemma tqi_symm_3 : QuantumInformation.twoQubitIndexEquiv.symm 3 = ![true, true] :=
  funext fun k ↦ by fin_cases k <;> rfl

/-- Matrix check for $CX_{0,1}$ at $n = 2$. -/
theorem reindex_gateCXU_two :
    Matrix.reindexRingEquiv ℂ QuantumInformation.twoQubitIndexEquiv
      ((gateCXU 2 (by decide : (0 : Fin 2) ≠ 1) : Matrix.unitaryGroup (Fin 2 → Bool) ℂ) :
        Matrix _ _ ℂ) =
      Matrix.of fun
        | 0, 0 => (1 : ℂ)
        | 1, 1 => 1
        | 2, 3 => 1
        | 3, 2 => 1
        | _, _ => 0 := by
  ext i j
  simp only [Matrix.reindexRingEquiv, gateCXU_def, coe_permPhaseUnitary]
  have hc0 : cnotPerm (by decide : (0 : Fin 2) ≠ 1) ![false, false] = ![false, false] := by
    ext k; fin_cases k <;> simp [cnotPerm_apply]
  have hc1 : cnotPerm (by decide : (0 : Fin 2) ≠ 1) ![false, true] = ![false, true] := by
    ext k; fin_cases k <;> simp [cnotPerm_apply]
  have hc2 : cnotPerm (by decide : (0 : Fin 2) ≠ 1) ![true, false] = ![true, true] := by
    ext k; fin_cases k <;> simp [cnotPerm_apply, QuantumInformation.bitFlip_apply]
  have hc3 : cnotPerm (by decide : (0 : Fin 2) ≠ 1) ![true, true] = ![true, false] := by
    ext k; fin_cases k <;> simp [cnotPerm_apply, QuantumInformation.bitFlip_apply]
  fin_cases i <;> fin_cases j <;>
    simp [permPhaseMat_apply, tqi_symm_0, tqi_symm_1, tqi_symm_2, tqi_symm_3,
      hc0, hc1, hc2, hc3, funext_iff, Fin.forall_fin_two]

/-- Matrix check for $CS_{0,1} = \mathrm{diag}(1, 1, 1, e^{4\pi i / m})$ at $n = 2$. -/
theorem reindex_gateCSU_two (m : ℕ) :
    Matrix.reindexRingEquiv ℂ QuantumInformation.twoQubitIndexEquiv
      ((gateCSU 2 m (by decide : (0 : Fin 2) ≠ 1) : Matrix.unitaryGroup (Fin 2 → Bool) ℂ) :
        Matrix _ _ ℂ) =
      Matrix.diagonal ![1, 1, 1, phaseRoot m ^ 2] := by
  ext i j
  simp only [Matrix.reindexRingEquiv, gateCSU_eq_permPhaseUnitary, coe_permPhaseUnitary]
  fin_cases i <;> fin_cases j <;>
    simp [permPhaseMat_apply, tqi_symm_0, tqi_symm_1, tqi_symm_2, tqi_symm_3,
      phaseRoot, funext_iff, Fin.forall_fin_two]

/-- Projective gate $X_i \in PU(2^n)$. -/
noncomputable def pX (n : ℕ) (i : Fin n) : projUnitary n :=
  projMk n (gateXU n i)

/-- Projective gate $T_i(m) \in PU(2^n)$. -/
noncomputable def pT (n m : ℕ) (i : Fin n) : projUnitary n :=
  projMk n (gateTU n m i)

/-- Projective gate $S_i(m) = T_i(m)^2 \in PU(2^n)$. -/
noncomputable def pS (n m : ℕ) (i : Fin n) : projUnitary n :=
  projMk n (gateSU n m i)

/-- Projective gate $Z_i \in PU(2^n)$. -/
noncomputable def pZ (n : ℕ) (i : Fin n) : projUnitary n :=
  projMk n (gateZU n i)

/-- Projective gate $CX_{i,j} \in PU(2^n)$. -/
noncomputable def pCX (n : ℕ) {i j : Fin n} (hij : i ≠ j) : projUnitary n :=
  projMk n (gateCXU n hij)

/-- Projective gate $CS_{i,j} \in PU(2^n)$. -/
noncomputable def pCS (n m : ℕ) {i j : Fin n} (hij : i ≠ j) : projUnitary n :=
  projMk n (gateCSU n m hij)

lemma pX_def (n : ℕ) (i : Fin n) : pX n i = projMk n (gateXU n i) := by rfl
lemma pT_def (n m : ℕ) (i : Fin n) : pT n m i = projMk n (gateTU n m i) := by rfl
lemma pS_def (n m : ℕ) (i : Fin n) : pS n m i = projMk n (gateSU n m i) := by rfl
lemma pZ_def (n : ℕ) (i : Fin n) : pZ n i = projMk n (gateZU n i) := by rfl
lemma pCX_def (n : ℕ) {i j : Fin n} (hij : i ≠ j) : pCX n hij = projMk n (gateCXU n hij) := by rfl
lemma pCS_def (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCS n m hij = projMk n (gateCSU n m hij) := by rfl

lemma pS_eq_pT_sq (n m : ℕ) (i : Fin n) : pS n m i = pT n m i ^ 2 := by
  rw [pS_def, gateSU_def, projMk_pow, pT_def]

@[simp]
lemma gateXU_mul_self (n : ℕ) (i : Fin n) : gateXU n i * gateXU n i = 1 := by
  rw [gateXU_def, permPhaseUnitary_mul]
  have hperm : QuantumInformation.bitFlipEquiv i * QuantumInformation.bitFlipEquiv i = 1 := by
    ext x k
    simp [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_bitFlip]
  rw [hperm]
  convert permPhaseUnitary_one (ι := Fin n → Bool) using 2
  ext x
  simp

@[simp]
lemma pX_mul_self (n : ℕ) (i : Fin n) : pX n i * pX n i = 1 := by
  rw [pX_def, ← projMk_mul, gateXU_mul_self, projMk_one]

@[simp]
lemma gateXU_inv (n : ℕ) (i : Fin n) : (gateXU n i)⁻¹ = gateXU n i :=
  inv_eq_of_mul_eq_one_left (gateXU_mul_self n i)

@[simp]
lemma pX_inv (n : ℕ) (i : Fin n) : (pX n i)⁻¹ = pX n i :=
  inv_eq_of_mul_eq_one_left (pX_mul_self n i)

@[simp]
lemma gateCXU_mul_self (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    gateCXU n hij * gateCXU n hij = 1 := by
  rw [gateCXU_def, permPhaseUnitary_mul, cnotPerm_mul_self]
  convert permPhaseUnitary_one (ι := Fin n → Bool) using 2
  ext x
  simp

@[simp]
lemma pCX_mul_self (n : ℕ) {i j : Fin n} (hij : i ≠ j) : pCX n hij * pCX n hij = 1 := by
  rw [pCX_def, ← projMk_mul, gateCXU_mul_self, projMk_one]

@[simp]
lemma gateCXU_inv (n : ℕ) {i j : Fin n} (hij : i ≠ j) : (gateCXU n hij)⁻¹ = gateCXU n hij :=
  inv_eq_of_mul_eq_one_left (gateCXU_mul_self n hij)

@[simp]
lemma pCX_inv (n : ℕ) {i j : Fin n} (hij : i ≠ j) : (pCX n hij)⁻¹ = pCX n hij :=
  inv_eq_of_mul_eq_one_left (pCX_mul_self n hij)

@[simp]
lemma gateZU_mul_self (n : ℕ) (i : Fin n) : gateZU n i * gateZU n i = 1 := by
  rw [gateZU_def, permPhaseUnitary_mul, one_mul]
  convert permPhaseUnitary_one (ι := Fin n → Bool) using 2
  ext x
  by_cases hx : x i <;> simp [hx]

@[simp]
lemma pZ_mul_self (n : ℕ) (i : Fin n) : pZ n i * pZ n i = 1 := by
  rw [pZ_def, ← projMk_mul, gateZU_mul_self, projMk_one]

lemma gateTU_pow_self {n m : ℕ} (hm : 0 < m) (i : Fin n) : gateTU n m i ^ m = 1 := by
  rw [gateTU_def, permPhaseUnitary_pow_diag]
  convert permPhaseUnitary_one (ι := Fin n → Bool) using 2
  ext x
  by_cases hx : x i <;> simp [hx, phaseRootCircle_pow_self hm]

lemma pT_pow_self {n m : ℕ} (hm : 0 < m) (i : Fin n) : pT n m i ^ m = 1 := by
  rw [pT_def, ← projMk_pow, gateTU_pow_self hm, projMk_one]

lemma pT_pow_eq_one_iff {n m k : ℕ} (hm : 0 < m) (i : Fin n) :
    pT n m i ^ k = 1 ↔ m ∣ k := by
  rw [pT_def, ← projMk_pow, gateTU_def, permPhaseUnitary_pow_diag,
    show (1 : projUnitary n) = projMk n (permPhaseUnitary 1 (fun _ ↦ 1)) by
      rw [permPhaseUnitary_one, projMk_one],
    projMk_permPhaseUnitary_eq_iff]
  constructor
  · rintro ⟨_, c, hc⟩
    have hf := hc (fun _ ↦ false)
    have ht := hc (Function.update (fun _ ↦ false) i true)
    have hneq : Function.update (fun _ ↦ false) i true i = true := Function.update_self _ _ _
    simp only [mul_one, Bool.false_eq_true, ite_false, one_pow] at hf
    rw [← hf, ite_eq_left_iff.mpr (fun h' ↦ absurd hneq h'), mul_one] at ht
    exact (phaseRootCircle_pow_eq_one_iff hm).mp ht
  · intro hk
    refine ⟨rfl, 1, fun x ↦ ?_⟩
    by_cases hx : x i <;> simp [hx, (phaseRootCircle_pow_eq_one_iff hm).mpr hk]

lemma orderOf_pT {n m : ℕ} (hm : 0 < m) (i : Fin n) : orderOf (pT n m i) = m := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (pT_pow_self hm i)) ?_
  exact (pT_pow_eq_one_iff hm i).mp (pow_orderOf_eq_one _)

lemma pS_pow_eq_one_iff {n m k : ℕ} (hm : 0 < m) (i : Fin n) :
    pS n m i ^ k = 1 ↔ (m / Nat.gcd m 2) ∣ k := by
  rw [pS_eq_pT_sq, ← pow_mul, pT_pow_eq_one_iff hm i, ← phaseRootCircle_pow_eq_one_iff hm,
    pow_mul, phaseRootCircle_sq_pow_eq_one_iff hm]

lemma orderOf_pS {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    orderOf (pS n m i) = m / Nat.gcd m 2 := by
  have hq : pS n m i ^ (m / Nat.gcd m 2) = 1 := (pS_pow_eq_one_iff hm i).mpr dvd_rfl
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hq) ?_
  exact (pS_pow_eq_one_iff hm i).mp (pow_orderOf_eq_one _)

lemma gateTU_half_eq_gateZU {n m : ℕ} (hm : 0 < m) (heven : Even m) (i : Fin n) :
    gateTU n m i ^ (m / 2) = gateZU n i := by
  rw [gateTU_def, permPhaseUnitary_pow_diag, gateZU_def]
  congr 1
  ext x
  by_cases hx : x i <;> simp [hx, phaseRootCircle_half_eq_neg_one hm heven]

lemma pT_half_eq_pZ {n m : ℕ} (hm : 0 < m) (heven : Even m) (i : Fin n) :
    pT n m i ^ (m / 2) = pZ n i := by
  rw [pT_def, ← projMk_pow, gateTU_half_eq_gateZU hm heven, pZ_def]

lemma gateCSU_pow_eq_permPhaseUnitary (n m : ℕ) {i j : Fin n} (hij : i ≠ j) (k : ℤ) :
    gateCSU n m hij ^ k =
      permPhaseUnitary 1 (fun x ↦ if x i && x j then (phaseRootCircle m ^ 2) ^ k else 1) := by
  rw [gateCSU_eq_permPhaseUnitary, permPhaseUnitary_zpow_diag]
  congr 1
  ext x
  by_cases h : (x i && x j) = true <;> simp [h]

lemma pCS_pow_eq_one_iff {n m : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j) (k : ℕ) :
    pCS n m hij ^ k = 1 ↔ (m / Nat.gcd m 2) ∣ k := by
  rw [pCS_def, ← projMk_pow, ← zpow_natCast, gateCSU_pow_eq_permPhaseUnitary,
    show (1 : projUnitary n) = projMk n (permPhaseUnitary 1 (fun _ ↦ 1)) by
      rw [permPhaseUnitary_one, projMk_one],
    projMk_permPhaseUnitary_eq_iff]
  constructor
  · rintro ⟨_, c, hc⟩
    have h0 := hc (fun _ ↦ false)
    have h11 := hc (fun q ↦ decide (q = i ∨ q = j))
    have hij_true : (decide (i = i ∨ i = j) && decide (j = i ∨ j = j)) = true := by simp
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, mul_one] at h0
    rw [← h0, ite_eq_left_iff.mpr (fun h' ↦ absurd hij_true h'), zpow_natCast, mul_one] at h11
    exact (phaseRootCircle_sq_pow_eq_one_iff hm).mp h11
  · intro hk
    refine ⟨rfl, 1, fun x ↦ ?_⟩
    by_cases h : (x i && x j) = true <;>
      simp [h, zpow_natCast, (phaseRootCircle_sq_pow_eq_one_iff hm).mpr hk]

lemma orderOf_pCS {n m : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j) :
    orderOf (pCS n m hij) = m / Nat.gcd m 2 := by
  have hq : pCS n m hij ^ (m / Nat.gcd m 2) = 1 := (pCS_pow_eq_one_iff hm hij _).mpr dvd_rfl
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hq) ?_
  exact (pCS_pow_eq_one_iff hm hij _).mp (pow_orderOf_eq_one _)

end ElementaryGates

end Papers.arxiv_2006_12042
