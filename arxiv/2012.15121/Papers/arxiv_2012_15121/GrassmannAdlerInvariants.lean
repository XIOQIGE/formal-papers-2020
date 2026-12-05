module

public import Papers.arxiv_2012_15121.GrassmannAdler

/-!
# Invariants, Anti-Invariants, and Bosonic Limit of the Grassmann Adler Map

This module formalizes Proposition `\label{YB n}` (`\eqref{I1}`, `\eqref{I2}`, `\eqref{I4}`),
the supertrace generating invariant, and the bosonic-limit reduction remark from Section 3 of P.
Adamopoulou, S. Konstantinou-Rizos, and G. Papamikos, "Integrable
extensions of Adler's map via Grassmann algebras" (`arXiv:2012.15121v1`).

## Main declarations

- `Papers.arxiv_2012_15121.adlerInvariantI1`, `Papers.arxiv_2012_15121.adlerInvariantI2`,
  `Papers.arxiv_2012_15121.adlerInvariantI3`, `Papers.arxiv_2012_15121.adlerInvariantI4`,
  `Papers.arxiv_2012_15121.adlerAntiInvariantJ1`,
  `Papers.arxiv_2012_15121.adlerAntiInvariantJ2`,
  `Papers.arxiv_2012_15121.grassmannSupertrace_adlerLax_mul`,
  `Papers.arxiv_2012_15121.supertrace_adlerLax_invariant`,
  `Papers.arxiv_2012_15121.proposition_YB_n`: supertrace generating invariant and Proposition
  `\label{YB n}` establishing the four invariants `I_1, I_2, I_3, I_4` and two anti-invariants
  `J_1, J_2` of `S_{a,b}` over `\Gamma(n)`.
- `Papers.arxiv_2012_15121.bosonicEmbedState`,
  `Papers.arxiv_2012_15121.grassmannAdlerMap_bosonic_limit`: reduction to the classical
  Adler map `R_{a,b}` in the bosonic limit.

## Source correspondence

- `main.tex` (`arXiv:2012.15121v1`, Section 3):
  - Proposition `\label{YB n}` (`\eqref{I1}`, `\eqref{I2}`, `\eqref{I4}`):
    `grassmannSupertrace_adlerLax_mul`, `supertrace_adlerLax_invariant`, `adlerInvariantI1`,
    `adlerInvariantI2`, `adlerInvariantI3`, `adlerInvariantI4`, `adlerAntiInvariantJ1`,
    `adlerAntiInvariantJ2`, `proposition_YB_n`.
  - Bosonic-limit remark: `bosonicEmbedState`, `grassmannAdlerMap_bosonic_limit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_15121

open PaperLib

/-! ### Invariants and anti-invariants of `S_{a,b}` over `\Gamma(n)` (Proposition `\label{YB n}`) -/

section InvariantsOverGammaN

/-- First invariant `I_1 = x + y \in \Gamma(n)_0` (`\eqref{I1}`). -/
def adlerInvariantI1 {F : Type*} [CommRing F] {n : ℕ}
    (z : GrassmannState12 F n × GrassmannState12 F n) : GrassmannEven F n :=
  z.1.1 + z.2.1

/-- Evaluation of `adlerInvariantI1`. -/
@[simp]
theorem adlerInvariantI1_apply {F : Type*} [CommRing F] {n : ℕ}
    (z : GrassmannState12 F n × GrassmannState12 F n) :
    adlerInvariantI1 z = z.1.1 + z.2.1 := by
  rw [adlerInvariantI1]

/-- Second invariant `I_2 = \chi_1 \chi_2 + \psi_1 \psi_2 \in \Gamma(n)_0` (`\eqref{I2}`). -/
def adlerInvariantI2 {F : Type*} [CommRing F] {n : ℕ}
    (z : GrassmannState12 F n × GrassmannState12 F n) : GrassmannEven F n :=
  grassmannOddMul z.1.2.1 z.1.2.2 + grassmannOddMul z.2.2.1 z.2.2.2

/-- Evaluation of `adlerInvariantI2`. -/
@[simp]
theorem adlerInvariantI2_apply {F : Type*} [CommRing F] {n : ℕ}
    (z : GrassmannState12 F n × GrassmannState12 F n) :
    adlerInvariantI2 z = grassmannOddMul z.1.2.1 z.1.2.2 + grassmannOddMul z.2.2.1 z.2.2.2 := by
  rw [adlerInvariantI2]

/-- Third invariant `I_3 = b \chi_1 \chi_2 + a \psi_1 \psi_2 +
(x + y)(\chi_1 \psi_2 + \psi_1 \chi_2) \in \Gamma(n)_0` (`\eqref{I4}`). -/
def adlerInvariantI3 {F : Type*} [CommRing F] {n : ℕ} (a b : F)
    (z : GrassmannState12 F n × GrassmannState12 F n) : GrassmannEven F n :=
  algebraMap F (GrassmannEven F n) b * grassmannOddMul z.1.2.1 z.1.2.2 +
    algebraMap F (GrassmannEven F n) a * grassmannOddMul z.2.2.1 z.2.2.2 +
    (z.1.1 + z.2.1) * (grassmannOddMul z.1.2.1 z.2.2.2 + grassmannOddMul z.2.2.1 z.1.2.2)

/-- Evaluation of `adlerInvariantI3`. -/
@[simp]
theorem adlerInvariantI3_apply {F : Type*} [CommRing F] {n : ℕ} (a b : F)
    (z : GrassmannState12 F n × GrassmannState12 F n) :
    adlerInvariantI3 a b z =
      algebraMap F (GrassmannEven F n) b * grassmannOddMul z.1.2.1 z.1.2.2 +
        algebraMap F (GrassmannEven F n) a * grassmannOddMul z.2.2.1 z.2.2.2 +
        (z.1.1 + z.2.1) * (grassmannOddMul z.1.2.1 z.2.2.2 + grassmannOddMul z.2.2.1 z.1.2.2) := by
  rw [adlerInvariantI3]

/-- First anti-invariant `J_1 = \chi_1 \psi_1 \in \Gamma(n)_0`. -/
def adlerAntiInvariantJ1 {F : Type*} [CommRing F] {n : ℕ}
    (z : GrassmannState12 F n × GrassmannState12 F n) : GrassmannEven F n :=
  grassmannOddMul z.1.2.1 z.2.2.1

/-- Evaluation of `adlerAntiInvariantJ1`. -/
@[simp]
theorem adlerAntiInvariantJ1_apply {F : Type*} [CommRing F] {n : ℕ}
    (z : GrassmannState12 F n × GrassmannState12 F n) :
    adlerAntiInvariantJ1 z = grassmannOddMul z.1.2.1 z.2.2.1 := by
  rw [adlerAntiInvariantJ1]

/-- Second anti-invariant `J_2 = \chi_2 \psi_2 \in \Gamma(n)_0`. -/
def adlerAntiInvariantJ2 {F : Type*} [CommRing F] {n : ℕ}
    (z : GrassmannState12 F n × GrassmannState12 F n) : GrassmannEven F n :=
  grassmannOddMul z.1.2.2 z.2.2.2

/-- Evaluation of `adlerAntiInvariantJ2`. -/
@[simp]
theorem adlerAntiInvariantJ2_apply {F : Type*} [CommRing F] {n : ℕ}
    (z : GrassmannState12 F n × GrassmannState12 F n) :
    adlerAntiInvariantJ2 z = grassmannOddMul z.1.2.2 z.2.2.2 := by
  rw [adlerAntiInvariantJ2]

/-- Fourth invariant `I_4 = J_1 J_2 = \chi_1 \psi_1 \chi_2 \psi_2 \in \Gamma(n)_0`. -/
def adlerInvariantI4 {F : Type*} [CommRing F] {n : ℕ}
    (z : GrassmannState12 F n × GrassmannState12 F n) : GrassmannEven F n :=
  adlerAntiInvariantJ1 z * adlerAntiInvariantJ2 z

/-- Evaluation of `adlerInvariantI4`. -/
@[simp]
theorem adlerInvariantI4_apply {F : Type*} [CommRing F] {n : ℕ}
    (z : GrassmannState12 F n × GrassmannState12 F n) :
    adlerInvariantI4 z = adlerAntiInvariantJ1 z * adlerAntiInvariantJ2 z := by
  rw [adlerInvariantI4]

/-- Explicit formula for `\mathrm{str}(\mathcal{L}_b(y, \bm{\psi}) \mathcal{L}_a(x, \bm{\chi}))`
in terms of `I_1` and `I_2`. -/
theorem grassmannSupertrace_adlerLax_mul {F : Type*} [CommRing F] {n : ℕ} (a b lam : F)
    (s₁ s₂ : GrassmannState12 F n) :
    grassmannSupertrace (adlerLaxSupermatrix b lam s₂ * adlerLaxSupermatrix a lam s₁) =
      adlerInvariantI1 (s₁, s₂) ^ 2 + adlerInvariantI2 (s₁, s₂) -
        algebraMap F (GrassmannEven F n) a - algebraMap F (GrassmannEven F n) b +
        2 * algebraMap F (GrassmannEven F n) lam - 1 := by
  have hz1 : (⟨((0 : GrassmannOdd F n) : ExteriorAlgebra F (Fin n → F)) * s₁.2.2,
      by simp [ZeroMemClass.coe_zero]⟩ : GrassmannEven F n) = 0 := by ext; simp
  have hz2 : (⟨(s₂.2.1 : ExteriorAlgebra F (Fin n → F)) * (0 : GrassmannOdd F n),
      by simp [ZeroMemClass.coe_zero]⟩ : GrassmannEven F n) = 0 := by ext; simp
  have hz3 : (⟨(s₂.2.2 : ExteriorAlgebra F (Fin n → F)) * (0 : GrassmannOdd F n),
      by simp [ZeroMemClass.coe_zero]⟩ : GrassmannEven F n) = 0 := by ext; simp
  have hz4 : (⟨((0 : GrassmannOdd F n) : ExteriorAlgebra F (Fin n → F)) * s₁.2.1,
      by simp [ZeroMemClass.coe_zero]⟩ : GrassmannEven F n) = 0 := by ext; simp
  rw [grassmannSupertrace_def]
  simp only [Superalgebra.EvenSupermatrix.mul_P, Superalgebra.EvenSupermatrix.mul_S,
    Matrix.trace_fin_two, Matrix.trace_fin_one, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
    adlerLaxSupermatrix_P_00, adlerLaxSupermatrix_P_01, adlerLaxSupermatrix_P_10,
    adlerLaxSupermatrix_P_11, adlerLaxSupermatrix_Q_00, adlerLaxSupermatrix_Q_10,
    adlerLaxSupermatrix_R_00, adlerLaxSupermatrix_R_01, adlerLaxSupermatrix_S,
    Matrix.one_apply_eq, Superalgebra.oddMulOdd_def,
    adlerInvariantI1_apply, adlerInvariantI2_apply, hz1, hz2, hz3, hz4]
  ring

/-- The supertrace `\mathrm{str}(\mathcal{L}_b \mathcal{L}_a)` is invariant under `S_{a,b}` on
`grassmannAdlerDomain F n`, generating the conservation of `I_1^2 + I_2`. -/
theorem supertrace_adlerLax_invariant {F : Type*} [Field F] [CharZero F] (n : ℕ) (a b lam : F) :
    IsInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) (grassmannAdlerDomain F n)
      (fun z ↦
        grassmannSupertrace (adlerLaxSupermatrix b lam z.2 * adlerLaxSupermatrix a lam z.1)) := by
  rw [isInvariantOn_iff]
  rintro ⟨s₁, s₂⟩ hxy
  exact supertrace_mul_invariant_of_lax (isLaxRefactorizationOn_grassmannAdler n lam) hxy

/-- `I_1 = x + y` is invariant under `S_{a,b}` everywhere. -/
theorem adlerInvariantI1_invariant {F : Type*} [CommRing F] {n : ℕ} (a b : F) :
    IsInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) Set.univ adlerInvariantI1 := by
  rw [isInvariantOn_iff]
  rintro ⟨⟨x, χ₁, χ₂⟩, ⟨y, ψ₁, ψ₂⟩⟩ _
  simp only [adlerInvariantI1_apply, grassmannAdlerMap_def]
  ring

/-- `I_2 = \chi_1 \chi_2 + \psi_1 \psi_2` is invariant under `S_{a,b}` everywhere. -/
theorem adlerInvariantI2_invariant {F : Type*} [CommRing F] {n : ℕ} (a b : F) :
    IsInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) Set.univ adlerInvariantI2 := by
  rw [isInvariantOn_iff]
  rintro ⟨⟨x, χ₁, χ₂⟩, ⟨y, ψ₁, ψ₂⟩⟩ _
  simp only [adlerInvariantI2_apply, grassmannAdlerMap_def, grassmannOddMul_sub_left,
    grassmannOddMul_add_right, grassmannOddMul_evenSmulOdd_left,
    grassmannOddMul_evenSmulOdd_right]
  ring

/-- `I_3 = b \chi_1 \chi_2 + a \psi_1 \psi_2 + (x + y)(\chi_1 \psi_2 + \psi_1 \chi_2)` is
invariant under `S_{a,b}` on `grassmannAdlerDomain F n`. -/
theorem adlerInvariantI3_invariant {F : Type*} [CommRing F] {n : ℕ} (a b : F) :
    IsInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) (grassmannAdlerDomain F n)
      (adlerInvariantI3 a b) := by
  rw [isInvariantOn_iff]
  rintro ⟨⟨x, χ₁, χ₂⟩, ⟨y, ψ₁, ψ₂⟩⟩ hs
  rw [mem_grassmannAdlerDomain_iff] at hs
  simp only [adlerInvariantI3_apply, grassmannAdlerMap_def, grassmannOddMul_sub_left,
    grassmannOddMul_add_right, grassmannOddMul_evenSmulOdd_left,
    grassmannOddMul_evenSmulOdd_right]
  set c : GrassmannEven F n := algebraMap F (GrassmannEven F n) (a - b)
  set α : GrassmannEven F n := c * Ring.inverse (x + y)
  have hα : (x + y) * α = c := by
    calc (x + y) * (c * Ring.inverse (x + y))
        = c * ((x + y) * Ring.inverse (x + y)) := by ring
      _ = c := by rw [Ring.mul_inverse_cancel (x + y) hs, mul_one]
  have hc : c = algebraMap F (GrassmannEven F n) a - algebraMap F (GrassmannEven F n) b :=
    map_sub _ a b
  rw [hc] at hα
  linear_combination
    (grassmannOddMul ψ₁ ψ₂ - grassmannOddMul χ₁ χ₂ - α * grassmannOddMul χ₁ ψ₂) * hα

/-- `J_1 = \chi_1 \psi_1` is an anti-invariant of `S_{a,b}` everywhere. -/
theorem adlerAntiInvariantJ1_antiInvariant {F : Type*} [Field F] [CharZero F] {n : ℕ} (a b : F) :
    IsAntiInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) Set.univ
      adlerAntiInvariantJ1 := by
  rw [isAntiInvariantOn_iff]
  rintro ⟨⟨x, χ₁, χ₂⟩, ⟨y, ψ₁, ψ₂⟩⟩ _
  simp only [adlerAntiInvariantJ1_apply, grassmannAdlerMap_def, grassmannOddMul_sub_left,
    grassmannOddMul_evenSmulOdd_left, grassmannOddMul_self, mul_zero, sub_zero]
  exact grassmannOddMul_comm ψ₁ χ₁

/-- `J_2 = \chi_2 \psi_2` is an anti-invariant of `S_{a,b}` everywhere. -/
theorem adlerAntiInvariantJ2_antiInvariant {F : Type*} [Field F] [CharZero F] {n : ℕ} (a b : F) :
    IsAntiInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) Set.univ
      adlerAntiInvariantJ2 := by
  rw [isAntiInvariantOn_iff]
  rintro ⟨⟨x, χ₁, χ₂⟩, ⟨y, ψ₁, ψ₂⟩⟩ _
  simp only [adlerAntiInvariantJ2_apply, grassmannAdlerMap_def, grassmannOddMul_add_right,
    grassmannOddMul_evenSmulOdd_right, grassmannOddMul_self, mul_zero, add_zero]
  exact grassmannOddMul_comm ψ₂ χ₂

/-- `I_4 = \chi_1 \psi_1 \chi_2 \psi_2` is invariant under `S_{a,b}` everywhere. -/
theorem adlerInvariantI4_invariant {F : Type*} [Field F] [CharZero F] {n : ℕ} (a b : F) :
    IsInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) Set.univ adlerInvariantI4 := by
  have hmul := (adlerAntiInvariantJ1_antiInvariant (F := F) (n := n) a b).mul
    (adlerAntiInvariantJ2_antiInvariant (F := F) (n := n) a b)
  rw [isInvariantOn_iff] at hmul ⊢
  intro z hz
  simpa only [adlerInvariantI4_apply] using hmul z hz

/-- Proposition `\label{YB n}` of `arXiv:2012.15121v1`: `S_{a,b}` admits the invariants
`I_1, I_2, I_3, I_4` on `grassmannAdlerDomain F n` and the anti-invariants `J_1, J_2`. -/
theorem proposition_YB_n {F : Type*} [Field F] [CharZero F] {n : ℕ} (a b : F) :
    IsInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) (grassmannAdlerDomain F n)
        adlerInvariantI1 ∧
      IsInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) (grassmannAdlerDomain F n)
        adlerInvariantI2 ∧
      IsInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) (grassmannAdlerDomain F n)
        (adlerInvariantI3 a b) ∧
      IsInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) (grassmannAdlerDomain F n)
        adlerInvariantI4 ∧
      IsAntiInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) (grassmannAdlerDomain F n)
        adlerAntiInvariantJ1 ∧
      IsAntiInvariantOn (grassmannAdlerMap (F := F) (n := n) a b) (grassmannAdlerDomain F n)
        adlerAntiInvariantJ2 := by
  refine ⟨?_, ?_, adlerInvariantI3_invariant a b, ?_, ?_, ?_⟩
  · rw [isInvariantOn_iff]
    intro z _
    exact (isInvariantOn_iff _ _ _).mp (adlerInvariantI1_invariant a b) z trivial
  · rw [isInvariantOn_iff]
    intro z _
    exact (isInvariantOn_iff _ _ _).mp (adlerInvariantI2_invariant a b) z trivial
  · rw [isInvariantOn_iff]
    intro z _
    exact (isInvariantOn_iff _ _ _).mp (adlerInvariantI4_invariant a b) z trivial
  · rw [isAntiInvariantOn_iff]
    intro z _
    exact (isAntiInvariantOn_iff _ _ _).mp (adlerAntiInvariantJ1_antiInvariant a b) z trivial
  · rw [isAntiInvariantOn_iff]
    intro z _
    exact (isAntiInvariantOn_iff _ _ _).mp (adlerAntiInvariantJ2_antiInvariant a b) z trivial

end InvariantsOverGammaN

/-! ### Bosonic limit over `\Gamma(n)` -/

section BosonicLimit

/-- Canonical bosonic embedding `x \mapsto (x \cdot \mathbb{1}, 0, 0) \in V_n^{1,2}`. -/
def bosonicEmbedState (F : Type*) [CommRing F] (n : ℕ) (x : F) :
    GrassmannState12 F n :=
  (algebraMap F (GrassmannEven F n) x, 0, 0)

/-- Evaluation of `bosonicEmbedState`. -/
@[simp]
theorem bosonicEmbedState_apply (F : Type*) [CommRing F] (n : ℕ) (x : F) :
    bosonicEmbedState F n x = (algebraMap F (GrassmannEven F n) x, 0, 0) := by
  rw [bosonicEmbedState]

/-- In the bosonic limit (`\chi_1 = \chi_2 = \psi_1 = \psi_2 = 0` and `x, y \in F`), the
Grassmann-extended Adler map `S_{a,b}` reduces to the classical Adler map `R_{a,b}`. -/
theorem grassmannAdlerMap_bosonic_limit {F : Type*} [Field F] (n : ℕ) (a b x y : F) :
    grassmannAdlerMap a b (bosonicEmbedState F n x, bosonicEmbedState F n y) =
      (bosonicEmbedState F n (classicalAdlerMap a b (x, y)).1,
        bosonicEmbedState F n (classicalAdlerMap a b (x, y)).2) := by
  have hinv : Ring.inverse (algebraMap F (GrassmannEven F n) x +
      algebraMap F (GrassmannEven F n) y) =
      algebraMap F (GrassmannEven F n) (x + y)⁻¹ := by
    rw [← map_add]
    by_cases hxy : x + y = 0
    · simp [hxy]
    · have hu : IsUnit (algebraMap F (GrassmannEven F n) (x + y)) :=
        (IsUnit.mk0 (x + y) hxy).map (algebraMap F (GrassmannEven F n))
      have hspec : algebraMap F (GrassmannEven F n) (x + y) = (hu.unit : GrassmannEven F n) :=
        hu.unit_spec.symm
      rw [hspec, Ring.inverse_unit]
      have hinv_left : Units.inv hu.unit * algebraMap F (GrassmannEven F n) (x + y) = 1 :=
        hu.val_inv_mul
      have hmul : algebraMap F (GrassmannEven F n) (x + y) *
          algebraMap F (GrassmannEven F n) (x + y)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hxy, map_one]
      calc Units.inv hu.unit
          = Units.inv hu.unit * (algebraMap F (GrassmannEven F n) (x + y) *
              algebraMap F (GrassmannEven F n) (x + y)⁻¹) := by rw [hmul, mul_one]
        _ = (Units.inv hu.unit * algebraMap F (GrassmannEven F n) (x + y)) *
              algebraMap F (GrassmannEven F n) (x + y)⁻¹ := by rw [mul_assoc]
        _ = algebraMap F (GrassmannEven F n) (x + y)⁻¹ := by rw [hinv_left, one_mul]
  simp only [grassmannAdlerMap_def, bosonicEmbedState_apply, classicalAdlerMap_apply,
    grassmannOddMul_zero_left, sub_zero, evenSmulOdd_zero_right, add_zero, hinv, div_eq_mul_inv,
    map_add, map_sub, map_mul, Prod.mk.injEq, and_true, true_and]
  ring

end BosonicLimit

end Papers.arxiv_2012_15121
