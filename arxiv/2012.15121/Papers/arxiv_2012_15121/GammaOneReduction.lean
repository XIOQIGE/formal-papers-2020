module

public import Papers.arxiv_2012_15121.GrassmannAdler
public import PaperLib.Algebra.Superalgebra.SquareZero
public import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality

/-!
# Reduction of the Grassmann Adler Map over `\Gamma(1)`

This module formalizes Section 4 (Proposition 4.0.1, Remark 4.0.2, and Remark 4.0.4) of
P. Adamopoulou, S. Konstantinou-Rizos, and G. Papamikos, "Integrable extensions of Adler's map via
Grassmann algebras" (`arXiv:2012.15121v1`).

## Main declarations

- `Papers.arxiv_2012_15121.gammaOneAlgEquiv`, `Papers.arxiv_2012_15121.gammaOneEvenEquiv`,
  `Papers.arxiv_2012_15121.gammaOneOddEquiv`, `Papers.arxiv_2012_15121.gammaOnePhaseEquiv`:
  identification `\Gamma(1) \cong F[\theta]/(\theta^2)` and
  `V_1^{1,2} \times V_1^{1,2} \simeq F^6`.
- `Papers.arxiv_2012_15121.gammaOnePairAdlerMap`, `Papers.arxiv_2012_15121.gammaOneAdlerMap`,
  `Papers.arxiv_2012_15121.gammaOnePhaseEquiv_grassmannAdlerMap`: reduction of `S_{a,b}` over
  `\Gamma(1)` to the commutative 6-dimensional map (Eqs. (17)–(18)).
- `Papers.arxiv_2012_15121.proposition_G1`: Proposition 4.0.1 establishing the
  parametric Yang--Baxter property and the invariants `I_1, I_2, I_3` (Eq. (19)).
- `Papers.arxiv_2012_15121.remark_4_3_non_invariance`,
  `Papers.arxiv_2012_15121.remark_4_3_anti_invariance_all_params`: Remark 4.0.2 showing that
  `J_1, J_2` fail to be anti-invariants for all parameters (over characteristic zero) and `I_4`
  fails to be an invariant of the `\Gamma(1)` map for `a \neq b`.
- `Papers.arxiv_2012_15121.gammaOneAdlerMap_iterate`,
  `Papers.arxiv_2012_15121.gammaOneAdlerMap_iterate_explicit`: Remark 4.0.4 closed-form orbit
  solution via the 2-periodic classical Adler map and constant `2 \times 2` fiber matrices with
  second-order linear recurrences.

## Source correspondence

- `main.tex` (`arXiv:2012.15121v1`, Section 4):
  - Eqs. (17)–(19), Proposition 4.0.1: `gammaOnePairAdlerMap`,
    `gammaOneAdlerMap`, `gammaOnePhaseEquiv_grassmannAdlerMap`, `proposition_G1`.
  - Remark 4.0.2: `remark_4_3_non_invariance`, `remark_4_3_anti_invariance_all_params`.
  - Remark 4.0.4: `gammaOneFiberMatrix1`, `gammaOneFiberMatrix2`,
    `gammaOneFiberMatrix1_pow_add_two`, `gammaOneFiberMatrix2_pow_add_two`,
    `gammaOneAdlerMap_iterate`, `gammaOneAdlerMap_iterate_explicit`.
-/

public section

namespace Papers.arxiv_2012_15121

open PaperLib
open scoped Matrix

/-! ### Reduction of `\Gamma(1)` to dual numbers `F[\theta]/(\theta^2)` and `F^6` -/

section GammaOneReduction

private def gammaOneIso (F : Type*) [CommRing F] :
    QuadraticMap.IsometryEquiv (0 : QuadraticForm F (Fin 1 → F)) (0 : QuadraticForm F F) where
  toLinearEquiv := LinearEquiv.funUnique (Fin 1) F F
  map_app' _ := rfl

/-- The `F`-algebra isomorphism `\Gamma(1) = \bigwedge(F^1) \simeqₐ[F] F[\theta]/(\theta^2)`
(`DualNumber F`). -/
noncomputable def gammaOneAlgEquiv (F : Type*) [CommRing F] :
    ExteriorAlgebra F (Fin 1 → F) ≃ₐ[F] DualNumber F :=
  (CliffordAlgebra.equivOfIsometry (gammaOneIso F)).trans (Superalgebra.exteriorSelfAlgEquiv F)

/-- Evaluation of `gammaOneAlgEquiv` on `algebraMap F _ p`. -/
theorem gammaOneAlgEquiv_algebraMap {F : Type*} [CommRing F] (p : F) :
    gammaOneAlgEquiv F (algebraMap F (ExteriorAlgebra F (Fin 1 → F)) p) =
      TrivSqZeroExt.inl p := by
  rw [gammaOneAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.commutes, AlgEquiv.commutes]
  rfl

/-- Evaluation of `gammaOneAlgEquiv` on the generator `\theta_0 \in \Gamma(1)_1`. -/
@[simp]
theorem gammaOneAlgEquiv_theta {F : Type*} [CommRing F] :
    gammaOneAlgEquiv F (grassmannTheta F (0 : Fin 1) : ExteriorAlgebra F (Fin 1 → F)) =
      DualNumber.eps := by
  rw [gammaOneAlgEquiv, AlgEquiv.trans_apply, grassmannTheta_def]
  change Superalgebra.exteriorSelfAlgEquiv F
      (CliffordAlgebra.equivOfIsometry (gammaOneIso F)
        (CliffordAlgebra.ι (0 : QuadraticForm F (Fin 1 → F)) (Pi.single (0 : Fin 1) (1 : F)))) =
    DualNumber.eps
  rw [CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  exact Superalgebra.exteriorSelfAlgEquiv_ι (1 : F)

/-- Inverse of `gammaOneAlgEquiv` sends `(p, \rho)` to `p \cdot \mathbb{1} + \rho \theta_0`. -/
theorem gammaOneAlgEquiv_symm_apply {F : Type*} [CommRing F] (x : DualNumber F) :
    (gammaOneAlgEquiv F).symm x =
      algebraMap F (ExteriorAlgebra F (Fin 1 → F)) x.fst +
        x.snd • (grassmannTheta F (0 : Fin 1) : ExteriorAlgebra F (Fin 1 → F)) := by
  rw [gammaOneAlgEquiv, AlgEquiv.symm_trans_apply,
    Superalgebra.exteriorSelfAlgEquiv_symm_apply, map_add, AlgEquiv.commutes]
  congr 1
  have hsingle : (gammaOneIso F).symm x.snd = x.snd • (Pi.single (0 : Fin 1) (1 : F)) := by
    ext i
    fin_cases i
    simp [gammaOneIso]
    rfl
  change (CliffordAlgebra.equivOfIsometry (gammaOneIso F)).symm
      (CliffordAlgebra.ι (0 : QuadraticForm F F) x.snd) =
    x.snd • (grassmannTheta F (0 : Fin 1) : ExteriorAlgebra F (Fin 1 → F))
  rw [CliffordAlgebra.equivOfIsometry_symm, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.ι (0 : QuadraticForm F (Fin 1 → F)) ((gammaOneIso F).symm x.snd) = _
  rw [hsingle, map_smul, grassmannTheta_def]

/-- `gammaOneAlgEquiv` preserves the `\mathbb{Z}_2`-grading between `\Gamma(1)` and
`DualNumber F`. -/
theorem gammaOneAlgEquiv_mem_superGrading_iff {F : Type*} [CommRing F] {i : ZMod 2}
    {x : ExteriorAlgebra F (Fin 1 → F)} :
    gammaOneAlgEquiv F x ∈ TrivSqZeroExt.superGrading F F i ↔ x ∈ grassmannGrading F 1 i := by
  rw [gammaOneAlgEquiv, AlgEquiv.trans_apply,
    Superalgebra.exteriorSelfAlgEquiv_mem_superGrading_iff,
    CliffordAlgebra.equivOfIsometry_mem_evenOdd_iff]

/-- Even elements of `\Gamma(1)` have the unique form `p \cdot \mathbb{1}` (`p \in F`). -/
noncomputable def gammaOneEvenEquiv (F : Type*) [CommRing F] :
    F ≃+* GrassmannEven F 1 where
  toFun p := algebraMap F (GrassmannEven F 1) p
  invFun x := (gammaOneAlgEquiv F (x : ExteriorAlgebra F (Fin 1 → F))).fst
  left_inv p := by
    change (gammaOneAlgEquiv F (algebraMap F (ExteriorAlgebra F (Fin 1 → F)) p)).fst = p
    rw [gammaOneAlgEquiv_algebraMap]
    rfl
  right_inv x := by
    apply Subtype.ext
    have hsnd : (gammaOneAlgEquiv F (x : ExteriorAlgebra F (Fin 1 → F))).snd = 0 :=
      (TrivSqZeroExt.mem_superGrading_zero_iff).mp
        (gammaOneAlgEquiv_mem_superGrading_iff.mpr x.2)
    have h := congrArg (gammaOneAlgEquiv F).symm
      (TrivSqZeroExt.ext rfl hsnd :
        gammaOneAlgEquiv F (x : ExteriorAlgebra F (Fin 1 → F)) =
          TrivSqZeroExt.inl (gammaOneAlgEquiv F (x : ExteriorAlgebra F (Fin 1 → F))).fst)
    rw [AlgEquiv.symm_apply_apply, gammaOneAlgEquiv_symm_apply] at h
    simpa using h.symm
  map_mul' p q := map_mul (algebraMap F (GrassmannEven F 1)) p q
  map_add' p q := map_add (algebraMap F (GrassmannEven F 1)) p q

@[simp]
theorem gammaOneEvenEquiv_apply {F : Type*} [CommRing F] (p : F) :
    gammaOneEvenEquiv F p = algebraMap F (GrassmannEven F 1) p := by
  rw [gammaOneEvenEquiv]
  rfl

@[simp]
theorem gammaOneEvenEquiv_symm_algebraMap {F : Type*} [CommRing F] (p : F) :
    (gammaOneEvenEquiv F).symm (algebraMap F (GrassmannEven F 1) p) = p :=
  (gammaOneEvenEquiv F).symm_apply_apply p

/-- Odd elements of `\Gamma(1)` have the unique form `\rho \theta_0` (`\rho \in F`). -/
noncomputable def gammaOneOddEquiv (F : Type*) [CommRing F] :
    F ≃ₗ[F] GrassmannOdd F 1 where
  toFun ρ := ρ • grassmannTheta F (0 : Fin 1)
  invFun χ := (gammaOneAlgEquiv F (χ : ExteriorAlgebra F (Fin 1 → F))).snd
  left_inv ρ := by
    simp
  right_inv χ := by
    apply Subtype.ext
    have hfst : (gammaOneAlgEquiv F (χ : ExteriorAlgebra F (Fin 1 → F))).fst = 0 :=
      (TrivSqZeroExt.mem_superGrading_one_iff).mp
        (gammaOneAlgEquiv_mem_superGrading_iff.mpr χ.2)
    have h := congrArg (gammaOneAlgEquiv F).symm
      (TrivSqZeroExt.ext hfst rfl :
        gammaOneAlgEquiv F (χ : ExteriorAlgebra F (Fin 1 → F)) =
          TrivSqZeroExt.inr (gammaOneAlgEquiv F (χ : ExteriorAlgebra F (Fin 1 → F))).snd)
    rw [AlgEquiv.symm_apply_apply, gammaOneAlgEquiv_symm_apply] at h
    simpa [Submodule.coe_smul] using h.symm
  map_add' ρ₁ ρ₂ := add_smul ρ₁ ρ₂ _
  map_smul' r ρ := mul_smul r ρ _

@[simp]
theorem gammaOneOddEquiv_apply {F : Type*} [CommRing F] (ρ : F) :
    gammaOneOddEquiv F ρ = ρ • grassmannTheta F (0 : Fin 1) := by
  rw [gammaOneOddEquiv]
  rfl

/-- In `\Gamma(1)`, the product of any two odd elements vanishes (`\theta_0^2 = 0`). -/
theorem grassmannOddMul_gammaOne_eq_zero {F : Type*} [CommRing F] (χ ψ : GrassmannOdd F 1) :
    grassmannOddMul χ ψ = 0 := by
  obtain ⟨ρ₁, rfl⟩ := (gammaOneOddEquiv F).surjective χ
  obtain ⟨ρ₂, rfl⟩ := (gammaOneOddEquiv F).surjective ψ
  apply Subtype.ext
  simp only [grassmannOddMul_def, gammaOneOddEquiv_apply, Submodule.coe_smul,
    ZeroMemClass.coe_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hsq : (grassmannTheta F (0 : Fin 1) : ExteriorAlgebra F (Fin 1 → F)) *
      grassmannTheta F (0 : Fin 1) = 0 := by
    rw [← sq]; exact grassmannTheta_sq F (0 : Fin 1)
  rw [hsq, smul_zero, smul_zero]

/-- Explicit coordinate bijection `F^6 \simeq V_1^{1,2} \times V_1^{1,2}` sending
`(x, \chi_1, \chi_2, y, \psi_1, \psi_2)` to
`((x \mathbb{1}, \chi_1 \theta_0, \chi_2 \theta_0),`
`(y \mathbb{1}, \psi_1 \theta_0, \psi_2 \theta_0))`. -/
noncomputable def gammaOnePhaseEquiv (F : Type*) [CommRing F] :
    (Fin 6 → F) ≃ GrassmannState12 F 1 × GrassmannState12 F 1 where
  toFun z :=
    ((gammaOneEvenEquiv F (z 0), gammaOneOddEquiv F (z 1), gammaOneOddEquiv F (z 2)),
     (gammaOneEvenEquiv F (z 3), gammaOneOddEquiv F (z 4), gammaOneOddEquiv F (z 5)))
  invFun s :=
    ![(gammaOneEvenEquiv F).symm s.1.1,
      (gammaOneOddEquiv F).symm s.1.2.1,
      (gammaOneOddEquiv F).symm s.1.2.2,
      (gammaOneEvenEquiv F).symm s.2.1,
      (gammaOneOddEquiv F).symm s.2.2.1,
      (gammaOneOddEquiv F).symm s.2.2.2]
  left_inv z := by
    ext i
    fin_cases i
    · exact (gammaOneEvenEquiv F).symm_apply_apply (z 0)
    · exact (gammaOneOddEquiv F).symm_apply_apply (z 1)
    · exact (gammaOneOddEquiv F).symm_apply_apply (z 2)
    · exact (gammaOneEvenEquiv F).symm_apply_apply (z 3)
    · exact (gammaOneOddEquiv F).symm_apply_apply (z 4)
    · exact (gammaOneOddEquiv F).symm_apply_apply (z 5)
  right_inv s := by
    rcases s with ⟨⟨x, χ₁, χ₂⟩, ⟨y, ψ₁, ψ₂⟩⟩
    simp

@[simp]
theorem gammaOnePhaseEquiv_apply {F : Type*} [CommRing F] (z : Fin 6 → F) :
    gammaOnePhaseEquiv F z =
      ((gammaOneEvenEquiv F (z 0), gammaOneOddEquiv F (z 1), gammaOneOddEquiv F (z 2)),
       (gammaOneEvenEquiv F (z 3), gammaOneOddEquiv F (z 4), gammaOneOddEquiv F (z 5))) := by
  rw [gammaOnePhaseEquiv]
  rfl

/-- Coordinate splitting `F^3 \times F^3 \simeq F^6` between paired states
`((x, \chi_1, \chi_2), (y, \psi_1, \psi_2))` and 6-vectors. -/
def finThreeProdEquivFinSix (F : Type*) : (Fin 3 → F) × (Fin 3 → F) ≃ (Fin 6 → F) where
  toFun p := ![p.1 0, p.1 1, p.1 2, p.2 0, p.2 1, p.2 2]
  invFun z := (![z 0, z 1, z 2], ![z 3, z 4, z 5])
  left_inv p := by
    rcases p with ⟨u, v⟩
    ext i <;> fin_cases i <;> rfl
  right_inv z := by
    ext i
    fin_cases i <;> rfl

@[simp]
theorem finThreeProdEquivFinSix_apply {F : Type*} (p : (Fin 3 → F) × (Fin 3 → F)) :
    finThreeProdEquivFinSix F p = ![p.1 0, p.1 1, p.1 2, p.2 0, p.2 1, p.2 2] := by
  rw [finThreeProdEquivFinSix]
  rfl

@[simp]
theorem finThreeProdEquivFinSix_symm_apply {F : Type*} (z : Fin 6 → F) :
    (finThreeProdEquivFinSix F).symm z = (![z 0, z 1, z 2], ![z 3, z 4, z 5]) := by
  rw [finThreeProdEquivFinSix]
  rfl

end GammaOneReduction

/-! ### The 6-dimensional commutative Adler map (Eqs. (17)–(18))
and Proposition 4.0.1 -/

section GammaOneMapAndProposition

/-- The 6-dimensional commutative Adler map `S_{a,b} : F^6 \to F^6` from Eqs. (17)–(18)
of `arXiv:2012.15121v1`. -/
def gammaOneAdlerMap {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) : Fin 6 → F :=
  let α := (a - b) / (z 0 + z 3)
  ![z 3 + α, z 4 - α * z 1, z 5, z 0 - α, z 1, z 2 + α * z 5]

/-- Definitional unfolding of `gammaOneAdlerMap`. -/
theorem gammaOneAdlerMap_def {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    gammaOneAdlerMap a b z =
      let α := (a - b) / (z 0 + z 3)
      ![z 3 + α, z 4 - α * z 1, z 5, z 0 - α, z 1, z 2 + α * z 5] := by
  rw [gammaOneAdlerMap]

@[simp]
theorem gammaOneAdlerMap_zero {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    gammaOneAdlerMap a b z 0 = z 3 + (a - b) / (z 0 + z 3) := by
  rw [gammaOneAdlerMap]
  rfl

@[simp]
theorem gammaOneAdlerMap_one {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    gammaOneAdlerMap a b z 1 = z 4 - ((a - b) / (z 0 + z 3)) * z 1 := by
  rw [gammaOneAdlerMap]
  rfl

@[simp]
theorem gammaOneAdlerMap_two {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    gammaOneAdlerMap a b z 2 = z 5 := by
  rw [gammaOneAdlerMap]
  rfl

@[simp]
theorem gammaOneAdlerMap_three {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    gammaOneAdlerMap a b z 3 = z 0 - (a - b) / (z 0 + z 3) := by
  rw [gammaOneAdlerMap]
  rfl

@[simp]
theorem gammaOneAdlerMap_four {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    gammaOneAdlerMap a b z 4 = z 1 := by
  rw [gammaOneAdlerMap]
  rfl

@[simp]
theorem gammaOneAdlerMap_five {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    gammaOneAdlerMap a b z 5 = z 2 + ((a - b) / (z 0 + z 3)) * z 5 := by
  rw [gammaOneAdlerMap]
  rfl

/-- Paired-factor presentation `S_{a,b} : F^3 \times F^3 \to F^3 \times F^3` of the `\Gamma(1)`
Adler map for the Yang--Baxter equation. -/
def gammaOnePairAdlerMap {F : Type*} [Field F] (a b : F)
    (p : (Fin 3 → F) × (Fin 3 → F)) : (Fin 3 → F) × (Fin 3 → F) :=
  let α := (a - b) / (p.1 0 + p.2 0)
  (![p.2 0 + α, p.2 1 - α * p.1 1, p.2 2], ![p.1 0 - α, p.1 1, p.1 2 + α * p.2 2])

@[simp]
theorem gammaOnePairAdlerMap_apply {F : Type*} [Field F] (a b : F)
    (p : (Fin 3 → F) × (Fin 3 → F)) :
    gammaOnePairAdlerMap a b p =
      (![p.2 0 + (a - b) / (p.1 0 + p.2 0),
          p.2 1 - (a - b) / (p.1 0 + p.2 0) * p.1 1, p.2 2],
       ![p.1 0 - (a - b) / (p.1 0 + p.2 0),
          p.1 1, p.1 2 + (a - b) / (p.1 0 + p.2 0) * p.2 2]) := by
  rw [gammaOnePairAdlerMap]

/-- Conjugation equivalence between `gammaOnePairAdlerMap` on `F^3 \times F^3` and
`gammaOneAdlerMap` on `F^6`. -/
theorem finThreeProdEquivFinSix_gammaOnePairAdlerMap {F : Type*} [Field F] (a b : F)
    (p : (Fin 3 → F) × (Fin 3 → F)) :
    finThreeProdEquivFinSix F (gammaOnePairAdlerMap a b p) =
      gammaOneAdlerMap a b (finThreeProdEquivFinSix F p) := by
  ext i
  fin_cases i <;> simp

/-- Regularity domain `\{z \in F^6 \mid x + y \neq 0\}` of the `\Gamma(1)` Adler map. -/
def gammaOneAdlerDomain (F : Type*) [Field F] : Set (Fin 6 → F) :=
  {z | z 0 + z 3 ≠ 0}

@[simp]
theorem mem_gammaOneAdlerDomain_iff {F : Type*} [Field F] {z : Fin 6 → F} :
    z ∈ gammaOneAdlerDomain F ↔ z 0 + z 3 ≠ 0 := by
  rw [gammaOneAdlerDomain, Set.mem_ofPred_eq]

/-- Regularity domain `\{(u, v) \in F^3 \times F^3 \mid u_0 + v_0 \neq 0\}` in paired form. -/
def gammaOnePairAdlerDomain (F : Type*) [Field F] : Set ((Fin 3 → F) × (Fin 3 → F)) :=
  {p | p.1 0 + p.2 0 ≠ 0}

@[simp]
theorem mem_gammaOnePairAdlerDomain_iff {F : Type*} [Field F]
    {p : (Fin 3 → F) × (Fin 3 → F)} :
    p ∈ gammaOnePairAdlerDomain F ↔ p.1 0 + p.2 0 ≠ 0 := by
  rw [gammaOnePairAdlerDomain, Set.mem_ofPred_eq]

theorem gammaOneAdlerMap_mem_domain {F : Type*} [Field F] (a b : F) {z : Fin 6 → F}
    (hz : z ∈ gammaOneAdlerDomain F) :
    gammaOneAdlerMap a b z ∈ gammaOneAdlerDomain F := by
  change (z 3 + (a - b) / (z 0 + z 3)) + (z 0 - (a - b) / (z 0 + z 3)) ≠ 0
  have hsum : (z 3 + (a - b) / (z 0 + z 3)) + (z 0 - (a - b) / (z 0 + z 3)) = z 0 + z 3 := by
    ring
  rw [hsum]
  exact hz

theorem gammaOnePairAdlerMap_mem_domain {F : Type*} [Field F] (a b : F)
    {p : (Fin 3 → F) × (Fin 3 → F)} (hp : p ∈ gammaOnePairAdlerDomain F) :
    gammaOnePairAdlerMap a b p ∈ gammaOnePairAdlerDomain F := by
  change (p.2 0 + (a - b) / (p.1 0 + p.2 0)) + (p.1 0 - (a - b) / (p.1 0 + p.2 0)) ≠ 0
  have hsum : (p.2 0 + (a - b) / (p.1 0 + p.2 0)) +
      (p.1 0 - (a - b) / (p.1 0 + p.2 0)) = p.1 0 + p.2 0 := by ring
  rw [hsum]
  exact hp

/-- Restricting the Grassmann-extended Adler map `S_{a,b}` to `\Gamma(1)` and equating
coefficients of `\mathbb{1}` and `\theta` yields `gammaOneAdlerMap` (Eq. (18)). -/
theorem gammaOnePhaseEquiv_grassmannAdlerMap {F : Type*} [Field F] (a b : F)
    {z : Fin 6 → F} (hz : z ∈ gammaOneAdlerDomain F) :
    grassmannAdlerMap a b (gammaOnePhaseEquiv F z) =
      gammaOnePhaseEquiv F (gammaOneAdlerMap a b z) := by
  have hinv : Ring.inverse (algebraMap F (GrassmannEven F 1) (z 0) +
      algebraMap F (GrassmannEven F 1) (z 3)) =
      algebraMap F (GrassmannEven F 1) (z 0 + z 3)⁻¹ := by
    rw [← map_add]
    have hu : IsUnit (algebraMap F (GrassmannEven F 1) (z 0 + z 3)) :=
      (IsUnit.mk0 (z 0 + z 3) hz).map (algebraMap F (GrassmannEven F 1))
    conv_lhs => rw [← hu.unit_spec, Ring.inverse_unit]
    have hinv_left : Units.inv hu.unit * algebraMap F (GrassmannEven F 1) (z 0 + z 3) = 1 :=
      hu.val_inv_mul
    have hmul : algebraMap F (GrassmannEven F 1) (z 0 + z 3) *
        algebraMap F (GrassmannEven F 1) (z 0 + z 3)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hz, map_one]
    calc Units.inv hu.unit
        = Units.inv hu.unit * (algebraMap F (GrassmannEven F 1) (z 0 + z 3) *
            algebraMap F (GrassmannEven F 1) (z 0 + z 3)⁻¹) := by rw [hmul, mul_one]
      _ = (Units.inv hu.unit * algebraMap F (GrassmannEven F 1) (z 0 + z 3)) *
            algebraMap F (GrassmannEven F 1) (z 0 + z 3)⁻¹ := by rw [mul_assoc]
      _ = algebraMap F (GrassmannEven F 1) (z 0 + z 3)⁻¹ := by rw [hinv_left, one_mul]
  have hsmul_odd : ∀ (r ρ : F),
      evenSmulOdd (algebraMap F (GrassmannEven F 1) r) (gammaOneOddEquiv F ρ) =
        gammaOneOddEquiv F (r * ρ) := by
    intro r ρ
    apply Subtype.ext
    simp only [evenSmulOdd_def, gammaOneOddEquiv_apply, Submodule.coe_smul, Algebra.smul_def]
    change (algebraMap F (ExteriorAlgebra F (Fin 1 → F))) r *
        ((algebraMap F (ExteriorAlgebra F (Fin 1 → F))) ρ *
          (grassmannTheta F (0 : Fin 1) : ExteriorAlgebra F (Fin 1 → F))) =
      (algebraMap F (ExteriorAlgebra F (Fin 1 → F))) (r * ρ) *
        (grassmannTheta F (0 : Fin 1) : ExteriorAlgebra F (Fin 1 → F))
    rw [← mul_assoc, ← map_mul]
  simp only [gammaOnePhaseEquiv, Equiv.coe_fn_mk, grassmannAdlerMap_def,
    grassmannOddMul_gammaOne_eq_zero, sub_zero, gammaOneEvenEquiv_apply, hinv,
    ← map_mul, hsmul_odd, ← div_eq_mul_inv, gammaOneAdlerMap_zero, gammaOneAdlerMap_one,
    gammaOneAdlerMap_two, gammaOneAdlerMap_three, gammaOneAdlerMap_four, gammaOneAdlerMap_five,
    Prod.mk.injEq, true_and, and_true]
  exact ⟨⟨(map_add _ _ _).symm, (map_sub _ _ _).symm⟩,
    ⟨(map_sub _ _ _).symm, (map_add _ _ _).symm⟩⟩

/-- Commutative first invariant `I_1 = x + y` on `F^6`. -/
def gammaOneI1 {F : Type*} [CommRing F] (z : Fin 6 → F) : F :=
  z 0 + z 3

@[simp]
theorem gammaOneI1_apply {F : Type*} [CommRing F] (z : Fin 6 → F) :
    gammaOneI1 z = z 0 + z 3 := by
  rw [gammaOneI1]

/-- Commutative second invariant `I_2 = \chi_1 \chi_2 + \psi_1 \psi_2` on `F^6`. -/
def gammaOneI2 {F : Type*} [CommRing F] (z : Fin 6 → F) : F :=
  z 1 * z 2 + z 4 * z 5

@[simp]
theorem gammaOneI2_apply {F : Type*} [CommRing F] (z : Fin 6 → F) :
    gammaOneI2 z = z 1 * z 2 + z 4 * z 5 := by
  rw [gammaOneI2]

/-- Commutative third invariant `I_3 = b \chi_1 \chi_2 + a \psi_1 \psi_2 +
(x + y)(\chi_1 \psi_2 + \psi_1 \chi_2)` on `F^6`. -/
def gammaOneI3 {F : Type*} [CommRing F] (a b : F) (z : Fin 6 → F) : F :=
  b * (z 1 * z 2) + a * (z 4 * z 5) + (z 0 + z 3) * (z 1 * z 5 + z 4 * z 2)

@[simp]
theorem gammaOneI3_apply {F : Type*} [CommRing F] (a b : F) (z : Fin 6 → F) :
    gammaOneI3 a b z =
      b * (z 1 * z 2) + a * (z 4 * z 5) + (z 0 + z 3) * (z 1 * z 5 + z 4 * z 2) := by
  rw [gammaOneI3]

theorem gammaOneI1_invariant {F : Type*} [Field F] (a b : F) :
    IsInvariantOn (gammaOnePairAdlerMap (F := F) a b) (gammaOnePairAdlerDomain F)
      (fun p ↦ gammaOneI1 (finThreeProdEquivFinSix F p)) := by
  rw [isInvariantOn_iff]
  intro p _
  simp
  ring

theorem gammaOneI2_invariant {F : Type*} [Field F] (a b : F) :
    IsInvariantOn (gammaOnePairAdlerMap (F := F) a b) (gammaOnePairAdlerDomain F)
      (fun p ↦ gammaOneI2 (finThreeProdEquivFinSix F p)) := by
  rw [isInvariantOn_iff]
  intro p _
  simp
  ring

theorem gammaOneI3_invariant {F : Type*} [Field F] (a b : F) :
    IsInvariantOn (gammaOnePairAdlerMap (F := F) a b) (gammaOnePairAdlerDomain F)
      (fun p ↦ gammaOneI3 a b (finThreeProdEquivFinSix F p)) := by
  rw [isInvariantOn_iff]
  intro p hp
  rw [mem_gammaOnePairAdlerDomain_iff] at hp
  simp only [gammaOneI3_apply, finThreeProdEquivFinSix_apply, gammaOnePairAdlerMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  apply mul_right_cancel₀ hp
  calc
    (b * ((p.2 1 - (a - b) / (p.1 0 + p.2 0) * p.1 1) * p.2 2) +
        a * (p.1 1 * (p.1 2 + (a - b) / (p.1 0 + p.2 0) * p.2 2)) +
        (p.2 0 + (a - b) / (p.1 0 + p.2 0) + (p.1 0 - (a - b) / (p.1 0 + p.2 0))) *
          ((p.2 1 - (a - b) / (p.1 0 + p.2 0) * p.1 1) *
              (p.1 2 + (a - b) / (p.1 0 + p.2 0) * p.2 2) +
            p.1 1 * p.2 2)) * (p.1 0 + p.2 0)
      = b * p.2 1 * p.2 2 * (p.1 0 + p.2 0) -
          b * ((a - b) / (p.1 0 + p.2 0) * (p.1 0 + p.2 0)) * p.1 1 * p.2 2 +
        a * p.1 1 * p.1 2 * (p.1 0 + p.2 0) +
          a * p.1 1 * ((a - b) / (p.1 0 + p.2 0) * (p.1 0 + p.2 0)) * p.2 2 +
        (p.1 0 + p.2 0) * p.2 1 * p.1 2 * (p.1 0 + p.2 0) +
          (p.1 0 + p.2 0) * p.2 1 * ((a - b) / (p.1 0 + p.2 0) * (p.1 0 + p.2 0)) * p.2 2 -
        (p.1 0 + p.2 0) * ((a - b) / (p.1 0 + p.2 0) * (p.1 0 + p.2 0)) * p.1 1 * p.1 2 -
          ((a - b) / (p.1 0 + p.2 0) * (p.1 0 + p.2 0)) *
            ((a - b) / (p.1 0 + p.2 0) * (p.1 0 + p.2 0)) * p.1 1 * p.2 2 +
        (p.1 0 + p.2 0) * p.1 1 * p.2 2 * (p.1 0 + p.2 0) := by ring
    _ = b * p.2 1 * p.2 2 * (p.1 0 + p.2 0) - b * (a - b) * p.1 1 * p.2 2 +
        a * p.1 1 * p.1 2 * (p.1 0 + p.2 0) + a * p.1 1 * (a - b) * p.2 2 +
        (p.1 0 + p.2 0) * p.2 1 * p.1 2 * (p.1 0 + p.2 0) +
          (p.1 0 + p.2 0) * p.2 1 * (a - b) * p.2 2 -
        (p.1 0 + p.2 0) * (a - b) * p.1 1 * p.1 2 -
          (a - b) * (a - b) * p.1 1 * p.2 2 +
        (p.1 0 + p.2 0) * p.1 1 * p.2 2 * (p.1 0 + p.2 0) := by
        simp only [div_mul_cancel₀ _ hp]
    _ = (b * (p.1 1 * p.1 2) + a * (p.2 1 * p.2 2) +
          (p.1 0 + p.2 0) * (p.1 1 * p.2 2 + p.2 1 * p.1 2)) * (p.1 0 + p.2 0) := by ring

/-- Regularity domain in `(F^3)^3` for the parametric Yang--Baxter equation of
`gammaOnePairAdlerMap`. -/
def gammaOneAdlerYBDomain (F : Type*) [Field F] (a b c : F) :
    Set ((Fin 3 → F) × (Fin 3 → F) × (Fin 3 → F)) :=
  {t | (t.1 0, t.2.1 0, t.2.2 0) ∈ classicalAdlerYBDomain F a b c}

@[simp]
theorem mem_gammaOneAdlerYBDomain_iff {F : Type*} [Field F] {a b c : F}
    {t : (Fin 3 → F) × (Fin 3 → F) × (Fin 3 → F)} :
    t ∈ gammaOneAdlerYBDomain F a b c ↔
      (t.1 0, t.2.1 0, t.2.2 0) ∈ classicalAdlerYBDomain F a b c := by
  rw [gammaOneAdlerYBDomain, Set.mem_ofPred_eq]

/-- The 6-dimensional commutative Adler map satisfies the parametric Yang--Baxter equation on
`gammaOneAdlerYBDomain`. -/
theorem gammaOneAdlerMap_isParametricYangBaxter (F : Type*) [Field F] :
    IsParametricYangBaxterOn (gammaOnePairAdlerMap (F := F)) (gammaOneAdlerYBDomain F) := by
  rw [isParametricYangBaxterOn_iff]
  rintro a b c ⟨z₁, z₂, z₃⟩ ht
  rw [mem_gammaOneAdlerYBDomain_iff, mem_classicalAdlerYBDomain_iff] at ht
  obtain ⟨hxy, hyz, hab, hbc⟩ := ht
  set x := z₁ 0
  set y := z₂ 0
  set z := z₃ 0
  have h1_eq : x + (y + (c - b) / (y + z)) = ((x + y) * (y + z) - (b - c)) / (y + z) := by
    apply mul_right_cancel₀ hyz
    rw [add_mul, add_mul, div_mul_cancel₀ _ hyz, div_mul_cancel₀ _ hyz]
    ring
  have h2_eq : (y + (c - b) / (y + z) + (a - c) / (x + (y + (c - b) / (y + z)))) +
      (z + (b - c) / (y + z)) =
      (y + z) * ((x + y) * (y + z) + (a - b)) / ((x + y) * (y + z) - (b - c)) := by
    rw [h1_eq, div_div_eq_mul_div]
    apply mul_right_cancel₀ (mul_ne_zero hyz hbc)
    calc
      (y + (c - b) / (y + z) + (a - c) * (y + z) / ((x + y) * (y + z) - (b - c)) +
          (z + (b - c) / (y + z))) * ((y + z) * ((x + y) * (y + z) - (b - c)))
        = (y + z) * ((y + z) * ((x + y) * (y + z) - (b - c))) +
            ((c - b) / (y + z) * (y + z) + (b - c) / (y + z) * (y + z)) *
              ((x + y) * (y + z) - (b - c)) +
            (a - c) * (y + z) / ((x + y) * (y + z) - (b - c)) *
              ((x + y) * (y + z) - (b - c)) * (y + z) := by ring
      _ = (y + z) * ((y + z) * ((x + y) * (y + z) - (b - c))) + ((c - b) + (b - c)) *
            ((x + y) * (y + z) - (b - c)) + (a - c) * (y + z) * (y + z) := by
          rw [div_mul_cancel₀ _ hyz, div_mul_cancel₀ _ hyz, div_mul_cancel₀ _ hbc]
      _ = (y + z) * ((x + y) * (y + z) + (a - b)) * (y + z) := by ring
      _ = (y + z) * ((x + y) * (y + z) + (a - b)) / ((x + y) * (y + z) - (b - c)) *
            ((y + z) * ((x + y) * (y + z) - (b - c))) := by
          rw [mul_comm (y + z) ((x + y) * (y + z) - (b - c)), ← mul_assoc, div_mul_cancel₀ _ hbc]
  have h3_eq : y + (a - b) / (x + y) + z = ((x + y) * (y + z) + (a - b)) / (x + y) := by
    apply mul_right_cancel₀ hxy
    rw [add_mul, add_mul, div_mul_cancel₀ _ hxy, div_mul_cancel₀ _ hxy]
    ring
  have h4_eq : x + (b - a) / (x + y) +
      (y + (a - b) / (x + y) + (c - a) / (y + (a - b) / (x + y) + z)) =
      (x + y) * ((x + y) * (y + z) - (b - c)) / ((x + y) * (y + z) + (a - b)) := by
    rw [h3_eq, div_div_eq_mul_div]
    apply mul_right_cancel₀ (mul_ne_zero hxy hab)
    calc
      (x + (b - a) / (x + y) +
          (y + (a - b) / (x + y) + (c - a) * (x + y) / ((x + y) * (y + z) + (a - b)))) *
          ((x + y) * ((x + y) * (y + z) + (a - b)))
        = (x + y) * ((x + y) * ((x + y) * (y + z) + (a - b))) +
            ((b - a) / (x + y) * (x + y) + (a - b) / (x + y) * (x + y)) *
              ((x + y) * (y + z) + (a - b)) +
            (c - a) * (x + y) / ((x + y) * (y + z) + (a - b)) *
              ((x + y) * (y + z) + (a - b)) * (x + y) := by ring
      _ = (x + y) * ((x + y) * ((x + y) * (y + z) + (a - b))) + ((b - a) + (a - b)) *
            ((x + y) * (y + z) + (a - b)) + (c - a) * (x + y) * (x + y) := by
          rw [div_mul_cancel₀ _ hxy, div_mul_cancel₀ _ hxy, div_mul_cancel₀ _ hab]
      _ = (x + y) * ((x + y) * (y + z) - (b - c)) * (x + y) := by ring
      _ = (x + y) * ((x + y) * (y + z) - (b - c)) / ((x + y) * (y + z) + (a - b)) *
            ((x + y) * ((x + y) * (y + z) + (a - b))) := by
          rw [mul_comm (x + y) ((x + y) * (y + z) + (a - b)), ← mul_assoc, div_mul_cancel₀ _ hab]
  have hyb_bos := (isParametricYangBaxterOn_iff _ _).mp
    (classicalAdlerMap_isParametricYangBaxter F) a b c (x, y, z)
    (mem_classicalAdlerYBDomain_iff.mpr ⟨hxy, hyz, hab, hbc⟩)
  simp only [map12_apply, map23_apply, map13_apply, classicalAdlerMap_apply,
    Prod.mk.injEq] at hyb_bos
  have h_cb : (c - b) / (y + z) = -((b - c) / (y + z)) := by ring
  have h_ba : (b - a) / (x + y) = -((a - b) / (x + y)) := by ring
  have h_ca : (c - a) / (y + (a - b) / (x + y) + z) =
      -((a - c) / (y + (a - b) / (x + y) + z)) := by ring
  rw [h_cb, h_ba, h_ca] at hyb_bos
  simp only [← sub_eq_add_neg] at hyb_bos
  have h_ba2 : (b - a) / (y - (b - c) / (y + z) + (a - c) / (x + (y - (b - c) / (y + z))) +
      (z + (b - c) / (y + z))) =
      -((a - b) / (y - (b - c) / (y + z) + (a - c) / (x + (y - (b - c) / (y + z))) +
        (z + (b - c) / (y + z)))) := by ring
  have h_ca2 : (c - a) / (x + (y - (b - c) / (y + z))) =
      -((a - c) / (x + (y - (b - c) / (y + z)))) := by ring
  have h_cb2 : (c - b) / (x - (a - b) / (x + y) +
      (y + (a - b) / (x + y) - (a - c) / (y + (a - b) / (x + y) + z))) =
      -((b - c) / (x - (a - b) / (x + y) +
        (y + (a - b) / (x + y) - (a - c) / (y + (a - b) / (x + y) + z)))) := by ring
  rw [h_ba2, h_ca2, h_cb2] at hyb_bos
  simp only [← sub_eq_add_neg] at hyb_bos
  have h_sign1 : y + (c - b) / (y + z) = y - (b - c) / (y + z) := by ring
  have h_sign2 : x + (b - a) / (x + y) = x - (a - b) / (x + y) := by ring
  have h_sign3 : y + (a - b) / (x + y) + (c - a) / (y + (a - b) / (x + y) + z) =
      y + (a - b) / (x + y) - (a - c) / (y + (a - b) / (x + y) + z) := by ring
  simp only [map12_apply, map23_apply, map13_apply, Prod.mk.injEq]
  set P := (x + y) * (y + z) - (b - c)
  set Q := (x + y) * (y + z) + (a - b)
  have hP : P ≠ 0 := hbc
  have hQ : Q ≠ 0 := hab
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [gammaOnePairAdlerMap, Matrix.cons_val_zero]
      exact hyb_bos.1
    · suffices z₃ 1 - (b - c) / (y + z) * z₂ 1 -
            (a - b) / ((y + (c - b) / (y + z) + (a - c) / (x + (y + (c - b) / (y + z)))) +
              (z + (b - c) / (y + z))) *
              (z₂ 1 - (a - c) / (x + (y + (c - b) / (y + z))) * z₁ 1) =
          z₃ 1 - (a - c) / (y + (a - b) / (x + y) + z) *
            (z₂ 1 - (a - b) / (x + y) * z₁ 1) by
        rw [h_sign1] at this
        simpa [gammaOnePairAdlerMap, x, y, z] using this
      rw [h2_eq, h1_eq, h3_eq, div_div_eq_mul_div, div_div_eq_mul_div, div_div_eq_mul_div]
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hxy hyz) hP) hQ)
      calc
        (z₃ 1 - (b - c) / (y + z) * z₂ 1 -
            (a - b) * P / ((y + z) * Q) * (z₂ 1 - (a - c) * (y + z) / P * z₁ 1)) *
            ((x + y) * (y + z) * P * Q)
          = z₃ 1 * (x + y) * (y + z) * P * Q -
              (b - c) / (y + z) * (y + z) * z₂ 1 * (x + y) * P * Q -
              (a - b) * P / ((y + z) * Q) * ((y + z) * Q) * z₂ 1 * (x + y) * P +
              (a - b) * P / ((y + z) * Q) * ((y + z) * Q) *
                ((a - c) * (y + z) / P * P) * z₁ 1 * (x + y) := by ring
        _ = z₃ 1 * (x + y) * (y + z) * P * Q - (b - c) * z₂ 1 * (x + y) * P * Q -
              (a - b) * P * z₂ 1 * (x + y) * P +
              (a - b) * P * ((a - c) * (y + z)) * z₁ 1 * (x + y) := by
            rw [div_mul_cancel₀ _ hyz, div_mul_cancel₀ _ (mul_ne_zero hyz hQ),
              div_mul_cancel₀ _ hP]
        _ = z₃ 1 * (x + y) * (y + z) * P * Q -
              (a - c) * (x + y) * z₂ 1 * (x + y) * (y + z) * P +
              (a - c) * (x + y) * (a - b) * z₁ 1 * (y + z) * P := by
            dsimp only [P, Q]; ring
        _ = (z₃ 1 - (a - c) * (x + y) / Q * (z₂ 1 - (a - b) / (x + y) * z₁ 1)) *
              ((x + y) * (y + z) * P * Q) := by
            have : (z₃ 1 - (a - c) * (x + y) / Q * (z₂ 1 - (a - b) / (x + y) * z₁ 1)) *
                ((x + y) * (y + z) * P * Q) =
                z₃ 1 * (x + y) * (y + z) * P * Q -
                (a - c) * (x + y) / Q * Q * z₂ 1 * (x + y) * (y + z) * P +
                (a - c) * (x + y) / Q * Q * ((a - b) / (x + y) * (x + y)) * z₁ 1 *
                  (y + z) * P := by ring
            rw [this, div_mul_cancel₀ _ hQ, div_mul_cancel₀ _ hxy]
    · simp [gammaOnePairAdlerMap]
  · ext i
    fin_cases i
    · simp only [gammaOnePairAdlerMap, Matrix.cons_val_zero]
      exact hyb_bos.2.1
    · suffices z₂ 1 - (a - c) / (x + (y + (c - b) / (y + z))) * z₁ 1 =
          z₂ 1 - (a - b) / (x + y) * z₁ 1 -
            (b - c) / (x + (b - a) / (x + y) +
              (y + (a - b) / (x + y) + (c - a) / (y + (a - b) / (x + y) + z))) * z₁ 1 by
        rw [h_sign1, h_sign2, h_sign3] at this
        simpa [gammaOnePairAdlerMap, x, y, z] using this
      rw [h1_eq, h4_eq, div_div_eq_mul_div, div_div_eq_mul_div]
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hxy hP) hQ)
      calc
        (z₂ 1 - (a - c) * (y + z) / P * z₁ 1) * ((x + y) * P * Q)
          = z₂ 1 * (x + y) * P * Q -
              (a - c) * (y + z) / P * P * z₁ 1 * (x + y) * Q := by ring
        _ = z₂ 1 * (x + y) * P * Q - (a - c) * (y + z) * z₁ 1 * (x + y) * Q := by
            rw [div_mul_cancel₀ _ hP]
        _ = z₂ 1 * (x + y) * P * Q - (a - b) * z₁ 1 * P * Q -
              (b - c) * Q * z₁ 1 * Q := by
            dsimp only [P, Q]; ring
        _ = (z₂ 1 - (a - b) / (x + y) * z₁ 1 - (b - c) * Q / ((x + y) * P) * z₁ 1) *
              ((x + y) * P * Q) := by
            have : (z₂ 1 - (a - b) / (x + y) * z₁ 1 - (b - c) * Q / ((x + y) * P) * z₁ 1) *
                ((x + y) * P * Q) =
                z₂ 1 * (x + y) * P * Q - (a - b) / (x + y) * (x + y) * z₁ 1 * P * Q -
                (b - c) * Q / ((x + y) * P) * ((x + y) * P) * z₁ 1 * Q := by ring
            rw [this, div_mul_cancel₀ _ hxy, div_mul_cancel₀ _ (mul_ne_zero hxy hP)]
    · suffices z₂ 2 + (b - c) / (y + z) * z₃ 2 +
            (a - b) / ((y + (c - b) / (y + z) + (a - c) / (x + (y + (c - b) / (y + z)))) +
              (z + (b - c) / (y + z))) * z₃ 2 =
          z₂ 2 + (a - c) / (y + (a - b) / (x + y) + z) * z₃ 2 by
        rw [h_sign1] at this
        simpa [gammaOnePairAdlerMap, x, y, z] using this
      rw [h2_eq, h3_eq, div_div_eq_mul_div, div_div_eq_mul_div]
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hxy hyz) hQ)
      calc
        (z₂ 2 + (b - c) / (y + z) * z₃ 2 + (a - b) * P / ((y + z) * Q) * z₃ 2) *
            ((x + y) * (y + z) * Q)
          = z₂ 2 * (x + y) * (y + z) * Q +
              (b - c) / (y + z) * (y + z) * z₃ 2 * (x + y) * Q +
              (a - b) * P / ((y + z) * Q) * ((y + z) * Q) * z₃ 2 * (x + y) := by ring
        _ = z₂ 2 * (x + y) * (y + z) * Q + (b - c) * z₃ 2 * (x + y) * Q +
              (a - b) * P * z₃ 2 * (x + y) := by
            rw [div_mul_cancel₀ _ hyz, div_mul_cancel₀ _ (mul_ne_zero hyz hQ)]
        _ = z₂ 2 * (x + y) * (y + z) * Q + (a - c) * (x + y) * z₃ 2 * (x + y) * (y + z) := by
            dsimp only [P, Q]; ring
        _ = (z₂ 2 + (a - c) * (x + y) / Q * z₃ 2) * ((x + y) * (y + z) * Q) := by
            have : (z₂ 2 + (a - c) * (x + y) / Q * z₃ 2) * ((x + y) * (y + z) * Q) =
                z₂ 2 * (x + y) * (y + z) * Q +
                (a - c) * (x + y) / Q * Q * z₃ 2 * (x + y) * (y + z) := by ring
            rw [this, div_mul_cancel₀ _ hQ]
  · ext i
    fin_cases i
    · simp only [gammaOnePairAdlerMap, Matrix.cons_val_zero]
      exact hyb_bos.2.2
    · simp [gammaOnePairAdlerMap]
    · suffices z₁ 2 + (a - c) / (x + (y + (c - b) / (y + z))) *
            (z₂ 2 + (b - c) / (y + z) * z₃ 2) =
          z₁ 2 + (a - b) / (x + y) * z₂ 2 +
            (b - c) / (x + (b - a) / (x + y) +
              (y + (a - b) / (x + y) + (c - a) / (y + (a - b) / (x + y) + z))) *
              (z₂ 2 + (a - c) / (y + (a - b) / (x + y) + z) * z₃ 2) by
        rw [h_sign1, h_sign2, h_sign3] at this
        simpa [gammaOnePairAdlerMap, x, y, z] using this
      rw [h1_eq, h4_eq, h3_eq, div_div_eq_mul_div, div_div_eq_mul_div, div_div_eq_mul_div]
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hxy hyz) hP) hQ)
      calc
        (z₁ 2 + (a - c) * (y + z) / P * (z₂ 2 + (b - c) / (y + z) * z₃ 2)) *
            ((x + y) * (y + z) * P * Q)
          = z₁ 2 * (x + y) * (y + z) * P * Q +
              (a - c) * (y + z) / P * P * z₂ 2 * (x + y) * (y + z) * Q +
              (a - c) * (y + z) / P * P * ((b - c) / (y + z) * (y + z)) * z₃ 2 *
                (x + y) * Q := by ring
        _ = z₁ 2 * (x + y) * (y + z) * P * Q +
              (a - c) * (y + z) * z₂ 2 * (x + y) * (y + z) * Q +
              (a - c) * (y + z) * (b - c) * z₃ 2 * (x + y) * Q := by
            rw [div_mul_cancel₀ _ hP, div_mul_cancel₀ _ hyz]
        _ = z₁ 2 * (x + y) * (y + z) * P * Q +
              (a - b) * z₂ 2 * (y + z) * P * Q +
              (b - c) * Q * z₂ 2 * (y + z) * Q +
              (b - c) * Q * ((a - c) * (x + y)) * z₃ 2 * (y + z) := by
            dsimp only [P, Q]; ring
        _ = (z₁ 2 + (a - b) / (x + y) * z₂ 2 +
              (b - c) * Q / ((x + y) * P) * (z₂ 2 + (a - c) * (x + y) / Q * z₃ 2)) *
              ((x + y) * (y + z) * P * Q) := by
            have : (z₁ 2 + (a - b) / (x + y) * z₂ 2 +
                (b - c) * Q / ((x + y) * P) * (z₂ 2 + (a - c) * (x + y) / Q * z₃ 2)) *
                ((x + y) * (y + z) * P * Q) =
                z₁ 2 * (x + y) * (y + z) * P * Q +
                (a - b) / (x + y) * (x + y) * z₂ 2 * (y + z) * P * Q +
                (b - c) * Q / ((x + y) * P) * ((x + y) * P) * z₂ 2 * (y + z) * Q +
                (b - c) * Q / ((x + y) * P) * ((x + y) * P) *
                  ((a - c) * (x + y) / Q * Q) * z₃ 2 * (y + z) := by ring
            rw [this, div_mul_cancel₀ _ hxy, div_mul_cancel₀ _ (mul_ne_zero hxy hP),
              div_mul_cancel₀ _ hQ]

/-- Proposition 4.0.1 of `arXiv:2012.15121v1`: the 6-dimensional commutative map
(Eqs. (17)–(18)) preserves `gammaOnePairAdlerDomain F`, satisfies the parametric
Yang--Baxter equation, and admits the three invariants `I_1, I_2, I_3` (Eq. (19)). -/
theorem proposition_G1 (F : Type*) [Field F] (a b : F) :
    Set.MapsTo (gammaOnePairAdlerMap (F := F) a b) (gammaOnePairAdlerDomain F)
        (gammaOnePairAdlerDomain F) ∧
      IsParametricYangBaxterOn (gammaOnePairAdlerMap (F := F)) (gammaOneAdlerYBDomain F) ∧
      IsInvariantOn (gammaOnePairAdlerMap (F := F) a b) (gammaOnePairAdlerDomain F)
        (fun p ↦ gammaOneI1 (finThreeProdEquivFinSix F p)) ∧
      IsInvariantOn (gammaOnePairAdlerMap (F := F) a b) (gammaOnePairAdlerDomain F)
        (fun p ↦ gammaOneI2 (finThreeProdEquivFinSix F p)) ∧
      IsInvariantOn (gammaOnePairAdlerMap (F := F) a b) (gammaOnePairAdlerDomain F)
        (fun p ↦ gammaOneI3 a b (finThreeProdEquivFinSix F p)) :=
  ⟨fun _ hp ↦ gammaOnePairAdlerMap_mem_domain a b hp,
   gammaOneAdlerMap_isParametricYangBaxter F,
   gammaOneI1_invariant a b,
   gammaOneI2_invariant a b,
   gammaOneI3_invariant a b⟩

end GammaOneMapAndProposition

/-! ### Remark 4.0.2: Non-invariance of `J_1, J_2, I_4` in the commutative `\Gamma(1)` map -/

section RemarkNonInvariance

/-- Commutative product `J_1 = \chi_1 \psi_1` on `F^6`. -/
def gammaOneJ1 {F : Type*} [CommRing F] (z : Fin 6 → F) : F :=
  z 1 * z 4

@[simp]
theorem gammaOneJ1_apply {F : Type*} [CommRing F] (z : Fin 6 → F) :
    gammaOneJ1 z = z 1 * z 4 := by
  rw [gammaOneJ1]

/-- Commutative product `J_2 = \chi_2 \psi_2` on `F^6`. -/
def gammaOneJ2 {F : Type*} [CommRing F] (z : Fin 6 → F) : F :=
  z 2 * z 5

@[simp]
theorem gammaOneJ2_apply {F : Type*} [CommRing F] (z : Fin 6 → F) :
    gammaOneJ2 z = z 2 * z 5 := by
  rw [gammaOneJ2]

/-- Commutative product `I_4 = J_1 J_2 = \chi_1 \psi_1 \chi_2 \psi_2` on `F^6`. -/
def gammaOneI4 {F : Type*} [CommRing F] (z : Fin 6 → F) : F :=
  gammaOneJ1 z * gammaOneJ2 z

@[simp]
theorem gammaOneI4_apply {F : Type*} [CommRing F] (z : Fin 6 → F) :
    gammaOneI4 z = gammaOneJ1 z * gammaOneJ2 z := by
  rw [gammaOneI4]

/-- Remark 4.0.2 of `arXiv:2012.15121v1`: for `a \neq b`, `J_1 = \chi_1 \psi_1` is not an
anti-invariant, `J_2 = \chi_2 \psi_2` is not an anti-invariant, and `I_4 = J_1 J_2` is not an
invariant of the commutative map (Eq. (18)). -/
theorem remark_4_3_non_invariance {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    ¬ IsAntiInvariantOn (gammaOnePairAdlerMap a b) (gammaOnePairAdlerDomain F)
        (fun p ↦ gammaOneJ1 (finThreeProdEquivFinSix F p)) ∧
      ¬ IsAntiInvariantOn (gammaOnePairAdlerMap a b) (gammaOnePairAdlerDomain F)
        (fun p ↦ gammaOneJ2 (finThreeProdEquivFinSix F p)) ∧
      ¬ IsInvariantOn (gammaOnePairAdlerMap a b) (gammaOnePairAdlerDomain F)
        (fun p ↦ gammaOneI4 (finThreeProdEquivFinSix F p)) := by
  have hab0 : a - b ≠ 0 := sub_ne_zero.mpr hab
  refine ⟨?_, ?_, ?_⟩
  · intro hJ1
    have hp : ((![1, 1, 0], ![0, 0, 0]) : (Fin 3 → F) × (Fin 3 → F)) ∈
        gammaOnePairAdlerDomain F := by
      simp
    have hval : b - a = 0 := by
      simpa using (isAntiInvariantOn_iff _ _ _).mp hJ1 (![1, 1, 0], ![0, 0, 0]) hp
    exact hab0 (by linear_combination -hval)
  · intro hJ2
    have hp : ((![1, 0, 0], ![0, 0, 1]) : (Fin 3 → F) × (Fin 3 → F)) ∈
        gammaOnePairAdlerDomain F := by
      simp
    have hval : a - b = 0 := by
      simpa using (isAntiInvariantOn_iff _ _ _).mp hJ2 (![1, 0, 0], ![0, 0, 1]) hp
    exact hab0 hval
  · intro hI4
    have hp : ((![1, 1, 0], ![0, 0, 1]) : (Fin 3 → F) × (Fin 3 → F)) ∈
        gammaOnePairAdlerDomain F := by
      simp
    have hval : b - a = 0 ∨ a - b = 0 := by
      simpa using (isInvariantOn_iff _ _ _).mp hI4 (![1, 1, 0], ![0, 0, 1]) hp
    rcases hval with h | h
    · exact hab0 (by linear_combination -h)
    · exact hab0 h

/-- Over a field of characteristic zero, `J_1 = \chi_1 \psi_1` and `J_2 = \chi_2 \psi_2` fail
to be anti-invariants of Eq. (18) for *all* parameter pairs `a, b \in F` (including
`a = b`). -/
theorem remark_4_3_anti_invariance_all_params {F : Type*} [Field F] [CharZero F] (a b : F) :
    ¬ IsAntiInvariantOn (gammaOnePairAdlerMap a b) (gammaOnePairAdlerDomain F)
        (fun p ↦ gammaOneJ1 (finThreeProdEquivFinSix F p)) ∧
      ¬ IsAntiInvariantOn (gammaOnePairAdlerMap a b) (gammaOnePairAdlerDomain F)
        (fun p ↦ gammaOneJ2 (finThreeProdEquivFinSix F p)) := by
  refine ⟨?_, ?_⟩
  · intro hJ1
    let p₁ : (Fin 3 → F) × (Fin 3 → F) := (![1, 1, 0], ![0, (a - b) / 2 + 1, 0])
    have hp₁ : p₁ ∈ gammaOnePairAdlerDomain F := by
      simp [p₁]
    have hval := (isAntiInvariantOn_iff _ _ _).mp hJ1 p₁ hp₁
    have hval' : ((a - b) / 2 + 1 - (a - b)) * 1 = -((a - b) / 2 + 1) := by
      simpa [p₁] using hval
    have htwo : (2 : F) = 0 := by linear_combination hval'
    exact two_ne_zero htwo
  · intro hJ2
    let p₂ : (Fin 3 → F) × (Fin 3 → F) := (![1, 0, 1 - (a - b) / 2], ![0, 0, 1])
    have hp₂ : p₂ ∈ gammaOnePairAdlerDomain F := by
      simp [p₂]
    have hval := (isAntiInvariantOn_iff _ _ _).mp hJ2 p₂ hp₂
    have hval' : 1 * (1 - (a - b) / 2 + (a - b)) = -(1 - (a - b) / 2) := by
      simpa [p₂] using hval
    have htwo : (2 : F) = 0 := by linear_combination hval'
    exact two_ne_zero htwo

end RemarkNonInvariance

/-! ### Remark 4.0.4: Exact discrete orbit solution via Casimir-constant fiber matrices -/

section DiscreteOrbitSolution

/-- Constant `2 \times 2` companion matrix `A_1(\alpha)` governing the `(\chi_1, \psi_1)` fiber
along an orbit with `\alpha = (a - b) / (x + y)`. -/
def gammaOneFiberMatrix1 {F : Type*} [CommRing F] (α : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -α
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 0

@[simp]
theorem gammaOneFiberMatrix1_00 {F : Type*} [CommRing F] (α : F) :
    gammaOneFiberMatrix1 α 0 0 = -α := by
  rw [gammaOneFiberMatrix1]; rfl

@[simp]
theorem gammaOneFiberMatrix1_01 {F : Type*} [CommRing F] (α : F) :
    gammaOneFiberMatrix1 α 0 1 = 1 := by
  rw [gammaOneFiberMatrix1]; rfl

@[simp]
theorem gammaOneFiberMatrix1_10 {F : Type*} [CommRing F] (α : F) :
    gammaOneFiberMatrix1 α 1 0 = 1 := by
  rw [gammaOneFiberMatrix1]; rfl

@[simp]
theorem gammaOneFiberMatrix1_11 {F : Type*} [CommRing F] (α : F) :
    gammaOneFiberMatrix1 α 1 1 = 0 := by
  rw [gammaOneFiberMatrix1]; rfl

/-- Constant `2 \times 2` companion matrix `A_2(\alpha)` governing the `(\chi_2, \psi_2)` fiber
along an orbit with `\alpha = (a - b) / (x + y)`. -/
def gammaOneFiberMatrix2 {F : Type*} [CommRing F] (α : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => α

@[simp]
theorem gammaOneFiberMatrix2_00 {F : Type*} [CommRing F] (α : F) :
    gammaOneFiberMatrix2 α 0 0 = 0 := by
  rw [gammaOneFiberMatrix2]; rfl

@[simp]
theorem gammaOneFiberMatrix2_01 {F : Type*} [CommRing F] (α : F) :
    gammaOneFiberMatrix2 α 0 1 = 1 := by
  rw [gammaOneFiberMatrix2]; rfl

@[simp]
theorem gammaOneFiberMatrix2_10 {F : Type*} [CommRing F] (α : F) :
    gammaOneFiberMatrix2 α 1 0 = 1 := by
  rw [gammaOneFiberMatrix2]; rfl

@[simp]
theorem gammaOneFiberMatrix2_11 {F : Type*} [CommRing F] (α : F) :
    gammaOneFiberMatrix2 α 1 1 = α := by
  rw [gammaOneFiberMatrix2]; rfl

/-- Cayley--Hamilton identity `A_1(\alpha)^2 + \alpha A_1(\alpha) = I_2` for the first fiber
matrix. -/
theorem gammaOneFiberMatrix1_sq_add {F : Type*} [CommRing F] (α : F) :
    gammaOneFiberMatrix1 α ^ 2 + α • gammaOneFiberMatrix1 α = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Second-order constant-coefficient linear recurrence
`A_1(\alpha)^{k+2} = -\alpha A_1(\alpha)^{k+1} + A_1(\alpha)^k`. -/
theorem gammaOneFiberMatrix1_pow_add_two {F : Type*} [CommRing F] (α : F) (k : ℕ) :
    gammaOneFiberMatrix1 α ^ (k + 2) =
      -(α • gammaOneFiberMatrix1 α ^ (k + 1)) + gammaOneFiberMatrix1 α ^ k := by
  have h : gammaOneFiberMatrix1 α ^ 2 = -(α • gammaOneFiberMatrix1 α) + 1 :=
    eq_neg_add_of_add_eq ((add_comm _ _).trans (gammaOneFiberMatrix1_sq_add α))
  calc gammaOneFiberMatrix1 α ^ (k + 2)
      = gammaOneFiberMatrix1 α ^ k * gammaOneFiberMatrix1 α ^ 2 := pow_add _ k 2
    _ = gammaOneFiberMatrix1 α ^ k * (-(α • gammaOneFiberMatrix1 α) + 1) := by rw [h]
    _ = -(α • (gammaOneFiberMatrix1 α ^ k * gammaOneFiberMatrix1 α)) +
          gammaOneFiberMatrix1 α ^ k := by
        simp [mul_add, mul_neg, Algebra.mul_smul_comm]
    _ = -(α • gammaOneFiberMatrix1 α ^ (k + 1)) + gammaOneFiberMatrix1 α ^ k := by
        rw [← pow_succ]

/-- Cayley--Hamilton identity `A_2(\alpha)^2 - \alpha A_2(\alpha) = I_2` for the second fiber
matrix. -/
theorem gammaOneFiberMatrix2_sq_sub {F : Type*} [CommRing F] (α : F) :
    gammaOneFiberMatrix2 α ^ 2 - α • gammaOneFiberMatrix2 α = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Second-order constant-coefficient linear recurrence
`A_2(\alpha)^{k+2} = \alpha A_2(\alpha)^{k+1} + A_2(\alpha)^k`. -/
theorem gammaOneFiberMatrix2_pow_add_two {F : Type*} [CommRing F] (α : F) (k : ℕ) :
    gammaOneFiberMatrix2 α ^ (k + 2) =
      α • gammaOneFiberMatrix2 α ^ (k + 1) + gammaOneFiberMatrix2 α ^ k := by
  have h : gammaOneFiberMatrix2 α ^ 2 = α • gammaOneFiberMatrix2 α + 1 :=
    sub_eq_iff_eq_add'.mp (gammaOneFiberMatrix2_sq_sub α)
  calc gammaOneFiberMatrix2 α ^ (k + 2)
      = gammaOneFiberMatrix2 α ^ k * gammaOneFiberMatrix2 α ^ 2 := pow_add _ k 2
    _ = gammaOneFiberMatrix2 α ^ k * (α • gammaOneFiberMatrix2 α + 1) := by rw [h]
    _ = α • (gammaOneFiberMatrix2 α ^ k * gammaOneFiberMatrix2 α) +
          gammaOneFiberMatrix2 α ^ k := by
        simp [mul_add, Algebra.mul_smul_comm]
    _ = α • gammaOneFiberMatrix2 α ^ (k + 1) + gammaOneFiberMatrix2 α ^ k := by
        rw [← pow_succ]

/-- Remark 4.0.4 of `arXiv:2012.15121v1`: for any `z \in F^6` (`x + y \neq 0`), the `k`-th
iterate `S_{a,b}^k(z)` decomposes into the `k`-th iterate of the 2-periodic classical Adler map
on `(x, y)` and constant `2 \times 2` matrix powers `A_1(\alpha)^k`, `A_2(\alpha)^k` on
`(\chi_1, \psi_1)` and `(\chi_2, \psi_2)`. -/
theorem gammaOneAdlerMap_iterate {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) (k : ℕ) :
    let α := (a - b) / (z 0 + z 3)
    let b_k := (classicalAdlerMap a b)^[k] (z 0, z 3)
    let f1_k := (gammaOneFiberMatrix1 α ^ k) *ᵥ ![z 1, z 4]
    let f2_k := (gammaOneFiberMatrix2 α ^ k) *ᵥ ![z 2, z 5]
    ((gammaOneAdlerMap a b)^[k] z) = ![b_k.1, f1_k 0, f2_k 0, b_k.2, f1_k 1, f2_k 1] := by
  dsimp only
  set α := (a - b) / (z 0 + z 3)
  have hsum : ∀ m : ℕ, ((classicalAdlerMap a b)^[m] (z 0, z 3)).1 +
      ((classicalAdlerMap a b)^[m] (z 0, z 3)).2 = z 0 + z 3 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply', classicalAdlerMap_sum, ihm]
  induction k with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pow_succ',
      ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    have hk := hsum k
    ext i
    fin_cases i <;>
      simp [gammaOneAdlerMap_zero, gammaOneAdlerMap_one, gammaOneAdlerMap_two,
        gammaOneAdlerMap_three, gammaOneAdlerMap_four, gammaOneAdlerMap_five,
        classicalAdlerMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hk, α] <;>
      ring

/-- Explicit 2-periodic bosonic plus fiber-matrix orbit solution of `S_{a,b}^k(z)` on
`z 0 + z 3 \neq 0`, combining `gammaOneAdlerMap_iterate` with `classicalAdlerMap_iterate`. -/
theorem gammaOneAdlerMap_iterate_explicit {F : Type*} [Field F] {a b : F} {z : Fin 6 → F}
    (hz : z 0 + z 3 ≠ 0) (k : ℕ) :
    let α := (a - b) / (z 0 + z 3)
    let b_k := if Even k then (z 0, z 3) else classicalAdlerMap a b (z 0, z 3)
    let f1_k := (gammaOneFiberMatrix1 α ^ k) *ᵥ ![z 1, z 4]
    let f2_k := (gammaOneFiberMatrix2 α ^ k) *ᵥ ![z 2, z 5]
    ((gammaOneAdlerMap a b)^[k] z) = ![b_k.1, f1_k 0, f2_k 0, b_k.2, f1_k 1, f2_k 1] := by
  have h := gammaOneAdlerMap_iterate a b z k
  rwa [classicalAdlerMap_iterate hz k] at h

end DiscreteOrbitSolution

end Papers.arxiv_2012_15121
