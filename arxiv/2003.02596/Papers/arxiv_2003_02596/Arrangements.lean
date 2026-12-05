module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kabat, Beata Strycharz-Szemberg,
   "Diminished Fermat-type arrangements and unexpected curves", arXiv:2003.02596v1,
   https://arxiv.org/abs/2003.02596v1, DOI: https://doi.org/10.5802/crmath.77. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.UnexpectedHypersurface.Basic
public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolynomial
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.FinCases

/-!
# Diminished Fermat-Type Arrangements, Singular Loci, and Dual Polynomials

Line arrangements, coordinate points, Fermat grids, diminished Fermat-type point sets, and the
generating and dual curve polynomials for Kabat and Strycharz-Szemberg's paper
*Diminished Fermat-type arrangements and unexpected curves* (`arXiv:2003.02596v1`, 2020-03-05;
published in *Comptes Rendus. Mathématique*, DOI `10.5802/crmath.77`, 2020-09-14).

## Main declarations

- `coordPoints`, `fermatCubic`, `hessianCubic`, `hessianDet_fermatCubic`, `inflectionPoint`,
  `range_inflectionPoint_eq_idealZeroLocus`, `tangentLine`, `prod_tangentLineForm`, `L3`.
- `fermatArrLines`, `fermatSingularPoints`, `fermatSingularPoints_eq`, `fermatSingularPoints_one`.
- `fermatGrid`, `diminishedGrid`, `diminishedPoints`, `diminishedGrid_ncard`,
  `diminishedPoints_ncard`, `yGenPoly`, `zGenPoly`, `dualGenPoly`, `unexpectedCurvePoly`,
  `bmssDualPoly`, `eval_unexpectedCurvePoly_eq_eval_bmssDualPoly`.

## Source correspondence

- `fermatCubic`, `hessianCubic`, `hessianDet_fermatCubic`, `inflectionPoint`, `tangentLine`,
  `prod_tangentLineForm`, `L3`, `coordPoints`: Section 2 (Eq. (1)).
- `diminishedPoints`: Section 2 (Eq. (2)).
- `fermatPoly`, `fermatSingularPoints_eq`, `fermatGrid`, `diminishedGrid`: Section 3.
- `yGenPoly`, `zGenPoly`, `dualGenPoly`, `bmssDualPoly`: Sections 2–3.1.

## Formalization notes

- Section 3 (`Diminished_Fermat.tex:321-323`) states `S_m = W_m ∪ X` without `2 ≤ m`; at `m = 1`,
  `fermatSingularPoints_one` shows `S₁ = W₁` and omits `X₁, X₂, X₃`.

All definitions and theorems are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2003_02596

open MvPolynomial
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Canonical roots of unity and coordinate points -/

/-- Canonical primitive `m`-th root of unity `exp (2 * π * I / m)` in `ℂ`. -/
noncomputable def zetaM (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

/-- Definitional equation for `zetaM`. -/
theorem zetaM_def (m : ℕ) : zetaM m = Complex.exp (2 * Real.pi * Complex.I / m) := by rfl

/-- For every `m ≠ 0`, `zetaM m` is a primitive `m`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zetaM {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (zetaM m) m := by
  rw [zetaM_def]; exact Complex.isPrimitiveRoot_exp m hm

/-- Squaring `zetaM (2 * m)` recovers `zetaM m`. -/
theorem zetaM_two_mul_sq (m : ℕ) : zetaM (2 * m) ^ 2 = zetaM m := by
  rw [zetaM_def, zetaM_def, ← Complex.exp_nat_mul]; congr 1
  by_cases hm : m = 0
  · subst hm; simp
  · push_cast; field_simp

/-- Raising `zetaM (2 * m)` to the `m`-th power yields `-1` for `m ≠ 0`. -/
theorem zetaM_two_mul_pow {m : ℕ} (hm : m ≠ 0) : zetaM (2 * m) ^ m = -1 :=
  ((isPrimitiveRoot_zetaM (mul_ne_zero (by decide) hm)).pow
    (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hm)) (mul_comm 2 m)).eq_neg_one_of_two_right

/-- Canonical primitive `6`-th root of unity `τ = exp (2 * π * I / 6)` in `ℂ`. -/
noncomputable def tau6 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)

/-- Definitional equation for `tau6`. -/
theorem tau6_def : tau6 = Complex.exp (2 * Real.pi * Complex.I / 6) := by rfl

/-- `tau6` coincides with `zetaM 6`. -/
theorem tau6_eq_zetaM : tau6 = zetaM 6 := by rw [tau6_def, zetaM_def]; norm_num

/-- `tau6` is a primitive `6`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_tau6 : IsPrimitiveRoot tau6 6 := by
  rw [tau6_eq_zetaM]; exact isPrimitiveRoot_zetaM (by decide)

/-- `tau6 ^ 3 = -1`. -/
theorem tau6_pow_three : tau6 ^ 3 = -1 := by
  rw [tau6_eq_zetaM]; exact zetaM_two_mul_pow (by decide)

/-- Canonical primitive `3`-rd root of unity `ε = τ ^ 2` in `ℂ`. -/
noncomputable def eps3 : ℂ := tau6 ^ 2

/-- Definitional equation for `eps3`. -/
theorem eps3_def : eps3 = tau6 ^ 2 := by rfl

/-- `eps3` coincides with `zetaM 3`. -/
theorem eps3_eq_zetaM : eps3 = zetaM 3 := by
  rw [eps3_def, tau6_eq_zetaM]; simpa using zetaM_two_mul_sq 3

/-- `eps3` is a primitive `3`-rd root of unity in `ℂ`. -/
theorem isPrimitiveRoot_eps3 : IsPrimitiveRoot eps3 3 := by
  rw [eps3_def]; exact isPrimitiveRoot_tau6.pow (by decide) (rfl : 6 = 2 * 3)

private lemma vec_X1_ne_zero : (![(1 : ℂ), 0, 0] : Fin 3 → ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 0)
private lemma vec_X2_ne_zero : (![(0 : ℂ), 1, 0] : Fin 3 → ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 1)
private lemma vec_X3_ne_zero : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 2)

/-- First coordinate point `X₁ = (1 : 0 : 0)` in `ℙ²(ℂ)`. -/
noncomputable def X1 : ℙ ℂ (Fin 3 → ℂ) := Projectivization.mk ℂ ![1, 0, 0] vec_X1_ne_zero

/-- Second coordinate point `X₂ = (0 : 1 : 0)` in `ℙ²(ℂ)`. -/
noncomputable def X2 : ℙ ℂ (Fin 3 → ℂ) := Projectivization.mk ℂ ![0, 1, 0] vec_X2_ne_zero

/-- Third coordinate point `X₃ = (0 : 0 : 1)` in `ℙ²(ℂ)`. -/
noncomputable def X3 : ℙ ℂ (Fin 3 → ℂ) := Projectivization.mk ℂ ![0, 0, 1] vec_X3_ne_zero

/-- Definitional equation for `X1`. -/
theorem X1_def (h : (![(1 : ℂ), 0, 0] : Fin 3 → ℂ) ≠ 0) :
    X1 = Projectivization.mk ℂ ![1, 0, 0] h := by rfl

/-- Definitional equation for `X2`. -/
theorem X2_def (h : (![(0 : ℂ), 1, 0] : Fin 3 → ℂ) ≠ 0) :
    X2 = Projectivization.mk ℂ ![0, 1, 0] h := by rfl

/-- Definitional equation for `X3`. -/
theorem X3_def (h : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) ≠ 0) :
    X3 = Projectivization.mk ℂ ![0, 0, 1] h := by rfl

private lemma rep_eq_coord_iff {P : ℙ ℂ (Fin 3 → ℂ)} {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (i j k : Fin 3) (hvi : v i = 1) (hvj : v j = 0) (hvk : v k = 0)
    (hjk : ∀ x : Fin 3, x = i ∨ x = j ∨ x = k) :
    P = Projectivization.mk ℂ v hv ↔ P.rep j = 0 ∧ P.rep k = 0 := by
  constructor
  · rintro rfl; obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
    rw [← hc]; simp [hvj, hvk]
  · rintro ⟨hj, hk⟩
    have hi : P.rep i ≠ 0 := fun hi ↦ P.rep_ne_zero (funext fun x ↦ by
      rcases hjk x with rfl | rfl | rfl <;> assumption)
    rw [← P.mk_rep, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (P.rep i) hi, funext fun x ↦ ?_⟩
    rcases hjk x with rfl | rfl | rfl <;> simp [Units.smul_def, hvi, hvj, hvk, hj, hk]

private lemma rep_eq_X1_iff {P : ℙ ℂ (Fin 3 → ℂ)} : P = X1 ↔ P.rep 1 = 0 ∧ P.rep 2 = 0 :=
  rep_eq_coord_iff vec_X1_ne_zero 0 1 2 rfl rfl rfl fun x ↦ by fin_cases x <;> tauto

private lemma rep_eq_X2_iff {P : ℙ ℂ (Fin 3 → ℂ)} : P = X2 ↔ P.rep 0 = 0 ∧ P.rep 2 = 0 :=
  rep_eq_coord_iff vec_X2_ne_zero 1 0 2 rfl rfl rfl fun x ↦ by fin_cases x <;> tauto

private lemma rep_eq_X3_iff {P : ℙ ℂ (Fin 3 → ℂ)} : P = X3 ↔ P.rep 0 = 0 ∧ P.rep 1 = 0 :=
  rep_eq_coord_iff vec_X3_ne_zero 2 0 1 rfl rfl rfl fun x ↦ by fin_cases x <;> tauto

/-- `X1 ≠ X2`. -/
theorem X1_ne_X2 : X1 ≠ X2 := fun h ↦ X1.rep_ne_zero (funext fun i ↦ by
  fin_cases i <;> simp [(rep_eq_X2_iff.mp h).1, rep_eq_X1_iff.mp rfl])

/-- `X1 ≠ X3`. -/
theorem X1_ne_X3 : X1 ≠ X3 := fun h ↦ X1.rep_ne_zero (funext fun i ↦ by
  fin_cases i <;> simp [(rep_eq_X3_iff.mp h).1, rep_eq_X1_iff.mp rfl])

/-- `X2 ≠ X3`. -/
theorem X2_ne_X3 : X2 ≠ X3 := fun h ↦ X2.rep_ne_zero (funext fun i ↦ by
  fin_cases i <;> simp [(rep_eq_X3_iff.mp h).2, rep_eq_X2_iff.mp rfl])

/-- The set `X = {X₁, X₂, X₃}` of the three coordinate points in `ℙ²(ℂ)`. -/
noncomputable def coordPoints : Set (ℙ ℂ (Fin 3 → ℂ)) := {X1, X2, X3}

/-- Definitional equation for `coordPoints`. -/
theorem coordPoints_def : coordPoints = {X1, X2, X3} := by rfl

/-- Characterization of membership in `coordPoints`. -/
@[simp] theorem mem_coordPoints_iff {P : ℙ ℂ (Fin 3 → ℂ)} :
    P ∈ coordPoints ↔ P = X1 ∨ P = X2 ∨ P = X3 := by simp [coordPoints_def]

/-- `X1 ∈ coordPoints`. -/
theorem X1_mem_coordPoints : X1 ∈ coordPoints := by simp

/-- `X2 ∈ coordPoints`. -/
theorem X2_mem_coordPoints : X2 ∈ coordPoints := by simp

/-- `X3 ∈ coordPoints`. -/
theorem X3_mem_coordPoints : X3 ∈ coordPoints := by simp

/-- `coordPoints` is finite. -/
theorem coordPoints_finite : coordPoints.Finite := by rw [coordPoints_def]; exact Set.toFinite _

/-- `coordPoints` has cardinality `3`. -/
theorem coordPoints_ncard : coordPoints.ncard = 3 := by
  rw [coordPoints_def, Set.ncard_insert_of_notMem (by simp [X1_ne_X2, X1_ne_X3]),
    Set.ncard_insert_of_notMem (by simp [X2_ne_X3]), Set.ncard_singleton]

private lemma eval_eq_zero_of_mem_span {K : Type*} [Field K] {S : Set (MvPolynomial (Fin 3) K)}
    {v : Fin 3 → K} (hS : ∀ G ∈ S, eval v G = 0) {F : MvPolynomial (Fin 3) K}
    (hF : F ∈ Ideal.span S) : eval v F = 0 :=
  Submodule.span_induction hS (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun _ _ _ h ↦ by simp [smul_eq_mul, h]) hF

/-- `coordPoints` is the projective zero locus of `(X₀ X₁, X₀ X₂, X₁ X₂)`. -/
theorem coordPoints_eq_idealZeroLocus :
    coordPoints = Projectivization.idealZeroLocus
      (Ideal.span ({X 0 * X 1, X 0 * X 2, X 1 * X 2} : Set (MvPolynomial (Fin 3) ℂ))) := by
  have hI : (Ideal.span ({X 0 * X 1, X 0 * X 2, X 1 * X 2} :
      Set (MvPolynomial (Fin 3) ℂ))).IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) :=
    Ideal.homogeneous_span _ _ fun p hp ↦ by
      rcases hp with rfl | rfl | rfl
      all_goals exact ⟨2, (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)⟩
  ext P; rw [mem_coordPoints_iff, Projectivization.mem_idealZeroLocus_iff_eval_rep hI]
  refine ⟨fun hP F hF ↦ eval_eq_zero_of_mem_span (fun G hG ↦ ?_) hF, fun h ↦ ?_⟩
  · rcases hG with rfl | rfl | rfl <;> rcases hP with rfl | rfl | rfl <;>
      simp [(rep_eq_X1_iff.mp rfl), (rep_eq_X2_iff.mp rfl), (rep_eq_X3_iff.mp rfl)]
  · have hmul : ∀ i j : Fin 3, X i * X j ∈ ({X 0 * X 1, X 0 * X 2, X 1 * X 2} :
        Set (MvPolynomial (Fin 3) ℂ)) → P.rep i = 0 ∨ P.rep j = 0 := fun i j hij ↦ by
      have := h _ (Ideal.subset_span hij); rwa [map_mul, eval_X, eval_X, mul_eq_zero] at this
    have h01 := hmul 0 1 (by simp); have h02 := hmul 0 2 (by simp)
    have h12 := hmul 1 2 (by simp); rw [rep_eq_X1_iff, rep_eq_X2_iff, rep_eq_X3_iff]; tauto

/-! ### 2. Fermat cubic, Hessian, inflection points, tangent lines, and `L3` -/

/-- The Fermat cubic polynomial `X₀³ + X₁³ + X₂³` in `ℂ[X₀, X₁, X₂]`. -/
noncomputable def fermatCubic : MvPolynomial (Fin 3) ℂ := X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3

/-- Definitional equation for `fermatCubic`. -/
theorem fermatCubic_def : fermatCubic = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 := by rfl

/-- `fermatCubic` is homogeneous of degree `3`. -/
theorem fermatCubic_isHomogeneous : fermatCubic.IsHomogeneous 3 :=
  (((isHomogeneous_X ℂ 0).pow 3).add ((isHomogeneous_X ℂ 1).pow 3)).add
    ((isHomogeneous_X ℂ 2).pow 3)

/-- The Hessian cubic polynomial `X₀ X₁ X₂` in `ℂ[X₀, X₁, X₂]`. -/
noncomputable def hessianCubic : MvPolynomial (Fin 3) ℂ := X 0 * X 1 * X 2

/-- Definitional equation for `hessianCubic`. -/
theorem hessianCubic_def : hessianCubic = X 0 * X 1 * X 2 := by rfl

/-- `hessianCubic` is homogeneous of degree `3`. -/
theorem hessianCubic_isHomogeneous : hessianCubic.IsHomogeneous 3 := by
  simpa [hessianCubic_def] using
    ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 2)

private lemma pderiv_fermatCubic (j : Fin 3) : pderiv j fermatCubic = 3 * X j ^ 2 := by
  rw [fermatCubic_def]; fin_cases j <;> simp [pderiv_X, Fin.ext_iff]

private lemma pderiv_pderiv_fermatCubic (i j : Fin 3) :
    pderiv i (pderiv j fermatCubic) = if i = j then 6 * X i else 0 := by
  have h3 : (3 : MvPolynomial (Fin 3) ℂ) = C 3 := rfl
  rw [pderiv_fermatCubic j, h3, pderiv_C_mul, pderiv_pow, pderiv_X, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; rw [← h3]; simp only [↓reduceIte, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  · simp [hij, Ne.symm hij]

/-- The Hessian determinant of `fermatCubic` equals `216 * X₀ X₁ X₂`. -/
theorem hessianDet_fermatCubic :
    (MvPolynomial.hessianMatrix fermatCubic).det = 216 * hessianCubic := by
  rw [Matrix.det_fin_three, hessianCubic_def]
  simp only [MvPolynomial.hessianMatrix_apply, pderiv_pderiv_fermatCubic, Fin.reduceEq,
    ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero]; ring

/-- Representative vectors for the `9` inflection points `A₁, ..., A₉` of `fermatCubic`. -/
noncomputable def inflectionPointVec (ε : ℂ) (k : Fin 9) : Fin 3 → ℂ :=
  ![![1, -1, 0], ![1, -ε, 0], ![1, -(ε ^ 2), 0],
    ![1, 0, -1], ![1, 0, -ε], ![1, 0, -(ε ^ 2)],
    ![0, 1, -1], ![0, 1, -ε], ![0, 1, -(ε ^ 2)]] k

/-- Definitional equation for `inflectionPointVec`. -/
theorem inflectionPointVec_def (ε : ℂ) : inflectionPointVec ε =
    ![![1, -1, 0], ![1, -ε, 0], ![1, -(ε ^ 2), 0],
      ![1, 0, -1], ![1, 0, -ε], ![1, 0, -(ε ^ 2)],
      ![0, 1, -1], ![0, 1, -ε], ![0, 1, -(ε ^ 2)]] := by rfl

/-- Every `inflectionPointVec ε k` is nonzero. -/
theorem inflectionPointVec_ne_zero (ε : ℂ) (k : Fin 9) : inflectionPointVec ε k ≠ 0 := by
  fin_cases k <;> intro h <;> first
    | exact one_ne_zero (congrFun h 0) | exact one_ne_zero (congrFun h 1)

/-- The `9` inflection points `A₁, ..., A₉` of the Fermat cubic in `ℙ²(ℂ)`. -/
noncomputable def inflectionPoint (ε : ℂ) (k : Fin 9) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (inflectionPointVec ε k) (inflectionPointVec_ne_zero ε k)

/-- Definitional equation for `inflectionPoint`. -/
theorem inflectionPoint_def (ε : ℂ) (k : Fin 9) : inflectionPoint ε k =
    Projectivization.mk ℂ (inflectionPointVec ε k) (inflectionPointVec_ne_zero ε k) := by rfl

/-- For any primitive `3`-rd root of unity `ε`, the set of the `9` inflection points equals the
common zero locus of `fermatCubic` and `hessianCubic`. -/
theorem range_inflectionPoint_eq_idealZeroLocus {ε : ℂ} (hε : IsPrimitiveRoot ε 3) :
    Set.range (inflectionPoint ε) =
      Projectivization.idealZeroLocus (Ideal.span {fermatCubic, hessianCubic}) := by
  have hI : (Ideal.span ({fermatCubic, hessianCubic} :
      Set (MvPolynomial (Fin 3) ℂ))).IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) :=
    Ideal.homogeneous_span _ _ fun p hp ↦ by
      rcases hp with rfl | rfl
      exacts [⟨3, fermatCubic_isHomogeneous⟩, ⟨3, hessianCubic_isHomogeneous⟩]
  have hε3 : ε ^ 3 = 1 := hε.pow_eq_one
  have hε6 : ε ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, hε3, one_pow]
  ext P; rw [Set.mem_range, Projectivization.mem_idealZeroLocus_iff_eval_rep hI]
  constructor
  · rintro ⟨k, rfl⟩ F hF
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
      (inflectionPointVec ε k) (inflectionPointVec_ne_zero ε k)
    refine eval_eq_zero_of_mem_span (fun G hG ↦ ?_) hF
    rw [inflectionPoint_def, ← hc, Units.smul_def]
    rcases hG with rfl | rfl
    · rw [fermatCubic_isHomogeneous.eval_smul, fermatCubic_def]
      fin_cases k <;> dsimp [inflectionPointVec] <;> simp <;> ring_nf <;> simp [hε3, hε6]
    · rw [hessianCubic_isHomogeneous.eval_smul, hessianCubic_def]
      fin_cases k <;> dsimp [inflectionPointVec] <;> simp
  · intro h
    have hF : P.rep 0 ^ 3 + P.rep 1 ^ 3 + P.rep 2 ^ 3 = 0 := by
      simpa [fermatCubic_def] using h fermatCubic (Ideal.subset_span (by simp))
    have hH : P.rep 0 * P.rep 1 * P.rep 2 = 0 := by
      simpa [hessianCubic_def] using h hessianCubic (Ideal.subset_span (by simp))
    have hpow : ∀ x y : ℂ, x ≠ 0 → x ^ 3 + y ^ 3 = 0 → ∃ j < 3, y = -(ε ^ j) * x :=
      fun x y hx hxy ↦ by
        have hdiv : (-y / x) ^ 3 = 1 := by
          rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 hx)]; linear_combination -hxy
        obtain ⟨j, hj, hjeq⟩ := hε.eq_pow_of_pow_eq_one (k := 3) hdiv
        have hmul := congrArg (· * x) hjeq; rw [div_mul_cancel₀ _ hx] at hmul
        exact ⟨j, hj, by linear_combination hmul⟩
    have hfinish : ∀ (k : Fin 9) {c : ℂ}, c ≠ 0 →
        (∀ i : Fin 3, c * inflectionPointVec ε k i = P.rep i) →
        ∃ k', inflectionPoint ε k' = P := fun k {c} hc hcv ↦ ⟨k, by
      rw [← P.mk_rep, inflectionPoint_def, Projectivization.mk_eq_mk_iff]
      exact ⟨(Units.mk0 c hc)⁻¹, funext fun i ↦ by
        simp [← hcv i, Units.smul_def, smul_eq_mul, hc]⟩⟩
    have hzero2 : ∀ a b c : ℂ, a = 0 → b = 0 → a ^ 3 + b ^ 3 + c ^ 3 = 0 → c = 0 :=
      fun a b c ha hb h ↦ eq_zero_of_pow_eq_zero (n := 3) (by rw [ha, hb] at h; simpa using h)
    rcases (mul_eq_zero.mp hH).elim (fun h01 ↦ (mul_eq_zero.mp h01).elim Or.inl
        (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr) with h0 | h1 | h2
    · have hy : P.rep 1 ≠ 0 := fun h1 ↦ P.rep_ne_zero (funext fun i ↦ by
        have h2 : P.rep 2 = 0 := hzero2 _ _ _ h0 h1 hF; fin_cases i <;> assumption)
      obtain ⟨j, _, hj⟩ := hpow (P.rep 1) (P.rep 2) hy (by simpa [h0] using hF)
      interval_cases j <;> [refine hfinish 6 hy ?_; refine hfinish 7 hy ?_;
        refine hfinish 8 hy ?_] <;> intro i <;> fin_cases i <;>
        simp [inflectionPointVec, h0, hj] <;> ring
    · have hx : P.rep 0 ≠ 0 := fun h0 ↦ P.rep_ne_zero (funext fun i ↦ by
        have h2 : P.rep 2 = 0 := hzero2 _ _ _ h0 h1 hF; fin_cases i <;> assumption)
      obtain ⟨j, _, hj⟩ := hpow (P.rep 0) (P.rep 2) hx (by simpa [h1] using hF)
      interval_cases j <;> [refine hfinish 3 hx ?_; refine hfinish 4 hx ?_;
        refine hfinish 5 hx ?_] <;> intro i <;> fin_cases i <;>
        simp [inflectionPointVec, h1, hj] <;> ring
    · have hx : P.rep 0 ≠ 0 := fun h0 ↦ P.rep_ne_zero (funext fun i ↦ by
        have h1 : P.rep 1 = 0 := hzero2 _ _ _ h0 h2 (by linear_combination hF)
        fin_cases i <;> assumption)
      obtain ⟨j, _, hj⟩ := hpow (P.rep 0) (P.rep 1) hx (by simpa [h2] using hF)
      interval_cases j <;> [refine hfinish 0 hx ?_; refine hfinish 1 hx ?_;
        refine hfinish 2 hx ?_] <;> intro i <;> fin_cases i <;>
        simp [inflectionPointVec, h2, hj] <;> ring

/-- The `9` linear forms defining the tangent lines `ℓ₁, ..., ℓ₉` to `fermatCubic` at
`A₁, ..., A₉`. -/
noncomputable def tangentLineForm (ε : ℂ) (k : Fin 9) : MvPolynomial (Fin 3) ℂ :=
  ![X 0 + X 1, X 0 + C (ε ^ 2) * X 1, X 0 + C ε * X 1,
    X 0 + X 2, X 0 + C (ε ^ 2) * X 2, X 0 + C ε * X 2,
    X 1 + X 2, X 1 + C (ε ^ 2) * X 2, X 1 + C ε * X 2] k

/-- Definitional equation for `tangentLineForm`. -/
theorem tangentLineForm_def (ε : ℂ) : tangentLineForm ε =
    ![X 0 + X 1, X 0 + C (ε ^ 2) * X 1, X 0 + C ε * X 1,
      X 0 + X 2, X 0 + C (ε ^ 2) * X 2, X 0 + C ε * X 2,
      X 1 + X 2, X 1 + C (ε ^ 2) * X 2, X 1 + C ε * X 2] := by rfl

/-- Every `tangentLineForm ε k` is homogeneous of degree `1`. -/
theorem tangentLineForm_isHomogeneous (ε : ℂ) (k : Fin 9) :
    (tangentLineForm ε k).IsHomogeneous 1 := by
  fin_cases k <;> dsimp [tangentLineForm] <;> first
    | exact (isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)
    | exact (isHomogeneous_X ℂ _).add ((isHomogeneous_X ℂ _).C_mul _)

/-- The `ℂ`-linear functional `(Fin 3 → ℂ) →ₗ[ℂ] ℂ` extracted from the degree-`1` coefficients
of a polynomial `L : MvPolynomial (Fin 3) ℂ`. -/
noncomputable def linearFormMap (L : MvPolynomial (Fin 3) ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i : Fin 3, L.coeff (Finsupp.single i 1) * v i
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Definitional evaluation formula for `linearFormMap`. -/
@[simp] theorem linearFormMap_apply (L : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    linearFormMap L v = ∑ i : Fin 3, L.coeff (Finsupp.single i 1) * v i := by rfl

private lemma isHomogeneous_one_eq_sum (L : MvPolynomial (Fin 3) ℂ) (hL : L.IsHomogeneous 1) :
    L = ∑ i : Fin 3, C (L.coeff (Finsupp.single i 1)) * X i := by
  ext s; rw [coeff_sum]; simp_rw [coeff_C_mul, coeff_X]
  by_cases hs : s.degree = 1
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hs0
    have hi₀_pos : 1 ≤ s i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
    have hsum : s 0 + s 1 + s 2 = 1 := by
      have h := (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        simpa using hi).symm.trans hs
      simpa [Fin.sum_univ_three, add_assoc] using h
    have hsupp : s = Finsupp.single i₀ 1 := by
      ext j; rw [Finsupp.single_apply]
      rcases (by fin_cases i₀ <;> simp : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        simp <;> omega
    rw [hsupp, Fin.sum_univ_three]
    fin_cases i₀ <;> simp [Finsupp.single_left_inj one_ne_zero]
  · rw [hL.coeff_eq_zero hs, Finset.sum_eq_zero]
    intro j _; rw [ite_eq_right_iff.mpr (fun h ↦ by subst h; simp at hs), mul_zero]

/-- For a degree-`1` homogeneous polynomial `L`, `linearFormMap L v` agrees with `eval v L`. -/
theorem linearFormMap_eq_eval_of_isHomogeneous {L : MvPolynomial (Fin 3) ℂ}
    (hL : L.IsHomogeneous 1) (v : Fin 3 → ℂ) : linearFormMap L v = eval v L := by
  conv_rhs => rw [isHomogeneous_one_eq_sum L hL]
  simp [linearFormMap_apply]

/-- The `9` tangent lines `ℓ₁, ..., ℓ₉` as projective subspaces of `ℙ²(ℂ)`. -/
noncomputable def tangentLine (ε : ℂ) (k : Fin 9) : Projectivization.Subspace ℂ (Fin 3 → ℂ) :=
  (LinearMap.ker (linearFormMap (tangentLineForm ε k))).projectivization

/-- Definitional equation for `tangentLine`. -/
theorem tangentLine_def (ε : ℂ) (k : Fin 9) : tangentLine ε k =
    (LinearMap.ker (linearFormMap (tangentLineForm ε k))).projectivization := by rfl

/-- Representative-vector membership criterion for `tangentLine`. -/
theorem mk_mem_tangentLine_iff {ε : ℂ} {k : Fin 9} {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ tangentLine ε k ↔ eval v (tangentLineForm ε k) = 0 := by
  rw [tangentLine_def, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
    linearFormMap_eq_eval_of_isHomogeneous (tangentLineForm_isHomogeneous ε k)]

/-- Point membership criterion for `tangentLine`. -/
@[simp] theorem mem_tangentLine_iff {ε : ℂ} {k : Fin 9} {P : ℙ ℂ (Fin 3 → ℂ)} :
    P ∈ tangentLine ε k ↔ eval P.rep (tangentLineForm ε k) = 0 := by
  conv_lhs => rw [← P.mk_rep]
  exact mk_mem_tangentLine_iff P.rep_ne_zero

private lemma tangentLineForm_coeff (ε : ℂ) (k : Fin 9) (i : Fin 3) :
    (tangentLineForm ε k).coeff (Finsupp.single i 1) =
      ![![1, 1, 0], ![1, ε ^ 2, 0], ![1, ε, 0],
        ![1, 0, 1], ![1, 0, ε ^ 2], ![1, 0, ε],
        ![0, 1, 1], ![0, 1, ε ^ 2], ![0, 1, ε]] k i := by
  fin_cases k <;> fin_cases i <;> dsimp [tangentLineForm] <;>
    simp only [coeff_C_mul, coeff_single_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> simp [Fin.ext_iff]

/-- The gradient of `fermatCubic` at each inflection point `Aₖ` is proportional to the
coefficient vector of `tangentLineForm ε k`, and `tangentLineForm ε k` vanishes at `Aₖ`. -/
theorem tangentLineForm_is_tangent {ε : ℂ} (hε : IsPrimitiveRoot ε 3) (k : Fin 9) :
    (∀ i : Fin 3,
      eval (inflectionPointVec ε k) (pderiv i fermatCubic) =
        3 * (tangentLineForm ε k).coeff (Finsupp.single i 1)) ∧
      (∃ c : ℂ, c ≠ 0 ∧ ∀ i : Fin 3,
        eval (inflectionPoint ε k).rep (pderiv i fermatCubic) =
          c * (tangentLineForm ε k).coeff (Finsupp.single i 1)) ∧
      eval (inflectionPointVec ε k) (tangentLineForm ε k) = 0 ∧
      eval (inflectionPoint ε k).rep (tangentLineForm ε k) = 0 := by
  have hε3 : ε ^ 3 = 1 := hε.pow_eq_one
  have hε22 : (ε ^ 2) ^ 2 = ε := by linear_combination ε * hε3
  have hgrad : ∀ i : Fin 3, eval (inflectionPointVec ε k) (pderiv i fermatCubic) =
      3 * (tangentLineForm ε k).coeff (Finsupp.single i 1) := fun i ↦ by
    rw [pderiv_fermatCubic i, tangentLineForm_coeff]
    simp only [map_mul, map_pow, map_ofNat, eval_X]
    fin_cases k <;> fin_cases i <;> simp [inflectionPointVec, hε22]
  have heval_vec : eval (inflectionPointVec ε k) (tangentLineForm ε k) = 0 := by
    fin_cases k <;> dsimp [inflectionPointVec, tangentLineForm] <;>
      simp only [map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_neg] <;> ring_nf <;> simp [hε3]
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (inflectionPointVec ε k) (inflectionPointVec_ne_zero ε k)
  rw [← inflectionPoint_def] at hu
  refine ⟨hgrad, ⟨3 * (u : ℂ) ^ 2, mul_ne_zero (by norm_num) (pow_ne_zero 2 u.ne_zero),
    fun i ↦ ?_⟩, heval_vec, ?_⟩
  · have hdeg : (pderiv i fermatCubic).IsHomogeneous 2 := by
      rw [pderiv_fermatCubic, show (3 : MvPolynomial (Fin 3) ℂ) = C 3 from rfl]
      exact ((isHomogeneous_X ℂ i).pow 2).C_mul 3
    rw [← hu, Units.smul_def, hdeg.eval_smul, hgrad i]; ring
  · rw [← hu, Units.smul_def, (tangentLineForm_isHomogeneous ε k).eval_smul,
      pow_one, heval_vec, mul_zero]

/-- The product of the `9` tangent linear forms is
`g₃ = (X₀³ + X₁³)(X₁³ + X₂³)(X₂³ + X₀³)`. -/
theorem prod_tangentLineForm {ε : ℂ} (hε : IsPrimitiveRoot ε 3) :
    ∏ k : Fin 9, tangentLineForm ε k =
      (X 0 ^ 3 + X 1 ^ 3) * (X 1 ^ 3 + X 2 ^ 3) * (X 2 ^ 3 + X 0 ^ 3) := by
  have hε3 : ε ^ 3 = 1 := hε.pow_eq_one
  have hsum : 1 + ε + ε ^ 2 = 0 := by
    simpa [Finset.sum_range_succ, add_assoc] using hε.geom_sum_eq_zero (by decide : 1 < 3)
  have hblk : ∀ a b : MvPolynomial (Fin 3) ℂ,
      (a + b) * (a + C (ε ^ 2) * b) * (a + C ε * b) = a ^ 3 + b ^ 3 := fun a b ↦ by
    have heq : (a + b) * (a + C (ε ^ 2) * b) * (a + C ε * b) =
        a ^ 3 + C (1 + ε + ε ^ 2) * a ^ 2 * b + C (ε * (1 + ε + ε ^ 2)) * a * b ^ 2 +
          C (ε ^ 3) * b ^ 3 := by simp only [map_add, map_mul, map_one, map_pow]; ring
    rw [heq, hsum, hε3]; simp
  rw [show (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} by decide]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.prod_singleton]
  dsimp [tangentLineForm]
  rw [show (X (0 : Fin 3) + X 1) * ((X 0 + C (ε ^ 2) * X 1) * ((X 0 + C ε * X 1) *
        ((X 0 + X 2) * ((X 0 + C (ε ^ 2) * X 2) * ((X 0 + C ε * X 2) *
        ((X 1 + X 2) * ((X 1 + C (ε ^ 2) * X 2) * (X 1 + C ε * X 2)))))))) =
      ((X 0 + X 1) * (X 0 + C (ε ^ 2) * X 1) * (X 0 + C ε * X 1)) *
      ((X 0 + X 2) * (X 0 + C (ε ^ 2) * X 2) * (X 0 + C ε * X 2)) *
      ((X 1 + X 2) * (X 1 + C (ε ^ 2) * X 2) * (X 1 + C ε * X 2)) by ring,
    hblk (X 0) (X 1), hblk (X 0) (X 2), hblk (X 1) (X 2)]; ring

/-- Each inflection point `Aᵢ` lies on `tangentLine ε j` if and only if `i = j`. -/
theorem inflectionPoint_mem_tangentLine_iff {ε : ℂ} (hε : IsPrimitiveRoot ε 3) (i j : Fin 9) :
    inflectionPoint ε i ∈ tangentLine ε j ↔ i = j := by
  by_cases hij : i = j
  · subst hij; simp [(tangentLineForm_is_tangent hε i).2.2.2]
  · simp only [iff_false_right (fun h ↦ hij h)]; intro h
    rw [inflectionPoint_def, mk_mem_tangentLine_iff] at h
    have hε3 : ε ^ 3 = 1 := hε.pow_eq_one
    have hε0 : ε ≠ 0 := hε.ne_zero (by decide)
    have hne1 : ε ≠ 1 := hε.ne_one (by decide)
    have hsq_ne1 : ε ^ 2 ≠ 1 := hε.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hε4 : ε ^ 4 = ε := by linear_combination ε * hε3
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (dsimp [inflectionPointVec, tangentLineForm] at h
         simp only [map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val, mul_neg, mul_zero, mul_one, add_zero, zero_add] at h
         try rw [show ε ^ 2 * ε = ε ^ 3 by ring, hε3] at h
         try rw [show ε * ε ^ 2 = ε ^ 3 by ring, hε3] at h
         try rw [show ε ^ 2 * ε ^ 2 = ε ^ 4 by ring, hε4] at h
         try rw [show ε * ε = ε ^ 2 by ring] at h
         first
         | (exact absurd h (by simp [hε0]))
         | (apply hne1; linear_combination -h)
         | (apply hsq_ne1; linear_combination -h))

/-- For any primitive `3`-rd root of unity `ε`, the `9` inflection points are pairwise
distinct. -/
theorem inflectionPoint_injective {ε : ℂ} (hε : IsPrimitiveRoot ε 3) :
    Function.Injective (inflectionPoint ε) := fun i j hij ↦
  ((inflectionPoint_mem_tangentLine_iff hε j i).mp
    (hij ▸ (inflectionPoint_mem_tangentLine_iff hε i i).mpr rfl)).symm

/-- For any primitive `3`-rd root of unity `ε`, there are `9` inflection points. -/
theorem ncard_range_inflectionPoint {ε : ℂ} (hε : IsPrimitiveRoot ε 3) :
    (Set.range (inflectionPoint ε)).ncard = 9 := by
  rw [Set.ncard_range_of_injective (inflectionPoint_injective hε), Nat.card_fin]

/-- For any primitive `3`-rd root of unity `ε`, the `9` tangent lines are pairwise distinct. -/
theorem tangentLine_injective {ε : ℂ} (hε : IsPrimitiveRoot ε 3) :
    Function.Injective (tangentLine ε) := fun i j hij ↦
  (inflectionPoint_mem_tangentLine_iff hε i j).mp
    (hij ▸ (inflectionPoint_mem_tangentLine_iff hε i i).mpr rfl)

/-- Number of lines in a finite projective arrangement `𝒜` incident to a point `P : ℙ²(ℂ)`. -/
noncomputable def lineCount (𝒜 : Finset (Projectivization.Subspace ℂ (Fin 3 → ℂ)))
    (P : ℙ ℂ (Fin 3 → ℂ)) : ℕ :=
  ({L : Projectivization.Subspace ℂ (Fin 3 → ℂ) | L ∈ 𝒜 ∧ P ∈ L}).ncard

/-- Definitional equation for `lineCount`. -/
theorem lineCount_def (𝒜 : Finset (Projectivization.Subspace ℂ (Fin 3 → ℂ)))
    (P : ℙ ℂ (Fin 3 → ℂ)) : lineCount 𝒜 P =
      ({L : Projectivization.Subspace ℂ (Fin 3 → ℂ) | L ∈ 𝒜 ∧ P ∈ L}).ncard := by rfl

/-- Characterization of `lineCount` via `Finset.filter`. -/
theorem lineCount_eq_card_filter (𝒜 : Finset (Projectivization.Subspace ℂ (Fin 3 → ℂ)))
    (P : ℙ ℂ (Fin 3 → ℂ))
    [DecidablePred fun L : Projectivization.Subspace ℂ (Fin 3 → ℂ) ↦ P ∈ L] :
    lineCount 𝒜 P = (𝒜.filter fun L ↦ P ∈ L).card := by
  rw [lineCount_def, ← Set.ncard_coe_finset]; congr 1; ext L; simp

/-- The arrangement `L₃ = {ℓ₁, ..., ℓ₉}` of the `9` inflectional tangents to `fermatCubic`. -/
noncomputable def L3 (ε : ℂ) : Finset (Projectivization.Subspace ℂ (Fin 3 → ℂ)) := by
  classical exact Finset.univ.image (tangentLine ε)

/-- Characterization of membership in `L3 ε`. -/
@[simp] theorem mem_L3_iff {ε : ℂ} {L : Projectivization.Subspace ℂ (Fin 3 → ℂ)} :
    L ∈ L3 ε ↔ ∃ k : Fin 9, tangentLine ε k = L := by
  classical change L ∈ Finset.univ.image (tangentLine ε) ↔ _; simp

/-- `L3 ε` equals `Finset.univ.image (tangentLine ε)` for any `DecidableEq` instance. -/
theorem L3_eq_image (ε : ℂ) [DecidableEq (Projectivization.Subspace ℂ (Fin 3 → ℂ))] :
    L3 ε = Finset.univ.image (tangentLine ε) := by ext L; simp

/-- For any primitive `3`-rd root of unity `ε`, `L3 ε` has exactly `9` distinct lines. -/
theorem L3_card {ε : ℂ} (hε : IsPrimitiveRoot ε 3) : (L3 ε).card = 9 := by
  classical
  rw [L3_eq_image, Finset.card_image_of_injective _ (tangentLine_injective hε), Finset.card_fin]

/-- The complete intersection grid `W_m = V(X₀ᵐ - X₁ᵐ, X₀ᵐ - X₂ᵐ) ⊆ ℙ²(K)` over a field `K`. -/
noncomputable def fermatGridK (K : Type*) [Field K] (m : ℕ) : Set (ℙ K (Fin 3 → K)) :=
  Projectivization.idealZeroLocus (Ideal.span {X 0 ^ m - X 1 ^ m, X 0 ^ m - X 2 ^ m})

/-- Definitional equation for `fermatGridK`. -/
theorem fermatGridK_def (K : Type*) [Field K] (m : ℕ) : fermatGridK K m =
    Projectivization.idealZeroLocus (Ideal.span {X 0 ^ m - X 1 ^ m, X 0 ^ m - X 2 ^ m}) := by rfl

private lemma isHomogeneous_span_fermatGrid (K : Type*) [Field K] (m : ℕ) :
    (Ideal.span ({X 0 ^ m - X 1 ^ m, X 0 ^ m - X 2 ^ m} :
      Set (MvPolynomial (Fin 3) K))).IsHomogeneous (homogeneousSubmodule (Fin 3) K) :=
  Ideal.homogeneous_span _ _ fun _ hp ↦ by
    rcases hp with rfl | rfl <;> exact ⟨m, by
      simpa [one_mul] using ((isHomogeneous_X K _).pow m).sub ((isHomogeneous_X K _).pow m)⟩

/-- Representative-vector membership criterion for `fermatGridK`. -/
theorem mk_mem_fermatGridK_iff {K : Type*} [Field K] {m : ℕ} {v : Fin 3 → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ fermatGridK K m ↔ v 0 ^ m = v 1 ^ m ∧ v 0 ^ m = v 2 ^ m := by
  rw [fermatGridK_def, Projectivization.mem_idealZeroLocus_mk_iff
    (isHomogeneous_span_fermatGrid K m) hv]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h01, h02⟩ F hF ↦ eval_eq_zero_of_mem_span ?_ hF⟩
  · have h1 := h (X 0 ^ m - X 1 ^ m) (Ideal.subset_span (by simp))
    rwa [map_sub, map_pow, map_pow, eval_X, eval_X, sub_eq_zero] at h1
  · have h2 := h (X 0 ^ m - X 2 ^ m) (Ideal.subset_span (by simp))
    rwa [map_sub, map_pow, map_pow, eval_X, eval_X, sub_eq_zero] at h2
  · rintro G (rfl | rfl) <;> [simp [h01]; simp [h02]]

/-- Characterization of membership in `fermatGridK` via `P.rep`. -/
@[simp] theorem mem_fermatGridK_iff {K : Type*} [Field K] {m : ℕ} {P : ℙ K (Fin 3 → K)} :
    P ∈ fermatGridK K m ↔ P.rep 0 ^ m = P.rep 1 ^ m ∧ P.rep 0 ^ m = P.rep 2 ^ m := by
  conv_lhs => rw [← P.mk_rep]
  exact mk_mem_fermatGridK_iff P.rep_ne_zero

/-- The complex Fermat complete intersection grid `W_m ⊆ ℙ²(ℂ)`. -/
noncomputable def fermatGrid (m : ℕ) : Set (ℙ ℂ (Fin 3 → ℂ)) := fermatGridK ℂ m

/-- Definitional equation for `fermatGrid`. -/
theorem fermatGrid_def (m : ℕ) : fermatGrid m =
    Projectivization.idealZeroLocus (Ideal.span {X 0 ^ m - X 1 ^ m, X 0 ^ m - X 2 ^ m}) := by rfl

/-- Representative-vector membership criterion for `fermatGrid`. -/
theorem mk_mem_fermatGrid_iff {m : ℕ} {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ fermatGrid m ↔ v 0 ^ m = v 1 ^ m ∧ v 0 ^ m = v 2 ^ m :=
  mk_mem_fermatGridK_iff hv

/-- Characterization of membership in `fermatGrid` via `P.rep`. -/
@[simp] theorem mem_fermatGrid_iff {m : ℕ} {P : ℙ ℂ (Fin 3 → ℂ)} :
    P ∈ fermatGrid m ↔ P.rep 0 ^ m = P.rep 1 ^ m ∧ P.rep 0 ^ m = P.rep 2 ^ m :=
  mem_fermatGridK_iff

/-- Every point of `W_m` lies in `W_{2m}`. -/
theorem fermatGrid_subset_two_mul (m : ℕ) : fermatGrid m ⊆ fermatGrid (2 * m) := fun P hP ↦ by
  rw [mem_fermatGrid_iff] at hP ⊢
  exact ⟨by rw [mul_comm 2 m, pow_mul, pow_mul, hP.1], by rw [mul_comm 2 m, pow_mul, pow_mul, hP.2]⟩

/-- For `m ≠ 0`, `fermatGrid m` and `coordPoints` are disjoint. -/
theorem disjoint_fermatGrid_coordPoints {m : ℕ} (hm : m ≠ 0) :
    Disjoint (fermatGrid m) coordPoints := by
  rw [Set.disjoint_left]; intro P hP hX
  rw [mem_fermatGrid_iff] at hP; rw [mem_coordPoints_iff] at hX
  rcases hX with rfl | rfl | rfl
  · have h := rep_eq_X1_iff.mp rfl; have h0 : X1.rep 0 = 0 := by simpa [h.1, hm] using hP.1
    exact X1.rep_ne_zero (funext fun i ↦ by fin_cases i <;> simp [h0, h])
  · have h := rep_eq_X2_iff.mp rfl; have h1 : X2.rep 1 = 0 := by simpa [h.1, hm] using hP.1.symm
    exact X2.rep_ne_zero (funext fun i ↦ by fin_cases i <;> simp [h1, h])
  · have h := rep_eq_X3_iff.mp rfl; have h2 : X3.rep 2 = 0 := by simpa [h.1, hm] using hP.2.symm
    exact X3.rep_ne_zero (funext fun i ↦ by fin_cases i <;> simp [h2, h])

private noncomputable def rootMCount (ζ : ℂ) (m : ℕ) (x y : ℂ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin m)).filter fun j : Fin m ↦ x - ζ ^ (j : ℕ) * y = 0).card

private lemma rootMCount_eq {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m) (x y : ℂ) :
    rootMCount ζ m x y =
      if x = 0 ∧ y = 0 then m else if x = 0 ∨ y = 0 then 0
      else if x ^ m = y ^ m then 1 else 0 := by
  classical
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.pos_iff_ne_zero.mp hm); rw [rootMCount]
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · subst hx hy; simp
  · subst hx
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ h ↦ by
      rw [zero_sub, neg_eq_zero, mul_eq_zero] at h; exact h.elim (pow_ne_zero _ hζ0) hy)]
    simp [hy]
  · subst hy
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ h ↦ by simp [hx] at h)]
    simp [hx]
  · simp only [hx, hy, and_self, ↓reduceIte, or_self]
    by_cases hpow : x ^ m = y ^ m
    · have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
      obtain ⟨j₀, hj₀, hjeq⟩ := hζ.eq_pow_of_pow_eq_one (ξ := x / y)
        (by rw [div_pow, hpow, div_self (pow_ne_zero m hy)])
      have hs : ((Finset.univ : Finset (Fin m)).filter fun j : Fin m ↦
          x - ζ ^ (j : ℕ) * y = 0) = {⟨j₀, hj₀⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          sub_eq_zero]
        exact ⟨fun h ↦ Fin.ext (hζ.pow_inj j.isLt hj₀
            (by rw [hjeq]; exact eq_div_of_mul_eq hy h.symm)),
          fun h ↦ by rw [h, hjeq, div_mul_cancel₀ x hy]⟩
      rw [hs]; simp [hpow]
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ h ↦ hpow (by
        rw [sub_eq_zero] at h
        rw [h, mul_pow, ← pow_mul, mul_comm (j : ℕ) m, pow_mul, hζ.pow_eq_one,
          one_pow, one_mul]))]
      simp [hpow]

private lemma rootMCount_both_zero {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m) :
    rootMCount ζ m 0 0 = m := by simp [rootMCount_eq hm hζ]

private lemma rootMCount_zero_left {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m)
    {y : ℂ} (hy : y ≠ 0) : rootMCount ζ m 0 y = 0 := by simp [rootMCount_eq hm hζ, hy]

private lemma rootMCount_zero_right {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m)
    {x : ℂ} (hx : x ≠ 0) : rootMCount ζ m x 0 = 0 := by simp [rootMCount_eq hm hζ, hx]

private lemma rootMCount_le_one {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m)
    {x y : ℂ} (h : x ≠ 0 ∨ y ≠ 0) : rootMCount ζ m x y ≤ 1 := by
  rw [rootMCount_eq hm hζ]
  rcases h with hx | hy <;> [simp [hx]; simp [hy]] <;> split_ifs <;> omega

private lemma rootMCount_eq_ite {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    rootMCount ζ m x y = if x ^ m = y ^ m then 1 else 0 := by
  rw [rootMCount_eq hm hζ]; simp [hx, hy]

private lemma ite3_eq_three {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] :
    (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0) = 3 ↔ A ∧ B ∧ C := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

private lemma ite3_eq_two {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] :
    (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0) = 2 ↔
      (A ∧ B ∧ ¬C) ∨ (A ∧ ¬B ∧ C) ∨ (¬A ∧ B ∧ C) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

private lemma two_le_ite3 {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] :
    2 ≤ (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0) ↔
      (A ∧ B) ∨ (B ∧ C) ∨ (C ∧ A) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

private lemma rootMCount_three_neg (ε x y : ℂ) :
    rootMCount ε 3 x (-y) = (if x + y = 0 then 1 else 0) +
      (if x + ε ^ 2 * y = 0 then 1 else 0) + (if x + ε * y = 0 then 1 else 0) := by
  classical
  rw [rootMCount, Finset.card_filter, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, mul_neg,
    sub_neg_eq_add]; ring

private lemma lineCount_L3_eq {ε : ℂ} (hε : IsPrimitiveRoot ε 3) (P : ℙ ℂ (Fin 3 → ℂ)) :
    lineCount (L3 ε) P =
      rootMCount ε 3 (P.rep 0) (-P.rep 1) + rootMCount ε 3 (P.rep 0) (-P.rep 2) +
        rootMCount ε 3 (P.rep 1) (-P.rep 2) := by
  classical
  rw [lineCount_eq_card_filter, L3_eq_image, Finset.filter_image,
    Finset.card_image_of_injective _ (tangentLine_injective hε), Finset.card_filter,
    show (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, mem_tangentLine_iff]
  dsimp [tangentLineForm]; simp only [map_add, map_mul, eval_X, eval_C, rootMCount_three_neg]
  ring

private lemma lineCount_L3_of_coord_zero {ε : ℂ} (hε : IsPrimitiveRoot ε 3)
    {P : ℙ ℂ (Fin 3 → ℂ)} (hzero : P.rep 0 = 0 ∨ P.rep 1 = 0 ∨ P.rep 2 = 0) :
    (P ∈ coordPoints → lineCount (L3 ε) P = 3) ∧
      (P ∉ coordPoints → lineCount (L3 ε) P ≤ 1 ∧ P ∉ fermatGrid 6 \ fermatGrid 3) := by
  have hm : (1 : ℕ) ≤ 3 := by decide
  rw [lineCount_L3_eq hε, mem_coordPoints_iff, rep_eq_X1_iff, rep_eq_X2_iff, rep_eq_X3_iff,
    Set.mem_sdiff, mem_fermatGrid_iff]
  have hne : ¬ (P.rep 0 = 0 ∧ P.rep 1 = 0 ∧ P.rep 2 = 0) :=
    fun ⟨h0, h1, h2⟩ ↦ P.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
  have hpow0 : ∀ {a b : ℂ}, a = 0 → b ≠ 0 → a ^ 6 ≠ b ^ 6 := fun ha hb e ↦ by
    rw [ha, zero_pow (by decide)] at e; exact hb (eq_zero_of_pow_eq_zero e.symm)
  have hz0 := rootMCount_both_zero hm hε; have hzL := @rootMCount_zero_left _ _ hm hε
  have hzR := @rootMCount_zero_right _ _ hm hε; have hle := @rootMCount_le_one _ _ hm hε
  by_cases h0 : P.rep 0 = 0 <;> by_cases h1 : P.rep 1 = 0 <;> by_cases h2 : P.rep 2 = 0
  · exact absurd ⟨h0, h1, h2⟩ hne
  · simp [h0, h1, h2, hz0, hzL]
  · simp [h0, h1, h2, hz0, hzL, hzR]
  · exact ⟨fun h ↦ by simp [h0, h1, h2] at h, fun _ ↦
      ⟨by simpa [h0, hzL (neg_ne_zero.mpr h1), hzL (neg_ne_zero.mpr h2)] using hle (Or.inl h1),
        fun ⟨⟨e, _⟩, _⟩ ↦ hpow0 h0 h1 e⟩⟩
  · simp [h0, h1, h2, hz0, hzR]
  · exact ⟨fun h ↦ by simp [h0, h1, h2] at h, fun _ ↦
      ⟨by simpa [h1, hzR h0, hzL (neg_ne_zero.mpr h2)] using hle (Or.inl h0),
        fun ⟨⟨e, _⟩, _⟩ ↦ hpow0 h1 h0 e.symm⟩⟩
  · exact ⟨fun h ↦ by simp [h0, h1, h2] at h, fun _ ↦
      ⟨by simpa [h2, hzR h0, hzR h1] using hle (Or.inl h0),
        fun ⟨⟨_, e⟩, _⟩ ↦ hpow0 h2 h0 e.symm⟩⟩
  · exact absurd hzero (by simp [h0, h1, h2])

/-- Multiplicity `3` characterization for `L3 ε`: the triple points are precisely
`coordPoints`. -/
theorem mem_coordPoints_iff_lineCount_L3_eq_three {ε : ℂ} (hε : IsPrimitiveRoot ε 3)
    (P : ℙ ℂ (Fin 3 → ℂ)) : P ∈ coordPoints ↔ lineCount (L3 ε) P = 3 := by
  by_cases hzero : P.rep 0 = 0 ∨ P.rep 1 = 0 ∨ P.rep 2 = 0
  · obtain ⟨h_in, h_out⟩ := lineCount_L3_of_coord_zero hε hzero
    exact ⟨h_in, fun h3 ↦ by_contra fun hnot ↦ by have := (h_out hnot).1; omega⟩
  · push Not at hzero; rcases hzero with ⟨hx, hy, hz⟩
    constructor
    · intro hP; rw [mem_coordPoints_iff, rep_eq_X1_iff, rep_eq_X2_iff, rep_eq_X3_iff] at hP
      tauto
    · rw [lineCount_L3_eq hε, rootMCount_eq_ite (by decide) hε hx (neg_ne_zero.mpr hy),
        rootMCount_eq_ite (by decide) hε hx (neg_ne_zero.mpr hz),
        rootMCount_eq_ite (by decide) hε hy (neg_ne_zero.mpr hz), ite3_eq_three]
      rintro ⟨k1, k2, k3⟩
      have hneg : ∀ z : ℂ, (-z) ^ 3 = -(z ^ 3) := fun z ↦ by ring
      rw [hneg] at k1 k2 k3
      exact absurd (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (show 2 * P.rep 0 ^ 3 = 0 by
        linear_combination k1 + k2 - k3)).resolve_left (by norm_num))) hx

/-- `Finset.filter` multiplicity-`3` characterization for `L3 ε`. -/
theorem mem_coordPoints_iff_card_L3_eq_three {ε : ℂ} (hε : IsPrimitiveRoot ε 3)
    (P : ℙ ℂ (Fin 3 → ℂ))
    [DecidablePred fun L : Projectivization.Subspace ℂ (Fin 3 → ℂ) ↦ P ∈ L] :
    P ∈ coordPoints ↔ ((L3 ε).filter fun L ↦ P ∈ L).card = 3 := by
  rw [← lineCount_eq_card_filter, mem_coordPoints_iff_lineCount_L3_eq_three hε]

/-- No point of `ℙ²(ℂ)` lies on `4` or more lines of `L3 ε`. -/
theorem lineCount_L3_le_three {ε : ℂ} (hε : IsPrimitiveRoot ε 3) (P : ℙ ℂ (Fin 3 → ℂ)) :
    lineCount (L3 ε) P ≤ 3 := by
  by_cases hzero : P.rep 0 = 0 ∨ P.rep 1 = 0 ∨ P.rep 2 = 0
  · obtain ⟨h_in, h_out⟩ := lineCount_L3_of_coord_zero hε hzero
    by_cases hP : P ∈ coordPoints
    exacts [(h_in hP).le, (h_out hP).1.trans (by decide)]
  · push Not at hzero; rw [lineCount_L3_eq hε]
    have := rootMCount_le_one (by decide) hε (Or.inl hzero.1) (y := -P.rep 1)
    have := rootMCount_le_one (by decide) hε (Or.inl hzero.1) (y := -P.rep 2)
    have := rootMCount_le_one (by decide) hε (Or.inl hzero.2.1) (y := -P.rep 2)
    omega

/-- `Finset.filter` version of `lineCount_L3_le_three`. -/
theorem card_L3_filter_le_three {ε : ℂ} (hε : IsPrimitiveRoot ε 3) (P : ℙ ℂ (Fin 3 → ℂ))
    [DecidablePred fun L : Projectivization.Subspace ℂ (Fin 3 → ℂ) ↦ P ∈ L] :
    ((L3 ε).filter fun L ↦ P ∈ L).card ≤ 3 := by
  rw [← lineCount_eq_card_filter]; exact lineCount_L3_le_three hε P

/-- The `27` double points of `L3 ε` are precisely `fermatGrid 6 \ fermatGrid 3`. -/
theorem setOf_lineCount_L3_eq_two {ε : ℂ} (hε : IsPrimitiveRoot ε 3) :
    {P : ℙ ℂ (Fin 3 → ℂ) | lineCount (L3 ε) P = 2} = fermatGrid 6 \ fermatGrid 3 := by
  ext P; simp only [Set.mem_ofPred_eq]
  by_cases hzero : P.rep 0 = 0 ∨ P.rep 1 = 0 ∨ P.rep 2 = 0
  · obtain ⟨h_in, h_out⟩ := lineCount_L3_of_coord_zero hε hzero
    by_cases hP : P ∈ coordPoints
    · exact iff_of_false (by have := h_in hP; omega)
        (fun h ↦ (disjoint_fermatGrid_coordPoints (by decide)).le_bot ⟨h.1, hP⟩)
    · exact iff_of_false (by have := (h_out hP).1; omega) (h_out hP).2
  · push Not at hzero; rcases hzero with ⟨hx, hy, hz⟩
    simp only [Set.mem_sdiff, mem_fermatGrid_iff]
    rw [lineCount_L3_eq hε, rootMCount_eq_ite (by decide) hε hx (neg_ne_zero.mpr hy),
      rootMCount_eq_ite (by decide) hε hx (neg_ne_zero.mpr hz),
      rootMCount_eq_ite (by decide) hε hy (neg_ne_zero.mpr hz), ite3_eq_two]
    have hneg3 : ∀ x : ℂ, (-x) ^ 3 = -(x ^ 3) := fun x ↦ by ring
    have htwo0 : ∀ {a : ℂ}, a ≠ 0 → 2 * a ^ 3 ≠ 0 :=
      fun ha h ↦ ha (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (by norm_num)))
    have h6 : ∀ a b : ℂ, a ^ 6 = b ^ 6 ↔ a ^ 3 = b ^ 3 ∨ a ^ 3 = (-b) ^ 3 := fun a b ↦ by
      rw [← sub_eq_zero, show a ^ 6 - b ^ 6 = (a ^ 3 - b ^ 3) * (a ^ 3 + b ^ 3) by ring,
        mul_eq_zero, sub_eq_zero, hneg3, eq_neg_iff_add_eq_zero]
    have hdisj : ∀ a b : ℂ, a ≠ 0 → ¬ (a ^ 3 = b ^ 3 ∧ a ^ 3 = (-b) ^ 3) :=
      fun a b ha ⟨heq, hneg⟩ ↦ htwo0 ha (by rw [hneg3] at hneg; linear_combination heq + hneg)
    constructor
    · rintro (⟨k1, k2, _⟩ | ⟨k1, _, k3⟩ | ⟨_, k2, k3⟩)
      · exact ⟨⟨(h6 _ _).mpr (Or.inr k1), (h6 _ _).mpr (Or.inr k2)⟩,
          fun ⟨e, _⟩ ↦ hdisj _ _ hx ⟨e, k1⟩⟩
      · exact ⟨⟨(h6 _ _).mpr (Or.inr k1), (h6 _ _).mpr (Or.inl (by
          rw [hneg3] at k1 k3; linear_combination k1 - k3))⟩, fun ⟨e, _⟩ ↦ hdisj _ _ hx ⟨e, k1⟩⟩
      · exact ⟨⟨(h6 _ _).mpr (Or.inl (by rw [hneg3] at k2 k3; linear_combination k2 - k3)),
          (h6 _ _).mpr (Or.inr k2)⟩, fun ⟨_, e⟩ ↦ hdisj _ _ hx ⟨e, k2⟩⟩
    · rintro ⟨⟨h601, h602⟩, hnot3⟩
      rcases (h6 _ _).mp h601 with heq01 | hneg01 <;>
        rcases (h6 _ _).mp h602 with heq02 | hneg02
      · exact absurd ⟨heq01, heq02⟩ hnot3
      · exact Or.inr (Or.inr ⟨fun hn ↦ hdisj _ _ hx ⟨heq01, hn⟩, hneg02, heq01 ▸ hneg02⟩)
      · refine Or.inr (Or.inl ⟨hneg01, fun hn ↦ hdisj _ _ hx ⟨heq02, hn⟩, ?_⟩)
        rw [hneg3] at *; linear_combination hneg01 - heq02
      · exact Or.inl ⟨hneg01, hneg02, fun k3 ↦
          htwo0 hx (by rw [hneg3] at *; linear_combination hneg01 + hneg02 - k3)⟩

/-! ### 3. General Fermat arrangement and point sets `W_m`, `S_m`, `Y_m`, `Z_m` -/

/-- The Fermat arrangement polynomial `F_m = (X₀ᵐ - X₁ᵐ)(X₁ᵐ - X₂ᵐ)(X₂ᵐ - X₀ᵐ)`. -/
noncomputable def fermatPoly (m : ℕ) : MvPolynomial (Fin 3) ℂ :=
  (X 0 ^ m - X 1 ^ m) * (X 1 ^ m - X 2 ^ m) * (X 2 ^ m - X 0 ^ m)

/-- Definitional equation for `fermatPoly`. -/
theorem fermatPoly_def (m : ℕ) :
    fermatPoly m = (X 0 ^ m - X 1 ^ m) * (X 1 ^ m - X 2 ^ m) * (X 2 ^ m - X 0 ^ m) := by rfl

/-- `fermatPoly m` is homogeneous of degree `3 * m`. -/
theorem fermatPoly_isHomogeneous (m : ℕ) : (fermatPoly m).IsHomogeneous (3 * m) := by
  rw [fermatPoly_def, show 3 * m = m + m + m by omega]
  simpa [one_mul] using ((((isHomogeneous_X ℂ 0).pow m).sub ((isHomogeneous_X ℂ 1).pow m)).mul
    (((isHomogeneous_X ℂ 1).pow m).sub ((isHomogeneous_X ℂ 2).pow m))).mul
    (((isHomogeneous_X ℂ 2).pow m).sub ((isHomogeneous_X ℂ 0).pow m))

/-- The `3 * m` linear forms defining the lines of the Fermat arrangement `F_m`. -/
noncomputable def fermatLineForm (ζ : ℂ) (m : ℕ) (b : Fin 3) (j : Fin m) :
    MvPolynomial (Fin 3) ℂ :=
  match b with
  | 0 => X 0 - C (ζ ^ (j : ℕ)) * X 1
  | 1 => X 1 - C (ζ ^ (j : ℕ)) * X 2
  | 2 => X 2 - C (ζ ^ (j : ℕ)) * X 0

/-- Evaluation of `fermatLineForm` on block `0`. -/
@[simp] theorem fermatLineForm_zero (ζ : ℂ) (m : ℕ) (j : Fin m) :
    fermatLineForm ζ m 0 j = X 0 - C (ζ ^ (j : ℕ)) * X 1 := by rfl

/-- Evaluation of `fermatLineForm` on block `1`. -/
@[simp] theorem fermatLineForm_one (ζ : ℂ) (m : ℕ) (j : Fin m) :
    fermatLineForm ζ m 1 j = X 1 - C (ζ ^ (j : ℕ)) * X 2 := by rfl

/-- Evaluation of `fermatLineForm` on block `2`. -/
@[simp] theorem fermatLineForm_two (ζ : ℂ) (m : ℕ) (j : Fin m) :
    fermatLineForm ζ m 2 j = X 2 - C (ζ ^ (j : ℕ)) * X 0 := by rfl

/-- Each `fermatLineForm ζ m b j` is homogeneous of degree `1`. -/
theorem fermatLineForm_isHomogeneous (ζ : ℂ) (m : ℕ) (b : Fin 3) (j : Fin m) :
    (fermatLineForm ζ m b j).IsHomogeneous 1 := by
  fin_cases b <;> exact (isHomogeneous_X ℂ _).sub ((isHomogeneous_X ℂ _).C_mul _)

private lemma complex_pow_sub_pow_eq_prod {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m)
    (x y : ℂ) : ∏ j : Fin m, (x - ζ ^ (j : ℕ) * y) = x ^ m - y ^ m := by
  have hm_pos : 0 < m := hm; have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm_pos⟩
  have hpoly : (Polynomial.X : Polynomial ℂ) ^ m - 1 =
      ∏ j : Fin m, (Polynomial.X - Polynomial.C (ζ ^ (j : ℕ))) := by
    rw [Polynomial.X_pow_sub_one_eq_prod hm_pos hζ]
    refine (Finset.prod_bij (s := (Finset.univ : Finset (Fin m))) (fun j _ ↦ ζ ^ (j : ℕ))
      (fun j _ ↦ by rw [Polynomial.mem_nthRootsFinset hm_pos, ← pow_mul, mul_comm, pow_mul,
        hζ.pow_eq_one, one_pow])
      (fun j₁ _ j₂ _ h ↦ Fin.ext (hζ.pow_inj j₁.isLt j₂.isLt h))
      (fun η hη ↦ by
        rw [Polynomial.mem_nthRootsFinset hm_pos] at hη
        obtain ⟨i, hi, hi_eq⟩ := hζ.eq_pow_of_pow_eq_one hη
        exact ⟨⟨i, hi⟩, Finset.mem_univ _, hi_eq⟩) (fun _ _ ↦ rfl)).symm
  by_cases hy : y = 0
  · subst hy; simp [Nat.pos_iff_ne_zero.mp hm_pos]
  · have heval := congrArg (Polynomial.eval (x / y)) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    rw [show (∏ j : Fin m, (x - ζ ^ (j : ℕ) * y)) = ∏ j : Fin m, (y * (x / y - ζ ^ (j : ℕ))) from
        Finset.prod_congr rfl fun j _ ↦ by field_simp [hy],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← heval,
      mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ hy]

/-- Product factorization `∏ (b, j), fermatLineForm ζ m b j = F_m` for `1 ≤ m` and a primitive
`m`-th root of unity `ζ`. -/
theorem prod_fermatLineForm {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m) :
    ∏ p : Fin 3 × Fin m, fermatLineForm ζ m p.1 p.2 = fermatPoly m := by
  have hpair : ∀ a b : Fin 3,
      ∏ j : Fin m, (X a - C (ζ ^ (j : ℕ)) * X b) = X a ^ m - X b ^ m := fun a b ↦ by
    apply MvPolynomial.funext; intro v
    simp only [eval_prod, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
    exact complex_pow_sub_pow_eq_prod hm hζ (v a) (v b)
  rw [Fintype.prod_prod_type, Fin.prod_univ_three]
  simp only [fermatLineForm_zero, fermatLineForm_one, fermatLineForm_two]
  rw [hpair 0 1, hpair 1 2, hpair 2 0, fermatPoly_def]

/-- The `3 * m` projective lines of the Fermat arrangement `F_m`. -/
noncomputable def fermatLine (ζ : ℂ) (m : ℕ) (b : Fin 3) (j : Fin m) :
    Projectivization.Subspace ℂ (Fin 3 → ℂ) :=
  (LinearMap.ker (linearFormMap (fermatLineForm ζ m b j))).projectivization

/-- Definitional equation for `fermatLine`. -/
theorem fermatLine_def (ζ : ℂ) (m : ℕ) (b : Fin 3) (j : Fin m) : fermatLine ζ m b j =
    (LinearMap.ker (linearFormMap (fermatLineForm ζ m b j))).projectivization := by rfl

/-- Representative-vector membership criterion for `fermatLine`. -/
theorem mk_mem_fermatLine_iff {ζ : ℂ} {m : ℕ} {b : Fin 3} {j : Fin m} {v : Fin 3 → ℂ}
    (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ fermatLine ζ m b j ↔
      eval v (fermatLineForm ζ m b j) = 0 := by
  rw [fermatLine_def, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
    linearFormMap_eq_eval_of_isHomogeneous (fermatLineForm_isHomogeneous ζ m b j)]

/-- Point membership criterion for `fermatLine`. -/
@[simp] theorem mem_fermatLine_iff {ζ : ℂ} {m : ℕ} {b : Fin 3} {j : Fin m}
    {P : ℙ ℂ (Fin 3 → ℂ)} :
    P ∈ fermatLine ζ m b j ↔ eval P.rep (fermatLineForm ζ m b j) = 0 := by
  conv_lhs => rw [← P.mk_rep]
  exact mk_mem_fermatLine_iff P.rep_ne_zero

/-- For `1 ≤ m` and a primitive `m`-th root of unity `ζ`, the `3 * m` lines `fermatLine ζ m`
are pairwise distinct. -/
theorem fermatLine_injective {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m) :
    Function.Injective (fun p : Fin 3 × Fin m ↦ fermatLine ζ m p.1 p.2) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.pos_iff_ne_zero.mp hm)
  rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ hij; dsimp only at hij
  have hiff : ∀ {v : Fin 3 → ℂ} (hv : v ≠ 0),
      eval v (fermatLineForm ζ m b₁ j₁) = 0 ↔ eval v (fermatLineForm ζ m b₂ j₂) = 0 := fun hv ↦ by
    rw [← mk_mem_fermatLine_iff hv, hij, mk_mem_fermatLine_iff hv]
  by_cases hb : b₁ = b₂
  · subst hb; fin_cases b₁ <;> dsimp only <;> [
      (have h := (hiff (v := ![ζ ^ (j₁ : ℕ), 1, 0]) (fun h0 ↦ one_ne_zero (congrFun h0 1))).mp
        (by simp));
      (have h := (hiff (v := ![0, ζ ^ (j₁ : ℕ), 1]) (fun h0 ↦ one_ne_zero (congrFun h0 2))).mp
        (by simp));
      (have h := (hiff (v := ![1, 0, ζ ^ (j₁ : ℕ)]) (fun h0 ↦ one_ne_zero (congrFun h0 0))).mp
        (by simp))] <;>
    · have h' : ζ ^ (j₁ : ℕ) = ζ ^ (j₂ : ℕ) := by simpa [sub_eq_zero] using h
      exact Prod.ext rfl (Fin.ext (hζ.pow_inj j₁.isLt j₂.isLt h'))
  · have h1 := hiff vec_X1_ne_zero; have h2 := hiff vec_X2_ne_zero
    have h3 := hiff vec_X3_ne_zero
    fin_cases b₁ <;> [
      (fin_cases b₂ <;> [exact absurd rfl hb; simpa [hζ0] using h3.mp (by simp);
        simpa [hζ0] using h3.mp (by simp)]);
      (fin_cases b₂ <;> [simpa [hζ0] using h1.mp (by simp); exact absurd rfl hb;
        simpa [hζ0] using h1.mp (by simp)]);
      (fin_cases b₂ <;> [simpa [hζ0] using h2.mp (by simp);
        simpa [hζ0] using h2.mp (by simp); exact absurd rfl hb])]

/-- The arrangement of the `3 * m` lines of `F_m`. -/
noncomputable def fermatArrLines (ζ : ℂ) (m : ℕ) :
    Finset (Projectivization.Subspace ℂ (Fin 3 → ℂ)) := by
  classical exact Finset.univ.image (fun p : Fin 3 × Fin m ↦ fermatLine ζ m p.1 p.2)

/-- Characterization of membership in `fermatArrLines ζ m`. -/
@[simp] theorem mem_fermatArrLines_iff {ζ : ℂ} {m : ℕ}
    {L : Projectivization.Subspace ℂ (Fin 3 → ℂ)} :
    L ∈ fermatArrLines ζ m ↔ ∃ b : Fin 3, ∃ j : Fin m, fermatLine ζ m b j = L := by
  classical change L ∈ Finset.univ.image (fun p : Fin 3 × Fin m ↦ fermatLine ζ m p.1 p.2) ↔ _
  simp

/-- `fermatArrLines ζ m` equals `Finset.univ.image ...` for any `DecidableEq` instance. -/
theorem fermatArrLines_eq_image (ζ : ℂ) (m : ℕ)
    [DecidableEq (Projectivization.Subspace ℂ (Fin 3 → ℂ))] :
    fermatArrLines ζ m =
      Finset.univ.image (fun p : Fin 3 × Fin m ↦ fermatLine ζ m p.1 p.2) := by ext L; simp

/-- For `1 ≤ m` and a primitive `m`-th root of unity `ζ`, `fermatArrLines ζ m` has `3 * m`
distinct lines. -/
theorem fermatArrLines_card {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m) :
    (fermatArrLines ζ m).card = 3 * m := by
  classical rw [fermatArrLines_eq_image,
    Finset.card_image_of_injective _ (fermatLine_injective hm hζ), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The singular point set `S_m` of the Fermat arrangement `F_m` (points lying on at least `2`
lines of `fermatArrLines ζ m`). -/
noncomputable def fermatSingularPoints (ζ : ℂ) (m : ℕ) : Set (ℙ ℂ (Fin 3 → ℂ)) :=
  {P | 2 ≤ lineCount (fermatArrLines ζ m) P}

/-- Definitional equation for `fermatSingularPoints`. -/
theorem fermatSingularPoints_def (ζ : ℂ) (m : ℕ) :
    fermatSingularPoints ζ m = {P | 2 ≤ lineCount (fermatArrLines ζ m) P} := by rfl

/-- Characterization of membership in `fermatSingularPoints` via `lineCount`. -/
@[simp] theorem mem_fermatSingularPoints_iff {ζ : ℂ} {m : ℕ} {P : ℙ ℂ (Fin 3 → ℂ)} :
    P ∈ fermatSingularPoints ζ m ↔ 2 ≤ lineCount (fermatArrLines ζ m) P := by rfl

/-- Characterization of membership in `fermatSingularPoints` via `Finset.filter`. -/
theorem mem_fermatSingularPoints_iff_card_filter {ζ : ℂ} {m : ℕ} (P : ℙ ℂ (Fin 3 → ℂ))
    [DecidablePred fun L : Projectivization.Subspace ℂ (Fin 3 → ℂ) ↦ P ∈ L] :
    P ∈ fermatSingularPoints ζ m ↔ 2 ≤ ((fermatArrLines ζ m).filter fun L ↦ P ∈ L).card := by
  rw [mem_fermatSingularPoints_iff, lineCount_eq_card_filter]

private lemma lineCount_fermatArrLines_eq {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hζ : IsPrimitiveRoot ζ m) (P : ℙ ℂ (Fin 3 → ℂ)) :
    lineCount (fermatArrLines ζ m) P =
      rootMCount ζ m (P.rep 0) (P.rep 1) + rootMCount ζ m (P.rep 1) (P.rep 2) +
        rootMCount ζ m (P.rep 2) (P.rep 0) := by
  classical rw [lineCount_eq_card_filter, fermatArrLines_eq_image, Finset.filter_image,
    Finset.card_image_of_injective _ (fermatLine_injective hm hζ), Finset.card_filter,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [mem_fermatLine_iff, fermatLineForm_zero, fermatLineForm_one,
    fermatLineForm_two, eval_sub, eval_X, eval_mul, eval_C, rootMCount, Finset.card_filter]

private lemma two_le_lineCount_fermatArrLines_iff {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hζ : IsPrimitiveRoot ζ m) (P : ℙ ℂ (Fin 3 → ℂ)) :
    2 ≤ lineCount (fermatArrLines ζ m) P ↔ P ∈ fermatGrid m ∨ (2 ≤ m ∧ P ∈ coordPoints) := by
  rw [lineCount_fermatArrLines_eq hm hζ, mem_fermatGrid_iff, mem_coordPoints_iff,
    rep_eq_X1_iff, rep_eq_X2_iff, rep_eq_X3_iff]
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hne : ¬ (P.rep 0 = 0 ∧ P.rep 1 = 0 ∧ P.rep 2 = 0) :=
    fun ⟨h0, h1, h2⟩ ↦ P.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
  have hz0 := rootMCount_both_zero hm hζ; have hzL := @rootMCount_zero_left _ _ hm hζ
  have hzR := @rootMCount_zero_right _ _ hm hζ; have hle := @rootMCount_le_one _ _ hm hζ
  by_cases hx : P.rep 0 = 0 <;> by_cases hy : P.rep 1 = 0 <;> by_cases hz : P.rep 2 = 0
  · exact absurd ⟨hx, hy, hz⟩ hne
  · simp [hx, hy, hz, zero_pow hm0, (pow_ne_zero m hz).symm, hz0, hzL hz, hzR hz]
  · simp [hx, hy, hz, zero_pow hm0, (pow_ne_zero m hy).symm, hz0, hzL hy, hzR hy]
  · have := hle (Or.inl hy) (y := P.rep 2); rw [hx, hzL hy, hzR hz]
    exact iff_of_false (by omega) (by simp [zero_pow hm0, hy, hz, (pow_ne_zero m hy).symm])
  · simp [hx, hy, hz, zero_pow hm0, pow_ne_zero m hx, hz0, hzL hx, hzR hx]
  · have := hle (Or.inl hz) (y := P.rep 0); rw [hy, hzR hx, hzL hz]
    exact iff_of_false (by omega) (by simp [zero_pow hm0, hx, hz, pow_ne_zero m hx])
  · have := hle (Or.inl hx) (y := P.rep 1); rw [hz, hzR hy, hzL hx]
    exact iff_of_false (by omega) (by simp [zero_pow hm0, hx, hy, pow_ne_zero m hx])
  · rw [rootMCount_eq_ite hm hζ hx hy, rootMCount_eq_ite hm hζ hy hz,
      rootMCount_eq_ite hm hζ hz hx, two_le_ite3]
    simp only [hx, hy, hz, and_self, or_self, and_false, or_false]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h1.trans h2⟩)
        (fun h ↦ h.elim (fun ⟨h2, h3⟩ ↦ ⟨h3.symm.trans h2.symm, h3.symm⟩)
          fun ⟨h3, h1⟩ ↦ ⟨h1, h3.symm⟩),
      fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h1.symm.trans h2⟩⟩

/-- For `m ≥ 2` and a primitive `m`-th root of unity `ζ`, `S_m = W_m ∪ X`. -/
theorem fermatSingularPoints_eq {ζ : ℂ} {m : ℕ} (hm : 2 ≤ m) (hζ : IsPrimitiveRoot ζ m) :
    fermatSingularPoints ζ m = fermatGrid m ∪ coordPoints := by
  ext P; simp [two_le_lineCount_fermatArrLines_iff (by omega) hζ, hm]

/-- Even-degree specialization `S_{2k} = W_{2k} ∪ X` for `k ≥ 1`. -/
theorem fermatSingularPoints_two_mul {ζ : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hζ : IsPrimitiveRoot ζ (2 * k)) :
    fermatSingularPoints ζ (2 * k) = fermatGrid (2 * k) ∪ coordPoints :=
  fermatSingularPoints_eq (by omega) hζ

/-- Boundary case `m = 1`: `F₁` has only the triple point `[1 : 1 : 1]`, so `S₁ = W₁`. -/
theorem fermatSingularPoints_one : fermatSingularPoints 1 1 = fermatGrid 1 := by
  ext P; simp [two_le_lineCount_fermatArrLines_iff le_rfl IsPrimitiveRoot.one]

/-- The diminished Fermat grid `Y_m = W_{2m} \ W_m`. -/
noncomputable def diminishedGrid (m : ℕ) : Set (ℙ ℂ (Fin 3 → ℂ)) :=
  fermatGrid (2 * m) \ fermatGrid m

/-- Definitional equation for `diminishedGrid`. -/
theorem diminishedGrid_def (m : ℕ) :
    diminishedGrid m = fermatGrid (2 * m) \ fermatGrid m := by rfl

/-- Characterization of membership in `diminishedGrid`. -/
@[simp] theorem mem_diminishedGrid_iff {m : ℕ} {P : ℙ ℂ (Fin 3 → ℂ)} :
    P ∈ diminishedGrid m ↔ P ∈ fermatGrid (2 * m) ∧ P ∉ fermatGrid m := by rfl

/-- The diminished Fermat point set `Z_m = Y_m ∪ X`. -/
noncomputable def diminishedPoints (m : ℕ) : Set (ℙ ℂ (Fin 3 → ℂ)) :=
  diminishedGrid m ∪ coordPoints

/-- Definitional equation for `diminishedPoints`. -/
theorem diminishedPoints_def (m : ℕ) :
    diminishedPoints m = diminishedGrid m ∪ coordPoints := by rfl

/-- Characterization of membership in `diminishedPoints`. -/
@[simp] theorem mem_diminishedPoints_iff {m : ℕ} {P : ℙ ℂ (Fin 3 → ℂ)} :
    P ∈ diminishedPoints m ↔ P ∈ diminishedGrid m ∨ P ∈ coordPoints := by rfl

/-- For `1 ≤ m`, `Z_m = S_{2m} \ W_m`. -/
theorem diminishedPoints_eq_fermatSingularPoints_sdiff {m : ℕ} (hm : 1 ≤ m) :
    diminishedPoints m = fermatSingularPoints (zetaM (2 * m)) (2 * m) \ fermatGrid m := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  rw [fermatSingularPoints_two_mul hm (isPrimitiveRoot_zetaM (mul_ne_zero (by decide) hm0)),
    Set.union_sdiff_distrib, (disjoint_fermatGrid_coordPoints hm0).symm.sdiff_eq_left,
    diminishedPoints_def, diminishedGrid_def]

private lemma vec_fermatGrid_ne_zero (ζ : ℂ) (a b : ℕ) :
    (![1, ζ ^ a, ζ ^ b] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)

private noncomputable def rootFin {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ^ m = 1) : Fin m :=
  have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  have hζ := isPrimitiveRoot_zetaM (Nat.pos_iff_ne_zero.mp hm)
  ⟨Classical.choose (hζ.eq_pow_of_pow_eq_one hz),
    (Classical.choose_spec (hζ.eq_pow_of_pow_eq_one hz)).1⟩

private lemma rootFin_spec {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ^ m = 1) :
    zetaM m ^ (rootFin hm hz : ℕ) = z :=
  have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  (Classical.choose_spec ((isPrimitiveRoot_zetaM (Nat.pos_iff_ne_zero.mp hm)).eq_pow_of_pow_eq_one
    hz)).2

private lemma rootFin_eq_of_eq {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ^ m = 1) (a : Fin m)
    (hza : z = zetaM m ^ (a : ℕ)) : rootFin hm hz = a := by
  have hζ := isPrimitiveRoot_zetaM (Nat.pos_iff_ne_zero.mp hm)
  exact Fin.ext (hζ.pow_inj (rootFin hm hz).isLt a.isLt ((rootFin_spec hm hz).trans hza))

private lemma rep_zero_ne_zero_of_mem_fermatGrid {m : ℕ} (hm0 : m ≠ 0) {P : ℙ ℂ (Fin 3 → ℂ)}
    (hP : P ∈ fermatGrid m) : P.rep 0 ≠ 0 := fun h0 ↦ by
  have hP' := mem_fermatGrid_iff.mp hP; rw [h0, zero_pow hm0] at hP'
  refine P.rep_ne_zero (funext fun i ↦ ?_)
  fin_cases i; exacts [h0, eq_zero_of_pow_eq_zero hP'.1.symm, eq_zero_of_pow_eq_zero hP'.2.symm]

/-- Explicit bijection `Fin m × Fin m ≃ fermatGrid m` for `1 ≤ m`. -/
noncomputable def fermatGridEquiv {m : ℕ} (hm : 1 ≤ m) : Fin m × Fin m ≃ fermatGrid m :=
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hζ : IsPrimitiveRoot (zetaM m) m := isPrimitiveRoot_zetaM hm0
  have hpow : ∀ k : Fin m, (zetaM m ^ (k : ℕ)) ^ m = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  { toFun := fun ⟨a, b⟩ ↦
      ⟨Projectivization.mk ℂ ![1, zetaM m ^ (a : ℕ), zetaM m ^ (b : ℕ)]
        (vec_fermatGrid_ne_zero _ _ _), by
        rw [mk_mem_fermatGrid_iff]; simp [one_pow, hpow]⟩
    invFun := fun ⟨P, hP⟩ ↦
      have hP' := mem_fermatGrid_iff.mp hP
      have h0 := rep_zero_ne_zero_of_mem_fermatGrid hm0 hP
      (rootFin hm (by rw [div_pow, (div_eq_one_iff_eq (pow_ne_zero m h0)).mpr hP'.1.symm]),
       rootFin hm (by rw [div_pow, (div_eq_one_iff_eq (pow_ne_zero m h0)).mpr hP'.2.symm]))
    left_inv := fun ⟨a, b⟩ ↦ by
      dsimp only; let v : Fin 3 → ℂ := ![1, zetaM m ^ (a : ℕ), zetaM m ^ (b : ℕ)]
      have hv : v ≠ 0 := vec_fermatGrid_ne_zero _ _ _
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
      have hr : ∀ i : Fin 3,
          (Projectivization.mk ℂ v hv).rep i / (Projectivization.mk ℂ v hv).rep 0 = v i :=
        fun i ↦ by
          have hi := congrFun hc.symm i; have h0 := congrFun hc.symm 0
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hi h0
          rw [hi, h0, show v 0 = 1 by rfl, mul_one, mul_div_cancel_left₀ _ c.ne_zero]
      exact Prod.ext (rootFin_eq_of_eq hm (by rw [hr 1]; exact hpow a) a (hr 1))
        (rootFin_eq_of_eq hm (by rw [hr 2]; exact hpow b) b (hr 2))
    right_inv := fun ⟨P, hP⟩ ↦ by
      ext1; dsimp only; have h0 := rep_zero_ne_zero_of_mem_fermatGrid hm0 hP
      (conv_rhs => rw [← P.mk_rep]); rw [Projectivization.mk_eq_mk_iff]
      refine ⟨(Units.mk0 (P.rep 0) h0)⁻¹, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [Units.smul_def, rootFin_spec] <;> field_simp [h0] }

/-- Evaluation of `fermatGridEquiv` at `(a, b)`. -/
theorem fermatGridEquiv_apply {m : ℕ} (hm : 1 ≤ m) (a b : Fin m)
    (h : (![1, zetaM m ^ (a : ℕ), zetaM m ^ (b : ℕ)] : Fin 3 → ℂ) ≠ 0) :
    (fermatGridEquiv hm (a, b) : ℙ ℂ (Fin 3 → ℂ)) =
      Projectivization.mk ℂ ![1, zetaM m ^ (a : ℕ), zetaM m ^ (b : ℕ)] h := by rfl

/-- For `1 ≤ m`, `fermatGrid m` is finite. -/
theorem fermatGrid_finite {m : ℕ} (hm : 1 ≤ m) : (fermatGrid m).Finite :=
  (Equiv.finite_iff (fermatGridEquiv hm)).mp inferInstance

/-- For `1 ≤ m`, `(fermatGrid m).ncard = m ^ 2`. -/
theorem fermatGrid_ncard {m : ℕ} (hm : 1 ≤ m) : (fermatGrid m).ncard = m ^ 2 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (fermatGridEquiv hm).symm, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- For `1 ≤ m`, `diminishedGrid m` is finite. -/
theorem diminishedGrid_finite {m : ℕ} (hm : 1 ≤ m) : (diminishedGrid m).Finite :=
  (fermatGrid_finite (by omega : 1 ≤ 2 * m)).sdiff

/-- For `1 ≤ m`, `(diminishedGrid m).ncard = 3 * m ^ 2`. -/
theorem diminishedGrid_ncard {m : ℕ} (hm : 1 ≤ m) : (diminishedGrid m).ncard = 3 * m ^ 2 := by
  have hadd := Set.ncard_sdiff_add_ncard_of_subset (fermatGrid_subset_two_mul m)
    (fermatGrid_finite (by omega : 1 ≤ 2 * m))
  rw [← diminishedGrid_def, fermatGrid_ncard hm, fermatGrid_ncard (by omega : 1 ≤ 2 * m)] at hadd
  nlinarith

/-- In particular, `Y = diminishedGrid 3` has `27` points. -/
theorem diminishedGrid_three_ncard : (diminishedGrid 3).ncard = 27 := by
  simpa using diminishedGrid_ncard (by decide : 1 ≤ 3)

/-- For `1 ≤ m`, `diminishedPoints m` is finite. -/
theorem diminishedPoints_finite {m : ℕ} (hm : 1 ≤ m) : (diminishedPoints m).Finite :=
  (diminishedGrid_finite hm).union coordPoints_finite

/-- For `1 ≤ m`, `(diminishedPoints m).ncard = 3 * m ^ 2 + 3`. -/
theorem diminishedPoints_ncard {m : ℕ} (hm : 1 ≤ m) :
    (diminishedPoints m).ncard = 3 * m ^ 2 + 3 := by
  have hdisj : Disjoint (diminishedGrid m) coordPoints :=
    (disjoint_fermatGrid_coordPoints (by omega)).mono_left Set.sdiff_subset
  rw [diminishedPoints_def, Set.ncard_union_eq hdisj (diminishedGrid_finite hm)
    coordPoints_finite, diminishedGrid_ncard hm, coordPoints_ncard]

/-- In particular, `Z = diminishedPoints 3` has `30` points. -/
theorem diminishedPoints_three_ncard : (diminishedPoints 3).ncard = 30 := by
  simpa using diminishedPoints_ncard (by decide : 1 ≤ 3)

/-! ### 4. Ideal generators and dual curve polynomials -/

section GenericPolynomials

variable (R : Type*) [CommRing R]

private lemma isHomogeneous_X_pow (i : Fin 3) (d : ℕ) :
    (X i ^ d : MvPolynomial (Fin 3) R).IsHomogeneous d := by
  simpa [one_mul] using (isHomogeneous_X R i).pow d

/-- The three degree-`2m` generators `f₁, f₂, f₃` of `I(Y_m)` over a commutative ring `R`. -/
noncomputable def yGenPolyR (m : ℕ) (k : Fin 3) : MvPolynomial (Fin 3) R :=
  ![X 0 ^ (2 * m) - X 1 ^ (2 * m), X 0 ^ (2 * m) - X 2 ^ (2 * m),
    (X 0 ^ m + X 2 ^ m) * (X 1 ^ m + X 2 ^ m)] k

/-- Definitional vector formula for `yGenPolyR`. -/
theorem yGenPolyR_def (m : ℕ) : yGenPolyR R m =
    ![X 0 ^ (2 * m) - X 1 ^ (2 * m), X 0 ^ (2 * m) - X 2 ^ (2 * m),
      (X 0 ^ m + X 2 ^ m) * (X 1 ^ m + X 2 ^ m)] := by rfl

/-- Each `yGenPolyR R m k` is homogeneous of degree `2 * m`. -/
theorem yGenPolyR_isHomogeneous (m : ℕ) (k : Fin 3) : (yGenPolyR R m k).IsHomogeneous (2 * m) := by
  have hP := isHomogeneous_X_pow R
  fin_cases k <;> dsimp [yGenPolyR]
  exacts [(hP 0 _).sub (hP 1 _), (hP 0 _).sub (hP 2 _),
    by rw [show 2 * m = m + m by omega]; exact ((hP 0 m).add (hP 2 m)).mul ((hP 1 m).add (hP 2 m))]

/-- The six degree-`(2m + 1)` generators `h₁, ..., h₆` of `I(Z_m)` over a commutative ring `R`. -/
noncomputable def zGenPolyR (m : ℕ) (k : Fin 6) : MvPolynomial (Fin 3) R :=
  ![X 0 * (X 1 ^ (2 * m) - X 2 ^ (2 * m)),
    X 1 * (X 0 ^ (2 * m) - X 2 ^ (2 * m)),
    X 2 * (X 0 ^ m + X 1 ^ m) * (X 1 ^ m + X 2 ^ m),
    X 2 * (X 0 ^ m + X 1 ^ m) * (X 0 ^ m + X 2 ^ m),
    X 1 * (X 0 ^ m + X 2 ^ m) * (X 1 ^ m + X 2 ^ m),
    X 0 * (X 0 ^ m + X 2 ^ m) * (X 1 ^ m + X 2 ^ m)] k

/-- Definitional vector formula for `zGenPolyR`. -/
theorem zGenPolyR_def (m : ℕ) : zGenPolyR R m =
    ![X 0 * (X 1 ^ (2 * m) - X 2 ^ (2 * m)),
      X 1 * (X 0 ^ (2 * m) - X 2 ^ (2 * m)),
      X 2 * (X 0 ^ m + X 1 ^ m) * (X 1 ^ m + X 2 ^ m),
      X 2 * (X 0 ^ m + X 1 ^ m) * (X 0 ^ m + X 2 ^ m),
      X 1 * (X 0 ^ m + X 2 ^ m) * (X 1 ^ m + X 2 ^ m),
      X 0 * (X 0 ^ m + X 2 ^ m) * (X 1 ^ m + X 2 ^ m)] := by rfl

/-- Each `zGenPolyR R m k` is homogeneous of degree `2 * m + 1`. -/
theorem zGenPolyR_isHomogeneous (m : ℕ) (k : Fin 6) :
    (zGenPolyR R m k).IsHomogeneous (2 * m + 1) := by
  have hX := @isHomogeneous_X (Fin 3) R _; have hP := isHomogeneous_X_pow R
  have hd1 : 2 * m + 1 = 1 + 2 * m := by omega
  have hd2 : 2 * m + 1 = 1 + m + m := by omega
  fin_cases k <;> dsimp [zGenPolyR]
  exacts [hd1 ▸ (hX 0).mul ((hP 1 _).sub (hP 2 _)), hd1 ▸ (hX 1).mul ((hP 0 _).sub (hP 2 _)),
    hd2 ▸ ((hX 2).mul ((hP 0 m).add (hP 1 m))).mul ((hP 1 m).add (hP 2 m)),
    hd2 ▸ ((hX 2).mul ((hP 0 m).add (hP 1 m))).mul ((hP 0 m).add (hP 2 m)),
    hd2 ▸ ((hX 1).mul ((hP 0 m).add (hP 2 m))).mul ((hP 1 m).add (hP 2 m)),
    hd2 ▸ ((hX 0).mul ((hP 0 m).add (hP 2 m))).mul ((hP 1 m).add (hP 2 m))]

/-- The six degree-`(2m - 1)` dual linear-system generators `u₁, ..., u₆` over `R`. -/
noncomputable def dualGenPolyR (m : ℕ) (k : Fin 6) : MvPolynomial (Fin 3) R :=
  ![X 0 ^ (m - 1) * (C ((2 * m - 1 : ℕ) : R) * X 2 ^ m - X 0 ^ m),
    X 1 ^ (m - 1) * (X 1 ^ m - C ((2 * m - 1 : ℕ) : R) * X 2 ^ m),
    X 2 ^ (m - 1) * (X 2 ^ m - C ((2 * m - 1 : ℕ) : R) * X 0 ^ m),
    X 2 ^ (m - 1) * (C ((2 * m - 1 : ℕ) : R) * X 1 ^ m - X 2 ^ m),
    C ((2 * m - 1 : ℕ) : R) * X 1 ^ (m - 1) * (X 0 ^ m - X 2 ^ m),
    C ((2 * m - 1 : ℕ) : R) * X 0 ^ (m - 1) * (X 2 ^ m - X 1 ^ m)] k

/-- Definitional vector formula for `dualGenPolyR`. -/
theorem dualGenPolyR_def (m : ℕ) : dualGenPolyR R m =
    ![X 0 ^ (m - 1) * (C ((2 * m - 1 : ℕ) : R) * X 2 ^ m - X 0 ^ m),
      X 1 ^ (m - 1) * (X 1 ^ m - C ((2 * m - 1 : ℕ) : R) * X 2 ^ m),
      X 2 ^ (m - 1) * (X 2 ^ m - C ((2 * m - 1 : ℕ) : R) * X 0 ^ m),
      X 2 ^ (m - 1) * (C ((2 * m - 1 : ℕ) : R) * X 1 ^ m - X 2 ^ m),
      C ((2 * m - 1 : ℕ) : R) * X 1 ^ (m - 1) * (X 0 ^ m - X 2 ^ m),
      C ((2 * m - 1 : ℕ) : R) * X 0 ^ (m - 1) * (X 2 ^ m - X 1 ^ m)] := by rfl

/-- Each `dualGenPolyR R m k` is homogeneous of degree `2 * m - 1` (in particular for `1 ≤ m`). -/
theorem dualGenPolyR_isHomogeneous (m : ℕ) (k : Fin 6) :
    (dualGenPolyR R m k).IsHomogeneous (2 * m - 1) := by
  have hP := isHomogeneous_X_pow R; rw [show 2 * m - 1 = (m - 1) + m by omega]
  fin_cases k <;> dsimp [dualGenPolyR]
  exacts [(hP 0 (m - 1)).mul (((hP 2 m).C_mul _).sub (hP 0 m)),
    (hP 1 (m - 1)).mul ((hP 1 m).sub ((hP 2 m).C_mul _)),
    (hP 2 (m - 1)).mul ((hP 2 m).sub ((hP 0 m).C_mul _)),
    (hP 2 (m - 1)).mul (((hP 1 m).C_mul _).sub (hP 2 m)),
    ((hP 1 (m - 1)).C_mul _).mul ((hP 0 m).sub (hP 2 m)),
    ((hP 0 (m - 1)).C_mul _).mul ((hP 2 m).sub (hP 1 m))]

/-- The unexpected curve polynomial `γ_{m, v}(x) = ∑ k, u_k(v) h_k(x)` over `R`. -/
noncomputable def unexpectedCurvePolyR (m : ℕ) (v : Fin 3 → R) : MvPolynomial (Fin 3) R :=
  ∑ k : Fin 6, C (eval v (dualGenPolyR R m k)) * zGenPolyR R m k

/-- Definitional equation for `unexpectedCurvePolyR`. -/
theorem unexpectedCurvePolyR_def (m : ℕ) (v : Fin 3 → R) : unexpectedCurvePolyR R m v =
    ∑ k : Fin 6, C (eval v (dualGenPolyR R m k)) * zGenPolyR R m k := by rfl

/-- `unexpectedCurvePolyR R m v` is homogeneous of degree `2 * m + 1`. -/
theorem unexpectedCurvePolyR_isHomogeneous (m : ℕ) (v : Fin 3 → R) :
    (unexpectedCurvePolyR R m v).IsHomogeneous (2 * m + 1) := by
  rw [unexpectedCurvePolyR_def]
  exact IsHomogeneous.sum Finset.univ _ _ fun k _ ↦ (zGenPolyR_isHomogeneous R m k).C_mul _

/-- The 9-term BMSS dual polynomial `γ_{m, Q}(a, b, c)` over `R`. -/
noncomputable def bmssDualPolyR (m : ℕ) (w : Fin 3 → R) : MvPolynomial (Fin 3) R :=
  C (w 0 * (w 2 ^ (2 * m) - w 1 ^ (2 * m))) * X 0 ^ (2 * m - 1) +
    C (w 1 * (w 0 ^ (2 * m) - w 2 ^ (2 * m))) * X 1 ^ (2 * m - 1) +
    C (w 2 * (w 1 ^ (2 * m) - w 0 ^ (2 * m))) * X 2 ^ (2 * m - 1) +
    C (((2 * m - 1 : ℕ) : R) * w 1 * (w 0 ^ m + w 2 ^ m) * (w 1 ^ m + w 2 ^ m)) *
      X 0 ^ m * X 1 ^ (m - 1) -
    C (((2 * m - 1 : ℕ) : R) * w 0 * (w 0 ^ m + w 2 ^ m) * (w 1 ^ m + w 2 ^ m)) *
      X 0 ^ (m - 1) * X 1 ^ m -
    C (((2 * m - 1 : ℕ) : R) * w 2 * (w 0 ^ m + w 1 ^ m) * (w 2 ^ m + w 1 ^ m)) *
      X 0 ^ m * X 2 ^ (m - 1) +
    C (((2 * m - 1 : ℕ) : R) * w 0 * (w 0 ^ m + w 1 ^ m) * (w 2 ^ m + w 1 ^ m)) *
      X 0 ^ (m - 1) * X 2 ^ m +
    C (((2 * m - 1 : ℕ) : R) * w 2 * (w 0 ^ m + w 1 ^ m) * (w 0 ^ m + w 2 ^ m)) *
      X 1 ^ m * X 2 ^ (m - 1) -
    C (((2 * m - 1 : ℕ) : R) * w 1 * (w 0 ^ m + w 1 ^ m) * (w 0 ^ m + w 2 ^ m)) *
      X 1 ^ (m - 1) * X 2 ^ m

/-- Definitional equation for `bmssDualPolyR`. -/
theorem bmssDualPolyR_def (m : ℕ) (w : Fin 3 → R) : bmssDualPolyR R m w =
    C (w 0 * (w 2 ^ (2 * m) - w 1 ^ (2 * m))) * X 0 ^ (2 * m - 1) +
      C (w 1 * (w 0 ^ (2 * m) - w 2 ^ (2 * m))) * X 1 ^ (2 * m - 1) +
      C (w 2 * (w 1 ^ (2 * m) - w 0 ^ (2 * m))) * X 2 ^ (2 * m - 1) +
      C (((2 * m - 1 : ℕ) : R) * w 1 * (w 0 ^ m + w 2 ^ m) * (w 1 ^ m + w 2 ^ m)) *
        X 0 ^ m * X 1 ^ (m - 1) -
      C (((2 * m - 1 : ℕ) : R) * w 0 * (w 0 ^ m + w 2 ^ m) * (w 1 ^ m + w 2 ^ m)) *
        X 0 ^ (m - 1) * X 1 ^ m -
      C (((2 * m - 1 : ℕ) : R) * w 2 * (w 0 ^ m + w 1 ^ m) * (w 2 ^ m + w 1 ^ m)) *
        X 0 ^ m * X 2 ^ (m - 1) +
      C (((2 * m - 1 : ℕ) : R) * w 0 * (w 0 ^ m + w 1 ^ m) * (w 2 ^ m + w 1 ^ m)) *
        X 0 ^ (m - 1) * X 2 ^ m +
      C (((2 * m - 1 : ℕ) : R) * w 2 * (w 0 ^ m + w 1 ^ m) * (w 0 ^ m + w 2 ^ m)) *
        X 1 ^ m * X 2 ^ (m - 1) -
      C (((2 * m - 1 : ℕ) : R) * w 1 * (w 0 ^ m + w 1 ^ m) * (w 0 ^ m + w 2 ^ m)) *
        X 1 ^ (m - 1) * X 2 ^ m := by rfl

private lemma isHomogeneous_C_mul_pow_mul_pow (c : R) (i j : Fin 3) (a b d : ℕ)
    (h : a + b = d) : (C c * X i ^ a * X j ^ b).IsHomogeneous d := by
  subst h; exact ((isHomogeneous_X_pow R i a).C_mul c).mul (isHomogeneous_X_pow R j b)

/-- `bmssDualPolyR R m w` is homogeneous of degree `2 * m - 1` (in particular for `1 ≤ m`). -/
theorem bmssDualPolyR_isHomogeneous (m : ℕ) (w : Fin 3 → R) :
    (bmssDualPolyR R m w).IsHomogeneous (2 * m - 1) := by
  have h1 : m + (m - 1) = 2 * m - 1 := by omega
  have h2 : (m - 1) + m = 2 * m - 1 := by omega
  have hH := isHomogeneous_C_mul_pow_mul_pow R; rw [bmssDualPolyR_def]
  exact (((((((((isHomogeneous_X_pow R 0 (2 * m - 1)).C_mul _).add
    ((isHomogeneous_X_pow R 1 (2 * m - 1)).C_mul _)).add
    ((isHomogeneous_X_pow R 2 (2 * m - 1)).C_mul _)).add (hH _ 0 1 m (m - 1) _ h1)).sub
    (hH _ 0 1 (m - 1) m _ h2)).sub (hH _ 0 2 m (m - 1) _ h1)).add
    (hH _ 0 2 (m - 1) m _ h2)).add (hH _ 1 2 m (m - 1) _ h1)).sub (hH _ 1 2 (m - 1) m _ h2)

/-- BMSS duality identity: evaluating `unexpectedCurvePolyR R m v` at `w` equals evaluating
`bmssDualPolyR R m w` at `v`. -/
theorem eval_unexpectedCurvePolyR_eq_eval_bmssDualPolyR (m : ℕ) (v w : Fin 3 → R) :
    eval w (unexpectedCurvePolyR R m v) = eval v (bmssDualPolyR R m w) := by
  rw [unexpectedCurvePolyR_def, bmssDualPolyR_def, Fin.sum_univ_six]
  dsimp [dualGenPolyR, zGenPolyR]; simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [show 2 * m - 1 = (m - 1) + m by omega, show 2 * m = m + m by omega]
    simp only [pow_add]; ring

end GenericPolynomials

/-- The three degree-`2m` generators `f₁, f₂, f₃` of `I(Y_m)` in `ℂ[X₀, X₁, X₂]`. -/
noncomputable def yGenPoly (m : ℕ) : Fin 3 → MvPolynomial (Fin 3) ℂ := yGenPolyR ℂ m

/-- Definitional equation for `yGenPoly`. -/
theorem yGenPoly_def (m : ℕ) : yGenPoly m = yGenPolyR ℂ m := by rfl

/-- Componentwise reduction of `yGenPoly` to `yGenPolyR ℂ`. -/
@[simp] theorem yGenPoly_apply (m : ℕ) (k : Fin 3) : yGenPoly m k = yGenPolyR ℂ m k := by rfl

/-- Each `yGenPoly m k` is homogeneous of degree `2 * m`. -/
theorem yGenPoly_isHomogeneous (m : ℕ) (k : Fin 3) : (yGenPoly m k).IsHomogeneous (2 * m) :=
  yGenPolyR_isHomogeneous ℂ m k

/-- The six degree-`(2m + 1)` generators `h₁, ..., h₆` of `I(Z_m)` in `ℂ[X₀, X₁, X₂]`. -/
noncomputable def zGenPoly (m : ℕ) : Fin 6 → MvPolynomial (Fin 3) ℂ := zGenPolyR ℂ m

/-- Definitional equation for `zGenPoly`. -/
theorem zGenPoly_def (m : ℕ) : zGenPoly m = zGenPolyR ℂ m := by rfl

/-- Componentwise reduction of `zGenPoly` to `zGenPolyR ℂ`. -/
@[simp] theorem zGenPoly_apply (m : ℕ) (k : Fin 6) : zGenPoly m k = zGenPolyR ℂ m k := by rfl

/-- Each `zGenPoly m k` is homogeneous of degree `2 * m + 1`. -/
theorem zGenPoly_isHomogeneous (m : ℕ) (k : Fin 6) : (zGenPoly m k).IsHomogeneous (2 * m + 1) :=
  zGenPolyR_isHomogeneous ℂ m k

/-- The six degree-`(2m - 1)` dual linear-system generators `u₁, ..., u₆` in `ℂ[X₀, X₁, X₂]`. -/
noncomputable def dualGenPoly (m : ℕ) : Fin 6 → MvPolynomial (Fin 3) ℂ := dualGenPolyR ℂ m

/-- Definitional equation for `dualGenPoly`. -/
theorem dualGenPoly_def (m : ℕ) : dualGenPoly m = dualGenPolyR ℂ m := by rfl

/-- Componentwise reduction of `dualGenPoly` to `dualGenPolyR ℂ`. -/
@[simp] theorem dualGenPoly_apply (m : ℕ) (k : Fin 6) :
    dualGenPoly m k = dualGenPolyR ℂ m k := by rfl

/-- Each `dualGenPoly m k` is homogeneous of degree `2 * m - 1` (in particular for `1 ≤ m`). -/
theorem dualGenPoly_isHomogeneous (m : ℕ) (k : Fin 6) :
    (dualGenPoly m k).IsHomogeneous (2 * m - 1) := dualGenPolyR_isHomogeneous ℂ m k

/-- The unexpected curve polynomial `γ_{m, P}(x) = ∑ k, u_k(P) h_k(x)` in `ℂ[X₀, X₁, X₂]`. -/
noncomputable def unexpectedCurvePoly (m : ℕ) (v : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ k : Fin 6, C (eval v (dualGenPoly m k)) * zGenPoly m k

/-- Definitional equation for `unexpectedCurvePoly`. -/
theorem unexpectedCurvePoly_def (m : ℕ) (v : Fin 3 → ℂ) :
    unexpectedCurvePoly m v = ∑ k : Fin 6, C (eval v (dualGenPoly m k)) * zGenPoly m k := by rfl

/-- `unexpectedCurvePoly m v` equals `unexpectedCurvePolyR ℂ m v`. -/
theorem unexpectedCurvePoly_eq_unexpectedCurvePolyR (m : ℕ) (v : Fin 3 → ℂ) :
    unexpectedCurvePoly m v = unexpectedCurvePolyR ℂ m v := by rfl

/-- `unexpectedCurvePoly m v` is homogeneous of degree `2 * m + 1`. -/
theorem unexpectedCurvePoly_isHomogeneous (m : ℕ) (v : Fin 3 → ℂ) :
    (unexpectedCurvePoly m v).IsHomogeneous (2 * m + 1) := unexpectedCurvePolyR_isHomogeneous ℂ m v

/-- The explicit 9-term BMSS dual polynomial `γ_{m, Q}(a, b, c)` in `ℂ[X₀, X₁, X₂]`. -/
noncomputable def bmssDualPoly (m : ℕ) (w : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  bmssDualPolyR ℂ m w

/-- Definitional equation for `bmssDualPoly`. -/
theorem bmssDualPoly_def (m : ℕ) (w : Fin 3 → ℂ) :
    bmssDualPoly m w = bmssDualPolyR ℂ m w := by rfl

/-- `bmssDualPoly m w` is homogeneous of degree `2 * m - 1` (in particular for `1 ≤ m`). -/
theorem bmssDualPoly_isHomogeneous (m : ℕ) (w : Fin 3 → ℂ) :
    (bmssDualPoly m w).IsHomogeneous (2 * m - 1) := bmssDualPolyR_isHomogeneous ℂ m w

/-- BMSS duality identity over `ℂ`:
`eval w (unexpectedCurvePoly m v) = eval v (bmssDualPoly m w)`. -/
theorem eval_unexpectedCurvePoly_eq_eval_bmssDualPoly (m : ℕ) (v w : Fin 3 → ℂ) :
    eval w (unexpectedCurvePoly m v) = eval v (bmssDualPoly m w) :=
  eval_unexpectedCurvePolyR_eq_eval_bmssDualPolyR ℂ m v w

end Papers.arxiv_2003_02596
