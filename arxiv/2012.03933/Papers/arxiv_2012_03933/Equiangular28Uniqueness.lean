module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2012_03933.LineSystemIsometry
public import Papers.arxiv_2012_03933.LineSystems
public import Papers.arxiv_2012_03933.ProjectiveLines
public import Papers.arxiv_2012_03933.RootLineSystems
public import Papers.arxiv_2012_03933.SchlafliUniqueness
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Minuscule.E7

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Papers.arxiv_2012_03933.StronglyRegularModels
import Papers.arxiv_2012_03933.StronglyRegularUniqueness
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.CosetMinimum

/-!
# Icosahedron Lines, the 28 Equiangular Lines of `E₇`, Uniqueness, and Acute Coweights

Formalizes the Gerzon-bound equiangular line results from Section 2 and Remark 4.2 of Benjamin
Nasmith's *An Exceptional Combinatorial Sequence and Standard Model Particles*
(`arXiv:2012.03933`):

1. **Icosahedron in `ℝ³` (`icosahedronLines`)**: `6` equiangular lines at cosine `1 / √5`
   saturating Gerzon's bound `3 * 4 / 2 = 6` (`icosahedronLines_card`,
   `icosahedronLines_isEquiangularWith`, `icosahedronLines_hits_gerzon`).
2. **`E₇` minuscule dual vectors (`e7DualVec`, `e7EquiangularLines`)**: realization of the
   `56` minuscule weights `typeE₇MinusculeDual` as `28` equiangular lines in `ℝ⁷` with cosine
   `1 / 3` saturating Gerzon's bound `7 * 8 / 2 = 28` (`e7EquiangularLines_card`,
   `e7EquiangularLines_isEquiangularWith`, `e7EquiangularLines_hits_gerzon`).
3. **Uniqueness at `(d, n) = (7, 28)` (`equiangular_28_in_dim7_unique`)**: every `28`-line
   equiangular system `S` in a `7`-dimensional real inner product space has common cosine `1 / 3`,
   yields a descendant graph of type `srg(27, 10, 1, 5)` (fixing its `toTwoGraph` class via
   `schlafliGraph`), and is line-system isometric to `e7EquiangularLines`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace
open Projectivization (mk)
open Finset SimpleGraph TauCeti.IntegralLattice TauCeti.DynkinType

/-! ### 1. Six Equiangular Axes of an Icosahedron in `ℝ³` -/

section Icosahedron

/-- The golden ratio `(1 + √5) / 2` appearing in icosahedron axis coordinates. -/
noncomputable def icosahedronPhi : ℝ := (1 + Real.sqrt 5) / 2

theorem icosahedronPhi_def : icosahedronPhi = (1 + Real.sqrt 5) / 2 := by rfl

private lemma icosahedronPhi_sq : icosahedronPhi ^ 2 = icosahedronPhi + 1 := by
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  dsimp only [icosahedronPhi]; ring_nf; rw [show Real.sqrt 5 ^ 2 = 5 by nlinarith]; ring

private lemma icosahedronPhi_div_one_add_sq :
    icosahedronPhi / (1 + icosahedronPhi ^ 2) = 1 / Real.sqrt 5 := by
  have hs5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : 1 + icosahedronPhi ^ 2 = icosahedronPhi * Real.sqrt 5 := by
    rw [icosahedronPhi_sq]; dsimp only [icosahedronPhi]; nlinarith
  have hphi0 : icosahedronPhi ≠ 0 := by
    dsimp only [icosahedronPhi]
    have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num); positivity
  rw [h1]; field_simp

/-- Six spanning vectors along the symmetry axes of a regular icosahedron in `ℝ³`. -/
noncomputable def icosahedronVec (i : Fin 6) : EuclideanSpace ℝ (Fin 3) := match i with
  | 0 => WithLp.toLp 2 ![0, 1, icosahedronPhi]
  | 1 => WithLp.toLp 2 ![0, -1, icosahedronPhi]
  | 2 => WithLp.toLp 2 ![1, icosahedronPhi, 0]
  | 3 => WithLp.toLp 2 ![-1, icosahedronPhi, 0]
  | 4 => WithLp.toLp 2 ![icosahedronPhi, 0, 1]
  | 5 => WithLp.toLp 2 ![icosahedronPhi, 0, -1]

theorem icosahedronVec_def : icosahedronVec = fun i : Fin 6 ↦ match i with
    | 0 => WithLp.toLp 2 ![0, 1, icosahedronPhi]
    | 1 => WithLp.toLp 2 ![0, -1, icosahedronPhi]
    | 2 => WithLp.toLp 2 ![1, icosahedronPhi, 0]
    | 3 => WithLp.toLp 2 ![-1, icosahedronPhi, 0]
    | 4 => WithLp.toLp 2 ![icosahedronPhi, 0, 1]
    | 5 => WithLp.toLp 2 ![icosahedronPhi, 0, -1] := by rfl

theorem icosahedronVec_norm_sq (i : Fin 6) : ‖icosahedronVec i‖ ^ 2 = 1 + icosahedronPhi ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp [icosahedronVec, Fin.sum_univ_three] <;> ring

theorem icosahedronVec_norm (i : Fin 6) :
    ‖icosahedronVec i‖ = Real.sqrt (1 + icosahedronPhi ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), icosahedronVec_norm_sq]

theorem icosahedronVec_ne_zero (i : Fin 6) : icosahedronVec i ≠ 0 := by
  intro h0
  have hsq := icosahedronVec_norm_sq i
  rw [h0, _root_.norm_zero, zero_pow (by decide)] at hsq
  nlinarith [sq_nonneg icosahedronPhi]

theorem icosahedronVec_abs_inner {i j : Fin 6} (hij : i ≠ j) :
    |⟪icosahedronVec i, icosahedronVec j⟫_ℝ| = icosahedronPhi := by
  have hphi_pos : 0 < icosahedronPhi := by
    dsimp only [icosahedronPhi]
    have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num); positivity
  have h2 : icosahedronPhi ^ 2 - 1 = icosahedronPhi := by linarith [icosahedronPhi_sq]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  all_goals simp only [icosahedronVec, star_trivial, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  all_goals first
    | (rw [show (0 : ℝ) * 0 + 1 * -1 + icosahedronPhi * icosahedronPhi =
        icosahedronPhi ^ 2 - 1 by ring, h2, abs_of_pos hphi_pos])
    | (rw [show (0 : ℝ) * 0 + -1 * 1 + icosahedronPhi * icosahedronPhi =
        icosahedronPhi ^ 2 - 1 by ring, h2, abs_of_pos hphi_pos])
    | (rw [show (1 : ℝ) * -1 + icosahedronPhi * icosahedronPhi + 0 * 0 =
        icosahedronPhi ^ 2 - 1 by ring, h2, abs_of_pos hphi_pos])
    | (rw [show (-1 : ℝ) * 1 + icosahedronPhi * icosahedronPhi + 0 * 0 =
        icosahedronPhi ^ 2 - 1 by ring, h2, abs_of_pos hphi_pos])
    | (rw [show icosahedronPhi * icosahedronPhi + 0 * 0 + 1 * -1 =
        icosahedronPhi ^ 2 - 1 by ring, h2, abs_of_pos hphi_pos])
    | (rw [show icosahedronPhi * icosahedronPhi + 0 * 0 + -1 * 1 =
        icosahedronPhi ^ 2 - 1 by ring, h2, abs_of_pos hphi_pos])
    | (rw [show (0 : ℝ) * 1 + 1 * icosahedronPhi + icosahedronPhi * 0 = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show (0 : ℝ) * -1 + 1 * icosahedronPhi + icosahedronPhi * 0 = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show (0 : ℝ) * icosahedronPhi + 1 * 0 + icosahedronPhi * 1 = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show (0 : ℝ) * icosahedronPhi + 1 * 0 + icosahedronPhi * -1 = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show (0 : ℝ) * 1 + -1 * icosahedronPhi + icosahedronPhi * 0 = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show (0 : ℝ) * -1 + -1 * icosahedronPhi + icosahedronPhi * 0 = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show (0 : ℝ) * icosahedronPhi + -1 * 0 + icosahedronPhi * 1 = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show (0 : ℝ) * icosahedronPhi + -1 * 0 + icosahedronPhi * -1 = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show (1 : ℝ) * 0 + icosahedronPhi * 1 + 0 * icosahedronPhi = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show (1 : ℝ) * 0 + icosahedronPhi * -1 + 0 * icosahedronPhi = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show (1 : ℝ) * icosahedronPhi + icosahedronPhi * 0 + 0 * 1 = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show (1 : ℝ) * icosahedronPhi + icosahedronPhi * 0 + 0 * -1 = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show (-1 : ℝ) * 0 + icosahedronPhi * 1 + 0 * icosahedronPhi = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show (-1 : ℝ) * 0 + icosahedronPhi * -1 + 0 * icosahedronPhi = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show (-1 : ℝ) * icosahedronPhi + icosahedronPhi * 0 + 0 * 1 = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show (-1 : ℝ) * icosahedronPhi + icosahedronPhi * 0 + 0 * -1 = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show icosahedronPhi * 0 + 0 * 1 + 1 * icosahedronPhi = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show icosahedronPhi * 0 + 0 * -1 + 1 * icosahedronPhi = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show icosahedronPhi * 1 + 0 * icosahedronPhi + 1 * 0 = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show icosahedronPhi * -1 + 0 * icosahedronPhi + 1 * 0 = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show icosahedronPhi * 0 + 0 * 1 + -1 * icosahedronPhi = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show icosahedronPhi * 0 + 0 * -1 + -1 * icosahedronPhi = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])
    | (rw [show icosahedronPhi * 1 + 0 * icosahedronPhi + -1 * 0 = icosahedronPhi by ring,
        abs_of_pos hphi_pos])
    | (rw [show icosahedronPhi * -1 + 0 * icosahedronPhi + -1 * 0 = -icosahedronPhi by ring,
        abs_neg, abs_of_pos hphi_pos])

/-- The six equiangular symmetry axes of a regular icosahedron in `ℝ³`. -/
noncomputable def icosahedronLines : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 3))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin 3)))
  Finset.univ.image fun i : Fin 6 ↦ mk ℝ (icosahedronVec i) (icosahedronVec_ne_zero i)

theorem icosahedronLines_card : icosahedronLines.card = 6 := by
  classical
  change (Finset.univ.image fun i : Fin 6 ↦
    mk ℝ (icosahedronVec i) (icosahedronVec_ne_zero i)).card = 6
  rw [Finset.card_image_of_injective _ fun i j h ↦ by_contra fun hij ↦ ?_, Finset.card_fin]
  have hcos := (lineCosine_eq_one_iff _ _).mpr h
  rw [lineCosine_mk, icosahedronVec_abs_inner hij, icosahedronVec_norm, icosahedronVec_norm,
    Real.mul_self_sqrt (by positivity), icosahedronPhi_div_one_add_sq] at hcos
  have h5 : (1 : ℝ) = Real.sqrt 5 := by
    have : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp at hcos; exact hcos
  have hsq : (1 : ℝ) ^ 2 = Real.sqrt 5 ^ 2 := congrArg (· ^ 2) h5
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

theorem icosahedronLines_isEquiangularWith :
    IsEquiangularWith icosahedronLines (1 / Real.sqrt 5) := by
  classical
  refine (isEquiangularWith_iff _ _).mpr ⟨by positivity, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  rcases Finset.mem_image.mp hl₁ with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hl₂ with ⟨j, _, rfl⟩
  have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
  rw [lineCosine_mk, icosahedronVec_abs_inner hij, icosahedronVec_norm, icosahedronVec_norm,
    Real.mul_self_sqrt (by positivity), icosahedronPhi_div_one_add_sq]

theorem icosahedronLines_hits_gerzon :
    icosahedronLines.card = Nat.choose (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) 2 := by
  rw [icosahedronLines_card, finrank_euclideanSpace_fin]; decide

end Icosahedron

/-! ### 2. The 28 Equiangular Lines of `E₇` Minuscule Weights -/

section E7Equiangular

private lemma typeE₇Form_eq_ofGramMatrix (x y : Fin 7 → ℚ) :
    typeE₇RootLattice.form x y =
      ∑ i, x i * ∑ j, ((CartanMatrix.E 7 i j : ℤ) : ℚ) * y j := by
  have hspan (v : Fin 7 → ℚ) : v = ∑ i : Fin 7, v i • typeE₇SimpleRoot i := by
    ext j; simp [typeE₇SimpleRoot_apply]
  conv_lhs => rw [hspan x, hspan y]
  simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
    form_typeE₇SimpleRoot_typeE₇SimpleRoot]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsymm := congrFun (congrFun (CartanMatrix.E_isSymm 7) j) i
  simp only [Matrix.transpose_apply] at hsymm
  rw [hsymm]; ring

/-- Realization of the `56` minuscule weights `typeE₇MinusculeDual` in `ℝ⁷`. -/
noncomputable def e7DualVec (a : Fin 56) : EuclideanSpace ℝ (Fin 7) :=
  rootEuclideanMap .E7 TauCeti.DynkinType.isSimplyLaced_E7
    (fun j : Fin TauCeti.DynkinType.E7.rank ↦
      ((typeE₇MinusculeDual a : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ))

theorem e7DualVec_def : e7DualVec = fun a : Fin 56 ↦
    rootEuclideanMap .E7 TauCeti.DynkinType.isSimplyLaced_E7
      (fun j : Fin TauCeti.DynkinType.E7.rank ↦
        ((typeE₇MinusculeDual a : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ)) := by rfl

theorem e7DualVec_inner_eq_form (a b : Fin 56) :
    ⟪e7DualVec a, e7DualVec b⟫_ℝ =
      (typeE₇RootLattice.form (typeE₇MinusculeDual a) (typeE₇MinusculeDual b) : ℝ) := by
  have hinner := rootEuclideanMap_inner .E7 TauCeti.DynkinType.isSimplyLaced_E7
    (fun j : Fin TauCeti.DynkinType.E7.rank ↦
      ((typeE₇MinusculeDual a : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ))
    (fun j : Fin TauCeti.DynkinType.E7.rank ↦
      ((typeE₇MinusculeDual b : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ))
  change ⟪e7DualVec a, e7DualVec b⟫_ℝ = _ at hinner
  rw [hinner, typeE₇Form_eq_ofGramMatrix]
  push_cast
  simp only [dotProduct, Matrix.mulVec, TauCeti.DynkinType.cartanMatrix_E7]
  rfl

@[simp] theorem e7DualVec_norm_sq (a : Fin 56) : ‖e7DualVec a‖ ^ 2 = 3 / 2 := by
  rw [sq, ← real_inner_self_eq_norm_mul_norm, e7DualVec_inner_eq_form,
    form_typeE₇MinusculeDual_self]
  norm_num

theorem e7DualVec_ne_zero (a : Fin 56) : e7DualVec a ≠ 0 := by
  intro h0
  have hsq := e7DualVec_norm_sq a
  rw [h0, _root_.norm_zero, zero_pow (by decide)] at hsq
  norm_num at hsq

theorem e7DualVec_injective : Function.Injective e7DualVec := fun a b h ↦ by
  apply typeE₇MinusculeDual_injective
  apply Subtype.ext; ext j
  exact Rat.cast_injective (congrFun (rootEuclideanMap_injective .E7 _ h) ⟨j.1, j.2⟩)

theorem exists_e7DualVec_eq_neg (a : Fin 56) : ∃ b, e7DualVec b = -e7DualVec a := by
  obtain ⟨b, hb⟩ := exists_typeE₇MinusculeDual_eq_neg a
  refine ⟨b, ?_⟩
  have hcoe : (fun j : Fin TauCeti.DynkinType.E7.rank ↦
        ((typeE₇MinusculeDual b : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ)) =
      -(fun j : Fin TauCeti.DynkinType.E7.rank ↦
        ((typeE₇MinusculeDual a : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ)) := by
    ext j; simp [hb]; rfl
  change rootEuclideanMap .E7 TauCeti.DynkinType.isSimplyLaced_E7
      (fun j : Fin TauCeti.DynkinType.E7.rank ↦
        ((typeE₇MinusculeDual b : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ)) =
    -(rootEuclideanMap .E7 TauCeti.DynkinType.isSimplyLaced_E7
      (fun j : Fin TauCeti.DynkinType.E7.rank ↦
        ((typeE₇MinusculeDual a : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ)))
  rw [hcoe, map_neg]

theorem form_typeE₇MinusculeDual_cases {a b : Fin 56}
    (hne : a ≠ b) (hneg : typeE₇MinusculeDual b ≠ -typeE₇MinusculeDual a) :
    typeE₇RootLattice.form (typeE₇MinusculeDual a) (typeE₇MinusculeDual b) = 1 / 2 ∨
      typeE₇RootLattice.form (typeE₇MinusculeDual a) (typeE₇MinusculeDual b) = -(1 / 2) := by
  let x := typeE₇MinusculeDual a
  let y := typeE₇MinusculeDual b
  have hx0 : (Submodule.Quotient.mk (x - y) : typeE₇RootLattice.DiscriminantGroup) = 0 := by
    rw [Submodule.Quotient.mk_sub, mk_typeE₇MinusculeDual, mk_typeE₇MinusculeDual, sub_self]
  obtain ⟨b', hb'⟩ := exists_typeE₇MinusculeDual_eq_neg b
  have hy_mk : (Submodule.Quotient.mk y : typeE₇RootLattice.DiscriminantGroup) =
      -typeE₇MinusculeWeightClass := by
    rw [show y = -typeE₇MinusculeDual b' from by rw [hb', neg_neg],
      Submodule.Quotient.mk_neg, mk_typeE₇MinusculeDual]
  have hy0 : (Submodule.Quotient.mk (x + y) : typeE₇RootLattice.DiscriminantGroup) = 0 := by
    rw [Submodule.Quotient.mk_add, mk_typeE₇MinusculeDual, hy_mk, add_neg_cancel]
  have hmem_sub : (x - y : Fin 7 → ℚ) ∈ typeE₇RootLattice.carrier :=
    (typeE₇RootLattice.discriminantGroup_mk_eq_zero_iff (x - y)).mp hx0
  have hmem_add : (x + y : Fin 7 → ℚ) ∈ typeE₇RootLattice.carrier :=
    (typeE₇RootLattice.discriminantGroup_mk_eq_zero_iff (x + y)).mp hy0
  have hne_sub : (⟨(x - y : Fin 7 → ℚ), hmem_sub⟩ : typeE₇RootLattice) ≠ 0 := by
    intro hz
    have hxy : x = y := sub_eq_zero.mp (Subtype.ext (by simpa using congrArg Subtype.val hz))
    exact hne (typeE₇MinusculeDual_injective hxy)
  have hne_add : (⟨(x + y : Fin 7 → ℚ), hmem_add⟩ : typeE₇RootLattice) ≠ 0 := by
    intro hz
    have hxy : y = -x :=
      eq_neg_of_add_eq_zero_right (Subtype.ext (by simpa using congrArg Subtype.val hz))
    exact hneg hxy
  have h2_sub : (2 : ℚ) ≤ typeE₇RootLattice.form x x - 2 * typeE₇RootLattice.form x y +
      typeE₇RootLattice.form y y := by
    have hle := isPosDef_typeE₇RootLattice.two_le_norm isEven_typeE₇RootLattice hne_sub
    rw [typeE₇RootLattice.norm_apply] at hle
    change (2 : ℚ) ≤ typeE₇RootLattice.form ((x : Fin 7 → ℚ) - (y : Fin 7 → ℚ))
      ((x : Fin 7 → ℚ) - (y : Fin 7 → ℚ)) at hle
    simp only [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right] at hle
    rw [typeE₇RootLattice.isSymm.eq (y : Fin 7 → ℚ) (x : Fin 7 → ℚ)] at hle
    linarith
  have h2_add : (2 : ℚ) ≤ typeE₇RootLattice.form x x + 2 * typeE₇RootLattice.form x y +
      typeE₇RootLattice.form y y := by
    have hle := isPosDef_typeE₇RootLattice.two_le_norm isEven_typeE₇RootLattice hne_add
    rw [typeE₇RootLattice.norm_apply] at hle
    change (2 : ℚ) ≤ typeE₇RootLattice.form ((x : Fin 7 → ℚ) + (y : Fin 7 → ℚ))
      ((x : Fin 7 → ℚ) + (y : Fin 7 → ℚ)) at hle
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right] at hle
    rw [typeE₇RootLattice.isSymm.eq (y : Fin 7 → ℚ) (x : Fin 7 → ℚ)] at hle
    linarith
  obtain ⟨k, hk_eq⟩ := isEven_typeE₇RootLattice.exists_form_self_eq_add_two_mul
    ((Submodule.Quotient.mk_zero _).trans hx0.symm)
  rw [show typeE₇RootLattice.form (0 : typeE₇RootLattice.dualCarrier)
    (0 : typeE₇RootLattice.dualCarrier) = 0 from by simp, zero_add] at hk_eq
  have hform_sub :
      typeE₇RootLattice.form (x - y) (x - y) = 3 - 2 * typeE₇RootLattice.form x y := by
    have hx_self : typeE₇RootLattice.form x x = 3 / 2 := form_typeE₇MinusculeDual_self a
    have hy_self : typeE₇RootLattice.form y y = 3 / 2 := form_typeE₇MinusculeDual_self b
    have hsym : typeE₇RootLattice.form (y : Fin 7 → ℚ) (x : Fin 7 → ℚ) =
        typeE₇RootLattice.form x y := typeE₇RootLattice.isSymm.eq _ _
    change typeE₇RootLattice.form ((x : Fin 7 → ℚ) - (y : Fin 7 → ℚ))
      ((x : Fin 7 → ℚ) - (y : Fin 7 → ℚ)) = 3 - 2 * typeE₇RootLattice.form x y
    rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.sub_right, hsym, hx_self, hy_self]
    ring
  rw [Submodule.coe_sub] at hk_eq
  rw [hform_sub] at hk_eq
  rw [form_typeE₇MinusculeDual_self, form_typeE₇MinusculeDual_self] at h2_sub h2_add
  have hk_bd : k = 1 ∨ k = 2 := by
    have hk_q : (2 : ℚ) * k = 3 - 2 * typeE₇RootLattice.form x y := hk_eq.symm
    have h1 : (2 : ℚ) ≤ 2 * k := by linarith
    have h2 : (2 : ℚ) * k ≤ 4 := by linarith
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (by linarith : (1 : ℚ) ≤ k)
    have hk2 : k ≤ 2 := by exact_mod_cast (by linarith : (k : ℚ) ≤ 2)
    omega
  dsimp only [x, y] at hk_eq
  rcases hk_bd with rfl | rfl <;> [left; right] <;>
    [norm_num at hk_eq; norm_num at hk_eq] <;> linarith

/-- The `28` equiangular lines in `ℝ⁷` spanned by the `56` minuscule weights of `E₇`. -/
noncomputable def e7EquiangularLines : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 7))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin 7)))
  Finset.univ.image fun a : Fin 56 ↦ mk ℝ (e7DualVec a) (e7DualVec_ne_zero a)

@[simp] theorem mem_e7EquiangularLines_iff (l : ℙ ℝ (EuclideanSpace ℝ (Fin 7))) :
    l ∈ e7EquiangularLines ↔ ∃ a : Fin 56, mk ℝ (e7DualVec a) (e7DualVec_ne_zero a) = l := by
  dsimp only [e7EquiangularLines]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

private lemma e7DualVec_mk_eq_iff (a b : Fin 56) :
    mk ℝ (e7DualVec a) (e7DualVec_ne_zero a) = mk ℝ (e7DualVec b) (e7DualVec_ne_zero b) ↔
      e7DualVec a = e7DualVec b ∨ e7DualVec a = -e7DualVec b := by
  have ha : ‖e7DualVec a‖ ^ 2 = 3 / 2 := e7DualVec_norm_sq a
  have hb : ‖e7DualVec b‖ ^ 2 = 3 / 2 := e7DualVec_norm_sq b
  constructor
  · intro hmk
    have hcos := (lineCosine_eq_one_iff _ _).mpr hmk
    rw [lineCosine_mk, ← Real.sqrt_sq (norm_nonneg (e7DualVec a)),
      ← Real.sqrt_sq (norm_nonneg (e7DualVec b)), ha, hb,
      Real.mul_self_sqrt (by norm_num)] at hcos
    have habs : |⟪e7DualVec a, e7DualVec b⟫_ℝ| = 3 / 2 := by linarith
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2) |>.mp habs with hin | hin
    · left
      have hnorm : ‖e7DualVec a - e7DualVec b‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, ha, hb, hin]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    · right
      have hnorm : ‖e7DualVec a + e7DualVec b‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, ha, hb, hin]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · rintro (h | h)
    · exact mk_congr_vec h
    · exact (mk_congr_vec h).trans (mk_neg_eq _)

theorem e7EquiangularLines_card : e7EquiangularLines.card = 28 := by
  classical
  have hfib : ∀ l ∈ e7EquiangularLines,
      (Finset.univ.filter fun a : Fin 56 ↦
        mk ℝ (e7DualVec a) (e7DualVec_ne_zero a) = l).card = 2 := by
    intro l hl
    rcases (mem_e7EquiangularLines_iff l).mp hl with ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := exists_e7DualVec_eq_neg a
    have hab : b ≠ a := fun h ↦ e7DualVec_ne_zero a (by
      have h1 : e7DualVec a = -e7DualVec a := h ▸ hb
      have h2 : (2 : ℝ) • e7DualVec a = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1
      exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h2)
    have hset : (Finset.univ.filter fun x : Fin 56 ↦
        mk ℝ (e7DualVec x) (e7DualVec_ne_zero x) =
          mk ℝ (e7DualVec a) (e7DualVec_ne_zero a)) = {a, b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, e7DualVec_mk_eq_iff]
      constructor
      · rintro (h | h)
        · exact .inl (e7DualVec_injective h)
        · exact .inr (e7DualVec_injective (h.trans hb.symm))
      · rintro (rfl | rfl)
        · exact .inl rfl
        · exact .inr hb
    rw [hset, Finset.card_pair hab.symm]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin 56)))
    (t := e7EquiangularLines)
    (f := fun a ↦ mk ℝ (e7DualVec a) (e7DualVec_ne_zero a))
    (fun a _ ↦ (mem_e7EquiangularLines_iff _).mpr ⟨a, rfl⟩)
  rw [Finset.card_fin] at hsum
  have h2 : ∑ _ ∈ e7EquiangularLines, 2 = 56 := by
    rw [hsum]; exact Finset.sum_congr rfl fun l hl ↦ (hfib l hl).symm
  rw [Finset.sum_const, smul_eq_mul] at h2
  omega

theorem e7EquiangularLines_isEquiangularWith :
    IsEquiangularWith e7EquiangularLines (1 / 3) := by
  classical
  refine (isEquiangularWith_iff _ _).mpr ⟨by norm_num, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  rcases (mem_e7EquiangularLines_iff l₁).mp hl₁ with ⟨a, rfl⟩
  rcases (mem_e7EquiangularLines_iff l₂).mp hl₂ with ⟨b, rfl⟩
  have hne_ab : a ≠ b := fun h ↦ hne (by subst h; rfl)
  have hneg_ab : typeE₇MinusculeDual b ≠ -typeE₇MinusculeDual a := fun h ↦ by
    apply hne
    have hcoe : (fun j : Fin TauCeti.DynkinType.E7.rank ↦
          ((typeE₇MinusculeDual b : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ)) =
        -(fun j : Fin TauCeti.DynkinType.E7.rank ↦
          ((typeE₇MinusculeDual a : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ)) := by
      ext j; simp [h]; rfl
    have hvec : e7DualVec b = -e7DualVec a := by
      change rootEuclideanMap .E7 TauCeti.DynkinType.isSimplyLaced_E7
          (fun j : Fin TauCeti.DynkinType.E7.rank ↦
            ((typeE₇MinusculeDual b : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ)) =
        -(rootEuclideanMap .E7 TauCeti.DynkinType.isSimplyLaced_E7
          (fun j : Fin TauCeti.DynkinType.E7.rank ↦
            ((typeE₇MinusculeDual a : Fin 7 → ℚ) ⟨j.1, j.2⟩ : ℝ)))
      rw [hcoe, map_neg]
    exact ((mk_congr_vec hvec).trans (mk_neg_eq _)).symm
  have hf := form_typeE₇MinusculeDual_cases hne_ab hneg_ab
  rw [lineCosine_mk, ← Real.sqrt_sq (norm_nonneg (e7DualVec a)),
    ← Real.sqrt_sq (norm_nonneg (e7DualVec b)), e7DualVec_norm_sq, e7DualVec_norm_sq,
    Real.mul_self_sqrt (by norm_num), e7DualVec_inner_eq_form]
  rcases hf with h | h <;> rw [h] <;> norm_num

theorem e7EquiangularLines_hits_gerzon :
    e7EquiangularLines.card = Nat.choose (Module.finrank ℝ (EuclideanSpace ℝ (Fin 7)) + 1) 2 := by
  rw [e7EquiangularLines_card, finrank_euclideanSpace_fin]; decide

end E7Equiangular

/-! ### 3. Uniqueness of 28 Equiangular Lines in `ℝ⁷` -/

section Equiangular28Uniqueness

private lemma card_upperTri_seven :
    Fintype.card (Σ j : Fin 7, Fin (j.1 + 1)) = 28 := by
  decide

private lemma equiangular28_cosine_and_tightFrame {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.finrank ℝ E = 7)
    {S : Finset (ℙ ℝ E)} (hcard : S.card = 28) {c : ℝ} (hS : IsEquiangularWith S c)
    (u : S → E) (hu_ne : ∀ l, u l ≠ 0) (hu_n : ∀ l, ‖u l‖ = 1)
    (hu_mk : ∀ l, mk ℝ (u l) (hu_ne l) = l.1) :
    c = 1 / 3 ∧ ∀ v w : E, ∑ l : S, ⟪v, u l⟫_ℝ * ⟪u l, w⟫_ℝ = 4 * ⟪v, w⟫_ℝ := by
  classical
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let b : OrthonormalBasis (Fin 7) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  obtain ⟨l₁, l₂, hne⟩ : ∃ x y : S, x ≠ y := by
    obtain ⟨a, ha, b', hb', hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨⟨a, ha⟩, ⟨b', hb'⟩, fun h ↦ hab (congrArg Subtype.val h)⟩
  have hne1 : l₁.1 ≠ l₂.1 := fun h ↦ hne (Subtype.ext h)
  have hc1 : 0 < 1 - c ^ 2 := by
    have := hS.nonneg
    have := (hS.lineCosine_eq l₁.2 l₂.2 hne1) ▸ lineCosine_lt_one_of_ne hne1
    nlinarith
  have hu_sq (x y : S) : ⟪u x, u y⟫_ℝ ^ 2 = if x = y then 1 else c ^ 2 := by
    by_cases hxy : x = y
    · subst hxy; simp [hu_n]
    · have hcos := hS.lineCosine_eq x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
      rw [← hu_mk x, ← hu_mk y, lineCosine_eq_abs_inner_of_unit (hu_n x) (hu_n y)] at hcos
      simp only [hxy, ↓reduceIte, ← sq_abs ⟪u x, u y⟫_ℝ, hcos]
  let φ : S → (Σ j : Fin 7, Fin (j.1 + 1)) → ℝ := fun l p ↦
    b.repr (u l) ⟨p.2.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp p.2.2) p.1.2⟩ * b.repr (u l) p.1
  have hb_in (v w : E) : ∑ i : Fin 7, b.repr v i * b.repr w i = ⟪v, w⟫_ℝ := by
    rw [← b.repr.inner_map_map v w, EuclideanSpace.inner_eq_star_dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hli : LinearIndependent ℝ φ := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hent (i j : Fin 7) : ∑ l : S, a l * (b.repr (u l) i * b.repr (u l) j) = 0 := by
      rcases le_total i j with hij | hji
      · simpa [φ, Finset.sum_apply, smul_eq_mul] using
          congrFun ha ⟨j, ⟨i.1, Nat.lt_succ_of_le hij⟩⟩
      · simpa [φ, Finset.sum_apply, smul_eq_mul, mul_comm (b.repr _ j)] using
          congrFun ha ⟨i, ⟨j.1, Nat.lt_succ_of_le hji⟩⟩
    have hAx (x : S) : (1 - c ^ 2) * a x + c ^ 2 * ∑ y : S, a y = 0 := by
      have h1 : ∑ y : S, a y * ⟪u x, u y⟫_ℝ ^ 2 = 0 := by
        have h2 (y : S) : a y * ⟪u x, u y⟫_ℝ ^ 2 = ∑ i, ∑ j,
            b.repr (u x) i * b.repr (u x) j * (a y * (b.repr (u y) i * b.repr (u y) j)) := by
          rw [← hb_in (u x) (u y), sq, Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [h2]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ ↦ by simp_rw [← Finset.mul_sum, hent i j, mul_zero]
      have hsp (y : S) : a y * (if x = y then (1 : ℝ) else c ^ 2) =
          (if x = y then (1 - c ^ 2) * a x else 0) + c ^ 2 * a y := by
        by_cases hxy : x = y <;> [subst hxy; skip] <;> simp [*, mul_comm]; ring
      simp_rw [hu_sq, hsp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum] at h1
      exact h1
    have hK : ∑ y : S, a y = 0 := by
      have hsum := Finset.sum_eq_zero (s := Finset.univ) fun (x : S) _ ↦ hAx x
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hsum
      have := hS.nonneg
      have : (0 : ℝ) < (1 - c ^ 2) + (Fintype.card S : ℝ) * c ^ 2 := by positivity
      nlinarith
    intro x; have := hAx x; rw [hK, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hc1.ne'
  have htop : Submodule.span ℝ (Set.range φ) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard, Module.finrank_pi,
      card_upperTri_seven])
  let idVec : (Σ j : Fin 7, Fin (j.1 + 1)) → ℝ := fun p ↦ if p.2.1 = p.1.1 then 1 else 0
  have hid : idVec ∈ Submodule.span ℝ (Set.range φ) := htop ▸ Submodule.mem_top
  obtain ⟨α₀, hα₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hid
  let α : S → ℝ := α₀
  have hcoord : ∀ i j : Fin 7,
      ∑ l : S, α l * (b.repr (u l) i * b.repr (u l) j) = if i = j then 1 else 0 := by
    have hsum : ∑ l : S, α l • φ l = idVec := by
      simpa [α, Finsupp.sum_fintype] using hα₀
    intro i j
    rcases le_total i j with hij | hji
    · have hc := congrFun hsum ⟨j, ⟨i.1, Nat.lt_succ_of_le hij⟩⟩
      simpa [φ, idVec, Finset.sum_apply, smul_eq_mul, Fin.ext_iff] using hc
    · have hc := congrFun hsum ⟨i, ⟨j.1, Nat.lt_succ_of_le hji⟩⟩
      simpa [φ, idVec, Finset.sum_apply, smul_eq_mul, mul_comm (b.repr _ j), Fin.ext_iff,
        eq_comm] using hc
  have hdot (x : S) : (1 - c ^ 2) * α x + c ^ 2 * ∑ y : S, α y = 1 := by
    have h1 : ∑ y : S, α y * ⟪u x, u y⟫_ℝ ^ 2 = 1 := by
      have h2 (y : S) : α y * ⟪u x, u y⟫_ℝ ^ 2 = ∑ i, ∑ j,
          b.repr (u x) i * b.repr (u x) j * (α y * (b.repr (u y) i * b.repr (u y) j)) := by
        rw [← hb_in (u x) (u y), sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [h2]; rw [Finset.sum_comm]
      calc
        ∑ i : Fin 7, ∑ y : S, ∑ j : Fin 7,
            b.repr (u x) i * b.repr (u x) j * (α y * (b.repr (u y) i * b.repr (u y) j))
          = ∑ i : Fin 7, ∑ j : Fin 7, b.repr (u x) i * b.repr (u x) j *
              (∑ y : S, α y * (b.repr (u y) i * b.repr (u y) j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [Finset.mul_sum]
        _ = ∑ i : Fin 7, ∑ j : Fin 7, b.repr (u x) i * b.repr (u x) j *
              (if i = j then (1 : ℝ) else 0) := by
            simp_rw [hcoord]
        _ = ∑ i : Fin 7, b.repr (u x) i * b.repr (u x) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
        _ = ⟪u x, u x⟫_ℝ := hb_in (u x) (u x)
        _ = 1 := by rw [real_inner_self_eq_norm_mul_norm, hu_n x, mul_one]
    have hsp (y : S) : α y * (if x = y then (1 : ℝ) else c ^ 2) =
        (if x = y then (1 - c ^ 2) * α x else 0) + c ^ 2 * α y := by
      by_cases hxy : x = y <;> [subst hxy; skip] <;> simp [*, mul_comm]; ring
    simp_rw [hu_sq, hsp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum] at h1
    exact h1
  have hconst : ∀ x y : S, α x = α y := fun x y ↦ by
    have hxy : (1 - c ^ 2) * (α x - α y) = 0 := by linarith [hdot x, hdot y]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left hc1.ne')
  have hα_val (x : S) : α x = 1 / 4 := by
    have hsum : ∑ i : Fin 7, ∑ l : S, α x * (b.repr (u l) i * b.repr (u l) i) = 7 := by
      have h7 : ∑ i : Fin 7, ∑ l : S, α l * (b.repr (u l) i * b.repr (u l) i) = (7 : ℝ) := by
        simp_rw [hcoord _ _]; simp
      simpa only [hconst _ x] using h7
    rw [Finset.sum_comm] at hsum
    have hnorm_sum : ∑ l : S, α x * ⟪u l, u l⟫_ℝ = ∑ l : S,
        ∑ i : Fin 7, α x * (b.repr (u l) i * b.repr (u l) i) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum, hb_in]
    rw [← hnorm_sum] at hsum
    have h1 : ∀ l : S, ⟪u l, u l⟫_ℝ = 1 := fun l ↦ by
      rw [real_inner_self_eq_norm_mul_norm, hu_n l, mul_one]
    simp_rw [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard,
      nsmul_eq_mul] at hsum
    norm_num at hsum; linarith
  have hc_eq : c = 1 / 3 := by
    have hd := hdot l₁
    have hsumα : ∑ y : S, α y = 7 := by
      simp_rw [hα_val]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard,
        nsmul_eq_mul]; norm_num
    rw [hα_val l₁, hsumα] at hd
    have hcsq : c ^ 2 = 1 / 9 := by linarith
    have : (c - 1 / 3) * (c + 1 / 3) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · have := hS.nonneg; linarith
  refine ⟨hc_eq, fun v w ↦ ?_⟩
  calc
    ∑ l : S, ⟪v, u l⟫_ℝ * ⟪u l, w⟫_ℝ
      = ∑ l : S, (∑ i : Fin 7, b.repr v i * b.repr (u l) i) *
          (∑ j : Fin 7, b.repr (u l) j * b.repr w j) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← hb_in v (u l), ← hb_in (u l) w]
    _ = ∑ i : Fin 7, ∑ j : Fin 7, b.repr v i * b.repr w j *
          (∑ l : S, b.repr (u l) i * b.repr (u l) j) := by
        simp_rw [Finset.sum_mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ i : Fin 7, ∑ j : Fin 7, b.repr v i * b.repr w j *
          (4 * (if i = j then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hc4 : ∑ l : S, b.repr (u l) i * b.repr (u l) j =
            4 * (if i = j then (1 : ℝ) else 0) := by
          have hc := hcoord i j
          simp_rw [hα_val] at hc
          rw [← Finset.mul_sum] at hc
          linarith
        rw [hc4]
    _ = 4 * ∑ i : Fin 7, b.repr v i * b.repr w i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = 4 * ⟪v, w⟫_ℝ := by rw [hb_in]

private noncomputable def descendantOfEquiangular28 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Finset (ℙ ℝ E)} (l₀ : S) (u' : S → E) :
    SimpleGraph {x : S // x ≠ l₀} where
  Adj x y := x ≠ y ∧ ⟪u' x.1, u' y.1⟫_ℝ = -(1 / 3)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [real_inner_comm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma descendantOfEquiangular28_isSRG_and_iso {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.finrank ℝ E = 7)
    {S : Finset (ℙ ℝ E)} (hcard : S.card = 28) {c : ℝ} (hS : IsEquiangularWith S c)
    (l₀ : S) :
    ∃ (u' : S → E) (hu'_ne : ∀ l, u' l ≠ 0),
      (∀ l, ‖u' l‖ = 1) ∧
      (∀ l, mk ℝ (u' l) (hu'_ne l) = l.1) ∧
      (∀ x : {x : S // x ≠ l₀}, ⟪u' l₀, u' x.1⟫_ℝ = 1 / 3) ∧
      (∀ v w : E, ∑ l : S, ⟪v, u' l⟫_ℝ * ⟪u' l, w⟫_ℝ = 4 * ⟪v, w⟫_ℝ) ∧
      (let _ := Classical.decEq (ℙ ℝ E)
       let _ := Classical.decRel (descendantOfEquiangular28 l₀ u').Adj
       (descendantOfEquiangular28 l₀ u').IsSRGWith 27 10 1 5 ∧
       Nonempty (descendantOfEquiangular28 l₀ u' ≃g schlafliGraph)) := by
  classical
  let u₀ : S → E := fun l ↦ (exists_unitRep l.1).choose
  have hu₀_ne : ∀ l, u₀ l ≠ 0 := fun l ↦ (exists_unitRep l.1).choose_spec.1
  have hu₀_n : ∀ l, ‖u₀ l‖ = 1 := fun l ↦ (exists_unitRep l.1).choose_spec.2.1
  have hu₀_mk : ∀ l, mk ℝ (u₀ l) (hu₀_ne l) = l.1 :=
    fun l ↦ (exists_unitRep l.1).choose_spec.2.2
  obtain ⟨rfl, hframe⟩ :=
    equiangular28_cosine_and_tightFrame hdim hcard hS u₀ hu₀_ne hu₀_n hu₀_mk
  let u' : S → E := fun l ↦
    if l = l₀ ∨ ⟪u₀ l₀, u₀ l⟫_ℝ = 1 / 3 then u₀ l else -u₀ l
  have hu'_ne : ∀ l, u' l ≠ 0 := fun l ↦ by
    dsimp only [u']; split_ifs <;> [exact hu₀_ne l; exact neg_ne_zero.mpr (hu₀_ne l)]
  have hu'_n : ∀ l, ‖u' l‖ = 1 := fun l ↦ by
    dsimp only [u']; split_ifs <;> [exact hu₀_n l; simpa using hu₀_n l]
  have hu'_mk : ∀ l, mk ℝ (u' l) (hu'_ne l) = l.1 := fun l ↦ by
    dsimp only [u']; split_ifs with h
    · exact hu₀_mk l
    · exact (mk_neg_eq (hu₀_ne l)).trans (hu₀_mk l)
  have hroot : ∀ x : {x : S // x ≠ l₀}, ⟪u' l₀, u' x.1⟫_ℝ = 1 / 3 := fun x ↦ by
    have hcos := hS.lineCosine_eq l₀.2 x.1.2 (fun h ↦ x.2 (Subtype.ext h.symm))
    rw [← hu₀_mk l₀, ← hu₀_mk x.1, lineCosine_eq_abs_inner_of_unit (hu₀_n l₀) (hu₀_n x.1)]
      at hcos
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 3) |>.mp hcos with hin | hin
    · dsimp only [u']; simp only [or_true, true_or, ↓reduceIte, hin]
    · have hne : ¬ (x.1 = l₀ ∨ ⟪u₀ l₀, u₀ x.1⟫_ℝ = 1 / 3) := by
        rintro (h | h); · exact x.2 h
        · linarith
      dsimp only [u']; simp only [true_or, hne, ↓reduceIte, inner_neg_right]; linarith
  have hframe' : ∀ v w : E, ∑ l : S, ⟪v, u' l⟫_ℝ * ⟪u' l, w⟫_ℝ = 4 * ⟪v, w⟫_ℝ := fun v w ↦ by
    have hterm (l : S) : ⟪v, u' l⟫_ℝ * ⟪u' l, w⟫_ℝ = ⟪v, u₀ l⟫_ℝ * ⟪u₀ l, w⟫_ℝ := by
      dsimp only [u']; split_ifs <;> simp [inner_neg_left, inner_neg_right]
    simp_rw [hterm]; exact hframe v w
  let H := descendantOfEquiangular28 l₀ u'
  have hcardV : Fintype.card {x : S // x ≠ l₀} = 27 := by
    have hc := Fintype.card_subtype_compl (α := S) (fun x ↦ x = l₀)
    simp only [Fintype.card_coe, hcard, Fintype.card_unique] at hc
    exact hc
  have hin_cases : ∀ {x y : {x : S // x ≠ l₀}}, x ≠ y →
      ⟪u' x.1, u' y.1⟫_ℝ = 1 / 3 ∨ ⟪u' x.1, u' y.1⟫_ℝ = -(1 / 3) := fun {x y} hxy ↦ by
    have hne : x.1.1 ≠ y.1.1 := fun h ↦ hxy (Subtype.ext (Subtype.ext h))
    have hcos := hS.lineCosine_eq x.1.2 y.1.2 hne
    rw [← hu'_mk x.1, ← hu'_mk y.1, lineCosine_eq_abs_inner_of_unit (hu'_n x.1) (hu'_n y.1)]
      at hcos
    exact abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 3) |>.mp hcos
  have hin_adj : ∀ {x y : {x : S // x ≠ l₀}}, x ≠ y →
      ⟪u' x.1, u' y.1⟫_ℝ = if H.Adj x y then -(1 / 3) else 1 / 3 := fun {x y} hxy ↦ by
    by_cases hadj : H.Adj x y
    · simp only [hadj, ↓reduceIte]; exact hadj.2
    · simp only [hadj, ↓reduceIte]
      rcases hin_cases hxy with h | h
      · exact h
      · exact absurd ⟨hxy, h⟩ hadj
  have hsplit_S : ∀ (f : S → ℝ), ∑ l : S, f l =
      f l₀ + ∑ y : {x : S // x ≠ l₀}, f y.1 := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ l₀),
      ← Finset.sum_coe_sort (Finset.univ.erase l₀) f]
    congr 1
    exact Fintype.sum_equiv ⟨fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
      fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
  have hdeg : ∀ x : {x : S // x ≠ l₀}, H.degree x = 10 := fun x ↦ by
    have hf := hframe' (u' l₀) (u' x.1)
    rw [hroot x, hsplit_S] at hf
    have h0 : ⟪u' l₀, u' l₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_mul_norm, hu'_n l₀, mul_one]
    rw [h0, hroot x, one_mul] at hf
    have hsum_er : ∑ y : {z : S // z ≠ l₀}, ⟪u' l₀, u' y.1⟫_ℝ * ⟪u' y.1, u' x.1⟫_ℝ =
        (1 / 3 : ℝ) + (1 / 3 : ℝ) * ∑ y ∈ Finset.univ.erase x,
          (if H.Adj x y then (-1 : ℝ) else 1) / 3 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      have hxx : ⟪u' x.1, u' x.1⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_mul_norm, hu'_n x.1, mul_one]
      rw [hroot x, hxx, mul_one]; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyx : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      rw [hroot y, real_inner_comm (u' x.1) (u' y.1), hin_adj hyx]
      split_ifs <;> ring
    rw [hsum_er] at hf
    have hsum_card : ∑ y ∈ Finset.univ.erase x, (if H.Adj x y then (-1 : ℝ) else 1) =
        ((26 : ℝ) - 2 * (H.degree x : ℝ)) := by
      have hn_sub : H.neighborFinset x ⊆ Finset.univ.erase x := fun y hy ↦
        Finset.mem_erase.mpr ⟨((H.mem_neighborFinset x y).mp hy).ne.symm, Finset.mem_univ _⟩
      have hs1 : ∑ y ∈ Finset.univ.erase x, (if H.Adj x y then (-1 : ℝ) else 1) =
          ∑ y ∈ Finset.univ.erase x, ((1 : ℝ) + if y ∈ H.neighborFinset x then -2 else 0) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [H.mem_neighborFinset]; split_ifs <;> ring
      rw [hs1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ x), Finset.card_univ, hcardV, nsmul_eq_mul, mul_one]
      have hs2 : ∑ y ∈ Finset.univ.erase x, (if y ∈ H.neighborFinset x then (-2 : ℝ) else 0) =
          -(2 * (H.degree x : ℝ)) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hn_sub,
          Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]; ring
      rw [hs2]; norm_num; ring
    have heq : (1 / 3 : ℝ) * (((26 : ℝ) - 2 * (H.degree x : ℝ)) / 3) = 2 / 3 := by
      have hdiv : ∑ y ∈ Finset.univ.erase x, (if H.Adj x y then (-1 : ℝ) else 1) / 3 =
          ((26 : ℝ) - 2 * (H.degree x : ℝ)) / 3 := by
        rw [← Finset.sum_div, hsum_card]
      linarith
    have hdeg_r : (H.degree x : ℝ) = 10 := by linarith
    exact_mod_cast hdeg_r
  have hcommon (x y : {z : S // z ≠ l₀}) (hxy : x ≠ y) :
      4 * ⟪u' x.1, u' y.1⟫_ℝ = 1 / 9 + 2 * ⟪u' x.1, u' y.1⟫_ℝ +
        ((4 * ((H.neighborFinset x ∩ H.neighborFinset y).card : ℝ) -
          (if H.Adj x y then 11 else 15)) / 9) := by
    have hf := hframe' (u' x.1) (u' y.1)
    rw [hsplit_S, real_inner_comm (u' l₀) (u' x.1), hroot x, hroot y] at hf
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hf
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)] at hf
    have hxx : ⟪u' x.1, u' x.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_mul_norm, hu'_n x.1, mul_one]
    have hyy : ⟪u' y.1, u' y.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_mul_norm, hu'_n y.1, mul_one]
    rw [hxx, hyy, one_mul, mul_one] at hf
    set U := (Finset.univ.erase x).erase y
    have hUcard : U.card = 25 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcardV]
    set Nx := H.neighborFinset x ∩ U
    set Ny := H.neighborFinset y ∩ U
    have hNx_card : (Nx.card : ℝ) = if H.Adj x y then 9 else 10 := by
      have hsub : H.neighborFinset x ⊆ Finset.univ := Finset.subset_univ _
      by_cases hadj : H.Adj x y
      · have heq : Nx = (H.neighborFinset x).erase y := by
          ext z; simp only [Nx, U, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
            H.mem_neighborFinset]
          exact ⟨fun ⟨hz, hyz, hxz, _⟩ ↦ ⟨hyz, hz⟩,
            fun ⟨hyz, hz⟩ ↦ ⟨hz, hyz, hz.ne.symm, trivial⟩⟩
        rw [heq, Finset.card_erase_of_mem ((H.mem_neighborFinset x y).mpr hadj),
          SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
        simp only [hadj, ↓reduceIte]; norm_num
      · have heq : Nx = H.neighborFinset x := by
          ext z; simp only [Nx, U, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
            H.mem_neighborFinset]
          exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, fun h ↦ hadj (h ▸ hz), hz.ne.symm, trivial⟩⟩
        rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
        simp only [hadj, ↓reduceIte]; norm_num
    have hNy_card : (Ny.card : ℝ) = if H.Adj x y then 9 else 10 := by
      by_cases hadj : H.Adj x y
      · have heq : Ny = (H.neighborFinset y).erase x := by
          ext z; simp only [Ny, U, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
            H.mem_neighborFinset]
          exact ⟨fun ⟨hz, hyz, hxz, _⟩ ↦ ⟨hxz, hz⟩,
            fun ⟨hxz, hz⟩ ↦ ⟨hz, hz.ne.symm, hxz, trivial⟩⟩
        rw [heq, Finset.card_erase_of_mem ((H.mem_neighborFinset y x).mpr hadj.symm),
          SimpleGraph.card_neighborFinset_eq_degree, hdeg y]
        simp only [hadj, ↓reduceIte]; norm_num
      · have heq : Ny = H.neighborFinset y := by
          ext z; simp only [Ny, U, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
            H.mem_neighborFinset]
          exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, hz.ne.symm, fun h ↦ hadj (h ▸ hz.symm), trivial⟩⟩
        rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hdeg y]
        simp only [hadj, ↓reduceIte]; norm_num
    have hNxy : Nx ∩ Ny = H.neighborFinset x ∩ H.neighborFinset y := by
      ext z; simp only [Nx, Ny, U, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
        H.mem_neighborFinset]
      exact ⟨fun ⟨⟨hzx, _⟩, ⟨hzy, _⟩⟩ ↦ ⟨hzx, hzy⟩,
        fun ⟨hzx, hzy⟩ ↦ ⟨⟨hzx, hzy.ne.symm, hzx.ne.symm, trivial⟩,
          ⟨hzy, hzy.ne.symm, hzx.ne.symm, trivial⟩⟩⟩
    have hsumU : ∑ z ∈ U, ⟪u' x.1, u' z.1⟫_ℝ * ⟪u' z.1, u' y.1⟫_ℝ =
        (∑ z ∈ U, ((1 : ℝ) - (if z ∈ Nx then 2 else 0) - (if z ∈ Ny then 2 else 0) +
          (if z ∈ Nx ∩ Ny then 4 else 0))) / 9 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1.symm
      have hyz : y ≠ z := (Finset.mem_erase.mp hz).1.symm
      rw [hin_adj hxz, real_inner_comm (u' y.1) (u' z.1), hin_adj hyz]
      have hzNx : z ∈ Nx ↔ H.Adj x z := by
        simp [Nx, hz, H.mem_neighborFinset]
      have hzNy : z ∈ Ny ↔ H.Adj y z := by
        simp [Ny, hz, H.mem_neighborFinset]
      have hzNxy : z ∈ Nx ∩ Ny ↔ H.Adj x z ∧ H.Adj y z := by
        rw [Finset.mem_inter, hzNx, hzNy]
      simp only [hzNx, hzNy, hzNxy]
      by_cases h1 : H.Adj x z <;> by_cases h2 : H.Adj y z <;> simp [h1, h2] <;> ring
    have hcard_sum : ∑ z ∈ U, ((1 : ℝ) - (if z ∈ Nx then 2 else 0) -
          (if z ∈ Ny then 2 else 0) + (if z ∈ Nx ∩ Ny then 4 else 0)) =
        4 * ((H.neighborFinset x ∩ H.neighborFinset y).card : ℝ) -
          (if H.Adj x y then 11 else 15) := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib]
      have s1 : ∑ _ ∈ U, (1 : ℝ) = 25 := by
        rw [Finset.sum_const, hUcard, nsmul_eq_mul, mul_one]; norm_num
      have s2 : ∑ z ∈ U, -(if z ∈ Nx then (2 : ℝ) else 0) = -2 * (Nx.card : ℝ) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.inter_subset_right, Finset.sum_const, nsmul_eq_mul]
        ring
      have s3 : ∑ z ∈ U, -(if z ∈ Ny then (2 : ℝ) else 0) = -2 * (Ny.card : ℝ) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.inter_subset_right, Finset.sum_const, nsmul_eq_mul]
        ring
      have s4 : ∑ z ∈ U, (if z ∈ Nx ∩ Ny then (4 : ℝ) else 0) =
          4 * ((H.neighborFinset x ∩ H.neighborFinset y).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans Finset.inter_subset_right),
          hNxy, Finset.sum_const, nsmul_eq_mul]; ring
      rw [s1, s2, s3, s4, hNx_card, hNy_card]
      by_cases hadj : H.Adj x y <;> simp [hadj] <;> ring
    rw [hsumU, hcard_sum] at hf
    linarith
  have hsrg : H.IsSRGWith 27 10 1 5 :=
    { card := hcardV
      regular := hdeg
      of_adj := fun x y hadj ↦ by
        have hc := hcommon x y hadj.ne
        simp only [hadj, ↓reduceIte, hadj.2] at hc
        have hcr : ((H.neighborFinset x ∩ H.neighborFinset y).card : ℝ) = 1 := by linarith
        have hce : (H.neighborFinset x ∩ H.neighborFinset y).card = 1 := by exact_mod_cast hcr
        rw [← hce, ← Fintype.card_coe]
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
        simp [SimpleGraph.commonNeighbors, SimpleGraph.mem_neighborFinset]
      of_not_adj := fun x y hne hadj ↦ by
        have hc := hcommon x y hne
        rw [hin_adj hne] at hc
        simp only [hadj, ↓reduceIte] at hc
        have hcr : ((H.neighborFinset x ∩ H.neighborFinset y).card : ℝ) = 5 := by linarith
        have hce : (H.neighborFinset x ∩ H.neighborFinset y).card = 5 := by exact_mod_cast hcr
        rw [← hce, ← Fintype.card_coe]
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
        simp [SimpleGraph.commonNeighbors, SimpleGraph.mem_neighborFinset] }
  have hsrg_compl : Hᶜ.IsSRGWith 27 16 10 8 := by simpa using hsrg.compl
  obtain ⟨eHc⟩ := srg_27_16_10_8_unique hsrg_compl
  have eH : H ≃g schlafliGraph := by
    have e' : Hᶜᶜ ≃g schlafliGraphᶜᶜ := srgCompl_iso eHc
    rwa [compl_compl, compl_compl] at e'
  exact ⟨u', hu'_ne, hu'_n, hu'_mk, hroot, hframe', hsrg, ⟨eH⟩⟩

private lemma hspan_top {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u : ι → F)
    (hfr : ∀ v w : F, ∑ l : ι, ⟪v, u l⟫_ℝ * ⟪u l, w⟫_ℝ = 4 * ⟪v, w⟫_ℝ) :
    Submodule.span ℝ (Set.range u) = ⊤ := by
  rw [eq_top_iff]; intro v _
  have hdiff : v - (1 / 4 : ℝ) • ∑ l : ι, ⟪v, u l⟫_ℝ • u l = 0 := by
    have h0 : ⟪v - (1 / 4 : ℝ) • ∑ l : ι, ⟪v, u l⟫_ℝ • u l,
        v - (1 / 4 : ℝ) • ∑ l : ι, ⟪v, u l⟫_ℝ • u l⟫_ℝ = 0 := by
      have hw : ∀ w : F, ⟪(1 / 4 : ℝ) • ∑ l : ι, ⟪v, u l⟫_ℝ • u l, w⟫_ℝ = ⟪v, w⟫_ℝ := fun w ↦ by
        rw [real_inner_smul_left, sum_inner]
        simp_rw [real_inner_smul_left]
        rw [hfr v w]; ring
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hw v, hw _]; ring
    exact inner_self_eq_zero.mp h0
  have hv : v = (1 / 4 : ℝ) • ∑ l : ι, ⟪v, u l⟫_ℝ • u l := sub_eq_zero.mp hdiff
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

private noncomputable def mkTopEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : Submodule ℝ F} (hK : K = ⊤) : F ≃ₗᵢ[ℝ] K where
  toFun v := ⟨v, hK ▸ Submodule.mem_top⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- **Uniqueness of `28` equiangular lines in `ℝ⁷`** (Section 2 & Remark 4.2): any system `S`
of `28` equiangular lines in a `7`-dimensional real inner product space `E` has common cosine
`1 / 3`, determines a two-graph isomorphic to that of `schlafliGraph`, and is line-system
isometric to `e7EquiangularLines`. -/
theorem equiangular_28_in_dim7_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Module.finrank ℝ E = 7) {S : Finset (ℙ ℝ E)} (hcard : S.card = 28) {c : ℝ}
    (hS : IsEquiangularWith S c) :
    c = 1 / 3 ∧
      LineSystemIso S e7EquiangularLines ∧
      ∃ (l₀ : S) (H : SimpleGraph {x : S // x ≠ l₀}),
        let _ := Classical.decEq (ℙ ℝ E)
        Nonempty (H.toTwoGraph.Iso schlafliGraph.toTwoGraph) := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let l₀ : S := ⟨hne.choose, hne.choose_spec⟩
  have he7_ne : e7EquiangularLines.Nonempty :=
    Finset.card_pos.mp (by rw [e7EquiangularLines_card]; omega)
  let m₀ : e7EquiangularLines := ⟨he7_ne.choose, he7_ne.choose_spec⟩
  have hc_val : c = 1 / 3 :=
    (equiangular28_cosine_and_tightFrame hdim hcard hS
      (fun l ↦ (exists_unitRep l.1).choose)
      (fun l ↦ (exists_unitRep l.1).choose_spec.1)
      (fun l ↦ (exists_unitRep l.1).choose_spec.2.1)
      (fun l ↦ (exists_unitRep l.1).choose_spec.2.2)).1
  obtain ⟨u₁, hu₁_ne, hu₁_n, hu₁_mk, hroot₁, hframe₁, _, ⟨e₁⟩⟩ :=
    descendantOfEquiangular28_isSRG_and_iso hdim hcard hS l₀
  obtain ⟨u₂, hu₂_ne, hu₂_n, hu₂_mk, hroot₂, hframe₂, _, ⟨e₂⟩⟩ :=
    descendantOfEquiangular28_isSRG_and_iso (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 7))
      e7EquiangularLines_card e7EquiangularLines_isEquiangularWith m₀
  let eDesc : descendantOfEquiangular28 l₀ u₁ ≃g descendantOfEquiangular28 m₀ u₂ :=
    e₁.trans e₂.symm
  let e : S ≃ e7EquiangularLines :=
    { toFun x := if hx : x = l₀ then m₀ else (eDesc ⟨x, hx⟩).1
      invFun y := if hy : y = m₀ then l₀ else (eDesc.symm ⟨y, hy⟩).1
      left_inv x := by
        by_cases hx : x = l₀
        · subst hx; simp
        · have hy : (eDesc ⟨x, hx⟩).1 ≠ m₀ := (eDesc ⟨x, hx⟩).2
          simp only [hx, hy, ↓reduceDIte, Subtype.coe_eta, RelIso.symm_apply_apply]
      right_inv y := by
        by_cases hy : y = m₀
        · subst hy; simp
        · have hx : (eDesc.symm ⟨y, hy⟩).1 ≠ l₀ := (eDesc.symm ⟨y, hy⟩).2
          simp only [hy, hx, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply] }
  have he_l₀ : e l₀ = m₀ := by simp [e]
  have hgram : ∀ x y : S, ⟪u₁ x, u₁ y⟫_ℝ = ⟪u₂ (e x), u₂ (e y)⟫_ℝ := fun x y ↦ by
    by_cases hx : x = l₀ <;> by_cases hy : y = l₀
    · subst hx hy; rw [he_l₀, real_inner_self_eq_norm_mul_norm, hu₁_n,
        real_inner_self_eq_norm_mul_norm, hu₂_n]
    · subst hx; rw [he_l₀]
      have hy' : e y = (eDesc ⟨y, hy⟩).1 := by simp [e, hy]
      rw [hy', hroot₁ ⟨y, hy⟩, hroot₂ (eDesc ⟨y, hy⟩)]
    · subst hy; rw [he_l₀]
      have hx' : e x = (eDesc ⟨x, hx⟩).1 := by simp [e, hx]
      rw [hx', real_inner_comm (u₁ l₀) (u₁ x), hroot₁ ⟨x, hx⟩,
        real_inner_comm (u₂ m₀) (u₂ (eDesc ⟨x, hx⟩).1), hroot₂ (eDesc ⟨x, hx⟩)]
    · have hx' : e x = (eDesc ⟨x, hx⟩).1 := by simp [e, hx]
      have hy' : e y = (eDesc ⟨y, hy⟩).1 := by simp [e, hy]
      rw [hx', hy']
      by_cases hxy : (⟨x, hx⟩ : {z : S // z ≠ l₀}) = ⟨y, hy⟩
      · have hxy' : x = y := congrArg Subtype.val hxy
        subst hxy'; rw [real_inner_self_eq_norm_mul_norm, hu₁_n,
          real_inner_self_eq_norm_mul_norm, hu₂_n]
      · have hdne : eDesc ⟨x, hx⟩ ≠ eDesc ⟨y, hy⟩ := eDesc.injective.ne hxy
        have hiff := eDesc.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
        by_cases hadj : (descendantOfEquiangular28 l₀ u₁).Adj ⟨x, hx⟩ ⟨y, hy⟩
        · have hadj₂ := hiff.mpr hadj
          rw [hadj.2, hadj₂.2]
        · have hadj₂ : ¬ (descendantOfEquiangular28 m₀ u₂).Adj (eDesc ⟨x, hx⟩) (eDesc ⟨y, hy⟩) :=
            fun h ↦ hadj (hiff.mp h)
          have hin1 : ⟪u₁ x, u₁ y⟫_ℝ = 1 / 3 := by
            have hne1 : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext (Subtype.ext h))
            have hcos := hS.lineCosine_eq x.2 y.2 hne1
            rw [← hu₁_mk x, ← hu₁_mk y, lineCosine_eq_abs_inner_of_unit (hu₁_n x) (hu₁_n y),
              hc_val] at hcos
            exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 3) |>.mp hcos).resolve_right
              (fun h ↦ hadj ⟨hxy, h⟩)
          have hin2 : ⟪u₂ (eDesc ⟨x, hx⟩).1, u₂ (eDesc ⟨y, hy⟩).1⟫_ℝ = 1 / 3 := by
            have hne2 : (eDesc ⟨x, hx⟩).1.1 ≠ (eDesc ⟨y, hy⟩).1.1 :=
              fun h ↦ hdne (Subtype.ext (Subtype.ext h))
            have hcos := e7EquiangularLines_isEquiangularWith.lineCosine_eq
              (eDesc ⟨x, hx⟩).1.2 (eDesc ⟨y, hy⟩).1.2 hne2
            rw [← hu₂_mk _, ← hu₂_mk _, lineCosine_eq_abs_inner_of_unit (hu₂_n _) (hu₂_n _)]
              at hcos
            exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 3) |>.mp hcos).resolve_right
              (fun h ↦ hadj₂ ⟨hdne, h⟩)
          rw [hin1, hin2]
  have htop₁ : Submodule.span ℝ (Set.range u₁) = ⊤ := hspan_top u₁ hframe₁
  have htop₂ : Submodule.span ℝ (Set.range fun x : S ↦ u₂ (e x)) = ⊤ :=
    hspan_top (fun x ↦ u₂ (e x)) fun v w ↦ by
      rw [Fintype.sum_equiv e _ (fun y ↦ ⟪v, u₂ y⟫_ℝ * ⟪u₂ y, w⟫_ℝ) (fun _ ↦ rfl)]
      exact hframe₂ v w
  obtain ⟨φ₀, hφ₀⟩ := exists_linearIsometryEquiv_span_of_gram u₁ (fun x ↦ u₂ (e x)) hgram
  let ψ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7) :=
    (mkTopEquiv htop₁).trans (φ₀.trans (mkTopEquiv htop₂).symm)
  have himg : S.image (mapLine ψ) = e7EquiangularLines := by
    ext l
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hψ : ψ (u₁ ⟨x, hx⟩) = u₂ (e ⟨x, hx⟩) := hφ₀ ⟨x, hx⟩
      change (mapLine ψ) (⟨x, hx⟩ : S).1 ∈ e7EquiangularLines
      rw [← hu₁_mk ⟨x, hx⟩, mapLine_mk ψ (hu₁_ne ⟨x, hx⟩)]
      have hmk : mk ℝ (ψ (u₁ ⟨x, hx⟩)) (by simpa using ψ.injective.ne (hu₁_ne ⟨x, hx⟩)) =
          mk ℝ (u₂ (e ⟨x, hx⟩)) (hu₂_ne _) := by
        congr 1
      rw [hmk, hu₂_mk]
      exact (e ⟨x, hx⟩).2
    · intro hl
      let y : e7EquiangularLines := ⟨l, hl⟩
      refine ⟨(e.symm y).1, (e.symm y).2, ?_⟩
      have hψ : ψ (u₁ (e.symm y)) = u₂ y :=
        (hφ₀ (e.symm y)).trans (congrArg u₂ (e.apply_symm_apply y))
      rw [← hu₁_mk (e.symm y), mapLine_mk ψ (hu₁_ne _)]
      have hmk : mk ℝ (ψ (u₁ (e.symm y))) (by simpa using ψ.injective.ne (hu₁_ne _)) =
          mk ℝ (u₂ y) (hu₂_ne y) := by
        congr 1
      rw [hmk, hu₂_mk]
  have htwo : Nonempty ((descendantOfEquiangular28 l₀ u₁).toTwoGraph.Iso
      schlafliGraph.toTwoGraph) :=
    ⟨{ toEquiv := e₁.toEquiv
       mem_edges_iff t ht := by
         rcases Finset.card_eq_three.mp ht with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
         simp only [Finset.map_insert, Finset.map_singleton, RelIso.coe_fn_toEquiv,
           Function.Embedding.coeFn_mk]
         rw [SimpleGraph.mem_toTwoGraph_edges_triple_iff hxy hxz hyz,
           SimpleGraph.mem_toTwoGraph_edges_triple_iff
             (e₁.injective.ne hxy) (e₁.injective.ne hxz) (e₁.injective.ne hyz)]
         simp only [e₁.map_rel_iff] }⟩
  exact ⟨hc_val, lineSystemIso_of_mapLine ψ himg, l₀, descendantOfEquiangular28 l₀ u₁, htwo⟩

end Equiangular28Uniqueness

end Papers.arxiv_2012_03933
