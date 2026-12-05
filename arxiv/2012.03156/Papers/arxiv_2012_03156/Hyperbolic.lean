module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Hayes, "Quadratic Dynamics Over
   Hyperbolic Numbers", arXiv:2012.03156, https://arxiv.org/abs/2012.03156. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import PaperLib.Dynamics.Complex.MandelbrotSet

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic

/-!
# Hyperbolic Numbers, Characteristic Coordinates, and the Hyperbolic Mandelbrot Set

Formalization of the algebraic setup, hyperbolic modulus, zero divisors, Lorentz invariance,
bounded sequences, characteristic coordinates, idempotent basis, linear conjugacy $T$, Theorem 1
($\mathbf{M_H} = S$), geometric properties of $S$, and the alternative-modulus Mandelbrot set
$S \cup D$ from Sandra Hayes, *Quadratic Dynamics Over Hyperbolic Numbers* (`arXiv:2012.03156`).

## Main declarations

- `Papers.arxiv_2012_03156.instTopologicalSpaceSplitComplex`,
  `Papers.arxiv_2012_03156.instT2SpaceSplitComplex`,
  `Papers.arxiv_2012_03156.equivProdHomeomorph`,
  `Papers.arxiv_2012_03156.abPlaneEquiv`: Euclidean product topology on `SplitComplex ℝ`,
  canonical homeomorphism `SplitComplex ℝ ≃ₜ ℝ × ℝ`, and linear identification with the
  Euclidean $(a, b)$-plane `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2012_03156.hyperbolicUnit`, `Papers.arxiv_2012_03156.hyperbolicUnit_sq`,
  `Papers.arxiv_2012_03156.hyperbolicUnit_ne_one`,
  `Papers.arxiv_2012_03156.hyperbolicUnit_ne_neg_one`,
  `Papers.arxiv_2012_03156.zeroDivisor_iff`,
  `Papers.arxiv_2012_03156.mem_nonZeroDivisors_iff_isUnit`,
  `Papers.arxiv_2012_03156.hyperbolicModulus`,
  `Papers.arxiv_2012_03156.hyperbolicModulus_def`,
  `Papers.arxiv_2012_03156.hyperbolicModulus_lorentz_invariant`,
  `Papers.arxiv_2012_03156.hyperbolicModulus_witness`: hyperbolic unit $j$, zero divisors on the
  diagonals $x = \pm y$, non-invertibility of zero divisors, Lorentz invariance, and hyperbolic
  modulus $\sqrt{|x^2 - y^2|}$.
- `Papers.arxiv_2012_03156.IsHyperbolicBounded`,
  `Papers.arxiv_2012_03156.hyperbolicQuadMap`,
  `Papers.arxiv_2012_03156.hyperbolicMandelbrotSet`,
  `Papers.arxiv_2012_03156.charCoordEquiv`,
  `Papers.arxiv_2012_03156.charCoordHomeomorph`,
  `Papers.arxiv_2012_03156.charCoordEquiv_matrix`,
  `Papers.arxiv_2012_03156.charCoordEquiv_iterate_hyperbolicQuadMap`,
  `Papers.arxiv_2012_03156.hyperbolicMandelbrotSquare`,
  `Papers.arxiv_2012_03156.hyperbolicMandelbrotSet_eq_square`,
  `Papers.arxiv_2012_03156.hyperbolicMandelbrotSquare_geometry`,
  `Papers.arxiv_2012_03156.IsModulusBounded`,
  `Papers.arxiv_2012_03156.modulusHyperbolicMandelbrotSet_eq`: characteristic coordinate
  conjugacy, Theorem 1 ($\mathbf{M_H} = S$), geometric properties of $S$, and the alternative
  modulus Mandelbrot set $S \cup D$.
-/

@[expose] public section

open Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2012_03156

/-! ### 1. Euclidean topology on `SplitComplex ℝ` and algebraic basics -/

/-- Scoped Euclidean product topology on `SplitComplex ℝ` induced by
`QuadraticAlgebra.equivProd 1 0`. -/
scoped instance instTopologicalSpaceSplitComplex : TopologicalSpace (SplitComplex ℝ) :=
  TopologicalSpace.induced (QuadraticAlgebra.equivProd (1 : ℝ) 0) inferInstance

/-- Scoped Hausdorff property for `SplitComplex ℝ`. -/
scoped instance instT2SpaceSplitComplex : T2Space (SplitComplex ℝ) :=
  Topology.IsEmbedding.t2Space
    ⟨Topology.IsInducing.induced (QuadraticAlgebra.equivProd (1 : ℝ) 0),
      (QuadraticAlgebra.equivProd (1 : ℝ) 0).injective⟩

/-- Homeomorphism identifying `SplitComplex ℝ` with `ℝ × ℝ` via `(z.re, z.im)`. -/
def equivProdHomeomorph : SplitComplex ℝ ≃ₜ ℝ × ℝ where
  toEquiv := QuadraticAlgebra.equivProd (1 : ℝ) 0
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =]
lemma equivProdHomeomorph_apply (z : SplitComplex ℝ) :
    equivProdHomeomorph z = (z.re, z.im) := rfl

@[simp, grind =]
lemma equivProdHomeomorph_symm_apply (p : ℝ × ℝ) :
    equivProdHomeomorph.symm p = ⟨p.1, p.2⟩ := rfl

/-- Linear equivalence identifying `SplitComplex ℝ` with the Euclidean $(a, b)$-plane
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def abPlaneEquiv : SplitComplex ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  invFun p := ⟨p 0, p 1⟩
  left_inv z := by ext <;> simp
  right_inv p := by ext i; fin_cases i <;> simp

@[simp, grind =]
lemma abPlaneEquiv_apply_zero (z : SplitComplex ℝ) : abPlaneEquiv z 0 = z.re := rfl

@[simp, grind =]
lemma abPlaneEquiv_apply_one (z : SplitComplex ℝ) : abPlaneEquiv z 1 = z.im := rfl

@[simp, grind =]
lemma abPlaneEquiv_symm_apply (p : EuclideanSpace ℝ (Fin 2)) :
    abPlaneEquiv.symm p = ⟨p 0, p 1⟩ := rfl

/-- The hyperbolic imaginary unit $j \in \mathrm{SplitComplex}\,\mathbb{R}$. -/
def hyperbolicUnit : SplitComplex ℝ := QuadraticAlgebra.omega

/-- Definitional unfolding of `hyperbolicUnit`. -/
lemma hyperbolicUnit_def : hyperbolicUnit = (QuadraticAlgebra.omega : SplitComplex ℝ) := rfl

@[simp, grind =]
lemma re_hyperbolicUnit : hyperbolicUnit.re = 0 := rfl

@[simp, grind =]
lemma im_hyperbolicUnit : hyperbolicUnit.im = 1 := rfl

/-- Every hyperbolic number $z = x + j y$ decomposes in components as $x \cdot 1 + y \cdot j$. -/
lemma eq_re_add_im_mul_hyperbolicUnit (z : SplitComplex ℝ) :
    z = (algebraMap ℝ (SplitComplex ℝ) z.re) +
      (algebraMap ℝ (SplitComplex ℝ) z.im) * hyperbolicUnit := by
  ext <;> simp [hyperbolicUnit]

/-- The defining quadratic relation $j^2 = 1$. -/
@[simp]
theorem hyperbolicUnit_sq : hyperbolicUnit ^ 2 = 1 := SplitComplex.omega_sq

/-- The hyperbolic unit satisfies $j \neq 1$. -/
theorem hyperbolicUnit_ne_one : hyperbolicUnit ≠ 1 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp only [im_hyperbolicUnit, QuadraticAlgebra.im_one] at him
  norm_num at him

/-- The hyperbolic unit satisfies $j \neq -1$. -/
theorem hyperbolicUnit_ne_neg_one : hyperbolicUnit ≠ -1 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp only [im_hyperbolicUnit, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one] at him
  norm_num at him

/-- Hyperbolic conjugate $z^* = x - j y$. -/
lemma hyperbolic_star_eq (x y : ℝ) : star (⟨x, y⟩ : SplitComplex ℝ) = ⟨x, -y⟩ :=
  SplitComplex.star_mk x y

/-- Zero-divisor characterization in `SplitComplex ℝ`: $z \neq 0$ is a zero divisor iff
$z.\mathrm{re} = z.\mathrm{im}$ or $z.\mathrm{re} = -z.\mathrm{im}$. -/
theorem zeroDivisor_iff (z : SplitComplex ℝ) :
    (z ≠ 0 ∧ z ∉ nonZeroDivisors (SplitComplex ℝ)) ↔
      z ≠ 0 ∧ (z.re = z.im ∨ z.re = -z.im) := by
  rw [SplitComplex.mem_nonZeroDivisors_iff_of_isDomain, not_and_or, not_ne_iff, not_ne_iff]

/-- Over `SplitComplex ℝ`, an element is a non-zero-divisor if and only if it is a multiplicative
unit; equivalently, zero divisors have no multiplicative inverse. -/
theorem mem_nonZeroDivisors_iff_isUnit (z : SplitComplex ℝ) :
    z ∈ nonZeroDivisors (SplitComplex ℝ) ↔ IsUnit z := by
  rw [SplitComplex.mem_nonZeroDivisors_iff, SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit,
    mem_nonZeroDivisors_iff_ne_zero, isUnit_iff_ne_zero]

/-- Equivalence of `z * star z = 0` with `z.re^2 - z.im^2 = 0`. -/
theorem mul_star_eq_zero_iff (z : SplitComplex ℝ) :
    z * star z = 0 ↔ z.re ^ 2 - z.im ^ 2 = 0 := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    ← (algebraMap ℝ (SplitComplex ℝ)).map_zero, QuadraticAlgebra.algebraMap_inj,
    SplitComplex.norm_eq_re_sq_sub_im_sq]

/-- Hyperbolic modulus $\sqrt{|x^2 - y^2|} = \sqrt{|z z^*|}$. -/
noncomputable def hyperbolicModulus (z : SplitComplex ℝ) : ℝ :=
  Real.sqrt |z.re ^ 2 - z.im ^ 2|

/-- Definitional unfolding of `hyperbolicModulus`. -/
lemma hyperbolicModulus_def (z : SplitComplex ℝ) :
    hyperbolicModulus z = Real.sqrt |z.re ^ 2 - z.im ^ 2| := rfl

/-- In terms of the norm form $z z^*$, the hyperbolic modulus equals
$\sqrt{|(z z^*).\mathrm{re}|}$. -/
lemma hyperbolicModulus_eq_sqrt_abs_norm (z : SplitComplex ℝ) :
    hyperbolicModulus z = Real.sqrt |QuadraticAlgebra.norm z| := by
  rw [hyperbolicModulus_def, SplitComplex.norm_eq_re_sq_sub_im_sq]

/-- Multiplicativity of the quadratic norm on `SplitComplex ℝ`:
`QuadraticAlgebra.norm (u * z) = QuadraticAlgebra.norm u * QuadraticAlgebra.norm z`. -/
theorem hyperbolic_norm_mul (u z : SplitComplex ℝ) :
    QuadraticAlgebra.norm (u * z) = QuadraticAlgebra.norm u * QuadraticAlgebra.norm z := by
  simp only [SplitComplex.norm_eq_re_sq_sub_im_sq, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, one_mul, zero_mul, add_zero]
  ring

/-- Lorentz invariance of the hyperbolic modulus: for any unitary element
$u \in \mathrm{unitary}(\mathrm{SplitComplex}\,\mathbb{R})$ (in particular, any Lorentz boost
$\cosh t + j \sinh t$), $|(u z) (u z)^*|^{1/2} = |z z^*|^{1/2}$. -/
theorem hyperbolicModulus_lorentz_invariant (u : unitary (SplitComplex ℝ))
    (z : SplitComplex ℝ) :
    hyperbolicModulus (u.1 * z) = hyperbolicModulus z := by
  rw [hyperbolicModulus_eq_sqrt_abs_norm, hyperbolicModulus_eq_sqrt_abs_norm, hyperbolic_norm_mul,
    QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr u.2, one_mul]

/-- Lorentz boost invariance: multiplying by $\cosh t + j \sinh t$ preserves `hyperbolicModulus`.
-/
theorem hyperbolicModulus_lorentzBoost (t : ℝ) (z : SplitComplex ℝ) :
    hyperbolicModulus (⟨Real.cosh t, Real.sinh t⟩ * z) = hyperbolicModulus z := by
  have hu : (⟨Real.cosh t, Real.sinh t⟩ : SplitComplex ℝ) ∈ unitary (SplitComplex ℝ) := by
    rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary, SplitComplex.norm_eq_re_sq_sub_im_sq]
    exact Real.cosh_sq_sub_sinh_sq t
  exact hyperbolicModulus_lorentz_invariant ⟨⟨Real.cosh t, Real.sinh t⟩, hu⟩ z

/-- The hyperbolic modulus fails to be positive definite (hence is not a norm), because nonzero
zero divisors such as $1 + j$ have hyperbolic modulus $0$. -/
theorem hyperbolicModulus_witness :
    (1 + hyperbolicUnit : SplitComplex ℝ) ≠ 0 ∧
      hyperbolicModulus (1 + hyperbolicUnit) = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hre := congrArg QuadraticAlgebra.re h
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, re_hyperbolicUnit,
      add_zero, QuadraticAlgebra.re_zero] at hre
    norm_num at hre
  · simp [hyperbolicModulus, hyperbolicUnit, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-! ### 2. Boundedness, quadratic map, and hyperbolic Mandelbrot set -/

/-- A sequence $(z_n)_{n \in \mathbb{N}}$ of hyperbolic numbers is bounded if both component
sequences $(x_n)$ and $(y_n)$ are bounded in $\mathbb{R}$. -/
def IsHyperbolicBounded (z : ℕ → SplitComplex ℝ) : Prop :=
  Bornology.IsBounded (Set.range (fun n ↦ (z n).re)) ∧
    Bornology.IsBounded (Set.range (fun n ↦ (z n).im))

/-- Definitional unfolding of `IsHyperbolicBounded`. -/
lemma isHyperbolicBounded_def (z : ℕ → SplitComplex ℝ) :
    IsHyperbolicBounded z =
      (Bornology.IsBounded (Set.range (fun n ↦ (z n).re)) ∧
        Bornology.IsBounded (Set.range (fun n ↦ (z n).im))) := rfl

@[simp, grind =]
lemma isHyperbolicBounded_iff (z : ℕ → SplitComplex ℝ) :
    IsHyperbolicBounded z ↔
      Bornology.IsBounded (Set.range (fun n ↦ (z n).re)) ∧
        Bornology.IsBounded (Set.range (fun n ↦ (z n).im)) := Iff.rfl

/-- Explicit real-coordinate bound characterization of `IsHyperbolicBounded`. -/
lemma isHyperbolicBounded_iff_exists_le (z : ℕ → SplitComplex ℝ) :
    IsHyperbolicBounded z ↔ ∃ C : ℝ, ∀ n : ℕ, |(z n).re| ≤ C ∧ |(z n).im| ≤ C := by
  rw [isHyperbolicBounded_iff, isBounded_iff_forall_norm_le, isBounded_iff_forall_norm_le]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, Real.norm_eq_abs]
  constructor
  · rintro ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
    exact ⟨max C₁ C₂, fun n ↦ ⟨(hC₁ n).trans (le_max_left _ _), (hC₂ n).trans (le_max_right _ _)⟩⟩
  · rintro ⟨C, hC⟩
    exact ⟨⟨C, fun n ↦ (hC n).1⟩, ⟨C, fun n ↦ (hC n).2⟩⟩

/-- Real quadratic function $f_c(x) = x^2 + c$ for $x, c \in \mathbb{R}$. -/
def realQuadMap (c x : ℝ) : ℝ := x ^ 2 + c

/-- Definitional unfolding of `realQuadMap`. -/
lemma realQuadMap_def (c x : ℝ) : realQuadMap c x = x ^ 2 + c := rfl

@[simp, grind =]
lemma realQuadMap_apply (c x : ℝ) : realQuadMap c x = x ^ 2 + c := rfl

/-- Hyperbolic quadratic function $f_c(z) = z^2 + c$ for
$z, c \in \mathrm{SplitComplex}\,\mathbb{R}$. -/
def hyperbolicQuadMap (c z : SplitComplex ℝ) : SplitComplex ℝ := z ^ 2 + c

/-- Definitional unfolding of `hyperbolicQuadMap`. -/
lemma hyperbolicQuadMap_def (c z : SplitComplex ℝ) :
    hyperbolicQuadMap c z = z ^ 2 + c := rfl

@[simp, grind =]
lemma hyperbolicQuadMap_apply (c z : SplitComplex ℝ) :
    hyperbolicQuadMap c z = z ^ 2 + c := rfl

/-- Component formula $f_c(x + j y) = (x^2 + y^2 + a) + j(2 x y + b)$. -/
theorem hyperbolicQuadMap_mk (a b x y : ℝ) :
    hyperbolicQuadMap ⟨a, b⟩ ⟨x, y⟩ = ⟨x ^ 2 + y ^ 2 + a, 2 * x * y + b⟩ := by
  ext <;> simp [hyperbolicQuadMap, sq]; ring

/-- Hyperbolic Mandelbrot set $\mathbf{M_H}$: parameters $c$ whose critical orbit
$(f_c^n(0))_{n \in \mathbb{N}}$ is hyperbolic-bounded. -/
def hyperbolicMandelbrotSet : Set (SplitComplex ℝ) :=
  {c : SplitComplex ℝ | IsHyperbolicBounded (fun n ↦ (hyperbolicQuadMap c)^[n] 0)}

/-- Definitional unfolding of `hyperbolicMandelbrotSet`. -/
lemma hyperbolicMandelbrotSet_def :
    hyperbolicMandelbrotSet =
      {c : SplitComplex ℝ | IsHyperbolicBounded (fun n ↦ (hyperbolicQuadMap c)^[n] 0)} := rfl

@[simp, grind =]
lemma mem_hyperbolicMandelbrotSet_iff (c : SplitComplex ℝ) :
    c ∈ hyperbolicMandelbrotSet ↔ IsHyperbolicBounded (fun n ↦ (hyperbolicQuadMap c)^[n] 0) :=
  Iff.rfl

/-! ### 3. Idempotent basis, characteristic coordinates, and linear conjugacy `T` -/

/-- Idempotent basis elements $\alpha = \frac{1}{2}(1 - j)$ and $\alpha^* = \frac{1}{2}(1 + j)$
from `SplitComplex.eMinus` and `SplitComplex.ePlus`. -/
theorem idempotent_basis_props :
    (SplitComplex.eMinus : SplitComplex ℝ) ^ 2 = SplitComplex.eMinus ∧
      (SplitComplex.ePlus : SplitComplex ℝ) ^ 2 = SplitComplex.ePlus ∧
      star (SplitComplex.eMinus : SplitComplex ℝ) = SplitComplex.ePlus ∧
      (SplitComplex.eMinus : SplitComplex ℝ) ∉ nonZeroDivisors (SplitComplex ℝ) ∧
      (SplitComplex.ePlus : SplitComplex ℝ) ∉ nonZeroDivisors (SplitComplex ℝ) := by
  refine ⟨?_, ?_, SplitComplex.star_eMinus, ?_, ?_⟩
  · rw [sq]; exact SplitComplex.isIdempotentElem_eMinus
  · rw [sq]; exact SplitComplex.isIdempotentElem_ePlus
  · rw [SplitComplex.mem_nonZeroDivisors_iff_of_isDomain]; norm_num
  · rw [SplitComplex.mem_nonZeroDivisors_iff_of_isDomain]; norm_num

/-- Characteristic coordinates $X = x - y$, $Y = x + y$ realize $z = X \alpha + Y \alpha^*$ and
$z z^* = X Y$. -/
theorem charCoords_basis_and_norm (z : SplitComplex ℝ) :
    z = (z.re - z.im) • (SplitComplex.eMinus : SplitComplex ℝ) +
        (z.re + z.im) • SplitComplex.ePlus ∧
      QuadraticAlgebra.norm z = (z.re - z.im) * (z.re + z.im) :=
  ⟨SplitComplex.eq_smul_eMinus_add_smul_ePlus z, SplitComplex.norm_eq_sub_mul_add z⟩

/-- Linear isomorphism $T : \mathbf{H} \xrightarrow{\sim} \mathbf{H}$ sending $z = x + j y$ to its
characteristic-coordinate hyperbolic number $T(z) = (x - y) + j(x + y)$, given by the matrix
$\begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$. -/
noncomputable def charCoordEquiv : SplitComplex ℝ ≃ₗ[ℝ] SplitComplex ℝ where
  toFun z := ⟨z.re - z.im, z.re + z.im⟩
  map_add' z w := by ext <;> simp <;> ring
  map_smul' r z := by ext <;> simp <;> ring
  invFun w := ⟨(w.re + w.im) / 2, (w.im - w.re) / 2⟩
  left_inv z := by ext <;> dsimp <;> ring
  right_inv w := by ext <;> dsimp <;> ring

@[simp, grind =]
lemma charCoordEquiv_apply (z : SplitComplex ℝ) :
    charCoordEquiv z = ⟨z.re - z.im, z.re + z.im⟩ := rfl

@[simp, grind =]
lemma charCoordEquiv_symm_apply (w : SplitComplex ℝ) :
    charCoordEquiv.symm w = ⟨(w.re + w.im) / 2, (w.im - w.re) / 2⟩ := rfl

/-- Relation between `charCoordEquiv` and `SplitComplex.toNullCoordsAlgEquiv`:
`charCoordEquiv z` is the hyperbolic number whose components are the null coordinates of `z`. -/
lemma equivProdHomeomorph_charCoordEquiv (z : SplitComplex ℝ) :
    equivProdHomeomorph (charCoordEquiv z) = SplitComplex.toNullCoordsAlgEquiv z := rfl

/-- `charCoordEquiv` as a homeomorphism of `SplitComplex ℝ`. -/
noncomputable def charCoordHomeomorph : SplitComplex ℝ ≃ₜ SplitComplex ℝ where
  toEquiv := charCoordEquiv.toEquiv
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (((fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 + p.2)) ∘ equivProdHomeomorph))
    exact ((continuous_fst.sub continuous_snd).prodMk
      (continuous_fst.add continuous_snd)).comp equivProdHomeomorph.continuous
  continuous_invFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (((fun p : ℝ × ℝ ↦ ((p.1 + p.2) / 2, (p.2 - p.1) / 2)) ∘ equivProdHomeomorph))
    exact (((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_snd.sub continuous_fst).div_const 2)).comp equivProdHomeomorph.continuous

@[simp, grind =]
lemma charCoordHomeomorph_apply (z : SplitComplex ℝ) :
    charCoordHomeomorph z = charCoordEquiv z := rfl

@[simp, grind =]
lemma charCoordHomeomorph_symm_apply (w : SplitComplex ℝ) :
    charCoordHomeomorph.symm w = charCoordEquiv.symm w := rfl

/-- Matrix representation of $T$ as $\begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$ acting on
column vectors $\begin{pmatrix} x \\ y \end{pmatrix}$. -/
def charCoordMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => 1
  | 0, 1 => -1
  | 1, 0 => 1
  | 1, 1 => 1

/-- Action of `charCoordEquiv` on coordinate vectors `![z.re, z.im]` via matrix
multiplication by `charCoordMatrix`. -/
theorem charCoordEquiv_matrix (z : SplitComplex ℝ) :
    ![(charCoordEquiv z).re, (charCoordEquiv z).im] =
      charCoordMatrix *ᵥ ![z.re, z.im] := by
  ext i
  fin_cases i <;> simp [charCoordMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Single-step characteristic-coordinate conjugation:
$T(f_c(z)) = f_{c_1}(X) + j f_{c_2}(Y)$. -/
theorem charCoordEquiv_hyperbolicQuadMap (c z : SplitComplex ℝ) :
    charCoordEquiv (hyperbolicQuadMap c z) =
      ⟨realQuadMap (c.re - c.im) (z.re - z.im), realQuadMap (c.re + c.im) (z.re + z.im)⟩ := by
  ext <;> simp [hyperbolicQuadMap, realQuadMap, sq] <;> ring

/-- Inductive characteristic-coordinate conjugation for all $n \in \mathbb{N}$:
$T(f_c^n(z)) = f_{c_1}^n(X) + j f_{c_2}^n(Y)$. -/
theorem charCoordEquiv_iterate_hyperbolicQuadMap (c z : SplitComplex ℝ) (n : ℕ) :
    charCoordEquiv ((hyperbolicQuadMap c)^[n] z) =
      ⟨(realQuadMap (c.re - c.im))^[n] (z.re - z.im),
        (realQuadMap (c.re + c.im))^[n] (z.re + z.im)⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [charCoordEquiv_hyperbolicQuadMap]
    have hre := congrArg QuadraticAlgebra.re ih
    have him := congrArg QuadraticAlgebra.im ih
    dsimp only [charCoordEquiv_apply] at hre him
    rw [hre, him]

/-- Boundedness equivalence: a hyperbolic sequence $(z_n)$ is bounded if and only if
$(T(z_n))$ is bounded. -/
theorem isHyperbolicBounded_charCoordEquiv_iff (z : ℕ → SplitComplex ℝ) :
    IsHyperbolicBounded (fun n ↦ charCoordEquiv (z n)) ↔ IsHyperbolicBounded z := by
  simp only [isHyperbolicBounded_iff_exists_le, charCoordEquiv_apply]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n ↦ ?_⟩
    have h1 := abs_le.mp (hC n).1
    have h2 := abs_le.mp (hC n).2
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rintro ⟨C, hC⟩
    refine ⟨2 * C, fun n ↦ ?_⟩
    have h1 := abs_le.mp (hC n).1
    have h2 := abs_le.mp (hC n).2
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-! ### 4. Theorem 1: Hyperbolic Mandelbrot set equals the filled square `S` -/

/-- The filled square
$S = \{c = a + j b \in \mathbf{H} \mid -2 \le a - b \le 1/4,\; -2 \le a + b \le 1/4\}$. -/
def hyperbolicMandelbrotSquare : Set (SplitComplex ℝ) :=
  {c : SplitComplex ℝ | c.re - c.im ∈ Set.Icc (-2 : ℝ) (1 / 4) ∧
    c.re + c.im ∈ Set.Icc (-2 : ℝ) (1 / 4)}

/-- Definitional unfolding of `hyperbolicMandelbrotSquare`. -/
lemma hyperbolicMandelbrotSquare_def :
    hyperbolicMandelbrotSquare =
      {c : SplitComplex ℝ | c.re - c.im ∈ Set.Icc (-2 : ℝ) (1 / 4) ∧
        c.re + c.im ∈ Set.Icc (-2 : ℝ) (1 / 4)} := rfl

@[simp, grind =]
lemma mem_hyperbolicMandelbrotSquare_iff (c : SplitComplex ℝ) :
    c ∈ hyperbolicMandelbrotSquare ↔
      c.re - c.im ∈ Set.Icc (-2 : ℝ) (1 / 4) ∧
        c.re + c.im ∈ Set.Icc (-2 : ℝ) (1 / 4) := Iff.rfl

private lemma iterate_quadraticMap_ofReal (x y : ℝ) (n : ℕ) :
    (Complex.quadraticMap (x : ℂ))^[n] (y : ℂ) = (((realQuadMap x)^[n] y : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Complex.quadraticMap_def, realQuadMap_def]
    push_cast; rfl

/-- Real sequence boundedness characterization of the real slice of the complex Mandelbrot set:
`realQuadMap c^[n] 0` is bounded iff `c ∈ [-2, 1/4]`. -/
theorem isBounded_range_iterate_realQuadMap_zero_iff (c : ℝ) :
    Bornology.IsBounded (Set.range (fun n ↦ (realQuadMap c)^[n] 0)) ↔
      c ∈ Set.Icc (-2 : ℝ) (1 / 4) := by
  rw [← Complex.ofReal_mem_mandelbrotSet_iff, Complex.mem_mandelbrotSet_iff,
    Polynomial.mem_filledJuliaSet_iff, Complex.eval_quadraticPoly_eq_quadraticMap]
  have hnorm : ∀ n : ℕ, ‖(Complex.quadraticMap (c : ℂ))^[n] 0‖ = |(realQuadMap c)^[n] 0| := by
    intro n
    have h := iterate_quadraticMap_ofReal c 0 n
    rw [Complex.ofReal_zero] at h
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  simp only [isBounded_iff_forall_norm_le, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, hnorm, Real.norm_eq_abs]

/-- **Theorem 1**: For $f_c(z) = z^2 + c$ over the hyperbolic numbers, $\mathbf{M_H} = S$. -/
theorem hyperbolicMandelbrotSet_eq_square :
    hyperbolicMandelbrotSet = hyperbolicMandelbrotSquare := by
  ext c
  rw [mem_hyperbolicMandelbrotSet_iff, mem_hyperbolicMandelbrotSquare_iff,
    ← isHyperbolicBounded_charCoordEquiv_iff]
  have hiter : (fun n ↦ charCoordEquiv ((hyperbolicQuadMap c)^[n] 0)) =
      fun n ↦ ⟨(realQuadMap (c.re - c.im))^[n] 0, (realQuadMap (c.re + c.im))^[n] 0⟩ := by
    funext n
    simpa using charCoordEquiv_iterate_hyperbolicQuadMap c 0 n
  rw [hiter, isHyperbolicBounded_iff]
  exact and_congr (isBounded_range_iterate_realQuadMap_zero_iff _)
    (isBounded_range_iterate_realQuadMap_zero_iff _)

/-- Geometric properties of the square $S$ in the Euclidean $(a, b)$-plane: its intersection
with the $a$-axis ($b = 0$) is $[-2, 1/4]$ (its main diagonal between the opposite vertices
$v_0 = 1/4$ and $v_2 = -2$), its intersection with the $b$-axis ($a = 0$) is $[-1/4, 1/4]$
(boundary intercepts $\pm 1/4$), `abPlaneEquiv '' hyperbolicMandelbrotSquare` is the convex hull of
the four vertices $v_0 = \langle 1/4, 0\rangle$, $v_1 = \langle -7/8, 9/8\rangle$,
$v_2 = \langle -2, 0\rangle$, $v_3 = \langle -7/8, -9/8\rangle$, consecutive edges are mutually
orthogonal in `EuclideanSpace ℝ (Fin 2)`, and all four side lengths equal $\frac{9}{8}\sqrt{2}$. -/
theorem hyperbolicMandelbrotSquare_geometry :
    ({a : ℝ | (⟨a, 0⟩ : SplitComplex ℝ) ∈ hyperbolicMandelbrotSquare} =
      Set.Icc (-2 : ℝ) (1 / 4)) ∧
      ({b : ℝ | (⟨0, b⟩ : SplitComplex ℝ) ∈ hyperbolicMandelbrotSquare} =
        Set.Icc (-(1 / 4) : ℝ) (1 / 4)) ∧
      (let v₀ : SplitComplex ℝ := ⟨1 / 4, 0⟩
      let v₁ : SplitComplex ℝ := ⟨-(7 / 8), 9 / 8⟩
      let v₂ : SplitComplex ℝ := ⟨-2, 0⟩
      let v₃ : SplitComplex ℝ := ⟨-(7 / 8), -(9 / 8)⟩
      abPlaneEquiv '' hyperbolicMandelbrotSquare =
        convexHull ℝ {abPlaneEquiv v₀, abPlaneEquiv v₁, abPlaneEquiv v₂, abPlaneEquiv v₃} ∧
      dist (abPlaneEquiv v₀) (abPlaneEquiv v₁) = (9 / 8 : ℝ) * Real.sqrt 2 ∧
      dist (abPlaneEquiv v₁) (abPlaneEquiv v₂) = (9 / 8 : ℝ) * Real.sqrt 2 ∧
      dist (abPlaneEquiv v₂) (abPlaneEquiv v₃) = (9 / 8 : ℝ) * Real.sqrt 2 ∧
      dist (abPlaneEquiv v₃) (abPlaneEquiv v₀) = (9 / 8 : ℝ) * Real.sqrt 2 ∧
      inner ℝ (abPlaneEquiv v₁ - abPlaneEquiv v₀) (abPlaneEquiv v₂ - abPlaneEquiv v₁) = 0 ∧
      inner ℝ (abPlaneEquiv v₂ - abPlaneEquiv v₁) (abPlaneEquiv v₃ - abPlaneEquiv v₂) = 0 ∧
      inner ℝ (abPlaneEquiv v₃ - abPlaneEquiv v₂) (abPlaneEquiv v₀ - abPlaneEquiv v₃) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext a; simp [mem_hyperbolicMandelbrotSquare_iff]
  · ext b
    simp only [Set.mem_ofPred_eq, mem_hyperbolicMandelbrotSquare_iff, zero_sub, zero_add,
      Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro v₀ v₁ v₂ v₃
    have hedge_dist : ∀ p q : SplitComplex ℝ,
        |p.re - q.re| ^ 2 + |p.im - q.im| ^ 2 = (9 / 8 : ℝ) ^ 2 * 2 →
          dist (abPlaneEquiv p) (abPlaneEquiv q) = (9 / 8 : ℝ) * Real.sqrt 2 := by
      intro p q hpq
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [abPlaneEquiv_apply_zero, abPlaneEquiv_apply_one, Real.dist_eq]
      rw [hpq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hv₀ : v₀ ∈ hyperbolicMandelbrotSquare := by
        rw [mem_hyperbolicMandelbrotSquare_iff]; norm_num [v₀]
      have hv₁ : v₁ ∈ hyperbolicMandelbrotSquare := by
        rw [mem_hyperbolicMandelbrotSquare_iff]; norm_num [v₁]
      have hv₂ : v₂ ∈ hyperbolicMandelbrotSquare := by
        rw [mem_hyperbolicMandelbrotSquare_iff]; norm_num [v₂]
      have hv₃ : v₃ ∈ hyperbolicMandelbrotSquare := by
        rw [mem_hyperbolicMandelbrotSquare_iff]; norm_num [v₃]
      have hconvS : Convex ℝ hyperbolicMandelbrotSquare := by
        intro x hx y hy a b ha hb _
        rw [mem_hyperbolicMandelbrotSquare_iff] at hx hy ⊢
        have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
        rw [Set.mem_Icc] at hx1 hx2 hy1 hy2 ⊢
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_smul,
          QuadraticAlgebra.im_smul, smul_eq_mul]
        constructor
        · constructor <;> nlinarith
        · constructor <;> nlinarith
      have hconvImg : Convex ℝ (abPlaneEquiv '' hyperbolicMandelbrotSquare) :=
        hconvS.linear_image abPlaneEquiv.toLinearMap
      have hsub : convexHull ℝ
          {abPlaneEquiv v₀, abPlaneEquiv v₁, abPlaneEquiv v₂, abPlaneEquiv v₃} ⊆
          abPlaneEquiv '' hyperbolicMandelbrotSquare := by
        rw [hconvImg.convexHull_subset_iff]
        rintro p (rfl | rfl | rfl | rfl)
        · exact ⟨v₀, hv₀, rfl⟩
        · exact ⟨v₁, hv₁, rfl⟩
        · exact ⟨v₂, hv₂, rfl⟩
        · exact ⟨v₃, hv₃, rfl⟩
      refine Set.Subset.antisymm ?_ hsub
      rintro p ⟨c, hc, rfl⟩
      rw [mem_hyperbolicMandelbrotSquare_iff, Set.mem_Icc, Set.mem_Icc] at hc
      set s₁ : ℝ := (1 / 4 - (c.re - c.im)) / (9 / 4)
      set s₂ : ℝ := (1 / 4 - (c.re + c.im)) / (9 / 4)
      set w₀ : ℝ := (1 - s₁) * (1 - s₂)
      set w₁ : ℝ := s₁ * (1 - s₂)
      set w₂ : ℝ := s₁ * s₂
      set w₃ : ℝ := (1 - s₁) * s₂
      have hs₁0 : 0 ≤ s₁ := by dsimp [s₁]; linarith [hc.1.2]
      have hs₁1 : s₁ ≤ 1 := by dsimp [s₁]; linarith [hc.1.1]
      have hs₂0 : 0 ≤ s₂ := by dsimp [s₂]; linarith [hc.2.2]
      have hs₂1 : s₂ ≤ 1 := by dsimp [s₂]; linarith [hc.2.1]
      have hw₀ : 0 ≤ w₀ := mul_nonneg (by linarith) (by linarith)
      have hw₁ : 0 ≤ w₁ := mul_nonneg hs₁0 (by linarith)
      have hw₂ : 0 ≤ w₂ := mul_nonneg hs₁0 hs₂0
      have hw₃ : 0 ≤ w₃ := mul_nonneg (by linarith) hs₂0
      have hwsum : w₀ + w₁ + w₂ + w₃ = 1 := by dsimp [w₀, w₁, w₂, w₃]; ring
      have hc_eq : c = w₀ • v₀ + w₁ • v₁ + w₂ • v₂ + w₃ • v₃ := by
        ext
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul,
            v₀, v₁, v₂, v₃]
          dsimp [w₀, w₁, w₂, w₃, s₁, s₂]; ring
        · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul,
            v₀, v₁, v₂, v₃]
          dsimp [w₀, w₁, w₂, w₃, s₁, s₂]; ring
      have heq_comb : abPlaneEquiv c =
          w₀ • abPlaneEquiv v₀ + w₁ • abPlaneEquiv v₁ +
            w₂ • abPlaneEquiv v₂ + w₃ • abPlaneEquiv v₃ := by
        rw [hc_eq]
        simp only [map_add, map_smul]
      let f : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
        ![abPlaneEquiv v₀, abPlaneEquiv v₁, abPlaneEquiv v₂, abPlaneEquiv v₃]
      let w : Fin 4 → ℝ := ![w₀, w₁, w₂, w₃]
      have hsum1 : ∑ i : Fin 4, w i = 1 := by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, w]
        linarith
      have hmem : Finset.univ.centerMass w f ∈ convexHull ℝ (Set.range f) := by
        refine Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ ?_)
          (by rw [hsum1]; norm_num) (fun i _ ↦ Set.mem_range_self i)
        fin_cases i <;> simp [w, hw₀, hw₁, hw₂, hw₃]
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1] at hmem
      have hrange : Set.range f =
          {abPlaneEquiv v₀, abPlaneEquiv v₁, abPlaneEquiv v₂, abPlaneEquiv v₃} := by
        ext x
        simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
          Set.mem_singleton_iff, f]
        tauto
      have hsum_eq : ∑ i : Fin 4, w i • f i = abPlaneEquiv c := by
        rw [heq_comb]
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, w, f, add_assoc]
      rw [hrange, hsum_eq] at hmem
      exact hmem
    · exact hedge_dist v₀ v₁ (by norm_num [v₀, v₁])
    · exact hedge_dist v₁ v₂ (by norm_num [v₁, v₂])
    · exact hedge_dist v₂ v₃ (by norm_num [v₂, v₃])
    · exact hedge_dist v₃ v₀ (by norm_num [v₃, v₀])
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, abPlaneEquiv_apply_zero, abPlaneEquiv_apply_one, v₀, v₁, v₂,
        RCLike.inner_apply, conj_trivial]
      norm_num
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, abPlaneEquiv_apply_zero, abPlaneEquiv_apply_one, v₁, v₂, v₃,
        RCLike.inner_apply, conj_trivial]
      norm_num
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, abPlaneEquiv_apply_zero, abPlaneEquiv_apply_one, v₂, v₃, v₀,
        RCLike.inner_apply, conj_trivial]
      norm_num

/-! ### 5. Alternative modulus boundedness from Blankers et al. [2] -/

/-- Alternative boundedness notion: $(z_n)$ is modulus-bounded if $(|z_n z_n^*|)_{n \in \mathbb{N}}
= (|x_n^2 - y_n^2|)_{n \in \mathbb{N}}$ is bounded. -/
def IsModulusBounded (z : ℕ → SplitComplex ℝ) : Prop :=
  Bornology.IsBounded (Set.range (fun n ↦ |(z n).re ^ 2 - (z n).im ^ 2|))

/-- Definitional unfolding of `IsModulusBounded`. -/
lemma isModulusBounded_def (z : ℕ → SplitComplex ℝ) :
    IsModulusBounded z =
      Bornology.IsBounded (Set.range (fun n ↦ |(z n).re ^ 2 - (z n).im ^ 2|)) := rfl

@[simp, grind =]
lemma isModulusBounded_iff (z : ℕ → SplitComplex ℝ) :
    IsModulusBounded z ↔
      Bornology.IsBounded (Set.range (fun n ↦ |(z n).re ^ 2 - (z n).im ^ 2|)) := Iff.rfl

/-- Every sequence of zero divisors is modulus-bounded. -/
theorem isModulusBounded_of_zeroDivisors (z : ℕ → SplitComplex ℝ)
    (hz : ∀ n, (z n).re = (z n).im ∨ (z n).re = -(z n).im) : IsModulusBounded z := by
  rw [isModulusBounded_iff, isBounded_iff_forall_norm_le]
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases hz n with h | h <;> simp [h]

/-- The two diagonals $D = \{a + j b \mid a = b \lor a = -b\}$ (zero divisors together with $0$).
-/
def hyperbolicDiagonals : Set (SplitComplex ℝ) :=
  {c : SplitComplex ℝ | c.re = c.im ∨ c.re = -c.im}

@[simp, grind =]
lemma mem_hyperbolicDiagonals_iff (c : SplitComplex ℝ) :
    c ∈ hyperbolicDiagonals ↔ c.re = c.im ∨ c.re = -c.im := Iff.rfl

/-- Alternative hyperbolic Mandelbrot set using `IsModulusBounded`. -/
def modulusHyperbolicMandelbrotSet : Set (SplitComplex ℝ) :=
  {c : SplitComplex ℝ | IsModulusBounded (fun n ↦ (hyperbolicQuadMap c)^[n] 0)}

@[simp, grind =]
lemma mem_modulusHyperbolicMandelbrotSet_iff (c : SplitComplex ℝ) :
    c ∈ modulusHyperbolicMandelbrotSet ↔
      IsModulusBounded (fun n ↦ (hyperbolicQuadMap c)^[n] 0) := Iff.rfl

private lemma abs_tendsto_atTop_of_not_mem_Icc {c : ℝ} (hc : c ∉ Set.Icc (-2 : ℝ) (1 / 4)) :
    Filter.Tendsto (fun n ↦ |(realQuadMap c)^[n] 0|) Filter.atTop Filter.atTop := by
  have hnotM : (c : ℂ) ∉ Complex.mandelbrotSet := by
    rwa [Complex.ofReal_mem_mandelbrotSet_iff]
  rw [Complex.mem_mandelbrotSet_iff] at hnotM
  have hesc : Filter.Tendsto (fun n ↦ ‖(Complex.quadraticMap (c : ℂ))^[n] 0‖)
      Filter.atTop Filter.atTop := by
    rw [← Complex.eval_quadraticPoly_eq_quadraticMap c]
    exact (Polynomial.mem_escapingSet_iff_tendsto_norm_atTop
      (by simp)).mp hnotM
  refine hesc.congr fun n ↦ ?_
  have h := iterate_quadraticMap_ofReal c 0 n
  rw [Complex.ofReal_zero] at h
  rw [h, Complex.norm_real, Real.norm_eq_abs]

/-- Under modulus boundedness, the hyperbolic Mandelbrot set equals $S \cup D$. -/
theorem modulusHyperbolicMandelbrotSet_eq :
    modulusHyperbolicMandelbrotSet = hyperbolicMandelbrotSquare ∪ hyperbolicDiagonals := by
  ext c
  rw [mem_modulusHyperbolicMandelbrotSet_iff, Set.mem_union, mem_hyperbolicMandelbrotSquare_iff,
    mem_hyperbolicDiagonals_iff, isModulusBounded_iff]
  have hnorm_eq : ∀ n : ℕ, |((hyperbolicQuadMap c)^[n] 0).re ^ 2 -
      ((hyperbolicQuadMap c)^[n] 0).im ^ 2| =
      |(realQuadMap (c.re - c.im))^[n] 0| * |(realQuadMap (c.re + c.im))^[n] 0| := by
    intro n
    have hT := charCoordEquiv_iterate_hyperbolicQuadMap c 0 n
    simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, sub_self, add_zero] at hT
    have h1 : ((hyperbolicQuadMap c)^[n] 0).re - ((hyperbolicQuadMap c)^[n] 0).im =
        (realQuadMap (c.re - c.im))^[n] 0 := by
      simpa using congrArg QuadraticAlgebra.re hT
    have h2 : ((hyperbolicQuadMap c)^[n] 0).re + ((hyperbolicQuadMap c)^[n] 0).im =
        (realQuadMap (c.re + c.im))^[n] 0 := congrArg QuadraticAlgebra.im hT
    have hmul : ((hyperbolicQuadMap c)^[n] 0).re ^ 2 - ((hyperbolicQuadMap c)^[n] 0).im ^ 2 =
        ((realQuadMap (c.re - c.im))^[n] 0) * ((realQuadMap (c.re + c.im))^[n] 0) := by
      rw [← h1, ← h2]; ring
    rw [hmul, abs_mul]
  simp_rw [hnorm_eq]
  have hz_zero : ∀ {d : ℝ}, d = 0 → ∀ n : ℕ, 1 ≤ n → (realQuadMap d)^[n] 0 = 0 := by
    intro d hd n hn
    subst hd
    cases n with
    | zero => omega
    | succ k =>
      induction k with
      | zero => simp [realQuadMap]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (Nat.succ_pos k)]
        simp [realQuadMap]
  constructor
  · intro hbdd
    rw [isBounded_iff_forall_norm_le] at hbdd
    obtain ⟨M, hM⟩ := hbdd
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      Real.norm_eq_abs] at hM
    by_cases hD : c.re = c.im ∨ c.re = -c.im
    · exact Or.inr hD
    · left
      rw [not_or] at hD
      have hc1_ne : c.re - c.im ≠ 0 := sub_ne_zero.mpr hD.1
      have hc2_ne : c.re + c.im ≠ 0 := mt add_eq_zero_iff_eq_neg.mp hD.2
      have hdiv_step : ∀ {d₁ d₂ : ℝ}, d₁ ≠ 0 → d₂ ∉ Set.Icc (-2 : ℝ) (1 / 4) →
          ¬ ∃ M : ℝ, ∀ n : ℕ, |(realQuadMap d₁)^[n] 0| * |(realQuadMap d₂)^[n] 0| ≤ M := by
        intro d₁ d₂ hd₁ hd₂ ⟨M, hM⟩
        have hpos₁ : 0 < |d₁| := abs_pos.mpr hd₁
        have htend₂ := abs_tendsto_atTop_of_not_mem_Icc hd₂
        set B : ℝ :=
          max 1 (max (2 * (max M 0 + 1) ^ 2 / |d₁|) (2 * (max M 0 + 1) / |d₁|)) + 1
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend₂.eventually_ge_atTop B)
        have hyN : B ≤ |(realQuadMap d₂)^[N] 0| := hN N le_rfl
        have hyN1 : B ≤ |(realQuadMap d₂)^[N + 1] 0| := hN (N + 1) (Nat.le_succ N)
        set xN : ℝ := (realQuadMap d₁)^[N] 0
        set yN : ℝ := (realQuadMap d₂)^[N] 0
        have hx_sum : |d₁| ≤ xN ^ 2 + |realQuadMap d₁ xN| := by
          have htri := abs_add_le (xN ^ 2 + d₁) (-xN ^ 2)
          have hcancel : xN ^ 2 + d₁ + -xN ^ 2 = d₁ := by ring
          rw [hcancel, abs_neg, abs_of_nonneg (sq_nonneg xN), add_comm, ← realQuadMap_def] at htri
          exact htri
        have hM1 : 0 < max M 0 + 1 := by positivity
        rcases le_or_gt (|d₁| / 2) (xN ^ 2) with hsq | hsq
        · have hB1 : 1 < B := by
            have h1 : (1 : ℝ) ≤ max 1
                (max (2 * (max M 0 + 1) ^ 2 / |d₁|) (2 * (max M 0 + 1) / |d₁|)) :=
              le_max_left _ _
            dsimp [B]; linarith
          have hy1 : 1 < |yN| := hB1.trans_le hyN
          have hyB2 : 2 * (max M 0 + 1) ^ 2 / |d₁| < |yN| :=
            lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right (1 : ℝ) _))
              (lt_of_lt_of_le (lt_add_one _) hyN)
          have hy_gt : 2 * (max M 0 + 1) ^ 2 / |d₁| < |yN| ^ 2 :=
            hyB2.trans (by nlinarith)
          have hprod_sq : (max M 0 + 1) ^ 2 < (|xN| * |yN|) ^ 2 := by
            rw [mul_pow, sq_abs]
            have hdiv : (max M 0 + 1) ^ 2 < (|d₁| / 2) * |yN| ^ 2 := by
              rw [div_lt_iff₀ hpos₁] at hy_gt
              linarith
            exact hdiv.trans_le (mul_le_mul_of_nonneg_right hsq (sq_nonneg |yN|))
          have hlt : max M 0 + 1 < |xN| * |yN| := by
            by_contra hle; push Not at hle
            have hle2 : (|xN| * |yN|) ^ 2 ≤ (max M 0 + 1) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hle 2
            linarith
          have hMN := hM N
          change |xN| * |yN| ≤ M at hMN
          linarith [le_max_left M 0]
        · have hnext_ge : |d₁| / 2 < |realQuadMap d₁ xN| := by linarith
          have hy1_gt : 2 * (max M 0 + 1) / |d₁| < |(realQuadMap d₂)^[N + 1] 0| :=
            lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right (1 : ℝ) _))
              (lt_of_lt_of_le (lt_add_one _) hyN1)
          have hx1_eq : (realQuadMap d₁)^[N + 1] 0 = realQuadMap d₁ xN :=
            Function.iterate_succ_apply' _ _ _
          have hprod : max M 0 + 1 <
              |(realQuadMap d₁)^[N + 1] 0| * |(realQuadMap d₂)^[N + 1] 0| := by
            rw [hx1_eq]
            have hlt1 : max M 0 + 1 < (|d₁| / 2) * |(realQuadMap d₂)^[N + 1] 0| := by
              rw [div_lt_iff₀ hpos₁] at hy1_gt
              linarith
            have hy1_pos : 0 < |(realQuadMap d₂)^[N + 1] 0| := lt_of_le_of_lt (by positivity) hy1_gt
            exact hlt1.trans (mul_lt_mul_of_pos_right hnext_ge hy1_pos)
          have hMN1 := hM (N + 1)
          linarith [le_max_left M 0]
      by_contra hnotS
      rw [not_and_or] at hnotS
      rcases hnotS with hc1_not | hc2_not
      · refine hdiv_step hc2_ne hc1_not ⟨M, fun n ↦ ?_⟩
        have hn := hM n
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hn
        linarith [mul_comm |(realQuadMap (c.re - c.im))^[n] 0|
          |(realQuadMap (c.re + c.im))^[n] 0|]
      · refine hdiv_step hc1_ne hc2_not ⟨M, fun n ↦ ?_⟩
        have hn := hM n
        rwa [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hn
  · rintro (hS | hD)
    · have hcM : c ∈ hyperbolicMandelbrotSet := hyperbolicMandelbrotSet_eq_square ▸ hS
      rw [mem_hyperbolicMandelbrotSet_iff, ← isHyperbolicBounded_charCoordEquiv_iff,
        isHyperbolicBounded_iff_exists_le] at hcM
      obtain ⟨C, hC⟩ := hcM
      rw [isBounded_iff_forall_norm_le]
      refine ⟨C ^ 2, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hT := hC n
      rw [charCoordEquiv_iterate_hyperbolicQuadMap] at hT
      simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, sub_self, add_zero] at hT
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact (mul_le_mul hT.1 hT.2 (abs_nonneg _) (le_trans (abs_nonneg _) hT.1)).trans
        (sq C).symm.le
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      rcases hD with h | h
      · have h0 : c.re - c.im = 0 := sub_eq_zero.mpr h
        cases n with
        | zero => simp
        | succ k => simp [hz_zero h0 (k + 1) (Nat.succ_pos k)]
      · have h0 : c.re + c.im = 0 := add_eq_zero_iff_eq_neg.mpr h
        cases n with
        | zero => simp
        | succ k => simp [hz_zero h0 (k + 1) (Nat.succ_pos k)]

end Papers.arxiv_2012_03156
