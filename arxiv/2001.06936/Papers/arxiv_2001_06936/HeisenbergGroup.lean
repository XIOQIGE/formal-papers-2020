module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Symplectic Matrix and the Heisenberg Group $\mathbb{H}^n$

This module formalizes the symplectic matrix $J$ and the $n$-dimensional Heisenberg group
$\mathbb{H}^n = \mathbb{R}^{2n} \times \mathbb{R}$ from Section 1 and Section 2 of Pablo Rocha,
*"$L^p$-improving properties of certain singular measures on the Heisenberg group"*
(`arXiv:2001.06936v2`):

- The standard $2n \times 2n$ skew-symmetric symplectic matrix `symplecticJ n` and its algebraic
  properties **a)–d)** (`symplecticJ_mul_self`, `symplecticJ_transpose`,
  `dotProduct_symplecticJ_self`, `dotProduct_symplecticJ_skew`).
- The $n$-dimensional Heisenberg group `HeisenbergGroup n` ($\mathbb{H}^n = \mathbb{R}^{2n} \times
  \mathbb{R}$) with group law $(x, t) \cdot (y, s) = (x + y, t + s + x^T J y)$, product topology,
  bi-invariant Lebesgue Haar measure, and parabolic dilations $\delta_r(x, t) = (r x, r^2 t)$.

## Main declarations

- `Papers.arxiv_2001_06936.symplecticJ`, `Papers.arxiv_2001_06936.symplecticJ_mul_self`,
  `Papers.arxiv_2001_06936.symplecticJ_transpose`,
  `Papers.arxiv_2001_06936.dotProduct_symplecticJ_self`,
  `Papers.arxiv_2001_06936.dotProduct_symplecticJ_skew`,
  `Papers.arxiv_2001_06936.symplecticForm`.
- `Papers.arxiv_2001_06936.HeisenbergGroup`,
  `Papers.arxiv_2001_06936.HeisenbergGroup.dilation`,
  `Papers.arxiv_2001_06936.HeisenbergGroup.lintegral_comp_dilation`,
  `Papers.arxiv_2001_06936.HeisenbergGroup.integral_comp_dilation`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - `\label{matrix J}`, Section 2 **a)–d)** (`L70–L76`, `L164–L180`): `symplecticJ`,
    `symplecticJ_mul_self`, `symplecticJ_transpose`, `dotProduct_symplecticJ_self`,
    `dotProduct_symplecticJ_skew`.
  - Section 1 (`L77–L84`) and Section 3 (`L313–L314`): `HeisenbergGroup`,
    `HeisenbergGroup.dilation`, `HeisenbergGroup.lintegral_comp_dilation`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2001_06936

/-! ### 1. Standard Symplectic Matrix $J$ and Properties a)–d) -/

section SymplecticMatrix

/-- Canonical equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)`. -/
def sumEquivTwoMul (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp]
theorem sumEquivTwoMul_apply_left (n : ℕ) (i : Fin n) :
    (sumEquivTwoMul n (Sum.inl i)).val = i.val := by rfl

@[simp]
theorem sumEquivTwoMul_apply_right (n : ℕ) (i : Fin n) :
    (sumEquivTwoMul n (Sum.inr i)).val = n + i.val := by rfl

private lemma sumEquivTwoMul_inl (n : ℕ) (i : Fin n) :
    sumEquivTwoMul n (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by rfl)

private lemma sumEquivTwoMul_inr (n : ℕ) (i : Fin n) :
    sumEquivTwoMul n (Sum.inr i) = ⟨n + i.val, by omega⟩ := Fin.ext (by rfl)

/-- The standard $2n \times 2n$ skew-symmetric symplectic matrix
$J = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$. -/
def symplecticJ (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦
    if i.val < n ∧ j.val = n + i.val then 1
    else if n ≤ i.val ∧ i.val = n + j.val then -1
    else 0

/-- Entrywise evaluation formula for `symplecticJ n`. -/
theorem symplecticJ_apply (n : ℕ) (i j : Fin (2 * n)) :
    symplecticJ n i j =
      if i.val < n ∧ j.val = n + i.val then 1
      else if n ≤ i.val ∧ i.val = n + j.val then -1
      else 0 := by rfl

/-- Reindexing `symplecticJ n` along `sumEquivTwoMul n` yields
`Matrix.fromBlocks 0 1 (-1) 0`. -/
theorem symplecticJ_submatrix_sumEquivTwoMul (n : ℕ) :
    (symplecticJ n).submatrix (sumEquivTwoMul n) (sumEquivTwoMul n) =
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0 := by
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [Matrix.submatrix_apply, sumEquivTwoMul_apply_left, symplecticJ_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
      have hi : i.val < n := i.isLt
      have hj : j.val < n := j.isLt
      simp [hi, show j.val ≠ n + i.val by omega, show ¬ n ≤ i.val by omega]
    | inr j =>
      simp only [Matrix.submatrix_apply, sumEquivTwoMul_apply_left, sumEquivTwoMul_apply_right,
        symplecticJ_apply, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
      have hi : i.val < n := i.isLt
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have hval : j.val ≠ i.val := fun h ↦ hij (Fin.ext h.symm)
        simp [hi, show ¬ n ≤ i.val by omega, hij, hval]
  | inr i =>
    cases b with
    | inl j =>
      simp only [Matrix.submatrix_apply, sumEquivTwoMul_apply_right, sumEquivTwoMul_apply_left,
        symplecticJ_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply]
      have hi : ¬ n + i.val < n := by omega
      have hge : n ≤ n + i.val := by omega
      by_cases hij : i = j
      · subst hij; simp [hi, hge]
      · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hi, hge, hij, hval]
    | inr j =>
      simp only [Matrix.submatrix_apply, sumEquivTwoMul_apply_right, symplecticJ_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      simp [show ¬ n + i.val < n by omega, show n ≤ n + i.val by omega,
        show i.val ≠ n + j.val by omega]

/-- Property **a)**: $J^2 = -I_{2n}$. -/
theorem symplecticJ_mul_self (n : ℕ) : symplecticJ n * symplecticJ n = -1 := by
  apply Matrix.submatrix_injective (sumEquivTwoMul n).surjective (sumEquivTwoMul n).surjective
  dsimp only
  rw [Matrix.submatrix_mul (he₂ := (sumEquivTwoMul n).bijective),
    symplecticJ_submatrix_sumEquivTwoMul, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply, (sumEquivTwoMul n).injective.eq_iff]

/-- Property **b)**: $J^T = -J$. -/
theorem symplecticJ_transpose (n : ℕ) : (symplecticJ n)ᵀ = -symplecticJ n := by
  apply Matrix.submatrix_injective (sumEquivTwoMul n).surjective (sumEquivTwoMul n).surjective
  dsimp only
  have hneg : (-symplecticJ n).submatrix (sumEquivTwoMul n) (sumEquivTwoMul n) =
      -((symplecticJ n).submatrix (sumEquivTwoMul n) (sumEquivTwoMul n)) := rfl
  rw [← Matrix.transpose_submatrix, hneg, symplecticJ_submatrix_sumEquivTwoMul,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

/-- Property **d)**: $x^T J y = - (y^T J x)$ for all $x, y \in \mathbb{R}^{2n}$. -/
theorem dotProduct_symplecticJ_skew (n : ℕ) (x y : Fin (2 * n) → ℝ) :
    x ⬝ᵥ (symplecticJ n *ᵥ y) = -(y ⬝ᵥ (symplecticJ n *ᵥ x)) := by
  calc x ⬝ᵥ (symplecticJ n *ᵥ y)
      = (symplecticJ n *ᵥ y) ⬝ᵥ x := dotProduct_comm _ _
    _ = ((symplecticJ n)ᵀᵀ *ᵥ y) ⬝ᵥ x := by rw [Matrix.transpose_transpose]
    _ = (y ᵥ* (symplecticJ n)ᵀ) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
    _ = y ⬝ᵥ ((symplecticJ n)ᵀ *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = -(y ⬝ᵥ (symplecticJ n *ᵥ x)) := by
        rw [symplecticJ_transpose, Matrix.neg_mulVec, dotProduct_neg]

/-- Property **c)**: $x^T J x = 0$ for all $x \in \mathbb{R}^{2n}$. -/
theorem dotProduct_symplecticJ_self (n : ℕ) (x : Fin (2 * n) → ℝ) :
    x ⬝ᵥ (symplecticJ n *ᵥ x) = 0 := by
  have h := dotProduct_symplecticJ_skew n x x
  linarith

/-- The standard symplectic bilinear form $\langle x, y \rangle = x^T J y$ on
$\mathbb{R}^{2n}$. -/
def symplecticForm (n : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * n))) : ℝ :=
  x.ofLp ⬝ᵥ (symplecticJ n *ᵥ y.ofLp)

/-- Definitional unfolding of `symplecticForm`. -/
theorem symplecticForm_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n x y = x.ofLp ⬝ᵥ (symplecticJ n *ᵥ y.ofLp) := by rfl

/-- Explicit coordinate decomposition of the symplectic form $\langle x, y \rangle$. -/
theorem symplecticForm_eq_sub (n : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n x y =
      (∑ k : Fin n, x ⟨k.val, by omega⟩ * y ⟨n + k.val, by omega⟩) -
      (∑ k : Fin n, x ⟨n + k.val, by omega⟩ * y ⟨k.val, by omega⟩) := by
  rw [symplecticForm_def]
  have hsub : x.ofLp ⬝ᵥ (symplecticJ n *ᵥ y.ofLp) =
      (x.ofLp ∘ sumEquivTwoMul n) ⬝ᵥ
        ((symplecticJ n).submatrix (sumEquivTwoMul n) (sumEquivTwoMul n) *ᵥ
          (y.ofLp ∘ sumEquivTwoMul n)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
    rw [← (sumEquivTwoMul n).sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← (sumEquivTwoMul n).sum_comp]
  rw [hsub, symplecticJ_submatrix_sumEquivTwoMul, dotProduct, Fintype.sum_sum_type]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib,
    mul_neg, sumEquivTwoMul_inl, sumEquivTwoMul_inr]
  rw [← sub_eq_add_neg]

@[simp]
theorem symplecticForm_self (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n x x = 0 :=
  dotProduct_symplecticJ_self n x.ofLp

/-- Skew-symmetry of `symplecticForm`. -/
theorem symplecticForm_skew (n : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n x y = -symplecticForm n y x :=
  dotProduct_symplecticJ_skew n x.ofLp y.ofLp

@[simp]
theorem symplecticForm_zero_left (n : ℕ) (y : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n 0 y = 0 := by
  simp [symplecticForm]

@[simp]
theorem symplecticForm_zero_right (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n x 0 = 0 := by
  simp [symplecticForm]

/-- Left additivity of `symplecticForm`. -/
theorem symplecticForm_add_left (n : ℕ) (x₁ x₂ y : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n (x₁ + x₂) y = symplecticForm n x₁ y + symplecticForm n x₂ y := by
  simp [symplecticForm, add_dotProduct]

/-- Right additivity of `symplecticForm`. -/
theorem symplecticForm_add_right (n : ℕ) (x y₁ y₂ : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n x (y₁ + y₂) = symplecticForm n x y₁ + symplecticForm n x y₂ := by
  simp [symplecticForm, Matrix.mulVec_add, dotProduct_add]

/-- Left homogeneity of `symplecticForm`. -/
theorem symplecticForm_smul_left (n : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n (c • x) y = c * symplecticForm n x y := by
  simp [symplecticForm, smul_dotProduct]

/-- Right homogeneity of `symplecticForm`. -/
theorem symplecticForm_smul_right (n : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n x (c • y) = c * symplecticForm n x y := by
  simp [symplecticForm, Matrix.mulVec_smul, dotProduct_smul]

@[simp]
theorem symplecticForm_neg_left (n : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n (-x) y = -symplecticForm n x y := by
  simpa using symplecticForm_smul_left n (-1) x y

@[simp]
theorem symplecticForm_neg_right (n : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n x (-y) = -symplecticForm n x y := by
  simpa using symplecticForm_smul_right n (-1) x y

@[fun_prop]
theorem continuous_symplecticForm (n : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (2 * n)) × EuclideanSpace ℝ (Fin (2 * n)) ↦
      symplecticForm n p.1 p.2) := by
  simp only [symplecticForm_def, dotProduct, Matrix.mulVec]
  have hof : Continuous (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦ x.ofLp) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin (2 * n) ↦ ℝ)
  have hsum : ∀ (s : Finset (Fin (2 * n)))
      (f : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) × EuclideanSpace ℝ (Fin (2 * n)) → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun p ↦ ∑ i ∈ s, f i p) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _ _; simpa using continuous_const
    | cons a s ha ih =>
      intro f hf
      simp_rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self _ _)).add
        (ih _ fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
  refine hsum Finset.univ _ fun i _ ↦ ?_
  refine ((continuous_apply i).comp (hof.comp continuous_fst)).mul ?_
  exact hsum Finset.univ _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp (hof.comp continuous_snd))

end SymplecticMatrix

/-! ### 2. The Heisenberg Group $\mathbb{H}^n = \mathbb{R}^{2n} \times \mathbb{R}$ -/

/-- The **$n$-dimensional Heisenberg group** $\mathbb{H}^n = \mathbb{R}^{2n} \times \mathbb{R}$
with group law $(x, t) \cdot (y, s) = (x + y, t + s + \langle x, y \rangle)$. -/
@[ext]
structure HeisenbergGroup (n : ℕ) where
  /-- Horizontal coordinate $x \in \mathbb{R}^{2n}$. -/
  x : EuclideanSpace ℝ (Fin (2 * n))
  /-- Central vertical coordinate $t \in \mathbb{R}$. -/
  t : ℝ

namespace HeisenbergGroup

section GroupStructure

variable {n : ℕ}

instance instMul : Mul (HeisenbergGroup n) :=
  ⟨fun a b ↦ ⟨a.x + b.x, a.t + b.t + symplecticForm n a.x b.x⟩⟩

instance instOne : One (HeisenbergGroup n) := ⟨⟨0, 0⟩⟩

instance instInv : Inv (HeisenbergGroup n) := ⟨fun a ↦ ⟨-a.x, -a.t⟩⟩

@[simp] theorem mul_x (a b : HeisenbergGroup n) : (a * b).x = a.x + b.x := by rfl
@[simp] theorem mul_t (a b : HeisenbergGroup n) :
    (a * b).t = a.t + b.t + symplecticForm n a.x b.x := by rfl
@[simp] theorem one_x : (1 : HeisenbergGroup n).x = 0 := by rfl
@[simp] theorem one_t : (1 : HeisenbergGroup n).t = 0 := by rfl
@[simp] theorem inv_x (a : HeisenbergGroup n) : a⁻¹.x = -a.x := by rfl
@[simp] theorem inv_t (a : HeisenbergGroup n) : a⁻¹.t = -a.t := by rfl

instance instGroup : Group (HeisenbergGroup n) where
  mul_assoc a b c := by
    ext
    · simp [add_assoc]
    · simp only [mul_x, mul_t, symplecticForm_add_left, symplecticForm_add_right]
      ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

/-- Underlying coordinate equivalence $\mathbb{H}^n \simeq \mathbb{R}^{2n} \times \mathbb{R}$. -/
def equivProd : HeisenbergGroup n ≃ EuclideanSpace ℝ (Fin (2 * n)) × ℝ where
  toFun a := (a.x, a.t)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivProd_apply (a : HeisenbergGroup n) : equivProd a = (a.x, a.t) := by rfl
@[simp] theorem equivProd_symm_apply (p : EuclideanSpace ℝ (Fin (2 * n)) × ℝ) :
    equivProd.symm p = ⟨p.1, p.2⟩ := by rfl

instance instTopologicalSpace : TopologicalSpace (HeisenbergGroup n) :=
  TopologicalSpace.induced equivProd inferInstance

/-- Coordinate homeomorphism $\mathbb{H}^n \simeq_t \mathbb{R}^{2n} \times \mathbb{R}$. -/
def homeomorphProd : HeisenbergGroup n ≃ₜ EuclideanSpace ℝ (Fin (2 * n)) × ℝ where
  toEquiv := equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    rw [continuous_induced_rng]
    exact continuous_id

@[simp] theorem homeomorphProd_apply (a : HeisenbergGroup n) :
    homeomorphProd a = (a.x, a.t) := by rfl
@[simp] theorem homeomorphProd_symm_apply (p : EuclideanSpace ℝ (Fin (2 * n)) × ℝ) :
    homeomorphProd.symm p = ⟨p.1, p.2⟩ := by rfl

@[fun_prop]
theorem continuous_x : Continuous (fun a : HeisenbergGroup n ↦ a.x) :=
  continuous_fst.comp homeomorphProd.continuous

@[fun_prop]
theorem continuous_t : Continuous (fun a : HeisenbergGroup n ↦ a.t) :=
  continuous_snd.comp homeomorphProd.continuous

@[fun_prop]
theorem continuous_mk : Continuous (fun p : EuclideanSpace ℝ (Fin (2 * n)) × ℝ ↦
    (⟨p.1, p.2⟩ : HeisenbergGroup n)) :=
  homeomorphProd.symm.continuous

instance instT2Space : T2Space (HeisenbergGroup n) := homeomorphProd.symm.t2Space
instance instLocallyCompactSpace : LocallyCompactSpace (HeisenbergGroup n) :=
  homeomorphProd.isClosedEmbedding.locallyCompactSpace
instance instSecondCountableTopology : SecondCountableTopology (HeisenbergGroup n) :=
  homeomorphProd.isInducing.secondCountableTopology

instance instIsTopologicalGroup : IsTopologicalGroup (HeisenbergGroup n) where
  continuous_mul := by
    rw [← homeomorphProd.comp_continuous_iff]
    exact ((continuous_x.comp continuous_fst).add
      (continuous_x.comp continuous_snd)).prodMk
      (((continuous_t.comp continuous_fst).add
        (continuous_t.comp continuous_snd)).add
        ((continuous_symplecticForm n).comp
          ((continuous_x.comp continuous_fst).prodMk (continuous_x.comp continuous_snd))))
  continuous_inv := by
    rw [← homeomorphProd.comp_continuous_iff]
    exact continuous_x.neg.prodMk continuous_t.neg

/-- Canonical Borel `MeasureSpace` on $\mathbb{H}^n$ induced from Lebesgue measure on
$\mathbb{R}^{2n} \times \mathbb{R}$. -/
noncomputable instance instMeasureSpace : MeasureSpace (HeisenbergGroup n) where
  toMeasurableSpace := borel _
  volume := @Measure.map _ _ _ (borel _) homeomorphProd.symm volume

instance instBorelSpace : BorelSpace (HeisenbergGroup n) := ⟨rfl⟩

@[fun_prop]
theorem measurable_x : Measurable (fun a : HeisenbergGroup n ↦ a.x) :=
  continuous_x.measurable

@[fun_prop]
theorem measurable_t : Measurable (fun a : HeisenbergGroup n ↦ a.t) :=
  continuous_t.measurable

/-- Coordinate measurable equivalence $\mathbb{H}^n \simeq^m \mathbb{R}^{2n} \times \mathbb{R}$. -/
noncomputable def measurableEquivProd :
    HeisenbergGroup n ≃ᵐ EuclideanSpace ℝ (Fin (2 * n)) × ℝ :=
  homeomorphProd.toMeasurableEquiv

@[simp] theorem measurableEquivProd_apply (a : HeisenbergGroup n) :
    measurableEquivProd a = (a.x, a.t) := by rfl
@[simp] theorem measurableEquivProd_symm_apply (p : EuclideanSpace ℝ (Fin (2 * n)) × ℝ) :
    measurableEquivProd.symm p = ⟨p.1, p.2⟩ := by rfl

theorem volume_def :
    (volume : Measure (HeisenbergGroup n)) = Measure.map measurableEquivProd.symm volume := by rfl

/-- `measurableEquivProd` preserves Lebesgue measure. -/
theorem measurableEquivProd_measurePreserving :
    MeasurePreserving (measurableEquivProd (n := n)) volume volume where
  measurable := measurableEquivProd.measurable
  map_eq := by
    rw [volume_def, Measure.map_map measurableEquivProd.measurable
      measurableEquivProd.symm.measurable]
    simp

instance instSigmaFiniteVolume : SigmaFinite (volume : Measure (HeisenbergGroup n)) :=
  measurableEquivProd_measurePreserving.sigmaFinite

private theorem map_volume_eq_self {f : HeisenbergGroup n → HeisenbergGroup n}
    {F : EuclideanSpace ℝ (Fin (2 * n)) × ℝ → EuclideanSpace ℝ (Fin (2 * n)) × ℝ}
    (hf : Measurable f) (hF : MeasurePreserving F volume volume)
    (hconj : f ∘ measurableEquivProd.symm = measurableEquivProd.symm ∘ F) :
    Measure.map f (volume : Measure (HeisenbergGroup n)) = volume := by
  rw [volume_def, Measure.map_map hf measurableEquivProd.symm.measurable, hconj,
    ← Measure.map_map measurableEquivProd.symm.measurable hF.measurable, hF.map_eq]

instance instIsMulLeftInvariantVolume :
    (volume : Measure (HeisenbergGroup n)).IsMulLeftInvariant where
  map_mul_left_eq_self a := by
    have hm : Measurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin (2 * n))) (s : ℝ) ↦
        a.t + symplecticForm n a.x y + s) :=
      ((continuous_const.add ((continuous_symplecticForm n).comp
        (continuous_const.prodMk continuous_fst))).add continuous_snd).measurable
    refine map_volume_eq_self (by fun_prop)
      (MeasurePreserving.skew_product (measurePreserving_add_left volume a.x) hm
        (Eventually.of_forall fun y ↦
          (measurePreserving_add_left volume (a.t + symplecticForm n a.x y)).map_eq))
      (by
        ext p
        · simp
        · simp; ring)

instance instIsMulRightInvariantVolume :
    (volume : Measure (HeisenbergGroup n)).IsMulRightInvariant where
  map_mul_right_eq_self a := by
    have hm : Measurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin (2 * n))) (s : ℝ) ↦
        a.t + symplecticForm n y a.x + s) :=
      ((continuous_const.add ((continuous_symplecticForm n).comp
        (continuous_fst.prodMk continuous_const))).add continuous_snd).measurable
    refine map_volume_eq_self (by fun_prop)
      (MeasurePreserving.skew_product (measurePreserving_add_right volume a.x) hm
        (Eventually.of_forall fun y ↦
          (measurePreserving_add_left volume (a.t + symplecticForm n y a.x)).map_eq))
      (by
        ext p
        · simp
        · simp; ring)

instance instIsInvInvariantVolume :
    (volume : Measure (HeisenbergGroup n)).IsInvInvariant where
  inv_eq_self := by
    rw [Measure.inv_def]
    exact map_volume_eq_self continuous_inv.measurable
      ((Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume))
      (by ext p <;> simp)

/-- Parabolic dilation $\delta_r(x, t) = (r x, r^2 t)$ on $\mathbb{H}^n$. -/
def dilation (r : ℝ) (a : HeisenbergGroup n) : HeisenbergGroup n :=
  ⟨r • a.x, r ^ 2 * a.t⟩

/-- Definitional unfolding of `dilation`. -/
theorem dilation_def (r : ℝ) (a : HeisenbergGroup n) :
    dilation r a = ⟨r • a.x, r ^ 2 * a.t⟩ := by rfl

@[simp] theorem dilation_x (r : ℝ) (a : HeisenbergGroup n) : (dilation r a).x = r • a.x := by rfl
@[simp] theorem dilation_t (r : ℝ) (a : HeisenbergGroup n) :
    (dilation r a).t = r ^ 2 * a.t := by rfl

@[fun_prop]
theorem continuous_dilation (r : ℝ) : Continuous (dilation (n := n) r) := by
  rw [← homeomorphProd.comp_continuous_iff]
  exact ((continuous_const (y := r)).smul continuous_x).prodMk
    ((continuous_const (y := r ^ 2)).mul continuous_t)

/-- Compatibility of `dilation` with group multiplication. -/
theorem dilation_mul (r : ℝ) (a b : HeisenbergGroup n) :
    dilation r (a * b) = dilation r a * dilation r b := by
  ext
  · simp [smul_add]
  · simp only [dilation_x, dilation_t, mul_t, symplecticForm_smul_left,
      symplecticForm_smul_right]
    ring

/-- Change of variables in the Lebesgue integral under $\delta_r$ ($r > 0$). -/
theorem lintegral_comp_dilation {r : ℝ} (hr : 0 < r) {f : HeisenbergGroup n → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ a : HeisenbergGroup n, f (dilation r a) =
      ENNReal.ofReal (r ^ (-(2 * n + 2 : ℝ))) * ∫⁻ a : HeisenbergGroup n, f a := by
  have hL := measurableEquivProd_measurePreserving.symm.lintegral_comp_emb
    measurableEquivProd.symm.measurableEmbedding (fun a ↦ f (dilation r a))
  have hR := measurableEquivProd_measurePreserving.symm.lintegral_comp_emb
    measurableEquivProd.symm.measurableEmbedding f
  have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin (2 * n)) × ℝ ↦ f ⟨r • p.1, r ^ 2 * p.2⟩) :=
    hf.comp ((continuous_dilation r).measurable.comp continuous_mk.measurable)
  have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin (2 * n)) × ℝ ↦ f ⟨p.1, p.2⟩) :=
    hf.comp continuous_mk.measurable
  have h1 (y : EuclideanSpace ℝ (Fin (2 * n))) :
      ∫⁻ s : ℝ, f ⟨r • y, r ^ 2 * s⟩ =
        ENNReal.ofReal (r ^ (-2 : ℝ)) * ∫⁻ s : ℝ, f ⟨r • y, s⟩ := by
    have hm_y : Measurable (fun s : ℝ ↦ f ⟨r • y, s⟩) :=
      hf.comp (continuous_mk.comp (continuous_const.prodMk continuous_id)).measurable
    rw [← lintegral_map' hm_y.aemeasurable (measurable_const_mul (r ^ 2)).aemeasurable]
    change ∫⁻ s, f ⟨r • y, s⟩ ∂Measure.map (fun s : ℝ ↦ (r ^ 2) • s) volume = _
    rw [Measure.map_addHaar_smul (volume : Measure ℝ) (pow_ne_zero 2 hr.ne'),
      lintegral_smul_measure, smul_eq_mul]
    congr 1
    simp only [Module.finrank_self, pow_one, abs_inv, abs_of_pos (pow_pos hr 2),
      Real.rpow_neg hr.le]
    norm_cast
  have h2 : ∫⁻ y : EuclideanSpace ℝ (Fin (2 * n)), (∫⁻ s : ℝ, f ⟨r • y, s⟩) =
      ENNReal.ofReal (r ^ (-(2 * n : ℝ))) *
        ∫⁻ y : EuclideanSpace ℝ (Fin (2 * n)), (∫⁻ s : ℝ, f ⟨y, s⟩) := by
    have hmap := Measure.map_addHaar_smul
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) hr.ne'
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n := by
      simp [finrank_euclideanSpace]
    have hm_right : Measurable (fun y : EuclideanSpace ℝ (Fin (2 * n)) ↦ ∫⁻ s : ℝ, f ⟨y, s⟩) :=
      hm2.lintegral_prod_right
    rw [← lintegral_map' hm_right.aemeasurable
        (measurable_const_smul r).aemeasurable, hmap, hfin, lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [abs_inv, abs_pow, abs_of_pos hr, ← Real.rpow_natCast r (2 * n), ← Real.rpow_neg hr.le]
    norm_cast
  have hlhs : ∫⁻ a : HeisenbergGroup n, f (dilation r a) =
      ∫⁻ y : EuclideanSpace ℝ (Fin (2 * n)), ∫⁻ s : ℝ, f ⟨r • y, r ^ 2 * s⟩ := by
    rw [← hL, Measure.volume_eq_prod]
    exact lintegral_prod (fun p ↦ f ⟨r • p.1, r ^ 2 * p.2⟩) hm1.aemeasurable
  have hrhs : ∫⁻ a : HeisenbergGroup n, f a =
      ∫⁻ y : EuclideanSpace ℝ (Fin (2 * n)), ∫⁻ s : ℝ, f ⟨y, s⟩ := by
    rw [← hR, Measure.volume_eq_prod]
    exact lintegral_prod (fun p ↦ f ⟨p.1, p.2⟩) hm2.aemeasurable
  calc ∫⁻ a : HeisenbergGroup n, f (dilation r a)
      = ∫⁻ y : EuclideanSpace ℝ (Fin (2 * n)), ∫⁻ s : ℝ, f ⟨r • y, r ^ 2 * s⟩ := hlhs
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin (2 * n)),
          ENNReal.ofReal (r ^ (-2 : ℝ)) * ∫⁻ s : ℝ, f ⟨r • y, s⟩ :=
        lintegral_congr fun y ↦ h1 y
    _ = ENNReal.ofReal (r ^ (-2 : ℝ)) *
          ∫⁻ y : EuclideanSpace ℝ (Fin (2 * n)), ∫⁻ s : ℝ, f ⟨r • y, s⟩ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (r ^ (-2 : ℝ)) * (ENNReal.ofReal (r ^ (-(2 * n : ℝ))) *
          ∫⁻ y : EuclideanSpace ℝ (Fin (2 * n)), ∫⁻ s : ℝ, f ⟨y, s⟩) := by rw [h2]
    _ = ENNReal.ofReal (r ^ (-(2 * n + 2 : ℝ))) * ∫⁻ a : HeisenbergGroup n, f a := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr]
        have hsum : (-2 : ℝ) + -(2 * n : ℝ) = -(2 * n + 2 : ℝ) := by ring
        rw [hsum, hrhs]

/-- Change of variables in the Bochner integral under $\delta_r$ ($r > 0$). -/
theorem integral_comp_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {r : ℝ} (hr : 0 < r) {f : HeisenbergGroup n → E} (hf : Measurable f) :
    ∫ a : HeisenbergGroup n, f (dilation r a) =
      r ^ (-(2 * n + 2 : ℝ)) • ∫ a : HeisenbergGroup n, f a := by
  have hdil_meas : Measurable (dilation (n := n) r) := (continuous_dilation r).measurable
  have hmap : Measure.map (dilation r) (volume : Measure (HeisenbergGroup n)) =
      ENNReal.ofReal (r ^ (-(2 * n + 2 : ℝ))) • volume := by
    ext s hs
    have h := lintegral_comp_dilation hr (measurable_one.indicator hs)
    rw [Measure.map_apply hdil_meas hs, smul_apply, smul_eq_mul,
      ← lintegral_indicator_one (hdil_meas hs), ← lintegral_indicator_one hs, ← h]
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : dilation r a ∈ s <;> simp [ha]
  rw [← integral_map hdil_meas.aemeasurable hf.aestronglyMeasurable, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

end GroupStructure

end HeisenbergGroup

end Papers.arxiv_2001_06936
