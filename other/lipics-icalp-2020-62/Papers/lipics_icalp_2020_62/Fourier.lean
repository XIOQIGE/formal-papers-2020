module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami and Sai Sandeep,
   "$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors",
   lipics-icalp-2020-62, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.lipics_icalp_2020_62.MarkovChain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Fourier Analysis and Low-Degree Influences on Product Spaces (Definition 5 & Lemma 6)

This module formalizes Section 2.2 of *d-To-1 Hardness of Coloring 3-Colorable Graphs with O(1)
Colors* (LIPIcs ICALP 2020, doi:10.4230/LIPIcs.ICALP.2020.62): orthonormal product bases on finite
alphabets, Fourier expansions, Parseval's identity, spectral orthonormal bases for symmetric Markov
chains, tensor Markov / depolarizing / averaging operators, low-degree influences (Definition 5),
basis independence, the total low-degree influence bound `∑ i, I_i^{≤k}(f) ≤ k`, and the block-
grouping inequality (Lemma 6).

## Main definitions

* `Papers.lipics_icalp_2020_62.expectFin` and `Papers.lipics_icalp_2020_62.innerFin`:
  uniform expectation and `L²` inner product on a finite space.
* `Papers.lipics_icalp_2020_62.OrthonormalBasisFin`: orthonormal basis `α₀ = 1, α₁, …` of `ℝ^A`.
* `Papers.lipics_icalp_2020_62.prodBasis`, `Papers.lipics_icalp_2020_62.fourierCoeff`:
  tensor-product basis functions `α_x` and Fourier coefficients `f̂(α_x)`.
* `Papers.lipics_icalp_2020_62.lowDegInfluence`: **Definition 5** (`I_i^{≤k}(f)`).
* `Papers.lipics_icalp_2020_62.tensorMatrixOp`, `Papers.lipics_icalp_2020_62.markovTensorOp`,
  `Papers.lipics_icalp_2020_62.depolOp`, `Papers.lipics_icalp_2020_62.avgOut`:
  coordinatewise tensor Markov, depolarizing noise, and coordinate-averaging operators.
* `Papers.lipics_icalp_2020_62.groupFunc`: grouping `(Fin R × Fin d → A) → ℝ` into
  `(Fin R → Fin d → A) → ℝ`.

## Main results

* `Papers.lipics_icalp_2020_62.exists_spectral_orthonormalBasisFin`: every symmetric doubly
  stochastic matrix `T` admits an orthonormal eigenbasis with `α₀ = 1` and `|λ_a| ≤ r(T)` for
  `a ≠ 0`.
* `Papers.lipics_icalp_2020_62.parseval` and `Papers.lipics_icalp_2020_62.fourier_expansion`:
  Parseval's identity and Fourier inversion on `(ι → A) → ℝ`.
* `Papers.lipics_icalp_2020_62.lowDegInfluence_eq_of_orthonormalBasisFin`: basis independence of
  `I_i^{≤k}(f)`.
* `Papers.lipics_icalp_2020_62.sum_lowDegInfluence_le`: `∑ i, I_i^{≤k}(f) ≤ k` for
  `[0, 1]`-valued functions.
* `Papers.lipics_icalp_2020_62.lowDegInfluence_groupFunc_le`: **Lemma 6** —
  `I_i^{≤k}(f̄) ≤ ∑ j, I_{(i, j)}^{≤ d k}(f)`.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.lipics_icalp_2020_62

/-! ### Uniform expectation and `L²` inner product on finite types -/

/-- Uniform expectation `E[f] = |Ω|⁻¹ ∑ x, f x` on a finite type `Ω`. -/
noncomputable def expectFin {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x : Ω, f x) / (Fintype.card Ω : ℝ)

/-- Uniform `L²` inner product `⟨f, g⟩ = E[f · g]` on a finite type `Ω`. -/
noncomputable def innerFin {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) : ℝ :=
  expectFin fun x => f x * g x

theorem expectFin_eq_sum_div {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    expectFin f = (∑ x : Ω, f x) / (Fintype.card Ω : ℝ) := by
  rw [expectFin]

theorem innerFin_eq_expectFin {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    innerFin f g = expectFin fun x => f x * g x := by
  rw [innerFin]

theorem expectFin_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    expectFin (fun _ : Ω => c) = c := by
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [expectFin, hpos]

theorem expectFin_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    expectFin (fun x => f x + g x) = expectFin f + expectFin g := by
  simp [expectFin, Finset.sum_add_distrib, add_div]

theorem expectFin_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    expectFin (fun x => f x - g x) = expectFin f - expectFin g := by
  simp [expectFin, Finset.sum_sub_distrib, sub_div]

theorem expectFin_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    expectFin (fun x => c * f x) = c * expectFin f := by
  simp [expectFin, ← Finset.mul_sum, mul_div_assoc]

theorem expectFin_mul_const {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    expectFin (fun x => f x * c) = expectFin f * c := by
  simp [expectFin, ← Finset.sum_mul, div_mul_eq_mul_div]

theorem expectFin_nonneg {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expectFin f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

theorem expectFin_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    expectFin f ≤ expectFin g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem expectFin_comp_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (f : Ω' → ℝ) :
    expectFin (fun x => f (e x)) = expectFin f := by
  simp only [expectFin, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e f

theorem innerFin_comm {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    innerFin f g = innerFin g f := by
  simp only [innerFin, mul_comm]

theorem innerFin_comp_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (f g : Ω' → ℝ) :
    innerFin (fun x => f (e x)) (fun x => g (e x)) = innerFin f g :=
  expectFin_comp_equiv e (fun y => f y * g y)

/-- Uniform expectation of a product function over `ι → A` factors across coordinates. -/
theorem expectFin_prod_pi {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq ι]
    (h : ι → A → ℝ) :
    expectFin (fun y : ι → A => ∏ i : ι, h i (y i)) = ∏ i : ι, expectFin (h i) := by
  simp only [expectFin, Fintype.card_fun, Nat.cast_pow, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  rw [← Fintype.prod_sum]

/-! ### Orthonormal bases on finite alphabets and spectral diagonalization -/

/-- An orthonormal basis `α` of `ℝ^A` with respect to the uniform `L²` inner product such that
`α 0 = 1`. -/
@[ext]
structure OrthonormalBasisFin (A : Type*) [Fintype A] [DecidableEq A] [Zero A] where
  /-- Basis functions indexed by `A`. -/
  α : A → A → ℝ
  /-- The `0`-th basis function is the constant `1` function. -/
  α_zero : ∀ y, α 0 y = 1
  /-- Orthonormality under the uniform inner product on `A`. -/
  orthonormal : ∀ a b, innerFin (α a) (α b) = if a = b then 1 else 0

theorem OrthonormalBasisFin.expect_eq_zero {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) {a : A} (ha : a ≠ 0) :
    expectFin (B.α a) = 0 := by
  have h := B.orthonormal a 0
  simp only [innerFin, B.α_zero, mul_one, ha, ite_false] at h
  exact h

/-- Parseval identity across basis indices: for every point `y : A`, `∑ a, (B.α a y)^2 = |A|`. -/
theorem OrthonormalBasisFin.sum_sq_eq_card {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (y : A) :
    ∑ a : A, B.α a y ^ 2 = (Fintype.card A : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  let M : Matrix A A ℝ := Matrix.of fun a z => B.α a z / √(Fintype.card A : ℝ)
  have hMMt : M * Mᵀ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M]
    have h1 : ∑ z : A, B.α a z / √(Fintype.card A : ℝ) * (B.α b z / √(Fintype.card A : ℝ)) =
        innerFin (B.α a) (B.α b) := by
      simp only [innerFin, expectFin]
      have hdiv : ∀ z : A, B.α a z / √(Fintype.card A : ℝ) * (B.α b z / √(Fintype.card A : ℝ)) =
          (B.α a z * B.α b z) / (Fintype.card A : ℝ) := fun z => by
        rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le]
      simp_rw [hdiv, ← Finset.sum_div]
    rw [h1, B.orthonormal a b]
  have hMtM : Mᵀ * M = 1 := mul_eq_one_comm.mp hMMt
  have hdiag := congrFun (congrFun hMtM y) y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    ite_true, M] at hdiag
  have hrew : ∑ a : A, B.α a y / √(Fintype.card A : ℝ) * (B.α a y / √(Fintype.card A : ℝ)) =
      (∑ a : A, B.α a y ^ 2) / (Fintype.card A : ℝ) := by
    have hdiv : ∀ a : A, B.α a y / √(Fintype.card A : ℝ) * (B.α a y / √(Fintype.card A : ℝ)) =
        B.α a y ^ 2 / (Fintype.card A : ℝ) := fun a => by
      rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le, sq]
    simp_rw [hdiv, ← Finset.sum_div]
  rw [hrew, div_eq_one_iff_eq hpos.ne'] at hdiag
  exact hdiag

/-- Tensor power `B.pow d` of an orthonormal basis `B` on `A`, yielding an orthonormal basis on
`Fin d → A`. -/
noncomputable def OrthonormalBasisFin.pow {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (d : ℕ) : OrthonormalBasisFin (Fin d → A) where
  α x y := ∏ j : Fin d, B.α (x j) (y j)
  α_zero y := by simp [B.α_zero]
  orthonormal x x' := by
    have hprod : innerFin (fun y : Fin d → A => ∏ j, B.α (x j) (y j))
        (fun y => ∏ j, B.α (x' j) (y j)) =
        ∏ j : Fin d, innerFin (B.α (x j)) (B.α (x' j)) := by
      simp only [innerFin, ← Finset.prod_mul_distrib]
      exact expectFin_prod_pi fun j z => B.α (x j) z * B.α (x' j) z
    rw [hprod]
    by_cases h : x = x'
    · subst h
      simp [B.orthonormal]
    · simp only [h, ite_false]
      have hex : ∃ j : Fin d, x j ≠ x' j := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [B.orthonormal]
      simp [hj]

/-- Transport an orthonormal basis along a `0`-preserving equivalence `e : A ≃ A'`. -/
def OrthonormalBasisFin.ofEquiv {A A' : Type*} [Fintype A] [Fintype A']
    [DecidableEq A] [DecidableEq A'] [Zero A] [Zero A']
    (B : OrthonormalBasisFin A) (e : A ≃ A') (he0 : e 0 = 0) :
    OrthonormalBasisFin A' where
  α a y := B.α (e.symm a) (e.symm y)
  α_zero y := by
    have h0 : e.symm 0 = 0 := by rw [← he0, Equiv.symm_apply_apply]
    rw [h0, B.α_zero]
  orthonormal a b := by
    have h := innerFin_comp_equiv e.symm (B.α (e.symm a)) (B.α (e.symm b))
    rw [h, B.orthonormal]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : e.symm a ≠ e.symm b := fun h' => hab (e.symm.injective h')
      simp [hab, hne]

/-- **Spectral orthonormal basis**: every symmetric doubly stochastic matrix `T` on a finite
alphabet `A` admits an orthonormal basis `B` with `B.α 0 = 1` consisting of eigenvectors of `T`
whose non-trivial eigenvalues satisfy `|lam a| ≤ markovSpectralRadius T`. -/
theorem exists_spectral_orthonormalBasisFin {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    {T : Matrix A A ℝ} (hT_symm : Tᵀ = T) (hT_ds : T ∈ doublyStochastic ℝ A) :
    ∃ (B : OrthonormalBasisFin A) (lam : A → ℝ),
      lam 0 = 1 ∧ (∀ a ≠ 0, |lam a| ≤ markovSpectralRadius T) ∧
      (∀ a, T *ᵥ B.α a = lam a • B.α a) := by
  have hpos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  let L : EuclideanSpace ℝ A →ₗ[ℝ] EuclideanSpace ℝ A :=
    { toFun := fun v => WithLp.toLp 2 (T *ᵥ v.ofLp)
      map_add' := fun u v => by
        ext i
        simp only [WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c v => by
        ext i
        simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply] }
  have hL_apply (v : EuclideanSpace ℝ A) (i : A) : (L v).ofLp i = (T *ᵥ v.ofLp) i := rfl
  have hL_symm : L.IsSymmetric := fun u v => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hL_apply,
      Matrix.mulVec]
    calc ∑ i, v.ofLp i * ∑ j, T i j * u.ofLp j
        = ∑ i, ∑ j, v.ofLp i * (T i j * u.ofLp j) :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ j, ∑ i, v.ofLp i * (T i j * u.ofLp j) := Finset.sum_comm
      _ = ∑ j, (∑ i, T j i * v.ofLp i) * u.ofLp j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := congrFun (congrFun hT_symm j) i
          simp only [Matrix.transpose_apply] at h
          rw [h]; ring
  let e0 : EuclideanSpace ℝ A := WithLp.toLp 2 (fun _ : A => (1 : ℝ))
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) (0 : A)
    simp [e0] at h0
  have hL_e0 : L e0 = e0 := by
    ext i
    simp only [hL_apply, Matrix.mulVec, dotProduct, e0, mul_one]
    exact sum_row_of_mem_doublyStochastic hT_ds i
  let U : Submodule ℝ (EuclideanSpace ℝ A) := (Submodule.span ℝ ({e0} : Set _))ᗮ
  have hU_inv : ∀ v ∈ U, L v ∈ U := by
    intro v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [inner_smul_left, ← hL_symm, hL_e0]
    have h0 := hv e0 (Submodule.mem_span_singleton_self e0)
    simp [h0]
  let LU : U →ₗ[ℝ] U := L.restrict hU_inv
  have hLU_symm : LU.IsSymmetric := fun u v => hL_symm u.1 v.1
  have hfin : Module.finrank ℝ U = Fintype.card A - 1 := by
    have hadd : Module.finrank ℝ (Submodule.span ℝ ({e0} : Set _)) + Module.finrank ℝ U =
        Module.finrank ℝ (EuclideanSpace ℝ A) :=
      Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({e0} : Set _))
    have hspan : Module.finrank ℝ (Submodule.span ℝ ({e0} : Set _)) = 1 :=
      finrank_span_singleton he0_ne
    have hE : Module.finrank ℝ (EuclideanSpace ℝ A) = Fintype.card A := finrank_euclideanSpace
    omega
  let b := hLU_symm.eigenvectorBasis hfin
  let μ := hLU_symm.eigenvalues hfin
  have hcard_ne : Fintype.card {a : A // a ≠ 0} = Fintype.card A - 1 := by
    rw [Fintype.card_subtype_compl,
      show Fintype.card {a : A // a = 0} = 1 from Fintype.card_unique]
  let eA : {a : A // a ≠ 0} ≃ Fin (Fintype.card A - 1) := Fintype.equivFinOfCardEq hcard_ne
  let α : A → A → ℝ := fun a y =>
    if ha : a = 0 then 1 else √(Fintype.card A : ℝ) * ((b (eA ⟨a, ha⟩) : EuclideanSpace ℝ A).ofLp y)
  let lam : A → ℝ := fun a => if ha : a = 0 then 1 else μ (eA ⟨a, ha⟩)
  have hsum_b (k : Fin (Fintype.card A - 1)) :
      ∑ y : A, ((b k : EuclideanSpace ℝ A).ofLp y) = 0 := by
    have hmem : (b k : EuclideanSpace ℝ A) ∈ U := (b k).2
    rw [Submodule.mem_orthogonal] at hmem
    have h0 := hmem e0 (Submodule.mem_span_singleton_self e0)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e0] using h0
  have hinner_b (k₁ k₂ : Fin (Fintype.card A - 1)) :
      ∑ y : A, (b k₁ : EuclideanSpace ℝ A).ofLp y * (b k₂ : EuclideanSpace ℝ A).ofLp y =
        if k₁ = k₂ then 1 else 0 := by
    have h := orthonormal_iff_ite.mp b.orthonormal k₁ k₂
    simp only [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct] at h
    rw [← h]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  let B : OrthonormalBasisFin A :=
    { α := α
      α_zero := fun y => by simp [α]
      orthonormal := fun a₁ a₂ => by
        by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
        · subst h1; subst h2
          simp only [α, dite_true, innerFin, mul_one, ite_true]
          exact expectFin_const 1
        · subst h1
          simp only [α, dite_true, h2, dite_false, innerFin, one_mul, expectFin,
            Ne.symm h2, ite_false]
          rw [← Finset.mul_sum, hsum_b, mul_zero, zero_div]
        · subst h2
          simp only [α, dite_true, h1, dite_false, innerFin, mul_one, expectFin, ite_false]
          rw [← Finset.mul_sum, hsum_b, mul_zero, zero_div]
        · simp only [α, h1, h2, dite_false, innerFin, expectFin]
          have hpull : ∑ y : A,
              √(Fintype.card A : ℝ) * (b (eA ⟨a₁, h1⟩) : EuclideanSpace ℝ A).ofLp y *
              (√(Fintype.card A : ℝ) * (b (eA ⟨a₂, h2⟩) : EuclideanSpace ℝ A).ofLp y) =
              (Fintype.card A : ℝ) *
                ∑ y : A, (b (eA ⟨a₁, h1⟩) : EuclideanSpace ℝ A).ofLp y *
                  (b (eA ⟨a₂, h2⟩) : EuclideanSpace ℝ A).ofLp y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            calc √(Fintype.card A : ℝ) * (b (eA ⟨a₁, h1⟩) : EuclideanSpace ℝ A).ofLp y *
                  (√(Fintype.card A : ℝ) * (b (eA ⟨a₂, h2⟩) : EuclideanSpace ℝ A).ofLp y)
                = (√(Fintype.card A : ℝ) * √(Fintype.card A : ℝ)) *
                    ((b (eA ⟨a₁, h1⟩) : EuclideanSpace ℝ A).ofLp y *
                      (b (eA ⟨a₂, h2⟩) : EuclideanSpace ℝ A).ofLp y) := by ring
              _ = _ := by rw [Real.mul_self_sqrt hpos.le]
          rw [hpull, mul_div_cancel_left₀ _ hpos.ne', hinner_b]
          by_cases heq : a₁ = a₂
          · subst heq; simp
          · have hne : eA ⟨a₁, h1⟩ ≠ eA ⟨a₂, h2⟩ := fun h => heq (by
              have := eA.injective h; exact congrArg Subtype.val this)
            simp [heq, hne] }
  have heig : ∀ a, T *ᵥ B.α a = lam a • B.α a := by
    intro a
    by_cases ha : a = 0
    · subst ha
      ext i
      simp only [B, α, lam, dite_true, one_smul, Matrix.mulVec, dotProduct, mul_one]
      exact sum_row_of_mem_doublyStochastic hT_ds i
    · have hvec := hLU_symm.apply_eigenvectorBasis hfin (eA ⟨a, ha⟩)
      have hvec' : L (b (eA ⟨a, ha⟩)) = μ (eA ⟨a, ha⟩) • (b (eA ⟨a, ha⟩) : EuclideanSpace ℝ A) :=
        congrArg Subtype.val hvec
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hvec') i
      simp only [hL_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hi
      simp only [B, α, lam, ha, dite_false, Pi.smul_apply, smul_eq_mul]
      have hmul : (T *ᵥ fun y => √(Fintype.card A : ℝ) *
          (b (eA ⟨a, ha⟩) : EuclideanSpace ℝ A).ofLp y) i =
          √(Fintype.card A : ℝ) * (T *ᵥ (b (eA ⟨a, ha⟩) : EuclideanSpace ℝ A).ofLp) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hmul, hi]
      ring
  refine ⟨B, lam, by simp [lam], fun a ha => ?_, heig⟩
  have hne : B.α a ≠ 0 := by
    intro h0
    have hnorm := B.orthonormal a a
    simp [h0, innerFin, expectFin] at hnorm
  have hsum : ∑ y : A, B.α a y = 0 := by
    have h0 := B.expect_eq_zero ha
    simp only [expectFin, div_eq_zero_iff, hpos.ne', or_false] at h0
    exact h0
  exact abs_le_markovSpectralRadius hne hsum (heig a)

/-- Any finite alphabet with `0` admits an orthonormal basis (via the identity Markov chain). -/
theorem exists_orthonormalBasisFin (A : Type*) [Fintype A] [DecidableEq A] [Zero A] :
    Nonempty (OrthonormalBasisFin A) := by
  have hds : (1 : Matrix A A ℝ) ∈ doublyStochastic ℝ A :=
    mem_doublyStochastic.mpr ⟨fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h],
      Matrix.one_mulVec 1, Matrix.vecMul_one 1⟩
  obtain ⟨B, -, -, -, -⟩ := exists_spectral_orthonormalBasisFin Matrix.transpose_one hds
  exact ⟨B⟩

/-! ### Tensor-product Fourier basis, Parseval, and support degree -/

/-- Product basis function `α_x(y) = ∏ i, B.α (x i) (y i)` on `ι → A`. -/
def prodBasis {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (x y : ι → A) : ℝ :=
  ∏ i : ι, B.α (x i) (y i)

theorem prodBasis_eq_prod {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (x y : ι → A) :
    prodBasis B x y = ∏ i : ι, B.α (x i) (y i) := by
  rw [prodBasis]

/-- Fourier coefficient `f̂(α_x) = ⟨f, α_x⟩` of `f : (ι → A) → ℝ`. -/
noncomputable def fourierCoeff {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (f : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  innerFin f (prodBasis B x)

/-- Support `supp(x) = {i | x i ≠ 0}` of a multi-index `x : ι → A`. -/
def tupleSupp {ι A : Type*} [Fintype ι] [DecidableEq A] [Zero A] (x : ι → A) : Finset ι :=
  Finset.univ.filter fun i => x i ≠ 0

/-- Degree `|x| = |{i | x i ≠ 0}|` of a multi-index `x : ι → A`. -/
def tupleDeg {ι A : Type*} [Fintype ι] [DecidableEq A] [Zero A] (x : ι → A) : ℕ :=
  (tupleSupp x).card

theorem tupleDeg_eq_card_tupleSupp {ι A : Type*} [Fintype ι] [DecidableEq A] [Zero A]
    (x : ι → A) : tupleDeg x = (tupleSupp x).card := by
  rw [tupleDeg]

theorem mem_tupleSupp {ι A : Type*} [Fintype ι] [DecidableEq A] [Zero A]
    {x : ι → A} {i : ι} : i ∈ tupleSupp x ↔ x i ≠ 0 := by
  simp [tupleSupp]

theorem prodBasis_zero {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (y : ι → A) : prodBasis B 0 y = 1 := by
  simp [prodBasis, B.α_zero]

theorem expectFin_eq_fourierCoeff_zero {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A) (f : (ι → A) → ℝ) :
    expectFin f = fourierCoeff B f 0 := by
  simp [fourierCoeff, innerFin, prodBasis_zero]

theorem innerFin_prodBasis {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (x x' : ι → A) :
    innerFin (prodBasis B x) (prodBasis B x') = if x = x' then 1 else 0 := by
  have hprod : innerFin (prodBasis B x) (prodBasis B x') =
      ∏ i : ι, innerFin (B.α (x i)) (B.α (x' i)) := by
    simp only [innerFin, prodBasis, ← Finset.prod_mul_distrib]
    exact expectFin_prod_pi fun i z => B.α (x i) z * B.α (x' i) z
  rw [hprod]
  by_cases h : x = x'
  · subst h; simp [B.orthonormal]
  · simp only [h, ite_false]
    have hex : ∃ i : ι, x i ≠ x' i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [B.orthonormal]
    simp [hi]

/-- Fourier inversion on `(ι → A) → ℝ`: `f y = ∑ x, f̂(α_x) α_x(y)`. -/
theorem fourier_expansion {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (f : (ι → A) → ℝ) (y : ι → A) :
    f y = ∑ x : ι → A, fourierCoeff B f x * prodBasis B x y := by
  have hpos : (0 : ℝ) < Fintype.card (ι → A) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  let M : Matrix (ι → A) (ι → A) ℝ :=
    Matrix.of fun x z => prodBasis B x z / √(Fintype.card (ι → A) : ℝ)
  have hMMt : M * Mᵀ = 1 := by
    ext x x'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M]
    have h1 : ∑ z : ι → A, prodBasis B x z / √(Fintype.card (ι → A) : ℝ) *
        (prodBasis B x' z / √(Fintype.card (ι → A) : ℝ)) =
        innerFin (prodBasis B x) (prodBasis B x') := by
      simp only [innerFin, expectFin]
      have hdiv : ∀ z : ι → A, prodBasis B x z / √(Fintype.card (ι → A) : ℝ) *
          (prodBasis B x' z / √(Fintype.card (ι → A) : ℝ)) =
          (prodBasis B x z * prodBasis B x' z) / (Fintype.card (ι → A) : ℝ) := fun z => by
        rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le]
      simp_rw [hdiv, ← Finset.sum_div]
    rw [h1, innerFin_prodBasis]
  have hMtM : Mᵀ * M = 1 := mul_eq_one_comm.mp hMMt
  have hvec := congrFun (congrArg (fun N => N *ᵥ f) hMtM) y
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hvec
  rw [← hvec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, M,
    fourierCoeff, innerFin, expectFin]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hsq : √(Fintype.card (ι → A) : ℝ) ^ 2 = (Fintype.card (ι → A) : ℝ) :=
    Real.sq_sqrt hpos.le
  have hne : √(Fintype.card (ι → A) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hpos.ne', hne]
  rw [hsq]
  ring

/-- **Parseval's identity** on `(ι → A) → ℝ`: `⟨f, g⟩ = ∑ x, f̂(α_x) ĝ(α_x)`. -/
theorem parseval {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (f g : (ι → A) → ℝ) :
    innerFin f g = ∑ x : ι → A, fourierCoeff B f x * fourierCoeff B g x := by
  have h1 : innerFin f g = innerFin (fun y => ∑ x, fourierCoeff B f x * prodBasis B x y) g := by
    congr 1; funext y; exact fourier_expansion B f y
  rw [h1]
  simp only [innerFin, expectFin, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  set c := fourierCoeff B f x
  simp only [fourierCoeff, innerFin, expectFin]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

theorem fourierCoeff_add {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (f g : (ι → A) → ℝ) (x : ι → A) :
    fourierCoeff B (fun y => f y + g y) x = fourierCoeff B f x + fourierCoeff B g x := by
  simp only [fourierCoeff, innerFin, add_mul]
  exact expectFin_add _ _

theorem fourierCoeff_sub {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (f g : (ι → A) → ℝ) (x : ι → A) :
    fourierCoeff B (fun y => f y - g y) x = fourierCoeff B f x - fourierCoeff B g x := by
  simp only [fourierCoeff, innerFin, sub_mul]
  exact expectFin_sub _ _

theorem fourierCoeff_prodBasis {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (x x' : ι → A) :
    fourierCoeff B (prodBasis B x) x' = if x = x' then 1 else 0 :=
  innerFin_prodBasis B x x'

theorem fourierCoeff_linearComb {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (c : (ι → A) → ℝ) (x : ι → A) :
    fourierCoeff B (fun y => ∑ z : ι → A, c z * prodBasis B z y) x = c x := by
  simp only [fourierCoeff, innerFin, expectFin, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  have hterm : ∀ z : ι → A,
      (∑ y : ι → A, c z * prodBasis B z y * prodBasis B x y / (Fintype.card (ι → A) : ℝ)) =
        c z * innerFin (prodBasis B z) (prodBasis B x) := fun z => by
    simp only [innerFin, expectFin, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hterm, innerFin_prodBasis]
  simp

/-! ### Tensor Markov, depolarizing, and coordinate-averaging operators -/

/-- General coordinatewise tensor matrix operator `(⊗_i M_i) f (y) = ∑_z (∏_i M_i(y_i, z_i)) f(z)`.
-/
def tensorMatrixOp {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (M : ι → Matrix A A ℝ) (f : (ι → A) → ℝ) (y : ι → A) : ℝ :=
  ∑ z : ι → A, (∏ i : ι, M i (y i) (z i)) * f z

/-- Uniform tensor Markov operator `T^{⊗ι}` applied to `f : (ι → A) → ℝ`. -/
def markovTensorOp {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (T : Matrix A A ℝ) (f : (ι → A) → ℝ) : (ι → A) → ℝ :=
  tensorMatrixOp (fun _ => T) f

theorem markovTensorOp_eq_sum {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (T : Matrix A A ℝ) (f : (ι → A) → ℝ) (y : ι → A) :
    markovTensorOp T f y = ∑ z : ι → A, (∏ i : ι, T (y i) (z i)) * f z := by
  rw [markovTensorOp, tensorMatrixOp]

/-- Depolarizing noise matrix `T_γ = γ I + (1 - γ) J / |A|` on a finite alphabet `A`. -/
noncomputable def depolMatrix (A : Type*) [Fintype A] [DecidableEq A] (γ : ℝ) : Matrix A A ℝ :=
  Matrix.of fun a b => (if a = b then γ else 0) + (1 - γ) / (Fintype.card A : ℝ)

/-- Uniform averaging matrix `J / |A|` on a finite alphabet `A`. -/
noncomputable def unifMatrix (A : Type*) [Fintype A] : Matrix A A ℝ :=
  Matrix.of fun _ _ => (1 : ℝ) / (Fintype.card A : ℝ)

/-- Depolarizing noise operator `U_γ` on `(ι → A) → ℝ`. -/
noncomputable def depolOp {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (γ : ℝ) (f : (ι → A) → ℝ) : (ι → A) → ℝ :=
  tensorMatrixOp (fun _ => depolMatrix A γ) f

/-- Coordinate-averaging operator `avgOut S f` that averages out coordinates in `S` and keeps
coordinates outside `S` fixed. -/
noncomputable def avgOut {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (S : Finset ι) (f : (ι → A) → ℝ) : (ι → A) → ℝ :=
  tensorMatrixOp (fun i => if i ∈ S then unifMatrix A else 1) f

theorem tensorMatrixOp_mem_Icc {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    {M : ι → Matrix A A ℝ}
    (hnn : ∀ i a b, 0 ≤ M i a b) (hrow : ∀ i a, ∑ b : A, M i a b = 1)
    {f : (ι → A) → ℝ} {lo hi : ℝ} (hf : ∀ y, f y ∈ Set.Icc lo hi) (y : ι → A) :
    tensorMatrixOp M f y ∈ Set.Icc lo hi := by
  have hsum : ∑ z : ι → A, ∏ i : ι, M i (y i) (z i) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => hrow i (y i)
  have hwnn (z : ι → A) : 0 ≤ ∏ i : ι, M i (y i) (z i) :=
    Finset.prod_nonneg fun i _ => hnn i (y i) (z i)
  refine ⟨?_, ?_⟩
  · calc lo = (∑ z : ι → A, ∏ i : ι, M i (y i) (z i)) * lo := by rw [hsum, one_mul]
      _ = ∑ z : ι → A, (∏ i : ι, M i (y i) (z i)) * lo := Finset.sum_mul _ _ _
      _ ≤ tensorMatrixOp M f y :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf z).1 (hwnn z)
  · calc tensorMatrixOp M f y ≤ ∑ z : ι → A, (∏ i : ι, M i (y i) (z i)) * hi :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf z).2 (hwnn z)
      _ = (∑ z : ι → A, ∏ i : ι, M i (y i) (z i)) * hi := (Finset.sum_mul _ _ _).symm
      _ = hi := by rw [hsum, one_mul]

/-- Diagonalization of a coordinatewise symmetric tensor operator on a common eigenbasis `B`. -/
theorem fourierCoeff_tensorMatrixOp {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A)
    {M : ι → Matrix A A ℝ} {c : ι → A → ℝ}
    (hM_symm : ∀ i, (M i)ᵀ = M i) (hM_eig : ∀ i a, M i *ᵥ B.α a = c i a • B.α a)
    (f : (ι → A) → ℝ) (x : ι → A) :
    fourierCoeff B (tensorMatrixOp M f) x = (∏ i : ι, c i (x i)) * fourierCoeff B f x := by
  simp only [fourierCoeff, innerFin, expectFin, tensorMatrixOp]
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : ∑ y : ι → A, (∏ i : ι, M i (y i) (z i)) * f z * prodBasis B x y =
      f z * ∑ y : ι → A, ∏ i : ι, M i (z i) (y i) * B.α (x i) (y i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hprod : (∏ i : ι, M i (y i) (z i)) * prodBasis B x y =
        ∏ i : ι, M i (z i) (y i) * B.α (x i) (y i) := by
      simp only [prodBasis, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h := congrFun (congrFun (hM_symm i) (z i)) (y i)
      simp only [Matrix.transpose_apply] at h
      rw [h]
    calc (∏ i : ι, M i (y i) (z i)) * f z * prodBasis B x y
        = f z * ((∏ i : ι, M i (y i) (z i)) * prodBasis B x y) := by ring
      _ = f z * ∏ i : ι, M i (z i) (y i) * B.α (x i) (y i) := by rw [hprod]
  have hps : ∑ y : ι → A, ∏ i : ι, M i (z i) (y i) * B.α (x i) (y i) =
      ∏ i : ι, ∑ a : A, M i (z i) a * B.α (x i) a :=
    (Fintype.prod_sum (fun i a => M i (z i) a * B.α (x i) a)).symm
  rw [h1, hps]
  have heig_i : ∀ i : ι, ∑ a : A, M i (z i) a * B.α (x i) a = c i (x i) * B.α (x i) (z i) := by
    intro i
    have h := congrFun (hM_eig i (x i)) (z i)
    simpa [Matrix.mulVec, dotProduct] using h
  simp_rw [heig_i, Finset.prod_mul_distrib]
  simp only [prodBasis]
  ring

theorem innerFin_markovTensorOp {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A)
    {T : Matrix A A ℝ} {lam : A → ℝ}
    (hT_symm : Tᵀ = T) (hT_eig : ∀ a, T *ᵥ B.α a = lam a • B.α a)
    (f g : (ι → A) → ℝ) :
    innerFin f (markovTensorOp T g) =
      ∑ x : ι → A, (∏ i : ι, lam (x i)) * fourierCoeff B f x * fourierCoeff B g x := by
  rw [parseval B f (markovTensorOp T g)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [markovTensorOp, fourierCoeff_tensorMatrixOp B (fun _ => hT_symm) (fun _ => hT_eig)]
  ring

theorem depolMatrix_symm (A : Type*) [Fintype A] [DecidableEq A] (γ : ℝ) :
    (depolMatrix A γ)ᵀ = depolMatrix A γ := by
  ext a b
  simp only [Matrix.transpose_apply, depolMatrix, Matrix.of_apply, eq_comm]

theorem depolMatrix_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (a b : A) :
    0 ≤ depolMatrix A γ a b := by
  simp only [depolMatrix, Matrix.of_apply]
  split_ifs <;> positivity

theorem depolMatrix_row_sum {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (γ : ℝ) (a : A) :
    ∑ b : A, depolMatrix A γ a b = 1 := by
  have hne : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [depolMatrix, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hne]
  ring

theorem depolMatrix_eig {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (γ : ℝ) (a : A) :
    depolMatrix A γ *ᵥ B.α a = (if a = 0 then 1 else γ) • B.α a := by
  ext y
  simp only [Matrix.mulVec, dotProduct, depolMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  have hsplit : ∑ z : A, ((if y = z then γ else 0) + (1 - γ) / (Fintype.card A : ℝ)) * B.α a z =
      γ * B.α a y + (1 - γ) * expectFin (B.α a) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    congr 1
    simp only [expectFin, ← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]
  rw [hsplit]
  by_cases ha : a = 0
  · subst ha
    have h0 : expectFin (B.α 0) = 1 := by
      have : B.α 0 = fun _ => 1 := funext B.α_zero
      rw [this]; exact expectFin_const 1
    simp only [ite_true, B.α_zero, h0]
    ring
  · simp only [ha, ite_false, B.expect_eq_zero ha]
    ring

theorem depolOp_mem_Icc {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : (ι → A) → ℝ} {lo hi : ℝ} (hf : ∀ y, f y ∈ Set.Icc lo hi) (y : ι → A) :
    depolOp γ f y ∈ Set.Icc lo hi :=
  tensorMatrixOp_mem_Icc (fun _ => depolMatrix_nonneg hγ0 hγ1) (fun _ => depolMatrix_row_sum γ) hf y

theorem fourierCoeff_depolOp {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (γ : ℝ) (f : (ι → A) → ℝ) (x : ι → A) :
    fourierCoeff B (depolOp γ f) x = γ ^ tupleDeg x * fourierCoeff B f x := by
  rw [depolOp, fourierCoeff_tensorMatrixOp B (fun _ => depolMatrix_symm A γ)
    (fun _ => depolMatrix_eig B γ)]
  congr 1
  calc (∏ i : ι, if x i = 0 then (1 : ℝ) else γ)
      = ∏ i ∈ Finset.univ.filter (fun i => x i ≠ 0), γ := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases h : x i = 0 <;> simp [h]
    _ = γ ^ tupleDeg x := by simp [tupleDeg, tupleSupp]

theorem unifMatrix_symm (A : Type*) [Fintype A] : (unifMatrix A)ᵀ = unifMatrix A := by
  ext a b; rfl

theorem unifMatrix_nonneg (A : Type*) [Fintype A] (a b : A) : 0 ≤ unifMatrix A a b := by
  simp only [unifMatrix, Matrix.of_apply]; positivity

theorem unifMatrix_row_sum {A : Type*} [Fintype A] [Zero A] (a : A) :
    ∑ b : A, unifMatrix A a b = 1 := by
  have hne : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [unifMatrix, hne]

theorem unifMatrix_eig {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (a : A) :
    unifMatrix A *ᵥ B.α a = (if a = 0 then 1 else 0) • B.α a := by
  ext y
  simp only [Matrix.mulVec, dotProduct, unifMatrix, Matrix.of_apply, Pi.smul_apply]
  have hrew : ∑ z : A, (1 : ℝ) / (Fintype.card A : ℝ) * B.α a z = expectFin (B.α a) := by
    simp only [expectFin, ← Finset.mul_sum, div_eq_inv_mul, mul_one]
  rw [hrew]
  by_cases ha : a = 0
  · subst ha
    have h0 : expectFin (B.α 0) = 1 := by
      have : B.α 0 = fun _ => 1 := funext B.α_zero
      rw [this]; exact expectFin_const 1
    simp [B.α_zero, h0]
  · simp [ha, B.expect_eq_zero ha]

theorem avgOut_mem_Icc {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (S : Finset ι) {f : (ι → A) → ℝ} {lo hi : ℝ} (hf : ∀ y, f y ∈ Set.Icc lo hi) (y : ι → A) :
    avgOut S f y ∈ Set.Icc lo hi := by
  refine tensorMatrixOp_mem_Icc (fun i a b => ?_) (fun i a => ?_) hf y
  · split_ifs
    · exact unifMatrix_nonneg A a b
    · by_cases h : a = b <;> simp [Matrix.one_apply, h]
  · split_ifs
    · exact unifMatrix_row_sum a
    · simp [Matrix.one_apply]

theorem fourierCoeff_avgOut {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (S : Finset ι) (f : (ι → A) → ℝ) (x : ι → A) :
    fourierCoeff B (avgOut S f) x =
      if Disjoint (tupleSupp x) S then fourierCoeff B f x else 0 := by
  rw [avgOut, fourierCoeff_tensorMatrixOp B
    (c := fun i a => if i ∈ S then (if a = 0 then 1 else 0) else 1)
    (fun i => by by_cases hi : i ∈ S <;> simp [hi, unifMatrix_symm])
    (fun i a => by by_cases hi : i ∈ S <;> simp [hi, unifMatrix_eig])]
  by_cases hdisj : Disjoint (tupleSupp x) S
  · simp only [hdisj, ite_true]
    have hprod : ∏ i : ι, (if i ∈ S then if x i = 0 then (1 : ℝ) else 0 else 1) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      split_ifs with hi hxi
      · rfl
      · exfalso
        exact Finset.disjoint_left.mp hdisj (mem_tupleSupp.mpr hxi) hi
      · rfl
    rw [hprod, one_mul]
  · simp only [hdisj, ite_false]
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨i, hi_supp, hi_S⟩ := hdisj
    have hprod : ∏ j : ι, (if j ∈ S then if x j = 0 then (1 : ℝ) else 0 else 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi_S, mem_tupleSupp.mp hi_supp]
    rw [hprod, zero_mul]

/-! ### Definition 5 (Low-degree influences), basis independence, and Lemma 6 -/

/-- **Definition 5**: the degree-`k` influence of coordinate `i` on `f : (ι → A) → ℝ` with respect
to an orthonormal basis `B`, defined as `I_i^{≤k}(f) = ∑_{x : x_i ≠ 0, |x| ≤ k} f̂(α_x)^2`. -/
noncomputable def lowDegInfluence {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A) (k : ℕ)
    (f : (ι → A) → ℝ) (i : ι) : ℝ :=
  ∑ x : ι → A with x i ≠ 0 ∧ tupleDeg x ≤ k, fourierCoeff B f x ^ 2

/-- Total influence `I_i(f) = ∑_{x : x_i ≠ 0} f̂(α_x)^2` of coordinate `i` on `f`. -/
noncomputable def totalInfluence {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A) (f : (ι → A) → ℝ) (i : ι) :
    ℝ :=
  ∑ x : ι → A with x i ≠ 0, fourierCoeff B f x ^ 2

theorem lowDegInfluence_eq_sum {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A) (k : ℕ)
    (f : (ι → A) → ℝ) (i : ι) :
    lowDegInfluence B k f i =
      ∑ x : ι → A with x i ≠ 0 ∧ tupleDeg x ≤ k, fourierCoeff B f x ^ 2 := by
  rw [lowDegInfluence]

theorem totalInfluence_eq_sum {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A) (f : (ι → A) → ℝ) (i : ι) :
    totalInfluence B f i = ∑ x : ι → A with x i ≠ 0, fourierCoeff B f x ^ 2 := by
  rw [totalInfluence]

theorem lowDegInfluence_nonneg {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A) (k : ℕ)
    (f : (ι → A) → ℝ) (i : ι) : 0 ≤ lowDegInfluence B k f i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem totalInfluence_nonneg {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A) (f : (ι → A) → ℝ) (i : ι) :
    0 ≤ totalInfluence B f i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lowDegInfluence_le_totalInfluence {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A) (k : ℕ)
    (f : (ι → A) → ℝ) (i : ι) :
    lowDegInfluence B k f i ≤ totalInfluence B f i :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx => by simp_all)
    fun _ _ _ => sq_nonneg _

/-- The total Fourier weight on a fixed support `S` is independent of the choice of orthonormal
basis `B` (since `∑_{supp x ⊆ T} f̂(α_x)^2 = E[(avgOut Tᶜ f)^2]` is basis-independent). -/
theorem sum_fourierCoeff_sq_supp_eq_of_orthonormalBasisFin {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Zero A]
    (B₁ B₂ : OrthonormalBasisFin A) (f : (ι → A) → ℝ) (S : Finset ι) :
    ∑ x : ι → A with tupleSupp x = S, fourierCoeff B₁ f x ^ 2 =
      ∑ x : ι → A with tupleSupp x = S, fourierCoeff B₂ f x ^ 2 := by
  have hsub (B : OrthonormalBasisFin A) (T : Finset ι) :
      ∑ x : ι → A with tupleSupp x ⊆ T, fourierCoeff B f x ^ 2 =
        innerFin (avgOut Tᶜ f) (avgOut Tᶜ f) := by
    rw [parseval B]
    simp_rw [fourierCoeff_avgOut B Tᶜ f, ← sq]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : tupleSupp x ⊆ T ↔ Disjoint (tupleSupp x) Tᶜ :=
      ⟨fun h => Finset.disjoint_right.mpr fun i hi h' => (Finset.mem_compl.mp hi) (h h'),
        fun h i hi => by
          by_contra hni
          exact Finset.disjoint_left.mp h hi (Finset.mem_compl.mpr hni)⟩
    by_cases h : tupleSupp x ⊆ T
    · simp [h, hiff.mp h]
    · simp [h, show ¬Disjoint (tupleSupp x) Tᶜ from fun hd => h (hiff.mpr hd)]
  have heq_sub (T : Finset ι) :
      ∑ x : ι → A with tupleSupp x ⊆ T, fourierCoeff B₁ f x ^ 2 =
        ∑ x : ι → A with tupleSupp x ⊆ T, fourierCoeff B₂ f x ^ 2 := by
    rw [hsub B₁ T, hsub B₂ T]
  induction S using Finset.strongInduction with
  | H S ih =>
    have hdecomp (B : OrthonormalBasisFin A) :
        ∑ x : ι → A with tupleSupp x ⊆ S, fourierCoeff B f x ^ 2 =
          (∑ x : ι → A with tupleSupp x = S, fourierCoeff B f x ^ 2) +
          ∑ T ∈ S.ssubsets, ∑ x : ι → A with tupleSupp x = T, fourierCoeff B f x ^ 2 := by
      have hpart : (Finset.univ.filter fun x : ι → A => tupleSupp x ⊆ S) =
          (Finset.univ.filter fun x : ι → A => tupleSupp x = S) ∪
          S.ssubsets.biUnion (fun T => Finset.univ.filter fun x : ι → A => tupleSupp x = T) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_ssubsets]
        constructor
        · intro h
          by_cases heq : tupleSupp x = S
          · exact Or.inl heq
          · exact Or.inr ⟨tupleSupp x, Finset.ssubset_iff_subset_ne.mpr ⟨h, heq⟩, rfl⟩
        · rintro (rfl | ⟨T, hT, rfl⟩)
          · exact Finset.Subset.rfl
          · exact hT.subset
      rw [hpart, Finset.sum_union, Finset.sum_biUnion]
      · intro T₁ _ T₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
      · rw [Finset.disjoint_right]
        intro x hx
        simp only [Finset.mem_biUnion, Finset.mem_ssubsets, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨T, hT, rfl⟩ := hx
        exact hT.ne
    have h1 := hdecomp B₁
    have h2 := hdecomp B₂
    have hss : ∑ T ∈ S.ssubsets, ∑ x : ι → A with tupleSupp x = T, fourierCoeff B₁ f x ^ 2 =
        ∑ T ∈ S.ssubsets, ∑ x : ι → A with tupleSupp x = T, fourierCoeff B₂ f x ^ 2 :=
      Finset.sum_congr rfl fun T hT => ih T (Finset.mem_ssubsets.mp hT)
    linarith [heq_sub S]

/-- **Basis independence of Definition 5**: `lowDegInfluence B k f i` does not depend on the choice
of orthonormal basis `B` with `B.α 0 = 1`. -/
theorem lowDegInfluence_eq_of_orthonormalBasisFin {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Zero A]
    (B₁ B₂ : OrthonormalBasisFin A) (k : ℕ) (f : (ι → A) → ℝ) (i : ι) :
    lowDegInfluence B₁ k f i = lowDegInfluence B₂ k f i := by
  have hgroup (B : OrthonormalBasisFin A) :
      lowDegInfluence B k f i =
        ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => i ∈ S ∧ S.card ≤ k),
          ∑ x : ι → A with tupleSupp x = S, fourierCoeff B f x ^ 2 := by
    rw [lowDegInfluence, ← Finset.sum_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro ⟨hxi, hdeg⟩
        exact ⟨tupleSupp x, ⟨mem_tupleSupp.mpr hxi, hdeg⟩, rfl⟩
      · rintro ⟨S, ⟨hiS, hSk⟩, rfl⟩
        exact ⟨mem_tupleSupp.mp hiS, hSk⟩
    · intro S₁ _ S₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  rw [hgroup B₁, hgroup B₂]
  exact Finset.sum_congr rfl fun S _ =>
    sum_fourierCoeff_sq_supp_eq_of_orthonormalBasisFin B₁ B₂ f S

/-- Sum of low-degree influences bound: `∑ i, I_i^{≤k}(f) ≤ k` for every `f : (ι → A) → [0, 1]`. -/
theorem sum_lowDegInfluence_le {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (k : ℕ) {f : (ι → A) → ℝ} (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    ∑ i : ι, lowDegInfluence B k f i ≤ (k : ℝ) := by
  have hsum : ∑ i : ι, lowDegInfluence B k f i =
      ∑ x : ι → A with tupleDeg x ≤ k, (tupleDeg x : ℝ) * fourierCoeff B f x ^ 2 := by
    simp only [lowDegInfluence]
    have hrew : ∀ i : ι,
        (∑ x : ι → A with x i ≠ 0 ∧ tupleDeg x ≤ k, fourierCoeff B f x ^ 2) =
          ∑ x : ι → A with tupleDeg x ≤ k, if x i ≠ 0 then fourierCoeff B f x ^ 2 else 0 :=
      fun i => by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : tupleDeg x ≤ k <;> by_cases h2 : x i ≠ 0 <;> simp [h1, h2]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum]
  calc ∑ x : ι → A with tupleDeg x ≤ k, (tupleDeg x : ℝ) * fourierCoeff B f x ^ 2
      ≤ ∑ x : ι → A with tupleDeg x ≤ k, (k : ℝ) * fourierCoeff B f x ^ 2 :=
        Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_filter.mp hx).2) (sq_nonneg _)
    _ = (k : ℝ) * ∑ x : ι → A with tupleDeg x ≤ k, fourierCoeff B f x ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (k : ℝ) * ∑ x : ι → A, fourierCoeff B f x ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _)
          (Nat.cast_nonneg k)
    _ = (k : ℝ) * innerFin f f := by
        rw [parseval B f f]; simp_rw [sq]
    _ ≤ (k : ℝ) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
        calc innerFin f f ≤ expectFin (fun _ : ι → A => (1 : ℝ)) :=
              expectFin_mono fun y => by
                have h0 := (hf y).1; have h1 := (hf y).2; nlinarith
          _ = 1 := expectFin_const 1
    _ = (k : ℝ) := mul_one _

/-- Total influence sum for depolarized functions: `∑ i, I_i(U_γ f) ≤ 1 / (1 - γ^2)` for
`γ ∈ [0, 1)` and `f : (ι → A) → [0, 1]`. -/
theorem sum_totalInfluence_depolOp_le {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : (ι → A) → ℝ} (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    ∑ i : ι, totalInfluence B (depolOp γ f) i ≤ 1 / (1 - γ ^ 2) := by
  have h1γ2 : 0 < 1 - γ ^ 2 := sub_pos.mpr (by nlinarith)
  have hsum : ∑ i : ι, totalInfluence B (depolOp γ f) i =
      ∑ x : ι → A, (tupleDeg x : ℝ) * (γ ^ tupleDeg x) ^ 2 * fourierCoeff B f x ^ 2 := by
    simp only [totalInfluence]
    have hrew : ∀ i : ι,
        (∑ x : ι → A with x i ≠ 0, fourierCoeff B (depolOp γ f) x ^ 2) =
          ∑ x : ι → A, if x i ≠ 0 then (γ ^ tupleDeg x) ^ 2 * fourierCoeff B f x ^ 2 else 0 :=
      fun i => by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [fourierCoeff_depolOp, mul_pow]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rfl
  have hbound (m : ℕ) : (m : ℝ) * (γ ^ m) ^ 2 ≤ 1 / (1 - γ ^ 2) := by
    have hq0 : 0 ≤ γ ^ 2 := sq_nonneg γ
    have hq1 : γ ^ 2 < 1 := by nlinarith
    rw [le_div_iff₀ h1γ2]
    have hgeom : (m : ℝ) * (γ ^ 2) ^ m * (1 - γ ^ 2) ≤ 1 := by
      have hmul_pow : (m : ℝ) * (γ ^ 2) ^ m * (1 - γ ^ 2) ≤
          ∑ j ∈ Finset.range m, (γ ^ 2) ^ j * (1 - γ ^ 2) := by
        calc (m : ℝ) * (γ ^ 2) ^ m * (1 - γ ^ 2)
            = ∑ _j ∈ Finset.range m, (γ ^ 2) ^ m * (1 - γ ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
          _ ≤ ∑ j ∈ Finset.range m, (γ ^ 2) ^ j * (1 - γ ^ 2) :=
              Finset.sum_le_sum fun j hj =>
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_of_le_one hq0 hq1.le (Nat.le_of_lt (Finset.mem_range.mp hj)))
                  h1γ2.le
      have htelesc : ∑ j ∈ Finset.range m, (γ ^ 2) ^ j * (1 - γ ^ 2) = 1 - (γ ^ 2) ^ m := by
        rw [← Finset.sum_mul]
        have := geom_sum_mul_neg (γ ^ 2) m
        linarith
      rw [htelesc] at hmul_pow
      linarith [pow_nonneg hq0 m]
    have hpow : (γ ^ m) ^ 2 = (γ ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    rwa [hpow]
  rw [hsum]
  calc ∑ x : ι → A, (tupleDeg x : ℝ) * (γ ^ tupleDeg x) ^ 2 * fourierCoeff B f x ^ 2
      ≤ ∑ x : ι → A, (1 / (1 - γ ^ 2)) * fourierCoeff B f x ^ 2 :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hbound (tupleDeg x)) (sq_nonneg _)
    _ = (1 / (1 - γ ^ 2)) * innerFin f f := by
        rw [← Finset.mul_sum, parseval B f f]; simp_rw [sq]
    _ ≤ (1 / (1 - γ ^ 2)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc innerFin f f ≤ expectFin (fun _ : ι → A => (1 : ℝ)) :=
              expectFin_mono fun y => by
                have h0 := (hf y).1; have h1 := (hf y).2; nlinarith
          _ = 1 := expectFin_const 1
    _ = 1 / (1 - γ ^ 2) := mul_one _

/-- Coordinate relabelling preserves low-degree influences: `I_i^{≤k}(f ∘ π^*) = I_{π(i)}^{≤k}(f)`.
-/
theorem lowDegInfluence_comp_equiv {ι ι' A : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (k : ℕ) (e : ι ≃ ι') (f : (ι' → A) → ℝ) (i : ι) :
    lowDegInfluence B k (fun y : ι → A => f (fun j => y (e.symm j))) i =
      lowDegInfluence B k f (e i) := by
  let φ : (ι → A) ≃ (ι' → A) :=
    { toFun := fun y j => y (e.symm j)
      invFun := fun z l => z (e l)
      left_inv := fun y => funext fun l => by simp
      right_inv := fun z => funext fun j => by simp }
  have hcoeff (x : ι → A) :
      fourierCoeff B (fun y => f (φ y)) x = fourierCoeff B f (φ x) := by
    have hprod : ∀ y : ι → A, prodBasis B x y = prodBasis B (φ x) (φ y) := fun y => by
      simp only [prodBasis]
      exact (Equiv.prod_comp e.symm fun l => B.α (x l) (y l)).symm
    simp only [fourierCoeff]
    calc innerFin (fun y => f (φ y)) (prodBasis B x)
        = innerFin (fun y => f (φ y)) (fun y => prodBasis B (φ x) (φ y)) := by
          congr 1; funext y; exact hprod y
      _ = innerFin f (prodBasis B (φ x)) := innerFin_comp_equiv φ f (prodBasis B (φ x))
  have hdeg (x : ι → A) : tupleDeg (φ x) = tupleDeg x := by
    simp only [tupleDeg, tupleSupp]
    refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h; exact e.symm.injective h
    · intro l hl
      refine ⟨e l, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hl ⊢
      simpa using hl
  simp only [lowDegInfluence]
  refine Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨by simpa [φ] using hx.1, by rw [hdeg]; exact hx.2⟩
  · intro x₁ _ x₂ _ h; exact φ.injective h
  · intro x' hx'
    refine ⟨φ.symm x', ?_, φ.apply_symm_apply x'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
    refine ⟨by simpa [φ] using hx'.1, ?_⟩
    rw [← hdeg, φ.apply_symm_apply]
    exact hx'.2
  · intro x _
    exact congrArg (· ^ 2) (hcoeff x)

/-- Grouping a function `f : (Fin R × Fin d → A) → ℝ` into blocks `f̄ : (Fin R → Fin d → A) → ℝ`.
-/
def groupFunc {R d : ℕ} {A : Type*} (f : (Fin R × Fin d → A) → ℝ) :
    (Fin R → Fin d → A) → ℝ :=
  fun y => f (fun p => y p.1 p.2)

theorem groupFunc_apply {R d : ℕ} {A : Type*} (f : (Fin R × Fin d → A) → ℝ)
    (y : Fin R → Fin d → A) :
    groupFunc f y = f (fun p => y p.1 p.2) := by
  rw [groupFunc]

/-- **Lemma 6** (block grouping of low-degree influences): for every `f : (Fin R × Fin d → A) → ℝ`,
`k : ℕ`, and block index `i : Fin R`,
`I_i^{≤k}(f̄) ≤ ∑_{j : Fin d} I_{(i, j)}^{≤ d * k}(f)`. -/
theorem lowDegInfluence_groupFunc_le {R d : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (k : ℕ) (f : (Fin R × Fin d → A) → ℝ) (i : Fin R) :
    lowDegInfluence (B.pow d) k (groupFunc f) i ≤
      ∑ j : Fin d, lowDegInfluence B (d * k) f (i, j) := by
  let e : (Fin R × Fin d → A) ≃ (Fin R → Fin d → A) := Equiv.curry (Fin R) (Fin d) A
  have hcoeff (x : Fin R × Fin d → A) :
      fourierCoeff (B.pow d) (groupFunc f) (e x) = fourierCoeff B f x := by
    have hprod (y : Fin R × Fin d → A) :
        prodBasis (B.pow d) (e x) (e y) = prodBasis B x y := by
      simp only [prodBasis, OrthonormalBasisFin.pow, e, Equiv.curry_apply]
      exact (Fintype.prod_prod_type (fun p : Fin R × Fin d => B.α (x p) (y p))).symm
    simp only [fourierCoeff]
    rw [← innerFin_comp_equiv e (groupFunc f) (prodBasis (B.pow d) (e x))]
    congr 1
    funext y
    exact hprod y
  have hdeg_le (x : Fin R × Fin d → A) : tupleDeg x ≤ d * tupleDeg (e x) := by
    have hsub : tupleSupp x ⊆ tupleSupp (e x) ×ˢ (Finset.univ : Finset (Fin d)) := by
      intro ⟨r, j⟩ hmem
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ j⟩
      rw [mem_tupleSupp] at hmem ⊢
      intro hzero
      exact hmem (by simpa [e] using congrFun hzero j)
    calc tupleDeg x ≤ (tupleSupp (e x) ×ˢ (Finset.univ : Finset (Fin d))).card :=
          Finset.card_le_card hsub
      _ = tupleDeg (e x) * d := by simp [tupleDeg]
      _ = d * tupleDeg (e x) := mul_comm _ _
  have hstep1 : lowDegInfluence (B.pow d) k (groupFunc f) i =
      ∑ x : Fin R × Fin d → A with e x i ≠ 0 ∧ tupleDeg (e x) ≤ k,
        fourierCoeff B f x ^ 2 := by
    simp only [lowDegInfluence]
    refine (Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro x' hx'
      refine ⟨e.symm x', ?_, e.apply_symm_apply x'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
      simpa using hx'
    · intro x _
      rw [hcoeff x]
  have hstep2 : (∑ x : Fin R × Fin d → A with e x i ≠ 0 ∧ tupleDeg (e x) ≤ k,
      fourierCoeff B f x ^ 2) ≤
      ∑ x : Fin R × Fin d → A with e x i ≠ 0 ∧ tupleDeg x ≤ d * k,
        fourierCoeff B f x ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, (hdeg_le x).trans (Nat.mul_le_mul_left d hx.2)⟩
  have hstep3 : (∑ x : Fin R × Fin d → A with e x i ≠ 0 ∧ tupleDeg x ≤ d * k,
      fourierCoeff B f x ^ 2) ≤
      ∑ j : Fin d, lowDegInfluence B (d * k) f (i, j) := by
    simp only [lowDegInfluence]
    have hrew : ∀ j : Fin d,
        (∑ x : Fin R × Fin d → A with x (i, j) ≠ 0 ∧ tupleDeg x ≤ d * k, fourierCoeff B f x ^ 2) =
          ∑ x : Fin R × Fin d → A with tupleDeg x ≤ d * k,
            if x (i, j) ≠ 0 then fourierCoeff B f x ^ 2 else 0 := fun j => by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : tupleDeg x ≤ d * k <;> by_cases h2 : x (i, j) ≠ 0 <;> simp [h1, h2]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hL : (∑ x : Fin R × Fin d → A with e x i ≠ 0 ∧ tupleDeg x ≤ d * k,
        fourierCoeff B f x ^ 2) =
        ∑ x : Fin R × Fin d → A with tupleDeg x ≤ d * k,
          if e x i ≠ 0 then fourierCoeff B f x ^ 2 else 0 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : tupleDeg x ≤ d * k <;> by_cases h2 : e x i ≠ 0 <;> simp [h1, h2]
    rw [hL]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxi : e x i ≠ 0
    · simp only [eq_true hxi, ite_true]
      have hex : ∃ j : Fin d, x (i, j) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hxi (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      calc fourierCoeff B f x ^ 2
          = (if x (i, j₀) ≠ 0 then fourierCoeff B f x ^ 2 else 0) := by simp [hj₀]
        _ ≤ ∑ j : Fin d, if x (i, j) ≠ 0 then fourierCoeff B f x ^ 2 else 0 :=
            Finset.single_le_sum
              (f := fun j => if x (i, j) ≠ 0 then fourierCoeff B f x ^ 2 else 0)
              (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ j₀)
    · simp only [hxi, ite_false]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  exact hstep1.le.trans (hstep2.trans hstep3)

end Papers.lipics_icalp_2020_62
