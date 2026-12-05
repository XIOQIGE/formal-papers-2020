module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Superalgebra.Basic
public import PaperLib.Algebra.Superalgebra.Defs
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap

import PaperLib.Algebra.Superalgebra.Exterior
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Superpolynomials, Gradings, and Superdifferential Operators on `ℂ^{1|2n}`

Formalizes the superpolynomial algebra `𝒫(ℂ^{1|2n})`, its parity and degree gradings,
multiplication and superderivation operators, and the algebras `𝒟(ℂ^{1|2n})` and
`𝒫𝒟(ℂ^{1|2n})` from Section 2 of Dene Lepine, *Explicit formulas for Eigenvalues of Capelli
operators for the Lie superalgebra `\frak{osp}(1|2n)`*
(`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- `OddSpace`, `SuperPoly`, `superPolyBasis`, `monom`, `genY`, `genX`.
- `superPolyParityGrading`, `monom_mem_superPolyParityGrading`, `superPolyHomog`,
  `superPolyHomogBasis`, `homogProj`, `sum_homogProj`.
- `mulY`, `mulX`, `derivY`, `derivX`, `DiffConst`, `PolyDiffOp`,
  `homogeneousPart_mem_polyDiffOp`.

## Source correspondence

- `CdCalculation.tex` (`arXiv:2011.08357v1`), Section 2
  (lines 178–183).
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2011_08357

/-! ### Superpolynomial algebra, parity grading, and homogeneous degree decomposition -/

section SuperPolyAlgebra

/-- The `2n`-dimensional complex odd coordinate space `ℂ^{2n}`. -/
abbrev OddSpace (n : ℕ) := Fin (2 * n) → ℂ
/-- The superpolynomial algebra `𝒫(ℂ^{1|2n}) ≅ ℂ[y] ⊗ Λ(ℂ^{2n})`. -/
abbrev SuperPoly (n : ℕ) := Polynomial ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddSpace n)

/-- Canonical `ℂ`-basis of `SuperPoly n` indexed by `ℕ × Finset (Fin (2 * n))`. -/
noncomputable def superPolyBasis (n : ℕ) :
    Module.Basis (ℕ × Finset (Fin (2 * n))) ℂ (SuperPoly n) :=
  (Polynomial.basisMonomials ℂ).tensorProduct (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra

/-- Monomial basis element `y^a x_S` of `SuperPoly n`. -/
noncomputable def monom (n a : ℕ) (S : Finset (Fin (2 * n))) : SuperPoly n :=
  superPolyBasis n (a, S)

theorem monom_def (n a : ℕ) (S : Finset (Fin (2 * n))) :
    monom n a S = superPolyBasis n (a, S) := rfl

/-- Explicit tensor form `(Polynomial.X ^ a) ⊗ₜ e_S` of `monom n a S`. -/
theorem monom_eq_X_pow_tmul (n a : ℕ) (S : Finset (Fin (2 * n))) :
    monom n a S = ((Polynomial.X : Polynomial ℂ) ^ a) ⊗ₜ[ℂ]
      (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra S := by
  rw [monom, superPolyBasis, Module.Basis.tensorProduct_apply, Polynomial.coe_basisMonomials,
    Polynomial.X_pow_eq_monomial]

@[simp, grind =] theorem monom_zero_empty (n : ℕ) : monom n 0 ∅ = 1 := by
  rw [monom_eq_X_pow_tmul, pow_zero, Module.Basis.exteriorAlgebra_eq_prod_map_sort]
  simp [Algebra.TensorProduct.one_def]

/-- Even polynomial generator `y = X ⊗ₜ 1` of `SuperPoly n`. -/
noncomputable def genY (n : ℕ) : SuperPoly n :=
  (Polynomial.X : Polynomial ℂ) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddSpace n))
@[simp, grind =] theorem genY_eq_monom (n : ℕ) : genY n = monom n 1 ∅ := by
  rw [genY, monom_eq_X_pow_tmul, pow_one, Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp

/-- Odd Grassmann generator `x_i = 1 ⊗ₜ ι(e_i)` of `SuperPoly n`. -/
noncomputable def genX (n : ℕ) (i : Fin (2 * n)) : SuperPoly n :=
  (1 : Polynomial ℂ) ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ))
@[simp, grind =] theorem genX_eq_monom (n : ℕ) (i : Fin (2 * n)) : genX n i = monom n 0 {i} := by
  rw [genX, monom_eq_X_pow_tmul, pow_zero, TauCeti.ExteriorAlgebra.basis_singleton,
    Pi.basisFun_apply]

end SuperPolyAlgebra

section SuperPolyGradings

@[instance_reducible] private noncomputable def basisPartitionDecomp {ι κ M : Type*}
    [DecidableEq κ] [AddCommGroup M] [Module ℂ M] (b : Module.Basis ι ℂ M) (f : ι → κ) :
    DirectSum.Decomposition
      (fun k ↦ Submodule.span ℂ (Set.range fun q : {q : ι // f q = k} ↦ b q.1)) :=
  let P : κ → Submodule ℂ M :=
    fun k ↦ Submodule.span ℂ (Set.range fun q : {q : ι // f q = k} ↦ b q.1)
  let hli (k : κ) : LinearIndependent ℂ (fun q : {q : ι // f q = k} ↦ b q.1) :=
    b.linearIndependent.comp Subtype.val Subtype.coe_injective
  let bP (k : κ) : Module.Basis {q : ι // f q = k} ℂ (P k) := Module.Basis.span (hli k)
  let decomp : M →ₗ[ℂ] ⨁ k, ↥(P k) :=
    b.constr ℂ fun i ↦ DirectSum.lof ℂ κ (fun k ↦ ↥(P k)) (f i)
      ⟨b i, Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩⟩
  DirectSum.Decomposition.ofLinearMap P decomp (b.ext fun i ↦ by simp [decomp])
    (DirectSum.linearMap_ext ℂ fun k ↦ (bP k).ext fun ⟨i, hi⟩ ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply, decomp]
      rw [Module.Basis.coe_span_apply, Module.Basis.constr_basis]; subst hi
      congr 1
      exact Subtype.ext (Module.Basis.coe_span_apply (hli (f i)) ⟨i, rfl⟩).symm)

private lemma mem_basisPartition_iff {ι κ M : Type*} [AddCommMonoid M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (f : ι → κ) (k : κ) (x : M) :
    x ∈ Submodule.span ℂ (Set.range fun q : {q : ι // f q = k} ↦ b q.1) ↔
      ∀ q, b.repr x q ≠ 0 → f q = k := by
  have hrange : (Set.range fun q : {q : ι // f q = k} ↦ b q.1) = b '' {q : ι | f q = k} := by
    ext y; simp
  rw [hrange, Module.Basis.mem_span_image]
  exact ⟨fun h q hq ↦ h (Finsupp.mem_support_iff.mpr hq),
    fun h q hq ↦ h q (Finsupp.mem_support_iff.mp hq)⟩

private lemma span_monom_mul_mem {n : ℕ} {κ : Type*} (f : ℕ × Finset (Fin (2 * n)) → κ)
    {k₁ k₂ k : κ} {p₁ p₂ : SuperPoly n}
    (hp₁ : p₁ ∈ Submodule.span ℂ (Set.range fun q : {q // f q = k₁} ↦ superPolyBasis n q.1))
    (hp₂ : p₂ ∈ Submodule.span ℂ (Set.range fun q : {q // f q = k₂} ↦ superPolyBasis n q.1))
    (hstep : ∀ a₁ a₂ S₁ S₂, f (a₁, S₁) = k₁ → f (a₂, S₂) = k₂ → Disjoint S₁ S₂ →
      f (a₁ + a₂, S₁ ∪ S₂) = k) :
    p₁ * p₂ ∈ Submodule.span ℂ (Set.range fun q : {q // f q = k} ↦ superPolyBasis n q.1) := by
  refine Submodule.span_induction ?_ (by simp [zero_mem])
    (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hp₁
  rintro _ ⟨⟨⟨a₁, S₁⟩, h₁⟩, rfl⟩
  refine Submodule.span_induction ?_ (by simp [zero_mem])
    (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) hp₂
  rintro _ ⟨⟨⟨a₂, S₂⟩, h₂⟩, rfl⟩; change monom n a₁ S₁ * monom n a₂ S₂ ∈ _
  rw [monom_eq_X_pow_tmul, monom_eq_X_pow_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← pow_add]
  by_cases hdisj : Disjoint S₁ S₂
  · let s₁ : Set.powersetCard (Fin (2 * n)) S₁.card := ⟨S₁, rfl⟩
    let s₂ : Set.powersetCard (Fin (2 * n)) S₂.card := ⟨S₂, rfl⟩
    rw [ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℂ (Fin (2 * n))) s₁ s₂ hdisj]
    have hs : (Set.powersetCard.disjUnion (s := s₁) (t := s₂) hdisj).1 = S₁ ∪ S₂ := by
      simp [Set.powersetCard.disjUnion, s₁, s₂]
    rw [hs]
    have hmem : monom n (a₁ + a₂) (S₁ ∪ S₂) ∈
        Submodule.span ℂ (Set.range fun q : {q // f q = k} ↦ superPolyBasis n q.1) :=
      Submodule.subset_span ⟨⟨(a₁ + a₂, S₁ ∪ S₂), hstep _ _ _ _ h₁ h₂ hdisj⟩, rfl⟩
    rw [monom_eq_X_pow_tmul] at hmem
    set u := (Set.powersetCard.permOfDisjoint (s := s₁) (t := s₂) hdisj).sign
    rcases Int.units_eq_one_or u with hu | hu
    · simpa [hu] using hmem
    · rw [hu, Units.neg_smul, one_smul, TensorProduct.tmul_neg]; exact neg_mem hmem
  · rw [ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℂ (Fin (2 * n)))
        (⟨S₁, rfl⟩ : Set.powersetCard (Fin (2 * n)) S₁.card)
        (⟨S₂, rfl⟩ : Set.powersetCard (Fin (2 * n)) S₂.card) hdisj,
      TensorProduct.tmul_zero]; exact zero_mem _

/-- Parity `ZMod 2`-grading on `SuperPoly n`, where `monom n a S` has parity `S.card : ZMod 2`. -/
noncomputable def superPolyParityGrading (n : ℕ) (d : ZMod 2) : Submodule ℂ (SuperPoly n) :=
  Submodule.span ℂ
    (Set.range fun q : {q : ℕ × Finset (Fin (2 * n)) // (q.2.card : ZMod 2) = d} ↦
      superPolyBasis n q.1)

/-- Monomial membership `monom n a S ∈ superPolyParityGrading n (S.card : ZMod 2)`. -/
theorem monom_mem_superPolyParityGrading (n a : ℕ) (S : Finset (Fin (2 * n))) :
    monom n a S ∈ superPolyParityGrading n (S.card : ZMod 2) :=
  Submodule.subset_span ⟨⟨(a, S), rfl⟩, rfl⟩

@[simp, grind =] theorem mem_superPolyParityGrading_iff {n : ℕ} {d : ZMod 2} {p : SuperPoly n} :
    p ∈ superPolyParityGrading n d ↔
      ∀ q, (superPolyBasis n).repr p q ≠ 0 → (q.2.card : ZMod 2) = d :=
  mem_basisPartition_iff (superPolyBasis n) (fun q ↦ (q.2.card : ZMod 2)) d p

@[no_expose] noncomputable instance instDecompositionSuperPolyParityGrading (n : ℕ) :
    DirectSum.Decomposition (superPolyParityGrading n) :=
  basisPartitionDecomp (superPolyBasis n) (fun q ↦ (q.2.card : ZMod 2))

theorem superPolyParityGrading_mul_mem {n : ℕ} {i j : ZMod 2} {p₁ p₂ : SuperPoly n}
    (hp₁ : p₁ ∈ superPolyParityGrading n i) (hp₂ : p₂ ∈ superPolyParityGrading n j) :
    p₁ * p₂ ∈ superPolyParityGrading n (i + j) :=
  span_monom_mul_mem _ hp₁ hp₂ fun _ _ _ _ h₁ h₂ hd ↦ by
    rw [Finset.card_union_of_disjoint hd, Nat.cast_add, h₁, h₂]

/-- `SuperPoly n` is a `ZMod 2`-graded `ℂ`-algebra under `superPolyParityGrading n`. -/
noncomputable instance instGradedAlgebraSuperPolyParityGrading (n : ℕ) :
    GradedAlgebra (superPolyParityGrading n) where
  one_mem := by
    simpa only [← monom_zero_empty n, Finset.card_empty, Nat.cast_zero] using
      monom_mem_superPolyParityGrading n 0 ∅
  mul_mem {_ _ _ _} hp₁ hp₂ := superPolyParityGrading_mul_mem hp₁ hp₂

/-- `SuperPoly n` is supercommutative under `superPolyParityGrading n`. -/
noncomputable instance instIsSuperCommutativeSuperPolyParityGrading (n : ℕ) :
    Superalgebra.IsSuperCommutative (superPolyParityGrading n) where
  mul_comm_koszul {i j p₁ p₂} hp₁ hp₂ := by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [add_mul, mul_add, smul_add, hx, hy])
      (fun c _ _ hx ↦ by rw [smul_mul_assoc, mul_smul_comm, hx, smul_comm]) hp₁
    rintro _ ⟨⟨⟨a₁, S₁⟩, h₁⟩, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [mul_add, add_mul, smul_add, hx, hy])
      (fun c _ _ hx ↦ by rw [mul_smul_comm, smul_mul_assoc, hx, smul_comm]) hp₂
    rintro _ ⟨⟨⟨a₂, S₂⟩, h₂⟩, rfl⟩
    change monom n a₁ S₁ * monom n a₂ S₂ =
      Superalgebra.koszulSign i j • (monom n a₂ S₂ * monom n a₁ S₁)
    rw [monom_eq_X_pow_tmul, monom_eq_X_pow_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_comm ((Polynomial.X : Polynomial ℂ) ^ a₁)]
    have he₁ := h₁ ▸ (Pi.basisFun ℂ (Fin (2 * n))).exteriorAlgebra_mem_evenOdd_card S₁
    have he₂ := h₂ ▸ (Pi.basisFun ℂ (Fin (2 * n))).exteriorAlgebra_mem_evenOdd_card S₂
    rw [Superalgebra.IsSuperCommutative.mul_comm_koszul he₁ he₂]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h
    · simp [h]
    · simp only [h, Units.neg_smul, one_smul]; rw [TensorProduct.tmul_neg]

theorem genY_mem_superPolyParityGrading (n : ℕ) : genY n ∈ superPolyParityGrading n 0 := by
  rw [genY_eq_monom]; exact monom_mem_superPolyParityGrading n 1 ∅
theorem genX_mem_superPolyParityGrading (n : ℕ) (i : Fin (2 * n)) :
    genX n i ∈ superPolyParityGrading n 1 := by
  rw [genX_eq_monom]; exact monom_mem_superPolyParityGrading n 0 {i}

/-- Total-degree `k` homogeneous subspace `𝒫^k(ℂ^{1|2n})` of `SuperPoly n`. -/
noncomputable def superPolyHomog (n k : ℕ) : Submodule ℂ (SuperPoly n) :=
  Submodule.span ℂ
    (Set.range fun q : {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k} ↦
      superPolyBasis n q.1)

/-- Monomial membership `monom n a S ∈ superPolyHomog n (a + S.card)`. -/
theorem monom_mem_superPolyHomog (n a : ℕ) (S : Finset (Fin (2 * n))) :
    monom n a S ∈ superPolyHomog n (a + S.card) :=
  Submodule.subset_span ⟨⟨(a, S), rfl⟩, rfl⟩

@[simp, grind =] theorem mem_superPolyHomog_iff {n k : ℕ} {p : SuperPoly n} :
    p ∈ superPolyHomog n k ↔ ∀ q, (superPolyBasis n).repr p q ≠ 0 → q.1 + q.2.card = k :=
  mem_basisPartition_iff (superPolyBasis n) (fun q ↦ q.1 + q.2.card) k p

/-- Canonical basis of the homogeneous degree-`k` subspace `superPolyHomog n k`. -/
noncomputable def superPolyHomogBasis (n k : ℕ) :
    Module.Basis {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k} ℂ (superPolyHomog n k) :=
  Module.Basis.span ((superPolyBasis n).linearIndependent.comp Subtype.val Subtype.coe_injective)

@[simp, grind =] theorem coe_superPolyHomogBasis (n k : ℕ)
    (q : {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k}) :
    (superPolyHomogBasis n k q : SuperPoly n) = monom n q.1.1 q.1.2 :=
  Module.Basis.coe_span_apply
    ((superPolyBasis n).linearIndependent.comp Subtype.val Subtype.coe_injective) q

instance instFiniteDimensionalSuperPolyHomog (n k : ℕ) :
    FiniteDimensional ℂ (superPolyHomog n k) := by
  have hfin : Finite {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = k} :=
    Finite.of_injective (fun q ↦ ((⟨q.1.1, by have := q.2; omega⟩ : Fin (k + 1)), q.1.2))
      fun a b h ↦ by
        rcases a with ⟨⟨a₁, S₁⟩, ha⟩; rcases b with ⟨⟨a₂, S₂⟩, hb⟩
        dsimp only at h; simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Subtype.ext (Prod.ext h.1 h.2)
  exact Module.Finite.of_basis (superPolyHomogBasis n k)

@[no_expose] noncomputable instance instDecompositionSuperPolyHomog (n : ℕ) :
    DirectSum.Decomposition (superPolyHomog n) :=
  basisPartitionDecomp (superPolyBasis n) (fun q ↦ q.1 + q.2.card)

theorem superPolyHomog_mul_mem {n i j : ℕ} {p₁ p₂ : SuperPoly n}
    (hp₁ : p₁ ∈ superPolyHomog n i) (hp₂ : p₂ ∈ superPolyHomog n j) :
    p₁ * p₂ ∈ superPolyHomog n (i + j) :=
  span_monom_mul_mem _ hp₁ hp₂ fun _ _ _ _ h₁ h₂ hd ↦ by
    dsimp only at h₁ h₂ ⊢; rw [Finset.card_union_of_disjoint hd]; omega

/-- `SuperPoly n` is an `ℕ`-graded `ℂ`-algebra under `superPolyHomog n`. -/
noncomputable instance instGradedAlgebraSuperPolyHomog (n : ℕ) :
    GradedAlgebra (superPolyHomog n) where
  one_mem := by
    simpa only [← monom_zero_empty n, Finset.card_empty, add_zero] using
      monom_mem_superPolyHomog n 0 ∅
  mul_mem {_ _ _ _} hp₁ hp₂ := superPolyHomog_mul_mem hp₁ hp₂

/-- Homogeneous projection of degree `k` on `SuperPoly n`. -/
noncomputable def homogProj (n k : ℕ) : SuperPoly n →ₗ[ℂ] SuperPoly n :=
  (superPolyHomog n k).subtype.comp
    ((DFinsupp.lapply k).comp (DirectSum.decomposeLinearEquiv (superPolyHomog n)).toLinearMap)

theorem homogProj_apply (n k : ℕ) (p : SuperPoly n) :
    homogProj n k p = (DirectSum.decompose (superPolyHomog n) p k : SuperPoly n) := rfl

/-- The sum of the nonzero homogeneous projections of `p : SuperPoly n` equals `p`. -/
theorem sum_homogProj (n : ℕ) [∀ (k) (x : ↥(superPolyHomog n k)), Decidable (x ≠ 0)]
    (p : SuperPoly n) :
    (∑ k ∈ (DirectSum.decompose (superPolyHomog n) p).support, homogProj n k p) = p :=
  DirectSum.sum_support_decompose (superPolyHomog n) p

end SuperPolyGradings

/-! ### Superderivations, multiplication operators, and differential operator algebras -/

section DiffOperators

/-- Left multiplication by `y` on `SuperPoly n`. -/
noncomputable def mulY (n : ℕ) : Module.End ℂ (SuperPoly n) := LinearMap.mulLeft ℂ (genY n)
/-- Left multiplication by `x_i` on `SuperPoly n`. -/
noncomputable def mulX (n : ℕ) (i : Fin (2 * n)) : Module.End ℂ (SuperPoly n) :=
  LinearMap.mulLeft ℂ (genX n i)
/-- Partial superderivation `∂_y` on `SuperPoly n`. -/
noncomputable def derivY (n : ℕ) : Module.End ℂ (SuperPoly n) :=
  Polynomial.derivative.rTensor (ExteriorAlgebra ℂ (OddSpace n))
/-- Partial odd superderivation `∂_i` on `SuperPoly n` via interior contraction. -/
noncomputable def derivX (n : ℕ) (i : Fin (2 * n)) : Module.End ℂ (SuperPoly n) :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (OddSpace n)))
    (LinearMap.proj i)).lTensor (Polynomial ℂ)

theorem mulY_apply (n : ℕ) (p : SuperPoly n) : mulY n p = genY n * p := rfl
theorem mulX_apply (n : ℕ) (i : Fin (2 * n)) (p : SuperPoly n) : mulX n i p = genX n i * p := rfl

@[simp, grind =] theorem mulY_tmul (n : ℕ) (p : Polynomial ℂ) (e : ExteriorAlgebra ℂ (OddSpace n)) :
    mulY n (p ⊗ₜ[ℂ] e) = (Polynomial.X * p) ⊗ₜ[ℂ] e := by
  rw [mulY, LinearMap.mulLeft_apply, genY, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
@[simp, grind =] theorem mulX_tmul (n : ℕ) (i : Fin (2 * n)) (p : Polynomial ℂ)
    (e : ExteriorAlgebra ℂ (OddSpace n)) :
    mulX n i (p ⊗ₜ[ℂ] e) = p ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ)) * e) := by
  rw [mulX, LinearMap.mulLeft_apply, genX, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
@[simp, grind =] theorem derivY_tmul (n : ℕ) (p : Polynomial ℂ)
    (e : ExteriorAlgebra ℂ (OddSpace n)) :
    derivY n (p ⊗ₜ[ℂ] e) = Polynomial.derivative p ⊗ₜ[ℂ] e := rfl
@[simp, grind =] theorem derivX_tmul (n : ℕ) (i : Fin (2 * n)) (p : Polynomial ℂ)
    (e : ExteriorAlgebra ℂ (OddSpace n)) :
    derivX n i (p ⊗ₜ[ℂ] e) =
      p ⊗ₜ[ℂ] CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (OddSpace n)))
        (LinearMap.proj i) e := rfl

@[simp, grind =] theorem mulY_monom (n a : ℕ) (S : Finset (Fin (2 * n))) :
    mulY n (monom n a S) = monom n (a + 1) S := by
  rw [monom_eq_X_pow_tmul, mulY_tmul, ← pow_succ', monom_eq_X_pow_tmul]

@[simp, grind =] theorem derivY_monom (n a : ℕ) (S : Finset (Fin (2 * n))) :
    derivY n (monom n a S) = if a = 0 then 0 else (a : ℂ) • monom n (a - 1) S := by
  rw [monom_eq_X_pow_tmul, derivY_tmul]; rcases a with _ | a
  · simp
  · rw [Polynomial.derivative_X_pow_succ, ← Polynomial.smul_eq_C_mul, ← TensorProduct.smul_tmul',
      ← monom_eq_X_pow_tmul]; simp

theorem derivY_monom_zero (n : ℕ) (S : Finset (Fin (2 * n))) : derivY n (monom n 0 S) = 0 := by
  simp
theorem derivY_monom_succ (n a : ℕ) (S : Finset (Fin (2 * n))) :
    derivY n (monom n (a + 1) S) = ((a + 1 : ℕ) : ℂ) • monom n a S := by simp

private lemma basisFun_coord_eq_proj (n : ℕ) (i : Fin (2 * n)) :
    (Pi.basisFun ℂ (Fin (2 * n))).coord i = LinearMap.proj i := LinearMap.ext fun _ ↦ rfl

private lemma tmul_units_smul {n : ℕ} (u : ℤˣ) (p : Polynomial ℂ)
    (e : ExteriorAlgebra ℂ (OddSpace n)) :
    p ⊗ₜ[ℂ] (u • e) = (u : ℤ) • (p ⊗ₜ[ℂ] e) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, TensorProduct.tmul_neg, Units.val_neg, Units.val_one, neg_smul,
      one_smul]

@[simp, grind =] theorem mulX_monom (n : ℕ) (i : Fin (2 * n)) (a : ℕ)
    (S : Finset (Fin (2 * n))) :
    mulX n i (monom n a S) =
      if i ∈ S then 0
      else ((-1 : ℤˣ) ^ (S.filter (· < i)).card : ℤ) • monom n a (insert i S) := by
  rw [monom_eq_X_pow_tmul, mulX_tmul, ← Pi.basisFun_apply,
    TauCeti.ExteriorAlgebra.ι_mul_basis (Pi.basisFun ℂ (Fin (2 * n))) i S]
  by_cases hi : i ∈ S
  · simp [hi]
  · have hf : (insert i S).filter (· < i) = S.filter (· < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj.resolve_left (ne_of_lt hlt), hlt⟩, fun h ↦ ⟨Or.inr h.1, h.2⟩⟩
    simp only [hi, ↓reduceIte]
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hf, tmul_units_smul,
      ← monom_eq_X_pow_tmul, Units.val_pow_eq_pow_val]

@[simp, grind =] theorem derivX_monom (n : ℕ) (i : Fin (2 * n)) (a : ℕ)
    (S : Finset (Fin (2 * n))) :
    derivX n i (monom n a S) =
      if i ∉ S then 0
      else ((-1 : ℤˣ) ^ (S.filter (· < i)).card : ℤ) • monom n a (S.erase i) := by
  rw [monom_eq_X_pow_tmul, derivX_tmul, ← basisFun_coord_eq_proj,
    TauCeti.ExteriorAlgebra.contractLeft_coord_basis (Pi.basisFun ℂ (Fin (2 * n))) i S]
  by_cases hi : i ∈ S
  · simp only [hi, not_true_eq_false, ↓reduceIte]
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, tmul_units_smul,
      ← monom_eq_X_pow_tmul, Units.val_pow_eq_pow_val]
  · simp [hi]

theorem derivX_monom_of_mem {n : ℕ} {i : Fin (2 * n)} {a : ℕ} {S : Finset (Fin (2 * n))}
    (hi : i ∈ S) :
    derivX n i (monom n a S) =
      ((-1 : ℤˣ) ^ (S.filter (· < i)).card : ℤ) • monom n a (S.erase i) := by simp [hi]
theorem derivX_monom_of_notMem {n : ℕ} {i : Fin (2 * n)} {a : ℕ} {S : Finset (Fin (2 * n))}
    (hi : i ∉ S) : derivX n i (monom n a S) = 0 := by simp [hi]

/-- Canonical Heisenberg commutator `[∂_y, y] = 1`. -/
@[simp, grind =] theorem derivY_comp_mulY_sub (n : ℕ) :
    derivY n ∘ₗ mulY n - mulY n ∘ₗ derivY n = 1 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul p e => simp [TensorProduct.add_tmul]
  | add u v hu hv =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_add, one_apply_eq_self] at hu hv ⊢
    rw [hu, hv]

theorem derivY_comp_mulX (n : ℕ) (i : Fin (2 * n)) :
    derivY n ∘ₗ mulX n i = mulX n i ∘ₗ derivY n := TensorProduct.ext' fun _ _ ↦ by simp
theorem derivX_comp_mulY (n : ℕ) (i : Fin (2 * n)) :
    derivX n i ∘ₗ mulY n = mulY n ∘ₗ derivX n i := TensorProduct.ext' fun _ _ ↦ by simp
theorem derivY_comp_derivX (n : ℕ) (i : Fin (2 * n)) :
    derivY n ∘ₗ derivX n i = derivX n i ∘ₗ derivY n := TensorProduct.ext' fun _ _ ↦ by simp
theorem mulY_comp_mulX (n : ℕ) (i : Fin (2 * n)) :
    mulY n ∘ₗ mulX n i = mulX n i ∘ₗ mulY n := TensorProduct.ext' fun _ _ ↦ by simp

@[simp, grind =] theorem mulX_comp_mulX_add (n : ℕ) (i j : Fin (2 * n)) :
    mulX n i ∘ₗ mulX n j + mulX n j ∘ₗ mulX n i = 0 := by
  refine TensorProduct.ext' fun p e ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, mulX_tmul, LinearMap.zero_apply,
    ← TensorProduct.tmul_add, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul,
    TensorProduct.tmul_zero]

@[simp, grind =] theorem derivX_comp_derivX_add (n : ℕ) (i j : Fin (2 * n)) :
    derivX n i ∘ₗ derivX n j + derivX n j ∘ₗ derivX n i = 0 := by
  refine TensorProduct.ext' fun p e ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, derivX_tmul, LinearMap.zero_apply,
    ← TensorProduct.tmul_add]
  rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel, TensorProduct.tmul_zero]

@[simp, grind =] theorem derivX_comp_mulX_add (n : ℕ) (i j : Fin (2 * n)) :
    derivX n i ∘ₗ mulX n j + mulX n j ∘ₗ derivX n i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul p e =>
    simp only [LinearMap.add_apply, LinearMap.comp_apply, mulX_tmul, derivX_tmul,
      ← TensorProduct.tmul_add, CliffordAlgebra.contractLeft_ι_mul, sub_add_cancel,
      LinearMap.proj_apply]
    by_cases hij : i = j
    · subst hij; simp [Pi.single_eq_same]
    · simp [hij]
  | add u v hu hv =>
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add] at hu hv ⊢
    split_ifs at hu hv ⊢ <;> simp_all

private lemma isHomogeneous_of_monom {n : ℕ} {d : ZMod 2} {T : Module.End ℂ (SuperPoly n)}
    (hT : ∀ (k : ZMod 2) (a : ℕ) (S : Finset (Fin (2 * n))),
      (S.card : ZMod 2) = k → T (monom n a S) ∈ superPolyParityGrading n (k + d)) :
    TauCeti.LinearMap.IsHomogeneous T (superPolyParityGrading n) (superPolyParityGrading n) d := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro k p hp
  refine Submodule.span_induction ?_ (by simp [zero_mem])
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hp
  rintro _ ⟨⟨⟨a, S⟩, hS⟩, rfl⟩; exact hT k a S hS

theorem isHomogeneous_mulY (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (mulY n)
      (superPolyParityGrading n) (superPolyParityGrading n) 0 :=
  isHomogeneous_of_monom fun k a S hS ↦ by
    rw [mulY_monom, add_zero]; exact hS ▸ monom_mem_superPolyParityGrading n (a + 1) S

theorem isHomogeneous_mulX (n : ℕ) (i : Fin (2 * n)) :
    TauCeti.LinearMap.IsHomogeneous (mulX n i)
      (superPolyParityGrading n) (superPolyParityGrading n) 1 :=
  isHomogeneous_of_monom fun k a S hS ↦ by
    rw [mulX_monom]; split_ifs with hi
    · exact zero_mem _
    · exact zsmul_mem ((by rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, hS] :
        ((insert i S).card : ZMod 2) = k + 1) ▸ monom_mem_superPolyParityGrading n a (insert i S)) _

/-- `derivY n` is an even superderivation of `SuperPoly n`. -/
theorem isSuperderivation_derivY (n : ℕ) :
    Superalgebra.IsSuperderivation (superPolyParityGrading n) 0 (derivY n) := by
  rw [Superalgebra.isSuperderivation_iff]
  refine ⟨isHomogeneous_of_monom fun k a S hS ↦ ?_, fun i u _ v ↦ ?_⟩
  · rw [derivY_monom, add_zero]; split_ifs
    · exact zero_mem _
    · exact Submodule.smul_mem _ _ (hS ▸ monom_mem_superPolyParityGrading n (a - 1) S)
  · rw [Superalgebra.koszulSign_zero_left, one_smul]
    have hleib : ∀ x y : SuperPoly n, derivY n (x * y) = derivY n x * y + x * derivY n y := by
      intro x y
      induction x using TensorProduct.inductionOn with
      | tmul p₁ e₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul p₂ e₂ => simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.add_tmul]
        | add a b ha hb => simp [mul_add, ha, hb]; abel
      | add a b ha hb => simp [add_mul, ha, hb]; abel
    exact hleib u v

/-- `derivX n i` is an odd superderivation of `SuperPoly n`. -/
theorem isSuperderivation_derivX (n : ℕ) (i : Fin (2 * n)) :
    Superalgebra.IsSuperderivation (superPolyParityGrading n) 1 (derivX n i) := by
  rw [Superalgebra.isSuperderivation_iff]
  refine ⟨isHomogeneous_of_monom fun k a S hS ↦ ?_, fun k u hu v ↦ ?_⟩
  · rw [derivX_monom]; by_cases hi : i ∈ S
    · simp only [hi, not_true_eq_false, ↓reduceIte]
      have hcard : ((S.erase i).card : ZMod 2) = k + 1 := by
        have hc := congrArg (Nat.cast (R := ZMod 2)) (Finset.card_erase_add_one hi)
        rw [Nat.cast_add, Nat.cast_one, hS] at hc
        have h01 : (0 : ZMod 2) + 1 = 1 ∧ (1 : ZMod 2) + 1 = 0 := ⟨by decide, by decide⟩
        rcases Superalgebra.eq_zero_or_eq_one ((S.erase i).card : ZMod 2) with h | h <;>
          rw [h] at hc ⊢ <;> linear_combination hc - h01.1 - h01.2
      exact zsmul_mem (hcard ▸ monom_mem_superPolyParityGrading n a (S.erase i)) _
    · simp [hi, zero_mem]
  · refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [add_mul, hx, hy]; abel)
      (fun c _ _ hx ↦ by simp [hx, smul_add, smul_comm c]) hu
    rintro _ ⟨⟨⟨a, S⟩, hS⟩, rfl⟩
    change derivX n i (monom n a S * v) =
      derivX n i (monom n a S) * v + Superalgebra.koszulSign 1 k • (monom n a S * derivX n i v)
    induction v using TensorProduct.inductionOn with
    | tmul p₂ e₂ =>
      have heS := hS ▸ (Pi.basisFun ℂ (Fin (2 * n))).exteriorAlgebra_mem_evenOdd_card S
      rw [monom_eq_X_pow_tmul, Algebra.TensorProduct.tmul_mul_tmul, derivX_tmul, derivX_tmul,
        derivX_tmul, (Superalgebra.isSuperderivation_contractLeft (LinearMap.proj i)).leibniz
          heS e₂, TensorProduct.tmul_add]
      rcases Int.units_eq_one_or (Superalgebra.koszulSign 1 k) with h | h
      · simp [h, Algebra.TensorProduct.tmul_mul_tmul]
      · simp only [h, Units.neg_smul, one_smul, Algebra.TensorProduct.tmul_mul_tmul]
        rw [TensorProduct.tmul_neg]
    | add x y hx hy => simp [mul_add, smul_add, hx, hy]; abel

/-- Constant-coefficient superdifferential operators `𝒟(ℂ^{1|2n})`. -/
noncomputable def DiffConst (n : ℕ) : Subalgebra ℂ (Module.End ℂ (SuperPoly n)) :=
  Algebra.adjoin ℂ (Set.insert (derivY n) (Set.range (derivX n)))

/-- Polynomial-coefficient superdifferential operators `𝒫𝒟(ℂ^{1|2n})`. -/
noncomputable def PolyDiffOp (n : ℕ) : Subalgebra ℂ (Module.End ℂ (SuperPoly n)) :=
  Algebra.adjoin ℂ
    (Set.insert (mulY n) (Set.insert (derivY n) (Set.range (mulX n) ∪ Set.range (derivX n))))

theorem mulY_mem_polyDiffOp (n : ℕ) : mulY n ∈ PolyDiffOp n :=
  Algebra.subset_adjoin (Set.mem_insert _ _)
theorem derivY_mem_polyDiffOp (n : ℕ) : derivY n ∈ PolyDiffOp n :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
theorem mulX_mem_polyDiffOp (n : ℕ) (i : Fin (2 * n)) : mulX n i ∈ PolyDiffOp n :=
  Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_union_left _ ⟨i, rfl⟩)))
theorem derivX_mem_polyDiffOp (n : ℕ) (i : Fin (2 * n)) : derivX n i ∈ PolyDiffOp n :=
  Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨i, rfl⟩)))

theorem diffConst_le_polyDiffOp (n : ℕ) : DiffConst n ≤ PolyDiffOp n := by
  rw [DiffConst, Algebra.adjoin_le_iff]
  rintro x (rfl | ⟨i, rfl⟩); exacts [derivY_mem_polyDiffOp n, derivX_mem_polyDiffOp n i]

/-- Homogeneous parity parts of a product of endomorphisms of `SuperPoly n`. -/
theorem endHomogPart_mul (n : ℕ) (A B : Module.End ℂ (SuperPoly n)) :
    let P := Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n)
    P 0 (A * B) = P 0 A * P 0 B + P 1 A * P 1 B ∧
    P 1 (A * B) = P 0 A * P 1 B + P 1 A * P 0 B := by
  let E := TauCeti.LinearMap.homogeneousSubmodule
    (R := ℂ) (S := ℂ) (superPolyParityGrading n) (superPolyParityGrading n)
  let Q := Superalgebra.proj E
  have hQ (d : ZMod 2) (f : Module.End ℂ (SuperPoly n)) :
      Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) d f =
        Q d f :=
    (Superalgebra.proj_homogeneousSubmodule_apply _ _ d f).symm
  have hmul : A * B = (Q 0 A * Q 0 B + Q 1 A * Q 1 B) + (Q 0 A * Q 1 B + Q 1 A * Q 0 B) := by
    conv_lhs =>
      rw [← Superalgebra.proj_zero_add_proj_one E A, ← Superalgebra.proj_zero_add_proj_one E B]
    simp only [add_mul, mul_add]; abel
  have h0 : Q 0 A * Q 0 B + Q 1 A * Q 1 B ∈ E 0 := add_mem
    (SetLike.mul_mem_graded (Superalgebra.proj_mem E 0 A) (Superalgebra.proj_mem E 0 B))
    (SetLike.mul_mem_graded (Superalgebra.proj_mem E 1 A) (Superalgebra.proj_mem E 1 B))
  have h1 : Q 0 A * Q 1 B + Q 1 A * Q 0 B ∈ E 1 := add_mem
    (SetLike.mul_mem_graded (Superalgebra.proj_mem E 0 A) (Superalgebra.proj_mem E 1 B))
    (SetLike.mul_mem_graded (Superalgebra.proj_mem E 1 A) (Superalgebra.proj_mem E 0 B))
  have hq0 : Q 0 (A * B) = Q 0 A * Q 0 B + Q 1 A * Q 1 B := by
    rw [hmul, map_add, Superalgebra.proj_of_mem_same E h0,
      Superalgebra.proj_of_mem_ne E h1 (by decide), add_zero]
  have hq1 : Q 1 (A * B) = Q 0 A * Q 1 B + Q 1 A * Q 0 B := by
    rw [hmul, map_add, Superalgebra.proj_of_mem_ne E h0 (by decide),
      Superalgebra.proj_of_mem_same E h1, zero_add]
  dsimp only; simp_rw [hQ]; exact ⟨hq0, hq1⟩

/-- `PolyDiffOp n` is closed under taking even and odd homogeneous parts in `End(SuperPoly n)`. -/
theorem homogeneousPart_mem_polyDiffOp (n : ℕ) (d : ZMod 2) {D : Module.End ℂ (SuperPoly n)}
    (hD : D ∈ PolyDiffOp n) :
    Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) d D ∈
      PolyDiffOp n := by
  let E := TauCeti.LinearMap.homogeneousSubmodule
    (R := ℂ) (S := ℂ) (superPolyParityGrading n) (superPolyParityGrading n)
  let P := Superalgebra.proj E
  have hmem : ∀ F ∈ PolyDiffOp n, P 0 F ∈ PolyDiffOp n ∧ P 1 F ∈ PolyDiffOp n := by
    intro F hF
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hF
    · rintro g (rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · have hg := TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_mulY n)
        rw [Superalgebra.proj_of_mem_same E hg, Superalgebra.proj_of_mem_ne E hg (by decide)]
        exact ⟨mulY_mem_polyDiffOp n, zero_mem _⟩
      · have hg := TauCeti.LinearMap.mem_homogeneousSubmodule.mpr
          (isSuperderivation_derivY n).isHomogeneous
        rw [Superalgebra.proj_of_mem_same E hg, Superalgebra.proj_of_mem_ne E hg (by decide)]
        exact ⟨derivY_mem_polyDiffOp n, zero_mem _⟩
      · have hg := TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_mulX n i)
        rw [Superalgebra.proj_of_mem_ne E hg (by decide), Superalgebra.proj_of_mem_same E hg]
        exact ⟨zero_mem _, mulX_mem_polyDiffOp n i⟩
      · have hg := TauCeti.LinearMap.mem_homogeneousSubmodule.mpr
          (isSuperderivation_derivX n i).isHomogeneous
        rw [Superalgebra.proj_of_mem_ne E hg (by decide), Superalgebra.proj_of_mem_same E hg]
        exact ⟨zero_mem _, derivX_mem_polyDiffOp n i⟩
    · intro c
      have hc : algebraMap ℂ (Module.End ℂ (SuperPoly n)) c ∈ E 0 :=
        SetLike.algebraMap_mem_graded (A := E) c
      rw [Superalgebra.proj_of_mem_same E hc, Superalgebra.proj_of_mem_ne E hc (by decide)]
      exact ⟨(PolyDiffOp n).algebraMap_mem c, zero_mem _⟩
    · intro A B _ _ hA hB; rw [map_add, map_add]; exact ⟨add_mem hA.1 hB.1, add_mem hA.2 hB.2⟩
    · intro A B _ _ hA hB; obtain ⟨h0, h1⟩ := endHomogPart_mul n A B
      have h0' : P 0 (A * B) = P 0 A * P 0 B + P 1 A * P 1 B := by
        simpa only [P, E, Superalgebra.proj_homogeneousSubmodule_apply] using h0
      have h1' : P 1 (A * B) = P 0 A * P 1 B + P 1 A * P 0 B := by
        simpa only [P, E, Superalgebra.proj_homogeneousSubmodule_apply] using h1
      rw [h0', h1']
      exact ⟨add_mem (mul_mem hA.1 hB.1) (mul_mem hA.2 hB.2),
        add_mem (mul_mem hA.1 hB.2) (mul_mem hA.2 hB.1)⟩
  rw [← Superalgebra.proj_homogeneousSubmodule_apply]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
  exacts [(hmem D hD).1, (hmem D hD).2]

end DiffOperators


end Papers.arxiv_2011_08357
