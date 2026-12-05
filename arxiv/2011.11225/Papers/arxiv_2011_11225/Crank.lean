module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, Zeev Dvir, "Proof of the Kakeya
   set conjecture over rings of integers modulo square-free $N$", arXiv:2011.11225,
   https://arxiv.org/abs/2011.11225, DOI: https://doi.org/10.5070/c61055361. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic

/-!
# Kronecker Products, Tensor-Product Subspace Bounds, and Matrix-Set Crank

This file formalizes the Kronecker product compatibility, tensor-product subspace dimension lower
bound, and the matrix-set `crank` machinery under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.11225».kronecker_mul_kronecker`: mixed-product identity
  `(A₁ ⊗ₖ A₂) * (B₁ ⊗ₖ B₂) = (A₁ * B₁) ⊗ₖ (A₂ * B₂)`.
* `Papers.«arxiv-2011.11225».kroneckerVecEquiv`: canonical linear equivalence
  `(m₁ → F) ⊗[F] (m₂ → F) ≃ₗ[F] (m₁ × m₂ → F)`.
* `Papers.«arxiv-2011.11225».finrank_span_tmul_ge`: dimension lower bound for spans of pure
  tensors `{v i ⊗ₜ y | y ∈ B i}` inside `V ⊗[F] U`.
* `Papers.«arxiv-2011.11225».finrank_span_kroneckerVec_ge`: coordinate-space Kronecker vector
  corollary inside `m₁ × m₂ → F`.
* `Papers.«arxiv-2011.11225».crank` and `Papers.«arxiv-2011.11225».crankSet`: row-span rank of a
  family or finite set of matrices sharing a column index type.
* `Papers.«arxiv-2011.11225».crank_mul_le`: right matrix multiplication does not increase `crank`.
* `Papers.«arxiv-2011.11225».crank_kronecker_ge`: multiplicative lower bound on `crank` of a
  Kronecker-product family.

## Source correspondence

* Section 3 (Fact 3.2, Lemma 3.3).
* Section 4 (Definition 4.8, Lemma 4.9, Lemma 4.10).
-/

namespace Papers.arxiv_2011_11225

open scoped Kronecker TensorProduct

public section

/-! ### Kronecker multiplication and coordinate tensor equivalence -/

/-- The Kronecker product is multiplicative with respect to matrix multiplication. -/
theorem kronecker_mul_kronecker
    {F a₁ a₂ n₁ n₂ b₁ b₂ : Type*} [CommSemiring F] [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix a₁ n₁ F) (A₂ : Matrix a₂ n₂ F)
    (B₁ : Matrix n₁ b₁ F) (B₂ : Matrix n₂ b₂ F) :
    (A₁ ⊗ₖ A₂) * (B₁ ⊗ₖ B₂) = (A₁ * B₁) ⊗ₖ (A₂ * B₂) :=
  (Matrix.mul_kronecker_mul A₁ B₁ A₂ B₂).symm

/-- Canonical linear equivalence identifying the tensor product `(m₁ → F) ⊗[F] (m₂ → F)` with
the coordinate function space `m₁ × m₂ → F`. -/
noncomputable def kroneckerVecEquiv
    (F m₁ m₂ : Type*) [CommSemiring F] [Finite m₂] :
    (m₁ → F) ⊗[F] (m₂ → F) ≃ₗ[F] (m₁ × m₂ → F) :=
  let _ := Fintype.ofFinite m₂
  let _ := Classical.decEq m₂
  let reorder : (m₂ → (m₁ → F)) ≃ₗ[F] (m₁ × m₂ → F) :=
    { toFun := fun g ij ↦ g ij.2 ij.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f j i ↦ f (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (TensorProduct.piScalarRight F F (m₁ → F) m₂).trans reorder

/-- Evaluation of `kroneckerVecEquiv` on a pure tensor `u ⊗ₜ[F] v`. -/
@[simp]
theorem kroneckerVecEquiv_tmul
    {F m₁ m₂ : Type*} [CommSemiring F] [Finite m₂]
    (u : m₁ → F) (v : m₂ → F) :
    kroneckerVecEquiv F m₁ m₂ (u ⊗ₜ[F] v) = fun ij ↦ u ij.1 * v ij.2 := by
  let _ := Fintype.ofFinite m₂
  let _ := Classical.decEq m₂
  ext ij
  simp [kroneckerVecEquiv, mul_comm]

/-- Inverse of `kroneckerVecEquiv` on a Kronecker product vector. -/
theorem kroneckerVecEquiv_symm_kroneckerVec
    {F m₁ m₂ : Type*} [CommSemiring F] [Finite m₂]
    (u : m₁ → F) (v : m₂ → F) :
    (kroneckerVecEquiv F m₁ m₂).symm (fun ij ↦ u ij.1 * v ij.2) = u ⊗ₜ[F] v := by
  rw [LinearEquiv.symm_apply_eq, kroneckerVecEquiv_tmul]

/-! ### Tensor-product subspace dimension bound -/

/-- If `v : ι → V` is linearly independent and each subset `B i ⊆ U` spans a subspace of
dimension at least `k`, then `{v i ⊗ₜ y | y ∈ B i}` spans a subspace of dimension at least
`Fintype.card ι * k` in `V ⊗[F] U`. -/
theorem finrank_span_tmul_ge
    {F V U : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup U] [Module F U] [Module.Finite F V] [Module.Finite F U]
    {ι : Type*} [Fintype ι] {v : ι → V} (hv : LinearIndependent F v)
    (B : ι → Set U) {k : ℕ}
    (hB : ∀ i, k ≤ Module.finrank F (Submodule.span F (B i))) :
    Fintype.card ι * k ≤
      Module.finrank F
        (Submodule.span F {z : V ⊗[F] U | ∃ i, ∃ y ∈ B i, z = v i ⊗ₜ[F] y}) := by
  classical
  have hb_ex : ∀ i : ι, ∃ b : Fin k → U, (∀ j, b j ∈ B i) ∧ LinearIndependent F b := by
    intro i
    obtain ⟨f, hfB, _, hfli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (B i)
    refine ⟨fun j ↦ f (Fin.castLE (hB i) j), fun j ↦ hfB _, ?_⟩
    exact hfli.comp _ (Fin.castLE_injective (hB i))
  choose b hbB hbli using hb_ex
  let w : ι × Fin k → V ⊗[F] U := fun p ↦ v p.1 ⊗ₜ[F] b p.1 p.2
  have hproj : ∀ i : ι, ∃ φ : V →ₗ[F] F, ∀ j : ι, φ (v j) = if j = i then 1 else 0 := by
    intro i
    let p := Submodule.span F (Set.range v)
    let bv : Module.Basis ι F p := Module.Basis.span hv
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (bv.coord i)
    refine ⟨φ, fun j ↦ ?_⟩
    have hj : (bv j : V) = v j := Module.Basis.coe_span_apply hv j
    calc
      φ (v j) = φ (bv j : V) := by rw [hj]
      _ = (φ.comp p.subtype) (bv j) := rfl
      _ = bv.coord i (bv j) := by rw [hφ]
      _ = if j = i then 1 else 0 := by
        simp [Module.Basis.coord_apply, Finsupp.single_apply]
  have hwli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    obtain ⟨φ, hφ⟩ := hproj p.1
    let P : V ⊗[F] U →ₗ[F] U := (TensorProduct.lid F U).toLinearMap ∘ₗ φ.rTensor U
    have hP_tmul : ∀ (x : V) (y : U), P (x ⊗ₜ[F] y) = φ x • y := fun x y ↦ rfl
    have hsum : ∑ j : Fin k, c (p.1, j) • b p.1 j = 0 := by
      have h0 : P (∑ q : ι × Fin k, c q • w q) = 0 := by rw [hc, map_zero]
      rw [map_sum] at h0
      simp_rw [map_smul, w, hP_tmul, hφ] at h0
      rw [Fintype.sum_prod_type] at h0
      have hinner :
          ∀ i : ι,
            (∑ j : Fin k, c (i, j) • ((if i = p.1 then (1 : F) else 0) • b i j)) =
              if i = p.1 then ∑ j : Fin k, c (p.1, j) • b p.1 j else 0 := by
        intro i
        split_ifs with hi
        · subst hi
          simp
        · simp
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact h0
    exact (Fintype.linearIndependent_iff.mp (hbli p.1) (fun j ↦ c (p.1, j)) hsum) p.2
  have hsub :
      Submodule.span F (Set.range w) ≤
        Submodule.span F {z : V ⊗[F] U | ∃ i, ∃ y ∈ B i, z = v i ⊗ₜ[F] y} := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨⟨i, j⟩, rfl⟩
    exact Submodule.subset_span ⟨i, b i j, hbB i j, rfl⟩
  calc
    Fintype.card ι * k = Fintype.card (ι × Fin k) := by simp
    _ = Module.finrank F (Submodule.span F (Set.range w)) := (finrank_span_eq_card hwli).symm
    _ ≤ Module.finrank F
          (Submodule.span F {z : V ⊗[F] U | ∃ i, ∃ y ∈ B i, z = v i ⊗ₜ[F] y}) :=
        Submodule.finrank_mono hsub

/-- Coordinate-space Kronecker vector corollary of `finrank_span_tmul_ge`: if `v : ι → (m₁ → F)`
is linearly independent and each `B i ⊆ (m₂ → F)` spans a subspace of dimension at least `k`,
then the vectors `fun ij ↦ v i ij.1 * y ij.2` span a subspace of dimension at least
`Fintype.card ι * k`. -/
theorem finrank_span_kroneckerVec_ge
    {F m₁ m₂ : Type*} [Field F] [Finite m₁] [Finite m₂]
    {ι : Type*} [Fintype ι] {v : ι → (m₁ → F)} (hv : LinearIndependent F v)
    (B : ι → Set (m₂ → F)) {k : ℕ}
    (hB : ∀ i, k ≤ Module.finrank F (Submodule.span F (B i))) :
    Fintype.card ι * k ≤
      Module.finrank F
        (Submodule.span F
          {z : m₁ × m₂ → F | ∃ i, ∃ y ∈ B i, z = fun ij ↦ v i ij.1 * y ij.2}) := by
  let e := kroneckerVecEquiv F m₁ m₂
  let S : Submodule F ((m₁ → F) ⊗[F] (m₂ → F)) :=
    Submodule.span F {z | ∃ i, ∃ y ∈ B i, z = v i ⊗ₜ[F] y}
  have himg :
      S.map e.toLinearMap =
        Submodule.span F
          {z : m₁ × m₂ → F | ∃ i, ∃ y ∈ B i, z = fun ij ↦ v i ij.1 * y ij.2} := by
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨w, ⟨i, y, hy, rfl⟩, rfl⟩
      exact ⟨i, y, hy, by simp [e]⟩
    · rintro ⟨i, y, hy, rfl⟩
      exact ⟨v i ⊗ₜ[F] y, ⟨i, y, hy, rfl⟩, by simp [e]⟩
  calc
    Fintype.card ι * k ≤ Module.finrank F S := finrank_span_tmul_ge hv B hB
    _ = Module.finrank F (S.map e.toLinearMap) := (e.finrank_map_eq S).symm
    _ = Module.finrank F
          (Submodule.span F
            {z : m₁ × m₂ → F | ∃ i, ∃ y ∈ B i, z = fun ij ↦ v i ij.1 * y ij.2}) := by
        rw [himg]

/-! ### Crank of a family or finite set of matrices -/

/-- The `crank` of a family of matrices sharing a column index type `col` is the dimension of the
subspace spanned by all rows of all matrices in the family. -/
noncomputable def crank {ι m col F : Type*} [Field F] (A : ι → Matrix m col F) : ℕ :=
  Module.finrank F (Submodule.span F {r : col → F | ∃ i j, r = (A i).row j})

/-- Definitional unfolding of `crank`. -/
theorem crank_def {ι m col F : Type*} [Field F] (A : ι → Matrix m col F) :
    crank A =
      Module.finrank F (Submodule.span F {r : col → F | ∃ i j, r = (A i).row j}) := by
  rfl

/-- Expresses `crank A` as the `finrank` of the span of `Set.range` of the concatenated rows. -/
theorem crank_eq_finrank_span_range {ι m col F : Type*} [Field F]
    (A : ι → Matrix m col F) :
    crank A =
      Module.finrank F (Submodule.span F (Set.range fun p : ι × m ↦ (A p.1).row p.2)) := by
  rw [crank_def]
  have hset :
      {r : col → F | ∃ i j, r = (A i).row j} =
        Set.range fun p : ι × m ↦ (A p.1).row p.2 := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    exact ⟨fun ⟨i, j, h⟩ ↦ ⟨i, j, h.symm⟩, fun ⟨i, j, h⟩ ↦ ⟨i, j, h.symm⟩⟩
  rw [hset]

private theorem rank_eq_finrank_span_row_of_fintype_col
    {m col F : Type*} [Field F] [Fintype col] (M : Matrix m col F) :
    M.rank = Module.finrank F (Submodule.span F (Set.range M.row)) := by
  let S : Submodule F (col → F) := Submodule.span F (Set.range M.row)
  obtain ⟨t, ht_sub, _, ht_span, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn F (Set.range M.row)
  have hrow : ∀ r ∈ t, ∃ i : m, M.row i = r := fun r hr ↦ by
    obtain ⟨i, hi⟩ := ht_sub hr
    exact ⟨i, hi⟩
  choose idx hidx using hrow
  let B : Matrix {r : col → F // r ∈ t} col F := M.submatrix (fun r ↦ idx r.1 r.2) id
  have hBspan : Submodule.span F (Set.range B.row) = S := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨idx r.1 r.2, rfl⟩
    · dsimp only [S]
      rw [← ht_span]
      refine Submodule.span_le.mpr ?_
      intro r hr
      exact Submodule.subset_span ⟨⟨r, hr⟩, by ext c; exact congr_fun (hidx r hr) c⟩
  have hker : LinearMap.ker M.mulVecLin = LinearMap.ker B.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    let evalDot : (col → F) →ₗ[F] F :=
      { toFun := fun r ↦ r ⬝ᵥ x
        map_add' := fun r₁ r₂ ↦ add_dotProduct r₁ r₂ x
        map_smul' := fun a r ↦ smul_dotProduct a r x }
    have hM_eq : M.mulVec x = 0 ↔ S ≤ LinearMap.ker evalDot := by
      rw [funext_iff]
      simp only [Matrix.mulVec, Pi.zero_apply]
      constructor
      · intro hx
        dsimp only [S]
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hx i
      · intro hx i
        exact hx (Submodule.subset_span ⟨i, rfl⟩)
    have hB_eq : B.mulVec x = 0 ↔ S ≤ LinearMap.ker evalDot := by
      rw [funext_iff]
      simp only [Matrix.mulVec, Pi.zero_apply]
      constructor
      · intro hx
        rw [← hBspan, Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        exact hx r
      · intro hx r
        have hrS : B.row r ∈ S := by
          rw [← hBspan]
          exact Submodule.subset_span ⟨r, rfl⟩
        exact hx hrS
    exact hM_eq.trans hB_eq.symm
  have hM_rn := M.mulVecLin.finrank_range_add_finrank_ker
  have hB_rn := B.mulVecLin.finrank_range_add_finrank_ker
  rw [← hker] at hB_rn
  have hrank : M.rank = B.rank := by
    change Module.finrank F (LinearMap.range M.mulVecLin) =
      Module.finrank F (LinearMap.range B.mulVecLin)
    omega
  rw [hrank, Matrix.rank_eq_finrank_span_row B, hBspan]

/-- The `crank` of a matrix family equals the matrix rank of the vertical concatenation of all
matrices in the family. -/
theorem crank_eq_rank_concat {ι m col F : Type*} [Field F] [Fintype col]
    (A : ι → Matrix m col F) :
    crank A = (Matrix.of fun (p : ι × m) (c : col) ↦ A p.1 p.2 c).rank := by
  let M : Matrix (ι × m) col F := Matrix.of fun (p : ι × m) (c : col) ↦ A p.1 p.2 c
  rw [crank_eq_finrank_span_range, rank_eq_finrank_span_row_of_fintype_col M]
  have hrange :
      (Set.range fun p : ι × m ↦ (A p.1).row p.2) = Set.range M.row := by
    ext r
    simp only [Set.mem_range]
    rfl
  rw [hrange]

/-- The `crank` of any matrix family is at most the dimension of the common row space
`col → F`. -/
theorem crank_le_finrank {ι m col F : Type*} [Field F] [Finite col]
    (A : ι → Matrix m col F) :
    crank A ≤ Module.finrank F (col → F) := by
  rw [crank_def]
  exact Submodule.finrank_le _

/-- The `crank` of any matrix family is at most the number of columns. -/
theorem crank_le_card_col {ι m col F : Type*} [Field F] [Fintype col]
    (A : ι → Matrix m col F) :
    crank A ≤ Fintype.card col :=
  (crank_le_finrank A).trans_eq (Module.finrank_pi F)

/-- Reindexing a matrix family along a map cannot increase `crank`. -/
theorem crank_comp_le {ι ι' m col F : Type*} [Field F] [Finite col]
    (A : ι → Matrix m col F) (f : ι' → ι) :
    crank (A ∘ f) ≤ crank A := by
  rw [crank_def, crank_def]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro r ⟨i', j, rfl⟩
  exact ⟨f i', j, rfl⟩

/-- Reindexing a matrix family along a surjective map preserves `crank`. -/
theorem crank_comp_of_surjective {ι ι' m col F : Type*} [Field F]
    (A : ι → Matrix m col F) {f : ι' → ι} (hf : Function.Surjective f) :
    crank (A ∘ f) = crank A := by
  rw [crank_def, crank_def]
  have hset :
      {r : col → F | ∃ i' j, r = (A (f i')).row j} =
        {r : col → F | ∃ i j, r = (A i).row j} := by
    ext r
    constructor
    · rintro ⟨i', j, rfl⟩
      exact ⟨f i', j, rfl⟩
    · rintro ⟨i, j, rfl⟩
      obtain ⟨i', rfl⟩ := hf i
      exact ⟨i', j, rfl⟩
  exact congrArg (fun s ↦ Module.finrank F (Submodule.span F s)) hset

/-- Monotonicity of `crank` when every matrix in `A` appears in `B`. -/
theorem crank_mono {ι ι' m col F : Type*} [Field F] [Finite col]
    {A : ι → Matrix m col F} {B : ι' → Matrix m col F}
    (h : ∀ i, ∃ j, B j = A i) :
    crank A ≤ crank B := by
  rw [crank_def, crank_def]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro r ⟨i, j, rfl⟩
  obtain ⟨i', hi'⟩ := h i
  exact ⟨i', j, by rw [hi']⟩

/-- The `crank` of a singleton matrix family equals the matrix rank of that matrix. -/
theorem crank_single {m col F : Type*} [Field F] [Fintype col] (A : Matrix m col F) :
    crank (fun _ : Unit ↦ A) = A.rank := by
  rw [crank_eq_finrank_span_range, rank_eq_finrank_span_row_of_fintype_col A]
  have hset :
      (Set.range fun p : Unit × m ↦ A.row p.2) = Set.range A.row := by
    ext r
    simp
  rw [hset]

/-- The `crank` of a finite set of matrices sharing a column index type `col`. -/
noncomputable def crankSet {m col F : Type*} [Field F]
    (T : Finset (Matrix m col F)) : ℕ :=
  crank (Subtype.val : T → Matrix m col F)

/-- Definitional unfolding of `crankSet`. -/
theorem crankSet_def {m col F : Type*} [Field F] (T : Finset (Matrix m col F)) :
    crankSet T = crank (Subtype.val : T → Matrix m col F) := by
  rfl

/-- Inclusion of finite sets of matrices preserves the `crankSet` ordering. -/
theorem crankSet_mono {m col F : Type*} [Field F] [Finite col]
    {T₁ T₂ : Finset (Matrix m col F)} (h : T₁ ⊆ T₂) :
    crankSet T₁ ≤ crankSet T₂ := by
  refine crank_mono ?_
  rintro ⟨M, hM⟩
  exact ⟨⟨M, h hM⟩, rfl⟩

/-- The `crank` of an indexed family equals `crankSet` of its image finset. -/
theorem crankSet_image {ι m col F : Type*} [Field F] [Fintype ι]
    [DecidableEq (Matrix m col F)] (A : ι → Matrix m col F) :
    crank A = crankSet (Finset.univ.image A) := by
  rw [crankSet_def, crank_def, crank_def]
  have hset :
      {r : col → F | ∃ i j, r = (A i).row j} =
        {r : col → F | ∃ M : ↥(Finset.univ.image A), ∃ j, r = M.1.row j} := by
    ext r
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨⟨A i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, j, rfl⟩
    · rintro ⟨⟨M, hM⟩, j, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hM
      exact ⟨i, j, rfl⟩
  rw [hset]

/-! ### Crank bounds under multiplication and Kronecker products -/

/-- Multiplying every matrix in a family on the right by a fixed matrix `H` does not increase
`crank`. -/
theorem crank_mul_le
    {ι m b c F : Type*} [Field F] [Fintype b]
    (A : ι → Matrix m b F) (H : Matrix b c F) :
    crank (fun i ↦ A i * H) ≤ crank A := by
  rw [crank_def, crank_def]
  let T : (b → F) →ₗ[F] (c → F) := H.vecMulLinear
  let S : Submodule F (b → F) := Submodule.span F {r : b → F | ∃ i j, r = (A i).row j}
  have himg :
      Submodule.span F {r : c → F | ∃ i j, r = (A i * H).row j} = S.map T := by
    rw [Submodule.map_span]
    congr 1
    ext r
    constructor
    · rintro ⟨i, j, rfl⟩
      refine ⟨(A i).row j, ⟨i, j, rfl⟩, ?_⟩
      ext k
      simp [T, Matrix.vecMul, Matrix.mul_apply, dotProduct, Matrix.row_apply]
    · rintro ⟨w, ⟨i, j, rfl⟩, rfl⟩
      refine ⟨i, j, ?_⟩
      ext k
      simp [T, Matrix.vecMul, Matrix.mul_apply, dotProduct, Matrix.row_apply]
  rw [himg]
  exact Submodule.finrank_map_le T S

/-- Tensor-product lower bound for `crank`: if `crank A ≥ r₁` and `crank (B i) ≥ r₂` for all
`i : ι`, then `crank (fun ik ↦ A ik.1 ⊗ₖ B ik.1 ik.2) ≥ r₁ * r₂`. -/
theorem crank_kronecker_ge
    {ι κ m₁ m₂ c₁ c₂ F : Type*} [Field F] [Finite c₁] [Finite c₂]
    {A : ι → Matrix m₁ c₁ F} {B : ι → κ → Matrix m₂ c₂ F} {r₁ r₂ : ℕ}
    (hr₁ : r₁ ≤ crank A) (hr₂ : ∀ i, r₂ ≤ crank (B i)) :
    r₁ * r₂ ≤ crank (fun ik : ι × κ ↦ A ik.1 ⊗ₖ B ik.1 ik.2) := by
  let S_A : Set (c₁ → F) := {r | ∃ i j, r = (A i).row j}
  have hr₁' : r₁ ≤ Module.finrank F (Submodule.span F S_A) := hr₁
  obtain ⟨f, hfmem, _, hfli⟩ := Submodule.exists_fun_fin_finrank_span_eq F S_A
  let v : Fin r₁ → (c₁ → F) := fun t ↦ f (Fin.castLE hr₁' t)
  have hvli : LinearIndependent F v := hfli.comp _ (Fin.castLE_injective hr₁')
  have hvmem : ∀ t : Fin r₁, ∃ i j, v t = (A i).row j := fun t ↦ hfmem _
  choose idx_i idx_j hidx using hvmem
  let B_set : Fin r₁ → Set (c₂ → F) := fun t ↦ {r | ∃ k l, r = (B (idx_i t) k).row l}
  have hB : ∀ t : Fin r₁, r₂ ≤ Module.finrank F (Submodule.span F (B_set t)) :=
    fun t ↦ hr₂ (idx_i t)
  have htensor := finrank_span_kroneckerVec_ge hvli B_set hB
  simp only [Fintype.card_fin] at htensor
  refine htensor.trans ?_
  rw [crank_def]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro z ⟨t, y, ⟨k, l, rfl⟩, rfl⟩
  refine ⟨(idx_i t, k), (idx_j t, l), ?_⟩
  ext ⟨p, q⟩
  have hvp : v t p = A (idx_i t) (idx_j t) p :=
    congr_fun (hidx t) p
  simp [hvp, Matrix.row_apply]

end

end Papers.arxiv_2011_11225
