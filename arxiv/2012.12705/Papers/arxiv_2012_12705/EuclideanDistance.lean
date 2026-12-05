module

public import Papers.arxiv_2012_12705.Determinant
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Euclidean Distance Matrices, Spectral Inertia, and Distance Spectra of Wheel and Helm Graphs

Definition and spectral theory of Euclidean distance matrices (`Matrix.IsEuclideanDistanceMatrix`),
together with the proof (under standard Lean axioms) that the all-pairs shortest-path distance
matrices of wheel graphs
$W_n$ and helm graphs $H_n$ are Euclidean distance matrices for all $n \ge 4$ (both even and odd),
following Goel (2021), *"On distance matrices of helm graphs obtained from wheel graphs with an
even number of vertices"* (`main.tex`).

## Main declarations

* **Euclidean distance matrices (`Matrix`)**:
  `Matrix.IsEuclideanDistanceMatrix`, `Matrix.isEuclideanDistanceMatrix_def`,
  `Matrix.isEuclideanDistanceMatrix_iff`, `Matrix.IsEuclideanDistanceMatrix.isSymm`,
  `Matrix.IsEuclideanDistanceMatrix.isHermitian`, `Matrix.IsEuclideanDistanceMatrix.apply_nonneg`,
  `Matrix.IsEuclideanDistanceMatrix.diag_eq_zero`,
  `Matrix.IsEuclideanDistanceMatrix.trace_eq_zero`,
  `Matrix.IsEuclideanDistanceMatrix.dotProduct_mulVec_nonpos`,
  `Matrix.isEuclideanDistanceMatrix_zero`, `Matrix.IsEuclideanDistanceMatrix.submatrix`,
  `Matrix.isEuclideanDistanceMatrix_submatrix_equiv`, `Matrix.IsEuclideanDistanceMatrix.reindex`,
  `Matrix.isEuclideanDistanceMatrix_reindex_iff`.
* **Spectral inertia of Euclidean distance matrices (`Matrix`)**:
  `Matrix.IsEuclideanDistanceMatrix.eigenvalues₀_nonpos_of_one_le`,
  `Matrix.card_pos_eigenvalues₀_zero_fin_two`,
  `Matrix.not_forall_isEuclideanDistanceMatrix_card_pos_eigenvalues₀_eq_one`,
  `Matrix.IsEuclideanDistanceMatrix.two_le_card_of_ne_zero`,
  `Matrix.IsEuclideanDistanceMatrix.eigenvalues₀_zero_pos`,
  `Matrix.IsEuclideanDistanceMatrix.card_pos_eigenvalues₀_eq_one`,
  `Matrix.ne_zero_of_isUnit`,
  `Matrix.IsEuclideanDistanceMatrix.two_le_card_of_isUnit`,
  `Matrix.IsEuclideanDistanceMatrix.eigenvalues₀_zero_pos_of_isUnit`,
  `Matrix.IsEuclideanDistanceMatrix.eigenvalues₀_neg_of_isUnit`,
  `Matrix.IsEuclideanDistanceMatrix.card_neg_eigenvalues₀_eq_of_isUnit`.
* **Euclidean distance property and eigenvalue signs for wheel and helm graphs (`SimpleGraph`)**:
  `SimpleGraph.dotProduct_two_smul_one_add_helmChordCirculant_one_mulVec`,
  `SimpleGraph.dotProduct_two_smul_one_add_helmChordCirculant_one_mulVec_nonneg`,
  `SimpleGraph.posSemidef_two_smul_one_add_helmChordCirculant_one`,
  `SimpleGraph.dotProduct_distanceMatrix_helmGraphBlock_mulVec_of_one_dotProduct_eq_zero`,
  `SimpleGraph.isEuclideanDistanceMatrix_distanceMatrix_helmGraphBlock`,
  `SimpleGraph.isEuclideanDistanceMatrix_distanceMatrix_helmGraph`,
  `SimpleGraph.isEuclideanDistanceMatrix_distanceMatrix_wheelGraphBlock`,
  `SimpleGraph.isEuclideanDistanceMatrix_distanceMatrix_wheelGraphFin`,
  `SimpleGraph.distanceMatrix_helmGraph_ne_zero`,
  `SimpleGraph.distanceMatrix_helmGraph_eigenvalues₀_zero_pos`,
  `SimpleGraph.distanceMatrix_helmGraph_eigenvalues₀_nonpos`,
  `SimpleGraph.card_pos_eigenvalues₀_distanceMatrix_helmGraph`,
  `SimpleGraph.distanceMatrix_helmGraph_eigenvalues₀_neg`,
  `SimpleGraph.card_neg_eigenvalues₀_distanceMatrix_helmGraph`.

## Source correspondence

Anchored to `main.tex`:

* Section 2, Preliminary `(P11)` (lines 214--215) and Section 3.3 (line 827, inertia of invertible
  Euclidean distance matrices):
  `IsEuclideanDistanceMatrix`, `IsEuclideanDistanceMatrix.submatrix`,
  `IsEuclideanDistanceMatrix.eigenvalues₀_nonpos_of_one_le`,
  `IsEuclideanDistanceMatrix.eigenvalues₀_zero_pos`,
  `IsEuclideanDistanceMatrix.card_pos_eigenvalues₀_eq_one`,
  `IsEuclideanDistanceMatrix.eigenvalues₀_neg_of_isUnit`,
  `IsEuclideanDistanceMatrix.card_neg_eigenvalues₀_eq_of_isUnit`.
* Section 1 (line 154) and Section 3.3 (lines 795 and 827--829, citing Jaklič--Modic Theorem 14 for
  helm graphs and deducing the eigenvalue sign pattern $\mu_1 > 0 > \mu_2 \ge \cdots \ge \mu_m$):
  `dotProduct_two_smul_one_add_helmChordCirculant_one_mulVec`,
  `dotProduct_distanceMatrix_helmGraphBlock_mulVec_of_one_dotProduct_eq_zero`,
  `isEuclideanDistanceMatrix_distanceMatrix_helmGraphBlock`,
  `isEuclideanDistanceMatrix_distanceMatrix_helmGraph`,
  `isEuclideanDistanceMatrix_distanceMatrix_wheelGraphBlock`,
  `isEuclideanDistanceMatrix_distanceMatrix_wheelGraphFin`,
  `distanceMatrix_helmGraph_eigenvalues₀_zero_pos`,
  `card_pos_eigenvalues₀_distanceMatrix_helmGraph`,
  `distanceMatrix_helmGraph_eigenvalues₀_neg`,
  `card_neg_eigenvalues₀_distanceMatrix_helmGraph`.

## Formalization notes

* In `main.tex` line 214, compiled preliminary item `(P11)` defines an $n \times n$ nonnegative
  symmetric matrix $A$ with zero diagonal and $x' A x \le 0$ on $\{\mathbf{1}\}^\perp$ as a
  Euclidean distance matrix, and asserts unqualifiedly that *"A Euclidean distance matrix has
  exactly one positive eigenvalue."* The zero matrix $A = 0$ (for instance on `Fin 2`,
  corresponding to a single repeated point in Euclidean space) satisfies every clause of the
  definition yet has all eigenvalues equal to $0$, hence $0 \ne 1$ positive eigenvalues. We
  formalize this counterexample in `card_pos_eigenvalues₀_zero_fin_two` and the negated
  unqualified claim in `not_forall_isEuclideanDistanceMatrix_card_pos_eigenvalues₀_eq_one`,
  while proving unconditional nonpositivity from index `1` onward
  (`IsEuclideanDistanceMatrix.eigenvalues₀_nonpos_of_one_le`) and the sharp repaired
  one-positive-eigenvalue theorem under `A ≠ 0`
  (`IsEuclideanDistanceMatrix.eigenvalues₀_zero_pos` and
  `IsEuclideanDistanceMatrix.card_pos_eigenvalues₀_eq_one`). In the paper's downstream
  application on line 827, $D$ is invertible on a nonempty vertex set, which implies $D \ne 0$
  (`ne_zero_of_isUnit`).
-/

@[expose] public section

open Matrix SimpleGraph
open Module (finrank)
open scoped InnerProductSpace Matrix

namespace Papers.«arxiv_2012_12705»

/-! ### 1. Definition and Basic API of Euclidean Distance Matrices -/

/-- A real square matrix `A` on a finite index type `ι` is a *Euclidean distance matrix* if it is
symmetric, entrywise nonnegative, has zero diagonal, and satisfies `x ⬝ᵥ (A *ᵥ x) ≤ 0` for every
vector `x : ι → ℝ` orthogonal to the all-ones vector (`1 ⬝ᵥ x = 0`). -/
def IsEuclideanDistanceMatrix {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) ∧
    ∀ x : ι → ℝ, (1 : ι → ℝ) ⬝ᵥ x = 0 → x ⬝ᵥ (A *ᵥ x) ≤ 0

/-- Definitional unfolding of `IsEuclideanDistanceMatrix`. -/
theorem isEuclideanDistanceMatrix_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsEuclideanDistanceMatrix A =
      (A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) ∧
        ∀ x : ι → ℝ, (1 : ι → ℝ) ⬝ᵥ x = 0 → x ⬝ᵥ (A *ᵥ x) ≤ 0) := rfl

/-- Characterization of `IsEuclideanDistanceMatrix` in terms of symmetry, entrywise
nonnegativity, zero diagonal, and nonpositivity on `{x | 1 ⬝ᵥ x = 0}`. -/
@[grind =]
theorem isEuclideanDistanceMatrix_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} :
    IsEuclideanDistanceMatrix A ↔
      A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) ∧
        ∀ x : ι → ℝ, (1 : ι → ℝ) ⬝ᵥ x = 0 → x ⬝ᵥ (A *ᵥ x) ≤ 0 := Iff.rfl

/-- Every Euclidean distance matrix is symmetric. -/
theorem IsEuclideanDistanceMatrix.isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) : A.IsSymm := hA.1

/-- Every Euclidean distance matrix is Hermitian over `ℝ`. -/
theorem IsEuclideanDistanceMatrix.isHermitian {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact hA.isSymm

/-- Every entry of a Euclidean distance matrix is nonnegative. -/
theorem IsEuclideanDistanceMatrix.apply_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) (i j : ι) : 0 ≤ A i j := hA.2.1 i j

/-- Every diagonal entry of a Euclidean distance matrix is `0`. -/
theorem IsEuclideanDistanceMatrix.diag_eq_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) (i : ι) : A i i = 0 := hA.2.2.1 i

/-- The trace of any Euclidean distance matrix is `0`. -/
theorem IsEuclideanDistanceMatrix.trace_eq_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) : A.trace = 0 :=
  Finset.sum_eq_zero fun i _ ↦ hA.diag_eq_zero i

/-- A Euclidean distance matrix has nonpositive quadratic form on `{x : ι → ℝ | 1 ⬝ᵥ x = 0}`. -/
theorem IsEuclideanDistanceMatrix.dotProduct_mulVec_nonpos {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : IsEuclideanDistanceMatrix A) {x : ι → ℝ}
    (hx : (1 : ι → ℝ) ⬝ᵥ x = 0) : x ⬝ᵥ (A *ᵥ x) ≤ 0 := hA.2.2.2 x hx

/-- The zero matrix on any finite index type is a Euclidean distance matrix. -/
@[simp]
theorem isEuclideanDistanceMatrix_zero {ι : Type*} [Fintype ι] :
    IsEuclideanDistanceMatrix (0 : Matrix ι ι ℝ) :=
  ⟨isSymm_zero, fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun _ _ ↦ by simp⟩

private theorem dotProduct_extend_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ ↪ ι) (h : ι → ℝ) (x : κ → ℝ) :
    h ⬝ᵥ Function.extend f x 0 = (h ∘ f) ⬝ᵥ x := by
  classical
  have hsub :
      (∑ i : ι, h i * Function.extend f x 0 i) =
        ∑ i ∈ Finset.univ.map f, h i * Function.extend f x 0 i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hnot : ¬ ∃ k : κ, f k = i := by simpa [Finset.mem_map] using hi
    rw [Function.extend_apply' x (0 : ι → ℝ) i hnot, Pi.zero_apply, mul_zero]
  rw [dotProduct, hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [f.injective.extend_apply, Function.comp_apply]

/-- Principal submatrices of a Euclidean distance matrix along any embedding `f : κ ↪ ι` are
Euclidean distance matrices. -/
theorem IsEuclideanDistanceMatrix.submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : IsEuclideanDistanceMatrix A) (f : κ ↪ ι) :
    IsEuclideanDistanceMatrix (A.submatrix f f) := by
  refine ⟨hA.isSymm.submatrix f, fun i j ↦ hA.apply_nonneg (f i) (f j),
    fun i ↦ hA.diag_eq_zero (f i), fun x hx ↦ ?_⟩
  let y : ι → ℝ := Function.extend f x 0
  have hy_one : (1 : ι → ℝ) ⬝ᵥ y = 0 := by
    rw [dotProduct_extend_zero]
    exact hx
  have hmul : ∀ k : κ, (A *ᵥ y) (f k) = ((A.submatrix f f) *ᵥ x) k :=
    fun k ↦ dotProduct_extend_zero f (A (f k)) x
  have hquad : x ⬝ᵥ ((A.submatrix f f) *ᵥ x) = y ⬝ᵥ (A *ᵥ y) := by
    calc x ⬝ᵥ ((A.submatrix f f) *ᵥ x)
        = ((A.submatrix f f) *ᵥ x) ⬝ᵥ x := dotProduct_comm _ _
      _ = ((A *ᵥ y) ∘ f) ⬝ᵥ x := by
          congr 1
          ext k
          exact (hmul k).symm
      _ = (A *ᵥ y) ⬝ᵥ y := (dotProduct_extend_zero f (A *ᵥ y) x).symm
      _ = y ⬝ᵥ (A *ᵥ y) := dotProduct_comm _ _
  rw [hquad]
  exact hA.dotProduct_mulVec_nonpos hy_one

/-- Reindexing by an equivalence `e : κ ≃ ι` via `submatrix` preserves
`IsEuclideanDistanceMatrix`. -/
@[simp]
theorem isEuclideanDistanceMatrix_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (e : κ ≃ ι) :
    IsEuclideanDistanceMatrix (A.submatrix e e) ↔ IsEuclideanDistanceMatrix A :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.toEmbedding, fun h ↦ h.submatrix e.toEmbedding⟩

/-- Reindexing a Euclidean distance matrix along an equivalence `e : ι ≃ κ` yields a Euclidean
distance matrix. -/
theorem IsEuclideanDistanceMatrix.reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : IsEuclideanDistanceMatrix A) (e : ι ≃ κ) :
    IsEuclideanDistanceMatrix (A.reindex e e) :=
  hA.submatrix e.symm.toEmbedding

/-- A square matrix reindexed by an equivalence `e : ι ≃ κ` is a Euclidean distance matrix if and
only if the original matrix is. -/
theorem isEuclideanDistanceMatrix_reindex_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (e : ι ≃ κ) :
    IsEuclideanDistanceMatrix (A.reindex e e) ↔ IsEuclideanDistanceMatrix A := by
  simp

/-! ### 2. Spectral Theory and Inertia of Euclidean Distance Matrices -/

private theorem sum_eigenvalues₀_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∑ k : Fin (Fintype.card ι), hA.eigenvalues₀ k = A.trace := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have he : ∀ k, hA.eigenvalues₀ k = hA.eigenvalues (e k) :=
    fun k ↦ (hA.eigenvalues_apply_equivOfCardEq k).symm
  simp_rw [he]
  rw [e.sum_comp, hA.trace_eq_sum_eigenvalues]
  simp

private theorem prod_eigenvalues₀_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∏ k : Fin (Fintype.card ι), hA.eigenvalues₀ k = A.det := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have he : ∀ k, hA.eigenvalues₀ k = hA.eigenvalues (e k) :=
    fun k ↦ (hA.eigenvalues_apply_equivOfCardEq k).symm
  simp_rw [he]
  rw [e.prod_comp, hA.det_eq_prod_eigenvalues]
  simp

private theorem eigenvalues₀_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ = 0 ↔ A = 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [← hA.eigenvalues_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [hA.eigenvalues_apply_equivOfCardEq, h, Pi.zero_apply, Pi.zero_apply]
  · ext k
    rw [← hA.eigenvalues_apply_equivOfCardEq, h, Pi.zero_apply, Pi.zero_apply]

/-- For every Euclidean distance matrix `A`, all decreasingly sorted eigenvalues from index `1`
onward are nonpositive. -/
theorem IsEuclideanDistanceMatrix.eigenvalues₀_nonpos_of_one_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) (k : Fin (Fintype.card ι)) (hk : 1 ≤ k.val) :
    hA.isHermitian.eigenvalues₀ k ≤ 0 := by
  have hcard : 2 ≤ Fintype.card ι := by omega
  let k₁ : Fin (Fintype.card ι) := ⟨1, hcard⟩
  refine (hA.isHermitian.eigenvalues₀_antitone (a := k₁) (b := k) (Fin.le_def.mpr hk)).trans ?_
  have hn : finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  have hT : (toEuclideanLin A).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  obtain ⟨V, hVdim, hVlow⟩ := hT.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k₁
  let oneE : EuclideanSpace ℝ ι := WithLp.toLp 2 (1 : ι → ℝ)
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hone_ne : oneE ≠ 0 := by
    obtain ⟨i₀⟩ := hne_ι
    intro h0
    have hi₀ : oneE.ofLp i₀ = 0 := congrFun (congrArg WithLp.ofLp h0) i₀
    exact one_ne_zero hi₀
  have hspan_dim : finrank ℝ (ℝ ∙ oneE) = 1 := finrank_span_singleton hone_ne
  have hW_add : finrank ℝ (ℝ ∙ oneE) + finrank ℝ (ℝ ∙ oneE)ᗮ = finrank ℝ (EuclideanSpace ℝ ι) :=
    (ℝ ∙ oneE).finrank_add_finrank_orthogonal
  have hk₁ : (k₁ : ℕ) = 1 := rfl
  have hinf : V ⊓ (ℝ ∙ oneE)ᗮ ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt (by omega)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hvV, hvW⟩ := Submodule.mem_inf.mp hv
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let u : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
  have huV : u ∈ V := V.smul_mem _ hvV
  have huW : u ∈ (ℝ ∙ oneE)ᗮ := (ℝ ∙ oneE)ᗮ.smul_mem _ hvW
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm]
  have hu_orth : (1 : ι → ℝ) ⬝ᵥ u.ofLp = 0 := by
    have hinner : ⟪oneE, u⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self oneE) huW
    rw [PiLp.inner_apply] at hinner
    simpa only [oneE, RCLike.inner_apply, conj_trivial, dotProduct, Pi.one_apply,
      mul_comm] using hinner
  have hquad : RCLike.re ⟪toEuclideanLin A u, u⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    simp only [RCLike.re_to_real, toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]
  have hle := hVlow u huV hu_norm
  rw [hquad] at hle
  exact hle.trans (hA.dotProduct_mulVec_nonpos hu_orth)

/-- On `Fin 2`, the zero Euclidean distance matrix has `0` positive eigenvalues. -/
theorem card_pos_eigenvalues₀_zero_fin_two :
    Fintype.card {k : Fin (Fintype.card (Fin 2)) //
      0 < (isEuclideanDistanceMatrix_zero (ι := Fin 2)).isHermitian.eigenvalues₀ k} = 0 := by
  have h0 : (isEuclideanDistanceMatrix_zero (ι := Fin 2)).isHermitian.eigenvalues₀ = 0 :=
    (eigenvalues₀_eq_zero_iff _).mpr rfl
  refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨k, hk⟩ ↦ ?_⟩
  rw [h0, Pi.zero_apply] at hk
  exact lt_irrefl 0 hk

/-- Disproof of the unqualified claim that every Euclidean distance matrix on `Fin 2` has
exactly one positive eigenvalue (`A = 0` is a Euclidean distance matrix with zero positive
eigenvalues). -/
theorem not_forall_isEuclideanDistanceMatrix_card_pos_eigenvalues₀_eq_one :
    ¬ ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsEuclideanDistanceMatrix A),
      Fintype.card {k : Fin (Fintype.card (Fin 2)) //
        0 < hA.isHermitian.eigenvalues₀ k} = 1 := by
  intro h
  have h0 := h 0 isEuclideanDistanceMatrix_zero
  rw [card_pos_eigenvalues₀_zero_fin_two] at h0
  exact zero_ne_one h0

/-- Any nonzero Euclidean distance matrix has index type of cardinality at least `2`. -/
theorem IsEuclideanDistanceMatrix.two_le_card_of_ne_zero
    {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) (hne : A ≠ 0) :
    2 ≤ Fintype.card ι := by
  by_contra hlt
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  refine hne ?_
  ext i j
  rw [Matrix.zero_apply, Subsingleton.elim j i, hA.diag_eq_zero i]

/-- The largest eigenvalue `eigenvalues₀ 0` of any nonzero Euclidean distance matrix is strictly
positive. -/
theorem IsEuclideanDistanceMatrix.eigenvalues₀_zero_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) (hne : A ≠ 0) :
    0 < hA.isHermitian.eigenvalues₀ ⟨0, by have := hA.two_le_card_of_ne_zero hne; omega⟩ := by
  by_contra! hnonpos
  have hall_nonpos : ∀ k : Fin (Fintype.card ι), hA.isHermitian.eigenvalues₀ k ≤ 0 := fun k ↦
    (hA.isHermitian.eigenvalues₀_antitone
      (a := ⟨0, by have := hA.two_le_card_of_ne_zero hne; omega⟩) (b := k)
      (Fin.le_def.mpr (Nat.zero_le k.val))).trans hnonpos
  have hsum_neg : ∑ k : Fin (Fintype.card ι), (-hA.isHermitian.eigenvalues₀ k) = 0 := by
    rw [Finset.sum_neg_distrib, sum_eigenvalues₀_eq_trace, hA.trace_eq_zero, neg_zero]
  have hall_zero : hA.isHermitian.eigenvalues₀ = 0 := by
    ext k
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      neg_nonneg.mpr (hall_nonpos j)).mp hsum_neg k (Finset.mem_univ k)
    rw [Pi.zero_apply]
    exact neg_eq_zero.mp hk0
  exact hne ((eigenvalues₀_eq_zero_iff hA.isHermitian).mp hall_zero)

/-- Every nonzero Euclidean distance matrix has exactly one strictly positive eigenvalue, counted
with multiplicity. -/
theorem IsEuclideanDistanceMatrix.card_pos_eigenvalues₀_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) (hne : A ≠ 0) :
    Fintype.card {k : Fin (Fintype.card ι) // 0 < hA.isHermitian.eigenvalues₀ k} = 1 := by
  let k₀ : Fin (Fintype.card ι) := ⟨0, by have := hA.two_le_card_of_ne_zero hne; omega⟩
  have hfilter :
      Finset.univ.filter (fun k : Fin (Fintype.card ι) ↦ 0 < hA.isHermitian.eigenvalues₀ k) =
        {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ hA.eigenvalues₀_zero_pos hne⟩
    by_contra hne_k
    have hk1 : 1 ≤ k.val := by
      have hval : k.val ≠ 0 := fun hv ↦ hne_k (Fin.ext hv)
      omega
    exact not_lt_of_ge (hA.eigenvalues₀_nonpos_of_one_le k hk1) hk
  rw [Fintype.card_subtype, hfilter, Finset.card_singleton]

/-- On a nonempty finite index type, every invertible real square matrix is nonzero. -/
theorem ne_zero_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hunit : IsUnit A) :
    A ≠ 0 := by
  rintro rfl
  have hdet : IsUnit (0 : Matrix ι ι ℝ).det := (isUnit_iff_isUnit_det _).mp hunit
  rw [det_zero] at hdet
  exact not_isUnit_zero hdet

/-- On a nonempty finite index type, every invertible Euclidean distance matrix has index
cardinality at least `2`. -/
theorem IsEuclideanDistanceMatrix.two_le_card_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) (hunit : IsUnit A) :
    2 ≤ Fintype.card ι :=
  hA.two_le_card_of_ne_zero (ne_zero_of_isUnit hunit)

/-- On a nonempty finite index type, the largest eigenvalue `eigenvalues₀ 0` of an invertible
Euclidean distance matrix is strictly positive. -/
theorem IsEuclideanDistanceMatrix.eigenvalues₀_zero_pos_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) (hunit : IsUnit A) :
    0 < hA.isHermitian.eigenvalues₀ ⟨0, by have := hA.two_le_card_of_isUnit hunit; omega⟩ :=
  hA.eigenvalues₀_zero_pos (ne_zero_of_isUnit hunit)

/-- For an invertible Euclidean distance matrix, every sorted eigenvalue from index `1` onward is
strictly negative. -/
theorem IsEuclideanDistanceMatrix.eigenvalues₀_neg_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) (hunit : IsUnit A)
    (k : Fin (Fintype.card ι)) (hk : 1 ≤ k.val) :
    hA.isHermitian.eigenvalues₀ k < 0 := by
  have hdet_ne : A.det ≠ 0 := ((isUnit_iff_isUnit_det A).mp hunit).ne_zero
  rw [← prod_eigenvalues₀_eq_det hA.isHermitian] at hdet_ne
  have hne_zero : hA.isHermitian.eigenvalues₀ k ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hdet_ne) k (Finset.mem_univ k)
  exact lt_of_le_of_ne (hA.eigenvalues₀_nonpos_of_one_le k hk) hne_zero

/-- On a nonempty finite index type, an invertible Euclidean distance matrix has
`Fintype.card ι - 1` strictly negative eigenvalues, counted with multiplicity. -/
theorem IsEuclideanDistanceMatrix.card_neg_eigenvalues₀_eq_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : IsEuclideanDistanceMatrix A) (hunit : IsUnit A) :
    Fintype.card {k : Fin (Fintype.card ι) // hA.isHermitian.eigenvalues₀ k < 0} =
      Fintype.card ι - 1 := by
  let k₀ : Fin (Fintype.card ι) := ⟨0, by have := hA.two_le_card_of_isUnit hunit; omega⟩
  have hfilter :
      Finset.univ.filter (fun k : Fin (Fintype.card ι) ↦ hA.isHermitian.eigenvalues₀ k < 0) =
        Finset.univ.erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    refine ⟨fun hk h0 ↦ ?_, fun hk ↦ ?_⟩
    · subst h0
      exact not_lt_of_gt (hA.eigenvalues₀_zero_pos_of_isUnit hunit) hk
    · have hk1 : 1 ≤ k.val := by
        have hval : k.val ≠ 0 := fun hv ↦ hk (Fin.ext hv)
        omega
      exact hA.eigenvalues₀_neg_of_isUnit hunit k hk1
  rw [Fintype.card_subtype, hfilter, Finset.card_erase_of_mem (Finset.mem_univ k₀),
    Finset.card_univ, Fintype.card_fin]

/-! ### 3. Euclidean Distance Property and Inertia for Wheel and Helm Graphs -/

private theorem helmChordVec_one_eq_ite_add {m : ℕ} (hm : 3 ≤ m) (x : Fin m) :
    helmChordVec m 1 x =
      (if x = ⟨1, by omega⟩ then (1 : ℝ) else 0) +
        (if x = -(⟨1, by omega⟩ : Fin m) then (1 : ℝ) else 0) := by
  have : NeZero m := ⟨by omega⟩
  set u₁ : Fin m := ⟨1, by omega⟩
  have hu₁_neg_val : (-u₁).val = m - 1 := by
    have hneg : -u₁ = ⟨m - 1, by omega⟩ := by
      symm
      apply eq_neg_of_add_eq_zero_left
      ext
      simp only [u₁, Fin.add_def, Fin.val_zero, show m - 1 + 1 = m by omega, Nat.mod_self]
    rw [hneg]
  have hne : u₁ ≠ -u₁ := by
    intro h
    have hv := congrArg Fin.val h
    change 1 = (-u₁).val at hv
    omega
  rw [helmChordVec_apply]
  by_cases hx1 : x = u₁
  · subst hx1
    simp [u₁, hne]
  · by_cases hx2 : x = -u₁
    · subst hx2
      have hnegv : (-(-u₁)).val = 1 := by rw [neg_neg]
      simp only [hx1, hnegv, or_true, ↓reduceIte, zero_add]
    · have hv1 : x.val ≠ 1 := fun h ↦ hx1 (Fin.ext h)
      have hv2 : (-x).val ≠ 1 := fun h ↦ hx2 (neg_eq_iff_eq_neg.mp (Fin.ext h))
      simp [hx1, hx2, hv1, hv2]

private theorem helmChordCirculant_one_mulVec_apply {m : ℕ} (hm : 3 ≤ m)
    (w : Fin m → ℝ) (i : Fin m) :
    (helmChordCirculant m 1 *ᵥ w) i = w (i + ⟨1, by omega⟩) + w (i - ⟨1, by omega⟩) := by
  have : NeZero m := ⟨by omega⟩
  set u₁ : Fin m := ⟨1, by omega⟩
  rw [helmChordCirculant_def, Matrix.mulVec, dotProduct]
  have hcongr :
      (∑ j : Fin m, Matrix.rowCirculant (helmChordVec m 1) i j * w j) =
        ∑ j : Fin m,
          ((if j = i + u₁ then w j else 0) + (if j = i - u₁ then w j else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.rowCirculant_apply, helmChordVec_one_eq_ite_add hm (j - i)]
    have h1 : (j - i = u₁) ↔ (j = i + u₁) := by
      rw [sub_eq_iff_eq_add, add_comm]
    have h2 : (j - i = -u₁) ↔ (j = i - u₁) := by
      rw [sub_eq_iff_eq_add, sub_eq_add_neg, add_comm]
    dsimp only [u₁] at h1 h2
    simp only [h1, h2]
    split_ifs <;> ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ,
    Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Sum-of-squares identity for the quadratic form of `2 • 1 + helmChordCirculant m 1` when
`3 ≤ m`: for every `w : Fin m → ℝ`,
`w ⬝ᵥ ((2 • 1 + helmChordCirculant m 1) *ᵥ w) = ∑ i, (w i + w (i + 1)) ^ 2`. -/
theorem dotProduct_two_smul_one_add_helmChordCirculant_one_mulVec {m : ℕ} (hm : 3 ≤ m)
    (w : Fin m → ℝ) :
    w ⬝ᵥ (((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + helmChordCirculant m 1) *ᵥ w) =
      ∑ i : Fin m, (w i + w (i + ⟨1, by omega⟩)) ^ 2 := by
  have : NeZero m := ⟨by omega⟩
  set u₁ : Fin m := ⟨1, by omega⟩
  have hmul : ∀ i : Fin m,
      (((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + helmChordCirculant m 1) *ᵥ w) i =
        2 * w i + w (i + u₁) + w (i - u₁) := fun i ↦ by
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, helmChordCirculant_one_mulVec_apply hm w i]
    ring
  have hshift_sq : (∑ i : Fin m, w (i + u₁) ^ 2) = ∑ i : Fin m, w i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight u₁) fun k ↦ w k ^ 2
  have hshift_prod : (∑ i : Fin m, w i * w (i - u₁)) = ∑ i : Fin m, w i * w (i + u₁) := by
    calc (∑ i : Fin m, w i * w (i - u₁))
        = ∑ i : Fin m, w (i + u₁) * w ((i + u₁) - u₁) :=
          (Equiv.sum_comp (Equiv.addRight u₁) fun k ↦ w k * w (k - u₁)).symm
      _ = ∑ i : Fin m, w i * w (i + u₁) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [add_sub_cancel_right, mul_comm]
  have hlhs :
      w ⬝ᵥ (((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + helmChordCirculant m 1) *ᵥ w) =
        2 * (∑ i : Fin m, w i ^ 2) + (∑ i : Fin m, w i * w (i + u₁)) +
          ∑ i : Fin m, w i * w (i - u₁) := by
    rw [dotProduct]
    have hstep :
        (∑ i : Fin m,
          w i * (((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + helmChordCirculant m 1) *ᵥ w) i) =
        ∑ i : Fin m, (2 * w i ^ 2 + w i * w (i + u₁) + w i * w (i - u₁)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmul i]
      ring
    rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs :
      (∑ i : Fin m, (w i + w (i + u₁)) ^ 2) =
        (∑ i : Fin m, w i ^ 2) + 2 * (∑ i : Fin m, w i * w (i + u₁)) +
          ∑ i : Fin m, w (i + u₁) ^ 2 := by
    have hstep :
        (∑ i : Fin m, (w i + w (i + u₁)) ^ 2) =
          ∑ i : Fin m, (w i ^ 2 + 2 * (w i * w (i + u₁)) + w (i + u₁) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlhs, hrhs, hshift_sq, hshift_prod]
  ring

/-- For `3 ≤ m`, the matrix `2 • 1 + helmChordCirculant m 1` has nonnegative quadratic form on
`Fin m → ℝ`. -/
theorem dotProduct_two_smul_one_add_helmChordCirculant_one_mulVec_nonneg {m : ℕ} (hm : 3 ≤ m)
    (w : Fin m → ℝ) :
    0 ≤ w ⬝ᵥ (((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + helmChordCirculant m 1) *ᵥ w) := by
  rw [dotProduct_two_smul_one_add_helmChordCirculant_one_mulVec hm]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For `3 ≤ m`, the matrix `2 • 1 + helmChordCirculant m 1` is positive semidefinite. -/
theorem posSemidef_two_smul_one_add_helmChordCirculant_one {m : ℕ} (hm : 3 ≤ m) :
    ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + helmChordCirculant m 1).PosSemidef := by
  have hsymm :
      ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + helmChordCirculant m 1).IsSymm :=
    (Matrix.isSymm_one.smul (2 : ℝ)).add (isSymm_helmChordCirculant m 1)
  have hherm :
      ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + helmChordCirculant m 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨hherm, fun w ↦ by
    simpa only [star_trivial] using
      dotProduct_two_smul_one_add_helmChordCirculant_one_mulVec_nonneg hm w⟩

/-- Exact quadratic-form identity on the hyperplane `{z | 1 ⬝ᵥ z = 0}` for the block helm distance
matrix `(helmGraphBlock (n - 1)).distanceMatrix ℝ` when `4 ≤ n` (valid for both even and odd `n`):
writing `x` for the rim coordinates and `y` for the pendant coordinates of `z`,
`z ⬝ᵥ (D *ᵥ z) = -((x + y) ⬝ᵥ ((2 • 1 + helmChordCirculant (n - 1) 1) *ᵥ (x + y))) - 2 * (y ⬝ᵥ y)`.
-/
theorem dotProduct_distanceMatrix_helmGraphBlock_mulVec_of_one_dotProduct_eq_zero
    {n : ℕ} (hn : 4 ≤ n) {z : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ}
    (hz : (1 : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → ℝ) ⬝ᵥ z = 0) :
    let x : Fin (n - 1) → ℝ := fun i ↦ z (Sum.inl (Sum.inr i))
    let y : Fin (n - 1) → ℝ := fun i ↦ z (Sum.inr i)
    z ⬝ᵥ ((helmGraphBlock (n - 1)).distanceMatrix ℝ *ᵥ z) =
      -((x + y) ⬝ᵥ
          (((2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) +
              helmChordCirculant (n - 1) 1) *ᵥ (x + y))) -
        2 * (y ⬝ᵥ y) := by
  intro x y
  set x₀ : ℝ := z (Sum.inl (Sum.inl ()))
  set sx : ℝ := ∑ i : Fin (n - 1), x i
  set sy : ℝ := ∑ i : Fin (n - 1), y i
  set D_rim : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := helmCycleCirculant (n - 1)
  set C : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    (2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) + helmChordCirculant (n - 1) 1
  set J : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.of fun _ _ ↦ 1
  have hx₀ : x₀ = -(sx + sy) := by
    have hsum : x₀ + sx + sy = 0 := by
      simpa only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Pi.one_apply, one_mul,
        x₀, sx, sy, x, y, add_assoc] using hz
    linarith
  have hD_rim_eq : D_rim = (2 : ℝ) • J - C := by
    have hC : C = (2 : ℝ) • J - D_rim :=
      two_smul_one_add_helmChordCirculant_one (by omega : 3 ≤ n - 1)
    rw [hC, sub_sub_cancel]
  let D := (helmGraphBlock (n - 1)).distanceMatrix ℝ
  have hD_eq :
      D = Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
          (Matrix.of fun _ _ ↦ 1) D_rim)
        (helmBlockZ n) (helmBlockZ n)ᵀ
        (D_rim + (2 : ℝ) • (J - 1)) := by
    dsimp only [D, D_rim, J]
    rw [helmGraphBlock_distanceMatrix_eq hn,
      wheelGraphBlock_distanceMatrix_eq (by omega : 3 ≤ n - 1)]
  have hDz_hub : (D *ᵥ z) (Sum.inl (Sum.inl ())) = sx + 2 * sy := by
    rw [hD_eq]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, zero_add,
      Matrix.of_apply, one_mul, helmBlockZ_inl, ← Finset.mul_sum, sx, sy, x, y]
  have hDz_rim : ∀ i : Fin (n - 1),
      (D *ᵥ z) (Sum.inl (Sum.inr i)) = x₀ + (D_rim *ᵥ (x + y)) i + sy := fun i ↦ by
    rw [hD_eq]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, one_mul, helmBlockZ_inr, add_mul,
      Finset.sum_add_distrib, Pi.add_apply, mul_add, x₀, sy, x, y]
    ring
  have hJ_mulVec : ∀ v : Fin (n - 1) → ℝ, J *ᵥ v = fun _ ↦ ∑ j : Fin (n - 1), v j := fun v ↦ by
    ext i
    simp [J, Matrix.mulVec, dotProduct]
  have hDz_pend : ∀ i : Fin (n - 1),
      (D *ᵥ z) (Sum.inr i) = 2 * x₀ + (D_rim *ᵥ (x + y)) i + sx + 2 * sy - 2 * y i := fun i ↦ by
    have hZ_part :
        (∑ u : Unit ⊕ Fin (n - 1), (helmBlockZ n)ᵀ i u * z (Sum.inl u)) =
          2 * x₀ + (D_rim *ᵥ x) i + sx := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply, helmBlockZ_inl,
        helmBlockZ_inr, (isSymm_helmCycleCirculant (n - 1)).apply _ i, add_mul, one_mul,
        Finset.sum_add_distrib, Matrix.mulVec, dotProduct, x₀, sx, x, D_rim]
      ring
    have hY_part :
        (((D_rim + (2 : ℝ) • (J - 1)) *ᵥ y) i) = (D_rim *ᵥ y) i + 2 * sy - 2 * y i := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        hJ_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sy]
      ring
    have hpend_raw :
        (D *ᵥ z) (Sum.inr i) =
          (∑ u : Unit ⊕ Fin (n - 1), (helmBlockZ n)ᵀ i u * z (Sum.inl u)) +
            ((D_rim + (2 : ℝ) • (J - 1)) *ᵥ y) i := by
      rw [hD_eq]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, y]
    rw [hpend_raw, hZ_part, hY_part, Matrix.mulVec_add, Pi.add_apply]
    ring
  have hquad_split :
      z ⬝ᵥ (D *ᵥ z) =
        (x + y) ⬝ᵥ (D_rim *ᵥ (x + y)) - 2 * (y ⬝ᵥ y) +
          (x₀ * (sx + 2 * sy) + sx * x₀ + sx * sy + 2 * sy * x₀ + sy * sx + 2 * sy ^ 2) := by
    have hrim_sum :
        (∑ i : Fin (n - 1), x i * (D *ᵥ z) (Sum.inl (Sum.inr i))) =
          sx * x₀ + x ⬝ᵥ (D_rim *ᵥ (x + y)) + sx * sy := by
      have hcongr :
          (∑ i : Fin (n - 1), x i * (D *ᵥ z) (Sum.inl (Sum.inr i))) =
            ∑ i : Fin (n - 1), (x i * x₀ + x i * (D_rim *ᵥ (x + y)) i + x i * sy) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hDz_rim i]
        ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, dotProduct]
    have hpend_sum :
        (∑ i : Fin (n - 1), y i * (D *ᵥ z) (Sum.inr i)) =
          2 * sy * x₀ + y ⬝ᵥ (D_rim *ᵥ (x + y)) + sy * sx + 2 * sy ^ 2 - 2 * (y ⬝ᵥ y) := by
      have hcongr :
          (∑ i : Fin (n - 1), y i * (D *ᵥ z) (Sum.inr i)) =
            ∑ i : Fin (n - 1),
              (y i * (2 * x₀) + y i * (D_rim *ᵥ (x + y)) i + y i * sx +
                y i * (2 * sy) - 2 * (y i * y i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hDz_pend i]
        ring
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Finset.mul_sum, dotProduct, dotProduct]
      ring
    have htotal :
        z ⬝ᵥ (D *ᵥ z) =
          x₀ * (D *ᵥ z) (Sum.inl (Sum.inl ())) +
            (∑ i : Fin (n - 1), x i * (D *ᵥ z) (Sum.inl (Sum.inr i))) +
            ∑ i : Fin (n - 1), y i * (D *ᵥ z) (Sum.inr i) := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, x₀, x, y, add_assoc]
    rw [htotal, hDz_hub, hrim_sum, hpend_sum, add_dotProduct]
    ring
  have hJ_quad :
      (x + y) ⬝ᵥ (((2 : ℝ) • J) *ᵥ (x + y)) = 2 * (sx + sy) ^ 2 := by
    rw [Matrix.smul_mulVec, hJ_mulVec, dotProduct]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
      sx, sy]
    ring
  have hD_rim_quad :
      (x + y) ⬝ᵥ (D_rim *ᵥ (x + y)) = 2 * (sx + sy) ^ 2 - (x + y) ⬝ᵥ (C *ᵥ (x + y)) := by
    rw [hD_rim_eq, Matrix.sub_mulVec, dotProduct_sub, hJ_quad]
  change z ⬝ᵥ (D *ᵥ z) = -((x + y) ⬝ᵥ (C *ᵥ (x + y))) - 2 * (y ⬝ᵥ y)
  rw [hquad_split, hD_rim_quad, hx₀]
  ring

/-- For every `4 ≤ n` (both even and odd), the real distance matrix of `helmGraphBlock (n - 1)` is
a Euclidean distance matrix. -/
theorem isEuclideanDistanceMatrix_distanceMatrix_helmGraphBlock {n : ℕ} (hn : 4 ≤ n) :
    IsEuclideanDistanceMatrix ((helmGraphBlock (n - 1)).distanceMatrix ℝ) := by
  refine ⟨(helmGraphBlock (n - 1)).isSymm_distanceMatrix ℝ,
    (helmGraphBlock (n - 1)).distanceMatrix_nonneg,
    (helmGraphBlock (n - 1)).distanceMatrix_self ℝ, fun z hz ↦ ?_⟩
  rw [dotProduct_distanceMatrix_helmGraphBlock_mulVec_of_one_dotProduct_eq_zero hn hz]
  have h1 := dotProduct_two_smul_one_add_helmChordCirculant_one_mulVec_nonneg (by omega : 3 ≤ n - 1)
    ((fun i ↦ z (Sum.inl (Sum.inr i))) + fun i ↦ z (Sum.inr i))
  have h2 : 0 ≤ (fun i ↦ z (Sum.inr i)) ⬝ᵥ fun i ↦ z (Sum.inr i) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  linarith

/-- For every `4 ≤ n` (both even and odd), the real distance matrix of the helm graph `helmGraph n`
is a Euclidean distance matrix. -/
theorem isEuclideanDistanceMatrix_distanceMatrix_helmGraph {n : ℕ} (hn : 4 ≤ n) :
    IsEuclideanDistanceMatrix ((helmGraph n).distanceMatrix ℝ) := by
  rw [← reindex_helmBlockEquiv_distanceMatrix (by omega : 1 ≤ n) ℝ]
  exact (isEuclideanDistanceMatrix_distanceMatrix_helmGraphBlock hn).reindex _

/-- For every `3 ≤ m`, the real distance matrix of the block wheel graph `wheelGraphBlock m` is a
Euclidean distance matrix. -/
theorem isEuclideanDistanceMatrix_distanceMatrix_wheelGraphBlock {m : ℕ} (hm : 3 ≤ m) :
    IsEuclideanDistanceMatrix ((wheelGraphBlock m).distanceMatrix ℝ) := by
  let emb : Unit ⊕ Fin m ↪ (Unit ⊕ Fin m) ⊕ Fin m := ⟨Sum.inl, Sum.inl_injective⟩
  have hsub :
      ((helmGraphBlock m).distanceMatrix ℝ).submatrix emb emb =
        (wheelGraphBlock m).distanceMatrix ℝ := by
    ext (⟨⟨⟩⟩ | i) (⟨⟨⟩⟩ | j)
    · simp [emb]
    · simp [emb]
    · simp [emb]
    · simp [emb, helmGraphBlock_dist_rim_rim hm, wheelGraphBlock_dist_inr_inr hm]
  rw [← hsub]
  exact (isEuclideanDistanceMatrix_distanceMatrix_helmGraphBlock
    (n := m + 1) (by omega)).submatrix emb

/-- For every `4 ≤ n` (both even and odd), the real distance matrix of the wheel graph
`wheelGraphFin n` is a Euclidean distance matrix. -/
theorem isEuclideanDistanceMatrix_distanceMatrix_wheelGraphFin {n : ℕ} (hn : 4 ≤ n) :
    IsEuclideanDistanceMatrix ((wheelGraphFin n).distanceMatrix ℝ) := by
  rw [← reindex_wheelBlockEquiv_distanceMatrix (by omega : 1 ≤ n) ℝ]
  exact (isEuclideanDistanceMatrix_distanceMatrix_wheelGraphBlock (by omega : 3 ≤ n - 1)).reindex _

/-- For `4 ≤ n`, the real distance matrix of `helmGraph n` is nonzero. -/
theorem distanceMatrix_helmGraph_ne_zero {n : ℕ} (hn : 4 ≤ n) :
    (helmGraph n).distanceMatrix ℝ ≠ 0 := by
  intro h0
  have hn1 : 1 ≤ n := by omega
  have hentry := congrFun (congrFun h0 (helmBlockEquiv hn1 (Sum.inl (Sum.inl ()))))
    (helmBlockEquiv hn1 (Sum.inl (Sum.inr ⟨0, by omega⟩)))
  rw [← reindex_helmBlockEquiv_distanceMatrix hn1 ℝ] at hentry
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    distanceMatrix_apply, helmGraphBlock_dist_hub_rim, Nat.cast_one, Matrix.zero_apply] at hentry
  exact one_ne_zero hentry

/-- For every `4 ≤ n`, the largest sorted eigenvalue `eigenvalues₀ 0` of
`(helmGraph n).distanceMatrix ℝ` is strictly positive. -/
theorem distanceMatrix_helmGraph_eigenvalues₀_zero_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩ :=
  (isEuclideanDistanceMatrix_distanceMatrix_helmGraph hn).eigenvalues₀_zero_pos
    (distanceMatrix_helmGraph_ne_zero hn)

/-- For every `4 ≤ n`, all sorted eigenvalues of `(helmGraph n).distanceMatrix ℝ` from index `1`
onward are nonpositive. -/
theorem distanceMatrix_helmGraph_eigenvalues₀_nonpos {n : ℕ} (hn : 4 ≤ n)
    (k : Fin (Fintype.card (Fin (2 * n - 1)))) (hk : 1 ≤ k.val) :
    ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀ k ≤ 0 :=
  (isEuclideanDistanceMatrix_distanceMatrix_helmGraph hn).eigenvalues₀_nonpos_of_one_le k hk

/-- For every `4 ≤ n`, `(helmGraph n).distanceMatrix ℝ` has exactly one strictly positive
eigenvalue, counted with multiplicity. -/
theorem card_pos_eigenvalues₀_distanceMatrix_helmGraph {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card {k : Fin (Fintype.card (Fin (2 * n - 1))) //
      0 < ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀ k} = 1 :=
  (isEuclideanDistanceMatrix_distanceMatrix_helmGraph hn).card_pos_eigenvalues₀_eq_one
    (distanceMatrix_helmGraph_ne_zero hn)

/-- For every even `n ≥ 4`, every sorted eigenvalue of `(helmGraph n).distanceMatrix ℝ` from index
`1` onward is strictly negative. -/
theorem distanceMatrix_helmGraph_eigenvalues₀_neg {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (k : Fin (Fintype.card (Fin (2 * n - 1)))) (hk : 1 ≤ k.val) :
    ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀ k < 0 :=
  (isEuclideanDistanceMatrix_distanceMatrix_helmGraph hn).eigenvalues₀_neg_of_isUnit
    (isUnit_distanceMatrix_helmGraph hn heven) k hk

/-- For every even `n ≥ 4`, `(helmGraph n).distanceMatrix ℝ` has `2 * n - 2` strictly negative
eigenvalues, counted with multiplicity. -/
theorem card_neg_eigenvalues₀_distanceMatrix_helmGraph {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    Fintype.card {k : Fin (Fintype.card (Fin (2 * n - 1))) //
      ((helmGraph n).isHermitian_distanceMatrix ℝ).eigenvalues₀ k < 0} = 2 * n - 2 := by
  have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by omega⟩⟩
  have hcard :=
    (isEuclideanDistanceMatrix_distanceMatrix_helmGraph hn).card_neg_eigenvalues₀_eq_of_isUnit
      (isUnit_distanceMatrix_helmGraph hn heven)
  rw [hcard, Fintype.card_fin]
  omega

end Papers.«arxiv_2012_12705»
