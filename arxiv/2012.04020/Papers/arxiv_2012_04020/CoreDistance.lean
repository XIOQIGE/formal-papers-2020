/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xandru Mifsud, "λ–Core distance
   partitions", arXiv:2012.04020, https://arxiv.org/abs/2012.04020, DOI:
   https://doi.org/10.1016/j.laa.2020.12.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Universal Adjacency Matrices and $\lambda$-Core Distance Partitions

Foundational spectral and metric-partition theory for universal adjacency matrices and
$\lambda$-core distance partitions ($\lambda$-CDP) of finite simple graphs:

1. **Real symmetric spectral helpers**: equality between eigenspace dimension and root multiplicity
   in the characteristic polynomial, and existence of nonzero eigenvectors for real roots.
2. **Universal adjacency matrices**: the four-parameter combination
   $\mathbf{U} = \gamma_A \mathbf{A} + \gamma_D \mathbf{D} + \gamma_I \mathbf{I} +
   \gamma_J \mathbf{J}$,
   its entrywise and matrix-vector evaluation, symmetry/Hermiticity, specialization to $\mathbf{A}$
   and $\mathbf{L}$, and $\lambda$-eigenspaces.
3. **$\lambda$-core vertices and distance partitions**: $\lambda$-core and $\lambda$-core-forbidden
   vertices (`IsCoreVertex`, `coreVertices`,
   `coreForbiddenVertices`), the $\lambda$-core distance `coreDist`, its
   maximum `maxCoreDist`, nonemptiness of every layer $0 \le i \le D_\lambda$, the
   induced equivalence relation `coreDistSetoid`, and the finite partition
   `cdpFinpartition`.
4. **Concrete witness**: `pathGraph 3` (`P₃`) at $\lambda = 0$ for $\mathbf{A}$ with
   $CV_0 = \{0, 2\}$, $CFV_0 = \{1\}$, $D_0 = 1$, and two partition blocks.

## Main declarations

- **Hermitian spectral helpers**: `finrank_ker_sub_smul_eq_count_roots`,
  `charpoly_isRoot_iff_exists_mulVec_eq`.
- **All-ones and universal adjacency matrices**: `allOnesMatrix`,
  `allOnesMatrix_def`, `allOnesMatrix_apply`,
  `isSymm_allOnesMatrix`, `isHermitian_allOnesMatrix`,
  `allOnesMatrix_mulVec_apply`, `univAdjMatrix`,
  `univAdjMatrix_def`, `univAdjMatrix_apply`,
  `univAdjMatrix_mulVec_apply`, `isSymm_univAdjMatrix`,
  `isHermitian_univAdjMatrix`, `univAdjMatrix_adj`,
  `univAdjMatrix_lap`, `univEigenspace`, `univEigenspace_def`,
  `mem_univEigenspace_iff`, `univEigenspace_adj_eq`,
  `finrank_univEigenspace_eq_count_roots`,
  `charpoly_univAdjMatrix_isRoot_iff_exists_mulVec_eq`.
- **$\lambda$-core and core-forbidden vertices**: `IsCoreVertex`,
  `isCoreVertex_def`, `isCoreVertex_iff`,
  `isCoreVertex_iff_mem_univEigenspace`, `exists_isCoreVertex_of_isRoot`,
  `coreVertices`, `coreVertices_def`, `mem_coreVertices_iff`,
  `coreForbiddenVertices`, `coreForbiddenVertices_def`,
  `mem_coreForbiddenVertices_iff`, `compl_coreVertices_eq`,
  `coreVertices_nonempty`.
- **$\lambda$-core distance and partition**: `coreDist`, `coreDist_def`,
  `exists_coreDist_eq_dist`, `coreDist_le_dist`,
  `coreDist_eq_zero_iff`, `coreDist_le_add_one_of_adj`,
  `exists_adj_coreDist_pred_of_pos`,
  `maxCoreDist`, `maxCoreDist_def`, `coreDist_le_maxCoreDist`,
  `exists_coreDist_eq_maxCoreDist`, `coreDist_le_diam`,
  `maxCoreDist_le_diam`, `coreDistLayer`, `coreDistLayer_def`,
  `mem_coreDistLayer_iff`, `coreDistLayer_zero_eq`,
  `coreDistLayer_nonempty_of_le`, `cdpIndex`, `cdpIndex_def`,
  `cdpIndex_val`, `cdpIndex_surjective`, `coreDistSetoid`,
  `coreDistSetoid_def`, `coreDistSetoid_iff`,
  `cdpLayerFinset`, `cdpLayerFinset_def`,
  `mem_cdpLayerFinset_iff`, `coe_cdpLayerFinset_zero`,
  `cdpLayerFinset_zero_eq`, `card_cdpLayerFinset_zero`,
  `cdpLayerFinset_nonempty`, `cdpLayerFinset_injective`,
  `cdpFinpartition`, `cdpFinpartition_def`,
  `mem_cdpFinpartition_parts_iff`, `cdpFinpartition_parts_eq_image`,
  `card_cdpFinpartition_parts`, `maxCoreDist_add_ncard_coreVertices_le`.
- **Concrete witness on `pathGraph 3`**: `connected_pathGraph_three`,
  `isRoot_zero_univAdjMatrix_pathGraph_three`,
  `coreVertices_pathGraph_three`, `coreForbiddenVertices_pathGraph_three`,
  `maxCoreDist_pathGraph_three`,
  `card_cdpFinpartition_parts_pathGraph_three`.

## Source correspondence

Corresponds to `main.tex`, Section 1.1 (`Nomenclature`) and
Section 2 (`$\lambda$--Core Distance Partitions`):
- Universal adjacency matrix $\mathbf{U}$, eigenspaces, and $\lambda$-core /
  $\lambda$-core-forbidden
  vertices $CV_\lambda$, $CFV_\lambda$: `univAdjMatrix`, `univEigenspace`,
  `IsCoreVertex`, `coreVertices`, `coreForbiddenVertices`.
- Equation `\label{dYeqn}` ($d_\lambda(v) = \min \{d(v, u) : u \in CV_\lambda\}$), maximum core
  distance $D_\lambda \le \mathrm{diam}(G)$, and layers $V_{\lambda, i}$: `coreDist`,
  `maxCoreDist`, `maxCoreDist_le_diam`, `coreDistLayer`,
  `coreDistLayer_zero_eq`, `coreDistLayer_nonempty_of_le`.
- `\label{distParn}` ($\mathcal{V}_\lambda = \{V_{\lambda, 0}, \dots, V_{\lambda, D_\lambda}\}$ is a
  partition of $V$) and `\label{eqrelnRem}` (induced equivalence relation $d_\lambda(u) =
  d_\lambda(v)$): `coreDistSetoid`, `cdpFinpartition`,
  `mem_cdpFinpartition_parts_iff`, `cdpFinpartition_parts_eq_image`,
  `card_cdpFinpartition_parts`, `maxCoreDist_add_ncard_coreVertices_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_04020

open SimpleGraph Matrix

open scoped Matrix Polynomial


/-! ### 1. Real Symmetric Matrix Spectral Helpers -/

section HermitianEigenspace

private noncomputable def kerSubSmulEquivEuclideanEigenspace {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι ℝ) (μ : ℝ) :
    LinearMap.ker (M.toLin' - μ • LinearMap.id) ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin M) μ where
  toFun u := ⟨WithLp.toLp 2 u.1, by
    rw [Module.End.mem_eigenspace_iff]
    have hu : M *ᵥ u.1 = μ • u.1 := by
      have hk := u.2
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero] at hk
      exact hk
    exact WithLp.ofLp_injective 2
      (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hu)⟩
  invFun w := ⟨w.1.ofLp, by
    have hw := congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.2)
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] at hw
    simp [LinearMap.mem_ker, hw]⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- For a real symmetric (`IsHermitian`) matrix `M`, the dimension of the `μ`-eigenspace
`LinearMap.ker (M.toLin' - μ • LinearMap.id)` equals the multiplicity of `μ` as a root of
`M.charpoly`. -/
theorem finrank_ker_sub_smul_eq_count_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (M.toLin' - μ • LinearMap.id)) =
      M.charpoly.roots.count μ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := ι)) μ
  rw [(kerSubSmulEquivEuclideanEigenspace M μ).finrank_eq, ← hcard,
    hM.roots_charpoly_eq_eigenvalues₀, RCLike.ofReal_real_eq_id, Function.id_comp,
    Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun i _ ↦ by
    simp [Matrix.IsHermitian.eigenvalues₀, eq_comm]

/-- A real number `μ` is a root of the characteristic polynomial of a real symmetric
(`IsHermitian`) matrix `M` if and only if `M` admits a nonzero real `μ`-eigenvector. -/
theorem charpoly_isRoot_iff_exists_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (μ : ℝ) :
    M.charpoly.IsRoot μ ↔ ∃ x : ι → ℝ, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  rw [← Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero, ← Multiset.count_pos,
    ← (finrank_ker_sub_smul_eq_count_roots hM) μ, Module.finrank_pos_iff,
    Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  simp [LinearMap.mem_ker, sub_eq_zero, and_comm]

end HermitianEigenspace



/-! ### 2. All-Ones and Universal Adjacency Matrices -/

section AllOnesMatrix

/-- The `V × V` all-ones matrix `J` over `R`, whose every entry equals `1`. -/
def allOnesMatrix (V R : Type*) [One R] : Matrix V V R := Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `allOnesMatrix`. -/
theorem allOnesMatrix_def (V R : Type*) [One R] :
    allOnesMatrix V R = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entrywise evaluation of `allOnesMatrix`. -/
@[simp, grind =]
theorem allOnesMatrix_apply (V R : Type*) [One R] (u v : V) :
    allOnesMatrix V R u v = 1 := rfl

/-- The all-ones matrix `allOnesMatrix V R` is symmetric. -/
theorem isSymm_allOnesMatrix (V R : Type*) [One R] : (allOnesMatrix V R).IsSymm := by
  ext u v; rfl

/-- Over a star ring, the all-ones matrix `allOnesMatrix V R` is Hermitian. -/
theorem isHermitian_allOnesMatrix (V R : Type*) [NonAssocSemiring R] [StarRing R] :
    (allOnesMatrix V R).IsHermitian := by
  ext u v; simp

/-- Multiplying `allOnesMatrix V R` on the right by a vector `x` gives the total sum
`∑ w : V, x w` at every coordinate. -/
theorem allOnesMatrix_mulVec_apply {V R : Type*} [Fintype V] [NonAssocSemiring R]
    (v : V) (x : V → R) :
    (allOnesMatrix V R *ᵥ x) v = ∑ w : V, x w := by
  simp [Matrix.mulVec, dotProduct]

end AllOnesMatrix

section UnivAdjMatrix

variable {V : Type*}

/-- The universal adjacency matrix
`U = γA • A(G) + γD • D(G) + γI • I + γJ • J` of a finite simple graph `G`. -/
def univAdjMatrix (G : SimpleGraph V) (γA γD γI γJ : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  γA • G.adjMatrix ℝ + γD • G.degMatrix ℝ + γI • (1 : Matrix V V ℝ) + γJ • allOnesMatrix V ℝ

/-- Definitional expansion of `univAdjMatrix`. -/
theorem univAdjMatrix_def (G : SimpleGraph V) (γA γD γI γJ : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (univAdjMatrix G) γA γD γI γJ =
      γA • G.adjMatrix ℝ + γD • G.degMatrix ℝ + γI • (1 : Matrix V V ℝ) +
        γJ • allOnesMatrix V ℝ := rfl

/-- Entrywise evaluation of `univAdjMatrix`. -/
@[simp, grind =]
theorem univAdjMatrix_apply (G : SimpleGraph V) (γA γD γI γJ : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) :
    (univAdjMatrix G) γA γD γI γJ u v =
      if u = v then γD * (G.degree u : ℝ) + γI + γJ else if G.Adj u v then γA + γJ else γJ := by
  rw [univAdjMatrix_def]
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.degMatrix]
  · by_cases hadj : G.Adj u v
    · simp [huv, hadj, SimpleGraph.degMatrix]
    · simp [huv, hadj, SimpleGraph.degMatrix]

/-- Coordinatewise action of `G.univAdjMatrix γA γD γI γJ` on a vector `x : V → ℝ`. -/
theorem univAdjMatrix_mulVec_apply (G : SimpleGraph V) (γA γD γI γJ : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) (x : V → ℝ) :
    ((univAdjMatrix G) γA γD γI γJ *ᵥ x) v =
      γA * ∑ w ∈ G.neighborFinset v, x w + γD * (G.degree v : ℝ) * x v + γI * x v +
        γJ * ∑ w : V, x w := by
  rw [univAdjMatrix_def]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    adjMatrix_mulVec_apply, degMatrix_mulVec_apply, Matrix.one_mulVec, allOnesMatrix_mulVec_apply]
  ring

/-- The universal adjacency matrix `G.univAdjMatrix γA γD γI γJ` is symmetric. -/
theorem isSymm_univAdjMatrix (G : SimpleGraph V) (γA γD γI γJ : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    ((univAdjMatrix G) γA γD γI γJ).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, univAdjMatrix_apply, eq_comm (a := v), G.adj_comm]
  split_ifs with huv
  · subst huv; rfl
  · rfl
  · rfl

/-- The universal adjacency matrix `G.univAdjMatrix γA γD γI γJ` is real symmetric (`IsHermitian`).
-/
theorem isHermitian_univAdjMatrix (G : SimpleGraph V) (γA γD γI γJ : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    ((univAdjMatrix G) γA γD γI γJ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isSymm_univAdjMatrix G) γA γD γI γJ

/-- Specializing `(γA, γD, γI, γJ) = (1, 0, 0, 0)` in `univAdjMatrix` recovers the
adjacency matrix `G.adjMatrix ℝ`. -/
theorem univAdjMatrix_adj (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (univAdjMatrix G) 1 0 0 0 = G.adjMatrix ℝ := by
  rw [univAdjMatrix_def]
  simp

/-- Specializing `(γA, γD, γI, γJ) = (-1, 1, 0, 0)` in `univAdjMatrix` recovers the
combinatorial Laplacian `G.lapMatrix ℝ`. -/
theorem univAdjMatrix_lap (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (univAdjMatrix G) (-1) 1 0 0 = G.lapMatrix ℝ := by
  rw [univAdjMatrix_def, SimpleGraph.lapMatrix]
  simp [sub_eq_add_neg, add_comm]

/-- The real `lam`-eigenspace of `G.univAdjMatrix γA γD γI γJ`. -/
noncomputable def univEigenspace (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] : Submodule ℝ (V → ℝ) :=
  LinearMap.ker (((univAdjMatrix G) γA γD γI γJ).toLin' - lam • LinearMap.id)

/-- Definitional expansion of `univEigenspace`. -/
theorem univEigenspace_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (univEigenspace G) γA γD γI γJ lam =
      LinearMap.ker (((univAdjMatrix G) γA γD γI γJ).toLin' - lam • LinearMap.id) := rfl

/-- Membership characterization of `univEigenspace`. -/
@[simp, grind =]
theorem mem_univEigenspace_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (x : V → ℝ) :
    x ∈ (univEigenspace G) γA γD γI γJ lam ↔ (univAdjMatrix G) γA γD γI γJ *ᵥ x = lam • x := by
  simp [univEigenspace_def, LinearMap.mem_ker, sub_eq_zero]

/-- For `(γA, γD, γI, γJ) = (1, 0, 0, 0)`, `G.univEigenspace` coincides with `G.eigenspace`. -/
theorem univEigenspace_adj_eq (G : SimpleGraph V) (lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (univEigenspace G) 1 0 0 0 lam = G.eigenspace lam := by
  ext x
  simp [univAdjMatrix_adj]

/-- The dimension of `G.univEigenspace γA γD γI γJ lam` equals the multiplicity of `lam` as a root
of the characteristic polynomial of `G.univAdjMatrix γA γD γI γJ`. -/
theorem finrank_univEigenspace_eq_count_roots (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Module.finrank ℝ ((univEigenspace G) γA γD γI γJ lam) =
      ((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count lam :=
  (finrank_ker_sub_smul_eq_count_roots ((isHermitian_univAdjMatrix G) γA γD γI γJ)) lam

/-- A real number `lam` is a root of `(G.univAdjMatrix γA γD γI γJ).charpoly` if and only if
`G.univAdjMatrix γA γD γI γJ` admits a nonzero real `lam`-eigenvector. -/
theorem charpoly_univAdjMatrix_isRoot_iff_exists_mulVec_eq (G : SimpleGraph V)
    (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam ↔
      ∃ x : V → ℝ, x ≠ 0 ∧ (univAdjMatrix G) γA γD γI γJ *ᵥ x = lam • x :=
  (charpoly_isRoot_iff_exists_mulVec_eq ((isHermitian_univAdjMatrix G) γA γD γI γJ)) lam

end UnivAdjMatrix

/-! ### 3. $\lambda$-Core and $\lambda$-Core-Forbidden Vertices -/

section CoreVertices

variable {V : Type*}

/-- A vertex `v` is a `lam`-core vertex of `G` with respect to `G.univAdjMatrix γA γD γI γJ` if
some `lam`-eigenvector `x` of `G.univAdjMatrix γA γD γI γJ` has nonzero `v`-coordinate `x v ≠ 0`.
-/
def IsCoreVertex (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) : Prop :=
  ∃ x : V → ℝ, (univAdjMatrix G) γA γD γI γJ *ᵥ x = lam • x ∧ x v ≠ 0

/-- Definitional expansion of `IsCoreVertex`. -/
theorem isCoreVertex_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    (IsCoreVertex G) γA γD γI γJ lam v ↔
      ∃ x : V → ℝ, (univAdjMatrix G) γA γD γI γJ *ᵥ x = lam • x ∧ x v ≠ 0 := Iff.rfl

/-- Characterization of `IsCoreVertex`. -/
@[simp, grind =]
theorem isCoreVertex_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    (IsCoreVertex G) γA γD γI γJ lam v ↔
      ∃ x : V → ℝ, (univAdjMatrix G) γA γD γI γJ *ᵥ x = lam • x ∧ x v ≠ 0 := Iff.rfl

/-- A vertex `v` is a `lam`-core vertex if and only if some vector in
`G.univEigenspace γA γD γI γJ lam` is nonzero at `v`. -/
theorem isCoreVertex_iff_mem_univEigenspace (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    (IsCoreVertex G) γA γD γI γJ lam v ↔
      ∃ x ∈ (univEigenspace G) γA γD γI γJ lam, x v ≠ 0 := by
  simp [isCoreVertex_def, mem_univEigenspace_iff]

/-- Every eigenvalue `lam` of `G.univAdjMatrix γA γD γI γJ` has at least one `lam`-core vertex. -/
theorem exists_isCoreVertex_of_isRoot (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    ∃ v : V, (IsCoreVertex G) γA γD γI γJ lam v := by
  obtain ⟨x, hx0, hmul⟩ :=
    ((charpoly_univAdjMatrix_isRoot_iff_exists_mulVec_eq G) γA γD γI γJ lam).mp hlam
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
  exact ⟨v, x, hmul, hv⟩

/-- The set `CV_lam` of `lam`-core vertices of `G` for `G.univAdjMatrix γA γD γI γJ`. -/
def coreVertices (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Set V :=
  {v : V | (IsCoreVertex G) γA γD γI γJ lam v}

/-- Definitional expansion of `coreVertices`. -/
theorem coreVertices_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (coreVertices G) γA γD γI γJ lam = {v : V | (IsCoreVertex G) γA γD γI γJ lam v} := rfl

/-- Membership characterization of `coreVertices`. -/
@[simp, grind =]
theorem mem_coreVertices_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    v ∈ (coreVertices G) γA γD γI γJ lam ↔ (IsCoreVertex G) γA γD γI γJ lam v := Iff.rfl

/-- The set `CFV_lam` of `lam`-core-forbidden vertices of `G` for `G.univAdjMatrix γA γD γI γJ`.
-/
def coreForbiddenVertices (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Set V :=
  {v : V | ¬ (IsCoreVertex G) γA γD γI γJ lam v}

/-- Definitional expansion of `coreForbiddenVertices`. -/
theorem coreForbiddenVertices_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (coreForbiddenVertices G) γA γD γI γJ lam =
      {v : V | ¬ (IsCoreVertex G) γA γD γI γJ lam v} := rfl

/-- Membership characterization of `coreForbiddenVertices`. -/
@[simp, grind =]
theorem mem_coreForbiddenVertices_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    v ∈ (coreForbiddenVertices G) γA γD γI γJ lam ↔ ¬ (IsCoreVertex G) γA γD γI γJ lam v := Iff.rfl

/-- The complement of `G.coreVertices γA γD γI γJ lam` is `G.coreForbiddenVertices γA γD γI γJ lam`.
-/
theorem compl_coreVertices_eq (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    ((coreVertices G) γA γD γI γJ lam)ᶜ = (coreForbiddenVertices G) γA γD γI γJ lam := rfl

/-- When `lam` is a root of `(G.univAdjMatrix γA γD γI γJ).charpoly`, the set of `lam`-core
vertices is nonempty. -/
theorem coreVertices_nonempty (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    ((coreVertices G) γA γD γI γJ lam).Nonempty :=
  (exists_isCoreVertex_of_isRoot G) γA γD γI γJ lam hlam

end CoreVertices

/-! ### 4. Core Distance, Layers, Equivalence Relation, and `Finpartition` -/

section CoreDistancePartition

variable {V : Type*}

/-- The `lam`-core distance `d_lam(v) = min {d(v, u) : u ∈ CV_lam}` from vertex `v` to the set of
`lam`-core vertices of `G`. -/
noncomputable def coreDist (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) : ℕ := by
  classical exact sInf (G.dist v '' (coreVertices G) γA γD γI γJ lam)

/-- Definitional expansion of `coreDist`. -/
theorem coreDist_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    (coreDist G) γA γD γI γJ lam v = sInf (G.dist v '' (coreVertices G) γA γD γI γJ lam) := by
  rfl

/-- When `lam` is an eigenvalue of `G.univAdjMatrix γA γD γI γJ`, every vertex `v` attains
`G.coreDist γA γD γI γJ lam v` as `G.dist v u` for some `lam`-core vertex `u`. -/
theorem exists_coreDist_eq_dist (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) (v : V) :
    ∃ u ∈ (coreVertices G) γA γD γI γJ lam, (coreDist G) γA γD γI γJ lam v = G.dist v u := by
  have hne : (G.dist v '' (coreVertices G) γA γD γI γJ lam).Nonempty :=
    ((coreVertices_nonempty G) γA γD γI γJ lam hlam).image (G.dist v)
  obtain ⟨u, hu, hdu⟩ := Nat.sInf_mem hne
  exact ⟨u, hu, hdu.symm⟩

/-- `G.coreDist γA γD γI γJ lam v` is at most the graph distance to any `lam`-core vertex `u`. -/
theorem coreDist_le_dist (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v u : V} (hu : u ∈ (coreVertices G) γA γD γI γJ lam) :
    (coreDist G) γA γD γI γJ lam v ≤ G.dist v u :=
  Nat.sInf_le ⟨u, hu, rfl⟩

/-- On a connected graph with eigenvalue `lam`, a vertex has core distance `0` if and only if it is
a `lam`-core vertex. -/
theorem coreDist_eq_zero_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) (v : V) :
    (coreDist G) γA γD γI γJ lam v = 0 ↔ v ∈ (coreVertices G) γA γD γI γJ lam := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨u, hu, hvu⟩ := (exists_coreDist_eq_dist G) γA γD γI γJ lam hlam v
    rw [h0] at hvu
    rwa [(hconn.dist_eq_zero_iff).mp hvu.symm]
  · exact Nat.eq_zero_of_le_zero (((coreDist_le_dist G) γA γD γI γJ lam hv).trans_eq dist_self)

/-- On a connected graph with eigenvalue `lam`, adjacent vertices have core distances differing by
at most `1`. -/
theorem coreDist_le_add_one_of_adj (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) {v w : V} (hadj : G.Adj v w) :
    (coreDist G) γA γD γI γJ lam v ≤ (coreDist G) γA γD γI γJ lam w + 1 := by
  obtain ⟨u, hu, hwu⟩ := (exists_coreDist_eq_dist G) γA γD γI γJ lam hlam w
  calc (coreDist G) γA γD γI γJ lam v
      ≤ G.dist v u := (coreDist_le_dist G) γA γD γI γJ lam hu
    _ ≤ G.dist v w + G.dist w u := hconn.dist_triangle
    _ = (coreDist G) γA γD γI γJ lam w + 1 := by
        rw [dist_eq_one_iff_adj.mpr hadj, hwu, add_comm]

/-- On a connected graph with eigenvalue `lam`, every vertex `v` at positive core distance has a
neighbor `w` with `G.coreDist γA γD γI γJ lam w + 1 = G.coreDist γA γD γI γJ lam v`. -/
theorem exists_adj_coreDist_pred_of_pos (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) {v : V}
    (hv : 0 < (coreDist G) γA γD γI γJ lam v) :
    ∃ w : V, G.Adj v w ∧
      (coreDist G) γA γD γI γJ lam w + 1 = (coreDist G) γA γD γI γJ lam v := by
  obtain ⟨u, hu, hvu⟩ := (exists_coreDist_eq_dist G) γA γD γI γJ lam hlam v
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v u
  cases p with
  | nil =>
    exact absurd (((coreDist_eq_zero_iff G) γA γD γI γJ lam hconn hlam v).mpr hu) hv.ne'
  | @cons _ w _ hadj q =>
    refine ⟨w, hadj, ?_⟩
    have hle : (coreDist G) γA γD γI γJ lam w ≤ G.dist w u :=
      (coreDist_le_dist G) γA γD γI γJ lam hu
    have hdist : G.dist w u ≤ q.length := dist_le q
    have hstep : (coreDist G) γA γD γI γJ lam v ≤ (coreDist G) γA γD γI γJ lam w + 1 :=
      (coreDist_le_add_one_of_adj G) γA γD γI γJ lam hconn hlam hadj
    have hlen : q.length + 1 = (coreDist G) γA γD γI γJ lam v := by
      simpa [Walk.length_cons, hvu] using hp
    omega

/-- The maximum `lam`-core distance `D_lam = max {d_lam(v) : v ∈ V}` of `G`. -/
noncomputable def maxCoreDist (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup ((coreDist G) γA γD γI γJ lam)

/-- Definitional expansion of `maxCoreDist`. -/
theorem maxCoreDist_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (maxCoreDist G) γA γD γI γJ lam = Finset.univ.sup ((coreDist G) γA γD γI γJ lam) := rfl

/-- Every vertex's core distance is bounded above by `G.maxCoreDist γA γD γI γJ lam`. -/
theorem coreDist_le_maxCoreDist (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    (coreDist G) γA γD γI γJ lam v ≤ (maxCoreDist G) γA γD γI γJ lam :=
  Finset.le_sup (Finset.mem_univ v)

/-- On a nonempty finite graph, some vertex attains `G.maxCoreDist γA γD γI γJ lam`. -/
theorem exists_coreDist_eq_maxCoreDist (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Nonempty V] :
    ∃ v : V, (coreDist G) γA γD γI γJ lam v = (maxCoreDist G) γA γD γI γJ lam := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    ((coreDist G) γA γD γI γJ lam)
  exact ⟨v, hv.symm⟩

/-- On a connected finite graph with eigenvalue `lam`, every vertex's core distance is at most the
diameter `G.diam`. -/
theorem coreDist_le_diam (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) (v : V) :
    (coreDist G) γA γD γI γJ lam v ≤ G.diam := by
  obtain ⟨u, hu⟩ := (coreVertices_nonempty G) γA γD γI γJ lam hlam
  have hne : Nonempty V := hconn.nonempty
  exact ((coreDist_le_dist G) γA γD γI γJ lam hu).trans
    (G.dist_le_diam (connected_iff_ediam_ne_top.mp hconn))

/-- On a connected finite graph with eigenvalue `lam`, the maximum core distance `D_lam` is at most
the diameter `G.diam`. -/
theorem maxCoreDist_le_diam (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    (maxCoreDist G) γA γD γI γJ lam ≤ G.diam :=
  Finset.sup_le fun v _ ↦ (coreDist_le_diam G) γA γD γI γJ lam hconn hlam v

/-- The `i`-th `lam`-core distance layer `V_{lam, i} = {v ∈ V | d_lam(v) = i}`. -/
def coreDistLayer (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i : ℕ) : Set V :=
  {v : V | (coreDist G) γA γD γI γJ lam v = i}

/-- Definitional expansion of `coreDistLayer`. -/
theorem coreDistLayer_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i : ℕ) :
    (coreDistLayer G) γA γD γI γJ lam i = {v : V | (coreDist G) γA γD γI γJ lam v = i} := rfl

/-- Membership characterization of `coreDistLayer`. -/
@[simp, grind =]
theorem mem_coreDistLayer_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (i : ℕ) (v : V) :
    v ∈ (coreDistLayer G) γA γD γI γJ lam i ↔ (coreDist G) γA γD γI γJ lam v = i := Iff.rfl

/-- On a connected graph with eigenvalue `lam`, the zero-distance layer `V_{lam, 0}` coincides with
`G.coreVertices γA γD γI γJ lam`. -/
theorem coreDistLayer_zero_eq (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    (coreDistLayer G) γA γD γI γJ lam 0 = (coreVertices G) γA γD γI γJ lam := by
  ext v
  exact (coreDist_eq_zero_iff G) γA γD γI γJ lam hconn hlam v

/-- On a connected graph with eigenvalue `lam`, every distance layer `V_{lam, i}` with
`i ≤ G.maxCoreDist γA γD γI γJ lam` is nonempty. -/
theorem coreDistLayer_nonempty_of_le (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) {i : ℕ}
    (hi : i ≤ (maxCoreDist G) γA γD γI γJ lam) :
    ((coreDistLayer G) γA γD γI γJ lam i).Nonempty := by
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨w, hw⟩ := (exists_coreDist_eq_maxCoreDist G) γA γD γI γJ lam
  obtain ⟨u, hu, hwu⟩ := (exists_coreDist_eq_dist G) γA γD γI γJ lam hlam w
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w u
  have hp_len : p.length = (maxCoreDist G) γA γD γI γJ lam := hp.trans (hwu.symm.trans hw)
  have hstep : ∀ t k : ℕ, t + k ≤ p.length →
      (coreDist G) γA γD γI γJ lam (p.getVert t) ≤
        (coreDist G) γA γD γI γJ lam (p.getVert (t + k)) + k := by
    intro t k
    induction k generalizing t with
    | zero => intro _; simp
    | succ k ih =>
      intro htk
      have hadj : G.Adj (p.getVert t) (p.getVert (t + 1)) := p.adj_getVert_succ (by omega)
      have h1 := (coreDist_le_add_one_of_adj G) γA γD γI γJ lam hconn hlam hadj
      have h2 := ih (t + 1) (by omega)
      rw [show t + 1 + k = t + (k + 1) by omega] at h2
      omega
  set m : ℕ := (maxCoreDist G) γA γD γI γJ lam - i
  have hm_le : m ≤ p.length := by omega
  have hlo : (maxCoreDist G) γA γD γI γJ lam ≤
      (coreDist G) γA γD γI γJ lam (p.getVert m) + m := by
    have h0 := hstep 0 m (by omega)
    simpa [Walk.getVert_zero, hw] using h0
  have hhi : (coreDist G) γA γD γI γJ lam (p.getVert m) ≤ p.length - m := by
    have h1 := hstep m (p.length - m) (by omega)
    rw [Nat.add_sub_cancel' hm_le, p.getVert_length,
      ((coreDist_eq_zero_iff G) γA γD γI γJ lam hconn hlam u).mpr hu, zero_add] at h1
    exact h1
  refine ⟨p.getVert m, ?_⟩
  rw [mem_coreDistLayer_iff]
  omega

/-- The canonical index map `V → Fin (G.maxCoreDist γA γD γI γJ lam + 1)` sending each vertex
to its `lam`-core distance. -/
noncomputable def cdpIndex (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) :=
  ⟨(coreDist G) γA γD γI γJ lam v,
    Nat.lt_succ_of_le ((coreDist_le_maxCoreDist G) γA γD γI γJ lam v)⟩

/-- Definitional expansion of `cdpIndex`. -/
theorem cdpIndex_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    (cdpIndex G) γA γD γI γJ lam v =
      ⟨(coreDist G) γA γD γI γJ lam v,
        Nat.lt_succ_of_le ((coreDist_le_maxCoreDist G) γA γD γI γJ lam v)⟩ := rfl

/-- The underlying natural number value of `G.cdpIndex γA γD γI γJ lam v` is
`G.coreDist γA γD γI γJ lam v`. -/
@[simp, grind =]
theorem cdpIndex_val (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    ((cdpIndex G) γA γD γI γJ lam v).val = (coreDist G) γA γD γI γJ lam v := rfl

/-- On a connected graph with eigenvalue `lam`, `G.cdpIndex γA γD γI γJ lam` is surjective onto
`Fin (G.maxCoreDist γA γD γI γJ lam + 1)`. -/
theorem cdpIndex_surjective (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    Function.Surjective ((cdpIndex G) γA γD γI γJ lam) := by
  intro i
  obtain ⟨v, hv⟩ :=
    (coreDistLayer_nonempty_of_le G) γA γD γI γJ lam hconn hlam (Nat.lt_succ_iff.mp i.2)
  exact ⟨v, Fin.ext (((mem_coreDistLayer_iff G) γA γD γI γJ lam i.val v).mp hv)⟩

/-- The equivalence relation on `V` equating vertices at equal `lam`-core distance. -/
noncomputable def coreDistSetoid (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] : Setoid V :=
  Setoid.ker ((coreDist G) γA γD γI γJ lam)

/-- Definitional expansion of `coreDistSetoid`. -/
theorem coreDistSetoid_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (coreDistSetoid G) γA γD γI γJ lam = Setoid.ker ((coreDist G) γA γD γI γJ lam) := rfl

/-- Characterization of `coreDistSetoid`: two vertices are related iff they have equal
`lam`-core distance. -/
@[simp]
theorem coreDistSetoid_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) :
    ((coreDistSetoid G) γA γD γI γJ lam).r u v ↔
      (coreDist G) γA γD γI γJ lam u = (coreDist G) γA γD γI γJ lam v := Iff.rfl

/-- The `i`-th layer of the `lam`-core distance partition as a `Finset V`. -/
noncomputable def cdpLayerFinset (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) :
    Finset V :=
  Finset.univ.filter fun v ↦ (coreDist G) γA γD γI γJ lam v = i.val

/-- Definitional expansion of `cdpLayerFinset`. -/
theorem cdpLayerFinset_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) :
    (cdpLayerFinset G) γA γD γI γJ lam i =
      Finset.univ.filter fun v ↦ (coreDist G) γA γD γI γJ lam v = i.val := rfl

/-- Membership characterization of `cdpLayerFinset`. -/
@[simp, grind =]
theorem mem_cdpLayerFinset_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) (v : V) :
    v ∈ (cdpLayerFinset G) γA γD γI γJ lam i ↔ (coreDist G) γA γD γI γJ lam v = i.val := by
  simp [cdpLayerFinset_def]

/-- On a connected graph with eigenvalue `lam`, the `0`-th layer finset coincides as a set with
`G.coreVertices γA γD γI γJ lam`. -/
theorem coe_cdpLayerFinset_zero (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    ((cdpLayerFinset G) γA γD γI γJ lam 0 : Set V) = (coreVertices G) γA γD γI γJ lam := by
  ext v
  simp [(coreDist_eq_zero_iff G) γA γD γI γJ lam hconn hlam v]

/-- On a connected graph with eigenvalue `lam`, the `0`-th layer finset equals
`(G.coreVertices γA γD γI γJ lam).toFinset`. -/
theorem cdpLayerFinset_zero_eq (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Fintype ↑((coreVertices G) γA γD γI γJ lam)]
    (hconn : G.Connected) (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    (cdpLayerFinset G) γA γD γI γJ lam 0 = ((coreVertices G) γA γD γI γJ lam).toFinset := by
  ext v
  simp [(coreDist_eq_zero_iff G) γA γD γI γJ lam hconn hlam v]

/-- On a connected graph with eigenvalue `lam`, the cardinality of the `0`-th layer finset equals
the cardinality `(G.coreVertices γA γD γI γJ lam).ncard` of the `lam`-core vertex set. -/
theorem card_cdpLayerFinset_zero (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    ((cdpLayerFinset G) γA γD γI γJ lam 0).card = ((coreVertices G) γA γD γI γJ lam).ncard := by
  rw [← (coe_cdpLayerFinset_zero G) γA γD γI γJ lam hconn hlam, Set.ncard_coe_finset]

/-- On a connected graph with eigenvalue `lam`, every layer finset
`G.cdpLayerFinset γA γD γI γJ lam i` is nonempty. -/
theorem cdpLayerFinset_nonempty (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) :
    ((cdpLayerFinset G) γA γD γI γJ lam i).Nonempty := by
  obtain ⟨v, hv⟩ := (cdpIndex_surjective G) γA γD γI γJ lam hconn hlam i
  exact ⟨v, ((mem_cdpLayerFinset_iff G) γA γD γI γJ lam i v).mpr
    (by simpa using congrArg Fin.val hv)⟩

/-- On a connected graph with eigenvalue `lam`, the layer finset map `G.cdpLayerFinset` is
injective. -/
theorem cdpLayerFinset_injective (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    Function.Injective ((cdpLayerFinset G) γA γD γI γJ lam) := by
  intro i j hij
  obtain ⟨v, hv⟩ := (cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i
  have hv' : v ∈ (cdpLayerFinset G) γA γD γI γJ lam j := hij ▸ hv
  rw [mem_cdpLayerFinset_iff] at hv hv'
  exact Fin.ext (hv.symm.trans hv')

/-- The `lam`-core distance partition (`lam`-CDP) of `Finset.univ : Finset V`, constructed as the
`Finpartition` induced by `G.coreDistSetoid γA γD γI γJ lam`. -/
noncomputable def cdpFinpartition (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] : Finpartition (Finset.univ : Finset V) := by
  classical exact Finpartition.ofSetoid ((coreDistSetoid G) γA γD γI γJ lam)

/-- Definitional expansion of `cdpFinpartition`. -/
theorem cdpFinpartition_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (cdpFinpartition G) γA γD γI γJ lam =
      @Finpartition.ofSetoid V _ _ ((coreDistSetoid G) γA γD γI γJ lam) (Classical.decRel _) := by
  rfl

private lemma filter_coreDistSetoid_eq_cdpLayerFinset (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (a : V) :
    @Finset.filter V (fun b ↦ ((coreDistSetoid G) γA γD γI γJ lam).r a b)
        (Classical.decRel _ a) Finset.univ =
      (cdpLayerFinset G) γA γD γI γJ lam ((cdpIndex G) γA γD γI γJ lam a) := by
  ext b
  simp [coreDistSetoid_iff, eq_comm]

/-- On a connected graph with eigenvalue `lam`, the blocks of `G.cdpFinpartition` are precisely the
layer finsets `G.cdpLayerFinset γA γD γI γJ lam i` for `i : Fin (D_lam + 1)`. -/
theorem mem_cdpFinpartition_parts_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) (p : Finset V) :
    p ∈ ((cdpFinpartition G) γA γD γI γJ lam).parts ↔
      ∃ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
        p = (cdpLayerFinset G) γA γD γI γJ lam i := by
  rw [cdpFinpartition_def, Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts, Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩
    exact ⟨(cdpIndex G) γA γD γI γJ lam a,
      (filter_coreDistSetoid_eq_cdpLayerFinset G) γA γD γI γJ lam a⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := (cdpIndex_surjective G) γA γD γI γJ lam hconn hlam i
    refine ⟨a, Finset.mem_univ a, ?_⟩
    rw [(filter_coreDistSetoid_eq_cdpLayerFinset G) γA γD γI γJ lam a, ha]

/-- On a connected graph with eigenvalue `lam`, `(G.cdpFinpartition γA γD γI γJ lam).parts` equals
the image of `Finset.univ` under `G.cdpLayerFinset γA γD γI γJ lam`. -/
theorem cdpFinpartition_parts_eq_image (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    ((cdpFinpartition G) γA γD γI γJ lam).parts =
      Finset.univ.image ((cdpLayerFinset G) γA γD γI γJ lam) := by
  ext p
  rw [(mem_cdpFinpartition_parts_iff G) γA γD γI γJ lam hconn hlam p, Finset.mem_image]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi.symm⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- On a connected graph with eigenvalue `lam`, `G.cdpFinpartition γA γD γI γJ lam` has exactly
`G.maxCoreDist γA γD γI γJ lam + 1` blocks. -/
theorem card_cdpFinpartition_parts (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    ((cdpFinpartition G) γA γD γI γJ lam).parts.card = (maxCoreDist G) γA γD γI γJ lam + 1 := by
  rw [(cdpFinpartition_parts_eq_image G) γA γD γI γJ lam hconn hlam,
    Finset.card_image_of_injective _ ((cdpLayerFinset_injective G) γA γD γI γJ lam hconn hlam),
    Finset.card_fin]

/-- On a connected graph with eigenvalue `lam`, the maximum core distance `D_lam` satisfies
`D_lam + |CV_lam| ≤ |V|`. -/
theorem maxCoreDist_add_ncard_coreVertices_le (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    (maxCoreDist G) γA γD γI γJ lam + ((coreVertices G) γA γD γI γJ lam).ncard ≤
      Fintype.card V := by
  have hsum := ((cdpFinpartition G) γA γD γI γJ lam).sum_card_parts
  rw [(cdpFinpartition_parts_eq_image G) γA γD γI γJ lam hconn hlam,
    Finset.sum_image (fun i _ j _ hij ↦
      (cdpLayerFinset_injective G) γA γD γI γJ lam hconn hlam hij),
    Finset.card_univ, Fin.sum_univ_succ,
    (card_cdpLayerFinset_zero G) γA γD γI γJ lam hconn hlam] at hsum
  have hge : (maxCoreDist G) γA γD γI γJ lam ≤
      ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
        ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card := by
    calc (maxCoreDist G) γA γD γI γJ lam
        = ∑ _i : Fin ((maxCoreDist G) γA γD γI γJ lam), 1 := by simp
      _ ≤ ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
            ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card :=
          Finset.sum_le_sum fun i _ ↦
            Finset.card_pos.mpr ((cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i.succ)
  omega

end CoreDistancePartition

/-! ### 5. Concrete Non-Vacuity Witness on `pathGraph 3` -/

section CoreDistanceWitness

/-- The `3`-vertex path graph `pathGraph 3` is connected. -/
theorem connected_pathGraph_three : (pathGraph 3).Connected :=
  connected_pathGraph_add_one 2

private lemma pathGraph_three_eigenvector_zero :
    (univAdjMatrix (pathGraph 3)) 1 0 0 0 *ᵥ (![1, 0, -1] : Fin 3 → ℝ) =
      (0 : ℝ) • ![1, 0, -1] := by
  ext i
  fin_cases i <;>
    simp [univAdjMatrix_adj, adjMatrix_mulVec_apply, neighborFinset_eq_filter, Finset.sum_filter,
      Fin.sum_univ_three, pathGraph_adj]

/-- `0` is an eigenvalue of the adjacency specialization `univAdjMatrix (pathGraph 3) 1 0 0 0`. -/
theorem isRoot_zero_univAdjMatrix_pathGraph_three :
    ((univAdjMatrix (pathGraph 3)) 1 0 0 0).charpoly.IsRoot 0 := by
  rw [charpoly_univAdjMatrix_isRoot_iff_exists_mulVec_eq]
  refine ⟨![1, 0, -1], ?_, pathGraph_three_eigenvector_zero⟩
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- For `pathGraph 3` and adjacency eigenvalue `0`, the `0`-core vertex set is `{0, 2}`. -/
theorem coreVertices_pathGraph_three :
    (coreVertices (pathGraph 3)) 1 0 0 0 0 = ({0, 2} : Set (Fin 3)) := by
  ext v
  simp only [mem_coreVertices_iff, isCoreVertex_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases v
  · constructor
    · intro _; left; rfl
    · intro _; exact ⟨![1, 0, -1], pathGraph_three_eigenvector_zero, by norm_num⟩
  · constructor
    · rintro ⟨x, hx, hx1⟩
      exfalso
      have h0 := congrFun hx 0
      exact hx1 (by simpa [univAdjMatrix_adj, adjMatrix_mulVec_apply, neighborFinset_eq_filter,
        Finset.sum_filter, Fin.sum_univ_three, pathGraph_adj] using h0)
    · rintro (h | h) <;> cases h
  · constructor
    · intro _; right; rfl
    · intro _; exact ⟨![1, 0, -1], pathGraph_three_eigenvector_zero, by norm_num⟩

/-- For `pathGraph 3` and adjacency eigenvalue `0`, the `0`-core-forbidden vertex set is `{1}`. -/
theorem coreForbiddenVertices_pathGraph_three :
    (coreForbiddenVertices (pathGraph 3)) 1 0 0 0 0 = ({1} : Set (Fin 3)) := by
  rw [← compl_coreVertices_eq, coreVertices_pathGraph_three]
  ext v
  fin_cases v <;> simp

/-- For `pathGraph 3` and adjacency eigenvalue `0`, the maximum `0`-core distance is `1`. -/
theorem maxCoreDist_pathGraph_three :
    (maxCoreDist (pathGraph 3)) 1 0 0 0 0 = 1 := by
  have hconn := connected_pathGraph_three
  have hlam := isRoot_zero_univAdjMatrix_pathGraph_three
  have hd0 : (coreDist (pathGraph 3)) 1 0 0 0 0 0 = 0 :=
    ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 0).mpr (by
      rw [coreVertices_pathGraph_three]; simp)
  have hd2 : (coreDist (pathGraph 3)) 1 0 0 0 0 2 = 0 :=
    ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 2).mpr (by
      rw [coreVertices_pathGraph_three]; simp)
  have hd1_le : (coreDist (pathGraph 3)) 1 0 0 0 0 1 ≤ 1 := by
    have hadj : (pathGraph 3).Adj 1 0 := by simp [pathGraph_adj]
    simpa [hd0] using (coreDist_le_add_one_of_adj (pathGraph 3)) 1 0 0 0 0 hconn hlam hadj
  have hd1_ne : (coreDist (pathGraph 3)) 1 0 0 0 0 1 ≠ 0 := by
    intro h0
    have hmem := ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 1).mp h0
    rw [coreVertices_pathGraph_three] at hmem
    simp at hmem
  have hd1 : (coreDist (pathGraph 3)) 1 0 0 0 0 1 = 1 := by omega
  rw [maxCoreDist_def]
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    fin_cases v <;> simp [hd0, hd1, hd2]
  · simpa [hd1] using Finset.le_sup (f := (coreDist (pathGraph 3)) 1 0 0 0 0) (Finset.mem_univ 1)

/-- For `pathGraph 3` and adjacency eigenvalue `0`, the `0`-core distance partition has `2`
blocks (`{0, 2}` and `{1}`). -/
theorem card_cdpFinpartition_parts_pathGraph_three :
    ((cdpFinpartition (pathGraph 3)) 1 0 0 0 0).parts.card = 2 := by
  rw [(card_cdpFinpartition_parts (pathGraph 3)) 1 0 0 0 0
    connected_pathGraph_three isRoot_zero_univAdjMatrix_pathGraph_three,
    maxCoreDist_pathGraph_three]

end CoreDistanceWitness


end Papers.arxiv_2012_04020
