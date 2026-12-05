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

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2012_04020.CoreDistance

/-!
# Orbit Structure of $\lambda$-Core Distance Partitions

Formalization of the automorphism-group orbit theory for universal adjacency matrices and
$\lambda$-core distance partitions ($\lambda$-CDP) of finite simple graphs:

1. **Permutation-matrix commutation**: every graph automorphism $\sigma \in \mathrm{Aut}(G)$ induces
   a permutation matrix $\mathbf{P}_\sigma$ that commutes with $\mathbf{A}$, $\mathbf{D}$,
   $\mathbf{I}$, $\mathbf{J}$, and hence the universal adjacency matrix
   $\mathbf{U} = \gamma_A \mathbf{A} + \gamma_D \mathbf{D} + \gamma_I \mathbf{I} +
   \gamma_J \mathbf{J}$, preserving $\lambda$-eigenspaces under pullback along $\sigma$.
2. **Automorphism orbits and orbital partition**: `autOrbit`,
   `autOrbitSetoid`, and the finite orbital partition `orbitFinpartition`,
   together with their characterization under `IsVertexTransitive`.
3. **Orbit invariance and layer decomposition**: $\lambda$-core vertices are invariant along
   automorphism orbits (`orbsCoreVert`), every vertex of a vertex-transitive graph is
   a $\lambda$-core vertex (`IsVertexTransitive.coreVertices_adj_eq_univ`,
   `IsVertexTransitive.coreVertices_eq_univ`), $CV_\lambda$ is a disjoint union of
   orbits (`exists_orbitParts_coreVertices`), `coreDist` is automorphism-
   and orbit-invariant (`orbitFinpartition_le_cdpFinpartition`), and every layer
   $V_{\lambda, i}$ ($0 \le i \le D_\lambda$) is a nonempty disjoint union of orbits
   (`decompThm`, `decompThm_finset`).
4. **Concrete witnesses**: `cycleGraph 4` at $\lambda = 0$ for $\mathbf{A}$ is vertex-transitive
   and all-core; `pathGraph 3` at $\lambda = 0$ for $\mathbf{A}$ has orbital partition
   $\{\{0, 2\}, \{1\}\}$ matching $V_{0, 0}$ and $V_{0, 1}$.

## Main declarations

- **Permutation-matrix commutation and eigenspace invariance**:
  `permMatrix_mul_adjMatrix`, `adjMatrix_mul_permMatrix`,
  `adjMatrix_commute_permMatrix`, `permMatrix_mul_degMatrix`,
  `degMatrix_mul_permMatrix`, `degMatrix_commute_permMatrix`,
  `permMatrix_mul_allOnesMatrix`, `allOnesMatrix_mul_permMatrix`,
  `allOnesMatrix_commute_permMatrix`, `univAdjMatrix_commute_permMatrix`,
  `univAdjMatrix_mulVec_comp_aut`, `comp_aut_mem_univEigenspace_iff`.
- **Automorphism orbits and orbital partition**: `autOrbit`,
  `autOrbit_def`, `mem_autOrbit_iff`, `mem_autOrbit_self`,
  `mem_autOrbit_symm`, `mem_autOrbit_trans`,
  `autOrbit_eq_iff`, `autOrbit_map_aut`, `autOrbitSetoid`,
  `autOrbitSetoid_def`, `autOrbitSetoid_iff`,
  `orbitFinpartition`, `orbitFinpartition_def`,
  `mem_part_orbitFinpartition_iff`, `coe_orbitFinpartition_part`,
  `orbitFinpartition_part_eq_toFinset`, `mem_orbitFinpartition_parts_iff`,
  `mem_orbitFinpartition_parts_iff_coe`, `mem_autOrbit_of_mem_parts`,
  `isVertexTransitive_iff_forall_autOrbit_eq_univ`,
  `IsVertexTransitive.autOrbit_eq_univ`,
  `IsVertexTransitive.orbitFinpartition_eq_top`.
- **Orbit structure of $\lambda$-core vertices and $\lambda$-CDP**:
  `isCoreVertex_map_aut_iff`, `isCoreVertex_of_mem_autOrbit`,
  `isCoreVertex_iff_of_mem_autOrbit`, `orbsCoreVert`,
  `IsVertexTransitive.isCoreVertex_univAdjMatrix`,
  `IsVertexTransitive.coreVertices_eq_univ`,
  `IsVertexTransitive.isCoreVertex_adj`,
  `IsVertexTransitive.coreVertices_adj_eq_univ`,
  `all_isCoreVertex_or_all_not_isCoreVertex_of_mem_parts`,
  `exists_orbitParts_coreVertices`, `coreDist_map_aut`,
  `coreDist_eq_of_mem_autOrbit`, `orbitFinpartition_le_cdpFinpartition`,
  `decompThm`, `decompThm_finset`.
- **Concrete witnesses**: `isRoot_zero_adjMatrix_cycleGraph_four`,
  `isCoreVertex_cycleGraph_four_zero`,
  `coreVertices_cycleGraph_four_zero`,
  `orbitFinpartition_cycleGraph_four`,
  `autOrbit_pathGraph_three_zero`, `autOrbit_pathGraph_three_one`,
  `autOrbit_pathGraph_three_two`,
  `orbitFinpartition_parts_pathGraph_three`,
  `coreDistLayer_pathGraph_three_zero`,
  `coreDistLayer_pathGraph_three_one`,
  `orbitFinpartition_pathGraph_three_eq_cdpFinpartition`.

## Source correspondence

Corresponds to `main.tex`, Section 2.1
(`$\lambda$--Core Distance Partitions and Orbit Structure`, lines 123–168):
- Orbital partition $\Pi$ and vertex-transitivity: `autOrbit`,
  `autOrbitSetoid`, `orbitFinpartition`,
  `IsVertexTransitive.orbitFinpartition_eq_top`.
- Commutation of $\mathbf{P}_\sigma$ with $\mathbf{A}, \mathbf{D}, \mathbf{I}, \mathbf{J},
  \mathbf{U}$: `adjMatrix_commute_permMatrix`,
  `degMatrix_commute_permMatrix`, `allOnesMatrix_commute_permMatrix`,
  `univAdjMatrix_commute_permMatrix`.
- Proposition `\label{VertTransitiveCore}`: `IsVertexTransitive.isCoreVertex_adj`,
  `IsVertexTransitive.coreVertices_adj_eq_univ`,
  `IsVertexTransitive.isCoreVertex_univAdjMatrix`,
  `IsVertexTransitive.coreVertices_eq_univ`.
- Proposition `\label{orbsCoreVert}`: `orbsCoreVert`,
  `isCoreVertex_map_aut_iff`, `isCoreVertex_of_mem_autOrbit` (without the
  redundant spectral-membership hypothesis, since a $\lambda$-core vertex already supplies a
  nonzero $\lambda$-eigenvector).
- Remark `\label{cv_orbs}`: `all_isCoreVertex_or_all_not_isCoreVertex_of_mem_parts`,
  `exists_orbitParts_coreVertices`.
- Theorem `\label{decompThm}`: `coreDist_map_aut`,
  `coreDist_eq_of_mem_autOrbit`, `orbitFinpartition_le_cdpFinpartition`,
  `decompThm`, `decompThm_finset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_04020

open SimpleGraph Matrix Finpartition

open scoped Matrix Polynomial


/-! ### 1. Permutation-Matrix Commutation for Graph Automorphisms -/

section PermMatrixCommute

variable {V : Type*}

/-- Multiplying the permutation matrix of an automorphism `σ : G ≃g G` on the left of
`G.adjMatrix R` permutes its rows by `σ`. -/
theorem permMatrix_mul_adjMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NonAssocSemiring R] (σ : G ≃g G) :
    Equiv.Perm.permMatrix R σ.toEquiv * G.adjMatrix R = (G.adjMatrix R).submatrix σ id :=
  PEquiv.toMatrix_toPEquiv_mul σ.toEquiv (G.adjMatrix R)

/-- Multiplying the permutation matrix of an automorphism `σ : G ≃g G` on the right of
`G.adjMatrix R` permutes its columns by `σ.symm`. -/
theorem adjMatrix_mul_permMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NonAssocSemiring R] (σ : G ≃g G) :
    G.adjMatrix R * Equiv.Perm.permMatrix R σ.toEquiv = (G.adjMatrix R).submatrix id σ.symm :=
  PEquiv.mul_toMatrix_toPEquiv (G.adjMatrix R) σ.toEquiv

/-- The permutation matrix of any graph automorphism `σ : G ≃g G` commutes with `G.adjMatrix R`. -/
theorem adjMatrix_commute_permMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NonAssocSemiring R] (σ : G ≃g G) :
    Equiv.Perm.permMatrix R σ.toEquiv * G.adjMatrix R =
      G.adjMatrix R * Equiv.Perm.permMatrix R σ.toEquiv := by
  rw [(permMatrix_mul_adjMatrix G) R σ, (adjMatrix_mul_permMatrix G) R σ]
  ext u v
  have hadj : G.Adj (σ u) v ↔ G.Adj u (σ.symm v) := by
    simpa using σ.map_adj_iff (v := u) (w := σ.symm v)
  simp [Matrix.submatrix_apply, adjMatrix_apply, hadj]

/-- Multiplying the permutation matrix of an automorphism `σ : G ≃g G` on the left of
`G.degMatrix R` permutes its rows by `σ`. -/
theorem permMatrix_mul_degMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NonAssocSemiring R] (σ : G ≃g G) :
    Equiv.Perm.permMatrix R σ.toEquiv * G.degMatrix R = (G.degMatrix R).submatrix σ id :=
  PEquiv.toMatrix_toPEquiv_mul σ.toEquiv (G.degMatrix R)

/-- Multiplying the permutation matrix of an automorphism `σ : G ≃g G` on the right of
`G.degMatrix R` permutes its columns by `σ.symm`. -/
theorem degMatrix_mul_permMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NonAssocSemiring R] (σ : G ≃g G) :
    G.degMatrix R * Equiv.Perm.permMatrix R σ.toEquiv = (G.degMatrix R).submatrix id σ.symm :=
  PEquiv.mul_toMatrix_toPEquiv (G.degMatrix R) σ.toEquiv

/-- The permutation matrix of any graph automorphism `σ : G ≃g G` commutes with `G.degMatrix R`. -/
theorem degMatrix_commute_permMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NonAssocSemiring R] (σ : G ≃g G) :
    Equiv.Perm.permMatrix R σ.toEquiv * G.degMatrix R =
      G.degMatrix R * Equiv.Perm.permMatrix R σ.toEquiv := by
  rw [(permMatrix_mul_degMatrix G) R σ, (degMatrix_mul_permMatrix G) R σ]
  ext u v
  simp only [Matrix.submatrix_apply, id_eq, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    σ.degree_eq u]
  by_cases huv : σ u = v
  · have huv' : u = σ.symm v := huv ▸ (σ.symm_apply_apply u).symm
    simp [huv']
  · have huv' : u ≠ σ.symm v := fun h ↦ huv (by simp [h])
    simp [huv, huv']

/-- Left-multiplying the all-ones matrix `allOnesMatrix V R` by the permutation matrix
of `σ : G ≃g G` leaves it unchanged. -/
theorem permMatrix_mul_allOnesMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (σ : G ≃g G) :
    Equiv.Perm.permMatrix R σ.toEquiv * allOnesMatrix V R = allOnesMatrix V R := by
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext u v
  simp [allOnesMatrix_apply]

/-- Right-multiplying the all-ones matrix `allOnesMatrix V R` by the permutation matrix
of `σ : G ≃g G` leaves it unchanged. -/
theorem allOnesMatrix_mul_permMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (σ : G ≃g G) :
    allOnesMatrix V R * Equiv.Perm.permMatrix R σ.toEquiv = allOnesMatrix V R := by
  rw [PEquiv.mul_toMatrix_toPEquiv]
  ext u v
  simp [allOnesMatrix_apply]

/-- The permutation matrix of any graph automorphism `σ : G ≃g G` commutes with
`allOnesMatrix V R`. -/
theorem allOnesMatrix_commute_permMatrix (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [NonAssocSemiring R] (σ : G ≃g G) :
    Equiv.Perm.permMatrix R σ.toEquiv * allOnesMatrix V R =
      allOnesMatrix V R * Equiv.Perm.permMatrix R σ.toEquiv :=
  ((permMatrix_mul_allOnesMatrix G) R σ).trans ((allOnesMatrix_mul_permMatrix G) R σ).symm

/-- The permutation matrix of any graph automorphism `σ : G ≃g G` commutes with the universal
adjacency matrix `G.univAdjMatrix γA γD γI γJ`. -/
theorem univAdjMatrix_commute_permMatrix (G : SimpleGraph V) (γA γD γI γJ : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (σ : G ≃g G) :
    Equiv.Perm.permMatrix ℝ σ.toEquiv * (univAdjMatrix G) γA γD γI γJ =
      (univAdjMatrix G) γA γD γI γJ * Equiv.Perm.permMatrix ℝ σ.toEquiv := by
  rw [(univAdjMatrix_def G) γA γD γI γJ]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  rw [(adjMatrix_commute_permMatrix G) ℝ σ, (degMatrix_commute_permMatrix G) ℝ σ,
    (allOnesMatrix_commute_permMatrix G) ℝ σ]

/-- Action of `G.univAdjMatrix γA γD γI γJ` commutes with precomposition by any graph automorphism
`σ : G ≃g G`. -/
theorem univAdjMatrix_mulVec_comp_aut (G : SimpleGraph V) (γA γD γI γJ : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (σ : G ≃g G) (x : V → ℝ) :
    (univAdjMatrix G) γA γD γI γJ *ᵥ (x ∘ σ) = ((univAdjMatrix G) γA γD γI γJ *ᵥ x) ∘ σ := by
  have hperm : x ∘ σ = Equiv.Perm.permMatrix ℝ σ.toEquiv *ᵥ x :=
    (Matrix.permMatrix_mulVec (R := ℝ) σ.toEquiv).symm
  have hperm' : ((univAdjMatrix G) γA γD γI γJ *ᵥ x) ∘ σ =
      Equiv.Perm.permMatrix ℝ σ.toEquiv *ᵥ ((univAdjMatrix G) γA γD γI γJ *ᵥ x) :=
    (Matrix.permMatrix_mulVec (R := ℝ) σ.toEquiv).symm
  rw [hperm, hperm', Matrix.mulVec_mulVec, ← (univAdjMatrix_commute_permMatrix G) γA γD γI γJ σ,
    ← Matrix.mulVec_mulVec]

/-- Precomposition by a graph automorphism `σ : G ≃g G` preserves membership in the universal
eigenspace `G.univEigenspace γA γD γI γJ lam`. -/
theorem comp_aut_mem_univEigenspace_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (σ : G ≃g G) (x : V → ℝ) :
    x ∘ σ ∈ (univEigenspace G) γA γD γI γJ lam ↔ x ∈ (univEigenspace G) γA γD γI γJ lam := by
  have hfwd : ∀ (τ : G ≃g G) (y : V → ℝ),
      y ∈ (univEigenspace G) γA γD γI γJ lam → y ∘ τ ∈ (univEigenspace G) γA γD γI γJ lam := by
    intro τ y hy
    rw [mem_univEigenspace_iff] at hy ⊢
    rw [(univAdjMatrix_mulVec_comp_aut G) γA γD γI γJ τ y, hy]
    rfl
  refine ⟨fun h ↦ ?_, hfwd σ x⟩
  have hback := hfwd σ.symm (x ∘ σ) h
  have hid : (x ∘ σ) ∘ σ.symm = x := by ext v; simp
  rwa [hid] at hback

end PermMatrixCommute

/-! ### 2. Automorphism Orbits and the Orbital Partition -/

section AutOrbit

variable {V : Type*}

/-- The automorphism orbit `{w : V | ∃ σ : G ≃g G, σ v = w}` of a vertex `v` under the action of
`G ≃g G`. -/
def autOrbit (G : SimpleGraph V) (v : V) : Set V :=
  MulAction.orbit (G ≃g G) v

/-- Definitional expansion of `autOrbit`. -/
theorem autOrbit_def (G : SimpleGraph V) (v : V) :
    (autOrbit G) v = MulAction.orbit (G ≃g G) v := rfl

/-- Membership characterization of `autOrbit`. -/
@[simp, grind =]
theorem mem_autOrbit_iff (G : SimpleGraph V) (u v : V) :
    v ∈ (autOrbit G) u ↔ ∃ σ : G ≃g G, σ u = v := by
  rw [autOrbit_def, MulAction.mem_orbit_iff]
  rfl

/-- Every vertex belongs to its own automorphism orbit. -/
theorem mem_autOrbit_self (G : SimpleGraph V) (v : V) : v ∈ (autOrbit G) v :=
  MulAction.mem_orbit_self v

/-- Belonging to the same automorphism orbit is symmetric. -/
theorem mem_autOrbit_symm (G : SimpleGraph V) {u v : V} :
    u ∈ (autOrbit G) v ↔ v ∈ (autOrbit G) u :=
  MulAction.mem_orbit_symm

/-- Automorphism-orbit membership is transitive. -/
theorem mem_autOrbit_trans (G : SimpleGraph V) {u v w : V}
    (huv : u ∈ (autOrbit G) v) (hvw : v ∈ (autOrbit G) w) :
    u ∈ (autOrbit G) w :=
  MulAction.mem_orbit_trans huv hvw

/-- Two vertices generate the same automorphism orbit if and only if one lies in the orbit of the
other. -/
theorem autOrbit_eq_iff (G : SimpleGraph V) {u v : V} :
    (autOrbit G) u = (autOrbit G) v ↔ u ∈ (autOrbit G) v :=
  MulAction.orbit_eq_iff

/-- Applying a graph automorphism `σ : G ≃g G` preserves the automorphism orbit of a vertex. -/
@[simp]
theorem autOrbit_map_aut (G : SimpleGraph V) (σ : G ≃g G) (v : V) :
    (autOrbit G) (σ v) = (autOrbit G) v :=
  MulAction.orbit_smul σ v

/-- The equivalence relation on `V` equating vertices in the same automorphism orbit of `G`. -/
def autOrbitSetoid (G : SimpleGraph V) : Setoid V :=
  MulAction.orbitRel (G ≃g G) V

/-- Definitional expansion of `autOrbitSetoid`. -/
theorem autOrbitSetoid_def (G : SimpleGraph V) :
    (autOrbitSetoid G) = MulAction.orbitRel (G ≃g G) V := rfl

/-- Characterization of `autOrbitSetoid`: two vertices are related iff the first lies
in the automorphism orbit of the second. -/
@[simp]
theorem autOrbitSetoid_iff (G : SimpleGraph V) (u v : V) :
    (autOrbitSetoid G).r u v ↔ u ∈ (autOrbit G) v := Iff.rfl

/-- The orbital partition of a finite simple graph `G` as a `Finpartition (Finset.univ : Finset V)`
induced by `G.autOrbitSetoid`. -/
noncomputable def orbitFinpartition (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    Finpartition (Finset.univ : Finset V) := by
  classical exact Finpartition.ofSetoid (autOrbitSetoid G)

/-- Definitional expansion of `orbitFinpartition`. -/
theorem orbitFinpartition_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    (orbitFinpartition G) =
      @Finpartition.ofSetoid V _ _ (autOrbitSetoid G) (Classical.decRel _) := rfl

/-- Membership in the `v`-part of `G.orbitFinpartition` coincides with membership in `G.autOrbit v`.
-/
@[simp, grind =]
theorem mem_part_orbitFinpartition_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (u v : V) :
    u ∈ (orbitFinpartition G).part v ↔ u ∈ (autOrbit G) v := by
  rw [orbitFinpartition_def,
    @Finpartition.mem_part_ofSetoid_iff_rel V _ v _ (autOrbitSetoid G) (Classical.decRel _) u,
    autOrbitSetoid_iff, (mem_autOrbit_symm G)]

/-- As a set, the `v`-part of `G.orbitFinpartition` equals `G.autOrbit v`. -/
@[simp]
theorem coe_orbitFinpartition_part (G : SimpleGraph V) [Fintype V] [DecidableEq V] (v : V) :
    ((orbitFinpartition G).part v : Set V) = (autOrbit G) v := by
  ext u
  simp

/-- The `v`-part of `G.orbitFinpartition` equals `(G.autOrbit v).toFinset`. -/
theorem orbitFinpartition_part_eq_toFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (v : V) [Fintype ↑((autOrbit G) v)] :
    (orbitFinpartition G).part v = ((autOrbit G) v).toFinset := by
  ext u
  simp

/-- Characterization of the parts of `G.orbitFinpartition` via `Finpartition.part`. -/
theorem mem_orbitFinpartition_parts_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (p : Finset V) :
    p ∈ (orbitFinpartition G).parts ↔ ∃ v : V, p = (orbitFinpartition G).part v := by
  constructor
  · intro hp
    obtain ⟨v, hv⟩ := (orbitFinpartition G).nonempty_of_mem_parts hp
    exact ⟨v, ((orbitFinpartition G).part_eq_of_mem hp hv).symm⟩
  · rintro ⟨v, rfl⟩
    exact ((orbitFinpartition G).part_mem).mpr (Finset.mem_univ v)

/-- Characterization of the parts of `G.orbitFinpartition` as coerced automorphism orbits. -/
theorem mem_orbitFinpartition_parts_iff_coe (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (p : Finset V) :
    p ∈ (orbitFinpartition G).parts ↔ ∃ v : V, (p : Set V) = (autOrbit G) v := by
  rw [(mem_orbitFinpartition_parts_iff G) p]
  refine exists_congr fun v ↦ ?_
  rw [← (coe_orbitFinpartition_part G) v, Finset.coe_inj]

/-- Two vertices lying in the same part of `G.orbitFinpartition` belong to each other's
automorphism orbit. -/
theorem mem_autOrbit_of_mem_parts (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    {p : Finset V} (hp : p ∈ (orbitFinpartition G).parts) {u v : V} (hu : u ∈ p) (hv : v ∈ p) :
    v ∈ (autOrbit G) u := by
  have hpart : (orbitFinpartition G).part u = p := (orbitFinpartition G).part_eq_of_mem hp hu
  rw [← (mem_part_orbitFinpartition_iff G) v u, hpart]
  exact hv

/-- A graph `G` is vertex-transitive if and only if every automorphism orbit equals `Set.univ`. -/
theorem isVertexTransitive_iff_forall_autOrbit_eq_univ (G : SimpleGraph V) :
    G.IsVertexTransitive ↔ ∀ v : V, (autOrbit G) v = Set.univ := by
  rw [isVertexTransitive_iff]
  refine forall_congr' fun v ↦ ?_
  rw [Set.eq_univ_iff_forall]
  exact forall_congr' fun w ↦ ((mem_autOrbit_iff G) v w).symm

/-- Every automorphism orbit of a vertex-transitive graph equals `Set.univ`. -/
theorem IsVertexTransitive.autOrbit_eq_univ {G : SimpleGraph V} (hvt : G.IsVertexTransitive)
    (v : V) :
    (autOrbit G) v = Set.univ :=
  (isVertexTransitive_iff_forall_autOrbit_eq_univ G).mp hvt v

/-- On a finite vertex type, the orbital partition of a vertex-transitive graph is the indiscrete
top partition `⊤`. -/
theorem IsVertexTransitive.orbitFinpartition_eq_top {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) [Fintype V] [DecidableEq V] :
    (orbitFinpartition G) = ⊤ := by
  classical
  refine le_antisymm le_top fun p hp ↦ ?_
  rcases isEmpty_or_nonempty V with hEmpty | ⟨⟨v⟩⟩
  · have huniv : (Finset.univ : Finset V) = ⊥ := Finset.univ_eq_empty
    have hparts : (⊤ : Finpartition (Finset.univ : Finset V)).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.mpr huniv
    rw [hparts] at hp
    exact False.elim (Finset.notMem_empty p hp)
  · have hp_eq : p = Finset.univ := by
      have hsub := Finpartition.parts_top_subset (Finset.univ : Finset V) hp
      rw [Finset.mem_singleton] at hsub
      exact hsub
    have hpart_v : (orbitFinpartition G).part v = Finset.univ := by
      ext u
      simp [(IsVertexTransitive.autOrbit_eq_univ hvt) v]
    have hp_part : p = (orbitFinpartition G).part v := hp_eq.trans hpart_v.symm
    rw [hp_part]
    exact ⟨(orbitFinpartition G).part v,
      ((orbitFinpartition G).part_mem).mpr (Finset.mem_univ v), le_rfl⟩

end AutOrbit

/-! ### 3. Core-Vertex Orbit Invariance and Layer Decomposition -/

section OrbitCoreStructure

variable {V : Type*}

/-- Graph automorphisms preserve $\lambda$-core vertices of `G.univAdjMatrix γA γD γI γJ`. -/
theorem isCoreVertex_map_aut_iff (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (σ : G ≃g G) (v : V) :
    (IsCoreVertex G) γA γD γI γJ lam (σ v) ↔ (IsCoreVertex G) γA γD γI γJ lam v := by
  have hfwd : ∀ (τ : G ≃g G) (w : V),
      (IsCoreVertex G) γA γD γI γJ lam w → (IsCoreVertex G) γA γD γI γJ lam (τ w) := by
    intro τ w hw
    rw [isCoreVertex_iff_mem_univEigenspace] at hw ⊢
    obtain ⟨x, hx, hxw⟩ := hw
    refine ⟨x ∘ τ.symm, ((comp_aut_mem_univEigenspace_iff G) γA γD γI γJ lam τ.symm x).mpr hx, ?_⟩
    simpa using hxw
  exact ⟨fun h ↦ by simpa using hfwd σ.symm (σ v) h, hfwd σ v⟩

/-- Being a $\lambda$-core vertex transfers along automorphism orbits. -/
theorem isCoreVertex_of_mem_autOrbit (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {u v : V} (huv : v ∈ (autOrbit G) u)
    (hu : (IsCoreVertex G) γA γD γI γJ lam u) :
    (IsCoreVertex G) γA γD γI γJ lam v := by
  obtain ⟨σ, rfl⟩ := ((mem_autOrbit_iff G) u v).mp huv
  exact ((isCoreVertex_map_aut_iff G) γA γD γI γJ lam σ u).mpr hu

/-- Two vertices in the same automorphism orbit are $\lambda$-core vertices together. -/
theorem isCoreVertex_iff_of_mem_autOrbit (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {u v : V} (huv : v ∈ (autOrbit G) u) :
    (IsCoreVertex G) γA γD γI γJ lam v ↔ (IsCoreVertex G) γA γD γI γJ lam u :=
  ⟨fun hv ↦ (isCoreVertex_of_mem_autOrbit G) γA γD γI γJ lam ((mem_autOrbit_symm G).mp huv) hv,
    (isCoreVertex_of_mem_autOrbit G) γA γD γI γJ lam huv⟩

/-- If two vertices `u` and `v` lie in the same orbit `p ∈ G.orbitFinpartition.parts` and `u` is a
`lam`-core vertex of `G.univAdjMatrix γA γD γI γJ`, then `v` is also a `lam`-core vertex. -/
theorem orbsCoreVert (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p : Finset V} (hp : p ∈ (orbitFinpartition G).parts)
    {u v : V} (hu : u ∈ p) (hv : v ∈ p) (hcore : (IsCoreVertex G) γA γD γI γJ lam u) :
    (IsCoreVertex G) γA γD γI γJ lam v :=
  (isCoreVertex_of_mem_autOrbit G) γA γD γI γJ lam ((mem_autOrbit_of_mem_parts G) hp hu hv) hcore

/-- On a vertex-transitive finite graph, every real root `lam` of
`(G.univAdjMatrix γA γD γI γJ).charpoly` makes every vertex a `lam`-core vertex. -/
theorem IsVertexTransitive.isCoreVertex_univAdjMatrix {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) (v : V) :
    (IsCoreVertex G) γA γD γI γJ lam v := by
  obtain ⟨u, hu⟩ := (exists_isCoreVertex_of_isRoot G) γA γD γI γJ lam hlam
  obtain ⟨σ, hσ⟩ := hvt u v
  rw [← hσ]
  exact ((isCoreVertex_map_aut_iff G) γA γD γI γJ lam σ u).mpr hu

/-- On a vertex-transitive finite graph, every real root `lam` of
`(G.univAdjMatrix γA γD γI γJ).charpoly` has `G.coreVertices γA γD γI γJ lam = Set.univ`. -/
theorem IsVertexTransitive.coreVertices_eq_univ {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    (coreVertices G) γA γD γI γJ lam = Set.univ := by
  ext v
  simp only [mem_coreVertices_iff, Set.mem_univ, iff_true]
  exact (IsVertexTransitive.isCoreVertex_univAdjMatrix hvt) γA γD γI γJ lam hlam v

/-- On a vertex-transitive finite graph, every real root `lam` of `(G.adjMatrix ℝ).charpoly`
makes every vertex an adjacency `lam`-core vertex. -/
theorem IsVertexTransitive.isCoreVertex_adj {G : SimpleGraph V} (hvt : G.IsVertexTransitive)
    (lam : ℝ) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : (G.adjMatrix ℝ).charpoly.IsRoot lam) (v : V) :
    (IsCoreVertex G) 1 0 0 0 lam v := by
  rw [← (univAdjMatrix_adj G)] at hlam
  exact (IsVertexTransitive.isCoreVertex_univAdjMatrix hvt) 1 0 0 0 lam hlam v

/-- On a vertex-transitive finite graph, every real root `lam` of `(G.adjMatrix ℝ).charpoly`
has `G.coreVertices 1 0 0 0 lam = Set.univ`. -/
theorem IsVertexTransitive.coreVertices_adj_eq_univ {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (lam : ℝ) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : (G.adjMatrix ℝ).charpoly.IsRoot lam) :
    (coreVertices G) 1 0 0 0 lam = Set.univ := by
  rw [← (univAdjMatrix_adj G)] at hlam
  exact (IsVertexTransitive.coreVertices_eq_univ hvt) 1 0 0 0 lam hlam

/-- Within any orbit `p ∈ G.orbitFinpartition.parts`, either all vertices are `lam`-core or all
vertices are `lam`-core-forbidden. -/
theorem all_isCoreVertex_or_all_not_isCoreVertex_of_mem_parts (G : SimpleGraph V)
    (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {p : Finset V} (hp : p ∈ (orbitFinpartition G).parts) :
    (∀ v ∈ p, (IsCoreVertex G) γA γD γI γJ lam v) ∨
      (∀ v ∈ p, ¬ (IsCoreVertex G) γA γD γI γJ lam v) := by
  by_cases h : ∃ u ∈ p, (IsCoreVertex G) γA γD γI γJ lam u
  · obtain ⟨u, hu, hcore⟩ := h
    exact Or.inl fun v hv ↦ (orbsCoreVert G) γA γD γI γJ lam hp hu hv hcore
  · push Not at h
    exact Or.inr h

private lemma exists_orbitParts_of_orbitInvariant [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Set V}
    (hinv : ∀ ⦃u v : V⦄, v ∈ (autOrbit G) u → u ∈ A → v ∈ A) :
    ∃ S ⊆ (orbitFinpartition G).parts,
      (S : Set (Finset V)).PairwiseDisjoint id ∧
      A = ⋃ p ∈ S, (p : Set V) ∧
      (A.Nonempty → S.Nonempty) := by
  classical
  let S : Finset (Finset V) := (orbitFinpartition G).parts.filter fun p ↦ ∀ v ∈ p, v ∈ A
  refine ⟨S, Finset.filter_subset _ _,
    (orbitFinpartition G).disjoint.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
    ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, exists_prop, S]
    constructor
    · intro hv
      refine ⟨(orbitFinpartition G).part v,
        ⟨((orbitFinpartition G).part_mem).mpr (Finset.mem_univ v), fun w hw ↦ ?_⟩, ?_⟩
      · exact hinv (((mem_part_orbitFinpartition_iff G) w v).mp hw) hv
      · simp
    · rintro ⟨p, ⟨_, hpA⟩, hvp⟩
      exact hpA v hvp
  · rintro ⟨v, hv⟩
    refine ⟨(orbitFinpartition G).part v, Finset.mem_filter.mpr
      ⟨((orbitFinpartition G).part_mem).mpr (Finset.mem_univ v), fun w hw ↦ ?_⟩⟩
    exact hinv (((mem_part_orbitFinpartition_iff G) w v).mp hw) hv

/-- The `lam`-core vertex set `G.coreVertices γA γD γI γJ lam` is a pairwise disjoint union of
orbits from `G.orbitFinpartition.parts`. -/
theorem exists_orbitParts_coreVertices (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    ∃ S ⊆ (orbitFinpartition G).parts,
      (S : Set (Finset V)).PairwiseDisjoint id ∧
      (coreVertices G) γA γD γI γJ lam = ⋃ p ∈ S, (p : Set V) := by
  obtain ⟨S, hSsub, hSdisj, hSeq, _⟩ :=
    exists_orbitParts_of_orbitInvariant (G := G) (A := (coreVertices G) γA γD γI γJ lam)
      fun u v huv hu ↦ by
        rw [mem_coreVertices_iff] at hu ⊢
        exact (isCoreVertex_of_mem_autOrbit G) γA γD γI γJ lam huv hu
  exact ⟨S, hSsub, hSdisj, hSeq⟩

/-- Every graph automorphism `σ : G ≃g G` preserves `G.coreDist γA γD γI γJ lam`. -/
@[simp]
theorem coreDist_map_aut (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (σ : G ≃g G) (v : V) :
    (coreDist G) γA γD γI γJ lam (σ v) = (coreDist G) γA γD γI γJ lam v := by
  rw [coreDist_def, coreDist_def]
  congr 1
  ext d
  simp only [Set.mem_image, mem_coreVertices_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨σ.symm u, ?_, ?_⟩
    · exact ((isCoreVertex_map_aut_iff G) γA γD γI γJ lam σ (σ.symm u)).mp (by simpa using hu)
    · simpa using (σ.dist_eq v (σ.symm u)).symm
  · rintro ⟨u, hu, rfl⟩
    exact ⟨σ u, ((isCoreVertex_map_aut_iff G) γA γD γI γJ lam σ u).mpr hu, σ.dist_eq v u⟩

/-- Vertices in the same automorphism orbit have equal `lam`-core distance. -/
theorem coreDist_eq_of_mem_autOrbit (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {u v : V} (huv : v ∈ (autOrbit G) u) :
    (coreDist G) γA γD γI γJ lam v = (coreDist G) γA γD γI γJ lam u := by
  obtain ⟨σ, rfl⟩ := ((mem_autOrbit_iff G) u v).mp huv
  exact (coreDist_map_aut G) γA γD γI γJ lam σ u

/-- The orbital partition refines the `lam`-core distance partition:
`G.orbitFinpartition ≤ G.cdpFinpartition γA γD γI γJ lam`. -/
theorem orbitFinpartition_le_cdpFinpartition (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (orbitFinpartition G) ≤ (cdpFinpartition G) γA γD γI γJ lam := by
  intro p hp
  obtain ⟨v, hv⟩ := (orbitFinpartition G).nonempty_of_mem_parts hp
  refine ⟨((cdpFinpartition G) γA γD γI γJ lam).part v,
    (((cdpFinpartition G) γA γD γI γJ lam).part_mem).mpr (Finset.mem_univ v), fun u hu ↦ ?_⟩
  rw [cdpFinpartition_def,
    @Finpartition.mem_part_ofSetoid_iff_rel V _ v _ ((coreDistSetoid G) γA γD γI γJ lam)
      (Classical.decRel _) u,
    coreDistSetoid_iff]
  exact ((coreDist_eq_of_mem_autOrbit G) γA γD γI γJ lam
    ((mem_autOrbit_of_mem_parts G) hp hv hu)).symm

/-- On a connected graph with eigenvalue `lam` of `G.univAdjMatrix γA γD γI γJ`, every layer
`G.coreDistLayer γA γD γI γJ lam i` (`i ≤ G.maxCoreDist γA γD γI γJ lam`) is a nonempty
pairwise disjoint union of orbits from `G.orbitFinpartition.parts`. -/
theorem decompThm (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) {i : ℕ}
    (hi : i ≤ (maxCoreDist G) γA γD γI γJ lam) :
    ∃ S : Finset (Finset V),
      S.Nonempty ∧
      S ⊆ (orbitFinpartition G).parts ∧
      (S : Set (Finset V)).PairwiseDisjoint id ∧
      (coreDistLayer G) γA γD γI γJ lam i = ⋃ p ∈ S, (p : Set V) := by
  obtain ⟨S, hSsub, hSdisj, hSeq, hSne⟩ :=
    exists_orbitParts_of_orbitInvariant (G := G) (A := (coreDistLayer G) γA γD γI γJ lam i)
      fun u v huv hu ↦ by
        rw [mem_coreDistLayer_iff] at hu ⊢
        rw [(coreDist_eq_of_mem_autOrbit G) γA γD γI γJ lam huv, hu]
  exact ⟨S, hSne ((coreDistLayer_nonempty_of_le G) γA γD γI γJ lam hconn hlam hi), hSsub, hSdisj,
    hSeq⟩

/-- Finset-layer form of `decompThm`: on a connected graph with eigenvalue `lam`, every
`G.cdpLayerFinset γA γD γI γJ lam i` equals `S.biUnion id` for a nonempty pairwise disjoint
subcollection `S ⊆ G.orbitFinpartition.parts`. -/
theorem decompThm_finset (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) :
    ∃ S : Finset (Finset V),
      S.Nonempty ∧
      S ⊆ (orbitFinpartition G).parts ∧
      (S : Set (Finset V)).PairwiseDisjoint id ∧
      (cdpLayerFinset G) γA γD γI γJ lam i = S.biUnion id := by
  obtain ⟨S, hSne, hSsub, hSdisj, hSeq⟩ :=
    (decompThm G) γA γD γI γJ lam hconn hlam (Nat.lt_succ_iff.mp i.2)
  refine ⟨S, hSne, hSsub, hSdisj, ?_⟩
  apply Finset.coe_injective
  have hcoe : ((cdpLayerFinset G) γA γD γI γJ lam i : Set V) =
      (coreDistLayer G) γA γD γI γJ lam i.val := by
    ext v
    simp [mem_cdpLayerFinset_iff, mem_coreDistLayer_iff]
  rw [hcoe, hSeq]
  simp

end OrbitCoreStructure

/-! ### 4. Concrete Non-Vacuity Witnesses (`cycleGraph 4` and `pathGraph 3`) -/

section OrbitWitnesses

private lemma cycleGraph_four_eigenvector_zero :
    (univAdjMatrix (cycleGraph 4)) 1 0 0 0 *ᵥ (![1, 0, -1, 0] : Fin 4 → ℝ) =
      (0 : ℝ) • ![1, 0, -1, 0] := by
  have hnb : ∀ i : Fin 4, (cycleGraph 4).neighborFinset i =
      match i with
      | 0 => {1, 3}
      | 1 => {0, 2}
      | 2 => {1, 3}
      | 3 => {0, 2} := by decide
  ext i
  fin_cases i <;>
    simp [univAdjMatrix_adj, adjMatrix_mulVec_apply, hnb]

/-- `0` is an eigenvalue of the adjacency matrix of `cycleGraph 4`. -/
theorem isRoot_zero_adjMatrix_cycleGraph_four :
    ((cycleGraph 4).adjMatrix ℝ).charpoly.IsRoot 0 := by
  rw [← (univAdjMatrix_adj (cycleGraph 4)), charpoly_univAdjMatrix_isRoot_iff_exists_mulVec_eq]
  refine ⟨![1, 0, -1, 0], ?_, cycleGraph_four_eigenvector_zero⟩
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- Every vertex of `cycleGraph 4` is an adjacency `0`-core vertex. -/
theorem isCoreVertex_cycleGraph_four_zero (v : Fin 4) :
    (IsCoreVertex (cycleGraph 4)) 1 0 0 0 0 v :=
  IsVertexTransitive.isCoreVertex_adj cycleGraph_four_isVertexTransitive 0
    isRoot_zero_adjMatrix_cycleGraph_four v

/-- The adjacency `0`-core vertex set of `cycleGraph 4` is `Set.univ`. -/
theorem coreVertices_cycleGraph_four_zero :
    (coreVertices (cycleGraph 4)) 1 0 0 0 0 = Set.univ :=
  (IsVertexTransitive.coreVertices_adj_eq_univ cycleGraph_four_isVertexTransitive) 0
    isRoot_zero_adjMatrix_cycleGraph_four

/-- The orbital partition of `cycleGraph 4` is the indiscrete partition `⊤`. -/
theorem orbitFinpartition_cycleGraph_four :
    (orbitFinpartition (cycleGraph 4)) = ⊤ :=
  (IsVertexTransitive.orbitFinpartition_eq_top cycleGraph_four_isVertexTransitive)

private def pathGraphThreeFlip : pathGraph 3 ≃g pathGraph 3 where
  toEquiv := Equiv.swap 0 2
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, Equiv.swap_apply_def]

private lemma degree_pathGraph_three_zero : (pathGraph 3).degree 0 = 1 := by decide
private lemma degree_pathGraph_three_one : (pathGraph 3).degree 1 = 2 := by decide
private lemma degree_pathGraph_three_two : (pathGraph 3).degree 2 = 1 := by decide

/-- In `pathGraph 3`, the automorphism orbit of vertex `0` is `{0, 2}`. -/
theorem autOrbit_pathGraph_three_zero :
    (autOrbit (pathGraph 3)) 0 = ({0, 2} : Set (Fin 3)) := by
  ext v
  simp only [mem_autOrbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    have hdeg : (pathGraph 3).degree (σ 0) = 1 := by
      rw [σ.degree_eq 0, degree_pathGraph_three_zero]
    match h0 : σ 0 with
    | 0 => left; rfl
    | 1 =>
      rw [h0, degree_pathGraph_three_one] at hdeg
      omega
    | 2 => right; rfl
  · rintro (rfl | rfl)
    · exact ⟨Iso.refl, rfl⟩
    · exact ⟨pathGraphThreeFlip, rfl⟩

/-- In `pathGraph 3`, the automorphism orbit of vertex `1` is `{1}`. -/
theorem autOrbit_pathGraph_three_one :
    (autOrbit (pathGraph 3)) 1 = ({1} : Set (Fin 3)) := by
  ext v
  simp only [mem_autOrbit_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    have hdeg : (pathGraph 3).degree (σ 1) = 2 := by
      rw [σ.degree_eq 1, degree_pathGraph_three_one]
    match h1 : σ 1 with
    | 0 =>
      rw [h1, degree_pathGraph_three_zero] at hdeg
      omega
    | 1 => rfl
    | 2 =>
      rw [h1, degree_pathGraph_three_two] at hdeg
      omega
  · rintro rfl
    exact ⟨Iso.refl, rfl⟩

/-- In `pathGraph 3`, the automorphism orbit of vertex `2` is `{0, 2}`. -/
theorem autOrbit_pathGraph_three_two :
    (autOrbit (pathGraph 3)) 2 = ({0, 2} : Set (Fin 3)) := by
  have h2 : (pathGraphThreeFlip (0 : Fin 3)) = 2 := rfl
  nth_rw 1 [← h2]
  rw [autOrbit_map_aut, autOrbit_pathGraph_three_zero]

/-- The parts of `(pathGraph 3).orbitFinpartition` are `{0, 2}` and `{1}`. -/
theorem orbitFinpartition_parts_pathGraph_three :
    (orbitFinpartition (pathGraph 3)).parts = {({0, 2} : Finset (Fin 3)), {1}} := by
  ext p
  rw [mem_orbitFinpartition_parts_iff_coe]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv' with rfl | rfl | rfl
    · left
      rw [autOrbit_pathGraph_three_zero] at hv
      exact Finset.coe_injective (by simpa using hv)
    · right
      rw [autOrbit_pathGraph_three_one] at hv
      exact Finset.coe_injective (by simpa using hv)
    · left
      rw [autOrbit_pathGraph_three_two] at hv
      exact Finset.coe_injective (by simpa using hv)
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      simp [autOrbit_pathGraph_three_zero]
    · refine ⟨1, ?_⟩
      simp [autOrbit_pathGraph_three_one]

/-- For `pathGraph 3` and adjacency eigenvalue `0`, the `0`-distance layer `V_{0, 0}` equals
`{0, 2}` (and the automorphism orbit of `0`). -/
theorem coreDistLayer_pathGraph_three_zero :
    (coreDistLayer (pathGraph 3)) 1 0 0 0 0 0 = ({0, 2} : Set (Fin 3)) := by
  rw [coreDistLayer_zero_eq _ _ _ _ _ _ connected_pathGraph_three
    isRoot_zero_univAdjMatrix_pathGraph_three, coreVertices_pathGraph_three]

/-- For `pathGraph 3` and adjacency eigenvalue `0`, the `1`-distance layer `V_{0, 1}` equals
`{1}` (and the automorphism orbit of `1`). -/
theorem coreDistLayer_pathGraph_three_one :
    (coreDistLayer (pathGraph 3)) 1 0 0 0 0 1 = ({1} : Set (Fin 3)) := by
  have hconn := connected_pathGraph_three
  have hlam := isRoot_zero_univAdjMatrix_pathGraph_three
  have hd0 : (coreDist (pathGraph 3)) 1 0 0 0 0 0 = 0 :=
    ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 0).mpr
      (by rw [coreVertices_pathGraph_three]; simp)
  have hd2 : (coreDist (pathGraph 3)) 1 0 0 0 0 2 = 0 :=
    ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 2).mpr
      (by rw [coreVertices_pathGraph_three]; simp)
  have hd1_le : (coreDist (pathGraph 3)) 1 0 0 0 0 1 ≤ 1 := by
    have hle := (coreDist_le_maxCoreDist (pathGraph 3)) 1 0 0 0 0 1
    rwa [maxCoreDist_pathGraph_three] at hle
  have hd1_ne : (coreDist (pathGraph 3)) 1 0 0 0 0 1 ≠ 0 := by
    intro h0
    have hmem := ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 1).mp h0
    rw [coreVertices_pathGraph_three] at hmem
    simp at hmem
  have hd1 : (coreDist (pathGraph 3)) 1 0 0 0 0 1 = 1 := by omega
  ext v
  fin_cases v <;> simp [mem_coreDistLayer_iff, hd0, hd1, hd2]

/-- For `pathGraph 3` and adjacency eigenvalue `0`, the orbital partition coincides with the
`0`-core distance partition. -/
theorem orbitFinpartition_pathGraph_three_eq_cdpFinpartition :
    (orbitFinpartition (pathGraph 3)) = (cdpFinpartition (pathGraph 3)) 1 0 0 0 0 := by
  refine Finpartition.ext ?_
  rw [orbitFinpartition_parts_pathGraph_three,
    (cdpFinpartition_parts_eq_image (pathGraph 3)) 1 0 0 0 0 connected_pathGraph_three
      isRoot_zero_univAdjMatrix_pathGraph_three]
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
    true_and]
  have hlayer0 : (cdpLayerFinset (pathGraph 3)) 1 0 0 0 0
      ⟨0, Nat.zero_lt_succ _⟩ = ({0, 2} : Finset (Fin 3)) := by
    apply Finset.coe_injective
    have hcoe : ((cdpLayerFinset (pathGraph 3)) 1 0 0 0 0
        ⟨0, Nat.zero_lt_succ _⟩ : Set (Fin 3)) =
        (coreDistLayer (pathGraph 3)) 1 0 0 0 0 0 := by
      ext v
      simp [mem_cdpLayerFinset_iff, mem_coreDistLayer_iff]
    rw [hcoe, coreDistLayer_pathGraph_three_zero]
    simp
  have hlayer1 : (cdpLayerFinset (pathGraph 3)) 1 0 0 0 0
      ⟨1, Nat.lt_succ_of_le maxCoreDist_pathGraph_three.ge⟩ = ({1} : Finset (Fin 3)) := by
    apply Finset.coe_injective
    have hcoe : ((cdpLayerFinset (pathGraph 3)) 1 0 0 0 0
        ⟨1, Nat.lt_succ_of_le maxCoreDist_pathGraph_three.ge⟩ : Set (Fin 3)) =
        (coreDistLayer (pathGraph 3)) 1 0 0 0 0 1 := by
      ext v
      simp [mem_cdpLayerFinset_iff, mem_coreDistLayer_iff]
    rw [hcoe, coreDistLayer_pathGraph_three_one]
    simp
  constructor
  · rintro (rfl | rfl)
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, hlayer0⟩
    · exact ⟨⟨1, Nat.lt_succ_of_le maxCoreDist_pathGraph_three.ge⟩, hlayer1⟩
  · rintro ⟨⟨k, hk⟩, rfl⟩
    have hk' := hk
    rw [maxCoreDist_pathGraph_three] at hk'
    have hcase : k = 0 ∨ k = 1 := by omega
    rcases hcase with rfl | rfl
    · left
      rw [show (⟨0, hk⟩ : Fin ((maxCoreDist (pathGraph 3)) 1 0 0 0 0 + 1)) =
        ⟨0, Nat.zero_lt_succ _⟩ from rfl]
      exact hlayer0
    · right
      rw [show (⟨1, hk⟩ : Fin ((maxCoreDist (pathGraph 3)) 1 0 0 0 0 + 1)) =
        ⟨1, Nat.lt_succ_of_le maxCoreDist_pathGraph_three.ge⟩ from rfl]
      exact hlayer1

end OrbitWitnesses


end Papers.arxiv_2012_04020
