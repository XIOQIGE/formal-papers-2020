module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Øystein S. Klemetsdal, Atgeirr F.
   Rasmussen, Olav Møyner, Knut-Andreas Lie, "Efficient Reordered Nonlinear Gauss--Seidel Solvers
   With Higher Order For Black-Oil Models", arXiv:2001.01630, https://arxiv.org/abs/2001.01630v1,
   DOI: https://doi.org/10.1007/s10596-019-09844-5. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_01630.Defs

/-!
# Intercell Flux Reordering, SCC Condensation Supernodes, and Block-Wise Processing

Formalization of localized nonlinear transport solver theory for higher-order discontinuous Galerkin
black-oil reservoir simulation from Øystein S. Klemetsdal, Atgeirr F. Rasmussen, Olav Møyner, and
Knut-Andreas Lie, *"Efficient Reordered Nonlinear Gauss--Seidel Solvers With Higher Order For
Black-Oil Models"*, *Computational Geosciences* (`arXiv:2001.01630v1`):

1. **Upstream-downstream neighbor decomposition and weak-flux locality**: disjointness, duality, and
   `fluxDigraph` characterizations of `upstreamNeighbors` and `downstreamNeighbors`, orientation
   and looplessness of `fluxDigraph`, skew-symmetry of `interfaceFlux`, `IsFluxSignCompatible`,
   exact surface integral splitting `dgFluxFunctional_eq_upstream_add_downstream`, and upstream
   locality of `dgFluxFunctional` and `dgCellResidual`.
2. **Potential-driven acyclicity, topological numbering, and lower-triangular Fréchet Jacobians**:
   `isAcyclic_fluxDigraph_of_potential`, `exists_topological_cell_equiv`, `IsUpstreamLocal`,
   `isUpstreamLocal_dgCellResidual`, and `fderiv_permuted_eq_zero_of_lt`.
3. **Counter-current quadrature flux cycles and SCC condensation supernodes**: `FluxSCC`, `sccMk`,
   `quadratureFluxDigraph_adj_symm_of_sign_change`, `scc_eq_of_quadratureFlux_sign_change`,
   supernode cardinality bounds and extremal characterizations
   (`card_fluxSCC_eq_one_iff_isStronglyConnected`, `card_fluxSCC_eq_card_iff_isAcyclic`),
   contiguous topological ordering `exists_condensation_contiguous_ordering`,
   block-lower-triangular Fréchet Jacobians `fderiv_scc_permuted_eq_zero_of_lt`, and a three-cell
   counter-current witness.
4. **Contiguous block-wise processing**: `blockIndex`, `blockWiseStep`, `blockWiseSweep`,
   `blockWiseSweep_solves_all`, `blockWiseSweep_eq_global_unique_root`, and a nonlinear three-cell
   block-sweep witness with uneven block size `nb = 2`.

## Main declarations

* `Papers.arxiv_2001_01630.IsFluxSignCompatible`,
  `Papers.arxiv_2001_01630.dgFluxFunctional_eq_upstream_add_downstream`,
  `dgFluxFunctional_congr_upstream`, `dgCellResidual_congr_upstream`.
* `isAcyclic_fluxDigraph_of_potential`, `exists_topological_cell_equiv`, `IsUpstreamLocal`,
  `isUpstreamLocal_dgCellResidual`, `fderiv_permuted_eq_zero_of_lt`.
* `FluxSCC`, `sccMk`, `quadratureFluxDigraph_adj_symm_of_sign_change`,
  `scc_eq_of_quadratureFlux_sign_change`, `card_fluxSCC_eq_one_iff_isStronglyConnected`,
  `card_fluxSCC_eq_card_iff_isAcyclic`, `exists_condensation_contiguous_ordering`,
  `fderiv_scc_permuted_eq_zero_of_lt`.
* `blockIndex`, `blockWiseStep`, `blockWiseSweep`, `blockWiseSweep_solves_all`,
  `blockWiseSweep_eq_global_unique_root`.

## Source correspondence

* `paper.tex` (`arXiv:2001.01630v1`):
  - Section 1 (line 102) and Section 5.1 (lines 323–334, ,
    ): `disjoint_upstreamNeighbors_downstreamNeighbors`,
    `upstreamNeighbors_subset_neighbors`, `downstreamNeighbors_subset_neighbors`,
    `mem_upstreamNeighbors_iff_mem_downstreamNeighbors`,
    `mem_upstreamNeighbors_iff_fluxDigraph_adj`, `mem_downstreamNeighbors_iff_fluxDigraph_adj`,
    `isOriented_fluxDigraph`, `isLoopless_fluxDigraph`, `interfaceFlux_skew_symm`,
    `IsFluxSignCompatible`, `isFluxSignCompatible_interfaceFlux_of_const_normal`,
    `dgFluxFunctional_eq_upstream_add_downstream`, `dgFluxFunctional_congr_upstream`,
    `dgCellResidual_congr_upstream`, `isAcyclic_fluxDigraph_of_potential`,
    `exists_topological_cell_equiv`, `IsUpstreamLocal`, `isUpstreamLocal_dgCellResidual`,
    `fderiv_permuted_eq_zero_of_lt`.
  - Section 5.1 (lines 358–363, ): `FluxSCC`, `sccMk`,
    `quadratureFluxDigraph_adj_symm_of_sign_change`, `scc_eq_of_quadratureFlux_sign_change`,
    `card_fluxSCC_pos`, `card_fluxSCC_le_card`, `card_fluxSCC_bounds`,
    `card_fluxSCC_eq_one_iff_isStronglyConnected`, `card_fluxSCC_eq_card_iff_isAcyclic`,
    `exists_condensation_contiguous_ordering`, `fderiv_scc_permuted_eq_zero_of_lt`,
    `exists_fin_three_counterCurrent_fluxSCC_card_two`.
  - Section 5.2 (lines 364–367, ) and Section 7.3
    (, line 470): `blockIndex`, `blockIndex_lt_iff`, `blockIndex_eq_iff`,
    `blockWiseStep`, `blockWiseSweep`, `block_update_preserves_upstream_zeros`,
    `blockWiseStep_eq_zero_of_lt`, `blockWiseSweep_solves_all`, `blockWiseSweep_eq_of_unique_root`,
    `blockWiseSweep_eq_global_unique_root`, `exists_fin_three_nonlinear_blockWiseSweep_eq`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Relation
namespace Papers.arxiv_2001_01630

/-! ### 1. Upstream-Downstream Neighbor Partition, Weak-Flux Splitting, and Locality -/

section NeighborPartition
variable {Cell : Type*}

/-- For any cell `i`, its upstream neighbors $\mathcal{U}(i)$ and downstream neighbors
$\mathcal{D}(i)$ are disjoint subsets of $\mathcal{N}(i)$. -/
theorem disjoint_upstreamNeighbors_downstreamNeighbors
    (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ) (i : Cell) :
    Disjoint (upstreamNeighbors neighbors flux i) (downstreamNeighbors neighbors flux i) := by
  refine Finset.disjoint_left.mpr fun j hu hd ↦ ?_
  exact lt_asymm (mem_upstreamNeighbors_iff.mp hu).2 (mem_downstreamNeighbors_iff.mp hd).2
/-- Every upstream neighbor of cell `i` belongs to the geometric neighbor set $\mathcal{N}(i)$. -/
theorem upstreamNeighbors_subset_neighbors
    (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ) (i : Cell) :
    upstreamNeighbors neighbors flux i ⊆ neighbors i :=
  fun _ hj ↦ (mem_upstreamNeighbors_iff.mp hj).1
/-- Every downstream neighbor of cell `i` belongs to the geometric neighbor set
$\mathcal{N}(i)$. -/
theorem downstreamNeighbors_subset_neighbors
    (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ) (i : Cell) :
    downstreamNeighbors neighbors flux i ⊆ neighbors i :=
  fun _ hj ↦ (mem_downstreamNeighbors_iff.mp hj).1
/-- Under symmetric adjacency and skew-symmetric intercell fluxes $v_{ji} = -v_{ij}$, cell `j` is
an upstream neighbor of cell `i` if and only if cell `i` is a downstream neighbor of cell `j`. -/
theorem mem_upstreamNeighbors_iff_mem_downstreamNeighbors
    {neighbors : Cell → Finset Cell} {flux : Cell → Cell → ℝ} {i j : Cell}
    (hsymm : ∀ a b : Cell, b ∈ neighbors a ↔ a ∈ neighbors b)
    (hskew : ∀ a b : Cell, flux b a = -flux a b) :
    j ∈ upstreamNeighbors neighbors flux i ↔ i ∈ downstreamNeighbors neighbors flux j := by
  rw [mem_upstreamNeighbors_iff, mem_downstreamNeighbors_iff, hsymm i j, hskew i j, neg_pos]
/-- Cell `j` is a downstream neighbor of cell `i` if and only if the intercell flux digraph
carries the directed arc $i \to j$. -/
theorem mem_downstreamNeighbors_iff_fluxDigraph_adj
    {neighbors : Cell → Finset Cell} {flux : Cell → Cell → ℝ} {i j : Cell} :
    j ∈ downstreamNeighbors neighbors flux i ↔ (fluxDigraph neighbors flux).Adj i j := by
  rw [mem_downstreamNeighbors_iff, fluxDigraph_adj]
/-- Under symmetric adjacency and skew-symmetric intercell fluxes $v_{ji} = -v_{ij}$, cell `j` is
an upstream neighbor of cell `i` if and only if the intercell flux digraph carries the directed
arc $j \to i$. -/
theorem mem_upstreamNeighbors_iff_fluxDigraph_adj
    {neighbors : Cell → Finset Cell} {flux : Cell → Cell → ℝ} {i j : Cell}
    (hsymm : ∀ a b : Cell, b ∈ neighbors a ↔ a ∈ neighbors b)
    (hskew : ∀ a b : Cell, flux b a = -flux a b) :
    j ∈ upstreamNeighbors neighbors flux i ↔ (fluxDigraph neighbors flux).Adj j i := by
  rw [mem_upstreamNeighbors_iff_mem_downstreamNeighbors hsymm hskew,
    mem_downstreamNeighbors_iff_fluxDigraph_adj]
/-- Under skew-symmetric intercell fluxes $v_{ji} = -v_{ij}$, the intercell flux digraph is
asymmetric (`Digraph.IsOriented`). -/
theorem isOriented_fluxDigraph (neighbors : Cell → Finset Cell) {flux : Cell → Cell → ℝ}
    (hskew : ∀ i j : Cell, flux j i = -flux i j) :
    (fluxDigraph neighbors flux).IsOriented := by
  rw [Digraph.isOriented_iff]
  intro u v huv hvu
  have hpos₁ : 0 < flux u v := ((fluxDigraph_adj neighbors flux u v).mp huv).2
  have hpos₂ : 0 < flux v u := ((fluxDigraph_adj neighbors flux v u).mp hvu).2
  rw [hskew u v, neg_pos] at hpos₂
  exact lt_asymm hpos₁ hpos₂
/-- The intercell flux digraph has no self-loops whenever either no cell belongs to its own
neighbor set or the intercell fluxes are skew-symmetric. -/
theorem isLoopless_fluxDigraph {neighbors : Cell → Finset Cell} {flux : Cell → Cell → ℝ}
    (h : (∀ i : Cell, i ∉ neighbors i) ∨ (∀ i j : Cell, flux j i = -flux i j)) :
    (fluxDigraph neighbors flux).IsLoopless := by
  rcases h with hirrefl | hskew
  · rw [Digraph.isLoopless_iff]
    exact fun i hi ↦ hirrefl i ((fluxDigraph_adj neighbors flux i i).mp hi).1
  · exact (isOriented_fluxDigraph neighbors hskew).isLoopless
end NeighborPartition

section FluxSplittingAndLocality
variable {d : ℕ} {Cell BndFace : Type*} [Fintype Cell] [Fintype BndFace]

private lemma interfaceInt_zero (G : PolyhedralGrid d Cell BndFace) (i j : Cell) :
    G.interfaceInt i j (fun _ ↦ 0) = 0 := by
  simpa using G.interfaceInt_linear i j 0 0 (ψ₁ := fun _ ↦ 0) (ψ₂ := fun _ ↦ 0)
    continuous_const continuous_const

private lemma upwindScalar_of_nonneg {vn : ℝ} (h : 0 ≤ vn) (y_ij y_ji : ℝ) :
    upwindScalar y_ij y_ji vn = y_ij * vn := by
  rcases lt_or_eq_of_le h with hpos | rfl
  · exact upwindScalar_of_pos hpos y_ij y_ji
  · simp

/-- Conservation skew-symmetry $v_{ji} = -v_{ij}$ of volumetric interface fluxes
`interfaceFlux G v` for any continuous velocity field $\vec{v}$ on a polyhedral grid `G`. -/
theorem interfaceFlux_skew_symm (G : PolyhedralGrid d Cell BndFace)
    {v : (Fin d → ℝ) → (Fin d → ℝ)} (hv : Continuous v) (i j : Cell) :
    interfaceFlux G v j i = -interfaceFlux G v i j := by
  rw [interfaceFlux_def, interfaceFlux_def]
  by_cases hj : j ∈ G.neighbors i
  · have hji_norm : G.interfaceNormal j i = -G.interfaceNormal i j := G.interfaceNormal_symm hj
    have hcont : Continuous (fun x ↦ ∑ m : Fin d, v x m * G.interfaceNormal i j m) := by fun_prop
    have hfun : (fun x ↦ ∑ m : Fin d, v x m * G.interfaceNormal j i m) =
        (fun x ↦ (-1 : ℝ) * (∑ m : Fin d, v x m * G.interfaceNormal i j m) + 0 * (0 : ℝ)) := by
      ext x; rw [hji_norm]; simp [← Finset.sum_neg_distrib]
    rw [← G.interfaceInt_symm i j, hfun, G.interfaceInt_linear i j (-1) 0 hcont continuous_const]
    simp
  · have hi : i ∉ G.neighbors j := fun hmem ↦ hj ((G.mem_neighbors_symm i j).mpr hmem)
    rw [G.interfaceInt_eq_zero_of_notMem j i _ hi, G.interfaceInt_eq_zero_of_notMem i j _ hj,
      neg_zero]

/-- Pointwise sign compatibility between the normal velocity $\vec{v}(\vec{x})\cdot\vec{n}_{ij}$
and the net intercell flux $v_{ij}$ across every neighbor interface $j \in \mathcal{N}(i)$ of cell
`i`: outflow interfaces ($v_{ij} > 0$) have nonnegative normal velocity, inflow interfaces
($v_{ij} < 0$) have nonpositive normal velocity, and zero-flux interfaces ($v_{ij} = 0$) have
identically zero normal velocity. -/
def IsFluxSignCompatible (G : PolyhedralGrid d Cell BndFace) (flux : Cell → Cell → ℝ)
    (v : (Fin d → ℝ) → (Fin d → ℝ)) (i : Cell) : Prop :=
  ∀ j ∈ G.neighbors i,
    (0 < flux i j → ∀ x : Fin d → ℝ, 0 ≤ ∑ m : Fin d, v x m * G.interfaceNormal i j m) ∧
    (flux i j < 0 → ∀ x : Fin d → ℝ, (∑ m : Fin d, v x m * G.interfaceNormal i j m) ≤ 0) ∧
    (flux i j = 0 → ∀ x : Fin d → ℝ, (∑ m : Fin d, v x m * G.interfaceNormal i j m) = 0)
theorem isFluxSignCompatible_def (G : PolyhedralGrid d Cell BndFace) (flux : Cell → Cell → ℝ)
    (v : (Fin d → ℝ) → (Fin d → ℝ)) (i : Cell) :
    IsFluxSignCompatible G flux v i =
      ∀ j ∈ G.neighbors i,
        (0 < flux i j → ∀ x : Fin d → ℝ, 0 ≤ ∑ m : Fin d, v x m * G.interfaceNormal i j m) ∧
        (flux i j < 0 → ∀ x : Fin d → ℝ, (∑ m : Fin d, v x m * G.interfaceNormal i j m) ≤ 0) ∧
        (flux i j = 0 → ∀ x : Fin d → ℝ,
          (∑ m : Fin d, v x m * G.interfaceNormal i j m) = 0) := rfl
@[grind =] theorem isFluxSignCompatible_iff {G : PolyhedralGrid d Cell BndFace}
    {flux : Cell → Cell → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)} {i : Cell} :
    IsFluxSignCompatible G flux v i ↔
      ∀ j ∈ G.neighbors i,
        (0 < flux i j → ∀ x : Fin d → ℝ, 0 ≤ ∑ m : Fin d, v x m * G.interfaceNormal i j m) ∧
        (flux i j < 0 → ∀ x : Fin d → ℝ, (∑ m : Fin d, v x m * G.interfaceNormal i j m) ≤ 0) ∧
        (flux i j = 0 → ∀ x : Fin d → ℝ,
          (∑ m : Fin d, v x m * G.interfaceNormal i j m) = 0) := Iff.rfl

/-- Whenever the normal velocity $\vec{v}(\vec{x})\cdot\vec{n}_{ij}$ is a nonnegative pointwise
multiple of `flux i j` on each neighbor interface, `IsFluxSignCompatible G flux v i` holds. -/
theorem isFluxSignCompatible_of_nonneg_scale (G : PolyhedralGrid d Cell BndFace)
    (flux : Cell → Cell → ℝ) (v : (Fin d → ℝ) → (Fin d → ℝ)) (i : Cell)
    (hscale : ∀ j ∈ G.neighbors i, ∀ x : Fin d → ℝ,
      ∃ α : ℝ, 0 ≤ α ∧ (∑ m : Fin d, v x m * G.interfaceNormal i j m) = α * flux i j) :
    IsFluxSignCompatible G flux v i := by
  rw [isFluxSignCompatible_iff]; intro j hj
  refine ⟨fun hpos x ↦ ?_, fun hneg x ↦ ?_, fun hzero x ↦ ?_⟩
  · obtain ⟨α, hα, hvn⟩ := hscale j hj x; rw [hvn]; exact mul_nonneg hα hpos.le
  · obtain ⟨α, hα, hvn⟩ := hscale j hj x; rw [hvn]; exact mul_nonpos_of_nonneg_of_nonpos hα hneg.le
  · obtain ⟨α, -, hvn⟩ := hscale j hj x; rw [hvn, hzero, mul_zero]
/-- When $\vec{v}\cdot\vec{n}_{ij}$ is constant on each neighbor interface of positive area
$|\Gamma_{ij}| > 0$, the geometric volumetric flux `interfaceFlux G v` automatically satisfies
`IsFluxSignCompatible G (interfaceFlux G v) v i`. -/
theorem isFluxSignCompatible_interfaceFlux_of_const_normal (G : PolyhedralGrid d Cell BndFace)
    (v : (Fin d → ℝ) → (Fin d → ℝ)) (i : Cell)
    (harea : ∀ j ∈ G.neighbors i, 0 < G.interfaceInt i j (fun _ ↦ 1))
    (hconst : ∀ j ∈ G.neighbors i, ∃ c : ℝ, ∀ x : Fin d → ℝ,
      (∑ m : Fin d, v x m * G.interfaceNormal i j m) = c) :
    IsFluxSignCompatible G (interfaceFlux G v) v i := by
  refine isFluxSignCompatible_of_nonneg_scale G (interfaceFlux G v) v i fun j hj x ↦ ?_
  obtain ⟨c, hc⟩ := hconst j hj
  have hflux : interfaceFlux G v i j = c * G.interfaceInt i j (fun _ ↦ 1) := by
    rw [interfaceFlux_def]
    have hfun : (fun y ↦ ∑ m : Fin d, v y m * G.interfaceNormal i j m) =
        (fun _ ↦ c * (1 : ℝ) + 0 * (0 : ℝ)) := by ext y; simp [hc y]
    rw [hfun, G.interfaceInt_linear i j c 0 continuous_const continuous_const, interfaceInt_zero]
    ring
  have hpos := harea j hj
  refine ⟨(G.interfaceInt i j (fun _ ↦ 1))⁻¹, inv_nonneg.mpr hpos.le, ?_⟩
  rw [hc x, hflux]; field_simp [hpos.ne']

/-- **Upstream-downstream weak-flux decomposition**: when the normal velocity across each neighbor
interface of cell `i` has sign compatible with `flux i j`, the dG weak-flux functional
`dgFluxFunctional G i bf v ψ` splits into an upstream interface sum evaluating `bf j` on
$j \in \mathcal{U}(i)$, a downstream interface sum evaluating `bf i` on $j \in \mathcal{D}(i)$,
minus the interior cell volume integral on $\Omega_i$. -/
theorem dgFluxFunctional_eq_upstream_add_downstream
    (G : PolyhedralGrid d Cell BndFace) (flux : Cell → Cell → ℝ) {i : Cell}
    (bf : Cell → (Fin d → ℝ) → ℝ) {v : (Fin d → ℝ) → (Fin d → ℝ)} (ψ : (Fin d → ℝ) → ℝ)
    (hsign : IsFluxSignCompatible G flux v i) :
    dgFluxFunctional G i bf v ψ =
      (∑ j ∈ upstreamNeighbors G.neighbors flux i,
          G.interfaceInt i j
            (fun x ↦ bf j x * (∑ m : Fin d, v x m * G.interfaceNormal i j m) * ψ x)) +
        (∑ j ∈ downstreamNeighbors G.neighbors flux i,
          G.interfaceInt i j
            (fun x ↦ bf i x * (∑ m : Fin d, v x m * G.interfaceNormal i j m) * ψ x)) -
        ∫ x in G.cellDomain i, bf i x * ∑ m : Fin d, v x m * spatialGrad ψ x m := by
  classical
  rw [dgFluxFunctional_def]
  congr 1
  set f : Cell → ℝ := fun j ↦ G.interfaceInt i j (fun x ↦
    upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m) * ψ x)
  rw [← Finset.sum_filter_add_sum_filter_not (G.neighbors i) (fun j ↦ flux i j = 0) f]
  have hzero_sum : ∑ j ∈ (G.neighbors i).filter (fun j ↦ flux i j = 0), f j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hj_mem, hj_zero⟩ := Finset.mem_filter.mp hj
    have hvn0 := ((isFluxSignCompatible_iff.mp hsign j hj_mem).2).2 hj_zero
    have hfun : (fun x ↦
        upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m) * ψ x) =
        (fun _ ↦ 0) := by ext x; rw [hvn0 x, upwindScalar_zero, zero_mul]
    simpa only [f, hfun] using interfaceInt_zero G i j
  rw [hzero_sum, zero_add]
  have hpart : (G.neighbors i).filter (fun j ↦ ¬ flux i j = 0) =
      upstreamNeighbors G.neighbors flux i ∪ downstreamNeighbors G.neighbors flux i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, mem_upstreamNeighbors_iff,
      mem_downstreamNeighbors_iff, ne_iff_lt_or_gt]
    tauto
  rw [hpart, Finset.sum_union
    (disjoint_upstreamNeighbors_downstreamNeighbors G.neighbors flux i)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj_mem, hj_neg⟩ := mem_upstreamNeighbors_iff.mp hj
    have hvn_nonpos := ((isFluxSignCompatible_iff.mp hsign j hj_mem).2).1 hj_neg
    dsimp only [f]; congr 1; ext x; rw [upwindScalar_of_nonpos (hvn_nonpos x)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj_mem, hj_pos⟩ := mem_downstreamNeighbors_iff.mp hj
    have hvn_nonneg := (isFluxSignCompatible_iff.mp hsign j hj_mem).1 hj_pos
    dsimp only [f]; congr 1; ext x; rw [upwindScalar_of_nonneg (hvn_nonneg x)]

/-- **Upstream locality of `dgFluxFunctional`**: under interface flux sign compatibility at cell
`i`, `dgFluxFunctional G i bf v ψ` depends only on `bf i` and on `bf j` at upstream neighbors
$j \in \mathcal{U}(i)$, and is independent of all downstream and non-neighbor cells. -/
theorem dgFluxFunctional_congr_upstream
    {G : PolyhedralGrid d Cell BndFace} {flux : Cell → Cell → ℝ} {i : Cell}
    {bf₁ bf₂ : Cell → (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)} (ψ : (Fin d → ℝ) → ℝ)
    (hsign : IsFluxSignCompatible G flux v i) (hself : bf₁ i = bf₂ i)
    (hup : ∀ j ∈ upstreamNeighbors G.neighbors flux i, bf₁ j = bf₂ j) :
    dgFluxFunctional G i bf₁ v ψ = dgFluxFunctional G i bf₂ v ψ := by
  rw [dgFluxFunctional_eq_upstream_add_downstream G flux bf₁ ψ hsign,
    dgFluxFunctional_eq_upstream_add_downstream G flux bf₂ ψ hsign, hself]
  congr 2; exact Finset.sum_congr rfl fun j hj ↦ by rw [hup j hj]
/-- **Upstream locality of `dgCellResidual`**: under interface flux sign compatibility at cell `i`,
the complete weak-form dG cell residual `dgCellResidual` at cell `i` is invariant under arbitrary
modifications of `bf` outside $\{i\} \cup \mathcal{U}(i)$. -/
theorem dgCellResidual_congr_upstream
    {G : PolyhedralGrid d Cell BndFace} {flux : Cell → Cell → ℝ} {i : Cell}
    (Δt : ℝ) (u uOld : (Fin d → ℝ) → ℝ) {bf₁ bf₂ : Cell → (Fin d → ℝ) → ℝ}
    {v : (Fin d → ℝ) → (Fin d → ℝ)} (bq ψ : (Fin d → ℝ) → ℝ)
    (hsign : IsFluxSignCompatible G flux v i) (hself : bf₁ i = bf₂ i)
    (hup : ∀ j ∈ upstreamNeighbors G.neighbors flux i, bf₁ j = bf₂ j) :
    dgCellResidual G Δt i u uOld bf₁ v bq ψ = dgCellResidual G Δt i u uOld bf₂ v bq ψ := by
  rw [dgCellResidual_def, dgCellResidual_def, dgFluxFunctional_congr_upstream ψ hsign hself hup]
end FluxSplittingAndLocality

/-! ### 2. Potential-Driven Acyclicity, Topological Reordering, and Lower-Triangular Jacobians -/

section TopologicalReordering

/-- **Potential-driven acyclicity**: if every interface carrying strictly positive flux from cell
`i` to neighbor `j` has strictly lower fluid potential at `j` (`pot j < pot i`), then the intercell
flux digraph `fluxDigraph neighbors flux` is acyclic. -/
theorem isAcyclic_fluxDigraph_of_potential {Cell : Type*}
    (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ) {pot : Cell → ℝ}
    (hpot : ∀ i j : Cell, j ∈ neighbors i → 0 < flux i j → pot j < pot i) :
    (fluxDigraph neighbors flux).IsAcyclic := by
  have hdesc : ∀ {u v : Cell}, TransGen (fluxDigraph neighbors flux).Adj u v → pot v < pot u := by
    intro u v ht; induction ht with
    | single huv =>
      exact hpot _ _ ((fluxDigraph_adj neighbors flux _ _).mp huv).1
        ((fluxDigraph_adj neighbors flux _ _).mp huv).2
    | tail _ hxy ih =>
      exact (hpot _ _ ((fluxDigraph_adj neighbors flux _ _).mp hxy).1
        ((fluxDigraph_adj neighbors flux _ _).mp hxy).2).trans ih
  exact Digraph.isAcyclic_iff.mpr fun v hvv ↦ lt_irrefl (pot v) (hdesc hvv)
/-- **Topological cell numbering for acyclic intercell fluxes**: on a finite grid with symmetric
neighbors and skew-symmetric fluxes whose flux digraph is acyclic, there exists a cell numbering
`σ : Cell ≃ Fin (Fintype.card Cell)` placing every upstream neighbor before cell `i` (`σ j < σ i`)
and every downstream neighbor after cell `i` (`σ i < σ j`), so that across every active neighbor
interface (`j ∈ neighbors i` and `flux i j ≠ 0`) the inequalities `σ j < σ i` and `σ i < σ j`
characterize membership in `upstreamNeighbors` and `downstreamNeighbors`, respectively. -/
theorem exists_topological_cell_equiv {Cell : Type*} [Fintype Cell]
    {neighbors : Cell → Finset Cell} {flux : Cell → Cell → ℝ}
    (hsymm : ∀ i j : Cell, j ∈ neighbors i ↔ i ∈ neighbors j)
    (hskew : ∀ i j : Cell, flux j i = -flux i j)
    (hacyc : (fluxDigraph neighbors flux).IsAcyclic) :
    ∃ σ : Cell ≃ Fin (Fintype.card Cell),
      (∀ i j : Cell, j ∈ upstreamNeighbors neighbors flux i → σ j < σ i) ∧
      (∀ i j : Cell, j ∈ downstreamNeighbors neighbors flux i → σ i < σ j) ∧
      (∀ i j : Cell, j ∈ neighbors i → flux i j ≠ 0 →
        (σ j < σ i ↔ j ∈ upstreamNeighbors neighbors flux i) ∧
        (σ i < σ j ↔ j ∈ downstreamNeighbors neighbors flux i)) := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  have hup : ∀ i j : Cell, j ∈ upstreamNeighbors neighbors flux i → σ j < σ i :=
    fun i j hj ↦ hσ ((mem_upstreamNeighbors_iff_fluxDigraph_adj hsymm hskew).mp hj)
  have hdown : ∀ i j : Cell, j ∈ downstreamNeighbors neighbors flux i → σ i < σ j :=
    fun i j hj ↦ hσ (mem_downstreamNeighbors_iff_fluxDigraph_adj.mp hj)
  refine ⟨σ, hup, hdown, fun i j hj_mem hnz ↦ ⟨⟨fun hlt ↦ ?_, hup i j⟩, ⟨fun hlt ↦ ?_, hdown i j⟩⟩⟩
  · exact (lt_or_gt_of_ne hnz).elim (fun hneg ↦ mem_upstreamNeighbors_iff.mpr ⟨hj_mem, hneg⟩)
      fun hpos ↦ (lt_asymm hlt (hdown i j (mem_downstreamNeighbors_iff.mpr ⟨hj_mem, hpos⟩))).elim
  · exact (lt_or_gt_of_ne hnz).elim
      (fun hneg ↦ (lt_asymm hlt (hup i j (mem_upstreamNeighbors_iff.mpr ⟨hj_mem, hneg⟩))).elim)
      fun hpos ↦ mem_downstreamNeighbors_iff.mpr ⟨hj_mem, hpos⟩

/-- An operator `R : (Cell → E) → (Cell → F)` is upstream-local with respect to a digraph
`D : Digraph Cell` if for every cell `i`, the `i`-th residual `R S i` depends solely on the local
state `S i` and on `S j` at incoming arc tails `D.Adj j i`. -/
def IsUpstreamLocal {Cell E F : Type*} (D : Digraph Cell) (R : (Cell → E) → (Cell → F)) : Prop :=
  ∀ (i : Cell) (S₁ S₂ : Cell → E),
    S₁ i = S₂ i → (∀ j : Cell, D.Adj j i → S₁ j = S₂ j) → R S₁ i = R S₂ i
theorem isUpstreamLocal_def {Cell E F : Type*} (D : Digraph Cell)
    (R : (Cell → E) → (Cell → F)) :
    IsUpstreamLocal D R = ∀ (i : Cell) (S₁ S₂ : Cell → E),
      S₁ i = S₂ i → (∀ j : Cell, D.Adj j i → S₁ j = S₂ j) → R S₁ i = R S₂ i := rfl
@[grind =] theorem isUpstreamLocal_iff {Cell E F : Type*} {D : Digraph Cell}
    {R : (Cell → E) → (Cell → F)} :
    IsUpstreamLocal D R ↔ ∀ (i : Cell) (S₁ S₂ : Cell → E),
      S₁ i = S₂ i → (∀ j : Cell, D.Adj j i → S₁ j = S₂ j) → R S₁ i = R S₂ i := Iff.rfl

/-- **Upstream locality of the assembled dG transport system**: when intercell fluxes are
skew-symmetric and sign-compatible with the normal velocity across all interfaces of `G`, the
cellwise dG residual operator assembled across test basis functions `ℓ : ι` satisfies
`IsUpstreamLocal (fluxDigraph G.neighbors flux)`. -/
theorem isUpstreamLocal_dgCellResidual {d : ℕ} {Cell BndFace E ι : Type*}
    [Fintype Cell] [Fintype BndFace] (G : PolyhedralGrid d Cell BndFace) (Δt : ℝ)
    {flux : Cell → Cell → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    (u bf bq : Cell → E → (Fin d → ℝ) → ℝ) (uOld : Cell → (Fin d → ℝ) → ℝ)
    (ψ : Cell → ι → (Fin d → ℝ) → ℝ) (hskew : ∀ i j : Cell, flux j i = -flux i j)
    (hsign : ∀ i : Cell, IsFluxSignCompatible G flux v i) :
    IsUpstreamLocal (fluxDigraph G.neighbors flux)
      (fun (S : Cell → E) (i : Cell) (ℓ : ι) ↦
        dgCellResidual G Δt i (u i (S i)) (uOld i) (fun c ↦ bf c (S c)) v (bq i (S i))
          (ψ i ℓ)) := by
  rw [isUpstreamLocal_iff]; intro i S₁ S₂ hself hup; ext ℓ; rw [hself]
  refine dgCellResidual_congr_upstream Δt (u i (S₂ i)) (uOld i) (bq i (S₂ i)) (ψ i ℓ)
    (hsign i) (congrArg (bf i) hself) fun j hj ↦ congrArg (bf j)
      (hup j ((mem_upstreamNeighbors_iff_fluxDigraph_adj G.mem_neighbors_symm hskew).mp hj))

private lemma fderiv_apply_eq_zero_of_add_smul_eq {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X → F} {x₀ w : X} (hconst : ∀ t : ℝ, g (x₀ + t • w) = g x₀) :
    fderiv ℝ g x₀ w = 0 := by
  by_cases hdiff : DifferentiableAt ℝ g x₀
  · have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • w) w 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
    have hg₀ : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (x₀ + t • w)) (fderiv ℝ g x₀ w) 0 :=
      hg₀.comp_hasDerivAt 0 hline
    have hzero : HasDerivAt (fun t : ℝ ↦ g (x₀ + t • w)) 0 0 := by
      simpa only [funext hconst] using hasDerivAt_const (0 : ℝ) (g x₀)
    exact hcomp.unique hzero
  · rw [fderiv_zero_of_not_differentiableAt hdiff]; rfl

/-- **Lower-triangular Fréchet Jacobian under topological cell permutation**: if `R` is
upstream-local with respect to `D` and `σ : Cell ≃ Fin (Fintype.card Cell)` is a topological
ordering of `D`, then permuting cell states and residuals by `σ` annihilates every super-diagonal
Fréchet derivative block (`a < b`). -/
theorem fderiv_permuted_eq_zero_of_lt {Cell E F : Type*} [Fintype Cell]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Digraph Cell} {R : (Cell → E) → (Cell → F)} {σ : Cell ≃ Fin (Fintype.card Cell)}
    (U₀ : Fin (Fintype.card Cell) → E) {a b : Fin (Fintype.card Cell)} (δ : E)
    (hlocal : IsUpstreamLocal D R) (hσ : ∀ ⦃u v : Cell⦄, D.Adj u v → σ u < σ v) (hab : a < b) :
    fderiv ℝ (fun U : Fin (Fintype.card Cell) → E ↦ R (fun c ↦ U (σ c)) (σ.symm a))
      U₀ (Pi.single b δ) = 0 := by
  refine fderiv_apply_eq_zero_of_add_smul_eq fun t ↦ ?_
  refine isUpstreamLocal_iff.mp hlocal (σ.symm a) _ _ ?_ fun j hj ↦ ?_
  · simp [Pi.single_eq_of_ne hab.ne]
  · have hjb : σ j ≠ b := ((hσ hj).trans (by simpa only [Equiv.apply_symm_apply] using hab)).ne
    simp [Pi.single_eq_of_ne hjb]

end TopologicalReordering

/-! ### 3. Counter-Current Quadrature Flux Cycles and SCC Condensation Supernodes -/

section CondensationSupernodes

/-- Type of strongly connected components (supernodes of mutually coupled cells) of an intercell
flux digraph `D : Digraph Cell`. -/
def FluxSCC {Cell : Type*} (D : Digraph Cell) : Type _ :=
  @Quiver.StronglyConnectedComponent Cell ⟨D.AdjHom⟩
theorem fluxSCC_def {Cell : Type*} (D : Digraph Cell) :
    FluxSCC D = @Quiver.StronglyConnectedComponent Cell ⟨D.AdjHom⟩ := rfl
/-- Canonical projection mapping each cell `i : Cell` to its strongly connected component
(supernode) in `FluxSCC D`. -/
def sccMk {Cell : Type*} (D : Digraph Cell) (i : Cell) : FluxSCC D :=
  @Quiver.StronglyConnectedComponent.mk Cell ⟨D.AdjHom⟩ i
theorem sccMk_def {Cell : Type*} (D : Digraph Cell) (i : Cell) :
    sccMk D i = @Quiver.StronglyConnectedComponent.mk Cell ⟨D.AdjHom⟩ i := rfl
/-- Reachability partial order on strongly connected supernodes `FluxSCC D`. -/
instance instPartialOrderFluxSCC {Cell : Type*} (D : Digraph Cell) : PartialOrder (FluxSCC D) :=
  @Quiver.StronglyConnectedComponent.instPartialOrder Cell ⟨D.AdjHom⟩
/-- Every supernode in `FluxSCC D` contains at least one grid cell. -/
theorem sccMk_surjective {Cell : Type*} (D : Digraph Cell) : Function.Surjective (sccMk D) :=
  @Quiver.StronglyConnectedComponent.mk_surjective Cell ⟨D.AdjHom⟩
/-- On a finite grid, the family of strongly connected supernodes `FluxSCC D` is finite. -/
instance instFintypeFluxSCC {Cell : Type*} [Fintype Cell] (D : Digraph Cell) :
    Fintype (FluxSCC D) := by
  classical exact Fintype.ofSurjective (sccMk D) (sccMk_surjective D)
/-- On a nonempty grid, `FluxSCC D` is nonempty. -/
instance instNonemptyFluxSCC {Cell : Type*} [Nonempty Cell] (D : Digraph Cell) :
    Nonempty (FluxSCC D) :=
  Nonempty.map (sccMk D) ‹Nonempty Cell›
@[simp, grind =] theorem sccMk_le_sccMk_iff {Cell : Type*} {D : Digraph Cell} {u v : Cell} :
    sccMk D u ≤ sccMk D v ↔ ReflTransGen D.Adj u v :=
  Digraph.stronglyConnectedComponent_mk_le_mk_iff
@[grind =] theorem sccMk_eq_sccMk_iff {Cell : Type*} {D : Digraph Cell} {u v : Cell} :
    sccMk D u = sccMk D v ↔ ReflTransGen D.Adj u v ∧ ReflTransGen D.Adj v u :=
  Digraph.stronglyConnectedComponent_mk_eq_mk_iff

/-- **Sign-changing interface cubature flux induces a counter-current two-cycle**: if neighboring
cells `i` and `j` have skew-symmetric point fluxes `qFlux j i q = -qFlux i j q` and the interface
flux changes sign between cubature points `q₁` (`0 < qFlux i j q₁`) and `q₂`
(`qFlux i j q₂ < 0`), then `quadratureFluxDigraph neighbors qFlux` carries both directed arcs
`i → j` and `j → i` and is not acyclic. -/
theorem quadratureFluxDigraph_adj_symm_of_sign_change {Cell Q : Type*}
    {neighbors : Cell → Finset Cell} {qFlux : Cell → Cell → Q → ℝ} {i j : Cell} {q₁ q₂ : Q}
    (hj : j ∈ neighbors i) (hi : i ∈ neighbors j) (hskew : ∀ q : Q, qFlux j i q = -qFlux i j q)
    (hpos : 0 < qFlux i j q₁) (hneg : qFlux i j q₂ < 0) :
    (quadratureFluxDigraph neighbors qFlux).Adj i j ∧
      (quadratureFluxDigraph neighbors qFlux).Adj j i ∧
      ¬ (quadratureFluxDigraph neighbors qFlux).IsAcyclic := by
  have hij : (quadratureFluxDigraph neighbors qFlux).Adj i j :=
    (quadratureFluxDigraph_adj neighbors qFlux i j).mpr ⟨hj, q₁, hpos⟩
  have hji : (quadratureFluxDigraph neighbors qFlux).Adj j i :=
    (quadratureFluxDigraph_adj neighbors qFlux j i).mpr
      ⟨hi, q₂, by rw [hskew q₂, neg_pos]; exact hneg⟩
  exact ⟨hij, hji, fun hacyc ↦ hacyc.isOriented.not_adj_symm hij hji⟩
/-- **Sign-changing interface cubature flux merges neighboring cells into one supernode**: under
skew-symmetric point fluxes that change sign across cubature points `q₁, q₂` on $\Gamma_{ij}$,
cells `i` and `j` belong to the same strongly connected component of
`quadratureFluxDigraph neighbors qFlux`. -/
theorem scc_eq_of_quadratureFlux_sign_change {Cell Q : Type*}
    {neighbors : Cell → Finset Cell} {qFlux : Cell → Cell → Q → ℝ} {i j : Cell} {q₁ q₂ : Q}
    (hj : j ∈ neighbors i) (hi : i ∈ neighbors j) (hskew : ∀ q : Q, qFlux j i q = -qFlux i j q)
    (hpos : 0 < qFlux i j q₁) (hneg : qFlux i j q₂ < 0) :
    sccMk (quadratureFluxDigraph neighbors qFlux) i =
      sccMk (quadratureFluxDigraph neighbors qFlux) j := by
  obtain ⟨hij, hji, -⟩ := quadratureFluxDigraph_adj_symm_of_sign_change hj hi hskew hpos hneg
  exact sccMk_eq_sccMk_iff.mpr ⟨.single hij, .single hji⟩
/-- On any finite nonempty grid, the number of strongly connected supernodes is at least `1`. -/
theorem card_fluxSCC_pos {Cell : Type*} [Fintype Cell] [Nonempty Cell] (D : Digraph Cell) :
    1 ≤ Fintype.card (FluxSCC D) := Nat.succ_le_of_lt Fintype.card_pos
/-- On any finite grid, the number of strongly connected supernodes does not exceed the total
number of cells. -/
theorem card_fluxSCC_le_card {Cell : Type*} [Fintype Cell] (D : Digraph Cell) :
    Fintype.card (FluxSCC D) ≤ Fintype.card Cell :=
  Fintype.card_le_of_surjective (sccMk D) (sccMk_surjective D)
/-- On any finite nonempty grid, the supernode count $n_c = |\mathrm{FluxSCC}(D)|$ satisfies
$1 \le n_c \le N$. -/
theorem card_fluxSCC_bounds {Cell : Type*} [Fintype Cell] [Nonempty Cell] (D : Digraph Cell) :
    1 ≤ Fintype.card (FluxSCC D) ∧ Fintype.card (FluxSCC D) ≤ Fintype.card Cell :=
  ⟨card_fluxSCC_pos D, card_fluxSCC_le_card D⟩

/-- **Worst-case single-supernode characterization**: on a finite nonempty grid, the condensation
collapses all cells into a single supernode (`Fintype.card (FluxSCC D) = 1`) if and only if the
intercell flux digraph `D` is strongly connected. -/
theorem card_fluxSCC_eq_one_iff_isStronglyConnected {Cell : Type*} [Fintype Cell] [Nonempty Cell]
    {D : Digraph Cell} :
    Fintype.card (FluxSCC D) = 1 ↔ D.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  constructor
  · intro hcard u v
    exact (sccMk_eq_sccMk_iff.mp (Fintype.card_le_one_iff.mp hcard.le (sccMk D u) (sccMk D v))).1
  · intro hsc
    refine le_antisymm (Fintype.card_le_one_iff.mpr fun C₁ C₂ ↦ ?_) (card_fluxSCC_pos D)
    obtain ⟨u, rfl⟩ := sccMk_surjective D C₁; obtain ⟨v, rfl⟩ := sccMk_surjective D C₂
    exact sccMk_eq_sccMk_iff.mpr ⟨hsc u v, hsc v u⟩
/-- **Best-case cell-by-cell characterization**: for a loopless intercell flux digraph `D` on a
finite grid, the number of supernodes equals the total number of cells
(`Fintype.card (FluxSCC D) = Fintype.card Cell`) if and only if `D` is acyclic (so the transport
system requires no multi-cell supernodes). -/
theorem card_fluxSCC_eq_card_iff_isAcyclic {Cell : Type*} [Fintype Cell] {D : Digraph Cell}
    (hloop : D.IsLoopless) :
    Fintype.card (FluxSCC D) = Fintype.card Cell ↔ D.IsAcyclic := by
  constructor
  · intro hcard
    have hbij : Function.Bijective (sccMk D) :=
      (Fintype.bijective_iff_surjective_and_card (sccMk D)).mpr ⟨sccMk_surjective D, hcard.symm⟩
    rw [Digraph.isAcyclic_iff]; intro v hvv
    obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hvv
    exact hloop.not_adj_self v ((hbij.1 (sccMk_eq_sccMk_iff.mpr ⟨.single hvw, hwv⟩)) ▸ hvw)
  · intro hacyc
    have hinj : Function.Injective (sccMk D) := fun u v huv ↦
      hacyc.eq_of_reflTransGen (sccMk_eq_sccMk_iff.mp huv).1 (sccMk_eq_sccMk_iff.mp huv).2
    exact (Fintype.card_of_bijective ⟨hinj, sccMk_surjective D⟩).symm

/-- **Topological component ordering and contiguous cell numbering**: for any intercell flux
digraph `D` on a finite grid `Cell`, there exist a topological supernode bijection
`τ : FluxSCC D ≃ Fin (Fintype.card (FluxSCC D))` and a cell bijection
`π : Cell ≃ Fin (Fintype.card Cell)` such that:
1. every directed arc `D.Adj u v` satisfies `τ (sccMk D u) ≤ τ (sccMk D v)`, with strict
   inequalities `τ (sccMk D u) < τ (sccMk D v)` and `π u < π v` whenever `u` and `v` lie in
   distinct supernodes;
2. `π` is strictly monotone across supernodes (`τ (sccMk D u) < τ (sccMk D v) → π u < π v`), so
   every supernode occupies an order-convex (contiguous) block of cell indices;
3. for any two distinct supernodes `C₁ ≠ C₂`, if `π j < π i` holds for *some* `i ∈ C₁` and
   `j ∈ C₂`, then `π j < π i` holds for *all* `i ∈ C₁` and `j ∈ C₂`. -/
theorem exists_condensation_contiguous_ordering {Cell : Type*} [Fintype Cell] (D : Digraph Cell) :
    ∃ (τ : FluxSCC D ≃ Fin (Fintype.card (FluxSCC D)))
      (π : Cell ≃ Fin (Fintype.card Cell)),
      (∀ u v : Cell, D.Adj u v →
        τ (sccMk D u) ≤ τ (sccMk D v) ∧
          (sccMk D u ≠ sccMk D v → τ (sccMk D u) < τ (sccMk D v) ∧ π u < π v)) ∧
      (∀ u v : Cell, τ (sccMk D u) < τ (sccMk D v) → π u < π v) ∧
      (∀ C₁ C₂ : FluxSCC D, C₁ ≠ C₂ →
        (∃ i j : Cell, sccMk D i = C₁ ∧ sccMk D j = C₂ ∧ π j < π i) →
        ∀ i j : Cell, sccMk D i = C₁ → sccMk D j = C₂ → π j < π i) := by
  obtain ⟨τ, hτ⟩ :=
    (@Digraph.isAcyclic_iff_exists_equiv_fin (FluxSCC D) (instFintypeFluxSCC D)
      D.condensation).mp (Digraph.isAcyclic_condensation D)
  let D_scc : Digraph Cell := ⟨fun u v ↦ τ (sccMk D u) < τ (sccMk D v)⟩
  have hacyc_scc : D_scc.IsAcyclic := by
    have hlt : ∀ {u v : Cell}, TransGen D_scc.Adj u v → τ (sccMk D u) < τ (sccMk D v) := by
      intro u v ht
      induction ht with
      | single huv => exact huv
      | tail _ hxy ih => exact ih.trans hxy
    rw [Digraph.isAcyclic_iff]
    exact fun v hvv ↦ lt_irrefl _ (hlt hvv)
  obtain ⟨π, hπ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc_scc
  have hmono : ∀ u v : Cell, τ (sccMk D u) < τ (sccMk D v) → π u < π v := fun _ _ huv ↦ hπ huv
  refine ⟨τ, π, fun u v huv ↦ ?_, hmono, fun C₁ C₂ hne ⟨i₀, j₀, hi₀, hj₀, hji₀⟩ i j hi hj ↦ ?_⟩
  · by_cases hEq : sccMk D u = sccMk D v
    · exact ⟨le_of_eq (congrArg τ hEq), fun hne ↦ (hne hEq).elim⟩
    · have hcond : D.condensation.Adj (sccMk D u) (sccMk D v) :=
        (Digraph.condensation_adj D _ _).mpr ⟨hEq, u, v, rfl, rfl, huv⟩
      have hlt_τ : τ (sccMk D u) < τ (sccMk D v) := hτ hcond
      exact ⟨hlt_τ.le, fun _ ↦ ⟨hlt_τ, hmono u v hlt_τ⟩⟩
  · have hτ_lt : τ C₂ < τ C₁ := by
      rcases lt_or_gt_of_ne (τ.injective.ne hne) with h12 | h21
      · exact (lt_asymm hji₀ (hmono i₀ j₀ (by simpa only [hi₀, hj₀] using h12))).elim
      · exact h21
    exact hmono j i (by simpa only [hi, hj] using hτ_lt)

/-- **Block-lower-triangular Fréchet Jacobian under supernode reordering**: for any operator `R`
satisfying `IsUpstreamLocal D R`, any topological supernode numbering `τ` nondecreasing along arcs
of `D`, and any cell numbering `π : Cell ≃ Fin (Fintype.card Cell)`, every super-diagonal SCC
block (`τ (sccMk D (π.symm a)) < τ (sccMk D (π.symm b))`) of the permuted Fréchet derivative
vanishes identically. -/
theorem fderiv_scc_permuted_eq_zero_of_lt {Cell E F : Type*} [Fintype Cell]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Digraph Cell} {R : (Cell → E) → (Cell → F)}
    {τ : FluxSCC D ≃ Fin (Fintype.card (FluxSCC D))} (π : Cell ≃ Fin (Fintype.card Cell))
    (U₀ : Fin (Fintype.card Cell) → E) {a b : Fin (Fintype.card Cell)} (δ : E)
    (hlocal : IsUpstreamLocal D R)
    (hτ : ∀ ⦃u v : Cell⦄, D.Adj u v → τ (sccMk D u) ≤ τ (sccMk D v))
    (hab : τ (sccMk D (π.symm a)) < τ (sccMk D (π.symm b))) :
    fderiv ℝ (fun U : Fin (Fintype.card Cell) → E ↦ R (fun c ↦ U (π c)) (π.symm a))
      U₀ (Pi.single b δ) = 0 := by
  refine fderiv_apply_eq_zero_of_add_smul_eq fun t ↦ ?_
  refine isUpstreamLocal_iff.mp hlocal (π.symm a) _ _ ?_ fun j hj ↦ ?_
  · have hab_ne : a ≠ b := fun hEq ↦ hab.ne (by rw [hEq])
    simp [Pi.single_eq_of_ne hab_ne]
  · have hjb : π j ≠ b := by
      intro hEq
      have hlt : τ (sccMk D j) < τ (sccMk D j) := by
        calc τ (sccMk D j) ≤ τ (sccMk D (π.symm a)) := hτ hj
          _ < τ (sccMk D (π.symm b)) := hab
          _ = τ (sccMk D j) := by rw [← hEq, Equiv.symm_apply_apply]
      exact lt_irrefl _ hlt
    simp [Pi.single_eq_of_ne hjb]

/-- Non-degenerate three-cell reservoir witness with two-point interface cubature (`Q = Fin 2`)
exhibiting the intermediate supernode regime $1 < n_c < N$: counter-current flow across interface
`(0, 1)` merges cells `0` and `1` into one supernode while co-current outflow across `(1, 2)`
keeps cell `2` in a strictly downstream supernode, yielding `Fintype.card (FluxSCC D) = 2`. -/
theorem exists_fin_three_counterCurrent_fluxSCC_card_two :
    ∃ (neighbors : Fin 3 → Finset (Fin 3)) (qFlux : Fin 3 → Fin 3 → Fin 2 → ℝ),
      (∀ i : Fin 3, i ∉ neighbors i) ∧ (∀ i j : Fin 3, j ∈ neighbors i ↔ i ∈ neighbors j) ∧
      (∀ i j : Fin 3, ∀ q : Fin 2, qFlux j i q = -qFlux i j q) ∧
      ¬ (quadratureFluxDigraph neighbors qFlux).IsAcyclic ∧
      ¬ (quadratureFluxDigraph neighbors qFlux).IsStronglyConnected ∧
      sccMk (quadratureFluxDigraph neighbors qFlux) 0 =
        sccMk (quadratureFluxDigraph neighbors qFlux) 1 ∧
      sccMk (quadratureFluxDigraph neighbors qFlux) 1 ≠
        sccMk (quadratureFluxDigraph neighbors qFlux) 2 ∧
      Fintype.card (FluxSCC (quadratureFluxDigraph neighbors qFlux)) = 2 := by
  let neighbors : Fin 3 → Finset (Fin 3) | 0 => {1} | 1 => {0, 2} | 2 => {1}
  let qFlux : Fin 3 → Fin 3 → Fin 2 → ℝ := fun i j q ↦
    if i = 0 ∧ j = 1 then (if q = 0 then 1 else -1)
    else if i = 1 ∧ j = 0 then (if q = 0 then -1 else 1)
    else if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0
  set D := quadratureFluxDigraph neighbors qFlux
  have hirrefl : ∀ i : Fin 3, i ∉ neighbors i := fun i ↦ by fin_cases i <;> decide
  have hsymm : ∀ i j : Fin 3, j ∈ neighbors i ↔ i ∈ neighbors j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have hskew : ∀ i j : Fin 3, ∀ q : Fin 2, qFlux j i q = -qFlux i j q :=
    fun i j q ↦ by fin_cases i <;> fin_cases j <;> fin_cases q <;> norm_num [qFlux]
  have h01 : (1 : Fin 3) ∈ neighbors 0 := by decide
  have h10 : (0 : Fin 3) ∈ neighbors 1 := by decide
  have hpos01 : 0 < qFlux 0 1 0 := by norm_num [qFlux]
  have hneg01 : qFlux 0 1 1 < 0 := by norm_num [qFlux]
  obtain ⟨_, _, hnacyc⟩ :=
    quadratureFluxDigraph_adj_symm_of_sign_change h01 h10 (hskew 0 1) hpos01 hneg01
  have hscc01 : sccMk D 0 = sccMk D 1 :=
    scc_eq_of_quadratureFlux_sign_change h01 h10 (hskew 0 1) hpos01 hneg01
  have h2sink : ∀ w : Fin 3, ¬ D.Adj 2 w := by
    intro w hw; obtain ⟨hw_mem, q, hq⟩ := (quadratureFluxDigraph_adj neighbors qFlux 2 w).mp hw
    fin_cases w
    · exact absurd hw_mem (by decide)
    · fin_cases q <;> norm_num [qFlux] at hq
    · exact absurd hw_mem (by decide)
  have hnot_reach_21 : ¬ ReflTransGen D.Adj 2 1 := fun h21 ↦
    absurd ((Digraph.isSink_iff.mpr h2sink).eq_of_reflTransGen h21) (by decide)
  have hscc12 : sccMk D 1 ≠ sccMk D 2 := fun heq ↦ hnot_reach_21 (sccMk_eq_sccMk_iff.mp heq).2
  have hnsc : ¬ D.IsStronglyConnected := fun hsc ↦ hnot_reach_21 (hsc.reflTransGen 2 1)
  have hloop : D.IsLoopless := Digraph.isLoopless_iff.mpr fun i hi ↦
    hirrefl i ((quadratureFluxDigraph_adj neighbors qFlux i i).mp hi).1
  have hge1 : 1 ≤ Fintype.card (FluxSCC D) := card_fluxSCC_pos D
  have hne1 : Fintype.card (FluxSCC D) ≠ 1 :=
    mt card_fluxSCC_eq_one_iff_isStronglyConnected.mp hnsc
  have hle3 : Fintype.card (FluxSCC D) ≤ 3 := by simpa using card_fluxSCC_le_card D
  have hne3 : Fintype.card (FluxSCC D) ≠ 3 :=
    fun h3 ↦ hnacyc ((card_fluxSCC_eq_card_iff_isAcyclic hloop).mp (by simpa using h3))
  exact ⟨neighbors, qFlux, hirrefl, hsymm, hskew, hnacyc, hnsc, hscc01, hscc12, by
    change Fintype.card (FluxSCC D) = 2; omega⟩
end CondensationSupernodes

/-! ### 4. Contiguous Block-Wise Processing on Topologically Ordered Grids -/

section BlockWiseProcessing

/-- Zero-based contiguous block index $\lfloor a / n_b \rfloor$ of ordered cell index `a : Fin N`
for block size `nb : ℕ`. -/
def blockIndex {N : ℕ} (nb : ℕ) (a : Fin N) : ℕ := a.1 / nb
theorem blockIndex_def {N : ℕ} (nb : ℕ) (a : Fin N) : blockIndex nb a = a.1 / nb := rfl
@[simp, grind =] theorem blockIndex_one {N : ℕ} (a : Fin N) : blockIndex 1 a = a.1 :=
  Nat.div_one a.1
/-- For positive block size `0 < nb`, `blockIndex nb a < m` holds if and only if `a.1 < m * nb`. -/
theorem blockIndex_lt_iff {N nb m : ℕ} (hnb : 0 < nb) {a : Fin N} :
    blockIndex nb a < m ↔ a.1 < m * nb := by
  rw [blockIndex_def]
  have hdiv : (a.1 / nb) * nb + a.1 % nb = a.1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hmod : a.1 % nb < nb := Nat.mod_lt a.1 hnb
  constructor
  · intro hlt
    have hle : (a.1 / nb + 1) * nb ≤ m * nb := Nat.mul_le_mul_right nb hlt
    have hexp : (a.1 / nb + 1) * nb = (a.1 / nb) * nb + nb := Nat.succ_mul _ _
    omega
  · intro hlt
    by_contra hge
    have hle : m * nb ≤ (a.1 / nb) * nb := Nat.mul_le_mul_right nb (Nat.le_of_not_lt hge)
    omega
/-- For positive block size `0 < nb`, cell `a : Fin N` belongs to block `m` if and only if its
index lies in the half-open interval `[m * nb, (m + 1) * nb)`. -/
theorem blockIndex_eq_iff {N nb m : ℕ} (hnb : 0 < nb) {a : Fin N} :
    blockIndex nb a = m ↔ m * nb ≤ a.1 ∧ a.1 < (m + 1) * nb := by
  have heq : blockIndex nb a = m ↔ ¬ blockIndex nb a < m ∧ blockIndex nb a < m + 1 := by omega
  rw [heq, blockIndex_lt_iff hnb, blockIndex_lt_iff hnb, not_lt]

/-- Single-block update for contiguous block `m` of size `nb`: updates `U a` to `solveBlock m U a`
for all cells `a : Fin N` in block `m` (`blockIndex nb a = m`) while leaving every cell outside
block `m` untouched. -/
def blockWiseStep {N : ℕ} {E : Type*} (nb : ℕ)
    (solveBlock : ℕ → (Fin N → E) → (Fin N → E)) (m : ℕ) (U : Fin N → E) : Fin N → E :=
  fun a ↦ if blockIndex nb a = m then solveBlock m U a else U a
theorem blockWiseStep_def {N : ℕ} {E : Type*} (nb : ℕ)
    (solveBlock : ℕ → (Fin N → E) → (Fin N → E)) (m : ℕ) (U : Fin N → E) :
    blockWiseStep nb solveBlock m U =
      fun a ↦ if blockIndex nb a = m then solveBlock m U a else U a := rfl
@[simp, grind =] theorem blockWiseStep_of_eq {N : ℕ} {E : Type*} {nb m : ℕ}
    (solveBlock : ℕ → (Fin N → E) → (Fin N → E)) (U : Fin N → E) {a : Fin N}
    (ha : blockIndex nb a = m) :
    blockWiseStep nb solveBlock m U a = solveBlock m U a := by simp [blockWiseStep, ha]
@[simp, grind =] theorem blockWiseStep_of_ne {N : ℕ} {E : Type*} {nb m : ℕ}
    (solveBlock : ℕ → (Fin N → E) → (Fin N → E)) (U : Fin N → E) {a : Fin N}
    (ha : blockIndex nb a ≠ m) :
    blockWiseStep nb solveBlock m U a = U a := by simp [blockWiseStep, ha]
/-- Sequential block-wise sweep across all `(N + nb - 1) / nb` contiguous blocks
`m = 0, 1, ..., (N + nb - 1) / nb - 1` of size `nb`. -/
def blockWiseSweep {N : ℕ} {E : Type*} (nb : ℕ)
    (solveBlock : ℕ → (Fin N → E) → (Fin N → E)) (U₀ : Fin N → E) : Fin N → E :=
  (List.range ((N + nb - 1) / nb)).foldl (fun acc m ↦ blockWiseStep nb solveBlock m acc) U₀
theorem blockWiseSweep_def {N : ℕ} {E : Type*} (nb : ℕ)
    (solveBlock : ℕ → (Fin N → E) → (Fin N → E)) (U₀ : Fin N → E) :
    blockWiseSweep nb solveBlock U₀ =
      (List.range ((N + nb - 1) / nb)).foldl
        (fun acc m ↦ blockWiseStep nb solveBlock m acc) U₀ := rfl

/-- When the block size equals the entire grid size `N` (`0 < N`), `blockWiseSweep N` performs a
single simultaneous all-cell solve `solveBlock 0 U₀`. -/
theorem blockWiseSweep_self_eq_single_solve {N : ℕ} {E : Type*}
    (solveBlock : ℕ → (Fin N → E) → (Fin N → E)) (U₀ : Fin N → E) (hN : 0 < N) :
    blockWiseSweep N solveBlock U₀ = solveBlock 0 U₀ := by
  have hdiv : (N + N - 1) / N = 1 := by
    have hsplit : N + N - 1 = N * 1 + (N - 1) := by omega
    rw [hsplit, Nat.mul_add_div hN, Nat.div_eq_of_lt (by omega : N - 1 < N), add_zero]
  rw [blockWiseSweep_def, hdiv]; ext a
  exact blockWiseStep_of_eq solveBlock U₀ (Nat.div_eq_of_lt a.isLt)
/-- **Upstream-block preservation**: for any lower-triangular system
`IsUpstreamLocal ⟨fun u v : Fin N ↦ u < v⟩ R`, any update leaving indices `< m * nb` unchanged
preserves `R U a = 0` on all previously solved upstream indices `a.1 < m * nb`. -/
theorem block_update_preserves_upstream_zeros {N : ℕ} {E F : Type*} [Zero F]
    {R : (Fin N → E) → (Fin N → F)} {nb m : ℕ} {U U_next : Fin N → E} {a : Fin N}
    (hlocal : IsUpstreamLocal ⟨fun u v : Fin N ↦ u < v⟩ R)
    (hkeep : ∀ c : Fin N, c.1 < m * nb → U_next c = U c)
    (hprev : ∀ b : Fin N, b.1 < m * nb → R U b = 0) (ha : a.1 < m * nb) :
    R U_next a = 0 := by
  have heq : R U_next a = R U a :=
    isUpstreamLocal_iff.mp hlocal a U_next U (hkeep a ha) fun c hca ↦ hkeep c (lt_trans hca ha)
  rw [heq, hprev a ha]
/-- Solving contiguous block `m` via `blockWiseStep` preserves `R U a = 0` on all upstream blocks
`a.1 < m * nb` and extends `R _ a = 0` across `a.1 < (m + 1) * nb`. -/
theorem blockWiseStep_eq_zero_of_lt {N : ℕ} {E F : Type*} [Zero F]
    {R : (Fin N → E) → (Fin N → F)} {nb m : ℕ}
    {solveBlock : ℕ → (Fin N → E) → (Fin N → E)} {U : Fin N → E} {a : Fin N}
    (hlocal : IsUpstreamLocal ⟨fun u v : Fin N ↦ u < v⟩ R) (hnb : 0 < nb)
    (hprev : ∀ b : Fin N, b.1 < m * nb → R U b = 0)
    (hsolve : ∀ b : Fin N, blockIndex nb b = m → R (blockWiseStep nb solveBlock m U) b = 0)
    (ha : a.1 < (m + 1) * nb) :
    R (blockWiseStep nb solveBlock m U) a = 0 := by
  by_cases hlt : a.1 < m * nb
  · refine block_update_preserves_upstream_zeros hlocal (fun c hc ↦ ?_) hprev hlt
    exact blockWiseStep_of_ne solveBlock U ((blockIndex_lt_iff hnb).mpr hc).ne
  · exact hsolve a ((blockIndex_eq_iff hnb).mpr ⟨Nat.le_of_not_lt hlt, ha⟩)

/-- **Global exactness of sequential block-wise sweeping**: for any lower-triangular system
`IsUpstreamLocal ⟨fun u v : Fin N ↦ u < v⟩ R`, any positive block size `0 < nb`, and any local
block solver `solveBlock` annihilating the block-`m` residuals on each step, a single forward
`blockWiseSweep` annihilates all `N` cell residuals simultaneously. -/
theorem blockWiseSweep_solves_all {N : ℕ} {E F : Type*} [Zero F]
    {R : (Fin N → E) → (Fin N → F)} {nb : ℕ}
    {solveBlock : ℕ → (Fin N → E) → (Fin N → E)} (U₀ : Fin N → E)
    (hlocal : IsUpstreamLocal ⟨fun u v : Fin N ↦ u < v⟩ R) (hnb : 0 < nb)
    (hsolve : ∀ (m : ℕ) (U : Fin N → E) (b : Fin N),
      blockIndex nb b = m → R (blockWiseStep nb solveBlock m U) b = 0)
    (a : Fin N) :
    R (blockWiseSweep nb solveBlock U₀) a = 0 := by
  have hinv : ∀ k : ℕ, ∀ b : Fin N, b.1 < k * nb →
      R ((List.range k).foldl (fun acc m ↦ blockWiseStep nb solveBlock m acc) U₀) b = 0 := by
    intro k
    induction k with
    | zero => intro b hb; simp at hb
    | succ k ih =>
      intro b hb
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact blockWiseStep_eq_zero_of_lt hlocal hnb ih
        (hsolve k ((List.range k).foldl (fun acc m ↦ blockWiseStep nb solveBlock m acc) U₀)) hb
  have hcov : a.1 < ((N + nb - 1) / nb) * nb := by
    have hdiv : ((N + nb - 1) / nb) * nb + (N + nb - 1) % nb = N + nb - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (N + nb - 1) nb
    have hmod : (N + nb - 1) % nb < nb := Nat.mod_lt (N + nb - 1) hnb
    have halt : a.1 < N := a.isLt
    omega
  simpa only [blockWiseSweep_def] using hinv ((N + nb - 1) / nb) a hcov

/-- When `R U = 0` has at most one global solution, `blockWiseSweep` for any block size `0 < nb`
recovers the global root `U_glob` from any initial state `U₀`. -/
theorem blockWiseSweep_eq_of_unique_root {N : ℕ} {E F : Type*} [Zero F]
    {R : (Fin N → E) → (Fin N → F)} {nb : ℕ}
    {solveBlock : ℕ → (Fin N → E) → (Fin N → E)} {U_glob : Fin N → E} (U₀ : Fin N → E)
    (hlocal : IsUpstreamLocal ⟨fun u v : Fin N ↦ u < v⟩ R)
    (huniq : ∀ U₁ U₂ : Fin N → E, R U₁ = 0 → R U₂ = 0 → U₁ = U₂) (hnb : 0 < nb)
    (hsolve : ∀ (m : ℕ) (U : Fin N → E) (a : Fin N),
      blockIndex nb a = m → R (blockWiseStep nb solveBlock m U) a = 0)
    (hglob : R U_glob = 0) :
    blockWiseSweep nb solveBlock U₀ = U_glob :=
  huniq _ _ (funext (blockWiseSweep_solves_all U₀ hlocal hnb hsolve)) hglob

/-- **Invariance of the converged solution under block size**: when the lower-triangular transport
system `R U = 0` admits at most one root, the block-wise sweep solution for any block size
`0 < nb` is identically equal both to the simultaneous all-cell solution `U_glob` (`R U_glob = 0`)
and to the single-cell (`nb = 1`) sequential solution, independent of initial guesses `U₀, U₁`. -/
theorem blockWiseSweep_eq_global_unique_root {N : ℕ} {E F : Type*} [Zero F]
    {R : (Fin N → E) → (Fin N → F)} {nb : ℕ}
    {solveBlock solveSingle : ℕ → (Fin N → E) → (Fin N → E)} {U_glob : Fin N → E}
    (U₀ U₁ : Fin N → E)
    (hlocal : IsUpstreamLocal ⟨fun u v : Fin N ↦ u < v⟩ R)
    (huniq : ∀ V₁ V₂ : Fin N → E, R V₁ = 0 → R V₂ = 0 → V₁ = V₂) (hnb : 0 < nb)
    (hsolve : ∀ (m : ℕ) (U : Fin N → E) (a : Fin N),
      blockIndex nb a = m → R (blockWiseStep nb solveBlock m U) a = 0)
    (hsolve₁ : ∀ (m : ℕ) (U : Fin N → E) (a : Fin N),
      blockIndex 1 a = m → R (blockWiseStep 1 solveSingle m U) a = 0)
    (hglob : R U_glob = 0) :
    blockWiseSweep nb solveBlock U₀ = U_glob ∧
      blockWiseSweep nb solveBlock U₀ = blockWiseSweep 1 solveSingle U₁ := by
  have heq_nb := blockWiseSweep_eq_of_unique_root U₀ hlocal huniq hnb hsolve hglob
  have heq_one := blockWiseSweep_eq_of_unique_root U₁ hlocal huniq Nat.one_pos hsolve₁ hglob
  exact ⟨heq_nb, heq_nb.trans heq_one.symm⟩

/-- Non-degenerate nonlinear three-cell witness with uneven block size `nb = 2` (`{0, 1}` followed
by `{2}`) satisfying all hypotheses of `blockWiseSweep_eq_global_unique_root` and agreeing with
both the global solution `(1, 2, 2)` and the single-cell (`nb = 1`) sweep. -/
theorem exists_fin_three_nonlinear_blockWiseSweep_eq :
    ∃ (R : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (solveBlock solveSingle : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (U_glob : Fin 3 → ℝ),
      IsUpstreamLocal ⟨fun u v : Fin 3 ↦ u < v⟩ R ∧
      (∀ V₁ V₂ : Fin 3 → ℝ, R V₁ = 0 → R V₂ = 0 → V₁ = V₂) ∧
      R U_glob = 0 ∧ U_glob 0 = 1 ∧ U_glob 1 = 2 ∧ U_glob 2 = 2 ∧
      blockWiseSweep 2 solveBlock 0 = U_glob ∧
      blockWiseSweep 2 solveBlock 0 = blockWiseSweep 1 solveSingle 0 := by
  let R : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun U a ↦
    match a with | 0 => U 0 - 1 | 1 => U 1 - (U 0) ^ 2 - 1 | 2 => U 2 - U 0 * U 1
  let U_glob : Fin 3 → ℝ := fun | 0 => 1 | 1 => 2 | 2 => 2
  let solveBlock : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun m U a ↦
    if m = 0 then (match a with | 0 => 1 | 1 => 2 | 2 => 0) else U 0 * U 1
  let solveSingle : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun m U _ ↦
    if m = 0 then 1 else if m = 1 then (U 0) ^ 2 + 1 else U 0 * U 1
  have hlocal : IsUpstreamLocal ⟨fun u v : Fin 3 ↦ u < v⟩ R := by
    rw [isUpstreamLocal_iff]; intro i S₁ S₂
    fin_cases i <;> intro hself hup <;> dsimp only [R]
    · change S₁ 0 = S₂ 0 at hself; rw [hself]
    · change S₁ 1 = S₂ 1 at hself; rw [hself, hup 0 (by decide : (0 : Fin 3) < 1)]
    · change S₁ 2 = S₂ 2 at hself
      rw [hself, hup 0 (by decide : (0 : Fin 3) < 2), hup 1 (by decide : (1 : Fin 3) < 2)]
  have hroot : ∀ V : Fin 3 → ℝ, R V = 0 → V = U_glob := by
    intro V hV
    have h0 : V 0 - 1 = 0 := congrFun hV 0
    have h1 : V 1 - (V 0) ^ 2 - 1 = 0 := congrFun hV 1
    have h2 : V 2 - V 0 * V 1 = 0 := congrFun hV 2
    have hv0 : V 0 = 1 := by linarith
    have hv1 : V 1 = 2 := by rw [hv0] at h1; norm_num at h1; linarith
    have hv2 : V 2 = 2 := by rw [hv0, hv1] at h2; linarith
    ext i; fin_cases i <;> simp [U_glob, hv0, hv1, hv2]
  have huniq : ∀ V₁ V₂ : Fin 3 → ℝ, R V₁ = 0 → R V₂ = 0 → V₁ = V₂ :=
    fun V₁ V₂ h₁ h₂ ↦ (hroot V₁ h₁).trans (hroot V₂ h₂).symm
  have hglob : R U_glob = 0 := by ext i; fin_cases i <;> norm_num [R, U_glob]
  have hsolve : ∀ (m : ℕ) (U : Fin 3 → ℝ) (a : Fin 3),
      blockIndex 2 a = m → R (blockWiseStep 2 solveBlock m U) a = 0 := by
    rintro m U a rfl; fin_cases a <;> norm_num [R, blockWiseStep, blockIndex, solveBlock]
  have hsolve₁ : ∀ (m : ℕ) (U : Fin 3 → ℝ) (a : Fin 3),
      blockIndex 1 a = m → R (blockWiseStep 1 solveSingle m U) a = 0 := by
    rintro m U a rfl; fin_cases a <;> norm_num [R, blockWiseStep, blockIndex, solveSingle]
  obtain ⟨heq_glob, heq_one⟩ := blockWiseSweep_eq_global_unique_root (0 : Fin 3 → ℝ) 0 hlocal
    huniq (by decide : 0 < 2) hsolve hsolve₁ hglob
  exact ⟨R, solveBlock, solveSingle, U_glob, hlocal, huniq, hglob, rfl, rfl, rfl, heq_glob,
    heq_one⟩
end BlockWiseProcessing
end Papers.arxiv_2001_01630
