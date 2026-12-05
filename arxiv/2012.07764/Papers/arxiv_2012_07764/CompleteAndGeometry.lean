module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Guigues, "Concerning Iterative
   Graph Normalization and Maximum Weight Independent Sets", arXiv:2012.07764 (v1),
   https://arxiv.org/abs/2012.07764. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2012_07764.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Complete Graphs, the Path Graph P₃, and Geometry of Graph Normalization

Formalization of §4 (complete graphs `K_n`, unique-maximum and multi-maximum convergence, and a
discontinuous-activation counterexample), §5.1--5.2 (the path graph `P_3`, its non-normalizable
independent sets, and the Taco algebraic surface), and §5.2 (projective ray injectivity,
differential codimension on positive weights, counterexamples to overstated Theorem 5.1 claims,
and injectivity on positive weights for connected graphs and trees) of `arXiv:2012.07764v1`.

## Main declarations
* `graphNorm_top_apply`, `graphNorm_top_sum_eq_one`, `graphNorm_top_idempotent`: complete-graph
  normalization formulas and idempotence.
* `argmaxSet`, `complete_graph_argmax_convergence`, `complete_graph_argmax_strictMono`,
  `complete_graph_argmax_eq_of_zero_outside`, `complete_graph_convergence`,
  `complete_graph_discontinuous_counterexample`: activated normalization on `K_n` (single/multiple
  maxima and discontinuous-activation counterexample on `K_2`).
* `graphNorm_pathGraph3_apply`, `isNormalizable_pathGraph3_iff`,
  `pathGraph3_nonNormalizable_indepSets`, `pathGraph3_maximal_indepSets`,
  `taco_eq_zero_of_graphNorm_pathGraph3`, `mem_Ioo_taco_iff`, `tacoPoly`, `taco_ray_unique`:
  `P_3` and the Taco algebraic surface.
* `graphNorm_ray_injective`, `differentiableAt_graphNorm`, `fderiv_graphNorm_apply`,
  `mem_ker_fderiv_graphNorm_iff`, `finrank_range_fderiv_graphNorm`,
  `ker_fderiv_graphNorm_eq_span_of_connected`, `finrank_range_fderiv_graphNorm_of_connected`:
  projective ray uniqueness and differential codimension `|V| - |G.ConnectedComponent|`.
* `edgeless2_graphNorm_eq_ones`, `k2DisjointK2`, `k2DisjointK2_graphNorm_codim2`,
  `pathGraph3_affine_segment_in_image`, `pathGraph3_interior_affine_line_intersects_twice`,
  `taco_zeroSet_not_subset_image`, `tacoPoly_nonunique`: counterexamples refuting the
  overstated hypersurface, affine-line, and unique-polynomial-zero-set claims of Theorem 5.1.
* `graphNorm_injOn_pos_of_connected`, `graphNorm_injOn_pos_of_isTree`: injectivity on positive
  weights for connected graphs and trees.

## Source correspondence
* `graphNorm_top_*`: `IterativeGraphNormalization.tex` §4 (L535--540).
* `complete_graph_convergence`: `\ref{ref_thKnconvergence}` (L546--550, proof L1847--1902);
  `complete_graph_argmax_*`: multi-maxima extension (L556--561).
* `graphNorm_pathGraph3_apply`, `isNormalizable_pathGraph3_iff`, `pathGraph3_*`,
  `taco_eq_zero_of_graphNorm_pathGraph3`, `mem_Ioo_taco_iff`, `taco_ray_unique`: §5.1--5.2
  (L607--698).
* `graphNorm_ray_injective`, `finrank_range_fderiv_graphNorm*`, `edgeless2_graphNorm_eq_ones`,
  `k2DisjointK2*`, `pathGraph3_*_affine_*`, `taco_zeroSet_not_subset_image`, `tacoPoly_nonunique`:
  `\ref{ref_thprojective}` (L704--712, proof L1904--1917).
* `graphNorm_injOn_pos_of_connected`, `graphNorm_injOn_pos_of_isTree`:
  `\ref{ref_thtreeinjective}` (L718--726, proof L1919--1972), generalized to connected graphs.

## Formalization Notes
* §4 (L558): when `x` has multiple maxima `S = argmaxSet x` and all weights outside `S` are
  zero, weights on `S` equal `h (1 / |S|)` for all `k ≥ 1`
  (`complete_graph_argmax_eq_of_zero_outside`); strict increase holds when `∃ j ∉ S, 0 < x j`
  (`complete_graph_argmax_strictMono`).
* §5.2 `\ref{ref_thprojective}` (L704--712): the hypersurface claim fails for disconnected graphs
  (e.g. `⊥ : SimpleGraph (Fin 2)` has 0-dimensional image `{![1, 1]}`; `k2DisjointK2` has rank `2`
  and codimension `2` in `ℝ⁴`), repaired to differential rank `|V| - |G.ConnectedComponent|`
  (`|V| - 1` when connected); affine-line single intersection fails on `P_3` (open segment and
  interior secants); and the Taco zero-set strictly exceeds the image of `P_3` with non-unique
  defining polynomials.
-/

namespace Papers.arxiv_2012_07764

public section

open SimpleGraph Matrix

section CompleteGraphs

variable {V : Type*}

private theorem neighborFinset_top_eq_erase [Fintype V] [DecidableEq V] (i : V) :
    (⊤ : SimpleGraph V).neighborFinset i = Finset.univ.erase i := by ext j; simp [ne_comm]

private theorem sum_neighborFinset_top [Fintype V] [DecidableEq V] (x : V → ℝ) (i : V) :
    x i + ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i, x j = ∑ j : V, x j := by
  rw [neighborFinset_top_eq_erase, Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]

/-- On a complete graph `⊤`, `graphNorm ⊤ x` divides each component by `∑ j, x j`. -/
theorem graphNorm_top_apply [Fintype V] (x : V → ℝ) (i : V) :
    graphNorm (⊤ : SimpleGraph V) x i = x i / ∑ j : V, x j := by
  classical
  rw [graphNorm_apply, sum_neighborFinset_top]

/-- On a complete graph `⊤`, `actGraphNorm ⊤ h x i = h (x i / ∑ j, x j)`. -/
theorem actGraphNorm_top_apply [Fintype V] (h : ℝ → ℝ) (x : V → ℝ) (i : V) :
    actGraphNorm (⊤ : SimpleGraph V) h x i = h (x i / ∑ j : V, x j) := by
  rw [actGraphNorm_apply, graphNorm_top_apply]

private theorem sum_pos_of_isNormalizable_top [Fintype V] [Nonempty V] {x : V → ℝ}
    (hx : IsNormalizable (⊤ : SimpleGraph V) x) : 0 < ∑ j : V, x j := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hpos := ((isNormalizable_iff (⊤ : SimpleGraph V) x).mp hx).2 i₀
  rwa [sum_neighborFinset_top] at hpos

/-- For any normalizable weight vector on a nonempty complete graph, normalized weights sum to
`1`. -/
theorem graphNorm_top_sum_eq_one [Fintype V] [Nonempty V] {x : V → ℝ}
    (hx : IsNormalizable (⊤ : SimpleGraph V) x) :
    ∑ i : V, graphNorm (⊤ : SimpleGraph V) x i = 1 := by
  simp_rw [graphNorm_top_apply, ← Finset.sum_div]
  exact div_self (sum_pos_of_isNormalizable_top hx).ne'

/-- Unactivated normalization on a complete graph is idempotent on all weight vectors. -/
theorem graphNorm_top_idempotent [Fintype V] (x : V → ℝ) :
    graphNorm (⊤ : SimpleGraph V) (graphNorm (⊤ : SimpleGraph V) x) =
      graphNorm (⊤ : SimpleGraph V) x := by
  ext i; rw [graphNorm_top_apply, graphNorm_top_apply]
  have hsum : ∑ j : V, x j / ∑ l : V, x l = (∑ j : V, x j) / ∑ l : V, x l := by
    rw [Finset.sum_div]
  by_cases h0 : ∑ l : V, x l = 0
  · simp [h0]
  · simp [graphNorm_top_apply, hsum, div_self h0]

/-- Set of vertices attaining the global maximum weight of `x`. -/
def argmaxSet (x : V → ℝ) : Set V := {i : V | ∀ j, x j ≤ x i}

theorem argmaxSet_def (x : V → ℝ) : argmaxSet x = {i : V | ∀ j, x j ≤ x i} := by
  unfold argmaxSet; rfl

@[simp]
theorem mem_argmaxSet_iff (x : V → ℝ) (i : V) : i ∈ argmaxSet x ↔ ∀ j, x j ≤ x i := Iff.rfl

private theorem argmaxSet_nonempty [Finite V] [Nonempty V] (x : V → ℝ) :
    (argmaxSet x).Nonempty := by
  let _ := Fintype.ofFinite V
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  exact ⟨m, fun j ↦ hm j (Finset.mem_univ j)⟩

private theorem eq_of_mem_argmaxSet {x : V → ℝ} {i₁ i₂ : V}
    (h1 : i₁ ∈ argmaxSet x) (h2 : i₂ ∈ argmaxSet x) : x i₁ = x i₂ :=
  le_antisymm (h2 i₁) (h1 i₂)

private theorem lt_of_notMem_argmaxSet {x : V → ℝ} {i j : V}
    (hi : i ∈ argmaxSet x) (hj : j ∉ argmaxSet x) : x j < x i := by
  rw [mem_argmaxSet_iff] at hj; push Not at hj
  obtain ⟨l, hl⟩ := hj; exact lt_of_lt_of_le hl (hi l)

private theorem isNormalizable_top_of_nonneg_of_exists_pos {x : V → ℝ}
    (hnn : ∀ i, 0 ≤ x i) (hne : ∃ i, 0 < x i) : IsNormalizable (⊤ : SimpleGraph V) x := by
  rw [isNormalizable_def]; refine ⟨hnn, fun i ↦ ?_⟩; obtain ⟨j, hj⟩ := hne
  by_cases hij : i = j <;> [exact Or.inl (hij ▸ hj); exact Or.inr ⟨j, hij, hj⟩]

private theorem argmaxSet_graphNorm_top [Fintype V] [Nonempty V] {x : V → ℝ}
    (hx : IsNormalizable (⊤ : SimpleGraph V) x) :
    argmaxSet (graphNorm (⊤ : SimpleGraph V) x) = argmaxSet x := by
  have hsum := sum_pos_of_isNormalizable_top hx
  ext i; simp only [mem_argmaxSet_iff, graphNorm_top_apply]
  exact forall_congr' fun j ↦ div_le_div_iff_of_pos_right hsum

private theorem argmaxSet_actGraphNorm_top [Fintype V] [Nonempty V] {h : ℝ → ℝ} {x : V → ℝ}
    (hh : IsActivationFun h) (hx : IsNormalizable (⊤ : SimpleGraph V) x) :
    argmaxSet (actGraphNorm (⊤ : SimpleGraph V) h x) = argmaxSet x := by
  rw [← argmaxSet_graphNorm_top hx]; ext i; simp only [mem_argmaxSet_iff, actGraphNorm_apply]
  exact forall_congr' fun j ↦
    hh.strictMonoOn.le_iff_le (hx.graphNorm_mem_Icc j) (hx.graphNorm_mem_Icc i)

private theorem argmaxSet_actGraphNormIter_top [Fintype V] [Nonempty V] {h : ℝ → ℝ} {x : V → ℝ}
    (hh : IsActivationFun h) (hx : IsNormalizable (⊤ : SimpleGraph V) x) (k : ℕ) :
    argmaxSet (actGraphNormIter (⊤ : SimpleGraph V) h k x) = argmaxSet x := by
  induction k with
  | zero => simp [actGraphNormIter_zero]
  | succ k ih =>
    rw [actGraphNormIter_succ, argmaxSet_actGraphNorm_top hh (hx.actGraphNormIter hh k), ih]

private theorem IsActivationFun.le_self_of_mem_Icc_half {h : ℝ → ℝ} (hh : IsActivationFun h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (1 / 2)) : h t ≤ t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hh.map_zero]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_half
    · rcases hh.convex_or_sigmoid with hconv | ⟨hhalf, _⟩
      · have hlt := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hh.map_zero, hh.map_one] at hlt
        exact hlt.le
      · exact hhalf.le
    · have hlt := hh.secant_lt ht0 ht_half (lt_trans ht_half (by norm_num)) le_rfl
      rw [hh.map_one, div_one, one_mul] at hlt; exact hlt.le

private theorem IsActivationFun.continuousAt_of_mem_Ioo_ne_half {h : ℝ → ℝ}
    (hh : IsActivationFun h) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (huh : u ≠ 1 / 2) :
    ContinuousAt h u := by
  rcases hh.convex_or_sigmoid with hconv | ⟨_, hconv, hconc⟩
  · exact (IsActivationFun.continuousOn_of_strictConvexOn hconv).continuousAt
      (Ioo_mem_nhds hu0 hu1)
  · have hc := IsActivationFun.continuousOn_Ioo_of_sigmoid hconv hconc
    rcases lt_or_gt_of_ne huh with hlt | hgt
    · exact hc.1.continuousAt (Ioo_mem_nhds hu0 hlt)
    · exact hc.2.continuousAt (Ioo_mem_nhds hgt hu1)

private theorem IsActivationFun.div_self_lt_of_lt_le_half {h : ℝ → ℝ} (hh : IsActivationFun h)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb_half : b ≤ 1 / 2) : h a / a < h b / b :=
  (div_lt_iff₀ ha0).mpr
    (hh.secant_lt ha0 (lt_of_lt_of_le hab hb_half) hab (le_trans hb_half (by norm_num)))

private theorem tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (g : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def topNorm [Fintype V] (h : ℝ → ℝ) (k : ℕ) (x : V → ℝ) : V → ℝ :=
  graphNorm (⊤ : SimpleGraph V) (actGraphNormIter (⊤ : SimpleGraph V) h k x)

private theorem topNorm_def [Fintype V] (h : ℝ → ℝ) (k : ℕ) (x : V → ℝ) :
    topNorm h k x =
      graphNorm (⊤ : SimpleGraph V) (actGraphNormIter (⊤ : SimpleGraph V) h k x) := by
  unfold topNorm; rfl

private theorem complete_graph_norm_sum_argmax_of_eq [Fintype V] [Nonempty V] {z : V → ℝ}
    {S : Set V} [DecidablePred (· ∈ S)] (hz : IsNormalizable (⊤ : SimpleGraph V) z)
    (hS : argmaxSet z = S) {i₀ : V} (hi₀ : i₀ ∈ S) :
    (S.ncard : ℝ) * graphNorm (⊤ : SimpleGraph V) z i₀ +
      ∑ j ∈ Finset.univ.filter (· ∉ S), graphNorm (⊤ : SimpleGraph V) z j = 1 := by
  have hy := graphNorm_top_sum_eq_one hz
  have hy_arg : argmaxSet (graphNorm (⊤ : SimpleGraph V) z) = S :=
    (argmaxSet_graphNorm_top hz).trans hS
  let Sfin : Finset V := Finset.univ.filter (· ∈ S)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)
    (graphNorm (⊤ : SimpleGraph V) z)).symm
  have hS_const : ∀ j ∈ Sfin,
      graphNorm (⊤ : SimpleGraph V) z j = graphNorm (⊤ : SimpleGraph V) z i₀ := fun j hj ↦
    eq_of_mem_argmaxSet (by rw [hy_arg]; exact (Finset.mem_filter.mp hj).2) (hy_arg ▸ hi₀)
  have hcard : (Sfin.card : ℝ) = (S.ncard : ℝ) := by
    congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext j; simp [Sfin]
  rw [Finset.sum_congr rfl hS_const, Finset.sum_const, nsmul_eq_mul, hcard] at hsplit; linarith

/-- If `x` has no strictly positive weight outside `argmaxSet x`, then every iterate `k ≥ 1` of
activated graph normalization on `⊤` equals `(h (1 / |argmaxSet x|)) • indVec (argmaxSet x)`. -/
theorem complete_graph_argmax_eq_of_zero_outside [Fintype V] {h : ℝ → ℝ} {x : V → ℝ}
    (hh : IsActivationFun h) (hnn : ∀ i, 0 ≤ x i) (hne_pos : ∃ i, 0 < x i)
    (hzero : ∀ j ∉ argmaxSet x, x j = 0) {k : ℕ} (hk : 1 ≤ k) :
    actGraphNormIter (⊤ : SimpleGraph V) h k x =
      (h (1 / ((argmaxSet x).ncard : ℝ))) • indVec (argmaxSet x) := by
  classical
  have : Nonempty V := let ⟨i, _⟩ := hne_pos; ⟨i⟩
  have hx := isNormalizable_top_of_nonneg_of_exists_pos hnn hne_pos
  obtain ⟨i₀, hi₀⟩ := argmaxSet_nonempty x
  have hm_nat : 0 < (argmaxSet x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨i₀, hi₀⟩
  have hm_pos : (0 : ℝ) < ((argmaxSet x).ncard : ℝ) := Nat.cast_pos.mpr hm_nat
  have hstep_base : ∀ z : V → ℝ, IsNormalizable (⊤ : SimpleGraph V) z →
      argmaxSet z = argmaxSet x → (∀ j ∉ argmaxSet x, z j = 0) →
      actGraphNorm (⊤ : SimpleGraph V) h z =
        (h (1 / ((argmaxSet x).ncard : ℝ))) • indVec (argmaxSet x) := by
    intro z hz harg hz0
    have hsplit := complete_graph_norm_sum_argmax_of_eq hz harg hi₀
    have hsum0 : ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x),
        graphNorm (⊤ : SimpleGraph V) z j = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        (hz.graphNorm_eq_zero_iff j).mpr (hz0 j (Finset.mem_filter.mp hj).2)
    have hu : graphNorm (⊤ : SimpleGraph V) z i₀ = 1 / ((argmaxSet x).ncard : ℝ) := by
      rw [hsum0, add_zero] at hsplit; field_simp [hm_pos.ne']; linarith
    ext i; rw [actGraphNorm_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ argmaxSet x
    · have harg_g : argmaxSet (graphNorm (⊤ : SimpleGraph V) z) = argmaxSet x := by
        rw [argmaxSet_graphNorm_top hz, harg]
      rw [eq_of_mem_argmaxSet
          (show i ∈ argmaxSet (graphNorm (⊤ : SimpleGraph V) z) by rwa [harg_g])
          (show i₀ ∈ argmaxSet (graphNorm (⊤ : SimpleGraph V) z) by rwa [harg_g]),
        hu, indVec_apply_mem hi, mul_one]
    · rw [(hz.graphNorm_eq_zero_iff i).mpr (hz0 i hi), hh.map_zero, indVec_apply_notMem hi,
        mul_zero]
  have h1 := hstep_base x hx rfl hzero
  have hc_pos := hh.map_pos (one_div_pos.mpr hm_pos)
    (div_le_self zero_le_one (Nat.one_le_cast.mpr hm_nat))
  have hind : actGraphNorm (⊤ : SimpleGraph V) h
      ((h (1 / ((argmaxSet x).ncard : ℝ))) • indVec (argmaxSet x)) =
      (h (1 / ((argmaxSet x).ncard : ℝ))) • indVec (argmaxSet x) := by
    rw [actGraphNorm_smul _ _ hc_pos]
    refine hstep_base _ (isNormalizable_top_of_nonneg_of_exists_pos (indVec_nonneg _)
      ⟨i₀, by rw [indVec_apply_mem hi₀]; exact zero_lt_one⟩) ?_
      (fun j hj ↦ indVec_apply_notMem hj)
    ext i; simp only [mem_argmaxSet_iff]
    by_cases hi : i ∈ argmaxSet x
    · rw [indVec_apply_mem hi]; refine iff_of_true (fun j ↦ ?_) hi
      by_cases hj : j ∈ argmaxSet x <;> [rw [indVec_apply_mem hj];
        (rw [indVec_apply_notMem hj]; exact zero_le_one)]
    · rw [indVec_apply_notMem hi]; refine iff_of_false (fun hall ↦ ?_) hi
      have hle := hall i₀; rw [indVec_apply_mem hi₀] at hle; linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  clear hk; induction m with
  | zero => simpa [actGraphNormIter_succ, actGraphNormIter_zero] using h1
  | succ m ih => rw [actGraphNormIter_succ, ih, hind]

private theorem topNorm_inv_eq [Fintype V] [Nonempty V] {h : ℝ → ℝ} {x : V → ℝ}
    [DecidablePred (· ∈ argmaxSet x)] (hh : IsActivationFun h)
    (hx : IsNormalizable (⊤ : SimpleGraph V) x) {i₀ : V} (hi₀ : i₀ ∈ argmaxSet x) {k : ℕ}
    (hpos : 0 < topNorm h k x i₀) :
    1 / topNorm h k x i₀ = ((argmaxSet x).ncard : ℝ) +
      ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x), topNorm h k x j / topNorm h k x i₀ := by
  have hsum := complete_graph_norm_sum_argmax_of_eq (hx.actGraphNormIter hh k)
    (argmaxSet_actGraphNormIter_top hh hx k) hi₀
  simp_rw [← topNorm_def] at hsum
  rw [← Finset.sum_div, one_div]; field_simp [hpos.ne']; linarith

private theorem complete_graph_ratio_step [Fintype V] [Nonempty V] {h : ℝ → ℝ} {x : V → ℝ}
    (hh : IsActivationFun h) (hnn : ∀ i, 0 ≤ x i) (hne_pos : ∃ i, 0 < x i)
    {i₀ j : V} (hi₀ : i₀ ∈ argmaxSet x) (hj : j ∉ argmaxSet x) (k : ℕ) :
    0 < topNorm h k x i₀ ∧ topNorm h k x j < 1 / 2 ∧
      topNorm h (k + 1) x j / topNorm h (k + 1) x i₀ ≤ topNorm h k x j / topNorm h k x i₀ ∧
      (0 < x j →
        topNorm h (k + 1) x j / topNorm h (k + 1) x i₀ < topNorm h k x j / topNorm h k x i₀) := by
  have hx := isNormalizable_top_of_nonneg_of_exists_pos hnn hne_pos
  have hxk := hx.actGraphNormIter hh k
  have harg_k := argmaxSet_actGraphNormIter_top hh hx k
  have hi₀_pos_x : 0 < x i₀ := let ⟨l, hl⟩ := hne_pos; lt_of_lt_of_le hl (hi₀ l)
  have hy_pos : 0 < topNorm h k x i₀ := by
    rw [topNorm_def, hxk.graphNorm_pos_iff, ← mem_supp_iff, hx.supp_actGraphNormIter hh k,
      mem_supp_iff]
    exact hi₀_pos_x
  have hy_lt : topNorm h k x j < topNorm h k x i₀ := by
    rw [topNorm_def, graphNorm_top_apply, graphNorm_top_apply]
    exact div_lt_div_of_pos_right (lt_of_notMem_argmaxSet (harg_k ▸ hi₀) (harg_k ▸ hj))
      (sum_pos_of_isNormalizable_top hxk)
  have hyj_half : topNorm h k x j < 1 / 2 := by
    rw [topNorm_def] at hy_lt ⊢
    have hsum1 := graphNorm_top_sum_eq_one hxk
    have hle_sum := Finset.add_le_sum (fun l _ ↦ hxk.graphNorm_nonneg l)
      (Finset.mem_univ j) (Finset.mem_univ i₀) (fun heq ↦ hj (heq ▸ hi₀))
    linarith
  have hratio_eq : topNorm h (k + 1) x j / topNorm h (k + 1) x i₀ =
      h (topNorm h k x j) / h (topNorm h k x i₀) := by
    have hsum1 := sum_pos_of_isNormalizable_top (hx.actGraphNormIter hh (k + 1))
    rw [topNorm_def, topNorm_def, graphNorm_top_apply, graphNorm_top_apply,
      div_div_div_cancel_right₀ hsum1.ne']
    simp only [actGraphNormIter_succ, actGraphNorm_apply]
  have hstrict : 0 < x j →
      topNorm h (k + 1) x j / topNorm h (k + 1) x i₀ < topNorm h k x j / topNorm h k x i₀ := by
    intro hxj
    have hyj_pos : 0 < topNorm h k x j := by
      rw [topNorm_def, ← mem_supp_iff, hxk.supp_graphNorm, hx.supp_actGraphNormIter hh k,
        mem_supp_iff]
      exact hxj
    have hle1 : topNorm h k x i₀ ≤ 1 := by rw [topNorm_def]; exact hxk.graphNorm_le_one i₀
    have hsec := hh.secant_lt hyj_pos hyj_half hy_lt hle1
    rw [hratio_eq, div_lt_div_iff₀ (hh.map_pos hy_pos hle1) hy_pos]
    have hmul := mul_lt_mul_of_pos_right hsec hy_pos
    have heq : (h (topNorm h k x i₀) / topNorm h k x i₀ * topNorm h k x j) * topNorm h k x i₀ =
        topNorm h k x j * h (topNorm h k x i₀) := by field_simp [hy_pos.ne']
    linarith
  refine ⟨hy_pos, hyj_half, ?_, hstrict⟩
  by_cases hxj : 0 < x j
  · exact (hstrict hxj).le
  · have hzero : ∀ m : ℕ, topNorm h m x j = 0 := fun m ↦ by
      have hxm := hx.actGraphNormIter hh m
      rw [topNorm_def, hxm.graphNorm_eq_zero_iff]
      have hj_k : ¬ 0 < actGraphNormIter (⊤ : SimpleGraph V) h m x j := by
        rw [← mem_supp_iff, hx.supp_actGraphNormIter hh m, mem_supp_iff]; exact hxj
      exact le_antisymm (not_lt.mp hj_k) (((isNormalizable_def _ _).mp hxm).1 j)
    rw [hzero k, hzero (k + 1), zero_div, zero_div]

private theorem complete_graph_u_strictMono [Fintype V] [Nonempty V] {h : ℝ → ℝ} {x : V → ℝ}
    (hh : IsActivationFun h) (hnn : ∀ i, 0 ≤ x i) (hne_pos : ∃ i, 0 < x i)
    (hother : ∃ j ∉ argmaxSet x, 0 < x j) {i₀ : V} (hi₀ : i₀ ∈ argmaxSet x) :
    StrictMono fun k ↦ topNorm h k x i₀ := by
  classical
  have hx := isNormalizable_top_of_nonneg_of_exists_pos hnn hne_pos
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  obtain ⟨j₀, hj₀, hxj₀⟩ := hother
  have hyk_pos := (complete_graph_ratio_step hh hnn hne_pos hi₀ hj₀ k).1
  have hyk1_pos := (complete_graph_ratio_step hh hnn hne_pos hi₀ hj₀ (k + 1)).1
  have hinv_k := topNorm_inv_eq hh hx hi₀ hyk_pos
  have hinv_k1 := topNorm_inv_eq hh hx hi₀ hyk1_pos
  have hsum_lt :
      ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x),
        topNorm h (k + 1) x j / topNorm h (k + 1) x i₀ <
      ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x), topNorm h k x j / topNorm h k x i₀ := by
    refine Finset.sum_lt_sum (fun j hj ↦
      (complete_graph_ratio_step hh hnn hne_pos hi₀ (Finset.mem_filter.mp hj).2 k).2.2.1)
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩,
        (complete_graph_ratio_step hh hnn hne_pos hi₀ hj₀ k).2.2.2 hxj₀⟩
  exact (one_div_lt_one_div hyk1_pos hyk_pos).mp (by linarith)

/-- When `x` has strictly positive weights outside `argmaxSet x`, the weights on `argmaxSet x`
strictly increase at every step `k ≥ 1`. -/
theorem complete_graph_argmax_strictMono [Fintype V] {h : ℝ → ℝ} {x : V → ℝ}
    (hh : IsActivationFun h) (hnn : ∀ i, 0 ≤ x i) (hne_pos : ∃ i, 0 < x i)
    (hother : ∃ j ∉ argmaxSet x, 0 < x j) {i : V} (hi : i ∈ argmaxSet x)
    {k : ℕ} (hk : 1 ≤ k) :
    actGraphNormIter (⊤ : SimpleGraph V) h k x i <
      actGraphNormIter (⊤ : SimpleGraph V) h (k + 1) x i := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hx := isNormalizable_top_of_nonneg_of_exists_pos hnn hne_pos
  have hu := complete_graph_u_strictMono hh hnn hne_pos hother hi (Nat.lt_succ_self m)
  dsimp only at hu
  rw [topNorm_def, topNorm_def] at hu
  rw [actGraphNormIter_succ, actGraphNormIter_succ, actGraphNorm_apply, actGraphNorm_apply]
  exact hh.strictMonoOn ((hx.actGraphNormIter hh m).graphNorm_mem_Icc i)
    ((hx.actGraphNormIter hh (m + 1)).graphNorm_mem_Icc i) hu

/-- Multi-maximum convergence on complete graphs: for any nonnegative nonzero weight vector `x`
with `S = argmaxSet x`, if `h` is left-continuous at `1 / |S|`, then `actGraphNormIter ⊤ h k x`
converges to `(h (1 / |S|)) • indVec S`. -/
theorem complete_graph_argmax_convergence [Fintype V] {h : ℝ → ℝ} {x : V → ℝ}
    (hh : IsActivationFun h)
    (hcont : ContinuousWithinAt h (Set.Iic (1 / ((argmaxSet x).ncard : ℝ)))
      (1 / ((argmaxSet x).ncard : ℝ)))
    (hnn : ∀ i, 0 ≤ x i) (hne_pos : ∃ i, 0 < x i) :
    Filter.Tendsto (fun k ↦ actGraphNormIter (⊤ : SimpleGraph V) h k x) Filter.atTop
      (nhds ((h (1 / ((argmaxSet x).ncard : ℝ))) • indVec (argmaxSet x))) := by
  by_cases hother : ∃ j ∉ argmaxSet x, 0 < x j
  · classical
    have : Nonempty V := let ⟨i, _⟩ := hne_pos; ⟨i⟩
    have hx := isNormalizable_top_of_nonneg_of_exists_pos hnn hne_pos
    obtain ⟨i₀, hi₀⟩ := argmaxSet_nonempty x
    let S := argmaxSet x
    let m : ℝ := (S.ncard : ℝ)
    let u := fun k ↦ topNorm h k x i₀
    have hm_nat : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨i₀, hi₀⟩
    have hm_pos : 0 < m := Nat.cast_pos.mpr hm_nat
    have hm_ge : 1 ≤ m := Nat.one_le_cast.mpr hm_nat
    have hu_mono : StrictMono u := complete_graph_u_strictMono hh hnn hne_pos hother hi₀
    have hu_pos : ∀ k, 0 < u k := fun k ↦
      (complete_graph_ratio_step hh hnn hne_pos hi₀ (Classical.choose_spec hother).1 k).1
    have hu_mem : ∀ k, u k ∈ Set.Icc 0 1 := fun k ↦ by
      dsimp only [u]; rw [topNorm_def]; exact (hx.actGraphNormIter hh k).graphNorm_mem_Icc i₀
    have hu_le : ∀ k, u k ≤ 1 / m := fun k ↦ by
      have hxk := hx.actGraphNormIter hh k
      have hsum := complete_graph_norm_sum_argmax_of_eq hxk
        (argmaxSet_actGraphNormIter_top hh hx k) hi₀
      rw [← topNorm_def] at hsum
      have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x), topNorm h k x j :=
        Finset.sum_nonneg fun j _ ↦ by rw [topNorm_def]; exact hxk.graphNorm_nonneg j
      exact (le_div_iff₀ hm_pos).mpr (by linarith)
    let L : ℝ := ⨆ k, u k
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds L) :=
      tendsto_atTop_ciSup hu_mono.monotone ⟨1 / m, Set.forall_mem_range.mpr hu_le⟩
    have hL_le : L ≤ 1 / m := ciSup_le hu_le
    have hu_lt_L : ∀ k, u k < L := fun k ↦ lt_of_lt_of_le (hu_mono (Nat.lt_succ_self k))
      (le_ciSup ⟨1 / m, Set.forall_mem_range.mpr hu_le⟩ (k + 1))
    have hL_pos : 0 < L := lt_trans (hu_pos 0) (hu_lt_L 0)
    have hL_eq : L = 1 / m := by
      by_contra hL_ne
      have hL_lt : L < 1 / m := lt_of_le_of_ne hL_le hL_ne
      let r := fun (j : V) (k : ℕ) ↦ topNorm h k x j / u k
      have hr_nonneg : ∀ j k, 0 ≤ r j k := fun j k ↦
        div_nonneg (by rw [topNorm_def]; exact (hx.actGraphNormIter hh k).graphNorm_nonneg j)
          (hu_pos k).le
      let q : V → ℝ := fun j ↦ ⨅ k, r j k
      have hq_tendsto : ∀ j ∉ S, Filter.Tendsto (r j) Filter.atTop (nhds (q j)) := fun j hj ↦
        tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦
          (complete_graph_ratio_step hh hnn hne_pos hi₀ hj k).2.2.1)
          ⟨0, Set.forall_mem_range.mpr (hr_nonneg j)⟩
      have hq_lt_one : ∀ j ∉ S, q j < 1 := fun j hj ↦ by
        have hle0 := ciInf_le ⟨0, Set.forall_mem_range.mpr (hr_nonneg j)⟩ 0
        have hr0 : r j 0 = x j / x i₀ := by
          simp only [r, u, topNorm_def, actGraphNormIter_zero, graphNorm_top_apply]
          rw [div_div_div_cancel_right₀ (sum_pos_of_isNormalizable_top hx).ne']
        have hi₀_pos : 0 < x i₀ := lt_of_lt_of_le (Classical.choose_spec hne_pos) (hi₀ _)
        exact lt_of_le_of_lt (hle0.trans_eq hr0)
          ((div_lt_one hi₀_pos).mpr (lt_of_notMem_argmaxSet hi₀ hj))
      have hinv_lim : 1 / L = m + ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x), q j := by
        have hsum_t : Filter.Tendsto (fun k ↦ m +
            ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x), r j k) Filter.atTop
            (nhds (m + ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x), q j)) :=
          tendsto_const_nhds.add (tendsto_finset_sum_nat _ r q fun j hj ↦
            hq_tendsto j (Finset.mem_filter.mp hj).2)
        have hinv_eq : ∀ k, 1 / u k = m + ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x), r j k :=
          fun k ↦ topNorm_inv_eq hh hx hi₀ (hu_pos k)
        simp_rw [← hinv_eq] at hsum_t
        exact tendsto_nhds_unique (tendsto_const_nhds.div hu_tendsto hL_pos.ne') hsum_t
      have hsum_q_pos : 0 < ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x), q j := by
        have hm_lt : m < 1 / L := (lt_div_iff₀ hL_pos).mpr
          (by simpa [mul_comm] using (lt_div_iff₀ hm_pos).mp hL_lt)
        linarith
      obtain ⟨j₀, hj₀_mem, hqj₀_pos⟩ :
          ∃ j₀ ∈ Finset.univ.filter (· ∉ argmaxSet x), 0 < q j₀ := by
        by_contra! hle; linarith [Finset.sum_nonpos hle]
      have hj₀ : j₀ ∉ S := (Finset.mem_filter.mp hj₀_mem).2
      let w := q j₀ * L
      have hw_pos : 0 < w := mul_pos hqj₀_pos hL_pos
      have hw_lt_L : w < L := mul_lt_of_lt_one_left hL_pos (hq_lt_one j₀ hj₀)
      have hyj₀_tendsto : Filter.Tendsto (fun k ↦ topNorm h k x j₀) Filter.atTop (nhds w) := by
        have heq : (fun k ↦ topNorm h k x j₀) = fun k ↦ r j₀ k * u k := by
          ext k; simp only [r]; field_simp [(hu_pos k).ne']
        rw [heq]; exact (hq_tendsto j₀ hj₀).mul hu_tendsto
      have hw_lt_half : w < 1 / 2 := by
        rcases le_or_gt L (1 / 2) with hL_half | hL_half
        · exact lt_of_lt_of_le hw_lt_L hL_half
        · have hsum_le : ∀ k, u k + topNorm h k x j₀ ≤ 1 := fun k ↦ by
            have hxk := hx.actGraphNormIter hh k
            have h1 := graphNorm_top_sum_eq_one hxk
            have h2 := Finset.add_le_sum (fun l _ ↦ hxk.graphNorm_nonneg l)
              (Finset.mem_univ i₀) (Finset.mem_univ j₀) (fun heq ↦ hj₀ (heq ▸ hi₀))
            dsimp only [u]; rw [topNorm_def]; linarith
          linarith [le_of_tendsto (hu_tendsto.add hyj₀_tendsto)
            (Filter.Eventually.of_forall hsum_le)]
      have hhw_tendsto :
          Filter.Tendsto (fun k ↦ h (topNorm h k x j₀)) Filter.atTop (nhds (h w)) :=
        (hh.continuousAt_of_mem_Ioo_ne_half hw_pos (lt_trans hw_lt_half (by norm_num))
          hw_lt_half.ne).tendsto.comp hyj₀_tendsto
      let Mh : ℝ := ⨆ k, h (u k)
      have hhu_le1 : ∀ k, h (u k) ≤ 1 := fun k ↦ (hh.mapsTo (hu_mem k)).2
      have hhu_tendsto : Filter.Tendsto (fun k ↦ h (u k)) Filter.atTop (nhds Mh) :=
        tendsto_atTop_ciSup (fun _ _ hab ↦ hh.monoOn (hu_mem _) (hu_mem _)
          (hu_mono.monotone hab)) ⟨1, Set.forall_mem_range.mpr hhu_le1⟩
      have hMh_pos : 0 < Mh := lt_of_lt_of_le (hh.map_pos (hu_pos 0) (hu_mem 0).2)
        (le_ciSup ⟨1, Set.forall_mem_range.mpr hhu_le1⟩ 0)
      have hr_succ_eq : ∀ k, r j₀ (k + 1) = h (topNorm h k x j₀) / h (u k) := fun k ↦ by
        have hsum1 := sum_pos_of_isNormalizable_top (hx.actGraphNormIter hh (k + 1))
        dsimp only [r, u]; rw [topNorm_def, topNorm_def, graphNorm_top_apply, graphNorm_top_apply,
          div_div_div_cancel_right₀ hsum1.ne']
        simp only [actGraphNormIter_succ, actGraphNorm_apply]
      have hq_lim : q j₀ = h w / Mh := by
        have h1 := (Filter.tendsto_add_atTop_iff_nat 1).mpr (hq_tendsto j₀ hj₀)
        have h2 : Filter.Tendsto (fun k ↦ h (topNorm h k x j₀) / h (u k))
            Filter.atTop (nhds (h w / Mh)) := hhw_tendsto.div hhu_tendsto hMh_pos.ne'
        simp_rw [← hr_succ_eq] at h2; exact tendsto_nhds_unique h1 h2
      have hslope_eq : h w / w = Mh / L := by
        have hq_eq : w / L = h w / Mh := by
          rw [← hq_lim]; simp only [w]; field_simp [hL_pos.ne']
        field_simp [hw_pos.ne', hL_pos.ne', hMh_pos.ne'] at hq_eq ⊢; linarith
      have hslope_lt : h w / w < Mh / L := by
        rcases le_or_gt L (1 / 2) with hL_half | hL_half
        · obtain ⟨k₀, hk₀⟩ := (hu_tendsto.eventually (Ioi_mem_nhds hw_lt_L)).exists
          have hsec0 := hh.div_self_lt_of_lt_le_half hw_pos hk₀ (le_trans (hu_lt_L k₀).le hL_half)
          have hle_div : h (u k₀) / u k₀ ≤ Mh / L :=
            le_of_tendsto_of_tendsto tendsto_const_nhds (hhu_tendsto.div hu_tendsto hL_pos.ne')
              (Filter.eventually_atTop.mpr ⟨k₀ + 1, fun k hk ↦ (hh.div_self_lt_of_lt_le_half
                (hu_pos k₀) (hu_mono hk) (le_trans (hu_lt_L k).le hL_half)).le⟩)
          exact lt_of_lt_of_le hsec0 hle_div
        · have hL_lt1 : L < 1 := lt_of_lt_of_le hL_lt (div_le_self zero_le_one hm_ge)
          have hMh_eq : Mh = h L := tendsto_nhds_unique hhu_tendsto
            ((hh.continuousAt_of_mem_Ioo_ne_half hL_pos hL_lt1 hL_half.ne').tendsto.comp
              hu_tendsto)
          rw [hMh_eq]
          exact (div_lt_iff₀ hw_pos).mpr (hh.secant_lt hw_pos hw_lt_half hw_lt_L hL_lt1.le)
      exact hslope_lt.ne hslope_eq
    have hu_tendsto_m : Filter.Tendsto u Filter.atTop (nhds (1 / m)) := hL_eq ▸ hu_tendsto
    have hsucc_tendsto :
        Filter.Tendsto (fun k ↦ actGraphNormIter (⊤ : SimpleGraph V) h (k + 1) x) Filter.atTop
          (nhds ((h (1 / m)) • indVec S)) := by
      rw [tendsto_pi_nhds]; intro i; rw [Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ S
      · rw [indVec_apply_mem hi, mul_one]
        have heq_i : (fun k ↦ actGraphNormIter (⊤ : SimpleGraph V) h (k + 1) x i) =
            fun k ↦ h (u k) := by
          ext k; have hxk := hx.actGraphNormIter hh k
          rw [actGraphNormIter_succ, actGraphNorm_apply]
          have harg_g : argmaxSet (topNorm h k x) = S := by
            rw [topNorm_def, argmaxSet_graphNorm_top hxk, argmaxSet_actGraphNormIter_top hh hx k]
          dsimp only [u]; rw [← topNorm_def]
          exact congrArg h (eq_of_mem_argmaxSet
            (show i ∈ argmaxSet (topNorm h k x) by rwa [harg_g])
            (show i₀ ∈ argmaxSet (topNorm h k x) by rwa [harg_g]))
        rw [heq_i]; exact hcont.tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto_m, Filter.Eventually.of_forall hu_le⟩)
      · rw [indVec_apply_notMem hi, mul_zero]
        have hyi_le : ∀ k, topNorm h k x i ≤ 1 - m * u k := fun k ↦ by
          have hxk := hx.actGraphNormIter hh k
          have hsum := complete_graph_norm_sum_argmax_of_eq hxk
            (argmaxSet_actGraphNormIter_top hh hx k) hi₀
          rw [← topNorm_def] at hsum
          have hi' : i ∉ argmaxSet x := hi
          have hle_sum : topNorm h k x i ≤
              ∑ j ∈ Finset.univ.filter (· ∉ argmaxSet x), topNorm h k x j :=
            Finset.single_le_sum (fun j _ ↦ by rw [topNorm_def]; exact hxk.graphNorm_nonneg j)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩)
          linarith
        have h1m_tendsto : Filter.Tendsto (fun k ↦ 1 - m * u k) Filter.atTop (nhds 0) := by
          have hmul : Filter.Tendsto (fun k ↦ 1 - m * u k) Filter.atTop
              (nhds (1 - m * (1 / m))) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.mul hu_tendsto_m)
          rw [mul_one_div_cancel hm_pos.ne', sub_self] at hmul; exact hmul
        have hyi_tendsto : Filter.Tendsto (fun k ↦ topNorm h k x i) Filter.atTop (nhds 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1m_tendsto
            (fun k ↦ by rw [topNorm_def]; exact (hx.actGraphNormIter hh k).graphNorm_nonneg i)
            hyi_le
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hyi_tendsto
          (fun k ↦ by rw [actGraphNormIter_succ, actGraphNorm_apply]
                      exact (hh.mapsTo ((hx.actGraphNormIter hh k).graphNorm_mem_Icc i)).1)
          (fun k ↦ by
            rw [actGraphNormIter_succ, actGraphNorm_apply, ← topNorm_def]
            exact hh.le_self_of_mem_Icc_half
              ⟨by rw [topNorm_def]; exact (hx.actGraphNormIter hh k).graphNorm_nonneg i,
                (complete_graph_ratio_step hh hnn hne_pos hi₀ hi k).2.1.le⟩)
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hsucc_tendsto
  · push Not at hother
    exact tendsto_atTop_of_eventually_const fun k hk ↦
      complete_graph_argmax_eq_of_zero_outside hh hnn hne_pos
        (fun j hj ↦ le_antisymm (hother j hj) (hnn j)) hk

/-- Convergence on complete graphs: if `x` has a unique nonzero maximum at `m₀`, then
`actGraphNormIter ⊤ h k x` converges to `indVec {m₀}` for any activation function
left-continuous at `1`. -/
theorem complete_graph_convergence [Fintype V] {h : ℝ → ℝ} {x : V → ℝ} {m₀ : V}
    (hh : IsActivationFun h) (hcont : ContinuousWithinAt h (Set.Iic 1) 1)
    (hnn : ∀ i, 0 ≤ x i) (hm₀_pos : 0 < x m₀) (hmax : ∀ i ≠ m₀, x i < x m₀) :
    Filter.Tendsto (fun k ↦ actGraphNormIter (⊤ : SimpleGraph V) h k x) Filter.atTop
      (nhds (indVec {m₀})) := by
  have : Nonempty V := ⟨m₀⟩
  have harg : argmaxSet x = {m₀} := by
    ext i; simp only [mem_argmaxSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hi ↦ by by_contra hne; linarith [hi m₀, hmax i hne], fun hi j ↦ ?_⟩
    rw [hi]; rcases eq_or_ne j m₀ with rfl | hj
    · exact le_rfl
    · exact (hmax j hj).le
  have hncard : ((argmaxSet x).ncard : ℝ) = 1 := by
    rw [harg, Set.ncard_singleton, Nat.cast_one]
  simpa [harg, hncard, hh.map_one] using complete_graph_argmax_convergence hh
    (by simpa [hncard] using hcont) hnn ⟨m₀, hm₀_pos⟩

/-- Counterexample on `K_2` showing that left-continuity of `h` at `1` cannot be omitted in
`complete_graph_convergence`: `h t = if t < 1 then t^2 / 2 else 1` is a valid activation
function, yet `actGraphNormIter ⊤ h k ![2, 1]` converges to `![1 / 2, 0] ≠ indVec {0}`. -/
theorem complete_graph_discontinuous_counterexample :
    let h : ℝ → ℝ := fun t ↦ if t < 1 then t ^ 2 / 2 else 1
    let x : Fin 2 → ℝ := ![2, 1]
    IsActivationFun h ∧
      Filter.Tendsto (fun k ↦ actGraphNormIter (⊤ : SimpleGraph (Fin 2)) h k x)
        Filter.atTop (nhds ![1 / 2, 0]) ∧
      (![1 / 2, 0] : Fin 2 → ℝ) ≠ indVec ({0} : Set (Fin 2)) := by
  intro h x
  have hh : IsActivationFun h := by
    refine ⟨fun t ht ↦ ?_, by simp [h], by simp [h], Or.inl ⟨convex_Icc 0 1, ?_⟩⟩
    · simp only [h]; split_ifs with hlt
      · exact ⟨by positivity, by nlinarith [ht.1, hlt]⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · suffices hmain : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, u < v →
          ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → h (a • u + b • v) < a • h u + b • h v by
        intro u hu v hv huv a b ha hb hab
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact hmain u hu v hv hlt a b ha hb hab
        · rw [add_comm (a • u), add_comm (a • h u)]
          exact hmain v hv u hu hgt b a hb ha (by linarith)
      intro u hu v hv huv a b ha hb hab
      have hu1 : u < 1 := lt_of_lt_of_le huv hv.2
      rcases eq_or_lt_of_le hv.2 with rfl | hv1
      · have hcomb1 : a * u + b * 1 < 1 := by nlinarith
        simp only [smul_eq_mul, h, hcomb1, hu1, lt_irrefl, ↓reduceIte]
        have hdiff : (a * (u ^ 2 / 2) + b * 1) - (a * u + b * 1) ^ 2 / 2 =
            b * (b + 2 * a * (1 - u) + a * u ^ 2) / 2 := by
          have : b = 1 - a := by linarith
          subst this; ring
        have hpos : 0 < b * (b + 2 * a * (1 - u) + a * u ^ 2) / 2 := by
          nlinarith [mul_pos ha (sub_pos.mpr hu1), mul_nonneg ha.le (sq_nonneg u)]
        nlinarith
      · have hcomb1 : a * u + b * v < 1 := by nlinarith
        simp only [smul_eq_mul, h, hcomb1, hu1, hv1, ↓reduceIte]
        have hdiff : (a * (u ^ 2 / 2) + b * (v ^ 2 / 2)) - (a * u + b * v) ^ 2 / 2 =
            a * b * (u - v) ^ 2 / 2 := by
          have : a = 1 - b := by linarith
          subst this; ring
        have hpos : 0 < a * b * (u - v) ^ 2 / 2 :=
          div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv.ne))) two_pos
        nlinarith
  have h_lt : ∀ t < 1, h t = t ^ 2 / 2 := fun t ht ↦ ite_eq_left_iff.mpr fun hn ↦ absurd ht hn
  let g : ℕ → Fin 2 → ℝ := fun k ↦ actGraphNormIter (⊤ : SimpleGraph (Fin 2)) h k x
  have hs : ∀ k, g k 0 + g k 1 = ∑ j : Fin 2, g k j := fun _ ↦ by simp [Fin.sum_univ_two]
  have hpos_k : ∀ k, 0 < g k 0 ∧ 0 < g k 1 := fun k ↦ by
    induction k with
    | zero => simp [g, x]
    | succ k ih =>
      obtain ⟨ha, hb⟩ := ih
      have h0 := (div_lt_one (add_pos ha hb)).mpr (by linarith : g k 0 < g k 0 + g k 1)
      have h1 := (div_lt_one (add_pos ha hb)).mpr (by linarith : g k 1 < g k 0 + g k 1)
      change 0 < actGraphNormIter (⊤ : SimpleGraph (Fin 2)) h (k + 1) x 0 ∧
        0 < actGraphNormIter (⊤ : SimpleGraph (Fin 2)) h (k + 1) x 1
      simp only [actGraphNormIter_succ, actGraphNorm_top_apply]
      rw [← hs k, h_lt _ h0, h_lt _ h1]; exact ⟨by positivity, by positivity⟩
  have hstep_val : ∀ (k : ℕ) (i : Fin 2), g (k + 1) i = (g k i / (g k 0 + g k 1)) ^ 2 / 2 := by
    intro k i; obtain ⟨ha, hb⟩ := hpos_k k
    have hlt : g k i / (g k 0 + g k 1) < 1 := by
      rw [div_lt_one (add_pos ha hb)]; fin_cases i <;> (dsimp; linarith)
    change actGraphNormIter (⊤ : SimpleGraph (Fin 2)) h (k + 1) x i = _
    simp only [actGraphNormIter_succ, actGraphNorm_top_apply]
    change h (g k i / ∑ j : Fin 2, g k j) = _; rw [← hs k, h_lt _ hlt]
  let r : ℕ → ℝ := fun k ↦ g k 1 / g k 0
  have hr_step : ∀ k, r (k + 1) = (r k) ^ 2 := fun k ↦ by
    obtain ⟨ha, hb⟩ := hpos_k k
    simp only [r, hstep_val k 0, hstep_val k 1]; field_simp [ha.ne', (add_pos ha hb).ne']
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k ↦ div_nonneg (hpos_k k).2.le (hpos_k k).1.le
  have hr_le_half : ∀ k, r k ≤ 1 / 2 := fun k ↦ by
    induction k with
    | zero => norm_num [r, g, x]
    | succ k ih => rw [hr_step]; nlinarith [hr_nonneg k]
  have hr_le_pow : ∀ k, r k ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num [r, g, x]
    | succ k ih =>
      calc r (k + 1) = r k * r k := by rw [hr_step, sq]
        _ ≤ (1 / 2 : ℝ) ^ k * (1 / 2) :=
          mul_le_mul ih (hr_le_half k) (hr_nonneg k) (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hr_nonneg hr_le_pow
  have hx0_tendsto : Filter.Tendsto (fun k ↦ g k 0) Filter.atTop (nhds (1 / 2)) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hx0_eq : ∀ k, g (k + 1) 0 = (1 / (1 + r k)) ^ 2 / 2 := fun k ↦ by
      obtain ⟨ha, hb⟩ := hpos_k k
      simp only [hstep_val k 0, r]; field_simp [ha.ne', (add_pos ha hb).ne']
    simp_rw [hx0_eq]
    have hlim : Filter.Tendsto (fun k ↦ (1 / (1 + r k)) ^ 2 / 2) Filter.atTop
        (nhds ((1 / (1 + 0)) ^ 2 / 2)) :=
      ((tendsto_const_nhds.div (tendsto_const_nhds.add hr_tendsto) (by norm_num)).pow
        2).div_const 2
    simpa using hlim
  have hx1_tendsto : Filter.Tendsto (fun k ↦ g k 1) Filter.atTop (nhds 0) := by
    have heq : (fun k ↦ g k 1) = fun k ↦ r k * g k 0 := by
      ext k; simp only [r]; field_simp [(hpos_k k).1.ne']
    rw [heq]; simpa using hr_tendsto.mul hx0_tendsto
  refine ⟨hh, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro i; fin_cases i <;> [simpa using hx0_tendsto; simpa using hx1_tendsto]
  · intro heq; have h0 := congr_fun heq 0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0

end CompleteGraphs

section Path3AndTaco

private theorem pathGraph3_sum_0 (x : Fin 3 → ℝ) :
    x 0 + ∑ j ∈ (SimpleGraph.pathGraph 3).neighborFinset 0, x j = x 0 + x 1 := by
  have hs : (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by
    ext j; fin_cases j <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  rw [hs, Finset.sum_singleton]

private theorem pathGraph3_sum_1 (x : Fin 3 → ℝ) :
    x 1 + ∑ j ∈ (SimpleGraph.pathGraph 3).neighborFinset 1, x j = x 0 + x 1 + x 2 := by
  have hs : (SimpleGraph.pathGraph 3).neighborFinset 1 = {0, 2} := by
    ext j; fin_cases j <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  rw [hs, Finset.sum_pair (by decide)]; ring

private theorem pathGraph3_sum_2 (x : Fin 3 → ℝ) :
    x 2 + ∑ j ∈ (SimpleGraph.pathGraph 3).neighborFinset 2, x j = x 1 + x 2 := by
  have hs : (SimpleGraph.pathGraph 3).neighborFinset 2 = {1} := by
    ext j; fin_cases j <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  rw [hs, Finset.sum_singleton]; ring

/-- Explicit component formula for unactivated normalization on the path graph `P_3`. -/
theorem graphNorm_pathGraph3_apply (x : Fin 3 → ℝ) :
    graphNorm (SimpleGraph.pathGraph 3) x =
      ![x 0 / (x 0 + x 1), x 1 / (x 0 + x 1 + x 2), x 2 / (x 1 + x 2)] := by
  ext i; fin_cases i <;>
    simp [graphNorm_apply, pathGraph3_sum_0, pathGraph3_sum_1, pathGraph3_sum_2]

/-- Normalizability on `P_3` for nonnegative weights: `(P_3, x)` is normalizable iff
`0 < x 0 + x 1` and `0 < x 1 + x 2`. -/
theorem isNormalizable_pathGraph3_iff {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    IsNormalizable (SimpleGraph.pathGraph 3) x ↔ 0 < x 0 + x 1 ∧ 0 < x 1 + x 2 := by
  rw [isNormalizable_iff]; refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun ⟨h0, h2⟩ ↦ ⟨hx, fun i ↦ ?_⟩⟩
  · exact ⟨by simpa [pathGraph3_sum_0] using hp 0, by simpa [pathGraph3_sum_2] using hp 2⟩
  · fin_cases i <;> dsimp
    · simpa [pathGraph3_sum_0] using h0
    · rw [pathGraph3_sum_1]; linarith [hx 2]
    · simpa [pathGraph3_sum_2] using h2

/-- Non-normalizable independent sets of `P_3`: `∅`, `{0}`, and `{2}` correspond to `![0, 0, 0]`,
`![1, 0, 0]`, and `![0, 0, 1]`, which are non-maximal independent sets and non-normalizable. -/
theorem pathGraph3_nonNormalizable_indepSets :
    let G := SimpleGraph.pathGraph 3
    (indVec (∅ : Set (Fin 3)) = ![0, 0, 0] ∧ G.IsIndepSet (∅ : Set (Fin 3)) ∧
      ¬ Maximal G.IsIndepSet (∅ : Set (Fin 3)) ∧ ¬ IsNormalizable G (![0, 0, 0])) ∧
    (indVec ({0} : Set (Fin 3)) = ![1, 0, 0] ∧ G.IsIndepSet ({0} : Set (Fin 3)) ∧
      ¬ Maximal G.IsIndepSet ({0} : Set (Fin 3)) ∧ ¬ IsNormalizable G (![1, 0, 0])) ∧
    (indVec ({2} : Set (Fin 3)) = ![0, 0, 1] ∧ G.IsIndepSet ({2} : Set (Fin 3)) ∧
      ¬ Maximal G.IsIndepSet ({2} : Set (Fin 3)) ∧ ¬ IsNormalizable G (![0, 0, 1])) := by
  intro G
  have hind0 : G.IsIndepSet (∅ : Set (Fin 3)) := fun _ hi ↦ False.elim hi
  have hind1 : G.IsIndepSet ({0} : Set (Fin 3)) := fun _ hi _ hj hij ↦ by simp_all
  have hind2 : G.IsIndepSet ({2} : Set (Fin 3)) := fun _ hi _ hj hij ↦ by simp_all
  have hv0 : indVec (∅ : Set (Fin 3)) = ![0, 0, 0] := by ext i; fin_cases i <;> simp
  have hv1 : indVec ({0} : Set (Fin 3)) = ![1, 0, 0] := by ext i; fin_cases i <;> simp
  have hv2 : indVec ({2} : Set (Fin 3)) = ![0, 0, 1] := by ext i; fin_cases i <;> simp
  have hnn : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → ∀ i, 0 ≤ (![a, b, c] : Fin 3 → ℝ) i :=
    fun a b c ha hb hc i ↦ by fin_cases i <;> assumption
  have hn0 : ¬ IsNormalizable G ![0, 0, 0] := by
    rw [isNormalizable_pathGraph3_iff (hnn 0 0 0 le_rfl le_rfl le_rfl)]; norm_num
  have hn1 : ¬ IsNormalizable G ![1, 0, 0] := by
    rw [isNormalizable_pathGraph3_iff (hnn 1 0 0 zero_le_one le_rfl le_rfl)]; norm_num
  have hn2 : ¬ IsNormalizable G ![0, 0, 1] := by
    rw [isNormalizable_pathGraph3_iff (hnn 0 0 1 le_rfl le_rfl zero_le_one)]; norm_num
  refine ⟨⟨hv0, hind0, ?_, hn0⟩, ⟨hv1, hind1, ?_, hn1⟩, ⟨hv2, hind2, ?_, hn2⟩⟩ <;>
    rw [← isNormalizable_indVec_iff_maximal_isIndepSet (by assumption)] <;> simp_all

/-- Maximal independent sets of `P_3`: `{0, 2}` and `{1}` correspond to `![1, 0, 1]` and
`![0, 1, 0]`, which are maximal independent sets and normalizable. -/
theorem pathGraph3_maximal_indepSets :
    let G := SimpleGraph.pathGraph 3
    (indVec ({0, 2} : Set (Fin 3)) = ![1, 0, 1] ∧
      Maximal G.IsIndepSet ({0, 2} : Set (Fin 3)) ∧ IsNormalizable G (![1, 0, 1])) ∧
    (indVec ({1} : Set (Fin 3)) = ![0, 1, 0] ∧
      Maximal G.IsIndepSet ({1} : Set (Fin 3)) ∧ IsNormalizable G (![0, 1, 0])) := by
  intro G
  have hind02 : G.IsIndepSet ({0, 2} : Set (Fin 3)) := fun i hi j hj hij hadj ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [G, SimpleGraph.pathGraph_adj]
  have hind1 : G.IsIndepSet ({1} : Set (Fin 3)) := fun _ hi _ hj hij ↦ by simp_all
  have hv02 : indVec ({0, 2} : Set (Fin 3)) = ![1, 0, 1] := by ext i; fin_cases i <;> simp
  have hv1 : indVec ({1} : Set (Fin 3)) = ![0, 1, 0] := by ext i; fin_cases i <;> simp
  have hn02 : IsNormalizable G ![1, 0, 1] := by
    rw [isNormalizable_pathGraph3_iff (fun i ↦ by fin_cases i <;> norm_num)]; norm_num
  have hn1 : IsNormalizable G ![0, 1, 0] := by
    rw [isNormalizable_pathGraph3_iff (fun i ↦ by fin_cases i <;> norm_num)]; norm_num
  refine ⟨⟨hv02, ?_, hn02⟩, ⟨hv1, ?_, hn1⟩⟩ <;>
    [rwa [← isNormalizable_indVec_iff_maximal_isIndepSet hind02, hv02];
     rwa [← isNormalizable_indVec_iff_maximal_isIndepSet hind1, hv1]]

/-- Any normalizable weight vector on `P_3` maps onto the Taco algebraic surface
`u * v * w + u * w - u - v - w + 1 = 0`. -/
theorem taco_eq_zero_of_graphNorm_pathGraph3 {x : Fin 3 → ℝ}
    (hx : IsNormalizable (SimpleGraph.pathGraph 3) x) :
    graphNorm (SimpleGraph.pathGraph 3) x 0 * graphNorm (SimpleGraph.pathGraph 3) x 1 *
        graphNorm (SimpleGraph.pathGraph 3) x 2 +
      graphNorm (SimpleGraph.pathGraph 3) x 0 * graphNorm (SimpleGraph.pathGraph 3) x 2 -
      graphNorm (SimpleGraph.pathGraph 3) x 0 -
      graphNorm (SimpleGraph.pathGraph 3) x 1 -
      graphNorm (SimpleGraph.pathGraph 3) x 2 + 1 = 0 := by
  have hnn : ∀ i, 0 ≤ x i := ((isNormalizable_def _ _).mp hx).1
  obtain ⟨h01, h12⟩ := (isNormalizable_pathGraph3_iff hnn).mp hx
  have h012 : 0 < x 0 + x 1 + x 2 := by linarith [hnn 2]
  rw [graphNorm_pathGraph3_apply]
  change (x 0 / (x 0 + x 1)) * (x 1 / (x 0 + x 1 + x 2)) * (x 2 / (x 1 + x 2)) +
    (x 0 / (x 0 + x 1)) * (x 2 / (x 1 + x 2)) - x 0 / (x 0 + x 1) -
    x 1 / (x 0 + x 1 + x 2) - x 2 / (x 1 + x 2) + 1 = 0
  field_simp [h01.ne', h012.ne', h12.ne']; ring

/-- Interior Taco surface characterization: `(u, v, w) ∈ (0, 1)^3` lies on the Taco surface
iff `![u, v, w]` is the `P_3`-normalization of a strictly positive weight vector. -/
theorem mem_Ioo_taco_iff {u v w : ℝ} (hu : u ∈ Set.Ioo 0 1) (_hv : v ∈ Set.Ioo 0 1)
    (hw : w ∈ Set.Ioo 0 1) :
    u * v * w + u * w - u - v - w + 1 = 0 ↔
      ∃ x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ graphNorm (SimpleGraph.pathGraph 3) x = ![u, v, w] := by
  refine ⟨fun htaco ↦ ⟨![u / (1 - u), 1, w / (1 - w)], fun i ↦ ?_, ?_⟩, fun ⟨x, hx, heq⟩ ↦ ?_⟩
  · fin_cases i <;> [exact div_pos hu.1 (sub_pos.mpr hu.2); exact zero_lt_one;
      exact div_pos hw.1 (sub_pos.mpr hw.2)]
  · have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have h1w : 1 - w ≠ 0 := (sub_pos.mpr hw.2).ne'
    have huw : 1 - u * w ≠ 0 := sub_ne_zero.mpr (by nlinarith [hu.1, hu.2, hw.1, hw.2])
    rw [graphNorm_pathGraph3_apply]; ext i; fin_cases i
    · change (u / (1 - u)) / (u / (1 - u) + 1) = u; field_simp [h1u]; ring
    · change (1 : ℝ) / (u / (1 - u) + 1 + w / (1 - w)) = v
      have hden : u / (1 - u) + 1 + w / (1 - w) = (1 - u * w) / ((1 - u) * (1 - w)) := by
        field_simp [h1u, h1w]; ring
      rw [hden, one_div, inv_div, div_eq_iff huw]; linear_combination htaco
    · change (w / (1 - w)) / (1 + w / (1 - w)) = w; field_simp [h1w]; ring
  · have ht := taco_eq_zero_of_graphNorm_pathGraph3 (IsNormalizable.of_pos hx)
    rwa [heq] at ht

end Path3AndTaco

section NormalizationGeometry

/-- Projective ray injectivity: the image of normalizable weights under `graphNorm G` intersects
each line through the origin in `ℝ^V` at most once. -/
theorem graphNorm_ray_injective {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {x z : V → ℝ} (hx : IsNormalizable G x) (hz : IsNormalizable G z)
    {k : ℝ} (heq : k • graphNorm G x = graphNorm G z) : k = 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨v, hvx⟩ : (supp x).Nonempty := by
    rcases ((isNormalizable_def G x).mp hx).2 v₀ with h0 | ⟨j, _, hj⟩
    · exact ⟨v₀, (mem_supp_iff x v₀).mpr h0⟩
    · exact ⟨j, (mem_supp_iff x j).mpr hj⟩
  have hBx_pos := ((isNormalizable_iff_mulVec G x).mp hx).2
  have hBz_pos := ((isNormalizable_iff_mulVec G z).mp hz).2
  have hdot_pos : 0 < x ⬝ᵥ (shiftedAdjMatrix G *ᵥ z) := by
    simp only [dotProduct]
    exact lt_of_lt_of_le (mul_pos ((mem_supp_iff x v).mp hvx) (hBz_pos v))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (((isNormalizable_def G x).mp hx).1 i)
        (hBz_pos i).le) (Finset.mem_univ v))
  have hsum_eq : k * (x ⬝ᵥ (shiftedAdjMatrix G *ᵥ z)) = z ⬝ᵥ (shiftedAdjMatrix G *ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congr_fun heq i
    simp only [Pi.smul_apply, smul_eq_mul, graphNorm_eq_hadamardDiv, hadamardDiv_apply] at hi
    rw [← mul_div_assoc] at hi
    linarith [(div_eq_div_iff (hBx_pos i).ne' (hBz_pos i).ne').mp hi]
  rw [(shiftedAdjMatrix_isSymm G).dotProduct_mulVec_comm] at hsum_eq hdot_pos; nlinarith

/-- Ray uniqueness on the interior Taco surface: if `(u, v, w), (u', v', w') ∈ (0, 1)^3` lie
on the Taco surface and on the same line `k • ![u, v, w] = ![u', v', w']`, then `k = 1`. -/
theorem taco_ray_unique {u v w u' v' w' k : ℝ}
    (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1) (hw : w ∈ Set.Ioo 0 1)
    (hu' : u' ∈ Set.Ioo 0 1) (hv' : v' ∈ Set.Ioo 0 1) (hw' : w' ∈ Set.Ioo 0 1)
    (ht : u * v * w + u * w - u - v - w + 1 = 0)
    (ht' : u' * v' * w' + u' * w' - u' - v' - w' + 1 = 0)
    (heq : k • ![u, v, w] = ![u', v', w']) : k = 1 := by
  obtain ⟨x, hx, hgx⟩ := (mem_Ioo_taco_iff hu hv hw).mp ht
  obtain ⟨z, hz, hgz⟩ := (mem_Ioo_taco_iff hu' hv' hw').mp ht'
  rw [← hgx, ← hgz] at heq
  exact graphNorm_ray_injective (SimpleGraph.pathGraph 3)
    (IsNormalizable.of_pos hx) (IsNormalizable.of_pos hz) heq

private lemma adj_ratio_eq_of_laplacian_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V → ℝ} (hx : ∀ i, 0 < x i)
    (hrow : ∀ i : V, ∑ j ∈ G.neighborFinset i, (x i * y j - y i * x j) = 0)
    {a b : V} (hab : G.Adj a b) : y a / x a = y b / x b := by
  let f : V → V → ℝ := fun i j ↦ (y i / x i) * (x i * y j - y i * x j)
  have hsum1 : ∑ i : V, ∑ j ∈ G.neighborFinset i, f i j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp only [f, ← Finset.mul_sum, hrow i, mul_zero]
  have hswap : ∑ i : V, ∑ j ∈ G.neighborFinset i, f j i =
      ∑ i : V, ∑ j ∈ G.neighborFinset i, f i j := by
    have hsplit : ∀ g : V → V → ℝ, ∑ i : V, ∑ j ∈ G.neighborFinset i, g i j =
        ∑ i : V, ∑ j : V, if G.Adj i j then g i j else 0 := fun g ↦
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
    rw [hsplit, hsplit, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [G.adj_comm]
  have hdirichlet :
      ∑ i : V, ∑ j ∈ G.neighborFinset i, x i * x j * (y i / x i - y j / x j) ^ 2 = 0 := by
    have hid (i j : V) : x i * x j * (y i / x i - y j / x j) ^ 2 = -(f i j + f j i) := by
      simp only [f]; field_simp [(hx i).ne', (hx j).ne']; ring
    simp_rw [hid, Finset.sum_neg_distrib, Finset.sum_add_distrib, hswap, hsum1, add_zero,
      neg_zero]
  have hterm_nn (i : V) :
      0 ≤ ∑ j ∈ G.neighborFinset i, x i * x j * (y i / x i - y j / x j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hx i).le (hx j).le) (sq_nonneg _)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nn i)).mp hdirichlet a
    (Finset.mem_univ a)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
    mul_nonneg (mul_nonneg (hx a).le (hx j).le) (sq_nonneg _))).mp ha b
    ((G.mem_neighborFinset a b).mpr hab)
  rcases mul_eq_zero.mp hterm with hxy | hsq
  · exact False.elim (mul_ne_zero (hx a).ne' (hx b).ne' hxy)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma walk_ratio_eq_of_adj {V : Type*} {G : SimpleGraph V} {x v : V → ℝ}
    (hadj : ∀ {a b : V}, G.Adj a b → v a / x a = v b / x b) :
    ∀ {u w : V}, G.Walk u w → v u / x u = v w / x w
  | _, _, .nil => rfl
  | _, _, .cons h walk => (hadj h).trans (walk_ratio_eq_of_adj hadj walk)

/-- Projective injectivity of `graphNorm G` on strictly positive weights for every connected
graph via the Dirichlet energy identity. -/
theorem graphNorm_injOn_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {x y : V → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (heq : graphNorm G x = graphNorm G y) :
    ∃ k : ℝ, 0 < k ∧ y = k • x := by
  classical
  have hrow : ∀ i : V, ∑ j ∈ G.neighborFinset i, (x i * y j - y i * x j) = 0 := fun i ↦ by
    have hi := congr_fun heq i; rw [graphNorm_apply, graphNorm_apply] at hi
    have hdx : 0 < x i + ∑ j ∈ G.neighborFinset i, x j :=
      add_pos_of_pos_of_nonneg (hx i) (Finset.sum_nonneg fun j _ ↦ (hx j).le)
    have hdy : 0 < y i + ∑ j ∈ G.neighborFinset i, y j :=
      add_pos_of_pos_of_nonneg (hy i) (Finset.sum_nonneg fun j _ ↦ (hy j).le)
    have hcross := (div_eq_div_iff hdx.ne' hdy.ne').mp hi
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
  have hadj_ratio : ∀ {a b : V}, G.Adj a b → y a / x a = y b / x b :=
    adj_ratio_eq_of_laplacian_eq_zero hx hrow
  obtain ⟨v₀⟩ := hconn.nonempty
  refine ⟨y v₀ / x v₀, div_pos (hy v₀) (hx v₀), funext fun v ↦ ?_⟩
  obtain ⟨w⟩ := hconn v₀ v; rw [Pi.smul_apply, smul_eq_mul]
  exact ((eq_div_iff (hx v).ne').mp (walk_ratio_eq_of_adj hadj_ratio w)).symm

/-- Tree injectivity: for any tree `G` and strictly positive weights `x, y`,
`graphNorm G x = graphNorm G y` implies `y = k • x` for some `k > 0`. -/
theorem graphNorm_injOn_pos_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) {x y : V → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (heq : graphNorm G x = graphNorm G y) :
    ∃ k : ℝ, 0 < k ∧ y = k • x :=
  graphNorm_injOn_pos_of_connected hTree.connected hx hy heq

private noncomputable def graphNormFDeriv {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) : (V → ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    let den := x i + ∑ j ∈ G.neighborFinset i, x j
    (den ^ 2)⁻¹ •
      ((∑ j ∈ G.neighborFinset i, x j) • ContinuousLinearMap.proj i -
        x i • ∑ j ∈ G.neighborFinset i, ContinuousLinearMap.proj j)

private lemma hasFDerivAt_graphNorm_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx : IsNormalizable G x) :
    HasFDerivAt (graphNorm G) (graphNormFDeriv G x) x := by
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  let pr (j : V) : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let den := x i + ∑ j ∈ G.neighborFinset i, x j
  have hden_ne : den ≠ 0 := (((isNormalizable_iff G x).mp hx).2 i).ne'
  have hpr (j : V) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : V ↦ ℝ) j x
  have hquot : HasFDerivAt (fun y : V → ℝ ↦ graphNorm G y i)
      (x i • (-(den ^ 2)⁻¹ • (pr i + ∑ j ∈ G.neighborFinset i, pr j)) + den⁻¹ • pr i) x := by
    rw [show (fun y : V → ℝ ↦ graphNorm G y i) =
      fun y ↦ y i * (y i + ∑ j ∈ G.neighborFinset i, y j)⁻¹ from by
        ext y; rw [graphNorm_apply, div_eq_mul_inv]]
    exact (hpr i).mul ((hasDerivAt_inv hden_ne).comp_hasFDerivAt x
      ((hpr i).add (HasFDerivAt.fun_sum fun j _ ↦ hpr j)))
  refine hquot.congr_fderiv ?_; ext v
  simp only [smul_add, neg_smul, smul_neg, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, sum_apply, graphNormFDeriv,
    ContinuousLinearMap.proj_pi, sub_apply, pr]
  dsimp [den] at *; field_simp [hden_ne]; ring

/-- `graphNorm G` is Fréchet differentiable at every normalizable weight vector `x`. -/
theorem differentiableAt_graphNorm {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) : DifferentiableAt ℝ (graphNorm G) x := by
  classical exact (hasFDerivAt_graphNorm_aux G hx).differentiableAt

/-- Explicit component formula for the Fréchet derivative `fderiv ℝ (graphNorm G) x`. -/
theorem fderiv_graphNorm_apply {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsNormalizable G x) (v : V → ℝ) (i : V) :
    fderiv ℝ (graphNorm G) x v i =
      (v i * ∑ j ∈ G.neighborFinset i, x j - x i * ∑ j ∈ G.neighborFinset i, v j) /
        (x i + ∑ j ∈ G.neighborFinset i, x j) ^ 2 := by
  rw [(hasFDerivAt_graphNorm_aux G hx).fderiv]
  simp only [graphNormFDeriv, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, sum_apply, smul_eq_mul]
  ring

/-- Kernel of `fderiv ℝ (graphNorm G) x` at strictly positive `x`: `v` lies in the kernel iff
`v / x` is constant along every edge of `G`. -/
theorem mem_ker_fderiv_graphNorm_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ i, 0 < x i) (v : V → ℝ) :
    v ∈ LinearMap.ker (fderiv ℝ (graphNorm G) x).toLinearMap ↔
      ∀ {a b : V}, G.Adj a b → v a / x a = v b / x b := by
  classical
  have hnorm : IsNormalizable G x := IsNormalizable.of_pos hx
  constructor
  · intro hv a b hab
    have hf0 : ∀ i : V, fderiv ℝ (graphNorm G) x v i = 0 := fun i ↦
      congr_fun (LinearMap.mem_ker.mp hv) i
    have hrow : ∀ i : V, ∑ j ∈ G.neighborFinset i, (x i * v j - v i * x j) = 0 := fun i ↦ by
      have hi := hf0 i; rw [fderiv_graphNorm_apply G hnorm] at hi
      have hden : 0 < (x i + ∑ j ∈ G.neighborFinset i, x j) ^ 2 :=
        sq_pos_of_pos (add_pos_of_pos_of_nonneg (hx i) (Finset.sum_nonneg fun j _ ↦ (hx j).le))
      have hnum : v i * ∑ j ∈ G.neighborFinset i, x j - x i * ∑ j ∈ G.neighborFinset i, v j = 0 :=
        (div_eq_zero_iff.mp hi).resolve_right hden.ne'
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
    exact adj_ratio_eq_of_laplacian_eq_zero hx hrow hab
  · intro hadj
    refine LinearMap.mem_ker.mpr (funext fun i ↦ ?_)
    change fderiv ℝ (graphNorm G) x v i = 0
    rw [fderiv_graphNorm_apply G hnorm]
    have hnum : v i * ∑ j ∈ G.neighborFinset i, x j - x i * ∑ j ∈ G.neighborFinset i, v j =
        ∑ j ∈ G.neighborFinset i, (v i * x j - x i * v j) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum0 : ∑ j ∈ G.neighborFinset i, (v i * x j - x i * v j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h := hadj ((G.mem_neighborFinset i j).mp hj)
        rw [div_eq_div_iff (hx i).ne' (hx j).ne'] at h
        linarith
    rw [hnum, hsum0, zero_div]

/-- Differential rank formula on positive weights: for any finite graph `G` and `x > 0`, the
range of `fderiv ℝ (graphNorm G) x` has dimension `|V| - |G.ConnectedComponent|`. -/
theorem finrank_range_fderiv_graphNorm {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ i, 0 < x i) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (graphNorm G) x).toLinearMap) =
      Fintype.card V - Nat.card G.ConnectedComponent := by
  classical
  let φ : (G.ConnectedComponent → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun c i ↦ c (G.connectedComponentMk i) * x i
      map_add' := fun c₁ c₂ ↦ by ext i; simp [add_mul]
      map_smul' := fun r c ↦ by ext i; simp [mul_assoc] }
  have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦ funext fun q ↦ by
    obtain ⟨i, rfl⟩ := Quot.exists_rep q
    exact mul_right_cancel₀ (hx i).ne' (congr_fun h i)
  have hrange : LinearMap.range φ = LinearMap.ker (fderiv ℝ (graphNorm G) x).toLinearMap := by
    ext v; rw [LinearMap.mem_range, mem_ker_fderiv_graphNorm_iff hx]
    constructor
    · rintro ⟨c, rfl⟩ a b hab
      have hcomp : G.connectedComponentMk a = G.connectedComponentMk b :=
        SimpleGraph.ConnectedComponent.eq.mpr hab.reachable
      simp [φ, hcomp, mul_div_cancel_right₀ _ (hx _).ne']
    · intro hadj
      have hreach : ∀ a b : V, G.Reachable a b → v a / x a = v b / x b := fun _ _ hr ↦
        hr.elim fun w ↦ walk_ratio_eq_of_adj hadj w
      let c : G.ConnectedComponent → ℝ := Quot.lift (fun i ↦ v i / x i) hreach
      refine ⟨c, funext fun i ↦ ?_⟩
      dsimp [φ, c]; exact div_mul_cancel₀ (v i) (hx i).ne'
  have hker_dim :
      Module.finrank ℝ (LinearMap.ker (fderiv ℝ (graphNorm G) x).toLinearMap) =
        Nat.card G.ConnectedComponent := by
    rw [← hrange, LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (graphNorm G) x).toLinearMap
  rw [hker_dim, Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-- Connected-graph differential kernel: for connected `G` and `x > 0`, the kernel of
`fderiv ℝ (graphNorm G) x` is the 1-dimensional ray `ℝ ∙ x`. -/
theorem ker_fderiv_graphNorm_eq_span_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {x : V → ℝ} (hx : ∀ i, 0 < x i) :
    LinearMap.ker (fderiv ℝ (graphNorm G) x).toLinearMap = Submodule.span ℝ {x} := by
  ext v; rw [mem_ker_fderiv_graphNorm_iff hx, Submodule.mem_span_singleton]
  obtain ⟨v₀⟩ := hconn.nonempty
  constructor
  · intro hadj
    refine ⟨v v₀ / x v₀, funext fun i ↦ ?_⟩
    obtain ⟨w⟩ := hconn v₀ i; rw [Pi.smul_apply, smul_eq_mul]
    exact (eq_div_iff (hx i).ne').mp (walk_ratio_eq_of_adj hadj w)
  · rintro ⟨c, rfl⟩ a b _
    simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hx _).ne']

/-- Connected-graph constant-rank codimension-1 theorem: for any connected graph `G` and every
`x > 0`, `fderiv ℝ (graphNorm G) x` has rank `|V| - 1` (smooth codimension-1 hypersurface on
the positive orthant). -/
theorem finrank_range_fderiv_graphNorm_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {x : V → ℝ} (hx : ∀ i, 0 < x i) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (graphNorm G) x).toLinearMap) =
      Fintype.card V - 1 := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
  have : Subsingleton G.ConnectedComponent :=
    ⟨fun p q ↦ by
      obtain ⟨a, rfl⟩ := Quot.exists_rep p; obtain ⟨b, rfl⟩ := Quot.exists_rep q
      exact SimpleGraph.ConnectedComponent.eq.mpr (hconn a b)⟩
  rw [finrank_range_fderiv_graphNorm hx, Nat.card_unique]

/-- Counterexample to the Theorem 5.1 hypersurface claim (`⊥` on `Fin 2`): every normalizable
weight vector on the edgeless 2-vertex graph maps to `![1, 1]` (a 0-dimensional singleton in `ℝ²`,
with differential rank `0`, codimension `2 ≠ 1`). -/
theorem edgeless2_graphNorm_eq_ones {x : Fin 2 → ℝ}
    (hx : IsNormalizable (⊥ : SimpleGraph (Fin 2)) x) :
    graphNorm (⊥ : SimpleGraph (Fin 2)) x = ![1, 1] ∧
      Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (graphNorm (⊥ : SimpleGraph (Fin 2))) x).toLinearMap) = 0 := by
  have hxpos : ∀ i : Fin 2, 0 < x i := fun i ↦ by
    rcases ((isNormalizable_def (⊥ : SimpleGraph (Fin 2)) x).mp hx).2 i with h0 | ⟨j, hadj, _⟩
    · exact h0
    · exact False.elim hadj
  refine ⟨funext fun i ↦ ?_, ?_⟩
  · have hnb : (⊥ : SimpleGraph (Fin 2)).neighborFinset i = ∅ := by ext j; simp
    rw [graphNorm_apply, hnb, Finset.sum_empty, add_zero, div_self (hxpos i).ne']
    fin_cases i <;> rfl
  · have he : (⊥ : SimpleGraph (Fin 2)).ConnectedComponent ≃ Fin 2 :=
      { toFun := Quot.lift id fun a b hr ↦ by
          obtain ⟨w⟩ := hr
          cases w with
          | nil => rfl
          | cons hadj _ => exact False.elim hadj
        invFun := (⊥ : SimpleGraph (Fin 2)).connectedComponentMk
        left_inv := fun q ↦ by obtain ⟨a, rfl⟩ := Quot.exists_rep q; rfl
        right_inv := fun _ ↦ rfl }
    rw [finrank_range_fderiv_graphNorm hxpos, Nat.card_congr he, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.sub_self]

/-- Disjoint union `K_2 ⊔ K_2` on four vertices `{0, 1} ⊔ {2, 3}`. -/
def k2DisjointK2 : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Counterexample to the Theorem 5.1 hypersurface claim (`K_2 ⊔ K_2` on `Fin 4`): every
normalizable weight vector satisfies two independent affine constraints (`y₀ + y₁ = 1` and
`y₂ + y₃ = 1`), and on positive weights the differential has rank `2` (codimension `2 ≠ 1`). -/
theorem k2DisjointK2_graphNorm_codim2 {x : Fin 4 → ℝ} (hx : IsNormalizable k2DisjointK2 x) :
    graphNorm k2DisjointK2 x 0 + graphNorm k2DisjointK2 x 1 = 1 ∧
      graphNorm k2DisjointK2 x 2 + graphNorm k2DisjointK2 x 3 = 1 ∧
      ((∀ i, 0 < x i) →
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (graphNorm k2DisjointK2) x).toLinearMap) =
          2) := by
  classical
  have hnb0 : k2DisjointK2.neighborFinset 0 = {1} := by
    ext j; rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [k2DisjointK2]
  have hnb1 : k2DisjointK2.neighborFinset 1 = {0} := by
    ext j; rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [k2DisjointK2]
  have hnb2 : k2DisjointK2.neighborFinset 2 = {3} := by
    ext j; rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [k2DisjointK2]
  have hnb3 : k2DisjointK2.neighborFinset 3 = {2} := by
    ext j; rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [k2DisjointK2]
  have hp0 := ((isNormalizable_iff k2DisjointK2 x).mp hx).2 0
  have hp2 := ((isNormalizable_iff k2DisjointK2 x).mp hx).2 2
  rw [hnb0, Finset.sum_singleton] at hp0
  rw [hnb2, Finset.sum_singleton] at hp2
  refine ⟨?_, ?_, fun hxpos ↦ ?_⟩
  · rw [graphNorm_apply, graphNorm_apply, hnb0, hnb1, Finset.sum_singleton, Finset.sum_singleton]
    have h01 : x 0 + x 1 ≠ 0 := hp0.ne'
    have h10 : x 1 + x 0 ≠ 0 := by rw [add_comm]; exact h01
    field_simp [h01, h10]; ring
  · rw [graphNorm_apply, graphNorm_apply, hnb2, hnb3, Finset.sum_singleton, Finset.sum_singleton]
    have h23 : x 2 + x 3 ≠ 0 := hp2.ne'
    have h32 : x 3 + x 2 ≠ 0 := by rw [add_comm]; exact h23
    field_simp [h23, h32]; ring
  · have hr : ∀ {a b : Fin 4}, k2DisjointK2.Reachable a b →
        (if a.val < 2 then (0 : Fin 2) else 1) = (if b.val < 2 then (0 : Fin 2) else 1) := by
      intro a b h; obtain ⟨w⟩ := h
      induction w with
      | nil => rfl
      | @cons u v _ hadj _ ih =>
        have hstep : (if u.val < 2 then (0 : Fin 2) else 1) =
            (if v.val < 2 then (0 : Fin 2) else 1) := by
          rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        exact hstep.trans ih
    have he : k2DisjointK2.ConnectedComponent ≃ Fin 2 :=
      { toFun := Quot.lift (fun i : Fin 4 ↦ if i.val < 2 then (0 : Fin 2) else 1) fun _ _ ↦ hr
        invFun := fun k ↦ if k = 0 then k2DisjointK2.connectedComponentMk 0
          else k2DisjointK2.connectedComponentMk 2
        left_inv := fun q ↦ by
          obtain ⟨i, rfl⟩ := Quot.exists_rep q
          fin_cases i
          · rfl
          · exact (SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable (by simp [k2DisjointK2]))).symm
          · rfl
          · exact (SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable (by simp [k2DisjointK2]))).symm
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    rw [finrank_range_fderiv_graphNorm hxpos, Nat.card_congr he, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_fin]

/-- Counterexample to Theorem 5.1's "intersects each line of `ℝ^n` at most once" for general
affine lines: on `P_3`, the entire open line segment `(1 - t) • ![0, 1, 0] + t • ![1, 0, 0]`
(`t ∈ (0, 1)`) lies in the normalizable image of `graphNorm (pathGraph 3)`. -/
theorem pathGraph3_affine_segment_in_image {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let y : Fin 3 → ℝ := (1 - t) • (![0, 1, 0] : Fin 3 → ℝ) + t • ![1, 0, 0]
    IsNormalizable (SimpleGraph.pathGraph 3) y ∧ graphNorm (SimpleGraph.pathGraph 3) y = y := by
  intro y
  have hy : y = ![t, 1 - t, 0] := by ext i; fin_cases i <;> simp [y]
  rw [hy]
  have hnn : ∀ i : Fin 3, 0 ≤ (![t, 1 - t, 0] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> dsimp <;> linarith [ht.1, ht.2]
  have h01 : 0 < (![t, 1 - t, 0] : Fin 3 → ℝ) 0 + (![t, 1 - t, 0] : Fin 3 → ℝ) 1 := by
    change 0 < t + (1 - t); linarith
  have h12 : 0 < (![t, 1 - t, 0] : Fin 3 → ℝ) 1 + (![t, 1 - t, 0] : Fin 3 → ℝ) 2 := by
    change 0 < (1 - t) + 0; linarith [ht.2]
  refine ⟨(isNormalizable_pathGraph3_iff hnn).mpr ⟨h01, h12⟩, ?_⟩
  rw [graphNorm_pathGraph3_apply]; ext i; fin_cases i <;> dsimp
  · rw [show t + (1 - t) = 1 by ring, div_one]
  · rw [show t + (1 - t) + 0 = 1 by ring, div_one]
  · exact zero_div _

/-- Even restricted to strictly positive weights `x > 0`, an affine line in `ℝ³` can intersect
the image of `graphNorm (pathGraph 3)` more than once (at `![1/2, 1/3, 1/2]` and
`![1/3, 1/2, 1/3]`). -/
theorem pathGraph3_interior_affine_line_intersects_twice :
    let y₁ : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 2]
    let y₂ : Fin 3 → ℝ := ![1 / 3, 1 / 2, 1 / 3]
    (∀ i, 0 < (![1, 1, 1] : Fin 3 → ℝ) i) ∧ (∀ i, 0 < (![1, 2, 1] : Fin 3 → ℝ) i) ∧
      graphNorm (SimpleGraph.pathGraph 3) ![1, 1, 1] = y₁ ∧
      graphNorm (SimpleGraph.pathGraph 3) ![1, 2, 1] = y₂ ∧ y₁ ≠ y₂ := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num, ?_, ?_, ?_⟩
  · rw [graphNorm_pathGraph3_apply]; ext i; fin_cases i <;> norm_num
  · rw [graphNorm_pathGraph3_apply]; ext i; fin_cases i <;> norm_num
  · intro h; have h0 := congr_fun h 0; norm_num at h0

/-- The Taco polynomial `X₀ X₁ X₂ + X₀ X₂ - X₀ - X₁ - X₂ + 1` in `ℝ[X₀, X₁, X₂]`. -/
noncomputable def tacoPoly : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.X 0 * MvPolynomial.X 2 -
    MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 + 1

/-- Evaluation of `tacoPoly` at `y : Fin 3 → ℝ`. -/
theorem eval_tacoPoly (y : Fin 3 → ℝ) :
    MvPolynomial.eval y tacoPoly = y 0 * y 1 * y 2 + y 0 * y 2 - y 0 - y 1 - y 2 + 1 := by
  simp [tacoPoly]

/-- Counterexample to Theorem 5.1's zero-set equality claim: `![1, 1 / 2, 1] ∈ (0, 1]^3` and
`![2, 2, 3 / 5]` both satisfy `tacoPoly = 0`, yet `![1, 1 / 2, 1]` is not in `Set.range
(graphNorm (pathGraph 3))` and `![2, 2, 3 / 5]` is not in the normalizable image of `P_3`. -/
theorem taco_zeroSet_not_subset_image :
    (∀ i, (![1, 1 / 2, 1] : Fin 3 → ℝ) i ∈ Set.Ioc 0 1) ∧
      MvPolynomial.eval ![1, 1 / 2, 1] tacoPoly = 0 ∧
      ![1, 1 / 2, 1] ∉ Set.range (graphNorm (SimpleGraph.pathGraph 3)) ∧
      MvPolynomial.eval ![2, 2, 3 / 5] tacoPoly = 0 ∧
      ![2, 2, 3 / 5] ∉
        graphNorm (SimpleGraph.pathGraph 3) ''
          {x | IsNormalizable (SimpleGraph.pathGraph 3) x} := by
  refine ⟨fun i ↦ by fin_cases i <;> constructor <;> norm_num, ?_, ?_, ?_, ?_⟩
  · rw [eval_tacoPoly]; norm_num
  · rintro ⟨x, hx⟩
    have hx0 := congr_fun hx 0; have hx1 := congr_fun hx 1
    rw [graphNorm_pathGraph3_apply] at hx0 hx1
    change x 0 / (x 0 + x 1) = 1 at hx0
    change x 1 / (x 0 + x 1 + x 2) = 1 / 2 at hx1
    have hden0 : x 0 + x 1 ≠ 0 := fun h ↦ by simp [h] at hx0
    have hx1_zero : x 1 = 0 := by linarith [(div_eq_one_iff_eq hden0).mp hx0]
    rw [hx1_zero, zero_div] at hx1; norm_num at hx1
  · rw [eval_tacoPoly]; norm_num
  · rintro ⟨x, hxnorm, heq⟩
    have hle := (IsNormalizable.graphNorm_mem_Icc hxnorm 0).2
    rw [heq] at hle; norm_num at hle

/-- Counterexample to Theorem 5.1's uniqueness claim for defining polynomials: `tacoPoly` and
`tacoPoly ^ 2` have the exact same real zero-set, yet `tacoPoly ^ 2` is not even a scalar
multiple of `tacoPoly`. -/
theorem tacoPoly_nonunique :
    (∀ y : Fin 3 → ℝ,
      MvPolynomial.eval y tacoPoly = 0 ↔ MvPolynomial.eval y (tacoPoly ^ 2) = 0) ∧
    ∀ c : ℝ, tacoPoly ^ 2 ≠ c • tacoPoly := by
  refine ⟨fun y ↦ by simp, fun c hc ↦ ?_⟩
  have h0 := congrArg (fun p ↦ MvPolynomial.eval (![0, 0, 0] : Fin 3 → ℝ) p) hc
  have h2 := congrArg (fun p ↦ MvPolynomial.eval (![2, 0, 0] : Fin 3 → ℝ) p) hc
  simp only [map_pow, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
    eval_tacoPoly] at h0 h2
  norm_num at h0 h2; linarith

end NormalizationGeometry

end

end Papers.arxiv_2012_07764
