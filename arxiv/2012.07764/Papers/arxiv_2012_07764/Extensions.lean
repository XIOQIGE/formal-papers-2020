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

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2012_07764.Defs
public import Papers.arxiv_2012_07764.Basic
public import Papers.arxiv_2012_07764.CompleteAndGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Iterative Graph Normalization: Convergence Remarks and Extensions (§8)

Formalization of §8.1 (general `L_1` monotonicity under `conjQL1`, Appendix L2115--2167, and
`K_2` counterexample refuting strict increase from `k = 0`), §8.2 (numerator-only, alternating,
and squared-numerator remarks, L1698--1710), and §8.4 (complex weights, continuous-time ODE
existence and uniqueness, edge-weighted graphs, and general integral normalization, L1747--1799)
of `arXiv:2012.07764v1`, proved under standard Lean axioms.

## Main declarations
* `sum_graphNorm_sub_identity`, `norm1_graphNormIter_strictly_increasing_counterexample`,
  `norm1_graphNormIter_mono_of_conjQL1`: §8.1 `L_1`-norm monotonicity identity, `K_2` erratum
  counterexample, and repaired conditional convergence theorem under `conjQL1`.
* `numActGraphNorm`, `altActGraphNorm`, `squaredNumGraphNorm`,
  `isFixedPt_numActGraphNorm_indVec`, `isFixedPt_altActGraphNorm_indVec`,
  `hadamardMul_smul_indVec_shifted_eq_smul_iff`,
  `isFixedPt_squaredNumGraphNorm_of_isIndepSet`: §8.2 variant normalizations.
* `graphNormℂ`, `splitComplexAct`, `actGraphNormℂ`, `graphNormℂ_ofReal`, `graphNormℂ_smul`,
  `graphNormℂ_comp_symm`, `isFixedPt_actGraphNormℂ_indVec`: §8.4.1 complex-weighted graphs.
* `gnVectorField`, `contDiffAt_gnVectorField`, `exists_unique_gnODE_solution`: §8.4.2
  continuous-time graph normalization ODE (`C^1` regularity and local Picard-Lindelöf uniqueness).
* `weightedGraphNorm`, `weightedGraphNorm_adjMatrix`, `weightedGraphNorm_mem_Icc`,
  `weightedGraphNorm_smul`: §8.4.3 edge-weighted graph normalization.
* `integralNorm`, `integralNorm_smul`, `integralNorm_count_eq_graphNorm`: §8.4.4 general integral
  normalization and discrete counting-measure specialization.

## Source correspondence
* `sum_graphNorm_sub_identity`, `norm1_graphNormIter_mono_of_conjQL1`:
  `IterativeGraphNormalization.tex` §8.1 `\ref{conj_QL1}`, `\ref{ref_thLoneincreases}`
  (L1613--1654, Appendix proof L2115--2167).
* `numActGraphNorm`, `altActGraphNorm`, `squaredNumGraphNorm`,
  `hadamardMul_smul_indVec_shifted_eq_smul_iff`: §8.2 (L1698--1710).
* `graphNormℂ`, `splitComplexAct`, `actGraphNormℂ`: §8.4.1 (L1748--1754).
* `gnVectorField`, `contDiffAt_gnVectorField`, `exists_unique_gnODE_solution`: §8.4.2
  (L1756--1762).
* `weightedGraphNorm`, `weightedGraphNorm_*`: §8.4.3 (L1776--1785).
* `integralNorm`, `integralNorm_*`: §8.4.4 (L1787--1798).

## Formalization Notes
* §8.1 `\ref{ref_thLoneincreases}` (L1639--1643, L2119--2123): the paper claims `‖x^k‖_1` is
  strictly increasing for all `k ≥ 0` whenever `x^0` is not a fixed point. This fails on `K_2`
  with `x^0 = ![2, 1]` (`norm1_graphNormIter_strictly_increasing_counterexample`), where
  `‖x^1‖_1 = 1 < 3 = ‖x^0‖_1` and `‖x^k‖_1 = 1` for all `k ≥ 1`. The repaired theorem
  `norm1_graphNormIter_mono_of_conjQL1` proves `‖x^{k+1}‖_1` is monotone for `k ≥ 1`, converges,
  and is strictly increasing for `k ≥ 1` whenever `graphNorm G (graphNorm G x) ≠ graphNorm G x`.
-/

namespace Papers.arxiv_2012_07764

public section

open SimpleGraph Matrix

section GeneralConvergence

private theorem graphNormIter_pos {V : Type*} [Fintype V] (G : SimpleGraph V) {x : V → ℝ}
    (hx : ∀ i, 0 < x i) (k : ℕ) (i : V) : 0 < graphNormIter G k x i := by
  induction k generalizing i with
  | zero => simpa [graphNormIter_zero] using hx i
  | succ k ih =>
    rw [graphNormIter_succ, (IsNormalizable.of_pos ih).graphNorm_pos_iff i]
    exact ih i

/-- Exact `L_1`-norm step identity for two-step graph normalization: for strictly positive
weights `x`, writing `y = 𝒩_G(x)` and `z = 𝒩_G(y)`,
`∑ i, (z i - y i) = (∑ i, y i - y^T (A + I) y) +`
`∑ i, y i * (1 - ((A + I) y)_i)^2 / ((A + I) y)_i`. -/
theorem sum_graphNorm_sub_identity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx : ∀ i, 0 < x i) :
    let y := graphNorm G x
    let z := graphNorm G y
    ∑ i : V, (z i - y i) =
      (∑ i : V, y i - y ⬝ᵥ (shiftedAdjMatrix G *ᵥ y)) +
        ∑ i : V, y i * (1 - (shiftedAdjMatrix G *ᵥ y) i) ^ 2 / (shiftedAdjMatrix G *ᵥ y) i := by
  intro y z
  have hy_pos : ∀ i, 0 < y i := fun i ↦
    ((IsNormalizable.of_pos hx).graphNorm_pos_iff i).mpr (hx i)
  have hy_norm : IsNormalizable G y := (IsNormalizable.of_pos hx).graphNorm
  have hBy_pos : ∀ i, 0 < (shiftedAdjMatrix G *ᵥ y) i :=
    ((isNormalizable_iff_mulVec G y).mp hy_norm).2
  have hterm : ∀ i : V,
      z i - y i = (y i - y i * (shiftedAdjMatrix G *ᵥ y) i) +
        y i * (1 - (shiftedAdjMatrix G *ᵥ y) i) ^ 2 / (shiftedAdjMatrix G *ᵥ y) i := by
    intro i
    have hz_i : z i = y i / (shiftedAdjMatrix G *ᵥ y) i := by
      dsimp only [z]
      rw [graphNorm_eq_hadamardDiv, hadamardDiv_apply]
    have hne : (shiftedAdjMatrix G *ᵥ y) i ≠ 0 := (hBy_pos i).ne'
    rw [hz_i]
    field_simp
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rfl

/-- Explicit `K_2` counterexample showing that the `L_1` norm need not strictly increase from
`k = 0`: with `G = K_2` and `x = ![2, 1] > 0`, `x` is not a fixed point of `𝒩_G`, yet
`‖x^1‖_1 = 1 < 3 = ‖x^0‖_1` and `‖x^{k+1}‖_1 = ‖x^k‖_1 = 1` for all `k ≥ 1`. -/
theorem norm1_graphNormIter_strictly_increasing_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let x : Fin 2 → ℝ := ![2, 1]
    G.Connected ∧ (∀ i, 0 < x i) ∧ graphNorm G x ≠ x ∧
      (∑ i : Fin 2, graphNormIter G 1 x i < ∑ i : Fin 2, graphNormIter G 0 x i) ∧
      (∀ k : ℕ, 1 ≤ k →
        ∑ i : Fin 2, graphNormIter G (k + 1) x i = ∑ i : Fin 2, graphNormIter G k x i) := by
  intro G x
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    rcases eq_or_ne u v with rfl | hne
    · exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable hne
  have hxpos : ∀ i : Fin 2, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hgx_val : graphNorm G x = ![2 / 3, 1 / 3] := by
    ext i
    rw [graphNorm_top_apply]
    fin_cases i <;> norm_num [x, Fin.sum_univ_two]
  have hneq : graphNorm G x ≠ x := by
    intro h
    have h0 := congr_fun h 0
    rw [hgx_val] at h0
    norm_num [x] at h0
  have h1_eq : ∀ k : ℕ, 1 ≤ k → graphNormIter G k x = graphNorm G x := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    induction m with
    | zero => simp [graphNormIter_succ, graphNormIter_zero]
    | succ m ih =>
      rw [graphNormIter_succ, ih (Nat.succ_pos m), graphNorm_top_idempotent]
  have hsum1 : ∑ i : Fin 2, graphNormIter G 1 x i = 1 := by
    rw [h1_eq 1 le_rfl, hgx_val, Fin.sum_univ_two]
    norm_num
  have hsum0 : ∑ i : Fin 2, graphNormIter G 0 x i = 3 := by
    simp only [graphNormIter_zero, Fin.sum_univ_two, x]
    norm_num
  refine ⟨hconn, hxpos, hneq, by linarith, fun k hk ↦ ?_⟩
  rw [h1_eq (k + 1) (Nat.le_succ_of_le hk), h1_eq k hk]

private theorem graphNorm_three_eq_two_imp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u : V → ℝ} (hu : ∀ i, 0 < u i)
    (heq : graphNorm G (graphNorm G (graphNorm G u)) = graphNorm G (graphNorm G u)) :
    graphNorm G (graphNorm G u) = graphNorm G u := by
  have : Nonempty V := hconn.nonempty
  let v₁ := graphNorm G u
  let v₂ := graphNorm G v₁
  have hv₁ : ∀ i, 0 < v₁ i := fun i ↦ ((IsNormalizable.of_pos hu).graphNorm_pos_iff i).mpr (hu i)
  have hv₂ : ∀ i, 0 < v₂ i := fun i ↦
    ((IsNormalizable.of_pos hv₁).graphNorm_pos_iff i).mpr (hv₁ i)
  have hgn : graphNorm G v₁ = graphNorm G v₂ := by
    dsimp only [v₁, v₂]
    exact heq.symm
  obtain ⟨c, _, hscale⟩ := graphNorm_injOn_pos_of_connected hconn hv₁ hv₂ hgn
  have hc1 : c = 1 := graphNorm_ray_injective G (IsNormalizable.of_pos hu)
    (IsNormalizable.of_pos hv₁) hscale.symm
  rw [hc1, one_smul] at hscale
  exact hscale

private theorem graphNormIter_fixed_descent {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {x : V → ℝ} (hx : ∀ i, 0 < x i) :
    ∀ k : ℕ, graphNormIter G (k + 2) x = graphNormIter G (k + 1) x →
      graphNorm G (graphNorm G x) = graphNorm G x
  | 0, h => by simpa [graphNormIter_succ, graphNormIter_zero] using h
  | k + 1, h => by
    have hu : ∀ i, 0 < graphNormIter G k x i := graphNormIter_pos G hx k
    have h3 : graphNorm G (graphNorm G (graphNorm G (graphNormIter G k x))) =
        graphNorm G (graphNorm G (graphNormIter G k x)) := by
      simpa [graphNormIter_succ] using h
    have h2 : graphNorm G (graphNorm G (graphNormIter G k x)) =
        graphNorm G (graphNormIter G k x) :=
      graphNorm_three_eq_two_imp hconn hu h3
    exact graphNormIter_fixed_descent hconn hx k (by simpa [graphNormIter_succ] using h2)

universe u

/-- Conditional `L_1`-norm monotonicity: assuming `conjQL1`, for any connected simple graph `G`
and strictly positive `x`, the `L_1` norm `‖x^{k+1}‖_1` is monotone for `k ≥ 1`, bounded above by
`|V|`, converges to a finite limit, and is strictly increasing for `k ≥ 1` whenever
`x^1 = 𝒩_G(x)` is not a fixed point of `𝒩_G`. -/
theorem norm1_graphNormIter_mono_of_conjQL1 {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) {x : V → ℝ} (hx : ∀ i, 0 < x i) (hQL1 : conjQL1.{u}) :
    Monotone (fun k ↦ ∑ i : V, graphNormIter G (k + 1) x i) ∧
      (∀ k : ℕ, ∑ i : V, graphNormIter G (k + 1) x i ≤ (Fintype.card V : ℝ)) ∧
      (∃ L : ℝ, Filter.Tendsto (fun k ↦ ∑ i : V, graphNormIter G k x i)
        Filter.atTop (nhds L)) ∧
      (graphNorm G (graphNorm G x) ≠ graphNorm G x →
        StrictMono (fun k ↦ ∑ i : V, graphNormIter G (k + 1) x i)) := by
  classical
  have hstep_le : ∀ k : ℕ,
      ∑ i : V, graphNormIter G (k + 1) x i ≤ ∑ i : V, graphNormIter G (k + 2) x i := by
    intro k
    have hxk : ∀ i, 0 < graphNormIter G k x i := graphNormIter_pos G hx k
    let y := graphNorm G (graphNormIter G k x)
    let z := graphNorm G y
    have hy_pos : ∀ i, 0 < y i := fun i ↦
      ((IsNormalizable.of_pos hxk).graphNorm_pos_iff i).mpr (hxk i)
    have hBy_pos : ∀ i, 0 < (shiftedAdjMatrix G *ᵥ y) i :=
      ((isNormalizable_iff_mulVec G y).mp (IsNormalizable.of_pos hy_pos)).2
    have hid := sum_graphNorm_sub_identity G hxk
    have hq : y ⬝ᵥ (shiftedAdjMatrix G *ᵥ y) ≤ ∑ i : V, y i :=
      (conjQL1_iff.mp hQL1) G hconn (graphNormIter G k x) hxk
    have hsq_nn : 0 ≤ ∑ i : V,
        y i * (1 - (shiftedAdjMatrix G *ᵥ y) i) ^ 2 / (shiftedAdjMatrix G *ᵥ y) i :=
      Finset.sum_nonneg fun i _ ↦
        div_nonneg (mul_nonneg (hy_pos i).le (sq_nonneg _)) (hBy_pos i).le
    have hsub_nn : 0 ≤ ∑ i : V, (z i - y i) := by
      rw [hid]
      linarith
    rw [Finset.sum_sub_distrib] at hsub_nn
    simpa only [y, z, graphNormIter_succ] using sub_nonneg.mp hsub_nn
  have hmono : Monotone (fun k ↦ ∑ i : V, graphNormIter G (k + 1) x i) :=
    monotone_nat_of_le_succ hstep_le
  have hbd : ∀ k : ℕ, ∑ i : V, graphNormIter G (k + 1) x i ≤ (Fintype.card V : ℝ) := by
    intro k
    calc ∑ i : V, graphNormIter G (k + 1) x i
        ≤ ∑ _ : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [graphNormIter_succ]
          exact (IsNormalizable.of_pos (graphNormIter_pos G hx k)).graphNorm_le_one i
      _ = (Fintype.card V : ℝ) := by simp
  have hconv : ∃ L : ℝ,
      Filter.Tendsto (fun k ↦ ∑ i : V, graphNormIter G k x i) Filter.atTop (nhds L) := by
    refine ⟨⨆ k : ℕ, ∑ i : V, graphNormIter G (k + 1) x i, ?_⟩
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp
      (tendsto_atTop_ciSup hmono ⟨(Fintype.card V : ℝ), Set.forall_mem_range.mpr hbd⟩)
  have hstrict : graphNorm G (graphNorm G x) ≠ graphNorm G x →
      StrictMono (fun k ↦ ∑ i : V, graphNormIter G (k + 1) x i) := by
    intro hne
    refine strictMono_nat_of_lt_succ fun k ↦ lt_of_le_of_ne (hstep_le k) fun heq ↦ ?_
    have hxk : ∀ i, 0 < graphNormIter G k x i := graphNormIter_pos G hx k
    let y := graphNorm G (graphNormIter G k x)
    let z := graphNorm G y
    have hy_pos : ∀ i, 0 < y i := fun i ↦
      ((IsNormalizable.of_pos hxk).graphNorm_pos_iff i).mpr (hxk i)
    have hBy_pos : ∀ i, 0 < (shiftedAdjMatrix G *ᵥ y) i :=
      ((isNormalizable_iff_mulVec G y).mp (IsNormalizable.of_pos hy_pos)).2
    have hid := sum_graphNorm_sub_identity G hxk
    have hq : y ⬝ᵥ (shiftedAdjMatrix G *ᵥ y) ≤ ∑ i : V, y i :=
      (conjQL1_iff.mp hQL1) G hconn (graphNormIter G k x) hxk
    have hsub0 : ∑ i : V, (z i - y i) = 0 := by
      rw [Finset.sum_sub_distrib]
      simpa only [y, z, graphNormIter_succ] using sub_eq_zero.mpr heq.symm
    have hterm_nn : ∀ i ∈ (Finset.univ : Finset V),
        0 ≤ y i * (1 - (shiftedAdjMatrix G *ᵥ y) i) ^ 2 / (shiftedAdjMatrix G *ᵥ y) i :=
      fun i _ ↦ div_nonneg (mul_nonneg (hy_pos i).le (sq_nonneg _)) (hBy_pos i).le
    have hsum_sq0 : ∑ i : V,
        y i * (1 - (shiftedAdjMatrix G *ᵥ y) i) ^ 2 / (shiftedAdjMatrix G *ᵥ y) i = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hterm_nn)
    have hBy_one : ∀ i : V, (shiftedAdjMatrix G *ᵥ y) i = 1 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_sq0 i (Finset.mem_univ i)
      rcases div_eq_zero_iff.mp hi with hnum | hden
      · rcases mul_eq_zero.mp hnum with hy0 | hsq0
        · exact False.elim ((hy_pos i).ne' hy0)
        · linarith [sq_eq_zero_iff.mp hsq0]
      · exact False.elim ((hBy_pos i).ne' hden)
    have hfp : graphNorm G y = y :=
      (IsNormalizable.of_pos hy_pos).isFixedPt_graphNorm_iff_mulVec.mpr fun i ↦ Or.inr (hBy_one i)
    have h2 : graphNormIter G (k + 2) x = graphNormIter G (k + 1) x := by
      simpa only [y, graphNormIter_succ] using hfp
    exact hne (graphNormIter_fixed_descent hconn hx k h2)
  exact ⟨hmono, hbd, hconv, hstrict⟩

end GeneralConvergence

section VariantNormalizations

variable {V : Type*}

/-- Numerator-only activated graph normalization `i ↦ h(x_i) / ((A + I) x)_i` (§8.2). -/
noncomputable def numActGraphNorm [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ)
    (x : V → ℝ) (i : V) : ℝ :=
  h (x i) / (by classical exact x i + ∑ j ∈ G.neighborFinset i, x j)

theorem numActGraphNorm_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℝ → ℝ) (x : V → ℝ) :
    numActGraphNorm G h x = fun i ↦ h (x i) / (x i + ∑ j ∈ G.neighborFinset i, x j) := by
  funext i
  unfold numActGraphNorm
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [SimpleGraph.mem_neighborFinset]

@[simp]
theorem numActGraphNorm_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℝ → ℝ) (x : V → ℝ) (i : V) :
    numActGraphNorm G h x i = h (x i) / (x i + ∑ j ∈ G.neighborFinset i, x j) := by
  rw [numActGraphNorm_def]

/-- Alternating graph normalization `𝒩_G(h ∘ x)` (§8.2). -/
noncomputable def altActGraphNorm [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ)
    (x : V → ℝ) : V → ℝ :=
  graphNorm G (fun i ↦ h (x i))

theorem altActGraphNorm_def [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (x : V → ℝ) :
    altActGraphNorm G h x = graphNorm G (fun i ↦ h (x i)) := by
  unfold altActGraphNorm
  rfl

@[simp]
theorem altActGraphNorm_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℝ → ℝ) (x : V → ℝ) (i : V) :
    altActGraphNorm G h x i = h (x i) / (h (x i) + ∑ j ∈ G.neighborFinset i, h (x j)) := by
  rw [altActGraphNorm_def, graphNorm_apply]

/-- For any maximal independent set `S` and `h` fixing `0` and `1`, `indVec S` is a fixed point
of numerator-only activated normalization `numActGraphNorm G h` (§8.2). -/
theorem isFixedPt_numActGraphNorm_indVec [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {S : Set V} (hmax : Maximal G.IsIndepSet S) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    numActGraphNorm G h (indVec S) = indVec S := by
  classical
  have hnorm : IsNormalizable G (indVec S) :=
    (isNormalizable_indVec_iff_maximal_isIndepSet hmax.1).mpr hmax
  ext i
  have hden_pos : 0 < indVec S i + ∑ j ∈ G.neighborFinset i, indVec S j :=
    ((isNormalizable_iff G (indVec S)).mp hnorm).2 i
  rw [numActGraphNorm_apply]
  by_cases hi : i ∈ S
  · have hsum0 : ∑ j ∈ G.neighborFinset i, indVec S j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [SimpleGraph.mem_neighborFinset] at hj
      have hjS : j ∉ S := fun hjS ↦ hmax.1 hi hjS (G.ne_of_adj hj) hj
      exact indVec_apply_notMem hjS
    rw [indVec_apply_mem hi, h1, hsum0, add_zero, div_one]
  · rw [indVec_apply_notMem hi] at hden_pos ⊢
    rw [h0]
    exact (div_eq_iff hden_pos.ne').mpr (zero_mul _).symm

/-- For any maximal independent set `S` and `h` fixing `0` and `1`, `indVec S` is a fixed point
of alternating activated normalization `altActGraphNorm G h` (§8.2). -/
theorem isFixedPt_altActGraphNorm_indVec [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {S : Set V} (hmax : Maximal G.IsIndepSet S) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    altActGraphNorm G h (indVec S) = indVec S := by
  classical
  have hcomp : (fun i ↦ h (indVec S i)) = indVec S := by
    ext i
    by_cases hi : i ∈ S
    · rw [indVec_apply_mem hi, h1]
    · rw [indVec_apply_notMem hi, h0]
  have hnorm : IsNormalizable G (indVec S) :=
    (isNormalizable_indVec_iff_maximal_isIndepSet hmax.1).mpr hmax
  rw [altActGraphNorm_def, hcomp, hnorm.isFixedPt_graphNorm_iff]
  intro i
  by_cases hi : i ∈ S
  · right
    have hsum0 : ∑ j ∈ G.neighborFinset i, indVec S j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [SimpleGraph.mem_neighborFinset] at hj
      exact indVec_apply_notMem fun hjS ↦ hmax.1 hi hjS (G.ne_of_adj hj) hj
    rw [indVec_apply_mem hi, hsum0, add_zero]
  · left
    exact indVec_apply_notMem hi

/-- Shifted Hadamard fixed-point equation selects binary vectors (§8.2, L1686--1689):
for a nonempty independent set `S` and `c ≠ 0`,
`(c • indVec S) ⊙ ((A + I) (c • indVec S)) = c • indVec S` holds iff `c = 1`
(unlike `(c • indVec S) ⊙ (A (c • indVec S)) = 0`, which holds for all `c`). -/
theorem hadamardMul_smul_indVec_shifted_eq_smul_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} (hne : S.Nonempty)
    (hS : G.IsIndepSet S) {c : ℝ} (hc : c ≠ 0) :
    hadamardMul (c • indVec S) (shiftedAdjMatrix G *ᵥ (c • indVec S)) = c • indVec S ↔
      c = 1 := by
  have hA : hadamardMul (c • indVec S) (G.adjMatrix ℝ *ᵥ (c • indVec S)) = 0 :=
    hadamardMul_smul_indVec_adjMatrix_eq_zero G hS c
  have hmul : hadamardMul (c • indVec S) (shiftedAdjMatrix G *ᵥ (c • indVec S)) =
      (c ^ 2) • indVec S := by
    ext i
    have hAi := congr_fun hA i
    simp only [hadamardMul_apply, Pi.zero_apply] at hAi
    have hind_sq : indVec S i * indVec S i = indVec S i := by
      rcases (isBinaryVec_iff _).mp (isBinaryVec_indVec S) i with h0 | h1 <;> simp [*]
    rw [hadamardMul_apply, shiftedAdjMatrix_def, add_mulVec, one_mulVec, Pi.add_apply, mul_add,
      hAi, zero_add, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    calc (c * indVec S i) * (c * indVec S i)
        = c ^ 2 * (indVec S i * indVec S i) := by ring
      _ = c ^ 2 * indVec S i := by rw [hind_sq]
  rw [hmul]
  constructor
  · intro heq
    obtain ⟨i₀, hi₀⟩ := hne
    have h0 := congr_fun heq i₀
    simp only [Pi.smul_apply, smul_eq_mul, indVec_apply_mem hi₀, mul_one] at h0
    have hsq : c * (c - 1) = 0 := by linarith [show c ^ 2 = c * c by ring]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left hc)
  · rintro rfl
    simp

/-- Squared-numerator graph normalization `i ↦ x_i^2 / ((A + I) x)_i` (§8.2, L1705--1709). -/
noncomputable def squaredNumGraphNorm [Fintype V] (G : SimpleGraph V) (x : V → ℝ)
    (i : V) : ℝ :=
  (x i) ^ 2 / (by classical exact x i + ∑ j ∈ G.neighborFinset i, x j)

theorem squaredNumGraphNorm_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    squaredNumGraphNorm G x =
      fun i ↦ (x i) ^ 2 / (x i + ∑ j ∈ G.neighborFinset i, x j) := by
  funext i
  unfold squaredNumGraphNorm
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [SimpleGraph.mem_neighborFinset]

@[simp]
theorem squaredNumGraphNorm_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) (i : V) :
    squaredNumGraphNorm G x i = (x i) ^ 2 / (x i + ∑ j ∈ G.neighborFinset i, x j) := by
  rw [squaredNumGraphNorm_def]

/-- Every positive scalar multiple `c • indVec S` of any independent set `S` is a fixed point
of `squaredNumGraphNorm G` (§8.2, L1705--1709). -/
theorem isFixedPt_squaredNumGraphNorm_of_isIndepSet [Fintype V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsIndepSet S) {c : ℝ} (hc : 0 < c) :
    squaredNumGraphNorm G (c • indVec S) = c • indVec S := by
  classical
  ext i
  rw [squaredNumGraphNorm_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i ∈ S
  · have hsum0 : ∑ j ∈ G.neighborFinset i, (c • indVec S) j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [SimpleGraph.mem_neighborFinset] at hj
      have hjS : j ∉ S := fun hjS ↦ hS hi hjS (G.ne_of_adj hj) hj
      simp [Pi.smul_apply, smul_eq_mul, indVec_apply_notMem hjS]
    rw [indVec_apply_mem hi, mul_one, hsum0, add_zero, sq, mul_div_cancel_right₀ _ hc.ne']
  · simp [indVec_apply_notMem hi]

end VariantNormalizations

section ComplexWeights

variable {V : Type*}

/-- Complex-valued graph normalization `𝒩_G(z)_i = z_i / ((A + I) z)_i` (§8.4.1). -/
noncomputable def graphNormℂ [Fintype V] (G : SimpleGraph V) (z : V → ℂ) (i : V) : ℂ :=
  z i / (by classical exact z i + ∑ j ∈ G.neighborFinset i, z j)

theorem graphNormℂ_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℂ) :
    graphNormℂ G z = fun i ↦ z i / (z i + ∑ j ∈ G.neighborFinset i, z j) := by
  funext i
  unfold graphNormℂ
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [SimpleGraph.mem_neighborFinset]

@[simp]
theorem graphNormℂ_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℂ)
    (i : V) :
    graphNormℂ G z i = z i / (z i + ∑ j ∈ G.neighborFinset i, z j) := by
  rw [graphNormℂ_def]

/-- Split real-imaginary activation `w ↦ h(Re w) + i * h(Im w)` on `ℂ` (§8.4.1). -/
def splitComplexAct (h : ℝ → ℝ) (w : ℂ) : ℂ :=
  Complex.ofReal (h w.re) + Complex.I * Complex.ofReal (h w.im)

theorem splitComplexAct_def (h : ℝ → ℝ) :
    splitComplexAct h =
      fun w ↦ Complex.ofReal (h w.re) + Complex.I * Complex.ofReal (h w.im) := by
  unfold splitComplexAct
  rfl

@[simp]
theorem splitComplexAct_apply (h : ℝ → ℝ) (w : ℂ) :
    splitComplexAct h w = Complex.ofReal (h w.re) + Complex.I * Complex.ofReal (h w.im) := by
  unfold splitComplexAct
  rfl

/-- Split-activated complex graph normalization (§8.4.1). -/
noncomputable def actGraphNormℂ [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ)
    (z : V → ℂ) (i : V) : ℂ :=
  splitComplexAct h (graphNormℂ G z i)

theorem actGraphNormℂ_def [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (z : V → ℂ) :
    actGraphNormℂ G h z = fun i ↦ splitComplexAct h (graphNormℂ G z i) := by
  unfold actGraphNormℂ
  rfl

@[simp]
theorem actGraphNormℂ_apply [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (z : V → ℂ) (i : V) :
    actGraphNormℂ G h z i =
      Complex.ofReal (h (graphNormℂ G z i).re) +
        Complex.I * Complex.ofReal (h (graphNormℂ G z i).im) := by
  unfold actGraphNormℂ
  rw [splitComplexAct_apply]

/-- Complex graph normalization restricts to real graph normalization on real vectors (§8.4.1). -/
theorem graphNormℂ_ofReal [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    graphNormℂ G (fun j ↦ (x j : ℂ)) = fun i ↦ (graphNorm G x i : ℂ) := by
  classical
  ext i
  simp [graphNormℂ_apply, graphNorm_apply]

/-- Scale invariance of complex graph normalization under nonzero complex scalars (§8.4.1). -/
theorem graphNormℂ_smul [Fintype V] (G : SimpleGraph V) {c : ℂ} (hc : c ≠ 0) (z : V → ℂ) :
    graphNormℂ G (c • z) = graphNormℂ G z := by
  classical
  ext i
  simp only [graphNormℂ_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_add]
  exact mul_div_mul_left _ _ hc

/-- Automorphism equivariance of complex graph normalization (§8.4.1). -/
theorem graphNormℂ_comp_symm [Fintype V] (G : SimpleGraph V) (e : G ≃g G) (z : V → ℂ) :
    graphNormℂ G (z ∘ e.symm) = graphNormℂ G z ∘ e.symm := by
  classical
  ext i
  simp only [graphNormℂ_apply, Function.comp_apply]
  congr 1
  congr 1
  refine Finset.sum_bij (fun j _ ↦ e.symm j) ?_ (fun _ _ _ _ hab ↦ e.symm.injective hab) ?_
    fun _ _ ↦ rfl
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj ⊢
    exact e.symm.map_rel_iff.mpr hj
  · intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    refine ⟨e b, ?_, e.symm_apply_apply b⟩
    rw [SimpleGraph.mem_neighborFinset]
    simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hb

/-- Embedded indicator vectors of maximal independent sets remain fixed points of split-activated
complex graph normalization whenever `h 0 = 0` and `h 1 = 1` (§8.4.1). -/
theorem isFixedPt_actGraphNormℂ_indVec [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {S : Set V} (hmax : Maximal G.IsIndepSet S) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    actGraphNormℂ G h (fun i ↦ (indVec S i : ℂ)) = fun i ↦ (indVec S i : ℂ) := by
  classical
  have hreal_fp : graphNorm G (indVec S) = indVec S := by
    have hnorm : IsNormalizable G (indVec S) :=
      (isNormalizable_indVec_iff_maximal_isIndepSet hmax.1).mpr hmax
    rw [hnorm.isFixedPt_graphNorm_iff]
    intro i
    by_cases hi : i ∈ S
    · right
      have hsum0 : ∑ j ∈ G.neighborFinset i, indVec S j = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          indVec_apply_notMem fun hjS ↦
            hmax.1 hi hjS (G.ne_of_adj ((G.mem_neighborFinset i j).mp hj))
              ((G.mem_neighborFinset i j).mp hj)
      rw [indVec_apply_mem hi, hsum0, add_zero]
    · left
      exact indVec_apply_notMem hi
  ext i
  rw [actGraphNormℂ_apply, graphNormℂ_ofReal, hreal_fp]
  simp only [Complex.ofReal_re, Complex.ofReal_im, h0, Complex.ofReal_zero, mul_zero, add_zero]
  by_cases hi : i ∈ S
  · rw [indVec_apply_mem hi, h1, Complex.ofReal_one]
  · rw [indVec_apply_notMem hi, h0, Complex.ofReal_zero]

end ComplexWeights

section ContinuousTimeODE

variable {V : Type*}

/-- Continuous-time graph normalization vector field `F(x) = 𝒩_{G,h}(x) - x` (§8.4.2). -/
noncomputable def gnVectorField [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ)
    (x : V → ℝ) : V → ℝ :=
  actGraphNorm G h x - x

theorem gnVectorField_def [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (x : V → ℝ) :
    gnVectorField G h x = actGraphNorm G h x - x := by
  unfold gnVectorField
  rfl

@[simp]
theorem gnVectorField_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℝ → ℝ) (x : V → ℝ) (i : V) :
    gnVectorField G h x i = h (x i / (x i + ∑ j ∈ G.neighborFinset i, x j)) - x i := by
  rw [gnVectorField_def, Pi.sub_apply, actGraphNorm_apply, graphNorm_apply]

/-- Equilibrium characterization: `gnVectorField G h x = 0` iff `x` is a fixed point of
`actGraphNorm G h` (§8.4.2). -/
theorem gnVectorField_eq_zero_iff [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (x : V → ℝ) :
    gnVectorField G h x = 0 ↔ actGraphNorm G h x = x := by
  rw [gnVectorField_def, sub_eq_zero]

/-- Around any normalizable point `x₀`, if `h` is `C^1` at every coordinate of `𝒩_G(x₀)`, then
the continuous-time vector field `gnVectorField G h` is `C^1` at `x₀` (§8.4.2). -/
theorem contDiffAt_gnVectorField [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) {x₀ : V → ℝ}
    (hx₀ : IsNormalizable G x₀) (hh : ∀ i, ContDiffAt ℝ 1 h (graphNorm G x₀ i)) :
    ContDiffAt ℝ 1 (gnVectorField G h) x₀ := by
  classical
  refine contDiffAt_pi.mpr fun i ↦ ?_
  have hcoord : (fun x : V → ℝ ↦ gnVectorField G h x i) =
      fun x : V → ℝ ↦ h (x i / (x i + ∑ j ∈ G.neighborFinset i, x j)) - x i := by
    ext x
    exact gnVectorField_apply G h x i
  rw [hcoord]
  have hden_pos : 0 < x₀ i + ∑ j ∈ G.neighborFinset i, x₀ j :=
    ((isNormalizable_iff G x₀).mp hx₀).2 i
  have hnum : ContDiffAt ℝ 1 (fun x : V → ℝ ↦ x i) x₀ :=
    contDiffAt_apply ℝ (fun _ : V ↦ ℝ) i x₀
  have hsum : ContDiffAt ℝ 1 (fun x : V → ℝ ↦ ∑ j ∈ G.neighborFinset i, x j) x₀ :=
    ContDiffAt.sum fun j _ ↦ contDiffAt_apply ℝ (fun _ : V ↦ ℝ) j x₀
  have hdiv : ContDiffAt ℝ 1 (fun x : V → ℝ ↦ x i / (x i + ∑ j ∈ G.neighborFinset i, x j)) x₀ :=
    hnum.div (hnum.add hsum) hden_pos.ne'
  have hcomp : ContDiffAt ℝ 1
      (fun x : V → ℝ ↦ h (x i / (x i + ∑ j ∈ G.neighborFinset i, x j))) x₀ := by
    have hhi : ContDiffAt ℝ 1 h (x₀ i / (x₀ i + ∑ j ∈ G.neighborFinset i, x₀ j)) := by
      simpa only [graphNorm_apply] using hh i
    exact hhi.comp x₀ hdiv
  exact hcomp.sub hnum

/-- Local existence and uniqueness for the continuous-time graph normalization ODE
`dx / dt = 𝒩_{G,h}(x) - x` around any normalizable initial state `x₀` when `h` is `C^1` at each
coordinate of `𝒩_G(x₀)` (§8.4.2). -/
theorem exists_unique_gnODE_solution [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ)
    {x₀ : V → ℝ} (hx₀ : IsNormalizable G x₀)
    (hh : ∀ i, ContDiffAt ℝ 1 h (graphNorm G x₀ i)) (t₀ : ℝ) :
    (∃ ε > (0 : ℝ), ∃ x : ℝ → (V → ℝ), x t₀ = x₀ ∧
      ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), HasDerivAt x (gnVectorField G h (x t)) t) ∧
    (∀ x y : ℝ → (V → ℝ), x t₀ = x₀ → y t₀ = x₀ →
      (∀ᶠ t in nhds t₀, HasDerivAt x (gnVectorField G h (x t)) t) →
      (∀ᶠ t in nhds t₀, HasDerivAt y (gnVectorField G h (y t)) t) →
      x =ᶠ[nhds t₀] y) := by
  have hcd : ContDiffAt ℝ 1 (gnVectorField G h) x₀ :=
    contDiffAt_gnVectorField G h hx₀ hh
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx_init, ε, hε, hx_sol⟩ :=
      hcd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
    exact ⟨ε, hε, x, hx_init, hx_sol⟩
  · intro x y hx_init hy_init hx_der hy_der
    obtain ⟨K, s, hs, hLip⟩ := hcd.exists_lipschitzOnWith
    have hx_cont : ContinuousAt x t₀ := hx_der.self_of_nhds.continuousAt
    have hy_cont : ContinuousAt y t₀ := hy_der.self_of_nhds.continuousAt
    have hx_mem : ∀ᶠ t in nhds t₀, x t ∈ s :=
      hx_cont.eventually (by simpa [hx_init] using hs)
    have hy_mem : ∀ᶠ t in nhds t₀, y t ∈ s :=
      hy_cont.eventually (by simpa [hy_init] using hs)
    exact ODE_solution_unique_of_eventually (v := fun _ ↦ gnVectorField G h) (s := fun _ ↦ s)
      (K := K) (Filter.Eventually.of_forall fun _ ↦ hLip)
      (hx_der.and hx_mem) (hy_der.and hy_mem) (hx_init.trans hy_init.symm)

end ContinuousTimeODE

section EdgeWeightedGraphs

variable {V : Type*} [Fintype V]

/-- Edge-weighted graph normalization `x ↦ (i ↦ x_i / (x_i + ∑ j, W i j * x_j))` (§8.4.3). -/
noncomputable def weightedGraphNorm (W : Matrix V V ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i / (x i + ∑ j : V, W i j * x j)

theorem weightedGraphNorm_def (W : Matrix V V ℝ) (x : V → ℝ) :
    weightedGraphNorm W x = fun i ↦ x i / (x i + ∑ j : V, W i j * x j) := by
  unfold weightedGraphNorm
  rfl

@[simp]
theorem weightedGraphNorm_apply (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    weightedGraphNorm W x i = x i / (x i + ∑ j : V, W i j * x j) := by
  unfold weightedGraphNorm
  rfl

/-- Edge-weighted normalization specializes to `graphNorm G` when `W = G.adjMatrix ℝ` (§8.4.3). -/
theorem weightedGraphNorm_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    weightedGraphNorm (G.adjMatrix ℝ) x = graphNorm G x := by
  ext i
  rw [weightedGraphNorm_apply, graphNorm_apply]
  have hsum : ∑ j : V, G.adjMatrix ℝ i j * x j = ∑ j ∈ G.neighborFinset i, x j := by
    simpa [Matrix.mulVec, dotProduct] using SimpleGraph.adjMatrix_mulVec_apply G i x
  rw [hsum]

/-- Normalized edge-weighted values lie in `[0, 1]` when weights and edge matrix are nonnegative
and the denominator at `i` is strictly positive (§8.4.3). -/
theorem weightedGraphNorm_mem_Icc {W : Matrix V V ℝ} {x : V → ℝ}
    (hW : ∀ a b, 0 ≤ W a b) (hx : ∀ a, 0 ≤ x a) {i : V}
    (hden : 0 < x i + ∑ j : V, W i j * x j) :
    weightedGraphNorm W x i ∈ Set.Icc 0 1 := by
  rw [weightedGraphNorm_apply]
  have hsum_nn : 0 ≤ ∑ j : V, W i j * x j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (hx j)
  exact ⟨div_nonneg (hx i) hden.le, (div_le_one hden).mpr (le_add_of_nonneg_right hsum_nn)⟩

/-- Positive scale invariance of edge-weighted graph normalization (§8.4.3). -/
theorem weightedGraphNorm_smul (W : Matrix V V ℝ) {α : ℝ} (hα : 0 < α) (x : V → ℝ) :
    weightedGraphNorm W (α • x) = weightedGraphNorm W x := by
  ext i
  simp only [weightedGraphNorm_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : V, W i j * (α * x j) = α * ∑ j : V, W i j * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, ← mul_add]
  exact mul_div_mul_left _ _ hα.ne'

end EdgeWeightedGraphs

section IntegralNormalization

/-- General integral normalization `f ↦ (x ↦ f x / ∫ y, N x y * f y ∂μ)` on a measurable space
`(X, μ)` with neighborhood kernel `N : X → X → ℝ` (§8.4.4, L1787--1798). -/
noncomputable def integralNorm {X : Type*} [MeasurableSpace X] (N : X → X → ℝ)
    (μ : MeasureTheory.Measure X) (f : X → ℝ) (x : X) : ℝ :=
  f x / ∫ y, N x y * f y ∂μ

theorem integralNorm_def {X : Type*} [MeasurableSpace X] (N : X → X → ℝ)
    (μ : MeasureTheory.Measure X) (f : X → ℝ) :
    integralNorm N μ f = fun x ↦ f x / ∫ y, N x y * f y ∂μ := by
  unfold integralNorm
  rfl

@[simp]
theorem integralNorm_apply {X : Type*} [MeasurableSpace X] (N : X → X → ℝ)
    (μ : MeasureTheory.Measure X) (f : X → ℝ) (x : X) :
    integralNorm N μ f x = f x / ∫ y, N x y * f y ∂μ := by
  unfold integralNorm
  rfl

/-- Nonzero scalar invariance of general integral normalization (§8.4.4). -/
theorem integralNorm_smul {X : Type*} [MeasurableSpace X] (N : X → X → ℝ)
    (μ : MeasureTheory.Measure X) {c : ℝ} (hc : c ≠ 0) (f : X → ℝ) :
    integralNorm N μ (c • f) = integralNorm N μ f := by
  ext x
  simp only [integralNorm_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (fun y ↦ N x y * (c * f y)) = fun y ↦ c • (N x y * f y) := by
    ext y
    simp only [smul_eq_mul]
    ring
  rw [hmul, MeasureTheory.integral_smul, smul_eq_mul]
  exact mul_div_mul_left _ _ hc

/-- Specialization of integral normalization to counting measure on a finite graph recovers
`graphNorm G` (§8.4.4). -/
theorem integralNorm_count_eq_graphNorm {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (x : V → ℝ) :
    let N : V → V → ℝ := fun i j ↦ by classical exact if i = j ∨ G.Adj i j then 1 else 0
    integralNorm N MeasureTheory.Measure.count x = graphNorm G x := by
  classical
  intro N
  ext i
  rw [integralNorm_apply, graphNorm_apply, MeasureTheory.integral_count]
  congr 1
  have hsplit : ∀ j : V,
      N i j * x j = (if j = i then x j else 0) + (if G.Adj i j then x j else 0) := by
    intro j
    dsimp only [N]
    by_cases hji : j = i
    · subst hji
      simp
    · by_cases hadj : G.Adj i j
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij, hadj]
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij, hadj]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [SimpleGraph.mem_neighborFinset]

end IntegralNormalization

end

end Papers.arxiv_2012_07764
