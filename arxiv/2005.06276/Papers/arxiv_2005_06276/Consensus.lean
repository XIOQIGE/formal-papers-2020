/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Peng, Weiyu Li, Qing Ling,
   "Byzantine-Robust Decentralized Stochastic Optimization over Static and Time-Varying
   Networks", arXiv:2005.06276, https://arxiv.org/abs/2005.06276. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2005_06276.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Consensus Equivalence, Subgradient Optimality, and Incidence Spectral Theory

Penalized objective equivalences, consensus-constrained forms, strong convexity and optimizer
uniqueness, Hahn–Banach first-order subgradient optimality conditions, weighted incidence matrix
SVD spectral theory, and exact consensus Theorems 1 and 4 of Peng, Li, and Ling
(`arXiv:2005.06276`), proved completely under standard Lean axioms.

## Main declarations

* Part 1 (Eq. (2), Eq. (6), Eq. (7)):
  `staticPenalizedObj_eq_orientedSum`, `weightedPenalizedObj_eq_expectationForm`,
  `isMinOn_globalObj_iff_consensus`, `isMinOn_globalObj_iff_consensus_static`,
  `isMinOn_globalObj_iff_consensus_avg`, `strongConvexOn_globalObj`,
  `existsUnique_isMinOn_globalObj`, `strongConvexOn_weightedPenalizedObj`,
  `existsUnique_isMinOn_weightedPenalizedObj`, `strongConvexOn_staticPenalizedObj`,
  `existsUnique_isMinOn_staticPenalizedObj`.
* Part 2 (Eq. (A.1), Eq. (B.3), Eq. (D.1)):
  `exists_subgrad_optimality_of_isMinOn_weighted`, `exists_antisymm_subgrad_optimality_static`,
  `exists_antisymm_subgrad_optimality_weighted`.
* Part 3 (Incidence matrix spectral theory): `minPosSingularValue_pos_of_range_pos`,
  `exists_minNorm_sol_of_mem_range`, `weightedIncidenceMatrix_toEuclideanLin_apply`,
  `weightedIncidenceMatrix_transpose_apply`, `weightedIncidenceMatrix_ker_transpose_and_range`.
* Part 4 (Theorem 1, Theorem 4): `weighted_consensus_theorem`,
  `theorem1_static_consensus`, `static_consensus_of_card_eq_one`,
  `theorem4_timeVarying_consensus`, `ae_tendsto_empEdgeFreq_of_isEmpiricalGraphLimit`,
  `ae_liminfEdgeFreq_eq_of_isEmpiricalGraphLimit`, `theorem4_timeVarying_consensus_ae`.
-/

public section

set_option linter.style.longFile 1700

noncomputable section

open Filter MeasureTheory PaperLib.Optimization.FirstOrder Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2005_06276

/-! ### Part 1: Penalized Objectives, Consensus Forms, and Optimizer Uniqueness -/

section ObjectivesAndUniqueness

private lemma sum_orientedEdge_eq_sum_prod {α M : Type*} [Fintype α] [LinearOrder α]
    [AddCommMonoid M] (H : SimpleGraph α) [DecidableRel H.Adj] (f : α → α → M) :
    (∑ e : OrientedEdge H, f e.1.1 e.1.2) =
      ∑ p : α × α, if p.1 < p.2 ∧ H.Adj p.1 p.2 then f p.1 p.2 else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun p : α × α ↦ p.1 < p.2 ∧ H.Adj p.1 p.2)
    (p := fun p : α × α ↦ p.1 < p.2 ∧ H.Adj p.1 p.2) (fun p ↦ by simp)
    (fun p ↦ f p.1 p.2)).symm

private lemma sum_adj_eq_two_mul_orientedEdge {α : Type*} [Fintype α] [LinearOrder α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (g : α → α → ℝ)
    (hg : ∀ i j, H.Adj i j → g i j = g j i) :
    (∑ i : α, ∑ j : α, if H.Adj i j then g i j else 0) =
      2 * ∑ e : OrientedEdge H, g e.1.1 e.1.2 := by
  rw [← Fintype.sum_prod_type', sum_orientedEdge_eq_sum_prod, two_mul]
  have hsplit : (∑ p : α × α, if H.Adj p.1 p.2 then g p.1 p.2 else 0) =
      (∑ p : α × α, if p.1 < p.2 ∧ H.Adj p.1 p.2 then g p.1 p.2 else 0) +
        ∑ p : α × α, if p.2 < p.1 ∧ H.Adj p.1 p.2 then g p.1 p.2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hadj : H.Adj p.1 p.2
    · rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hadj, hlt, not_lt_of_gt hlt]
      · exact absurd heq (H.ne_of_adj hadj)
      · simp [hadj, hgt, not_lt_of_gt hgt]
    · simp [hadj]
  rw [hsplit]; congr 1
  refine Fintype.sum_equiv (Equiv.prodComm α α) _ _ fun p ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  by_cases h1 : p.2 < p.1 ∧ H.Adj p.1 p.2
  · have h2 : p.2 < p.1 ∧ H.Adj p.2 p.1 := ⟨h1.1, h1.2.symm⟩
    simp [h1, h2, hg p.1 p.2 h1.2]
  · have h2 : ¬(p.2 < p.1 ∧ H.Adj p.2 p.1) := fun h ↦ h1 ⟨h.1, h.2.symm⟩
    simp [h1, h2]

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hfs, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hadd : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hadd]
    exact ⟨hfa.add hfs, by rw [integral_add hfa hfs, Finset.sum_insert ha, heq]⟩

/-- The static TV-penalized objective equals the sum of local objectives plus `lam` times the sum
of $\ell_1$ differences over oriented reliable edges `(i, j)` with `i < j`. -/
theorem staticPenalizedObj_eq_orientedSum
    {V Ξ : Type*} [LinearOrder V] [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : {v : V // v ∈ R} → Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam : ℝ)
    (x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)) :
    staticPenalizedObj G R F D f₀ lam x =
      (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i)) +
        lam * ∑ e : OrientedEdge (G.induce (R : Set V)), l1Norm (x e.1.1 - x e.1.2) := by
  rw [staticPenalizedObj_def, Finset.sum_add_distrib]
  congr 1; rw [← Finset.mul_sum]
  have hsum : (∑ i : {v : V // v ∈ R}, ∑ j ∈ regNeighbors G R i, l1Norm (x i - x j)) =
      ∑ i : {v : V // v ∈ R}, ∑ j : {v : V // v ∈ R},
        if (G.induce (R : Set V)).Adj i j then l1Norm (x i - x j) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [regNeighbors_def, Finset.sum_filter]; rfl
  rw [hsum]
  have h2 : (∑ i : {v : V // v ∈ R}, ∑ j : {v : V // v ∈ R},
        if (G.induce (R : Set V)).Adj i j then l1Norm (x i - x j) else 0) =
      2 * ∑ e : OrientedEdge (G.induce (R : Set V)), l1Norm (x e.1.1 - x e.1.2) := by
    convert sum_adj_eq_two_mul_orientedEdge (G.induce (R : Set V))
      (fun i j ↦ l1Norm (x i - x j)) (fun i j _ ↦ l1Norm_sub_comm (x i) (x j))
  rw [h2]; ring

/-- Expectation form of the time-varying average TV-penalized objective (Eq. (7)): when
`a i j` equals the expected edge-appearance indicator under `Gbar`, the weighted oriented-edge sum
equals half the expected sum of $\ell_1$ differences over random regular neighbors. -/
theorem weightedPenalizedObj_eq_expectationForm
    {V Ξ ΩG' : Type*} [LinearOrder V] [MeasurableSpace Ξ] [MeasurableSpace ΩG'] {p : ℕ}
    (R : Finset V) (μG' : Measure ΩG') [IsFiniteMeasure μG']
    (Gbar : ΩG' → SimpleGraph V) [∀ ω', DecidableRel (Gbar ω').Adj]
    (hmeas : ∀ i j : {v : V // v ∈ R}, MeasurableSet {ω' | (Gbar ω').Adj i.1 j.1})
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ) [DecidableRel (avgGraph a).Adj]
    (ha : ∀ i j : {v : V // v ∈ R},
      a i j = ∫ ω', (if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) ∂μG')
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : {v : V // v ∈ R} → Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam : ℝ)
    (x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)) :
    weightedPenalizedObj R a F D f₀ lam x =
      ∑ i : {v : V // v ∈ R},
        (localObj F (D i) f₀ (x i) +
          (lam / 2) * ∫ ω', (∑ j : {v : V // v ∈ R},
            if (Gbar ω').Adj i.1 j.1 then l1Norm (x i - x j) else 0) ∂μG') := by
  have ha_nonneg : ∀ i j, 0 ≤ a i j := fun i j ↦ by
    rw [ha i j]; refine integral_nonneg fun ω' ↦ ?_; split_ifs <;> norm_num
  have ha_symm : ∀ i j, a i j = a j i := fun i j ↦ by
    rw [ha i j, ha j i]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ by simp [SimpleGraph.adj_comm])
  have ha_diag : ∀ i, a i i = 0 := fun i ↦ by
    rw [ha i i]; simp_rw [show ∀ ω', (if (Gbar ω').Adj i.1 i.1 then (1 : ℝ) else 0) = 0 from
      fun ω' ↦ by simp]; simp
  rw [weightedPenalizedObj_def, Finset.sum_add_distrib]
  congr 1
  have hint_eq : ∀ i : {v : V // v ∈ R},
      (∫ ω', (∑ j : {v : V // v ∈ R},
          if (Gbar ω').Adj i.1 j.1 then l1Norm (x i - x j) else 0) ∂μG') =
        ∑ j : {v : V // v ∈ R},
          if (avgGraph a).Adj i j then a i j * l1Norm (x i - x j) else 0 := fun i ↦ by
    rw [(integral_finset_sum_aux Finset.univ fun j _ ↦ by
      rw [show (fun ω' ↦ if (Gbar ω').Adj i.1 j.1 then l1Norm (x i - x j) else 0) =
          Set.indicator {ω' | (Gbar ω').Adj i.1 j.1} (fun _ ↦ l1Norm (x i - x j)) by
        ext ω'; simp [Set.indicator]]
      exact (integrable_const _).indicator (hmeas i j)).2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (fun ω' ↦ if (Gbar ω').Adj i.1 j.1 then l1Norm (x i - x j) else 0) =
        fun ω' ↦ (if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) * l1Norm (x i - x j) by
      ext ω'; split_ifs <;> simp, integral_mul_const, ← ha i j]
    split_ifs with hadj
    · rfl
    · rw [avgGraph_adj_of_symm ha_symm] at hadj
      by_cases hij : i = j
      · subst hij; simp [ha_diag]
      · simp [le_antisymm (not_lt.mp fun hp ↦ hadj ⟨hij, hp⟩) (ha_nonneg i j)]
  simp_rw [hint_eq]; rw [← Finset.mul_sum]
  have h2 := sum_adj_eq_two_mul_orientedEdge (avgGraph a)
    (fun i j ↦ a i j * l1Norm (x i - x j)) (fun i j _ ↦ by rw [ha_symm i j, l1Norm_sub_comm])
  rw [h2]; ring

private lemma eq_of_walk_adj_eq {α β : Type*} {H : SimpleGraph α} {x : α → β}
    (hx : ∀ i j, H.Adj i j → x i = x j) {i j : α} (p : H.Walk i j) : x i = x j := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hx _ _ hadj).trans ih

/-- Equivalence between minimizing `globalObj` and minimizing the consensus-constrained sum of
local objectives over any connected graph `H` on the regular agents. -/
theorem isMinOn_globalObj_iff_consensus
    {V Ξ : Type*} [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (H : SimpleGraph {v : V // v ∈ R}) (hconn : H.Connected)
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : {v : V // v ∈ R} → Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (xTildeStar : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (globalObj R F D f₀) Set.univ xTildeStar ↔
      IsMinOn (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
          ∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i))
        {x | ∀ i j, H.Adj i j → x i = x j}
        (stackModel {v : V // v ∈ R} xTildeStar) := by
  obtain ⟨i₀⟩ := hconn.nonempty
  constructor
  · intro hmin x hx
    have hconst : ∀ i : {v : V // v ∈ R}, x i = x i₀ := fun i ↦
      Nonempty.elim (hconn i i₀) (eq_of_walk_adj_eq hx)
    have hle : globalObj R F D f₀ xTildeStar ≤ globalObj R F D f₀ (x i₀) :=
      hmin (Set.mem_univ (x i₀))
    rw [globalObj_def, globalObj_def] at hle
    simpa [stackModel_apply, hconst] using hle
  · intro hmin y _
    have hmem : stackModel {v : V // v ∈ R} y ∈ {x | ∀ i j, H.Adj i j → x i = x j} :=
      fun _ _ _ ↦ by simp [stackModel_apply]
    have hle :
        (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (stackModel {v : V // v ∈ R} xTildeStar i)) ≤
          ∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (stackModel {v : V // v ∈ R} y i) :=
      hmin hmem
    simpa [globalObj_def, stackModel_apply] using hle

/-- Static consensus-constrained equivalence (Eq. (2)). -/
theorem isMinOn_globalObj_iff_consensus_static
    {V Ξ : Type*} [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) (R : Finset V) (hconn : (G.induce (R : Set V)).Connected)
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : {v : V // v ∈ R} → Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (xTildeStar : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (globalObj R F D f₀) Set.univ xTildeStar ↔
      IsMinOn (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
          ∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i))
        {x | ∀ i j, (G.induce (R : Set V)).Adj i j → x i = x j}
        (stackModel {v : V // v ∈ R} xTildeStar) :=
  isMinOn_globalObj_iff_consensus R (G.induce (R : Set V)) hconn F D f₀ xTildeStar

/-- Average-graph consensus-constrained equivalence (Eq. (6)). -/
theorem isMinOn_globalObj_iff_consensus_avg
    {V Ξ : Type*} [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    (hconn : (avgGraph a).Connected)
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : {v : V // v ∈ R} → Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) (xTildeStar : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (globalObj R F D f₀) Set.univ xTildeStar ↔
      IsMinOn (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
          ∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i))
        {x | ∀ i j, (avgGraph a).Adj i j → x i = x j}
        (stackModel {v : V // v ∈ R} xTildeStar) :=
  isMinOn_globalObj_iff_consensus R (avgGraph a) hconn F D f₀ xTildeStar

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) (convex_univ (E := E))
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x by
      ext x; exact Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_l1Norm_diff {α : Type*} {p : ℕ} (i j : α) :
    ConvexOn ℝ Set.univ
      (fun x : PiLp 2 fun _ : α ↦ EuclideanSpace ℝ (Fin p) ↦ l1Norm (x i - x j)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [show (a • x + b • y) i - (a • x + b • y) j = a • (x i - x j) + b • (y i - y j) by
    ext c; simp [smul_eq_mul]; ring]
  exact convexOn_l1Norm.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma strongConvexOn_add_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℝ} {f g : E → ℝ} (hf : StrongConvexOn Set.univ m f) (hg : ConvexOn ℝ Set.univ g) :
    StrongConvexOn Set.univ m (fun x ↦ f x + g x) := by
  simpa [StrongConvexOn, Pi.add_def] using UniformConvexOn.add hf hg.uniformConvexOn_zero

/-- Strong convexity of `globalObj` with modulus `∑ i, u i` under Assumption 3. -/
theorem strongConvexOn_globalObj
    {V Ξ : Type*} [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ)
    {u : {v : V // v ∈ R} → ℝ}
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀)) :
    StrongConvexOn Set.univ (∑ i : {v : V // v ∈ R}, u i) (globalObj R F D f₀) := by
  rw [strongConvexOn_iff_convex,
    show (fun x ↦ globalObj R F D f₀ x - (∑ i : {v : V // v ∈ R}, u i) / 2 * ‖x‖ ^ 2) =
      fun x ↦ ∑ i : {v : V // v ∈ R}, (localObj F (D i) f₀ x - u i / 2 * ‖x‖ ^ 2) by
      ext x; rw [globalObj_def, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]]
  exact convexOn_finset_sum Finset.univ fun i _ ↦ strongConvexOn_iff_convex.mp (hconv i)

/-- Existence and uniqueness of the global minimizer `xTildeStar` of `globalObj` (Eq. (1)). -/
theorem existsUnique_isMinOn_globalObj
    {V Ξ : Type*} [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (hR : R.Nonempty) (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ)
    {u : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀)) :
    ∃! xTildeStar : EuclideanSpace ℝ (Fin p), IsMinOn (globalObj R F D f₀) Set.univ xTildeStar :=
  existsUnique_isMinOn_of_strongConvexOn
    (Finset.sum_pos (fun i _ ↦ hu i) (Finset.univ_nonempty_iff.mpr hR.to_subtype))
    (strongConvexOn_globalObj R F D f₀ hconv)

private lemma strongConvexOn_networkLocalObj
    {V Ξ : Type*} [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ)
    (D : {v : V // v ∈ R} → Measure Ξ) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ)
    {u : {v : V // v ∈ R} → ℝ} {uMin : ℝ}
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    (hu : ∀ i, uMin ≤ u i) :
    StrongConvexOn Set.univ uMin
      (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
        ∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i)) := by
  rw [strongConvexOn_iff_convex,
    show (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
        (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i)) - uMin / 2 * ‖x‖ ^ 2) =
      fun x ↦ ∑ i : {v : V // v ∈ R},
        (localObj F (D i) f₀ (x i) - uMin / 2 * ‖x i‖ ^ 2) by
      ext x
      have hnorm : ‖x‖ ^ 2 = ∑ i : {v : V // v ∈ R}, ‖x i‖ ^ 2 := by
        simpa [Real.rpow_two] using
          PiLp.norm_sq_eq_of_L2 (β := fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)) x
      rw [hnorm, Finset.mul_sum, Finset.sum_sub_distrib]]
  refine convexOn_finset_sum Finset.univ fun i _ ↦ ?_
  have hi_conv : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin p) ↦
      localObj F (D i) f₀ z - uMin / 2 * ‖z‖ ^ 2) := by
    have h1 := strongConvexOn_iff_convex.mp (hconv i)
    have hnorm_sq : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hid : (a * ‖x‖ + b * ‖y‖) ^ 2 + a * b * (‖x‖ - ‖y‖) ^ 2 =
          a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]; ring
      have hnonneg : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      dsimp only
      simp only [smul_eq_mul]
      linarith
    have h2 : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin p) ↦
        (u i - uMin) / 2 * ‖z‖ ^ 2) :=
      hnorm_sq.smul (by linarith [hu i] : 0 ≤ (u i - uMin) / 2)
    have hadd := h1.add h2
    rwa [show ((fun x : EuclideanSpace ℝ (Fin p) ↦ localObj F (D i) f₀ x - u i / 2 * ‖x‖ ^ 2) +
        fun z ↦ (u i - uMin) / 2 * ‖z‖ ^ 2) =
        fun z ↦ localObj F (D i) f₀ z - uMin / 2 * ‖z‖ ^ 2 from by
      ext z; simp only [Pi.add_apply]; ring] at hadd
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa using hi_conv.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab

/-- Strong convexity of `weightedPenalizedObj` (Eq. (7)) with modulus `uMin`. -/
theorem strongConvexOn_weightedPenalizedObj
    {V Ξ : Type*} [LinearOrder V] [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    [DecidableRel (avgGraph a).Adj]
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : {v : V // v ∈ R} → Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : {v : V // v ∈ R} → ℝ} {uMin : ℝ}
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    (hu : ∀ i, uMin ≤ u i) :
    StrongConvexOn Set.univ uMin (weightedPenalizedObj R a F D f₀ lam) := by
  rw [show weightedPenalizedObj R a F D f₀ lam =
      fun x ↦ (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i)) +
        lam * ∑ e : OrientedEdge (avgGraph a), a e.1.1 e.1.2 * l1Norm (x e.1.1 - x e.1.2) by
      ext x; exact weightedPenalizedObj_def R a F D f₀ lam x]
  have hpen : ConvexOn ℝ Set.univ
      (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
        lam * ∑ e : OrientedEdge (avgGraph a), a e.1.1 e.1.2 * l1Norm (x e.1.1 - x e.1.2)) := by
    have hsum := convexOn_finset_sum (Finset.univ : Finset (OrientedEdge (avgGraph a)))
      fun e _ ↦ (convexOn_l1Norm_diff (p := p) e.1.1 e.1.2).smul (avgGraph_adj.mp e.2.2).2.1.le
    simpa [smul_eq_mul] using hsum.smul hlam
  exact strongConvexOn_add_convexOn (strongConvexOn_networkLocalObj R F D f₀ hconv hu) hpen

/-- Existence and uniqueness of the global minimizer of `weightedPenalizedObj`. -/
theorem existsUnique_isMinOn_weightedPenalizedObj
    {V Ξ : Type*} [LinearOrder V] [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (hR : R.Nonempty) (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    [DecidableRel (avgGraph a).Adj]
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : {v : V // v ∈ R} → Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀)) :
    ∃! xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p),
      IsMinOn (weightedPenalizedObj R a F D f₀ lam) Set.univ xStar :=
  existsUnique_isMinOn_of_strongConvexOn
    ((Finset.lt_inf'_iff (Finset.univ_nonempty_iff.mpr hR.to_subtype)).mpr fun i _ ↦ hu i)
    (strongConvexOn_weightedPenalizedObj R a F D f₀ hlam hconv
      fun i ↦ Finset.inf'_le u (Finset.mem_univ i))

/-- Strong convexity of `staticPenalizedObj` (Eq. (3)) with modulus `uMin`. -/
theorem strongConvexOn_staticPenalizedObj
    {V Ξ : Type*} [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : {v : V // v ∈ R} → Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : {v : V // v ∈ R} → ℝ} {uMin : ℝ}
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    (hu : ∀ i, uMin ≤ u i) :
    StrongConvexOn Set.univ uMin (staticPenalizedObj G R F D f₀ lam) := by
  rw [show staticPenalizedObj G R F D f₀ lam =
      fun x ↦ (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i)) +
        ∑ i : {v : V // v ∈ R}, (lam / 2) * ∑ j ∈ regNeighbors G R i, l1Norm (x i - x j) by
      ext x; rw [staticPenalizedObj_def, Finset.sum_add_distrib]]
  have hpen : ConvexOn ℝ Set.univ
      (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
        ∑ i : {v : V // v ∈ R}, (lam / 2) * ∑ j ∈ regNeighbors G R i, l1Norm (x i - x j)) :=
    convexOn_finset_sum Finset.univ fun i _ ↦ by
      have hinner := convexOn_finset_sum (regNeighbors G R i) fun j _ ↦
        convexOn_l1Norm_diff (α := {v : V // v ∈ R}) (p := p) i j
      simpa [smul_eq_mul] using hinner.smul (by linarith : 0 ≤ lam / 2)
  exact strongConvexOn_add_convexOn (strongConvexOn_networkLocalObj R F D f₀ hconv hu) hpen

/-- Existence and uniqueness of the global minimizer of `staticPenalizedObj`. -/
theorem existsUnique_isMinOn_staticPenalizedObj
    {V Ξ : Type*} [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (hR : R.Nonempty)
    (F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ) (D : {v : V // v ∈ R} → Measure Ξ)
    (f₀ : EuclideanSpace ℝ (Fin p) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀)) :
    ∃! xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p),
      IsMinOn (staticPenalizedObj G R F D f₀ lam) Set.univ xStar :=
  existsUnique_isMinOn_of_strongConvexOn
    ((Finset.lt_inf'_iff (Finset.univ_nonempty_iff.mpr hR.to_subtype)).mpr fun i _ ↦ hu i)
    (strongConvexOn_staticPenalizedObj G R F D f₀ hlam hconv
      fun i ↦ Finset.inf'_le u (Finset.mem_univ i))

end ObjectivesAndUniqueness

/-! ### Part 2: First-Order Subgradient Optimality Conditions -/

section SubgradientOptimality

private lemma abs_add_mul_sub_abs_of_small {a b t : ℝ} (ht0 : 0 ≤ t)
    (ht : a ≠ 0 → t < |a| / (|b| + 1)) :
    |a + t * b| - |a| =
      t * ((if 0 < a then (1 : ℝ) else if a < 0 then -1 else Real.sign b) * b) := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · have hmul : t * (|b| + 1) < -a := (lt_div_iff₀ (by positivity : 0 < |b| + 1)).mp
      (by simpa [abs_of_neg hneg] using ht hneg.ne)
    have hsum_neg : a + t * b < 0 := by
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self b) ht0]
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt_of_gt hneg),
      ite_eq_left_iff.mpr fun hn ↦ absurd hneg hn, abs_of_neg hsum_neg, abs_of_neg hneg]; ring
  · simp only [lt_irrefl, ite_false, zero_add, abs_zero, sub_zero, abs_mul, abs_of_nonneg ht0]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [Real.sign_of_neg hb, abs_of_neg hb]; ring
    · simp
    · rw [Real.sign_of_pos hb, abs_of_pos hb]; ring
  · have hmul : t * (|b| + 1) < a := (lt_div_iff₀ (by positivity : 0 < |b| + 1)).mp
      (by simpa [abs_of_pos hpos] using ht hpos.ne')
    have hsum_pos : 0 < a + t * b := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs b) ht0]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn, abs_of_pos hsum_pos, abs_of_pos hpos]; ring

private lemma inner_edgeSum_eq {α : Type*} [Fintype α] [LinearOrder α] {p : ℕ}
    (H : SimpleGraph α) [DecidableRel H.Adj] (w : OrientedEdge H → ℝ) (lam : ℝ)
    (s : OrientedEdge H → EuclideanSpace ℝ (Fin p))
    (d : PiLp 2 fun _ : α ↦ EuclideanSpace ℝ (Fin p)) :
    (∑ i : α, ⟪lam • ∑ e : OrientedEdge H,
        (if i = e.1.1 then w e • s e else if i = e.1.2 then -(w e • s e) else 0), d i⟫) =
      lam * ∑ e : OrientedEdge H, w e * ⟪s e, d e.1.1 - d e.1.2⟫ := by
  have h1 : ∀ i : α,
      ⟪lam • ∑ e : OrientedEdge H,
          (if i = e.1.1 then w e • s e else if i = e.1.2 then -(w e • s e) else 0), d i⟫ =
        lam * ∑ e : OrientedEdge H,
          (if i = e.1.1 then w e * ⟪s e, d i⟫
           else if i = e.1.2 then -(w e * ⟪s e, d i⟫) else 0) := fun i ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, sum_inner]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp [inner_smul_left, inner_neg_left]
  simp_rw [h1]; rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp_rw [show ∀ i : α,
      (if i = e.1.1 then w e * ⟪s e, d i⟫ else if i = e.1.2 then -(w e * ⟪s e, d i⟫) else 0) =
      (if i = e.1.1 then w e * ⟪s e, d i⟫ else 0) +
        (if i = e.1.2 then -(w e * ⟪s e, d i⟫) else 0) from fun i ↦ by
    by_cases hi : i = e.1.1
    · subst hi; simp [ne_of_lt e.2.1]
    · simp [hi]]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, inner_sub_right]
  ring

private lemma exists_subgrad_optimality_aux
    {α Ξ : Type*} [Fintype α] [LinearOrder α] [MeasurableSpace Ξ] {p : ℕ}
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (w : OrientedEdge H → ℝ)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : α → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradLocal : α → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hgrad : ∀ i x, HasFDerivAt (localObj F (D i) f₀) (innerSL ℝ (gradLocal i x)) x)
    {lam : ℝ}
    {xStar : PiLp 2 fun _ : α ↦ EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn
      (fun x ↦ (∑ i : α, localObj F (D i) f₀ (x i)) +
        lam * ∑ e : OrientedEdge H, w e * l1Norm (x e.1.1 - x e.1.2))
      Set.univ xStar) :
    ∃ s : OrientedEdge H → EuclideanSpace ℝ (Fin p),
      (∀ e, IsSignVec (xStar e.1.1 - xStar e.1.2) (s e)) ∧
      ∀ i : α,
        gradLocal i (xStar i) +
          lam • ∑ e : OrientedEdge H,
            (if i = e.1.1 then w e • s e else if i = e.1.2 then -(w e • s e) else 0) = 0 := by
  let E := PiLp 2 fun _ : α ↦ EuclideanSpace ℝ (Fin p)
  let T : OrientedEdge H → Fin p → Set ℝ := fun e c ↦
    if 0 < (xStar e.1.1 - xStar e.1.2) c then {(1 : ℝ)}
    else if (xStar e.1.1 - xStar e.1.2) c < 0 then {(-1 : ℝ)} else Set.Icc (-1 : ℝ) 1
  let S : Set (OrientedEdge H → Fin p → ℝ) := Set.univ.pi fun e ↦ Set.univ.pi fun c ↦ T e c
  have hS_compact : IsCompact S := isCompact_univ_pi fun e ↦ isCompact_univ_pi fun c ↦ by
    dsimp only [T]; split_ifs <;> [exact isCompact_singleton; exact isCompact_singleton;
      exact isCompact_Icc]
  have hS_convex : Convex ℝ S := convex_pi fun e _ ↦ convex_pi fun c _ ↦ by
    dsimp only [T]; split_ifs <;> [exact convex_singleton _; exact convex_singleton _;
      exact convex_Icc _ _]
  let Φ : (OrientedEdge H → Fin p → ℝ) →ₗ[ℝ] E :=
    { toFun := fun s ↦ WithLp.toLp 2 fun i ↦
        lam • ∑ e : OrientedEdge H,
          (if i = e.1.1 then w e • WithLp.toLp 2 (s e)
           else if i = e.1.2 then -(w e • WithLp.toLp 2 (s e)) else 0)
      map_add' := fun s₁ s₂ ↦ by
        ext i c
        change (lam • ∑ e : OrientedEdge H,
            (if i = e.1.1 then w e • WithLp.toLp 2 ((s₁ + s₂) e)
             else if i = e.1.2 then -(w e • WithLp.toLp 2 ((s₁ + s₂) e)) else 0)) c =
          (lam • ∑ e : OrientedEdge H,
            (if i = e.1.1 then w e • WithLp.toLp 2 (s₁ e)
             else if i = e.1.2 then -(w e • WithLp.toLp 2 (s₁ e)) else 0)) c +
          (lam • ∑ e : OrientedEdge H,
            (if i = e.1.1 then w e • WithLp.toLp 2 (s₂ e)
             else if i = e.1.2 then -(w e • WithLp.toLp 2 (s₂ e)) else 0)) c
        simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs
        · simp
        · simp; ring
        · simp
      map_smul' := fun r s ↦ by
        ext i c
        change (lam • ∑ e : OrientedEdge H,
            (if i = e.1.1 then w e • WithLp.toLp 2 ((r • s) e)
             else if i = e.1.2 then -(w e • WithLp.toLp 2 ((r • s) e)) else 0)) c =
          r * (lam • ∑ e : OrientedEdge H,
            (if i = e.1.1 then w e • WithLp.toLp 2 (s e)
             else if i = e.1.2 then -(w e • WithLp.toLp 2 (s e)) else 0)) c
        simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs
        · simp; ring
        · simp; ring
        · simp }
  let K : Set E := Φ '' S
  let gStar : E := WithLp.toLp 2 fun i ↦ gradLocal i (xStar i)
  have hmem : -gStar ∈ K := by
    by_contra hnot
    obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed (hS_convex.linear_image Φ)
      (hS_compact.image (LinearMap.continuous_of_finiteDimensional Φ)).isClosed hnot
    let d : E := -(InnerProductSpace.toDual ℝ E).symm f
    let s0 : OrientedEdge H → Fin p → ℝ := fun e c ↦
      if 0 < (xStar e.1.1 - xStar e.1.2) c then 1
      else if (xStar e.1.1 - xStar e.1.2) c < 0 then -1
      else Real.sign ((d e.1.1 - d e.1.2) c)
    have hs0_mem : s0 ∈ S := fun e _ c _ ↦ by
      dsimp only [s0, T]; split_ifs
      · exact Set.mem_singleton _
      · exact Set.mem_singleton _
      · rcases lt_trichotomy ((d e.1.1 - d e.1.2) c) 0 with hb | hb | hb
        · rw [Real.sign_of_neg hb]; exact ⟨le_rfl, by norm_num⟩
        · rw [hb, Real.sign_zero]; exact ⟨by norm_num, by norm_num⟩
        · rw [Real.sign_of_pos hb]; exact ⟨by norm_num, le_rfl⟩
    have hdir_neg : ⟪gStar, d⟫ + ⟪Φ s0, d⟫ < 0 := by
      have h1 : -f gStar < u := by simpa [map_neg] using hfu
      have hfz : 0 < f (gStar + Φ s0) := by rw [map_add]; linarith [hfK (Φ s0) ⟨s0, hs0_mem, rfl⟩]
      have hinner : ⟪gStar + Φ s0, d⟫ = -f (gStar + Φ s0) := by
        dsimp only [d]; rw [real_inner_comm, inner_neg_left, InnerProductSpace.toDual_symm_apply]
      rw [← inner_add_left]; linarith
    have hΦ_inner : ⟪Φ s0, d⟫ = lam * ∑ e : OrientedEdge H, w e *
        ∑ c : Fin p, s0 e c * (d e.1.1 - d e.1.2) c := by
      rw [PiLp.inner_apply]
      simpa [Φ, PiLp.inner_apply, mul_comm] using
        inner_edgeSum_eq H w lam (fun e ↦ WithLp.toLp 2 (s0 e)) d
    let r : OrientedEdge H × Fin p → ℝ := fun ec ↦
      if (xStar ec.1.1.1 - xStar ec.1.1.2) ec.2 = 0 then 1
      else |(xStar ec.1.1.1 - xStar ec.1.1.2) ec.2| / (|(d ec.1.1.1 - d ec.1.1.2) ec.2| + 1)
    let δ : ℝ := (insert (1 : ℝ) (Finset.univ.image r)).inf' (Finset.insert_nonempty _ _) id
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact zero_lt_one
      · obtain ⟨ec, _, rfl⟩ := Finset.mem_image.mp hy'
        dsimp only [r]; split_ifs with h0
        · exact zero_lt_one
        · exact div_pos (abs_pos.mpr h0) (by positivity)
    have hpen_diff : ∀ t : ℝ, 0 ≤ t → t < δ →
        (lam * ∑ e : OrientedEdge H,
            w e * l1Norm ((xStar + t • d) e.1.1 - (xStar + t • d) e.1.2)) -
          (lam * ∑ e : OrientedEdge H, w e * l1Norm (xStar e.1.1 - xStar e.1.2)) =
          t * ⟪Φ s0, d⟫ := fun t ht0 htδ ↦ by
      rw [hΦ_inner, ← mul_sub, ← Finset.sum_sub_distrib,
        show t * (lam * ∑ e : OrientedEdge H,
            w e * ∑ c : Fin p, s0 e c * (d e.1.1 - d e.1.2) c) =
          lam * ∑ e : OrientedEdge H,
            w e * (t * ∑ c : Fin p, s0 e c * (d e.1.1 - d e.1.2) c) by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ by ring]
      congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← mul_sub]; congr 1
      rw [l1Norm_def, l1Norm_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [show ((xStar + t • d) e.1.1 - (xStar + t • d) e.1.2) c =
          (xStar e.1.1 - xStar e.1.2) c + t * (d e.1.1 - d e.1.2) c by
        dsimp only [E] at d ⊢
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      refine abs_add_mul_sub_abs_of_small ht0 fun hne ↦ ?_
      have hle : δ ≤ r (e, c) := Finset.inf'_le id
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ _)))
      have hrec : r (e, c) = |(xStar e.1.1 - xStar e.1.2) c| / (|(d e.1.1 - d e.1.2) c| + 1) := by
        dsimp only [r]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      linarith
    let φ : ℝ → ℝ := fun t ↦ ∑ i : α, localObj F (D i) f₀ (xStar i + t • d i)
    have hφ_deriv : HasDerivAt φ ⟪gStar, d⟫ 0 := by
      have hterm : ∀ i : α,
          HasDerivAt (fun t : ℝ ↦ localObj F (D i) f₀ (xStar i + t • d i))
            ⟪gradLocal i (xStar i), d i⟫ 0 := fun i ↦ by
        have hline : HasDerivAt (fun t : ℝ ↦ xStar i + t • d i) (d i) (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (d i)).const_add (xStar i)
        have hfg : HasFDerivAt (localObj F (D i) f₀) (innerSL ℝ (gradLocal i (xStar i)))
            (xStar i + (0 : ℝ) • d i) := by simpa using hgrad i (xStar i)
        have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfg hline
        simpa [Function.comp_def, innerSL_apply_apply] using hcomp
      have hinner : (∑ i : α, ⟪gradLocal i (xStar i), d i⟫) = ⟪gStar, d⟫ := by
        rw [PiLp.inner_apply]
      simpa [φ, hinner] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hterm i)
    have hev := (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).eventually
      (Iio_mem_nhds (show ⟪gStar, d⟫ < -⟪Φ s0, d⟫ by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη_pos, hη⟩ := hev
    let t : ℝ := min δ η / 2
    have ht_pos : 0 < t := by positivity
    have ht_lt_δ : t < δ := by dsimp only [t]; linarith [min_le_left δ η]
    have ht_lt_η : t < η := by dsimp only [t]; linarith [min_le_right δ η]
    have hslope_lt : slope φ 0 t < -⟪Φ s0, d⟫ :=
      hη (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_η) (ne_of_gt ht_pos)
    rw [slope_def_field, sub_zero] at hslope_lt
    have hφ_lt : φ t - φ 0 < -(t * ⟪Φ s0, d⟫) := by
      have := (div_lt_iff₀ ht_pos).mp hslope_lt; linarith
    have hφ0 : φ 0 = ∑ i : α, localObj F (D i) f₀ (xStar i) := by simp [φ]
    have hφt : φ t = ∑ i : α, localObj F (D i) f₀ ((xStar + t • d) i) := rfl
    exact not_lt_of_ge (hmin (Set.mem_univ (xStar + t • d)))
      (by linarith [hpen_diff t ht_pos.le ht_lt_δ])
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hmem
  refine ⟨fun e ↦ WithLp.toLp 2 (s₀ e), fun e ↦ isSignVec_iff.mpr fun c ↦ ?_, fun i ↦ ?_⟩
  · have hc : s₀ e c ∈ T e c := hs₀_mem e (Set.mem_univ e) c (Set.mem_univ c)
    dsimp only [T] at hc; rw [isScalarSign_iff]
    rcases lt_trichotomy ((xStar e.1.1 - xStar e.1.2) c) 0 with hneg | hzero | hpos
    · have hnp : ¬ (0 < (xStar e.1.1 - xStar e.1.2) c) := not_lt_of_gt hneg
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnp,
        ite_eq_left_iff.mpr fun hn ↦ absurd hneg hn, Set.mem_singleton_iff] at hc
      exact ⟨fun hp ↦ absurd hp hnp, fun _ ↦ hc, by simp [hc]⟩
    · rw [hzero] at hc ⊢
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), Set.mem_Icc] at hc
      exact ⟨fun hp ↦ absurd hp (lt_irrefl 0), fun hn ↦ absurd hn (lt_irrefl 0), abs_le.mpr hc⟩
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn, Set.mem_singleton_iff] at hc
      exact ⟨fun _ ↦ hc, fun hn ↦ absurd hn (not_lt_of_gt hpos), by simp [hc]⟩
  · have hi := congrArg (fun z : E ↦ z i) hs₀_eq
    have hadd : gStar i + (Φ s₀) i = 0 := by rw [hi, PiLp.neg_apply, add_neg_cancel]
    simpa [gStar, Φ] using hadd

/-- First-order subgradient optimality condition (Eq. (A.1), Eq. (D.2))
for a minimizer of a general weighted TV-penalized objective on a graph `(H, w)`. -/
theorem exists_subgrad_optimality_of_isMinOn_weighted
    {V Ξ : Type*} [LinearOrder V] [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (H : SimpleGraph {v : V // v ∈ R}) [DecidableRel H.Adj]
    (w : OrientedEdge H → ℝ)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : {v : V // v ∈ R} → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hgrad : ∀ i x, HasFDerivAt (localObj F (D i) f₀) (innerSL ℝ (gradLocal i x)) x)
    {lam : ℝ}
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn
      (fun x ↦ (∑ i, localObj F (D i) f₀ (x i)) +
        lam * ∑ e : OrientedEdge H, w e * l1Norm (x e.1.1 - x e.1.2))
      Set.univ xStar) :
    ∃ s : OrientedEdge H → EuclideanSpace ℝ (Fin p),
      (∀ e, IsSignVec (xStar e.1.1 - xStar e.1.2) (s e)) ∧
      ∀ i : {v : V // v ∈ R},
        gradLocal i (xStar i) +
          lam • ∑ e : OrientedEdge H,
            (if i = e.1.1 then w e • s e else if i = e.1.2 then -(w e • s e) else 0) = 0 := by
  obtain ⟨s, hs_sign, hs_opt⟩ := exists_subgrad_optimality_aux H w hgrad hmin
  exact ⟨s, hs_sign, fun i ↦ by convert hs_opt i⟩

private lemma build_antisymm_subgrad
    {α : Type*} [Fintype α] [LinearOrder α] {p : ℕ}
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (a : α → α → ℝ) (ha_symm : ∀ i j, a i j = a j i)
    (xStar : PiLp 2 fun _ : α ↦ EuclideanSpace ℝ (Fin p))
    (s : OrientedEdge H → EuclideanSpace ℝ (Fin p))
    (hs_sign : ∀ e, IsSignVec (xStar e.1.1 - xStar e.1.2) (s e)) :
    ∃ sFull : α → α → EuclideanSpace ℝ (Fin p),
      (∀ i j, H.Adj i j → IsSignVec (xStar i - xStar j) (sFull i j)) ∧
      (∀ i j, sFull j i = -sFull i j) ∧
      (∀ i j, lInfNorm (sFull i j) ≤ 1) ∧
      ∀ i : α,
        (∑ e : OrientedEdge H,
          (if i = e.1.1 then a e.1.1 e.1.2 • s e
           else if i = e.1.2 then -(a e.1.1 e.1.2 • s e) else 0)) =
        ∑ j : α, if H.Adj i j then a i j • sFull i j else 0 := by
  let sFull : α → α → EuclideanSpace ℝ (Fin p) := fun u v ↦
    if h : u < v ∧ H.Adj u v then s ⟨(u, v), h⟩
    else if h' : v < u ∧ H.Adj v u then -s ⟨(v, u), h'⟩ else 0
  have hsFull_edge : ∀ e : OrientedEdge H, sFull e.1.1 e.1.2 = s e := fun e ↦ by
    simp [sFull, e.2]
  have hsFull_anti : ∀ i j : α, sFull j i = -sFull i j := fun i j ↦ by
    dsimp only [sFull]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hnot : ¬ (j < i) := not_lt_of_gt hlt
      by_cases hadj : H.Adj i j
      · simp [hnot, hlt, hadj]
      · simp [hnot, hadj]
    · simp
    · have hnot : ¬ (i < j) := not_lt_of_gt hgt
      by_cases hadj : H.Adj j i
      · simp [hnot, hgt, hadj]
      · simp [hnot, hadj]
  refine ⟨sFull, fun i j hadj ↦ ?_, hsFull_anti, fun i j ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [sFull]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · simp only [hlt, hadj, and_self, dite_true]; exact hs_sign ⟨(i, j), hlt, hadj⟩
    · exact absurd heq (H.ne_of_adj hadj)
    · simp only [not_lt_of_gt hgt, false_and, dite_false, hgt, hadj.symm, and_self, dite_true]
      have hneg := (hs_sign ⟨(j, i), hgt, hadj.symm⟩).neg; rwa [neg_sub] at hneg
  · dsimp only [sFull]; split_ifs with h1 h2
    · exact (hs_sign ⟨(i, j), h1⟩).lInfNorm_le_one
    · rw [lInfNorm_def, WithLp.ofLp_neg, norm_neg, ← lInfNorm_def]
      exact (hs_sign ⟨(j, i), h2⟩).lInfNorm_le_one
    · simp [lInfNorm_def]
  · simp_rw [← hsFull_edge]
    rw [sum_orientedEdge_eq_sum_prod H (fun u v ↦
      if i = u then a u v • sFull u v else if i = v then -(a u v • sFull u v) else 0),
      Fintype.sum_prod_type]
    have hsplit : ∀ u v : α,
        (if u < v ∧ H.Adj u v then
            if i = u then a u v • sFull u v else if i = v then -(a u v • sFull u v) else 0
         else 0) =
        (if i = u then if u < v ∧ H.Adj u v then a u v • sFull u v else 0 else 0) +
          (if i = v then if u < v ∧ H.Adj u v then -(a u v • sFull u v) else 0 else 0) :=
      fun u v ↦ by
        by_cases h : u < v ∧ H.Adj u v
        · by_cases hu : i = u
          · subst hu; simp [h, ne_of_lt h.1]
          · simp [h, hu]
        · simp [h]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ u : α, ∑ v : α,
        if i = u then if u < v ∧ H.Adj u v then a u v • sFull u v else 0 else 0) =
        ∑ j : α, if i < j ∧ H.Adj i j then a i j • sFull i j else 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    have h2 : (∑ u : α, ∑ v : α,
        if i = v then if u < v ∧ H.Adj u v then -(a u v • sFull u v) else 0 else 0) =
        ∑ j : α, if j < i ∧ H.Adj i j then a i j • sFull i j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        by_cases hlt : j < i ∧ H.Adj j i
        · have hlt' : j < i ∧ H.Adj i j := ⟨hlt.1, hlt.2.symm⟩
          simp only [hlt, hlt']
          rw [ha_symm j i, hsFull_anti j i, smul_neg]
        · have hlt' : ¬ (j < i ∧ H.Adj i j) := fun h ↦ hlt ⟨h.1, h.2.symm⟩
          simp [hlt, hlt']
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : H.Adj i j
    · rcases lt_trichotomy i j with hlt | heq | hgt
      · simp [hadj, hlt, not_lt_of_gt hlt]
      · exact absurd heq (H.ne_of_adj hadj)
      · simp [hadj, hgt, not_lt_of_gt hgt]
    · simp [hadj]

/-- Antisymmetric first-order subgradient optimality condition (Eq. (B.3)) for a minimizer
`xStar` of `staticPenalizedObj`. -/
theorem exists_antisymm_subgrad_optimality_static
    {V Ξ : Type*} [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : {v : V // v ∈ R} → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hgrad : ∀ i x, HasFDerivAt (localObj F (D i) f₀) (innerSL ℝ (gradLocal i x)) x)
    {lam : ℝ}
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn (staticPenalizedObj G R F D f₀ lam) Set.univ xStar) :
    ∃ s : {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p),
      (∀ i j, G.Adj i.1 j.1 → IsSignVec (xStar i - xStar j) (s i j)) ∧
      (∀ i j, G.Adj i.1 j.1 → s j i = -s i j) ∧
      ∀ i : {v : V // v ∈ R},
        gradLocal i (xStar i) + lam • ∑ j ∈ regNeighbors G R i, s i j = 0 := by
  classical
  let eFin := Fintype.equivFin {v : V // v ∈ R}
  let lo : LinearOrder {v : V // v ∈ R} := LinearOrder.lift' eFin eFin.injective
  let H : SimpleGraph {v : V // v ∈ R} := G.induce (R : Set V)
  have hobj : ∀ x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p),
      staticPenalizedObj G R F D f₀ lam x =
        (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i)) +
          lam * ∑ e : @OrientedEdge _ lo H, (1 : ℝ) * l1Norm (x e.1.1 - x e.1.2) := fun x ↦ by
    rw [staticPenalizedObj_def, Finset.sum_add_distrib]; congr 1; rw [← Finset.mul_sum]
    have hsum : (∑ i : {v : V // v ∈ R}, ∑ j ∈ regNeighbors G R i, l1Norm (x i - x j)) =
        ∑ i : {v : V // v ∈ R}, ∑ j : {v : V // v ∈ R},
          if H.Adj i j then l1Norm (x i - x j) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [regNeighbors_def, Finset.sum_filter]; rfl
    rw [hsum]
    have h2 := @sum_adj_eq_two_mul_orientedEdge _ _ lo H _
      (fun i j ↦ l1Norm (x i - x j)) (fun i j _ ↦ l1Norm_sub_comm (x i) (x j))
    simp only [one_mul]; rw [h2]; ring
  have hmin' : IsMinOn
      (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
        (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i)) +
          lam * ∑ e : @OrientedEdge _ lo H, (1 : ℝ) * l1Norm (x e.1.1 - x e.1.2))
      Set.univ xStar := fun x hx ↦ by
    change (∑ i, localObj F (D i) f₀ (xStar i)) +
        lam * ∑ e : @OrientedEdge _ lo H, (1 : ℝ) * l1Norm (xStar e.1.1 - xStar e.1.2) ≤
      (∑ i, localObj F (D i) f₀ (x i)) +
        lam * ∑ e : @OrientedEdge _ lo H, (1 : ℝ) * l1Norm (x e.1.1 - x e.1.2)
    rw [← hobj xStar, ← hobj x]
    exact hmin hx
  obtain ⟨s, hs_sign, hs_opt⟩ :=
    @exists_subgrad_optimality_aux _ _ _ lo _ _ H _ (fun _ ↦ 1)
      F D f₀ gradLocal hgrad lam xStar hmin'
  obtain ⟨sFull, hsf_sign, hsf_anti, _, hsf_sum⟩ :=
    @build_antisymm_subgrad _ _ lo _ H _ (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) xStar s hs_sign
  refine ⟨sFull, fun i j hadj ↦ hsf_sign i j hadj, fun i j _ ↦ hsf_anti i j, fun i ↦ ?_⟩
  have hreg : (∑ j ∈ regNeighbors G R i, sFull i j) =
      ∑ j : {v : V // v ∈ R}, if H.Adj i j then (1 : ℝ) • sFull i j else 0 := by
    rw [regNeighbors_def, Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by simp [H]
  rw [hreg, ← hsf_sum i]; exact hs_opt i

/-- Antisymmetric first-order subgradient optimality condition (Eq. (D.1)) for a
minimizer `xStar` of `weightedPenalizedObj` with symmetric nonnegative average weights `a`. -/
theorem exists_antisymm_subgrad_optimality_weighted
    {V Ξ : Type*} [LinearOrder V] [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    [DecidableRel (avgGraph a).Adj]
    (ha_symm : ∀ i j, a i j = a j i) (ha_nonneg : ∀ i j, 0 ≤ a i j)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : {v : V // v ∈ R} → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hgrad : ∀ i x, HasFDerivAt (localObj F (D i) f₀) (innerSL ℝ (gradLocal i x)) x)
    {lam : ℝ}
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn (weightedPenalizedObj R a F D f₀ lam) Set.univ xStar) :
    ∃ sbar : {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p),
      (∀ i j, (avgGraph a).Adj i j → IsSignVec (xStar i - xStar j) (sbar i j)) ∧
      (∀ i j, sbar j i = -sbar i j) ∧
      (∀ i j, lInfNorm (sbar i j) ≤ 1) ∧
      ∀ i : {v : V // v ∈ R},
        gradLocal i (xStar i) + lam • ∑ j : {v : V // v ∈ R}, a i j • sbar i j = 0 := by
  have hmin' : IsMinOn
      (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
        (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (x i)) +
          lam * ∑ e : OrientedEdge (avgGraph a), a e.1.1 e.1.2 * l1Norm (x e.1.1 - x e.1.2))
      Set.univ xStar := fun x hx ↦ by
    change (∑ i, localObj F (D i) f₀ (xStar i)) +
        lam * ∑ e : OrientedEdge (avgGraph a),
          a e.1.1 e.1.2 * l1Norm (xStar e.1.1 - xStar e.1.2) ≤
      (∑ i, localObj F (D i) f₀ (x i)) +
        lam * ∑ e : OrientedEdge (avgGraph a),
          a e.1.1 e.1.2 * l1Norm (x e.1.1 - x e.1.2)
    rw [← weightedPenalizedObj_def, ← weightedPenalizedObj_def]
    exact hmin hx
  obtain ⟨s, hs_sign, hs_opt⟩ := exists_subgrad_optimality_aux (avgGraph a)
    (fun e ↦ a e.1.1 e.1.2) hgrad hmin'
  obtain ⟨sbar, hsb_sign, hsb_anti, hsb_norm, hsb_sum⟩ :=
    build_antisymm_subgrad (avgGraph a) a ha_symm xStar s hs_sign
  refine ⟨sbar, hsb_sign, hsb_anti, hsb_norm, fun i ↦ ?_⟩
  have hfull : (∑ j : {v : V // v ∈ R}, a i j • sbar i j) =
      ∑ j : {v : V // v ∈ R}, if (avgGraph a).Adj i j then a i j • sbar i j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with hadj
      · rfl
      · rw [avgGraph_adj_of_symm ha_symm] at hadj
        by_cases hij : i = j
        · subst hij
          have h0 : sbar i i = 0 := by
            ext c; have hc := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z c) (hsb_anti i i)
            simp only [PiLp.neg_apply] at hc; simp only [PiLp.zero_apply]; linarith
          simp [h0]
        · simp [le_antisymm (not_lt.mp fun hp ↦ hadj ⟨hij, hp⟩) (ha_nonneg i j)]
  rw [hfull, ← hsb_sum i]; exact hs_opt i

end SubgradientOptimality

/-! ### Part 3: Incidence Matrix Spectral Theory & Minimum-Norm SVD Solution -/

section IncidenceSpectralTheory

/-- Characterization and positivity of `minPosSingularValue A` when `A` has positive rank. -/
theorem minPosSingularValue_pos_of_range_pos
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ)
    (hrank : 0 < Module.finrank ℝ (LinearMap.range A.toEuclideanLin)) :
    0 < minPosSingularValue A ∧
      minPosSingularValue A =
        A.toEuclideanLin.singularValues (Module.finrank ℝ (LinearMap.range A.toEuclideanLin) - 1) ∧
      ∀ k : ℕ, 0 < A.toEuclideanLin.singularValues k →
        minPosSingularValue A ≤ A.toEuclideanLin.singularValues k := by
  let T := A.toEuclideanLin
  let r := Module.finrank ℝ (LinearMap.range T)
  have hpos : 0 < T.singularValues (r - 1) :=
    T.singularValues_pos_iff_lt_finrank_range.mpr (Nat.sub_lt hrank zero_lt_one)
  have hleast : IsLeast {s : ℝ | ∃ k : ℕ, T.singularValues k = s ∧ 0 < s}
      (T.singularValues (r - 1)) := by
    refine ⟨⟨r - 1, rfl, hpos⟩, ?_⟩
    rintro _ ⟨k, rfl, hk⟩
    exact T.singularValues_antitone
      (Nat.le_sub_one_of_lt (T.singularValues_pos_iff_lt_finrank_range.mp hk))
  have heq : minPosSingularValue A = T.singularValues (r - 1) := by
    rw [minPosSingularValue_def]; exact hleast.csInf_eq
  exact ⟨heq ▸ hpos, heq, fun k hk ↦ heq ▸ T.singularValues_antitone
    (Nat.le_sub_one_of_lt (T.singularValues_pos_iff_lt_finrank_range.mp hk))⟩

/-- Minimum-norm SVD solution to `A.toEuclideanLin s = v` for `v ∈ LinearMap.range A.toEuclideanLin`
with norm bound `‖s‖ ≤ (1 / minPosSingularValue A) * ‖v‖`. -/
theorem exists_minNorm_sol_of_mem_range
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ)
    (hrank : 0 < Module.finrank ℝ (LinearMap.range A.toEuclideanLin))
    {v : EuclideanSpace ℝ m} (hv : v ∈ LinearMap.range A.toEuclideanLin) :
    ∃ s : EuclideanSpace ℝ n,
      A.toEuclideanLin s = v ∧ ‖s‖ ≤ (1 / minPosSingularValue A) * ‖v‖ := by
  let T := A.toEuclideanLin
  obtain ⟨hσ_pos, _, hσ_le⟩ := minPosSingularValue_pos_of_range_pos A hrank
  obtain ⟨x, hx⟩ := hv
  let c : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) → ℝ := fun k ↦
    if 0 < T.singularValues k then (T.singularValues k)⁻¹ * ⟪T.leftSingularVector k, v⟫ else 0
  let s : EuclideanSpace ℝ n := ∑ k, c k • T.rightSingularBasis k
  refine ⟨s, ?_, ?_⟩
  · have hTs : T s = ∑ k, c k • (T.singularValues k • T.leftSingularVector k) := by
      simp only [s, map_sum, map_smul, T.apply_rightSingularBasis, RCLike.ofReal_real_eq_id, id_eq]
    rw [hTs, ← hx, T.apply_eq_sum_singularValues_smul x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ⟪T.leftSingularVector k, T x⟫ =
        T.singularValues k * ⟪T.rightSingularBasis k, x⟫ := by
      rw [← LinearMap.adjoint_inner_left, T.adjoint_leftSingularVector, inner_smul_left,
        RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    by_cases hk : 0 < T.singularValues k
    · rw [show c k = (T.singularValues k)⁻¹ * ⟪T.leftSingularVector k, T x⟫ by
        rw [hx]; simp [c, hk], hinner, smul_smul, smul_smul]
      congr 1; field_simp [hk.ne']
    · simp [c, le_antisymm (not_lt.mp hk) (T.singularValues_nonneg k)]
  · have hnorm_sq : ‖s‖ ^ 2 = ∑ k, (c k) ^ 2 := by
      rw [← T.rightSingularBasis.repr.norm_map s, euclidean_norm_sq_eq_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show T.rightSingularBasis.repr s k = c k by
          simp [s, map_sum, map_smul, OrthonormalBasis.repr_self, Pi.single_apply]]
    have hsq_le : ‖s‖ ^ 2 ≤ ((1 / minPosSingularValue A) * ‖v‖) ^ 2 := by
      rw [hnorm_sq, mul_pow, one_div]
      calc ∑ k, (c k) ^ 2
          ≤ ∑ k, (minPosSingularValue A)⁻¹ ^ 2 * ‖⟪T.leftSingularVector k, v⟫‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ by
              dsimp only [c]; split_ifs with hk
              · rw [mul_pow, Real.norm_eq_abs, sq_abs]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) (inv_anti₀ hσ_pos (hσ_le k hk)) 2) (sq_nonneg _)
              · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
        _ = (minPosSingularValue A)⁻¹ ^ 2 * ∑ k, ‖⟪T.leftSingularVector k, v⟫‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (minPosSingularValue A)⁻¹ ^ 2 * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (T.sum_norm_inner_leftSingularVector_sq_le v) (by positivity)
    have hrhs : 0 ≤ (1 / minPosSingularValue A) * ‖v‖ := by positivity
    nlinarith [norm_nonneg s, hsq_le]

/-- Coordinate evaluation of `(weightedIncidenceMatrix H w).toEuclideanLin s`. -/
theorem weightedIncidenceMatrix_toEuclideanLin_apply
    {α : Type*} [Fintype α] [LinearOrder α] (H : SimpleGraph α) [DecidableRel H.Adj]
    (w : OrientedEdge H → ℝ) (s : EuclideanSpace ℝ (OrientedEdge H)) (i : α) :
    (weightedIncidenceMatrix H w).toEuclideanLin s i =
      ∑ e : OrientedEdge H,
        if i = e.1.1 then w e * s e else if i = e.1.2 then -(w e * s e) else 0 := by
  change (Matrix.mulVec (weightedIncidenceMatrix H w) (WithLp.ofLp s)) i = _
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [weightedIncidenceMatrix_apply]; split_ifs <;> simp

/-- Coordinate evaluation of `(weightedIncidenceMatrix H w)ᵀ.toEuclideanLin y`. -/
theorem weightedIncidenceMatrix_transpose_apply
    {α : Type*} [Fintype α] [LinearOrder α] (H : SimpleGraph α)
    (w : OrientedEdge H → ℝ) (y : EuclideanSpace ℝ α) (e : OrientedEdge H) :
    (weightedIncidenceMatrix H w)ᵀ.toEuclideanLin y e = w e * (y e.1.1 - y e.1.2) := by
  change (Matrix.mulVec (weightedIncidenceMatrix H w)ᵀ (WithLp.ofLp y)) e = _
  rw [Matrix.mulVec, dotProduct]
  simp_rw [show ∀ i : α, (weightedIncidenceMatrix H w)ᵀ e i * y i =
      (if i = e.1.1 then w e * y i else 0) + (if i = e.1.2 then -(w e * y i) else 0) from
    fun i ↦ by
      rw [Matrix.transpose_apply, weightedIncidenceMatrix_apply]
      by_cases h1 : i = e.1.1
      · subst h1; simp [ne_of_lt e.2.1]
      · by_cases h2 : i = e.1.2
        · subst h2; simp [h1]
        · simp [h1, h2]]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Spectral and range characterization of `weightedIncidenceMatrix H w` on a connected graph `H`
with at least two vertices and strictly positive edge weights. -/
theorem weightedIncidenceMatrix_ker_transpose_and_range
    {α : Type*} [Fintype α] [LinearOrder α] (H : SimpleGraph α) [DecidableRel H.Adj]
    (hconn : H.Connected) (hcard : 2 ≤ Fintype.card α)
    (w : OrientedEdge H → ℝ) (hw : ∀ e, 0 < w e) :
    (∀ y : EuclideanSpace ℝ α,
        (weightedIncidenceMatrix H w)ᵀ.toEuclideanLin y = 0 ↔ ∀ i j : α, y i = y j) ∧
      Module.finrank ℝ (LinearMap.range (weightedIncidenceMatrix H w).toEuclideanLin) =
        Fintype.card α - 1 ∧
      0 < minPosSingularValue (weightedIncidenceMatrix H w) ∧
      (∀ v : EuclideanSpace ℝ α,
        (∑ i : α, v i) = 0 → v ∈ LinearMap.range (weightedIncidenceMatrix H w).toEuclideanLin) := by
  let A := weightedIncidenceMatrix H w
  have hker : ∀ y : EuclideanSpace ℝ α, Aᵀ.toEuclideanLin y = 0 ↔ ∀ i j : α, y i = y j := fun y ↦ by
    constructor
    · intro hy i j
      refine Nonempty.elim (hconn i j) (eq_of_walk_adj_eq fun u v huv ↦ ?_)
      rcases lt_trichotomy u v with hlt | heq | hgt
      · have he := congrArg (fun z : EuclideanSpace ℝ (OrientedEdge H) ↦ z ⟨(u, v), hlt, huv⟩) hy
        rw [weightedIncidenceMatrix_transpose_apply, PiLp.zero_apply] at he
        linarith [(mul_eq_zero.mp he).resolve_left (hw ⟨(u, v), hlt, huv⟩).ne']
      · exact absurd heq (H.ne_of_adj huv)
      · have he := congrArg
          (fun z : EuclideanSpace ℝ (OrientedEdge H) ↦ z ⟨(v, u), hgt, huv.symm⟩) hy
        rw [weightedIncidenceMatrix_transpose_apply, PiLp.zero_apply] at he
        linarith [(mul_eq_zero.mp he).resolve_left (hw ⟨(v, u), hgt, huv.symm⟩).ne']
    · intro hconst; ext e
      rw [weightedIncidenceMatrix_transpose_apply, PiLp.zero_apply, hconst e.1.1 e.1.2, sub_self,
        mul_zero]
  let ones : EuclideanSpace ℝ α := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  obtain ⟨i₀⟩ := hconn.nonempty
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ α ↦ z i₀) h0; simp [ones] at this
  have hker_span : LinearMap.ker Aᵀ.toEuclideanLin = Submodule.span ℝ {ones} := by
    ext y; rw [LinearMap.mem_ker, hker, Submodule.mem_span_singleton]
    exact ⟨fun hconst ↦ ⟨y i₀, by ext i; simpa [ones] using (hconst i i₀).symm⟩,
      fun ⟨c, hc⟩ i j ↦ by rw [← hc]; simp [ones]⟩
  have hadj_eq : Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
    rw [show Aᵀ = A.conjTranspose by ext e i; rfl]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  have hrange_eq : LinearMap.range A.toEuclideanLin = (Submodule.span ℝ {ones})ᗮ := by
    rw [← hker_span, hadj_eq, LinearMap.orthogonal_ker, LinearMap.adjoint_adjoint]
  have hrank : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = Fintype.card α - 1 := by
    have hsum := (Submodule.span ℝ {ones}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hones_ne, ← hrange_eq, finrank_euclideanSpace] at hsum; omega
  exact ⟨hker, hrank, (minPosSingularValue_pos_of_range_pos A (by omega)).1, fun v hv ↦ by
    rw [hrange_eq, Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
    simpa [ones] using hv⟩

end IncidenceSpectralTheory

/-! ### Part 4: Consensus Equivalence Theorems (Theorem 1 and Theorem 4) -/

section ConsensusTheorems

/-- Master exact-consensus theorem: on any connected weighted graph `(H, w)` with at least two
regular agents and positive weights, under Assumption 3, if
`lam ≥ weightedLambda0 H w (fun i ↦ gradLocal i xTildeStar)`, then every minimizer `xStar` of the
weighted TV-penalized problem equals `stackModel _ xTildeStar`. -/
theorem weighted_consensus_theorem
    {V Ξ : Type*} [LinearOrder V] [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (H : SimpleGraph {v : V // v ∈ R}) [DecidableRel H.Adj]
    (hconn : H.Connected) (hcard : 2 ≤ Fintype.card {v : V // v ∈ R})
    (w : OrientedEdge H → ℝ) (hw : ∀ e, 0 < w e)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : {v : V // v ∈ R} → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hgrad : ∀ i x, HasFDerivAt (localObj F (D i) f₀) (innerSL ℝ (gradLocal i x)) x)
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hxTilde : IsMinOn (globalObj R F D f₀) Set.univ xTildeStar)
    {lam : ℝ} (hlam : weightedLambda0 H w (fun i ↦ gradLocal i xTildeStar) ≤ lam)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hx : IsMinOn
      (fun x ↦ (∑ i, localObj F (D i) f₀ (x i)) +
        lam * ∑ e : OrientedEdge H, w e * l1Norm (x e.1.1 - x e.1.2))
      Set.univ xStar) :
    xStar = stackModel {v : V // v ∈ R} xTildeStar := by
  set A := weightedIncidenceMatrix H w with hA_def
  obtain ⟨_, hrank₀, hσ_pos₀, hmem_range₀⟩ :=
    weightedIncidenceMatrix_ker_transpose_and_range H hconn hcard w hw
  have hrank : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) =
      Fintype.card {v : V // v ∈ R} - 1 := by
    convert hrank₀
  have hσ_pos : 0 < minPosSingularValue A := by convert hσ_pos₀
  have hmem_range : ∀ v : EuclideanSpace ℝ {v : V // v ∈ R},
      (∑ i : {v : V // v ∈ R}, v i) = 0 → v ∈ LinearMap.range A.toEuclideanLin := fun v hv ↦ by
    convert hmem_range₀ v hv
  have hrank_pos : 0 < Module.finrank ℝ (LinearMap.range A.toEuclideanLin) := by
    rw [hrank]; omega
  have hlam0_nonneg : 0 ≤ weightedLambda0 H w (fun i ↦ gradLocal i xTildeStar) := by
    rw [weightedLambda0_def]
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hσ_pos₀.le) (maxLInfNorm_nonneg _)
  have hlam_nonneg : 0 ≤ lam := hlam0_nonneg.trans hlam
  have hsum_grad : (∑ i : {v : V // v ∈ R}, gradLocal i xTildeStar) = 0 := by
    have hglobal_fderiv :
        HasFDerivAt (globalObj R F D f₀)
          (innerSL ℝ (∑ i : {v : V // v ∈ R}, gradLocal i xTildeStar)) xTildeStar := by
      rw [show globalObj R F D f₀ = fun x ↦ ∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ x by
        ext x; exact globalObj_def R F D f₀ x, map_sum]
      exact HasFDerivAt.fun_sum fun i _ ↦ hgrad i xTildeStar
    have hloc : IsLocalMin (globalObj R F D f₀) xTildeStar :=
      Filter.Eventually.of_forall fun y ↦ hxTilde (Set.mem_univ y)
    exact innerSL_inj.mp ((hloc.hasFDerivAt_eq_zero hglobal_fderiv).trans
      (map_zero (innerSL ℝ)).symm)
  have hexists_s : ∃ s : OrientedEdge H → EuclideanSpace ℝ (Fin p),
      (∀ e, lInfNorm (s e) ≤ 1) ∧
      ∀ i : {v : V // v ∈ R},
        gradLocal i xTildeStar +
          lam • ∑ e : OrientedEdge H,
            (if i = e.1.1 then w e • s e else if i = e.1.2 then -(w e • s e) else 0) = 0 := by
    rcases eq_or_lt_of_le hlam_nonneg with hlam0 | hlam_pos
    · have hlam0_eq : weightedLambda0 H w (fun i ↦ gradLocal i xTildeStar) = 0 :=
        le_antisymm (hlam.trans hlam0.symm.le) hlam0_nonneg
      rw [weightedLambda0_def] at hlam0_eq
      have hcard_pos : (0 : ℝ) < (Fintype.card {v : V // v ∈ R} : ℝ) := by
        exact_mod_cast (by omega : 0 < Fintype.card {v : V // v ∈ R})
      have hmax0 : maxLInfNorm (fun i ↦ gradLocal i xTildeStar) = 0 :=
        (mul_eq_zero.mp hlam0_eq).resolve_left
          (div_pos (Real.sqrt_pos.mpr hcard_pos) hσ_pos₀).ne'
      refine ⟨fun _ ↦ 0, fun _ ↦ by simp [lInfNorm_def], fun i ↦ ?_⟩
      have hgi : gradLocal i xTildeStar = 0 := by
        ext c
        simpa using le_antisymm (((abs_apply_le_lInfNorm _ c).trans
          (lInfNorm_le_maxLInfNorm _ i)).trans_eq hmax0) (abs_nonneg _)
      simp [hgi, ← hlam0]
    · have hcoord : ∀ c : Fin p, ∃ sc : EuclideanSpace ℝ (OrientedEdge H),
          (∀ e, |sc e| ≤ 1) ∧
          ∀ i : {v : V // v ∈ R},
            gradLocal i xTildeStar c + lam * (A.toEuclideanLin sc i) = 0 := fun c ↦ by
        let vc : EuclideanSpace ℝ {v : V // v ∈ R} :=
          WithLp.toLp 2 fun i ↦ gradLocal i xTildeStar c
        have hvc_sum : (∑ i : {v : V // v ∈ R}, (-vc) i) = 0 := by
          have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z c) hsum_grad
          simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at hc0
          simp only [vc, PiLp.neg_apply, Finset.sum_neg_distrib, neg_eq_zero]
          exact hc0
        obtain ⟨s', hs'_eq, hs'_norm⟩ :=
          exists_minNorm_sol_of_mem_range A hrank_pos (hmem_range (-vc) hvc_sum)
        let sc : EuclideanSpace ℝ (OrientedEdge H) := lam⁻¹ • s'
        refine ⟨sc, fun e ↦ ?_, fun i ↦ ?_⟩
        · have hvc_norm : ‖vc‖ ≤ Real.sqrt (Fintype.card {v : V // v ∈ R} : ℝ) *
              maxLInfNorm (fun j ↦ gradLocal j xTildeStar) := by
            have hsq : ‖vc‖ ^ 2 ≤ (Real.sqrt (Fintype.card {v : V // v ∈ R} : ℝ) *
                maxLInfNorm (fun j ↦ gradLocal j xTildeStar)) ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
              calc ∑ i : {v : V // v ∈ R}, ‖vc i‖ ^ 2
                  ≤ ∑ _i : {v : V // v ∈ R},
                      (maxLInfNorm (fun j ↦ gradLocal j xTildeStar)) ^ 2 :=
                    Finset.sum_le_sum fun i _ ↦ by
                      rw [Real.norm_eq_abs]
                      exact pow_le_pow_left₀ (abs_nonneg _)
                        ((abs_apply_le_lInfNorm (gradLocal i xTildeStar) c).trans
                          (lInfNorm_le_maxLInfNorm (fun j ↦ gradLocal j xTildeStar) i)) 2
                _ = (Fintype.card {v : V // v ∈ R} : ℝ) *
                      (maxLInfNorm (fun j ↦ gradLocal j xTildeStar)) ^ 2 := by simp
            have hrhs : 0 ≤ Real.sqrt (Fintype.card {v : V // v ∈ R} : ℝ) *
                maxLInfNorm (fun j ↦ gradLocal j xTildeStar) :=
              mul_nonneg (Real.sqrt_nonneg _) (maxLInfNorm_nonneg _)
            nlinarith [norm_nonneg vc, hsq]
          have hse : |sc e| ≤ lam⁻¹ * ‖s'‖ := by
            rw [show sc e = lam⁻¹ * s' e by rfl, abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le s' e) (by positivity)
          have hs'_bound : ‖s'‖ ≤ weightedLambda0 H w (fun j ↦ gradLocal j xTildeStar) := by
            rw [norm_neg] at hs'_norm
            have hle : ‖s'‖ ≤ Real.sqrt (Fintype.card {v : V // v ∈ R} : ℝ) /
                minPosSingularValue A * maxLInfNorm (fun j ↦ gradLocal j xTildeStar) := by
              calc ‖s'‖ ≤ (1 / minPosSingularValue A) * ‖vc‖ := hs'_norm
                _ ≤ (1 / minPosSingularValue A) * (Real.sqrt (Fintype.card {v : V // v ∈ R} : ℝ) *
                      maxLInfNorm (fun j ↦ gradLocal j xTildeStar)) :=
                    mul_le_mul_of_nonneg_left hvc_norm (one_div_nonneg.mpr hσ_pos.le)
                _ = Real.sqrt (Fintype.card {v : V // v ∈ R} : ℝ) / minPosSingularValue A *
                      maxLInfNorm (fun j ↦ gradLocal j xTildeStar) := by ring
            rw [weightedLambda0_def]
            convert hle
          calc |sc e| ≤ lam⁻¹ * ‖s'‖ := hse
            _ ≤ lam⁻¹ * weightedLambda0 H w (fun j ↦ gradLocal j xTildeStar) :=
                mul_le_mul_of_nonneg_left hs'_bound (by positivity)
            _ ≤ lam⁻¹ * lam := mul_le_mul_of_nonneg_left hlam (by positivity)
            _ = 1 := inv_mul_cancel₀ hlam_pos.ne'
        · have hAi : A.toEuclideanLin sc i = lam⁻¹ * (-vc i) := by
            simp only [sc, map_smul, hs'_eq, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
          rw [hAi]; change vc i + lam * (lam⁻¹ * (-vc i)) = 0
          field_simp [hlam_pos.ne']; ring
      choose sc hsc_le hsc_eq using hcoord
      refine ⟨fun e ↦ WithLp.toLp 2 fun c ↦ sc c e,
        fun e ↦ (lInfNorm_le_iff zero_le_one).mpr fun c ↦ hsc_le c e, fun i ↦ ?_⟩
      ext c
      have hcomp :
          (lam • ∑ e : OrientedEdge H,
              (if i = e.1.1 then w e • WithLp.toLp 2 (fun c' ↦ sc c' e)
               else if i = e.1.2 then -(w e • WithLp.toLp 2 (fun c' ↦ sc c' e)) else 0)) c =
            lam * (A.toEuclideanLin (sc c) i) := by
        have hlin : A.toEuclideanLin (sc c) i =
            ∑ e : OrientedEdge H,
              if i = e.1.1 then w e * (sc c) e else if i = e.1.2 then -(w e * (sc c) e) else 0 := by
          convert weightedIncidenceMatrix_toEuclideanLin_apply H w (sc c) i
        rw [hlin, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
        congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp
      simp only [PiLp.add_apply, PiLp.zero_apply, hcomp]
      exact hsc_eq c i
  obtain ⟨s, hs_le, hs_opt⟩ := hexists_s
  have hlocal_lb : ∀ i : {v : V // v ∈ R},
      localObj F (D i) f₀ xTildeStar + ⟪gradLocal i xTildeStar, xStar i - xTildeStar⟫ +
        u i / 2 * ‖xStar i - xTildeStar‖ ^ 2 ≤ localObj F (D i) f₀ (xStar i) := fun i ↦
    ((strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hgrad i x))).mp (hconv i))
      xTildeStar (Set.mem_univ _) (xStar i) (Set.mem_univ _)
  have hpen_lb :
      lam * ∑ e : OrientedEdge H, w e * ⟪s e, xStar e.1.1 - xStar e.1.2⟫ ≤
        lam * ∑ e : OrientedEdge H, w e * l1Norm (xStar e.1.1 - xStar e.1.2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
      ((inner_le_lInfNorm_mul_l1Norm _ _).trans
        ((mul_le_mul_of_nonneg_right (hs_le e) (l1Norm_nonneg _)).trans_eq (one_mul _)))
      (hw e).le) hlam_nonneg
  have hcancel :
      (∑ i : {v : V // v ∈ R}, ⟪gradLocal i xTildeStar, xStar i - xTildeStar⟫) +
        lam * ∑ e : OrientedEdge H, w e * ⟪s e, xStar e.1.1 - xStar e.1.2⟫ = 0 := by
    simp_rw [show ∀ e : OrientedEdge H, xStar e.1.1 - xStar e.1.2 =
        (xStar - stackModel {v : V // v ∈ R} xTildeStar) e.1.1 -
          (xStar - stackModel {v : V // v ∈ R} xTildeStar) e.1.2 from fun e ↦ by
      simp [stackModel_apply]]
    rw [← inner_edgeSum_eq H w lam s (xStar - stackModel {v : V // v ∈ R} xTildeStar),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show (xStar - stackModel {v : V // v ∈ R} xTildeStar) i = xStar i - xTildeStar by
      simp [stackModel_apply], ← inner_add_left]
    rw [show gradLocal i xTildeStar + _ = (0 : EuclideanSpace ℝ (Fin p)) by convert hs_opt i,
      inner_zero_left]
  have hsum_lb := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hlocal_lb i
  simp only [Finset.sum_add_distrib] at hsum_lb
  have hmin_le :
      (∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ (xStar i)) +
        lam * ∑ e : OrientedEdge H, w e * l1Norm (xStar e.1.1 - xStar e.1.2) ≤
      ∑ i : {v : V // v ∈ R}, localObj F (D i) f₀ xTildeStar := by
    simpa [stackModel_apply] using hx (Set.mem_univ (stackModel {v : V // v ∈ R} xTildeStar))
  have hquad_zero : (∑ i : {v : V // v ∈ R}, u i / 2 * ‖xStar i - xTildeStar‖ ^ 2) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ by positivity [hu i])
  ext i c
  have hi0 : u i / 2 * ‖xStar i - xTildeStar‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity [hu j]).mp hquad_zero i
      (Finset.mem_univ i)
  have hxi : xStar i = xTildeStar := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left (by linarith [hu i]))))
  simp [hxi, stackModel_apply]

/-- **Theorem 1**: Over a connected static regular subgraph with at least two regular agents,
under Assumption 3, if `lam ≥ staticLambda0 G R (fun i ↦ gradLocal i xTildeStar)`, then
`xStar = stackModel {v : V // v ∈ R} xTildeStar`. -/
theorem theorem1_static_consensus
    {V Ξ : Type*} [LinearOrder V] [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (hconn : (G.induce (R : Set V)).Connected) (hcard : 2 ≤ Fintype.card {v : V // v ∈ R})
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : {v : V // v ∈ R} → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hgrad : ∀ i x, HasFDerivAt (localObj F (D i) f₀) (innerSL ℝ (gradLocal i x)) x)
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hxTilde : IsMinOn (globalObj R F D f₀) Set.univ xTildeStar)
    {lam : ℝ} (hlam : staticLambda0 G R (fun i ↦ gradLocal i xTildeStar) ≤ lam)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hx : IsMinOn (staticPenalizedObj G R F D f₀ lam) Set.univ xStar) :
    xStar = stackModel {v : V // v ∈ R} xTildeStar := by
  rw [staticLambda0_def] at hlam
  have hx' : IsMinOn
      (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
        (∑ i, localObj F (D i) f₀ (x i)) +
          lam * ∑ e : OrientedEdge (G.induce (R : Set V)), (1 : ℝ) * l1Norm (x e.1.1 - x e.1.2))
      Set.univ xStar := fun x hxm ↦ by
    change (∑ i, localObj F (D i) f₀ (xStar i)) +
        lam * ∑ e : OrientedEdge (G.induce (R : Set V)),
          (1 : ℝ) * l1Norm (xStar e.1.1 - xStar e.1.2) ≤
      (∑ i, localObj F (D i) f₀ (x i)) +
        lam * ∑ e : OrientedEdge (G.induce (R : Set V)),
          (1 : ℝ) * l1Norm (x e.1.1 - x e.1.2)
    simp only [one_mul, ← staticPenalizedObj_eq_orientedSum]
    exact hx hxm
  exact weighted_consensus_theorem R (G.induce (R : Set V)) hconn hcard (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) hu hconv hgrad hxTilde hlam hx'

/-- Single-agent edge case of Theorem 1: when there is exactly one regular agent, the static TV
penalty vanishes identically and `xStar = stackModel _ xTildeStar` holds for every `lam : ℝ`. -/
theorem static_consensus_of_card_eq_one
    {V Ξ : Type*} [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (hcard : Fintype.card {v : V // v ∈ R} = 1)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : {v : V // v ∈ R} → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hxTilde : IsMinOn (globalObj R F D f₀) Set.univ xTildeStar)
    (lam : ℝ)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hx : IsMinOn (staticPenalizedObj G R F D f₀ lam) Set.univ xStar) :
    xStar = stackModel {v : V // v ∈ R} xTildeStar := by
  have hsub : Subsingleton {v : V // v ∈ R} := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {v : V // v ∈ R})
  have hobj_eq : ∀ x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p),
      staticPenalizedObj G R F D f₀ lam x = globalObj R F D f₀ (x i₀) := fun x ↦ by
    rw [staticPenalizedObj_def, globalObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hempty : regNeighbors G R i = ∅ := by
      ext j; simp only [mem_regNeighbors, Finset.notMem_empty, iff_false]
      intro hadj; exact G.ne_of_adj hadj (congrArg Subtype.val (Subsingleton.elim i j))
    rw [hempty, Subsingleton.elim i i₀, Finset.sum_empty, mul_zero, add_zero]
  have hmin_i₀ : IsMinOn (globalObj R F D f₀) Set.univ (xStar i₀) := fun y _ ↦ by
    have hle : staticPenalizedObj G R F D f₀ lam xStar ≤
        staticPenalizedObj G R F D f₀ lam (stackModel {v : V // v ∈ R} y) :=
      hx (Set.mem_univ (stackModel {v : V // v ∈ R} y))
    rw [hobj_eq xStar, hobj_eq (stackModel {v : V // v ∈ R} y), stackModel_apply] at hle
    exact hle
  obtain ⟨z, _, hz_uniq⟩ := existsUnique_isMinOn_globalObj R ⟨i₀.1, i₀.2⟩ F D f₀ hu hconv
  have heq_i₀ : xStar i₀ = xTildeStar :=
    (hz_uniq (xStar i₀) hmin_i₀).trans (hz_uniq xTildeStar hxTilde).symm
  ext i c; rw [Subsingleton.elim i i₀, heq_i₀, stackModel_apply]

/-- **Theorem 4** (deterministic average weights): Over a connected average graph `avgGraph a`
with at least two regular agents, under Assumption 3, if
`lam ≥ weightedLambda0 (avgGraph a) (fun e ↦ a e.1.1 e.1.2) (fun i ↦ gradLocal i xTildeStar)`,
then `xStar = stackModel {v : V // v ∈ R} xTildeStar`. -/
theorem theorem4_timeVarying_consensus
    {V Ξ : Type*} [LinearOrder V] [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    [DecidableRel (avgGraph a).Adj]
    (hconn : (avgGraph a).Connected) (hcard : 2 ≤ Fintype.card {v : V // v ∈ R})
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : {v : V // v ∈ R} → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hgrad : ∀ i x, HasFDerivAt (localObj F (D i) f₀) (innerSL ℝ (gradLocal i x)) x)
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hxTilde : IsMinOn (globalObj R F D f₀) Set.univ xTildeStar)
    {lam : ℝ}
    (hlam : weightedLambda0 (avgGraph a) (fun e ↦ a e.1.1 e.1.2)
      (fun i ↦ gradLocal i xTildeStar) ≤ lam)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hx : IsMinOn (weightedPenalizedObj R a F D f₀ lam) Set.univ xStar) :
    xStar = stackModel {v : V // v ∈ R} xTildeStar := by
  have hx' : IsMinOn
      (fun x : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p) ↦
        (∑ i, localObj F (D i) f₀ (x i)) +
          lam * ∑ e : OrientedEdge (avgGraph a), a e.1.1 e.1.2 * l1Norm (x e.1.1 - x e.1.2))
      Set.univ xStar := fun x hxm ↦ by
    change (∑ i, localObj F (D i) f₀ (xStar i)) +
        lam * ∑ e : OrientedEdge (avgGraph a),
          a e.1.1 e.1.2 * l1Norm (xStar e.1.1 - xStar e.1.2) ≤
      (∑ i, localObj F (D i) f₀ (x i)) +
        lam * ∑ e : OrientedEdge (avgGraph a),
          a e.1.1 e.1.2 * l1Norm (x e.1.1 - x e.1.2)
    rw [← weightedPenalizedObj_def, ← weightedPenalizedObj_def]
    exact hx hxm
  exact weighted_consensus_theorem R (avgGraph a) hconn hcard (fun e ↦ a e.1.1 e.1.2)
    (fun e ↦ (avgGraph_adj.mp e.2.2).2.1) hu hconv hgrad hxTilde hlam hx'

private lemma tendsto_finset_sum_aux {ι β : Type*} {l : Filter β} (s : Finset ι)
    {f : ι → β → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun b ↦ ∑ i ∈ s, f i b) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under `IsEmpiricalGraphLimit`, almost surely the empirical edge frequency `empEdgeFreq`
converges for every vertex pair `(i, j)` to `μG'.real {ω' | (Gbar ω').Adj i j}`. -/
theorem ae_tendsto_empEdgeFreq_of_isEmpiricalGraphLimit
    {V ΩG ΩG' : Type*} [Finite V] [MeasurableSpace ΩG] [MeasurableSpace ΩG']
    (μG : Measure ΩG) (μG' : Measure ΩG') [IsFiniteMeasure μG']
    (Gseq : ℕ → ΩG → SimpleGraph V) [∀ k ω, DecidableRel (Gseq k ω).Adj]
    (Gbar : ΩG' → SimpleGraph V)
    (hmeas : ∀ H : SimpleGraph V, MeasurableSet {ω' | Gbar ω' = H})
    (hlim : IsEmpiricalGraphLimit μG μG' Gseq Gbar) :
    ∀ᵐ ω ∂μG, ∀ i j : V,
      Filter.Tendsto (empEdgeFreq (fun k ↦ Gseq k ω) i j) Filter.atTop
        (nhds (μG'.real {ω' | (Gbar ω').Adj i j})) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isEmpiricalGraphLimit_def] at hlim
  filter_upwards [hlim] with ω hω i j
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun H : SimpleGraph V ↦ H.Adj i j
  have hfreq : ∀ K : ℕ, empEdgeFreq (fun k ↦ Gseq k ω) i j K =
      ∑ H ∈ S, (∑ k ∈ Finset.range (K + 1),
        @ite ℝ (Gseq k ω = H) (Classical.propDecidable _) 1 0) / ((K : ℝ) + 1) := fun K ↦ by
    rw [empEdgeFreq_def, ← Finset.sum_div, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hadj : (Gseq k ω).Adj i j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h, Finset.sum_eq_single (Gseq k ω)]
      · simp
      · intro H _ hne; simp [Ne.symm hne]
      · intro hnot
        have hmem : Gseq k ω ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        exact absurd hmem hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
      refine (Finset.sum_eq_zero fun H hH ↦ ?_).symm
      simp [show Gseq k ω ≠ H from fun heq ↦ hadj (heq ▸ (Finset.mem_filter.mp hH).2)]
  have hmeasure : μG'.real {ω' | (Gbar ω').Adj i j} = ∑ H ∈ S, μG'.real {ω' | Gbar ω' = H} := by
    rw [show {ω' | (Gbar ω').Adj i j} = ⋃ H ∈ S, {ω' | Gbar ω' = H} by ext ω'; simp [S]]
    exact measureReal_biUnion_finset
      (fun H₁ _ H₂ _ hne ↦ Set.disjoint_left.mpr fun ω' h1 h2 ↦ hne (h1.symm.trans h2))
      (fun H _ ↦ hmeas H)
  rw [show empEdgeFreq (fun k ↦ Gseq k ω) i j =
      fun K ↦ ∑ H ∈ S, (∑ k ∈ Finset.range (K + 1),
        @ite ℝ (Gseq k ω = H) (Classical.propDecidable _) 1 0) / ((K : ℝ) + 1) from funext hfreq,
    hmeasure]
  exact tendsto_finset_sum_aux S fun H _ ↦ hω H

/-- Under `IsEmpiricalGraphLimit`, almost surely `liminfEdgeFreq` equals the limiting edge
appearance probability `μG'.real {ω' | (Gbar ω').Adj i j}` for every vertex pair `(i, j)`. -/
theorem ae_liminfEdgeFreq_eq_of_isEmpiricalGraphLimit
    {V ΩG ΩG' : Type*} [Finite V] [MeasurableSpace ΩG] [MeasurableSpace ΩG']
    (μG : Measure ΩG) (μG' : Measure ΩG') [IsFiniteMeasure μG']
    (Gseq : ℕ → ΩG → SimpleGraph V) [∀ k ω, DecidableRel (Gseq k ω).Adj]
    (Gbar : ΩG' → SimpleGraph V)
    (hmeas : ∀ H : SimpleGraph V, MeasurableSet {ω' | Gbar ω' = H})
    (hlim : IsEmpiricalGraphLimit μG μG' Gseq Gbar) :
    ∀ᵐ ω ∂μG, ∀ i j : V,
      liminfEdgeFreq (fun k ↦ Gseq k ω) i j = μG'.real {ω' | (Gbar ω').Adj i j} := by
  filter_upwards [ae_tendsto_empEdgeFreq_of_isEmpiricalGraphLimit μG μG' Gseq Gbar hmeas hlim]
    with ω hω i j
  rw [liminfEdgeFreq_def]; exact (hω i j).liminf_eq

/-- **Theorem 4** (almost sure over random graph sequence `Gseq`): under `IsEmpiricalGraphLimit`
(Assumption 2) and Assumption 3, almost surely every regular edge's `liminfEdgeFreq` equals `a i j`
and `xStar = stackModel _ xTildeStar`. -/
theorem theorem4_timeVarying_consensus_ae
    {V Ξ ΩG ΩG' : Type*} [Finite V] [LinearOrder V]
    [MeasurableSpace Ξ] [MeasurableSpace ΩG] [MeasurableSpace ΩG'] {p : ℕ}
    (R : Finset V) (μG : Measure ΩG) (μG' : Measure ΩG') [IsFiniteMeasure μG']
    (Gseq : ℕ → ΩG → SimpleGraph V) [∀ k ω, DecidableRel (Gseq k ω).Adj]
    (Gbar : ΩG' → SimpleGraph V) [∀ ω', DecidableRel (Gbar ω').Adj]
    (hmeas : ∀ H : SimpleGraph V, MeasurableSet {ω' | Gbar ω' = H})
    (hlim : IsEmpiricalGraphLimit μG μG' Gseq Gbar)
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ) [DecidableRel (avgGraph a).Adj]
    (ha : ∀ i j : {v : V // v ∈ R},
      a i j = ∫ ω', (if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) ∂μG')
    (hconn : (avgGraph a).Connected) (hcard : 2 ≤ Fintype.card {v : V // v ∈ R})
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : {v : V // v ∈ R} → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hgrad : ∀ i x, HasFDerivAt (localObj F (D i) f₀) (innerSL ℝ (gradLocal i x)) x)
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hxTilde : IsMinOn (globalObj R F D f₀) Set.univ xTildeStar)
    {lam : ℝ}
    (hlam : weightedLambda0 (avgGraph a) (fun e ↦ a e.1.1 e.1.2)
      (fun i ↦ gradLocal i xTildeStar) ≤ lam)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hx : IsMinOn (weightedPenalizedObj R a F D f₀ lam) Set.univ xStar) :
    ∀ᵐ ω ∂μG,
      (∀ i j : {v : V // v ∈ R}, liminfEdgeFreq (fun k ↦ Gseq k ω) i.1 j.1 = a i j) ∧
      xStar = stackModel {v : V // v ∈ R} xTildeStar := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcons := theorem4_timeVarying_consensus R a hconn hcard hu hconv hgrad hxTilde hlam hx
  have ha_real : ∀ i j : {v : V // v ∈ R}, a i j = μG'.real {ω' | (Gbar ω').Adj i.1 j.1} := by
    intro i j; rw [ha i j]
    have hmeas_ij : MeasurableSet {ω' | (Gbar ω').Adj i.1 j.1} := by
      let S : Finset (SimpleGraph V) := Finset.univ.filter fun H : SimpleGraph V ↦ H.Adj i.1 j.1
      rw [show {ω' | (Gbar ω').Adj i.1 j.1} = ⋃ H ∈ S, {ω' | Gbar ω' = H} by ext ω'; simp [S]]
      exact Finset.measurableSet_biUnion S fun H _ ↦ hmeas H
    rw [show (fun ω' ↦ if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) =
        Set.indicator {ω' | (Gbar ω').Adj i.1 j.1} (1 : ΩG' → ℝ) by
      ext ω'; simp [Set.indicator], integral_indicator_one hmeas_ij]
  filter_upwards [ae_liminfEdgeFreq_eq_of_isEmpiricalGraphLimit μG μG' Gseq Gbar hmeas hlim]
    with ω hω
  exact ⟨fun i j ↦ (hω i.1 j.1).trans (ha_real i j).symm, hcons⟩

end ConsensusTheorems

end Papers.arxiv_2005_06276

end
