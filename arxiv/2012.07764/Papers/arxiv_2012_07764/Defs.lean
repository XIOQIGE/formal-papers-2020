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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-!
# Iterative Graph Normalization: Core Definitions

Core definitions and API lemmas for Laurent Guigues, *Concerning Iterative Graph Normalization
and Maximum Weight Independent Sets* (`arXiv:2012.07764v1`).

## Main declarations
* `Papers.arxiv_2012_07764.supp`: support $\{i \mid 0 < x_i\}$ of a weight vector.
* `Papers.arxiv_2012_07764.indVec`: $\{0,1\}$-valued indicator vector of a vertex subset.
* `Papers.arxiv_2012_07764.IsNormalizable`: nonnegativity and strict positivity of $(A + I) x$.
* `Papers.arxiv_2012_07764.graphNorm`: unactivated graph normalization $\mathcal{N}_G(x)$.
* `Papers.arxiv_2012_07764.subsetDensity`: density $\mathrm{dens}_G(S)$ of a vertex subset.
* `Papers.arxiv_2012_07764.IsActivationFun`: activation function class $h : [0,1] \to [0,1]$.
* `Papers.arxiv_2012_07764.actGraphNorm`: activated graph normalization $\mathcal{N}_{G,h}(x)$.
* `Papers.arxiv_2012_07764.conjConvergence`, `conjConvergenceToMIS`, `conjQL1`: open
  conjectures stated in the paper.

## Source correspondence
* `supp`, `indVec`, `hadamardMul`, `hadamardDiv`: `IterativeGraphNormalization.tex` §2.
* `mwisValue`, `IsBLPFeasible`, `IsBQPFeasible`: `IterativeGraphNormalization.tex` §2 (BLP/BQP).
* `graphNorm`, `IsNormalizable`, `subsetDensity`: `IterativeGraphNormalization.tex` §2,
  `\ref{def_density}`.
* `IsActivationFun`, `powerActivation`, `sigmoidActivation`, `actGraphNorm`, `actGraphNormIter`:
  `IterativeGraphNormalization.tex` §2, `\ref{def_act_fun}`.
* `conjConvergence`, `conjConvergenceToMIS`, `conjQL1`: `IterativeGraphNormalization.tex`
  `\ref{conj_convergence}`, `\ref{conj_convergence_to_MIS}`, `\ref{conj_QL1}`.

## Formalization Notes
* None in core definitions (see `README.md#formalization-notes` for downstream theorem/proof
  discrepancies).
-/

namespace Papers.arxiv_2012_07764

public section

open SimpleGraph Matrix

section Vectors

variable {V : Type*}

/-- Support of a real weight vector: the set of vertices with strictly positive weight. -/
def supp (x : V → ℝ) : Set V := {i : V | 0 < x i}

theorem supp_def (x : V → ℝ) : supp x = {i : V | 0 < x i} := by
  unfold supp; rfl

@[simp]
theorem mem_supp_iff (x : V → ℝ) (i : V) : i ∈ supp x ↔ 0 < x i := Iff.rfl

/-- Indicator vector of a subset `S : Set V` taking values in `{0, 1}`. -/
noncomputable def indVec (S : Set V) : V → ℝ :=
  fun i ↦ by classical exact if i ∈ S then 1 else 0

theorem indVec_def (S : Set V) :
    indVec S = fun i ↦ by classical exact if i ∈ S then 1 else 0 := by
  unfold indVec; rfl

@[simp]
theorem indVec_apply_mem {S : Set V} {i : V} (hi : i ∈ S) : indVec S i = 1 := by
  classical
  unfold indVec
  simp [hi]

@[simp]
theorem indVec_apply_notMem {S : Set V} {i : V} (hi : i ∉ S) : indVec S i = 0 := by
  classical
  unfold indVec
  simp [hi]

theorem indVec_nonneg (S : Set V) (i : V) : 0 ≤ indVec S i := by
  classical
  unfold indVec
  split_ifs <;> norm_num

theorem indVec_zero_or_one (S : Set V) (i : V) : indVec S i = 0 ∨ indVec S i = 1 := by
  classical
  unfold indVec
  split_ifs <;> simp

@[simp]
theorem supp_indVec (S : Set V) : supp (indVec S) = S := by
  ext i
  classical
  unfold supp indVec
  simp only [Set.mem_ofPred_eq]
  split_ifs with h <;> simp [h]

/-- Elementwise (Hadamard) product of two vectors. -/
def hadamardMul (x y : V → ℝ) : V → ℝ := fun i ↦ x i * y i

theorem hadamardMul_def (x y : V → ℝ) : hadamardMul x y = fun i ↦ x i * y i := by
  unfold hadamardMul; rfl

@[simp]
theorem hadamardMul_apply (x y : V → ℝ) (i : V) : hadamardMul x y i = x i * y i := by
  unfold hadamardMul; rfl

/-- Elementwise (Hadamard) division of two vectors. -/
noncomputable def hadamardDiv (x y : V → ℝ) : V → ℝ := fun i ↦ x i / y i

theorem hadamardDiv_def (x y : V → ℝ) : hadamardDiv x y = fun i ↦ x i / y i := by
  unfold hadamardDiv; rfl

@[simp]
theorem hadamardDiv_apply (x y : V → ℝ) (i : V) : hadamardDiv x y i = x i / y i := by
  unfold hadamardDiv; rfl

/-- Predicate asserting a vector is `{0, 1}`-valued. -/
def IsBinaryVec (x : V → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1

theorem isBinaryVec_iff (x : V → ℝ) : IsBinaryVec x ↔ ∀ i, x i = 0 ∨ x i = 1 := Iff.rfl

@[simp]
theorem isBinaryVec_indVec (S : Set V) : IsBinaryVec (indVec S) :=
  fun i ↦ indVec_zero_or_one S i

theorem indVec_supp_eq_of_isBinaryVec {x : V → ℝ} (hx : IsBinaryVec x) :
    indVec (supp x) = x := by
  ext i
  rcases hx i with h0 | h1
  · rw [h0]
    exact indVec_apply_notMem (by simp [h0])
  · rw [h1]
    exact indVec_apply_mem (by simp [h1])

end Vectors

section GraphNormDefs

variable {V : Type*}

/-- Shifted adjacency matrix `B = A + I` of a simple graph. -/
noncomputable def shiftedAdjMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  G.adjMatrix ℝ + 1

theorem shiftedAdjMatrix_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    shiftedAdjMatrix G = G.adjMatrix ℝ + 1 := by
  unfold shiftedAdjMatrix; rfl

@[simp]
theorem shiftedAdjMatrix_mulVec_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    (shiftedAdjMatrix G *ᵥ x) i = x i + ∑ j ∈ G.neighborFinset i, x j := by
  simp only [shiftedAdjMatrix, add_mulVec, one_mulVec, Pi.add_apply,
    SimpleGraph.adjMatrix_mulVec_apply]
  ring

theorem shiftedAdjMatrix_isSymm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (shiftedAdjMatrix G).IsSymm := by
  ext i j
  simp [shiftedAdjMatrix, Matrix.one_apply, G.adj_comm, eq_comm]

/-- A weighted graph `(G, x)` is normalizable if `x ≥ 0` and `(A + I) x > 0` componentwise. -/
def IsNormalizable (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i, 0 < x i ∨ ∃ j, G.Adj i j ∧ 0 < x j

theorem isNormalizable_def (G : SimpleGraph V) (x : V → ℝ) :
    IsNormalizable G x ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, 0 < x i ∨ ∃ j, G.Adj i j ∧ 0 < x j :=
  Iff.rfl

theorem isNormalizable_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    IsNormalizable G x ↔
      (∀ i, 0 ≤ x i) ∧ ∀ i, 0 < x i + ∑ j ∈ G.neighborFinset i, x j := by
  unfold IsNormalizable
  refine and_congr_right fun hnn ↦ forall_congr' fun i ↦ ?_
  have hsum_nn : 0 ≤ ∑ j ∈ G.neighborFinset i, x j :=
    Finset.sum_nonneg fun j _ ↦ hnn j
  constructor
  · rintro (hxi | ⟨j, hij, hxj⟩)
    · linarith
    · have hj : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr hij
      have hle : x j ≤ ∑ k ∈ G.neighborFinset i, x k :=
        Finset.single_le_sum (fun k _ ↦ hnn k) hj
      linarith [hnn i]
  · intro hpos
    by_cases hxi : 0 < x i
    · exact Or.inl hxi
    · right
      have hxi0 : x i = 0 := le_antisymm (not_lt.mp hxi) (hnn i)
      have hsum_pos : 0 < ∑ j ∈ G.neighborFinset i, x j := by linarith
      by_contra! hle
      have hsum_le : ∑ j ∈ G.neighborFinset i, x j ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ hle j ((G.mem_neighborFinset i j).mp hj)
      linarith

theorem isNormalizable_iff_mulVec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    IsNormalizable G x ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, 0 < (shiftedAdjMatrix G *ᵥ x) i := by
  rw [isNormalizable_iff]
  simp only [shiftedAdjMatrix_mulVec_apply]

/-- Graph normalization operator `𝒩_G(x) = x ⊘ (A + I) x`. -/
noncomputable def graphNorm [Fintype V] (G : SimpleGraph V) (x : V → ℝ) : V → ℝ :=
  fun i ↦ by classical exact x i / (x i + ∑ j ∈ G.neighborFinset i, x j)

theorem graphNorm_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    graphNorm G x = fun i ↦ x i / (x i + ∑ j ∈ G.neighborFinset i, x j) := by
  funext i
  unfold graphNorm
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [SimpleGraph.mem_neighborFinset]

@[simp]
theorem graphNorm_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    graphNorm G x i = x i / (x i + ∑ j ∈ G.neighborFinset i, x j) := by
  rw [graphNorm_def]

theorem graphNorm_eq_hadamardDiv [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    graphNorm G x = hadamardDiv x (shiftedAdjMatrix G *ᵥ x) := by
  ext i
  simp [graphNorm_apply]

/-- Density `dens_G(S)` of a subset `S` in `G` over vertices outside `S`:
`\min_{i ∉ S} |N(i) ∩ S|` (and `0` when `S = univ`). -/
noncomputable def subsetDensity (G : SimpleGraph V) (S : Set V) : ℕ :=
  sInf {k : ℕ | ∃ i ∉ S, k = (G.neighborSet i ∩ S).ncard}

theorem subsetDensity_def (G : SimpleGraph V) (S : Set V) :
    subsetDensity G S = sInf {k : ℕ | ∃ i ∉ S, k = (G.neighborSet i ∩ S).ncard} := by
  unfold subsetDensity; rfl

theorem subsetDensity_le_ncard (G : SimpleGraph V) {S : Set V} {i : V} (hi : i ∉ S) :
    subsetDensity G S ≤ (G.neighborSet i ∩ S).ncard := by
  unfold subsetDensity
  exact Nat.sInf_le ⟨i, hi, rfl⟩

theorem exists_eq_subsetDensity (G : SimpleGraph V) {S : Set V} (h : (Sᶜ).Nonempty) :
    ∃ i ∉ S, (G.neighborSet i ∩ S).ncard = subsetDensity G S := by
  obtain ⟨i₀, hi₀⟩ := h
  have hne : {k : ℕ | ∃ i ∉ S, k = (G.neighborSet i ∩ S).ncard}.Nonempty :=
    ⟨(G.neighborSet i₀ ∩ S).ncard, i₀, hi₀, rfl⟩
  obtain ⟨i, hi, heq⟩ := Nat.sInf_mem hne
  exact ⟨i, hi, heq.symm⟩

theorem subsetDensity_eq_zero_of_eq_univ (G : SimpleGraph V) :
    subsetDensity G Set.univ = 0 := by
  unfold subsetDensity
  simp

theorem subsetDensity_eq_inf' [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set V} [DecidablePred (· ∈ S)] (h : (Finset.univ.filter (· ∉ S)).Nonempty) :
    subsetDensity G S =
      (Finset.univ.filter (· ∉ S)).inf' h fun i ↦
        (G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card := by
  have hcard : ∀ i : V, (G.neighborSet i ∩ S).ncard =
      (G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card := by
    intro i
    rw [← Set.ncard_coe_finset]
    congr 1
    ext j
    simp
  have hne : (Sᶜ).Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  apply le_antisymm
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' h
      (fun i ↦ (G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card)
    rw [heq, ← hcard i]
    exact subsetDensity_le_ncard G (Finset.mem_filter.mp hi).2
  · obtain ⟨i, hi, heq⟩ := exists_eq_subsetDensity G hne
    rw [← heq, hcard i]
    exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

theorem le_card_inter_of_subsetDensity [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Set V} [DecidablePred (· ∈ S)] {i : V} (hi : i ∉ S) :
    subsetDensity G S ≤ (G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card := by
  have hcard : (G.neighborSet i ∩ S).ncard =
      (G.neighborFinset i ∩ Finset.univ.filter (· ∈ S)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext j
    simp
  rw [← hcard]
  exact subsetDensity_le_ncard G hi

/-- Activation function class on `[0, 1]`: `h(0) = 0`, `h(1) = 1`, `h([0,1]) ⊆ [0,1]`,
and either strictly convex on `[0, 1]` or S-shaped around `1/2`. -/
structure IsActivationFun (h : ℝ → ℝ) : Prop where
  mapsTo : Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1)
  map_zero : h 0 = 0
  map_one : h 1 = 1
  convex_or_sigmoid :
    StrictConvexOn ℝ (Set.Icc 0 1) h ∨
      (h (1 / 2) = 1 / 2 ∧
        StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) h ∧
        StrictConcaveOn ℝ (Set.Icc (1 / 2) 1) h)

/-- Power activation `p_{a,t}(x) = ((x + t)^a - t^a) / ((1 + t)^a - t^a)` for `a > 1, t ≥ 0`. -/
noncomputable def powerActivation (a t x : ℝ) : ℝ :=
  ((x + t) ^ a - t ^ a) / ((1 + t) ^ a - t ^ a)

theorem powerActivation_def (a t : ℝ) :
    powerActivation a t = fun x ↦ ((x + t) ^ a - t ^ a) / ((1 + t) ^ a - t ^ a) := by
  unfold powerActivation; rfl

@[simp]
theorem powerActivation_apply (a t x : ℝ) :
    powerActivation a t x = ((x + t) ^ a - t ^ a) / ((1 + t) ^ a - t ^ a) := by
  unfold powerActivation; rfl

/-- Standard logistic function `t_a(x) = 1 / (1 + exp (-a * x))`. -/
noncomputable def stdLogistic (a x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-a * x))

theorem stdLogistic_apply (a x : ℝ) :
    stdLogistic a x = 1 / (1 + Real.exp (-a * x)) := by
  unfold stdLogistic; rfl

/-- Rescaled sigmoid activation `s_a(x)` normalized so `s_a(0) = 0` and `s_a(1) = 1`. -/
noncomputable def sigmoidActivation (a x : ℝ) : ℝ :=
  (1 / 2) * ((stdLogistic a (x - 1 / 2) - 1 / 2) / (stdLogistic a (1 / 2) - 1 / 2)) + 1 / 2

theorem sigmoidActivation_apply (a x : ℝ) :
    sigmoidActivation a x =
      (1 / 2) * ((stdLogistic a (x - 1 / 2) - 1 / 2) /
        (stdLogistic a (1 / 2) - 1 / 2)) + 1 / 2 := by
  unfold sigmoidActivation; rfl

/-- Activated graph normalization `𝒩_{G,h}(x) = h ∘ 𝒩_G(x)` applied componentwise. -/
noncomputable def actGraphNorm [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (x : V → ℝ) : V → ℝ :=
  fun i ↦ h (graphNorm G x i)

theorem actGraphNorm_def [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (x : V → ℝ) :
    actGraphNorm G h x = fun i ↦ h (graphNorm G x i) := by
  unfold actGraphNorm; rfl

@[simp]
theorem actGraphNorm_apply [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (x : V → ℝ) (i : V) :
    actGraphNorm G h x i = h (graphNorm G x i) := by
  unfold actGraphNorm; rfl

/-- `k`-th iterate of activated graph normalization `𝒩_{G,h}^k(x)`. -/
noncomputable def actGraphNormIter [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (k : ℕ)
    (x : V → ℝ) : V → ℝ :=
  (actGraphNorm G h)^[k] x

theorem actGraphNormIter_def [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (k : ℕ) (x : V → ℝ) :
    actGraphNormIter G h k x = (actGraphNorm G h)^[k] x := by
  unfold actGraphNormIter; rfl

@[simp]
theorem actGraphNormIter_zero [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (x : V → ℝ) :
    actGraphNormIter G h 0 x = x := by
  unfold actGraphNormIter; rfl

@[simp]
theorem actGraphNormIter_succ [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (k : ℕ) (x : V → ℝ) :
    actGraphNormIter G h (k + 1) x = actGraphNorm G h (actGraphNormIter G h k x) := by
  unfold actGraphNormIter
  exact Function.iterate_succ_apply' (actGraphNorm G h) k x

/-- `k`-th iterate of unactivated graph normalization `𝒩_G^k(x)`. -/
noncomputable def graphNormIter [Fintype V] (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) : V → ℝ :=
  (graphNorm G)^[k] x

theorem graphNormIter_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) :
    graphNormIter G k x = (graphNorm G)^[k] x := by
  unfold graphNormIter; rfl

@[simp]
theorem graphNormIter_zero [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    graphNormIter G 0 x = x := by
  unfold graphNormIter; rfl

@[simp]
theorem graphNormIter_succ [Fintype V] (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) :
    graphNormIter G (k + 1) x = graphNorm G (graphNormIter G k x) := by
  unfold graphNormIter
  exact Function.iterate_succ_apply' (graphNorm G) k x

theorem actGraphNormIter_id [Fintype V] (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) :
    actGraphNormIter G id k x = graphNormIter G k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [actGraphNormIter_succ, graphNormIter_succ, ih, actGraphNorm_def]

end GraphNormDefs

section MWISAndConjectures

universe u

variable {V : Type*}

/-- Binary linear program feasibility for MWIS (with nonnegative vertex weights). -/
def IsBLPFeasible (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  IsBinaryVec x ∧ ∀ i j, G.Adj i j → x i + x j ≤ 1

theorem isBLPFeasible_iff (G : SimpleGraph V) (x : V → ℝ) :
    IsBLPFeasible G x ↔ IsBinaryVec x ∧ ∀ i j, G.Adj i j → x i + x j ≤ 1 := Iff.rfl

variable [Fintype V]

/-- Total weight of a subset `S : Set V` with respect to weight function `w : V → ℝ`. -/
noncomputable def setWeight (w : V → ℝ) (S : Set V) : ℝ :=
  by classical exact ∑ i ∈ Finset.univ.filter (· ∈ S), w i

theorem setWeight_def (w : V → ℝ) (S : Set V) :
    setWeight w S = by classical exact ∑ i ∈ Finset.univ.filter (· ∈ S), w i := by
  unfold setWeight; rfl

theorem setWeight_eq_dotProduct (w : V → ℝ) (S : Set V) :
    setWeight w S = w ⬝ᵥ indVec S := by
  classical
  unfold setWeight
  simp only [dotProduct, indVec_def, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

/-- Maximum weight of an independent set in `(G, w)`. -/
noncomputable def mwisValue (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  by
    classical
    exact Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset V ↦
      if G.IsIndepSet (S : Set V) then ∑ i ∈ S, w i else 0

theorem mwisValue_def (G : SimpleGraph V) (w : V → ℝ) :
    mwisValue G w =
      by
        classical
        exact Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset V ↦
          if G.IsIndepSet (S : Set V) then ∑ i ∈ S, w i else 0 := by
  unfold mwisValue; rfl

/-- Any independent set's total weight is at most `mwisValue G w`. -/
theorem le_mwisValue_of_isIndepSet {G : SimpleGraph V} {w : V → ℝ} {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) : ∑ i ∈ S, w i ≤ mwisValue G w := by
  classical
  rw [mwisValue_def]
  have hle := Finset.le_sup' (fun T : Finset V ↦
    if G.IsIndepSet (T : Set V) then ∑ i ∈ T, w i else 0) (Finset.mem_univ S)
  simpa [hS] using hle

/-- The MWIS value is attained by some finite independent set of `G`. -/
theorem exists_isIndepSet_eq_mwisValue (G : SimpleGraph V) (w : V → ℝ) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ mwisValue G w = ∑ i ∈ S, w i := by
  classical
  rw [mwisValue_def]
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ _⟩
    fun T : Finset V ↦ if G.IsIndepSet (T : Set V) then ∑ i ∈ T, w i else 0
  by_cases hi : G.IsIndepSet (S : Set V)
  · refine ⟨S, hi, ?_⟩
    simpa [hi] using hS
  · refine ⟨∅, by simp [SimpleGraph.isIndepSet_iff], ?_⟩
    have heq0 : (if G.IsIndepSet (S : Set V) then ∑ i ∈ S, w i else 0) = 0 := by simp [hi]
    rw [hS, heq0]
    simp

/-- Binary quadratic program feasibility for MWIS (`x ∈ {0,1}^V` and `x^T A x = 0`). -/
def IsBQPFeasible (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : Prop :=
  IsBinaryVec x ∧ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 0

theorem isBQPFeasible_iff (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    IsBQPFeasible G x ↔ IsBinaryVec x ∧ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 0 := Iff.rfl

/-- Open convergence conjecture: for every simple graph, normalizable vector, and
activation function, activated graph normalization converges. -/
def conjConvergence : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ),
    IsActivationFun h → ∀ x : V → ℝ, IsNormalizable G x →
      ∃ xStar : V → ℝ, Filter.Tendsto (fun k ↦ actGraphNormIter G h k x)
        Filter.atTop (nhds xStar)

theorem conjConvergence_iff :
    conjConvergence.{u} ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ),
        IsActivationFun h → ∀ x : V → ℝ, IsNormalizable G x →
          ∃ xStar : V → ℝ, Filter.Tendsto (fun k ↦ actGraphNormIter G h k x)
            Filter.atTop (nhds xStar) := Iff.rfl

/-- Open maximal independent set convergence conjecture: with pairwise distinct positive weights
and a suitable strictly convex or nonlinear activation, IGN converges to the indicator of a
maximal independent set. -/
def conjConvergenceToMIS : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ h : ℝ → ℝ, IsActivationFun h ∧
      ∀ w : V → ℝ, (∀ i, 0 < w i) → Function.Injective w →
        ∃ S : Set V, Maximal G.IsIndepSet S ∧
          Filter.Tendsto (fun k ↦ actGraphNormIter G h k w) Filter.atTop (nhds (indVec S))

theorem conjConvergenceToMIS_iff :
    conjConvergenceToMIS.{u} ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        ∃ h : ℝ → ℝ, IsActivationFun h ∧
          ∀ w : V → ℝ, (∀ i, 0 < w i) → Function.Injective w →
            ∃ S : Set V, Maximal G.IsIndepSet S ∧
              Filter.Tendsto (fun k ↦ actGraphNormIter G h k w)
                Filter.atTop (nhds (indVec S)) := Iff.rfl

/-- Open quadratic `L_1` inequality conjecture: for any connected simple graph `G` and strictly
positive `x`, `y^T (A + I) y ≤ ‖y‖_1` where `y = 𝒩_G(x)`. -/
def conjQL1 : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ∀ x : V → ℝ, (∀ i, 0 < x i) →
      let y := graphNorm G x
      y ⬝ᵥ (shiftedAdjMatrix G *ᵥ y) ≤ ∑ i : V, y i

theorem conjQL1_iff :
    conjQL1.{u} ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → ∀ x : V → ℝ, (∀ i, 0 < x i) →
          let y := graphNorm G x
          y ⬝ᵥ (shiftedAdjMatrix G *ᵥ y) ≤ ∑ i : V, y i := Iff.rfl

end MWISAndConjectures

section ActivationProperties

private theorem strictMonoOn_of_strictConvexOn_Icc {h : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hconv : StrictConvexOn ℝ (Set.Icc 0 b) h)
    (h0 : h 0 = 0) (hnonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ h t) :
    StrictMonoOn h (Set.Icc 0 b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [h0]
    by_contra hy_le
    push Not at hy_le
    have hy0 : h y = 0 := le_antisymm hy_le (hnonneg y hy)
    have hmid := hconv.2 (Set.left_mem_Icc.mpr hb.le) hy (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, h0, hy0, add_zero] at hmid
    have hm : 1 / 2 * y ∈ Set.Icc 0 b := ⟨by linarith, by linarith [hy.2]⟩
    linarith [hnonneg _ hm]
  · have hy0 : 0 < y := lt_trans hx0 hxy
    have hsum : (1 - x / y) + x / y = 1 := by ring
    have ha : 0 < 1 - x / y := sub_pos.mpr ((div_lt_one hy0).mpr hxy)
    have hb' : 0 < x / y := div_pos hx0 hy0
    have hcomb : (1 - x / y) • (0 : ℝ) + (x / y) • y = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [hy0.ne']
    have hlt := hconv.2 (Set.left_mem_Icc.mpr hb.le) hy hy0.ne ha hb' hsum
    rw [hcomb, smul_eq_mul, smul_eq_mul, h0, mul_zero, zero_add] at hlt
    have hy_pos : 0 < h y := by
      by_contra hy_le
      push Not at hy_le
      have : h y = 0 := le_antisymm hy_le (hnonneg y hy)
      rw [this, mul_zero] at hlt
      linarith [hnonneg x hx]
    have hmul : (x / y) * h y < 1 * h y :=
      mul_lt_mul_of_pos_right ((div_lt_one hy0).mpr hxy) hy_pos
    linarith

private theorem strictMonoOn_of_strictConcaveOn_Icc {h : ℝ → ℝ} {a : ℝ}
    (ha : a < 1) (hconc : StrictConcaveOn ℝ (Set.Icc a 1) h)
    (h1 : h 1 = 1) (hle1 : ∀ t ∈ Set.Icc a 1, h t ≤ 1) :
    StrictMonoOn h (Set.Icc a 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [h1]
    by_contra hx_ge
    push Not at hx_ge
    have hx1 : h x = 1 := le_antisymm (hle1 x hx) hx_ge
    have hmid := hconc.2 hx (Set.right_mem_Icc.mpr ha.le) hxy.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, h1, mul_one, hx1] at hmid
    have hm : 1 / 2 * x + 1 / 2 ∈ Set.Icc a 1 := ⟨by linarith [hx.1], by linarith⟩
    linarith [hle1 _ hm]
  · have h1x_pos : 0 < 1 - x := sub_pos.mpr (lt_trans hxy hy1)
    have hsum : (1 - y) / (1 - x) + (y - x) / (1 - x) = 1 := by
      field_simp [h1x_pos.ne']
      ring
    have ca : 0 < (1 - y) / (1 - x) := div_pos (sub_pos.mpr hy1) h1x_pos
    have cb : 0 < (y - x) / (1 - x) := div_pos (sub_pos.mpr hxy) h1x_pos
    have hcomb : ((1 - y) / (1 - x)) • x + ((y - x) / (1 - x)) • (1 : ℝ) = y := by
      simp only [smul_eq_mul, mul_one]
      field_simp [h1x_pos.ne']
      ring
    have hlt := hconc.2 hx (Set.right_mem_Icc.mpr ha.le) (lt_trans hxy hy1).ne ca cb hsum
    rw [hcomb, smul_eq_mul, smul_eq_mul, h1, mul_one] at hlt
    have hx_lt1 : h x < 1 := by
      by_contra hx1
      push Not at hx1
      have : h x = 1 := le_antisymm (hle1 x hx) hx1
      rw [this, mul_one] at hlt
      linarith [hle1 y hy]
    have hx_eq : h x = ((1 - y) / (1 - x)) * h x + ((y - x) / (1 - x)) * h x := by
      calc h x = (((1 - y) / (1 - x)) + ((y - x) / (1 - x))) * h x := by rw [hsum, one_mul]
        _ = _ := by ring
    linarith [mul_lt_mul_of_pos_left hx_lt1 cb]

/-- Every activation function is strictly increasing on `[0, 1]`. -/
theorem IsActivationFun.strictMonoOn {h : ℝ → ℝ} (hh : IsActivationFun h) :
    StrictMonoOn h (Set.Icc 0 1) := by
  rcases hh.convex_or_sigmoid with hconv | ⟨_, hconv, hconc⟩
  · exact strictMonoOn_of_strictConvexOn_Icc one_pos hconv hh.map_zero
      (fun t ht ↦ (hh.mapsTo ht).1)
  · have hm1 : StrictMonoOn h (Set.Icc 0 (1 / 2)) :=
      strictMonoOn_of_strictConvexOn_Icc (by norm_num) hconv hh.map_zero
        (fun t ht ↦ (hh.mapsTo ⟨ht.1, le_trans ht.2 (by norm_num)⟩).1)
    have hm2 : StrictMonoOn h (Set.Icc (1 / 2) 1) :=
      strictMonoOn_of_strictConcaveOn_Icc (by norm_num) hconc hh.map_one
        (fun t ht ↦ (hh.mapsTo ⟨le_trans (by norm_num) ht.1, ht.2⟩).2)
    intro x hx y hy hxy
    by_cases hy_le : y ≤ 1 / 2
    · exact hm1 ⟨hx.1, le_trans hxy.le hy_le⟩ ⟨hy.1, hy_le⟩ hxy
    · push Not at hy_le
      by_cases hx_ge : 1 / 2 ≤ x
      · exact hm2 ⟨hx_ge, hx.2⟩ ⟨hy_le.le, hy.2⟩ hxy
      · push Not at hx_ge
        exact lt_trans (hm1 ⟨hx.1, hx_ge.le⟩ ⟨by norm_num, le_rfl⟩ hx_ge)
          (hm2 ⟨by norm_num, by norm_num⟩ ⟨hy_le.le, hy.2⟩ hy_le)

theorem IsActivationFun.map_eq_zero_iff {h : ℝ → ℝ} (hh : IsActivationFun h) {y : ℝ}
    (hy : y ∈ Set.Icc 0 1) : h y = 0 ↔ y = 0 := by
  constructor
  · intro hhy
    by_contra hy0
    have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have hlt := hh.strictMonoOn ⟨le_rfl, zero_le_one⟩ hy hypos
    linarith [hh.map_zero]
  · rintro rfl
    exact hh.map_zero

theorem IsActivationFun.map_eq_one_iff {h : ℝ → ℝ} (hh : IsActivationFun h) {y : ℝ}
    (hy : y ∈ Set.Icc 0 1) : h y = 1 ↔ y = 1 := by
  constructor
  · intro hhy
    by_contra hy1
    have hylt : y < 1 := lt_of_le_of_ne hy.2 hy1
    have hlt := hh.strictMonoOn hy ⟨zero_le_one, le_rfl⟩ hylt
    linarith [hh.map_one]
  · rintro rfl
    exact hh.map_one

theorem IsActivationFun.map_pos {h : ℝ → ℝ} (hh : IsActivationFun h) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 1) : 0 < h y := by
  rw [← hh.map_zero]
  exact hh.strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hy0.le, hy1⟩ hy0

theorem IsActivationFun.map_half_lt_one {h : ℝ → ℝ} (hh : IsActivationFun h) :
    h (1 / 2) < 1 :=
  calc h (1 / 2)
      < h 1 := hh.strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num)
    _ = 1 := hh.map_one

/-- Key secant inequality for complete-graph convergence: whenever `0 < u < 1/2` and
`u < v ≤ 1`, `h u < (h v / v) * u`. -/
theorem IsActivationFun.secant_lt {h : ℝ → ℝ} (hh : IsActivationFun h) {u v : ℝ}
    (hu0 : 0 < u) (hu_half : u < 1 / 2) (huv : u < v) (hv1 : v ≤ 1) :
    h u < (h v / v) * u := by
  have hv0 : 0 < v := lt_trans hu0 huv
  rcases hh.convex_or_sigmoid with hconv | ⟨hhalf, hconv, hconc⟩
  · have hsum : (1 - u / v) + u / v = 1 := by ring
    have ha : 0 < 1 - u / v := sub_pos.mpr ((div_lt_one hv0).mpr huv)
    have hb : 0 < u / v := div_pos hu0 hv0
    have hcomb : (1 - u / v) • (0 : ℝ) + (u / v) • v = u := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [hv0.ne']
    have hlt := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨hv0.le, hv1⟩ hv0.ne ha hb hsum
    rw [hcomb, smul_eq_mul, smul_eq_mul, hh.map_zero, mul_zero, zero_add] at hlt
    have hmul : (u / v) * h v = (h v / v) * u := by ring
    linarith
  · have hlt_u : h u < u := by
      have hsum : (1 - 2 * u) + 2 * u = 1 := by ring
      have ha : 0 < 1 - 2 * u := by linarith
      have hb : 0 < 2 * u := by linarith
      have hcomb : (1 - 2 * u) • (0 : ℝ) + (2 * u) • (1 / 2 : ℝ) = u := by
        simp only [smul_eq_mul]; ring
      have hlt := hconv.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num) ha hb hsum
      rw [hcomb, smul_eq_mul, smul_eq_mul, hh.map_zero, hhalf, mul_zero, zero_add] at hlt
      linarith
    by_cases hv_le : v ≤ 1 / 2
    · have hsum : (1 - u / v) + u / v = 1 := by ring
      have ha : 0 < 1 - u / v := sub_pos.mpr ((div_lt_one hv0).mpr huv)
      have hb : 0 < u / v := div_pos hu0 hv0
      have hcomb : (1 - u / v) • (0 : ℝ) + (u / v) • v = u := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        field_simp [hv0.ne']
      have hlt := hconv.2 ⟨le_rfl, by norm_num⟩ ⟨hv0.le, hv_le⟩ hv0.ne ha hb hsum
      rw [hcomb, smul_eq_mul, smul_eq_mul, hh.map_zero, mul_zero, zero_add] at hlt
      have hmul : (u / v) * h v = (h v / v) * u := by ring
      linarith
    · push Not at hv_le
      have hv_ge : v ≤ h v := by
        rcases eq_or_lt_of_le hv1 with rfl | hv1_lt
        · rw [hh.map_one]
        · have hsum : (2 - 2 * v) + (2 * v - 1) = 1 := by ring
          have ha : 0 < 2 - 2 * v := by linarith
          have hb : 0 < 2 * v - 1 := by linarith
          have hcomb : (2 - 2 * v) • (1 / 2 : ℝ) + (2 * v - 1) • (1 : ℝ) = v := by
            simp only [smul_eq_mul]; ring
          have hlt := hconc.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num) ha hb hsum
          rw [hcomb, smul_eq_mul, smul_eq_mul, hhalf, hh.map_one] at hlt
          linarith
      have hle1 : 1 ≤ h v / v := (one_le_div hv0).mpr hv_ge
      calc h u < u := hlt_u
        _ = 1 * u := (one_mul u).symm
        _ ≤ (h v / v) * u := mul_le_mul_of_nonneg_right hle1 hu0.le

end ActivationProperties

end

end Papers.arxiv_2012_07764
