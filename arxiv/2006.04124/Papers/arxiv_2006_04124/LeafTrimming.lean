module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", arXiv:2006.04124 (v1), https://arxiv.org/abs/2006.04124.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_04124.DiophantineApprox
public import Papers.arxiv_2006_04124.FarkasAndLifting

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Chvátal–Gomory Leaf Trimming and Branching Simulation

This module formalizes Section 3.2 and the leaf-trimming subtree construction of Section 3.3 of
Dadush and Tiwari, *"On the Complexity of Branching Proofs"* (`arXiv:2006.04124v1`):

- Substitution polyhedra (`subPolyhedronMatrix`, `subPolyhedronRHS`, `subPolyhedron`) induced by
  families of substitution sequences `S : Fin m → SubSeq n`.
- Paired Chvátal–Gomory cut generation (`genCGCutSteps`, `genCGCuts`) constructing an ordered
  list of at most $2(n + 1)$ paired cuts `(a_{j_r, p_r}, -a_{j_r, p_r})` from valid substitution
  sequences by iteratively learning equalities `a_{j_r, p_r} · x = b_{j_r, p_r}` and strictly
  reducing the dimension of the active affine subspace.
- Proof of emptiness after paired cuts (`cgCutList_genCGCuts_eq_empty`,
  `exists_cgCutList_subSeq_eq_empty`) certifying `cgCutList (K ∩ P') L = ∅` with
  `L.length = 2 * l ≤ 2 * (n + 1)`.
- Branching-tree simulation (`pairsToBranchingTree`, `trimLeafBranchingTree`,
  `isProofFor_trimLeafBranchingTree`, `size_trimLeafBranchingTree_le`,
  `edgeLabels_trimLeafBranchingTree_bounds`, `exists_trimLeafBranchingTree`) converting the paired
  Chvátal–Gomory cuts at each leaf into a bounded-weight `BranchingTree` of size at most
  `4 * (n + 1) + 1`.
- Concrete two-dimensional non-vacuity verification on `unitHalfBoxFinTwo`.

## Main declarations

- `subPolyhedronMatrix`, `subPolyhedronRHS`, `subPolyhedron`, `mem_subPolyhedron_iff`.
- `genCGCutSteps`, `genCGCuts`, `cgCutList_genCGCuts_eq_empty`,
  `exists_cgCutList_subSeq_eq_empty`.
- `pairsToBranchingTree`, `trimLeafBranchingTree`, `isProofFor_trimLeafBranchingTree`,
  `size_trimLeafBranchingTree_le`, `edgeLabels_trimLeafBranchingTree_bounds`,
  `exists_trimLeafBranchingTree`.
- `unitHalfBoxFinTwo_nonempty`, `unitHalfBoxTrimLeaf_nonvacuity`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`):
  - Section 3.2: Algorithm 2 (`GenCGCuts`) and Theorem 3.6.
  - Section 3.3: Leaf-trimming branching proof subtree construction (lines 2249–2274).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2006_04124

/-! ### Substitution polyhedra -/

section SubPolyhedron

/-- Replacement constraint matrix $A' \in \mathbb{R}^{m \times n}$ whose $i$-th row is the cast of
`(S i).a'`. -/
@[expose] def subPolyhedronMatrix {m n : ℕ} (S : Fin m → SubSeq n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ((S i).a' j : ℝ)

/-- Definitional unfolding of `subPolyhedronMatrix`. -/
lemma subPolyhedronMatrix_def {m n : ℕ} (S : Fin m → SubSeq n) :
    subPolyhedronMatrix S = Matrix.of fun i j ↦ ((S i).a' j : ℝ) :=
  rfl

/-- Replacement right-hand side vector $b' \in \mathbb{R}^m$ whose $i$-th entry is `(S i).b'`. -/
@[expose] def subPolyhedronRHS {m n : ℕ} (S : Fin m → SubSeq n) : Fin m → ℝ :=
  fun i ↦ ((S i).b' : ℝ)

/-- Definitional unfolding of `subPolyhedronRHS`. -/
lemma subPolyhedronRHS_def {m n : ℕ} (S : Fin m → SubSeq n) :
    subPolyhedronRHS S = fun i ↦ ((S i).b' : ℝ) :=
  rfl

/-- The substitution polyhedron $P' = \{x \in \mathbb{R}^n : A' x \le b'\}$ induced by substitution
sequences `S : Fin m → SubSeq n`. -/
@[expose] def subPolyhedron {m n : ℕ} (S : Fin m → SubSeq n) : Set (Fin n → ℝ) :=
  polyhedronSet (subPolyhedronMatrix S) (subPolyhedronRHS S)

/-- Definitional unfolding of `subPolyhedron` as a `polyhedronSet`. -/
lemma subPolyhedron_def {m n : ℕ} (S : Fin m → SubSeq n) :
    subPolyhedron S =
      polyhedronSet (Matrix.of fun i j ↦ ((S i).a' j : ℝ)) (fun i ↦ ((S i).b' : ℝ)) :=
  rfl

/-- Membership in `subPolyhedron S` holds iff every replacement inequality `a'_i · x ≤ b'_i`
holds. -/
@[simp]
lemma mem_subPolyhedron_iff {m n : ℕ} {S : Fin m → SubSeq n} {x : Fin n → ℝ} :
    x ∈ subPolyhedron S ↔ ∀ i : Fin m, intToReal (S i).a' ⬝ᵥ x ≤ ((S i).b' : ℝ) := by
  rw [subPolyhedron, mem_polyhedronSet_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · simpa [subPolyhedronMatrix, subPolyhedronRHS, Matrix.mulVec, dotProduct] using h i
  · simpa [subPolyhedronMatrix, subPolyhedronRHS, Matrix.mulVec, dotProduct] using h i

/-- Every substitution polyhedron `subPolyhedron S` is closed in $\mathbb{R}^n$. -/
lemma isClosed_subPolyhedron {m n : ℕ} (S : Fin m → SubSeq n) :
    IsClosed (subPolyhedron S) :=
  isClosed_polyhedronSet (subPolyhedronMatrix S) (subPolyhedronRHS S)

/-- Every substitution polyhedron `subPolyhedron S` is convex in $\mathbb{R}^n$. -/
lemma convex_subPolyhedron {m n : ℕ} (S : Fin m → SubSeq n) :
    Convex ℝ (subPolyhedron S) :=
  convex_polyhedronSet (subPolyhedronMatrix S) (subPolyhedronRHS S)

end SubPolyhedron

/-! ### Affine dimension bound and maximal prefix counters (Algorithm 2) -/

section GenCGCutsHelpers

/-- Termination potential tracking the dimension of a direction subspace `W` containing all
differences of points in `V`: equals `0` when `V = ∅` and `finrank ℝ W + 1` otherwise. -/
private noncomputable def affDimBound {n : ℕ} (V : Set (Fin n → ℝ))
    (W : Submodule ℝ (Fin n → ℝ)) : ℕ :=
  let _ := Classical.propDecidable
  if V = ∅ then 0 else Module.finrank ℝ W + 1

private lemma affDimBound_univ_le (n : ℕ) :
    affDimBound (Set.univ : Set (Fin n → ℝ)) (⊤ : Submodule ℝ (Fin n → ℝ)) ≤ n + 1 := by
  dsimp only [affDimBound]
  split_ifs with h
  · exact Nat.zero_le _
  · rw [finrank_top, Module.finrank_fin_fun]

private lemma sub_mem_ker_inter {n : ℕ} {V : Set (Fin n → ℝ)} {W : Submodule ℝ (Fin n → ℝ)}
    (hVW : ∀ x ∈ V, ∀ y ∈ V, x - y ∈ W) (c : Fin n → ℝ) (d : ℝ) :
    ∀ x ∈ V ∩ hyperplane c d, ∀ y ∈ V ∩ hyperplane c d,
      x - y ∈ W ⊓ LinearMap.ker (dotDual c).toLinearMap := by
  intro x hx y hy
  refine ⟨hVW x hx.1 y hy.1, ?_⟩
  change (dotDual c).toLinearMap (x - y) = 0
  rw [map_sub]
  change c ⬝ᵥ x - c ⬝ᵥ y = 0
  rw [mem_hyperplane_iff.mp hx.2, mem_hyperplane_iff.mp hy.2, sub_self]

private lemma affDimBound_inter_hyperplane_lt {n : ℕ} {V : Set (Fin n → ℝ)}
    {W : Submodule ℝ (Fin n → ℝ)} (hVW : ∀ x ∈ V, ∀ y ∈ V, x - y ∈ W)
    {c : Fin n → ℝ} {d : ℝ} (hnot_eq : ¬ ∀ x ∈ V, c ⬝ᵥ x = d) :
    affDimBound (V ∩ hyperplane c d) (W ⊓ LinearMap.ker (dotDual c).toLinearMap) <
      affDimBound V W := by
  classical
  push Not at hnot_eq
  rcases hnot_eq with ⟨y, hyV, hy_ne⟩
  have hV_ne : V ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨y, hyV⟩
  set V' := V ∩ hyperplane c d
  set W' : Submodule ℝ (Fin n → ℝ) := W ⊓ LinearMap.ker (dotDual c).toLinearMap
  have hV_dim : affDimBound V W = Module.finrank ℝ W + 1 := by simp [affDimBound, hV_ne]
  rw [hV_dim]
  by_cases hV'_emp : V' = ∅
  · simp [affDimBound, hV'_emp]
  · have hV'_dim : affDimBound V' W' = Module.finrank ℝ W' + 1 := by simp [affDimBound, hV'_emp]
    rw [hV'_dim]
    obtain ⟨x₀, hx₀V, hx₀_eq⟩ := Set.nonempty_iff_ne_empty.mpr hV'_emp
    rw [mem_hyperplane_iff] at hx₀_eq
    let v : Fin n → ℝ := y - x₀
    have hvW : v ∈ W := hVW y hyV x₀ hx₀V
    have hv_not_W' : v ∉ W' := by
      intro hv
      have hker : c ⬝ᵥ (y - x₀) = 0 := LinearMap.mem_ker.mp hv.2
      rw [dotProduct_sub, hx₀_eq, sub_eq_zero] at hker
      exact hy_ne hker
    have hle : W' ⊔ Submodule.span ℝ {v} ≤ W :=
      sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
    have hsup : Module.finrank ℝ (W' ⊔ Submodule.span ℝ {v} : Submodule ℝ (Fin n → ℝ)) =
        Module.finrank ℝ W' + 1 := Submodule.finrank_sup_span_singleton hv_not_W'
    have hmono : Module.finrank ℝ (W' ⊔ Submodule.span ℝ {v} : Submodule ℝ (Fin n → ℝ)) ≤
        Module.finrank ℝ W := Submodule.finrank_mono hle
    omega

/-- Prefix-equality predicate holding when `V` satisfies `a_{j, i} · x = b_{j, i}` for all
indices `i < p`. -/
def prefixEqHolds {n : ℕ} (Sj : SubSeq n) (V : Set (Fin n → ℝ)) (p : Fin Sj.k) : Prop :=
  ∀ i : Fin Sj.k, i.1 < p.1 → ∀ x ∈ V, intToReal (Sj.aSeq i) ⬝ᵥ x = (Sj.bSeq i : ℝ)

/-- Largest index `p : Fin Sj.k` such that all preceding substitution equalities `i < p` hold on
`V`. -/
noncomputable def maxPrefixIdx {n : ℕ} (Sj : SubSeq n) (hk : 0 < Sj.k)
    (V : Set (Fin n → ℝ)) : Fin Sj.k :=
  let _ := Classical.propDecidable
  let s := Finset.univ.filter (prefixEqHolds Sj V)
  have hne : s.Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩⟩
  s.max' hne

private lemma maxPrefixIdx_spec {n : ℕ} (Sj : SubSeq n) (hk : 0 < Sj.k)
    (V : Set (Fin n → ℝ)) :
    ∀ i : Fin Sj.k, i.1 < (maxPrefixIdx Sj hk V).1 →
      ∀ x ∈ V, intToReal (Sj.aSeq i) ⬝ᵥ x = (Sj.bSeq i : ℝ) := by
  classical
  dsimp only [maxPrefixIdx]
  set s := Finset.univ.filter (prefixEqHolds Sj V)
  have hne : s.Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem s hne)).2

private lemma maxPrefixIdx_not_forall_eq {n : ℕ} (Sj : SubSeq n) (hk : 0 < Sj.k)
    (V : Set (Fin n → ℝ)) (hp_lt : (maxPrefixIdx Sj hk V).1 + 1 < Sj.k) :
    ¬ ∀ x ∈ V,
      intToReal (Sj.aSeq (maxPrefixIdx Sj hk V)) ⬝ᵥ x =
        (Sj.bSeq (maxPrefixIdx Sj hk V) : ℝ) := by
  classical
  intro hall
  set p := maxPrefixIdx Sj hk V
  let p' : Fin Sj.k := ⟨p.1 + 1, hp_lt⟩
  have hp'_holds : prefixEqHolds Sj V p' := by
    intro i hi x hxV
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact maxPrefixIdx_spec Sj hk V i hlt x hxV
    · have hip : i = p := Fin.ext heq
      rw [hip]
      exact hall x hxV
  dsimp only [p, maxPrefixIdx] at hp_lt ⊢
  set s := Finset.univ.filter (prefixEqHolds Sj V)
  have hne : s.Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩⟩
  have hp'_mem : p' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ p', hp'_holds⟩
  have hle : p' ≤ s.max' hne := Finset.le_max' s p' hp'_mem
  have hle_val : p'.1 ≤ (s.max' hne).1 := hle
  change (maxPrefixIdx Sj hk V).1 + 1 ≤ (maxPrefixIdx Sj hk V).1 at hle_val
  omega

private lemma maxPrefixIdx_lt_of_gamma_pos {n R N M : ℕ} {a : Fin n → ℤ} {b : ℤ}
    {Sj : SubSeq n} (hSj : IsValidSubSeq R N M a b Sj) (V : Set (Fin n → ℝ))
    (hpos : 0 < Sj.gamma (maxPrefixIdx Sj hSj.1 V)) :
    (maxPrefixIdx Sj hSj.1 V).1 + 1 < Sj.k := by
  set p := maxPrefixIdx Sj hSj.1 V
  by_contra hge
  have hp_bound : p.1 < Sj.k := p.2
  have hp_val : p.1 = Sj.k - 1 := by omega
  have hp_eq : p = ⟨Sj.k - 1, Nat.sub_lt hSj.1 Nat.one_pos⟩ := Fin.ext hp_val
  have hzero : Sj.gamma p = 0 := by
    rw [hp_eq]
    exact hSj.2.2.2.1 hSj.1
  linarith

/-- Effective error vector $\varepsilon_i = \gamma_{i, p(i)}$ on `V`. -/
private noncomputable def activeEps {m n : ℕ} (S : Fin m → SubSeq n)
    (V : Set (Fin n → ℝ)) : Fin m → ℝ :=
  fun i ↦
    let _ := Classical.propDecidable
    if hk : 0 < (S i).k then (S i).gamma (maxPrefixIdx (S i) hk V) else 0

private lemma activeEps_eq {m n R N M : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {S : Fin m → SubSeq n} (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i))
    (V : Set (Fin n → ℝ)) (i : Fin m) :
    activeEps S V i = (S i).gamma (maxPrefixIdx (S i) (hS i).1 V) := by
  dsimp only [activeEps]
  split_ifs with h
  · rfl
  · exact absurd (hS i).1 h

private lemma inter_subPolyhedron_subset_perturbedPolyhedron {m n R N M : ℕ}
    {K : Set (Fin n → ℝ)} (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {S : Fin m → SubSeq n} (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i))
    (V : Set (Fin n → ℝ)) :
    K ∩ subPolyhedron S ∩ V ⊆
      perturbedPolyhedron (A.map Int.cast) (fun i ↦ (b i : ℝ)) (activeEps S V) := by
  rintro x ⟨⟨hxK, hxP'⟩, hxV⟩
  rw [mem_perturbedPolyhedron_iff]
  intro i
  rw [Pi.add_apply, activeEps_eq hS V i]
  have hmul : ((A.map Int.cast) *ᵥ x) i = intToReal (A i) ⬝ᵥ x := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmul]
  have hp3 := (hS i).2.2.2.2.2.2.2.2.2.1 (maxPrefixIdx (S i) (hS i).1 V)
  exact hp3 x (hK_ball hxK) (mem_subPolyhedron_iff.mp hxP' i)
    (fun q hq ↦ maxPrefixIdx_spec (S i) (hS i).1 V q hq x hxV)

private lemma cgCut_subset_halfspace_of_lt {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ_cpt : IsCompact Q) {c : Fin n → ℤ} {t : ℤ}
    (hlt : ∀ x ∈ Q, intToReal c ⬝ᵥ x < (t : ℝ) + 1) :
    cgCut Q c ⊆ Q ∩ halfspace (intToReal c) (t : ℝ) := by
  intro x hx
  rcases mem_cgCut_iff.mp hx with ⟨hxQ, hle⟩
  refine ⟨hxQ, ?_⟩
  rw [mem_halfspace_iff]
  obtain ⟨y, hyQ, hy_sup⟩ := exists_mem_supportFace ⟨x, hxQ⟩ hQ_cpt (intToReal c)
  have hsup_lt : supportFun Q (intToReal c) < ((t + 1 : ℤ) : ℝ) := by
    rw [← hy_sup, Int.cast_add, Int.cast_one]
    exact hlt y hyQ
  have hfloor_lt : ⌊supportFun Q (intToReal c)⌋ < t + 1 := Int.floor_lt.mpr hsup_lt
  have hfloor_le : (⌊supportFun Q (intToReal c)⌋ : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (by omega : ⌊supportFun Q (intToReal c)⌋ ≤ t)
  exact hle.trans hfloor_le

private lemma cgCut_pair_subset_hyperplane {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ_cpt : IsCompact Q) {c : Fin n → ℤ} {t : ℤ}
    (hlt : ∀ x ∈ Q, intToReal c ⬝ᵥ x < (t : ℝ) + 1)
    (hemp : Q ∩ {x | intToReal c ⬝ᵥ x ≤ (t : ℝ) - 1} = ∅) :
    cgCutList Q [c, -c] ⊆ Q ∩ hyperplane (intToReal c) (t : ℝ) := by
  have h1 : cgCut Q c ⊆ Q ∩ halfspace (intToReal c) (t : ℝ) :=
    cgCut_subset_halfspace_of_lt hQ_cpt hlt
  have hlt2 : ∀ x ∈ cgCut Q c, intToReal (-c) ⬝ᵥ x < ((-t : ℤ) : ℝ) + 1 := by
    intro x hx
    have hxQ : x ∈ Q := (h1 hx).1
    have hgt : (t : ℝ) - 1 < intToReal c ⬝ᵥ x := by
      by_contra! hle
      have hmem : x ∈ Q ∩ {y | intToReal c ⬝ᵥ y ≤ (t : ℝ) - 1} := ⟨hxQ, hle⟩
      rw [hemp] at hmem
      exact hmem
    rw [intToReal_neg, neg_dotProduct, Int.cast_neg]
    linarith
  have h2 : cgCut (cgCut Q c) (-c) ⊆
      cgCut Q c ∩ halfspace (intToReal (-c)) ((-t : ℤ) : ℝ) :=
    cgCut_subset_halfspace_of_lt (isCompact_cgCut hQ_cpt c) hlt2
  intro x hx
  simp only [cgCutList_cons, cgCutList_nil] at hx
  rcases h2 hx with ⟨hx1, hx_ge⟩
  rcases h1 hx1 with ⟨hxQ, hx_le⟩
  rw [mem_halfspace_iff] at hx_le
  rw [mem_halfspace_iff, intToReal_neg, neg_dotProduct, Int.cast_neg] at hx_ge
  exact ⟨hxQ, mem_hyperplane_iff.mpr (by linarith)⟩

end GenCGCutsHelpers

/-! ### Paired Chvátal–Gomory cut generation and leaf-trimming branching proof (Theorem 3.6) -/

section GenCGCutsAndLeafTrimming

/-- Step record `(j, p)` chosen in one iteration of paired Chvátal–Gomory cut generation, where
`j : Fin m` indexes a defining inequality and `p : Fin (S j).k` satisfies `p.1 + 1 < (S j).k`. -/
abbrev CutStep {m n : ℕ} (S : Fin m → SubSeq n) : Type :=
  Σ j : Fin m, {p : Fin (S j).k // p.1 + 1 < (S j).k}

/-- Condition for taking another cut-generation step from active affine set `V`. -/
private def HasNextCutStep {m n : ℕ} (K : Set (Fin n → ℝ)) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (S : Fin m → SubSeq n) (V : Set (Fin n → ℝ)) : Prop :=
  V ≠ ∅ ∧
    ∃ (j : Fin m) (hk : 0 < (S j).k),
      let pj := maxPrefixIdx (S j) hk V
      pj.1 + 1 < (S j).k ∧
        0 < (S j).gamma pj ∧
        K ∩ perturbedPolyhedron (A.map Int.cast) (fun i ↦ (b i : ℝ))
          (fun i ↦ activeEps S V i - if i = j then (n + 1 : ℝ) * activeEps S V j else 0) = ∅

/-- Recursive worker generating the sequence of `(j_r, p_r)` steps by intersecting `V` with the
learned hyperplane `a_{j, p} · x = b_{j, p}` at each step. -/
private noncomputable def genCGCutStepsAux {m n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (S : Fin m → SubSeq n)
    (V : Set (Fin n → ℝ)) (W : Submodule ℝ (Fin n → ℝ))
    (hVW : ∀ x ∈ V, ∀ y ∈ V, x - y ∈ W) : List (CutStep S) :=
  let _ := Classical.propDecidable
  if hex : HasNextCutStep K A b S V then
    let j : Fin m := Classical.choose hex.2
    let hk : 0 < (S j).k := Classical.choose (Classical.choose_spec hex.2)
    let pj : Fin (S j).k := maxPrefixIdx (S j) hk V
    let hp_lt : pj.1 + 1 < (S j).k := (Classical.choose_spec (Classical.choose_spec hex.2)).1
    let c := intToReal ((S j).aSeq pj)
    let d := ((S j).bSeq pj : ℝ)
    let V' := V ∩ hyperplane c d
    let W' := W ⊓ LinearMap.ker (dotDual c).toLinearMap
    ⟨j, ⟨pj, hp_lt⟩⟩ ::
      genCGCutStepsAux K A b S V' W' (sub_mem_ker_inter hVW c d)
  else
    []
termination_by affDimBound V W
decreasing_by
  exact affDimBound_inter_hyperplane_lt hVW
    (maxPrefixIdx_not_forall_eq (S j) hk V hp_lt)

/-- Sequence of `(j_r, p_r)` cut indices produced starting from $V = \mathbb{R}^n$. -/
noncomputable def genCGCutSteps {m n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (S : Fin m → SubSeq n) :
    List (CutStep S) :=
  genCGCutStepsAux K A b S Set.univ ⊤ (fun _ _ _ _ ↦ Submodule.mem_top)

/-- Ordered list $\mathcal{L} = (a_{j_1, p_1}, -a_{j_1, p_1}, \dots, a_{j_l, p_l}, -a_{j_l, p_l})$
of paired Chvátal–Gomory cut normals generated from `S`. -/
@[expose] noncomputable def genCGCuts {m n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (S : Fin m → SubSeq n) :
    List (Fin n → ℤ) :=
  (genCGCutSteps K A b S).flatMap fun s ↦ [(S s.1).aSeq s.2.1, -(S s.1).aSeq s.2.1]

/-- Definitional unfolding of `genCGCuts`. -/
lemma genCGCuts_def {m n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (S : Fin m → SubSeq n) :
    genCGCuts K A b S =
      (genCGCutSteps K A b S).flatMap fun s ↦ [(S s.1).aSeq s.2.1, -(S s.1).aSeq s.2.1] :=
  rfl

/-- Branching tree simulating a list of equality-forcing `(c, t)` pairs: at each pair `(c, t)`,
branch on `c · x ≤ t` (with `.leaf` right child `c · x ≥ t + 1`), then on `-c · x ≤ -t`
(with `.leaf` right child `c · x ≤ t - 1`), continuing down the left child `c · x = t`. -/
@[expose] def pairsToBranchingTree {n : ℕ} : List ((Fin n → ℤ) × ℤ) → BranchingTree n
  | [] => .leaf
  | (c, t) :: rest =>
      .branch c t (.branch (-c) (-t) (pairsToBranchingTree rest) .leaf) .leaf

/-- Exact node count `(pairsToBranchingTree pairs).size = 4 * pairs.length + 1`. -/
@[simp]
lemma size_pairsToBranchingTree {n : ℕ} (pairs : List ((Fin n → ℤ) × ℤ)) :
    (pairsToBranchingTree pairs).size = 4 * pairs.length + 1 := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨c, t⟩
      change 1 + (1 + (pairsToBranchingTree rest).size + 1) + 1 = 4 * (rest.length + 1) + 1
      rw [ih]
      omega

/-- Edge-label norm preservation for `pairsToBranchingTree`: if every `(c, t) ∈ pairs` satisfies
`intLinfNorm c ≤ B_a` and `t.natAbs ≤ B_b`, then every edge label `(a_e, b_e)` of
`pairsToBranchingTree pairs` satisfies `intLinfNorm a_e ≤ B_a` and `b_e.natAbs ≤ B_b + 1`. -/
lemma edgeLabels_pairsToBranchingTree_bounds {n B_a B_b : ℕ}
    {pairs : List ((Fin n → ℤ) × ℤ)}
    (hbounds : ∀ p ∈ pairs, intLinfNorm p.1 ≤ B_a ∧ p.2.natAbs ≤ B_b) :
    ∀ e ∈ (pairsToBranchingTree pairs).edgeLabels,
      intLinfNorm e.1 ≤ B_a ∧ e.2.natAbs ≤ B_b + 1 := by
  induction pairs with
  | nil =>
      intro e he
      cases he
  | cons p rest ih =>
      rcases p with ⟨c, t⟩
      obtain ⟨hc, ht⟩ := hbounds (c, t) List.mem_cons_self
      intro e he
      change e ∈ (c, t) :: (-c, -t - 1) ::
        ((-c, -t) :: (- -c, - -t - 1) ::
          ((pairsToBranchingTree rest).edgeLabels ++ []) ++ []) at he
      simp only [List.append_nil, List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | hrest
      · exact ⟨hc, Nat.le_succ_of_le ht⟩
      · exact ⟨by simpa using hc, by omega⟩
      · exact ⟨by simpa using hc, by omega⟩
      · exact ⟨by simpa using hc, by omega⟩
      · exact ih (fun q hq ↦ hbounds q (List.mem_cons_of_mem _ hq)) e hrest

/-- Leaf-trimming branching tree simulating the paired Chvátal–Gomory cuts of `genCGCuts K A b S`
via bounded-weight disjunctions. -/
@[expose] noncomputable def trimLeafBranchingTree {m n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (S : Fin m → SubSeq n) :
    BranchingTree n :=
  pairsToBranchingTree
    ((genCGCutSteps K A b S).map fun s ↦ ((S s.1).aSeq s.2.1, (S s.1).bSeq s.2.1))

/-- Definitional unfolding of `trimLeafBranchingTree`. -/
lemma trimLeafBranchingTree_def {m n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (S : Fin m → SubSeq n) :
    trimLeafBranchingTree K A b S =
      pairsToBranchingTree
        ((genCGCutSteps K A b S).map fun s ↦ ((S s.1).aSeq s.2.1, (S s.1).bSeq s.2.1)) :=
  rfl

private lemma step_pair_branching_valid {n : ℕ} {Q : Set (Fin n → ℝ)}
    {c : Fin n → ℤ} {t : ℤ} {T : BranchingTree n}
    (hlt : ∀ x ∈ Q, intToReal c ⬝ᵥ x < (t : ℝ) + 1)
    (hemp : Q ∩ {x | intToReal c ⬝ᵥ x ≤ (t : ℝ) - 1} = ∅)
    (hT : T.IsProofFor (Q ∩ hyperplane (intToReal c) (t : ℝ))) :
    (BranchingTree.branch c t (.branch (-c) (-t) T .leaf) .leaf).IsProofFor Q := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine BranchingTree.IsProofFor.mono ?_ hT
    rintro x ⟨⟨hxQ, hle1⟩, hle2⟩
    rw [mem_halfspace_iff] at hle1
    rw [mem_halfspace_iff, intToReal_neg, neg_dotProduct, Int.cast_neg] at hle2
    exact ⟨hxQ, mem_hyperplane_iff.mpr (by linarith)⟩
  · change (Q ∩ halfspace (intToReal c) (t : ℝ)) ∩
        halfspace (intToReal (- -c)) ((- -t - 1 : ℤ) : ℝ) = ∅
    ext x
    simp only [Set.mem_inter_iff, mem_halfspace_iff, neg_neg, Int.cast_sub, Int.cast_one,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hle2
    have hmem : x ∈ Q ∩ {y | intToReal c ⬝ᵥ y ≤ (t : ℝ) - 1} := ⟨hx.1, hle2⟩
    rw [hemp] at hmem
    exact hmem
  · change Q ∩ halfspace (intToReal (-c)) ((-t - 1 : ℤ) : ℝ) = ∅
    ext x
    simp only [Set.mem_inter_iff, mem_halfspace_iff, intToReal_neg, neg_dotProduct,
      Int.cast_sub, Int.cast_neg, Int.cast_one, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxQ hge
    have hlt_x := hlt x hxQ
    linarith

/-- Unified inductive correctness of `genCGCutStepsAux` for both iterated Chvátal–Gomory cuts and
branching-tree simulation. -/
private lemma genCGCutStepsAux_spec {m n R N M : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hdisj : K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)) = ∅)
    {S : Fin m → SubSeq n} (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i)) :
    ∀ (d : ℕ) (V : Set (Fin n → ℝ)) (W : Submodule ℝ (Fin n → ℝ))
      (hVW : ∀ x ∈ V, ∀ y ∈ V, x - y ∈ W),
      affDimBound V W = d →
      ∀ (Q₁ Q₂ : Set (Fin n → ℝ)),
        IsCompact Q₁ → Q₁ ⊆ K ∩ subPolyhedron S ∩ V → Q₂ ⊆ K ∩ subPolyhedron S ∩ V →
        let steps := genCGCutStepsAux K A b S V W hVW
        steps.length ≤ d ∧
        cgCutList Q₁ (steps.flatMap fun s ↦ [(S s.1).aSeq s.2.1, -(S s.1).aSeq s.2.1]) = ∅ ∧
        (pairsToBranchingTree
          (steps.map fun s ↦ ((S s.1).aSeq s.2.1, (S s.1).bSeq s.2.1))).IsProofFor Q₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V W hVW hd Q₁ Q₂ hQ₁_cpt hQ₁_sub hQ₂_sub
    dsimp only
    rw [genCGCutStepsAux]
    by_cases hex : HasNextCutStep K A b S V
    · simp only [hex, ↓reduceDIte]
      let j : Fin m := Classical.choose hex.2
      let hk : 0 < (S j).k := Classical.choose (Classical.choose_spec hex.2)
      let pj : Fin (S j).k := maxPrefixIdx (S j) hk V
      have hj_spec := Classical.choose_spec (Classical.choose_spec hex.2)
      have hp_lt : pj.1 + 1 < (S j).k := hj_spec.1
      have hemp_pert : K ∩ perturbedPolyhedron (A.map Int.cast) (fun i ↦ (b i : ℝ))
          (fun i ↦ activeEps S V i - if i = j then (n + 1 : ℝ) * activeEps S V j else 0) = ∅ :=
        hj_spec.2.2
      let c_int := (S j).aSeq pj
      let t_int := (S j).bSeq pj
      let c := intToReal c_int
      let t := (t_int : ℝ)
      let V' := V ∩ hyperplane c t
      let W' := W ⊓ LinearMap.ker (dotDual c).toLinearMap
      have hlt_dim : affDimBound V' W' < d :=
        hd ▸ affDimBound_inter_hyperplane_lt hVW (maxPrefixIdx_not_forall_eq (S j) hk V hp_lt)
      have hpj_eq : pj = maxPrefixIdx (S j) (hS j).1 V := rfl
      have hlt_all : ∀ x ∈ K ∩ subPolyhedron S ∩ V, intToReal c_int ⬝ᵥ x < (t_int : ℝ) + 1 := by
        rintro x ⟨⟨hxK, hxP'⟩, hxV⟩
        exact (hS j).2.2.2.2.2.2.2.2.1 pj hp_lt x (hK_ball hxK)
          (mem_subPolyhedron_iff.mp hxP' j)
          (fun q hq ↦ maxPrefixIdx_spec (S j) hk V q hq x hxV)
      have hemp_sub : (K ∩ subPolyhedron S ∩ V) ∩
          {x | intToReal c_int ⬝ᵥ x ≤ (t_int : ℝ) - 1} = ∅ := by
        by_contra hne
        obtain ⟨x, ⟨⟨hxK, hxP'⟩, hxV⟩, hle_sub⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hpert_x : x ∈ perturbedPolyhedron (A.map Int.cast) (fun i ↦ (b i : ℝ))
            (activeEps S V) :=
          inter_subPolyhedron_subset_perturbedPolyhedron hK_ball hS V ⟨⟨hxK, hxP'⟩, hxV⟩
        have hj_str : intToReal (A j) ⬝ᵥ x ≤ (b j : ℝ) - (n : ℝ) * activeEps S V j := by
          rw [activeEps_eq hS V j, ← hpj_eq]
          exact (hS j).2.2.2.2.2.2.2.2.2.2 pj hp_lt x (hK_ball hxK) hle_sub
            (fun q hq ↦ maxPrefixIdx_spec (S j) hk V q hq x hxV)
        have hmem' : x ∈ K ∩ perturbedPolyhedron (A.map Int.cast) (fun i ↦ (b i : ℝ))
            (fun i ↦ activeEps S V i -
              if i = j then (n + 1 : ℝ) * activeEps S V j else 0) := by
          refine ⟨hxK, mem_perturbedPolyhedron_iff.mpr fun i ↦ ?_⟩
          rw [Pi.add_apply]
          by_cases hij : i = j
          · subst hij
            have hmul : ((A.map Int.cast) *ᵥ x) j = intToReal (A j) ⬝ᵥ x := by
              simp [Matrix.mulVec, dotProduct]
            rw [hmul]
            simp only [↓reduceIte]
            linarith
          · simp only [hij, ↓reduceIte, sub_zero]
            exact mem_perturbedPolyhedron_iff.mp hpert_x i
        rw [hemp_pert] at hmem'
        exact hmem'
      have hQ₁_lt : ∀ x ∈ Q₁, intToReal c_int ⬝ᵥ x < (t_int : ℝ) + 1 :=
        fun x hx ↦ hlt_all x (hQ₁_sub hx)
      have hQ₁_emp : Q₁ ∩ {x | intToReal c_int ⬝ᵥ x ≤ (t_int : ℝ) - 1} = ∅ :=
        Set.eq_empty_of_subset (Set.inter_subset_inter_left _ hQ₁_sub) hemp_sub
      have hQ₂_lt : ∀ x ∈ Q₂, intToReal c_int ⬝ᵥ x < (t_int : ℝ) + 1 :=
        fun x hx ↦ hlt_all x (hQ₂_sub hx)
      have hQ₂_emp : Q₂ ∩ {x | intToReal c_int ⬝ᵥ x ≤ (t_int : ℝ) - 1} = ∅ :=
        Set.eq_empty_of_subset (Set.inter_subset_inter_left _ hQ₂_sub) hemp_sub
      set Q₁' := cgCutList Q₁ [c_int, -c_int]
      set Q₂' := Q₂ ∩ hyperplane c t
      have hQ₁'_cpt : IsCompact Q₁' := isCompact_cgCutList hQ₁_cpt [c_int, -c_int]
      have hQ₁'_sub : Q₁' ⊆ K ∩ subPolyhedron S ∩ V' := by
        intro x hx
        rcases cgCut_pair_subset_hyperplane hQ₁_cpt hQ₁_lt hQ₁_emp hx with ⟨hxQ₁, hx_hyp⟩
        rcases hQ₁_sub hxQ₁ with ⟨hxKP', hxV⟩
        exact ⟨hxKP', hxV, hx_hyp⟩
      have hQ₂'_sub : Q₂' ⊆ K ∩ subPolyhedron S ∩ V' := by
        rintro x ⟨hxQ₂, hx_hyp⟩
        rcases hQ₂_sub hxQ₂ with ⟨hxKP', hxV⟩
        exact ⟨hxKP', hxV, hx_hyp⟩
      obtain ⟨hlen_ih, hcg_ih, htree_ih⟩ :=
        ih (affDimBound V' W') hlt_dim V' W' (sub_mem_ker_inter hVW c t) rfl
          Q₁' Q₂' hQ₁'_cpt hQ₁'_sub hQ₂'_sub
      refine ⟨?_, ?_, ?_⟩
      · exact (List.length_cons ..).symm ▸ Nat.succ_le_of_lt (lt_of_le_of_lt hlen_ih hlt_dim)
      · simpa only [List.flatMap_cons, cgCutList_append] using hcg_ih
      · simp only [List.map_cons, pairsToBranchingTree]
        exact step_pair_branching_valid hQ₂_lt hQ₂_emp htree_ih
    · simp only [hex, ↓reduceDIte, List.length_nil, Nat.zero_le, List.flatMap_nil, cgCutList_nil,
        List.map_nil, pairsToBranchingTree, true_and]
      have hKPV_emp : K ∩ subPolyhedron S ∩ V = ∅ := by
        by_cases hV_emp : V = ∅
        · simp [hV_emp]
        · rcases exists_perturbedPolyhedron_inter_eq_empty hK_cpt hK_conv
            (A.map Int.cast) (fun i ↦ (b i : ℝ)) hdisj (activeEps S V) with hpert_emp | ⟨j, hj⟩
          · refine Set.eq_empty_of_subset ?_ hpert_emp
            intro x hx
            exact ⟨hx.1.1, inter_subPolyhedron_subset_perturbedPolyhedron hK_ball hS V hx⟩
          · exfalso
            apply hex
            refine ⟨hV_emp, j, (hS j).1, ?_⟩
            have hj_pos : 0 < (S j).gamma (maxPrefixIdx (S j) (hS j).1 V) := by
              simpa [activeEps_eq hS V j] using hj.1
            exact ⟨maxPrefixIdx_lt_of_gamma_pos (hS j) V hj_pos, hj_pos, hj.2⟩
      exact ⟨Set.eq_empty_of_subset hQ₁_sub hKPV_emp, Set.eq_empty_of_subset hQ₂_sub hKPV_emp⟩

/-- Number of paired Chvátal–Gomory cut steps generated by `genCGCutSteps` is at most $n + 1$. -/
theorem length_genCGCutSteps_le {m n R N M : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hdisj : K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)) = ∅)
    {S : Fin m → SubSeq n} (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i)) :
    (genCGCutSteps K A b S).length ≤ n + 1 := by
  have hK_P'_cpt : IsCompact (K ∩ subPolyhedron S) :=
    hK_cpt.inter_right (isClosed_subPolyhedron S)
  have hsub : K ∩ subPolyhedron S ⊆ K ∩ subPolyhedron S ∩ Set.univ :=
    fun x hx ↦ ⟨hx, trivial⟩
  have hspec := genCGCutStepsAux_spec hK_cpt hK_conv hK_ball hdisj hS
    (affDimBound (Set.univ : Set (Fin n → ℝ)) ⊤) Set.univ ⊤
    (fun _ _ _ _ ↦ Submodule.mem_top) rfl
    (K ∩ subPolyhedron S) (K ∩ subPolyhedron S) hK_P'_cpt hsub hsub
  exact hspec.1.trans (affDimBound_univ_le n)

/-- Length of `genCGCuts K A b S` equals `2 * (genCGCutSteps K A b S).length`. -/
lemma length_genCGCuts {m n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (S : Fin m → SubSeq n) :
    (genCGCuts K A b S).length = 2 * (genCGCutSteps K A b S).length := by
  rw [genCGCuts_def]
  induction genCGCutSteps K A b S with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega

/-- Applying the paired Chvátal–Gomory cut sequence `genCGCuts K A b S` to `K ∩ subPolyhedron S`
derives the empty set. -/
theorem cgCutList_genCGCuts_eq_empty {m n R N M : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hdisj : K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)) = ∅)
    {S : Fin m → SubSeq n} (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i)) :
    cgCutList (K ∩ subPolyhedron S) (genCGCuts K A b S) = ∅ := by
  have hK_P'_cpt : IsCompact (K ∩ subPolyhedron S) :=
    hK_cpt.inter_right (isClosed_subPolyhedron S)
  have hsub : K ∩ subPolyhedron S ⊆ K ∩ subPolyhedron S ∩ Set.univ :=
    fun x hx ↦ ⟨hx, trivial⟩
  exact (genCGCutStepsAux_spec hK_cpt hK_conv hK_ball hdisj hS
    (affDimBound (Set.univ : Set (Fin n → ℝ)) ⊤) Set.univ ⊤
    (fun _ _ _ _ ↦ Submodule.mem_top) rfl
    (K ∩ subPolyhedron S) (K ∩ subPolyhedron S) hK_P'_cpt hsub hsub).2.1

private lemma finRange_flatMap_getElem {α β : Type*} (xs : List α) (f : α → List β) :
    (List.finRange xs.length).flatMap (fun r : Fin xs.length ↦ f xs[r]) = xs.flatMap f := by
  have hmap : (List.finRange xs.length).map (fun r : Fin xs.length ↦ xs[r]) = xs :=
    List.ext_getElem (by simp) (fun i h1 h2 ↦ by simp)
  rw [← List.flatMap_map (fun r : Fin xs.length ↦ xs[r]) f, hmap]

/-- Existence of at most $2(n + 1)$ paired Chvátal–Gomory cuts from valid substitution sequences
deriving `cgCutList (K ∩ P') L = ∅`. -/
theorem exists_cgCutList_subSeq_eq_empty {m n R N M : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hdisj : K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)) = ∅)
    {S : Fin m → SubSeq n} (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i)) :
    let P' := polyhedronSet (Matrix.of fun i j ↦ ((S i).a' j : ℝ)) (fun i ↦ ((S i).b' : ℝ))
    ∃ (l : ℕ) (_ : l ≤ n + 1) (jSeq : Fin l → Fin m)
      (pSeq : ∀ r : Fin l, Fin (S (jSeq r)).k),
      (∀ r : Fin l, (pSeq r).1 + 1 < (S (jSeq r)).k) ∧
      let L := (List.finRange l).flatMap
        (fun r ↦ [(S (jSeq r)).aSeq (pSeq r), -(S (jSeq r)).aSeq (pSeq r)])
      L.length = 2 * l ∧ L.length ≤ 2 * (n + 1) ∧ cgCutList (K ∩ P') L = ∅ := by
  dsimp only
  set steps := genCGCutSteps K A b S
  have hl : steps.length ≤ n + 1 :=
    length_genCGCutSteps_le hK_cpt hK_conv hK_ball hdisj hS
  let jSeq : Fin steps.length → Fin m := fun r ↦ steps[r].1
  let pSeq : ∀ r : Fin steps.length, Fin (S (jSeq r)).k := fun r ↦ steps[r].2.1
  refine ⟨steps.length, hl, jSeq, pSeq, fun r ↦ steps[r].2.2, ?_⟩
  have hL_eq : (List.finRange steps.length).flatMap
      (fun r ↦ [(S (jSeq r)).aSeq (pSeq r), -(S (jSeq r)).aSeq (pSeq r)]) =
      genCGCuts K A b S :=
    finRange_flatMap_getElem steps (fun s ↦ [(S s.1).aSeq s.2.1, -(S s.1).aSeq s.2.1])
  change _ ∧ _ ∧ _
  rw [hL_eq, ← subPolyhedron_def S]
  have hlen : (genCGCuts K A b S).length = 2 * steps.length := length_genCGCuts K A b S
  exact ⟨hlen, by omega, cgCutList_genCGCuts_eq_empty hK_cpt hK_conv hK_ball hdisj hS⟩

/-- `trimLeafBranchingTree K A b S` is a valid branching proof for `K ∩ subPolyhedron S`. -/
theorem isProofFor_trimLeafBranchingTree {m n R N M : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hdisj : K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)) = ∅)
    {S : Fin m → SubSeq n} (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i)) :
    (trimLeafBranchingTree K A b S).IsProofFor (K ∩ subPolyhedron S) := by
  have hK_P'_cpt : IsCompact (K ∩ subPolyhedron S) :=
    hK_cpt.inter_right (isClosed_subPolyhedron S)
  have hsub : K ∩ subPolyhedron S ⊆ K ∩ subPolyhedron S ∩ Set.univ :=
    fun x hx ↦ ⟨hx, trivial⟩
  exact (genCGCutStepsAux_spec hK_cpt hK_conv hK_ball hdisj hS
    (affDimBound (Set.univ : Set (Fin n → ℝ)) ⊤) Set.univ ⊤
    (fun _ _ _ _ ↦ Submodule.mem_top) rfl
    (K ∩ subPolyhedron S) (K ∩ subPolyhedron S) hK_P'_cpt hsub hsub).2.2

/-- Node-count bound `(trimLeafBranchingTree K A b S).size ≤ 4 * (n + 1) + 1`. -/
theorem size_trimLeafBranchingTree_le {m n R N M : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hdisj : K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)) = ∅)
    {S : Fin m → SubSeq n} (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i)) :
    (trimLeafBranchingTree K A b S).size ≤ 4 * (n + 1) + 1 := by
  have hl := length_genCGCutSteps_le hK_cpt hK_conv hK_ball hdisj hS
  rw [trimLeafBranchingTree_def, size_pairsToBranchingTree, List.length_map]
  omega

/-- Every edge label `(a_e, b_e)` of `trimLeafBranchingTree K A b S` satisfies
`intLinfNorm a_e ≤ 11 * n * N ^ n` and `b_e.natAbs ≤ R * (11 * n * N ^ n) + 2`. -/
theorem edgeLabels_trimLeafBranchingTree_bounds {m n R N M : ℕ} (K : Set (Fin n → ℝ))
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {S : Fin m → SubSeq n} (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i)) :
    ∀ e ∈ (trimLeafBranchingTree K A b S).edgeLabels,
      intLinfNorm e.1 ≤ 11 * n * N ^ n ∧ e.2.natAbs ≤ R * (11 * n * N ^ n) + 2 := by
  rw [trimLeafBranchingTree_def]
  have hpair_bounds : ∀ p ∈ (genCGCutSteps K A b S).map
      (fun s ↦ ((S s.1).aSeq s.2.1, (S s.1).bSeq s.2.1)),
      intLinfNorm p.1 ≤ 11 * n * N ^ n ∧ p.2.natAbs ≤ R * (11 * n * N ^ n) + 1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
    have ha := (hS s.1).2.2.2.2.2.2.1 s.2.1
    have hb := (hS s.1).2.2.2.2.2.2.2.1 s.2.1
    exact ⟨ha, hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left R ha) 1)⟩
  exact edgeLabels_pairsToBranchingTree_bounds hpair_bounds

/-- Packaged existence of a bounded-weight leaf-trimming branching proof for `K ∩ P'`. -/
theorem exists_trimLeafBranchingTree {m n R N M : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hdisj : K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)) = ∅)
    {S : Fin m → SubSeq n} (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i)) :
    let P' := polyhedronSet (Matrix.of fun i j ↦ ((S i).a' j : ℝ)) (fun i ↦ ((S i).b' : ℝ))
    ∃ T_leaf : BranchingTree n,
      T_leaf.IsProofFor (K ∩ P') ∧
      T_leaf.size ≤ 4 * (n + 1) + 1 ∧
      ∀ e ∈ T_leaf.edgeLabels,
        intLinfNorm e.1 ≤ 11 * n * N ^ n ∧ e.2.natAbs ≤ R * (11 * n * N ^ n) + 2 := by
  dsimp only
  rw [← subPolyhedron_def S]
  exact ⟨trimLeafBranchingTree K A b S,
    isProofFor_trimLeafBranchingTree hK_cpt hK_conv hK_ball hdisj hS,
    size_trimLeafBranchingTree_le hK_cpt hK_conv hK_ball hdisj hS,
    edgeLabels_trimLeafBranchingTree_bounds K hS⟩

end GenCGCutsAndLeafTrimming

/-! ### Two-dimensional non-vacuity check on `unitHalfBoxFinTwo` -/

section NonVacuity

/-- The integer-free square `unitHalfBoxFinTwo` $= [1/4, 3/4]^2 \subseteq \mathbb{R}^2$ is
nonempty. -/
lemma unitHalfBoxFinTwo_nonempty : unitHalfBoxFinTwo.Nonempty :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num⟩

/-- Concrete two-dimensional instantiation of `exists_cgCutList_subSeq_eq_empty` and
`trimLeafBranchingTree` on the nonempty compact convex body `unitHalfBoxFinTwo` $\subseteq 2
\mathbb{B}_1^2$ and the disjoint integer polyhedron $\{x \in \mathbb{R}^2 : x_0 \le 0\}$ using
`longToShort` substitution sequences at precision $R = 2, N = 40, M = 40^4$. -/
theorem unitHalfBoxTrimLeaf_nonvacuity :
    let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let b : Fin 1 → ℤ := fun _ ↦ 0
    let S : Fin 1 → SubSeq 2 := fun i ↦ longToShort 2 40 (40 ^ 4) (A i) (b i)
    unitHalfBoxFinTwo.Nonempty ∧
    cgCutList (unitHalfBoxFinTwo ∩ subPolyhedron S)
      (genCGCuts unitHalfBoxFinTwo A b S) = ∅ ∧
    (trimLeafBranchingTree unitHalfBoxFinTwo A b S).IsProofFor
      (unitHalfBoxFinTwo ∩ subPolyhedron S) ∧
    (trimLeafBranchingTree unitHalfBoxFinTwo A b S).size ≤ 13 := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let b : Fin 1 → ℤ := fun _ ↦ 0
  let S : Fin 1 → SubSeq 2 := fun i ↦ longToShort 2 40 (40 ^ 4) (A i) (b i)
  have hpi : unitHalfBoxFinTwo =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    ext x
    exact ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i trivial⟩
  have hK_cpt : IsCompact unitHalfBoxFinTwo := by
    rw [hpi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_conv : Convex ℝ unitHalfBoxFinTwo := by
    rw [hpi]
    exact convex_pi fun _ _ ↦ convex_Icc (1 / 4 : ℝ) (3 / 4)
  have hK_ball : unitHalfBoxFinTwo ⊆ l1Ball 2 (2 : ℝ) := by
    intro x hx
    rw [mem_l1Ball_iff, realL1Norm_def, Fin.sum_univ_two]
    have h0 := hx 0
    have h1 := hx 1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have hdisj : unitHalfBoxFinTwo ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hxP
    have h0 := (hx 0).1
    have hle := hxP 0
    simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply] at hle
    norm_num at hle
    linarith
  have hS : ∀ i : Fin 1, IsValidSubSeq 2 40 (40 ^ 4) (A i) (b i) (S i) :=
    fun i ↦ isValidSubSeq_longToShort (by decide) (by decide) (by decide) (by decide) (A i) (b i)
  exact ⟨unitHalfBoxFinTwo_nonempty,
    cgCutList_genCGCuts_eq_empty hK_cpt hK_conv hK_ball hdisj hS,
    isProofFor_trimLeafBranchingTree hK_cpt hK_conv hK_ball hdisj hS,
    size_trimLeafBranchingTree_le hK_cpt hK_conv hK_ball hdisj hS⟩

end NonVacuity

end Papers.arxiv_2006_04124
