module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazar Emirov, Cheng Cheng, Qiyu Sun, Zhihua
   Qu, "Distributed algorithms to determine eigenvectors of matrices on spatially distributed
   networks", arXiv:2011.11223 (v1), https://arxiv.org/abs/2011.11223v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Geodesic Neighborhoods, Geodesic-Width, and Diagonal Preconditioning on Graphs

This module formalizes the foundational graph-metric and matrix-preconditioning definitions from
Sections 1 and 2 of Nazar Emirov, Cheng Cheng, Qiyu Sun, and Zhihua Qu, *"Distributed algorithms to
determine eigenvectors of matrices on spatially distributed networks"* (`arXiv:2011.11223v1`),
together with the Schur-test positive-semidefiniteness inequality $\mathbf{Q}^2 - \mathbf{A}^*
\mathbf{A} \succeq 0$ underlying convergence of the preconditioned gradient descent algorithm.

## Main declarations

- `Papers.arxiv_2011_11223.hopBall`: the closed $s$-hop neighborhood $B(i, s)$ of a vertex
  $i \in V$ in a finite simple graph $\mathcal{G} = (V, E)$, built on `SimpleGraph.metricBall`.
- `Papers.arxiv_2011_11223.HasGeodesicWidthLe`, `Papers.arxiv_2011_11223.geodesicWidth`:
  bounded geodesic-width predicate and exact geodesic-width $\omega(\mathbf{A})$ of a matrix
  $\mathbf{A}$ on a connected finite simple graph $\mathcal{G}$.
- `Papers.arxiv_2011_11223.precondDiag`, `Papers.arxiv_2011_11223.precondMatrix`,
  `Papers.arxiv_2011_11223.precondMatrixC`: the diagonal preconditioning matrix
  $\mathbf{P}_{\mathbf{A}}$ defined via $\omega(\mathbf{A})$-hop row and column $\ell^1$ maxima.
- `Papers.arxiv_2011_11223.posSemidef_sq_sub_conjTranspose_mul_self`: proof that if
  $\mathbf{Q} - \mathbf{P}_{\mathbf{A}} \succeq 0$ for a diagonal matrix $\mathbf{Q}$, then
  $\mathbf{Q}^2 - \mathbf{A}^* \mathbf{A} \succeq 0$.

## Source correspondence

- Section 1 (`EigenvaluesArXiv3.tex`, lines 133–136): geodesic-width $\omega(\mathbf{A})$
  (`HasGeodesicWidthLe`, `geodesicWidth`).
- Section 2 (`EigenvaluesArXiv3.tex`, line 160): $s$-hop neighbor sets $B(i, s)$ (`hopBall`).
- Section 2 (`EigenvaluesArXiv3.tex`, ): diagonal preconditioning matrix
  $\mathbf{P}_{\mathbf{A}}$ (`precondDiag`, `precondMatrix`, `precondMatrixC`).
- Section 2 & Appendix A (`EigenvaluesArXiv3.tex`, , line 768):
  positive semidefiniteness of $\mathbf{Q}^2 - \mathbf{A}^* \mathbf{A}$
  (`posSemidef_sq_sub_conjTranspose_mul_self`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2011_11223

/-! ### 1. Closed $s$-Hop Neighborhoods on Finite Graphs -/

section HopBall

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The finite set $B(i, s) = \{j \in V \mid \rho(j, i) \le s\}$ of $s$-hop neighbors of `i` in
`G`, defined via `SimpleGraph.metricBall` so unreachable pairs have extended distance `⊤`. -/
noncomputable def hopBall (i : V) (s : ℕ) : Finset V :=
  @Finset.filter V (fun j ↦ j ∈ G.metricBall i s)
    (fun j ↦ Classical.propDecidable (j ∈ G.metricBall i s)) Finset.univ

/-- Definitional expansion of `hopBall`. -/
theorem hopBall_def (i : V) (s : ℕ) :
    hopBall G i s =
      @Finset.filter V (fun j ↦ j ∈ G.metricBall i s)
        (fun j ↦ Classical.propDecidable (j ∈ G.metricBall i s)) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_hopBall_iff {i j : V} {s : ℕ} :
    j ∈ hopBall G i s ↔ G.edist i j ≤ s := by
  classical
  simp [hopBall]

/-- Symmetry of membership in `s`-hop neighborhoods (`j ∈ B(i, s) ↔ i ∈ B(j, s)`). -/
theorem mem_hopBall_comm {i j : V} {s : ℕ} :
    j ∈ hopBall G i s ↔ i ∈ hopBall G j s := by
  simp only [mem_hopBall_iff, G.edist_comm]

/-- On a connected graph, `j ∈ hopBall G i s` is equivalent to `G.dist j i ≤ s`. -/
theorem mem_hopBall_iff_dist (hG : G.Connected) {i j : V} {s : ℕ} :
    j ∈ hopBall G i s ↔ G.dist j i ≤ s := by
  rw [mem_hopBall_iff, G.edist_comm, ← (hG j i).coe_dist_eq_edist, Nat.cast_le]

/-- Every vertex belongs to its own `s`-hop neighborhood for any `s : ℕ`. -/
theorem self_mem_hopBall (i : V) (s : ℕ) : i ∈ hopBall G i s := by
  simp

/-- The `s`-hop neighborhood of `i` is always nonempty. -/
theorem hopBall_nonempty (i : V) (s : ℕ) : (hopBall G i s).Nonempty :=
  ⟨i, self_mem_hopBall G i s⟩

/-- The `0`-hop neighborhood of `i` is the singleton `{i}`. -/
@[simp]
theorem hopBall_zero (i : V) : hopBall G i 0 = {i} := by
  ext j
  simp only [mem_hopBall_iff, CharP.cast_eq_zero, nonpos_iff_eq_zero, G.edist_eq_zero_iff,
    Finset.mem_singleton, eq_comm]

/-- Closed `s`-hop neighborhoods are monotone in the radius `s`. -/
theorem hopBall_mono {i : V} {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    hopBall G i s₁ ⊆ hopBall G i s₂ := by
  intro j hj
  rw [mem_hopBall_iff] at hj ⊢
  exact hj.trans (Nat.cast_le.mpr h)

/-- The `1`-hop neighborhood of `i` equals `insert i (G.neighborFinset i)`. -/
theorem hopBall_one_eq_insert_neighborFinset [DecidableEq V] [DecidableRel G.Adj] (i : V) :
    hopBall G i 1 = insert i (G.neighborFinset i) := by
  ext j
  rw [mem_hopBall_iff, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  rw [show ((1 : ℕ) : ℕ∞) = 1 from rfl, G.edist_le_one_iff_adj_or_eq, G.adj_comm, eq_comm, or_comm]

/-- Characterization of `(s + 1)`-hop neighbors via `1`-hop steps from `s`-hop neighbors. -/
theorem mem_hopBall_succ_iff {i j : V} {s : ℕ} :
    j ∈ hopBall G i (s + 1) ↔ ∃ k ∈ hopBall G i 1, j ∈ hopBall G k s := by
  rw [mem_hopBall_iff, ← SimpleGraph.mem_metricBall_iff]
  constructor
  · intro hj
    obtain ⟨p, hp⟩ := (G.mem_metricBall_iff_exists_walk).mp hj
    cases p with
    | nil =>
      exact ⟨i, self_mem_hopBall G i 1, self_mem_hopBall G i s⟩
    | @cons _ k _ hik q =>
      refine ⟨k, ?_, ?_⟩
      · rw [mem_hopBall_iff]
        exact hik.toWalk.edist_le
      · rw [mem_hopBall_iff]
        have hlen : q.length ≤ s := by
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega
        exact q.edist_le.trans (Nat.cast_le.mpr hlen)
  · rintro ⟨k, hik, hkj⟩
    rw [mem_hopBall_iff] at hik hkj
    rw [SimpleGraph.mem_metricBall_iff]
    calc G.edist i j ≤ G.edist i k + G.edist k j := G.edist_triangle
      _ ≤ (1 : ℕ∞) + s := add_le_add hik hkj
      _ = ((s + 1 : ℕ) : ℕ∞) := by push_cast; ring

end HopBall

/-! ### 2. Geodesic-Width of Matrices on Graphs -/

section GeodesicWidth

variable {V α : Type*}

/-- A matrix `A : Matrix V V α` has geodesic-width at most `L` on `G` if `A i j = 0` whenever the
geodesic distance between `i` and `j` strictly exceeds `L`. -/
def HasGeodesicWidthLe [Zero α] (G : SimpleGraph V) (A : Matrix V V α) (L : ℕ) : Prop :=
  ∀ i j : V, (L : ℕ∞) < G.edist i j → A i j = 0

/-- Definitional unfolding of `HasGeodesicWidthLe`. -/
theorem hasGeodesicWidthLe_def [Zero α] (G : SimpleGraph V) (A : Matrix V V α) (L : ℕ) :
    HasGeodesicWidthLe G A L ↔ ∀ i j : V, (L : ℕ∞) < G.edist i j → A i j = 0 :=
  Iff.rfl

/-- Simplification equivalence for `HasGeodesicWidthLe`. -/
@[simp, grind =]
theorem hasGeodesicWidthLe_iff [Zero α] {G : SimpleGraph V} {A : Matrix V V α} {L : ℕ} :
    HasGeodesicWidthLe G A L ↔ ∀ i j : V, (L : ℕ∞) < G.edist i j → A i j = 0 :=
  Iff.rfl

/-- On a connected graph, `HasGeodesicWidthLe G A L` is equivalent to `L < G.dist i j → A i j = 0`.
-/
theorem hasGeodesicWidthLe_iff_dist {G : SimpleGraph V} (hG : G.Connected) [Zero α]
    (A : Matrix V V α) (L : ℕ) :
    HasGeodesicWidthLe G A L ↔ ∀ i j : V, L < G.dist i j → A i j = 0 := by
  refine forall₂_congr fun i j ↦ ?_
  rw [← (hG i j).coe_dist_eq_edist, Nat.cast_lt]

/-- Monotonicity of `HasGeodesicWidthLe` in the width bound `L`. -/
theorem HasGeodesicWidthLe.mono [Zero α] {G : SimpleGraph V} {A : Matrix V V α} {L₁ L₂ : ℕ}
    (hA : HasGeodesicWidthLe G A L₁) (hL : L₁ ≤ L₂) :
    HasGeodesicWidthLe G A L₂ :=
  fun i j hij ↦ hA i j (lt_of_le_of_lt (Nat.cast_le.mpr hL) hij)

/-- Every matrix on a finite connected graph has geodesic-width at most `Fintype.card V`. -/
theorem exists_hasGeodesicWidthLe [Finite V] [Zero α] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V α) :
    ∃ L : ℕ, HasGeodesicWidthLe G A L := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨Fintype.card V, fun i j hij ↦ False.elim ?_⟩
  obtain ⟨p⟩ := hG i j
  have hle : G.edist i j ≤ p.bypass.length := p.bypass.edist_le
  have hlt : p.bypass.length < Fintype.card V := p.bypass_isPath.length_lt
  have hcard : G.edist i j < Fintype.card V := lt_of_le_of_lt hle (Nat.cast_lt.mpr hlt)
  exact absurd hij (not_lt_of_gt hcard)

/-- The zero matrix has geodesic-width at most `0`. -/
theorem hasGeodesicWidthLe_zero [Zero α] (G : SimpleGraph V) :
    HasGeodesicWidthLe G (0 : Matrix V V α) 0 :=
  fun _ _ _ ↦ rfl

/-- The identity matrix has geodesic-width at most `0`. -/
theorem hasGeodesicWidthLe_one [DecidableEq V] [MulZeroOneClass α] (G : SimpleGraph V) :
    HasGeodesicWidthLe G (1 : Matrix V V α) 0 := by
  intro i j hij
  have hne : i ≠ j := by
    rintro rfl
    simp at hij
  exact Matrix.one_apply_ne hne

/-- Geodesic-width bound is closed under addition. -/
theorem HasGeodesicWidthLe.add [AddZeroClass α] {G : SimpleGraph V} {A B : Matrix V V α}
    {L : ℕ} (hA : HasGeodesicWidthLe G A L) (hB : HasGeodesicWidthLe G B L) :
    HasGeodesicWidthLe G (A + B) L := by
  intro i j hij
  simp [hA i j hij, hB i j hij]

/-- Geodesic-width bound is closed under negation. -/
theorem HasGeodesicWidthLe.neg [SubtractionMonoid α] {G : SimpleGraph V} {A : Matrix V V α}
    {L : ℕ} (hA : HasGeodesicWidthLe G A L) :
    HasGeodesicWidthLe G (-A) L := by
  intro i j hij
  simp [hA i j hij]

/-- Geodesic-width bound is closed under subtraction. -/
theorem HasGeodesicWidthLe.sub [SubtractionMonoid α] {G : SimpleGraph V} {A B : Matrix V V α}
    {L : ℕ} (hA : HasGeodesicWidthLe G A L) (hB : HasGeodesicWidthLe G B L) :
    HasGeodesicWidthLe G (A - B) L := by
  intro i j hij
  simp [hA i j hij, hB i j hij]

/-- Geodesic-width bound is closed under scalar multiplication. -/
theorem HasGeodesicWidthLe.smul {R : Type*} [Zero α] [SMulZeroClass R α] {G : SimpleGraph V}
    (c : R) {A : Matrix V V α} {L : ℕ} (hA : HasGeodesicWidthLe G A L) :
    HasGeodesicWidthLe G (c • A) L := by
  intro i j hij
  simp [hA i j hij]

/-- Geodesic-width bound is preserved under conjugate transpose. -/
theorem HasGeodesicWidthLe.conjTranspose [NonUnitalNonAssocSemiring α] [StarRing α]
    {G : SimpleGraph V} {A : Matrix V V α} {L : ℕ} (hA : HasGeodesicWidthLe G A L) :
    HasGeodesicWidthLe G Aᴴ L := by
  intro i j hij
  rw [Matrix.conjTranspose_apply]
  rw [G.edist_comm] at hij
  simp [hA j i hij]

/-- Geodesic-width bound is subadditive under matrix multiplication on finite graphs. -/
theorem HasGeodesicWidthLe.mul [Fintype V] [NonUnitalNonAssocSemiring α] {G : SimpleGraph V}
    {A B : Matrix V V α} {L₁ L₂ : ℕ}
    (hA : HasGeodesicWidthLe G A L₁) (hB : HasGeodesicWidthLe G B L₂) :
    HasGeodesicWidthLe G (A * B) (L₁ + L₂) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : (L₁ : ℕ∞) < G.edist i k
  · simp [hA i k hik]
  · have hik_le : G.edist i k ≤ L₁ := le_of_not_gt hik
    have hkj : (L₂ : ℕ∞) < G.edist k j := by
      by_contra hkj_le
      have hkj' : G.edist k j ≤ L₂ := le_of_not_gt hkj_le
      have htri : G.edist i j ≤ ((L₁ + L₂ : ℕ) : ℕ∞) := by
        calc G.edist i j ≤ G.edist i k + G.edist k j := G.edist_triangle
          _ ≤ (L₁ : ℕ∞) + L₂ := add_le_add hik_le hkj'
          _ = ((L₁ + L₂ : ℕ) : ℕ∞) := by push_cast; rfl
      exact not_lt_of_ge htri hij
    simp [hB k j hkj]

/-- Geodesic-width bound for matrix powers. -/
theorem HasGeodesicWidthLe.pow [Fintype V] [DecidableEq V] [Semiring α] {G : SimpleGraph V}
    {A : Matrix V V α} {L : ℕ} (hA : HasGeodesicWidthLe G A L) (m : ℕ) :
    HasGeodesicWidthLe G (A ^ m) (m * L) := by
  induction m with
  | zero =>
    simpa using (hasGeodesicWidthLe_one G : HasGeodesicWidthLe G (1 : Matrix V V α) 0)
  | succ m ihm =>
    rw [pow_succ, Nat.succ_mul]
    exact ihm.mul hA

/-- Shifting a matrix by a scalar multiple of the identity preserves geodesic-width bounds. -/
theorem hasGeodesicWidthLe_sub_smul_one_iff [DecidableEq V] [Ring α] (G : SimpleGraph V)
    (H : Matrix V V α) (lam : α) (L : ℕ) :
    HasGeodesicWidthLe G (H - lam • (1 : Matrix V V α)) L ↔ HasGeodesicWidthLe G H L := by
  refine ⟨fun h i j hij ↦ ?_,
    fun h ↦ h.sub (((hasGeodesicWidthLe_one G).smul lam).mono (Nat.zero_le L))⟩
  have hij0 := h i j hij
  have hne : i ≠ j := by
    rintro rfl
    simp at hij
  simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne] using hij0

/-- The geodesic-width $\omega(\mathbf{A})$ of a matrix `A` on a finite connected graph `G`,
defined as the smallest nonnegative integer `s` such that `A i j = 0` whenever `ρ(i, j) > s`. -/
noncomputable def geodesicWidth [Fintype V] [Zero α] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V α) : ℕ :=
  @Nat.find (fun L ↦ HasGeodesicWidthLe G A L)
    (fun L ↦ Classical.propDecidable (HasGeodesicWidthLe G A L))
    (exists_hasGeodesicWidthLe hG A)

/-- Definitional characterization of `geodesicWidth`: `A` has geodesic-width at most
`geodesicWidth hG A`. -/
theorem hasGeodesicWidthLe_geodesicWidth [Fintype V] [Zero α] {G : SimpleGraph V}
    (hG : G.Connected) (A : Matrix V V α) :
    HasGeodesicWidthLe G A (geodesicWidth hG A) :=
  @Nat.find_spec (fun L ↦ HasGeodesicWidthLe G A L)
    (fun L ↦ Classical.propDecidable (HasGeodesicWidthLe G A L))
    (exists_hasGeodesicWidthLe hG A)

/-- Minimality of `geodesicWidth`: if `HasGeodesicWidthLe G A L`, then `geodesicWidth hG A ≤ L`. -/
theorem geodesicWidth_le [Fintype V] [Zero α] {G : SimpleGraph V} (hG : G.Connected)
    {A : Matrix V V α} {L : ℕ} (h : HasGeodesicWidthLe G A L) :
    geodesicWidth hG A ≤ L :=
  @Nat.find_min' (fun L ↦ HasGeodesicWidthLe G A L)
    (fun L ↦ Classical.propDecidable (HasGeodesicWidthLe G A L))
    (exists_hasGeodesicWidthLe hG A) L h

/-- Off-support entries vanish: if `j ∉ hopBall G i L` and `HasGeodesicWidthLe G A L`, then
`A i j = 0`. -/
theorem eq_zero_of_not_mem_hopBall [Fintype V] [Zero α] {G : SimpleGraph V}
    {A : Matrix V V α} {L : ℕ} (hA : HasGeodesicWidthLe G A L)
    {i j : V} (hj : j ∉ hopBall G i L) :
    A i j = 0 := by
  rw [mem_hopBall_iff, not_le] at hj
  exact hA i j hj

/-- Column off-support entries vanish: if `j ∉ hopBall G i L` and `HasGeodesicWidthLe G A L`,
then `A j i = 0`. -/
theorem eq_zero_of_not_mem_hopBall_col [Fintype V] [Zero α] {G : SimpleGraph V}
    {A : Matrix V V α} {L : ℕ} (hA : HasGeodesicWidthLe G A L)
    {i j : V} (hj : j ∉ hopBall G i L) :
    A j i = 0 := by
  rw [mem_hopBall_comm] at hj
  exact eq_zero_of_not_mem_hopBall hA hj

/-- Shifting by `lam • 1` leaves `geodesicWidth` unchanged. -/
@[simp]
theorem geodesicWidth_sub_smul_one [Fintype V] [DecidableEq V] [Ring α] {G : SimpleGraph V}
    (hG : G.Connected) (H : Matrix V V α) (lam : α) :
    geodesicWidth hG (H - lam • (1 : Matrix V V α)) = geodesicWidth hG H := by
  apply le_antisymm
  · exact geodesicWidth_le hG
      ((hasGeodesicWidthLe_sub_smul_one_iff G H lam _).mpr (hasGeodesicWidthLe_geodesicWidth hG H))
  · exact geodesicWidth_le hG
      ((hasGeodesicWidthLe_sub_smul_one_iff G H lam _).mp
        (hasGeodesicWidthLe_geodesicWidth hG (H - lam • 1)))

/-- Subtracting `H` from `lam • 1` leaves `geodesicWidth` unchanged. -/
@[simp]
theorem geodesicWidth_smul_one_sub [Fintype V] [DecidableEq V] [Ring α] {G : SimpleGraph V}
    (hG : G.Connected) (H : Matrix V V α) (lam : α) :
    geodesicWidth hG (lam • (1 : Matrix V V α) - H) = geodesicWidth hG H := by
  have h1 : HasGeodesicWidthLe G (-(H - lam • (1 : Matrix V V α)))
      (geodesicWidth hG (H - lam • (1 : Matrix V V α))) :=
    (hasGeodesicWidthLe_geodesicWidth hG (H - lam • 1)).neg
  have h2 : HasGeodesicWidthLe G (-(lam • (1 : Matrix V V α) - H))
      (geodesicWidth hG (lam • (1 : Matrix V V α) - H)) :=
    (hasGeodesicWidthLe_geodesicWidth hG (lam • 1 - H)).neg
  rw [show -(H - lam • (1 : Matrix V V α)) = lam • 1 - H by abel] at h1
  rw [show -(lam • (1 : Matrix V V α) - H) = H - lam • 1 by abel] at h2
  apply le_antisymm
  · exact (geodesicWidth_le hG h1).trans_eq (geodesicWidth_sub_smul_one hG H lam)
  · rw [← geodesicWidth_sub_smul_one hG H lam]
    exact geodesicWidth_le hG h2

end GeodesicWidth

/-! ### 3. Diagonal Preconditioning Matrix $\mathbf{P}_{\mathbf{A}}$ and Schur Inequality -/

section Preconditioner

variable {V 𝕜 : Type*} [Fintype V] [RCLike 𝕜] (G : SimpleGraph V)

/-- Diagonal entry $P_{\mathbf{A}}(i, i)$ at radius `w`:
$$\max_{k \in B(i, w)} \max\Big(\sum_{j \in B(k, w)} |A(j, k)|,
  \sum_{j \in B(k, w)} |A(k, j)|\Big).$$ -/
noncomputable def precondDiag (A : Matrix V V 𝕜) (w : ℕ) (i : V) : ℝ :=
  (hopBall G i w).sup' (hopBall_nonempty G i w) fun k ↦
    max (∑ j ∈ hopBall G k w, ‖A j k‖) (∑ j ∈ hopBall G k w, ‖A k j‖)

/-- Definitional expansion of `precondDiag`. -/
theorem precondDiag_def (A : Matrix V V 𝕜) (w : ℕ) (i : V) :
    precondDiag G A w i =
      (hopBall G i w).sup' (hopBall_nonempty G i w) fun k ↦
        max (∑ j ∈ hopBall G k w, ‖A j k‖) (∑ j ∈ hopBall G k w, ‖A k j‖) :=
  rfl

/-- Every diagonal entry `precondDiag G A w i` is nonnegative. -/
theorem precondDiag_nonneg (A : Matrix V V 𝕜) (w : ℕ) (i : V) :
    0 ≤ precondDiag G A w i := by
  rw [precondDiag_def]
  refine le_trans ?_ (Finset.le_sup' (f := fun k ↦
    max (∑ j ∈ hopBall G k w, ‖A j k‖) (∑ j ∈ hopBall G k w, ‖A k j‖)) (self_mem_hopBall G i w))
  exact le_max_of_le_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- When `HasGeodesicWidthLe G A w`, the `w`-hop column sum at `k` equals `Matrix.colL1Norm A k`. -/
theorem sum_hopBall_col_eq_colL1Norm {A : Matrix V V 𝕜} {w : ℕ}
    (hA : HasGeodesicWidthLe G A w) (k : V) :
    ∑ j ∈ hopBall G k w, ‖A j k‖ = Matrix.colL1Norm A k := by
  rw [Matrix.colL1Norm_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [eq_zero_of_not_mem_hopBall_col hA hj, norm_zero]

/-- When `HasGeodesicWidthLe G A w`, the `w`-hop row sum at `k` equals `Matrix.rowL1Norm A k`. -/
theorem sum_hopBall_row_eq_rowL1Norm {A : Matrix V V 𝕜} {w : ℕ}
    (hA : HasGeodesicWidthLe G A w) (k : V) :
    ∑ j ∈ hopBall G k w, ‖A k j‖ = Matrix.rowL1Norm A k := by
  rw [Matrix.rowL1Norm_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [eq_zero_of_not_mem_hopBall hA hj, norm_zero]

/-- For any `k ∈ hopBall G i w`, `Matrix.colL1Norm A k ≤ precondDiag G A w i` when
`HasGeodesicWidthLe G A w`. -/
theorem colL1Norm_le_precondDiag {A : Matrix V V 𝕜} {w : ℕ}
    (hA : HasGeodesicWidthLe G A w) {i k : V} (hk : k ∈ hopBall G i w) :
    Matrix.colL1Norm A k ≤ precondDiag G A w i := by
  rw [← sum_hopBall_col_eq_colL1Norm G hA k, precondDiag_def]
  exact le_trans (le_max_left _ _) (Finset.le_sup' (f := fun m ↦
    max (∑ j ∈ hopBall G m w, ‖A j m‖) (∑ j ∈ hopBall G m w, ‖A m j‖)) hk)

/-- For any `k ∈ hopBall G i w`, `Matrix.rowL1Norm A k ≤ precondDiag G A w i` when
`HasGeodesicWidthLe G A w`. -/
theorem rowL1Norm_le_precondDiag {A : Matrix V V 𝕜} {w : ℕ}
    (hA : HasGeodesicWidthLe G A w) {i k : V} (hk : k ∈ hopBall G i w) :
    Matrix.rowL1Norm A k ≤ precondDiag G A w i := by
  rw [← sum_hopBall_row_eq_rowL1Norm G hA k, precondDiag_def]
  exact le_trans (le_max_right _ _) (Finset.le_sup' (f := fun m ↦
    max (∑ j ∈ hopBall G m w, ‖A j m‖) (∑ j ∈ hopBall G m w, ‖A m j‖)) hk)

/-- The real-valued diagonal preconditioning matrix $\mathbf{P}_{\mathbf{A}}$ on a connected graph
`G`. -/
noncomputable def precondMatrix [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) : Matrix V V ℝ :=
  Matrix.diagonal (precondDiag G A (geodesicWidth hG A))

/-- The complex-valued diagonal preconditioning matrix $\mathbf{P}_{\mathbf{A}}$ on a connected
graph `G`. -/
noncomputable def precondMatrixC [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) : Matrix V V 𝕜 :=
  Matrix.diagonal (RCLike.ofReal ∘ precondDiag G A (geodesicWidth hG A))

/-- Definitional expansion of `precondMatrix`. -/
theorem precondMatrix_def [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) :
    precondMatrix hG A = Matrix.diagonal (precondDiag G A (geodesicWidth hG A)) :=
  rfl

/-- Definitional expansion of `precondMatrixC`. -/
theorem precondMatrixC_def [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) :
    precondMatrixC hG A =
      Matrix.diagonal (RCLike.ofReal ∘ precondDiag G A (geodesicWidth hG A)) :=
  rfl

@[simp, grind =]
theorem precondMatrix_apply_self [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (i : V) :
    precondMatrix hG A i i = precondDiag G A (geodesicWidth hG A) i := by
  simp [precondMatrix_def]

@[simp, grind =]
theorem precondMatrix_apply_of_ne [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) {i j : V} (hij : i ≠ j) :
    precondMatrix hG A i j = 0 := by
  simp [precondMatrix_def, hij]

@[simp, grind =]
theorem precondMatrixC_apply_self [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (i : V) :
    precondMatrixC hG A i i = RCLike.ofReal (precondDiag G A (geodesicWidth hG A) i) := by
  simp [precondMatrixC_def]

@[simp, grind =]
theorem precondMatrixC_apply_of_ne [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) {i j : V} (hij : i ≠ j) :
    precondMatrixC hG A i j = 0 := by
  simp [precondMatrixC_def, hij]

/-- `precondMatrixC hG A` equals `(precondMatrix hG A).map RCLike.ofReal`. -/
theorem precondMatrixC_eq_map [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) :
    precondMatrixC hG A = (precondMatrix hG A).map RCLike.ofReal := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- If `Q : Matrix V V ℂ` is diagonal and `Q - precondMatrixC hG A` is positive semidefinite, then
each diagonal entry `Q i i` is real and satisfies
`precondDiag G A (geodesicWidth hG A) i ≤ (Q i i).re`. -/
theorem precondDiag_le_re_of_posSemidef_sub [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) (i : V) :
    (Q i i).im = 0 ∧ precondDiag G A (geodesicWidth hG A) i ≤ (Q i i).re := by
  have hdiff_diag : (Q - precondMatrixC hG A).IsDiag := by
    rw [precondMatrixC_def]
    exact hQ_diag.sub (Matrix.isDiag_diagonal _)
  have hdiag_nonneg : ∀ j, 0 ≤ (Q - precondMatrixC hG A) j j := by
    rw [← hdiff_diag.diagonal_diag, Matrix.posSemidef_diagonal_iff] at hQP
    exact hQP
  have hi := hdiag_nonneg i
  rw [Matrix.sub_apply, precondMatrixC_apply_self, Complex.le_def] at hi
  simp only [Complex.zero_re, Complex.sub_re, Complex.zero_im, Complex.sub_im] at hi
  change 0 ≤ (Q i i).re - (precondDiag G A (geodesicWidth hG A) i : ℂ).re ∧
    0 = (Q i i).im - (precondDiag G A (geodesicWidth hG A) i : ℂ).im at hi
  simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, sub_nonneg] at hi
  exact ⟨hi.2.symm, hi.1⟩

/-- Schur-test quadratic bound: if `q : V → ℝ` dominates `precondDiag G A w` pointwise and
`HasGeodesicWidthLe G A w`, then `∑ k, ‖∑ j, A k j * x j‖^2 ≤ ∑ j, (q j)^2 * ‖x j‖^2`. -/
theorem sum_norm_mulVec_sq_le_of_precondDiag_le {A : Matrix V V 𝕜} {w : ℕ}
    (hA : HasGeodesicWidthLe G A w) {q : V → ℝ} (hq : ∀ i, precondDiag G A w i ≤ q i)
    (x : V → 𝕜) :
    ∑ k : V, ‖(A *ᵥ x) k‖ ^ 2 ≤ ∑ j : V, (q j) ^ 2 * ‖x j‖ ^ 2 := by
  have hrow : ∀ k : V, ‖(A *ᵥ x) k‖ ^ 2 ≤
      Matrix.rowL1Norm A k * ∑ j : V, ‖A k j‖ * ‖x j‖ ^ 2 := by
    intro k
    rw [Matrix.mulVec_apply, Matrix.rowL1Norm_def]
    have h1 : ‖∑ j : V, A k j * x j‖ ≤ ∑ j : V, ‖A k j‖ * ‖x j‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ norm_mul (A k j) (x j)
    have hsq : ‖∑ j : V, A k j * x j‖ ^ 2 ≤ (∑ j : V, ‖A k j‖ * ‖x j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine hsq.trans ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun j ↦ Real.sqrt ‖A k j‖) (fun j ↦ Real.sqrt ‖A k j‖ * ‖x j‖)
    have hleft : (∑ j : V, Real.sqrt ‖A k j‖ * (Real.sqrt ‖A k j‖ * ‖x j‖)) ^ 2 =
        (∑ j : V, ‖A k j‖ * ‖x j‖) ^ 2 := by
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hright1 : ∑ j : V, (Real.sqrt ‖A k j‖) ^ 2 = ∑ j : V, ‖A k j‖ :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (norm_nonneg _)
    have hright2 : ∑ j : V, (Real.sqrt ‖A k j‖ * ‖x j‖) ^ 2 = ∑ j : V, ‖A k j‖ * ‖x j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [hleft, hright1, hright2] at hcs
    exact hcs
  calc ∑ k : V, ‖(A *ᵥ x) k‖ ^ 2
      ≤ ∑ k : V, Matrix.rowL1Norm A k * ∑ j : V, ‖A k j‖ * ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hrow k
    _ = ∑ j : V, ‖x j‖ ^ 2 * ∑ k : V, ‖A k j‖ * Matrix.rowL1Norm A k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ ≤ ∑ j : V, ‖x j‖ ^ 2 * (q j) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hj_nonneg : 0 ≤ precondDiag G A w j := precondDiag_nonneg G A w j
        have hcol_le : Matrix.colL1Norm A j ≤ q j :=
          (colL1Norm_le_precondDiag G hA (self_mem_hopBall G j w)).trans (hq j)
        calc ∑ k : V, ‖A k j‖ * Matrix.rowL1Norm A k
            ≤ ∑ k : V, ‖A k j‖ * q j := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              by_cases hk : k ∈ hopBall G j w
              · exact mul_le_mul_of_nonneg_left
                  ((rowL1Norm_le_precondDiag G hA hk).trans (hq j)) (norm_nonneg _)
              · have h0 : A k j = 0 := eq_zero_of_not_mem_hopBall_col hA hk
                simp [h0]
          _ = Matrix.colL1Norm A j * q j := by
              rw [← Finset.sum_mul, Matrix.colL1Norm_def]
          _ ≤ q j * q j := mul_le_mul_of_nonneg_right hcol_le (hj_nonneg.trans (hq j))
          _ = (q j) ^ 2 := (sq (q j)).symm
    _ = ∑ j : V, (q j) ^ 2 * ‖x j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Key positive-semidefiniteness inequality from Theorem 2.1 ( and
Appendix A, line 768): if `Q` is diagonal and `Q - precondMatrixC hG A` is positive semidefinite,
then `Q ^ 2 - Aᴴ * A` is positive semidefinite. -/
theorem posSemidef_sq_sub_conjTranspose_mul_self [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) :
    (Q ^ 2 - Aᴴ * A).PosSemidef := by
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, ← hQ_diag.diagonal_diag, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.ext rfl (by simp [(precondDiag_le_re_of_posSemidef_sub hG hQ_diag hQP i).1])
  have hQ2_herm : (Q ^ 2).IsHermitian := by
    rw [Matrix.IsHermitian, sq, Matrix.conjTranspose_mul, hQ_herm.eq]
  have hM_herm : (Q ^ 2 - Aᴴ * A).IsHermitian :=
    Matrix.IsHermitian.sub hQ2_herm (Matrix.isHermitian_conjTranspose_mul_self A)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
  have hre_Q : ∀ i : V, Q i i = ((Q i i).re : ℂ) := fun i ↦
    Complex.ext rfl (precondDiag_le_re_of_posSemidef_sub hG hQ_diag hQP i).1
  have hq : ∀ i : V, precondDiag G A (geodesicWidth hG A) i ≤ (Q i i).re := fun i ↦
    (precondDiag_le_re_of_posSemidef_sub hG hQ_diag hQP i).2
  have hschur := sum_norm_mulVec_sq_le_of_precondDiag_le G
    (hasGeodesicWidthLe_geodesicWidth hG A) hq x
  have hterm1 : star x ⬝ᵥ (Q ^ 2 *ᵥ x) = ((∑ i : V, (Q i i).re ^ 2 * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    have hQ_mulVec : ∀ (y : V → ℂ) (i : V), (Q *ᵥ y) i = Q i i * y i := by
      intro y i
      rw [Matrix.mulVec_apply, dotProduct, Finset.sum_eq_single i]
      · rw [Matrix.row_apply]
      · intro j _ hji
        rw [Matrix.row_apply, @hQ_diag i j hji.symm, zero_mul]
      · simp
    have hQ2_mulVec : ∀ i : V, (Q ^ 2 *ᵥ x) i = Q i i ^ 2 * x i := by
      intro i
      rw [sq, ← Matrix.mulVec_mulVec, hQ_mulVec, hQ_mulVec, ← mul_assoc, ← sq]
    simp only [dotProduct, hQ2_mulVec, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hre_Q i]
    have hnorm : ((‖x i‖ : ℂ) ^ 2) = starRingEnd ℂ (x i) * x i := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hnorm]
    ring
  have hterm2 : star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) = ((∑ k : V, ‖(A *ᵥ x) k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_star, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [Matrix.sub_mulVec, dotProduct_sub, hterm1, hterm2, ← Complex.ofReal_sub, Complex.nonneg_iff]
  exact ⟨sub_nonneg.mpr hschur, rfl⟩

end Preconditioner

end Papers.arxiv_2011_11223
