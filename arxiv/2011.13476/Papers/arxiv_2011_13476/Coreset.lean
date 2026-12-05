module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adiel Statman, Liat Rozenberg, Dan Feldman,
   "Faster Projective Clustering Approximation of Big Data", arXiv:2011.13476,
   https://arxiv.org/abs/2011.13476. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2011_13476.ClusteringPP
public import Papers.arxiv_2011_13476.Defs
public import Papers.arxiv_2011_13476.KLineMeans
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_13476.LineMetric

/-!
# Projective Clustering Coreset Theorems and Counterexamples (`arXiv:2011.13476`)

This module formalizes Algorithm `\ref{3}` (`k j-Subspace-Coreset`) and Theorem `\ref{mainth}`
(*Coreset for non-affine Projective Clustering*) from Section 3 of Statman, Rozenberg, and Feldman
(*"Faster Projective Clustering Approximation of Big Data"*, `arXiv:2011.13476`), together with
formal counterexamples to two source-statement discrepancies and complete proofs of their sharp
repairs under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2011_13476.nearestLineRep`: assigns each point `p ∈ ℝ^d` to a representative
  `c ∈ C` minimizing `f₀(p, ℓ(c))`.
- `Papers.arxiv_2011_13476.projectedLineWeights`: repaired Algorithm `\ref{3}` projection-and-
  collapse weights `u(c) = ∑_{p ∈ P_c} w(p) (⟨c, p⟩ / ‖c‖²)²` (following Abstract, `main.tex:218`).

## Main results

- `Papers.arxiv_2011_13476.theorem_mainth_coreset`: repaired Theorem `\ref{mainth}` coreset
  accuracy bound (`ε' = (1/ψ + 2ψ) ε α + 2ψ`, `main.tex:698-727`).
- `Papers.arxiv_2011_13476.theorem_mainth_bicriteria_size`: repaired Theorem `\ref{mainth}`
  bi-criteria size and runtime bound using `128 · opt₀(P, w, m, 1) ≤ ε · cost₀(P, w, C̃)`.
- `Papers.arxiv_2011_13476.theorem_mainth_literal_scaling_counterexample`: concrete 4-point
  counterexample in `ℝ²` showing literal Algorithm `\ref{3}` line 693 scaling fails the coreset
  bound.
- `Papers.arxiv_2011_13476.theorem_mainth_literal_size_bound_counterexample`: concrete family
  in `ℝ^(N+4)` proving that the literal `|C'| = O(m* log n)` size claim of Theorem `\ref{mainth}`
  (`main.tex:702-703`) fails for every universal constant `K > 0`.
-/

public section

namespace Papers.arxiv_2011_13476

/-! ### Repaired Algorithm 3: Projection onto nearest lines and exact collapse -/

/-- Pick a center `c ∈ C` minimizing `sqDistToSubspace p (lineThrough c)`. -/
noncomputable def nearestLineRep {d : ℕ} (C : Finset (Euc d)) (hC : C.Nonempty) (p : Euc d) :
    Euc d :=
  (Finset.exists_mem_eq_inf' hC (fun c ↦ sqDistToSubspace p (lineThrough c))).choose

theorem nearestLineRep_mem {d : ℕ} (C : Finset (Euc d)) (hC : C.Nonempty) (p : Euc d) :
    nearestLineRep C hC p ∈ C :=
  (Finset.exists_mem_eq_inf' hC (fun c ↦ sqDistToSubspace p (lineThrough c))).choose_spec.1

theorem sqDistToSubspace_nearestLineRep {d : ℕ} [DecidableEq (Submodule ℝ (Euc d))]
    (C : Finset (Euc d)) (hC : C.Nonempty) (p : Euc d) :
    sqDistToSubspace p (lineThrough (nearestLineRep C hC p)) =
      sqDistToSubspaces p (C.image lineThrough) := by
  have hmin := (Finset.exists_mem_eq_inf' hC
    (fun c ↦ sqDistToSubspace p (lineThrough c))).choose_spec.2
  rw [sqDistToSubspaces_nonempty p (hC.image lineThrough), Finset.inf'_image]
  exact hmin.symm

/-- Repaired Algorithm `\ref{3}` weights: partition `P` by `nearestLineRep C hC`, project each
`p` orthogonally onto `ℓ(c)` via `(⟨c, p⟩ / ‖c‖²) • c`, and collapse the projected points on
`ℓ(c)` to the weighted representative `(c, u(c))` with
`u(c) = ∑_{p ∈ P_c} w(p) (⟨c, p⟩ / ‖c‖²)²`. -/
noncomputable def projectedLineWeights {d : ℕ} (P : Finset (Euc d)) (w : Euc d → ℝ)
    (C : Finset (Euc d)) (hC : C.Nonempty) (c : Euc d) : ℝ := by
  classical
  exact ∑ p ∈ P.filter (fun p ↦ nearestLineRep C hC p = c),
    w p * (inner ℝ c p / ‖c‖ ^ 2) ^ 2

theorem projectedLineWeights_nonneg {d : ℕ} {P : Finset (Euc d)} {w : Euc d → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (C : Finset (Euc d)) (hC : C.Nonempty) (c : Euc d) :
    0 ≤ projectedLineWeights P w C hC c := by
  classical
  unfold projectedLineWeights
  exact Finset.sum_nonneg fun p hp ↦
    mul_nonneg (hw p (Finset.mem_filter.mp hp).1) (sq_nonneg _)

/-- Exact cost-collapse identity: for EVERY nonempty collection `S` of linear subspaces, the
weighted cost of `(C, projectedLineWeights P w C hC)` on `S` equals the weighted cost of the
projected point set `{(lineThrough (nearestLineRep C hC p)).starProjection p | p ∈ P}` on `S`. -/
theorem cost0_projectedLineWeights_eq {d : ℕ} (P : Finset (Euc d)) (w : Euc d → ℝ)
    (C : Finset (Euc d)) (hC : C.Nonempty)
    {S : Finset (Submodule ℝ (Euc d))} (hS : S.Nonempty) :
    cost0 C (projectedLineWeights P w C hC) S =
      ∑ p ∈ P, w p *
        sqDistToSubspaces ((lineThrough (nearestLineRep C hC p)).starProjection p) S := by
  classical
  let parts : Euc d → Finset (Euc d) := fun c ↦ P.filter (fun p ↦ nearestLineRep C hC p = c)
  have hpair : (C : Set (Euc d)).PairwiseDisjoint parts := by
    intro c₁ _ c₂ _ hne
    dsimp [Function.onFun, parts]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.symm.trans hp2.2)
  have hbi : C.biUnion parts = P := by
    ext p
    simp only [Finset.mem_biUnion, parts, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hpP, _⟩
      exact hpP
    · intro hpP
      exact ⟨nearestLineRep C hC p, nearestLineRep_mem C hC p, hpP, rfl⟩
  rw [cost0_eq_sum]
  calc ∑ c ∈ C, projectedLineWeights P w C hC c * sqDistToSubspaces c S
      = ∑ c ∈ C, ∑ p ∈ parts c,
          w p * ((inner ℝ c p / ‖c‖ ^ 2) ^ 2 * sqDistToSubspaces c S) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        unfold projectedLineWeights
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ = ∑ c ∈ C, ∑ p ∈ parts c,
          w p * sqDistToSubspaces ((lineThrough (nearestLineRep C hC p)).starProjection p) S := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
        have hrep : nearestLineRep C hC p = c := (Finset.mem_filter.mp hp).2
        rw [hrep, starProjection_lineThrough, sqDistToSubspaces_smul _ _ hS]
    _ = ∑ p ∈ C.biUnion parts,
          w p * sqDistToSubspaces ((lineThrough (nearestLineRep C hC p)).starProjection p) S :=
        (Finset.sum_biUnion hpair).symm
    _ = ∑ p ∈ P,
          w p * sqDistToSubspaces ((lineThrough (nearestLineRep C hC p)).starProjection p) S := by
        rw [hbi]

/-! ### Theorem 16 (`\ref{mainth}`): Repaired Coreset Accuracy & Bi-Criteria Size/Runtime -/

/-- **Theorem `\ref{mainth}` (Part 1 — coreset accuracy, `main.tex:698-727`)**:
for any finite point set `P ⊆ ℝ^d`, nonnegative weights `w`, `k ≥ 2`, `1 ≤ j`, `ε > 0`, `α ≥ 1`,
`ψ ∈ (0, 1)`, an `α`-approximate `k`-set `Ctilde` of `j`-subspaces, and any nonempty finite set
`C` of nonzero points whose lines satisfy `cost₀(P, w, L(C)) ≤ ε · cost₀(P, w, Ctilde)`, the
projected-and-collapsed weighted subset `(C, projectedLineWeights P w C hC)` is an
`((1/ψ + 2ψ) ε α + 2ψ, 𝕊(j))`-coreset for `k`-clustering of `(P, w)`. -/
theorem theorem_mainth_coreset {d k j : ℕ} (hk : 1 ≤ k)
    {P : Finset (Euc d)} {w : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {ε α ψ : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (hψ0 : 0 < ψ) (hψ1 : ψ < 1)
    {Ctilde : Finset (Submodule ℝ (Euc d))}
    (hCtilde_approx : cost0 P w Ctilde ≤ α * opt0 P w k j)
    {C : Finset (Euc d)} (hC : C.Nonempty)
    (hstop : cost0 P w (by classical exact C.image lineThrough) ≤ ε * cost0 P w Ctilde) :
    IsSubspaceCoreset P w C (projectedLineWeights P w C hC) k j
      ((1 / ψ + 2 * ψ) * ε * α + 2 * ψ) := by
  classical
  rw [isSubspaceCoreset_iff]
  intro S hSfam hScard
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let proj : Euc d → Euc d := fun p ↦ (lineThrough (nearestLineRep C hC p)).starProjection p
  rw [cost0_eq_sum P w S, cost0_projectedLineWeights_eq P w C hC hSne]
  have hdiff : ∑ p ∈ P, w p * sqDistToSubspaces p S -
      ∑ p ∈ P, w p * sqDistToSubspaces (proj p) S =
      ∑ p ∈ P, w p * (sqDistToSubspaces p S - sqDistToSubspaces (proj p) S) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hdiff]
  have htri : |∑ p ∈ P, w p * (sqDistToSubspaces p S - sqDistToSubspaces (proj p) S)| ≤
      ∑ p ∈ P, w p * |sqDistToSubspaces p S - sqDistToSubspaces (proj p) S| := by
    calc |∑ p ∈ P, w p * (sqDistToSubspaces p S - sqDistToSubspaces (proj p) S)|
        ≤ ∑ p ∈ P, |w p * (sqDistToSubspaces p S - sqDistToSubspaces (proj p) S)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ P, w p * |sqDistToSubspaces p S - sqDistToSubspaces (proj p) S| := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw p hp)]
  have hpoint : ∀ p ∈ P,
      w p * |sqDistToSubspaces p S - sqDistToSubspaces (proj p) S| ≤
        w p * ((1 / ψ + 2 * ψ) * sqDistToSubspaces p (C.image lineThrough) +
          2 * ψ * sqDistToSubspaces p S) := by
    intro p hp
    refine mul_le_mul_of_nonneg_left ?_ (hw p hp)
    have hcol := lemma_col8_subspaces hψ0 hψ1 p (proj p) hSne
    have hsq_eq : sqDist p (proj p) = sqDistToSubspaces p (C.image lineThrough) := by
      rw [← sqDistToSubspace_eq_sqDist_starProjection, sqDistToSubspace_nearestLineRep C hC p]
    have hmin_le : min (sqDistToSubspaces p S) (sqDistToSubspaces (proj p) S) ≤
        sqDistToSubspaces p S := min_le_left _ _
    have hmul : 2 * ψ * min (sqDistToSubspaces p S) (sqDistToSubspaces (proj p) S) ≤
        2 * ψ * sqDistToSubspaces p S :=
      mul_le_mul_of_nonneg_left hmin_le (by linarith)
    rw [hsq_eq] at hcol
    linarith
  have hsum_le : ∑ p ∈ P, w p * |sqDistToSubspaces p S - sqDistToSubspaces (proj p) S| ≤
      (1 / ψ + 2 * ψ) * cost0 P w (C.image lineThrough) + 2 * ψ * cost0 P w S := by
    calc ∑ p ∈ P, w p * |sqDistToSubspaces p S - sqDistToSubspaces (proj p) S|
        ≤ ∑ p ∈ P, w p * ((1 / ψ + 2 * ψ) * sqDistToSubspaces p (C.image lineThrough) +
            2 * ψ * sqDistToSubspaces p S) := Finset.sum_le_sum hpoint
      _ = (1 / ψ + 2 * ψ) * (∑ p ∈ P, w p * sqDistToSubspaces p (C.image lineThrough)) +
            2 * ψ * (∑ p ∈ P, w p * sqDistToSubspaces p S) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = (1 / ψ + 2 * ψ) * cost0 P w (C.image lineThrough) + 2 * ψ * cost0 P w S := by
          rw [← cost0_eq_sum, ← cost0_eq_sum]
  have hstop_chain : cost0 P w (C.image lineThrough) ≤ ε * α * cost0 P w S := by
    have hopt_le : opt0 P w k j ≤ cost0 P w S := opt0_le_cost0 hw hSne hScard.le hSfam
    have h1 : cost0 P w (C.image lineThrough) ≤ ε * cost0 P w Ctilde := by
      convert hstop
    have h2 : ε * cost0 P w Ctilde ≤ ε * (α * opt0 P w k j) :=
      mul_le_mul_of_nonneg_left hCtilde_approx hε.le
    have h3 : ε * (α * opt0 P w k j) ≤ ε * α * cost0 P w S := by
      have : α * opt0 P w k j ≤ α * cost0 P w S := mul_le_mul_of_nonneg_left hopt_le hα
      nlinarith
    exact h1.trans (h2.trans h3)
  have hcoeff_pos : 0 ≤ 1 / ψ + 2 * ψ := by positivity
  rw [← cost0_eq_sum]
  calc |∑ p ∈ P, w p * (sqDistToSubspaces p S - sqDistToSubspaces (proj p) S)|
      ≤ (1 / ψ + 2 * ψ) * cost0 P w (C.image lineThrough) + 2 * ψ * cost0 P w S :=
        htri.trans hsum_le
    _ ≤ (1 / ψ + 2 * ψ) * (ε * α * cost0 P w S) + 2 * ψ * cost0 P w S := by gcongr
    _ = ((1 / ψ + 2 * ψ) * ε * α + 2 * ψ) * cost0 P w S := by ring

/-- **Theorem `\ref{mainth}` (Part 2 — repaired bi-criteria size and runtime)**:
if `m ≥ 1` satisfies the bi-criteria threshold `128 · opt₀(P, w, m, 1) ≤ ε · cost₀(P, w, Ctilde)`,
then for any `δ ∈ (0, 1]` and `t ≥ 8 m + 8 ln(1/δ)`, running `1 + t` steps of repaired
`k-Line-Means++` produces with probability at least `1 - δ` a set `C` of size `|C| ≤ 1 + t`
whose projected-and-collapsed weighted subset `(C, projectedLineWeights P w C hC)` is an
`((1/ψ + 2ψ) ε α + 2ψ, 𝕊(j))`-coreset for `k`-clustering of `(P, w)`, in at most
`8 · |P| · (1 + t) · d` arithmetic operations. -/
theorem theorem_mainth_bicriteria_size {d k j m t : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (P : Finset (Euc d)) (hP : P.Nonempty) (hPnz : ∀ p ∈ P, p ≠ 0)
    {w : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {ε α ψ δ : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (hδ0 : 0 < δ)
    {Ctilde : Finset (Submodule ℝ (Euc d))}
    (hCtilde_approx : cost0 P w Ctilde ≤ α * opt0 P w k j)
    (hm_bicrit : 128 * opt0 P w m 1 ≤ ε * cost0 P w Ctilde)
    (ht : 8 * (m : ℝ) + 8 * Real.log (1 / δ) ≤ t) :
    1 - δ ≤ ((kLineMeansPP P hP w ∅ (1 + t)).toOuterMeasure
      { C | ∃ hC : C.Nonempty, C.card ≤ 1 + t ∧
        IsSubspaceCoreset P w C (projectedLineWeights P w C hC) k j
          ((1 / ψ + 2 * ψ) * ε * α + 2 * ψ) }).toReal ∧
      kLineMeansPPFlops P.card (1 + t) d ≤ 8 * P.card * (1 + t) * d := by
  classical
  constructor
  · have hprob := kLineMeansPP_bicriteria_prob hd hm P hP hPnz hw hδ0 ht
    refine hprob.trans ?_
    rw [pmf_toOuterMeasure_toReal_eq_sum _ (clusteringPPSupport P ∅)
        (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ (1 + t)),
      pmf_toOuterMeasure_toReal_eq_sum _ (clusteringPPSupport P ∅)
        (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ (1 + t))]
    refine Finset.sum_le_sum fun C _ ↦ ?_
    by_cases h0 : kLineMeansPP P hP w ∅ (1 + t) C = 0
    · simp [h0]
    · have hmem : C ∈ (kLineMeansPP P hP w ∅ (1 + t)).support := Function.mem_support.mpr h0
      have hprops := kLineMeansPP_support_props P hP w ∅ (1 + t) hmem
      have hCne : C.Nonempty := hprops.2.2.2 (by omega)
      have hCcard : C.card ≤ 1 + t := by simpa using hprops.2.2.1
      have hCnz : ∀ c ∈ C, c ≠ 0 :=
        kLineMeansPP_support_nonzero hP w hPnz ∅ (by simp) (1 + t) hmem
      by_cases hE1 : C ∈ { Y | cost0 P w (linesOfCenters hd Y) ≤ 128 * opt0 P w m 1 }
      · have hE1' : cost0 P w (linesOfCenters hd C) ≤ 128 * opt0 P w m 1 := hE1
        have hL : linesOfCenters hd C = C.image lineThrough :=
          linesOfCenters_eq_image_of_nonzero hd hCne hCnz
        have hstop : cost0 P w (C.image lineThrough) ≤ ε * cost0 P w Ctilde := by
          rw [← hL]
          exact hE1'.trans hm_bicrit
        have hcore := theorem_mainth_coreset hk hw hε hα hψ0 hψ1 hCtilde_approx hCne hstop
        have hE2 : C ∈ { C | ∃ hC : C.Nonempty, C.card ≤ 1 + t ∧
            IsSubspaceCoreset P w C (projectedLineWeights P w C hC) k j
              ((1 / ψ + 2 * ψ) * ε * α + 2 * ψ) } :=
          ⟨hCne, hCcard, hcore⟩
        rw [Set.indicator_of_mem hE1, Set.indicator_of_mem hE2]
      · rw [Set.indicator_of_notMem hE1, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
  · exact kLineMeansPP_time_bound (by omega) hd

/-! ### Counterexample 1: Literal Algorithm `\ref{3}` line 693 scaling fails the coreset bound -/

/-- Counterexample showing that literal Algorithm `\ref{3}` (`main.tex:690-693`), which sums
weights `u_i = ∑_{p ∈ P_i} w(p)` and outputs either scaled points `u_i • c_i` (weight `1`) or
unprojected weighted points `(c_i, u_i)` instead of projecting `p ∈ P_i` onto `ℓ(c_i)`, violates
the coreset inequality of Theorem `\ref{mainth}` even when `cost₀(P, w, L(C)) = 0`. -/
theorem theorem_mainth_literal_scaling_counterexample :
    ∃ (P C : Finset (Euc 2)) (hC : C.Nonempty) (S : Finset (Submodule ℝ (Euc 2))),
      (∀ p ∈ P, p ≠ 0) ∧
      C ⊆ P ∧
      S.card = 2 ∧
      (∀ U ∈ S, U ∈ subspaceFamily 2 1) ∧
      cost0 P (fun _ ↦ 1) (by classical exact C.image lineThrough) = 0 ∧
      let uLit : Euc 2 → ℝ := fun c ↦ by
        classical
        exact ((P.filter (fun p ↦ nearestLineRep C hC p = c)).card : ℝ)
      let Clit : Finset (Euc 2) := by
        classical
        exact C.image (fun c ↦ uLit c • c)
      let eps' : ℝ := ((1 / (1 / 10 : ℝ) + 2 * (1 / 10 : ℝ)) * (1 / 100 : ℝ) * 1 +
        2 * (1 / 10 : ℝ))
      eps' * cost0 P (fun _ ↦ 1) S < |cost0 P (fun _ ↦ 1) S - cost0 Clit (fun _ ↦ 1) S| ∧
      eps' * cost0 P (fun _ ↦ 1) S < |cost0 P (fun _ ↦ 1) S - cost0 C uLit S| := by
  classical
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) 1
  let p1 : Euc 2 := e0
  let p2 : Euc 2 := (100 : ℝ) • e0
  let p3 : Euc 2 := e1
  let p4 : Euc 2 := e0 + e1
  let P : Finset (Euc 2) := {p1, p2, p3, p4}
  let C : Finset (Euc 2) := {p1, p3, p4}
  have hC : C.Nonempty := Finset.insert_nonempty _ _
  have he0_0 : e0 0 = 1 := by simp [e0]
  have he0_1 : e0 1 = 0 := by simp [e0]
  have he1_0 : e1 0 = 0 := by simp [e1]
  have he1_1 : e1 1 = 1 := by simp [e1]
  have hne0 : ‖e0‖ = 1 := by simp [e0]
  have hne1 : ‖e1‖ = 1 := by simp [e1]
  have hp1_nz : p1 ≠ 0 := by
    intro h; have := congrArg (fun v : Euc 2 ↦ v 0) h; simp [p1, he0_0] at this
  have hp2_nz : p2 ≠ 0 := smul_ne_zero (by norm_num) hp1_nz
  have hp3_nz : p3 ≠ 0 := by
    intro h; have := congrArg (fun v : Euc 2 ↦ v 1) h; simp [p3, he1_1] at this
  have hp4_nz : p4 ≠ 0 := by
    intro h; have := congrArg (fun v : Euc 2 ↦ v 0) h; simp [p4, he0_0, he1_0] at this
  have hp12 : p1 ≠ p2 := by
    intro h; have := congrArg (fun v : Euc 2 ↦ v 0) h; norm_num [p1, p2, he0_0] at this
  have hp13 : p1 ≠ p3 := by
    intro h; have := congrArg (fun v : Euc 2 ↦ v 0) h; simp [p1, p3, he0_0, he1_0] at this
  have hp14 : p1 ≠ p4 := by
    intro h; have := congrArg (fun v : Euc 2 ↦ v 1) h; simp [p1, p4, he0_1, he1_1] at this
  have hp23 : p2 ≠ p3 := by
    intro h; have := congrArg (fun v : Euc 2 ↦ v 0) h; norm_num [p2, p3, he0_0, he1_0] at this
  have hp24 : p2 ≠ p4 := by
    intro h; have := congrArg (fun v : Euc 2 ↦ v 0) h; norm_num [p2, p4, he0_0, he1_0] at this
  have hp34 : p3 ≠ p4 := by
    intro h; have := congrArg (fun v : Euc 2 ↦ v 0) h; simp [p3, p4, he0_0, he1_0] at this
  have hinner_01 : inner ℝ e0 e1 = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have hinner_10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm, hinner_01]
  have hnp4_sq : ‖p4‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, hne0, hne1, hinner_01]; norm_num
  -- Exact squared distances from `e0` to `lineThrough p3` (`= 1`) and `lineThrough p4` (`= 1/2`).
  have hd_e0_p3 : sqDistToSubspace e0 (lineThrough p3) = 1 := by
    rw [sqDistToSubspace_eq_norm_sub_sq, starProjection_lineThrough]
    simp [p3, hinner_10, hne0]
  have hd_e0_p4 : sqDistToSubspace e0 (lineThrough p4) = 1 / 2 := by
    rw [sqDistToSubspace_eq_norm_sub_sq, starProjection_lineThrough, hnp4_sq]
    have hin : inner ℝ p4 e0 = 1 := by
      simp [p4, inner_add_left, hne0, hinner_10]
    rw [hin]
    have hdiff : e0 - ((1 : ℝ) / 2) • p4 = ((1 : ℝ) / 2) • e0 - ((1 : ℝ) / 2) • e1 := by
      simp only [p4, smul_add]; module
    rw [hdiff, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      hne0, hne1, inner_smul_left, inner_smul_right, hinner_01]
    norm_num
  have hd_p3_p1 : sqDistToSubspace p3 (lineThrough p1) = 1 := by
    rw [sqDistToSubspace_eq_norm_sub_sq, starProjection_lineThrough]
    simp [p1, p3, hinner_01, hne1]
  have hd_p3_p4 : sqDistToSubspace p3 (lineThrough p4) = 1 / 2 := by
    rw [sqDistToSubspace_eq_norm_sub_sq, starProjection_lineThrough, hnp4_sq]
    have hin : inner ℝ p4 p3 = 1 := by
      simp [p3, p4, inner_add_left, hne1, hinner_01]
    rw [hin]
    have hdiff : p3 - ((1 : ℝ) / 2) • p4 = ((1 : ℝ) / 2) • e1 - ((1 : ℝ) / 2) • e0 := by
      simp only [p3, p4, smul_add]; module
    rw [hdiff, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      hne0, hne1, inner_smul_left, inner_smul_right, hinner_10]
    norm_num
  have hd_p4_p1 : sqDistToSubspace p4 (lineThrough p1) = 1 := by
    rw [sqDistToSubspace_eq_norm_sub_sq, starProjection_lineThrough]
    have hin : inner ℝ p1 p4 = 1 := by
      simp [p1, p4, inner_add_right, hne0, hinner_01]
    rw [hin, show ‖p1‖ ^ 2 = 1 by simp [p1, hne0], div_one, one_smul]
    have : p4 - p1 = e1 := by simp [p1, p4]
    rw [this, hne1, one_pow]
  have hd_p4_p3 : sqDistToSubspace p4 (lineThrough p3) = 1 := by
    rw [sqDistToSubspace_eq_norm_sub_sq, starProjection_lineThrough]
    have hin : inner ℝ p3 p4 = 1 := by
      simp [p3, p4, inner_add_right, hne1, hinner_10]
    rw [hin, show ‖p3‖ ^ 2 = 1 by simp [p3, hne1], div_one, one_smul]
    have : p4 - p3 = e0 := by simp [p3, p4]
    rw [this, hne0, one_pow]
  -- Exact nearest line representative for each point of `P`.
  have hrep_p1 : nearestLineRep C hC p1 = p1 := by
    have hm := nearestLineRep_mem C hC p1
    have hsq := sqDistToSubspace_nearestLineRep C hC p1
    have h0 : sqDistToSubspaces p1 (C.image lineThrough) = 0 :=
      le_antisymm ((sqDistToSubspaces_le p1 (Finset.mem_image_of_mem _
        (Finset.mem_insert_self _ _))).trans
        (by rw [sqDistToSubspace_of_mem (mem_lineThrough_self p1)]))
        (sqDistToSubspaces_nonneg _ _)
    rw [h0] at hsq
    rcases Finset.mem_insert.mp hm with h | h
    · exact h
    · rcases Finset.mem_insert.mp h with h | h
      · rw [h, hd_e0_p3] at hsq; norm_num at hsq
      · rw [Finset.mem_singleton.mp h, hd_e0_p4] at hsq; norm_num at hsq
  have hrep_p2 : nearestLineRep C hC p2 = p1 := by
    have hm := nearestLineRep_mem C hC p2
    have hsq := sqDistToSubspace_nearestLineRep C hC p2
    have h0 : sqDistToSubspaces p2 (C.image lineThrough) = 0 := by
      refine le_antisymm ?_ (sqDistToSubspaces_nonneg _ _)
      refine (sqDistToSubspaces_le p2 (Finset.mem_image_of_mem _
        (Finset.mem_insert_self _ _))).trans ?_
      rw [sqDistToSubspace_smul, sqDistToSubspace_of_mem (mem_lineThrough_self p1), mul_zero]
    rw [h0] at hsq
    rcases Finset.mem_insert.mp hm with h | h
    · exact h
    · rcases Finset.mem_insert.mp h with h | h
      · rw [h, sqDistToSubspace_smul, hd_e0_p3] at hsq; norm_num at hsq
      · rw [Finset.mem_singleton.mp h, sqDistToSubspace_smul, hd_e0_p4] at hsq; norm_num at hsq
  have hrep_p3 : nearestLineRep C hC p3 = p3 := by
    have hm := nearestLineRep_mem C hC p3
    have hsq := sqDistToSubspace_nearestLineRep C hC p3
    have h0 : sqDistToSubspaces p3 (C.image lineThrough) = 0 :=
      le_antisymm ((sqDistToSubspaces_le p3 (Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).trans
        (by rw [sqDistToSubspace_of_mem (mem_lineThrough_self p3)]))
        (sqDistToSubspaces_nonneg _ _)
    rw [h0] at hsq
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h, hd_p3_p1] at hsq; norm_num at hsq
    · rcases Finset.mem_insert.mp h with h | h
      · exact h
      · rw [Finset.mem_singleton.mp h, hd_p3_p4] at hsq; norm_num at hsq
  have hrep_p4 : nearestLineRep C hC p4 = p4 := by
    have hm := nearestLineRep_mem C hC p4
    have hsq := sqDistToSubspace_nearestLineRep C hC p4
    have h0 : sqDistToSubspaces p4 (C.image lineThrough) = 0 :=
      le_antisymm ((sqDistToSubspaces_le p4 (Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))).trans
        (by rw [sqDistToSubspace_of_mem (mem_lineThrough_self p4)]))
        (sqDistToSubspaces_nonneg _ _)
    rw [h0] at hsq
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h, hd_p4_p1] at hsq; norm_num at hsq
    · rcases Finset.mem_insert.mp h with h | h
      · rw [h, hd_p4_p3] at hsq; norm_num at hsq
      · exact Finset.mem_singleton.mp h
  -- Test subspace pair `S = {lineThrough p3, lineThrough p4}`.
  let S : Finset (Submodule ℝ (Euc 2)) := {lineThrough p3, lineThrough p4}
  have hline34 : lineThrough p3 ≠ lineThrough p4 := by
    intro h
    have hmem : p4 ∈ lineThrough p3 := h ▸ mem_lineThrough_self p4
    have h0 := sqDistToSubspace_of_mem hmem
    rw [hd_p4_p3] at h0; norm_num at h0
  have hScard : S.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hline34]), Finset.card_singleton]
  have hSfam : ∀ U ∈ S, U ∈ subspaceFamily 2 1 := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hU'
    · exact lineThrough_mem_subspaceFamily hp3_nz
    · rw [Finset.mem_singleton.mp hU']; exact lineThrough_mem_subspaceFamily hp4_nz
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  have hd_e0_S : sqDistToSubspaces e0 S = 1 / 2 := by
    rw [sqDistToSubspaces_nonempty e0 hSne, Finset.inf'_insert (Finset.singleton_nonempty _),
      Finset.inf'_singleton, hd_e0_p3, hd_e0_p4]
    norm_num
  have hd_p3_S : sqDistToSubspaces p3 S = 0 :=
    le_antisymm ((sqDistToSubspaces_le p3 (Finset.mem_insert_self _ _)).trans
      (by rw [sqDistToSubspace_of_mem (mem_lineThrough_self p3)])) (sqDistToSubspaces_nonneg _ _)
  have hd_p4_S : sqDistToSubspaces p4 S = 0 :=
    le_antisymm ((sqDistToSubspaces_le p4 (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))).trans
      (by rw [sqDistToSubspace_of_mem (mem_lineThrough_self p4)])) (sqDistToSubspaces_nonneg _ _)
  have hcostP_S : cost0 P (fun _ ↦ 1) S = 5000.5 := by
    rw [cost0_eq_sum]
    simp only [P, Finset.sum_insert (show p1 ∉ ({p2, p3, p4} : Finset _) by simp [hp12, hp13,
      hp14]),
      Finset.sum_insert (show p2 ∉ ({p3, p4} : Finset _) by simp [hp23, hp24]),
      Finset.sum_insert (show p3 ∉ ({p4} : Finset _) by simp [hp34]),
      Finset.sum_singleton, one_mul, p1, p2, sqDistToSubspaces_smul _ _ hSne,
      hd_e0_S, hd_p3_S, hd_p4_S]
    norm_num
  -- Compute literal weights `uLit p1 = 2`, `uLit p3 = 1`, `uLit p4 = 1`.
  let uLit : Euc 2 → ℝ := fun c ↦ (P.filter (fun p ↦ nearestLineRep C hC p = c)).card
  have hu1 : uLit p1 = 2 := by
    have hf : P.filter (fun p ↦ nearestLineRep C hC p = p1) = {p1, p2} := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hr⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hrep_p3] at hr; exact absurd hr hp13.symm
        · rw [hrep_p4] at hr; exact absurd hr hp14.symm
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hrep_p1⟩
        · exact ⟨Or.inr (Or.inl rfl), hrep_p2⟩
    simp only [uLit, hf]
    rw [Finset.card_insert_of_notMem (by simp [hp12]), Finset.card_singleton]
    norm_num
  have hu3 : uLit p3 = 1 := by
    have hf : P.filter (fun p ↦ nearestLineRep C hC p = p3) = {p3} := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hr⟩
        · rw [hrep_p1] at hr; exact absurd hr hp13
        · rw [hrep_p2] at hr; exact absurd hr hp13
        · rfl
        · rw [hrep_p4] at hr; exact absurd hr hp34.symm
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), hrep_p3⟩
    simp only [uLit, hf, Finset.card_singleton, Nat.cast_one]
  have hu4 : uLit p4 = 1 := by
    have hf : P.filter (fun p ↦ nearestLineRep C hC p = p4) = {p4} := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hr⟩
        · rw [hrep_p1] at hr; exact absurd hr hp14
        · rw [hrep_p2] at hr; exact absurd hr hp14
        · rw [hrep_p3] at hr; exact absurd hr hp34
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inr rfl)), hrep_p4⟩
    simp only [uLit, hf, Finset.card_singleton, Nat.cast_one]
  have hcost_uLit : cost0 C uLit S = 1 := by
    rw [cost0_eq_sum]
    simp only [C, Finset.sum_insert (show p1 ∉ ({p3, p4} : Finset _) by simp [hp13, hp14]),
      Finset.sum_insert (show p3 ∉ ({p4} : Finset _) by simp [hp34]), Finset.sum_singleton,
      hu1, hu3, hu4, p1, hd_e0_S, hd_p3_S, hd_p4_S]
    norm_num
  have hcost_Clit : cost0 (C.image fun c ↦ uLit c • c) (fun _ ↦ 1) S = 2 := by
    have h2e0_3 : (2 : ℝ) • p1 ≠ p3 := by
      intro h; have := congrArg (fun v : Euc 2 ↦ v 0) h; norm_num [p1, p3, he0_0, he1_0] at this
    have h2e0_4 : (2 : ℝ) • p1 ≠ p4 := by
      intro h; have := congrArg (fun v : Euc 2 ↦ v 0) h; norm_num [p1, p4, he0_0, he1_0] at this
    have himg : C.image (fun c ↦ uLit c • c) = {(2 : ℝ) • p1, p3, p4} := by
      simp [C, hu1, hu3, hu4]
    rw [himg, cost0_eq_sum]
    simp only [Finset.sum_insert (show (2 : ℝ) • p1 ∉ ({p3, p4} : Finset _) by simp [h2e0_3,
      h2e0_4]),
      Finset.sum_insert (show p3 ∉ ({p4} : Finset _) by simp [hp34]), Finset.sum_singleton,
      one_mul, p1, sqDistToSubspaces_smul _ _ hSne, hd_e0_S, hd_p3_S, hd_p4_S]
    norm_num
  refine ⟨P, C, hC, S, ?_, ?_, hScard, hSfam, ?_, ?_, ?_⟩
  · intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · intro c hc
    simp only [C, P, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    rcases hc with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rw [cost0_eq_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [one_mul]
    rw [← sqDistToSubspace_nearestLineRep C hC p]
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [hrep_p1, sqDistToSubspace_of_mem (mem_lineThrough_self p1)]
    · rw [hrep_p2, sqDistToSubspace_smul, sqDistToSubspace_of_mem (mem_lineThrough_self p1),
      mul_zero]
    · rw [hrep_p3, sqDistToSubspace_of_mem (mem_lineThrough_self p3)]
    · rw [hrep_p4, sqDistToSubspace_of_mem (mem_lineThrough_self p4)]
  · change _ < |cost0 P (fun _ ↦ 1) S - cost0 (C.image fun c ↦ uLit c • c) (fun _ ↦ 1) S|
    rw [hcostP_S, hcost_Clit]
    norm_num
  · change _ < |cost0 P (fun _ ↦ 1) S - cost0 C uLit S|
    rw [hcostP_S, hcost_uLit]
    norm_num

/-! ### Counterexample 2: Literal size claim `|C'| = O(m* log n)` of Theorem `\ref{mainth}` -/

/-- Counterexample proving that the literal size claim `|C'| = O(m* log n)` of Theorem
`\ref{mainth}` (`main.tex:702-703`), where `m*` is the smallest integer `m` satisfying
`opt₀(P, w, m, 1) ≤ ε α opt₀(P, w, k, j)`, is false for EVERY constant `K : ℝ`:
even with `α = 1`, `k = 2`, `j = 1`, `ε = 1 / 20`, and uniform weight `w ≡ 1`, an explicit
`(2 N + 3)`-point configuration in `ℝ^(N + 4)` has `opt₀(P, 4, 1) ≤ ε · opt₀(P, 2, 1)` (hence
`m* ≤ 4`), yet EVERY nonempty `C ⊆ P` meeting the Algorithm `\ref{3}` stopping condition
`cost₀(P, L(C)) < ε · opt₀(P, 2, 1)` satisfies `|C| > (1 / 2) N > K · 4 · ln |P|`. -/
theorem theorem_mainth_literal_size_bound_counterexample (K : ℝ) :
    ∃ (N : ℕ) (P : Finset (Euc (N + 4))),
      P.card = 2 * N + 3 ∧
      (∀ p ∈ P, p ≠ 0) ∧
      opt0 P (fun _ ↦ 1) 4 1 ≤ (1 / 20 : ℝ) * opt0 P (fun _ ↦ 1) 2 1 ∧
      ∀ C : Finset (Euc (N + 4)), C.Nonempty → C ⊆ P →
        cost0 P (fun _ ↦ 1) (by classical exact C.image lineThrough) <
          (1 / 20 : ℝ) * opt0 P (fun _ ↦ 1) 2 1 →
        K * 4 * Real.log P.card < C.card := by
  classical
  -- Choose `N` large enough that `16 * max K 1 * √(2 N + 3) < (1 / 2) N`.
  let M : ℕ := Nat.ceil (max K 1) + 1
  let N : ℕ := 2000 * M ^ 2 + 100
  have hNpos : 1 ≤ N := by omega
  let e : Fin (N + 4) → Euc (N + 4) := fun i ↦ EuclideanSpace.single i 1
  have he_norm : ∀ i, ‖e i‖ = 1 := fun i ↦ by simp [e]
  have he_inner : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    simp [e, EuclideanSpace.inner_single_left]
  have he_nz : ∀ i, e i ≠ 0 := fun i h ↦ by
    have := he_norm i; rw [h, norm_zero] at this; norm_num at this
  let idx0 : Fin (N + 4) := ⟨0, by omega⟩
  let idxStar : Fin N → Fin (N + 4) := fun i ↦ ⟨i.1 + 1, by omega⟩
  let idxR1 : Fin (N + 4) := ⟨N + 1, by omega⟩
  let idxR2 : Fin (N + 4) := ⟨N + 2, by omega⟩
  let idxR3 : Fin (N + 4) := ⟨N + 3, by omega⟩
  let pPt : Fin N → Euc (N + 4) := fun i ↦ e idx0 + (1 / 2 : ℝ) • e (idxStar i)
  let qPt : Fin N → Euc (N + 4) := fun i ↦ e idx0 - (1 / 2 : ℝ) • e (idxStar i)
  let sR : ℝ := Real.sqrt (10 * (N : ℝ))
  have hsR_pos : 0 < sR := Real.sqrt_pos.mpr (by positivity)
  have hsR_sq : sR ^ 2 = 10 * (N : ℝ) := Real.sq_sqrt (by positivity)
  let r1 : Euc (N + 4) := sR • e idxR1
  let r2 : Euc (N + 4) := sR • e idxR2
  let r3 : Euc (N + 4) := sR • e idxR3
  let Pp : Finset (Euc (N + 4)) := Finset.univ.image pPt
  let Pq : Finset (Euc (N + 4)) := Finset.univ.image qPt
  let Pr : Finset (Euc (N + 4)) := {r1, r2, r3}
  let P : Finset (Euc (N + 4)) := (Pp ∪ Pq) ∪ Pr
  -- Coordinate evaluation lemmas for distinctness and injectivity.
  have hp_coord : ∀ (i : Fin N) (k : Fin (N + 4)),
      pPt i k = (if k = idx0 then 1 else 0) + (1 / 2 : ℝ) * (if k = idxStar i then 1 else 0) := by
    intro i k
    simp [pPt, e]
  have hq_coord : ∀ (i : Fin N) (k : Fin (N + 4)),
      qPt i k = (if k = idx0 then 1 else 0) - (1 / 2 : ℝ) * (if k = idxStar i then 1 else 0) := by
    intro i k
    simp [qPt, e]
  have hr_coord : ∀ (idx k : Fin (N + 4)),
      (sR • e idx) k = sR * (if k = idx then 1 else 0) := by
    intro idx k
    simp [e]
  have hp_inj : Function.Injective pPt := by
    intro i j hij
    have hc := congrArg (fun v : Euc (N + 4) ↦ v (idxStar i)) hij
    rw [hp_coord, hp_coord] at hc
    have h0 : idxStar i ≠ idx0 := by
      intro h; have := congrArg Fin.val h; simp [idxStar, idx0] at this
    simp only [h0, ↓reduceIte, zero_add, mul_one] at hc
    by_contra hne
    have hne' : idxStar i ≠ idxStar j := by
      intro h; apply hne
      exact Fin.ext (by have hv := congrArg Fin.val h; simp [idxStar] at hv; omega)
    simp [hne'] at hc
  have hq_inj : Function.Injective qPt := by
    intro i j hij
    have hc := congrArg (fun v : Euc (N + 4) ↦ v (idxStar i)) hij
    rw [hq_coord, hq_coord] at hc
    have h0 : idxStar i ≠ idx0 := by
      intro h; have := congrArg Fin.val h; simp [idxStar, idx0] at this
    simp only [h0, ↓reduceIte, zero_sub, mul_one] at hc
    by_contra hne
    have hne' : idxStar i ≠ idxStar j := by
      intro h; apply hne
      exact Fin.ext (by have hv := congrArg Fin.val h; simp [idxStar] at hv; omega)
    simp [hne'] at hc
  have hdisj_pq : Disjoint Pp Pq := by
    rw [Finset.disjoint_left]
    intro x hxp hxq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxq
    have hc := congrArg (fun v : Euc (N + 4) ↦ v (idxStar i)) hj
    rw [hp_coord, hq_coord] at hc
    have h0 : idxStar i ≠ idx0 := by
      intro h; have := congrArg Fin.val h; simp [idxStar, idx0] at this
    simp only [h0, ↓reduceIte, zero_add, zero_sub, mul_one] at hc
    split_ifs at hc <;> norm_num at hc
  have hdisj_pqr : Disjoint (Pp ∪ Pq) Pr := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h0_one : x idx0 = 1 := by
      rcases Finset.mem_union.mp hx1 with hxp | hxq
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxp
        rw [hp_coord]
        have hne : idx0 ≠ idxStar i := by
          intro h; have := congrArg Fin.val h; simp [idx0, idxStar] at this
        simp [hne]
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxq
        rw [hq_coord]
        have hne : idx0 ≠ idxStar i := by
          intro h; have := congrArg Fin.val h; simp [idx0, idxStar] at this
        simp [hne]
    have h0_zero : x idx0 = 0 := by
      simp only [Pr, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl
      · rw [hr_coord]; simp [idx0, idxR1]
      · rw [hr_coord]; simp [idx0, idxR2]
      · rw [hr_coord]; simp [idx0, idxR3]
    linarith
  have hr12 : r1 ≠ r2 := by
    intro h; have hc := congrArg (fun v : Euc (N + 4) ↦ v idxR1) h
    rw [hr_coord, hr_coord] at hc
    have hne : idxR1 ≠ idxR2 := by
      intro h'; have := congrArg Fin.val h'; simp [idxR1, idxR2] at this
    simp [hne] at hc; linarith
  have hr13 : r1 ≠ r3 := by
    intro h; have hc := congrArg (fun v : Euc (N + 4) ↦ v idxR1) h
    rw [hr_coord, hr_coord] at hc
    have hne : idxR1 ≠ idxR3 := by
      intro h'; have := congrArg Fin.val h'; simp [idxR1, idxR3] at this
    simp [hne] at hc; linarith
  have hr23 : r2 ≠ r3 := by
    intro h; have hc := congrArg (fun v : Euc (N + 4) ↦ v idxR2) h
    rw [hr_coord, hr_coord] at hc
    have hne : idxR2 ≠ idxR3 := by
      intro h'; have := congrArg Fin.val h'; simp [idxR2, idxR3] at this
    simp [hne] at hc; linarith
  have hPp_card : Pp.card = N := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  have hPq_card : Pq.card = N := by
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
  have hPr_card : Pr.card = 3 := by
    simp only [Pr, Finset.card_insert_of_notMem (show r1 ∉ ({r2, r3} : Finset _) by simp [hr12,
      hr13]),
      Finset.card_insert_of_notMem (show r2 ∉ ({r3} : Finset _) by simp [hr23]),
      Finset.card_singleton]
  have hP_card : P.card = 2 * N + 3 := by
    rw [Finset.card_union_of_disjoint hdisj_pqr, Finset.card_union_of_disjoint hdisj_pq,
      hPp_card, hPq_card, hPr_card]
    omega
  have hPnz : ∀ x ∈ P, x ≠ 0 := by
    intro x hx h0
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_union.mp hx1 with hxp | hxq
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxp
        have hc := congrArg (fun v : Euc (N + 4) ↦ v idx0) h0
        rw [hp_coord] at hc
        have hne : idx0 ≠ idxStar i := by
          intro h; have := congrArg Fin.val h; simp [idx0, idxStar] at this
        simp [hne] at hc
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxq
        have hc := congrArg (fun v : Euc (N + 4) ↦ v idx0) h0
        rw [hq_coord] at hc
        have hne : idx0 ≠ idxStar i := by
          intro h; have := congrArg Fin.val h; simp [idx0, idxStar] at this
        simp [hne] at hc
    · simp only [Pr, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl
      · exact smul_ne_zero hsR_pos.ne' (he_nz idxR1) h0
      · exact smul_ne_zero hsR_pos.ne' (he_nz idxR2) h0
      · exact smul_ne_zero hsR_pos.ne' (he_nz idxR3) h0
  -- Norms squared of `pPt i`, `qPt i`.
  have hnorm_p : ∀ i : Fin N, ‖pPt i‖ ^ 2 = 5 / 4 := by
    intro i
    have h0i : idx0 ≠ idxStar i := by
      intro h; have := congrArg Fin.val h; simp [idx0, idxStar] at this
    rw [norm_add_sq_real, he_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      he_norm, inner_smul_right, he_inner]
    simp only [h0i, ↓reduceIte]
    norm_num
  have hnorm_q : ∀ i : Fin N, ‖qPt i‖ ^ 2 = 5 / 4 := by
    intro i
    have h0i : idx0 ≠ idxStar i := by
      intro h; have := congrArg Fin.val h; simp [idx0, idxStar] at this
    rw [norm_sub_sq_real, he_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      he_norm, inner_smul_right, he_inner]
    simp only [h0i, ↓reduceIte]
    norm_num
  -- Step 1: Lower bound `10 N ≤ opt0 P 1 2 1` via `{r1, r2, r3}`.
  have hopt2_ge : 10 * (N : ℝ) ≤ opt0 P (fun _ ↦ 1) 2 1 := by
    have hne : ∃ S : Finset (Submodule ℝ (Euc (N + 4))),
        S.Nonempty ∧ S.card ≤ 2 ∧ ∀ U ∈ S, U ∈ subspaceFamily (N + 4) 1 :=
      ⟨{lineThrough (e idx0)}, Finset.singleton_nonempty _, by simp,
        fun U hU ↦ by
          rw [Finset.mem_singleton.mp hU]
          exact lineThrough_mem_subspaceFamily (he_nz _)⟩
    refine le_opt0 hne fun S hSne hScard hSfam ↦ ?_
    -- Pick a unit generator `u U` for every 1-dim subspace `U ∈ S`.
    have hgen : ∀ U ∈ S, ∃ u : Euc (N + 4), ‖u‖ = 1 ∧ lineThrough u = U := by
      intro U hU
      have hfr : Module.finrank ℝ U = 1 := mem_subspaceFamily_iff.mp (hSfam U hU)
      have hne_bot : U ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hfr; omega
      obtain ⟨v, hvU, hv0⟩ : ∃ v ∈ U, v ≠ 0 := by
        by_contra h; push Not at h; exact hne_bot ((Submodule.eq_bot_iff U).mpr h)
      refine ⟨unitVec v, norm_unitVec hv0, ?_⟩
      rw [unitVec_eq_inv_norm_smul, lineThrough_smul (inv_ne_zero (norm_ne_zero_iff.mpr hv0))]
      exact Submodule.eq_of_le_of_finrank_eq (lineThrough_le_iff.mpr hvU)
        (by rw [finrank_lineThrough hv0, hfr])
    choose u hu_norm hu_eq using hgen
    have hdist_r : ∀ (idx : Fin (N + 4)),
        10 * (N : ℝ) * (1 - ∑ U ∈ S.attach, (u U.1 U.2 idx) ^ 2) ≤
          sqDistToSubspaces (sR • e idx) S := by
      intro idx
      rw [sqDistToSubspaces_nonempty _ hSne]
      refine Finset.le_inf' hSne _ fun U hU ↦ ?_
      rw [← hu_eq U hU, sqDistToSubspace_smul, hsR_sq, sqDistToSubspace_eq_norm_sub_sq,
        starProjection_lineThrough, hu_norm U hU, one_pow, div_one]
      have hin : inner ℝ (u U hU) (e idx) = u U hU idx := by
        simp [e, EuclideanSpace.inner_single_right]
      have hin' : inner ℝ (e idx) (u U hU) = u U hU idx := by
        rw [real_inner_comm, hin]
      have hsq_eq : ‖e idx - inner ℝ (u U hU) (e idx) • u U hU‖ ^ 2 = 1 - (u U hU idx) ^ 2 := by
        rw [norm_sub_sq_real, he_norm, norm_smul, Real.norm_eq_abs, hu_norm U hU,
          inner_smul_right, hin, hin', mul_one, sq_abs]
        ring
      rw [hsq_eq]
      have hle_sum : (u U hU idx) ^ 2 ≤ ∑ W ∈ S.attach, (u W.1 W.2 idx) ^ 2 :=
        Finset.single_le_sum (fun W _ ↦ sq_nonneg (u W.1 W.2 idx)) (Finset.mem_attach S ⟨U, hU⟩)
      exact mul_le_mul_of_nonneg_left (by linarith only [hle_sum]) (by positivity)
    have hsum_three : ∀ U : { U // U ∈ S },
        (u U.1 U.2 idxR1) ^ 2 + (u U.1 U.2 idxR2) ^ 2 + (u U.1 U.2 idxR3) ^ 2 ≤ 1 := by
      intro U
      have hsq : ∑ k : Fin (N + 4), (u U.1 U.2 k) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (u U.1 U.2)
        rw [hu_norm U.1 U.2, one_pow] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hsub : ({idxR1, idxR2, idxR3} : Finset (Fin (N + 4))) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ ↦ sq_nonneg (u U.1 U.2 k))
      have hi12 : idxR1 ≠ idxR2 := by
        intro h; have := congrArg Fin.val h; simp [idxR1, idxR2] at this
      have hi13 : idxR1 ≠ idxR3 := by
        intro h; have := congrArg Fin.val h; simp [idxR1, idxR3] at this
      have hi23 : idxR2 ≠ idxR3 := by
        intro h; have := congrArg Fin.val h; simp [idxR2, idxR3] at this
      simp only [Finset.sum_insert (show idxR1 ∉ ({idxR2, idxR3} : Finset _) by simp [hi12, hi13]),
        Finset.sum_insert (show idxR2 ∉ ({idxR3} : Finset _) by simp [hi23]),
        Finset.sum_singleton] at hle
      linarith
    have hcost_ge_Pr : cost0 Pr (fun _ ↦ 1) S ≤ cost0 P (fun _ ↦ 1) S := by
      rw [cost0_eq_sum, cost0_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        fun x _ _ ↦ mul_nonneg zero_le_one (sqDistToSubspaces_nonneg x S)
    have hPr_ge : 10 * (N : ℝ) ≤ cost0 Pr (fun _ ↦ 1) S := by
      rw [cost0_eq_sum]
      simp only [Pr, Finset.sum_insert (show r1 ∉ ({r2, r3} : Finset _) by simp [hr12, hr13]),
        Finset.sum_insert (show r2 ∉ ({r3} : Finset _) by simp [hr23]),
        Finset.sum_singleton, one_mul]
      have h1 := hdist_r idxR1
      have h2 := hdist_r idxR2
      have h3 := hdist_r idxR3
      have hsum_u : ∑ U ∈ S.attach, (u U.1 U.2 idxR1) ^ 2 +
          ∑ U ∈ S.attach, (u U.1 U.2 idxR2) ^ 2 +
          ∑ U ∈ S.attach, (u U.1 U.2 idxR3) ^ 2 ≤ (S.card : ℝ) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        calc ∑ U ∈ S.attach, ((u U.1 U.2 idxR1) ^ 2 + (u U.1 U.2 idxR2) ^ 2 +
              (u U.1 U.2 idxR3) ^ 2)
            ≤ ∑ _ ∈ S.attach, (1 : ℝ) := Finset.sum_le_sum fun U _ ↦ hsum_three U
          _ = (S.card : ℝ) := by simp
      have hSc : (S.card : ℝ) ≤ 2 := by exact_mod_cast hScard
      have h10N : 0 ≤ 10 * (N : ℝ) := by positivity
      have hsum_le2 := hsum_u.trans hSc
      nlinarith only [h1, h2, h3, hsum_le2, h10N]
    exact hPr_ge.trans hcost_ge_Pr
  -- Step 2: Upper bound `opt0 P 1 2 1 ≤ (25 / 2) N` using `{lineThrough (e idxR1), lineThrough (e
  -- idxR2)}`.
  have hopt2_le : opt0 P (fun _ ↦ 1) 2 1 ≤ (25 / 2 : ℝ) * (N : ℝ) := by
    let S2 : Finset (Submodule ℝ (Euc (N + 4))) := {lineThrough (e idxR1), lineThrough (e idxR2)}
    have hS2fam : ∀ U ∈ S2, U ∈ subspaceFamily (N + 4) 1 := by
      intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU'
      · exact lineThrough_mem_subspaceFamily (he_nz idxR1)
      · rw [Finset.mem_singleton.mp hU']; exact lineThrough_mem_subspaceFamily (he_nz idxR2)
    refine (opt0_le_cost0 (fun _ _ ↦ zero_le_one) (Finset.insert_nonempty _ _)
      ((Finset.card_insert_le _ _).trans (by simp)) hS2fam).trans ?_
    rw [cost0_eq_sum, Finset.sum_union hdisj_pqr, Finset.sum_union hdisj_pq]
    have hPp_le : ∑ x ∈ Pp, (1 : ℝ) * sqDistToSubspaces x S2 ≤ (5 / 4 : ℝ) * (N : ℝ) := by
      rw [Finset.sum_image (fun i _ j _ h ↦ hp_inj h)]
      calc ∑ i : Fin N, (1 : ℝ) * sqDistToSubspaces (pPt i) S2
          ≤ ∑ _ : Fin N, (5 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [one_mul]
            refine (sqDistToSubspaces_le _ (Finset.mem_insert_self _ _)).trans ?_
            refine (sqDistToSubspace_le_sqDist _ _ (Submodule.zero_mem _)).trans ?_
            rw [sqDist_eq_norm_sub_sq, sub_zero, hnorm_p i]
        _ = (5 / 4 : ℝ) * (N : ℝ) := by simp; ring
    have hPq_le : ∑ x ∈ Pq, (1 : ℝ) * sqDistToSubspaces x S2 ≤ (5 / 4 : ℝ) * (N : ℝ) := by
      rw [Finset.sum_image (fun i _ j _ h ↦ hq_inj h)]
      calc ∑ i : Fin N, (1 : ℝ) * sqDistToSubspaces (qPt i) S2
          ≤ ∑ _ : Fin N, (5 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [one_mul]
            refine (sqDistToSubspaces_le _ (Finset.mem_insert_self _ _)).trans ?_
            refine (sqDistToSubspace_le_sqDist _ _ (Submodule.zero_mem _)).trans ?_
            rw [sqDist_eq_norm_sub_sq, sub_zero, hnorm_q i]
        _ = (5 / 4 : ℝ) * (N : ℝ) := by simp; ring
    have hPr_le : ∑ x ∈ Pr, (1 : ℝ) * sqDistToSubspaces x S2 ≤ 10 * (N : ℝ) := by
      simp only [Pr, Finset.sum_insert (show r1 ∉ ({r2, r3} : Finset _) by simp [hr12, hr13]),
        Finset.sum_insert (show r2 ∉ ({r3} : Finset _) by simp [hr23]),
        Finset.sum_singleton, one_mul]
      have hr10 : sqDistToSubspaces r1 S2 = 0 :=
        le_antisymm ((sqDistToSubspaces_le r1 (Finset.mem_insert_self _ _)).trans
          (by rw [sqDistToSubspace_of_mem (Submodule.smul_mem _ _ (mem_lineThrough_self _))]))
          (sqDistToSubspaces_nonneg _ _)
      have hr20 : sqDistToSubspaces r2 S2 = 0 :=
        le_antisymm ((sqDistToSubspaces_le r2 (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))).trans
          (by rw [sqDistToSubspace_of_mem (Submodule.smul_mem _ _ (mem_lineThrough_self _))]))
          (sqDistToSubspaces_nonneg _ _)
      have hr3le : sqDistToSubspaces r3 S2 ≤ 10 * (N : ℝ) := by
        refine (sqDistToSubspaces_le r3 (Finset.mem_insert_self _ _)).trans ?_
        refine (sqDistToSubspace_le_sqDist r3 _ (Submodule.zero_mem _)).trans ?_
        rw [sqDist_eq_norm_sub_sq, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hsR_pos,
          he_norm, mul_one, hsR_sq]
      linarith
    linarith
  -- Step 3: Upper bound `opt0 P 1 4 1 ≤ (1 / 2) N` using `{e idx0, e idxR1, e idxR2, e idxR3}`.
  have hopt4_le : opt0 P (fun _ ↦ 1) 4 1 ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    let S4 : Finset (Submodule ℝ (Euc (N + 4))) :=
      {lineThrough (e idx0), lineThrough (e idxR1), lineThrough (e idxR2), lineThrough (e idxR3)}
    have hS4card : S4.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have h3 := Finset.card_insert_le (lineThrough (e idxR1))
        ({lineThrough (e idxR2), lineThrough (e idxR3)} : Finset _)
      have h2 := Finset.card_insert_le (lineThrough (e idxR2))
        ({lineThrough (e idxR3)} : Finset _)
      simp only [Finset.card_singleton] at h2
      omega
    have hS4fam : ∀ U ∈ S4, U ∈ subspaceFamily (N + 4) 1 := by
      intro U hU
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl <;> exact lineThrough_mem_subspaceFamily (he_nz _)
    refine (opt0_le_cost0 (fun _ _ ↦ zero_le_one)
      (Finset.insert_nonempty _ _) hS4card hS4fam).trans ?_
    rw [cost0_eq_sum, Finset.sum_union hdisj_pqr, Finset.sum_union hdisj_pq]
    have hPp4 : ∑ x ∈ Pp, (1 : ℝ) * sqDistToSubspaces x S4 ≤ (1 / 4 : ℝ) * (N : ℝ) := by
      rw [Finset.sum_image (fun i _ j _ h ↦ hp_inj h)]
      calc ∑ i : Fin N, (1 : ℝ) * sqDistToSubspaces (pPt i) S4
          ≤ ∑ _ : Fin N, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [one_mul]
            refine (sqDistToSubspaces_le _ (Finset.mem_insert_self _ _)).trans ?_
            refine (sqDistToSubspace_le_sqDist _ _ (mem_lineThrough_self (e idx0))).trans ?_
            rw [sqDist_eq_norm_sub_sq]
            have hdiff : pPt i - e idx0 = (1 / 2 : ℝ) • e (idxStar i) := by simp [pPt]
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he_norm]
            norm_num
        _ = (1 / 4 : ℝ) * (N : ℝ) := by simp; ring
    have hPq4 : ∑ x ∈ Pq, (1 : ℝ) * sqDistToSubspaces x S4 ≤ (1 / 4 : ℝ) * (N : ℝ) := by
      rw [Finset.sum_image (fun i _ j _ h ↦ hq_inj h)]
      calc ∑ i : Fin N, (1 : ℝ) * sqDistToSubspaces (qPt i) S4
          ≤ ∑ _ : Fin N, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [one_mul]
            refine (sqDistToSubspaces_le _ (Finset.mem_insert_self _ _)).trans ?_
            refine (sqDistToSubspace_le_sqDist _ _ (mem_lineThrough_self (e idx0))).trans ?_
            rw [sqDist_eq_norm_sub_sq]
            have hdiff : qPt i - e idx0 = -((1 / 2 : ℝ) • e (idxStar i)) := by simp [qPt]
            rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he_norm]
            norm_num
        _ = (1 / 4 : ℝ) * (N : ℝ) := by simp; ring
    have hPr4 : ∑ x ∈ Pr, (1 : ℝ) * sqDistToSubspaces x S4 = 0 := by
      simp only [Pr, Finset.sum_insert (show r1 ∉ ({r2, r3} : Finset _) by simp [hr12, hr13]),
        Finset.sum_insert (show r2 ∉ ({r3} : Finset _) by simp [hr23]),
        Finset.sum_singleton, one_mul]
      have h1 : sqDistToSubspaces r1 S4 = 0 :=
        le_antisymm ((sqDistToSubspaces_le r1 (Finset.mem_insert_of_mem
          (Finset.mem_insert_self _ _))).trans
          (by rw [sqDistToSubspace_of_mem (Submodule.smul_mem _ _ (mem_lineThrough_self _))]))
          (sqDistToSubspaces_nonneg _ _)
      have h2 : sqDistToSubspaces r2 S4 = 0 :=
        le_antisymm ((sqDistToSubspaces_le r2 (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).trans
          (by rw [sqDistToSubspace_of_mem (Submodule.smul_mem _ _ (mem_lineThrough_self _))]))
          (sqDistToSubspaces_nonneg _ _)
      have h3 : sqDistToSubspaces r3 S4 = 0 :=
        le_antisymm ((sqDistToSubspaces_le r3 (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _))))).trans
          (by rw [sqDistToSubspace_of_mem (Submodule.smul_mem _ _ (mem_lineThrough_self _))]))
          (sqDistToSubspaces_nonneg _ _)
      linarith
    linarith
  -- Step 4: Pairwise line-distance lower bound: for `x ∈ Pp ∪ Pq` and `c ∈ P` with `c ≠ x`,
  -- `sqDistToSubspace x (lineThrough c) ≥ 9 / 20`.
  have hpair_dist : ∀ x ∈ Pp ∪ Pq, ∀ c ∈ P, c ≠ x →
      (9 / 20 : ℝ) ≤ sqDistToSubspace x (lineThrough c) := by
    have hpyth : ∀ (x c : Euc (N + 4)), c ≠ 0 →
        sqDistToSubspace x (lineThrough c) = ‖x‖ ^ 2 - (inner ℝ c x) ^ 2 / ‖c‖ ^ 2 := by
      intro x c hc
      have h1 := sqDistToSubspace_pythagoras x (lineThrough c)
      rw [starProjection_lineThrough, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
      have hcn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
      have h2 : (inner ℝ c x / ‖c‖ ^ 2) ^ 2 * ‖c‖ ^ 2 = (inner ℝ c x) ^ 2 / ‖c‖ ^ 2 := by
        field_simp [hcn]
      linarith
    intro x hx c hc hcx
    have hcnz : c ≠ 0 := hPnz c hc
    rw [hpyth x c hcnz]
    -- Compute `‖x‖² = 5/4` and bound `(inner c x)² / ‖c‖² ≤ 4/5`.
    have hxnorm : ‖x‖ ^ 2 = 5 / 4 := by
      rcases Finset.mem_union.mp hx with hxp | hxq
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxp; exact hnorm_p i
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxq; exact hnorm_q i
    suffices hin_le : (inner ℝ c x) ^ 2 / ‖c‖ ^ 2 ≤ 4 / 5 by linarith
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · -- `c ∈ Pp ∪ Pq`: `‖c‖² = 5 / 4`, and `|inner c x| ≤ 1` since `c ≠ x`.
      have hcnorm : ‖c‖ ^ 2 = 5 / 4 := by
        rcases Finset.mem_union.mp hc1 with hcp | hcq
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hcp; exact hnorm_p j
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hcq; exact hnorm_q j
      rw [hcnorm]
      suffices hinner_abs : |inner ℝ c x| ≤ 1 by
        have hsq : (inner ℝ c x) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith only [hinner_abs, abs_nonneg (inner ℝ c x)]
        linarith only [hsq]
      have h0i : ∀ i : Fin N, idx0 ≠ idxStar i := fun i h ↦ by
        have := congrArg Fin.val h; simp [idx0, idxStar] at this
      have hi0 : ∀ i : Fin N, idxStar i ≠ idx0 := fun i h ↦ h0i i h.symm
      rcases Finset.mem_union.mp hx with hxp | hxq <;>
        rcases Finset.mem_union.mp hc1 with hcp | hcq
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxp
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hcp
        have hij : j ≠ i := fun h ↦ hcx (by rw [h])
        have hst : idxStar j ≠ idxStar i := fun h ↦ hij (Fin.ext (by
          have := congrArg Fin.val h; simp [idxStar] at this; omega))
        have hin : inner ℝ (pPt j) (pPt i) = 1 := by
          simp [pPt, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            he_inner, he_norm, h0i, hi0, hst]
        rw [hin]; norm_num
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxp
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hcq
        have hin : inner ℝ (qPt j) (pPt i) = 1 - (1 / 4 : ℝ) * (if idxStar j =
          idxStar i then 1 else 0) := by
          simp [pPt, qPt, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
            he_inner, he_norm, h0i, hi0]
          split_ifs <;> norm_num
        rw [hin]; split_ifs <;> norm_num
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxq
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hcp
        have hin : inner ℝ (pPt j) (qPt i) = 1 - (1 / 4 : ℝ) * (if idxStar j =
          idxStar i then 1 else 0) := by
          simp [pPt, qPt, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
            he_inner, he_norm, h0i, hi0]
          split_ifs <;> norm_num
        rw [hin]; split_ifs <;> norm_num
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxq
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hcq
        have hij : j ≠ i := fun h ↦ hcx (by rw [h])
        have hst : idxStar j ≠ idxStar i := fun h ↦ hij (Fin.ext (by
          have := congrArg Fin.val h; simp [idxStar] at this; omega))
        have hin : inner ℝ (qPt j) (qPt i) = 1 := by
          simp [qPt, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            he_inner, he_norm, h0i, hi0, hst]
        rw [hin]; norm_num
    · -- `c ∈ Pr`: orthogonal to `Pp ∪ Pq`, so `inner c x = 0`.
      have hortho : inner ℝ c x = 0 := by
        have hdisj_idx : ∀ (idx : Fin (N + 4)), N + 1 ≤ idx.1 →
            inner ℝ (sR • e idx) x = 0 := by
          intro idx hidx
          have h0 : idx ≠ idx0 := by
            intro h; have hv : idx.1 = 0 := congrArg Fin.val h; omega
          have hi : ∀ i : Fin N, idx ≠ idxStar i := fun i h ↦ by
            have := congrArg Fin.val h; simp [idxStar] at this; omega
          rcases Finset.mem_union.mp hx with hxp | hxq
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxp
            simp [pPt, inner_smul_left, inner_add_right, inner_smul_right, he_inner, h0, hi i]
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxq
            simp [qPt, inner_smul_left, inner_sub_right, inner_smul_right, he_inner, h0, hi i]
        simp only [Pr, Finset.mem_insert, Finset.mem_singleton] at hc2
        rcases hc2 with rfl | rfl | rfl
        · exact hdisj_idx idxR1 (by simp [idxR1])
        · exact hdisj_idx idxR2 (by simp [idxR2])
        · exact hdisj_idx idxR3 (by simp [idxR3])
      rw [hortho]; norm_num
  -- Step 5: Assemble the witness `(N, P)`.
  refine ⟨N, P, hP_card, hPnz, by linarith, ?_⟩
  intro C hCne hCP hstop
  have hcost_ge : (((Pp ∪ Pq) \ C).card : ℝ) * (9 / 20 : ℝ) ≤
      cost0 P (fun _ ↦ 1) (C.image lineThrough) := by
    rw [cost0_eq_sum]
    have hsub : (Pp ∪ Pq) \ C ⊆ P :=
      Finset.sdiff_subset.trans Finset.subset_union_left
    calc (((Pp ∪ Pq) \ C).card : ℝ) * (9 / 20 : ℝ)
        = ∑ _ ∈ (Pp ∪ Pq) \ C, (9 / 20 : ℝ) := by simp
      _ ≤ ∑ x ∈ (Pp ∪ Pq) \ C, (1 : ℝ) * sqDistToSubspaces x (C.image lineThrough) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [one_mul, sqDistToSubspaces_nonempty x (hCne.image lineThrough)]
          refine Finset.le_inf' (hCne.image lineThrough) _ fun U hU ↦ ?_
          obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hU
          have hx_mem := Finset.mem_sdiff.mp hx
          have hcx : c ≠ x := fun h ↦ hx_mem.2 (h ▸ hcC)
          exact hpair_dist x hx_mem.1 c (hCP hcC) hcx
      _ ≤ ∑ x ∈ P, (1 : ℝ) * sqDistToSubspaces x (C.image lineThrough) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
            mul_nonneg zero_le_one (sqDistToSubspaces_nonneg x _)
  have hcard_sdiff : (2 * N : ℝ) - (C.card : ℝ) ≤ (((Pp ∪ Pq) \ C).card : ℝ) := by
    have h1 : (Pp ∪ Pq).card ≤ ((Pp ∪ Pq) \ C).card + C.card := by
      have := Finset.card_sdiff_add_card_inter (Pp ∪ Pq) C
      have hle : ((Pp ∪ Pq) ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have h2 : (Pp ∪ Pq).card = 2 * N := by
      rw [Finset.card_union_of_disjoint hdisj_pq, hPp_card, hPq_card]; omega
    have h3nat : 2 * N ≤ ((Pp ∪ Pq) \ C).card + C.card := by omega
    have h3 : (2 * N : ℝ) ≤ (((Pp ∪ Pq) \ C).card : ℝ) + (C.card : ℝ) := by
      exact_mod_cast h3nat
    linarith only [h3]
  have hC_gt_halfN : (1 / 2 : ℝ) * (N : ℝ) < (C.card : ℝ) := by
    have hupper : (1 / 20 : ℝ) * opt0 P (fun _ ↦ 1) 2 1 ≤ (5 / 8 : ℝ) * (N : ℝ) := by
      linarith only [hopt2_le]
    have hlt : (((Pp ∪ Pq) \ C).card : ℝ) * (9 / 20 : ℝ) < (5 / 8 : ℝ) * (N : ℝ) :=
      lt_of_le_of_lt hcost_ge (hstop.trans_le hupper)
    linarith only [hlt, hcard_sdiff]
  -- Bound `Real.log (2 N + 3) ≤ 2 * √(2 N + 3)` via `log (√y) ≤ √y - 1`.
  have hlog_le : Real.log (P.card : ℝ) ≤ 2 * Real.sqrt (P.card : ℝ) := by
    have hPpos : (0 : ℝ) < P.card := by rw [hP_card]; positivity
    have hsq_pos : 0 < Real.sqrt (P.card : ℝ) := Real.sqrt_pos.mpr hPpos
    have h1 := Real.log_le_sub_one_of_pos hsq_pos
    have h2 : Real.log (P.card : ℝ) = 2 * Real.log (Real.sqrt (P.card : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hPpos.le]
      rw [Real.log_pow]
      push_cast
      ring
    linarith only [h1, h2]
  have hK_le : K ≤ (M : ℝ) := by
    have h1 : K ≤ max K 1 := le_max_left K 1
    have h2 : max K 1 ≤ (Nat.ceil (max K 1) : ℝ) := Nat.le_ceil (max K 1)
    have h3 : (Nat.ceil (max K 1) : ℝ) + 1 = (M : ℝ) := by simp [M]
    linarith only [h1, h2, h3]
  have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  have hlog_nn : 0 ≤ Real.log (P.card : ℝ) := by
    refine Real.log_nonneg ?_
    rw [hP_card]
    have : 1 ≤ 2 * N + 3 := by omega
    exact_mod_cast this
  have hsqrt_le : Real.sqrt (P.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    rw [hP_card]
    have hle : ((2 * N + 3 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
      have : 2 * N + 3 ≤ 4 * N := by omega
      exact_mod_cast this
    calc Real.sqrt ((2 * N + 3 : ℕ) : ℝ)
        ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 4 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (N : ℝ) := by
          have : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
  have hN_ge : (16 * (M : ℝ)) ^ 2 < (1 / 2 : ℝ) ^ 2 * (N : ℝ) := by
    have hNcast : (N : ℝ) = 2000 * (M : ℝ) ^ 2 + 100 := by
      simp only [N]; push_cast; ring
    rw [hNcast]
    nlinarith only [hM_pos]
  have hKlog_lt : K * 4 * Real.log (P.card : ℝ) < (1 / 2 : ℝ) * (N : ℝ) := by
    have h1 : K * 4 * Real.log (P.card : ℝ) ≤ (M : ℝ) * 4 * (2 * (2 * Real.sqrt (N : ℝ))) := by
      calc K * 4 * Real.log (P.card : ℝ)
          ≤ (M : ℝ) * 4 * Real.log (P.card : ℝ) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right hK_le
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlog_nn)
        _ ≤ (M : ℝ) * 4 * (2 * Real.sqrt (P.card : ℝ)) := by gcongr
        _ ≤ (M : ℝ) * 4 * (2 * (2 * Real.sqrt (N : ℝ))) := by gcongr
    have h2 : 16 * (M : ℝ) * Real.sqrt (N : ℝ) < (1 / 2 : ℝ) * (N : ℝ) := by
      have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hNsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
      have hlt_sq : (16 * (M : ℝ)) ^ 2 < ((1 / 2 : ℝ) * Real.sqrt (N : ℝ)) ^ 2 := by
        calc (16 * (M : ℝ)) ^ 2 < (1 / 2 : ℝ) ^ 2 * (N : ℝ) := hN_ge
          _ = ((1 / 2 : ℝ) * Real.sqrt (N : ℝ)) ^ 2 := by rw [mul_pow, hNsq]
      have hlt_lin : 16 * (M : ℝ) < (1 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
        nlinarith only [hlt_sq, hM_pos, hsqN]
      have hmul := mul_lt_mul_of_pos_right hlt_lin hsqN
      calc 16 * (M : ℝ) * Real.sqrt (N : ℝ)
          < (1 / 2 : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := hmul
        _ = (1 / 2 : ℝ) * (Real.sqrt (N : ℝ) ^ 2) := by ring
        _ = (1 / 2 : ℝ) * (N : ℝ) := by rw [hNsq]
    linarith only [h1, h2]
  exact hKlog_lt.trans hC_gt_halfN

end Papers.arxiv_2011_13476
