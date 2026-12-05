module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrej Zarikian, "A Generalization of
   Whyburn's Theorem, and Aperiodicity for Abelian C*-Inclusions", arXiv:2011.13460,
   https://arxiv.org/abs/2011.13460v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.SplitInterval
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2011_13460.Preliminaries

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Semicontinuity.Basic

/-!
# A Generalization of Whyburn's Theorem, L-Shaped Witness, and the Split Interval

This module formalizes the topological main theorem generalizing Whyburn's theorem on irreducible
maps, together with Whyburn's theorem itself, the L-shaped strict-generalization example in the
plane, and the non-metrizable split-interval counterexample under standard Lean axioms:

1. **Upper semicontinuity of fiber diameters**: for any continuous surjection $j : Y \to X$ from a
   compact metric space onto a metric space, $x \mapsto \mathrm{diam}(j^{-1}(\{x\}))$ is upper
   semicontinuous (`upperSemicontinuous_diam_fiber`).
2. **Generalized Whyburn theorem**: for compact Hausdorff spaces, density of singleton fibers
   $X_1 = \{x \in X \mid \mathrm{card}(j^{-1}(\{x\})) = 1\}$ implies uniqueness of a minimal
   closed surjecting set via $K = \overline{j^{-1}(X_1)}$
   (`existsUnique_isMinimalSurjectingClosed_of_dense_singleton_fibers`); for compact metric
   spaces, uniqueness of a minimal closed surjecting set is equivalent to density of $X_1$
   (`generalized_whyburn`), proved via quasicontinuous selections and the Baire category theorem.
3. **Whyburn's theorem**: for continuous surjections of compact metric spaces, irreducibility is
   equivalent to being almost one-to-one (`whyburn_irreducible_iff_isAlmostOneToOne`).
4. **L-shaped planar witness**: $Y = ([0, 1] \times \{0\}) \cup (\{1\} \times [0, 1])$ projecting
   onto $[0, 1]$ (`lShapedProj`) has unique minimal closed surjecting set $[0, 1] \times \{0\}$
   and dense singleton fibers $[0, 1)$, while failing both irreducibility and almost one-to-one.
5. **The split interval**: $\ddot{\mathbb{I}} = ((0, 1] \times \{0\}) \cup ([0, 1) \times \{1\})$
   with lexicographic order topology (`SplitIntervalSpace`) is compact Hausdorff, order- and
   topologically isomorphic to `Set.Icc (mk 0 true) (mk 1 false)` inside Alexandroff's double
   arrow `TopologicalSpace.SplitInterval`, non-second-countable and non-metrizable, and its
   first-coordinate projection `splitIntervalProj` onto $[0, 1]$ is irreducible (hence has a
   unique minimal closed surjecting set) while its singleton-fiber locus $\{0, 1\}$ is not dense
   and the map is not almost one-to-one.

## Main declarations

- `Papers.arxiv_2011_13460.upperSemicontinuous_diam_fiber`
- `Papers.arxiv_2011_13460.existsUnique_isMinimalSurjectingClosed_of_dense_singleton_fibers`
- `Papers.arxiv_2011_13460.generalized_whyburn`
- `Papers.arxiv_2011_13460.whyburn_irreducible_iff_isAlmostOneToOne`
- `Papers.arxiv_2011_13460.LShapedSet`, `Papers.arxiv_2011_13460.LShapedSpace`,
  `Papers.arxiv_2011_13460.lShapedProj`, `Papers.arxiv_2011_13460.lShapedBase`
- `Papers.arxiv_2011_13460.SplitIntervalSet`, `Papers.arxiv_2011_13460.SplitIntervalSpace`,
  `Papers.arxiv_2011_13460.splitIntervalOrderIso`,
  `Papers.arxiv_2011_13460.splitIntervalHomeomorph`,
  `Papers.arxiv_2011_13460.splitIntervalProj`

## Source correspondence

In `main.tex`:

- Whyburn's theorem (`main.tex:96, 104–112`): `whyburn_irreducible_iff_isAlmostOneToOne`.
- Example 1.1 (`main.tex:116–141`): `LShapedSet`, `LShapedSpace`, `lShapedProj`, `lShapedBase`,
  `continuous_lShapedProj`, `surjective_lShapedProj`, `isMinimalSurjectingClosed_lShapedBase`,
  `existsUnique_isMinimalSurjectingClosed_lShapedProj`, `dense_singleton_fibers_lShapedProj`,
  `not_isIrreducibleMap_lShapedProj`, `not_isAlmostOneToOne_lShapedProj`.
- Lemma 4.1 (, `main.tex:220–230`): `upperSemicontinuous_diam_fiber`.
- Theorem 4.2 (, `main.tex:232–269`):
  `existsUnique_isMinimalSurjectingClosed_of_dense_singleton_fibers`, `generalized_whyburn`.
- Example 5.1 (, `main.tex:275–293`): `SplitIntervalSet`,
  `SplitIntervalSpace`, `splitIntervalOrderIso`, `splitIntervalHomeomorph`,
  `not_secondCountableTopology_splitIntervalSpace`, `not_metrizableSpace_splitIntervalSpace`,
  `splitIntervalProj`, `isIrreducibleMap_splitIntervalProj`,
  `singleton_fibers_splitIntervalProj`, `not_dense_singleton_fibers_splitIntervalProj`,
  `not_isAlmostOneToOne_splitIntervalProj`.
-/

public section

namespace Papers.arxiv_2011_13460

open Filter Function Set Topology

/-! ### Upper semicontinuity of fiber diameters -/

/-- If $s$ is a nonempty subset of a metric space and $c < \mathrm{diam}(s)$, then $s$ contains
two points at distance strictly greater than $c$. -/
private lemma exists_mem_dist_gt_of_lt_diam {Y : Type*} [MetricSpace Y] {s : Set Y}
    (hs : s.Nonempty) {c : ℝ} (hc : c < Metric.diam s) :
    ∃ y ∈ s, ∃ y' ∈ s, c < dist y y' := by
  by_contra! h
  exact not_le_of_gt hc (Metric.diam_le_of_forall_dist_le_of_nonempty hs h)

/-- For a continuous surjection $j : Y \to X$ from a compact metric space onto a metric space,
the fiber-diameter map $x \mapsto \mathrm{diam}(j^{-1}(\{x\}))$ is upper semicontinuous. -/
theorem upperSemicontinuous_diam_fiber {Y X : Type*} [MetricSpace Y] [CompactSpace Y]
    [MetricSpace X] {j : Y → X} (hj_cont : Continuous j) (hj_surj : Surjective j) :
    UpperSemicontinuous (fun x : X ↦ Metric.diam (j ⁻¹' {x})) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro ε
  refine IsSeqClosed.isClosed fun xs x hxs_mem hxs_lim ↦ ?_
  simp only [mem_preimage, mem_Ici] at hxs_mem ⊢
  by_cases hε : ε ≤ 0
  · exact hε.trans Metric.diam_nonneg
  · push Not at hε
    have hex : ∀ n : ℕ, ∃ p : Y × Y, j p.1 = xs n ∧ j p.2 = xs n ∧
        ε - 1 / ((n : ℝ) + 1) < dist p.1 p.2 := fun n ↦ by
      rcases hj_surj (xs n) with ⟨y₀, hy₀⟩
      have hne : (j ⁻¹' {xs n}).Nonempty := ⟨y₀, hy₀⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rcases exists_mem_dist_gt_of_lt_diam (c := ε - 1 / ((n : ℝ) + 1)) hne
          (by linarith [hxs_mem n]) with ⟨y, hy, y', hy', hdist⟩
      exact ⟨(y, y'), hy, hy', hdist⟩
    choose ps hps₁ hps₂ hps_dist using hex
    rcases isCompact_univ.tendsto_subseq (fun n : ℕ ↦ mem_univ (ps n)) with
      ⟨p, _, φ, hφ_mono, hφ_lim⟩
    have hy₁_lim : Tendsto (fun k ↦ j (ps (φ k)).1) atTop (𝓝 (j p.1)) :=
      (hj_cont.tendsto p.1).comp ((continuous_fst.tendsto p).comp hφ_lim)
    have hy₂_lim : Tendsto (fun k ↦ j (ps (φ k)).2) atTop (𝓝 (j p.2)) :=
      (hj_cont.tendsto p.2).comp ((continuous_snd.tendsto p).comp hφ_lim)
    have hx_sub : Tendsto (fun k ↦ xs (φ k)) atTop (𝓝 x) := hxs_lim.comp hφ_mono.tendsto_atTop
    have hp₁ : j p.1 = x := tendsto_nhds_unique hy₁_lim (by simpa [hps₁] using hx_sub)
    have hp₂ : j p.2 = x := tendsto_nhds_unique hy₂_lim (by simpa [hps₂] using hx_sub)
    have hdist_lim : Tendsto (fun k ↦ dist (ps (φ k)).1 (ps (φ k)).2) atTop (𝓝 (dist p.1 p.2)) :=
      (continuous_dist.tendsto p).comp hφ_lim
    have hsub_lim : Tendsto (fun k : ℕ ↦ ε - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 ε) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
    have hε_le : ε ≤ dist p.1 p.2 := le_of_tendsto_of_tendsto hsub_lim hdist_lim
      (Filter.Eventually.of_forall fun k ↦ (hps_dist (φ k)).le)
    exact hε_le.trans (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hp₁ hp₂)

/-! ### Generalization of Whyburn's theorem and Whyburn's theorem -/

/-- If the singleton-fiber locus $X_1 = \{x \in X \mid \mathrm{card}(j^{-1}(\{x\})) = 1\}$ of a
continuous map $j : Y \to X$ from a compact space to a Hausdorff space is dense in $X$, then
$K = \overline{j^{-1}(X_1)}$ is a minimal closed surjecting set contained in every closed
surjecting set. -/
theorem isMinimalSurjectingClosed_closure_preimage_singleton_fibers {Y X : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace X] [T2Space X] {j : Y → X}
    (hj_cont : Continuous j) (hdense : Dense {x : X | (j ⁻¹' {x}).encard = 1}) :
    IsMinimalSurjectingClosed j (closure (j ⁻¹' {x : X | (j ⁻¹' {x}).encard = 1})) ∧
      ∀ F : Set Y, IsClosed F → j '' F = Set.univ →
        closure (j ⁻¹' {x : X | (j ⁻¹' {x}).encard = 1}) ⊆ F := by
  let X₁ : Set X := {x : X | (j ⁻¹' {x}).encard = 1}
  let K : Set Y := closure (j ⁻¹' X₁)
  have hsub : ∀ F : Set Y, IsClosed F → j '' F = Set.univ → K ⊆ F := fun F hF him ↦
    closure_minimal (fun y hy ↦ by
      rcases Set.encard_eq_one.mp hy with ⟨y₀, hy₀⟩
      have hyy₀ : y = y₀ := mem_singleton_iff.mp (hy₀ ▸ (rfl : y ∈ j ⁻¹' {j y}))
      rcases (him.symm ▸ mem_univ (j y) : j y ∈ j '' F) with ⟨y', hy'F, hy'eq⟩
      have hy'y₀ : y' = y₀ := mem_singleton_iff.mp (hy₀ ▸ (hy'eq : y' ∈ j ⁻¹' {j y}))
      exact (hyy₀.trans hy'y₀.symm) ▸ hy'F) hF
  have him_K : j '' K = Set.univ := by
    have hX₁_sub : X₁ ⊆ j '' K := fun x hx ↦ by
      rcases Set.encard_eq_one.mp hx with ⟨y, hy⟩
      have hjy : j y = x := by
        have hmem : y ∈ j ⁻¹' {x} := hy.symm ▸ mem_singleton y
        exact hmem
      exact ⟨y, subset_closure (show (j ⁻¹' {j y}).encard = 1 by rwa [hjy]), hjy⟩
    have hcl : closure X₁ ⊆ j '' K :=
      closure_minimal hX₁_sub (isClosed_closure.isCompact.image hj_cont).isClosed
    rw [hdense.closure_eq] at hcl
    exact top_unique hcl
  exact ⟨isMinimalSurjectingClosed_iff.mpr
    ⟨isClosed_closure, him_K, fun F hF hFK him ↦ Subset.antisymm hFK (hsub F hF him)⟩, hsub⟩

/-- For a continuous map $j : Y \to X$ from a compact space to a Hausdorff space, density of the
singleton-fiber locus $\{x \in X \mid \mathrm{card}(j^{-1}(\{x\})) = 1\}$ implies uniqueness of a
minimal closed surjecting set $K \subseteq Y$. -/
theorem existsUnique_isMinimalSurjectingClosed_of_dense_singleton_fibers {Y X : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace X] [T2Space X] {j : Y → X}
    (hj_cont : Continuous j) (hdense : Dense {x : X | (j ⁻¹' {x}).encard = 1}) :
    ∃! K : Set Y, IsMinimalSurjectingClosed j K := by
  rcases isMinimalSurjectingClosed_closure_preimage_singleton_fibers hj_cont hdense with
    ⟨hK, hsub⟩
  refine ⟨closure (j ⁻¹' {x : X | (j ⁻¹' {x}).encard = 1}), hK, fun K' hK' ↦ ?_⟩
  exact (hK'.eq_of_subset hK.isClosed (hsub K' hK'.isClosed hK'.image_eq_univ)
    hK.image_eq_univ).symm

/-- For a surjective map $j : Y \to X$ from a compact metric space, the singleton-fiber locus
equals $\bigcap_{n \in \mathbb{N}} \{x \in X \mid \mathrm{diam}(j^{-1}(\{x\})) < 1/(n+1)\}$. -/
private lemma singleton_fibers_eq_iInter_diam_lt {Y X : Type*} [MetricSpace Y] [CompactSpace Y]
    {j : Y → X} (hj_surj : Surjective j) :
    {x : X | (j ⁻¹' {x}).encard = 1} =
      ⋂ n : ℕ, {x : X | Metric.diam (j ⁻¹' {x}) < 1 / ((n : ℝ) + 1)} := by
  ext x
  simp only [mem_ofPred_eq, mem_iInter]
  refine ⟨fun hx n ↦ ?_, fun h ↦ ?_⟩
  · rcases Set.encard_eq_one.mp hx with ⟨y, hy⟩
    rw [hy, Metric.diam_singleton]
    positivity
  · rcases hj_surj x with ⟨y₀, hy₀⟩
    refine Set.encard_eq_one.mpr ⟨y₀, ext fun y ↦ ⟨fun hy ↦ by_contra fun hne ↦ ?_,
      fun hy ↦ (mem_singleton_iff.mp hy).symm ▸ hy₀⟩⟩
    rcases exists_nat_one_div_lt (dist_pos.mpr hne) with ⟨n, hn⟩
    linarith [h n, Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hy hy₀]

/-- Generalization of Whyburn's theorem: for a continuous surjection $j : Y \to X$ from a compact
metric space onto a metric space, there exists a unique minimal closed set $K \subseteq Y$ with
$j(K) = X$ if and only if $\{x \in X \mid \mathrm{card}(j^{-1}(\{x\})) = 1\}$ is dense in $X$. -/
theorem generalized_whyburn {Y X : Type*} [MetricSpace Y] [CompactSpace Y] [MetricSpace X]
    {j : Y → X} (hj_cont : Continuous j) (hj_surj : Surjective j) :
    (∃! K : Set Y, IsMinimalSurjectingClosed j K) ↔
      Dense {x : X | (j ⁻¹' {x}).encard = 1} := by
  refine ⟨fun huniq ↦ ?_,
    existsUnique_isMinimalSurjectingClosed_of_dense_singleton_fibers hj_cont⟩
  have hdiam_dense : ∀ ε : ℝ, 0 < ε → Dense {x : X | Metric.diam (j ⁻¹' {x}) < ε} := by
    intro ε hε
    by_contra hnot_dense
    let Sε : Set X := {x : X | Metric.diam (j ⁻¹' {x}) < ε}
    have hcompl_ne : (closure Sε)ᶜ.Nonempty :=
      nonempty_compl.mpr fun heq ↦ hnot_dense (dense_iff_closure_eq.mpr heq)
    rcases hcompl_ne with ⟨x₀, hx₀⟩
    rcases Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x₀ hx₀ with ⟨r, hr_pos, hball_r⟩
    have hball_ge : ∀ x ∈ Metric.ball x₀ r, ε ≤ Metric.diam (j ⁻¹' {x}) :=
      fun x hx ↦ not_lt.mp fun hxS ↦ hball_r hx (subset_closure hxS)
    rcases exists_quasicontinuous_selection hj_cont hj_surj with ⟨α, hα_inv, hα_qc⟩
    have hαx₀_mem : α x₀ ∈ j ⁻¹' Metric.ball x₀ r := by
      simp only [mem_preimage, hα_inv x₀, Metric.mem_ball_self hr_pos]
    rcases Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hj_cont) (α x₀) hαx₀_mem with
      ⟨δ₀, hδ₀_pos, hball_δ₀⟩
    set δ : ℝ := min (δ₀ / 2) (ε / 32)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by positivity)
    have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
    have hδ_lt_ε : δ < ε / 16 := (min_le_right _ _).trans_lt (by linarith)
    let Q : Set X := α ⁻¹' Metric.ball (α x₀) δ
    have hQ_qo : TopologicalSpace.IsQuasiopen Q :=
      TopologicalSpace.isQuasicontinuous_iff.mp hα_qc _ Metric.isOpen_ball
    let U : Set X := interior Q
    have hU_ne : U.Nonempty := hQ_qo.nonempty_interior ⟨x₀, Metric.mem_ball_self hδ_pos⟩
    let A : Set Y := α '' U
    have hA_ball : A ⊆ Metric.ball (α x₀) δ := by
      rintro _ ⟨u, huU, rfl⟩
      exact (interior_subset huU : u ∈ Q)
    have hjA : j '' A = U := by
      ext x
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hju⟩ ↦ hju ▸ (hα_inv u).symm ▸ hu,
        fun hx ↦ ⟨α x, ⟨x, hx, rfl⟩, hα_inv x⟩⟩
    have hU_ge : ∀ x ∈ U, ε ≤ Metric.diam (j ⁻¹' {x}) := fun x hxU ↦ by
      rcases (hjA.symm ▸ hxU : x ∈ j '' A) with ⟨y, hyA, rfl⟩
      exact hball_ge (j y) (hball_δ₀ (Metric.ball_subset_ball hδ_lt_δ₀.le (hA_ball hyA)))
    have hex_y' : ∀ y : A, ∃ y' : Y, j y' = j y.1 ∧ ε / 4 < dist y' y.1 := fun y ↦ by
      have hge : ε ≤ Metric.diam (j ⁻¹' {j y.1}) := hU_ge (j y.1) (hjA ▸ mem_image_of_mem j y.2)
      have hne : (j ⁻¹' {j y.1}).Nonempty := ⟨y.1, rfl⟩
      rcases exists_mem_dist_gt_of_lt_diam (c := ε / 2) hne (by linarith) with
        ⟨z₁, hz₁, z₂, hz₂, hdist_z⟩
      by_cases hz₁_gt : ε / 4 < dist z₁ y.1
      · exact ⟨z₁, hz₁, hz₁_gt⟩
      · refine ⟨z₂, hz₂, ?_⟩
        have htri : dist z₁ z₂ ≤ dist z₁ y.1 + dist y.1 z₂ := dist_triangle z₁ y.1 z₂
        rw [dist_comm y.1 z₂] at htri
        linarith [not_lt.mp hz₁_gt]
    choose φ hφ_eq hφ_dist using hex_y'
    let A' : Set Y := range φ
    have hjA' : j '' A' = U := by
      rw [← hjA]
      ext x
      simp only [A', mem_image, mem_range, exists_exists_eq_and, hφ_eq]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, hy⟩, fun ⟨y, hyA, hy⟩ ↦ ⟨⟨y, hyA⟩, hy⟩⟩
    have hsep : ∀ p ∈ A', ∀ q ∈ A, ε / 8 < dist p q := by
      rintro _ ⟨y, rfl⟩ q hqA
      have hyq : dist y.1 q < 2 * δ :=
        calc dist y.1 q ≤ dist y.1 (α x₀) + dist (α x₀) q := dist_triangle y.1 (α x₀) q
          _ < δ + δ := add_lt_add (Metric.mem_ball.mp (hA_ball y.2))
              (by rw [dist_comm]; exact Metric.mem_ball.mp (hA_ball hqA))
          _ = 2 * δ := by ring
      have htri : dist (φ y) y.1 ≤ dist (φ y) q + dist q y.1 := dist_triangle (φ y) q y.1
      rw [dist_comm q y.1] at htri
      linarith [hφ_dist y]
    have hcl_disj : ∀ z, ¬ (z ∈ closure A ∧ z ∈ closure A') := fun z ⟨hzA, hzA'⟩ ↦ by
      rcases Metric.mem_closure_iff.mp hzA (ε / 16) (by positivity) with ⟨q, hqA, hzq⟩
      rcases Metric.mem_closure_iff.mp hzA' (ε / 16) (by positivity) with ⟨p, hpA', hzp⟩
      have hpq : dist p q < ε / 8 :=
        calc dist p q ≤ dist p z + dist z q := dist_triangle p z q
          _ < ε / 16 + ε / 16 := add_lt_add (by rw [dist_comm]; exact hzp) hzq
          _ = ε / 8 := by ring
      exact not_lt_of_ge hpq.le (hsep p hpA' q hqA)
    let F : Set Y := closure A ∪ j ⁻¹' Uᶜ
    let F' : Set Y := closure A' ∪ j ⁻¹' Uᶜ
    have hUc_cl : IsClosed (j ⁻¹' Uᶜ) := isOpen_interior.isClosed_compl.preimage hj_cont
    have hj_sup : ∀ {B : Set Y}, j '' B = U → j '' (closure B ∪ j ⁻¹' Uᶜ) = Set.univ :=
      fun {B} hjB ↦ eq_univ_of_forall fun x ↦ by
        by_cases hxU : x ∈ U
        · exact image_mono (subset_closure.trans subset_union_left) (hjB.symm ▸ hxU)
        · rcases hj_surj x with ⟨y, rfl⟩
          exact ⟨y, Or.inr hxU, rfl⟩
    have hcore_sub : surjectingClosedCore j ⊆ j ⁻¹' Uᶜ := fun y hy ↦ by
      have hyF : y ∈ F :=
        surjectingClosedCore_subset (isClosed_closure.union hUc_cl) (hj_sup hjA) hy
      have hyF' : y ∈ F' :=
        surjectingClosedCore_subset (isClosed_closure.union hUc_cl) (hj_sup hjA') hy
      rcases hyF with hyA | hyUc
      · rcases hyF' with hyA' | hyUc'
        · exact False.elim (hcl_disj y ⟨hyA, hyA'⟩)
        · exact hyUc'
      · exact hyUc
    have hcore_univ : j '' surjectingClosedCore j = Set.univ :=
      (existsUnique_isMinimalSurjectingClosed_iff hj_cont hj_surj).mp huniq
    rcases hU_ne with ⟨u₀, hu₀U⟩
    rcases (hcore_univ.symm ▸ mem_univ u₀ : u₀ ∈ j '' surjectingClosedCore j) with
      ⟨y₀, hy₀_core, rfl⟩
    exact hcore_sub hy₀_core hu₀U
  have _ : CompactSpace X := hj_surj.compactSpace hj_cont
  have husc := upperSemicontinuous_diam_fiber hj_cont hj_surj
  rw [singleton_fibers_eq_iInter_diam_lt hj_surj]
  exact dense_iInter_of_isOpen_nat
    (fun n ↦ upperSemicontinuous_iff_isOpen_preimage.mp husc (1 / ((n : ℝ) + 1)))
    (fun n ↦ hdiam_dense (1 / ((n : ℝ) + 1)) (by positivity))

/-- Whyburn's theorem: for a continuous surjection $j : Y \to X$ from a compact metric space onto
a metric space, $j$ is irreducible if and only if $j$ is almost one-to-one. -/
theorem whyburn_irreducible_iff_isAlmostOneToOne {Y X : Type*} [MetricSpace Y] [CompactSpace Y]
    [MetricSpace X] {j : Y → X} (hj_cont : Continuous j) (hj_surj : Surjective j) :
    TopologicalSpace.IsIrreducibleMap j ↔ IsAlmostOneToOne j := by
  refine ⟨fun hj_irr ↦ ?_, isIrreducibleMap_of_isAlmostOneToOne hj_cont hj_surj⟩
  have hX₁_dense : Dense {x : X | (j ⁻¹' {x}).encard = 1} :=
    (generalized_whyburn hj_cont hj_surj).mp
      (existsUnique_isMinimalSurjectingClosed_of_isIrreducibleMap hj_irr)
  let X₁ : Set X := {x : X | (j ⁻¹' {x}).encard = 1}
  let Y₁ : Set Y := {y : Y | j ⁻¹' {j y} = {y}}
  have hjY₁ : j '' Y₁ = X₁ := by
    ext x
    simp only [X₁, Y₁, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy ▸ Set.encard_singleton y, fun hx ↦ ?_⟩
    rcases Set.encard_eq_one.mp hx with ⟨y, hy⟩
    have hjy : j y = x := by
      have hmem : y ∈ j ⁻¹' {x} := hy.symm ▸ mem_singleton y
      exact hmem
    exact ⟨y, by rwa [hjy], hjy⟩
  have hj_cl : j '' closure Y₁ = Set.univ := by
    have hX₁_sub : X₁ ⊆ j '' closure Y₁ := hjY₁ ▸ image_mono subset_closure
    have hcl : closure X₁ ⊆ j '' closure Y₁ :=
      closure_minimal hX₁_sub (isClosed_closure.isCompact.image hj_cont).isClosed
    rw [hX₁_dense.closure_eq] at hcl
    exact top_unique hcl
  exact isAlmostOneToOne_iff.mpr
    (hj_irr.eq_univ_of_isClosed_of_image_eq_univ isClosed_closure hj_cl)

/-! ### Planar L-shaped strict generalization witness -/

/-- The planar L-shaped compact set
$Y = ([0, 1] \times \{0\}) \cup (\{1\} \times [0, 1]) \subseteq \mathbb{R}^2$. -/
def LShapedSet : Set (ℝ × ℝ) :=
  (Set.Icc 0 1 ×ˢ ({0} : Set ℝ)) ∪ (({1} : Set ℝ) ×ˢ Set.Icc 0 1)

/-- Equational unfolding of `LShapedSet`. -/
theorem lShapedSet_def :
    LShapedSet = (Set.Icc 0 1 ×ˢ ({0} : Set ℝ)) ∪ (({1} : Set ℝ) ×ˢ Set.Icc 0 1) := by rfl

/-- Membership characterization for `LShapedSet`. -/
@[simp, grind =]
theorem mem_lShapedSet_iff {p : ℝ × ℝ} :
    p ∈ LShapedSet ↔ (p.1 ∈ Set.Icc 0 1 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 ∈ Set.Icc 0 1) := by
  simp [LShapedSet]

/-- `LShapedSet` is compact in $\mathbb{R}^2$. -/
theorem isCompact_lShapedSet : IsCompact LShapedSet :=
  (isCompact_Icc.prod isCompact_singleton).union (isCompact_singleton.prod isCompact_Icc)

/-- Type alias for the planar L-shaped compact metric space `LShapedSet`. -/
abbrev LShapedSpace : Type := LShapedSet

/-- Compactness instance on `LShapedSpace`. -/
instance instCompactSpaceLShapedSpace : CompactSpace LShapedSpace :=
  isCompact_iff_compactSpace.mp isCompact_lShapedSet

/-- First-coordinate projection $j : Y \to [0, 1]$ on `LShapedSpace`, sending
$(x, y) \mapsto x$. -/
def lShapedProj (p : LShapedSpace) : Set.Icc (0 : ℝ) 1 :=
  ⟨p.1.1, by
    rcases mem_lShapedSet_iff.mp p.2 with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact hx
    · rw [hx]; exact ⟨zero_le_one, le_rfl⟩⟩

/-- Equational unfolding of `lShapedProj`. -/
theorem lShapedProj_def (p : LShapedSpace) : (lShapedProj p : ℝ) = p.1.1 := by rfl

/-- Coercion of `lShapedProj p` to $\mathbb{R}$ equals `p.1.1`. -/
@[simp, grind =]
theorem coe_lShapedProj (p : LShapedSpace) : (lShapedProj p : ℝ) = p.1.1 := by rfl

/-- The horizontal base $[0, 1] \times \{0\}$ inside `LShapedSpace`. -/
def lShapedBase : Set LShapedSpace := {p : LShapedSpace | p.1.2 = 0}

/-- Equational unfolding of `lShapedBase`. -/
theorem lShapedBase_def : lShapedBase = {p : LShapedSpace | p.1.2 = 0} := by rfl

/-- Membership characterization for `lShapedBase`. -/
@[simp, grind =]
theorem mem_lShapedBase_iff {p : LShapedSpace} : p ∈ lShapedBase ↔ p.1.2 = 0 := by rfl

/-- The projection `lShapedProj` is continuous. -/
theorem continuous_lShapedProj : Continuous lShapedProj :=
  Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

/-- The projection `lShapedProj` is surjective onto $[0, 1]$. -/
theorem surjective_lShapedProj : Surjective lShapedProj := fun x ↦
  ⟨⟨(x.1, 0), mem_lShapedSet_iff.mpr (Or.inl ⟨x.2, rfl⟩)⟩, Subtype.ext rfl⟩

/-- The horizontal base `lShapedBase` ($[0, 1] \times \{0\}$) is a minimal closed surjecting set
for `lShapedProj`. -/
theorem isMinimalSurjectingClosed_lShapedBase :
    IsMinimalSurjectingClosed lShapedProj lShapedBase := by
  refine isMinimalSurjectingClosed_iff.mpr
    ⟨isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const, ?_,
      fun F _ hFsub hFim ↦ Subset.antisymm hFsub fun p hp ↦ ?_⟩
  · exact eq_univ_of_forall fun x ↦
      ⟨⟨(x.1, 0), mem_lShapedSet_iff.mpr (Or.inl ⟨x.2, rfl⟩)⟩, rfl, Subtype.ext rfl⟩
  · rcases (hFim.symm ▸ mem_univ (lShapedProj p) : lShapedProj p ∈ lShapedProj '' F) with
      ⟨q, hqF, hqp⟩
    have hq_eq : q = p := Subtype.ext (Prod.ext (congrArg Subtype.val hqp)
      ((mem_lShapedBase_iff.mp (hFsub hqF)).trans (mem_lShapedBase_iff.mp hp).symm))
    exact hq_eq ▸ hqF

/-- The singleton-fiber locus of `lShapedProj` in $[0, 1]$ is $[0, 1)$. -/
theorem singleton_fibers_lShapedProj :
    {x : Set.Icc (0 : ℝ) 1 | (lShapedProj ⁻¹' {x}).encard = 1} =
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1} := by
  ext x
  simp only [mem_ofPred_eq]
  refine ⟨fun hx ↦ by_contra fun hge ↦ ?_, fun hx_lt ↦ ?_⟩
  · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hge)
    let p₀ : LShapedSpace :=
      ⟨(1, 0), mem_lShapedSet_iff.mpr (Or.inl ⟨⟨zero_le_one, le_rfl⟩, rfl⟩)⟩
    let p₁ : LShapedSpace :=
      ⟨(1, 1), mem_lShapedSet_iff.mpr (Or.inr ⟨rfl, zero_le_one, le_rfl⟩)⟩
    rcases Set.encard_eq_one.mp hx with ⟨q, hq⟩
    have hp₀ : p₀ = q := mem_singleton_iff.mp (hq ▸ (Subtype.ext hx1.symm : p₀ ∈ _ ⁻¹' {x}))
    have hp₁ : p₁ = q := mem_singleton_iff.mp (hq ▸ (Subtype.ext hx1.symm : p₁ ∈ _ ⁻¹' {x}))
    exact zero_ne_one (congrArg (fun p : LShapedSpace ↦ p.1.2) (hp₀.trans hp₁.symm))
  · refine Set.encard_eq_one.mpr ⟨⟨(x.1, 0), mem_lShapedSet_iff.mpr (Or.inl ⟨x.2, rfl⟩)⟩, ?_⟩
    ext p
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ Subtype.ext rfl⟩
    have hp1 : p.1.1 = x.1 := congrArg Subtype.val hp
    rcases mem_lShapedSet_iff.mp p.2 with ⟨_, hp2⟩ | ⟨hp1', _⟩
    · exact Subtype.ext (Prod.ext hp1 hp2)
    · linarith

/-- The singleton-fiber locus of `lShapedProj` is dense in $[0, 1]$. -/
theorem dense_singleton_fibers_lShapedProj :
    Dense {x : Set.Icc (0 : ℝ) 1 | (lShapedProj ⁻¹' {x}).encard = 1} := by
  rw [singleton_fibers_lShapedProj, Metric.dense_iff]
  intro x ε hε
  rcases lt_or_eq_of_le x.2.2 with hx_lt | hx1
  · exact ⟨x, Metric.mem_ball_self hε, hx_lt⟩
  · set t : ℝ := max 0 (1 - ε / 2)
    have ht_lo : 0 ≤ t := le_max_left _ _
    have ht_lt : t < 1 := max_lt zero_lt_one (by linarith)
    refine ⟨⟨t, ht_lo, ht_lt.le⟩, ?_, ht_lt⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hx1]
    exact abs_lt.mpr ⟨by linarith [le_max_right (0 : ℝ) (1 - ε / 2)], by linarith⟩

/-- There exists a unique minimal closed surjecting set for `lShapedProj`
(namely `lShapedBase`). -/
theorem existsUnique_isMinimalSurjectingClosed_lShapedProj :
    ∃! K : Set LShapedSpace, IsMinimalSurjectingClosed lShapedProj K :=
  existsUnique_isMinimalSurjectingClosed_of_dense_singleton_fibers continuous_lShapedProj
    dense_singleton_fibers_lShapedProj

/-- The projection `lShapedProj` is not irreducible. -/
theorem not_isIrreducibleMap_lShapedProj : ¬ TopologicalSpace.IsIrreducibleMap lShapedProj := by
  intro hirr
  have heq : lShapedBase = Set.univ :=
    hirr.eq_univ_of_isClosed_of_image_eq_univ isMinimalSurjectingClosed_lShapedBase.isClosed
      isMinimalSurjectingClosed_lShapedBase.image_eq_univ
  let p₁ : LShapedSpace := ⟨(1, 1), mem_lShapedSet_iff.mpr (Or.inr ⟨rfl, zero_le_one, le_rfl⟩)⟩
  exact one_ne_zero (mem_lShapedBase_iff.mp (heq.symm ▸ mem_univ p₁))

/-- The projection `lShapedProj` is not almost one-to-one. -/
theorem not_isAlmostOneToOne_lShapedProj : ¬ IsAlmostOneToOne lShapedProj :=
  fun halm ↦ not_isIrreducibleMap_lShapedProj
    (isIrreducibleMap_of_isAlmostOneToOne continuous_lShapedProj surjective_lShapedProj halm)

/-! ### The split interval counterexample -/

/-- The underlying subset
$((0, 1] \times \{0\}) \cup ([0, 1) \times \{1\}) \subseteq \mathbb{R}^2$ of the split interval
$\ddot{\mathbb{I}}$. -/
def SplitIntervalSet : Set (ℝ × ℝ) :=
  (Set.Ioc 0 1 ×ˢ ({0} : Set ℝ)) ∪ (Set.Ico 0 1 ×ˢ ({1} : Set ℝ))

/-- Equational unfolding of `SplitIntervalSet`. -/
theorem splitIntervalSet_def :
    SplitIntervalSet = (Set.Ioc 0 1 ×ˢ ({0} : Set ℝ)) ∪ (Set.Ico 0 1 ×ˢ ({1} : Set ℝ)) := by rfl

/-- Membership characterization for `SplitIntervalSet`. -/
@[simp, grind =]
theorem mem_splitIntervalSet_iff {p : ℝ × ℝ} :
    p ∈ SplitIntervalSet ↔ (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0) ∨ (0 ≤ p.1 ∧ p.1 < 1 ∧ p.2 = 1) := by
  simp [SplitIntervalSet, and_assoc]

/-- The split interval $\ddot{\mathbb{I}} = ((0, 1] \times \{0\}) \cup ([0, 1) \times \{1\})$,
wrapped as a dedicated carrier structure so it carries the lexicographic order topology rather
than the planar Euclidean subspace topology. -/
@[ext]
structure SplitIntervalSpace where
  /-- Underlying coordinate pair $(x, y) \in \mathbb{R}^2$. -/
  val : ℝ × ℝ
  /-- Proof that $(x, y) \in ((0, 1] \times \{0\}) \cup ([0, 1) \times \{1\})$. -/
  property : val ∈ SplitIntervalSet

/-- Lexicographic linear order on `SplitIntervalSpace` lifted from
$\mathbb{R} \times_{\mathrm{lex}} \mathbb{R}$. -/
noncomputable instance instLinearOrderSplitIntervalSpace : LinearOrder SplitIntervalSpace :=
  LinearOrder.lift' (fun p : SplitIntervalSpace ↦ toLex p.val)
    (fun _ _ h ↦ SplitIntervalSpace.ext (congrArg ofLex h))

/-- Strict lexicographic order characterization on `SplitIntervalSpace`. -/
@[simp, grind =]
theorem splitIntervalSpace_lt_iff {p q : SplitIntervalSpace} :
    p < q ↔ p.val.1 < q.val.1 ∨ (p.val.1 = q.val.1 ∧ p.val.2 < q.val.2) :=
  Prod.Lex.lt_iff

/-- Weak lexicographic order characterization on `SplitIntervalSpace`. -/
@[simp, grind =]
theorem splitIntervalSpace_le_iff {p q : SplitIntervalSpace} :
    p ≤ q ↔ p.val.1 < q.val.1 ∨ (p.val.1 = q.val.1 ∧ p.val.2 ≤ q.val.2) :=
  Prod.Lex.le_iff

/-- Order topology on `SplitIntervalSpace` induced by its lexicographic linear order. -/
noncomputable instance instTopologicalSpaceSplitIntervalSpace :
    TopologicalSpace SplitIntervalSpace :=
  Preorder.topology SplitIntervalSpace

/-- `SplitIntervalSpace` carries the order topology of its lexicographic linear order. -/
instance instOrderTopologySplitIntervalSpace : OrderTopology SplitIntervalSpace := ⟨rfl⟩

/-- `SplitIntervalSpace` is Hausdorff in its lexicographic order topology. -/
instance instT2SpaceSplitIntervalSpace : T2Space SplitIntervalSpace := inferInstance

/-- Every point of `SplitIntervalSpace` has first coordinate in $[0, 1]$. -/
private lemma fst_mem_Icc_of_splitIntervalSpace (p : SplitIntervalSpace) :
    p.val.1 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases mem_splitIntervalSet_iff.mp p.property with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩
  · exact ⟨h0.le, h1⟩
  · exact ⟨h0, h1.le⟩

/-- Order isomorphism between `SplitIntervalSpace` and `Set.Icc (mk 0 true) (mk 1 false)` inside
`TopologicalSpace.SplitInterval`. -/
noncomputable def splitIntervalOrderIso :
    SplitIntervalSpace ≃o
      Set.Icc (TopologicalSpace.SplitInterval.mk 0 true)
        (TopologicalSpace.SplitInterval.mk 1 false) where
  toFun p := by
    classical
    refine ⟨TopologicalSpace.SplitInterval.mk ⟨p.val.1, fst_mem_Icc_of_splitIntervalSpace p⟩
      (decide (p.val.2 = 1)), ?_⟩
    rcases mem_splitIntervalSet_iff.mp p.property with ⟨h0, h1, hp2⟩ | ⟨h0, h1, hp2⟩
    · refine ⟨TopologicalSpace.SplitInterval.le_iff.mpr (Or.inl (Subtype.coe_lt_coe.mp h0)),
        TopologicalSpace.SplitInterval.le_iff.mpr ?_⟩
      rcases lt_or_eq_of_le h1 with hlt | heq
      · exact Or.inl (Subtype.coe_lt_coe.mp hlt)
      · exact Or.inr ⟨Subtype.ext heq, by simp [hp2]⟩
    · refine ⟨TopologicalSpace.SplitInterval.le_iff.mpr ?_,
        TopologicalSpace.SplitInterval.le_iff.mpr (Or.inl (Subtype.coe_lt_coe.mp h1))⟩
      rcases lt_or_eq_of_le h0 with hlt | heq
      · exact Or.inl (Subtype.coe_lt_coe.mp hlt)
      · exact Or.inr ⟨Subtype.ext heq, by simp [hp2]⟩
  invFun q :=
    ⟨((q.1.coord : ℝ), if q.1.side then 1 else 0), by
      rcases q with ⟨q, hq_lo, hq_hi⟩
      cases hside : q.side
      · rw [TopologicalSpace.SplitInterval.le_iff, hside] at hq_lo
        rcases hq_lo with hlt | ⟨_, hle⟩
        · exact mem_splitIntervalSet_iff.mpr
            (Or.inl ⟨Subtype.coe_lt_coe.mpr hlt, q.coord.2.2, rfl⟩)
        · exact absurd hle (by decide)
      · rw [TopologicalSpace.SplitInterval.le_iff, hside] at hq_hi
        rcases hq_hi with hlt | ⟨_, hle⟩
        · exact mem_splitIntervalSet_iff.mpr
            (Or.inr ⟨q.coord.2.1, Subtype.coe_lt_coe.mpr hlt, rfl⟩)
        · exact absurd hle (by decide)⟩
  left_inv p := by
    ext : 1
    refine Prod.ext rfl ?_
    rcases mem_splitIntervalSet_iff.mp p.property with ⟨_, _, hp2⟩ | ⟨_, _, hp2⟩ <;> simp [hp2]
  right_inv q := by
    apply Subtype.ext
    apply TopologicalSpace.SplitInterval.ext
    · exact Subtype.ext rfl
    · cases h : q.1.side <;> simp [h]
  map_rel_iff' {p q} := by
    classical
    change TopologicalSpace.SplitInterval.mk ⟨p.val.1, _⟩ (decide (p.val.2 = 1)) ≤
        TopologicalSpace.SplitInterval.mk ⟨q.val.1, _⟩ (decide (q.val.2 = 1)) ↔ p ≤ q
    rw [TopologicalSpace.SplitInterval.le_iff, splitIntervalSpace_le_iff]
    simp only [TopologicalSpace.SplitInterval.coord_mk, TopologicalSpace.SplitInterval.side_mk,
      ← Subtype.coe_lt_coe, Subtype.ext_iff]
    refine or_congr_right (and_congr_right fun _ ↦ ?_)
    rcases mem_splitIntervalSet_iff.mp p.property with ⟨_, _, hp2⟩ | ⟨_, _, hp2⟩ <;>
      rcases mem_splitIntervalSet_iff.mp q.property with ⟨_, _, hq2⟩ | ⟨_, _, hq2⟩ <;>
      simp [hp2, hq2]; norm_num

/-- Homeomorphism between `SplitIntervalSpace` and `Set.Icc (mk 0 true) (mk 1 false)` inside
`TopologicalSpace.SplitInterval`. -/
noncomputable def splitIntervalHomeomorph :
    SplitIntervalSpace ≃ₜ
      Set.Icc (TopologicalSpace.SplitInterval.mk 0 true)
        (TopologicalSpace.SplitInterval.mk 1 false) :=
  splitIntervalOrderIso.toHomeomorph

/-- `SplitIntervalSpace` is compact in its lexicographic order topology. -/
instance instCompactSpaceSplitIntervalSpace : CompactSpace SplitIntervalSpace := by
  have _ : CompactSpace
      (Set.Icc (TopologicalSpace.SplitInterval.mk 0 true)
        (TopologicalSpace.SplitInterval.mk 1 false)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  exact splitIntervalHomeomorph.symm.compactSpace

/-- `SplitIntervalSpace` is not second-countable. -/
theorem not_secondCountableTopology_splitIntervalSpace :
    ¬ SecondCountableTopology SplitIntervalSpace := by
  intro hsc
  rcases TopologicalSpace.exists_countable_basis SplitIntervalSpace with ⟨ℬ, hℬ_cnt, -, hℬ_basis⟩
  let p₀ : Set.Ioo (0 : ℝ) 1 → SplitIntervalSpace := fun t ↦
    ⟨(t.1, 0), mem_splitIntervalSet_iff.mpr (Or.inl ⟨t.2.1, t.2.2.le, rfl⟩)⟩
  let p₁ : Set.Ioo (0 : ℝ) 1 → SplitIntervalSpace := fun t ↦
    ⟨(t.1, 1), mem_splitIntervalSet_iff.mpr (Or.inr ⟨t.2.1.le, t.2.2, rfl⟩)⟩
  have hex : ∀ t : Set.Ioo (0 : ℝ) 1, ∃ B : ℬ, p₁ t ∈ B.1 ∧ B.1 ⊆ Set.Ioi (p₀ t) := fun t ↦ by
    have hlt : p₀ t < p₁ t := splitIntervalSpace_lt_iff.mpr (Or.inr ⟨rfl, zero_lt_one⟩)
    rcases hℬ_basis.exists_subset_of_mem_open hlt isOpen_Ioi with ⟨B, hBℬ, hp₁B, hBsub⟩
    exact ⟨⟨B, hBℬ⟩, hp₁B, hBsub⟩
  choose g hg_mem hg_sub using hex
  have hle_of_eq : ∀ {a b : Set.Ioo (0 : ℝ) 1}, g a = g b → (b : ℝ) ≤ (a : ℝ) :=
    fun {a b} hab ↦ by
      rcases splitIntervalSpace_lt_iff.mp (hg_sub b (hab ▸ hg_mem a)) with h1 | ⟨h1, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h1
  have hginj : Injective g := fun a b hab ↦
    Subtype.ext (le_antisymm (hle_of_eq hab.symm) (hle_of_eq hab))
  have _ : Countable ℬ := hℬ_cnt.to_subtype
  have hle_card : Cardinal.mk (Set.Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 :=
    (Cardinal.mk_le_of_injective hginj).trans Cardinal.mk_le_aleph0
  rw [Cardinal.mk_Ioo_real zero_lt_one] at hle_card
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle_card

/-- `SplitIntervalSpace` is not metrizable. -/
theorem not_metrizableSpace_splitIntervalSpace :
    ¬ TopologicalSpace.MetrizableSpace SplitIntervalSpace := by
  intro hmet
  exact not_secondCountableTopology_splitIntervalSpace inferInstance

/-- First-coordinate projection $j : \ddot{\mathbb{I}} \to [0, 1]$ sending $(x, y) \mapsto x$. -/
def splitIntervalProj (p : SplitIntervalSpace) : Set.Icc (0 : ℝ) 1 :=
  ⟨p.val.1, fst_mem_Icc_of_splitIntervalSpace p⟩

/-- Equational unfolding of `splitIntervalProj`. -/
theorem splitIntervalProj_def (p : SplitIntervalSpace) :
    (splitIntervalProj p : ℝ) = p.val.1 := by rfl

/-- Coercion of `splitIntervalProj p` to $\mathbb{R}$ equals `p.val.1`. -/
@[simp, grind =]
theorem coe_splitIntervalProj (p : SplitIntervalSpace) :
    (splitIntervalProj p : ℝ) = p.val.1 := by rfl

/-- `splitIntervalProj` is continuous with respect to the lexicographic order topology. -/
theorem continuous_splitIntervalProj : Continuous splitIntervalProj := by
  refine Continuous.subtype_mk ?_ _
  rw [OrderTopology.continuous_iff]
  intro r
  refine ⟨?_, ?_⟩
  · by_cases hr0 : r < 0
    · convert isOpen_univ
      exact eq_univ_of_forall fun p ↦ hr0.trans_le (fst_mem_Icc_of_splitIntervalSpace p).1
    · by_cases hr1 : 1 ≤ r
      · convert isOpen_empty
        exact eq_empty_of_forall_notMem fun p (hp : r < p.val.1) ↦
          not_lt_of_ge ((fst_mem_Icc_of_splitIntervalSpace p).2.trans hr1) hp
      · let qr : SplitIntervalSpace :=
          ⟨(r, 1), mem_splitIntervalSet_iff.mpr (Or.inr ⟨not_lt.mp hr0, not_le.mp hr1, rfl⟩)⟩
        have heq : (fun p : SplitIntervalSpace ↦ p.val.1) ⁻¹' Set.Ioi r = Set.Ioi qr := by
          ext p
          simp only [mem_preimage, mem_Ioi, splitIntervalSpace_lt_iff, qr]
          refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, h2⟩ ↦ ?_⟩
          rcases mem_splitIntervalSet_iff.mp p.property with ⟨_, _, hp2⟩ | ⟨_, _, hp2⟩ <;>
            linarith
        exact heq ▸ isOpen_Ioi
  · by_cases hr0 : r ≤ 0
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun p (hp : p.val.1 < r) ↦
        not_lt_of_ge (hr0.trans (fst_mem_Icc_of_splitIntervalSpace p).1) hp
    · by_cases hr1 : 1 < r
      · convert isOpen_univ
        exact eq_univ_of_forall fun p ↦
          (fst_mem_Icc_of_splitIntervalSpace p).2.trans_lt hr1
      · let pr : SplitIntervalSpace :=
          ⟨(r, 0), mem_splitIntervalSet_iff.mpr (Or.inl ⟨not_le.mp hr0, not_lt.mp hr1, rfl⟩)⟩
        have heq : (fun p : SplitIntervalSpace ↦ p.val.1) ⁻¹' Set.Iio r = Set.Iio pr := by
          ext p
          simp only [mem_preimage, mem_Iio, splitIntervalSpace_lt_iff, pr]
          refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, h2⟩ ↦ ?_⟩
          rcases mem_splitIntervalSet_iff.mp p.property with ⟨_, _, hp2⟩ | ⟨_, _, hp2⟩ <;>
            linarith
        exact heq ▸ isOpen_Iio

/-- `splitIntervalProj` is surjective onto $[0, 1]$. -/
theorem surjective_splitIntervalProj : Surjective splitIntervalProj := fun x ↦ by
  rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
  · exact ⟨⟨(0, 1), mem_splitIntervalSet_iff.mpr (Or.inr ⟨le_rfl, zero_lt_one, rfl⟩)⟩,
      Subtype.ext hx0⟩
  · exact ⟨⟨(x.1, 0), mem_splitIntervalSet_iff.mpr (Or.inl ⟨hx0, x.2.2, rfl⟩)⟩, Subtype.ext rfl⟩

/-- `splitIntervalProj` is an irreducible continuous surjection onto $[0, 1]$. -/
theorem isIrreducibleMap_splitIntervalProj :
    TopologicalSpace.IsIrreducibleMap splitIntervalProj := by
  refine TopologicalSpace.isIrreducibleMap_iff.mpr
    ⟨continuous_splitIntervalProj, surjective_splitIntervalProj, fun F hF him ↦ ?_⟩
  rw [← compl_empty_iff]
  by_contra hne
  rcases nonempty_iff_ne_empty.mpr hne with ⟨p, hpFc⟩
  have hFc_nhds : Fᶜ ∈ 𝓝 p := hF.isOpen_compl.mem_nhds hpFc
  rcases mem_splitIntervalSet_iff.mp p.property with ⟨hp0, hp1, hp2⟩ | ⟨hp0, hp1, hp2⟩
  · let pbot : SplitIntervalSpace :=
      ⟨(0, 1), mem_splitIntervalSet_iff.mpr (Or.inr ⟨le_rfl, zero_lt_one, rfl⟩)⟩
    have hpbot_lt : pbot < p := splitIntervalSpace_lt_iff.mpr (Or.inl hp0)
    rcases exists_Ioc_subset_of_mem_nhds hFc_nhds ⟨pbot, hpbot_lt⟩ with ⟨l, hlp, hIoc⟩
    have hl_lt : l.val.1 < p.val.1 := by
      rcases splitIntervalSpace_lt_iff.mp hlp with h | ⟨_, h2⟩
      · exact h
      · rcases mem_splitIntervalSet_iff.mp l.property with ⟨_, _, hl2⟩ | ⟨_, _, hl2⟩ <;> linarith
    set z : ℝ := (l.val.1 + p.val.1) / 2 with hz_def
    have hl_mem := fst_mem_Icc_of_splitIntervalSpace l
    have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hl_mem.1, hz_def], by linarith [hz_def]⟩
    rcases (him.symm ▸ mem_univ (⟨z, hz_mem⟩ : Set.Icc (0 : ℝ) 1) : _ ∈ splitIntervalProj '' F)
      with ⟨q, hqF, hqz⟩
    have hq1 : q.val.1 = z := congrArg Subtype.val hqz
    exact hIoc ⟨splitIntervalSpace_lt_iff.mpr (Or.inl (by linarith [hz_def])),
      splitIntervalSpace_le_iff.mpr (Or.inl (by linarith [hz_def]))⟩ hqF
  · let ptop : SplitIntervalSpace :=
      ⟨(1, 0), mem_splitIntervalSet_iff.mpr (Or.inl ⟨zero_lt_one, le_rfl, rfl⟩)⟩
    have hp_lt_top : p < ptop := splitIntervalSpace_lt_iff.mpr (Or.inl hp1)
    rcases exists_Ico_subset_of_mem_nhds hFc_nhds ⟨ptop, hp_lt_top⟩ with ⟨u, hpu, hIco⟩
    have hp_lt_u : p.val.1 < u.val.1 := by
      rcases splitIntervalSpace_lt_iff.mp hpu with h | ⟨_, h2⟩
      · exact h
      · rcases mem_splitIntervalSet_iff.mp u.property with ⟨_, _, hu2⟩ | ⟨_, _, hu2⟩ <;> linarith
    set z : ℝ := (p.val.1 + u.val.1) / 2 with hz_def
    have hu_mem := fst_mem_Icc_of_splitIntervalSpace u
    have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz_def], by linarith [hu_mem.2, hz_def]⟩
    rcases (him.symm ▸ mem_univ (⟨z, hz_mem⟩ : Set.Icc (0 : ℝ) 1) : _ ∈ splitIntervalProj '' F)
      with ⟨q, hqF, hqz⟩
    have hq1 : q.val.1 = z := congrArg Subtype.val hqz
    exact hIco ⟨splitIntervalSpace_le_iff.mpr (Or.inl (by linarith [hz_def])),
      splitIntervalSpace_lt_iff.mpr (Or.inl (by linarith [hz_def]))⟩ hqF

/-- `splitIntervalProj` has a unique minimal closed surjecting set (namely `Set.univ`). -/
theorem existsUnique_isMinimalSurjectingClosed_splitIntervalProj :
    ∃! K : Set SplitIntervalSpace, IsMinimalSurjectingClosed splitIntervalProj K :=
  existsUnique_isMinimalSurjectingClosed_of_isIrreducibleMap isIrreducibleMap_splitIntervalProj

/-- The singleton-fiber locus of `splitIntervalProj` in $[0, 1]$ is $\{0, 1\}$. -/
theorem singleton_fibers_splitIntervalProj :
    {x : Set.Icc (0 : ℝ) 1 | (splitIntervalProj ⁻¹' {x}).encard = 1} = {0, 1} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hx ↦ by_contra fun hnot ↦ ?_, ?_⟩
  · push Not at hnot
    have hx0 : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (fun h ↦ hnot.1 (Subtype.ext h.symm))
    have hx1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 (fun h ↦ hnot.2 (Subtype.ext h))
    let q₀ : SplitIntervalSpace :=
      ⟨(x.1, 0), mem_splitIntervalSet_iff.mpr (Or.inl ⟨hx0, x.2.2, rfl⟩)⟩
    let q₁ : SplitIntervalSpace :=
      ⟨(x.1, 1), mem_splitIntervalSet_iff.mpr (Or.inr ⟨x.2.1, hx1, rfl⟩)⟩
    rcases Set.encard_eq_one.mp hx with ⟨q, hq⟩
    have hq₀ : q₀ = q := mem_singleton_iff.mp (hq ▸ (Subtype.ext rfl : q₀ ∈ _ ⁻¹' {x}))
    have hq₁ : q₁ = q := mem_singleton_iff.mp (hq ▸ (Subtype.ext rfl : q₁ ∈ _ ⁻¹' {x}))
    exact zero_ne_one (congrArg (fun p : SplitIntervalSpace ↦ p.val.2) (hq₀.trans hq₁.symm))
  · rintro (rfl | rfl)
    · refine Set.encard_eq_one.mpr
        ⟨⟨(0, 1), mem_splitIntervalSet_iff.mpr (Or.inr ⟨le_rfl, zero_lt_one, rfl⟩)⟩, ?_⟩
      ext p
      simp only [mem_preimage, mem_singleton_iff]
      refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ Subtype.ext rfl⟩
      have hp1 : p.val.1 = 0 := congrArg Subtype.val hp
      rcases mem_splitIntervalSet_iff.mp p.property with ⟨h0, _, _⟩ | ⟨_, _, hp2⟩
      · linarith
      · exact SplitIntervalSpace.ext (Prod.ext hp1 hp2)
    · refine Set.encard_eq_one.mpr
        ⟨⟨(1, 0), mem_splitIntervalSet_iff.mpr (Or.inl ⟨zero_lt_one, le_rfl, rfl⟩)⟩, ?_⟩
      ext p
      simp only [mem_preimage, mem_singleton_iff]
      refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ Subtype.ext rfl⟩
      have hp1 : p.val.1 = 1 := congrArg Subtype.val hp
      rcases mem_splitIntervalSet_iff.mp p.property with ⟨_, _, hp2⟩ | ⟨_, h1, _⟩
      · exact SplitIntervalSpace.ext (Prod.ext hp1 hp2)
      · linarith

/-- The singleton-fiber locus of `splitIntervalProj` is not dense in $[0, 1]$. -/
theorem not_dense_singleton_fibers_splitIntervalProj :
    ¬ Dense {x : Set.Icc (0 : ℝ) 1 | (splitIntervalProj ⁻¹' {x}).encard = 1} := by
  rw [singleton_fibers_splitIntervalProj, dense_iff_closure_eq]
  intro heq
  have hcl : IsClosed ({0, 1} : Set (Set.Icc (0 : ℝ) 1)) :=
    ((finite_singleton 1).insert 0).isClosed
  rw [hcl.closure_eq] at heq
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  rcases (heq.symm ▸ mem_univ mid : mid ∈ ({0, 1} : Set (Set.Icc (0 : ℝ) 1))) with h0 | h1
  · have h := congrArg Subtype.val h0; norm_num [mid] at h
  · have h := congrArg Subtype.val h1; norm_num [mid] at h

/-- `splitIntervalProj` is not almost one-to-one. -/
theorem not_isAlmostOneToOne_splitIntervalProj : ¬ IsAlmostOneToOne splitIntervalProj := by
  rw [isAlmostOneToOne_iff]
  intro heq
  let pbot : SplitIntervalSpace :=
    ⟨(0, 1), mem_splitIntervalSet_iff.mpr (Or.inr ⟨le_rfl, zero_lt_one, rfl⟩)⟩
  let ptop : SplitIntervalSpace :=
    ⟨(1, 0), mem_splitIntervalSet_iff.mpr (Or.inl ⟨zero_lt_one, le_rfl, rfl⟩)⟩
  have hsub : {p : SplitIntervalSpace | splitIntervalProj ⁻¹' {splitIntervalProj p} = {p}} ⊆
      ({pbot, ptop} : Set SplitIntervalSpace) := fun p hp ↦ by
    have henc : (splitIntervalProj ⁻¹' {splitIntervalProj p}).encard = 1 :=
      hp ▸ Set.encard_singleton p
    rcases (singleton_fibers_splitIntervalProj ▸ henc :
        splitIntervalProj p ∈ ({0, 1} : Set (Set.Icc (0 : ℝ) 1))) with h0 | h1
    · have hp1 : p.val.1 = 0 := congrArg Subtype.val h0
      rcases mem_splitIntervalSet_iff.mp p.property with ⟨hpos, _, _⟩ | ⟨_, _, hp2⟩
      · linarith
      · exact Or.inl (SplitIntervalSpace.ext (Prod.ext hp1 hp2))
    · have hp1 : p.val.1 = 1 := congrArg Subtype.val h1
      rcases mem_splitIntervalSet_iff.mp p.property with ⟨_, _, hp2⟩ | ⟨_, hlt, _⟩
      · exact Or.inr (SplitIntervalSpace.ext (Prod.ext hp1 hp2))
      · linarith
  have hcl := closure_minimal hsub (isClosed_singleton.union isClosed_singleton)
  rw [heq] at hcl
  let pmid : SplitIntervalSpace :=
    ⟨(1 / 2, 0), mem_splitIntervalSet_iff.mpr (Or.inl ⟨by norm_num, by norm_num, rfl⟩)⟩
  rcases hcl (mem_univ pmid) with hbot | htop
  · have h := congrArg (fun p : SplitIntervalSpace ↦ p.val.1) hbot; norm_num [pmid, pbot] at h
  · have h := congrArg (fun p : SplitIntervalSpace ↦ p.val.1) htop; norm_num [pmid, ptop] at h

end Papers.arxiv_2011_13460
