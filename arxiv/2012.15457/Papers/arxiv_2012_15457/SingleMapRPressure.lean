module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Zheng, Qian Xiao, "Topological
   $R$-pressure and topological pressure of free semigroup actions", arXiv:2012.15457,
   https://arxiv.org/abs/2012.15457. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import Mathlib.Data.Set.Card

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Single-Map Topological $r$-Entropy and Topological $r$-Pressure

This module formalizes the single-map topological $r$-entropy and topological $r$-pressure
preliminaries under standard Lean axioms, including single-map $r$-Bowen balls,
$(n, \varepsilon, r, f)$-spanning sets, finite subcover extraction on compact spaces, topological
$r$-entropy $h_r(f)$, topological $r$-pressure $P_r(f, \varphi)$, elementary calculus and
comparison with standard Bowen--Walters topological pressure, the real binomial tail inequality,
and the small-$r$ convergence theorems $P_r(f, \varphi) \to P(f, \varphi)$ and $h_r(f) \to h(f)$
as $r \to 0^+$.

## Main declarations

- `Papers.«arxiv-2012.15457».singleRBall`, `Papers.«arxiv-2012.15457».IsSingleRSpanning`:
  single-map $r$-Bowen balls and $(n, \varepsilon, r, f)$-spanning sets, together with openness,
  symmetry, monotonicity, Bowen-ball inclusion, and compact finite-subcover extraction.
- `Papers.«arxiv-2012.15457».singleRSpanCard`, `Papers.«arxiv-2012.15457».singleREntropyEps`,
  `Papers.«arxiv-2012.15457».singleREntropy`: single-map spanning cardinalities and topological
  $r$-entropy $h_r(f)$ in `EReal`, with finite-set reduction and right-hand $\varepsilon \to 0^+$
  convergence.
- `Papers.«arxiv-2012.15457».singleRSpanPartitionSum`,
  `Papers.«arxiv-2012.15457».singleRPressureEps`, `Papers.«arxiv-2012.15457».singleRPressure`:
  single-map $r$-spanning partition sums and topological $r$-pressure $P_r(f, \varphi)$ in `EReal`,
  with arbitrary-subset infimum equivalence, zero-potential entropy recovery, potential calculus,
  antitonicity in $r$, and upper bound by `Dynamics.topologicalPressure`.
- `Papers.«arxiv-2012.15457».binomial_r_tail_sum_le`,
  `Papers.«arxiv-2012.15457».tendsto_binary_entropy_zero`: real binomial tail inequality for
  $0 < r \le 1 / 2$ and vanishing of binary Shannon entropy at $0^+$.
- `Papers.«arxiv-2012.15457».tendsto_singleRPressure_topologicalPressure`,
  `Papers.«arxiv-2012.15457».tendsto_singleREntropy_coverEntropy`: convergence of $P_r(f, \varphi)$
  to $P(f, \varphi)$ and of $h_r(f)$ to $h(f)$ as $r \to 0^+$ on compact metric spaces.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.15457v1`), Section 1
(lines 81--137):

- Lines 81--88 ($B(x, n, \varepsilon, r, f)$ and $(n, \varepsilon, r, f)$-spanning sets):
  `singleRBall`, `IsSingleRSpanning`, `isOpen_singleRBall`,
  `IsSingleRSpanning.exists_finset_subset`, `exists_finset_isSingleRSpanning`.
- Lines 89--98 ($r_n(f, \varepsilon, r)$, $h_r(f, \varepsilon)$, $h_r(f)$):
  `singleRSpanCard`, `singleRSpanCard_eq_iInf_finset`, `singleREntropyEps`, `singleREntropy`,
  `tendsto_singleREntropyEps`.
- Lines 99--105 (Theorem 1.1, citing Ren et al. Corollary 2.5):
  `tendsto_singleREntropy_coverEntropy`.
- Lines 119--129 ($Q_n(f, \varphi, \varepsilon, r)$ and $P_r(f, \varphi)$) and Section 3,
  Remark 3.2 (`\label{1234}`, $m = 1$ comparison):
  `singleRSpanPartitionSum`, `singleRSpanPartitionSum_eq_iInf_set`, `singleRPressureEps`,
  `singleRPressure`, `tendsto_singleRPressureEps`, `singleRPressure_zero`,
  `singleRPressure_le_topologicalPressure`.
- Lines 130--136 (Theorem 1.3, `\label{222}`, citing Chen Corollary 3.2.2):
  `binomial_r_tail_sum_le`, `tendsto_binary_entropy_zero`,
  `tendsto_singleRPressure_topologicalPressure`.

## Formalization notes

On the empty compact metric space, both $P_r(f, \varphi)$ and $P(f, \varphi)$
evaluate to $\bot$ (`-∞` in `EReal`), so Theorems 1.1 and 1.3 hold without an extra nonemptiness
hypothesis.
-/

@[expose] public section

open scoped ENNReal NNReal Topology Uniformity SetRel

namespace Papers.arxiv_2012_15457

/-! ### Single-map $r$-Bowen balls and $(n, \varepsilon, r, f)$-spanning sets -/

section SingleRBall

variable {X : Type*} [PseudoMetricSpace X]

/-- Single-map $r$-Bowen ball $B(x, n, \varepsilon, r, f)$, consisting of all points $y \in X$
whose orbit stays $\varepsilon$-close to that of $x$ for strictly more than $(1 - r) n$ of the
first $n$ iterates. -/
def singleRBall (f : X → X) (x : X) (n : ℕ) (ε r : ℝ) : Set X :=
  {y : X | 1 - r <
    (((Finset.range n).filter (fun i ↦ dist (f^[i] x) (f^[i] y) < ε)).card : ℝ) / (n : ℝ)}

/-- Definitional unfolding of `singleRBall`. -/
theorem singleRBall_def (f : X → X) (x : X) (n : ℕ) (ε r : ℝ) :
    singleRBall f x n ε r = {y : X | 1 - r <
      (((Finset.range n).filter (fun i ↦ dist (f^[i] x) (f^[i] y) < ε)).card : ℝ) / (n : ℝ)} := rfl

/-- Membership characterization for `singleRBall`. -/
@[simp, grind =]
theorem mem_singleRBall_iff {f : X → X} {x y : X} {n : ℕ} {ε r : ℝ} :
    y ∈ singleRBall f x n ε r ↔ 1 - r <
      (((Finset.range n).filter (fun i ↦ dist (f^[i] x) (f^[i] y) < ε)).card : ℝ) / (n : ℝ) :=
  Iff.rfl

/-- Multiplicative membership characterization for `singleRBall` when `1 ≤ n`. -/
theorem mem_singleRBall_iff_mul {f : X → X} {x y : X} {n : ℕ} (hn : 1 ≤ n) {ε r : ℝ} :
    y ∈ singleRBall f x n ε r ↔ (1 - r) * (n : ℝ) <
      (((Finset.range n).filter (fun i ↦ dist (f^[i] x) (f^[i] y) < ε)).card : ℝ) := by
  rw [mem_singleRBall_iff, lt_div_iff₀ (Nat.cast_pos.mpr hn)]

/-- Symmetry of membership in `singleRBall` with respect to the center and test point. -/
theorem mem_singleRBall_comm {f : X → X} {x y : X} {n : ℕ} {ε r : ℝ} :
    y ∈ singleRBall f x n ε r ↔ x ∈ singleRBall f y n ε r := by
  simp only [mem_singleRBall_iff, dist_comm]

/-- Every center `x` belongs to `singleRBall f x n ε r` when `1 ≤ n`, `0 < ε`, and `0 < r`. -/
theorem self_mem_singleRBall {f : X → X} (x : X) {n : ℕ} (hn : 1 ≤ n) {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) : x ∈ singleRBall f x n ε r := by
  rw [mem_singleRBall_iff_mul hn]
  have hfilt : (Finset.range n).filter (fun i ↦ dist (f^[i] x) (f^[i] x) < ε) = Finset.range n :=
    Finset.filter_eq_self.mpr fun _ _ ↦ by simpa using hε
  rw [hfilt, Finset.card_range]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  nlinarith

/-- Monotonicity of `singleRBall` in the radius parameter `ε`. -/
theorem singleRBall_mono_eps {f : X → X} {x : X} {n : ℕ} {ε₁ ε₂ r : ℝ} (hε : ε₁ ≤ ε₂) :
    singleRBall f x n ε₁ r ⊆ singleRBall f x n ε₂ r := fun _ hy ↦
  (mem_singleRBall_iff.mp hy).trans_le <| div_le_div_of_nonneg_right
    (Nat.cast_le.mpr <| Finset.card_le_card fun _ hi ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans_le hε⟩)
    (Nat.cast_nonneg n)

/-- Monotonicity of `singleRBall` in the proportion parameter `r`. -/
theorem singleRBall_mono_r {f : X → X} {x : X} {n : ℕ} {ε r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    singleRBall f x n ε r₁ ⊆ singleRBall f x n ε r₂ := fun _ hy ↦ by
  rw [mem_singleRBall_iff] at hy ⊢; linarith

/-- The standard open Bowen ball `{y | ∀ i < n, dist (f^[i] x) (f^[i] y) < ε}` is contained in
`singleRBall f x n ε r` whenever `1 ≤ n` and `0 < r`. -/
theorem bowenSet_subset_singleRBall {f : X → X} {x : X} {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {r : ℝ}
    (hr : 0 < r) : {y : X | ∀ i < n, dist (f^[i] x) (f^[i] y) < ε} ⊆ singleRBall f x n ε r := by
  intro y hy
  rw [mem_singleRBall_iff_mul hn]
  have hfilt : (Finset.range n).filter (fun i ↦ dist (f^[i] x) (f^[i] y) < ε) = Finset.range n :=
    Finset.filter_eq_self.mpr fun i hi ↦ hy i (Finset.mem_range.mp hi)
  rw [hfilt, Finset.card_range]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  nlinarith

/-- `Dynamics.bowenBall f n x ε` is contained in `singleRBall f x n ε r` when `1 ≤ n` and
`0 < r`. -/
theorem bowenBall_subset_singleRBall {f : X → X} {x : X} {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {r : ℝ}
    (hr : 0 < r) : Dynamics.bowenBall f n x ε ⊆ singleRBall f x n ε r := fun _ hy ↦
  bowenSet_subset_singleRBall hn ε hr fun i hi ↦ by
    rw [dist_comm]; exact Dynamics.mem_bowenBall_iff.mp hy i hi

/-- For the identity map `id`, `singleRBall` coincides with `Metric.ball x ε` when `1 ≤ n`,
`0 < r`, and `r ≤ 1`. -/
theorem singleRBall_id (x : X) {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    singleRBall id x n ε r = Metric.ball x ε := by
  ext y
  rw [mem_singleRBall_iff_mul hn, Metric.mem_ball, dist_comm]
  simp only [Function.iterate_id, id_eq]
  by_cases hd : dist x y < ε
  · rw [Finset.filter_eq_self.mpr fun _ _ ↦ hd, Finset.card_range]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact ⟨fun _ ↦ hd, fun _ ↦ by nlinarith⟩
  · rw [Finset.filter_eq_empty_iff.mpr fun _ _ ↦ hd, Finset.card_empty, Nat.cast_zero]
    have hnonneg : 0 ≤ (1 - r) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg n)
    exact ⟨fun hlt ↦ absurd hlt (not_lt_of_ge hnonneg), fun hlt ↦ absurd hlt hd⟩

/-- When `f` is continuous, every `singleRBall f x n ε r` is an open subset of `X`. -/
theorem isOpen_singleRBall {f : X → X} (hf : Continuous f) (x : X) (n : ℕ) (ε r : ℝ) :
    IsOpen (singleRBall f x n ε r) := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  let S : Finset ℕ := (Finset.range n).filter (fun i ↦ dist (f^[i] x) (f^[i] y) < ε)
  refine ⟨⋂ i ∈ S, {z : X | dist (f^[i] x) (f^[i] z) < ε}, fun z hz ↦ ?_,
    isOpen_biInter_finset fun i _ ↦ isOpen_Iio.preimage (continuous_const.dist (hf.iterate i)),
    Set.mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
  rw [mem_singleRBall_iff] at hy ⊢
  refine hy.trans_le (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
  exact Nat.cast_le.mpr <| Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, Set.mem_iInter₂.mp hz i hi⟩

/-- A subset `F ⊆ X` is an `(n, ε, r, f)`-spanning set of `X` if every `x : X` belongs to
`singleRBall f y n ε r` for some `y ∈ F`. -/
def IsSingleRSpanning (f : X → X) (n : ℕ) (ε r : ℝ) (F : Set X) : Prop :=
  ∀ x : X, ∃ y ∈ F, x ∈ singleRBall f y n ε r

/-- Definitional unfolding of `IsSingleRSpanning`. -/
theorem isSingleRSpanning_def (f : X → X) (n : ℕ) (ε r : ℝ) (F : Set X) :
    IsSingleRSpanning f n ε r F = (∀ x : X, ∃ y ∈ F, x ∈ singleRBall f y n ε r) := rfl

/-- Characterization of `(n, ε, r, f)`-spanning sets. -/
@[simp, grind =]
theorem isSingleRSpanning_iff {f : X → X} {n : ℕ} {ε r : ℝ} {F : Set X} :
    IsSingleRSpanning f n ε r F ↔ ∀ x : X, ∃ y ∈ F, x ∈ singleRBall f y n ε r := Iff.rfl

/-- Superset monotonicity of `IsSingleRSpanning`. -/
theorem IsSingleRSpanning.mono_set {f : X → X} {n : ℕ} {ε r : ℝ} {F₁ F₂ : Set X} (hF : F₁ ⊆ F₂)
    (h : IsSingleRSpanning f n ε r F₁) : IsSingleRSpanning f n ε r F₂ :=
  fun x ↦ let ⟨y, hy, hx⟩ := h x; ⟨y, hF hy, hx⟩

/-- Radius monotonicity of `IsSingleRSpanning`. -/
theorem IsSingleRSpanning.mono_eps {f : X → X} {n : ℕ} {ε₁ ε₂ r : ℝ} (hε : ε₁ ≤ ε₂) {F : Set X}
    (h : IsSingleRSpanning f n ε₁ r F) : IsSingleRSpanning f n ε₂ r F :=
  fun x ↦ let ⟨y, hy, hx⟩ := h x; ⟨y, hy, singleRBall_mono_eps hε hx⟩

/-- Proportion monotonicity of `IsSingleRSpanning`. -/
theorem IsSingleRSpanning.mono_r {f : X → X} {n : ℕ} {ε r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {F : Set X}
    (h : IsSingleRSpanning f n ε r₁ F) : IsSingleRSpanning f n ε r₂ F :=
  fun x ↦ let ⟨y, hy, hx⟩ := h x; ⟨y, hy, singleRBall_mono_r hr hx⟩

/-- Every `(U_ε, n)`-dynamical spanning subset of `Set.univ` is `(n, ε, r, f)`-spanning when
`1 ≤ n` and `0 < r`. -/
theorem IsSingleRSpanning.of_isDynSpanningOf {f : X → X} {n : ℕ} (hn : 1 ≤ n) {ε r : ℝ}
    (hr : 0 < r) {F : Set X}
    (hF : Dynamics.IsDynSpanningOf f Set.univ (Dynamics.metricEntourage ε) n F) :
    IsSingleRSpanning f n ε r F := by
  intro x
  obtain ⟨y, hyF, hxy⟩ := hF.2 (Set.mem_univ x)
  refine ⟨y, hyF, bowenBall_subset_singleRBall hn ε hr ?_⟩
  rw [Dynamics.bowenBall_eq_dynEntourage_ball]
  exact hxy

/-- When `1 ≤ n`, `0 < ε`, and `0 < r`, `Set.univ` is an `(n, ε, r, f)`-spanning set. -/
theorem isSingleRSpanning_univ (f : X → X) {n : ℕ} (hn : 1 ≤ n) {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) : IsSingleRSpanning f n ε r Set.univ :=
  fun x ↦ ⟨x, Set.mem_univ x, self_mem_singleRBall x hn hε hr⟩

/-- On a compact space with continuous `f`, every `(n, ε, r, f)`-spanning set `F : Set X` contains
a finite `(n, ε, r, f)`-spanning subset `F₀ : Finset X`. -/
theorem IsSingleRSpanning.exists_finset_subset [CompactSpace X] {f : X → X} (hf : Continuous f)
    {n : ℕ} {ε r : ℝ} {F : Set X} (hF : IsSingleRSpanning f n ε r F) :
    ∃ F₀ : Finset X, (F₀ : Set X) ⊆ F ∧ IsSingleRSpanning f n ε r (F₀ : Set X) := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ y ∈ F, singleRBall f y n ε r := fun x _ ↦ by
    obtain ⟨y, hy, hx⟩ := hF x
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hx⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    isCompact_univ.elim_finite_subcover_image (fun y _ ↦ isOpen_singleRBall hf y n ε r) hcov
  refine ⟨ht_fin.toFinset, ?_, fun x ↦ ?_⟩
  · simpa using ht_sub
  · obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x))
    exact ⟨y, by simpa using hy, hx⟩

/-- On a compact space with continuous `f`, a finite `(n, ε, r, f)`-spanning `Finset X` exists
whenever `1 ≤ n`, `0 < ε`, and `0 < r`. -/
theorem exists_finset_isSingleRSpanning [CompactSpace X] {f : X → X} (hf : Continuous f) {n : ℕ}
    (hn : 1 ≤ n) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ F : Finset X, IsSingleRSpanning f n ε r (F : Set X) := by
  obtain ⟨F₀, _, hF₀⟩ := (isSingleRSpanning_univ f hn hε hr).exists_finset_subset hf
  exact ⟨F₀, hF₀⟩

end SingleRBall

/-! ### Single-map topological $r$-entropy and topological $r$-pressure -/

section SingleREntropyAndPressure

variable {X : Type*} [PseudoMetricSpace X]

/-- Minimum extended cardinality in `ℝ≥0∞` of an `(n, ε, r, f)`-spanning subset of `X`. -/
noncomputable def singleRSpanCard (f : X → X) (n : ℕ) (ε r : ℝ) : ℝ≥0∞ :=
  ⨅ (F : Set X) (_ : IsSingleRSpanning f n ε r F), (F.encard : ℝ≥0∞)

/-- Definitional unfolding of `singleRSpanCard`. -/
theorem singleRSpanCard_def (f : X → X) (n : ℕ) (ε r : ℝ) :
    singleRSpanCard f n ε r = ⨅ (F : Set X) (_ : IsSingleRSpanning f n ε r F), (F.encard : ℝ≥0∞) :=
  rfl

/-- Every `(n, ε, r, f)`-spanning set `F` bounds `singleRSpanCard f n ε r` from above. -/
theorem singleRSpanCard_le_of_isSingleRSpanning {f : X → X} {n : ℕ} {ε r : ℝ} {F : Set X}
    (hF : IsSingleRSpanning f n ε r F) : singleRSpanCard f n ε r ≤ (F.encard : ℝ≥0∞) :=
  iInf₂_le (f := fun (F : Set X) (_ : IsSingleRSpanning f n ε r F) ↦ (F.encard : ℝ≥0∞)) F hF

/-- Every finite `(n, ε, r, f)`-spanning `Finset X` bounds `singleRSpanCard` by its cardinality. -/
theorem singleRSpanCard_le_finsetCard {f : X → X} {n : ℕ} {ε r : ℝ} {F : Finset X}
    (hF : IsSingleRSpanning f n ε r (F : Set X)) : singleRSpanCard f n ε r ≤ (F.card : ℝ≥0∞) := by
  simpa [Set.encard_coe_eq_coe_finsetCard] using singleRSpanCard_le_of_isSingleRSpanning hF

/-- On a compact space with continuous `f`, `singleRSpanCard` equals the infimum of
`(F.card : ℝ≥0∞)` over all finite `(n, ε, r, f)`-spanning `Finset X`. -/
theorem singleRSpanCard_eq_iInf_finset [CompactSpace X] {f : X → X} (hf : Continuous f) (n : ℕ)
    (ε r : ℝ) : singleRSpanCard f n ε r =
      ⨅ (F : Finset X) (_ : IsSingleRSpanning f n ε r (F : Set X)), (F.card : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun F hF ↦ singleRSpanCard_le_finsetCard hF) (le_iInf₂ fun F hF ↦ ?_)
  obtain ⟨F₀, hF₀_sub, hF₀_span⟩ := hF.exists_finset_subset hf
  calc (⨅ (G : Finset X) (_ : IsSingleRSpanning f n ε r (G : Set X)), (G.card : ℝ≥0∞))
      ≤ (F₀.card : ℝ≥0∞) := iInf₂_le
        (f := fun (G : Finset X) (_ : IsSingleRSpanning f n ε r (G : Set X)) ↦ (G.card : ℝ≥0∞))
        F₀ hF₀_span
    _ = ((F₀ : Set X).encard : ℝ≥0∞) := by simp [Set.encard_coe_eq_coe_finsetCard]
    _ ≤ (F.encard : ℝ≥0∞) := ENat.toENNReal_mono (Set.encard_le_encard hF₀_sub)

/-- Scale-$\varepsilon$ single-map topological $r$-entropy $h_r(f, \varepsilon)$ in `EReal`. -/
noncomputable def singleREntropyEps (f : X → X) (ε r : ℝ) : EReal :=
  ExpGrowth.expGrowthSup (fun n ↦ singleRSpanCard f n ε r)

/-- Definitional unfolding of `singleREntropyEps`. -/
theorem singleREntropyEps_def (f : X → X) (ε r : ℝ) :
    singleREntropyEps f ε r = ExpGrowth.expGrowthSup (fun n ↦ singleRSpanCard f n ε r) := rfl

/-- Single-map topological $r$-entropy $h_r(f) = \sup_{\varepsilon > 0} h_r(f, \varepsilon)$ in
`EReal`. -/
noncomputable def singleREntropy (f : X → X) (r : ℝ) : EReal :=
  ⨆ ε > (0 : ℝ), singleREntropyEps f ε r

/-- Definitional unfolding of `singleREntropy`. -/
theorem singleREntropy_def (f : X → X) (r : ℝ) :
    singleREntropy f r = ⨆ ε > (0 : ℝ), singleREntropyEps f ε r := rfl

/-- Antitonicity of `singleRSpanCard f n · r` in `ε`. -/
theorem singleRSpanCard_antitone_eps (f : X → X) (n : ℕ) (r : ℝ) :
    Antitone (fun ε ↦ singleRSpanCard f n ε r) := fun _ _ hε ↦ biInf_mono fun _ hF ↦ hF.mono_eps hε

/-- Antitonicity of `singleRSpanCard f n ε ·` in `r`. -/
theorem singleRSpanCard_antitone_r (f : X → X) (n : ℕ) (ε : ℝ) :
    Antitone (fun r ↦ singleRSpanCard f n ε r) := fun _ _ hr ↦ biInf_mono fun _ hF ↦ hF.mono_r hr

/-- Antitonicity of `singleREntropyEps f · r` in `ε`. -/
theorem singleREntropyEps_antitone_eps (f : X → X) (r : ℝ) :
    Antitone (fun ε ↦ singleREntropyEps f ε r) :=
  fun _ _ hε ↦ ExpGrowth.expGrowthSup_monotone fun n ↦ singleRSpanCard_antitone_eps f n r hε

/-- Antitonicity of `singleREntropyEps f ε ·` in `r`. -/
theorem singleREntropyEps_antitone_r (f : X → X) (ε : ℝ) :
    Antitone (fun r ↦ singleREntropyEps f ε r) :=
  fun _ _ hr ↦ ExpGrowth.expGrowthSup_monotone fun n ↦ singleRSpanCard_antitone_r f n ε hr

/-- Antitonicity of `singleREntropy f` in `r`. -/
theorem singleREntropy_antitone (f : X → X) : Antitone (singleREntropy f) :=
  fun _ _ hr ↦ iSup₂_mono fun ε _ ↦ singleREntropyEps_antitone_r f ε hr

/-- Right-hand limit `lim_{ε → 0⁺} singleREntropyEps f ε r = singleREntropy f r`. -/
theorem tendsto_singleREntropyEps (f : X → X) (r : ℝ) :
    Filter.Tendsto (fun ε ↦ singleREntropyEps f ε r) (𝓝[>] 0) (𝓝 (singleREntropy f r)) := by
  have heq : singleREntropy f r = sSup ((fun ε ↦ singleREntropyEps f ε r) '' Set.Ioi 0) := by
    rw [sSup_image, singleREntropy_def]; simp only [Set.mem_Ioi]
  exact heq ▸ AntitoneOn.tendsto_nhdsGT
    ((singleREntropyEps_antitone_eps f r).antitoneOn (Set.Ioi 0)) (OrderTop.bddAbove _)

/-- Single-map $(n, \varepsilon, r, f)$-spanning partition sum $Q_n(f, \varphi, \varepsilon, r)$ in
`ℝ≥0∞`. -/
noncomputable def singleRSpanPartitionSum (f : X → X) (φ : X → ℝ) (n : ℕ) (ε r : ℝ) : ℝ≥0∞ :=
  ⨅ (F : Finset X) (_ : IsSingleRSpanning f n ε r (F : Set X)),
    ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f φ n x))

/-- Definitional unfolding of `singleRSpanPartitionSum`. -/
theorem singleRSpanPartitionSum_def (f : X → X) (φ : X → ℝ) (n : ℕ) (ε r : ℝ) :
    singleRSpanPartitionSum f φ n ε r =
      ⨅ (F : Finset X) (_ : IsSingleRSpanning f n ε r (F : Set X)),
        ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f φ n x)) := rfl

/-- Every finite `(n, ε, r, f)`-spanning `Finset X` bounds `singleRSpanPartitionSum` from above. -/
theorem singleRSpanPartitionSum_le_of_isSingleRSpanning {f : X → X} (φ : X → ℝ) {n : ℕ}
    {ε r : ℝ} {F : Finset X} (hF : IsSingleRSpanning f n ε r (F : Set X)) :
    singleRSpanPartitionSum f φ n ε r ≤ ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f φ n x)) :=
  iInf₂_le (f := fun (F : Finset X) (_ : IsSingleRSpanning f n ε r (F : Set X)) ↦
    ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f φ n x))) F hF

/-- On a compact space with continuous `f`, `singleRSpanPartitionSum` equals the infimum over all
arbitrary `(n, ε, r, f)`-spanning subsets `F : Set X` of the series `∑' x : F, e^{S_n φ(x)}`. -/
theorem singleRSpanPartitionSum_eq_iInf_set [CompactSpace X] {f : X → X} (hf : Continuous f)
    (φ : X → ℝ) (n : ℕ) (ε r : ℝ) :
    singleRSpanPartitionSum f φ n ε r = ⨅ (F : Set X) (_ : IsSingleRSpanning f n ε r F),
      ∑' x : F, ENNReal.ofReal (Real.exp (birkhoffSum f φ n x)) := by
  let w : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (birkhoffSum f φ n x))
  refine le_antisymm (le_iInf₂ fun F hF ↦ ?_) (le_iInf₂ fun F hF ↦ ?_)
  · obtain ⟨F₀, hF₀_sub, hF₀_span⟩ := hF.exists_finset_subset hf
    refine (singleRSpanPartitionSum_le_of_isSingleRSpanning φ hF₀_span).trans ?_
    calc ∑ x ∈ F₀, w x = ∑' x : (F₀ : Set X), w (Set.inclusion hF₀_sub x) :=
          (Finset.tsum_subtype F₀ w).symm
      _ ≤ ∑' y : F, w y :=
          tsum_comp_le_tsum_of_injective (Set.inclusion_injective hF₀_sub) (fun y ↦ w y)
  · exact (iInf₂_le (f := fun (G : Set X) (_ : IsSingleRSpanning f n ε r G) ↦ ∑' x : G, w x)
      (F : Set X) hF).trans_eq (Finset.tsum_subtype F w)

/-- Scale-$\varepsilon$ single-map topological $r$-pressure in `EReal`. -/
noncomputable def singleRPressureEps (f : X → X) (φ : X → ℝ) (ε r : ℝ) : EReal :=
  ExpGrowth.expGrowthSup (fun n ↦ singleRSpanPartitionSum f φ n ε r)

/-- Definitional unfolding of `singleRPressureEps`. -/
theorem singleRPressureEps_def (f : X → X) (φ : X → ℝ) (ε r : ℝ) :
    singleRPressureEps f φ ε r =
      ExpGrowth.expGrowthSup (fun n ↦ singleRSpanPartitionSum f φ n ε r) := rfl

/-- Single-map topological $r$-pressure $P_r(f, \varphi)$ in `EReal`. -/
noncomputable def singleRPressure (f : X → X) (φ : X → ℝ) (r : ℝ) : EReal :=
  ⨆ ε > (0 : ℝ), singleRPressureEps f φ ε r

/-- Definitional unfolding of `singleRPressure`. -/
theorem singleRPressure_def (f : X → X) (φ : X → ℝ) (r : ℝ) :
    singleRPressure f φ r = ⨆ ε > (0 : ℝ), singleRPressureEps f φ ε r := rfl

/-- Antitonicity of `singleRSpanPartitionSum f φ n · r` in `ε`. -/
theorem singleRSpanPartitionSum_antitone_eps (f : X → X) (φ : X → ℝ) (n : ℕ) (r : ℝ) :
    Antitone (fun ε ↦ singleRSpanPartitionSum f φ n ε r) :=
  fun _ _ hε ↦ biInf_mono fun _ hF ↦ hF.mono_eps hε

/-- Antitonicity of `singleRSpanPartitionSum f φ n ε ·` in `r`. -/
theorem singleRSpanPartitionSum_antitone_r (f : X → X) (φ : X → ℝ) (n : ℕ) (ε : ℝ) :
    Antitone (fun r ↦ singleRSpanPartitionSum f φ n ε r) :=
  fun _ _ hr ↦ biInf_mono fun _ hF ↦ hF.mono_r hr

/-- Antitonicity of `singleRPressureEps f φ · r` in `ε`. -/
theorem singleRPressureEps_antitone_eps (f : X → X) (φ : X → ℝ) (r : ℝ) :
    Antitone (fun ε ↦ singleRPressureEps f φ ε r) :=
  fun _ _ hε ↦ ExpGrowth.expGrowthSup_monotone fun n ↦
    singleRSpanPartitionSum_antitone_eps f φ n r hε

/-- Antitonicity of `singleRPressureEps f φ ε ·` in `r`. -/
theorem singleRPressureEps_antitone_r (f : X → X) (φ : X → ℝ) (ε : ℝ) :
    Antitone (fun r ↦ singleRPressureEps f φ ε r) :=
  fun _ _ hr ↦ ExpGrowth.expGrowthSup_monotone fun n ↦
    singleRSpanPartitionSum_antitone_r f φ n ε hr

/-- Antitonicity of `singleRPressure f φ` in `r`. -/
theorem singleRPressure_antitone (f : X → X) (φ : X → ℝ) : Antitone (singleRPressure f φ) :=
  fun _ _ hr ↦ iSup₂_mono fun ε _ ↦ singleRPressureEps_antitone_r f φ ε hr

/-- Right-hand limit `lim_{ε → 0⁺} singleRPressureEps f φ ε r = singleRPressure f φ r`. -/
theorem tendsto_singleRPressureEps (f : X → X) (φ : X → ℝ) (r : ℝ) :
    Filter.Tendsto (fun ε ↦ singleRPressureEps f φ ε r) (𝓝[>] 0) (𝓝 (singleRPressure f φ r)) := by
  have heq : singleRPressure f φ r = sSup ((fun ε ↦ singleRPressureEps f φ ε r) '' Set.Ioi 0) := by
    rw [sSup_image, singleRPressure_def]
    simp only [Set.mem_Ioi]
  exact heq ▸ AntitoneOn.tendsto_nhdsGT
    ((singleRPressureEps_antitone_eps f φ r).antitoneOn (Set.Ioi 0)) (OrderTop.bddAbove _)

/-- On an empty space, `singleRSpanPartitionSum` vanishes at every horizon and scale. -/
theorem singleRSpanPartitionSum_of_isEmpty [IsEmpty X] (f : X → X) (φ : X → ℝ) (n : ℕ)
    (ε r : ℝ) : singleRSpanPartitionSum f φ n ε r = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hspan : IsSingleRSpanning f n ε r ((∅ : Finset X) : Set X) := fun x ↦ IsEmpty.elim' ‹_› x
  simpa using singleRSpanPartitionSum_le_of_isSingleRSpanning φ hspan

/-- On an empty space, `singleRPressure` evaluates to `⊥`. -/
theorem singleRPressure_of_isEmpty [IsEmpty X] (f : X → X) (φ : X → ℝ) (r : ℝ) :
    singleRPressure f φ r = ⊥ := by
  have heps : ∀ ε : ℝ, singleRPressureEps f φ ε r = ⊥ := fun ε ↦ by
    rw [singleRPressureEps_def]
    simp only [singleRSpanPartitionSum_of_isEmpty]
    rw [← Pi.zero_def, ExpGrowth.expGrowthSup_zero]
  simp [singleRPressure_def, heps]

/-- At zero potential `φ = 0` on a compact space with continuous `f`, `singleRSpanPartitionSum`
equals `singleRSpanCard`. -/
theorem singleRSpanPartitionSum_zero [CompactSpace X] {f : X → X} (hf : Continuous f) (n : ℕ)
    (ε r : ℝ) : singleRSpanPartitionSum f 0 n ε r = singleRSpanCard f n ε r := by
  rw [singleRSpanPartitionSum_def, singleRSpanCard_eq_iInf_finset hf]
  simp [birkhoffSum]

/-- At zero potential `φ = 0` on a compact space with continuous `f`, `singleRPressureEps` equals
`singleREntropyEps`. -/
theorem singleRPressureEps_zero [CompactSpace X] {f : X → X} (hf : Continuous f) (ε r : ℝ) :
    singleRPressureEps f 0 ε r = singleREntropyEps f ε r := by
  simp_rw [singleRPressureEps_def, singleREntropyEps_def, singleRSpanPartitionSum_zero hf]

/-- At zero potential `φ = 0` on a compact space with continuous `f`, topological $r$-pressure
recovers topological $r$-entropy: `singleRPressure f 0 r = singleREntropy f r`. -/
theorem singleRPressure_zero [CompactSpace X] {f : X → X} (hf : Continuous f) (r : ℝ) :
    singleRPressure f 0 r = singleREntropy f r := by
  simp_rw [singleRPressure_def, singleREntropy_def, singleRPressureEps_zero hf]

/-- Pointwise potential monotonicity of `singleRSpanPartitionSum`. -/
theorem singleRSpanPartitionSum_mono {f : X → X} {φ ψ : X → ℝ} (hφψ : ∀ x, φ x ≤ ψ x) (n : ℕ)
    (ε r : ℝ) : singleRSpanPartitionSum f φ n ε r ≤ singleRSpanPartitionSum f ψ n ε r := by
  refine le_iInf₂ fun F hF ↦ (singleRSpanPartitionSum_le_of_isSingleRSpanning φ hF).trans ?_
  refine Finset.sum_le_sum fun x _ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  exact birkhoffSum_mono_of_forall_le fun k _ ↦ hφψ (f^[k] x)

/-- Pointwise potential monotonicity of `singleRPressure`. -/
theorem singleRPressure_mono {f : X → X} {φ ψ : X → ℝ} (hφψ : ∀ x, φ x ≤ ψ x) (r : ℝ) :
    singleRPressure f φ r ≤ singleRPressure f ψ r :=
  iSup₂_mono fun ε _ ↦ ExpGrowth.expGrowthSup_monotone fun n ↦
    singleRSpanPartitionSum_mono hφψ n ε r

/-- Additive constant shift for `singleRPressure`:
`singleRPressure f (fun x ↦ φ x + c) r = singleRPressure f φ r + c`. -/
theorem singleRPressure_add_const (f : X → X) (φ : X → ℝ) (c r : ℝ) :
    singleRPressure f (fun x ↦ φ x + c) r = singleRPressure f φ r + (c : EReal) := by
  have hle : ∀ (ψ : X → ℝ) (d : ℝ),
      singleRPressure f (fun x ↦ ψ x + d) r ≤ singleRPressure f ψ r + (d : EReal) := by
    intro ψ d
    refine iSup₂_le fun ε hε ↦ ?_
    let w : ℕ → ℝ≥0∞ := fun n ↦ EReal.exp ((d : EReal) * (n : EReal))
    have hw : ExpGrowth.expGrowthSup w = (d : EReal) := ExpGrowth.expGrowthSup_exp
    have hpart : ∀ n : ℕ, singleRSpanPartitionSum f (fun x ↦ ψ x + d) n ε r ≤
        w n * singleRSpanPartitionSum f ψ n ε r := fun n ↦ by
      let a : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * d))
      let b : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((n : ℝ) * d)))
      have hab : a * b = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
      have hba : b * a = 1 := by rw [mul_comm, hab]
      have hexp_w : w n = a := by
        dsimp [w, a]; rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_comm d (n : ℝ), EReal.exp_coe]
      have hb_le : b * singleRSpanPartitionSum f (fun x ↦ ψ x + d) n ε r ≤
          singleRSpanPartitionSum f ψ n ε r := le_iInf₂ fun F hF ↦ by
        have hsum : ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f (fun y ↦ ψ y + d) n x)) =
            a * ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f ψ n x)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hb : birkhoffSum f (fun y ↦ ψ y + d) n x = birkhoffSum f ψ n x + (n : ℝ) * d := by
            simp [birkhoffSum, Finset.sum_add_distrib]
          rw [hb, add_comm (birkhoffSum f ψ n x), Real.exp_add,
            ENNReal.ofReal_mul (Real.exp_nonneg _)]
        calc b * singleRSpanPartitionSum f (fun x ↦ ψ x + d) n ε r
            ≤ b * ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f (fun y ↦ ψ y + d) n x)) :=
              mul_le_mul_right (singleRSpanPartitionSum_le_of_isSingleRSpanning _ hF) b
          _ = ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f ψ n x)) := by
              rw [hsum, ← mul_assoc, hba, one_mul]
      rw [hexp_w]
      calc singleRSpanPartitionSum f (fun x ↦ ψ x + d) n ε r
          = a * (b * singleRSpanPartitionSum f (fun x ↦ ψ x + d) n ε r) := by
            rw [← mul_assoc, hab, one_mul]
        _ ≤ a * singleRSpanPartitionSum f ψ n ε r := by gcongr
    have heps : singleRPressureEps f (fun x ↦ ψ x + d) ε r ≤
        singleRPressureEps f ψ ε r + (d : EReal) := by
      calc singleRPressureEps f (fun x ↦ ψ x + d) ε r
          ≤ ExpGrowth.expGrowthSup (w * fun n ↦ singleRSpanPartitionSum f ψ n ε r) :=
            ExpGrowth.expGrowthSup_monotone hpart
        _ ≤ ExpGrowth.expGrowthSup w + singleRPressureEps f ψ ε r :=
            ExpGrowth.expGrowthSup_mul_le (.inl (hw ▸ EReal.coe_ne_bot d))
              (.inl (hw ▸ EReal.coe_ne_top d))
        _ = singleRPressureEps f ψ ε r + (d : EReal) := by rw [hw, add_comm]
    exact heps.trans (add_le_add_left
      (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ singleRPressureEps f ψ ε' r) ε hε) _)
  refine le_antisymm (hle φ c) ?_
  have hrev := hle (fun x ↦ φ x + c) (-c)
  have hfun : (fun x ↦ φ x + c + -c) = φ := funext fun x ↦ by ring
  rw [hfun] at hrev
  have hcancel : ∀ z : EReal, (z + ((-c : ℝ) : EReal)) + (c : EReal) = z := fun z ↦ by
    induction z <;> [simp; (norm_cast; ring); simp]
  exact (add_le_add_left hrev (c : EReal)).trans_eq (hcancel _)

/-- Upper bound of `singleRPressure` by `Dynamics.spanTopologicalPressure` for `0 < r`. -/
theorem singleRPressure_le_spanTopologicalPressure (f : X → X) (φ : X → ℝ) {r : ℝ} (hr : 0 < r) :
    singleRPressure f φ r ≤ Dynamics.spanTopologicalPressure f φ Set.univ := by
  refine iSup₂_le fun ε hε ↦ ?_
  have hU : Dynamics.metricEntourage (X := X) ε ∈ 𝓤 X :=
    Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun {_ _} h ↦ h⟩
  have hev : (fun n ↦ singleRSpanPartitionSum f φ n ε r) ≤ᶠ[Filter.atTop]
      Dynamics.spanPartitionSum f φ Set.univ (Dynamics.metricEntourage ε) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact le_iInf₂ fun F hF ↦
      singleRSpanPartitionSum_le_of_isSingleRSpanning φ (.of_isDynSpanningOf hn hr hF)
  exact (ExpGrowth.expGrowthSup_eventually_monotone hev).trans
    (Dynamics.spanPressureEntourage_le_spanTopologicalPressure f φ Set.univ hU)

/-- On a compact space with continuous `f`, `singleRPressure f φ r` is bounded above by
`Dynamics.topologicalPressure f φ Set.univ` for every `0 < r`. -/
theorem singleRPressure_le_topologicalPressure [CompactSpace X] {f : X → X} (hf : Continuous f)
    (φ : X → ℝ) {r : ℝ} (hr : 0 < r) :
    singleRPressure f φ r ≤ Dynamics.topologicalPressure f φ Set.univ := by
  refine (singleRPressure_le_spanTopologicalPressure f φ hr).trans (iSup₂_le fun U hU ↦ ?_)
  obtain ⟨V : SetRel X X, hV_mem, hV_symm, hVV_sub⟩ := comp_symm_mem_uniformity_sets hU
  have : V.IsRefl := isRefl_of_mem_uniformity hV_mem
  have hfin : ∀ n : ℕ, Dynamics.netMaxcard f Set.univ V n < ⊤ := fun n ↦
    (Dynamics.netMaxcard_le_coverMincard f Set.univ n).trans_lt
      (Dynamics.coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ
        (CompactSpace.uniformContinuous_of_continuous hf) hV_mem n)
  exact (Dynamics.spanPressureEntourage_antitone f φ Set.univ hVV_sub).trans <|
    (ExpGrowth.expGrowthSup_monotone fun n ↦
      Dynamics.spanPartitionSum_comp_le_netPartitionSum_of_lt_top φ (hfin n)).trans
      (Dynamics.netPressureEntourage_le_topologicalPressure f φ Set.univ hV_mem)

/-- Upper bound `singleREntropy f r ≤ Dynamics.coverEntropy f Set.univ` for `0 < r`. -/
theorem singleREntropy_le_coverEntropy (f : X → X) {r : ℝ} (hr : 0 < r) :
    singleREntropy f r ≤ Dynamics.coverEntropy f Set.univ := by
  refine iSup₂_le fun ε hε ↦ ?_
  have hU : Dynamics.metricEntourage (X := X) ε ∈ 𝓤 X :=
    Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun {_ _} h ↦ h⟩
  have hev : (fun n ↦ singleRSpanCard f n ε r) ≤ᶠ[Filter.atTop]
      fun n ↦ (Dynamics.coverMincard f Set.univ (Dynamics.metricEntourage ε) n : ℝ≥0∞) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rcases eq_top_or_lt_top
        (Dynamics.coverMincard f Set.univ (Dynamics.metricEntourage ε) n) with htop | hlt
    · simp [htop]
    · obtain ⟨F, hF, hcard⟩ :=
        (Dynamics.coverMincard_finite_iff f Set.univ (Dynamics.metricEntourage ε) n).mp hlt
      rw [← hcard]
      simpa using singleRSpanCard_le_finsetCard (.of_isDynSpanningOf hn hr ⟨Set.subset_univ _, hF⟩)
  exact (ExpGrowth.expGrowthSup_eventually_monotone hev).trans
    (Dynamics.coverEntropyEntourage_le_coverEntropy f Set.univ hU)

end SingleREntropyAndPressure

/-! ### Binomial tail inequality, binary entropy limit, and small-$r$ convergence -/

section SmallRLimit

/-- Real binomial tail inequality: for `0 < r` and `r ≤ 1 / 2`, the sum of `Nat.choose n j` over
`0 ≤ j ≤ n` with `j ≤ n r` is bounded above by `r ^ (-n r) * (1 - r) ^ (-n (1 - r))`. -/
theorem binomial_r_tail_sum_le (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (n : ℝ) * r), (Nat.choose n j : ℝ) ≤
      r ^ (-(n : ℝ) * r) * (1 - r) ^ (-(n : ℝ) * (1 - r)) := by
  have h1r : 0 < 1 - r := by linarith
  have hratio_pos : 0 < r / (1 - r) := div_pos hr0 h1r
  have hratio_le : r / (1 - r) ≤ 1 := (div_le_one h1r).mpr (by linarith)
  let C : ℝ := r ^ ((n : ℝ) * r) * (1 - r) ^ ((n : ℝ) * (1 - r))
  let D : ℝ := r ^ (-(n : ℝ) * r) * (1 - r) ^ (-(n : ℝ) * (1 - r))
  have hD_nonneg : 0 ≤ D := mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg h1r.le _)
  have hDC : D * C = 1 := by
    dsimp [C, D]
    have hr_cancel : r ^ (-(n : ℝ) * r) * r ^ ((n : ℝ) * r) = 1 := by
      rw [← Real.rpow_add hr0, (by ring : -(n : ℝ) * r + (n : ℝ) * r = 0), Real.rpow_zero]
    have h1r_cancel : (1 - r) ^ (-(n : ℝ) * (1 - r)) * (1 - r) ^ ((n : ℝ) * (1 - r)) = 1 := by
      rw [← Real.rpow_add h1r, (by ring : -(n : ℝ) * (1 - r) + (n : ℝ) * (1 - r) = 0),
        Real.rpow_zero]
    calc r ^ (-(n : ℝ) * r) * (1 - r) ^ (-(n : ℝ) * (1 - r)) *
          (r ^ ((n : ℝ) * r) * (1 - r) ^ ((n : ℝ) * (1 - r)))
        = (r ^ (-(n : ℝ) * r) * r ^ ((n : ℝ) * r)) *
            ((1 - r) ^ (-(n : ℝ) * (1 - r)) * (1 - r) ^ ((n : ℝ) * (1 - r))) := by ring
      _ = 1 := by rw [hr_cancel, h1r_cancel, mul_one]
  let I : Finset ℕ := (Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (n : ℝ) * r)
  suffices hC_sum : C * ∑ j ∈ I, (Nat.choose n j : ℝ) ≤ 1 by
    calc ∑ j ∈ I, (Nat.choose n j : ℝ)
        = D * (C * ∑ j ∈ I, (Nat.choose n j : ℝ)) := by rw [← mul_assoc, hDC, one_mul]
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left hC_sum hD_nonneg
      _ = D := mul_one D
  have hterm : ∀ j ∈ I,
      C * (Nat.choose n j : ℝ) ≤ r ^ j * (1 - r) ^ (n - j) * (Nat.choose n j : ℝ) := by
    intro j hj
    have hj_le_n : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have hmul_le : (r / (1 - r)) ^ ((n : ℝ) * r) * (1 - r) ^ (n : ℝ) ≤
        (r / (1 - r)) ^ (j : ℝ) * (1 - r) ^ (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le (Finset.mem_filter.mp hj).2)
        (Real.rpow_nonneg h1r.le _)
    have hlhs : (r / (1 - r)) ^ ((n : ℝ) * r) * (1 - r) ^ (n : ℝ) = C := by
      rw [Real.div_rpow hr0.le h1r.le, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub h1r]
      congr 2; ring
    have hrhs : (r / (1 - r)) ^ (j : ℝ) * (1 - r) ^ (n : ℝ) = r ^ j * (1 - r) ^ (n - j) := by
      have hsplit : (1 - r) ^ n = (1 - r) ^ j * (1 - r) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hj_le_n]
      have hne : (1 - r) ^ j ≠ 0 := pow_ne_zero j h1r.ne'
      rw [Real.rpow_natCast, Real.rpow_natCast, div_pow, hsplit]; field_simp [hne]
    rw [hlhs, hrhs] at hmul_le
    exact mul_le_mul_of_nonneg_right hmul_le (Nat.cast_nonneg _)
  calc C * ∑ j ∈ I, (Nat.choose n j : ℝ)
      = ∑ j ∈ I, C * (Nat.choose n j : ℝ) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ I, r ^ j * (1 - r) ^ (n - j) * (Nat.choose n j : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.range (n + 1), r ^ j * (1 - r) ^ (n - j) * (Nat.choose n j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
          mul_nonneg (mul_nonneg (pow_nonneg hr0.le j) (pow_nonneg h1r.le (n - j)))
            (Nat.cast_nonneg _)
    _ = (r + (1 - r)) ^ n := (add_pow r (1 - r) n).symm
    _ = 1 := by ring

private lemma binomial_r_tail_sum_le_exp (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (n : ℝ) * r), (Nat.choose n j : ℝ) ≤
      Real.exp ((n : ℝ) * (-r * Real.log r - (1 - r) * Real.log (1 - r))) := by
  have h1r : 0 < 1 - r := by linarith
  refine (binomial_r_tail_sum_le n hr0 hr1).trans_eq ?_
  rw [Real.rpow_def_of_pos hr0, Real.rpow_def_of_pos h1r, ← Real.exp_add]
  congr 1; ring

/-- Binary Shannon entropy `-r * Real.log r - (1 - r) * Real.log (1 - r)` tends to `0` as
`r → 0⁺`. -/
theorem tendsto_binary_entropy_zero :
    Filter.Tendsto (fun r : ℝ ↦ -r * Real.log r - (1 - r) * Real.log (1 - r)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun r : ℝ ↦ -r * Real.log r - (1 - r) * Real.log (1 - r)) := by
    have h1 : Continuous (fun r : ℝ ↦ -r * Real.log r) := by
      simpa [neg_mul] using Real.continuous_mul_log.neg
    exact h1.sub (Real.continuous_mul_log.comp (continuous_const.sub continuous_id'))
  have hlim : Filter.Tendsto (fun r : ℝ ↦ -r * Real.log r - (1 - r) * Real.log (1 - r))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(0 : ℝ) * Real.log 0 - (1 - 0) * Real.log (1 - 0))) :=
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  simpa using hlim

private lemma r_code_card_le_exp {n L : ℕ} (hL : 1 ≤ L) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 2) :
    ((((Finset.range n).powerset.filter (fun S ↦ (S.card : ℝ) ≤ (n : ℝ) * r)).sigma
        fun S ↦ (Finset.univ : Finset (↥S → Fin L))).card : ℝ) ≤
      Real.exp ((n : ℝ) * ((-r * Real.log r - (1 - r) * Real.log (1 - r)) + r * Real.log L)) := by
  classical
  let 𝒜 : Finset (Finset ℕ) :=
    (Finset.range n).powerset.filter (fun S ↦ (S.card : ℝ) ≤ (n : ℝ) * r)
  let I : Finset ℕ := (Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (n : ℝ) * r)
  have h𝒜_eq : 𝒜 = I.biUnion (fun j ↦ (Finset.range n).powersetCard j) := by
    ext S
    simp only [𝒜, I, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    refine ⟨fun ⟨hS, hcard⟩ ↦ ⟨S.card, ⟨Nat.lt_succ_of_le
      ((Finset.card_le_card hS).trans_eq (Finset.card_range n)), hcard⟩, hS, rfl⟩, ?_⟩
    rintro ⟨j, ⟨_, hj_le⟩, hS, rfl⟩; exact ⟨hS, hj_le⟩
  have h𝒜_disj : (I : Set ℕ).PairwiseDisjoint (fun j ↦ (Finset.range n).powersetCard j) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hS₁ hS₂ ↦ hne <| by
      rw [← (Finset.mem_powersetCard.mp hS₁).2, (Finset.mem_powersetCard.mp hS₂).2]
  have h𝒜_card : (𝒜.card : ℝ) = ∑ j ∈ I, (Nat.choose n j : ℝ) := by
    rw [h𝒜_eq, Finset.card_biUnion h𝒜_disj]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_range]
  have hL_ge1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < L := by positivity
  have h𝒞_card : ((((𝒜.sigma fun S ↦ (Finset.univ : Finset (↥S → Fin L))).card : ℕ)) : ℝ) ≤
      (𝒜.card : ℝ) * (L : ℝ) ^ ((n : ℝ) * r) := by
    have hc_nat : (𝒜.sigma fun S ↦ (Finset.univ : Finset (↥S → Fin L))).card =
        ∑ S ∈ 𝒜, L ^ S.card := by simp [Finset.card_sigma, Fintype.card_pi]
    rw [hc_nat]; push_cast
    calc ∑ S ∈ 𝒜, (L : ℝ) ^ S.card
        ≤ ∑ _S ∈ 𝒜, (L : ℝ) ^ ((n : ℝ) * r) := Finset.sum_le_sum fun S hS ↦ by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (Finset.mem_filter.mp hS).2
      _ = (𝒜.card : ℝ) * (L : ℝ) ^ ((n : ℝ) * r) := by simp
  calc ((((𝒜.sigma fun S ↦ (Finset.univ : Finset (↥S → Fin L))).card : ℕ)) : ℝ)
      ≤ (𝒜.card : ℝ) * (L : ℝ) ^ ((n : ℝ) * r) := h𝒞_card
    _ ≤ Real.exp ((n : ℝ) * (-r * Real.log r - (1 - r) * Real.log (1 - r))) *
          (L : ℝ) ^ ((n : ℝ) * r) := by
        rw [h𝒜_card]
        exact mul_le_mul_of_nonneg_right (binomial_r_tail_sum_le_exp n hr0 hr1)
          (Real.rpow_nonneg hL_pos.le _)
    _ = Real.exp ((n : ℝ) *
          ((-r * Real.log r - (1 - r) * Real.log (1 - r)) + r * Real.log L)) := by
        rw [Real.rpow_def_of_pos hL_pos, ← Real.exp_add]; congr 1; ring

private lemma birkhoffSum_le_add_of_singleRBall {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {φ : X → ℝ} {δ η M r : ℝ} {n : ℕ} (hn : 1 ≤ n) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hosc : ∀ ⦃u v : X⦄, dist u v < δ → |φ u - φ v| ≤ η) (hbdd : ∀ w : X, |φ w| ≤ M)
    {x y : X} (hxy : x ∈ singleRBall f y n δ r) :
    (((Finset.range n).filter (fun i ↦ δ ≤ dist (f^[i] y) (f^[i] x))).card : ℝ) ≤ (n : ℝ) * r ∧
      birkhoffSum f φ n x ≤ birkhoffSum f φ n y + (n : ℝ) * (η + 2 * r * M) := by
  let G : Finset ℕ := (Finset.range n).filter (fun i ↦ dist (f^[i] y) (f^[i] x) < δ)
  let J : Finset ℕ := (Finset.range n).filter (fun i ↦ δ ≤ dist (f^[i] y) (f^[i] x))
  have hGJ : G.card + J.card = n := by
    simpa [G, J, not_lt] using Finset.sum_filter_add_sum_filter_not (s := Finset.range n)
      (p := fun i ↦ dist (f^[i] y) (f^[i] x) < δ) (f := fun _ ↦ (1 : ℕ))
  have hGJ_r : (G.card : ℝ) + (J.card : ℝ) = (n : ℝ) := by exact_mod_cast hGJ
  have hG_gt : (1 - r) * (n : ℝ) < (G.card : ℝ) := (mem_singleRBall_iff_mul hn).mp hxy
  have hJ_card : (J.card : ℝ) ≤ (n : ℝ) * r := by linarith
  refine ⟨hJ_card, ?_⟩
  have hdiff : birkhoffSum f φ n x - birkhoffSum f φ n y =
      ∑ i ∈ Finset.range n, (φ (f^[i] x) - φ (f^[i] y)) := by
    simp [birkhoffSum, Finset.sum_sub_distrib]
  have hsplit : ∑ i ∈ Finset.range n, (φ (f^[i] x) - φ (f^[i] y)) =
      (∑ i ∈ G, (φ (f^[i] x) - φ (f^[i] y))) + ∑ i ∈ J, (φ (f^[i] x) - φ (f^[i] y)) := by
    simpa [G, J, not_lt] using (Finset.sum_filter_add_sum_filter_not (s := Finset.range n)
      (p := fun i ↦ dist (f^[i] y) (f^[i] x) < δ)
      (f := fun i ↦ φ (f^[i] x) - φ (f^[i] y))).symm
  have hG_sum : ∑ i ∈ G, (φ (f^[i] x) - φ (f^[i] y)) ≤ (n : ℝ) * η := by
    have h1 : ∑ i ∈ G, (φ (f^[i] x) - φ (f^[i] y)) ≤ ∑ _i ∈ G, η :=
      Finset.sum_le_sum fun i hi ↦ (le_abs_self _).trans
        (hosc (by rw [dist_comm]; exact (Finset.mem_filter.mp hi).2))
    have hG_le : (G.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
        (Finset.card_range n)
    calc ∑ i ∈ G, (φ (f^[i] x) - φ (f^[i] y))
        ≤ (G.card : ℝ) * η := by simpa using h1
      _ ≤ (n : ℝ) * η := mul_le_mul_of_nonneg_right hG_le hη
  have hJ_sum : ∑ i ∈ J, (φ (f^[i] x) - φ (f^[i] y)) ≤ (n : ℝ) * (2 * r * M) := by
    have h1 : ∑ i ∈ J, (φ (f^[i] x) - φ (f^[i] y)) ≤ ∑ _i ∈ J, (2 * M) :=
      Finset.sum_le_sum fun i _ ↦ by
        linarith [(le_abs_self _).trans (hbdd (f^[i] x)), (neg_le_abs _).trans (hbdd (f^[i] y))]
    calc ∑ i ∈ J, (φ (f^[i] x) - φ (f^[i] y))
        ≤ (J.card : ℝ) * (2 * M) := by simpa using h1
      _ ≤ ((n : ℝ) * r) * (2 * M) := mul_le_mul_of_nonneg_right hJ_card (by positivity)
      _ = (n : ℝ) * (2 * r * M) := by ring
  linarith

private lemma netPartitionSum_le_exp_mul_singleRSpanPartitionSum {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {φ : X → ℝ} {ε η M : ℝ} {L : ℕ} (hε : 0 < ε) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hL : 1 ≤ L) (z : Fin L → X) (hcov : ∀ w : X, ∃ l : Fin L, dist w (z l) < ε / 8)
    (hosc : ∀ ⦃u v : X⦄, dist u v < ε / 4 → |φ u - φ v| ≤ η)
    (hbdd : ∀ w : X, |φ w| ≤ M) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.netPartitionSum f φ Set.univ (Dynamics.metricEntourage ε) n ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) *
        ((-r * Real.log r - (1 - r) * Real.log (1 - r)) + r * Real.log L + η + 2 * r * M))) *
        singleRSpanPartitionSum f φ n (ε / 4) r := by
  classical
  let K : ℝ := (-r * Real.log r - (1 - r) * Real.log (1 - r)) + r * Real.log L + η + 2 * r * M
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * K))
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((n : ℝ) * K)))
  have hcd : c * d = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hdc : d * c = 1 := by rw [mul_comm, hcd]
  suffices hd : d * Dynamics.netPartitionSum f φ Set.univ (Dynamics.metricEntourage ε) n ≤
      singleRSpanPartitionSum f φ n (ε / 4) r by
    calc Dynamics.netPartitionSum f φ Set.univ (Dynamics.metricEntourage ε) n
        = c * (d * Dynamics.netPartitionSum f φ Set.univ (Dynamics.metricEntourage ε) n) := by
          rw [← mul_assoc, hcd, one_mul]
      _ ≤ c * singleRSpanPartitionSum f φ n (ε / 4) r := by gcongr
  refine le_iInf₂ fun F hF ↦ ?_
  suffices hEF : Dynamics.netPartitionSum f φ Set.univ (Dynamics.metricEntourage ε) n ≤
      c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f φ n y)) by
    calc d * Dynamics.netPartitionSum f φ Set.univ (Dynamics.metricEntourage ε) n
        ≤ d * (c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f φ n y))) := by gcongr
      _ = ∑ y ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum f φ n y)) := by
          rw [← mul_assoc, hdc, one_mul]
  refine iSup₂_le fun E hE ↦ ?_
  have hsep : ∀ ⦃x₁ x₂ : X⦄, x₁ ∈ E → x₂ ∈ E → x₁ ≠ x₂ →
      ∃ i < n, ε ≤ dist (f^[i] x₁) (f^[i] x₂) := by
    intro x₁ x₂ hx₁ hx₂ hne; by_contra! hlt
    have hx₁_self : x₁ ∈ (Dynamics.dynEntourage f (Dynamics.metricEntourage ε) n).inv.ball x₁ := by
      simp [SetRel.mem_ball, Dynamics.mem_dynEntourage, hε]
    have hx₁_x₂ : x₁ ∈ (Dynamics.dynEntourage f (Dynamics.metricEntourage ε) n).inv.ball x₂ := by
      simp only [SetRel.mem_ball, SetRel.mem_inv, Dynamics.mem_dynEntourage,
        Dynamics.mem_metricEntourage_iff]
      intro i hi; rw [dist_comm]; exact hlt i hi
    exact Set.disjoint_left.mp (hE.2 hx₁ hx₂ hne) hx₁_self hx₁_x₂
  choose g hg_mem hg_ball using fun x : X ↦ hF x
  choose idx hidx using hcov
  let l₀ : Fin L := ⟨0, hL⟩
  let J : X → Finset ℕ := fun x ↦
    (Finset.range n).filter (fun i ↦ ε / 4 ≤ dist (f^[i] (g x)) (f^[i] x))
  have hJb : ∀ x : X, ((J x).card : ℝ) ≤ (n : ℝ) * r ∧
      birkhoffSum f φ n x ≤ birkhoffSum f φ n (g x) + (n : ℝ) * (η + 2 * r * M) := fun x ↦
    birkhoffSum_le_add_of_singleRBall hn hη hM hosc hbdd (hg_ball x)
  let 𝒞 : Finset (Σ S : Finset ℕ, (↥S → Fin L)) :=
    ((Finset.range n).powerset.filter (fun S ↦ (S.card : ℝ) ≤ (n : ℝ) * r)).sigma
      fun S ↦ (Finset.univ : Finset (↥S → Fin L))
  let code : X → Σ S : Finset ℕ, (↥S → Fin L) := fun x ↦ ⟨J x, fun i ↦ idx (f^[i.1] x)⟩
  let evalCode : (Σ S : Finset ℕ, (↥S → Fin L)) → ℕ → Fin L :=
    fun p k ↦ if hk : k ∈ p.1 then p.2 ⟨k, hk⟩ else l₀
  have hcode_mem : ∀ x : X, code x ∈ 𝒞 := fun x ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (hJb x).1⟩, Finset.mem_univ _⟩
  have hfiber_card : ∀ y ∈ F, ((E.filter (fun x ↦ g x = y)).card : ℝ) ≤ (𝒞.card : ℝ) := by
    intro y _
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn code (fun x _ ↦ hcode_mem x) ?_)
    intro x₁ hx₁ x₂ hx₂ hceq
    rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
    have hJ_eq : J x₁ = J x₂ := congrArg Sigma.fst hceq
    by_contra hne
    obtain ⟨i, hi_lt, hi_sep⟩ := hsep hx₁.1 hx₂.1 hne
    refine not_lt_of_ge hi_sep ?_
    by_cases hiJ : i ∈ J x₁
    · have hiJ₂ : i ∈ J x₂ := hJ_eq ▸ hiJ
      have hidx_eq : idx (f^[i] x₁) = idx (f^[i] x₂) := by
        simpa [evalCode, code, hiJ, hiJ₂] using congrArg (fun p ↦ evalCode p i) hceq
      have hd₁ := hidx (f^[i] x₁)
      have hd₂ := hidx (f^[i] x₂); rw [← hidx_eq] at hd₂
      linarith [dist_triangle_right (f^[i] x₁) (f^[i] x₂) (z (idx (f^[i] x₁)))]
    · have hiJ₂ : i ∉ J x₂ := hJ_eq ▸ hiJ
      have hi_range : i ∈ Finset.range n := Finset.mem_range.mpr hi_lt
      have hd₁ : dist (f^[i] y) (f^[i] x₁) < ε / 4 := by
        rw [← hx₁.2]; exact lt_of_not_ge fun hge ↦ hiJ (Finset.mem_filter.mpr ⟨hi_range, hge⟩)
      have hd₂ : dist (f^[i] y) (f^[i] x₂) < ε / 4 := by
        rw [← hx₂.2]; exact lt_of_not_ge fun hge ↦ hiJ₂ (Finset.mem_filter.mpr ⟨hi_range, hge⟩)
      linarith [dist_triangle_left (f^[i] x₁) (f^[i] x₂) (f^[i] y)]
  rw [(Finset.sum_fiberwise_of_maps_to (fun x _ ↦ hg_mem x) _).symm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hyF ↦ ?_
  calc ∑ x ∈ E.filter (fun x ↦ g x = y), ENNReal.ofReal (Real.exp (birkhoffSum f φ n x))
      ≤ ∑ _x ∈ E.filter (fun x ↦ g x = y),
          ENNReal.ofReal (Real.exp ((n : ℝ) * (η + 2 * r * M))) *
            ENNReal.ofReal (Real.exp (birkhoffSum f φ n y)) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hb := (hJb x).2; rw [(Finset.mem_filter.mp hx).2] at hb; linarith
    _ = (((E.filter (fun x ↦ g x = y)).card : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp ((n : ℝ) * (η + 2 * r * M)))) *
          ENNReal.ofReal (Real.exp (birkhoffSum f φ n y)) := by simp [mul_assoc]
    _ ≤ c * ENNReal.ofReal (Real.exp (birkhoffSum f φ n y)) := by
        have hcard_enn : ((E.filter (fun x ↦ g x = y)).card : ℝ≥0∞) ≤
            ENNReal.ofReal (Real.exp ((n : ℝ) *
              ((-r * Real.log r - (1 - r) * Real.log (1 - r)) + r * Real.log L))) := by
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal ((hfiber_card y hyF).trans (r_code_card_le_exp hL hr0 hr1))
        have hc_le : ((E.filter (fun x ↦ g x = y)).card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp ((n : ℝ) * (η + 2 * r * M))) ≤ c := by
          calc ((E.filter (fun x ↦ g x = y)).card : ℝ≥0∞) *
                ENNReal.ofReal (Real.exp ((n : ℝ) * (η + 2 * r * M)))
              ≤ ENNReal.ofReal (Real.exp ((n : ℝ) *
                  ((-r * Real.log r - (1 - r) * Real.log (1 - r)) + r * Real.log L))) *
                  ENNReal.ofReal (Real.exp ((n : ℝ) * (η + 2 * r * M))) := by gcongr
            _ = c := by
                dsimp [c, K]
                rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
        gcongr

private lemma tendsto_smallR_error_zero (L : ℕ) (M : ℝ) :
    Filter.Tendsto
      (fun r : ℝ ↦ (-r * Real.log r - (1 - r) * Real.log (1 - r)) + r * Real.log L + 2 * r * M)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : Filter.Tendsto (fun r : ℝ ↦ r * Real.log L) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id'.mul continuous_const).continuousAt.tendsto :
        Filter.Tendsto (fun r : ℝ ↦ r * Real.log L) (𝓝[>] 0) (𝓝 (0 * Real.log L)))
  have h2 : Filter.Tendsto (fun r : ℝ ↦ 2 * r * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id').mul continuous_const).continuousAt.tendsto :
        Filter.Tendsto (fun r : ℝ ↦ 2 * r * M) (𝓝[>] 0) (𝓝 (2 * (0 : ℝ) * M)))
  simpa using (tendsto_binary_entropy_zero.add h1).add h2

/-- On a compact metric space with a continuous self-map `f` and continuous potential `φ : C(X, ℝ)`,
the single-map topological $r$-pressure converges to the Bowen--Walters topological pressure as
$r \to 0^+$. -/
theorem tendsto_singleRPressure_topologicalPressure {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) (φ : C(X, ℝ)) :
    Filter.Tendsto (fun r ↦ singleRPressure f φ r) (𝓝[>] 0)
      (𝓝 (Dynamics.topologicalPressure f φ Set.univ)) := by
  classical
  by_cases hne : Nonempty X
  · have : Nonempty X := hne
    have h_tendsto_sup : Filter.Tendsto (fun r ↦ singleRPressure f φ r) (𝓝[>] 0)
        (𝓝 (⨆ r > (0 : ℝ), singleRPressure f φ r)) := by
      have heq : (⨆ r > (0 : ℝ), singleRPressure f φ r) =
          sSup ((fun r ↦ singleRPressure f φ r) '' Set.Ioi 0) := by
        rw [sSup_image]; simp only [Set.mem_Ioi]
      exact heq ▸ AntitoneOn.tendsto_nhdsGT
        ((singleRPressure_antitone f φ).antitoneOn (Set.Ioi 0)) (OrderTop.bddAbove _)
    suffices h_eq : (⨆ r > (0 : ℝ), singleRPressure f φ r) =
        Dynamics.topologicalPressure f φ Set.univ by rwa [← h_eq]
    refine le_antisymm (iSup₂_le fun r hr ↦ singleRPressure_le_topologicalPressure hf φ hr) ?_
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
    let M : ℝ := max M₀ 0
    have hbdd : ∀ w : X, |φ w| ≤ M := fun w ↦
      (Real.norm_eq_abs (φ w) ▸ hM₀ w (Set.mem_univ w)).trans (le_max_left _ _)
    have huc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous φ.continuous
    refine Dynamics.ereal_le_of_forall_pos_le_add fun δ hδ ↦ iSup₂_le fun U₀ hU₀ ↦ ?_
    let η : ℝ := δ / 2
    obtain ⟨ε₁, hε₁_pos, hε₁_osc⟩ := Metric.uniformContinuous_iff.mp huc η (half_pos hδ)
    obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := Metric.mem_uniformity_dist.mp hU₀
    let ε : ℝ := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
    have hU_sub : Dynamics.metricEntourage (X := X) ε ⊆ U₀ :=
      fun _ hp ↦ hε₂_sub (lt_of_lt_of_le hp (min_le_right _ _))
    have hosc : ∀ ⦃u v : X⦄, dist u v < ε / 4 → |φ u - φ v| ≤ η := fun u v huv ↦ by
      have hlt4 : ε / 4 < ε := by linarith
      have huv' : dist u v < ε₁ := (huv.trans hlt4).trans_le (min_le_left _ _)
      exact (Real.dist_eq (φ u) (φ v) ▸ hε₁_osc huv').le
    obtain ⟨B_set, _, hB_fin, hB_cov⟩ :=
      isCompact_univ.elim_finite_subcover_image (fun (w : X) _ ↦ Metric.isOpen_ball)
        (fun (w : X) _ ↦ Set.mem_iUnion₂.mpr
          ⟨w, Set.mem_univ w, Metric.mem_ball_self (by positivity : 0 < ε / 8)⟩)
    let B : Finset X := hB_fin.toFinset
    have hB_ne : B.Nonempty := by
      obtain ⟨x₀⟩ := hne
      obtain ⟨w, hwB, _⟩ := Set.mem_iUnion₂.mp (hB_cov (Set.mem_univ x₀))
      exact ⟨w, hB_fin.mem_toFinset.mpr hwB⟩
    let L : ℕ := B.card
    have hL : 1 ≤ L := Finset.one_le_card.mpr hB_ne
    let eB : Fin L ≃ ↥B := B.equivFin.symm
    let z : Fin L → X := fun l ↦ (eB l).1
    have hz_cov : ∀ w : X, ∃ l : Fin L, dist w (z l) < ε / 8 := fun w ↦ by
      obtain ⟨u, huB, hwu⟩ := Set.mem_iUnion₂.mp (hB_cov (Set.mem_univ w))
      exact ⟨eB.symm ⟨u, hB_fin.mem_toFinset.mpr huB⟩, by simpa [z] using Metric.mem_ball.mp hwu⟩
    have hev_small : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 / 2 ∧
        (-r * Real.log r - (1 - r) * Real.log (1 - r)) + r * Real.log L + 2 * r * M < δ / 2 := by
      filter_upwards [eventually_mem_nhdsWithin,
        tendsto_nhdsWithin_of_tendsto_nhds continuous_id'.continuousAt.tendsto
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        (tendsto_smallR_error_zero L M).eventually (Iio_mem_nhds (half_pos hδ))] with r h1 h2 h3
        using ⟨h1, h2, h3⟩
    obtain ⟨r, hr0, hr1, hr_lt⟩ := hev_small.exists
    let K : ℝ := (-r * Real.log r - (1 - r) * Real.log (1 - r)) + r * Real.log L + η + 2 * r * M
    have hK_le : K ≤ δ := by dsimp [K, η]; linarith
    let w : ℕ → ℝ≥0∞ := fun n ↦ EReal.exp ((K : EReal) * (n : EReal))
    have hw_sup : ExpGrowth.expGrowthSup w = (K : EReal) := ExpGrowth.expGrowthSup_exp
    have hev_part :
        Dynamics.netPartitionSum f φ Set.univ (Dynamics.metricEntourage ε) ≤ᶠ[Filter.atTop]
          w * fun n ↦ singleRSpanPartitionSum f φ n (ε / 4) r := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hexp_w : ENNReal.ofReal (Real.exp ((n : ℝ) * K)) = w n := by
        dsimp [w]; rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_comm K (n : ℝ), EReal.exp_coe]
      rw [Pi.mul_apply, ← hexp_w]
      exact netPartitionSum_le_exp_mul_singleRSpanPartitionSum (f := f) hε_pos (half_pos hδ).le
        (le_max_right _ _) hL z hz_cov hosc hbdd hr0 hr1 hn
    calc Dynamics.netPressureEntourage f φ Set.univ U₀
        ≤ Dynamics.netPressureEntourage f φ Set.univ (Dynamics.metricEntourage ε) :=
          Dynamics.netPressureEntourage_antitone f φ Set.univ hU_sub
      _ ≤ ExpGrowth.expGrowthSup (w * fun n ↦ singleRSpanPartitionSum f φ n (ε / 4) r) :=
          ExpGrowth.expGrowthSup_eventually_monotone hev_part
      _ ≤ ExpGrowth.expGrowthSup w + singleRPressureEps f φ (ε / 4) r :=
          ExpGrowth.expGrowthSup_mul_le (.inl (hw_sup ▸ EReal.coe_ne_bot K))
            (.inl (hw_sup ▸ EReal.coe_ne_top K))
      _ = singleRPressureEps f φ (ε / 4) r + (K : EReal) := by rw [hw_sup, add_comm]
      _ ≤ singleRPressure f φ r + (K : EReal) :=
          add_le_add_left (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦
            singleRPressureEps f φ ε' r) (ε / 4) (by positivity)) _
      _ ≤ (⨆ r' > (0 : ℝ), singleRPressure f φ r') + (δ : EReal) :=
          add_le_add
            (le_iSup₂ (f := fun (r' : ℝ) (_ : 0 < r') ↦ singleRPressure f φ r') r hr0)
            (EReal.coe_le_coe_iff.mpr hK_le)
  · have : IsEmpty X := not_nonempty_iff.mp hne
    have hU : (Set.univ : Set X) = ∅ := Set.univ_eq_empty_iff.mpr this
    simp [hU, singleRPressure_of_isEmpty]

/-- On a compact metric space with a continuous self-map `f`, the single-map topological
$r$-entropy converges to the topological entropy as $r \to 0^+$. -/
theorem tendsto_singleREntropy_coverEntropy {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) :
    Filter.Tendsto (fun r ↦ singleREntropy f r) (𝓝[>] 0)
      (𝓝 (Dynamics.coverEntropy f Set.univ)) := by
  simpa [singleRPressure_zero hf] using
    tendsto_singleRPressure_topologicalPressure hf (0 : C(X, ℝ))

end SmallRLimit

end Papers.arxiv_2012_15457
