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
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2011_13476.Defs
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Clustering++` and Generalized Arthur–Vassilvitskii Approximation (`arXiv:2011.13476`)

This module formalizes Algorithm `\ref{1}` (`Clustering++`) and Theorem `\ref{mainthe}`
(Theorem 7 of `[statman2020k]`) from Statman, Rozenberg, and Feldman (*"Faster Projective
Clustering Approximation of Big Data"*, `arXiv:2011.13476`) unconditionally under standard Lean
axioms.

## Main definitions

- `Papers.arxiv_2011_13476.weightedSamplePMF`, `pmfExpect`: finite-support weighted sampling
  distribution and real expectation.
- `Papers.arxiv_2011_13476.clusteringPPStep`, `clusteringPP`, `clusteringPPSupport`: exact
  `PMF` semantics of Algorithm `\ref{1}` (`Clustering++`, `main.tex:594-611`).
- `Papers.arxiv_2011_13476.harmonicReal`: real harmonic numbers `H_n`.

## Main results

- `Papers.arxiv_2011_13476.uniform_single_cluster_bound`, `d2_single_cluster_bound`:
  single-cluster uniform and `D²`-sampling bounds for arbitrary `ρ`-distances.
- `Papers.arxiv_2011_13476.clusteringPP_potential_induction`: generalized Arthur–Vassilvitskii
  Lemma 3.3 potential induction for arbitrary `ρ`-distances.
- `Papers.arxiv_2011_13476.clusteringPP_expected_cost_le_of_centers`,
  `clusteringPP_expected_cost_le_optAmbient`, `theorem_mainthe`:
  expectation and Markov high-probability `O(ρ² log k)` approximation bounds for `Clustering++`
  (Theorem `\ref{mainthe}`, Theorem 7 of `[statman2020k]`, `main.tex:612-618`).
-/

public section

namespace Papers.arxiv_2011_13476

open scoped ENNReal

/-! ### Finite-support weighted sampling and expectation API -/

private noncomputable def pickMem {α : Type*} {P : Finset α} (hP : P.Nonempty) : α :=
  hP.choose

private theorem pickMem_mem {α : Type*} {P : Finset α} (hP : P.Nonempty) :
    pickMem hP ∈ P :=
  hP.choose_spec

private noncomputable def weightedSamplePMFPos {α : Type*} (P : Finset α) (μ : α → ℝ)
    (hZ : (∑ p ∈ P, ENNReal.ofReal (μ p)) ≠ 0) : PMF α := by
  classical
  let Z : ℝ≥0∞ := ∑ p ∈ P, ENNReal.ofReal (μ p)
  exact ⟨fun p ↦ if p ∈ P then ENNReal.ofReal (μ p) / Z else 0, by
    have hZ_ne_top : Z ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun p _ ↦ ENNReal.ofReal_lt_top).ne
    have hsum : ∑ p ∈ P, (if p ∈ P then ENNReal.ofReal (μ p) / Z else 0) = 1 := by
      have h1 : ∑ p ∈ P, (if p ∈ P then ENNReal.ofReal (μ p) / Z else 0) =
          ∑ p ∈ P, ENNReal.ofReal (μ p) / Z :=
        Finset.sum_congr rfl fun p hp ↦ by simp [hp]
      rw [h1, ← ENNReal.sum_div]
      exact ENNReal.div_self hZ hZ_ne_top
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero fun p hp ↦ by simp [hp]⟩

private theorem weightedSamplePMFPos_apply {α : Type*} (P : Finset α) (μ : α → ℝ)
    (hZ : (∑ p ∈ P, ENNReal.ofReal (μ p)) ≠ 0) (p : α) :
    weightedSamplePMFPos P μ hZ p =
      by
        classical
        exact if p ∈ P then ENNReal.ofReal (μ p) / ∑ q ∈ P, ENNReal.ofReal (μ q) else 0 :=
  rfl

/-- Weighted sampling distribution on a nonempty finite set `P` with nonnegative weights `μ`:
samples `p ∈ P` with probability `max (μ p) 0 / ∑_{q ∈ P} max (μ q) 0` when the denominator is
positive, and falls back to `PMF.pure (pickMem hP)` when all weights are nonpositive. -/
noncomputable def weightedSamplePMF {α : Type*} (P : Finset α) (hP : P.Nonempty)
    (μ : α → ℝ) : PMF α := by
  classical
  exact if hZ : (∑ p ∈ P, ENNReal.ofReal (μ p)) = 0 then PMF.pure (pickMem hP)
    else weightedSamplePMFPos P μ hZ

/-- Expectation of a real-valued function under a `PMF`. -/
noncomputable def pmfExpect {β : Type*} (d : PMF β) (g : β → ℝ) : ℝ :=
  ∑' b, (d b).toReal * g b

theorem weightedSamplePMF_support_subset {α : Type*} (P : Finset α) (hP : P.Nonempty)
    (μ : α → ℝ) : (weightedSamplePMF P hP μ).support ⊆ (P : Set α) := by
  classical
  intro p hp
  have hne : weightedSamplePMF P hP μ p ≠ 0 := Function.mem_support.mp hp
  unfold weightedSamplePMF at hne
  by_cases hZ : (∑ q ∈ P, ENNReal.ofReal (μ q)) = 0
  · rw [dite_eq_left_of_eq_true (eq_true hZ), PMF.pure_apply] at hne
    have heq : p = pickMem hP := by
      by_contra h
      simp [h] at hne
    rw [heq]
    exact pickMem_mem hP
  · rw [dite_eq_right_of_eq_false (eq_false hZ), weightedSamplePMFPos_apply] at hne
    by_contra hpP
    have hpP' : p ∉ P := hpP
    simp only [hpP', ↓reduceIte, ne_eq, not_true_eq_false] at hne

theorem weightedSamplePMF_apply_of_pos {α : Type*} [DecidableEq α] (P : Finset α) (hP : P.Nonempty)
    {μ : α → ℝ} (hμ : ∀ p ∈ P, 0 ≤ μ p) (hpos : 0 < ∑ p ∈ P, μ p) (p : α) :
    ((weightedSamplePMF P hP μ) p).toReal =
      if p ∈ P then μ p / ∑ q ∈ P, μ q else 0 := by
  have hZeq : (∑ q ∈ P, ENNReal.ofReal (μ q)) = ENNReal.ofReal (∑ q ∈ P, μ q) :=
    (ENNReal.ofReal_sum_of_nonneg hμ).symm
  have hZne : (∑ q ∈ P, ENNReal.ofReal (μ q)) ≠ 0 := by
    rw [hZeq]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  unfold weightedSamplePMF
  rw [dite_eq_right_of_eq_false (eq_false hZne), weightedSamplePMFPos_apply]
  by_cases hp : p ∈ P
  · simp only [hp, ↓reduceIte]
    rw [hZeq, ENNReal.toReal_div, ENNReal.toReal_ofReal (hμ p hp),
      ENNReal.toReal_ofReal hpos.le]
  · simp only [hp, ↓reduceIte, ENNReal.toReal_zero]

theorem pmfExpect_eq_sum {β : Type*} (d : PMF β) (g : β → ℝ) (S : Finset β)
    (hS : ∀ b, b ∉ S → d b = 0) :
    pmfExpect d g = ∑ b ∈ S, (d b).toReal * g b := by
  unfold pmfExpect
  exact tsum_eq_sum fun b hb ↦ by simp [hS b hb]

theorem pmfExpect_pure {β : Type*} (a : β) (g : β → ℝ) :
    pmfExpect (PMF.pure a) g = g a := by
  rw [pmfExpect_eq_sum (PMF.pure a) g {a} (fun b hb ↦ by
    simp only [Finset.mem_singleton] at hb
    simp [PMF.pure_apply, hb])]
  simp

theorem pmfExpect_map_of_finSupport {α β : Type*} (d : PMF α) (f : α → β) (g : β → ℝ)
    (S : Finset α) (hS : ∀ a, a ∉ S → d a = 0) :
    pmfExpect (d.map f) g = pmfExpect d (fun a ↦ g (f a)) := by
  classical
  have hT : ∀ b, b ∉ S.image f → (d.map f) b = 0 := by
    intro b hb
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases ha : a ∈ S
    · have hne : b ≠ f a := fun heq ↦ hb (Finset.mem_image.mpr ⟨a, ha, heq.symm⟩)
      simp [hne]
    · simp [hS a ha]
  rw [pmfExpect_eq_sum (d.map f) g (S.image f) hT, pmfExpect_eq_sum d _ S hS]
  have hmap_toReal : ∀ b ∈ S.image f,
      ((d.map f) b).toReal = ∑ a ∈ S, if b = f a then (d a).toReal else 0 := by
    intro b _
    rw [PMF.map_apply]
    have hts : (∑' a, if b = f a then d a else 0) = ∑ a ∈ S, if b = f a then d a else 0 :=
      tsum_eq_sum fun a ha ↦ by simp [hS a ha]
    rw [hts, ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs
      · exact d.apply_ne_top a
      · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  calc ∑ b ∈ S.image f, ((d.map f) b).toReal * g b
      = ∑ b ∈ S.image f, (∑ a ∈ S, if b = f a then (d a).toReal else 0) * g b :=
        Finset.sum_congr rfl fun b hb ↦ by rw [hmap_toReal b hb]
    _ = ∑ b ∈ S.image f, ∑ a ∈ S, (if b = f a then (d a).toReal * g b else 0) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    _ = ∑ a ∈ S, ∑ b ∈ S.image f, (if b = f a then (d a).toReal * g b else 0) :=
        Finset.sum_comm
    _ = ∑ a ∈ S, (d a).toReal * g (f a) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.sum_ite_eq' (S.image f) (f a)]
        simp [Finset.mem_image_of_mem f ha]

theorem pmfExpect_bind_of_finSupport {α β : Type*} (d : PMF α) (k : α → PMF β) (g : β → ℝ)
    (S : Finset α) (hS : ∀ a, a ∉ S → d a = 0)
    (T : Finset β) (hT : ∀ a ∈ S, ∀ b, b ∉ T → k a b = 0) :
    pmfExpect (d.bind k) g = pmfExpect d (fun a ↦ pmfExpect (k a) g) := by
  have hbindT : ∀ b, b ∉ T → (d.bind k) b = 0 := by
    intro b hb
    rw [PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases ha : a ∈ S
    · simp [hT a ha b hb]
    · simp [hS a ha]
  rw [pmfExpect_eq_sum (d.bind k) g T hbindT, pmfExpect_eq_sum d _ S hS]
  have hbind_toReal : ∀ b ∈ T,
      ((d.bind k) b).toReal = ∑ a ∈ S, (d a).toReal * (k a b).toReal := by
    intro b _
    rw [PMF.bind_apply]
    have hts : (∑' a, d a * k a b) = ∑ a ∈ S, d a * k a b :=
      tsum_eq_sum fun a ha ↦ by simp [hS a ha]
    rw [hts, ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (d.apply_ne_top a)
      ((k a).apply_ne_top b))]
    refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  calc ∑ b ∈ T, ((d.bind k) b).toReal * g b
      = ∑ b ∈ T, (∑ a ∈ S, (d a).toReal * (k a b).toReal) * g b :=
        Finset.sum_congr rfl fun b hb ↦ by rw [hbind_toReal b hb]
    _ = ∑ b ∈ T, ∑ a ∈ S, (d a).toReal * ((k a b).toReal * g b) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a ∈ S, ∑ b ∈ T, (d a).toReal * ((k a b).toReal * g b) := Finset.sum_comm
    _ = ∑ a ∈ S, (d a).toReal * (∑ b ∈ T, (k a b).toReal * g b) :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a ∈ S, (d a).toReal * pmfExpect (k a) g :=
        Finset.sum_congr rfl fun a ha ↦ by rw [pmfExpect_eq_sum (k a) g T (hT a ha)]

theorem pmfExpect_weightedSamplePMF {α : Type*} (P : Finset α) (hP : P.Nonempty)
    {μ : α → ℝ} (hμ : ∀ p ∈ P, 0 ≤ μ p) (hpos : 0 < ∑ p ∈ P, μ p) (g : α → ℝ) :
    pmfExpect (weightedSamplePMF P hP μ) g = (∑ p ∈ P, μ p * g p) / ∑ q ∈ P, μ q := by
  classical
  have hS : ∀ p, p ∉ P → weightedSamplePMF P hP μ p = 0 := by
    intro p hp
    by_contra hne
    exact hp (weightedSamplePMF_support_subset P hP μ (Function.mem_support.mpr hne))
  rw [pmfExpect_eq_sum _ g P hS, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [weightedSamplePMF_apply_of_pos P hP hμ hpos p]
  simp only [hp, ↓reduceIte]
  ring

theorem pmf_sum_toReal_eq_one {β : Type*} (d : PMF β) (S : Finset β)
    (hS : ∀ b, b ∉ S → d b = 0) : ∑ b ∈ S, (d b).toReal = 1 := by
  have hts : (∑ b ∈ S, d b) = 1 := by
    have h1 : (∑' b, d b) = ∑ b ∈ S, d b := tsum_eq_sum (s := S) fun b hb ↦ hS b hb
    rw [← h1]
    exact d.tsum_coe
  have h1 := congrArg ENNReal.toReal hts
  rw [ENNReal.toReal_sum (fun b _ ↦ d.apply_ne_top b), ENNReal.toReal_one] at h1
  exact h1

theorem pmf_toOuterMeasure_toReal_eq_sum {β : Type*} (d : PMF β) (S : Finset β)
    (hS : ∀ b, b ∉ S → d b = 0) (E : Set β) :
    (d.toOuterMeasure E).toReal = ∑ b ∈ S, (d b).toReal * E.indicator 1 b := by
  rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
  have hts : (∑' b, d b * E.indicator 1 b) = ∑ b ∈ S, d b * E.indicator 1 b :=
    tsum_eq_sum fun b hb ↦ by simp [hS b hb]
  rw [hts, ENNReal.toReal_sum (fun b _ ↦ ENNReal.mul_ne_top (d.apply_ne_top b)
    (by
      by_cases hb : b ∈ E
      · simp [Set.indicator_of_mem hb]
      · simp [Set.indicator_of_notMem hb]))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ E
  · simp [Set.indicator_of_mem hb]
  · simp [Set.indicator_of_notMem hb]

/-- Markov's inequality for finite-support `PMF`s, handling both `B = 0` and `B > 0`. -/
theorem pmf_prob_le_of_expect_le {β : Type*} (d : PMF β) (S : Finset β)
    (hS : ∀ b, b ∉ S → d b = 0) {g : β → ℝ} (hg : ∀ b ∈ S, 0 ≤ g b)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hExp : pmfExpect d g ≤ B) :
    1 - δ ≤ (d.toOuterMeasure { b | g b ≤ B / δ }).toReal := by
  classical
  have hcompl : { b | B / δ < g b }ᶜ = { b | g b ≤ B / δ } := by
    ext b; simp [not_lt]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl d { b | B / δ < g b }
  rw [hcompl] at hadd
  suffices htail : (d.toOuterMeasure { b | B / δ < g b }).toReal ≤ δ by linarith
  by_cases hB0 : B = 0
  · subst hB0
    have hsum0 : ∑ b ∈ S, (d b).toReal * g b = 0 := by
      rw [← pmfExpect_eq_sum d g S hS]
      exact le_antisymm hExp (by
        rw [pmfExpect_eq_sum d g S hS]
        exact Finset.sum_nonneg fun b hb ↦ mul_nonneg ENNReal.toReal_nonneg (hg b hb))
    have hzero : ∀ b ∈ S, (d b).toReal * g b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
        mul_nonneg ENNReal.toReal_nonneg (hg b hb)).mp hsum0
    rw [pmf_toOuterMeasure_toReal_eq_sum d S hS]
    have hsum_tail : ∑ b ∈ S, (d b).toReal * { b | (0 : ℝ) / δ < g b }.indicator 1 b = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      by_cases hgt : b ∈ { b | (0 : ℝ) / δ < g b }
      · have hgt' : 0 < g b := by simpa using hgt
        have hd0 : (d b).toReal = 0 := (mul_eq_zero.mp (hzero b hb)).resolve_right hgt'.ne'
        simp [hd0]
      · rw [Set.indicator_of_notMem hgt, mul_zero]
    rw [hsum_tail]
    exact hδ.le
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have htpos : 0 < B / δ := div_pos hBpos hδ
    have hmul : (B / δ) * (d.toOuterMeasure { b | B / δ < g b }).toReal ≤ B := by
      rw [pmf_toOuterMeasure_toReal_eq_sum d S hS, Finset.mul_sum]
      calc ∑ b ∈ S, B / δ * ((d b).toReal * { b | B / δ < g b }.indicator 1 b)
          ≤ ∑ b ∈ S, (d b).toReal * g b := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            by_cases hgt : b ∈ { b | B / δ < g b }
            · have hgt' : B / δ < g b := hgt
              rw [Set.indicator_of_mem hgt, Pi.one_apply, mul_one]
              nlinarith [ENNReal.toReal_nonneg (a := d b)]
            · rw [Set.indicator_of_notMem hgt, mul_zero, mul_zero]
              exact mul_nonneg ENNReal.toReal_nonneg (hg b hb)
        _ = pmfExpect d g := (pmfExpect_eq_sum d g S hS).symm
        _ ≤ B := hExp
    have hdiv : (d.toOuterMeasure { b | B / δ < g b }).toReal ≤ B / (B / δ) :=
      (le_div_iff₀' htpos).mpr hmul
    have hsimp : B / (B / δ) = δ := by field_simp [hBpos.ne', hδ.ne']
    rwa [hsimp] at hdiv

/-! ### Algorithm 1 (`Clustering++`) -/

/-- One step of `Clustering++` (Algorithm `\ref{1}`, `main.tex:605-607`): sample a point `y ∈ P`
with probability proportional to `w(y) f(y, Y)` (or `w(y)` when `Y = ∅`) and insert `y` into `Y`. -/
noncomputable def clusteringPPStep {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.Nonempty) (w : α → ℝ) (f : α → α → ℝ)
    (Y : Finset α) : PMF (Finset α) :=
  (weightedSamplePMF P hP (fun p ↦ w p * pointSetDist f p Y)).map (fun y ↦ insert y Y)

/-- `Clustering++(P, w, X, t, f)` (Algorithm `\ref{1}`, `main.tex:594-611`): starting from center
set `X`, run `t` steps of `D²`-sampling proportional to `w(p) f(p, Y)`. -/
noncomputable def clusteringPP {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.Nonempty) (w : α → ℝ) (f : α → α → ℝ) :
    Finset α → ℕ → PMF (Finset α)
  | X, 0 => PMF.pure X
  | X, t + 1 => (clusteringPPStep P hP w f X).bind (fun Y ↦ clusteringPP P hP w f Y t)

/-- Finite ambient support containing every output of `clusteringPP P hP w f X t`. -/
def clusteringPPSupport {α : Type*} [DecidableEq α] (P X : Finset α) : Finset (Finset α) :=
  P.powerset.image (fun A ↦ X ∪ A)

theorem clusteringPPStep_eq {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.Nonempty) (w : α → ℝ) (f : α → α → ℝ) (Y : Finset α) :
    clusteringPPStep P hP w f Y =
      (weightedSamplePMF P hP (fun p ↦ w p * pointSetDist f p Y)).map (fun y ↦ insert y Y) := by
  rfl

theorem clusteringPP_zero {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.Nonempty) (w : α → ℝ) (f : α → α → ℝ) (X : Finset α) :
    clusteringPP P hP w f X 0 = PMF.pure X := by
  rfl

theorem clusteringPP_succ {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.Nonempty) (w : α → ℝ) (f : α → α → ℝ) (X : Finset α) (t : ℕ) :
    clusteringPP P hP w f X (t + 1) =
      (clusteringPPStep P hP w f X).bind (fun Y ↦ clusteringPP P hP w f Y t) := by
  rfl

theorem mem_clusteringPPSupport {α : Type*} [DecidableEq α] {P X Y : Finset α} :
    Y ∈ clusteringPPSupport P X ↔ ∃ A ⊆ P, X ∪ A = Y := by
  simp [clusteringPPSupport]

theorem clusteringPPStep_support_subset {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.Nonempty) (w : α → ℝ) (f : α → α → ℝ) (X : Finset α)
    {Y : Finset α} (hY : Y ∈ (clusteringPPStep P hP w f X).support) :
    ∃ y ∈ P, Y = insert y X := by
  rw [clusteringPPStep, PMF.mem_support_map_iff] at hY
  obtain ⟨y, hy, rfl⟩ := hY
  exact ⟨y, weightedSamplePMF_support_subset P hP _ hy, rfl⟩

theorem clusteringPP_support_props {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.Nonempty) (w : α → ℝ) (f : α → α → ℝ) :
    ∀ (t : ℕ) (X Y : Finset α), Y ∈ (clusteringPP P hP w f X t).support →
      X ⊆ Y ∧ Y ⊆ X ∪ P ∧ Y.card ≤ X.card + t ∧ (1 ≤ t → Y.Nonempty) := by
  intro t
  induction t with
  | zero =>
    intro X Y hY
    rw [clusteringPP, PMF.mem_support_pure_iff] at hY
    subst hY
    exact ⟨Finset.Subset.rfl, Finset.subset_union_left, le_rfl, fun h ↦ by omega⟩
  | succ t ih =>
    intro X Y hY
    rw [clusteringPP, PMF.mem_support_bind_iff] at hY
    obtain ⟨Z, hZ, hYZ⟩ := hY
    obtain ⟨y, hyP, rfl⟩ := clusteringPPStep_support_subset P hP w f X hZ
    obtain ⟨h1, h2, h3, _⟩ := ih (insert y X) Y hYZ
    refine ⟨(Finset.subset_insert y X).trans h1, ?_, ?_, fun _ ↦ ?_⟩
    · refine h2.trans ?_
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_insert.mp hz1 with rfl | hzX
        · exact Finset.mem_union_right X hyP
        · exact Finset.mem_union_left P hzX
      · exact Finset.mem_union_right X hz2
    · have hcard : (insert y X).card ≤ X.card + 1 := Finset.card_insert_le y X
      omega
    · exact ⟨y, h1 (Finset.mem_insert_self y X)⟩

theorem clusteringPP_apply_eq_zero_of_not_mem {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.Nonempty) (w : α → ℝ) (f : α → α → ℝ) (X : Finset α) (t : ℕ)
    (Y : Finset α) (hY : Y ∉ clusteringPPSupport P X) :
    clusteringPP P hP w f X t Y = 0 := by
  by_contra hne
  have hmem : Y ∈ (clusteringPP P hP w f X t).support := Function.mem_support.mpr hne
  obtain ⟨hXY, hYsub, -, -⟩ := clusteringPP_support_props P hP w f t X Y hmem
  apply hY
  rw [clusteringPPSupport, Finset.mem_image]
  refine ⟨Y \ X, Finset.mem_powerset.mpr ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_sdiff] at hz
    rcases Finset.mem_union.mp (hYsub hz.1) with h | h
    · exact absurd h hz.2
    · exact h
  · exact Finset.union_sdiff_of_subset hXY

theorem clusteringPP_add {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.Nonempty) (w : α → ℝ) (f : α → α → ℝ) (X : Finset α)
    (t₁ t₂ : ℕ) :
    clusteringPP P hP w f X (t₁ + t₂) =
      (clusteringPP P hP w f X t₁).bind (fun Y ↦ clusteringPP P hP w f Y t₂) := by
  induction t₁ generalizing X with
  | zero =>
    simp [clusteringPP]
  | succ t₁ ih =>
    rw [Nat.succ_add, clusteringPP, clusteringPP, PMF.bind_bind]
    congr 1
    funext Y
    exact ih Y

theorem clusteringPP_expected_cost_anti {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.Nonempty) {w : α → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    (f : α → α → ℝ) {X : Finset α} (hX : X.Nonempty) (t : ℕ) :
    pmfExpect (clusteringPP P hP w f X t) (fun Y ↦ cost f P w Y) ≤ cost f P w X := by
  rw [pmfExpect_eq_sum _ _ (clusteringPPSupport P X)
    (clusteringPP_apply_eq_zero_of_not_mem P hP w f X t)]
  calc ∑ Y ∈ clusteringPPSupport P X, (clusteringPP P hP w f X t Y).toReal * cost f P w Y
      ≤ ∑ Y ∈ clusteringPPSupport P X, (clusteringPP P hP w f X t Y).toReal * cost f P w X := by
        refine Finset.sum_le_sum fun Y _ ↦ ?_
        by_cases h0 : clusteringPP P hP w f X t Y = 0
        · simp [h0]
        · have hXY := (clusteringPP_support_props P hP w f t X Y
            (Function.mem_support.mpr h0)).1
          exact mul_le_mul_of_nonneg_left (cost_anti f hw hX hXY) ENNReal.toReal_nonneg
    _ = (∑ Y ∈ clusteringPPSupport P X, (clusteringPP P hP w f X t Y).toReal) * cost f P w X :=
        (Finset.sum_mul _ _ _).symm
    _ = cost f P w X := by
        rw [pmf_sum_toReal_eq_one _ _ (clusteringPP_apply_eq_zero_of_not_mem P hP w f X t),
          one_mul]

/-! ### Single-cluster and Arthur–Vassilvitskii potential bounds for `ρ`-distances -/

/-- Cleared-denominator uniform single-cluster bound for a `ρ`-distance:
`∑_{y ∈ A} w(y) cost(A, w, {y}) ≤ (∑_{p ∈ A} w(p)) · (2 ρ cost(A, w, {c}))`. -/
theorem uniform_single_cluster_bound {α : Type*} {ρ : ℝ} {f : α → α → ℝ}
    (hf : IsRhoDistance ρ f) (A : Finset α) {w : α → ℝ} (hw : ∀ p ∈ A, 0 ≤ w p) (c : α) :
    ∑ y ∈ A, w y * cost f A w {y} ≤ (∑ p ∈ A, w p) * (2 * ρ * cost f A w {c}) := by
  have hstep : ∀ y ∈ A, cost f A w {y} ≤
      ρ * (cost f A w {c} + (∑ p ∈ A, w p) * f y c) := by
    intro y _
    rw [cost_eq_sum, cost_eq_sum]
    calc ∑ p ∈ A, w p * pointSetDist f p {y}
        = ∑ p ∈ A, w p * f p y := by simp only [pointSetDist_singleton]
      _ ≤ ∑ p ∈ A, w p * (ρ * (f p c + f c y)) :=
          Finset.sum_le_sum fun p hp ↦
            mul_le_mul_of_nonneg_left (hf.triangle p c y) (hw p hp)
      _ = ρ * (∑ p ∈ A, w p * f p c + (∑ p ∈ A, w p) * f y c) := by
          rw [hf.symm c y, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = ρ * (∑ p ∈ A, w p * pointSetDist f p {c} + (∑ p ∈ A, w p) * f y c) := by
          simp only [pointSetDist_singleton]
  calc ∑ y ∈ A, w y * cost f A w {y}
      ≤ ∑ y ∈ A, w y * (ρ * (cost f A w {c} + (∑ p ∈ A, w p) * f y c)) :=
        Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hstep y hy) (hw y hy)
    _ = ∑ y ∈ A, (w y * (ρ * cost f A w {c}) + (ρ * (∑ p ∈ A, w p)) * (w y * f y c)) :=
        Finset.sum_congr rfl fun y _ ↦ by ring
    _ = (∑ y ∈ A, w y) * (ρ * cost f A w {c}) +
          (ρ * (∑ p ∈ A, w p)) * (∑ y ∈ A, w y * f y c) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ p ∈ A, w p) * (2 * ρ * cost f A w {c}) := by
        have hcost : ∑ y ∈ A, w y * f y c = cost f A w {c} := by
          simp [cost_eq_sum, pointSetDist_singleton]
        rw [hcost]
        ring

/-- Cleared-denominator `D²`-sampling single-cluster bound for a `ρ`-distance:
`∑_{y ∈ A} w(y) f(y, X) cost(A, w, insert y X) ≤ cost(A, w, X) · (4 ρ² cost(A, w, {c}))`. -/
theorem d2_single_cluster_bound {α : Type*} [DecidableEq α] {ρ : ℝ} {f : α → α → ℝ}
    (hf : IsRhoDistance ρ f) (A : Finset α) {w : α → ℝ} (hw : ∀ p ∈ A, 0 ≤ w p)
    {X : Finset α} (hX : X.Nonempty) (c : α) :
    ∑ y ∈ A, w y * pointSetDist f y X * cost f A w (insert y X) ≤
      cost f A w X * (4 * ρ ^ 2 * cost f A w {c}) := by
  set W := ∑ p ∈ A, w p
  have hW0 : 0 ≤ W := Finset.sum_nonneg hw
  by_cases hWzero : W = 0
  · have hw0 : ∀ y ∈ A, w y = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hWzero
    have hlhs : ∑ y ∈ A, w y * pointSetDist f y X * cost f A w (insert y X) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [hw0 y hy]
    rw [hlhs]
    exact mul_nonneg (cost_nonneg hf.nonneg hw X)
      (mul_nonneg (by positivity) (cost_nonneg hf.nonneg hw {c}))
  · have hWpos : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hWzero)
    have htri_y : ∀ y ∈ A, W * pointSetDist f y X ≤ ρ * cost f A w {y} + ρ * cost f A w X := by
      intro y _
      rw [Finset.sum_mul, cost_eq_sum, cost_eq_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨x, hxX, hfx⟩ := exists_mem_pointSetDist_eq f p hX
      have h1 : pointSetDist f y X ≤ f y x := pointSetDist_le f y hxX
      have h2 : f y x ≤ ρ * (f y p + f p x) := hf.triangle y p x
      have h3 : pointSetDist f y X ≤ ρ * (f p y + pointSetDist f p X) := by
        rw [hf.symm p y, ← hfx]
        exact h1.trans h2
      have h4 := mul_le_mul_of_nonneg_left h3 (hw p hp)
      rw [pointSetDist_singleton]
      linarith
    have hWmul : W * ∑ y ∈ A, w y * pointSetDist f y X * cost f A w (insert y X) ≤
        W * (cost f A w X * (4 * ρ ^ 2 * cost f A w {c})) := by
      have hρ := hf.rho_pos.le
      calc W * ∑ y ∈ A, w y * pointSetDist f y X * cost f A w (insert y X)
          = ∑ y ∈ A, w y * (W * pointSetDist f y X) * cost f A w (insert y X) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ by ring
        _ ≤ ∑ y ∈ A, w y * (ρ * cost f A w {y} + ρ * cost f A w X) *
              cost f A w (insert y X) := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (htri_y y hy) (hw y hy))
              (cost_nonneg hf.nonneg hw (insert y X))
        _ ≤ ∑ y ∈ A, (ρ * w y * cost f A w {y} * cost f A w X +
              ρ * w y * cost f A w X * cost f A w {y}) := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have hleX : cost f A w (insert y X) ≤ cost f A w X :=
              cost_anti f hw hX (Finset.subset_insert y X)
            have hley : cost f A w (insert y X) ≤ cost f A w {y} :=
              cost_anti f hw (Finset.singleton_nonempty y)
                (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self y X))
            have hwy := hw y hy
            have hcX := cost_nonneg hf.nonneg hw X
            have hcy := cost_nonneg hf.nonneg hw {y}
            have ht1 : ρ * w y * cost f A w {y} * cost f A w (insert y X) ≤
                ρ * w y * cost f A w {y} * cost f A w X :=
              mul_le_mul_of_nonneg_left hleX (by positivity)
            have ht2 : ρ * w y * cost f A w X * cost f A w (insert y X) ≤
                ρ * w y * cost f A w X * cost f A w {y} :=
              mul_le_mul_of_nonneg_left hley (by positivity)
            linarith
        _ = 2 * ρ * cost f A w X * ∑ y ∈ A, w y * cost f A w {y} := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ by ring
        _ ≤ 2 * ρ * cost f A w X * (W * (2 * ρ * cost f A w {c})) :=
            mul_le_mul_of_nonneg_left (uniform_single_cluster_bound hf A hw c)
              (mul_nonneg (by positivity) (cost_nonneg hf.nonneg hw X))
        _ = W * (cost f A w X * (4 * ρ ^ 2 * cost f A w {c})) := by ring
    exact le_of_mul_le_mul_left hWmul hWpos

/-! ### Harmonic numbers and logarithmic upper bound -/

/-- Real `n`-th harmonic number `H_n = ∑_{i=1}^n 1 / i`. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)

theorem harmonicReal_zero : harmonicReal 0 = 0 := by
  simp [harmonicReal]

theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + 1 / ((n : ℝ) + 1) := by
  simp [harmonicReal, Finset.sum_range_succ]

theorem harmonicReal_nonneg (n : ℕ) : 0 ≤ harmonicReal n :=
  Finset.sum_nonneg fun i _ ↦ by positivity

theorem harmonicReal_mono {m n : ℕ} (h : m ≤ n) : harmonicReal m ≤ harmonicReal n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ ↦ by positivity

theorem harmonicReal_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    harmonicReal n ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [harmonicReal]
  | succ m hm ih =>
    rw [harmonicReal_succ]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hdiff : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
      field_simp [hm1_pos.ne']
      ring
    rw [hdiff] at hlog
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
    rw [hcast]
    linarith

theorem one_add_harmonicReal_pred_le {k : ℕ} (hk : 2 ≤ k) :
    1 + harmonicReal (k - 1) ≤ 2 * (1 + Real.log k) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h1 := harmonicReal_le_one_add_log hk1
  have hkm1_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
  have hlog_mono : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log hkm1_pos hle
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  linarith

/-! ### Voronoi partition helper and Arthur–Vassilvitskii potential induction -/

/-- Assign each point `p ∈ P` to a nearest center in a nonempty finite center set `C*`. -/
theorem exists_voronoi_partition {α : Type*} [DecidableEq α]
    (f : α → α → ℝ) (P : Finset α) {Cstar : Finset α} (hC : Cstar.Nonempty) :
    ∃ parts : α → Finset α,
      (Cstar : Set α).PairwiseDisjoint parts ∧
      Cstar.biUnion parts = P ∧
      ∀ c ∈ Cstar, ∀ p ∈ parts c, f p c = pointSetDist f p Cstar := by
  classical
  let assign : α → α := fun p ↦ (exists_mem_pointSetDist_eq f p hC).choose
  have hassign_mem : ∀ p, assign p ∈ Cstar := fun p ↦
    (exists_mem_pointSetDist_eq f p hC).choose_spec.1
  have hassign_eq : ∀ p, f p (assign p) = pointSetDist f p Cstar := fun p ↦
    (exists_mem_pointSetDist_eq f p hC).choose_spec.2
  refine ⟨fun c ↦ P.filter (fun p ↦ assign p = c), ?_, ?_, ?_⟩
  · intro c₁ _ c₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.symm.trans hp2.2)
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hpP, _⟩
      exact hpP
    · intro hpP
      exact ⟨assign p, hassign_mem p, hpP, rfl⟩
  · intro c _ p hp
    rw [Finset.mem_filter] at hp
    rw [← hp.2]
    exact hassign_eq p

/-- Generalized Arthur–Vassilvitskii (2007) Lemma 3.3 potential induction for any `ρ`-distance:
with covered subset `Pc` and `|U|` uncovered clusters (`parts i`, center `centers i`), sampling
`t ≤ |U|` additional centers by `Clustering++` satisfies
`E[cost(P, Y)] ≤ (cost(Pc, X) + 4 ρ² ∑_{i ∈ U} opt(parts i)) (1 + H_t)
  + ((|U| - t) / |U|) cost(⋃_{i ∈ U} parts i, X)`. -/
theorem clusteringPP_potential_induction {α ι : Type*} [DecidableEq α]
    {ρ : ℝ} {f : α → α → ℝ} (hf : IsRhoDistance ρ f)
    (P : Finset α) (hP : P.Nonempty) {w : α → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    (parts : ι → Finset α) (centers : ι → α) :
    ∀ (t : ℕ) (U : Finset ι) (Pc X : Finset α),
      t ≤ U.card →
      X.Nonempty →
      (U : Set ι).PairwiseDisjoint parts →
      Disjoint Pc (U.biUnion parts) →
      Pc ∪ U.biUnion parts = P →
      pmfExpect (clusteringPP P hP w f X t) (fun Y ↦ cost f P w Y) ≤
        (cost f Pc w X + 4 * ρ ^ 2 * ∑ i ∈ U, cost f (parts i) w {centers i}) *
          (1 + harmonicReal t) +
        (if U.card = 0 then 0
          else (((U.card : ℝ) - t) / U.card) * cost f (U.biUnion parts) w X) := by
  classical
  intro t
  induction t with
  | zero =>
    intro U Pc X _ _ _ hdisj hpart
    rw [clusteringPP, pmfExpect_pure, harmonicReal_zero, add_zero, mul_one, ← hpart,
      cost_union_disjoint f hdisj]
    have hopt_nn : 0 ≤ 4 * ρ ^ 2 * ∑ i ∈ U, cost f (parts i) w {centers i} := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ ?_)
      refine cost_nonneg hf.nonneg (fun p hp ↦ hw p ?_) _
      rw [← hpart]
      exact Finset.mem_union_right Pc (Finset.mem_biUnion.mpr ⟨i, hi, hp⟩)
    by_cases hU0 : U.card = 0
    · have hUempty : U = ∅ := Finset.card_eq_zero.mp hU0
      rw [hUempty] at hopt_nn ⊢
      simp [cost_empty]
    · simp only [hU0, ↓reduceIte, Nat.cast_zero, sub_zero]
      have hcard_ne : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU0
      rw [div_self hcard_ne, one_mul]
      linarith
  | succ t ih =>
    intro U Pc X htU hX hpair hdisj hpart
    have hUpos : 0 < U.card := by omega
    have hUne0 : U.card ≠ 0 := hUpos.ne'
    have hUcast_pos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hUpos
    simp only [hUne0, ↓reduceIte]
    have hwPc : ∀ p ∈ Pc, 0 ≤ w p := fun p hp ↦ hw p (hpart ▸ Finset.mem_union_left _ hp)
    have hwU : ∀ i ∈ U, ∀ p ∈ parts i, 0 ≤ w p := fun i hi p hp ↦
      hw p (hpart ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hp⟩))
    have hoptU_nn : 0 ≤ ∑ i ∈ U, cost f (parts i) w {centers i} :=
      Finset.sum_nonneg fun i hi ↦ cost_nonneg hf.nonneg (hwU i hi) _
    set optU := ∑ i ∈ U, cost f (parts i) w {centers i}
    set Cc := cost f Pc w X
    set Cu := cost f (U.biUnion parts) w X
    have hCc0 : 0 ≤ Cc := cost_nonneg hf.nonneg hwPc X
    have hCu0 : 0 ≤ Cu :=
      cost_nonneg hf.nonneg (fun p hp ↦ hw p (hpart ▸ Finset.mem_union_right _ hp)) X
    have hCP : cost f P w X = Cc + Cu := by
      rw [← hpart, cost_union_disjoint f hdisj]
    by_cases hCP0 : cost f P w X = 0
    · have hle0 : pmfExpect (clusteringPP P hP w f X (t + 1)) (fun Y ↦ cost f P w Y) ≤ 0 := by
        calc pmfExpect (clusteringPP P hP w f X (t + 1)) (fun Y ↦ cost f P w Y)
            ≤ cost f P w X := clusteringPP_expected_cost_anti P hP hw f hX (t + 1)
          _ = 0 := hCP0
      have hterm1 : 0 ≤ (Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal (t + 1)) :=
        mul_nonneg (add_nonneg hCc0 (mul_nonneg (by positivity) hoptU_nn))
          (by linarith [harmonicReal_nonneg (t + 1)])
      have hterm2 : 0 ≤ (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / U.card) * Cu := by
        refine mul_nonneg (div_nonneg ?_ hUcast_pos.le) hCu0
        have : ((t + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr htU
        linarith
      linarith
    · have hCPpos : 0 < cost f P w X :=
        lt_of_le_of_ne (cost_nonneg hf.nonneg hw X) (Ne.symm hCP0)
      have hstep_exp :
          pmfExpect (clusteringPP P hP w f X (t + 1)) (fun Y ↦ cost f P w Y) =
            (∑ y ∈ P, (w y * pointSetDist f y X) *
              pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y)) /
              cost f P w X := by
        rw [clusteringPP]
        have hSstep : ∀ Z, Z ∉ P.image (fun y ↦ insert y X) →
            clusteringPPStep P hP w f X Z = 0 := by
          intro Z hZ
          by_contra hne
          obtain ⟨y, hyP, rfl⟩ := clusteringPPStep_support_subset P hP w f X
            (Function.mem_support.mpr hne)
          exact hZ (Finset.mem_image_of_mem _ hyP)
        have hTsupp : ∀ Z ∈ P.image (fun y ↦ insert y X), ∀ Y,
            Y ∉ clusteringPPSupport P X → clusteringPP P hP w f Z t Y = 0 := by
          intro Z hZ Y hY
          obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hZ
          by_contra hne
          obtain ⟨h1, h2, -, -⟩ := clusteringPP_support_props P hP w f t (insert y X) Y
            (Function.mem_support.mpr hne)
          apply hY
          rw [clusteringPPSupport, Finset.mem_image]
          have hXY : X ⊆ Y := (Finset.subset_insert y X).trans h1
          refine ⟨Y \ X, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hXY⟩
          intro z hz
          rw [Finset.mem_sdiff] at hz
          rcases Finset.mem_union.mp (h2 hz.1) with hz1 | hz2
          · rcases Finset.mem_insert.mp hz1 with rfl | hzX
            · exact hyP
            · exact absurd hzX hz.2
          · exact hz2
        rw [pmfExpect_bind_of_finSupport _ _ _ (P.image fun y ↦ insert y X) hSstep
            (clusteringPPSupport P X) hTsupp]
        rw [clusteringPPStep, pmfExpect_map_of_finSupport _ _ _ P (fun p hp ↦ by
          by_contra hne
          exact hp (weightedSamplePMF_support_subset P hP _ (Function.mem_support.mpr hne)))]
        have hμnn : ∀ p ∈ P, 0 ≤ w p * pointSetDist f p X := fun p hp ↦
          mul_nonneg (hw p hp) (pointSetDist_nonneg hf.nonneg p X)
        rw [pmfExpect_weightedSamplePMF P hP hμnn (by rwa [← cost_eq_sum])]
        rw [cost_eq_sum]
      have hsum_Pc :
          ∑ y ∈ Pc, (w y * pointSetDist f y X) *
              pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y) ≤
            Cc * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
              (((U.card : ℝ) - t) / U.card) * Cu) := by
        calc ∑ y ∈ Pc, (w y * pointSetDist f y X) *
              pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y)
            ≤ ∑ y ∈ Pc, (w y * pointSetDist f y X) *
                ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
                  (((U.card : ℝ) - t) / U.card) * Cu) := by
              refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (hwPc y hy) (pointSetDist_nonneg hf.nonneg y X))
              have hih := ih U Pc (insert y X) (by omega) (Finset.insert_nonempty y X)
                hpair hdisj hpart
              simp only [hUne0, ↓reduceIte] at hih
              have hCc' : cost f Pc w (insert y X) ≤ Cc :=
                cost_anti f hwPc hX (Finset.subset_insert y X)
              have hCu' : cost f (U.biUnion parts) w (insert y X) ≤ Cu :=
                cost_anti f (fun p hp ↦ hw p (hpart ▸ Finset.mem_union_right _ hp)) hX
                  (Finset.subset_insert y X)
              have hcoeff1 : 0 ≤ 1 + harmonicReal t := by linarith [harmonicReal_nonneg t]
              have hcoeff2 : 0 ≤ ((U.card : ℝ) - t) / U.card := by
                refine div_nonneg ?_ hUcast_pos.le
                have : (t : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr (by omega)
                linarith
              calc pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y)
                  ≤ (cost f Pc w (insert y X) + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
                      (((U.card : ℝ) - t) / U.card) * cost f (U.biUnion parts) w (insert y X) := hih
                _ ≤ (Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
                      (((U.card : ℝ) - t) / U.card) * Cu := by gcongr
          _ = Cc * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
                (((U.card : ℝ) - t) / U.card) * Cu) := by
              rw [← Finset.sum_mul, ← cost_eq_sum]
      have hsum_i : ∀ i ∈ U,
          ∑ y ∈ parts i, (w y * pointSetDist f y X) *
              pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y) ≤
            cost f (parts i) w X *
              ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
                if U.card = 1 then 0
                else (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) *
                  (Cu - cost f (parts i) w X)) := by
        intro i hi
        have hpair' : ((U.erase i : Finset ι) : Set ι).PairwiseDisjoint parts :=
          hpair.subset (by simp)
        have hU_erase_card : (U.erase i).card = U.card - 1 := Finset.card_erase_of_mem hi
        have hbi_eq : U.biUnion parts = parts i ∪ (U.erase i).biUnion parts := by
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro ⟨j, hj, hp⟩
            by_cases hji : j = i
            · exact Or.inl (hji ▸ hp)
            · exact Or.inr ⟨j, ⟨hji, hj⟩, hp⟩
          · rintro (hp | ⟨j, ⟨_, hj⟩, hp⟩)
            · exact ⟨i, hi, hp⟩
            · exact ⟨j, hj, hp⟩
        have hdisj_i_rest : Disjoint (parts i) ((U.erase i).biUnion parts) := by
          rw [Finset.disjoint_biUnion_right]
          intro j hj
          exact hpair hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
        have hdisj_Pc_i : Disjoint Pc (parts i) :=
          hdisj.mono_right (Finset.subset_biUnion_of_mem parts hi)
        have hdisj' : Disjoint (Pc ∪ parts i) ((U.erase i).biUnion parts) := by
          rw [Finset.disjoint_union_left]
          exact ⟨hdisj.mono_right (Finset.biUnion_subset_biUnion_of_subset_left parts
            (Finset.erase_subset i U)), hdisj_i_rest⟩
        have hpart' : (Pc ∪ parts i) ∪ (U.erase i).biUnion parts = P := by
          rw [Finset.union_assoc, ← hbi_eq, hpart]
        have hCu_split : cost f ((U.erase i).biUnion parts) w X = Cu - cost f (parts i) w X := by
          have h := cost_union_disjoint f hdisj_i_rest w X
          rw [← hbi_eq] at h
          linarith
        have hopt_split : ∑ j ∈ U.erase i, cost f (parts j) w {centers j} =
            optU - cost f (parts i) w {centers i} := by
          have h := Finset.add_sum_erase U (fun j ↦ cost f (parts j) w {centers j}) hi
          linarith
        have hpoint : ∀ y ∈ parts i,
            pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y) ≤
              (Cc + cost f (parts i) w (insert y X) +
                4 * ρ ^ 2 * (optU - cost f (parts i) w {centers i})) * (1 + harmonicReal t) +
              (if U.card = 1 then 0
               else (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) *
                 (Cu - cost f (parts i) w X)) := by
          intro y _
          have hih := ih (U.erase i) (Pc ∪ parts i) (insert y X) (by omega)
            (Finset.insert_nonempty y X) hpair' hdisj' hpart'
          rw [cost_union_disjoint f hdisj_Pc_i, hopt_split] at hih
          have hCc' : cost f Pc w (insert y X) ≤ Cc :=
            cost_anti f hwPc hX (Finset.subset_insert y X)
          have hCu'_rest : cost f ((U.erase i).biUnion parts) w (insert y X) ≤
              Cu - cost f (parts i) w X := by
            rw [← hCu_split]
            refine cost_anti f (fun p hp ↦ hw p ?_) hX (Finset.subset_insert y X)
            rw [← hpart']
            exact Finset.mem_union_right _ hp
          have hcoeff1 : 0 ≤ 1 + harmonicReal t := by linarith [harmonicReal_nonneg t]
          have hterm1 : (cost f Pc w (insert y X) + cost f (parts i) w (insert y X) +
                4 * ρ ^ 2 * (optU - cost f (parts i) w {centers i})) * (1 + harmonicReal t) ≤
              (Cc + cost f (parts i) w (insert y X) +
                4 * ρ ^ 2 * (optU - cost f (parts i) w {centers i})) * (1 + harmonicReal t) := by
            gcongr
          by_cases hU1 : U.card = 1
          · have he0 : (U.erase i).card = 0 := by omega
            simp only [he0, hU1, ↓reduceIte, add_zero] at hih ⊢
            exact hih.trans hterm1
          · have he_ne0 : (U.erase i).card ≠ 0 := by omega
            have hcast_e : ((U.erase i).card : ℝ) = (U.card : ℝ) - 1 := by
              rw [hU_erase_card, Nat.cast_sub hUpos, Nat.cast_one]
            simp only [he_ne0, hU1, ↓reduceIte, hcast_e] at hih ⊢
            have hcoeff2 : 0 ≤ ((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1) := by
              refine div_nonneg ?_ (by
                have : (1 : ℝ) < (U.card : ℝ) := by exact_mod_cast (show 1 < U.card by omega)
                linarith)
              have h1 : (t : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast htU
              linarith
            exact hih.trans (add_le_add hterm1 (mul_le_mul_of_nonneg_left hCu'_rest hcoeff2))
        set remTerm := if U.card = 1 then (0 : ℝ)
          else (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) * (Cu - cost f (parts i) w X)
        calc ∑ y ∈ parts i, (w y * pointSetDist f y X) *
              pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y)
            ≤ ∑ y ∈ parts i, (w y * pointSetDist f y X) *
                ((Cc + cost f (parts i) w (insert y X) +
                  4 * ρ ^ 2 * (optU - cost f (parts i) w {centers i})) *
                  (1 + harmonicReal t) + remTerm) :=
              Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hpoint y hy)
                (mul_nonneg (hwU i hi y hy) (pointSetDist_nonneg hf.nonneg y X))
          _ = (∑ y ∈ parts i, w y * pointSetDist f y X) *
                ((Cc + 4 * ρ ^ 2 * (optU - cost f (parts i) w {centers i})) *
                  (1 + harmonicReal t) + remTerm) +
                (1 + harmonicReal t) *
                  ∑ y ∈ parts i, w y * pointSetDist f y X * cost f (parts i) w (insert y X) := by
              rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ ↦ by ring
          _ ≤ cost f (parts i) w X *
                ((Cc + 4 * ρ ^ 2 * (optU - cost f (parts i) w {centers i})) *
                  (1 + harmonicReal t) + remTerm) +
                (1 + harmonicReal t) *
                  (cost f (parts i) w X * (4 * ρ ^ 2 * cost f (parts i) w {centers i})) := by
              rw [← cost_eq_sum]
              gcongr
              · linarith [harmonicReal_nonneg t]
              · exact d2_single_cluster_bound hf (parts i) (hwU i hi) hX (centers i)
          _ = cost f (parts i) w X *
                ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) + remTerm) := by ring
      have hsum_U :
          ∑ y ∈ U.biUnion parts, (w y * pointSetDist f y X) *
              pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y) ≤
            Cu * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
              (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / U.card) * Cu) := by
        rw [Finset.sum_biUnion hpair]
        have hCu_sum : ∑ i ∈ U, cost f (parts i) w X = Cu :=
          (cost_biUnion_disjoint f hpair w X).symm
        calc ∑ i ∈ U, ∑ y ∈ parts i, (w y * pointSetDist f y X) *
              pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y)
            ≤ ∑ i ∈ U, cost f (parts i) w X *
                ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
                  if U.card = 1 then 0
                  else (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) *
                    (Cu - cost f (parts i) w X)) :=
              Finset.sum_le_sum hsum_i
          _ ≤ Cu * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
                (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / U.card) * Cu) := by
              by_cases hU1 : U.card = 1
              · have ht0 : t = 0 := by omega
                simp only [hU1, ht0, ↓reduceIte, add_zero, Nat.cast_one, zero_add, sub_self,
                  zero_div, zero_mul]
                rw [← Finset.sum_mul, hCu_sum]
              · simp only [hU1, ↓reduceIte]
                have hUgt1 : (1 : ℝ) < (U.card : ℝ) := by
                  exact_mod_cast (show 1 < U.card by omega)
                have hUm1_pos : 0 < (U.card : ℝ) - 1 := by linarith
                have hcs : Cu ^ 2 ≤ (U.card : ℝ) * ∑ i ∈ U, cost f (parts i) w X ^ 2 := by
                  rw [← hCu_sum]
                  exact sq_sum_le_card_mul_sum_sq
                have hsub_sq : ∑ i ∈ U, cost f (parts i) w X * (Cu - cost f (parts i) w X) ≤
                    (((U.card : ℝ) - 1) / U.card) * Cu ^ 2 := by
                  have hexp : ∑ i ∈ U, cost f (parts i) w X * (Cu - cost f (parts i) w X) =
                      Cu ^ 2 - ∑ i ∈ U, cost f (parts i) w X ^ 2 := by
                    have h1 : ∀ i ∈ U, cost f (parts i) w X * (Cu - cost f (parts i) w X) =
                        cost f (parts i) w X * Cu - cost f (parts i) w X ^ 2 := fun _ _ ↦ by ring
                    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul,
                      hCu_sum, sq]
                  rw [hexp]
                  have hdiv : Cu ^ 2 / U.card ≤ ∑ i ∈ U, cost f (parts i) w X ^ 2 :=
                    (div_le_iff₀' hUcast_pos).mpr hcs
                  have hident : (((U.card : ℝ) - 1) / U.card) * Cu ^ 2 =
                      Cu ^ 2 - Cu ^ 2 / U.card := by field_simp [hUcast_pos.ne']
                  rw [hident]
                  linarith
                have hfac_nn : 0 ≤ ((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1) := by
                  refine div_nonneg ?_ hUm1_pos.le
                  have h1 : (t : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast htU
                  linarith
                have hsplit_sum :
                    ∑ i ∈ U, cost f (parts i) w X *
                      ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
                        (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) *
                          (Cu - cost f (parts i) w X)) =
                    Cu * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t)) +
                      (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) *
                        ∑ i ∈ U, cost f (parts i) w X * (Cu - cost f (parts i) w X) := by
                  have hcongr : ∀ i ∈ U,
                      cost f (parts i) w X *
                        ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
                          (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) *
                            (Cu - cost f (parts i) w X)) =
                      cost f (parts i) w X * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t)) +
                        (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) *
                          (cost f (parts i) w X * (Cu - cost f (parts i) w X)) := fun _ _ ↦ by ring
                  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.sum_mul,
                    ← Finset.mul_sum, hCu_sum]
                rw [hsplit_sum]
                have hprod : (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) *
                    ((((U.card : ℝ) - 1) / U.card) * Cu ^ 2) =
                    Cu * ((((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / U.card) * Cu) := by
                  rw [Nat.cast_add_one]
                  field_simp [hUm1_pos.ne', hUcast_pos.ne']
                  ring
                calc Cu * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t)) +
                      (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) *
                        ∑ i ∈ U, cost f (parts i) w X * (Cu - cost f (parts i) w X)
                    ≤ Cu * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t)) +
                        (((U.card : ℝ) - 1 - t) / ((U.card : ℝ) - 1)) *
                          ((((U.card : ℝ) - 1) / U.card) * Cu ^ 2) := by gcongr
                  _ = Cu * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
                        (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / U.card) * Cu) := by
                      rw [hprod]; ring
      rw [hstep_exp, div_le_iff₀ hCPpos]
      have hsum_split :
          ∑ y ∈ P, (w y * pointSetDist f y X) *
            pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y) =
          (∑ y ∈ Pc, (w y * pointSetDist f y X) *
            pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y)) +
          (∑ y ∈ U.biUnion parts, (w y * pointSetDist f y X) *
            pmfExpect (clusteringPP P hP w f (insert y X) t) (fun Y ↦ cost f P w Y)) := by
        rw [← Finset.sum_union hdisj, hpart]
      rw [hsum_split]
      have htot := add_le_add hsum_Pc hsum_U
      have hCcCu : Cc * Cu ≤ Cc * cost f P w X := by
        rw [hCP]; nlinarith
      have hinv_le : (1 : ℝ) / U.card ≤ 1 / ((t : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast htU
      have hcross : (1 / (U.card : ℝ)) * (Cc * Cu) ≤
          (1 / ((t : ℝ) + 1)) * (Cc + 4 * ρ ^ 2 * optU) * cost f P w X := by
        calc (1 / (U.card : ℝ)) * (Cc * Cu)
            ≤ (1 / ((t : ℝ) + 1)) * (Cc * Cu) :=
              mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hCc0 hCu0)
          _ ≤ (1 / ((t : ℝ) + 1)) * (Cc * cost f P w X) :=
              mul_le_mul_of_nonneg_left hCcCu (by positivity)
          _ ≤ (1 / ((t : ℝ) + 1)) * ((Cc + 4 * ρ ^ 2 * optU) * cost f P w X) := by
              have h4 : 0 ≤ 4 * ρ ^ 2 * optU := mul_nonneg (by positivity) hoptU_nn
              have : Cc * cost f P w X ≤ (Cc + 4 * ρ ^ 2 * optU) * cost f P w X :=
                mul_le_mul_of_nonneg_right (by linarith) hCPpos.le
              exact mul_le_mul_of_nonneg_left this (by positivity)
          _ = (1 / ((t : ℝ) + 1)) * (Cc + 4 * ρ ^ 2 * optU) * cost f P w X := by ring
      have hrhs_eq :
          Cc * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
              (((U.card : ℝ) - t) / U.card) * Cu) +
            Cu * ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
              (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / U.card) * Cu) =
          ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
              (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / U.card) * Cu) * cost f P w X +
            (1 / (U.card : ℝ)) * (Cc * Cu) := by
        rw [hCP, Nat.cast_add_one]
        field_simp [hUcast_pos.ne']
        ring
      have hfinal :
          ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal t) +
              (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / U.card) * Cu) * cost f P w X +
            (1 / ((t : ℝ) + 1)) * (Cc + 4 * ρ ^ 2 * optU) * cost f P w X =
          ((Cc + 4 * ρ ^ 2 * optU) * (1 + harmonicReal (t + 1)) +
              (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / U.card) * Cu) * cost f P w X := by
        rw [harmonicReal_succ]
        ring
      linarith

/-- Generalized expectation bound for `Clustering++(P, w, ∅, k, f)` against any nonempty ambient
center set `C*` with `|C*| ≤ k` (`k ≥ 2`) under any `ρ`-distance `f`. -/
theorem clusteringPP_expected_cost_le_of_centers {α : Type*} [DecidableEq α]
    {ρ : ℝ} {f : α → α → ℝ} (hf : IsRhoDistance ρ f)
    (P : Finset α) (hP : P.Nonempty) {w : α → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k : ℕ} (hk : 2 ≤ k) {Cstar : Finset α} (hCne : Cstar.Nonempty) (hCcard : Cstar.card ≤ k) :
    pmfExpect (clusteringPP P hP w f ∅ k) (fun Y ↦ cost f P w Y) ≤
      8 * ρ ^ 2 * (1 + Real.log k) * cost f P w Cstar := by
  by_cases hzero : ∀ p ∈ P, ∀ q ∈ P ∪ Cstar, f p q = 0
  · have hExp0 : pmfExpect (clusteringPP P hP w f ∅ k) (fun Y ↦ cost f P w Y) = 0 := by
      rw [pmfExpect_eq_sum _ _ (clusteringPPSupport P ∅)
        (clusteringPP_apply_eq_zero_of_not_mem P hP w f ∅ k)]
      refine Finset.sum_eq_zero fun Y _ ↦ ?_
      by_cases h0 : clusteringPP P hP w f ∅ k Y = 0
      · simp [h0]
      · obtain ⟨-, hYsub, -, hYne⟩ :=
          clusteringPP_support_props P hP w f k ∅ Y (Function.mem_support.mpr h0)
        have hYne' : Y.Nonempty := hYne (by omega)
        have hcost0 : cost f P w Y = 0 := by
          rw [cost_eq_sum]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          obtain ⟨y, hyY, hfy⟩ := exists_mem_pointSetDist_eq f p hYne'
          have hyP : y ∈ P := by simpa using hYsub hyY
          rw [← hfy, hzero p hp y (Finset.mem_union_left Cstar hyP), mul_zero]
        simp [hcost0]
    rw [hExp0]
    have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (cost_nonneg hf.nonneg hw Cstar)
  · have h2rho : 2 * ρ ≤ 4 * ρ ^ 2 := by
      push Not at hzero
      obtain ⟨p, _, q, _, hfpq⟩ := hzero
      have hpos : 0 < f p q := lt_of_le_of_ne (hf.nonneg p q) (Ne.symm hfpq)
      by_cases hpp : f p p = 0
      · have htri := hf.triangle p p q
        rw [hpp, zero_add] at htri
        have h1 : 1 ≤ ρ := by nlinarith
        nlinarith
      · have hpp_pos : 0 < f p p := lt_of_le_of_ne (hf.nonneg p p) (Ne.symm hpp)
        have htri := hf.triangle p p p
        have hhalf : 1 / 2 ≤ ρ := by nlinarith
        nlinarith
    set W := ∑ p ∈ P, w p
    by_cases hW0 : W = 0
    · have hw0 : ∀ p ∈ P, w p = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0
      have hExp0 : pmfExpect (clusteringPP P hP w f ∅ k) (fun Y ↦ cost f P w Y) = 0 := by
        rw [pmfExpect_eq_sum _ _ (clusteringPPSupport P ∅)
          (clusteringPP_apply_eq_zero_of_not_mem P hP w f ∅ k)]
        refine Finset.sum_eq_zero fun Y _ ↦ ?_
        have hc0 : cost f P w Y = 0 := by
          rw [cost_eq_sum]
          exact Finset.sum_eq_zero fun p hp ↦ by simp [hw0 p hp]
        simp [hc0]
      rw [hExp0]
      have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (cost_nonneg hf.nonneg hw Cstar)
    · have hWpos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg hw) (Ne.symm hW0)
      set m := Cstar.card
      have hm1 : 1 ≤ m := Finset.card_pos.mpr hCne
      have hk_split : k = m + (k - m) := (Nat.add_sub_of_le hCcard).symm
      have hdrop : pmfExpect (clusteringPP P hP w f ∅ k) (fun Y ↦ cost f P w Y) ≤
          pmfExpect (clusteringPP P hP w f ∅ m) (fun Y ↦ cost f P w Y) := by
        rw [hk_split, clusteringPP_add]
        have hTsupp : ∀ Z ∈ clusteringPPSupport P ∅, ∀ Y,
            Y ∉ clusteringPPSupport P ∅ → clusteringPP P hP w f Z (k - m) Y = 0 := by
          intro Z hZ Y hY
          rw [clusteringPPSupport, Finset.mem_image] at hZ
          obtain ⟨A, hAP, rfl⟩ := hZ
          rw [Finset.empty_union]
          by_contra hne
          obtain ⟨-, h2, -, -⟩ := clusteringPP_support_props P hP w f (k - m) A Y
            (Function.mem_support.mpr hne)
          apply hY
          rw [clusteringPPSupport, Finset.mem_image]
          refine ⟨Y, Finset.mem_powerset.mpr ?_, Finset.empty_union Y⟩
          intro z hz
          rcases Finset.mem_union.mp (h2 hz) with hzA | hzP
          · exact Finset.mem_powerset.mp hAP hzA
          · exact hzP
        rw [pmfExpect_bind_of_finSupport _ _ _ (clusteringPPSupport P ∅)
          (clusteringPP_apply_eq_zero_of_not_mem P hP w f ∅ m)
          (clusteringPPSupport P ∅) hTsupp]
        rw [pmfExpect_eq_sum _ _ (clusteringPPSupport P ∅)
          (clusteringPP_apply_eq_zero_of_not_mem P hP w f ∅ m),
          pmfExpect_eq_sum _ _ (clusteringPPSupport P ∅)
          (clusteringPP_apply_eq_zero_of_not_mem P hP w f ∅ m)]
        refine Finset.sum_le_sum fun Z _ ↦ ?_
        by_cases h0 : clusteringPP P hP w f ∅ m Z = 0
        · simp [h0]
        · have hZne : Z.Nonempty :=
            (clusteringPP_support_props P hP w f m ∅ Z (Function.mem_support.mpr h0)).2.2.2 hm1
          exact mul_le_mul_of_nonneg_left
            (clusteringPP_expected_cost_anti P hP hw f hZne (k - m)) ENNReal.toReal_nonneg
      obtain ⟨parts, hpair, hbi, hassign⟩ := exists_voronoi_partition f P hCne
      have hopt_eq : ∑ c ∈ Cstar, cost f (parts c) w {c} = cost f P w Cstar := by
        rw [← hbi, cost_biUnion_disjoint f hpair]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [cost_eq_sum, cost_eq_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [pointSetDist_singleton, hassign c hc p hp]
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      have hfirst_exp :
          pmfExpect (clusteringPP P hP w f ∅ m) (fun Y ↦ cost f P w Y) =
            (∑ y ∈ P, w y *
              pmfExpect (clusteringPP P hP w f {y} (m - 1)) (fun Y ↦ cost f P w Y)) / W := by
        conv_lhs => rw [hm_eq, clusteringPP]
        have hSstep : ∀ Z, Z ∉ P.image (fun y ↦ ({y} : Finset α)) →
            clusteringPPStep P hP w f ∅ Z = 0 := by
          intro Z hZ
          by_contra hne
          obtain ⟨y, hyP, rfl⟩ := clusteringPPStep_support_subset P hP w f ∅
            (Function.mem_support.mpr hne)
          exact hZ (Finset.mem_image_of_mem _ hyP)
        have hTsupp : ∀ Z ∈ P.image (fun y ↦ ({y} : Finset α)), ∀ Y,
            Y ∉ clusteringPPSupport P ∅ → clusteringPP P hP w f Z (m - 1) Y = 0 := by
          intro Z hZ Y hY
          obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hZ
          by_contra hne
          obtain ⟨-, h2, -, -⟩ := clusteringPP_support_props P hP w f (m - 1) {y} Y
            (Function.mem_support.mpr hne)
          apply hY
          rw [clusteringPPSupport, Finset.mem_image]
          refine ⟨Y, Finset.mem_powerset.mpr ?_, Finset.empty_union Y⟩
          intro z hz
          rcases Finset.mem_union.mp (h2 hz) with hz1 | hz2
          · rw [Finset.mem_singleton.mp hz1]; exact hyP
          · exact hz2
        rw [pmfExpect_bind_of_finSupport _ _ _ (P.image fun y ↦ {y}) hSstep
          (clusteringPPSupport P ∅) hTsupp]
        rw [clusteringPPStep, pmfExpect_map_of_finSupport _ _ _ P (fun p hp ↦ by
          by_contra hne
          exact hp (weightedSamplePMF_support_subset P hP _ (Function.mem_support.mpr hne)))]
        have hμeq : (fun p ↦ w p * pointSetDist f p ∅) = w := by
          ext p; simp [pointSetDist_empty]
        rw [hμeq, pmfExpect_weightedSamplePMF P hP hw hWpos]
        simp only [Finset.insert_empty]
        rfl
      have hcluster_bound : ∀ c ∈ Cstar,
          ∑ y ∈ parts c, w y *
              pmfExpect (clusteringPP P hP w f {y} (m - 1)) (fun Y ↦ cost f P w Y) ≤
            (∑ p ∈ parts c, w p) * (4 * ρ ^ 2 * cost f P w Cstar * (1 + harmonicReal (m - 1))) := by
        intro c hc
        have hcard_e : (Cstar.erase c).card = m - 1 := Finset.card_erase_of_mem hc
        have hpair' : ((Cstar.erase c : Finset α) : Set α).PairwiseDisjoint parts :=
          hpair.subset (by simp)
        have hdisj' : Disjoint (parts c) ((Cstar.erase c).biUnion parts) := by
          rw [Finset.disjoint_biUnion_right]
          intro c' hc'
          exact hpair hc (Finset.mem_of_mem_erase hc') (Finset.ne_of_mem_erase hc').symm
        have hpart' : parts c ∪ (Cstar.erase c).biUnion parts = P := by
          rw [← hbi]
          ext p
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
          constructor
          · rintro (hp | ⟨c', ⟨_, hc'⟩, hp⟩)
            · exact ⟨c, hc, hp⟩
            · exact ⟨c', hc', hp⟩
          · rintro ⟨c', hc', hp⟩
            by_cases hcc' : c' = c
            · exact Or.inl (hcc' ▸ hp)
            · exact Or.inr ⟨c', ⟨hcc', hc'⟩, hp⟩
        have hopt_rest : ∑ c' ∈ Cstar.erase c, cost f (parts c') w {c'} =
            cost f P w Cstar - cost f (parts c) w {c} := by
          have h := Finset.add_sum_erase Cstar (fun c' ↦ cost f (parts c') w {c'}) hc
          linarith
        have hw_c : ∀ p ∈ parts c, 0 ≤ w p := fun p hp ↦
          hw p (hpart' ▸ Finset.mem_union_left _ hp)
        have hpt : ∀ y ∈ parts c,
            pmfExpect (clusteringPP P hP w f {y} (m - 1)) (fun Y ↦ cost f P w Y) ≤
              (cost f (parts c) w {y} +
                4 * ρ ^ 2 * (cost f P w Cstar - cost f (parts c) w {c})) *
                (1 + harmonicReal (m - 1)) := by
          intro y _
          have hih := clusteringPP_potential_induction hf P hP hw parts id (m - 1)
            (Cstar.erase c) (parts c) {y} hcard_e.symm.le (Finset.singleton_nonempty y)
            hpair' hdisj' hpart'
          have hrem0 : (if (Cstar.erase c).card = 0 then (0 : ℝ)
              else ((((Cstar.erase c).card : ℝ) - ((m - 1 : ℕ) : ℝ)) / (Cstar.erase c).card) *
                cost f ((Cstar.erase c).biUnion parts) w {y}) = 0 := by
            split_ifs with h0
            · rfl
            · rw [hcard_e, sub_self, zero_div, zero_mul]
          rw [hrem0, add_zero] at hih
          simpa [id, hopt_rest] using hih
        have hHnn : 0 ≤ 1 + harmonicReal (m - 1) := by linarith [harmonicReal_nonneg (m - 1)]
        calc ∑ y ∈ parts c, w y *
              pmfExpect (clusteringPP P hP w f {y} (m - 1)) (fun Y ↦ cost f P w Y)
            ≤ ∑ y ∈ parts c, w y *
                ((cost f (parts c) w {y} +
                  4 * ρ ^ 2 * (cost f P w Cstar - cost f (parts c) w {c})) *
                  (1 + harmonicReal (m - 1))) :=
              Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hpt y hy) (hw_c y hy)
          _ = (1 + harmonicReal (m - 1)) * (∑ y ∈ parts c, w y * cost f (parts c) w {y}) +
                (∑ p ∈ parts c, w p) * (4 * ρ ^ 2 * (cost f P w Cstar - cost f (parts c) w {c}) *
                  (1 + harmonicReal (m - 1))) := by
              rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ ↦ by ring
          _ ≤ (1 + harmonicReal (m - 1)) *
                ((∑ p ∈ parts c, w p) * (2 * ρ * cost f (parts c) w {c})) +
                (∑ p ∈ parts c, w p) * (4 * ρ ^ 2 * (cost f P w Cstar - cost f (parts c) w {c}) *
                  (1 + harmonicReal (m - 1))) := by
              gcongr
              exact uniform_single_cluster_bound hf (parts c) hw_c c
          _ ≤ (1 + harmonicReal (m - 1)) *
                ((∑ p ∈ parts c, w p) * (4 * ρ ^ 2 * cost f (parts c) w {c})) +
                (∑ p ∈ parts c, w p) * (4 * ρ ^ 2 * (cost f P w Cstar - cost f (parts c) w {c}) *
                  (1 + harmonicReal (m - 1))) := by
              have hsum_nn : 0 ≤ ∑ p ∈ parts c, w p := Finset.sum_nonneg hw_c
              have hc_nn : 0 ≤ cost f (parts c) w {c} := cost_nonneg hf.nonneg hw_c {c}
              gcongr
          _ = (∑ p ∈ parts c, w p) *
                (4 * ρ ^ 2 * cost f P w Cstar * (1 + harmonicReal (m - 1))) := by ring
      have htotal_m : pmfExpect (clusteringPP P hP w f ∅ m) (fun Y ↦ cost f P w Y) ≤
          4 * ρ ^ 2 * (1 + harmonicReal (m - 1)) * cost f P w Cstar := by
        rw [hfirst_exp, div_le_iff₀ hWpos]
        have hsum_bi : ∑ y ∈ P, w y *
              pmfExpect (clusteringPP P hP w f {y} (m - 1)) (fun Y ↦ cost f P w Y) =
            ∑ c ∈ Cstar, ∑ y ∈ parts c, w y *
              pmfExpect (clusteringPP P hP w f {y} (m - 1)) (fun Y ↦ cost f P w Y) := by
          rw [← Finset.sum_biUnion hpair, hbi]
        rw [hsum_bi]
        calc ∑ c ∈ Cstar, ∑ y ∈ parts c, w y *
              pmfExpect (clusteringPP P hP w f {y} (m - 1)) (fun Y ↦ cost f P w Y)
            ≤ ∑ c ∈ Cstar, (∑ p ∈ parts c, w p) *
                (4 * ρ ^ 2 * cost f P w Cstar * (1 + harmonicReal (m - 1))) :=
              Finset.sum_le_sum hcluster_bound
          _ = (∑ c ∈ Cstar, ∑ p ∈ parts c, w p) *
                (4 * ρ ^ 2 * cost f P w Cstar * (1 + harmonicReal (m - 1))) :=
              (Finset.sum_mul _ _ _).symm
          _ = 4 * ρ ^ 2 * (1 + harmonicReal (m - 1)) * cost f P w Cstar * W := by
              have hWsum : ∑ c ∈ Cstar, ∑ p ∈ parts c, w p = W := by
                rw [← Finset.sum_biUnion hpair, hbi]
              rw [hWsum]; ring
      have hHmono : 1 + harmonicReal (m - 1) ≤ 1 + harmonicReal (k - 1) := by
        have := harmonicReal_mono (Nat.sub_le_sub_right hCcard 1)
        linarith
      have hHlog := one_add_harmonicReal_pred_le hk
      calc pmfExpect (clusteringPP P hP w f ∅ k) (fun Y ↦ cost f P w Y)
          ≤ pmfExpect (clusteringPP P hP w f ∅ m) (fun Y ↦ cost f P w Y) := hdrop
        _ ≤ 4 * ρ ^ 2 * (1 + harmonicReal (m - 1)) * cost f P w Cstar := htotal_m
        _ ≤ 4 * ρ ^ 2 * (2 * (1 + Real.log k)) * cost f P w Cstar := by
            have h1 : 1 + harmonicReal (m - 1) ≤ 2 * (1 + Real.log k) := hHmono.trans hHlog
            have h4 : 0 ≤ 4 * ρ ^ 2 := by positivity
            have hc : 0 ≤ cost f P w Cstar := cost_nonneg hf.nonneg hw Cstar
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h4) hc
        _ = 8 * ρ ^ 2 * (1 + Real.log k) * cost f P w Cstar := by ring

/-- Expectation bound for `Clustering++` against the ambient optimum `optAmbient f P w k`. -/
theorem clusteringPP_expected_cost_le_optAmbient {α : Type*} [DecidableEq α]
    {ρ : ℝ} {f : α → α → ℝ} (hf : IsRhoDistance ρ f)
    (P : Finset α) (hP : P.Nonempty) {w : α → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k : ℕ} (hk : 2 ≤ k) :
    pmfExpect (clusteringPP P hP w f ∅ k) (fun Y ↦ cost f P w Y) ≤
      8 * ρ ^ 2 * (1 + Real.log k) * optAmbient f P w k := by
  have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hfac_pos : 0 < 8 * ρ ^ 2 * (1 + Real.log k) := by
    have hρ := hf.rho_pos
    positivity
  rw [← div_le_iff₀' hfac_pos]
  have ⟨p0, _⟩ := hP
  refine le_optAmbient ⟨{p0}, Finset.singleton_nonempty p0, by simp; omega⟩
    fun Cstar hCne hCcard ↦ ?_
  exact (div_le_iff₀' hfac_pos).mpr
    (clusteringPP_expected_cost_le_of_centers hf P hP hw hk hCne hCcard)

/-- **Theorem `\ref{mainthe}`** (`main.tex:612-618`, Theorem 7 of `[statman2020k]`):
for any `ρ`-distance `f`, nonnegative weights `w`, `δ ∈ (0, 1]`, and `2 ≤ k ≤ |P|`, the output
`Y` of `Clustering++(P, w, ∅, k, f)` satisfies with probability at least `1 - δ`:
`cost(P, w, Y) ≤ (8 ρ² / δ²) (1 + ln k) opt(P, w, k)`. -/
theorem theorem_mainthe {α : Type*} [DecidableEq α]
    {ρ : ℝ} {f : α → α → ℝ} (hf : IsRhoDistance ρ f)
    (P : Finset α) (hP : P.Nonempty) {w : α → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k : ℕ} (hk : 2 ≤ k) (hkP : k ≤ P.card) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ ((clusteringPP P hP w f ∅ k).toOuterMeasure
      { Y | cost f P w Y ≤ (8 * ρ ^ 2 / δ ^ 2) * (1 + Real.log k) * opt f P w k }).toReal := by
  have hopt_le : optAmbient f P w k ≤ opt f P w k :=
    optAmbient_le_opt hf.nonneg hw (by omega) hkP
  have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hfac_nn : 0 ≤ 8 * ρ ^ 2 * (1 + Real.log k) := mul_nonneg (by positivity) (by linarith)
  have hExp : pmfExpect (clusteringPP P hP w f ∅ k) (fun Y ↦ cost f P w Y) ≤
      8 * ρ ^ 2 * (1 + Real.log k) * opt f P w k :=
    (clusteringPP_expected_cost_le_optAmbient hf P hP hw hk).trans
      (mul_le_mul_of_nonneg_left hopt_le hfac_nn)
  have hopt_nn : 0 ≤ opt f P w k := by
    obtain ⟨X, hXP, hXcard⟩ := Finset.exists_subset_card_eq hkP
    exact le_opt ⟨X, hXP, hXcard⟩ fun Y _ _ ↦ cost_nonneg hf.nonneg hw Y
  have hB : 0 ≤ 8 * ρ ^ 2 * (1 + Real.log k) * opt f P w k := mul_nonneg hfac_nn hopt_nn
  have hmarkov := pmf_prob_le_of_expect_le (clusteringPP P hP w f ∅ k) (clusteringPPSupport P ∅)
    (clusteringPP_apply_eq_zero_of_not_mem P hP w f ∅ k)
    (fun Y _ ↦ cost_nonneg hf.nonneg hw Y) hB hδ0 hExp
  refine hmarkov.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
  intro Y hY
  have hδ_inv : 1 / δ ≤ 1 / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
    nlinarith
  have hle : 8 * ρ ^ 2 * (1 + Real.log k) * opt f P w k / δ ≤
      (8 * ρ ^ 2 / δ ^ 2) * (1 + Real.log k) * opt f P w k := by
    have heq1 : 8 * ρ ^ 2 * (1 + Real.log k) * opt f P w k / δ =
        (8 * ρ ^ 2 * (1 + Real.log k) * opt f P w k) * (1 / δ) := by ring
    have heq2 : (8 * ρ ^ 2 / δ ^ 2) * (1 + Real.log k) * opt f P w k =
        (8 * ρ ^ 2 * (1 + Real.log k) * opt f P w k) * (1 / δ ^ 2) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hδ_inv hB
  exact hY.trans hle

end Papers.arxiv_2011_13476
