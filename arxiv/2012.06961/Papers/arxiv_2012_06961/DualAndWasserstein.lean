module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2012_06961.DeterministicBound
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Dual Problem, Measurable Lagrangian Maximizer, Wasserstein Distance, and Lemma `wasserlemma`

Formalizes the pointwise dual function `h`, integrated dual functions `L_Q`, `L`, `L_t`,
measurable Lagrangian maximizer selection, dual box attainment, weak duality, Wasserstein-1
deviation and non-stationarity budgets (WBDB / WBNB), ambiguity sets `\Xi_P` / `\Xi_U`,
Lemma `wasserlemma` (`\eqref{02}`), and the Wasserstein vs. total variation inequality for
`arXiv:2012.06961`.

## Main declarations

* Dual functions and measurable selection: `dualH`, `exists_dualH_argmax`,
  `exists_measurable_lagrangianArgmax`, `dualH_lipschitz_theta`, `dualH_clamp_eq`,
  `dualLQ`, `dualL`, `dualLt`, `exists_dualL_minimizer_in_box`.
* Weak duality: `offlineOptVal_le_dualL_pointwise`, `pubVal_le_dualL`,
  `expected_offlineOptVal_le_dualL`.
* Wasserstein distance, budgets, and stability: `wDist`, `wbdb`, `uniformMixture`, `wbnb`,
  `ambiguitySetPrior`, `ambiguitySetUninf`, `abs_dualLQ_sub_le_wDist`,
  `sup_abs_dualLQ_sub_le_wDist`, `wDist_le_half_diam_mul_tvDist`, and `wDist_le_tvDist`.

## Source correspondence

Formalizes Section 3.1 (dual functions `h`, `L`, `L_t`), Sections 4.1 and 4.3
(`\eqref{wasserstein}`, WBDB, `\Xi_P(W_T)`, `L_Q`, Lemma `\ref{wasserlemma}` / `\eqref{02}`),
Section 5.1 (uniform mixture, WBNB, `\Xi_U(W_T)`), and Section 6.3 (Wasserstein versus total
variation comparison) of `arXiv:2012.06961`.

## Formalization Notes

Dual clamping (`dualH_clamp_eq`) and boundedness of a dual minimizer in `[0, q]^m`
(`exists_dualL_minimizer_in_box`) require `ZeroActionNonneg f` (`f(0; θ) ≥ 0`), omitted from
Assumption 1 in `arXiv:2012.06961`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Pointwise Dual Function `h(p; θ)` and Measurable Lagrangian Maximizer -/

/-- Pointwise Lagrangian dual function `h(p; θ) = sup_{x ∈ X} (f(x; θ) - ∑ i, p i * g_i(x; θ))`. -/
noncomputable def dualH {k m : ℕ} {Θ : Type*} (X : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Θ → ℝ) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    (p : Fin m → ℝ) (θ : Θ) : ℝ :=
  sSup ((fun x ↦ f x θ - ∑ i : Fin m, p i * g x θ i) '' X)

lemma dualH_def {k m : ℕ} {Θ : Type*} (X : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Θ → ℝ) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    (p : Fin m → ℝ) (θ : Θ) :
    dualH X f g p θ = sSup ((fun x ↦ f x θ - ∑ i : Fin m, p i * g x θ i) '' X) := by rfl

section DualHProps

variable {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}

private lemma abs_lagrangian_le (h : AssumptionOne X f g q) {x : Fin k → ℝ} (hx : x ∈ X)
    (p : Fin m → ℝ) (θ : Θ) :
    |f x θ - ∑ i : Fin m, p i * g x θ i| ≤ 1 + ∑ i : Fin m, |p i| := by
  calc |f x θ - ∑ i : Fin m, p i * g x θ i|
      ≤ |f x θ| + |∑ i : Fin m, p i * g x θ i| := abs_sub _ _
    _ ≤ 1 + ∑ i : Fin m, |p i * g x θ i| :=
        add_le_add (h.abs_f_le_one x hx θ) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ 1 + ∑ i : Fin m, |p i| :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (h.g_nonneg x hx θ i)]
          exact mul_le_of_le_one_right (abs_nonneg _) (h.g_le_one x hx θ i))

private lemma bddAbove_lagrangian (h : AssumptionOne X f g q) (p : Fin m → ℝ) (θ : Θ) :
    BddAbove ((fun x ↦ f x θ - ∑ i : Fin m, p i * g x θ i) '' X) :=
  ⟨1 + ∑ i : Fin m, |p i|, by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (abs_lagrangian_le h hx p θ)⟩

/-- For every `x ∈ X`, `f(x; θ) - pᵀ g(x; θ) ≤ h(p; θ)`. -/
theorem le_dualH (h : AssumptionOne X f g q) {x : Fin k → ℝ} (hx : x ∈ X)
    (p : Fin m → ℝ) (θ : Θ) :
    f x θ - ∑ i : Fin m, p i * g x θ i ≤ dualH X f g p θ :=
  le_csSup (bddAbove_lagrangian h p θ) ⟨x, hx, rfl⟩

/-- Upper bound on `dualH` from a uniform upper bound on `X`. -/
theorem dualH_le (h : AssumptionOne X f g q) (p : Fin m → ℝ) (θ : Θ) {M : ℝ}
    (hM : ∀ x ∈ X, f x θ - ∑ i : Fin m, p i * g x θ i ≤ M) :
    dualH X f g p θ ≤ M :=
  csSup_le (h.nonempty_X.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Attainment of the pointwise Lagrangian maximum `h(p; θ)` on compact `X`. -/
theorem exists_dualH_argmax (h : AssumptionOne X f g q) (p : Fin m → ℝ) (θ : Θ) :
    ∃ x ∈ X, f x θ - ∑ i : Fin m, p i * g x θ i = dualH X f g p θ := by
  have hcont : ContinuousOn (fun x ↦ f x θ - ∑ i : Fin m, p i * g x θ i) X :=
    (h.cont_f θ).sub (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (h.cont_g θ i))
  obtain ⟨x, hx, hmax⟩ := h.compact_X.exists_isMaxOn h.nonempty_X hcont
  refine ⟨x, hx, ?_⟩
  exact (show IsGreatest ((fun x' ↦ f x' θ - ∑ i : Fin m, p i * g x' θ i) '' X)
      (f x θ - ∑ i : Fin m, p i * g x θ i) from
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hmax hx'⟩).csSup_eq.symm

/-- Bound on `|h(p; θ)|` by `1 + ∑ i, |p i|`. -/
theorem abs_dualH_le (h : AssumptionOne X f g q) (p : Fin m → ℝ) (θ : Θ) :
    |dualH X f g p θ| ≤ 1 + ∑ i : Fin m, |p i| := by
  obtain ⟨x, hx, heq⟩ := exists_dualH_argmax h p θ
  rw [← heq]
  exact abs_lagrangian_le h hx p θ

/-- Under `ZeroActionNonneg f`, `0 ≤ h(p; θ)`. -/
theorem dualH_nonneg (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (p : Fin m → ℝ) (θ : Θ) : 0 ≤ dualH X f g p θ := by
  calc (0 : ℝ) ≤ f 0 θ := (zeroActionNonneg_iff.mp hf0) θ
    _ = f 0 θ - ∑ i : Fin m, p i * g 0 θ i := by simp [h.g_zero]
    _ ≤ dualH X f g p θ := le_dualH h h.zero_mem_X p θ

/-- `dualH` is `ℓ¹`-Lipschitz in the dual multiplier `p`. -/
theorem abs_dualH_sub_p_le (h : AssumptionOne X f g q) (p₁ p₂ : Fin m → ℝ) (θ : Θ) :
    |dualH X f g p₁ θ - dualH X f g p₂ θ| ≤ ∑ i : Fin m, |p₁ i - p₂ i| := by
  have hone (a b : Fin m → ℝ) :
      dualH X f g a θ - dualH X f g b θ ≤ ∑ i : Fin m, |a i - b i| := by
    obtain ⟨x, hx, heq⟩ := exists_dualH_argmax h a θ
    have hlb := le_dualH h hx b θ
    rw [← heq]
    have hdiff : (f x θ - ∑ i, a i * g x θ i) - (f x θ - ∑ i, b i * g x θ i) =
        ∑ i, (b i - a i) * g x θ i := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    calc (f x θ - ∑ i, a i * g x θ i) - dualH X f g b θ
        ≤ (f x θ - ∑ i, a i * g x θ i) - (f x θ - ∑ i, b i * g x θ i) := sub_le_sub_left hlb _
      _ = ∑ i, (b i - a i) * g x θ i := hdiff
      _ ≤ ∑ i, |a i - b i| := Finset.sum_le_sum fun i _ ↦ by
          have hg0 := h.g_nonneg x hx θ i
          have hg1 := h.g_le_one x hx θ i
          calc (b i - a i) * g x θ i ≤ |b i - a i| * g x θ i :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hg0
            _ = |a i - b i| * g x θ i := by rw [abs_sub_comm]
            _ ≤ |a i - b i| := mul_le_of_le_one_right (abs_nonneg _) hg1
  exact abs_sub_le_iff.mpr ⟨hone p₁ p₂, by
    simpa only [abs_sub_comm] using hone p₂ p₁⟩

/-- `dualH` is Lipschitz in `θ` with constant `1 + ∑ i, |p i|`. -/
theorem dualH_lipschitz_theta (h : AssumptionOne X f g q) (p : Fin m → ℝ) (θ₁ θ₂ : Θ) :
    |dualH X f g p θ₁ - dualH X f g p θ₂| ≤ (1 + ∑ i : Fin m, |p i|) * dist θ₁ θ₂ := by
  have hone (a b : Θ) :
      dualH X f g p a - dualH X f g p b ≤ (1 + ∑ i : Fin m, |p i|) * dist a b := by
    obtain ⟨x, hx, heq⟩ := exists_dualH_argmax h p a
    have hlb := le_dualH h hx p b
    rw [← heq]
    have hdiff : (f x a - ∑ i, p i * g x a i) - (f x b - ∑ i, p i * g x b i) =
        (f x a - f x b) + ∑ i, p i * (g x b i - g x a i) := by
      have : ∑ i, p i * (g x b i - g x a i) = (∑ i, p i * g x b i) - ∑ i, p i * g x a i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    calc (f x a - ∑ i, p i * g x a i) - dualH X f g p b
        ≤ (f x a - ∑ i, p i * g x a i) - (f x b - ∑ i, p i * g x b i) := sub_le_sub_left hlb _
      _ = (f x a - f x b) + ∑ i, p i * (g x b i - g x a i) := hdiff
      _ ≤ |f x a - f x b| + ∑ i, |p i| * |g x b i - g x a i| :=
          add_le_add (le_abs_self _) (Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans (by rw [abs_mul]))
      _ ≤ dist a b + ∑ i, |p i| * dist a b := by
          gcongr with i _
          · exact h.abs_f_sub_le_dist hx a b
          · rw [abs_sub_comm]; exact h.abs_g_sub_le_dist hx a b i
      _ = (1 + ∑ i, |p i|) * dist a b := by rw [← Finset.sum_mul]; ring
  exact abs_sub_le_iff.mpr ⟨hone θ₁ θ₂, by rw [dist_comm]; exact hone θ₂ θ₁⟩

/-- `p ↦ dualH X f g p θ` is convex on `ℝ^m`. -/
theorem dualH_convex_p (h : AssumptionOne X f g q) (θ : Θ) :
    ConvexOn ℝ Set.univ (fun p ↦ dualH X f g p θ) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  refine dualH_le h (a • p₁ + b • p₂) θ fun x hx ↦ ?_
  have hlin : f x θ - ∑ i, (a * p₁ i + b * p₂ i) * g x θ i =
      a * (f x θ - ∑ i, p₁ i * g x θ i) + b * (f x θ - ∑ i, p₂ i * g x θ i) := by
    have h1 : f x θ = a * f x θ + b * f x θ := by
      rw [← add_mul, hab, one_mul]
    have h2 : ∑ i, (a * p₁ i + b * p₂ i) * g x θ i =
        a * (∑ i, p₁ i * g x θ i) + b * (∑ i, p₂ i * g x θ i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  change f x θ - ∑ i, (a * p₁ i + b * p₂ i) * g x θ i ≤ a * dualH X f g p₁ θ + b * dualH X f g p₂ θ
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_dualH h hx p₁ θ) ha)
    (mul_le_mul_of_nonneg_left (le_dualH h hx p₂ θ) hb)

/-- `dualH` is antitone in `p` (since `g ≥ 0`). -/
theorem dualH_antitone_p (h : AssumptionOne X f g q) {p₁ p₂ : Fin m → ℝ}
    (hle : ∀ i, p₁ i ≤ p₂ i) (θ : Θ) :
    dualH X f g p₂ θ ≤ dualH X f g p₁ θ :=
  dualH_le h p₂ θ fun x hx ↦ by
    have hsum : ∑ i, p₁ i * g x θ i ≤ ∑ i, p₂ i * g x θ i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle i) (h.g_nonneg x hx θ i)
    linarith [le_dualH h hx p₁ θ]

/-- Increasing coordinate `i` of `p` by `s ≥ 0` decreases `dualH` by at most `s`. -/
theorem dualH_sub_le_update_add (h : AssumptionOne X f g q) (p : Fin m → ℝ) (θ : Θ)
    (i : Fin m) {s : ℝ} (hs : 0 ≤ s) :
    dualH X f g p θ - s ≤ dualH X f g (Function.update p i (p i + s)) θ := by
  classical
  have hlip := abs_dualH_sub_p_le h p (Function.update p i (p i + s)) θ
  have hsum : ∑ j : Fin m, |p j - Function.update p i (p i + s) j| = s := by
    rw [Finset.sum_eq_single i]
    · simp [abs_of_nonneg hs]
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hlip
  linarith [(abs_le.mp hlip).2]

/-- Decreasing coordinate `i` of `p` by `s ≥ 0` increases `dualH` by at most `s`. -/
theorem dualH_update_sub_le_add (h : AssumptionOne X f g q) (p : Fin m → ℝ) (θ : Θ)
    (i : Fin m) {s : ℝ} (hs : 0 ≤ s) :
    dualH X f g (Function.update p i (p i - s)) θ ≤ dualH X f g p θ + s := by
  classical
  have hlip := abs_dualH_sub_p_le h (Function.update p i (p i - s)) p θ
  have hsum : ∑ j : Fin m, |Function.update p i (p i - s) j - p j| = s := by
    rw [Finset.sum_eq_single i]
    · simp [abs_of_nonneg hs]
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hlip
  linarith [(abs_le.mp hlip).2]

/-- Clamping any nonnegative dual price `p` coordinatewise at `q` leaves `dualH` unchanged
under `AssumptionOne` and `ZeroActionNonneg f`. -/
theorem dualH_clamp_eq (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (θ : Θ) :
    dualH X f g (fun i ↦ min (p i) q) θ = dualH X f g p θ := by
  refine le_antisymm ?_ (dualH_antitone_p h (fun i ↦ min_le_left _ _) θ)
  obtain ⟨x, hx, heq⟩ := exists_dualH_argmax h (fun i ↦ min (p i) q) θ
  rw [← heq]
  by_cases hex : ∃ i : Fin m, q ≤ p i ∧ 0 < g x θ i
  · obtain ⟨i₀, hi₀_q, hi₀_g⟩ := hex
    have hterm : q * g x θ i₀ ≤ ∑ i : Fin m, min (p i) q * g x θ i := by
      have hsingle := Finset.single_le_sum
        (f := fun i : Fin m ↦ min (p i) q * g x θ i)
        (fun i _ ↦ mul_nonneg (le_min (hp i) h.q_pos.le) (h.g_nonneg x hx θ i))
        (Finset.mem_univ i₀)
      rwa [min_eq_right hi₀_q] at hsingle
    have hnonpos : f x θ - ∑ i : Fin m, min (p i) q * g x θ i ≤ 0 := by
      linarith [h.f_le_q_mul_g x hx θ i₀ hi₀_g]
    exact hnonpos.trans (dualH_nonneg h hf0 p θ)
  · push Not at hex
    have hsum : ∑ i : Fin m, min (p i) q * g x θ i = ∑ i : Fin m, p i * g x θ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (h.g_nonneg x hx θ i).eq_or_lt with h0 | hpos
      · simp [← h0]
      · by_cases hq : q ≤ p i
        · exact absurd hpos (not_lt.mpr (hex i hq))
        · push Not at hq; rw [min_eq_left hq.le]
    rw [hsum]
    exact le_dualH h hx p θ

/-- Existence of a jointly Borel measurable Lagrangian maximizer selector
`(p, θ) ↦ x^*(p, θ) ∈ argmax_{x ∈ X} (f(x; θ) - pᵀ g(x; θ))`. -/
theorem exists_measurable_lagrangianArgmax [MeasurableSpace Θ] [BorelSpace Θ]
    (h : AssumptionOne X f g q) :
    ∃ xStar : (Fin m → ℝ) → Θ → Fin k → ℝ,
      Measurable (Function.uncurry xStar) ∧
      ∀ p θ, xStar p θ ∈ X ∧
        f (xStar p θ) θ - ∑ i : Fin m, p i * g (xStar p θ) θ i = dualH X f g p θ := by
  have := h.secondCountableTopology
  obtain ⟨R, hR_nonneg, hR_X⟩ : ∃ R ≥ 0, ∀ x ∈ X, ∀ j : Fin k, x j ∈ Icc (-R) R := by
    obtain ⟨R, hR⟩ := h.compact_X.isBounded.subset_closedBall (0 : Fin k → ℝ)
    refine ⟨max R 0, le_max_right _ _, fun x hx j ↦ ?_⟩
    have hdx : dist x 0 ≤ max R 0 := (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left _ _)
    exact abs_le.mp (by simpa [Real.dist_eq] using (dist_le_pi_dist x 0 j).trans hdx)
  let u : (Fin k → ℝ) → ((Fin m → ℝ) × Θ) → ℝ :=
    fun x y ↦ f x y.2 - ∑ i : Fin m, y.1 i * g x y.2 i
  have hu_cont : ∀ y, ContinuousOn (fun x ↦ u x y) X := fun y ↦
    (h.cont_f y.2).sub (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (h.cont_g y.2 i))
  have hmeas_ne : ∀ (a b : Fin k → ℝ),
      MeasurableSet {y : (Fin m → ℝ) × Θ | (X ∩ Set.univ.pi fun j ↦ Icc (a j) (b j)).Nonempty} :=
    fun a b ↦ by
      by_cases hne : (X ∩ Set.univ.pi fun j ↦ Icc (a j) (b j)).Nonempty
      · simp only [hne, Set.ofPred_true, MeasurableSet.univ]
      · simp only [hne, Set.ofPred_false, MeasurableSet.empty]
  have hmeas_val : ∀ (a b : Fin k → ℝ),
      Measurable fun y : (Fin m → ℝ) × Θ ↦
        sSup ((fun x ↦ u x y) '' (X ∩ Set.univ.pi fun j ↦ Icc (a j) (b j))) := fun a b ↦ by
    let K : Set (Fin k → ℝ) := X ∩ Set.univ.pi fun j ↦ Icc (a j) (b j)
    by_cases hne : K.Nonempty
    · have hK_comp : IsCompact K := h.compact_X.inter_right (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
      have hK_sub : K ⊆ X := Set.inter_subset_left
      have hcont_V : Continuous fun y : (Fin m → ℝ) × Θ ↦ sSup ((fun x ↦ u x y) '' K) := by
        rw [Metric.continuous_iff]
        intro y₀ ε hε
        let L : ℝ := max 1 ((m : ℝ) + (1 + ∑ i : Fin m, |y₀.1 i|))
        have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        refine ⟨ε / (2 * L), div_pos hε (by positivity), fun y hy ↦ ?_⟩
        have hdiff_x : ∀ x ∈ K, |u x y - u x y₀| ≤ L * dist y y₀ := fun x hx ↦ by
          have hxX : x ∈ X := hK_sub hx
          have h1 : |f x y.2 - f x y₀.2| ≤ dist y.2 y₀.2 := h.abs_f_sub_le_dist hxX y.2 y₀.2
          have h2 : |∑ i : Fin m, (y.1 i * g x y.2 i - y₀.1 i * g x y₀.2 i)| ≤
              (m : ℝ) * dist y.1 y₀.1 + (∑ i : Fin m, |y₀.1 i|) * dist y.2 y₀.2 := by
            calc |∑ i : Fin m, (y.1 i * g x y.2 i - y₀.1 i * g x y₀.2 i)|
                ≤ ∑ i : Fin m, |y.1 i * g x y.2 i - y₀.1 i * g x y₀.2 i| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i : Fin m, (|y.1 i - y₀.1 i| + |y₀.1 i| * |g x y.2 i - g x y₀.2 i|) :=
                  Finset.sum_le_sum fun i _ ↦ by
                    have hsp : y.1 i * g x y.2 i - y₀.1 i * g x y₀.2 i =
                        (y.1 i - y₀.1 i) * g x y.2 i + y₀.1 i * (g x y.2 i - g x y₀.2 i) := by ring
                    rw [hsp]
                    calc |(y.1 i - y₀.1 i) * g x y.2 i + y₀.1 i * (g x y.2 i - g x y₀.2 i)|
                        ≤ |(y.1 i - y₀.1 i) * g x y.2 i| + |y₀.1 i * (g x y.2 i - g x y₀.2 i)| :=
                          abs_add_le _ _
                      _ = |y.1 i - y₀.1 i| * g x y.2 i + |y₀.1 i| * |g x y.2 i - g x y₀.2 i| := by
                          rw [abs_mul, abs_mul, abs_of_nonneg (h.g_nonneg x hxX y.2 i)]
                      _ ≤ |y.1 i - y₀.1 i| + |y₀.1 i| * |g x y.2 i - g x y₀.2 i| := by
                          gcongr
                          exact mul_le_of_le_one_right (abs_nonneg _) (h.g_le_one x hxX y.2 i)
              _ ≤ ∑ i : Fin m, (dist y.1 y₀.1 + |y₀.1 i| * dist y.2 y₀.2) :=
                  Finset.sum_le_sum fun i _ ↦ add_le_add
                    (by simpa [Real.dist_eq] using dist_le_pi_dist y.1 y₀.1 i)
                    (mul_le_mul_of_nonneg_left (h.abs_g_sub_le_dist hxX y.2 y₀.2 i) (abs_nonneg _))
              _ = (m : ℝ) * dist y.1 y₀.1 + (∑ i : Fin m, |y₀.1 i|) * dist y.2 y₀.2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, ← Finset.sum_mul]
          have hsub : u x y - u x y₀ =
              (f x y.2 - f x y₀.2) - ∑ i : Fin m, (y.1 i * g x y.2 i - y₀.1 i * g x y₀.2 i) := by
            dsimp only [u]
            rw [Finset.sum_sub_distrib]
            ring
          have hd1 : dist y.1 y₀.1 ≤ dist y y₀ := le_max_left _ _
          have hd2 : dist y.2 y₀.2 ≤ dist y y₀ := le_max_right _ _
          calc |u x y - u x y₀|
              ≤ |f x y.2 - f x y₀.2| +
                  |∑ i : Fin m, (y.1 i * g x y.2 i - y₀.1 i * g x y₀.2 i)| := by
                rw [hsub]; exact abs_sub _ _
            _ ≤ ((m : ℝ) + (1 + ∑ i : Fin m, |y₀.1 i|)) * dist y y₀ := by
                have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                have hs_nn : 0 ≤ ∑ i : Fin m, |y₀.1 i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
                nlinarith
            _ ≤ L * dist y y₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
        have hbdd : ∀ z, BddAbove ((fun x ↦ u x z) '' K) := fun z ↦
          (bddAbove_lagrangian h z.1 z.2).mono (Set.image_mono hK_sub)
        have hle1 : sSup ((fun x ↦ u x y) '' K) - sSup ((fun x ↦ u x y₀) '' K) ≤ L * dist y y₀ := by
          obtain ⟨x, hx, hmax⟩ := hK_comp.exists_isMaxOn hne ((hu_cont y).mono hK_sub)
          have heq : u x y = sSup ((fun x' ↦ u x' y) '' K) :=
            (show IsGreatest ((fun x' ↦ u x' y) '' K) (u x y) from
              ⟨⟨x, hx, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hmax hx'⟩).csSup_eq.symm
          rw [← heq]
          have hlb : u x y₀ ≤ sSup ((fun x' ↦ u x' y₀) '' K) := le_csSup (hbdd y₀) ⟨x, hx, rfl⟩
          linarith [(abs_le.mp (hdiff_x x hx)).2]
        have hle2 : sSup ((fun x ↦ u x y₀) '' K) - sSup ((fun x ↦ u x y) '' K) ≤ L * dist y y₀ := by
          obtain ⟨x, hx, hmax⟩ := hK_comp.exists_isMaxOn hne ((hu_cont y₀).mono hK_sub)
          have heq : u x y₀ = sSup ((fun x' ↦ u x' y₀) '' K) :=
            (show IsGreatest ((fun x' ↦ u x' y₀) '' K) (u x y₀) from
              ⟨⟨x, hx, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hmax hx'⟩).csSup_eq.symm
          rw [← heq]
          have hlb : u x y ≤ sSup ((fun x' ↦ u x' y) '' K) := le_csSup (hbdd y) ⟨x, hx, rfl⟩
          linarith [(abs_le.mp (hdiff_x x hx)).1]
        rw [Real.dist_eq]
        have habs : |sSup ((fun x ↦ u x y) '' K) - sSup ((fun x ↦ u x y₀) '' K)| ≤ L * dist y y₀ :=
          abs_sub_le_iff.mpr ⟨hle1, hle2⟩
        have hlt : L * dist y y₀ < ε := by
          calc L * dist y y₀ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hy hL_pos
            _ = ε / 2 := by field_simp
            _ < ε := half_lt_self hε
        exact habs.trans_lt hlt
      exact hcont_V.measurable
    · have hempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hconst : (fun y : (Fin m → ℝ) × Θ ↦
          sSup ((fun x ↦ u x y) '' (X ∩ Set.univ.pi fun j ↦ Icc (a j) (b j)))) = fun _ ↦ 0 := by
        ext y
        change sSup ((fun x ↦ u x y) '' K) = 0
        rw [hempty, Set.image_empty, Real.sSup_empty]
      rw [hconst]
      exact measurable_const
  obtain ⟨s, hs_meas, hs_opt⟩ := exists_measurable_argmax_compact_box (F := fun _ ↦ X)
    (u := u) hR_nonneg (fun _ ↦ h.nonempty_X) (fun _ ↦ h.compact_X)
    (fun _ ↦ hR_X) hu_cont hmeas_ne hmeas_val
  refine ⟨Function.curry s, by simpa using hs_meas, fun p θ ↦ ?_⟩
  obtain ⟨hx_mem, hmax⟩ := hs_opt (p, θ)
  exact ⟨hx_mem, le_antisymm (le_dualH h hx_mem p θ) (dualH_le h p θ fun x hx ↦ hmax x hx)⟩

end DualHProps

/-! ### 2. Integrated Dual Functions `L_Q`, `L`, `L_t`, Box Attainment, and Weak Duality -/

/-- Integrated dual function `L_Q(p) = ∫ h(p; θ) dQ(θ)`. -/
noncomputable def dualLQ {k m : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (Q : Measure Θ) (p : Fin m → ℝ) : ℝ :=
  ∫ θ, dualH X f g p θ ∂Q

lemma dualLQ_def {k m : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (Q : Measure Θ) (p : Fin m → ℝ) :
    dualLQ X f g Q p = ∫ θ, dualH X f g p θ ∂Q := by rfl

/-- Total dual objective `L(p) = cᵀ p + ∑ t, L_{P_t}(p)`. -/
noncomputable def dualL {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) (p : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, c i * p i) + ∑ t : Fin T, dualLQ X f g (P t) p

lemma dualL_def {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) (p : Fin m → ℝ) :
    dualL X f g c P p = (∑ i : Fin m, c i * p i) + ∑ t : Fin T, dualLQ X f g (P t) p := by rfl

/-- Per-period decomposed dual function `L_t(p) = γᵀ p + L_Q(p)`. -/
noncomputable def dualLt {k m : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (γ : Fin m → ℝ)
    (Q : Measure Θ) (p : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, γ i * p i) + dualLQ X f g Q p

lemma dualLt_def {k m : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (γ : Fin m → ℝ)
    (Q : Measure Θ) (p : Fin m → ℝ) :
    dualLt X f g γ Q p = (∑ i : Fin m, γ i * p i) + dualLQ X f g Q p := by rfl

section DualLProps

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- `θ ↦ dualH X f g p θ` is continuous on `Θ`. -/
theorem continuous_dualH_snd (h : AssumptionOne X f g q) (p : Fin m → ℝ) :
    Continuous (fun θ ↦ dualH X f g p θ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨1 + ∑ i, |p i|,
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)⟩) fun θ₁ θ₂ ↦ by
    rw [Real.dist_eq]
    exact dualH_lipschitz_theta h p θ₁ θ₂).continuous

/-- `θ ↦ dualH X f g p θ` is integrable under any probability measure `Q`. -/
theorem integrable_dualH (h : AssumptionOne X f g q) (p : Fin m → ℝ)
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    Integrable (fun θ ↦ dualH X f g p θ) Q :=
  Integrable.of_bound (continuous_dualH_snd h p).measurable.aestronglyMeasurable
    (1 + ∑ i : Fin m, |p i|)
    (Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using abs_dualH_le h p θ)

/-- `dualLQ` is `ℓ¹`-Lipschitz in `p`. -/
theorem abs_dualLQ_sub_p_le (h : AssumptionOne X f g q) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (p₁ p₂ : Fin m → ℝ) :
    |dualLQ X f g Q p₁ - dualLQ X f g Q p₂| ≤ ∑ i : Fin m, |p₁ i - p₂ i| := by
  rw [dualLQ_def, dualLQ_def, ← integral_sub (integrable_dualH h p₁ Q) (integrable_dualH h p₂ Q)]
  calc |∫ θ, (dualH X f g p₁ θ - dualH X f g p₂ θ) ∂Q|
      ≤ ∫ θ, |dualH X f g p₁ θ - dualH X f g p₂ θ| ∂Q := abs_integral_le_integral_abs
    _ ≤ ∫ _θ, (∑ i : Fin m, |p₁ i - p₂ i|) ∂Q :=
        integral_mono ((integrable_dualH h p₁ Q).sub (integrable_dualH h p₂ Q)).abs
          (integrable_const _) (fun θ ↦ abs_dualH_sub_p_le h p₁ p₂ θ)
    _ = ∑ i : Fin m, |p₁ i - p₂ i| := by simp

/-- `dualLQ` is continuous in `p`. -/
theorem continuous_dualLQ (h : AssumptionOne X f g q) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    Continuous (dualLQ X f g Q) := by
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  refine ⟨ε / ((m : ℝ) + 1), div_pos hε (by positivity), fun p hp ↦ ?_⟩
  rw [Real.dist_eq]
  calc |dualLQ X f g Q p - dualLQ X f g Q p₀|
      ≤ ∑ i : Fin m, |p i - p₀ i| := abs_dualLQ_sub_p_le h Q p p₀
    _ ≤ ∑ _i : Fin m, dist p p₀ := Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.dist_eq] using dist_le_pi_dist p p₀ i
    _ = (m : ℝ) * dist p p₀ := by simp
    _ < ((m : ℝ) + 1) * (ε / ((m : ℝ) + 1)) := by
        have h1 : (m : ℝ) * dist p p₀ ≤ ((m : ℝ) + 1) * dist p p₀ := by
          nlinarith [dist_nonneg (x := p) (y := p₀)]
        exact h1.trans_lt (mul_lt_mul_of_pos_left hp (by positivity))
    _ = ε := by field_simp

/-- `dualLQ` is convex on `ℝ^m`. -/
theorem dualLQ_convex (h : AssumptionOne X f g q) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    ConvexOn ℝ Set.univ (dualLQ X f g Q) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [dualLQ_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_dualH h p₁ Q).const_mul a) ((integrable_dualH h p₂ Q).const_mul b)]
  refine integral_mono (integrable_dualH h (a • p₁ + b • p₂) Q)
    (((integrable_dualH h p₁ Q).const_mul a).add ((integrable_dualH h p₂ Q).const_mul b)) fun θ ↦ ?_
  exact (dualH_convex_p h θ).2 (mem_univ p₁) (mem_univ p₂) ha hb hab

/-- `dualLQ` is antitone in `p`. -/
theorem dualLQ_antitone (h : AssumptionOne X f g q) (Q : Measure Θ) [IsProbabilityMeasure Q]
    {p₁ p₂ : Fin m → ℝ} (hle : ∀ i, p₁ i ≤ p₂ i) :
    dualLQ X f g Q p₂ ≤ dualLQ X f g Q p₁ :=
  integral_mono (integrable_dualH h p₂ Q) (integrable_dualH h p₁ Q)
    fun θ ↦ dualH_antitone_p h hle θ

/-- Increasing coordinate `i` of `p` by `s ≥ 0` decreases `dualLQ` by at most `s`. -/
theorem dualLQ_sub_le_update_add (h : AssumptionOne X f g q) (Q : Measure Θ)
    [IsProbabilityMeasure Q] (p : Fin m → ℝ) (i : Fin m) {s : ℝ} (hs : 0 ≤ s) :
    dualLQ X f g Q p - s ≤ dualLQ X f g Q (Function.update p i (p i + s)) := by
  rw [dualLQ_def, dualLQ_def]
  have := integral_mono ((integrable_dualH h p Q).sub (integrable_const s))
    (integrable_dualH h (Function.update p i (p i + s)) Q)
    fun θ ↦ dualH_sub_le_update_add h p θ i hs
  simpa [integral_sub (integrable_dualH h p Q) (integrable_const s)] using this

/-- Decreasing coordinate `i` of `p` by `s ≥ 0` increases `dualLQ` by at most `s`. -/
theorem dualLQ_update_sub_le_add (h : AssumptionOne X f g q) (Q : Measure Θ)
    [IsProbabilityMeasure Q] (p : Fin m → ℝ) (i : Fin m) {s : ℝ} (hs : 0 ≤ s) :
    dualLQ X f g Q (Function.update p i (p i - s)) ≤ dualLQ X f g Q p + s := by
  rw [dualLQ_def, dualLQ_def]
  have := integral_mono (integrable_dualH h (Function.update p i (p i - s)) Q)
    ((integrable_dualH h p Q).add (integrable_const s))
    fun θ ↦ dualH_update_sub_le_add h p θ i hs
  simpa [integral_add (integrable_dualH h p Q) (integrable_const s)] using this

omit [BorelSpace Θ] in
/-- Clamping any nonnegative `p` at `q` preserves `dualLQ`. -/
theorem dualLQ_clamp_eq (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (Q : Measure Θ) {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) :
    dualLQ X f g Q (fun i ↦ min (p i) q) = dualLQ X f g Q p := by
  simp only [dualLQ_def, dualH_clamp_eq h hf0 hp]

/-- `dualL` is continuous in `p`. -/
theorem continuous_dualL (h : AssumptionOne X f g q) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    Continuous (dualL X f g c P) := by
  have hfun : dualL X f g c P =
      fun p ↦ (∑ i : Fin m, c i * p i) + ∑ t : Fin T, dualLQ X f g (P t) p :=
    funext fun p ↦ dualL_def X f g c P p
  rw [hfun]
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (continuous_apply i)).add
    (continuous_finsetSum Finset.univ fun t _ ↦ continuous_dualLQ h (P t))

/-- `dualL` is convex on `ℝ^m`. -/
theorem dualL_convex (h : AssumptionOne X f g q) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    ConvexOn ℝ Set.univ (dualL X f g c P) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [dualL_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : ∑ i : Fin m, c i * (a * p₁ i + b * p₂ i) =
      a * (∑ i : Fin m, c i * p₁ i) + b * (∑ i : Fin m, c i * p₂ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : ∑ t : Fin T, dualLQ X f g (P t) (a • p₁ + b • p₂) ≤
      a * (∑ t : Fin T, dualLQ X f g (P t) p₁) + b * (∑ t : Fin T, dualLQ X f g (P t) p₂) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦
      (dualLQ_convex h (P t)).2 (mem_univ p₁) (mem_univ p₂) ha hb hab
  linarith

omit [BorelSpace Θ] in
/-- Clamping any nonnegative dual price `p` at `q` does not increase `dualL` (when `c ≥ 0`). -/
theorem dualL_clamp_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (P : Fin T → Measure Θ) {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) :
    dualL X f g c P (fun i ↦ min (p i) q) ≤ dualL X f g c P p := by
  simp only [dualL_def, dualLQ_clamp_eq h hf0 _ hp]
  gcongr with i _
  · exact hc i
  · exact min_le_left _ _

/-- **Existence of a bounded dual optimal solution `p* ∈ [0, q]^m`**: under `AssumptionOne`,
`ZeroActionNonneg f`, and `c ≥ 0`, `dualL` attains its global minimum over `ℝ^m_{\ge 0}` at a
point `p* ∈ [0, q]^m`. -/
theorem exists_dualL_minimizer_in_box (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    ∃ pStar : Fin m → ℝ, (∀ i, pStar i ∈ Icc 0 q) ∧
      ∀ p : Fin m → ℝ, (∀ i, 0 ≤ p i) → dualL X f g c P pStar ≤ dualL X f g c P p := by
  let B : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Icc 0 q
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_ne : B.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, h.q_pos.le⟩⟩
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    hB_comp.exists_isMinOn hB_ne (continuous_dualL h c P).continuousOn
  refine ⟨pStar, fun i ↦ hpStar_mem i (mem_univ i), fun p hp ↦ ?_⟩
  have hclamp_mem : (fun i ↦ min (p i) q) ∈ B :=
    fun i _ ↦ ⟨le_min (hp i) h.q_pos.le, min_le_right _ _⟩
  exact (hpStar_min hclamp_mem).trans (dualL_clamp_le h hf0 hc P hp)

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- Pointwise Lagrangian weak duality for the offline problem `(PCP)`. -/
theorem offlineOptVal_le_dualL_pointwise (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (H : Fin T → Θ) {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) :
    offlineOptVal X f g c H ≤ (∑ i : Fin m, c i * p i) + ∑ t : Fin T, dualH X f g p (H t) := by
  obtain ⟨xs, hxs_feas, hxs_val⟩ := exists_offlineOptimal h hc H
  rw [← hxs_val, policyReward_def]
  have hcap : ∑ t : Fin T, ∑ i : Fin m, p i * g (xs t) (H t) i ≤ ∑ i : Fin m, c i * p i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.mul_sum, mul_comm (c i)]
    exact mul_le_mul_of_nonneg_left (hxs_feas.sum_g_le i) (hp i)
  have hpt : ∑ t : Fin T, (f (xs t) (H t) - ∑ i : Fin m, p i * g (xs t) (H t) i) ≤
      ∑ t : Fin T, dualH X f g p (H t) :=
    Finset.sum_le_sum fun t _ ↦ le_dualH h (hxs_feas.mem_X t) p (H t)
  rw [Finset.sum_sub_distrib] at hpt
  linarith

/-- Weak duality between `(PUB)` and `dualL`: for every `p ≥ 0`, `pubVal ≤ dualL(p)`. -/
theorem pubVal_le_dualL (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) :
    pubVal X f g c P ≤ dualL X f g c P p := by
  have := h.secondCountableTopology
  have hne : ({x | pubFeasible X g c P x}).Nonempty :=
    ⟨fun _ _ ↦ 0, pubFeasible_iff.mpr ⟨fun _ ↦ measurable_const, fun _ _ ↦ h.zero_mem_X,
      fun i ↦ by simpa [h.g_zero] using hc i⟩⟩
  rw [pubVal_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [pubObj_def, dualL_def]
  have hcap : ∑ t : Fin T, ∑ i : Fin m, p i * ∫ θ, g (x t θ) θ i ∂(P t) ≤
      ∑ i : Fin m, c i * p i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.mul_sum, mul_comm (c i)]
    exact mul_le_mul_of_nonneg_left (hx.sum_integral_le i) (hp i)
  have hpt : ∀ t : Fin T,
      (∫ θ, f (x t θ) θ ∂(P t)) - ∑ i : Fin m, p i * ∫ θ, g (x t θ) θ i ∂(P t) ≤
        dualLQ X f g (P t) p := fun t ↦ by
    have hint_f : Integrable (fun θ ↦ f (x t θ) θ) (P t) :=
      Integrable.of_bound
        (measurable_comp_continuousOn_closed h.continuousOn_f_prod
          ((hx.measurable t).prodMk measurable_id)
          fun θ ↦ ⟨hx.mem_X t θ, mem_univ _⟩).aestronglyMeasurable 1
        (Eventually.of_forall fun θ ↦ by
          simpa [Real.norm_eq_abs] using h.abs_f_le_one _ (hx.mem_X t θ) θ)
    have hint_g : ∀ i : Fin m, Integrable (fun θ ↦ p i * g (x t θ) θ i) (P t) := fun i ↦
      (Integrable.of_bound
        (measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
          ((hx.measurable t).prodMk measurable_id)
          fun θ ↦ ⟨hx.mem_X t θ, mem_univ _⟩).aestronglyMeasurable 1
        (Eventually.of_forall fun θ ↦ by
          dsimp only [id_eq]
          rw [Real.norm_eq_abs, abs_of_nonneg (h.g_nonneg _ (hx.mem_X t θ) θ i)]
          exact h.g_le_one _ (hx.mem_X t θ) θ i)).const_mul (p i)
    have hlhs : (∫ θ, f (x t θ) θ ∂(P t)) - ∑ i : Fin m, p i * ∫ θ, g (x t θ) θ i ∂(P t) =
        ∫ θ, (f (x t θ) θ - ∑ i : Fin m, p i * g (x t θ) θ i) ∂(P t) := by
      rw [integral_sub hint_f (integrable_finsetSum Finset.univ fun i _ ↦ hint_g i),
        integral_finsetSum Finset.univ fun i _ ↦ hint_g i]
      simp only [integral_const_mul]
    rw [hlhs, dualLQ_def]
    exact integral_mono (hint_f.sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_g i))
      (integrable_dualH h p (P t)) fun θ ↦ le_dualH h (hx.mem_X t θ) p θ
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hpt t
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- Expected offline optimal value is bounded above by `dualL(p)` for every `p ≥ 0`. -/
theorem expected_offlineOptVal_le_dualL (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤ dualL X f g c P p :=
  (expected_offlineOptVal_le_pubVal h hc P).trans (pubVal_le_dualL h hc P hp)

end DualLProps

/-! ### 3. Wasserstein Distance, WBDB, WBNB, Lemma `wasserlemma`, and TV Comparison -/

/-- Real-valued Wasserstein-1 distance `W(Q₁, Q₂)` on the metric parameter space `(Θ, ρ)`,
backed by `TauCeti.wassersteinEDist 1`. -/
noncomputable def wDist {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    (Q₁ Q₂ : Measure Θ) : ℝ :=
  (TauCeti.wassersteinEDist 1 Q₁ Q₂).toReal

lemma wDist_def {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] (Q₁ Q₂ : Measure Θ) :
    wDist Q₁ Q₂ = (TauCeti.wassersteinEDist 1 Q₁ Q₂).toReal := by rfl

lemma wDist_nonneg {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] (Q₁ Q₂ : Measure Θ) :
    0 ≤ wDist Q₁ Q₂ :=
  ENNReal.toReal_nonneg

/-- Wasserstein-Based Deviation Budget (WBDB): `W_T(P, Phat) = ∑ t, W(P_t, Phat_t)`. -/
noncomputable def wbdb {T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    (P Phat : Fin T → Measure Θ) : ℝ :=
  ∑ t : Fin T, wDist (P t) (Phat t)

lemma wbdb_def {T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    (P Phat : Fin T → Measure Θ) :
    wbdb P Phat = ∑ t : Fin T, wDist (P t) (Phat t) := by rfl

/-- Uniform mixture measure `\bar{P}_T = (1 / T) ∑ t, P_t`. -/
noncomputable def uniformMixture {T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) : Measure Θ :=
  ((T : ℝ≥0∞)⁻¹) • ∑ t : Fin T, P t

lemma uniformMixture_def {T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) :
    uniformMixture P = ((T : ℝ≥0∞)⁻¹) • ∑ t : Fin T, P t := by rfl

/-- Wasserstein-Based Non-stationarity Budget (WBNB): `W_T(P) = ∑ t, W(P_t, \bar{P}_T)`. -/
noncomputable def wbnb {T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) : ℝ :=
  ∑ t : Fin T, wDist (P t) (uniformMixture P)

lemma wbnb_def {T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) :
    wbnb P = ∑ t : Fin T, wDist (P t) (uniformMixture P) := by rfl

/-- Data-driven ambiguity set
`\Xi_P(W_T) = {P | ∀ t, IsProbabilityMeasure (P t) ∧ WBDB(P, Phat) ≤ W_T}`. -/
def ambiguitySetPrior {T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    (Phat : Fin T → Measure Θ) (WT : ℝ) : Set (Fin T → Measure Θ) :=
  {P | (∀ t, IsProbabilityMeasure (P t)) ∧ wbdb P Phat ≤ WT}

@[simp]
lemma mem_ambiguitySetPrior_iff {T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {Phat P : Fin T → Measure Θ} {WT : ℝ} :
    P ∈ ambiguitySetPrior Phat WT ↔ (∀ t, IsProbabilityMeasure (P t)) ∧ wbdb P Phat ≤ WT :=
  Iff.rfl

/-- Uninformative ambiguity set
`\Xi_U(W_T) = {P | ∀ t, IsProbabilityMeasure (P t) ∧ WBNB(P) ≤ W_T}`. -/
def ambiguitySetUninf {T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    (WT : ℝ) : Set (Fin T → Measure Θ) :=
  {P | (∀ t, IsProbabilityMeasure (P t)) ∧ wbnb P ≤ WT}

@[simp]
lemma mem_ambiguitySetUninf_iff {T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {P : Fin T → Measure Θ} {WT : ℝ} :
    P ∈ ambiguitySetUninf WT ↔ (∀ t, IsProbabilityMeasure (P t)) ∧ wbnb P ≤ WT :=
  Iff.rfl

section WassersteinProps

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}

omit [MetricSpace Θ] [BorelSpace Θ] in
/-- Whenever `T > 0` and each `P t` is a probability measure, `uniformMixture P` is a probability
measure. -/
theorem isProbabilityMeasure_uniformMixture (hT : 0 < T)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    IsProbabilityMeasure (uniformMixture P) := by
  constructor
  rw [uniformMixture_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
    measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hT.ne') (ENNReal.natCast_ne_top T)

/-- Integrating `dualH` against `uniformMixture P` equals `(1 / T) * ∑ t, dualLQ (P t) p`. -/
theorem dualLQ_uniformMixture (h : AssumptionOne X f g q)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] (p : Fin m → ℝ) :
    dualLQ X f g (uniformMixture P) p = (T : ℝ)⁻¹ * ∑ t : Fin T, dualLQ X f g (P t) p := by
  rw [dualLQ_def, uniformMixture_def, integral_smul_measure,
    integral_finsetSum_measure (fun t _ ↦ integrable_dualH h p (P t))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, dualLQ_def]

omit [BorelSpace Θ] in
/-- Under a uniform diameter bound `dist ≤ D`, `wassersteinEDist 1 Q₁ Q₂ ≤ ofReal D`. -/
theorem wassersteinEDist_one_le_of_diam (hd : Measurable fun z : Θ × Θ ↦ edist z.1 z.2)
    {D : ℝ} (hdiam : ∀ θ₁ θ₂ : Θ, dist θ₁ θ₂ ≤ D)
    (Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    TauCeti.wassersteinEDist 1 Q₁ Q₂ ≤ ENNReal.ofReal D := by
  have hprod : TauCeti.IsCoupling (Q₁.prod Q₂) Q₁ Q₂ :=
    ⟨by simp [Measure.fst], by simp [Measure.snd]⟩
  calc TauCeti.wassersteinEDist 1 Q₁ Q₂
      ≤ eLpNorm (fun z : Θ × Θ ↦ edist z.1 z.2) 1 (Q₁.prod Q₂) :=
        TauCeti.wassersteinEDist_le hprod 1
    _ = ∫⁻ z, edist z.1 z.2 ∂(Q₁.prod Q₂) := by
        simp [eLpNorm, eLpNorm', hd.aestronglyMeasurable]
    _ ≤ ∫⁻ _z, ENNReal.ofReal D ∂(Q₁.prod Q₂) :=
        lintegral_mono fun z ↦ by
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdiam z.1 z.2)
    _ = ENNReal.ofReal D := by simp

/-- Under `AssumptionOne`, `wassersteinEDist 1 Q₁ Q₂ ≠ ⊤` for all probability measures. -/
theorem wassersteinEDist_one_ne_top (h : AssumptionOne X f g q)
    (Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    TauCeti.wassersteinEDist 1 Q₁ Q₂ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (wassersteinEDist_one_le_of_diam h.measurable_edist h.dist_le_two Q₁ Q₂)

/-- Under `AssumptionOne`, `wDist Q₁ Q₂ ≤ 2`. -/
theorem wDist_le_two (h : AssumptionOne X f g q)
    (Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    wDist Q₁ Q₂ ≤ 2 := by
  rw [wDist_def]
  have hle := wassersteinEDist_one_le_of_diam h.measurable_edist h.dist_le_two Q₁ Q₂
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by simp)

/-- Self-distance vanishes: `wDist Q Q = 0`. -/
theorem wDist_self (h : AssumptionOne X f g q) (Q : Measure Θ) :
    wDist Q Q = 0 := by
  rw [wDist_def, TauCeti.wassersteinEDist_self_of_measurable_edist h.measurable_edist,
    ENNReal.toReal_zero]

/-- Symmetry of `wDist`. -/
theorem wDist_comm (h : AssumptionOne X f g q) (Q₁ Q₂ : Measure Θ) :
    wDist Q₁ Q₂ = wDist Q₂ Q₁ := by
  rw [wDist_def, wDist_def, TauCeti.wassersteinEDist_comm h.measurable_edist]

/-- `wDist` between two Dirac measures equals the ground metric distance `dist`. -/
theorem wDist_dirac_dirac (θ₁ θ₂ : Θ) :
    wDist (Measure.dirac θ₁) (Measure.dirac θ₂) = dist θ₁ θ₂ := by
  rw [wDist_def, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

/-- **Lemma `wasserlemma` (pointwise form, `\eqref{02}`)**: for any `p ∈ [0, pBar]^m`
and probability measures `Q₁, Q₂` on `(Θ, ρ)`,
`|L_{Q₁}(p) - L_{Q₂}(p)| ≤ max 1 pBar * (m + 1) * W(Q₁, Q₂)`. -/
theorem abs_dualLQ_sub_le_wDist (h : AssumptionOne X f g q)
    (Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {pBar : ℝ} {p : Fin m → ℝ} (hp : ∀ i, p i ∈ Icc 0 pBar) :
    |dualLQ X f g Q₁ p - dualLQ X f g Q₂ p| ≤ max 1 pBar * ((m : ℝ) + 1) * wDist Q₁ Q₂ := by
  let L : ℝ := max 1 pBar * ((m : ℝ) + 1)
  have hL_pos : 0 < L := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by positivity)
  have hsum_le : 1 + ∑ i : Fin m, |p i| ≤ L := by
    have h1 : ∑ i : Fin m, |p i| ≤ (m : ℝ) * pBar := by
      calc ∑ i : Fin m, |p i| ≤ ∑ _i : Fin m, pBar := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (hp i).1]; exact (hp i).2
        _ = (m : ℝ) * pBar := by simp
    have hm1 : 1 ≤ max 1 pBar := le_max_left _ _
    have hmp : pBar ≤ max 1 pBar := le_max_right _ _
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    dsimp only [L]
    nlinarith
  have hlip_scaled : LipschitzWith 1 (fun θ ↦ L⁻¹ * dualH X f g p θ) := by
    refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hL_pos)]
    calc L⁻¹ * |dualH X f g p θ₁ - dualH X f g p θ₂|
        ≤ L⁻¹ * ((1 + ∑ i : Fin m, |p i|) * dist θ₁ θ₂) :=
          mul_le_mul_of_nonneg_left (dualH_lipschitz_theta h p θ₁ θ₂) (inv_nonneg.mpr hL_pos.le)
      _ ≤ L⁻¹ * (L * dist θ₁ θ₂) := by
          gcongr
      _ = dist θ₁ θ₂ := inv_mul_cancel_left₀ hL_pos.ne' _
  have hone (μ ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
      dualLQ X f g μ p - dualLQ X f g ν p ≤ L * wDist μ ν := by
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip_scaled
      ((integrable_dualH h p μ).const_mul L⁻¹) ((integrable_dualH h p ν).const_mul L⁻¹)
    have htr : (ENNReal.ofReal (∫ θ, L⁻¹ * dualH X f g p θ ∂μ -
        ∫ θ, L⁻¹ * dualH X f g p θ ∂ν)).toReal ≤ wDist μ ν :=
      ENNReal.toReal_mono (wassersteinEDist_one_ne_top h μ ν) hkr
    have hle : ∫ θ, L⁻¹ * dualH X f g p θ ∂μ - ∫ θ, L⁻¹ * dualH X f g p θ ∂ν ≤ wDist μ ν := by
      rcases le_total 0 (∫ θ, L⁻¹ * dualH X f g p θ ∂μ - ∫ θ, L⁻¹ * dualH X f g p θ ∂ν) with
        hnn | hnp
      · rwa [ENNReal.toReal_ofReal hnn] at htr
      · exact hnp.trans (wDist_nonneg μ ν)
    rw [integral_const_mul, integral_const_mul, ← mul_sub] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hL_pos.le
    rw [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
    exact hmul
  exact abs_sub_le_iff.mpr ⟨hone Q₁ Q₂, by rw [wDist_comm h Q₁ Q₂]; exact hone Q₂ Q₁⟩

/-- **Lemma `wasserlemma` (supremum form, `\eqref{02}`)**:
`sup_{p ∈ [0, pBar]^m} |L_{Q₁}(p) - L_{Q₂}(p)| ≤ max 1 pBar * (m + 1) * W(Q₁, Q₂)`. -/
theorem sup_abs_dualLQ_sub_le_wDist (h : AssumptionOne X f g q)
    (Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {pBar : ℝ} (hpBar : 0 ≤ pBar) :
    sSup ((fun p : Fin m → ℝ ↦ |dualLQ X f g Q₁ p - dualLQ X f g Q₂ p|) ''
      {p | ∀ i, p i ∈ Icc 0 pBar}) ≤ max 1 pBar * ((m : ℝ) + 1) * wDist Q₁ Q₂ := by
  have hne : ({p : Fin m → ℝ | ∀ i, p i ∈ Icc 0 pBar}).Nonempty :=
    ⟨0, fun _ ↦ ⟨le_rfl, hpBar⟩⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact abs_dualLQ_sub_le_wDist h Q₁ Q₂ hp

omit [BorelSpace Θ] in
/-- **Wasserstein vs. total variation inequality** (`sec:WassersteinWBNB`): on a metric space of
diameter at most `D ≥ 0`, `W(Q₁, Q₂) ≤ (D / 2) * tvDist Q₁ Q₂` (where Mathlib's `tvDist` equals
twice the probabilistic total variation distance `TV`). -/
theorem wDist_le_half_diam_mul_tvDist (hd : Measurable fun z : Θ × Θ ↦ edist z.1 z.2)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ θ₁ θ₂ : Θ, dist θ₁ θ₂ ≤ D)
    (Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    wDist Q₁ Q₂ ≤ (D / 2) * MeasureTheory.tvDist Q₁ Q₂ := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition Q₁ Q₂
  let σ : Measure Θ := Q₁.restrict s + Q₂.restrict sᶜ
  let μ' : Measure Θ := Q₁.restrict sᶜ - Q₂.restrict sᶜ
  let ν' : Measure Θ := Q₂.restrict s - Q₁.restrict s
  have hQ1_eq : Q₁ = σ + μ' := by
    have hsplit : Q₁ = Q₁.restrict s + Q₁.restrict sᶜ :=
      (Measure.restrict_add_restrict_compl hs.measurableSet).symm
    have hsub : μ' + Q₂.restrict sᶜ = Q₁.restrict sᶜ := Measure.sub_add_cancel_of_le hs.ge_on_compl
    calc Q₁ = Q₁.restrict s + Q₁.restrict sᶜ := hsplit
      _ = Q₁.restrict s + (μ' + Q₂.restrict sᶜ) := by rw [hsub]
      _ = σ + μ' := by simp only [σ]; ac_rfl
  have hQ2_eq : Q₂ = σ + ν' := by
    have hsplit : Q₂ = Q₂.restrict s + Q₂.restrict sᶜ :=
      (Measure.restrict_add_restrict_compl hs.measurableSet).symm
    have hsub : ν' + Q₁.restrict s = Q₂.restrict s := Measure.sub_add_cancel_of_le hs.le_on
    calc Q₂ = Q₂.restrict s + Q₂.restrict sᶜ := hsplit
      _ = (ν' + Q₁.restrict s) + Q₂.restrict sᶜ := by rw [hsub]
      _ = σ + ν' := by simp only [σ]; ac_rfl
  have hσ_le : σ ≤ Q₁ := by rw [hQ1_eq]; exact Measure.le_add_right le_rfl
  have hσ_fin : σ univ ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top Q₁ univ) (hσ_le univ)
  have hμ'_le : μ' ≤ Q₁ := by rw [hQ1_eq]; exact Measure.le_add_left le_rfl
  have hν'_le : ν' ≤ Q₂ := by rw [hQ2_eq]; exact Measure.le_add_left le_rfl
  have : IsFiniteMeasure μ' := isFiniteMeasure_of_le Q₁ hμ'_le
  have : IsFiniteMeasure ν' := isFiniteMeasure_of_le Q₂ hν'_le
  have hμ'_mass : μ' univ = ν' univ := by
    have h1 : σ univ + μ' univ = 1 := by
      have := congrArg (fun M : Measure Θ ↦ M univ) hQ1_eq
      simpa using this.symm
    have h2 : σ univ + ν' univ = 1 := by
      have := congrArg (fun M : Measure Θ ↦ M univ) hQ2_eq
      simpa using this.symm
    exact (ENNReal.add_right_inj hσ_fin).mp (h1.trans h2.symm)
  have hμ'u : μ' univ = Q₁ sᶜ - Q₂ sᶜ := by
    change (Q₁.restrict sᶜ - Q₂.restrict sᶜ) univ = _
    rw [Measure.sub_apply MeasurableSet.univ hs.ge_on_compl, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
  have hν'u : ν' univ = Q₂ s - Q₁ s := by
    change (Q₂.restrict s - Q₁.restrict s) univ = _
    rw [Measure.sub_apply MeasurableSet.univ hs.le_on, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
  have hetv : MeasureTheory.etvDist Q₁ Q₂ = 2 * μ' univ := by
    rw [hs.etvDist_eq, ← hν'u, ← hμ'u, ← hμ'_mass, two_mul]
  have htv_eq : MeasureTheory.tvDist Q₁ Q₂ = 2 * (μ' univ).toReal := by
    rw [MeasureTheory.tvDist, hetv, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  by_cases h0 : μ' univ = 0
  · have hμ'0 : μ' = 0 := Measure.measure_univ_eq_zero.mp h0
    have hν'0 : ν' = 0 := Measure.measure_univ_eq_zero.mp (hμ'_mass ▸ h0)
    have hEq : Q₁ = Q₂ := by rw [hQ1_eq, hQ2_eq, hμ'0, hν'0]
    rw [hEq, wDist_def, TauCeti.wassersteinEDist_self_of_measurable_edist hd, ENNReal.toReal_zero]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  · have hμ'_fin : μ' univ ≠ ⊤ := measure_ne_top μ' univ
    let diag : Measure (Θ × Θ) := σ.map fun x ↦ (x, x)
    let off : Measure (Θ × Θ) := (μ' univ)⁻¹ • (μ'.prod ν')
    let π : Measure (Θ × Θ) := diag + off
    have hdiag_meas : Measurable fun x : Θ ↦ (x, x) := measurable_id.prodMk measurable_id
    have hfst_diag : diag.fst = σ := by
      rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]
      exact Measure.map_id
    have hsnd_diag : diag.snd = σ := by
      rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]
      exact Measure.map_id
    have hfst_off : off.fst = μ' := by
      rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_fst_prod, smul_smul, ← hμ'_mass, ENNReal.inv_mul_cancel h0 hμ'_fin, one_smul]
    have hsnd_off : off.snd = ν' := by
      rw [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_snd_prod, smul_smul, ENNReal.inv_mul_cancel h0 hμ'_fin, one_smul]
    have hcoup : TauCeti.IsCoupling π Q₁ Q₂ := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_add _ _ measurable_fst, ← Measure.fst, ← Measure.fst,
          hfst_diag, hfst_off, ← hQ1_eq]
      · rw [Measure.snd, Measure.map_add _ _ measurable_snd, ← Measure.snd, ← Measure.snd,
          hsnd_diag, hsnd_off, ← hQ2_eq]
    have hed_le : TauCeti.wassersteinEDist 1 Q₁ Q₂ ≤ ENNReal.ofReal D * μ' univ := by
      calc TauCeti.wassersteinEDist 1 Q₁ Q₂
          ≤ eLpNorm (fun z : Θ × Θ ↦ edist z.1 z.2) 1 π := TauCeti.wassersteinEDist_le hcoup 1
        _ = ∫⁻ z, edist z.1 z.2 ∂π := by
            simp [eLpNorm, eLpNorm', hd.aestronglyMeasurable]
        _ = (∫⁻ z, edist z.1 z.2 ∂diag) + ∫⁻ z, edist z.1 z.2 ∂off := lintegral_add_measure _ _ _
        _ = 0 + (μ' univ)⁻¹ * ∫⁻ z, edist z.1 z.2 ∂(μ'.prod ν') := by
            rw [lintegral_map hd hdiag_meas, lintegral_smul_measure]
            simp
        _ ≤ (μ' univ)⁻¹ * ∫⁻ _z, ENNReal.ofReal D ∂(μ'.prod ν') := by
            rw [zero_add]
            gcongr with z
            rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdiam z.1 z.2)
        _ = (μ' univ)⁻¹ * (ENNReal.ofReal D * (μ' univ * ν' univ)) := by
            rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod]
        _ = ENNReal.ofReal D * μ' univ := by
            rw [← hμ'_mass]
            calc (μ' univ)⁻¹ * (ENNReal.ofReal D * (μ' univ * μ' univ))
                = ENNReal.ofReal D * ((μ' univ)⁻¹ * μ' univ * μ' univ) := by ring
              _ = ENNReal.ofReal D * μ' univ := by
                  rw [ENNReal.inv_mul_cancel h0 hμ'_fin, one_mul]
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ'_fin) hed_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] at htr
    rw [wDist_def, htv_eq]
    linarith

/-- Under `AssumptionOne`, the Wasserstein-1 distance is bounded above by Mathlib's total variation
distance `tvDist` (which equals `2 * TV` for probability measures, matching `diam(Θ) ≤ 2`). -/
theorem wDist_le_tvDist (h : AssumptionOne X f g q)
    (Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    wDist Q₁ Q₂ ≤ MeasureTheory.tvDist Q₁ Q₂ := by
  have := wDist_le_half_diam_mul_tvDist h.measurable_edist (by norm_num) h.dist_le_two Q₁ Q₂
  linarith

end WassersteinProps

end Papers.arxiv_2012_06961
