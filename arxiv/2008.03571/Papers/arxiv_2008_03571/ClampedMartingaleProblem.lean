module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Koroliouk, V. S. Koroliuk, "Differential
   diffusion model with two equilibrium states", arXiv:2008.03571,
   https://arxiv.org/abs/2008.03571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_03571.PathSupportConfinement
public import PaperLib.Probability.Diffusion.FellerDiffusion

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Clamped Stroock–Varadhan Martingale Problem for Subsequential Path Limits (Section 7)

Formalization of the `O(N⁻¹/²)` past-cylinder orthogonality estimate and the Stroock–Varadhan
martingale problem limit theorem `thm6_1_clamped_martingale_problem_of_subseq` on `C(ℝ≥0, ℝ)` for
the clamped binary diffusion generator `itoGenerator (-clampedBinaryDrift) (clampedBinaryDiffCoeff)`
over `C³_b(ℝ)` from Section 7 (Theorem 6.1, Eqs. 7.6–7.12) of D. Koroliouk and V. S. Koroliuk,
"Differential diffusion model with two equilibrium states" (`arXiv:2008.03571`), formalized under
standard Lean axioms.

## Main declarations
- `thm6_1_clamped_martingale_problem_of_subseq`: every subsequential weak limit of
  `polygonalDiffPath_clamped` solves the `C³_b(ℝ)` martingale problem for the clamped binary Itô
  generator relative to `ProbabilityTheory.pathFiltration ℝ`.

## Source correspondence
- Section 7, Theorem 6.1 and Eqs. (7.6)–(7.12): `thm6_1_clamped_martingale_problem_of_subseq`.

## Formalization Notes
None beyond those documented in `DiffusionApproximation.lean`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2008_03571

section MomentAndCutoffHelpers

private lemma integrable_abs_cube_le_of_memLp_four {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {ξ : Ω₀ → ℝ} {M₄ : ℝ} (hξ4 : MemLp ξ 4 μ)
    (hξ_m4 : ∫ ω, ξ ω ^ 4 ∂μ ≤ M₄) :
    Integrable (fun ω ↦ |ξ ω| ^ 3) μ ∧ ∫ ω, |ξ ω| ^ 3 ∂μ ≤ 1 + M₄ := by
  have hξ3 : MemLp ξ (3 : ℕ) μ := hξ4.mono_exponent (by norm_num)
  have hint3 : Integrable (fun ω ↦ |ξ ω| ^ 3) μ := by
    refine (hξ3.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs]
  have hint4 : Integrable (fun ω ↦ ξ ω ^ 4) μ := by
    refine (hξ4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, show |ξ ω| ^ 4 = (|ξ ω| ^ 2) ^ 2 by ring, sq_abs]; ring
  refine ⟨hint3, ?_⟩
  have hpt : ∀ ω, |ξ ω| ^ 3 ≤ (1 : ℝ) + ξ ω ^ 4 := fun ω ↦ by
    rcases le_total |ξ ω| 1 with h1 | h1
    · linarith [pow_le_one₀ (abs_nonneg (ξ ω)) h1 (n := 3),
        show 0 ≤ ξ ω ^ 4 from by rw [show ξ ω ^ 4 = (ξ ω ^ 2) ^ 2 by ring]; exact sq_nonneg _]
    · have hpow : |ξ ω| ^ 3 ≤ |ξ ω| ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      rw [show |ξ ω| ^ 4 = ξ ω ^ 4 from by
        rw [show |ξ ω| ^ 4 = (|ξ ω| ^ 2) ^ 2 by ring, sq_abs]; ring] at hpow
      linarith
  calc ∫ ω, |ξ ω| ^ 3 ∂μ ≤ ∫ ω, ((1 : ℝ) + ξ ω ^ 4) ∂μ :=
        integral_mono hint3 ((integrable_const (1 : ℝ)).add hint4) hpt
    _ = 1 + ∫ ω, ξ ω ^ 4 ∂μ := by
        rw [integral_add (integrable_const (1 : ℝ)) hint4, integral_const, probReal_univ, one_smul]
    _ ≤ 1 + M₄ := by linarith

private lemma integral_abs_le_two_of_memLp_four {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {ξ : Ω₀ → ℝ} (hξ4 : MemLp ξ 4 μ)
    (hξ_var : ∫ ω, ξ ω ^ 2 ∂μ = 1) : Integrable (fun ω ↦ |ξ ω|) μ ∧ ∫ ω, |ξ ω| ∂μ ≤ 2 := by
  have hξ2 : MemLp ξ 2 μ := hξ4.mono_exponent (by norm_num)
  have hint1 : Integrable (fun ω ↦ |ξ ω|) μ := (hξ4.integrable (by norm_num)).norm
  have hint2 : Integrable (fun ω ↦ ξ ω ^ 2) μ := hξ2.integrable_sq
  have hpt : ∀ ω, |ξ ω| ≤ (1 : ℝ) + ξ ω ^ 2 := fun ω ↦ by
    rcases le_total |ξ ω| 1 with h1 | h1
    · linarith [sq_nonneg (ξ ω)]
    · have hle : |ξ ω| ≤ |ξ ω| ^ 2 := by nlinarith
      rw [sq_abs] at hle; linarith
  refine ⟨hint1, ?_⟩
  calc ∫ ω, |ξ ω| ∂μ ≤ ∫ ω, ((1 : ℝ) + ξ ω ^ 2) ∂μ :=
        integral_mono hint1 ((integrable_const (1 : ℝ)).add hint2) hpt
    _ = 1 + ∫ ω, ξ ω ^ 2 ∂μ := by
        rw [integral_add (integrable_const (1 : ℝ)) hint2, integral_const, probReal_univ, one_smul]
    _ = 2 := by rw [hξ_var]; norm_num

private lemma abs_sub_sub_intervalIntegral_le {f g : ℝ → ℝ} {C₀ K a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x, |f x| ≤ C₀) (hg : ∀ u, |g u| ≤ K) (x y : ℝ) :
    |f y - f x - ∫ u in a..b, g u| ≤ 2 * C₀ + K * (b - a) := by
  have h1 : |f y - f x| ≤ 2 * C₀ := by
    linarith [abs_sub (f y) (f x), hf y, hf x]
  have h2 : |∫ u in a..b, g u| ≤ K * (b - a) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := K) (f := g) fun _ _ ↦ by rw [Real.norm_eq_abs]; exact hg _
  linarith [abs_sub (f y - f x) (∫ u in a..b, g u)]

private lemma continuous_dynkinDiff_path {L : (ℝ → ℝ) → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hLf_cont : Continuous (L f)) {K_L : ℝ} (hK_L : ∀ x, |L f x| ≤ K_L)
    (s t : ℝ≥0) :
    Continuous (fun γ : C(ℝ≥0, ℝ) ↦
      f (γ t) - f (γ s) - ∫ u in (s : ℝ)..(t : ℝ), L f (γ u.toNNReal)) := by
  have hint_cont : Continuous (fun γ : C(ℝ≥0, ℝ) ↦
      ∫ u in (s : ℝ)..(t : ℝ), L f (γ u.toNNReal)) := by
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ K_L)
      (fun γ ↦ (hLf_cont.comp (γ.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable)
      (fun γ ↦ .of_forall fun u _ ↦ by rw [Real.norm_eq_abs]; exact hK_L _)
      intervalIntegrable_const (.of_forall fun u _ ↦
        hLf_cont.comp (continuous_eval_const u.toNNReal))
  exact ((hf_cont.comp (continuous_eval_const t)).sub
    (hf_cont.comp (continuous_eval_const s))).sub hint_cont

private def pastIioPiSystem (s : ℝ≥0) : Set (Set C(ℝ≥0, ℝ)) :=
  {A | ∃ (m : ℕ) (r : Fin m → ℝ≥0) (_ : ∀ i, r i ≤ s) (a : Fin m → ℝ),
    A = ⋂ i : Fin m, {γ : C(ℝ≥0, ℝ) | γ (r i) < a i}}

private lemma univ_mem_pastIioPiSystem (s : ℝ≥0) : Set.univ ∈ pastIioPiSystem s :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, Fin.elim0, by simp⟩

private lemma isPiSystem_pastIioPiSystem (s : ℝ≥0) : IsPiSystem (pastIioPiSystem s) := by
  rintro A ⟨m₁, r₁, hr₁, a₁, rfl⟩ B ⟨m₂, r₂, hr₂, a₂, rfl⟩ _
  refine ⟨m₁ + m₂, Fin.append r₁ r₂, fun k ↦ ?_, Fin.append a₁ a₂, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa [Fin.append_left] using hr₁ i
    · simpa [Fin.append_right] using hr₂ j
  · ext γ; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ k ↦ Fin.addCases (fun i ↦ by simpa [Fin.append_left] using h1 i)
      (fun j ↦ by simpa [Fin.append_right] using h2 j) k,
      fun h ↦ ⟨fun i ↦ by simpa [Fin.append_left] using h (Fin.castAdd m₂ i),
        fun j ↦ by simpa [Fin.append_right] using h (Fin.natAdd m₁ j)⟩⟩

private lemma pathFiltration_real_eq_generateFrom_pastIio (s : ℝ≥0) :
    ProbabilityTheory.pathFiltration ℝ s = MeasurableSpace.generateFrom (pastIioPiSystem s) := by
  refine le_antisymm ?_ ?_
  · rw [ProbabilityTheory.pathFiltration_def]
    change Filtration.natural (fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) ↦ ω t) _ s ≤
      MeasurableSpace.generateFrom (pastIioPiSystem s)
    simp only [Filtration.natural]
    refine iSup₂_le fun r hr ↦ ?_
    rw [← measurable_iff_comap_le]
    let _ : MeasurableSpace C(ℝ≥0, ℝ) := MeasurableSpace.generateFrom (pastIioPiSystem s)
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio ℝ]
    refine @measurable_generateFrom C(ℝ≥0, ℝ) ℝ
      (MeasurableSpace.generateFrom (pastIioPiSystem s)) _ _ ?_
    rintro _ ⟨a, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨1, fun _ ↦ r, fun _ ↦ hr, fun _ ↦ a, ?_⟩
    ext γ; simp [Set.mem_Iio]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨m, r, hr, a, rfl⟩
    refine @MeasurableSet.iInter C(ℝ≥0, ℝ) (Fin m) (ProbabilityTheory.pathFiltration ℝ s) _ _
      fun i ↦ ?_
    exact ((ProbabilityTheory.measurable_eval_pathFiltration (S := ℝ) (r i)).mono
      ((ProbabilityTheory.pathFiltration ℝ).mono (hr i)) le_rfl) measurableSet_Iio

private def pastIioCutoff {m : ℕ} (a : Fin m → ℝ) (k : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - x i)))

private lemma pastIioCutoff_bounds {m : ℕ} (a : Fin m → ℝ) (k : ℕ) (x : Fin m → ℝ) :
    0 ≤ pastIioCutoff a k x ∧ pastIioCutoff a k x ≤ 1 := by
  have hgen : ∀ F : Finset (Fin m),
      0 ≤ (∏ i ∈ F, max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - x i)))) ∧
      (∏ i ∈ F, max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - x i)))) ≤ 1 := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      rw [Finset.prod_insert hi]
      have h0 : 0 ≤ max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - x i))) := le_max_left _ _
      have h1 : max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - x i))) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      exact ⟨mul_nonneg h0 ih.1, (mul_le_mul h1 ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩
  exact hgen Finset.univ

private lemma pastIioCutoff_continuous {m : ℕ} (a : Fin m → ℝ) (k : ℕ) :
    Continuous (pastIioCutoff a k) := by
  have hgen : ∀ F : Finset (Fin m), Continuous (fun x : Fin m → ℝ ↦
      ∏ i ∈ F, max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - x i)))) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i F hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (continuous_const.max (continuous_const.min (continuous_const.mul
        (continuous_const.sub (continuous_apply i))))).mul ih
  exact hgen Finset.univ

private lemma pastIioCutoff_sub_le {m : ℕ} (a : Fin m → ℝ) (k : ℕ) (x y : Fin m → ℝ) :
    |pastIioCutoff a k x - pastIioCutoff a k y| ≤
      ((k : ℝ) + 1) * ∑ i : Fin m, |x i - y i| := by
  let h : Fin m → ℝ → ℝ := fun i u ↦ max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - u)))
  have hh_bd : ∀ i u, 0 ≤ h i u ∧ h i u ≤ 1 := fun i u ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hh_lip : ∀ i u v, |h i u - h i v| ≤ ((k : ℝ) + 1) * |u - v| := fun i u v ↦ by
    have h1 : |max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - u))) -
        max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - v)))| ≤
        |min 1 (((k : ℝ) + 1) * (a i - u)) - min 1 (((k : ℝ) + 1) * (a i - v))| := by
      rw [← Real.dist_eq, ← Real.dist_eq]
      exact (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul _ _ |>.trans_eq (by simp)
    have h2 : |min 1 (((k : ℝ) + 1) * (a i - u)) - min 1 (((k : ℝ) + 1) * (a i - v))| ≤
        |((k : ℝ) + 1) * (a i - u) - ((k : ℝ) + 1) * (a i - v)| := by
      rw [← Real.dist_eq, ← Real.dist_eq]
      exact (LipschitzWith.id.const_min (1 : ℝ)).dist_le_mul _ _ |>.trans_eq (by simp)
    have h3 : |((k : ℝ) + 1) * (a i - u) - ((k : ℝ) + 1) * (a i - v)| =
        ((k : ℝ) + 1) * |u - v| := by
      rw [show ((k : ℝ) + 1) * (a i - u) - ((k : ℝ) + 1) * (a i - v) =
          -((k : ℝ) + 1) * (u - v) from by ring, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    exact (h1.trans h2).trans_eq h3
  have hF_bd : ∀ (G : Finset (Fin m)) (z : Fin m → ℝ),
      0 ≤ (∏ j ∈ G, h j (z j)) ∧ (∏ j ∈ G, h j (z j)) ≤ 1 := fun G z ↦ by
    induction G using Finset.induction_on with
    | empty => simp
    | insert j G hj ihG =>
      rw [Finset.prod_insert hj]
      exact ⟨mul_nonneg (hh_bd j _).1 ihG.1,
        (mul_le_mul (hh_bd j _).2 ihG.2 ihG.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hgen : ∀ F : Finset (Fin m),
      |(∏ i ∈ F, h i (x i)) - (∏ i ∈ F, h i (y i))| ≤
        ((k : ℝ) + 1) * ∑ i ∈ F, |x i - y i| := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, mul_add]
      have hFx_bd := hF_bd F x
      rw [show h i (x i) * (∏ j ∈ F, h j (x j)) - h i (y i) * (∏ j ∈ F, h j (y j)) =
          (h i (x i) - h i (y i)) * (∏ j ∈ F, h j (x j)) +
          h i (y i) * ((∏ j ∈ F, h j (x j)) - (∏ j ∈ F, h j (y j))) from by ring]
      have htri := abs_add_le ((h i (x i) - h i (y i)) * (∏ j ∈ F, h j (x j)))
        (h i (y i) * ((∏ j ∈ F, h j (x j)) - (∏ j ∈ F, h j (y j))))
      have ha : |(h i (x i) - h i (y i)) * (∏ j ∈ F, h j (x j))| ≤ ((k : ℝ) + 1) * |x i - y i| := by
        rw [abs_mul, abs_of_nonneg hFx_bd.1]
        exact (mul_le_mul_of_nonneg_left hFx_bd.2 (abs_nonneg _)).trans_eq (mul_one _) |>.trans
          (hh_lip i (x i) (y i))
      have hb : |h i (y i) * ((∏ j ∈ F, h j (x j)) - (∏ j ∈ F, h j (y j)))| ≤
          ((k : ℝ) + 1) * ∑ j ∈ F, |x j - y j| := by
        rw [abs_mul, abs_of_nonneg (hh_bd i _).1]
        exact ((mul_le_mul_of_nonneg_right (hh_bd i _).2 (abs_nonneg _)).trans_eq
          (one_mul _)).trans ih
      linarith
  exact hgen Finset.univ

end MomentAndCutoffHelpers

section ClampedPastOrthogonality

private lemma clamped_pastIio_piece1 {πPlus πMinus V : ℝ}
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (ℱ₀ : Filtration ℕ mΩ₀) (M : ℕ) (hM : 1 ≤ M)
    (c₀ : Ω₀ → ℝ) (hc₀_meas : Measurable[ℱ₀ 0] c₀)
    (η : ℕ → Ω₀ → ℝ) (hη_meas : ∀ j, Measurable[ℱ₀ (j + 1)] (η j))
    (hη_var : ∀ k, ∫ ω, η k ω ^ 2 ∂P₀ = 1) (hη_mem4 : ∀ k, MemLp (η k) 4 P₀)
    {f : ℝ → ℝ} (hf : IsContDiffThreeBounded f) {s t : ℝ≥0} (hst : s ≤ t)
    {m : ℕ} (r : Fin m → ℝ≥0) (a : Fin m → ℝ) (k : ℕ) :
    let L := ProbabilityTheory.itoGenerator (-clampedBinaryDrift πPlus πMinus V)
      (clampedBinaryDiffCoeff πPlus πMinus V)
    let γ : Ω₀ → C(ℝ≥0, ℝ) := fun ω ↦
      polygonalDiffPath_clamped πPlus πMinus V M (fun j ↦ η j ω) (c₀ ω)
    let X : ℕ → Ω₀ → ℝ := fun j ω ↦
      clampedDiscreteDiffChain πPlus πMinus V M (fun l ↦ η l ω) (c₀ ω) j
    let F_cont : Ω₀ → ℝ := fun ω ↦ pastIioCutoff a k (fun i ↦ γ ω (r i))
    let F_disc : Ω₀ → ℝ := fun ω ↦ pastIioCutoff a k (fun i ↦ X (gridStage M (r i)) ω)
    let D_cont : Ω₀ → ℝ := fun ω ↦
      f (γ ω t) - f (γ ω s) - ∫ u in (s : ℝ)..(t : ℝ), L f (γ ω u.toNNReal)
    let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
    ∀ {C₀ K_L : ℝ}, (∀ x, |f x| ≤ C₀) → 0 ≤ K_L → (∀ x, |L f x| ≤ K_L) →
      Continuous (L f) →
      |∫ ω, (F_cont ω - F_disc ω) * D_cont ω ∂P₀| ≤
        (2 * C₀ + K_L * ((t : ℝ) - (s : ℝ))) * ((k : ℝ) + 1) * (m : ℝ) * (B₀ + 2) /
          Real.sqrt (M : ℝ) := by
  intro L γ X F_cont F_disc D_cont B₀ C₀ K_L hC₀ hK_L_nn hK_L hL_cont
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqM_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) :=
    (Real.sqrt_le_sqrt (le_self_pow₀ (by exact_mod_cast hM) (by norm_num))).trans_eq
      (Real.sqrt_sq hM_pos.le)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  let C_D : ℝ := 2 * C₀ + K_L * ((t : ℝ) - (s : ℝ))
  have hC_D_nn : 0 ≤ C_D := by
    have h0 : 0 ≤ |f 0| := abs_nonneg _
    have hC₀_nn : 0 ≤ C₀ := h0.trans (hC₀ 0)
    have hsub : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hst_coe
    positivity
  have hc₀_meas' : Measurable c₀ := hc₀_meas.mono (ℱ₀.le 0) le_rfl
  have hη_meas' (j : ℕ) : Measurable (η j) := (hη_meas j).mono (ℱ₀.le (j + 1)) le_rfl
  have hγ_meas : Measurable γ := measurable_polygonalDiffPath_clamped πPlus πMinus V M
    hc₀_meas' hη_meas'
  have hX_meas' (j : ℕ) : Measurable (X j) :=
    (measurable_clampedDiscreteDiffChain ℱ₀ πPlus πMinus V M hc₀_meas hη_meas j).mono
      (ℱ₀.le j) le_rfl
  have hexp_abs (u : ℝ≥0) :
      Integrable (fun ω ↦ |γ ω u - X (gridStage M u) ω|) P₀ ∧
      ∫ ω, |γ ω u - X (gridStage M u) ω| ∂P₀ ≤ (B₀ + 2) / Real.sqrt (M : ℝ) := by
    have hmeas_diff : Measurable (fun ω ↦ |γ ω u - X (gridStage M u) ω|) :=
      (((ContinuousMap.measurable_eval u).comp hγ_meas).sub (hX_meas' _)).norm
    obtain ⟨hη_int1, hη_le2⟩ := integral_abs_le_two_of_memLp_four
      (hη_mem4 (gridStage M u)) (hη_var (gridStage M u))
    have hpt : ∀ ω, |γ ω u - X (gridStage M u) ω| ≤
        (1 / (M : ℝ)) * B₀ + (1 / Real.sqrt (M : ℝ)) * |η (gridStage M u) ω| := fun ω ↦ by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact dist_clampedStep_polygonalDiffPath_clamped_le πPlus πMinus V M
        (fun l ↦ η l ω) (c₀ ω) u
    have hint_dom : Integrable (fun ω ↦ (1 / (M : ℝ)) * B₀ +
        (1 / Real.sqrt (M : ℝ)) * |η (gridStage M u) ω|) P₀ :=
      (integrable_const _).add (hη_int1.const_mul _)
    have hint_diff : Integrable (fun ω ↦ |γ ω u - X (gridStage M u) ω|) P₀ :=
      hint_dom.mono' hmeas_diff.aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt ω)
    refine ⟨hint_diff, ?_⟩
    calc ∫ ω, |γ ω u - X (gridStage M u) ω| ∂P₀
        ≤ ∫ ω, ((1 / (M : ℝ)) * B₀ +
            (1 / Real.sqrt (M : ℝ)) * |η (gridStage M u) ω|) ∂P₀ :=
          integral_mono hint_diff hint_dom hpt
      _ = (1 / (M : ℝ)) * B₀ + (1 / Real.sqrt (M : ℝ)) * ∫ ω, |η (gridStage M u) ω| ∂P₀ := by
          rw [integral_add (integrable_const _) (hη_int1.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ (1 / Real.sqrt (M : ℝ)) * B₀ + (1 / Real.sqrt (M : ℝ)) * 2 :=
          add_le_add (mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le hsqM_pos hsqM_le) hB₀_nn)
            (mul_le_mul_of_nonneg_left hη_le2 (by positivity))
      _ = (B₀ + 2) / Real.sqrt (M : ℝ) := by ring
  have hF_cont_meas : Measurable F_cont := (pastIioCutoff_continuous a k).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (ContinuousMap.measurable_eval (r i)).comp hγ_meas)
  have hF_disc_meas : Measurable F_disc := (pastIioCutoff_continuous a k).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ hX_meas' (gridStage M (r i)))
  have hD_cont_meas : Measurable D_cont :=
    (continuous_dynkinDiff_path hf.isContDiffTwoBounded.continuous hL_cont hK_L s t).measurable.comp
      hγ_meas
  have hD_cont_bd : ∀ ω, |D_cont ω| ≤ C_D := fun ω ↦
    abs_sub_sub_intervalIntegral_le hst_coe hC₀ (fun u ↦ hK_L (γ ω u.toNNReal)) (γ ω s) (γ ω t)
  have hFC_DC_int : Integrable (fun ω ↦ F_cont ω * D_cont ω) P₀ :=
    Integrable.of_bound (hF_cont_meas.mul hD_cont_meas).aestronglyMeasurable C_D
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
        exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
          (abs_nonneg _)).trans_eq (one_mul _)).trans (hD_cont_bd ω))
  have hFD_DC_int : Integrable (fun ω ↦ F_disc ω * D_cont ω) P₀ :=
    Integrable.of_bound (hF_disc_meas.mul hD_cont_meas).aestronglyMeasurable C_D
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
        exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
          (abs_nonneg _)).trans_eq (one_mul _)).trans (hD_cont_bd ω))
  have hdom_sum : Integrable (fun ω ↦ C_D * ((k : ℝ) + 1) *
      ∑ i : Fin m, |γ ω (r i) - X (gridStage M (r i)) ω|) P₀ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hexp_abs (r i)).1).const_mul
      (C_D * ((k : ℝ) + 1))
  have hint_l : Integrable (fun ω ↦ (F_cont ω - F_disc ω) * D_cont ω) P₀ :=
    (hFC_DC_int.sub hFD_DC_int).congr (.of_forall fun ω ↦ by dsimp; ring)
  calc |∫ ω, (F_cont ω - F_disc ω) * D_cont ω ∂P₀|
      ≤ ∫ ω, |(F_cont ω - F_disc ω) * D_cont ω| ∂P₀ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, C_D * ((k : ℝ) + 1) *
          ∑ i : Fin m, |γ ω (r i) - X (gridStage M (r i)) ω| ∂P₀ := by
        refine integral_mono hint_l.norm hdom_sum fun ω ↦ ?_
        rw [abs_mul, mul_assoc C_D]
        exact (mul_le_mul (pastIioCutoff_sub_le a k _ _) (hD_cont_bd ω)
          (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ C_D)
    _ = C_D * ((k : ℝ) + 1) * ∑ i : Fin m, ∫ ω, |γ ω (r i) - X (gridStage M (r i)) ω| ∂P₀ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hexp_abs (r i)).1]
    _ ≤ C_D * ((k : ℝ) + 1) * ∑ _ : Fin m, (B₀ + 2) / Real.sqrt (M : ℝ) := by
        gcongr with i _; exact (hexp_abs (r i)).2
    _ = C_D * ((k : ℝ) + 1) * (m : ℝ) * (B₀ + 2) / Real.sqrt (M : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma clamped_pastIio_piece2 {πPlus πMinus V : ℝ}
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (ℱ₀ : Filtration ℕ mΩ₀) (M : ℕ) (hM : 1 ≤ M)
    (c₀ : Ω₀ → ℝ) (hc₀_meas : Measurable[ℱ₀ 0] c₀)
    (η : ℕ → Ω₀ → ℝ) (hη_meas : ∀ j, Measurable[ℱ₀ (j + 1)] (η j))
    (hη_var : ∀ k, ∫ ω, η k ω ^ 2 ∂P₀ = 1) (hη_mem4 : ∀ k, MemLp (η k) 4 P₀)
    {f : ℝ → ℝ} (hf : IsContDiffThreeBounded f) {s t : ℝ≥0} (hst : s ≤ t)
    {m : ℕ} (r : Fin m → ℝ≥0) (a : Fin m → ℝ) (k : ℕ) :
    let L := ProbabilityTheory.itoGenerator (-clampedBinaryDrift πPlus πMinus V)
      (clampedBinaryDiffCoeff πPlus πMinus V)
    let γ : Ω₀ → C(ℝ≥0, ℝ) := fun ω ↦
      polygonalDiffPath_clamped πPlus πMinus V M (fun j ↦ η j ω) (c₀ ω)
    let X : ℕ → Ω₀ → ℝ := fun j ω ↦
      clampedDiscreteDiffChain πPlus πMinus V M (fun l ↦ η l ω) (c₀ ω) j
    let F_disc : Ω₀ → ℝ := fun ω ↦ pastIioCutoff a k (fun i ↦ X (gridStage M (r i)) ω)
    let D_cont : Ω₀ → ℝ := fun ω ↦
      f (γ ω t) - f (γ ω s) - ∫ u in (s : ℝ)..(t : ℝ), L f (γ ω u.toNNReal)
    let D_disc : Ω₀ → ℝ := fun ω ↦
      f (X (gridStage M t) ω) - f (X (gridStage M s) ω) -
        (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico (gridStage M s) (gridStage M t), L f (X j ω)
    let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
    ∀ {C₀ C₁ K_L L_L : ℝ}, (∀ x, |f x| ≤ C₀) → (∀ x, |deriv f x| ≤ C₁) →
      0 ≤ K_L → (∀ x, |L f x| ≤ K_L) → 0 ≤ L_L →
      (∀ x y : ℝ, |L f x - L f y| ≤ L_L * |x - y|) → Continuous (L f) →
      |∫ ω, F_disc ω * (D_cont ω - D_disc ω) ∂P₀| ≤
        ((2 * C₁ + L_L * ((t : ℝ) - (s : ℝ))) * (B₀ + 2) + 2 * K_L) / Real.sqrt (M : ℝ) := by
  intro L γ X F_disc D_cont D_disc B₀ C₀ C₁ K_L L_L hC₀ hC₁ hK_L_nn hK_L hL_L_nn hL_L hL_cont
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqM_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) :=
    (Real.sqrt_le_sqrt (le_self_pow₀ (by exact_mod_cast hM) (by norm_num))).trans_eq
      (Real.sqrt_sq hM_pos.le)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0)
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hf_lip : ∀ x y : ℝ, |f x - f y| ≤ C₁ * |x - y| := fun x y ↦ by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦
        (hf.isContDiffTwoBounded.isContDiffOneBounded.contDiff.differentiable one_ne_zero z)
          |>.hasDerivAt.hasDerivWithinAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hC₁ z) (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using hmvt
  let ks : ℕ := gridStage M s
  let kt : ℕ := gridStage M t
  have hks_le_kt : ks ≤ kt := gridStage_mono M hst
  have hc₀_meas' : Measurable c₀ := hc₀_meas.mono (ℱ₀.le 0) le_rfl
  have hη_meas' (j : ℕ) : Measurable (η j) := (hη_meas j).mono (ℱ₀.le (j + 1)) le_rfl
  have hγ_meas : Measurable γ := measurable_polygonalDiffPath_clamped πPlus πMinus V M
    hc₀_meas' hη_meas'
  have hX_meas' (j : ℕ) : Measurable (X j) :=
    (measurable_clampedDiscreteDiffChain ℱ₀ πPlus πMinus V M hc₀_meas hη_meas j).mono
      (ℱ₀.le j) le_rfl
  have hexp_abs (u : ℝ≥0) :
      Integrable (fun ω ↦ |γ ω u - X (gridStage M u) ω|) P₀ ∧
      ∫ ω, |γ ω u - X (gridStage M u) ω| ∂P₀ ≤ (B₀ + 2) / Real.sqrt (M : ℝ) := by
    have hmeas_diff : Measurable (fun ω ↦ |γ ω u - X (gridStage M u) ω|) :=
      (((ContinuousMap.measurable_eval u).comp hγ_meas).sub (hX_meas' _)).norm
    obtain ⟨hη_int1, hη_le2⟩ := integral_abs_le_two_of_memLp_four
      (hη_mem4 (gridStage M u)) (hη_var (gridStage M u))
    have hpt : ∀ ω, |γ ω u - X (gridStage M u) ω| ≤
        (1 / (M : ℝ)) * B₀ + (1 / Real.sqrt (M : ℝ)) * |η (gridStage M u) ω| := fun ω ↦ by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact dist_clampedStep_polygonalDiffPath_clamped_le πPlus πMinus V M
        (fun l ↦ η l ω) (c₀ ω) u
    have hint_dom : Integrable (fun ω ↦ (1 / (M : ℝ)) * B₀ +
        (1 / Real.sqrt (M : ℝ)) * |η (gridStage M u) ω|) P₀ :=
      (integrable_const _).add (hη_int1.const_mul _)
    have hint_diff : Integrable (fun ω ↦ |γ ω u - X (gridStage M u) ω|) P₀ :=
      hint_dom.mono' hmeas_diff.aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt ω)
    refine ⟨hint_diff, ?_⟩
    calc ∫ ω, |γ ω u - X (gridStage M u) ω| ∂P₀
        ≤ ∫ ω, ((1 / (M : ℝ)) * B₀ +
            (1 / Real.sqrt (M : ℝ)) * |η (gridStage M u) ω|) ∂P₀ :=
          integral_mono hint_diff hint_dom hpt
      _ = (1 / (M : ℝ)) * B₀ + (1 / Real.sqrt (M : ℝ)) * ∫ ω, |η (gridStage M u) ω| ∂P₀ := by
          rw [integral_add (integrable_const _) (hη_int1.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ (1 / Real.sqrt (M : ℝ)) * B₀ + (1 / Real.sqrt (M : ℝ)) * 2 :=
          add_le_add (mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le hsqM_pos hsqM_le) hB₀_nn)
            (mul_le_mul_of_nonneg_left hη_le2 (by positivity))
      _ = (B₀ + 2) / Real.sqrt (M : ℝ) := by ring
  have hF_disc_meas : Measurable F_disc := (pastIioCutoff_continuous a k).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ hX_meas' (gridStage M (r i)))
  have hD_cont_meas : Measurable D_cont :=
    (continuous_dynkinDiff_path hf.isContDiffTwoBounded.continuous hL_cont hK_L s t).measurable.comp
      hγ_meas
  have hD_disc_meas : Measurable D_disc :=
    ((hf.isContDiffTwoBounded.continuous.measurable.comp (hX_meas' kt)).sub
      (hf.isContDiffTwoBounded.continuous.measurable.comp (hX_meas' ks))).sub
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        hL_cont.measurable.comp (hX_meas' j)))
  have hD_cont_bd : ∀ ω, |D_cont ω| ≤ 2 * C₀ + K_L * ((t : ℝ) - (s : ℝ)) := fun ω ↦ by
    have h1 : |f (γ ω t) - f (γ ω s)| ≤ 2 * C₀ := by
      linarith [abs_sub (f (γ ω t)) (f (γ ω s)), hC₀ (γ ω t), hC₀ (γ ω s)]
    have h2 : |∫ u in (s : ℝ)..(t : ℝ), L f (γ ω u.toNNReal)| ≤
        K_L * ((t : ℝ) - (s : ℝ)) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst_coe)] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
          (C := K_L) (f := fun u ↦ L f (γ ω u.toNNReal)) fun _ _ ↦ by
            rw [Real.norm_eq_abs]; exact hK_L _
    linarith [abs_sub (f (γ ω t) - f (γ ω s)) (∫ u in (s : ℝ)..(t : ℝ), L f (γ ω u.toNNReal))]
  have hD_disc_bd : ∀ ω, |D_disc ω| ≤ 2 * C₀ + K_L * (t : ℝ) := fun ω ↦ by
    have h1 : |f (X kt ω) - f (X ks ω)| ≤ 2 * C₀ := by
      linarith [abs_sub (f (X kt ω)) (f (X ks ω)), hC₀ (X kt ω), hC₀ (X ks ω)]
    have hcard : ((kt - ks : ℕ) : ℝ) / (M : ℝ) ≤ (t : ℝ) := by
      have hkt : (kt : ℝ) ≤ (M : ℝ) * (t : ℝ) := by
        dsimp [kt]; exact Nat.floor_le (by positivity)
      have hsub : ((kt - ks : ℕ) : ℝ) ≤ (kt : ℝ) := by exact_mod_cast Nat.sub_le kt ks
      exact (div_le_iff₀ hM_pos).mpr (hsub.trans (by linarith))
    have h2 : |(1 / (M : ℝ)) * ∑ j ∈ Finset.Ico ks kt, L f (X j ω)| ≤ K_L * (t : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))]
      have hs_le : |∑ j ∈ Finset.Ico ks kt, L f (X j ω)| ≤ ((kt - ks : ℕ) : ℝ) * K_L := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ Finset.Ico ks kt, |L f (X j ω)|
            ≤ ∑ _ ∈ Finset.Ico ks kt, K_L := Finset.sum_le_sum fun _ _ ↦ hK_L _
          _ = ((kt - ks : ℕ) : ℝ) * K_L := by simp [Nat.card_Ico]
      calc (1 / (M : ℝ)) * |∑ j ∈ Finset.Ico ks kt, L f (X j ω)|
          ≤ (1 / (M : ℝ)) * (((kt - ks : ℕ) : ℝ) * K_L) :=
            mul_le_mul_of_nonneg_left hs_le (by positivity)
        _ = (((kt - ks : ℕ) : ℝ) / (M : ℝ)) * K_L := by ring
        _ ≤ (t : ℝ) * K_L := mul_le_mul_of_nonneg_right hcard hK_L_nn
        _ = K_L * (t : ℝ) := by ring
    linarith [abs_sub (f (X kt ω) - f (X ks ω))
      ((1 / (M : ℝ)) * ∑ j ∈ Finset.Ico ks kt, L f (X j ω))]
  have hFD_DC_int : Integrable (fun ω ↦ F_disc ω * D_cont ω) P₀ :=
    Integrable.of_bound (hF_disc_meas.mul hD_cont_meas).aestronglyMeasurable
      (2 * C₀ + K_L * ((t : ℝ) - (s : ℝ))) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
        exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
          (abs_nonneg _)).trans_eq (one_mul _)).trans (hD_cont_bd ω))
  have hFD_DD_int : Integrable (fun ω ↦ F_disc ω * D_disc ω) P₀ :=
    Integrable.of_bound (hF_disc_meas.mul hD_disc_meas).aestronglyMeasurable
      (2 * C₀ + K_L * (t : ℝ)) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
        exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
          (abs_nonneg _)).trans_eq (one_mul _)).trans (hD_disc_bd ω))
  let μI : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hX_joint : Measurable (fun p : Ω₀ × ℝ ↦ X (gridStage M p.2.toNNReal) p.1) := by
    have hstep1 : Measurable (fun q : ℕ × Ω₀ ↦ X q.1 q.2) := fun U hU ↦ by
      rw [show (fun q : ℕ × Ω₀ ↦ X q.1 q.2) ⁻¹' U = ⋃ j : ℕ, ({j} : Set ℕ) ×ˢ (X j ⁻¹' U)
        from by ext ⟨j, ω⟩; simp]
      exact MeasurableSet.iUnion fun j ↦ (measurableSet_singleton j).prod (hX_meas' j hU)
    have hgrid : Measurable (fun p : Ω₀ × ℝ ↦ gridStage M p.2.toNNReal) := by
      simp_rw [gridStage_apply]
      exact (measurable_const.mul (NNReal.continuous_coe.measurable.comp
        (continuous_real_toNNReal.measurable.comp measurable_snd))).nat_floor
    exact hstep1.comp (hgrid.prodMk measurable_fst)
  have hγ_joint : Measurable (fun p : Ω₀ × ℝ ↦ γ p.1 p.2.toNNReal) :=
    continuous_eval.measurable.comp
      ((hγ_meas.comp measurable_fst).prodMk (continuous_real_toNNReal.measurable.comp
        measurable_snd))
  have hX_ii : ∀ ω (a₀ b₀ : ℝ), IntervalIntegrable
      (fun u : ℝ ↦ L f (X (gridStage M u.toNNReal) ω)) volume a₀ b₀ := fun ω a₀ b₀ ↦ by
    have hm : Measurable (fun u : ℝ ↦ L f (X (gridStage M u.toNNReal) ω)) :=
      hL_cont.measurable.comp (hX_joint.comp
        ((measurable_const : Measurable (fun _ : ℝ ↦ ω)).prodMk measurable_id))
    exact intervalIntegrable_iff.mpr (IntegrableOn.of_bound
      (by dsimp [Set.uIoc]; exact measure_Ioc_lt_top) hm.aestronglyMeasurable K_L
      (.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hK_L _))
  have hγ_ii : ∀ ω (a₀ b₀ : ℝ), IntervalIntegrable
      (fun u : ℝ ↦ L f (γ ω u.toNNReal)) volume a₀ b₀ := fun ω a₀ b₀ ↦
    (hL_cont.comp ((γ ω).continuous.comp continuous_real_toNNReal)).intervalIntegrable a₀ b₀
  have h_riem : ∀ ω, (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico ks kt, L f (X j ω) =
      ∫ u in (gridTime M s)..(gridTime M t), L f (X (gridStage M u.toNNReal) ω) := fun ω ↦ by
    rw [← intervalIntegral.integral_interval_sub_left (hX_ii ω 0 _) (hX_ii ω 0 _),
      integral_gridTime_discreteGenerator (fun _ c ↦ L f c) X M f t ω,
      integral_gridTime_discreteGenerator (fun _ c ↦ L f c) X M f s ω,
      ← mul_sub, ← Finset.sum_range_add_sum_Ico (fun j ↦ L f (X j ω)) hks_le_kt,
      add_sub_cancel_left]
  have hint_diff_split : ∀ ω,
      (∫ u in (s : ℝ)..(t : ℝ), L f (γ ω u.toNNReal)) -
        ∫ u in (gridTime M s)..(gridTime M t), L f (X (gridStage M u.toNNReal) ω) =
      (∫ u in (s : ℝ)..(t : ℝ),
          (L f (γ ω u.toNNReal) - L f (X (gridStage M u.toNNReal) ω))) +
        (∫ u in (gridTime M t)..(t : ℝ), L f (X (gridStage M u.toNNReal) ω)) -
        (∫ u in (gridTime M s)..(s : ℝ), L f (X (gridStage M u.toNNReal) ω)) := fun ω ↦ by
    rw [intervalIntegral.integral_sub (hγ_ii ω s t) (hX_ii ω s t)]
    have h1 : (∫ u in (gridTime M s)..(s : ℝ), L f (X (gridStage M u.toNNReal) ω)) +
        (∫ u in (s : ℝ)..(t : ℝ), L f (X (gridStage M u.toNNReal) ω)) =
        ∫ u in (gridTime M s)..(t : ℝ), L f (X (gridStage M u.toNNReal) ω) :=
      intervalIntegral.integral_add_adjacent_intervals (hX_ii ω _ _) (hX_ii ω _ _)
    have h2 : (∫ u in (gridTime M s)..(gridTime M t), L f (X (gridStage M u.toNNReal) ω)) +
        (∫ u in (gridTime M t)..(t : ℝ), L f (X (gridStage M u.toNNReal) ω)) =
        ∫ u in (gridTime M s)..(t : ℝ), L f (X (gridStage M u.toNNReal) ω) :=
      intervalIntegral.integral_add_adjacent_intervals (hX_ii ω _ _) (hX_ii ω _ _)
    linarith
  have herr_int : Integrable
      (fun p : Ω₀ × ℝ ↦ L_L * |γ p.1 p.2.toNNReal - X (gridStage M p.2.toNNReal) p.1|)
      (P₀.prod μI) := by
    have hmeas_err : StronglyMeasurable
        (fun p : Ω₀ × ℝ ↦ L_L * |γ p.1 p.2.toNNReal - X (gridStage M p.2.toNNReal) p.1|) :=
      (measurable_const.mul (hγ_joint.sub hX_joint).norm).stronglyMeasurable
    have hsum_int : Integrable (fun ω : Ω₀ ↦ L_L * ((1 / (M : ℝ)) * B₀ +
        (1 / Real.sqrt (M : ℝ)) * ∑ j ∈ Finset.range (kt + 1), |η j ω|)) P₀ :=
      ((integrable_const ((1 / (M : ℝ)) * B₀)).add
        ((integrable_finsetSum (Finset.range (kt + 1)) fun j _ ↦
          (integral_abs_le_two_of_memLp_four (hη_mem4 j) (hη_var j)).1).const_mul
          (1 / Real.sqrt (M : ℝ)))).const_mul L_L
    refine (hsum_int.comp_fst (ν := μI)).mono' hmeas_err.aestronglyMeasurable ?_
    have hmem_Ioc : ∀ᵐ p : Ω₀ × ℝ ∂(P₀.prod μI), p.2 ∈ Set.Ioc (s : ℝ) (t : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem_Ioc] with ⟨ω, u⟩ hu
    have hu_le : gridStage M u.toNNReal ≤ kt :=
      gridStage_mono M (Real.toNNReal_le_iff_le_coe.mpr hu.2)
    have hη_le : |η (gridStage M u.toNNReal) ω| ≤ ∑ j ∈ Finset.range (kt + 1), |η j ω| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (η j ω))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hu_le))
    have hpt := dist_clampedStep_polygonalDiffPath_clamped_le πPlus πMinus V M
      (fun l ↦ η l ω) (c₀ ω) u.toNNReal
    rw [Real.dist_eq, abs_sub_comm] at hpt
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hL_L_nn, abs_abs]
    exact mul_le_mul_of_nonneg_left (hpt.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hη_le (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (M : ℝ)))))
      hL_L_nn
  have hswap_bound : (∫ ω, (∫ u in (s : ℝ)..(t : ℝ),
      L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω|) ∂P₀) ≤
      L_L * ((t : ℝ) - (s : ℝ)) * (B₀ + 2) / Real.sqrt (M : ℝ) := by
    simp_rw [intervalIntegral.integral_of_le hst_coe]
    rw [integral_integral_swap herr_int]
    have hu_bd : ∀ u : ℝ, ∫ ω, L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω| ∂P₀ ≤
        L_L * ((B₀ + 2) / Real.sqrt (M : ℝ)) := fun u ↦ by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hexp_abs u.toNNReal).2 hL_L_nn
    have hmeas_inner : Integrable (fun u : ℝ ↦
        ∫ ω, L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω| ∂P₀) μI :=
      herr_int.integral_prod_right
    calc ∫ u, (∫ ω, L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω| ∂P₀) ∂μI
        ≤ ∫ _ : ℝ, L_L * ((B₀ + 2) / Real.sqrt (M : ℝ)) ∂μI :=
          integral_mono hmeas_inner (integrable_const _) hu_bd
      _ = ((t : ℝ) - (s : ℝ)) * (L_L * ((B₀ + 2) / Real.sqrt (M : ℝ))) := by
          rw [integral_const, smul_eq_mul, Measure.real_def]
          dsimp only [μI]
          rw [Measure.restrict_apply_univ, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hst_coe)]
      _ = L_L * ((t : ℝ) - (s : ℝ)) * (B₀ + 2) / Real.sqrt (M : ℝ) := by ring
  have hint_st : Integrable (fun ω ↦
      ∫ u in (s : ℝ)..(t : ℝ), L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω|) P₀ :=
    (herr_int.integral_prod_left).congr (.of_forall fun ω ↦
      (intervalIntegral.integral_of_le hst_coe).symm)
  have hint_D : Integrable (fun ω ↦ F_disc ω * (D_cont ω - D_disc ω)) P₀ :=
    (hFD_DC_int.sub hFD_DD_int).congr (.of_forall fun ω ↦ by dsimp; ring)
  have hstrip_bd : ∀ (r₀ : ℝ≥0) (ω : Ω₀),
      |∫ u in (gridTime M r₀)..(r₀ : ℝ), L f (X (gridStage M u.toNNReal) ω)| ≤
        K_L / Real.sqrt (M : ℝ) := fun r₀ ω ↦ by
    have hgap : |(r₀ : ℝ) - gridTime M r₀| ≤ 1 / Real.sqrt (M : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (gridTime_le M r₀))]
      exact (sub_gridTime_lt hM r₀).le.trans (one_div_le_one_div_of_le hsqM_pos hsqM_le)
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := gridTime M r₀)
      (b := (r₀ : ℝ)) (C := K_L) (f := fun u ↦ L f (X (gridStage M u.toNNReal) ω))
      fun _ _ ↦ by rw [Real.norm_eq_abs]; exact hK_L _
    rw [Real.norm_eq_abs] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_left hgap hK_L_nn).trans_eq (by ring))
  have hpt_diff : ∀ ω, |F_disc ω * (D_cont ω - D_disc ω)| ≤
      C₁ * |γ ω t - X kt ω| + C₁ * |γ ω s - X ks ω| +
        (∫ u in (s : ℝ)..(t : ℝ), L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω|) +
        2 * K_L / Real.sqrt (M : ℝ) := fun ω ↦ by
    rw [abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
    have h1 : |D_cont ω - D_disc ω| ≤ |f (γ ω t) - f (X kt ω)| + |f (γ ω s) - f (X ks ω)| +
        |(∫ u in (s : ℝ)..(t : ℝ), L f (γ ω u.toNNReal)) -
          (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico ks kt, L f (X j ω)| := by
      rw [show D_cont ω - D_disc ω = (f (γ ω t) - f (X kt ω)) - (f (γ ω s) - f (X ks ω)) -
        ((∫ u in (s : ℝ)..(t : ℝ), L f (γ ω u.toNNReal)) -
          (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico ks kt, L f (X j ω)) from by
            dsimp only [D_cont, D_disc, ks, kt]; ring]
      linarith [abs_sub ((f (γ ω t) - f (X kt ω)) - (f (γ ω s) - f (X ks ω)))
        ((∫ u in (s : ℝ)..(t : ℝ), L f (γ ω u.toNNReal)) -
          (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico ks kt, L f (X j ω)),
        abs_sub (f (γ ω t) - f (X kt ω)) (f (γ ω s) - f (X ks ω))]
    have hint_ii_err : IntervalIntegrable (fun u : ℝ ↦
        L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω|) volume (s : ℝ) (t : ℝ) := by
      have hcont_g : Continuous (fun u : ℝ ↦ γ ω u.toNNReal) :=
        (γ ω).continuous.comp continuous_real_toNNReal
      obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hcont_g.continuousOn (s := Set.Icc (s : ℝ) (t : ℝ)))
      let BX : ℝ := ∑ j ∈ Finset.range (kt + 1), |X j ω|
      have hmeas_err : AEStronglyMeasurable (fun u : ℝ ↦
          L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω|)
          (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))) :=
        (measurable_const.mul ((hγ_joint.comp (measurable_const.prodMk measurable_id)).sub
          (hX_joint.comp (measurable_const.prodMk measurable_id))).norm).aestronglyMeasurable
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hst_coe).mpr
        (IntegrableOn.of_bound measure_Ioc_lt_top hmeas_err (L_L * (Cg + BX))
          ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun u hu ↦ ?_)))
      have hu_icc : u ∈ Set.Icc (s : ℝ) (t : ℝ) := ⟨hu.1.le, hu.2⟩
      have hu_le : gridStage M u.toNNReal ≤ kt :=
        gridStage_mono M (Real.toNNReal_le_iff_le_coe.mpr hu.2)
      have hX_le : |X (gridStage M u.toNNReal) ω| ≤ BX :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (X j ω))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hu_le))
      have hCg_u : |γ ω u.toNNReal| ≤ Cg := by simpa [Real.norm_eq_abs] using hCg u hu_icc
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hL_L_nn, abs_abs]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hCg_u hX_le)) hL_L_nn
    have hint_diff : |(∫ u in (s : ℝ)..(t : ℝ), L f (γ ω u.toNNReal)) -
        (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico ks kt, L f (X j ω)| ≤
        (∫ u in (s : ℝ)..(t : ℝ), L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω|) +
        2 * K_L / Real.sqrt (M : ℝ) := by
      rw [h_riem ω, hint_diff_split ω]
      have hsub_int : |∫ u in (s : ℝ)..(t : ℝ),
          (L f (γ ω u.toNNReal) - L f (X (gridStage M u.toNNReal) ω))| ≤
          ∫ u in (s : ℝ)..(t : ℝ), L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω| := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm hst_coe).trans ?_
        exact intervalIntegral.integral_mono_on hst_coe
          ((hγ_ii ω s t).sub (hX_ii ω s t)).norm hint_ii_err fun u _ ↦ by
            simpa [Real.norm_eq_abs] using hL_L (γ ω u.toNNReal) (X (gridStage M u.toNNReal) ω)
      have htri := abs_sub ((∫ u in (s : ℝ)..(t : ℝ),
          (L f (γ ω u.toNNReal) - L f (X (gridStage M u.toNNReal) ω))) +
          (∫ u in (gridTime M t)..(t : ℝ), L f (X (gridStage M u.toNNReal) ω)))
        (∫ u in (gridTime M s)..(s : ℝ), L f (X (gridStage M u.toNNReal) ω))
      have htri2 := abs_add_le (∫ u in (s : ℝ)..(t : ℝ),
          (L f (γ ω u.toNNReal) - L f (X (gridStage M u.toNNReal) ω)))
        (∫ u in (gridTime M t)..(t : ℝ), L f (X (gridStage M u.toNNReal) ω))
      linarith [hstrip_bd t ω, hstrip_bd s ω, show (2 : ℝ) * K_L / Real.sqrt (M : ℝ) =
        K_L / Real.sqrt (M : ℝ) + K_L / Real.sqrt (M : ℝ) from by ring]
    exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
      (abs_nonneg _)).trans_eq (one_mul _)).trans
      (by linarith [h1, hf_lip (γ ω t) (X kt ω), hf_lip (γ ω s) (X ks ω), hint_diff])
  have hint_rhs : Integrable (fun ω ↦
      C₁ * |γ ω t - X kt ω| + C₁ * |γ ω s - X ks ω| +
        (∫ u in (s : ℝ)..(t : ℝ), L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω|) +
        2 * K_L / Real.sqrt (M : ℝ)) P₀ :=
    ((((hexp_abs t).1.const_mul C₁).add ((hexp_abs s).1.const_mul C₁)).add hint_st).add
      (integrable_const _)
  calc |∫ ω, F_disc ω * (D_cont ω - D_disc ω) ∂P₀|
      ≤ ∫ ω, |F_disc ω * (D_cont ω - D_disc ω)| ∂P₀ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (C₁ * |γ ω t - X kt ω| + C₁ * |γ ω s - X ks ω| +
          (∫ u in (s : ℝ)..(t : ℝ), L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω|) +
          2 * K_L / Real.sqrt (M : ℝ)) ∂P₀ := integral_mono hint_D.norm hint_rhs hpt_diff
    _ = C₁ * ∫ ω, |γ ω t - X kt ω| ∂P₀ + C₁ * ∫ ω, |γ ω s - X ks ω| ∂P₀ +
          (∫ ω, (∫ u in (s : ℝ)..(t : ℝ),
            L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω|) ∂P₀) +
          2 * K_L / Real.sqrt (M : ℝ) := by
        have hi1 : Integrable (fun ω ↦ C₁ * |γ ω t - X kt ω| + C₁ * |γ ω s - X ks ω|) P₀ :=
          ((hexp_abs t).1.const_mul C₁).add ((hexp_abs s).1.const_mul C₁)
        have hi2 : Integrable (fun ω ↦
            (C₁ * |γ ω t - X kt ω| + C₁ * |γ ω s - X ks ω|) +
            (∫ u in (s : ℝ)..(t : ℝ),
              L_L * |γ ω u.toNNReal - X (gridStage M u.toNNReal) ω|)) P₀ :=
          hi1.add hint_st
        rw [integral_add hi2 (integrable_const _), integral_add hi1 hint_st,
          integral_add ((hexp_abs t).1.const_mul C₁) ((hexp_abs s).1.const_mul C₁),
          integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ C₁ * ((B₀ + 2) / Real.sqrt (M : ℝ)) + C₁ * ((B₀ + 2) / Real.sqrt (M : ℝ)) +
          L_L * ((t : ℝ) - (s : ℝ)) * (B₀ + 2) / Real.sqrt (M : ℝ) +
          2 * K_L / Real.sqrt (M : ℝ) := by
        gcongr
        · exact (hexp_abs t).2
        · exact (hexp_abs s).2
    _ = ((2 * C₁ + L_L * ((t : ℝ) - (s : ℝ))) * (B₀ + 2) + 2 * K_L) / Real.sqrt (M : ℝ) := by ring

private lemma clamped_pastIio_piece3 {πPlus πMinus V M₄ : ℝ}
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (ℱ₀ : Filtration ℕ mΩ₀) (M : ℕ) (hM : 1 ≤ M)
    (c₀ : Ω₀ → ℝ) (hc₀_meas : Measurable[ℱ₀ 0] c₀)
    (η : ℕ → Ω₀ → ℝ) (hη_meas : ∀ j, Measurable[ℱ₀ (j + 1)] (η j))
    (hη_indep : ∀ k, Indep (MeasurableSpace.comap (η k) inferInstance) (ℱ₀ k) P₀)
    (hη_mean : ∀ k, ∫ ω, η k ω ∂P₀ = 0) (hη_var : ∀ k, ∫ ω, η k ω ^ 2 ∂P₀ = 1)
    (hη_mem4 : ∀ k, MemLp (η k) 4 P₀) (hη_m4 : ∀ k, ∫ ω, η k ω ^ 4 ∂P₀ ≤ M₄)
    {f : ℝ → ℝ} (hf : IsContDiffThreeBounded f) {s t : ℝ≥0} (hst : s ≤ t)
    {m : ℕ} (r : Fin m → ℝ≥0) (hr : ∀ i, r i ≤ s) (a : Fin m → ℝ) (k : ℕ) :
    let L := ProbabilityTheory.itoGenerator (-clampedBinaryDrift πPlus πMinus V)
      (clampedBinaryDiffCoeff πPlus πMinus V)
    let X : ℕ → Ω₀ → ℝ := fun j ω ↦
      clampedDiscreteDiffChain πPlus πMinus V M (fun l ↦ η l ω) (c₀ ω) j
    let F_disc : Ω₀ → ℝ := fun ω ↦ pastIioCutoff a k (fun i ↦ X (gridStage M (r i)) ω)
    let D_disc : Ω₀ → ℝ := fun ω ↦
      f (X (gridStage M t) ω) - f (X (gridStage M s) ω) -
        (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico (gridStage M s) (gridStage M t), L f (X j ω)
    let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
    let C_err : ℝ → ℝ → ℝ := fun C₂ C₃ ↦
      (1 / 2 : ℝ) * B₀ ^ 2 * C₂ + 2 * C₃ * (B₀ ^ 3 + (1 + M₄))
    ∀ {C₀ C₂ C₃ K_L : ℝ}, (∀ x, |f x| ≤ C₀) → (∀ x, |deriv (deriv f) x| ≤ C₂) →
      (∀ x, |deriv (deriv (deriv f)) x| ≤ C₃) → (∀ x, |L f x| ≤ K_L) → Continuous (L f) →
      |∫ ω, F_disc ω * D_disc ω ∂P₀| ≤ (t : ℝ) * C_err C₂ C₃ / Real.sqrt (M : ℝ) := by
  intro L X F_disc D_disc B₀ C_err C₀ C₂ C₃ K_L hC₀ hC₂ hC₃ hK_L hL_cont
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM₄_nn : 0 ≤ M₄ := by
    have h0 : 0 ≤ ∫ ω, η 0 ω ^ 4 ∂P₀ := integral_nonneg fun ω ↦ by
      rw [show η 0 ω ^ 4 = (η 0 ω ^ 2) ^ 2 by ring]; exact sq_nonneg _
    exact h0.trans (hη_m4 0)
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  let ks : ℕ := gridStage M s
  let kt : ℕ := gridStage M t
  have hks_le_kt : ks ≤ kt := gridStage_mono M hst
  have hη_meas' (j : ℕ) : Measurable (η j) := (hη_meas j).mono (ℱ₀.le (j + 1)) le_rfl
  have hX_meas (j : ℕ) : Measurable[ℱ₀ j] (X j) :=
    measurable_clampedDiscreteDiffChain ℱ₀ πPlus πMinus V M hc₀_meas hη_meas j
  have hX_meas' (j : ℕ) : Measurable (X j) := (hX_meas j).mono (ℱ₀.le j) le_rfl
  have hF_disc_meas' : Measurable[ℱ₀ ks] F_disc := by
    let _ : MeasurableSpace Ω₀ := ℱ₀ ks
    exact (pastIioCutoff_continuous a k).measurable.comp (measurable_pi_iff.mpr fun i ↦
      (hX_meas (gridStage M (r i))).mono (ℱ₀.mono (gridStage_mono M (hr i))) le_rfl)
  have hF_disc_meas : Measurable F_disc := hF_disc_meas'.mono (ℱ₀.le ks) le_rfl
  let stepDiff : ℕ → Ω₀ → ℝ := fun j ω ↦
    f (X (j + 1) ω) - f (X j ω) - (1 / (M : ℝ)) * L f (X j ω)
  have hsd_int : ∀ j, Integrable (fun ω ↦ F_disc ω * stepDiff j ω) P₀ := fun j ↦ by
    have hsd_meas : Measurable (stepDiff j) :=
      ((hf.isContDiffTwoBounded.continuous.measurable.comp (hX_meas' (j + 1))).sub
        (hf.isContDiffTwoBounded.continuous.measurable.comp (hX_meas' j))).sub
        (measurable_const.mul (hL_cont.measurable.comp (hX_meas' j)))
    exact Integrable.of_bound (hF_disc_meas.mul hsd_meas).aestronglyMeasurable
      (2 * C₀ + K_L / (M : ℝ)) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
        have hsd_bd : |stepDiff j ω| ≤ 2 * C₀ + K_L / (M : ℝ) := by
          dsimp only [stepDiff]
          have ha := abs_sub (f (X (j + 1) ω)) (f (X j ω))
          have hb := hC₀ (X (j + 1) ω); have hc := hC₀ (X j ω)
          have hd : |(1 / (M : ℝ)) * L f (X j ω)| ≤ K_L / (M : ℝ) := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ)),
              one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right (hK_L _) hM_pos.le
          linarith [abs_sub (f (X (j + 1) ω) - f (X j ω)) ((1 / (M : ℝ)) * L f (X j ω))]
        exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
          (abs_nonneg _)).trans_eq (one_mul _)).trans hsd_bd)
  have htele : ∀ ω, D_disc ω = ∑ j ∈ Finset.Ico ks kt, stepDiff j ω := fun ω ↦ by
    dsimp only [D_disc, stepDiff]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 := Finset.sum_range_sub (fun j ↦ f (X j ω)) kt
    have h2 := Finset.sum_range_sub (fun j ↦ f (X j ω)) ks
    have h3 := Finset.sum_range_add_sum_Ico (fun j ↦ f (X (j + 1) ω) - f (X j ω)) hks_le_kt
    change f (X kt ω) - f (X ks ω) -
        (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico ks kt, L f (X j ω) = _
    linarith
  have hsum_eq : (∫ ω, F_disc ω * D_disc ω ∂P₀) =
      ∑ j ∈ Finset.Ico ks kt, ∫ ω, F_disc ω * stepDiff j ω ∂P₀ := by
    simp_rw [htele, Finset.mul_sum]
    exact integral_finsetSum (Finset.Ico ks kt) fun j _ ↦ hsd_int j
  have hterm_bd : ∀ j ∈ Finset.Ico ks kt,
      |∫ ω, F_disc ω * stepDiff j ω ∂P₀| ≤ (C_err C₂ C₃ / (M : ℝ)) / Real.sqrt (M : ℝ) := by
    intro j hj
    have hks_le_j : ks ≤ j := (Finset.mem_Ico.mp hj).1
    have hF_j : Measurable[ℱ₀ j] F_disc := hF_disc_meas'.mono (ℱ₀.mono hks_le_j) le_rfl
    let Z : Ω₀ → ℝ × ℝ := fun ω ↦ (F_disc ω, X j ω)
    have hZ_meas : Measurable[ℱ₀ j] Z := hF_j.prodMk (hX_meas j)
    let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.1 * (f (q.1.2 -
      (1 / (M : ℝ)) * clampedBinaryDrift πPlus πMinus V q.1.2 +
      (1 / Real.sqrt (M : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V q.1.2 * q.2) -
      f q.1.2 - (1 / (M : ℝ)) * L f q.1.2)
    have hG_cont : Continuous G := by
      dsimp only [G]
      have hf_cont := hf.isContDiffTwoBounded.continuous
      fun_prop
    have hGZ_eq : (fun ω ↦ F_disc ω * stepDiff j ω) = fun ω ↦ G (Z ω, η j ω) :=
      funext fun ω ↦ by
        dsimp only [G, Z, stepDiff, X]
        rw [clampedDiscreteDiffChain_succ]
    have hGZ_int : Integrable (fun ω ↦ G (Z ω, η j ω)) P₀ := hGZ_eq ▸ hsd_int j
    have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ₀.le j) hZ_meas (hη_meas' j) (hη_indep j) hG_cont.stronglyMeasurable hGZ_int
    have hint_ce : (∫ ω, F_disc ω * stepDiff j ω ∂P₀) =
        ∫ ω, (∫ y, G (Z ω, y) ∂(P₀.map (η j))) ∂P₀ := by
      rw [hGZ_eq, ← integral_condExp (ℱ₀.le j)]
      exact integral_congr_ae hce
    obtain ⟨hη_int3, hη_m3⟩ := integrable_abs_cube_le_of_memLp_four (hη_mem4 j) (hη_m4 j)
    have hinner_bd : ∀ ω, |∫ y, G (Z ω, y) ∂(P₀.map (η j))| ≤
        (C_err C₂ C₃ / (M : ℝ)) / Real.sqrt (M : ℝ) := fun ω ↦ by
      let x : ℝ := X j ω
      have hφy_cont : Continuous (fun y : ℝ ↦ f (x -
          (1 / (M : ℝ)) * clampedBinaryDrift πPlus πMinus V x +
          (1 / Real.sqrt (M : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V x * y) - f x) := by
        have hf_cont := hf.isContDiffTwoBounded.continuous; fun_prop
      have hφy_int : Integrable (fun ω' : Ω₀ ↦ f (x -
          (1 / (M : ℝ)) * clampedBinaryDrift πPlus πMinus V x +
          (1 / Real.sqrt (M : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V x * η j ω') - f x)
          P₀ :=
        Integrable.of_bound (hφy_cont.measurable.comp (hη_meas' j)).aestronglyMeasurable
          (2 * C₀) (.of_forall fun ω' ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_sub _ _).trans ((add_le_add (hC₀ _) (hC₀ x)).trans_eq (by ring)))
      have hmap_eq : (∫ y, G (Z ω, y) ∂(P₀.map (η j))) =
          F_disc ω * (1 / (M : ℝ)) * ((M : ℝ) * ∫ ω', (f (x +
            (1 / (M : ℝ)) * (-clampedBinaryDrift πPlus πMinus V x) +
            (1 / Real.sqrt (M : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V x * η j ω') -
            f x) ∂P₀ - L f x) := by
        have him : (∫ y, G (Z ω, y) ∂(P₀.map (η j))) = ∫ ω', G (Z ω, η j ω') ∂P₀ :=
          integral_map (hη_meas' j).aemeasurable
            (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        rw [him]
        dsimp only [G, Z]; simp_rw [integral_const_mul]
        have hrew : (fun ω' ↦ f (x - (1 / (M : ℝ)) * clampedBinaryDrift πPlus πMinus V x +
            (1 / Real.sqrt (M : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V x * η j ω') -
            f x) = fun ω' ↦ f (x + (1 / (M : ℝ)) * (-clampedBinaryDrift πPlus πMinus V x) +
            (1 / Real.sqrt (M : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V x * η j ω') -
            f x := funext fun ω' ↦ by congr 2; ring
        rw [integral_sub hφy_int (integrable_const ((1 / (M : ℝ)) * L f x)),
          integral_const, probReal_univ, one_smul, hrew]
        change F_disc ω * ((∫ ω', f (x + (1 / (M : ℝ)) *
            (-clampedBinaryDrift πPlus πMinus V x) +
            (1 / Real.sqrt (M : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V x * η j ω') -
            f x ∂P₀) - (1 / (M : ℝ)) * L f x) = _
        field_simp [hM_pos.ne']
      have herr := stepDiscreteGenerator_error (hη_meas' j).aestronglyMeasurable
        hη_int3 (hη_mean j) hη_m3 hf hC₀ hC₂ hC₃ hM x
        (-clampedBinaryDrift πPlus πMinus V x) (clampedBinaryDiffCoeff πPlus πMinus V x)
      dsimp only at herr
      rw [hη_var j, mul_one] at herr
      have hC_step : (1 / 2 : ℝ) * (-clampedBinaryDrift πPlus πMinus V x) ^ 2 * C₂ +
          2 * C₃ * (|-clampedBinaryDrift πPlus πMinus V x| ^ 3 +
          |clampedBinaryDiffCoeff πPlus πMinus V x| ^ 3 * (1 + M₄)) ≤ C_err C₂ C₃ := by
        have hb_sq : (-clampedBinaryDrift πPlus πMinus V x) ^ 2 ≤ B₀ ^ 2 := by
          rw [neg_sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampedBinaryDrift_le _ _ _ x) 2
        have hb_cu : |-clampedBinaryDrift πPlus πMinus V x| ^ 3 ≤ B₀ ^ 3 := by
          rw [abs_neg]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampedBinaryDrift_le _ _ _ x) 3
        have hs_cu : |clampedBinaryDiffCoeff πPlus πMinus V x| ^ 3 * (1 + M₄) ≤ 1 + M₄ :=
          mul_le_of_le_one_left (by linarith)
            (pow_le_one₀ (abs_nonneg _) (abs_clampedBinaryDiffCoeff_le_one _ _ _ x))
        dsimp only [C_err]; gcongr
      rw [hmap_eq]; dsimp only [L]; rw [ProbabilityTheory.itoGenerator_apply, Pi.neg_apply]
      have hbd1 : |(M : ℝ) * ∫ ω', (f (x +
          (1 / (M : ℝ)) * (-clampedBinaryDrift πPlus πMinus V x) +
          (1 / Real.sqrt (M : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V x * η j ω') -
          f x) ∂P₀ - (-clampedBinaryDrift πPlus πMinus V x * deriv f x +
          (1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 * deriv (deriv f) x)| ≤
          C_err C₂ C₃ / Real.sqrt (M : ℝ) :=
        herr.trans (div_le_div_of_nonneg_right hC_step (Real.sqrt_nonneg _))
      rw [abs_mul, abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))]
      calc F_disc ω * (1 / (M : ℝ)) * _
          ≤ 1 * (1 / (M : ℝ)) * (C_err C₂ C₃ / Real.sqrt (M : ℝ)) := by
            have hF1 : F_disc ω ≤ 1 := (pastIioCutoff_bounds a k _).2
            exact mul_le_mul (mul_le_mul_of_nonneg_right hF1 (by positivity))
              hbd1 (abs_nonneg _) (by positivity)
        _ = (C_err C₂ C₃ / (M : ℝ)) / Real.sqrt (M : ℝ) := by ring
    rw [hint_ce]
    have hint_in : Integrable (fun ω ↦ ∫ y, G (Z ω, y) ∂(P₀.map (η j))) P₀ :=
      integrable_condExp.congr hce
    calc |∫ ω, (∫ y, G (Z ω, y) ∂(P₀.map (η j))) ∂P₀|
        ≤ ∫ ω, |∫ y, G (Z ω, y) ∂(P₀.map (η j))| ∂P₀ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω₀, (C_err C₂ C₃ / (M : ℝ)) / Real.sqrt (M : ℝ) ∂P₀ :=
          integral_mono hint_in.norm (integrable_const _) hinner_bd
      _ = (C_err C₂ C₃ / (M : ℝ)) / Real.sqrt (M : ℝ) := by simp
  have hcard : ((kt - ks : ℕ) : ℝ) / (M : ℝ) ≤ (t : ℝ) := by
    have hkt : (kt : ℝ) ≤ (M : ℝ) * (t : ℝ) := by
      dsimp [kt]; exact Nat.floor_le (by positivity)
    have hsub : ((kt - ks : ℕ) : ℝ) ≤ (kt : ℝ) := by exact_mod_cast Nat.sub_le kt ks
    exact (div_le_iff₀ hM_pos).mpr (hsub.trans (by linarith))
  rw [hsum_eq]
  calc |∑ j ∈ Finset.Ico ks kt, ∫ ω, F_disc ω * stepDiff j ω ∂P₀|
      ≤ ∑ j ∈ Finset.Ico ks kt, |∫ ω, F_disc ω * stepDiff j ω ∂P₀| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Ico ks kt, (C_err C₂ C₃ / (M : ℝ)) / Real.sqrt (M : ℝ) :=
        Finset.sum_le_sum hterm_bd
    _ = ((kt - ks : ℕ) : ℝ) * ((C_err C₂ C₃ / (M : ℝ)) / Real.sqrt (M : ℝ)) := by
        simp [Nat.card_Ico]
    _ = (((kt - ks : ℕ) : ℝ) / (M : ℝ)) * (C_err C₂ C₃ / Real.sqrt (M : ℝ)) := by ring
    _ ≤ (t : ℝ) * (C_err C₂ C₃ / Real.sqrt (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (t : ℝ) * C_err C₂ C₃ / Real.sqrt (M : ℝ) := by ring

private lemma clamped_pastIio_integral_tendsto_zero {πPlus πMinus V M₄ : ℝ}
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ) (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄)
    {f : ℝ → ℝ} (hf : IsContDiffThreeBounded f) {s t : ℝ≥0} (hst : s ≤ t)
    {m : ℕ} (r : Fin m → ℝ≥0) (hr : ∀ i, r i ≤ s) (a : Fin m → ℝ) (k : ℕ) :
    let L := ProbabilityTheory.itoGenerator (-clampedBinaryDrift πPlus πMinus V)
      (clampedBinaryDiffCoeff πPlus πMinus V)
    Tendsto (fun N : ℕ ↦ ∫ ω,
      pastIioCutoff a k (fun i ↦ polygonalDiffPath_clamped πPlus πMinus V (N + 1)
        (fun j ↦ η (N + 1) j ω) (c₀ (N + 1) ω) (r i)) *
      (f (polygonalDiffPath_clamped πPlus πMinus V (N + 1)
          (fun j ↦ η (N + 1) j ω) (c₀ (N + 1) ω) t) -
        f (polygonalDiffPath_clamped πPlus πMinus V (N + 1)
          (fun j ↦ η (N + 1) j ω) (c₀ (N + 1) ω) s) -
        ∫ u in (s : ℝ)..(t : ℝ), L f (polygonalDiffPath_clamped πPlus πMinus V (N + 1)
          (fun j ↦ η (N + 1) j ω) (c₀ (N + 1) ω) u.toNNReal)) ∂P (N + 1)) atTop (𝓝 0) := by
  intro L
  have hf_mem := hf
  obtain ⟨_, ⟨C₀, hC₀⟩, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, ⟨C₃, hC₃⟩⟩ := hf_mem
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0)
  obtain ⟨hL_cont, ⟨K_L, hK_L_nn, hK_L⟩, ⟨L_L, hL_L_nn, hL_L⟩⟩ :=
    clampedItoGen_bounded_and_lipschitz πPlus πMinus V hf
  let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  let C_D : ℝ := 2 * C₀ + K_L * ((t : ℝ) - (s : ℝ))
  let C_err : ℝ := (1 / 2 : ℝ) * B₀ ^ 2 * C₂ + 2 * C₃ * (B₀ ^ 3 + (1 + M₄))
  let C_tot : ℝ := C_D * ((k : ℝ) + 1) * (m : ℝ) * (B₀ + 2) +
    (2 * C₁ + L_L * ((t : ℝ) - (s : ℝ))) * (B₀ + 2) + 2 * K_L + (t : ℝ) * C_err
  have hmain : ∀ N : ℕ, |∫ ω,
      pastIioCutoff a k (fun i ↦ polygonalDiffPath_clamped πPlus πMinus V (N + 1)
        (fun j ↦ η (N + 1) j ω) (c₀ (N + 1) ω) (r i)) *
      (f (polygonalDiffPath_clamped πPlus πMinus V (N + 1)
          (fun j ↦ η (N + 1) j ω) (c₀ (N + 1) ω) t) -
        f (polygonalDiffPath_clamped πPlus πMinus V (N + 1)
          (fun j ↦ η (N + 1) j ω) (c₀ (N + 1) ω) s) -
        ∫ u in (s : ℝ)..(t : ℝ), L f (polygonalDiffPath_clamped πPlus πMinus V (N + 1)
          (fun j ↦ η (N + 1) j ω) (c₀ (N + 1) ω) u.toNNReal)) ∂P (N + 1)| ≤
      C_tot / Real.sqrt ((N + 1 : ℕ) : ℝ) := fun N ↦ by
    let M := N + 1
    have hM : 1 ≤ M := Nat.succ_pos N
    let γ : Ω M → C(ℝ≥0, ℝ) := fun ω ↦
      polygonalDiffPath_clamped πPlus πMinus V M (fun j ↦ η M j ω) (c₀ M ω)
    let X : ℕ → Ω M → ℝ := fun j ω ↦
      clampedDiscreteDiffChain πPlus πMinus V M (fun l ↦ η M l ω) (c₀ M ω) j
    let F_cont : Ω M → ℝ := fun ω ↦ pastIioCutoff a k (fun i ↦ γ ω (r i))
    let F_disc : Ω M → ℝ := fun ω ↦ pastIioCutoff a k (fun i ↦ X (gridStage M (r i)) ω)
    let D_cont : Ω M → ℝ := fun ω ↦
      f (γ ω t) - f (γ ω s) - ∫ u in (s : ℝ)..(t : ℝ), L f (γ ω u.toNNReal)
    let D_disc : Ω M → ℝ := fun ω ↦
      f (X (gridStage M t) ω) - f (X (gridStage M s) ω) -
        (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico (gridStage M s) (gridStage M t), L f (X j ω)
    have hc₀_meas' : Measurable (c₀ M) := (hc₀_meas M hM).mono ((ℱ M).le 0) le_rfl
    have hη_meas' (j : ℕ) : Measurable (η M j) :=
      (hη_meas M hM j).mono ((ℱ M).le (j + 1)) le_rfl
    have hγ_meas : Measurable γ := measurable_polygonalDiffPath_clamped πPlus πMinus V M
      hc₀_meas' hη_meas'
    have hX_meas' (j : ℕ) : Measurable (X j) :=
      (measurable_clampedDiscreteDiffChain (ℱ M) πPlus πMinus V M
        (hc₀_meas M hM) (hη_meas M hM) j).mono ((ℱ M).le j) le_rfl
    have hF_cont_meas : Measurable F_cont := (pastIioCutoff_continuous a k).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (ContinuousMap.measurable_eval (r i)).comp hγ_meas)
    have hF_disc_meas : Measurable F_disc := (pastIioCutoff_continuous a k).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hX_meas' (gridStage M (r i)))
    have hD_cont_meas : Measurable D_cont :=
      (continuous_dynkinDiff_path
        hf.isContDiffTwoBounded.continuous hL_cont hK_L s t).measurable.comp hγ_meas
    have hD_disc_meas : Measurable D_disc :=
      ((hf.isContDiffTwoBounded.continuous.measurable.comp (hX_meas' (gridStage M t))).sub
        (hf.isContDiffTwoBounded.continuous.measurable.comp (hX_meas' (gridStage M s)))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
          hL_cont.measurable.comp (hX_meas' j)))
    have hD_cont_bd : ∀ ω, |D_cont ω| ≤ C_D := fun ω ↦
      abs_sub_sub_intervalIntegral_le hst_coe hC₀ (fun u ↦ hK_L (γ ω u.toNNReal)) (γ ω s) (γ ω t)
    have hD_disc_bd : ∀ ω, |D_disc ω| ≤ 2 * C₀ + K_L * (t : ℝ) := fun ω ↦ by
      have h1 : |f (X (gridStage M t) ω) - f (X (gridStage M s) ω)| ≤ 2 * C₀ := by
        linarith [abs_sub (f (X (gridStage M t) ω)) (f (X (gridStage M s) ω)),
          hC₀ (X (gridStage M t) ω), hC₀ (X (gridStage M s) ω)]
      have hcard : ((gridStage M t - gridStage M s : ℕ) : ℝ) / (M : ℝ) ≤ (t : ℝ) := by
        have hkt : (gridStage M t : ℝ) ≤ (M : ℝ) * (t : ℝ) := by
          rw [gridStage_apply]; exact Nat.floor_le (by positivity)
        have hsub : ((gridStage M t - gridStage M s : ℕ) : ℝ) ≤ (gridStage M t : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        exact (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr (hsub.trans (by linarith))
      have h2 : |(1 / (M : ℝ)) * ∑ j ∈ Finset.Ico (gridStage M s) (gridStage M t), L f (X j ω)| ≤
          K_L * (t : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))]
        have hs_le : |∑ j ∈ Finset.Ico (gridStage M s) (gridStage M t), L f (X j ω)| ≤
            ((gridStage M t - gridStage M s : ℕ) : ℝ) * K_L := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ Finset.Ico (gridStage M s) (gridStage M t), |L f (X j ω)|
              ≤ ∑ _ ∈ Finset.Ico (gridStage M s) (gridStage M t), K_L :=
                Finset.sum_le_sum fun _ _ ↦ hK_L _
            _ = ((gridStage M t - gridStage M s : ℕ) : ℝ) * K_L := by simp [Nat.card_Ico]
        calc (1 / (M : ℝ)) * |∑ j ∈ Finset.Ico (gridStage M s) (gridStage M t), L f (X j ω)|
            ≤ (1 / (M : ℝ)) * (((gridStage M t - gridStage M s : ℕ) : ℝ) * K_L) :=
              mul_le_mul_of_nonneg_left hs_le (by positivity)
          _ = (((gridStage M t - gridStage M s : ℕ) : ℝ) / (M : ℝ)) * K_L := by ring
          _ ≤ (t : ℝ) * K_L := mul_le_mul_of_nonneg_right hcard hK_L_nn
          _ = K_L * (t : ℝ) := by ring
      linarith [abs_sub (f (X (gridStage M t) ω) - f (X (gridStage M s) ω))
        ((1 / (M : ℝ)) * ∑ j ∈ Finset.Ico (gridStage M s) (gridStage M t), L f (X j ω))]
    have hFC_DC_int : Integrable (fun ω ↦ F_cont ω * D_cont ω) (P M) :=
      Integrable.of_bound (hF_cont_meas.mul hD_cont_meas).aestronglyMeasurable C_D
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
          exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
            (abs_nonneg _)).trans_eq (one_mul _)).trans (hD_cont_bd ω))
    have hFD_DC_int : Integrable (fun ω ↦ F_disc ω * D_cont ω) (P M) :=
      Integrable.of_bound (hF_disc_meas.mul hD_cont_meas).aestronglyMeasurable C_D
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
          exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
            (abs_nonneg _)).trans_eq (one_mul _)).trans (hD_cont_bd ω))
    have hFD_DD_int : Integrable (fun ω ↦ F_disc ω * D_disc ω) (P M) :=
      Integrable.of_bound (hF_disc_meas.mul hD_disc_meas).aestronglyMeasurable
        (2 * C₀ + K_L * (t : ℝ)) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
          exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
            (abs_nonneg _)).trans_eq (one_mul _)).trans (hD_disc_bd ω))
    have hpiece1 := clamped_pastIio_piece1 (ℱ M) M hM (c₀ M) (hc₀_meas M hM) (η M)
      (hη_meas M hM) (hη_var M hM) (hη_mem4 M hM) hf hst r a k hC₀ hK_L_nn hK_L hL_cont
    have hpiece2 := clamped_pastIio_piece2 (ℱ M) M hM (c₀ M) (hc₀_meas M hM) (η M)
      (hη_meas M hM) (hη_var M hM) (hη_mem4 M hM) hf hst r a k hC₀ hC₁ hK_L_nn hK_L hL_L_nn
      hL_L hL_cont
    have hpiece3 := clamped_pastIio_piece3 (ℱ M) M hM (c₀ M) (hc₀_meas M hM) (η M)
      (hη_meas M hM) (hη_indep M hM) (hη_mean M hM) (hη_var M hM) (hη_mem4 M hM) (hη_m4 M hM)
      hf hst r hr a k hC₀ hC₂ hC₃ hK_L hL_cont
    have hint1 : Integrable (fun ω ↦ (F_cont ω - F_disc ω) * D_cont ω) (P M) :=
      (hFC_DC_int.sub hFD_DC_int).congr (.of_forall fun ω ↦ by dsimp; ring)
    have hint2 : Integrable (fun ω ↦ F_disc ω * (D_cont ω - D_disc ω)) (P M) :=
      (hFD_DC_int.sub hFD_DD_int).congr (.of_forall fun ω ↦ by dsimp; ring)
    have hsplit : (∫ ω, F_cont ω * D_cont ω ∂P M) =
        (∫ ω, (F_cont ω - F_disc ω) * D_cont ω ∂P M) +
        (∫ ω, F_disc ω * (D_cont ω - D_disc ω) ∂P M) +
        (∫ ω, F_disc ω * D_disc ω ∂P M) := by
      calc ∫ ω, F_cont ω * D_cont ω ∂P M
          = ∫ ω, (((F_cont ω - F_disc ω) * D_cont ω + F_disc ω * (D_cont ω - D_disc ω)) +
              F_disc ω * D_disc ω) ∂P M := integral_congr_ae (.of_forall fun ω ↦ by ring)
        _ = ∫ ω, ((F_cont ω - F_disc ω) * D_cont ω + F_disc ω * (D_cont ω - D_disc ω)) ∂P M +
              ∫ ω, F_disc ω * D_disc ω ∂P M := integral_add (hint1.add hint2) hFD_DD_int
        _ = (∫ ω, (F_cont ω - F_disc ω) * D_cont ω ∂P M) +
              (∫ ω, F_disc ω * (D_cont ω - D_disc ω) ∂P M) +
              (∫ ω, F_disc ω * D_disc ω ∂P M) := by rw [integral_add hint1 hint2]
    change |∫ ω, F_cont ω * D_cont ω ∂P M| ≤ C_tot / Real.sqrt (M : ℝ)
    rw [hsplit]
    have htri1 := abs_add_le ((∫ ω, (F_cont ω - F_disc ω) * D_cont ω ∂P M) +
      (∫ ω, F_disc ω * (D_cont ω - D_disc ω) ∂P M)) (∫ ω, F_disc ω * D_disc ω ∂P M)
    have htri2 := abs_add_le (∫ ω, (F_cont ω - F_disc ω) * D_cont ω ∂P M)
      (∫ ω, F_disc ω * (D_cont ω - D_disc ω) ∂P M)
    calc |(∫ ω, (F_cont ω - F_disc ω) * D_cont ω ∂P M) +
          (∫ ω, F_disc ω * (D_cont ω - D_disc ω) ∂P M) +
          (∫ ω, F_disc ω * D_disc ω ∂P M)|
        ≤ |∫ ω, (F_cont ω - F_disc ω) * D_cont ω ∂P M| +
            |∫ ω, F_disc ω * (D_cont ω - D_disc ω) ∂P M| +
            |∫ ω, F_disc ω * D_disc ω ∂P M| := htri1.trans (add_le_add htri2 le_rfl)
      _ ≤ C_D * ((k : ℝ) + 1) * (m : ℝ) * (B₀ + 2) / Real.sqrt (M : ℝ) +
            ((2 * C₁ + L_L * ((t : ℝ) - (s : ℝ))) * (B₀ + 2) + 2 * K_L) / Real.sqrt (M : ℝ) +
            (t : ℝ) * C_err / Real.sqrt (M : ℝ) := add_le_add (add_le_add hpiece1 hpiece2) hpiece3
      _ = C_tot / Real.sqrt (M : ℝ) := by dsimp only [C_tot, C_D, C_err]; ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ by simpa [Real.norm_eq_abs] using hmain N) ?_)
  have hsq_top : Tendsto (fun N : ℕ ↦ Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  convert (tendsto_const_nhds (x := C_tot)).div_atTop hsq_top using 2
  push_cast; rfl

end ClampedPastOrthogonality

section ClampedMartingaleProblem

/-- **Martingale-problem limit for clamped binary DSE paths**: every subsequential weak limit `ν`
on `C(ℝ≥0, ℝ)` of `polygonalDiffPath_clamped` solves the Stroock–Varadhan martingale problem on
`C³_b(ℝ)` for the clamped Itô generator `itoGenerator (-clampedBinaryDrift)
(clampedBinaryDiffCoeff)` relative to `pathFiltration ℝ`. -/
theorem thm6_1_clamped_martingale_problem_of_subseq (πPlus πMinus V M₄ : ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ) (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (ν : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hlim : Tendsto (fun k ↦
      ((P (φ k + 1)).map (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
        (fun j ↦ η (φ k + 1) j ω) (c₀ (φ k + 1) ω))).toProbabilityMeasure) atTop (𝓝 ν)) :
    ProbabilityTheory.IsMartingaleProblemSolution
      (ProbabilityTheory.itoGenerator (-clampedBinaryDrift πPlus πMinus V)
        (clampedBinaryDiffCoeff πPlus πMinus V))
      {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
      (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (ν : Measure C(ℝ≥0, ℝ)) := by
  let L := ProbabilityTheory.itoGenerator (-clampedBinaryDrift πPlus πMinus V)
    (clampedBinaryDiffCoeff πPlus πMinus V)
  let X_path : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ γ t
  intro f hf
  have hf_mem := hf
  obtain ⟨_, ⟨C₀, hC₀⟩, _, _, _⟩ := hf_mem
  obtain ⟨hL_cont, ⟨K_L, hK_L_nn, hK_L⟩, _⟩ :=
    clampedItoGen_bounded_and_lipschitz πPlus πMinus V hf
  have hL_ii : ∀ (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)),
      IntervalIntegrable (fun u : ℝ ↦ L f (γ u.toNNReal)) volume 0 (t : ℝ) := fun t γ ↦
    (hL_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)
  refine ⟨fun t ↦ ae_of_all _ fun γ ↦ hL_ii t γ, ?_⟩
  have hX_adapt : StronglyAdapted (ProbabilityTheory.pathFiltration ℝ) X_path := fun t ↦
    (ProbabilityTheory.measurable_eval_pathFiltration (S := ℝ) t).stronglyMeasurable
  have hLX_adapt : StronglyAdapted (ProbabilityTheory.pathFiltration ℝ)
      (fun t γ ↦ L f (X_path t γ)) := fun t ↦ hL_cont.comp_stronglyMeasurable (hX_adapt t)
  have hLX_prog : IsStronglyProgressive (ProbabilityTheory.pathFiltration ℝ)
      (fun t γ ↦ L f (X_path t γ)) :=
    hLX_adapt.isStronglyProgressive_of_isRightContinuous fun γ ↦
      (hL_cont.comp γ.continuous).isRightContinuous
  have hM_adapt : StronglyAdapted (ProbabilityTheory.pathFiltration ℝ)
      (ProbabilityTheory.dynkinProcess L X_path f) := fun t ↦
    ((hf.isContDiffTwoBounded.continuous.comp_stronglyMeasurable (hX_adapt t)).sub
      ((hf.isContDiffTwoBounded.continuous.comp_stronglyMeasurable (hX_adapt 0)).mono
        ((ProbabilityTheory.pathFiltration ℝ).mono bot_le))).sub
      (hLX_prog.stronglyAdapted_timeIntegral t)
  have hM_int : ∀ t : ℝ≥0, Integrable (ProbabilityTheory.dynkinProcess L X_path f t)
      (ν : Measure C(ℝ≥0, ℝ)) := fun t ↦ by
    refine Integrable.of_bound
      ((hM_adapt t).mono ((ProbabilityTheory.pathFiltration ℝ).le t)).aestronglyMeasurable
      (2 * C₀ + K_L * (t : ℝ)) (.of_forall fun γ ↦ ?_)
    rw [Real.norm_eq_abs, ProbabilityTheory.dynkinProcess_apply]
    simpa only [NNReal.coe_zero, sub_zero] using
      abs_sub_sub_intervalIntegral_le t.coe_nonneg hC₀ (fun u ↦ hK_L (γ u.toNNReal)) (γ 0) (γ t)
  refine (hM_adapt.martingale_iff_setIntegral_eq hM_int).mpr fun s t hst A hA ↦ ?_
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  let D : C(ℝ≥0, ℝ) → ℝ := fun γ ↦ f (γ t) - f (γ s) - ∫ u in (s : ℝ)..(t : ℝ), L f (γ u.toNNReal)
  have hD_eq : ∀ γ, ProbabilityTheory.dynkinProcess L X_path f t γ -
      ProbabilityTheory.dynkinProcess L X_path f s γ = D γ := fun γ ↦ by
    refine ProbabilityTheory.dynkinProcess_sub L X_path f (hL_ii s γ) ?_
    exact (hL_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hD_cont : Continuous D :=
    continuous_dynkinDiff_path hf.isContDiffTwoBounded.continuous hL_cont hK_L s t
  have hD_bd : ∀ γ, |D γ| ≤ 2 * C₀ + K_L * ((t : ℝ) - (s : ℝ)) := fun γ ↦
    abs_sub_sub_intervalIntegral_le hst_coe hC₀ (fun u ↦ hK_L (γ u.toNNReal)) (γ s) (γ t)
  have hD_int : Integrable D (ν : Measure C(ℝ≥0, ℝ)) :=
    ((hM_int t).sub (hM_int s)).congr (.of_forall fun γ ↦ hD_eq γ)
  have hset_pi : ∀ B ∈ pastIioPiSystem s, ∫ γ in B, D γ ∂(ν : Measure C(ℝ≥0, ℝ)) = 0 := by
    rintro B ⟨m, r, hr, a, rfl⟩
    let S : Set C(ℝ≥0, ℝ) := ⋂ i : Fin m, {γ : C(ℝ≥0, ℝ) | γ (r i) < a i}
    have hS_meas : MeasurableSet S := MeasurableSet.iInter fun i ↦
      (ContinuousMap.measurable_eval (r i)) measurableSet_Iio
    have hΦ_orth (k : ℕ) :
        ∫ γ, pastIioCutoff a k (fun i ↦ γ (r i)) * D γ ∂(ν : Measure C(ℝ≥0, ℝ)) = 0 := by
      let Φ_c : C(ℝ≥0, ℝ) → ℝ := fun γ ↦ pastIioCutoff a k (fun i ↦ γ (r i)) * D γ
      have hΦ_cont : Continuous Φ_c :=
        ((pastIioCutoff_continuous a k).comp
          (continuous_pi fun i ↦ continuous_eval_const (r i))).mul hD_cont
      have hΦ_bdd : ∀ γ₁ γ₂ : C(ℝ≥0, ℝ), dist (Φ_c γ₁) (Φ_c γ₂) ≤
          2 * (2 * C₀ + K_L * ((t : ℝ) - (s : ℝ))) := fun γ₁ γ₂ ↦ by
        have hbd : ∀ γ : C(ℝ≥0, ℝ), |Φ_c γ| ≤ 2 * C₀ + K_L * ((t : ℝ) - (s : ℝ)) := fun γ ↦ by
          dsimp only [Φ_c]; rw [abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
          exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
            (abs_nonneg _)).trans_eq (one_mul _)).trans (hD_bd γ)
        rw [Real.dist_eq]
        linarith [abs_sub (Φ_c γ₁) (Φ_c γ₂), hbd γ₁, hbd γ₂]
      let G_bcf : BoundedContinuousFunction C(ℝ≥0, ℝ) ℝ :=
        BoundedContinuousFunction.mkOfBound ⟨Φ_c, hΦ_cont⟩ _ hΦ_bdd
      have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) G_bcf
      have hN_zero : Tendsto (fun n : ℕ ↦
          ∫ γ, G_bcf γ ∂((P (φ n + 1)).map (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V
            (φ n + 1) (fun j ↦ η (φ n + 1) j ω) (c₀ (φ n + 1) ω)))) atTop (𝓝 0) := by
        have ht0 := (clamped_pastIio_integral_tendsto_zero (πPlus := πPlus) (πMinus := πMinus)
          (V := V) ℱ c₀ hc₀_meas η hη_meas hη_indep hη_mean hη_var hη_mem4 hη_m4 hf hst r hr a
          k).comp hφ.tendsto_atTop
        refine ht0.congr fun n ↦ ?_
        have hmeas_poly : Measurable (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V
            (φ n + 1) (fun j ↦ η (φ n + 1) j ω) (c₀ (φ n + 1) ω)) :=
          measurable_polygonalDiffPath_clamped πPlus πMinus V (φ n + 1)
            ((hc₀_meas (φ n + 1) (by omega)).mono ((ℱ (φ n + 1)).le 0) le_rfl)
            fun j ↦ (hη_meas (φ n + 1) (by omega) j).mono ((ℱ (φ n + 1)).le (j + 1)) le_rfl
        exact (integral_map hmeas_poly.aemeasurable G_bcf.continuous.aestronglyMeasurable).symm
      exact tendsto_nhds_unique hweak hN_zero
    have hlim_pw : ∀ γ : C(ℝ≥0, ℝ),
        Tendsto (fun k : ℕ ↦ pastIioCutoff a k (fun i ↦ γ (r i)) * D γ) atTop
          (𝓝 (S.indicator (fun _ ↦ (1 : ℝ)) γ * D γ)) := fun γ ↦ by
      refine Tendsto.mul_const (D γ) ?_
      by_cases hγ : γ ∈ S
      · rw [Set.indicator_of_mem hγ]
        have hlt : ∀ i : Fin m, γ (r i) < a i := by simpa [S] using hγ
        have hfac : ∀ i : Fin m, ∀ᶠ k : ℕ in atTop,
            max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - γ (r i)))) = 1 := fun i ↦ by
          have hpos : 0 < a i - γ (r i) := sub_pos.mpr (hlt i)
          filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (1 / (a i - γ (r i))))]
            with k hk
          have hge : 1 ≤ ((k : ℝ) + 1) * (a i - γ (r i)) := by
            have hk1 : 1 / (a i - γ (r i)) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
            nlinarith [(div_le_iff₀ hpos).mp hk1]
          rw [min_eq_left hge, max_eq_right zero_le_one]
        exact tendsto_const_nhds.congr'
          ((Filter.eventually_all.mpr hfac).mono fun k hk ↦
            (Finset.prod_eq_one fun i _ ↦ hk i).symm)
      · rw [Set.indicator_of_notMem hγ]
        have hnot : ∃ i : Fin m, a i ≤ γ (r i) := by
          simpa only [S, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_lt] using hγ
        obtain ⟨i₀, hi₀⟩ := hnot
        have hzero : ∀ k : ℕ, pastIioCutoff a k (fun i ↦ γ (r i)) = 0 := fun k ↦ by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hle0 : ((k : ℝ) + 1) * (a i₀ - γ (r i₀)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hi₀)
          rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
        simp_rw [hzero]; exact tendsto_const_nhds
    have hF_aesm : ∀ k, AEStronglyMeasurable
        (fun γ : C(ℝ≥0, ℝ) ↦ pastIioCutoff a k (fun i ↦ γ (r i)) * D γ)
        (ν : Measure C(ℝ≥0, ℝ)) := fun k ↦
      (((pastIioCutoff_continuous a k).comp
        (continuous_pi fun i ↦ continuous_eval_const (r i))).mul hD_cont).aestronglyMeasurable
    have htend := tendsto_integral_of_dominated_convergence (fun γ ↦ |D γ|) hF_aesm
      hD_int.abs (fun k ↦ .of_forall fun γ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pastIioCutoff_bounds a k _).1]
        exact ((mul_le_mul_of_nonneg_right (pastIioCutoff_bounds a k _).2
          (abs_nonneg _)).trans_eq (one_mul _))) (.of_forall hlim_pw)
    simp_rw [hΦ_orth] at htend
    have heq0 := tendsto_nhds_unique tendsto_const_nhds htend
    have hind : (fun γ ↦ S.indicator (fun _ ↦ (1 : ℝ)) γ * D γ) = S.indicator D := by
      ext γ; by_cases hγ : γ ∈ S <;> simp [hγ]
    rw [hind, integral_indicator hS_meas] at heq0
    exact heq0.symm
  have hset_zero : ∀ B : Set C(ℝ≥0, ℝ), MeasurableSet[ProbabilityTheory.pathFiltration ℝ s] B →
      ∫ γ in B, D γ ∂(ν : Measure C(ℝ≥0, ℝ)) = 0 := by
    refine MeasurableSpace.induction_on_inter
      (pathFiltration_real_eq_generateFrom_pastIio s) (isPiSystem_pastIioPiSystem s)
      (by simp) hset_pi (fun B hB ih ↦ ?_) (fun F hdisj hF ih ↦ ?_)
    · have hB0 : MeasurableSet B := (ProbabilityTheory.pathFiltration ℝ).le s B hB
      have huniv : ∫ γ, D γ ∂(ν : Measure C(ℝ≥0, ℝ)) = 0 := by
        simpa [Measure.restrict_univ] using hset_pi Set.univ (univ_mem_pastIioPiSystem s)
      have hadd := integral_add_compl hB0 hD_int
      linarith
    · have hF0 : ∀ n, MeasurableSet (F n) := fun n ↦
        (ProbabilityTheory.pathFiltration ℝ).le s (F n) (hF n)
      rw [integral_iUnion hF0 hdisj hD_int.integrableOn]
      simp [ih]
  have hsub := hset_zero A hA
  simp_rw [← hD_eq] at hsub
  rw [integral_sub (hM_int t).integrableOn (hM_int s).integrableOn] at hsub
  linarith

end ClampedMartingaleProblem

end Papers.arxiv_2008_03571
