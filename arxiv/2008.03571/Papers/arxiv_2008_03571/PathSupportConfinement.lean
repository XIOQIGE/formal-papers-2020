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

public import Papers.arxiv_2008_03571.MartingaleProblemLimit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.NNRat.Encodable

/-!
# Generator Lipschitz Bounds, Measurability, and `[-1, 1]` Path Support Confinement

Regularity and global Lipschitz estimates for the clamped binary Itô generator on `C³_b(ℝ)`,
measurability of clamped and unclamped polygonal and step trajectories on `C(ℝ≥0, ℝ)`, and
`[-1, 1]` path-support confinement for every subsequential weak limit of clamped discrete-continuous
DSE trajectories from Section 7 of D. Koroliouk and V. S. Koroliuk, "Differential diffusion model
with two equilibrium states" (`arXiv:2008.03571`), formalized under standard Lean axioms.

## Main declarations
- Generator bounds: `clampedItoGen_bounded_and_lipschitz`.
- Trajectory measurability: `measurable_polygonalDiffPath_clamped`, `measurable_polygonalDiffPath`,
  `measurable_clampedDiscreteDiffChain`, `measurable_discreteDiffChain`.
- Path-support confinement: `ae_mem_Icc_of_subseq`.

## Source correspondence
- Section 7, Theorem 6.1 and Eqs. (7.1)–(7.6): `clampedItoGen_bounded_and_lipschitz`,
  `measurable_polygonalDiffPath_clamped`, `measurable_polygonalDiffPath`,
  `measurable_clampedDiscreteDiffChain`, `measurable_discreteDiffChain`, and `ae_mem_Icc_of_subseq`.

## Formalization Notes
None beyond those documented in `DiffusionApproximation.lean`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2008_03571

section GeneratorAndMeasurability

private lemma lipschitz_of_contDiff_one_bounded_deriv {g : ℝ → ℝ} (hg1 : ContDiff ℝ 1 g)
    {C : ℝ} (hC : ∀ x, |deriv g x| ≤ C) : ∀ x y : ℝ, |g x - g y| ≤ C * |x - y| := by
  intro x y
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hg1.differentiable one_ne_zero z).hasDerivAt.hasDerivWithinAt)
    (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hC z) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hmvt

/-- Uniform boundedness and global Lipschitz continuity of `L f` on `ℝ` for every `f ∈ C³_b(ℝ)`
under the clamped binary diffusion generator `itoGenerator (-clampedBinaryDrift)
(clampedBinaryDiffCoeff)`. -/
theorem clampedItoGen_bounded_and_lipschitz (πPlus πMinus V : ℝ) {f : ℝ → ℝ}
    (hf : IsContDiffThreeBounded f) :
    let L := ProbabilityTheory.itoGenerator (-clampedBinaryDrift πPlus πMinus V)
      (clampedBinaryDiffCoeff πPlus πMinus V)
    Continuous (L f) ∧ (∃ K_L, 0 ≤ K_L ∧ ∀ x, |L f x| ≤ K_L) ∧
      ∃ L_L, 0 ≤ L_L ∧ ∀ x y : ℝ, |L f x - L f y| ≤ L_L * |x - y| := by
  intro L
  have hf2 := hf.isContDiffTwoBounded
  have hf_mem := hf
  obtain ⟨hf3, ⟨_, _⟩, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, ⟨C₃, hC₃⟩⟩ := hf_mem
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  have hcont_Lf : Continuous (L f) := by
    rw [show L f = fun x ↦ (-clampedBinaryDrift πPlus πMinus V x) * deriv f x +
        (1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 * deriv (deriv f) x from
      funext fun x ↦ ProbabilityTheory.itoGenerator_apply _ _ f x]
    exact (continuous_clampedBinaryDrift.neg.mul hf2.continuous_deriv).add
      ((continuous_const.mul (continuous_clampedBinaryDiffCoeff.pow 2)).mul
        hf2.continuous_deriv_deriv)
  let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  let K_L : ℝ := B₀ * C₁ + (1 / 2 : ℝ) * C₂
  have hK_L : ∀ x, |L f x| ≤ K_L := fun x ↦ by
    dsimp only [L]
    rw [ProbabilityTheory.itoGenerator_apply, Pi.neg_apply]
    have h1 : |-clampedBinaryDrift πPlus πMinus V x * deriv f x| ≤ B₀ * C₁ := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul (abs_clampedBinaryDrift_le πPlus πMinus V x) (hC₁ x) (abs_nonneg _) hB₀_nn
    have h2 : |(1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 *
        deriv (deriv f) x| ≤ (1 / 2 : ℝ) * C₂ := by
      have hsq : clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_clampedBinaryDiffCoeff_le_one _ _ _ _)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg _)]
      calc (1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 * |deriv (deriv f) x|
          ≤ (1 / 2 : ℝ) * 1 * C₂ := by gcongr; exact hC₂ x
        _ = (1 / 2 : ℝ) * C₂ := by ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  obtain ⟨Lb, hLb_nn, hLb⟩ := exists_lipschitz_clampedBinaryDrift πPlus πMinus V
  obtain ⟨Ls, hLs_nn, hLs⟩ := exists_lipschitz_clampedBinaryDiffCoeff_sq πPlus πMinus V
  have hdf1 : ContDiff ℝ 1 (deriv f) := hf2.isContDiffOneBounded_deriv.contDiff
  have hddf1 : ContDiff ℝ 1 (deriv (deriv f)) := by
    have h2' : ContDiff ℝ 2 (deriv f) := by
      simpa using (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2 + 1) f from hf3)).2.2
    simpa using (contDiff_succ_iff_deriv.mp h2').2.2
  have hlip_df := lipschitz_of_contDiff_one_bounded_deriv hdf1 hC₂
  have hlip_ddf := lipschitz_of_contDiff_one_bounded_deriv hddf1 hC₃
  let L_L : ℝ := B₀ * C₂ + C₁ * Lb + (1 / 2 : ℝ) * (C₃ + C₂ * Ls)
  refine ⟨hcont_Lf, ⟨K_L, by positivity, hK_L⟩, ⟨L_L, by positivity, fun x y ↦ ?_⟩⟩
  dsimp only [L]
  rw [ProbabilityTheory.itoGenerator_apply, ProbabilityTheory.itoGenerator_apply,
    Pi.neg_apply, Pi.neg_apply]
  have hdiff1 : |-clampedBinaryDrift πPlus πMinus V x * deriv f x -
      (-clampedBinaryDrift πPlus πMinus V y * deriv f y)| ≤ (B₀ * C₂ + C₁ * Lb) * |x - y| := by
    rw [show -clampedBinaryDrift πPlus πMinus V x * deriv f x -
        (-clampedBinaryDrift πPlus πMinus V y * deriv f y) =
        (-clampedBinaryDrift πPlus πMinus V x) * (deriv f x - deriv f y) -
        (clampedBinaryDrift πPlus πMinus V x - clampedBinaryDrift πPlus πMinus V y) * deriv f y
      from by ring]
    have ha : |-clampedBinaryDrift πPlus πMinus V x * (deriv f x - deriv f y)| ≤
        B₀ * C₂ * |x - y| := by
      rw [abs_mul, abs_neg]
      calc |clampedBinaryDrift πPlus πMinus V x| * |deriv f x - deriv f y|
          ≤ B₀ * (C₂ * |x - y|) :=
            mul_le_mul (abs_clampedBinaryDrift_le _ _ _ _) (hlip_df x y) (abs_nonneg _) hB₀_nn
        _ = B₀ * C₂ * |x - y| := by ring
    have hb : |(clampedBinaryDrift πPlus πMinus V x - clampedBinaryDrift πPlus πMinus V y) *
        deriv f y| ≤ C₁ * Lb * |x - y| := by
      rw [abs_mul]
      calc |clampedBinaryDrift πPlus πMinus V x - clampedBinaryDrift πPlus πMinus V y| *
            |deriv f y|
          ≤ (Lb * |x - y|) * C₁ := mul_le_mul (hLb x y) (hC₁ y) (abs_nonneg _) (by positivity)
        _ = C₁ * Lb * |x - y| := by ring
    linarith [abs_sub (-clampedBinaryDrift πPlus πMinus V x * (deriv f x - deriv f y))
      ((clampedBinaryDrift πPlus πMinus V x - clampedBinaryDrift πPlus πMinus V y) * deriv f y)]
  have hdiff2 : |(1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 * deriv (deriv f) x -
      (1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V y ^ 2 * deriv (deriv f) y| ≤
      ((1 / 2 : ℝ) * (C₃ + C₂ * Ls)) * |x - y| := by
    rw [show (1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 * deriv (deriv f) x -
        (1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V y ^ 2 * deriv (deriv f) y =
        (1 / 2 : ℝ) * (clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 *
          (deriv (deriv f) x - deriv (deriv f) y) +
          (clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 -
            clampedBinaryDiffCoeff πPlus πMinus V y ^ 2) * deriv (deriv f) y) from by ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hsq : clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_clampedBinaryDiffCoeff_le_one _ _ _ _)
    have ha : |clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 *
        (deriv (deriv f) x - deriv (deriv f) y)| ≤ C₃ * |x - y| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 * |deriv (deriv f) x - deriv (deriv f) y|
          ≤ 1 * (C₃ * |x - y|) := mul_le_mul hsq (hlip_ddf x y) (abs_nonneg _) zero_le_one
        _ = C₃ * |x - y| := by ring
    have hb : |(clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 -
        clampedBinaryDiffCoeff πPlus πMinus V y ^ 2) * deriv (deriv f) y| ≤
        C₂ * Ls * |x - y| := by
      rw [abs_mul]
      calc |clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 -
            clampedBinaryDiffCoeff πPlus πMinus V y ^ 2| * |deriv (deriv f) y|
          ≤ (Ls * |x - y|) * C₂ := mul_le_mul (hLs x y) (hC₂ y) (abs_nonneg _) (by positivity)
        _ = C₂ * Ls * |x - y| := by ring
    have hsum := (abs_add_le _ _).trans (add_le_add ha hb)
    calc (1 / 2 : ℝ) * |clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 *
          (deriv (deriv f) x - deriv (deriv f) y) +
          (clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 -
            clampedBinaryDiffCoeff πPlus πMinus V y ^ 2) * deriv (deriv f) y|
        ≤ (1 / 2 : ℝ) * (C₃ * |x - y| + C₂ * Ls * |x - y|) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((1 / 2 : ℝ) * (C₃ + C₂ * Ls)) * |x - y| := by ring
  rw [show (-clampedBinaryDrift πPlus πMinus V x * deriv f x +
        (1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 * deriv (deriv f) x) -
      (-clampedBinaryDrift πPlus πMinus V y * deriv f y +
        (1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V y ^ 2 * deriv (deriv f) y) =
      (-clampedBinaryDrift πPlus πMinus V x * deriv f x -
        (-clampedBinaryDrift πPlus πMinus V y * deriv f y)) +
      ((1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 * deriv (deriv f) x -
        (1 / 2 : ℝ) * clampedBinaryDiffCoeff πPlus πMinus V y ^ 2 * deriv (deriv f) y)
    from by ring]
  exact (abs_add_le _ _).trans (by dsimp only [L_L]; linarith)

/-- Adapted measurability of `clampedDiscreteDiffChain` along `ℱ`. -/
theorem measurable_clampedDiscreteDiffChain {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    (ℱ : Filtration ℕ mΩ₀) (πPlus πMinus V : ℝ) (N : ℕ) {c₀ : Ω₀ → ℝ}
    (hc₀ : Measurable[ℱ 0] c₀) {η : ℕ → Ω₀ → ℝ} (hη : ∀ j, Measurable[ℱ (j + 1)] (η j)) (k : ℕ) :
    Measurable[ℱ k]
      (fun ω ↦ clampedDiscreteDiffChain πPlus πMinus V N (fun j ↦ η j ω) (c₀ ω) k) := by
  induction k with
  | zero => simpa [clampedDiscreteDiffChain_zero] using hc₀
  | succ k ih =>
    have hk := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
    simp_rw [clampedDiscreteDiffChain_succ]
    exact (hk.sub (measurable_const.mul (continuous_clampedBinaryDrift.measurable.comp hk))).add
      ((measurable_const.mul (continuous_clampedBinaryDiffCoeff.measurable.comp hk)).mul (hη k))

/-- Measurability of `discreteDiffChain` when `c₀` and `η j` are measurable. -/
theorem measurable_discreteDiffChain {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    (πPlus πMinus V : ℝ) (N : ℕ) {c₀ : Ω₀ → ℝ} (hc₀ : Measurable c₀)
    {η : ℕ → Ω₀ → ℝ} (hη : ∀ j, Measurable (η j)) (k : ℕ) :
    Measurable (fun ω ↦ discreteDiffChain πPlus πMinus V N (fun j ↦ η j ω) (c₀ ω) k) := by
  induction k with
  | zero => simpa [discreteDiffChain_zero] using hc₀
  | succ k ih =>
    simp_rw [discreteDiffChain_succ]
    exact (ih.sub (measurable_const.mul (continuous_binaryDrift.measurable.comp ih))).add
      ((measurable_const.mul (continuous_binaryDiffCoeff.measurable.comp ih)).mul (hη k))

/-- Measurability of the clamped polygonal path `polygonalDiffPath_clamped` into `C(ℝ≥0, ℝ)`. -/
theorem measurable_polygonalDiffPath_clamped {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    (πPlus πMinus V : ℝ) (N : ℕ) {c₀ : Ω₀ → ℝ} (hc₀ : Measurable c₀)
    {η : ℕ → Ω₀ → ℝ} (hη : ∀ j, Measurable (η j)) :
    Measurable (fun ω ↦
      polygonalDiffPath_clamped πPlus πMinus V N (fun j ↦ η j ω) (c₀ ω)) := by
  have hX : ∀ k, Measurable (fun ω ↦
      clampedDiscreteDiffChain πPlus πMinus V N (fun j ↦ η j ω) (c₀ ω) k) := fun k ↦ by
    induction k with
    | zero => simpa [clampedDiscreteDiffChain_zero] using hc₀
    | succ k ih =>
      simp_rw [clampedDiscreteDiffChain_succ]
      exact (ih.sub (measurable_const.mul (continuous_clampedBinaryDrift.measurable.comp ih))).add
        ((measurable_const.mul (continuous_clampedBinaryDiffCoeff.measurable.comp ih)).mul (hη k))
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro u _
  simp only [polygonalDiffPath_clamped_apply,
    ProbabilityTheory.polygonalTrajectory_apply_of_nonneg (Nat.cast_nonneg N)]
  exact (hX _).add (measurable_const.mul ((hX _).sub (hX _)))

/-- Measurability of the unclamped polygonal path `polygonalDiffPath` into `C(ℝ≥0, ℝ)`. -/
theorem measurable_polygonalDiffPath {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    (πPlus πMinus V : ℝ) (N : ℕ) {c₀ : Ω₀ → ℝ} (hc₀ : Measurable c₀)
    {η : ℕ → Ω₀ → ℝ} (hη : ∀ j, Measurable (η j)) :
    Measurable (fun ω ↦
      polygonalDiffPath πPlus πMinus V N (fun j ↦ η j ω) (c₀ ω)) := by
  have hX := measurable_discreteDiffChain πPlus πMinus V N hc₀ hη
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro u _
  simp only [polygonalDiffPath_apply,
    ProbabilityTheory.polygonalTrajectory_apply_of_nonneg (Nat.cast_nonneg N)]
  exact (hX _).add (measurable_const.mul ((hX _).sub (hX _)))

end GeneratorAndMeasurability

/-! ### Path-support confinement in `[-1, 1]` -/

section SupportConfinement

private lemma clampedChain_mem_Icc_delta {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1)
    {N : ℕ} (hN : 1 ≤ N) {η : ℕ → ℝ} {c₀ δ : ℝ} (hc₀ : c₀ ∈ Set.Icc (-1 : ℝ) 1) (hδ : 0 < δ)
    {k : ℕ}
    (hstep : ∀ j ≤ k, (1 / (N : ℝ)) * (2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)) +
      (1 / Real.sqrt (N : ℝ)) * |η j| ≤ δ) :
    ∀ j ≤ k + 1, clampedDiscreteDiffChain πPlus πMinus V N η c₀ j ∈
      Set.Icc (-(1 + δ)) (1 + δ) := by
  let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
  intro j
  induction j with
  | zero =>
    intro _; rw [clampedDiscreteDiffChain_zero]
    exact ⟨by linarith [hc₀.1], by linarith [hc₀.2]⟩
  | succ j ih =>
    intro hj
    have hj_le : j ≤ k := Nat.le_of_succ_le_succ hj
    have ihj := ih (hj_le.trans (Nat.le_succ k))
    rw [clampedDiscreteDiffChain_succ]
    set c := clampedDiscreteDiffChain πPlus πMinus V N η c₀ j
    by_cases hc : c ∈ Set.Ioo (-1 : ℝ) 1
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hinc : |(-(1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c +
          (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η j)| ≤ δ := by
        have h1 : |-(1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c| ≤ (1 / (N : ℝ)) * B₀ := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
          exact mul_le_mul_of_nonneg_left (abs_clampedBinaryDrift_le πPlus πMinus V c)
            (by positivity)
        have h2 : |(1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η j| ≤
            (1 / Real.sqrt (N : ℝ)) * |η j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (N : ℝ))]
          calc (1 / Real.sqrt (N : ℝ)) * |clampedBinaryDiffCoeff πPlus πMinus V c| * |η j|
              ≤ (1 / Real.sqrt (N : ℝ)) * 1 * |η j| := by
                gcongr; exact abs_clampedBinaryDiffCoeff_le_one _ _ _ _
            _ = (1 / Real.sqrt (N : ℝ)) * |η j| := by ring
        have htri := abs_add_le (-(1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c)
          ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η j)
        exact htri.trans ((add_le_add h1 h2).trans (hstep j hj_le))
      have habs := abs_le.mp hinc
      rw [show c - (1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c +
          (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η j =
          c + (-(1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c +
          (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η j) from by ring]
      exact ⟨by linarith [hc.1, habs.1], by linarith [hc.2, habs.2]⟩
    · rw [clampedBinaryDrift_eq_zero_of_not_mem_Ioo hπ hc,
        clampedBinaryDiffCoeff_eq_zero_of_not_mem_Ioo hπ hc]
      simpa using ihj

private lemma polygonalDiffPath_clamped_mem_Icc_delta {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1)
    {N : ℕ} (hN : 1 ≤ N) {η : ℕ → ℝ} {c₀ δ : ℝ} (hc₀ : c₀ ∈ Set.Icc (-1 : ℝ) 1) (hδ : 0 < δ)
    (t : ℝ≥0)
    (hstep : ∀ j ≤ gridStage N t,
      (1 / (N : ℝ)) * (2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)) +
        (1 / Real.sqrt (N : ℝ)) * |η j| ≤ δ) :
    polygonalDiffPath_clamped πPlus πMinus V N η c₀ t ∈ Set.Icc (-(1 + δ)) (1 + δ) := by
  have hmem := clampedChain_mem_Icc_delta hπ hN hc₀ hδ hstep
  have hk0 := hmem (gridStage N t) (Nat.le_succ _)
  have hk1 := hmem (gridStage N t + 1) le_rfl
  rw [polygonalDiffPath_clamped_apply,
    ProbabilityTheory.polygonalTrajectory_apply_of_nonneg (Nat.cast_nonneg N)]
  set α : ℝ := (N : ℝ) * (t : ℝ) - ((Nat.floor ((N : ℝ) * (t : ℝ)) : ℕ) : ℝ)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hα1 : α ≤ 1 := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) * (t : ℝ))
    dsimp only [α]; linarith
  change clampedDiscreteDiffChain πPlus πMinus V N η c₀ (gridStage N t) +
    α * (clampedDiscreteDiffChain πPlus πMinus V N η c₀ (gridStage N t + 1) -
      clampedDiscreteDiffChain πPlus πMinus V N η c₀ (gridStage N t)) ∈ Set.Icc (-(1 + δ)) (1 + δ)
  rw [show clampedDiscreteDiffChain πPlus πMinus V N η c₀ (gridStage N t) +
      α * (clampedDiscreteDiffChain πPlus πMinus V N η c₀ (gridStage N t + 1) -
        clampedDiscreteDiffChain πPlus πMinus V N η c₀ (gridStage N t)) =
      (1 - α) * clampedDiscreteDiffChain πPlus πMinus V N η c₀ (gridStage N t) +
      α * clampedDiscreteDiffChain πPlus πMinus V N η c₀ (gridStage N t + 1) from by ring]
  exact ⟨by nlinarith [hk0.1, hk1.1], by nlinarith [hk0.2, hk1.2]⟩

private lemma denseRange_nnratCast : DenseRange ((↑) : ℚ≥0 → ℝ≥0) := by
  intro t
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨(Nat.floor ((N + 1 : ℕ) * (t : ℝ)) : ℚ≥0) / (N + 1 : ℕ), ?_⟩
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [NNReal.dist_eq]
  have hfl : (Nat.floor ((N + 1 : ℕ) * (t : ℝ)) : ℝ) ≤ ((N : ℝ) + 1) * (t : ℝ) := by
    simpa using Nat.floor_le (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ) * (t : ℝ))
  have hcoe : ((((Nat.floor ((N + 1 : ℕ) * (t : ℝ)) : ℚ≥0) / (N + 1 : ℕ) : ℚ≥0) : ℝ≥0) : ℝ) =
      (Nat.floor ((N + 1 : ℕ) * (t : ℝ)) : ℝ) / ((N : ℝ) + 1) := by
    push_cast; rfl
  rw [hcoe, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith)))]
  have hgap : (t : ℝ) - (Nat.floor ((N + 1 : ℕ) * (t : ℝ)) : ℝ) / ((N : ℝ) + 1) <
      1 / ((N : ℝ) + 1) := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpos]
    linarith [show ((N : ℝ) + 1) * (t : ℝ) <
      (Nat.floor (((N + 1 : ℕ) : ℝ) * (t : ℝ)) : ℝ) + 1 from by
        simpa using Nat.lt_floor_add_one (((N + 1 : ℕ) : ℝ) * (t : ℝ))]
  exact hgap.trans hN

/-- **Path-support confinement in `[-1, 1]`**: when `π₊ + π₋ = 1`, `c₀ N ∈ [-1, 1]` a.s., and
standardized innovations are uniformly `L⁴`-bounded, any subsequential weak limit `ν` of
`polygonalDiffPath_clamped` has sample paths remaining in `[-1, 1]` for all `t ≥ 0`, `ν`-almost
surely. -/
theorem ae_mem_Icc_of_subseq {πPlus πMinus V M₄ : ℝ} (hπ : πPlus + πMinus = 1)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ) (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (hc₀_mem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, c₀ N ω ∈ Set.Icc (-1 : ℝ) 1)
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (ν : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hlim : Tendsto (fun k ↦
      ((P (φ k + 1)).map (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
        (fun j ↦ η (φ k + 1) j ω) (c₀ (φ k + 1) ω))).toProbabilityMeasure) atTop (𝓝 ν)) :
    ∀ᵐ γ ∂(ν : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1 := by
  let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hM₄_nn : 0 ≤ M₄ := by
    have h0 : 0 ≤ ∫ ω, η 1 0 ω ^ 4 ∂P 1 := integral_nonneg fun ω ↦ by
      rw [show η 1 0 ω ^ 4 = (η 1 0 ω ^ 2) ^ 2 by ring]; exact sq_nonneg _
    exact h0.trans (hη_m4 1 le_rfl 0)
  have hφ1_top : Tendsto (fun k : ℕ ↦ φ k + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_succ (φ k)) hφ.tendsto_atTop
  have hM_top : Tendsto (fun k : ℕ ↦ ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ1_top
  have h_qm : ∀ (q : ℚ≥0) (m : ℕ), ∀ᵐ γ ∂(ν : Measure C(ℝ≥0, ℝ)),
      γ (q : ℝ≥0) ∈ Set.Icc (-(1 + 1 / ((m : ℝ) + 1))) (1 + 1 / ((m : ℝ) + 1)) := fun q m ↦ by
    let t : ℝ≥0 := (q : ℝ≥0)
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    let O : Set C(ℝ≥0, ℝ) := {γ | γ t ∉ Set.Icc (-(1 + δ)) (1 + δ)}
    have hO_open : IsOpen O := isClosed_Icc.isOpen_compl.preimage (continuous_eval_const t)
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hO_open
    have htend0 : Tendsto (fun k ↦
        (((P (φ k + 1)).map (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
          (fun j ↦ η (φ k + 1) j ω) (c₀ (φ k + 1) ω))).toProbabilityMeasure :
          Measure C(ℝ≥0, ℝ)) O) atTop (𝓝 0) := by
      have hev : ∀ᶠ k in atTop, (1 / ((φ k + 1 : ℕ) : ℝ)) * B₀ ≤ δ / 2 := by
        have ht_ev : Tendsto (fun k : ℕ ↦ (1 / ((φ k + 1 : ℕ) : ℝ)) * B₀) atTop (𝓝 0) := by
          simpa only [zero_mul] using
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hM_top).mul_const B₀
        exact ht_ev.eventually_le_const (half_pos hδ_pos)
      have hbd_ev : ∀ᶠ k in atTop,
          (((P (φ k + 1)).map (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
            (fun j ↦ η (φ k + 1) j ω) (c₀ (φ k + 1) ω))).toProbabilityMeasure :
            Measure C(ℝ≥0, ℝ)) O ≤
          ENNReal.ofReal (((((φ k + 1 : ℕ) : ℝ) * (t : ℝ) + 1) * M₄) /
            ((δ / 2) ^ 4 * ((φ k + 1 : ℕ) : ℝ) ^ 2)) := by
        filter_upwards [hev] with k hk
        let M := φ k + 1
        have hM : 1 ≤ M := Nat.succ_pos _
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hmeas_poly : Measurable (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V M
            (fun j ↦ η M j ω) (c₀ M ω)) :=
          measurable_polygonalDiffPath_clamped πPlus πMinus V M
            ((hc₀_meas M hM).mono ((ℱ M).le 0) le_rfl)
            fun j ↦ (hη_meas M hM j).mono ((ℱ M).le (j + 1)) le_rfl
        change ((P M).map _) O ≤ _
        rw [Measure.map_apply hmeas_poly hO_open.measurableSet]
        let E₀ : Set (Ω M) := {ω | c₀ M ω ∉ Set.Icc (-1 : ℝ) 1}
        let E : ℕ → Set (Ω M) := fun j ↦ {ω | (δ / 2) ^ 4 * (M : ℝ) ^ 2 ≤ η M j ω ^ 4}
        have hsub : (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V M
            (fun j ↦ η M j ω) (c₀ M ω)) ⁻¹' O ⊆
            E₀ ∪ ⋃ j ∈ Finset.range (gridStage M t + 1), E j := fun ω hω ↦ by
          by_contra hnot
          simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, O,
            Finset.mem_range, not_or, not_exists, not_le, not_not, E₀, E] at hnot hω
          apply hω
          refine polygonalDiffPath_clamped_mem_Icc_delta hπ hM hnot.1 hδ_pos t fun j hj ↦ ?_
          have hj_lt : j < gridStage M t + 1 := Nat.lt_succ_of_le hj
          have hj4 := hnot.2 j hj_lt
          have hj1 : (1 / Real.sqrt (M : ℝ)) * |η M j ω| < δ / 2 := by
            have hsq4 : ((1 / Real.sqrt (M : ℝ)) * |η M j ω|) ^ 4 < (δ / 2) ^ 4 := by
              have hinv4 : (1 / Real.sqrt (M : ℝ)) ^ 4 = 1 / (M : ℝ) ^ 2 := by
                calc (1 / Real.sqrt (M : ℝ)) ^ 4 = ((1 / Real.sqrt (M : ℝ)) ^ 2) ^ 2 := by ring
                  _ = (1 / (M : ℝ)) ^ 2 := by rw [one_div_pow, Real.sq_sqrt hM_pos.le, one_div]
                  _ = 1 / (M : ℝ) ^ 2 := by ring
              have hpow4 : |η M j ω| ^ 4 = η M j ω ^ 4 := by
                rw [show |η M j ω| ^ 4 = (|η M j ω| ^ 2) ^ 2 by ring, sq_abs]; ring
              rw [mul_pow, hinv4, hpow4]
              calc (1 / (M : ℝ) ^ 2) * η M j ω ^ 4
                  < (1 / (M : ℝ) ^ 2) * ((δ / 2) ^ 4 * (M : ℝ) ^ 2) :=
                    mul_lt_mul_of_pos_left hj4 (by positivity)
                _ = (δ / 2) ^ 4 := by field_simp [hM_pos.ne']
            by_contra! hle
            linarith [pow_le_pow_left₀ (by positivity : 0 ≤ δ / 2) hle 4]
          linarith [hk]
        have hE0_null : P M E₀ = 0 := ae_iff.mp (hc₀_mem M hM)
        have hEj_bd : ∀ j, P M (E j) ≤ ENNReal.ofReal (M₄ / ((δ / 2) ^ 4 * (M : ℝ) ^ 2)) := by
          intro j
          have hη4_int : Integrable (fun ω ↦ η M j ω ^ 4) (P M) := by
            refine ((hη_mem4 M hM j).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
              (.of_forall fun ω ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, show |η M j ω| ^ 4 = (|η M j ω| ^ 2) ^ 2 by ring, sq_abs]; ring
          have hmk := mul_meas_ge_le_integral_of_nonneg
            (ae_of_all _ fun ω ↦ by
              rw [show η M j ω ^ 4 = (η M j ω ^ 2) ^ 2 by ring]; exact sq_nonneg _)
            hη4_int ((δ / 2) ^ 4 * (M : ℝ) ^ 2)
          have hreal_bd : (P M).real (E j) ≤ M₄ / ((δ / 2) ^ 4 * (M : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            rw [mul_comm] at hmk
            exact hmk.trans (hη_m4 M hM j)
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal hreal_bd
        calc (P M) ((fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V M
              (fun j ↦ η M j ω) (c₀ M ω)) ⁻¹' O)
            ≤ (P M) (E₀ ∪ ⋃ j ∈ Finset.range (gridStage M t + 1), E j) := measure_mono hsub
          _ ≤ (P M) E₀ + (P M) (⋃ j ∈ Finset.range (gridStage M t + 1), E j) :=
              measure_union_le _ _
          _ ≤ 0 + ∑ j ∈ Finset.range (gridStage M t + 1), P M (E j) :=
              add_le_add hE0_null.le (measure_biUnion_finset_le _ _)
          _ ≤ ∑ _ ∈ Finset.range (gridStage M t + 1),
                ENNReal.ofReal (M₄ / ((δ / 2) ^ 4 * (M : ℝ) ^ 2)) := by
              rw [zero_add]; exact Finset.sum_le_sum fun j _ ↦ hEj_bd j
          _ = ((gridStage M t + 1 : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal (M₄ / ((δ / 2) ^ 4 * (M : ℝ) ^ 2)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = ENNReal.ofReal (((gridStage M t + 1 : ℕ) : ℝ) *
                (M₄ / ((δ / 2) ^ 4 * (M : ℝ) ^ 2))) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal ((((M : ℝ) * (t : ℝ) + 1) * M₄) / ((δ / 2) ^ 4 * (M : ℝ) ^ 2)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hfl : ((gridStage M t + 1 : ℕ) : ℝ) ≤ (M : ℝ) * (t : ℝ) + 1 := by
                rw [gridStage_apply]; push_cast
                linarith [Nat.floor_le (by positivity : 0 ≤ (M : ℝ) * (t : ℝ))]
              rw [mul_div_assoc']
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hfl hM₄_nn) (by positivity)
      have h_rhs0 : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal (((((φ k + 1 : ℕ) : ℝ) * (t : ℝ) + 1) * M₄) /
            ((δ / 2) ^ 4 * ((φ k + 1 : ℕ) : ℝ) ^ 2))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.continuous_ofReal.tendsto 0 |>.comp ?_
        have hrew : (fun k : ℕ ↦ (((((φ k + 1 : ℕ) : ℝ) * (t : ℝ) + 1) * M₄) /
            ((δ / 2) ^ 4 * ((φ k + 1 : ℕ) : ℝ) ^ 2))) = fun k : ℕ ↦
            ((t : ℝ) * M₄ / (δ / 2) ^ 4) / ((φ k + 1 : ℕ) : ℝ) +
            (M₄ / (δ / 2) ^ 4) / ((φ k + 1 : ℕ) : ℝ) ^ 2 := funext fun k ↦ by
          have hpos : ((φ k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
        rw [hrew, show (0 : ℝ) = 0 + 0 from (add_zero 0).symm]
        exact ((tendsto_const_nhds (x := (t : ℝ) * M₄ / (δ / 2) ^ 4)).div_atTop hM_top).add
          ((tendsto_const_nhds (x := M₄ / (δ / 2) ^ 4)).div_atTop
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hM_top))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs0
        (.of_forall fun _ ↦ bot_le) hbd_ev
    have hliminf0 : atTop.liminf (fun k ↦
        (((P (φ k + 1)).map (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
          (fun j ↦ η (φ k + 1) j ω) (c₀ (φ k + 1) ω))).toProbabilityMeasure :
          Measure C(ℝ≥0, ℝ)) O) = 0 := htend0.liminf_eq
    rw [hliminf0] at hport
    rw [ae_iff]; exact le_antisymm hport bot_le
  filter_upwards [ae_all_iff.mpr fun p : ℚ≥0 × ℕ ↦ h_qm p.1 p.2] with γ hγ t
  have hq : ∀ q : ℚ≥0, γ (q : ℝ≥0) ∈ Set.Icc (-1 : ℝ) 1 := fun q ↦ by
    have h1 : Tendsto (fun m : ℕ ↦ -(1 + 1 / ((m : ℝ) + 1))) atTop (𝓝 (-1)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat).neg
    have h2 : Tendsto (fun m : ℕ ↦ 1 + 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨le_of_tendsto_of_tendsto h1 tendsto_const_nhds (.of_forall fun m ↦ (hγ (q, m)).1),
      le_of_tendsto_of_tendsto tendsto_const_nhds h2 (.of_forall fun m ↦ (hγ (q, m)).2)⟩
  have hsub : Set.range ((↑) : ℚ≥0 → ℝ≥0) ⊆ γ ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    rintro _ ⟨q, rfl⟩; exact hq q
  have hcl : IsClosed (γ ⁻¹' Set.Icc (-1 : ℝ) 1) := isClosed_Icc.preimage γ.continuous
  have huniv : (Set.univ : Set ℝ≥0) ⊆ γ ⁻¹' Set.Icc (-1 : ℝ) 1 :=
    denseRange_nnratCast.closure_range ▸ hcl.closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ t)

end SupportConfinement

end Papers.arxiv_2008_03571
