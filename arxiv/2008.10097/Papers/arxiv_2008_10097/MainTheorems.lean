module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097 (v4),
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.PoissonApproximationExt
public import Papers.arxiv_2008_10097.Concentration
public import Papers.arxiv_2008_10097.EdgeCountTest
public import Papers.arxiv_2008_10097.FirstMomentDetection
public import Papers.arxiv_2008_10097.PoissonPeeling
public import Papers.arxiv_2008_10097.SparseConditioning

import Papers.arxiv_2008_10097.DenseERImpossibilityFinal
import Papers.arxiv_2008_10097.GaussianImpossibility
import Papers.arxiv_2008_10097.PoissonCyclePeelingBridge
import Papers.arxiv_2008_10097.SparseImpossibility
import Papers.arxiv_2008_10097.UnconditionalSecondMoment

/-!
# Main Theorems and Paper-Wide Summary (`arXiv:2008.10097v4`)

This module collects and recalls the main results of *Testing Correlation of Unlabeled Random
Graphs* (Yihong Wu, Jiaming Xu, Sophie H. Yu, `arXiv:2008.10097v4`, DOI:
`10.1214/22-aap1786`), covering both the labeled reformulation and
the unlabeled observation model:

1. **Theorem 1 (, `main.tex:955-973`)**: sharp phase transition at
   `ρ^2 = 4 * log n / n` for the correlated Gaussian Wigner model (`theorem_gaussianWigner_main`,
   `theorem_gaussianWigner_unlabeled_main`).
2. **Theorem 2 (, `main.tex:1000-1035`)**:
   - Positive part, dense sharp threshold, and sparse lower bounds combined for both labeled and
     unlabeled models
     (`theorem_erdosRenyi_main`, `theorem_erdosRenyi_unlabeled_main`).
3. **Remark 1 (, `main.tex:1117-1125`)**: simple edge-count
   difference test achieving weak detection whenever `n ^ 2 * p_n → ∞`, `p_n ≤ 1 - c`, and
   `s_n ≥ c_s > 0`, paired with weak-detection impossibility when `n * p_n = O(1)` and
   `s_n → 0` (`remark_weakDetection_dichotomy`, `remark_weakDetection_unlabeled_dichotomy`).
4. **Theorem 3 (, `main.tex:3730-3738`)**:
   unconditional second-moment boundedness and weak-detection impossibility when
   `ρ_n ^ 2 ≤ (2 - ε) * log n / n` for Gaussian Wigner and Erdős–Rényi models
   (`theorem_unconditional_second_moment`).
5. **Supporting lemmas (`main.tex` appendices & Section 5)**: 1-to-1 recalls of
   , , ,
    (with sharp repair and counterexample to
   `1 - o(1 / n ^ 3)`), , , ,
   , , ,
   , ,
   , , ,
   , , and
   .

## Formalization Notes

- In `main.tex` line 4682 (`arXiv:2008.10097v4`), Lemma
   states `P((A, B, π) ∈ ℰ) = 1 - o(1 / n ^ 3)` under
  `n p s ^ 2 ≤ 1 - ω(n ^ (-1/3))`. As shown in `exists_sparse_er_params_not_littleO_inv_cube`
  (`SparseConditioning.lean`), taking `p_n = 50 / n`, `s_n = 1 / 10` yields `n p_n s_n ^ 2 = 1 / 2`
  while `P(ℰᶜ) = Ω(1 / n)` so `n ^ 3 P(ℰᶜ) → ∞`. The sharp Frieze–Karoński Lemma 2.10 bound is
  `1 - 2 / ((1 - n p s ^ 2) ^ 3 * n) = 1 - o(1)`
  (`tendsto_erPlantedJointMeasure_real_sparsePseudoforestEvent_one`),
  which suffices identically for `eq:beforedecompose` and `thm:er`.
- All statements use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

open Asymptotics Equiv Equiv.Perm Filter MeasureTheory ProbabilityTheory Real SimpleGraph Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2008_10097

/-! ### 1. Main Theorems (`thm:gw`, `thm:er`, `rmk:weak_detection`,
  `thm:unconditional_second_moment`) -/

section MainResults

/-- **Theorem 1 (, labeled reformulation )**:
1.: if `|ρ_n| ≤ 1` and `ρ_n ^ 2 ≥ 4 * log n / (n - 1)` eventually,
   then `probTvDist (gaussianPlantedMeasure (Fin n) (ρ n)) (gaussianNullMeasure (Fin n)) → 1`
   and `symQapStat` achieves strong detection.
2.: if `ρ_n ^ 2 ≤ (4 - ε) * log n / n` eventually for some `ε > 0`,
   then `probTvDist → 0` and weak detection is impossible. -/
theorem theorem_gaussianWigner_main :
    (∀ {ρ : ℕ → ℝ}, (∀ᶠ n in atTop, |ρ n| ≤ 1) →
      (∀ᶠ n : ℕ in atTop, 4 * Real.log n / ((n : ℝ) - 1) ≤ (ρ n) ^ 2) →
      Tendsto (fun n ↦ probTvDist (gaussianPlantedMeasure (Fin n) (ρ n))
        (gaussianNullMeasure (Fin n))) atTop (𝓝 1) ∧
      AchievesStrongDetection (fun n ↦ gaussianPlantedMeasure (Fin n) (ρ n))
        (fun n ↦ gaussianNullMeasure (Fin n)) (fun n ↦ symQapStat (Fin n)) gaussianQapThreshold) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ {ρ : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (4 - ε) * Real.log (n : ℝ) / (n : ℝ)) →
      Tendsto (fun n ↦ probTvDist (gaussianPlantedMeasure (Fin n) (ρ n))
        (gaussianNullMeasure (Fin n))) atTop (𝓝 0) ∧
      ¬ ∃ (T : ∀ n, ((OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ)) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ gaussianPlantedMeasure (Fin n) (ρ n))
          (fun n ↦ gaussianNullMeasure (Fin n)) T τ) :=
  ⟨fun hρ1 hρ_lb ↦ ⟨tendsto_probTvDist_gaussianPlanted_one hρ1 hρ_lb,
      achievesStrongDetection_symQapStat_gaussian hρ1 hρ_lb⟩,
   fun hε _ hρ ↦ ⟨gaussian_probTvDist_tendsto_zero hε hρ,
      gaussian_weak_impossibility hε hρ⟩⟩

/-- **Theorem 1 (, unlabeled observation model )**:
sharp threshold at `ρ ^ 2 = 4 * log n / n` for `gaussianUnlabeledPlantedMeasure` vs.
`gaussianUnlabeledNullMeasure`. -/
theorem theorem_gaussianWigner_unlabeled_main :
    (∀ {ρ : ℕ → ℝ}, (∀ᶠ n in atTop, |ρ n| ≤ 1) →
      (∀ᶠ n : ℕ in atTop, 4 * Real.log n / ((n : ℝ) - 1) ≤ (ρ n) ^ 2) →
      Tendsto (fun n ↦ probTvDist (gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
        (gaussianUnlabeledNullMeasure (Fin n))) atTop (𝓝 1) ∧
      AchievesStrongDetection (fun n ↦ gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
        (fun n ↦ gaussianUnlabeledNullMeasure (Fin n))
        (fun n ↦ unlabeledSymQapStat (Fin n)) gaussianQapThreshold) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ {ρ : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (4 - ε) * Real.log (n : ℝ) / (n : ℝ)) →
      Tendsto (fun n ↦ probTvDist (gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
        (gaussianUnlabeledNullMeasure (Fin n))) atTop (𝓝 0) ∧
      ¬ ∃ (T : ∀ n, UnlabeledGraph (Fin n) ℝ × UnlabeledGraph (Fin n) ℝ → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
          (fun n ↦ gaussianUnlabeledNullMeasure (Fin n)) T τ) :=
  ⟨fun hρ1 hρ_lb ↦ ⟨tendsto_probTvDist_gaussianUnlabeledPlanted_one hρ1 hρ_lb,
      achievesStrongDetection_unlabeledSymQapStat_gaussian hρ1 hρ_lb⟩,
   fun hε _ hρ ↦ ⟨gaussian_unlabeled_probTvDist_tendsto_zero hε hρ,
      gaussian_unlabeled_weak_impossibility hε hρ⟩⟩

/-- **Theorem 2 (, labeled reformulation )**:
1. Positive: `probTvDist → 1` and strong detection exists above
   `2 * log n / ((n - 1) * p * (log (1 / p) - 1 + p))`.
2. Dense converse: when `0 < p_n ≤ 1 - c` and
   `log (1 / p_n) / log n → 0`,
   `probTvDist → 0` and weak detection is impossible below
   `(2 - ε) * log n / (n * p * (log (1 / p) - 1 + p))`.
3. Sparse converse: when `p_n ≤ n ^ (-α)` (`α > 0`),
   `s_n ^ 2 ≤ 1 / 100`, and `(1 - n p_n s_n ^ 2) ^ 3 * n → ∞`, `probTvDist ≤ 1 - c` for some
   `c > 0` (strong detection impossible), and additionally if `s_n → 0`, `probTvDist → 0` (weak
   detection impossible). -/
theorem theorem_erdosRenyi_main :
    (∀ {p s : ℕ → unitInterval},
      (∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1) →
      (∀ᶠ n : ℕ in atTop, 2 * Real.log n /
        (((n : ℝ) - 1) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ))) ≤ (s n : ℝ) ^ 2) →
      Tendsto (fun n ↦ probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
        (erNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 1) ∧
      ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesStrongDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ) ∧
    (∀ {ε c : ℝ}, 0 < ε → 0 < c → ∀ {p s : ℕ → unitInterval},
      (∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ)) →
      (∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c) →
      Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n : ℕ in atTop, (s n : ℝ) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) /
        ((n : ℝ) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)))) →
      Tendsto (fun n ↦ probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
        (erNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 0) ∧
      ¬ ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ) ∧
    (∀ {p s : ℕ → unitInterval},
      (∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α)) →
      (∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ)) →
      Tendsto (fun n : ℕ ↦
        (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop →
      (∃ c > 0, ∀ᶠ n in atTop,
        probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
          (erNullMeasure (Fin n) (p n) (s n)) ≤ 1 - c) ∧
      (¬ ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesStrongDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ) ∧
      (Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n ↦ probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
          (erNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 0) ∧
        ¬ ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
          (∀ n, Measurable (T n)) ∧
          AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
            (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ)) :=
  ⟨fun hp hs_lb ↦ ⟨tendsto_probTvDist_erPlanted_one hp hs_lb,
      exists_achievesStrongDetection_er hp hs_lb⟩,
   fun hε hc _ _ hp0 hpc hp_dense hs ↦ ⟨er_dense_probTvDist_tendsto_zero hε hc hp0 hpc hp_dense hs,
      er_dense_weak_impossibility hε hc hp0 hpc hp_dense hs⟩,
   fun hp hs hq ↦ ⟨probTvDist_erPlanted_le_one_sub_sparse hp hs hq,
      not_exists_achievesStrongDetection_er_sparse hp hs hq,
      fun hs0 ↦ ⟨tendsto_probTvDist_erPlanted_zero_sparse hp hs0 hq,
        not_exists_achievesWeakDetection_er_sparse hp hs0 hq⟩⟩⟩

/-- **Theorem 2 (, unlabeled observation model )**:
positive strong-detection threshold, dense sharp impossibility threshold, and sparse strong and
weak impossibility bounds for `erUnlabeledPlantedMeasure` vs. `erUnlabeledNullMeasure`. -/
theorem theorem_erdosRenyi_unlabeled_main :
    (∀ {p s : ℕ → unitInterval},
      (∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1) →
      (∀ᶠ n : ℕ in atTop, 2 * Real.log n /
        (((n : ℝ) - 1) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ))) ≤ (s n : ℝ) ^ 2) →
      Tendsto (fun n ↦ probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (erUnlabeledNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 1) ∧
      ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesStrongDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ) ∧
    (∀ {ε c : ℝ}, 0 < ε → 0 < c → ∀ {p s : ℕ → unitInterval},
      (∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ)) →
      (∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c) →
      Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n : ℕ in atTop, (s n : ℝ) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) /
        ((n : ℝ) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)))) →
      Tendsto (fun n ↦ probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (erUnlabeledNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 0) ∧
      ¬ ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ) ∧
    (∀ {p s : ℕ → unitInterval},
      (∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α)) →
      (∀ᶠ n : ℕ in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ)) →
      Tendsto (fun n : ℕ ↦
        (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop →
      (∃ c > 0, ∀ᶠ n in atTop,
        probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (erUnlabeledNullMeasure (Fin n) (p n) (s n)) ≤ 1 - c) ∧
      (¬ ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesStrongDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ) ∧
      (Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n ↦ probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (erUnlabeledNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 0) ∧
        ¬ ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
          (∀ n, Measurable (T n)) ∧
          AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
            (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ)) :=
  ⟨fun hp hs_lb ↦ ⟨tendsto_probTvDist_erUnlabeledPlanted_one hp hs_lb,
      exists_achievesStrongDetection_erUnlabeled hp hs_lb⟩,
   fun hε hc _ _ hp0 hpc hp_dense hs ↦
      ⟨er_dense_unlabeled_probTvDist_tendsto_zero hε hc hp0 hpc hp_dense hs,
        er_dense_unlabeled_weak_impossibility hε hc hp0 hpc hp_dense hs⟩,
   fun hp hs hq ↦ ⟨probTvDist_erUnlabeledPlanted_le_one_sub_sparse hp hs hq,
      not_exists_achievesStrongDetection_erUnlabeled_sparse hp hs hq,
      fun hs0 ↦ ⟨tendsto_probTvDist_erUnlabeledPlanted_zero_sparse hp hs0 hq,
        not_exists_achievesWeakDetection_erUnlabeled_sparse hp hs0 hq⟩⟩⟩

/-- **Remark 1 (, labeled model)**:
1. Whenever `n ^ 2 * p_n → ∞`, `0 < p_n ≤ 1 - c`, and `c_s ≤ s_n ≤ 1 - c'_s`, the simple
   edge-count difference test `negAbsEdgeDiffStat` achieves weak detection, and for all
   `c_s ≤ s_n`, `0 < liminf probTvDist` and weak detection is possible.
2. When `p_n ≤ d / n` and `s_n → 0` (so `n p_n = O(1)` and `(1 - n p_n s_n ^ 2) ^ 3 * n → ∞`),
   weak detection is impossible. Thus for `n ^ 2 p_n → ∞` and `n p_n = O(1)`, weak detection is
   possible iff `s_n = Ω(1)`. -/
theorem remark_weakDetection_dichotomy :
    (∀ {p s : ℕ → unitInterval} {c c_s c_s' : ℝ},
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop atTop →
      0 < c → 0 < c_s → 0 < c_s' →
      (∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) ≤ 1 - c) →
      (∀ᶠ n : ℕ in atTop, c_s ≤ (s n : ℝ) ∧ (s n : ℝ) ≤ 1 - c_s') →
      AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erNullMeasure (Fin n) (p n) (s n))
        (fun n ↦ negAbsEdgeDiffStat (Fin n)) (erEdgeDiffThreshold p s)) ∧
    (∀ {p s : ℕ → unitInterval} {c c_s : ℝ},
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop atTop →
      0 < c → 0 < c_s →
      (∀ n : ℕ, 0 < (p n : ℝ) ∧ (p n : ℝ) ≤ 1 - c) →
      (∀ᶠ n : ℕ in atTop, c_s ≤ (s n : ℝ)) →
      0 < liminf (fun n ↦ probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
        (erNullMeasure (Fin n) (p n) (s n))) atTop ∧
      ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ) ∧
    (∀ {p s : ℕ → unitInterval} {d : ℝ}, 0 ≤ d →
      (∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ d / (n : ℝ)) →
      Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0) →
      ¬ ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ) := by
  refine ⟨fun hnp hc hcs hcs' hp hs ↦ achievesWeakDetection_negAbsEdgeDiffStat_er hnp hc hcs hcs'
      hp hs,
    fun hnp hc hcs hp hs ↦ ⟨liminf_probTvDist_erPlanted_pos hnp hc hcs (Eventually.of_forall hp) hs,
      exists_achievesWeakDetection_er hnp hc hcs hp hs⟩, ?_⟩
  intro p s d hd hp_ub hs0
  have hp_half : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2 := by
    have hdiv0 : Tendsto (fun n : ℕ ↦ d / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hp_ub, hdiv0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n h1 h2
    exact h1.trans h2.le
  have hnps2_0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hs2 : Tendsto (fun n ↦ (s n : ℝ) ^ 2) atTop (𝓝 0) := by simpa using hs0.pow 2
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (p n).2.1) (sq_nonneg _)) ?_
      (by simpa using hs2.const_mul d)
    filter_upwards [eventually_ge_atTop 1, hp_ub] with n hn hpn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2
        ≤ (n : ℝ) * (d / (n : ℝ)) * (s n : ℝ) ^ 2 := by gcongr
      _ = d * (s n : ℝ) ^ 2 := by field_simp [hn0]
  have h1 : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hnps2_0).pow 3
  have hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop :=
    h1.pos_mul_atTop zero_lt_one tendsto_natCast_atTop_atTop
  exact not_exists_achievesWeakDetection_er_of_sparse hp_half hs0 hq

/-- **Unlabeled Remark 1 dichotomy**. -/
theorem remark_weakDetection_unlabeled_dichotomy :
    (∀ {p s : ℕ → unitInterval} {c c_s c_s' : ℝ},
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop atTop →
      0 < c → 0 < c_s → 0 < c_s' →
      (∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) ≤ 1 - c) →
      (∀ᶠ n : ℕ in atTop, c_s ≤ (s n : ℝ) ∧ (s n : ℝ) ≤ 1 - c_s') →
      AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n))
        (fun n ↦ unlabeledNegAbsEdgeDiffStat (Fin n)) (erEdgeDiffThreshold p s)) ∧
    (∀ {p s : ℕ → unitInterval} {c c_s : ℝ},
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop atTop →
      0 < c → 0 < c_s →
      (∀ n : ℕ, 0 < (p n : ℝ) ∧ (p n : ℝ) ≤ 1 - c) →
      (∀ᶠ n : ℕ in atTop, c_s ≤ (s n : ℝ)) →
      0 < liminf (fun n ↦ probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (erUnlabeledNullMeasure (Fin n) (p n) (s n))) atTop ∧
      ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ) ∧
    (∀ {p s : ℕ → unitInterval} {d : ℝ}, 0 ≤ d →
      (∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ d / (n : ℝ)) →
      Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0) →
      ¬ ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ) := by
  refine ⟨fun hnp hc hcs hcs' hp hs ↦
      achievesWeakDetection_unlabeledNegAbsEdgeDiffStat_er hnp hc hcs hcs' hp hs,
    fun hnp hc hcs hp hs ↦ ⟨liminf_probTvDist_erUnlabeledPlanted_pos hnp hc hcs
      (Eventually.of_forall hp) hs, exists_achievesWeakDetection_erUnlabeled hnp hc hcs hp hs⟩,
    fun {_ _ d} hd hp_ub hs0 ⟨T, τ, hT, hdet⟩ ↦
      remark_weakDetection_dichotomy.2.2 hd hp_ub hs0 ⟨fun n q ↦
        T n (toUnlabeledGraph q.1, toUnlabeledGraph q.2), τ, fun _ ↦ measurable_of_finite _,
        (achievesWeakDetection_unlabeled_iff_comp _ _ T hT τ).mp (by
          simpa only [erUnlabeledPlantedMeasure_def, erUnlabeledNullMeasure_def] using hdet)⟩⟩

/-- **Theorem 3**: whenever `ρ_n ^ 2 ≤ (2 - ε) * log n / n`, the
unconditional second moment converges to `1`, `probTvDist → 0`, and weak detection is impossible
for both Gaussian Wigner and Erdős–Rényi models. -/
theorem theorem_unconditional_second_moment :
    (∀ {ε : ℝ}, 0 < ε → ∀ {ρ : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) / (n : ℝ)) →
      Tendsto (fun n ↦ ∫ p, ((gaussianPlantedMeasure (Fin n) (ρ n)).rnDeriv
        (gaussianNullMeasure (Fin n)) p).toReal ^ 2 ∂gaussianNullMeasure (Fin n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ probTvDist (gaussianPlantedMeasure (Fin n) (ρ n))
        (gaussianNullMeasure (Fin n))) atTop (𝓝 0) ∧
      ¬ ∃ (T : ∀ n, ((OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ)) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ gaussianPlantedMeasure (Fin n) (ρ n))
          (fun n ↦ gaussianNullMeasure (Fin n)) T τ) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ {p s : ℕ → unitInterval},
      (∀ᶠ n in atTop, 0 < (p n : ℝ)) →
      (∀ᶠ n in atTop, (p n : ℝ) * (s n : ℝ) < 1) →
      (∀ᶠ n : ℕ in atTop, (erCorr (p n) (s n)) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) / (n : ℝ)) →
      Tendsto (fun n ↦ ∫ q, ((erPlantedMeasure (Fin n) (p n) (s n)).rnDeriv
        (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2
        ∂erNullMeasure (Fin n) (p n) (s n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
        (erNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 0) ∧
      ¬ ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ) :=
  ⟨fun hε _ hρ ↦ ⟨gaussian_unconditional_secondMoment_tendsto_one hε hρ,
      gaussian_unconditional_probTvDist_tendsto_zero hε hρ,
      gaussian_unconditional_weak_impossibility hε hρ⟩,
   fun hε _ _ hp hps hρ ↦ ⟨er_unconditional_secondMoment_tendsto_one hε hp hps hρ,
      er_unconditional_probTvDist_tendsto_zero hε hp hps hρ,
      er_unconditional_weak_impossibility hε hp hps hρ⟩⟩

end MainResults

/-! ### 2. 1-to-1 Recalls of Section/Appendix Lemmas, Propositions, and Formalization Notes -/

section LabelRecalls

/-- **Lemma (, repair + counterexample)**:
1. Repaired finite-volume bound and asymptotic `1 - o(1)` limit under
   `n * p * s ^ 2 ≤ 1 - ω(n ^ (-1/3))`.
2. Explicit counterexample `exists_sparse_er_params_not_littleO_inv_cube` refuting the stronger
   `1 - o(1 / n ^ 3)` error rate printed in `main.tex:4682`. -/
theorem lemma_cond_high_prob_sparse_ER_repaired_and_refuted :
    (∀ (V : Type*) [Fintype V] [DecidableEq V] [MeasurableSpace (Equiv.Perm V)]
      [MeasurableSingletonClass (Equiv.Perm V)] [Nonempty V] {p s : unitInterval},
      (Fintype.card V : ℝ) * (p : ℝ) * (s : ℝ) ^ 2 < 1 →
      1 - 2 / ((1 - (Fintype.card V : ℝ) * (p : ℝ) * (s : ℝ) ^ 2) ^ 3 * (Fintype.card V : ℝ)) ≤
        (erPlantedJointMeasure V p s).real (sparsePseudoforestEvent V)) ∧
    (∀ (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
      [∀ n, MeasurableSpace (Equiv.Perm (V n))] [∀ n, MeasurableSingletonClass (Equiv.Perm (V n))],
      (∀ n, Fintype.card (V n) = n) → ∀ {p s : ℕ → unitInterval},
      Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop →
      Tendsto (fun n : ℕ ↦
        (erPlantedJointMeasure (V n) (p n) (s n)).real (sparsePseudoforestEvent (V n)))
        atTop (𝓝 1)) ∧
    (∃ (m : ∀ n, MeasurableSpace (Equiv.Perm (Fin n))) (p s : ℕ → unitInterval),
      (∀ n, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (m n)) ∧
      (∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦
        (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop ∧
      ¬ Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ 3 *
          (@erPlantedJointMeasure (Fin n) _ _ (m n) (p n) (s n)).real
            (sparsePseudoforestEvent (Fin n))ᶜ) atTop (𝓝 0)) :=
  ⟨fun V _ _ _ _ _ _ _ hq ↦ one_sub_le_erPlantedJointMeasure_real_sparsePseudoforestEvent V hq,
   fun V _ _ _ _ hcard _ _ hq ↦ tendsto_erPlantedJointMeasure_real_sparsePseudoforestEvent_one V
      hcard hq,
   exists_sparse_er_params_not_littleO_inv_cube⟩

/-- **1-to-1 recall of  (`eq:jointdis1`, `eq:jointdis2`, Appendix D)**:
descending joint cycle tail bound
`P(∀ j, a j ≤ σ.cycleCount (j + 1)) ≤ ∏ j, 1 / ((j + 1) ^ a j * (a j)!)`
and harmonic Poisson domination `∫ σ, g (cycleVec k σ) ∂uniformMeasure V ≤
  exp (H_k) * ∫ z, g z ∂poissonCycleMeasure k`. -/
theorem lemma_jointpmf (V : Type*) [Fintype V] [DecidableEq V] [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (k : ℕ) (a : Fin k → ℕ) :
    (Equiv.Perm.uniformMeasure V).real {σ : Equiv.Perm V | ∀ j : Fin k, a j ≤
      σ.cycleCount (j.val + 1)} ≤
      ∏ j : Fin k, 1 / (((j.val + 1 : ℝ) ^ a j) * ((a j).factorial : ℝ)) :=
  Equiv.Perm.uniformMeasure_real_forall_le_cycleCount_le V k a

/-- **1-to-1 recall of  (`lmm:jointpmf`)**. -/
theorem lemma_jointpmf_expectation (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {k : ℕ} {g : (Fin k → ℕ) → ℝ} (hg_nn : ∀ a, 0 ≤ g a)
    (hg_int : Integrable g (Equiv.Perm.poissonCycleMeasure k)) :
    ∫ σ, g (Equiv.Perm.cycleVec k σ) ∂Equiv.Perm.uniformMeasure V ≤
      Real.exp (harmonic k : ℝ) * ∫ a, g a ∂Equiv.Perm.poissonCycleMeasure k :=
  Equiv.Perm.integral_cycleVec_uniformMeasure_le V hg_nn hg_int

/-- **1-to-1 recall of
(`eq:cycle_decomposition_poisson_distribution_total_v`, Arratia–Tavaré Theorem 2)**:
total variation distance bound between `cycleVec k` and `poissonCycleMeasure k` and log-asymptotic
`log (arratiaTavareBound x) / (x * log x) → -1`. -/
theorem lemma_cycle_decomposition_poisson_tv (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card V) :
    probTvDist ((Equiv.Perm.uniformMeasure V).map (Equiv.Perm.cycleVec k))
        (Equiv.Perm.poissonCycleMeasure k) ≤
      Equiv.Perm.arratiaTavareBound ((Fintype.card V : ℝ) / (k : ℝ)) :=
  Equiv.Perm.probTvDist_map_cycleVec_poissonCycleMeasure_le V hk1 hkn

/-- **1-to-1 recall of  (`eq:s_constant`, `eq:s_little_o_1`,
Appendix B.3)**. -/
theorem lemma_poisson_approximation :
    (∀ {k : ℕ → ℕ} {s η : ℕ → ℝ}, (∀ᶠ n in atTop, 0 ≤ s n) →
      (∀ᶠ n in atTop, s n ≤ 1 / 10) → Tendsto η atTop atTop →
      Tendsto (fun n ↦ Real.log (k n : ℝ) / η n) atTop (𝓝 0) →
      (fun n ↦ ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z ∂(peelingPoissonMeasure (k n)))
        =O[atTop] (1 : ℕ → ℝ)) ∧
    (∀ {k : ℕ → ℕ} {s η : ℕ → ℝ}, (∀ᶠ n in atTop, 0 ≤ s n) →
      Tendsto s atTop (𝓝 0) → Tendsto η atTop atTop →
      Tendsto (fun n ↦ Real.log (k n : ℝ) / η n) atTop (𝓝 0) →
      Tendsto (fun n ↦ ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z
        ∂(peelingPoissonMeasure (k n))) atTop (𝓝 1)) :=
  ⟨fun hs0 hs1 hη hlog ↦ isBigO_integral_poissonPeelingIntegrand hs0 hs1 hη hlog,
   fun hs0 hs hη hlog ↦ tendsto_integral_poissonPeelingIntegrand_one hs0 hs hη hlog⟩

/-- **1-to-1 recall of  (`eq:lmm_fact_1`, `eq:lmm_fact_2`, `eq:lmm_fact_3`,
Appendix B.3)**. -/
theorem lemma_fact_poisson :
    (∀ {lam : ℝ≥0} {a b d α : ℝ}, 0 < a → 0 ≤ b → 0 ≤ d →
      b * Real.exp (α + 1) * (lam : ℝ) < 1 / 4 →
      ∫ k : ℕ, (a + b * (k : ℝ)) ^ ((k : ℝ) + d) * Real.exp (α * (k : ℝ)) ∂(poissonMeasure lam) ≤
        a ^ d * (1 + 2 * b * Real.exp (α + 1) * (lam : ℝ)) ^ d *
          Real.exp ((lam : ℝ) *
            (a * Real.exp α * (1 + 2 * b * Real.exp (α + 1) * (lam : ℝ)) - 1)) +
        27 * Real.exp (-(lam : ℝ)) * max ((4 * b * d) ^ d) (a ^ d)) ∧
    (∀ {lam : ℝ≥0} {A B α₀ : ℝ} {a b α : ℕ → ℝ}, 0 ≤ A → 0 ≤ B →
      B * Real.exp (α₀ + 1) * (lam : ℝ) < 1 →
      (∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ A) → (∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ B) →
      (∀ᶠ n in atTop, α n ≤ α₀) →
      (fun n ↦ ∫ k : ℕ, (a n + b n * (k : ℝ)) ^ k * Real.exp (α n * (k : ℝ))
        ∂(poissonMeasure lam)) =O[atTop] (1 : ℕ → ℝ)) ∧
    (∀ {lam : ℝ≥0} {b α : ℕ → ℝ}, Tendsto b atTop (𝓝 0) → Tendsto α atTop (𝓝 0) →
      Tendsto (fun n ↦ ∫ k : ℕ, (1 + b n * (k : ℝ)) ^ k * Real.exp (α n * (k : ℝ))
        ∂(poissonMeasure lam)) atTop (𝓝 1)) :=
  ⟨fun ha hb hd hcond ↦ integral_add_mul_rpow_mul_exp_poissonMeasure_le ha hb hd hcond,
   fun hA hB hcond ha hb hα ↦
      isBigO_integral_add_mul_pow_mul_exp_poissonMeasure hA hB hcond ha hb hα,
   fun hb hα ↦ tendsto_integral_one_add_mul_pow_mul_exp_poissonMeasure hb hα⟩

/-- **1-to-1 recall of  (`eq:z_ell_omega_1`, `eq:z_ell_0`,
Appendix A.2)**. -/
theorem lemma_exp_poisson :
    (∀ {α β : ℕ → ℝ} {lam : ℕ → ℝ≥0} {ℓ m : ℕ → ℕ},
      (∀ᶠ n in atTop, lam n ≤ 1) → (∀ᶠ n in atTop, 0 ≤ β n) →
      Tendsto ℓ atTop atTop → Tendsto m atTop atTop →
      (∀ᶠ n in atTop, α n * (m n : ℝ) + β n + 2 - Real.log (m n : ℝ) ≤ 0) →
      (∀ᶠ n in atTop, β n ≤ Real.log (ℓ n : ℝ) - 3) →
      Tendsto (fun n ↦ ∫ z : ℕ,
        (if ℓ n ≤ z ∧ z ≤ m n then Real.exp (α n * (z : ℝ) ^ 2 + β n * z) else 0)
        ∂(poissonMeasure (lam n))) atTop (𝓝 0)) ∧
    (∀ {α β : ℕ → ℝ} {lam : ℕ → ℝ≥0} {m : ℕ → ℕ},
      (∀ᶠ n in atTop, lam n ≤ 1) → (∀ᶠ n in atTop, 0 ≤ α n) →
      (∀ᶠ n in atTop, 0 ≤ β n) → Tendsto m atTop atTop →
      (∀ᶠ n in atTop, α n * (m n : ℝ) + β n + 2 - Real.log (m n : ℝ) ≤ 0) →
      Tendsto β atTop (𝓝 0) →
      Tendsto (fun n ↦ ∫ z : ℕ, (if z ≤ m n then Real.exp (α n * (z : ℝ) ^ 2 + β n * z) else 0)
        ∂(poissonMeasure (lam n))) atTop (𝓝 1)) :=
  ⟨fun hlam hβ hℓ hm hm_cond hℓ_cond ↦
      tendsto_integral_exp_quad_indicator_poissonMeasure_zero hlam hβ hℓ hm hm_cond hℓ_cond,
   fun hlam hα hβ hm hm_cond hβ0 ↦
      tendsto_integral_exp_quad_indicator_poissonMeasure_one hlam hα hβ hm hm_cond hβ0⟩

end LabelRecalls

end Papers.arxiv_2008_10097
