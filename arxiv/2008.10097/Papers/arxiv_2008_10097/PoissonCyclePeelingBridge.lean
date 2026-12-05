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
public import Papers.arxiv_2008_10097.PoissonPeeling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Poisson Cycle–Peeling Bridge (`prop:jkbound`)

Formalization of the bridge from the orbit-pseudoforest generating-function upper bound (`thm:jk`
RHS) over random permutations `σ ~ uniformMeasure (V n)` to the Poisson backward peeling bounds
(`PoissonPeeling`, `lmm:poisson_approximation`), establishing Proposition `prop:jkbound`
(`eq:jkbound1`, `eq:jkbound2`) of *Testing Correlation of Unlabeled Random Graphs* (Wu, Xu, Yu,
`arXiv:2008.10097v4`):

1. **Canonical integrands and `1.04` reduction (`eq:1.04upperbound`)**: `orbitPseudoforestProduct`,
   `peelingVecIntegrand`, `peelingPoissonMeasure_eq_poissonCycleMeasure`, monotonicity in `k`
   (`orbitPseudoforestProduct_mono_k`, `peelingVecIntegrand_mono_k`), and the pointwise domination
   `orbitPseudoforestProduct_le_peelingVecIntegrand` for `0 ≤ s ≤ 1 / 10`.
2. **TV–domination splitting bound (`eq:termI`, `eq:termII`)**: splitting on
   `∑ j, z j < η * harmonic k` using Arratia–Tavaré total-variation approximation on the lower
   event (`probTvDist_map_cycleVec_poissonCycleMeasure_le`) and harmonic Poisson domination on the
   upper event (`integral_cycleVec_uniformMeasure_le`) to obtain a single copy of
   `∫ z, poissonPeelingIntegrand k s η z ∂(peelingPoissonMeasure k)`.
3. **Asymptotic Proposition `prop:jkbound`**: `isBigO_integral_orbitPseudoforestProduct`
   (`eq:jkbound1`, `O(1)` for `0 ≤ s_n ≤ 1 / 10`) and
   `tendsto_integral_orbitPseudoforestProduct_one` (`eq:jkbound2`, `1 + o(1)` for `s_n → 0`)
   whenever `k_n (log k_n)^4 / n → 0`.

## Main declarations

- `orbitPseudoforestProduct`, `orbitPseudoforestProduct_def`,
  `orbitPseudoforestProduct_zero_k`, `orbitPseudoforestProduct_zero_s`,
  `one_le_orbitPseudoforestProduct`, `orbitPseudoforestProduct_mono_k`.
- `peelingVecIntegrand`, `peelingVecIntegrand_def`,
  `peelingVecIntegrand_zero_k`, `peelingVecIntegrand_zero_s`,
  `one_le_peelingVecIntegrand`, `peelingVecIntegrand_mono_k`,
  `peelingVecIntegrand_mul_exp_eq_poissonPeelingIntegrand`,
  `peelingVecIntegrand_le_poissonPeelingIntegrand`.
- `peelingPoissonMeasure_eq_poissonCycleMeasure`,
  `orbitPseudoforestProduct_le_peelingVecIntegrand`.
- `integral_peelingVecIntegrand_cycleVec_le`,
  `integral_orbitPseudoforestProduct_le`.
- `isBigO_integral_orbitPseudoforestProduct`,
  `tendsto_integral_orbitPseudoforestProduct_one`.

## Source correspondence

Source file: `main.tex`:
-  (lines 10138–10143):
  `orbitPseudoforestProduct_le_peelingVecIntegrand`.
- ,  (lines 10152–10203):
  `integral_peelingVecIntegrand_cycleVec_le`, `integral_orbitPseudoforestProduct_le`.
- , ,  (lines 4995–5007,
  10144–10205): `isBigO_integral_orbitPseudoforestProduct`,
  `tendsto_integral_orbitPseudoforestProduct_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped Asymptotics ENNReal Nat NNReal Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Canonical Integrands, Monotonicity, and `1.04` Reduction (`eq:1.04upperbound`) -/

section IntegrandsAndComparison

/-- Canonical orbit-pseudoforest generating-function upper-bound integrand on `Equiv.Perm V`
(`thm:jk` RHS, `eq:jkbound1`, `main.tex:4962-4964`). -/
noncomputable def orbitPseudoforestProduct {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) (s : ℝ) : ℝ :=
  ∏ m ∈ Finset.Icc 1 k,
    (1 + (if Even m then s ^ m * (σ.cycleCount m : ℝ) else 0) +
      2 * s ^ (2 * m) * (∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) +
      (if 2 * m ≤ k then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0)) ^
        (σ.cycleCount m)

/-- Definitional unfolding of `orbitPseudoforestProduct`. -/
theorem orbitPseudoforestProduct_def {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) (s : ℝ) :
    orbitPseudoforestProduct σ k s =
      ∏ m ∈ Finset.Icc 1 k,
        (1 + (if Even m then s ^ m * (σ.cycleCount m : ℝ) else 0) +
          2 * s ^ (2 * m) * (∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) +
          (if 2 * m ≤ k then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0)) ^
            (σ.cycleCount m) := by
  unfold orbitPseudoforestProduct; rfl

@[simp, grind =]
theorem orbitPseudoforestProduct_zero_k {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (s : ℝ) : orbitPseudoforestProduct σ 0 s = 1 := by
  simp [orbitPseudoforestProduct_def]

@[simp, grind =]
theorem orbitPseudoforestProduct_zero_s {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) : orbitPseudoforestProduct σ k 0 = 1 := by
  rw [orbitPseudoforestProduct_def]
  refine Finset.prod_eq_one fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm0 : m ≠ 0 := by omega
  have h2m0 : 2 * m ≠ 0 := by omega
  have h4m0 : 4 * m ≠ 0 := by omega
  simp [hm0, h2m0, h4m0]

private lemma orbitPseudoforestBase_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ 1 + (if Even m then s ^ m * (σ.cycleCount m : ℝ) else 0) +
      2 * s ^ (2 * m) * (∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) +
      (if 2 * m ≤ k then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0) := by
  have h1 : 0 ≤ (if Even m then s ^ m * (σ.cycleCount m : ℝ) else 0) := by
    split_ifs <;> positivity
  have h2 : 0 ≤ 2 * s ^ (2 * m) * (∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) := by
    have hsum : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have h3 : 0 ≤ (if 2 * m ≤ k then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0) := by
    split_ifs <;> positivity
  linarith

/-- For `0 ≤ s`, `orbitPseudoforestProduct σ k s` is at least `1`. -/
theorem one_le_orbitPseudoforestProduct {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ orbitPseudoforestProduct σ k s := by
  rw [orbitPseudoforestProduct_def]
  exact Finset.one_le_prod₀ fun m _ ↦ one_le_pow₀ (orbitPseudoforestBase_ge_one σ k m hs)

/-- Monotonicity of `orbitPseudoforestProduct` in `k` for `0 ≤ s`. -/
theorem orbitPseudoforestProduct_mono_k {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s : ℝ} (hs : 0 ≤ s) :
    orbitPseudoforestProduct σ k₁ s ≤ orbitPseudoforestProduct σ k₂ s := by
  rw [orbitPseudoforestProduct_def, orbitPseudoforestProduct_def]
  let f : ℕ → ℕ → ℝ := fun k m ↦
    (1 + (if Even m then s ^ m * (σ.cycleCount m : ℝ) else 0) +
      2 * s ^ (2 * m) * (∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) +
      (if 2 * m ≤ k then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0)) ^
        (σ.cycleCount m)
  have hf1 : ∀ k m, 1 ≤ f k m := fun k m ↦ one_le_pow₀ (orbitPseudoforestBase_ge_one σ k m hs)
  have hf_mono : ∀ m ∈ Finset.Icc 1 k₁, f k₁ m ≤ f k₂ m := fun m _ ↦ by
    dsimp [f]
    refine pow_le_pow_left₀ (zero_le_one.trans (orbitPseudoforestBase_ge_one σ k₁ m hs)) ?_ _
    have hite :
        (if 2 * m ≤ k₁ then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0) ≤
        (if 2 * m ≤ k₂ then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0) := by
      by_cases h1 : 2 * m ≤ k₁
      · simp [h1, h1.trans hk]
      · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
    linarith
  calc ∏ m ∈ Finset.Icc 1 k₁, f k₁ m
      ≤ ∏ m ∈ Finset.Icc 1 k₁, f k₂ m :=
        Finset.prod_le_prod₀ (fun m _ ↦ zero_le_one.trans (hf1 k₁ m)) hf_mono
    _ ≤ ∏ m ∈ Finset.Icc 1 k₂, f k₂ m :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.Icc_subset_Icc_right hk)
          (fun m _ ↦ zero_le_one.trans (hf1 k₂ m)) (fun m _ _ ↦ hf1 k₂ m)

/-- Truncated cycle-vector integrand corresponding to the `1.04` upper bound (`eq:1.04upperbound`,
`main.tex:10142`). -/
noncomputable def peelingVecIntegrand (k : ℕ) (s : ℝ) (z : Fin k → ℕ) : ℝ :=
  ∏ j : Fin k,
    (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ)) ^
        (z j)

/-- Definitional unfolding of `peelingVecIntegrand`. -/
theorem peelingVecIntegrand_def (k : ℕ) (s : ℝ) (z : Fin k → ℕ) :
    peelingVecIntegrand k s z =
      ∏ j : Fin k,
        (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ)) ^
            (z j) := by
  unfold peelingVecIntegrand; rfl

@[simp, grind =]
theorem peelingVecIntegrand_zero_k (s : ℝ) (z : Fin 0 → ℕ) :
    peelingVecIntegrand 0 s z = 1 := by
  simp [peelingVecIntegrand_def]

@[simp, grind =]
theorem peelingVecIntegrand_zero_s (k : ℕ) (z : Fin k → ℕ) :
    peelingVecIntegrand k 0 z = 1 := by
  simp [peelingVecIntegrand_def]

/-- For `0 ≤ s`, `peelingVecIntegrand k s z` is at least `1`. -/
theorem one_le_peelingVecIntegrand {k : ℕ} {s : ℝ} (hs : 0 ≤ s) (z : Fin k → ℕ) :
    1 ≤ peelingVecIntegrand k s z := by
  rw [peelingVecIntegrand_def]
  refine Finset.one_le_prod₀ fun j _ ↦ one_le_pow₀ ?_
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)),
      (z i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hterm : 0 ≤ (1.04 : ℝ) * s ^ (j.val + 1) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ) := by
    positivity
  linarith

/-- Monotonicity of `peelingVecIntegrand` in `k` (`k₁ ≤ k₂`) for `0 ≤ s`. -/
theorem peelingVecIntegrand_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s : ℝ} (hs : 0 ≤ s)
    (z : Fin k₂ → ℕ) :
    peelingVecIntegrand k₁ s (fun j ↦ z (Fin.castLE hk j)) ≤ peelingVecIntegrand k₂ s z := by
  let e : Fin k₁ ↪ Fin k₂ := Fin.castLEEmb hk
  let F : Fin k₂ → ℝ := fun j ↦
    (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
        (z i : ℝ)) ^ z j
  rw [peelingVecIntegrand_def, peelingVecIntegrand_def]
  have hF1 : ∀ j : Fin k₂, 1 ≤ F j := fun j ↦ one_le_pow₀ <| by
    have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
        (z i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hterm : 0 ≤ (1.04 : ℝ) * s ^ (j.val + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ) := by
      positivity
    linarith
  calc ∏ j : Fin k₁,
          (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin k₁ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
              (z (e i) : ℝ)) ^ z (e j)
      ≤ ∏ j : Fin k₁, F (e j) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ by
          have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k₁ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
              (z (e i) : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          positivity) fun j _ ↦ ?_
        dsimp [F]
        have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin k₁ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
            (z (e i) : ℝ) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ ↦ i.val + 1 ≤ 2 * ((e j).val + 1)),
              (z i : ℝ) := by
          rw [← Finset.sum_map _ e (fun i ↦ (z i : ℝ))]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ by positivity)
          rcases Finset.mem_map.mp hi with ⟨i₀, hi₀, rfl⟩
          simpa [e] using (Finset.mem_filter.mp hi₀).2
        have hval : (e j).val = j.val := rfl
        rw [hval] at hsum_le ⊢
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.filter
            (fun i : Fin k₁ ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z (e i) : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        gcongr
    _ = ∏ j ∈ Finset.univ.map e, F j := (Finset.prod_map Finset.univ e F).symm
    _ ≤ ∏ j : Fin k₂, F j :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun j _ ↦ zero_le_one.trans (hF1 j)) fun j _ _ ↦ hF1 j

/-- Identity linking `peelingVecIntegrand` to `poissonPeelingIntegrand`. -/
theorem peelingVecIntegrand_mul_exp_eq_poissonPeelingIntegrand (k : ℕ) (s η : ℝ)
    (z : Fin k → ℕ) :
    peelingVecIntegrand k s z * Real.exp ((∑ j : Fin k, (z j : ℝ)) / η) =
      poissonPeelingIntegrand k s η z := by
  rw [peelingVecIntegrand_def, poissonPeelingIntegrand_def]

/-- Pointwise domination `peelingVecIntegrand k s z ≤ poissonPeelingIntegrand k s η z` when
`0 ≤ s` and `0 < η`. -/
theorem peelingVecIntegrand_le_poissonPeelingIntegrand {k : ℕ} {s η : ℝ} (hs : 0 ≤ s)
    (hη : 0 < η) (z : Fin k → ℕ) :
    peelingVecIntegrand k s z ≤ poissonPeelingIntegrand k s η z := by
  rw [← peelingVecIntegrand_mul_exp_eq_poissonPeelingIntegrand]
  have h1 : 1 ≤ Real.exp ((∑ j : Fin k, (z j : ℝ)) / η) :=
    Real.one_le_exp (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hη.le)
  have hnn : 0 ≤ peelingVecIntegrand k s z := zero_le_one.trans (one_le_peelingVecIntegrand hs z)
  exact le_mul_of_one_le_right hnn h1

/-- Exact equality between `peelingPoissonMeasure k` and `Equiv.Perm.poissonCycleMeasure k`. -/
theorem peelingPoissonMeasure_eq_poissonCycleMeasure (k : ℕ) :
    peelingPoissonMeasure k = Equiv.Perm.poissonCycleMeasure k := by
  rw [peelingPoissonMeasure_def, Equiv.Perm.poissonCycleMeasure_def]

private lemma two_mul_nat_mul_pow_le {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 10) :
    2 * (m : ℝ) * s ^ m ≤ (0.04 : ℝ) := by
  have h10 : 2 * (m : ℝ) * (1 / 10 : ℝ) ^ m ≤ (0.04 : ℝ) := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk1 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hstep : 2 * ((k + 1 : ℕ) : ℝ) * (1 / 10 : ℝ) ^ (k + 1) ≤
          2 * (k : ℝ) * (1 / 10 : ℝ) ^ k := by
        rw [pow_succ]; push_cast
        have hlin : (k : ℝ) + 1 ≤ 10 * (k : ℝ) := by linarith
        have hpow_nn : 0 ≤ (1 / 10 : ℝ) ^ k := by positivity
        nlinarith
      exact hstep.trans ih
  calc 2 * (m : ℝ) * s ^ m
      ≤ 2 * (m : ℝ) * (1 / 10 : ℝ) ^ m := by gcongr
    _ ≤ (0.04 : ℝ) := h10

/-- **Pointwise `1.04` reduction (`eq:1.04upperbound`, `main.tex:10138-10143`)**:
for `0 ≤ s ≤ 1 / 10`, `orbitPseudoforestProduct σ k s ≤ peelingVecIntegrand k s (cycleVec k σ)`.
-/
theorem orbitPseudoforestProduct_le_peelingVecIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 10) :
    orbitPseudoforestProduct σ k s ≤ peelingVecIntegrand k s (Equiv.Perm.cycleVec k σ) := by
  rw [orbitPseudoforestProduct_def, peelingVecIntegrand_def]
  have hbij : (∏ j : Fin k,
      (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)),
          (Equiv.Perm.cycleVec k σ i : ℝ)) ^ (Equiv.Perm.cycleVec k σ j)) =
      ∏ m ∈ Finset.Icc 1 k,
        (1 + (1.04 : ℝ) * s ^ m *
          ∑ ℓ ∈ Finset.Icc 1 (min k (2 * m)), (σ.cycleCount ℓ : ℝ)) ^ (σ.cycleCount m) := by
    symm
    refine Finset.prod_bij (fun m hm ↦ (⟨m - 1, by
        have := Finset.mem_Icc.mp hm; omega⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        have h1 := (Finset.mem_Icc.mp hm₁).1
        have h2 := (Finset.mem_Icc.mp hm₂).1
        have hv := congrArg Fin.val h
        dsimp only at hv; omega)
      (fun j _ ↦ ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩, by ext; simp⟩)
      (fun m hm ↦ ?_)
    have hm' := Finset.mem_Icc.mp hm
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm'.1
    simp only [Equiv.Perm.cycleVec_apply, hm_sub]
    have hsum_bij :
        (∑ ℓ ∈ Finset.Icc 1 (min k (2 * m)), (σ.cycleCount ℓ : ℝ)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * m),
            (σ.cycleCount (i.val + 1) : ℝ) := by
      refine Finset.sum_bij (fun (ℓ : ℕ) hℓ ↦ (⟨ℓ - 1, by
          have := Finset.mem_Icc.mp hℓ; omega⟩ : Fin k))
        (fun ℓ hℓ ↦ by
          have := Finset.mem_Icc.mp hℓ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ h ↦ by
          have h1 := (Finset.mem_Icc.mp hℓ₁).1
          have h2 := (Finset.mem_Icc.mp hℓ₂).1
          have hv := congrArg Fin.val h
          dsimp only at hv; omega)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, le_min i.isLt hi⟩, by ext; simp⟩)
        (fun ℓ hℓ ↦ by
          have h1 := (Finset.mem_Icc.mp hℓ).1
          rw [Nat.sub_add_cancel h1])
    rw [hsum_bij]
  rw [hbij]
  refine Finset.prod_le_prod₀ (fun m _ ↦
    pow_nonneg (zero_le_one.trans (orbitPseudoforestBase_ge_one σ k m hs0)) _) (fun m hm ↦ ?_)
  have hm' := Finset.mem_Icc.mp hm
  have hbase_nn : 0 ≤ 1 + (if Even m then s ^ m * (σ.cycleCount m : ℝ) else 0) +
      2 * s ^ (2 * m) * (∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) +
      (if 2 * m ≤ k then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0) :=
    zero_le_one.trans (orbitPseudoforestBase_ge_one σ k m hs0)
  refine pow_le_pow_left₀ hbase_nn ?_ (σ.cycleCount m)
  rcases hm'.1.eq_or_lt with rfl | hm2
  · have hne_even : ¬ Even (1 : ℕ) := by decide
    simp only [hne_even, ↓reduceIte, add_zero, Finset.Icc_self, Finset.sum_singleton,
      Nat.cast_one, one_mul, pow_one, mul_one]
    have hs2 : 2 * s ^ 2 ≤ (1.04 : ℝ) * s := by nlinarith
    have h1mem : 1 ∈ Finset.Icc 1 (min k 2) := Finset.mem_Icc.mpr ⟨le_rfl, le_min hm'.2 (by omega)⟩
    have hterm1 : 2 * s ^ 2 * (σ.cycleCount 1 : ℝ) ≤ (1.04 : ℝ) * s * (σ.cycleCount 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hs2 (Nat.cast_nonneg _)
    by_cases hk2 : 2 ≤ k
    · have h2mem : 2 ∈ Finset.Icc 1 (min k 2) := Finset.mem_Icc.mpr ⟨by omega, le_min hk2 le_rfl⟩
      have hs4 : s ^ 4 ≤ (1.04 : ℝ) * s := by
        have hpow3 : s ^ 3 ≤ (1 / 1000 : ℝ) := by
          calc s ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
            _ = 1 / 1000 := by norm_num
        rw [show s ^ 4 = s ^ 3 * s by ring]
        nlinarith
      have hterm2 : s ^ 4 * (σ.cycleCount 2 : ℝ) ≤ (1.04 : ℝ) * s * (σ.cycleCount 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hs4 (Nat.cast_nonneg _)
      have hpair : ∑ ℓ ∈ ({1, 2} : Finset ℕ), (σ.cycleCount ℓ : ℝ) ≤
          ∑ ℓ ∈ Finset.Icc 1 (min k 2), (σ.cycleCount ℓ : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun _ _ _ ↦ Nat.cast_nonneg _)
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1mem
        · rw [Finset.mem_singleton.mp hx']; exact h2mem
      rw [Finset.sum_pair (by decide)] at hpair
      simp only [hk2, ↓reduceIte]
      nlinarith
    · simp only [hk2, ↓reduceIte, add_zero]
      have hsingle : (σ.cycleCount 1 : ℝ) ≤ ∑ ℓ ∈ Finset.Icc 1 (min k 2), (σ.cycleCount ℓ : ℝ) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) h1mem
      nlinarith
  · have hm_le_min : m ≤ min k (2 * m) := le_min hm'.2 (by omega)
    have hsplit_sum :
        ∑ ℓ ∈ Finset.Icc 1 (min k (2 * m)), (σ.cycleCount ℓ : ℝ) =
          (∑ ℓ ∈ Finset.Icc 1 m, (σ.cycleCount ℓ : ℝ)) +
            ∑ ℓ ∈ Finset.Icc (m + 1) (min k (2 * m)), (σ.cycleCount ℓ : ℝ) := by
      rw [← Finset.sum_union]
      · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      · rw [Finset.disjoint_iff_ne]; intro a ha b hb; simp only [Finset.mem_Icc] at ha hb; omega
    have h2m_bound : 2 * (m : ℝ) * s ^ m ≤ (0.04 : ℝ) := two_mul_nat_mul_pow_le hm2 hs0 hs1
    have hsum1 : 2 * s ^ (2 * m) * (∑ ℓ ∈ Finset.Icc 1 m, (ℓ * σ.cycleCount ℓ : ℝ)) ≤
        (0.04 : ℝ) * s ^ m * ∑ ℓ ∈ Finset.Icc 1 m, (σ.cycleCount ℓ : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      have hℓ_le : (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hℓ).2
      have hs_pow : s ^ (2 * m) = s ^ m * s ^ m := by rw [two_mul, pow_add]
      have hcoeff : 2 * s ^ (2 * m) * (ℓ : ℝ) ≤ (0.04 : ℝ) * s ^ m := by
        calc 2 * s ^ (2 * m) * (ℓ : ℝ)
            ≤ 2 * s ^ (2 * m) * (m : ℝ) := by gcongr
          _ = (2 * (m : ℝ) * s ^ m) * s ^ m := by rw [hs_pow]; ring
          _ ≤ (0.04 : ℝ) * s ^ m := mul_le_mul_of_nonneg_right h2m_bound (pow_nonneg hs0 m)
      calc 2 * s ^ (2 * m) * ((ℓ : ℝ) * (σ.cycleCount ℓ : ℝ))
          = (2 * s ^ (2 * m) * (ℓ : ℝ)) * (σ.cycleCount ℓ : ℝ) := by ring
        _ ≤ (0.04 : ℝ) * s ^ m * (σ.cycleCount ℓ : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
    have heven_le : (if Even m then s ^ m * (σ.cycleCount m : ℝ) else 0) ≤
        s ^ m * ∑ ℓ ∈ Finset.Icc 1 m, (σ.cycleCount ℓ : ℝ) := by
      have hm_in : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hsingle : (σ.cycleCount m : ℝ) ≤ ∑ ℓ ∈ Finset.Icc 1 m, (σ.cycleCount ℓ : ℝ) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hm_in
      split_ifs
      · exact mul_le_mul_of_nonneg_left hsingle (pow_nonneg hs0 m)
      · have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 m, (σ.cycleCount ℓ : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        positivity
    have hthird_le :
        (if 2 * m ≤ k then s ^ (4 * m) * (m * σ.cycleCount (2 * m) : ℝ) else 0) ≤
          (1.04 : ℝ) * s ^ m * ∑ ℓ ∈ Finset.Icc (m + 1) (min k (2 * m)), (σ.cycleCount ℓ : ℝ) := by
      split_ifs with h2mk
      · have hmem : 2 * m ∈ Finset.Icc (m + 1) (min k (2 * m)) :=
          Finset.mem_Icc.mpr ⟨by omega, le_min h2mk le_rfl⟩
        have hsingle : (σ.cycleCount (2 * m) : ℝ) ≤
            ∑ ℓ ∈ Finset.Icc (m + 1) (min k (2 * m)), (σ.cycleCount ℓ : ℝ) :=
          Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hmem
        have hs2m : s ^ (2 * m) ≤ 1 :=
          pow_le_one₀ hs0 (hs1.trans (by norm_num))
        have hcoeff : s ^ (4 * m) * (m : ℝ) ≤ (1.04 : ℝ) * s ^ m := by
          have hpow : s ^ (4 * m) = s ^ (2 * m) * s ^ m * s ^ m := by
            rw [show 4 * m = 2 * m + m + m by omega, pow_add, pow_add]
          calc s ^ (4 * m) * (m : ℝ)
              = (m : ℝ) * s ^ m * s ^ (2 * m) * s ^ m := by rw [hpow]; ring
            _ ≤ (0.04 : ℝ) * 1 * s ^ m := by
                have hm_s : (m : ℝ) * s ^ m ≤ (0.04 : ℝ) := by linarith
                have hnn_ms : 0 ≤ (m : ℝ) * s ^ m := by positivity
                gcongr
            _ ≤ (1.04 : ℝ) * s ^ m := by nlinarith [pow_nonneg hs0 m]
        calc s ^ (4 * m) * ((m : ℝ) * (σ.cycleCount (2 * m) : ℝ))
            = (s ^ (4 * m) * (m : ℝ)) * (σ.cycleCount (2 * m) : ℝ) := by ring
          _ ≤ (1.04 : ℝ) * s ^ m * ∑ ℓ ∈ Finset.Icc (m + 1) (min k (2 * m)),
                (σ.cycleCount ℓ : ℝ) :=
              mul_le_mul hcoeff hsingle (Nat.cast_nonneg _) (by positivity)
      · have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.Icc (m + 1) (min k (2 * m)), (σ.cycleCount ℓ : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        positivity
    rw [hsplit_sum, mul_add]
    linarith

end IntegrandsAndComparison

/-! ### 2. TV–Domination Splitting Bound (`eq:termI`, `eq:termII`) -/

section TVDominationSplitting

private lemma peelingVecIntegrand_le_exp_sq_of_sum_le {k : ℕ} {s M : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hM : 0 ≤ M) {z : Fin k → ℕ} (hz : ∑ j : Fin k, (z j : ℝ) ≤ M) :
    peelingVecIntegrand k s z ≤ Real.exp (1.04 * s * M ^ 2) := by
  rw [peelingVecIntegrand_def]
  have hfactor : ∀ j : Fin k,
      (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ)) ^
          (z j) ≤
        Real.exp (1.04 * s * M * (z j : ℝ)) := fun j ↦ by
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)),
        (z i : ℝ) ≤ M :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ Nat.cast_nonneg _)).trans hz
    have hspow : s ^ (j.val + 1) ≤ s := by
      simpa using pow_le_pow_of_le_one hs0 hs1 (show 1 ≤ j.val + 1 by omega)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)),
        (z i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hbase_le : 1 + (1.04 : ℝ) * s ^ (j.val + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ) ≤
        Real.exp (1.04 * s * M) := by
      have h1 : (1.04 : ℝ) * s ^ (j.val + 1) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ) ≤
          1.04 * s * M := by gcongr
      linarith [Real.add_one_le_exp (1.04 * s * M)]
    calc (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)), (z i : ℝ)) ^
            (z j)
        ≤ (Real.exp (1.04 * s * M)) ^ (z j) := pow_le_pow_left₀ (by positivity) hbase_le (z j)
      _ = Real.exp (1.04 * s * M * (z j : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  calc ∏ j : Fin k,
          (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)),
              (z i : ℝ)) ^ (z j)
      ≤ ∏ j : Fin k, Real.exp (1.04 * s * M * (z j : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hfactor j
    _ = Real.exp (∑ j : Fin k, 1.04 * s * M * (z j : ℝ)) := (Real.exp_sum _ _).symm
    _ = Real.exp (1.04 * s * M * ∑ j : Fin k, (z j : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ Real.exp (1.04 * s * M ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        calc 1.04 * s * M * ∑ j : Fin k, (z j : ℝ)
            ≤ 1.04 * s * M * M := by gcongr
          _ = 1.04 * s * M ^ 2 := by ring

/-- **Quantitative finite-volume TV–domination splitting bound** (`eq:termI` + `eq:termII`,
`main.tex:10181, 10201`): for `1 ≤ k < |V|`, `0 ≤ s ≤ 1 / 10`, and `6 ≤ η`,
`∫ σ, peelingVecIntegrand k s (cycleVec k σ) ∂(uniformMeasure V) ≤
  2 * arratiaTavareBound (|V| / k) * exp (1.04 * s * (η * H_k)^2) +
  ∫ z, poissonPeelingIntegrand k s η z ∂(peelingPoissonMeasure k)`. -/
theorem integral_peelingVecIntegrand_cycleVec_le (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {k : ℕ} (hk1 : 1 ≤ k) (hkV : k < Fintype.card V)
    {s η : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 10) (hη : 6 ≤ η) :
    ∫ σ, peelingVecIntegrand k s (Equiv.Perm.cycleVec k σ) ∂(Equiv.Perm.uniformMeasure V) ≤
      2 * Equiv.Perm.arratiaTavareBound ((Fintype.card V : ℝ) / (k : ℝ)) *
          Real.exp (1.04 * s * (η * (harmonic k : ℝ)) ^ 2) +
        ∫ z, poissonPeelingIntegrand k s η z ∂(peelingPoissonMeasure k) := by
  let g : (Fin k → ℕ) → ℝ := peelingVecIntegrand k s
  let S : Set (Fin k → ℕ) := {z | ∑ j : Fin k, (z j : ℝ) < η * (harmonic k : ℝ)}
  let μ : Measure (Fin k → ℕ) := (Equiv.Perm.uniformMeasure V).map (Equiv.Perm.cycleVec k)
  let ν : Measure (Fin k → ℕ) := peelingPoissonMeasure k
  have hmeas_vec : Measurable (Equiv.Perm.cycleVec k : Equiv.Perm V → Fin k → ℕ) :=
    measurable_of_countable _
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmeas_vec.aemeasurable).mpr inferInstance
  have hint_perm : Integrable (fun σ ↦ g (Equiv.Perm.cycleVec k σ)) (Equiv.Perm.uniformMeasure V) :=
    Equiv.Perm.integrable_uniformMeasure _
  have hint_μ : Integrable g μ :=
    (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      hmeas_vec.aemeasurable).mpr hint_perm
  have hint_ν_peel : Integrable (poissonPeelingIntegrand k s η) ν :=
    integrable_poissonPeelingIntegrand hs0 hs1 hη
  have hg_le_peel : ∀ z, g z ≤ poissonPeelingIntegrand k s η z := fun z ↦
    peelingVecIntegrand_le_poissonPeelingIntegrand hs0 (by linarith) z
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ zero_le_one.trans (one_le_peelingVecIntegrand hs0 z)
  have hint_ν_g : Integrable g ν :=
    hint_ν_peel.mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hg_nn z)]; exact hg_le_peel z)
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hsplit : ∫ σ, g (Equiv.Perm.cycleVec k σ) ∂(Equiv.Perm.uniformMeasure V) =
      (∫ z, S.indicator g z ∂μ) + ∫ z, Sᶜ.indicator g z ∂μ := by
    rw [← integral_map hmeas_vec.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      ← integral_add_compl hS_meas hint_μ,
      integral_indicator hS_meas, integral_indicator hS_meas.compl]
  have hH_nn : 0 ≤ (harmonic k : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  let M : ℝ := Real.exp (1.04 * s * (η * (harmonic k : ℝ)) ^ 2)
  have hbound_S : ∀ z, |S.indicator g z| ≤ M := fun z ↦ by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, abs_of_nonneg (hg_nn z)]
      exact peelingVecIntegrand_le_exp_sq_of_sum_le hs0 (hs1.trans (by norm_num))
        (mul_nonneg (by linarith) hH_nn) (le_of_lt hz)
    · rw [Set.indicator_of_notMem hz, abs_zero]
      exact (Real.exp_pos _).le
  have htv_diff : |∫ z, S.indicator g z ∂μ - ∫ z, S.indicator g z ∂ν| ≤
      2 * M * probTvDist μ ν :=
    abs_integral_sub_integral_le_two_mul_probTvDist μ ν
      (measurable_of_countable _) (Real.exp_pos _).le (ae_of_all _ hbound_S) (ae_of_all _ hbound_S)
  have htv_at : probTvDist μ ν ≤
      Equiv.Perm.arratiaTavareBound ((Fintype.card V : ℝ) / (k : ℝ)) := by
    dsimp [μ, ν]
    rw [peelingPoissonMeasure_eq_poissonCycleMeasure]
    exact Equiv.Perm.probTvDist_map_cycleVec_poissonCycleMeasure_le V hk1 hkV
  have htermI : ∫ z, S.indicator g z ∂μ ≤
      2 * Equiv.Perm.arratiaTavareBound ((Fintype.card V : ℝ) / (k : ℝ)) * M +
        ∫ z, S.indicator (poissonPeelingIntegrand k s η) z ∂ν := by
    have h1 : ∫ z, S.indicator g z ∂μ ≤ ∫ z, S.indicator g z ∂ν + 2 * M * probTvDist μ ν := by
      linarith [(le_abs_self _).trans htv_diff]
    have h2 : 2 * M * probTvDist μ ν ≤
        2 * Equiv.Perm.arratiaTavareBound ((Fintype.card V : ℝ) / (k : ℝ)) * M := by
      have hM_nn : 0 ≤ M := (Real.exp_pos _).le
      calc 2 * M * probTvDist μ ν
          = 2 * probTvDist μ ν * M := by ring
        _ ≤ 2 * Equiv.Perm.arratiaTavareBound ((Fintype.card V : ℝ) / (k : ℝ)) * M := by gcongr
    have h3 : ∫ z, S.indicator g z ∂ν ≤ ∫ z, S.indicator (poissonPeelingIntegrand k s η) z ∂ν :=
      integral_mono (hint_ν_g.indicator hS_meas) (hint_ν_peel.indicator hS_meas) fun z ↦ by
        by_cases hz : z ∈ S
        · simp [hz, hg_le_peel z]
        · simp [hz]
    linarith
  have htermII : ∫ z, Sᶜ.indicator g z ∂μ ≤
      ∫ z, Sᶜ.indicator (poissonPeelingIntegrand k s η) z ∂ν := by
    have hmap : ∫ z, Sᶜ.indicator g z ∂μ =
        ∫ σ, Sᶜ.indicator g (Equiv.Perm.cycleVec k σ) ∂(Equiv.Perm.uniformMeasure V) := by
      rw [← integral_map hmeas_vec.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    have hdom := Equiv.Perm.integral_cycleVec_uniformMeasure_le V (k := k)
      (g := Sᶜ.indicator g) (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn z) z)
      (by
        rw [← peelingPoissonMeasure_eq_poissonCycleMeasure]
        exact hint_ν_g.indicator hS_meas.compl)
    rw [← peelingPoissonMeasure_eq_poissonCycleMeasure] at hdom
    have hmul_int : Real.exp (harmonic k : ℝ) * ∫ z, Sᶜ.indicator g z ∂ν =
        ∫ z, Real.exp (harmonic k : ℝ) * Sᶜ.indicator g z ∂ν :=
      (integral_const_mul _ _).symm
    have hpt : ∀ z, Real.exp (harmonic k : ℝ) * Sᶜ.indicator g z ≤
        Sᶜ.indicator (poissonPeelingIntegrand k s η) z := fun z ↦ by
      by_cases hz : z ∈ Sᶜ
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
          ← peelingVecIntegrand_mul_exp_eq_poissonPeelingIntegrand]
        have hsum_ge : η * (harmonic k : ℝ) ≤ ∑ j : Fin k, (z j : ℝ) := by
          simpa [S] using hz
        have hdiv : (harmonic k : ℝ) ≤ (∑ j : Fin k, (z j : ℝ)) / η :=
          (le_div_iff₀ (by linarith)).mpr (by linarith)
        rw [mul_comm (Real.exp (harmonic k : ℝ)) (g z)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) (hg_nn z)
      · simp [hz]
    have hle_nu : ∫ z, Real.exp (harmonic k : ℝ) * Sᶜ.indicator g z ∂ν ≤
        ∫ z, Sᶜ.indicator (poissonPeelingIntegrand k s η) z ∂ν :=
      integral_mono ((hint_ν_g.indicator hS_meas.compl).const_mul _)
        (hint_ν_peel.indicator hS_meas.compl) hpt
    linarith
  have hcombine : (∫ z, S.indicator (poissonPeelingIntegrand k s η) z ∂ν) +
      (∫ z, Sᶜ.indicator (poissonPeelingIntegrand k s η) z ∂ν) =
      ∫ z, poissonPeelingIntegrand k s η z ∂ν := by
    rw [integral_indicator hS_meas, integral_indicator hS_meas.compl,
      integral_add_compl hS_meas hint_ν_peel]
  dsimp only [g, M] at hsplit htermI htermII hcombine
  linarith

/-- Quantitative finite-volume bridge for `orbitPseudoforestProduct` (`1 ≤ k < |V|`,
`0 ≤ s ≤ 1 / 10`, `6 ≤ η`). -/
theorem integral_orbitPseudoforestProduct_le (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {k : ℕ} (hk1 : 1 ≤ k) (hkV : k < Fintype.card V)
    {s η : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 10) (hη : 6 ≤ η) :
    ∫ σ, orbitPseudoforestProduct σ k s ∂(Equiv.Perm.uniformMeasure V) ≤
      2 * Equiv.Perm.arratiaTavareBound ((Fintype.card V : ℝ) / (k : ℝ)) *
          Real.exp (1.04 * s * (η * (harmonic k : ℝ)) ^ 2) +
        ∫ z, poissonPeelingIntegrand k s η z ∂(peelingPoissonMeasure k) := by
  have hint_mono : ∫ σ, orbitPseudoforestProduct σ k s ∂(Equiv.Perm.uniformMeasure V) ≤
      ∫ σ, peelingVecIntegrand k s (Equiv.Perm.cycleVec k σ) ∂(Equiv.Perm.uniformMeasure V) :=
    integral_mono (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _)
      fun σ ↦ orbitPseudoforestProduct_le_peelingVecIntegrand σ k hs0 hs1
  exact hint_mono.trans (integral_peelingVecIntegrand_cycleVec_le V hk1 hkV hs0 hs1 hη)

end TVDominationSplitting

/-! ### 3. Proposition `prop:jkbound` (`eq:jkbound1`, `eq:jkbound2`) -/

section PropositionJkBound

private lemma tendsto_log_pow_div_id_zero (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m / (n : ℝ)) atTop (𝓝 0) := by
  let r : ℝ := 1 / ((m : ℝ) + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hneg : Tendsto (fun n : ℕ ↦ ((m : ℝ) + 1) ^ m * (n : ℝ) ^ (-r)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hr_pos).comp tendsto_natCast_atTop_atTop).const_mul
      (((m : ℝ) + 1) ^ m)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hneg
  · by_cases hn : n = 0
    · simp [hn]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_nonneg (pow_nonneg (Real.log_nonneg hn1) m) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_le : Real.log (n : ℝ) ≤ ((m : ℝ) + 1) * (n : ℝ) ^ r := by
      have h1 : Real.log ((n : ℝ) ^ r) ≤ (n : ℝ) ^ r := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos r)]
      rw [Real.log_rpow hn_pos] at h1
      calc Real.log (n : ℝ) = ((m : ℝ) + 1) * (r * Real.log (n : ℝ)) := by
            dsimp [r]; field_simp
        _ ≤ ((m : ℝ) + 1) * (n : ℝ) ^ r := by gcongr
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hpow : (Real.log (n : ℝ)) ^ m ≤ ((m : ℝ) + 1) ^ m * ((n : ℝ) ^ r) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlog_nn hlog_le m
    have hrpow : ((n : ℝ) ^ r) ^ m * (n : ℝ)⁻¹ = (n : ℝ) ^ (-r) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ r), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      congr 1; dsimp [r]; field_simp; ring
    rw [div_eq_mul_inv]
    calc (Real.log (n : ℝ)) ^ m * (n : ℝ)⁻¹
        ≤ (((m : ℝ) + 1) ^ m * ((n : ℝ) ^ r) ^ m) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((m : ℝ) + 1) ^ m * (((n : ℝ) ^ r) ^ m * (n : ℝ)⁻¹) := by ring
      _ = ((m : ℝ) + 1) ^ m * (n : ℝ) ^ (-r) := by rw [hrpow]

private lemma tendsto_ratio_div_atTop {k : ℕ → ℕ}
    (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (Real.log (k n : ℝ)) ^ 4 / (n : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) atTop atTop := by
  have hk_div_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hk_rate
    filter_upwards [hk_top.eventually_ge_atTop 3, eventually_ge_atTop 1] with n hkn _
    have hlog1 : 1 ≤ Real.log (k n : ℝ) :=
      (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < k n))).mpr
        (by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (k n : ℝ) by exact_mod_cast hkn])
    have hlog4 : 1 ≤ Real.log (k n : ℝ) ^ 4 := one_le_pow₀ hlog1
    have h1 : (k n : ℝ) ≤ (k n : ℝ) * Real.log (k n : ℝ) ^ 4 :=
      le_mul_of_one_le_right (by positivity) hlog4
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hgt0 : ∀ᶠ n in atTop, 0 < (k n : ℝ) / (n : ℝ) := by
    filter_upwards [hk_top.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hkn hn1
    exact div_pos (by exact_mod_cast hkn) (by exact_mod_cast hn1)
  have hnhds : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_div_zero hgt0
  have hinv := tendsto_inv_nhdsGT_zero.comp hnhds
  simpa [Function.comp_def, inv_div] using hinv

private lemma tv_peeling_error_tendsto_zero {k : ℕ → ℕ} {s : ℕ → ℝ}
    (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (Real.log (k n : ℝ)) ^ 4 / (n : ℝ))
      atTop (𝓝 0))
    (hs0 : ∀ᶠ n in atTop, 0 ≤ s n) (hs1 : ∀ᶠ n in atTop, s n ≤ 1 / 10) :
    let η : ℕ → ℝ := fun n : ℕ ↦ Real.log (k n : ℝ) * √(Real.log ((n : ℝ) / (k n : ℝ)))
    Tendsto η atTop atTop ∧
    Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / η n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
      2 * Equiv.Perm.arratiaTavareBound ((n : ℝ) / (k n : ℝ)) *
        Real.exp (1.04 * s n * (η n * (harmonic (k n) : ℝ)) ^ 2)) atTop (𝓝 0) := by
  intro η
  let x : ℕ → ℝ := fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)
  have hx_top : Tendsto x atTop atTop := tendsto_ratio_div_atTop hk_top hk_rate
  have hlogk_top : Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk_top)
  have hlogx_top : Tendsto (fun n : ℕ ↦ Real.log (x n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hx_top
  have hsqrt_top : Tendsto (fun n : ℕ ↦ √(Real.log (x n))) atTop atTop :=
    tendsto_atTop.mpr fun B ↦
      (hlogx_top.eventually_ge_atTop (max B 0 ^ 2)).mono fun n hn ↦ by
        by_cases hB : B ≤ 0
        · exact hB.trans (Real.sqrt_nonneg _)
        · push Not at hB
          rw [max_eq_left hB.le] at hn
          exact (Real.sqrt_sq hB.le) ▸ Real.sqrt_le_sqrt hn
  have hη_top : Tendsto η atTop atTop := hlogk_top.atTop_mul_atTop₀ hsqrt_top
  have hlog_η : Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / η n) atTop (𝓝 0) := by
    have hinv_zero : Tendsto (fun n : ℕ ↦ (√(Real.log (x n)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_top
    refine hinv_zero.congr' ?_
    filter_upwards [hk_top.eventually_ge_atTop 3, hx_top.eventually_ge_atTop 3] with n hkn hxn
    have hlk : 0 < Real.log (k n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k n))
    have hsl : 0 < √(Real.log (x n)) := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
    dsimp [η, x]
    field_simp [hlk.ne', hsl.ne']
  have hxlogx_top : Tendsto (fun n : ℕ ↦ x n * Real.log (x n)) atTop atTop :=
    hx_top.atTop_mul_atTop₀ hlogx_top
  have hF_log := Equiv.Perm.tendsto_log_arratiaTavareBound_div_mul_log.comp hx_top
  have hF_half : ∀ᶠ n in atTop,
      Real.log (Equiv.Perm.arratiaTavareBound (x n)) / (x n * Real.log (x n)) ≤ -(1 / 2 : ℝ) :=
    (hF_log.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < -(1 / 2)))).mono fun _ h ↦ h.le
  have hmain_exp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(1 / 4 : ℝ) * (x n * Real.log (x n))))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ -(1 / 4 : ℝ) * (x n * Real.log (x n))) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hxlogx_top
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp harg
  have htv_zero : Tendsto (fun n : ℕ ↦
      2 * Equiv.Perm.arratiaTavareBound (x n) *
        Real.exp (1.04 * s n * (η n * (harmonic (k n) : ℝ)) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hmain_exp_zero.const_mul (2 : ℝ))
    · filter_upwards [hx_top.eventually_ge_atTop 0] with n hxn
      exact mul_nonneg (mul_nonneg (by norm_num) (Equiv.Perm.arratiaTavareBound_nonneg hxn))
        (Real.exp_pos _).le
    · filter_upwards [hk_top.eventually_ge_atTop 3, hx_top.eventually_ge_atTop 3, hs0, hs1,
        hF_half, hk_rate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
        n hkn hxn hs0n hs1n hFn hrate
      have hF_pos : 0 < Equiv.Perm.arratiaTavareBound (x n) := by
        rw [Equiv.Perm.arratiaTavareBound_def]
        have h1 : 0 ≤ √(2 * π * (Nat.ceil (x n) : ℝ)) * (2 : ℝ) ^ (Nat.ceil (x n) - 1) /
            ((Nat.ceil (x n) - 1).factorial : ℝ) := by positivity
        have h2 : (0 : ℝ) < 1 / ((Nat.ceil (x n)).factorial : ℝ) :=
          one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
        have h3 : 0 ≤ 3 * (x n / Real.exp 1) ^ (-x n) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
        linarith
      have hlk1 : 1 ≤ Real.log (k n : ℝ) :=
        (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < k n))).mpr
          (by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (k n : ℝ) by exact_mod_cast hkn])
      have hlx_pos : 0 < Real.log (x n) := Real.log_pos (by linarith)
      have hxlogx_pos : 0 < x n * Real.log (x n) := mul_pos (by linarith) hlx_pos
      have hF_exp : Equiv.Perm.arratiaTavareBound (x n) ≤
          Real.exp (-(1 / 2 : ℝ) * (x n * Real.log (x n))) := by
        rw [← Real.exp_log hF_pos, Real.exp_le_exp]
        exact (div_le_iff₀ hxlogx_pos).mp hFn
      have hH_le : (harmonic (k n) : ℝ) ≤ 2 * Real.log (k n : ℝ) :=
        (harmonic_le_one_add_log (k n)).trans (by linarith)
      have hH_nn : 0 ≤ (harmonic (k n) : ℝ) := by
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        exact Finset.sum_nonneg fun _ _ ↦ by positivity
      have hη_nn : 0 ≤ η n := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      have hηH_sq : (η n * (harmonic (k n) : ℝ)) ^ 2 ≤
          4 * (Real.log (k n : ℝ)) ^ 4 * Real.log (x n) := by
        have h1 : η n * (harmonic (k n) : ℝ) ≤
            2 * (Real.log (k n : ℝ)) ^ 2 * √(Real.log (x n)) := by
          calc η n * (harmonic (k n) : ℝ)
              ≤ η n * (2 * Real.log (k n : ℝ)) := mul_le_mul_of_nonneg_left hH_le hη_nn
            _ = 2 * (Real.log (k n : ℝ)) ^ 2 * √(Real.log (x n)) := by dsimp [η]; ring
        have h2 : (η n * (harmonic (k n) : ℝ)) ^ 2 ≤
            (2 * (Real.log (k n : ℝ)) ^ 2 * √(Real.log (x n))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hη_nn hH_nn) h1 2
        refine h2.trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt hlx_pos.le]
        ring
      have h_err_exp : 1.04 * s n * (η n * (harmonic (k n) : ℝ)) ^ 2 ≤
          (1 / 4 : ℝ) * (x n * Real.log (x n)) := by
        have hlog4_le : Real.log (k n : ℝ) ^ 4 ≤ (1 / 4 : ℝ) * x n := by
          have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast (by omega : 0 < k n)
          have hrat : Real.log (k n : ℝ) ^ 4 / x n =
              (k n : ℝ) * Real.log (k n : ℝ) ^ 4 / (n : ℝ) := by
            dsimp [x]
            field_simp [hk_pos.ne']
          rw [← hrat] at hrate
          exact (div_le_iff₀ (by linarith : 0 < x n)).mp hrate.le
        calc 1.04 * s n * (η n * (harmonic (k n) : ℝ)) ^ 2
            ≤ 1.04 * (1 / 10 : ℝ) * (4 * (Real.log (k n : ℝ)) ^ 4 * Real.log (x n)) := by gcongr
          _ = 0.416 * Real.log (k n : ℝ) ^ 4 * Real.log (x n) := by ring
          _ ≤ 1 * ((1 / 4 : ℝ) * x n) * Real.log (x n) := by gcongr; norm_num
          _ = (1 / 4 : ℝ) * (x n * Real.log (x n)) := by ring
      calc 2 * Equiv.Perm.arratiaTavareBound (x n) *
              Real.exp (1.04 * s n * (η n * (harmonic (k n) : ℝ)) ^ 2)
          ≤ 2 * Real.exp (-(1 / 2 : ℝ) * (x n * Real.log (x n))) *
              Real.exp ((1 / 4 : ℝ) * (x n * Real.log (x n))) := by gcongr
        _ = 2 * Real.exp (-(1 / 4 : ℝ) * (x n * Real.log (x n))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact ⟨hη_top, hlog_η, htv_zero⟩

private lemma isBigO_integral_orbitPseudoforestProduct_of_tendsto
    (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, MeasurableSpace (Equiv.Perm (V n))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (V n))]
    (hcard : ∀ n, Fintype.card (V n) = n)
    {k : ℕ → ℕ} {s : ℕ → ℝ}
    (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (Real.log (k n : ℝ)) ^ 4 / (n : ℝ))
      atTop (𝓝 0))
    (hs0 : ∀ᶠ n in atTop, 0 ≤ s n) (hs1 : ∀ᶠ n in atTop, s n ≤ 1 / 10) :
    (fun n ↦ ∫ σ : Equiv.Perm (V n),
        orbitPseudoforestProduct σ (k n) (s n) ∂(Equiv.Perm.uniformMeasure (V n)))
      =O[atTop] (1 : ℕ → ℝ) := by
  let η : ℕ → ℝ := fun n : ℕ ↦ Real.log (k n : ℝ) * √(Real.log ((n : ℝ) / (k n : ℝ)))
  obtain ⟨hη_top, hlog_η, htv_zero⟩ := tv_peeling_error_tendsto_zero hk_top hk_rate hs0 hs1
  have hpeel_O : (fun n ↦ ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z
      ∂(peelingPoissonMeasure (k n))) =O[atTop] (1 : ℕ → ℝ) :=
    isBigO_integral_poissonPeelingIntegrand hs0 hs1 hη_top hlog_η
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hpeel_O
  have hx_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) atTop atTop :=
    tendsto_ratio_div_atTop hk_top hk_rate
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 + max C 0, ?_⟩
  filter_upwards [hk_top.eventually_ge_atTop 1, hx_top.eventually_gt_atTop 1, hs0, hs1,
    hη_top.eventually_ge_atTop 6, htv_zero.eventually (gt_mem_nhds zero_lt_one), hC] with
    n hk1 hxn hs0n hs1n hηn htvn hCn
  have hk_lt_n : k n < Fintype.card (V n) := by
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk1
    have hlt_real : (k n : ℝ) < (n : ℝ) := by
      have h := (lt_div_iff₀ hk_pos).mp hxn
      linarith
    have hlt : k n < n := by exact_mod_cast hlt_real
    rwa [hcard n]
  have hbd := integral_orbitPseudoforestProduct_le (V n) hk1 hk_lt_n hs0n hs1n hηn
  have hnn : 0 ≤ ∫ σ : Equiv.Perm (V n),
      orbitPseudoforestProduct σ (k n) (s n) ∂(Equiv.Perm.uniformMeasure (V n)) :=
    integral_nonneg fun σ ↦ zero_le_one.trans (one_le_orbitPseudoforestProduct σ (k n) hs0n)
  simp only [Pi.one_apply, norm_one, mul_one] at hCn ⊢
  rw [Real.norm_of_nonneg hnn]
  have hC_le : ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z ∂(peelingPoissonMeasure (k n)) ≤
      max C 0 := (le_abs_self _).trans (hCn.trans (le_max_left C 0))
  rw [hcard n] at hbd
  linarith

private lemma tendsto_integral_orbitPseudoforestProduct_one_of_tendsto
    (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, MeasurableSpace (Equiv.Perm (V n))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (V n))]
    (hcard : ∀ n, Fintype.card (V n) = n)
    {k : ℕ → ℕ} {s : ℕ → ℝ}
    (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (Real.log (k n : ℝ)) ^ 4 / (n : ℝ))
      atTop (𝓝 0))
    (hs0 : ∀ᶠ n in atTop, 0 ≤ s n) (hs_zero : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ σ : Equiv.Perm (V n),
        orbitPseudoforestProduct σ (k n) (s n) ∂(Equiv.Perm.uniformMeasure (V n)))
      atTop (𝓝 1) := by
  let η : ℕ → ℝ := fun n : ℕ ↦ Real.log (k n : ℝ) * √(Real.log ((n : ℝ) / (k n : ℝ)))
  have hs1 : ∀ᶠ n in atTop, s n ≤ 1 / 10 :=
    (hs_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))).mono fun _ h ↦ h.le
  obtain ⟨hη_top, hlog_η, htv_zero⟩ := tv_peeling_error_tendsto_zero hk_top hk_rate hs0 hs1
  have hpeel_one : Tendsto (fun n ↦ ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z
      ∂(peelingPoissonMeasure (k n))) atTop (𝓝 1) :=
    tendsto_integral_poissonPeelingIntegrand_one hs0 hs_zero hη_top hlog_η
  have hupper : Tendsto (fun n : ℕ ↦
      2 * Equiv.Perm.arratiaTavareBound ((n : ℝ) / (k n : ℝ)) *
          Real.exp (1.04 * s n * (η n * (harmonic (k n) : ℝ)) ^ 2) +
        ∫ z, poissonPeelingIntegrand (k n) (s n) (η n) z ∂(peelingPoissonMeasure (k n)))
      atTop (𝓝 1) := by
    simpa only [zero_add] using htv_zero.add hpeel_one
  have hx_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) atTop atTop :=
    tendsto_ratio_div_atTop hk_top hk_rate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hs0] with n hs0n
    have h1 : ∫ _σ : Equiv.Perm (V n), (1 : ℝ) ∂(Equiv.Perm.uniformMeasure (V n)) = 1 := by
      simp
    rw [← h1]
    exact integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦
        one_le_orbitPseudoforestProduct σ (k n) hs0n
  · filter_upwards [hk_top.eventually_ge_atTop 1, hx_top.eventually_gt_atTop 1, hs0, hs1,
      hη_top.eventually_ge_atTop 6] with n hk1 hxn hs0n hs1n hηn
    have hk_lt_n : k n < Fintype.card (V n) := by
      have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk1
      have hlt_real : (k n : ℝ) < (n : ℝ) := by
        have h := (lt_div_iff₀ hk_pos).mp hxn
        linarith
      have hlt : k n < n := by exact_mod_cast hlt_real
      rwa [hcard n]
    have hbd := integral_orbitPseudoforestProduct_le (V n) hk1 hk_lt_n hs0n hs1n hηn
    rwa [hcard n] at hbd

private lemma max_floor_log_props {k : ℕ → ℕ}
    (hk_rate : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (Real.log (k n : ℝ)) ^ 4 / (n : ℝ))
      atTop (𝓝 0)) :
    let k' : ℕ → ℕ := fun n ↦ max (k n) ⌊Real.log (n : ℝ)⌋₊
    Tendsto k' atTop atTop ∧
    Tendsto (fun n : ℕ ↦ (k' n : ℝ) * (Real.log (k' n : ℝ)) ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
  intro k'
  have hlog_top : Tendsto (fun n : ℕ ↦ ⌊Real.log (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hk'_top : Tendsto k' atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right (k n) ⌊Real.log (n : ℝ)⌋₊) hlog_top
  have hlog5 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 5 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_log_pow_div_id_zero 5
  have hfloor_rate : Tendsto (fun n : ℕ ↦
      (⌊Real.log (n : ℝ)⌋₊ : ℝ) * (Real.log (⌊Real.log (n : ℝ)⌋₊ : ℝ)) ^ 4 / (n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by
      have hlog4 : 0 ≤ (Real.log (⌊Real.log (n : ℝ)⌋₊ : ℝ)) ^ 4 := by
        rcases eq_or_ne ⌊Real.log (n : ℝ)⌋₊ 0 with h0 | hne
        · simp [h0]
        · have h1 : (1 : ℝ) ≤ (⌊Real.log (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          exact pow_nonneg (Real.log_nonneg h1) 4
      positivity) ?_ hlog5
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog1 : 1 ≤ Real.log (n : ℝ) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr
        (by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    have hfl_le : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (by linarith)
    have hfl_ge1 : (1 : ℝ) ≤ (⌊Real.log (n : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast Nat.le_floor (by exact_mod_cast hlog1)
    have hlog_fl_le : Real.log (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) :=
      (Real.log_le_log (by linarith) hfl_le).trans
        (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (n : ℝ))])
    have hlog_fl_nn : 0 ≤ Real.log (⌊Real.log (n : ℝ)⌋₊ : ℝ) := Real.log_nonneg hfl_ge1
    calc (⌊Real.log (n : ℝ)⌋₊ : ℝ) * (Real.log (⌊Real.log (n : ℝ)⌋₊ : ℝ)) ^ 4 / (n : ℝ)
        ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 4 / (n : ℝ) := by gcongr
      _ = (Real.log (n : ℝ)) ^ 5 / (n : ℝ) := by ring
  have hk'_rate : Tendsto (fun n : ℕ ↦ (k' n : ℝ) * (Real.log (k' n : ℝ)) ^ 4 / (n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by
      have hlog4 : 0 ≤ (Real.log (k' n : ℝ)) ^ 4 := by
        rcases eq_or_ne (k' n) 0 with h0 | hne
        · simp [h0]
        · have h1 : (1 : ℝ) ≤ (k' n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          exact pow_nonneg (Real.log_nonneg h1) 4
      positivity) (Eventually.of_forall fun n ↦ ?_) (by simpa using hk_rate.add hfloor_rate)
    have hnn_m : ∀ m : ℕ, 0 ≤ (m : ℝ) * (Real.log (m : ℝ)) ^ 4 / (n : ℝ) := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
        exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg h1) 4))
          (Nat.cast_nonneg n)
    rcases le_total (k n) ⌊Real.log (n : ℝ)⌋₊ with h | h
    · rw [show k' n = ⌊Real.log (n : ℝ)⌋₊ from max_eq_right h]
      linarith [hnn_m (k n)]
    · rw [show k' n = k n from max_eq_left h]
      linarith [hnn_m ⌊Real.log (n : ℝ)⌋₊]
  exact ⟨hk'_top, hk'_rate⟩

/-- **Proposition `prop:jkbound` (`eq:jkbound1`, `main.tex:4995-5002`)**: if
`k_n (log k_n)^4 / n → 0` and eventually `0 ≤ s_n ≤ 1 / 10`, then
`E_{σ ~ Unif(S_n)}[orbitPseudoforestProduct σ (k_n) (s_n)] = O(1)`. -/
theorem isBigO_integral_orbitPseudoforestProduct
    (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, MeasurableSpace (Equiv.Perm (V n))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (V n))]
    (hcard : ∀ n, Fintype.card (V n) = n)
    {k : ℕ → ℕ} {s : ℕ → ℝ}
    (hk_rate : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (Real.log (k n : ℝ)) ^ 4 / (n : ℝ))
      atTop (𝓝 0))
    (hs0 : ∀ᶠ n in atTop, 0 ≤ s n) (hs1 : ∀ᶠ n in atTop, s n ≤ 1 / 10) :
    (fun n ↦ ∫ σ : Equiv.Perm (V n),
        orbitPseudoforestProduct σ (k n) (s n) ∂(Equiv.Perm.uniformMeasure (V n)))
      =O[atTop] (1 : ℕ → ℝ) := by
  let k' : ℕ → ℕ := fun n ↦ max (k n) ⌊Real.log (n : ℝ)⌋₊
  obtain ⟨hk'_top, hk'_rate⟩ := max_floor_log_props hk_rate
  have hO' := isBigO_integral_orbitPseudoforestProduct_of_tendsto V hcard hk'_top hk'_rate hs0 hs1
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO'
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hs0, hC] with n hs0n hCn
  have hle : ∫ σ : Equiv.Perm (V n),
        orbitPseudoforestProduct σ (k n) (s n) ∂(Equiv.Perm.uniformMeasure (V n)) ≤
      ∫ σ : Equiv.Perm (V n),
        orbitPseudoforestProduct σ (k' n) (s n) ∂(Equiv.Perm.uniformMeasure (V n)) :=
    integral_mono (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _)
      fun σ ↦ orbitPseudoforestProduct_mono_k σ (le_max_left _ _) hs0n
  have hnn : 0 ≤ ∫ σ : Equiv.Perm (V n),
      orbitPseudoforestProduct σ (k n) (s n) ∂(Equiv.Perm.uniformMeasure (V n)) :=
    integral_nonneg fun σ ↦ zero_le_one.trans (one_le_orbitPseudoforestProduct σ (k n) hs0n)
  have hnn' : 0 ≤ ∫ σ : Equiv.Perm (V n),
      orbitPseudoforestProduct σ (k' n) (s n) ∂(Equiv.Perm.uniformMeasure (V n)) :=
    integral_nonneg fun σ ↦ zero_le_one.trans (one_le_orbitPseudoforestProduct σ (k' n) hs0n)
  simp only [Pi.one_apply, norm_one, mul_one] at hCn ⊢
  rw [Real.norm_of_nonneg hnn]
  rw [Real.norm_of_nonneg hnn'] at hCn
  exact hle.trans hCn

/-- **Proposition `prop:jkbound` (`eq:jkbound2`, `main.tex:5003-5006`)**: if
`k_n (log k_n)^4 / n → 0`, eventually `0 ≤ s_n`, and `s_n → 0`, then
`E_{σ ~ Unif(S_n)}[orbitPseudoforestProduct σ (k_n) (s_n)] → 1`. -/
theorem tendsto_integral_orbitPseudoforestProduct_one
    (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, MeasurableSpace (Equiv.Perm (V n))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (V n))]
    (hcard : ∀ n, Fintype.card (V n) = n)
    {k : ℕ → ℕ} {s : ℕ → ℝ}
    (hk_rate : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (Real.log (k n : ℝ)) ^ 4 / (n : ℝ))
      atTop (𝓝 0))
    (hs0 : ∀ᶠ n in atTop, 0 ≤ s n) (hs_zero : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ σ : Equiv.Perm (V n),
        orbitPseudoforestProduct σ (k n) (s n) ∂(Equiv.Perm.uniformMeasure (V n)))
      atTop (𝓝 1) := by
  let k' : ℕ → ℕ := fun n ↦ max (k n) ⌊Real.log (n : ℝ)⌋₊
  obtain ⟨hk'_top, hk'_rate⟩ := max_floor_log_props hk_rate
  have hlim' := tendsto_integral_orbitPseudoforestProduct_one_of_tendsto
    V hcard hk'_top hk'_rate hs0 hs_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' ?_ ?_
  · filter_upwards [hs0] with n hs0n
    have h1 : ∫ _σ : Equiv.Perm (V n), (1 : ℝ) ∂(Equiv.Perm.uniformMeasure (V n)) = 1 := by
      simp
    rw [← h1]
    exact integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦
        one_le_orbitPseudoforestProduct σ (k n) hs0n
  · filter_upwards [hs0] with n hs0n
    exact integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦
        orbitPseudoforestProduct_mono_k σ (le_max_left _ _) hs0n

end PropositionJkBound

end Papers.arxiv_2008_10097
