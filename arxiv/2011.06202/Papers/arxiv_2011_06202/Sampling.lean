module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Tzamos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Ilias Zadik, "Optimal Private Median Estimation under Minimal
   Distributional Assumptions", arXiv:2011.06202v1, https://arxiv.org/abs/2011.06202. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06202.Defs
public import Papers.arxiv_2011_06202.ExtensionMechanism
public import Papers.arxiv_2011_06202.TypicalHamming
public import Papers.arxiv_2011_06202.Samplers
public import PaperLib.Probability.Distributions.TruncatedLaplace
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mixture Decompositions and Exact Sampling Reductions (`arXiv:2011.06202v1`)

Formalizes the constructive sampling decompositions of `restrictedMech` and `explicitExtendedMech`:

1. **Three-Component Mixture (`Algorithm 2` / `Lemma 4.5`)**: partitions `mechDomain R C r`
   around `leftMedian X` with repaired crossover radius `(3 / 2) * r` (`restrictedMixtureMech`,
   `restrictedMech_eq_mixture`, `restrictedMixtureMech_eq_map_sampler`).
2. **Piecewise-Affine `hkFun` Decomposition (`Eq. (4.1)`)**: expresses `unnormalizedExponent`
   and `unnormalizedDensity` as the minimum over `nonemptyLevels` of four-piece affine `hkFun`.
3. **Quadratic Partition (`concatenation_laplacian`)**: partitions `mechDomain R C r` into at most
   `8 * n ^ 2 + 4 * n + 2` `ConcatPiece` intervals with density `Real.exp (p.alpha * ω + p.beta)`.
4. **Truncated-Exponential Mixture (`Algorithm 7`)**: identifies `explicitExtendedMech` with the
   piece-mass-weighted mixture of `truncExpMeasure` (`explicitExtendedMech_eq_truncExp_mixture`,
   `explicitExtendedMech_eq_map_sampler`).

## Source correspondence

Formalized from `arXiv:2011.06202v1` (`MainAlgorithm.tex`):
- `Lemma 4.5` and `Algorithm 2` (`120-211`): `restrictedLeftMass`,
  `restrictedCenterMass`, `restrictedRightMass`, `restrictedMixtureMass`,
  `restrictedMixtureWeights`, `restrictedMixtureMech`, `restrictedMixtureSampler`,
  `restrictedMech_eq_mixture`, `restrictedMixtureMech_eq_map_sampler`,
  `restrictedMech_eq_map_sampler`.
- `Eq. (4.1)` and `Definition 4.11` (`524-558, 604-621`):
  `levelSet`, `nonemptyLevels`, `levelInf`, `levelSup`, `hkFun`,
  `unnormalizedExponent_eq_min_hkFun`, `unnormalizedDensity_eq_exp_min_hkFun`,
  `hkFun_eq_piecewise_affine`.
- `Lemma 4.2`, `Lemma 4.12`, `Algorithm 5`, and `Algorithm 6` (`72-79, 533-700`): `ConcatPiece`,
  `concatBreakpointSet`, `concatBreakpoints`, `concatPieceAt`, `concatPieces`,
  `concatPieces_length_le`, `concatenation_laplacian`.
- `Lemma 4.13` and `Algorithm 7` (`701-732`): `extendedPieceMass`, `extendedMixtureTotalMass`,
  `extendedMixtureWeights`, `extendedMixtureSampler`, `explicitExtendedMech_eq_truncExp_mixture`,
  `explicitExtendedMech_eq_map_sampler`.

## Formalization notes

- `MainAlgorithm.tex:157-158, 554, 593-594, 615-618` writes crossover radius `3 * C * r` matching
  the literal `L * r * n` cap (refuted in `Errata.lean`); under the repaired `ε / 2`-DP cap
  `L * r * n / (2 * C)` from `Defs.lean`, the crossover radius is `(3 / 2) * r`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_06202

/-! ### Shared Finite-Mixture and Product-Sampler Helpers -/

section Helpers

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (A : Set ℝ) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, add_apply, ih, Finset.sum_insert hat]

private lemma withDensity_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    (∑ i ∈ s, volume.withDensity (f i)) = volume.withDensity (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hft : ∀ i ∈ t, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = f a + fun ω ↦ ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert hat
    rw [Finset.sum_insert hat, ih hft, hsum, ← withDensity_add_left (hf a (mem_insert_self a t))]

private lemma intervalIntegral_exp_affine (α β c d : ℝ) :
    ∫ ω in c..d, Real.exp (α * ω + β) =
      if α = 0 then Real.exp β * (d - c)
      else (Real.exp (α * d + β) - Real.exp (α * c + β)) / α := by
  have hcont : Continuous fun ω : ℝ ↦ Real.exp (α * ω + β) := by fun_prop
  by_cases hα : α = 0
  · simp [hα, mul_comm]
  · rw [ite_eq_right hα]
    have hderiv : ∀ ω ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ ↦ Real.exp (α * t + β) / α) (Real.exp (α * ω + β)) ω := fun ω _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ α * t + β) α ω := by
        simpa using ((hasDerivAt_id' ω).const_mul α).add_const β
      convert (h1.exp).div_const α using 1; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable c d)]; ring

private lemma intervalIntegral_sum_adjacent_aux (f : ℕ → ℝ) {g : ℝ → ℝ} :
    ∀ m : ℕ, (∀ i < m, IntervalIntegrable g volume (f i) (f (i + 1))) →
      (∑ i : Fin m, ∫ ω in f i.1..f (i.1 + 1), g ω = ∫ ω in f 0..f m, g ω) ∧
        IntervalIntegrable g volume (f 0) (f m)
  | 0, _ => ⟨by simp, IntervalIntegrable.refl⟩
  | k + 1, hg => by
    obtain ⟨ih_s, ih_i⟩ :=
      intervalIntegral_sum_adjacent_aux f k fun i hi ↦ hg i (Nat.lt_succ_of_lt hi)
    have hk := hg k (Nat.lt_succ_self k)
    refine ⟨?_, ih_i.trans hk⟩
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih_s, intervalIntegral.integral_add_adjacent_intervals ih_i hk]

private lemma intervalIntegral_sum_adjacent {m : ℕ} (f : ℕ → ℝ) {g : ℝ → ℝ}
    (hg : ∀ i < m, IntervalIntegrable g volume (f i) (f (i + 1))) :
    ∑ i : Fin m, ∫ ω in f i.1..f (i.1 + 1), g ω = ∫ ω in f 0..f m, g ω :=
  (intervalIntegral_sum_adjacent_aux f m hg).1

private lemma prod_uniform_map_categoricalCoinSampler {k : ℕ} [NeZero k] {p : Fin k → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (samplers : Fin k → ℝ → ℝ)
    (hs : ∀ i, Measurable (samplers i)) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).map
      (fun u : ℝ × ℝ ↦ samplers (categoricalCoinSampler p id u.1) u.2) =
      ∑ i : Fin k, ENNReal.ofReal (p i) •
        (TauCeti.Probability.uniformMeasure 0 1).map (samplers i) := by
  let U := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  let c : ℝ → Fin k := categoricalCoinSampler p id
  have hg_eq : (fun q : Fin k × ℝ ↦ samplers q.1 q.2) =
      fun q ↦ ∑ i : Fin k, if q.1 = i then samplers i q.2 else 0 := by ext ⟨i, y⟩; simp
  have hg_meas : Measurable fun q : Fin k × ℝ ↦ samplers q.1 q.2 := by
    rw [hg_eq]; exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
      ((measurableSet_singleton i).preimage measurable_fst)
      ((hs i).comp measurable_snd) measurable_const
  have hc_meas : Measurable c := measurable_categoricalCoinSampler p id
  have hF_meas : Measurable fun u : ℝ × ℝ ↦ samplers (c u.1) u.2 :=
    hg_meas.comp ((hc_meas.comp measurable_fst).prodMk measurable_snd)
  ext s hs_meas; rw [Measure.map_apply hF_meas hs_meas, Measure.prod_apply (hF_meas hs_meas)]
  have hslice : (fun u₁ ↦ U (Prod.mk u₁ ⁻¹' ((fun u : ℝ × ℝ ↦ samplers (c u.1) u.2) ⁻¹' s))) =
      fun u₁ ↦ (U.map (samplers (c u₁))) s :=
    funext fun u₁ ↦ by rw [Measure.map_apply (hs (c u₁)) hs_meas]; rfl
  have hphi : Measurable fun i : Fin k ↦ (U.map (samplers i)) s := Measurable.of_discrete
  rw [hslice, ← lintegral_map hphi hc_meas, categoricalCoinSampler_map hp_nn hp_sum id,
    ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' (id i) hphi, smul_apply]; rfl

end Helpers

/-! ### Exact Mixture Representation of `restrictedMech` (`Algorithm 2` / `Lemma 4.5`) -/

section RestrictedMixture

/-- Unnormalized mass `p_left` of `restrictedScore` on `[-R - 4 * C * r, m - (3 / 2) * r]`. -/
noncomputable def restrictedLeftMass (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) : ℝ :=
  ∫ _ in Set.Icc (-R - 4 * C * r) (leftMedian X - (3 / 2) * r),
    Real.exp (-(ε / 4) * (L * r * (n : ℝ) / (2 * C)))

/-- Unfolding formula for `restrictedLeftMass`. -/
lemma restrictedLeftMass_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    restrictedLeftMass L R r C ε n X = ∫ _ in Set.Icc (-R - 4 * C * r) (leftMedian X - (3 / 2) * r),
      Real.exp (-(ε / 4) * (L * r * (n : ℝ) / (2 * C))) := by rw [restrictedLeftMass]

/-- Unnormalized mass `p_center` of `restrictedScore` on `[m - (3 / 2) * r, m + (3 / 2) * r]`. -/
noncomputable def restrictedCenterMass (L _R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) : ℝ :=
  ∫ ω in Set.Icc (leftMedian X - (3 / 2) * r) (leftMedian X + (3 / 2) * r),
    Real.exp (-(ε / 4) * (L * (n : ℝ) / (3 * C)) * |leftMedian X - ω|)

/-- Unfolding formula for `restrictedCenterMass`. -/
lemma restrictedCenterMass_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    restrictedCenterMass L R r C ε n X =
      ∫ ω in Set.Icc (leftMedian X - (3 / 2) * r) (leftMedian X + (3 / 2) * r),
        Real.exp (-(ε / 4) * (L * (n : ℝ) / (3 * C)) * |leftMedian X - ω|) := by
  rw [restrictedCenterMass]

/-- Unnormalized mass `p_right` of `restrictedScore` on `[m + (3 / 2) * r, R + 4 * C * r]`. -/
noncomputable def restrictedRightMass (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) : ℝ :=
  ∫ _ in Set.Icc (leftMedian X + (3 / 2) * r) (R + 4 * C * r),
    Real.exp (-(ε / 4) * (L * r * (n : ℝ) / (2 * C)))

/-- Unfolding formula for `restrictedRightMass`. -/
lemma restrictedRightMass_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    restrictedRightMass L R r C ε n X = ∫ _ in Set.Icc (leftMedian X + (3 / 2) * r) (R + 4 * C * r),
      Real.exp (-(ε / 4) * (L * r * (n : ℝ) / (2 * C))) := by rw [restrictedRightMass]

/-- Total unnormalized mass `p_left + p_center + p_right` for `restrictedScore`. -/
noncomputable def restrictedMixtureMass (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) : ℝ :=
  restrictedLeftMass L R r C ε n X + restrictedCenterMass L R r C ε n X +
    restrictedRightMass L R r C ε n X

/-- Unfolding formula for `restrictedMixtureMass`. -/
lemma restrictedMixtureMass_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    restrictedMixtureMass L R r C ε n X = restrictedLeftMass L R r C ε n X +
      restrictedCenterMass L R r C ε n X + restrictedRightMass L R r C ε n X := by
  rw [restrictedMixtureMass]

/-- Normalized trinary mixture weights `(p_left / p, p_center / p, p_right / p)`. -/
noncomputable def restrictedMixtureWeights (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : Fin 3 → ℝ :=
  let p := restrictedMixtureMass L R r C ε n X
  ![restrictedLeftMass L R r C ε n X / p, restrictedCenterMass L R r C ε n X / p,
    restrictedRightMass L R r C ε n X / p]

/-- Unfolding formula for `restrictedMixtureWeights`. -/
lemma restrictedMixtureWeights_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    restrictedMixtureWeights L R r C ε n X = let p := restrictedMixtureMass L R r C ε n X
      ![restrictedLeftMass L R r C ε n X / p, restrictedCenterMass L R r C ε n X / p,
        restrictedRightMass L R r C ε n X / p] := by rw [restrictedMixtureWeights]

/-- Three-component mixture representation of `restrictedMech`: left uniform, central truncated
Laplace with scale `12 * C / (ε * L * n)` and radius `(3 / 2) * r`, and right uniform. -/
noncomputable def restrictedMixtureMech (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : Measure ℝ :=
  let m := leftMedian X; let B := R + 4 * C * r; let σ := 12 * C / (ε * L * (n : ℝ))
  let w := restrictedMixtureWeights L R r C ε n X
  ENNReal.ofReal (w 0) • TauCeti.Probability.uniformMeasure (-B) (m - (3 / 2) * r) +
    ENNReal.ofReal (w 1) • ProbabilityTheory.truncatedLaplaceMeasure m σ ((3 / 2) * r) +
    ENNReal.ofReal (w 2) • TauCeti.Probability.uniformMeasure (m + (3 / 2) * r) B

/-- Unfolding formula for `restrictedMixtureMech`. -/
lemma restrictedMixtureMech_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    restrictedMixtureMech L R r C ε n X =
      let m := leftMedian X; let B := R + 4 * C * r; let σ := 12 * C / (ε * L * (n : ℝ))
      let w := restrictedMixtureWeights L R r C ε n X
      ENNReal.ofReal (w 0) • TauCeti.Probability.uniformMeasure (-B) (m - (3 / 2) * r) +
        ENNReal.ofReal (w 1) • ProbabilityTheory.truncatedLaplaceMeasure m σ ((3 / 2) * r) +
        ENNReal.ofReal (w 2) • TauCeti.Probability.uniformMeasure (m + (3 / 2) * r) B := by
  rw [restrictedMixtureMech]

/-- Two-uniform sampler (`Algorithm 2`) for `restrictedMixtureMech`. -/
noncomputable def restrictedMixtureSampler (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) (u : ℝ × ℝ) : ℝ :=
  let m := leftMedian X; let B := R + 4 * C * r; let σ := 12 * C / (ε * L * (n : ℝ))
  let s := (3 / 2 : ℝ) * r; let w := restrictedMixtureWeights L R r C ε n X
  match categoricalCoinSampler w id u.1 with
  | 0 => uniformSampler (-B) (m - s) u.2
  | 1 => truncLaplaceInvCDF m σ (m - s) (m + s) u.2
  | 2 => uniformSampler (m + s) B u.2

/-- Unfolding formula for `restrictedMixtureSampler`. -/
lemma restrictedMixtureSampler_def (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) (u : ℝ × ℝ) :
    restrictedMixtureSampler L R r C ε n X u =
      let m := leftMedian X; let B := R + 4 * C * r; let σ := 12 * C / (ε * L * (n : ℝ))
      let s := (3 / 2 : ℝ) * r; let w := restrictedMixtureWeights L R r C ε n X
      match categoricalCoinSampler w id u.1 with
      | 0 => uniformSampler (-B) (m - s) u.2
      | 1 => truncLaplaceInvCDF m σ (m - s) (m + s) u.2
      | 2 => uniformSampler (m + s) B u.2 := by unfold restrictedMixtureSampler; rfl

private lemma restrictedLeftMass_eq {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hr : 0 < r) (hC : 1 / 2 < C) {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    restrictedLeftMass L R r C ε n X =
      ((leftMedian X - (3 / 2) * r) - (-R - 4 * C * r)) *
        Real.exp (-(ε / 4) * (L * r * (n : ℝ) / (2 * C))) := by
  have hm := (mem_repTypicalSet_iff.mp hX).1
  rw [restrictedLeftMass_def, setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (by nlinarith [hm.1])), smul_eq_mul]

private lemma restrictedRightMass_eq {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hr : 0 < r) (hC : 1 / 2 < C) {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    restrictedRightMass L R r C ε n X =
      ((R + 4 * C * r) - (leftMedian X + (3 / 2) * r)) *
        Real.exp (-(ε / 4) * (L * r * (n : ℝ) / (2 * C))) := by
  have hm := (mem_repTypicalSet_iff.mp hX).1
  rw [restrictedRightMass_def, setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (by nlinarith [hm.2])), smul_eq_mul]

private lemma restrictedCenterMass_eq {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hC : 0 < C) (hε : 0 < ε) (X : Fin n → ℝ) :
    restrictedCenterMass L R r C ε n X = 2 * (12 * C / (ε * L * (n : ℝ))) *
      (1 - Real.exp (-((3 / 2) * r) / (12 * C / (ε * L * (n : ℝ))))) := by
  let σ := 12 * C / (ε * L * (n : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hcongr : ∀ ω : ℝ, Real.exp (-(ε / 4) * (L * (n : ℝ) / (3 * C)) * |leftMedian X - ω|) =
      (2 * σ) * TauCeti.Probability.laplacePDFReal (leftMedian X) σ ω := fun ω ↦ by
    rw [TauCeti.Probability.laplacePDFReal_of_pos hσ_pos,
      mul_inv_cancel_left₀ (by linarith : (2 * σ) ≠ 0), abs_sub_comm ω]
    congr 1; dsimp [σ]; field_simp [hL.ne', hC.ne', hε.ne', hn_pos.ne']; ring
  rw [restrictedCenterMass_def]; simp_rw [hcongr]
  rw [integral_const_mul,
    ProbabilityTheory.integral_Icc_laplacePDFReal hσ_pos (by positivity) (leftMedian X)]

private lemma restrictedMixtureMass_eq_restrictedNormConst {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hC : 1 / 2 < C) {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    restrictedMixtureMass L R r C ε n X = restrictedNormConst L R r C ε n X := by
  let m := leftMedian X; let B := R + 4 * C * r; let s := (3 / 2 : ℝ) * r
  let slope := L * (n : ℝ) / (3 * C); let cap := L * r * (n : ℝ) / (2 * C)
  have hm := (mem_repTypicalSet_iff.mp hX).1
  have hC_pos : 0 < C := by linarith
  have hslope_nn : 0 ≤ slope := by dsimp [slope]; positivity
  have hcap_eq : slope * s = cap := by dsimp [slope, s, cap]; field_simp [hC_pos.ne']
  have hm1 : -B ≤ m - s := by dsimp [B, m, s]; nlinarith [hm.1]
  have hm2 : m - s ≤ m + s := by dsimp [s]; linarith
  have hm3 : m + s ≤ B := by dsimp [B, m, s]; nlinarith [hm.2]
  have hcont : Continuous (flattenedScore slope cap ε m) := by
    rw [funext (flattenedScore_def slope cap ε m)]; fun_prop
  have hnorm : restrictedNormConst L R r C ε n X =
      ∫ ω in (-B)..B, flattenedScore slope cap ε m ω := by
    rw [restrictedNormConst_def, mechDomain_def, show -R - 4 * C * r = -B by dsimp [B]; ring,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc, intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ ?_
    rw [restrictedScore_def, Set.indicator_of_mem]
    rw [mechDomain_def]; exact ⟨by dsimp [B] at hω; linarith [hω.1], hω.2⟩
  have htail : ∀ {a b : ℝ}, a ≤ b → (∀ ω ∈ Set.Icc a b, s ≤ |m - ω|) →
      ∫ ω in a..b, flattenedScore slope cap ε m ω = (b - a) * Real.exp (-(ε / 4) * cap) := by
    intro a b hab hdist
    have hcongr : Set.EqOn (flattenedScore slope cap ε m) (fun _ ↦ Real.exp (-(ε / 4) * cap))
        (Set.uIcc a b) := fun ω hω ↦ by
      rw [Set.uIcc_of_le hab] at hω
      rw [flattenedScore_def,
        min_eq_right (hcap_eq ▸ mul_le_mul_of_nonneg_left (hdist ω hω) hslope_nn)]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hleft : ∫ ω in (-B)..(m - s), flattenedScore slope cap ε m ω =
      restrictedLeftMass L R r C ε n X := by
    rw [htail hm1 (fun ω hω ↦ le_trans (by linarith [hω.2]) (le_abs_self (m - ω))),
      restrictedLeftMass_eq hr hC hX]; dsimp [B, m, s, cap]; ring
  have hright : ∫ ω in (m + s)..B, flattenedScore slope cap ε m ω =
      restrictedRightMass L R r C ε n X := by
    rw [htail hm3 (fun ω hω ↦ by
      rw [abs_sub_comm]; exact le_trans (by linarith [hω.1]) (le_abs_self (ω - m))),
      restrictedRightMass_eq hr hC hX]
  have hmid : ∫ ω in (m - s)..(m + s), flattenedScore slope cap ε m ω =
      restrictedCenterMass L R r C ε n X := by
    rw [restrictedCenterMass_def, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hm2]
    refine setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ ?_
    have hdist : |m - ω| ≤ s := abs_sub_le_iff.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
    rw [flattenedScore_def, min_eq_left (hcap_eq ▸ mul_le_mul_of_nonneg_left hdist hslope_nn)]
    congr 1; dsimp [slope, m]; ring
  have h123 : ∫ ω in (-B)..B, flattenedScore slope cap ε m ω =
      ((∫ ω in (-B)..(m - s), flattenedScore slope cap ε m ω) +
        (∫ ω in (m - s)..(m + s), flattenedScore slope cap ε m ω)) +
        (∫ ω in (m + s)..B, flattenedScore slope cap ε m ω) := by
    have hi (a b : ℝ) : IntervalIntegrable (flattenedScore slope cap ε m) volume a b :=
      hcont.intervalIntegrable a b
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [restrictedMixtureMass_def, hnorm, h123, hleft, hmid, hright]

private lemma restrictedMasses_pos {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hC : 1 / 2 < C) (hε : 0 < ε)
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    0 < restrictedLeftMass L R r C ε n X ∧ 0 < restrictedCenterMass L R r C ε n X ∧
    0 < restrictedRightMass L R r C ε n X := by
  have hm := (mem_repTypicalSet_iff.mp hX).1
  have hC_pos : 0 < C := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hσ_pos : 0 < 12 * C / (ε * L * (n : ℝ)) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [restrictedLeftMass_eq hr hC hX]; exact mul_pos (by nlinarith [hm.1]) (Real.exp_pos _)
  · rw [restrictedCenterMass_eq hL hr hC_pos hε X]
    exact mul_pos (by positivity)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hσ_pos)))
  · rw [restrictedRightMass_eq hr hC hX]; exact mul_pos (by nlinarith [hm.2]) (Real.exp_pos _)

private lemma smul_uniformMeasure_eq_withDensity {a b c p Z : ℝ} (hab : 0 < b - a)
    (hp : p = (b - a) * c) (hc : 0 ≤ c) (hZ : 0 < Z) :
    ENNReal.ofReal (p / Z) • TauCeti.Probability.uniformMeasure a b =
      volume.withDensity fun ω ↦ ENNReal.ofReal ((Set.Ioc a b).indicator (fun _ ↦ Z⁻¹ * c) ω) := by
  have hp_nn : 0 ≤ p := hp ▸ mul_nonneg hab.le hc
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity,
    ← withDensity_smul _ (TauCeti.Probability.measurable_uniformPDF measurableSet_Ioc volume)]
  refine withDensity_congr_ae (ae_of_all volume fun ω ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal,
    ← ENNReal.ofReal_mul (div_nonneg hp_nn hZ.le)]
  congr 1
  by_cases hω : ω ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem hω, TauCeti.Probability.uniformPDFReal_of_mem hω, hp]
    field_simp [hab.ne', hZ.ne']
  · rw [Set.indicator_of_notMem hω, TauCeti.Probability.uniformPDFReal_of_notMem hω, mul_zero]

/-- Exact mixture identity (`Algorithm 2` / `Lemma 4.5`): for `X ∈ repTypicalSet L R r C n`,
`restrictedMech L R r C ε n X` equals `restrictedMixtureMech L R r C ε n X`. -/
theorem restrictedMech_eq_mixture {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hC : 1 / 2 < C) (hε : 0 < ε)
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    restrictedMech L R r C ε n X = restrictedMixtureMech L R r C ε n X := by
  let m := leftMedian X; let B := R + 4 * C * r; let s := (3 / 2 : ℝ) * r
  let σ := 12 * C / (ε * L * (n : ℝ)); let slope := L * (n : ℝ) / (3 * C)
  let cap := L * r * (n : ℝ) / (2 * C)
  let pL := restrictedLeftMass L R r C ε n X; let pC := restrictedCenterMass L R r C ε n X
  let pR := restrictedRightMass L R r C ε n X; let p := restrictedMixtureMass L R r C ε n X
  have hm := (mem_repTypicalSet_iff.mp hX).1
  have hC_pos : 0 < C := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hslope_nn : 0 ≤ slope := by dsimp [slope]; positivity
  have hcap_eq : slope * s = cap := by dsimp [slope, s, cap]; field_simp [hC_pos.ne']
  obtain ⟨hpL_pos, hpC_pos, hpR_pos⟩ := restrictedMasses_pos hL hr hC hε hX
  have hp_pos : 0 < p := by dsimp [p]; rw [restrictedMixtureMass_def]; linarith
  have hp_eq : restrictedNormConst L R r C ε n X = p :=
    (restrictedMixtureMass_eq_restrictedNormConst hL hr hC hX).symm
  have hm1 : -B ≤ m - s := by dsimp [B, m, s]; nlinarith [hm.1]
  have hm2 : m - s ≤ m + s := by dsimp [s]; linarith
  have hm3 : m + s ≤ B := by dsimp [B, m, s]; nlinarith [hm.2]
  have hL_meas := smul_uniformMeasure_eq_withDensity (a := -B) (b := m - s)
    (c := Real.exp (-(ε / 4) * cap)) (p := pL) (Z := p) (by dsimp [m, s, B]; nlinarith [hm.1])
    (by dsimp [pL, m, s, B, cap]; rw [restrictedLeftMass_eq hr hC hX]; ring)
    (Real.exp_pos _).le hp_pos
  have hR_meas := smul_uniformMeasure_eq_withDensity (a := m + s) (b := B)
    (c := Real.exp (-(ε / 4) * cap)) (p := pR) (Z := p) (by dsimp [m, s, B]; nlinarith [hm.2])
    (by dsimp [pR, m, s, B, cap]; rw [restrictedRightMass_eq hr hC hX])
    (Real.exp_pos _).le hp_pos
  have hC_meas : ENNReal.ofReal (pC / p) • ProbabilityTheory.truncatedLaplaceMeasure m σ s =
      volume.withDensity fun ω ↦ ENNReal.ofReal ((Set.Icc (m - s) (m + s)).indicator
        (fun ω ↦ p⁻¹ * Real.exp (-(ε / 4) * slope * |m - ω|)) ω) := by
    rw [ProbabilityTheory.truncatedLaplaceMeasure_eq_withDensity,
      ← withDensity_smul _ (ProbabilityTheory.measurable_truncatedLaplacePDF m σ s)]
    refine withDensity_congr_ae (ae_of_all volume fun ω ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, ProbabilityTheory.truncatedLaplacePDF_eq_ofReal]
    rw [← ENNReal.ofReal_mul (div_nonneg hpC_pos.le hp_pos.le)]
    by_cases hω : ω ∈ Set.Icc (m - s) (m + s)
    · congr 1
      rw [Set.indicator_of_mem hω,
        ProbabilityTheory.truncatedLaplacePDFReal_of_mem hσ_pos hs_pos hω,
        TauCeti.Probability.laplacePDFReal_of_pos hσ_pos]
      have hZ_ne : 1 - Real.exp (-(s / σ)) ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr (div_pos hs_pos hσ_pos)))).ne'
      have hexp : -|ω - m| / σ = -(ε / 4) * slope * |m - ω| := by
        rw [abs_sub_comm ω m]; dsimp [σ, slope]; field_simp [hL.ne', hC_pos.ne', hε.ne', hn_pos.ne']
        ring
      have h1 : (3 / 2 : ℝ) * r / (12 * C / (ε * L * (n : ℝ))) = s / σ := rfl
      rw [restrictedCenterMass_eq hL hr hC_pos hε X, hexp, neg_div, h1]
      set E := 1 - Real.exp (-(s / σ)); have hE : E ≠ 0 := hZ_ne
      dsimp only [σ]; field_simp [hL.ne', hC_pos.ne', hε.ne', hn_pos.ne', hE, hp_pos.ne']
    · rw [Set.indicator_of_notMem hω, ProbabilityTheory.truncatedLaplacePDFReal_of_notMem hω,
        mul_zero, ENNReal.ofReal_zero]
  have hmL : Measurable fun ω ↦ ENNReal.ofReal ((Set.Ioc (-B) (m - s)).indicator
      (fun _ ↦ p⁻¹ * Real.exp (-(ε / 4) * cap)) ω) :=
    (measurable_const.indicator measurableSet_Ioc).ennreal_ofReal
  have hmC : Measurable fun ω ↦ ENNReal.ofReal ((Set.Icc (m - s) (m + s)).indicator
      (fun ω ↦ p⁻¹ * Real.exp (-(ε / 4) * slope * |m - ω|)) ω) :=
    ((by fun_prop : Continuous fun ω : ℝ ↦
      p⁻¹ * Real.exp (-(ε / 4) * slope * |m - ω|)).measurable.indicator
        measurableSet_Icc).ennreal_ofReal
  have hm_lhs : Measurable fun ω ↦ ENNReal.ofReal (restrictedScore L R r C ε n X ω) := by
    have hcont : Continuous (flattenedScore slope cap ε m) := by
      rw [funext (flattenedScore_def slope cap ε m)]; fun_prop
    rw [funext (restrictedScore_def L R r C ε n X)]
    exact (hcont.measurable.indicator (measurableSet_mechDomain R C r)).ennreal_ofReal
  rw [restrictedMixtureMech_def, restrictedMixtureWeights_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change _ = ENNReal.ofReal (pL / p) • TauCeti.Probability.uniformMeasure (-B) (m - s) +
      ENNReal.ofReal (pC / p) • ProbabilityTheory.truncatedLaplaceMeasure m σ s +
      ENNReal.ofReal (pR / p) • TauCeti.Probability.uniformMeasure (m + s) B
  rw [hL_meas, hC_meas, hR_meas, ← withDensity_add_left hmL,
    ← withDensity_add_left (hmL.add hmC), restrictedMech_def, hp_eq,
    ← ENNReal.ofReal_inv_of_pos hp_pos, ← withDensity_smul _ hm_lhs]
  refine withDensity_congr_ae ?_
  have hne : ∀ a : ℝ, ∀ᵐ ω ∂volume, ω ≠ a := fun a ↦ by rw [ae_iff]; simp
  filter_upwards [hne (-B), hne (m - s), hne (m + s)] with ω h1 h2 h3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le)]
  by_cases hdom : ω ∈ mechDomain R C r
  · have hIcc : -B ≤ ω ∧ ω ≤ B := by
      rw [mechDomain_def] at hdom
      exact ⟨by dsimp [B]; linarith [hdom.1], by dsimp [B]; linarith [hdom.2]⟩
    rw [restrictedScore_def, Set.indicator_of_mem hdom, flattenedScore_def]
    rcases lt_or_gt_of_ne h2 with hlt1 | hgt1
    · have hmin : min (slope * |m - ω|) cap = cap := min_eq_right (hcap_eq ▸
        mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_abs_self (m - ω))) hslope_nn)
      dsimp only [slope, cap, m] at hmin; rw [hmin]
      simp [Set.mem_Ioc.mpr ⟨lt_of_le_of_ne hIcc.1 h1.symm, hlt1.le⟩,
        show ω ∉ Set.Icc (m - s) (m + s) from fun h ↦ by linarith [h.1],
        show ω ∉ Set.Ioc (m + s) B from fun h ↦ by linarith [h.1, hm2], cap]
    · rcases lt_or_gt_of_ne h3 with hlt2 | hgt2
      · have hmin : min (slope * |m - ω|) cap = slope * |m - ω| := min_eq_left (hcap_eq ▸
          mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) hslope_nn)
        dsimp only [slope, cap, m] at hmin; rw [hmin]
        simp [show ω ∉ Set.Ioc (-B) (m - s) from fun h ↦ by linarith [h.2],
          show ω ∈ Set.Icc (m - s) (m + s) from ⟨hgt1.le, hlt2.le⟩,
          show ω ∉ Set.Ioc (m + s) B from fun h ↦ by linarith [h.1], slope, m, mul_assoc]
      · have hmin : min (slope * |m - ω|) cap = cap := by
          rw [abs_sub_comm] at *
          exact min_eq_right (hcap_eq ▸ mul_le_mul_of_nonneg_left
            (le_trans (by linarith) (le_abs_self (ω - m))) hslope_nn)
        dsimp only [slope, cap, m] at hmin; rw [hmin]
        simp [show ω ∉ Set.Ioc (-B) (m - s) from fun h ↦ by linarith [h.2, hm2],
          show ω ∉ Set.Icc (m - s) (m + s) from fun h ↦ by linarith [h.2],
          Set.mem_Ioc.mpr ⟨hgt2, hIcc.2⟩, cap]
  · rw [restrictedScore_def, Set.indicator_of_notMem hdom, mul_zero, ENNReal.ofReal_zero]
    rw [mechDomain_def, Set.mem_Icc, not_and_or, not_le, not_le] at hdom
    have hlt_or : ω < -B ∨ B < ω :=
      hdom.imp (fun _ ↦ by dsimp [B]; linarith) (fun _ ↦ by dsimp [B]; linarith)
    rcases hlt_or with hlt | hgt <;>
      simp [show ω ∉ Set.Ioc (-B) (m - s) from fun u ↦ by linarith [u.1, u.2, hm1, hm2, hm3],
        show ω ∉ Set.Icc (m - s) (m + s) from fun u ↦ by linarith [u.1, u.2, hm1, hm2, hm3],
        show ω ∉ Set.Ioc (m + s) B from fun u ↦ by linarith [u.1, u.2, hm1, hm2, hm3]]

/-- Pushing `Unif[0, 1] × Unif[0, 1]` forward along `restrictedMixtureSampler` yields
`restrictedMixtureMech`. -/
theorem restrictedMixtureMech_eq_map_sampler {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hC : 1 / 2 < C) (hε : 0 < ε)
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).map
      (restrictedMixtureSampler L R r C ε n X) = restrictedMixtureMech L R r C ε n X := by
  let m := leftMedian X; let B := R + 4 * C * r; let s := (3 / 2 : ℝ) * r
  let σ := 12 * C / (ε * L * (n : ℝ)); let w := restrictedMixtureWeights L R r C ε n X
  let samplers : Fin 3 → ℝ → ℝ := ![uniformSampler (-B) (m - s),
    truncLaplaceInvCDF m σ (m - s) (m + s), uniformSampler (m + s) B]
  have hm := (mem_repTypicalSet_iff.mp hX).1
  have hC_pos : 0 < C := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hs_pos : 0 < s := by dsimp [s]; positivity
  obtain ⟨hpL_pos, hpC_pos, hpR_pos⟩ := restrictedMasses_pos hL hr hC hε hX
  have hp_pos : 0 < restrictedMixtureMass L R r C ε n X := by
    rw [restrictedMixtureMass_def]; linarith
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
    fin_cases i <;> dsimp [w] <;> rw [restrictedMixtureWeights_def] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact div_nonneg (by linarith) hp_pos.le
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    dsimp [w]; rw [Fin.sum_univ_three, restrictedMixtureWeights_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← add_div, ← add_div, ← restrictedMixtureMass_def, div_self hp_pos.ne']
  have hF_eq : restrictedMixtureSampler L R r C ε n X =
      fun u : ℝ × ℝ ↦ samplers (categoricalCoinSampler w id u.1) u.2 := by
    ext ⟨u₁, u₂⟩; rw [restrictedMixtureSampler_def]
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, categoricalCoinSampler w id u₁ = i := ⟨_, rfl⟩
    dsimp only; rw [hi]; fin_cases i <;> simp [samplers, m, B, σ, s]
  rw [hF_eq, prod_uniform_map_categoricalCoinSampler hw_nn hw_sum samplers (fun i ↦ by
      fin_cases i <;> [exact measurable_uniformSampler _ _;
        exact measurable_truncLaplaceInvCDF _ _ _ _; exact measurable_uniformSampler _ _]),
    Fin.sum_univ_three, restrictedMixtureMech_def]
  simp only [samplers, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [uniformSampler_map (by dsimp [B, m, s]; nlinarith [hm.1]),
    truncLaplaceInvCDF_symm_map hσ_pos hs_pos m,
    uniformSampler_map (by dsimp [B, m, s]; nlinarith [hm.2]), add_assoc]

/-- Pushing `Unif[0, 1] × Unif[0, 1]` forward along `restrictedMixtureSampler` yields
`restrictedMech` for every `X ∈ repTypicalSet L R r C n`. -/
theorem restrictedMech_eq_map_sampler {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hC : 1 / 2 < C) (hε : 0 < ε)
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).map
      (restrictedMixtureSampler L R r C ε n X) = restrictedMech L R r C ε n X :=
  (restrictedMixtureMech_eq_map_sampler hL hr hC hε hX).trans
    (restrictedMech_eq_mixture hL hr hC hε hX).symm

end RestrictedMixture

/-! ### Four-Piecewise-Affine `hkFun` Decomposition -/

section LevelDecomposition

/-- Level set `{ξ ∈ [-R - r / 2, R + r / 2] | typicalHamming L R r C n X ξ = k.1}`. -/
def levelSet (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin (n + 1)) : Set ℝ :=
  {ξ ∈ Set.Icc (-R - r / 2) (R + r / 2) | typicalHamming L R r C n X ξ = k.1}

/-- Unfolding formula for `levelSet`. -/
lemma levelSet_def (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin (n + 1)) :
    levelSet L R r C n X k =
      {ξ ∈ Set.Icc (-R - r / 2) (R + r / 2) | typicalHamming L R r C n X ξ = k.1} := by
  rw [levelSet]

/-- Membership characterization for `levelSet`. -/
@[simp]
lemma mem_levelSet_iff {L R r C : ℝ} {n : ℕ} {X : Fin n → ℝ} {k : Fin (n + 1)} {ξ : ℝ} :
    ξ ∈ levelSet L R r C n X k ↔
      ξ ∈ Set.Icc (-R - r / 2) (R + r / 2) ∧ typicalHamming L R r C n X ξ = k.1 := by
  rw [levelSet_def]; rfl

/-- Finset of Hamming levels `k : Fin (n + 1)` with nonempty `levelSet L R r C n X k`. -/
noncomputable def nonemptyLevels (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter fun k : Fin (n + 1) ↦ (levelSet L R r C n X k).Nonempty

/-- Membership characterization for `nonemptyLevels`. -/
@[simp]
lemma mem_nonemptyLevels_iff {L R r C : ℝ} {n : ℕ} {X : Fin n → ℝ} {k : Fin (n + 1)} :
    k ∈ nonemptyLevels L R r C n X ↔ (levelSet L R r C n X k).Nonempty := by
  classical rw [nonemptyLevels, Finset.mem_filter]; simp

/-- Under the standing parameters, `nonemptyLevels L R r C n X` is always nonempty. -/
lemma nonemptyLevels_nonempty {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (X : Fin n → ℝ) : (nonemptyLevels L R r C n X).Nonempty := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R - r / 2) (R + r / 2) := ⟨by linarith, by linarith⟩
  have hle := (typicalHamming_isMin hL hR hr hLr hC X h0_mem).2.2.2
  exact ⟨⟨typicalHamming L R r C n X 0, Nat.lt_succ_of_le hle⟩,
    mem_nonemptyLevels_iff.mpr ⟨0, mem_levelSet_iff.mpr ⟨h0_mem, rfl⟩⟩⟩

/-- Left endpoint `sInf (levelSet L R r C n X k)` of Hamming level `k`. -/
noncomputable def levelInf (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  sInf (levelSet L R r C n X k)

/-- Unfolding formula for `levelInf`. -/
lemma levelInf_def (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin (n + 1)) :
    levelInf L R r C n X k = sInf (levelSet L R r C n X k) := by rw [levelInf]

/-- Right endpoint `sSup (levelSet L R r C n X k)` of Hamming level `k`. -/
noncomputable def levelSup (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  sSup (levelSet L R r C n X k)

/-- Unfolding formula for `levelSup`. -/
lemma levelSup_def (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin (n + 1)) :
    levelSup L R r C n X k = sSup (levelSet L R r C n X k) := by rw [levelSup]

private lemma levelSet_bddBelow (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin (n + 1)) :
    BddBelow (levelSet L R r C n X k) := ⟨-R - r / 2, fun _ hξ ↦ (mem_levelSet_iff.mp hξ).1.1⟩

private lemma levelSet_bddAbove (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin (n + 1)) :
    BddAbove (levelSet L R r C n X k) := ⟨R + r / 2, fun _ hξ ↦ (mem_levelSet_iff.mp hξ).1.2⟩

private lemma levelInf_le_levelSup {L R r C : ℝ} {n : ℕ} {X : Fin n → ℝ} {k : Fin (n + 1)}
    (hk : k ∈ nonemptyLevels L R r C n X) :
    levelInf L R r C n X k ≤ levelSup L R r C n X k := by
  obtain ⟨ξ, hξ⟩ := mem_nonemptyLevels_iff.mp hk
  rw [levelInf_def, levelSup_def]
  exact (csInf_le (levelSet_bddBelow L R r C n X k) hξ).trans
    (le_csSup (levelSet_bddAbove L R r C n X k) hξ)

/-- Piecewise-linear level envelope `h_k(ω)` (`MainAlgorithm.tex:554`) with repaired crossover
radius `(3 / 2) * r` matching the `L * r * n / (2 * C)` cap in `Defs.lean`. -/
noncomputable def hkFun (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin (n + 1)) (ω : ℝ) : ℝ :=
  (k.1 : ℝ) - (1 / 2) * (L * (n : ℝ) / (3 * C)) *
    min (max |levelInf L R r C n X k - ω| |levelSup L R r C n X k - ω|) ((3 / 2) * r)

/-- Unfolding formula for `hkFun`. -/
lemma hkFun_def (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin (n + 1)) (ω : ℝ) :
    hkFun L R r C n X k ω = (k.1 : ℝ) - (1 / 2) * (L * (n : ℝ) / (3 * C)) *
      min (max |levelInf L R r C n X k - ω| |levelSup L R r C n X k - ω|)
        ((3 / 2) * r) := by rw [hkFun]

private lemma eps_half_mul_hkFun {L R r C ε : ℝ} {n : ℕ}
    (hL : 0 < L) (hC : 0 < C) (X : Fin n → ℝ) (k : Fin (n + 1)) (ω : ℝ) :
    (ε / 2) * hkFun L R r C n X k ω =
      (ε / 2) * (k.1 : ℝ) - (ε / 4) * min ((L * (n : ℝ) / (3 * C)) *
        max |levelInf L R r C n X k - ω| |levelSup L R r C n X k - ω|)
        (L * r * (n : ℝ) / (2 * C)) := by
  have hslope_nn : 0 ≤ L * (n : ℝ) / (3 * C) := by positivity
  have hcap_eq : (L * (n : ℝ) / (3 * C)) * ((3 / 2 : ℝ) * r) = L * r * (n : ℝ) / (2 * C) := by
    field_simp [hC.ne']
  rw [hkFun_def, mul_sub, mul_assoc (1 / 2 : ℝ) (L * (n : ℝ) / (3 * C)),
    mul_min_of_nonneg _ _ hslope_nn, hcap_eq]; ring

/-- Representation of `unnormalizedExponent` as `(ε / 2) * min_{k ∈ nonemptyLevels} hkFun k ω`. -/
theorem unnormalizedExponent_eq_min_hkFun {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) (X : Fin n → ℝ) (ω : ℝ) :
    unnormalizedExponent L R r C ε n X ω =
      (ε / 2) * (nonemptyLevels L R r C n X).inf'
        (nonemptyLevels_nonempty hL hR hr hLr hC X)
        (fun k ↦ hkFun L R r C n X k ω) := by
  have hC_pos : 0 < C := by linarith
  have hne := nonemptyLevels_nonempty hL hR hr hLr hC X
  let slope := L * (n : ℝ) / (3 * C); let cap := L * r * (n : ℝ) / (2 * C)
  have hslope_nn : 0 ≤ slope := by dsimp [slope]; positivity
  let f : ℕ → ℝ → ℝ := fun d ξ ↦ (ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |ξ - ω|) cap
  have _ : Nonempty {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} :=
    ⟨⟨0, zero_mem_repTypicalSet hL hR hr hC_pos n⟩⟩
  have hbdd : BddBelow (Set.range fun X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} ↦
      f (hammingDist X X'.1) (leftMedian X'.1)) := by
    refine ⟨-(ε / 4) * cap, ?_⟩; rintro _ ⟨X', rfl⟩
    have h1 : 0 ≤ (ε / 2) * (hammingDist X X'.1 : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (slope * |leftMedian X'.1 - ω|) cap)
      (by linarith : 0 ≤ ε / 4)
    dsimp [f]; linarith
  rw [unnormalizedExponent_def]
  change (⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
      f (hammingDist X X'.1) (leftMedian X'.1)) = _
  refine le_antisymm ?_ ?_
  · rw [Finset.apply_inf'_eq_inf'_comp hne (fun x ↦ (ε / 2) * x)
      (fun x y ↦ mul_min_of_nonneg x y (by linarith))]
    refine Finset.le_inf' hne _ fun k hk ↦ ?_
    change _ ≤ (ε / 2) * hkFun L R r C n X k ω
    rw [eps_half_mul_hkFun hL hC_pos]
    let a := levelInf L R r C n X k; let b := levelSup L R r C n X k
    let lhs := ⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
      f (hammingDist X X'.1) (leftMedian X'.1)
    let rhs := (ε / 2) * (k.1 : ℝ) - (ε / 4) * min (slope * max |a - ω| |b - ω|) cap
    change lhs ≤ rhs; by_contra hlt; rw [not_le] at hlt
    let gap := lhs - rhs; have hgap : 0 < gap := sub_pos.mpr hlt
    let δ := gap / (2 * ((ε / 4) * slope + 1))
    have hden : 0 < (ε / 4) * slope + 1 := by positivity
    have hδ_pos : 0 < δ := div_pos hgap (by positivity)
    have hδ_err : (ε / 4) * (slope * δ) < gap := by
      have h1 : ((ε / 4) * slope + 1) * δ = gap / 2 := by dsimp [δ]; field_simp [hden.ne']
      linarith
    have hk_ne := mem_nonemptyLevels_iff.mp hk
    have hξ_near : ∃ ξ ∈ levelSet L R r C n X k, max |a - ω| |b - ω| ≤ |ξ - ω| + δ := by
      rcases le_total |b - ω| |a - ω| with hba | hab
      · obtain ⟨ξ, hξ_mem, hξ_lt⟩ := Real.lt_sInf_add_pos hk_ne hδ_pos
        have ha_le : a ≤ ξ := csInf_le (levelSet_bddBelow L R r C n X k) hξ_mem
        have hξ_lt' : ξ < a + δ := by simpa only [← levelInf_def] using hξ_lt
        rw [max_eq_left hba]
        exact ⟨ξ, hξ_mem, (abs_sub_le a ξ ω).trans (by
          rw [abs_sub_comm a ξ, abs_of_nonneg (sub_nonneg.mpr ha_le)]; linarith)⟩
      · obtain ⟨ξ, hξ_mem, hξ_gt⟩ := exists_lt_of_lt_csSup hk_ne (sub_lt_self b hδ_pos)
        have hle_b : ξ ≤ b := le_csSup (levelSet_bddAbove L R r C n X k) hξ_mem
        rw [max_eq_right hab]
        exact ⟨ξ, hξ_mem, (abs_sub_le b ξ ω).trans (by
          rw [abs_of_nonneg (sub_nonneg.mpr hle_b)]; linarith)⟩
    obtain ⟨ξ, hξ_mem, hmax_le⟩ := hξ_near
    have hgreedy := (typicalHamming_isMin hL hR hr hLr hC X (mem_levelSet_iff.mp hξ_mem).1).1
    have hlhs_le : lhs ≤ f k.1 ξ := by
      simpa [hgreedy.2.1, hgreedy.2.2, (mem_levelSet_iff.mp hξ_mem).2] using
        ciInf_le hbdd ⟨typicalHammingGreedyOutput L R r C n X ξ, hgreedy.1⟩
    have hmin_le :
        min (slope * max |a - ω| |b - ω|) cap ≤ min (slope * |ξ - ω|) cap + slope * δ := by
      have h1 : slope * max |a - ω| |b - ω| ≤ slope * |ξ - ω| + slope * δ := by
        nlinarith [mul_le_mul_of_nonneg_left hmax_le hslope_nn]
      rcases le_total (slope * |ξ - ω|) cap with hc | hc
      · rw [min_eq_left hc]; exact (min_le_left _ _).trans h1
      · rw [min_eq_right hc]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right (mul_nonneg hslope_nn hδ_pos.le))
    have hmul := mul_le_mul_of_nonneg_left hmin_le (by linarith : 0 ≤ ε / 4)
    dsimp only [f, rhs, gap] at hlhs_le hmul hδ_err ⊢; linarith
  · refine le_ciInf fun X' ↦ ?_
    have hm_mem := (mem_repTypicalSet_iff.mp X'.2).1
    have hmin := typicalHamming_isMin hL hR hr hLr hC X hm_mem
    let k : Fin (n + 1) :=
      ⟨typicalHamming L R r C n X (leftMedian X'.1), Nat.lt_succ_of_le hmin.2.2.2⟩
    have hξ_mem : leftMedian X'.1 ∈ levelSet L R r C n X k := mem_levelSet_iff.mpr ⟨hm_mem, rfl⟩
    have habs : |leftMedian X'.1 - ω| ≤
        max |levelInf L R r C n X k - ω| |levelSup L R r C n X k - ω| := by
      rcases le_total ω (leftMedian X'.1) with hω | hω
      · refine le_max_of_le_right ?_; rw [abs_of_nonneg (sub_nonneg.mpr hω)]
        have hle : leftMedian X'.1 - ω ≤ levelSup L R r C n X k - ω := by
          rw [levelSup_def]; linarith [le_csSup (levelSet_bddAbove L R r C n X k) hξ_mem]
        exact hle.trans (le_abs_self _)
      · refine le_max_of_le_left ?_; rw [abs_of_nonpos (sub_nonpos.mpr hω)]
        have hle : -(leftMedian X'.1 - ω) ≤ -(levelInf L R r C n X k - ω) := by
          rw [levelInf_def]; linarith [csInf_le (levelSet_bddBelow L R r C n X k) hξ_mem]
        exact hle.trans (neg_le_abs _)
    have hmin_le := min_le_min (mul_le_mul_of_nonneg_left habs hslope_nn) (le_refl cap)
    have hmul_le := mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ hkFun L R r C n X j ω)
      (mem_nonemptyLevels_iff.mpr ⟨_, hξ_mem⟩)) (by linarith : 0 ≤ ε / 2)
    rw [eps_half_mul_hkFun hL hC_pos] at hmul_le
    have h2 := mul_le_mul_of_nonneg_left (by exact_mod_cast hmin.2.1 X'.1 X'.2 rfl :
      (k.1 : ℝ) ≤ (hammingDist X X'.1 : ℝ)) (by linarith : 0 ≤ ε / 2)
    have h4 := mul_le_mul_of_nonneg_left hmin_le (by linarith : 0 ≤ ε / 4)
    dsimp [f]; linarith

/-- Decomposition of `unnormalizedDensity` (`Eq. (4.1)`): on `mechDomain R C r`,
`unnormalizedDensity` equals `Real.exp ((ε / 2) * min_{k ∈ nonemptyLevels} hkFun k ω)`. -/
theorem unnormalizedDensity_eq_exp_min_hkFun {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) (X : Fin n → ℝ) {ω : ℝ} (hω : ω ∈ mechDomain R C r) :
    unnormalizedDensity L R r C ε n X ω =
      Real.exp ((ε / 2) * (nonemptyLevels L R r C n X).inf'
        (nonemptyLevels_nonempty hL hR hr hLr hC X)
        (fun k ↦ hkFun L R r C n X k ω)) := by
  rw [unnormalizedDensity_def, Set.indicator_of_mem hω,
    unnormalizedExponent_eq_min_hkFun hL hR hr hLr hC hε X ω]

private lemma max_abs_interval_eq {a b ω : ℝ} (hab : a ≤ b) :
    max |a - ω| |b - ω| = if ω ≤ (a + b) / 2 then b - ω else ω - a := by
  split_ifs with hω
  · rw [abs_of_nonneg (by linarith : 0 ≤ b - ω)]
    exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [abs_sub_comm a ω, abs_of_nonneg (by linarith : 0 ≤ ω - a)]
    exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Four-piecewise-affine representation of `hkFun` (`MainAlgorithm.tex:606-621`) with repaired
crossover radius `s = (3 / 2) * r`. -/
theorem hkFun_eq_piecewise_affine {L R r C : ℝ} {n : ℕ}
    (X : Fin n → ℝ) {k : Fin (n + 1)} (hk : k ∈ nonemptyLevels L R r C n X) :
    let a := levelInf L R r C n X k; let b := levelSup L R r C n X k
    let s := (3 / 2 : ℝ) * r; let c := (1 / 2 : ℝ) * (L * (n : ℝ) / (3 * C))
    (∀ ω ≤ b - s, hkFun L R r C n X k ω = (k.1 : ℝ) - c * s) ∧
    (∀ ω ∈ Set.Icc (b - s) ((a + b) / 2),
      hkFun L R r C n X k ω = c * ω + ((k.1 : ℝ) - c * b)) ∧
    (∀ ω ∈ Set.Icc ((a + b) / 2) (a + s),
      hkFun L R r C n X k ω = (-c) * ω + ((k.1 : ℝ) + c * a)) ∧
    (∀ ω ≥ a + s, hkFun L R r C n X k ω = (k.1 : ℝ) - c * s) := by
  intro a b s c; have hab : a ≤ b := levelInf_le_levelSup hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω hω; rw [hkFun_def, max_abs_interval_eq hab]
    rw [show min (if ω ≤ (a + b) / 2 then b - ω else ω - a) s = s by
      split_ifs <;> exact min_eq_right (by dsimp only [a, b, s] at *; linarith)]
  · intro ω hω; rw [hkFun_def, max_abs_interval_eq hab, ite_eq_left hω.2,
      min_eq_left (by dsimp only [a, b, s] at *; linarith [hω.1])]; dsimp [c]; ring
  · intro ω hω; rw [hkFun_def, max_abs_interval_eq hab]
    rw [show min (if ω ≤ (a + b) / 2 then b - ω else ω - a) s = ω - a by
      split_ifs
      · rw [show b - ω = ω - a by dsimp only [a, b] at *; linarith [hω.1]]
        exact min_eq_left (by dsimp only [a, b, s] at *; linarith [hω.2])
      · exact min_eq_left (by dsimp only [a, b, s] at *; linarith [hω.2])]; dsimp [c]; ring
  · intro ω hω; rw [hkFun_def, max_abs_interval_eq hab]
    rw [show min (if ω ≤ (a + b) / 2 then b - ω else ω - a) s = s by
      split_ifs <;> exact min_eq_right (by dsimp only [a, b, s] at *; linarith)]

end LevelDecomposition

/-! ### Quadratic Interval Partition (`concatenation_laplacian`) -/

section ConcatenationLaplacian

/-- Closed subinterval `[left, right]` with affine coefficients `(alpha, beta)` on which
`unnormalizedDensity` equals `Real.exp (alpha * ω + beta)`. -/
@[ext]
structure ConcatPiece : Type where
  /-- Left endpoint of the interval piece. -/
  left : ℝ
  /-- Right endpoint of the interval piece. -/
  right : ℝ
  /-- Linear slope `α` in the exponent `α * ω + β`. -/
  alpha : ℝ
  /-- Constant intercept `β` in the exponent `α * ω + β`. -/
  beta : ℝ

private noncomputable def hkAffineAt (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ)
    (k : Fin (n + 1)) (ω : ℝ) : ℝ × ℝ :=
  let a := levelInf L R r C n X k; let b := levelSup L R r C n X k
  let s := (3 / 2 : ℝ) * r; let c := (1 / 2 : ℝ) * (L * (n : ℝ) / (3 * C))
  if ω ≤ b - s then (0, (k.1 : ℝ) - c * s)
  else if ω ≤ (a + b) / 2 then (c, (k.1 : ℝ) - c * b)
  else if ω ≤ a + s then (-c, (k.1 : ℝ) + c * a)
  else (0, (k.1 : ℝ) - c * s)

private noncomputable def hkBreakpoints (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ)
    (k : Fin (n + 1)) : List ℝ :=
  [levelSup L R r C n X k - (3 / 2 : ℝ) * r,
   (levelInf L R r C n X k + levelSup L R r C n X k) / 2,
   levelInf L R r C n X k + (3 / 2 : ℝ) * r]

private noncomputable def hkCrossings (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ)
    (k ℓ : Fin (n + 1)) : List ℝ :=
  let ak := levelInf L R r C n X k; let bk := levelSup L R r C n X k
  let aℓ := levelInf L R r C n X ℓ; let bℓ := levelSup L R r C n X ℓ
  let s := (3 / 2 : ℝ) * r; let c := (1 / 2 : ℝ) * (L * (n : ℝ) / (3 * C))
  let dk := (ℓ.1 : ℝ) - (k.1 : ℝ)
  [bℓ - s - dk / c, aℓ + s + dk / c, bk - s + dk / c,
   (aℓ + bk) / 2 + dk / (2 * c), ak + s - dk / c, (ak + bℓ) / 2 - dk / (2 * c)]

/-- Finset of all breakpoints in `[-R - 4 * C * r, R + 4 * C * r]` (endpoints `±B`, per-level
`hkFun` breakpoints, and pairwise crossing solutions). -/
noncomputable def concatBreakpointSet (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) : Finset ℝ := by
  classical
  let B := R + 4 * C * r; let Ks := nonemptyLevels L R r C n X
  let indPts := Ks.biUnion fun k ↦ (hkBreakpoints L R r C n X k).toFinset
  let crossPts := ((Ks ×ˢ Ks).filter fun p ↦ p.1.1 < p.2.1).biUnion fun p ↦
    (hkCrossings L R r C n X p.1 p.2).toFinset
  exact insert (-B) (insert B ((indPts ∪ crossPts).filter fun x ↦ -B ≤ x ∧ x ≤ B))

/-- Strictly increasing list of breakpoints `Φ` partitioning `[-R - 4 * C * r, R + 4 * C * r]`. -/
noncomputable def concatBreakpoints (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) : List ℝ :=
  (concatBreakpointSet L R r C n X).sort (· ≤ ·)

/-- Unfolding formula for `concatBreakpoints`. -/
lemma concatBreakpoints_def (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    concatBreakpoints L R r C n X = (concatBreakpointSet L R r C n X).sort (· ≤ ·) := by
  rw [concatBreakpoints]

/-- Constructive `ConcatPiece` on `[u, v]` selected by the minimizing `hkFun` at `(u + v) / 2`. -/
noncomputable def concatPieceAt (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ)
    (u v : ℝ) : ConcatPiece := by
  classical
  let Ks := nonemptyLevels L R r C n X; let mid := (u + v) / 2
  let kStar := if h : Ks.Nonempty then
    (Ks.exists_min_image (fun k ↦ hkFun L R r C n X k mid) h).choose else 0
  let ab := hkAffineAt L R r C n X kStar mid
  exact ⟨u, v, (ε / 2) * ab.1, (ε / 2) * ab.2⟩

private lemma concatPieceAt_left (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ) (u v : ℝ) :
    (concatPieceAt L R r C ε n X u v).left = u := by classical rw [concatPieceAt]

private lemma concatPieceAt_right (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ) (u v : ℝ) :
    (concatPieceAt L R r C ε n X u v).right = v := by classical rw [concatPieceAt]

/-- Partition of `mechDomain R C r` into consecutive affine-exponential `ConcatPiece` intervals
for `unnormalizedDensity`. -/
noncomputable def concatPieces (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ) : List ConcatPiece :=
  let bp := concatBreakpoints L R r C n X
  if bp.length < 2 then [⟨-R - 4 * C * r, R + 4 * C * r, 0, 0⟩]
  else (bp.zip bp.tail).map fun p ↦ concatPieceAt L R r C ε n X p.1 p.2

/-- Unfolding formula for `concatPieces`. -/
lemma concatPieces_def (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    concatPieces L R r C ε n X =
      let bp := concatBreakpoints L R r C n X
      if bp.length < 2 then [⟨-R - 4 * C * r, R + 4 * C * r, 0, 0⟩]
      else (bp.zip bp.tail).map fun p ↦ concatPieceAt L R r C ε n X p.1 p.2 := by rw [concatPieces]

/-- Every `concatPieces` partition contains at least one piece. -/
lemma concatPieces_length_pos (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    0 < (concatPieces L R r C ε n X).length := by
  rw [concatPieces_def]; dsimp only
  split_ifs with h
  · simp
  · rw [List.length_map, List.length_zip, List.length_tail]; omega

private lemma concatBreakpointSet_card_le (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    (concatBreakpointSet L R r C n X).card ≤ 3 * n ^ 2 + 6 * n + 5 := by
  classical
  let B := R + 4 * C * r; let Ks := nonemptyLevels L R r C n X
  let indPts := Ks.biUnion fun k ↦ (hkBreakpoints L R r C n X k).toFinset
  let crossPairs := (Ks ×ˢ Ks).filter fun p ↦ p.1.1 < p.2.1
  let crossPts := crossPairs.biUnion fun p ↦ (hkCrossings L R r C n X p.1 p.2).toFinset
  have hKs_le : Ks.card ≤ n + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ Ks
  have hind_sum : ∑ k ∈ Ks, (hkBreakpoints L R r C n X k).toFinset.card ≤ ∑ _k ∈ Ks, 3 :=
    Finset.sum_le_sum fun k _ ↦ (List.toFinset_card_le _).trans_eq (by simp [hkBreakpoints])
  rw [Finset.sum_const, smul_eq_mul] at hind_sum
  have hind_le : indPts.card ≤ 3 * n + 3 := Finset.card_biUnion_le.trans (by omega)
  have hpairs_le : 2 * crossPairs.card ≤ n * (n + 1) := by
    let allLt := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.1 < p.2.1
    let allGt := allLt.image Prod.swap
    let diag : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.image fun k ↦ (k, k)
    have hd1 : Disjoint allLt allGt := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
      simp only [Finset.mem_filter, allLt, Prod.fst_swap, Prod.snd_swap] at h1 hq; omega
    have hd2 : Disjoint (allLt ∪ allGt) diag := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_union.mp h1 with h | h
      · simp only [Finset.mem_filter, allLt] at h; omega
      · obtain ⟨q, hq, hs⟩ := Finset.mem_image.mp h
        simp only [Finset.mem_filter, allLt] at hq
        simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap, Fin.ext_iff] at hs; omega
    have htot := Finset.card_le_univ (allLt ∪ allGt ∪ diag)
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ Prod.swap_injective,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    have hcp : crossPairs.card ≤ allLt.card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    nlinarith
  have hcross_sum :
      ∑ p ∈ crossPairs, (hkCrossings L R r C n X p.1 p.2).toFinset.card ≤
        ∑ _p ∈ crossPairs, 6 :=
    Finset.sum_le_sum fun p _ ↦ (List.toFinset_card_le _).trans_eq (by simp [hkCrossings])
  rw [Finset.sum_const, smul_eq_mul] at hcross_sum
  have hcross_le : crossPts.card ≤ 3 * n ^ 2 + 3 * n := by
    have := Finset.card_biUnion_le.trans hcross_sum; nlinarith
  let S := (indPts ∪ crossPts).filter fun x ↦ -B ≤ x ∧ x ≤ B
  have hfilt : S.card ≤ 3 * n ^ 2 + 6 * n + 3 :=
    (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans (by omega))
  rw [concatBreakpointSet]; change (insert (-B) (insert B S)).card ≤ _
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hfilt)))

/-- Quadratic upper bound `(concatPieces L R r C ε n X).length ≤ 8 * n ^ 2 + 4 * n + 2`. -/
theorem concatPieces_length_le (L R r C ε : ℝ) {n : ℕ} [NeZero n] (X : Fin n → ℝ) :
    (concatPieces L R r C ε n X).length ≤ 8 * n ^ 2 + 4 * n + 2 := by
  have hn : 1 ≤ n := NeZero.pos n
  have hbp : (concatBreakpoints L R r C n X).length ≤ 3 * n ^ 2 + 6 * n + 5 := by
    rw [concatBreakpoints_def, Finset.length_sort]; exact concatBreakpointSet_card_le L R r C n X
  rw [concatPieces_def]; dsimp only
  split_ifs with h
  · rw [List.length_singleton]; nlinarith
  · rw [List.length_map, List.length_zip, List.length_tail]
    have h1 : min (concatBreakpoints L R r C n X).length
        ((concatBreakpoints L R r C n X).length - 1) ≤ 3 * n ^ 2 + 6 * n + 4 := by omega
    nlinarith

private lemma hkFun_eq_hkAffineAt_on_interval {L R r C : ℝ} {n : ℕ}
    (X : Fin n → ℝ) {k : Fin (n + 1)} (hk : k ∈ nonemptyLevels L R r C n X)
    {u v : ℝ} (hno : ∀ p ∈ concatBreakpointSet L R r C n X, ¬ (u < p ∧ p < v))
    (hu_lo : -R - 4 * C * r ≤ u) (hv_hi : v ≤ R + 4 * C * r) :
    ∀ ω ∈ Set.Icc u v, hkFun L R r C n X k ω =
      (hkAffineAt L R r C n X k ((u + v) / 2)).1 * ω +
        (hkAffineAt L R r C n X k ((u + v) / 2)).2 := by
  let a := levelInf L R r C n X k; let b := levelSup L R r C n X k
  let s := (3 / 2 : ℝ) * r; let mid := (u + v) / 2
  have hle_bp : ∀ x ∈ hkBreakpoints L R r C n X k, (mid ≤ x → v ≤ x) ∧ (x < mid → x ≤ u) := by
    intro x hx
    have hbp : ¬ (u < x ∧ x < v) := by
      intro ⟨hux, hxv⟩; refine hno x ?_ ⟨hux, hxv⟩
      classical
      rw [concatBreakpointSet]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, hk, List.mem_toFinset.mpr hx⟩),
          ⟨by linarith, by linarith⟩⟩))
    exact ⟨fun hmx ↦ le_of_not_gt fun hxv ↦ hbp ⟨by dsimp [mid] at hmx; linarith, hxv⟩,
      fun hxm ↦ le_of_not_gt fun hux ↦ hbp ⟨hux, by dsimp [mid] at hxm; linarith⟩⟩
  have hbp1 := hle_bp (b - s) (by simp [hkBreakpoints, b, s])
  have hbp2 := hle_bp ((a + b) / 2) (by simp [hkBreakpoints, a, b])
  have hbp3 := hle_bp (a + s) (by simp [hkBreakpoints, a, s])
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hkFun_eq_piecewise_affine X hk
  intro ω hω; dsimp [hkAffineAt]
  split_ifs with h1 h2 h3
  · rw [hp1 ω (hω.2.trans (hbp1.1 h1))]; ring
  · exact hp2 ω ⟨(hbp1.2 (lt_of_not_ge h1)).trans hω.1, hω.2.trans (hbp2.1 h2)⟩
  · exact hp3 ω ⟨(hbp2.2 (lt_of_not_ge h2)).trans hω.1, hω.2.trans (hbp3.1 h3)⟩
  · rw [hp4 ω ((hbp3.2 (lt_of_not_ge h3)).trans hω.1)]; ring

private lemma hkAffineAt_mem (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ)
    (k : Fin (n + 1)) (ω : ℝ) :
    let a := levelInf L R r C n X k; let b := levelSup L R r C n X k
    let s := (3 / 2 : ℝ) * r; let c := (1 / 2 : ℝ) * (L * (n : ℝ) / (3 * C))
    hkAffineAt L R r C n X k ω = (0, (k.1 : ℝ) - c * s) ∨
      hkAffineAt L R r C n X k ω = (c, (k.1 : ℝ) - c * b) ∨
      hkAffineAt L R r C n X k ω = (-c, (k.1 : ℝ) + c * a) := by
  dsimp only [hkAffineAt]; split_ifs <;> simp

private lemma crossing_mem_hkCrossings {L R r C : ℝ} {n : ℕ}
    (hL : 0 < L) (hC : 0 < C) [NeZero n] (X : Fin n → ℝ)
    {k ℓ : Fin (n + 1)} (ω₁ ω₂ : ℝ)
    (h_ne : (hkAffineAt L R r C n X k ω₁).1 ≠ (hkAffineAt L R r C n X ℓ ω₂).1) :
    ((hkAffineAt L R r C n X ℓ ω₂).2 - (hkAffineAt L R r C n X k ω₁).2) /
        ((hkAffineAt L R r C n X k ω₁).1 - (hkAffineAt L R r C n X ℓ ω₂).1) ∈
      hkCrossings L R r C n X k ℓ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  dsimp only [hkCrossings]; simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hkAffineAt_mem L R r C n X k ω₁ with h1 | h1 | h1 <;>
    rcases hkAffineAt_mem L R r C n X ℓ ω₂ with h2 | h2 | h2 <;>
    rw [h1, h2] at h_ne ⊢
  · exact absurd rfl h_ne
  · exact Or.inl (by field_simp [hL.ne', hC.ne', hn_pos.ne']; ring)
  · exact Or.inr (Or.inl (by field_simp [hL.ne', hC.ne', hn_pos.ne']; ring))
  · exact Or.inr (Or.inr (Or.inl (by field_simp [hL.ne', hC.ne', hn_pos.ne']; ring)))
  · exact absurd rfl h_ne
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by field_simp [hL.ne', hC.ne', hn_pos.ne']; ring))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by field_simp [hL.ne', hC.ne', hn_pos.ne']; ring)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (by field_simp [hL.ne', hC.ne', hn_pos.ne']; ring)))))
  · exact absurd rfl h_ne

private lemma concatPieceAt_correct {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) (X : Fin n → ℝ) {u v : ℝ}
    (hno : ∀ p ∈ concatBreakpointSet L R r C n X, ¬ (u < p ∧ p < v))
    (hu_lo : -R - 4 * C * r ≤ u) (hv_hi : v ≤ R + 4 * C * r) :
    ∀ ω ∈ Set.Icc u v,
      unnormalizedDensity L R r C ε n X ω =
        Real.exp ((concatPieceAt L R r C ε n X u v).alpha * ω +
          (concatPieceAt L R r C ε n X u v).beta) := by
  classical
  have hC_pos : 0 < C := by linarith
  let Ks := nonemptyLevels L R r C n X
  have hne := nonemptyLevels_nonempty hL hR hr hLr hC X
  let mid := (u + v) / 2
  let kStar := (Ks.exists_min_image (fun k ↦ hkFun L R r C n X k mid) hne).choose
  have hkStar_spec := (Ks.exists_min_image (fun k ↦ hkFun L R r C n X k mid) hne).choose_spec
  have hmin_eq : ∀ ω ∈ Set.Icc u v,
      Ks.inf' hne (fun k ↦ hkFun L R r C n X k ω) = hkFun L R r C n X kStar ω := by
    intro ω hω
    refine le_antisymm (Finset.inf'_le _ hkStar_spec.1) (Finset.le_inf' hne _ fun ℓ hℓ ↦ ?_)
    by_contra hlt; rw [not_le] at hlt
    have hk_aff := hkFun_eq_hkAffineAt_on_interval X hkStar_spec.1 hno hu_lo hv_hi
    have hℓ_aff := hkFun_eq_hkAffineAt_on_interval X hℓ hno hu_lo hv_hi
    let ab1 := hkAffineAt L R r C n X kStar mid; let ab2 := hkAffineAt L R r C n X ℓ mid
    have hmid_mem : mid ∈ Set.Icc u v :=
      ⟨by dsimp [mid]; linarith [hω.1, hω.2], by dsimp [mid]; linarith [hω.1, hω.2]⟩
    have hle_mid : ab1.1 * mid + ab1.2 ≤ ab2.1 * mid + ab2.2 := by
      rw [← hk_aff mid hmid_mem, ← hℓ_aff mid hmid_mem]; exact hkStar_spec.2 ℓ hℓ
    have hlt_ω : ab2.1 * ω + ab2.2 < ab1.1 * ω + ab1.2 := by
      rw [← hk_aff ω hω, ← hℓ_aff ω hω]; exact hlt
    have hα_ne : ab1.1 ≠ ab2.1 := fun heq ↦ by rw [heq] at hle_mid hlt_ω; linarith
    have huv : u < v := lt_of_le_of_ne (hω.1.trans hω.2) fun heq ↦ by
      have hwm : ω = mid := by dsimp [mid]; linarith [hω.1, hω.2, heq]
      rw [hwm] at hlt_ω; linarith
    let ωStar := (ab2.2 - ab1.2) / (ab1.1 - ab2.1)
    have hce : ∀ x, (ab1.1 - ab2.1) * (x - ωStar) = (ab1.1 * x + ab1.2) - (ab2.1 * x + ab2.2) :=
      fun x ↦ by dsimp [ωStar]; field_simp [sub_ne_zero.mpr hα_ne]; ring
    have hωStar_in : u < ωStar ∧ ωStar < v := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hα_ne) with hneg | hpos
      · exact ⟨hω.1.trans_lt (by nlinarith [hneg, hce ω, hlt_ω]),
          (by nlinarith [hneg, hce mid, hle_mid] : ωStar ≤ mid).trans_lt
            (by dsimp [mid]; linarith [huv])⟩
      · exact ⟨(by dsimp [mid]; linarith [huv] : u < mid).trans_le
            (by nlinarith [hpos, hce mid, hle_mid]),
          (by nlinarith [hpos, hce ω, hlt_ω] : ωStar < ω).trans_le hω.2⟩
    have hk_ne_ℓ : kStar ≠ ℓ := fun h ↦ by subst h; exact hα_ne rfl
    have hωStar_bp : ωStar ∈ concatBreakpointSet L R r C n X := by
      rw [concatBreakpointSet]
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_⟩))
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_ne_ℓ) with hlt' | hgt'
        · exact ⟨(kStar, ℓ), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hkStar_spec.1, hℓ⟩, hlt'⟩,
            List.mem_toFinset.mpr (crossing_mem_hkCrossings hL hC_pos X mid mid hα_ne)⟩
        · have hswap : ωStar = (ab1.2 - ab2.2) / (ab2.1 - ab1.1) := by
            dsimp [ωStar]; field_simp [sub_ne_zero.mpr hα_ne, sub_ne_zero.mpr hα_ne.symm]; ring
          refine ⟨(ℓ, kStar), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hℓ, hkStar_spec.1⟩, hgt'⟩, ?_⟩
          rw [hswap]
          exact List.mem_toFinset.mpr (crossing_mem_hkCrossings hL hC_pos X mid mid hα_ne.symm)
      · exact ⟨by linarith, by linarith⟩
    exact hno ωStar hωStar_bp hωStar_in
  intro ω hω
  have hω_dom : ω ∈ mechDomain R C r := by
    rw [mechDomain_def]; exact ⟨hu_lo.trans hω.1, hω.2.trans hv_hi⟩
  rw [unnormalizedDensity_eq_exp_min_hkFun hL hR hr hLr hC hε X hω_dom, hmin_eq ω hω,
    hkFun_eq_hkAffineAt_on_interval X hkStar_spec.1 hno hu_lo hv_hi ω hω]
  dsimp [concatPieceAt]; rw [dite_eq_left hne]; congr 1; ring

private lemma list_interval_cover (a b ω : ℝ) (ha : a ≤ ω) (hb : ω ≤ b) :
    ∀ l : List ℝ, 2 ≤ l.length → l.head? = some a → l.getLast? = some b →
      ∃ i : Fin (l.length - 1), l[i.1] ≤ ω ∧ ω ≤ l[i.1 + 1]
  | [], hl, _, _ => by simp at hl
  | [_], hl, _, _ => by simp at hl
  | x :: y :: t, _, hhd, hlast => by
    have hx : x = a := Option.some.inj (by simpa using hhd)
    by_cases hωy : ω ≤ y
    · exact ⟨⟨0, by simp⟩, by simpa [hx] using ha, hωy⟩
    · rw [not_le] at hωy
      match t with
      | [] => exact absurd (Option.some.inj (by simpa using hlast) ▸ hωy) (not_lt.mpr hb)
      | z :: t' =>
        have hlast' : (y :: z :: t').getLast? = some b := by simpa [List.getLast?_cons] using hlast
        obtain ⟨j, hj1, hj2⟩ :=
          list_interval_cover y b ω hωy.le hb (y :: z :: t') (by simp) rfl hlast'
        exact ⟨⟨j.1 + 1, by simp; omega⟩, hj1, hj2⟩

/-- Main piecewise-affine-exponential decomposition (`lemma:algo:concatenation-laplacian`):
`concatBreakpoints` strictly partitions `[-B, B]` (`B := R + 4 * C * r`) into at most
`8 * n ^ 2 + 4 * n + 2` consecutive `ConcatPiece` intervals covering `mechDomain R C r`, on
each of which `unnormalizedDensity` equals `Real.exp (p.alpha * ω + p.beta)`. -/
theorem concatenation_laplacian {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    let bp := concatBreakpoints L R r C n X; let pieces := concatPieces L R r C ε n X
    bp.Pairwise (· < ·) ∧ bp.head? = some (-R - 4 * C * r) ∧ bp.getLast? = some (R + 4 * C * r) ∧
    pieces.length + 1 = bp.length ∧ pieces.length ≤ 8 * n ^ 2 + 4 * n + 2 ∧
    (∀ i : Fin pieces.length,
      bp[i.1]? = some pieces[i].left ∧ bp[i.1 + 1]? = some pieces[i].right ∧
      pieces[i].left < pieces[i].right) ∧
    (∀ p ∈ pieces, Set.Icc p.left p.right ⊆ mechDomain R C r) ∧
    (∀ ω ∈ mechDomain R C r, ∃ p ∈ pieces, ω ∈ Set.Icc p.left p.right) ∧
    (∀ p ∈ pieces, ∀ ω ∈ Set.Icc p.left p.right,
      unnormalizedDensity L R r C ε n X ω = Real.exp (p.alpha * ω + p.beta)) := by
  classical
  let B := R + 4 * C * r; let bp := concatBreakpoints L R r C n X
  let pieces := concatPieces L R r C ε n X
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hmem_bp : ∀ x, x ∈ bp ↔ x ∈ concatBreakpointSet L R r C n X := fun x ↦ by
    dsimp [bp]; rw [concatBreakpoints_def]; exact Finset.mem_sort _
  have hbounds : ∀ x ∈ bp, -B ≤ x ∧ x ≤ B := by
    intro x hx; rw [hmem_bp, concatBreakpointSet] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ⟨le_rfl, by dsimp [B]; linarith⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact ⟨by dsimp [B]; linarith, le_rfl⟩
      · exact (Finset.mem_filter.mp hx2).2
  have hnegB_mem : -B ∈ bp := by
    rw [hmem_bp, concatBreakpointSet]; exact Finset.mem_insert_self _ _
  have hB_mem : B ∈ bp := by
    rw [hmem_bp, concatBreakpointSet]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hbp_nodup : bp.Nodup := by
    dsimp [bp]; rw [concatBreakpoints_def]; exact Finset.sort_nodup _ _
  have hbp_sorted : bp.Pairwise (· ≤ ·) := by
    dsimp [bp]; rw [concatBreakpoints_def]; exact Finset.pairwise_sort _ _
  have hbp_strict : bp.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hbp_sorted ⊢
    exact fun i j hi hj hij ↦ lt_of_le_of_ne (hbp_sorted i j hi hj hij)
      fun h ↦ hij.ne ((hbp_nodup.getElem_inj_iff).mp h)
  have hbp_len : 2 ≤ bp.length := by
    obtain ⟨i, _, _⟩ := List.getElem_of_mem hnegB_mem
    obtain ⟨j, _, _⟩ := List.getElem_of_mem hB_mem
    have : i ≠ j := fun heq ↦ by subst heq; linarith [hB_pos]
    omega
  have hhead : bp.head? = some (-R - 4 * C * r) := by
    obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hnegB_mem
    have hle : bp[0] ≤ -B := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hkb.le
      · exact hkb ▸ (List.pairwise_iff_getElem.mp hbp_sorted) 0 k (by omega) hk hk_pos
    have hge := (hbounds bp[0] (List.getElem_mem (by omega))).1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1; dsimp [B] at hle hge; linarith
  have hlast : bp.getLast? = some B := by
    obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hB_mem
    have hge : B ≤ bp[bp.length - 1] := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with heq | hlt
      · subst heq; exact hkb.symm.le
      · exact hkb ▸ (List.pairwise_iff_getElem.mp hbp_sorted) k (bp.length - 1) hk (by omega) hlt
    have hle := (hbounds bp[bp.length - 1] (List.getElem_mem (by omega))).2
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      show bp[bp.length - 1] = B by linarith]
  have hpieces_eq : pieces = (bp.zip bp.tail).map fun p ↦ concatPieceAt L R r C ε n X p.1 p.2 := by
    dsimp [pieces]; rw [concatPieces_def]; exact ite_eq_right (by dsimp only [bp] at hbp_len; omega)
  have hlen_eq : pieces.length + 1 = bp.length := by
    rw [hpieces_eq, List.length_map, List.length_zip, List.length_tail]; omega
  have hpiece_eq : ∀ (i : ℕ) (hi : i < pieces.length),
      pieces[i] = concatPieceAt L R r C ε n X bp[i] bp[i + 1] := fun i hi ↦ by
    have hp' := congrArg (fun l ↦ l[i]?) hpieces_eq
    rw [List.getElem?_eq_getElem hi, List.getElem?_map,
      List.getElem?_eq_getElem (by rwa [hpieces_eq, List.length_map] at hi),
      List.getElem_zip, List.getElem_tail] at hp'
    exact Option.some.inj hp'
  have hlr : ∀ (i : ℕ) (hi : i < pieces.length),
      pieces[i].left = bp[i] ∧ pieces[i].right = bp[i + 1] := fun i hi ↦ by
    rw [hpiece_eq i hi, concatPieceAt_left, concatPieceAt_right]; exact ⟨rfl, rfl⟩
  have hidx_props : ∀ i : Fin pieces.length, bp[i.1]? = some pieces[i].left ∧
      bp[i.1 + 1]? = some pieces[i].right ∧ pieces[i].left < pieces[i].right := fun i ↦ by
    have hi_bp : i.1 < bp.length := by have := i.2; omega
    have hi1_bp : i.1 + 1 < bp.length := by have := i.2; omega
    obtain ⟨hl, hr'⟩ := hlr i.1 i.2; rw [Fin.getElem_fin]
    exact ⟨hl ▸ List.getElem?_eq_getElem hi_bp, hr' ▸ List.getElem?_eq_getElem hi1_bp,
      hl ▸ hr' ▸ (List.pairwise_iff_getElem.mp hbp_strict) i.1 (i.1 + 1) hi_bp hi1_bp (by omega)⟩
  have hsub : ∀ p ∈ pieces, Set.Icc p.left p.right ⊆ mechDomain R C r := fun p hp ω hω ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; obtain ⟨hl, hr'⟩ := hlr i hi
    have hl_bd := (hbounds bp[i] (List.getElem_mem (by omega))).1
    have hr_bd := (hbounds bp[i + 1] (List.getElem_mem (by omega))).2
    rw [mechDomain_def]
    exact ⟨by dsimp [B] at hl_bd; linarith [hω.1], by dsimp [B] at hr_bd; linarith [hω.2]⟩
  have hcover : ∀ ω ∈ mechDomain R C r, ∃ p ∈ pieces, ω ∈ Set.Icc p.left p.right := fun ω hω ↦ by
    rw [mechDomain_def] at hω
    obtain ⟨i, hi1, hi2⟩ := list_interval_cover (-R - 4 * C * r) B ω
      hω.1 (by dsimp [B]; linarith [hω.2]) bp hbp_len hhead hlast
    have hi_p : i.1 < pieces.length := by have := i.2; omega
    obtain ⟨hl, hr'⟩ := hlr i.1 hi_p
    exact ⟨pieces[i.1], List.getElem_mem hi_p, ⟨hl ▸ hi1, hr' ▸ hi2⟩⟩
  have hdens : ∀ p ∈ pieces, ∀ ω ∈ Set.Icc p.left p.right,
      unnormalizedDensity L R r C ε n X ω = Real.exp (p.alpha * ω + p.beta) := fun p hp ω hω ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi_bp : i < bp.length := by omega
    have hi1_bp : i + 1 < bp.length := by omega
    obtain ⟨hl, hr'⟩ := hlr i hi
    have hno' : ∀ q ∈ concatBreakpointSet L R r C n X, ¬ (bp[i] < q ∧ q < bp[i + 1]) := by
      intro q hq ⟨h1, h2⟩; obtain ⟨j, hj_bp, hj_eq⟩ := List.getElem_of_mem ((hmem_bp q).mpr hq)
      have hlt_iff : ∀ a b (ha : a < bp.length) (hb : b < bp.length), bp[a] < bp[b] → a < b :=
        fun a b ha hb hab ↦ lt_of_not_ge fun hba ↦ hab.not_ge <| by
          rcases eq_or_lt_of_le hba with rfl | hgt
          · exact le_rfl
          · exact ((List.pairwise_iff_getElem.mp hbp_strict) b a hb ha hgt).le
      have := hlt_iff i j hi_bp hj_bp (hj_eq.symm ▸ h1)
      have := hlt_iff j (i + 1) hj_bp hi1_bp (hj_eq.symm ▸ h2); omega
    have h1 := concatPieceAt_correct hL hR hr hLr hC hε X hno'
      (by have := (hbounds bp[i] (List.getElem_mem hi_bp)).1; dsimp [B] at this; linarith)
      (by have := (hbounds bp[i + 1] (List.getElem_mem hi1_bp)).2; dsimp [B] at this; linarith)
      ω ⟨hl ▸ hω.1, hr' ▸ hω.2⟩
    simpa [← hpiece_eq i hi] using h1
  exact ⟨hbp_strict, hhead, hlast, hlen_eq, concatPieces_length_le L R r C ε X,
    hidx_props, hsub, hcover, hdens⟩

end ConcatenationLaplacian

/-! ### Truncated-Exponential Mixture for `explicitExtendedMech` (`Alg. 7`) -/

section GeneralEstimator

/-- Unnormalized integral mass `∫_{p.left}^{p.right} exp (p.alpha * ω + p.beta) dω`. -/
noncomputable def extendedPieceMass (p : ConcatPiece) : ℝ :=
  ∫ ω in p.left..p.right, Real.exp (p.alpha * ω + p.beta)

/-- Unfolding formula for `extendedPieceMass`. -/
lemma extendedPieceMass_def (p : ConcatPiece) :
    extendedPieceMass p = ∫ ω in p.left..p.right, Real.exp (p.alpha * ω + p.beta) := by
  rw [extendedPieceMass]

private lemma extendedPieceMass_pos {p : ConcatPiece} (hlt : p.left < p.right) :
    0 < extendedPieceMass p := by
  rw [extendedPieceMass_def, intervalIntegral_exp_affine]
  split_ifs with hα
  · exact mul_pos (Real.exp_pos _) (sub_pos.mpr hlt)
  · rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith))) hneg
    · exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))) hpos

/-- Total unnormalized mass `∑_i p_i` across the `concatPieces` partition. -/
noncomputable def extendedMixtureTotalMass (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∑ i : Fin (concatPieces L R r C ε n X).length,
    extendedPieceMass ((concatPieces L R r C ε n X)[i])

/-- Unfolding formula for `extendedMixtureTotalMass`. -/
lemma extendedMixtureTotalMass_def (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    extendedMixtureTotalMass L R r C ε n X =
      ∑ i : Fin (concatPieces L R r C ε n X).length,
        extendedPieceMass ((concatPieces L R r C ε n X)[i]) := by rw [extendedMixtureTotalMass]

/-- Normalized mixture weights `p_i / ∑_j p_j` over `concatPieces`. -/
noncomputable def extendedMixtureWeights (L R r C ε : ℝ) (n : ℕ)
    (X : Fin n → ℝ) : Fin (concatPieces L R r C ε n X).length → ℝ :=
  fun i ↦ extendedPieceMass ((concatPieces L R r C ε n X)[i]) /
    extendedMixtureTotalMass L R r C ε n X

/-- Unfolding formula for `extendedMixtureWeights`. -/
lemma extendedMixtureWeights_def (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ)
    (i : Fin (concatPieces L R r C ε n X).length) :
    extendedMixtureWeights L R r C ε n X i =
      extendedPieceMass ((concatPieces L R r C ε n X)[i]) /
        extendedMixtureTotalMass L R r C ε n X := by rw [extendedMixtureWeights]

/-- Two-uniform sampler (`Alg. 7`) for `explicitExtendedMech`. -/
noncomputable def extendedMixtureSampler (L R r C ε : ℝ) (n : ℕ)
    (X : Fin n → ℝ) (u : ℝ × ℝ) : ℝ :=
  let pieces := concatPieces L R r C ε n X
  have : NeZero pieces.length := ⟨Nat.ne_of_gt (concatPieces_length_pos L R r C ε n X)⟩
  let p := pieces[categoricalCoinSampler (extendedMixtureWeights L R r C ε n X) id u.1]
  truncExpInvCDF p.alpha p.beta p.left p.right u.2

/-- Unfolding formula for `extendedMixtureSampler`. -/
lemma extendedMixtureSampler_def (L R r C ε : ℝ) (n : ℕ)
    (X : Fin n → ℝ) (u : ℝ × ℝ) :
    extendedMixtureSampler L R r C ε n X u =
      let pieces := concatPieces L R r C ε n X
      have : NeZero pieces.length := ⟨Nat.ne_of_gt (concatPieces_length_pos L R r C ε n X)⟩
      let p := pieces[categoricalCoinSampler (extendedMixtureWeights L R r C ε n X) id u.1]
      truncExpInvCDF p.alpha p.beta p.left p.right u.2 := by unfold extendedMixtureSampler; rfl

private lemma extendedMixtureTotalMass_eq_extendedNormConst {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    extendedMixtureTotalMass L R r C ε n X = extendedNormConst L R r C ε n X := by
  obtain ⟨_, hhead, hlast, hlen_eq, _, hidx_props, _, _, hdens⟩ :=
    concatenation_laplacian hL hR hr hLr hC hε X
  let bp := concatBreakpoints L R r C n X; let pieces := concatPieces L R r C ε n X
  let B := R + 4 * C * r; change pieces.length + 1 = bp.length at hlen_eq
  have hcont_exp : ∀ p : ConcatPiece, Continuous fun ω : ℝ ↦ Real.exp (p.alpha * ω + p.beta) :=
    fun _ ↦ by fun_prop
  have hlr_getD : ∀ i : Fin pieces.length,
      pieces[i].left = bp.getD i.1 0 ∧ pieces[i].right = bp.getD (i.1 + 1) 0 := fun i ↦ by
    obtain ⟨h1, h2, _⟩ := hidx_props i
    exact ⟨by rw [List.getD_eq_getElem?_getD, h1]; rfl, by rw [List.getD_eq_getElem?_getD, h2]; rfl⟩
  have hpiece_eq : ∀ i : Fin pieces.length, extendedPieceMass pieces[i] =
      ∫ ω in (bp.getD i.1 0)..(bp.getD (i.1 + 1) 0), unnormalizedDensity L R r C ε n X ω := by
    intro i; obtain ⟨hl_eq, hr_eq⟩ := hlr_getD i
    rw [extendedPieceMass_def, hl_eq, hr_eq]
    refine intervalIntegral.integral_congr fun ω hω ↦ ?_
    rw [Set.uIcc_of_le (by rw [← hl_eq, ← hr_eq]; exact (hidx_props i).2.2.le)] at hω
    exact (hdens pieces[i] (List.getElem_mem i.2) ω ⟨hl_eq ▸ hω.1, hr_eq ▸ hω.2⟩).symm
  have h_all_int : ∀ i < pieces.length, IntervalIntegrable (unnormalizedDensity L R r C ε n X)
      volume (bp.getD i 0) (bp.getD (i + 1) 0) := fun i hi ↦ by
    have hlr := hlr_getD ⟨i, hi⟩; rw [Fin.getElem_fin] at hlr
    exact ((hcont_exp pieces[i]).continuousOn.congr fun ω hω ↦ hdens pieces[i]
      (List.getElem_mem hi) ω ⟨hlr.1 ▸ hω.1, hlr.2 ▸ hω.2⟩).intervalIntegrable_of_Icc
      (by rw [← hlr.1, ← hlr.2]; exact (hidx_props ⟨i, hi⟩).2.2.le)
  have hhead_eq : bp.getD 0 0 = -B := by
    rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hhead]; dsimp [B]; ring
  have hlast_eq : bp.getD pieces.length 0 = B := by
    rw [List.getD_eq_getElem?_getD, show pieces.length = bp.length - 1 by omega,
      ← List.getLast?_eq_getElem?, hlast]; rfl
  rw [extendedMixtureTotalMass_def]
  change (∑ i : Fin pieces.length, extendedPieceMass pieces[i]) = _
  simp_rw [hpiece_eq]
  rw [intervalIntegral_sum_adjacent (fun j ↦ bp.getD j 0) h_all_int, hhead_eq, hlast_eq,
    intervalIntegral.integral_of_le (by dsimp [B]; nlinarith),
    Measure.restrict_congr_set Ioc_ae_eq_Icc, ← show -R - 4 * C * r = -B by dsimp [B]; ring,
    ← mechDomain_def, ← extendedNormConst_def]

/-- Exact truncated-exponential mixture representation (`Alg. 7` / `alg:GeneralEstimator`):
`explicitExtendedMech` equals the piece-mass-weighted finite mixture of `truncExpMeasure`
distributions over `concatPieces`. -/
theorem explicitExtendedMech_eq_truncExp_mixture {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    let pieces := concatPieces L R r C ε n X
    let w := extendedMixtureWeights L R r C ε n X
    explicitExtendedMech L R r C ε n X =
      ∑ i : Fin pieces.length,
        ENNReal.ofReal (w i) •
          truncExpMeasure pieces[i].alpha pieces[i].beta pieces[i].left pieces[i].right := by
  have hC_pos : 0 < C := by linarith
  obtain ⟨hbp_strict, _, _, hlen_eq, _, hidx_props, hsub, hcover, hdens⟩ :=
    concatenation_laplacian hL hR hr hLr hC hε X
  let bp := concatBreakpoints L R r C n X; let pieces := concatPieces L R r C ε n X
  let Z := extendedMixtureTotalMass L R r C ε n X; let w := extendedMixtureWeights L R r C ε n X
  change pieces.length + 1 = bp.length at hlen_eq
  have hZ_eq : extendedNormConst L R r C ε n X = Z :=
    (extendedMixtureTotalMass_eq_extendedNormConst hL hR hr hLr hC hε X).symm
  have hZ_pos : 0 < Z := hZ_eq ▸ (extendedNormConst_pos_and_le hL hR hr hC_pos hε X).1
  have hterm : ∀ i : Fin pieces.length,
      ENNReal.ofReal (w i) •
          truncExpMeasure pieces[i].alpha pieces[i].beta pieces[i].left pieces[i].right =
        volume.withDensity fun ω ↦ ENNReal.ofReal
          ((Set.Icc pieces[i].left pieces[i].right).indicator
            (fun ω ↦ Z⁻¹ * Real.exp (pieces[i].alpha * ω + pieces[i].beta)) ω) := by
    intro i; let p := pieces[i]; let m_i := extendedPieceMass p
    have hm_pos : 0 < m_i := extendedPieceMass_pos (hidx_props i).2.2
    let ν := (volume.restrict (Set.Icc p.left p.right)).withDensity
      fun ω ↦ ENNReal.ofReal (Real.exp (p.alpha * ω + p.beta))
    have hcont : Continuous fun ω : ℝ ↦ Real.exp (p.alpha * ω + p.beta) := by fun_prop
    have hν_univ : ν Set.univ = ENNReal.ofReal m_i := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      congr 1; rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (hidx_props i).2.2.le, ← extendedPieceMass_def]
    have hwi : w i = m_i / Z := extendedMixtureWeights_def L R r C ε n X i
    rw [truncExpMeasure_def]; change ENNReal.ofReal (w i) • ProbabilityTheory.cond ν Set.univ = _
    rw [ProbabilityTheory.cond, Measure.restrict_univ, hν_univ, hwi]; dsimp only [ν]
    rw [← withDensity_indicator measurableSet_Icc, smul_smul, ENNReal.ofReal_div_of_pos hZ_pos,
      div_eq_mul_inv, mul_comm (ENNReal.ofReal m_i) (ENNReal.ofReal Z)⁻¹, mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hm_pos).ne' ENNReal.ofReal_lt_top.ne,
      mul_one, ← withDensity_smul _ ((hcont.measurable.ennreal_ofReal).indicator measurableSet_Icc)]
    refine withDensity_congr_ae (ae_of_all volume fun ω ↦ ?_)
    dsimp only [p, Pi.smul_apply, smul_eq_mul]
    by_cases hω : ω ∈ Set.Icc pieces[i].left pieces[i].right
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
        ← ENNReal.ofReal_inv_of_pos hZ_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero, ENNReal.ofReal_zero]
  have hmeas_term : ∀ i : Fin pieces.length, Measurable fun ω ↦ ENNReal.ofReal
      ((Set.Icc pieces[i].left pieces[i].right).indicator
        (fun ω ↦ Z⁻¹ * Real.exp (pieces[i].alpha * ω + pieces[i].beta)) ω) := fun i ↦
    (((by fun_prop : Continuous fun ω : ℝ ↦
      Z⁻¹ * Real.exp (pieces[i].alpha * ω + pieces[i].beta)).measurable).indicator
        measurableSet_Icc).ennreal_ofReal
  have hm_lhs : Measurable fun ω ↦ ENNReal.ofReal (unnormalizedDensity L R r C ε n X ω) :=
    ((measurable_unnormalizedDensity hL hR hr hLr hC hε).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  change explicitExtendedMech L R r C ε n X = ∑ i : Fin pieces.length, ENNReal.ofReal (w i) •
    truncExpMeasure pieces[i].alpha pieces[i].beta pieces[i].left pieces[i].right
  simp_rw [hterm]
  rw [withDensity_finset_sum Finset.univ _ (fun i _ ↦ hmeas_term i), explicitExtendedMech_def,
    hZ_eq, ← ENNReal.ofReal_inv_of_pos hZ_pos, ← withDensity_smul _ hm_lhs]
  refine withDensity_congr_ae ?_
  have hae_notMem : ∀ᵐ ω ∂volume, ω ∉ bp.toFinset := by
    rw [ae_iff]; simpa using Finset.measure_zero bp.toFinset volume
  filter_upwards [hae_notMem] with ω hω_not_bp
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
  by_cases hω_dom : ω ∈ mechDomain R C r
  · obtain ⟨p, hp_mem, hω_p⟩ := hcover ω hω_dom
    obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hp_mem
    have hsep : ∀ j k : Fin pieces.length, j.1 < k.1 →
        ω ∈ Set.Icc pieces[j].left pieces[j].right →
        ω ∈ Set.Icc pieces[k].left pieces[k].right → False := fun j k hjk hj hk ↦ by
      obtain ⟨_, hbp_j1, _⟩ := hidx_props j; obtain ⟨hbp_k, _, _⟩ := hidx_props k
      have hj1_bp : j.1 + 1 < bp.length := by have := j.2; omega
      have hk_bp : k.1 < bp.length := by have := k.2; omega
      have hle_bp : bp[j.1 + 1] ≤ bp[k.1] := by
        rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hjk) with heq | hlt2
        · exact (Option.some.inj (by
            rw [← List.getElem?_eq_getElem hj1_bp, heq, List.getElem?_eq_getElem hk_bp])).le
        · exact ((List.pairwise_iff_getElem.mp hbp_strict) (j.1 + 1) k.1 hj1_bp hk_bp hlt2).le
      rw [List.getElem?_eq_getElem hj1_bp] at hbp_j1; rw [List.getElem?_eq_getElem hk_bp] at hbp_k
      have hω_eq : ω = bp[k.1] := le_antisymm
        (by linarith [hj.2, Option.some.inj hbp_j1.symm, hle_bp])
        (Option.some.inj hbp_k.symm ▸ hk.1)
      exact hω_not_bp (List.mem_toFinset.mpr (hω_eq ▸ List.getElem_mem hk_bp))
    rw [hdens pieces[i₀] (List.getElem_mem hi₀) ω hω_p, Finset.sum_eq_single ⟨i₀, hi₀⟩]
    · rw [Fin.getElem_fin, Set.indicator_of_mem hω_p]
    · intro j _ hj_ne
      have hnot : ω ∉ Set.Icc pieces[j].left pieces[j].right := fun hj ↦ by
        rcases lt_or_gt_of_ne (fun h ↦ hj_ne (Fin.ext h)) with hlt | hgt
        · exact hsep j ⟨i₀, hi₀⟩ hlt hj hω_p
        · exact hsep ⟨i₀, hi₀⟩ j hgt hω_p hj
      rw [Set.indicator_of_notMem hnot, ENNReal.ofReal_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [unnormalizedDensity_eq_zero_notMem X hω_dom, mul_zero, ENNReal.ofReal_zero,
      (Finset.sum_eq_zero fun i _ ↦ by
        rw [Fin.getElem_fin, Set.indicator_of_notMem
          (fun h ↦ hω_dom (hsub _ (List.getElem_mem i.2) h)), ENNReal.ofReal_zero])]

/-- Pushing `Unif[0, 1] × Unif[0, 1]` forward along `extendedMixtureSampler` yields
`explicitExtendedMech`. -/
theorem explicitExtendedMech_eq_map_sampler {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).map
      (extendedMixtureSampler L R r C ε n X) = explicitExtendedMech L R r C ε n X := by
  let pieces := concatPieces L R r C ε n X
  have : NeZero pieces.length := ⟨Nat.ne_of_gt (concatPieces_length_pos L R r C ε n X)⟩
  let w := extendedMixtureWeights L R r C ε n X
  let samplers : Fin pieces.length → ℝ → ℝ := fun i u ↦
    truncExpInvCDF pieces[i].alpha pieces[i].beta pieces[i].left pieces[i].right u
  have hZ_pos : 0 < extendedMixtureTotalMass L R r C ε n X := by
    rw [extendedMixtureTotalMass_eq_extendedNormConst hL hR hr hLr hC hε X]
    exact (extendedNormConst_pos_and_le hL hR hr (by linarith) hε X).1
  obtain ⟨_, _, _, _, _, hidx_props, _, _, _⟩ := concatenation_laplacian hL hR hr hLr hC hε X
  have hw_nn : ∀ i : Fin pieces.length, 0 ≤ w i := fun i ↦ by
    dsimp [w]; rw [extendedMixtureWeights_def]
    exact div_nonneg (extendedPieceMass_pos (hidx_props i).2.2).le hZ_pos.le
  have hw_sum : ∑ i : Fin pieces.length, w i = 1 := by
    dsimp [w]; simp_rw [extendedMixtureWeights_def, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← extendedMixtureTotalMass_def, mul_inv_cancel₀ hZ_pos.ne']
  rw [show extendedMixtureSampler L R r C ε n X =
      fun u : ℝ × ℝ ↦ samplers (categoricalCoinSampler w id u.1) u.2 from
        funext fun ⟨u₁, u₂⟩ ↦ extendedMixtureSampler_def L R r C ε n X (u₁, u₂),
    prod_uniform_map_categoricalCoinSampler hw_nn hw_sum samplers
      (fun _ ↦ measurable_truncExpInvCDF _ _ _ _),
    explicitExtendedMech_eq_truncExp_mixture hL hR hr hLr hC hε X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; exact truncExpInvCDF_map pieces[i].alpha pieces[i].beta (hidx_props i).2.2

end GeneralEstimator

end Papers.arxiv_2011_06202
