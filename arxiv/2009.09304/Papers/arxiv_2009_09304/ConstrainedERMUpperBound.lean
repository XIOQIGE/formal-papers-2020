module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_09304.ConstrainedERMLocalization

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Constrained Least Squares Excess Risk Upper Bound and Boundary Analysis

This module formalizes the localized multiplier fixed-point expectation bound, the non-asymptotic
expected excess-risk upper bounds for constrained empirical risk minimization (constrained least
squares) over Euclidean balls, and the sharp boundary behavior at `min n d = 1` from Vaškevičius
and Zhivotovskiy, *Suboptimality of constrained least squares and improvements via non-linear
predictors* (`arXiv:2009.09304v2`, *Bernoulli* 29(1), 2023) in Lean 4 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_09304.integrable_multFixedPoint_sq`,
  `Papers.arxiv_2009_09304.integral_multFixedPoint_sq_le`: expected localized multiplier
  fixed-point bound via ghost-sample Rademacher symmetrization and ridge leverage scores.
- `Papers.arxiv_2009_09304.IsIIDSample.thm_main_repaired_explicit`,
  `Papers.arxiv_2009_09304.thm_main_repaired`,
  `Papers.arxiv_2009_09304.IsIIDSample.thm_main_repaired`,
  `Papers.arxiv_2009_09304.thm_main_of_two_le_min`: constrained least squares expected excess
  risk bound with `log (2 * min n d)` for all `n, d ≥ 1`, and `log (min n d)` for `2 ≤ min n d`.
- `Papers.arxiv_2009_09304.thm_main_slowRate`,
  `Papers.arxiv_2009_09304.thm_main_fastRate_of_noise_sq_le`: `1 / √n` slow-rate and `d / n`
  bounded-noise fast-rate corollaries.
- `Papers.arxiv_2009_09304.exists_counterexample_thm_main_at_min_eq_one`,
  `Papers.arxiv_2009_09304.not_thm_main_at_min_eq_one`,
  `Papers.arxiv_2009_09304.not_thm_main_dim_one`: noiseless bounded counterexamples showing
  the unadjusted `log (min n d)` bound fails whenever `min n d = 1`.

## Source correspondence

- Section 2.1 (Theorem 2.1, Equation (10)): `thm_main_repaired_explicit`, `thm_main_repaired`,
  `IsIIDSample.thm_main_repaired`, `thm_main_of_two_le_min`, `IsIIDSample.thm_main_of_two_le_min`.
- Section 2.4: `thm_main_slowRate`, `thm_main_fastRate_of_noise_sq_le`.
- Section 4.1 (Multiplier Term): `integrable_multFixedPoint_sq`, `integral_multFixedPoint_sq_le`.

## Formalization notes

- In `arXiv:2009.09304v2`, Section 2.1, Theorem 2.1 (Equation (10)), the low-noise complexity term
  is written with `log(min{n, d})` for all `n, d, b, r > 0`. In the proof (Section 4.1, Quadratic
  term, lines 751–822), Oliveira's rank-one concentration bound produces
  `2 log(min{n, d}) + 2 log 2 + log(1/δ) = 2 log(2 min{n, d}) + log(1/δ)`, and `2 log 2` is
  absorbed into `c_1 log(min{n, d})`. That absorption holds whenever `min{n, d} ≥ 2`
  (`thm_main_of_two_le_min`), whereas at `min{n, d} = 1` one has `log(min{n, d}) = 0`. For every
  `n, d ≥ 1` with `min{n, d} = 1` and any `b, r > 0`, taking `(X, Y) = (r e_0, r b)` with
  probability `1/2` and `(0, 0)` with probability `1/2` yields noiseless optimal predictor
  `ω^*_b = b e_0` (`R(ω^*_b) = 0`, multiplier term `0`) and right-hand side `c λ r^2 b^2 / n → 0`
  as `λ → 0^+`, while the minimum-norm constrained ERM incurs expected excess risk at least
  `2^{-(n+1)} r^2 b^2 > 0` (`not_thm_main_at_min_eq_one`). Retaining `log(2 min{n, d})`
  (`thm_main_repaired`) restores the bound for all `n, d ≥ 1`; see `README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2009_09304

private abbrev Sample (d n : ℕ) : Type := Fin n → EuclideanSpace ℝ (Fin d) × ℝ

/-! ### 1. Localized Multiplier Process Bound via Ghost Symmetrization and Ridge Leverage -/

private lemma posSemidef_quad_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  have heq : ⟪x, M.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ M.mulVec x.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  simpa [heq] using hM.dotProduct_mulVec_nonneg x.ofLp

private lemma inner_toEuclideanLin_regSampleMoment {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (μ₀ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (regSampleMoment X μ₀).toEuclideanLin v⟫_ℝ =
      (μ₀ / (n : ℝ)) * ‖v‖ ^ 2 + empQuadraticProcess X v := by
  rw [regSampleMoment_def, map_smul, LinearMap.smul_apply, real_inner_smul_right,
    inner_toEuclideanLin_unnormRegGram, empQuadraticProcess_def,
    show (∑ i : Fin n, ⟪X i, v⟫_ℝ ^ 2) = ∑ i : Fin n, ⟪v, X i⟫_ℝ ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]]; ring

private lemma quad_sub_posDef_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (a : EuclideanSpace ℝ (Fin d)) :
    (∀ v, |⟪a, v⟫_ℝ| - ⟪v, M.toEuclideanLin v⟫_ℝ ≤ (4⁻¹ : ℝ) * ⟪a, M⁻¹.toEuclideanLin a⟫_ℝ) ∧
      ⟪a, (2⁻¹ : ℝ) • M⁻¹.toEuclideanLin a⟫_ℝ -
        ⟪(2⁻¹ : ℝ) • M⁻¹.toEuclideanLin a,
          M.toEuclideanLin ((2⁻¹ : ℝ) • M⁻¹.toEuclideanLin a)⟫_ℝ =
        (4⁻¹ : ℝ) * ⟪a, M⁻¹.toEuclideanLin a⟫_ℝ := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det _).mp hM.isUnit
  have hMinv : M.toEuclideanLin (M⁻¹.toEuclideanLin a) = a := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  let v₀ : EuclideanSpace ℝ (Fin d) := (2⁻¹ : ℝ) • M⁻¹.toEuclideanLin a
  have hMv₀ : M.toEuclideanLin v₀ = (2⁻¹ : ℝ) • a := by dsimp [v₀]; rw [map_smul, hMinv]
  have hone : ∀ v, ⟪a, v⟫_ℝ - ⟪v, M.toEuclideanLin v⟫_ℝ ≤
      (4⁻¹ : ℝ) * ⟪a, M⁻¹.toEuclideanLin a⟫_ℝ := fun v ↦ by
    have hnn := posSemidef_quad_nonneg hM.posSemidef (v - v₀)
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      ← LinearMap.adjoint_inner_left M.toEuclideanLin v v₀,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.1.eq, hMv₀] at hnn
    dsimp [v₀] at hnn
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a (M⁻¹.toEuclideanLin a), real_inner_comm a v] at hnn
    linarith
  refine ⟨fun v ↦ ?_, ?_⟩
  · rcases le_total 0 ⟪a, v⟫_ℝ with h | h
    · rw [abs_of_nonneg h]; exact hone v
    · rw [abs_of_nonpos h]; simpa [inner_neg_right, map_neg, inner_neg_left] using hone (-v)
  · change ⟪a, v₀⟫_ℝ - ⟪v₀, M.toEuclideanLin v₀⟫_ℝ = _
    rw [hMv₀]; dsimp [v₀]
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a (M⁻¹.toEuclideanLin a)]; ring

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma sum_boolSign_mul {n : ℕ} (i j : Fin n) :
    (∑ σ : Fin n → Bool, boolSign (σ i) * boolSign (σ j)) =
      if i = j then (2 : ℝ) ^ n else 0 := by
  split_ifs with hij
  · subst hij
    have hsq : ∀ b : Bool, boolSign b * boolSign b = 1 := by rintro (_ | _) <;> norm_num [boolSign]
    simp [hsq]
  · let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun σ ↦ Function.update σ i (!σ i)
        invFun := fun σ ↦ Function.update σ i (!σ i)
        left_inv := fun σ ↦ by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun σ ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
    have hsum := Equiv.sum_comp e (fun σ : Fin n → Bool ↦ boolSign (σ i) * boolSign (σ j))
    have hneg : (∑ σ : Fin n → Bool, boolSign (e σ i) * boolSign (e σ j)) =
        - ∑ σ : Fin n → Bool, boolSign (σ i) * boolSign (σ j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hnot : ∀ b : Bool, boolSign (!b) = -boolSign b := by
        rintro (_ | _) <;> norm_num [boolSign]
      simp [e, Ne.symm hij, hnot]
    linarith

private lemma measurable_quadForm_inv {α : Type*} [MeasurableSpace α] {d : ℕ}
    {a : α → EuclideanSpace ℝ (Fin d)} {M : α → Matrix (Fin d) (Fin d) ℝ}
    (ha : Measurable a) (hM : ∀ j k, Measurable fun x ↦ M x j k) :
    Measurable fun x ↦ ⟪a x, (M x)⁻¹.toEuclideanLin (a x)⟫_ℝ := by
  have hM_all : Measurable M := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ hM j k
  have hinv_mat : Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦ A⁻¹ := by
    rw [show (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate by
      ext A j k; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have hMinv := hinv_mat.comp hM_all
  have heq : (fun x ↦ ⟪a x, (M x)⁻¹.toEuclideanLin (a x)⟫_ℝ) = fun x ↦
      ∑ j : Fin d, ∑ k : Fin d, (a x).ofLp j * ((M x)⁻¹ j k) * (a x).ofLp k := by
    ext x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hcoord : ∀ c : Fin d, Measurable fun x ↦ (a x).ofLp c := fun c ↦
    (measurable_pi_apply c).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp ha)
  exact ((hcoord j).mul ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp hMinv))).mul
    (hcoord k)

private lemma integral_empAvg_eq {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {n : ℕ} (hn : 0 < n) {P : Measure α} [IsProbabilityMeasure P]
    {g : α → ℝ} (hg_cont : Continuous g) (hg_int : Integrable g P) :
    Integrable (fun s : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (s i))
        (Measure.pi fun _ : Fin n ↦ P) ∧
      (∫ s : Fin n → α, (n : ℝ)⁻¹ * ∑ i : Fin n, g (s i) ∂(Measure.pi fun _ : Fin n ↦ P)) =
        ∫ z, g z ∂P := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint_i : ∀ i : Fin n, Integrable (fun s : Fin n → α ↦ g (s i))
      (Measure.pi fun _ : Fin n ↦ P) := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P)
      i).integrable_comp_of_integrable hg_int
  refine ⟨(integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have heach : ∀ i : Fin n,
      (∫ s : Fin n → α, g (s i) ∂(Measure.pi fun _ : Fin n ↦ P)) = ∫ z, g z ∂P := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw.integral_comp
      hg_cont.aestronglyMeasurable
  simp_rw [heach, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_ne]

/-- Integrability of `(multFixedPoint P ωStar b s) ^ 2` under `Measure.pi (fun _ : Fin n ↦ P)`
whenever `P` has bounded covariates and square-integrable response. -/
theorem integrable_multFixedPoint_sq {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {b r : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)} (hStar : ωStar ∈ ballConstraint d b)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P) :
    Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (multFixedPoint P ωStar b s) ^ 2) (Measure.pi fun _ : Fin n ↦ P) := by
  let Pn : Measure (Sample d n) := Measure.pi fun _ : Fin n ↦ P
  have hb : 0 ≤ b := (norm_nonneg ωStar).trans (mem_ballConstraint_iff.mp hStar)
  have hint_sq := integrable_sq_sub_inner hr hY ωStar
  let dom : Sample d n → ℝ := fun s ↦
    10 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((noiseFunc ωStar (s i)) ^ 2 + 4 * b ^ 2 * r ^ 2) +
      (risk P ωStar + 4 * b ^ 2 * r ^ 2)) + 1
  have hdom_int : Integrable dom Pn :=
    ((((integrable_finsetSum Finset.univ fun i _ ↦
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P)
        i).integrable_comp_of_integrable hint_sq).add (integrable_const _)).const_mul _).add
      (integrable_const _)).const_mul 10).add (integrable_const 1)
  refine hdom_int.mono' ((measurable_multFixedPoint (n := n) (hr.memLp_fst 2) hY hStar).pow_const
    2).aestronglyMeasurable ?_
  filter_upwards [eventually_all.mpr fun i : Fin n ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hr.2]
    with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hdom_pos : 0 < dom s := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      (by positivity : 0 ≤ (noiseFunc ωStar (s i)) ^ 2 + 4 * b ^ 2 * r ^ 2)
    have := risk_nonneg P ωStar; dsimp [dom]; positivity
  let t₀ : ℝ := Real.sqrt (dom s)
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr hdom_pos
  have hloc_le : locMultSup P ωStar b s t₀ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((noiseFunc ωStar (s i)) ^ 2 + 4 * b ^ 2 * r ^ 2) +
        (risk P ωStar + 4 * b ^ 2 * r ^ 2) := by
    rw [locMultSup_def]
    refine csSup_le ⟨_, ⟨ωStar, omegaStar_mem_locBall P hStar ht₀_pos.le, rfl⟩⟩ ?_
    rintro _ ⟨ω, hω_loc, rfl⟩
    obtain ⟨hω_B, _⟩ := mem_locBall_iff.mp hω_loc
    dsimp only
    have hdn : ‖ω - ωStar‖ ≤ 2 * b := (norm_sub_le _ _).trans
      (by linarith [mem_ballConstraint_iff.mp hω_B, mem_ballConstraint_iff.mp hStar])
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d) × ℝ, ‖z.1‖ ≤ r →
        |2 * (⟪ωStar, z.1⟫_ℝ - z.2) * ⟪ω - ωStar, z.1⟫_ℝ| ≤
          (noiseFunc ωStar z) ^ 2 + 4 * b ^ 2 * r ^ 2 := fun z hz ↦ by
      have hcs := (abs_real_inner_le_norm (ω - ωStar) z.1).trans
        (mul_le_mul hdn hz (norm_nonneg _) (by positivity))
      have hsq_in : ⟪ω - ωStar, z.1⟫_ℝ ^ 2 ≤ 4 * b ^ 2 * r ^ 2 := by
        simpa only [sq_abs, show (2 * b * r) ^ 2 = 4 * b ^ 2 * r ^ 2 by ring] using
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        show |⟪ωStar, z.1⟫_ℝ - z.2| = |noiseFunc ωStar z| by rw [noiseFunc_apply, abs_sub_comm]]
      nlinarith [sq_nonneg (|noiseFunc ωStar z| - |⟪ω - ωStar, z.1⟫_ℝ|),
        sq_abs (noiseFunc ωStar z), sq_abs ⟪ω - ωStar, z.1⟫_ℝ]
    have hemp_bd : |empMultiplierProcess (sampleCovariates s) (sampleResponses s) ωStar
        (ω - ωStar)| ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((noiseFunc ωStar (s i)) ^ 2 + 4 * b ^ 2 * r ^ 2) := by
      rw [empMultiplierProcess_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hpt (s i) (hs i))) (by positivity)
    have hpop_bd : |popMultiplierProcess P ωStar (ω - ωStar)| ≤
        risk P ωStar + 4 * b ^ 2 * r ^ 2 := by
      rw [popMultiplierProcess_def]
      have hae := hr.2.mono fun z hz ↦ hpt z hz
      have hint_dom := hint_sq.add (integrable_const (4 * b ^ 2 * r ^ 2))
      refine abs_integral_le_integral_abs.trans ((integral_mono_ae ?_ hint_dom hae).trans ?_)
      · exact hint_dom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (hae.mono fun _ hz ↦ by rwa [Real.norm_of_nonneg (abs_nonneg _)])
      · simp only [Pi.add_apply]
        rw [integral_add hint_sq (integrable_const _), integral_const, probReal_univ, one_smul]
        rfl
    exact (abs_sub _ _).trans (by linarith)
  have ht₀_sq : t₀ ^ 2 = dom s := Real.sq_sqrt hdom_pos.le
  exact (pow_le_pow_left₀ (multFixedPoint_nonneg (hr.memLp_fst 2) hY hStar s)
    (multFixedPoint_le_of_locMultSup_le ht₀_pos
      (hloc_le.trans (by dsimp only [dom] at ht₀_sq; linarith))) 2).trans_eq ht₀_sq

private def swapSign {d n : ℕ} (σ : Fin n → Bool)
    (p : Sample d n × Sample d n) : Sample d n × Sample d n :=
  (fun i ↦ if σ i then p.1 i else p.2 i, fun i ↦ if σ i then p.2 i else p.1 i)

private lemma measurable_swapSign {d n : ℕ} (σ : Fin n → Bool) :
    Measurable (swapSign (d := d) σ) :=
  (measurable_pi_iff.mpr fun i ↦ by cases σ i <;> fun_prop).prodMk
    (measurable_pi_iff.mpr fun i ↦ by cases σ i <;> fun_prop)

private def swapSignEquiv {d n : ℕ} (σ : Fin n → Bool) :
    (Sample d n × Sample d n) ≃ᵐ (Sample d n × Sample d n) where
  toFun := swapSign σ
  invFun := swapSign σ
  left_inv := fun ⟨s, s'⟩ ↦
    Prod.ext (funext fun i ↦ by dsimp [swapSign]; cases σ i <;> rfl)
      (funext fun i ↦ by dsimp [swapSign]; cases σ i <;> rfl)
  right_inv := fun ⟨s, s'⟩ ↦
    Prod.ext (funext fun i ↦ by dsimp [swapSign]; cases σ i <;> rfl)
      (funext fun i ↦ by dsimp [swapSign]; cases σ i <;> rfl)
  measurable_toFun := measurable_swapSign σ
  measurable_invFun := measurable_swapSign σ

private lemma measurePreserving_swapSign {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P] (σ : Fin n → Bool) :
    MeasurePreserving (swapSignEquiv (d := d) σ)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let α := EuclideanSpace ℝ (Fin d) × ℝ
  let ev := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin n)
  have he := measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ ↦ P) (fun _ ↦ P)
  let f_coord : Fin n → α × α → α × α := fun i ↦ if σ i then id else Prod.swap
  have hf_mp := measurePreserving_pi (fun _ : Fin n ↦ P.prod P) (fun _ : Fin n ↦ P.prod P)
    (f := f_coord) fun i ↦ by
      dsimp [f_coord]; split_ifs
      · exact MeasurePreserving.id _
      · exact Measure.measurePreserving_swap
  have hswap_eq : (swapSignEquiv (d := d) σ : _ → _) =
      (ev ∘ (fun g i ↦ f_coord i (g i)) ∘ ev.symm) := by
    funext ⟨s, s'⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      · simp only [swapSignEquiv, swapSign, ev, f_coord, Function.comp_apply,
          MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, MeasurableEquiv.symm_mk, Equiv.coe_fn_symm_mk]
        cases σ i <;> rfl
  rw [hswap_eq]; exact he.comp (hf_mp.comp he.symm)

private def bVec {d n : ℕ} (ωStar : EuclideanSpace ℝ (Fin d)) (σ : Fin n → Bool)
    (s : Sample d n) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (boolSign (σ i) * 2 * (⟪ωStar, (s i).1⟫_ℝ - (s i).2)) • (s i).1

private def mVec {d n : ℕ} (ωStar : EuclideanSpace ℝ (Fin d)) (s : Sample d n) :
    EuclideanSpace ℝ (Fin d) := bVec ωStar (fun _ ↦ true) s

private def M_half {d n : ℕ} (μ₀ : ℝ) (s : Sample d n) : Matrix (Fin d) (Fin d) ℝ :=
  (40⁻¹ : ℝ) • regSampleMoment (sampleCovariates s) μ₀

private def M_sum {d n : ℕ} (μ₀ : ℝ) (s s' : Sample d n) : Matrix (Fin d) (Fin d) ℝ :=
  M_half μ₀ s + M_half μ₀ s'

private def H_star {d n : ℕ} (ωStar : EuclideanSpace ℝ (Fin d)) (μ₀ : ℝ)
    (s s' : Sample d n) : ℝ :=
  (4⁻¹ : ℝ) * ⟪mVec ωStar s - mVec ωStar s',
    (M_sum μ₀ s s')⁻¹.toEuclideanLin (mVec ωStar s - mVec ωStar s')⟫_ℝ

private def Q_quad {d n : ℕ} (ωStar : EuclideanSpace ℝ (Fin d)) (μ₀ : ℝ)
    (σ : Fin n → Bool) (s : Sample d n) : ℝ :=
  (4⁻¹ : ℝ) * ⟪bVec ωStar σ s, (M_half μ₀ s)⁻¹.toEuclideanLin (bVec ωStar σ s)⟫_ℝ

private lemma posDef_M_half {d n : ℕ} (hn : 0 < n) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (s : Sample d n) :
    (M_half μ₀ s).PosDef :=
  (posDef_regSampleMoment hn (sampleCovariates s) hμ₀).smul (by norm_num)

private lemma posDef_M_sum {d n : ℕ} (hn : 0 < n) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (s s' : Sample d n) :
    (M_sum μ₀ s s').PosDef :=
  (posDef_M_half hn hμ₀ s).add_posSemidef (posDef_M_half hn hμ₀ s').posSemidef

private lemma Q_quad_dom {d n : ℕ} (hn : 0 < n) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (ωStar : EuclideanSpace ℝ (Fin d)) (σ : Fin n → Bool) (s : Sample d n) :
    0 ≤ Q_quad ωStar μ₀ σ s ∧
      Q_quad ωStar μ₀ σ s ≤ 40 * (n : ℝ)⁻¹ * ∑ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 := by
  refine ⟨mul_nonneg (by positivity)
    (posSemidef_quad_nonneg (posDef_M_half hn hμ₀ s).posSemidef.inv (bVec ωStar σ s)), ?_⟩
  obtain ⟨_, heq_v₀⟩ := quad_sub_posDef_le (posDef_M_half hn hμ₀ s) (bVec ωStar σ s)
  let v₀ := (2⁻¹ : ℝ) • (M_half μ₀ s)⁻¹.toEuclideanLin (bVec ωStar σ s)
  change ⟪bVec ωStar σ s, v₀⟫_ℝ - ⟪v₀, (M_half μ₀ s).toEuclideanLin v₀⟫_ℝ =
    Q_quad ωStar μ₀ σ s at heq_v₀
  have h1 : ⟪bVec ωStar σ s, v₀⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n,
      boolSign (σ i) * 2 * (⟪ωStar, (s i).1⟫_ℝ - (s i).2) * ⟪(s i).1, v₀⟫_ℝ := by
    dsimp only [bVec]; rw [real_inner_smul_left, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left]
  have h2_fn : ∀ u, (40⁻¹ : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪(s i).1, u⟫_ℝ ^ 2) ≤
      ⟪u, (M_half μ₀ s).toEuclideanLin u⟫_ℝ := fun u ↦ by
    dsimp only [M_half]
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_right,
      inner_toEuclideanLin_regSampleMoment, empQuadraticProcess_def,
      show (∑ i : Fin n, ⟪(s i).1, u⟫_ℝ ^ 2) = ∑ i : Fin n, ⟪u, (s i).1⟫_ℝ ^ 2 from
        Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have h2 := h2_fn v₀; rw [← heq_v₀]
  have hsum_le :
      ⟪bVec ωStar σ s, v₀⟫_ℝ - (40⁻¹ : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪(s i).1, v₀⟫_ℝ ^ 2) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, 40 * (noiseFunc ωStar (s i)) ^ 2 := by
    rw [h1, ← mul_assoc, mul_comm (40⁻¹ : ℝ), mul_assoc, ← mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    have hbs : (boolSign (σ i)) ^ 2 = 1 := by cases σ i <;> norm_num [boolSign]
    rw [show ⟪ωStar, (s i).1⟫_ℝ - (s i).2 = -noiseFunc ωStar (s i) by rw [noiseFunc_apply]; ring]
    nlinarith [show 0 ≤ (40⁻¹ : ℝ) *
      (⟪(s i).1, v₀⟫_ℝ + 40 * boolSign (σ i) * noiseFunc ωStar (s i)) ^ 2 by positivity]
  rw [← Finset.mul_sum] at hsum_le; linarith

private lemma H_star_swapSign_le {d n : ℕ} (hn : 0 < n) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (ωStar : EuclideanSpace ℝ (Fin d)) (σ : Fin n → Bool) (p : Sample d n × Sample d n) :
    H_star ωStar μ₀ (swapSign σ p).1 (swapSign σ p).2 ≤
      Q_quad ωStar μ₀ σ p.1 + Q_quad ωStar μ₀ σ p.2 := by
  rcases p with ⟨s, s'⟩
  have hM_inv_swap : M_sum μ₀ (swapSign σ (s, s')).1 (swapSign σ (s, s')).2 = M_sum μ₀ s s' := by
    dsimp only [M_sum, M_half, swapSign]
    simp_rw [regSampleMoment_def, unnormRegGram_def, sampleCovariates_apply]
    simp only [smul_add, apply_ite Prod.fst]
    have hsum_eq : (∑ i : Fin n, outerProd (if σ i then (s i).1 else (s' i).1)) +
        (∑ i : Fin n, outerProd (if σ i then (s' i).1 else (s i).1)) =
        (∑ i : Fin n, outerProd (s i).1) + ∑ i : Fin n, outerProd (s' i).1 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by cases σ i <;> simp [add_comm]
    ext j k; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    have hjk := congr_fun (congr_fun hsum_eq j) k
    simp only [Matrix.add_apply, Matrix.sum_apply] at hjk
    have hmul := congrArg (fun x : ℝ ↦ 40⁻¹ * ((n : ℝ)⁻¹ * x)) hjk
    simp only [mul_add] at hmul; linarith
  have hm_swap : mVec ωStar (swapSign σ (s, s')).1 - mVec ωStar (swapSign σ (s, s')).2 =
      bVec ωStar σ s - bVec ωStar σ s' := by
    dsimp only [mVec, bVec, swapSign, boolSign]
    rw [← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by cases σ i <;> simp [sub_eq_add_neg, add_comm]
  dsimp only [H_star]; rw [hM_inv_swap, hm_swap]
  obtain ⟨_, heq_w⟩ := quad_sub_posDef_le (posDef_M_sum hn hμ₀ s s')
    (bVec ωStar σ s - bVec ωStar σ s')
  let w := (2⁻¹ : ℝ) • (M_sum μ₀ s s')⁻¹.toEuclideanLin (bVec ωStar σ s - bVec ωStar σ s')
  change ⟪bVec ωStar σ s - bVec ωStar σ s', w⟫_ℝ -
    ⟪w, (M_sum μ₀ s s').toEuclideanLin w⟫_ℝ = _ at heq_w
  rw [← heq_w]
  have hsplit_in : ⟪bVec ωStar σ s - bVec ωStar σ s', w⟫_ℝ ≤
      |⟪bVec ωStar σ s, w⟫_ℝ| + |⟪bVec ωStar σ s', w⟫_ℝ| := by
    rw [inner_sub_left]; exact (le_abs_self _).trans (abs_sub _ _)
  have hsplit_M : ⟪w, (M_sum μ₀ s s').toEuclideanLin w⟫_ℝ =
      ⟪w, (M_half μ₀ s).toEuclideanLin w⟫_ℝ + ⟪w, (M_half μ₀ s').toEuclideanLin w⟫_ℝ := by
    dsimp [M_sum]; rw [map_add, LinearMap.add_apply, inner_add_right]
  have hub_s : |⟪bVec ωStar σ s, w⟫_ℝ| - ⟪w, (M_half μ₀ s).toEuclideanLin w⟫_ℝ ≤
      Q_quad ωStar μ₀ σ s :=
    (quad_sub_posDef_le (posDef_M_half hn hμ₀ s) (bVec ωStar σ s)).1 w
  have hub_s' : |⟪bVec ωStar σ s', w⟫_ℝ| - ⟪w, (M_half μ₀ s').toEuclideanLin w⟫_ℝ ≤
      Q_quad ωStar μ₀ σ s' :=
    (quad_sub_posDef_le (posDef_M_half hn hμ₀ s') (bVec ωStar σ s')).1 w
  linarith

private lemma integrable_Q_quad {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hn : 0 < n) {r μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hr : IsCovariateBounded P r)
    (hY : HasSquareIntegrableResponse P) (ωStar : EuclideanSpace ℝ (Fin d))
    (σ : Fin n → Bool) :
    Integrable (Q_quad ωStar μ₀ σ) (Measure.pi fun _ : Fin n ↦ P) := by
  have hQ_meas : Measurable (Q_quad (n := n) ωStar μ₀ σ) := by
    unfold Q_quad
    refine (measurable_quadForm_inv ?_ fun j k ↦ ?_).const_mul _
    · exact Continuous.measurable (by unfold bVec boolSign; fun_prop)
    · refine Continuous.measurable ?_
      dsimp only [M_half]
      simp_rw [regSampleMoment_def, unnormRegGram_def, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sum_apply, outerProd_apply, sampleCovariates_apply]
      fun_prop
  have hnoise_int : Integrable (fun s : Sample d n ↦
      40 * (n : ℝ)⁻¹ * ∑ i : Fin n, (noiseFunc ωStar (s i)) ^ 2)
      (Measure.pi fun _ : Fin n ↦ P) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable
        (integrable_sq_sub_inner hr hY ωStar)).const_mul _
  exact hnoise_int.mono' hQ_meas.aestronglyMeasurable (Eventually.of_forall fun s ↦ by
    rw [Real.norm_of_nonneg (Q_quad_dom hn hμ₀ ωStar σ s).1]; exact (Q_quad_dom hn hμ₀ ωStar σ s).2)

private lemma integrable_H_star {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hn : 0 < n) {r μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hr : IsCovariateBounded P r)
    (hY : HasSquareIntegrableResponse P) (ωStar : EuclideanSpace ℝ (Fin d)) :
    Measurable (Function.uncurry (H_star (n := n) ωStar μ₀)) ∧
      (∀ s s', 0 ≤ H_star (n := n) ωStar μ₀ s s') ∧
      Integrable (Function.uncurry (H_star (n := n) ωStar μ₀))
        ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let Pn : Measure (Sample d n) := Measure.pi fun _ : Fin n ↦ P
  have hH_meas : Measurable (Function.uncurry (H_star (n := n) ωStar μ₀)) := by
    change Measurable fun p : Sample d n × Sample d n ↦ H_star ωStar μ₀ p.1 p.2
    unfold H_star
    refine (measurable_quadForm_inv ?_ fun j k ↦ ?_).const_mul _
    · exact Continuous.measurable (by unfold mVec bVec boolSign; fun_prop)
    · refine Continuous.measurable ?_
      dsimp only [M_sum, M_half]
      simp_rw [Matrix.add_apply, regSampleMoment_def, unnormRegGram_def, Matrix.smul_apply,
        Matrix.add_apply, Matrix.sum_apply, outerProd_apply, sampleCovariates_apply]
      fun_prop
  have hH_nn : ∀ s s' : Sample d n, 0 ≤ H_star ωStar μ₀ s s' := fun s s' ↦
    mul_nonneg (by positivity) (posSemidef_quad_nonneg (posDef_M_sum hn hμ₀ s s').posSemidef.inv _)
  have hQ_t := integrable_Q_quad (n := n) hn hμ₀ hr hY ωStar (fun _ ↦ true)
  refine ⟨hH_meas, hH_nn, ((hQ_t.comp_fst Pn).add (hQ_t.comp_snd Pn)).mono'
    hH_meas.aestronglyMeasurable (Eventually.of_forall fun ⟨s, s'⟩ ↦ ?_)⟩
  change ‖H_star ωStar μ₀ s s'‖ ≤ _; rw [Real.norm_of_nonneg (hH_nn s s')]
  simpa [swapSign] using H_star_swapSign_le hn hμ₀ ωStar (fun _ ↦ true) (s, s')

private lemma sum_Q_quad_eq {d n : ℕ} (hn : 0 < n) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (ωStar : EuclideanSpace ℝ (Fin d)) (s : Sample d n) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, Q_quad ωStar μ₀ σ s =
      40 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) μ₀ i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMinv : (M_half μ₀ s)⁻¹ =
      (40 * (n : ℝ)) • (unnormRegGram (sampleCovariates s) μ₀)⁻¹ := by
    have hdetG : IsUnit (unnormRegGram (sampleCovariates s) μ₀).det :=
      (isUnit_iff_isUnit_det _).mp (posDef_unnormRegGram (sampleCovariates s) hμ₀).isUnit
    refine Matrix.inv_eq_right_inv ?_; dsimp [M_half]
    rw [regSampleMoment_def, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv _ hdetG,
      show 40⁻¹ * (n : ℝ)⁻¹ * (40 * (n : ℝ)) = 1 by field_simp [hn_pos.ne'], one_smul]
  let G := (unnormRegGram (sampleCovariates s) μ₀)⁻¹
  let c : Fin n → ℝ := fun i ↦ 2 * (n : ℝ)⁻¹ * (⟪ωStar, (s i).1⟫_ℝ - (s i).2)
  have hQ_expand : ∀ σ : Fin n → Bool, Q_quad ωStar μ₀ σ s =
      10 * (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (boolSign (σ i) * boolSign (σ j)) *
          (c i * c j * ⟪(s i).1, G.toEuclideanLin (s j).1⟫_ℝ) := fun σ ↦ by
    dsimp only [Q_quad, bVec]
    rw [hMinv, map_smul, map_smul, LinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right,
      show (4⁻¹ : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (40 * (n : ℝ) * ⟪∑ i : Fin n,
        (boolSign (σ i) * 2 * (⟪ωStar, (s i).1⟫_ℝ - (s i).2)) • (s i).1,
        G.toEuclideanLin (∑ j : Fin n,
          (boolSign (σ j) * 2 * (⟪ωStar, (s j).1⟫_ℝ - (s j).2)) • (s j).1)⟫_ℝ))) =
        10 * (n : ℝ) * ⟪∑ i : Fin n, (boolSign (σ i) * c i) • (s i).1,
          G.toEuclideanLin (∑ j : Fin n, (boolSign (σ j) * c j) • (s j).1)⟫_ℝ by
        have hrew : (∑ x : Fin n,
            (boolSign (σ x) * 2 * (⟪ωStar, (s x).1⟫_ℝ - (s x).2)) • (s x).1) =
            ∑ x : Fin n, ((n : ℝ) * (boolSign (σ x) * c x)) • (s x).1 :=
          Finset.sum_congr rfl fun x _ ↦ by dsimp [c]; congr 1; field_simp [hn_pos.ne']
        have hpull : (∑ x : Fin n, ((n : ℝ) * (boolSign (σ x) * c x)) • (s x).1) =
            (n : ℝ) • ∑ x : Fin n, (boolSign (σ x) * c x) • (s x).1 := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun x _ ↦
            mul_smul (n : ℝ) (boolSign (σ x) * c x) (s x).1
        rw [hrew, hpull, map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp [hn_pos.ne']; ring]
    congr 1; rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hQ_expand, ← Finset.mul_sum]
  have hcomm : (∑ σ : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
      (boolSign (σ i) * boolSign (σ j)) *
        (c i * c j * ⟪(s i).1, G.toEuclideanLin (s j).1⟫_ℝ)) =
      ∑ i : Fin n, ∑ j : Fin n,
        (∑ σ : Fin n → Bool, boolSign (σ i) * boolSign (σ j)) *
          (c i * c j * ⟪(s i).1, G.toEuclideanLin (s j).1⟫_ℝ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [mul_left_comm ((2 : ℝ) ^ n)⁻¹, hcomm]
  simp_rw [sum_boolSign_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.mul_sum]
  rw [inv_mul_cancel_left₀ (pow_ne_zero n (two_ne_zero' ℝ)), Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [c, G]
  have hnf_sq : (⟪ωStar, (s i).1⟫_ℝ - (s i).2) * (⟪ωStar, (s i).1⟫_ℝ - (s i).2) =
      (noiseFunc ωStar (s i)) ^ 2 := by rw [noiseFunc_apply]; ring
  change 10 * (n : ℝ) * ((2 * (n : ℝ)⁻¹ * (⟪ωStar, (s i).1⟫_ℝ - (s i).2)) *
    (2 * (n : ℝ)⁻¹ * (⟪ωStar, (s i).1⟫_ℝ - (s i).2)) *
    empiricalLeverage (fun k ↦ (s k).1) μ₀ i) = _
  calc 10 * (n : ℝ) * ((2 * (n : ℝ)⁻¹ * (⟪ωStar, (s i).1⟫_ℝ - (s i).2)) *
        (2 * (n : ℝ)⁻¹ * (⟪ωStar, (s i).1⟫_ℝ - (s i).2)) *
        empiricalLeverage (fun k ↦ (s k).1) μ₀ i)
      = 40 * ((n : ℝ) * (n : ℝ)⁻¹) * ((n : ℝ)⁻¹ * (((⟪ωStar, (s i).1⟫_ℝ - (s i).2) *
          (⟪ωStar, (s i).1⟫_ℝ - (s i).2)) *
          empiricalLeverage (fun k ↦ (s k).1) μ₀ i)) := by ring
    _ = 40 * ((n : ℝ)⁻¹ * ((noiseFunc ωStar (s i)) ^ 2 *
          empiricalLeverage (fun k ↦ (s k).1) μ₀ i)) := by
          rw [mul_inv_cancel₀ hn_pos.ne', mul_one, hnf_sq]

private lemma integral_H_star_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hn : 0 < n) {r μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hr : IsCovariateBounded P r)
    (hY : HasSquareIntegrableResponse P) (ωStar : EuclideanSpace ℝ (Fin d)) :
    ∫ p, H_star ωStar μ₀ p.1 p.2
      ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) ≤
      80 * multiplierTerm (n := n) P μ₀ ωStar := by
  let Pn : Measure (Sample d n) := Measure.pi fun _ : Fin n ↦ P
  have hH_int := (integrable_H_star (n := n) hn hμ₀ hr hY ωStar).2.2
  have hQ_int : ∀ σ, Integrable (Q_quad ωStar μ₀ σ) Pn :=
    integrable_Q_quad hn hμ₀ hr hY ωStar
  have hfor_σ : ∀ σ : Fin n → Bool,
      ∫ p, Function.uncurry (H_star ωStar μ₀) p ∂(Pn.prod Pn) ≤
        2 * ∫ s, Q_quad ωStar μ₀ σ s ∂Pn := fun σ ↦ by
    have hmp := measurePreserving_swapSign P σ
    rw [← hmp.integral_comp' (Function.uncurry (H_star ωStar μ₀))]
    refine (integral_mono (hmp.integrable_comp_of_integrable hH_int)
      (((hQ_int σ).comp_fst Pn).add ((hQ_int σ).comp_snd Pn))
      (H_star_swapSign_le hn hμ₀ ωStar σ)).trans ?_
    simp only [Pi.add_apply]
    change ∫ p, Q_quad ωStar μ₀ σ p.1 + Q_quad ωStar μ₀ σ p.2 ∂(Pn.prod Pn) ≤ _
    rw [integral_add ((hQ_int σ).comp_fst Pn) ((hQ_int σ).comp_snd Pn),
      integral_prod _ ((hQ_int σ).comp_fst Pn), integral_prod _ ((hQ_int σ).comp_snd Pn)]
    simp only [integral_const, probReal_univ, one_smul]; linarith
  have havg_le : ∫ p, H_star ωStar μ₀ p.1 p.2 ∂(Pn.prod Pn) ≤
      2 * (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, ∫ s, Q_quad ωStar μ₀ σ s ∂Pn) := by
    have hsum_le : ∑ _σ : Fin n → Bool, ∫ p, H_star ωStar μ₀ p.1 p.2 ∂(Pn.prod Pn) ≤
        ∑ σ : Fin n → Bool, 2 * ∫ s, Q_quad ωStar μ₀ σ s ∂Pn :=
      Finset.sum_le_sum fun σ _ ↦ hfor_σ σ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← Finset.mul_sum] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ ((2 : ℝ) ^ n)⁻¹)
    rwa [inv_mul_cancel_left₀ (pow_ne_zero n (two_ne_zero' ℝ)), ← mul_left_comm 2] at hmul
  rw [← integral_finsetSum Finset.univ fun σ _ ↦ hQ_int σ, ← integral_const_mul] at havg_le
  simp_rw [sum_Q_quad_eq hn hμ₀ ωStar] at havg_le
  have hint_rhs : (∫ s, 40 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) μ₀ i) ∂Pn) =
      40 * multiplierTerm (n := n) P μ₀ ωStar := by
    rw [integral_const_mul, ← multiplierTerm_def]
  linarith

/-- **Expected localized multiplier fixed-point bound**: for all `0 < n`, `0 < b`, `0 < r`,
`0 < lam`, and optimal `ωStar`, under `IsCovariateBounded P r` and `HasSquareIntegrableResponse P`,
`∫ s, (multFixedPoint s)^2 ∂P^n` is bounded by `∫ (quadFixedPoint s)^2 + 3200 * multiplierTerm`
plus `8 * lam * r^2 * b^2 / n`. -/
theorem integral_multFixedPoint_sq_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hn : 0 < n) {b r lam : ℝ} (hb : 0 < b) (hr_pos : 0 < r) (hlam : 0 < lam)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P) :
    ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (multFixedPoint P ωStar b s) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (quadFixedPoint P ωStar b s) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P)) +
        3200 * multiplierTerm (n := n) P (lam * r ^ 2) ωStar +
        8 * (lam * r ^ 2 * b ^ 2 / (n : ℝ)) := by
  let Pn : Measure (Sample d n) := Measure.pi fun _ : Fin n ↦ P
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hX := hr.memLp_fst 2
  let μ₀ : ℝ := lam * r ^ 2
  have hμ₀ : 0 < μ₀ := by positivity
  obtain ⟨hH_meas, hH_nn, hH_int⟩ := integrable_H_star (n := n) hn hμ₀ hr hY ωStar
  have hQ_t := integrable_Q_quad (n := n) hn hμ₀ hr hY ωStar (fun _ ↦ true)
  have hmVec_inner : ∀ s : Sample d n, ∀ v, ⟪mVec ωStar s, v⟫_ℝ =
      empMultiplierProcess (sampleCovariates s) (sampleResponses s) ωStar v := fun s v ↦ by
    dsimp only [mVec, bVec, boolSign]
    simp only [↓reduceIte, one_mul, real_inner_smul_left, sum_inner, empMultiplierProcess_def,
      sampleCovariates_apply, sampleResponses_apply]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (s i).1 v]
  have hm_avg : ∀ v, Integrable (fun s' ↦ ⟪mVec ωStar s', v⟫_ℝ) Pn ∧
      (∫ s', ⟪mVec ωStar s', v⟫_ℝ ∂Pn) = popMultiplierProcess P ωStar v := fun v ↦ by
    have hg_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        2 * (⟪ωStar, z.1⟫_ℝ - z.2) * ⟪v, z.1⟫_ℝ) P := by
      rw [show (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * (⟪ωStar, z.1⟫_ℝ - z.2) * ⟪v, z.1⟫_ℝ) =
          fun z ↦ (-2 : ℝ) * ((z.2 - ⟪ωStar, z.1⟫_ℝ) * ⟪v, z.1⟫_ℝ) by ext z; ring]
      exact ((hY.sub (memLp_inner_fst hX ωStar)).integrable_mul
        (memLp_inner_fst hX v)).const_mul (-2)
    simpa only [hmVec_inner _ v, empMultiplierProcess_def, sampleCovariates_apply,
      sampleResponses_apply, popMultiplierProcess_def] using
      integral_empAvg_eq hn (by fun_prop) hg_int
  have hq_avg : ∀ v, Integrable (fun s' ↦ empQuadraticProcess (sampleCovariates s') v) Pn ∧
      (∫ s', empQuadraticProcess (sampleCovariates s') v ∂Pn) = popQuadraticProcess P v := fun v ↦
    integral_empAvg_eq hn (by fun_prop) (memLp_inner_fst hX v).integrable_sq
  have hpt_bound : ∀ s : Sample d n, (multFixedPoint P ωStar b s) ^ 2 ≤
      (quadFixedPoint P ωStar b s) ^ 2 + 40 * (∫ s', H_star ωStar μ₀ s s' ∂Pn) +
        8 * (μ₀ * b ^ 2 / (n : ℝ)) := fun s ↦ by
    have hH_s_nn : 0 ≤ ∫ s', H_star ωStar μ₀ s s' ∂Pn := integral_nonneg fun s' ↦ hH_nn s s'
    rcases eq_or_lt_of_le (multFixedPoint_nonneg hX hY hOpt.1 s) with hm0 | hm_pos
    · rw [← hm0, zero_pow two_ne_zero]; positivity
    · have hfor_t : ∀ t, 0 < t → t < multFixedPoint P ωStar b s →
          t ^ 2 ≤ (quadFixedPoint P ωStar b s) ^ 2 + 40 * (∫ s', H_star ωStar μ₀ s s' ∂Pn) +
            8 * (μ₀ * b ^ 2 / (n : ℝ)) := fun t ht_pos ht_lt ↦ by
        by_cases hqt : t ≤ quadFixedPoint P ωStar b s
        · linarith [pow_le_pow_left₀ ht_pos.le hqt 2,
            (show 0 ≤ 8 * (μ₀ * b ^ 2 / (n : ℝ)) by positivity)]
        · push Not at hqt
          have hQ_loc := (locQuadSup_le_of_quadFixedPoint_lt hX hOpt.1 hqt).2
          have hM_gt : t ^ 2 / 10 < locMultSup P ωStar b s t := by
            by_contra hle; push Not at hle; linarith [multFixedPoint_le_of_locMultSup_le ht_pos hle]
          have hM_ub : locMultSup P ωStar b s t ≤
              (∫ s', H_star ωStar μ₀ s s' ∂Pn) + (5⁻¹ : ℝ) * (μ₀ * b ^ 2 / (n : ℝ)) +
                (3 / 40 : ℝ) * t ^ 2 := by
            rw [locMultSup_def]
            refine csSup_le ⟨_, ⟨ωStar, omegaStar_mem_locBall P hOpt.1 ht_pos.le, rfl⟩⟩ ?_
            rintro _ ⟨ω, hω_loc, rfl⟩; dsimp only
            obtain ⟨hω_B, hω_pop⟩ := (mem_locBall_iff_sq ht_pos.le).mp hω_loc
            let v := ω - ωStar
            have h1 : ‖v‖ ≤ 2 * b := (norm_sub_le _ _).trans
              (by linarith [mem_ballConstraint_iff.mp hω_B, mem_ballConstraint_iff.mp hOpt.1])
            have hv_norm : ‖v‖ ^ 2 ≤ 4 * b ^ 2 :=
              (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
            rw [locQuadSup_def] at hQ_loc
            have hQ_dev := (le_csSup (bddAbove_locQuadSup_image hX ωStar b s t)
              ⟨ω, hω_loc, rfl⟩).trans hQ_loc
            have hemp_q : empQuadraticProcess (sampleCovariates s) v ≤ 2 * t ^ 2 := by
              linarith [abs_le.mp hQ_dev]
            have hpt_m : ∀ s', ⟪v, (M_sum μ₀ s s').toEuclideanLin v⟫_ℝ =
                (40⁻¹ : ℝ) * ((2 * (μ₀ / (n : ℝ)) * ‖v‖ ^ 2 +
                  empQuadraticProcess (sampleCovariates s) v) +
                  empQuadraticProcess (sampleCovariates s') v) := fun s' ↦ by
              dsimp [M_sum, M_half]
              rw [map_add, LinearMap.add_apply, inner_add_right, map_smul, map_smul,
                LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_right,
                real_inner_smul_right, inner_toEuclideanLin_regSampleMoment,
                inner_toEuclideanLin_regSampleMoment]; ring
            have hghost_quad : ∫ s', ⟪v, (M_sum μ₀ s s').toEuclideanLin v⟫_ℝ ∂Pn ≤
                (5⁻¹ : ℝ) * (μ₀ * b ^ 2 / (n : ℝ)) + (3 / 40 : ℝ) * t ^ 2 := by
              simp_rw [hpt_m]
              rw [integral_const_mul, integral_add (integrable_const _) (hq_avg v).1,
                integral_const, probReal_univ, one_smul, (hq_avg v).2]
              have hμv : (μ₀ / (n : ℝ)) * ‖v‖ ^ 2 ≤ 4 * (μ₀ * b ^ 2 / (n : ℝ)) :=
                (mul_le_mul_of_nonneg_left hv_norm (by positivity)).trans_eq (by ring)
              linarith
            have hsub_ghost : ⟪mVec ωStar s, v⟫_ℝ - ∫ s', ⟪mVec ωStar s', v⟫_ℝ ∂Pn =
                ∫ s', ⟪mVec ωStar s - mVec ωStar s', v⟫_ℝ ∂Pn := by
              simp_rw [inner_sub_left]
              rw [integral_sub (integrable_const _) (hm_avg v).1, integral_const, probReal_univ,
                one_smul]
            rw [← hmVec_inner s v, ← (hm_avg v).2, hsub_ghost]
            have hint_diff : Integrable (fun s' ↦ |⟪mVec ωStar s - mVec ωStar s', v⟫_ℝ|) Pn := by
              have hsub_i : Integrable (fun s' ↦ ⟪mVec ωStar s - mVec ωStar s', v⟫_ℝ) Pn := by
                simp_rw [inner_sub_left]; exact (integrable_const _).sub (hm_avg v).1
              exact hsub_i.abs
            have hint_Msum : Integrable (fun s' ↦ ⟪v, (M_sum μ₀ s s').toEuclideanLin v⟫_ℝ) Pn := by
              simp_rw [hpt_m]; exact ((integrable_const _).add (hq_avg v).1).const_mul _
            have hslice_int : Integrable (fun s' ↦ H_star ωStar μ₀ s s') Pn :=
              ((integrable_const _).add hQ_t).mono'
                (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                (Eventually.of_forall fun s' ↦ by
                  rw [Real.norm_of_nonneg (hH_nn s s')]
                  simpa [swapSign] using H_star_swapSign_le hn hμ₀ ωStar (fun _ ↦ true) (s, s'))
            have hH_slice_le : ∫ s', (|⟪mVec ωStar s - mVec ωStar s', v⟫_ℝ| -
                ⟪v, (M_sum μ₀ s s').toEuclideanLin v⟫_ℝ) ∂Pn ≤
                ∫ s', H_star ωStar μ₀ s s' ∂Pn :=
              integral_mono_ae (hint_diff.sub hint_Msum) hslice_int (Eventually.of_forall fun s' ↦
                (quad_sub_posDef_le (posDef_M_sum hn hμ₀ s s') (mVec ωStar s - mVec ωStar s')).1 v)
            rw [integral_sub hint_diff hint_Msum] at hH_slice_le
            linarith [abs_integral_le_integral_abs
              (f := fun s' ↦ ⟪mVec ωStar s - mVec ωStar s', v⟫_ℝ) (μ := Pn)]
          linarith [sq_nonneg (quadFixedPoint P ωStar b s)]
      have hseq_lim : Tendsto (fun k : ℕ ↦ ((1 - ((k : ℝ) + 2)⁻¹) *
          multFixedPoint P ωStar b s) ^ 2) atTop (𝓝 ((multFixedPoint P ωStar b s) ^ 2)) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (((tendsto_const_nhds (x := (1 : ℝ)).sub hinv).mul_const
          (multFixedPoint P ωStar b s)).pow 2)
      refine le_of_tendsto_of_tendsto' hseq_lim tendsto_const_nhds fun k ↦ hfor_t _ ?_ ?_
      · have h1 : ((k : ℝ) + 2)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact mul_pos (by linarith) hm_pos
      · have hpos_inv : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
        nlinarith
  have hH_slice_int : Integrable (fun s ↦ ∫ s', H_star ωStar μ₀ s s' ∂Pn) Pn :=
    hH_int.integral_prod_left
  have hint_q : Integrable (fun s : Sample d n ↦ (quadFixedPoint P ωStar b s) ^ 2) Pn :=
    integrable_quadFixedPoint_sq (n := n) hOpt.1 hr
  have hint_12 : Integrable (fun s : Sample d n ↦
      (quadFixedPoint P ωStar b s) ^ 2 + 40 * ∫ s', H_star ωStar μ₀ s s' ∂Pn) Pn :=
    hint_q.add (hH_slice_int.const_mul 40)
  have hint_123 : Integrable (fun s : Sample d n ↦
      ((quadFixedPoint P ωStar b s) ^ 2 + 40 * ∫ s', H_star ωStar μ₀ s s' ∂Pn) +
        8 * (μ₀ * b ^ 2 / (n : ℝ))) Pn :=
    hint_12.add (integrable_const _)
  have hm1 := integral_mono_ae (integrable_multFixedPoint_sq hOpt.1 hr hY) hint_123
    (Eventually.of_forall hpt_bound)
  rw [integral_add hint_12 (integrable_const _),
    integral_add hint_q (hH_slice_int.const_mul 40), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hm1
  have hprod_eq : (∫ a, ∫ s', H_star ωStar μ₀ a s' ∂Pn ∂Pn) =
      ∫ p, H_star ωStar μ₀ p.1 p.2 ∂(Pn.prod Pn) :=
    (integral_prod (Function.uncurry (H_star ωStar μ₀)) hH_int).symm
  have hH_tot := integral_H_star_le (n := n) hn hμ₀ hr hY ωStar
  dsimp only [Pn, μ₀] at hm1 hprod_eq hH_tot; linarith

/-! ### 2. Constrained Least Squares Main Upper Bounds and Corollaries -/

/-- **Explicit-constant repaired constrained ERM upper bound on an arbitrary i.i.d. sample**: for
any probability space `(Ω, μ)`, probability measure `P` on `ℝ^d × ℝ` (`0 < n`, `0 < d`, `0 < b`,
`0 < r`, `0 < lam`) with `IsCovariateBounded P r`, `HasSquareIntegrableResponse P`, optimal
predictor `ωStar` (`IsOptimalPredictor P b ωStar`), i.i.d. sample `(X, Y)` (`IsIIDSample μ P X Y`),
and any estimator `ωHat : Ω → EuclideanSpace ℝ (Fin d)` that is `μ`-almost surely a constrained ERM
over `ballConstraint d b`, the expected excess risk is bounded with `log(2 * min n d)`. -/
theorem IsIIDSample.thm_main_repaired_explicit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    (hIID : IsIIDSample μ P X Y)
    (hn : 0 < n) (hd : 0 < d) {b r lam : ℝ} (hb : 0 < b) (hr_pos : 0 < r) (hlam : 0 < lam)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    {ωHat : Ω → EuclideanSpace ℝ (Fin d)}
    (hERM : ∀ᵐ ω₀ ∂μ, IsConstrainedERM (fun i ↦ X i ω₀) (fun i ↦ Y i ω₀) b (ωHat ω₀)) :
    (∫ ω₀, risk P (ωHat ω₀) ∂μ) - risk P ωStar ≤
      9600 * multiplierTerm (n := n) P (lam * r ^ 2) ωStar +
        42000000 * (r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ)) +
        24 * (lam * r ^ 2 * b ^ 2 / (n : ℝ)) := by
  let Pn : Measure (Sample d n) := Measure.pi fun _ : Fin n ↦ P
  have hX := hr.memLp_fst 2
  have hint_m := integrable_multFixedPoint_sq (n := n) hOpt.1 hr hY
  have hint_q := integrable_quadFixedPoint_sq (n := n) hOpt.1 hr
  let U : Sample d n → ℝ := fun s ↦
    3 * (multFixedPoint P ωStar b s) ^ 2 + 3 * (quadFixedPoint P ωStar b s) ^ 2
  have hU_meas : Measurable U :=
    (((measurable_multFixedPoint hX hY hOpt.1).pow_const 2).const_mul 3).add
      (((measurable_quadFixedPoint hX hOpt.1).pow_const 2).const_mul 3)
  have hU_int_Pn : Integrable U Pn := (hint_m.const_mul 3).add (hint_q.const_mul 3)
  have hlaw := hIID.hasLaw_bundleSample
  have hU_int_μ : Integrable (fun ω₀ ↦ U (bundleSample X Y ω₀)) μ := by
    have hmap : Integrable U (μ.map (bundleSample X Y)) := hlaw.map_eq.symm ▸ hU_int_Pn
    exact (integrable_map_measure hU_meas.aestronglyMeasurable hlaw.aemeasurable).mp hmap
  have hU_eq_μ : (∫ ω₀, U (bundleSample X Y ω₀) ∂μ) = ∫ s, U s ∂Pn :=
    hlaw.integral_comp hU_meas.aestronglyMeasurable
  have hU_nn : 0 ≤ ∫ ω₀, U (bundleSample X Y ω₀) ∂μ :=
    integral_nonneg fun _ ↦ by dsimp [U]; positivity
  have hle := expected_risk_sub_le_of_ae_bound hU_int_μ hU_nn (hERM.mono fun ω₀ hω₀ ↦
    risk_sub_le_three_add_fixedPoint_sq hOpt hX hY (s := bundleSample X Y ω₀) hω₀)
  have hU_split : ∫ s, U s ∂Pn =
      3 * (∫ s, (multFixedPoint P ωStar b s) ^ 2 ∂Pn) +
        3 * ∫ s, (quadFixedPoint P ωStar b s) ^ 2 ∂Pn := by
    dsimp [U]
    rw [integral_add (hint_m.const_mul 3) (hint_q.const_mul 3),
      integral_const_mul, integral_const_mul]
  linarith [integral_multFixedPoint_sq_le hn hb hr_pos hlam hOpt hr hY,
    integral_quadFixedPoint_sq_le hn hd hb hr_pos hOpt.1 hr]

/-- **Explicit-constant repaired constrained ERM upper bound** on the product sample space
`Measure.pi (fun _ : Fin n ↦ P)`, valid for all `n, d ≥ 1` with `log(2 * min n d)`. -/
theorem thm_main_repaired_explicit {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hn : 0 < n) (hd : 0 < d) {b r lam : ℝ} (hb : 0 < b) (hr_pos : 0 < r) (hlam : 0 < lam)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    {ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)}
    (hERM : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ P),
      IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) :
    (∫ s, risk P (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      9600 * multiplierTerm (n := n) P (lam * r ^ 2) ωStar +
        42000000 * (r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ)) +
        24 * (lam * r ^ 2 * b ^ 2 / (n : ℝ)) :=
  (isIIDSample_pi P).thm_main_repaired_explicit hn hd hb hr_pos hlam hOpt hr hY hERM

/-- **Universal-constant repaired constrained ERM upper bound** valid for all `n, d ≥ 1` with
`log(2 * min n d)`. -/
theorem thm_main_repaired :
    ∃ c > (0 : ℝ), ∀ {d n : ℕ}
      {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P],
      0 < n → 0 < d → ∀ {b r lam : ℝ}, 0 < b → 0 < r → 0 < lam →
      ∀ {ωStar : EuclideanSpace ℝ (Fin d)}, IsOptimalPredictor P b ωStar →
      IsCovariateBounded P r → HasSquareIntegrableResponse P →
      ∀ {ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)},
      (∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ P),
        IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) →
      (∫ s, risk P (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
        c * (multiplierTerm (n := n) P (lam * r ^ 2) ωStar +
          r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ) +
          lam * r ^ 2 * b ^ 2 / (n : ℝ)) := by
  refine ⟨42000000, by norm_num, fun {d n P _} hn hd {b r lam} hb hr_pos hlam
    {ωStar} hOpt hr hY {ωHat} hERM ↦ ?_⟩
  have hmain := thm_main_repaired_explicit hn hd hb hr_pos hlam hOpt hr hY hERM
  have hm_nn := multiplierTerm_nonneg (n := n) P (by positivity : 0 ≤ lam * r ^ 2) ωStar
  have hmin1 : (1 : ℝ) ≤ (min n d : ℝ) := by exact_mod_cast le_min hn hd
  have hlog_nn : 0 ≤ Real.log (2 * (min n d : ℝ)) := Real.log_nonneg (by linarith)
  have hq_nn : 0 ≤ r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ) := by positivity
  have hr_nn : 0 ≤ lam * r ^ 2 * b ^ 2 / (n : ℝ) := by positivity
  linarith

/-- **Universal-constant repaired constrained ERM upper bound** on an arbitrary i.i.d. sample
`(X, Y)` (`IsIIDSample μ P X Y`), valid for all `n, d ≥ 1` with `log(2 * min n d)`. -/
theorem IsIIDSample.thm_main_repaired {Ω : Type*} [MeasurableSpace Ω] :
    ∃ c > (0 : ℝ), ∀ {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ}
      {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
      {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ},
      IsIIDSample μ P X Y → 0 < n → 0 < d →
      ∀ {b r lam : ℝ}, 0 < b → 0 < r → 0 < lam →
      ∀ {ωStar : EuclideanSpace ℝ (Fin d)}, IsOptimalPredictor P b ωStar →
      IsCovariateBounded P r → HasSquareIntegrableResponse P →
      ∀ {ωHat : Ω → EuclideanSpace ℝ (Fin d)},
      (∀ᵐ ω₀ ∂μ, IsConstrainedERM (fun i ↦ X i ω₀) (fun i ↦ Y i ω₀) b (ωHat ω₀)) →
      (∫ ω₀, risk P (ωHat ω₀) ∂μ) - risk P ωStar ≤
        c * (multiplierTerm (n := n) P (lam * r ^ 2) ωStar +
          r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ) +
          lam * r ^ 2 * b ^ 2 / (n : ℝ)) := by
  refine ⟨42000000, by norm_num, fun {μ _ d n P _ X Y} hIID hn hd {b r lam} hb hr_pos hlam
    {ωStar} hOpt hr hY {ωHat} hERM ↦ ?_⟩
  have hmain := hIID.thm_main_repaired_explicit hn hd hb hr_pos hlam hOpt hr hY hERM
  have hm_nn := multiplierTerm_nonneg (n := n) P (by positivity : 0 ≤ lam * r ^ 2) ωStar
  have hmin1 : (1 : ℝ) ≤ (min n d : ℝ) := by exact_mod_cast le_min hn hd
  have hlog_nn : 0 ≤ Real.log (2 * (min n d : ℝ)) := Real.log_nonneg (by linarith)
  have hq_nn : 0 ≤ r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ) := by positivity
  have hr_nn : 0 ≤ lam * r ^ 2 * b ^ 2 / (n : ℝ) := by positivity
  linarith

/-- **Literal `log(min n d)` constrained ERM upper bound** whenever `2 ≤ min n d`. -/
theorem IsIIDSample.thm_main_of_two_le_min {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    (hIID : IsIIDSample μ P X Y) (hmin : 2 ≤ min n d)
    {b r lam : ℝ} (hb : 0 < b) (hr_pos : 0 < r) (hlam : 0 < lam)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    {ωHat : Ω → EuclideanSpace ℝ (Fin d)}
    (hERM : ∀ᵐ ω₀ ∂μ, IsConstrainedERM (fun i ↦ X i ω₀) (fun i ↦ Y i ω₀) b (ωHat ω₀)) :
    (∫ ω₀, risk P (ωHat ω₀) ∂μ) - risk P ωStar ≤
      9600 * multiplierTerm (n := n) P (lam * r ^ 2) ωStar +
        84000000 * (r ^ 2 * b ^ 2 * Real.log (min n d : ℝ) / (n : ℝ)) +
        24 * (lam * r ^ 2 * b ^ 2 / (n : ℝ)) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (hmin.trans (min_le_left n d))
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hmin.trans (min_le_right n d))
  have hm2 : (2 : ℝ) ≤ (min n d : ℝ) := by exact_mod_cast hmin
  have hlog2 : Real.log (2 * (min n d : ℝ)) ≤ 2 * Real.log (min n d : ℝ) := by
    have hle := Real.log_le_log (by positivity)
      (by nlinarith : 2 * (min n d : ℝ) ≤ (min n d : ℝ) ^ 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at hle
  have hmul : r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ) ≤
      2 * (r ^ 2 * b ^ 2 * Real.log (min n d : ℝ) / (n : ℝ)) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ r ^ 2 * b ^ 2))
      (Nat.cast_nonneg n)).trans_eq (by ring)
  linarith [hIID.thm_main_repaired_explicit hn hd hb hr_pos hlam hOpt hr hY hERM]

/-- **Literal `log(min n d)` constrained ERM upper bound** on `Measure.pi (fun _ : Fin n ↦ P)`
whenever `2 ≤ min n d`. -/
theorem thm_main_of_two_le_min {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hmin : 2 ≤ min n d) {b r lam : ℝ} (hb : 0 < b) (hr_pos : 0 < r) (hlam : 0 < lam)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    {ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)}
    (hERM : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ P),
      IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) :
    (∫ s, risk P (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      9600 * multiplierTerm (n := n) P (lam * r ^ 2) ωStar +
        84000000 * (r ^ 2 * b ^ 2 * Real.log (min n d : ℝ) / (n : ℝ)) +
        24 * (lam * r ^ 2 * b ^ 2 / (n : ℝ)) :=
  (isIIDSample_pi P).thm_main_of_two_le_min hmin hb hr_pos hlam hOpt hr hY hERM

/-- **Dimension-free `1 / √n` slow-rate bound** for constrained least squares under
`IsBoundedRegressionLaw P r m`, balancing `lam` at scale `((m + r * b) / (r * b)) * √n`. -/
theorem thm_main_slowRate {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hn : 0 < n) (hd : 0 < d) {b r m : ℝ} (hb : 0 < b) (hr_pos : 0 < r)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hLaw : IsBoundedRegressionLaw P r m)
    {ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)}
    (hERM : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ P),
      IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) :
    (∫ s, risk P (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      9624 * (r * b * (m + r * b) / Real.sqrt n) +
        42000000 * (r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ)) := by
  have hm_nn : 0 ≤ m := hLaw.2.1
  have hY := hLaw.2.hasSquareIntegrableResponse
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hmrb_pos : 0 < m + r * b := by positivity
  let lam : ℝ := ((m + r * b) / (r * b)) * Real.sqrt n
  have hlam : 0 < lam := by positivity
  have hrisk_le : risk P ωStar ≤ (m + r * b) ^ 2 := by
    have hae : ∀ᵐ z ∂P, (z.2 - ⟪ωStar, z.1⟫_ℝ) ^ 2 ≤ (m + r * b) ^ 2 := by
      filter_upwards [hLaw.1.2, hLaw.2.2] with z hz_x hz_y
      have hcs := (abs_real_inner_le_norm ωStar z.1).trans
        (mul_le_mul (mem_ballConstraint_iff.mp hOpt.1) hz_x (norm_nonneg _) hb.le)
      have habs : |z.2 - ⟪ωStar, z.1⟫_ℝ| ≤ m + r * b :=
        (abs_sub _ _).trans (by linarith)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    refine (integral_mono_ae (integrable_sq_sub_inner hLaw.1 hY ωStar)
      (integrable_const _) hae).trans ?_
    simp
  have hmult_le : multiplierTerm (n := n) P (lam * r ^ 2) ωStar ≤
      r * b * (m + r * b) / Real.sqrt n := by
    refine (multiplierTerm_le_sq_div_mul_risk hn hLaw.1 hY (by positivity) ωStar).trans ?_
    refine (mul_le_mul_of_nonneg_left hrisk_le (by positivity)).trans_eq ?_
    dsimp [lam]; field_simp [hr_pos.ne', hb.ne', hmrb_pos.ne', hsqrt_pos.ne']
  have hreg_eq : lam * r ^ 2 * b ^ 2 / (n : ℝ) = r * b * (m + r * b) / Real.sqrt n := by
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    dsimp [lam]; field_simp [hr_pos.ne', hb.ne', hsqrt_pos.ne']; rw [hsq]
  linarith [thm_main_repaired_explicit hn hd hb hr_pos hlam hOpt hLaw.1 hY hERM]

/-- **Fast-rate `d / n` bound** under almost-surely bounded noise `(noiseFunc ωStar z)^2 ≤ C_noise`,
eliminating the `lam` remainder by sending `lam → 0⁺`. -/
theorem thm_main_fastRate_of_noise_sq_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hn : 0 < n) (hd : 0 < d) {b r C_noise : ℝ} (hb : 0 < b) (hr_pos : 0 < r)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    (hC : ∀ᵐ z ∂P, (noiseFunc ωStar z) ^ 2 ≤ C_noise)
    {ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)}
    (hERM : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ P),
      IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) :
    (∫ s, risk P (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      9600 * (C_noise * (d / (n : ℝ))) +
        42000000 * (r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ)) := by
  let base : ℝ := 9600 * (C_noise * (d / (n : ℝ))) +
    42000000 * (r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ))
  have hseq : ∀ k : ℕ, (∫ s, risk P (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      base + 24 * (((k : ℝ) + 1)⁻¹ * r ^ 2 * b ^ 2 / (n : ℝ)) := fun k ↦ by
    have hk : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hm := multiplierTerm_le_mul_dim_div hn (hr.memLp_fst 2) hY
      (lam := ((k : ℝ) + 1)⁻¹ * r ^ 2) (by positivity) hC
    have hmain := thm_main_repaired_explicit hn hd hb hr_pos hk hOpt hr hY hERM
    dsimp [base]; linarith
  have hlim : Tendsto (fun k : ℕ ↦ base + 24 * (((k : ℝ) + 1)⁻¹ * r ^ 2 * b ^ 2 / (n : ℝ)))
      atTop (𝓝 base) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [base] using tendsto_const_nhds (x := base).add
      (((hinv.mul_const (r ^ 2)).mul_const (b ^ 2)).div_const (n : ℝ) |>.const_mul 24)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hseq

/-! ### 3. Boundary Counterexamples at `min n d = 1` -/

/-- **Boundary counterexample at `min n d = 1`**: for every `n, d ≥ 1` with `min n d = 1`, every
`b, r > 0`, and every candidate constant `c > 0`, there exist a bounded noiseless probability law
`P` (`IsBoundedRegressionLaw P r (r * b)`), an optimal predictor `ωStar` (`‖ωStar‖ = b`,
`risk P ωStar = 0`), the Borel-measurable minimum-norm constrained ERM `ermSel`, and `lam > 0` for
which the unadjusted `log(min n d)` bound fails strictly. -/
theorem exists_counterexample_thm_main_at_min_eq_one {d n : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hmin : min n d = 1) {b r : ℝ} (hb : 0 < b) (hr_pos : 0 < r)
    (c : ℝ) (hc : 0 < c) :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (_ : IsProbabilityMeasure P)
      (ωStar : EuclideanSpace ℝ (Fin d))
      (ermSel : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d))
      (lam : ℝ),
      0 < lam ∧ Measurable ermSel ∧
      IsOptimalPredictor P b ωStar ∧ IsBoundedRegressionLaw P r (r * b) ∧
      HasSquareIntegrableResponse P ∧
      (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ermSel s)) ∧
      c * (multiplierTerm (n := n) P (lam * r ^ 2) ωStar +
          r ^ 2 * b ^ 2 * Real.log (min n d : ℝ) / (n : ℝ) +
          lam * r ^ 2 * b ^ 2 / (n : ℝ)) <
        (∫ s, risk P (ermSel s) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let ωStar : EuclideanSpace ℝ (Fin d) := b • e₀
  have hStar : ωStar ∈ ballConstraint d b := by
    rw [mem_ballConstraint_iff, norm_smul, Real.norm_of_nonneg hb.le, he₀_norm, mul_one]
  let z₁ : EuclideanSpace ℝ (Fin d) × ℝ := (r • e₀, r * b)
  let z₀ : EuclideanSpace ℝ (Fin d) × ℝ := (0, 0)
  let P : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac z₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac z₀
  let _ : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hae_supp : ∀ᵐ z ∂P, z = z₁ ∨ z = z₀ := by
    rw [ae_iff]
    have hm : MeasurableSet ({z₁, z₀} : Set (EuclideanSpace ℝ (Fin d) × ℝ))ᶜ :=
      (Set.Finite.isClosed (by simp)).measurableSet.compl
    have heq : {z : EuclideanSpace ℝ (Fin d) × ℝ | ¬(z = z₁ ∨ z = z₀)} = ({z₁, z₀} : Set _)ᶜ := by
      ext z; simp [not_or]
    rw [heq]; simp [P, Measure.dirac_apply' _ hm]
  have hr : IsCovariateBounded P r := ⟨hr_pos.le, hae_supp.mono fun z hz ↦ by
    rcases hz with rfl | rfl
    · simp [z₁, norm_smul, Real.norm_of_nonneg hr_pos.le, he₀_norm]
    · simp [z₀, hr_pos.le]⟩
  have hm : IsResponseBounded P (r * b) := ⟨by positivity, hae_supp.mono fun z hz ↦ by
    rcases hz with rfl | rfl
    · simp [z₁, abs_of_pos (mul_pos hr_pos hb)]
    · simp [z₀, (mul_pos hr_pos hb).le]⟩
  have hY : HasSquareIntegrableResponse P := hm.hasSquareIntegrableResponse
  have hnoise_zero : ∀ᵐ z ∂P, (noiseFunc ωStar z) ^ 2 ≤ 0 := hae_supp.mono fun z hz ↦ by
    rcases hz with rfl | rfl
    · have hin : ⟪ωStar, r • e₀⟫_ℝ = r * b := by
        simp [ωStar, e₀, real_inner_smul_left, real_inner_smul_right, mul_comm]
      simp [noiseFunc_apply, z₁, hin]
    · simp [noiseFunc_apply, z₀]
  have hrisk_star : risk P ωStar = 0 := le_antisymm
    ((integral_mono_ae (integrable_sq_sub_inner hr hY ωStar) (integrable_const 0)
      hnoise_zero).trans_eq (by simp)) (risk_nonneg P ωStar)
  have hOpt : IsOptimalPredictor P b ωStar :=
    ⟨hStar, fun ω _ ↦ hrisk_star.symm ▸ risk_nonneg P ω⟩
  obtain ⟨ermSel, herm_meas, herm_is, herm_norm⟩ :=
    exists_measurable_isConstrainedERM (d := d) (n := n) hb.le
  let Pn : Measure (Sample d n) := Measure.pi fun _ : Fin n ↦ P
  let s₀ : Sample d n := fun _ ↦ z₀
  have h0_erm : IsConstrainedERM (sampleCovariates s₀) (sampleResponses s₀) b 0 :=
    ⟨by simp [mem_ballConstraint_iff, hb.le],
      fun ω _ ↦ by simp [empiricalSumSqLoss_def, s₀, z₀]⟩
  have herm_s₀ : ermSel s₀ = 0 :=
    norm_le_zero_iff.mp ((herm_norm s₀ 0 h0_erm).trans_eq norm_zero)
  have hrisk0_ge : 2⁻¹ * (r ^ 2 * b ^ 2) ≤ risk P 0 := by
    have hP_z₁ : (2⁻¹ : ℝ≥0∞) ≤ P {z₁} := by
      simp only [P, add_apply, smul_apply, smul_eq_mul]
      exact le_self_add.trans' (by simp)
    have hreal_z₁ : (2⁻¹ : ℝ) ≤ P.real {z₁} := by
      rw [measureReal_def]
      simpa using ENNReal.toReal_mono (measure_ne_top P {z₁}) hP_z₁
    have hset := setIntegral_le_integral (integrable_sq_sub_inner hr hY 0)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (s := {z₁})
    have hsing : (∫ z in {z₁}, (z.2 - ⟪(0 : EuclideanSpace ℝ (Fin d)), z.1⟫_ℝ) ^ 2 ∂P) =
        P.real {z₁} * (r ^ 2 * b ^ 2) := by
      have heq : EqOn (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (z.2 - ⟪(0 : EuclideanSpace ℝ (Fin d)), z.1⟫_ℝ) ^ 2)
          (fun _ ↦ r ^ 2 * b ^ 2) {z₁} := fun z hz ↦ by
        rw [mem_singleton_iff.mp hz]; dsimp [z₁]; rw [inner_zero_left]; ring
      rw [setIntegral_congr_fun (measurableSet_singleton z₁) heq, setIntegral_const, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hreal_z₁ (by positivity)).trans (hsing ▸ hset)
  have hPn_s₀ : (2⁻¹ : ℝ) ^ n ≤ Pn.real {s₀} := by
    have hP_z₀ : (2⁻¹ : ℝ≥0∞) ≤ P {z₀} := by
      simp only [P, add_apply, smul_apply, smul_eq_mul]
      exact le_add_self.trans' (by simp)
    have hpi_eq : ({s₀} : Set (Sample d n)) = univ.pi fun _ : Fin n ↦ {z₀} := by
      ext s; simp [s₀, funext_iff]
    have hPn_ge : ((2⁻¹ : ℝ≥0∞) ^ n) ≤ Pn {s₀} := by
      rw [hpi_eq, Measure.pi_pi, Finset.prod_const, Finset.card_fin]
      exact pow_le_pow_left' hP_z₀ n
    rw [measureReal_def]
    simpa [ENNReal.toReal_pow] using ENNReal.toReal_mono (measure_ne_top Pn {s₀}) hPn_ge
  have hint_erm := integrable_risk_comp_of_aemeasurable (μ := Pn) (hr.memLp_fst 2) hY
    herm_meas.aemeasurable (Eventually.of_forall fun s ↦ (herm_is s).1)
  have hexcess_ge : (2⁻¹ : ℝ) ^ (n + 1) * (r ^ 2 * b ^ 2) ≤
      (∫ s, risk P (ermSel s) ∂Pn) - risk P ωStar := by
    rw [hrisk_star, sub_zero]
    have hset := setIntegral_le_integral hint_erm (Eventually.of_forall fun s ↦ risk_nonneg P _)
      (s := {s₀})
    have hsing : (∫ s in {s₀}, risk P (ermSel s) ∂Pn) = Pn.real {s₀} * risk P 0 := by
      have heq : EqOn (fun s ↦ risk P (ermSel s)) (fun _ ↦ risk P 0) {s₀} := fun s hs ↦ by
        rw [mem_singleton_iff.mp hs]; dsimp only; rw [herm_s₀]
      rw [setIntegral_congr_fun (measurableSet_singleton s₀) heq, setIntegral_const, smul_eq_mul]
    have hprod := mul_le_mul hPn_s₀ hrisk0_ge (by positivity) (by positivity)
    exact (by ring_nf : (2⁻¹ : ℝ) ^ (n + 1) * (r ^ 2 * b ^ 2) =
      (2⁻¹ : ℝ) ^ n * (2⁻¹ * (r ^ 2 * b ^ 2))).trans_le (hprod.trans (hsing ▸ hset))
  let lam : ℝ := (2⁻¹ : ℝ) ^ (n + 2) / c
  have hlam : 0 < lam := by positivity
  have hmult0 : multiplierTerm (n := n) P (lam * r ^ 2) ωStar = 0 :=
    le_antisymm ((multiplierTerm_le_mul_dim_div hn (hr.memLp_fst 2) hY (by positivity)
      hnoise_zero).trans_eq (by ring)) (multiplierTerm_nonneg P (by positivity) ωStar)
  have hlog0 : Real.log (min n d : ℝ) = 0 := by
    rw [← Nat.cast_min, hmin, Nat.cast_one, Real.log_one]
  refine ⟨P, inferInstance, ωStar, ermSel, lam, hlam, herm_meas, hOpt, ⟨hr, hm⟩, hY, herm_is, ?_⟩
  rw [hmult0, hlog0, zero_add, mul_zero, zero_div, zero_add]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrhs_le : c * (lam * r ^ 2 * b ^ 2 / (n : ℝ)) ≤ (2⁻¹ : ℝ) ^ (n + 2) * (r ^ 2 * b ^ 2) := by
    have h1 : c * (lam * r ^ 2 * b ^ 2 / (n : ℝ)) =
        ((2⁻¹ : ℝ) ^ (n + 2) * (r ^ 2 * b ^ 2)) / (n : ℝ) := by dsimp [lam]; field_simp [hc.ne']
    rw [h1]
    exact div_le_self (by positivity) hn1
  have hpow_lt : (2⁻¹ : ℝ) ^ (n + 2) * (r ^ 2 * b ^ 2) <
      (2⁻¹ : ℝ) ^ (n + 1) * (r ^ 2 * b ^ 2) := by
    have : (2⁻¹ : ℝ) ^ (n + 2) < (2⁻¹ : ℝ) ^ (n + 1) := by
      rw [pow_succ (2⁻¹ : ℝ) (n + 1)]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (n + 1)]
    exact mul_lt_mul_of_pos_right this (by positivity)
  exact (hrhs_le.trans_lt hpow_lt).trans_le hexcess_ge

/-- Negation of the unadjusted `log(min n d)` universal-constant bound whenever `min n d = 1`. -/
theorem not_thm_main_at_min_eq_one {d n : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hmin : min n d = 1) {b r : ℝ} (hb : 0 < b) (hr_pos : 0 < r) :
    ¬ ∃ c > (0 : ℝ), ∀ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
      (lam : ℝ), 0 < lam → ∀ (ωStar : EuclideanSpace ℝ (Fin d)),
      IsOptimalPredictor P b ωStar → IsCovariateBounded P r → HasSquareIntegrableResponse P →
      ∀ (ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
      Measurable ωHat →
      (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) →
      (∫ s, risk P (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
        c * (multiplierTerm (n := n) P (lam * r ^ 2) ωStar +
          r ^ 2 * b ^ 2 * Real.log (min n d : ℝ) / (n : ℝ) +
          lam * r ^ 2 * b ^ 2 / (n : ℝ)) := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨P, hP, ωStar, ermSel, lam, hlam, hmeas, hOpt, hLaw, hY, herm, hlt⟩ :=
    exists_counterexample_thm_main_at_min_eq_one hn hd hmin hb hr_pos c hc
  linarith [@hall P hP lam hlam ωStar hOpt hLaw.1 hY ermSel hmeas herm]

/-- Special case `d = 1`: for every `n ≥ 1` and `b, r > 0`, the unadjusted `log(min n 1)` bound
fails for every candidate constant `c > 0`. -/
theorem not_thm_main_dim_one {n : ℕ} (hn : 0 < n) {b r : ℝ} (hb : 0 < b) (hr_pos : 0 < r) :
    ¬ ∃ c > (0 : ℝ), ∀ (P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ)) [IsProbabilityMeasure P]
      (lam : ℝ), 0 < lam → ∀ (ωStar : EuclideanSpace ℝ (Fin 1)),
      IsOptimalPredictor P b ωStar → IsCovariateBounded P r → HasSquareIntegrableResponse P →
      ∀ (ωHat : (Fin n → EuclideanSpace ℝ (Fin 1) × ℝ) → EuclideanSpace ℝ (Fin 1)),
      Measurable ωHat →
      (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) →
      (∫ s, risk P (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
        c * (multiplierTerm (n := n) P (lam * r ^ 2) ωStar +
          r ^ 2 * b ^ 2 * Real.log (min (n : ℝ) 1) / (n : ℝ) +
          lam * r ^ 2 * b ^ 2 / (n : ℝ)) := by
  simpa using not_thm_main_at_min_eq_one hn Nat.one_pos (Nat.min_eq_right hn) hb hr_pos

end Papers.arxiv_2009_09304
