module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami and Sai Sandeep,
   "$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors",
   lipics-icalp-2020-62, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.lipics_icalp_2020_62.Borell
public import Papers.lipics_icalp_2020_62.Fourier
public import Papers.lipics_icalp_2020_62.VecBonami
import CslibFrontier.Foundations.Analysis.Calculus.LipschitzSmoothing
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.SmoothTests
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Vector-Valued Invariance Principle, Quadratic Clipping Smoothing, and Correlated Gaussian Moments

This module develops the three analytical pillars needed for Theorem 7:
1. A vector-valued `C³` Lindeberg invariance principle (`vecPolyEval_invariance_C3`) for
   low-degree, low-influence multilinear polynomials over product spaces satisfying `HasVecMoments`.
2. A uniform `C³` smoothing `smoothDist01Sq` of the squared clipping distance `dist01(t)²` via two
   symmetric moving averages, satisfying `|smoothDist01Sq h t - dist01 t ^ 2| ≤ 2 h²` and
   `|iteratedDeriv 3 (smoothDist01Sq h) t| ≤ 2 / h`.
3. The correlated Gaussian Fourier inner-product identity
   `integral_correlatedGaussianPiVec_vecPolyEval`.

## Main definitions

* `Papers.lipics_icalp_2020_62.clip01` and `Papers.lipics_icalp_2020_62.dist01`:
  clamping to `[0, 1]` and distance to `[0, 1]`.
* `Papers.lipics_icalp_2020_62.smoothDist01Sq`: symmetric two-fold moving average smoothing of
  `dist01²`.
* `Papers.lipics_icalp_2020_62.flatToVecEquiv`: measurable currying equivalence between
  `ι × A₀ → ℝ` and `ι → A₀ → ℝ`.

## Main results

* `Papers.lipics_icalp_2020_62.vecPolyEval_invariance_C3`: vector-valued `C³` invariance.
* `Papers.lipics_icalp_2020_62.contDiff_smoothDist01Sq`,
  `Papers.lipics_icalp_2020_62.abs_iteratedDeriv_three_smoothDist01Sq_le`,
  `Papers.lipics_icalp_2020_62.abs_smoothDist01Sq_sub_le`: uniform `C³` smoothing bounds.
* `Papers.lipics_icalp_2020_62.integral_correlatedGaussianPiVec_vecPolyEval`: correlated Gaussian
  inner product of vector-valued multilinear polynomials.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_62

/-! ### Part 1: One-coordinate `C³` replacement and vector-valued Lindeberg invariance -/

/-- One-coordinate `C³` replacement step for vector-valued random variables with matching first
and second moments and fourth-moment bound `R`. -/
theorem abs_integral_vec_sub_le_C3 {A₀ : Type*} [Fintype A₀] [DecidableEq A₀] {R : ℝ} (hR : 0 ≤ R)
    {μ ν : Measure (A₀ → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasVecMoments A₀ R μ) (hν : HasVecMoments A₀ R ν)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {C : ℝ} (hC : ∀ y, |iteratedDeriv 3 ψ y| ≤ C)
    (u : ℝ) (b : A₀ → ℝ) :
    |∫ z, ψ (u + ∑ a : A₀, z a * b a) ∂μ - ∫ z, ψ (u + ∑ a : A₀, z a * b a) ∂ν| ≤
      (C / 3) * √R * √(∑ a : A₀, b a ^ 2) ^ 3 := by
  let L : (A₀ → ℝ) → ℝ := fun z => ∑ a : A₀, z a * b a
  have hLcont : Continuous L := by
    change Continuous fun z : A₀ → ℝ => ∑ a : A₀, z a * b a
    fun_prop
  have hLmeas : Measurable L := hLcont.measurable
  have hprob_μ : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hLmeas.aemeasurable).mpr inferInstance
  have hprob_ν : IsProbabilityMeasure (ν.map L) :=
    (Measure.isProbabilityMeasure_map_iff hLmeas.aemeasurable).mpr inferInstance
  have hLp4 {m : Measure (A₀ → ℝ)} [IsProbabilityMeasure m] (hm : HasVecMoments A₀ R m) :
      MemLp id (4 : ℝ≥0∞) (m.map L) := by
    rw [memLp_map_measure_iff continuous_id.aestronglyMeasurable hLmeas.aemeasurable]
    change MemLp (fun z : A₀ → ℝ => ∑ a : A₀, z a * b a) 4 m
    exact memLp_finsetSum _ fun a _ => (hm.memLp_four a).mul_const (b a)
  have hLp3 {m : Measure (A₀ → ℝ)} [IsProbabilityMeasure m] (hm : HasVecMoments A₀ R m) :
      MemLp id ((2 + 1 : ℕ) : ℝ≥0∞) (m.map L) :=
    (hLp4 hm).mono_exponent (by norm_num)
  have hmom0 {m : Measure (A₀ → ℝ)} [IsProbabilityMeasure m] :
      ∫ s, s ^ 0 ∂(m.map L) = 1 := by
    have : IsProbabilityMeasure (m.map L) :=
      (Measure.isProbabilityMeasure_map_iff hLmeas.aemeasurable).mpr inferInstance
    simp
  have hmom1 {m : Measure (A₀ → ℝ)} [IsProbabilityMeasure m] (hm : HasVecMoments A₀ R m) :
      ∫ s, s ^ 1 ∂(m.map L) = 0 := by
    rw [integral_map hLmeas.aemeasurable (continuous_pow 1).aestronglyMeasurable]
    simp only [pow_one, L]
    have hint (a : A₀) : Integrable (fun z : A₀ → ℝ => z a * b a) m :=
      ((hm.memLp_four a).integrable (by norm_num)).mul_const (b a)
    rw [integral_finsetSum _ fun a _ => hint a]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_mul_const, hm.integral_coord a, zero_mul]
  have hmom2 {m : Measure (A₀ → ℝ)} [IsProbabilityMeasure m] (hm : HasVecMoments A₀ R m) :
      ∫ s, s ^ 2 ∂(m.map L) = ∑ a : A₀, b a ^ 2 := by
    rw [integral_map hLmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable]
    simpa [L] using integral_add_dot_sq hm 0 b
  have hmom : ∀ j ≤ 2, ∫ s, s ^ j ∂(μ.map L) = ∫ s, s ^ j ∂(ν.map L) := by
    intro j hj
    interval_cases j
    · rw [hmom0, hmom0]
    · rw [hmom1 hμ, hmom1 hν]
    · rw [hmom2 hμ, hmom2 hν]
  have h3 {m : Measure (A₀ → ℝ)} [IsProbabilityMeasure m] (hm : HasVecMoments A₀ R m) :
      ∫ s, |s| ^ 3 ∂(m.map L) ≤ √R * √(∑ a : A₀, b a ^ 2) ^ 3 := by
    have : IsProbabilityMeasure (m.map L) :=
      (Measure.isProbabilityMeasure_map_iff hLmeas.aemeasurable).mpr inferInstance
    have hcs := sq_integral_abs_pow_three_le (μ := m.map L) (hLp4 hm)
    have h4 : ∫ s, s ^ 4 ∂(m.map L) ≤ R * (∑ a : A₀, b a ^ 2) ^ 2 := by
      rw [integral_map hLmeas.aemeasurable (continuous_pow 4).aestronglyMeasurable]
      exact hm.integral_dot_pow_four_le b
    have hS : 0 ≤ ∑ a : A₀, b a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn1 : 0 ≤ ∫ s, |s| ^ 3 ∂(m.map L) := integral_nonneg fun _ => by positivity
    have hnn2 : 0 ≤ √R * √(∑ a : A₀, b a ^ 2) ^ 3 := by positivity
    refine (pow_le_pow_iff_left₀ hnn1 hnn2 two_ne_zero).1 ?_
    calc (∫ s, |s| ^ 3 ∂(m.map L)) ^ 2
        ≤ (∫ s, s ^ 2 ∂(m.map L)) * ∫ s, s ^ 4 ∂(m.map L) := hcs
      _ = (∑ a : A₀, b a ^ 2) * ∫ s, s ^ 4 ∂(m.map L) := by rw [hmom2 hm]
      _ ≤ (∑ a : A₀, b a ^ 2) * (R * (∑ a : A₀, b a ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h4 hS
      _ = R * (∑ a : A₀, b a ^ 2) ^ 3 := by ring
      _ = (√R) ^ 2 * ((√(∑ a : A₀, b a ^ 2)) ^ 2) ^ 3 := by rw [Real.sq_sqrt hR, Real.sq_sqrt hS]
      _ = (√R * √(∑ a : A₀, b a ^ 2) ^ 3) ^ 2 := by ring
  have hstep := abs_integral_sub_integral_le_of_moments (μ := μ.map L) (ν := ν.map L) (n := 2)
    (hLp3 hμ) (hLp3 hν) hmom (hψ.of_le (by norm_num)) hC u 1
  have hmap_ψ {m : Measure (A₀ → ℝ)} :
      ∫ s, ψ (u + s * 1) ∂(m.map L) = ∫ z, ψ (u + ∑ a : A₀, z a * b a) ∂m := by
    have hcont_ψ : Continuous fun s : ℝ => ψ (u + s * 1) :=
      hψ.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))
    rw [integral_map hLmeas.aemeasurable hcont_ψ.aestronglyMeasurable]
    congr 1 with z : 1
    simp [L]
  rw [hmap_ψ, hmap_ψ] at hstep
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hfact : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num
  simp only [abs_one, one_pow, mul_one, hfact] at hstep
  calc |∫ z, ψ (u + ∑ a : A₀, z a * b a) ∂μ - ∫ z, ψ (u + ∑ a : A₀, z a * b a) ∂ν|
      ≤ C / 6 * (∫ s, |s| ^ 3 ∂(μ.map L) + ∫ s, |s| ^ 3 ∂(ν.map L)) := hstep
    _ ≤ C / 6 * (√R * √(∑ a : A₀, b a ^ 2) ^ 3 + √R * √(∑ a : A₀, b a ^ 2) ^ 3) := by
        gcongr
        · exact h3 hμ
        · exact h3 hν
    _ = (C / 3) * √R * √(∑ a : A₀, b a ^ 2) ^ 3 := by ring

/-- Moment bound for `E[(∑_a (D_{t,a} P(Z))²)^(3/2)]` in terms of `vecInfluence c t`. -/
private theorem integral_sqrt_sum_deriv_sq_cube_le {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] {R : ℝ}
    (μ : ι → Measure ({a : A // a ≠ 0} → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, HasVecMoments {a : A // a ≠ 0} R (μ i))
    {k : ℕ} {c : (ι → A) → ℝ} (hc : ∀ x, k < tupleDeg x → c x = 0) (t : ι) :
    Integrable (fun Z => √(∑ a : {a : A // a ≠ 0}, vecPolyEval (vecDerivCoeff c t a) Z ^ 2) ^ 3)
        (Measure.pi μ) ∧
      ∫ Z, √(∑ a : {a : A // a ≠ 0}, vecPolyEval (vecDerivCoeff c t a) Z ^ 2) ^ 3
          ∂Measure.pi μ ≤
        (√(max 16 (3 * R))) ^ k * √(vecInfluence c t) ^ 3 := by
  set P := Measure.pi μ
  set C := max 16 (3 * R)
  have hC16 : 16 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := by linarith
  have h4 : ∀ i a, MemLp (fun z : {a : A // a ≠ 0} → ℝ => z a) 4 (μ i) :=
    fun i a => (hμ i).memLp_four a
  set D : {a : A // a ≠ 0} → (ι → ({a : A // a ≠ 0} → ℝ)) → ℝ :=
    fun a => vecPolyEval (vecDerivCoeff c t a)
  set S : (ι → ({a : A // a ≠ 0} → ℝ)) → ℝ := fun Z => ∑ a, D a Z ^ 2
  have hS_nn (Z : ι → ({a : A // a ≠ 0} → ℝ)) : 0 ≤ S Z :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_cont : Continuous S := by
    have haux : ∀ s : Finset {a : A // a ≠ 0},
        Continuous fun Z : ι → ({a : A // a ≠ 0} → ℝ) => ∑ a ∈ s, D a Z ^ 2 := by
      intro s
      refine Finset.induction_on s (by simp only [Finset.sum_empty]; exact continuous_const)
        fun a s ha ih => ?_
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_vecPolyEval _).pow 2).add ih
    exact haux Finset.univ
  have hD4 (a : {a : A // a ≠ 0}) : Integrable (fun Z => D a Z ^ 4) P :=
    integrable_vecPolyEval_pow μ h4 (vecDerivCoeff c t a) (j := 4) le_rfl
  have hD2 (a : {a : A // a ≠ 0}) : Integrable (fun Z => D a Z ^ 2) P :=
    integrable_vecPolyEval_pow μ h4 (vecDerivCoeff c t a) (j := 2) (by norm_num)
  have hS1 : Integrable S P := integrable_finsetSum _ fun a _ => hD2 a
  have hprod2 (a b : {a : A // a ≠ 0}) : Integrable (fun Z => D a Z ^ 2 * D b Z ^ 2) P := by
    refine ((hD4 a).add (hD4 b)).mono'
      (((continuous_vecPolyEval _).pow 2).mul
        ((continuous_vecPolyEval _).pow 2)).aestronglyMeasurable
      (ae_of_all _ fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp only [Pi.add_apply]
    have hsq : 0 ≤ (D a Z ^ 2 - D b Z ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  have hS2_eq : (fun Z => S Z ^ 2) = fun Z => ∑ a, ∑ b, D a Z ^ 2 * D b Z ^ 2 := by
    funext Z
    dsimp only [S]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  have hS2 : Integrable (fun Z => S Z ^ 2) P := by
    rw [hS2_eq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hprod2 a b
  have hS32 : Integrable (fun Z => √(S Z) ^ 3) P := by
    refine ((integrable_const (1 : ℝ)).add hS2).mono'
      ((hS_cont.sqrt).pow 3).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [Pi.add_apply]
    have h0 := hS_nn Z
    by_cases h1 : S Z ≤ 1
    · have hrt : √(S Z) ≤ 1 := Real.sqrt_le_one.mpr h1
      have hcube : √(S Z) ^ 3 ≤ 1 := by
        calc √(S Z) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 3
          _ = 1 := one_pow 3
      linarith [sq_nonneg (S Z)]
    · push Not at h1
      have hrt : 1 ≤ √(S Z) := Real.one_le_sqrt.mpr h1.le
      have hcube : √(S Z) ^ 3 ≤ S Z ^ 2 := by
        have hsq : √(S Z) ^ 2 = S Z := Real.sq_sqrt h0
        have : √(S Z) ^ 3 ≤ √(S Z) ^ 4 := by
          have : √(S Z) ^ 4 = √(S Z) ^ 3 * √(S Z) := by ring
          rw [this]
          exact le_mul_of_one_le_right (by positivity) hrt
        have h4eq : √(S Z) ^ 4 = S Z ^ 2 := by
          calc √(S Z) ^ 4 = (√(S Z) ^ 2) ^ 2 := by ring
            _ = S Z ^ 2 := by rw [hsq]
        linarith
      linarith
  refine ⟨hS32, ?_⟩
  cases k with
  | zero =>
    have hzero : ∀ Z, √(S Z) ^ 3 = 0 := fun Z => by
      have hSZ : S Z = 0 := Finset.sum_eq_zero fun a _ => by
        have hda : vecDerivCoeff c t a = 0 := funext fun x =>
          vecDerivCoeff_eq_zero_of_deg_zero hc t a x
        have hDa : D a Z = 0 := by
          change vecPolyEval (vecDerivCoeff c t a) Z = 0
          rw [hda, vecPolyEval_eq_sum]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        rw [hDa]; ring
      rw [hSZ, Real.sqrt_zero, zero_pow (by norm_num)]
    change ∫ Z, √(S Z) ^ 3 ∂P ≤ _
    simp_rw [hzero]
    rw [integral_zero]
    positivity
  | succ k =>
    have hES : ∫ Z, S Z ∂P = vecInfluence c t := by
      rw [integral_finsetSum _ fun a _ => hD2 a]
      have heach (a : {a : A // a ≠ 0}) :
          ∫ Z, D a Z ^ 2 ∂P = ∑ x : ι → A, vecDerivCoeff c t a x ^ 2 :=
        integral_vecPolyEval_sq μ hμ (vecDerivCoeff c t a)
      simp_rw [heach]
      exact sum_vecDerivCoeff_sq c t
    have hpair (a b : {a : A // a ≠ 0}) :
        ∫ Z, D a Z ^ 2 * D b Z ^ 2 ∂P ≤
          C ^ k * (∑ x : ι → A, vecDerivCoeff c t a x ^ 2) *
            (∑ x : ι → A, vecDerivCoeff c t b x ^ 2) := by
      have hcs := sq_integral_mul_le (P := P) (f := fun Z => D a Z ^ 2)
        (g := fun Z => D b Z ^ 2)
        (by simpa only [← pow_mul] using hD4 a)
        (by simpa only [← pow_mul] using hD4 b) (hprod2 a b)
      simp only [← pow_mul] at hcs
      have hDa := integral_vecPolyEval_pow_four_le μ hμ (k := k)
        (vecDerivCoeff_eq_zero_of_deg_lt hc t a)
      have hDb := integral_vecPolyEval_pow_four_le μ hμ (k := k)
        (vecDerivCoeff_eq_zero_of_deg_lt hc t b)
      have hnn1 : 0 ≤ ∫ Z, D a Z ^ 2 * D b Z ^ 2 ∂P :=
        integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hnn2 : 0 ≤ C ^ k * (∑ x : ι → A, vecDerivCoeff c t a x ^ 2) *
          (∑ x : ι → A, vecDerivCoeff c t b x ^ 2) :=
        mul_nonneg (mul_nonneg (pow_nonneg hC0 k) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      refine (pow_le_pow_iff_left₀ hnn1 hnn2 two_ne_zero).1 ?_
      calc (∫ Z, D a Z ^ 2 * D b Z ^ 2 ∂P) ^ 2
          ≤ (∫ Z, D a Z ^ 4 ∂P) * ∫ Z, D b Z ^ 4 ∂P := hcs
        _ ≤ (C ^ k * (∑ x, vecDerivCoeff c t a x ^ 2) ^ 2) *
              (C ^ k * (∑ x, vecDerivCoeff c t b x ^ 2) ^ 2) :=
            mul_le_mul hDa hDb (integral_nonneg fun _ => by positivity) (by positivity)
        _ = (C ^ k * (∑ x, vecDerivCoeff c t a x ^ 2) *
              (∑ x, vecDerivCoeff c t b x ^ 2)) ^ 2 := by ring
    have hES2 : ∫ Z, S Z ^ 2 ∂P ≤ C ^ k * vecInfluence c t ^ 2 := by
      rw [hS2_eq, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hprod2 a b]
      calc ∑ a : {a : A // a ≠ 0}, ∫ Z, (∑ b, D a Z ^ 2 * D b Z ^ 2) ∂P
          = ∑ a : {a : A // a ≠ 0}, ∑ b : {a : A // a ≠ 0}, ∫ Z, D a Z ^ 2 * D b Z ^ 2 ∂P :=
            Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hprod2 a b
        _ ≤ ∑ a : {a : A // a ≠ 0}, ∑ b : {a : A // a ≠ 0},
              C ^ k * (∑ x : ι → A, vecDerivCoeff c t a x ^ 2) *
                (∑ x : ι → A, vecDerivCoeff c t b x ^ 2) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b
        _ = C ^ k * vecInfluence c t ^ 2 := by
            rw [← sum_vecDerivCoeff_sq c t]
            symm
            have h1 : C ^ k * (∑ a : {a : A // a ≠ 0}, ∑ x : ι → A, vecDerivCoeff c t a x ^ 2) =
                ∑ a : {a : A // a ≠ 0}, C ^ k * ∑ x : ι → A, vecDerivCoeff c t a x ^ 2 :=
              Finset.mul_sum _ _ _
            rw [sq, ← mul_assoc, h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    have hmul_eq : (fun Z => √(S Z) * S Z) = fun Z => √(S Z) ^ 3 := by
      funext Z
      have hsq : √(S Z) ^ 2 = S Z := Real.sq_sqrt (hS_nn Z)
      calc √(S Z) * S Z = √(S Z) * √(S Z) ^ 2 := by rw [hsq]
        _ = √(S Z) ^ 3 := by ring
    have hcs3 := sq_integral_mul_le (P := P) (f := fun Z => √(S Z)) (g := S)
      (hS1.congr (ae_of_all _ fun Z => (Real.sq_sqrt (hS_nn Z)).symm))
      hS2 (by rwa [hmul_eq])
    rw [hmul_eq] at hcs3
    have hsq_int : ∫ Z, √(S Z) ^ 2 ∂P = vecInfluence c t := by
      rw [← hES]
      exact integral_congr_ae (ae_of_all _ fun Z => Real.sq_sqrt (hS_nn Z))
    rw [hsq_int] at hcs3
    have hinf_nn : 0 ≤ vecInfluence c t := vecInfluence_nonneg c t
    have hC1 : 1 ≤ √C := Real.one_le_sqrt.mpr (by linarith)
    have hnn1 : 0 ≤ ∫ Z, √(S Z) ^ 3 ∂P := integral_nonneg fun _ => by positivity
    have hnn2 : 0 ≤ (√C) ^ k * √(vecInfluence c t) ^ 3 := by positivity
    have hstep : ∫ Z, √(S Z) ^ 3 ∂P ≤ (√C) ^ k * √(vecInfluence c t) ^ 3 := by
      refine (pow_le_pow_iff_left₀ hnn1 hnn2 two_ne_zero).1 ?_
      calc (∫ Z, √(S Z) ^ 3 ∂P) ^ 2
          ≤ vecInfluence c t * ∫ Z, S Z ^ 2 ∂P := hcs3
        _ ≤ vecInfluence c t * (C ^ k * vecInfluence c t ^ 2) :=
            mul_le_mul_of_nonneg_left hES2 hinf_nn
        _ = C ^ k * vecInfluence c t ^ 3 := by ring
        _ = ((√C) ^ 2) ^ k * ((√(vecInfluence c t)) ^ 2) ^ 3 := by
            rw [Real.sq_sqrt hC0, Real.sq_sqrt hinf_nn]
        _ = ((√C) ^ k * √(vecInfluence c t) ^ 3) ^ 2 := by ring
    calc ∫ Z, √(S Z) ^ 3 ∂P ≤ (√C) ^ k * √(vecInfluence c t) ^ 3 := hstep
      _ ≤ (√C) ^ (k + 1) * √(vecInfluence c t) ^ 3 := by
          gcongr
          exact Nat.le_succ k

/-- **Vector-Valued `C³` Lindeberg Invariance Principle**: if `μ, ν` are product measures whose
coordinates satisfy `HasVecMoments R`, `P` is a degree-`k` vector-valued multilinear polynomial
with `∑ x, c x ^ 2 ≤ 1` and `∀ i, vecInfluence c i ≤ τ`, and `ψ` is `C³` with `|ψ'''| ≤ C`, then
`|E_μ[ψ(P)] - E_ν[ψ(P)]| ≤ (C / 3) * √R * (√(max 16 (3 * R))) ^ k * k * √τ`. -/
theorem vecPolyEval_invariance_C3 {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] {R : ℝ} (hR : 0 ≤ R)
    (μ ν : ι → Measure ({a : A // a ≠ 0} → ℝ))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ : ∀ i, HasVecMoments {a : A // a ≠ 0} R (μ i))
    (hν : ∀ i, HasVecMoments {a : A // a ≠ 0} R (ν i))
    {k : ℕ} {c : (ι → A) → ℝ} (hc : ∀ x, k < tupleDeg x → c x = 0)
    (hnorm : ∑ x : ι → A, c x ^ 2 ≤ 1) {τ : ℝ}
    (hinf : ∀ i, vecInfluence c i ≤ τ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {C : ℝ} (hC : ∀ y, |iteratedDeriv 3 ψ y| ≤ C) :
    |∫ Z, ψ (vecPolyEval c Z) ∂Measure.pi μ - ∫ Z, ψ (vecPolyEval c Z) ∂Measure.pi ν| ≤
      (C / 3) * √R * (√(max 16 (3 * R))) ^ k * (k : ℝ) * √τ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hmem_piece (s : Finset ι) :
      ∀ i, HasVecMoments {a : A // a ≠ 0} R (s.piecewise ν μ i) := by
    intro i
    by_cases hi : i ∈ s
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]; exact hν i
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]; exact hμ i
  have hint_piece (s : Finset ι) :
      Integrable (fun Z => ψ (vecPolyEval c Z)) (Measure.pi (s.piecewise ν μ)) := by
    have : ∀ i, IsProbabilityMeasure (s.piecewise ν μ i) := isProbabilityMeasure_piecewise μ ν s
    have h4 : ∀ i a, MemLp (fun z : {a : A // a ≠ 0} → ℝ => z a) 4 (s.piecewise ν μ i) :=
      fun i a => (hmem_piece s i).memLp_four a
    have hLp3 : MemLp (vecPolyEval c) ((2 + 1 : ℕ) : ℝ≥0∞) (Measure.pi (s.piecewise ν μ)) :=
      (memLp_vecPolyEval (s.piecewise ν μ) h4 c).mono_exponent (by norm_num)
    exact integrable_comp_of_memLp (n := 2) (hψ.of_le (by norm_num)) hC hLp3
  let δ : ι → ℝ := fun t =>
    (C / 3) * √R * (√(max 16 (3 * R))) ^ k * √(vecInfluence c t) ^ 3
  have hstep (s : Finset ι) (t : ι) (ht : t ∉ s) :
      |∫ Z, ψ (vecPolyEval c Z) ∂Measure.pi ((insert t s).piecewise ν μ) -
        ∫ Z, ψ (vecPolyEval c Z) ∂Measure.pi (s.piecewise ν μ)| ≤ δ t := by
    have : ∀ i, IsProbabilityMeasure (s.piecewise ν μ i) := isProbabilityMeasure_piecewise μ ν s
    rw [integral_pi_piecewise_insert_sub μ ν ht hint_piece]
    let S : (ι → ({a : A // a ≠ 0} → ℝ)) → ℝ := fun Z =>
      ∑ a : {a : A // a ≠ 0}, vecPolyEval (vecDerivCoeff c t a) Z ^ 2
    have hpt (Z : ι → ({a : A // a ≠ 0} → ℝ)) :
        |∫ z, ψ (vecPolyEval c (Function.update Z t z)) ∂ν t -
          ∫ z, ψ (vecPolyEval c (Function.update Z t z)) ∂μ t| ≤
          (C / 3) * √R * √(S Z) ^ 3 := by
      simp_rw [vecPolyEval_update c t Z]
      exact abs_integral_vec_sub_le_C3 hR (hν t) (hμ t) hψ hC
        (vecPolyEval (vecExpectCoeff c t) Z) (fun a => vecPolyEval (vecDerivCoeff c t a) Z)
    have hbound := integral_sqrt_sum_deriv_sq_cube_le (s.piecewise ν μ) (hmem_piece s) hc t
    have hint_diff : Integrable (fun Z =>
        (∫ z, ψ (vecPolyEval c (Function.update Z t z)) ∂ν t) -
        (∫ z, ψ (vecPolyEval c (Function.update Z t z)) ∂μ t))
        (Measure.pi (s.piecewise ν μ)) := by
      have hupd : Function.update (s.piecewise ν μ) t (ν t) = (insert t s).piecewise ν μ := by
        funext i
        by_cases hi : i = t
        · subst hi; simp
        · rw [Function.update_of_ne hi]
          by_cases his : i ∈ s
          · simp [Finset.mem_insert_of_mem his, his]
          · simp [hi, his]
      have h1 : Integrable (fun Z => ∫ z, ψ (vecPolyEval c (Function.update Z t z)) ∂ν t)
          (Measure.pi (s.piecewise ν μ)) := by
        refine integrable_integral_update_measure (F := fun Z => ψ (vecPolyEval c Z))
          (s.piecewise ν μ) t (ν t) ?_
        rw [hupd]; exact hint_piece (insert t s)
      have h2 : Integrable (fun Z => ∫ z, ψ (vecPolyEval c (Function.update Z t z)) ∂μ t)
          (Measure.pi (s.piecewise ν μ)) := by
        have hupd' : Function.update (s.piecewise ν μ) t (μ t) = s.piecewise ν μ := by
          funext i
          by_cases hi : i = t
          · subst hi; simp [ht]
          · rw [Function.update_of_ne hi]
        refine integrable_integral_update_measure (F := fun Z => ψ (vecPolyEval c Z))
          (s.piecewise ν μ) t (μ t) ?_
        rw [hupd']; exact hint_piece s
      exact h1.sub h2
    calc |∫ Z, ((∫ z, ψ (vecPolyEval c (Function.update Z t z)) ∂ν t) -
            (∫ z, ψ (vecPolyEval c (Function.update Z t z)) ∂μ t)) ∂Measure.pi (s.piecewise ν μ)|
        ≤ ∫ Z, |(∫ z, ψ (vecPolyEval c (Function.update Z t z)) ∂ν t) -
            (∫ z, ψ (vecPolyEval c (Function.update Z t z)) ∂μ t)| ∂Measure.pi (s.piecewise ν μ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ Z, (C / 3) * √R * √(S Z) ^ 3 ∂Measure.pi (s.piecewise ν μ) :=
          integral_mono hint_diff.abs (hbound.1.const_mul _) hpt
      _ = (C / 3) * √R * ∫ Z, √(S Z) ^ 3 ∂Measure.pi (s.piecewise ν μ) :=
          integral_const_mul _ _
      _ ≤ (C / 3) * √R * ((√(max 16 (3 * R))) ^ k * √(vecInfluence c t) ^ 3) :=
          mul_le_mul_of_nonneg_left hbound.2 (by positivity)
      _ = δ t := by ring
  have htel := abs_integral_pi_sub_le_sum μ ν δ hstep
  have hsum_inf : ∑ t : ι, vecInfluence c t ≤ (k : ℝ) := by
    have hsum_eq : ∑ t : ι, vecInfluence c t =
        ∑ x : ι → A, (tupleDeg x : ℝ) * c x ^ 2 := by
      simp_rw [vecInfluence_eq_sum]
      have hrew (t : ι) : (∑ x : ι → A with x t ≠ 0, c x ^ 2) =
          ∑ x : ι → A, if x t ≠ 0 then c x ^ 2 else 0 := Finset.sum_filter _ _
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, tupleDeg_eq_card_tupleSupp]
      have hsupp : Finset.univ.filter (fun a : ι => x a ≠ 0) = tupleSupp x := by
        ext i; simp [mem_tupleSupp]
      rw [hsupp]
    rw [hsum_eq]
    calc ∑ x : ι → A, (tupleDeg x : ℝ) * c x ^ 2
        ≤ ∑ x : ι → A, (k : ℝ) * c x ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : k < tupleDeg x
          · rw [hc x hx]; simp
          · push Not at hx
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (sq_nonneg _)
      _ = (k : ℝ) * ∑ x : ι → A, c x ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg k)
      _ = (k : ℝ) := mul_one _
  have hsum_cube : ∑ t : ι, √(vecInfluence c t) ^ 3 ≤ (k : ℝ) * √τ := by
    calc ∑ t : ι, √(vecInfluence c t) ^ 3
        = ∑ t : ι, vecInfluence c t * √(vecInfluence c t) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hsq : √(vecInfluence c t) ^ 2 = vecInfluence c t :=
            Real.sq_sqrt (vecInfluence_nonneg c t)
          calc √(vecInfluence c t) ^ 3 = √(vecInfluence c t) ^ 2 * √(vecInfluence c t) := by ring
            _ = vecInfluence c t * √(vecInfluence c t) := by rw [hsq]
      _ ≤ ∑ t : ι, vecInfluence c t * √τ :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hinf t)) (vecInfluence_nonneg c t)
      _ = (∑ t : ι, vecInfluence c t) * √τ := (Finset.sum_mul _ _ _).symm
      _ ≤ (k : ℝ) * √τ := mul_le_mul_of_nonneg_right hsum_inf (Real.sqrt_nonneg τ)
  calc |∫ Z, ψ (vecPolyEval c Z) ∂Measure.pi μ - ∫ Z, ψ (vecPolyEval c Z) ∂Measure.pi ν|
      ≤ ∑ t : ι, δ t := htel
    _ = (C / 3) * √R * (√(max 16 (3 * R))) ^ k * ∑ t : ι, √(vecInfluence c t) ^ 3 := by
        simp only [δ, ← Finset.mul_sum]
    _ ≤ (C / 3) * √R * (√(max 16 (3 * R))) ^ k * ((k : ℝ) * √τ) :=
        mul_le_mul_of_nonneg_left hsum_cube (by positivity)
    _ = (C / 3) * √R * (√(max 16 (3 * R))) ^ k * (k : ℝ) * √τ := by ring

/-! ### Part 2: Clipping to `[0, 1]` and uniform `C³` smoothing of `dist01²` -/

/-- Clamping a real number to `[0, 1]`. -/
def clip01 (t : ℝ) : ℝ := max 0 (min 1 t)

/-- Distance from a real number to `[0, 1]`. -/
def dist01 (t : ℝ) : ℝ := max 0 (-t) + max 0 (t - 1)

theorem clip01_mem_Icc (t : ℝ) : clip01 t ∈ Set.Icc 0 1 := by
  simp only [clip01, Set.mem_Icc, le_max_iff, max_le_iff]
  exact ⟨Or.inl le_rfl, zero_le_one, min_le_left 1 t⟩

theorem continuous_clip01 : Continuous clip01 := by
  unfold clip01; fun_prop

theorem continuous_dist01 : Continuous dist01 := by
  unfold dist01; fun_prop

theorem dist01_nonneg (t : ℝ) : 0 ≤ dist01 t := by
  unfold dist01; positivity

theorem dist01_eq_abs_sub_clip01 (t : ℝ) : dist01 t = |t - clip01 t| := by
  unfold dist01 clip01
  rcases le_total t 0 with ht0 | ht0
  · have ht1 : t ≤ 1 := ht0.trans zero_le_one
    rw [min_eq_right ht1, max_eq_left ht0, max_eq_right (by linarith), max_eq_left (by linarith),
      add_zero, sub_zero, abs_of_nonpos ht0]
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right ht1, max_eq_right ht0, max_eq_left (by linarith),
        max_eq_left (by linarith), sub_self, abs_zero, add_zero]
    · rw [min_eq_left ht1, max_eq_right zero_le_one, max_eq_left (by linarith),
        max_eq_right (by linarith), zero_add, abs_of_nonneg (by linarith)]

theorem dist01_le_abs_sub {t v : ℝ} (hv : v ∈ Set.Icc 0 1) : dist01 t ≤ |t - v| := by
  unfold dist01
  rcases le_total t 0 with ht0 | ht0
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
    have : t - v ≤ 0 := by linarith [hv.1]
    rw [abs_of_nonpos this]; linarith [hv.1]
  · rcases le_total t 1 with ht1 | ht1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
      exact abs_nonneg _
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_add]
      have : 0 ≤ t - v := by linarith [hv.2]
      rw [abs_of_nonneg this]; linarith [hv.2]

/-- Derivative of `t ↦ dist01 t ^ 2`: `2 * (t - clip01 t)`. -/
private def dist01SqDeriv (t : ℝ) : ℝ := 2 * (t - clip01 t)

private theorem hasDerivAt_dist01_sq (t : ℝ) :
    HasDerivAt (fun s => dist01 s ^ 2) (dist01SqDeriv t) t := by
  unfold dist01SqDeriv
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hloc : (fun s => dist01 s ^ 2) =ᶠ[nhds t] fun s => s ^ 2 := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      rw [Set.mem_Iio] at hs
      have h1 : dist01 s = -s := by
        rw [dist01, max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
      rw [h1]; ring
    have hclip : clip01 t = 0 := by
      rw [clip01, min_eq_right (by linarith), max_eq_left ht0.le]
    rw [hclip, sub_zero]
    have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq hloc
  · rw [clip01, min_eq_right zero_le_one, max_eq_left le_rfl, sub_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : dist01 0 ^ 2 = 0 := by simp [dist01]
    simp only [h0, sub_zero]
    have hdom : ∀ s : ℝ, |s⁻¹ * dist01 s ^ 2| ≤ |s| := fun s => by
      have hle : dist01 s ≤ |s| := by
        simpa using dist01_le_abs_sub (t := s) (v := 0) ⟨le_rfl, zero_le_one⟩
      rw [abs_mul, abs_inv, abs_of_nonneg (sq_nonneg (dist01 s))]
      by_cases hs : s = 0
      · subst hs; simp [dist01]
      · have hpos : 0 < |s| := abs_pos.mpr hs
        calc |s|⁻¹ * dist01 s ^ 2 ≤ |s|⁻¹ * |s| ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dist01_nonneg _) hle 2) (by positivity)
          _ = |s| := by field_simp
    have htend : Filter.Tendsto (fun s : ℝ => |s|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun s => ?_) htend
    simpa [Real.norm_eq_abs, smul_eq_mul] using hdom s
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hloc : (fun s => dist01 s ^ 2) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        rw [Set.mem_Ioo] at hs
        rw [dist01, max_eq_left (by linarith [hs.1]), max_eq_left (by linarith [hs.2]), add_zero,
          zero_pow two_ne_zero]
      have hclip : clip01 t = t := by
        rw [clip01, min_eq_right ht1.le, max_eq_right ht0.le]
      rw [hclip, sub_self, mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc
    · rw [clip01, min_eq_left le_rfl, max_eq_right zero_le_one, sub_self, mul_zero]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 : dist01 1 ^ 2 = 0 := by simp [dist01]
      simp only [h1, sub_zero]
      have hdom : ∀ s : ℝ, |s⁻¹ * dist01 (1 + s) ^ 2| ≤ |s| := fun s => by
        have hle : dist01 (1 + s) ≤ |s| := by
          simpa using dist01_le_abs_sub (t := 1 + s) (v := 1) ⟨zero_le_one, le_rfl⟩
        rw [abs_mul, abs_inv, abs_of_nonneg (sq_nonneg (dist01 (1 + s)))]
        by_cases hs : s = 0
        · subst hs; simp [dist01]
        · have hpos : 0 < |s| := abs_pos.mpr hs
          calc |s|⁻¹ * dist01 (1 + s) ^ 2 ≤ |s|⁻¹ * |s| ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dist01_nonneg _) hle 2) (by positivity)
            _ = |s| := by field_simp
      have htend : Filter.Tendsto (fun s : ℝ => |s|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm (fun s => ?_) htend
      simpa [Real.norm_eq_abs, smul_eq_mul] using hdom s
    · have hloc : (fun s => dist01 s ^ 2) =ᶠ[nhds t] fun s => (s - 1) ^ 2 := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        rw [Set.mem_Ioi] at hs
        have h1 : dist01 s = s - 1 := by
          rw [dist01, max_eq_left (by linarith), max_eq_right (by linarith), zero_add]
        rw [h1]
      have hclip : clip01 t = 1 := by
        rw [clip01, min_eq_left ht1.le, max_eq_right zero_le_one]
      rw [hclip]
      have hd : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (t - 1)) t :=
        (((hasDerivAt_id t).sub_const 1).pow 2).congr_deriv (by simp only [id]; ring)
      exact hd.congr_of_eventuallyEq hloc

private theorem lipschitzWith_dist01SqDeriv : LipschitzWith 2 dist01SqDeriv := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  unfold dist01SqDeriv
  rw [show 2 * (x - clip01 x) - 2 * (y - clip01 y) = 2 * ((x - clip01 x) - (y - clip01 y)) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 (a b : ℝ) (hab : a ≤ b) : 0 ≤ (b - clip01 b) - (a - clip01 a) ∧
      (b - clip01 b) - (a - clip01 a) ≤ b - a := by
    have hclip_mono : clip01 a ≤ clip01 b := max_le_max_left 0 (min_le_min_left 1 hab)
    have hclip_sub : clip01 b - clip01 a ≤ b - a := by
      unfold clip01
      rcases le_total a 0 with ha0 | ha0
      · rw [min_eq_right (ha0.trans zero_le_one), max_eq_left ha0]
        rcases le_total b 0 with hb0 | hb0
        · rw [min_eq_right (hb0.trans zero_le_one), max_eq_left hb0]; linarith
        · rcases le_total b 1 with hb1 | hb1
          · rw [min_eq_right hb1, max_eq_right hb0]; linarith
          · rw [min_eq_left hb1, max_eq_right zero_le_one]; linarith
      · rcases le_total a 1 with ha1 | ha1
        · rw [min_eq_right ha1, max_eq_right ha0]
          rcases le_total b 1 with hb1 | hb1
          · rw [min_eq_right hb1, max_eq_right (ha0.trans hab)]
          · rw [min_eq_left hb1, max_eq_right zero_le_one]; linarith
        · rw [min_eq_left ha1, max_eq_right zero_le_one,
            min_eq_left (ha1.trans hab), max_eq_right zero_le_one]
          linarith
    exact ⟨by linarith, by linarith⟩
  rcases le_total x y with hxy | hyx
  · obtain ⟨h0, hle⟩ := h1 x y hxy
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨h0, hle⟩ := h1 y x hyx
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    linarith

private theorem hasDerivAt_movingAverage_of_hasDerivAt {a : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ') (s : ℝ) :
    HasDerivAt (Real.movingAverage a φ) (Real.movingAverage a φ' s) s := by
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have hd := Real.hasDerivAt_movingAverage (h := a) hcont s
  have hftc : ∫ t in (0 : ℝ)..a, φ' (s + t) = φ (s + a) - φ s := by
    have hcomp (t : ℝ) : HasDerivAt (fun u => φ (s + u)) (φ' (s + t)) t :=
      ((hφ (s + t)).comp t ((hasDerivAt_id t).const_add s)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t => φ' (s + t)) volume 0 a :=
      (hφ'.comp (continuous_const.add continuous_id)).intervalIntegrable 0 a
    simpa [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hcomp t) hint
  have heq : a⁻¹ * (φ (s + a) - φ s) = Real.movingAverage a φ' s := by
    rw [Real.movingAverage_def, hftc]
  rwa [heq] at hd

private theorem abs_symAvg_sub_le {φ φ' : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : LipschitzWith 2 φ') (s : ℝ) :
    |Real.movingAverage (2 * h) φ (s - h) - φ s| ≤ h ^ 2 := by
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have hquad (u : ℝ) : |φ (s + u) - φ s - φ' s * u| ≤ u ^ 2 := by
    have hcomp (t : ℝ) : HasDerivAt (fun r => φ (s + r) - φ s - φ' s * r)
        (φ' (s + t) - φ' s) t := by
      have h1 : HasDerivAt (fun r => φ (s + r)) (φ' (s + t)) t :=
        ((hφ (s + t)).comp t ((hasDerivAt_id t).const_add s)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun r => φ' s * r) (φ' s) t :=
        ((hasDerivAt_id t).const_mul (φ' s)).congr_deriv (by ring)
      exact (h1.sub_const (φ s)).sub h2
    have hint : IntervalIntegrable (fun t => φ' (s + t) - φ' s) volume 0 u :=
      ((hφ'.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).intervalIntegrable 0 u
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hcomp t) hint
    simp only [add_zero, sub_self, mul_zero, sub_zero] at hftc
    rw [← hftc]
    rcases le_total 0 u with hu | hu
    · have hint2 : IntervalIntegrable (fun t => (2 : ℝ) * t) volume 0 u :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 u
      have h1 : |∫ t in (0 : ℝ)..u, (φ' (s + t) - φ' s)| ≤
          ∫ t in (0 : ℝ)..u, |φ' (s + t) - φ' s| :=
        intervalIntegral.abs_integral_le_integral_abs hu
      have h2 : ∫ t in (0 : ℝ)..u, |φ' (s + t) - φ' s| ≤ ∫ t in (0 : ℝ)..u, 2 * t := by
        refine intervalIntegral.integral_mono_on hu hint.abs hint2 fun t ht => ?_
        have hlip := hφ'.dist_le_mul (s + t) s
        rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, NNReal.coe_ofNat,
          abs_of_nonneg ht.1] at hlip
        exact hlip
      have h3 : ∫ t in (0 : ℝ)..u, (2 : ℝ) * t = u ^ 2 := by
        have hd (t : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t :=
          (hasDerivAt_pow 2 t).congr_deriv (by ring)
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint2
      linarith
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hint' : IntervalIntegrable (fun t => φ' (s + t) - φ' s) volume u 0 := hint.symm
      have hint2 : IntervalIntegrable (fun t => -(2 : ℝ) * t) volume u 0 :=
        (continuous_const.mul continuous_id).intervalIntegrable u 0
      have h1 : |∫ t in u..(0 : ℝ), (φ' (s + t) - φ' s)| ≤
          ∫ t in u..(0 : ℝ), |φ' (s + t) - φ' s| :=
        intervalIntegral.abs_integral_le_integral_abs hu
      have h2 : ∫ t in u..(0 : ℝ), |φ' (s + t) - φ' s| ≤ ∫ t in u..(0 : ℝ), -2 * t := by
        refine intervalIntegral.integral_mono_on hu hint'.abs hint2 fun t ht => ?_
        have hlip := hφ'.dist_le_mul (s + t) s
        rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, NNReal.coe_ofNat,
          abs_of_nonpos ht.2] at hlip
        linarith
      have h3 : ∫ t in u..(0 : ℝ), -(2 : ℝ) * t = u ^ 2 := by
        have hd (t : ℝ) : HasDerivAt (fun r : ℝ => -(r ^ 2)) (-(2 : ℝ) * t) t :=
          (hasDerivAt_pow 2 t).neg.congr_deriv (by ring)
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint2
      linarith
  have hshift : ∫ t in (0 : ℝ)..(2 * h), φ (s - h + t) = ∫ u in (-h)..h, φ (s + u) := by
    have h1 := intervalIntegral.integral_comp_add_right (f := fun u => φ (s + u)) (a := 0)
      (b := 2 * h) (-h)
    have h2 : (fun x => φ (s + (x + -h))) = fun t => φ (s - h + t) := funext fun t => by ring_nf
    rw [h2] at h1
    simpa [show (0 : ℝ) + -h = -h by ring, show 2 * h + -h = h by ring] using h1
  have hint_φ : IntervalIntegrable (fun u => φ (s + u)) volume (-h) h :=
    (hcont.comp (continuous_const.add continuous_id)).intervalIntegrable (-h) h
  have hint_lin : IntervalIntegrable (fun u => φ s + φ' s * u) volume (-h) h :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable (-h) h
  have hlin_int : ∫ u in (-h)..h, (φ s + φ' s * u) = (2 * h) * φ s := by
    have hd (u : ℝ) : HasDerivAt (fun r : ℝ => φ s * r + φ' s * (r ^ 2 / 2))
        (φ s + φ' s * u) u := by
      have h1 : HasDerivAt (fun r : ℝ => φ s * r) (φ s) u :=
        ((hasDerivAt_id u).const_mul (φ s)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun r : ℝ => φ' s * (r ^ 2 / 2)) (φ' s * u) u :=
        (((hasDerivAt_pow 2 u).div_const 2).const_mul (φ' s)).congr_deriv (by ring)
      exact h1.add h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hint_lin
    rw [hftc]; ring
  have hdiff : Real.movingAverage (2 * h) φ (s - h) - φ s =
      (2 * h)⁻¹ * ∫ u in (-h)..h, (φ (s + u) - φ s - φ' s * u) := by
    rw [Real.movingAverage_def, hshift]
    have hsub : ∫ u in (-h)..h, (φ (s + u) - φ s - φ' s * u) =
        (∫ u in (-h)..h, φ (s + u)) - (2 * h) * φ s := by
      have heq : (fun u => φ (s + u) - φ s - φ' s * u) =
          fun u => φ (s + u) - (φ s + φ' s * u) := funext fun u => by ring
      rw [heq, intervalIntegral.integral_sub hint_φ hint_lin, hlin_int]
    rw [hsub, mul_sub, inv_mul_cancel_left₀ (by positivity)]
  rw [hdiff, abs_mul, abs_inv, abs_of_pos (show 0 < 2 * h by positivity)]
  have hbd : ∀ u ∈ Set.uIoc (-h) h, ‖φ (s + u) - φ s - φ' s * u‖ ≤ h ^ 2 := fun u hu => by
    rw [Set.uIoc_of_le (by linarith)] at hu
    rw [Real.norm_eq_abs]
    refine (hquad u).trans ?_
    have : |u| ≤ h := abs_le.mpr ⟨hu.1.le, hu.2⟩
    nlinarith [abs_nonneg u, sq_abs u]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, show h - -h = 2 * h by ring,
    abs_of_pos (show 0 < 2 * h by positivity)] at hle
  calc (2 * h)⁻¹ * |∫ u in (-h)..h, (φ (s + u) - φ s - φ' s * u)|
      ≤ (2 * h)⁻¹ * (h ^ 2 * (2 * h)) := by gcongr
    _ = h ^ 2 := by field_simp

/-- Uniform `C³` smoothing of `t ↦ dist01 t ^ 2` via two symmetric moving averages of half-width
`h`. -/
noncomputable def smoothDist01Sq (h : ℝ) (s : ℝ) : ℝ :=
  (Real.movingAverage (2 * h))^[2] (fun t => dist01 t ^ 2) (s - 2 * h)

theorem contDiff_smoothDist01Sq (h : ℝ) : ContDiff ℝ 3 (smoothDist01Sq h) := by
  let g := (Real.movingAverage (2 * h))^[2] (fun t => dist01 t ^ 2)
  have hg_deriv : ∀ s, HasDerivAt g ((Real.movingAverage (2 * h))^[2] dist01SqDeriv s) s := by
    have h1 (s : ℝ) : HasDerivAt (Real.movingAverage (2 * h) (fun t => dist01 t ^ 2))
        (Real.movingAverage (2 * h) dist01SqDeriv s) s :=
      hasDerivAt_movingAverage_of_hasDerivAt hasDerivAt_dist01_sq
        lipschitzWith_dist01SqDeriv.continuous s
    have h1c : Continuous (Real.movingAverage (2 * h) dist01SqDeriv) :=
      Real.continuous_movingAverage lipschitzWith_dist01SqDeriv.continuous
    intro s
    simpa only [g, Function.iterate_succ_apply', Function.iterate_zero_apply] using
      hasDerivAt_movingAverage_of_hasDerivAt h1 h1c s
  have hg_c3 : ContDiff ℝ 3 g := by
    have h2 : ContDiff ℝ (2 : ℕ) (deriv g) := by
      have heq : deriv g = (Real.movingAverage (2 * h))^[2] dist01SqDeriv :=
        funext fun s => (hg_deriv s).deriv
      rw [heq]
      exact Real.contDiff_iterate_movingAverage lipschitzWith_dist01SqDeriv.continuous 2
    have hdiff : Differentiable ℝ g := fun s => (hg_deriv s).differentiableAt
    exact (contDiff_succ_iff_deriv (n := (2 : ℕ))).mpr ⟨hdiff, fun h => by simp at h, h2⟩
  exact hg_c3.comp (contDiff_id.sub contDiff_const)

theorem abs_iteratedDeriv_three_smoothDist01Sq_le {h : ℝ} (hh : 0 < h) (s : ℝ) :
    |iteratedDeriv 3 (smoothDist01Sq h) s| ≤ 2 / h := by
  let g := (Real.movingAverage (2 * h))^[2] (fun t => dist01 t ^ 2)
  let g' := (Real.movingAverage (2 * h))^[2] dist01SqDeriv
  have hg_deriv : ∀ u, HasDerivAt g (g' u) u := by
    have h1 (u : ℝ) : HasDerivAt (Real.movingAverage (2 * h) (fun t => dist01 t ^ 2))
        (Real.movingAverage (2 * h) dist01SqDeriv u) u :=
      hasDerivAt_movingAverage_of_hasDerivAt hasDerivAt_dist01_sq
        lipschitzWith_dist01SqDeriv.continuous u
    have h1c : Continuous (Real.movingAverage (2 * h) dist01SqDeriv) :=
      Real.continuous_movingAverage lipschitzWith_dist01SqDeriv.continuous
    intro u
    simpa only [g, g', Function.iterate_succ_apply', Function.iterate_zero_apply] using
      hasDerivAt_movingAverage_of_hasDerivAt h1 h1c u
  have hshift_iter : ∀ (n : ℕ) (f : ℝ → ℝ) (c : ℝ),
      iteratedDeriv n (fun u => f (u - c)) = fun u => iteratedDeriv n f (u - c) := by
    intro n
    induction n with
    | zero => intro f c; funext u; simp
    | succ n ih =>
      intro f c
      rw [iteratedDeriv_succ, ih f c]
      funext u
      rw [iteratedDeriv_succ]
      exact deriv_comp_sub_const (iteratedDeriv n f) c u
  have h1 : iteratedDeriv 3 (smoothDist01Sq h) s = iteratedDeriv 3 g (s - 2 * h) := by
    change iteratedDeriv 3 (fun u => g (u - 2 * h)) s = _
    rw [hshift_iter 3 g (2 * h)]
  have h2 : iteratedDeriv 3 g (s - 2 * h) = iteratedDeriv 2 g' (s - 2 * h) := by
    rw [iteratedDeriv_succ']
    have heq : deriv g = g' := funext fun u => (hg_deriv u).deriv
    rw [heq]
  rw [h1, h2]
  have hbd := lipschitzWith_dist01SqDeriv.abs_iteratedDeriv_iterate_movingAverage_le
    (h := 2 * h) (by positivity) (k := 1) (m := 2) (by omega) (s - 2 * h)
  calc |iteratedDeriv 2 g' (s - 2 * h)|
      ≤ 2 ^ 1 * (2 : ℝ≥0) / (2 * h) ^ 1 := hbd
    _ = 2 / h := by push_cast; field_simp

theorem abs_smoothDist01Sq_sub_le {h : ℝ} (hh : 0 < h) (s : ℝ) :
    |smoothDist01Sq h s - dist01 s ^ 2| ≤ 2 * h ^ 2 := by
  let φ₁ : ℝ → ℝ := fun u => Real.movingAverage (2 * h) (fun t => dist01 t ^ 2) (u - h)
  let φ₁' : ℝ → ℝ := fun u => Real.movingAverage (2 * h) dist01SqDeriv (u - h)
  have hφ₁_deriv (u : ℝ) : HasDerivAt φ₁ (φ₁' u) u := by
    have hd := hasDerivAt_movingAverage_of_hasDerivAt (a := 2 * h) hasDerivAt_dist01_sq
      lipschitzWith_dist01SqDeriv.continuous (u - h)
    exact (hd.comp u ((hasDerivAt_id u).sub_const h)).congr_deriv (by ring)
  have hφ₁'_lip : LipschitzWith 2 φ₁' := by
    have hma := lipschitzWith_dist01SqDeriv.movingAverage (2 * h)
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [φ₁', Real.dist_eq] using hma.dist_le_mul (x - h) (y - h)
  have hstep1 (u : ℝ) : |φ₁ u - dist01 u ^ 2| ≤ h ^ 2 :=
    abs_symAvg_sub_le hh hasDerivAt_dist01_sq lipschitzWith_dist01SqDeriv u
  have hstep2 : |Real.movingAverage (2 * h) φ₁ (s - h) - φ₁ s| ≤ h ^ 2 :=
    abs_symAvg_sub_le hh hφ₁_deriv hφ₁'_lip s
  have heq : smoothDist01Sq h s = Real.movingAverage (2 * h) φ₁ (s - h) := by
    simp only [smoothDist01Sq, Function.iterate_succ_apply', Function.iterate_zero_apply,
      Real.movingAverage_def, φ₁]
    congr 2
    funext t
    congr 2
    funext t₁
    congr 2
    ring
  rw [heq]
  calc |Real.movingAverage (2 * h) φ₁ (s - h) - dist01 s ^ 2|
      ≤ |Real.movingAverage (2 * h) φ₁ (s - h) - φ₁ s| + |φ₁ s - dist01 s ^ 2| :=
        abs_sub_le _ _ _
    _ ≤ h ^ 2 + h ^ 2 := add_le_add hstep2 (hstep1 s)
    _ = 2 * h ^ 2 := by ring

/-! ### Part 3: Correlated Gaussian Fourier inner-product identity -/

/-- Currying `(ι × A₀ → ℝ) ≃ᵐ (ι → A₀ → ℝ)` as a measurable equivalence. -/
def flatToVecEquiv (ι A₀ : Type*) : (ι × A₀ → ℝ) ≃ᵐ (ι → A₀ → ℝ) where
  toFun z i a := z (i, a)
  invFun Z p := Z p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    Measurable.of_eval fun i => Measurable.of_eval fun a => measurable_pi_apply (i, a)
  measurable_invFun :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

theorem flatToVecEquiv_apply (ι A₀ : Type*) (z : ι × A₀ → ℝ) (i : ι) (a : A₀) :
    flatToVecEquiv ι A₀ z i a = z (i, a) := by
  rw [flatToVecEquiv]; rfl

theorem measurePreserving_flatToVecEquiv (ι A₀ : Type*) [Fintype ι] [Fintype A₀] :
    MeasurePreserving (flatToVecEquiv ι A₀)
      (Measure.pi fun _ : ι × A₀ => gaussianReal 0 1)
      (Measure.pi fun _ : ι => gaussLaw A₀) := by
  have hinv : MeasurePreserving (flatToVecEquiv ι A₀).symm
      (Measure.pi fun _ : ι => gaussLaw A₀)
      (Measure.pi fun _ : ι × A₀ => gaussianReal 0 1) := by
    refine ⟨(flatToVecEquiv ι A₀).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (flatToVecEquiv ι A₀).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (flatToVecEquiv ι A₀).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : ι => Set.univ.pi fun a : A₀ => s (i, a) := by
      ext Z; simp [flatToVecEquiv, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    have hinner (i : ι) : gaussLaw A₀ (Set.univ.pi fun a : A₀ => s (i, a)) =
        ∏ a : A₀, gaussianReal 0 1 (s (i, a)) := by
      rw [gaussLaw_eq_pi, Measure.pi_pi]
    simp_rw [hinner]
    exact (Fintype.prod_prod_type fun p : ι × A₀ => gaussianReal 0 1 (s p)).symm
  exact hinv.symm

/-- The expectation of a vector-valued multilinear polynomial under standard Gaussian vectors is
its constant coefficient `c 0`. -/
theorem integral_vecPolyEval_gaussLaw {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (c : (ι → A) → ℝ) :
    ∫ Z, vecPolyEval c Z ∂Measure.pi (fun _ : ι => gaussLaw {a : A // a ≠ 0}) = c 0 := by
  set P := Measure.pi (fun _ : ι => gaussLaw {a : A // a ≠ 0})
  have hμ (i : ι) : HasVecMoments {a : A // a ≠ 0} 9 (gaussLaw {a : A // a ≠ 0}) :=
    hasVecMoments_gaussLaw (le_refl 9)
  have hmonom (x : ι → A) : ∫ Z, vecMonom x Z ∂P = if x = 0 then 1 else 0 := by
    have hprod := integral_fintype_prod_eq_prod
      (μ := fun _ : ι => gaussLaw {a : A // a ≠ 0})
      (fun (i : ι) (z : {a : A // a ≠ 0} → ℝ) => if hx : x i = 0 then (1 : ℝ) else z ⟨x i, hx⟩)
    simp_rw [vecMonom_eq_prod]
    rw [hprod]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [Pi.zero_apply, dite_true, ite_true, integral_const, probReal_univ, smul_eq_mul,
        mul_one, Finset.prod_const_one]
    · simp only [hx0, ite_false]
      have hex : ∃ i : ι, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx0 (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hi, dite_false]
      exact (hμ i).integral_coord ⟨x i, hi⟩
  have hint_m (x : ι → A) : Integrable (fun Z => c x * vecMonom x Z) P := by
    have h4 : ∀ i a, MemLp (fun z : {a : A // a ≠ 0} → ℝ => z a) 4 (gaussLaw {a : A // a ≠ 0}) :=
      fun i a => (hμ i).memLp_four a
    have hmono : MemLp (vecPolyEval (fun y => if y = x then c x else 0)) 4 P :=
      memLp_vecPolyEval _ h4 _
    have heq : vecPolyEval (fun y => if y = x then c x else 0) = fun Z => c x * vecMonom x Z := by
      funext Z; simp [vecPolyEval_eq_sum]
    rw [heq] at hmono
    exact hmono.integrable (by norm_num)
  simp_rw [vecPolyEval_eq_sum]
  rw [integral_finsetSum _ fun x _ => hint_m x]
  simp_rw [integral_const_mul, hmonom]
  rw [Finset.sum_eq_single (0 : ι → A)]
  · simp
  · intro x _ hx; simp [hx]
  · simp

/-- **Correlated Gaussian inner product identity** for vector-valued multilinear polynomials:
if `s (i, a) = lam a.1` with `|lam a.1| ≤ 1` and `lam 0 = 1`, then
`E_{(Z,W) ∼ s}[P(Z) Q(W)] = ∑ x, (∏ i, lam (x i)) * c₁ x * c₂ x`. -/
theorem integral_correlatedGaussianPiVec_vecPolyEval {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    {lam : A → ℝ} (hlam0 : lam 0 = 1) (hlam1 : ∀ a, |lam a| ≤ 1)
    (c₁ c₂ : (ι → A) → ℝ) :
    ∫ p, vecPolyEval c₁ (fun i a => p.1 (i, a)) * vecPolyEval c₂ (fun i a => p.2 (i, a))
        ∂correlatedGaussianPiVec (fun p : ι × {a : A // a ≠ 0} => lam p.2.1) =
      ∑ x : ι → A, (∏ i : ι, lam (x i)) * c₁ x * c₂ x := by
  let A₀ := {a : A // a ≠ 0}
  let s : ι × A₀ → ℝ := fun p => lam p.2.1
  let P_corr := Measure.pi fun p : ι × A₀ => correlatedGaussian (s p)
  have hpair_meas :
      Measurable (fun w : ι × A₀ → ℝ × ℝ => (fun p => (w p).1, fun p => (w p).2)) := by
    fun_prop
  have hpoly_cont : Continuous (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) =>
      vecPolyEval c₁ (fun i a => p.1 (i, a)) * vecPolyEval c₂ (fun i a => p.2 (i, a))) := by
    have h1 : Continuous (fun z : ι × A₀ → ℝ => fun i a => z (i, a)) :=
      continuous_pi fun i => continuous_pi fun a => continuous_apply (i, a)
    exact ((continuous_vecPolyEval c₁).comp (h1.comp continuous_fst)).mul
      ((continuous_vecPolyEval c₂).comp (h1.comp continuous_snd))
  rw [correlatedGaussianPiVec_eq_map,
    integral_map hpair_meas.aemeasurable hpoly_cont.aestronglyMeasurable]
  have hcoord_int (p : ι × A₀) (x₁ x₂ : ι → A) :
      Integrable (fun q : ℝ × ℝ =>
        (if x₁ p.1 = p.2.1 then q.1 else 1) * (if x₂ p.1 = p.2.1 then q.2 else 1))
        (correlatedGaussian (s p)) := by
    have hmp1 : MeasurePreserving Prod.fst (correlatedGaussian (s p)) (gaussianReal 0 1) :=
      ⟨measurable_fst, correlatedGaussian_map_fst (s p)⟩
    have hmp2 : MeasurePreserving Prod.snd (correlatedGaussian (s p)) (gaussianReal 0 1) :=
      ⟨measurable_snd, correlatedGaussian_map_snd (hlam1 p.2.1)⟩
    have h1_L2 : MemLp (fun q : ℝ × ℝ => q.1) 2 (correlatedGaussian (s p)) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving hmp1
    have h2_L2 : MemLp (fun q : ℝ × ℝ => q.2) 2 (correlatedGaussian (s p)) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving hmp2
    split_ifs
    · exact h1_L2.integrable_mul h2_L2
    · simpa using h1_L2.integrable (by norm_num)
    · simpa using h2_L2.integrable (by norm_num)
    · simp
  have hmonom_factor (x₁ x₂ : ι → A) (w : ι × A₀ → ℝ × ℝ) :
      vecMonom x₁ (fun i a => (w (i, a)).1) * vecMonom x₂ (fun i a => (w (i, a)).2) =
        ∏ p : ι × A₀,
          ((if x₁ p.1 = p.2.1 then (w p).1 else 1) * (if x₂ p.1 = p.2.1 then (w p).2 else 1)) := by
    rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type]
    congr 1
    · rw [vecMonom_eq_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hx : x₁ i = 0
      · simp only [hx, dite_true]
        symm
        refine Finset.prod_eq_one fun a _ => ?_
        simp [Ne.symm a.2]
      · simp only [hx, dite_false]
        symm
        rw [Finset.prod_eq_single (⟨x₁ i, hx⟩ : A₀)]
        · simp
        · intro a _ ha
          have hne : x₁ i ≠ a.1 := fun h => ha (Subtype.ext h.symm)
          simp [hne]
        · simp
    · rw [vecMonom_eq_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hx : x₂ i = 0
      · simp only [hx, dite_true]
        symm
        refine Finset.prod_eq_one fun a _ => ?_
        simp [Ne.symm a.2]
      · simp only [hx, dite_false]
        symm
        rw [Finset.prod_eq_single (⟨x₂ i, hx⟩ : A₀)]
        · simp
        · intro a _ ha
          have hne : x₂ i ≠ a.1 := fun h => ha (Subtype.ext h.symm)
          simp [hne]
        · simp
  have hmonom_int (x₁ x₂ : ι → A) :
      Integrable (fun w : ι × A₀ → ℝ × ℝ =>
        c₁ x₁ * c₂ x₂ * (vecMonom x₁ (fun i a => (w (i, a)).1) *
          vecMonom x₂ (fun i a => (w (i, a)).2))) P_corr := by
    simp_rw [hmonom_factor x₁ x₂]
    exact (Integrable.finset_prod_pi (μ := fun p => correlatedGaussian (s p)) Finset.univ
      (fun p _ => hcoord_int p x₁ x₂)).const_mul _
  have hmonom_eval (x₁ x₂ : ι → A) :
      ∫ w, vecMonom x₁ (fun i a => (w (i, a)).1) * vecMonom x₂ (fun i a => (w (i, a)).2) ∂P_corr =
        if x₁ = x₂ then ∏ i : ι, lam (x₁ i) else 0 := by
    simp_rw [hmonom_factor x₁ x₂]
    dsimp only [P_corr]
    rw [integral_fintype_prod_eq_prod
      (fun (p : ι × A₀) (q : ℝ × ℝ) =>
        (if x₁ p.1 = p.2.1 then q.1 else 1) * (if x₂ p.1 = p.2.1 then q.2 else 1))]
    have heach (p : ι × A₀) :
        ∫ q : ℝ × ℝ,
            (if x₁ p.1 = p.2.1 then q.1 else 1) * (if x₂ p.1 = p.2.1 then q.2 else 1)
            ∂correlatedGaussian (s p) =
          if x₁ p.1 = p.2.1 then (if x₂ p.1 = p.2.1 then lam p.2.1 else 0)
          else (if x₂ p.1 = p.2.1 then 0 else 1) := by
      have hfst : ∫ q : ℝ × ℝ, q.1 ∂correlatedGaussian (s p) = 0 := by
        have h := integral_map measurable_fst.aemeasurable
          (μ := correlatedGaussian (s p)) (f := id) continuous_id.aestronglyMeasurable
        rw [correlatedGaussian_map_fst] at h
        exact h.symm.trans integral_id_gaussianReal
      have hsnd : ∫ q : ℝ × ℝ, q.2 ∂correlatedGaussian (s p) = 0 := by
        have h := integral_map measurable_snd.aemeasurable
          (μ := correlatedGaussian (s p)) (f := id) continuous_id.aestronglyMeasurable
        rw [correlatedGaussian_map_snd (hlam1 p.2.1)] at h
        exact h.symm.trans integral_id_gaussianReal
      by_cases h1 : x₁ p.1 = p.2.1 <;> by_cases h2 : x₂ p.1 = p.2.1
      · simp only [h1, h2, ite_true]
        exact integral_correlatedGaussian_fst_mul_snd (hlam1 p.2.1)
      · simp only [h1, h2, ite_true, ite_false, mul_one]; exact hfst
      · simp only [h1, h2, ite_true, ite_false, one_mul]; exact hsnd
      · simp [h1, h2]
    simp_rw [heach]
    by_cases heq : x₁ = x₂
    · subst heq
      simp only [ite_true]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hx : x₁ i = 0
      · rw [hx, hlam0]
        refine Finset.prod_eq_one fun a _ => ?_
        simp [hx, Ne.symm a.2]
      · rw [Finset.prod_eq_single (⟨x₁ i, hx⟩ : A₀)]
        · simp
        · intro a _ ha
          have hne : x₁ i ≠ a.1 := fun h => ha (Subtype.ext h.symm)
          simp [hne]
        · simp
    · simp only [heq, ite_false]
      have hex : ∃ i : ι, x₁ i ≠ x₂ i := by
        by_contra hall; push Not at hall; exact heq (funext hall)
      obtain ⟨i, hi⟩ := hex
      by_cases h1 : x₁ i = 0
      · have h2 : x₂ i ≠ 0 := by intro h; exact hi (h1.trans h.symm)
        refine Finset.prod_eq_zero (Finset.mem_univ (i, ⟨x₂ i, h2⟩)) ?_
        simp [h1, Ne.symm h2]
      · refine Finset.prod_eq_zero (Finset.mem_univ (i, ⟨x₁ i, h1⟩)) ?_
        simp [Ne.symm hi]
  have hexp : (fun w : ι × A₀ → ℝ × ℝ =>
      vecPolyEval c₁ (fun i a => (w (i, a)).1) * vecPolyEval c₂ (fun i a => (w (i, a)).2)) =
      fun w => ∑ x₁ : ι → A, ∑ x₂ : ι → A,
        c₁ x₁ * c₂ x₂ * (vecMonom x₁ (fun i a => (w (i, a)).1) *
          vecMonom x₂ (fun i a => (w (i, a)).2)) := by
    funext w
    rw [vecPolyEval_eq_sum, vecPolyEval_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => by ring
  rw [hexp, integral_finsetSum _ fun x₁ _ => integrable_finsetSum _ fun x₂ _ => hmonom_int x₁ x₂]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [integral_finsetSum _ fun x₂ _ => hmonom_int x₁ x₂]
  simp_rw [integral_const_mul, hmonom_eval]
  rw [Finset.sum_eq_single x₁]
  · simp; ring
  · intro x₂ _ hne; simp [Ne.symm hne]
  · simp

end Papers.lipics_icalp_2020_62
