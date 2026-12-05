module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayoung Choi, Seonguk Yoo, "Any multi-index
   sequence has an interpolating measure", arXiv:2012.07258, https://arxiv.org/abs/2012.07258.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Finsupp.Weight
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Full Multi-Index Moment Theorem and Non-Separability Counterexample

This module formalizes Section 3's full (infinite) multi-index moment theorem from Hayoung Choi
and Seonguk Yoo, *Any multi-index sequence has an interpolating measure* (`arXiv:2012.07258`),
proved unconditionally under standard Lean axioms, together with a counterexample refuting the
separability claim in the paper's proof of the bivariate full moment theorem.

Instead of assuming a factorization $\beta_{ij} = u_i v_j$ (which fails for general bivariate
sequences) and invoking Boas's one-dimensional result, we prove a compactly supported smooth
multivariate Borel existence theorem on $\mathbb{R}^d$, take the real part of the inverse Fourier
transform on Schwartz space, and push forward the resulting integrable Lebesgue density to obtain a
signed Borel measure matching all prescribed moments.

## Main declarations

* `exists_contDiff_compactSupport_borel`: multivariate Borel existence theorem with compact support
  on `EuclideanSpace ℝ (Fin d)`.
* `exists_full_interpolating_measure_std`: for every `d : ℕ` and multi-index sequence
  `β : (Fin d →₀ ℕ) → ℝ`, there exists a signed Borel measure `μ : SignedMeasure (Fin d → ℝ)`
  whose total variation integrates every monomial and whose `ContinuousLinearMap.mul ℝ ℝ` pairing
  integral reproduces `β`.
* `exists_full_interpolating_measure`: the same result using the standard signed-measure integral
  notation `∂<•μ`.
* `exists_full_interpolating_measure_jordan`: explicit finite positive Borel measures
  `μPlus`, `μMinus` realizing `β` via `∫ x, x^i ∂μPlus - ∫ x, x^i ∂μMinus`.
* `bivariate_full_moment_has_interpolating_measure`: bivariate full moment theorem on `ℝ × ℝ`.
* `bivariate_full_moment_has_interpolating_measure_fin2`: bivariate full moment theorem on
  `Fin 2 → ℝ`.
* `identityBivariateSeq`, `identityBivariateSeq_not_separable`,
  `not_every_bivariate_seq_separable`: concrete counterexample demonstrating that not every
  bivariate real sequence admits a rank-one factorization `u i * v j`.

## Source correspondence

* Section 3, Theorem (bivariate full moment theorem) in `main.tex`:
  `bivariate_full_moment_has_interpolating_measure` and
  `bivariate_full_moment_has_interpolating_measure_fin2`.
* Section 3, remark extending the bivariate theorem to general multi-index sequences:
  `exists_full_interpolating_measure_std`, `exists_full_interpolating_measure`, and
  `exists_full_interpolating_measure_jordan`.

## Formalization notes

* Section 3, proof of the bivariate full moment theorem: the proof asserts that any infinite
  bivariate sequence `(β i j)` can be written as `u i * v j`. This fails for general sequences, as
  witnessed by `identityBivariateSeq` (`1` on the diagonal and `0` off-diagonal) in
  `identityBivariateSeq_not_separable` and `not_every_bivariate_seq_separable`. The theorem
  itself remains true and is proved directly here without assuming separability.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Nat

namespace Papers.arxiv_2012_07258

/-! ### 1. Multi-Index Direction Tuples and Product Iterated Derivatives -/

section DirectionDerivatives

private def countDir {n d : ℕ} (σ : Fin n → Fin d) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun r : Fin n ↦ σ r = i).card

private lemma countDir_eq_sum {n d : ℕ} (σ : Fin n → Fin d) (i : Fin d) :
    countDir σ i = ∑ r : Fin n, if σ r = i then 1 else 0 := by
  rw [countDir, Finset.card_filter]

private lemma sum_finsupp_single_apply {n d : ℕ} (σ : Fin n → Fin d) (i : Fin d) :
    (∑ r : Fin n, Finsupp.single (σ r) (1 : ℕ)) i = countDir σ i := by
  rw [countDir_eq_sum]
  have hsum : ∀ s : Finset (Fin n),
      (∑ r ∈ s, Finsupp.single (σ r) (1 : ℕ)) i = ∑ r ∈ s, if σ r = i then 1 else 0 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert r s hrs ih =>
      rw [Finset.sum_insert hrs, Finset.sum_insert hrs, Finsupp.add_apply, ih,
        Finsupp.single_apply, eq_comm]
  exact hsum Finset.univ

private lemma countDir_tail_self {n d : ℕ} (σ : Fin (n + 1) → Fin d) :
    countDir σ (σ 0) = countDir (Fin.tail σ) (σ 0) + 1 := by
  rw [countDir_eq_sum, countDir_eq_sum, Fin.sum_univ_succ]
  dsimp [Fin.tail]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_comm]
  rfl

private lemma countDir_tail_of_ne {n d : ℕ} (σ : Fin (n + 1) → Fin d) {i : Fin d}
    (hi : i ≠ σ 0) : countDir σ i = countDir (Fin.tail σ) i := by
  rw [countDir_eq_sum, countDir_eq_sum, Fin.sum_univ_succ]
  dsimp [Fin.tail]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hi), zero_add]
  rfl

private lemma exists_dirSeq_of_finsupp (d : ℕ) (α : Fin d →₀ ℕ) :
    ∃ σ : Fin α.degree → Fin d,
      (∀ i : Fin d, countDir σ i = α i) ∧
      ∀ x : Fin d → ℂ, (∏ r : Fin α.degree, x (σ r)) = ∏ i : Fin d, x i ^ α i := by
  have hcard : Fintype.card (Σ i : Fin d, Fin (α i)) = α.degree := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin, ← Finsupp.degree_eq_sum]
  let e : (Σ i : Fin d, Fin (α i)) ≃ Fin α.degree := Fintype.equivFinOfCardEq hcard
  refine ⟨fun r ↦ (e.symm r).1, fun i ↦ ?_, fun x ↦ ?_⟩
  · rw [countDir_eq_sum, Fintype.sum_equiv e.symm (fun r ↦ if (e.symm r).1 = i then 1 else 0)
      (fun p ↦ if p.1 = i then 1 else 0) fun _ ↦ rfl, Fintype.sum_sigma]
    simp [apply_ite Finset.card]
  · rw [Fintype.prod_equiv e.symm (fun r ↦ x (e.symm r).1) (fun p ↦ x p.1) fun _ ↦ rfl,
      Fintype.prod_sigma]
    simp [Finset.prod_const, Fintype.card_fin]

private lemma fderiv_prod_coord_single {d : ℕ} (g : Fin d → ℝ → ℂ)
    (hg : ∀ i, Differentiable ℝ (g i)) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (y i)) x
        (EuclideanSpace.single k 1) =
      ∏ i : Fin d, if i = k then deriv (g k) (x k) else g i (x i) := by
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ ∏ i : Fin d, g i (y i)
  have hF_diff_set : ∀ s : Finset (Fin d),
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, g i (y i)) x := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      have hterm : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin d) ↦ g i (y i) * ∏ j ∈ s, g j (y j)) x :=
        ((hg i (x i)).comp x (@EuclideanSpace.proj (Fin d) ℝ _ i).differentiableAt).mul ih
      simpa [Finset.prod_insert hi] using hterm
  have hF_diff : DifferentiableAt ℝ F x := hF_diff_set Finset.univ
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
  have hchain : HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single k 1))
      (fderiv ℝ F x (EuclideanSpace.single k 1)) 0 := by
    have hfx : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • EuclideanSpace.single k 1) := by
      simpa using hF_diff.hasFDerivAt
    exact hfx.comp_hasDerivAt 0 hline
  have heq : (fun t : ℝ ↦ F (x + t • EuclideanSpace.single k 1)) =
      fun t : ℝ ↦ (∏ i ∈ Finset.univ.erase k, g i (x i)) * g k (x k + t) := by
    ext t
    simp only [F]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [EuclideanSpace.single, hik]
    · simp [EuclideanSpace.single]
  have hderiv_k : HasDerivAt (fun t : ℝ ↦ g k (x k + t)) (deriv (g k) (x k)) 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ x k + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x k)
    have hgk : HasDerivAt (g k) (deriv (g k) (x k + 0)) (x k + 0) := (hg k (x k + 0)).hasDerivAt
    simpa [Function.comp_def] using hgk.scomp (0 : ℝ) hadd
  have hdirect : HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single k 1))
      ((∏ i ∈ Finset.univ.erase k, g i (x i)) * deriv (g k) (x k)) 0 := by
    rw [heq]
    exact hderiv_k.const_mul _
  rw [hchain.unique hdirect]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i ↦ if i = k then deriv (g k) (x k) else g i (x i)) (Finset.mem_univ k),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hi).1)]

private lemma contDiff_prod_coord {d : ℕ} (g : Fin d → ℝ → ℂ)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (y i)) := by
  refine contDiff_prod fun i _ ↦ ?_
  exact (hg i).comp (@EuclideanSpace.proj (Fin d) ℝ _ i).contDiff

private lemma iteratedFDeriv_prod_coord_single {d : ℕ} (g : Fin d → ℝ → ℂ)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    ∀ (n : ℕ) (σ : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (y i)) x
          (fun r ↦ EuclideanSpace.single (σ r) 1) =
        ∏ i : Fin d, iteratedDeriv (countDir σ i) (g i) (x i)
  | 0, σ, x => by
    simp [countDir, iteratedFDeriv_zero_apply]
  | n + 1, σ, x => by
    have ih : ∀ y : EuclideanSpace ℝ (Fin d),
        iteratedFDeriv ℝ n (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (z i)) y
            (fun r ↦ EuclideanSpace.single (Fin.tail σ r) 1) =
          ∏ i : Fin d, iteratedDeriv (countDir (Fin.tail σ) i) (g i) (y i) :=
      fun y ↦ iteratedFDeriv_prod_coord_single g hg n (Fin.tail σ) y
    have hsm : ContDiff ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (y i)) :=
      contDiff_prod_coord g hg
    have hdiff_iter : DifferentiableAt ℝ
        (iteratedFDeriv ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (y i))) x :=
      (hsm.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)) x
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply hdiff_iter]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ n (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (z i)) y
          (Fin.tail fun r ↦ EuclideanSpace.single (σ r) 1)) =
        fun y : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, iteratedDeriv (countDir (Fin.tail σ) i) (g i) (y i) := by
      ext y
      exact ih y
    rw [hfun]
    have hg_tail : ∀ i : Fin d,
        Differentiable ℝ (iteratedDeriv (countDir (Fin.tail σ) i) (g i)) := fun i ↦
      (hg i).differentiable_iteratedDeriv (countDir (Fin.tail σ) i)
        (mod_cast ENat.natCast_lt_top _)
    rw [fderiv_prod_coord_single _ hg_tail x (σ 0)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i = σ 0
    · subst hi
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), countDir_tail_self, iteratedDeriv_succ]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), countDir_tail_of_ne σ hi]

private lemma iteratedDeriv_ofReal_pow_zero (k a : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ a) 0 = if k = a then (((a)! : ℕ) : ℂ) else 0 := by
  have hpow : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ a) := contDiff_id.pow a
  have hcomp : (fun t : ℝ ↦ (t : ℂ) ^ a) = Complex.ofRealCLM ∘ fun t : ℝ ↦ t ^ a := by
    ext t
    simp
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv,
    Complex.ofRealCLM.iteratedFDeriv_comp_left (hpow.contDiffAt.of_le (mod_cast le_top)) le_rfl]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    Complex.ofRealCLM_apply, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

private lemma iteratedFDeriv_monomial_single_zero {d : ℕ} (α : Fin d →₀ ℕ) (n : ℕ)
    (σ : Fin n → Fin d) :
    iteratedFDeriv ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (y i : ℂ) ^ α i) 0
        (fun r ↦ EuclideanSpace.single (σ r) 1) =
      if (∀ i : Fin d, countDir σ i = α i) then ∏ i : Fin d, (((α i)! : ℕ) : ℂ) else 0 := by
  have hg : ∀ i : Fin d, ContDiff ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ α i) := fun i ↦
    (Complex.ofRealCLM.contDiff.comp contDiff_id).pow (α i)
  rw [iteratedFDeriv_prod_coord_single _ hg n σ 0]
  simp only [PiLp.zero_apply, iteratedDeriv_ofReal_pow_zero]
  by_cases h : ∀ i : Fin d, countDir σ i = α i
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h hc)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (h i) hc)]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
    push Not at h
    rcases h with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (ite_eq_right_iff.mpr (fun hc ↦ absurd hc hi₀))

end DirectionDerivatives

/-! ### 2. Multivariate Borel Theorem with Compact Support -/

section MultivariateBorel

private noncomputable def borelBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * t) * Real.smoothTransition (2 + 2 * t)

private lemma contDiff_borelBump : ContDiff ℝ ∞ borelBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

private lemma borelBump_eq_one_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : borelBump t = 1 := by
  have h1 := abs_le.mp ht
  simp [borelBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 2 * t),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + 2 * t)]

private lemma borelBump_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : borelBump t = 0 := by
  rcases le_abs.mp ht with h | h
  · simp [borelBump, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * t ≤ 0)]
  · simp [borelBump, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + 2 * t ≤ 0)]

private noncomputable def multiBump (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, borelBump (x i)

private lemma contDiff_multiBump (d : ℕ) : ContDiff ℝ ∞ (multiBump d) := by
  refine contDiff_prod fun i _ ↦ ?_
  exact contDiff_borelBump.comp (@EuclideanSpace.proj (Fin d) ℝ _ i).contDiff

private lemma multiBump_eq_one_of_norm_lt_half {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ < 1 / 2) : multiBump d x = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ borelBump_eq_one_of_abs_le_half ?_
  exact (PiLp.norm_apply_le x i).trans hx.le

private lemma exists_coord_ge_one_of_sqrt_lt_norm {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : Real.sqrt d < ‖x‖) : ∃ i : Fin d, 1 ≤ |x i| := by
  by_contra h
  push Not at h
  have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have hi : |x i| < 1 := h i
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (x i)]
      _ = d := by simp
  have hle : ‖x‖ ≤ Real.sqrt d := Real.le_sqrt_of_sq_le hsq
  linarith

private lemma multiBump_eq_zero_of_sqrt_lt_norm {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : Real.sqrt d < ‖x‖) : multiBump d x = 0 := by
  obtain ⟨i, hi⟩ := exists_coord_ge_one_of_sqrt_lt_norm hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (borelBump_eq_zero_of_one_le_abs hi)

private lemma hasCompactSupport_multiBump (d : ℕ) : HasCompactSupport (multiBump d) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) (Real.sqrt d))
    fun x hx ↦ ?_
  by_contra hx_ball
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx_ball
  exact hx (multiBump_eq_zero_of_sqrt_lt_norm hx_ball)

private noncomputable def polyPiece (d : ℕ) (c : (Fin d →₀ ℕ) → ℂ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ α ∈ (Finsupp.finite_of_degree_eq (σ := Fin d) n).toFinset,
    c α * ∏ i : Fin d, (x i : ℂ) ^ α i

private lemma contDiff_polyPiece (d : ℕ) (c : (Fin d →₀ ℕ) → ℂ) (n : ℕ) :
    ContDiff ℝ ∞ (polyPiece d c n) := by
  refine ContDiff.sum fun α _ ↦ contDiff_const.mul ?_
  refine contDiff_prod fun i _ ↦ ?_
  exact (Complex.ofRealCLM.contDiff.comp (@EuclideanSpace.proj (Fin d) ℝ _ i).contDiff).pow (α i)

private lemma polyPiece_smul (d : ℕ) (c : (Fin d →₀ ℕ) → ℂ) (n : ℕ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    polyPiece d c n (a • x) = (a : ℂ) ^ n * polyPiece d c n x := by
  simp only [polyPiece, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : α.degree = n := (Set.Finite.mem_toFinset _).mp hα
  have hsum : (∑ i : Fin d, α i) = n := by rw [← Finsupp.degree_eq_sum, hdeg]
  have hprod : (∏ i : Fin d, ((a • x) i : ℂ) ^ α i) =
      (a : ℂ) ^ n * ∏ i : Fin d, (x i : ℂ) ^ α i := by
    calc (∏ i : Fin d, ((a • x) i : ℂ) ^ α i)
        = ∏ i : Fin d, ((a : ℂ) ^ α i * (x i : ℂ) ^ α i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [PiLp.smul_apply, smul_eq_mul, mul_pow]
      _ = (∏ i : Fin d, (a : ℂ) ^ α i) * ∏ i : Fin d, (x i : ℂ) ^ α i :=
          Finset.prod_mul_distrib
      _ = (a : ℂ) ^ (∑ i : Fin d, α i) * ∏ i : Fin d, (x i : ℂ) ^ α i := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (a : ℂ) ^ n * ∏ i : Fin d, (x i : ℂ) ^ α i := by rw [hsum]
  rw [hprod]
  ring

private noncomputable def baseTerm (d : ℕ) (c : (Fin d →₀ ℕ) → ℂ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  polyPiece d c n x * (multiBump d x : ℂ)

private lemma contDiff_baseTerm (d : ℕ) (c : (Fin d →₀ ℕ) → ℂ) (n : ℕ) :
    ContDiff ℝ ∞ (baseTerm d c n) :=
  (contDiff_polyPiece d c n).mul (Complex.ofRealCLM.contDiff.comp (contDiff_multiBump d))

private lemma hasCompactSupport_baseTerm (d : ℕ) (c : (Fin d →₀ ℕ) → ℂ) (n : ℕ) :
    HasCompactSupport (baseTerm d c n) := by
  have hcomp : HasCompactSupport (fun x ↦ (multiBump d x : ℂ)) :=
    (hasCompactSupport_multiBump d).comp_left Complex.ofReal_zero
  exact hcomp.mul_left

private lemma exists_bound_baseTerm (d : ℕ) (c : (Fin d →₀ ℕ) → ℂ) (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j < n, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ j (baseTerm d c n) x‖ ≤ M := by
  have hsingle : ∀ j : ℕ, ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ j (baseTerm d c n) x‖ ≤ M₀ := fun j ↦ by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖iteratedFDeriv ℝ j (baseTerm d c n) x‖
    have hg_cont : Continuous g :=
      ((contDiff_baseTerm d c n).continuous_iteratedFDeriv (by simp)).norm
    have hg_supp : HasCompactSupport g :=
      ((hasCompactSupport_baseTerm d c n).iteratedFDeriv j).norm
    obtain ⟨x₀, hx₀⟩ := hg_cont.exists_forall_ge_of_hasCompactSupport hg_supp
    exact ⟨g x₀, norm_nonneg _, hx₀⟩
  choose M₀ hM₀_nonneg hM₀ using hsingle
  refine ⟨1 + ∑ j ∈ Finset.range n, M₀ j, ?_, fun j hj x ↦ ?_⟩
  · linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range n) ↦ hM₀_nonneg j]
  · have hle : M₀ j ≤ ∑ i ∈ Finset.range n, M₀ i :=
      Finset.single_le_sum (fun i _ ↦ hM₀_nonneg i) (Finset.mem_range.mpr hj)
    linarith [hM₀ j x]

private noncomputable def scaledTerm (d : ℕ) (c : (Fin d →₀ ℕ) → ℂ) (n : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  polyPiece d c n x * (multiBump d (ε⁻¹ • x) : ℂ)

private lemma contDiff_scaledTerm (d : ℕ) (c : (Fin d →₀ ℕ) → ℂ) (n : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (scaledTerm d c n ε) :=
  (contDiff_polyPiece d c n).mul
    (Complex.ofRealCLM.contDiff.comp ((contDiff_multiBump d).comp (contDiff_id.const_smul ε⁻¹)))

private lemma scaledTerm_eq_smul_baseTerm {d : ℕ} {c : (Fin d →₀ ℕ) → ℂ} {n : ℕ} {ε : ℝ}
    (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    scaledTerm d c n ε x = (ε ^ n : ℝ) • baseTerm d c n (ε⁻¹ • x) := by
  calc scaledTerm d c n ε x
      = ((ε : ℂ) ^ n * ((ε⁻¹ : ℂ) ^ n * polyPiece d c n x)) *
          (multiBump d (ε⁻¹ • x) : ℂ) := by
        rw [← mul_assoc ((ε : ℂ) ^ n), ← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hε),
          one_pow, one_mul]
        rfl
    _ = (ε ^ n : ℝ) • baseTerm d c n (ε⁻¹ • x) := by
        simp [baseTerm, polyPiece_smul, Complex.real_smul, mul_assoc]

private lemma norm_iteratedFDeriv_scaledTerm_le {d : ℕ} {c : (Fin d →₀ ℕ) → ℂ} {n j : ℕ}
    {M ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ j (baseTerm d c n) x‖ ≤ M)
    (hj : j < n) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j (scaledTerm d c n ε) x‖ ≤ ε * M := by
  have hfun : scaledTerm d c n ε = fun y ↦ (ε ^ n : ℝ) • baseTerm d c n (ε⁻¹ • y) :=
    funext (scaledTerm_eq_smul_baseTerm hε0.ne')
  have hsm : ContDiff ℝ j (fun y ↦ baseTerm d c n (ε⁻¹ • y)) :=
    ((contDiff_baseTerm d c n).of_le (mod_cast le_top)).comp (contDiff_id.const_smul ε⁻¹)
  rw [hfun, iteratedFDeriv_const_smul_apply' hsm.contDiffAt,
    iteratedFDeriv_comp_const_smul ε⁻¹ ((contDiff_baseTerm d c n).of_le (mod_cast le_top))]
  simp only [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hε0, abs_of_pos (inv_pos.mpr hε0)]
  have hpow : ε ^ n * (ε⁻¹) ^ j ≤ ε := by
    calc ε ^ n * (ε⁻¹) ^ j
        = ε ^ (n - j) := by
          rw [inv_pow, show ε ^ n = ε ^ (n - j) * ε ^ j by
            rw [← pow_add, Nat.sub_add_cancel hj.le], mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero j hε0.ne'), mul_one]
      _ ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 (by omega)
      _ = ε := pow_one ε
  calc ε ^ n * ((ε⁻¹) ^ j * ‖iteratedFDeriv ℝ j (baseTerm d c n) (ε⁻¹ • x)‖)
      = (ε ^ n * (ε⁻¹) ^ j) * ‖iteratedFDeriv ℝ j (baseTerm d c n) (ε⁻¹ • x)‖ := by ring
    _ ≤ ε * M := mul_le_mul hpow (hM (ε⁻¹ • x)) (norm_nonneg _) hε0.le

private lemma scaledTerm_eq_polyPiece_nhds {d : ℕ} {c : (Fin d →₀ ℕ) → ℂ} {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) :
    scaledTerm d c n ε =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))] polyPiece d c n := by
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (half_pos hε)] with x hx
  have hx' : ‖ε⁻¹ • x‖ < 1 / 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    calc ε⁻¹ * ‖x‖ < ε⁻¹ * (ε / 2) := mul_lt_mul_of_pos_left hx (inv_pos.mpr hε)
      _ = 1 / 2 := by field_simp [hε.ne']
  simp [scaledTerm, multiBump_eq_one_of_norm_lt_half hx']

private lemma iteratedFDeriv_polyPiece_single_zero {d : ℕ} (c : (Fin d →₀ ℕ) → ℂ) (k n : ℕ)
    (σ : Fin k → Fin d) :
    iteratedFDeriv ℝ k (polyPiece d c n) 0 (fun r ↦ EuclideanSpace.single (σ r) 1) =
      if (∑ r : Fin k, Finsupp.single (σ r) (1 : ℕ)).degree = n then
        c (∑ r : Fin k, Finsupp.single (σ r) (1 : ℕ)) *
          ∏ i : Fin d, ((((∑ r : Fin k, Finsupp.single (σ r) (1 : ℕ)) i)! : ℕ) : ℂ)
      else 0 := by
  let α₀ : Fin d →₀ ℕ := ∑ r : Fin k, Finsupp.single (σ r) 1
  have hsm_term : ∀ α : Fin d →₀ ℕ, ContDiffAt ℝ k
      (fun x : EuclideanSpace ℝ (Fin d) ↦ c α * ∏ i : Fin d, (x i : ℂ) ^ α i) 0 := fun α ↦ by
    refine contDiffAt_const.mul ?_
    have hcd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (x i : ℂ) ^ α i) := by
      refine contDiff_prod fun i _ ↦ ?_
      exact (Complex.ofRealCLM.contDiff.comp (@EuclideanSpace.proj (Fin d) ℝ _ i).contDiff).pow
        (α i)
    exact hcd.contDiffAt.of_le (mod_cast le_top)
  change iteratedFDeriv ℝ k
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ α ∈ (Finsupp.finite_of_degree_eq (σ := Fin d) n).toFinset,
          c α * ∏ i : Fin d, (x i : ℂ) ^ α i) 0
      (fun r ↦ EuclideanSpace.single (σ r) 1) = _
  rw [iteratedFDeriv_fun_sum_apply fun α _ ↦ hsm_term α]
  simp only [sum_apply]
  have hterm : ∀ α : Fin d →₀ ℕ,
      iteratedFDeriv ℝ k (fun x : EuclideanSpace ℝ (Fin d) ↦ c α * ∏ i : Fin d, (x i : ℂ) ^ α i) 0
          (fun r ↦ EuclideanSpace.single (σ r) 1) =
        if α = α₀ then c α₀ * ∏ i : Fin d, (((α₀ i)! : ℕ) : ℂ) else 0 := fun α ↦ by
    have hsm_mono : ContDiffAt ℝ k
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (x i : ℂ) ^ α i) 0 := by
      have hcd : ContDiff ℝ ∞
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (x i : ℂ) ^ α i) := by
        refine contDiff_prod fun i _ ↦ ?_
        exact (Complex.ofRealCLM.contDiff.comp (@EuclideanSpace.proj (Fin d) ℝ _ i).contDiff).pow
          (α i)
      exact hcd.contDiffAt.of_le (mod_cast le_top)
    have hcmul :
        (fun x : EuclideanSpace ℝ (Fin d) ↦ c α * ∏ i : Fin d, (x i : ℂ) ^ α i) =
          c α • fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (x i : ℂ) ^ α i := rfl
    rw [hcmul, iteratedFDeriv_const_smul_apply hsm_mono, smul_apply,
      smul_eq_mul, iteratedFDeriv_monomial_single_zero]
    have hiff : (∀ i : Fin d, countDir σ i = α i) ↔ α = α₀ := by
      rw [Finsupp.ext_iff]
      refine ⟨fun h i ↦ (h i).symm.trans (sum_finsupp_single_apply σ i).symm,
        fun h i ↦ (sum_finsupp_single_apply σ i).symm.trans (h i).symm⟩
    simp only [hiff]
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rfl

/-- **Multivariate Borel theorem with compact support**: for every `d : ℕ` and every multi-index
sequence `a : (Fin d →₀ ℕ) → ℂ`, there exists a smooth compactly supported function
`f : EuclideanSpace ℝ (Fin d) → ℂ` whose iterated directional derivatives at `0` along standard
basis vectors realize `a`. -/
theorem exists_contDiff_compactSupport_borel (d : ℕ) (a : (Fin d →₀ ℕ) → ℂ) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℂ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        ∀ (n : ℕ) (σ : Fin n → Fin d),
          iteratedFDeriv ℝ n f 0 (fun r ↦ EuclideanSpace.single (σ r) 1) =
            a (∑ r : Fin n, Finsupp.single (σ r) 1) := by
  let c : (Fin d →₀ ℕ) → ℂ := fun α ↦ a α / ∏ i : Fin d, (((α i)! : ℕ) : ℂ)
  choose M hM1 hM using fun n ↦ exists_bound_baseTerm d c n
  let ε : ℕ → ℝ := fun n ↦ ((2 : ℝ) ^ n * M n)⁻¹
  have hden_ge : ∀ n : ℕ, 1 ≤ (2 : ℝ) ^ n * M n := fun n ↦
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (hM1 n)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by linarith [hden_ge n])
  have hε_le : ∀ n : ℕ, ε n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (hden_ge n)
  let term : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n x ↦ scaledTerm d c n (ε n) x
  have hterm_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (term n) := fun n ↦
    contDiff_scaledTerm d c n (ε n)
  have hterm_bound : ∀ j n : ℕ, j < n → ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ j (term n) x‖ ≤ (1 / 2 : ℝ) ^ n := fun j n hjn x ↦ by
    refine (norm_iteratedFDeriv_scaledTerm_le (hε_pos n) (hε_le n) (hM n j hjn) hjn x).trans ?_
    have hMpos : 0 < M n := by linarith [hM1 n]
    rw [show ε n = ((2 : ℝ) ^ n * M n)⁻¹ from rfl, one_div, inv_pow,
      mul_comm ((2 : ℝ) ^ n) (M n), mul_inv_rev, mul_assoc, inv_mul_cancel₀ hMpos.ne', mul_one]
  have hsum_geom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑' n : ℕ, term n x
  have hf_smooth : ContDiff ℝ ∞ f := by
    refine contDiff_tsum_of_eventually hterm_smooth (fun _ _ ↦ hsum_geom) fun j _ ↦ ?_
    rw [Filter.eventually_cofinite]
    exact (Set.finite_le_nat j).subset fun n hn ↦ by
      by_contra hlt
      exact hn (hterm_bound j n (not_le.mp hlt))
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d)) fun x hx ↦ ?_
    by_contra hx_ball
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx_ball
    have hterm_zero : ∀ n : ℕ, term n x = 0 := fun n ↦ by
      have hnorm : Real.sqrt d < ‖(ε n)⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hε_pos n))]
        have h1 : 1 ≤ (ε n)⁻¹ := one_le_inv₀ (hε_pos n) |>.mpr (hε_le n)
        have hsqrt : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
        nlinarith
      simp [term, scaledTerm, multiBump_eq_zero_of_sqrt_lt_norm hnorm]
    exact hx (by simp [f, hterm_zero])
  refine ⟨f, hf_smooth, hf_supp, fun k σ ↦ ?_⟩
  let tail : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑' n : ℕ, term (n + (k + 1)) x
  have hsplit : f = (fun x ↦ ∑ n ∈ Finset.range (k + 1), term n x) + tail := by
    ext x
    have hsumm : Summable fun n : ℕ ↦ term n x := by
      refine Summable.of_norm_bounded_eventually hsum_geom ?_
      rw [Filter.eventually_cofinite]
      exact (Set.finite_le_nat 0).subset fun n hn ↦ by
        by_contra hlt
        exact hn (by simpa using hterm_bound 0 n (not_le.mp hlt) x)
    exact (hsumm.sum_add_tsum_nat_add (k + 1)).symm
  have htail_smooth : ContDiff ℝ ∞ tail := by
    refine contDiff_tsum_of_eventually (fun n ↦ hterm_smooth (n + (k + 1)))
      (fun _ _ ↦ hsum_geom.comp_injective (add_left_injective (k + 1))) fun j _ ↦ ?_
    rw [Filter.eventually_cofinite]
    exact (Set.finite_le_nat j).subset fun n hn ↦ by
      by_contra hlt
      exact hn (hterm_bound j (n + (k + 1)) (by have : j < n := not_le.mp hlt; omega))
  let m : Fin k → EuclideanSpace ℝ (Fin d) := fun r ↦ EuclideanSpace.single (σ r) 1
  have hterm_zero_deriv : ∀ n : ℕ,
      iteratedFDeriv ℝ k (term n) 0 m =
        if (∑ r : Fin k, Finsupp.single (σ r) (1 : ℕ)).degree = n then
          c (∑ r : Fin k, Finsupp.single (σ r) (1 : ℕ)) *
            ∏ i : Fin d, ((((∑ r : Fin k, Finsupp.single (σ r) (1 : ℕ)) i)! : ℕ) : ℂ)
        else 0 := fun n ↦ by
    have hev := scaledTerm_eq_polyPiece_nhds (c := c) (n := n) (hε_pos n)
    have hfev : iteratedFDeriv ℝ k (term n) 0 = iteratedFDeriv ℝ k (polyPiece d c n) 0 :=
      (hev.iteratedFDeriv ℝ k).eq_of_nhds
    rw [hfev]
    exact iteratedFDeriv_polyPiece_single_zero c k n σ
  have hdeg_eq : (∑ r : Fin k, Finsupp.single (σ r) (1 : ℕ)).degree = k := by
    rw [Finsupp.degree_eq_sum]
    simp_rw [sum_finsupp_single_apply, countDir_eq_sum]
    rw [Finset.sum_comm]
    simp
  have htail_deriv : iteratedFDeriv ℝ k tail 0 m = 0 := by
    have hfd := iteratedFDeriv_tsum (f := fun n x ↦ term (n + (k + 1)) x) (N := (k : ℕ∞))
      (v := fun _ n ↦ (1 / 2 : ℝ) ^ (n + (k + 1)))
      (fun n ↦ (hterm_smooth (n + (k + 1))).of_le (mod_cast le_top))
      (fun _ _ ↦ hsum_geom.comp_injective (add_left_injective (k + 1)))
      (fun j n x hj ↦ hterm_bound j (n + (k + 1))
        (by have := WithTop.coe_le_coe.mp hj; omega) x)
      (k := k) le_rfl
    have hEval : iteratedFDeriv ℝ k tail 0 m =
        ∑' n : ℕ, iteratedFDeriv ℝ k (term (n + (k + 1))) 0 m := by
      rw [hfd]
      let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℂ m
      exact ev.map_tsum (.of_norm_bounded
        (hsum_geom.comp_injective (add_left_injective (k + 1))) fun n ↦
          hterm_bound k (n + (k + 1)) (by omega) 0)
    have hzero : ∀ n : ℕ, iteratedFDeriv ℝ k (term (n + (k + 1))) 0 m = 0 := fun n ↦ by
      rw [hterm_zero_deriv (n + (k + 1)), hdeg_eq, ite_eq_right_iff.mpr (by intro h; omega)]
    simp [hEval, hzero]
  rw [hsplit, iteratedFDeriv_add_apply
    ((ContDiff.sum fun n _ ↦ hterm_smooth n).of_le (mod_cast le_top)).contDiffAt
    (htail_smooth.of_le (mod_cast le_top)).contDiffAt]
  change (iteratedFDeriv ℝ k (fun x ↦ ∑ n ∈ Finset.range (k + 1), term n x) 0 m) +
      iteratedFDeriv ℝ k tail 0 m = _
  rw [htail_deriv, add_zero, iteratedFDeriv_fun_sum_apply
    fun n _ ↦ (hterm_smooth n).contDiffAt.of_le (mod_cast le_top)]
  simp only [sum_apply, hterm_zero_deriv, hdeg_eq]
  rw [Finset.sum_ite_eq (Finset.range (k + 1)) k,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h)]
  have hprod_ne :
      (∏ i : Fin d, ((((∑ r : Fin k, Finsupp.single (σ r) (1 : ℕ)) i)! : ℕ) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [c]
  exact div_mul_cancel₀ _ hprod_ne

end MultivariateBorel

/-! ### 3. Schwartz Fourier Moment Realization -/

section SchwartzMoments

open LineDeriv
open scoped SchwartzMap

private lemma hasTemperateGrowth_prod_inner {d n : ℕ} (m : Fin n → EuclideanSpace ℝ (Fin d)) :
    Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ r : Fin n, inner ℝ x (m r)) := by
  induction n with
  | zero =>
    simp [Function.HasTemperateGrowth.const (1 : ℝ)]
  | succ n ih =>
    have h0 : Function.HasTemperateGrowth
        (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x (m 0)) :=
      Function.hasTemperateGrowth_inner_left (m 0)
    have htail : Function.HasTemperateGrowth
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ r : Fin n, inner ℝ x (Fin.tail m r)) :=
      ih (Fin.tail m)
    simpa [Fin.prod_univ_succ, Fin.tail] using h0.fun_mul htail

private lemma iteratedLineDerivOp_fourier_eq {d : ℕ} :
    ∀ (n : ℕ) (m : Fin n → EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      ∂^{m} (𝓕 f) = (-(2 * Real.pi * Complex.I)) ^ n •
        𝓕 (SchwartzMap.smulLeftCLM ℂ
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ r : Fin n, inner ℝ x (m r)) f)
  | 0, m, f => by
    rw [iteratedLineDerivOp_fin_zero, pow_zero, one_smul]
    congr 2
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_prod_inner m)]
    simp
  | n + 1, m, f => by
    have ih := iteratedLineDerivOp_fourier_eq n (Fin.tail m) f
    rw [iteratedLineDerivOp_succ_left, ih, lineDerivOp_smul, SchwartzMap.lineDerivOp_fourier_eq,
      FourierTransform.fourier_smul, smul_smul, ← pow_succ]
    congr 2
    rw [SchwartzMap.smulLeftCLM_smulLeftCLM_apply
      (Function.hasTemperateGrowth_inner_left (m 0))
      (hasTemperateGrowth_prod_inner (Fin.tail m))]
    ext x
    simp only [Fin.prod_univ_succ, Fin.tail]
    rfl

private lemma fourier_apply_zero_eq_integral {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (𝓕 f) 0 = ∫ x : EuclideanSpace ℝ (Fin d), f x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp

private lemma exists_schwartz_real_moments (d : ℕ) (β : (Fin d →₀ ℕ) → ℝ) :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ), ∀ α : Fin d →₀ ℕ,
      ∫ x : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, x i ^ α i) * g x = β α := by
  let a : (Fin d →₀ ℕ) → ℂ := fun α ↦ (-(2 * Real.pi * Complex.I)) ^ α.degree * (β α : ℂ)
  obtain ⟨Φ_fun, hΦ_smooth, hΦ_supp, hΦ_deriv⟩ := exists_contDiff_compactSupport_borel d a
  let Φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hΦ_supp.toSchwartzMap hΦ_smooth
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ Φ
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := Ψ.postcompCLM Complex.reCLM
  refine ⟨g, fun α ↦ ?_⟩
  obtain ⟨σ, hσ_count, hσ_prod⟩ := exists_dirSeq_of_finsupp d α
  let m : Fin α.degree → EuclideanSpace ℝ (Fin d) := fun r ↦ EuclideanSpace.single (σ r) 1
  have hsum_single : (∑ r : Fin α.degree, Finsupp.single (σ r) (1 : ℕ)) = α := by
    ext i
    rw [sum_finsupp_single_apply, hσ_count i]
  have hleft : (∂^{m} (𝓕 Ψ)) 0 = (-(2 * Real.pi * Complex.I)) ^ α.degree * (β α : ℂ) := by
    have hinv : 𝓕 Ψ = Φ := FourierTransform.fourier_fourierInv_eq Φ
    rw [hinv, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ α.degree Φ_fun 0 m = _
    rw [hΦ_deriv α.degree σ, hsum_single]
  have hright : (∂^{m} (𝓕 Ψ)) 0 =
      (-(2 * Real.pi * Complex.I)) ^ α.degree *
        ∫ x : EuclideanSpace ℝ (Fin d), ((∏ i : Fin d, x i ^ α i : ℝ) : ℂ) * Ψ x := by
    rw [iteratedLineDerivOp_fourier_eq α.degree m Ψ]
    simp only [smul_apply, smul_eq_mul, fourier_apply_zero_eq_integral]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_prod_inner m)]
    have hinner : (∏ r : Fin α.degree, inner ℝ x (m r)) = ∏ i : Fin d, x i ^ α i := by
      have hcast : (∏ r : Fin α.degree, (inner ℝ x (m r) : ℂ)) =
          ∏ i : Fin d, (x i : ℂ) ^ α i := by
        calc (∏ r : Fin α.degree, (inner ℝ x (m r) : ℂ))
            = ∏ r : Fin α.degree, (x (σ r) : ℂ) := by
              refine Finset.prod_congr rfl fun r _ ↦ ?_
              simp [m, EuclideanSpace.inner_single_right]
          _ = ∏ i : Fin d, (x i : ℂ) ^ α i := hσ_prod (fun i ↦ (x i : ℂ))
      exact_mod_cast hcast
    rw [Complex.real_smul, hinner]
  have hne : (-(2 * Real.pi * Complex.I)) ^ α.degree ≠ 0 := by
    refine pow_ne_zero _ (neg_ne_zero.mpr ?_)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hint_complex :
      ∫ x : EuclideanSpace ℝ (Fin d), ((∏ i : Fin d, x i ^ α i : ℝ) : ℂ) * Ψ x = (β α : ℂ) :=
    mul_left_cancel₀ hne (hright.symm.trans hleft)
  have hprod_tg : Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, x i ^ α i) := by
    have : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, x i ^ α i) =
        fun x ↦ ∏ r : Fin α.degree, inner ℝ x (m r) := by
      ext x
      have hcast : (∏ r : Fin α.degree, (inner ℝ x (m r) : ℂ)) =
          ∏ i : Fin d, (x i : ℂ) ^ α i := by
        calc (∏ r : Fin α.degree, (inner ℝ x (m r) : ℂ))
            = ∏ r : Fin α.degree, (x (σ r) : ℂ) := by
              refine Finset.prod_congr rfl fun r _ ↦ ?_
              simp [m, EuclideanSpace.inner_single_right]
          _ = ∏ i : Fin d, (x i : ℂ) ^ α i := hσ_prod (fun i ↦ (x i : ℂ))
      exact_mod_cast hcast.symm
    rw [this]
    exact hasTemperateGrowth_prod_inner m
  have hint_integrable : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((∏ i : Fin d, x i ^ α i : ℝ) : ℂ) * Ψ x) volume := by
    have hsch := (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∏ i : Fin d, x i ^ α i) Ψ).integrable (μ := volume)
    refine hsch.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [SchwartzMap.smulLeftCLM_apply_apply hprod_tg, Complex.real_smul]
  have hre := Complex.reCLM.integral_comp_comm hint_integrable
  have hre_lhs : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.reCLM (((∏ i : Fin d, x i ^ α i : ℝ) : ℂ) * Ψ x)) =
      fun x ↦ (∏ i : Fin d, x i ^ α i) * g x := by
    ext x
    simp only [g, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hre_lhs, hre, hint_complex]
  simp

end SchwartzMoments

/-! ### 4. Full Multi-Index and Bivariate Moment Theorems -/

section FullMomentTheorems

private lemma integrable_totalVariation_withDensityᵥ {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {g f : α → ℝ} (hg : Integrable g ν)
    (hfm : AEStronglyMeasurable f ν) (hfg : Integrable (fun x ↦ f x * g x) ν) :
    Integrable f (SignedMeasure.totalVariation (ν.withDensityᵥ g)) := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hg]
  rw [integrable_withDensity_iff_integrable_smul₀' hg.aemeasurable.eNorm
    (Filter.Eventually.of_forall fun _ ↦ eNorm_lt_top)]
  have hnorm : (fun x ↦ (‖g x‖ₑ).toReal • f x) = fun x ↦ |g x| * f x := by
    ext x
    simp [Real.norm_eq_abs, smul_eq_mul]
  rw [hnorm]
  refine ⟨(continuous_abs.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul hfm, ?_⟩
  have hfin : HasFiniteIntegral (fun x ↦ f x * g x) ν := hfg.hasFiniteIntegral
  refine hfin.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [abs_abs, mul_comm]

private lemma integral_withDensityᵥ_real {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {g f : α → ℝ} (hg : Integrable g ν)
    (hfm : AEStronglyMeasurable f ν) (hfg : Integrable (fun x ↦ f x * g x) ν) :
    ∫ᵛ x, f x ∂<•(ν.withDensityᵥ g) = ∫ x, f x * g x ∂ν := by
  let gPos : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  let gNeg : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (-g x)
  have : IsFiniteMeasure (ν.withDensity gPos) := isFiniteMeasure_withDensity_ofReal hg.2
  have : IsFiniteMeasure (ν.withDensity gNeg) := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hsplit : ν.withDensityᵥ g =
      (ν.withDensity gPos).toSignedMeasure - (ν.withDensity gNeg).toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg
  have htv : Integrable f (SignedMeasure.totalVariation (ν.withDensityᵥ g)) :=
    integrable_totalVariation_withDensityᵥ hg hfm hfg
  have hpos_le : ν.withDensity gPos ≤ SignedMeasure.totalVariation (ν.withDensityᵥ g) := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hg]
    refine withDensity_mono (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [gPos]
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (g x))
  have hneg_le : ν.withDensity gNeg ≤ SignedMeasure.totalVariation (ν.withDensityᵥ g) := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hg]
    refine withDensity_mono (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [gNeg]
    rw [Real.eNorm_eq_ofReal_abs, ← abs_neg]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (-g x))
  have hint_pos : (ν.withDensity gPos).toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact htv.mono_measure hpos_le
  have hint_neg : (ν.withDensity gNeg).toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact htv.mono_measure hneg_le
  have hgPos_eq : gPos = fun x ↦ ENNReal.ofReal (g x) := rfl
  have hgNeg_eq : gNeg = fun x ↦ ENNReal.ofReal ((-g) x) := rfl
  rw [hsplit, VectorMeasure.integral_sub_vectorMeasure hint_pos hint_neg,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    hgPos_eq, hgNeg_eq,
    integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hg.neg.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint_pos_real : Integrable (fun x ↦ (ENNReal.ofReal (g x)).toReal • f x) ν :=
    (integrable_withDensity_iff_integrable_smul₀' hg.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
      (htv.mono_measure hpos_le)
  have hint_neg_real : Integrable (fun x ↦ (ENNReal.ofReal ((-g) x)).toReal • f x) ν :=
    (integrable_withDensity_iff_integrable_smul₀' hg.neg.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
      (htv.mono_measure hneg_le)
  rw [← integral_sub hint_pos_real hint_neg_real]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.neg_apply, ENNReal.toReal_ofReal', smul_eq_mul]
  rcases le_total 0 (g x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring

private lemma clm_mul_eq_lsmul_flip :
    ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip :=
  DFunLike.ext _ _ fun x ↦ DFunLike.ext _ _ fun y ↦ mul_comm x y

private lemma exists_full_interpolating_density (d : ℕ) (β : (Fin d →₀ ℕ) → ℝ) :
    ∃ g : (Fin d → ℝ) → ℝ, Integrable g volume ∧
      ∀ α : Fin d →₀ ℕ,
        Integrable (fun x : Fin d → ℝ ↦ (∏ k : Fin d, x k ^ α k) * g x) volume ∧
        ∫ x : Fin d → ℝ, (∏ k : Fin d, x k ^ α k) * g x = β α := by
  obtain ⟨gE, hgE⟩ := exists_schwartz_real_moments d β
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  let g : (Fin d → ℝ) → ℝ := fun x ↦ gE (e x)
  have hg_int : Integrable g volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding (g := fun y ↦ gE y)).mpr gE.integrable
  refine ⟨g, hg_int, fun α ↦ ?_⟩
  let P_E : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∏ k : Fin d, y k ^ α k
  have hP_tg : Function.HasTemperateGrowth P_E := by
    have heq : P_E = ∏ k : Fin d, fun y : EuclideanSpace ℝ (Fin d) ↦ y k ^ α k := by
      ext y
      simp [P_E]
    rw [heq]
    refine Finset.prod_induction (fun k (y : EuclideanSpace ℝ (Fin d)) ↦ y k ^ α k)
      (fun f ↦ f.HasTemperateGrowth) (fun f₁ f₂ hf₁ hf₂ ↦ hf₁.fun_mul hf₂)
      (Function.HasTemperateGrowth.const 1) fun k _ ↦ ?_
    exact (@EuclideanSpace.proj (Fin d) ℝ _ k).hasTemperateGrowth.fun_pow (α k)
  have hE_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ P_E y * gE y) volume := by
    have hsch := (SchwartzMap.smulLeftCLM ℝ P_E gE).integrable (μ := volume)
    refine hsch.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [SchwartzMap.smulLeftCLM_apply_apply hP_tg, smul_eq_mul]
  have hcomp_eq : (fun x : Fin d → ℝ ↦ (∏ k : Fin d, x k ^ α k) * g x) =
      fun x ↦ (fun y : EuclideanSpace ℝ (Fin d) ↦ P_E y * gE y) (e x) := by
    ext x
    simp [P_E, g, e]
  rw [hcomp_eq]
  refine ⟨?_, ?_⟩
  · exact (hmp.integrable_comp_emb e.measurableEmbedding (g := fun y ↦ P_E y * gE y)).mpr hE_int
  · rw [hmp.integral_comp e.measurableEmbedding (fun y ↦ P_E y * gE y)]
    exact hgE α

/-- **Full multi-index moment theorem** (with `ContinuousLinearMap.mul ℝ ℝ` pairing): for every
dimension `d : ℕ` and every multi-index sequence `β : (Fin d →₀ ℕ) → ℝ`, there exists a signed
Borel measure `μ : SignedMeasure (Fin d → ℝ)` whose total variation integrates every monomial and
whose integral reproduces `β`. -/
theorem exists_full_interpolating_measure_std (d : ℕ) (β : (Fin d →₀ ℕ) → ℝ) :
    ∃ μ : MeasureTheory.SignedMeasure (Fin d → ℝ),
      (∀ i : Fin d →₀ ℕ,
        MeasureTheory.Integrable (fun x : Fin d → ℝ ↦ ∏ k : Fin d, x k ^ i k) μ.totalVariation) ∧
      ∀ i : Fin d →₀ ℕ,
        ∫ᵛ x : Fin d → ℝ, (∏ k : Fin d, x k ^ i k) ∂[ContinuousLinearMap.mul ℝ ℝ; μ] = β i := by
  obtain ⟨g, hg_int, hg⟩ := exists_full_interpolating_density d β
  refine ⟨volume.withDensityᵥ g, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hm : Continuous fun x : Fin d → ℝ ↦ ∏ k : Fin d, x k ^ i k := by fun_prop
    exact integrable_totalVariation_withDensityᵥ hg_int hm.aestronglyMeasurable (hg i).1
  · have hm : Continuous fun x : Fin d → ℝ ↦ ∏ k : Fin d, x k ^ i k := by fun_prop
    rw [clm_mul_eq_lsmul_flip, integral_withDensityᵥ_real hg_int hm.aestronglyMeasurable (hg i).1]
    exact (hg i).2

/-- **Full multi-index moment theorem** (with standard signed-measure integral notation `∂<•μ`):
for every dimension `d : ℕ` and every multi-index sequence `β : (Fin d →₀ ℕ) → ℝ`, there exists
a signed Borel measure `μ : SignedMeasure (Fin d → ℝ)` whose total variation integrates every
monomial and whose `∂<•μ` integral reproduces `β`. -/
theorem exists_full_interpolating_measure (d : ℕ) (β : (Fin d →₀ ℕ) → ℝ) :
    ∃ μ : MeasureTheory.SignedMeasure (Fin d → ℝ),
      (∀ i : Fin d →₀ ℕ,
        MeasureTheory.Integrable (fun x : Fin d → ℝ ↦ ∏ k : Fin d, x k ^ i k) μ.totalVariation) ∧
      ∀ i : Fin d →₀ ℕ,
        ∫ᵛ x : Fin d → ℝ, (∏ k : Fin d, x k ^ i k) ∂<•μ = β i := by
  obtain ⟨μ, hμ_int, hμ_eq⟩ := exists_full_interpolating_measure_std d β
  refine ⟨μ, hμ_int, fun i ↦ ?_⟩
  rw [← clm_mul_eq_lsmul_flip]
  exact hμ_eq i

/-- **Full multi-index moment theorem (Jordan decomposition form)**: for every `d : ℕ` and
`β : (Fin d →₀ ℕ) → ℝ`, there exist finite positive Borel measures `μPlus`, `μMinus` on
`Fin d → ℝ` such that every monomial is integrable with respect to both `μPlus` and `μMinus`, and
`∫ x, (∏ k, x k ^ i k) ∂μPlus - ∫ x, (∏ k, x k ^ i k) ∂μMinus = β i`. -/
theorem exists_full_interpolating_measure_jordan (d : ℕ) (β : (Fin d →₀ ℕ) → ℝ) :
    ∃ (μPlus μMinus : MeasureTheory.Measure (Fin d → ℝ)),
      IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
      (∀ i : Fin d →₀ ℕ,
        MeasureTheory.Integrable (fun x : Fin d → ℝ ↦ ∏ k : Fin d, x k ^ i k) μPlus ∧
        MeasureTheory.Integrable (fun x : Fin d → ℝ ↦ ∏ k : Fin d, x k ^ i k) μMinus) ∧
      ∀ i : Fin d →₀ ℕ,
        (∫ x : Fin d → ℝ, (∏ k : Fin d, x k ^ i k) ∂μPlus) -
          (∫ x : Fin d → ℝ, (∏ k : Fin d, x k ^ i k) ∂μMinus) = β i := by
  obtain ⟨μ, hμ_int, hμ_eq⟩ := exists_full_interpolating_measure d β
  let μPlus := μ.toJordanDecomposition.posPart
  let μMinus := μ.toJordanDecomposition.negPart
  have hpos_le : μPlus ≤ μ.totalVariation := by
    rw [SignedMeasure.totalVariation]
    exact Measure.le_add_right le_rfl
  have hneg_le : μMinus ≤ μ.totalVariation := by
    rw [SignedMeasure.totalVariation]
    exact Measure.le_add_left le_rfl
  refine ⟨μPlus, μMinus, inferInstance, inferInstance, fun i ↦
    ⟨(hμ_int i).mono_measure hpos_le, (hμ_int i).mono_measure hneg_le⟩, fun i ↦ ?_⟩
  have hsplit : μ = μPlus.toSignedMeasure - μMinus.toSignedMeasure :=
    μ.toSignedMeasure_toJordanDecomposition.symm
  have hp : μPlus.toSignedMeasure.Integrable (fun x : Fin d → ℝ ↦ ∏ k : Fin d, x k ^ i k) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact (hμ_int i).mono_measure hpos_le
  have hm : μMinus.toSignedMeasure.Integrable (fun x : Fin d → ℝ ↦ ∏ k : Fin d, x k ^ i k) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact (hμ_int i).mono_measure hneg_le
  calc (∫ x : Fin d → ℝ, (∏ k : Fin d, x k ^ i k) ∂μPlus) -
        (∫ x : Fin d → ℝ, (∏ k : Fin d, x k ^ i k) ∂μMinus)
      = (∫ᵛ x : Fin d → ℝ, (∏ k : Fin d, x k ^ i k) ∂<•μPlus.toSignedMeasure) -
          (∫ᵛ x : Fin d → ℝ, (∏ k : Fin d, x k ^ i k) ∂<•μMinus.toSignedMeasure) := by
        rw [VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
    _ = ∫ᵛ x : Fin d → ℝ, (∏ k : Fin d, x k ^ i k) ∂<•μ := by
        rw [← VectorMeasure.integral_sub_vectorMeasure hp hm, ← hsplit]
    _ = β i := hμ_eq i

/-- **Bivariate full moment theorem (on `Fin 2 → ℝ`)**: every bivariate real sequence
`β : ℕ → ℕ → ℝ` has a signed Borel interpolating measure on `Fin 2 → ℝ`. -/
theorem bivariate_full_moment_has_interpolating_measure_fin2 (β : ℕ → ℕ → ℝ) :
    ∃ μ : MeasureTheory.SignedMeasure (Fin 2 → ℝ),
      (∀ i j : ℕ,
        MeasureTheory.Integrable (fun x : Fin 2 → ℝ ↦ x 0 ^ i * x 1 ^ j) μ.totalVariation) ∧
      ∀ i j : ℕ, ∫ᵛ x : Fin 2 → ℝ, (x 0 ^ i * x 1 ^ j) ∂<•μ = β i j := by
  let β' : (Fin 2 →₀ ℕ) → ℝ := fun α ↦ β (α 0) (α 1)
  obtain ⟨μ, hμ_int, hμ_eq⟩ := exists_full_interpolating_measure 2 β'
  refine ⟨μ, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · let α : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
    have hfun : (fun x : Fin 2 → ℝ ↦ x 0 ^ i * x 1 ^ j) = fun x ↦ ∏ k : Fin 2, x k ^ α k := by
      ext x
      simp [α, Fin.prod_univ_two]
    rw [hfun]
    exact hμ_int α
  · let α : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
    have hfun : (fun x : Fin 2 → ℝ ↦ x 0 ^ i * x 1 ^ j) = fun x ↦ ∏ k : Fin 2, x k ^ α k := by
      ext x
      simp [α, Fin.prod_univ_two]
    rw [hfun, hμ_eq α]
    simp [β', α]

/-- **Bivariate full moment theorem (on `ℝ × ℝ`)**: every bivariate real sequence
`β : ℕ → ℕ → ℝ` has a signed Borel interpolating measure on `ℝ × ℝ`. -/
theorem bivariate_full_moment_has_interpolating_measure (β : ℕ → ℕ → ℝ) :
    ∃ μ : MeasureTheory.SignedMeasure (ℝ × ℝ),
      (∀ i j : ℕ,
        MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ p.1 ^ i * p.2 ^ j) μ.totalVariation) ∧
      ∀ i j : ℕ, ∫ᵛ p : ℝ × ℝ, (p.1 ^ i * p.2 ^ j) ∂<•μ = β i j := by
  obtain ⟨μ₂, hμ₂_int, hμ₂_eq⟩ := bivariate_full_moment_has_interpolating_measure_fin2 β
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  refine ⟨μ₂.map e, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [SignedMeasure.totalVariation_eq_variation]
    change (μ₂.map e).Integrable (fun p : ℝ × ℝ ↦ p.1 ^ i * p.2 ^ j)
    rw [e.measurableEmbedding.integrable_map_vectorMeasure, VectorMeasure.Integrable,
      ← SignedMeasure.totalVariation_eq_variation]
    exact (hμ₂_int i j).congr (Filter.Eventually.of_forall fun x ↦ by
      simp [e, MeasurableEquiv.finTwoArrow_apply])
  · rw [VectorMeasure.integral_map_equiv e]
    simpa [e, MeasurableEquiv.finTwoArrow_apply] using hμ₂_eq i j

end FullMomentTheorems

/-! ### 5. Non-Separability Counterexample for the Bivariate Proof Step -/

section NonSeparabilityCounterexample

/-- The diagonal (identity matrix) bivariate sequence `δ_{i,j}`: `1` when `i = j` and `0`
otherwise. -/
def identityBivariateSeq (i j : ℕ) : ℝ :=
  if i = j then 1 else 0

@[simp]
lemma identityBivariateSeq_self (i : ℕ) : identityBivariateSeq i i = 1 := by
  simp [identityBivariateSeq]

@[simp]
lemma identityBivariateSeq_of_ne {i j : ℕ} (h : i ≠ j) : identityBivariateSeq i j = 0 := by
  simp [identityBivariateSeq, h]

/-- `identityBivariateSeq` cannot be factored as `(i, j) ↦ u i * v j`. -/
theorem identityBivariateSeq_not_separable :
    ¬ ∃ u v : ℕ → ℝ, ∀ i j : ℕ, identityBivariateSeq i j = u i * v j := by
  rintro ⟨u, v, huv⟩
  have h00 : (1 : ℝ) = u 0 * v 0 := by simpa using huv 0 0
  have h11 : (1 : ℝ) = u 1 * v 1 := by simpa using huv 1 1
  have h01 : (0 : ℝ) = u 0 * v 1 := by simpa using huv 0 1
  have h10 : (0 : ℝ) = u 1 * v 0 := by simpa using huv 1 0
  have hprod : (u 0 * v 0) * (u 1 * v 1) = (u 0 * v 1) * (u 1 * v 0) := by ring
  rw [← h00, ← h11, ← h01, ← h10] at hprod
  norm_num at hprod

/-- Not every bivariate real sequence can be written as a product `u i * v j`, refuting the
separability claim in the Section 3 proof of the bivariate full moment theorem. -/
theorem not_every_bivariate_seq_separable :
    ¬ ∀ β : ℕ → ℕ → ℝ, ∃ u v : ℕ → ℝ, ∀ i j : ℕ, β i j = u i * v j :=
  fun h ↦ identityBivariateSeq_not_separable (h identityBivariateSeq)

end NonSeparabilityCounterexample

end Papers.arxiv_2012_07258
