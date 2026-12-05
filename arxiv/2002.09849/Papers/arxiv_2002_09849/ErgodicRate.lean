module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Zhang, Yong Zeng, Rui Zhang,
   "Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization",
   arXiv:2002.09849 (v1), https://arxiv.org/abs/2002.09849. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09849.ChannelRate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Multi-Antenna UAV Data Harvesting: Complex Wishart Ergodic ZF Rate Bound (Eq. (13))

End-to-end Schur-complement proof of the Rayleigh (`G = 0`, `K_n < M`) ZF ergodic rate lower bound
in *Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization* by Jingwei
Zhang, Yong Zeng, and Rui Zhang (`arXiv:2002.09849v1`, Section II-A, eqs. (11)–(15)), together with
genuine distributional counterexamples showing why eq. (13) fails at the boundary `K_n = M` and
under general Rician fading (`G > 0`).

All declarations live in `namespace Papers.arxiv_2002_09849` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `ricianSmallScaleMeasure_zero`, `jointRicianMeasure_zero`: reduction of `jointRicianMeasure 0` to
  i.i.d. `𝒞𝒩(0, I_M)` fading vectors.
- `ae_isUnit_gram_rayleigh`: almost-sure invertibility of the channel Gram matrix `H^H H` under
  Rayleigh fading whenever `K_n ≤ M` and all path-loss gains `β_j > 0`.
- `integral_inv_gram_diag_rayleigh`: exact complex Wishart inverse-Gram diagonal expectation
  `𝔼[[(H^H H)⁻¹]_{k,k}] = 1 / (β_k (M - K_n))` for `K_n < M` via orthogonal projection onto the
  `(M - K_n + 1)`-dimensional complement of the other `K_n - 1` columns.
- `rayleigh_ergodic_rate_lower_bound`, `approxSlotRate_le_ergodicSlotRate_rayleigh`: genuine
  end-to-end proof connecting `ergodicSlotRate` under `jointRicianMeasure 0` to `approxSlotRate`
  for `2 ≤ K_n < M`.
- `rayleigh_eq13_k_eq_M_divergent_counterexample`: for `M = 2, K_n = 2, G = 0`, `H^H H` is
  invertible a.s. while `𝔼[[(H^H H)⁻¹]_{0,0}] = ∞` (`lintegral = ⊤`, not `Integrable`).
- `rician_eq13_positive_G_counterexample`: for `M = 3, K_n = 2, G = 100` (strictly inside
  `2 ≤ K_n < M`), the true ergodic ZF slot rate `ergodicSlotRate` under `jointRicianMeasure 100`
  is strictly smaller than eq. (13)'s claimed lower bound.
-/

public section

namespace Papers.arxiv_2002_09849

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators Matrix ComplexConjugate ComplexOrder ENNReal

/-- Under pure Rayleigh fading (`G = 0`), `ricianSmallScaleMeasure 0 gBar` reduces to the standard
proper complex Gaussian law `𝒞𝒩(0, I_M)`. -/
theorem ricianSmallScaleMeasure_zero {M : ℕ} (gBar : Fin M → ℂ) :
    ricianSmallScaleMeasure 0 gBar =
      properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rw [ricianSmallScaleMeasure_def]
  simp only [Real.sqrt_zero, Complex.ofReal_zero, zero_mul, zero_add, div_one,
    Complex.ofReal_one, one_smul]
  rfl

/-- Under pure Rayleigh fading (`G = 0`), `jointRicianMeasure 0 gBar` is the i.i.d. product of
standard proper complex Gaussian laws `𝒞𝒩(0, I_M)`. -/
theorem jointRicianMeasure_zero {ι : Type*} [Fintype ι] {M : ℕ} (gBar : ι → Fin M → ℂ) :
    jointRicianMeasure 0 gBar =
      Measure.pi fun _ : ι ↦ properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rw [jointRicianMeasure_def]
  congr 1; funext k; exact ricianSmallScaleMeasure_zero (gBar k)

/-- `ricianSmallScaleMeasure G gBar` is always a probability measure. -/
theorem isProbabilityMeasure_ricianSmallScaleMeasure {M : ℕ} (G : ℝ) (gBar : Fin M → ℂ) :
    IsProbabilityMeasure (ricianSmallScaleMeasure G gBar) := by
  rw [ricianSmallScaleMeasure_def]; infer_instance

/-- `jointRicianMeasure G gBar` is always a probability measure. -/
theorem isProbabilityMeasure_jointRicianMeasure {ι : Type*} [Fintype ι] {M : ℕ}
    (G : ℝ) (gBar : ι → Fin M → ℂ) :
    IsProbabilityMeasure (jointRicianMeasure G gBar) := by
  have : ∀ k : ι, IsProbabilityMeasure (ricianSmallScaleMeasure G (gBar k)) := fun k ↦
    isProbabilityMeasure_ricianSmallScaleMeasure G (gBar k)
  rw [jointRicianMeasure_def]; infer_instance

private lemma measurable_nonsing_inv_complex {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℂ ↦ A⁻¹) := by
  have hfun : (fun A : Matrix ι ι ℂ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  have hdet : Continuous (fun A : Matrix ι ι ℂ ↦ A.det) := continuous_id.matrix_det
  have hadj : Continuous (fun A : Matrix ι ι ℂ ↦ A.adjugate) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hcomp : (fun A : Matrix ι ι ℂ ↦ A.adjugate i j) =
        fun A ↦ (A.updateRow j (Pi.single i 1)).det := funext fun A ↦ Matrix.adjugate_apply A i j
    rw [hcomp]
    refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne hr]
      exact (continuous_apply c).comp ((continuous_apply r).comp continuous_id)
  exact (hdet.measurable.inv).smul hadj.measurable

private lemma continuous_activeChannelMatrix_channelVec {ι : Type*} {M : ℕ} (β : ι → ℝ) :
    Continuous (fun g : ι → Fin M → ℂ ↦ activeChannelMatrix fun j ↦ channelVec (β j) (g j)) := by
  refine continuous_pi fun m ↦ continuous_pi fun j ↦ ?_
  simp only [activeChannelMatrix_apply, channelVec_apply]
  exact continuous_const.mul ((continuous_apply m).comp ((continuous_apply j).comp continuous_id))

private lemma measurable_inv_gram_diag_re {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (β : ι → ℝ) (k : ι) :
    Measurable (fun g : ι → Fin M → ℂ ↦
      (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
        (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ k k).re) := by
  have hH := continuous_activeChannelMatrix_channelVec (M := M) β
  have hgram : Continuous (fun g : ι → Fin M → ℂ ↦
      (activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
        (activeChannelMatrix fun j ↦ channelVec (β j) (g j))) :=
    (Continuous.matrix_conjTranspose hH).matrix_mul hH
  have hinv : Measurable (fun g : ι → Fin M → ℂ ↦
      ((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
        (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹) :=
    measurable_nonsing_inv_complex.comp hgram.measurable
  exact Complex.continuous_re.measurable.comp
    ((measurable_pi_apply k).comp ((measurable_pi_apply k).comp hinv))

private lemma measurable_zfBeamSNR {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (p σSq : ℝ) (β : ι → ℝ) (k : ι) :
    Measurable (fun g : ι → Fin M → ℂ ↦
      beamSNR p σSq (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) k)
        (channelVec (β k) (g k))) := by
  have hH := continuous_activeChannelMatrix_channelVec (M := M) β
  have hgram : Continuous (fun g : ι → Fin M → ℂ ↦
      (activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
        (activeChannelMatrix fun j ↦ channelVec (β j) (g j))) :=
    (Continuous.matrix_conjTranspose hH).matrix_mul hH
  have hinv : Measurable (fun g : ι → Fin M → ℂ ↦
      ((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
        (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹) :=
    measurable_nonsing_inv_complex.comp hgram.measurable
  have hraw : Measurable (fun g : ι → Fin M → ℂ ↦
      zfRawVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) k) := by
    refine Measurable.of_eval fun m ↦ ?_
    simp only [zfRawVec_apply, zfRawMatrix_apply, Matrix.mul_apply]
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    exact ((measurable_pi_apply l).comp ((measurable_pi_apply m).comp hH.measurable)).mul
      ((measurable_pi_apply k).comp ((measurable_pi_apply l).comp hinv))
  have hnorm : Measurable (fun v : Fin M → ℂ ↦ vecNorm2 v) := by
    have hfn : (fun v : Fin M → ℂ ↦ vecNorm2 v) = fun v ↦ Real.sqrt (∑ m : Fin M, ‖v m‖ ^ 2) :=
      funext vecNorm2_apply
    rw [hfn]; fun_prop
  have hbeam : Measurable (fun g : ι → Fin M → ℂ ↦
      zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) k) := by
    refine Measurable.of_eval fun m ↦ ?_
    simp only [zfBeamVec_apply]
    exact ((measurable_pi_apply m).comp hraw).div
      (Complex.continuous_ofReal.measurable.comp (hnorm.comp hraw))
  have hhk : Measurable (fun g : ι → Fin M → ℂ ↦ channelVec (β k) (g k)) := by
    refine Measurable.of_eval fun m ↦ ?_
    simp only [channelVec_apply]
    exact measurable_const.mul ((measurable_pi_apply m).comp (measurable_pi_apply k))
  have hinner : Measurable (fun g : ι → Fin M → ℂ ↦
      vecInner (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) k)
        (channelVec (β k) (g k))) := by
    simp only [vecInner_apply]
    refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
    exact (continuous_star.measurable.comp ((measurable_pi_apply m).comp hbeam)).mul
      ((measurable_pi_apply m).comp hhk)
  simp only [beamSNR_apply]
  exact ((measurable_const.mul
    ((continuous_norm.measurable.comp hinner).pow_const 2)).div_const σSq)

private lemma inv_gram_diag_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) (k : ι) : 0 ≤ ((Hᴴ * H)⁻¹ k k).re := by
  by_cases hU : IsUnit (Hᴴ * H)
  · exact (inv_gram_diag_re_pos hU k).le
  · have hdet : ¬ IsUnit (Hᴴ * H).det := by rwa [Matrix.isUnit_iff_isUnit_det] at hU
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet]; simp

private lemma activeChannelMatrix_channelVec_scale {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {β : ι → ℝ} (hβ : ∀ j, 0 < β j) (g : ι → Fin M → ℂ) (k : ι) :
    let H := activeChannelMatrix fun j ↦ channelVec (β j) (g j)
    let G := activeChannelMatrix g
    (IsUnit (Hᴴ * H) ↔ IsUnit (Gᴴ * G)) ∧
    ((Hᴴ * H)⁻¹ k k).re = (β k)⁻¹ * ((Gᴴ * G)⁻¹ k k).re := by
  intro H G
  let D : Matrix ι ι ℂ := Matrix.diagonal fun j ↦ (Real.sqrt (β j) : ℂ)
  let Dinv : Matrix ι ι ℂ := Matrix.diagonal fun j ↦ (((Real.sqrt (β j))⁻¹ : ℝ) : ℂ)
  have hD_mul : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hβ i)).ne',
        Complex.ofReal_one]
    · rfl
  have hDinv_mul : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hβ i)).ne',
        Complex.ofReal_one]
    · rfl
  have hDu : IsUnit D := isUnit_iff_exists.mpr ⟨Dinv, hD_mul, hDinv_mul⟩
  have hDdet : D.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D).mp hDu)
  have hD_herm : Dᴴ = D := by
    ext i j; simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  have hH_eq : H = G * D := by
    ext m j; simp only [H, G, D, activeChannelMatrix_apply, channelVec_apply, Matrix.mul_diagonal]
    ring
  have hgram_eq : Hᴴ * H = D * (Gᴴ * G) * D := by
    rw [hH_eq, Matrix.conjTranspose_mul, hD_herm]; simp only [Matrix.mul_assoc]
  have hiff : IsUnit (Hᴴ * H) ↔ IsUnit (Gᴴ * G) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hgram_eq,
      Matrix.det_mul, Matrix.det_mul, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
    simp [hDdet]
  refine ⟨hiff, ?_⟩
  by_cases hU : IsUnit (Gᴴ * G)
  · have hinv_eq : (Hᴴ * H)⁻¹ = Dinv * (Gᴴ * G)⁻¹ * Dinv := by
      have hprod : (Hᴴ * H) * (Dinv * (Gᴴ * G)⁻¹ * Dinv) = 1 := by
        calc
          (Hᴴ * H) * (Dinv * (Gᴴ * G)⁻¹ * Dinv)
              = D * ((Gᴴ * G) * ((D * Dinv) * ((Gᴴ * G)⁻¹ * Dinv))) := by
                rw [hgram_eq]; simp only [Matrix.mul_assoc]
          _ = D * (((Gᴴ * G) * (Gᴴ * G)⁻¹) * Dinv) := by
                rw [hD_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = D * Dinv := by
                rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
                  Matrix.one_mul]
          _ = 1 := hD_mul
      exact Matrix.inv_eq_right_inv hprod
    rw [hinv_eq]
    simp only [Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hsq : ((Real.sqrt (β k))⁻¹ : ℝ) * (Real.sqrt (β k))⁻¹ = (β k)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (hβ k).le]
    have hmul : (((Real.sqrt (β k))⁻¹ : ℝ) : ℂ) * ((Gᴴ * G)⁻¹ k k) *
        (((Real.sqrt (β k))⁻¹ : ℝ) : ℂ) = (((β k)⁻¹ : ℝ) : ℂ) * ((Gᴴ * G)⁻¹ k k) := by
      calc
        (((Real.sqrt (β k))⁻¹ : ℝ) : ℂ) * ((Gᴴ * G)⁻¹ k k) *
            (((Real.sqrt (β k))⁻¹ : ℝ) : ℂ)
            = ((((Real.sqrt (β k))⁻¹ * (Real.sqrt (β k))⁻¹ : ℝ) : ℂ)) * ((Gᴴ * G)⁻¹ k k) := by
              push_cast; ring
        _ = (((β k)⁻¹ : ℝ) : ℂ) * ((Gᴴ * G)⁻¹ k k) := by rw [hsq]
    rw [hmul, Complex.re_ofReal_mul]
  · have hHnot : ¬ IsUnit (Hᴴ * H) := fun h ↦ hU (hiff.mp h)
    have hGdet : ¬ IsUnit (Gᴴ * G).det := by rwa [Matrix.isUnit_iff_isUnit_det] at hU
    have hHdet : ¬ IsUnit (Hᴴ * H).det := by rwa [Matrix.isUnit_iff_isUnit_det] at hHnot
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hHdet, Matrix.nonsing_inv_apply_not_isUnit _ hGdet]
    simp

private lemma linearIndependent_iff_isUnit_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (g : ι → Fin M → ℂ) :
    LinearIndependent ℂ (fun j : ι ↦ WithLp.toLp 2 (g j)) ↔
      IsUnit ((activeChannelMatrix g)ᴴ * activeChannelMatrix g) := by
  let G := activeChannelMatrix g
  have hmulVec : ∀ x : ι → ℂ, G *ᵥ x = 0 ↔ ∑ j : ι, x j • WithLp.toLp 2 (g j) = 0 := by
    intro x; constructor <;> intro h
    · ext m; have hm := congrFun h m
      simpa [G, Matrix.mulVec, dotProduct, activeChannelMatrix_apply, mul_comm] using hm
    · ext m; have hm := congrFun (congrArg WithLp.ofLp h) m
      simpa [G, Matrix.mulVec, dotProduct, activeChannelMatrix_apply, mul_comm] using hm
  have hker : ∀ x : ι → ℂ, (Gᴴ * G) *ᵥ x = 0 ↔ G *ᵥ x = 0 := by
    intro x; constructor
    · intro h
      have h0 : star (G *ᵥ x) ⬝ᵥ (G *ᵥ x) = 0 := by
        calc
          star (G *ᵥ x) ⬝ᵥ (G *ᵥ x) = (star x ᵥ* Gᴴ) ⬝ᵥ (G *ᵥ x) := by
            rw [Matrix.star_mulVec]
          _ = star x ⬝ᵥ (Gᴴ *ᵥ (G *ᵥ x)) := (Matrix.dotProduct_mulVec (star x) Gᴴ (G *ᵥ x)).symm
          _ = star x ⬝ᵥ ((Gᴴ * G) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h, dotProduct_zero]
      have hsum : ∑ m : Fin M, ‖(G *ᵥ x) m‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re h0
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.re_sum, Complex.zero_re] at hre
        have hre' : ∑ m : Fin M, ((‖(G *ᵥ x) m‖ : ℂ) ^ 2).re = ∑ m : Fin M, ‖(G *ᵥ x) m‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        exact hre'.symm.trans hre
      ext m
      have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum m
        (Finset.mem_univ m)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
    · intro h; rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [← Matrix.mulVec_injective_iff_isUnit, Fintype.linearIndependent_iff]
  constructor
  · intro hlin x y hxy
    have hsub : (Gᴴ * G) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hx := hlin (x - y) ((hmulVec (x - y)).mp ((hker (x - y)).mp hsub))
    ext j; exact sub_eq_zero.mp (hx j)
  · intro hinj x hx j
    have h0 : (Gᴴ * G) *ᵥ x = (Gᴴ * G) *ᵥ 0 := by
      rw [Matrix.mulVec_zero, (hker x).mpr ((hmulVec x).mpr hx)]
    exact congrFun (hinj h0) j

private lemma gram_isUnit_and_inv_diag_eq_orthProj {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (g : ι → Fin M → ℂ) (k : ι)
    (hlin : LinearIndependent ℂ (fun j : {j : ι // j ≠ k} ↦ WithLp.toLp 2 (g j.1))) :
    let S : Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
      Submodule.span ℂ (Set.range fun j : {j : ι // j ≠ k} ↦ WithLp.toLp 2 (g j.1))
    let u : EuclideanSpace ℂ (Fin M) := Sᗮ.starProjection (WithLp.toLp 2 (g k))
    u ≠ 0 →
      IsUnit ((activeChannelMatrix g)ᴴ * activeChannelMatrix g) ∧
      (((activeChannelMatrix g)ᴴ * activeChannelMatrix g)⁻¹ k k).re = (‖u‖ ^ 2)⁻¹ := by
  intro S u hu
  let G := activeChannelMatrix g
  let v : EuclideanSpace ℂ (Fin M) := S.starProjection (WithLp.toLp 2 (g k))
  have hvu : v + u = WithLp.toLp 2 (g k) :=
    Submodule.starProjection_add_starProjection_orthogonal (WithLp.toLp 2 (g k))
  have hvS : v ∈ S := Submodule.starProjection_apply_mem S _
  have huS : u ∈ Sᗮ := Submodule.starProjection_apply_mem Sᗮ _
  have hu_orth : ∀ j : ι, j ≠ k → inner ℂ (WithLp.toLp 2 (g j)) u = 0 := fun j hj ↦ by
    exact (Submodule.mem_orthogonal S u).mp huS _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  have hu_norm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hu_inner_self : inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have hv_orth : inner ℂ v u = 0 := (Submodule.mem_orthogonal S u).mp huS v hvS
  have hgk_inner : inner ℂ (WithLp.toLp 2 (g k)) u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hvu, inner_add_left, hv_orth, zero_add, hu_inner_self]
  have hUnit : IsUnit (Gᴴ * G) := by
    rw [← linearIndependent_iff_isUnit_gram, Fintype.linearIndependent_iff]
    intro c hc
    have hinner0 : inner ℂ (∑ j : ι, c j • WithLp.toLp 2 (g j)) u = 0 := by
      rw [hc, inner_zero_left]
    rw [sum_inner] at hinner0
    have hsplit : ∑ j : ι, inner ℂ (c j • WithLp.toLp 2 (g j)) u =
        star (c k) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single k]
      · rw [inner_smul_left, hgk_inner]; rfl
      · intro j _ hjk; rw [inner_smul_left, hu_orth j hjk, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsplit] at hinner0
    have hck : c k = 0 := by
      have hstar : star (c k) = 0 :=
        (mul_eq_zero.mp hinner0).resolve_right (Complex.ofReal_ne_zero.mpr hu_norm_pos.ne')
      simpa using congrArg star hstar
    have hrest : ∑ j : {j : ι // j ≠ k}, c j.1 • WithLp.toLp 2 (g j.1) = 0 := by
      have h1 : ∑ j : ι, c j • WithLp.toLp 2 (g j) =
          ∑ j ∈ Finset.univ.erase k, c j • WithLp.toLp 2 (g j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hck, zero_smul, zero_add]
      rw [h1] at hc
      have h2 : ∑ j : {j : ι // j ≠ k}, c j.1 • WithLp.toLp 2 (g j.1) =
          ∑ j ∈ Finset.univ.erase k, c j • WithLp.toLp 2 (g j) := by
        refine Finset.sum_nbij Subtype.val (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩,
            Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      exact h2.trans hc
    have hrest0 := (Fintype.linearIndependent_iff.mp hlin) (fun j ↦ c j.1) hrest
    intro j
    by_cases hjk : j = k
    · subst hjk; exact hck
    · exact hrest0 ⟨j, hjk⟩
  refine ⟨hUnit, ?_⟩
  obtain ⟨c0, hc0⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hvS
  have hv_sum : ∑ j : {j : ι // j ≠ k}, c0 j • WithLp.toLp 2 (g j.1) = v := by
    simpa [Finsupp.sum_fintype] using hc0
  let s : ℂ := ((‖u‖ ^ 2 : ℝ) : ℂ)⁻¹
  let y : ι → ℂ := fun j ↦ if h : j = k then s else -(s * c0 ⟨j, h⟩)
  have hGy : G *ᵥ y = s • u.ofLp := by
    have hvec : ∑ j : ι, y j • WithLp.toLp 2 (g j) = s • u := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hyk : y k = s := dite_eq_left rfl
      have hsum_er : ∑ j ∈ Finset.univ.erase k, y j • WithLp.toLp 2 (g j) = -(s • v) := by
        have hnbij : ∑ j ∈ Finset.univ.erase k, y j • WithLp.toLp 2 (g j) =
            ∑ j : {j : ι // j ≠ k}, (-(s * c0 j)) • WithLp.toLp 2 (g j.1) := by
          symm
          refine Finset.sum_nbij Subtype.val
            (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
            fun j _ ↦ by simp [y, j.2]
        rw [hnbij, ← hv_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_smul, mul_smul]
      rw [hyk, hsum_er, ← hvu, smul_add]; abel
    ext m
    have hm := congrFun (congrArg WithLp.ofLp hvec) m
    simpa [G, Matrix.mulVec, dotProduct, activeChannelMatrix_apply, mul_comm] using hm
  have hgram_y : (Gᴴ * G) *ᵥ y = Pi.single k 1 := by
    ext j
    rw [← Matrix.mulVec_mulVec, hGy, Matrix.mulVec_smul]
    have hGhu : (Gᴴ *ᵥ u.ofLp) j = inner ℂ (WithLp.toLp 2 (g j)) u := by
      simp [G, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    change s * (Gᴴ *ᵥ u.ofLp) j = (Pi.single k (1 : ℂ) : ι → ℂ) j
    rw [hGhu]
    by_cases hjk : j = k
    · subst hjk
      rw [hgk_inner, Pi.single_eq_same]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hu_norm_pos.ne')
    · rw [hu_orth j hjk, mul_zero, Pi.single_eq_of_ne hjk]
  have hy_eq : y = (Gᴴ * G)⁻¹ *ᵥ Pi.single k 1 := by
    rw [← hgram_y, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.one_mulVec]
  have hdiag : (Gᴴ * G)⁻¹ k k = s := by
    have hk := congrFun hy_eq k
    simp only [y, dite_true, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    exact hk.symm
  rw [hdiag]; dsimp [s]; rw [← Complex.ofReal_inv, Complex.ofReal_re]

private lemma exists_orthProj_isometry {M r : ℕ} (S : Submodule ℂ (EuclideanSpace ℂ (Fin M)))
    (hdim : Module.finrank ℂ Sᗮ = r) :
    ∃ U : Matrix (Fin r) (Fin M) ℂ,
      U * Uᴴ = 1 ∧
      ∀ z : Fin M → ℂ, vecNorm2 (U *ᵥ z) ^ 2 = ‖Sᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2 := by
  let b₀ := stdOrthonormalBasis ℂ Sᗮ
  let b : OrthonormalBasis (Fin r) ℂ Sᗮ := b₀.reindex (finCongr hdim)
  let U : Matrix (Fin r) (Fin M) ℂ := Matrix.of fun i m ↦ star ((b i : EuclideanSpace ℂ (Fin M)) m)
  refine ⟨U, ?_, ?_⟩
  · ext i j
    have hprod : (U * Uᴴ) i j = inner ℂ (b i) (b j) := by
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_star,
        Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hprod, orthonormal_iff_ite.mp b.orthonormal i j]
    simp [Matrix.one_apply]
  · intro z
    rw [sq_vecNorm2]
    let uSub : Sᗮ := Sᗮ.orthogonalProjectionOnto (WithLp.toLp 2 z)
    have hsplit : S.starProjection (WithLp.toLp 2 z) + (uSub : EuclideanSpace ℂ (Fin M)) =
        WithLp.toLp 2 z :=
      Submodule.starProjection_add_starProjection_orthogonal (WithLp.toLp 2 z)
    have hentry : ∀ i : Fin r, (U *ᵥ z) i = inner ℂ (b i) uSub := fun i ↦ by
      have h1 : (U *ᵥ z) i = inner ℂ (b i : EuclideanSpace ℂ (Fin M)) (WithLp.toLp 2 z) := by
        simp only [U, Matrix.mulVec, dotProduct, Matrix.of_apply,
          EuclideanSpace.inner_eq_star_dotProduct]
        refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      have horth : inner ℂ (b i : EuclideanSpace ℂ (Fin M))
          (S.starProjection (WithLp.toLp 2 z)) = 0 := by
        have h0 : inner ℂ (S.starProjection (WithLp.toLp 2 z))
            (b i : EuclideanSpace ℂ (Fin M)) = 0 :=
          (Submodule.mem_orthogonal S (b i : EuclideanSpace ℂ (Fin M))).mp (b i).2
            (S.starProjection (WithLp.toLp 2 z)) (Submodule.starProjection_apply_mem S _)
        rw [← inner_conj_symm, h0, map_zero]
      rw [h1, ← hsplit, inner_add_right, horth, zero_add]; rfl
    simp_rw [hentry]
    rw [b.sum_sq_norm_inner_right]
    rfl

private lemma ae_linearIndependent_stdComplexGaussian_fin (M : ℕ) :
    ∀ r : ℕ, r ≤ M →
      ∀ᵐ g : Fin r → Fin M → ℂ ∂(Measure.pi fun _ : Fin r ↦
          properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)),
        LinearIndependent ℂ (fun j : Fin r ↦ WithLp.toLp 2 (g j))
  | 0, _ => Filter.Eventually.of_forall fun _ ↦ linearIndependent_empty_type
  | r + 1, hr => by
    let ν : Measure (Fin M → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)
    let μr : Measure (Fin r → Fin M → ℂ) := Measure.pi fun _ : Fin r ↦ ν
    let μ : Measure (Fin (r + 1) → Fin M → ℂ) := Measure.pi fun _ : Fin (r + 1) ↦ ν
    have ih := ae_linearIndependent_stdComplexGaussian_fin M r (by omega)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ Fin M → ℂ) 0
    have hmp : MeasurePreserving e μ (ν.prod μr) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ν) 0
    have hmeas_set : MeasurableSet
        {p : (Fin M → ℂ) × (Fin r → Fin M → ℂ) |
          LinearIndependent ℂ (fun j : Fin (r + 1) ↦ WithLp.toLp 2 (e.symm p j))} := by
      have heq : {p : (Fin M → ℂ) × (Fin r → Fin M → ℂ) |
          LinearIndependent ℂ (fun j : Fin (r + 1) ↦ WithLp.toLp 2 (e.symm p j))} =
          (fun p : (Fin M → ℂ) × (Fin r → Fin M → ℂ) ↦
            ((activeChannelMatrix (e.symm p))ᴴ * activeChannelMatrix (e.symm p)).det) ⁻¹' {0}ᶜ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
          linearIndependent_iff_isUnit_gram, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rw [heq]
      have hcont_symm : Continuous (fun p : (Fin M → ℂ) × (Fin r → Fin M → ℂ) ↦ e.symm p) := by
        refine continuous_pi fun j ↦ ?_
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simpa [e] using continuous_fst
        · simpa [e, Function.comp_def] using (continuous_apply i).comp continuous_snd
      have hcont_G : Continuous (fun p : (Fin M → ℂ) × (Fin r → Fin M → ℂ) ↦
          activeChannelMatrix (e.symm p)) := by
        refine continuous_pi fun m ↦ continuous_pi fun j ↦ ?_
        simp only [activeChannelMatrix_apply]
        exact (continuous_apply m).comp ((continuous_apply j).comp hcont_symm)
      have hdet : Continuous (fun p : (Fin M → ℂ) × (Fin r → Fin M → ℂ) ↦
          ((activeChannelMatrix (e.symm p))ᴴ * activeChannelMatrix (e.symm p)).det) :=
        ((Continuous.matrix_conjTranspose hcont_G).matrix_mul hcont_G).matrix_det
      exact (isOpen_compl_singleton.preimage hdet).measurableSet
    have hae_prod : ∀ᵐ p : (Fin M → ℂ) × (Fin r → Fin M → ℂ) ∂(ν.prod μr),
        LinearIndependent ℂ (fun j : Fin (r + 1) ↦ WithLp.toLp 2 (e.symm p j)) := by
      have hswap : ∀ᵐ g' ∂μr, ∀ᵐ z ∂ν,
          LinearIndependent ℂ (fun j : Fin (r + 1) ↦ WithLp.toLp 2 (e.symm (z, g') j)) := by
        filter_upwards [ih] with g' hg'
        let S : Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
          Submodule.span ℂ (Set.range fun j : Fin r ↦ WithLp.toLp 2 (g' j))
        have hfinS : Module.finrank ℂ S = r := by simpa [S] using finrank_span_eq_card hg'
        have hfinE : Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) = M := by simp
        have hfinO : Module.finrank ℂ Sᗮ = M - r := by
          have := Submodule.finrank_add_finrank_orthogonal S; omega
        have hposO : 0 < M - r := by omega
        obtain ⟨U, hUU, hUnorm⟩ := exists_orthProj_isometry S hfinO
        let q : Fin M → ℂ := fun m ↦ star (U ⟨0, hposO⟩ m)
        have hq_norm : (star q ⬝ᵥ q).re = 1 := by
          have h11 := congrFun (congrFun hUU ⟨0, hposO⟩) ⟨0, hposO⟩
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h11
          have heq : star q ⬝ᵥ q = ∑ m : Fin M, U ⟨0, hposO⟩ m * star (U ⟨0, hposO⟩ m) := by
            simp only [dotProduct, q, Pi.star_apply, star_star]
          rw [heq, h11, Complex.one_re]
        have hmap_re : ν.map (fun z : Fin M → ℂ ↦ (star q ⬝ᵥ z).re) =
            gaussianReal 0 ((1 / 2 : ℝ).toNNReal) := by
          have h := map_re_dotProduct_properComplexGaussianMeasure (0 : Fin M → ℂ) q
            (Matrix.PosSemidef.one (n := Fin M) (R := ℂ))
          simpa [ν, hq_norm, one_div] using h
        have hzero_null : ν {z : Fin M → ℂ | (star q ⬝ᵥ z).re = 0} = 0 := by
          have hmeas_re : Measurable (fun z : Fin M → ℂ ↦ (star q ⬝ᵥ z).re) := by
            have hfn : (fun z : Fin M → ℂ ↦ (star q ⬝ᵥ z).re) =
                fun z ↦ ∑ m : Fin M, (star (q m) * z m).re := by
              funext z; simp [dotProduct, Complex.re_sum]
            rw [hfn]; fun_prop
          have hpre : {z : Fin M → ℂ | (star q ⬝ᵥ z).re = 0} =
              (fun z : Fin M → ℂ ↦ (star q ⬝ᵥ z).re) ⁻¹' ({0} : Set ℝ) := rfl
          rw [hpre, ← Measure.map_apply hmeas_re (measurableSet_singleton 0), hmap_re]
          have hvne : ((1 / 2 : ℝ).toNNReal) ≠ 0 := by
            intro h0; have := congrArg NNReal.toReal h0; norm_num at this
          exact gaussianReal_absolutelyContinuous 0 hvne (measure_singleton 0)
        have hae_ne : ∀ᵐ z ∂ν, (star q ⬝ᵥ z).re ≠ 0 := by rw [ae_iff]; simpa using hzero_null
        filter_upwards [hae_ne] with z hz
        have hUz_ne : U *ᵥ z ≠ 0 := fun h0 ↦ by
          have h00 : (U *ᵥ z) ⟨0, hposO⟩ = 0 := by rw [h0]; rfl
          have hdot : star q ⬝ᵥ z = (U *ᵥ z) ⟨0, hposO⟩ := by simp [q, Matrix.mulVec, dotProduct]
          rw [hdot, h00, Complex.zero_re] at hz; exact hz rfl
        have hproj_ne : Sᗮ.starProjection (WithLp.toLp 2 z) ≠ 0 := fun h0 ↦ by
          have hsq := hUnorm z
          rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
          have hpos : 0 < vecNorm2 (U *ᵥ z) ^ 2 := sq_pos_of_pos (vecNorm2_pos_of_ne_zero hUz_ne)
          linarith
        have hlin_sub : LinearIndependent ℂ (fun j : {j : Fin (r + 1) // j ≠ 0} ↦
            WithLp.toLp 2 (e.symm (z, g') j.1)) := by
          let f : Fin r ≃ {j : Fin (r + 1) // j ≠ 0} :=
            { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
              invFun := fun j ↦ j.1.pred j.2
              left_inv := fun i ↦ Fin.pred_succ i
              right_inv := fun j ↦ Subtype.ext (Fin.succ_pred j.1 j.2) }
          have hcomp : ((fun j : {j : Fin (r + 1) // j ≠ 0} ↦
              WithLp.toLp 2 (e.symm (z, g') j.1)) ∘ f) =
              fun i : Fin r ↦ WithLp.toLp 2 (g' i) := by
            funext i; simp [f, e]
          exact (linearIndependent_equiv f).mp (hcomp.symm ▸ hg')
        have hS_eq : Submodule.span ℂ (Set.range fun j : {j : Fin (r + 1) // j ≠ 0} ↦
            WithLp.toLp 2 (e.symm (z, g') j.1)) = S := by
          congr 1; ext w; simp only [Set.mem_range]
          constructor
          · rintro ⟨⟨j, hj⟩, rfl⟩
            obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj
            exact ⟨i, by simp [e]⟩
          · rintro ⟨i, rfl⟩
            exact ⟨⟨i.succ, Fin.succ_ne_zero i⟩, by simp [e]⟩
        have h0_eq : e.symm (z, g') 0 = z := by simp [e]
        have hu_ne : (Submodule.span ℂ (Set.range fun j : {j : Fin (r + 1) // j ≠ 0} ↦
            WithLp.toLp 2 (e.symm (z, g') j.1)))ᗮ.starProjection
            (WithLp.toLp 2 (e.symm (z, g') 0)) ≠ 0 := by rwa [hS_eq, h0_eq]
        rw [linearIndependent_iff_isUnit_gram]
        exact (gram_isUnit_and_inv_diag_eq_orthProj (e.symm (z, g')) 0 hlin_sub hu_ne).1
      have hmeas_swap : MeasurableSet
          {p : (Fin r → Fin M → ℂ) × (Fin M → ℂ) |
            LinearIndependent ℂ (fun j : Fin (r + 1) ↦ WithLp.toLp 2 (e.symm p.swap j))} :=
        measurable_swap hmeas_set
      have hprod_swap : ∀ᵐ p ∂(μr.prod ν),
          LinearIndependent ℂ (fun j : Fin (r + 1) ↦ WithLp.toLp 2 (e.symm p.swap j)) :=
        (Measure.ae_prod_iff_ae_ae hmeas_swap).mpr hswap
      have hmp_swap : MeasurePreserving Prod.swap (ν.prod μr) (μr.prod ν) :=
        Measure.measurePreserving_swap
      filter_upwards [hmp_swap.quasiMeasurePreserving.ae hprod_swap] with p hp
      simpa using hp
    filter_upwards [hmp.quasiMeasurePreserving.ae hae_prod] with g hg
    simpa [e] using hg

private lemma ae_linearIndependent_stdComplexGaussian {ι : Type*} [Fintype ι]
    (M : ℕ) (hcard : Fintype.card ι ≤ M) :
    ∀ᵐ g : ι → Fin M → ℂ ∂(Measure.pi fun _ : ι ↦
        properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)),
      LinearIndependent ℂ (fun j : ι ↦ WithLp.toLp 2 (g j)) := by
  let ν : Measure (Fin M → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)
  let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Fin M → ℂ) eqv)
      (Measure.pi fun _ : Fin (Fintype.card ι) ↦ ν) (Measure.pi fun _ : ι ↦ ν) :=
    measurePreserving_piCongrLeft (fun _ : ι ↦ ν) eqv
  have hfin := ae_linearIndependent_stdComplexGaussian_fin M (Fintype.card ι) hcard
  have hae := (hmp.symm.quasiMeasurePreserving.ae hfin)
  filter_upwards [hae] with g hg
  have hrew : ((fun j : ι ↦ WithLp.toLp 2 (g j)) ∘ eqv) =
      fun i : Fin (Fintype.card ι) ↦
        WithLp.toLp 2 ((MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Fin M → ℂ) eqv).symm g i) := by
    funext i; simp [MeasurableEquiv.piCongrLeft]
  exact (linearIndependent_equiv eqv).mp (hrew.symm ▸ hg)

/-- Under Rayleigh fading (`G = 0`) with `K_n ≤ M` active sensors and strictly positive large-scale
path-loss gains `β_j > 0`, the Gram matrix `H^H H` is invertible almost surely. -/
theorem ae_isUnit_gram_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (hcard : Fintype.card ι ≤ M) {β : ι → ℝ} (hβ : ∀ j, 0 < β j) (gBar : ι → Fin M → ℂ) :
    ∀ᵐ g : ι → Fin M → ℂ ∂(jointRicianMeasure 0 gBar),
      IsUnit ((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
        (activeChannelMatrix fun j ↦ channelVec (β j) (g j))) := by
  rw [jointRicianMeasure_zero]
  filter_upwards [ae_linearIndependent_stdComplexGaussian M hcard] with g hg
  rcases isEmpty_or_nonempty ι with hE | hNE
  · exact isUnit_of_subsingleton _
  · obtain ⟨k₀⟩ := hNE
    exact (activeChannelMatrix_channelVec_scale hβ g k₀).1.mpr
      ((linearIndependent_iff_isUnit_gram g).mp hg)

private lemma lintegral_inv_gram_diag_rayleigh_fin {M r : ℕ} (hr : r + 1 ≤ M)
    {β : Fin (r + 1) → ℝ} (hβ : ∀ j, 0 < β j) (gBar : Fin (r + 1) → Fin M → ℂ) :
    ∫⁻ g : Fin (r + 1) → Fin M → ℂ,
        ENNReal.ofReal (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
          (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ 0 0).re
        ∂(jointRicianMeasure 0 gBar) =
      ENNReal.ofReal (β 0)⁻¹ *
        ∫⁻ t : ℝ, ENNReal.ofReal t⁻¹ ∂(gammaMeasure ((M - r : ℕ) : ℝ) 1) := by
  let ν : Measure (Fin M → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)
  let μr : Measure (Fin r → Fin M → ℂ) := Measure.pi fun _ : Fin r ↦ ν
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ Fin M → ℂ) 0
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (r + 1) ↦ ν) (ν.prod μr) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ν) 0
  let F : (Fin (r + 1) → Fin M → ℂ) → ℝ≥0∞ := fun g ↦
    ENNReal.ofReal (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
      (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ 0 0).re
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp (measurable_inv_gram_diag_re β 0)
  have hrew : ∫⁻ g, F g ∂(jointRicianMeasure 0 gBar) =
      ∫⁻ g', ∫⁻ z, F (e.symm (z, g')) ∂ν ∂μr := by
    rw [jointRicianMeasure_zero, ← hmp.symm.lintegral_comp hF_meas]
    exact lintegral_prod_symm _ (hF_meas.comp e.symm.measurable).aemeasurable
  rw [hrew]
  have hν_pos : 1 ≤ M - r := by omega
  have hae' : ∀ᵐ g' ∂μr, LinearIndependent ℂ (fun j : Fin r ↦ WithLp.toLp 2 (g' j)) :=
    ae_linearIndependent_stdComplexGaussian_fin M r (by omega)
  have hinner : ∀ᵐ g' ∂μr,
      ∫⁻ z, F (e.symm (z, g')) ∂ν =
        ENNReal.ofReal (β 0)⁻¹ *
          ∫⁻ t : ℝ, ENNReal.ofReal t⁻¹ ∂(gammaMeasure ((M - r : ℕ) : ℝ) 1) := by
    filter_upwards [hae'] with g' hg'
    let S : Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
      Submodule.span ℂ (Set.range fun j : Fin r ↦ WithLp.toLp 2 (g' j))
    have hfinS : Module.finrank ℂ S = r := by simpa [S] using finrank_span_eq_card hg'
    have hfinE : Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) = M := by simp
    have hfinO : Module.finrank ℂ Sᗮ = M - r := by
      have := Submodule.finrank_add_finrank_orthogonal S; omega
    obtain ⟨U, hUU, hUnorm⟩ := exists_orthProj_isometry S hfinO
    have hmapU : ν.map (fun z : Fin M → ℂ ↦ U *ᵥ z) =
        properComplexGaussianMeasure 0 (1 : Matrix (Fin (M - r)) (Fin (M - r)) ℂ) := by
      have h := map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ)
        (Matrix.PosSemidef.one (n := Fin M) (R := ℂ)) U 0
      simpa [ν, hUU] using h
    have hmeas_sq : Measurable (fun w : Fin (M - r) → ℂ ↦ vecNorm2 w ^ 2) := by
      have hfn : (fun w : Fin (M - r) → ℂ ↦ vecNorm2 w ^ 2) = fun w ↦ ∑ m, ‖w m‖ ^ 2 :=
        funext sq_vecNorm2
      rw [hfn]; fun_prop
    have hmeasU : Measurable (fun z : Fin M → ℂ ↦ U *ᵥ z) := by
      refine Measurable.of_eval fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun m _ ↦ measurable_const.mul (measurable_pi_apply m)
    have hmeas_comp : Measurable (fun z : Fin M → ℂ ↦ vecNorm2 (U *ᵥ z) ^ 2) :=
      hmeas_sq.comp hmeasU
    have hmap_norm : ν.map (fun z : Fin M → ℂ ↦ vecNorm2 (U *ᵥ z) ^ 2) =
        gammaMeasure ((M - r : ℕ) : ℝ) 1 := by
      change ν.map ((fun w : Fin (M - r) → ℂ ↦ vecNorm2 w ^ 2) ∘ fun z : Fin M → ℂ ↦ U *ᵥ z) = _
      rw [← Measure.map_map hmeas_sq hmeasU, hmapU, map_sq_vecNorm2_stdComplexGaussian hν_pos]
    have hae_pos : ∀ᵐ z ∂ν, 0 < vecNorm2 (U *ᵥ z) ^ 2 := by
      have hγpos : ∀ᵐ t ∂(gammaMeasure ((M - r : ℕ) : ℝ) 1), 0 < t := ae_pos_gammaMeasure _ _
      rw [← hmap_norm] at hγpos
      exact (ae_map_iff hmeas_comp.aemeasurable
        (measurableSet_lt measurable_const measurable_id)).mp hγpos
    have hcongr : ∀ᵐ z ∂ν,
        F (e.symm (z, g')) = ENNReal.ofReal (β 0)⁻¹ * ENNReal.ofReal (vecNorm2 (U *ᵥ z) ^ 2)⁻¹ := by
      filter_upwards [hae_pos] with z hzpos
      have hproj_ne : Sᗮ.starProjection (WithLp.toLp 2 z) ≠ 0 := fun h0 ↦ by
        have hsq := hUnorm z; rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; linarith
      have hlin' : LinearIndependent ℂ (fun j : {j : Fin (r + 1) // j ≠ 0} ↦
          WithLp.toLp 2 (e.symm (z, g') j.1)) := by
        let f : Fin r ≃ {j : Fin (r + 1) // j ≠ 0} :=
          { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
            invFun := fun j ↦ j.1.pred j.2
            left_inv := fun i ↦ Fin.pred_succ i
            right_inv := fun j ↦ Subtype.ext (Fin.succ_pred j.1 j.2) }
        have hcomp : ((fun j : {j : Fin (r + 1) // j ≠ 0} ↦
            WithLp.toLp 2 (e.symm (z, g') j.1)) ∘ f) =
            fun i : Fin r ↦ WithLp.toLp 2 (g' i) := by funext i; simp [f, e]
        exact (linearIndependent_equiv f).mp (hcomp.symm ▸ hg')
      have hS' : Submodule.span ℂ (Set.range fun j : {j : Fin (r + 1) // j ≠ 0} ↦
          WithLp.toLp 2 (e.symm (z, g') j.1)) = S := by
        congr 1; ext w; simp only [Set.mem_range]
        constructor
        · rintro ⟨⟨j, hj⟩, rfl⟩
          obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj
          exact ⟨i, by simp [e]⟩
        · rintro ⟨i, rfl⟩; exact ⟨⟨i.succ, Fin.succ_ne_zero i⟩, by simp [e]⟩
      have h0_eq : e.symm (z, g') 0 = z := by simp [e]
      have hu' : (Submodule.span ℂ (Set.range fun j : {j : Fin (r + 1) // j ≠ 0} ↦
          WithLp.toLp 2 (e.symm (z, g') j.1)))ᗮ.starProjection
          (WithLp.toLp 2 (e.symm (z, g') 0)) ≠ 0 := by rwa [hS', h0_eq]
      have hschur := (gram_isUnit_and_inv_diag_eq_orthProj (e.symm (z, g')) 0 hlin' hu').2
      have hscale := (activeChannelMatrix_channelVec_scale hβ (e.symm (z, g')) 0).2
      dsimp only [F]
      rw [hscale, hschur, ENNReal.ofReal_mul (inv_nonneg.mpr (hβ 0).le)]
      congr 2; rw [hS', h0_eq, ← hUnorm z]
    have hmeas_inv_comp :
        Measurable (fun z : Fin M → ℂ ↦ ENNReal.ofReal (vecNorm2 (U *ᵥ z) ^ 2)⁻¹) :=
      ENNReal.measurable_ofReal.comp hmeas_comp.inv
    rw [lintegral_congr_ae hcongr, lintegral_const_mul _ hmeas_inv_comp]
    congr 1
    rw [← hmap_norm]
    exact (lintegral_map (f := fun t : ℝ ↦ ENNReal.ofReal t⁻¹)
      (ENNReal.measurable_ofReal.comp measurable_inv) hmeas_comp).symm
  rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]

private lemma lintegral_inv_gram_diag_rayleigh_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (hcard : Fintype.card ι ≤ M) {β : ι → ℝ} (hβ : ∀ j, 0 < β j)
    (gBar : ι → Fin M → ℂ) (k : ι) :
    ∫⁻ g : ι → Fin M → ℂ,
        ENNReal.ofReal (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
          (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ k k).re
        ∂(jointRicianMeasure 0 gBar) =
      ENNReal.ofReal (β k)⁻¹ *
        ∫⁻ t : ℝ, ENNReal.ofReal t⁻¹ ∂(gammaMeasure ((M - Fintype.card ι + 1 : ℕ) : ℝ) 1) := by
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨k⟩
  obtain ⟨r, hr_card⟩ : ∃ r : ℕ, Fintype.card ι = r + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have hr_le : r + 1 ≤ M := by omega
  have hdim_eq : M - Fintype.card ι + 1 = M - r := by omega
  let eqv0 : Fin (r + 1) ≃ ι := (Fintype.equivFinOfCardEq hr_card).symm
  let eqv : Fin (r + 1) ≃ ι := (Equiv.swap (0 : Fin (r + 1)) (eqv0.symm k)).trans eqv0
  have heqv0 : eqv 0 = k := by simp [eqv]
  let ν : Measure (Fin M → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Fin M → ℂ) eqv)
      (Measure.pi fun _ : Fin (r + 1) ↦ ν) (Measure.pi fun _ : ι ↦ ν) :=
    measurePreserving_piCongrLeft (fun _ : ι ↦ ν) eqv
  let F : (ι → Fin M → ℂ) → ℝ≥0∞ := fun g ↦
    ENNReal.ofReal (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
      (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ k k).re
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp (measurable_inv_gram_diag_re β k)
  rw [jointRicianMeasure_zero, ← hmp.lintegral_comp hF_meas]
  have hcomp : ∀ g : Fin (r + 1) → Fin M → ℂ,
      F (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Fin M → ℂ) eqv g) =
        ENNReal.ofReal (((activeChannelMatrix fun j : Fin (r + 1) ↦
            channelVec (β (eqv j)) (g j))ᴴ *
          (activeChannelMatrix fun j : Fin (r + 1) ↦
            channelVec (β (eqv j)) (g j)))⁻¹ 0 0).re := by
    intro g
    let g' : ι → Fin M → ℂ := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Fin M → ℂ) eqv g
    have hg'_eq : ∀ i : Fin (r + 1), g' (eqv i) = g i := fun i ↦ by
      simp [g', MeasurableEquiv.piCongrLeft]
    let A : Matrix ι ι ℂ := (activeChannelMatrix fun j ↦ channelVec (β j) (g' j))ᴴ *
      (activeChannelMatrix fun j ↦ channelVec (β j) (g' j))
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
      (activeChannelMatrix fun j ↦ channelVec (β (eqv j)) (g j))ᴴ *
      (activeChannelMatrix fun j ↦ channelVec (β (eqv j)) (g j))
    have hB_eq : B = A.submatrix eqv eqv := by
      ext i j
      simp only [A, B, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        activeChannelMatrix_apply, hg'_eq]
    have hinv_sub : B⁻¹ = A⁻¹.submatrix eqv eqv := by
      rw [hB_eq, Matrix.inv_submatrix_equiv]
    have h00 : B⁻¹ 0 0 = A⁻¹ k k := by
      rw [hinv_sub, Matrix.submatrix_apply, heqv0]
    dsimp only [F, g', A, B] at h00 ⊢
    rw [h00]
  simp_rw [hcomp]
  have hfin := lintegral_inv_gram_diag_rayleigh_fin hr_le
    (fun j ↦ hβ (eqv j)) (fun j ↦ gBar (eqv j))
  rw [jointRicianMeasure_zero, heqv0] at hfin
  rw [hdim_eq]
  exact hfin

/-- Exact complex Wishart inverse-Gram diagonal expectation under Rayleigh fading (`G = 0`,
`K_n < M`, Section II-A, eq. (13)): `[(H^H H)⁻¹]_{k,k}` is integrable with exact mean
`1 / (β_k (M - K_n))`. -/
theorem integral_inv_gram_diag_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (hcard : Fintype.card ι < M) {β : ι → ℝ} (hβ : ∀ j, 0 < β j)
    (gBar : ι → Fin M → ℂ) (k : ι) :
    Integrable (fun g : ι → Fin M → ℂ ↦
        (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
          (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ k k).re)
        (jointRicianMeasure 0 gBar) ∧
      ∫ g : ι → Fin M → ℂ,
          (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
            (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ k k).re
          ∂(jointRicianMeasure 0 gBar) =
        1 / (β k * ((M : ℝ) - (Fintype.card ι : ℝ))) := by
  let X : (ι → Fin M → ℂ) → ℝ := fun g ↦
    (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
      (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ k k).re
  have hX_meas : Measurable X := measurable_inv_gram_diag_re β k
  have hX_nn : ∀ g, 0 ≤ X g := fun g ↦ inv_gram_diag_re_nonneg _ k
  have hν_ge2 : 2 ≤ M - Fintype.card ι + 1 := by omega
  have hν_pos : (0 : ℝ) < ((M - Fintype.card ι + 1 : ℕ) : ℝ) := by positivity
  have h1lt : (1 : ℝ) < ((M - Fintype.card ι + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < M - Fintype.card ι + 1 by omega)
  have hint_gamma : Integrable (fun t : ℝ ↦ t⁻¹)
      (gammaMeasure ((M - Fintype.card ι + 1 : ℕ) : ℝ) 1) := by
    have h := (integrable_inv_pow_gammaMeasure_iff hν_pos zero_lt_one 1).mpr (by simpa using h1lt)
    simpa [pow_one] using h
  have hval_gamma : ∫ t : ℝ, t⁻¹ ∂(gammaMeasure ((M - Fintype.card ι + 1 : ℕ) : ℝ) 1) =
      1 / ((M : ℝ) - (Fintype.card ι : ℝ)) := by
    have h := integral_inv_sq_vecNorm2_stdComplexGaussian hν_ge2
    have hmeas_sq : Measurable (fun z : Fin (M - Fintype.card ι + 1) → ℂ ↦ vecNorm2 z ^ 2) := by
      have hfn : (fun z : Fin (M - Fintype.card ι + 1) → ℂ ↦ vecNorm2 z ^ 2) =
          fun z ↦ ∑ m, ‖z m‖ ^ 2 := funext sq_vecNorm2
      rw [hfn]; fun_prop
    have hmap := integral_map hmeas_sq.aemeasurable
      (μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin (M - Fintype.card ι + 1))
        (Fin (M - Fintype.card ι + 1)) ℂ)) measurable_inv.aestronglyMeasurable
    rw [map_sq_vecNorm2_stdComplexGaussian (by omega)] at hmap
    rw [hmap, h]
    have hcast : (((M - Fintype.card ι + 1 : ℕ) : ℝ) - 1) = (M : ℝ) - (Fintype.card ι : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hcard.le, Nat.cast_one]; ring
    rw [hcast]
  have hlint_gamma : ∫⁻ t : ℝ, ENNReal.ofReal t⁻¹
      ∂(gammaMeasure ((M - Fintype.card ι + 1 : ℕ) : ℝ) 1) =
      ENNReal.ofReal (1 / ((M : ℝ) - (Fintype.card ι : ℝ))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_gamma
      ((ae_pos_gammaMeasure _ _).mono fun _ ht ↦ inv_nonneg.mpr ht.le), hval_gamma]
  have hlint := lintegral_inv_gram_diag_rayleigh_core hcard.le hβ gBar k
  rw [hlint_gamma, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hβ k).le)] at hlint
  have hmean_eq : (β k)⁻¹ * (1 / ((M : ℝ) - (Fintype.card ι : ℝ))) =
      1 / (β k * ((M : ℝ) - (Fintype.card ι : ℝ))) := by
    rw [one_div, one_div, mul_inv]
  rw [hmean_eq] at hlint
  have hfin : ∫⁻ g, ENNReal.ofReal (X g) ∂(jointRicianMeasure 0 gBar) < ⊤ := by
    rw [hlint]; exact ENNReal.ofReal_lt_top
  have hintX : Integrable X (jointRicianMeasure 0 gBar) := by
    refine ⟨hX_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hX_nn)]
    exact hfin
  refine ⟨hintX, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hX_nn)
    hX_meas.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal]
  have hMK : (0 : ℝ) < (M : ℝ) - (Fintype.card ι : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hcard)
  exact div_nonneg zero_le_one (mul_nonneg (hβ k).le hMK.le)

/-- Genuine Rayleigh ergodic ZF rate lower bound (Section II-A, eq. (13)) for `K_n < M` under
`jointRicianMeasure 0`: connects `ergodicSlotRate` directly to the closed-form lower bound via
almost-sure Gram invertibility, complex Wishart Schur-complement expectation
`integral_inv_gram_diag_rayleigh`, and Jensen's inequality `jensen_logb_one_add_div`. -/
theorem rayleigh_ergodic_rate_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (hcard : Fintype.card ι < M)
    {a p σSq β₀ : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hσ : 0 < σSq) (hβ₀ : 0 < β₀)
    (α : ℝ) (q : PlanePos) (d : ι → PlanePos) {z : ℝ} (hz : z ≠ 0)
    (gBar : ι → Fin M → ℂ) (k : ι) :
    a * Real.logb 2 (1 + ((M : ℝ) - (Fintype.card ι : ℝ)) * p * refSNR β₀ σSq /
        (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2)) ≤
      ergodicSlotRate a p σSq (fun j ↦ pathLossGain β₀ α q (d j) z)
        (jointRicianMeasure 0 gBar) k := by
  let β : ι → ℝ := fun j ↦ pathLossGain β₀ α q (d j) z
  have hβ : ∀ j, 0 < β j := fun j ↦ pathLossGain_pos hβ₀ α q (d j) hz
  let μ := jointRicianMeasure 0 gBar
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointRicianMeasure 0 gBar
  let X : (ι → Fin M → ℂ) → ℝ := fun g ↦
    (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
      (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ k k).re
  have hae_unit := ae_isUnit_gram_rayleigh hcard.le hβ gBar
  have hX_pos : ∀ᵐ g ∂μ, 0 < X g := hae_unit.mono fun g hg ↦ inv_gram_diag_re_pos hg k
  obtain ⟨hX_int, hX_mean⟩ := integral_inv_gram_diag_rayleigh hcard hβ gBar k
  have hbeam_ae : ∀ᵐ g ∂μ,
      Real.logb 2 (1 + beamSNR p σSq
        (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) k)
        (channelVec (β k) (g k))) =
      Real.logb 2 (1 + (p / σSq) / X g) := by
    filter_upwards [hae_unit] with g hg
    have hsnr := beamSNR_zfBeamVec p σSq hg k
    have hcol : (fun m ↦ (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) m k) =
        channelVec (β k) (g k) := funext fun m ↦ activeChannelMatrix_apply _ m k
    rw [hcol] at hsnr
    rw [hsnr, zfSNRFormula_apply]
    congr 2; dsimp [X]; ring
  have hnorm_dom : ∀ g : ι → Fin M → ℂ,
      ‖Real.logb 2 (1 + beamSNR p σSq
        (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) k)
        (channelVec (β k) (g k)))‖ ≤
      ((p * β k) / (σSq * Real.log 2)) * vecNorm2 (g k) ^ 2 := by
    intro g
    set H := activeChannelMatrix fun j ↦ channelVec (β j) (g j)
    have hsnr_nn : 0 ≤ beamSNR p σSq (zfBeamVec H k) (channelVec (β k) (g k)) := by
      rw [beamSNR_apply]; positivity
    have hsnr_le : beamSNR p σSq (zfBeamVec H k) (channelVec (β k) (g k)) ≤
        (p * β k / σSq) * vecNorm2 (g k) ^ 2 := by
      rw [beamSNR_apply]
      have hcs := norm_vecInner_le (zfBeamVec H k) (channelVec (β k) (g k))
      have hw_le1 : vecNorm2 (zfBeamVec H k) ≤ 1 := by
        by_cases hU : IsUnit (Hᴴ * H)
        · exact (vecNorm2_zfBeamVec hU k).le
        · have hdet : ¬ IsUnit (Hᴴ * H).det := by rwa [Matrix.isUnit_iff_isUnit_det] at hU
          have h0 : zfBeamVec H k = 0 := by
            ext m; simp [zfBeamVec_apply, zfRawVec_apply, zfRawMatrix_apply,
              Matrix.nonsing_inv_apply_not_isUnit _ hdet]
          rw [h0]; simp [vecNorm2_apply]
      have hhk_norm : vecNorm2 (channelVec (β k) (g k)) ^ 2 = β k * vecNorm2 (g k) ^ 2 := by
        rw [sq_vecNorm2, sq_vecNorm2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [channelVec_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hβ k).le]
      have hin_le : ‖vecInner (zfBeamVec H k) (channelVec (β k) (g k))‖ ^ 2 ≤
          β k * vecNorm2 (g k) ^ 2 := by
        have h1 : ‖vecInner (zfBeamVec H k) (channelVec (β k) (g k))‖ ≤
            vecNorm2 (channelVec (β k) (g k)) :=
          hcs.trans (by nlinarith [vecNorm2_nonneg (channelVec (β k) (g k))])
        have h2 : ‖vecInner (zfBeamVec H k) (channelVec (β k) (g k))‖ ^ 2 ≤
            vecNorm2 (channelVec (β k) (g k)) ^ 2 := by
          nlinarith [norm_nonneg (vecInner (zfBeamVec H k) (channelVec (β k) (g k))),
            vecNorm2_nonneg (channelVec (β k) (g k))]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hin_le hp
      have hdiv := div_le_div_of_nonneg_right hmul hσ.le
      linarith [show p * (β k * vecNorm2 (g k) ^ 2) / σSq =
          (p * β k / σSq) * vecNorm2 (g k) ^ 2 by ring]
    have hlog_nn : 0 ≤ Real.logb 2 (1 + beamSNR p σSq (zfBeamVec H k) (channelVec (β k) (g k))) :=
      Real.logb_nonneg one_lt_two (by linarith)
    rw [Real.norm_of_nonneg hlog_nn, Real.logb]
    have hlog_le : Real.log (1 + beamSNR p σSq (zfBeamVec H k) (channelVec (β k) (g k))) ≤
        beamSNR p σSq (zfBeamVec H k) (channelVec (β k) (g k)) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith :
        0 < 1 + beamSNR p σSq (zfBeamVec H k) (channelVec (β k) (g k)))]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    calc
      Real.log (1 + beamSNR p σSq (zfBeamVec H k) (channelVec (β k) (g k))) / Real.log 2
          ≤ ((p * β k / σSq) * vecNorm2 (g k) ^ 2) / Real.log 2 :=
            div_le_div_of_nonneg_right (hlog_le.trans hsnr_le) hlog2.le
      _ = ((p * β k) / (σSq * Real.log 2)) * vecNorm2 (g k) ^ 2 := by ring
  have hint_gk : Integrable (fun g : ι → Fin M → ℂ ↦ vecNorm2 (g k) ^ 2) μ := by
    have hmp_k : MeasurePreserving (fun g : ι → Fin M → ℂ ↦ g k) μ
        (properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)) := by
      dsimp only [μ]; rw [jointRicianMeasure_zero]
      exact measurePreserving_eval (fun _ : ι ↦
        properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)) k
    have hint_single : Integrable (fun v : Fin M → ℂ ↦ vecNorm2 v ^ 2)
        (properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)) := by
      have hfn : (fun v : Fin M → ℂ ↦ vecNorm2 v ^ 2) = fun v ↦ ∑ m : Fin M, ‖v m‖ ^ 2 :=
        funext sq_vecNorm2
      rw [hfn]
      exact integrable_finsetSum Finset.univ fun m _ ↦ by
        simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure
          0 (1 : Matrix (Fin M) (Fin M) ℂ) m
    exact hmp_k.integrable_comp_of_integrable hint_single
  have hlog_meas : Measurable (fun g : ι → Fin M → ℂ ↦
      Real.logb 2 (1 + beamSNR p σSq
        (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) k)
        (channelVec (β k) (g k)))) :=
    (Real.measurable_log.comp (measurable_const.add (measurable_zfBeamSNR p σSq β k))).div_const _
  have hint_beam : Integrable (fun g : ι → Fin M → ℂ ↦
      Real.logb 2 (1 + beamSNR p σSq
        (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) k)
        (channelVec (β k) (g k)))) μ :=
    (hint_gk.const_mul _).mono' hlog_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hnorm_dom)
  have hint_jensen : Integrable (fun g ↦ Real.logb 2 (1 + (p / σSq) / X g)) μ :=
    hint_beam.congr hbeam_ae
  rw [ergodicSlotRate_def]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [integral_congr_ae hbeam_ae]
  refine le_trans ?_ (jensen_logb_one_add_div (div_nonneg hp hσ.le) hX_pos hX_int hint_jensen)
  rw [hX_mean, refSNR_apply]
  have hd : 0 < uavDist q (d k) z := uavDist_pos_of_ne_zero q (d k) hz
  have hden_pos : 0 < (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) := by
    rw [← uavDist_rpow]; exact Real.rpow_pos_of_pos hd α
  have hMK : (M : ℝ) - (Fintype.card ι : ℝ) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hcard)).ne'
  have hβk : β k = β₀ / (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) := pathLossGain_eq_div β₀ α q (d k) hz
  have harg : 1 + ((M : ℝ) - (Fintype.card ι : ℝ)) * p * (β₀ / σSq) /
        (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) =
      1 + (p / σSq) / (1 / (β k * ((M : ℝ) - (Fintype.card ι : ℝ)))) := by
    rw [hβk]; field_simp [hβ₀.ne', hσ.ne', hden_pos.ne', hMK]
  rw [harg]

/-- Direct bridge connecting the closed-form slot rate approximation `approxSlotRate` (eqs.
(14)–(15)) to the exact Rayleigh ergodic ZF rate `ergodicSlotRate` whenever `2 ≤ K_n < M` and
sensor `k` is active in slot `n`. -/
theorem approxSlotRate_le_ergodicSlotRate_rayleigh {K N : ℕ} {M : ℕ}
    {σSq β₀ : ℝ} (hσ : 0 < σSq) (hβ₀ : 0 < β₀) (α : ℝ)
    (d : Fin K → PlanePos) (z : Fin N → ℝ) (q : Fin N → PlanePos)
    (a p : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N)
    (hz : z n ≠ 0) (hp : 0 ≤ p k n)
    (hact : k ∈ activeUsers fun j ↦ a j n)
    (hKn2 : 2 ≤ numActiveUsers fun j ↦ a j n) (hKnM : (numActiveUsers fun j ↦ a j n) < M)
    (gBar : {j : Fin K // j ∈ activeUsers fun i ↦ a i n} → Fin M → ℂ) :
    approxSlotRate M (refSNR β₀ σSq) α d z q a p k n ≤
      ergodicSlotRate (a k n) (p k n) σSq
        (fun j : {j : Fin K // j ∈ activeUsers fun i ↦ a i n} ↦
          pathLossGain β₀ α (q n) (d j.1) (z n))
        (jointRicianMeasure 0 gBar) ⟨k, hact⟩ := by
  have hak : a k n = 1 := (mem_activeUsers_iff (a := fun j ↦ a j n) (k := k)).mp hact
  have hcard_eq : Fintype.card {j : Fin K // j ∈ activeUsers fun i ↦ a i n} =
      numActiveUsers fun j ↦ a j n := by
    rw [Fintype.card_coe, numActiveUsers_apply]
  have hcard_lt : Fintype.card {j : Fin K // j ∈ activeUsers fun i ↦ a i n} < M :=
    hcard_eq.symm ▸ hKnM
  have hlb := rayleigh_ergodic_rate_lower_bound hcard_lt (by linarith : 0 ≤ a k n) hp hσ hβ₀ α
    (q n) (fun j ↦ d j.1) hz gBar ⟨k, hact⟩
  rw [approxSlotRate_apply, muxGain_of_two_le M hKn2]
  simpa only [hcard_eq] using hlb

/-- Distributional counterexample at the ZF boundary `K_n = M = 2` under Rayleigh fading (`G = 0`)
with distinct sensors `d_0 = (-1, 0) ≠ (1, 0) = d_1`: the channel Gram matrix `H^H H` is invertible
almost surely, yet `𝔼[[(H^H H)⁻¹]_{0,0}] = ∞` (`lintegral = ⊤`, not `Integrable`), disproving the
finite inverse-Gram expectation step in eq. (13) at `K_n = M` without relying on measure-zero
singular realizations or `0 / 0 = 0`. -/
theorem rayleigh_eq13_k_eq_M_divergent_counterexample :
    let d : Fin 2 → PlanePos := ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]]
    let q : PlanePos := WithLp.toLp 2 ![0, 0]
    let β : Fin 2 → ℝ := fun j ↦ pathLossGain 1 2 q (d j) 1
    let gBar : Fin 2 → Fin 2 → ℂ := fun _ ↦ losVec fun _ ↦ (0 : ℝ)
    d 0 ≠ d 1 ∧
    (∀ᵐ g : Fin 2 → Fin 2 → ℂ ∂(jointRicianMeasure 0 gBar),
      IsUnit ((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
        (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))) ∧
    ∫⁻ g : Fin 2 → Fin 2 → ℂ,
        ENNReal.ofReal (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
          (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ 0 0).re
        ∂(jointRicianMeasure 0 gBar) = ⊤ ∧
    ¬ Integrable (fun g : Fin 2 → Fin 2 → ℂ ↦
        (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
          (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ 0 0).re)
        (jointRicianMeasure 0 gBar) := by
  intro d q β gBar
  have hd_ne : d 0 ≠ d 1 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; norm_num [d] at this
  have hβ : ∀ j : Fin 2, 0 < β j := fun j ↦ pathLossGain_pos one_pos 2 q (d j) one_ne_zero
  have hae := ae_isUnit_gram_rayleigh (M := 2) (by simp) hβ gBar
  have hnot_int_gamma : ¬ Integrable (fun t : ℝ ↦ t⁻¹) (gammaMeasure (1 : ℝ) 1) := by
    have hiff := integrable_inv_pow_gammaMeasure_iff zero_lt_one zero_lt_one 1
    simp only [pow_one, Nat.cast_one, lt_self_iff_false, iff_false] at hiff
    exact hiff
  have hlint_gamma_top : ∫⁻ t : ℝ, ENNReal.ofReal t⁻¹ ∂(gammaMeasure (1 : ℝ) 1) = ⊤ := by
    by_contra hne
    have hlt : ∫⁻ t : ℝ, ENNReal.ofReal t⁻¹ ∂(gammaMeasure (1 : ℝ) 1) < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    apply hnot_int_gamma
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      ((ae_pos_gammaMeasure 1 1).mono fun _ ht ↦ inv_nonneg.mpr ht.le)]
    exact hlt
  have hlint_top : ∫⁻ g : Fin 2 → Fin 2 → ℂ,
      ENNReal.ofReal (((activeChannelMatrix fun j ↦ channelVec (β j) (g j))ᴴ *
        (activeChannelMatrix fun j ↦ channelVec (β j) (g j)))⁻¹ 0 0).re
      ∂(jointRicianMeasure 0 gBar) = ⊤ := by
    have hcore := lintegral_inv_gram_diag_rayleigh_core (M := 2) (by simp) hβ gBar 0
    have hcard_one : ((2 - Fintype.card (Fin 2) + 1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hcard_one, hlint_gamma_top] at hcore
    have hpos_coef : ENNReal.ofReal (β 0)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hβ 0))).ne'
    rw [hcore, ENNReal.mul_top hpos_coef]
  refine ⟨hd_ne, hae, hlint_top, fun hint ↦ ?_⟩
  have hfin := hint.2
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun g ↦
    inv_gram_diag_re_nonneg _ 0), hlint_top] at hfin
  exact lt_irrefl ⊤ hfin

/-- Distributional counterexample for general Rician fading (`G = 100 > 0`) strictly inside the
multi-user ZF regime `2 ≤ K_n < M` (`M = 3, K_n = 2`) with distinct sensors `d_0 = (-1, 0) ≠
(1, 0) = d_1` and collinear unit-modulus LoS vectors `gBar_0 = gBar_1`: the true ergodic ZF slot
rate `ergodicSlotRate` under `jointRicianMeasure 100 gBar` is strictly smaller than eq. (13)'s
claimed lower bound `log_2(1 + (M - K_n) p γ_0 / (z^2 + ‖q - d_0‖^2)^{α/2})`. -/
theorem rician_eq13_positive_G_counterexample :
    let d : Fin 2 → PlanePos := ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]]
    let q : PlanePos := WithLp.toLp 2 ![0, 0]
    let β : Fin 2 → ℝ := fun j ↦ pathLossGain 1 2 q (d j) 1
    let gBar : Fin 2 → Fin 3 → ℂ := fun _ ↦ losVec fun _ ↦ (0 : ℝ)
    d 0 ≠ d 1 ∧
    ergodicSlotRate 1 1 1 β (jointRicianMeasure 100 gBar) 0 <
      Real.logb 2 (1 + ((3 : ℝ) - 2) * 1 * refSNR 1 1 /
        ((1 : ℝ) ^ 2 + ‖q - d 0‖ ^ 2) ^ ((2 : ℝ) / 2)) := by
  intro d q β gBar
  have hd_ne : d 0 ≠ d 1 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; norm_num [d] at this
  have hnorm0 : ‖q - d 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q, d]
  have hnorm1 : ‖q - d 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q, d]
  have hβ0 : β 0 = 1 / 2 := by
    dsimp [β]; rw [pathLossGain_eq_div 1 2 q (d 0) one_ne_zero, hnorm0]; norm_num
  have hβ1 : β 1 = 1 / 2 := by
    dsimp [β]; rw [pathLossGain_eq_div 1 2 q (d 1) one_ne_zero, hnorm1]; norm_num
  let μ := jointRicianMeasure 100 gBar
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointRicianMeasure 100 gBar
  let meanVec : Fin 3 → ℂ := fun m ↦ (Real.sqrt (100 / (100 + 1)) : ℂ) * gBar 0 m
  let covMat : Matrix (Fin 3) (Fin 3) ℂ :=
    (((1 / (100 + 1 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
  have hcov_psd : covMat.PosSemidef := by
    have hpos : (0 : ℂ) ≤ ((1 / (100 + 1 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.le_def]; norm_num
    exact (Matrix.PosSemidef.one (n := Fin 3) (R := ℂ)).smul hpos
  have hlaw_k : ∀ k : Fin 2, MeasurePreserving (fun g : Fin 2 → Fin 3 → ℂ ↦ g k) μ
      (properComplexGaussianMeasure meanVec covMat) := fun k ↦ by
    have hgk : ricianSmallScaleMeasure 100 (gBar k) =
        properComplexGaussianMeasure meanVec covMat := ricianSmallScaleMeasure_def 100 (gBar k)
    have hμeq : μ = Measure.pi fun j : Fin 2 ↦ ricianSmallScaleMeasure 100 (gBar j) :=
      jointRicianMeasure_def 100 gBar
    rw [← hgk, hμeq]
    exact @MeasureTheory.measurePreserving_eval _ _ _ _
      (fun j : Fin 2 ↦ ricianSmallScaleMeasure 100 (gBar j))
      (fun j : Fin 2 ↦ isProbabilityMeasure_ricianSmallScaleMeasure 100 (gBar j)) k
  let domFun : (Fin 2 → Fin 3 → ℂ) → ℝ := fun g ↦
    (1 / Real.log 2) * (vecNorm2 (fun m ↦ g 0 m - meanVec m) ^ 2 +
      vecNorm2 (fun m ↦ g 1 m - meanVec m) ^ 2)
  have hpw : ∀ g : Fin 2 → Fin 3 → ℂ,
      Real.logb 2 (1 + beamSNR 1 1
        (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) 0)
        (channelVec (β 0) (g 0))) ≤ domFun g := by
    intro g
    set H := activeChannelMatrix fun j ↦ channelVec (β j) (g j)
    have hsnr_nn : 0 ≤ beamSNR 1 1 (zfBeamVec H 0) (channelVec (β 0) (g 0)) := by
      rw [beamSNR_apply]; positivity
    have hsnr_le : beamSNR 1 1 (zfBeamVec H 0) (channelVec (β 0) (g 0)) ≤
        vecNorm2 (fun m ↦ g 0 m - meanVec m) ^ 2 + vecNorm2 (fun m ↦ g 1 m - meanVec m) ^ 2 := by
      by_cases hU : IsUnit (Hᴴ * H)
      · have horth1 : vecInner (zfBeamVec H 0) (channelVec (β 1) (g 1)) = 0 := by
          have hcol1 : (fun m ↦ H m 1) = channelVec (β 1) (g 1) :=
            funext fun m ↦ activeChannelMatrix_apply _ m 1
          rw [← hcol1]; exact vecInner_zfBeamVec_col_of_ne hU Fin.zero_ne_one.symm
        have hlin_sub : vecInner (zfBeamVec H 0) (channelVec (β 0) (g 0)) =
            (Real.sqrt (1 / 2) : ℂ) * vecInner (zfBeamVec H 0) (fun m ↦ g 0 m - g 1 m) := by
          have h0 : vecInner (zfBeamVec H 0) (channelVec (β 0) (g 0)) =
              (Real.sqrt (1 / 2) : ℂ) * vecInner (zfBeamVec H 0) (g 0) := by
            rw [vecInner_apply, vecInner_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [channelVec_apply, hβ0]; ring
          have h1 : vecInner (zfBeamVec H 0) (g 1) = 0 := by
            have h1' : (Real.sqrt (1 / 2) : ℂ) * vecInner (zfBeamVec H 0) (g 1) = 0 := by
              have hs : vecInner (zfBeamVec H 0) (channelVec (β 1) (g 1)) =
                  (Real.sqrt (1 / 2) : ℂ) * vecInner (zfBeamVec H 0) (g 1) := by
                rw [vecInner_apply, vecInner_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [channelVec_apply, hβ1]; ring
              exact hs.symm.trans horth1
            exact (mul_eq_zero.mp h1').resolve_left
              (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
          rw [h0]; congr 1
          have hsub : vecInner (zfBeamVec H 0) (fun m ↦ g 0 m - g 1 m) =
              vecInner (zfBeamVec H 0) (g 0) - vecInner (zfBeamVec H 0) (g 1) := by
            simp only [vecInner_apply, mul_sub, Finset.sum_sub_distrib]
          rw [hsub, h1, sub_zero]
        have hcs := norm_vecInner_le (zfBeamVec H 0) (fun m ↦ g 0 m - g 1 m)
        rw [vecNorm2_zfBeamVec hU 0, one_mul] at hcs
        have hnorm_diff : vecNorm2 (fun m ↦ g 0 m - g 1 m) ^ 2 ≤
            2 * vecNorm2 (fun m ↦ g 0 m - meanVec m) ^ 2 +
            2 * vecNorm2 (fun m ↦ g 1 m - meanVec m) ^ 2 := by
          rw [sq_vecNorm2, sq_vecNorm2, sq_vecNorm2, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have htri : ‖g 0 m - g 1 m‖ ≤ ‖g 0 m - meanVec m‖ + ‖g 1 m - meanVec m‖ := by
            calc
              ‖g 0 m - g 1 m‖ = ‖(g 0 m - meanVec m) - (g 1 m - meanVec m)‖ := by ring_nf
              _ ≤ ‖g 0 m - meanVec m‖ + ‖g 1 m - meanVec m‖ := norm_sub_le _ _
          nlinarith [norm_nonneg (g 0 m - g 1 m), norm_nonneg (g 0 m - meanVec m),
            norm_nonneg (g 1 m - meanVec m),
            sq_nonneg (‖g 0 m - meanVec m‖ - ‖g 1 m - meanVec m‖)]
        rw [beamSNR_apply, one_mul, div_one, hlin_sub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num)]
        have hcs2 : ‖vecInner (zfBeamVec H 0) (fun m ↦ g 0 m - g 1 m)‖ ^ 2 ≤
            vecNorm2 (fun m ↦ g 0 m - g 1 m) ^ 2 := by
          nlinarith [norm_nonneg (vecInner (zfBeamVec H 0) (fun m ↦ g 0 m - g 1 m)),
            vecNorm2_nonneg (fun m ↦ g 0 m - g 1 m)]
        linarith
      · have hdet : ¬ IsUnit (Hᴴ * H).det := by rwa [Matrix.isUnit_iff_isUnit_det] at hU
        have h0 : zfBeamVec H 0 = 0 := by
          ext m; simp [zfBeamVec_apply, zfRawVec_apply, zfRawMatrix_apply,
            Matrix.nonsing_inv_apply_not_isUnit _ hdet]
        have hzero : 1 * ‖vecInner (0 : Fin 3 → ℂ) (channelVec (β 0) (g 0))‖ ^ 2 / 1 = 0 := by
          simp [vecInner_apply]
        rw [beamSNR_apply, h0, hzero]; positivity
    have hlog_le : Real.log (1 + beamSNR 1 1 (zfBeamVec H 0) (channelVec (β 0) (g 0))) ≤
        beamSNR 1 1 (zfBeamVec H 0) (channelVec (β 0) (g 0)) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith :
        0 < 1 + beamSNR 1 1 (zfBeamVec H 0) (channelVec (β 0) (g 0)))]
    rw [Real.logb]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    calc
      Real.log (1 + beamSNR 1 1 (zfBeamVec H 0) (channelVec (β 0) (g 0))) / Real.log 2
          ≤ (vecNorm2 (fun m ↦ g 0 m - meanVec m) ^ 2 +
              vecNorm2 (fun m ↦ g 1 m - meanVec m) ^ 2) / Real.log 2 :=
            div_le_div_of_nonneg_right (hlog_le.trans hsnr_le) hlog2.le
      _ = domFun g := by dsimp [domFun]; ring
  let qFun : (Fin 3 → ℂ) → ℝ := fun v ↦ vecNorm2 (fun m ↦ v m - meanVec m) ^ 2
  have hint_single : Integrable qFun (properComplexGaussianMeasure meanVec covMat) := by
    have hfn : qFun = fun v ↦ ∑ m : Fin 3, ‖v m - meanVec m‖ ^ 2 :=
      funext fun v ↦ sq_vecNorm2 _
    rw [hfn]
    exact integrable_finsetSum Finset.univ fun m _ ↦
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure meanVec covMat m
  have hint0 : Integrable (fun g : Fin 2 → Fin 3 → ℂ ↦ qFun (g 0)) μ :=
    (hlaw_k 0).integrable_comp_of_integrable hint_single
  have hint1 : Integrable (fun g : Fin 2 → Fin 3 → ℂ ↦ qFun (g 1)) μ :=
    (hlaw_k 1).integrable_comp_of_integrable hint_single
  have hint_dom : Integrable domFun μ := (hint0.add hint1).const_mul _
  have hval_single : ∫ v : Fin 3 → ℂ, qFun v
      ∂(properComplexGaussianMeasure meanVec covMat) = 3 / 101 := by
    have hfn : qFun = fun v ↦ ∑ m : Fin 3, ‖v m - meanVec m‖ ^ 2 :=
      funext fun v ↦ sq_vecNorm2 _
    rw [hfn, integral_finsetSum Finset.univ fun m _ ↦
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure meanVec covMat m]
    have hterm : ∀ m : Fin 3, ∫ v : Fin 3 → ℂ, ‖v m - meanVec m‖ ^ 2
        ∂(properComplexGaussianMeasure meanVec covMat) = 1 / 101 := fun m ↦ by
      rw [integral_norm_sq_sub_eval_properComplexGaussianMeasure meanVec hcov_psd m]
      simp [covMat]; norm_num
    simp_rw [hterm]; norm_num
  have hdom_int : ∫ g, domFun g ∂μ = 6 / (101 * Real.log 2) := by
    change ∫ g, (1 / Real.log 2) * (qFun (g 0) + qFun (g 1)) ∂μ = 6 / (101 * Real.log 2)
    rw [integral_const_mul, integral_add hint0 hint1]
    have hi0 : ∫ g, qFun (g 0) ∂μ = 3 / 101 := by
      have hm0 : AEStronglyMeasurable qFun (μ.map fun g : Fin 2 → Fin 3 → ℂ ↦ g 0) := by
        rw [(hlaw_k 0).map_eq]; exact hint_single.aestronglyMeasurable
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hm0, (hlaw_k 0).map_eq, hval_single]
    have hi1 : ∫ g, qFun (g 1) ∂μ = 3 / 101 := by
      have hm1 : AEStronglyMeasurable qFun (μ.map fun g : Fin 2 → Fin 3 → ℂ ↦ g 1) := by
        rw [(hlaw_k 1).map_eq]; exact hint_single.aestronglyMeasurable
      rw [← integral_map (measurable_pi_apply 1).aemeasurable hm1, (hlaw_k 1).map_eq, hval_single]
    rw [hi0, hi1]; ring
  have hlog_meas : Measurable (fun g : Fin 2 → Fin 3 → ℂ ↦
      Real.logb 2 (1 + beamSNR 1 1
        (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) 0)
        (channelVec (β 0) (g 0)))) :=
    (Real.measurable_log.comp (measurable_const.add (measurable_zfBeamSNR 1 1 β 0))).div_const _
  have hint_lhs : Integrable (fun g : Fin 2 → Fin 3 → ℂ ↦
      Real.logb 2 (1 + beamSNR 1 1
        (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) 0)
        (channelVec (β 0) (g 0)))) μ := by
    refine hint_dom.mono' hlog_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
    have hnn : 0 ≤ Real.logb 2 (1 + beamSNR 1 1
        (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) 0)
        (channelVec (β 0) (g 0))) := by
      refine Real.logb_nonneg one_lt_two ?_
      have : 0 ≤ beamSNR 1 1
          (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) 0)
          (channelVec (β 0) (g 0)) := by rw [beamSNR_apply]; positivity
      linarith
    rw [Real.norm_of_nonneg hnn]; exact hpw g
  have hrate_le : ergodicSlotRate 1 1 1 β μ 0 ≤ 6 / (101 * Real.log 2) := by
    rw [ergodicSlotRate_def, one_mul, ← hdom_int]
    exact integral_mono hint_lhs hint_dom hpw
  have hbound_lt : 6 / (101 * Real.log 2) < 1 / 8 := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h18_lt_logb : (1 / 8 : ℝ) < Real.logb 2 (3 / 2) := by
    have hpow : (2 : ℝ) < (3 / 2 : ℝ) ^ (8 : ℕ) := by norm_num
    have hlog_pow : Real.logb 2 2 < Real.logb 2 ((3 / 2 : ℝ) ^ (8 : ℕ)) :=
      Real.logb_lt_logb one_lt_two two_pos hpow
    rw [Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hlog_pow
    norm_num at hlog_pow; linarith
  have hrhs : Real.logb 2 (1 + ((3 : ℝ) - 2) * 1 * refSNR 1 1 /
      ((1 : ℝ) ^ 2 + ‖q - d 0‖ ^ 2) ^ ((2 : ℝ) / 2)) = Real.logb 2 (3 / 2) := by
    rw [refSNR_apply, hnorm0]; norm_num
  refine ⟨hd_ne, ?_⟩
  rw [hrhs]; linarith

end Papers.arxiv_2002_09849
