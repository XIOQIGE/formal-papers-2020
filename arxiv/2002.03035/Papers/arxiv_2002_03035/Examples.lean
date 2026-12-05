module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Salim, Anna Korba, Giulia Luise, "The
   Wasserstein Proximal Gradient Algorithm", arXiv:2002.03035v3, https://arxiv.org/abs/2002.03035.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_03035.Analysis
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.DisplacementConvexity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Resolvent

/-!
# Gaussian Sampling via the Wasserstein Forward-Backward Euler Scheme

Formalization under standard Lean axioms of the quadratic-potential Boltzmann-entropy variational
sampling problem on `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`. For the quadratic
potential `F(x) = ‖x‖² / 2` and the negative entropy regularizer
`ℋ(μ) = Ent_Leb(μ)`, the composite objective `𝒢(μ) = ℰ_F(μ) + ℋ(μ)` decomposes up to the free
energy constant `-(d / 2) log(2π)` as the Kullback–Leibler divergence `KL(μ | μ_⋆)` with respect
to the standard isotropic Gaussian distribution `μ_⋆ = 𝒩(0, I_d)`. We verify all standing
smoothness, strong-convexity, regularity, JKO-existence, and generalized-geodesic-convexity
assumptions together with nonsmoothness of `ℋ` on point masses, unique global optimality of `μ_⋆`,
and end-to-end trajectory uniqueness, `O(1 / n)` Kullback–Leibler decay, and `(1 - γ)^n` quadratic
Wasserstein convergence from regular and isotropic Gaussian initial laws `𝒩(m₀, σ₀² I_d)`.

## Main declarations

* `Papers.arxiv_2002_03035.quadPotential`: the quadratic confining potential `F(x) = ‖x‖² / 2` on
  `ℝᵈ`, satisfying `∇ F = id`, `AssumptionA1 1`, and `AssumptionA2 1`.
* `Papers.arxiv_2002_03035.negEntropyObj`, `Papers.arxiv_2002_03035.diracWasserstein`,
  `Papers.arxiv_2002_03035.gaussianWasserstein`, and
  `Papers.arxiv_2002_03035.stdGaussianWasserstein`: the Boltzmann negative-entropy functional `ℋ`
  on `P₂(ℝᵈ)`, Dirac masses (`negEntropyObj_dirac_eq_top`), isotropic Gaussian laws
  `𝒩(m, σ² I_d)`, and the standard Gaussian target `μ_⋆ = 𝒩(0, I_d)`.
* `Papers.arxiv_2002_03035.assumptionB1_negEntropyObj`,
  `Papers.arxiv_2002_03035.jko_negEntropyObj_nonempty`,
  `Papers.arxiv_2002_03035.assumptionB2_negEntropyObj`, and
  `Papers.arxiv_2002_03035.assumptionB3_negEntropyObj`: verification of `AssumptionB1`,
  `AssumptionB2`, and `AssumptionB3` for `negEntropyObj d`.
* `Papers.arxiv_2002_03035.compositeObj_quadPotential_negEntropyObj_eq_klDiv_add`,
  `Papers.arxiv_2002_03035.isMinOn_stdGaussianWasserstein`,
  `Papers.arxiv_2002_03035.compositeObj_eq_min_iff_eq_stdGaussianWasserstein`, and
  `Papers.arxiv_2002_03035.sampling_problem_assumptions_satisfied`: Kullback–Leibler divergence
  decomposition of `𝒢`, unique global optimality of `μ_⋆ = 𝒩(0, I_d)`, and simultaneous
  satisfiability of all standing hypotheses on `ℝᵈ` (`d ≥ 1`).
* `Papers.arxiv_2002_03035.existsUnique_isFBSequence_quadPotential_negEntropyObj`,
  `Papers.arxiv_2002_03035.sampling_fb_convergence`, and
  `Papers.arxiv_2002_03035.gaussian_sampling_fb_convergence`: unique Forward-Backward Euler iterate
  trajectory for `0 < γ < 1`, monotonic Kullback–Leibler descent, `O(1 / n)` sublinear KL decay,
  and `(1 - γ)^n` linear quadratic Wasserstein convergence to `𝒩(0, I_d)` from regular and
  isotropic Gaussian initial distributions `𝒩(m₀, σ₀² I_d)`.

## Source correspondence

Read against `Exp.tex` (Section 5) and `proofs.tex` (Appendix A, lines 1–23 of
`arXiv:2002.03035v3`):

* Quadratic potential `F(x) = ‖x‖² / 2` with `L = 1` and `λ = 1` (`Exp.tex:3–6`, `proofs.tex:7`):
  `quadPotential`, `hasGradientAt_quadPotential`, `gradient_quadPotential`,
  `assumptionA1_quadPotential`, `assumptionA2_quadPotential`.
* Boltzmann negative entropy `ℋ`, nonsmoothness at point masses, and isotropic Gaussian laws
  `𝒩(m, σ² I_d)` and `μ_⋆ = 𝒩(0, I_d)` (`Exp.tex:3–6`, `proofs.tex:7–9`): `negEntropyObj`,
  `diracWasserstein`, `negEntropyObj_dirac_eq_top`, `gaussianWasserstein`,
  `stdGaussianWasserstein`, `isRegularWasserstein_gaussianWasserstein`,
  `isRegularWasserstein_stdGaussianWasserstein`, `negEntropyObj_gaussianWasserstein_ne_top`,
  `negEntropyObj_stdGaussianWasserstein_ne_top`.
* Standing regularizer hypotheses `B1`, `B2`, and `B3` for `ℋ`: `assumptionB1_negEntropyObj`,
  `jko_negEntropyObj_nonempty`, `assumptionB2_negEntropyObj`, `assumptionB3_negEntropyObj`,
  `exists_isFBSequence_quadPotential_negEntropyObj`.
* Kullback–Leibler decomposition `𝒢(μ) = KL(μ | μ_⋆) + 𝒢(μ_⋆)` and global optimality of `μ_⋆`
  (`Exp.tex:3–6`): `tilted_volume_half_dist_sq`,
  `compositeObj_quadPotential_negEntropyObj_stdGaussian`,
  `compositeObj_quadPotential_negEntropyObj_eq_klDiv_add`, `isMinOn_stdGaussianWasserstein`,
  `compositeObj_eq_min_iff_eq_stdGaussianWasserstein`, `sampling_problem_assumptions_satisfied`.
* End-to-end Forward-Backward Euler trajectory uniqueness and non-asymptotic KL and quadratic
  Wasserstein convergence for Gaussian sampling (`Exp.tex:3–6, 26`, `proofs.tex:1–23`):
  `existsUnique_isFBSequence_quadPotential_negEntropyObj`, `sampling_fb_convergence`,
  `gaussian_sampling_fb_convergence`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set InformationTheory Asymptotics
open scoped ENNReal NNReal Topology Gradient RealInnerProductSpace

namespace Papers.arxiv_2002_03035

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "P2[" d "]" => TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))
local notation "meas[" d ", " μ "]" =>
  ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### Quadratic potential `F(x) = ‖x‖² / 2` -/

/-- The isotropic quadratic potential `F(x) = ‖x‖² / 2` on `ℝᵈ`. -/
def quadPotential (d : ℕ) (x : E[d]) : ℝ := ‖x‖ ^ 2 / 2

/-- Defining lambda expression for `quadPotential`. -/
theorem quadPotential_def (d : ℕ) : quadPotential d = fun x ↦ ‖x‖ ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `quadPotential`. -/
@[simp, grind =]
theorem quadPotential_apply (d : ℕ) (x : E[d]) : quadPotential d x = ‖x‖ ^ 2 / 2 := by rfl

/-- At every point `x ∈ ℝᵈ`, `quadPotential d` has gradient `x`. -/
theorem hasGradientAt_quadPotential (d : ℕ) (x : E[d]) :
    HasGradientAt (quadPotential d) x x := by
  have hfun : quadPotential d = fun y : E[d] ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y
    simp only [quadPotential_apply]
    ring
  rw [hfun]
  simpa only [one_smul] using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 x

/-- The gradient field of `quadPotential d` is the identity map on `ℝᵈ`. -/
@[simp]
theorem gradient_quadPotential (d : ℕ) : ∇ (quadPotential d) = id :=
  funext fun x ↦ (hasGradientAt_quadPotential d x).gradient

/-- `quadPotential d` satisfies `AssumptionA1 1` (`1`-smoothness). -/
theorem assumptionA1_quadPotential (d : ℕ) : AssumptionA1 1 (quadPotential d) := by
  rw [assumptionA1_def]
  refine ⟨zero_le_one, fun x ↦ (hasGradientAt_quadPotential d x).differentiableAt, fun x y ↦ ?_⟩
  simp only [gradient_quadPotential, id_eq, one_mul, le_rfl]

/-- `quadPotential d` satisfies `AssumptionA2 1` (`1`-strong convexity). -/
theorem assumptionA2_quadPotential (d : ℕ) : AssumptionA2 1 (quadPotential d) := by
  rw [assumptionA2_def]
  refine ⟨zero_le_one, strongConvexOn_iff_convex.2 ?_⟩
  have hzero : (fun x : E[d] ↦ quadPotential d x - 1 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    simp only [quadPotential_apply]
    ring
  rw [hzero]
  exact convexOn_const 0 convex_univ

/-! ### Boltzmann negative entropy, Dirac masses, and isotropic Gaussian laws -/

/-- The Boltzmann negative-entropy functional `ℋ(μ) = Ent_Leb(μ)` on `P₂(ℝᵈ)` with respect to
Lebesgue measure `volume`. -/
def negEntropyObj (d : ℕ) (μ : P2[d]) : EReal :=
  TauCeti.boltzmannEntropy volume meas[d, μ]

/-- Defining formula for `negEntropyObj` in terms of `TauCeti.boltzmannEntropy`. -/
theorem negEntropyObj_def (d : ℕ) (μ : P2[d]) :
    negEntropyObj d μ = TauCeti.boltzmannEntropy volume meas[d, μ] := by rfl

/-- Point mass `δ_x ∈ P₂(ℝᵈ)` concentrated at `x ∈ ℝᵈ`. -/
def diracWasserstein {d : ℕ} (x : E[d]) : P2[d] :=
  TauCeti.WassersteinSpace.mk ⟨Measure.dirac x, inferInstance⟩
    (TauCeti.hasFiniteMoment_dirac 2 x)

/-- Defining formula for `diracWasserstein`. -/
theorem diracWasserstein_def {d : ℕ} (x : E[d]) :
    diracWasserstein x =
      TauCeti.WassersteinSpace.mk ⟨Measure.dirac x, inferInstance⟩
        (TauCeti.hasFiniteMoment_dirac 2 x) := by rfl

/-- The underlying Borel measure of `diracWasserstein x` is `Measure.dirac x`. -/
@[simp]
theorem coe_diracWasserstein {d : ℕ} (x : E[d]) :
    meas[d, diracWasserstein x] = Measure.dirac x := by
  rw [diracWasserstein_def]
  exact (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- Nontriviality of `ℝᵈ` when `d ≠ 0`. -/
private theorem nontrivial_euclid_of_neZero (d : ℕ) [NeZero d] : Nontrivial E[d] := by
  have h0 : 0 < d := NeZero.pos d
  refine ⟨0, EuclideanSpace.single ⟨0, h0⟩ (1 : ℝ), fun h ↦ ?_⟩
  have hcoord := congrArg (fun v : E[d] ↦ v ⟨0, h0⟩) h
  simp at hcoord

/-- In positive dimension `d ≥ 1`, no Dirac mass `δ_x` is regular with respect to Lebesgue
measure. -/
theorem not_isRegularWasserstein_diracWasserstein {d : ℕ} [NeZero d] (x : E[d]) :
    ¬ IsRegularWasserstein (diracWasserstein x) := by
  have : Nontrivial E[d] := nontrivial_euclid_of_neZero d
  rw [isRegularWasserstein_def, coe_diracWasserstein]
  intro hac
  have hvol : (volume : Measure E[d]) {x} = 0 := measure_singleton x
  have hdir : (Measure.dirac x : Measure E[d]) {x} = 0 := hac hvol
  simp at hdir

/-- In positive dimension `d ≥ 1`, the negative entropy of any point mass `δ_x` is `⊤`,
witnessing that `negEntropyObj d` is genuinely extended-real and nonsmooth on `P₂(ℝᵈ)`. -/
theorem negEntropyObj_dirac_eq_top {d : ℕ} [NeZero d] (x : E[d]) :
    negEntropyObj d (diracWasserstein x) = ⊤ := by
  have hnotac : ¬ meas[d, diracWasserstein x] ≪ volume := by
    rw [← isRegularWasserstein_def]
    exact not_isRegularWasserstein_diracWasserstein x
  rw [negEntropyObj_def]
  exact TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnotac

/-- Every multivariate Gaussian law on `ℝᵈ` has finite second moment. -/
theorem hasFiniteMoment_multivariateGaussian {d : ℕ} (m : E[d])
    (S : Matrix (Fin d) (Fin d) ℝ) :
    TauCeti.HasFiniteMoment 2 (multivariateGaussian m S) := by
  let P : ProbabilityMeasure E[d] := ⟨multivariateGaussian m S, inferInstance⟩
  have hid : MemLp id 2 (P : Measure E[d]) := by
    rw [ProbabilityMeasure.coe_mk]
    exact IsGaussian.memLp_two_id
  obtain ⟨ν, hν⟩ := TauCeti.exists_coe_eq_map_of_memLp hid
  rw [Measure.map_id, ProbabilityMeasure.coe_mk] at hν
  simpa only [hν] using ν.hasFiniteMoment

/-- Positive definiteness of a positive scalar multiple `c • 1` of the `d × d` identity matrix. -/
private theorem posDef_smul_one {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hdiag : c • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ ↦ c := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag]
  exact Matrix.posDef_diagonal_iff.2 fun _ ↦ hc

/-- Isotropic Gaussian distribution `𝒩(m, σ² I_d) ∈ P₂(ℝᵈ)` with mean `m ∈ ℝᵈ` and standard
deviation `σ > 0`. -/
def gaussianWasserstein {d : ℕ} (m : E[d]) {σ : ℝ} (_hσ : 0 < σ) : P2[d] :=
  TauCeti.WassersteinSpace.mk
    ⟨multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)), inferInstance⟩
    (hasFiniteMoment_multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))

/-- Defining formula for `gaussianWasserstein`. -/
theorem gaussianWasserstein_def {d : ℕ} (m : E[d]) {σ : ℝ} (hσ : 0 < σ) :
    gaussianWasserstein m hσ =
      TauCeti.WassersteinSpace.mk
        ⟨multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)), inferInstance⟩
        (hasFiniteMoment_multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  rfl

/-- The underlying Borel measure of `gaussianWasserstein m hσ` is
`multivariateGaussian m ((σ ^ 2) • 1)`. -/
@[simp]
theorem coe_gaussianWasserstein {d : ℕ} (m : E[d]) {σ : ℝ} (hσ : 0 < σ) :
    meas[d, gaussianWasserstein m hσ] =
      multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [gaussianWasserstein_def]
  exact (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- Standard isotropic Gaussian distribution `μ_⋆ = 𝒩(0, I_d) ∈ P₂(ℝᵈ)`. -/
def stdGaussianWasserstein (d : ℕ) : P2[d] :=
  gaussianWasserstein 0 one_pos

/-- Defining formula for `stdGaussianWasserstein`. -/
theorem stdGaussianWasserstein_def (d : ℕ) :
    stdGaussianWasserstein d = gaussianWasserstein 0 one_pos := by rfl

/-- The underlying Borel measure of `stdGaussianWasserstein d` is `multivariateGaussian 0 1`. -/
@[simp]
theorem coe_stdGaussianWasserstein (d : ℕ) :
    meas[d, stdGaussianWasserstein d] =
      multivariateGaussian (0 : E[d]) (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [stdGaussianWasserstein_def]

/-- Every isotropic Gaussian distribution `𝒩(m, σ² I_d)` with `σ > 0` is regular with respect to
Lebesgue measure (`𝒩(m, σ² I_d) ∈ P₂ʳ(ℝᵈ)`). -/
theorem isRegularWasserstein_gaussianWasserstein {d : ℕ} (m : E[d]) {σ : ℝ} (hσ : 0 < σ) :
    IsRegularWasserstein (gaussianWasserstein m hσ) := by
  rw [isRegularWasserstein_def, coe_gaussianWasserstein,
    TauCeti.Probability.multivariateGaussian_eq_withDensity
      (posDef_smul_one (sq_pos_of_pos hσ)) m]
  exact withDensity_absolutelyContinuous _ _

/-- The standard Gaussian distribution `μ_⋆ = 𝒩(0, I_d)` belongs to `P₂ʳ(ℝᵈ)`. -/
theorem isRegularWasserstein_stdGaussianWasserstein (d : ℕ) :
    IsRegularWasserstein (stdGaussianWasserstein d) :=
  isRegularWasserstein_gaussianWasserstein 0 one_pos

/-- Pointwise evaluation of `multivariateGaussianPDFReal 0 (s • 1)` for `s > 0`. -/
private theorem multivariateGaussianPDFReal_zero_smul_one {d : ℕ} {s : ℝ} (hs : 0 < s)
    (x : E[d]) :
    TauCeti.Probability.multivariateGaussianPDFReal (0 : E[d])
        (s • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (s • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-(s⁻¹ / 2 * ‖x‖ ^ 2)) := by
  have hinv : (s • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = s⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul,
        inv_mul_cancel₀ hs.ne', one_smul])
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_zero, hinv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
    LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  congr 2
  ring

/-- Integrability of the isotropic Gaussian weight `x ↦ exp(-a d(x, 0)²)` against Lebesgue measure
on `ℝᵈ` for every `a > 0`. -/
theorem integrable_exp_neg_mul_dist_sq {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E[d] ↦ Real.exp (-(a * dist x 0 ^ (2 : ℝ≥0∞).toReal))) volume := by
  set s : ℝ := (2 * a)⁻¹
  have hs : 0 < s := inv_pos.2 (by positivity)
  set S : Matrix (Fin d) (Fin d) ℝ := s • 1
  have hS : S.PosDef := posDef_smul_one hs
  set c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hdet : 0 < S.det := hS.det_pos
  have hc : 0 < c := by positivity
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal (0 : E[d]) S)
      volume := by
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal (0 : E[d])
      S).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S))).2 ?_⟩
    have hwd := TauCeti.Probability.multivariateGaussian_eq_withDensity hS (0 : E[d])
    have huniv : volume.withDensity (TauCeti.Probability.multivariateGaussianPDF (0 : E[d]) S)
        univ < ∞ := by
      rw [← hwd]
      exact measure_lt_top (multivariateGaussian (0 : E[d]) S) univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      TauCeti.Probability.multivariateGaussianPDF_def] at huniv
  have hfun : (fun x : E[d] ↦ Real.exp (-(a * dist x 0 ^ (2 : ℝ≥0∞).toReal))) =
      fun x ↦ c⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal (0 : E[d]) S x := by
    ext x
    rw [multivariateGaussianPDFReal_zero_smul_one hs x]
    have hsinv : s⁻¹ / 2 = a := by
      simp only [s, inv_inv]
      ring
    have hdist : dist x 0 ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ 2 := by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, dist_zero_right]
    rw [hsinv, hdist]
    have hc_eq : (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (s • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2) = c := rfl
    rw [hc_eq, inv_mul_cancel_left₀ hc.ne']
  rw [hfun]
  exact hpdf_int.const_mul c⁻¹

/-- Normalization integral `∫ exp(-(1/2) d(x, 0)²) dx = (2π)^{d/2}` on `ℝᵈ`. -/
theorem integral_exp_neg_half_dist_sq (d : ℕ) :
    ∫ x : E[d], Real.exp (-(1 / 2 * dist x 0 ^ (2 : ℝ≥0∞).toReal)) ∂volume =
      (2 * Real.pi) ^ ((d : ℝ) / 2) := by
  set c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hint : Integrable
      (fun x : E[d] ↦ Real.exp (-(1 / 2 * dist x 0 ^ (2 : ℝ≥0∞).toReal))) volume :=
    integrable_exp_neg_mul_dist_sq (by positivity)
  have hwd := TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d)
  have hfun : (fun x : E[d] ↦
      ENNReal.ofReal (c * Real.exp (-(1 / 2 * dist x 0 ^ (2 : ℝ≥0∞).toReal)))) =
      fun x : E[d] ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) := by
    ext x
    congr 1
    rw [Fintype.card_fin, ENNReal.toReal_ofNat, Real.rpow_two, dist_zero_right]
    dsimp only [c]
    congr 2
    ring
  have hl : ∫⁻ x : E[d],
      ENNReal.ofReal (c * Real.exp (-(1 / 2 * dist x 0 ^ (2 : ℝ≥0∞).toReal))) ∂volume = 1 := by
    rw [hfun, ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
      ← hwd, measure_univ]
  have hreal : ∫ x : E[d], c * Real.exp (-(1 / 2 * dist x 0 ^ (2 : ℝ≥0∞).toReal)) ∂volume = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal (hint.const_mul c)
      (.of_forall fun _ ↦ by positivity)
    rw [hl] at hof
    have hnn : 0 ≤ ∫ x : E[d],
        c * Real.exp (-(1 / 2 * dist x 0 ^ (2 : ℝ≥0∞).toReal)) ∂volume :=
      integral_nonneg fun _ ↦ by positivity
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_ofReal hnn).symm.trans (congrArg ENNReal.toReal hof)
  rw [integral_const_mul] at hreal
  have hcinv : c⁻¹ = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    simp only [c]
    rw [← Real.rpow_neg (by positivity)]
    congr 1
    ring
  calc ∫ x : E[d], Real.exp (-(1 / 2 * dist x 0 ^ (2 : ℝ≥0∞).toReal)) ∂volume
      = c⁻¹ * (c * ∫ x : E[d], Real.exp (-(1 / 2 * dist x 0 ^ (2 : ℝ≥0∞).toReal)) ∂volume) := by
        field_simp [hc_pos.ne']
    _ = (2 * Real.pi) ^ ((d : ℝ) / 2) := by rw [hreal, mul_one, hcinv]

/-- Every isotropic Gaussian distribution `𝒩(m, σ² I_d)` (`σ > 0`) has finite (non-`⊤`) negative
entropy. -/
theorem negEntropyObj_gaussianWasserstein_ne_top {d : ℕ} (m : E[d]) {σ : ℝ} (hσ : 0 < σ) :
    negEntropyObj d (gaussianWasserstein m hσ) ≠ ⊤ := by
  set S : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2) • 1
  have hS : S.PosDef := posDef_smul_one (sq_pos_of_pos hσ)
  have hreg := isRegularWasserstein_gaussianWasserstein m hσ
  have hac : meas[d, gaussianWasserstein m hσ] ≪ volume := hreg.absolutelyContinuous
  rw [negEntropyObj_def, TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac]
  set C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hC : 0 < C := by
    have := hS.det_pos
    positivity
  have hrn := hac.ae_le (TauCeti.Probability.rnDeriv_multivariateGaussian hS m)
  have hinv : S⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv (by
      dsimp only [S]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul,
        inv_mul_cancel₀ (sq_pos_of_pos hσ).ne', one_smul])
  have hllr_ae : llr meas[d, gaussianWasserstein m hσ] volume =ᵐ[meas[d, gaussianWasserstein m hσ]]
      fun x : E[d] ↦ Real.log C - (σ ^ 2)⁻¹ / 2 * ‖x - m‖ ^ 2 := by
    filter_upwards [hrn] with x hx
    dsimp only [S] at hx
    rw [llr_def, coe_gaussianWasserstein]
    dsimp only
    rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    change Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)) =
      Real.log C - (σ ^ 2)⁻¹ / 2 * ‖x - m‖ ^ 2
    simp only [Fintype.card_fin, hinv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
      LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hsub_lp : MemLp (fun x : E[d] ↦ x - m) 2 meas[d, gaussianWasserstein m hσ] :=
    (memLp_id_wasserstein (gaussianWasserstein m hσ)).sub (memLp_const m)
  have hnorm_int : Integrable (fun x : E[d] ↦ ‖x - m‖ ^ 2) meas[d, gaussianWasserstein m hσ] :=
    integrable_norm_sq_of_memLp hsub_lp
  have hllr_int : Integrable (llr meas[d, gaussianWasserstein m hσ] volume)
      meas[d, gaussianWasserstein m hσ] :=
    ((integrable_const (Real.log C)).sub (hnorm_int.const_mul _)).congr hllr_ae.symm
  rw [TauCeti.potentialEnergy_of_integrable hllr_int]
  exact EReal.coe_ne_top _

/-- The standard Gaussian distribution `μ_⋆ = 𝒩(0, I_d)` has finite (non-`⊤`) negative entropy. -/
theorem negEntropyObj_stdGaussianWasserstein_ne_top (d : ℕ) :
    negEntropyObj d (stdGaussianWasserstein d) ≠ ⊤ :=
  negEntropyObj_gaussianWasserstein_ne_top 0 one_pos

/-! ### Standing assumptions `B1`, `B2`, and `B3` for `negEntropyObj d` -/

/-- Verification of `AssumptionB1` for `negEntropyObj d`: `negEntropyObj d` is proper,
`W₂`-lower semicontinuous, and its effective domain lies in `RegularWasserstein d`. -/
theorem assumptionB1_negEntropyObj (d : ℕ) : AssumptionB1 (negEntropyObj d) := by
  have hint := integrable_exp_neg_mul_dist_sq (d := d) (a := 1 / 2) (by positivity)
  rw [assumptionB1_def, TauCeti.isProper_def]
  refine ⟨⟨fun μ ↦ ?_, ⟨stdGaussianWasserstein d, negEntropyObj_stdGaussianWasserstein_ne_top d⟩⟩,
    ?_, fun μ hμ ↦ ?_⟩
  · rw [negEntropyObj_def]
    exact TauCeti.WassersteinSpace.boltzmannEntropy_ne_bot hint μ
  · rw [funext (negEntropyObj_def d)]
    exact TauCeti.WassersteinSpace.lowerSemicontinuous_boltzmannEntropy hint
  · rw [mem_effectiveDomain_iff, negEntropyObj_def] at hμ
    rw [mem_regularWasserstein_iff, isRegularWasserstein_def]
    by_contra hnotac
    exact hμ (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnotac)

/-- Quadratic second-moment bound across any two laws `μ, ν ∈ P₂(ℝᵈ)`:
`∫ d(x, 0)² dν(x) ≤ 2 W₂²(μ, ν) + 2 ∫ d(y, 0)² dμ(y)`. -/
private theorem integral_dist_zero_sq_le {d : ℕ} (μ ν : P2[d]) :
    ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, ν] ≤
      2 * dist μ ν ^ 2 + 2 * ∫ y, dist y 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, μ] := by
  obtain ⟨υ, hυ, hcost⟩ := (isLeast_coupling_cost μ ν).1
  dsimp only at hcost
  have : IsProbabilityMeasure υ := hυ.isProbabilityMeasure
  have hdisp_int : Integrable (fun z : E[d] × E[d] ↦ ‖z.1 - z.2‖ ^ 2) υ :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
      (hυ.fst_eq ▸ μ.hasFiniteMoment) (hυ.snd_eq ▸ ν.hasFiniteMoment)
  have hμ_int : Integrable (fun x : E[d] ↦ ‖x‖ ^ 2) meas[d, μ] :=
    integrable_norm_sq_of_memLp (memLp_id_wasserstein μ)
  have hν_int : Integrable (fun x : E[d] ↦ ‖x‖ ^ 2) meas[d, ν] :=
    integrable_norm_sq_of_memLp (memLp_id_wasserstein ν)
  have hnorm_cont : Continuous fun x : E[d] ↦ ‖x‖ ^ 2 := by fun_prop
  have hfst_int : Integrable (fun z : E[d] × E[d] ↦ ‖z.1‖ ^ 2) υ := by
    refine (integrable_map_measure hnorm_cont.aestronglyMeasurable measurable_fst.aemeasurable).1 ?_
    change Integrable (fun x : E[d] ↦ ‖x‖ ^ 2) υ.fst
    rwa [hυ.fst_eq]
  have hsnd_int : Integrable (fun z : E[d] × E[d] ↦ ‖z.2‖ ^ 2) υ := by
    refine (integrable_map_measure hnorm_cont.aestronglyMeasurable measurable_snd.aemeasurable).1 ?_
    change Integrable (fun x : E[d] ↦ ‖x‖ ^ 2) υ.snd
    rwa [hυ.snd_eq]
  have hpt : ∀ z : E[d] × E[d], ‖z.2‖ ^ 2 ≤ 2 * ‖z.1 - z.2‖ ^ 2 + 2 * ‖z.1‖ ^ 2 := fun z ↦ by
    have htri : ‖z.2‖ ≤ ‖z.1 - z.2‖ + ‖z.1‖ := by
      calc ‖z.2‖ = ‖z.1 - (z.1 - z.2)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖z.1‖ + ‖z.1 - z.2‖ := norm_sub_le _ _
        _ = ‖z.1 - z.2‖ + ‖z.1‖ := add_comm _ _
    nlinarith [norm_nonneg z.2, norm_nonneg z.1, norm_nonneg (z.1 - z.2),
      sq_nonneg (‖z.1 - z.2‖ - ‖z.1‖)]
  have hint_le : ∫ z : E[d] × E[d], ‖z.2‖ ^ 2 ∂υ ≤
      ∫ z : E[d] × E[d], (2 * ‖z.1 - z.2‖ ^ 2 + 2 * ‖z.1‖ ^ 2) ∂υ :=
    integral_mono hsnd_int ((hdisp_int.const_mul 2).add (hfst_int.const_mul 2)) hpt
  rw [integral_add (hdisp_int.const_mul 2) (hfst_int.const_mul 2), integral_const_mul,
    integral_const_mul, hcost] at hint_le
  have hfst_eq : ∫ z : E[d] × E[d], ‖z.1‖ ^ 2 ∂υ = ∫ y : E[d], ‖y‖ ^ 2 ∂meas[d, μ] := by
    rw [← hυ.fst_eq, Measure.fst,
      integral_map measurable_fst.aemeasurable hnorm_cont.aestronglyMeasurable]
  have hsnd_eq : ∫ z : E[d] × E[d], ‖z.2‖ ^ 2 ∂υ = ∫ x : E[d], ‖x‖ ^ 2 ∂meas[d, ν] := by
    rw [← hυ.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable hnorm_cont.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, dist_zero_right]
  linarith

/-- Narrow lower semicontinuity of `negEntropyObj d` along `W₂`-bounded sequences in `P₂(ℝᵈ)`. -/
private theorem le_liminf_negEntropyObj_of_isBounded {d : ℕ} {v : ℕ → P2[d]} {ν : P2[d]}
    (hv : Bornology.IsBounded (range v))
    (htend : Tendsto (fun n ↦ (v n : ProbabilityMeasure E[d])) atTop
      (𝓝 (ν : ProbabilityMeasure E[d]))) :
    negEntropyObj d ν ≤ liminf (fun n ↦ negEntropyObj d (v n)) atTop := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (stdGaussianWasserstein d)).1 hv
  set M₀ : ℝ := ∫ y, dist y 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, stdGaussianWasserstein d]
  have hM₀ : 0 ≤ M₀ := integral_nonneg fun _ ↦ by positivity
  set M : ℝ := 2 * max R 0 ^ 2 + 2 * M₀ + 1
  have hM_pos : 0 < M := by positivity
  have hv_mom (n : ℕ) : ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, v n] ≤ M := by
    have hdist : dist (stdGaussianWasserstein d) (v n) ≤ max R 0 := by
      rw [dist_comm]
      exact (Metric.mem_closedBall.1 (hR (mem_range_self n))).trans (le_max_left R 0)
    have hsq : dist (stdGaussianWasserstein d) (v n) ^ 2 ≤ max R 0 ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdist 2
    linarith [integral_dist_zero_sq_le (stdGaussianWasserstein d) (v n)]
  have hstep : ∀ η : ℝ, 0 < η →
      negEntropyObj d ν + ((-η : ℝ) : EReal) ≤ liminf (fun n ↦ negEntropyObj d (v n)) atTop := by
    intro η hη
    set a : ℝ := η / M
    have ha : 0 < a := div_pos hη hM_pos
    have hm_a := integrable_exp_neg_mul_dist_sq (d := d) ha
    let R_a : ProbabilityMeasure E[d] :=
      ⟨volume.tilted (fun x ↦ -(a * dist x 0 ^ (2 : ℝ≥0∞).toReal)),
        isProbabilityMeasure_tilted hm_a⟩
    set Z_a : ℝ := ∫ x : E[d], Real.exp (-(a * dist x 0 ^ (2 : ℝ≥0∞).toReal)) ∂volume
    have hν_mom : 0 ≤ ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, ν] :=
      integral_nonneg fun _ ↦ by positivity
    have hpair : Tendsto (fun n ↦ ((v n : ProbabilityMeasure E[d]), R_a)) atTop
        (𝓝 ((ν : ProbabilityMeasure E[d]), R_a)) :=
      htend.prodMk_nhds tendsto_const_nhds
    have hkl_lsc : (klDiv meas[d, ν] (R_a : Measure E[d]) : EReal) ≤
        liminf (fun n ↦ (klDiv meas[d, v n] (R_a : Measure E[d]) : EReal)) atTop := by
      have h1 : klDiv meas[d, ν] (R_a : Measure E[d]) ≤
          liminf (fun n ↦ klDiv meas[d, v n] (R_a : Measure E[d])) atTop :=
        (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.le_liminf
          ((ν : ProbabilityMeasure E[d]), R_a)).trans hpair.liminf_le_liminf_comp
      have hcoe : Monotone (fun t : ℝ≥0∞ ↦ (t : EReal)) :=
        fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h
      exact (hcoe h1).trans_eq
        (hcoe.map_liminf_of_continuousAt _ continuous_coe_ennreal_ereal.continuousAt)
    have hν_le : negEntropyObj d ν + ((-η : ℝ) : EReal) ≤
        (klDiv meas[d, ν] (R_a : Measure E[d]) : EReal) +
          ((-(η + Real.log Z_a) : ℝ) : EReal) := by
      rw [negEntropyObj_def, TauCeti.WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add hm_a ν,
        add_assoc, ← EReal.coe_add]
      refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
      nlinarith
    have hvn_ge : ∀ n : ℕ,
        (klDiv meas[d, v n] (R_a : Measure E[d]) : EReal) +
          ((-(η + Real.log Z_a) : ℝ) : EReal) ≤ negEntropyObj d (v n) := fun n ↦ by
      rw [negEntropyObj_def,
        TauCeti.WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add hm_a (v n)]
      refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
      have haM : a * M = η := div_mul_cancel₀ η hM_pos.ne'
      have hmul : a * ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, v n] ≤ η := by
        calc a * ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, v n] ≤ a * M :=
              mul_le_mul_of_nonneg_left (hv_mom n) ha.le
          _ = η := haM
      linarith
    calc negEntropyObj d ν + ((-η : ℝ) : EReal)
        ≤ (klDiv meas[d, ν] (R_a : Measure E[d]) : EReal) +
            ((-(η + Real.log Z_a) : ℝ) : EReal) := hν_le
      _ ≤ liminf (fun n ↦ (klDiv meas[d, v n] (R_a : Measure E[d]) : EReal)) atTop +
            liminf (fun _ : ℕ ↦ ((-(η + Real.log Z_a) : ℝ) : EReal)) atTop := by
          rw [liminf_const]
          exact add_le_add hkl_lsc le_rfl
      _ ≤ liminf (fun n ↦ (klDiv meas[d, v n] (R_a : Measure E[d]) : EReal) +
            ((-(η + Real.log Z_a) : ℝ) : EReal)) atTop := EReal.le_liminf_add
      _ ≤ liminf (fun n ↦ negEntropyObj d (v n)) atTop :=
          liminf_le_liminf (.of_forall hvn_ge)
  generalize hν_val : negEntropyObj d ν = zν
  cases zν with
  | bot => exact bot_le
  | coe r =>
    generalize hlim_val : liminf (fun n ↦ negEntropyObj d (v n)) atTop = zlim
    cases zlim with
    | bot =>
      have h1 := hstep 1 one_pos
      rw [hν_val, hlim_val, ← EReal.coe_add, le_bot_iff] at h1
      exact (EReal.coe_ne_bot _ h1).elim
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have h1 := hstep η hη
      rw [hν_val, hlim_val, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      linarith
    | top => exact le_top
  | top =>
    have h1 := hstep 1 one_pos
    rwa [hν_val, EReal.top_add_coe] at h1

/-- For every step size `γ > 0` and every base distribution `μ ∈ P₂(ℝᵈ)`, the JKO step
`jko γ (negEntropyObj d) μ` of the Boltzmann negative entropy is nonempty. -/
theorem jko_negEntropyObj_nonempty {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (μ : P2[d]) :
    (jko γ (negEntropyObj d) μ).Nonempty := by
  rw [jko_eq_moreauYosidaResolvent hγ]
  set τ : ℝ≥0 := γ.toNNReal
  set τ₀ : ℝ≥0 := τ + 1
  have hτ₀_pos : (0 : ℝ≥0) < τ₀ := by positivity
  have hτ₀_real : (0 : ℝ) < (τ₀ : ℝ) := NNReal.coe_pos.2 hτ₀_pos
  set a : ℝ := 1 / (4 * (τ₀ : ℝ))
  have ha : 0 < a := by positivity
  have hm_a := integrable_exp_neg_mul_dist_sq (d := d) ha
  set Z : ℝ := ∫ x : E[d], Real.exp (-(a * dist x 0 ^ (2 : ℝ≥0∞).toReal)) ∂volume
  set M_μ : ℝ := ∫ y, dist y 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, μ]
  set c : ℝ := -(2 * a * M_μ) - Real.log Z
  refine TauCeti.WassersteinSpace.moreauYosidaResolvent_nonempty_of_properSpace
    (τ₀ := τ₀) (μ₀ := μ)
    (fun _ _ hv ht ↦ le_liminf_negEntropyObj_of_isBounded hv ht)
    (lt_add_of_pos_right τ one_pos)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) ?_) μ
  refine TauCeti.le_moreauYosida_iff.2 fun ν _ ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ₀_pos, negEntropyObj_def,
    TauCeti.WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add hm_a ν, add_assoc,
    ← EReal.coe_add]
  have hkl_nn : (0 : EReal) ≤
      (klDiv meas[d, ν] (volume.tilted fun x ↦ -(a * dist x 0 ^ (2 : ℝ≥0∞).toReal)) : EReal) :=
    EReal.coe_ennreal_nonneg _
  have hmom := integral_dist_zero_sq_le μ ν
  have hreal_le : c ≤
      (-(a * ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, ν]) - Real.log Z) +
        dist μ ν ^ 2 / (2 * (τ₀ : ℝ)) := by
    have h2a : 2 * a = 1 / (2 * (τ₀ : ℝ)) := by
      simp only [a]
      field_simp [hτ₀_real.ne']
      ring
    have hmul := mul_le_mul_of_nonneg_left hmom ha.le
    calc c = -(2 * a * M_μ) - Real.log Z := rfl
      _ = -(a * (2 * dist μ ν ^ 2 + 2 * M_μ)) - Real.log Z + dist μ ν ^ 2 / (2 * (τ₀ : ℝ)) := by
          linear_combination -dist μ ν ^ 2 * h2a
      _ ≤ (-(a * ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, ν]) - Real.log Z) +
            dist μ ν ^ 2 / (2 * (τ₀ : ℝ)) := by
          linarith
  calc (c : EReal) = 0 + (c : EReal) := (zero_add _).symm
    _ ≤ _ := add_le_add hkl_nn (EReal.coe_le_coe_iff.2 hreal_le)

/-- Verification of `AssumptionB2` for `negEntropyObj d`: JKO steps exist for all positive step
sizes. -/
theorem assumptionB2_negEntropyObj (d : ℕ) : AssumptionB2 (negEntropyObj d) := by
  rw [assumptionB2_def]
  exact ⟨1, one_pos, fun _ hγ μ ↦ jko_negEntropyObj_nonempty hγ.1 μ⟩

/-- For every step size `γ > 0` and initial law `μ₀ ∈ P₂(ℝᵈ)`, a Forward-Backward Euler trajectory
for `quadPotential d` and `negEntropyObj d` starting from `μ₀` exists. -/
theorem exists_isFBSequence_quadPotential_negEntropyObj {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ₀ : P2[d]) :
    ∃ μ ν : ℕ → P2[d], μ 0 = μ₀ ∧ IsFBSequence (quadPotential d) (negEntropyObj d) γ μ ν :=
  exists_isFBSequence_of_forall_jko_nonempty (quadPotential d) (jko_negEntropyObj_nonempty hγ) μ₀

/-- In dimension `d = 0`, `P₂(ℝ⁰)` has a single element. -/
private theorem subsingleton_wassersteinSpace_zero : Subsingleton P2[0] := by
  refine ⟨fun μ ν ↦ wassersteinSpace_ext ?_⟩
  ext s hs
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have hsub : Subsingleton E[0] := inferInstance
    have huniv : s = univ := eq_univ_of_forall fun y ↦ by rwa [hsub.elim y x]
    rw [huniv, measure_univ, measure_univ]

/-- Convexity of the epigraph and domain properties of a strict convex combination
`u_ε = (1 - ε) u₀ + ε u₁` of extended-real convex potentials never taking `⊥`. -/
private theorem convex_epigraph_smul_add_smul {d : ℕ} {u₀ u₁ : E[d] → EReal}
    (hu₀_conv : Convex ℝ {p : E[d] × ℝ | u₀ p.1 ≤ p.2})
    (hu₁_conv : Convex ℝ {p : E[d] × ℝ | u₁ p.1 ≤ p.2})
    (hu₀_bot : ∀ x, u₀ x ≠ ⊥) (hu₁_bot : ∀ x, u₁ x ≠ ⊥)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let u_ε : E[d] → EReal := fun x ↦ ((1 - ε : ℝ) : EReal) * u₀ x + (ε : EReal) * u₁ x
    (∀ x, u_ε x ≠ ⊥) ∧
    ({x | u_ε x ≠ ⊤} = {x | u₀ x ≠ ⊤} ∩ {x | u₁ x ≠ ⊤}) ∧
    (∀ x, u₀ x ≠ ⊤ → u₁ x ≠ ⊤ →
      (u_ε x).toReal = (1 - ε) * (u₀ x).toReal + ε * (u₁ x).toReal) ∧
    Convex ℝ {p : E[d] × ℝ | u_ε p.1 ≤ p.2} := by
  intro u_ε
  have h1ε : 0 < 1 - ε := sub_pos.2 hε₁
  have hbot : ∀ x, u_ε x ≠ ⊥ := fun x ↦ by
    dsimp only [u_ε]
    generalize h0 : u₀ x = z₀
    cases z₀ with
    | bot => exact (hu₀_bot x h0).elim
    | coe r₀ =>
      generalize h1 : u₁ x = z₁
      cases z₁ with
      | bot => exact (hu₁_bot x h1).elim
      | coe r₁ =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        exact EReal.coe_ne_bot _
      | top =>
        rw [← EReal.coe_mul, EReal.coe_mul_top_of_pos hε₀, EReal.coe_add_top]
        exact top_ne_bot
    | top =>
      rw [EReal.coe_mul_top_of_pos h1ε]
      generalize h1 : u₁ x = z₁
      cases z₁ with
      | bot => exact (hu₁_bot x h1).elim
      | coe r₁ =>
        rw [← EReal.coe_mul, EReal.top_add_coe]
        exact top_ne_bot
      | top =>
        rw [EReal.coe_mul_top_of_pos hε₀, EReal.top_add_top]
        exact top_ne_bot
  have hdom : {x | u_ε x ≠ ⊤} = {x | u₀ x ≠ ⊤} ∩ {x | u₁ x ≠ ⊤} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    dsimp only [u_ε]
    generalize h0 : u₀ x = z₀
    cases z₀ with
    | bot => exact (hu₀_bot x h0).elim
    | coe r₀ =>
      generalize h1 : u₁ x = z₁
      cases z₁ with
      | bot => exact (hu₁_bot x h1).elim
      | coe r₁ =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        exact ⟨fun _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_top _⟩, fun _ ↦ EReal.coe_ne_top _⟩
      | top =>
        rw [← EReal.coe_mul, EReal.coe_mul_top_of_pos hε₀, EReal.coe_add_top]
        simp
    | top =>
      rw [EReal.coe_mul_top_of_pos h1ε]
      generalize h1 : u₁ x = z₁
      cases z₁ with
      | bot => exact (hu₁_bot x h1).elim
      | coe r₁ =>
        rw [← EReal.coe_mul, EReal.top_add_coe]
        simp
      | top =>
        rw [EReal.coe_mul_top_of_pos hε₀, EReal.top_add_top]
        simp
  have htoReal : ∀ x, u₀ x ≠ ⊤ → u₁ x ≠ ⊤ →
      (u_ε x).toReal = (1 - ε) * (u₀ x).toReal + ε * (u₁ x).toReal := fun x hx₀ hx₁ ↦ by
    dsimp only [u_ε]
    conv_lhs => rw [← EReal.coe_toReal hx₀ (hu₀_bot x), ← EReal.coe_toReal hx₁ (hu₁_bot x)]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
  refine ⟨hbot, hdom, htoReal, fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq] at hp hq ⊢
  have hp_top : u_ε p.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top p.2) hp
  have hq_top : u_ε q.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top q.2) hq
  obtain ⟨hp₀, hp₁⟩ : u₀ p.1 ≠ ⊤ ∧ u₁ p.1 ≠ ⊤ := by
    have hm : p.1 ∈ {x | u_ε x ≠ ⊤} := hp_top
    rw [hdom] at hm
    exact hm
  obtain ⟨hq₀, hq₁⟩ : u₀ q.1 ≠ ⊤ ∧ u₁ q.1 ≠ ⊤ := by
    have hm : q.1 ∈ {x | u_ε x ≠ ⊤} := hq_top
    rw [hdom] at hm
    exact hm
  have hp_real : (1 - ε) * (u₀ p.1).toReal + ε * (u₁ p.1).toReal ≤ p.2 := by
    have := EReal.toReal_le_toReal hp (hbot p.1) (EReal.coe_ne_top p.2)
    rwa [htoReal p.1 hp₀ hp₁, EReal.toReal_coe] at this
  have hq_real : (1 - ε) * (u₀ q.1).toReal + ε * (u₁ q.1).toReal ≤ q.2 := by
    have := EReal.toReal_le_toReal hq (hbot q.1) (EReal.coe_ne_top q.2)
    rwa [htoReal q.1 hq₀ hq₁, EReal.toReal_coe] at this
  have hle₀ := TauCeti.le_coe_of_convex_epigraph hu₀_conv hp₀ hq₀ ha hb hab
  have hle₁ := TauCeti.le_coe_of_convex_epigraph hu₁_conv hp₁ hq₁ ha hb hab
  have hmul₀ : ((1 - ε : ℝ) : EReal) * u₀ (a • p.1 + b • q.1) ≤
      (((1 - ε) * (a * (u₀ p.1).toReal + b * (u₀ q.1).toReal) : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hle₀ (EReal.coe_nonneg.2 h1ε.le)
  have hmul₁ : (ε : EReal) * u₁ (a • p.1 + b • q.1) ≤
      ((ε * (a * (u₁ p.1).toReal + b * (u₁ q.1).toReal) : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hle₁ (EReal.coe_nonneg.2 hε₀.le)
  calc u_ε (a • p + b • q).1
      = ((1 - ε : ℝ) : EReal) * u₀ (a • p.1 + b • q.1) +
          (ε : EReal) * u₁ (a • p.1 + b • q.1) := rfl
    _ ≤ (((1 - ε) * (a * (u₀ p.1).toReal + b * (u₀ q.1).toReal) : ℝ) : EReal) +
          ((ε * (a * (u₁ p.1).toReal + b * (u₁ q.1).toReal) : ℝ) : EReal) :=
        add_le_add hmul₀ hmul₁
    _ ≤ ((a • p + b • q).2 : EReal) := by
        rw [← EReal.coe_add]
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, EReal.coe_le_coe_iff]
        nlinarith

/-- Almost-everywhere strong measurability of the Jacobian entropy integrand
`D.indicator (fun x ↦ if det(H x) = 0 then 0 else det(H x) * U(r x / det(H x)))` on `ℝᵈ`. -/
private theorem aestronglyMeasurable_entropy_jacobian {d : ℕ} {u : E[d] → EReal}
    (hu_conv : Convex ℝ {p : E[d] × ℝ | u p.1 ≤ p.2}) (hu_bot : ∀ x, u x ≠ ⊥)
    {H : E[d] → E[d] →L[ℝ] E[d]}
    (hH : ∀ᵐ x ∂(volume : Measure E[d]), x ∈ interior {x | u x ≠ ⊤} →
      ∃ y, ∀ δ > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ TauCeti.subdifferential (innerₗ E[d]) u x',
        ‖y' - y - H x (x' - x)‖ ≤ δ * ‖x' - x‖)
    {r : E[d] → ℝ} (hr : Measurable r) :
    AEStronglyMeasurable ((interior {x | u x ≠ ⊤}).indicator fun x ↦
      if (H x).det = 0 then 0 * r x
      else (H x).det * ((r x / (H x).det) * Real.log (r x / (H x).det))) volume := by
  obtain ⟨S, hSm, -, hDS, -, H', hH'm, hHS⟩ :=
    TauCeti.exists_measurableSet_ae_eq_interior_subdifferential_eq_gradient volume
      hu_conv hu_bot hH
  have hdet' : Measurable fun x : E[d] ↦ (H' x).det :=
    ContinuousLinearMap.continuous_det.measurable.comp hH'm
  have hVm : Measurable (S.indicator fun x : E[d] ↦
      if (H' x).det = 0 then 0 * r x
      else (H' x).det * ((r x / (H' x).det) * Real.log (r x / (H' x).det))) := by
    refine (Measurable.ite (measurableSet_eq_fun hdet' measurable_const) ?_ ?_).indicator hSm
    · exact measurable_const.mul hr
    · exact hdet'.mul ((hr.div hdet').mul (Real.measurable_log.comp (hr.div hdet')))
  refine hVm.aestronglyMeasurable.congr ?_
  filter_upwards [hDS.mem_iff] with x hx
  by_cases hxS : x ∈ S
  · simp [indicator_of_mem hxS, indicator_of_mem (hx.2 hxS), hHS x hxS]
  · simp [indicator_of_notMem hxS, indicator_of_notMem (mt hx.1 hxS)]

/-- Verification of `AssumptionB3` for `negEntropyObj d`: the Boltzmann negative entropy is convex
along generalized geodesics anchored at regular measures in `P₂(ℝᵈ)`. -/
theorem assumptionB3_negEntropyObj (d : ℕ) : AssumptionB3 (negEntropyObj d) := by
  rw [assumptionB3_def, isGenGeodesicallyConvex_def]
  intro μ π ν hν ε hε
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hsub : Subsingleton P2[0] := subsingleton_wassersteinSpace_zero
    have hμ_eq : pushforwardL2 ν (fun x ↦ ε • otMap ν π x + (1 - ε) • otMap ν μ x)
        (((memLp_otMap hν π).const_smul ε).add ((memLp_otMap hν μ).const_smul (1 - ε))) = μ :=
      hsub.elim _ _
    have hπ_eq : π = μ := hsub.elim _ _
    rw [hμ_eq, hπ_eq]
    generalize hval : negEntropyObj 0 μ = z
    cases z with
    | bot => exact ((assumptionB1_negEntropyObj 0).ne_bot μ hval).elim
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    | top =>
      rcases hε.1.eq_or_lt with rfl | hε₀
      · simp
      · rw [EReal.coe_mul_top_of_pos hε₀]
        rcases hε.2.eq_or_lt with rfl | hε₁
        · simp
        · rw [EReal.coe_mul_top_of_pos (sub_pos.2 hε₁), EReal.top_add_top]
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : Nontrivial E[d] := nontrivial_euclid_of_neZero d
  set μ_ε : P2[d] := pushforwardL2 ν (fun x ↦ ε • otMap ν π x + (1 - ε) • otMap ν μ x)
    (((memLp_otMap hν π).const_smul ε).add ((memLp_otMap hν μ).const_smul (1 - ε)))
  have hμ_ε_coe :
      meas[d, μ_ε] = meas[d, ν].map (fun x ↦ ε • otMap ν π x + (1 - ε) • otMap ν μ x) :=
    coe_pushforwardL2 _ _ _
  clear_value μ_ε
  rcases hε.1.eq_or_lt with rfl | hε₀
  · have heq : μ_ε = μ := by
      apply wassersteinSpace_ext
      rw [hμ_ε_coe, ← map_otMap hν μ]
      exact Measure.map_congr (.of_forall fun x ↦ by simp)
    rw [heq]
    simp
  rcases hε.2.eq_or_lt with rfl | hε₁
  · have heq : μ_ε = π := by
      apply wassersteinSpace_ext
      rw [hμ_ε_coe, ← map_otMap hν π]
      exact Measure.map_congr (.of_forall fun x ↦ by simp)
    rw [heq]
    simp
  have h1ε : 0 < 1 - ε := sub_pos.2 hε₁
  have hB1 := assumptionB1_negEntropyObj d
  by_cases hfin : negEntropyObj d π ≠ ⊤ ∧ negEntropyObj d μ ≠ ⊤
  swap
  · rw [EReal.coe_mul_add_coe_mul_eq_top hε₀ h1ε (hB1.ne_bot π) (hB1.ne_bot μ)
      (by simpa only [not_and_or, not_not] using hfin)]
    exact le_top
  obtain ⟨hπ_top, hμ_top⟩ := hfin
  have hμ_ac : meas[d, μ] ≪ volume :=
    (hB1.isRegularWasserstein_of_ne_top hμ_top).absolutelyContinuous
  have hπ_ac : meas[d, π] ≪ volume :=
    (hB1.isRegularWasserstein_of_ne_top hπ_top).absolutelyContinuous
  have hν_ac : meas[d, ν] ≪ volume := hν.absolutelyContinuous
  -- Extract Brenier potentials `u₀` (from `ν` to `μ`) and `u₁` (from `ν` to `π`).
  obtain ⟨u₀, hu₀_conv, -, hu₀_bot, hu₀_diff, hT₀, -, hu₀_uniq⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient hν_ac
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top ν μ)
  obtain ⟨u₁, hu₁_conv, -, hu₁_bot, hu₁_diff, hT₁, -, hu₁_uniq⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient hν_ac
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top ν π)
  have hot₀ : otMap ν μ =ᵐ[meas[d, ν]] ∇ fun x ↦ (u₀ x).toReal :=
    hu₀_uniq (otMap ν μ) (isKantorovichOptimalTransportMap_otMap hν μ)
  have hot₁ : otMap ν π =ᵐ[meas[d, ν]] ∇ fun x ↦ (u₁ x).toReal :=
    hu₁_uniq (otMap ν π) (isKantorovichOptimalTransportMap_otMap hν π)
  have hmap₀ : meas[d, ν].map (∇ fun x ↦ (u₀ x).toReal) = meas[d, μ] := hT₀.toHasLaw.map_eq
  have hmap₁ : meas[d, ν].map (∇ fun x ↦ (u₁ x).toReal) = meas[d, π] := hT₁.toHasLaw.map_eq
  -- Interpolated potential `u_ε = (1 - ε) u₀ + ε u₁`.
  set u_ε : E[d] → EReal := fun x ↦ ((1 - ε : ℝ) : EReal) * u₀ x + (ε : EReal) * u₁ x
  obtain ⟨huε_bot, huε_dom, huε_toReal, huε_conv⟩ :=
    convex_epigraph_smul_add_smul hu₀_conv hu₁_conv hu₀_bot hu₁_bot hε₀ hε₁
  set D₀ : Set E[d] := interior {x | u₀ x ≠ ⊤}
  set D₁ : Set E[d] := interior {x | u₁ x ≠ ⊤}
  set D_ε : Set E[d] := interior {x | u_ε x ≠ ⊤}
  have hDε_eq : D_ε = D₀ ∩ D₁ := by
    dsimp only [D_ε, D₀, D₁]
    rw [huε_dom, interior_inter]
  have hνD₀ : ∀ᵐ x ∂meas[d, ν], x ∈ D₀ :=
    hu₀_diff.mono fun x hx ↦ mem_interior_iff_mem_nhds.2 hx.1
  have hνD₁ : ∀ᵐ x ∂meas[d, ν], x ∈ D₁ :=
    hu₁_diff.mono fun x hx ↦ mem_interior_iff_mem_nhds.2 hx.1
  have hνDε : ∀ᵐ x ∂meas[d, ν], x ∈ D_ε := by
    filter_upwards [hνD₀, hνD₁] with x hx₀ hx₁
    rw [hDε_eq]
    exact ⟨hx₀, hx₁⟩
  -- On `D₀ ∩ D₁`, `u_ε.toReal` agrees locally with `(1 - ε) u₀.toReal + ε u₁.toReal`.
  have htoReal_ev : ∀ x ∈ D_ε,
      (fun x' ↦ (u_ε x').toReal) =ᶠ[𝓝 x]
        fun x' ↦ (1 - ε) * (u₀ x').toReal + ε * (u₁ x').toReal := by
    intro x hx
    filter_upwards [isOpen_interior.mem_nhds hx] with x' hx'
    change x' ∈ D_ε at hx'
    rw [hDε_eq] at hx'
    exact huε_toReal x' (interior_subset hx'.1) (interior_subset hx'.2)
  have hgrad_pt : ∀ x ∈ D_ε,
      DifferentiableAt ℝ (fun x' ↦ (u₀ x').toReal) x →
      DifferentiableAt ℝ (fun x' ↦ (u₁ x').toReal) x →
      ∇ (fun x' ↦ (u_ε x').toReal) x =
        (1 - ε) • ∇ (fun x' ↦ (u₀ x').toReal) x + ε • ∇ (fun x' ↦ (u₁ x').toReal) x := by
    intro x hx hd₀ hd₁
    have hfeq : fderiv ℝ (fun x' ↦ (u_ε x').toReal) x =
        fderiv ℝ ((1 - ε) • (fun x' : E[d] ↦ (u₀ x').toReal) +
          ε • (fun x' : E[d] ↦ (u₁ x').toReal)) x :=
      (htoReal_ev x hx).fderiv_eq
    have hgrad_eq : ∇ (fun x' ↦ (u_ε x').toReal) x =
        ∇ ((1 - ε) • (fun x' : E[d] ↦ (u₀ x').toReal) +
            ε • (fun x' : E[d] ↦ (u₁ x').toReal)) x :=
      congrArg (InnerProductSpace.toDual ℝ E[d]).symm hfeq
    rw [hgrad_eq, TauCeti.gradient_add (hd₀.const_smul _) (hd₁.const_smul _),
      TauCeti.gradient_const_smul, TauCeti.gradient_const_smul]
    simp
  have hmap_ε : meas[d, μ_ε] = meas[d, ν].map (∇ fun x' ↦ (u_ε x').toReal) := by
    rw [hμ_ε_coe]
    refine Measure.map_congr ?_
    filter_upwards [hνDε, hu₀_diff, hu₁_diff, hot₀, hot₁] with x hxD hx₀ hx₁ ht₀ ht₁
    rw [hgrad_pt x hxD hx₀.2 hx₁.2, ht₀, ht₁, add_comm]
  -- Extract Alexandrov Hessians for `u₀`, `u₁`, and `u_ε`.
  obtain ⟨H₀, hH₀, -⟩ :=
    TauCeti.exists_mongeAmpereMeasure_eq_singularPart_add_withDensity (volume : Measure E[d])
      hu₀_conv hu₀_bot
  obtain ⟨H₁, hH₁, -⟩ :=
    TauCeti.exists_mongeAmpereMeasure_eq_singularPart_add_withDensity (volume : Measure E[d])
      hu₁_conv hu₁_bot
  obtain ⟨H_ε, hHε, -⟩ :=
    TauCeti.exists_mongeAmpereMeasure_eq_singularPart_add_withDensity (volume : Measure E[d])
      huε_conv huε_bot
  have hH₀' : ∀ᵐ x ∂(volume : Measure E[d]), x ∈ D₀ →
      ∃ y, ∀ δ > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ TauCeti.subdifferential (innerₗ E[d]) u₀ x',
        ‖y' - y - H₀ x (x' - x)‖ ≤ δ * ‖x' - x‖ := by
    filter_upwards [hH₀] with x hx hxD; exact ⟨_, (hx (interior_subset hxD)).2⟩
  have hH₁' : ∀ᵐ x ∂(volume : Measure E[d]), x ∈ D₁ →
      ∃ y, ∀ δ > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ TauCeti.subdifferential (innerₗ E[d]) u₁ x',
        ‖y' - y - H₁ x (x' - x)‖ ≤ δ * ‖x' - x‖ := by
    filter_upwards [hH₁] with x hx hxD; exact ⟨_, (hx (interior_subset hxD)).2⟩
  have hHε' : ∀ᵐ x ∂(volume : Measure E[d]), x ∈ D_ε →
      ∃ y, ∀ δ > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ TauCeti.subdifferential (innerₗ E[d]) u_ε x',
        ‖y' - y - H_ε x (x' - x)‖ ≤ δ * ‖x' - x‖ := by
    filter_upwards [hHε] with x hx hxD; exact ⟨_, (hx (interior_subset hxD)).2⟩
  -- Uniqueness of symmetric second-order Taylor expansions gives `H_ε = (1 - ε) H₀ + ε H₁` a.e.
  have hH_comb : ∀ᵐ x ∂(volume : Measure E[d]), x ∈ D_ε →
      (H₀ x).IsPositive ∧ (H₁ x).IsPositive ∧ (H_ε x).IsPositive ∧
        H_ε x = (1 - ε) • H₀ x + ε • H₁ x := by
    filter_upwards [hH₀, hH₁, hHε] with x hx₀ hx₁ hxε hxD
    have hxD₀ : x ∈ D₀ := (hDε_eq ▸ hxD).1
    have hxD₁ : x ∈ D₁ := (hDε_eq ▸ hxD).2
    obtain ⟨hpos₀, hexp₀⟩ := hx₀ (interior_subset hxD₀)
    obtain ⟨hpos₁, hexp₁⟩ := hx₁ (interior_subset hxD₁)
    obtain ⟨hposε, hexpε⟩ := hxε (interior_subset hxD)
    have hne₀ := TauCeti.eventually_nonempty_subdifferential hu₀_conv hu₀_bot
      (mem_interior_iff_mem_nhds.1 hxD₀)
    have hne₁ := TauCeti.eventually_nonempty_subdifferential hu₁_conv hu₁_bot
      (mem_interior_iff_mem_nhds.1 hxD₁)
    have hneε := TauCeti.eventually_nonempty_subdifferential huε_conv huε_bot
      (mem_interior_iff_mem_nhds.1 hxD)
    have hT₀_o := TauCeti.isLittleO_of_forall_mem_subdifferential_norm_sub_le hne₀ hexp₀
    have hT₁_o := TauCeti.isLittleO_of_forall_mem_subdifferential_norm_sub_le hne₁ hexp₁
    have hTε_o := TauCeti.isLittleO_of_forall_mem_subdifferential_norm_sub_le hneε hexpε
    have hd₀ := (TauCeti.hasGradientAt_toReal_of_forall_mem_subdifferential_norm_sub_le
      hne₀ hexp₀).differentiableAt
    have hd₁ := (TauCeti.hasGradientAt_toReal_of_forall_mem_subdifferential_norm_sub_le
      hne₁ hexp₁).differentiableAt
    have hgrad_x := hgrad_pt x hxD hd₀ hd₁
    have hsum_o : (fun x' ↦ (u_ε x').toReal - (u_ε x).toReal -
        ⟪∇ (fun x' ↦ (u_ε x').toReal) x, x' - x⟫ -
        ⟪((1 - ε) • H₀ x + ε • H₁ x) (x' - x), x' - x⟫ / 2) =o[𝓝 x]
        fun x' ↦ ‖x' - x‖ ^ 2 := by
      refine ((hT₀_o.const_mul_left (1 - ε)).add (hT₁_o.const_mul_left ε)).congr' ?_ .rfl
      filter_upwards [htoReal_ev x hxD] with x' hx'
      rw [hx', huε_toReal x (interior_subset hxD₀) (interior_subset hxD₁), hgrad_x]
      simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
      ring
    have hsym_comb :
        (((1 - ε) • H₀ x + ε • H₁ x : E[d] →L[ℝ] E[d]) : E[d] →ₗ[ℝ] E[d]).IsSymmetric := by
      intro v w
      change ⟪(1 - ε) • H₀ x v + ε • H₁ x v, w⟫ = ⟪v, (1 - ε) • H₀ x w + ε • H₁ x w⟫
      have hs₀ : ⟪H₀ x v, w⟫ = ⟪v, H₀ x w⟫ := hpos₀.isSymmetric v w
      have hs₁ : ⟪H₁ x v, w⟫ = ⟪v, H₁ x w⟫ := hpos₁.isSymmetric v w
      rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        inner_smul_right, inner_smul_right, hs₀, hs₁]
    exact ⟨hpos₀, hpos₁, hposε,
      TauCeti.eq_of_isSymmetric_of_isLittleO hposε.isSymmetric hsym_comb hTε_o hsum_o⟩
  -- Both endpoint transports have zero singular part, so `det(H₀) ≠ 0` and `det(H₁) ≠ 0` `ν`-a.e.
  have hdet₀_zero : meas[d, ν] {x | (H₀ x).det = 0} = 0 := by
    rw [← TauCeti.singularPart_map_gradient_apply_univ volume hu₀_conv hu₀_bot hH₀' hν_ac hνD₀,
      hmap₀, Measure.singularPart_eq_zero_of_ac hμ_ac]
    simp
  have hdet₁_zero : meas[d, ν] {x | (H₁ x).det = 0} = 0 := by
    rw [← TauCeti.singularPart_map_gradient_apply_univ volume hu₁_conv hu₁_bot hH₁' hν_ac hνD₁,
      hmap₁, Measure.singularPart_eq_zero_of_ac hπ_ac]
    simp
  have hdet₀_ae : ∀ᵐ x ∂meas[d, ν], (H₀ x).det ≠ 0 :=
    ae_iff.2 (by simpa only [not_not] using hdet₀_zero)
  have hdet₁_ae : ∀ᵐ x ∂meas[d, ν], (H₁ x).det ≠ 0 :=
    ae_iff.2 (by simpa only [not_not] using hdet₁_zero)
  -- By Minkowski determinant concavity, `det(H_ε) > 0` `ν`-a.e. as well.
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E[d] : ℝ) :=
    Nat.cast_pos.2 Module.finrank_pos
  have hn_inv_ne : (Module.finrank ℝ E[d] : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn_pos.ne'
  have hdetε_ae : ∀ᵐ x ∂meas[d, ν], (H_ε x).det ≠ 0 := by
    filter_upwards [hνDε, hdet₀_ae, hdet₁_ae, hν_ac.ae_le hH_comb] with x hxD hd₀ hd₁ hcomb
    obtain ⟨hpos₀, hpos₁, -, hHeq⟩ := hcomb hxD
    have hpos₀' := (ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hpos₀
    have hpos₁' := (ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hpos₁
    have hJ₀_pos : 0 < (H₀ x).det := lt_of_le_of_ne hpos₀'.det_nonneg (Ne.symm hd₀)
    have hJ₁_pos : 0 < (H₁ x).det := lt_of_le_of_ne hpos₁'.det_nonneg (Ne.symm hd₁)
    have hmink := LinearMap.concaveOn_det_rpow.2 hpos₀' hpos₁' h1ε.le hε₀.le (sub_add_cancel 1 ε)
    simp only [smul_eq_mul] at hmink
    have hHeq_det : ((1 - ε) • (H₀ x : E[d] →ₗ[ℝ] E[d]) +
        ε • (H₁ x : E[d] →ₗ[ℝ] E[d])).det = (H_ε x).det := by
      rw [hHeq]
      rfl
    rw [hHeq_det] at hmink
    have hpos_rpow : 0 < ((H_ε x).det) ^ (Module.finrank ℝ E[d] : ℝ)⁻¹ := by
      have : 0 < (1 - ε) * ((H₀ x).det) ^ (Module.finrank ℝ E[d] : ℝ)⁻¹ +
          ε * ((H₁ x).det) ^ (Module.finrank ℝ E[d] : ℝ)⁻¹ := by positivity
      exact this.trans_le hmink
    intro hzero
    rw [hzero, Real.zero_rpow hn_inv_ne] at hpos_rpow
    exact lt_irrefl 0 hpos_rpow
  have hdetε_zero : meas[d, ν] {x | (H_ε x).det = 0} = 0 := by
    simpa only [not_not] using ae_iff.1 hdetε_ae
  -- Rewrite all three Boltzmann entropies via `TauCeti.internalEnergy_map_gradient` (`L = 0`).
  set U : ℝ → ℝ := fun s ↦ s * Real.log s
  have hU0 : U 0 = 0 := by simp [U]
  set r : E[d] → ℝ := fun x ↦ (meas[d, ν].rnDeriv volume x).toReal
  have hr_meas : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hE₀ : negEntropyObj d μ = TauCeti.potentialEnergy (D₀.indicator fun x ↦
      if (H₀ x).det = 0 then 0 * r x else (H₀ x).det * U (r x / (H₀ x).det)) volume := by
    rw [negEntropyObj_def, ← hmap₀, TauCeti.boltzmannEntropy_def]
    exact TauCeti.internalEnergy_map_gradient volume hU0 hu₀_conv hu₀_bot hH₀' hν_ac hνD₀
      (.inr hdet₀_zero)
  have hE₁ : negEntropyObj d π = TauCeti.potentialEnergy (D₁.indicator fun x ↦
      if (H₁ x).det = 0 then 0 * r x else (H₁ x).det * U (r x / (H₁ x).det)) volume := by
    rw [negEntropyObj_def, ← hmap₁, TauCeti.boltzmannEntropy_def]
    exact TauCeti.internalEnergy_map_gradient volume hU0 hu₁_conv hu₁_bot hH₁' hν_ac hνD₁
      (.inr hdet₁_zero)
  have hEε : negEntropyObj d μ_ε =
      TauCeti.potentialEnergy (D_ε.indicator fun x ↦
        if (H_ε x).det = 0 then 0 * r x else (H_ε x).det * U (r x / (H_ε x).det)) volume := by
    rw [negEntropyObj_def, hmap_ε, TauCeti.boltzmannEntropy_def]
    exact TauCeti.internalEnergy_map_gradient volume hU0 huε_conv huε_bot hHε' hν_ac hνDε
      (.inr hdetε_zero)
  rw [hEε, hE₁, hE₀, add_comm ((ε : EReal) * _)]
  refine TauCeti.potentialEnergy_le_mul_add_mul
    (aestronglyMeasurable_entropy_jacobian hu₀_conv hu₀_bot hH₀' hr_meas)
    (aestronglyMeasurable_entropy_jacobian hu₁_conv hu₁_bot hH₁' hr_meas)
    (hE₀ ▸ hB1.ne_bot μ) (hE₁ ▸ hB1.ne_bot π) hε ?_
  -- Pointwise inequality via Minkowski determinant concavity and concavity of `Real.log`.
  have hν_good : ∀ᵐ x ∂meas[d, ν],
      x ∈ D₀ ∧ x ∈ D₁ ∧ (H₀ x).det ≠ 0 ∧ (H₁ x).det ≠ 0 ∧ (H_ε x).det ≠ 0 := by
    filter_upwards [hνD₀, hνD₁, hdet₀_ae, hdet₁_ae, hdetε_ae] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae volume hν_good, hH_comb] with
    x hrn_imp hcomb
  rcases (ENNReal.toReal_nonneg : 0 ≤ r x).eq_or_lt with hr0 | hr_pos
  · -- Where `r x = 0`, all three integrands vanish unconditionally.
    have h0 : r x = 0 := hr0.symm
    have hind_zero : ∀ (D : Set E[d]) (H : E[d] → E[d] →L[ℝ] E[d]),
        D.indicator (fun y ↦ if (H y).det = 0 then 0 * r y
          else (H y).det * U (r y / (H y).det)) x = 0 := fun D H ↦ by
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD, h0]
        split_ifs <;> simp [U]
      · exact indicator_of_notMem hxD _
    rw [hind_zero D_ε H_ε, hind_zero D₀ H₀, hind_zero D₁ H₁]
    simp
  · -- Where `r x > 0`, `rnDeriv ≠ 0`, so `x ∈ D₀ ∩ D₁ = D_ε` and all three determinants are `> 0`.
    have hrn_ne : meas[d, ν].rnDeriv volume x ≠ 0 := fun h ↦ by
      simp [h] at hr_pos
    obtain ⟨hxD₀, hxD₁, hd₀, hd₁, hdε⟩ := hrn_imp hrn_ne
    have hxDε : x ∈ D_ε := by rw [hDε_eq]; exact ⟨hxD₀, hxD₁⟩
    obtain ⟨hpos₀, hpos₁, hposε, hHeq⟩ := hcomb hxDε
    have hpos₀' := (ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hpos₀
    have hpos₁' := (ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hpos₁
    have hposε' := (ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hposε
    have hJ₀ : 0 < (H₀ x).det := lt_of_le_of_ne hpos₀'.det_nonneg (Ne.symm hd₀)
    have hJ₁ : 0 < (H₁ x).det := lt_of_le_of_ne hpos₁'.det_nonneg (Ne.symm hd₁)
    have hJε : 0 < (H_ε x).det := lt_of_le_of_ne hposε'.det_nonneg (Ne.symm hdε)
    have hmink := LinearMap.concaveOn_det_rpow.2 hpos₀' hpos₁' h1ε.le hε₀.le (sub_add_cancel 1 ε)
    simp only [smul_eq_mul] at hmink
    have hHeq_det : ((1 - ε) • (H₀ x : E[d] →ₗ[ℝ] E[d]) +
        ε • (H₁ x : E[d] →ₗ[ℝ] E[d])).det = (H_ε x).det := by
      rw [hHeq]; rfl
    rw [hHeq_det] at hmink
    set q : ℝ := (Module.finrank ℝ E[d] : ℝ)⁻¹
    have hq_pos : 0 < q := inv_pos.2 hn_pos
    set a₀ : ℝ := ((H₀ x).det) ^ q
    set a₁ : ℝ := ((H₁ x).det) ^ q
    have ha₀ : 0 < a₀ := Real.rpow_pos_of_pos hJ₀ q
    have ha₁ : 0 < a₁ := Real.rpow_pos_of_pos hJ₁ q
    set a_comb : ℝ := (1 - ε) * a₀ + ε * a₁
    have hcomb_pos : 0 < a_comb := by positivity
    have hlog_conc : (1 - ε) * Real.log a₀ + ε * Real.log a₁ ≤ Real.log a_comb := by
      have h₀ := Real.log_le_sub_one_of_pos (div_pos ha₀ hcomb_pos)
      have h₁ := Real.log_le_sub_one_of_pos (div_pos ha₁ hcomb_pos)
      rw [Real.log_div ha₀.ne' hcomb_pos.ne'] at h₀
      rw [Real.log_div ha₁.ne' hcomb_pos.ne'] at h₁
      have hsum : (1 - ε) * (a₀ / a_comb - 1) + ε * (a₁ / a_comb - 1) = 0 := by
        have hac_eq : (1 - ε) * a₀ + ε * a₁ = a_comb := rfl
        field_simp [hcomb_pos.ne']
        linarith
      nlinarith
    have hlog_mono : Real.log a_comb ≤ Real.log (((H_ε x).det) ^ q) :=
      Real.log_le_log hcomb_pos hmink
    have hlog_rpow_le : (1 - ε) * Real.log a₀ + ε * Real.log a₁ ≤
        Real.log (((H_ε x).det) ^ q) := hlog_conc.trans hlog_mono
    rw [Real.log_rpow hJ₀, Real.log_rpow hJ₁, Real.log_rpow hJε] at hlog_rpow_le
    have hlog_det_le : (1 - ε) * Real.log (H₀ x).det + ε * Real.log (H₁ x).det ≤
        Real.log (H_ε x).det := by
      have hmul := mul_le_mul_of_nonneg_left hlog_rpow_le (inv_pos.2 hq_pos).le
      have hq0 : q ≠ 0 := hq_pos.ne'
      calc (1 - ε) * Real.log (H₀ x).det + ε * Real.log (H₁ x).det
          = q⁻¹ * ((1 - ε) * (q * Real.log (H₀ x).det) + ε * (q * Real.log (H₁ x).det)) := by
            field_simp [hq0]
        _ ≤ q⁻¹ * (q * Real.log (H_ε x).det) := hmul
        _ = Real.log (H_ε x).det := inv_mul_cancel_left₀ hq0 _
    rw [indicator_of_mem hxDε, indicator_of_mem hxD₀, indicator_of_mem hxD₁]
    simp only [hdε, hd₀, hd₁, ↓reduceIte]
    have hsimp_U : ∀ {J : ℝ}, 0 < J →
        J * U (r x / J) = r x * Real.log (r x) - r x * Real.log J := by
      intro J hJ
      dsimp only [U]
      rw [← mul_assoc, mul_div_cancel₀ _ hJ.ne', Real.log_div hr_pos.ne' hJ.ne', mul_sub]
    rw [hsimp_U hJε, hsimp_U hJ₀, hsimp_U hJ₁]
    have hrmul := mul_le_mul_of_nonneg_left hlog_det_le hr_pos.le
    nlinarith

/-! ### Kullback–Leibler divergence decomposition and global optimality of `𝒩(0, I_d)` -/

/-- Tilting Lebesgue measure on `ℝᵈ` by `-(1/2) d(x, 0)²` yields the standard Gaussian measure
`μ_⋆ = 𝒩(0, I_d)`. -/
theorem tilted_volume_half_dist_sq (d : ℕ) :
    (volume : Measure E[d]).tilted (fun x ↦ -(1 / 2 * dist x 0 ^ (2 : ℝ≥0∞).toReal)) =
      meas[d, stdGaussianWasserstein d] := by
  have h1inv : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  rw [Measure.tilted, integral_exp_neg_half_dist_sq d, coe_stdGaussianWasserstein,
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  congr 1
  simp only [Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one, sub_zero, h1inv,
    Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq, ENNReal.toReal_ofNat,
    Real.rpow_two, dist_zero_right]
  rw [div_eq_inv_mul, ← Real.rpow_neg (by positivity)]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- Exact composite objective formula on `P₂(ℝᵈ)`:
`𝒢(μ) = KL(μ | μ_⋆) - (d / 2) log(2π)` for every `μ ∈ P₂(ℝᵈ)`. -/
theorem compositeObj_quadPotential_negEntropyObj_eq_klDiv_sub (d : ℕ) (μ : P2[d]) :
    compositeObj (quadPotential d) (negEntropyObj d) μ =
      (klDiv meas[d, μ] meas[d, stdGaussianWasserstein d] : EReal) +
        ((-(d : ℝ) / 2 * Real.log (2 * Real.pi) : ℝ) : EReal) := by
  have hm := integrable_exp_neg_mul_dist_sq (d := d) (a := 1 / 2) (by positivity)
  rw [compositeObj_def, (assumptionA1_quadPotential d).potentialObj_eq_coe_integral μ,
    negEntropyObj_def, TauCeti.WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add hm μ,
    tilted_volume_half_dist_sq d, integral_exp_neg_half_dist_sq d,
    Real.log_rpow (by positivity)]
  have hint_eq : 1 / 2 * ∫ x, dist x 0 ^ (2 : ℝ≥0∞).toReal ∂meas[d, μ] =
      ∫ x, quadPotential d x ∂meas[d, μ] := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [quadPotential_apply, ENNReal.toReal_ofNat, Real.rpow_two, dist_zero_right]
    ring
  rw [hint_eq]
  set I : ℝ := ∫ x, quadPotential d x ∂meas[d, μ]
  set K : EReal := (klDiv meas[d, μ] meas[d, stdGaussianWasserstein d] : EReal)
  set C : ℝ := (d : ℝ) / 2 * Real.log (2 * Real.pi)
  rw [add_comm (I : EReal) _, add_assoc, ← EReal.coe_add]
  congr 2
  ring

/-- Value of the composite objective at the standard Gaussian `μ_⋆ = 𝒩(0, I_d)`:
`𝒢(μ_⋆) = -(d / 2) log(2π)`. -/
theorem compositeObj_quadPotential_negEntropyObj_stdGaussian (d : ℕ) :
    compositeObj (quadPotential d) (negEntropyObj d) (stdGaussianWasserstein d) =
      ((-(d : ℝ) / 2 * Real.log (2 * Real.pi) : ℝ) : EReal) := by
  rw [compositeObj_quadPotential_negEntropyObj_eq_klDiv_sub]
  simp

/-- Kullback–Leibler divergence decomposition of the composite objective:
`𝒢(μ) = KL(μ | μ_⋆) + 𝒢(μ_⋆)` for every `μ ∈ P₂(ℝᵈ)`. -/
theorem compositeObj_quadPotential_negEntropyObj_eq_klDiv_add (d : ℕ) (μ : P2[d]) :
    compositeObj (quadPotential d) (negEntropyObj d) μ =
      (klDiv meas[d, μ] meas[d, stdGaussianWasserstein d] : EReal) +
        compositeObj (quadPotential d) (negEntropyObj d) (stdGaussianWasserstein d) := by
  rw [compositeObj_quadPotential_negEntropyObj_stdGaussian,
    compositeObj_quadPotential_negEntropyObj_eq_klDiv_sub]

/-- Global optimality of `μ_⋆ = 𝒩(0, I_d)` for the composite objective
`𝒢(μ) = ℰ_F(μ) + ℋ(μ)` over `P₂(ℝᵈ)`. -/
theorem isMinOn_stdGaussianWasserstein (d : ℕ) :
    IsMinOn (compositeObj (quadPotential d) (negEntropyObj d)) univ (stdGaussianWasserstein d) := by
  intro μ _
  change compositeObj (quadPotential d) (negEntropyObj d) (stdGaussianWasserstein d) ≤
    compositeObj (quadPotential d) (negEntropyObj d) μ
  rw [compositeObj_quadPotential_negEntropyObj_eq_klDiv_add d μ]
  exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)

/-- Uniqueness of the global minimizer: `𝒢(μ) = 𝒢(μ_⋆)` if and only if `μ = μ_⋆`. -/
theorem compositeObj_eq_min_iff_eq_stdGaussianWasserstein {d : ℕ} {μ : P2[d]} :
    compositeObj (quadPotential d) (negEntropyObj d) μ =
      compositeObj (quadPotential d) (negEntropyObj d) (stdGaussianWasserstein d) ↔
      μ = stdGaussianWasserstein d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [compositeObj_quadPotential_negEntropyObj_eq_klDiv_sub,
    compositeObj_quadPotential_negEntropyObj_stdGaussian] at h
  set C : ℝ := -(d : ℝ) / 2 * Real.log (2 * Real.pi)
  have hne_top : klDiv meas[d, μ] meas[d, stdGaussianWasserstein d] ≠ ∞ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at h
    exact EReal.coe_ne_top C h.symm
  rw [← EReal.coe_ennreal_toReal hne_top, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
  have htoReal_zero : (klDiv meas[d, μ] meas[d, stdGaussianWasserstein d]).toReal = 0 := by
    linarith
  have hkl_zero : klDiv meas[d, μ] meas[d, stdGaussianWasserstein d] = 0 := by
    rw [← ENNReal.ofReal_toReal hne_top, htoReal_zero, ENNReal.ofReal_zero]
  exact wassersteinSpace_ext (klDiv_eq_zero_iff.1 hkl_zero)

/-- Joint satisfiability of all standing smooth/nonsmooth composite variational hypotheses on
`P₂(ℝᵈ)` (`d ≥ 1`) for the multidimensional Gaussian sampling problem: `F = quadPotential d`
is `1`-smooth and `1`-strongly convex, `ℋ = negEntropyObj d` satisfies `B1`, `B2`, and `B3` while
taking the value `⊤` on point masses, every isotropic Gaussian initial law `𝒩(m₀, σ₀² I_d)` lies
in `P₂ʳ(ℝᵈ)`, and `μ_⋆ = 𝒩(0, I_d)` is the global minimizer of `𝒢 = ℰ_F + ℋ`. -/
theorem sampling_problem_assumptions_satisfied (d : ℕ) [NeZero d] (m₀ : E[d]) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) :
    AssumptionA1 1 (quadPotential d) ∧
    AssumptionA2 1 (quadPotential d) ∧
    AssumptionB1 (negEntropyObj d) ∧
    AssumptionB2 (negEntropyObj d) ∧
    AssumptionB3 (negEntropyObj d) ∧
    IsRegularWasserstein (gaussianWasserstein m₀ hσ₀) ∧
    IsMinOn (compositeObj (quadPotential d) (negEntropyObj d)) univ (stdGaussianWasserstein d) ∧
    (∃ x : P2[d], negEntropyObj d x = ⊤) :=
  ⟨assumptionA1_quadPotential d,
   assumptionA2_quadPotential d,
   assumptionB1_negEntropyObj d,
   assumptionB2_negEntropyObj d,
   assumptionB3_negEntropyObj d,
   isRegularWasserstein_gaussianWasserstein m₀ hσ₀,
   isMinOn_stdGaussianWasserstein d,
   ⟨diracWasserstein 0, negEntropyObj_dirac_eq_top 0⟩⟩

/-! ### End-to-end Forward-Backward Euler convergence for Gaussian sampling -/

/-- For every step size `γ ∈ (0, 1)` and regular initial distribution `μ₀ ∈ P₂ʳ(ℝᵈ)`, there exists
a unique iterate sequence `μ : ℕ → P₂(ℝᵈ)` initialized at `μ₀` generated by the Forward-Backward
Euler scheme for `quadPotential d` and `negEntropyObj d`. -/
theorem existsUnique_isFBSequence_quadPotential_negEntropyObj {d : ℕ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {μ₀ : P2[d]} (hμ₀ : IsRegularWasserstein μ₀) :
    ∃! μ : ℕ → P2[d], μ 0 = μ₀ ∧
      ∃ ν : ℕ → P2[d], IsFBSequence (quadPotential d) (negEntropyObj d) γ μ ν := by
  have hγL : γ * 1 < 1 := by simpa only [mul_one] using hγ₁
  obtain ⟨μ, ν, hμ0, hFB⟩ := exists_isFBSequence_quadPotential_negEntropyObj hγ₀ μ₀
  refine ⟨μ, ⟨hμ0, ν, hFB⟩, ?_⟩
  rintro μ' ⟨hμ'0, ν', hFB'⟩
  exact funext (unique_isFBSequence (assumptionA1_quadPotential d) (assumptionB1_negEntropyObj d)
    (assumptionB3_negEntropyObj d) hγ₀ hγL hμ₀ hμ'0 hμ0 hFB' hFB).1

/-- Non-asymptotic convergence of the Forward-Backward Euler scheme for `quadPotential d` and
`negEntropyObj d` toward the standard Gaussian target `μ_⋆ = 𝒩(0, I_d)` when `0 < γ < 1` and
`μ 0 ∈ P₂ʳ(ℝᵈ)`: the Kullback–Leibler divergence `KL(μ_n | μ_⋆)` decreases monotonically, is finite
for all `n ≥ 1`, and decays at rate `W₂²(μ_0, μ_⋆) / (2 γ n)` for `n > 0`, while the squared
Wasserstein distance satisfies `W₂²(μ_n, μ_⋆) ≤ (1 - γ)^n W₂²(μ_0, μ_⋆)` and converges to `0`. -/
theorem sampling_fb_convergence {d : ℕ} {γ : ℝ} {μ ν : ℕ → P2[d]}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hμ₀ : IsRegularWasserstein (μ 0))
    (hFB : IsFBSequence (quadPotential d) (negEntropyObj d) γ μ ν) :
    (∀ n : ℕ, klDiv meas[d, μ (n + 1)] meas[d, stdGaussianWasserstein d] ≤
        klDiv meas[d, μ n] meas[d, stdGaussianWasserstein d]) ∧
      (∀ n : ℕ, klDiv meas[d, μ (n + 1)] meas[d, stdGaussianWasserstein d] ≠ ∞) ∧
      (∀ {n : ℕ}, 0 < n →
        (klDiv meas[d, μ n] meas[d, stdGaussianWasserstein d]).toReal ≤
          dist (μ 0) (stdGaussianWasserstein d) ^ 2 / (2 * γ * (n : ℝ))) ∧
      (∀ n : ℕ,
        dist (μ n) (stdGaussianWasserstein d) ^ 2 ≤
          (1 - γ) ^ n * dist (μ 0) (stdGaussianWasserstein d) ^ 2) ∧
      Tendsto (fun n ↦ dist (μ n) (stdGaussianWasserstein d) ^ 2) atTop (𝓝 0) := by
  have hA1 := assumptionA1_quadPotential d
  have hA2 := assumptionA2_quadPotential d
  have hB1 := assumptionB1_negEntropyObj d
  have hB3 := assumptionB3_negEntropyObj d
  have hstar := isMinOn_stdGaussianWasserstein d
  have hγL : γ * 1 < 1 := by simpa only [mul_one] using hγ₁
  set C : ℝ := -(d : ℝ) / 2 * Real.log (2 * Real.pi)
  have hkl_ne_top : ∀ n : ℕ,
      klDiv meas[d, μ (n + 1)] meas[d, stdGaussianWasserstein d] ≠ ∞ := fun n htop ↦ by
    have hcomp_ne_top : compositeObj (quadPotential d) (negEntropyObj d) (μ (n + 1)) ≠ ⊤ :=
      (compositeObj_ne_top_iff hA1 (μ (n + 1))).2
        (apply_ne_top_mu_succ_of_isFBSequence hB1 hγ₀ hFB n)
    rw [compositeObj_quadPotential_negEntropyObj_eq_klDiv_sub, htop, EReal.coe_ennreal_top,
      EReal.top_add_coe] at hcomp_ne_top
    exact hcomp_ne_top rfl
  have hkl_mono : ∀ n : ℕ,
      klDiv meas[d, μ (n + 1)] meas[d, stdGaussianWasserstein d] ≤
        klDiv meas[d, μ n] meas[d, stdGaussianWasserstein d] := fun n ↦ by
    by_cases htop : klDiv meas[d, μ n] meas[d, stdGaussianWasserstein d] = ∞
    · rw [htop]
      exact le_top
    · have hdesc := compositeObj_mu_succ_le hA1 hB1 hB3 hγ₀ hγL hμ₀ hFB n
      have hsucc := hkl_ne_top n
      rw [compositeObj_quadPotential_negEntropyObj_eq_klDiv_sub,
        compositeObj_quadPotential_negEntropyObj_eq_klDiv_sub,
        ← EReal.coe_ennreal_toReal hsucc, ← EReal.coe_ennreal_toReal htop,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hdesc
      exact (ENNReal.toReal_le_toReal hsucc htop).1 (by linarith)
  have hkl_rate : ∀ {n : ℕ}, 0 < n →
      (klDiv meas[d, μ n] meas[d, stdGaussianWasserstein d]).toReal ≤
        dist (μ 0) (stdGaussianWasserstein d) ^ 2 / (2 * γ * (n : ℝ)) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hrate := cor_cvx hA1 hA2 hB1 hB3 hγ₀ hγL hμ₀ hFB hstar hn
    have hfin := hkl_ne_top k
    have htoReal_succ :
        (compositeObj (quadPotential d) (negEntropyObj d) (μ (k + 1))).toReal =
          (klDiv meas[d, μ (k + 1)] meas[d, stdGaussianWasserstein d]).toReal + C := by
      rw [compositeObj_quadPotential_negEntropyObj_eq_klDiv_sub,
        ← EReal.coe_ennreal_toReal hfin, ← EReal.coe_add, EReal.toReal_coe]
    have htoReal_star :
        (compositeObj (quadPotential d) (negEntropyObj d) (stdGaussianWasserstein d)).toReal =
          C := by
      rw [compositeObj_quadPotential_negEntropyObj_stdGaussian, EReal.toReal_coe]
    rw [htoReal_succ, htoReal_star, add_sub_cancel_right] at hrate
    exact hrate
  have hscvx := cor_scvx hA1 hA2 hB1 hB3 hγ₀ hγL hμ₀ hFB hstar one_pos
  exact ⟨hkl_mono, hkl_ne_top, hkl_rate,
    fun n ↦ by simpa only [mul_one] using hscvx.1 n, hscvx.2.2⟩

/-- Specialization of the Forward-Backward Euler scheme for `quadPotential d` and `negEntropyObj d`
to any isotropic Gaussian initialization `μ₀ = 𝒩(m₀, σ₀² I_d)` (`σ₀ > 0`) in arbitrary dimension
`d` with step size `γ ∈ (0, 1)`: there exists a unique Forward-Backward Euler iterate trajectory
`μ : ℕ → P₂(ℝᵈ)` starting at `𝒩(m₀, σ₀² I_d)`, and `μ` enjoys monotonic Kullback–Leibler descent,
finiteness of `KL(μ_{n+1} | 𝒩(0, I_d))`, `O(1 / n)` sublinear KL convergence, and `(1 - γ)^n`
linear quadratic Wasserstein convergence to `𝒩(0, I_d)`. -/
theorem gaussian_sampling_fb_convergence (d : ℕ) (m₀ : E[d]) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃! μ : ℕ → P2[d],
      μ 0 = gaussianWasserstein m₀ hσ₀ ∧
      (∃ ν : ℕ → P2[d], IsFBSequence (quadPotential d) (negEntropyObj d) γ μ ν) ∧
      (∀ n : ℕ, klDiv meas[d, μ (n + 1)] meas[d, stdGaussianWasserstein d] ≤
          klDiv meas[d, μ n] meas[d, stdGaussianWasserstein d]) ∧
      (∀ n : ℕ, klDiv meas[d, μ (n + 1)] meas[d, stdGaussianWasserstein d] ≠ ∞) ∧
      (∀ {n : ℕ}, 0 < n →
        (klDiv meas[d, μ n] meas[d, stdGaussianWasserstein d]).toReal ≤
          dist (μ 0) (stdGaussianWasserstein d) ^ 2 / (2 * γ * (n : ℝ))) ∧
      (∀ n : ℕ,
        dist (μ n) (stdGaussianWasserstein d) ^ 2 ≤
          (1 - γ) ^ n * dist (μ 0) (stdGaussianWasserstein d) ^ 2) ∧
      Tendsto (fun n ↦ dist (μ n) (stdGaussianWasserstein d) ^ 2) atTop (𝓝 0) := by
  have hreg : IsRegularWasserstein (gaussianWasserstein m₀ hσ₀) :=
    isRegularWasserstein_gaussianWasserstein m₀ hσ₀
  obtain ⟨μ, ⟨hμ0, ν, hFB⟩, huniq⟩ :=
    existsUnique_isFBSequence_quadPotential_negEntropyObj hγ₀ hγ₁ hreg
  have hconv := sampling_fb_convergence hγ₀ hγ₁ (hμ0.symm ▸ hreg) hFB
  refine ⟨μ, ⟨hμ0, ⟨ν, hFB⟩, hconv⟩, ?_⟩
  rintro μ' ⟨hμ'0, hν', -⟩
  exact huniq μ' ⟨hμ'0, hν'⟩

end Papers.arxiv_2002_03035
