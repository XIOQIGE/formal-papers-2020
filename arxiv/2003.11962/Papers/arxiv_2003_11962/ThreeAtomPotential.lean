module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovannni Samaey, 'A
   micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals II: indirect reconstruction', arXiv:2003.11962 (v1),
   https://arxiv.org/abs/2003.11962v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Papers.arxiv_2003_11962.ReactionCoordinates

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Three-Atom Bimodal Potential and Polar Factorization

This module formalizes under standard Lean axioms the three-atom molecular benchmark potential
and its polar-coordinate Gibbs measure factorization from `arXiv:2003.11962v1`:

1. **Three-atom configuration and bimodal potential**:
   `threeAtomPotential`, exact bimodal zero-energy equilibria on `EuclideanSpace ℝ (Fin 3)`,
   Lebesgue integrability of `boltzmannWeight β (threeAtomPotential ε k δθ)`, positivity of
   `partitionFunction`, and `IsProbabilityMeasure` for `gibbsMeasure`.
2. **Polar-coordinate factorization and $\varepsilon$-independent angular marginal**:
   exact factorization of `partitionFunction β (threeAtomPotential ε k δθ)` via
   `integral_comp_polarCoord_symm` and exact pushforward law of `threeAtomTheta` under
   `gibbsMeasure` showing invariance across all `ε > 0`.

## Main declarations

* `Papers.arxiv_2003_11962.threeAtomXA`, `Papers.arxiv_2003_11962.threeAtomXC`,
  `Papers.arxiv_2003_11962.threeAtomYC`, `Papers.arxiv_2003_11962.threeAtomRC`,
  `Papers.arxiv_2003_11962.threeAtomTheta`,
  `Papers.arxiv_2003_11962.threeAtomAngularPotential`,
  `Papers.arxiv_2003_11962.threeAtomPotential`,
  `Papers.arxiv_2003_11962.threeAtomPaperK`,
  `Papers.arxiv_2003_11962.threeAtomPaperDeltaTheta`,
  `Papers.arxiv_2003_11962.threeAtomPaperPotential`.
* `Papers.arxiv_2003_11962.threeAtomPotential_nonneg`,
  `Papers.arxiv_2003_11962.threeAtomPotential_eq_zero_iff`,
  `Papers.arxiv_2003_11962.threeAtomPotential_bimodal_distinct`,
  `Papers.arxiv_2003_11962.measurable_threeAtomTheta`,
  `Papers.arxiv_2003_11962.measurable_threeAtomPotential`,
  `Papers.arxiv_2003_11962.integrable_boltzmannWeight_threeAtomPotential`,
  `Papers.arxiv_2003_11962.partitionFunction_threeAtomPotential_pos`,
  `Papers.arxiv_2003_11962.isProbabilityMeasure_gibbsMeasure_threeAtomPotential`.
* `Papers.arxiv_2003_11962.partitionFunction_threeAtomPotential_eq`,
  `Papers.arxiv_2003_11962.map_threeAtomTheta_gibbsMeasure`,
  `Papers.arxiv_2003_11962.map_threeAtomTheta_gibbsMeasure_eps_invariant`.

## Source correspondence

* `main2.tex`:
  * , `\eqref{eq:trheeatompotential}`: `threeAtomXA`, `threeAtomXC`,
    `threeAtomYC`, `threeAtomRC`, `threeAtomTheta`, `threeAtomAngularPotential`,
    `threeAtomPotential`, `threeAtomPaperK`, `threeAtomPaperDeltaTheta`,
    `threeAtomPaperPotential`, `threeAtomPotential_nonneg`,
    `threeAtomPotential_eq_zero_iff`, `threeAtomPotential_bimodal_distinct`,
    `integrable_boltzmannWeight_threeAtomPotential`, `partitionFunction_threeAtomPotential_pos`,
    `isProbabilityMeasure_gibbsMeasure_threeAtomPotential`.
  * : `partitionFunction_threeAtomPotential_eq`,
    `map_threeAtomTheta_gibbsMeasure`, `map_threeAtomTheta_gibbsMeasure_eps_invariant`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2003_11962

/-! ### Part 1: Three-Atom Configuration, Bimodal Potential, and Gibbs Measure -/

section ThreeAtomPotential

/-- First coordinate $x_a$ of the three-atom configuration $(x_a, x_c, y_c) \in \mathbb{R}^3$. -/
def threeAtomXA (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0

/-- Second coordinate $x_c$ of the three-atom configuration $(x_a, x_c, y_c) \in \mathbb{R}^3$. -/
def threeAtomXC (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 1

/-- Third coordinate $y_c$ of the three-atom configuration $(x_a, x_c, y_c) \in \mathbb{R}^3$. -/
def threeAtomYC (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 2

/-- Planar bond length $r_c(x) = \sqrt{x_c^2 + y_c^2}$ between atoms $B$ and $C$. -/
noncomputable def threeAtomRC (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √((x 1) ^ 2 + (x 2) ^ 2)

/-- Reaction-coordinate bond angle $\theta(x) = \mathrm{arg}(x_c + i\,y_c) \in (-\pi, \pi]$. -/
noncomputable def threeAtomTheta (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I)

/-- Bimodal angular potential $\frac{k}{2}((\theta - \pi/2)^2 - \delta\theta^2)^2$. -/
noncomputable def threeAtomAngularPotential (k δθ θ : ℝ) : ℝ :=
  (k / 2) * (((θ - Real.pi / 2) ^ 2 - δθ ^ 2) ^ 2)

/-- Three-atom molecular potential energy $V_{\varepsilon, k, \delta\theta}(x_a, x_c, y_c)$. -/
noncomputable def threeAtomPotential (ε k δθ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (2 * ε)) * (threeAtomXA x - 1) ^ 2 + (1 / (2 * ε)) * (threeAtomRC x - 1) ^ 2 +
    threeAtomAngularPotential k δθ (threeAtomTheta x)

/-- Benchmark angular stiffness parameter $k = 208$ of the three-atom potential. -/
def threeAtomPaperK : ℝ := 208

/-- Benchmark angular half-separation parameter $\delta\theta = 0.3838$. -/
noncomputable def threeAtomPaperDeltaTheta : ℝ := 3838 / 10000

/-- Paper-parameterized three-atom potential $V_{\varepsilon}(x_a, x_c, y_c)$. -/
noncomputable def threeAtomPaperPotential (ε : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  threeAtomPotential ε threeAtomPaperK threeAtomPaperDeltaTheta

/-- Definitional unfolding of `threeAtomXA`. -/
theorem threeAtomXA_def : threeAtomXA = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := rfl

/-- Pointwise evaluation of `threeAtomXA`. -/
@[simp, grind =] theorem threeAtomXA_apply (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomXA x = x 0 := rfl

/-- Definitional unfolding of `threeAtomXC`. -/
theorem threeAtomXC_def : threeAtomXC = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 := rfl

/-- Pointwise evaluation of `threeAtomXC`. -/
@[simp, grind =] theorem threeAtomXC_apply (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomXC x = x 1 := rfl

/-- Definitional unfolding of `threeAtomYC`. -/
theorem threeAtomYC_def : threeAtomYC = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 := rfl

/-- Pointwise evaluation of `threeAtomYC`. -/
@[simp, grind =] theorem threeAtomYC_apply (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomYC x = x 2 := rfl

/-- Definitional unfolding of `threeAtomRC`. -/
theorem threeAtomRC_def :
    threeAtomRC = fun x : EuclideanSpace ℝ (Fin 3) ↦ √((x 1) ^ 2 + (x 2) ^ 2) := rfl

/-- Pointwise evaluation of `threeAtomRC`. -/
@[simp, grind =] theorem threeAtomRC_apply (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomRC x = √((x 1) ^ 2 + (x 2) ^ 2) := rfl

/-- Definitional unfolding of `threeAtomTheta`. -/
theorem threeAtomTheta_def :
    threeAtomTheta = fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.arg ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I) := rfl

/-- Pointwise evaluation of `threeAtomTheta`. -/
@[simp, grind =] theorem threeAtomTheta_apply (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomTheta x = Complex.arg ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I) := rfl

/-- Definitional unfolding of `threeAtomAngularPotential`. -/
theorem threeAtomAngularPotential_def (k δθ θ : ℝ) :
    threeAtomAngularPotential k δθ θ = (k / 2) * (((θ - Real.pi / 2) ^ 2 - δθ ^ 2) ^ 2) := rfl

/-- Pointwise evaluation of `threeAtomAngularPotential`. -/
@[simp, grind =] theorem threeAtomAngularPotential_apply (k δθ θ : ℝ) :
    threeAtomAngularPotential k δθ θ = (k / 2) * (((θ - Real.pi / 2) ^ 2 - δθ ^ 2) ^ 2) := rfl

/-- Definitional unfolding of `threeAtomPotential`. -/
theorem threeAtomPotential_def (ε k δθ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomPotential ε k δθ x =
      (1 / (2 * ε)) * (threeAtomXA x - 1) ^ 2 + (1 / (2 * ε)) * (threeAtomRC x - 1) ^ 2 +
        threeAtomAngularPotential k δθ (threeAtomTheta x) := rfl

/-- Pointwise evaluation of `threeAtomPotential`. -/
@[simp, grind =] theorem threeAtomPotential_apply (ε k δθ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomPotential ε k δθ x =
      (1 / (2 * ε)) * (threeAtomXA x - 1) ^ 2 + (1 / (2 * ε)) * (threeAtomRC x - 1) ^ 2 +
        threeAtomAngularPotential k δθ (threeAtomTheta x) := rfl

/-- Nonnegativity of `threeAtomAngularPotential` when $k \ge 0$. -/
theorem threeAtomAngularPotential_nonneg {k : ℝ} (hk : 0 ≤ k) (δθ θ : ℝ) :
    0 ≤ threeAtomAngularPotential k δθ θ :=
  mul_nonneg (div_nonneg hk zero_le_two) (sq_nonneg _)

/-- Nonnegativity of `threeAtomPotential` for $\varepsilon > 0$ and $k \ge 0$. -/
theorem threeAtomPotential_nonneg {ε k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (δθ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ threeAtomPotential ε k δθ x := by
  have h1 : 0 ≤ (1 / (2 * ε)) * (threeAtomXA x - 1) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / (2 * ε)) * (threeAtomRC x - 1) ^ 2 := by positivity
  have h3 : 0 ≤ threeAtomAngularPotential k δθ (threeAtomTheta x) :=
    threeAtomAngularPotential_nonneg hk δθ (threeAtomTheta x)
  rw [threeAtomPotential_apply]
  linarith

private lemma threeAtom_polar_unit_eq {x : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (hr : threeAtomRC x = 1) (hθ : threeAtomTheta x = θ) :
    x 1 = Real.cos θ ∧ x 2 = Real.sin θ := by
  set z : ℂ := (x 1 : ℂ) + (x 2 : ℂ) * Complex.I
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I]
    exact hr
  have hz_cos := Complex.norm_mul_cos_arg z
  have hz_sin := Complex.norm_mul_sin_arg z
  rw [hz_norm, one_mul] at hz_cos hz_sin
  have hre : z.re = x 1 := by simp [z]
  have him : z.im = x 2 := by simp [z]
  have harg : Complex.arg z = θ := hθ
  rw [hre, harg] at hz_cos
  rw [him, harg] at hz_sin
  exact ⟨hz_cos.symm, hz_sin.symm⟩

/-- Exact characterization of the two bimodal zero-energy configurations of `threeAtomPotential`
when $\varepsilon > 0$, $k > 0$, and $0 < \delta\theta < \pi / 2$. -/
theorem threeAtomPotential_eq_zero_iff {ε k δθ : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (hδ0 : 0 < δθ) (hδpi : δθ < Real.pi / 2) (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomPotential ε k δθ x = 0 ↔
      x 0 = 1 ∧
        ((x 1 = Real.cos (Real.pi / 2 - δθ) ∧ x 2 = Real.sin (Real.pi / 2 - δθ)) ∨
          (x 1 = Real.cos (Real.pi / 2 + δθ) ∧ x 2 = Real.sin (Real.pi / 2 + δθ))) := by
  constructor
  · intro hx
    have h1 : 0 ≤ (1 / (2 * ε)) * (threeAtomXA x - 1) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / (2 * ε)) * (threeAtomRC x - 1) ^ 2 := by positivity
    have h3 : 0 ≤ threeAtomAngularPotential k δθ (threeAtomTheta x) :=
      threeAtomAngularPotential_nonneg hk.le δθ (threeAtomTheta x)
    rw [threeAtomPotential_apply] at hx
    have hxa0 : (1 / (2 * ε)) * (threeAtomXA x - 1) ^ 2 = 0 := by linarith
    have hrc0 : (1 / (2 * ε)) * (threeAtomRC x - 1) ^ 2 = 0 := by linarith
    have hang0 : threeAtomAngularPotential k δθ (threeAtomTheta x) = 0 := by linarith
    have hcoeff : (1 / (2 * ε)) ≠ 0 := by positivity
    have hxa : x 0 = 1 := by
      have hsq : (threeAtomXA x - 1) ^ 2 = 0 := (mul_eq_zero.mp hxa0).resolve_left hcoeff
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hrc : threeAtomRC x = 1 := by
      have hsq : (threeAtomRC x - 1) ^ 2 = 0 := (mul_eq_zero.mp hrc0).resolve_left hcoeff
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hk2 : k / 2 ≠ 0 := by positivity
    have hsqθ : ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) ^ 2 = 0 :=
      (mul_eq_zero.mp hang0).resolve_left hk2
    have hdiff : (threeAtomTheta x - Real.pi / 2) ^ 2 = δθ ^ 2 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsqθ)
    rw [sq_eq_sq_iff_eq_or_eq_neg] at hdiff
    refine ⟨hxa, ?_⟩
    rcases hdiff with hpos | hneg
    · right
      have hθ : threeAtomTheta x = Real.pi / 2 + δθ := by linarith
      exact threeAtom_polar_unit_eq hrc hθ
    · left
      have hθ : threeAtomTheta x = Real.pi / 2 - δθ := by linarith
      exact threeAtom_polar_unit_eq hrc hθ
  · rintro ⟨hx0, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩
    · have hrc : threeAtomRC x = 1 := by
        rw [threeAtomRC_apply, hx1, hx2, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      have hθ : threeAtomTheta x = Real.pi / 2 - δθ := by
        rw [threeAtomTheta_apply, hx1, hx2]
        have hmem : Real.pi / 2 - δθ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
        simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
          Complex.arg_mul_cos_add_sin_mul_I zero_lt_one hmem
      rw [threeAtomPotential_apply, threeAtomXA_apply, hx0, hrc, hθ,
        threeAtomAngularPotential_apply]
      ring
    · have hrc : threeAtomRC x = 1 := by
        rw [threeAtomRC_apply, hx1, hx2, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      have hθ : threeAtomTheta x = Real.pi / 2 + δθ := by
        rw [threeAtomTheta_apply, hx1, hx2]
        have hmem : Real.pi / 2 + δθ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
        simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
          Complex.arg_mul_cos_add_sin_mul_I zero_lt_one hmem
      rw [threeAtomPotential_apply, threeAtomXA_apply, hx0, hrc, hθ,
        threeAtomAngularPotential_apply]
      ring

/-- Distinctness of the two equilibrium configurations of `threeAtomPotential` for
$0 < \delta\theta < \pi / 2$. -/
theorem threeAtomPotential_bimodal_distinct {δθ : ℝ} (hδ0 : 0 < δθ) (hδpi : δθ < Real.pi / 2) :
    !₂[(1 : ℝ), Real.cos (Real.pi / 2 - δθ), Real.sin (Real.pi / 2 - δθ)] ≠
      !₂[(1 : ℝ), Real.cos (Real.pi / 2 + δθ), Real.sin (Real.pi / 2 + δθ)] := by
  intro heq
  have h1 : Real.cos (Real.pi / 2 - δθ) = Real.cos (Real.pi / 2 + δθ) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
    simpa using this
  rw [Real.cos_pi_div_two_sub, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_mul, one_mul, zero_sub] at h1
  have hsin : Real.sin δθ = 0 := by linarith
  have hsin_pos : 0 < Real.sin δθ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  linarith

/-- Borel measurability of `threeAtomTheta`. -/
theorem measurable_threeAtomTheta : Measurable threeAtomTheta := by
  have h0 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I)) := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 1 : ℝ)) :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous
    have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 2 : ℝ)) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous
    exact (Complex.continuous_ofReal.comp h1).measurable.add
      ((Complex.continuous_ofReal.comp h2).measurable.mul measurable_const)
  exact Complex.measurable_arg.comp h0

/-- Borel measurability of `threeAtomPotential ε k δθ`. -/
theorem measurable_threeAtomPotential (ε k δθ : ℝ) :
    Measurable (threeAtomPotential ε k δθ) := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hxa : Measurable threeAtomXA := h0.measurable
  have hrc : Measurable threeAtomRC := (((h1.pow 2).add (h2.pow 2)).sqrt).measurable
  have hang : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      threeAtomAngularPotential k δθ (threeAtomTheta x)) := by
    refine measurable_const.mul (Measurable.pow_const ?_ 2)
    exact ((measurable_threeAtomTheta.sub measurable_const).pow_const 2).sub measurable_const
  exact ((measurable_const.mul ((hxa.sub measurable_const).pow_const 2)).add
    (measurable_const.mul ((hrc.sub measurable_const).pow_const 2))).add hang

/-- Measurable equivalence splitting $\mathbb{R}^3$ into $(x_a, (x_c, y_c))$. -/
noncomputable def threeAtomCoordEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ))))

/-- Coordinate evaluation of `threeAtomCoordEquiv.symm`. -/
lemma threeAtomCoordEquiv_symm_apply (p : ℝ × (ℝ × ℝ)) :
    threeAtomCoordEquiv.symm p = !₂[p.1, p.2.1, p.2.2] := by
  ext i
  fin_cases i <;> rfl

/-- Volume preservation for `threeAtomCoordEquiv`. -/
lemma measurePreserving_threeAtomCoordEquiv :
    MeasurePreserving threeAtomCoordEquiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
      volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ))
  exact h3.comp (h2.comp h1)

private lemma threeAtom_radial_bound (r : ℝ) : r ^ 2 / 2 - 1 ≤ (r - 1) ^ 2 := by
  have h : (r - 1) ^ 2 - (r ^ 2 / 2 - 1) = (r - 2) ^ 2 / 2 := by ring
  linarith [div_nonneg (sq_nonneg (r - 2)) zero_le_two]

/-- Lebesgue integrability of the shifted Gaussian $\exp(-a (x - c)^2)$. -/
lemma integrable_exp_neg_mul_sub_sq {a c : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * (x - c) ^ 2)) volume := by
  have h := integrable_exp_neg_mul_sq ha
  simpa [sub_eq_add_neg] using h.comp_sub_right c

private lemma boltzmannWeight_threeAtom_le_coords {β ε k : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hk : 0 ≤ k) (δθ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖boltzmannWeight β (threeAtomPotential ε k δθ) x‖ ≤
      ‖Real.exp (β / (2 * ε)) *
        (Real.exp (-(β / (2 * ε)) * (x 0 - 1) ^ 2) *
          (Real.exp (-(β / (4 * ε)) * (x 1) ^ 2) *
            Real.exp (-(β / (4 * ε)) * (x 2) ^ 2)))‖ := by
  have hrc_sq : (threeAtomRC x) ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [threeAtomRC_apply, Real.sq_sqrt (by positivity)]
  have hrad : (x 1) ^ 2 / 2 + (x 2) ^ 2 / 2 - 1 ≤ (threeAtomRC x - 1) ^ 2 := by
    have htmp := threeAtom_radial_bound (threeAtomRC x)
    rw [hrc_sq] at htmp
    linarith
  have hang_nonneg : 0 ≤ threeAtomAngularPotential k δθ (threeAtomTheta x) :=
    threeAtomAngularPotential_nonneg hk δθ _
  have hcoeff : 0 ≤ 1 / (2 * ε) := by positivity
  have hrad_mul : (1 / (2 * ε)) * ((x 1) ^ 2 / 2 + (x 2) ^ 2 / 2 - 1) ≤
      (1 / (2 * ε)) * (threeAtomRC x - 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hrad hcoeff
  have hsum_le : (1 / (2 * ε)) * (x 0 - 1) ^ 2 +
      (1 / (2 * ε)) * ((x 1) ^ 2 / 2 + (x 2) ^ 2 / 2 - 1) ≤
      threeAtomPotential ε k δθ x := by
    rw [threeAtomPotential_apply, threeAtomXA_apply]
    linarith [hrad_mul, hang_nonneg]
  have hexp_le : -β * threeAtomPotential ε k δθ x ≤
      β / (2 * ε) + (-(β / (2 * ε)) * (x 0 - 1) ^ 2 +
        (-(β / (4 * ε)) * (x 1) ^ 2 + -(β / (4 * ε)) * (x 2) ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le hβ.le
    have hring : -β * ((1 / (2 * ε)) * (x 0 - 1) ^ 2 +
        (1 / (2 * ε)) * ((x 1) ^ 2 / 2 + (x 2) ^ 2 / 2 - 1)) =
        β / (2 * ε) + (-(β / (2 * ε)) * (x 0 - 1) ^ 2 +
          (-(β / (4 * ε)) * (x 1) ^ 2 + -(β / (4 * ε)) * (x 2) ^ 2)) := by ring
    linarith
  have hb_nonneg : 0 ≤ Real.exp (β / (2 * ε)) *
      (Real.exp (-(β / (2 * ε)) * (x 0 - 1) ^ 2) *
        (Real.exp (-(β / (4 * ε)) * (x 1) ^ 2) * Real.exp (-(β / (4 * ε)) * (x 2) ^ 2))) := by
    positivity
  rw [Real.norm_of_nonneg (boltzmannWeight_nonneg _ _ _), Real.norm_of_nonneg hb_nonneg,
    boltzmannWeight_apply]
  calc Real.exp (-β * threeAtomPotential ε k δθ x)
      ≤ Real.exp (β / (2 * ε) + (-(β / (2 * ε)) * (x 0 - 1) ^ 2 +
          (-(β / (4 * ε)) * (x 1) ^ 2 + -(β / (4 * ε)) * (x 2) ^ 2))) :=
        Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (β / (2 * ε)) * (Real.exp (-(β / (2 * ε)) * (x 0 - 1) ^ 2) *
          (Real.exp (-(β / (4 * ε)) * (x 1) ^ 2) * Real.exp (-(β / (4 * ε)) * (x 2) ^ 2))) := by
        simp only [Real.exp_add]

private lemma boltzmannWeight_threeAtom_coord_le {β ε k : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hk : 0 ≤ k) (δθ : ℝ) (p : ℝ × (ℝ × ℝ)) :
    ‖boltzmannWeight β (threeAtomPotential ε k δθ) (threeAtomCoordEquiv.symm p)‖ ≤
      ‖Real.exp (β / (2 * ε)) *
        (Real.exp (-(β / (2 * ε)) * (p.1 - 1) ^ 2) *
          (Real.exp (-(β / (4 * ε)) * p.2.1 ^ 2) * Real.exp (-(β / (4 * ε)) * p.2.2 ^ 2)))‖ := by
  have h := boltzmannWeight_threeAtom_le_coords hβ hε hk δθ (threeAtomCoordEquiv.symm p)
  have h0 : threeAtomCoordEquiv.symm p 0 = p.1 := by rw [threeAtomCoordEquiv_symm_apply]; rfl
  have h1 : threeAtomCoordEquiv.symm p 1 = p.2.1 := by rw [threeAtomCoordEquiv_symm_apply]; rfl
  have h2 : threeAtomCoordEquiv.symm p 2 = p.2.2 := by rw [threeAtomCoordEquiv_symm_apply]; rfl
  rwa [h0, h1, h2] at h

private lemma integrable_threeAtom_prod_bound {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    Integrable (fun p : ℝ × (ℝ × ℝ) ↦ Real.exp (β / (2 * ε)) *
      (Real.exp (-(β / (2 * ε)) * (p.1 - 1) ^ 2) *
        (Real.exp (-(β / (4 * ε)) * p.2.1 ^ 2) * Real.exp (-(β / (4 * ε)) * p.2.2 ^ 2))))
      (volume.prod (volume.prod volume)) := by
  have ha1 : 0 < β / (2 * ε) := by positivity
  have ha2 : 0 < β / (4 * ε) := by positivity
  have hInt1 : Integrable (fun xa : ℝ ↦ Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) volume :=
    integrable_exp_neg_mul_sub_sq (c := 1) ha1
  have hInt2 : Integrable (fun xc : ℝ ↦ Real.exp (-(β / (4 * ε)) * xc ^ 2)) volume :=
    integrable_exp_neg_mul_sq ha2
  have hInt23 : Integrable (fun q : ℝ × ℝ ↦
      Real.exp (-(β / (4 * ε)) * q.1 ^ 2) * Real.exp (-(β / (4 * ε)) * q.2 ^ 2))
      (volume.prod volume) := hInt2.mul_prod hInt2
  have hprod : Integrable (fun p : ℝ × (ℝ × ℝ) ↦
      Real.exp (-(β / (2 * ε)) * (p.1 - 1) ^ 2) *
        (Real.exp (-(β / (4 * ε)) * p.2.1 ^ 2) * Real.exp (-(β / (4 * ε)) * p.2.2 ^ 2)))
      (volume.prod (volume.prod volume)) := hInt1.mul_prod hInt23
  exact hprod.const_mul (Real.exp (β / (2 * ε)))

/-- Lebesgue integrability of `boltzmannWeight β (threeAtomPotential ε k δθ)` on $\mathbb{R}^3$
for every $\beta > 0$, $\varepsilon > 0$, and $k \ge 0$. -/
theorem integrable_boltzmannWeight_threeAtomPotential {β ε k : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hk : 0 ≤ k) (δθ : ℝ) :
    Integrable (boltzmannWeight β (threeAtomPotential ε k δθ)) volume := by
  have hmp := measurePreserving_threeAtomCoordEquiv
  rw [← hmp.symm.integrable_comp_emb threeAtomCoordEquiv.symm.measurableEmbedding]
  have hInt_bound := integrable_threeAtom_prod_bound hβ hε
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at hInt_bound
  refine hInt_bound.mono ?_ (ae_of_all _ (boltzmannWeight_threeAtom_coord_le hβ hε hk δθ))
  exact ((measurable_boltzmannWeight β (measurable_threeAtomPotential ε k δθ)).comp
    threeAtomCoordEquiv.symm.measurable).aestronglyMeasurable

/-- Strict positivity of the three-atom partition function for $\beta > 0$, $\varepsilon > 0$,
and $k \ge 0$. -/
theorem partitionFunction_threeAtomPotential_pos {β ε k : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hk : 0 ≤ k) (δθ : ℝ) : 0 < partitionFunction β (threeAtomPotential ε k δθ) :=
  partitionFunction_pos (integrable_boltzmannWeight_threeAtomPotential hβ hε hk δθ)

/-- The Gibbs measure `gibbsMeasure β (threeAtomPotential ε k δθ)` is a probability measure for
$\beta > 0$, $\varepsilon > 0$, and $k \ge 0$. -/
theorem isProbabilityMeasure_gibbsMeasure_threeAtomPotential {β ε k : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hk : 0 ≤ k) (δθ : ℝ) : IsProbabilityMeasure (gibbsMeasure β (threeAtomPotential ε k δθ)) :=
  isProbabilityMeasure_gibbsMeasure (integrable_boltzmannWeight_threeAtomPotential hβ hε hk δθ)

end ThreeAtomPotential

/-! ### Part 2: Exact Polar Factorization and ε-Independent Angular Marginal -/

section PolarFactorization

/-- Polar evaluation of `boltzmannWeight β (threeAtomPotential ε k δθ)` on
`polarCoord.target`. -/
lemma threeAtom_boltzmannWeight_polar_eq (β ε k δθ xa r θ : ℝ) (hr : 0 < r)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    boltzmannWeight β (threeAtomPotential ε k δθ)
        (threeAtomCoordEquiv.symm (xa, polarCoord.symm (r, θ))) =
      Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2) *
        (Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2) *
          Real.exp (-β * threeAtomAngularPotential k δθ θ)) := by
  have hxa : threeAtomXA (threeAtomCoordEquiv.symm (xa, polarCoord.symm (r, θ))) = xa := by
    rw [threeAtomXA_apply, threeAtomCoordEquiv_symm_apply]; rfl
  have hrc : threeAtomRC (threeAtomCoordEquiv.symm (xa, polarCoord.symm (r, θ))) = r := by
    rw [threeAtomRC_apply, threeAtomCoordEquiv_symm_apply]
    have hcos_sin : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    change √((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r
    rw [hcos_sin, Real.sqrt_sq hr.le]
  have hang : threeAtomTheta (threeAtomCoordEquiv.symm (xa, polarCoord.symm (r, θ))) = θ := by
    rw [threeAtomTheta_apply, threeAtomCoordEquiv_symm_apply]
    change Complex.arg (((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I) = θ
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, mul_add, mul_assoc] using
      Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩
  rw [boltzmannWeight_apply, threeAtomPotential_apply, hxa, hrc, hang,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma integrableOn_r_mul_exp_neg_mul_sub_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-a * (r - 1) ^ 2)) (Ioi 0) volume := by
  have h1 : Integrable (fun r : ℝ ↦ (r - 1) * Real.exp (-a * (r - 1) ^ 2)) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 1)
    have h1' : Integrable (fun u : ℝ ↦ u * Real.exp (-a * u ^ 2)) volume := by
      simpa using h
    simpa [sub_eq_add_neg] using h1'.comp_sub_right 1
  have h2 : Integrable (fun r : ℝ ↦ Real.exp (-a * (r - 1) ^ 2)) volume :=
    integrable_exp_neg_mul_sub_sq ha
  have hsum : Integrable (fun r : ℝ ↦ r * Real.exp (-a * (r - 1) ^ 2)) volume := by
    refine (h1.add h2).congr (ae_of_all _ fun r ↦ ?_)
    dsimp only [Pi.add_apply]
    ring_nf
  exact hsum.integrableOn

/-- Exact polar-coordinate factorization of the three-atom partition function
$Z_{V_\varepsilon}$ for $\beta > 0$, $\varepsilon > 0$, and $k \ge 0$. -/
theorem partitionFunction_threeAtomPotential_eq {β ε k : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hk : 0 ≤ k) (δθ : ℝ) :
    partitionFunction β (threeAtomPotential ε k δθ) =
      (∫ xa : ℝ, Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
        (∫ r in Ioi (0 : ℝ), r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) *
        (∫ θ in Ioo (-Real.pi) Real.pi, Real.exp (-β * threeAtomAngularPotential k δθ θ)) := by
  have hInt := integrable_boltzmannWeight_threeAtomPotential hβ hε hk δθ
  have hmp := measurePreserving_threeAtomCoordEquiv
  have hInt_comp : Integrable (fun p : ℝ × (ℝ × ℝ) ↦
      boltzmannWeight β (threeAtomPotential ε k δθ) (threeAtomCoordEquiv.symm p)) volume :=
    (hmp.symm.integrable_comp_emb threeAtomCoordEquiv.symm.measurableEmbedding).mpr hInt
  rw [partitionFunction_def, ← hmp.symm.integral_comp threeAtomCoordEquiv.symm.measurableEmbedding,
    Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner (xa : ℝ) :
      ∫ q : ℝ × ℝ, boltzmannWeight β (threeAtomPotential ε k δθ)
          (threeAtomCoordEquiv.symm (xa, q)) =
        Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2) *
          ((∫ r in Ioi (0 : ℝ), r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) *
            (∫ θ in Ioo (-Real.pi) Real.pi,
              Real.exp (-β * threeAtomAngularPotential k δθ θ))) := by
    rw [← integral_comp_polarCoord_symm]
    have hcongr : EqOn (fun p : ℝ × ℝ ↦ p.1 •
          boltzmannWeight β (threeAtomPotential ε k δθ)
            (threeAtomCoordEquiv.symm (xa, polarCoord.symm p)))
        (fun p : ℝ × ℝ ↦ Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2) *
          ((p.1 * Real.exp (-(β / (2 * ε)) * (p.1 - 1) ^ 2)) *
            Real.exp (-β * threeAtomAngularPotential k δθ p.2)))
        polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      dsimp only [smul_eq_mul]
      rw [threeAtom_boltzmannWeight_polar_eq β ε k δθ xa r θ hr hθ]
      ring
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
      integral_const_mul, polarCoord_target, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun r ↦ r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))
        (fun θ ↦ Real.exp (-β * threeAtomAngularPotential k δθ θ)) (Ioi 0) (Ioo (-Real.pi) Real.pi)]
  simp_rw [hinner]
  rw [integral_mul_const]
  ring

private lemma threeAtom_lintegral_polar_factor (β ε k δθ : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ) x) * g (threeAtomTheta x) =
      (∫⁻ xa : ℝ, ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2))) *
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ)) * g θ := by
  have hmp := measurePreserving_threeAtomCoordEquiv
  rw [← hmp.symm.lintegral_comp_emb threeAtomCoordEquiv.symm.measurableEmbedding]
  have hm_top : Measurable (fun p : ℝ × (ℝ × ℝ) ↦
      ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ)
          (threeAtomCoordEquiv.symm p)) *
        g (threeAtomTheta (threeAtomCoordEquiv.symm p))) :=
    ((measurable_boltzmannWeight β (measurable_threeAtomPotential ε k δθ)).comp
        threeAtomCoordEquiv.symm.measurable).ennreal_ofReal.mul
      (hg.comp (measurable_threeAtomTheta.comp threeAtomCoordEquiv.symm.measurable))
  have hm_top' : AEMeasurable (fun p : ℝ × (ℝ × ℝ) ↦
      ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ)
          (threeAtomCoordEquiv.symm p)) *
        g (threeAtomTheta (threeAtomCoordEquiv.symm p))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hm_top.aemeasurable
  rw [Measure.volume_eq_prod, lintegral_prod _ hm_top']
  have hinner (xa : ℝ) :
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ)
            (threeAtomCoordEquiv.symm (xa, q))) *
          g (threeAtomTheta (threeAtomCoordEquiv.symm (xa, q))) =
        ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
          ((∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))) *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ)) * g θ) := by
    rw [← lintegral_comp_polarCoord_symm]
    have hcongr : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
          (ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ)
              (threeAtomCoordEquiv.symm (xa, polarCoord.symm p))) *
            g (threeAtomTheta (threeAtomCoordEquiv.symm (xa, polarCoord.symm p)))))
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
          (ENNReal.ofReal (p.1 * Real.exp (-(β / (2 * ε)) * (p.1 - 1) ^ 2)) *
            (ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ p.2)) * g p.2)))
        polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      dsimp only [smul_eq_mul]
      have hang : threeAtomTheta (threeAtomCoordEquiv.symm (xa, polarCoord.symm (r, θ))) = θ := by
        rw [threeAtomTheta_apply, threeAtomCoordEquiv_symm_apply]
        change Complex.arg (((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I) =
          θ
        simpa [Complex.ofReal_cos, Complex.ofReal_sin, mul_add, mul_assoc] using
          Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩
      rw [threeAtom_boltzmannWeight_polar_eq β ε k δθ xa r θ hr hθ, hang,
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_mul hr.le]
      ring
    let f1 : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))
    let f2 : ℝ → ℝ≥0∞ :=
      fun θ ↦ ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ)) * g θ
    have hm1 : Measurable f1 :=
      (measurable_id.mul (((measurable_id.sub measurable_const).pow_const 2).const_mul
        (-(β / (2 * ε)))).exp).ennreal_ofReal
    have hmθ : Measurable (fun θ : ℝ ↦ threeAtomAngularPotential k δθ θ) :=
      measurable_const.mul
        ((((measurable_id.sub measurable_const).pow_const 2).sub measurable_const).pow_const 2)
    have hm2 : Measurable f2 := ((hmθ.const_mul (-β)).exp).ennreal_ofReal.mul hg
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target]
    have hsplit : ∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) * (f1 p.1 * f2 p.2) =
        ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
          ∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, f1 p.1 * f2 p.2 :=
      lintegral_const_mul _ ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd))
    rw [hsplit]
    have hprod : ∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, f1 p.1 * f2 p.2 =
        (∫⁻ r in Ioi (0 : ℝ), f1 r) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, f2 θ := by
      rw [Measure.volume_eq_prod,
        setLIntegral_prod (fun p : ℝ × ℝ ↦ f1 p.1 * f2 p.2)
          ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable]
      simp_rw [lintegral_const_mul _ hm2]
      exact lintegral_mul_const _ hm1
    exact congrArg (ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) * ·) hprod
  simp_rw [hinner]
  have hm_xa : Measurable (fun xa : ℝ ↦
      ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2))) :=
    (((measurable_id.sub measurable_const).pow_const 2).const_mul
      (-(β / (2 * ε)))).exp.ennreal_ofReal
  change (∫⁻ x : ℝ, (fun xa : ℝ ↦ ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2))) x *
      ((∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ)) * g θ)) = _
  rw [lintegral_mul_const _ hm_xa]
  ring

/-- Exact pushforward law of the reaction coordinate `threeAtomTheta` under the three-atom Gibbs
measure: it equals the normalized Boltzmann weight of `threeAtomAngularPotential k δθ` restricted
to `(-π, π)`. -/
theorem map_threeAtomTheta_gibbsMeasure {β ε k : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hk : 0 ≤ k)
    (δθ : ℝ) :
    (gibbsMeasure β (threeAtomPotential ε k δθ)).map threeAtomTheta =
      ProbabilityTheory.normalizedDensityMeasure (volume.restrict (Ioo (-Real.pi) Real.pi))
        (fun θ ↦ ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ))) := by
  have hInt := integrable_boltzmannWeight_threeAtomPotential hβ hε hk δθ
  have hZpos : 0 < partitionFunction β (threeAtomPotential ε k δθ) :=
    partitionFunction_threeAtomPotential_pos hβ hε hk δθ
  have hZeq := partitionFunction_threeAtomPotential_eq hβ hε hk δθ
  have hInt_xa : Integrable (fun xa : ℝ ↦ Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) volume :=
    integrable_exp_neg_mul_sub_sq (by positivity)
  have hInt_r : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))
      (Ioi 0) volume :=
    integrableOn_r_mul_exp_neg_mul_sub_sq (by positivity)
  have hI_xa_pos : 0 < ∫ xa : ℝ, Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2) := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hInt_xa]
    have hsup : Function.support (fun xa : ℝ ↦ Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) = univ :=
      eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
    rw [hsup]
    exact Measure.measure_univ_pos.mpr (NeZero.ne volume)
  have hI_r_pos : 0 < ∫ r in Ioi (0 : ℝ), r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ mul_nonneg hr.le (Real.exp_pos _).le)
      hInt_r]
    have hsup : Function.support (fun r : ℝ ↦ r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) ∩
        Ioi 0 = Ioi 0 := by
      ext r; simp only [mem_inter_iff, Function.mem_support, ne_eq, mem_Ioi, mul_eq_zero,
        (Real.exp_pos _).ne', or_false, and_iff_right_iff_imp]
      exact fun hr ↦ hr.ne'
    rw [hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hInt_ang : IntegrableOn (fun θ ↦ Real.exp (-β * threeAtomAngularPotential k δθ θ))
      (Ioo (-Real.pi) Real.pi) volume :=
    (Continuous.continuousOn
      (by unfold threeAtomAngularPotential; fun_prop)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hI_ang_pos : 0 < ∫ θ in Ioo (-Real.pi) Real.pi,
      Real.exp (-β * threeAtomAngularPotential k δθ θ) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hInt_ang]
    have hsup : Function.support (fun θ ↦ Real.exp (-β * threeAtomAngularPotential k δθ θ)) ∩
        Ioo (-Real.pi) Real.pi = Ioo (-Real.pi) Real.pi := by
      ext θ; simp [(Real.exp_pos _).ne']
    rw [hsup, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
  ext S hS
  rw [Measure.map_apply measurable_threeAtomTheta hS,
    gibbsMeasure_eq_withDensity_gibbsPDF (measurable_threeAtomPotential ε k δθ) hInt,
    withDensity_apply _ (hS.preimage measurable_threeAtomTheta),
    ProbabilityTheory.normalizedDensityMeasure_apply _ _ hS,
    Measure.restrict_restrict hS]
  have hlhs_congr :
      (∫⁻ x in threeAtomTheta ⁻¹' S,
        ENNReal.ofReal (gibbsPDF β (threeAtomPotential ε k δθ) x)) =
      ENNReal.ofReal (partitionFunction β (threeAtomPotential ε k δθ))⁻¹ *
        ∫⁻ x, ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ) x) *
          (S.indicator (1 : ℝ → ℝ≥0∞)) (threeAtomTheta x) := by
    have hm_prod : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ) x) *
          (S.indicator (1 : ℝ → ℝ≥0∞)) (threeAtomTheta x)) :=
      ((measurable_boltzmannWeight β (measurable_threeAtomPotential ε k δθ)).ennreal_ofReal).mul
        (((measurable_indicator_const_iff 1).mpr hS).comp measurable_threeAtomTheta)
    rw [← lintegral_const_mul _ hm_prod,
      ← lintegral_indicator (hS.preimage measurable_threeAtomTheta)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : threeAtomTheta x ∈ S
    · have hx' : x ∈ threeAtomTheta ⁻¹' S := hx
      rw [indicator_of_mem hx', indicator_of_mem hx, Pi.one_apply, mul_one,
        gibbsPDF_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le)]
    · have hx' : x ∉ threeAtomTheta ⁻¹' S := hx
      rw [indicator_of_notMem hx', indicator_of_notMem hx, mul_zero, mul_zero]
  rw [hlhs_congr]
  have hm_ind : Measurable (S.indicator (1 : ℝ → ℝ≥0∞)) :=
    (measurable_indicator_const_iff 1).mpr hS
  have hfactor := threeAtom_lintegral_polar_factor β ε k δθ (S.indicator (1 : ℝ → ℝ≥0∞)) hm_ind
  change ENNReal.ofReal (partitionFunction β (threeAtomPotential ε k δθ))⁻¹ *
      (∫⁻ x, ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ) x) *
        (S.indicator (1 : ℝ → ℝ≥0∞)) (threeAtomTheta x)) = _
  rw [hfactor]
  have h1 : (∫⁻ xa : ℝ, ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2))) =
      ENNReal.ofReal (∫ xa : ℝ, Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hInt_xa (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  have h2 : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hInt_r
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        mul_nonneg hr.le (Real.exp_pos _).le)).symm
  have h3 : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ))) =
      ENNReal.ofReal (∫ θ in Ioo (-Real.pi) Real.pi,
        Real.exp (-β * threeAtomAngularPotential k δθ θ)) :=
    (ofReal_integral_eq_lintegral_ofReal hInt_ang (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  rw [h1, h2, h3]
  have hcancel : ENNReal.ofReal (partitionFunction β (threeAtomPotential ε k δθ))⁻¹ *
      (ENNReal.ofReal (∫ xa : ℝ, Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
        ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))) =
      (ENNReal.ofReal (∫ θ in Ioo (-Real.pi) Real.pi,
        Real.exp (-β * threeAtomAngularPotential k δθ θ)))⁻¹ := by
    let A : ℝ≥0∞ := ENNReal.ofReal (∫ xa : ℝ, Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2))
    let B : ℝ≥0∞ := ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))
    let C : ℝ≥0∞ := ENNReal.ofReal (∫ θ in Ioo (-Real.pi) Real.pi,
      Real.exp (-β * threeAtomAngularPotential k δθ θ))
    have hA_ne : A ≠ 0 := (ENNReal.ofReal_pos.mpr hI_xa_pos).ne'
    have hB_ne : B ≠ 0 := (ENNReal.ofReal_pos.mpr hI_r_pos).ne'
    have hAB_ne : A * B ≠ 0 := mul_ne_zero hA_ne hB_ne
    have hAB_nt : A * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hZ_eq_enn : ENNReal.ofReal (partitionFunction β (threeAtomPotential ε k δθ)) =
        (A * B) * C := by
      rw [hZeq, ENNReal.ofReal_mul (mul_nonneg hI_xa_pos.le hI_r_pos.le),
        ENNReal.ofReal_mul hI_xa_pos.le]
    rw [ENNReal.ofReal_inv_of_pos hZpos, hZ_eq_enn,
      ENNReal.mul_inv (Or.inl hAB_ne) (Or.inl hAB_nt)]
    calc ((A * B)⁻¹ * C⁻¹) * (A * B)
        = C⁻¹ * ((A * B)⁻¹ * (A * B)) := by ring
      _ = C⁻¹ := by rw [ENNReal.inv_mul_cancel hAB_ne hAB_nt, mul_one]
  rw [← mul_assoc, hcancel]
  have hrhs_eq :
      (∫⁻ θ in Ioo (-Real.pi) Real.pi ∩ S,
          ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ))) =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ)) * S.indicator 1 θ := by
    rw [inter_comm (Ioo (-Real.pi) Real.pi) S, ← Measure.restrict_restrict hS,
      ← lintegral_indicator hS]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    by_cases hθS : θ ∈ S <;> simp [hθS]
  have hleft_eq : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ))) =
      ENNReal.ofReal (∫ θ in Ioo (-Real.pi) Real.pi,
        Real.exp (-β * threeAtomAngularPotential k δθ θ)) := h3
  rw [← hleft_eq]
  have hm_ne : (volume.restrict (Ioo (-Real.pi) Real.pi)) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hm_nt : (volume.restrict (Ioo (-Real.pi) Real.pi)) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hden_rhs :
      (volume.restrict (Ioo (-Real.pi) Real.pi)) Set.univ *
        (∫⁻ a in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ a)))⁻¹ /
          (volume.restrict (Ioo (-Real.pi) Real.pi)) Set.univ =
        (∫⁻ a in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ a)))⁻¹ := by
    rw [mul_comm]
    exact ENNReal.mul_div_cancel_right hm_ne hm_nt
  have hgoal_rhs :
      (∫⁻ a in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ a)))⁻¹ *
        ∫⁻ x in S ∩ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ x)) =
      (∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ)))⁻¹ *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ)) * S.indicator 1 θ := by
    rw [inter_comm S (Ioo (-Real.pi) Real.pi), hrhs_eq]
  have hm_ne' : volume (Ioo (-Real.pi) Real.pi) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hm_nt' : volume (Ioo (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  rw [← hgoal_rhs]

/-- Independence of the marginal angular law `(gibbsMeasure β (threeAtomPotential ε k δθ)).map
threeAtomTheta` with respect to $\varepsilon > 0$. -/
theorem map_threeAtomTheta_gibbsMeasure_eps_invariant {β ε₁ ε₂ k : ℝ} (hβ : 0 < β)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hk : 0 ≤ k) (δθ : ℝ) :
    (gibbsMeasure β (threeAtomPotential ε₁ k δθ)).map threeAtomTheta =
      (gibbsMeasure β (threeAtomPotential ε₂ k δθ)).map threeAtomTheta := by
  rw [map_threeAtomTheta_gibbsMeasure hβ hε₁ hk δθ,
    map_threeAtomTheta_gibbsMeasure hβ hε₂ hk δθ]

end PolarFactorization

end Papers.arxiv_2003_11962
