module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_06936.GraphGeometry
public import TauCeti.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# $\lambda$-Twisted Convolution, Quadratic Exponentials, and Partial Vertical Plancherel

This module formalizes the $\lambda$-twisted convolution on $\mathbb{R}^{2n}$, Equation (6)
(`\label{producto twisted}`), and the partial vertical Fourier transform $h^\lambda$ on
$\mathbb{H}^n$ from Section 2 and Section 3 of Pablo Rocha,
*"$L^p$-improving properties of certain singular measures on the Heisenberg group"*
(`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.twistedConv`, `Papers.arxiv_2001_06936.quadExp`,
  `Papers.arxiv_2001_06936.rawFourier`, `Papers.arxiv_2001_06936.twistedConv_quadExp_eq`,
  `Papers.arxiv_2001_06936.eLpNorm_twistedConv_quadExp_two`.
- `Papers.arxiv_2001_06936.verticalFourier`,
  `Papers.arxiv_2001_06936.lintegral_enorm_sq_verticalFourier`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 2, Eq. (`\label{producto twisted}`, `L220–L241`): `twistedConv`, `quadExp`,
    `twistedConv_quadExp_eq`, `eLpNorm_twistedConv_quadExp_two`.
  - Section 3 (`L280–L283`): `verticalFourier`, `lintegral_enorm_sq_verticalFourier`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix FourierTransform InnerProductSpace

namespace Papers.arxiv_2001_06936

section BochnerFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unitary angular-frequency Fourier integral on a finite-dimensional real inner product space:
`(2π)^{-d/2} ∫_E exp (-i ⟨x, ξ⟩) f(x) dx`. -/
noncomputable def bochnerFourier (f : E → ℂ) (ξ : E) : ℂ :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x

theorem bochnerFourier_def (f : E → ℂ) (ξ : E) :
    bochnerFourier f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x := by rfl

/-- Unitary angular-frequency inverse Fourier integral:
`(2π)^{-d/2} ∫_E exp (i ⟨x, ξ⟩) f(x) dx`. -/
noncomputable def bochnerFourierInv (f : E → ℂ) (ξ : E) : ℂ :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ∫ x : E, Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x

theorem bochnerFourierInv_def (f : E → ℂ) (ξ : E) :
    bochnerFourierInv f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x := by rfl

theorem bochnerFourierInv_eq_bochnerFourier_neg (f : E → ℂ) (ξ : E) :
    bochnerFourierInv f ξ = bochnerFourier f (-ξ) := by
  rw [bochnerFourierInv_def, bochnerFourier_def]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp [inner_neg_right]

private theorem bochnerFourier_eq_smul_fourier (f : E → ℂ) (ξ : E) :
    bochnerFourier f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (𝓕 f ((2 * Real.pi)⁻¹ • ξ)) := by
  rw [bochnerFourier_def, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  have hinner : ⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ = (2 * Real.pi)⁻¹ * ⟪x, ξ⟫_ℝ :=
    real_inner_smul_right x ξ (2 * Real.pi)⁻¹
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [hinner]
  push_cast
  field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

/-- Plancherel $L^2$ norm identity for `bochnerFourier` on $L^1(E) \cap L^2(E)$. -/
theorem eLpNorm_bochnerFourier_two_eq {f : E → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    eLpNorm (bochnerFourier f) 2 volume = eLpNorm f 2 volume := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hF2 : MemLp (𝓕 f) 2 volume := hf.memLp_fourier_two hf₂
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (2 * Real.pi)⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have hcomp_meas : AEStronglyMeasurable (fun ξ : E ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) volume :=
    hF2.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hscale : bochnerFourier f =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (fun ξ : E ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) := funext (bochnerFourier_eq_smul_fourier f)
  have hcomp_norm : eLpNorm (fun ξ : E ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) 2 (volume : Measure E) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        eLpNorm (𝓕 f) 2 volume := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hcomp_meas,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hF2.aestronglyMeasurable,
      eLpNorm', eLpNorm']
    simp only [ENNReal.toReal_ofNat]
    have hlint : ∫⁻ x : E, ‖𝓕 f ((2 * Real.pi)⁻¹ • x)‖ₑ ^ (2 : ℝ) ∂volume =
        ENNReal.ofReal |(2 * Real.pi)⁻¹ ^ Module.finrank ℝ E|⁻¹ *
          ∫⁻ y : E, ‖𝓕 f y‖ₑ ^ (2 : ℝ) ∂volume := by
      have hmap : ∫⁻ y : E, ‖𝓕 f y‖ₑ ^ (2 : ℝ) ∂(Measure.map (fun x : E ↦
          (2 * Real.pi)⁻¹ • x) volume) =
          ∫⁻ x : E, ‖𝓕 f ((2 * Real.pi)⁻¹ • x)‖ₑ ^ (2 : ℝ) ∂volume := by
        refine lintegral_map' ?_ (measurable_const_smul (2 * Real.pi)⁻¹).aemeasurable
        exact (hF2.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).mono_ac (by
          rw [Measure.map_addHaar_smul volume hc]
          exact Measure.smul_absolutelyContinuous)
      rw [← hmap, Measure.map_addHaar_smul volume hc, lintegral_smul_measure, smul_eq_mul, abs_inv]
    rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (abs_nonneg _)) (by positivity)]
    congr 2
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [abs_of_pos (pow_pos (inv_pos.mpr hpos) _), inv_pow, inv_inv,
      ← Real.rpow_natCast (2 * Real.pi), ← Real.rpow_mul hpos.le]
    congr 1
    ring
  rw [hscale, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity), hcomp_norm,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
    show -(Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul, hf.eLpNorm_fourier_two_eq hf₂]

/-- $L^2$ membership for `bochnerFourier` on $L^1(E) \cap L^2(E)$. -/
theorem memLp_bochnerFourier_two {f : E → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    MemLp (bochnerFourier f) 2 volume :=
  memLp_iff.2 ((eLpNorm_bochnerFourier_two_eq hf hf₂).trans_lt hf₂.eLpNorm_lt_top)

end BochnerFourier

section TwistedConvolution

/-- The $\lambda$-twisted convolution on $\mathbb{R}^{2n}$:
$(f \times_\lambda g)(x) = \int_{\mathbb{R}^{2n}} f(x - y) g(y) e^{-i \lambda x^T J y}\, dy$. -/
noncomputable def twistedConv {n : ℕ} (lam : ℝ)
    (f g : EuclideanSpace ℝ (Fin (2 * n)) → ℂ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin (2 * n)),
    f (x - y) * g y * Complex.exp (-Complex.I * lam * (symplecticForm n x y : ℂ))

theorem twistedConv_def {n : ℕ} (lam : ℝ) (f g : EuclideanSpace ℝ (Fin (2 * n)) → ℂ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) :
    twistedConv lam f g x = ∫ y : EuclideanSpace ℝ (Fin (2 * n)),
      f (x - y) * g y * Complex.exp (-Complex.I * lam * (symplecticForm n x y : ℂ)) := by rfl

/-- Quadratic oscillatory exponential $e_A(x) = e^{i x^T A x}$. -/
noncomputable def quadExp {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) : ℂ :=
  Complex.exp (Complex.I * (quadForm A x : ℂ))

theorem quadExp_def {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) :
    quadExp A x = Complex.exp (Complex.I * (quadForm A x : ℂ)) := by rfl

@[simp]
theorem norm_quadExp {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) : ‖quadExp A x‖ = 1 := by
  rw [quadExp_def, Complex.norm_exp]
  simp

/-- Unnormalized angular-frequency Fourier transform
$\widehat{f}(\xi) = \int_E f(x) e^{-i \langle x, \xi \rangle}\, dx$. -/
noncomputable def rawFourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (f : E → ℂ) (ξ : E) : ℂ :=
  ∫ x : E, f x * Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))

theorem rawFourier_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (f : E → ℂ) (ξ : E) :
    rawFourier f ξ = ∫ x : E, f x * Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) := by rfl

theorem continuous_rawFourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] [OpensMeasurableSpace E] {f : E → ℂ} (hf : Integrable f) :
    Continuous (rawFourier f) := by
  refine continuous_of_dominated
    (fun ξ ↦ hf.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const)))).aestronglyMeasurable)
    (fun ξ ↦ ae_of_all _ fun x ↦ ?_) hf.norm (ae_of_all _ fun x ↦ ?_)
  · rw [norm_mul, Complex.norm_exp]
    simp
  · exact continuous_const.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))

/-- Relation between `rawFourier` on $\mathbb{R}^{2n}$ and `bochnerFourier`. -/
theorem rawFourier_eq_smul_bochnerFourier {n : ℕ}
    (f : EuclideanSpace ℝ (Fin (2 * n)) → ℂ) (ξ : EuclideanSpace ℝ (Fin (2 * n))) :
    rawFourier f ξ = ((2 * Real.pi) ^ (n : ℝ) : ℝ) • bochnerFourier f ξ := by
  rw [rawFourier_def, bochnerFourier_def]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n := by
    simp [finrank_euclideanSpace]
  rw [hfin, smul_smul, show -(↑(2 * n) : ℝ) / 2 = -(n : ℝ) by push_cast; ring,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi), add_neg_cancel, Real.rpow_zero,
    one_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  ring

/-- Exact Fourier identity for $\lambda$-twisted convolution with $e_{\lambda A}$:
$(f \times_\lambda e_{\lambda A})(x) = e_{\lambda A}(x) \,
\widehat{(e_{\lambda A} f)}(\lambda (2A + J) x)$. -/
theorem twistedConv_quadExp_eq {n : ℕ} (lam : ℝ)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    {f : EuclideanSpace ℝ (Fin (2 * n)) → ℂ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    twistedConv lam f (quadExp (lam • A)) x =
      quadExp (lam • A) x *
        rawFourier (fun u ↦ quadExp (lam • A) u * f u)
          (WithLp.toLp 2 (lam • ((2 • A + symplecticJ n) *ᵥ x.ofLp))) := by
  rw [twistedConv_def, rawFourier_def, ← integral_const_mul,
    ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [sub_sub_cancel]
  have hsymm_lam : (lam • A).IsSymm := by
    ext i j; simp [hA.apply]
  have hq : quadForm (lam • A) (x - y) =
      quadForm (lam • A) x + quadForm (lam • A) y -
        2 * lam * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := by
    rw [quadForm_sub hsymm_lam]
    simp [quadForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hs : symplecticForm n x (x - y) = symplecticForm n y x := by
    rw [sub_eq_add_neg, symplecticForm_add_right, symplecticForm_self, symplecticForm_neg_right,
      zero_add, symplecticForm_skew, neg_neg]
  have hinner :
      inner ℝ y (WithLp.toLp 2 (lam • ((2 • A + symplecticJ n) *ᵥ x.ofLp))) =
        lam * (2 * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) + symplecticForm n y x) := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
    have hdot : y.ofLp ⬝ᵥ (lam • ((2 • A + symplecticJ n) *ᵥ x.ofLp)) =
        lam * (2 * (y.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) + y.ofLp ⬝ᵥ (symplecticJ n *ᵥ x.ofLp)) := by
      simp only [dotProduct_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        smul_eq_mul]
      ring
    have hsym_dot : y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
      rw [dotProduct_comm]
      conv_lhs => rw [← hA.eq]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    simpa [hsym_dot, symplecticForm_def] using hdot
  rw [quadExp_def, quadExp_def, quadExp_def, hq, hs, hinner]
  have hexp :
      Complex.exp (Complex.I * ↑(quadForm (lam • A) x + quadForm (lam • A) y -
          2 * lam * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)))) *
        Complex.exp (-Complex.I * ↑lam * ↑(symplecticForm n y x)) =
      Complex.exp (Complex.I * ↑(quadForm (lam • A) x)) *
        (Complex.exp (Complex.I * ↑(quadForm (lam • A) y)) *
          Complex.exp (-Complex.I * ↑(lam * (2 * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) +
            symplecticForm n y x)))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc f y * Complex.exp (Complex.I * ↑(quadForm (lam • A) x + quadForm (lam • A) y -
          2 * lam * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)))) *
        Complex.exp (-Complex.I * ↑lam * ↑(symplecticForm n y x))
      = f y * (Complex.exp (Complex.I * ↑(quadForm (lam • A) x + quadForm (lam • A) y -
          2 * lam * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)))) *
          Complex.exp (-Complex.I * ↑lam * ↑(symplecticForm n y x))) := mul_assoc _ _ _
    _ = f y * (Complex.exp (Complex.I * ↑(quadForm (lam • A) x)) *
          (Complex.exp (Complex.I * ↑(quadForm (lam • A) y)) *
            Complex.exp (-Complex.I * ↑(lam * (2 * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) +
              symplecticForm n y x))))) := by rw [hexp]
    _ = Complex.exp (Complex.I * ↑(quadForm (lam • A) x)) *
          (Complex.exp (Complex.I * ↑(quadForm (lam • A) y)) * f y *
            Complex.exp (-Complex.I * ↑(lam * (2 * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) +
              symplecticForm n y x)))) := by ring

/-- **Equation (6)** (`\label{producto twisted}`): for $\lambda \ne 0$, real symmetric $A$ with
$\det(2A \pm J) \ne 0$, and $f \in L^1(\mathbb{R}^{2n}) \cap L^2(\mathbb{R}^{2n})$,
$$\|f \times_\lambda e_{\lambda A}\|_{L^2(\mathbb{R}^{2n})} = (2\pi)^n |\lambda|^{-n}
|\det(2A \pm J)|^{-1/2} \|f\|_{L^2(\mathbb{R}^{2n})}.$$ -/
theorem eLpNorm_twistedConv_quadExp_two {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (hdet : (2 • A + symplecticJ n).det ≠ 0)
    {f : EuclideanSpace ℝ (Fin (2 * n)) → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    eLpNorm (twistedConv lam f (quadExp (lam • A))) 2 volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (n : ℝ) * |lam| ^ (-(n : ℝ)) *
        |(2 • A + symplecticJ n).det| ^ (-(1 / 2 : ℝ))) * eLpNorm f 2 volume := by
  let g : EuclideanSpace ℝ (Fin (2 * n)) → ℂ := fun u ↦ quadExp (lam • A) u * f u
  have hg_cont_exp : Continuous (quadExp (lam • A)) := by
    unfold quadExp
    exact Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (contDiff_quadForm (m := 0) _).continuous))
  have hg_norm (u : EuclideanSpace ℝ (Fin (2 * n))) : ‖g u‖ = ‖f u‖ := by
    simp [g, norm_quadExp]
  have hg_int : Integrable g :=
    hf1.norm.mono' (hg_cont_exp.aestronglyMeasurable.mul hf1.aestronglyMeasurable)
      (ae_of_all _ fun u ↦ (hg_norm u).le)
  have hg_memLp : MemLp g 2 :=
    hf2.norm.mono' hg_int.aestronglyMeasurable (ae_of_all _ fun u ↦ (hg_norm u).le)
  have hg_norm_eq : eLpNorm g 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae hg_int.aestronglyMeasurable hf2.aestronglyMeasurable
      (ae_of_all _ hg_norm)
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := lam • ((2 : ℝ) • A + symplecticJ n)
  let e := (WithLp.linearEquiv 2 ℝ (Fin (2 * n) → ℝ)).symm
  let L : EuclideanSpace ℝ (Fin (2 * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    (e : (Fin (2 * n) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) ∘ₗ
      M.toLin' ∘ₗ (e.symm : EuclideanSpace ℝ (Fin (2 * n)) →ₗ[ℝ] (Fin (2 * n) → ℝ))
  have hL_apply (x : EuclideanSpace ℝ (Fin (2 * n))) :
      L x = WithLp.toLp 2 (lam • ((2 • A + symplecticJ n) *ᵥ x.ofLp)) := by
    change WithLp.toLp 2 (M *ᵥ x.ofLp) = _
    congr 1
    ext i
    simp only [M, Matrix.smul_mulVec, Matrix.add_mulVec, two_smul, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
  have hM_det : M.det = lam ^ (2 * n) * (2 • A + symplecticJ n).det := by
    simp only [M, Matrix.det_smul, Fintype.card_fin]
    congr 2
    ext i j
    simp [two_smul]
  have hL_det : LinearMap.det L = M.det := by
    dsimp [L]
    rw [LinearMap.det_conj M.toLin' e, LinearMap.det_toLin']
  have hL_det_ne : LinearMap.det L ≠ 0 := by
    rw [hL_det, hM_det]
    exact mul_ne_zero (pow_ne_zero _ hlam) hdet
  have hmap : Measure.map L volume = ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL_det_ne
  have htw_eq : ∀ x, ‖twistedConv lam f (quadExp (lam • A)) x‖ =
      ((2 * Real.pi) ^ (n : ℝ)) * ‖bochnerFourier g (L x)‖ := by
    intro x
    rw [twistedConv_quadExp_eq lam hA x, ← hL_apply x, norm_mul, norm_quadExp, one_mul,
      rawFourier_eq_smul_bochnerFourier, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have htw_meas : AEStronglyMeasurable (twistedConv lam f (quadExp (lam • A))) volume := by
    refine Continuous.aestronglyMeasurable ?_
    have heq : twistedConv lam f (quadExp (lam • A)) =
        fun x ↦ quadExp (lam • A) x * rawFourier g (L x) := funext fun x ↦ by
      rw [twistedConv_quadExp_eq lam hA x, hL_apply x]
    rw [heq]
    exact hg_cont_exp.mul ((continuous_rawFourier hg_int).comp L.continuous_of_finiteDimensional)
  have hbf_meas : AEStronglyMeasurable (fun x ↦ bochnerFourier g (L x)) volume := by
    have hqmp : QuasiMeasurePreserving L volume volume :=
      ⟨L.continuous_of_finiteDimensional.measurable.aemeasurable,
        by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
    exact (memLp_bochnerFourier_two hg_int
      hg_memLp).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hbf_map : AEStronglyMeasurable (bochnerFourier g) (Measure.map L volume) :=
    (memLp_bochnerFourier_two hg_int hg_memLp).aestronglyMeasurable.mono_ac
      (by rw [hmap]; exact Measure.smul_absolutelyContinuous)
  let c : ℝ := (2 * Real.pi) ^ (n : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  calc eLpNorm (twistedConv lam f (quadExp (lam • A))) 2 volume
      = eLpNorm (c • fun x ↦ bochnerFourier g (L x)) 2 volume := by
        refine eLpNorm_congr_norm_ae htw_meas (hbf_meas.const_smul c) (ae_of_all _ fun x ↦ ?_)
        rw [htw_eq x, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc_nonneg]
    _ = ENNReal.ofReal c *
          eLpNorm (fun x ↦ bochnerFourier g (L x)) 2 volume := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc_nonneg]
    _ = ENNReal.ofReal c *
          eLpNorm (bochnerFourier g) 2 (Measure.map L volume) :=
        congrArg (ENNReal.ofReal c * ·)
          (eLpNorm_map_measure hbf_map
            L.continuous_of_finiteDimensional.measurable.aemeasurable).symm
    _ = ENNReal.ofReal c *
          (ENNReal.ofReal |(LinearMap.det L)⁻¹| ^ (1 / 2 : ℝ) *
            eLpNorm (bochnerFourier g) 2 volume) := by
        rw [hmap, eLpNorm_smul_measure_of_ne_top (by norm_num) _ _
          (memLp_bochnerFourier_two hg_int hg_memLp).aestronglyMeasurable]
        simp [smul_eq_mul]
    _ = ENNReal.ofReal (c * |lam| ^ (-(n : ℝ)) *
          |(2 • A + symplecticJ n).det| ^ (-(1 / 2 : ℝ))) * eLpNorm f 2 volume := by
        rw [eLpNorm_bochnerFourier_two_eq hg_int hg_memLp, hg_norm_eq, ← mul_assoc,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
          ← ENNReal.ofReal_mul hc_nonneg]
        congr 2
        rw [hL_det, hM_det, abs_inv, Real.inv_rpow (abs_nonneg _), abs_mul, abs_pow,
          Real.mul_rpow (pow_nonneg (abs_nonneg _) _) (abs_nonneg _),
          ← Real.rpow_natCast |lam| (2 * n), ← Real.rpow_mul (abs_nonneg _),
          mul_inv, ← Real.rpow_neg (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
        have hexp : -(((2 * n : ℕ) : ℝ) * (1 / 2 : ℝ)) = -(n : ℝ) := by push_cast; ring
        rw [hexp]
        ring

/-! ### Partial Vertical Fourier Transform on $\mathbb{H}^n$ -/

/-- Partial vertical Fourier transform $h^\lambda(x) = \int_{\mathbb{R}} h(x, t) e^{-i \lambda t}\,
dt$ (`main.tex`, `L283`). -/
noncomputable def verticalFourier {n : ℕ} (h : HeisenbergGroup n → ℂ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) : ℂ :=
  ∫ t : ℝ, h ⟨x, t⟩ * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))

theorem verticalFourier_def {n : ℕ} (h : HeisenbergGroup n → ℂ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) :
    verticalFourier h lam x =
      ∫ t : ℝ, h ⟨x, t⟩ * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) := by rfl

theorem verticalFourier_eq_smul_bochnerFourier {n : ℕ} (h : HeisenbergGroup n → ℂ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) :
    verticalFourier h lam x =
      (Real.sqrt (2 * Real.pi) : ℝ) • bochnerFourier (fun t : ℝ ↦ h ⟨x, t⟩) lam := by
  rw [verticalFourier_def, bochnerFourier_def, Module.finrank_self, Nat.cast_one,
    smul_smul, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hexp : (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_smul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

/-- Partial Plancherel identity in the central vertical variable $t$ on $\mathbb{H}^n$:
for $h \in L^1(\mathbb{H}^n) \cap L^2(\mathbb{H}^n)$,
$$\int_{\mathbb{H}^n} \|h(p)\|^2\, dp =
\frac{1}{2\pi} \int_{\mathbb{R}} \int_{\mathbb{R}^{2n}} \|h^\lambda(x)\|^2\, dx\, d\lambda.$$ -/
theorem lintegral_enorm_sq_verticalFourier {n : ℕ} {h : HeisenbergGroup n → ℂ}
    (h_meas : Measurable h) (h1 : Integrable h volume) (h2 : MemLp h 2 volume) :
    ∫⁻ a : HeisenbergGroup n, ‖h a‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ lam : ℝ, ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
          ‖verticalFourier h lam x‖ₑ ^ (2 : ℝ) := by
  let hp : EuclideanSpace ℝ (Fin (2 * n)) × ℝ → ℂ := fun p ↦ h ⟨p.1, p.2⟩
  have hmp := HeisenbergGroup.measurableEquivProd_measurePreserving (n := n).symm
  have hp_eq : h ∘ HeisenbergGroup.measurableEquivProd.symm = hp :=
    funext fun p ↦ by simp [hp]
  have hp_meas : Measurable hp := h_meas.comp HeisenbergGroup.continuous_mk.measurable
  have hp1 : Integrable hp (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hp_eq]
    exact (hmp.integrable_comp_emb HeisenbergGroup.measurableEquivProd.symm.measurableEmbedding).mpr
      h1
  have hp2 : MemLp hp 2 (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hp_eq]
    exact h2.comp_measurePreserving hmp
  have hp2_sq : Integrable (fun p : EuclideanSpace ℝ (Fin (2 * n)) × ℝ ↦ ‖hp p‖ ^ 2)
      (volume.prod volume) := hp2.integrable_norm_pow (by norm_num)
  have hae1 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))),
      Integrable (fun t : ℝ ↦ h ⟨x, t⟩) volume := hp1.prod_right_ae
  have hae2 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))),
      MemLp (fun t : ℝ ↦ h ⟨x, t⟩) 2 volume := by
    filter_upwards [hp2_sq.prod_right_ae] with x hx
    exact (memLp_two_iff_integrable_sq_norm
      (hp_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx
  have hvf_meas : Measurable (Function.uncurry fun (lam : ℝ)
      (x : EuclideanSpace ℝ (Fin (2 * n))) ↦ verticalFourier h lam x) := by
    have hker : Measurable (Function.uncurry fun (p : ℝ × EuclideanSpace ℝ (Fin (2 * n)))
        (t : ℝ) ↦ h ⟨p.2, t⟩ * Complex.exp (-Complex.I * (p.1 : ℂ) * (t : ℂ))) :=
      (h_meas.comp (HeisenbergGroup.continuous_mk.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        (Complex.continuous_exp.measurable.comp
          ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (measurable_fst.comp measurable_fst))).mul
            (Complex.continuous_ofReal.measurable.comp measurable_snd)))
    exact hker.stronglyMeasurable.integral_prod_right'.measurable
  have hfiber : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))),
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (∫⁻ lam : ℝ, ‖verticalFourier h lam x‖ₑ ^ (2 : ℝ)) =
        ∫⁻ t : ℝ, ‖h ⟨x, t⟩‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hae1, hae2] with x hx1 hx2
    have hbf := eLpNorm_bochnerFourier_two_eq hx1 hx2
    have hpow := congrArg (fun u : ℝ≥0∞ ↦ u ^ (2 : ℝ)) hbf
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
        (memLp_bochnerFourier_two hx1 hx2).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hx2.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at hpow
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one] at hpow
    rw [← hpow]
    have hc : ∀ lam : ℝ, ‖verticalFourier h lam x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (2 * Real.pi) *
          ‖bochnerFourier (fun t : ℝ ↦ h ⟨x, t⟩) lam‖ₑ ^ (2 : ℝ) := by
      intro lam
      have hsc : ‖(Real.sqrt (2 * Real.pi) : ℂ)‖ₑ = ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [verticalFourier_eq_smul_bochnerFourier, Complex.real_smul, eNorm_mul, hsc,
        ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two]
      norm_cast
      rw [Real.sq_sqrt (by positivity)]
    simp_rw [hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one,
      one_mul]
  have hlhs : ∫⁻ a : HeisenbergGroup n, ‖h a‖ₑ ^ (2 : ℝ) =
      ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ∫⁻ t : ℝ, ‖h ⟨x, t⟩‖ₑ ^ (2 : ℝ) := by
    rw [← hmp.lintegral_comp_emb HeisenbergGroup.measurableEquivProd.symm.measurableEmbedding
        (fun a ↦ ‖h a‖ₑ ^ (2 : ℝ)),
      Measure.volume_eq_prod]
    simp_rw [HeisenbergGroup.measurableEquivProd_symm_apply]
    exact lintegral_prod (μ := volume) (ν := volume) _ (hp_meas.eNorm.pow_const 2).aemeasurable
  rw [hlhs, ← lintegral_congr_ae hfiber, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap ((hvf_meas.comp measurable_swap).eNorm.pow_const 2).aemeasurable]

end TwistedConvolution

end Papers.arxiv_2001_06936
