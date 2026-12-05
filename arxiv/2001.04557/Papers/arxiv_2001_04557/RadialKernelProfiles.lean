module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth Radial Basis Profiles, Table 1 Expansion Coefficients, and Flat-Limit Continuity

Formalizes the four smooth radial kernels from Table 1 (Section 2.4) of
Kathryn P. Drake and Grady B. Wright, *A stable algorithm for divergence-free radial basis functions
in the flat limit* (`arXiv:2001.04557v2`), together with their smooth squared-distance profiles,
global ambient $C^\infty$ smoothness across the diagonal $x = y$ in
$\mathbb{R}^3 \times \mathbb{R}^3$, spherical harmonic expansion coefficients $c_{\mu,\varepsilon}$,
strict sign and nonvanishing properties, flat-limit evaluations, and the removable singularity of
the Gaussian coefficients at $\varepsilon = 0$.

## Main declarations

* `RadialBasis.mqProfile`, `RadialBasis.imqProfile`, `RadialBasis.iqProfile`,
  `RadialBasis.gaProfile`: radial basis profiles $\phi(\varepsilon, r)$ for MQ, IMQ, IQ, and GA.
* `RadialBasis.mqSqProfile`, `RadialBasis.imqSqProfile`, `RadialBasis.iqSqProfile`,
  `RadialBasis.gaSqProfile`, `RadialBasis.contDiff_mqProfile_norm_sub`,
  `RadialBasis.contDiff_imqProfile_norm_sub`, `RadialBasis.contDiff_iqProfile_norm_sub`,
  `RadialBasis.contDiff_gaProfile_norm_sub`: smooth squared-distance profiles $\psi(\varepsilon, s)$
  and global joint $C^\infty$ smoothness on $(\mathrm{Fin}\,3 \to \mathbb{R}) \times
  (\mathrm{Fin}\,3 \to \mathbb{R})$.
* `RadialBasis.mqSphericalCoeff`, `RadialBasis.imqSphericalCoeff`,
  `RadialBasis.iqSphericalCoeff`, `RadialBasis.gaSphericalCoeff`: Table 1 spherical harmonic
  expansion coefficients $c_{\mu,\varepsilon}$.
* `RadialBasis.imqSphericalCoeff_pos`, `RadialBasis.iqSphericalCoeff_pos`,
  `RadialBasis.gaSphericalCoeff_pos`, `RadialBasis.mqSphericalCoeff_zero_pos`,
  `RadialBasis.mqSphericalCoeff_neg_of_one_le`, `RadialBasis.mqSphericalCoeff_ne_zero`,
  `RadialBasis.imqSphericalCoeff_ne_zero`, `RadialBasis.iqSphericalCoeff_ne_zero`,
  `RadialBasis.gaSphericalCoeff_ne_zero`: strict signs and global nonvanishing.
* `RadialBasis.continuous_mqSphericalCoeff`, `RadialBasis.continuous_imqSphericalCoeff`,
  `RadialBasis.continuous_iqSphericalCoeff`, `RadialBasis.tendsto_gaSphericalCoeff_nhdsGT_zero`,
  `RadialBasis.continuousOn_gaSphericalCoeff_Ici`, `RadialBasis.continuous_gaSphericalCoeff_abs`:
  global continuity and the removable singularity of $c_{\mu,\varepsilon}$ as $\varepsilon \to 0^+$.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`):
  * Section 2.4, Table 1 (lines 565–576): `mqProfile`, `imqProfile`,
    `iqProfile`, `gaProfile`, `mqSphericalCoeff`, `imqSphericalCoeff`, `iqSphericalCoeff`,
    `gaSphericalCoeff`.
  * Section 2.4, cancellation-free evaluation and removable singularity at $\varepsilon = 0$
    (lines 577–589): `imqSphericalCoeff_pos`, `iqSphericalCoeff_pos`, `gaSphericalCoeff_pos`,
    `mqSphericalCoeff_zero_pos`, `mqSphericalCoeff_neg_of_one_le`, `continuous_mqSphericalCoeff`,
    `continuous_imqSphericalCoeff`, `continuous_iqSphericalCoeff`,
    `tendsto_gaSphericalCoeff_nhdsGT_zero`, `continuousOn_gaSphericalCoeff_Ici`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2001_04557


noncomputable section

open Filter Metric Set
open scoped ContDiff Nat Real Topology

namespace RadialBasis

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Smooth Radial Profiles, Squared-Distance Profiles, and Expansion Coefficients -/

/-- Multiquadric (MQ) radial profile
$\phi_{\mathrm{MQ}}(\varepsilon, r) = \sqrt{1 + (\varepsilon r)^2}$. -/
def mqProfile (ε r : ℝ) : ℝ :=
  Real.sqrt (1 + (ε * r) ^ 2)

/-- Definitional unfolding of `RadialBasis.mqProfile`. -/
lemma mqProfile_def (ε r : ℝ) : mqProfile ε r = Real.sqrt (1 + (ε * r) ^ 2) := rfl

/-- Inverse multiquadric (IMQ) radial profile
$\phi_{\mathrm{IMQ}}(\varepsilon, r) = (\sqrt{1 + (\varepsilon r)^2})^{-1}$. -/
def imqProfile (ε r : ℝ) : ℝ :=
  (Real.sqrt (1 + (ε * r) ^ 2))⁻¹

/-- Definitional unfolding of `RadialBasis.imqProfile`. -/
lemma imqProfile_def (ε r : ℝ) : imqProfile ε r = (Real.sqrt (1 + (ε * r) ^ 2))⁻¹ := rfl

/-- Inverse quadratic (IQ) radial profile
$\phi_{\mathrm{IQ}}(\varepsilon, r) = (1 + (\varepsilon r)^2)^{-1}$. -/
def iqProfile (ε r : ℝ) : ℝ :=
  (1 + (ε * r) ^ 2)⁻¹

/-- Definitional unfolding of `RadialBasis.iqProfile`. -/
lemma iqProfile_def (ε r : ℝ) : iqProfile ε r = (1 + (ε * r) ^ 2)⁻¹ := rfl

/-- Gaussian (GA) radial profile
$\phi_{\mathrm{GA}}(\varepsilon, r) = \exp(-(\varepsilon r)^2)$. -/
def gaProfile (ε r : ℝ) : ℝ :=
  Real.exp (-((ε * r) ^ 2))

/-- Definitional unfolding of `RadialBasis.gaProfile`. -/
lemma gaProfile_def (ε r : ℝ) : gaProfile ε r = Real.exp (-((ε * r) ^ 2)) := rfl

/-- Real-power form $(1 + (\varepsilon r)^2)^{1/2}$ of `mqProfile`. -/
theorem mqProfile_eq_rpow (ε r : ℝ) :
    mqProfile ε r = (1 + (ε * r) ^ 2) ^ (1 / 2 : ℝ) :=
  Real.sqrt_eq_rpow _

/-- Real-power form $(1 + (\varepsilon r)^2)^{-1/2}$ of `imqProfile`. -/
theorem imqProfile_eq_rpow (ε r : ℝ) :
    imqProfile ε r = (1 + (ε * r) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [imqProfile_def, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]

@[simp, grind =] theorem mqProfile_zero_left (r : ℝ) : mqProfile 0 r = 1 := by
  simp [mqProfile_def]

@[simp, grind =] theorem mqProfile_zero_right (ε : ℝ) : mqProfile ε 0 = 1 := by
  simp [mqProfile_def]

@[simp, grind =] theorem imqProfile_zero_left (r : ℝ) : imqProfile 0 r = 1 := by
  simp [imqProfile_def]

@[simp, grind =] theorem imqProfile_zero_right (ε : ℝ) : imqProfile ε 0 = 1 := by
  simp [imqProfile_def]

@[simp, grind =] theorem iqProfile_zero_left (r : ℝ) : iqProfile 0 r = 1 := by
  simp [iqProfile_def]

@[simp, grind =] theorem iqProfile_zero_right (ε : ℝ) : iqProfile ε 0 = 1 := by
  simp [iqProfile_def]

@[simp, grind =] theorem gaProfile_zero_left (r : ℝ) : gaProfile 0 r = 1 := by
  simp [gaProfile_def]

@[simp, grind =] theorem gaProfile_zero_right (ε : ℝ) : gaProfile ε 0 = 1 := by
  simp [gaProfile_def]

@[simp, grind =] theorem mqProfile_neg_left (ε r : ℝ) : mqProfile (-ε) r = mqProfile ε r := by
  simp [mqProfile_def]

@[simp, grind =] theorem mqProfile_neg_right (ε r : ℝ) : mqProfile ε (-r) = mqProfile ε r := by
  simp [mqProfile_def]

@[simp, grind =] theorem imqProfile_neg_left (ε r : ℝ) : imqProfile (-ε) r = imqProfile ε r := by
  simp [imqProfile_def]

@[simp, grind =] theorem imqProfile_neg_right (ε r : ℝ) : imqProfile ε (-r) = imqProfile ε r := by
  simp [imqProfile_def]

@[simp, grind =] theorem iqProfile_neg_left (ε r : ℝ) : iqProfile (-ε) r = iqProfile ε r := by
  simp [iqProfile_def]

@[simp, grind =] theorem iqProfile_neg_right (ε r : ℝ) : iqProfile ε (-r) = iqProfile ε r := by
  simp [iqProfile_def]

@[simp, grind =] theorem gaProfile_neg_left (ε r : ℝ) : gaProfile (-ε) r = gaProfile ε r := by
  simp [gaProfile_def]

@[simp, grind =] theorem gaProfile_neg_right (ε r : ℝ) : gaProfile ε (-r) = gaProfile ε r := by
  simp [gaProfile_def]

/-- Strict positivity of `mqProfile ε r` for all `ε r : ℝ`. -/
theorem mqProfile_pos (ε r : ℝ) : 0 < mqProfile ε r :=
  Real.sqrt_pos.mpr (by positivity)

/-- Strict positivity of `imqProfile ε r` for all `ε r : ℝ`. -/
theorem imqProfile_pos (ε r : ℝ) : 0 < imqProfile ε r :=
  inv_pos.mpr (mqProfile_pos ε r)

/-- Strict positivity of `iqProfile ε r` for all `ε r : ℝ`. -/
theorem iqProfile_pos (ε r : ℝ) : 0 < iqProfile ε r :=
  inv_pos.mpr (by positivity)

/-- Strict positivity of `gaProfile ε r` for all `ε r : ℝ`. -/
theorem gaProfile_pos (ε r : ℝ) : 0 < gaProfile ε r :=
  Real.exp_pos _

/-- Reciprocal relation `mqProfile ε r * imqProfile ε r = 1`. -/
@[simp, grind =] theorem mqProfile_mul_imqProfile (ε r : ℝ) :
    mqProfile ε r * imqProfile ε r = 1 :=
  mul_inv_cancel₀ (mqProfile_pos ε r).ne'

/-- Global $C^\infty$ smoothness of `r ↦ mqProfile ε r` on `ℝ`. -/
theorem contDiff_mqProfile (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mqProfile ε) :=
  (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).sqrt fun _ ↦ by positivity

/-- Global $C^\infty$ smoothness of `r ↦ imqProfile ε r` on `ℝ`. -/
theorem contDiff_imqProfile (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (imqProfile ε) :=
  (contDiff_mqProfile ε).inv fun r ↦ (mqProfile_pos ε r).ne'

/-- Global $C^\infty$ smoothness of `r ↦ iqProfile ε r` on `ℝ`. -/
theorem contDiff_iqProfile (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (iqProfile ε) :=
  (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).inv fun _ ↦ by positivity

/-- Global $C^\infty$ smoothness of `r ↦ gaProfile ε r` on `ℝ`. -/
theorem contDiff_gaProfile (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gaProfile ε) :=
  Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).pow 2).neg

/-- Squared-distance multiquadric profile
$\psi_{\mathrm{MQ}}(\varepsilon, s) = \sqrt{1 + \varepsilon^2 s}$. -/
def mqSqProfile (ε s : ℝ) : ℝ :=
  Real.sqrt (1 + ε ^ 2 * s)

/-- Definitional unfolding of `RadialBasis.mqSqProfile`. -/
lemma mqSqProfile_def (ε s : ℝ) : mqSqProfile ε s = Real.sqrt (1 + ε ^ 2 * s) := rfl

/-- Squared-distance inverse multiquadric profile
$\psi_{\mathrm{IMQ}}(\varepsilon, s) = (\sqrt{1 + \varepsilon^2 s})^{-1}$. -/
def imqSqProfile (ε s : ℝ) : ℝ :=
  (Real.sqrt (1 + ε ^ 2 * s))⁻¹

/-- Definitional unfolding of `RadialBasis.imqSqProfile`. -/
lemma imqSqProfile_def (ε s : ℝ) : imqSqProfile ε s = (Real.sqrt (1 + ε ^ 2 * s))⁻¹ := rfl

/-- Squared-distance inverse quadratic profile
$\psi_{\mathrm{IQ}}(\varepsilon, s) = (1 + \varepsilon^2 s)^{-1}$. -/
def iqSqProfile (ε s : ℝ) : ℝ :=
  (1 + ε ^ 2 * s)⁻¹

/-- Definitional unfolding of `RadialBasis.iqSqProfile`. -/
lemma iqSqProfile_def (ε s : ℝ) : iqSqProfile ε s = (1 + ε ^ 2 * s)⁻¹ := rfl

/-- Squared-distance Gaussian profile
$\psi_{\mathrm{GA}}(\varepsilon, s) = \exp(-\varepsilon^2 s)$. -/
def gaSqProfile (ε s : ℝ) : ℝ :=
  Real.exp (-(ε ^ 2 * s))

/-- Definitional unfolding of `RadialBasis.gaSqProfile`. -/
lemma gaSqProfile_def (ε s : ℝ) : gaSqProfile ε s = Real.exp (-(ε ^ 2 * s)) := rfl

@[simp, grind =] theorem mqSqProfile_zero_right (ε : ℝ) : mqSqProfile ε 0 = 1 := by
  simp [mqSqProfile_def]

@[simp, grind =] theorem imqSqProfile_zero_right (ε : ℝ) : imqSqProfile ε 0 = 1 := by
  simp [imqSqProfile_def]

@[simp, grind =] theorem iqSqProfile_zero_right (ε : ℝ) : iqSqProfile ε 0 = 1 := by
  simp [iqSqProfile_def]

@[simp, grind =] theorem gaSqProfile_zero_right (ε : ℝ) : gaSqProfile ε 0 = 1 := by
  simp [gaSqProfile_def]

/-- Compatibility of `mqSqProfile` with `mqProfile` on $s = r^2$. -/
theorem mqSqProfile_sq (ε r : ℝ) : mqSqProfile ε (r ^ 2) = mqProfile ε r := by
  rw [mqSqProfile_def, mqProfile_def, mul_pow]

/-- Compatibility of `imqSqProfile` with `imqProfile` on $s = r^2$. -/
theorem imqSqProfile_sq (ε r : ℝ) : imqSqProfile ε (r ^ 2) = imqProfile ε r := by
  rw [imqSqProfile_def, imqProfile_def, mul_pow]

/-- Compatibility of `iqSqProfile` with `iqProfile` on $s = r^2$. -/
theorem iqSqProfile_sq (ε r : ℝ) : iqSqProfile ε (r ^ 2) = iqProfile ε r := by
  rw [iqSqProfile_def, iqProfile_def, mul_pow]

/-- Compatibility of `gaSqProfile` with `gaProfile` on $s = r^2$. -/
theorem gaSqProfile_sq (ε r : ℝ) : gaSqProfile ε (r ^ 2) = gaProfile ε r := by
  rw [gaSqProfile_def, gaProfile_def, mul_pow]

/-- Pointwise $C^\infty$ smoothness of `mqSqProfile ε` wherever $0 < 1 + \varepsilon^2 s$
(in particular for all $s \ge 0$). -/
theorem contDiffAt_mqSqProfile (ε : ℝ) {s : ℝ} (hs : 0 < 1 + ε ^ 2 * s) :
    ContDiffAt ℝ (⊤ : ℕ∞) (mqSqProfile ε) s :=
  (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).sqrt hs.ne'

/-- Pointwise $C^\infty$ smoothness of `imqSqProfile ε` wherever $0 < 1 + \varepsilon^2 s$
(in particular for all $s \ge 0$). -/
theorem contDiffAt_imqSqProfile (ε : ℝ) {s : ℝ} (hs : 0 < 1 + ε ^ 2 * s) :
    ContDiffAt ℝ (⊤ : ℕ∞) (imqSqProfile ε) s :=
  (contDiffAt_mqSqProfile ε hs).inv (Real.sqrt_pos.mpr hs).ne'

/-- Pointwise $C^\infty$ smoothness of `iqSqProfile ε` wherever $0 < 1 + \varepsilon^2 s$
(in particular for all $s \ge 0$). -/
theorem contDiffAt_iqSqProfile (ε : ℝ) {s : ℝ} (hs : 0 < 1 + ε ^ 2 * s) :
    ContDiffAt ℝ (⊤ : ℕ∞) (iqSqProfile ε) s :=
  (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).inv hs.ne'

/-- Global $C^\infty$ smoothness of `gaSqProfile ε` on `ℝ`. -/
theorem contDiff_gaSqProfile (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gaSqProfile ε) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg

private lemma norm_toLp_sub_sq_eq_dotProduct (x y : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 x : E3) - WithLp.toLp 2 y‖ ^ 2 = dotProduct (x - y) (x - y) := by
  rw [show (WithLp.toLp 2 x : E3) - WithLp.toLp 2 y = WithLp.toLp 2 (x - y) from rfl,
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma contDiff_dotProduct_sub :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ dotProduct (p.1 - p.2) (p.1 - p.2)) := by
  rw [show (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ dotProduct (p.1 - p.2) (p.1 - p.2)) =
      fun p ↦ ∑ i : Fin 3, (p.1 i - p.2 i) ^ 2 by
    ext p; simp [dotProduct, sq]]
  refine ContDiff.sum fun i _ ↦ ?_
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_snd
  exact (h1.sub h2).pow 2

private lemma dotProduct_sub_nonneg (x y : Fin 3 → ℝ) :
    0 ≤ dotProduct (x - y) (x - y) := by
  rw [← norm_toLp_sub_sq_eq_dotProduct]; positivity

/-- Squared-distance representation of `mqProfile` on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem mqSqProfile_dotProduct_sub (ε : ℝ) (x y : Fin 3 → ℝ) :
    mqSqProfile ε (dotProduct (x - y) (x - y)) =
      mqProfile ε ‖(WithLp.toLp 2 x : E3) - WithLp.toLp 2 y‖ := by
  rw [← norm_toLp_sub_sq_eq_dotProduct, mqSqProfile_sq]

/-- Squared-distance representation of `imqProfile` on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem imqSqProfile_dotProduct_sub (ε : ℝ) (x y : Fin 3 → ℝ) :
    imqSqProfile ε (dotProduct (x - y) (x - y)) =
      imqProfile ε ‖(WithLp.toLp 2 x : E3) - WithLp.toLp 2 y‖ := by
  rw [← norm_toLp_sub_sq_eq_dotProduct, imqSqProfile_sq]

/-- Squared-distance representation of `iqProfile` on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem iqSqProfile_dotProduct_sub (ε : ℝ) (x y : Fin 3 → ℝ) :
    iqSqProfile ε (dotProduct (x - y) (x - y)) =
      iqProfile ε ‖(WithLp.toLp 2 x : E3) - WithLp.toLp 2 y‖ := by
  rw [← norm_toLp_sub_sq_eq_dotProduct, iqSqProfile_sq]

/-- Squared-distance representation of `gaProfile` on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem gaSqProfile_dotProduct_sub (ε : ℝ) (x y : Fin 3 → ℝ) :
    gaSqProfile ε (dotProduct (x - y) (x - y)) =
      gaProfile ε ‖(WithLp.toLp 2 x : E3) - WithLp.toLp 2 y‖ := by
  rw [← norm_toLp_sub_sq_eq_dotProduct, gaSqProfile_sq]

/-- Global joint $C^\infty$ smoothness of the multiquadric kernel
$(x, y) \mapsto \phi_{\mathrm{MQ}}(\varepsilon, \|x - y\|)$ on
$(\mathrm{Fin}\,3 \to \mathbb{R}) \times (\mathrm{Fin}\,3 \to \mathbb{R})$, including across the
diagonal $x = y$. -/
theorem contDiff_mqProfile_norm_sub (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        mqProfile ε ‖(WithLp.toLp 2 p.1 : E3) - WithLp.toLp 2 p.2‖) := by
  simp_rw [← mqSqProfile_dotProduct_sub, mqSqProfile_def]
  exact (contDiff_const.add (contDiff_const.mul contDiff_dotProduct_sub)).sqrt fun p ↦ by
    have := dotProduct_sub_nonneg p.1 p.2; positivity

/-- Global joint $C^\infty$ smoothness of the inverse multiquadric kernel
$(x, y) \mapsto \phi_{\mathrm{IMQ}}(\varepsilon, \|x - y\|)$ on
$(\mathrm{Fin}\,3 \to \mathbb{R}) \times (\mathrm{Fin}\,3 \to \mathbb{R})$, including across the
diagonal $x = y$. -/
theorem contDiff_imqProfile_norm_sub (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        imqProfile ε ‖(WithLp.toLp 2 p.1 : E3) - WithLp.toLp 2 p.2‖) := by
  simp_rw [← imqSqProfile_dotProduct_sub, imqSqProfile_def, ← mqSqProfile_def,
    mqSqProfile_dotProduct_sub]
  exact (contDiff_mqProfile_norm_sub ε).inv fun p ↦ (mqProfile_pos ε _).ne'

/-- Global joint $C^\infty$ smoothness of the inverse quadratic kernel
$(x, y) \mapsto \phi_{\mathrm{IQ}}(\varepsilon, \|x - y\|)$ on
$(\mathrm{Fin}\,3 \to \mathbb{R}) \times (\mathrm{Fin}\,3 \to \mathbb{R})$. -/
theorem contDiff_iqProfile_norm_sub (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        iqProfile ε ‖(WithLp.toLp 2 p.1 : E3) - WithLp.toLp 2 p.2‖) := by
  simp_rw [← iqSqProfile_dotProduct_sub, iqSqProfile_def]
  exact (contDiff_const.add (contDiff_const.mul contDiff_dotProduct_sub)).inv fun p ↦ by
    have := dotProduct_sub_nonneg p.1 p.2; positivity

/-- Global joint $C^\infty$ smoothness of the Gaussian kernel
$(x, y) \mapsto \phi_{\mathrm{GA}}(\varepsilon, \|x - y\|)$ on
$(\mathrm{Fin}\,3 \to \mathbb{R}) \times (\mathrm{Fin}\,3 \to \mathbb{R})$. -/
theorem contDiff_gaProfile_norm_sub (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        gaProfile ε ‖(WithLp.toLp 2 p.1 : E3) - WithLp.toLp 2 p.2‖) := by
  simp_rw [← gaSqProfile_dotProduct_sub]
  exact (contDiff_gaSqProfile ε).comp contDiff_dotProduct_sub

/-- Spherical harmonic Mercer expansion coefficient $c_{\mu,\varepsilon}$ for the multiquadric (MQ)
radial kernel on $\mathbb{S}^2$. -/
def mqSphericalCoeff (μ : ℕ) (ε : ℝ) : ℝ :=
  (-2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) /
      (((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2))) *
    (2 / (1 + Real.sqrt (4 * ε ^ 2 + 1))) ^ (2 * μ + 1)

/-- Definitional unfolding of `RadialBasis.mqSphericalCoeff`. -/
lemma mqSphericalCoeff_def (μ : ℕ) (ε : ℝ) :
    mqSphericalCoeff μ ε =
      (-2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) /
          (((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2))) *
        (2 / (1 + Real.sqrt (4 * ε ^ 2 + 1))) ^ (2 * μ + 1) := rfl

/-- Spherical harmonic Mercer expansion coefficient $c_{\mu,\varepsilon}$ for the inverse
multiquadric (IMQ) radial kernel on $\mathbb{S}^2$. -/
def imqSphericalCoeff (μ : ℕ) (ε : ℝ) : ℝ :=
  (4 * Real.pi / ((μ : ℝ) + 1 / 2)) *
    (2 / (1 + Real.sqrt (4 * ε ^ 2 + 1))) ^ (2 * μ + 1)

/-- Definitional unfolding of `RadialBasis.imqSphericalCoeff`. -/
lemma imqSphericalCoeff_def (μ : ℕ) (ε : ℝ) :
    imqSphericalCoeff μ ε =
      (4 * Real.pi / ((μ : ℝ) + 1 / 2)) *
        (2 / (1 + Real.sqrt (4 * ε ^ 2 + 1))) ^ (2 * μ + 1) := rfl

/-- Spherical harmonic Mercer expansion coefficient $c_{\mu,\varepsilon}$ for the inverse quadratic
(IQ) radial kernel on $\mathbb{S}^2$. -/
def iqSphericalCoeff (μ : ℕ) (ε : ℝ) : ℝ :=
  (4 * Real.pi ^ (3 / 2 : ℝ) * (μ.factorial : ℝ) /
      (Real.Gamma ((μ : ℝ) + 3 / 2) * (1 + 4 * ε ^ 2) ^ (μ + 1))) *
    (₂F₁ ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2)
      (4 * ε ^ 2 / (1 + 4 * ε ^ 2)) : ℝ)

/-- Definitional unfolding of `RadialBasis.iqSphericalCoeff`. -/
lemma iqSphericalCoeff_def (μ : ℕ) (ε : ℝ) :
    iqSphericalCoeff μ ε =
      (4 * Real.pi ^ (3 / 2 : ℝ) * (μ.factorial : ℝ) /
          (Real.Gamma ((μ : ℝ) + 3 / 2) * (1 + 4 * ε ^ 2) ^ (μ + 1))) *
        (₂F₁ ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2)
          (4 * ε ^ 2 / (1 + 4 * ε ^ 2)) : ℝ) := rfl

/-- Spherical harmonic Mercer expansion coefficient $c_{\mu,\varepsilon}$ for the Gaussian (GA)
radial kernel on $\mathbb{S}^2$, continuously extended across its removable singularity at
$\varepsilon = 0$ by $4 \pi^{3/2} / \Gamma(\mu + 3/2)$. -/
def gaSphericalCoeff (μ : ℕ) (ε : ℝ) : ℝ :=
  if ε = 0 then 4 * Real.pi ^ (3 / 2 : ℝ) / Real.Gamma ((μ : ℝ) + 3 / 2)
  else (4 * Real.pi ^ (3 / 2 : ℝ) / ε ^ (2 * μ + 1)) * Real.exp (-2 * ε ^ 2) *
    Real.besselI ((μ : ℝ) + 1 / 2) (2 * ε ^ 2)

/-- Definitional unfolding of `RadialBasis.gaSphericalCoeff`. -/
lemma gaSphericalCoeff_def (μ : ℕ) (ε : ℝ) :
    gaSphericalCoeff μ ε =
      if ε = 0 then 4 * Real.pi ^ (3 / 2 : ℝ) / Real.Gamma ((μ : ℝ) + 3 / 2)
      else (4 * Real.pi ^ (3 / 2 : ℝ) / ε ^ (2 * μ + 1)) * Real.exp (-2 * ε ^ 2) *
        Real.besselI ((μ : ℝ) + 1 / 2) (2 * ε ^ 2) := rfl

@[simp, grind =] theorem gaSphericalCoeff_zero (μ : ℕ) :
    gaSphericalCoeff μ 0 = 4 * Real.pi ^ (3 / 2 : ℝ) / Real.Gamma ((μ : ℝ) + 3 / 2) := by
  simp [gaSphericalCoeff_def]

@[simp, grind =] theorem gaSphericalCoeff_of_ne_zero (μ : ℕ) {ε : ℝ} (hε : ε ≠ 0) :
    gaSphericalCoeff μ ε =
      (4 * Real.pi ^ (3 / 2 : ℝ) / ε ^ (2 * μ + 1)) * Real.exp (-2 * ε ^ 2) *
        Real.besselI ((μ : ℝ) + 1 / 2) (2 * ε ^ 2) := by
  simp [gaSphericalCoeff_def, hε]

/-- Formula for `gaSphericalCoeff μ ε` for strictly positive shape parameter `0 < ε`. -/
theorem gaSphericalCoeff_of_pos (μ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    gaSphericalCoeff μ ε =
      (4 * Real.pi ^ (3 / 2 : ℝ) / ε ^ (2 * μ + 1)) * Real.exp (-2 * ε ^ 2) *
        Real.besselI ((μ : ℝ) + 1 / 2) (2 * ε ^ 2) :=
  gaSphericalCoeff_of_ne_zero μ hε.ne'

@[simp, grind =] theorem mqSphericalCoeff_neg (μ : ℕ) (ε : ℝ) :
    mqSphericalCoeff μ (-ε) = mqSphericalCoeff μ ε := by
  simp [mqSphericalCoeff_def]

@[simp, grind =] theorem imqSphericalCoeff_neg (μ : ℕ) (ε : ℝ) :
    imqSphericalCoeff μ (-ε) = imqSphericalCoeff μ ε := by
  simp [imqSphericalCoeff_def]

@[simp, grind =] theorem iqSphericalCoeff_neg (μ : ℕ) (ε : ℝ) :
    iqSphericalCoeff μ (-ε) = iqSphericalCoeff μ ε := by
  simp [iqSphericalCoeff_def]

/-- Odd sign transformation of `gaSphericalCoeff` away from `ε = 0` caused by the odd power
$\varepsilon^{2\mu + 1}$ in the denominator. -/
theorem gaSphericalCoeff_neg_of_ne_zero (μ : ℕ) {ε : ℝ} (hε : ε ≠ 0) :
    gaSphericalCoeff μ (-ε) = -gaSphericalCoeff μ ε := by
  rw [gaSphericalCoeff_of_ne_zero μ (neg_ne_zero.mpr hε), gaSphericalCoeff_of_ne_zero μ hε,
    Odd.neg_pow ⟨μ, rfl⟩, neg_sq]
  ring

/-! ## Section 2: Strict Signs, Nonvanishing, Continuity, and Removable Singularity at `ε = 0` -/

/-- Strict positivity of `imqSphericalCoeff μ ε` for all degrees `μ : ℕ` and shape parameters
`ε : ℝ`. -/
theorem imqSphericalCoeff_pos (μ : ℕ) (ε : ℝ) : 0 < imqSphericalCoeff μ ε := by
  rw [imqSphericalCoeff_def]
  positivity

/-- Nonvanishing of `imqSphericalCoeff μ ε` for all `μ : ℕ` and `ε : ℝ`. -/
theorem imqSphericalCoeff_ne_zero (μ : ℕ) (ε : ℝ) : imqSphericalCoeff μ ε ≠ 0 :=
  (imqSphericalCoeff_pos μ ε).ne'

/-- Positivity of the ascending Pochhammer evaluation `(ascPochhammer ℝ n).eval a` when `0 < a`. -/
theorem ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

/-- Power-series expansion of `₂F₁ (μ + 1) (μ + 1) (2μ + 2) z` for `|z| < 1`. -/
theorem hasSum_iqHypergeometric (μ : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum
      (fun j : ℕ ↦
        ((j.factorial : ℝ)⁻¹ * (ascPochhammer ℝ j).eval ((μ : ℝ) + 1) *
            (ascPochhammer ℝ j).eval ((μ : ℝ) + 1) *
            ((ascPochhammer ℝ j).eval (2 * (μ : ℝ) + 2))⁻¹) * z ^ j)
      (₂F₁ ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2) z : ℝ) := by
  let p := ordinaryHypergeometricSeries ℝ ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2)
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ
    ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2)
  have hmem : z ∈ Metric.eball (0 : ℝ) p.radius :=
    Metric.eball_subset_eball hrad (by
      simpa only [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
        ENNReal.ofReal_lt_one] using hz)
  refine (p.hasSum hmem).congr_fun fun j ↦ ?_
  simpa only [smul_eq_mul] using
    (ordinaryHypergeometricSeries_apply_eq ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2) z j).symm

/-- The inverse quadratic hypergeometric argument `4 * ε ^ 2 / (1 + 4 * ε ^ 2)` always lies in
`[0, 1)`. -/
theorem iqArg_mem_Ico (ε : ℝ) :
    4 * ε ^ 2 / (1 + 4 * ε ^ 2) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

private lemma one_le_iqHypergeometric (μ : ℕ) (ε : ℝ) :
    1 ≤ (₂F₁ ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2)
      (4 * ε ^ 2 / (1 + 4 * ε ^ 2)) : ℝ) := by
  rcases iqArg_mem_Ico ε with ⟨hz0, hz1⟩
  have hsum := hasSum_iqHypergeometric μ (by rwa [abs_of_nonneg hz0])
  have hnn (j : ℕ) : 0 ≤ ((j.factorial : ℝ)⁻¹ * (ascPochhammer ℝ j).eval ((μ : ℝ) + 1) *
      (ascPochhammer ℝ j).eval ((μ : ℝ) + 1) *
      ((ascPochhammer ℝ j).eval (2 * (μ : ℝ) + 2))⁻¹) *
      (4 * ε ^ 2 / (1 + 4 * ε ^ 2)) ^ j := by
    have ha := ascPochhammer_eval_pos_of_pos (by positivity : (0 : ℝ) < (μ : ℝ) + 1) j
    have hc := ascPochhammer_eval_pos_of_pos (by positivity : (0 : ℝ) < 2 * (μ : ℝ) + 2) j
    positivity
  simpa using le_hasSum hsum 0 fun j _ ↦ hnn j

/-- Strict positivity of `iqSphericalCoeff μ ε` for all degrees `μ : ℕ` and shape parameters
`ε : ℝ`. -/
theorem iqSphericalCoeff_pos (μ : ℕ) (ε : ℝ) : 0 < iqSphericalCoeff μ ε := by
  rw [iqSphericalCoeff_def]
  have hG : 0 < Real.Gamma ((μ : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hF : 0 < (₂F₁ ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2)
      (4 * ε ^ 2 / (1 + 4 * ε ^ 2)) : ℝ) :=
    zero_lt_one.trans_le (one_le_iqHypergeometric μ ε)
  positivity

/-- Nonvanishing of `iqSphericalCoeff μ ε` for all `μ : ℕ` and `ε : ℝ`. -/
theorem iqSphericalCoeff_ne_zero (μ : ℕ) (ε : ℝ) : iqSphericalCoeff μ ε ≠ 0 :=
  (iqSphericalCoeff_pos μ ε).ne'

/-- Strict positivity of `gaSphericalCoeff μ ε` for all degrees `μ : ℕ` and nonnegative shape
parameters `0 ≤ ε`. -/
theorem gaSphericalCoeff_pos (μ : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 < gaSphericalCoeff μ ε := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · rw [gaSphericalCoeff_zero]
    have hG : 0 < Real.Gamma ((μ : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · rw [gaSphericalCoeff_of_pos μ hpos]
    have hI : 0 < Real.besselI ((μ : ℝ) + 1 / 2) (2 * ε ^ 2) :=
      Real.besselI_pos (by linarith [μ.cast_nonneg (α := ℝ)]) (by positivity)
    positivity

/-- Strict negativity of `gaSphericalCoeff μ ε` when `ε < 0`. -/
theorem gaSphericalCoeff_neg_of_neg (μ : ℕ) {ε : ℝ} (hε : ε < 0) :
    gaSphericalCoeff μ ε < 0 := by
  have hpos := gaSphericalCoeff_pos μ (neg_pos.mpr hε).le
  rwa [gaSphericalCoeff_neg_of_ne_zero μ hε.ne, neg_pos] at hpos

/-- Absolute-value symmetry `|gaSphericalCoeff μ ε| = gaSphericalCoeff μ |ε|` for all `ε : ℝ`. -/
theorem abs_gaSphericalCoeff (μ : ℕ) (ε : ℝ) :
    |gaSphericalCoeff μ ε| = gaSphericalCoeff μ |ε| := by
  rcases le_or_gt 0 ε with hε | hε
  · rw [abs_of_nonneg hε, abs_of_pos (gaSphericalCoeff_pos μ hε)]
  · rw [abs_of_neg hε, abs_of_neg (gaSphericalCoeff_neg_of_neg μ hε),
      gaSphericalCoeff_neg_of_ne_zero μ hε.ne]

/-- Nonvanishing of `gaSphericalCoeff μ ε` for all `μ : ℕ` and `ε : ℝ`. -/
theorem gaSphericalCoeff_ne_zero (μ : ℕ) (ε : ℝ) : gaSphericalCoeff μ ε ≠ 0 := by
  rcases le_or_gt 0 ε with hε | hε
  · exact (gaSphericalCoeff_pos μ hε).ne'
  · exact (gaSphericalCoeff_neg_of_neg μ hε).ne

/-- Strict positivity of the degree-`0` multiquadric coefficient `mqSphericalCoeff 0 ε` for all
`ε : ℝ`. -/
theorem mqSphericalCoeff_zero_pos (ε : ℝ) : 0 < mqSphericalCoeff 0 ε := by
  rw [mqSphericalCoeff_def]
  have hq : -2 * Real.pi * (2 * ε ^ 2 + 1 + (((0 : ℕ) : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) /
      ((((0 : ℕ) : ℝ) + 3 / 2) * (((0 : ℕ) : ℝ) + 1 / 2) * (((0 : ℕ) : ℝ) - 1 / 2)) =
      (16 / 3 : ℝ) * (Real.pi * (2 * ε ^ 2 + 1 + (1 / 2 : ℝ) * Real.sqrt (1 + 4 * ε ^ 2))) := by
    norm_num; ring
  rw [hq]
  positivity

/-- Strict negativity of `mqSphericalCoeff μ ε` for all degrees `1 ≤ μ` and all `ε : ℝ`. -/
theorem mqSphericalCoeff_neg_of_one_le {μ : ℕ} (hμ : 1 ≤ μ) (ε : ℝ) :
    mqSphericalCoeff μ ε < 0 := by
  rw [mqSphericalCoeff_def]
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hden : 0 < ((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2) :=
    mul_pos (by positivity) (by linarith)
  have hnum_pos :
      0 < 2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) := by
    positivity
  have hnum :
      -2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) < 0 := by
    linarith
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum hden) (by positivity)

/-- Nonvanishing of `mqSphericalCoeff μ ε` for all `μ : ℕ` and `ε : ℝ`. -/
theorem mqSphericalCoeff_ne_zero (μ : ℕ) (ε : ℝ) : mqSphericalCoeff μ ε ≠ 0 := by
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · exact (mqSphericalCoeff_zero_pos ε).ne'
  · exact (mqSphericalCoeff_neg_of_one_le hμ ε).ne

/-- Explicit flat-limit value of `mqSphericalCoeff μ` at `ε = 0`. -/
@[simp, grind =] theorem mqSphericalCoeff_zero_right (μ : ℕ) :
    mqSphericalCoeff μ 0 =
      -2 * Real.pi / (((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2)) := by
  rw [mqSphericalCoeff_def]
  have h1 : (μ : ℝ) + 3 / 2 ≠ 0 := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero,
    Real.sqrt_one, mul_one]
  rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num, one_pow, mul_one,
    show (1 : ℝ) + ((μ : ℝ) + 1 / 2) = (μ : ℝ) + 3 / 2 by ring]
  field_simp [h1]

/-- Explicit flat-limit value of `imqSphericalCoeff μ` at `ε = 0`. -/
@[simp, grind =] theorem imqSphericalCoeff_zero_right (μ : ℕ) :
    imqSphericalCoeff μ 0 = 4 * Real.pi / ((μ : ℝ) + 1 / 2) := by
  rw [imqSphericalCoeff_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    Real.sqrt_one]
  rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num, one_pow, mul_one]

/-- Explicit flat-limit value of `iqSphericalCoeff μ` at `ε = 0`. -/
@[simp, grind =] theorem iqSphericalCoeff_zero_right (μ : ℕ) :
    iqSphericalCoeff μ 0 =
      4 * Real.pi ^ (3 / 2 : ℝ) * (μ.factorial : ℝ) / Real.Gamma ((μ : ℝ) + 3 / 2) := by
  rw [iqSphericalCoeff_def]
  simp

/-- Factorial closed form of `Real.Gamma ((μ : ℝ) + 3 / 2)`. -/
theorem gamma_nat_add_three_halves_eq (μ : ℕ) :
    Real.Gamma ((μ : ℝ) + 3 / 2) =
      ((2 * μ + 1).factorial : ℝ) * Real.sqrt Real.pi / (2 * 4 ^ μ * (μ.factorial : ℝ)) := by
  have h1 := Real.Gamma_nat_add_half_eq_factorial (μ + 1)
  rw [show ((μ + 1 : ℕ) : ℝ) + 1 / 2 = (μ : ℝ) + 3 / 2 by push_cast; ring] at h1
  rw [h1, show 2 * (μ + 1) = (2 * μ + 1) + 1 by omega, Nat.factorial_succ,
    Nat.factorial_succ μ, pow_succ]
  have hpos : ((μ : ℝ) + 1) ≠ 0 := by positivity
  have hmf : (μ.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ μ ≠ 0 := by positivity
  push_cast
  field_simp [hpos, hmf, h4]
  ring_nf

/-- Factorial closed form of the Gaussian flat-limit value `gaSphericalCoeff μ 0`. -/
theorem gaSphericalCoeff_zero_eq_factorial (μ : ℕ) :
    gaSphericalCoeff μ 0 =
      8 * Real.pi * 4 ^ μ * (μ.factorial : ℝ) / ((2 * μ + 1).factorial : ℝ) := by
  rw [gaSphericalCoeff_zero, gamma_nat_add_three_halves_eq μ,
    show Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]]
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hf : ((2 * μ + 1).factorial : ℝ) ≠ 0 := by positivity
  have hmf : (μ.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ μ ≠ 0 := by positivity
  field_simp [hsp, hf, hmf, h4]
  norm_num

/-- Factorial closed form of the inverse quadratic flat-limit value `iqSphericalCoeff μ 0`. -/
theorem iqSphericalCoeff_zero_right_eq_factorial (μ : ℕ) :
    iqSphericalCoeff μ 0 =
      8 * Real.pi * 4 ^ μ * (μ.factorial : ℝ) ^ 2 / ((2 * μ + 1).factorial : ℝ) := by
  rw [iqSphericalCoeff_zero_right, mul_div_right_comm, ← gaSphericalCoeff_zero,
    gaSphericalCoeff_zero_eq_factorial]
  ring

/-- Global continuity of `ε ↦ mqSphericalCoeff μ ε` on `ℝ`. -/
theorem continuous_mqSphericalCoeff (μ : ℕ) : Continuous (mqSphericalCoeff μ) := by
  rw [show mqSphericalCoeff μ = fun ε : ℝ ↦
      (-2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) /
          (((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2))) *
        (2 / (1 + Real.sqrt (4 * ε ^ 2 + 1))) ^ (2 * μ + 1) from
    funext (mqSphericalCoeff_def μ)]
  refine ((by fun_prop : Continuous _).div_const _).mul
    ((continuous_const.div (by fun_prop) fun _ ↦ by positivity).pow _)

/-- Continuity of `mqSphericalCoeff μ` at `ε = 0`. -/
theorem continuousAt_mqSphericalCoeff_zero (μ : ℕ) : ContinuousAt (mqSphericalCoeff μ) 0 :=
  (continuous_mqSphericalCoeff μ).continuousAt

/-- Global continuity of `ε ↦ imqSphericalCoeff μ ε` on `ℝ`. -/
theorem continuous_imqSphericalCoeff (μ : ℕ) : Continuous (imqSphericalCoeff μ) := by
  rw [show imqSphericalCoeff μ = fun ε : ℝ ↦
      (4 * Real.pi / ((μ : ℝ) + 1 / 2)) *
        (2 / (1 + Real.sqrt (4 * ε ^ 2 + 1))) ^ (2 * μ + 1) from
    funext (imqSphericalCoeff_def μ)]
  refine continuous_const.mul ((continuous_const.div (by fun_prop) fun _ ↦ by positivity).pow _)

/-- Continuity of `imqSphericalCoeff μ` at `ε = 0`. -/
theorem continuousAt_imqSphericalCoeff_zero (μ : ℕ) : ContinuousAt (imqSphericalCoeff μ) 0 :=
  (continuous_imqSphericalCoeff μ).continuousAt

/-- Global continuity of `ε ↦ iqSphericalCoeff μ ε` on `ℝ`. -/
theorem continuous_iqSphericalCoeff (μ : ℕ) : Continuous (iqSphericalCoeff μ) := by
  rw [show iqSphericalCoeff μ = fun ε : ℝ ↦
      (4 * Real.pi ^ (3 / 2 : ℝ) * (μ.factorial : ℝ) /
          (Real.Gamma ((μ : ℝ) + 3 / 2) * (1 + 4 * ε ^ 2) ^ (μ + 1))) *
        (₂F₁ ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2)
          (4 * ε ^ 2 / (1 + 4 * ε ^ 2)) : ℝ) from
    funext (iqSphericalCoeff_def μ)]
  have hG : Real.Gamma ((μ : ℝ) + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpre : Continuous (fun ε : ℝ ↦
      4 * Real.pi ^ (3 / 2 : ℝ) * (μ.factorial : ℝ) /
        (Real.Gamma ((μ : ℝ) + 3 / 2) * (1 + 4 * ε ^ 2) ^ (μ + 1))) :=
    continuous_const.div (continuous_const.mul (by fun_prop)) fun _ ↦
      mul_ne_zero hG (by positivity)
  have harg : Continuous (fun ε : ℝ ↦ 4 * ε ^ 2 / (1 + 4 * ε ^ 2)) :=
    (by fun_prop : Continuous fun ε : ℝ ↦ 4 * ε ^ 2).div (by fun_prop) fun _ ↦ by positivity
  have hball : ∀ ε : ℝ, 4 * ε ^ 2 / (1 + 4 * ε ^ 2) ∈ Metric.ball (0 : ℝ) 1 := fun ε ↦ by
    rcases iqArg_mem_Ico ε with ⟨hz0, hz1⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hz0]
    exact hz1
  have hF : ContinuousOn
      (₂F₁ ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2) : ℝ → ℝ) (Metric.ball 0 1) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ
      ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2)).continuousOn
  exact hpre.mul (hF.comp_continuous harg hball)

/-- Continuity of `iqSphericalCoeff μ` at `ε = 0`. -/
theorem continuousAt_iqSphericalCoeff_zero (μ : ℕ) : ContinuousAt (iqSphericalCoeff μ) 0 :=
  (continuous_iqSphericalCoeff μ).continuousAt

/-- Removable-singularity flat limit of `gaSphericalCoeff μ` as $\varepsilon \to 0^+$:
`gaSphericalCoeff μ ε → 4 * π ^ (3 / 2) / Γ(μ + 3 / 2) = gaSphericalCoeff μ 0`. -/
theorem tendsto_gaSphericalCoeff_nhdsGT_zero (μ : ℕ) :
    Tendsto (gaSphericalCoeff μ) (𝓝[>] 0) (𝓝 (gaSphericalCoeff μ 0)) := by
  let ν : ℝ := (μ : ℝ) + 1 / 2
  have hsq : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((by fun_prop : Continuous fun ε : ℝ ↦ 2 * ε ^ 2).tendsto' 0 0 (by norm_num)).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ mul_pos two_pos (sq_pos_of_pos hε))
  have hbessel := (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero ν).comp hsq
  have hexp : Tendsto (fun ε : ℝ ↦ 4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (-2 * ε ^ 2))
      (𝓝[>] 0) (𝓝 (4 * Real.pi ^ (3 / 2 : ℝ))) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦
      4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (-2 * ε ^ 2)).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  have hprod := hexp.mul hbessel
  rw [gaSphericalCoeff_zero, div_eq_mul_inv,
    show (μ : ℝ) + 3 / 2 = ν + 1 by dsimp [ν]; ring]
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only [Function.comp_apply]
  have hpow_eq : (2 * ε ^ 2 / 2) ^ (-ν) = (ε ^ (2 * μ + 1))⁻¹ := by
    rw [show 2 * ε ^ 2 / 2 = ε ^ 2 by ring, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
      show ((2 : ℕ) : ℝ) * -ν = -(((2 * μ + 1 : ℕ) : ℝ)) by dsimp [ν]; push_cast; ring,
      Real.rpow_neg hε.le, Real.rpow_natCast]
  rw [gaSphericalCoeff_of_pos μ hε, hpow_eq]
  dsimp only [ν]
  ring

/-- Right-hand continuity of `gaSphericalCoeff μ` on `[0, ∞)` at `ε = 0`. -/
theorem continuousWithinAt_gaSphericalCoeff_Ici_zero (μ : ℕ) :
    ContinuousWithinAt (gaSphericalCoeff μ) (Set.Ici 0) 0 :=
  continuousWithinAt_Ioi_iff_Ici.mp (tendsto_gaSphericalCoeff_nhdsGT_zero μ)

/-- Continuity of `gaSphericalCoeff μ` on the entire nonnegative shape-parameter ray `[0, ∞)`. -/
theorem continuousOn_gaSphericalCoeff_Ici (μ : ℕ) :
    ContinuousOn (gaSphericalCoeff μ) (Set.Ici 0) := by
  intro ε hε
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hε) with rfl | hpos
  · exact continuousWithinAt_gaSphericalCoeff_Ici_zero μ
  · have hcont : ContinuousAt
        (fun t : ℝ ↦ (4 * Real.pi ^ (3 / 2 : ℝ) / t ^ (2 * μ + 1)) * Real.exp (-2 * t ^ 2) *
          Real.besselI ((μ : ℝ) + 1 / 2) (2 * t ^ 2)) ε := by
      have hb : ContinuousAt (fun t : ℝ ↦ Real.besselI ((μ : ℝ) + 1 / 2) (2 * t ^ 2)) ε :=
        (Real.continuousAt_besselI (Or.inl (by positivity : 2 * ε ^ 2 ≠ 0))).comp
          (f := fun t : ℝ ↦ ((μ : ℝ) + 1 / 2, 2 * t ^ 2)) (by fun_prop : Continuous _).continuousAt
      exact (((continuousAt_const.div ((continuous_pow _).continuousAt) (by positivity)).mul
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-2 * t ^ 2)).continuousAt)).mul hb)
    exact (hcont.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioi 0, Ioi_mem_nhds hpos, fun t ht ↦
        (gaSphericalCoeff_of_pos μ ht).symm⟩)).continuousWithinAt

/-- Global continuity of the even extension `ε ↦ gaSphericalCoeff μ |ε|` on `ℝ` (and in particular
at `ε = 0`). -/
theorem continuous_gaSphericalCoeff_abs (μ : ℕ) :
    Continuous (fun ε : ℝ ↦ gaSphericalCoeff μ |ε|) :=
  (continuousOn_gaSphericalCoeff_Ici μ).comp_continuous continuous_abs fun ε ↦ abs_nonneg ε

/-- Continuity of `ε ↦ gaSphericalCoeff μ |ε|` at `ε = 0`. -/
theorem continuousAt_gaSphericalCoeff_abs_zero (μ : ℕ) :
    ContinuousAt (fun ε : ℝ ↦ gaSphericalCoeff μ |ε|) 0 :=
  (continuous_gaSphericalCoeff_abs μ).continuousAt

end RadialBasis


end

end Papers.arxiv_2001_04557
