module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# FSO Link Definitions for Cooperative Satellite-UAV Communications

Defines the 3D spherical-cone shell geometry, homogeneous Poisson point process (HPPP) count PMF,
Matérn hard-core point process type-II intensity and retention rule, S-CH squared-distance support
and density, Meijer-$G$ channel-gain and SNR CDFs, Chebyshev–Gauss quadrature, high-SNR asymptotics,
and diversity order from Sections II-A and III of `arXiv:2010.12875v2`.

## Main declarations

* `sphericalConeShell`, `sphericalConeShellVolume`, `hpppCountPMF`, `maternHardCoreIntensity`,
  `maternTypeIIRetain`: 3D spherical-cone shell geometry, HPPP count PMF, and Matérn type-II
  thinning intensity and retention rule (Section II-A, Eqs. (1)–(2)).
* `fsoAxisDistance`, `fsoMinDist`, `fsoMaxDist`, `fsoTrueMaxDistSq`, `fsoTau1`, `fsoTau2`,
  `fsoDistSqPDF`, `fsoDistSqPDFTrue`: S-CH squared-distance support bounds and density
  (Section II-A, Lemma 2, Eq. (8), and Appendix II, Eqs. (52)–(58)).
* `pointingErrorPDF`, `fsoSnrScale`, `fsoMeijerG3124Kernel`, `fsoMeijerG3124`,
  `fsoAsympKernelSum`, `fsoChannelGainCDF`, `fsoCondSnrCDF`, `fsoSnrCDFExact`, `fsoSnrCDFWritten`,
  `fsoSnrCDFApprox`, `fsoCovProbExact`, `fsoCovProbApprox`, `fsoAsympCovProb`, `diversityOrder`:
  FSO link pointing-error PDF, Meijer-$G$ CDFs, Chebyshev–Gauss quadrature, high-SNR asymptotics,
  and diversity order (Sections II-A & III, Lemma 1, Theorems 1–2, Corollary 1,
  Eqs. (4)–(11), (17)–(19)).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Papers.arxiv_2010_12875

/-! ### 1. 3D Spherical-Cone Geometry and Matérn Hard-Core Point Process Intensity -/

/-- Three-dimensional annular spherical-cone region $\mathcal{V} \subset \mathbb{R}^3$ obtained by
subtracting a concentric sphere-cone of radius $R$ from one of radius $R + H_{\rm U}$, both with
apex at the origin, symmetry axis along the third coordinate axis, and half-angle $\xi_0$. -/
def sphericalConeShell (R H_U ξ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + H_U ∧ ‖x‖ * Real.cos ξ₀ ≤ x 2}

/-- Definitional unfolding of `sphericalConeShell`. -/
theorem sphericalConeShell_def (R H_U ξ₀ : ℝ) :
    sphericalConeShell R H_U ξ₀ =
      {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + H_U ∧ ‖x‖ * Real.cos ξ₀ ≤ x 2} := by rfl

/-- Membership characterization for `sphericalConeShell`. -/
@[simp, grind =]
theorem mem_sphericalConeShell_iff (R H_U ξ₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ sphericalConeShell R H_U ξ₀ ↔
      R ≤ ‖x‖ ∧ ‖x‖ ≤ R + H_U ∧ ‖x‖ * Real.cos ξ₀ ≤ x 2 := by rfl

/-- Volume $V = \frac{2\pi}{3}(1 - \cos\xi_0)[(R + H_{\rm U})^3 - R^3]$ of the annular
spherical-cone space $\mathcal{V}$ (Section II-A, `single.tex:194`). -/
def sphericalConeShellVolume (R H_U ξ₀ : ℝ) : ℝ :=
  (2 * Real.pi / 3) * (1 - Real.cos ξ₀) * ((R + H_U) ^ 3 - R ^ 3)

/-- Definitional unfolding of `sphericalConeShellVolume`. -/
theorem sphericalConeShellVolume_def (R H_U ξ₀ : ℝ) :
    sphericalConeShellVolume R H_U ξ₀ =
      (2 * Real.pi / 3) * (1 - Real.cos ξ₀) * ((R + H_U) ^ 3 - R ^ 3) := by rfl

/-- Poisson probability mass function $\Pr\{N_{\rm P} = n\} = \frac{(\lambda_{\rm P} V)^n}{n!}
\exp(-\lambda_{\rm P} V)$ for the candidate homogeneous Poisson point process in $\mathcal{V}$
(Section II-A, Eq. (1)). -/
def hpppCountPMF (lam V : ℝ) (n : ℕ) : ℝ :=
  (lam * V) ^ n / (n.factorial : ℝ) * Real.exp (-lam * V)

/-- Definitional unfolding of `hpppCountPMF`. -/
theorem hpppCountPMF_def (lam V : ℝ) (n : ℕ) :
    hpppCountPMF lam V n = (lam * V) ^ n / (n.factorial : ℝ) * Real.exp (-lam * V) := by rfl

/-- Retained intensity $\lambda_{\rm CH} = \frac{1 - \exp(-\frac{4}{3}\pi D_{\min}^3
\lambda_{\rm P})}{\frac{4}{3}\pi D_{\min}^3}$ of a 3D Matérn hard-core point process type-II
thinned from a homogeneous Poisson point process of intensity $\lambda_{\rm P}$ with hard-core
radius $D_{\min}$ (Section II-A, Eq. (2)). -/
def maternHardCoreIntensity (lam_P D_min : ℝ) : ℝ :=
  (1 - Real.exp (-(4 / 3) * Real.pi * D_min ^ 3 * lam_P)) /
    ((4 / 3) * Real.pi * D_min ^ 3)

/-- Definitional unfolding of `maternHardCoreIntensity`. -/
theorem maternHardCoreIntensity_def (lam_P D_min : ℝ) :
    maternHardCoreIntensity lam_P D_min =
      (1 - Real.exp (-(4 / 3) * Real.pi * D_min ^ 3 * lam_P)) /
        ((4 / 3) * Real.pi * D_min ^ 3) := by rfl

/-- Concrete Matérn hard-core point process type-II retention predicate: candidate point `i` with
position `(cfg i).1 ∈ ℝ³` and mark `(cfg i).2 ∈ ℝ` is retained iff it has strictly smaller mark
than every other candidate point within Euclidean distance `D_min` (Section II-A,
`single.tex:185`). -/
def maternTypeIIRetain (D_min : ℝ) {ι : Type*}
    (cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ) (i : ι) : Prop :=
  ∀ j : ι, j ≠ i → dist (cfg i).1 (cfg j).1 < D_min → (cfg i).2 < (cfg j).2

/-- Definitional unfolding of `maternTypeIIRetain`. -/
theorem maternTypeIIRetain_def (D_min : ℝ) {ι : Type*}
    (cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ) (i : ι) :
    maternTypeIIRetain D_min cfg i =
      (∀ j : ι, j ≠ i → dist (cfg i).1 (cfg j).1 < D_min → (cfg i).2 < (cfg j).2) := by rfl

/-- Unfolding of `maternTypeIIRetain`. -/
@[simp, grind =]
theorem maternTypeIIRetain_iff (D_min : ℝ) {ι : Type*}
    (cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ) (i : ι) :
    maternTypeIIRetain D_min cfg i ↔
      ∀ j : ι, j ≠ i → dist (cfg i).1 (cfg j).1 < D_min → (cfg i).2 < (cfg j).2 := by rfl

/-! ### 2. S-CH Squared-Distance Geometry and Density (Lemma 2, Appendix II) -/

/-- Distance $L = H_{\rm S} + H_{\rm U} + R$ from the coordinate origin $O$ to the satellite
$S$ (Lemma 2, Eq. (8)). -/
def fsoAxisDistance (R H_U H_S : ℝ) : ℝ :=
  H_S + H_U + R

/-- Definitional unfolding of `fsoAxisDistance`. -/
@[simp, grind =]
theorem fsoAxisDistance_def (R H_U H_S : ℝ) :
    fsoAxisDistance R H_U H_S = H_S + H_U + R := by rfl

/-- Minimum S-CH Euclidean distance $d_{\min} = H_{\rm S}$ (Lemma 2, Eq. (8)). -/
def fsoMinDist (H_S : ℝ) : ℝ :=
  H_S

/-- Definitional unfolding of `fsoMinDist`. -/
@[simp, grind =]
theorem fsoMinDist_def (H_S : ℝ) : fsoMinDist H_S = H_S := by rfl

/-- Maximum S-CH Euclidean distance
$d_{\max} = \sqrt{(R + H_{\rm U})^2 + L^2 - 2(R + H_{\rm U})L\cos\xi_0}$ (Lemma 2, Eq. (8)). -/
def fsoMaxDist (R H_U H_S ξ₀ : ℝ) : ℝ :=
  let L := fsoAxisDistance R H_U H_S
  Real.sqrt ((R + H_U) ^ 2 + L ^ 2 - 2 * (R + H_U) * L * Real.cos ξ₀)

/-- Definitional unfolding of `fsoMaxDist`. -/
theorem fsoMaxDist_def (R H_U H_S ξ₀ : ℝ) :
    fsoMaxDist R H_U H_S ξ₀ =
      Real.sqrt ((R + H_U) ^ 2 + (fsoAxisDistance R H_U H_S) ^ 2 -
        2 * (R + H_U) * (fsoAxisDistance R H_U H_S) * Real.cos ξ₀) := by rfl

/-- Lower radial integration limit $\tau_1(x) = \max\{R, L - \sqrt{x}\}$ for fixed squared
distance $d_k^2 = x$ (Lemma 2, Eq. (8), and Appendix II, Eq. (56)). -/
def fsoTau1 (R H_U H_S x : ℝ) : ℝ :=
  max R (fsoAxisDistance R H_U H_S - Real.sqrt x)

/-- Definitional unfolding of `fsoTau1`. -/
theorem fsoTau1_def (R H_U H_S x : ℝ) :
    fsoTau1 R H_U H_S x = max R (fsoAxisDistance R H_U H_S - Real.sqrt x) := by rfl

/-- Upper radial integration limit
$\tau_2(x) = \min\{R + H_{\rm U}, L\cos\xi_0 - \sqrt{x - L^2\sin^2\xi_0}\}$ for fixed squared
distance $d_k^2 = x$ (Lemma 2, Eq. (8), and Appendix II, Eq. (57)). -/
def fsoTau2 (R H_U H_S ξ₀ x : ℝ) : ℝ :=
  let L := fsoAxisDistance R H_U H_S
  min (R + H_U) (L * Real.cos ξ₀ - Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2))

/-- Definitional unfolding of `fsoTau2`. -/
theorem fsoTau2_def (R H_U H_S ξ₀ x : ℝ) :
    fsoTau2 R H_U H_S ξ₀ x =
      min (R + H_U) (fsoAxisDistance R H_U H_S * Real.cos ξ₀ -
        Real.sqrt (x - (fsoAxisDistance R H_U H_S) ^ 2 * Real.sin ξ₀ ^ 2)) := by rfl

/-- Probability density function $f_{d_k^2}(x) = \frac{\pi}{2VL}[\tau_2^2(x) - \tau_1^2(x)]$
of the squared S-CH distance $d_k^2$ on $[d_{\min}^2, d_{\max}^2]$ and $0$ outside
(Lemma 2, Eq. (8)). -/
def fsoDistSqPDF (R H_U H_S ξ₀ x : ℝ) : ℝ :=
  if (fsoMinDist H_S) ^ 2 ≤ x ∧ x ≤ (fsoMaxDist R H_U H_S ξ₀) ^ 2 then
    Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
      ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2)
  else 0

/-- Definitional unfolding of `fsoDistSqPDF`. -/
theorem fsoDistSqPDF_def (R H_U H_S ξ₀ x : ℝ) :
    fsoDistSqPDF R H_U H_S ξ₀ x =
      if (fsoMinDist H_S) ^ 2 ≤ x ∧ x ≤ (fsoMaxDist R H_U H_S ξ₀) ^ 2 then
        Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
          ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2)
      else 0 := by rfl

/-- Evaluation of `fsoDistSqPDF` inside the support $[d_{\min}^2, d_{\max}^2]$. -/
theorem fsoDistSqPDF_of_mem {R H_U H_S ξ₀ x : ℝ}
    (hx₁ : (fsoMinDist H_S) ^ 2 ≤ x) (hx₂ : x ≤ (fsoMaxDist R H_U H_S ξ₀) ^ 2) :
    fsoDistSqPDF R H_U H_S ξ₀ x =
      Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
        ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2) :=
  ite_eq_left_iff.mpr fun h ↦ (h ⟨hx₁, hx₂⟩).elim

/-- True inner-rim maximum squared S-CH distance $d_{\max,\mathrm{true}}^2 = R^2 + L^2 -
2RL\cos\xi_0$ when $R + H_{\rm U} \le L\cos\xi_0$ (repaired Lemma 2, Eq. (8), and
Appendix II, Eq. (52)). -/
def fsoTrueMaxDistSq (R H_U H_S ξ₀ : ℝ) : ℝ :=
  let L := fsoAxisDistance R H_U H_S
  R ^ 2 + L ^ 2 - 2 * R * L * Real.cos ξ₀

/-- Definitional unfolding of `fsoTrueMaxDistSq`. -/
@[simp, grind =]
theorem fsoTrueMaxDistSq_def (R H_U H_S ξ₀ : ℝ) :
    fsoTrueMaxDistSq R H_U H_S ξ₀ =
      R ^ 2 + (fsoAxisDistance R H_U H_S) ^ 2 -
        2 * R * fsoAxisDistance R H_U H_S * Real.cos ξ₀ := by rfl

/-- Repaired S-CH squared-distance PDF supported on the true geometric interval
$[H_{\rm S}^2, R^2 + L^2 - 2RL\cos\xi_0]$ when $R + H_{\rm U} \le L\cos\xi_0$. -/
def fsoDistSqPDFTrue (R H_U H_S ξ₀ x : ℝ) : ℝ :=
  if (fsoMinDist H_S) ^ 2 ≤ x ∧ x ≤ fsoTrueMaxDistSq R H_U H_S ξ₀ then
    Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
      ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2)
  else 0

/-- Definitional unfolding of `fsoDistSqPDFTrue`. -/
theorem fsoDistSqPDFTrue_def (R H_U H_S ξ₀ x : ℝ) :
    fsoDistSqPDFTrue R H_U H_S ξ₀ x =
      if (fsoMinDist H_S) ^ 2 ≤ x ∧ x ≤ fsoTrueMaxDistSq R H_U H_S ξ₀ then
        Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
          ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2)
      else 0 := by rfl

/-- Evaluation of `fsoDistSqPDFTrue` on $[H_{\rm S}^2, R^2 + L^2 - 2RL\cos\xi_0]$. -/
theorem fsoDistSqPDFTrue_of_mem {R H_U H_S ξ₀ x : ℝ}
    (hx₁ : (fsoMinDist H_S) ^ 2 ≤ x) (hx₂ : x ≤ fsoTrueMaxDistSq R H_U H_S ξ₀) :
    fsoDistSqPDFTrue R H_U H_S ξ₀ x =
      Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
        ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2) :=
  ite_eq_left_iff.mpr fun h ↦ (h ⟨hx₁, hx₂⟩).elim

/-! ### 3. FSO Link Meijer-$G$ Functions, CDFs, Quadrature, and Asymptotics (Sections II-A & III) -/

/-- Pointing-error attenuation PDF $f_{h_p}(y) = \frac{\omega^2}{A_0^{\omega^2}}
y^{\omega^2 - 1}$ on $(0, A_0)$ and $0$ outside (Section II-A, `single.tex:206`). -/
def pointingErrorPDF (A_0 ω y : ℝ) : ℝ :=
  if 0 < y ∧ y < A_0 then (ω ^ 2 / A_0 ^ (ω ^ 2)) * y ^ (ω ^ 2 - 1) else 0

/-- Definitional unfolding of `pointingErrorPDF`. -/
theorem pointingErrorPDF_def (A_0 ω y : ℝ) :
    pointingErrorPDF A_0 ω y =
      if 0 < y ∧ y < A_0 then (ω ^ 2 / A_0 ^ (ω ^ 2)) * y ^ (ω ^ 2 - 1) else 0 := by rfl

/-- Evaluation of `pointingErrorPDF` on $(0, A_0)$. -/
@[simp, grind =]
theorem pointingErrorPDF_of_mem {A_0 ω y : ℝ} (hy₀ : 0 < y) (hyA : y < A_0) :
    pointingErrorPDF A_0 ω y = (ω ^ 2 / A_0 ^ (ω ^ 2)) * y ^ (ω ^ 2 - 1) :=
  ite_eq_left_iff.mpr fun h ↦ (h ⟨hy₀, hyA⟩).elim

/-- FSO SNR scaling factor
$\Xi = \frac{\alpha\beta(4\pi)^2\sqrt{N_{\rm F}}}{A_0 h_l \eta \lambda^2 P_{\rm S} G_{\rm S}
G_{\rm R}}$ (Lemma 1, Eq. (6)). -/
def fsoSnrScale (P_S η G_S G_R lam N_F A_0 h_l α β : ℝ) : ℝ :=
  α * β * (4 * Real.pi) ^ 2 * Real.sqrt N_F /
    (A_0 * h_l * η * lam ^ 2 * P_S * G_S * G_R)

/-- Definitional unfolding of `fsoSnrScale`. -/
theorem fsoSnrScale_def (P_S η G_S G_R lam N_F A_0 h_l α β : ℝ) :
    fsoSnrScale P_S η G_S G_R lam N_F A_0 h_l α β =
      α * β * (4 * Real.pi) ^ 2 * Real.sqrt N_F /
        (A_0 * h_l * η * lam ^ 2 * P_S * G_S * G_R) := by rfl

/-- Mellin–Barnes integrand kernel
$\frac{\Gamma(\omega^2 + s)\Gamma(\alpha + s)\Gamma(\beta + s)\Gamma(-s)}{\Gamma(\omega^2 + 1 + s)
\Gamma(1 - s)}$ for the exact FSO CDF Meijer-$G$ function
$G_{2,4}^{3,1}\!\left(z \,\middle|\, \begin{smallmatrix} 1, \omega^2 + 1 \\ \omega^2, \alpha,
\beta, 0 \end{smallmatrix}\right)$. -/
def fsoMeijerG3124Kernel (ω α β : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma ((ω ^ 2 : ℝ) + s) * Complex.Gamma ((α : ℝ) + s) * Complex.Gamma ((β : ℝ) + s) *
    Complex.Gamma (-s) / (Complex.Gamma ((ω ^ 2 + 1 : ℝ) + s) * Complex.Gamma (1 - s))

/-- Pointwise evaluation of `fsoMeijerG3124Kernel`. -/
@[simp, grind =]
theorem fsoMeijerG3124Kernel_apply (ω α β : ℝ) (s : ℂ) :
    fsoMeijerG3124Kernel ω α β s =
      Complex.Gamma ((ω ^ 2 : ℝ) + s) * Complex.Gamma ((α : ℝ) + s) *
        Complex.Gamma ((β : ℝ) + s) * Complex.Gamma (-s) /
        (Complex.Gamma ((ω ^ 2 + 1 : ℝ) + s) * Complex.Gamma (1 - s)) := by rfl

/-- Meijer-$G$ function $G_{2,4}^{3,1}\!\left(x \,\middle|\, \begin{smallmatrix} 1, \omega^2 + 1 \\
\omega^2, \alpha, \beta, 0 \end{smallmatrix}\right)$ defined via `Real.meijerG` for
$\omega, \alpha, \beta, x > 0$, and $0$ otherwise. -/
def fsoMeijerG3124 (ω α β x : ℝ) : ℝ :=
  if 0 < ω ∧ 0 < α ∧ 0 < β ∧ 0 < x then
    Real.meijerG 3 1 ![1, ω ^ 2 + 1] ![ω ^ 2, α, β, 0] x
  else 0

/-- Definitional unfolding of `fsoMeijerG3124`. -/
theorem fsoMeijerG3124_def (ω α β x : ℝ) :
    fsoMeijerG3124 ω α β x =
      if 0 < ω ∧ 0 < α ∧ 0 < β ∧ 0 < x then
        Real.meijerG 3 1 ![1, ω ^ 2 + 1] ![ω ^ 2, α, β, 0] x
      else 0 := by rfl

/-- Evaluation of `fsoMeijerG3124` on positive parameters and positive argument. -/
@[simp, grind =]
theorem fsoMeijerG3124_of_pos {ω α β x : ℝ}
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    fsoMeijerG3124 ω α β x = Real.meijerG 3 1 ![1, ω ^ 2 + 1] ![ω ^ 2, α, β, 0] x :=
  ite_eq_left_iff.mpr fun h ↦ (h ⟨hω, hα, hβ, hx⟩).elim

/-- Three-term leading residue sum approximating
$G_{2,4}^{3,1}\!\left(z \,\middle|\, \begin{smallmatrix} 1, \omega^2 + 1 \\ \omega^2, \alpha,
\beta, 0 \end{smallmatrix}\right)$ as $z \to 0^+$ (Theorem 2, Eq. (18)). -/
def fsoAsympKernelSum (ω α β z : ℝ) : ℝ :=
  z ^ (ω ^ 2) * (Real.Gamma (α - ω ^ 2) * Real.Gamma (β - ω ^ 2) / ω ^ 2) +
    z ^ α * (Real.Gamma (ω ^ 2 - α) * Real.Gamma (β - α) /
      (α * Real.Gamma (ω ^ 2 + 1 - α))) +
    z ^ β * (Real.Gamma (ω ^ 2 - β) * Real.Gamma (α - β) /
      (β * Real.Gamma (ω ^ 2 + 1 - β)))

/-- Definitional unfolding of `fsoAsympKernelSum`. -/
theorem fsoAsympKernelSum_def (ω α β z : ℝ) :
    fsoAsympKernelSum ω α β z =
      z ^ (ω ^ 2) * (Real.Gamma (α - ω ^ 2) * Real.Gamma (β - ω ^ 2) / ω ^ 2) +
        z ^ α * (Real.Gamma (ω ^ 2 - α) * Real.Gamma (β - α) /
          (α * Real.Gamma (ω ^ 2 + 1 - α))) +
        z ^ β * (Real.Gamma (ω ^ 2 - β) * Real.Gamma (α - β) /
          (β * Real.Gamma (ω ^ 2 + 1 - β))) := by rfl

/-- Exact FSO channel power-gain CDF $F_h(x) = \frac{\omega^2}{\Gamma(\alpha)\Gamma(\beta)}
G_{2,4}^{3,1}\!\left(\frac{\alpha\beta}{A_0 h_l} x \,\middle|\, \begin{smallmatrix} 1, \omega^2 + 1
\\ \omega^2, \alpha, \beta, 0 \end{smallmatrix}\right)$ for Gamma–Gamma turbulence with
pointing error (Section II-A, Eq. (4)). -/
def fsoChannelGainCDF (A_0 h_l ω α β x : ℝ) : ℝ :=
  (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) * fsoMeijerG3124 ω α β (α * β / (A_0 * h_l) * x)

/-- Definitional unfolding of `fsoChannelGainCDF`. -/
theorem fsoChannelGainCDF_def (A_0 h_l ω α β x : ℝ) :
    fsoChannelGainCDF A_0 h_l ω α β x =
      (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) *
        fsoMeijerG3124 ω α β (α * β / (A_0 * h_l) * x) := by rfl

/-- Exact conditional FSO SNR CDF $F_{\gamma_k | d_k^2}(x \mid y) = \frac{\omega^2}{\Gamma(\alpha)
\Gamma(\beta)} G_{2,4}^{3,1}\!\left(\Xi y \sqrt{x} \,\middle|\, \begin{smallmatrix} 1, \omega^2+1
\\ \omega^2, \alpha, \beta, 0 \end{smallmatrix}\right)$ given $d_k^2 = y$ (Lemma 1, Eq. (6)). -/
def fsoCondSnrCDF (Ξ ω α β y x : ℝ) : ℝ :=
  (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) * fsoMeijerG3124 ω α β (Ξ * y * Real.sqrt x)

/-- Definitional unfolding of `fsoCondSnrCDF`. -/
theorem fsoCondSnrCDF_def (Ξ ω α β y x : ℝ) :
    fsoCondSnrCDF Ξ ω α β y x =
      (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) * fsoMeijerG3124 ω α β (Ξ * y * Real.sqrt x) := by rfl

/-- $i$-th Chebyshev–Gauss quadrature node $t_i = \cos\left(\frac{2i + 1}{2M}\pi\right)$ for
$0 \le i < M$ (matching $\cos\left(\frac{2k - 1}{2M}\pi\right)$ for
$k = i + 1 \in \{1, \dots, M\}$). -/
def chebyshevNode (M i : ℕ) : ℝ :=
  Real.cos ((2 * (i : ℝ) + 1) / (2 * (M : ℝ)) * Real.pi)

/-- Definitional unfolding of `chebyshevNode`. -/
theorem chebyshevNode_def (M i : ℕ) :
    chebyshevNode M i = Real.cos ((2 * (i : ℝ) + 1) / (2 * (M : ℝ)) * Real.pi) := by rfl

/-- Affine half-width $b_1 = (b - a) / 2$ mapping $[-1, 1]$ to $[a, b]$. -/
def chebyshevHalfWidth (a b : ℝ) : ℝ :=
  (b - a) / 2

/-- Definitional unfolding of `chebyshevHalfWidth`. -/
theorem chebyshevHalfWidth_def (a b : ℝ) :
    chebyshevHalfWidth a b = (b - a) / 2 := by rfl

/-- Affine midpoint $b_2 = (b + a) / 2$ mapping $[-1, 1]$ to $[a, b]$. -/
def chebyshevMidpoint (a b : ℝ) : ℝ :=
  (b + a) / 2

/-- Definitional unfolding of `chebyshevMidpoint`. -/
theorem chebyshevMidpoint_def (a b : ℝ) :
    chebyshevMidpoint a b = (b + a) / 2 := by rfl

/-- $M$-point first-kind Chebyshev–Gauss quadrature approximation
$\frac{\pi}{M} \frac{b - a}{2} \sum_{i=0}^{M-1} \sqrt{1 - t_i^2} \, f\!\left(\frac{b - a}{2} t_i
+ \frac{b + a}{2}\right)$ for $\int_a^b f(y)\,dy$. -/
def chebyshevQuadrature (M : ℕ) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (Real.pi / (M : ℝ)) * chebyshevHalfWidth a b *
    ∑ i ∈ Finset.range M,
      Real.sqrt (1 - (chebyshevNode M i) ^ 2) *
        f (chebyshevHalfWidth a b * chebyshevNode M i + chebyshevMidpoint a b)

/-- Definitional unfolding of `chebyshevQuadrature`. -/
theorem chebyshevQuadrature_def (M : ℕ) (a b : ℝ) (f : ℝ → ℝ) :
    chebyshevQuadrature M a b f =
      (Real.pi / (M : ℝ)) * chebyshevHalfWidth a b *
        ∑ i ∈ Finset.range M,
          Real.sqrt (1 - (chebyshevNode M i) ^ 2) *
            f (chebyshevHalfWidth a b * chebyshevNode M i + chebyshevMidpoint a b) := by rfl

/-- Exact unconditional FSO SNR CDF
$F_{\gamma_k}(x) = \int_{H_{\rm S}^2}^{d_{\max,\mathrm{true}}^2} F_{\gamma_k | d_k^2}(x \mid y)
f_{d_k^2}(y)\,dy$ over the true geometric support $[H_{\rm S}^2, R^2 + L^2 - 2RL\cos\xi_0]$
(repaired Theorem 1 proof, Eq. (10)). -/
def fsoSnrCDFExact (R H_U H_S ξ₀ Ξ ω α β x : ℝ) : ℝ :=
  ∫ y in (fsoMinDist H_S) ^ 2..fsoTrueMaxDistSq R H_U H_S ξ₀,
    fsoCondSnrCDF Ξ ω α β y x * fsoDistSqPDFTrue R H_U H_S ξ₀ y

/-- Definitional unfolding of `fsoSnrCDFExact`. -/
theorem fsoSnrCDFExact_def (R H_U H_S ξ₀ Ξ ω α β x : ℝ) :
    fsoSnrCDFExact R H_U H_S ξ₀ Ξ ω α β x =
      ∫ y in (fsoMinDist H_S) ^ 2..fsoTrueMaxDistSq R H_U H_S ξ₀,
        fsoCondSnrCDF Ξ ω α β y x * fsoDistSqPDFTrue R H_U H_S ξ₀ y := by rfl

/-- Unconditional FSO SNR integral over the written outer-rim interval $[d_{\min}^2, d_{\max}^2]$
(Theorem 1 proof, Eq. (10)). -/
def fsoSnrCDFWritten (R H_U H_S ξ₀ Ξ ω α β x : ℝ) : ℝ :=
  ∫ y in (fsoMinDist H_S) ^ 2..(fsoMaxDist R H_U H_S ξ₀) ^ 2,
    fsoCondSnrCDF Ξ ω α β y x * fsoDistSqPDF R H_U H_S ξ₀ y

/-- Definitional unfolding of `fsoSnrCDFWritten`. -/
theorem fsoSnrCDFWritten_def (R H_U H_S ξ₀ Ξ ω α β x : ℝ) :
    fsoSnrCDFWritten R H_U H_S ξ₀ Ξ ω α β x =
      ∫ y in (fsoMinDist H_S) ^ 2..(fsoMaxDist R H_U H_S ξ₀) ^ 2,
        fsoCondSnrCDF Ξ ω α β y x * fsoDistSqPDF R H_U H_S ξ₀ y := by rfl

/-- $M_f$-point Chebyshev–Gauss quadrature approximation to the FSO SNR CDF $F_{\gamma_k}(x)$
(Theorem 1, Eq. (9)). -/
def fsoSnrCDFApprox (M_f : ℕ) (R H_U H_S ξ₀ Ξ ω α β x : ℝ) : ℝ :=
  let dMinSq := (fsoMinDist H_S) ^ 2
  let dMaxSq := (fsoMaxDist R H_U H_S ξ₀) ^ 2
  let b1 := chebyshevHalfWidth dMinSq dMaxSq
  let b2 := chebyshevMidpoint dMinSq dMaxSq
  (Real.pi ^ 2 * b1 * ω ^ 2 /
      (2 * (M_f : ℝ) * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
        Real.Gamma α * Real.Gamma β)) *
    ∑ i ∈ Finset.range M_f,
      let bi := b1 * chebyshevNode M_f i + b2
      ((fsoTau2 R H_U H_S ξ₀ bi) ^ 2 - (fsoTau1 R H_U H_S bi) ^ 2) *
        Real.sqrt (1 - (chebyshevNode M_f i) ^ 2) *
        fsoMeijerG3124 ω α β (Ξ * bi * Real.sqrt x)

/-- Definitional unfolding of `fsoSnrCDFApprox`. -/
theorem fsoSnrCDFApprox_def (M_f : ℕ) (R H_U H_S ξ₀ Ξ ω α β x : ℝ) :
    fsoSnrCDFApprox M_f R H_U H_S ξ₀ Ξ ω α β x =
      let dMinSq := (fsoMinDist H_S) ^ 2
      let dMaxSq := (fsoMaxDist R H_U H_S ξ₀) ^ 2
      let b1 := chebyshevHalfWidth dMinSq dMaxSq
      let b2 := chebyshevMidpoint dMinSq dMaxSq
      (Real.pi ^ 2 * b1 * ω ^ 2 /
          (2 * (M_f : ℝ) * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
            Real.Gamma α * Real.Gamma β)) *
        ∑ i ∈ Finset.range M_f,
          let bi := b1 * chebyshevNode M_f i + b2
          ((fsoTau2 R H_U H_S ξ₀ bi) ^ 2 - (fsoTau1 R H_U H_S bi) ^ 2) *
            Real.sqrt (1 - (chebyshevNode M_f i) ^ 2) *
            fsoMeijerG3124 ω α β (Ξ * bi * Real.sqrt x) := by rfl

/-- Exact FSO link coverage probability $P_{\mathrm{cov},\mathrm{SCH}_k}(\gamma_{\rm th}) =
1 - F_{\gamma_k}(\gamma_{\rm th})$ (Section III-A, Eq. (17)). -/
def fsoCovProbExact (R H_U H_S ξ₀ Ξ ω α β γ_th : ℝ) : ℝ :=
  1 - fsoSnrCDFExact R H_U H_S ξ₀ Ξ ω α β γ_th

/-- Definitional unfolding of `fsoCovProbExact`. -/
@[simp, grind =]
theorem fsoCovProbExact_def (R H_U H_S ξ₀ Ξ ω α β γ_th : ℝ) :
    fsoCovProbExact R H_U H_S ξ₀ Ξ ω α β γ_th =
      1 - fsoSnrCDFExact R H_U H_S ξ₀ Ξ ω α β γ_th := by rfl

/-- $M_f$-point Chebyshev–Gauss quadrature FSO link coverage probability
(Section III-A, Eq. (17)). -/
def fsoCovProbApprox (M_f : ℕ) (R H_U H_S ξ₀ Ξ ω α β γ_th : ℝ) : ℝ :=
  1 - fsoSnrCDFApprox M_f R H_U H_S ξ₀ Ξ ω α β γ_th

/-- Definitional unfolding of `fsoCovProbApprox`. -/
@[simp, grind =]
theorem fsoCovProbApprox_def (M_f : ℕ) (R H_U H_S ξ₀ Ξ ω α β γ_th : ℝ) :
    fsoCovProbApprox M_f R H_U H_S ξ₀ Ξ ω α β γ_th =
      1 - fsoSnrCDFApprox M_f R H_U H_S ξ₀ Ξ ω α β γ_th := by rfl

/-- High-SNR asymptotic FSO coverage probability
$P_{\mathrm{cov},\mathrm{SCH}_k}^{\infty}(\gamma_{\rm th})$ obtained from the three leading
Mellin–Barnes residues at $s = -\omega^2, -\alpha, -\beta$ (Theorem 2, Eq. (18)). -/
def fsoAsympCovProb (M_f : ℕ) (R H_U H_S ξ₀ Ξ ω α β γ_th : ℝ) : ℝ :=
  let dMinSq := (fsoMinDist H_S) ^ 2
  let dMaxSq := (fsoMaxDist R H_U H_S ξ₀) ^ 2
  let b1 := chebyshevHalfWidth dMinSq dMaxSq
  let b2 := chebyshevMidpoint dMinSq dMaxSq
  1 - (Real.pi ^ 2 * b1 * ω ^ 2 /
      (2 * (M_f : ℝ) * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
        Real.Gamma α * Real.Gamma β)) *
    ∑ i ∈ Finset.range M_f,
      let bi := b1 * chebyshevNode M_f i + b2
      let z := Ξ * bi * Real.sqrt γ_th
      Real.sqrt (1 - (chebyshevNode M_f i) ^ 2) *
        ((fsoTau2 R H_U H_S ξ₀ bi) ^ 2 - (fsoTau1 R H_U H_S bi) ^ 2) *
        fsoAsympKernelSum ω α β z

/-- Definitional unfolding of `fsoAsympCovProb`. -/
theorem fsoAsympCovProb_def (M_f : ℕ) (R H_U H_S ξ₀ Ξ ω α β γ_th : ℝ) :
    fsoAsympCovProb M_f R H_U H_S ξ₀ Ξ ω α β γ_th =
      let dMinSq := (fsoMinDist H_S) ^ 2
      let dMaxSq := (fsoMaxDist R H_U H_S ξ₀) ^ 2
      let b1 := chebyshevHalfWidth dMinSq dMaxSq
      let b2 := chebyshevMidpoint dMinSq dMaxSq
      1 - (Real.pi ^ 2 * b1 * ω ^ 2 /
          (2 * (M_f : ℝ) * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
            Real.Gamma α * Real.Gamma β)) *
        ∑ i ∈ Finset.range M_f,
          let bi := b1 * chebyshevNode M_f i + b2
          let z := Ξ * bi * Real.sqrt γ_th
          Real.sqrt (1 - (chebyshevNode M_f i) ^ 2) *
            ((fsoTau2 R H_U H_S ξ₀ bi) ^ 2 - (fsoTau1 R H_U H_S bi) ^ 2) *
            fsoAsympKernelSum ω α β z := by rfl

/-- Diversity order $\Lambda = -\lim_{\bar{\gamma} \to \infty} \frac{\log(1 - P_{\mathrm{cov}}
(\bar{\gamma}))}{\log \bar{\gamma}}$ of a wireless communication link
(Section III-C, Eq. (19)). -/
def diversityOrder (pCov : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun snr ↦ -Real.log (1 - pCov snr) / Real.log snr)

/-- Definitional unfolding of `diversityOrder`. -/
theorem diversityOrder_def (pCov : ℝ → ℝ) :
    diversityOrder pCov =
      limUnder atTop (fun snr ↦ -Real.log (1 - pCov snr) / Real.log snr) := by rfl

end Papers.arxiv_2010_12875
