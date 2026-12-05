module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houwang Tu, Yongxian Wang, Qiang Lan, Wei
   Liu, Wenbin Xiao, Shuqing Ma, "A Chebyshev-Tau spectral method for normal modes of underwater
   sound propagation with a layered marine environment", arXiv:2010.06228 (v1),
   https://arxiv.org/abs/2010.06228, DOI: https://doi.org/10.1016/j.jsv.2020.115784. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_06228.NormalModeModel
public import Papers.arxiv_2010_06228.ChebyshevCalculus

/-!
# Domain Decomposition and Chebyshev-Tau Spectral Layer Discretization

This module formalizes the first half of Section 3.2 of Tu et al. (`arXiv:2010.06228v1`),
covering the affine domain decomposition maps between physical depth $z \in [0, h] \cup [h, H]$
and the Chebyshev reference interval $x \in [-1, 1]$, the rescaled Sturm--Liouville modal operator,
the Chebyshev-Tau weighted-residual weak form (`Eq. (27)`), the discrete Chebyshev-Tau operator
matrices $\mathbf{A}$ and $\mathbf{B}$ (`Eqs. (28)-(31)`), the endpoint and interface linear rows
$\mathbf{t}, \mathbf{s}, \mathbf{p}, \mathbf{q}$, and the exact equivalence between the continuous
boundary/interface conditions and the discrete spectral equations (`Eqs. (33)-(37)`).

## Main declarations

* `Papers.arxiv_2010_06228.waterToChebyshev`,
  `Papers.arxiv_2010_06228.chebyshevToWater`,
  `Papers.arxiv_2010_06228.bottomToChebyshev`,
  `Papers.arxiv_2010_06228.chebyshevToBottom`: mutual-inverse affine coordinate transformations
  between physical depth intervals $[0, h]$, $[h, H]$ and the Chebyshev reference interval
  $[-1, 1]$ (`Eq. (25)`).
* `Papers.arxiv_2010_06228.rescaledLayerModalOp`,
  `Papers.arxiv_2010_06228.rescaledLayerModalOpWithCoeff`,
  `Papers.arxiv_2010_06228.depthModalOp_eq_rescaledLayerModalOp`: chain-rule transformation
  converting `depthModalOp` on a layer of thickness $\ell > 0$ into
  $\frac{4}{\ell^2} \tilde{\rho}(x) \frac{\mathrm{d}}{\mathrm{d}x}
  \left(\frac{1}{\tilde{\rho}(x)} \frac{\mathrm{d}\tilde{\psi}}{\mathrm{d}x}\right)
  + \tilde{k}(x)^2 \tilde{\psi}(x)$ on $[-1, 1]$ (`Eq. (26)`), together with the generalized
  two-coefficient form with independent polynomial $\tilde{v}(x)$ approximating $1/\tilde{\rho}(x)$
  (`Eq. (28)`).
* `Papers.arxiv_2010_06228.layerSpectralMatrix`,
  `Papers.arxiv_2010_06228.waterSpectralMatrix`,
  `Papers.arxiv_2010_06228.bottomSpectralMatrix`,
  `Papers.arxiv_2010_06228.layerSpectralMatrix_mulVec_exact`,
  `Papers.arxiv_2010_06228.layerSpectralMatrix_mulVec_exact_constDensity`,
  `Papers.arxiv_2010_06228.layerSpectralMatrix_constDensity_eq`: complex Chebyshev-Tau matrix
  operators $\mathbf{A} = \frac{4}{h^2}\mathbf{C}_\rho \mathbf{D} \mathbf{C}_v \mathbf{D}
  + \mathbf{C}_{k^2}$ and $\mathbf{B} = \frac{4}{(H-h)^2}\mathbf{C}_\rho \mathbf{D}
  \mathbf{C}_v \mathbf{D} + \mathbf{C}_{k^2}$, exact polynomial correspondence for independent
  non-constant polynomials $\tilde{\rho}, \tilde{v}, \tilde{k}^2$, and exact constant-density
  specialization matching `rescaledLayerModalOp` across Table 1 (`Eqs. (28)-(31)`).
* `Papers.arxiv_2010_06228.chebyshevWeightedResidual`,
  `Papers.arxiv_2010_06228.chebyshevWeightedResidual_eq_intervalIntegral`,
  `Papers.arxiv_2010_06228.chebyshevWeightedResidual_sum`,
  `Papers.arxiv_2010_06228.chebyshevWeightedResidual_sum_eq_zero_iff`,
  `Papers.arxiv_2010_06228.chebyshevTauWeakForm_iff_interiorRows`,
  `Papers.arxiv_2010_06228.chebyshevTauWeakForm_iff_interiorRows_constDensity`: Chebyshev-Tau
  weighted-residual weak form (`Eq. (27)`) under `measureT` ($w(x) = (1 - x^2)^{-1/2}$) and its
  exact equivalence to the $N - 1$ interior spectral rows $k = 0, \dots, N - 2$.
* `Papers.arxiv_2010_06228.rowS`, `Papers.arxiv_2010_06228.rowT`,
  `Papers.arxiv_2010_06228.rowPCorrected`, `Papers.arxiv_2010_06228.rowQCorrected`,
  `Papers.arxiv_2010_06228.rowPUnscaled`, `Papers.arxiv_2010_06228.rowQUnscaled`:
  endpoint evaluation rows $\mathbf{s}, \mathbf{t}$, chain-rule-corrected interface flux rows
  $\mathbf{p}_{\mathrm{corr}} = \frac{1}{h\,\rho_w(h)}\mathbf{s}\mathbf{D}$ and
  $\mathbf{q}_{\mathrm{corr}} = \frac{1}{(H - h)\,\rho_b(h)}\mathbf{t}\mathbf{D}$, and the
  paper's unscaled rows before Eq. `(33)`.
* `Papers.arxiv_2010_06228.boundary_interface_conditions_iff_spectral`: exact equivalence
  between the physical surface/bottom/interface conditions (`Eqs. (5)-(9)`) on Chebyshev-expanded
  layer modes and the linear boundary/interface system (`Eqs. (33)-(37)`).
* `Papers.arxiv_2010_06228.unscaled_interface_eq_iff_mid_interface` and
  `Papers.arxiv_2010_06228.unscaled_interface_counterexample`: proof that the paper's unscaled
  $\mathbf{p}, \mathbf{q}$ agrees with true velocity continuity Eq. `(9)` on generic modes iff
  $H = 2h$, with an explicit failing witness at $h = 100, H = 150$.

## Source correspondence

`main.tex` (`arXiv:2010.06228v1`, Section 3.2):
* Domain decomposition coordinate transformations (`Eq. (25)`): `waterToChebyshev`,
  `chebyshevToWater`, `bottomToChebyshev`, `chebyshevToBottom`.
* Rescaled depth modal equation (`Eq. (26)`): `rescaledLayerModalOp`,
  `rescaledLayerModalOpWithCoeff`, `depthModalOp_eq_rescaledLayerModalOp`.
* Chebyshev-Tau weighted-residual weak form (`Eq. (27)`): `chebyshevWeightedResidual`,
  `chebyshevWeightedResidual_eq_intervalIntegral`, `chebyshevWeightedResidual_sum`,
  `chebyshevWeightedResidual_sum_eq_zero_iff`, `chebyshevTauWeakForm_iff_interiorRows`,
  `chebyshevTauWeakForm_iff_interiorRows_constDensity`.
* Tau matrix operators (`Eqs. (28)-(31)`): `layerSpectralMatrix`,
  `waterSpectralMatrix`, `bottomSpectralMatrix`, `layerSpectralMatrix_mulVec_exact`,
  `layerSpectralMatrix_mulVec_exact_constDensity`, `layerSpectralMatrix_constDensity_eq`.
* Endpoint and interface vectors (`Eqs. (33)-(37)` and pre-Eq. `(33)` display):
  `rowS`, `rowT`, `rowPCorrected`, `rowQCorrected`, `rowPUnscaled`, `rowQUnscaled`,
  `boundary_interface_conditions_iff_spectral`.

## Formalization notes

* Pre-Eq. `(33)` display (`main.tex`, line 357): the paper defines
  $\mathbf{p} = \frac{1}{\rho_w(h)}\mathbf{s}\mathbf{D}$ and
  $\mathbf{q} = \frac{1}{\rho_b(h)}\mathbf{t}\mathbf{D}$, omitting the affine coordinate Jacobian
  factors $1/h$ and $1/(H-h)$ coming from $\mathrm{d}x_w/\mathrm{d}z = -2/h$ and
  $\mathrm{d}x_b/\mathrm{d}z = -2/(H-h)$. Using the unscaled rows matches physical interface
  velocity continuity Eq. `(9)` if and only if $H = 2h$, and fails when $H \neq 2h$ (formalized in
  `unscaled_interface_eq_iff_mid_interface` and `unscaled_interface_counterexample`).
* `Eqs. (28)-(31)`: because a non-constant polynomial $\tilde{\rho}$ on $\mathbb{R}$ cannot have a
  polynomial reciprocal $1/\tilde{\rho}$, `layerSpectralMatrix_mulVec_exact` is stated for
  independent finite Chebyshev polynomials $\tilde{\rho}$, $\tilde{v}$, and $\tilde{q}$ via
  `rescaledLayerModalOpWithCoeff`, while `layerSpectralMatrix_mulVec_exact_constDensity` provides
  the exact $\tilde{v} = \tilde{\rho}^{-1}$ specialization for constant-density layers (covering
  all seven Table 1 benchmark waveguides).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2010_06228

open Polynomial.Chebyshev
open PaperLib.Polynomial.Chebyshev

/-! ### Section 1: Affine Layer Coordinate Transformations (`Eq. (25)`) -/

/-- Water-column affine transformation $x_w(z) = -\frac{2}{h} z + 1$ mapping $[0, h]$ onto
$[-1, 1]$ (`Eq. (25)`). -/
noncomputable def waterToChebyshev (h z : ℝ) : ℝ :=
  -(2 / h) * z + 1

/-- Inverse water-column transformation $z(x_w) = \frac{h}{2}(1 - x_w)$ mapping $[-1, 1]$ onto
$[0, h]$. -/
noncomputable def chebyshevToWater (h x : ℝ) : ℝ :=
  (h / 2) * (1 - x)

/-- Bottom-sediment affine transformation $x_b(z) = \frac{2}{h - H} z + \frac{H + h}{H - h}$
mapping $[h, H]$ onto $[-1, 1]$ (`Eq. (25)`). -/
noncomputable def bottomToChebyshev (h H z : ℝ) : ℝ :=
  (2 / (h - H)) * z + (H + h) / (H - h)

/-- Inverse bottom-sediment transformation $z(x_b) = h + \frac{H - h}{2}(1 - x_b)$ mapping
$[-1, 1]$ onto $[h, H]$. -/
noncomputable def chebyshevToBottom (h H x : ℝ) : ℝ :=
  h + ((H - h) / 2) * (1 - x)

@[simp]
theorem waterToChebyshev_zero (h : ℝ) : waterToChebyshev h 0 = 1 := by
  simp [waterToChebyshev]

@[simp]
theorem waterToChebyshev_right {h : ℝ} (hh : h ≠ 0) : waterToChebyshev h h = -1 := by
  simp only [waterToChebyshev]
  field_simp [hh]
  ring

@[simp]
theorem chebyshevToWater_pos_one (h : ℝ) : chebyshevToWater h 1 = 0 := by
  simp [chebyshevToWater]

@[simp]
theorem chebyshevToWater_neg_one (h : ℝ) : chebyshevToWater h (-1) = h := by
  simp only [chebyshevToWater]
  ring

@[simp]
theorem bottomToChebyshev_left {h H : ℝ} (hne : H - h ≠ 0) :
    bottomToChebyshev h H h = 1 := by
  have hne' : h - H ≠ 0 := fun heq ↦ hne (by linarith)
  simp only [bottomToChebyshev]
  rw [show h - H = -(H - h) by ring]
  field_simp [hne]
  ring

@[simp]
theorem bottomToChebyshev_right {h H : ℝ} (hne : H - h ≠ 0) :
    bottomToChebyshev h H H = -1 := by
  simp only [bottomToChebyshev]
  rw [show h - H = -(H - h) by ring]
  field_simp [hne]
  ring

@[simp]
theorem chebyshevToBottom_pos_one (h H : ℝ) : chebyshevToBottom h H 1 = h := by
  simp [chebyshevToBottom]

@[simp]
theorem chebyshevToBottom_neg_one (h H : ℝ) : chebyshevToBottom h H (-1) = H := by
  simp only [chebyshevToBottom]
  ring

theorem waterToChebyshev_chebyshevToWater {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    waterToChebyshev h (chebyshevToWater h x) = x := by
  simp only [waterToChebyshev, chebyshevToWater]
  field_simp [hh]
  ring

theorem chebyshevToWater_waterToChebyshev {h : ℝ} (hh : h ≠ 0) (z : ℝ) :
    chebyshevToWater h (waterToChebyshev h z) = z := by
  simp only [waterToChebyshev, chebyshevToWater]
  field_simp [hh]
  ring

theorem bottomToChebyshev_chebyshevToBottom {h H : ℝ} (hne : H - h ≠ 0) (x : ℝ) :
    bottomToChebyshev h H (chebyshevToBottom h H x) = x := by
  simp only [bottomToChebyshev, chebyshevToBottom]
  rw [show h - H = -(H - h) by ring]
  field_simp [hne]
  ring

theorem chebyshevToBottom_bottomToChebyshev {h H : ℝ} (hne : H - h ≠ 0) (z : ℝ) :
    chebyshevToBottom h H (bottomToChebyshev h H z) = z := by
  simp only [bottomToChebyshev, chebyshevToBottom]
  rw [show h - H = -(H - h) by ring]
  field_simp [hne]
  ring

theorem hasDerivAt_waterToChebyshev {h : ℝ} (z : ℝ) :
    HasDerivAt (waterToChebyshev h) (-(2 / h)) z := by
  have h1 : HasDerivAt (fun z' : ℝ ↦ -(2 / h) * z') (-(2 / h)) z := by
    simpa using (hasDerivAt_id z).const_mul (-(2 / h))
  exact h1.add_const (1 : ℝ)

theorem hasDerivAt_bottomToChebyshev {h H : ℝ} (z : ℝ) :
    HasDerivAt (bottomToChebyshev h H) (-(2 / (H - h))) z := by
  have h1 : HasDerivAt (fun z' : ℝ ↦ (2 / (h - H)) * z') (2 / (h - H)) z := by
    simpa using (hasDerivAt_id z).const_mul (2 / (h - H))
  have h2 := h1.add_const ((H + h) / (H - h))
  have hslope : 2 / (h - H) = -(2 / (H - h)) := by
    rw [show h - H = -(H - h) by ring, div_neg]
  rw [hslope] at h2
  convert h2 using 1
  ext z'
  rw [bottomToChebyshev, hslope]

/-! ### Section 2: Rescaled Modal Differential Operator (`Eq. (26)`) -/

/-- The Chebyshev-coordinate Sturm--Liouville modal operator on $[-1, 1]$ for a layer of thickness
$\ell > 0$ (`Eq. (26)`):
$$\frac{4}{\ell^2} \tilde{\rho}(x) \frac{\mathrm{d}}{\mathrm{d}x}
\left(\frac{1}{\tilde{\rho}(x)} \frac{\mathrm{d}\tilde{\psi}}{\mathrm{d}x}\right)
+ \tilde{k}(x)^2 \tilde{\psi}(x).$$ -/
noncomputable def rescaledLayerModalOp (len : ℝ) (ρTilde : ℝ → ℝ) (kTilde : ℝ → ℂ)
    (ψTilde : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((4 / len ^ 2 : ℝ) : ℂ) * ((ρTilde x : ℂ) *
      deriv (fun x' : ℝ ↦ ((ρTilde x' : ℂ)⁻¹) * deriv ψTilde x') x) +
    kTilde x ^ 2 * ψTilde x

/-- Generalized Chebyshev-coordinate Sturm--Liouville modal operator on $[-1, 1]$ with
independent outer density coefficient $\tilde{\rho}(x)$, inner reciprocal-density coefficient
$\tilde{v}(x)$, and squared-wavenumber coefficient $\tilde{q}(x)$ (`Eqs. (26)`, `(28)`):
$$\frac{4}{\ell^2} \tilde{\rho}(x) \frac{\mathrm{d}}{\mathrm{d}x}
\left(\tilde{v}(x) \frac{\mathrm{d}\tilde{\psi}}{\mathrm{d}x}\right)
+ \tilde{q}(x) \tilde{\psi}(x).$$
When $\tilde{v}(x) = \tilde{\rho}(x)^{-1}$ and $\tilde{q}(x) = \tilde{k}(x)^2$, this reduces
definitionally to `rescaledLayerModalOp`. Separating $\tilde{v}$ from $\tilde{\rho}^{-1}$ reflects
the Chebyshev-Tau discretization (`Eqs. (28)-(30)`), where $\tilde{\rho}$ and $\tilde{v}$ are
represented by independent finite Chebyshev polynomials approximating $\rho$ and $1/\rho$. -/
noncomputable def rescaledLayerModalOpWithCoeff (len : ℝ)
    (ρTilde vTilde kSqTilde ψTilde : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((4 / len ^ 2 : ℝ) : ℂ) * (ρTilde x *
      deriv (fun x' : ℝ ↦ vTilde x' * deriv ψTilde x') x) +
    kSqTilde x * ψTilde x

theorem rescaledLayerModalOpWithCoeff_eq_rescaledLayerModalOp (len : ℝ)
    (ρTilde : ℝ → ℝ) (kTilde : ℝ → ℂ) (ψTilde : ℝ → ℂ) (x : ℝ) :
    rescaledLayerModalOpWithCoeff len
        (fun y ↦ (ρTilde y : ℂ)) (fun y ↦ ((ρTilde y : ℂ)⁻¹)) (fun y ↦ kTilde y ^ 2)
        ψTilde x =
      rescaledLayerModalOp len ρTilde kTilde ψTilde x := by
  rfl

private lemma deriv_comp_neg_two_div {len : ℝ} (aff : ℝ → ℝ)
    (haff : ∀ y : ℝ, HasDerivAt aff (-(2 / len)) y) (g : ℝ → ℂ) (z : ℝ)
    (hg : DifferentiableAt ℝ g (aff z)) :
    deriv (fun y : ℝ ↦ g (aff y)) z = ((-(2 / len) : ℝ) : ℂ) * deriv g (aff z) := by
  have hcomp := (hg.hasDerivAt).scomp z (haff z)
  simpa [Function.comp_def, Complex.real_smul] using hcomp.deriv

/-- Exact chain-rule equivalence between the physical-depth modal operator `depthModalOp` at $z$
and `rescaledLayerModalOp` at $x = \mathrm{aff}(z)$ whenever $\mathrm{aff}(z)$ has constant slope
$-2 / \ell$ (`Eq. (26)`). -/
theorem depthModalOp_eq_rescaledLayerModalOp {len : ℝ} (aff invAff : ℝ → ℝ)
    (haff_deriv : ∀ y : ℝ, HasDerivAt aff (-(2 / len)) y)
    (hinv_aff : ∀ z : ℝ, invAff (aff z) = z)
    (ρ : ℝ → ℝ) (k : ℝ → ℂ) (ψTilde : ℝ → ℂ) (z : ℝ)
    (hψ_diff : ∀ y : ℝ, DifferentiableAt ℝ ψTilde y)
    (hflux_diff : DifferentiableAt ℝ
      (fun x' : ℝ ↦ ((ρ (invAff x') : ℂ)⁻¹) * deriv ψTilde x') (aff z)) :
    depthModalOp ρ k (fun y ↦ ψTilde (aff y)) z =
      rescaledLayerModalOp len (fun x' ↦ ρ (invAff x')) (fun x' ↦ k (invAff x'))
        ψTilde (aff z) := by
  have hinner :
      (fun z' : ℝ ↦ ((ρ z' : ℂ)⁻¹) * deriv (fun y ↦ ψTilde (aff y)) z') =
        fun z' : ℝ ↦ ((-(2 / len) : ℝ) : ℂ) *
          (((ρ (invAff (aff z')) : ℂ)⁻¹) * deriv ψTilde (aff z')) := by
    ext z'
    rw [deriv_comp_neg_two_div aff haff_deriv ψTilde z' (hψ_diff (aff z')), hinv_aff z']
    ring
  have houter_fun :
      (fun z' : ℝ ↦ ((-(2 / len) : ℝ) : ℂ) *
        (((ρ (invAff (aff z')) : ℂ)⁻¹) * deriv ψTilde (aff z'))) =
        fun z' : ℝ ↦ ((-(2 / len) : ℝ) : ℂ) *
          ((fun x' : ℝ ↦ ((ρ (invAff x') : ℂ)⁻¹) * deriv ψTilde x') (aff z')) := by
    rfl
  rw [depthModalOp_def, hinner, houter_fun, deriv_const_mul_field,
    deriv_comp_neg_two_div aff haff_deriv
      (fun x' : ℝ ↦ ((ρ (invAff x') : ℂ)⁻¹) * deriv ψTilde x') z hflux_diff,
    rescaledLayerModalOp, hinv_aff z]
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

/-! ### Section 3: Spectral Matrix Operators $\mathbf{A}$ and $\mathbf{B}$ (`Eqs. (28)-(31)`) -/

/-- Layer spectral differential-multiplication matrix on `Fin (N + 1)`:
$\frac{4}{\ell^2}\mathbf{C}_\rho \mathbf{D} \mathbf{C}_v \mathbf{D} + \mathbf{C}_{k^2}$
(`Eq. (30)`). -/
noncomputable def layerSpectralMatrix (N : ℕ) (len : ℝ)
    (ρCoeff vCoeff kSqCoeff : Fin (N + 1) → ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (((4 / len ^ 2 : ℝ) : ℂ) •
      (chebyshevMulMatrix ℂ N ρCoeff * chebyshevDiffMatrix ℂ N *
        chebyshevMulMatrix ℂ N vCoeff * chebyshevDiffMatrix ℂ N)) +
    chebyshevMulMatrix ℂ N kSqCoeff

/-- Water-column spectral matrix $\mathbf{A}$ with layer thickness $h$ (`Eq. (31)`). -/
noncomputable def waterSpectralMatrix (N : ℕ) (h : ℝ)
    (ρwCoeff vwCoeff kwSqCoeff : Fin (N + 1) → ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  layerSpectralMatrix N h ρwCoeff vwCoeff kwSqCoeff

theorem waterSpectralMatrix_def (N : ℕ) (h : ℝ)
    (ρwCoeff vwCoeff kwSqCoeff : Fin (N + 1) → ℂ) :
    waterSpectralMatrix N h ρwCoeff vwCoeff kwSqCoeff =
      layerSpectralMatrix N h ρwCoeff vwCoeff kwSqCoeff := by
  rfl

/-- Bottom-sediment spectral matrix $\mathbf{B}$ with layer thickness $H - h$ (`Eq. (31)`). -/
noncomputable def bottomSpectralMatrix (N : ℕ) (h H : ℝ)
    (ρbCoeff vbCoeff kbSqCoeff : Fin (N + 1) → ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  layerSpectralMatrix N (H - h) ρbCoeff vbCoeff kbSqCoeff

theorem bottomSpectralMatrix_def (N : ℕ) (h H : ℝ)
    (ρbCoeff vbCoeff kbSqCoeff : Fin (N + 1) → ℂ) :
    bottomSpectralMatrix N h H ρbCoeff vbCoeff kbSqCoeff =
      layerSpectralMatrix N (H - h) ρbCoeff vbCoeff kbSqCoeff := by
  rfl

private lemma deriv_complex_chebyshev_sum (N : ℕ) (c : Fin (N + 1) → ℂ) (x : ℝ) :
    deriv (fun y : ℝ ↦ ∑ k : Fin (N + 1), c k * ((T ℂ k.1).eval (y : ℂ))) x =
      ∑ k : Fin (N + 1), (chebyshevDiffMatrix ℂ N *ᵥ c) k * ((T ℂ k.1).eval (x : ℂ)) := by
  have hderiv_term :
      ∀ k : Fin (N + 1),
        HasDerivAt (fun y : ℝ ↦ c k * ((T ℂ k.1).eval (y : ℂ)))
          (c k * ((T ℂ k.1).derivative.eval (x : ℂ))) x := by
    intro k
    have hp : HasDerivAt (fun z : ℂ ↦ (T ℂ k.1).eval z) ((T ℂ k.1).derivative.eval (x : ℂ))
        (x : ℂ) := Polynomial.hasDerivAt (T ℂ k.1) (x : ℂ)
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have hlin : HasDerivAt (fun y : ℝ ↦ (T ℂ k.1).eval (y : ℂ))
        ((T ℂ k.1).derivative.eval (x : ℂ)) x := by
      simpa [Function.comp_def] using hp.scomp x hid
    exact hlin.const_mul (c k)
  have hsum :
      HasDerivAt (fun y : ℝ ↦ ∑ k : Fin (N + 1), c k * ((T ℂ k.1).eval (y : ℂ)))
        (∑ k : Fin (N + 1), c k * ((T ℂ k.1).derivative.eval (x : ℂ))) x :=
    HasDerivAt.fun_sum fun k _ ↦ hderiv_term k
  have heval := eval_derivative_sum_chebyshevT ℂ N c (x : ℂ)
  have hpoly_deriv :
      (∑ k : Fin (N + 1), c k * ((T ℂ k.1).derivative.eval (x : ℂ))) =
        (∑ j : Fin (N + 1), Polynomial.C (c j) * T ℂ j.1).derivative.eval (x : ℂ) := by
    rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hsum.deriv, hpoly_deriv, heval]

/-- Exact polynomial operator correspondence (`Eqs. (28)-(31)`): when a layer's Chebyshev expansion
$\tilde{\psi}(x) = \sum \hat{\psi}_k T_k(x)$ and independent polynomial profile expansions for
$\tilde{\rho}$ (degree $\le R_{\deg}$), $\tilde{v}$ (degree $\le V_{\deg}$), and $\tilde{q}$
(degree $\le K_{\deg}$, representing $\tilde{k}^2$) satisfy degree bounds preventing truncation
overflow up to order $N$, evaluating the matrix-vector product `layerSpectralMatrix *ᵥ ψCoeff`
yields `rescaledLayerModalOpWithCoeff` pointwise on $\mathbb{R}$. -/
theorem layerSpectralMatrix_mulVec_exact
    {N Mdeg Vdeg Rdeg Kdeg : ℕ}
    (h1 : Mdeg - 1 + Vdeg ≤ N) (h2 : (Mdeg - 1 + Vdeg) - 1 + Rdeg ≤ N) (h3 : Mdeg + Kdeg ≤ N)
    (len : ℝ)
    (ρCoeff vCoeff kSqCoeff ψCoeff : Fin (N + 1) → ℂ)
    (hψ_deg : ∀ k : Fin (N + 1), Mdeg < k.1 → ψCoeff k = 0)
    (hv_deg : ∀ k : Fin (N + 1), Vdeg < k.1 → vCoeff k = 0)
    (hρ_deg : ∀ k : Fin (N + 1), Rdeg < k.1 → ρCoeff k = 0)
    (hk_deg : ∀ k : Fin (N + 1), Kdeg < k.1 → kSqCoeff k = 0)
    (ρTilde vTilde kSqTilde : ℝ → ℂ)
    (hρ_eq : ∀ x : ℝ, ρTilde x =
      ∑ j : Fin (N + 1), ρCoeff j * (T ℂ j.1).eval (x : ℂ))
    (hv_eq : ∀ x : ℝ, vTilde x =
      ∑ j : Fin (N + 1), vCoeff j * (T ℂ j.1).eval (x : ℂ))
    (hk_eq : ∀ x : ℝ, kSqTilde x =
      ∑ j : Fin (N + 1), kSqCoeff j * (T ℂ j.1).eval (x : ℂ))
    (x : ℝ) :
    (∑ j : Fin (N + 1),
      (layerSpectralMatrix N len ρCoeff vCoeff kSqCoeff *ᵥ ψCoeff) j *
        (T ℂ j.1).eval (x : ℂ)) =
      rescaledLayerModalOpWithCoeff len ρTilde vTilde kSqTilde
        (fun y : ℝ ↦ ∑ j : Fin (N + 1), ψCoeff j * (T ℂ j.1).eval (y : ℂ)) x := by
  let ψ1Coeff : Fin (N + 1) → ℂ := chebyshevDiffMatrix ℂ N *ᵥ ψCoeff
  let wCoeff : Fin (N + 1) → ℂ := chebyshevMulMatrix ℂ N vCoeff *ᵥ ψ1Coeff
  let w1Coeff : Fin (N + 1) → ℂ := chebyshevDiffMatrix ℂ N *ᵥ wCoeff
  let sCoeff : Fin (N + 1) → ℂ := chebyshevMulMatrix ℂ N ρCoeff *ᵥ w1Coeff
  have hψ1_deg : ∀ k : Fin (N + 1), Mdeg - 1 < k.1 → ψ1Coeff k = 0 := by
    intro k hk
    simp only [ψ1Coeff, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : Mdeg < j.1
    · simp [hψ_deg j hj]
    · have hjk : j.1 ≤ k.1 := by omega
      rw [chebyshevDiffMatrix_apply_of_le hjk, zero_mul]
  have hw_deg : ∀ k : Fin (N + 1), (Mdeg - 1) + Vdeg < k.1 → wCoeff k = 0 := by
    intro k hk
    simp only [wCoeff, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : Mdeg - 1 < m.1
    · simp [hψ1_deg m hm]
    · rw [chebyshevMulMatrix_apply]
      have hs1 : (∑ n : Fin (N + 1), if m.1 + n.1 = k.1 then vCoeff n else 0) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        split_ifs with heq
        · apply hv_deg
          omega
        · rfl
      have hs2 :
          (∑ n : Fin (N + 1), if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then vCoeff n else 0) =
            0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        split_ifs with heq
        · apply hv_deg
          omega
        · rfl
      simp [hs1, hs2]
  have hw1_deg : ∀ k : Fin (N + 1), ((Mdeg - 1) + Vdeg) - 1 < k.1 → w1Coeff k = 0 := by
    intro k hk
    simp only [w1Coeff, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : (Mdeg - 1) + Vdeg < j.1
    · simp [hw_deg j hj]
    · have hjk : j.1 ≤ k.1 := by omega
      rw [chebyshevDiffMatrix_apply_of_le hjk, zero_mul]
  have hw_eval :
      ∀ y : ℝ,
        vTilde y *
            deriv (fun y' : ℝ ↦ ∑ j : Fin (N + 1), ψCoeff j * (T ℂ j.1).eval (y' : ℂ)) y =
          ∑ k : Fin (N + 1), wCoeff k * (T ℂ k.1).eval (y : ℂ) := by
    intro y
    rw [hv_eq y, deriv_complex_chebyshev_sum N ψCoeff y]
    have hpoly := congrArg (Polynomial.eval (y : ℂ))
      (mul_sum_chebyshevT_eq_of_support_le ℂ h1 hψ1_deg hv_deg)
    simpa only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C,
      wCoeff, mul_comm] using hpoly
  have hs_eval :
      ρTilde x *
          deriv (fun y : ℝ ↦ vTilde y *
            deriv (fun y' : ℝ ↦ ∑ j : Fin (N + 1), ψCoeff j * (T ℂ j.1).eval (y' : ℂ)) y) x =
        ∑ k : Fin (N + 1), sCoeff k * (T ℂ k.1).eval (x : ℂ) := by
    have hfun :
        (fun y : ℝ ↦ vTilde y *
          deriv (fun y' : ℝ ↦ ∑ j : Fin (N + 1), ψCoeff j * (T ℂ j.1).eval (y' : ℂ)) y) =
          fun y : ℝ ↦ ∑ k : Fin (N + 1), wCoeff k * (T ℂ k.1).eval (y : ℂ) := by
      ext y
      exact hw_eval y
    rw [hρ_eq x, hfun, deriv_complex_chebyshev_sum N wCoeff x]
    have hpoly := congrArg (Polynomial.eval (x : ℂ))
      (mul_sum_chebyshevT_eq_of_support_le ℂ h2 hw1_deg hρ_deg)
    simpa only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C,
      sCoeff, mul_comm] using hpoly
  have hk_eval :
      kSqTilde x * (∑ j : Fin (N + 1), ψCoeff j * (T ℂ j.1).eval (x : ℂ)) =
        ∑ k : Fin (N + 1),
          (chebyshevMulMatrix ℂ N kSqCoeff *ᵥ ψCoeff) k * (T ℂ k.1).eval (x : ℂ) := by
    rw [hk_eq x]
    have hpoly := congrArg (Polynomial.eval (x : ℂ))
      (mul_sum_chebyshevT_eq_of_support_le ℂ h3 hψ_deg hk_deg)
    simpa only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C,
      mul_comm] using hpoly
  have hmat :
      layerSpectralMatrix N len ρCoeff vCoeff kSqCoeff *ᵥ ψCoeff =
        (((4 / len ^ 2 : ℝ) : ℂ) • sCoeff) + (chebyshevMulMatrix ℂ N kSqCoeff *ᵥ ψCoeff) := by
    rw [layerSpectralMatrix, Matrix.add_mulVec, Matrix.smul_mulVec]
    simp only [sCoeff, w1Coeff, wCoeff, ψ1Coeff, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hmat]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  rw [← hs_eval, ← hk_eval, rescaledLayerModalOpWithCoeff]

private lemma chebyshevMulMatrix_const_single (N : ℕ) (a : ℂ) :
    chebyshevMulMatrix ℂ N (Pi.single (0 : Fin (N + 1)) a) =
      a • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
  let e0 : Fin (N + 1) → ℂ := Pi.single (0 : Fin (N + 1)) (1 : ℂ)
  have hsmul :
      chebyshevMulMatrix ℂ N (a • e0) = a • chebyshevMulMatrix ℂ N e0 := by
    ext k m
    simp only [chebyshevMulMatrix_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    have h1 :
        (∑ n : Fin (N + 1), if m.1 + n.1 = k.1 then a * e0 n else 0) =
          a * ∑ n : Fin (N + 1), if m.1 + n.1 = k.1 then e0 n else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> ring
    have h2 :
        (∑ n : Fin (N + 1), if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then a * e0 n else 0) =
          a * ∑ n : Fin (N + 1), if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then e0 n else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> ring
    rw [h1, h2]
    ring
  have hvec : Pi.single (0 : Fin (N + 1)) a = a • e0 := by
    ext k
    simp only [e0, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> ring
  have he0 : chebyshevMulMatrix ℂ N e0 = 1 := chebyshevMulMatrix_one ℂ N
  rw [hvec, hsmul, he0]

/-- For a constant nonzero layer density $\rho_0 \neq 0$ (covering every water and bottom layer in
`Table 1`), $\mathbf{C}_\rho \mathbf{D} \mathbf{C}_{\rho^{-1}} \mathbf{D}$ simplifies identically
to $\mathbf{D}^2$, so `layerSpectralMatrix` reduces to $\frac{4}{\ell^2}\mathbf{D}^2 +
\mathbf{C}_{k^2}$. -/
theorem layerSpectralMatrix_constDensity_eq (N : ℕ) (len ρ₀ : ℝ) (hρ₀ : ρ₀ ≠ 0)
    (kSqCoeff : Fin (N + 1) → ℂ) :
    layerSpectralMatrix N len
        (Pi.single (0 : Fin (N + 1)) (ρ₀ : ℂ))
        (Pi.single (0 : Fin (N + 1)) ((ρ₀ : ℂ)⁻¹))
        kSqCoeff =
      (((4 / len ^ 2 : ℝ) : ℂ) • (chebyshevDiffMatrix ℂ N * chebyshevDiffMatrix ℂ N)) +
        chebyshevMulMatrix ℂ N kSqCoeff := by
  have hρC : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀
  rw [layerSpectralMatrix, chebyshevMulMatrix_const_single, chebyshevMulMatrix_const_single]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [inv_mul_cancel₀ hρC, mul_one]

/-- Constant-density specialization of `layerSpectralMatrix_mulVec_exact` (`Eqs. (28)-(31)`),
covering every constant-density water/sediment layer in `Table 1`: when $\tilde{\rho}(x) \equiv
\rho_0$ and $\tilde{v}(x) \equiv \rho_0^{-1}$, `layerSpectralMatrix` reproduces the exact
physical Sturm--Liouville operator `rescaledLayerModalOp` without truncation error whenever
$M + K \le N$. -/
theorem layerSpectralMatrix_mulVec_exact_constDensity
    {N Mdeg Kdeg : ℕ} (h3 : Mdeg + Kdeg ≤ N)
    (len ρ₀ : ℝ)
    (kSqCoeff ψCoeff : Fin (N + 1) → ℂ)
    (hψ_deg : ∀ k : Fin (N + 1), Mdeg < k.1 → ψCoeff k = 0)
    (hk_deg : ∀ k : Fin (N + 1), Kdeg < k.1 → kSqCoeff k = 0)
    (kTilde : ℝ → ℂ)
    (hk_eq : ∀ x : ℝ, kTilde x ^ 2 =
      ∑ j : Fin (N + 1), kSqCoeff j * (T ℂ j.1).eval (x : ℂ))
    (x : ℝ) :
    let ρCoeff : Fin (N + 1) → ℂ := Pi.single (0 : Fin (N + 1)) (ρ₀ : ℂ)
    let vCoeff : Fin (N + 1) → ℂ := Pi.single (0 : Fin (N + 1)) ((ρ₀ : ℂ)⁻¹)
    (∑ j : Fin (N + 1),
      (layerSpectralMatrix N len ρCoeff vCoeff kSqCoeff *ᵥ ψCoeff) j *
        (T ℂ j.1).eval (x : ℂ)) =
      rescaledLayerModalOp len (fun _ ↦ ρ₀) kTilde
        (fun y : ℝ ↦ ∑ j : Fin (N + 1), ψCoeff j * (T ℂ j.1).eval (y : ℂ)) x := by
  dsimp only
  have h1 : Mdeg - 1 + 0 ≤ N := by omega
  have h2 : (Mdeg - 1 + 0) - 1 + 0 ≤ N := by omega
  have hsingle_deg : ∀ (a : ℂ) (k : Fin (N + 1)), 0 < k.1 →
      (Pi.single (0 : Fin (N + 1)) a : Fin (N + 1) → ℂ) k = 0 := by
    intro a k hk
    have hne : k ≠ 0 := fun h ↦ by simp [h] at hk
    simp [hne]
  have hsingle_eval : ∀ (a : ℂ) (y : ℝ),
      a = ∑ j : Fin (N + 1),
        (Pi.single (0 : Fin (N + 1)) a : Fin (N + 1) → ℂ) j * (T ℂ j.1).eval (y : ℂ) := by
    intro a y
    rw [Finset.sum_eq_single (0 : Fin (N + 1))]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact layerSpectralMatrix_mulVec_exact h1 h2 h3 len
    (Pi.single (0 : Fin (N + 1)) (ρ₀ : ℂ))
    (Pi.single (0 : Fin (N + 1)) ((ρ₀ : ℂ)⁻¹))
    kSqCoeff ψCoeff hψ_deg (hsingle_deg _) (hsingle_deg _) hk_deg
    (fun _ ↦ (ρ₀ : ℂ)) (fun _ ↦ ((ρ₀ : ℂ)⁻¹)) (fun y ↦ kTilde y ^ 2)
    (hsingle_eval (ρ₀ : ℂ)) (hsingle_eval ((ρ₀ : ℂ)⁻¹)) hk_eq x

/-! ### Section 3b: Chebyshev-Tau Weighted-Residual Weak Form (`Eq. (27)`) -/

/-- Complex Chebyshev-Tau weighted-residual functional (`Eq. (27)`):
$$\int_{-1}^{1} R(x) \frac{T_k(x)}{\sqrt{1 - x^2}}\,\mathrm{d}x,$$
expressed via the canonical Chebyshev orthogonality measure `Polynomial.Chebyshev.measureT`. -/
noncomputable def chebyshevWeightedResidual (R : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ x, R x * ((chebyshevTrialFun k x : ℝ) : ℂ) ∂measureT

theorem chebyshevWeightedResidual_def (R : ℝ → ℂ) (k : ℕ) :
    chebyshevWeightedResidual R k =
      ∫ x, R x * ((chebyshevTrialFun k x : ℝ) : ℂ) ∂measureT := by
  rfl

private lemma eval_T_complex_ofReal (n : ℕ) (x : ℝ) :
    (T ℂ n).eval (x : ℂ) = (((T ℝ n).eval x : ℝ) : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, T_add_two, T_add_two]
    have ih1' : (T ℂ ((n : ℤ) + 1)).eval (x : ℂ) = (((T ℝ ((n : ℤ) + 1)).eval x : ℝ) : ℂ) := by
      exact mod_cast ih1
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, ih0, ih1']
    push_cast
    ring

/-- Explicit interval-integral representation of `chebyshevWeightedResidual` matching the printed
formula of Eq. `(27)`: for any residual `R : ℝ → ℂ` continuous on `[-1, 1]`, the `measureT`
Bochner integral equals $\int_{-1}^{1} R(x)\,\frac{T_k(x)}{\sqrt{1 - x^2}}\,\mathrm{d}x$. -/
theorem chebyshevWeightedResidual_eq_intervalIntegral {R : ℝ → ℂ}
    (hR : ContinuousOn R (Set.Icc (-1 : ℝ) 1)) (k : ℕ) :
    chebyshevWeightedResidual R k =
      ∫ x in (-1 : ℝ)..1,
        R x * ((chebyshevTrialFun k x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
  have hT_cont : ContinuousOn (fun x : ℝ ↦ chebyshevTrialFun k x) (Set.Icc (-1 : ℝ) 1) := by
    simp_rw [chebyshevTrialFun_def]
    fun_prop
  have hre_cont :
      ContinuousOn (fun x : ℝ ↦ (R x).re * chebyshevTrialFun k x) (Set.Icc (-1 : ℝ) 1) :=
    (Complex.continuous_re.comp_continuousOn hR).mul hT_cont
  have him_cont :
      ContinuousOn (fun x : ℝ ↦ (R x).im * chebyshevTrialFun k x) (Set.Icc (-1 : ℝ) 1) :=
    (Complex.continuous_im.comp_continuousOn hR).mul hT_cont
  have hre_int : MeasureTheory.Integrable (fun x : ℝ ↦ (R x).re * chebyshevTrialFun k x) measureT :=
    integrable_measureT hre_cont
  have him_int : MeasureTheory.Integrable (fun x : ℝ ↦ (R x).im * chebyshevTrialFun k x) measureT :=
    integrable_measureT him_cont
  have hC_int :
      MeasureTheory.Integrable (fun x : ℝ ↦ R x * ((chebyshevTrialFun k x : ℝ) : ℂ)) measureT := by
    have hsplit :
        (fun x : ℝ ↦ R x * ((chebyshevTrialFun k x : ℝ) : ℂ)) =
          fun x : ℝ ↦
            (((R x).re * chebyshevTrialFun k x : ℝ) : ℂ) +
              (((R x).im * chebyshevTrialFun k x : ℝ) : ℂ) * Complex.I := by
      ext x
      apply Complex.ext <;> simp
    rw [hsplit]
    exact (Complex.ofRealCLM.integrable_comp hre_int).add
      ((Complex.ofRealCLM.integrable_comp him_int).mul_const Complex.I)
  have hint_iv :
      ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc (-1 : ℝ) 1) →
        IntervalIntegrable (fun x : ℝ ↦ g x * Real.sqrt (1 - x ^ 2)⁻¹)
          MeasureTheory.volume (-1) 1 := by
    intro g hg
    have hu : ContinuousOn g (Set.uIcc (-1 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hg
    exact intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul hu
  have hre_iv := hint_iv hre_cont
  have him_iv := hint_iv him_cont
  have hC_iv :
      IntervalIntegrable
        (fun x : ℝ ↦ R x * ((chebyshevTrialFun k x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ))
        MeasureTheory.volume (-1) 1 := by
    have hsplit :
        (fun x : ℝ ↦ R x * ((chebyshevTrialFun k x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) =
          fun x : ℝ ↦
            ((((R x).re * chebyshevTrialFun k x) * Real.sqrt (1 - x ^ 2)⁻¹ : ℝ) : ℂ) +
              ((((R x).im * chebyshevTrialFun k x) * Real.sqrt (1 - x ^ 2)⁻¹ : ℝ) : ℂ) *
                Complex.I := by
      ext x
      rw [Real.sqrt_inv]
      apply Complex.ext <;> simp [div_eq_mul_inv, mul_assoc]
    rw [hsplit]
    have hre_ivC :
        IntervalIntegrable
          (fun x : ℝ ↦
            ((((R x).re * chebyshevTrialFun k x) * Real.sqrt (1 - x ^ 2)⁻¹ : ℝ) : ℂ))
          MeasureTheory.volume (-1) 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hre_iv.1, Complex.ofRealCLM.integrable_comp hre_iv.2⟩
    have him_ivC :
        IntervalIntegrable
          (fun x : ℝ ↦
            ((((R x).im * chebyshevTrialFun k x) * Real.sqrt (1 - x ^ 2)⁻¹ : ℝ) : ℂ))
          MeasureTheory.volume (-1) 1 :=
      ⟨Complex.ofRealCLM.integrable_comp him_iv.1, Complex.ofRealCLM.integrable_comp him_iv.2⟩
    exact hre_ivC.add (him_ivC.mul_const Complex.I)
  apply Complex.ext
  · rw [chebyshevWeightedResidual_def]
    change Complex.reCLM (∫ x, R x * ((chebyshevTrialFun k x : ℝ) : ℂ) ∂measureT) =
      Complex.reCLM (∫ x in (-1 : ℝ)..1,
        R x * ((chebyshevTrialFun k x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ))
    rw [← Complex.reCLM.integral_comp_comm hC_int,
      ← Complex.reCLM.intervalIntegral_comp_comm hC_iv]
    have hl : (fun x : ℝ ↦ Complex.reCLM (R x * ((chebyshevTrialFun k x : ℝ) : ℂ))) =
        fun x : ℝ ↦ (R x).re * chebyshevTrialFun k x := by
      ext x; simp
    have hr :
        (fun x : ℝ ↦
          Complex.reCLM (R x * ((chebyshevTrialFun k x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ))) =
          fun x : ℝ ↦ ((R x).re * chebyshevTrialFun k x) * Real.sqrt (1 - x ^ 2)⁻¹ := by
      ext x
      rw [Real.sqrt_inv]
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, div_eq_mul_inv, mul_assoc]
    rw [hl, hr]
    exact integral_measureT (fun x : ℝ ↦ (R x).re * chebyshevTrialFun k x)
  · rw [chebyshevWeightedResidual_def]
    change Complex.imCLM (∫ x, R x * ((chebyshevTrialFun k x : ℝ) : ℂ) ∂measureT) =
      Complex.imCLM (∫ x in (-1 : ℝ)..1,
        R x * ((chebyshevTrialFun k x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ))
    rw [← Complex.imCLM.integral_comp_comm hC_int,
      ← Complex.imCLM.intervalIntegral_comp_comm hC_iv]
    have hl : (fun x : ℝ ↦ Complex.imCLM (R x * ((chebyshevTrialFun k x : ℝ) : ℂ))) =
        fun x : ℝ ↦ (R x).im * chebyshevTrialFun k x := by
      ext x; simp
    have hr :
        (fun x : ℝ ↦
          Complex.imCLM (R x * ((chebyshevTrialFun k x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ))) =
          fun x : ℝ ↦ ((R x).im * chebyshevTrialFun k x) * Real.sqrt (1 - x ^ 2)⁻¹ := by
      ext x
      rw [Real.sqrt_inv]
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, div_eq_mul_inv, mul_assoc]
    rw [hl, hr]
    exact integral_measureT (fun x : ℝ ↦ (R x).im * chebyshevTrialFun k x)

/-- Orthogonality of complex finite Chebyshev expansions under the weighted-residual integral
`Eq. (27)`: integrating $\sum_{j=0}^N c_j T_j(x)$ against $T_k(x)\,\mathrm{d}\mu_T$ extracts
$c_k \cdot \|T_k\|_{L^2(\mu_T)}^2$. -/
theorem chebyshevWeightedResidual_sum (N : ℕ) (c : Fin (N + 1) → ℂ) (k : Fin (N + 1)) :
    chebyshevWeightedResidual
        (fun x : ℝ ↦ ∑ j : Fin (N + 1), c j * (T ℂ j.1).eval (x : ℂ)) k.1 =
      c k * ((TauCeti.chebyshevTNormSq k.1 : ℝ) : ℂ) := by
  have hint :
      ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
        MeasureTheory.Integrable
          (fun x : ℝ ↦ c j * (((T ℝ j.1).eval x * (T ℝ k.1).eval x : ℝ) : ℂ)) measureT := by
    intro j _
    have hreal : MeasureTheory.Integrable
        (fun x : ℝ ↦ (T ℝ j.1).eval x * (T ℝ k.1).eval x) measureT :=
      integrable_measureT (by fun_prop)
    exact (Complex.ofRealCLM.integrable_comp hreal).const_mul (c j)
  have hfun :
      (fun x : ℝ ↦
          (∑ j : Fin (N + 1), c j * (T ℂ j.1).eval (x : ℂ)) *
            ((chebyshevTrialFun k.1 x : ℝ) : ℂ)) =
        fun x : ℝ ↦
          ∑ j : Fin (N + 1), c j * (((T ℝ j.1).eval x * (T ℝ k.1).eval x : ℝ) : ℂ) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_T_complex_ofReal, chebyshevTrialFun_def]
    push_cast
    ring
  rw [chebyshevWeightedResidual_def, hfun, MeasureTheory.integral_finsetSum _ hint]
  have hterm :
      ∀ j : Fin (N + 1),
        (∫ x : ℝ, c j * (((T ℝ j.1).eval x * (T ℝ k.1).eval x : ℝ) : ℂ) ∂measureT) =
          if j = k then c k * ((TauCeti.chebyshevTNormSq k.1 : ℝ) : ℂ) else 0 := by
    intro j
    have hreal : MeasureTheory.Integrable
        (fun x : ℝ ↦ (T ℝ j.1).eval x * (T ℝ k.1).eval x) measureT :=
      integrable_measureT (by fun_prop)
    rw [MeasureTheory.integral_const_mul]
    change c j * (∫ x : ℝ, Complex.ofRealCLM ((T ℝ j.1).eval x * (T ℝ k.1).eval x) ∂measureT) = _
    rw [Complex.ofRealCLM.integral_comp_comm hreal]
    change c j * ((∫ x : ℝ, (T ℝ j.1).eval x * (T ℝ k.1).eval x ∂measureT : ℝ) : ℂ) = _
    rw [TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      simp [hjk, hval]
  simp_rw [hterm]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

/-- Complex Chebyshev-Tau projection equivalence: the $k$-th weighted residual vanishes if and only
if the $k$-th spectral coefficient vanishes (`Eq. (27)`). -/
theorem chebyshevWeightedResidual_sum_eq_zero_iff (N : ℕ) (c : Fin (N + 1) → ℂ)
    (k : Fin (N + 1)) :
    chebyshevWeightedResidual
        (fun x : ℝ ↦ ∑ j : Fin (N + 1), c j * (T ℂ j.1).eval (x : ℂ)) k.1 = 0 ↔
      c k = 0 := by
  rw [chebyshevWeightedResidual_sum, mul_eq_zero]
  have hne : ((TauCeti.chebyshevTNormSq k.1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (TauCeti.chebyshevTNormSq_ne_zero k.1)
  simp [hne]

/-- Exact Chebyshev-Tau weighted-residual weak-form equivalence (`Eq. (27)`): for $N \ge 2$ and
non-aliased polynomial profiles $(\tilde{\rho}, \tilde{v}, \tilde{q})$ and expansion $\tilde{\psi}$,
orthogonality of the modal residual against $T_k(x)/\sqrt{1 - x^2}$ for $k = 0, \dots, N - 2$
holds if and only if the first $N - 1$ spectral rows of `layerSpectralMatrix *ᵥ ψCoeff` equal
$\mu \hat{\psi}_k$. -/
theorem chebyshevTauWeakForm_iff_interiorRows
    {N Mdeg Vdeg Rdeg Kdeg : ℕ} (hN : 2 ≤ N)
    (h1 : Mdeg - 1 + Vdeg ≤ N) (h2 : (Mdeg - 1 + Vdeg) - 1 + Rdeg ≤ N) (h3 : Mdeg + Kdeg ≤ N)
    (len : ℝ)
    (ρCoeff vCoeff kSqCoeff ψCoeff : Fin (N + 1) → ℂ)
    (hψ_deg : ∀ k : Fin (N + 1), Mdeg < k.1 → ψCoeff k = 0)
    (hv_deg : ∀ k : Fin (N + 1), Vdeg < k.1 → vCoeff k = 0)
    (hρ_deg : ∀ k : Fin (N + 1), Rdeg < k.1 → ρCoeff k = 0)
    (hk_deg : ∀ k : Fin (N + 1), Kdeg < k.1 → kSqCoeff k = 0)
    (ρTilde vTilde kSqTilde : ℝ → ℂ)
    (hρ_eq : ∀ x : ℝ, ρTilde x =
      ∑ j : Fin (N + 1), ρCoeff j * (T ℂ j.1).eval (x : ℂ))
    (hv_eq : ∀ x : ℝ, vTilde x =
      ∑ j : Fin (N + 1), vCoeff j * (T ℂ j.1).eval (x : ℂ))
    (hk_eq : ∀ x : ℝ, kSqTilde x =
      ∑ j : Fin (N + 1), kSqCoeff j * (T ℂ j.1).eval (x : ℂ))
    (μ : ℂ) :
    let ψTilde : ℝ → ℂ := fun y ↦ ∑ j : Fin (N + 1), ψCoeff j * (T ℂ j.1).eval (y : ℂ)
    (∀ i : Fin (N - 1),
      chebyshevWeightedResidual
        (fun x : ℝ ↦
          rescaledLayerModalOpWithCoeff len ρTilde vTilde kSqTilde ψTilde x - μ * ψTilde x)
        i.1 = 0) ↔
    (∀ i : Fin (N - 1),
      (layerSpectralMatrix N len ρCoeff vCoeff kSqCoeff *ᵥ ψCoeff) ⟨i.1, by omega⟩ =
        μ * ψCoeff ⟨i.1, by omega⟩) := by
  intro ψTilde
  let rCoeff : Fin (N + 1) → ℂ :=
    fun j ↦ (layerSpectralMatrix N len ρCoeff vCoeff kSqCoeff *ᵥ ψCoeff) j - μ * ψCoeff j
  have hres :
      (fun x : ℝ ↦
          rescaledLayerModalOpWithCoeff len ρTilde vTilde kSqTilde ψTilde x - μ * ψTilde x) =
        fun x : ℝ ↦ ∑ j : Fin (N + 1), rCoeff j * (T ℂ j.1).eval (x : ℂ) := by
    ext x
    rw [← layerSpectralMatrix_mulVec_exact h1 h2 h3 len ρCoeff vCoeff kSqCoeff ψCoeff
      hψ_deg hv_deg hρ_deg hk_deg ρTilde vTilde kSqTilde hρ_eq hv_eq hk_eq x]
    simp only [rCoeff, ψTilde, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [hres]
  refine forall_congr' fun i ↦ ?_
  have hi : i.1 < N + 1 := by omega
  have hiff := chebyshevWeightedResidual_sum_eq_zero_iff N rCoeff ⟨i.1, hi⟩
  simpa [rCoeff, sub_eq_zero] using hiff

/-- Constant-density specialization of `chebyshevTauWeakForm_iff_interiorRows` (`Eq. (27)`):
links the weighted residual of the exact physical operator `rescaledLayerModalOp` directly to the
$N - 1$ interior spectral rows for any constant-density layer (covering all Table 1 waveguides). -/
theorem chebyshevTauWeakForm_iff_interiorRows_constDensity
    {N Mdeg Kdeg : ℕ} (hN : 2 ≤ N) (h3 : Mdeg + Kdeg ≤ N)
    (len ρ₀ : ℝ)
    (kSqCoeff ψCoeff : Fin (N + 1) → ℂ)
    (hψ_deg : ∀ k : Fin (N + 1), Mdeg < k.1 → ψCoeff k = 0)
    (hk_deg : ∀ k : Fin (N + 1), Kdeg < k.1 → kSqCoeff k = 0)
    (kTilde : ℝ → ℂ)
    (hk_eq : ∀ x : ℝ, kTilde x ^ 2 =
      ∑ j : Fin (N + 1), kSqCoeff j * (T ℂ j.1).eval (x : ℂ))
    (μ : ℂ) :
    let ρCoeff : Fin (N + 1) → ℂ := Pi.single (0 : Fin (N + 1)) (ρ₀ : ℂ)
    let vCoeff : Fin (N + 1) → ℂ := Pi.single (0 : Fin (N + 1)) ((ρ₀ : ℂ)⁻¹)
    let ψTilde : ℝ → ℂ := fun y ↦ ∑ j : Fin (N + 1), ψCoeff j * (T ℂ j.1).eval (y : ℂ)
    (∀ i : Fin (N - 1),
      chebyshevWeightedResidual
        (fun x : ℝ ↦
          rescaledLayerModalOp len (fun _ ↦ ρ₀) kTilde ψTilde x - μ * ψTilde x)
        i.1 = 0) ↔
    (∀ i : Fin (N - 1),
      (layerSpectralMatrix N len ρCoeff vCoeff kSqCoeff *ᵥ ψCoeff) ⟨i.1, by omega⟩ =
        μ * ψCoeff ⟨i.1, by omega⟩) := by
  dsimp only
  have h1 : Mdeg - 1 + 0 ≤ N := by omega
  have h2 : (Mdeg - 1 + 0) - 1 + 0 ≤ N := by omega
  have hsingle_deg : ∀ (a : ℂ) (k : Fin (N + 1)), 0 < k.1 →
      (Pi.single (0 : Fin (N + 1)) a : Fin (N + 1) → ℂ) k = 0 := by
    intro a k hk
    have hne : k ≠ 0 := fun h ↦ by simp [h] at hk
    simp [hne]
  have hsingle_eval : ∀ (a : ℂ) (y : ℝ),
      a = ∑ j : Fin (N + 1),
        (Pi.single (0 : Fin (N + 1)) a : Fin (N + 1) → ℂ) j * (T ℂ j.1).eval (y : ℂ) := by
    intro a y
    rw [Finset.sum_eq_single (0 : Fin (N + 1))]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact chebyshevTauWeakForm_iff_interiorRows hN h1 h2 h3 len
    (Pi.single (0 : Fin (N + 1)) (ρ₀ : ℂ))
    (Pi.single (0 : Fin (N + 1)) ((ρ₀ : ℂ)⁻¹))
    kSqCoeff ψCoeff hψ_deg (hsingle_deg _) (hsingle_deg _) hk_deg
    (fun _ ↦ (ρ₀ : ℂ)) (fun _ ↦ ((ρ₀ : ℂ)⁻¹)) (fun y ↦ kTilde y ^ 2)
    (hsingle_eval (ρ₀ : ℂ)) (hsingle_eval ((ρ₀ : ℂ)⁻¹)) hk_eq μ

/-! ### Section 4: Boundary and Interface Row Vectors (`Eqs. (33)-(37)`) -/

/-- Endpoint evaluation row vector $\mathbf{s}$ at $x = -1$, with $s_k = (-1)^k$
(`Eqs. (33)-(37)` prose). -/
def rowS (N : ℕ) : Fin (N + 1) → ℂ :=
  chebyshevNegOneRow ℂ N

theorem rowS_def (N : ℕ) : rowS N = chebyshevNegOneRow ℂ N := by
  rfl

/-- Endpoint evaluation row vector $\mathbf{t}$ at $x = +1$, with $t_k = 1$
(`Eqs. (33)-(37)` prose). -/
def rowT (N : ℕ) : Fin (N + 1) → ℂ :=
  chebyshevPosOneRow ℂ N

theorem rowT_def (N : ℕ) : rowT N = chebyshevPosOneRow ℂ N := by
  rfl

/-- Chain-rule-corrected water-side interface derivative row vector
$\mathbf{p}_{\mathrm{corr}} = \frac{1}{h\,\rho_w(h)} \mathbf{s} \mathbf{D}$ reflecting
$\frac{\mathrm{d}}{\mathrm{d}z} = -\frac{2}{h}\frac{\mathrm{d}}{\mathrm{d}x_w}$
(with the common $-2$ factor canceled across Eq. `(9)`). -/
noncomputable def rowPCorrected (N : ℕ) (h ρwh : ℝ) : Fin (N + 1) → ℂ :=
  (((h * ρwh : ℝ)⁻¹ : ℝ) : ℂ) • (rowS N ᵥ* chebyshevDiffMatrix ℂ N)

theorem rowPCorrected_def (N : ℕ) (h ρwh : ℝ) :
    rowPCorrected N h ρwh = (((h * ρwh : ℝ)⁻¹ : ℝ) : ℂ) • (rowS N ᵥ* chebyshevDiffMatrix ℂ N) := by
  rfl

/-- Chain-rule-corrected bottom-side interface derivative row vector
$\mathbf{q}_{\mathrm{corr}} = \frac{1}{(H - h)\,\rho_b(h)} \mathbf{t} \mathbf{D}$ reflecting
$\frac{\mathrm{d}}{\mathrm{d}z} = -\frac{2}{H - h}\frac{\mathrm{d}}{\mathrm{d}x_b}$
(with the common $-2$ factor canceled across Eq. `(9)`). -/
noncomputable def rowQCorrected (N : ℕ) (h H ρbh : ℝ) : Fin (N + 1) → ℂ :=
  ((((H - h) * ρbh : ℝ)⁻¹ : ℝ) : ℂ) • (rowT N ᵥ* chebyshevDiffMatrix ℂ N)

theorem rowQCorrected_def (N : ℕ) (h H ρbh : ℝ) :
    rowQCorrected N h H ρbh =
      ((((H - h) * ρbh : ℝ)⁻¹ : ℝ) : ℂ) • (rowT N ᵥ* chebyshevDiffMatrix ℂ N) := by
  rfl

/-- The paper's unscaled water-side interface row $\mathbf{p} = \frac{1}{\rho_w(h)} \mathbf{s}
\mathbf{D}$ (`main.tex`, line 357). -/
noncomputable def rowPUnscaled (N : ℕ) (ρwh : ℝ) : Fin (N + 1) → ℂ :=
  ((ρwh⁻¹ : ℝ) : ℂ) • (rowS N ᵥ* chebyshevDiffMatrix ℂ N)

theorem rowPUnscaled_def (N : ℕ) (ρwh : ℝ) :
    rowPUnscaled N ρwh = ((ρwh⁻¹ : ℝ) : ℂ) • (rowS N ᵥ* chebyshevDiffMatrix ℂ N) := by
  rfl

/-- The paper's unscaled bottom-side interface row $\mathbf{q} = \frac{1}{\rho_b(h)} \mathbf{t}
\mathbf{D}$ (`main.tex`, line 357). -/
noncomputable def rowQUnscaled (N : ℕ) (ρbh : ℝ) : Fin (N + 1) → ℂ :=
  ((ρbh⁻¹ : ℝ) : ℂ) • (rowT N ᵥ* chebyshevDiffMatrix ℂ N)

theorem rowQUnscaled_def (N : ℕ) (ρbh : ℝ) :
    rowQUnscaled N ρbh = ((ρbh⁻¹ : ℝ) : ℂ) • (rowT N ᵥ* chebyshevDiffMatrix ℂ N) := by
  rfl

private lemma chebyshevLayerDeriv_at_aff {len : ℝ} (N : ℕ) (c : Fin (N + 1) → ℂ)
    (aff : ℝ → ℝ) (haff : ∀ y : ℝ, HasDerivAt aff (-(2 / len)) y) (z : ℝ) :
    deriv (fun y : ℝ ↦ ∑ k : Fin (N + 1), c k * (T ℂ k.1).eval (aff y : ℂ)) z =
      ((-(2 / len) : ℝ) : ℂ) *
        (∑ k : Fin (N + 1), Polynomial.C (c k) * T ℂ k.1).derivative.eval (aff z : ℂ) := by
  have hderiv_term :
      ∀ k : Fin (N + 1),
        HasDerivAt (fun y : ℝ ↦ c k * ((T ℂ k.1).eval (aff y : ℂ)))
          (c k * (((-(2 / len) : ℝ) : ℂ) * (T ℂ k.1).derivative.eval (aff z : ℂ))) z := by
    intro k
    have hp := Polynomial.hasDerivAt (T ℂ k.1) (aff z : ℂ)
    have hofReal : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) (aff z) := by
      simpa using (hasDerivAt_id (aff z)).ofReal_comp
    have haffC : HasDerivAt (fun y : ℝ ↦ (aff y : ℂ)) ((-(2 / len) : ℝ) : ℂ) z := by
      have hc := hofReal.scomp z (haff z)
      simpa [Function.comp_def, Complex.real_smul] using hc
    have hcomp := hp.scomp z haffC
    simpa [Function.comp_def, Complex.real_smul, mul_comm] using hcomp.const_mul (c k)
  have hsum :
      HasDerivAt (fun y : ℝ ↦ ∑ k ∈ (Finset.univ : Finset (Fin (N + 1))),
        c k * ((T ℂ k.1).eval (aff y : ℂ)))
        (∑ k ∈ (Finset.univ : Finset (Fin (N + 1))),
          c k * (((-(2 / len) : ℝ) : ℂ) * (T ℂ k.1).derivative.eval (aff z : ℂ))) z :=
    HasDerivAt.fun_sum fun k _ ↦ hderiv_term k
  rw [hsum.deriv, Polynomial.derivative_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- Exact equivalence (`Eqs. (33)-(37)`): for finite Chebyshev layer expansions $\psi_w(z) =
\sum \hat{\psi}_{w,k} T_k(x_w(z))$ and $\psi_b(z) = \sum \hat{\psi}_{b,k} T_k(x_b(z))$ on a
two-layer waveguide `env` with $h > 0$, $H - h > 0$, and positive interface densities
$\rho_w(h), \rho_b(h) \neq 0$, the physical boundary and interface conditions (`Eqs. (5)-(9)`) hold
if and only if the Chebyshev spectral coefficient vectors satisfy the four linear row equations
using `rowT`, `rowS`, `rowPCorrected`, and `rowQCorrected`. -/
theorem boundary_interface_conditions_iff_spectral (env : LayeredEnvironment)
    (bc : BottomBoundaryCondition) (N : ℕ) (ψwCoeff ψbCoeff : Fin (N + 1) → ℂ)
    (hρwh : env.ρw env.h ≠ 0) (hρbh : env.ρb env.h ≠ 0) :
    let ψw : ℝ → ℂ := fun z ↦
      ∑ k : Fin (N + 1), ψwCoeff k * (T ℂ k.1).eval (waterToChebyshev env.h z : ℂ)
    let ψb : ℝ → ℂ := fun z ↦
      ∑ k : Fin (N + 1), ψbCoeff k * (T ℂ k.1).eval (bottomToChebyshev env.h env.H z : ℂ)
    (ψw 0 = 0 ∧
      (match bc with | .free => ψb env.H = 0 | .rigid => deriv ψb env.H = 0) ∧
      ψw env.h = ψb env.h ∧
      ((env.ρw env.h : ℂ)⁻¹) * deriv ψw env.h = ((env.ρb env.h : ℂ)⁻¹) * deriv ψb env.h) ↔
    (rowT N ⬝ᵥ ψwCoeff = 0 ∧
      (match bc with
      | .free => rowS N ⬝ᵥ ψbCoeff = 0
      | .rigid => (rowS N ᵥ* chebyshevDiffMatrix ℂ N) ⬝ᵥ ψbCoeff = 0) ∧
      rowS N ⬝ᵥ ψwCoeff - rowT N ⬝ᵥ ψbCoeff = 0 ∧
      rowPCorrected N env.h (env.ρw env.h) ⬝ᵥ ψwCoeff -
        rowQCorrected N env.h env.H (env.ρb env.h) ⬝ᵥ ψbCoeff = 0) := by
  intro ψw ψb
  have hh0 : env.h ≠ 0 := env.hh.ne'
  have hHh0 : env.H - env.h ≠ 0 := (sub_pos.mpr env.hH).ne'
  have hsum_eval :
      ∀ (c : Fin (N + 1) → ℂ) (a : ℂ),
        (∑ k : Fin (N + 1), c k * (T ℂ k.1).eval a) =
          (∑ k : Fin (N + 1), Polynomial.C (c k) * T ℂ k.1).eval a := by
    intro c a
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hsurf : ψw 0 = rowT N ⬝ᵥ ψwCoeff := by
    simp only [ψw, waterToChebyshev_zero, Complex.ofReal_one]
    rw [hsum_eval ψwCoeff 1]
    exact (chebyshevPosOneRow_dotProduct ℂ N ψwCoeff).symm
  have hbot :
      (match bc with | .free => ψb env.H = 0 | .rigid => deriv ψb env.H = 0) ↔
        (match bc with
        | .free => rowS N ⬝ᵥ ψbCoeff = 0
        | .rigid => (rowS N ᵥ* chebyshevDiffMatrix ℂ N) ⬝ᵥ ψbCoeff = 0) := by
    cases bc
    · simp only [ψb, bottomToChebyshev_right hHh0, Complex.ofReal_neg, Complex.ofReal_one]
      rw [hsum_eval ψbCoeff (-1), ← chebyshevNegOneRow_dotProduct ℂ N ψbCoeff]
      rfl
    · dsimp only
      rw [chebyshevLayerDeriv_at_aff (len := env.H - env.h) N ψbCoeff
        (bottomToChebyshev env.h env.H) hasDerivAt_bottomToChebyshev env.H,
        bottomToChebyshev_right hHh0]
      simp only [Complex.ofReal_neg, Complex.ofReal_one]
      have hdv :
          (∑ k : Fin (N + 1), Polynomial.C (ψbCoeff k) * T ℂ k.1).derivative.eval (-1 : ℂ) =
            (rowS N ᵥ* chebyshevDiffMatrix ℂ N) ⬝ᵥ ψbCoeff :=
        (chebyshevNegOneRow_vecMul_diffMatrix_dotProduct ℂ N ψbCoeff).symm
      rw [hdv]
      have hfac : -((2 / (env.H - env.h) : ℝ) : ℂ) ≠ 0 := by
        rw [neg_ne_zero, Complex.ofReal_ne_zero]
        exact div_ne_zero two_ne_zero hHh0
      exact mul_eq_zero_iff_left hfac
  have hint_p : ψw env.h = ψb env.h ↔ rowS N ⬝ᵥ ψwCoeff - rowT N ⬝ᵥ ψbCoeff = 0 := by
    have hw : ψw env.h = rowS N ⬝ᵥ ψwCoeff := by
      simp only [ψw, waterToChebyshev_right hh0, Complex.ofReal_neg, Complex.ofReal_one]
      rw [hsum_eval ψwCoeff (-1)]
      exact (chebyshevNegOneRow_dotProduct ℂ N ψwCoeff).symm
    have hb : ψb env.h = rowT N ⬝ᵥ ψbCoeff := by
      simp only [ψb, bottomToChebyshev_left hHh0, Complex.ofReal_one]
      rw [hsum_eval ψbCoeff 1]
      exact (chebyshevPosOneRow_dotProduct ℂ N ψbCoeff).symm
    rw [hw, hb, sub_eq_zero]
  have hint_v :
      ((env.ρw env.h : ℂ)⁻¹) * deriv ψw env.h = ((env.ρb env.h : ℂ)⁻¹) * deriv ψb env.h ↔
        rowPCorrected N env.h (env.ρw env.h) ⬝ᵥ ψwCoeff -
          rowQCorrected N env.h env.H (env.ρb env.h) ⬝ᵥ ψbCoeff = 0 := by
    have hdw :
        deriv ψw env.h =
          ((-(2 / env.h) : ℝ) : ℂ) * ((rowS N ᵥ* chebyshevDiffMatrix ℂ N) ⬝ᵥ ψwCoeff) := by
      rw [chebyshevLayerDeriv_at_aff (len := env.h) N ψwCoeff (waterToChebyshev env.h)
        hasDerivAt_waterToChebyshev env.h, waterToChebyshev_right hh0]
      simp only [Complex.ofReal_neg, Complex.ofReal_one]
      rw [← chebyshevNegOneRow_vecMul_diffMatrix_dotProduct ℂ N ψwCoeff]
      rfl
    have hdb :
        deriv ψb env.h =
          ((-(2 / (env.H - env.h)) : ℝ) : ℂ) *
            ((rowT N ᵥ* chebyshevDiffMatrix ℂ N) ⬝ᵥ ψbCoeff) := by
      rw [chebyshevLayerDeriv_at_aff (len := env.H - env.h) N ψbCoeff
        (bottomToChebyshev env.h env.H) hasDerivAt_bottomToChebyshev env.h,
        bottomToChebyshev_left hHh0]
      simp only [Complex.ofReal_one]
      rw [← chebyshevPosOneRow_vecMul_diffMatrix_dotProduct ℂ N ψbCoeff]
      rfl
    have hlhs :
        ((env.ρw env.h : ℂ)⁻¹) * deriv ψw env.h =
          (-2 : ℂ) * (rowPCorrected N env.h (env.ρw env.h) ⬝ᵥ ψwCoeff) := by
      rw [hdw, rowPCorrected, smul_dotProduct, smul_eq_mul]
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      have hρwC : (env.ρw env.h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρwh
      have hhC : (env.h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0
      field_simp [hρwC, hhC]
    have hrhs :
        ((env.ρb env.h : ℂ)⁻¹) * deriv ψb env.h =
          (-2 : ℂ) * (rowQCorrected N env.h env.H (env.ρb env.h) ⬝ᵥ ψbCoeff) := by
      rw [hdb, rowQCorrected, smul_dotProduct, smul_eq_mul]
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sub]
      have hρbC : (env.ρb env.h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρbh
      have hHhC : (env.H - env.h : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne env.hH.ne')
      field_simp [hρbC, hHhC]
    rw [hlhs, hrhs, sub_eq_zero]
    constructor
    · intro h
      have : (-2 : ℂ) ≠ 0 := by norm_num
      exact mul_left_cancel₀ this h
    · intro h
      rw [h]
  rw [hsurf]
  exact and_congr Iff.rfl (and_congr hbot (and_congr hint_p hint_v))

/-! ### Section 5: Jacobian Scaling Analysis for Pre-Eq. (33) Interface Rows -/

/-- Exact characterization of when the paper's unscaled interface equation
$\mathbf{p}\hat{\bm{\psi}}_w - \mathbf{q}\hat{\bm{\psi}}_b = 0$ (pre-Eq. `(33)`) matches true
interface velocity continuity Eq. `(9)` on nonzero-slope Chebyshev layer expansions: it holds for
all $(\hat{\bm{\psi}}_w, \hat{\bm{\psi}}_b)$ satisfying the unscaled equation if and only if
$H = 2h$ (equal water and sediment layer thicknesses). -/
theorem unscaled_interface_eq_iff_mid_interface (h H ρwh ρbh : ℝ) (hh : 0 < h) (hH : h < H)
    (hρwh : ρwh ≠ 0) (hρbh : ρbh ≠ 0) :
    (∀ (N : ℕ) (ψwCoeff ψbCoeff : Fin (N + 1) → ℂ),
      rowPUnscaled N ρwh ⬝ᵥ ψwCoeff - rowQUnscaled N ρbh ⬝ᵥ ψbCoeff = 0 →
      rowPCorrected N h ρwh ⬝ᵥ ψwCoeff - rowQCorrected N h H ρbh ⬝ᵥ ψbCoeff = 0) ↔
    H = 2 * h := by
  have hh0 : h ≠ 0 := hh.ne'
  have hHh0 : H - h ≠ 0 := (sub_pos.mpr hH).ne'
  constructor
  · intro hall
    let ψwCoeff : Fin 2 → ℂ := ![0, (ρwh : ℂ)]
    let ψbCoeff : Fin 2 → ℂ := ![0, (ρbh : ℂ)]
    have hsw : (rowS 1 ᵥ* chebyshevDiffMatrix ℂ 1) ⬝ᵥ ψwCoeff = (ρwh : ℂ) := by
      have h0 := chebyshevNegOneRow_vecMul_diffMatrix_dotProduct ℂ 1 ψwCoeff
      change (rowS 1 ᵥ* chebyshevDiffMatrix ℂ 1) ⬝ᵥ ψwCoeff =
        (∑ k : Fin 2, Polynomial.C (ψwCoeff k) * T ℂ k.1).derivative.eval (-1) at h0
      rw [h0]
      simp [ψwCoeff, Fin.sum_univ_two]
    have htb : (rowT 1 ᵥ* chebyshevDiffMatrix ℂ 1) ⬝ᵥ ψbCoeff = (ρbh : ℂ) := by
      have h0 := chebyshevPosOneRow_vecMul_diffMatrix_dotProduct ℂ 1 ψbCoeff
      change (rowT 1 ᵥ* chebyshevDiffMatrix ℂ 1) ⬝ᵥ ψbCoeff =
        (∑ k : Fin 2, Polynomial.C (ψbCoeff k) * T ℂ k.1).derivative.eval 1 at h0
      rw [h0]
      simp [ψbCoeff, Fin.sum_univ_two]
    have hunscaled :
        rowPUnscaled 1 ρwh ⬝ᵥ ψwCoeff - rowQUnscaled 1 ρbh ⬝ᵥ ψbCoeff = 0 := by
      simp only [rowPUnscaled, rowQUnscaled, smul_dotProduct, smul_eq_mul, hsw, htb]
      have hρwC : (ρwh : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρwh
      have hρbC : (ρbh : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρbh
      simp only [Complex.ofReal_inv]
      rw [inv_mul_cancel₀ hρwC, inv_mul_cancel₀ hρbC, sub_self]
    have hcorr := hall 1 ψwCoeff ψbCoeff hunscaled
    simp only [rowPCorrected, rowQCorrected, smul_dotProduct, smul_eq_mul, hsw, htb,
      Complex.ofReal_inv, Complex.ofReal_mul] at hcorr
    have hρwC : (ρwh : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρwh
    have hρbC : (ρbh : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρbh
    have hinv_eq : (h : ℂ)⁻¹ = ((H - h : ℝ) : ℂ)⁻¹ := by
      have hsub : (h : ℂ)⁻¹ * ((ρwh : ℂ)⁻¹ * (ρwh : ℂ)) -
          ((H - h : ℝ) : ℂ)⁻¹ * ((ρbh : ℂ)⁻¹ * (ρbh : ℂ)) = 0 := by
        convert hcorr using 1
        ring
      rw [inv_mul_cancel₀ hρwC, inv_mul_cancel₀ hρbC, mul_one, mul_one, sub_eq_zero] at hsub
      exact hsub
    have hreal_eq : h = H - h := by
      have := inv_inj.mp hinv_eq
      exact Complex.ofReal_injective this
    linarith
  · intro hH2 N ψwCoeff ψbCoeff hunscaled
    have hHh : H - h = h := by linarith
    have hscale_w :
        rowPCorrected N h ρwh ⬝ᵥ ψwCoeff =
          ((h⁻¹ : ℝ) : ℂ) * (rowPUnscaled N ρwh ⬝ᵥ ψwCoeff) := by
      simp only [rowPCorrected, rowPUnscaled, smul_dotProduct, smul_eq_mul,
        Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
      ring
    have hscale_b :
        rowQCorrected N h H ρbh ⬝ᵥ ψbCoeff =
          ((h⁻¹ : ℝ) : ℂ) * (rowQUnscaled N ρbh ⬝ᵥ ψbCoeff) := by
      simp only [rowQCorrected, rowQUnscaled, smul_dotProduct, smul_eq_mul, hHh,
        Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
      ring
    rw [hscale_w, hscale_b, ← mul_sub, hunscaled, mul_zero]

/-- Explicit numerical counterexample (`h = 100`, `H = 150`, matching Example 3/4 geometry)
showing that the paper's unscaled pre-Eq. `(33)` interface rows vanish on `(![0, 1], ![0, 2])`
while physical interface velocity continuity Eq. `(9)` is violated. -/
theorem unscaled_interface_counterexample :
    let h : ℝ := 100
    let H : ℝ := 150
    let ρwh : ℝ := 1
    let ρbh : ℝ := 2
    let ψwCoeff : Fin 2 → ℂ := ![0, 1]
    let ψbCoeff : Fin 2 → ℂ := ![0, 2]
    rowPUnscaled 1 ρwh ⬝ᵥ ψwCoeff - rowQUnscaled 1 ρbh ⬝ᵥ ψbCoeff = 0 ∧
      rowPCorrected 1 h ρwh ⬝ᵥ ψwCoeff - rowQCorrected 1 h H ρbh ⬝ᵥ ψbCoeff ≠ 0 := by
  have hsw : (rowS 1 ᵥ* chebyshevDiffMatrix ℂ 1) ⬝ᵥ (![0, 1] : Fin 2 → ℂ) = 1 := by
    have h0 := chebyshevNegOneRow_vecMul_diffMatrix_dotProduct ℂ 1 ![0, 1]
    change (rowS 1 ᵥ* chebyshevDiffMatrix ℂ 1) ⬝ᵥ ![0, 1] =
      (∑ k : Fin 2, Polynomial.C ((![0, 1] : Fin 2 → ℂ) k) * T ℂ k.1).derivative.eval (-1) at h0
    rw [h0]
    simp [Fin.sum_univ_two]
  have htb : (rowT 1 ᵥ* chebyshevDiffMatrix ℂ 1) ⬝ᵥ (![0, 2] : Fin 2 → ℂ) = 2 := by
    have h0 := chebyshevPosOneRow_vecMul_diffMatrix_dotProduct ℂ 1 ![0, 2]
    change (rowT 1 ᵥ* chebyshevDiffMatrix ℂ 1) ⬝ᵥ ![0, 2] =
      (∑ k : Fin 2, Polynomial.C ((![0, 2] : Fin 2 → ℂ) k) * T ℂ k.1).derivative.eval 1 at h0
    rw [h0]
    simp [Fin.sum_univ_two]
  constructor
  · simp only [rowPUnscaled, rowQUnscaled, smul_dotProduct, smul_eq_mul, hsw, htb]
    norm_num
  · simp only [rowPCorrected, rowQCorrected, smul_dotProduct, smul_eq_mul, hsw, htb]
    norm_num

end Papers.arxiv_2010_06228

end
