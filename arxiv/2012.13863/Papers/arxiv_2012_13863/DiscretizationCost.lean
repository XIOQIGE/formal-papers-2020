module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Longfei Gao, Omar Ghattas, and David Keyes, "Nonuniform 3D finite difference elastic wave
simulation on staggered grids", arXiv:2012.13863 (v1), https://arxiv.org/abs/2012.13863v1.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Wave-Speed Discretization Parameters and Layer-Wise Cost Efficiency

Formalization of the spatial wavelength-resolution formulas, Courant--Friedrichs--Lewy (CFL)
time-step constraints, general uniform-versus-layered discretization inequalities, the five-region
cost-reduction thought experiment, and the quantitative discretization parameter and space-time
cost-ratio calculations for the four-layer and overthrust benchmarks of Longfei Gao, Omar Ghattas,
and David Keyes, *"Nonuniform 3D finite difference elastic wave simulation on staggered grids"*,
`arXiv:2012.13863v1`.

## Main declarations

* **Uniform discretization parameters**: `minWavelength`, `uniformGridSpacing`,
  `pointsPerWavelength`, `cflTimeStep`, `uniformTimeStep`, `uniformGridSpacing_eq_div_mul`,
  `uniformTimeStep_eq_contrast` (in `Papers.arxiv_2012_13863`).
* **Layer-wise discretization parameters and general efficiency bounds**: `layerMinWavelength`,
  `layerGridSpacing`, `prescribedLayeredTimeStep`, `layeredTimeStep`, `domainMinSpeed`,
  `domainMaxSpeed`, `layeredTimeStep_eq_contrast_min`, `uniformGridSpacing_le_layerGridSpacing`,
  `uniformGridSpacing_lt_layerGridSpacing_iff`, `uniformTimeStep_le_layeredTimeStep`,
  `uniformTimeStep_lt_layeredTimeStep_iff`, `uniformSpatialCost`, `prescribedSpatialCost`,
  `layeredSpatialCost`, `uniformSpaceTimeCost`, `layeredSpaceTimeCost`,
  `layeredSpatialCost_sum_le`, `layeredSpaceTimeCost_sum_le`.
* **Five-region thought experiment**: `thoughtRegionMinSpeed`, `thoughtRegionMaxSpeed`,
  `thoughtUniform_spaceTimeCost`, `thoughtTwoLayer_spaceTimeCost`,
  `thoughtTwoLayer_reductionFactor_bounds`, `thoughtThreeLayer_spaceTimeCost`,
  `thoughtThreeLayer_reductionFactor_bounds`.
* **Four-layer and overthrust benchmark parameter tables**: `table1Cs`, `table1Cp`, `table1Rho`,
  `cfl3DFactor`, `table1_layerGridSpacing`, `table1_interfaceRatios`,
  `table1_layeredTimeStep_bounds`, `table1_uniformTimeStep_bounds`, `table1_spatialCostRatio`,
  `table1_timeStepRatio`, `table1_spaceTimeCostRatio`, `overthrust_exactTimeSteps`,
  `overthrust_spatialCostRatio`, `overthrust_spaceTimeCostRatio_bounds`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.13863v1`):

* Appendix A: `\eqref{appendix_lambda}` (`minWavelength`),
  `\eqref{appendix_Delta_x}` (`uniformGridSpacing`, `uniformGridSpacing_eq_div_mul`),
  `\eqref{appendix_Delta_t}` (`cflTimeStep`, `uniformTimeStep`, `uniformTimeStep_eq_contrast`),
  `\eqref{appendix_Delta_x_i}` (`layerMinWavelength`, `layerGridSpacing`,
  `layerGridSpacing_eq_div_mul`), `\eqref{appendix_Delta_t_i}` (`layeredTimeStep`,
  `layeredTimeStep_eq_contrast_min`, `uniformGridSpacing_le_layerGridSpacing`,
  `uniformTimeStep_le_layeredTimeStep`, `layeredSpatialCost_sum_le`,
  `layeredSpaceTimeCost_sum_le`), and Figure A1 with equations
  `\eqref{total_grid_points_layer_model_1}`, `\eqref{total_grid_points_layer_model_2}`,
  `\eqref{total_grid_points_layer_model_3}` (`thoughtRegionMinSpeed`, `thoughtRegionMaxSpeed`,
  `thoughtUniform_spaceTimeCost`, `thoughtTwoLayer_spaceTimeCost`,
  `thoughtThreeLayer_spaceTimeCost`, and their reduction factors).
* Section 3.1 (, Table 1 , Table 2
  ): `table1Cs`, `table1Cp`, `table1Rho`,
  `table1_layerGridSpacing`, `table1_interfaceRatios`, `table1_layeredTimeStep_bounds`,
  `table1_uniformTimeStep_bounds`, `table1_spatialCostRatio`, `table1_timeStepRatio`,
  `table1_spaceTimeCostRatio`.
* Section 3.2 (, Table 3 ):
  `overthrustMinCs`, `overthrustMaxCp`, `overthrustDx`, `overthrust_interfaceRatios`,
  `overthrust_exactTimeSteps`, `overthrust_layeredTimeStep_bounds`,
  `overthrust_uniformTimeStep_bounds`, `overthrust_spatialCostRatio`,
  `overthrust_timeStepRatio_bounds`, `overthrust_spaceTimeCostRatio_bounds`.

## Formalization Notes

None. Formalization note on 3D CFL normalization: Appendix A writes $\mathbb{C}_{\mathrm{CFL}}$ for
the combined scheme constant in $\Delta t = \mathbb{C}_{\mathrm{CFL}} \Delta x / c_{\max}$, while
Sections 3.1 and 3.2 report the 1D Courant number $0.8$ (comparing it against Levander's
fourth-order 1D interior stencil limit $6/7 \approx 0.857$) and include the standard 3D isotropic
grid factor $1/\sqrt{3}$ when evaluating $\Delta t$ in seconds ($\mathbb{C}_{\mathrm{CFL,3D}} =
0.8 / \sqrt{3}$, represented by `cfl3DFactor`). All temporal and space-time step ratios cancel the
positive CFL prefactor identically.
-/

@[expose] public section

namespace Papers.arxiv_2012_13863

/-! ### Private Lattice and Square-Root Helpers -/

private lemma finset_inf'_const_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {a : ℝ}
    (ha : 0 ≤ a) (g : ι → ℝ) : s.inf' hs (fun i ↦ a * g i) = a * s.inf' hs g := by
  obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_inf' hs g
  refine le_antisymm ((Finset.inf'_le (fun i ↦ a * g i) hk).trans_eq (by rw [← hk_eq])) ?_
  exact Finset.le_inf' hs (fun i ↦ a * g i) fun i hi ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le g hi) ha

private lemma fin_univ_inf'_eq_of_forall_le {n : ℕ} {g : Fin n → ℝ} {v : ℝ} (hn : 0 < n)
    (k : Fin n) (hk : g k = v) (hle : ∀ i : Fin n, v ≤ g i) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) g = v :=
  le_antisymm ((Finset.inf'_le g (Finset.mem_univ k)).trans_eq hk)
    (Finset.le_inf' _ g fun i _ ↦ hle i)

private lemma fin_univ_sup'_eq_of_forall_le {n : ℕ} {g : Fin n → ℝ} {v : ℝ} (hn : 0 < n)
    (k : Fin n) (hk : g k = v) (hle : ∀ i : Fin n, g i ≤ v) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) g = v :=
  le_antisymm (Finset.sup'_le _ g fun i _ ↦ hle i)
    (hk.symm.trans_le (Finset.le_sup' g (Finset.mem_univ k)))

private lemma sqrt_three_bounds : (989 : ℝ) / 571 < Real.sqrt 3 ∧ Real.sqrt 3 < 1351 / 780 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 989 / 571)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1351 / 780)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma cfl3D_mul_bounds {r lo hi : ℝ} (hr : 0 < r)
    (hlo : lo < (4 / 5) / (1351 / 780) * r) (hhi : (4 / 5) / (989 / 571) * r < hi) :
    lo < (4 / 5) / Real.sqrt 3 * r ∧ (4 / 5) / Real.sqrt 3 * r < hi := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨hlo.trans (mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (by norm_num) hs_pos hs_hi) hr),
    lt_trans (mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (by norm_num) (by norm_num) hs_lo) hr)
      hhi⟩

/-! ### Uniform Discretization Parameter Formulas -/

/-- Minimum wavelength $\lambda_{\min} = c_{\min} / f$ of waves with minimum propagation speed
`cMin` and maximum simulated frequency `f`. -/
noncomputable def minWavelength (cMin f : ℝ) : ℝ := cMin / f

/-- Unfolding identity for `minWavelength`. -/
theorem minWavelength_def (cMin f : ℝ) : minWavelength cMin f = cMin / f := by rfl

@[simp, grind =]
theorem minWavelength_zero_left (f : ℝ) : minWavelength 0 f = 0 := by simp [minWavelength]

/-- Strict positivity of `minWavelength` for positive wave speed and positive frequency. -/
theorem minWavelength_pos {cMin f : ℝ} (hc : 0 < cMin) (hf : 0 < f) : 0 < minWavelength cMin f := by
  exact div_pos hc hf

/-- Uniform spatial grid spacing $\Delta x = \lambda_{\min} / N_{\mathrm{ppw}}$ determined by
resolving the minimum wavelength with `nPpw` grid points per wavelength. -/
noncomputable def uniformGridSpacing (cMin f nPpw : ℝ) : ℝ := minWavelength cMin f / nPpw

/-- Unfolding identity for `uniformGridSpacing`. -/
theorem uniformGridSpacing_def (cMin f nPpw : ℝ) :
    uniformGridSpacing cMin f nPpw = minWavelength cMin f / nPpw := by rfl

/-- Algebraic simplification $\Delta x = c_{\min} / (f \cdot N_{\mathrm{ppw}})$ for uniform spatial
grid spacing. -/
theorem uniformGridSpacing_eq_div_mul (cMin f nPpw : ℝ) :
    uniformGridSpacing cMin f nPpw = cMin / (f * nPpw) := by exact div_div cMin f nPpw

@[simp, grind =]
theorem uniformGridSpacing_zero_left (f nPpw : ℝ) : uniformGridSpacing 0 f nPpw = 0 := by
  simp [uniformGridSpacing]

/-- Strict positivity of `uniformGridSpacing` when `cMin`, `f`, and `nPpw` are positive. -/
theorem uniformGridSpacing_pos {cMin f nPpw : ℝ} (hc : 0 < cMin) (hf : 0 < f) (hn : 0 < nPpw) :
    0 < uniformGridSpacing cMin f nPpw := by rw [uniformGridSpacing_eq_div_mul]; positivity

/-- Monotonicity of `uniformGridSpacing` in minimum speed for nonnegative `f` and `nPpw`. -/
theorem uniformGridSpacing_mono_left {c₁ c₂ f nPpw : ℝ} (hf : 0 ≤ f) (hn : 0 ≤ nPpw)
    (hc : c₁ ≤ c₂) : uniformGridSpacing c₁ f nPpw ≤ uniformGridSpacing c₂ f nPpw := by
  rw [uniformGridSpacing_eq_div_mul, uniformGridSpacing_eq_div_mul]
  exact div_le_div_of_nonneg_right hc (mul_nonneg hf hn)

/-- Grid points per minimum wavelength $N_{\mathrm{ppw}} = \lambda_{\min} / \Delta x$ at `dx`. -/
noncomputable def pointsPerWavelength (cMin f dx : ℝ) : ℝ := minWavelength cMin f / dx

/-- Unfolding identity for `pointsPerWavelength`. -/
theorem pointsPerWavelength_def (cMin f dx : ℝ) :
    pointsPerWavelength cMin f dx = minWavelength cMin f / dx := by rfl

/-- Algebraic simplification $N_{\mathrm{ppw}} = c_{\min} / (f \cdot \Delta x)$. -/
theorem pointsPerWavelength_eq_div_mul (cMin f dx : ℝ) :
    pointsPerWavelength cMin f dx = cMin / (f * dx) := by exact div_div cMin f dx

@[simp, grind =]
theorem pointsPerWavelength_uniformGridSpacing {cMin f : ℝ} (hc : cMin ≠ 0) (hf : f ≠ 0)
    (nPpw : ℝ) : pointsPerWavelength cMin f (uniformGridSpacing cMin f nPpw) = nPpw := by
  exact div_div_cancel₀ (div_ne_zero hc hf)

/-- Courant--Friedrichs--Lewy time step $\Delta t = \mathbb{C}_{\mathrm{CFL}} \cdot (\Delta x /
c_{\max})$ determined by CFL factor `cCfl`, grid spacing `dx`, and maximum speed `cMax`. -/
noncomputable def cflTimeStep (cCfl dx cMax : ℝ) : ℝ := cCfl * (dx / cMax)

/-- Unfolding identity for `cflTimeStep`. -/
theorem cflTimeStep_def (cCfl dx cMax : ℝ) : cflTimeStep cCfl dx cMax = cCfl * (dx / cMax) := by rfl

@[simp, grind =]
theorem cflTimeStep_zero_left (dx cMax : ℝ) : cflTimeStep 0 dx cMax = 0 := by simp [cflTimeStep]

/-- Strict positivity of `cflTimeStep` when `cCfl`, `dx`, and `cMax` are positive. -/
theorem cflTimeStep_pos {cCfl dx cMax : ℝ} (hCfl : 0 < cCfl) (hdx : 0 < dx) (hcMax : 0 < cMax) :
    0 < cflTimeStep cCfl dx cMax := by rw [cflTimeStep_def]; positivity

/-- Uniform-grid CFL time step obtained by combining `cflTimeStep` with `uniformGridSpacing`. -/
noncomputable def uniformTimeStep (cCfl f nPpw cMin cMax : ℝ) : ℝ :=
  cflTimeStep cCfl (uniformGridSpacing cMin f nPpw) cMax

/-- Unfolding identity for `uniformTimeStep`. -/
theorem uniformTimeStep_def (cCfl f nPpw cMin cMax : ℝ) :
    uniformTimeStep cCfl f nPpw cMin cMax =
      cflTimeStep cCfl (uniformGridSpacing cMin f nPpw) cMax := by rfl

/-- Factorization $\Delta t = (\mathbb{C}_{\mathrm{CFL}} / (f \cdot N_{\mathrm{ppw}})) \cdot
(c_{\min} / c_{\max})$ separating discretization constants from medium wave-speed contrast. -/
theorem uniformTimeStep_eq_contrast (cCfl f nPpw cMin cMax : ℝ) :
    uniformTimeStep cCfl f nPpw cMin cMax = (cCfl / (f * nPpw)) * (cMin / cMax) := by
  rw [uniformTimeStep_def, cflTimeStep_def, uniformGridSpacing_eq_div_mul]; ring

/-- Equivalent form $\Delta t = (\mathbb{C}_{\mathrm{CFL}} / (f \cdot N_{\mathrm{ppw}})) /
(c_{\max} / c_{\min})$ exhibiting inverse dependence on $c_{\max} / c_{\min}$. -/
theorem uniformTimeStep_eq_div_speedContrast (cCfl f nPpw cMin cMax : ℝ) :
    uniformTimeStep cCfl f nPpw cMin cMax = (cCfl / (f * nPpw)) / (cMax / cMin) := by
  rw [uniformTimeStep_eq_contrast, div_div_eq_mul_div, mul_div_assoc]

/-- Strict positivity of `uniformTimeStep` when all discretization constants and speeds are
positive. -/
theorem uniformTimeStep_pos {cCfl f nPpw cMin cMax : ℝ} (hCfl : 0 < cCfl) (hf : 0 < f)
    (hn : 0 < nPpw) (hcMin : 0 < cMin) (hcMax : 0 < cMax) :
    0 < uniformTimeStep cCfl f nPpw cMin cMax := by
  exact cflTimeStep_pos hCfl (uniformGridSpacing_pos hcMin hf hn) hcMax

/-! ### Layer-Wise Discretization Parameters and General Efficiency Bounds -/

/-- Minimum wavelength $\lambda_{\min}^i = c_{\min}^i / f$ within layer `i`. -/
noncomputable def layerMinWavelength {nL : ℕ} (cMinLayer : Fin nL → ℝ) (f : ℝ) (i : Fin nL) : ℝ :=
  minWavelength (cMinLayer i) f

/-- Unfolding identity for `layerMinWavelength`. -/
theorem layerMinWavelength_def {nL : ℕ} (cMinLayer : Fin nL → ℝ) (f : ℝ) :
    layerMinWavelength cMinLayer f = fun i ↦ minWavelength (cMinLayer i) f := by rfl

@[simp, grind =]
theorem layerMinWavelength_apply {nL : ℕ} (cMinLayer : Fin nL → ℝ) (f : ℝ) (i : Fin nL) :
    layerMinWavelength cMinLayer f i = minWavelength (cMinLayer i) f := by rfl

/-- Spatial grid spacing $\Delta x^i = \lambda_{\min}^i / N_{\mathrm{ppw}}$ within layer `i` when
resolving the layer-wise minimum wavelength with `nPpw` points per wavelength. -/
noncomputable def layerGridSpacing {nL : ℕ} (cMinLayer : Fin nL → ℝ) (f nPpw : ℝ) (i : Fin nL) :
    ℝ := uniformGridSpacing (cMinLayer i) f nPpw

/-- Unfolding identity for `layerGridSpacing`. -/
theorem layerGridSpacing_def {nL : ℕ} (cMinLayer : Fin nL → ℝ) (f nPpw : ℝ) :
    layerGridSpacing cMinLayer f nPpw = fun i ↦ uniformGridSpacing (cMinLayer i) f nPpw := by rfl

@[simp, grind =]
theorem layerGridSpacing_apply {nL : ℕ} (cMinLayer : Fin nL → ℝ) (f nPpw : ℝ) (i : Fin nL) :
    layerGridSpacing cMinLayer f nPpw i = uniformGridSpacing (cMinLayer i) f nPpw := by rfl

/-- Layer grid spacing formula $\Delta x^i = c_{\min}^i / (f \cdot N_{\mathrm{ppw}})$. -/
theorem layerGridSpacing_eq_div_mul {nL : ℕ} (cMinLayer : Fin nL → ℝ) (f nPpw : ℝ) (i : Fin nL) :
    layerGridSpacing cMinLayer f nPpw i = cMinLayer i / (f * nPpw) := by
  exact uniformGridSpacing_eq_div_mul (cMinLayer i) f nPpw

/-- Strict positivity of `layerGridSpacing` in layer `i` when `cMinLayer i`, `f`, and `nPpw` are
positive. -/
theorem layerGridSpacing_pos {nL : ℕ} {cMinLayer : Fin nL → ℝ} {f nPpw : ℝ} {i : Fin nL}
    (hc : 0 < cMinLayer i) (hf : 0 < f) (hn : 0 < nPpw) :
    0 < layerGridSpacing cMinLayer f nPpw i := by exact uniformGridSpacing_pos hc hf hn

/-- Global CFL time step $\Delta t = \mathbb{C}_{\mathrm{CFL}} \min_i (\Delta x^i / c_{\max}^i)$
for a domain partitioned into `nL > 0` layers with prescribed spatial grid spacings `dx`. -/
noncomputable def prescribedLayeredTimeStep {nL : ℕ} (hL : 0 < nL) (cCfl : ℝ)
    (dx cMaxLayer : Fin nL → ℝ) : ℝ :=
  cCfl * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩) (fun i ↦ dx i / cMaxLayer i)

/-- Unfolding identity for `prescribedLayeredTimeStep`. -/
theorem prescribedLayeredTimeStep_def {nL : ℕ} (hL : 0 < nL) (cCfl : ℝ)
    (dx cMaxLayer : Fin nL → ℝ) : prescribedLayeredTimeStep hL cCfl dx cMaxLayer =
      cCfl * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩)
        (fun i ↦ dx i / cMaxLayer i) := by rfl

/-- Strict positivity of `prescribedLayeredTimeStep` when `cCfl` and all layer spacings and
maximum speeds are positive. -/
theorem prescribedLayeredTimeStep_pos {nL : ℕ} (hL : 0 < nL) {cCfl : ℝ} (hCfl : 0 < cCfl)
    {dx cMaxLayer : Fin nL → ℝ} (hdx : ∀ i, 0 < dx i) (hcMax : ∀ i, 0 < cMaxLayer i) :
    0 < prescribedLayeredTimeStep hL cCfl dx cMaxLayer := by
  rw [prescribedLayeredTimeStep_def]
  exact mul_pos hCfl ((Finset.lt_inf'_iff _).mpr fun i _ ↦ div_pos (hdx i) (hcMax i))

/-- Global CFL time step $\Delta t = \mathbb{C}_{\mathrm{CFL}} \min_i (\Delta x^i / c_{\max}^i)$
for a domain partitioned into `nL > 0` layers with spacings `layerGridSpacing cMinLayer f nPpw`. -/
noncomputable def layeredTimeStep {nL : ℕ} (hL : 0 < nL) (cCfl f nPpw : ℝ)
    (cMinLayer cMaxLayer : Fin nL → ℝ) : ℝ :=
  cCfl * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩)
    (fun i ↦ layerGridSpacing cMinLayer f nPpw i / cMaxLayer i)

/-- Unfolding identity for `layeredTimeStep`. -/
theorem layeredTimeStep_def {nL : ℕ} (hL : 0 < nL) (cCfl f nPpw : ℝ)
    (cMinLayer cMaxLayer : Fin nL → ℝ) : layeredTimeStep hL cCfl f nPpw cMinLayer cMaxLayer =
      cCfl * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩)
        (fun i ↦ layerGridSpacing cMinLayer f nPpw i / cMaxLayer i) := by rfl

/-- Agreement between `layeredTimeStep` and `prescribedLayeredTimeStep` on `layerGridSpacing`. -/
theorem layeredTimeStep_eq_prescribed {nL : ℕ} (hL : 0 < nL) (cCfl f nPpw : ℝ)
    (cMinLayer cMaxLayer : Fin nL → ℝ) : layeredTimeStep hL cCfl f nPpw cMinLayer cMaxLayer =
      prescribedLayeredTimeStep hL cCfl (layerGridSpacing cMinLayer f nPpw) cMaxLayer := by rfl

/-- Contrast-minimum representation $\Delta t = (\mathbb{C}_{\mathrm{CFL}} / (f \cdot
N_{\mathrm{ppw}})) \cdot \min_i (c_{\min}^i / c_{\max}^i)$ for `layeredTimeStep` when `f > 0` and
`nPpw > 0`. -/
theorem layeredTimeStep_eq_contrast_min {nL : ℕ} (hL : 0 < nL) {f nPpw : ℝ} (hf : 0 < f)
    (hn : 0 < nPpw) (cCfl : ℝ) (cMinLayer cMaxLayer : Fin nL → ℝ) :
    layeredTimeStep hL cCfl f nPpw cMinLayer cMaxLayer =
      (cCfl / (f * nPpw)) * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩)
        (fun i ↦ cMinLayer i / cMaxLayer i) := by
  have hinv : 0 ≤ (f * nPpw)⁻¹ := by positivity
  have hfun : (fun i ↦ layerGridSpacing cMinLayer f nPpw i / cMaxLayer i) =
      fun i ↦ (f * nPpw)⁻¹ * (cMinLayer i / cMaxLayer i) := by
    ext i; rw [layerGridSpacing_eq_div_mul]; ring
  rw [layeredTimeStep_def, hfun, finset_inf'_const_mul _ _ hinv]; ring

/-- Minimum-over-layers representation $\Delta t = \min_i \mathbb{C}_{\mathrm{CFL}} (\Delta x^i /
c_{\max}^i)$ when `0 ≤ cCfl`. -/
theorem layeredTimeStep_eq_inf'_cflTimeStep {nL : ℕ} (hL : 0 < nL) {cCfl : ℝ} (hCfl : 0 ≤ cCfl)
    (f nPpw : ℝ) (cMinLayer cMaxLayer : Fin nL → ℝ) :
    layeredTimeStep hL cCfl f nPpw cMinLayer cMaxLayer =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩)
        (fun i ↦ cflTimeStep cCfl (layerGridSpacing cMinLayer f nPpw i) (cMaxLayer i)) := by
  exact (finset_inf'_const_mul Finset.univ _ hCfl
    (fun i ↦ layerGridSpacing cMinLayer f nPpw i / cMaxLayer i)).symm

/-- Strict positivity of `layeredTimeStep` when `cCfl`, `f`, `nPpw`, and all layer speed bounds
are positive. -/
theorem layeredTimeStep_pos {nL : ℕ} (hL : 0 < nL) {cCfl f nPpw : ℝ} (hCfl : 0 < cCfl)
    (hf : 0 < f) (hn : 0 < nPpw) {cMinLayer cMaxLayer : Fin nL → ℝ}
    (hcMin : ∀ i, 0 < cMinLayer i) (hcMax : ∀ i, 0 < cMaxLayer i) :
    0 < layeredTimeStep hL cCfl f nPpw cMinLayer cMaxLayer := by
  exact prescribedLayeredTimeStep_pos hL hCfl (fun i ↦ layerGridSpacing_pos (hcMin i) hf hn) hcMax

/-- Global minimum wave speed $\min_i c_{\min}^i$ across `nL > 0` layers. -/
noncomputable def domainMinSpeed {nL : ℕ} (hL : 0 < nL) (cMinLayer : Fin nL → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩) cMinLayer

/-- Unfolding identity for `domainMinSpeed`. -/
theorem domainMinSpeed_def {nL : ℕ} (hL : 0 < nL) (cMinLayer : Fin nL → ℝ) :
    domainMinSpeed hL cMinLayer =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩) cMinLayer := by rfl

/-- Global maximum wave speed $\max_i c_{\max}^i$ across `nL > 0` layers. -/
noncomputable def domainMaxSpeed {nL : ℕ} (hL : 0 < nL) (cMaxLayer : Fin nL → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩) cMaxLayer

/-- Unfolding identity for `domainMaxSpeed`. -/
theorem domainMaxSpeed_def {nL : ℕ} (hL : 0 < nL) (cMaxLayer : Fin nL → ℝ) :
    domainMaxSpeed hL cMaxLayer =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩) cMaxLayer := by rfl

/-- Every layer minimum speed is bounded below by `domainMinSpeed`. -/
theorem domainMinSpeed_le {nL : ℕ} (hL : 0 < nL) (cMinLayer : Fin nL → ℝ) (i : Fin nL) :
    domainMinSpeed hL cMinLayer ≤ cMinLayer i := by exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Every layer maximum speed is bounded above by `domainMaxSpeed`. -/
theorem le_domainMaxSpeed {nL : ℕ} (hL : 0 < nL) (cMaxLayer : Fin nL → ℝ) (i : Fin nL) :
    cMaxLayer i ≤ domainMaxSpeed hL cMaxLayer := by exact Finset.le_sup' _ (Finset.mem_univ i)

/-- Strict positivity of `domainMinSpeed` when every layer minimum speed is positive. -/
theorem domainMinSpeed_pos {nL : ℕ} (hL : 0 < nL) {cMinLayer : Fin nL → ℝ}
    (hc : ∀ i, 0 < cMinLayer i) : 0 < domainMinSpeed hL cMinLayer := by
  exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hc i

/-- Strict positivity of `domainMaxSpeed` when every layer maximum speed is positive. -/
theorem domainMaxSpeed_pos {nL : ℕ} (hL : 0 < nL) {cMaxLayer : Fin nL → ℝ}
    (hc : ∀ i, 0 < cMaxLayer i) : 0 < domainMaxSpeed hL cMaxLayer := by
  exact (hc ⟨0, hL⟩).trans_le (le_domainMaxSpeed hL cMaxLayer ⟨0, hL⟩)

/-- Ordering `domainMinSpeed ≤ domainMaxSpeed` whenever `cMinLayer i ≤ cMaxLayer i` for all `i`. -/
theorem domainMinSpeed_le_domainMaxSpeed {nL : ℕ} (hL : 0 < nL) {cMinLayer cMaxLayer : Fin nL → ℝ}
    (hc : ∀ i, cMinLayer i ≤ cMaxLayer i) :
    domainMinSpeed hL cMinLayer ≤ domainMaxSpeed hL cMaxLayer := by
  exact (domainMinSpeed_le hL cMinLayer ⟨0, hL⟩).trans
    ((hc ⟨0, hL⟩).trans (le_domainMaxSpeed hL cMaxLayer ⟨0, hL⟩))

/-- Every layer's grid spacing is at least as coarse as the global uniform grid spacing determined
by `domainMinSpeed`. -/
theorem uniformGridSpacing_le_layerGridSpacing {nL : ℕ} (hL : 0 < nL) {f nPpw : ℝ} (hf : 0 < f)
    (hn : 0 < nPpw) (cMinLayer : Fin nL → ℝ) (i : Fin nL) :
    uniformGridSpacing (domainMinSpeed hL cMinLayer) f nPpw ≤
      layerGridSpacing cMinLayer f nPpw i := by
  exact uniformGridSpacing_mono_left hf.le hn.le (domainMinSpeed_le hL cMinLayer i)

/-- Layer `i` admits a strictly coarser spatial grid spacing than the global uniform grid if and
only if its minimum wave speed strictly exceeds `domainMinSpeed`. -/
theorem uniformGridSpacing_lt_layerGridSpacing_iff {nL : ℕ} (hL : 0 < nL) {f nPpw : ℝ}
    (hf : 0 < f) (hn : 0 < nPpw) (cMinLayer : Fin nL → ℝ) (i : Fin nL) :
    uniformGridSpacing (domainMinSpeed hL cMinLayer) f nPpw <
      layerGridSpacing cMinLayer f nPpw i ↔ domainMinSpeed hL cMinLayer < cMinLayer i := by
  rw [layerGridSpacing_eq_div_mul, uniformGridSpacing_eq_div_mul]
  exact div_lt_div_iff_of_pos_right (mul_pos hf hn)

/-- CFL relaxation inequality: for positive `cCfl`, `f`, `nPpw`, and physically ordered positive
layer speeds `0 < cMinLayer i ≤ cMaxLayer i`, the layered CFL time step is at least as large as
the global uniform CFL time step. -/
theorem uniformTimeStep_le_layeredTimeStep {nL : ℕ} (hL : 0 < nL) {cCfl f nPpw : ℝ}
    (hCfl : 0 < cCfl) (hf : 0 < f) (hn : 0 < nPpw) {cMinLayer cMaxLayer : Fin nL → ℝ}
    (hc : ∀ i, 0 < cMinLayer i ∧ cMinLayer i ≤ cMaxLayer i) :
    uniformTimeStep cCfl f nPpw (domainMinSpeed hL cMinLayer) (domainMaxSpeed hL cMaxLayer) ≤
      layeredTimeStep hL cCfl f nPpw cMinLayer cMaxLayer := by
  rw [uniformTimeStep_eq_contrast, layeredTimeStep_eq_contrast_min hL hf hn]
  refine mul_le_mul_of_nonneg_left (Finset.le_inf' _ _ fun i _ ↦ ?_) (by positivity)
  have hcMinPos : 0 < domainMinSpeed hL cMinLayer := domainMinSpeed_pos hL fun j ↦ (hc j).1
  have hcMax_i : 0 < cMaxLayer i := (hc i).1.trans_le (hc i).2
  exact (div_le_div_of_nonneg_left hcMinPos.le hcMax_i (le_domainMaxSpeed hL cMaxLayer i)).trans
    (div_le_div_of_nonneg_right (domainMinSpeed_le hL cMinLayer i) hcMax_i.le)

/-- Strict CFL relaxation occurs if and only if the global speed ratio `domainMinSpeed /
domainMaxSpeed` is strictly smaller than $\min_i (c_{\min}^i / c_{\max}^i)$. -/
theorem uniformTimeStep_lt_layeredTimeStep_iff {nL : ℕ} (hL : 0 < nL) {cCfl f nPpw : ℝ}
    (hCfl : 0 < cCfl) (hf : 0 < f) (hn : 0 < nPpw) (cMinLayer cMaxLayer : Fin nL → ℝ) :
    uniformTimeStep cCfl f nPpw (domainMinSpeed hL cMinLayer) (domainMaxSpeed hL cMaxLayer) <
      layeredTimeStep hL cCfl f nPpw cMinLayer cMaxLayer ↔
      domainMinSpeed hL cMinLayer / domainMaxSpeed hL cMaxLayer <
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩)
          (fun i ↦ cMinLayer i / cMaxLayer i) := by
  rw [uniformTimeStep_eq_contrast, layeredTimeStep_eq_contrast_min hL hf hn]
  exact mul_lt_mul_iff_right₀ (div_pos hCfl (mul_pos hf hn))

/-! ### Continuous 3D Spatial and Space-Time Sampling Cost Bounds -/

/-- Continuous 3D cell density $V / (\Delta x)^3$ of a uniform grid of spacing `dx`. -/
noncomputable def uniformSpatialCost (totalVol dx : ℝ) : ℝ := totalVol / dx ^ 3

/-- Unfolding identity for `uniformSpatialCost`. -/
theorem uniformSpatialCost_def (totalVol dx : ℝ) :
    uniformSpatialCost totalVol dx = totalVol / dx ^ 3 := by rfl

/-- Continuous 3D cell count $\sum_i V_i / (\Delta x^i)^3$ for prescribed layer spacings `dx`. -/
noncomputable def prescribedSpatialCost {nL : ℕ} (vol dx : Fin nL → ℝ) : ℝ := ∑ i, vol i / dx i ^ 3

/-- Unfolding identity for `prescribedSpatialCost`. -/
theorem prescribedSpatialCost_def {nL : ℕ} (vol dx : Fin nL → ℝ) :
    prescribedSpatialCost vol dx = ∑ i, vol i / dx i ^ 3 := by rfl

/-- Continuous 3D cell count $\sum_i V_i / (\Delta x^i)^3$ of a wavelength-resolved layered grid. -/
noncomputable def layeredSpatialCost {nL : ℕ} (vol cMinLayer : Fin nL → ℝ) (f nPpw : ℝ) : ℝ :=
  ∑ i, vol i / (layerGridSpacing cMinLayer f nPpw i) ^ 3

/-- Unfolding identity for `layeredSpatialCost`. -/
theorem layeredSpatialCost_def {nL : ℕ} (vol cMinLayer : Fin nL → ℝ) (f nPpw : ℝ) :
    layeredSpatialCost vol cMinLayer f nPpw =
      ∑ i, vol i / (layerGridSpacing cMinLayer f nPpw i) ^ 3 := by rfl

/-- Agreement between `layeredSpatialCost` and `prescribedSpatialCost` on `layerGridSpacing`. -/
theorem layeredSpatialCost_eq_prescribed {nL : ℕ} (vol cMinLayer : Fin nL → ℝ) (f nPpw : ℝ) :
    layeredSpatialCost vol cMinLayer f nPpw =
      prescribedSpatialCost vol (layerGridSpacing cMinLayer f nPpw) := by rfl

/-- Continuous space-time sampling cost $(V / (\Delta x)^3) / \Delta t$ on a uniform grid. -/
noncomputable def uniformSpaceTimeCost (totalVol cCfl f nPpw cMin cMax : ℝ) : ℝ :=
  uniformSpatialCost totalVol (uniformGridSpacing cMin f nPpw) /
    uniformTimeStep cCfl f nPpw cMin cMax

/-- Unfolding identity for `uniformSpaceTimeCost`. -/
theorem uniformSpaceTimeCost_def (totalVol cCfl f nPpw cMin cMax : ℝ) :
    uniformSpaceTimeCost totalVol cCfl f nPpw cMin cMax =
      uniformSpatialCost totalVol (uniformGridSpacing cMin f nPpw) /
        uniformTimeStep cCfl f nPpw cMin cMax := by rfl

/-- Continuous space-time cost $(\sum_i V_i / (\Delta x^i)^3) / \Delta t$ on a layered grid. -/
noncomputable def layeredSpaceTimeCost {nL : ℕ} (hL : 0 < nL) (vol : Fin nL → ℝ)
    (cCfl f nPpw : ℝ) (cMinLayer cMaxLayer : Fin nL → ℝ) : ℝ :=
  layeredSpatialCost vol cMinLayer f nPpw / layeredTimeStep hL cCfl f nPpw cMinLayer cMaxLayer

/-- Unfolding identity for `layeredSpaceTimeCost`. -/
theorem layeredSpaceTimeCost_def {nL : ℕ} (hL : 0 < nL) (vol : Fin nL → ℝ) (cCfl f nPpw : ℝ)
    (cMinLayer cMaxLayer : Fin nL → ℝ) :
    layeredSpaceTimeCost hL vol cCfl f nPpw cMinLayer cMaxLayer =
      layeredSpatialCost vol cMinLayer f nPpw /
        layeredTimeStep hL cCfl f nPpw cMinLayer cMaxLayer := by rfl

/-- Spatial sampling reduction bound: for nonnegative layer volumes `vol` and positive speeds,
frequency, and points-per-wavelength, the total 3D spatial sampling density of layer-wise
discretization never exceeds that of global uniform discretization. -/
theorem layeredSpatialCost_sum_le {nL : ℕ} (hL : 0 < nL) {vol cMinLayer : Fin nL → ℝ}
    (hvol : ∀ i, 0 ≤ vol i) (hcMin : ∀ i, 0 < cMinLayer i) {f nPpw : ℝ} (hf : 0 < f)
    (hn : 0 < nPpw) : ∑ i, vol i / (layerGridSpacing cMinLayer f nPpw i) ^ 3 ≤
      (∑ i, vol i) / (uniformGridSpacing (domainMinSpeed hL cMinLayer) f nPpw) ^ 3 := by
  have hdxU := uniformGridSpacing_pos (domainMinSpeed_pos hL hcMin) hf hn
  rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (hvol i) (pow_pos hdxU 3)
    (pow_le_pow_left₀ hdxU.le (uniformGridSpacing_le_layerGridSpacing hL hf hn cMinLayer i) 3)

/-- Bundled form of `layeredSpatialCost_sum_le` on the total domain volume $\sum_i V_i$. -/
theorem layeredSpatialCost_le_uniformSpatialCost {nL : ℕ} (hL : 0 < nL)
    {vol cMinLayer : Fin nL → ℝ} (hvol : ∀ i, 0 ≤ vol i) (hcMin : ∀ i, 0 < cMinLayer i)
    {f nPpw : ℝ} (hf : 0 < f) (hn : 0 < nPpw) : layeredSpatialCost vol cMinLayer f nPpw ≤
      uniformSpatialCost (∑ i, vol i)
        (uniformGridSpacing (domainMinSpeed hL cMinLayer) f nPpw) := by
  exact layeredSpatialCost_sum_le hL hvol hcMin hf hn

/-- Space-time sampling cost reduction bound: for nonnegative layer volumes `vol` and physically
ordered positive layer speeds `0 < cMinLayer i ≤ cMaxLayer i`, the total continuous space-time
sampling cost of layer-wise discretization never exceeds that of global uniform discretization. -/
theorem layeredSpaceTimeCost_sum_le {nL : ℕ} (hL : 0 < nL) {vol cMinLayer cMaxLayer : Fin nL → ℝ}
    (hvol : ∀ i, 0 ≤ vol i) (hc : ∀ i, 0 < cMinLayer i ∧ cMinLayer i ≤ cMaxLayer i)
    {cCfl f nPpw : ℝ} (hCfl : 0 < cCfl) (hf : 0 < f) (hn : 0 < nPpw) :
    (∑ i, vol i / (layerGridSpacing cMinLayer f nPpw i) ^ 3) /
        layeredTimeStep hL cCfl f nPpw cMinLayer cMaxLayer ≤
      ((∑ i, vol i) / (uniformGridSpacing (domainMinSpeed hL cMinLayer) f nPpw) ^ 3) /
        uniformTimeStep cCfl f nPpw (domainMinSpeed hL cMinLayer)
          (domainMaxSpeed hL cMaxLayer) := by
  have hcMin : ∀ i, 0 < cMinLayer i := fun i ↦ (hc i).1
  have hcMax : ∀ i, 0 < cMaxLayer i := fun i ↦ (hc i).1.trans_le (hc i).2
  have hsp := layeredSpatialCost_sum_le hL hvol hcMin hf hn
  have hsp_nonneg : 0 ≤ ∑ i, vol i / (layerGridSpacing cMinLayer f nPpw i) ^ 3 :=
    Finset.sum_nonneg fun i _ ↦
      div_nonneg (hvol i) (pow_nonneg (layerGridSpacing_pos (hcMin i) hf hn).le 3)
  have hdt_uni_pos :=
    uniformTimeStep_pos hCfl hf hn (domainMinSpeed_pos hL hcMin) (domainMaxSpeed_pos hL hcMax)
  have hdt_le := uniformTimeStep_le_layeredTimeStep hL hCfl hf hn hc
  exact (div_le_div_of_nonneg_right hsp (hdt_uni_pos.trans_le hdt_le).le).trans
    (div_le_div_of_nonneg_left (hsp_nonneg.trans hsp) hdt_uni_pos hdt_le)

/-- Bundled form of `layeredSpaceTimeCost_sum_le` comparing `layeredSpaceTimeCost` against
`uniformSpaceTimeCost` on the total domain volume $\sum_i V_i$. -/
theorem layeredSpaceTimeCost_le_uniformSpaceTimeCost {nL : ℕ} (hL : 0 < nL)
    {vol cMinLayer cMaxLayer : Fin nL → ℝ} (hvol : ∀ i, 0 ≤ vol i)
    (hc : ∀ i, 0 < cMinLayer i ∧ cMinLayer i ≤ cMaxLayer i) {cCfl f nPpw : ℝ}
    (hCfl : 0 < cCfl) (hf : 0 < f) (hn : 0 < nPpw) :
    layeredSpaceTimeCost hL vol cCfl f nPpw cMinLayer cMaxLayer ≤
      uniformSpaceTimeCost (∑ i, vol i) cCfl f nPpw (domainMinSpeed hL cMinLayer)
        (domainMaxSpeed hL cMaxLayer) := by
  exact layeredSpaceTimeCost_sum_le hL hvol hc hCfl hf hn

/-! ### Five-Region Thought Experiment -/

/-- Normalized minimum wave speeds `[1, 2, 3, 4, 5]` across the five equal-depth regions. -/
def thoughtRegionMinSpeed : Fin 5 → ℝ := ![1, 2, 3, 4, 5]

/-- Normalized maximum wave speeds `[2, 3, 4, 5, 6]` across the five equal-depth regions. -/
def thoughtRegionMaxSpeed : Fin 5 → ℝ := ![2, 3, 4, 5, 6]

/-- Unit normalized volumes `[1, 1, 1, 1, 1]` of the five equal-depth regions. -/
def thoughtRegionVol : Fin 5 → ℝ := fun _ ↦ 1

/-- Non-overlapping interface matching property of the five-region profile: the maximum wave speed
of each region equals the minimum wave speed of the immediately deeper region, and every region has
strictly positive ordered speeds. -/
theorem thoughtRegion_speed_structure :
    (∀ r : Fin 5, 0 < thoughtRegionMinSpeed r ∧
      thoughtRegionMinSpeed r < thoughtRegionMaxSpeed r) ∧
      ∀ k : Fin 4, thoughtRegionMaxSpeed k.castSucc = thoughtRegionMinSpeed k.succ := by
  refine ⟨fun r ↦ ?_, fun k ↦ ?_⟩
  · fin_cases r <;> norm_num [thoughtRegionMinSpeed, thoughtRegionMaxSpeed]
  · fin_cases k <;> norm_num [thoughtRegionMinSpeed, thoughtRegionMaxSpeed]

/-- Global minimum and maximum wave speeds `1` and `6` across all five regions. -/
theorem thoughtRegion_domainSpeeds : domainMinSpeed (Nat.succ_pos 4) thoughtRegionMinSpeed = 1 ∧
    domainMaxSpeed (Nat.succ_pos 4) thoughtRegionMaxSpeed = 6 := by
  refine ⟨fin_univ_inf'_eq_of_forall_le (Nat.succ_pos 4) 0
      (by norm_num [thoughtRegionMinSpeed]) fun i ↦ ?_,
    fin_univ_sup'_eq_of_forall_le (Nat.succ_pos 4) 4
      (by norm_num [thoughtRegionMaxSpeed]) fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [thoughtRegionMinSpeed]
  · fin_cases i <;> norm_num [thoughtRegionMaxSpeed]

/-- Single-layer (uniform) discretization of the five-region domain yields `(1 + 1 + 1 + 1 + 1) * 6
= 30` normalized space-time grid units. -/
theorem thoughtUniform_spaceTimeCost : uniformSpaceTimeCost (∑ r, thoughtRegionVol r) 1 1 1
    (domainMinSpeed (Nat.succ_pos 4) thoughtRegionMinSpeed)
    (domainMaxSpeed (Nat.succ_pos 4) thoughtRegionMaxSpeed) = 30 := by
  rw [thoughtRegion_domainSpeeds.1, thoughtRegion_domainSpeeds.2, uniformSpaceTimeCost_def,
    uniformSpatialCost_def, uniformGridSpacing_eq_div_mul, uniformTimeStep_eq_contrast]
  simp only [thoughtRegionVol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Region-to-layer assignment `[0, 0, 1, 1, 1]` grouping two top regions above three bottom
regions. -/
def thoughtTwoLayerAssign : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]

/-- Layer minimum wave speeds `[1, 3]` induced by the two-layer grouping of the five regions. -/
def thoughtTwoLayerMinSpeed : Fin 2 → ℝ := ![1, 3]

/-- Layer maximum wave speeds `[3, 6]` induced by the two-layer grouping of the five regions. -/
def thoughtTwoLayerMaxSpeed : Fin 2 → ℝ := ![3, 6]

/-- Layer volumes `[2, 3]` induced by the two-layer grouping of the five regions. -/
def thoughtTwoLayerVol : Fin 2 → ℝ := ![2, 3]

/-- Compatibility of the two-layer parameters with the five elementary regions: each region's speed
interval is contained in its assigned layer's speed interval, and summing the five per-region
spatial densities reproduces `layeredSpatialCost`. -/
theorem thoughtTwoLayer_compatible_with_regions :
    (∀ r : Fin 5,
      thoughtTwoLayerMinSpeed (thoughtTwoLayerAssign r) ≤ thoughtRegionMinSpeed r ∧
        thoughtRegionMaxSpeed r ≤ thoughtTwoLayerMaxSpeed (thoughtTwoLayerAssign r)) ∧
      (∑ r : Fin 5, thoughtRegionVol r /
          (layerGridSpacing thoughtTwoLayerMinSpeed 1 1 (thoughtTwoLayerAssign r)) ^ 3) =
        layeredSpatialCost thoughtTwoLayerVol thoughtTwoLayerMinSpeed 1 1 := by
  refine ⟨fun r ↦ ?_, ?_⟩
  · fin_cases r <;> norm_num [thoughtTwoLayerAssign, thoughtTwoLayerMinSpeed,
      thoughtTwoLayerMaxSpeed, thoughtRegionMinSpeed, thoughtRegionMaxSpeed]
  · rw [layeredSpatialCost_def, Fin.sum_univ_five, Fin.sum_univ_two]
    norm_num [thoughtRegionVol, thoughtTwoLayerVol, thoughtTwoLayerAssign, thoughtTwoLayerMinSpeed,
      layerGridSpacing, uniformGridSpacing, minWavelength]

/-- Two-layer spatial grid spacings `[1, 3]` (interface ratio `1 : 3`) and normalized CFL time step
`1 / 3` (governed by contrast `3` in the top layer). -/
theorem thoughtTwoLayer_parameters : layerGridSpacing thoughtTwoLayerMinSpeed 1 1 = ![1, 3] ∧
    layerGridSpacing thoughtTwoLayerMinSpeed 1 1 0 /
      layerGridSpacing thoughtTwoLayerMinSpeed 1 1 1 = 1 / 3 ∧
    layeredTimeStep (Nat.succ_pos 1) 1 1 1 thoughtTwoLayerMinSpeed thoughtTwoLayerMaxSpeed =
      1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      norm_num [thoughtTwoLayerMinSpeed, layerGridSpacing, uniformGridSpacing, minWavelength]
  · norm_num [thoughtTwoLayerMinSpeed, layerGridSpacing, uniformGridSpacing, minWavelength]
  · rw [layeredTimeStep_eq_contrast_min (Nat.succ_pos 1) zero_lt_one zero_lt_one, one_mul,
      div_one, one_mul]
    refine fin_univ_inf'_eq_of_forall_le (Nat.succ_pos 1) 0
      (by norm_num [thoughtTwoLayerMinSpeed, thoughtTwoLayerMaxSpeed]) fun i ↦ ?_
    fin_cases i <;> norm_num [thoughtTwoLayerMinSpeed, thoughtTwoLayerMaxSpeed]

/-- Two-layer discretization of the five-region domain yields `(1 + 1 + 1/27 + 1/27 + 1/27) * 3 =
19 / 3` normalized space-time grid units (`≈ 6.3333`). -/
theorem thoughtTwoLayer_spaceTimeCost :
    let cost := layeredSpaceTimeCost (Nat.succ_pos 1) thoughtTwoLayerVol 1 1 1
      thoughtTwoLayerMinSpeed thoughtTwoLayerMaxSpeed
    cost = 19 / 3 ∧ |cost - 63333 / 10000| < 1 / 10000 := by
  intro cost
  have hcost : cost = 19 / 3 := by
    dsimp [cost]; rw [layeredSpaceTimeCost_def, thoughtTwoLayer_parameters.2.2,
      layeredSpatialCost_def, Fin.sum_univ_two]
    norm_num [thoughtTwoLayerVol, thoughtTwoLayerMinSpeed, layerGridSpacing, uniformGridSpacing,
      minWavelength]
  refine ⟨hcost, ?_⟩; rw [hcost]; norm_num

/-- Two-layer space-time cost reduction factor relative to uniform discretization equals `90 / 19`,
lying strictly between `4.7` and `4.8`. -/
theorem thoughtTwoLayer_reductionFactor_bounds :
    let ratio := uniformSpaceTimeCost (∑ r, thoughtRegionVol r) 1 1 1
        (domainMinSpeed (Nat.succ_pos 4) thoughtRegionMinSpeed)
        (domainMaxSpeed (Nat.succ_pos 4) thoughtRegionMaxSpeed) /
      layeredSpaceTimeCost (Nat.succ_pos 1) thoughtTwoLayerVol 1 1 1
        thoughtTwoLayerMinSpeed thoughtTwoLayerMaxSpeed
    ratio = 90 / 19 ∧ 47 / 10 < ratio ∧ ratio < 48 / 10 := by
  dsimp only; rw [thoughtUniform_spaceTimeCost, thoughtTwoLayer_spaceTimeCost.1]; norm_num

/-- Region-to-layer assignment `[0, 1, 1, 2, 2]` grouping the five regions into three layers of
depths `1`, `2`, and `2`. -/
def thoughtThreeLayerAssign : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

/-- Layer minimum speeds `[1, 2, 4]` induced by the three-layer grouping of the five regions. -/
def thoughtThreeLayerMinSpeed : Fin 3 → ℝ := ![1, 2, 4]

/-- Layer maximum speeds `[2, 4, 6]` induced by the three-layer grouping of the five regions. -/
def thoughtThreeLayerMaxSpeed : Fin 3 → ℝ := ![2, 4, 6]

/-- Layer volumes `[1, 2, 2]` induced by the three-layer grouping of the five regions. -/
def thoughtThreeLayerVol : Fin 3 → ℝ := ![1, 2, 2]

/-- Compatibility of the three-layer parameters with the five elementary regions: each region's
speed interval is contained in its assigned layer's speed interval, and summing the five per-region
spatial densities reproduces `layeredSpatialCost`. -/
theorem thoughtThreeLayer_compatible_with_regions :
    (∀ r : Fin 5,
      thoughtThreeLayerMinSpeed (thoughtThreeLayerAssign r) ≤ thoughtRegionMinSpeed r ∧
        thoughtRegionMaxSpeed r ≤ thoughtThreeLayerMaxSpeed (thoughtThreeLayerAssign r)) ∧
      (∑ r : Fin 5, thoughtRegionVol r /
          (layerGridSpacing thoughtThreeLayerMinSpeed 1 1 (thoughtThreeLayerAssign r)) ^ 3) =
        layeredSpatialCost thoughtThreeLayerVol thoughtThreeLayerMinSpeed 1 1 := by
  refine ⟨fun r ↦ ?_, ?_⟩
  · fin_cases r <;> norm_num [thoughtThreeLayerAssign, thoughtThreeLayerMinSpeed,
      thoughtThreeLayerMaxSpeed, thoughtRegionMinSpeed, thoughtRegionMaxSpeed]
  · rw [layeredSpatialCost_def, Fin.sum_univ_five, Fin.sum_univ_three]
    norm_num [thoughtRegionVol, thoughtThreeLayerVol, thoughtThreeLayerAssign,
      thoughtThreeLayerMinSpeed, layerGridSpacing, uniformGridSpacing, minWavelength]

/-- Three-layer spatial grid spacings `[1, 2, 4]` (ratios `1 : 2 : 4`) and normalized CFL time step
`1 / 2` (governed by contrast `2` in the top and middle layers). -/
theorem thoughtThreeLayer_parameters :
    layerGridSpacing thoughtThreeLayerMinSpeed 1 1 = ![1, 2, 4] ∧
      layeredTimeStep (Nat.succ_pos 2) 1 1 1
        thoughtThreeLayerMinSpeed thoughtThreeLayerMaxSpeed = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;>
      norm_num [thoughtThreeLayerMinSpeed, layerGridSpacing, uniformGridSpacing, minWavelength]
  · rw [layeredTimeStep_eq_contrast_min (Nat.succ_pos 2) zero_lt_one zero_lt_one, one_mul,
      div_one, one_mul]
    refine fin_univ_inf'_eq_of_forall_le (Nat.succ_pos 2) 0
      (by norm_num [thoughtThreeLayerMinSpeed, thoughtThreeLayerMaxSpeed]) fun i ↦ ?_
    fin_cases i <;> norm_num [thoughtThreeLayerMinSpeed, thoughtThreeLayerMaxSpeed]

/-- Three-layer discretization of the five-region domain yields `(1 + 1/8 + 1/8 + 1/64 + 1/64) * 2
= 41 / 16 = 2.5625` normalized space-time grid units. -/
theorem thoughtThreeLayer_spaceTimeCost :
    layeredSpaceTimeCost (Nat.succ_pos 2) thoughtThreeLayerVol 1 1 1
      thoughtThreeLayerMinSpeed thoughtThreeLayerMaxSpeed = 41 / 16 ∧
      (41 : ℝ) / 16 = 25625 / 10000 := by
  refine ⟨?_, by norm_num⟩
  rw [layeredSpaceTimeCost_def, thoughtThreeLayer_parameters.2, layeredSpatialCost_def,
    Fin.sum_univ_three]
  norm_num [thoughtThreeLayerVol, thoughtThreeLayerMinSpeed, layerGridSpacing, uniformGridSpacing,
    minWavelength]

/-- Three-layer space-time cost reduction factor relative to uniform discretization equals
`480 / 41`, lying strictly between `11.7` and `11.8`. -/
theorem thoughtThreeLayer_reductionFactor_bounds :
    let ratio := uniformSpaceTimeCost (∑ r, thoughtRegionVol r) 1 1 1
        (domainMinSpeed (Nat.succ_pos 4) thoughtRegionMinSpeed)
        (domainMaxSpeed (Nat.succ_pos 4) thoughtRegionMaxSpeed) /
      layeredSpaceTimeCost (Nat.succ_pos 2) thoughtThreeLayerVol 1 1 1
        thoughtThreeLayerMinSpeed thoughtThreeLayerMaxSpeed
    ratio = 480 / 41 ∧ 117 / 10 < ratio ∧ ratio < 118 / 10 := by
  dsimp only; rw [thoughtUniform_spaceTimeCost, thoughtThreeLayer_spaceTimeCost.1]; norm_num

/-! ### Four-Layer Homogeneous Benchmark Parameters and Cost Ratios -/

/-- Shear wave speeds `[300, 600, 900, 2700]` (in m/s) of the four-layer benchmark model. -/
def table1Cs : Fin 4 → ℝ := ![300, 600, 900, 2700]

/-- Unfolding identity for `table1Cs`. -/
theorem table1Cs_def : table1Cs = ![300, 600, 900, 2700] := rfl

/-- Compressional wave speeds `[800, 1800, 2400, 5000]` (in m/s) of the four-layer benchmark. -/
def table1Cp : Fin 4 → ℝ := ![800, 1800, 2400, 5000]

/-- Unfolding identity for `table1Cp`. -/
theorem table1Cp_def : table1Cp = ![800, 1800, 2400, 5000] := rfl

/-- Mass densities `[1600, 2100, 2300, 2500]` (in kg/m$^3$) of the four-layer benchmark model. -/
def table1Rho : Fin 4 → ℝ := ![1600, 2100, 2300, 2500]

/-- Unfolding identity for `table1Rho`. -/
theorem table1Rho_def : table1Rho = ![1600, 2100, 2300, 2500] := rfl

/-- Maximum simulated wave frequency `25` Hz for the four-layer benchmark model. -/
def table1MaxFreq : ℝ := 25

/-- Unfolding identity for `table1MaxFreq`. -/
theorem table1MaxFreq_def : table1MaxFreq = 25 := rfl

/-- Prescribed resolution `12` grid points per minimum wavelength for the four-layer benchmark. -/
def table1NPpw : ℝ := 12

/-- Unfolding identity for `table1NPpw`. -/
theorem table1NPpw_def : table1NPpw = 12 := rfl

/-- Physical layer volumes `1080 * 1080 * 270` m$^3$ of the four equal-depth layers in the
`1080 m × 1080 m × 1080 m` benchmark domain. -/
def table1LayerVol : Fin 4 → ℝ := fun _ ↦ 1080 * 1080 * 270

/-- Unfolding identity for `table1LayerVol`. -/
theorem table1LayerVol_def : table1LayerVol = fun _ ↦ 1080 * 1080 * 270 := rfl

/-- One-dimensional Courant factor `0.8 = 4 / 5`, chosen strictly below Levander's fourth-order
staggered-stencil stability limit `6 / 7`. -/
noncomputable def cflCourantNumber : ℝ := 4 / 5

/-- Unfolding identity for `cflCourantNumber`. -/
theorem cflCourantNumber_def : cflCourantNumber = 4 / 5 := rfl

/-- Three-dimensional isotropic staggered-grid CFL factor `0.8 / √3`. -/
noncomputable def cfl3DFactor : ℝ := cflCourantNumber / Real.sqrt 3

/-- Unfolding identity for `cfl3DFactor`. -/
theorem cfl3DFactor_def : cfl3DFactor = cflCourantNumber / Real.sqrt 3 := by rfl

/-- Strict positivity of `cfl3DFactor` and stability margin `cflCourantNumber < 6 / 7` relative to
the fourth-order 1D staggered interior stencil `1 / (9 / 8 + 1 / 24) = 6 / 7`. -/
theorem cfl3DFactor_pos_and_margin :
    0 < cfl3DFactor ∧ cflCourantNumber < 6 / 7 ∧ (1 : ℝ) / (9 / 8 + 1 / 24) = 6 / 7 := by
  refine ⟨?_, by norm_num [cflCourantNumber], by norm_num⟩
  rw [cfl3DFactor_def, cflCourantNumber]
  exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

/-- Physical admissibility of the four-layer benchmark parameters: positive shear speed strictly
below compressional speed and positive mass density in every layer. -/
theorem table1_physical_admissibility (i : Fin 4) :
    0 < table1Cs i ∧ table1Cs i < table1Cp i ∧ 0 < table1Rho i := by
  fin_cases i <;> norm_num [table1Cs, table1Cp, table1Rho]

/-- Strict Lamé positivity condition `2 * (table1Cs i) ^ 2 < (table1Cp i) ^ 2` in every layer of
the four-layer benchmark model. -/
theorem table1_two_mul_cs_sq_lt_cp_sq (i : Fin 4) :
    2 * (table1Cs i) ^ 2 < (table1Cp i) ^ 2 := by
  fin_cases i <;> norm_num [table1Cs, table1Cp]

/-- Derived layer grid spacings `[1, 2, 3, 9]` (in meters) and exact `12` points per minimum
wavelength in each of the four layers. -/
theorem table1_layerGridSpacing :
    layerGridSpacing table1Cs table1MaxFreq table1NPpw = ![1, 2, 3, 9] ∧
      ∀ i : Fin 4, pointsPerWavelength (table1Cs i) table1MaxFreq
        (layerGridSpacing table1Cs table1MaxFreq table1NPpw i) = 12 := by
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i; fin_cases i <;> norm_num [table1Cs, table1MaxFreq, table1NPpw, layerGridSpacing,
      uniformGridSpacing, minWavelength]
  · fin_cases i <;> norm_num [table1Cs, table1MaxFreq, table1NPpw, pointsPerWavelength,
      layerGridSpacing, uniformGridSpacing, minWavelength]

/-- Top-to-bottom interface grid spacing ratios `1 : 2`, `2 : 3`, and `1 : 3` across the three
interfaces of the four-layer model. -/
theorem table1_interfaceRatios : let dx := layerGridSpacing table1Cs table1MaxFreq table1NPpw
    dx 0 / dx 1 = 1 / 2 ∧ dx 1 / dx 2 = 2 / 3 ∧ dx 2 / dx 3 = 1 / 3 := by
  dsimp only; rw [table1_layerGridSpacing.1]; norm_num

/-- Global domain speeds `300` m/s and `5000` m/s and uniform grid spacing `1` m for the
four-layer benchmark domain. -/
theorem table1_domainSpeeds_and_uniformSpacing :
    domainMinSpeed (Nat.succ_pos 3) table1Cs = 300 ∧
      domainMaxSpeed (Nat.succ_pos 3) table1Cp = 5000 ∧
      uniformGridSpacing (domainMinSpeed (Nat.succ_pos 3) table1Cs)
        table1MaxFreq table1NPpw = 1 := by
  have hmin : domainMinSpeed (Nat.succ_pos 3) table1Cs = 300 := by
    refine fin_univ_inf'_eq_of_forall_le (Nat.succ_pos 3) 0 (by norm_num [table1Cs]) fun i ↦ ?_
    fin_cases i <;> norm_num [table1Cs]
  have hmax : domainMaxSpeed (Nat.succ_pos 3) table1Cp = 5000 := by
    refine fin_univ_sup'_eq_of_forall_le (Nat.succ_pos 3) 3 (by norm_num [table1Cp]) fun i ↦ ?_
    fin_cases i <;> norm_num [table1Cp]
  refine ⟨hmin, hmax, ?_⟩; rw [hmin, uniformGridSpacing_eq_div_mul]
  norm_num [table1MaxFreq, table1NPpw]

/-- Exact CFL time-step formulas `cCfl / 900` (attained in the second layer `2 / 1800 = 1 / 900`)
for the layered grid and `cCfl / 5000` for the uniform grid. -/
theorem table1_exactTimeSteps (cCfl : ℝ) :
    layeredTimeStep (Nat.succ_pos 3) cCfl table1MaxFreq table1NPpw table1Cs table1Cp = cCfl / 900 ∧
      uniformTimeStep cCfl table1MaxFreq table1NPpw (domainMinSpeed (Nat.succ_pos 3) table1Cs)
        (domainMaxSpeed (Nat.succ_pos 3) table1Cp) = cCfl / 5000 := by
  refine ⟨?_, ?_⟩
  · rw [layeredTimeStep_def]
    have hinf : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.succ_pos 3⟩⟩)
        (fun i ↦ layerGridSpacing table1Cs table1MaxFreq table1NPpw i / table1Cp i) = 1 / 900 := by
      refine fin_univ_inf'_eq_of_forall_le (Nat.succ_pos 3) 1
        (by rw [table1_layerGridSpacing.1]; norm_num [table1Cp]) fun i ↦ ?_
      rw [table1_layerGridSpacing.1]; fin_cases i <;> norm_num [table1Cp]
    rw [hinf]; ring
  · rw [table1_domainSpeeds_and_uniformSpacing.1, table1_domainSpeeds_and_uniformSpacing.2.1,
      uniformTimeStep_eq_contrast]
    norm_num [table1MaxFreq, table1NPpw]; ring

/-- Numerical enclosure `5.132 × 10⁻⁴ < Δt < 5.133 × 10⁻⁴` (in seconds) for the four-layer
nonuniform CFL time step under `cfl3DFactor`. -/
theorem table1_layeredTimeStep_bounds :
    5132 / 10 ^ 7 < layeredTimeStep (Nat.succ_pos 3) cfl3DFactor
        table1MaxFreq table1NPpw table1Cs table1Cp ∧
      layeredTimeStep (Nat.succ_pos 3) cfl3DFactor table1MaxFreq table1NPpw table1Cs table1Cp <
        5133 / 10 ^ 7 := by
  rw [(table1_exactTimeSteps cfl3DFactor).1, cfl3DFactor_def, cflCourantNumber,
    div_eq_mul_inv _ 900]
  exact cfl3D_mul_bounds (by positivity) (by norm_num) (by norm_num)

/-- Numerical enclosure `9.2376 × 10⁻⁵ < Δt < 9.2377 × 10⁻⁵` (in seconds) for the four-layer
uniform CFL time step under `cfl3DFactor`. -/
theorem table1_uniformTimeStep_bounds :
    92376 / 10 ^ 9 < uniformTimeStep cfl3DFactor table1MaxFreq table1NPpw
        (domainMinSpeed (Nat.succ_pos 3) table1Cs) (domainMaxSpeed (Nat.succ_pos 3) table1Cp) ∧
      uniformTimeStep cfl3DFactor table1MaxFreq table1NPpw
        (domainMinSpeed (Nat.succ_pos 3) table1Cs) (domainMaxSpeed (Nat.succ_pos 3) table1Cp) <
        92377 / 10 ^ 9 := by
  rw [(table1_exactTimeSteps cfl3DFactor).2, cfl3DFactor_def, cflCourantNumber,
    div_eq_mul_inv _ 5000]
  exact cfl3D_mul_bounds (by positivity) (by norm_num) (by norm_num)

/-- Exact primary-grid cell counts `23328 * (60 * 60 * 15)` (uniform, `18 * 18 * 72 = 23328` cores)
and `6785 * (60 * 60 * 15)` (layered, `18^3 + 9^3 + 6^3 + 2^3 = 6785` cores), yielding the exact
spatial discretization ratio `23328 / 6785` (`≈ 3.438`). -/
theorem table1_spatialCostRatio :
    let uCost := uniformSpatialCost (∑ i, table1LayerVol i)
      (uniformGridSpacing (domainMinSpeed (Nat.succ_pos 3) table1Cs) table1MaxFreq table1NPpw)
    let lCost := layeredSpatialCost table1LayerVol table1Cs table1MaxFreq table1NPpw
    uCost = 23328 * (60 * 60 * 15) ∧ lCost = (18 ^ 3 + 9 ^ 3 + 6 ^ 3 + 2 ^ 3) * (60 * 60 * 15) ∧
      (18 ^ 3 + 9 ^ 3 + 6 ^ 3 + 2 ^ 3 : ℕ) = 6785 ∧ uCost / lCost = 23328 / 6785 ∧
      3438 / 1000 < uCost / lCost ∧ uCost / lCost < 3439 / 1000 := by
  intro uCost lCost
  have hu : uCost = 23328 * (60 * 60 * 15) := by
    dsimp [uCost]; rw [table1_domainSpeeds_and_uniformSpacing.2.2, uniformSpatialCost_def]
    simp only [table1LayerVol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hl : lCost = (18 ^ 3 + 9 ^ 3 + 6 ^ 3 + 2 ^ 3) * (60 * 60 * 15) := by
    dsimp [lCost]; rw [layeredSpatialCost_def, table1_layerGridSpacing.1, Fin.sum_univ_four]
    norm_num [table1LayerVol]
  refine ⟨hu, hl, by decide, ?_, ?_, ?_⟩ <;> rw [hu, hl] <;> norm_num

/-- For every nonzero CFL prefactor `cCfl`, the ratio of uniform time steps to layered time steps
(equivalently `layeredTimeStep / uniformTimeStep`) in the four-layer benchmark equals `50 / 9`
(`≈ 5.556`). -/
theorem table1_timeStepRatio {cCfl : ℝ} (hCfl : cCfl ≠ 0) :
    let ratio := layeredTimeStep (Nat.succ_pos 3) cCfl table1MaxFreq table1NPpw table1Cs table1Cp /
      uniformTimeStep cCfl table1MaxFreq table1NPpw
        (domainMinSpeed (Nat.succ_pos 3) table1Cs) (domainMaxSpeed (Nat.succ_pos 3) table1Cp)
    ratio = 50 / 9 ∧ 5555 / 1000 < ratio ∧ ratio < 5556 / 1000 := by
  intro ratio
  have hratio : ratio = 50 / 9 := by
    dsimp [ratio]; rw [(table1_exactTimeSteps cCfl).1, (table1_exactTimeSteps cCfl).2]
    field_simp [hCfl]; norm_num
  refine ⟨hratio, ?_, ?_⟩ <;> rw [hratio] <;> norm_num

/-- For every nonzero CFL prefactor `cCfl`, the total space-time discretization ratio between the
uniform and layered four-layer simulations equals `25920 / 1357` (`≈ 19.10`). -/
theorem table1_spaceTimeCostRatio {cCfl : ℝ} (hCfl : cCfl ≠ 0) :
    let ratio := uniformSpaceTimeCost (∑ i, table1LayerVol i) cCfl table1MaxFreq table1NPpw
        (domainMinSpeed (Nat.succ_pos 3) table1Cs) (domainMaxSpeed (Nat.succ_pos 3) table1Cp) /
      layeredSpaceTimeCost (Nat.succ_pos 3) table1LayerVol cCfl table1MaxFreq table1NPpw
        table1Cs table1Cp
    ratio = 25920 / 1357 ∧ 1910 / 100 < ratio ∧ ratio < 1911 / 100 := by
  intro ratio
  have hratio : ratio = 25920 / 1357 := by
    dsimp [ratio]
    rw [uniformSpaceTimeCost_def, layeredSpaceTimeCost_def, table1_spatialCostRatio.1,
      table1_spatialCostRatio.2.1, (table1_exactTimeSteps cCfl).1, (table1_exactTimeSteps cCfl).2]
    field_simp [hCfl]; norm_num
  refine ⟨hratio, ?_, ?_⟩ <;> rw [hratio] <;> norm_num

/-! ### Three-Layer Overthrust Benchmark Parameters and Cost Ratios -/

/-- Minimum shear wave speeds `[484.2, 958.5, 1920]` (in m/s) of the overthrust benchmark. -/
noncomputable def overthrustMinCs : Fin 3 → ℝ := ![4842 / 10, 9585 / 10, 1920]

/-- Unfolding identity for `overthrustMinCs`. -/
theorem overthrustMinCs_def : overthrustMinCs = ![4842 / 10, 9585 / 10, 1920] := rfl

/-- Maximum compressional speeds `[5004.7, 5500, 6000]` (in m/s) of the overthrust benchmark. -/
noncomputable def overthrustMaxCp : Fin 3 → ℝ := ![50047 / 10, 5500, 6000]

/-- Unfolding identity for `overthrustMaxCp`. -/
theorem overthrustMaxCp_def : overthrustMaxCp = ![50047 / 10, 5500, 6000] := rfl

/-- Prescribed layer grid spacings `[2.5, 5, 10]` (in m) of the overthrust benchmark. -/
noncomputable def overthrustDx : Fin 3 → ℝ := ![5 / 2, 5, 10]

/-- Unfolding identity for `overthrustDx`. -/
theorem overthrustDx_def : overthrustDx = ![5 / 2, 5, 10] := rfl

/-- Strict positivity of the prescribed layer grid spacings `[2.5, 5, 10]` in the overthrust
benchmark. -/
theorem overthrustDx_pos (i : Fin 3) : 0 < overthrustDx i := by
  fin_cases i <;> norm_num [overthrustDx]

/-- Maximum simulated wave frequency `12.5` Hz of the overthrust benchmark. -/
noncomputable def overthrustMaxFreq : ℝ := 25 / 2

/-- Unfolding identity for `overthrustMaxFreq`. -/
theorem overthrustMaxFreq_def : overthrustMaxFreq = 25 / 2 := rfl

/-- Physical layer volumes `8000 * 8000 * 600` m$^3$ of the three equal-depth layers in the
`8000 m × 8000 m × 1800 m` overthrust domain. -/
def overthrustLayerVol : Fin 3 → ℝ := fun _ ↦ 8000 * 8000 * 600

/-- Unfolding identity for `overthrustLayerVol`. -/
theorem overthrustLayerVol_def : overthrustLayerVol = fun _ ↦ 8000 * 8000 * 600 := rfl

/-- Interface grid spacing ratios `1 : 2` at both interfaces and exact points-per-wavelength values
`[15.4944, 15.336, 15.36]` (`≈ 15.5, 15.3, 15.4`) for the overthrust benchmark. -/
theorem overthrust_interfaceRatios :
    overthrustDx 0 / overthrustDx 1 = 1 / 2 ∧
      overthrustDx 1 / overthrustDx 2 = 1 / 2 ∧
      (fun i ↦ pointsPerWavelength (overthrustMinCs i) overthrustMaxFreq (overthrustDx i)) =
        ![154944 / 10000, 15336 / 1000, 1536 / 100] := by
  refine ⟨by norm_num [overthrustDx], by norm_num [overthrustDx], ?_⟩
  ext i; fin_cases i <;>
    norm_num [pointsPerWavelength, minWavelength, overthrustMinCs, overthrustMaxFreq, overthrustDx]

/-- Exact CFL time-step formulas `cCfl * (25 / 50047)` for the three-layer overthrust grid and
`cCfl / 2400` for the uniform (`Δx = 2.5` m) overthrust grid. -/
theorem overthrust_exactTimeSteps (cCfl : ℝ) :
    prescribedLayeredTimeStep (Nat.succ_pos 2) cCfl overthrustDx overthrustMaxCp =
        cCfl * (25 / 50047) ∧
      cflTimeStep cCfl (overthrustDx 0) (domainMaxSpeed (Nat.succ_pos 2) overthrustMaxCp) =
        cCfl / 2400 := by
  refine ⟨?_, ?_⟩
  · have hinf : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.succ_pos 2⟩⟩)
        (fun i ↦ overthrustDx i / overthrustMaxCp i) = 25 / 50047 := by
      refine fin_univ_inf'_eq_of_forall_le (Nat.succ_pos 2) 0
        (by norm_num [overthrustDx, overthrustMaxCp]) fun i ↦ ?_
      fin_cases i <;> norm_num [overthrustDx, overthrustMaxCp]
    rw [prescribedLayeredTimeStep_def, hinf]
  · have hmax : domainMaxSpeed (Nat.succ_pos 2) overthrustMaxCp = 6000 := by
      refine fin_univ_sup'_eq_of_forall_le (Nat.succ_pos 2) 2 (by norm_num [overthrustMaxCp])
        fun i ↦ ?_
      fin_cases i <;> norm_num [overthrustMaxCp]
    rw [cflTimeStep_def, hmax]; norm_num [overthrustDx]; ring

/-- Numerical enclosure `2.3072 × 10⁻⁴ < Δt < 2.3073 × 10⁻⁴` (in seconds) for the three-layer
overthrust CFL time step under `cfl3DFactor`. -/
theorem overthrust_layeredTimeStep_bounds :
    23072 / 10 ^ 8 < prescribedLayeredTimeStep (Nat.succ_pos 2) cfl3DFactor
        overthrustDx overthrustMaxCp ∧
      prescribedLayeredTimeStep (Nat.succ_pos 2) cfl3DFactor overthrustDx overthrustMaxCp <
        23073 / 10 ^ 8 := by
  rw [(overthrust_exactTimeSteps cfl3DFactor).1, cfl3DFactor_def, cflCourantNumber]
  exact cfl3D_mul_bounds (by positivity) (by norm_num) (by norm_num)

/-- Numerical enclosure `1.9245 × 10⁻⁴ < Δt < 1.9246 × 10⁻⁴` (in seconds) for the uniform
(`Δx = 2.5` m) overthrust CFL time step under `cfl3DFactor`. -/
theorem overthrust_uniformTimeStep_bounds :
    19245 / 10 ^ 8 < cflTimeStep cfl3DFactor (overthrustDx 0)
        (domainMaxSpeed (Nat.succ_pos 2) overthrustMaxCp) ∧
      cflTimeStep cfl3DFactor (overthrustDx 0)
        (domainMaxSpeed (Nat.succ_pos 2) overthrustMaxCp) < 19246 / 10 ^ 8 := by
  rw [(overthrust_exactTimeSteps cfl3DFactor).2, cfl3DFactor_def, cflCourantNumber,
    div_eq_mul_inv _ 2400]
  exact cfl3D_mul_bounds (by positivity) (by norm_num) (by norm_num)

/-- Exact primary-grid cell counts `19200 * (80 * 80 * 60)` (uniform) and `7300 * (80 * 80 * 60)`
(three-layer) and exact spatial discretization ratio `192 / 73` (`≈ 2.63`) for the overthrust
benchmark. -/
theorem overthrust_spatialCostRatio :
    let uCost := uniformSpatialCost (∑ i, overthrustLayerVol i) (overthrustDx 0)
    let lCost := prescribedSpatialCost overthrustLayerVol overthrustDx
    uCost = 19200 * (80 * 80 * 60) ∧ lCost = 7300 * (80 * 80 * 60) ∧
      uCost / lCost = 192 / 73 ∧ 263 / 100 < uCost / lCost ∧ uCost / lCost < 264 / 100 := by
  intro uCost lCost
  have hu : uCost = 19200 * (80 * 80 * 60) := by
    dsimp [uCost]; rw [uniformSpatialCost_def]
    simp only [overthrustLayerVol, overthrustDx, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Matrix.cons_val_zero]
    norm_num
  have hl : lCost = 7300 * (80 * 80 * 60) := by
    dsimp [lCost]; rw [prescribedSpatialCost_def, Fin.sum_univ_three]
    norm_num [overthrustLayerVol, overthrustDx]
  refine ⟨hu, hl, ?_, ?_, ?_⟩ <;> rw [hu, hl] <;> norm_num

/-- Exact temporal discretization ratio `60000 / 50047` (`≈ 1.1989 ≈ 1.2`) for the overthrust
benchmark for every nonzero CFL prefactor `cCfl`. -/
theorem overthrust_timeStepRatio_bounds {cCfl : ℝ} (hCfl : cCfl ≠ 0) :
    let ratio := prescribedLayeredTimeStep (Nat.succ_pos 2) cCfl overthrustDx overthrustMaxCp /
      cflTimeStep cCfl (overthrustDx 0) (domainMaxSpeed (Nat.succ_pos 2) overthrustMaxCp)
    ratio = 60000 / 50047 ∧ 1198 / 1000 < ratio ∧ ratio < 1200 / 1000 := by
  intro ratio
  have hratio : ratio = 60000 / 50047 := by
    dsimp [ratio]; rw [(overthrust_exactTimeSteps cCfl).1, (overthrust_exactTimeSteps cCfl).2]
    field_simp [hCfl]; norm_num
  refine ⟨hratio, ?_, ?_⟩ <;> rw [hratio] <;> norm_num

/-- Exact space-time discretization ratio `11520000 / 3653431` (`≈ 3.1532`) for the overthrust
benchmark for every nonzero CFL prefactor `cCfl`. -/
theorem overthrust_spaceTimeCostRatio_bounds {cCfl : ℝ} (hCfl : cCfl ≠ 0) :
    let uSt := uniformSpatialCost (∑ i, overthrustLayerVol i) (overthrustDx 0) /
      cflTimeStep cCfl (overthrustDx 0) (domainMaxSpeed (Nat.succ_pos 2) overthrustMaxCp)
    let lSt := prescribedSpatialCost overthrustLayerVol overthrustDx /
      prescribedLayeredTimeStep (Nat.succ_pos 2) cCfl overthrustDx overthrustMaxCp
    uSt / lSt = 11520000 / 3653431 ∧ 3153 / 1000 < uSt / lSt ∧ uSt / lSt < 3154 / 1000 := by
  intro uSt lSt
  have hratio : uSt / lSt = 11520000 / 3653431 := by
    dsimp [uSt, lSt]; rw [overthrust_spatialCostRatio.1, overthrust_spatialCostRatio.2.1,
      (overthrust_exactTimeSteps cCfl).1, (overthrust_exactTimeSteps cCfl).2]
    field_simp [hCfl]; norm_num
  refine ⟨hratio, ?_, ?_⟩ <;> rw [hratio] <;> norm_num

end Papers.arxiv_2012_13863
