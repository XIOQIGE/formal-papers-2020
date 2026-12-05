module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Abuin, Alejandro Anderson, Antonio
   Ferramosca, Esteban A. Hernandez-Vargas, Alejandro H. Gonzalez, "Dynamical Characterization
   of Antiviral Effects in COVID-19", arXiv:2012.15585 (v1), https://arxiv.org/abs/2012.15585.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2012_15585.Antiviral
public import Papers.arxiv_2012_15585.AntiviralDelay
public import Papers.arxiv_2012_15585.AntiviralCombined
public import Papers.arxiv_2012_15585.Asymptotics
public import Papers.arxiv_2012_15585.QssModel
public import Papers.arxiv_2012_15585.Stability
public import Papers.arxiv_2012_15585.VirusBehavior

/-!
# COVID-19 Patient Parameterizations, RMSLE Objective, and Non-Vacuity Witnesses

Formalizes Section 5 of Abuin–Anderson–Ferramosca–Hernandez-Vargas–Gonzalez
(`arXiv:2012.15585v1`) under standard Lean axioms, together with the Figure 2 simulation benchmark
(`ms.tex` line 490), Section 6.2 antiviral efficacy thresholds (`ms.tex` lines 843–849), and
compiling intended-domain non-vacuity and erratum-disproof witnesses:

1. Root mean squared logarithmic error (RMSLE) estimation objective `\eqref{eq:Param_Est_Cost}`.
2. Concrete `TargetCellRates` for all nine COVID-19 patients A–I (`Table \ref{tab:param}`), the
   Figure 2 benchmark (`fig2Rates`), and default initial conditions in `activeStateSetX` and
   `qssActiveSet`.
3. Exact rational values and verified rational interval bounds for `criticalTargetCells` and
   `basicReprodNumber` across Patients A–I (`Table \ref{tab:const}`), verifying `U_c < U₀` and
   `1 < R₀`.
4. Joint intended-domain witnesses instantiating 3-state asymptotics, set-level and critical-point
   equilibrium stability (`Theorem \ref{theo:AS}`), 3-state viral spreadability and peak ordering
   (`Theorem \ref{theo:key0}`), 2-state QSS peak-time/convergence, Section 4.1 antiviral treatment
   regimes (`Theorem \ref{theo:mainresult}`), and Section 4.2 / Section 6 combined-drug, dead-cell,
   QSS peak-reduction, and shedding-duration theorems on `fig2Rates` and COVID-19 Patients A, B, E.
5. Compiling disproof on `fig2Rates` of the Section 3.1 `\eqref{eq:Uinf}` minus-sign formula and
   Lambert-`W` interval claim (`ms.tex` lines 399–402), plus 3-state pure-`η_β` and pure-`η_p`
   non-peak witnesses (`fig2_pure_inhibitBeta_not_localMax_witness`,
   `fig2_pure_inhibitP_not_localMax_witness`) and the joint `hη`/`hjump` effectiveness witness
   (`fig2_threeState_inhibitP_effective_witness`) at `fig2InitState`.

## Main declarations

* `Papers.arxiv_2012_15585.rmsle`, `Papers.arxiv_2012_15585.rmsle_def`,
  `Papers.arxiv_2012_15585.rmsle_nonneg`, `Papers.arxiv_2012_15585.rmsle_self`,
  `Papers.arxiv_2012_15585.rmsle_symm`, `Papers.arxiv_2012_15585.rmsle_eq_zero_iff`,
  `Papers.arxiv_2012_15585.rmsle_pos_of_ne`: RMSLE objective `\eqref{eq:Param_Est_Cost}` and
  properties.
* `Papers.arxiv_2012_15585.patientU0`, `Papers.arxiv_2012_15585.patientV0`,
  `Papers.arxiv_2012_15585.patientDefaultState`,
  `Papers.arxiv_2012_15585.patientDefaultQssState`,
  `Papers.arxiv_2012_15585.patientDefaultState_mem_activeStateSetX`,
  `Papers.arxiv_2012_15585.patientDefaultQssState_mem_qssActiveSet`: default patient initial
  conditions.
* `Papers.arxiv_2012_15585.patientARates` .. `Papers.arxiv_2012_15585.patientIRates`: fitted
  kinetic rates for Patients A–I (`Table \ref{tab:param}`).
* `Papers.arxiv_2012_15585.fig2Rates`, `Papers.arxiv_2012_15585.fig2InitState`,
  `Papers.arxiv_2012_15585.fig2QssState`,
  `Papers.arxiv_2012_15585.criticalTargetCells_fig2Rates`,
  `Papers.arxiv_2012_15585.basicReprodNumber_fig2Rates`,
  `Papers.arxiv_2012_15585.basicReprodNumber_fig2Rates_subcritical`,
  `Papers.arxiv_2012_15585.fig2InitState_mem_activeStateSetX`,
  `Papers.arxiv_2012_15585.fig2QssState_mem_qssActiveSet`,
  `Papers.arxiv_2012_15585.combinedBenchmarkRates_eq_fig2Rates`: Figure 2 benchmark
  (`ms.tex` line 490).
* `Papers.arxiv_2012_15585.patientA_exact` .. `Papers.arxiv_2012_15585.patientI_table_bounds`:
  exact rational values, supercriticality, and `Table \ref{tab:const}` bounds for Patients A–I.
* `Papers.arxiv_2012_15585.untreated_and_qss_witness`,
  `Papers.arxiv_2012_15585.patientA_asymptotic_witness`,
  `Papers.arxiv_2012_15585.patientE_asymptotic_witness`,
  `Papers.arxiv_2012_15585.patientA_stability_witness`,
  `Papers.arxiv_2012_15585.patientE_stability_witness`,
  `Papers.arxiv_2012_15585.fig2_equilibrium_stability_witness`: asymptotic, stability, and QSS
  witnesses.
* `Papers.arxiv_2012_15585.fig2_virus_behavior_witness`,
  `Papers.arxiv_2012_15585.patientA_virus_behavior_witness`,
  `Papers.arxiv_2012_15585.patientE_virus_behavior_witness`: three-state spreadability and
  ordered-peak witnesses (`Theorem \ref{theo:key0}`).
* `Papers.arxiv_2012_15585.patientB_patientE_inhibit_thresholds`,
  `Papers.arxiv_2012_15585.patientB_patientE_inhibit_reprodNumber`,
  `Papers.arxiv_2012_15585.patientB_qss_antiviral_witness`,
  `Papers.arxiv_2012_15585.patientE_qss_antiviral_witness`,
  `Papers.arxiv_2012_15585.patientA_combined_and_metrics_witness`,
  `Papers.arxiv_2012_15585.fig2_pure_inhibitBeta_not_localMax_witness`,
  `Papers.arxiv_2012_15585.fig2_pure_inhibitP_not_localMax_witness`,
  `Papers.arxiv_2012_15585.fig2_threeState_inhibitP_effective_witness`: Section 4 / Section 6
  antiviral, combined-synergy, dead-cell, peak-reduction, and shedding-duration witnesses.
* `Papers.arxiv_2012_15585.initialConstantPaper`,
  `Papers.arxiv_2012_15585.lambertW_finalTargetCells_neg`,
  `Papers.arxiv_2012_15585.finalTargetCells_minus_sign_ne_limit`: Section 3.1 `\eqref{eq:Uinf}`
  disproof.

## Source correspondence

* `ms.tex` (`arXiv:2012.15585v1`):
  - Section 3.1 (`Theorem \ref{theo:AS}`):
    `Papers.arxiv_2012_15585.fig2_equilibrium_stability_witness`.
  - Section 5, `\eqref{eq:Param_Est_Cost}`: `Papers.arxiv_2012_15585.rmsle`,
    `Papers.arxiv_2012_15585.rmsle_eq_zero_iff`.
  - Section 5, `Table \ref{tab:param}`: `Papers.arxiv_2012_15585.patientU0`,
    `Papers.arxiv_2012_15585.patientV0`,
    `Papers.arxiv_2012_15585.patientARates` .. `Papers.arxiv_2012_15585.patientIRates`.
  - Section 5, `Table \ref{tab:const}`:
    `Papers.arxiv_2012_15585.patientA_table_bounds` ..
    `Papers.arxiv_2012_15585.patientI_table_bounds`.
  - Section 3.1 (`\eqref{eq:Uinf}`):
    `Papers.arxiv_2012_15585.finalTargetCells_minus_sign_ne_limit`.
  - Section 3.2 (`Theorem \ref{theo:key0}`, `Figure \ref{fig:main}`, `ms.tex` line 490):
    `Papers.arxiv_2012_15585.fig2Rates`, `Papers.arxiv_2012_15585.fig2InitState`,
    `Papers.arxiv_2012_15585.fig2_virus_behavior_witness`,
    `Papers.arxiv_2012_15585.patientA_virus_behavior_witness`,
    `Papers.arxiv_2012_15585.patientE_virus_behavior_witness`.
  - Section 4 and Section 6 (`Theorem \ref{theo:mainresult}`, `\eqref{eq:CriticalRegion}`,
    `ms.tex` lines 843–849):
    `Papers.arxiv_2012_15585.patientB_patientE_inhibit_thresholds`,
    `Papers.arxiv_2012_15585.patientB_patientE_inhibit_reprodNumber`,
    `Papers.arxiv_2012_15585.patientB_qss_antiviral_witness`,
    `Papers.arxiv_2012_15585.patientE_qss_antiviral_witness`,
    `Papers.arxiv_2012_15585.patientA_combined_and_metrics_witness`.

## Formalization Notes

* In Section 3.1 `\eqref{eq:Uinf}` (`ms.tex` lines 399–402), `K₀` is printed with `- V₀` instead
  of `+ V₀` and the Lambert-`W` bound as `W(-R₀ e^{-(R₀ + K₀)}) ∈ (0, 1)`; on `fig2Rates` with
  `fig2InitState` (`U₀ = 3, I₀ = 0, V₀ = 0.1`), `finalTargetCells_minus_sign_ne_limit` proves
  that the printed minus-sign formula disagrees with the limit of `untreatedSol` and that the
  Lambert-`W` factor is strictly negative.
* On `fig2Rates` with `fig2InitState`, `fig2_pure_inhibitBeta_not_localMax_witness` instantiates
  the 3-state counterexample showing that pure infection inhibition `η_β > η_β^c` does not produce
  a viral local maximum at `t_tr` whenever the untreated viral load is increasing at `t_tr`.
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2012_15585

/-! ### RMSLE Parameter-Estimation Objective (`\eqref{eq:Param_Est_Cost}`) -/

/-- Root mean squared logarithmic error (RMSLE) parameter-estimation objective comparing predicted
viral loads `y` against measurements `ybar`. -/
noncomputable def rmsle {n : ℕ} (y ybar : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin n, (Real.log (y i) - Real.log (ybar i)) ^ 2) / (n : ℝ))

/-- Definitional unfolding of `rmsle`. -/
theorem rmsle_def {n : ℕ} (y ybar : Fin n → ℝ) :
    rmsle y ybar =
      Real.sqrt ((∑ i : Fin n, (Real.log (y i) - Real.log (ybar i)) ^ 2) / (n : ℝ)) :=
  rfl

/-- Nonnegativity of `rmsle`. -/
theorem rmsle_nonneg {n : ℕ} (y ybar : Fin n → ℝ) : 0 ≤ rmsle y ybar :=
  Real.sqrt_nonneg _

/-- Zero RMSLE on identical trajectories. -/
@[simp, grind =]
theorem rmsle_self {n : ℕ} (y : Fin n → ℝ) : rmsle y y = 0 := by
  rw [rmsle_def]
  simp

/-- Symmetry of `rmsle` in predicted and measured trajectories. -/
theorem rmsle_symm {n : ℕ} (y ybar : Fin n → ℝ) : rmsle y ybar = rmsle ybar y := by
  rw [rmsle_def, rmsle_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Vanishing of `rmsle` characterizes pointwise agreement on strictly positive trajectories when
`0 < n`. -/
theorem rmsle_eq_zero_iff {n : ℕ} (hn : 0 < n) {y ybar : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) (hybar : ∀ i, 0 < ybar i) :
    rmsle y ybar = 0 ↔ y = ybar := by
  rw [rmsle_def]
  have hsum_nn : 0 ≤ ∑ i : Fin n, (Real.log (y i) - Real.log (ybar i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_zero (div_nonneg hsum_nn hn_pos.le), div_eq_zero_iff,
    or_iff_left hn_pos.ne', Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext i
    have hi : Real.log (y i) = Real.log (ybar i) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
    exact Real.log_injOn_pos (hy i) (hybar i) hi
  · rintro rfl i _
    simp

/-- Strict positivity of `rmsle` on distinct strictly positive trajectories when `0 < n`. -/
theorem rmsle_pos_of_ne {n : ℕ} (hn : 0 < n) {y ybar : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) (hybar : ∀ i, 0 < ybar i) (hne : y ≠ ybar) :
    0 < rmsle y ybar :=
  lt_of_le_of_ne (rmsle_nonneg y ybar) (Ne.symm (mt (rmsle_eq_zero_iff hn hy hybar).mp hne))

/-! ### Default COVID-19 Patient Initial States (`ms.tex` lines 673–674) -/

/-- Default initial susceptible epithelial cell count `U₀ = 4 × 10^8` cells. -/
noncomputable def patientU0 : ℝ := 4e8

/-- Definitional unfolding of `patientU0`. -/
theorem patientU0_def : patientU0 = 4e8 := rfl

/-- Default estimated initial viral load `V₀ = 0.31` copies/mL. -/
noncomputable def patientV0 : ℝ := 0.31

/-- Definitional unfolding of `patientV0`. -/
theorem patientV0_def : patientV0 = 0.31 := rfl

/-- Default 3-state initial condition `(U₀, 0, V₀)` in `EuclideanSpace ℝ (Fin 3)` for Patients A–I.
-/
noncomputable def patientDefaultState : EuclideanSpace ℝ (Fin 3) :=
  mkState patientU0 0 patientV0

/-- Definitional unfolding of `patientDefaultState`. -/
theorem patientDefaultState_def :
    patientDefaultState = mkState patientU0 0 patientV0 := rfl

/-- Default 2-state QSS initial condition `(U₀, V₀)` in `EuclideanSpace ℝ (Fin 2)` for Patients A–I.
-/
noncomputable def patientDefaultQssState : EuclideanSpace ℝ (Fin 2) :=
  qssMkState patientU0 patientV0

/-- Definitional unfolding of `patientDefaultQssState`. -/
theorem patientDefaultQssState_def :
    patientDefaultQssState = qssMkState patientU0 patientV0 := rfl

/-- `patientDefaultState` belongs to the 3-state active infection region `activeStateSetX`. -/
theorem patientDefaultState_mem_activeStateSetX : patientDefaultState ∈ activeStateSetX := by
  rw [patientDefaultState_def, mem_activeStateSetX_iff, mkState_apply_zero, mkState_apply_one,
    mkState_apply_two, patientU0_def, patientV0_def]
  exact ⟨by norm_num, le_rfl, by norm_num⟩

/-- `patientDefaultQssState` belongs to the 2-state QSS active region `qssActiveSet`. -/
theorem patientDefaultQssState_mem_qssActiveSet : patientDefaultQssState ∈ qssActiveSet := by
  rw [patientDefaultQssState_def, mem_qssActiveSet_iff, qssMkState_apply_zero,
    qssMkState_apply_one, patientU0_def, patientV0_def]
  exact ⟨by norm_num, by norm_num⟩

/-! ### COVID-19 Patient Rate Parameters (`Table \ref{tab:param}`, lines 684–694) -/

/-- Fitted kinetic rates for COVID-19 Patient A. -/
def patientARates : TargetCellRates :=
  ⟨1.35e-7, 0.61, 0.2, 2.4, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem patientARates_beta : patientARates.beta = 1.35e-7 := rfl
@[simp, grind =] theorem patientARates_delta : patientARates.delta = 0.61 := rfl
@[simp, grind =] theorem patientARates_p : patientARates.p = 0.2 := rfl
@[simp, grind =] theorem patientARates_c : patientARates.c = 2.4 := rfl

/-- Fitted kinetic rates for COVID-19 Patient B. -/
def patientBRates : TargetCellRates :=
  ⟨1.26e-7, 0.81, 0.2, 2.4, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem patientBRates_beta : patientBRates.beta = 1.26e-7 := rfl
@[simp, grind =] theorem patientBRates_delta : patientBRates.delta = 0.81 := rfl
@[simp, grind =] theorem patientBRates_p : patientBRates.p = 0.2 := rfl
@[simp, grind =] theorem patientBRates_c : patientBRates.c = 2.4 := rfl

/-- Fitted kinetic rates for COVID-19 Patient C. -/
def patientCRates : TargetCellRates :=
  ⟨5.24e-7, 0.51, 0.2, 2.4, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem patientCRates_beta : patientCRates.beta = 5.24e-7 := rfl
@[simp, grind =] theorem patientCRates_delta : patientCRates.delta = 0.51 := rfl
@[simp, grind =] theorem patientCRates_p : patientCRates.p = 0.2 := rfl
@[simp, grind =] theorem patientCRates_c : patientCRates.c = 2.4 := rfl

/-- Fitted kinetic rates for COVID-19 Patient D. -/
def patientDRates : TargetCellRates :=
  ⟨7.92e-10, 1.21, 361.6, 2.4, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem patientDRates_beta : patientDRates.beta = 7.92e-10 := rfl
@[simp, grind =] theorem patientDRates_delta : patientDRates.delta = 1.21 := rfl
@[simp, grind =] theorem patientDRates_p : patientDRates.p = 361.6 := rfl
@[simp, grind =] theorem patientDRates_c : patientDRates.c = 2.4 := rfl

/-- Fitted kinetic rates for COVID-19 Patient E. -/
def patientERates : TargetCellRates :=
  ⟨1.51e-7, 2.01, 0.2, 2.4, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem patientERates_beta : patientERates.beta = 1.51e-7 := rfl
@[simp, grind =] theorem patientERates_delta : patientERates.delta = 2.01 := rfl
@[simp, grind =] theorem patientERates_p : patientERates.p = 0.2 := rfl
@[simp, grind =] theorem patientERates_c : patientERates.c = 2.4 := rfl

/-- Fitted kinetic rates for COVID-19 Patient F. -/
def patientFRates : TargetCellRates :=
  ⟨5.74e-10, 0.81, 382, 2.4, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem patientFRates_beta : patientFRates.beta = 5.74e-10 := rfl
@[simp, grind =] theorem patientFRates_delta : patientFRates.delta = 0.81 := rfl
@[simp, grind =] theorem patientFRates_p : patientFRates.p = 382 := rfl
@[simp, grind =] theorem patientFRates_c : patientFRates.c = 2.4 := rfl

/-- Fitted kinetic rates for COVID-19 Patient G. -/
def patientGRates : TargetCellRates :=
  ⟨1.23e-7, 0.91, 0.2, 2.4, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem patientGRates_beta : patientGRates.beta = 1.23e-7 := rfl
@[simp, grind =] theorem patientGRates_delta : patientGRates.delta = 0.91 := rfl
@[simp, grind =] theorem patientGRates_p : patientGRates.p = 0.2 := rfl
@[simp, grind =] theorem patientGRates_c : patientGRates.c = 2.4 := rfl

/-- Fitted kinetic rates for COVID-19 Patient H. -/
def patientHRates : TargetCellRates :=
  ⟨2.62e-9, 1.61, 278.2, 2.4, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem patientHRates_beta : patientHRates.beta = 2.62e-9 := rfl
@[simp, grind =] theorem patientHRates_delta : patientHRates.delta = 1.61 := rfl
@[simp, grind =] theorem patientHRates_p : patientHRates.p = 278.2 := rfl
@[simp, grind =] theorem patientHRates_c : patientHRates.c = 2.4 := rfl

/-- Fitted kinetic rates for COVID-19 Patient I. -/
def patientIRates : TargetCellRates :=
  ⟨3.08e-10, 2.01, 299, 2.4, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem patientIRates_beta : patientIRates.beta = 3.08e-10 := rfl
@[simp, grind =] theorem patientIRates_delta : patientIRates.delta = 2.01 := rfl
@[simp, grind =] theorem patientIRates_p : patientIRates.p = 299 := rfl
@[simp, grind =] theorem patientIRates_c : patientIRates.c = 2.4 := rfl

/-! ### Figure 2 Benchmark Parameters (`ms.tex` line 490) -/

/-- Synthetic benchmark kinetic rates `β = 0.5`, `δ = 0.2`, `p = 2`, `c = 5`. -/
def fig2Rates : TargetCellRates :=
  ⟨0.5, 0.2, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =] theorem fig2Rates_beta : fig2Rates.beta = 0.5 := rfl
@[simp, grind =] theorem fig2Rates_delta : fig2Rates.delta = 0.2 := rfl
@[simp, grind =] theorem fig2Rates_p : fig2Rates.p = 2 := rfl
@[simp, grind =] theorem fig2Rates_c : fig2Rates.c = 5 := rfl

/-- Synthetic benchmark 3-state initial condition `(U₀, I₀, V₀) = (3, 0, 0.1)`. -/
noncomputable def fig2InitState : EuclideanSpace ℝ (Fin 3) :=
  mkState 3 0 0.1

/-- Definitional unfolding of `fig2InitState`. -/
theorem fig2InitState_def : fig2InitState = mkState 3 0 0.1 := rfl

/-- Synthetic benchmark 2-state QSS initial condition `(U₀, V₀) = (3, 0.1)`. -/
noncomputable def fig2QssState : EuclideanSpace ℝ (Fin 2) :=
  qssMkState 3 0.1

/-- Definitional unfolding of `fig2QssState`. -/
theorem fig2QssState_def : fig2QssState = qssMkState 3 0.1 := rfl

/-- Exact critical target-cell threshold `U_c = 1` for `fig2Rates`. -/
theorem criticalTargetCells_fig2Rates : criticalTargetCells fig2Rates = 1 := by
  rw [criticalTargetCells_def]; norm_num

/-- Exact basic reproduction number `R₀ = 3` for `fig2Rates` at `U₀ = 3`. -/
theorem basicReprodNumber_fig2Rates : basicReprodNumber fig2Rates 3 = 3 := by
  rw [basicReprodNumber_def, reprodNumber_def]; norm_num

/-- Exact subcritical basic reproduction number `R₀ = 0.5` for `fig2Rates` at `U₀ = 0.5`. -/
theorem basicReprodNumber_fig2Rates_subcritical : basicReprodNumber fig2Rates 0.5 = 0.5 := by
  rw [basicReprodNumber_def, reprodNumber_def]; norm_num

/-- `fig2InitState` belongs to `activeStateSetX`. -/
theorem fig2InitState_mem_activeStateSetX : fig2InitState ∈ activeStateSetX := by
  rw [fig2InitState_def, mem_activeStateSetX_iff, mkState_apply_zero, mkState_apply_one,
    mkState_apply_two]
  exact ⟨by norm_num, le_rfl, by norm_num⟩

/-- `fig2QssState` belongs to `qssActiveSet`. -/
theorem fig2QssState_mem_qssActiveSet : fig2QssState ∈ qssActiveSet := by
  rw [fig2QssState_def, mem_qssActiveSet_iff, qssMkState_apply_zero, qssMkState_apply_one]
  exact ⟨by norm_num, by norm_num⟩

/-! ### Verified Characterizations for Patients A–I (`Table \ref{tab:const}`) -/

/-- Exact rational `U_c` and `R₀` for Patient A. -/
theorem patientA_exact : criticalTargetCells patientARates = 488000000 / 9 ∧
    basicReprodNumber patientARates patientU0 = 450 / 61 := by
  rw [criticalTargetCells_def, basicReprodNumber_def, reprodNumber_def, patientU0_def]
  constructor <;> norm_num

/-- Supercriticality `U_c < U₀` for Patient A. -/
theorem patientA_criticalTargetCells_lt : criticalTargetCells patientARates < patientU0 := by
  rw [patientA_exact.1, patientU0_def]; norm_num

/-- Supercriticality `1 < R₀` for Patient A. -/
theorem patientA_one_lt_basicReprodNumber : 1 < basicReprodNumber patientARates patientU0 := by
  rw [patientA_exact.2]; norm_num

/-- Tight exact rational bounds on `criticalTargetCells` and `basicReprodNumber` for Patient A. -/
theorem patientA_table_bounds : (5.42e7 < criticalTargetCells patientARates ∧
      criticalTargetCells patientARates < 5.43e7) ∧
    (7.37 < basicReprodNumber patientARates patientU0 ∧
      basicReprodNumber patientARates patientU0 < 7.38) := by
  rw [patientA_exact.1, patientA_exact.2]; norm_num

/-- Exact rational `U_c` and `R₀` for Patient B. -/
theorem patientB_exact : criticalTargetCells patientBRates = 540000000 / 7 ∧
    basicReprodNumber patientBRates patientU0 = 140 / 27 := by
  rw [criticalTargetCells_def, basicReprodNumber_def, reprodNumber_def, patientU0_def]
  constructor <;> norm_num

/-- Supercriticality `U_c < U₀` for Patient B. -/
theorem patientB_criticalTargetCells_lt : criticalTargetCells patientBRates < patientU0 := by
  rw [patientB_exact.1, patientU0_def]; norm_num

/-- Supercriticality `1 < R₀` for Patient B. -/
theorem patientB_one_lt_basicReprodNumber : 1 < basicReprodNumber patientBRates patientU0 := by
  rw [patientB_exact.2]; norm_num

/-- Tight exact rational bounds on `criticalTargetCells` and `basicReprodNumber` for Patient B. -/
theorem patientB_table_bounds : (7.71e7 < criticalTargetCells patientBRates ∧
      criticalTargetCells patientBRates < 7.72e7) ∧
    (5.18 < basicReprodNumber patientBRates patientU0 ∧
      basicReprodNumber patientBRates patientU0 < 5.19) := by
  rw [patientB_exact.1, patientB_exact.2]; norm_num

/-- Exact rational `U_c` and `R₀` for Patient C. -/
theorem patientC_exact : criticalTargetCells patientCRates = 1530000000 / 131 ∧
    basicReprodNumber patientCRates patientU0 = 5240 / 153 := by
  rw [criticalTargetCells_def, basicReprodNumber_def, reprodNumber_def, patientU0_def]
  constructor <;> norm_num

/-- Supercriticality `U_c < U₀` for Patient C. -/
theorem patientC_criticalTargetCells_lt : criticalTargetCells patientCRates < patientU0 := by
  rw [patientC_exact.1, patientU0_def]; norm_num

/-- Supercriticality `1 < R₀` for Patient C. -/
theorem patientC_one_lt_basicReprodNumber : 1 < basicReprodNumber patientCRates patientU0 := by
  rw [patientC_exact.2]; norm_num

/-- Tight exact rational bounds on `criticalTargetCells` and `basicReprodNumber` for Patient C. -/
theorem patientC_table_bounds : (1.16e7 < criticalTargetCells patientCRates ∧
      criticalTargetCells patientCRates < 1.17e7) ∧
    (34.24 < basicReprodNumber patientCRates patientU0 ∧
      basicReprodNumber patientCRates patientU0 < 34.25) := by
  rw [patientC_exact.1, patientC_exact.2]; norm_num

/-- Exact rational `U_c` and `R₀` for Patient D. -/
theorem patientD_exact : criticalTargetCells patientDRates = 3437500000 / 339 ∧
    basicReprodNumber patientDRates patientU0 = 10848 / 275 := by
  rw [criticalTargetCells_def, basicReprodNumber_def, reprodNumber_def, patientU0_def]
  constructor <;> norm_num

/-- Supercriticality `U_c < U₀` for Patient D. -/
theorem patientD_criticalTargetCells_lt : criticalTargetCells patientDRates < patientU0 := by
  rw [patientD_exact.1, patientU0_def]; norm_num

/-- Supercriticality `1 < R₀` for Patient D. -/
theorem patientD_one_lt_basicReprodNumber : 1 < basicReprodNumber patientDRates patientU0 := by
  rw [patientD_exact.2]; norm_num

/-- Tight exact rational bounds on `criticalTargetCells` and `basicReprodNumber` for Patient D. -/
theorem patientD_table_bounds : (1.01e7 < criticalTargetCells patientDRates ∧
      criticalTargetCells patientDRates < 1.02e7) ∧
    (39.44 < basicReprodNumber patientDRates patientU0 ∧
      basicReprodNumber patientDRates patientU0 < 39.45) := by
  rw [patientD_exact.1, patientD_exact.2]; norm_num

/-- Exact rational `U_c` and `R₀` for Patient E. -/
theorem patientE_exact : criticalTargetCells patientERates = 24120000000 / 151 ∧
    basicReprodNumber patientERates patientU0 = 1510 / 603 := by
  rw [criticalTargetCells_def, basicReprodNumber_def, reprodNumber_def, patientU0_def]
  constructor <;> norm_num

/-- Supercriticality `U_c < U₀` for Patient E. -/
theorem patientE_criticalTargetCells_lt : criticalTargetCells patientERates < patientU0 := by
  rw [patientE_exact.1, patientU0_def]; norm_num

/-- Supercriticality `1 < R₀` for Patient E. -/
theorem patientE_one_lt_basicReprodNumber : 1 < basicReprodNumber patientERates patientU0 := by
  rw [patientE_exact.2]; norm_num

/-- Tight exact rational bounds on `criticalTargetCells` and `basicReprodNumber` for Patient E. -/
theorem patientE_table_bounds : (1.597e8 < criticalTargetCells patientERates ∧
      criticalTargetCells patientERates < 1.598e8) ∧
    (2.50 < basicReprodNumber patientERates patientU0 ∧
      basicReprodNumber patientERates patientU0 < 2.51) := by
  rw [patientE_exact.1, patientE_exact.2]; norm_num

/-- Exact rational `U_c` and `R₀` for Patient F. -/
theorem patientF_exact : criticalTargetCells patientFRates = 486000000000 / 54817 ∧
    basicReprodNumber patientFRates patientU0 = 54817 / 1215 := by
  rw [criticalTargetCells_def, basicReprodNumber_def, reprodNumber_def, patientU0_def]
  constructor <;> norm_num

/-- Supercriticality `U_c < U₀` for Patient F. -/
theorem patientF_criticalTargetCells_lt : criticalTargetCells patientFRates < patientU0 := by
  rw [patientF_exact.1, patientU0_def]; norm_num

/-- Supercriticality `1 < R₀` for Patient F. -/
theorem patientF_one_lt_basicReprodNumber : 1 < basicReprodNumber patientFRates patientU0 := by
  rw [patientF_exact.2]; norm_num

/-- Tight exact rational bounds on `criticalTargetCells` and `basicReprodNumber` for Patient F. -/
theorem patientF_table_bounds : (8.86e6 < criticalTargetCells patientFRates ∧
      criticalTargetCells patientFRates < 8.87e6) ∧
    (45.11 < basicReprodNumber patientFRates patientU0 ∧
      basicReprodNumber patientFRates patientU0 < 45.12) := by
  rw [patientF_exact.1, patientF_exact.2]; norm_num

/-- Exact rational `U_c` and `R₀` for Patient G. -/
theorem patientG_exact : criticalTargetCells patientGRates = 3640000000 / 41 ∧
    basicReprodNumber patientGRates patientU0 = 410 / 91 := by
  rw [criticalTargetCells_def, basicReprodNumber_def, reprodNumber_def, patientU0_def]
  constructor <;> norm_num

/-- Supercriticality `U_c < U₀` for Patient G. -/
theorem patientG_criticalTargetCells_lt : criticalTargetCells patientGRates < patientU0 := by
  rw [patientG_exact.1, patientU0_def]; norm_num

/-- Supercriticality `1 < R₀` for Patient G. -/
theorem patientG_one_lt_basicReprodNumber : 1 < basicReprodNumber patientGRates patientU0 := by
  rw [patientG_exact.2]; norm_num

/-- Tight exact rational bounds on `criticalTargetCells` and `basicReprodNumber` for Patient G. -/
theorem patientG_table_bounds : (8.87e7 < criticalTargetCells patientGRates ∧
      criticalTargetCells patientGRates < 8.88e7) ∧
    (4.50 < basicReprodNumber patientGRates patientU0 ∧
      basicReprodNumber patientGRates patientU0 < 4.51) := by
  rw [patientG_exact.1, patientG_exact.2]; norm_num

/-- Exact rational `U_c` and `R₀` for Patient H. -/
theorem patientH_exact : criticalTargetCells patientHRates = 966000000000 / 182221 ∧
    basicReprodNumber patientHRates patientU0 = 182221 / 2415 := by
  rw [criticalTargetCells_def, basicReprodNumber_def, reprodNumber_def, patientU0_def]
  constructor <;> norm_num

/-- Supercriticality `U_c < U₀` for Patient H. -/
theorem patientH_criticalTargetCells_lt : criticalTargetCells patientHRates < patientU0 := by
  rw [patientH_exact.1, patientU0_def]; norm_num

/-- Supercriticality `1 < R₀` for Patient H. -/
theorem patientH_one_lt_basicReprodNumber : 1 < basicReprodNumber patientHRates patientU0 := by
  rw [patientH_exact.2]; norm_num

/-- Tight exact rational bounds on `criticalTargetCells` and `basicReprodNumber` for Patient H. -/
theorem patientH_table_bounds : (5.30e6 < criticalTargetCells patientHRates ∧
      criticalTargetCells patientHRates < 5.31e6) ∧
    (75.45 < basicReprodNumber patientHRates patientU0 ∧
      basicReprodNumber patientHRates patientU0 < 75.46) := by
  rw [patientH_exact.1, patientH_exact.2]; norm_num

/-- Exact rational `U_c` and `R₀` for Patient I. -/
theorem patientI_exact : criticalTargetCells patientIRates = 1206000000000 / 23023 ∧
    basicReprodNumber patientIRates patientU0 = 23023 / 3015 := by
  rw [criticalTargetCells_def, basicReprodNumber_def, reprodNumber_def, patientU0_def]
  constructor <;> norm_num

/-- Supercriticality `U_c < U₀` for Patient I. -/
theorem patientI_criticalTargetCells_lt : criticalTargetCells patientIRates < patientU0 := by
  rw [patientI_exact.1, patientU0_def]; norm_num

/-- Supercriticality `1 < R₀` for Patient I. -/
theorem patientI_one_lt_basicReprodNumber : 1 < basicReprodNumber patientIRates patientU0 := by
  rw [patientI_exact.2]; norm_num

/-- Tight exact rational bounds on `criticalTargetCells` and `basicReprodNumber` for Patient I. -/
theorem patientI_table_bounds : (5.23e7 < criticalTargetCells patientIRates ∧
      criticalTargetCells patientIRates < 5.24e7) ∧
    (7.63 < basicReprodNumber patientIRates patientU0 ∧
      basicReprodNumber patientIRates patientU0 < 7.64) := by
  rw [patientI_exact.1, patientI_exact.2]; norm_num

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint 3-state asymptotic and 2-state QSS witness for any supercritical initial state
`(u₀, 0, v₀)` with `U_c < u₀` and `0 < v₀`. -/
theorem untreated_and_qss_witness {r : TargetCellRates} {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    0 < finalTargetCells r u₀ 0 v₀ ∧
      finalTargetCells r u₀ 0 v₀ < criticalTargetCells r ∧
      mkState (finalTargetCells r u₀ 0 v₀) 0 0 ∈ stableEquilSet r ∧
      Tendsto (untreatedSol r (mkState u₀ 0 v₀)) atTop
        (𝓝 (mkState (finalTargetCells r u₀ 0 v₀) 0 0)) ∧
      0 < qssPeakTime r u₀ v₀ ∧
      qssSol r (qssMkState u₀ v₀) (qssPeakTime r u₀ v₀) 0 = criticalTargetCells r ∧
      0 < -(criticalTargetCells r) * Real.lambertW (-(reprodNumber r u₀ *
          Real.exp (-(reprodNumber r u₀ + (r.beta / r.delta) * v₀)))) ∧
      -(criticalTargetCells r) * Real.lambertW (-(reprodNumber r u₀ *
          Real.exp (-(reprodNumber r u₀ + (r.beta / r.delta) * v₀)))) <
        criticalTargetCells r ∧
      Tendsto (fun t ↦ qssSol r (qssMkState u₀ v₀) t 0) atTop
        (𝓝 (-(criticalTargetCells r) * Real.lambertW (-(reprodNumber r u₀ *
          Real.exp (-(reprodNumber r u₀ + (r.beta / r.delta) * v₀)))))) ∧
      Tendsto (fun t ↦ qssSol r (qssMkState u₀ v₀) t 1) atTop (𝓝 0) := by
  have hu₀ : 0 < u₀ := (criticalTargetCells_pos r).trans hu
  have hx₀_act : mkState u₀ 0 v₀ ∈ activeStateSetX := by
    rw [mem_activeStateSetX_iff]; exact ⟨hu₀, le_rfl, hv⟩
  have hy₀_act : qssMkState u₀ v₀ ∈ qssActiveSet := by
    rw [mem_qssActiveSet_iff]; exact ⟨hu₀, hv⟩
  have hx := (untreatedSol_spec r (activeStateSetX_subset_stateSetX hx₀_act)).1
  have hy := (qssSol_spec r (qssActiveSet_subset_qssStateSet hy₀_act)).1
  have hu_pos := finalTargetCells_pos r hu₀ le_rfl hv.le
  have hu_lt := finalTargetCells_lt_criticalTargetCells r u₀ le_rfl hv
  have hmem : mkState (finalTargetCells r u₀ 0 v₀) 0 0 ∈ stableEquilSet r := by
    rw [mem_stableEquilSet_iff]; exact ⟨hu_pos.le, hu_lt, rfl, rfl⟩
  have hlim3 : Tendsto (untreatedSol r (mkState u₀ 0 v₀)) atTop
      (𝓝 (mkState (finalTargetCells r u₀ 0 v₀) 0 0)) := by
    simpa [mkState_apply_zero, mkState_apply_one, mkState_apply_two] using
      hx.tendsto_equil_finalTargetCells hx₀_act
  have hqss_u := hy.tendsto_targetCells hy₀_act
  simp only [qssMkState_apply_zero, qssMkState_apply_one] at hqss_u
  refine ⟨hu_pos, hu_lt, hmem, hlim3, qssPeakTime_pos r hu hv,
    qssSol_targetCells_at_qssPeakTime r hu hv, hqss_u.1, hqss_u.2.1, hqss_u.2.2,
    hy.tendsto_virusLoad_zero (qssActiveSet_subset_qssStateSet hy₀_act)⟩

/-- Joint intended-domain asymptotic and QSS witness for COVID-19 Patient A starting from
`patientDefaultState` and `patientDefaultQssState`. -/
theorem patientA_asymptotic_witness :
    0 < finalTargetCells patientARates patientU0 0 patientV0 ∧
      finalTargetCells patientARates patientU0 0 patientV0 < criticalTargetCells patientARates ∧
      mkState (finalTargetCells patientARates patientU0 0 patientV0) 0 0 ∈
        stableEquilSet patientARates ∧
      Tendsto (untreatedSol patientARates patientDefaultState) atTop
        (𝓝 (mkState (finalTargetCells patientARates patientU0 0 patientV0) 0 0)) ∧
      0 < qssPeakTime patientARates patientU0 patientV0 ∧
      qssSol patientARates patientDefaultQssState
        (qssPeakTime patientARates patientU0 patientV0) 0 = criticalTargetCells patientARates ∧
      0 < -(criticalTargetCells patientARates) * Real.lambertW
          (-(reprodNumber patientARates patientU0 * Real.exp
            (-(reprodNumber patientARates patientU0 +
              (patientARates.beta / patientARates.delta) * patientV0)))) ∧
      -(criticalTargetCells patientARates) * Real.lambertW
          (-(reprodNumber patientARates patientU0 * Real.exp
            (-(reprodNumber patientARates patientU0 +
              (patientARates.beta / patientARates.delta) * patientV0)))) <
        criticalTargetCells patientARates ∧
      Tendsto (fun t ↦ qssSol patientARates patientDefaultQssState t 0) atTop
        (𝓝 (-(criticalTargetCells patientARates) * Real.lambertW
          (-(reprodNumber patientARates patientU0 * Real.exp
            (-(reprodNumber patientARates patientU0 +
              (patientARates.beta / patientARates.delta) * patientV0)))))) ∧
      Tendsto (fun t ↦ qssSol patientARates patientDefaultQssState t 1) atTop (𝓝 0) := by
  rw [patientDefaultState_def, patientDefaultQssState_def]
  exact untreated_and_qss_witness patientA_criticalTargetCells_lt (by rw [patientV0_def]; norm_num)

/-- Joint intended-domain asymptotic and QSS witness for COVID-19 Patient E starting from
`patientDefaultState` and `patientDefaultQssState`. -/
theorem patientE_asymptotic_witness :
    0 < finalTargetCells patientERates patientU0 0 patientV0 ∧
      finalTargetCells patientERates patientU0 0 patientV0 < criticalTargetCells patientERates ∧
      mkState (finalTargetCells patientERates patientU0 0 patientV0) 0 0 ∈
        stableEquilSet patientERates ∧
      Tendsto (untreatedSol patientERates patientDefaultState) atTop
        (𝓝 (mkState (finalTargetCells patientERates patientU0 0 patientV0) 0 0)) ∧
      0 < qssPeakTime patientERates patientU0 patientV0 ∧
      qssSol patientERates patientDefaultQssState
        (qssPeakTime patientERates patientU0 patientV0) 0 = criticalTargetCells patientERates ∧
      0 < -(criticalTargetCells patientERates) * Real.lambertW
          (-(reprodNumber patientERates patientU0 * Real.exp
            (-(reprodNumber patientERates patientU0 +
              (patientERates.beta / patientERates.delta) * patientV0)))) ∧
      -(criticalTargetCells patientERates) * Real.lambertW
          (-(reprodNumber patientERates patientU0 * Real.exp
            (-(reprodNumber patientERates patientU0 +
              (patientERates.beta / patientERates.delta) * patientV0)))) <
        criticalTargetCells patientERates ∧
      Tendsto (fun t ↦ qssSol patientERates patientDefaultQssState t 0) atTop
        (𝓝 (-(criticalTargetCells patientERates) * Real.lambertW
          (-(reprodNumber patientERates patientU0 * Real.exp
            (-(reprodNumber patientERates patientU0 +
              (patientERates.beta / patientERates.delta) * patientV0)))))) ∧
      Tendsto (fun t ↦ qssSol patientERates patientDefaultQssState t 1) atTop (𝓝 0) := by
  rw [patientDefaultState_def, patientDefaultQssState_def]
  exact untreated_and_qss_witness patientE_criticalTargetCells_lt (by rw [patientV0_def]; norm_num)

private lemma patient_stability_witness_of_lt {r : TargetCellRates}
    (hu : criticalTargetCells r < patientU0) :
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ stateSetX,
        dist x₀ (mkState (finalTargetCells r patientU0 0 patientV0) 0 0) < δ → ∀ t ≥ (0 : ℝ),
          dist (untreatedSol r x₀ t)
            (mkState (finalTargetCells r patientU0 0 patientV0) 0 0) < ε) ∧
      mkState patientU0 0 0 ∈ unstableEquilSet r ∧
      (∀ ε > (0 : ℝ), ∃ x₀ ∈ activeStateSetX, dist x₀ (mkState patientU0 0 0) < ε ∧
        ∀ᶠ t in atTop, patientU0 - criticalTargetCells r ≤
          dist (untreatedSol r x₀ t) (mkState patientU0 0 0)) := by
  have hu₀ : 0 < patientU0 := (criticalTargetCells_pos r).trans hu
  have hv₀ : 0 < patientV0 := by rw [patientV0_def]; norm_num
  have hmem_s : mkState (finalTargetCells r patientU0 0 patientV0) 0 0 ∈ stableEquilSet r := by
    rw [mem_stableEquilSet_iff]
    exact ⟨(finalTargetCells_pos r hu₀ le_rfl hv₀.le).le,
      finalTargetCells_lt_criticalTargetCells r patientU0 le_rfl hv₀, rfl, rfl⟩
  have hmem_u : mkState patientU0 0 0 ∈ unstableEquilSet r := by
    rw [mem_unstableEquilSet_iff]; exact ⟨hu.le, rfl, rfl⟩
  exact ⟨fun ε hε ↦ lyapunovStable_stableEquilSet r _ hmem_s ε hε, hmem_u,
    fun ε hε ↦ not_stable_unstableEquilSet r hu hε⟩

/-- Equilibrium Lyapunov stability of `(U_∞, 0, 0)` and instability of `(U₀, 0, 0)` for
Patient A. -/
theorem patientA_stability_witness :
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ stateSetX,
        dist x₀ (mkState (finalTargetCells patientARates patientU0 0 patientV0) 0 0) < δ →
          ∀ t ≥ (0 : ℝ), dist (untreatedSol patientARates x₀ t)
            (mkState (finalTargetCells patientARates patientU0 0 patientV0) 0 0) < ε) ∧
      mkState patientU0 0 0 ∈ unstableEquilSet patientARates ∧
      (∀ ε > (0 : ℝ), ∃ x₀ ∈ activeStateSetX, dist x₀ (mkState patientU0 0 0) < ε ∧
        ∀ᶠ t in atTop, patientU0 - criticalTargetCells patientARates ≤
          dist (untreatedSol patientARates x₀ t) (mkState patientU0 0 0)) :=
  patient_stability_witness_of_lt patientA_criticalTargetCells_lt

/-- Equilibrium Lyapunov stability of `(U_∞, 0, 0)` and instability of `(U₀, 0, 0)` for
Patient E. -/
theorem patientE_stability_witness :
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ stateSetX,
        dist x₀ (mkState (finalTargetCells patientERates patientU0 0 patientV0) 0 0) < δ →
          ∀ t ≥ (0 : ℝ), dist (untreatedSol patientERates x₀ t)
            (mkState (finalTargetCells patientERates patientU0 0 patientV0) 0 0) < ε) ∧
      mkState patientU0 0 0 ∈ unstableEquilSet patientERates ∧
      (∀ ε > (0 : ℝ), ∃ x₀ ∈ activeStateSetX, dist x₀ (mkState patientU0 0 0) < ε ∧
        ∀ᶠ t in atTop, patientU0 - criticalTargetCells patientERates ≤
          dist (untreatedSol patientERates x₀ t) (mkState patientU0 0 0)) :=
  patient_stability_witness_of_lt patientE_criticalTargetCells_lt

/-- Critical antiviral inhibition thresholds `1 - U_c / U₀` for Patients B and E, separating
sub-potent and super-potent drug efficacies. -/
theorem patientB_patientE_inhibit_thresholds :
    (0.73 < 1 - criticalTargetCells patientBRates / patientU0 ∧
      1 - criticalTargetCells patientBRates / patientU0 < 0.90) ∧
    (0.54 < 1 - criticalTargetCells patientERates / patientU0 ∧
      1 - criticalTargetCells patientERates / patientU0 < 0.80) := by
  rw [patientB_exact.1, patientE_exact.1, patientU0_def]
  norm_num

/-- Inhibited basic reproduction numbers for Patients B (`η_p = 0.73` vs `0.90`) and E
(`η_p = 0.54` vs `0.80`), confirming sub-potent (`R₀ > 1`) vs super-potent (`R₀ < 1`) regimes. -/
theorem patientB_patientE_inhibit_reprodNumber :
    1 < basicReprodNumber (patientBRates.inhibit 0 0.73 zero_lt_one (by norm_num)) patientU0 ∧
      basicReprodNumber (patientBRates.inhibit 0 0.90 zero_lt_one (by norm_num)) patientU0 < 1 ∧
      1 < basicReprodNumber (patientERates.inhibit 0 0.54 zero_lt_one (by norm_num)) patientU0 ∧
      basicReprodNumber (patientERates.inhibit 0 0.80 zero_lt_one (by norm_num)) patientU0 < 1 := by
  rw [basicReprodNumber_def, reprodNumber_def, basicReprodNumber_def, reprodNumber_def,
    basicReprodNumber_def, reprodNumber_def, basicReprodNumber_def, reprodNumber_def,
    patientU0_def]
  simp only [TargetCellRates.inhibit_beta, TargetCellRates.inhibit_delta,
    TargetCellRates.inhibit_p, TargetCellRates.inhibit_c, patientBRates_beta,
    patientBRates_delta, patientBRates_p, patientBRates_c, patientERates_beta,
    patientERates_delta, patientERates_p, patientERates_c]
  norm_num

/-! ### Compiling Disproof of Section 3.1 `\eqref{eq:Uinf}` Minus-Sign Discrepancy -/

/-- Minus-sign variant `(β / c) * ((p / δ) * i₀ - v₀)` of `initialConstant`, defined for the
counterexample `finalTargetCells_minus_sign_ne_limit`. -/
noncomputable def initialConstantPaper (r : TargetCellRates) (i₀ v₀ : ℝ) : ℝ :=
  (r.beta / r.c) * ((r.p / r.delta) * i₀ - v₀)

/-- Definitional unfolding of `initialConstantPaper`. -/
theorem initialConstantPaper_def (r : TargetCellRates) (i₀ v₀ : ℝ) :
    initialConstantPaper r i₀ v₀ = (r.beta / r.c) * ((r.p / r.delta) * i₀ - v₀) :=
  rfl

/-- For any positive `u₀ > 0` and nonnegative `i₀, v₀ ≥ 0`, the Lambert-`W` factor in
`finalTargetCells` is strictly negative. -/
theorem lambertW_finalTargetCells_neg (r : TargetCellRates) {u₀ i₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hi₀ : 0 ≤ i₀) (hv₀ : 0 ≤ v₀) :
    Real.lambertW
      (-(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀)))) < 0 := by
  have hz_mem := neg_reprodNumber_mul_exp_mem_Icc r hu₀.le hi₀ hv₀
  have hR_pos : 0 < reprodNumber r u₀ := by
    rw [reprodNumber_eq_div_criticalTargetCells]
    exact div_pos hu₀ (criticalTargetCells_pos r)
  have hz_neg : -(reprodNumber r u₀ *
      Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀))) < 0 :=
    neg_neg_of_pos (mul_pos hR_pos (Real.exp_pos _))
  rw [← Real.lambertW_zero]
  exact Real.lambertW_strictMonoOn hz_mem.1 (neg_nonpos.mpr (Real.exp_pos _).le) hz_neg

/-- Counterexample on `fig2Rates` with `fig2InitState` (`u₀ = 3, i₀ = 0, v₀ = 0.1`): the
minus-sign expression using `initialConstantPaper` differs strictly from
`finalTargetCells fig2Rates 3 0 0.1` and hence is not the `t → ∞` limit of
`untreatedSol fig2Rates fig2InitState · 0`; moreover, the Lambert-`W` factor is strictly negative
and lies outside `(0, 1)`. -/
theorem finalTargetCells_minus_sign_ne_limit :
    -(criticalTargetCells fig2Rates) * Real.lambertW (-(reprodNumber fig2Rates 3 *
        Real.exp (-(reprodNumber fig2Rates 3 + initialConstantPaper fig2Rates 0 0.1)))) ≠
      finalTargetCells fig2Rates 3 0 0.1 ∧
      ¬ Tendsto (fun t ↦ untreatedSol fig2Rates fig2InitState t 0) atTop
        (𝓝 (-(criticalTargetCells fig2Rates) * Real.lambertW (-(reprodNumber fig2Rates 3 *
          Real.exp (-(reprodNumber fig2Rates 3 + initialConstantPaper fig2Rates 0 0.1)))))) ∧
      Real.lambertW (-(reprodNumber fig2Rates 3 *
        Real.exp (-(reprodNumber fig2Rates 3 + initialConstant fig2Rates 0 0.1)))) < 0 ∧
      Real.lambertW (-(reprodNumber fig2Rates 3 *
        Real.exp (-(reprodNumber fig2Rates 3 + initialConstant fig2Rates 0 0.1)))) ∉
        Ioo (0 : ℝ) 1 := by
  have hR : reprodNumber fig2Rates 3 = 3 := by rw [reprodNumber_def]; norm_num
  have hKp : initialConstantPaper fig2Rates 0 0.1 = -(1 / 100) := by
    rw [initialConstantPaper_def]; norm_num
  have hKt : initialConstant fig2Rates 0 0.1 = 1 / 100 := by
    rw [initialConstant_def]; norm_num
  set z_paper : ℝ := -(reprodNumber fig2Rates 3 *
    Real.exp (-(reprodNumber fig2Rates 3 + initialConstantPaper fig2Rates 0 0.1)))
  set z_true : ℝ := -(reprodNumber fig2Rates 3 *
    Real.exp (-(reprodNumber fig2Rates 3 + initialConstant fig2Rates 0 0.1)))
  have hz_paper_eq : z_paper = -(3 * Real.exp (-299 / 100)) := by
    simp only [z_paper, hR, hKp]; ring_nf
  have hz_true_eq : z_true = -(3 * Real.exp (-301 / 100)) := by
    simp only [z_true, hR, hKt]; ring_nf
  have hexp_ge : (3 : ℝ) < Real.exp (199 / 100) := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have he2 : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100) := by
      linarith [Real.add_one_le_exp (-1 / 100 : ℝ)]
    have hexp_split : Real.exp (199 / 100) = Real.exp 1 * Real.exp 1 * Real.exp (-1 / 100) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hexp_split]
    nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (-1 / 100 : ℝ)]
  have hz_paper_mem : -Real.exp (-1) ≤ z_paper := by
    rw [hz_paper_eq, neg_le_neg_iff]
    have hmul : 3 * Real.exp (-299 / 100) < Real.exp (199 / 100) * Real.exp (-299 / 100) :=
      mul_lt_mul_of_pos_right hexp_ge (Real.exp_pos _)
    have heq : Real.exp (199 / 100) * Real.exp (-299 / 100) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    linarith
  have hz_lt : z_paper < z_true := by
    rw [hz_paper_eq, hz_true_eq, neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by norm_num)
  have hW_lt : Real.lambertW z_paper < Real.lambertW z_true :=
    Real.lambertW_strictMonoOn hz_paper_mem (hz_paper_mem.trans hz_lt.le) hz_lt
  have hne : -(criticalTargetCells fig2Rates) * Real.lambertW z_paper ≠
      finalTargetCells fig2Rates 3 0 0.1 := by
    rw [finalTargetCells_def]
    exact ne_of_gt (mul_lt_mul_of_neg_left hW_lt (neg_lt_zero.mpr (criticalTargetCells_pos _)))
  have hlim_true : Tendsto (fun t ↦ untreatedSol fig2Rates fig2InitState t 0) atTop
      (𝓝 (finalTargetCells fig2Rates 3 0 0.1)) := by
    have hx := (untreatedSol_spec fig2Rates
      (activeStateSetX_subset_stateSetX fig2InitState_mem_activeStateSetX)).1
    simpa [fig2InitState_def, mkState_apply_zero, mkState_apply_one, mkState_apply_two] using
      hx.tendsto_targetCells_eq_finalTargetCells fig2InitState_mem_activeStateSetX
  have hnot_lim : ¬ Tendsto (fun t ↦ untreatedSol fig2Rates fig2InitState t 0) atTop
      (𝓝 (-(criticalTargetCells fig2Rates) * Real.lambertW z_paper)) :=
    fun h ↦ hne (tendsto_nhds_unique h hlim_true)
  have hW_neg : Real.lambertW z_true < 0 :=
    lambertW_finalTargetCells_neg fig2Rates (by norm_num) le_rfl (by norm_num)
  exact ⟨hne, hnot_lim, hW_neg, fun hm ↦ absurd hm.1 (not_lt_of_ge hW_neg.le)⟩

/-! ### Joint Benchmark & COVID-19 Patient Witnesses -/

/-- Identification between `combinedBenchmarkRates` and `fig2Rates`. -/
theorem combinedBenchmarkRates_eq_fig2Rates : combinedBenchmarkRates = fig2Rates := by
  ext <;> simp [combinedBenchmarkRates_beta, combinedBenchmarkRates_delta,
    combinedBenchmarkRates_p, combinedBenchmarkRates_c, fig2Rates_beta, fig2Rates_delta,
    fig2Rates_p, fig2Rates_c]

/-- Three-state viral spreadability and ordered peak witness for `fig2Rates` starting from
`fig2InitState = (3, 0, 0.1)`. -/
theorem fig2_virus_behavior_witness :
    Spreads (untreatedSol fig2Rates fig2InitState) ∧
      ∃ α₀ > 0, 1 + α₀ < basicReprodNumber fig2Rates 3 ∧
        ∃ t_check_V t_hat_I t_c t_hat_V : ℝ,
          0 < t_check_V ∧ t_check_V < t_hat_I ∧ t_hat_I < t_c ∧ t_c < t_hat_V ∧
          IsLocalMin (fun t ↦ untreatedSol fig2Rates fig2InitState t 2) t_check_V ∧
          IsLocalMax (fun t ↦ untreatedSol fig2Rates fig2InitState t 1) t_hat_I ∧
          untreatedSol fig2Rates fig2InitState t_c 0 = criticalTargetCells fig2Rates ∧
          IsLocalMax (fun t ↦ untreatedSol fig2Rates fig2InitState t 2) t_hat_V ∧
          (∀ t ∈ Ioo 0 t_check_V,
            deriv (fun s ↦ untreatedSol fig2Rates fig2InitState s 2) t < 0) ∧
          (∀ t ∈ Ioo t_check_V t_hat_V,
            0 < deriv (fun s ↦ untreatedSol fig2Rates fig2InitState s 2) t) ∧
          (∀ t > t_hat_V,
            deriv (fun s ↦ untreatedSol fig2Rates fig2InitState s 2) t < 0) := by
  have hx := (untreatedSol_spec fig2Rates
    (activeStateSetX_subset_stateSetX fig2InitState_mem_activeStateSetX)).1
  have huc : criticalTargetCells fig2Rates < 3 := by
    rw [criticalTargetCells_fig2Rates]; norm_num
  have hlog3 : Real.log (3 / criticalTargetCells fig2Rates) < 3 / 2 := by
    rw [criticalTargetCells_fig2Rates, div_one, Real.log_lt_iff_lt_exp (by norm_num)]
    have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hpow : (3 / 2 : ℝ) ^ 3 ≤ Real.exp (3 / 2) :=
      (pow_le_pow_left₀ (by norm_num) hhalf 3).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num)
    exact (by norm_num : (3 : ℝ) < (3 / 2) ^ 3).trans_le hpow
  have hnum : (fig2Rates.c / fig2Rates.p) * 0.1 <
      3 - criticalTargetCells fig2Rates - criticalTargetCells fig2Rates * (3 / 2) := by
    rw [criticalTargetCells_fig2Rates, fig2Rates_c, fig2Rates_p]; norm_num
  have hlt : (fig2Rates.c / fig2Rates.p) * 0.1 < 3 - criticalTargetCells fig2Rates -
      criticalTargetCells fig2Rates * Real.log (3 / criticalTargetCells fig2Rates) := by
    nlinarith [hlog3, criticalTargetCells_pos fig2Rates]
  have hsp : Spreads (untreatedSol fig2Rates fig2InitState) := by
    rw [fig2InitState_def]
    exact spreads_of_virusLoad_lt_excessTargetCells fig2Rates huc (by norm_num) hlt hx
  obtain ⟨α₀, hα₀, hR₀, _, t_check_V, t_hat_I, t_c, t_hat_V, h1, h2, h3, h4,
      hminV, hmaxI, huc_eq, hmaxV, hd1, hd2, hd3⟩ :=
    virus_behavior_from_infection fig2Rates (u₀ := 3) (v₀ := 0.1) (by norm_num) (by norm_num)
      (by simpa [fig2InitState_def] using hx) (by simpa [fig2InitState_def] using hsp)
  exact ⟨hsp, α₀, hα₀, hR₀, t_check_V, t_hat_I, t_c, t_hat_V, h1, h2, h3, h4,
    by simpa [fig2InitState_def] using hminV, by simpa [fig2InitState_def] using hmaxI,
    by simpa [fig2InitState_def] using huc_eq, by simpa [fig2InitState_def] using hmaxV,
    by simpa [fig2InitState_def] using hd1, by simpa [fig2InitState_def] using hd2,
    by simpa [fig2InitState_def] using hd3⟩

/-- Concrete three-state counterexample witness on `fig2Rates` from `fig2InitState`: picking
`t_tr` midway between `t_check_V` and `t_hat_V` yields `η_β^c(U(t_tr)) < 0.9 < 1` while the
pure infection-inhibited three-state viral load does not attain a local maximum at `t_tr`. -/
theorem fig2_pure_inhibitBeta_not_localMax_witness :
    ∃ t_tr > (0 : ℝ),
      criticalInhibitBeta fig2Rates (untreatedSol fig2Rates fig2InitState t_tr 0) < (0.9 : ℝ) ∧
        0 < deriv (fun s ↦ untreatedSol fig2Rates fig2InitState s 2) t_tr ∧
        ¬ IsLocalMax (fun s ↦ treatedSol fig2Rates fig2InitState t_tr 0.9 0
          (by norm_num) zero_lt_one s 2) t_tr := by
  obtain ⟨_, _, _, _, t_check_V, t_hat_I, t_c, t_hat_V, h1, h2, h3, h4,
      _, _, _, _, _, hd2, _⟩ := fig2_virus_behavior_witness
  set t_tr := (t_check_V + t_hat_V) / 2
  have ht_pos : 0 < t_tr := by dsimp [t_tr]; linarith
  have ht_mem : t_tr ∈ Ioo t_check_V t_hat_V :=
    ⟨by dsimp [t_tr]; linarith, by dsimp [t_tr]; linarith⟩
  have hinc : 0 < deriv (fun s ↦ untreatedSol fig2Rates fig2InitState s 2) t_tr := hd2 t_tr ht_mem
  have hx := (untreatedSol_spec fig2Rates
    (activeStateSetX_subset_stateSetX fig2InitState_mem_activeStateSetX)).1
  have hu_lt : untreatedSol fig2Rates fig2InitState t_tr 0 < 3 := by
    have h := hx.strictAnti_targetCells fig2InitState_mem_activeStateSetX le_rfl ht_pos.le ht_pos
    simpa [fig2InitState_def] using h
  have hu_pos : 0 < untreatedSol fig2Rates fig2InitState t_tr 0 :=
    hx.targetCells_pos (by simp [fig2InitState_def]) ht_pos.le
  have hcrit_lt : criticalInhibitBeta fig2Rates (untreatedSol fig2Rates fig2InitState t_tr 0) <
      0.9 := by
    rw [criticalInhibitBeta_eq_criticalInhibitP]
    have hmono := criticalInhibitP_strictMonoOn fig2Rates hu_pos (by norm_num : (0 : ℝ) < 3) hu_lt
    have h3 : criticalInhibitP fig2Rates 3 = 2 / 3 := by
      rw [criticalInhibitP_eq_one_sub_div, criticalTargetCells_fig2Rates]; norm_num
    linarith
  exact ⟨t_tr, ht_pos, hcrit_lt, hinc, (treatedSol_not_localMax_at_treatment_of_pure_inhibitBeta
    fig2Rates fig2InitState_mem_activeStateSetX ht_pos (by norm_num) hinc).2⟩

/-- Concrete three-state pure-`η_p` counterexample witness on `fig2Rates` from `fig2InitState`:
there exist `t_tr ∈ (t_check_V, t_hat_V)` and `η_p ∈ (η_p^c(U(t_tr)), 1)` with `0 < η_p^c(U(t_tr))`
and `0 < deriv V t_tr` such that the treated viral load `V_tr` neither attains a local maximum at
`t_tr` nor decreases strictly on `[t_tr, ∞)`. -/
theorem fig2_pure_inhibitP_not_localMax_witness :
    ∃ t_check_V t_hat_V : ℝ,
      0 < t_check_V ∧ t_check_V < t_hat_V ∧
      IsLocalMin (fun t ↦ untreatedSol fig2Rates fig2InitState t 2) t_check_V ∧
      IsLocalMax (fun t ↦ untreatedSol fig2Rates fig2InitState t 2) t_hat_V ∧
      ∃ t_tr ∈ Ioo t_check_V t_hat_V, ∃ η_p : ℝ, ∃ hp : η_p < 1,
        0 < criticalInhibitP fig2Rates (untreatedSol fig2Rates fig2InitState t_tr 0) ∧
        criticalInhibitP fig2Rates (untreatedSol fig2Rates fig2InitState t_tr 0) < η_p ∧
        0 < deriv (fun s ↦ untreatedSol fig2Rates fig2InitState s 2) t_tr ∧
        ¬ IsLocalMax (fun s ↦ treatedSol fig2Rates fig2InitState t_tr 0 η_p zero_lt_one hp s 2)
          t_tr ∧
        ¬ StrictAntiOn (fun s ↦ treatedSol fig2Rates fig2InitState t_tr 0 η_p zero_lt_one hp s 2)
          (Ici t_tr) := by
  simpa only [← fig2InitState_def] using
    exists_pure_inhibitP_not_localMax_of_spreads fig2Rates (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 0.1)
      (by simpa [fig2InitState_def] using fig2_virus_behavior_witness.1)

/-- Concrete joint non-vacuity witness on `fig2Rates` from `fig2InitState` for
`threeState_antiviral_effective_of_gt_criticalInhibitP` and
`threeState_virusLoad_strictAnti_of_gt_criticalInhibitP`: picking `t_tr = (t_check_V + t_c) / 2`
and `η_p = (lo + 1) / 2` (with `lo = max (η_p^c(U(t_tr))) (1 - c V(t_tr) / (p I(t_tr)))`) jointly
satisfies `t_tr ∈ (t_check_V, t_hat_V)`, `0 < η_p^c(U(t_tr)) < η_p < 1`, and
`p (1 - η_p) I(t_tr) ≤ c V(t_tr)`, yielding strict negative derivative on `(t_tr, ∞)`, a local
maximum at `t_tr`, and the strict global maximum on `[t_check_V, ∞)` at `t_tr`. -/
theorem fig2_threeState_inhibitP_effective_witness :
    ∃ t_check_V t_hat_V : ℝ,
      0 < t_check_V ∧ t_check_V < t_hat_V ∧
      ∃ t_tr ∈ Ioo t_check_V t_hat_V, ∃ η_p : ℝ, ∃ hp : η_p < 1,
        0 < criticalInhibitP fig2Rates (untreatedSol fig2Rates fig2InitState t_tr 0) ∧
        criticalInhibitP fig2Rates (untreatedSol fig2Rates fig2InitState t_tr 0) < η_p ∧
        fig2Rates.p * (1 - η_p) * untreatedSol fig2Rates fig2InitState t_tr 1 ≤
          fig2Rates.c * untreatedSol fig2Rates fig2InitState t_tr 2 ∧
        (∀ t > t_tr,
          deriv (fun s ↦ treatedSol fig2Rates fig2InitState t_tr 0 η_p zero_lt_one hp s 2) t <
            0) ∧
        StrictAntiOn (fun s ↦ treatedSol fig2Rates fig2InitState t_tr 0 η_p zero_lt_one hp s 2)
          (Ici t_tr) ∧
        IsLocalMax (fun s ↦ treatedSol fig2Rates fig2InitState t_tr 0 η_p zero_lt_one hp s 2)
          t_tr ∧
        ∀ t ∈ Ici t_check_V, t ≠ t_tr →
          treatedSol fig2Rates fig2InitState t_tr 0 η_p zero_lt_one hp t 2 <
            treatedSol fig2Rates fig2InitState t_tr 0 η_p zero_lt_one hp t_tr 2 := by
  obtain ⟨_, _, _, _, t_check_V, t_hat_I, t_c, t_hat_V, h1, h2, h3, h4,
      _, _, huc_eq, _, _, hd2, _⟩ := fig2_virus_behavior_witness
  let t_tr : ℝ := (t_check_V + t_c) / 2
  have ht_pos : 0 < t_tr := by dsimp only [t_tr]; linarith
  have ht_lt_c : t_tr < t_c := by dsimp only [t_tr]; linarith
  have ht_mem : t_tr ∈ Ioo t_check_V t_hat_V :=
    ⟨by dsimp only [t_tr]; linarith, ht_lt_c.trans h4⟩
  have hx := (untreatedSol_spec fig2Rates
    (activeStateSetX_subset_stateSetX fig2InitState_mem_activeStateSetX)).1
  have hu_pos : 0 < untreatedSol fig2Rates fig2InitState t_tr 0 :=
    hx.targetCells_pos (by simp [fig2InitState_def]) ht_pos.le
  have hI_pos : 0 < untreatedSol fig2Rates fig2InitState t_tr 1 :=
    hx.infectedCells_pos fig2InitState_mem_activeStateSetX ht_pos
  have hV_pos : 0 < untreatedSol fig2Rates fig2InitState t_tr 2 :=
    hx.virusLoad_pos fig2InitState_mem_activeStateSetX ht_pos.le
  have hcrit_pos :
      0 < criticalInhibitP fig2Rates (untreatedSol fig2Rates fig2InitState t_tr 0) := by
    rw [criticalInhibitP_pos_iff fig2Rates hu_pos, ← huc_eq]
    exact hx.strictAnti_targetCells fig2InitState_mem_activeStateSetX ht_pos.le
      (h1.trans (h2.trans h3)).le ht_lt_c
  have hcrit_lt_one : criticalInhibitP fig2Rates (untreatedSol fig2Rates fig2InitState t_tr 0) <
      1 := criticalInhibitP_lt_one fig2Rates hu_pos
  set ratio : ℝ := (fig2Rates.c * untreatedSol fig2Rates fig2InitState t_tr 2) /
      (fig2Rates.p * untreatedSol fig2Rates fig2InitState t_tr 1)
  have hratio_pos : 0 < ratio :=
    div_pos (mul_pos fig2Rates.c_pos hV_pos) (mul_pos fig2Rates.p_pos hI_pos)
  let hi : ℝ := 1 - ratio
  have hhi_lt_one : hi < 1 := by dsimp only [hi]; linarith
  let lo : ℝ := max (criticalInhibitP fig2Rates (untreatedSol fig2Rates fig2InitState t_tr 0)) hi
  let η_p : ℝ := (lo + 1) / 2
  have hlo_lt_η : lo < η_p := by dsimp only [η_p]; linarith [max_lt hcrit_lt_one hhi_lt_one]
  have hp : η_p < 1 := by dsimp only [η_p]; linarith [max_lt hcrit_lt_one hhi_lt_one]
  have hη : criticalInhibitP fig2Rates (untreatedSol fig2Rates fig2InitState t_tr 0) < η_p :=
    (le_max_left _ _).trans_lt hlo_lt_η
  have hhi_lt_η : hi < η_p := (le_max_right _ _).trans_lt hlo_lt_η
  have hjump : fig2Rates.p * (1 - η_p) * untreatedSol fig2Rates fig2InitState t_tr 1 ≤
      fig2Rates.c * untreatedSol fig2Rates fig2InitState t_tr 2 := by
    have hdiv : 1 - η_p < ratio := sub_lt_comm.mp hhi_lt_η
    have hmul : (1 - η_p) * (fig2Rates.p * untreatedSol fig2Rates fig2InitState t_tr 1) <
        fig2Rates.c * untreatedSol fig2Rates fig2InitState t_tr 2 :=
      (lt_div_iff₀ (mul_pos fig2Rates.p_pos hI_pos)).mp hdiv
    linarith [show fig2Rates.p * (1 - η_p) * untreatedSol fig2Rates fig2InitState t_tr 1 =
      (1 - η_p) * (fig2Rates.p * untreatedSol fig2Rates fig2InitState t_tr 1) by ring]
  obtain ⟨hneg, hanti, hloc, hglob⟩ := threeState_antiviral_effective_of_gt_criticalInhibitP
    fig2Rates fig2InitState_mem_activeStateSetX h1 ht_mem hd2 hp hη hjump
  exact ⟨t_check_V, t_hat_V, h1, h2.trans (h3.trans h4), t_tr, ht_mem, η_p, hp, hcrit_pos, hη,
    hjump, hneg, hanti, hloc, hglob⟩

private lemma patient_virus_behavior_witness_aux {r : TargetCellRates}
    (hu : criticalTargetCells r < patientU0)
    (hlt : (r.c / r.p) * patientV0 < patientU0 - criticalTargetCells r -
      criticalTargetCells r * Real.log (patientU0 / criticalTargetCells r)) :
    Spreads (untreatedSol r patientDefaultState) ∧
      ∃ α₀ > 0, 1 + α₀ < basicReprodNumber r patientU0 ∧
        ∃ t_check_V t_hat_I t_c t_hat_V : ℝ,
          0 < t_check_V ∧ t_check_V < t_hat_I ∧ t_hat_I < t_c ∧ t_c < t_hat_V ∧
          IsLocalMin (fun t ↦ untreatedSol r patientDefaultState t 2) t_check_V ∧
          IsLocalMax (fun t ↦ untreatedSol r patientDefaultState t 1) t_hat_I ∧
          untreatedSol r patientDefaultState t_c 0 = criticalTargetCells r ∧
          IsLocalMax (fun t ↦ untreatedSol r patientDefaultState t 2) t_hat_V ∧
          (∀ t ∈ Ioo 0 t_check_V,
            deriv (fun s ↦ untreatedSol r patientDefaultState s 2) t < 0) ∧
          (∀ t ∈ Ioo t_check_V t_hat_V,
            0 < deriv (fun s ↦ untreatedSol r patientDefaultState s 2) t) ∧
          (∀ t > t_hat_V,
            deriv (fun s ↦ untreatedSol r patientDefaultState s 2) t < 0) := by
  have hx := (untreatedSol_spec r
    (activeStateSetX_subset_stateSetX patientDefaultState_mem_activeStateSetX)).1
  have hu₀ : 0 < patientU0 := by rw [patientU0_def]; norm_num
  have hv₀ : 0 < patientV0 := by rw [patientV0_def]; norm_num
  have hsp : Spreads (untreatedSol r patientDefaultState) := by
    rw [patientDefaultState_def]
    exact spreads_of_virusLoad_lt_excessTargetCells r hu hv₀ hlt hx
  obtain ⟨α₀, hα₀, hR₀, _, t_check_V, t_hat_I, t_c, t_hat_V, h1, h2, h3, h4,
      hminV, hmaxI, huc_eq, hmaxV, hd1, hd2, hd3⟩ :=
    virus_behavior_from_infection r hu₀ hv₀
      (by simpa [patientDefaultState_def] using hx) (by simpa [patientDefaultState_def] using hsp)
  exact ⟨hsp, α₀, hα₀, hR₀, t_check_V, t_hat_I, t_c, t_hat_V, h1, h2, h3, h4,
    by simpa [patientDefaultState_def] using hminV,
    by simpa [patientDefaultState_def] using hmaxI,
    by simpa [patientDefaultState_def] using huc_eq,
    by simpa [patientDefaultState_def] using hmaxV,
    by simpa [patientDefaultState_def] using hd1,
    by simpa [patientDefaultState_def] using hd2,
    by simpa [patientDefaultState_def] using hd3⟩

/-- Three-state viral spreadability and ordered-peak witness for COVID-19 Patient A starting from
`patientDefaultState`. -/
theorem patientA_virus_behavior_witness :
    Spreads (untreatedSol patientARates patientDefaultState) ∧
      ∃ α₀ > 0, 1 + α₀ < basicReprodNumber patientARates patientU0 ∧
        ∃ t_check_V t_hat_I t_c t_hat_V : ℝ,
          0 < t_check_V ∧ t_check_V < t_hat_I ∧ t_hat_I < t_c ∧ t_c < t_hat_V ∧
          IsLocalMin (fun t ↦ untreatedSol patientARates patientDefaultState t 2) t_check_V ∧
          IsLocalMax (fun t ↦ untreatedSol patientARates patientDefaultState t 1) t_hat_I ∧
          untreatedSol patientARates patientDefaultState t_c 0 =
            criticalTargetCells patientARates ∧
          IsLocalMax (fun t ↦ untreatedSol patientARates patientDefaultState t 2) t_hat_V ∧
          (∀ t ∈ Ioo 0 t_check_V,
            deriv (fun s ↦ untreatedSol patientARates patientDefaultState s 2) t < 0) ∧
          (∀ t ∈ Ioo t_check_V t_hat_V,
            0 < deriv (fun s ↦ untreatedSol patientARates patientDefaultState s 2) t) ∧
          (∀ t > t_hat_V,
            deriv (fun s ↦ untreatedSol patientARates patientDefaultState s 2) t < 0) := by
  refine patient_virus_behavior_witness_aux patientA_criticalTargetCells_lt ?_
  have hlog : Real.log (patientU0 / criticalTargetCells patientARates) < 3 := by
    rw [Real.log_lt_iff_lt_exp (div_pos (by rw [patientU0_def]; norm_num)
      (criticalTargetCells_pos _)), patientA_exact.1, patientU0_def]
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : (2 : ℝ) ^ 3 ≤ Real.exp 3 :=
      (pow_le_pow_left₀ (by norm_num) h1 3).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    exact (by norm_num : (4e8 : ℝ) / (488000000 / 9) < 2 ^ 3).trans_le h3
  have hnum : (patientARates.c / patientARates.p) * patientV0 <
      patientU0 - criticalTargetCells patientARates - criticalTargetCells patientARates * 3 := by
    rw [patientU0_def, patientV0_def, patientA_exact.1, patientARates_c, patientARates_p]
    norm_num
  nlinarith [hlog, criticalTargetCells_pos patientARates]

/-- Three-state viral spreadability and ordered-peak witness for COVID-19 Patient E starting from
`patientDefaultState`. -/
theorem patientE_virus_behavior_witness :
    Spreads (untreatedSol patientERates patientDefaultState) ∧
      ∃ α₀ > 0, 1 + α₀ < basicReprodNumber patientERates patientU0 ∧
        ∃ t_check_V t_hat_I t_c t_hat_V : ℝ,
          0 < t_check_V ∧ t_check_V < t_hat_I ∧ t_hat_I < t_c ∧ t_c < t_hat_V ∧
          IsLocalMin (fun t ↦ untreatedSol patientERates patientDefaultState t 2) t_check_V ∧
          IsLocalMax (fun t ↦ untreatedSol patientERates patientDefaultState t 1) t_hat_I ∧
          untreatedSol patientERates patientDefaultState t_c 0 =
            criticalTargetCells patientERates ∧
          IsLocalMax (fun t ↦ untreatedSol patientERates patientDefaultState t 2) t_hat_V ∧
          (∀ t ∈ Ioo 0 t_check_V,
            deriv (fun s ↦ untreatedSol patientERates patientDefaultState s 2) t < 0) ∧
          (∀ t ∈ Ioo t_check_V t_hat_V,
            0 < deriv (fun s ↦ untreatedSol patientERates patientDefaultState s 2) t) ∧
          (∀ t > t_hat_V,
            deriv (fun s ↦ untreatedSol patientERates patientDefaultState s 2) t < 0) := by
  refine patient_virus_behavior_witness_aux patientE_criticalTargetCells_lt ?_
  have hlog : Real.log (patientU0 / criticalTargetCells patientERates) < 1 := by
    rw [Real.log_lt_iff_lt_exp (div_pos (by rw [patientU0_def]; norm_num)
      (criticalTargetCells_pos _)), patientE_exact.1, patientU0_def]
    have h19 : (10 / 9 : ℝ) ≤ Real.exp (1 / 9) := by linarith [Real.add_one_le_exp (1 / 9 : ℝ)]
    have hpow : (10 / 9 : ℝ) ^ 9 ≤ Real.exp 1 :=
      (pow_le_pow_left₀ (by norm_num) h19 9).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    exact (by norm_num : (4e8 : ℝ) / (24120000000 / 151) < (10 / 9) ^ 9).trans_le hpow
  have hnum : (patientERates.c / patientERates.p) * patientV0 <
      patientU0 - criticalTargetCells patientERates - criticalTargetCells patientERates * 1 := by
    rw [patientU0_def, patientV0_def, patientE_exact.1, patientERates_c, patientERates_p]
    norm_num
  nlinarith [hlog, criticalTargetCells_pos patientERates]

private lemma patient_qss_super_effective_of_reprod_lt {r : TargetCellRates} {η_p : ℝ}
    (hu : criticalTargetCells r < patientU0) (hp : η_p < 1)
    (hR_lt : basicReprodNumber (r.inhibit 0 η_p zero_lt_one hp) patientU0 < 1) :
    ∀ t_tr ∈ Ioo 0 (qssPeakTime r patientU0 patientV0),
      qssTreatedPeakTime r patientU0 patientV0 t_tr 0 η_p zero_lt_one hp = t_tr ∧
        TreatmentEffective (qssPeakTime r patientU0 patientV0)
          (qssTreatedPeakTime r patientU0 patientV0 t_tr 0 η_p zero_lt_one hp) ∧
        ∀ t ≥ 0, t ≠ t_tr →
          qssTreatedSol r patientDefaultQssState t_tr 0 η_p zero_lt_one hp t 1 <
            qssTreatedSol r patientDefaultQssState t_tr 0 η_p zero_lt_one hp t_tr 1 := by
  intro t_tr ht_mem
  have hv₀ : 0 < patientV0 := by rw [patientV0_def]; norm_num
  have hu₀ : 0 < patientU0 := by rw [patientU0_def]; norm_num
  have hy := (qssSol_spec r
    (qssActiveSet_subset_qssStateSet patientDefaultQssState_mem_qssActiveSet)).1
  have hy₀_act : qssMkState patientU0 patientV0 ∈ qssActiveSet := by
    simpa [patientDefaultQssState_def] using patientDefaultQssState_mem_qssActiveSet
  have hu_lt : qssSol r (qssMkState patientU0 patientV0) t_tr 0 < patientU0 := by
    have h := hy.strictAnti_targetCells hy₀_act le_rfl ht_mem.1.le ht_mem.1
    simpa [patientDefaultQssState_def] using h
  have hu_pos : 0 < qssSol r (qssMkState patientU0 patientV0) t_tr 0 := by
    have h := hy.targetCells_pos (by simpa [patientDefaultQssState_def] using hu₀) ht_mem.1.le
    simpa [patientDefaultQssState_def] using h
  have hη₀ : criticalInhibitP r patientU0 < η_p := by
    have hR' : treatedReprodNumber r patientU0 0 η_p < 1 := by
      rwa [← reprodNumber_inhibit, ← basicReprodNumber_def]
    rw [treatedReprodNumber_eq_mul_reprodNumber, sub_zero, one_mul,
      reprodNumber_eq_div_criticalTargetCells] at hR'
    have hdiv : 1 - η_p < criticalTargetCells r / patientU0 := by
      calc
        1 - η_p = ((1 - η_p) * (patientU0 / criticalTargetCells r)) *
            (criticalTargetCells r / patientU0) := by
          field_simp [hu₀.ne', (criticalTargetCells_pos r).ne']
        _ < 1 * (criticalTargetCells r / patientU0) :=
          mul_lt_mul_of_pos_right hR' (div_pos (criticalTargetCells_pos r) hu₀)
        _ = criticalTargetCells r / patientU0 := one_mul _
    rw [criticalInhibitP_eq_one_sub_div]
    linarith
  have hη_tr : criticalInhibitP r (qssSol r (qssMkState patientU0 patientV0) t_tr 0) < η_p :=
    (criticalInhibitP_strictMonoOn r hu_pos hu₀ hu_lt).trans hη₀
  obtain ⟨h1, h2, _, h4⟩ :=
    qss_antiviral_effective_of_gt_criticalInhibitP r hu hv₀ ht_mem.1 ht_mem.2 hp hη_tr
  exact ⟨h1, h2, by simpa [patientDefaultQssState_def] using h4⟩

/-- Joint QSS antiviral effectiveness and early-delay witness for COVID-19 Patient B: super-potent
replication inhibition `η_p = 0.90` is effective at every `t_tr ∈ (0, qssPeakTime)` with strict
global viral peak at `t_tr`, whereas sub-potent `η_p = 0.73` admits a small-`v₀` early-treatment
delay window and reversed peak-time ordering with `η₁ = 0.50 < η₂ = 0.73`. -/
theorem patientB_qss_antiviral_witness :
    (∀ t_tr ∈ Ioo 0 (qssPeakTime patientBRates patientU0 patientV0),
      qssTreatedPeakTime patientBRates patientU0 patientV0 t_tr 0 0.90 zero_lt_one (by norm_num) =
          t_tr ∧
        TreatmentEffective (qssPeakTime patientBRates patientU0 patientV0)
          (qssTreatedPeakTime patientBRates patientU0 patientV0 t_tr 0 0.90 zero_lt_one
            (by norm_num)) ∧
        ∀ t ≥ 0, t ≠ t_tr →
          qssTreatedSol patientBRates patientDefaultQssState t_tr 0 0.90 zero_lt_one
              (by norm_num) t 1 <
            qssTreatedSol patientBRates patientDefaultQssState t_tr 0 0.90 zero_lt_one
              (by norm_num) t_tr 1) ∧
      ∃ v_star > (0 : ℝ), ∀ v₀ ∈ Ioo 0 v_star,
        ∃ t_e ∈ Ioo 0 (qssPeakTime patientBRates patientU0 v₀), ∀ t_tr ∈ Ioc 0 t_e,
          qssPeakTime patientBRates patientU0 v₀ <
            qssTreatedPeakTime patientBRates patientU0 v₀ t_tr 0 0.50 zero_lt_one (by norm_num) ∧
          qssTreatedPeakTime patientBRates patientU0 v₀ t_tr 0 0.50 zero_lt_one (by norm_num) <
            qssTreatedPeakTime patientBRates patientU0 v₀ t_tr 0 0.73 zero_lt_one
              (by norm_num) := by
  have hcrit_lt : (0.73 : ℝ) < criticalInhibitP patientBRates patientU0 := by
    rw [criticalInhibitP_eq_one_sub_div, patientB_exact.1, patientU0_def]; norm_num
  refine ⟨patient_qss_super_effective_of_reprod_lt patientB_criticalTargetCells_lt (by norm_num)
      patientB_patientE_inhibit_reprodNumber.2.1, ?_⟩
  exact qss_antiviral_subthreshold_order_inhibitP patientBRates patientB_criticalTargetCells_lt
    (by norm_num) (by norm_num) hcrit_lt

/-- Joint QSS antiviral effectiveness and early-delay witness for COVID-19 Patient E: super-potent
replication inhibition `η_p = 0.80` is effective at every `t_tr ∈ (0, qssPeakTime)`, whereas
sub-potent `η_p = 0.54` admits a small-`v₀` early-treatment delay window and reversed peak-time
ordering with `η₁ = 0.30 < η₂ = 0.54`. -/
theorem patientE_qss_antiviral_witness :
    (∀ t_tr ∈ Ioo 0 (qssPeakTime patientERates patientU0 patientV0),
      qssTreatedPeakTime patientERates patientU0 patientV0 t_tr 0 0.80 zero_lt_one (by norm_num) =
          t_tr ∧
        TreatmentEffective (qssPeakTime patientERates patientU0 patientV0)
          (qssTreatedPeakTime patientERates patientU0 patientV0 t_tr 0 0.80 zero_lt_one
            (by norm_num)) ∧
        ∀ t ≥ 0, t ≠ t_tr →
          qssTreatedSol patientERates patientDefaultQssState t_tr 0 0.80 zero_lt_one
              (by norm_num) t 1 <
            qssTreatedSol patientERates patientDefaultQssState t_tr 0 0.80 zero_lt_one
              (by norm_num) t_tr 1) ∧
      ∃ v_star > (0 : ℝ), ∀ v₀ ∈ Ioo 0 v_star,
        ∃ t_e ∈ Ioo 0 (qssPeakTime patientERates patientU0 v₀), ∀ t_tr ∈ Ioc 0 t_e,
          qssPeakTime patientERates patientU0 v₀ <
            qssTreatedPeakTime patientERates patientU0 v₀ t_tr 0 0.30 zero_lt_one (by norm_num) ∧
          qssTreatedPeakTime patientERates patientU0 v₀ t_tr 0 0.30 zero_lt_one (by norm_num) <
            qssTreatedPeakTime patientERates patientU0 v₀ t_tr 0 0.54 zero_lt_one
              (by norm_num) := by
  have hcrit_lt : (0.54 : ℝ) < criticalInhibitP patientERates patientU0 := by
    rw [criticalInhibitP_eq_one_sub_div, patientE_exact.1, patientU0_def]; norm_num
  refine ⟨patient_qss_super_effective_of_reprod_lt patientE_criticalTargetCells_lt (by norm_num)
      patientB_patientE_inhibit_reprodNumber.2.2.2, ?_⟩
  exact qss_antiviral_subthreshold_order_inhibitP patientERates patientE_criticalTargetCells_lt
    (by norm_num) (by norm_num) hcrit_lt

/-- Joint combined-drug, dead-cell fraction, QSS peak-reduction, and viral-kinetics metrics witness
for COVID-19 Patient A: `(0.6, 0.7)` lies in the strict synergistic effective region
(`η_β < η_β^c`, `η_p < η_p^c`, yet `R_tr = 54/61 < 1`), is effective under the QSS flow at every
`t_tr ∈ (0, qssPeakTime)` with `0 < ΔV` and strictly reduced viral trajectory, strictly reduces
the terminal dead-cell fraction `deadCellFraction` at Patient A's true `initialConstant`, and has
finite shedding duration `infectionDuration 100` along the untreated three-state trajectory. -/
theorem patientA_combined_and_metrics_witness :
    ((0.6 : ℝ), (0.7 : ℝ)) ∈ combinedEffectiveRegion patientARates patientU0 ∧
      ((0.6 : ℝ), (0.7 : ℝ)) ∈ synergisticEffectiveRegion patientARates patientU0 ∧
      ((0.6 : ℝ), (0.7 : ℝ)) ∉ singleDrugEffectiveRegion patientARates patientU0 ∧
      (∀ t_tr ∈ Ioo 0 (qssPeakTime patientARates patientU0 patientV0),
        qssTreatedPeakTime patientARates patientU0 patientV0 t_tr 0.6 0.7
            (by norm_num) (by norm_num) = t_tr ∧
          TreatmentEffective (qssPeakTime patientARates patientU0 patientV0)
            (qssTreatedPeakTime patientARates patientU0 patientV0 t_tr 0.6 0.7
              (by norm_num) (by norm_num)) ∧
          (∀ t ≥ 0,
            qssTreatedSol patientARates patientDefaultQssState t_tr 0.6 0.7
                (by norm_num) (by norm_num) t 1 <
              qssSol patientARates patientDefaultQssState
                (qssPeakTime patientARates patientU0 patientV0) 1) ∧
          0 < peakViralReduction
            (qssSol patientARates patientDefaultQssState
              (qssPeakTime patientARates patientU0 patientV0) 1)
            (qssTreatedSol patientARates patientDefaultQssState t_tr 0.6 0.7
              (by norm_num) (by norm_num)
              (qssTreatedPeakTime patientARates patientU0 patientV0 t_tr 0.6 0.7
                (by norm_num) (by norm_num)) 1)) ∧
      deadCellFraction (treatedReprodNumber patientARates patientU0 0.6 0.7)
          (initialConstant (patientARates.inhibit 0.6 0.7 (by norm_num) (by norm_num))
            0 patientV0) <
        deadCellFraction (basicReprodNumber patientARates patientU0)
          (initialConstant patientARates 0 patientV0) ∧
      MeasureTheory.volume
          {t : ℝ | 0 ≤ t ∧ (100 : ℝ) < untreatedSol patientARates patientDefaultState t 2} < ⊤ ∧
      0 ≤ infectionDuration 100 (fun t ↦ untreatedSol patientARates patientDefaultState t 2) := by
  have hu₀ : 0 < patientU0 := by rw [patientU0_def]; norm_num
  have hv₀ : 0 < patientV0 := by rw [patientV0_def]; norm_num
  have hcrit_eq : criticalInhibitP patientARates patientU0 = 389 / 450 := by
    rw [criticalInhibitP_eq_one_sub_div, patientA_exact.1, patientU0_def]; norm_num
  have hcritB_eq : criticalInhibitBeta patientARates patientU0 = 389 / 450 := by
    rw [criticalInhibitBeta_eq_criticalInhibitP, hcrit_eq]
  have hR_tr : treatedReprodNumber patientARates patientU0 0.6 0.7 = 54 / 61 := by
    rw [treatedReprodNumber_eq_mul_reprodNumber, ← basicReprodNumber_def, patientA_exact.2]
    norm_num
  have hbox : ((0.6 : ℝ), (0.7 : ℝ)) ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by norm_num
  have hmem_comb : ((0.6 : ℝ), (0.7 : ℝ)) ∈ combinedEffectiveRegion patientARates patientU0 := by
    rw [mem_combinedEffectiveRegion_iff_treatedReprodNumber_lt_one patientARates hu₀ hbox, hR_tr]
    norm_num
  have hmem_syn : ((0.6 : ℝ), (0.7 : ℝ)) ∈ synergisticEffectiveRegion patientARates patientU0 := by
    rw [mem_synergisticEffectiveRegion_iff, hcritB_eq, hcrit_eq]
    exact ⟨hmem_comb, by norm_num, by norm_num⟩
  have hnot_sin : ((0.6 : ℝ), (0.7 : ℝ)) ∉ singleDrugEffectiveRegion patientARates patientU0 := by
    rw [mem_singleDrugEffectiveRegion_iff, hcritB_eq, hcrit_eq]; norm_num
  have hqss_eff : ∀ t_tr ∈ Ioo 0 (qssPeakTime patientARates patientU0 patientV0),
      qssTreatedPeakTime patientARates patientU0 patientV0 t_tr 0.6 0.7
          (by norm_num) (by norm_num) = t_tr ∧
        TreatmentEffective (qssPeakTime patientARates patientU0 patientV0)
          (qssTreatedPeakTime patientARates patientU0 patientV0 t_tr 0.6 0.7
            (by norm_num) (by norm_num)) ∧
        (∀ t ≥ 0,
          qssTreatedSol patientARates patientDefaultQssState t_tr 0.6 0.7
              (by norm_num) (by norm_num) t 1 <
            qssSol patientARates patientDefaultQssState
              (qssPeakTime patientARates patientU0 patientV0) 1) ∧
        0 < peakViralReduction
          (qssSol patientARates patientDefaultQssState
            (qssPeakTime patientARates patientU0 patientV0) 1)
          (qssTreatedSol patientARates patientDefaultQssState t_tr 0.6 0.7
            (by norm_num) (by norm_num)
            (qssTreatedPeakTime patientARates patientU0 patientV0 t_tr 0.6 0.7
              (by norm_num) (by norm_num)) 1) := by
    intro t_tr ht_mem
    have hy := (qssSol_spec patientARates
      (qssActiveSet_subset_qssStateSet patientDefaultQssState_mem_qssActiveSet)).1
    have hy₀_act : qssMkState patientU0 patientV0 ∈ qssActiveSet := by
      simpa [patientDefaultQssState_def] using patientDefaultQssState_mem_qssActiveSet
    have hu_lt : qssSol patientARates (qssMkState patientU0 patientV0) t_tr 0 < patientU0 := by
      have h := hy.strictAnti_targetCells hy₀_act le_rfl ht_mem.1.le ht_mem.1
      simpa [patientDefaultQssState_def] using h
    have hR_tr_t : treatedReprodNumber patientARates
        (qssSol patientARates (qssMkState patientU0 patientV0) t_tr 0) 0.6 0.7 < 1 := by
      have hR_lt : treatedReprodNumber patientARates
          (qssSol patientARates (qssMkState patientU0 patientV0) t_tr 0) 0.6 0.7 <
          treatedReprodNumber patientARates patientU0 0.6 0.7 := by
        rw [treatedReprodNumber_def, treatedReprodNumber_def]
        have hpos : 0 < (patientARates.p * (1 - 0.7)) * (patientARates.beta * (1 - 0.6)) /
            (patientARates.c * patientARates.delta) :=
          div_pos (mul_pos (mul_pos patientARates.p_pos (by norm_num))
            (mul_pos patientARates.beta_pos (by norm_num)))
            (mul_pos patientARates.c_pos patientARates.delta_pos)
        simpa [mul_assoc, mul_div_assoc] using mul_lt_mul_of_pos_right hu_lt hpos
      rw [hR_tr] at hR_lt
      linarith
    obtain ⟨h1, h2, _, _⟩ := qss_antiviral_effective_of_treatedReprodNumber_lt_one patientARates
      patientA_criticalTargetCells_lt hv₀ ht_mem.1 ht_mem.2 (by norm_num) (by norm_num) hR_tr_t
    obtain ⟨hpeak_all, _, _, hdv_pos⟩ := qss_antiviral_peak_reduction patientARates
      (η_β := 0.6) (η_p := 0.7) patientA_criticalTargetCells_lt hv₀ ht_mem.1.le ht_mem.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    rw [patientDefaultQssState_def]
    exact ⟨h1, h2, hpeak_all, hdv_pos⟩
  have hdead :
      deadCellFraction (treatedReprodNumber patientARates patientU0 0.6 0.7)
          (initialConstant (patientARates.inhibit 0.6 0.7 (by norm_num) (by norm_num))
            0 patientV0) <
        deadCellFraction (basicReprodNumber patientARates patientU0)
          (initialConstant patientARates 0 patientV0) := by
    rw [basicReprodNumber_def, ← reprodNumber_inhibit patientARates patientU0 0.6 0.7
        (by norm_num) (by norm_num),
      ← one_sub_finalTargetCells_inhibit_div_eq_deadCellFraction patientARates hu₀
        (by norm_num) (by norm_num),
      ← one_sub_finalTargetCells_div_eq_deadCellFraction patientARates hu₀ 0 patientV0]
    exact deadCellFraction_treated_lt_untreated patientARates hu₀ le_rfl hv₀.le
      (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  have hx := (untreatedSol_spec patientARates
    (activeStateSetX_subset_stateSetX patientDefaultState_mem_activeStateSetX)).1
  have hfin := measure_infectionDuration_set_lt_top (by norm_num : (0 : ℝ) < 100)
    (hx.tendsto_virusLoad_zero (activeStateSetX_subset_stateSetX
      patientDefaultState_mem_activeStateSetX))
  exact ⟨hmem_comb, hmem_syn, hnot_sin, hqss_eff, hdead, hfin, infectionDuration_nonneg _ _⟩

/-- Complete equilibrium stability, critical-boundary stability, set-level instability,
punctured-set attraction, and non-open-neighborhood witness for `fig2Rates`
(`Theorem \ref{theo:AS}`). -/
theorem fig2_equilibrium_stability_witness :
    mkState (criticalTargetCells fig2Rates) 0 0 ∈ unstableEquilSet fig2Rates ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ stateSetX,
        dist x₀ (mkState (criticalTargetCells fig2Rates) 0 0) < δ → ∀ t ≥ (0 : ℝ),
          dist (untreatedSol fig2Rates x₀ t)
            (mkState (criticalTargetCells fig2Rates) 0 0) < ε) ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ stateSetX,
        Metric.infDist x₀ (stableEquilSet fig2Rates) < δ → ∀ t ≥ (0 : ℝ),
          Metric.infDist (untreatedSol fig2Rates x₀ t) (stableEquilSet fig2Rates) < ε) ∧
      (∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ x₀ ∈ activeStateSetX,
        Metric.infDist x₀ (unstableEquilSet fig2Rates) < δ ∧
        ∀ᶠ t in atTop, ε ≤ Metric.infDist (untreatedSol fig2Rates x₀ t)
          (unstableEquilSet fig2Rates)) ∧
      puncturedStableEquilSet fig2Rates ⊂ stableEquilSet fig2Rates ∧
      (∃ x_s ∈ puncturedStableEquilSet fig2Rates,
        Tendsto (untreatedSol fig2Rates fig2InitState) atTop (𝓝 x_s)) ∧
      (∀ δ > (0 : ℝ), ∃ x₀ ∈ stateSetX,
        Metric.infDist x₀ (stableEquilSet fig2Rates) < δ ∧
        ¬ ∃ x_s ∈ stableEquilSet fig2Rates, Tendsto (untreatedSol fig2Rates x₀) atTop (𝓝 x_s)) := by
  obtain ⟨hc_mem, hc_stab⟩ := lyapunovStable_criticalTargetCells fig2Rates
  exact ⟨hc_mem, hc_stab, lyapunovStable_set_stableEquilSet fig2Rates,
    not_lyapunovStable_set_unstableEquilSet fig2Rates,
    puncturedStableEquilSet_ssubset_stableEquilSet fig2Rates,
    exists_tendsto_puncturedStableEquilSet_of_mem_activeStateSetX fig2Rates
      fig2InitState_mem_activeStateSetX,
    not_uniformlyAttracting_stableEquilSet_in_stateSetX fig2Rates⟩

end Papers.arxiv_2012_15585
