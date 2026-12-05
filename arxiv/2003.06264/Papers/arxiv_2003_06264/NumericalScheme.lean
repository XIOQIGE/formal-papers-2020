module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, "A Non-Iterative
   Transformation Method for an Extended Blasius Problem", arXiv:2003.06264v1,
   https://arxiv.org/abs/2003.06264, DOI: https://doi.org/10.1002/mma.6902. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_06264.Defs
public import PaperLib.NumericalAnalysis.Approximation.RichardsonExtrapolation

/-!
# Dyadic Mesh Refinement, Richardson Extrapolation Tableau, and Numerical Verification

Formalization of the numerical scheme and benchmark tables for R. Fazio, *A Non-Iterative
Transformation Method for an Extended Blasius Problem*, `arXiv:2003.06264v1` (`ExBlasius2020.tex`),
proved unconditionally under standard Lean axioms:

1. **Dyadic mesh sequence**:
   step sizes `fazioGridStep g = 0.001 / 2 ^ g` for `g = 0, …, 7` and convergence
   `fazioGridStep g → 0` as `g → ∞`.
2. **Constant-denominator Richardson extrapolation tableau**:
   recursive lower-triangular tableau `fazioExtrapTableau U g k` with denominator `4 - 1 = 3`,
   base column identity `fazioExtrapTableau U g 0 = U g`, recursive update
   `U_{g+1,k+1} = U_{g+1,k} + (U_{g+1,k} - U_{g,k}) / (4 - 1)`, stagnation stopping equivalence,
   and fixed-column convergence preservation.
3. **Fourth-order Runge–Kutta denominator analysis**:
   exact residual `uStar - (1 / 4) * c * h₀ ^ 4` when the constant denominator `4 - 1 = 3` is
   applied to a fourth-order dyadic error sequence `(h₀ / 2 ^ m) ^ 4`, non-elimination sharpness for
   `c ≠ 0` and `0 < h₀`, exact elimination at `(1, 1)` under the true fourth-order Runge–Kutta
   schedule `PaperLib.NumericalAnalysis.rk4ScheduleDenom` (`2 ^ 4 - 1 = 15`), and exact geometric
   contraction rates `(2 / 3) ^ k * (1 / 2) ^ g` (and `(1 / 3) ^ g` along the diagonal) on
   first-order `O(2 ^ (-g))` modes.
4. **Exact verification of the missing initial condition tables (`P = 3 / 2`, `η*_∞ = 5`)**:
   exact rational evaluation of the Richardson extrapolation tableau seeded by the eight grid
   values `fazioTable1` (`g = 0, …, 7`), verification of column 1, the main diagonal, and row
   `g = 7`, proof that every entry on row `g = 7` lies strictly within `10⁻⁵` of `0.469055`
   (`fazioTable2_row7_five_decimal_bound`), and proof that the finest entries `k ∈ {6, 7}`
   (`U_{7, 6}` and `U_{7, 7}`) achieve six-decimal-place agreement within `10⁻⁶` of `0.469055` and
   of each other (`fazioTable2_row7_six_decimal_agreement`).

## Source correspondence

- `ExBlasius2020.tex`:
  - Table 1 (lines 183–190): `fazioGridStep`, `fazioGridStep_zero` through `fazioGridStep_seven`,
    `fazioTable1`.
  - Equation (9) (line 200): `fazioExtrapTableau`, `fazioExtrapTableau_zero_right`,
    `fazioExtrapTableau_succ_succ`, `fazio_rk4_wrong_denom_residual`, `fazio_rk4_wrong_denom_ne`,
    `rk4_first_step_exact_elim`.
  - Line 203: `tendsto_fazioExtrapTableau`.
  - Table 2 (lines 218–225): `fazioTable2_col1`, `fazioTable2_diag`, `fazioTable2_row7`,
    `fazioTable2_row7_five_decimal_bound`, `fazioTable2_row7_six_decimal_agreement`.
  - Lines 232–233: `fazioExtrapTableau_stagnation_iff`, `fazioExtrapTableau_col1_stagnation_iff`,
    `fazioTable2_row7_six_decimal_agreement`.
-/

@[expose] public section

namespace Papers.arxiv_2003_06264

/-! ## 1. Dyadic Mesh Refinement Sequence -/

/-- Dyadic grid step sequence `Δη_g = 0.001 / 2 ^ g` used in Fazio's mesh refinement study. -/
noncomputable def fazioGridStep (g : ℕ) : ℝ := (1 / 1000 : ℝ) / (2 : ℝ) ^ g

/-- Definitional expansion of `fazioGridStep`. -/
theorem fazioGridStep_def : fazioGridStep = fun g ↦ (1 / 1000 : ℝ) / (2 : ℝ) ^ g := rfl

/-- Pointwise evaluation of `fazioGridStep`. -/
@[simp, grind =]
theorem fazioGridStep_apply (g : ℕ) : fazioGridStep g = (1 / 1000 : ℝ) / (2 : ℝ) ^ g := rfl

/-- Every dyadic mesh step `fazioGridStep g` is strictly positive. -/
theorem fazioGridStep_pos (g : ℕ) : 0 < fazioGridStep g := by
  rw [fazioGridStep_apply]; positivity

/-- Halving recurrence `Δη_{g + 1} = Δη_g / 2` for `fazioGridStep`. -/
theorem fazioGridStep_succ (g : ℕ) : fazioGridStep (g + 1) = fazioGridStep g / 2 := by
  rw [fazioGridStep_apply, fazioGridStep_apply, pow_succ, div_div]; ring

/-- The dyadic grid step sequence converges to `0` as the refinement index `g → ∞`. -/
theorem tendsto_fazioGridStep : Filter.Tendsto fazioGridStep Filter.atTop (nhds 0) := by
  have hgeom : Filter.Tendsto (fun g : ℕ ↦ ((1 / 2 : ℝ)) ^ g) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine (by simpa [mul_zero] using hgeom.const_mul (1 / 1000 : ℝ) :
    Filter.Tendsto (fun g : ℕ ↦ (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ g) Filter.atTop (nhds 0)).congr
      fun g ↦ ?_
  rw [fazioGridStep_apply, div_eq_mul_inv, one_div, inv_pow]; ring

/-- Grid step `Δη_0 = 0.001`. -/
theorem fazioGridStep_zero : fazioGridStep 0 = 0.001 := by rw [fazioGridStep_apply]; norm_num

/-- Grid step `Δη_1 = 0.0005`. -/
theorem fazioGridStep_one : fazioGridStep 1 = 0.0005 := by rw [fazioGridStep_apply]; norm_num

/-- Grid step `Δη_2 = 0.00025`. -/
theorem fazioGridStep_two : fazioGridStep 2 = 0.00025 := by rw [fazioGridStep_apply]; norm_num

/-- Grid step `Δη_3 = 0.000125`. -/
theorem fazioGridStep_three : fazioGridStep 3 = 0.000125 := by rw [fazioGridStep_apply]; norm_num

/-- Grid step `Δη_4 = 0.0000625`. -/
theorem fazioGridStep_four : fazioGridStep 4 = 0.0000625 := by rw [fazioGridStep_apply]; norm_num

/-- Grid step `Δη_5 = 0.00003125`. -/
theorem fazioGridStep_five : fazioGridStep 5 = 0.00003125 := by rw [fazioGridStep_apply]; norm_num

/-- Grid step `Δη_6 = 0.000015625`. -/
theorem fazioGridStep_six : fazioGridStep 6 = 0.000015625 := by rw [fazioGridStep_apply]; norm_num

/-- Grid step `Δη_7 = 0.0000078125`. -/
theorem fazioGridStep_seven : fazioGridStep 7 = 0.0000078125 := by
  rw [fazioGridStep_apply]; norm_num

/-- Exact verification of all eight grid steps `g = 0, …, 7` in Fazio's mesh refinement table. -/
theorem fazioGridStep_table1 :
    fazioGridStep 0 = 0.001 ∧
      fazioGridStep 1 = 0.0005 ∧
      fazioGridStep 2 = 0.00025 ∧
      fazioGridStep 3 = 0.000125 ∧
      fazioGridStep 4 = 0.0000625 ∧
      fazioGridStep 5 = 0.00003125 ∧
      fazioGridStep 6 = 0.000015625 ∧
      fazioGridStep 7 = 0.0000078125 :=
  ⟨fazioGridStep_zero, fazioGridStep_one, fazioGridStep_two, fazioGridStep_three,
    fazioGridStep_four, fazioGridStep_five, fazioGridStep_six, fazioGridStep_seven⟩

/-! ## 2. Fazio's Richardson Extrapolation Tableau -/

/-- Fazio's recursive Richardson extrapolation tableau `U_{g, k}` with constant denominator
`4 - 1 = 3` seeded by a grid sequence `U : ℕ → ℝ`. -/
noncomputable def fazioExtrapTableau (U : ℕ → ℝ) (g k : ℕ) : ℝ :=
  NumericalAnalysis.constDenomTableau (4 - 1 : ℝ) U g k

/-- Definitional expansion of `fazioExtrapTableau`. -/
theorem fazioExtrapTableau_def (U : ℕ → ℝ) :
    fazioExtrapTableau U = NumericalAnalysis.constDenomTableau (4 - 1 : ℝ) U := rfl

/-- Pointwise evaluation of `fazioExtrapTableau`. -/
theorem fazioExtrapTableau_apply (U : ℕ → ℝ) (g k : ℕ) :
    fazioExtrapTableau U g k = NumericalAnalysis.constDenomTableau (4 - 1 : ℝ) U g k := rfl

/-- At extrapolation level `k = 0`, `fazioExtrapTableau U g 0` equals the unextrapolated grid value
`U g`. -/
@[simp, grind =]
theorem fazioExtrapTableau_zero_right (U : ℕ → ℝ) (g : ℕ) : fazioExtrapTableau U g 0 = U g := rfl

/-- Above the lower triangle (`g = 0`, `k + 1`), `fazioExtrapTableau U 0 (k + 1) = 0`. -/
@[simp, grind =]
theorem fazioExtrapTableau_zero_left_succ (U : ℕ → ℝ) (k : ℕ) :
    fazioExtrapTableau U 0 (k + 1) = 0 := rfl

/-- Exact Richardson extrapolation recurrence
`U_{g + 1, k + 1} = U_{g + 1, k} + (U_{g + 1, k} - U_{g, k}) / (4 - 1)`. -/
theorem fazioExtrapTableau_succ_succ (U : ℕ → ℝ) (g k : ℕ) :
    fazioExtrapTableau U (g + 1) (k + 1) =
      fazioExtrapTableau U (g + 1) k +
        (fazioExtrapTableau U (g + 1) k - fazioExtrapTableau U g k) / (4 - 1) := by
  rw [fazioExtrapTableau_apply, NumericalAnalysis.constDenomTableau_succ_succ,
    NumericalAnalysis.richardsonExtrapStep_real]
  rfl

/-- Extrapolation stagnation criterion: `U_{g + 1, k + 1} = U_{g + 1, k}` holds if and only if
`U_{g + 1, k} = U_{g, k}`. -/
theorem fazioExtrapTableau_stagnation_iff (U : ℕ → ℝ) (g k : ℕ) :
    fazioExtrapTableau U (g + 1) (k + 1) = fazioExtrapTableau U (g + 1) k ↔
      fazioExtrapTableau U (g + 1) k = fazioExtrapTableau U g k := by
  rw [fazioExtrapTableau_apply, fazioExtrapTableau_apply, fazioExtrapTableau_apply,
    NumericalAnalysis.constDenomTableau_def]
  exact NumericalAnalysis.richardsonTableau_succ_succ_eq_iff U g (by norm_num : (4 - 1 : ℝ) ≠ 0)

/-- Base-column mesh-refinement stagnation criterion: `U_{g + 1, 1} = U_{g + 1}` holds if and only
if `U_{g + 1} = U g`. -/
theorem fazioExtrapTableau_col1_stagnation_iff (U : ℕ → ℝ) (g : ℕ) :
    fazioExtrapTableau U (g + 1) 1 = U (g + 1) ↔ U (g + 1) = U g :=
  fazioExtrapTableau_stagnation_iff U g 0

/-- Fixed-column asymptotic exactness: if `U g → uStar` as `g → ∞`, then every column
`g ↦ fazioExtrapTableau U g k` converges to `uStar` as `g → ∞`. -/
theorem tendsto_fazioExtrapTableau {U : ℕ → ℝ} {uStar : ℝ}
    (hU : Filter.Tendsto U Filter.atTop (nhds uStar)) (k : ℕ) :
    Filter.Tendsto (fun g ↦ fazioExtrapTableau U g k) Filter.atTop (nhds uStar) := by
  simpa only [fazioExtrapTableau_apply, NumericalAnalysis.constDenomTableau_def] using
    NumericalAnalysis.tendsto_richardsonTableau_atTop (fun _ : ℕ ↦ (4 - 1 : ℝ)) hU k

/-! ## 3. Fourth-Order Runge–Kutta Denominator Analysis and Geometric Contraction -/

/-- Applying `fazioExtrapTableau` (constant denominator `4 - 1 = 3`) to a pure fourth-order dyadic
error sequence `uStar + c * (h₀ / 2 ^ m) ^ 4` leaves a nonzero residual `-(1 / 4) * c * h₀ ^ 4` at
entry `(1, 1)`. -/
theorem fazio_rk4_wrong_denom_residual (uStar c h₀ : ℝ) :
    fazioExtrapTableau (fun m ↦ uStar + c * (h₀ / (2 : ℝ) ^ m) ^ 4) 1 1 =
      uStar - (1 / 4 : ℝ) * c * h₀ ^ 4 := by
  rw [fazioExtrapTableau_succ_succ, fazioExtrapTableau_zero_right, fazioExtrapTableau_zero_right]
  norm_num
  ring

/-- Sharpness of the fourth-order step-halving denominator discrepancy: for `c ≠ 0` and `0 < h₀`,
`fazioExtrapTableau` fails to eliminate the `h₀ ^ 4` mode at `(1, 1)`. -/
theorem fazio_rk4_wrong_denom_ne (uStar : ℝ) {c h₀ : ℝ} (hc : c ≠ 0) (hh₀ : 0 < h₀) :
    fazioExtrapTableau (fun m ↦ uStar + c * (h₀ / (2 : ℝ) ^ m) ^ 4) 1 1 ≠ uStar := by
  rw [fazio_rk4_wrong_denom_residual]
  intro heq
  have hzero : (1 / 4 : ℝ) * c * h₀ ^ 4 = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 4 hh₀.ne') hzero

/-- By contrast, the dyadic fourth-order Runge–Kutta schedule
`PaperLib.NumericalAnalysis.rk4ScheduleDenom` (whose first denominator is
`rk4ScheduleDenom 0 = 2 ^ 4 - 1 = 15`) eliminates `c * (h₀ / 2 ^ m) ^ 4` at `(1, 1)`
identically. -/
theorem rk4_first_step_exact_elim (uStar c h₀ : ℝ) :
    NumericalAnalysis.richardsonTableau NumericalAnalysis.rk4ScheduleDenom
        (fun m ↦ uStar + c * (h₀ / (2 : ℝ) ^ m) ^ 4) 1 1 = uStar := by
  simp only [NumericalAnalysis.richardsonTableau_succ_succ,
    NumericalAnalysis.richardsonTableau_zero_right, NumericalAnalysis.rk4ScheduleDenom_zero,
    NumericalAnalysis.richardsonExtrapStep_real]
  ring

/-- On a first-order dyadic mode `uStar + c * (1 / 2) ^ m`, `fazioExtrapTableau` contracts the
error at every lower-triangular entry `k ≤ g` by `(2 / 3) ^ k * (1 / 2) ^ g`. -/
theorem fazio_first_order_mode_contraction (uStar c : ℝ) {g k : ℕ} (hk : k ≤ g) :
    fazioExtrapTableau (fun m ↦ uStar + c * (1 / 2 : ℝ) ^ m) g k =
      uStar + c * (2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) ^ g := by
  rw [fazioExtrapTableau_apply, show (4 - 1 : ℝ) = (3 : ℝ) by norm_num]
  exact NumericalAnalysis.constDenomTableau_three_half_pow uStar c hk

/-- Along the main diagonal `g = k`, `fazioExtrapTableau` accelerates a first-order dyadic mode
`uStar + c * (1 / 2) ^ m` at exact geometric rate `(1 / 3) ^ g`. -/
theorem fazio_first_order_mode_diag (uStar c : ℝ) (g : ℕ) :
    fazioExtrapTableau (fun m ↦ uStar + c * (1 / 2 : ℝ) ^ m) g g =
      uStar + c * (1 / 3 : ℝ) ^ g := by
  rw [fazioExtrapTableau_apply, show (4 - 1 : ℝ) = (3 : ℝ) by norm_num]
  exact NumericalAnalysis.constDenomTableau_three_half_pow_diag uStar c g

/-! ## 4. Exact Verification of Tables 1 and 2 (`P = 3 / 2`, `η*_∞ = 5`) -/

/-- The eight grid approximations `U_{g, 0} ≈ f''(0)` (`g = 0, …, 7`) reported in Table 1 of
`arXiv:2003.06264v1` for `P = 3 / 2` and `η*_∞ = 5` (extended by `0` for `g ≥ 8`). -/
noncomputable def fazioTable1 : ℕ → ℝ
  | 0 => 0.47001559210
  | 1 => 0.46953524356
  | 2 => 0.46929513793
  | 3 => 0.46917509666
  | 4 => 0.46911507775
  | 5 => 0.46908506833
  | 6 => 0.46907006359
  | 7 => 0.46906256120
  | _ + 8 => 0

@[simp, grind =] theorem fazioTable1_zero : fazioTable1 0 = 0.47001559210 := rfl
@[simp, grind =] theorem fazioTable1_one : fazioTable1 1 = 0.46953524356 := rfl
@[simp, grind =] theorem fazioTable1_two : fazioTable1 2 = 0.46929513793 := rfl
@[simp, grind =] theorem fazioTable1_three : fazioTable1 3 = 0.46917509666 := rfl
@[simp, grind =] theorem fazioTable1_four : fazioTable1 4 = 0.46911507775 := rfl
@[simp, grind =] theorem fazioTable1_five : fazioTable1 5 = 0.46908506833 := rfl
@[simp, grind =] theorem fazioTable1_six : fazioTable1 6 = 0.46907006359 := rfl
@[simp, grind =] theorem fazioTable1_seven : fazioTable1 7 = 0.46906256120 := rfl
@[simp, grind =] theorem fazioTable1_add_eight (m : ℕ) : fazioTable1 (m + 8) = 0 := rfl

/-! ### Exact Rational Values of Column 1 (`k = 1`, `g = 1, …, 7`) -/

/-- Exact value `U_{1, 1} = 23468756369 / 50000000000 = 0.46937512738`. -/
theorem fazioTable2_col1_one :
    fazioExtrapTableau fazioTable1 1 1 = 23468756369 / 50000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioExtrapTableau_zero_right, fazioExtrapTableau_zero_right,
    fazioTable1_one, fazioTable1_zero]
  norm_num

/-- Exact value `U_{2, 1} = 366574299 / 781250000 = 0.46921510272`. -/
theorem fazioTable2_col1_two :
    fazioExtrapTableau fazioTable1 2 1 = 366574299 / 781250000 := by
  rw [fazioExtrapTableau_succ_succ, fazioExtrapTableau_zero_right, fazioExtrapTableau_zero_right,
    fazioTable1_two, fazioTable1_one]
  norm_num

/-- Exact value `U_{3, 1} = 140740524871 / 300000000000` (`≈ 0.46913508290`). -/
theorem fazioTable2_col1_three :
    fazioExtrapTableau fazioTable1 3 1 = 140740524871 / 300000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioExtrapTableau_zero_right, fazioExtrapTableau_zero_right,
    fazioTable1_three, fazioTable1_two]
  norm_num

/-- Exact value `U_{4, 1} = 70364260717 / 150000000000` (`≈ 0.46909507145`). -/
theorem fazioTable2_col1_four :
    fazioExtrapTableau fazioTable1 4 1 = 70364260717 / 150000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioExtrapTableau_zero_right, fazioExtrapTableau_zero_right,
    fazioTable1_four, fazioTable1_three]
  norm_num

/-- Exact value `U_{5, 1} = 46907506519 / 100000000000 = 0.46907506519`. -/
theorem fazioTable2_col1_five :
    fazioExtrapTableau fazioTable1 5 1 = 46907506519 / 100000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioExtrapTableau_zero_right, fazioExtrapTableau_zero_right,
    fazioTable1_five, fazioTable1_four]
  norm_num

/-- Exact value `U_{6, 1} = 46906506201 / 100000000000 = 0.46906506201`. -/
theorem fazioTable2_col1_six :
    fazioExtrapTableau fazioTable1 6 1 = 46906506201 / 100000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioExtrapTableau_zero_right, fazioExtrapTableau_zero_right,
    fazioTable1_six, fazioTable1_five]
  norm_num

/-- Exact value `U_{7, 1} = 140718018121 / 300000000000` (`≈ 0.46906006040`). -/
theorem fazioTable2_col1_seven :
    fazioExtrapTableau fazioTable1 7 1 = 140718018121 / 300000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioExtrapTableau_zero_right, fazioExtrapTableau_zero_right,
    fazioTable1_seven, fazioTable1_six]
  norm_num

/-- Combined verification of all seven entries in column `k = 1` (`g = 1, …, 7`) of Table 2. -/
theorem fazioTable2_col1 :
    fazioExtrapTableau fazioTable1 1 1 = 23468756369 / 50000000000 ∧
      fazioExtrapTableau fazioTable1 2 1 = 366574299 / 781250000 ∧
      fazioExtrapTableau fazioTable1 3 1 = 140740524871 / 300000000000 ∧
      fazioExtrapTableau fazioTable1 4 1 = 70364260717 / 150000000000 ∧
      fazioExtrapTableau fazioTable1 5 1 = 46907506519 / 100000000000 ∧
      fazioExtrapTableau fazioTable1 6 1 = 46906506201 / 100000000000 ∧
      fazioExtrapTableau fazioTable1 7 1 = 140718018121 / 300000000000 :=
  ⟨fazioTable2_col1_one, fazioTable2_col1_two, fazioTable2_col1_three, fazioTable2_col1_four,
    fazioTable2_col1_five, fazioTable2_col1_six, fazioTable2_col1_seven⟩

/-! ### Exact Rational Values of Interior Columns, Main Diagonal, and Row `g = 7` -/

private lemma fazioTable2_2_2 :
    fazioExtrapTableau fazioTable1 2 2 = 2814970567 / 6000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_col1_two, fazioTable2_col1_one]; norm_num

private lemma fazioTable2_3_2 :
    fazioExtrapTableau fazioTable1 3 2 = 105549392167 / 225000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_col1_three, fazioTable2_col1_two]; norm_num

private lemma fazioTable2_4_2 :
    fazioExtrapTableau fazioTable1 4 2 = 84434712173 / 180000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_col1_four, fazioTable2_col1_three]; norm_num

private lemma fazioTable2_5_2 :
    fazioExtrapTableau fazioTable1 5 2 = 211080778397 / 450000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_col1_five, fazioTable2_col1_four]; norm_num

private lemma fazioTable2_6_2 :
    fazioExtrapTableau fazioTable1 6 2 = 28143703657 / 60000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_col1_six, fazioTable2_col1_five]; norm_num

private lemma fazioTable2_3_3 :
    fazioExtrapTableau fazioTable1 3 3 = 633272344811 / 1350000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_3_2, fazioTable2_2_2]; norm_num

private lemma fazioTable2_4_3 :
    fazioExtrapTableau fazioTable1 4 3 = 52770694783 / 112500000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_4_2, fazioTable2_3_2]; norm_num

private lemma fazioTable2_5_3 :
    fazioExtrapTableau fazioTable1 5 3 = 422157555437 / 900000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_5_2, fazioTable2_4_2]; norm_num

private lemma fazioTable2_6_3 :
    fazioExtrapTableau fazioTable1 6 3 = 633230331313 / 1350000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_6_2, fazioTable2_5_2]; norm_num

private lemma fazioTable2_4_4 :
    fazioExtrapTableau fazioTable1 4 4 = 1899721004773 / 4050000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_4_3, fazioTable2_3_3]; norm_num

private lemma fazioTable2_5_4 :
    fazioExtrapTableau fazioTable1 5 4 = 105538721957 / 225000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_5_3, fazioTable2_4_3]; norm_num

private lemma fazioTable2_6_4 :
    fazioExtrapTableau fazioTable1 6 4 = 3799369984193 / 8100000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_6_3, fazioTable2_5_3]; norm_num

private lemma fazioTable2_5_5 :
    fazioExtrapTableau fazioTable1 5 5 = 5699066976131 / 12150000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_5_4, fazioTable2_4_4]; norm_num

private lemma fazioTable2_6_5 :
    fazioExtrapTableau fazioTable1 6 5 = 142476074329 / 303750000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_6_4, fazioTable2_5_4]; norm_num

private lemma fazioTable2_6_6 :
    fazioExtrapTableau fazioTable1 6 6 = 17097104916509 / 36450000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_6_5, fazioTable2_5_5]; norm_num

private lemma fazioTable2_7_2 :
    fazioExtrapTableau fazioTable1 7 2 = 422152553881 / 900000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_col1_seven, fazioTable2_col1_six]; norm_num

private lemma fazioTable2_7_3 :
    fazioExtrapTableau fazioTable1 7 3 = 1266454660669 / 2700000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_7_2, fazioTable2_6_2]; norm_num

private lemma fazioTable2_7_4 :
    fazioExtrapTableau fazioTable1 7 4 = 75987159601 / 162000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_7_3, fazioTable2_6_3]; norm_num

private lemma fazioTable2_7_5 :
    fazioExtrapTableau fazioTable1 7 5 = 1266451326223 / 2700000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_7_4, fazioTable2_6_4]; norm_num

private lemma fazioTable2_7_6 :
    fazioExtrapTableau fazioTable1 7 6 = 8548540449427 / 18225000000000 := by
  rw [fazioExtrapTableau_succ_succ, fazioTable2_7_5, fazioTable2_6_5]; norm_num

/-- Exact rational values of all eight main-diagonal entries `(g, g)` (`g = 0, …, 7`) of Table 2. -/
theorem fazioTable2_diag :
    fazioExtrapTableau fazioTable1 0 0 = 4700155921 / 10000000000 ∧
      fazioExtrapTableau fazioTable1 1 1 = 23468756369 / 50000000000 ∧
      fazioExtrapTableau fazioTable1 2 2 = 2814970567 / 6000000000 ∧
      fazioExtrapTableau fazioTable1 3 3 = 633272344811 / 1350000000000 ∧
      fazioExtrapTableau fazioTable1 4 4 = 1899721004773 / 4050000000000 ∧
      fazioExtrapTableau fazioTable1 5 5 = 5699066976131 / 12150000000000 ∧
      fazioExtrapTableau fazioTable1 6 6 = 17097104916509 / 36450000000000 ∧
      fazioExtrapTableau fazioTable1 7 7 = 17097072892969 / 36450000000000 := by
  refine ⟨?_, fazioTable2_col1_one, fazioTable2_2_2, fazioTable2_3_3, fazioTable2_4_4,
    fazioTable2_5_5, fazioTable2_6_6, ?_⟩
  · rw [fazioExtrapTableau_zero_right, fazioTable1_zero]; norm_num
  · rw [fazioExtrapTableau_succ_succ, fazioTable2_7_6, fazioTable2_6_6]; norm_num

/-- Exact rational values of all eight entries `U_{7, k}` (`k = 0, …, 7`) on row `g = 7` of
Table 2. -/
theorem fazioTable2_row7 :
    fazioExtrapTableau fazioTable1 7 0 = 1172656403 / 2500000000 ∧
      fazioExtrapTableau fazioTable1 7 1 = 140718018121 / 300000000000 ∧
      fazioExtrapTableau fazioTable1 7 2 = 422152553881 / 900000000000 ∧
      fazioExtrapTableau fazioTable1 7 3 = 1266454660669 / 2700000000000 ∧
      fazioExtrapTableau fazioTable1 7 4 = 75987159601 / 162000000000 ∧
      fazioExtrapTableau fazioTable1 7 5 = 1266451326223 / 2700000000000 ∧
      fazioExtrapTableau fazioTable1 7 6 = 8548540449427 / 18225000000000 ∧
      fazioExtrapTableau fazioTable1 7 7 = 17097072892969 / 36450000000000 := by
  refine ⟨?_, fazioTable2_col1_seven, fazioTable2_7_2, fazioTable2_7_3, fazioTable2_7_4,
    fazioTable2_7_5, fazioTable2_7_6, fazioTable2_diag.2.2.2.2.2.2.2⟩
  rw [fazioExtrapTableau_zero_right, fazioTable1_seven]; norm_num

/-- Five-decimal-place bound across row `g = 7` of Table 2: every entry `U_{7, k}` (`0 ≤ k ≤ 7`)
of Fazio's extrapolation tableau lies strictly within `10⁻⁵` of `0.469055`. -/
theorem fazioTable2_row7_five_decimal_bound :
    ∀ k ≤ 7, |fazioExtrapTableau fazioTable1 7 k - 0.469055| < (10 : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨h70, h71, h72, h73, h74, h75, h76, h77⟩ := fazioTable2_row7
  intro k hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · rw [h70]; norm_num
  · rw [h71]; norm_num
  · rw [h72]; norm_num
  · rw [h73]; norm_num
  · rw [h74]; norm_num
  · rw [h75]; norm_num
  · rw [h76]; norm_num
  · rw [h77]; norm_num
  · omega

/-- Six-decimal-place agreement on the finest entries `k ∈ {6, 7}` of row `g = 7` of Table 2:
both `U_{7, 6}` and `U_{7, 7}` lie in `[0.469055, 0.469056)` (within `10⁻⁶` of `0.469055`), and
their consecutive difference satisfies `|U_{7, 7} - U_{7, 6}| < 10⁻⁶`. -/
theorem fazioTable2_row7_six_decimal_agreement :
    (∀ k, 6 ≤ k → k ≤ 7 →
      0.469055 ≤ fazioExtrapTableau fazioTable1 7 k ∧
        fazioExtrapTableau fazioTable1 7 k < 0.469056 ∧
        |fazioExtrapTableau fazioTable1 7 k - 0.469055| < (10 : ℝ) ^ (-6 : ℤ)) ∧
    |fazioExtrapTableau fazioTable1 7 7 - fazioExtrapTableau fazioTable1 7 6| <
      (10 : ℝ) ^ (-6 : ℤ) := by
  obtain ⟨_, _, _, _, _, _, h76, h77⟩ := fazioTable2_row7
  refine ⟨fun k hk6 hk7 ↦ ?_, ?_⟩
  · have hk : k = 6 ∨ k = 7 := by omega
    rcases hk with rfl | rfl
    · rw [h76]; norm_num
    · rw [h77]; norm_num
  · rw [h77, h76]; norm_num

end Papers.arxiv_2003_06264
