module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A new iterative
   method for solving a class of two-by-two block complex linear systems", arXiv:2011.06818v2,
   https://arxiv.org/abs/2011.06818. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic
public import Papers.arxiv_2011_06818.ASSS
public import Papers.arxiv_2011_06818.RealReformulation

/-!
# Uniform `Q_1` Bilinear Finite Element Spectrum, Optimal Parameter, and Asymptotic Limits

Formalization of the uniform `Q_1` bilinear finite element discretization model, exact 2D mass
matrix spectrum, optimal ASSS parameter `α*`, mesh-refinement limits as `m → ∞`, and a combined
4-DOF two-by-two block witness from Davod Khojasteh Salkuyeh, *"A new iterative method for solving
a class of two-by-two block complex linear systems"* (`arXiv:2011.06818v2`), proved under standard
Lean axioms:

1. **Target state and uniform `Q_1` mass matrix diagonal**:
   - The continuous target state `quadrantTargetState` supported on `(0, 1 / 2)^2 ⊂ (0, 1)^2` and
     its nonnegativity `quadrantTargetState_nonneg`.
   - Exact diagonal scalar `q1MassDiagScalar h = 4 * h ^ 2 / 9 = (2 * h / 3) ^ 2` of the uniform
     Dirichlet `Q_1` mass matrix `Matrix.q1Mass2D m h`, diagonal factorization `diagPart_q1Mass2D`,
     invertibility `isUnit_diagPart_q1Mass2D`, preconditioned mass identity
     `inv_diagPart_mul_q1Mass2D`, and dyadic mesh values `q1MassDiagScalar_dyadic_vals`.
2. **Exact finite-grid spectrum, optimal `α*`, and `m → ∞` Wathen limits**:
   - Exact 1D and 2D extremal eigenvalue bounds and formulas for every `1 ≤ m` and `0 ≤ h`:
     `massTridiagEigenvalue_min_le`, `massTridiagEigenvalue_le_max`, `minEigenvalue_q1Mass2D`,
     `maxEigenvalue_q1Mass2D`, and open Wathen enclosure `q1PrecondMass_eigenvalue_mem_Ioo` in
     `(1 / 4, 9 / 4)`.
   - Exact closed form `asssOptAlpha_q1Mass2D_eq` (`q1MassDiagScalar h * (1 - (1 / 4) *
     cos(π / (m + 1)) ^ 2)`), strict finite-grid bound
     `three_fourths_q1MassDiagScalar_lt_asssOptAlpha_q1Mass2D`, sharp mesh-refinement limits
     `tendsto_q1PrecondMass_extremal_and_optAlpha` to `1 / 4`, `9 / 4`, and `3 / 4` as `m → ∞`,
     and combined 4-DOF witness `q1_twoByTwo_asss_witness`.

## Main declarations

- `Papers.arxiv_2011_06818.quadrantTargetState`, `quadrantTargetState_def`,
  `quadrantTargetState_nonneg`.
- `q1MassDiagScalar`, `q1MassDiagScalar_def`, `q1MassDiagScalar_eq_sq`, `q1MassDiagScalar_pos`,
  `diagPart_q1Mass2D`, `isUnit_diagPart_q1Mass2D`, `inv_diagPart_mul_q1Mass2D`,
  `q1MassDiagScalar_dyadic_vals`.
- `massTridiagEigenvalue_min_le`, `massTridiagEigenvalue_le_max`, `minEigenvalue_q1Mass2D`,
  `maxEigenvalue_q1Mass2D`, `q1PrecondMass_eigenvalue_mem_Ioo`, `asssOptAlpha_q1Mass2D_eq`,
  `three_fourths_q1MassDiagScalar_lt_asssOptAlpha_q1Mass2D`,
  `tendsto_q1PrecondMass_extremal_and_optAlpha`, `q1_twoByTwo_asss_witness`.

## Source correspondence

- `ASSS-Rev.tex` (`arXiv:2011.06818v2`):
  - Section 5, Eq. (20) (`ASSS-Rev.tex:656-663`): `quadrantTargetState`.
  - Lines `664-670`, Table 1 (`ASSS-Rev.tex:680-684`): `q1MassDiagScalar`, `diagPart_q1Mass2D`,
    `inv_diagPart_mul_q1Mass2D`, `minEigenvalue_q1Mass2D`, `maxEigenvalue_q1Mass2D`,
    `q1PrecondMass_eigenvalue_mem_Ioo`, `asssOptAlpha_q1Mass2D_eq`,
    `three_fourths_q1MassDiagScalar_lt_asssOptAlpha_q1Mass2D`,
    `tendsto_q1PrecondMass_extremal_and_optAlpha`, `q1MassDiagScalar_dyadic_vals`.
  - Sections 1, 2, and 5 combined 4-DOF witness: `q1_twoByTwo_asss_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2011_06818

noncomputable section UniformQ1

open Filter Matrix Topology
open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator ENNReal NNReal

/-! ### Target State and Uniform `Q_1` Mass Matrix Diagonal -/

section QuadrantSetup

/-- Piecewise polynomial target state `y_d(x, y)` supported on `(0, 1 / 2)^2 ⊂ (0, 1)^2` for the
bilinear finite element distributed optimal control model. -/
def quadrantTargetState (x y : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 / 2 ∧ 0 < y ∧ y < 1 / 2 then (2 * x - 1) ^ 2 * (2 * y - 1) ^ 2 else 0

/-- Definitional expansion of `quadrantTargetState`. -/
theorem quadrantTargetState_def (x y : ℝ) :
    quadrantTargetState x y =
      if 0 < x ∧ x < 1 / 2 ∧ 0 < y ∧ y < 1 / 2 then (2 * x - 1) ^ 2 * (2 * y - 1) ^ 2 else 0 :=
  rfl

/-- `quadrantTargetState x y` is everywhere nonnegative. -/
theorem quadrantTargetState_nonneg (x y : ℝ) : 0 ≤ quadrantTargetState x y := by
  rw [quadrantTargetState_def]
  split_ifs <;> positivity

/-- Common diagonal entry `ϑ = 4 h² / 9` of the uniform 2D `Q_1` bilinear mass matrix. -/
def q1MassDiagScalar (h : ℝ) : ℝ :=
  4 * h ^ 2 / 9

/-- Definitional expansion of `q1MassDiagScalar`. -/
theorem q1MassDiagScalar_def (h : ℝ) : q1MassDiagScalar h = 4 * h ^ 2 / 9 := rfl

/-- Square identity `4 h² / 9 = (2 h / 3)²`. -/
theorem q1MassDiagScalar_eq_sq (h : ℝ) : q1MassDiagScalar h = (2 * h / 3) ^ 2 := by
  rw [q1MassDiagScalar_def]; ring

/-- For nonzero mesh width `h ≠ 0`, `q1MassDiagScalar h` is strictly positive. -/
theorem q1MassDiagScalar_pos {h : ℝ} (hh : h ≠ 0) : 0 < q1MassDiagScalar h := by
  rw [q1MassDiagScalar_eq_sq]
  exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hh) (by norm_num))

/-- The diagonal part of `Matrix.q1Mass2D m h` is `q1MassDiagScalar h • 1`. -/
theorem diagPart_q1Mass2D (m : ℕ) (h : ℝ) :
    (Matrix.q1Mass2D m h).diagPart =
      q1MassDiagScalar h • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.q1Mass2D_apply, Matrix.p1Mass1D_apply,
      Matrix.massTridiag_apply, q1MassDiagScalar_def]
    ring
  · simp [hij]

/-- For nonzero `h`, the diagonal part of `Matrix.q1Mass2D m h` is invertible. -/
theorem isUnit_diagPart_q1Mass2D (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (Matrix.q1Mass2D m h).diagPart := by
  rw [diagPart_q1Mass2D]
  have hne : q1MassDiagScalar h ≠ 0 := (q1MassDiagScalar_pos hh).ne'
  refine isUnit_iff_exists_inv.mpr ⟨(q1MassDiagScalar h)⁻¹ • 1, ?_⟩
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, Matrix.one_mul]

/-- The diagonally preconditioned `Q_1` mass matrix satisfies `D⁻¹ M = ϑ⁻¹ • M`. -/
theorem inv_diagPart_mul_q1Mass2D (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h =
      (q1MassDiagScalar h)⁻¹ • Matrix.q1Mass2D m h := by
  have hne : q1MassDiagScalar h ≠ 0 := (q1MassDiagScalar_pos hh).ne'
  have hinv : (Matrix.q1Mass2D m h).diagPart⁻¹ =
      (q1MassDiagScalar h)⁻¹ • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagPart_q1Mass2D, smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, Matrix.one_mul]
  rw [hinv, Matrix.smul_mul, Matrix.one_mul]

end QuadrantSetup

/-! ### Exact Extremal Eigenvalues, Spectral Bounds, Optimal `α*`, and `m → ∞` Limits -/

section Q1Spectrum

private lemma cos_pi_div_succ_nonneg {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Real.cos (Real.pi / ((m : ℝ) + 1)) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hle : Real.pi / ((m : ℝ) + 1) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos hm2
  have hmem1 : Real.pi / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, hle.trans (half_le_self Real.pi_pos.le)⟩
  have hmem2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, half_le_self Real.pi_pos.le⟩
  rw [← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hle

private lemma cos_pi_div_succ_lt_one {m : ℕ} (hm : 1 ≤ m) :
    Real.cos (Real.pi / ((m : ℝ) + 1)) < 1 := by
  have hpos : 0 < Real.pi / ((m : ℝ) + 1) := by positivity
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlt_pi : Real.pi / ((m : ℝ) + 1) < Real.pi := div_lt_self Real.pi_pos hm1
  have hcos := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpos.le, hlt_pi.le⟩ hpos
  rwa [Real.cos_zero] at hcos

private lemma cos_pi_mul_div_succ {m : ℕ} :
    Real.cos (Real.pi * (m : ℝ) / ((m : ℝ) + 1)) = -Real.cos (Real.pi / ((m : ℝ) + 1)) := by
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have harg : Real.pi * (m : ℝ) / ((m : ℝ) + 1) = Real.pi - Real.pi / ((m : ℝ) + 1) := by
    field_simp; ring
  rw [harg, Real.cos_pi_sub]

/-- Lower bound `4 - 2 cos(π / (m + 1)) ≤ massTridiagEigenvalue m k` for every `k : Fin m`. -/
theorem massTridiagEigenvalue_min_le (m : ℕ) (k : Fin m) :
    4 - 2 * Real.cos (Real.pi / ((m : ℝ) + 1)) ≤ Matrix.massTridiagEigenvalue m k := by
  rw [Matrix.massTridiagEigenvalue_apply]
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hk_le : (k.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
  have hθ_le : Real.pi * ((k.1 : ℝ) + 1) / ((m : ℝ) + 1) ≤ Real.pi * (m : ℝ) / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le Real.pi_pos.le) hpos.le
  have htop_le : Real.pi * (m : ℝ) / ((m : ℝ) + 1) ≤ Real.pi := by
    rw [div_le_iff₀ hpos]; nlinarith [Real.pi_pos]
  have hmem1 : Real.pi * ((k.1 : ℝ) + 1) / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, hθ_le.trans htop_le⟩
  have hmem2 : Real.pi * (m : ℝ) / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, htop_le⟩
  have hcos := Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hθ_le
  rw [cos_pi_mul_div_succ] at hcos
  linarith

/-- Upper bound `massTridiagEigenvalue m k ≤ 4 + 2 cos(π / (m + 1))` for every `k : Fin m`. -/
theorem massTridiagEigenvalue_le_max (m : ℕ) (k : Fin m) :
    Matrix.massTridiagEigenvalue m k ≤ 4 + 2 * Real.cos (Real.pi / ((m : ℝ) + 1)) := by
  rw [Matrix.massTridiagEigenvalue_apply]
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hk_ge : (1 : ℝ) ≤ (k.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]
  have hk_lt : (k.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
  have hlo_le : Real.pi / ((m : ℝ) + 1) ≤ Real.pi * ((k.1 : ℝ) + 1) / ((m : ℝ) + 1) := by
    simpa only [mul_one] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_ge Real.pi_pos.le) hpos.le
  have hθ_le : Real.pi * ((k.1 : ℝ) + 1) / ((m : ℝ) + 1) ≤ Real.pi := by
    rw [div_le_iff₀ hpos]; nlinarith [Real.pi_pos, hk_lt]
  have hmem1 : Real.pi / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, hlo_le.trans hθ_le⟩
  have hmem2 : Real.pi * ((k.1 : ℝ) + 1) / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, hθ_le⟩
  have hcos := Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hlo_le
  linarith

private lemma massTridiagEigenvalue_zero {m : ℕ} (hm : 1 ≤ m) :
    Matrix.massTridiagEigenvalue m ⟨0, hm⟩ = 4 + 2 * Real.cos (Real.pi / ((m : ℝ) + 1)) := by
  simp [Matrix.massTridiagEigenvalue_apply]

private lemma massTridiagEigenvalue_last {m : ℕ} (hm : 1 ≤ m) :
    Matrix.massTridiagEigenvalue m ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ =
      4 - 2 * Real.cos (Real.pi / ((m : ℝ) + 1)) := by
  have hm_eq : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  rw [Matrix.massTridiagEigenvalue_apply, Fin.val_mk, hm_eq, cos_pi_mul_div_succ]
  ring

private lemma q1Mass2DEigenvalue_bounds {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 ≤ h)
    (k : Fin m × Fin m) :
    q1MassDiagScalar h * (1 - (1 / 2) * Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 ≤
        Matrix.q1Mass2DEigenvalue m h k ∧
      Matrix.q1Mass2DEigenvalue m h k ≤
        q1MassDiagScalar h * (1 + (1 / 2) * Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 := by
  let c : ℝ := Real.cos (Real.pi / ((m : ℝ) + 1))
  have hc0 : 0 ≤ c := cos_pi_div_succ_nonneg hm
  have hc1 : c < 1 := cos_pi_div_succ_lt_one hm
  have h1_lo : (h / 6) * (4 - 2 * c) ≤ (h / 6) * Matrix.massTridiagEigenvalue m k.1 :=
    mul_le_mul_of_nonneg_left (massTridiagEigenvalue_min_le m k.1) (by linarith)
  have h2_lo : (h / 6) * (4 - 2 * c) ≤ (h / 6) * Matrix.massTridiagEigenvalue m k.2 :=
    mul_le_mul_of_nonneg_left (massTridiagEigenvalue_min_le m k.2) (by linarith)
  have h1_hi : (h / 6) * Matrix.massTridiagEigenvalue m k.1 ≤ (h / 6) * (4 + 2 * c) :=
    mul_le_mul_of_nonneg_left (massTridiagEigenvalue_le_max m k.1) (by linarith)
  have h2_hi : (h / 6) * Matrix.massTridiagEigenvalue m k.2 ≤ (h / 6) * (4 + 2 * c) :=
    mul_le_mul_of_nonneg_left (massTridiagEigenvalue_le_max m k.2) (by linarith)
  have hnn_lo : 0 ≤ (h / 6) * (4 - 2 * c) := mul_nonneg (by linarith) (by linarith)
  have hnn_1 : 0 ≤ (h / 6) * Matrix.massTridiagEigenvalue m k.1 := hnn_lo.trans h1_lo
  have hnn_2 : 0 ≤ (h / 6) * Matrix.massTridiagEigenvalue m k.2 := hnn_lo.trans h2_lo
  have hmul_lo : ((h / 6) * (4 - 2 * c)) ^ 2 ≤ Matrix.q1Mass2DEigenvalue m h k := by
    rw [sq, Matrix.q1Mass2DEigenvalue_apply]
    exact mul_le_mul h1_lo h2_lo hnn_lo hnn_1
  have hmul_hi : Matrix.q1Mass2DEigenvalue m h k ≤ ((h / 6) * (4 + 2 * c)) ^ 2 := by
    rw [sq, Matrix.q1Mass2DEigenvalue_apply]
    exact mul_le_mul h1_hi h2_hi hnn_2 (hnn_lo.trans (h1_lo.trans h1_hi))
  have hlo_eq : ((h / 6) * (4 - 2 * c)) ^ 2 = q1MassDiagScalar h * (1 - (1 / 2) * c) ^ 2 := by
    rw [q1MassDiagScalar_def]; ring
  have hhi_eq : ((h / 6) * (4 + 2 * c)) ^ 2 = q1MassDiagScalar h * (1 + (1 / 2) * c) ^ 2 := by
    rw [q1MassDiagScalar_def]; ring
  exact ⟨hlo_eq ▸ hmul_lo, hhi_eq ▸ hmul_hi⟩

private lemma dstMatrix2D_mul_q1Mass2D_col (m : ℕ) (h : ℝ) (k : Fin m × Fin m) :
    let v : Fin m × Fin m → ℝ := fun i ↦ Matrix.dstMatrix2D m i k
    v ≠ 0 ∧ Matrix.q1Mass2D m h *ᵥ v = Matrix.q1Mass2DEigenvalue m h k • v := by
  intro v
  have hv_dot : dotProduct v v = 1 := by
    have hmul := congr_fun (congr_fun (Matrix.dstMatrix2D_mul_self m) k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
    rw [dotProduct]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmul
    simp only [v]
    rw [(Matrix.isSymm_dstMatrix2D m).apply i k]
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_dot
  have hleft : Matrix.q1Mass2D m h * Matrix.dstMatrix2D m =
      Matrix.dstMatrix2D m * diagonal (Matrix.q1Mass2DEigenvalue m h) := by
    calc Matrix.q1Mass2D m h * Matrix.dstMatrix2D m
        = (Matrix.dstMatrix2D m * Matrix.dstMatrix2D m) * Matrix.q1Mass2D m h *
            Matrix.dstMatrix2D m := by rw [Matrix.dstMatrix2D_mul_self, Matrix.one_mul]
      _ = Matrix.dstMatrix2D m *
            (Matrix.dstMatrix2D m * Matrix.q1Mass2D m h * Matrix.dstMatrix2D m) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.dstMatrix2D m * diagonal (Matrix.q1Mass2DEigenvalue m h) := by
          rw [Matrix.dstMatrix2D_mul_q1Mass2D_mul_dstMatrix2D]
  refine ⟨hv_ne, funext fun i ↦ ?_⟩
  have hij := congr_fun (congr_fun hleft i) k
  rw [Matrix.mul_diagonal] at hij
  calc (Matrix.q1Mass2D m h *ᵥ v) i
      = (Matrix.q1Mass2D m h * Matrix.dstMatrix2D m) i k := by
          simp only [mulVec, dotProduct, v, Matrix.mul_apply]
    _ = Matrix.dstMatrix2D m i k * Matrix.q1Mass2DEigenvalue m h k := hij
    _ = (Matrix.q1Mass2DEigenvalue m h k • v) i := by
          simp only [v, Pi.smul_apply, smul_eq_mul]; ring

private lemma q1Mass2D_rayleigh_bounds {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 ≤ h)
    (c : Fin m × Fin m → ℝ) :
    let lo := q1MassDiagScalar h * (1 - (1 / 2) * Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2
    let hi := q1MassDiagScalar h * (1 + (1 / 2) * Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2
    lo * dotProduct c c ≤ dotProduct c (Matrix.q1Mass2D m h *ᵥ c) ∧
      dotProduct c (Matrix.q1Mass2D m h *ᵥ c) ≤ hi * dotProduct c c := by
  intro lo hi
  let S := Matrix.dstMatrix2D m
  let d := Matrix.q1Mass2DEigenvalue m h
  let y := S *ᵥ c
  have hST : Sᵀ = S := Matrix.transpose_dstMatrix2D m
  have hy_dot : dotProduct y y = dotProduct c c := by
    calc dotProduct (S *ᵥ c) (S *ᵥ c)
        = dotProduct c (S *ᵥ (S *ᵥ c)) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hST, dotProduct_comm]
      _ = dotProduct c ((S * S) *ᵥ c) := by rw [mulVec_mulVec]
      _ = dotProduct c c := by rw [Matrix.dstMatrix2D_mul_self, one_mulVec]
  have hM_eq : Matrix.q1Mass2D m h = S * diagonal d * S := by
    calc Matrix.q1Mass2D m h
        = 1 * Matrix.q1Mass2D m h * 1 := by simp
      _ = (S * S) * Matrix.q1Mass2D m h * (S * S) := by rw [Matrix.dstMatrix2D_mul_self]
      _ = S * (S * Matrix.q1Mass2D m h * S) * S := by simp only [Matrix.mul_assoc]
      _ = S * diagonal d * S := by rw [Matrix.dstMatrix2D_mul_q1Mass2D_mul_dstMatrix2D]
  have hquad : dotProduct c (Matrix.q1Mass2D m h *ᵥ c) = ∑ k : Fin m × Fin m, d k * y k ^ 2 := by
    calc dotProduct c (Matrix.q1Mass2D m h *ᵥ c)
        = dotProduct c (S *ᵥ (diagonal d *ᵥ y)) := by
          rw [hM_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = dotProduct (S *ᵥ c) (diagonal d *ᵥ y) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hST]
      _ = ∑ k : Fin m × Fin m, d k * y k ^ 2 := by
          simp only [y, dotProduct, mulVec_diagonal]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hy_dot, hquad]
  have hdot_sum : dotProduct y y = ∑ k : Fin m × Fin m, y k ^ 2 := by
    simp [dotProduct, sq]
  rw [hdot_sum, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (q1Mass2DEigenvalue_bounds hm hh k).1 (sq_nonneg _),
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (q1Mass2DEigenvalue_bounds hm hh k).2 (sq_nonneg _)⟩

/-- Exact smallest eigenvalue of `Matrix.q1Mass2D m h` for `1 ≤ m` and `0 ≤ h`:
`λ_min(M_{m,h}^{2D}) = (4 h² / 9) (1 - (1 / 2) cos(π / (m + 1)))²`. -/
theorem minEigenvalue_q1Mass2D (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 0 ≤ h) :
    (Matrix.isSymm_q1Mass2D m h).minEigenvalue =
      q1MassDiagScalar h * (1 - (1 / 2) * Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 := by
  have : Nonempty (Fin m × Fin m) := ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩
  refine le_antisymm ?_
    ((Matrix.isSymm_q1Mass2D m h).le_minEigenvalue_of_forall_dotProduct_le fun c ↦
      (q1Mass2D_rayleigh_bounds hm hh c).1)
  let km : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  obtain ⟨hv_ne, heig⟩ := dstMatrix2D_mul_q1Mass2D_col m h (km, km)
  have hmem := (Matrix.isSymm_q1Mass2D m h).eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig
  have hval : Matrix.q1Mass2DEigenvalue m h (km, km) =
      q1MassDiagScalar h * (1 - (1 / 2) * Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 := by
    rw [Matrix.q1Mass2DEigenvalue_apply, massTridiagEigenvalue_last hm, q1MassDiagScalar_def]; ring
  exact hval ▸ hmem.1

/-- Exact largest eigenvalue of `Matrix.q1Mass2D m h` for `1 ≤ m` and `0 ≤ h`:
`λ_max(M_{m,h}^{2D}) = (4 h² / 9) (1 + (1 / 2) cos(π / (m + 1)))²`. -/
theorem maxEigenvalue_q1Mass2D (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 0 ≤ h) :
    (Matrix.isSymm_q1Mass2D m h).maxEigenvalue =
      q1MassDiagScalar h * (1 + (1 / 2) * Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 := by
  have : Nonempty (Fin m × Fin m) := ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩
  refine le_antisymm
    ((Matrix.isSymm_q1Mass2D m h).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦
      (q1Mass2D_rayleigh_bounds hm hh c).2) ?_
  let k0 : Fin m := ⟨0, hm⟩
  obtain ⟨hv_ne, heig⟩ := dstMatrix2D_mul_q1Mass2D_col m h (k0, k0)
  have hmem := (Matrix.isSymm_q1Mass2D m h).eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig
  have hval : Matrix.q1Mass2DEigenvalue m h (k0, k0) =
      q1MassDiagScalar h * (1 + (1 / 2) * Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2 := by
    rw [Matrix.q1Mass2DEigenvalue_apply, massTridiagEigenvalue_zero hm, q1MassDiagScalar_def]; ring
  exact hval ▸ hmem.2

/-- For every `1 ≤ m` and `h ≠ 0`, every eigenvalue `lam` of `D⁻¹ M` lies strictly inside
the open Wathen interval `(1 / 4, 9 / 4)`. -/
theorem q1PrecondMass_eigenvalue_mem_Ioo (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ ((Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h)) :
    1 / 4 < lam ∧ lam < 9 / 4 := by
  let S := Matrix.dstMatrix2D m
  let d : Fin m × Fin m → ℝ := fun k ↦
    (1 / 16 : ℝ) * Matrix.massTridiagEigenvalue m k.1 * Matrix.massTridiagEigenvalue m k.2
  have hS_conj :
      S * ((Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h) * S = diagonal d := by
    rw [inv_diagPart_mul_q1Mass2D m hh, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.dstMatrix2D_mul_q1Mass2D_mul_dstMatrix2D]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [d, Matrix.q1Mass2DEigenvalue_apply, q1MassDiagScalar_def]
      field_simp [hh]; ring
    · simp [hij]
  have hex : ∃ k : Fin m × Fin m, lam = d k := by
    by_contra hne
    push Not at hne
    have hdiag_unit : IsUnit (diagonal fun k ↦ lam - d k) := by
      refine isUnit_iff_exists_inv.mpr ⟨diagonal fun k ↦ (lam - d k)⁻¹, ?_⟩
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (sub_ne_zero.mpr (hne i))]
      · simp [hij]
    have hconj_eq : S * (lam • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) -
        ((Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h)) * S =
        diagonal fun k ↦ lam - d k := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.dstMatrix2D_mul_self, hS_conj, smul_one_eq_diagonal, ← diagonal_sub]
    have hback : lam • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) -
        ((Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h) =
        S * (diagonal fun k ↦ lam - d k) * S := by
      rw [← hconj_eq]
      calc lam • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) -
            ((Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h)
          = (S * S) * (lam • 1 - ((Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h)) *
              (S * S) := by rw [Matrix.dstMatrix2D_mul_self, Matrix.one_mul, Matrix.mul_one]
        _ = S * (S * (lam • 1 - ((Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h)) * S) *
              S := by simp only [Matrix.mul_assoc]
    have hunit : IsUnit (lam • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) -
        ((Matrix.q1Mass2D m h).diagPart⁻¹ * Matrix.q1Mass2D m h)) := by
      rw [hback]
      exact ((Matrix.isUnit_dstMatrix2D m).mul hdiag_unit).mul (Matrix.isUnit_dstMatrix2D m)
    exact (spectrum.mem_iff.mp hlam) (by simpa [Algebra.algebraMap_eq_smul_one] using hunit)
  obtain ⟨k, rfl⟩ := hex
  have hc0 := cos_pi_div_succ_nonneg hm
  have hc1 := cos_pi_div_succ_lt_one hm
  have hk1_lo : 2 < Matrix.massTridiagEigenvalue m k.1 := by
    linarith [massTridiagEigenvalue_min_le m k.1]
  have hk2_lo : 2 < Matrix.massTridiagEigenvalue m k.2 := by
    linarith [massTridiagEigenvalue_min_le m k.2]
  have hk1_hi : Matrix.massTridiagEigenvalue m k.1 < 6 := by
    linarith [massTridiagEigenvalue_le_max m k.1]
  have hk2_hi : Matrix.massTridiagEigenvalue m k.2 < 6 := by
    linarith [massTridiagEigenvalue_le_max m k.2]
  dsimp only [d]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact closed form for the optimal ASSS parameter of `Matrix.q1Mass2D m h` (`1 ≤ m`, `0 < h`):
`α* = (4 h² / 9) (1 - (1 / 4) cos²(π / (m + 1)))`. -/
theorem asssOptAlpha_q1Mass2D_eq (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h) :
    asssOptAlpha (Matrix.q1Mass2D m h) (Matrix.isSymm_q1Mass2D m h) =
      q1MassDiagScalar h * (1 - (1 / 4) * Real.cos (Real.pi / ((m : ℝ) + 1)) ^ 2) := by
  let c : ℝ := Real.cos (Real.pi / ((m : ℝ) + 1))
  have hc0 : 0 ≤ c := cos_pi_div_succ_nonneg hm
  have hc1 : c < 1 := cos_pi_div_succ_lt_one hm
  have hcsq : c ^ 2 < 1 := by nlinarith
  have hϑ : 0 < q1MassDiagScalar h := q1MassDiagScalar_pos hh.ne'
  have hnonneg : 0 ≤ q1MassDiagScalar h * (1 - (1 / 4) * c ^ 2) := by nlinarith
  rw [asssOptAlpha_def, minEigenvalue_q1Mass2D m hm hh.le, maxEigenvalue_q1Mass2D m hm hh.le,
    show (q1MassDiagScalar h * (1 - (1 / 2) * c) ^ 2) *
        (q1MassDiagScalar h * (1 + (1 / 2) * c) ^ 2) =
      (q1MassDiagScalar h * (1 - (1 / 4) * c ^ 2)) ^ 2 by ring,
    Real.sqrt_sq hnonneg]

/-- Strict inequality `(3 / 4) ϑ < α*` on every finite uniform Dirichlet `Q_1` grid (`1 ≤ m`,
`0 < h`). -/
theorem three_fourths_q1MassDiagScalar_lt_asssOptAlpha_q1Mass2D (m : ℕ) (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 < h) :
    (3 / 4 : ℝ) * q1MassDiagScalar h <
      asssOptAlpha (Matrix.q1Mass2D m h) (Matrix.isSymm_q1Mass2D m h) := by
  rw [asssOptAlpha_q1Mass2D_eq m hm hh]
  have hϑ : 0 < q1MassDiagScalar h := q1MassDiagScalar_pos hh.ne'
  have hc0 : 0 ≤ Real.cos (Real.pi / ((m : ℝ) + 1)) := cos_pi_div_succ_nonneg hm
  have hc1 : Real.cos (Real.pi / ((m : ℝ) + 1)) < 1 := cos_pi_div_succ_lt_one hm
  have hcsq : Real.cos (Real.pi / ((m : ℝ) + 1)) ^ 2 < 1 := by nlinarith
  nlinarith

/-- Sharp mesh-refinement limits as `m → ∞`: the extremal eigenvalues of the diagonally
preconditioned 2D `Q_1` mass matrix converge to the Wathen bounds `1 / 4` and `9 / 4`, and the
normalized optimal ASSS parameter ratio `α* / ϑ` converges to `3 / 4`. -/
theorem tendsto_q1PrecondMass_extremal_and_optAlpha :
    Tendsto (fun m : ℕ ↦ (1 - (1 / 2 : ℝ) * Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2)
        atTop (nhds (1 / 4 : ℝ)) ∧
      Tendsto (fun m : ℕ ↦ (1 + (1 / 2 : ℝ) * Real.cos (Real.pi / ((m : ℝ) + 1))) ^ 2)
        atTop (nhds (9 / 4 : ℝ)) ∧
      Tendsto (fun m : ℕ ↦ 1 - (1 / 4 : ℝ) * Real.cos (Real.pi / ((m : ℝ) + 1)) ^ 2)
        atTop (nhds (3 / 4 : ℝ)) := by
  have hdiv : Tendsto (fun m : ℕ ↦ Real.pi / ((m : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcos : Tendsto (fun m : ℕ ↦ Real.cos (Real.pi / ((m : ℝ) + 1))) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hdiv
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 / 4 : ℝ) = (1 - (1 / 2 : ℝ) * 1) ^ 2 by norm_num]
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hcos)).pow 2
  · rw [show (9 / 4 : ℝ) = (1 + (1 / 2 : ℝ) * 1) ^ 2 by norm_num]
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hcos)).pow 2
  · rw [show (3 / 4 : ℝ) = 1 - (1 / 4 : ℝ) * 1 ^ 2 by norm_num]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (hcos.pow 2))

/-- Exact rational values of `q1MassDiagScalar h` for dyadic mesh widths
`h = 2⁻⁴, 2⁻⁵, 2⁻⁶, 2⁻⁷`. -/
theorem q1MassDiagScalar_dyadic_vals :
    q1MassDiagScalar ((2 : ℝ)⁻¹ ^ 4) = 1 / 576 ∧
    q1MassDiagScalar ((2 : ℝ)⁻¹ ^ 5) = 1 / 2304 ∧
    q1MassDiagScalar ((2 : ℝ)⁻¹ ^ 6) = 1 / 9216 ∧
    q1MassDiagScalar ((2 : ℝ)⁻¹ ^ 7) = 1 / 36864 := by
  simp only [q1MassDiagScalar_def]
  norm_num

/-- Combined non-vacuity witness on the 4-DOF uniform `Q_1` discretization (`m = 2`, `h = 1 / 3`,
`ν = 1`, `ω = 1`) linking the optimal control, KKT, 4x4 real, block-diagonal, alternative
indefinite, and PRESB formulations with the ASSS iteration at optimal parameter `α*` and the
quadrant target state. -/
theorem q1_twoByTwo_asss_witness :
    let M := Matrix.q1Mass2D 2 (1 / 3)
    let K := Matrix.q1Stiffness2D 2 (1 / 3)
    let α := asssOptAlpha M (Matrix.isSymm_q1Mass2D 2 (1 / 3))
    let y_bar_d : Fin 2 × Fin 2 → ℂ := fun p ↦
      (quadrantTargetState (((p.1.1 : ℝ) + 1) / 3) (((p.2.1 : ℝ) + 1) / 3) : ℂ)
    M.PosDef ∧ K.PosDef ∧ M ≠ M.diagPart ∧ 0 < α ∧
      spectralRadius ℂ ((asssIterMatrix M K 1 1 α).map Complex.ofReal) < 1 ∧
      (∀ b x₀ : Fin 4 × (Fin 2 × Fin 2) → ℝ,
        Tendsto (fun k ↦ (asssStep M K 1 1 α b)^[k] x₀) atTop (nhds ((matB M K 1 1)⁻¹ *ᵥ b))) ∧
      (∃ y_bar u_bar p_bar q_bar : Fin 2 × Fin 2 → ℂ,
        IsOcpMinimizer M K 1 1 y_bar_d y_bar u_bar ∧
        kktMatrix M K 1 1 *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d ∧
        asssRealMatrix M K 1 1 *ᵥ asssRealVec y_bar q_bar = asssRealRhs M y_bar_d) ∧
      (blockDiagPrecond M K 1 1).PosDef ∧
      IsUnit (altIndefPrecond M K 1 1) ∧
      (presbInnerS M K 1 1).PosDef ∧
      (∀ lam ∈ spectrum ℂ
          (((presbPrecond M K 1 1)⁻¹ * realTwoBlockMatrix M K 1 1).map Complex.ofReal),
        lam.im = 0 ∧ lam.re ∈ Set.Icc (1 / 2 : ℝ) 1) := by
  intro M K α y_bar_d
  have hh : (0 : ℝ) < 1 / 3 := by norm_num
  have hM : M.PosDef := Matrix.posDef_q1Mass2D 2 hh
  have hK : K.PosDef := Matrix.posDef_q1Stiffness2D 2 hh
  have hne_diag : M ≠ M.diagPart := by
    intro heq
    have hval := congr_fun (congr_fun heq ((0 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (1 : Fin 2))
    simp [M, Matrix.q1Mass2D_apply, Matrix.p1Mass1D_apply, Matrix.massTridiag_apply] at hval
  have hα : 0 < α := asssOptAlpha_pos hM
  have hrho : spectralRadius ℂ ((asssIterMatrix M K 1 1 α).map Complex.ofReal) < 1 :=
    (spectralRadius_asssIterMatrix_le_zeta hM hK one_pos hα 1).2
  have hconv : ∀ b x₀ : Fin 4 × (Fin 2 × Fin 2) → ℝ,
      Tendsto (fun k ↦ (asssStep M K 1 1 α b)^[k] x₀) atTop (nhds ((matB M K 1 1)⁻¹ *ᵥ b)) :=
    fun b x₀ ↦ tendsto_asssStep_iterate hM hK one_pos hα 1 b x₀
  obtain ⟨v, hv, -⟩ := existsUnique_kktSystem hM hK.isHermitian.isSymm one_pos 1 y_bar_d
  let y_bar := fun i ↦ v (0, i)
  let u_bar := fun i ↦ v (1, i)
  let p_bar := fun i ↦ v (2, i)
  have hkkt : kktMatrix M K 1 1 *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d :=
    (kktVec_surjective v).symm ▸ hv
  have h2 := ((kktSystem_iff_complexTwoBlock hM one_pos 1 y_bar_d y_bar u_bar p_bar).mp hkkt).2
  refine ⟨hM, hK, hne_diag, hα, hrho, hconv,
    ⟨y_bar, u_bar, p_bar, ((Real.sqrt 1 : ℂ)⁻¹) • p_bar,
      (isMinimizer_iff_kktSystem hM hK.isHermitian.isSymm one_pos 1 y_bar_d y_bar u_bar).mpr
        ⟨p_bar, hkkt⟩,
      hkkt, (asssRealSystem_iff_complexTwoBlock M K 1 1 y_bar_d y_bar _).mpr h2⟩,
    posDef_blockDiagPrecond hM hK.posSemidef 1 zero_le_one,
    isUnit_altIndefPrecond hM hK.posSemidef 1 1,
    posDef_presbInnerS hM hK.posSemidef one_pos zero_le_one,
    fun _ hlam ↦ presbPrecond_spectrum_subset hM hK.posSemidef one_pos 1 hlam⟩

end Q1Spectrum

end UniformQ1

end Papers.arxiv_2011_06818
