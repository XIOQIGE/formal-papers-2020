module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thai Luan, "Efficient exponential
   Runge--Kutta methods of high order: construction and implementation", arXiv:2009.12714v1,
   https://arxiv.org/abs/2009.12714. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12714.Schemes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.Normed
import all Papers.arxiv_2009_12714.Defs

/-!
# Stiff Order Conditions, Classification, and Structural Impossibility

Table 3.1 stiff order conditions (strong and weakened) up to order 5 for explicit expRK tableaux,
strong-to-weakened bridges, nilpotent $\varphi$-basis invertibility, counterexamples on `expRK4s5`
and `expRK5s8`, §4.1 stage-defect constraints, and §4.2(b) $s = 9$ impossibility (standard Lean
axioms only).
-/

public section

namespace Papers.arxiv_2009_12714

open MeasureTheory NormedSpace NumericalAnalysis
open ExpRKTableau (Cond1 Cond2 Cond3 Cond4 Cond5 Cond6 Cond7 Cond8 Cond9 Cond10 Cond11 Cond12
  Cond13 Cond14 Cond15 Cond16 WeakCond5 WeakCond6 WeakCond7 WeakCond9 WeakCond10 WeakCond11
  WeakCond12 WeakCond13 WeakCond14 WeakCond15 WeakCond16)
open scoped BigOperators

/-! ### 1. Strong-to-Weakened Order-Condition Bridges -/

section WeakBridges

private theorem weakCond_of_eval_ulift_zero.{u} {w : PhiWeight}
    (h : w.eval (0 : ULift.{u, 0} ℝ) = 0) : w.scalarZero = 0 := by
  rw [PhiWeight.eval_at_zero] at h; simpa using congrArg ULift.down h

theorem cond1_to_weakCond.{u} {s : ℕ} {T : ExpRKTableau s} (h : Cond1.{u} T) : T.WeakCond 2 :=
  weakCond_of_eval_ulift_zero.{u} (h (0 : ULift.{u, 0} ℝ))
theorem cond2_to_weakCond.{u} {s : ℕ} {T : ExpRKTableau s} (h : Cond2.{u} T) : T.WeakCond 3 :=
  weakCond_of_eval_ulift_zero.{u} (h (0 : ULift.{u, 0} ℝ))
theorem cond4_to_weakCond.{u} {s : ℕ} {T : ExpRKTableau s} (h : Cond4.{u} T) : T.WeakCond 4 :=
  weakCond_of_eval_ulift_zero.{u} (h (0 : ULift.{u, 0} ℝ))
theorem cond8_to_weakCond.{u} {s : ℕ} {T : ExpRKTableau s} (h : Cond8.{u} T) : T.WeakCond 5 :=
  weakCond_of_eval_ulift_zero.{u} (h (0 : ULift.{u, 0} ℝ))

private def bM {𝔸 : Type*} [Zero 𝔸] (Z : 𝔸) : Matrix (Fin 2) (Fin 2) 𝔸 :=
  Matrix.of ![![0, 0], ![0, Z]]
private def bJ {𝔸 : Type*} [Zero 𝔸] (u J : 𝔸) : Matrix (Fin 2) (Fin 2) 𝔸 :=
  Matrix.of ![![0, u], ![0, J]]

private theorem blockDiag2_pow {𝔸 : Type*} [Ring 𝔸] (Z : 𝔸) (k : ℕ) :
    bM Z ^ k = Matrix.of ![![if k = 0 then (1 : 𝔸) else 0, 0], ![0, Z ^ k]] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [bM]
  | succ k ih =>
    rw [pow_succ, ih]; ext i j
    fin_cases i <;> fin_cases j <;> simp [bM, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

private theorem blockDiag2_phiSeries {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (m : ℕ) (Z : 𝔸) :
    phiSeries m (bM Z) 0 0 = ((m.factorial : ℝ)⁻¹) • (1 : 𝔸) ∧ phiSeries m (bM Z) 0 1 = 0 ∧
      phiSeries m (bM Z) 1 0 = 0 ∧ phiSeries m (bM Z) 1 1 = phiSeries m Z := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hhas (r c : Fin 2) := matrix_phiSeries_entry_hasSum m (bM Z) r c
  have h00 : (fun k : ℕ ↦ (((k + m).factorial : ℚ)⁻¹) • (bM Z ^ k) 0 0) =
      fun k ↦ if k = 0 then (((m.factorial : ℝ)⁻¹) • (1 : 𝔸)) else 0 := by
    ext k; rw [blockDiag2_pow]; cases k <;> simp [inv_natCast_smul_eq ℝ ℚ m.factorial (1 : 𝔸)]
  have hzero (r c : Fin 2) (hrc : r ≠ c) :
      (fun k : ℕ ↦ (((k + m).factorial : ℚ)⁻¹) • (bM Z ^ k) r c) = fun _ ↦ 0 := by
    ext k; rw [blockDiag2_pow]; fin_cases r <;> fin_cases c <;> simp_all
  have h11 : (fun k : ℕ ↦ (((k + m).factorial : ℚ)⁻¹) • (bM Z ^ k) 1 1) =
      fun k : ℕ ↦ (((k + m).factorial : ℚ)⁻¹) • Z ^ k := by ext k; rw [blockDiag2_pow]; simp
  exact ⟨(h00 ▸ hhas 0 0).unique (hasSum_ite_eq 0 _),
    (hzero 0 1 (by decide) ▸ hhas 0 1).unique hasSum_zero,
    (hzero 1 0 (by decide) ▸ hhas 1 0).unique hasSum_zero,
    (h11 ▸ hhas 1 1).unique (hasSum_phiSeries m Z)⟩

private theorem blockDiag2_eval {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (w : PhiWeight) (Z : 𝔸) :
    w.eval (bM Z) 0 0 = w.scalarZero • (1 : 𝔸) ∧ w.eval (bM Z) 0 1 = 0 ∧
      w.eval (bM Z) 1 0 = 0 ∧ w.eval (bM Z) 1 1 = w.eval Z := by
  rw [PhiWeight.eval_def, PhiWeight.eval_def, PhiWeight.scalarZero_def]
  induction w.terms with
  | nil => simp
  | cons t ts ih =>
    have hs : t.2.2 • bM Z = bM (t.2.2 • Z) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [bM]
    have hp := blockDiag2_phiSeries t.2.1 (t.2.2 • Z); rw [← hs] at hp
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply, hp.1, hp.2.1,
      hp.2.2.1, hp.2.2.2, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, smul_zero, add_zero, smul_smul,
      add_smul, and_self]

private theorem blockDiag2_outer {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {s : ℕ} (T : ExpRKTableau s) (Z J : 𝔸) (F : Fin s → Matrix (Fin 2) (Fin 2) 𝔸)
    (G : Fin s → 𝔸) (hFG : ∀ i : Fin s, (F i) 1 0 = 0 ∧ (F i) 1 1 = G i) (d : Fin s → ℝ)
    (hsum : ∑ i : Fin s, d i • ((T.b i).eval (bM Z) * bJ 1 J * F i) = 0) :
    ∑ i : Fin s, (d i * (T.b i).scalarZero) • G i = 0 := by
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) 𝔸 ↦ A 0 1) hsum
  rw [Matrix.sum_apply, Matrix.zero_apply] at h01; rw [← h01]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; have h := blockDiag2_eval (T.b i) Z
  simp [Matrix.mul_apply, Fin.sum_univ_two, bJ, h.1, h.2.1, (hFG i).2, Algebra.smul_mul_assoc,
    mul_smul]

private theorem blockDiag2_psi {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {s : ℕ} (T : ExpRKTableau s) (m : ℕ) (Z : 𝔸) (i : Fin s) :
    ((T.psiStage m i).eval (bM Z)) 1 0 = 0 ∧
      ((T.psiStage m i).eval (bM Z)) 1 1 = (T.psiStage m i).eval Z :=
  ⟨(blockDiag2_eval (T.psiStage m i) Z).2.2.1, (blockDiag2_eval (T.psiStage m i) Z).2.2.2⟩

theorem cond5_to_weakCond5.{u} {s : ℕ} {T : ExpRKTableau s} (h : Cond5.{u} T) : WeakCond5.{u} T :=
  fun {_} _ _ _ Z ↦ by
    have hM : ∑ i : Fin s, (T.b i).eval (bM Z) * bJ 1 0 * (T.psiStage 3 i).eval (bM Z) = 0 :=
      open scoped Matrix.Norms.Operator in h (bM Z) (bJ 1 0)
    have hsum : ∑ i : Fin s, (1 : Fin s → ℝ) i •
        ((T.b i).eval (bM Z) * bJ 1 0 * (T.psiStage 3 i).eval (bM Z)) = 0 := by
      simpa only [Pi.one_apply, one_smul] using hM
    simpa only [Pi.one_apply, one_mul] using
      blockDiag2_outer T Z 0 _ _ (blockDiag2_psi T 3 Z) 1 hsum

theorem cond6_to_weakCond6.{u} {s : ℕ} {T : ExpRKTableau s} (h : Cond6.{u} T) : WeakCond6.{u} T :=
  fun {_} _ _ _ Z J ↦ by
    have hFG (i : Fin s) :
        (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          (T.a i j).eval (bM Z) * bJ 1 J * (T.psiStage 2 j).eval (bM Z) else 0) 1 0 = 0 ∧
        (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          (T.a i j).eval (bM Z) * bJ 1 J * (T.psiStage 2 j).eval (bM Z) else 0) 1 1 =
        ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          (T.a i j).eval Z * J * (T.psiStage 2 j).eval Z else 0 := by
      simp only [Matrix.sum_apply]
      refine ⟨Finset.sum_eq_zero fun j _ ↦ ?_, Finset.sum_congr rfl fun j _ ↦ ?_⟩ <;> split_ifs
      · have ha := blockDiag2_eval (T.a i j) Z; have hp := blockDiag2_psi T 2 Z j
        simp [Matrix.mul_apply, Fin.sum_univ_two, bJ, ha.2.2.1, ha.2.2.2, hp.1]
      · rfl
      · have ha := blockDiag2_eval (T.a i j) Z; have hp := blockDiag2_psi T 2 Z j
        simp [Matrix.mul_apply, Fin.sum_univ_two, bJ, ha.2.2.1, ha.2.2.2, hp.2]
      · rfl
    have hM : ∑ i : Fin s, (T.b i).eval (bM Z) * bJ 1 J *
        (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          (T.a i j).eval (bM Z) * bJ 1 J * (T.psiStage 2 j).eval (bM Z) else 0) = 0 :=
      open scoped Matrix.Norms.Operator in h (bM Z) (bJ 1 J)
    have hsum : ∑ i : Fin s, (1 : Fin s → ℝ) i • ((T.b i).eval (bM Z) * bJ 1 J *
        ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          (T.a i j).eval (bM Z) * bJ 1 J * (T.psiStage 2 j).eval (bM Z) else 0) = 0 := by
      simpa only [Pi.one_apply, one_smul] using hM
    simpa only [Pi.one_apply, one_mul] using blockDiag2_outer T Z J _ _ hFG 1 hsum

theorem cond7_to_weakCond7.{u} {s : ℕ} {T : ExpRKTableau s} (h : Cond7.{u} T) : WeakCond7.{u} T :=
  fun {_} _ _ _ Z ↦ blockDiag2_outer T Z 0 _ _ (blockDiag2_psi T 2 Z) T.c
    (open scoped Matrix.Norms.Operator in h (bM Z) (bJ 1 0))

end WeakBridges

/-! ### 2. Nilpotent $3 \times 3$ Matrix $\varphi$-Basis and Linear Independence -/

section NilpotentBasis

/-- Standard $3 \times 3$ nilpotent Jordan block $N$ ($N^3 = 0$). -/
def nilp3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
theorem nilp3_def : nilp3 = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]] := by
  unfold nilp3; rfl
theorem nilp3_sq : nilp3 ^ 2 = Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]] := by
  rw [sq, nilp3_def]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
theorem nilp3_cube : nilp3 ^ 3 = 0 := by
  rw [pow_succ, nilp3_sq, nilp3_def]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
theorem nilp3_pow_eq_zero {k : ℕ} (hk : 3 ≤ k) : nilp3 ^ k = 0 := by
  rw [← Nat.sub_add_cancel hk, pow_add, nilp3_cube, mul_zero]

theorem phiSeries_smul_nilp3_eq (m : ℕ) (c : ℝ) :
    phiSeries m (c • nilp3) = Matrix.of
      ![![(m.factorial : ℝ)⁻¹, c / ((m + 1).factorial : ℝ), c ^ 2 / ((m + 2).factorial : ℝ)],
        ![0, (m.factorial : ℝ)⁻¹, c / ((m + 1).factorial : ℝ)],
        ![0, 0, (m.factorial : ℝ)⁻¹]] := by
  rw [phiSeries_eq_tsum ℝ, tsum_eq_sum (s := Finset.range 3)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp_rw [smul_pow]; rw [nilp3_sq, nilp3_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv, add_comm, mul_comm]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    rw [smul_pow, nilp3_pow_eq_zero hk, smul_zero, smul_zero]

theorem phiSeries_smul_nilp3_zero_row (m : ℕ) (c : ℝ) (r : Fin 3) :
    phiSeries m (c • nilp3) 0 r = c ^ (r : ℕ) / (((r : ℕ) + m).factorial : ℝ) := by
  rw [phiSeries_smul_nilp3_eq]; fin_cases r <;> simp [add_comm, div_eq_mul_inv]

/-- The $3 \times 3$ factorial moment matrix `(1 / ((r + (m + 2))! : ℝ))`. -/
noncomputable def phiMomentsMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r m : Fin 3 ↦ (1 : ℝ) / (((r : ℕ) + ((m : ℕ) + 2)).factorial : ℝ)
theorem phiMomentsMat_def : phiMomentsMat =
    Matrix.of fun r m : Fin 3 ↦ (1 : ℝ) / (((r : ℕ) + ((m : ℕ) + 2)).factorial : ℝ) := by
  unfold phiMomentsMat; rfl
theorem phiMomentsMat_det : phiMomentsMat.det = -1 / 1036800 := by
  rw [Matrix.det_fin_three, phiMomentsMat_def]; norm_num [Nat.factorial]
theorem phiMomentsMat_det_ne_zero : phiMomentsMat.det ≠ 0 := by
  rw [phiMomentsMat_det]; norm_num

private theorem mulVec_eq_zero_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hdet : M.det ≠ 0) {v : n → ℝ} (hv : Matrix.mulVec M v = 0) : v = 0 := by
  have h1 : Matrix.mulVec M.adjugate (Matrix.mulVec M v) = 0 := by rw [hv, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  exact (smul_eq_zero.mp h1).resolve_left hdet

theorem phiMomentsMat_mulVec_eq_zero {v : Fin 3 → ℝ} (hv : Matrix.mulVec phiMomentsMat v = 0) :
    v = 0 := mulVec_eq_zero_of_det_ne_zero phiMomentsMat_det_ne_zero hv
theorem phiMomentsMat_vecMul_eq_zero {v : Fin 3 → ℝ} (hv : Matrix.vecMul v phiMomentsMat = 0) :
    v = 0 := mulVec_eq_zero_of_det_ne_zero
  (by rw [Matrix.det_transpose]; exact phiMomentsMat_det_ne_zero)
  (by simpa [Matrix.mulVec_transpose] using hv)

theorem phi23_linIndep_nilp3_entries {c α β : ℝ} (hc : c ≠ 0)
    (h0 : α * phiSeries 2 (c • nilp3) 0 0 + β * phiSeries 3 (c • nilp3) 0 0 = 0)
    (h1 : α * phiSeries 2 (c • nilp3) 0 1 + β * phiSeries 3 (c • nilp3) 0 1 = 0) :
    α = 0 ∧ β = 0 := by
  rw [phiSeries_smul_nilp3_zero_row, phiSeries_smul_nilp3_zero_row] at h0 h1
  norm_num [Nat.factorial] at h0 h1
  have h1' : α * (1 / 6) + β * (1 / 24) = 0 :=
    (mul_eq_zero.mp (by linarith : c * (α * (1 / 6) + β * (1 / 24)) = 0)).resolve_left hc
  exact ⟨by linarith, by linarith⟩

theorem phi23_linIndep_nilp3 {c α β : ℝ} (hc : c ≠ 0)
    (h : α • phiSeries 2 (c • nilp3) + β • phiSeries 3 (c • nilp3) = 0) : α = 0 ∧ β = 0 := by
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0 h1
  exact phi23_linIndep_nilp3_entries hc h0 h1

theorem phi23_linIndep_real {c α β : ℝ} (hc : c ≠ 0)
    (h : ∀ Z : ℝ, α * phiSeries 2 (c * Z) + β * phiSeries 3 (c * Z) = 0) : α = 0 ∧ β = 0 := by
  have h0 := h 0; simp only [mul_zero, phiSeries_apply_zero_field] at h0
  norm_num [Nat.factorial] at h0
  have h1 := h c⁻¹; rw [mul_inv_cancel₀ hc] at h1
  have hp1 : phiSeries 1 (1 : ℝ) = Real.exp 1 - 1 := by
    simpa [phiSeries_zero, Real.exp_eq_exp_ℝ] using
      phiSeries_succ_eq_div (𝕜 := ℝ) 0 (a := (1 : ℝ)) one_ne_zero
  have hp2 : phiSeries 2 (1 : ℝ) = Real.exp 1 - 2 := by
    have := phiSeries_succ_eq_div (𝕜 := ℝ) 1 (a := (1 : ℝ)) one_ne_zero
    rw [hp1] at this; norm_num at this; linarith
  have hp3 : phiSeries 3 (1 : ℝ) = Real.exp 1 - 5 / 2 := by
    have := phiSeries_succ_eq_div (𝕜 := ℝ) 2 (a := (1 : ℝ)) one_ne_zero
    rw [hp2] at this; norm_num [Nat.factorial] at this; linarith
  have hβ : β = -3 * α := by linarith
  rw [hp2, hp3, hβ] at h1
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hα0 : α = 0 :=
    (mul_eq_zero.mp (by linarith : α * (11 / 2 - 2 * Real.exp 1) = 0)).resolve_right (by linarith)
  exact ⟨hα0, by linarith⟩

end NilpotentBasis

/-! ### 3. Order Conditions for Literature Schemes (`expRK2s2`–`expRK5s8`) -/

section ExistingSchemes

private theorem sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]; abel

private theorem sum_univ_ten {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]; abel

theorem expRK2s2Tableau_cond1.{u} {c₂ : ℝ} (hc₂ : c₂ ≠ 0) : Cond1.{u} (expRK2s2Tableau c₂) :=
  fun {_} _ _ _ Z ↦ by rw [ExpRKTableau.psi_eval, Fin.sum_univ_two]; simp [smul_smul, hc₂]

theorem expRK2s2Tableau_satisfiesThm31.{u} {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    (expRK2s2Tableau c₂).SatisfiesThm31OrderConditions.{u} 2 :=
  ⟨le_rfl, by omega, fun _ ↦ cond1_to_weakCond.{u} (expRK2s2Tableau_cond1.{u} hc₂),
    fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩

theorem expRK3s3Tableau_cond1.{u} (c₂ : ℝ) : Cond1.{u} (expRK3s3Tableau c₂) :=
  fun {_} _ _ _ Z ↦ by rw [ExpRKTableau.psi_eval, Fin.sum_univ_three]; simp [smul_smul]

theorem expRK3s3Tableau_weakCond3 (c₂ : ℝ) : (expRK3s3Tableau c₂).WeakCond 3 := by
  rw [ExpRKTableau.weakCond_iff, ExpRKTableau.psi_scalarZero, Fin.sum_univ_three]
  norm_num [Nat.factorial]

theorem expRK3s3Tableau_cond3.{u} {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    Cond3.{u} (expRK3s3Tableau c₂) := fun {_} _ _ _ Z J ↦ by
  have hc : c₂ * (4 / (9 * c₂)) = (2 / 3 : ℝ) ^ 2 := by field_simp; ring
  have h22 : ((expRK3s3Tableau c₂).psiStage 2 2).eval Z = 0 := by
    rw [ExpRKTableau.psiStage_eval, Fin.sum_univ_three]; simp [smul_smul, hc]
  rw [Fin.sum_univ_three]; simp [h22]

theorem expRK3s3Tableau_satisfiesThm31.{u} {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    (expRK3s3Tableau c₂).SatisfiesThm31OrderConditions.{u} 3 :=
  ⟨by omega, by omega, fun h ↦ by omega,
    fun _ ↦ ⟨expRK3s3Tableau_cond1.{u} c₂, expRK3s3Tableau_cond3.{u} hc₂,
      expRK3s3Tableau_weakCond3 c₂⟩,
    fun h ↦ by omega, fun h ↦ by omega⟩

theorem expRK4s5Tableau_cond1.{u} : Cond1.{u} expRK4s5Tableau := fun {_} _ _ _ Z ↦ by
  rw [ExpRKTableau.psi_eval, Fin.sum_univ_five]; simp [smul_smul]; module
theorem expRK4s5Tableau_cond2.{u} : Cond2.{u} expRK4s5Tableau := fun {_} _ _ _ Z ↦ by
  rw [ExpRKTableau.psi_eval, Fin.sum_univ_five]; simp [smul_smul]; module
theorem expRK4s5Tableau_weakCond4 : expRK4s5Tableau.WeakCond 4 := by
  rw [ExpRKTableau.weakCond_iff, ExpRKTableau.psi_scalarZero, Fin.sum_univ_five]
  norm_num [Nat.factorial]

private theorem expRK4s5_psiStage2 {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    (Z : 𝔸) :
    (expRK4s5Tableau.psiStage 2 2).eval Z = -((expRK4s5Tableau.psiStage 2 1).eval Z) ∧
      (expRK4s5Tableau.psiStage 2 3).eval Z = 0 ∧ (expRK4s5Tableau.psiStage 2 4).eval Z = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [ExpRKTableau.psiStage_eval, Fin.sum_univ_five]
     try rw [ExpRKTableau.psiStage_eval, Fin.sum_univ_five]
     simp [smul_smul]; module)

theorem expRK4s5Tableau_cond3.{u} : Cond3.{u} expRK4s5Tableau := fun {_} _ _ _ Z J ↦ by
  rw [Fin.sum_univ_five]; simp [(expRK4s5_psiStage2 Z).2.1, (expRK4s5_psiStage2 Z).2.2]
theorem expRK4s5Tableau_cond6.{u} : Cond6.{u} expRK4s5Tableau := fun {_} _ _ _ Z J ↦ by
  rw [Fin.sum_univ_five]
  simp [Fin.sum_univ_five, (expRK4s5_psiStage2 Z).1, (expRK4s5_psiStage2 Z).2.1]
theorem expRK4s5Tableau_cond7.{u} : Cond7.{u} expRK4s5Tableau := fun {_} _ _ _ Z K ↦ by
  rw [Fin.sum_univ_five]; simp [(expRK4s5_psiStage2 Z).2.1, (expRK4s5_psiStage2 Z).2.2]
theorem expRK4s5Tableau_weakCond5.{u} : WeakCond5.{u} expRK4s5Tableau := fun {_} _ _ _ Z ↦ by
  rw [Fin.sum_univ_five]
  simp [ExpRKTableau.psiStage_eval, Fin.sum_univ_five, Nat.factorial, smul_smul]; module
theorem expRK4s5Tableau_weakCond6.{u} : WeakCond6.{u} expRK4s5Tableau :=
  cond6_to_weakCond6.{u} expRK4s5Tableau_cond6.{u}
theorem expRK4s5Tableau_weakCond7.{u} : WeakCond7.{u} expRK4s5Tableau :=
  cond7_to_weakCond7.{u} expRK4s5Tableau_cond7.{u}

/-- Counterexample showing `expRK4s5Tableau` fails strong `Cond5` (`Z = nilp3`, `J = 1`). -/
theorem not_expRK4s5Tableau_cond5 : ¬ Cond5.{0} expRK4s5Tableau := by
  intro h
  have hM : ∑ i : Fin 5, (expRK4s5Tableau.b i).eval nilp3 * 1 *
      (expRK4s5Tableau.psiStage 3 i).eval nilp3 = 0 :=
    open scoped Matrix.Norms.Operator in h nilp3 1
  have h01 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 0 1) hM
  rw [Matrix.sum_apply, Fin.sum_univ_five] at h01
  have hp1 (m : ℕ) := (one_smul ℝ nilp3) ▸ phiSeries_smul_nilp3_eq m 1
  simp [ExpRKTableau.psiStage_eval, Fin.sum_univ_five, Matrix.mul_apply, Fin.sum_univ_three, hp1,
    phiSeries_smul_nilp3_eq] at h01
  norm_num [Nat.factorial] at h01

theorem expRK5s8Tableau_cond1.{u} : Cond1.{u} expRK5s8Tableau := fun {_} _ _ _ Z ↦ by
  rw [ExpRKTableau.psi_eval, Fin.sum_univ_eight]; simp [smul_smul]; module
theorem expRK5s8Tableau_cond2.{u} : Cond2.{u} expRK5s8Tableau := fun {_} _ _ _ Z ↦ by
  rw [ExpRKTableau.psi_eval, Fin.sum_univ_eight]; simp [smul_smul]; module
theorem expRK5s8Tableau_cond4.{u} : Cond4.{u} expRK5s8Tableau := fun {_} _ _ _ Z ↦ by
  rw [ExpRKTableau.psi_eval, Fin.sum_univ_eight]; simp [Nat.factorial, smul_smul]; module
theorem expRK5s8Tableau_weakCond5 : expRK5s8Tableau.WeakCond 5 := by
  rw [ExpRKTableau.weakCond_iff, ExpRKTableau.psi_scalarZero, Fin.sum_univ_eight]
  norm_num [Nat.factorial]

private theorem expRK5s8_b_zero {i : Fin 8} (hi : (i : ℕ) < 5) : expRK5s8Tableau.b i = 0 := by
  fin_cases i <;> simp_all
private theorem expRK5s8_outer_zero {M : Type*} [AddCommMonoid M] (f : Fin 8 → M)
    (hb : ∀ i : Fin 8, (i : ℕ) < 5 → f i = 0) (hge : ∀ i : Fin 8, 5 ≤ (i : ℕ) → f i = 0) :
    ∑ i : Fin 8, f i = 0 :=
  Finset.sum_eq_zero fun i _ ↦ if hi : (i : ℕ) < 5 then hb i hi else hge i (not_lt.mp hi)
private theorem expRK5s8_psiStage2_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    {i : Fin 8} (hi : 2 ≤ (i : ℕ)) (Z : 𝔸) : (expRK5s8Tableau.psiStage 2 i).eval Z = 0 := by
  fin_cases i <;> (dsimp only at hi; try omega) <;>
    · rw [ExpRKTableau.psiStage_eval, Fin.sum_univ_eight]; simp [smul_smul]; module
private theorem expRK5s8_psiStage3_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    {i : Fin 8} (hi : 4 ≤ (i : ℕ)) (Z : 𝔸) : (expRK5s8Tableau.psiStage 3 i).eval Z = 0 := by
  fin_cases i <;> (dsimp only at hi; try omega) <;>
    · rw [ExpRKTableau.psiStage_eval, Fin.sum_univ_eight]; simp [smul_smul]; module

private theorem expRK5s8_inner2_sum_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
    [TopologicalSpace 𝔸] (Z M : 𝔸) (d : Fin 8 → ℝ) {i : Fin 8} (hi : 3 ≤ (i : ℕ)) :
    (∑ j : Fin 8, if (j : ℕ) < (i : ℕ) then
      d j • ((expRK5s8Tableau.a i j).eval Z * M * (expRK5s8Tableau.psiStage 2 j).eval Z) else
      0) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs
  · by_cases hj : 2 ≤ (j : ℕ)
    · rw [expRK5s8_psiStage2_zero hj Z, mul_zero, smul_zero]
    · have h01 : expRK5s8Tableau.a i j = 0 ∨ (expRK5s8Tableau.psiStage 2 j).eval Z = 0 := by
        fin_cases j <;> (dsimp only at hj; try omega)
        · exact Or.inr (ExpRKTableau.psiStage_eval_zero expRK5s8Tableau_isExplicit
            (by decide) (by decide) Z)
        · exact Or.inl (by
            rw [expRK5s8Tableau_a]; fin_cases i <;> (dsimp only at hi; try omega) <;> rfl)
      rcases h01 with ha | hp
      · rw [ha, PhiWeight.eval_zero, zero_mul, zero_mul, smul_zero]
      · rw [hp, mul_zero, smul_zero]
  · rfl

theorem expRK5s8Tableau_cond3.{u} : Cond3.{u} expRK5s8Tableau := fun {_} _ _ _ Z J ↦
  expRK5s8_outer_zero _ (fun i hi ↦ by simp [expRK5s8_b_zero hi]) fun i hi ↦ by
    rw [expRK5s8_psiStage2_zero (by omega) Z, mul_zero]
theorem expRK5s8Tableau_cond5.{u} : Cond5.{u} expRK5s8Tableau := fun {_} _ _ _ Z J ↦
  expRK5s8_outer_zero _ (fun i hi ↦ by simp [expRK5s8_b_zero hi]) fun i hi ↦ by
    rw [expRK5s8_psiStage3_zero (by omega) Z, mul_zero]
theorem expRK5s8Tableau_cond6.{u} : Cond6.{u} expRK5s8Tableau := fun {_} _ _ _ Z J ↦
  expRK5s8_outer_zero _ (fun i hi ↦ by simp [expRK5s8_b_zero hi]) fun i hi ↦ by
    have h := by simpa only [Pi.one_apply, one_smul] using
      expRK5s8_inner2_sum_zero Z J 1 (i := i) (by omega)
    rw [h, mul_zero]
theorem expRK5s8Tableau_cond7.{u} : Cond7.{u} expRK5s8Tableau := fun {_} _ _ _ Z K ↦
  expRK5s8_outer_zero _ (fun i hi ↦ by simp [expRK5s8_b_zero hi]) fun i hi ↦ by
    rw [expRK5s8_psiStage2_zero (by omega) Z, mul_zero, smul_zero]

theorem expRK5s8Tableau_weakCond9.{u} : WeakCond9.{u} expRK5s8Tableau := fun {_} _ _ _ Z ↦ by
  rw [Fin.sum_univ_eight, expRK5s8_b_zero (i := 0) (by decide),
    expRK5s8_b_zero (i := 1) (by decide), expRK5s8_b_zero (i := 2) (by decide),
    expRK5s8_b_zero (i := 3) (by decide), expRK5s8_b_zero (i := 4) (by decide)]
  simp [ExpRKTableau.psiStage_eval, Fin.sum_univ_eight, Nat.factorial, smul_smul]; module

theorem expRK5s8Tableau_weakCond10.{u} : WeakCond10.{u} expRK5s8Tableau := fun {_} _ _ _ Z J ↦ by
  have hinner {i : Fin 8} (hi : 5 ≤ (i : ℕ)) :
      (∑ j : Fin 8, if (j : ℕ) < (i : ℕ) then
        (expRK5s8Tableau.a i j).eval Z * J * (expRK5s8Tableau.psiStage 3 j).eval Z else 0) =
      (expRK5s8Tableau.a i 3).eval Z * J * (expRK5s8Tableau.psiStage 3 3).eval Z := by
    have h4 := expRK5s8_psiStage3_zero (i := 4) (by decide) Z
    have h5 := expRK5s8_psiStage3_zero (i := 5) (by decide) Z
    have h6 := expRK5s8_psiStage3_zero (i := 6) (by decide) Z
    fin_cases i <;> (dsimp only at hi; try omega) <;> simp [Fin.sum_univ_eight, h4, h5, h6]
  rw [Fin.sum_univ_eight, expRK5s8_b_zero (i := 0) (by decide),
    expRK5s8_b_zero (i := 1) (by decide), expRK5s8_b_zero (i := 2) (by decide),
    expRK5s8_b_zero (i := 3) (by decide), expRK5s8_b_zero (i := 4) (by decide),
    hinner (i := 5) (by decide), hinner (i := 6) (by decide), hinner (i := 7) (by decide)]
  have h56 : (expRK5s8Tableau.b 5).scalarZero • (expRK5s8Tableau.a 5 3).eval Z +
      (expRK5s8Tableau.b 6).scalarZero • (expRK5s8Tableau.a 6 3).eval Z = 0 := by
    simp [Nat.factorial, smul_smul]; module
  simp only [PhiWeight.scalarZero_zero, zero_smul, add_zero, zero_add,
    show expRK5s8Tableau.a 7 3 = 0 by simp, PhiWeight.eval_zero, zero_mul, smul_zero]
  simp only [← smul_mul_assoc]; rw [← add_mul, ← add_mul, h56, zero_mul, zero_mul]

theorem expRK5s8Tableau_weakCond11.{u} : WeakCond11.{u} expRK5s8Tableau := fun {_} _ _ _ Z J ↦
  expRK5s8_outer_zero _ (fun i hi ↦ by simp [expRK5s8_b_zero hi]) fun i hi ↦ by
    have hmid : (∑ j : Fin 8, if (j : ℕ) < (i : ℕ) then (expRK5s8Tableau.a i j).eval Z * J *
          (∑ k : Fin 8, if (k : ℕ) < (j : ℕ) then (expRK5s8Tableau.a j k).eval Z * J *
            (expRK5s8Tableau.psiStage 2 k).eval Z else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs
      · by_cases hj3 : 3 ≤ (j : ℕ)
        · have hz := by simpa only [Pi.one_apply, one_smul] using
            expRK5s8_inner2_sum_zero Z J 1 (i := j) hj3
          rw [hz, mul_zero]
        · have ha : expRK5s8Tableau.a i j = 0 := by
            rw [expRK5s8Tableau_a]; fin_cases i <;> (dsimp only at hi; try omega) <;>
              fin_cases j <;> (dsimp only at hj3; try omega) <;> rfl
          rw [ha, PhiWeight.eval_zero, zero_mul, zero_mul]
      · rfl
    rw [hmid, smul_zero]

theorem expRK5s8Tableau_weakCond12.{u} : WeakCond12.{u} expRK5s8Tableau := fun {_} _ _ _ Z K ↦
  expRK5s8_outer_zero _ (fun i hi ↦ by simp [expRK5s8_b_zero hi]) fun i hi ↦ by
    rw [expRK5s8_inner2_sum_zero Z K expRK5s8Tableau.c (by omega), smul_zero]
theorem expRK5s8Tableau_weakCond13.{u} : WeakCond13.{u} expRK5s8Tableau := fun {_} _ _ _ Z ↦
  expRK5s8_outer_zero _ (fun i hi ↦ by simp [expRK5s8_b_zero hi]) fun i hi ↦ by
    rw [expRK5s8_psiStage3_zero (by omega) Z, smul_zero]
theorem expRK5s8Tableau_weakCond14.{u} : WeakCond14.{u} expRK5s8Tableau := fun {_} _ _ _ Z J ↦
  expRK5s8_outer_zero _ (fun i hi ↦ by simp [expRK5s8_b_zero hi]) fun i hi ↦ by
    have h := by simpa only [Pi.one_apply, one_smul] using
      expRK5s8_inner2_sum_zero Z J 1 (i := i) (by omega)
    rw [h, smul_zero]
theorem expRK5s8Tableau_weakCond15.{u} : WeakCond15.{u} expRK5s8Tableau :=
  fun {_} _ _ _ Z B v ↦ expRK5s8_outer_zero _ (fun i hi ↦ by simp [expRK5s8_b_zero hi])
    fun i hi ↦ by rw [expRK5s8_psiStage2_zero (by omega) Z]; simp
theorem expRK5s8Tableau_weakCond16.{u} : WeakCond16.{u} expRK5s8Tableau := fun {_} _ _ _ Z ↦
  expRK5s8_outer_zero _ (fun i hi ↦ by simp [expRK5s8_b_zero hi]) fun i hi ↦ by
    rw [expRK5s8_psiStage2_zero (by omega) Z, smul_zero]

/-- Counterexample showing `expRK5s8Tableau` fails strong `Cond9` (`Z = nilp3`, `J = 1`). -/
theorem not_expRK5s8Tableau_cond9 : ¬ Cond9.{0} expRK5s8Tableau := by
  intro h
  have hM : ∑ i : Fin 8, (expRK5s8Tableau.b i).eval nilp3 * 1 *
      (expRK5s8Tableau.psiStage 4 i).eval nilp3 = 0 :=
    open scoped Matrix.Norms.Operator in h nilp3 1
  have h01 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 0 1) hM
  rw [Matrix.sum_apply, Fin.sum_univ_eight, expRK5s8_b_zero (i := 0) (by decide),
    expRK5s8_b_zero (i := 1) (by decide), expRK5s8_b_zero (i := 2) (by decide),
    expRK5s8_b_zero (i := 3) (by decide), expRK5s8_b_zero (i := 4) (by decide)] at h01
  have hp1 (m : ℕ) := (one_smul ℝ nilp3) ▸ phiSeries_smul_nilp3_eq m 1
  simp [ExpRKTableau.psiStage_eval, Fin.sum_univ_eight, Matrix.mul_apply, Fin.sum_univ_three, hp1,
    phiSeries_smul_nilp3_eq] at h01
  norm_num [Nat.factorial] at h01

end ExistingSchemes

/-! ### 4. Parallel-Stage Fourth- and Fifth-Order Schemes (`expRK4s6` & `expRK5s10`) -/

section ParallelSchemes

private noncomputable def pairW (c x y : ℝ) : PhiWeight :=
  PhiWeight.phi ((-c ^ 2 * y) / (x * (x - y))) 2 c + PhiWeight.phi (2 * c ^ 3 / (x * (x - y))) 3 c

private theorem pairW_psi {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    {x y c : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (Z : 𝔸) :
    (x • (pairW c x y).eval Z + y • (pairW c y x).eval Z - (c ^ 2) • phiSeries 2 (c • Z) = 0) ∧
    ((x ^ 2 / 2) • (pairW c x y).eval Z + (y ^ 2 / 2) • (pairW c y x).eval Z -
      (c ^ 3) • phiSeries 3 (c • Z) = 0) := by
  have _ := sub_ne_zero.mpr hxy; have _ := sub_ne_zero.mpr hxy.symm
  have ha (w₁ w₂ t₂ t₃ : ℝ)
      (h2 : w₁ * (-c ^ 2 * y / (x * (x - y))) + w₂ * (-c ^ 2 * x / (y * (y - x))) = t₂)
      (h3 : w₁ * (2 * c ^ 3 / (x * (x - y))) + w₂ * (2 * c ^ 3 / (y * (y - x))) = t₃) :
      w₁ • (pairW c x y).eval Z + w₂ • (pairW c y x).eval Z -
        (t₂ • phiSeries 2 (c • Z) + t₃ • phiSeries 3 (c • Z)) = 0 := by
    rw [← h2, ← h3]; simp only [pairW, PhiWeight.eval_add, PhiWeight.eval_phi]; module
  exact ⟨by simpa using ha x y (c ^ 2) 0 (by field_simp; ring) (by field_simp; ring), by
    simpa using ha (x ^ 2 / 2) (y ^ 2 / 2) 0 (c ^ 3) (by field_simp; ring) (by field_simp; ring)⟩

theorem expRK4s6Tableau_weakCond4 (c₂ c₃ c₄ : ℝ) {c₅ c₆ : ℝ}
    (_hc₅ : c₅ ≠ 0) (_hc₆ : c₆ ≠ 0) (hc₅₆ : c₅ ≠ c₆)
    (hden : 6 * c₆ - 4 ≠ 0) (h410 : c₅ = (4 * c₆ - 3) / (6 * c₆ - 4)) :
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).WeakCond 4 := by
  rw [ExpRKTableau.weakCond_iff, ExpRKTableau.psi_scalarZero, Fin.sum_univ_six]
  simp only [expRK4s6Tableau_c, expRK4s6Tableau_b, Fin.isValue, Matrix.cons_val_zero,
    PhiWeight.scalarZero_zero, mul_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Nat.factorial, zero_add]
  have _ := sub_ne_zero.mpr hc₅₆; have _ := sub_ne_zero.mpr hc₅₆.symm
  have h1 : (6 * c₆ - 4) * c₅ = 4 * c₆ - 3 := by rw [h410, mul_div_cancel₀ _ hden]
  have hrel : 2 * (2 * c₅ + 2 * c₆ - 3 * c₅ * c₆) = 3 := by linear_combination -h1
  have hid : (c₅ ^ 3 / 6 * (-c₆ / (c₅ * (c₅ - c₆)) / 2 + 2 / (c₅ * (c₅ - c₆)) / 6) +
        c₆ ^ 3 / 6 * (-c₅ / (c₆ * (c₆ - c₅)) / 2 + 2 / (c₆ * (c₆ - c₅)) / 6) - 1 / 24) * 72 =
      2 * (2 * c₅ + 2 * c₆ - 3 * c₅ * c₆) - 3 := by field_simp; ring
  norm_num at hid ⊢; linarith [hid, hrel]

/-- `expRK4s6Tableau` satisfies `SatisfiesThm31OrderConditions` at order `p = 4`. -/
theorem expRK4s6Tableau_satisfiesThm31.{u} {c₂ c₃ c₄ c₅ c₆ : ℝ} (hc₂ : c₂ ≠ 0)
    (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0) (hc₃₄ : c₃ ≠ c₄) (hc₅ : c₅ ≠ 0) (hc₆ : c₆ ≠ 0)
    (hc₅₆ : c₅ ≠ c₆) (hden : 6 * c₆ - 4 ≠ 0) (h410 : c₅ = (4 * c₆ - 3) / (6 * c₆ - 4)) :
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).SatisfiesThm31OrderConditions.{u} 4 := by
  let T := expRK4s6Tableau c₂ c₃ c₄ c₅ c₆
  have h23 {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] {i : Fin 6}
      (hi : i = 2 ∨ i = 3) (Z : 𝔸) : (T.psiStage 2 i).eval Z = 0 := by
    rcases hi with rfl | rfl <;>
      · rw [ExpRKTableau.psiStage_eval, Fin.sum_univ_six]
        simp [T, smul_smul, mul_div_cancel₀ _ hc₂]
  have h45 {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] {i : Fin 6}
      (hi : i = 4 ∨ i = 5) (Z : 𝔸) : (T.psiStage 2 i).eval Z = 0 ∧ (T.psiStage 3 i).eval Z = 0 := by
    rcases hi with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> first
      | simpa [T, ExpRKTableau.psiStage_eval, Fin.sum_univ_six, pairW] using
          (pairW_psi hc₃ hc₄ hc₃₄ Z).1
      | simpa [T, ExpRKTableau.psiStage_eval, Fin.sum_univ_six, pairW, Nat.factorial] using
          (pairW_psi hc₃ hc₄ hc₃₄ Z).2
  dsimp only [T] at h23 h45
  refine ⟨by omega, by omega, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_,
    expRK4s6Tableau_weakCond4 c₂ c₃ c₄ hc₅ hc₆ hc₅₆ hden h410⟩, fun h ↦ by omega⟩
  · intro 𝔸 _ _ _ Z; rw [ExpRKTableau.psi_eval, Fin.sum_univ_six]
    simpa [T, pairW, neg_div, mul_one, one_pow, one_smul] using
      (pairW_psi hc₅ hc₆ hc₅₆ (c := 1) Z).1
  · intro 𝔸 _ _ _ Z; rw [ExpRKTableau.psi_eval, Fin.sum_univ_six]
    simpa [T, pairW, Nat.factorial, neg_div, one_pow, one_smul] using
      (pairW_psi hc₅ hc₆ hc₅₆ (c := 1) Z).2
  · intro 𝔸 _ _ _ Z J; rw [Fin.sum_univ_six]
    simp [(h45 (Or.inl rfl) Z).1, (h45 (Or.inr rfl) Z).1]
  · intro 𝔸 _ _ _ Z J; rw [Fin.sum_univ_six]
    simp [(h45 (Or.inl rfl) Z).2, (h45 (Or.inr rfl) Z).2]
  · intro 𝔸 _ _ _ Z J; rw [Fin.sum_univ_six]
    simp [Fin.sum_univ_six, h23 (Or.inl rfl) Z, h23 (Or.inr rfl) Z]
  · intro 𝔸 _ _ _ Z K; rw [Fin.sum_univ_six]
    simp [(h45 (Or.inl rfl) Z).1, (h45 (Or.inr rfl) Z).1]

/-- Concrete `expRK4s6Concrete` satisfies `SatisfiesThm31OrderConditions` at order `p = 4`. -/
theorem expRK4s6Concrete_satisfiesThm31.{u} :
    expRK4s6Concrete.SatisfiesThm31OrderConditions.{u} 4 := by
  rw [expRK4s6Concrete_def]
  exact expRK4s6Tableau_satisfiesThm31.{u} (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def tripW (c x y z : ℝ) : PhiWeight :=
  PhiWeight.phi (c ^ 2 * alphaCoeff x y z) 2 c +
    PhiWeight.phi (-(c ^ 3 * betaCoeff x y z)) 3 c + PhiWeight.phi (c ^ 4 * gammaCoeff x y z) 4 c

private theorem tripW_psi {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    {x y z c : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (Z : 𝔸) :
    (x • (tripW c x y z).eval Z + y • (tripW c y x z).eval Z + z • (tripW c z x y).eval Z -
      (c ^ 2) • phiSeries 2 (c • Z) = 0) ∧
    ((x ^ 2 / 2) • (tripW c x y z).eval Z + (y ^ 2 / 2) • (tripW c y x z).eval Z +
      (z ^ 2 / 2) • (tripW c z x y).eval Z - (c ^ 3) • phiSeries 3 (c • Z) = 0) ∧
    ((x ^ 3 / 6) • (tripW c x y z).eval Z + (y ^ 3 / 6) • (tripW c y x z).eval Z +
      (z ^ 3 / 6) • (tripW c z x y).eval Z - (c ^ 4) • phiSeries 4 (c • Z) = 0) := by
  have _ := sub_ne_zero.mpr hxy; have _ := sub_ne_zero.mpr hxy.symm
  have _ := sub_ne_zero.mpr hxz; have _ := sub_ne_zero.mpr hxz.symm
  have _ := sub_ne_zero.mpr hyz; have _ := sub_ne_zero.mpr hyz.symm
  have ha (w₁ w₂ w₃ t₂ t₃ t₄ : ℝ)
      (h2 : w₁ * (c ^ 2 * alphaCoeff x y z) + w₂ * (c ^ 2 * alphaCoeff y x z) +
        w₃ * (c ^ 2 * alphaCoeff z x y) = t₂)
      (h3 : w₁ * (-(c ^ 3 * betaCoeff x y z)) + w₂ * (-(c ^ 3 * betaCoeff y x z)) +
        w₃ * (-(c ^ 3 * betaCoeff z x y)) = t₃)
      (h4 : w₁ * (c ^ 4 * gammaCoeff x y z) + w₂ * (c ^ 4 * gammaCoeff y x z) +
        w₃ * (c ^ 4 * gammaCoeff z x y) = t₄) :
      w₁ • (tripW c x y z).eval Z + w₂ • (tripW c y x z).eval Z + w₃ • (tripW c z x y).eval Z -
        (t₂ • phiSeries 2 (c • Z) + t₃ • phiSeries 3 (c • Z) + t₄ • phiSeries 4 (c • Z)) = 0 := by
    rw [← h2, ← h3, ← h4]; simp only [tripW, PhiWeight.eval_add, PhiWeight.eval_phi]; module
  refine ⟨?_, ?_, ?_⟩
  · simpa using ha x y z (c ^ 2) 0 0 (by simp; field_simp; ring)
      (by simp; field_simp; ring) (by simp; field_simp; ring)
  · simpa using ha (x ^ 2 / 2) (y ^ 2 / 2) (z ^ 2 / 2) 0 (c ^ 3) 0 (by simp; field_simp; ring)
      (by simp; field_simp; ring) (by simp; field_simp; ring)
  · simpa using ha (x ^ 3 / 6) (y ^ 3 / 6) (z ^ 3 / 6) 0 0 (c ^ 4) (by simp; field_simp; ring)
      (by simp; field_simp; ring) (by simp; field_simp; ring)

theorem expRK5s10Tableau_weakCond5 (c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) {c₈ c₉ c₁₀ : ℝ}
    (hc₈ : c₈ ≠ 0) (hc₉ : c₉ ≠ 0) (hc₁₀ : c₁₀ ≠ 0)
    (hc₈₉ : c₈ ≠ c₉) (hc₈₁₀ : c₈ ≠ c₁₀) (hc₉₁₀ : c₉ ≠ c₁₀)
    (h412 : (c₈ + c₉ + c₁₀) / 4 - (c₈ * c₉ + c₈ * c₁₀ + c₉ * c₁₀) / 3 +
      (c₈ * c₉ * c₁₀) / 2 = 1 / 5) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).WeakCond 5 := by
  rw [ExpRKTableau.weakCond_iff, ExpRKTableau.psi_scalarZero, sum_univ_ten]
  have _ := hc₈; have _ := hc₉; have _ := hc₁₀
  have _ := sub_ne_zero.mpr hc₈₉; have _ := sub_ne_zero.mpr hc₈₉.symm
  have _ := sub_ne_zero.mpr hc₈₁₀; have _ := sub_ne_zero.mpr hc₈₁₀.symm
  have _ := sub_ne_zero.mpr hc₉₁₀; have _ := sub_ne_zero.mpr hc₉₁₀.symm
  simp only [expRK5s10Tableau_c, expRK5s10Tableau_b, Fin.isValue, Matrix.cons_val_zero,
    PhiWeight.scalarZero_zero, mul_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, alphaCoeff_apply, betaCoeff_apply,
    gammaCoeff_apply, Nat.factorial, zero_add]
  have hid :
      ((c₈ ^ 4 / 24 * (c₉ * c₁₀ / (c₈ * (c₈ - c₉) * (c₈ - c₁₀)) * 2⁻¹ +
          -(2 * (c₉ + c₁₀) / (c₈ * (c₈ - c₉) * (c₈ - c₁₀))) * 6⁻¹ +
          6 / (c₈ * (c₈ - c₉) * (c₈ - c₁₀)) * 24⁻¹) +
        c₉ ^ 4 / 24 * (c₈ * c₁₀ / (c₉ * (c₉ - c₈) * (c₉ - c₁₀)) * 2⁻¹ +
          -(2 * (c₈ + c₁₀) / (c₉ * (c₉ - c₈) * (c₉ - c₁₀))) * 6⁻¹ +
          6 / (c₉ * (c₉ - c₈) * (c₉ - c₁₀)) * 24⁻¹) +
        c₁₀ ^ 4 / 24 * (c₈ * c₉ / (c₁₀ * (c₁₀ - c₈) * (c₁₀ - c₉)) * 2⁻¹ +
          -(2 * (c₈ + c₉) / (c₁₀ * (c₁₀ - c₈) * (c₁₀ - c₉))) * 6⁻¹ +
          6 / (c₁₀ * (c₁₀ - c₈) * (c₁₀ - c₉)) * 24⁻¹)) - 120⁻¹) * 24 =
      ((c₈ + c₉ + c₁₀) / 4 - (c₈ * c₉ + c₈ * c₁₀ + c₉ * c₁₀) / 3 +
        c₈ * c₉ * c₁₀ / 2) - 1 / 5 := by field_simp; ring
  norm_num at hid ⊢; linarith [hid, h412]

private theorem expRK5s10_b_zero {c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ} {i : Fin 10}
    (hi : (i : ℕ) < 7) : (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).b i = 0 := by
  fin_cases i <;> simp_all
private theorem expRK5s10_sum_zero {M : Type*} [AddCommMonoid M] (f : Fin 10 → M)
    (hb : ∀ i : Fin 10, (i : ℕ) < 7 → f i = 0)
    (hge : ∀ i : Fin 10, 7 ≤ (i : ℕ) → f i = 0) : ∑ i : Fin 10, f i = 0 :=
  Finset.sum_eq_zero fun i _ ↦ if hi : (i : ℕ) < 7 then hb i hi else hge i (not_lt.mp hi)

private theorem expRK5s10_psiStage_zero {c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ}
    (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0) (hc₃₄ : c₃ ≠ c₄)
    (hc₅ : c₅ ≠ 0) (hc₆ : c₆ ≠ 0) (hc₇ : c₇ ≠ 0)
    (hc₅₆ : c₅ ≠ c₆) (hc₅₇ : c₅ ≠ c₇) (hc₆₇ : c₆ ≠ c₇)
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z : 𝔸) :
    let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    (∀ i : Fin 10, 2 ≤ (i : ℕ) → (T.psiStage 2 i).eval Z = 0) ∧
      (∀ i : Fin 10, 4 ≤ (i : ℕ) → (T.psiStage 3 i).eval Z = 0) ∧
      (∀ i : Fin 10, 7 ≤ (i : ℕ) → (T.psiStage 4 i).eval Z = 0) := by
  intro T
  have h456 {i : Fin 10} (hi : i = 4 ∨ i = 5 ∨ i = 6) (m : ℕ) :
      (∑ k : Fin 10, if (k : ℕ) < (i : ℕ) then (T.c k ^ m / (m.factorial : ℝ)) • (T.a i k).eval Z
        else 0) =
      (c₃ ^ m / (m.factorial : ℝ)) • (pairW (T.c i) c₃ c₄).eval Z +
        (c₄ ^ m / (m.factorial : ℝ)) • (pairW (T.c i) c₄ c₃).eval Z := by
    rcases hi with rfl | rfl | rfl <;> (rw [sum_univ_ten]; simp [T, pairW])
  have h789 {i : Fin 10} (hi : i = 7 ∨ i = 8 ∨ i = 9) (m : ℕ) :
      (∑ k : Fin 10, if (k : ℕ) < (i : ℕ) then (T.c k ^ m / (m.factorial : ℝ)) • (T.a i k).eval Z
        else 0) =
      (c₅ ^ m / (m.factorial : ℝ)) • (tripW (T.c i) c₅ c₆ c₇).eval Z +
        (c₆ ^ m / (m.factorial : ℝ)) • (tripW (T.c i) c₆ c₅ c₇).eval Z +
        (c₇ ^ m / (m.factorial : ℝ)) • (tripW (T.c i) c₇ c₅ c₆).eval Z := by
    rcases hi with rfl | rfl | rfl <;> (rw [sum_univ_ten]; simp [T, tripW])
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hi4 : (i : ℕ) < 4
    · fin_cases i <;> (dsimp only at hi hi4; try omega) <;>
        · rw [ExpRKTableau.psiStage_eval, sum_univ_ten]
          simp [T, smul_smul, mul_div_cancel₀ _ hc₂]
    · by_cases hi7 : (i : ℕ) < 7
      · have hi' : i = 4 ∨ i = 5 ∨ i = 6 := by
          fin_cases i <;> (dsimp only at hi4 hi7; try omega) <;> simp
        rw [ExpRKTableau.psiStage_eval, h456 hi' 1]
        simpa [T, Nat.factorial] using (pairW_psi hc₃ hc₄ hc₃₄ (c := T.c i) Z).1
      · have hi' : i = 7 ∨ i = 8 ∨ i = 9 := by
          fin_cases i <;> (dsimp only at hi7; try omega) <;> simp
        rw [ExpRKTableau.psiStage_eval, h789 hi' 1]
        simpa [T, Nat.factorial] using (tripW_psi hc₅ hc₆ hc₇ hc₅₆ hc₅₇ hc₆₇ (c := T.c i) Z).1
  · by_cases hi7 : (i : ℕ) < 7
    · have hi' : i = 4 ∨ i = 5 ∨ i = 6 := by
          fin_cases i <;> (dsimp only at hi hi7; try omega) <;> simp
      rw [ExpRKTableau.psiStage_eval, h456 hi' 2]
      simpa [T, Nat.factorial] using (pairW_psi hc₃ hc₄ hc₃₄ (c := T.c i) Z).2
    · have hi' : i = 7 ∨ i = 8 ∨ i = 9 := by
          fin_cases i <;> (dsimp only at hi7; try omega) <;> simp
      rw [ExpRKTableau.psiStage_eval, h789 hi' 2]
      simpa [T, Nat.factorial] using (tripW_psi hc₅ hc₆ hc₇ hc₅₆ hc₅₇ hc₆₇ (c := T.c i) Z).2.1
  · have hi' : i = 7 ∨ i = 8 ∨ i = 9 := by fin_cases i <;> (dsimp only at hi; try omega) <;> simp
    rw [ExpRKTableau.psiStage_eval, h789 hi' 3]
    simpa [T, Nat.factorial] using (tripW_psi hc₅ hc₆ hc₇ hc₅₆ hc₅₇ hc₆₇ (c := T.c i) Z).2.2

private theorem expRK5s10_mid_zero {c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ}
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z M : 𝔸) (d : Fin 10 → ℝ)
    (g : Fin 10 → 𝔸) (hg : ∀ j : Fin 10, 4 ≤ (j : ℕ) → g j = 0) {i : Fin 10} (hi : 7 ≤ (i : ℕ)) :
    let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    (∑ j : Fin 10, if (j : ℕ) < (i : ℕ) then d j • ((T.a i j).eval Z * M * g j) else 0) = 0 := by
  intro T; have hii : i = 7 ∨ i = 8 ∨ i = 9 := by
    fin_cases i <;> (dsimp only at hi; try omega) <;> simp
  refine Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs
  · by_cases hj : 4 ≤ (j : ℕ)
    · rw [hg j hj, mul_zero, smul_zero]
    · have ha : T.a i j = 0 := by
        rcases hii with rfl | rfl | rfl <;> fin_cases j <;> simp_all [T]
      rw [ha, PhiWeight.eval_zero, zero_mul, zero_mul, smul_zero]
  · rfl

/-- `expRK5s10Tableau` satisfies `SatisfiesThm31OrderConditions` at order `p = 5`. -/
theorem expRK5s10Tableau_satisfiesThm31.{u} {c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ}
    (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0) (hc₃₄ : c₃ ≠ c₄)
    (hc₅ : c₅ ≠ 0) (hc₆ : c₆ ≠ 0) (hc₇ : c₇ ≠ 0)
    (hc₅₆ : c₅ ≠ c₆) (hc₅₇ : c₅ ≠ c₇) (hc₆₇ : c₆ ≠ c₇)
    (hc₈ : c₈ ≠ 0) (hc₉ : c₉ ≠ 0) (hc₁₀ : c₁₀ ≠ 0)
    (hc₈₉ : c₈ ≠ c₉) (hc₈₁₀ : c₈ ≠ c₁₀) (hc₉₁₀ : c₉ ≠ c₁₀)
    (h412 : (c₈ + c₉ + c₁₀) / 4 - (c₈ * c₉ + c₈ * c₁₀ + c₉ * c₁₀) / 3 +
      (c₈ * c₉ * c₁₀) / 2 = 1 / 5) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).SatisfiesThm31OrderConditions.{u} 5 := by
  let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
  have hz {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z : 𝔸) :=
    expRK5s10_psiStage_zero (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (c₅ := c₅) (c₆ := c₆) (c₇ := c₇)
      (c₈ := c₈) (c₉ := c₉) (c₁₀ := c₁₀) hc₂ hc₃ hc₄ hc₃₄ hc₅ hc₆ hc₇ hc₅₆ hc₅₇ hc₆₇ Z
  have h1 {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z M : 𝔸) (g : Fin 10 → 𝔸)
      (hg : ∀ j : Fin 10, 4 ≤ (j : ℕ) → g j = 0) {i : Fin 10} (hi : 7 ≤ (i : ℕ)) :
      (∑ j : Fin 10, if (j : ℕ) < (i : ℕ) then (T.a i j).eval Z * M * g j else 0) = 0 := by
    simpa only [Pi.one_apply, one_smul] using
      expRK5s10_mid_zero (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (c₅ := c₅) (c₆ := c₆) (c₇ := c₇)
        (c₈ := c₈) (c₉ := c₉) (c₁₀ := c₁₀) Z M 1 g hg hi
  refine ⟨by omega, le_rfl, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      expRK5s10Tableau_weakCond5 c₂ c₃ c₄ c₅ c₆ c₇ hc₈ hc₉ hc₁₀ hc₈₉ hc₈₁₀ hc₉₁₀ h412⟩⟩
  · intro 𝔸 _ _ _ Z; rw [ExpRKTableau.psi_eval, sum_univ_ten]
    simpa [T, tripW, one_pow, one_mul, one_smul, neg_mul, add_assoc] using
      (tripW_psi hc₈ hc₉ hc₁₀ hc₈₉ hc₈₁₀ hc₉₁₀ (c := 1) Z).1
  · intro 𝔸 _ _ _ Z; rw [ExpRKTableau.psi_eval, sum_univ_ten]
    simpa [T, tripW, Nat.factorial, one_pow, one_mul, one_smul, neg_mul, add_assoc] using
      (tripW_psi hc₈ hc₉ hc₁₀ hc₈₉ hc₈₁₀ hc₉₁₀ (c := 1) Z).2.1
  · exact fun {_} _ _ _ Z J ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by rw [(hz Z).1 i (by omega), mul_zero]
  · intro 𝔸 _ _ _ Z; rw [ExpRKTableau.psi_eval, sum_univ_ten]
    simpa [T, tripW, Nat.factorial, one_pow, one_mul, one_smul, neg_mul, add_assoc] using
      (tripW_psi hc₈ hc₉ hc₁₀ hc₈₉ hc₈₁₀ hc₉₁₀ (c := 1) Z).2.2
  · exact fun {_} _ _ _ Z J ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by rw [(hz Z).2.1 i (by omega), mul_zero]
  · exact fun {_} _ _ _ Z J ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by rw [h1 Z J _ (fun j hj ↦ (hz Z).1 j (by omega)) hi, mul_zero]
  · exact fun {_} _ _ _ Z K ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by rw [(hz Z).1 i (by omega), mul_zero, smul_zero]
  · exact fun {_} _ _ _ Z J ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by rw [(hz Z).2.2 i hi, mul_zero]
  · exact fun {_} _ _ _ Z J ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by rw [h1 Z J _ (hz Z).2.1 hi, mul_zero]
  · refine fun {_} _ _ _ Z J ↦
      expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi]) fun i hi ↦ ?_
    have hge4 {j : Fin 10} (hj : 4 ≤ (j : ℕ)) : (∑ k : Fin 10, if (k : ℕ) < (j : ℕ) then
        (T.a j k).eval Z * J * (T.psiStage 2 k).eval Z else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_; split_ifs
      · by_cases hk : 2 ≤ (k : ℕ)
        · rw [(hz Z).1 k hk, mul_zero]
        · have ha : T.a j k = 0 := by
            fin_cases j <;> (dsimp only at hj; try omega) <;>
              fin_cases k <;> (dsimp only at hk; try omega) <;> simp [T]
          rw [ha, PhiWeight.eval_zero, zero_mul, zero_mul]
      · rfl
    rw [h1 Z J _ (fun j hj ↦ hge4 hj) hi, mul_zero]
  · exact fun {_} _ _ _ Z J K ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by
        rw [expRK5s10_mid_zero Z K T.c _ (fun j hj ↦ (hz Z).1 j (by omega)) hi, mul_zero]
  · exact fun {_} _ _ _ Z K ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by rw [(hz Z).2.1 i (by omega), mul_zero, smul_zero]
  · exact fun {_} _ _ _ Z J K ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by rw [h1 Z J _ (fun j hj ↦ (hz Z).1 j (by omega)) hi, mul_zero, smul_zero]
  · exact fun {_} _ _ _ Z B v ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by rw [(hz Z).1 i (by omega)]; simp
  · exact fun {_} _ _ _ Z L ↦ expRK5s10_sum_zero _ (fun i hi ↦ by simp [expRK5s10_b_zero hi])
      fun i hi ↦ by rw [(hz Z).1 i (by omega), mul_zero, smul_zero]

/-- Concrete `expRK5s10Concrete` satisfies `SatisfiesThm31OrderConditions` at order `p = 5`. -/
theorem expRK5s10Concrete_satisfiesThm31.{u} :
    expRK5s10Concrete.SatisfiesThm31OrderConditions.{u} 5 := by
  rw [expRK5s10Concrete_def]
  exact expRK5s10Tableau_satisfiesThm31.{u} (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) expRK5s10Concrete_node_cond

end ParallelSchemes

/-! ### 5. Stage-Defect Constraints (§4.1) and $s = 9$ Parallel-Stage Impossibility (§4.2(b)) -/

section Impossibility

theorem expRK_psiStage_one_eval_zero_ne_zero {s : ℕ} (hs : 2 ≤ s) {T : ExpRKTableau s}
    (hExp : T.IsExplicit) (hc1 : T.c ⟨1, hs⟩ ≠ 0) :
    (T.psiStage 2 ⟨1, hs⟩).eval (0 : ℝ) ≠ 0 ∧ (T.psiStage 3 ⟨1, hs⟩).eval (0 : ℝ) ≠ 0 := by
  have hsum (m : ℕ) (hm : 1 ≤ m) :
      (∑ k : Fin s, if (k : ℕ) < 1 then
        (T.c k ^ m / (m.factorial : ℝ)) • (T.a ⟨1, hs⟩ k).eval (0 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      split_ifs with hlt
      · rw [show k = ⟨0, by omega⟩ from Fin.ext (by simp; omega), hExp.2 (by omega),
          zero_pow (by omega)]; simp
      · rfl
  refine ⟨?_, ?_⟩
  · rw [ExpRKTableau.psiStage_eval, hsum 1 le_rfl]; simp [Nat.factorial, hc1]
  · rw [ExpRKTableau.psiStage_eval, hsum 2 (by omega)]; simp [Nat.factorial, hc1]

theorem expRK_psiStage_two_not_both_zero {s : ℕ} (hs : 3 ≤ s) {T : ExpRKTableau s}
    (hExp : T.IsExplicit) (hc2 : T.c ⟨2, hs⟩ ≠ 0) :
    ¬ (∀ Z : ℝ, (T.psiStage 2 ⟨2, hs⟩).eval Z = 0 ∧ (T.psiStage 3 ⟨2, hs⟩).eval Z = 0) := by
  intro h; let i1 : Fin s := ⟨1, by omega⟩
  have hsum (m : ℕ) (hm : 1 ≤ m) (Z : ℝ) :
      (∑ k : Fin s, if (k : ℕ) < 2 then
        (T.c k ^ m / (m.factorial : ℝ)) • (T.a ⟨2, hs⟩ k).eval Z else 0) =
      (T.c i1 ^ m / (m.factorial : ℝ)) * (T.a ⟨2, hs⟩ i1).eval Z := by
    rw [Finset.sum_eq_single i1 _ (by simp)]
    · simp [i1]
    · intro k _ hki; split_ifs with hlt
      · have hne : (k : ℕ) ≠ 1 := fun h1 ↦ hki (Fin.ext (by simpa [i1] using h1))
        rw [show k = ⟨0, by omega⟩ from Fin.ext (by simp; omega), hExp.2 (by omega),
          zero_pow (by omega)]; simp
      · rfl
  by_cases hc1 : T.c i1 = 0
  · have h0 := (h 0).1; rw [ExpRKTableau.psiStage_eval, hsum 1 le_rfl 0, hc1] at h0
    norm_num [Nat.factorial] at h0; exact hc2 h0
  · have hlin : ∀ Z : ℝ, (-(T.c i1 * T.c ⟨2, hs⟩ ^ 2 / 2)) * phiSeries 2 (T.c ⟨2, hs⟩ * Z) +
        (T.c ⟨2, hs⟩ ^ 3) * phiSeries 3 (T.c ⟨2, hs⟩ * Z) = 0 := by
      intro Z; have hZ2 := (h Z).1; have hZ3 := (h Z).2
      rw [ExpRKTableau.psiStage_eval, hsum 1 le_rfl Z] at hZ2
      rw [ExpRKTableau.psiStage_eval, hsum 2 (by omega) Z] at hZ3
      simp only [pow_one, smul_eq_mul] at hZ2 hZ3; norm_num [Nat.factorial] at hZ2 hZ3
      linear_combination (T.c i1 / 2) * hZ2 - hZ3
    exact absurd (phi23_linIndep_real hc2 hlin).2 (pow_ne_zero 3 hc2)

private def diagNilp3 : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 | 1 | 2 => nilp3
  | 3 => 0

private def blockDiag4 (M : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

private theorem blockDiag4_pow (M : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    blockDiag4 M ^ k = blockDiag4 (fun b ↦ M b ^ k) := by
  induction k with
  | zero =>
    ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩; fin_cases b₁ <;> fin_cases b₂ <;> simp [blockDiag4, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, ih]; ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩; fin_cases b₁ <;> fin_cases b₂ <;>
      simp [blockDiag4, Matrix.mul_apply, Fintype.sum_prod_type, pow_succ]

private theorem blockDiag4_phiSeries (m : ℕ) (M : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) :
    phiSeries m (blockDiag4 M) = blockDiag4 (fun b ↦ phiSeries m (M b)) := by
  ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
  have hhas := matrix_phiSeries_entry_hasSum m (blockDiag4 M) (b₁, r₁) (b₂, r₂)
  by_cases hb : b₁ = b₂
  · subst hb
    have ht : (fun k : ℕ ↦ ((k + m).factorial : ℚ)⁻¹ • (blockDiag4 M ^ k) (b₁, r₁) (b₁, r₂)) =
        fun k : ℕ ↦ ((k + m).factorial : ℚ)⁻¹ • (M b₁ ^ k) r₁ r₂ := by
      ext k; rw [blockDiag4_pow]; simp [blockDiag4]
    simpa [blockDiag4] using (ht ▸ hhas).unique (matrix_phiSeries_entry_hasSum m (M b₁) r₁ r₂)
  · have ht : (fun k : ℕ ↦ ((k + m).factorial : ℚ)⁻¹ • (blockDiag4 M ^ k) (b₁, r₁) (b₂, r₂)) =
        fun _ ↦ 0 := by ext k; rw [blockDiag4_pow]; simp [blockDiag4, hb]
    simpa [blockDiag4, hb] using (ht ▸ hhas).unique hasSum_zero

private theorem blockDiag4_phiWeight_eval (w : PhiWeight) (M : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) :
    w.eval (blockDiag4 M) = blockDiag4 (fun b ↦ w.eval (M b)) := by
  simp_rw [PhiWeight.eval_def]
  suffices h : ∀ l : List (ℝ × ℕ × ℝ),
      (l.map fun t ↦ t.1 • phiSeries t.2.1 (t.2.2 • blockDiag4 M)).sum =
      blockDiag4 (fun b ↦ (l.map fun t ↦ t.1 • phiSeries t.2.1 (t.2.2 • M b)).sum) by
    simpa only [Function.comp_def] using h w.terms
  intro l; induction l with
  | nil => ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩; by_cases hb : b₁ = b₂ <;> simp [blockDiag4, hb]
  | cons t ts ih =>
    have hsm : t.2.2 • blockDiag4 M = blockDiag4 (fun b ↦ t.2.2 • M b) := by
      ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩; by_cases hb : b₁ = b₂ <;> simp [blockDiag4, hb]
    simp only [List.map_cons, List.sum_cons, hsm, blockDiag4_phiSeries, ih]
    ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩; by_cases hb : b₁ = b₂ <;> simp [blockDiag4, hb]

private def blockShiftE (r₁ r₂ r₃ : Fin 3) : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = 0 ∧ q.1 = 1 ∧ p.2 = r₁ ∧ q.2 = 0 then 1
    else if p.1 = 1 ∧ q.1 = 2 ∧ p.2 = r₂ ∧ q.2 = 0 then 1
    else if p.1 = 2 ∧ q.1 = 3 ∧ p.2 = r₃ ∧ q.2 = 0 then 1 else 0

private theorem blockDiag4_shift_mul (w : PhiWeight) (r₁ r₂ r₃ : Fin 3)
    (Y : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ) (q : Fin 4 × Fin 3) :
    let Z := blockDiag4 diagNilp3; let J := blockShiftE r₁ r₂ r₃
    (w.eval Z * J * Y) (0, 0) q = w.eval nilp3 0 r₁ * Y (1, 0) q ∧
      (w.eval Z * J * Y) (1, 0) q = w.eval nilp3 0 r₂ * Y (2, 0) q ∧
      (w.eval Z * J * Y) (2, 0) q = w.eval nilp3 0 r₃ * Y (3, 0) q := by
  have hbm (M : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 4) (r : Fin 3) :
      (blockDiag4 M * (blockShiftE r₁ r₂ r₃ * Y)) (b, r) q =
      ∑ c : Fin 3, M b r c * (blockShiftE r₁ r₂ r₃ * Y) (b, c) q := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · exact Finset.sum_congr rfl fun c _ ↦ by simp [blockDiag4]
    · intro b' _ hb'; exact Finset.sum_eq_zero fun c _ ↦ by simp [blockDiag4, hb'.symm]
    · simp
  have hsh (c : Fin 3) :
      (blockShiftE r₁ r₂ r₃ * Y) (0, c) q = (if c = r₁ then Y (1, 0) q else 0) ∧
        (blockShiftE r₁ r₂ r₃ * Y) (1, c) q = (if c = r₂ then Y (2, 0) q else 0) ∧
        (blockShiftE r₁ r₂ r₃ * Y) (2, c) q = (if c = r₃ then Y (3, 0) q else 0) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
       simp [blockShiftE, Fin.sum_univ_three])
  refine ⟨?_, ?_, ?_⟩ <;> rw [blockDiag4_phiWeight_eval, Matrix.mul_assoc, hbm]
  · simp_rw [(hsh _).1]; rw [Finset.sum_eq_single r₁ (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp only [↓reduceIte]; rfl
  · simp_rw [(hsh _).2.1]; rw [Finset.sum_eq_single r₂ (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp only [↓reduceIte]; rfl
  · simp_rw [(hsh _).2.2]; rw [Finset.sum_eq_single r₃ (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp only [↓reduceIte]; rfl

private theorem blockDiag4_cond11_entry (T : ExpRKTableau 9) (r₁ r₂ r₃ : Fin 3) (i : Fin 9) :
    let Z := blockDiag4 diagNilp3; let J := blockShiftE r₁ r₂ r₃
    ((T.b i).eval Z * J * (∑ j : Fin 9, if (j : ℕ) < (i : ℕ) then (T.a i j).eval Z * J *
      (∑ k : Fin 9, if (k : ℕ) < (j : ℕ) then
        (T.a j k).eval Z * J * (T.psiStage 2 k).eval Z else 0) else 0)) (0, 0) (3, 0) =
    (T.b i).eval nilp3 0 r₁ * ∑ j : Fin 9, (if (j : ℕ) < (i : ℕ) then
      (T.a i j).eval nilp3 0 r₂ * ∑ k : Fin 9, (if (k : ℕ) < (j : ℕ) then
        (T.a j k).eval nilp3 0 r₃ * (T.psiStage 2 k).eval (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
      else 0) else 0) := by
  intro Z J; rw [(blockDiag4_shift_mul (T.b i) r₁ r₂ r₃ _ _).1, Matrix.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs
  · rw [(blockDiag4_shift_mul (T.a i j) r₁ r₂ r₃ _ _).2.1, Matrix.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs
    · rw [(blockDiag4_shift_mul (T.a j k) r₁ r₂ r₃ _ _).2.2, blockDiag4_phiWeight_eval]
      simp only [blockDiag4, Matrix.of_apply, ↓reduceIte]; rfl
    · rfl
  · rfl

private theorem sum_lt3_fin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) (h0 : f 0 = 0) :
    (∑ k : Fin 9, if (k : ℕ) < ((3 : Fin 9) : ℕ) then f k else 0) = f 1 + f 2 := by
  rw [sum_univ_nine]; simp [h0]
private theorem sum_lt6_fin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M)
    (h0 : f 0 = 0) (h1 : f 1 = 0) (h2 : f 2 = 0) :
    (∑ k : Fin 9, if (k : ℕ) < ((6 : Fin 9) : ℕ) then f k else 0) = f 3 + f 4 + f 5 := by
  rw [sum_univ_nine]; simp [h0, h1, h2]
private theorem sum_ge6_fin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M)
    (h : ∀ i : Fin 9, (i : ℕ) < 6 → f i = 0) : (∑ i : Fin 9, f i) = f 6 + f 7 + f 8 := by
  rw [sum_univ_nine]; simp [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide)]

/-- **§4.2(b) $s = 9$ parallel-stage impossibility**: No 9-stage explicit exponential Runge–Kutta
method satisfying `Cond1`, `Cond2`, `Cond4`, semantic weight vanishing `b_i(Z) = 0` (`i < 6`),
and the §4.2(b) semantic stage-defect and sparsity relations at stages `3` and `6` (in every
complete normed `ℝ`-algebra) can also satisfy strong `Cond11`. -/
theorem no_expRK5s9_parallel_strong_cond11 {T : ExpRKTableau 9} (hExp : T.IsExplicit)
    (hc1 : T.c 1 ≠ 0) (hc2 : T.c 2 ≠ 0) (hc3 : T.c 3 ≠ 0)
    (hb : ∀ i : Fin 9, (i : ℕ) < 6 →
      ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
        (T.b i).eval Z = 0)
    (h1 : Cond1.{0} T) (h2 : Cond2.{0} T) (h4 : Cond4.{0} T)
    (hpsi6 : ∀ m : ℕ, m = 2 ∨ m = 3 ∨ m = 4 →
      ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
        (T.psiStage m 6).eval Z = 0)
    (ha6 : ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
      (T.a 6 1).eval Z = 0 ∧ (T.a 6 2).eval Z = 0)
    (hpsi3 : ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
      (T.psiStage 2 3).eval Z = 0 ∧ (T.psiStage 3 3).eval Z = 0) :
    ¬ Cond11.{0} T := by
  intro h11
  have hc0 : T.c 0 = 0 := hExp.2 (by decide)
  let Z : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ := blockDiag4 diagNilp3
  let idx6 : Fin 3 → Fin 9 | 0 => 6 | 1 => 7 | 2 => 8
  let idx3 : Fin 3 → Fin 9 | 0 => 3 | 1 => 4 | 2 => 5
  let Y (r₂ r₃ : Fin 3) : Fin 3 → ℝ := fun q ↦
    ∑ j : Fin 9, if (j : ℕ) < (idx6 q : ℕ) then (T.a (idx6 q) j).eval nilp3 0 r₂ *
      ∑ k : Fin 9, (if (k : ℕ) < (j : ℕ) then
        (T.a j k).eval nilp3 0 r₃ * (T.psiStage 2 k).eval (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
      else 0) else 0
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r₁ q ↦ (T.b (idx6 q)).eval nilp3 0 r₁
  have hbZ (i : Fin 9) (hi : (i : ℕ) < 6) : (T.b i).eval Z = 0 :=
    open scoped Matrix.Norms.Operator in hb i hi Z
  have hbN (i : Fin 9) (hi : (i : ℕ) < 6) : (T.b i).eval nilp3 = 0 :=
    open scoped Matrix.Norms.Operator in hb i hi nilp3
  have ha6N : (T.a 6 1).eval nilp3 = 0 ∧ (T.a 6 2).eval nilp3 = 0 :=
    open scoped Matrix.Norms.Operator in ha6 nilp3
  have hCond11 (r₁ r₂ r₃ : Fin 3) : Matrix.mulVec B (Y r₂ r₃) r₁ = 0 := by
    let J := blockShiftE r₁ r₂ r₃
    have hM_raw : ∑ i : Fin 9, (T.b i).eval Z * J *
        (∑ j : Fin 9, if (j : ℕ) < (i : ℕ) then (T.a i j).eval Z * J *
          (∑ k : Fin 9, if (k : ℕ) < (j : ℕ) then
            (T.a j k).eval Z * J * (T.psiStage 2 k).eval Z else 0) else 0) = 0 :=
      open scoped Matrix.Norms.Operator in h11 Z J
    have hM :=
      congrArg (fun M : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ ↦ M (0, 0) (3, 0)) hM_raw
    rw [Matrix.sum_apply, Matrix.zero_apply, sum_ge6_fin9 _ fun i hi ↦ by simp [hbZ i hi],
      blockDiag4_cond11_entry T r₁ r₂ r₃ 6, blockDiag4_cond11_entry T r₁ r₂ r₃ 7,
      blockDiag4_cond11_entry T r₁ r₂ r₃ 8] at hM
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp only [B, Y, idx6, Matrix.of_apply]; exact hM
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun q m ↦
    T.c (idx6 q) ^ ((m : ℕ) + 1) / (((m : ℕ) + 1).factorial : ℝ)
  have hBV : B * V = phiMomentsMat := by
    ext r₁ m
    have hm : (T.psi ((m : ℕ) + 2)).eval nilp3 = 0 := by
      fin_cases m
      · exact open scoped Matrix.Norms.Operator in h1 nilp3
      · exact open scoped Matrix.Norms.Operator in h2 nilp3
      · exact open scoped Matrix.Norms.Operator in h4 nilp3
    have h0r := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 r₁) hm
    rw [ExpRKTableau.psi_eval, Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero,
      Matrix.sum_apply, sum_ge6_fin9 _ fun i hi ↦ by simp [hbN i hi]] at h0r
    have hp : phiSeries ((m : ℕ) + 2) nilp3 0 r₁ = phiMomentsMat r₁ m := by
      simpa [one_smul, phiMomentsMat_def, add_comm] using
        phiSeries_smul_nilp3_zero_row ((m : ℕ) + 2) 1 r₁
    rw [hp] at h0r; fin_cases m <;>
      · simp [Matrix.mul_apply, Fin.sum_univ_three, B, V, idx6] at h0r ⊢; linarith [h0r]
  have hBVdet : B.det * V.det ≠ 0 := by
    rw [← Matrix.det_mul, hBV]; exact phiMomentsMat_det_ne_zero
  have hc6 : T.c 6 ≠ 0 := fun hc0' ↦ (right_ne_zero_of_mul hBVdet)
    (Matrix.det_eq_zero_of_row_eq_zero 0 fun m ↦ by simp [V, idx6, hc0'])
  have hY6 (r₂ r₃ : Fin 3) : Y r₂ r₃ 0 = 0 := congrFun
    (mulVec_eq_zero_of_det_ne_zero (left_ne_zero_of_mul hBVdet)
      (funext fun r₁ ↦ hCond11 r₁ r₂ r₃)) 0
  let X (r₃ : Fin 3) : Fin 3 → ℝ := fun j ↦
    ∑ k : Fin 9, if (k : ℕ) < (idx3 j : ℕ) then
      (T.a (idx3 j) k).eval nilp3 0 r₃ *
        (T.psiStage 2 k).eval (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 else 0
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r₂ j ↦ (T.a 6 (idx3 j)).eval nilp3 0 r₂
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j m ↦
    T.c (idx3 j) ^ ((m : ℕ) + 1) / (((m : ℕ) + 1).factorial : ℝ)
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r₂ m ↦
    T.c 6 ^ ((m : ℕ) + 2) * (T.c 6 ^ (r₂ : ℕ) * phiMomentsMat r₂ m)
  have hAW : A * W = R := by
    ext r₂ m
    have hm : (T.psiStage ((m : ℕ) + 2) 6).eval nilp3 = 0 := by
      have hm_mem : (m : ℕ) + 2 = 2 ∨ (m : ℕ) + 2 = 3 ∨ (m : ℕ) + 2 = 4 := by
        fin_cases m <;> simp
      exact open scoped Matrix.Norms.Operator in hpsi6 ((m : ℕ) + 2) hm_mem nilp3
    rw [ExpRKTableau.psiStage_eval,
      sum_lt6_fin9 _ (by simp [hc0]) (by simp [ha6N.1]) (by simp [ha6N.2])] at hm
    have h0r := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 r₂) hm
    rw [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero, Matrix.smul_apply, smul_eq_mul] at h0r
    have hp : phiSeries ((m : ℕ) + 2) (T.c 6 • nilp3) 0 r₂ =
        T.c 6 ^ (r₂ : ℕ) * phiMomentsMat r₂ m := by
      simpa [phiMomentsMat_def, add_comm, div_eq_mul_inv] using
        phiSeries_smul_nilp3_zero_row ((m : ℕ) + 2) (T.c 6) r₂
    rw [hp] at h0r; fin_cases m <;>
      · simp [Matrix.mul_apply, Fin.sum_univ_three, A, W, R, idx3] at h0r ⊢; linarith [h0r]
  have hRdet : R.det ≠ 0 := by
    have hR : R = Matrix.diagonal (fun r₂ : Fin 3 ↦ T.c 6 ^ (r₂ : ℕ)) * phiMomentsMat *
        Matrix.diagonal (fun m : Fin 3 ↦ T.c 6 ^ ((m : ℕ) + 2)) := by
      ext r₂ m; simp [R, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
    rw [hR, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hc6)
      phiMomentsMat_det_ne_zero) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hc6)
  have hX0 (r₃ : Fin 3) : X r₃ = 0 := mulVec_eq_zero_of_det_ne_zero
    (left_ne_zero_of_mul (by rw [← Matrix.det_mul, hAW]; exact hRdet))
    (by
      ext r₂; have h6 := hY6 r₂ r₃; dsimp only [Y, idx6] at h6
      rw [sum_lt6_fin9 _ (by simp) (by simp [ha6N.1]) (by simp [ha6N.2])] at h6
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      dsimp only [A, X, idx3, Matrix.of_apply, Pi.zero_apply]; exact h6)
  have hX3 (r₃ : Fin 3) :
      (T.a 3 1).eval nilp3 0 r₃ * (T.psiStage 2 1).eval (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 +
      (T.a 3 2).eval nilp3 0 r₃ *
        (T.psiStage 2 2).eval (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 0 := by
    have hXr := congrFun (hX0 r₃) 0; dsimp only [X, idx3, Pi.zero_apply] at hXr
    rw [sum_lt3_fin9 _ (by
      rw [show (0 : Fin 9) = ⟨0, by decide⟩ from rfl,
        ExpRKTableau.psiStage_eval_zero hExp (by decide) (by decide)]
      simp)] at hXr
    exact hXr
  let p₁ : ℝ := (T.psiStage 2 1).eval (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
  let p₂ : ℝ := (T.psiStage 2 2).eval (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
  have hp1_val : p₁ = -(T.c 1 ^ 2 / 2) := by
    have hsum : (∑ k : Fin 9, if (k : ℕ) < ((1 : Fin 9) : ℕ) then
        (T.c k ^ (2 - 1) / ((2 - 1).factorial : ℝ)) •
          (T.a 1 k).eval (0 : Matrix (Fin 3) (Fin 3) ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        split_ifs with hk
        · rw [show k = 0 from Fin.ext (by omega), hc0]; simp
        · rfl
    have hp2 : phiSeries 2 (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = (2 : ℝ)⁻¹ := by
      simp [Nat.factorial]
    dsimp only [p₁]
    rw [ExpRKTableau.psiStage_eval, hsum, zero_sub, smul_zero, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, hp2]; ring
  have heq3 (m : ℕ) (hm1 : 2 ≤ m) (hm : (T.psiStage m 3).eval nilp3 = 0) (r₃ : Fin 3) :
      (T.c 1 ^ (m - 1) / ((m - 1).factorial : ℝ)) * (T.a 3 1).eval nilp3 0 r₃ +
        (T.c 2 ^ (m - 1) / ((m - 1).factorial : ℝ)) * (T.a 3 2).eval nilp3 0 r₃ =
      T.c 3 ^ m * phiSeries m (T.c 3 • nilp3) 0 r₃ := by
    rw [ExpRKTableau.psiStage_eval,
      sum_lt3_fin9 _ (by simp [hc0, Nat.sub_ne_zero_of_lt hm1])] at hm
    have h0r := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 r₃) hm
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, sub_eq_zero] at h0r
    exact h0r
  have heq3_2 r₃ := by
    simpa [Nat.factorial] using
      heq3 2 (by omega) (open scoped Matrix.Norms.Operator in (hpsi3 nilp3).1) r₃
  have heq3_3 r₃ := by
    simpa [Nat.factorial] using
      heq3 3 (by omega) (open scoped Matrix.Norms.Operator in (hpsi3 nilp3).2) r₃
  by_cases hc12 : T.c 1 = T.c 2
  · have hlin (r₃ : Fin 3) : (-(T.c 1 * T.c 3 ^ 2 / 2)) * phiSeries 2 (T.c 3 • nilp3) 0 r₃ +
        (T.c 3 ^ 3) * phiSeries 3 (T.c 3 • nilp3) 0 r₃ = 0 := by
      have h2r := heq3_2 r₃; have h3r := heq3_3 r₃; rw [← hc12] at h2r h3r
      linear_combination (T.c 1 / 2) * h2r - h3r
    exact absurd (phi23_linIndep_nilp3_entries hc3 (hlin 0) (hlin 1)).2 (pow_ne_zero 3 hc3)
  · have hlin (r₃ : Fin 3) :
        ((p₁ * T.c 2 ^ 2 - p₂ * T.c 1 ^ 2) * T.c 3 ^ 2) * phiSeries 2 (T.c 3 • nilp3) 0 r₃ +
          (2 * (p₂ * T.c 1 - p₁ * T.c 2) * T.c 3 ^ 3) * phiSeries 3 (T.c 3 • nilp3) 0 r₃ = 0 := by
      have h2r := heq3_2 r₃; have h3r := heq3_3 r₃; have hXr := hX3 r₃
      calc _ = (p₁ * T.c 2 ^ 2 - p₂ * T.c 1 ^ 2) * (T.c 1 * (T.a 3 1).eval nilp3 0 r₃ +
              T.c 2 * (T.a 3 2).eval nilp3 0 r₃) +
            2 * (p₂ * T.c 1 - p₁ * T.c 2) * ((T.c 1 ^ 2 / 2) * (T.a 3 1).eval nilp3 0 r₃ +
              (T.c 2 ^ 2 / 2) * (T.a 3 2).eval nilp3 0 r₃) := by rw [h2r, h3r]; ring
        _ = T.c 1 * T.c 2 * (T.c 2 - T.c 1) *
            ((T.a 3 1).eval nilp3 0 r₃ * p₁ + (T.a 3 2).eval nilp3 0 r₃ * p₂) := by ring
        _ = 0 := by rw [hXr, mul_zero]
    obtain ⟨hα, hβ⟩ := phi23_linIndep_nilp3_entries hc3 (hlin 0) (hlin 1)
    have hα' : p₁ * T.c 2 ^ 2 - p₂ * T.c 1 ^ 2 = 0 :=
      (mul_eq_zero.mp hα).resolve_right (pow_ne_zero 2 hc3)
    have hβ' : p₂ * T.c 1 - p₁ * T.c 2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hβ).resolve_right (pow_ne_zero 3 hc3))).resolve_left
        (by norm_num)
    have hprod : p₁ * T.c 2 * (T.c 2 - T.c 1) = 0 := by linear_combination hα' + T.c 1 * hβ'
    exact hc12 ((sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (by rw [hp1_val]; simp [hc1]) hc2))).symm)

private noncomputable def expRK5s9Witness : ExpRKTableau 9 where
  c := ![0, 1 / 2, 1 / 3, 1 / 2, 1 / 3, 1 / 4, 1 / 2, 1 / 3, 1 / 4]
  a := fun i j ↦ match (i : ℕ), (j : ℕ) with
    | 3, 1 => PhiWeight.phi (-1) 2 (1 / 2) + PhiWeight.phi 3 3 (1 / 2)
    | 3, 2 => PhiWeight.phi (9 / 4) 2 (1 / 2) + PhiWeight.phi (-(9 / 2)) 3 (1 / 2)
    | 6, 3 => PhiWeight.phi 1 2 (1 / 2) + PhiWeight.phi (-7) 3 (1 / 2) +
        PhiWeight.phi 18 4 (1 / 2)
    | 6, 4 => PhiWeight.phi (-(27 / 4)) 2 (1 / 2) + PhiWeight.phi (81 / 2) 3 (1 / 2) +
        PhiWeight.phi (-81) 4 (1 / 2)
    | 6, 5 => PhiWeight.phi 8 2 (1 / 2) + PhiWeight.phi (-40) 3 (1 / 2) +
        PhiWeight.phi 72 4 (1 / 2)
    | _, _ => 0
  b := ![0, 0, 0, 0, 0, 0,
    PhiWeight.phi 4 2 1 + PhiWeight.phi (-56) 3 1 + PhiWeight.phi 288 4 1,
    PhiWeight.phi (-27) 2 1 + PhiWeight.phi 324 3 1 + PhiWeight.phi (-1296) 4 1,
    PhiWeight.phi 32 2 1 + PhiWeight.phi (-320) 3 1 + PhiWeight.phi 1152 4 1]

/-- Joint non-vacuity of all hypotheses of `no_expRK5s9_parallel_strong_cond11` (together with
`HasNonnegScales` and `HasUnitNodes`) on an explicit 9-stage tableau. -/
theorem no_expRK5s9_parallel_strong_cond11_hypotheses_nonvacuous :
    ∃ T : ExpRKTableau 9,
      T.IsExplicit ∧ T.HasNonnegScales ∧ T.HasUnitNodes ∧
      T.c 1 ≠ 0 ∧ T.c 2 ≠ 0 ∧ T.c 3 ≠ 0 ∧
      (∀ i : Fin 9, (i : ℕ) < 6 →
        ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
          (T.b i).eval Z = 0) ∧
      Cond1.{0} T ∧ Cond2.{0} T ∧ Cond4.{0} T ∧
      (∀ m : ℕ, m = 2 ∨ m = 3 ∨ m = 4 →
        ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
          (T.psiStage m 6).eval Z = 0) ∧
      (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
        (T.a 6 1).eval Z = 0 ∧ (T.a 6 2).eval Z = 0) ∧
      (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
        (T.psiStage 2 3).eval Z = 0 ∧ (T.psiStage 3 3).eval Z = 0) := by
  refine ⟨expRK5s9Witness, ?_, ?_, ?_, by norm_num [expRK5s9Witness],
    by norm_num [expRK5s9Witness], by norm_num [expRK5s9Witness], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j hij ↦ ?_, fun _ ↦ rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [expRK5s9Witness]
  · refine ExpRKTableau.hasNonnegScales_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [expRK5s9Witness]
    · fin_cases i <;> simp [expRK5s9Witness]
  · rw [ExpRKTableau.hasUnitNodes_iff]
    intro i; fin_cases i <;> simp [expRK5s9Witness] <;> norm_num
  · intro i hi _ _ _ _ Z
    fin_cases i <;> simp_all [expRK5s9Witness]
  · intro _ _ _ _ Z
    rw [ExpRKTableau.psi_eval, sum_univ_nine]
    simp only [expRK5s9Witness, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PhiWeight.eval_zero, PhiWeight.eval_add, PhiWeight.eval_phi, smul_zero, zero_add, add_zero,
      one_smul, Nat.factorial, Nat.reduceSub, pow_one, smul_add, smul_smul]
    module
  · intro _ _ _ _ Z
    rw [ExpRKTableau.psi_eval, sum_univ_nine]
    simp only [expRK5s9Witness, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PhiWeight.eval_zero, PhiWeight.eval_add, PhiWeight.eval_phi, smul_zero, zero_add, add_zero,
      one_smul, Nat.factorial, Nat.reduceSub, smul_add, smul_smul]
    module
  · intro _ _ _ _ Z
    rw [ExpRKTableau.psi_eval, sum_univ_nine]
    simp only [expRK5s9Witness, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PhiWeight.eval_zero, PhiWeight.eval_add, PhiWeight.eval_phi, smul_zero, zero_add, add_zero,
      one_smul, Nat.factorial, Nat.reduceSub, smul_add, smul_smul]
    module
  · intro m hm _ _ _ _ Z
    rcases hm with rfl | rfl | rfl <;>
      (rw [ExpRKTableau.psiStage_eval,
         sum_lt6_fin9 _ (by simp [expRK5s9Witness]) (by simp [expRK5s9Witness])
           (by simp [expRK5s9Witness])]
       simp [expRK5s9Witness, Nat.factorial, smul_smul]; module)
  · intro _ _ _ _ Z
    simp [expRK5s9Witness]
  · intro _ _ _ _ Z
    refine ⟨?_, ?_⟩ <;>
      (rw [ExpRKTableau.psiStage_eval, sum_lt3_fin9 _ (by simp [expRK5s9Witness])]
       simp [expRK5s9Witness, smul_smul]; module)

end Impossibility

end Papers.arxiv_2009_12714
