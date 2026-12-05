module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "Quantum Algorithm
   for Simulating Hamiltonian Dynamics with an Off-diagonal Series Expansion", arXiv:2006.02539,
   https://arxiv.org/abs/2006.02539, DOI: https://doi.org/10.22331/q-2021-04-08-426. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02539.StatePrep

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Truncated Off-Diagonal Evolution, Controlled Operations, and LCU Block-Encoding

This module formalizes Section 3.3 (intro, Section 3.3.2, Eq. (22)) and Appendix D
(`U_{χφ} = U_β† U_decomp U_β`) of Kalev & Hen (`arXiv:2006.02539`):

* Truncated off-diagonal series `Ũ_od` (Eq. (15)), spectral-norm truncation error bound, factorial
  inequality `q! ≥ (q / e)^q` (line 198), logarithmic truncation order
  `Q = O(log(T/ε) / log log(T/ε))` (Eq. (16)), and the Lambert-`W` threshold of Footnote 1.
* Controlled-unitary `U_C = U_{CP} U_{CΦ}` (Eqs. (19)–(21)), explicit factorization of `U_{CP}`
  into `Q` single-register controlled permutations (Fig. 2), phase-kickback conjugation
  `U_{CΦ} = U_{χφ}† (1 ⊗ U_ph†) U_{χφ}` with counterexample to the `-i` sign in lines 239/248,
  and reversible uncomputation `U_{χφ} = U_β† U_decomp U_β` (Appendix D).
* Exact LCU block-encoding identity `P₀ W P₀ = (1 / s) (|0⟩⟨0| ⊗ Ũ_od)` for
  `W = (B† ⊗ 1) U_C (B ⊗ 1)` (Eq. (22)).

## Main definitions

* `Papers.arxiv_2006_02539.PMRHamiltonian.truncOffDiagEvol`
* `Papers.arxiv_2006_02539.PMRHamiltonian.singleCtrlPermU`, `ctrlPermU`, `ctrlPhaseU`, `ctrlU`,
  `lcuWalkW`
* `Papers.arxiv_2006_02539.ancProj`

## Main results

* `PMRHamiltonian.l2_opNorm_offDiagEvol_sub_truncOffDiagEvol_le`
* `pow_div_exp_le_factorial`, `tail_le_of_log_div_log_log`, `existsUnique_lambertW_pos`,
  `lambertW_pos_bounds`, `tail_le_of_lambertW`
* `ctrlPhase_sign_counterexample`, `ctrlPhase_eq_conj_uPh_dagger`, `uChiPhi_eq_uncompute_uBeta`
* `PMRHamiltonian.lcuWalkW_block_encoding`
-/

public section

namespace Papers.arxiv_2006_02539

open Matrix Finset BigOperators PMRHamiltonian
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### Spectral-norm truncation error and factorial / logarithmic / Lambert-W bounds -/

/-- Any unitary matrix has spectral operator norm `≤ 1`. -/
theorem l2_opNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖U‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v, one_mul]

/-- Truncated off-diagonal evolution operator `Ũ_od = ∑_{q=0}^Q offDiagTerm H Δt q`
(Section 3.3, Eq. (15)). -/
noncomputable def PMRHamiltonian.truncOffDiagEvol {ι : Type*} [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q : ℕ) (Δt : ℝ) : Matrix ι ι ℂ :=
  ∑ q ∈ Finset.range (Q + 1), H.offDiagTerm Δt q

/-- Exact LCU form of the truncated off-diagonal evolution operator `Ũ_od` (Eq. (15)). -/
theorem PMRHamiltonian.truncOffDiagEvol_eq_lcu_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (H : PMRHamiltonian ι M) {Γ : Fin M → ℝ}
    (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i) (Q : ℕ) (Δt : ℝ) :
    H.truncOffDiagEvol Q Δt =
      ∑ k : Bool, ∑ q ∈ Finset.range (Q + 1), ∑ seq : Fin q → Fin M,
        (((gammaProd Γ seq * Δt ^ q) / (2 * (q.factorial : ℝ)) : ℝ) : ℂ) •
          H.lcuUnitary Γ Δt seq k := by
  unfold truncOffDiagEvol
  simp_rw [H.offDiagTerm_eq_lcu_sum hΓ Δt]
  rw [Finset.sum_comm]

/-- Spectral operator norm bound on the order-`q` off-diagonal term `offDiagTerm H Δt q`:
for `Δt ≥ 0`, `‖offDiagTerm H Δt q‖ ≤ (Γ Δt)^q / q!`. -/
theorem PMRHamiltonian.l2_opNorm_offDiagTerm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (H : PMRHamiltonian ι M) {Γ : Fin M → ℝ}
    (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i) {Δt : ℝ} (hΔt : 0 ≤ Δt) (q : ℕ) :
    ‖H.offDiagTerm Δt q‖ ≤ (gammaSum Γ * Δt) ^ q / (q.factorial : ℝ) := by
  have hΓ_nn : ∀ i, 0 ≤ Γ i := fun i ↦ (matrixMaxNorm_nonneg _).trans (hΓ i)
  have hgp_nn : ∀ seq : Fin q → Fin M, 0 ≤ gammaProd Γ seq := fun seq ↦ by
    rw [gammaProd_eq_prod]; exact Finset.prod_nonneg fun _ _ ↦ hΓ_nn _
  rw [H.offDiagTerm_eq_lcu_sum hΓ Δt q]
  calc
    ‖∑ k : Bool, ∑ seq : Fin q → Fin M,
        (((gammaProd Γ seq * Δt ^ q) / (2 * (q.factorial : ℝ)) : ℝ) : ℂ) •
          H.lcuUnitary Γ Δt seq k‖
      ≤ ∑ k : Bool, ∑ seq : Fin q → Fin M,
          ‖(((gammaProd Γ seq * Δt ^ q) / (2 * (q.factorial : ℝ)) : ℝ) : ℂ) •
            H.lcuUnitary Γ Δt seq k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _k : Bool, ∑ seq : Fin q → Fin M,
          (gammaProd Γ seq * Δt ^ q) / (2 * (q.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun seq _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (mul_nonneg (hgp_nn seq) (pow_nonneg hΔt q)) (by positivity))]
        exact mul_le_of_le_one_right
          (div_nonneg (mul_nonneg (hgp_nn seq) (pow_nonneg hΔt q)) (by positivity))
          (l2_opNorm_unitary_le_one (H.lcuUnitary_mem_unitaryGroup Γ Δt seq k))
    _ = ∑ seq : Fin q → Fin M, (gammaProd Γ seq * Δt ^ q) / (q.factorial : ℝ) := by
        rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun seq _ ↦ ?_
        ring
    _ = ((∑ seq : Fin q → Fin M, gammaProd Γ seq) * Δt ^ q) / (q.factorial : ℝ) := by
        rw [← Finset.sum_div, ← Finset.sum_mul]
    _ = (gammaSum Γ * Δt) ^ q / (q.factorial : ℝ) := by
        rw [sum_gammaProd, mul_pow]

/-- Spectral-norm truncation error bound (Section 3.3, lines 190–199):
`‖U_od(Δt) - Ũ_od(Q, Δt)‖ ≤ ∑'_{k : ℕ} (Γ Δt)^{k + Q + 1} / (k + Q + 1)!`. -/
theorem PMRHamiltonian.l2_opNorm_offDiagEvol_sub_truncOffDiagEvol_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : ℕ} (H : PMRHamiltonian ι M) {Γ : Fin M → ℝ}
    (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i) {Δt : ℝ} (hΔt : 0 ≤ Δt) (Q : ℕ) :
    ‖H.offDiagEvol Δt - H.truncOffDiagEvol Q Δt‖ ≤
      ∑' k : ℕ, (gammaSum Γ * Δt) ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ) := by
  have hnorm_sum : Summable fun q : ℕ ↦ ‖H.offDiagTerm Δt q‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun q ↦ H.l2_opNorm_offDiagTerm_le hΓ hΔt q)
      (Real.summable_pow_div_factorial _)
  have hmat_sum : Summable fun q : ℕ ↦ H.offDiagTerm Δt q := hnorm_sum.of_norm
  have hevol_eq : H.offDiagEvol Δt = ∑' q : ℕ, H.offDiagTerm Δt q := by
    ext y z
    have hcont : Continuous (fun B : Matrix ι ι ℂ ↦ B y z) :=
      (continuous_apply z).comp (continuous_apply y)
    have heval := hmat_sum.hasSum.map
      (AddMonoidHom.mk' (fun B : Matrix ι ι ℂ ↦ B y z) (fun _ _ ↦ rfl)) hcont
    rw [H.offDiagEvol_apply]
    exact heval.tsum_eq
  have hsub : H.offDiagEvol Δt - H.truncOffDiagEvol Q Δt =
      ∑' k : ℕ, H.offDiagTerm Δt (k + (Q + 1)) := by
    rw [hevol_eq, truncOffDiagEvol, ← hmat_sum.sum_add_tsum_nat_add (Q + 1)]
    abel
  rw [hsub]
  have htail_norm : Summable fun k : ℕ ↦ ‖H.offDiagTerm Δt (k + (Q + 1))‖ :=
    hnorm_sum.comp_injective (add_left_injective (Q + 1))
  have htail_bound : Summable fun k : ℕ ↦
      (gammaSum Γ * Δt) ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ) :=
    (Real.summable_pow_div_factorial _).comp_injective (add_left_injective (Q + 1))
  exact (norm_tsum_le_tsum_norm htail_norm).trans
    (htail_norm.tsum_le_tsum (fun k ↦ H.l2_opNorm_offDiagTerm_le hΓ hΔt (k + (Q + 1))) htail_bound)

/-- Factorial lower bound `q! ≥ (q / e)^q` (Section 3.3, line 198). -/
theorem pow_div_exp_le_factorial (q : ℕ) :
    ((q : ℝ) / Real.exp 1) ^ q ≤ (q.factorial : ℝ) := by
  have hterm : (q : ℝ) ^ q / (q.factorial : ℝ) ≤ Real.exp (q : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg q) (q + 1)
    have hmem : q ∈ Finset.range (q + 1) := Finset.mem_range.mpr (Nat.lt_succ_self q)
    exact (Finset.single_le_sum (f := fun i : ℕ ↦ (q : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) hmem).trans hsum
  have hexp_eq : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq] at hterm
  have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ q := pow_pos (Real.exp_pos 1) q
  rw [div_pow, div_le_iff₀ hexp_pos]
  rwa [div_le_iff₀ hfac_pos, mul_comm] at hterm

/-- Explicit exponential-series tail bound for `0 ≤ x ≤ ln 2` (Section 3.3, lines 195–198):
`∑_{k=0}^∞ x^{k + Q + 1} / (k + Q + 1)! ≤ 2 · (e x / (Q + 1))^{Q + 1}`. -/
theorem tsum_pow_div_factorial_tail_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.log 2) (Q : ℕ) :
    (∑' k : ℕ, x ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ)) ≤
      2 * (Real.exp 1 * x / (Q + 1 : ℝ)) ^ (Q + 1) := by
  have htsum_le :
      (∑' k : ℕ, x ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ)) ≤
        (x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) * ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial x).comp_injective (add_left_injective (Q + 1)))
      ((Real.summable_pow_div_factorial x).mul_left _)
    rw [pow_add]
    have hfac_le : ((k.factorial : ℝ) * ((Q + 1).factorial : ℝ)) ≤
        ((k + (Q + 1)).factorial : ℝ) := by
      have hnat : k.factorial * (Q + 1).factorial ≤ (k + (Q + 1)).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k (Q + 1))
        rw [Nat.add_sub_cancel_left] at hch
        have hpos : 1 ≤ (k + (Q + 1)).choose k := Nat.choose_pos (Nat.le_add_right k (Q + 1))
        calc
          k.factorial * (Q + 1).factorial
            = 1 * k.factorial * (Q + 1).factorial := by ring
          _ ≤ (k + (Q + 1)).choose k * k.factorial * (Q + 1).factorial :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpos)
          _ = (k + (Q + 1)).factorial := hch
      exact_mod_cast hnat
    have hprod_pos : (0 : ℝ) < (k.factorial : ℝ) * ((Q + 1).factorial : ℝ) := by positivity
    calc
      x ^ k * x ^ (Q + 1) / ((k + (Q + 1)).factorial : ℝ)
        ≤ x ^ k * x ^ (Q + 1) / ((k.factorial : ℝ) * ((Q + 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hx0 k) (pow_nonneg hx0 (Q + 1)))
            hprod_pos hfac_le
      _ = x ^ (Q + 1) / ((Q + 1).factorial : ℝ) * (x ^ k / (k.factorial : ℝ)) := by ring
  have hexp_series : (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hexp_le : Real.exp x ≤ 2 := by
    calc
      Real.exp x ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hx1
      _ = 2 := Real.exp_log (by norm_num)
  have hfac := pow_div_exp_le_factorial (Q + 1)
  have hQpos : (0 : ℝ) < (Q + 1 : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < ((Q + 1 : ℝ) / Real.exp 1) ^ (Q + 1) := by positivity
  have hmain : x ^ (Q + 1) / ((Q + 1).factorial : ℝ) ≤
      (Real.exp 1 * x / (Q + 1 : ℝ)) ^ (Q + 1) := by
    calc
      x ^ (Q + 1) / ((Q + 1).factorial : ℝ)
        ≤ x ^ (Q + 1) / (((Q + 1 : ℝ) / Real.exp 1) ^ (Q + 1)) := by
          refine div_le_div_of_nonneg_left (pow_nonneg hx0 (Q + 1)) hpow_pos ?_
          simpa using hfac
      _ = (Real.exp 1 * x / (Q + 1 : ℝ)) ^ (Q + 1) := by
          rw [div_pow, div_pow, div_div_eq_mul_div, mul_pow, mul_comm (x ^ (Q + 1))]
  calc
    (∑' k : ℕ, x ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ))
      ≤ (x ^ (Q + 1) / ((Q + 1).factorial : ℝ)) * Real.exp x := by rwa [hexp_series] at htsum_le
    _ ≤ (Real.exp 1 * x / (Q + 1 : ℝ)) ^ (Q + 1) * 2 :=
        mul_le_mul hmain hexp_le (Real.exp_nonneg x) (by positivity)
    _ = 2 * (Real.exp 1 * x / (Q + 1 : ℝ)) ^ (Q + 1) := mul_comm _ _

/-- Elementary bound `Real.log u < u / 2` for all `u > 0`. -/
private theorem log_lt_half_self {u : ℝ} (hu : 0 < u) : Real.log u < u / 2 := by
  have h1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have h2 : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 : Real.log u = Real.log (u / 2) + Real.log 2 := by
    rw [Real.log_div (ne_of_gt hu) (by norm_num)]; ring
  linarith

/-- Elementary numerical bound `e · ln 2 ≤ 2`. -/
private theorem exp_one_mul_log_two_le_two : Real.exp 1 * Real.log 2 ≤ 2 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlog2 : Real.log 2 < 0.7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.7 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  nlinarith [Real.exp_pos 1, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

/-- Logarithmic truncation order `Q = O(log(1/η) / log log(1/η))` (Section 3.3, Eq. (16)):
for `η > 0` with `Real.log (2 / η) ≥ e^2`, taking
`Q + 1 ≥ 4 · log(2/η) / log(log(2/η))` makes the `ln 2` exponential tail `≤ η`. -/
theorem tail_le_of_log_div_log_log {η : ℝ} (hη : 0 < η) (hL : Real.exp 2 ≤ Real.log (2 / η))
    {Q : ℕ} (hQ : 4 * Real.log (2 / η) / Real.log (Real.log (2 / η)) ≤ (Q + 1 : ℝ)) :
    (∑' k : ℕ, (Real.log 2) ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ)) ≤ η := by
  set L : ℝ := Real.log (2 / η)
  set m : ℝ := (Q + 1 : ℝ)
  set c : ℝ := Real.exp 1 * Real.log 2
  have hc_pos : 0 < c := mul_pos (Real.exp_pos 1) (Real.log_pos (by norm_num))
  have hc_le : c ≤ 2 := exp_one_mul_log_two_le_two
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL
  have hlogL_ge : 2 ≤ Real.log L := by
    calc
      (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 2) hL
  have hlogL_pos : 0 < Real.log L := by linarith
  have hm_ge : 2 * L / Real.log L ≤ m / c := by
    have h1 : 4 * L / Real.log L / 2 ≤ m / 2 := div_le_div_of_nonneg_right hQ (by norm_num)
    have h2 : m / 2 ≤ m / c := div_le_div_of_nonneg_left (by positivity) hc_pos hc_le
    linarith [show 4 * L / Real.log L / 2 = 2 * L / Real.log L by ring]
  have hlog_ratio : Real.log L / 2 ≤ Real.log (m / c) := by
    have hpos1 : 0 < 2 * L / Real.log L := by positivity
    have hmon := Real.log_le_log hpos1 hm_ge
    have hlog_decomp : Real.log (2 * L / Real.log L) =
        Real.log 2 + Real.log L - Real.log (Real.log L) := by
      rw [Real.log_div (by positivity) (ne_of_gt hlogL_pos),
        Real.log_mul (by norm_num) (ne_of_gt hL_pos)]
    have hlt := log_lt_half_self hlogL_pos
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hprod : L ≤ m * Real.log (m / c) := by
    have h1 : (4 * L / Real.log L) * (Real.log L / 2) ≤ m * Real.log (m / c) :=
      mul_le_mul hQ hlog_ratio (by positivity) (by positivity)
    have h2 : (4 * L / Real.log L) * (Real.log L / 2) = 2 * L := by
      field_simp [ne_of_gt hlogL_pos]; ring
    linarith
  have hpow : 2 / η ≤ (m / c) ^ (Q + 1) := by
    have hm_c_pos : 0 < m / c := by positivity
    rw [← Real.exp_log (show (0 : ℝ) < 2 / η by positivity), ← Real.rpow_natCast,
      Real.rpow_def_of_pos hm_c_pos]
    exact Real.exp_le_exp.mpr (by simpa [m, mul_comm] using hprod)
  have hstep := tsum_pow_div_factorial_tail_le (Real.log_nonneg (by norm_num)) le_rfl Q
  refine hstep.trans ?_
  have hinv : (c / m) ^ (Q + 1) = ((m / c) ^ (Q + 1))⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [show Real.exp 1 * Real.log 2 / (Q + 1 : ℝ) = c / m from rfl, hinv]
  have hpos_p : 0 < (m / c) ^ (Q + 1) := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hpos_p]
  have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hη)
  have hcancel : η * (2 / η) = 2 := mul_div_cancel₀ 2 (ne_of_gt hη)
  linarith

/-- Existence and uniqueness of the positive principal Lambert-`W` root `w * e^w = y` for `y > 0`
(Section 3.3, Footnote 1). -/
theorem existsUnique_lambertW_pos {y : ℝ} (hy : 0 < y) :
    ∃! w : ℝ, 0 < w ∧ w * Real.exp w = y := by
  let f : ℝ → ℝ := fun w ↦ w * Real.exp w
  have hf_strict : StrictMonoOn f (Set.Ici 0) := by
    intro a ha b hb hab
    dsimp only [f]
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
    calc
      a * Real.exp a ≤ a * Real.exp b :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt hab)) ha0
      _ < b * Real.exp b := mul_lt_mul_of_pos_right hab (Real.exp_pos b)
  have hf_cont : ContinuousOn f (Set.Icc 0 y) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have h0 : f 0 = 0 := by simp [f]
  have hy_le : y ≤ f y := by
    dsimp only [f]
    exact le_mul_of_one_le_right (le_of_lt hy) (Real.one_le_exp (le_of_lt hy))
  have hmem : y ∈ Set.Icc (f 0) (f y) := ⟨by linarith, hy_le⟩
  obtain ⟨w, hwIcc, hfw⟩ := intermediate_value_Icc (le_of_lt hy) hf_cont hmem
  have hw_pos : 0 < w := by
    rcases eq_or_lt_of_le hwIcc.1 with rfl | hpos
    · simp [f] at hfw; linarith
    · exact hpos
  refine ⟨w, ⟨hw_pos, hfw⟩, ?_⟩
  intro w' ⟨hw'_pos, hfw'⟩
  exact hf_strict.injOn (le_of_lt hw'_pos) (le_of_lt hw_pos) (hfw'.trans hfw.symm)

/-- Asymptotic expansion of the positive Lambert-`W` function (Footnote 1):
for `x > e` and `w > 0` with `w * e^w = x`,
`log x - log(log x) ≤ w ≤ log x - log(log x) + 2 · log(log x) / log x`. -/
theorem lambertW_pos_bounds {x w : ℝ} (hx : Real.exp 1 < x) (hw : 0 < w)
    (heq : w * Real.exp w = x) :
    Real.log x - Real.log (Real.log x) ≤ w ∧
      w ≤ Real.log x - Real.log (Real.log x) + 2 * Real.log (Real.log x) / Real.log x := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
  set u : ℝ := Real.log x
  have hu_gt1 : 1 < u := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    exact Real.log_lt_log (Real.exp_pos 1) hx
  have hu_pos : 0 < u := by linarith
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu_gt1
  have hlogu_lt : Real.log u < u / 2 := log_lt_half_self hu_pos
  have hf_strict : StrictMonoOn (fun t : ℝ ↦ t * Real.exp t) (Set.Ici 0) := by
    intro a ha b _ hab
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt hab)) ha).trans_lt
      (mul_lt_mul_of_pos_right hab (Real.exp_pos b))
  have hexp_u : Real.exp u = x := Real.exp_log hx_pos
  have hexp_sub : Real.exp (u - Real.log u) = x / u := by
    rw [Real.exp_sub, hexp_u, Real.exp_log hu_pos]
  constructor
  · have ht1_nn : 0 ≤ u - Real.log u := by linarith
    have ht1_le : (u - Real.log u) * Real.exp (u - Real.log u) ≤ w * Real.exp w := by
      rw [hexp_sub, heq]
      have h1 : (u - Real.log u) * (x / u) = x - x * (Real.log u / u) := by
        field_simp [ne_of_gt hu_pos]
      rw [h1]
      have h2 : 0 ≤ x * (Real.log u / u) := by positivity
      linarith
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge ht1_le (hf_strict (le_of_lt hw) ht1_nn hlt)
  · set α : ℝ := Real.log u / u
    have hα_pos : 0 < α := by positivity
    have hα_lt : α < 1 / 2 := by
      dsimp only [α]
      rw [div_lt_iff₀ hu_pos]
      linarith
    set t2 : ℝ := u - Real.log u + 2 * α
    have ht2_nn : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht2_ge : w * Real.exp w ≤ t2 * Real.exp t2 := by
      rw [heq]
      have hexp2 : Real.exp t2 = (x / u) * Real.exp (2 * α) := by
        dsimp only [t2]
        rw [Real.exp_add, hexp_sub]
      rw [hexp2]
      have hlin : 1 + 2 * α ≤ Real.exp (2 * α) := by linarith [Real.add_one_le_exp (2 * α)]
      have hbase : u - Real.log u ≤ t2 := by dsimp only [t2]; linarith
      have hprod_ge : (u - Real.log u) * (x / u) * (1 + 2 * α) ≤
          t2 * ((x / u) * Real.exp (2 * α)) := by
        have h1 : (u - Real.log u) * (x / u) ≤ t2 * (x / u) :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
        have h2 : t2 * (x / u) * (1 + 2 * α) ≤ t2 * (x / u) * Real.exp (2 * α) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
        have h3 : (u - Real.log u) * (x / u) * (1 + 2 * α) ≤ t2 * (x / u) * (1 + 2 * α) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        linarith
      have hsimp : (u - Real.log u) * (x / u) * (1 + 2 * α) =
          x * (1 + α * (1 - 2 * α)) := by
        dsimp only [α]
        field_simp [ne_of_gt hu_pos]
        ring
      have hpos_extra : 0 < α * (1 - 2 * α) := mul_pos hα_pos (by linarith)
      nlinarith
    by_contra hlt
    push Not at hlt
    have hlt' : t2 < w := by
      dsimp only [t2, α]
      linarith [mul_div_assoc (2 : ℝ) (Real.log u) u]
    exact not_lt_of_ge ht2_ge (hf_strict ht2_nn (le_of_lt hw) hlt')

/-- Sharp Lambert-`W` truncation threshold (Section 3.3, Footnote 1):
if `w > 0` solves `w * e^w = log(2/η) / (e · ln 2)` and `Q + 1 ≥ log(2/η) / w`, then the
`ln 2` exponential tail is `≤ η`. -/
theorem tail_le_of_lambertW {η w : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hw : 0 < w)
    (heq : w * Real.exp w = Real.log (2 / η) / (Real.exp 1 * Real.log 2))
    {Q : ℕ} (hQ : Real.log (2 / η) / w ≤ (Q + 1 : ℝ)) :
    (∑' k : ℕ, (Real.log 2) ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ)) ≤ η := by
  set L : ℝ := Real.log (2 / η)
  set c : ℝ := Real.exp 1 * Real.log 2
  set m : ℝ := (Q + 1 : ℝ)
  have hc_pos : 0 < c := mul_pos (Real.exp_pos 1) (Real.log_pos (by norm_num))
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hη]; linarith)
  have hmc_ge : Real.exp w ≤ m / c := by
    have h1 : Real.exp w = L / (c * w) := by
      have hne : w ≠ 0 := ne_of_gt hw
      rw [eq_div_iff (mul_ne_zero (ne_of_gt hc_pos) hne)]
      have := congrArg (c * ·) heq
      rw [mul_div_cancel₀ _ (ne_of_gt hc_pos)] at this
      linarith
    rw [h1, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right hQ (le_of_lt hc_pos)
  have hlog_ge : w ≤ Real.log (m / c) := by
    rw [← Real.log_exp w]
    exact Real.log_le_log (Real.exp_pos w) hmc_ge
  have hprod : L ≤ m * Real.log (m / c) := by
    calc
      L = (L / w) * w := (div_mul_cancel₀ L (ne_of_gt hw)).symm
      _ ≤ m * Real.log (m / c) := mul_le_mul hQ hlog_ge (le_of_lt hw) (by positivity)
  have hpow : 2 / η ≤ (m / c) ^ (Q + 1) := by
    have hm_c_pos : 0 < m / c := by positivity
    rw [← Real.exp_log (show (0 : ℝ) < 2 / η by positivity), ← Real.rpow_natCast,
      Real.rpow_def_of_pos hm_c_pos]
    exact Real.exp_le_exp.mpr (by simpa [m, mul_comm] using hprod)
  refine (tsum_pow_div_factorial_tail_le (Real.log_nonneg (by norm_num)) le_rfl Q).trans ?_
  have hinv : (c / m) ^ (Q + 1) = ((m / c) ^ (Q + 1))⁻¹ := by rw [← inv_pow, inv_div]
  rw [show Real.exp 1 * Real.log 2 / (Q + 1 : ℝ) = c / m from rfl, hinv]
  have hpos_p : 0 < (m / c) ^ (Q + 1) := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hpos_p]
  have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hη)
  have hcancel : η * (2 / η) = 2 := mul_div_cancel₀ 2 (ne_of_gt hη)
  linarith


/-! ### Controlled-unitary `U_C = U_{CP} U_{CΦ}`, sign repair, and LCU block-encoding `W` -/

/-- Single-register controlled permutation `U_p` acting on register `j : Fin Q` and the system
(Section 3.3.2, Fig. 2): applies `P_i` when register `j` holds `i.succ`, and `I` when it holds
`0`. -/
noncomputable def PMRHamiltonian.singleCtrlPermU {ι : Type*} [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q : ℕ) (j : Fin Q) :
    Matrix (AncIdx Q M × ι) (AncIdx Q M × ι) ℂ :=
  fun p₁ p₂ ↦
    if p₁.1 = p₂.1 then
      match p₂.1.1 j with
      | ⟨0, _⟩ => if p₁.2 = p₂.2 then 1 else 0
      | ⟨i + 1, hi⟩ => H.permMatrix ⟨i, Nat.lt_of_succ_lt_succ hi⟩ p₁.2 p₂.2
    else 0

/-- Each `singleCtrlPermU` is unitary. -/
theorem PMRHamiltonian.singleCtrlPermU_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (H : PMRHamiltonian ι M) (Q : ℕ) (j : Fin Q) :
    H.singleCtrlPermU Q j ∈ Matrix.unitaryGroup (AncIdx Q M × ι) ℂ := by
  let σ : AncIdx Q M → Equiv.Perm ι := fun a ↦
    match a.1 j with
    | ⟨0, _⟩ => 1
    | ⟨i + 1, hi⟩ => H.perm ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  let τ : Equiv.Perm (AncIdx Q M × ι) :=
    { toFun := fun p ↦ (p.1, σ p.1 p.2)
      invFun := fun p ↦ (p.1, (σ p.1)⁻¹ p.2)
      left_inv := fun ⟨a, z⟩ ↦ by simp [Equiv.Perm.inv_def]
      right_inv := fun ⟨a, z⟩ ↦ by simp [Equiv.Perm.inv_def] }
  have heq : H.singleCtrlPermU Q j = τ⁻¹.permMatrix ℂ := by
    ext ⟨a₁, y⟩ ⟨a₂, z⟩
    have hperm : (τ⁻¹.permMatrix ℂ) (a₁, y) (a₂, z) =
        if (a₁, y) = τ (a₂, z) then 1 else 0 := by
      by_cases h : (a₁, y) = τ (a₂, z)
      · rw [h, Equiv.Perm.inv_def]; simp [Equiv.Perm.permMatrix]
      · have h' : τ.symm (a₁, y) ≠ (a₂, z) := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
        simp [Equiv.Perm.permMatrix, h, h']
    rw [hperm]
    unfold singleCtrlPermU
    by_cases ha : a₁ = a₂
    · subst ha
      have hτ : ((a₁, y) = τ (a₁, z)) ↔ y = σ a₁ z := by simp [τ]
      simp only [↓reduceIte, hτ]
      dsimp only [σ]
      have hmatch : ∀ v : Fin (M + 1),
          (match v with
            | ⟨0, _⟩ => if y = z then (1 : ℂ) else 0
            | ⟨i + 1, hi⟩ => H.permMatrix ⟨i, Nat.lt_of_succ_lt_succ hi⟩ y z) =
          if y = (match v with
            | ⟨0, _⟩ => (1 : Equiv.Perm ι)
            | ⟨i + 1, hi⟩ => H.perm ⟨i, Nat.lt_of_succ_lt_succ hi⟩) z then 1 else 0 := by
        rintro ⟨_ | i, hlt⟩
        · rfl
        · simp
      exact hmatch (a₁.1 j)
    · have hne : (a₁, y) ≠ τ (a₂, z) := fun h ↦ ha (congrArg Prod.fst h)
      simp [ha, hne]
  rw [heq, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Prefix product `U_{p, k-1} ⋯ U_{p, 0}` of the first `k` controlled permutations
(`0 ≤ k ≤ Q`). -/
noncomputable def PMRHamiltonian.ctrlPermPrefix {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q : ℕ) :
    ∀ k : ℕ, k ≤ Q → Matrix (AncIdx Q M × ι) (AncIdx Q M × ι) ℂ
  | 0, _ => 1
  | k + 1, hk => H.singleCtrlPermU Q ⟨k, hk⟩ * H.ctrlPermPrefix Q k (Nat.le_of_succ_le hk)

/-- Full controlled-permutation unitary `U_{CP} = U_{p, Q-1} ⋯ U_{p, 0}` (Section 3.3.2, Fig. 2). -/
noncomputable def PMRHamiltonian.ctrlPermU {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q : ℕ) : Matrix (AncIdx Q M × ι) (AncIdx Q M × ι) ℂ :=
  H.ctrlPermPrefix Q Q le_rfl

/-- `U_{CP}` is unitary. -/
theorem PMRHamiltonian.ctrlPermU_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (H : PMRHamiltonian ι M) (Q : ℕ) :
    H.ctrlPermU Q ∈ Matrix.unitaryGroup (AncIdx Q M × ι) ℂ := by
  have haux : ∀ (k : ℕ) (hk : k ≤ Q),
      H.ctrlPermPrefix Q k hk ∈ Matrix.unitaryGroup (AncIdx Q M × ι) ℂ := by
    intro k
    induction k with
    | zero => intro _; exact (Matrix.unitaryGroup _ ℂ).one_mem
    | succ k ih =>
      intro hk
      exact (Matrix.unitaryGroup _ ℂ).mul_mem (H.singleCtrlPermU_mem_unitaryGroup Q ⟨k, hk⟩)
        (ih (Nat.le_of_succ_le hk))
  exact haux Q le_rfl

/-- Action of `U_{CP}` on an encoded sequence: `U_{CP} |i_q⟩|k⟩|z⟩ = |i_q⟩|k⟩ P_{i_q}|z⟩`
(Section 3.3.2, Fig. 2). -/
theorem PMRHamiltonian.ctrlPermU_apply_encodeSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (H : PMRHamiltonian ι M) (Q : ℕ) {q : ℕ} (hq : q ≤ Q) (seq : Fin q → Fin M)
    (k : Bool) (a : AncIdx Q M) (y z : ι) :
    H.ctrlPermU Q (a, y) ((encodeSeq hq seq, k), z) =
      if a = (encodeSeq hq seq, k) then H.permSeqMatrix seq y z else 0 := by
  have hpref : ∀ (m : ℕ) (hm : m ≤ Q) (a : AncIdx Q M) (y z : ι),
      H.ctrlPermPrefix Q m hm (a, y) ((encodeSeq hq seq, k), z) =
        if a = (encodeSeq hq seq, k) then
          H.permSeqMatrix
            (fun j : Fin (min m q) ↦ seq ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right m q)⟩) y z
        else 0 := by
    intro m
    induction m with
    | zero =>
      intro _ a y z
      simp only [ctrlPermPrefix, Matrix.one_apply, Prod.mk.injEq, permSeqMatrix_apply]
      have h0 : H.permSeq
          (fun j : Fin (min 0 q) ↦ seq ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right 0 q)⟩) = 1 := by
        rw [H.permSeq_congr (Nat.zero_min q) _ Fin.elim0
          (fun j ↦ (Nat.not_lt_zero j.1 (lt_of_lt_of_le j.2 (Nat.min_le_left 0 q))).elim),
          permSeq_zero]
      by_cases ha : a = (encodeSeq hq seq, k)
      · subst ha; simp [h0]
      · simp [ha]
    | succ m ih =>
      intro hm a y z
      rw [ctrlPermPrefix, Matrix.mul_apply]
      simp_rw [ih (Nat.le_of_succ_le hm)]
      have hsingle_anc :
          ∑ p : AncIdx Q M × ι,
              H.singleCtrlPermU Q ⟨m, hm⟩ (a, y) p *
                (if p.1 = (encodeSeq hq seq, k) then
                  H.permSeqMatrix
                    (fun j : Fin (min m q) ↦ seq ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right m q)⟩)
                    p.2 z
                else 0) =
          if a = (encodeSeq hq seq, k) then
            ∑ w : ι,
              H.singleCtrlPermU Q ⟨m, hm⟩ ((encodeSeq hq seq, k), y) ((encodeSeq hq seq, k), w) *
                H.permSeqMatrix
                  (fun j : Fin (min m q) ↦ seq ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right m q)⟩)
                  w z
          else 0 := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (encodeSeq hq seq, k)]
        · by_cases ha : a = (encodeSeq hq seq, k)
          · subst ha; simp
          · rw [ite_eq_right ha]
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            simp [singleCtrlPermU, ha]
        · intro b _ hb
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          simp [hb]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hsingle_anc]
      by_cases ha : a = (encodeSeq hq seq, k)
      · subst ha
        simp only [↓reduceIte]
        set pseq : Fin (min m q) → Fin M :=
          fun j ↦ seq ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right m q)⟩
        rw [Finset.sum_eq_single (H.permSeq pseq z)]
        · simp only [permSeqMatrix_apply, ↓reduceIte, mul_one]
          unfold singleCtrlPermU
          simp only [↓reduceIte]
          by_cases hmq : m < q
          · have henc : encodeSeq hq seq ⟨m, hm⟩ = (seq ⟨m, hmq⟩).succ :=
              encodeSeq_apply_lt hq seq ⟨m, hm⟩ hmq
            have hmin1 : min (m + 1) q = m + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hmq)
            have hmin0 : min m q = m := Nat.min_eq_left (le_of_lt hmq)
            rw [henc]
            dsimp only [Fin.succ]
            rw [permMatrix_apply]
            have hperm_eq :
                H.permSeq (fun j : Fin (min (m + 1) q) ↦
                  seq ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right (m + 1) q)⟩) z =
                H.perm (seq ⟨m, hmq⟩) (H.permSeq pseq z) := by
              have hcast1 :
                  H.permSeq (fun j : Fin (min (m + 1) q) ↦
                    seq ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right (m + 1) q)⟩) =
                  H.permSeq (fun j : Fin (m + 1) ↦ seq ⟨j.1, by omega⟩) :=
                H.permSeq_congr hmin1 _ _ fun _ ↦ rfl
              have hcast0 :
                  H.permSeq pseq = H.permSeq (fun j : Fin m ↦ seq ⟨j.1, by omega⟩) :=
                H.permSeq_congr hmin0 _ _ fun _ ↦ rfl
              rw [hcast1, hcast0, permSeq_succ, Equiv.Perm.mul_apply]
              rfl
            rw [hperm_eq]
          · have henc : encodeSeq hq seq ⟨m, hm⟩ = 0 := encodeSeq_apply_ge hq seq ⟨m, hm⟩ hmq
            have hmin1 : min (m + 1) q = q := Nat.min_eq_right (by omega)
            have hmin0 : min m q = q := Nat.min_eq_right (by omega)
            rw [henc]
            change (if y = H.permSeq pseq z then 1 else 0) = _
            have hperm_eq :
                H.permSeq (fun j : Fin (min (m + 1) q) ↦
                  seq ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right (m + 1) q)⟩) =
                H.permSeq pseq := by
              have h1 :
                  H.permSeq (fun j : Fin (min (m + 1) q) ↦
                    seq ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right (m + 1) q)⟩) =
                  H.permSeq seq :=
                H.permSeq_congr hmin1 _ _ fun _ ↦ rfl
              have h2 : H.permSeq pseq = H.permSeq seq :=
                H.permSeq_congr hmin0 _ _ fun _ ↦ rfl
              exact h1.trans h2.symm
            rw [hperm_eq]
        · intro w _ hw; simp [permSeqMatrix_apply, hw]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · simp [ha]
  have hQ := hpref Q le_rfl a y z
  unfold ctrlPermU
  rw [hQ]
  have hmin : min Q q = q := Nat.min_eq_right hq
  have hseq_eq :
      H.permSeq (fun j : Fin (min Q q) ↦ seq ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right Q q)⟩) =
        H.permSeq seq :=
    H.permSeq_congr hmin _ _ fun _ ↦ rfl
  simp only [permSeqMatrix_apply, hseq_eq]

/-- Controlled-phase diagonal unitary `U_{CΦ}` mapping `|i_q⟩|k⟩|z⟩ ↦ |i_q⟩|k⟩ Φ_{i_q}^{(k)} |z⟩`
(Section 3.3.2, Eq. (21)). -/
noncomputable def PMRHamiltonian.ctrlPhaseU {ι : Type*} [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) :
    Matrix (AncIdx Q M × ι) (AncIdx Q M × ι) ℂ :=
  Matrix.diagonal fun p : AncIdx Q M × ι ↦
    if hx : IsValidSeq p.1.1 then
      Complex.exp (Complex.I *
        (H.lcuPhaseAngle Γ Δt (decodeSeq p.1.1 hx) p.1.2 p.2 : ℂ))
    else 1

/-- `U_{CΦ}` is unitary. -/
theorem PMRHamiltonian.ctrlPhaseU_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) :
    H.ctrlPhaseU Γ Q Δt ∈ Matrix.unitaryGroup (AncIdx Q M × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ctrlPhaseU,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with p
  by_cases hx : IsValidSeq p.1.1
  · simp only [Pi.star_apply, hx, ↓reduceDIte, Complex.star_def, ← Complex.exp_conj,
      ← Complex.exp_add]
    have h0 : ∀ θ : ℝ, Complex.I * (θ : ℂ) + starRingEnd ℂ (Complex.I * (θ : ℂ)) = 0 := fun θ ↦ by
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [h0, Complex.exp_zero]
  · simp [hx]

/-- Full controlled-unitary `U_C = U_{CP} U_{CΦ}` (Section 3.3.2, Eq. (19)). -/
noncomputable def PMRHamiltonian.ctrlU {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) :
    Matrix (AncIdx Q M × ι) (AncIdx Q M × ι) ℂ :=
  H.ctrlPermU Q * H.ctrlPhaseU Γ Q Δt

/-- `U_C` is unitary. -/
theorem PMRHamiltonian.ctrlU_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) :
    H.ctrlU Γ Q Δt ∈ Matrix.unitaryGroup (AncIdx Q M × ι) ℂ :=
  (Matrix.unitaryGroup _ ℂ).mul_mem (H.ctrlPermU_mem_unitaryGroup Q)
    (H.ctrlPhaseU_mem_unitaryGroup Γ Q Δt)

/-- Exact action of `U_C` on an encoded sequence:
`U_C |i_q⟩|k⟩|z⟩ = |i_q⟩|k⟩ U_{i_q}^{(k)} |z⟩` (Section 3.3.2, Eq. (19)). -/
theorem PMRHamiltonian.ctrlU_apply_encodeSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ)
    {q : ℕ} (hq : q ≤ Q) (seq : Fin q → Fin M) (k : Bool) (a : AncIdx Q M) (y z : ι) :
    H.ctrlU Γ Q Δt (a, y) ((encodeSeq hq seq, k), z) =
      if a = (encodeSeq hq seq, k) then H.lcuUnitary Γ Δt seq k y z else 0 := by
  rw [ctrlU, ctrlPhaseU, Matrix.mul_diagonal, H.ctrlPermU_apply_encodeSeq Q hq seq k a y z]
  have hvalid := isValidSeq_encodeSeq hq seq
  simp only [hvalid, ↓reduceDIte]
  have hangle : H.lcuPhaseAngle Γ Δt (decodeSeq (encodeSeq hq seq) hvalid) k z =
      H.lcuPhaseAngle Γ Δt seq k z := by
    have hrec := encodeSeq_decodeSeq hvalid
    have ⟨hord, hseq⟩ := encodeSeq_injective (seqOrder_le _) hq _ _ hrec
    exact H.lcuPhaseAngle_congr Γ Δt hord _ _ hseq k z
  rw [hangle]
  by_cases ha : a = (encodeSeq hq seq, k)
  · subst ha
    rw [ite_eq_left rfl, ite_eq_left rfl, H.lcuUnitary_apply]
  · simp [ha]

/-! ### Phase kickback sign discrepancy (lines 239, 248–253) and Appendix D `U_{χφ}` -/

/-- Phase-kickback counterexample for `main.tex` lines 239 and 248:
with `U_ph |φ⟩ = e^{-i φ} |φ⟩` (line 239), conjugating `1 ⊗ U_ph` by `U_{χφ}` yields the
complex conjugate phase `e^{-i θ}` rather than `e^{+i θ}` (Eq. (14)); at `θ = π / 2`,
`e^{-i π/2} = -i ≠ i = e^{+i π/2}`. -/
theorem ctrlPhase_sign_counterexample :
    let θ : ℝ := Real.pi / 2
    Complex.exp (-Complex.I * (θ : ℂ)) ≠ Complex.exp (Complex.I * (θ : ℂ)) := by
  dsimp only
  have h1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have h2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) by
      push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [h1, h2]
  intro h
  have h0 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
  have hI : Complex.I = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
  exact Complex.I_ne_zero hI

/-- Repaired phase-kickback conjugation identity (lines 244–253, Fig. 1):
for any reversible phase-adder `U_{χφ} |x, p⟩ = |x, p + θ x⟩` on an additive phase register `P`
and diagonal phase gate `U_ph |p⟩ = e^{-i φ(p)} |p⟩` with `φ(0 + θ x) = θ_real x`, conjugating
`1 ⊗ U_ph†` (rather than `1 ⊗ U_ph`) yields
`U_{χφ}† (1 ⊗ U_ph†) U_{χφ} |x, 0⟩ = e^{+i θ_real x} |x, 0⟩`. -/
theorem ctrlPhase_eq_conj_uPh_dagger {X P : Type*} [Fintype X] [Fintype P]
    [DecidableEq X] [DecidableEq P] [AddGroup P]
    (θ : X → P) (val : P → ℝ) :
    let σ : Equiv.Perm (X × P) :=
      { toFun := fun q ↦ (q.1, q.2 + θ q.1)
        invFun := fun q ↦ (q.1, q.2 - θ q.1)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp }
    let uChiPhi : Matrix (X × P) (X × P) ℂ := σ⁻¹.permMatrix ℂ
    let uPh : Matrix P P ℂ := Matrix.diagonal fun p ↦ Complex.exp (-Complex.I * (val p : ℂ))
    ∀ x : X,
      (star uChiPhi * ((1 : Matrix X X ℂ) ⊗ₖ star uPh) * uChiPhi) (x, 0) (x, 0) =
        Complex.exp (Complex.I * (val (θ x) : ℂ)) := by
  intro σ uChiPhi uPh x
  have hu : uChiPhi = σ⁻¹.permMatrix ℂ := rfl
  have hσx : σ (x, 0) = (x, θ x) := by simp [σ]
  have hperm_apply : ∀ a b : X × P, uChiPhi a b = if a = σ b then 1 else 0 := fun a b ↦ by
    rw [hu]
    by_cases h : a = σ b
    · subst h; simp [Equiv.Perm.permMatrix]
    · have h' : σ.symm a ≠ b := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
      simp [Equiv.Perm.permMatrix, h, h']
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ (x, 0))]
  · rw [hperm_apply _ (x, 0), ite_eq_left rfl, mul_one, Matrix.mul_apply,
      Finset.sum_eq_single (σ (x, 0))]
    · rw [Matrix.star_apply, hperm_apply _ (x, 0), ite_eq_left rfl, star_one, one_mul,
        hσx, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.star_apply]
      simp [uPh, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
    · intro b _ hb
      rw [Matrix.star_apply, hperm_apply _ (x, 0), ite_eq_right hb, star_zero, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · intro b _ hb; rw [hperm_apply _ (x, 0), ite_eq_right hb, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Reversible uncomputation `U_{χφ} = U_β† U_decomp U_β` (Appendix D, Eqs. (49)–(51), Fig. 6):
computing `β(x)` into an ancilla register, decomposing `(β, k)` into the target phase register,
and uncomputing `U_β†` returns the `β`-ancilla to `|0⟩` and stores `decomp(β(x), k)` in the
output register. -/
theorem uChiPhi_eq_uncompute_uBeta {X B P : Type*} [AddGroup B] [AddGroup P]
    (β : X → B) (decomp : X → B → P) :
    let uBeta : (X × B × P) → (X × B × P) := fun ⟨x, b, p⟩ ↦ (x, b + β x, p)
    let uBetaInv : (X × B × P) → (X × B × P) := fun ⟨x, b, p⟩ ↦ (x, b - β x, p)
    let uDecomp : (X × B × P) → (X × B × P) := fun ⟨x, b, p⟩ ↦ (x, b, p + decomp x b)
    ∀ (x : X) (p : P),
      uBetaInv (uDecomp (uBeta (x, 0, p))) = (x, 0, p + decomp x (β x)) := by
  intro uBeta uBetaInv uDecomp x p
  simp [uBeta, uBetaInv, uDecomp]

/-- LCU walk operator `W = (B† ⊗ 1) U_C (B ⊗ 1)` (Section 3.3.3, Eq. (22)). -/
noncomputable def PMRHamiltonian.lcuWalkW {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) :
    Matrix (AncIdx Q M × ι) (AncIdx Q M × ι) ℂ :=
  (star (statePrepB Γ Q Δt) ⊗ₖ (1 : Matrix ι ι ℂ)) * H.ctrlU Γ Q Δt *
    (statePrepB Γ Q Δt ⊗ₖ (1 : Matrix ι ι ℂ))

/-- Conjugate transpose distributes over the Kronecker product: `(A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ`. -/
theorem kronecker_conjTranspose {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']

/-- `W = (B† ⊗ 1) U_C (B ⊗ 1)` is unitary. -/
theorem PMRHamiltonian.lcuWalkW_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (H : PMRHamiltonian ι M) {Γ : Fin M → ℝ} (hΓ : ∀ i, 0 ≤ Γ i)
    (Q : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    H.lcuWalkW Γ Q Δt ∈ Matrix.unitaryGroup (AncIdx Q M × ι) ℂ := by
  have hkron_mem : ∀ {U : Matrix (AncIdx Q M) (AncIdx Q M) ℂ},
      U ∈ Matrix.unitaryGroup (AncIdx Q M) ℂ →
        U ⊗ₖ (1 : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup (AncIdx Q M × ι) ℂ := by
    intro U hU
    rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
    rw [Matrix.star_eq_conjTranspose, kronecker_conjTranspose,
      ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, hU,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]
  have hB := statePrepB_mem_unitaryGroup hΓ Q hΔt
  exact (Matrix.unitaryGroup _ ℂ).mul_mem
    ((Matrix.unitaryGroup _ ℂ).mul_mem (hkron_mem (Unitary.star_mem hB))
      (H.ctrlU_mem_unitaryGroup Γ Q Δt))
    (hkron_mem hB)

/-- Projector `P₀ = |a₀⟩⟨a₀| ⊗ 1` onto the `|a₀⟩` ancilla subspace (Section 3.3.3). -/
noncomputable def ancProj {Anc Sys : Type*} [DecidableEq Anc] [DecidableEq Sys] (a₀ : Anc) :
    Matrix (Anc × Sys) (Anc × Sys) ℂ :=
  Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (1 : Matrix Sys Sys ℂ)

/-- Kronecker-product formula for `ancProj`. -/
theorem ancProj_eq_kronecker {Anc Sys : Type*} [DecidableEq Anc] [DecidableEq Sys] (a₀ : Anc) :
    ancProj (Sys := Sys) a₀ = Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (1 : Matrix Sys Sys ℂ) := by
  rfl

/-- Exact LCU block-encoding identity (Section 3.3.3, Eq. (22)):
`P₀ W P₀ = (1 / s) • (|0⟩⟨0| ⊗ Ũ_od)`. -/
theorem PMRHamiltonian.lcuWalkW_block_encoding {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (H : PMRHamiltonian ι M) {Γ : Fin M → ℝ}
    (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i) (Q : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    let a₀ : AncIdx Q M := ((0 : Fin Q → Fin (M + 1)), false)
    ancProj a₀ * H.lcuWalkW Γ Q Δt * ancProj a₀ =
      (((lcuNormFactor Γ Q Δt)⁻¹ : ℝ) : ℂ) •
        (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ H.truncOffDiagEvol Q Δt) := by
  intro a₀
  have hΓ_nn : ∀ i, 0 ≤ Γ i := fun i ↦ (matrixMaxNorm_nonneg _).trans (hΓ i)
  have hB0 : ∀ p : AncIdx Q M, statePrepB Γ Q Δt p a₀ = (lcuPrepState Γ Q Δt).ofLp p := fun p ↦ by
    have h := congrFun (congrArg WithLp.ofLp (statePrepB_mulVec_zero hΓ_nn Q hΔt)) p
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct] at h
    rw [Finset.sum_eq_single a₀] at h
    · simpa [a₀, Cslib.Quantum.ket_apply] using h
    · intro q _ hq; simp [a₀, Cslib.Quantum.ket_apply, hq]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hproj_apply : ∀ p₁ p₂ : AncIdx Q M × ι,
      ancProj (Sys := ι) a₀ p₁ p₂ = if p₁.1 = a₀ ∧ p₂.1 = a₀ ∧ p₁.2 = p₂.2 then 1 else 0 := by
    rintro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩
    simp only [ancProj, Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : b₁ = a₀ <;> by_cases h2 : b₂ = a₀ <;> by_cases h3 : u₁ = u₂ <;>
      simp [h1, h2, h3, eq_comm]
  have hproj_entry : ∀ (A : Matrix (AncIdx Q M × ι) (AncIdx Q M × ι) ℂ)
      (a₁ a₂ : AncIdx Q M) (y z : ι),
      (ancProj (Sys := ι) a₀ * A * ancProj (Sys := ι) a₀) (a₁, y) (a₂, z) =
        if a₁ = a₀ ∧ a₂ = a₀ then A (a₀, y) (a₀, z) else 0 := by
    intro A a₁ a₂ y z
    rw [Matrix.mul_apply]
    by_cases h2 : a₂ = a₀
    · subst h2
      rw [Finset.sum_eq_single (a₀, z)]
      · rw [hproj_apply, ite_eq_left ⟨rfl, rfl, rfl⟩, mul_one, Matrix.mul_apply]
        by_cases h1 : a₁ = a₀
        · subst h1
          rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single (a₀, y)]
          · rw [hproj_apply, ite_eq_left ⟨rfl, rfl, rfl⟩, one_mul]
          · intro ⟨b, w⟩ _ hp
            have hne : ¬ (a₀ = a₀ ∧ b = a₀ ∧ y = w) := fun ⟨_, hb, hw⟩ ↦
              hp (Prod.ext hb hw.symm)
            rw [hproj_apply, ite_eq_right hne, zero_mul]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · rw [ite_eq_right (fun h ↦ h1 h.1)]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [hproj_apply, ite_eq_right (fun h ↦ h1 h.1), zero_mul]
      · intro ⟨b, w⟩ _ hp
        have hne : ¬ (b = a₀ ∧ a₀ = a₀ ∧ w = z) := fun ⟨hb, _, hw⟩ ↦ hp (Prod.ext hb hw)
        rw [hproj_apply, ite_eq_right hne, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [ite_eq_right (fun h ↦ h2 h.2)]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [hproj_apply, ite_eq_right (fun h ↦ h2 h.2.1), mul_zero]
  ext ⟨a₁, y⟩ ⟨a₂, z⟩
  rw [hproj_entry]
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply,
    smul_eq_mul]
  by_cases ha : a₁ = a₀ ∧ a₂ = a₀
  · rcases ha with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, one_mul]
    -- Expand `lcuWalkW (a₀, y) (a₀, z) = ∑ p, star (ψ₀ p) * ∑ p', ctrlU (p, y) (p', z) * ψ₀ p'`.
    have hW_expand :
        H.lcuWalkW Γ Q Δt (a₀, y) (a₀, z) =
          ∑ p : AncIdx Q M,
            star ((lcuPrepState Γ Q Δt).ofLp p) *
              H.ctrlU Γ Q Δt (p, y) (p, z) * (lcuPrepState Γ Q Δt).ofLp p := by
      unfold lcuWalkW
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ p' : AncIdx Q M,
          ∑ w : ι,
              (∑ r : AncIdx Q M × ι,
                (star (statePrepB Γ Q Δt) a₀ r.1 * if y = r.2 then 1 else 0) *
                  H.ctrlU Γ Q Δt r (p', w)) *
                (statePrepB Γ Q Δt p' a₀ * if w = z then 1 else 0) =
          ∑ p : AncIdx Q M,
            star ((lcuPrepState Γ Q Δt).ofLp p) *
              H.ctrlU Γ Q Δt (p, y) (p', z) * (lcuPrepState Γ Q Δt).ofLp p' := by
        intro p'
        rw [Finset.sum_eq_single z]
        · simp only [↓reduceIte, mul_one, hB0 p']
          rw [Fintype.sum_prod_type (α₁ := AncIdx Q M) (α₂ := ι), Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_eq_single y]
          · simp [Matrix.star_apply, hB0 p]
          · intro u _ huy; simp [Ne.symm huy]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · intro w _ hw; simp [hw]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single p]
      · intro p' _ hp'
        by_cases hv : IsValidSeq p'.1
        · have hrec := encodeSeq_decodeSeq hv
          have hp'_eq : p' = (encodeSeq (seqOrder_le p'.1) (decodeSeq p'.1 hv), p'.2) :=
            Prod.ext hrec.symm rfl
          rw [hp'_eq, H.ctrlU_apply_encodeSeq Γ Q Δt (seqOrder_le p'.1) _ p'.2 p y z,
            ite_eq_right (fun h ↦ hp' (hp'_eq.trans h.symm)), mul_zero, zero_mul]
        · rw [lcuPrepState_apply_of_not_isValidSeq Γ Q Δt hv, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hW_expand, H.truncOffDiagEvol_eq_lcu_sum hΓ Q Δt]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    -- Reindex the nonzero valid terms `p = (encodeSeq hq seq, k)` over `(k, q, seq)`.
    let f : (Σ k : Bool, Σ q : Fin (Q + 1), Fin q.1 → Fin M) → AncIdx Q M :=
      fun ⟨k, q, seq⟩ ↦ (encodeSeq (Nat.le_of_lt_succ q.2) seq, k)
    have hf_inj : Function.Injective f := by
      intro ⟨k₁, q₁, s₁⟩ ⟨k₂, q₂, s₂⟩ heq
      simp only [f, Prod.mk.injEq] at heq
      rcases heq with ⟨hseq, rfl⟩
      have ⟨hq, hs⟩ := encodeSeq_injective (Nat.le_of_lt_succ q₁.2) (Nat.le_of_lt_succ q₂.2)
        s₁ s₂ hseq
      have hqf : q₁ = q₂ := Fin.ext hq
      subst hqf
      have hs_eq : s₁ = s₂ := funext hs
      subst hs_eq
      rfl
    have hsum_reindex :
        (∑ p : AncIdx Q M,
          star ((lcuPrepState Γ Q Δt).ofLp p) *
            H.ctrlU Γ Q Δt (p, y) (p, z) * (lcuPrepState Γ Q Δt).ofLp p) =
        ∑ x : (Σ k : Bool, Σ q : Fin (Q + 1), Fin q.1 → Fin M),
          star ((lcuPrepState Γ Q Δt).ofLp (f x)) *
            H.ctrlU Γ Q Δt (f x, y) (f x, z) * (lcuPrepState Γ Q Δt).ofLp (f x) := by
      refine (Finset.sum_bij_ne_zero (fun x _ _ ↦ f x)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ _ _ h ↦ hf_inj h) ?_ (fun _ _ _ ↦ rfl)).symm
      intro p _ hp_ne
      have hv : IsValidSeq p.1 := by
        by_contra hnv
        apply hp_ne
        rw [lcuPrepState_apply_of_not_isValidSeq Γ Q Δt hnv, mul_zero]
      refine ⟨⟨p.2, ⟨seqOrder p.1, Nat.lt_succ_of_le (seqOrder_le p.1)⟩, decodeSeq p.1 hv⟩,
        Finset.mem_univ _, ?_, ?_⟩
      · have heq : f ⟨p.2, ⟨seqOrder p.1, Nat.lt_succ_of_le (seqOrder_le p.1)⟩,
            decodeSeq p.1 hv⟩ = p := Prod.ext (encodeSeq_decodeSeq hv) rfl
        rwa [heq]
      · exact Prod.ext (encodeSeq_decodeSeq hv) rfl
    rw [hsum_reindex, Fintype.sum_sigma]
    have hs_pos : 0 < lcuNormFactor Γ Q Δt :=
      lt_of_lt_of_le zero_lt_one (one_le_lcuNormFactor hΓ_nn Q hΔt)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine Finset.sum_congr rfl fun seq _ ↦ ?_
    dsimp only [f]
    rw [lcuPrepState_apply_encodeSeq, H.ctrlU_apply_encodeSeq, ite_eq_left rfl]
    have hgp_nn : 0 ≤ gammaProd Γ seq := by
      rw [gammaProd_eq_prod]; exact Finset.prod_nonneg fun _ _ ↦ hΓ_nn _
    have hnum_nn : 0 ≤ gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ) :=
      div_nonneg (mul_nonneg hgp_nn (pow_nonneg hΔt _)) (by positivity)
    have hsq_real :
        (Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ)) /
            Real.sqrt (2 * lcuNormFactor Γ Q Δt)) *
          (Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ)) /
            Real.sqrt (2 * lcuNormFactor Γ Q Δt)) =
        (lcuNormFactor Γ Q Δt)⁻¹ *
          ((gammaProd Γ seq * Δt ^ q.1) / (2 * (q.1.factorial : ℝ))) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hnum_nn, Real.mul_self_sqrt (by linarith)]
      have hs_ne : lcuNormFactor Γ Q Δt ≠ 0 := ne_of_gt hs_pos
      have hf_ne : (q.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hs_ne, hf_ne]
    have hsqC :
        (((Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ)) /
            Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ) *
          ((Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ)) /
            Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ)) =
        (((lcuNormFactor Γ Q Δt)⁻¹ : ℝ) : ℂ) *
          (((gammaProd Γ seq * Δt ^ q.1) / (2 * (q.1.factorial : ℝ)) : ℝ) : ℂ) := by
      exact_mod_cast hsq_real
    simp only [Complex.star_def, Complex.conj_ofReal]
    calc
      ((Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ)) /
            Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ) *
          H.lcuUnitary Γ Δt seq k y z *
          ((Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ)) /
            Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ)
        = (((Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ)) /
              Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ) *
            ((Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ)) /
              Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ)) *
            H.lcuUnitary Γ Δt seq k y z := by ring
      _ = (((lcuNormFactor Γ Q Δt)⁻¹ : ℝ) : ℂ) *
            ((((gammaProd Γ seq * Δt ^ q.1) / (2 * (q.1.factorial : ℝ)) : ℝ) : ℂ) *
              H.lcuUnitary Γ Δt seq k y z) := by rw [hsqC, mul_assoc]
  · simp only [ite_eq_right ha]
    by_cases h1 : a₀ = a₁ ∧ a₀ = a₂
    · exact (ha ⟨h1.1.symm, h1.2.symm⟩).elim
    · simp [h1]


end Papers.arxiv_2006_02539
