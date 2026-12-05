module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.ConvectionBase
public import Papers.arxiv_2011_12718.ExampleProblem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convection Error Estimate for $E_{11}$ (`arXiv:2011.12718v1`, §5, Lemma 10)

Formalizes Lemma 10 of Section 5 (`\label{eq:convection item-IV}`), proving the repaired convective
error bound `|IV| ≤ C (ε₂ N⁻ᵏ + ε₂^(1/2) N^{-(k+1/2)}) ‖χ‖_E` for the right exponential layer
`E₁₁` under the Zhang–Lv modified interpolant `piMod`. The genuine-carrier counterexample refuting
the stronger exponent `N^{-(k+1)}` printed in the lemma statement (`V6-11-20.tex`, line 1812) is
formalized separately in `Papers.«arxiv-2011.12718».ConvectionErratum`.

## Main declarations
- `Papers.«arxiv-2011.12718».lemma10_convection_e11`: repaired bound for Lemma 10
  (`|IV| ≤ C (ε₂ N⁻ᵏ + ε₂^(1/2) N^{-(k+1/2)}) ‖χ‖_E`), matching the final line of the paper's
  proof (`V6-11-20.tex`, line 2040).

## Source correspondence
- `V6-11-20.tex`: §5, Lemma 10 (`\label{eq:convection item-IV}`,
  `\eqref{eq:O1}`–`\eqref{eq:IV}`, lines 1808–2043).

## Formalization notes
- **Erratum 3 (`arXiv:2011.12718v1`, §5, Lemma 10 `\label{eq:convection item-IV}`, line 1812)**:
  The statement prints `|IV| ≤ C (ε₂ N⁻ᵏ + ε₂^(1/2) N^{-(k+1)}) ‖χ‖_E`, whereas the proof on line
  2040 yields `|IV| ≤ C (ε₂ N⁻ᵏ + ε₂^(1/2) N^{-(k+1/2)}) ‖χ‖_E` because the right-layer strip `F₄`
  contributes `ε₂^(1/2) N^{-(k+1/2)} ‖χ‖_E`. See `ConvectionErratum.lean` for the formal
  counterexample `counterexample_lemma10_printed_bound`.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### 1. Lemma 10 (`\label{eq:convection item-IV}`): Repaired Convection Estimate for $E_{11}$ -/

section Lemma10

private lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hsq : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s a b
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq))

private lemma finset_sum_abs_mul_le_const {ι : Type*} (s : Finset ι) (A : ℝ) (hA : 0 ≤ A)
    (b : ι → ℝ) :
    ∑ i ∈ s, A * b i ≤ A * Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hcs := finset_cauchy_schwarz s (fun _ ↦ A) b
  rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hA] at hcs
  linarith

/-- **Lemma 10** (`\label{eq:convection item-IV}`, repaired bound from `V6-11-20.tex`, line 2040):
for `τ ≥ k + 1` on the Bakhvalov-type mesh `\mathcal{T}`, there exists `C > 0` independent of
`N, ε₁, ε₂, E₁₁, χ` such that
`|ε₂ ∫_Ω (π₁₁ E₁₁ - E₁₁) b χ_x| ≤ C (ε₂ N⁻ᵏ + ε₂^(1/2) N^{-(k + 1/2)}) ‖χ‖_E`. -/
theorem lemma10_convection_e11 (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta C_u : ℝ)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ M.maxB) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E11 χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E11 →
      IsExpRightBounded E11 k p (mu1 lam beta ε₁ ε₂) C_u →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      T.MemFiniteElementSpace k χ →
      |ε₂ * ∫ q in unitSquareOpen,
          (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q| ≤
        C * (ε₂ * (N : ℝ) ^ (-(k : ℝ)) + ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ))) *
          energyNorm ε₁ χ := by
  have htau0 : 0 < tau := by
    have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hk 1
    linarith
  have hB0 : 0 ≤ supNormUnit1D M.b := (abs_nonneg (M.b 0)).trans
    (abs_le_supNormUnit1D hb ⟨le_rfl, zero_le_one⟩)
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ :=
    convection_transition_strips_le M k tau p delta lam beta C_u hb hk htau hp0 hdelta hlam hlb
      hbeta hCu
  let Hx : ℝ := max (4 * tau / p) 2
  let Hy : ℝ := max (4 * tau / delta) 2
  let cx : ℝ := min (tau / (2 * p)) 1
  let Gx : ℝ := (max 1 (8 * tau / p)) ^ tau
  have hHx_ge1 : 1 ≤ Hx := le_trans (by norm_num) (le_max_right _ _)
  have hHy_ge1 : 1 ≤ Hy := le_trans (by norm_num) (le_max_right _ _)
  have hcx_pos : 0 < cx := lt_min (by positivity) zero_lt_one
  have hGx_pos : 0 < Gx := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  let C_f1_term : ℝ := max (Real.sqrt (Hy / cx) * Hy ^ (k + 1))
    (Hx ^ (k + 1) * Hy ^ (k + 1) * Real.sqrt Hx * Real.sqrt Hy)
  let C_F1 : ℝ := supNormUnit1D M.b * Real.sqrt (apelL2Const k) * Real.sqrt (ciarletInv1DConst k) *
    (k + 2 : ℝ) * C_u * C_f1_term
  let C_F4 : ℝ := supNormUnit1D M.b * Real.sqrt (apelL2Const k) * (k + 2 : ℝ) * C_u * Gx *
    Hy ^ (k + 1) * Real.sqrt (tau / p) * Real.sqrt Hy * lam ^ (-(1 / 2 : ℝ))
  have hCf1_nonneg : 0 ≤ C_f1_term := le_max_of_le_left (by positivity)
  have hC1_0 : 0 ≤ C_F1 := by have := apelL2Const_pos k; have := ciarletInv1DConst_pos k; positivity
  have hC4_0 : 0 ≤ C_F4 := by have := apelL2Const_pos k; positivity
  have hCtr_0 : 0 ≤ C_tr := hCtr_pos.le
  refine ⟨C_F1 + C_tr + C_F4 + 1, by linarith, ?_⟩
  intro N ε₁ ε₂ E11 χ hε₂ h hE11_smooth hE11_bd T hχ
  have hT_eq : T = bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def M N tau p delta lam beta ε₁ ε₂
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh h
  have hTN : T.N = N := by rw [hT_eq, bakhvalovMesh_N]
  have hN8 := h.N_ge_eight; have hN := h.N_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases N_le_mu1_of_params h with ⟨_, _, h1_mu1⟩
  set μ₁ := mu1 lam beta ε₁ ε₂
  have hμ₁_pos : 0 < μ₁ := h.mu1_pos
  have hε₁_pos : 0 < ε₁ := h.eps1_pos
  have hpμ : 0 < p * μ₁ := mul_pos hp0 hμ₁_pos
  have hχ_c1 : T.IsPiecewiseC1 χ := hχ.isPiecewiseC1
  have hE11_cont : ContinuousOn E11 unitSquareClosed := hE11_smooth.continuous.continuousOn
  have hw_cont : ContinuousOn (fun q ↦ piMod T k E11 q - E11 q) unitSquareClosed :=
    (piMod_isPiecewiseC1 hT hk E11).1.sub hE11_cont
  have hsplit := hT.setIntegral_unitSquareOpen_eq_four_stripsX (i₁ := 3 * N / 4)
    (i₂ := 3 * N / 4 + 1) (i₃ := 3 * N / 4 + 2) (by omega) (by omega) (by rw [hTN]; omega)
    (fun m hm n hn ↦ integrableOn_conv_cell hT hb hw_cont hχ_c1 hm hn)
  simp only [hTN] at hsplit
  have hE11_0 : ∀ q ∈ unitSquareClosed, |E11 q| ≤ C_u * Real.exp (-p * μ₁ * (1 - q.1)) :=
    fun q hq ↦ by simpa [iteratedPartialDeriv_zero_zero] using hE11_bd q hq 0 0 (by omega)
  have hF23' : |ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
        (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q| +
      |ε₂ * ∫ q in T.subRect (3 * N / 4 + 1) (3 * N / 4 + 2) 0 N,
        (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q| ≤
      C_tr * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ :=
    hCtr hε₂ h hE11_cont hE11_0 hχ
  have hF1 : |ε₂ * ∫ q in T.subRect 0 (3 * N / 4) 0 N,
      (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q| ≤
      C_F1 * (ε₂ * (N : ℝ) ^ (-(k : ℝ))) * energyNorm ε₁ χ := by
    have hcongr : Set.EqOn (fun q ↦ (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q)
        (fun q ↦ (T.lagrangeInterp k E11 q - E11 q) * M.b q.1 * partialDerivX χ q)
        (T.subRect 0 (3 * N / 4) 0 N) := fun q hq ↦ by
      dsimp only
      have hq_cl := hT.subRect_subset_unitSquareClosed (Nat.zero_le _) (by rw [hTN]; omega)
        (Nat.zero_le _) (by rw [hTN]) hq
      have hqx : q.1 ≤ T.x (3 * T.N / 4) := by
        rw [T.subRect_def, Set.mem_prod, ← hTN] at hq; exact hq.1.2
      rw [(piMod_eq_lagrangeInterp_of_le_left hT (by rw [hTN]; exact hN8) hk E11 hq_cl hqx).2.2]
    rw [setIntegral_congr_fun (T.measurableSet_subRect _ _ _ _) hcongr]
    have hw1_cont : ContinuousOn (fun q ↦ T.lagrangeInterp k E11 q - E11 q) unitSquareClosed :=
      (hT.lagrangeInterp_isPiecewiseQk hk E11).isPiecewiseC1.1.sub hE11_cont
    have hsum_bd := abs_setIntegral_subRect_sum_le hT hb hw1_cont hχ_c1
      (i₁ := 0) (i₂ := 3 * N / 4) (j₁ := 0) (j₂ := N)
      (Nat.zero_le _) (by rw [hTN]; omega) (Nat.zero_le _) (by rw [hTN])
    have hcell_f1 : ∀ m ∈ Finset.Ico 0 (3 * N / 4), ∀ n ∈ Finset.Ico 0 N,
        l2NormOn (T.rect m n) (fun q ↦ T.lagrangeInterp k E11 q - E11 q) *
          l2NormOn (T.rect m n) (partialDerivX χ) ≤
        (Real.sqrt (apelL2Const k) * Real.sqrt (ciarletInv1DConst k) * (k + 2 : ℝ) * C_u *
          C_f1_term * ((N : ℝ)⁻¹) ^ (k + 1)) * l2NormOn (T.rect m n) χ := by
      intro m hm n hn
      have hm' : m < 3 * N / 4 := (Finset.mem_Ico.mp hm).2
      have hmN : m < N := by omega
      have hnN : n < N := (Finset.mem_Ico.mp hn).2
      have hapel : l2NormOn (T.rect m n) (fun q ↦ T.lagrangeInterp k E11 q - E11 q) ≤
          Real.sqrt (apelL2Const k) * ∑ r ∈ Finset.range (k + 2),
            (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
              l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11) := by
        rw [show (fun q ↦ T.lagrangeInterp k E11 q - E11 q) =
          -(fun q ↦ E11 q - T.lagrangeInterp k E11 q) by ext q; simp only [Pi.neg_apply]; ring,
          l2NormOn_neg]
        exact l2NormOn_sub_lagrangeInterp_rect_le hT hk (by rw [hTN]; exact hmN)
          (by rw [hTN]; exact hnN) hE11_smooth
      have hci := l2NormOn_partialDerivX_le_ciarlet hT (by rw [hTN]; exact hmN)
        (by rw [hTN]; exact hnN) hχ.isPiecewiseQk
      have hhx_pos := hT.hx_pos (by rw [hTN]; exact hmN)
      have hhy_pos := hT.hy_pos (by rw [hTN]; exact hnN)
      have hhx_lo : cx * μ₁⁻¹ * (N : ℝ)⁻¹ ≤ T.hx m := by
        rw [hT_eq]; exact (hx_global_bounds h hmN).1
      have hhx_hi : T.hx m ≤ Hx * (N : ℝ)⁻¹ := by
        rw [hT_eq]; exact (hx_global_bounds h hmN).2
      have hhy_hi : T.hy n ≤ Hy * (N : ℝ)⁻¹ := by
        rw [hT_eq]; exact (hy_global_bounds h hnN).2
      have hr_term : ∀ r ∈ Finset.range (k + 2),
          (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
            l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11) * (T.hx m)⁻¹ ≤
            C_u * C_f1_term * ((N : ℝ)⁻¹) ^ (k + 1) := by
        intro r hr
        have hr_le : r ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        set l := k + 1 - r
        have hlr : l + r = k + 1 := by omega
        have hder_pt : ∀ q ∈ T.rect m n,
            |iteratedPartialDeriv l r E11 q| ≤ C_u * μ₁ ^ l * μ₁ ^ (-tau) := fun q hq ↦ by
          have hq_cl := hT.rect_subset_unitSquareClosed (by rw [hTN]; exact hmN)
            (by rw [hTN]; exact hnN) hq
          have hqx : q.1 ≤ T.x (3 * N / 4) := by
            rw [T.rect_def, Set.mem_prod] at hq
            exact hq.1.2.trans (hT.x_le_x (by omega) (by rw [hTN]; omega))
          refine (hE11_bd q hq_cl l r hlr.le).trans ?_
          rw [hT_eq] at hqx
          have hexp : Real.exp (-p * μ₁ * (1 - q.1)) ≤ μ₁ ^ (-tau) := by
            rw [← exp_one_sub_x_three_quarters_eq h]
            refine Real.exp_le_exp.mpr ?_
            simpa [neg_mul] using mul_le_mul_of_nonpos_left (sub_le_sub_left hqx 1)
              (neg_nonpos.mpr hpμ.le)
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
        have hder_l2 := l2NormOn_rect_le_of_abs_le hT (by rw [hTN]; exact hmN)
          (by rw [hTN]; exact hnN) (by positivity) hder_pt
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hder_l2
            (mul_nonneg (pow_nonneg hhx_pos.le _) (pow_nonneg hhy_pos.le _)))
          (inv_nonneg.mpr hhx_pos.le)).trans ?_
        rcases eq_or_lt_of_le hr_le with rfl | hr_lt
        · have hl0 : l = 0 := by omega
          rw [hl0, pow_zero, pow_zero, one_mul, mul_one]
          have hratio : T.hy n * (T.hx m)⁻¹ ≤ (Hy / cx) * μ₁ := by
            calc T.hy n * (T.hx m)⁻¹
                ≤ (Hy * (N : ℝ)⁻¹) * (cx * μ₁⁻¹ * (N : ℝ)⁻¹)⁻¹ :=
                  mul_le_mul hhy_hi (inv_anti₀ (by positivity) hhx_lo)
                    (inv_nonneg.mpr hhx_pos.le) (by positivity)
              _ = (Hy / cx) * μ₁ := by field_simp [hcx_pos.ne', hμ₁_pos.ne', hNpos.ne']
          have hs_ratio : Real.sqrt (T.hx m) * Real.sqrt (T.hy n) * (T.hx m)⁻¹ ≤
              Real.sqrt (Hy / cx) * μ₁ ^ (1 / 2 : ℝ) := by
            have hid : Real.sqrt (T.hx m) * Real.sqrt (T.hy n) * (T.hx m)⁻¹ =
                Real.sqrt (T.hy n * (T.hx m)⁻¹) := by
              rw [Real.sqrt_mul hhy_pos.le, Real.sqrt_inv]
              have hsx : Real.sqrt (T.hx m) ≠ 0 := (Real.sqrt_pos.mpr hhx_pos).ne'
              field_simp [hsx]
              rw [Real.sq_sqrt hhx_pos.le]
            rw [hid, ← Real.sqrt_eq_rpow μ₁, ← Real.sqrt_mul (by positivity)]
            exact Real.sqrt_le_sqrt hratio
          have hmu_1 : μ₁ ^ (1 / 2 : ℝ) * μ₁ ^ (-tau) ≤ 1 := by
            rw [← Real.rpow_add hμ₁_pos]
            conv_rhs => rw [← Real.rpow_zero μ₁]
            exact Real.rpow_le_rpow_of_exponent_le h1_mu1 (by
              have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.add_le_add_right hk 1
              linarith)
          have hhy_pow : (T.hy n) ^ (k + 1) ≤ Hy ^ (k + 1) * ((N : ℝ)⁻¹) ^ (k + 1) :=
            (pow_le_pow_left₀ hhy_pos.le hhy_hi _).trans_eq (mul_pow _ _ _)
          have hcomb1 : C_u * (Real.sqrt (Hy / cx) * Hy ^ (k + 1)) *
              (μ₁ ^ (1 / 2 : ℝ) * μ₁ ^ (-tau)) * ((N : ℝ)⁻¹) ^ (k + 1) ≤
              C_u * C_f1_term * 1 * ((N : ℝ)⁻¹) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hCu) hmu_1 (by positivity)
              (mul_nonneg hCu hCf1_nonneg)) (by positivity)
          calc (T.hy n) ^ (k + 1) * (Real.sqrt (T.hx m) * Real.sqrt (T.hy n) *
                (C_u * μ₁ ^ (-tau))) * (T.hx m)⁻¹
              = C_u * ((Real.sqrt (T.hx m) * Real.sqrt (T.hy n) * (T.hx m)⁻¹) *
                  (μ₁ ^ (-tau)) * (T.hy n) ^ (k + 1)) := by ring
            _ ≤ C_u * ((Real.sqrt (Hy / cx) * μ₁ ^ (1 / 2 : ℝ)) * μ₁ ^ (-tau) *
                  (Hy ^ (k + 1) * ((N : ℝ)⁻¹) ^ (k + 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul
                  (mul_le_mul_of_nonneg_right hs_ratio (by positivity)) hhy_pow
                  (pow_nonneg hhy_pos.le _) (by positivity)) hCu
            _ = C_u * (Real.sqrt (Hy / cx) * Hy ^ (k + 1)) *
                  (μ₁ ^ (1 / 2 : ℝ) * μ₁ ^ (-tau)) * ((N : ℝ)⁻¹) ^ (k + 1) := by ring
            _ ≤ C_u * C_f1_term * 1 * ((N : ℝ)⁻¹) ^ (k + 1) := hcomb1
            _ = C_u * C_f1_term * ((N : ℝ)⁻¹) ^ (k + 1) := by ring
        · have hl_pos : 1 ≤ l := by omega
          have hx_cancel : (T.hx m) ^ l * (T.hx m)⁻¹ = (T.hx m) ^ (l - 1) := by
            conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
            field_simp [hhx_pos.ne']
          have hmu_le1 : μ₁ ^ l * μ₁ ^ (-tau) ≤ 1 := by
            rw [← Real.rpow_natCast μ₁ l, ← Real.rpow_add hμ₁_pos]
            conv_rhs => rw [← Real.rpow_zero μ₁]
            exact Real.rpow_le_rpow_of_exponent_le h1_mu1 (by
              have hl_le : (l : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              linarith)
          have hhx_p : (T.hx m) ^ (l - 1) ≤ Hx ^ (k + 1) * ((N : ℝ)⁻¹) ^ (l - 1) := by
            calc (T.hx m) ^ (l - 1) ≤ (Hx * (N : ℝ)⁻¹) ^ (l - 1) :=
                  pow_le_pow_left₀ hhx_pos.le hhx_hi _
              _ = Hx ^ (l - 1) * ((N : ℝ)⁻¹) ^ (l - 1) := mul_pow _ _ _
              _ ≤ Hx ^ (k + 1) * ((N : ℝ)⁻¹) ^ (l - 1) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hHx_ge1 (by omega)) (by positivity)
          have hhy_p : (T.hy n) ^ r ≤ Hy ^ (k + 1) * ((N : ℝ)⁻¹) ^ r := by
            calc (T.hy n) ^ r ≤ (Hy * (N : ℝ)⁻¹) ^ r := pow_le_pow_left₀ hhy_pos.le hhy_hi _
              _ = Hy ^ r * ((N : ℝ)⁻¹) ^ r := mul_pow _ _ _
              _ ≤ Hy ^ (k + 1) * ((N : ℝ)⁻¹) ^ r :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hHy_ge1 hr_le) (by positivity)
          have hs_xy : Real.sqrt (T.hx m) * Real.sqrt (T.hy n) ≤
              Real.sqrt Hx * Real.sqrt Hy * (N : ℝ)⁻¹ := by
            have hs1 : Real.sqrt (T.hx m) ≤ Real.sqrt Hx * Real.sqrt ((N : ℝ)⁻¹) :=
              (Real.sqrt_le_sqrt hhx_hi).trans_eq (Real.sqrt_mul (by positivity) _)
            have hs2 : Real.sqrt (T.hy n) ≤ Real.sqrt Hy * Real.sqrt ((N : ℝ)⁻¹) :=
              (Real.sqrt_le_sqrt hhy_hi).trans_eq (Real.sqrt_mul (by positivity) _)
            exact (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)).trans_eq (by
              rw [show Real.sqrt Hx * Real.sqrt ((N : ℝ)⁻¹) *
                (Real.sqrt Hy * Real.sqrt ((N : ℝ)⁻¹)) =
                Real.sqrt Hx * Real.sqrt Hy *
                  (Real.sqrt ((N : ℝ)⁻¹) * Real.sqrt ((N : ℝ)⁻¹)) by ring,
                Real.mul_self_sqrt (inv_nonneg.mpr hNpos.le)])
          have hpow_comb : ((N : ℝ)⁻¹) ^ (l - 1) * ((N : ℝ)⁻¹) ^ r * (N : ℝ)⁻¹ =
              ((N : ℝ)⁻¹) ^ (k + 1) := by
            rw [← pow_add, ← pow_succ, show l - 1 + r + 1 = k + 1 by omega]
          have hcomb2 : C_u * (Hx ^ (k + 1) * Hy ^ (k + 1) * Real.sqrt Hx * Real.sqrt Hy) *
              ((N : ℝ)⁻¹) ^ (k + 1) ≤ C_u * C_f1_term * ((N : ℝ)⁻¹) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hCu)
              (by positivity)
          calc (T.hx m) ^ l * (T.hy n) ^ r *
                (Real.sqrt (T.hx m) * Real.sqrt (T.hy n) * (C_u * μ₁ ^ l * μ₁ ^ (-tau))) *
                (T.hx m)⁻¹
              = C_u * (((T.hx m) ^ l * (T.hx m)⁻¹) * (T.hy n) ^ r *
                  (Real.sqrt (T.hx m) * Real.sqrt (T.hy n)) * (μ₁ ^ l * μ₁ ^ (-tau))) := by ring
            _ ≤ C_u * ((Hx ^ (k + 1) * ((N : ℝ)⁻¹) ^ (l - 1)) * (Hy ^ (k + 1) * ((N : ℝ)⁻¹) ^ r) *
                  (Real.sqrt Hx * Real.sqrt Hy * (N : ℝ)⁻¹) * 1) := by
                rw [hx_cancel]
                exact mul_le_mul_of_nonneg_left (mul_le_mul
                  (mul_le_mul (mul_le_mul hhx_p hhy_p (pow_nonneg hhy_pos.le _) (by positivity))
                    hs_xy (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity))
                  hmu_le1 (by positivity) (by positivity)) hCu
            _ = C_u * (Hx ^ (k + 1) * Hy ^ (k + 1) * Real.sqrt Hx * Real.sqrt Hy) *
                  (((N : ℝ)⁻¹) ^ (l - 1) * ((N : ℝ)⁻¹) ^ r * (N : ℝ)⁻¹) := by ring
            _ ≤ C_u * C_f1_term * ((N : ℝ)⁻¹) ^ (k + 1) := by rw [hpow_comb]; exact hcomb2
      have hsum_r : ∑ r ∈ Finset.range (k + 2),
          (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
            l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11) * (T.hx m)⁻¹ ≤
          (k + 2 : ℝ) * (C_u * C_f1_term * ((N : ℝ)⁻¹) ^ (k + 1)) := by
        refine (Finset.sum_le_sum hr_term).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; push_cast; ring
      have hsum_nn : 0 ≤ Real.sqrt (apelL2Const k) * ∑ r ∈ Finset.range (k + 2),
          (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
            l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11) :=
        mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (mul_nonneg (pow_nonneg hhx_pos.le _) (pow_nonneg hhy_pos.le _))
            (l2NormOn_nonneg _ _))
      have hprod := mul_le_mul hapel hci (l2NormOn_nonneg _ _) hsum_nn
      refine hprod.trans ?_
      have hsum_mul : (∑ r ∈ Finset.range (k + 2), (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
            l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11)) * (T.hx m)⁻¹ =
          ∑ r ∈ Finset.range (k + 2), (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
            l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11) * (T.hx m)⁻¹ :=
        Finset.sum_mul _ _ _
      have hrew : (Real.sqrt (apelL2Const k) * ∑ r ∈ Finset.range (k + 2),
            (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
              l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11)) *
          (Real.sqrt (ciarletInv1DConst k) * (T.hx m)⁻¹ * l2NormOn (T.rect m n) χ) =
          Real.sqrt (apelL2Const k) * Real.sqrt (ciarletInv1DConst k) *
            (∑ r ∈ Finset.range (k + 2), (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
              l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11) * (T.hx m)⁻¹) *
            l2NormOn (T.rect m n) χ := by
        calc _ = Real.sqrt (apelL2Const k) * Real.sqrt (ciarletInv1DConst k) *
              ((∑ r ∈ Finset.range (k + 2), (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
                l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11)) * (T.hx m)⁻¹) *
              l2NormOn (T.rect m n) χ := by ring
          _ = _ := by rw [hsum_mul]
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_r (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (l2NormOn_nonneg _ _)).trans_eq (by ring)
    set A1 := Real.sqrt (apelL2Const k) * Real.sqrt (ciarletInv1DConst k) * (k + 2 : ℝ) * C_u *
      C_f1_term * ((N : ℝ)⁻¹) ^ (k + 1)
    have hA1_0 : 0 ≤ A1 := by
      have := apelL2Const_pos k; have := ciarletInv1DConst_pos k; positivity
    have hcs := finset_sum_abs_mul_le_const (Finset.Ico 0 (3 * N / 4) ×ˢ Finset.Ico 0 N) A1 hA1_0
      (fun p ↦ l2NormOn (T.rect p.1 p.2) χ)
    have hcard_le : Real.sqrt (((Finset.Ico 0 (3 * N / 4) ×ˢ Finset.Ico 0 N).card : ℝ)) ≤ N := by
      rw [← Real.sqrt_sq hNpos.le]; refine Real.sqrt_le_sqrt ?_
      rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico, Nat.sub_zero, Nat.sub_zero]
      exact_mod_cast (Nat.mul_le_mul_right N (by omega : 3 * N / 4 ≤ N)).trans_eq (sq N).symm
    have hl2_chi : Real.sqrt (∑ p ∈ Finset.Ico 0 (3 * N / 4) ×ˢ Finset.Ico 0 N,
        l2NormOn (T.rect p.1 p.2) χ ^ 2) ≤ energyNorm ε₁ χ := by
      rw [Finset.sum_product]; simp_rw [sq_l2NormOn]
      exact (l2NormOn_subRect_le hT (by rw [hTN]; omega) (by rw [hTN]) hχ_c1).trans
        (l2NormOn_le_energyNormOn hε₁_pos.le unitSquareOpen χ)
    have hsum2 : ∑ m ∈ Finset.Ico 0 (3 * N / 4), ∑ n ∈ Finset.Ico 0 N,
        l2NormOn (T.rect m n) (fun q ↦ T.lagrangeInterp k E11 q - E11 q) *
          l2NormOn (T.rect m n) (partialDerivX χ) ≤
        A1 * (N : ℝ) * energyNorm ε₁ χ := by
      calc ∑ m ∈ Finset.Ico 0 (3 * N / 4), ∑ n ∈ Finset.Ico 0 N, _
          ≤ ∑ p ∈ Finset.Ico 0 (3 * N / 4) ×ˢ Finset.Ico 0 N, A1 * l2NormOn (T.rect p.1 p.2) χ := by
            rw [Finset.sum_product]
            exact Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ hcell_f1 m hm n hn
        _ ≤ A1 * Real.sqrt (((Finset.Ico 0 (3 * N / 4) ×ˢ Finset.Ico 0 N).card : ℝ)) *
              Real.sqrt (∑ p ∈ Finset.Ico 0 (3 * N / 4) ×ˢ Finset.Ico 0 N,
                l2NormOn (T.rect p.1 p.2) χ ^ 2) := hcs
        _ ≤ A1 * (N : ℝ) * energyNorm ε₁ χ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcard_le hA1_0) hl2_chi
              (Real.sqrt_nonneg _) (mul_nonneg hA1_0 hNpos.le)
    have hpow_N : ((N : ℝ)⁻¹) ^ (k + 1) * (N : ℝ) = (N : ℝ) ^ (-(k : ℝ)) := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hNpos.ne', mul_one, inv_pow,
        ← Real.rpow_natCast (N : ℝ) k, Real.rpow_neg hNpos.le]
    rw [abs_mul, abs_of_pos hε₂]
    calc ε₂ * |∫ q in T.subRect 0 (3 * N / 4) 0 N,
            (T.lagrangeInterp k E11 q - E11 q) * M.b q.1 * partialDerivX χ q|
        ≤ ε₂ * (supNormUnit1D M.b * (A1 * (N : ℝ) * energyNorm ε₁ χ)) :=
          mul_le_mul_of_nonneg_left (hsum_bd.trans (mul_le_mul_of_nonneg_left hsum2 hB0)) hε₂.le
      _ = C_F1 * ε₂ * (((N : ℝ)⁻¹) ^ (k + 1) * (N : ℝ)) * energyNorm ε₁ χ := by
          dsimp [C_F1, A1]; ring
      _ = C_F1 * (ε₂ * (N : ℝ) ^ (-(k : ℝ))) * energyNorm ε₁ χ := by rw [hpow_N]; ring
  have hF4 : |ε₂ * ∫ q in T.subRect (3 * N / 4 + 2) N 0 N,
      (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q| ≤
      C_F4 * (ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ))) * energyNorm ε₁ χ := by
    have hcongr : Set.EqOn (fun q ↦ (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q)
        (fun q ↦ (T.lagrangeInterp k E11 q - E11 q) * M.b q.1 * partialDerivX χ q)
        (T.subRect (3 * N / 4 + 2) N 0 N) := fun q hq ↦ by
      dsimp only
      have hq_cl := hT.subRect_subset_unitSquareClosed (by rw [hTN]; omega) (by rw [hTN])
        (Nat.zero_le _) (by rw [hTN]) hq
      have hqx : T.x (3 * T.N / 4 + 2) ≤ q.1 := by
        rw [T.subRect_def, Set.mem_prod, ← hTN] at hq; exact hq.1.1
      rw [(piMod_eq_lagrangeInterp_of_ge_right hT (by rw [hTN]; exact hN8) hk E11 hq_cl hqx).2.2]
    rw [setIntegral_congr_fun (T.measurableSet_subRect _ _ _ _) hcongr]
    have hw4_cont : ContinuousOn (fun q ↦ T.lagrangeInterp k E11 q - E11 q) unitSquareClosed :=
      (hT.lagrangeInterp_isPiecewiseQk hk E11).isPiecewiseC1.1.sub hE11_cont
    set A4 := Real.sqrt (apelL2Const k) * (k + 2 : ℝ) * C_u * Gx * Hy ^ (k + 1) *
      Real.sqrt (tau / p) * Real.sqrt Hy * μ₁ ^ (-(1 / 2 : ℝ)) *
      (((N : ℝ)⁻¹) ^ (k + 1) * Real.sqrt ((N : ℝ)⁻¹))
    have hA4_0 : 0 ≤ A4 := by have := apelL2Const_pos k; positivity
    have hcell_f4 : ∀ m ∈ Finset.Ico (3 * N / 4 + 2) N, ∀ n ∈ Finset.Ico 0 N,
        l2NormOn (T.rect m n) (fun q ↦ T.lagrangeInterp k E11 q - E11 q) ≤ A4 := by
      intro m hm n hn
      have hm1 : 3 * N / 4 + 1 ≤ m := by have := Finset.mem_Ico.mp hm; omega
      have hmN : m < N := (Finset.mem_Ico.mp hm).2
      have hnN : n < N := (Finset.mem_Ico.mp hn).2
      have hx_nn : 0 ≤ T.hx m := (hT.hx_pos (by rw [hTN]; exact hmN)).le
      have hy_nn : 0 ≤ T.hy n := (hT.hy_pos (by rw [hTN]; exact hnN)).le
      have hapel : l2NormOn (T.rect m n) (fun q ↦ T.lagrangeInterp k E11 q - E11 q) ≤
          Real.sqrt (apelL2Const k) * ∑ r ∈ Finset.range (k + 2),
            (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
              l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11) := by
        rw [show (fun q ↦ T.lagrangeInterp k E11 q - E11 q) =
          -(fun q ↦ E11 q - T.lagrangeInterp k E11 q) by ext q; simp only [Pi.neg_apply]; ring,
          l2NormOn_neg]
        exact l2NormOn_sub_lagrangeInterp_rect_le hT hk (by rw [hTN]; exact hmN)
          (by rw [hTN]; exact hnN) hE11_smooth
      have hhx_le : T.hx m ≤ (tau / p) * μ₁⁻¹ := by
        rw [hT_eq]
        exact (hx_anti_right h le_rfl hm1 (by omega)).trans (hx_right_penult_bounds h).2
      have hsx : Real.sqrt (T.hx m) ≤ Real.sqrt (tau / p) * μ₁ ^ (-(1 / 2 : ℝ)) :=
        (Real.sqrt_le_sqrt hhx_le).trans_eq (by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.rpow_neg hμ₁_pos.le,
            ← Real.sqrt_eq_rpow])
      have hhy_le : T.hy n ≤ Hy * (N : ℝ)⁻¹ := by
        rw [hT_eq]; exact (hy_global_bounds h hnN).2
      have hsy : Real.sqrt (T.hy n) ≤ Real.sqrt Hy * Real.sqrt ((N : ℝ)⁻¹) :=
        (Real.sqrt_le_sqrt hhy_le).trans_eq (Real.sqrt_mul (by positivity) _)
      have hr_term : ∀ r ∈ Finset.range (k + 2),
          (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
            l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E11) ≤
            C_u * Gx * Hy ^ (k + 1) * Real.sqrt (tau / p) * Real.sqrt Hy * μ₁ ^ (-(1 / 2 : ℝ)) *
              (((N : ℝ)⁻¹) ^ (k + 1) * Real.sqrt ((N : ℝ)⁻¹)) := by
        intro r hr
        have hr_le : r ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        set l := k + 1 - r
        have hlr : l + r = k + 1 := by omega
        have hl_tau : (l : ℝ) ≤ tau :=
          (Nat.cast_le.mpr (by omega : l ≤ k + 1)).trans htau
        have hder_pt : ∀ q ∈ T.rect m n,
            |iteratedPartialDeriv l r E11 q| ≤
              C_u * μ₁ ^ l * Real.exp (-p * μ₁ * (1 - T.x (m + 1))) := fun q hq ↦ by
          have hq_cl := hT.rect_subset_unitSquareClosed (by rw [hTN]; exact hmN)
            (by rw [hTN]; exact hnN) hq
          have hqx : q.1 ≤ T.x (m + 1) := by rw [T.rect_def, Set.mem_prod] at hq; exact hq.1.2
          refine (hE11_bd q hq_cl l r hlr.le).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
          simpa [neg_mul] using mul_le_mul_of_nonpos_left (sub_le_sub_left hqx 1)
            (neg_nonpos.mpr hpμ.le)
        have hder_l2 := l2NormOn_rect_le_of_abs_le hT (by rw [hTN]; exact hmN)
          (by rw [hTN]; exact hnN) (by positivity) hder_pt
        have hgrad_x : (T.hx m) ^ l * Real.exp (-p * μ₁ * (1 - T.x (m + 1))) * μ₁ ^ l ≤
            Gx * ((N : ℝ)⁻¹) ^ l := by
          have h1 : (T.hx m) ^ l * Real.exp (-p * μ₁ * (1 - T.x (m + 1))) * μ₁ ^ l ≤
              Gx * μ₁ ^ (-(l : ℝ)) * (N : ℝ) ^ (-(l : ℝ)) * μ₁ ^ l := by
            rw [hT_eq]
            exact mul_le_mul_of_nonneg_right
              (hx_pow_mul_exp_right_le h hl_tau hm1 (by omega)) (pow_nonneg hμ₁_pos.le l)
          refine h1.trans_eq ?_
          rw [← Real.rpow_natCast μ₁ l,
            show Gx * μ₁ ^ (-(l : ℝ)) * (N : ℝ) ^ (-(l : ℝ)) * μ₁ ^ (l : ℝ) =
              Gx * (μ₁ ^ (-(l : ℝ)) * μ₁ ^ (l : ℝ)) * (N : ℝ) ^ (-(l : ℝ)) by ring,
            ← Real.rpow_add hμ₁_pos, neg_add_cancel, Real.rpow_zero, mul_one,
            Real.rpow_neg hNpos.le, Real.rpow_natCast, inv_pow]
        have hhy_p : (T.hy n) ^ r ≤ Hy ^ (k + 1) * ((N : ℝ)⁻¹) ^ r := by
          calc (T.hy n) ^ r ≤ (Hy * (N : ℝ)⁻¹) ^ r := pow_le_pow_left₀ hy_nn hhy_le _
            _ = Hy ^ r * ((N : ℝ)⁻¹) ^ r := mul_pow _ _ _
            _ ≤ Hy ^ (k + 1) * ((N : ℝ)⁻¹) ^ r :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hHy_ge1 hr_le) (by positivity)
        have hpow_comb : ((N : ℝ)⁻¹) ^ l * ((N : ℝ)⁻¹) ^ r = ((N : ℝ)⁻¹) ^ (k + 1) := by
          rw [← pow_add, hlr]
        calc (T.hx m) ^ l * (T.hy n) ^ r *
              l2NormOn (T.rect m n) (iteratedPartialDeriv l r E11)
            ≤ (T.hx m) ^ l * (T.hy n) ^ r *
                (Real.sqrt (T.hx m) * Real.sqrt (T.hy n) *
                  (C_u * μ₁ ^ l * Real.exp (-p * μ₁ * (1 - T.x (m + 1))))) :=
              mul_le_mul_of_nonneg_left hder_l2
                (mul_nonneg (pow_nonneg hx_nn l) (pow_nonneg hy_nn r))
          _ = C_u * ((T.hx m) ^ l * Real.exp (-p * μ₁ * (1 - T.x (m + 1))) * μ₁ ^ l) *
                (T.hy n) ^ r * Real.sqrt (T.hx m) * Real.sqrt (T.hy n) := by ring
          _ ≤ C_u * (Gx * ((N : ℝ)⁻¹) ^ l) * (Hy ^ (k + 1) * ((N : ℝ)⁻¹) ^ r) *
                (Real.sqrt (tau / p) * μ₁ ^ (-(1 / 2 : ℝ))) *
                (Real.sqrt Hy * Real.sqrt ((N : ℝ)⁻¹)) :=
              mul_le_mul (mul_le_mul (mul_le_mul
                (mul_le_mul_of_nonneg_left hgrad_x hCu) hhy_p
                  (pow_nonneg hy_nn r) (by positivity)) hsx (Real.sqrt_nonneg _) (by positivity))
                hsy (Real.sqrt_nonneg _) (by positivity)
          _ = C_u * Gx * Hy ^ (k + 1) * Real.sqrt (tau / p) * Real.sqrt Hy *
                μ₁ ^ (-(1 / 2 : ℝ)) * ((((N : ℝ)⁻¹) ^ l * ((N : ℝ)⁻¹) ^ r) *
                  Real.sqrt ((N : ℝ)⁻¹)) := by ring
          _ = _ := by rw [hpow_comb]
      refine hapel.trans ?_
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr_term)
        (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; dsimp [A4]; push_cast; ring
    have hint := abs_setIntegral_subRect_le_of_cell_l2 hT hb hw4_cont hχ_c1
      (i₁ := 3 * N / 4 + 2) (i₂ := N) (j₁ := 0) (j₂ := N)
      (by omega) (by rw [hTN]) (Nat.zero_le _) (by rw [hTN]) hA4_0 hcell_f4
    have hcard_le : Real.sqrt (((N - (3 * N / 4 + 2) : ℕ) * (N - 0 : ℕ) : ℝ)) ≤ N := by
      rw [← Real.sqrt_sq hNpos.le]; refine Real.sqrt_le_sqrt ?_
      exact_mod_cast (Nat.mul_le_mul_right N (Nat.sub_le N _)).trans_eq (sq N).symm
    have hdx_E := l2Norm_dx_le_inv_sqrt_eps1 hε₁_pos χ
    have hcos' : ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ)) ≤
        lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) := by
      calc ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))
          = ε₂ * (ε₁ * μ₁) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.mul_rpow hε₁_pos.le hμ₁_pos.le]; ring
        _ ≤ lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) :=
              eps2_mul_rpow_eps1_mu1_le hlam hbeta hε₁_pos hε₂
    have hpow_N : ((N : ℝ)⁻¹) ^ (k + 1) * Real.sqrt ((N : ℝ)⁻¹) * (N : ℝ) =
        (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) := by
      rw [pow_succ, show ((N : ℝ)⁻¹) ^ k * (N : ℝ)⁻¹ * Real.sqrt ((N : ℝ)⁻¹) * (N : ℝ) =
        ((N : ℝ)⁻¹) ^ k * Real.sqrt ((N : ℝ)⁻¹) * ((N : ℝ)⁻¹ * (N : ℝ)) by ring,
        inv_mul_cancel₀ hNpos.ne', mul_one, inv_pow, ← Real.rpow_natCast (N : ℝ) k,
        ← Real.rpow_neg hNpos.le, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le,
        ← Real.rpow_add hNpos]
      congr 1
    have hF4_pre : (supNormUnit1D M.b * Real.sqrt (apelL2Const k) * (k + 2 : ℝ) * C_u * Gx *
          Hy ^ (k + 1) * Real.sqrt (tau / p) * Real.sqrt Hy) *
        (ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))) *
        (((N : ℝ)⁻¹) ^ (k + 1) * Real.sqrt ((N : ℝ)⁻¹) * (N : ℝ)) * energyNorm ε₁ χ ≤
        (supNormUnit1D M.b * Real.sqrt (apelL2Const k) * (k + 2 : ℝ) * C_u * Gx *
          Hy ^ (k + 1) * Real.sqrt (tau / p) * Real.sqrt Hy) *
        (lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ)) *
        (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
      rw [hpow_N]
      have hfac0 : 0 ≤ supNormUnit1D M.b * Real.sqrt (apelL2Const k) * (k + 2 : ℝ) * C_u * Gx *
          Hy ^ (k + 1) * Real.sqrt (tau / p) * Real.sqrt Hy := by
        have := apelL2Const_pos k; positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos' hfac0) (by positivity))
        (energyNormOn_nonneg _ _ _)
    rw [abs_mul, abs_of_pos hε₂]
    calc ε₂ * |∫ q in T.subRect (3 * N / 4 + 2) N 0 N,
            (T.lagrangeInterp k E11 q - E11 q) * M.b q.1 * partialDerivX χ q|
        ≤ ε₂ * (supNormUnit1D M.b * A4 * (N : ℝ) * (ε₁ ^ (-(1 / 2 : ℝ)) * energyNorm ε₁ χ)) :=
          mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hcard_le (mul_nonneg hB0 hA4_0)) hdx_E
            (l2NormOn_nonneg _ _) (by positivity))) hε₂.le
      _ = (supNormUnit1D M.b * Real.sqrt (apelL2Const k) * (k + 2 : ℝ) * C_u * Gx *
            Hy ^ (k + 1) * Real.sqrt (tau / p) * Real.sqrt Hy) *
          (ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))) *
          (((N : ℝ)⁻¹) ^ (k + 1) * Real.sqrt ((N : ℝ)⁻¹) * (N : ℝ)) * energyNorm ε₁ χ := by
          dsimp [A4]; ring
      _ ≤ _ := hF4_pre
      _ = C_F4 * (ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ))) * energyNorm ε₁ χ := by
          dsimp [C_F4]; ring
  rw [hsplit, mul_add, mul_add, mul_add]
  have htri4 : ∀ a₁ a₂ a₃ a₄ : ℝ, |((a₁ + a₂) + a₃) + a₄| ≤ |a₁| + (|a₂| + |a₃|) + |a₄| :=
    fun a₁ a₂ a₃ a₄ ↦ by
      linarith [abs_add_le ((a₁ + a₂) + a₃) a₄, abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]
  have htri := htri4
    (ε₂ * ∫ q in T.subRect 0 (3 * N / 4) 0 N,
      (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q)
    (ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
      (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q)
    (ε₂ * ∫ q in T.subRect (3 * N / 4 + 1) (3 * N / 4 + 2) 0 N,
      (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q)
    (ε₂ * ∫ q in T.subRect (3 * N / 4 + 2) N 0 N,
      (piMod T k E11 q - E11 q) * M.b q.1 * partialDerivX χ q)
  have hE0 := energyNormOn_nonneg ε₁ unitSquareOpen χ
  have h1_nonneg : 0 ≤ ε₂ * (N : ℝ) ^ (-(k : ℝ)) * energyNorm ε₁ χ :=
    mul_nonneg (mul_nonneg hε₂.le (by positivity)) hE0
  have h2_nonneg : 0 ≤ ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) *
      energyNorm ε₁ χ :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) hE0
  have hdist : (C_F1 + C_tr + C_F4 + 1) *
        (ε₂ * (N : ℝ) ^ (-(k : ℝ)) + ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ))) *
        energyNorm ε₁ χ =
      C_F1 * (ε₂ * (N : ℝ) ^ (-(k : ℝ))) * energyNorm ε₁ χ +
      C_tr * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ +
      C_F4 * (ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ))) * energyNorm ε₁ χ +
      (C_tr + C_F4 + 1) * (ε₂ * (N : ℝ) ^ (-(k : ℝ)) * energyNorm ε₁ χ) +
      (C_F1 + 1) * (ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) *
        energyNorm ε₁ χ) := by ring
  linarith [htri, hF1, hF23', hF4, hdist,
    mul_nonneg (add_nonneg (add_nonneg hCtr_0 hC4_0) zero_le_one) h1_nonneg,
    mul_nonneg (add_nonneg hC1_0 zero_le_one) h2_nonneg]

end Lemma10

end Papers.arxiv_2011_12718
end
