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
public import Papers.arxiv_2011_12718.LayerBase

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Right-Corner Layer Convection Estimates (`arXiv:2011.12718v1`, §5, Lemma 11)

Proves Lemma 11 (`\label{eq:convection item-V}`) from Section 5, bounding the convective
projection-error integrals `ε₂ ∫_Ω (π_i E_i - E_i) b χ_x` for the right-corner layer components
`E₃₂` (near `(1, 0)`) and `E₃₃` (near `(1, 1)`), together with their combined corner sum on a
nine-term Assumption 1 decomposition:
`|V| ≤ C ε₂^{1/2} N^{-(k + 1/2)} ‖χ‖_E`.

## Main declarations
- `Papers.«arxiv-2011.12718».lemma11_convection_e32`: Lemma 11 bound for `E₃₂`.
- `Papers.«arxiv-2011.12718».lemma11_convection_e33`: Lemma 11 bound for `E₃₃`.
- `Papers.«arxiv-2011.12718».lemma11_convection_corner`: combined Lemma 11 bound for `d.E32` and
  `d.E33` on `d : NineTermDecomp`.

## Source correspondence
- `V6-11-20.tex`: §5, Lemma 11 (`\label{eq:convection item-V}`,
  `\eqref{eq:M1}`–`\eqref{eq:M4}`, lines 2044–2236).

## Formalization notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### 1. Cellwise Uniform Error, Strip $M_1$, and Vertical Reflection on Strip $M_4$ -/

section CornerHelpers

private lemma abs_lagrangeInterp_sub_le_on_rect {T : TensorMesh} (hT : T.IsRegular)
    {k m n : ℕ} (hk : 1 ≤ k) (hm : m < T.N) (hn : n < T.N)
    {v : ℝ × ℝ → ℝ} {B : ℝ} (hpt : ∀ r ∈ T.rect m n, |v r| ≤ B)
    {q : ℝ × ℝ} (hq : q ∈ T.rect m n) :
    |T.lagrangeInterp k v q - v q| ≤
      (1 + ((k + 1 : ℝ) * refBasisLinfConst k) ^ 2) * B := by
  have hlag_eq : T.lagrangeInterp k v q =
      lagrangeInterp2D k (T.x m) (T.x (m + 1)) (T.y n) (T.y (n + 1)) v q := by
    rw [hT.lagrangeInterp_eq_on_rect hk v hm hn hq, lagrangeInterp2D_def]
    simp only [rectNode_def, rectBasis_def, mul_assoc]
  rw [hlag_eq]
  have hx_lt := hT.x_lt_x (lt_add_one m) hm
  have hy_lt := hT.y_lt_y (lt_add_one n) hn
  have hq_rect : q ∈ rectSet (T.x m) (T.x (m + 1)) (T.y n) (T.y (n + 1)) := by
    rwa [← T.rect_eq_rectSet]
  have h1 := abs_lagrangeInterp2D_le hx_lt hy_lt (fun s t ↦ hpt _ (by
    rw [T.rect_eq_rectSet]; exact rectNode_mem_rectSet k hx_lt.le hy_lt.le s t)) hq_rect
  have h2 := hpt q hq
  refine (abs_sub _ _).trans ?_
  linarith

/-- Coarse-strip (`M₁`, `[0, x_{3N/4}] × [0, 1]`, `\eqref{eq:M1}`) convective bound for any
function `v` continuous on `[0, 1]²` satisfying `|v(x, y)| ≤ C_u exp(-p μ₁ (1 - x))`. -/
private lemma convection_strip1_exp_le (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta C_u : ℝ)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C_M1 > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {v χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContinuousOn v unitSquareClosed →
      (∀ q ∈ unitSquareClosed, |v q| ≤ C_u * Real.exp (-p * mu1 lam beta ε₁ ε₂ * (1 - q.1))) →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      T.MemFiniteElementSpace k χ →
      |ε₂ * ∫ q in T.subRect 0 (3 * N / 4) 0 N,
          (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| ≤
        C_M1 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have hB0 : 0 ≤ supNormUnit1D M.b := (abs_nonneg (M.b 0)).trans
    (abs_le_supNormUnit1D hb ⟨le_rfl, zero_le_one⟩)
  let K_int : ℝ := 1 + ((k + 1 : ℝ) * refBasisLinfConst k) ^ 2
  let Hx : ℝ := max (4 * tau / p) 2
  let Hy : ℝ := max (4 * tau / delta) 2
  have hHx_pos : 0 < Hx := lt_of_lt_of_le two_pos (le_max_right _ _)
  have hHy_pos : 0 < Hy := lt_of_lt_of_le two_pos (le_max_right _ _)
  let C_pre : ℝ := supNormUnit1D M.b * K_int * C_u * Real.sqrt Hx * Real.sqrt Hy
  have hCpre : 0 ≤ C_pre := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB0 (by positivity))
    hCu) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  let C_M1 : ℝ := C_pre * lam ^ (-(1 / 2 : ℝ))
  have hCM1_0 : 0 ≤ C_M1 := mul_nonneg hCpre (by positivity)
  refine ⟨C_M1 + 1, by linarith, ?_⟩
  intro N ε₁ ε₂ v χ hε₂ h hv_cont hv_bd T hχ
  have hT_eq : T = bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def M N tau p delta lam beta ε₁ ε₂
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh h
  have hTN : T.N = N := by rw [hT_eq, bakhvalovMesh_N]
  have hN8 := h.N_ge_eight; have hN := h.N_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases N_le_mu1_of_params h with ⟨hN1, hN_mu1, _⟩
  set μ₁ := mu1 lam beta ε₁ ε₂
  have hμ₁_pos : 0 < μ₁ := h.mu1_pos
  have hpμ : 0 < p * μ₁ := mul_pos hp0 hμ₁_pos
  have hε₁_pos : 0 < ε₁ := h.eps1_pos
  have hχ_c1 : T.IsPiecewiseC1 χ := hχ.isPiecewiseC1
  have hE0 : 0 ≤ energyNorm ε₁ χ := energyNormOn_nonneg _ _ _
  have hcongr : Set.EqOn (fun q ↦ (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q)
      (fun q ↦ (T.lagrangeInterp k v q - v q) * M.b q.1 * partialDerivX χ q)
      (T.subRect 0 (3 * N / 4) 0 N) := fun q hq ↦ by
    dsimp only
    have hq_cl := hT.subRect_subset_unitSquareClosed (Nat.zero_le _) (by rw [hTN]; omega)
      (Nat.zero_le _) (by rw [hTN]) hq
    have hqx : q.1 ≤ T.x (3 * T.N / 4) := by
      rw [T.subRect_def, Set.mem_prod, ← hTN] at hq; exact hq.1.2
    rw [(piMod_eq_lagrangeInterp_of_le_left hT (by rw [hTN]; exact hN8) hk v hq_cl hqx).2.2]
  rw [setIntegral_congr_fun (T.measurableSet_subRect _ _ _ _) hcongr]
  have hw_cont : ContinuousOn (fun q ↦ T.lagrangeInterp k v q - v q) unitSquareClosed :=
    (hT.lagrangeInterp_isPiecewiseQk hk v).isPiecewiseC1.1.sub hv_cont
  set A1 : ℝ := K_int * C_u * Real.sqrt Hx * Real.sqrt Hy * μ₁ ^ (-tau) * (N : ℝ)⁻¹
  have hA1_0 : 0 ≤ A1 := by positivity
  have hcell : ∀ m ∈ Finset.Ico 0 (3 * N / 4), ∀ n ∈ Finset.Ico 0 N,
      l2NormOn (T.rect m n) (fun q ↦ T.lagrangeInterp k v q - v q) ≤ A1 := by
    intro m hm n hn
    have hm' : m < 3 * N / 4 := (Finset.mem_Ico.mp hm).2
    have hmN : m < N := by omega
    have hnN : n < N := (Finset.mem_Ico.mp hn).2
    have hpt_v : ∀ r ∈ T.rect m n, |v r| ≤ C_u * μ₁ ^ (-tau) := fun r hr ↦ by
      have hr_cl := hT.rect_subset_unitSquareClosed (by rw [hTN]; exact hmN)
        (by rw [hTN]; exact hnN) hr
      have hrx : r.1 ≤ T.x (3 * N / 4) := by
        rw [T.rect_def, Set.mem_prod] at hr
        exact hr.1.2.trans (hT.x_le_x (by omega) (by rw [hTN]; omega))
      refine (hv_bd r hr_cl).trans ?_
      rw [hT_eq] at hrx
      have hexp : Real.exp (-p * μ₁ * (1 - r.1)) ≤ μ₁ ^ (-tau) :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_left hrx 1)
          (by linarith))).trans_eq (exp_one_sub_x_three_quarters_eq h)
      exact mul_le_mul_of_nonneg_left hexp hCu
    have hpt : ∀ q ∈ T.rect m n,
        |T.lagrangeInterp k v q - v q| ≤ K_int * (C_u * μ₁ ^ (-tau)) :=
      fun q hq ↦ abs_lagrangeInterp_sub_le_on_rect hT hk (by rw [hTN]; exact hmN)
        (by rw [hTN]; exact hnN) hpt_v hq
    refine (l2NormOn_rect_le_of_abs_le hT (by rw [hTN]; exact hmN) (by rw [hTN]; exact hnN)
      (by positivity) hpt).trans ?_
    have hhx_hi : T.hx m ≤ Hx * (N : ℝ)⁻¹ := by rw [hT_eq]; exact (hx_global_bounds h hmN).2
    have hhy_hi : T.hy n ≤ Hy * (N : ℝ)⁻¹ := by rw [hT_eq]; exact (hy_global_bounds h hnN).2
    have hs1 : Real.sqrt (T.hx m) ≤ Real.sqrt Hx * Real.sqrt ((N : ℝ)⁻¹) :=
      (Real.sqrt_le_sqrt hhx_hi).trans_eq (Real.sqrt_mul hHx_pos.le _)
    have hs2 : Real.sqrt (T.hy n) ≤ Real.sqrt Hy * Real.sqrt ((N : ℝ)⁻¹) :=
      (Real.sqrt_le_sqrt hhy_hi).trans_eq (Real.sqrt_mul hHy_pos.le _)
    have hs_xy : Real.sqrt (T.hx m) * Real.sqrt (T.hy n) ≤
        Real.sqrt Hx * Real.sqrt Hy * (N : ℝ)⁻¹ :=
      (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)).trans_eq (by
        rw [show Real.sqrt Hx * Real.sqrt ((N : ℝ)⁻¹) * (Real.sqrt Hy * Real.sqrt ((N : ℝ)⁻¹)) =
          Real.sqrt Hx * Real.sqrt Hy * (Real.sqrt ((N : ℝ)⁻¹) * Real.sqrt ((N : ℝ)⁻¹)) by ring,
          Real.mul_self_sqrt (inv_nonneg.mpr hNpos.le)])
    exact (mul_le_mul_of_nonneg_right hs_xy (by positivity)).trans_eq (by dsimp [A1]; ring)
  have hint := abs_setIntegral_subRect_le_of_cell_l2 hT hb hw_cont hχ_c1
    (i₁ := 0) (i₂ := 3 * N / 4) (j₁ := 0) (j₂ := N)
    (Nat.zero_le _) (by rw [hTN]; omega) (Nat.zero_le _) (by rw [hTN]) hA1_0 hcell
  have hcard_le : Real.sqrt (((3 * N / 4 - 0 : ℕ) * (N - 0 : ℕ) : ℝ)) ≤ N := by
    rw [← Real.sqrt_sq hNpos.le]; refine Real.sqrt_le_sqrt ?_
    rw [Nat.sub_zero, Nat.sub_zero]
    exact_mod_cast (Nat.mul_le_mul_right N (by omega : 3 * N / 4 ≤ N)).trans_eq (sq N).symm
  have hdx_E := l2Norm_dx_le_inv_sqrt_eps1 hε₁_pos χ
  have hcos' : ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ)) ≤
      lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) := by
    calc ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))
        = ε₂ * (ε₁ * μ₁) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow hε₁_pos.le hμ₁_pos.le]; ring
      _ ≤ lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) :=
            eps2_mul_rpow_eps1_mu1_le hlam hbeta hε₁_pos hε₂
  have hmu_rpow : μ₁ ^ ((1 / 2 : ℝ) - tau) ≤ (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) := by
    have hexp_neg : (1 / 2 : ℝ) - tau ≤ 0 := by
      have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hk 1
      linarith
    have h1 : μ₁ ^ ((1 / 2 : ℝ) - tau) ≤ (N : ℝ) ^ ((1 / 2 : ℝ) - tau) := by
      rw [show (1 / 2 : ℝ) - tau = -(tau - 1 / 2) by ring, Real.rpow_neg hμ₁_pos.le,
        Real.rpow_neg hNpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _)
        (Real.rpow_le_rpow hNpos.le hN_mu1 (by linarith))
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    have : (k : ℝ) + 1 ≤ tau := by exact_mod_cast htau
    linarith
  have hmu_split : μ₁ ^ (-tau) = μ₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ ((1 / 2 : ℝ) - tau) := by
    rw [← Real.rpow_add hμ₁_pos]; congr 1; ring
  have hN_cancel : (N : ℝ)⁻¹ * (N : ℝ) = 1 := inv_mul_cancel₀ hNpos.ne'
  rw [abs_mul, abs_of_pos hε₂]
  have hM1_bd : ε₂ * |∫ q in T.subRect 0 (3 * N / 4) 0 N,
      (T.lagrangeInterp k v q - v q) * M.b q.1 * partialDerivX χ q| ≤
      C_M1 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
    calc ε₂ * |∫ q in T.subRect 0 (3 * N / 4) 0 N,
            (T.lagrangeInterp k v q - v q) * M.b q.1 * partialDerivX χ q|
        ≤ ε₂ * (supNormUnit1D M.b * A1 * (N : ℝ) * (ε₁ ^ (-(1 / 2 : ℝ)) * energyNorm ε₁ χ)) :=
          mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hcard_le (mul_nonneg hB0 hA1_0)) hdx_E
            (l2NormOn_nonneg _ _) (mul_nonneg (mul_nonneg hB0 hA1_0) hNpos.le))) hε₂.le
      _ = C_pre * (ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))) *
            ((N : ℝ)⁻¹ * (N : ℝ)) * μ₁ ^ ((1 / 2 : ℝ) - tau) * energyNorm ε₁ χ := by
          dsimp [A1, C_pre]; rw [hmu_split]; ring
      _ ≤ C_pre * (lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ)) * 1 *
            (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
          rw [hN_cancel]
          exact mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos' hCpre) zero_le_one)
            hmu_rpow (by positivity) (mul_nonneg (mul_nonneg hCpre (by positivity)) zero_le_one))
            hE0
      _ = C_M1 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
          dsimp [C_M1]; ring
  have h1_nonneg : 0 ≤ ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) *
      energyNorm ε₁ χ := mul_nonneg (by positivity) hE0
  linarith

private lemma measurePreserving_one_sub : MeasurePreserving (fun x : ℝ ↦ 1 - x) volume volume := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left volume (1 : ℝ)).comp (LinearIsometryEquiv.neg ℝ).measurePreserving

private lemma l2NormOn_strip_comp_reflectY {T : TensorMesh} (hT : T.IsRegular)
    (i₁ i₂ : ℕ) (f : ℝ × ℝ → ℝ) :
    l2NormOn (T.subRect i₁ i₂ 0 T.N) (f ∘ reflectY) = l2NormOn (T.subRect i₁ i₂ 0 T.N) f := by
  rw [l2NormOn_def, l2NormOn_def, l2NormSqOn_def, l2NormSqOn_def]
  refine congrArg Real.sqrt ?_
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subLeft (1 : ℝ))
  have hmp : MeasurePreserving e volume volume :=
    Measure.volume_eq_prod ℝ ℝ ▸ (MeasurePreserving.id volume).prod measurePreserving_one_sub
  have heq : (e : ℝ × ℝ → ℝ × ℝ) = reflectY := funext fun ⟨_, _⟩ ↦ rfl
  have hsub_eq : T.subRect i₁ i₂ 0 T.N = Set.Icc (T.x i₁) (T.x i₂) ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [T.subRect_def, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2]
  have hpre : reflectY ⁻¹' (T.subRect i₁ i₂ 0 T.N) = T.subRect i₁ i₂ 0 T.N := by
    rw [hsub_eq]
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, reflectY_fst, reflectY_snd]
    exact ⟨fun p ↦ ⟨p.1, by linarith [p.2.2], by linarith [p.2.1]⟩,
      fun p ↦ ⟨p.1, by linarith [p.2.2], by linarith [p.2.1]⟩⟩
  simpa [heq, hpre, Function.comp_apply] using
    hmp.setIntegral_preimage_emb e.measurableEmbedding (fun q ↦ f q ^ 2) (T.subRect i₁ i₂ 0 T.N)

private lemma bakhvalov_subRect_l2_reflectY {N k : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (hk : 1 ≤ k)
    (hreg : (bakhvalovMesh N tau p delta muA muB ε₁).IsRegular)
    {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ N) (hi₂ : i₂ ≤ N) (v : ℝ × ℝ → ℝ) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    l2NormOn (T.subRect i₁ i₂ 0 N) (fun q ↦ T.lagrangeInterp k v q - v q) =
      l2NormOn (T.subRect i₁ i₂ 0 N)
        (fun q ↦ T.lagrangeInterp k (v ∘ reflectY) q - (v ∘ reflectY) q) := by
  intro T
  have hTN : T.N = N := bakhvalovMesh_N _ _ _ _ _ _ _
  have hTr : T.reflectYMesh.IsRegular := hreg.reflectYMesh
  have hEq : Set.EqOn (fun q ↦ T.lagrangeInterp k (v ∘ reflectY) q - (v ∘ reflectY) q)
      ((fun q ↦ T.lagrangeInterp k v q - v q) ∘ reflectY) (T.subRect i₁ i₂ 0 N) := by
    intro q hq
    have hq_cl : q ∈ unitSquareClosed := hreg.subRect_subset_unitSquareClosed
      (by rw [hTN]; exact hi₁) (by rw [hTN]; exact hi₂) (Nat.zero_le _) (by rw [hTN]) hq
    have hq' := hreg.unitSquareClosed_eq_biUnion_rect ▸ hq_cl
    simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range, exists_prop,
      Prod.exists] at hq'
    rcases hq' with ⟨m, n, ⟨hm, hn⟩, hqmn⟩
    have hy_eq : ∀ j ≤ N, T.reflectYMesh.y j = T.y j := fun j hj ↦ by
      simp only [TensorMesh.reflectYMesh_def, T, bakhvalovMesh_N, bakhvalovMesh_y]
      rw [bakhvalovY_sub hN4 hN tau delta ε₁ hj, sub_sub_cancel]
    have hrect_eq : T.reflectYMesh.rect m n = T.rect m n := by
      rw [TensorMesh.rect_def, TensorMesh.rect_def]
      have hx_eq : ∀ i, T.reflectYMesh.x i = T.x i := fun _ ↦ by
        simp only [TensorMesh.reflectYMesh_def]
      rw [hx_eq, hx_eq, hy_eq n (by rw [hTN] at hn; omega),
        hy_eq (n + 1) (by rw [hTN] at hn; omega)]
    have hlag_nodes : T.reflectYMesh.lagrangeInterp k (v ∘ reflectY) q =
        T.lagrangeInterp k (v ∘ reflectY) q := by
      rw [hTr.lagrangeInterp_eq_on_rect hk (v ∘ reflectY)
          (by rw [T.reflectYMesh_N]; exact hm) (by rw [T.reflectYMesh_N]; exact hn)
          (hrect_eq ▸ hqmn),
        hreg.lagrangeInterp_eq_on_rect hk (v ∘ reflectY) hm hn hqmn]
      have hx_eq : ∀ i, T.reflectYMesh.x i = T.x i := fun _ ↦ by
        simp only [TensorMesh.reflectYMesh_def]
      rw [hx_eq, hx_eq, hy_eq n (by rw [hTN] at hn; omega),
        hy_eq (n + 1) (by rw [hTN] at hn; omega)]
    dsimp only [Function.comp_apply]
    rw [← hlag_nodes, lagrangeInterp_comp_reflectY hreg hk v hq_cl]
  have hcongr := l2NormSqOn_congr (T.measurableSet_subRect i₁ i₂ 0 N) hEq
  have hl2 : l2NormOn (T.subRect i₁ i₂ 0 N)
      (fun q ↦ T.lagrangeInterp k (v ∘ reflectY) q - (v ∘ reflectY) q) =
      l2NormOn (T.subRect i₁ i₂ 0 N)
        ((fun q ↦ T.lagrangeInterp k v q - v q) ∘ reflectY) :=
    congrArg Real.sqrt hcongr
  rw [hl2, show N = T.N from hTN.symm, l2NormOn_strip_comp_reflectY hreg]

/-- Strip `M₄` (`[x_{3N/4 + 2}, 1] × [0, 1]`, `\eqref{eq:M4}`) $L^2$ interpolation error bound for
`E₃₂`, decomposed vertically at `y_{N/4 - 1}` into `Z₁` (fine corner cells) and `Z₂` (parabolic
tail). -/
private lemma strip4_l2_e32_le (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C_l2 > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E32 : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E32 →
      IsCorner32Bounded E32 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      l2NormOn (T.subRect (3 * N / 4 + 2) N 0 N)
          (fun q ↦ T.lagrangeInterp k E32 q - E32 q) ≤
        C_l2 * ((mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) *
            (N : ℝ) ^ (-(k : ℝ)) +
          (mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau)) := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have hbMax : 0 < bStar := hlam.trans_le hlb
  let Gx : ℝ := (max 1 (8 * tau / p)) ^ tau
  let Gy : ℝ := (max 1 (8 * tau / delta)) ^ tau
  let Hy : ℝ := max (4 * tau / delta) 2
  let K_int : ℝ := 1 + ((k + 1 : ℝ) * refBasisLinfConst k) ^ 2
  let G_tail : ℝ := (Real.sqrt beta + 4) ^ tau
  have hGx_pos : 0 < Gx := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  have hGy_pos : 0 < Gy := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  have hHy_pos : 0 < Hy := lt_of_lt_of_le two_pos (le_max_right _ _)
  have hGt_pos : 0 < G_tail := Real.rpow_pos_of_pos (by positivity) _
  let C_z1 : ℝ := Real.sqrt (apelL2Const k) * (k + 2 : ℝ) * C_u * Gx * Gy *
    Real.sqrt (tau / p) * Real.sqrt (tau / delta)
  let C_z2 : ℝ := K_int * C_u * G_tail * Real.sqrt (tau / p) * Real.sqrt Hy
  have hCz1_0 : 0 ≤ C_z1 := by have := apelL2Const_pos k; positivity
  have hCz2_0 : 0 ≤ C_z2 := by positivity
  refine ⟨C_z1 + C_z2 + 1, by linarith, ?_⟩
  intro N ε₁ ε₂ E32 hε₂ h hE32_smooth hE32_bd T
  have hT : T.IsRegular := isRegular_bakhvalovMesh h
  have hTN : T.N = N := bakhvalovMesh_N _ _ _ _ _ _ _
  have hN8 := h.N_ge_eight; have hN := h.N_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set μ₁ := mu1 lam beta ε₁ ε₂
  have hμ₁_pos : 0 < μ₁ := h.mu1_pos
  have hpμ : 0 < p * μ₁ := mul_pos hp0 hμ₁_pos
  have hε₁_pos : 0 < ε₁ := h.eps1_pos
  have hsε_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁_pos
  rcases eps1_and_eps2_le_of_inv_mu0_le hbMax hbeta hε₁_pos hε₂ hN h.inv_mu0_le_inv_N
    with ⟨heps1, _⟩
  set w : ℝ × ℝ → ℝ := fun q ↦ T.lagrangeInterp k E32 q - E32 q
  have hw_cont : ContinuousOn w unitSquareClosed :=
    (hT.lagrangeInterp_isPiecewiseQk hk E32).isPiecewiseC1.1.sub hE32_smooth.continuous.continuousOn
  have hw_int : ∀ m < T.N, ∀ n < T.N, IntegrableOn (fun q ↦ w q ^ 2) (T.rect m n) :=
    fun m hm n hn ↦ ((hw_cont.mono (hT.rect_subset_unitSquareClosed hm hn)).pow 2
      |>.integrableOn_compact (T.isCompact_rect m n))
  set A_z1 : ℝ := C_z1 * μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * ((N : ℝ)⁻¹) ^ (k + 1)
  set A_z2 : ℝ := C_z2 * μ₁ ^ (-(1 / 2 : ℝ)) * Real.sqrt ((N : ℝ)⁻¹) * (N : ℝ) ^ (-tau)
  have hAz1_0 : 0 ≤ A_z1 := by positivity
  have hAz2_0 : 0 ≤ A_z2 := by positivity
  -- Cellwise L² bound on Z₁ (`n < N / 4 - 1`)
  have hcell_z1 : ∀ m ∈ Finset.Ico (3 * N / 4 + 2) N, ∀ n ∈ Finset.Ico 0 (N / 4 - 1),
      l2NormOn (T.rect m n) w ≤ A_z1 := by
    intro m hm n hn
    have hm1 : 3 * N / 4 + 1 ≤ m := by have := Finset.mem_Ico.mp hm; omega
    have hmN : m < N := (Finset.mem_Ico.mp hm).2
    have hn2 : n ≤ N / 4 - 2 := by have := Finset.mem_Ico.mp hn; omega
    have hnN : n < N := by omega
    have hapel : l2NormOn (T.rect m n) w ≤
        Real.sqrt (apelL2Const k) * ∑ r ∈ Finset.range (k + 2),
          (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
            l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E32) := by
      rw [show w = -(fun q ↦ E32 q - T.lagrangeInterp k E32 q) by ext q; dsimp [w]; ring,
        l2NormOn_neg]
      exact l2NormOn_sub_lagrangeInterp_rect_le hT hk (by rw [hTN]; exact hmN)
        (by rw [hTN]; exact hnN) hE32_smooth
    have hhx_le : T.hx m ≤ (tau / p) * μ₁⁻¹ :=
      (hx_anti_right h le_rfl hm1 (by omega)).trans (hx_right_penult_bounds h).2
    have hsx : Real.sqrt (T.hx m) ≤ Real.sqrt (tau / p) * μ₁ ^ (-(1 / 2 : ℝ)) := by
      refine (Real.sqrt_le_sqrt hhx_le).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.rpow_neg hμ₁_pos.le,
        ← Real.sqrt_eq_rpow]
    have hhy_le : T.hy n ≤ (tau / delta) * Real.sqrt ε₁ :=
      (hy_mono_left h hn2 le_rfl).trans (hy_left_penult_bounds h hbeta heps1).2
    have hsy : Real.sqrt (T.hy n) ≤ Real.sqrt (tau / delta) * ε₁ ^ (1 / 4 : ℝ) := by
      refine (Real.sqrt_le_sqrt hhy_le).trans_eq ?_
      rw [Real.sqrt_mul (by positivity)]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hε₁_pos.le]
      norm_num
    have hr_term : ∀ r ∈ Finset.range (k + 2),
        (T.hx m) ^ (k + 1 - r) * (T.hy n) ^ r *
          l2NormOn (T.rect m n) (iteratedPartialDeriv (k + 1 - r) r E32) ≤
          C_u * Gx * Gy * Real.sqrt (tau / p) * Real.sqrt (tau / delta) *
            μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * ((N : ℝ)⁻¹) ^ (k + 1) := by
      intro r hr
      have hr_le : r ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      set l := k + 1 - r
      have hlr : l + r = k + 1 := by omega
      have hl_tau : (l : ℝ) ≤ tau := (Nat.cast_le.mpr (by omega : l ≤ k + 1)).trans htau
      have hr_tau : (r : ℝ) ≤ tau := (Nat.cast_le.mpr hr_le).trans htau
      have hder_pt : ∀ q ∈ T.rect m n,
          |iteratedPartialDeriv l r E32 q| ≤ C_u * ε₁ ^ (-(r : ℝ) / 2) * μ₁ ^ l *
            Real.exp (-p * μ₁ * (1 - T.x (m + 1))) *
            Real.exp (-delta * T.y n / Real.sqrt ε₁) := fun q hq ↦ by
        have hq_cl := hT.rect_subset_unitSquareClosed (by rw [hTN]; exact hmN)
          (by rw [hTN]; exact hnN) hq
        rw [T.rect_def, Set.mem_prod] at hq
        have hqx : q.1 ≤ T.x (m + 1) := hq.1.2
        have hqy : T.y n ≤ q.2 := hq.2.1
        refine (hE32_bd q hq_cl l r hlr.le).trans ?_
        have hexpx : Real.exp (-p * μ₁ * (1 - q.1)) ≤ Real.exp (-p * μ₁ * (1 - T.x (m + 1))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_left hqx 1) (by linarith))
        have hexpy : Real.exp (-delta * q.2 / Real.sqrt ε₁) ≤
            Real.exp (-delta * T.y n / Real.sqrt ε₁) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonpos_left hqy (by linarith)) hsε_pos.le)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexpx (by positivity)) hexpy
          (Real.exp_pos _).le (by positivity)
      have hder_l2 := l2NormOn_rect_le_of_abs_le hT (by rw [hTN]; exact hmN)
        (by rw [hTN]; exact hnN) (by positivity) hder_pt
      have hgrad_x : (T.hx m) ^ l * Real.exp (-p * μ₁ * (1 - T.x (m + 1))) * μ₁ ^ l ≤
          Gx * ((N : ℝ)⁻¹) ^ l := by
        have h1 := mul_le_mul_of_nonneg_right
          (hx_pow_mul_exp_right_le h hl_tau hm1 (by omega)) (pow_nonneg hμ₁_pos.le l)
        refine h1.trans_eq ?_
        rw [← Real.rpow_natCast μ₁ l,
          show Gx * μ₁ ^ (-(l : ℝ)) * (N : ℝ) ^ (-(l : ℝ)) * μ₁ ^ (l : ℝ) =
            Gx * (μ₁ ^ (-(l : ℝ)) * μ₁ ^ (l : ℝ)) * (N : ℝ) ^ (-(l : ℝ)) by ring,
          ← Real.rpow_add hμ₁_pos, neg_add_cancel, Real.rpow_zero, mul_one,
          Real.rpow_neg hNpos.le, Real.rpow_natCast, inv_pow]
      have hgrad_y : (T.hy n) ^ r * Real.exp (-delta * T.y n / Real.sqrt ε₁) *
          ε₁ ^ (-(r : ℝ) / 2) ≤ Gy * ((N : ℝ)⁻¹) ^ r := by
        have h1 := mul_le_mul_of_nonneg_right
          (hy_pow_mul_exp_bottom_le h hr_tau hn2) (Real.rpow_nonneg hε₁_pos.le (-(r : ℝ) / 2))
        refine h1.trans_eq ?_
        rw [show Gy * ε₁ ^ ((r : ℝ) / 2) * (N : ℝ) ^ (-(r : ℝ)) * ε₁ ^ (-(r : ℝ) / 2) =
          Gy * (ε₁ ^ ((r : ℝ) / 2) * ε₁ ^ (-(r : ℝ) / 2)) * (N : ℝ) ^ (-(r : ℝ)) by ring,
          ← Real.rpow_add hε₁_pos, show (r : ℝ) / 2 + -(r : ℝ) / 2 = 0 by ring,
          Real.rpow_zero, mul_one, Real.rpow_neg hNpos.le, Real.rpow_natCast, inv_pow]
      have hpow_comb : ((N : ℝ)⁻¹) ^ l * ((N : ℝ)⁻¹) ^ r = ((N : ℝ)⁻¹) ^ (k + 1) := by
        rw [← pow_add, hlr]
      have hx_nn : 0 ≤ T.hx m := (hT.hx_pos (by rw [hTN]; exact hmN)).le
      have hy_nn : 0 ≤ T.hy n := (hT.hy_pos (by rw [hTN]; exact hnN)).le
      have hmul_nn : 0 ≤ (T.hx m) ^ l * (T.hy n) ^ r :=
        mul_nonneg (pow_nonneg hx_nn l) (pow_nonneg hy_nn r)
      have hgy_nn : 0 ≤ (T.hy n) ^ r * Real.exp (-delta * T.y n / Real.sqrt ε₁) *
          ε₁ ^ (-(r : ℝ) / 2) :=
        mul_nonneg (mul_nonneg (pow_nonneg hy_nn r) (Real.exp_pos _).le)
          (Real.rpow_nonneg hε₁_pos.le (-(r : ℝ) / 2))
      calc (T.hx m) ^ l * (T.hy n) ^ r * l2NormOn (T.rect m n) (iteratedPartialDeriv l r E32)
          ≤ (T.hx m) ^ l * (T.hy n) ^ r * (Real.sqrt (T.hx m) * Real.sqrt (T.hy n) *
              (C_u * ε₁ ^ (-(r : ℝ) / 2) * μ₁ ^ l * Real.exp (-p * μ₁ * (1 - T.x (m + 1))) *
                Real.exp (-delta * T.y n / Real.sqrt ε₁))) :=
            mul_le_mul_of_nonneg_left hder_l2 hmul_nn
        _ = C_u * ((T.hx m) ^ l * Real.exp (-p * μ₁ * (1 - T.x (m + 1))) * μ₁ ^ l) *
              ((T.hy n) ^ r * Real.exp (-delta * T.y n / Real.sqrt ε₁) * ε₁ ^ (-(r : ℝ) / 2)) *
              Real.sqrt (T.hx m) * Real.sqrt (T.hy n) := by ring
        _ ≤ C_u * (Gx * ((N : ℝ)⁻¹) ^ l) * (Gy * ((N : ℝ)⁻¹) ^ r) *
              (Real.sqrt (tau / p) * μ₁ ^ (-(1 / 2 : ℝ))) *
              (Real.sqrt (tau / delta) * ε₁ ^ (1 / 4 : ℝ)) :=
            mul_le_mul (mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_left hgrad_x hCu) hgrad_y hgy_nn (by positivity))
              hsx (Real.sqrt_nonneg _) (by positivity))
              hsy (Real.sqrt_nonneg _) (by positivity)
        _ = C_u * Gx * Gy * Real.sqrt (tau / p) * Real.sqrt (tau / delta) *
              μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) *
              (((N : ℝ)⁻¹) ^ l * ((N : ℝ)⁻¹) ^ r) := by ring
        _ = _ := by rw [hpow_comb]
    refine hapel.trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr_term)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; dsimp [A_z1, C_z1]; push_cast; ring
  -- Cellwise L² bound on Z₂ (`N / 4 - 1 ≤ n < N`)
  have hcell_z2 : ∀ m ∈ Finset.Ico (3 * N / 4 + 2) N, ∀ n ∈ Finset.Ico (N / 4 - 1) N,
      l2NormOn (T.rect m n) w ≤ A_z2 := by
    intro m hm n hn
    have hm1 : 3 * N / 4 + 1 ≤ m := by have := Finset.mem_Ico.mp hm; omega
    have hmN : m < N := (Finset.mem_Ico.mp hm).2
    have hn1 : N / 4 - 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnN : n < N := (Finset.mem_Ico.mp hn).2
    have hpt_v : ∀ r ∈ T.rect m n, |E32 r| ≤ C_u * G_tail * (N : ℝ) ^ (-tau) := fun r hr ↦ by
      have hr_cl := hT.rect_subset_unitSquareClosed (by rw [hTN]; exact hmN)
        (by rw [hTN]; exact hnN) hr
      have hry : T.y (N / 4 - 1) ≤ r.2 :=
        (hT.y_le_y hn1 (by rw [hTN]; omega)).trans
          (by rw [T.rect_def, Set.mem_prod] at hr; exact hr.2.1)
      have h0 := hE32_bd r hr_cl 0 0 (Nat.zero_le _)
      simp only [iteratedPartialDeriv_zero_zero, Nat.cast_zero, neg_zero, zero_div,
        Real.rpow_zero, pow_zero, mul_one] at h0
      have hexpx : Real.exp (-p * μ₁ * (1 - r.1)) ≤ 1 := by
        have hrx1 : r.1 ≤ 1 := (mem_unitSquareClosed_iff.mp hr_cl).2.1
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hrx1))
      have hexpy : Real.exp (-delta * r.2 / Real.sqrt ε₁) ≤ G_tail * (N : ℝ) ^ (-tau) :=
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left hry (by linarith)) hsε_pos.le)).trans
          (exp_y_bottom_trans_le h hbeta heps1)
      refine h0.trans ?_
      calc C_u * Real.exp (-p * μ₁ * (1 - r.1)) * Real.exp (-delta * r.2 / Real.sqrt ε₁)
          ≤ C_u * 1 * (G_tail * (N : ℝ) ^ (-tau)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexpx hCu) hexpy (Real.exp_pos _).le
              (mul_nonneg hCu zero_le_one)
        _ = C_u * G_tail * (N : ℝ) ^ (-tau) := by ring
    have hpt : ∀ q ∈ T.rect m n, |w q| ≤ K_int * (C_u * G_tail * (N : ℝ) ^ (-tau)) :=
      fun q hq ↦ abs_lagrangeInterp_sub_le_on_rect hT hk (by rw [hTN]; exact hmN)
        (by rw [hTN]; exact hnN) hpt_v hq
    refine (l2NormOn_rect_le_of_abs_le hT (by rw [hTN]; exact hmN) (by rw [hTN]; exact hnN)
      (by positivity) hpt).trans ?_
    have hhx_le : T.hx m ≤ (tau / p) * μ₁⁻¹ :=
      (hx_anti_right h le_rfl hm1 (by omega)).trans (hx_right_penult_bounds h).2
    have hsx : Real.sqrt (T.hx m) ≤ Real.sqrt (tau / p) * μ₁ ^ (-(1 / 2 : ℝ)) := by
      refine (Real.sqrt_le_sqrt hhx_le).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.rpow_neg hμ₁_pos.le,
        ← Real.sqrt_eq_rpow]
    have hhy_le := (hy_global_bounds h hnN).2
    have hsy : Real.sqrt (T.hy n) ≤ Real.sqrt Hy * Real.sqrt ((N : ℝ)⁻¹) :=
      (Real.sqrt_le_sqrt hhy_le).trans_eq (Real.sqrt_mul hHy_pos.le _)
    have hxy := mul_le_mul hsx hsy (Real.sqrt_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right hxy (by positivity)).trans_eq (by dsimp [A_z2, C_z2]; ring)
  -- Sum squares over Z₁ and Z₂
  have hsq_split : l2NormSqOn (T.subRect (3 * N / 4 + 2) N 0 N) w ≤
      (N : ℝ) ^ 2 * A_z1 ^ 2 + (N : ℝ) ^ 2 * A_z2 ^ 2 := by
    rw [hT.l2NormSqOn_subRect_eq_sum (by omega) (by rw [hTN]) (Nat.zero_le _) (by rw [hTN])
      (fun m hm n hn ↦ hw_int m ((Finset.mem_Ico.mp hm).2.trans_le (by rw [hTN]))
        n ((Finset.mem_Ico.mp hn).2.trans_le (by rw [hTN])))]
    have hsplit_n : ∀ m ∈ Finset.Ico (3 * N / 4 + 2) N,
        (∑ n ∈ Finset.Ico 0 N, l2NormSqOn (T.rect m n) w) =
          (∑ n ∈ Finset.Ico 0 (N / 4 - 1), l2NormSqOn (T.rect m n) w) +
          (∑ n ∈ Finset.Ico (N / 4 - 1) N, l2NormSqOn (T.rect m n) w) :=
      fun m _ ↦ (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm
    rw [Finset.sum_congr rfl hsplit_n, Finset.sum_add_distrib]
    have hb1 : ∑ m ∈ Finset.Ico (3 * N / 4 + 2) N, ∑ n ∈ Finset.Ico 0 (N / 4 - 1),
        l2NormSqOn (T.rect m n) w ≤ (N : ℝ) ^ 2 * A_z1 ^ 2 := by
      have hle : ∑ m ∈ Finset.Ico (3 * N / 4 + 2) N, ∑ n ∈ Finset.Ico 0 (N / 4 - 1),
          l2NormSqOn (T.rect m n) w ≤
          ∑ _p ∈ Finset.Ico (3 * N / 4 + 2) N ×ˢ Finset.Ico 0 (N / 4 - 1), A_z1 ^ 2 := by
        rw [Finset.sum_product]
        refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ ?_
        rw [← sq_l2NormOn]
        exact pow_le_pow_left₀ (l2NormOn_nonneg _ _) (hcell_z1 m hm n hn) 2
      refine hle.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.card_Ico, Nat.card_Ico]
      have hcard : (((N - (3 * N / 4 + 2)) * (N / 4 - 1 - 0) : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast (Nat.mul_le_mul (Nat.sub_le N _) (by omega : N / 4 - 1 - 0 ≤ N)).trans_eq
          (sq N).symm
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have hb2 : ∑ m ∈ Finset.Ico (3 * N / 4 + 2) N, ∑ n ∈ Finset.Ico (N / 4 - 1) N,
        l2NormSqOn (T.rect m n) w ≤ (N : ℝ) ^ 2 * A_z2 ^ 2 := by
      have hle : ∑ m ∈ Finset.Ico (3 * N / 4 + 2) N, ∑ n ∈ Finset.Ico (N / 4 - 1) N,
          l2NormSqOn (T.rect m n) w ≤
          ∑ _p ∈ Finset.Ico (3 * N / 4 + 2) N ×ˢ Finset.Ico (N / 4 - 1) N, A_z2 ^ 2 := by
        rw [Finset.sum_product]
        refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ ?_
        rw [← sq_l2NormOn]
        exact pow_le_pow_left₀ (l2NormOn_nonneg _ _) (hcell_z2 m hm n hn) 2
      refine hle.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.card_Ico, Nat.card_Ico]
      have hcard : (((N - (3 * N / 4 + 2)) * (N - (N / 4 - 1)) : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast (Nat.mul_le_mul (Nat.sub_le N _) (Nat.sub_le N _)).trans_eq (sq N).symm
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    exact add_le_add hb1 hb2
  have hl2_tot : l2NormOn (T.subRect (3 * N / 4 + 2) N 0 N) w ≤
      (N : ℝ) * A_z1 + (N : ℝ) * A_z2 := by
    rw [l2NormOn_def]
    have hsq_le : (N : ℝ) ^ 2 * A_z1 ^ 2 + (N : ℝ) ^ 2 * A_z2 ^ 2 ≤
        ((N : ℝ) * A_z1 + (N : ℝ) * A_z2) ^ 2 := by
      have hp : 0 ≤ 2 * ((N : ℝ) * A_z1) * ((N : ℝ) * A_z2) := by positivity
      linarith [show ((N : ℝ) * A_z1 + (N : ℝ) * A_z2) ^ 2 =
        (N : ℝ) ^ 2 * A_z1 ^ 2 + (N : ℝ) ^ 2 * A_z2 ^ 2 +
          2 * ((N : ℝ) * A_z1) * ((N : ℝ) * A_z2) by ring]
    exact (Real.sqrt_le_sqrt (hsq_split.trans hsq_le)).trans_eq (Real.sqrt_sq (by positivity))
  have hpow1 : (N : ℝ) * (((N : ℝ)⁻¹) ^ (k + 1)) = (N : ℝ) ^ (-(k : ℝ)) := by
    rw [pow_succ, show (N : ℝ) * (((N : ℝ)⁻¹) ^ k * (N : ℝ)⁻¹) =
      ((N : ℝ) * (N : ℝ)⁻¹) * ((N : ℝ)⁻¹) ^ k by ring,
      mul_inv_cancel₀ hNpos.ne', one_mul, inv_pow, ← Real.rpow_natCast (N : ℝ) k,
      Real.rpow_neg hNpos.le]
  have hpow2 : (N : ℝ) * Real.sqrt ((N : ℝ)⁻¹) * (N : ℝ) ^ (-tau) =
      (N : ℝ) ^ ((1 / 2 : ℝ) - tau) := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le,
      show (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-tau) =
        (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-tau) by rw [Real.rpow_one],
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; ring
  have hrew : (N : ℝ) * A_z1 + (N : ℝ) * A_z2 =
      C_z1 * (μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) +
      C_z2 * (μ₁ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau)) := by
    calc (N : ℝ) * A_z1 + (N : ℝ) * A_z2
        = C_z1 * μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * ((N : ℝ) * (((N : ℝ)⁻¹) ^ (k + 1))) +
          C_z2 * μ₁ ^ (-(1 / 2 : ℝ)) * ((N : ℝ) * Real.sqrt ((N : ℝ)⁻¹) * (N : ℝ) ^ (-tau)) := by
          dsimp [A_z1, A_z2]; ring
      _ = _ := by rw [hpow1, hpow2]; ring
  rw [hrew] at hl2_tot
  have ht1_0 : 0 ≤ μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) := by positivity
  have ht2_0 : 0 ≤ μ₁ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau) := by positivity
  have hle1 : C_z1 * (μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) ≤
      (C_z1 + C_z2 + 1) * (μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith) ht1_0
  have hle2 : C_z2 * (μ₁ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau)) ≤
      (C_z1 + C_z2 + 1) * (μ₁ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau)) :=
    mul_le_mul_of_nonneg_right (by linarith) ht2_0
  calc l2NormOn (T.subRect (3 * N / 4 + 2) N 0 N) w
      ≤ C_z1 * (μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) +
        C_z2 * (μ₁ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau)) := hl2_tot
    _ ≤ (C_z1 + C_z2 + 1) * (μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) +
        (C_z1 + C_z2 + 1) * (μ₁ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau)) :=
      add_le_add hle1 hle2
    _ = _ := by ring

/-- Unified assembly of Strips `M₁ + M₂ + M₃ + M₄` for any right-corner layer component `v` whose
Strip `M₄` Lagrange error satisfies the $L^2$ bound of `strip4_l2_e32_le`. -/
private lemma convection_corner_of_strip4_l2 (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta C_u C_l2 : ℝ)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ M.maxB) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) (hCl2 : 0 < C_l2) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {v χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContinuousOn v unitSquareClosed →
      (∀ q ∈ unitSquareClosed, |v q| ≤ C_u * Real.exp (-p * mu1 lam beta ε₁ ε₂ * (1 - q.1))) →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      l2NormOn (T.subRect (3 * N / 4 + 2) N 0 N) (fun q ↦ T.lagrangeInterp k v q - v q) ≤
        C_l2 * ((mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) *
            (N : ℝ) ^ (-(k : ℝ)) +
          (mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau)) →
      T.MemFiniteElementSpace k χ →
      |ε₂ * ∫ q in unitSquareOpen,
          (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| ≤
        C * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
  have hbMax : 0 < M.maxB := hlam.trans_le hlb
  have hB0 : 0 ≤ supNormUnit1D M.b := (abs_nonneg (M.b 0)).trans
    (abs_le_supNormUnit1D hb ⟨le_rfl, zero_le_one⟩)
  obtain ⟨C_M1, hCM1_pos, hM1⟩ :=
    convection_strip1_exp_le M k tau p delta lam beta C_u hb hk htau hp0 hdelta hlam hbeta hCu
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ :=
    convection_transition_strips_le M k tau p delta lam beta C_u hb hk htau hp0 hdelta hlam hlb
      hbeta hCu
  let C_M4 : ℝ := supNormUnit1D M.b * C_l2 * lam ^ (-(1 / 2 : ℝ)) * (beta ^ (1 / 4 : ℝ) + 1)
  have hCM4_0 : 0 ≤ C_M4 := mul_nonneg (mul_nonneg (mul_nonneg hB0 hCl2.le) (by positivity))
    (by positivity)
  refine ⟨C_M1 + C_tr + C_M4 + 1, by linarith, ?_⟩
  intro N ε₁ ε₂ v χ hε₂ h hv_cont hv_bd T hl2_m4 hχ
  have hT_eq : T = bakhvalovMesh N tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def M N tau p delta lam beta ε₁ ε₂
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh h
  have hTN : T.N = N := by rw [hT_eq, bakhvalovMesh_N]
  have hN8 := h.N_ge_eight; have hN := h.N_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases N_le_mu1_of_params h with ⟨hN1, _, _⟩
  set μ₁ := mu1 lam beta ε₁ ε₂
  have hμ₁_pos : 0 < μ₁ := h.mu1_pos
  have hε₁_pos : 0 < ε₁ := h.eps1_pos
  have hχ_c1 : T.IsPiecewiseC1 χ := hχ.isPiecewiseC1
  have hE0 : 0 ≤ energyNorm ε₁ χ := energyNormOn_nonneg _ _ _
  rcases eps1_and_eps2_le_of_inv_mu0_le hbMax hbeta hε₁_pos hε₂ hN h.inv_mu0_le_inv_N
    with ⟨heps1, _⟩
  have hw_cont : ContinuousOn (fun q ↦ piMod T k v q - v q) unitSquareClosed :=
    (piMod_isPiecewiseC1 hT hk v).1.sub hv_cont
  have hsplit := hT.setIntegral_unitSquareOpen_eq_four_stripsX (i₁ := 3 * N / 4)
    (i₂ := 3 * N / 4 + 1) (i₃ := 3 * N / 4 + 2) (by omega) (by omega) (by rw [hTN]; omega)
    (fun m hm n hn ↦ integrableOn_conv_cell hT hb hw_cont hχ_c1 hm hn)
  simp only [hTN] at hsplit
  have hS1 := hM1 hε₂ h hv_cont hv_bd hχ
  have hS23 := hCtr hε₂ h hv_cont hv_bd hχ
  -- Strip M₄
  have hS4 : |ε₂ * ∫ q in T.subRect (3 * N / 4 + 2) N 0 N,
      (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| ≤
      C_M4 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
    have hcongr : Set.EqOn (fun q ↦ (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q)
        (fun q ↦ (T.lagrangeInterp k v q - v q) * M.b q.1 * partialDerivX χ q)
        (T.subRect (3 * N / 4 + 2) N 0 N) := fun q hq ↦ by
      dsimp only
      have hq_cl := hT.subRect_subset_unitSquareClosed (by rw [hTN]; omega) (by rw [hTN])
        (Nat.zero_le _) (by rw [hTN]) hq
      have hqx : T.x (3 * T.N / 4 + 2) ≤ q.1 := by
        rw [T.subRect_def, Set.mem_prod, ← hTN] at hq; exact hq.1.1
      rw [(piMod_eq_lagrangeInterp_of_ge_right hT (by rw [hTN]; exact hN8) hk v hq_cl hqx).2.2]
    rw [setIntegral_congr_fun (T.measurableSet_subRect _ _ _ _) hcongr]
    have hw4_cont : ContinuousOn (fun q ↦ T.lagrangeInterp k v q - v q) unitSquareClosed :=
      (hT.lagrangeInterp_isPiecewiseQk hk v).isPiecewiseC1.1.sub hv_cont
    have hint := abs_setIntegral_subRect_le_of_l2 hT hb hw4_cont hχ_c1
      (by omega : 3 * N / 4 + 2 ≤ N) (by rw [hTN]) (Nat.zero_le _) (by rw [hTN])
    have hdx_E := l2Norm_dx_le_inv_sqrt_eps1 hε₁_pos χ
    have hcos' : ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ)) ≤
        lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) := by
      calc ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))
          = ε₂ * (ε₁ * μ₁) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.mul_rpow hε₁_pos.le hμ₁_pos.le]; ring
        _ ≤ lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) :=
              eps2_mul_rpow_eps1_mu1_le hlam hbeta hε₁_pos hε₂
    have heps1_rpow : ε₁ ^ (1 / 4 : ℝ) ≤ beta ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have heps1' : ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℝ) := by
        simpa [Real.rpow_intCast] using heps1
      refine (Real.rpow_le_rpow hε₁_pos.le heps1' (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow hbeta.le (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le]
      norm_num
    have hN_z1 : ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) ≤
        beta ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) := by
      calc ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ))
          ≤ (beta ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) * (N : ℝ) ^ (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_right heps1_rpow (by positivity)
        _ = beta ^ (1 / 4 : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(k : ℝ))) := by ring
        _ = beta ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hNpos]; congr 2; ring
    have hN_z2 : (N : ℝ) ^ ((1 / 2 : ℝ) - tau) ≤ (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by
        have : (k : ℝ) + 1 ≤ tau := by exact_mod_cast htau
        linarith)
    have hl2_comb : μ₁ ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
        μ₁ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau) ≤
        μ₁ ^ (-(1 / 2 : ℝ)) * (beta ^ (1 / 4 : ℝ) + 1) *
          (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hN_z1 (Real.rpow_nonneg hμ₁_pos.le (-(1 / 2 : ℝ)))
      have h2 := mul_le_mul_of_nonneg_left hN_z2 (Real.rpow_nonneg hμ₁_pos.le (-(1 / 2 : ℝ)))
      linarith
    have hl2_m4' : l2NormOn (T.subRect (3 * N / 4 + 2) N 0 N)
        (fun q ↦ T.lagrangeInterp k v q - v q) ≤
        C_l2 * μ₁ ^ (-(1 / 2 : ℝ)) * (beta ^ (1 / 4 : ℝ) + 1) *
          (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) :=
      hl2_m4.trans ((mul_le_mul_of_nonneg_left hl2_comb hCl2.le).trans_eq (by ring))
    rw [abs_mul, abs_of_pos hε₂]
    calc ε₂ * |∫ q in T.subRect (3 * N / 4 + 2) N 0 N,
            (T.lagrangeInterp k v q - v q) * M.b q.1 * partialDerivX χ q|
        ≤ ε₂ * (supNormUnit1D M.b *
            (C_l2 * μ₁ ^ (-(1 / 2 : ℝ)) * (beta ^ (1 / 4 : ℝ) + 1) *
              (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ))) *
            (ε₁ ^ (-(1 / 2 : ℝ)) * energyNorm ε₁ χ)) :=
          mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hl2_m4' hB0) hdx_E (l2NormOn_nonneg _ _)
            (mul_nonneg hB0 (by positivity)))) hε₂.le
      _ = (supNormUnit1D M.b * C_l2 * (beta ^ (1 / 4 : ℝ) + 1)) *
            (ε₂ * ε₁ ^ (-(1 / 2 : ℝ)) * μ₁ ^ (-(1 / 2 : ℝ))) *
            (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by ring
      _ ≤ (supNormUnit1D M.b * C_l2 * (beta ^ (1 / 4 : ℝ) + 1)) *
            (lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ)) *
            (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcos'
              (mul_nonneg (mul_nonneg hB0 hCl2.le) (by positivity))) (by positivity)) hE0
      _ = C_M4 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
          dsimp [C_M4]; ring
  rw [hsplit, mul_add, mul_add, mul_add]
  have htri4 : ∀ a₁ a₂ a₃ a₄ : ℝ, |((a₁ + a₂) + a₃) + a₄| ≤ |a₁| + (|a₂| + |a₃|) + |a₄| :=
    fun a₁ a₂ a₃ a₄ ↦ by
      linarith [abs_add_le ((a₁ + a₂) + a₃) a₄, abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]
  have h2_nonneg : 0 ≤ ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) *
      energyNorm ε₁ χ := mul_nonneg (by positivity) hE0
  have hS1' : |ε₂ * ∫ q in T.subRect 0 (3 * N / 4) 0 N,
      (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| ≤
      C_M1 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := hS1
  have hS23' : |ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
      (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| +
      |ε₂ * ∫ q in T.subRect (3 * N / 4 + 1) (3 * N / 4 + 2) 0 N,
      (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q| ≤
      C_tr * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := hS23
  have hdist : (C_M1 + C_tr + C_M4 + 1) * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) *
      energyNorm ε₁ χ =
      C_M1 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ +
      C_tr * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ +
      C_M4 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ +
      ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by ring
  have htri := htri4
    (ε₂ * ∫ q in T.subRect 0 (3 * N / 4) 0 N,
      (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q)
    (ε₂ * ∫ q in T.subRect (3 * N / 4) (3 * N / 4 + 1) 0 N,
      (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q)
    (ε₂ * ∫ q in T.subRect (3 * N / 4 + 1) (3 * N / 4 + 2) 0 N,
      (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q)
    (ε₂ * ∫ q in T.subRect (3 * N / 4 + 2) N 0 N,
      (piMod T k v q - v q) * M.b q.1 * partialDerivX χ q)
  linarith [htri, hS1', hS23', hS4, hdist, h2_nonneg]

end CornerHelpers

/-! ### 2. Lemma 11 (`\label{eq:convection item-V}`): Convection Bounds for $E_{32}$ and $E_{33}$ -/

section Lemma11

/-- **Lemma 11** for `E₃₂` (`\label{eq:convection item-V}`): for `τ ≥ k + 1` on the
Bakhvalov-type mesh `\mathcal{T}`, there exists `C > 0` independent of `N, ε₁, ε₂, E₃₂, χ` such
that `|ε₂ ∫_Ω (π₃₂ E₃₂ - E₃₂) b χ_x| ≤ C ε₂^{1/2} N^{-(k + 1/2)} ‖χ‖_E`. -/
theorem lemma11_convection_e32 (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta C_u : ℝ)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ M.maxB) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E32 χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E32 →
      IsCorner32Bounded E32 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      T.MemFiniteElementSpace k χ →
      |ε₂ * ∫ q in unitSquareOpen,
          (piMod T k E32 q - E32 q) * M.b q.1 * partialDerivX χ q| ≤
        C * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
  obtain ⟨C_l2, hCl2_pos, hl2⟩ :=
    strip4_l2_e32_le k tau p delta M.maxB lam beta C_u hk htau hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C, hC_pos, hC⟩ :=
    convection_corner_of_strip4_l2 M k tau p delta lam beta C_u C_l2 hb hk htau hp0 hdelta hlam
      hlb hbeta hCu hCl2_pos
  refine ⟨C, hC_pos, fun {N ε₁ ε₂ E32 χ} hε₂ h hsm hbd hχ ↦ ?_⟩
  have hv_bd : ∀ q ∈ unitSquareClosed,
      |E32 q| ≤ C_u * Real.exp (-p * mu1 lam beta ε₁ ε₂ * (1 - q.1)) := fun q hq ↦ by
    have h0 := hbd q hq 0 0 (Nat.zero_le _)
    simp only [iteratedPartialDeriv_zero_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
      pow_zero, mul_one] at h0
    have hqy0 : 0 ≤ q.2 := (mem_unitSquareClosed_iff.mp hq).2.2.1
    have hexpy : Real.exp (-delta * q.2 / Real.sqrt ε₁) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hqy0) (Real.sqrt_nonneg _))
    exact h0.trans (mul_le_of_le_one_right (mul_nonneg hCu (Real.exp_pos _).le) hexpy)
  have hm4 : l2NormOn ((M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂).subRect (3 * N / 4 + 2) N 0 N)
      (fun q ↦ (M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂).lagrangeInterp k E32 q - E32 q) ≤
      C_l2 * ((mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
        (mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau)) := by
    rw [TwoParamCoeffs.bakhvalovMesh_def]
    exact hl2 hε₂ h hsm hbd
  exact hC hε₂ h hsm.continuous.continuousOn hv_bd hm4 hχ

/-- **Lemma 11** for `E₃₃` (`\label{eq:convection item-V}`): for `τ ≥ k + 1` on the
Bakhvalov-type mesh `\mathcal{T}`, there exists `C > 0` independent of `N, ε₁, ε₂, E₃₃, χ` such
that `|ε₂ ∫_Ω (π₃₃ E₃₃ - E₃₃) b χ_x| ≤ C ε₂^{1/2} N^{-(k + 1/2)} ‖χ‖_E`. -/
theorem lemma11_convection_e33 (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta C_u : ℝ)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ M.maxB) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E33 χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E33 →
      IsCorner33Bounded E33 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      T.MemFiniteElementSpace k χ →
      |ε₂ * ∫ q in unitSquareOpen,
          (piMod T k E33 q - E33 q) * M.b q.1 * partialDerivX χ q| ≤
        C * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
  obtain ⟨C_l2, hCl2_pos, hl2⟩ :=
    strip4_l2_e32_le k tau p delta M.maxB lam beta C_u hk htau hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C, hC_pos, hC⟩ :=
    convection_corner_of_strip4_l2 M k tau p delta lam beta C_u C_l2 hb hk htau hp0 hdelta hlam
      hlb hbeta hCu hCl2_pos
  refine ⟨C, hC_pos, fun {N ε₁ ε₂ E33 χ} hε₂ h hsm hbd hχ ↦ ?_⟩
  have hv_bd : ∀ q ∈ unitSquareClosed,
      |E33 q| ≤ C_u * Real.exp (-p * mu1 lam beta ε₁ ε₂ * (1 - q.1)) := fun q hq ↦ by
    have h0 := hbd q hq 0 0 (Nat.zero_le _)
    simp only [iteratedPartialDeriv_zero_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
      pow_zero, mul_one] at h0
    have hqy1 : q.2 ≤ 1 := (mem_unitSquareClosed_iff.mp hq).2.2.2
    have hexpy : Real.exp (-delta * (1 - q.2) / Real.sqrt ε₁) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hqy1)) (Real.sqrt_nonneg _))
    exact h0.trans (mul_le_of_le_one_right (mul_nonneg hCu (Real.exp_pos _).le) hexpy)
  have href_sm : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (E33 ∘ reflectY) := by
    have hr : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) reflectY := by
      rw [funext reflectY_def]
      exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
    exact hsm.comp hr
  have href_bd : IsCorner32Bounded (E33 ∘ reflectY) k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u :=
    isCorner33Bounded_iff_comp_reflectY.mp hbd
  have hm4 : l2NormOn ((M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂).subRect (3 * N / 4 + 2) N 0 N)
      (fun q ↦ (M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂).lagrangeInterp k E33 q - E33 q) ≤
      C_l2 * ((mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
        (mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - tau)) := by
    have hN8 := h.N_ge_eight
    rw [TwoParamCoeffs.bakhvalovMesh_def,
      bakhvalov_subRect_l2_reflectY h.four_dvd h.N_pos hk (isRegular_bakhvalovMesh h)
        (by omega) le_rfl E33]
    exact hl2 hε₂ h href_sm href_bd
  exact hC hε₂ h hsm.continuous.continuousOn hv_bd hm4 hχ

/-- **Lemma 11** combined corner bound (`\label{eq:convection item-V}`): bounds the full term `V`
summing the `E₃₂` and `E₃₃` convective errors on any nine-term Assumption 1 decomposition `d`. -/
theorem lemma11_convection_corner (M : TwoParamCoeffs) (k : ℕ)
    (tau p delta lam beta C_u : ℝ)
    (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hlam : 0 < lam) (hlb : lam ≤ M.maxB) (hbeta : 0 < beta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {d : NineTermDecomp} {χ : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.SmoothComponents k →
      d.HasComponentBounds k p (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
      T.MemFiniteElementSpace k χ →
      |ε₂ * (∫ q in unitSquareOpen,
          (piMod T k d.E32 q - d.E32 q) * M.b q.1 * partialDerivX χ q) +
        ε₂ * (∫ q in unitSquareOpen,
          (piMod T k d.E33 q - d.E33 q) * M.b q.1 * partialDerivX χ q)| ≤
        C * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by
  obtain ⟨C₃₂, hC₃₂, h₃₂⟩ :=
    lemma11_convection_e32 M k tau p delta lam beta C_u hb hk htau hp0 hdelta hlam hlb hbeta
      hCu
  obtain ⟨C₃₃, hC₃₃, h₃₃⟩ :=
    lemma11_convection_e33 M k tau p delta lam beta C_u hb hk htau hp0 hdelta hlam hlb hbeta
      hCu
  refine ⟨C₃₂ + C₃₃, add_pos hC₃₂ hC₃₃, fun {N ε₁ ε₂ d χ} hε₂ h hsm hbd hχ ↦ ?_⟩
  set T := M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂
  have hb32 := h₃₂ hε₂ h hsm.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.1 hχ
  have hb33 := h₃₃ hε₂ h hsm.2.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2.1 hχ
  have hdist : (C₃₂ + C₃₃) * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) *
      energyNorm ε₁ χ =
      C₃₂ * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ +
      C₃₃ * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ) - (1 / 2 : ℝ)) * energyNorm ε₁ χ := by ring
  linarith [abs_add_le
    (ε₂ * ∫ q in unitSquareOpen, (piMod T k d.E32 q - d.E32 q) * M.b q.1 * partialDerivX χ q)
    (ε₂ * ∫ q in unitSquareOpen, (piMod T k d.E33 q - d.E33 q) * M.b q.1 * partialDerivX χ q)]

end Lemma11

end Papers.arxiv_2011_12718
end
