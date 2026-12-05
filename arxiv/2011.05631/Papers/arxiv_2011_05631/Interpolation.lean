module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Yanhui Lv, "Supercloseness of
   finite element method on a Bakhvalov-type mesh for a singularly perturbed problem with two
   parameters", arXiv:2011.05631, https://arxiv.org/abs/2011.05631. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05631.Defs
public import Papers.arxiv_2011_05631.Mesh
public import Papers.arxiv_2011_05631.FiniteElement

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interpolation Error Estimates on the Two-Layer Bakhvalov-Type Mesh

Parameter-uniform `L²`, `H¹` seminorm, and energy-norm estimates for the transition-node
projection `P E₁` and the piecewise linear Lagrange interpolant `v^I` on the two-layer
Bakhvalov-type mesh.

## Main declarations

- `projE1_l2Norm_le`, `projE1_energyNorm_le`: Lemma 5, `L²` and energy-norm bounds for the
  transition-node projection `P E₁ = E₁(x_{3N/4+1}) θ_{3N/4+1}`.
- `interp_E0_l2Norm_le`, `interp_E1_l2Norm_le`, `interp_S_l2Norm_le`, `interp_l2Norm_bounds`:
  Lemma 6, `L²(0, 1)` Lagrange interpolation error bounds.
- `interp_E0_h1SemiNorm_le`, `interp_E1_h1SemiNorm_le`, `interp_S_h1SemiNorm_le`,
  `interp_h1SemiNorm_bounds`: Lemma 7, `H¹(0, 1)` seminorm Lagrange interpolation error bounds.
- `interp_energyNorm_le_of_decomp`: Theorem 1, energy-norm Lagrange interpolation error bound from
  the solution decomposition `u = S + E₀ + E₁`.

## Source correspondence

Corresponds to Section 3 of Jin Zhang and Yanhui Lv, *Supercloseness of finite element method on a
Bakhvalov-type mesh for a singularly perturbed problem with two parameters*, `arXiv:2011.05631`
(Lemmas 5–7, Theorem 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open MeasureTheory Set

/-! ### Private Sobolev, mesh, elementwise, and reflection helpers -/

private def contRepL' : H1Unit →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one

private lemma contRep_eq_contRepL' (u : H1Unit) : contRep u = contRepL' u := contRep_def u

private lemma contRep_injective' {u v : H1Unit} (h : ∀ t, contRep u t = contRep v t) : u = v := by
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  ext t; simpa only [contRep_def] using h t

private lemma l2NormSq_smul (r : ℝ) (v : H1Unit) :
    l2NormSq (r • v) = r ^ 2 * l2NormSq v := by
  rw [l2NormSq_def, l2NormSq_def, ← TauCeti.W1p.valueL_apply, map_smul,
    TauCeti.W1p.valueL_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma h1SemiNormSq_smul (r : ℝ) (v : H1Unit) :
    h1SemiNormSq (r • v) = r ^ 2 * h1SemiNormSq v := by
  rw [h1SemiNormSq_def, h1SemiNormSq_def, ← TauCeti.W1p.gradientL_apply, map_smul,
    TauCeti.W1p.gradientL_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma l2Norm_le_of_sq_le {v : H1Unit} {B : ℝ} (hB : 0 ≤ B)
    (h : l2NormSq v ≤ B ^ 2) : l2Norm v ≤ B := by
  rw [l2NormSq_eq_sq] at h
  simpa only [Real.sqrt_sq (l2Norm_nonneg v), Real.sqrt_sq hB] using Real.sqrt_le_sqrt h

private lemma h1SemiNorm_le_of_sq_le {v : H1Unit} {B : ℝ} (hB : 0 ≤ B)
    (h : h1SemiNormSq v ≤ B ^ 2) : h1SemiNorm v ≤ B := by
  rw [h1SemiNormSq_eq_sq] at h
  simpa only [Real.sqrt_sq (h1SemiNorm_nonneg v), Real.sqrt_sq hB] using Real.sqrt_le_sqrt h

private lemma coe_projE1H10_eq {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (E₁ : ℝ → ℝ) :
    (projE1H10 hN hx hx0 hx1 E₁ : H1Unit) =
      E₁ (x ⟨3 * N / 4 + 1, by omega⟩) •
        (hatFunH10 hx hx0 hx1 ⟨3 * N / 4 + 1, by omega⟩ (Nat.succ_pos _) hN : H1Unit) := by
  apply contRep_injective'; intro t
  rw [contRep_projE1H10, projE1_def, contRep_eq_contRepL', map_smul, ContinuousMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, ← contRep_eq_contRepL', coe_hatFunH10, contRep_hatFunH1]

private lemma ae_uIoc_of_ae_Ioo' {a b : ℝ} (hab : a ≤ b) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b → P t := by
  rw [uIoc_of_le hab, ← ae_restrict_iff' measurableSet_Ioc]
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private lemma interpErr_decomp {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) {u S E₀ E₁ : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc (0 : ℝ) 1)) (hS : ContDiffOn ℝ 1 S (Icc (0 : ℝ) 1))
    (hE₀ : ContDiffOn ℝ 1 E₀ (Icc (0 : ℝ) 1)) (hE₁ : ContDiffOn ℝ 1 E₁ (Icc (0 : ℝ) 1))
    (hdecomp : ∀ t ∈ Icc (0 : ℝ) 1, u t = S t + E₀ t + E₁ t) :
    contDiffOn_toH1 hu - lagrangeInterpH1 hx hx0 hx1 u =
      (contDiffOn_toH1 hS - lagrangeInterpH1 hx hx0 hx1 S) +
      (contDiffOn_toH1 hE₀ - lagrangeInterpH1 hx hx0 hx1 E₀) +
      (contDiffOn_toH1 hE₁ - lagrangeInterpH1 hx hx0 hx1 E₁) := by
  have hu_eq : contDiffOn_toH1 hu =
      contDiffOn_toH1 hS + contDiffOn_toH1 hE₀ + contDiffOn_toH1 hE₁ := by
    apply contRep_injective'; intro t
    have hadd : ∀ a b : H1Unit, contRep (a + b) t = contRep a t + contRep b t := fun a b ↦ by
      rw [contRep_eq_contRepL', contRep_eq_contRepL', contRep_eq_contRepL', map_add]; rfl
    rw [hadd, hadd, contRep_contDiffOn_toH1, contRep_contDiffOn_toH1,
      contRep_contDiffOn_toH1, contRep_contDiffOn_toH1]
    exact hdecomp t.1 t.2
  have hI_eq : lagrangeInterpH1 hx hx0 hx1 u =
      lagrangeInterpH1 hx hx0 hx1 S + lagrangeInterpH1 hx hx0 hx1 E₀ +
        lagrangeInterpH1 hx hx0 hx1 E₁ := by
    simp only [lagrangeInterpH1_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdecomp (x i) (mesh_node_mem_Icc hx hx0 hx1 i), add_smul, add_smul]
  rw [hu_eq, hI_eq]; abel

private lemma l2NormSq_sub_lagrangeInterpH1_eq {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) :
    l2NormSq (contDiffOn_toH1 hg - lagrangeInterpH1 hx hx0 hx1 g) =
      ∑ k : Fin N, ∫ t in x k.castSucc..x k.succ,
        (g t - (g (x k.castSucc) +
          ((g (x k.succ) - g (x k.castSucc)) / (x k.succ - x k.castSucc)) *
            (t - x k.castSucc))) ^ 2 := by
  rw [l2NormSq_eq_sum_mesh hx hx0 hx1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
     ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩
  have hval_sub : TauCeti.W1p.value (contDiffOn_toH1 hg - lagrangeInterpH1 hx hx0 hx1 g)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ g t - lagrangeInterp x g t := by
    have h1 : TauCeti.W1p.value (contDiffOn_toH1 hg - lagrangeInterpH1 hx hx0 hx1 g) =
        TauCeti.W1p.value (contDiffOn_toH1 hg) -
          TauCeti.W1p.value (lagrangeInterpH1 hx hx0 hx1 g) := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    filter_upwards [h1 ▸ Lp.coeFn_sub (TauCeti.W1p.value (contDiffOn_toH1 hg))
      (TauCeti.W1p.value (lagrangeInterpH1 hx hx0 hx1 g)),
      value_contDiffOn_toH1_ae hg, value_lagrangeInterpH1_ae hx hx0 hx1 g] with t hst hgt hIt
    rw [hst, Pi.sub_apply, hgt, hIt]
  refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo' hlt.le ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hval_sub,
    ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, lagrangeInterp_eq_on_Icc hx g k ⟨hmem.1.le, hmem.2.le⟩]

private lemma h1SemiNormSq_sub_lagrangeInterpH1_eq {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) :
    h1SemiNormSq (contDiffOn_toH1 hg - lagrangeInterpH1 hx hx0 hx1 g) =
      ∑ k : Fin N, ∫ t in x k.castSucc..x k.succ,
        (deriv g t - (g (x k.succ) - g (x k.castSucc)) / (x k.succ - x k.castSucc)) ^ 2 := by
  rw [h1SemiNormSq_eq_sum_mesh hx hx0 hx1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
     ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩
  have hgrad_sub : TauCeti.W1p.gradient (contDiffOn_toH1 hg - lagrangeInterpH1 hx hx0 hx1 g) =
      TauCeti.W1p.gradient (contDiffOn_toH1 hg) -
        TauCeti.W1p.gradient (lagrangeInterpH1 hx hx0 hx1 g) := by
    rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply]
  refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo' hlt.le ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
    (hgrad_sub ▸ Lp.coeFn_sub (TauCeti.W1p.gradient (contDiffOn_toH1 hg))
      (TauCeti.W1p.gradient (lagrangeInterpH1 hx hx0 hx1 g))),
    ae_restrict_of_ae_restrict_of_subset hsub (gradient_contDiffOn_toH1_ae hg),
    gradient_lagrangeInterpH1_ae_on_Ioo hx hx0 hx1 g k] with t hst hgt hIt
  rw [hst, Pi.sub_apply, hgt, hIt]

private lemma intervalIntegral_sub_endpointLinearInterp_sq_le_linf {a b M : ℝ} (hab : a < b)
    (hM : 0 ≤ M) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hbound : ∀ t ∈ Icc a b, |g t| ≤ M) :
    ∫ t in a..b, (g t - (g a + ((g b - g a) / (b - a)) * (t - a))) ^ 2 ≤
      4 * (b - a) * M ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcont : ContinuousOn (fun t ↦ (g t - (g a + ((g b - g a) / (b - a)) * (t - a))) ^ 2)
      (uIcc a b) := by rw [uIcc_of_le hab.le]; exact (hg.sub (by fun_prop)).pow 2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab.le hcont.intervalIntegrable
    (intervalIntegrable_const (c := 4 * M ^ 2)) fun t ht ↦ by
      set lam : ℝ := (t - a) / (b - a)
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1) hba.le
      have hlam1 : lam ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right ht.2 a)
      have hlin : g a + ((g b - g a) / (b - a)) * (t - a) = (1 - lam) * g a + lam * g b := by
        simp only [lam]; field_simp [hba.ne']; ring
      have hlin_abs : |g a + ((g b - g a) / (b - a)) * (t - a)| ≤ M := by
        rw [hlin]
        calc |(1 - lam) * g a + lam * g b|
            ≤ |(1 - lam) * g a| + |lam * g b| := abs_add_le _ _
          _ = (1 - lam) * |g a| + lam * |g b| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlam1), abs_of_nonneg hlam0]
          _ ≤ (1 - lam) * M + lam * M := add_le_add
              (mul_le_mul_of_nonneg_left (hbound a (left_mem_Icc.mpr hab.le))
                (sub_nonneg.mpr hlam1))
              (mul_le_mul_of_nonneg_left (hbound b (right_mem_Icc.mpr hab.le)) hlam0)
          _ = M := by ring
      have hdiff : |g t - (g a + ((g b - g a) / (b - a)) * (t - a))| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hbound t ht])
      have hsq : (g t - (g a + ((g b - g a) / (b - a)) * (t - a))) ^ 2 ≤ (2 * M) ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdiff
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith

private lemma intervalIntegral_deriv_sub_slope_sq_le {a b M₀ I₁ : ℝ} (hab : a < b) (hM₀ : 0 ≤ M₀)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc a b)) (hg0 : ∀ t ∈ Icc a b, |g t| ≤ M₀)
    (hI₁ : ∫ t in a..b, (deriv g t) ^ 2 ≤ I₁) :
    ∫ t in a..b, (deriv g t - (g b - g a) / (b - a)) ^ 2 ≤
      2 * I₁ + 8 * M₀ ^ 2 * (b - a)⁻¹ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set s : ℝ := (g b - g a) / (b - a)
  have hg1 : ContinuousOn (derivWithin g (Icc a b)) (Icc a b) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hne_b : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc a b → deriv g t = derivWithin g (Icc a b) t := by
    filter_upwards [hne_b] with t htb ht
    rw [uIoc_of_le hab.le] at ht
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htb))).symm
  have hint_w : IntervalIntegrable (fun t ↦ (derivWithin g (Icc a b) t) ^ 2) volume a b :=
    (by rw [uIcc_of_le hab.le]; exact hg1.pow 2 : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hint_sw : IntervalIntegrable (fun t ↦ (derivWithin g (Icc a b) t - s) ^ 2) volume a b :=
    (by rw [uIcc_of_le hab.le]; exact (hg1.sub continuousOn_const).pow 2 :
      ContinuousOn _ (uIcc a b)).intervalIntegrable
  have h1 : ∫ t in a..b, (deriv g t - s) ^ 2 = ∫ t in a..b, (derivWithin g (Icc a b) t - s) ^ 2 :=
    intervalIntegral.integral_congr_ae (hae.mono fun t ht hmem ↦ by rw [ht hmem])
  have h2 : ∫ t in a..b, (deriv g t) ^ 2 = ∫ t in a..b, (derivWithin g (Icc a b) t) ^ 2 :=
    intervalIntegral.integral_congr_ae (hae.mono fun t ht hmem ↦ by rw [ht hmem])
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab.le hint_sw
    ((hint_w.const_mul 2).add (intervalIntegrable_const (c := 2 * s ^ 2)))
    fun t _ ↦ by nlinarith [sq_nonneg (derivWithin g (Icc a b) t + s)]
  rw [intervalIntegral.integral_add (hint_w.const_mul 2)
      (intervalIntegrable_const (c := 2 * s ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, ← h2,
    ← h1] at hmono
  have hb0 := hg0 b (right_mem_Icc.mpr hab.le); have ha0 := hg0 a (left_mem_Icc.mpr hab.le)
  have hdiff_sq : (g b - g a) ^ 2 ≤ 4 * M₀ ^ 2 := by
    have hgb : |g b - g a| ≤ 2 * M₀ := (abs_sub _ _).trans (by linarith)
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * M₀)).mpr hgb
    rw [sq_abs] at hsq; linarith
  have hs_term : (b - a) * (2 * s ^ 2) ≤ 8 * M₀ ^ 2 * (b - a)⁻¹ := by
    rw [show (b - a) * (2 * s ^ 2) = 2 * (g b - g a) ^ 2 * (b - a)⁻¹ by
      simp only [s]; field_simp [hba.ne']]
    nlinarith [inv_pos.mpr hba]
  linarith

private lemma intervalIntegral_deriv_sq_le_of_exp_left {a b C_0 p μ₀ : ℝ} (hab : a < b)
    (hC0 : 0 < C_0) (hp : 0 < p) (hμ₀ : 0 < μ₀) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, |deriv g t| ≤ C_0 * μ₀ * Real.exp (-p * μ₀ * t)) :
    ∫ t in a..b, (deriv g t) ^ 2 ≤ (C_0 ^ 2 / (2 * p)) * μ₀ * Real.exp (-p * μ₀ * a) ^ 2 := by
  have hg1 : ContinuousOn (derivWithin g (Icc a b)) (Icc a b) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hne_a : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
  have hne_b : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
  have hcongr : ∫ t in a..b, (deriv g t) ^ 2 = ∫ t in a..b, (derivWithin g (Icc a b) t) ^ 2 :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [hne_b] with t htb ht
      rw [uIoc_of_le hab.le] at ht
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htb))])
  have hint_w : IntervalIntegrable (fun t ↦ (derivWithin g (Icc a b) t) ^ 2) volume a b :=
    (by rw [uIcc_of_le hab.le]; exact hg1.pow 2 : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hint_e : IntervalIntegrable
      (fun t ↦ C_0 ^ 2 * μ₀ ^ 2 * Real.exp (-(2 * p * μ₀) * t)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hmono := intervalIntegral.integral_mono_ae_restrict (μ := volume) hab.le hint_w hint_e (by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne_a, hne_b] with t hta htb ht
    have hopen : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hopen.1 hopen.2)]
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hd t hopen)
    rw [sq_abs, mul_pow, mul_pow, ← Real.exp_nat_mul] at hsq
    simpa only [Nat.cast_ofNat, show (2 : ℝ) * (-p * μ₀ * t) = -(2 * p * μ₀) * t by ring]
      using hsq)
  rw [intervalIntegral.integral_const_mul] at hmono
  set c : ℝ := 2 * p * μ₀
  have hc : 0 < c := by positivity
  have hftc : ∫ t in a..b, Real.exp (-c * t) ≤ Real.exp (-c * a) / c := by
    have hdF : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s ↦ -Real.exp (-c * s) / c) (Real.exp (-c * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
        simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (-c)).exp)
      convert (h1.neg).div_const c using 1; field_simp [hc.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF
      ((by fun_prop : Continuous fun s ↦ Real.exp (-c * s)).intervalIntegrable a b)]
    have hpos : 0 < Real.exp (-c * b) / c := div_pos (Real.exp_pos _) hc
    linarith [show -Real.exp (-c * b) / c - -Real.exp (-c * a) / c =
      Real.exp (-c * a) / c - Real.exp (-c * b) / c by ring]
  have heq : Real.exp (-c * a) = Real.exp (-p * μ₀ * a) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; simp only [c]; push_cast; ring
  rw [hcongr]
  calc ∫ t in a..b, (derivWithin g (Icc a b) t) ^ 2
      ≤ C_0 ^ 2 * μ₀ ^ 2 * ∫ t in a..b, Real.exp (-c * t) := hmono
    _ ≤ C_0 ^ 2 * μ₀ ^ 2 * (Real.exp (-c * a) / c) :=
        mul_le_mul_of_nonneg_left hftc (by positivity)
    _ = (C_0 ^ 2 / (2 * p)) * μ₀ * Real.exp (-p * μ₀ * a) ^ 2 := by
        rw [heq]; simp only [c]; field_simp [hp.ne', hμ₀.ne']

private lemma sum_meshSize_eq_one {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) :
    ∑ k : Fin N, (x k.succ - x k.castSucc) = 1 := by
  let f : ℕ → ℝ := fun i ↦ if hi : i < N + 1 then x ⟨i, hi⟩ else 0
  have h1 : ∑ k : Fin N, (x k.succ - x k.castSucc) = ∑ k ∈ Finset.range N, (f (k + 1) - f k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1) - f k) N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [f, k.isLt]; rfl
  rw [h1, Finset.sum_range_sub f N]
  simp [f, show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N from rfl,
    show (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 from rfl, hx1, hx0]

private lemma bakhvalov_step_eq_meshSize (τ p μ₀ μ₁ : ℝ) {N : ℕ} (k : Fin N) :
    bakhvalovFin τ p μ₀ μ₁ N k.succ - bakhvalovFin τ p μ₀ μ₁ N k.castSucc =
      meshSize τ p μ₀ μ₁ N k.1 := by
  rw [bakhvalovFin_apply, bakhvalovFin_apply, meshSize_def]; rfl

private lemma card_filter_fin_le {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ) ≤ (N : ℝ) := by
  have hc : (Finset.univ.filter P).card ≤ (Finset.univ : Finset (Fin N)).card :=
    Finset.card_filter_le _ _
  rw [Finset.card_univ, Fintype.card_fin] at hc; exact_mod_cast hc

private lemma rpow_neg_tau_le {τ a : ℝ} (hτ : 5 / 2 ≤ τ) (ha : 1 ≤ a) :
    a ^ (-τ) ≤ a ^ (-(5 / 2 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le ha (by linarith)

private lemma rpow_sq_aux {a : ℝ} (ha : 0 < a) :
    (a ^ (5 / 2 : ℝ)) ^ 2 = a ^ (5 : ℕ) ∧ (a ^ (-(5 / 2 : ℝ))) ^ 2 = a ^ (-5 : ℤ) ∧
    (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ (3 : ℕ) ∧ (a ^ (-(3 / 2 : ℝ))) ^ 2 = a ^ (-3 : ℤ) :=
  ⟨by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le]; norm_num,
   by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le]; norm_num,
   by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le]; norm_num,
   by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le]; norm_num⟩

private lemma bakhvalovNode_reflect (τ p μ₀ μ₁ : ℝ) {N i : ℕ} (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hi : i ≤ N) :
    1 - bakhvalovNode τ p μ₀ μ₁ N (N - i) = bakhvalovNode τ p μ₁ μ₀ N i := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsub : ((N - i : ℕ) : ℝ) / (N : ℝ) = 1 - (i : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hi]; field_simp [hN0]
  by_cases h1 : i ≤ N / 4
  · rw [bakhvalovNode_eq_right_of_mem τ p μ₀ μ₁ hN hdiv4 (by omega),
      bakhvalovNode_eq_left_of_le τ p μ₁ μ₀ h1, hsub, meshGenPhi1_def, meshGenPhi0_def]
    ring_nf
  · by_cases h2 : i ≤ 3 * N / 4
    · rw [bakhvalovNode_eq_middle_of_mem τ p μ₀ μ₁ hN hdiv4 (by omega) (by omega),
        bakhvalovNode_eq_middle_of_mem τ p μ₁ μ₀ hN hdiv4 (by omega) h2, hsub]
      ring
    · rw [bakhvalovNode_eq_left_of_le τ p μ₀ μ₁ (by omega),
        bakhvalovNode_eq_right_of_mem τ p μ₁ μ₀ hN hdiv4 (by omega), hsub,
        meshGenPhi0_def, meshGenPhi1_def]

private lemma l2NormSq_lagrangeInterp_reflect {N : ℕ} {x y : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1)
    (hy : StrictMono y) (hy0 : y 0 = 0) (hy1 : y (Fin.last N) = 1)
    (hxy : ∀ j : Fin (N + 1), y j = 1 - x j.rev)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hg' : ContDiffOn ℝ 1 (fun t ↦ g (1 - t)) (Icc (0 : ℝ) 1)) :
    l2NormSq (contDiffOn_toH1 hg - lagrangeInterpH1 hx hx0 hx1 g) =
      l2NormSq (contDiffOn_toH1 hg' - lagrangeInterpH1 hy hy0 hy1 (fun t ↦ g (1 - t))) := by
  rw [l2NormSq_sub_lagrangeInterpH1_eq hx hx0 hx1 hg,
    l2NormSq_sub_lagrangeInterpH1_eq hy hy0 hy1 hg', ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : y k.castSucc = 1 - x (Fin.revPerm k).succ := by
    rw [hxy]; congr 2; ext; dsimp [Fin.revPerm]; omega
  have h2 : y k.succ = 1 - x (Fin.revPerm k).castSucc := by
    rw [hxy]; congr 2; ext; dsimp [Fin.revPerm]; omega
  set a := x (Fin.revPerm k).castSucc
  set b := x (Fin.revPerm k).succ
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hx Fin.castSucc_lt_succ))
  rw [h1, h2]
  have hcomp := intervalIntegral.integral_comp_sub_left (a := 1 - b) (b := 1 - a) (d := (1 : ℝ))
    (f := fun s ↦ (g s - (g a + ((g b - g a) / (b - a)) * (s - a))) ^ 2)
  simp only [sub_sub_cancel] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show 1 - (1 - a) = a by ring, show 1 - (1 - b) = b by ring,
    show 1 - a - (1 - b) = b - a by ring]
  congr 1; field_simp [hba]; ring

private lemma h1SemiNormSq_lagrangeInterp_reflect {N : ℕ} {x y : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1)
    (hy : StrictMono y) (hy0 : y 0 = 0) (hy1 : y (Fin.last N) = 1)
    (hxy : ∀ j : Fin (N + 1), y j = 1 - x j.rev)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hg' : ContDiffOn ℝ 1 (fun t ↦ g (1 - t)) (Icc (0 : ℝ) 1)) :
    h1SemiNormSq (contDiffOn_toH1 hg - lagrangeInterpH1 hx hx0 hx1 g) =
      h1SemiNormSq (contDiffOn_toH1 hg' - lagrangeInterpH1 hy hy0 hy1 (fun t ↦ g (1 - t))) := by
  rw [h1SemiNormSq_sub_lagrangeInterpH1_eq hx hx0 hx1 hg,
    h1SemiNormSq_sub_lagrangeInterpH1_eq hy hy0 hy1 hg', ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : y k.castSucc = 1 - x (Fin.revPerm k).succ := by
    rw [hxy]; congr 2; ext; dsimp [Fin.revPerm]; omega
  have h2 : y k.succ = 1 - x (Fin.revPerm k).castSucc := by
    rw [hxy]; congr 2; ext; dsimp [Fin.revPerm]; omega
  set a := x (Fin.revPerm k).castSucc
  set b := x (Fin.revPerm k).succ
  have hlt : a < b := hx Fin.castSucc_lt_succ
  rw [h1, h2]
  have hcomp := intervalIntegral.integral_comp_sub_left (a := 1 - b) (b := 1 - a) (d := (1 : ℝ))
    (f := fun s ↦ (deriv g s - (g b - g a) / (b - a)) ^ 2)
  simp only [sub_sub_cancel] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo' (by linarith) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hs_oo : 1 - t ∈ Ioo (0 : ℝ) 1 := by
    have ha := (mesh_node_mem_Icc hx hx0 hx1 (Fin.revPerm k).castSucc).1
    have hb := (mesh_node_mem_Icc hx hx0 hx1 (Fin.revPerm k).succ).2
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hdg : HasDerivAt g (deriv g (1 - t)) (1 - t) :=
    ((hg.differentiableOn one_ne_zero (1 - t) (Ioo_subset_Icc_self hs_oo)).differentiableAt
      (Icc_mem_nhds hs_oo.1 hs_oo.2)).hasDerivAt
  have hdg' : deriv (fun r ↦ g (1 - r)) t = -deriv g (1 - t) := by
    have hc : HasDerivAt (fun r ↦ g (1 - r)) (deriv g (1 - t) * (-1)) t :=
      HasDerivAt.comp t hdg ((hasDerivAt_id' t).const_sub 1)
    simpa only [mul_neg, mul_one] using hc.deriv
  rw [hdg', show 1 - (1 - a) = a by ring, show 1 - (1 - b) = b by ring,
    show 1 - a - (1 - b) = b - a by ring]
  ring

private lemma contDiffOn_reflect_two {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (fun t ↦ g (1 - t)) (Icc (0 : ℝ) 1) :=
  hg.comp (contDiffOn_const.sub contDiffOn_id) fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma deriv_reflect_Ioo {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun s ↦ g (1 - s)) t = -deriv g (1 - t) ∧
      iteratedDeriv 2 (fun s ↦ g (1 - s)) t = iteratedDeriv 2 g (1 - t) := by
  have h1 : ∀ r ∈ Ioo (0 : ℝ) 1, deriv (fun s ↦ g (1 - s)) r = -deriv g (1 - r) := fun r hr ↦ by
    have h1r : 1 - r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hd : HasDerivAt g (deriv g (1 - r)) (1 - r) :=
      (((hg.of_le one_le_two).differentiableOn one_ne_zero (1 - r)
        (Ioo_subset_Icc_self h1r)).differentiableAt (Icc_mem_nhds h1r.1 h1r.2)).hasDerivAt
    have hc : HasDerivAt (fun s ↦ g (1 - s)) (deriv g (1 - r) * (-1)) r :=
      HasDerivAt.comp r hd ((hasDerivAt_id' r).const_sub 1)
    simpa only [mul_neg, mul_one] using hc.deriv
  refine ⟨h1 t ht, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (fun s ↦ g (1 - s)) =ᶠ[nhds t] fun r ↦ -deriv g (1 - r) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) h1
  rw [hev.deriv_eq]
  have h1t : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcd1 : ContDiffOn ℝ 1 (deriv g) (Ioo (0 : ℝ) 1) :=
    ((contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mp
      (hg.mono Ioo_subset_Icc_self)).2.2.congr
      fun s hs ↦ (derivWithin_of_isOpen isOpen_Ioo hs).symm
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) (1 - t)) (1 - t) :=
    ((hcd1.differentiableOn one_ne_zero (1 - t) h1t).differentiableAt
      (isOpen_Ioo.mem_nhds h1t)).hasDerivAt
  have hc2 : HasDerivAt (fun r ↦ -deriv g (1 - r)) (-(deriv (deriv g) (1 - t) * (-1))) t :=
    (HasDerivAt.comp t hd2 ((hasDerivAt_id' t).const_sub 1)).neg
  simpa only [mul_neg, mul_one, neg_neg] using hc2.deriv

/-! ### 1. Lemma 5: `L²` and Energy Norm of `P E₁` -/

private lemma projE1_node_sq_le {p τ C_E μ₀ μ₁ : ℝ} {N : ℕ} {E₁ : ℝ → ℝ}
    (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hCE : 0 < C_E) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4)
    (hE₁ : ∀ x ∈ Icc (0 : ℝ) 1, |E₁ x| ≤ C_E * Real.exp (-p * μ₁ * (1 - x))) :
    (E₁ (bakhvalovFin τ p μ₀ μ₁ N ⟨3 * N / 4 + 1, by omega⟩)) ^ 2 ≤
      (C_E * (5 : ℝ) ^ τ) ^ 2 * (N : ℝ) ^ (-5 : ℤ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have h1 := hE₁ _ (mesh_node_mem_Icc hx (bakhvalovFin_zero τ p μ₀ μ₁ N)
    (bakhvalovFin_last τ p μ₀ μ₁ hN) ⟨3 * N / 4 + 1, by omega⟩)
  have h2 := exp_neg_right_transition_next (τ := τ) (p := p) (μ₀ := μ₀) hp (by linarith) hN hdiv4
    hμ₁ hinv₁
  have h3 := rpow_neg_tau_le hτ hN1
  have habs : |E₁ (bakhvalovFin τ p μ₀ μ₁ N ⟨3 * N / 4 + 1, by omega⟩)| ≤
      C_E * (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
    calc |E₁ (bakhvalovFin τ p μ₀ μ₁ N ⟨3 * N / 4 + 1, by omega⟩)|
        ≤ C_E * Real.exp (-p * μ₁ * (1 - bakhvalovFin τ p μ₀ μ₁ N ⟨3 * N / 4 + 1, by omega⟩)) :=
          h1
      _ = C_E * Real.exp (-p * μ₁ * (1 - bakhvalovNode τ p μ₀ μ₁ N (3 * N / 4 + 1))) := by
          rw [bakhvalovFin_apply]
      _ ≤ C_E * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ)) := mul_le_mul_of_nonneg_left h2 hCE.le
      _ ≤ C_E * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hCE.le
      _ = C_E * (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by ring
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs
  rwa [sq_abs, mul_pow, (rpow_sq_aux hNpos).2.1] at hsq

/-- `L²` norm estimate for the transition-node projection `P E₁`:
`‖P E₁‖ ≤ C N^{-3}` uniformly in `μ₀, μ₁, N, E₁`. -/
theorem projE1_l2Norm_le {p τ C_E : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hCE : 0 < C_E) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {E₁ : ℝ → ℝ}
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Icc (0 : ℝ) 1, |E₁ x| ≤ C_E * Real.exp (-p * μ₁ * (1 - x))) →
      l2Norm
        (projE1H10 (by omega)
          (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ_le.trans hinv₀)
            hσ₀ hσ₁)
          (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) E₁ : H1Unit) ≤
        C * (N : ℝ) ^ (-3 : ℤ) := by
  have hτ_pos : 0 < τ := by linarith
  refine ⟨C_E * (5 : ℝ) ^ τ * Real.sqrt (5 * τ / (3 * p)), by positivity, ?_⟩
  intro μ₀ μ₁ N E₁ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hE₁
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ_le.trans hinv₀
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
  have hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  apply l2Norm_le_of_sq_le (by positivity)
  have hE_sq := projE1_node_sq_le hp hτ hCE hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ hE₁
  have hh1 := (meshSize_three_quarters_bounds (μ₀ := μ₀) hp hτ_pos.le hN hdiv4 hμ₁ hinv₁).2
  have hh2 := (meshSize_three_quarters_add_one_bounds (μ₀ := μ₀) hp hτ_pos.le hN hdiv4 hμ₁ hinv₁).2
    |>.trans (mul_le_mul_of_nonneg_left hinv₁ (by positivity))
  have hh_sum : (meshSize τ p μ₀ μ₁ N (3 * N / 4) + meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1)) / 3 ≤
      (5 * τ / (3 * p)) * (N : ℝ)⁻¹ := by
    calc _ ≤ ((4 * τ / p) * (N : ℝ)⁻¹ + (τ / p) * (N : ℝ)⁻¹) / 3 := by linarith
      _ = (5 * τ / (3 * p)) * (N : ℝ)⁻¹ := by ring
  have hN6 : (N : ℝ) ^ (-5 : ℤ) * (N : ℝ)⁻¹ = ((N : ℝ) ^ (-3 : ℤ)) ^ 2 := by
    rw [← zpow_neg_one, ← zpow_add₀ hNpos.ne', ← zpow_natCast ((N : ℝ) ^ (-3 : ℤ)) 2, ← zpow_mul]
    norm_num
  have hsum_nn : 0 ≤ (meshSize τ p μ₀ μ₁ N (3 * N / 4) +
      meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1)) / 3 := by
    have := meshSize_pos hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (i := 3 * N / 4)
    have := meshSize_pos hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (i := 3 * N / 4 + 1)
    linarith
  have hsub : 3 * N / 4 + 1 - 1 = 3 * N / 4 := by omega
  have hl2_sq : l2NormSq (projE1H10 (by omega) hx hx0 hx1 E₁ : H1Unit) =
      (E₁ (bakhvalovFin τ p μ₀ μ₁ N ⟨3 * N / 4 + 1, by omega⟩)) ^ 2 *
        ((meshSize τ p μ₀ μ₁ N (3 * N / 4) + meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1)) / 3) := by
    rw [coe_projE1H10_eq, l2NormSq_smul, l2NormSq_hatFunH10]
    simp only [bakhvalovFin_apply, meshSize_def, hsub]
  rw [hl2_sq]
  calc _ ≤ ((C_E * (5 : ℝ) ^ τ) ^ 2 * (N : ℝ) ^ (-5 : ℤ)) * ((5 * τ / (3 * p)) * (N : ℝ)⁻¹) :=
        mul_le_mul hE_sq hh_sum hsum_nn (by positivity)
    _ = (C_E * (5 : ℝ) ^ τ) ^ 2 * (5 * τ / (3 * p)) * ((N : ℝ) ^ (-5 : ℤ) * (N : ℝ)⁻¹) := by ring
    _ = (C_E * (5 : ℝ) ^ τ * Real.sqrt (5 * τ / (3 * p)) * (N : ℝ) ^ (-3 : ℤ)) ^ 2 := by
        rw [hN6, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- **Lemma 5**: Energy-norm bound for the transition-node projection `P E₁`,
`‖P E₁‖_E ≤ C N^{-5/2} (ε₂ + √ε₁)^{1/2} + C N^{-3}`. -/
theorem projE1_energyNorm_le {p τ C_E C_mu : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ)
    (hCE : 0 < C_E) (hCmu : 0 < C_mu) :
    ∃ C > 0, ∀ {ε₁ ε₂ μ₀ μ₁ : ℝ} {N : ℕ} {E₁ : ℝ → ℝ},
      0 < ε₁ → 0 < ε₂ →
      ∀ (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
        (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
        (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      ε₁ * μ₁ ≤ C_mu * (ε₂ + Real.sqrt ε₁) →
      (∀ x ∈ Icc (0 : ℝ) 1, |E₁ x| ≤ C_E * Real.exp (-p * μ₁ * (1 - x))) →
      energyNorm ε₁
        (projE1H10 (by omega)
          (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ_le.trans hinv₀)
            hσ₀ hσ₁)
          (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) E₁ : H1Unit) ≤
        C * (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (ε₂ + Real.sqrt ε₁) +
          C * (N : ℝ) ^ (-3 : ℤ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := projE1_l2Norm_le (τ := τ) hp hτ hCE
  have hτ_pos : 0 < τ := by linarith
  let C₂ : ℝ := C_E * (5 : ℝ) ^ τ * Real.sqrt (6 * p * C_mu / τ)
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), ?_⟩
  intro ε₁ ε₂ μ₀ μ₁ N E₁ hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hεμ hE₁
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ_le.trans hinv₀
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
  have hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  have hl2 := hC₁ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hE₁
  have hE_sq := projE1_node_sq_le hp hτ hCE hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ hE₁
  have hinv_h1 : (meshSize τ p μ₀ μ₁ N (3 * N / 4))⁻¹ ≤ (2 * p / τ) * μ₁ :=
    (inv_anti₀ (by positivity)
      (meshSize_three_quarters_bounds (μ₀ := μ₀) hp hτ_pos.le hN hdiv4 hμ₁ hinv₁).1).trans_eq
      (by field_simp [hp.ne', hτ_pos.ne', hμ₁.ne'])
  have hinv_h2 : (meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1))⁻¹ ≤ (4 * p / τ) * μ₁ :=
    (inv_anti₀ (by positivity) (meshSize_three_quarters_add_one_bounds
      (μ₀ := μ₀) hp hτ_pos.le hN hdiv4 hμ₁ hinv₁).1).trans_eq
      (by field_simp [hp.ne', hτ_pos.ne', hμ₁.ne'])
  have hinv_sum : (meshSize τ p μ₀ μ₁ N (3 * N / 4))⁻¹ +
      (meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1))⁻¹ ≤ (6 * p / τ) * μ₁ :=
    (add_le_add hinv_h1 hinv_h2).trans_eq (by ring)
  have hinv_nn : 0 ≤ (meshSize τ p μ₀ μ₁ N (3 * N / 4))⁻¹ +
      (meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1))⁻¹ := by
    have := meshSize_pos hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (i := 3 * N / 4)
    have := meshSize_pos hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (i := 3 * N / 4 + 1)
    positivity
  have hsub : 3 * N / 4 + 1 - 1 = 3 * N / 4 := by omega
  have hh1_sq : h1SemiNormSq (projE1H10 (by omega) hx hx0 hx1 E₁ : H1Unit) =
      (E₁ (bakhvalovFin τ p μ₀ μ₁ N ⟨3 * N / 4 + 1, by omega⟩)) ^ 2 *
        ((meshSize τ p μ₀ μ₁ N (3 * N / 4))⁻¹ + (meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1))⁻¹) := by
    rw [coe_projE1H10_eq, h1SemiNormSq_smul, h1SemiNormSq_hatFunH10]
    simp only [bakhvalovFin_apply, meshSize_def, hsub]
  have hh1_bound : Real.sqrt ε₁ * h1SemiNorm (projE1H10 (by omega) hx hx0 hx1 E₁ : H1Unit) ≤
      C₂ * (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (ε₂ + Real.sqrt ε₁) := by
    have hsq : (Real.sqrt ε₁ * h1SemiNorm (projE1H10 (by omega) hx hx0 hx1 E₁ : H1Unit)) ^ 2 ≤
        (C₂ * (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (ε₂ + Real.sqrt ε₁)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε₁.le, ← h1SemiNormSq_eq_sq, hh1_sq]
      calc _ ≤ ε₁ * (((C_E * (5 : ℝ) ^ τ) ^ 2 * (N : ℝ) ^ (-5 : ℤ)) * ((6 * p / τ) * μ₁)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hE_sq hinv_sum hinv_nn (by positivity)) hε₁.le
        _ = (C_E * (5 : ℝ) ^ τ) ^ 2 * (6 * p / τ) * (N : ℝ) ^ (-5 : ℤ) * (ε₁ * μ₁) := by ring
        _ ≤ (C_E * (5 : ℝ) ^ τ) ^ 2 * (6 * p / τ) * (N : ℝ) ^ (-5 : ℤ) *
              (C_mu * (ε₂ + Real.sqrt ε₁)) := mul_le_mul_of_nonneg_left hεμ (by positivity)
        _ = (C₂ * (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (ε₂ + Real.sqrt ε₁)) ^ 2 := by
            simp only [C₂]; rw [mul_pow, mul_pow, mul_pow, mul_pow, (rpow_sq_aux hNpos).2.1,
              Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    simpa only [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (h1SemiNorm_nonneg _)),
      Real.sqrt_sq (by positivity : 0 ≤ C₂ * (N : ℝ) ^ (-(5 / 2 : ℝ)) *
        Real.sqrt (ε₂ + Real.sqrt ε₁))] using Real.sqrt_le_sqrt hsq
  have h2 : C₂ * (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (ε₂ + Real.sqrt ε₁) ≤
      max C₁ C₂ * (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (ε₂ + Real.sqrt ε₁) := by
    gcongr; exact le_max_right C₁ C₂
  have h3 : C₁ * (N : ℝ) ^ (-3 : ℤ) ≤ max C₁ C₂ * (N : ℝ) ^ (-3 : ℤ) := by
    gcongr; exact le_max_left C₁ C₂
  exact (energyNorm_le_add hε₁.le _).trans (add_le_add (hh1_bound.trans h2) (hl2.trans h3))

/-! ### 2. Lemma 6: `L²` Interpolation Error Bounds -/

private lemma interp_left_l2NormSq_le {p τ C_0 μ₀ μ₁ : ℝ} {N : ℕ} {E₀ : ℝ → ℝ}
    (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC0 : 0 < C_0) (hE₀ : ContDiffOn ℝ 2 E₀ (Icc (0 : ℝ) 1))
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4)
    (hE₀_0 : ∀ x ∈ Icc (0 : ℝ) 1, |E₀ x| ≤ C_0 * Real.exp (-p * μ₀ * x))
    (hE₀_2 : ∀ x ∈ Ioo (0 : ℝ) 1,
      |iteratedDeriv 2 E₀ x| ≤ C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * x)) :
    l2NormSq
      (contDiffOn_toH1 (hE₀.of_le one_le_two) -
        lagrangeInterpH1
          (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
          (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) E₀) ≤
      ((1 / 64) * C_0 ^ 2 * (8 * τ / p) ^ (5 : ℕ) + 4 * C_0 ^ 2 * (5 : ℝ) ^ (2 * τ)) *
        (N : ℝ) ^ (-5 : ℤ) := by
  have hτ_pos : 0 < τ := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
  have hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  rw [l2NormSq_sub_lagrangeInterpH1_eq hx hx0 hx1 (hE₀.of_le one_le_two)]
  let x := bakhvalovFin τ p μ₀ μ₁ N
  let cellInt : Fin N → ℝ := fun k ↦
    ∫ t in x k.castSucc..x k.succ,
      (E₀ t - (E₀ (x k.castSucc) +
        ((E₀ (x k.succ) - E₀ (x k.castSucc)) / (x k.succ - x k.castSucc)) *
          (t - x k.castSucc))) ^ 2
  change ∑ k : Fin N, cellInt k ≤ _
  rw [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k.1 ≤ N / 4 - 2)
    cellInt).symm]
  have hleft : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ N / 4 - 2), cellInt k ≤
      (1 / 64) * C_0 ^ 2 * (8 * τ / p) ^ (5 : ℕ) * (N : ℝ) ^ (-5 : ℤ) := by
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ N / 4 - 2),
        cellInt k ≤ (1 / 64) * C_0 ^ 2 * (8 * τ / p) ^ (5 : ℕ) * μ₀⁻¹ * (N : ℝ) ^ (-5 : ℤ) := by
      intro k hk
      have hk_le : k.1 ≤ N / 4 - 2 := (Finset.mem_filter.mp hk).2
      have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
      have hsub_cc : Icc (x k.castSucc) (x k.succ) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc (mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1
          (mesh_node_mem_Icc hx hx0 hx1 k.succ).2
      have hM₂ : ∀ t ∈ Ioo (x k.castSucc) (x k.succ),
          |iteratedDeriv 2 E₀ t| ≤
            C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N k.1) := fun t ht ↦ by
        refine (hE₀_2 t ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
          ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩).trans ?_
        have hle_t : bakhvalovNode τ p μ₀ μ₁ N k.1 ≤ t := by
          simpa only [x, bakhvalovFin_apply, Fin.val_castSucc] using ht.1.le
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [mul_pos hp hμ₀])) (by positivity)
      have hhi : x k.succ - x k.castSucc = meshSize τ p μ₀ μ₁ N k.1 :=
        bakhvalov_step_eq_meshSize τ p μ₀ μ₁ k
      have hloc := (intervalIntegral_sub_endpointLinearInterp_sq_le_sup hlt (hE₀.mono hsub_cc) hM₂)
        |>.trans_eq (by rw [hhi])
      have hhi_pos : 0 < meshSize τ p μ₀ μ₁ N k.1 := hhi ▸ sub_pos.mpr hlt
      have hlem3 := pow_le_pow_left₀ (by positivity)
        (bakhvalov_meshSize_pow_mul_exp_left (τ := τ) (p := p) (μ₀ := μ₀) (μ₁ := μ₁)
          (m := (5 / 2 : ℝ)) hp hN hdiv4 hμ₀ hinv₀ (by norm_num) hτ hk_le) 2
      have hμ_comb : μ₀ ^ (4 : ℕ) * μ₀ ^ (-5 : ℤ) = μ₀⁻¹ := by
        rw [← zpow_natCast μ₀ 4, ← zpow_add₀ hμ₀.ne']; norm_num
      rw [mul_pow, (rpow_sq_aux hhi_pos).1, mul_pow, mul_pow, (rpow_sq_aux (by positivity)).1,
        (rpow_sq_aux hμ₀).2.1, (rpow_sq_aux hNpos).2.1] at hlem3
      calc cellInt k ≤ _ := hloc
        _ = (1 / 64) * C_0 ^ 2 * μ₀ ^ (4 : ℕ) * ((meshSize τ p μ₀ μ₁ N k.1) ^ (5 : ℕ) *
              (Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N k.1)) ^ 2) := by ring
        _ ≤ (1 / 64) * C_0 ^ 2 * μ₀ ^ (4 : ℕ) *
              ((8 * τ / p) ^ (5 : ℕ) * μ₀ ^ (-5 : ℤ) * (N : ℝ) ^ (-5 : ℤ)) :=
            mul_le_mul_of_nonneg_left hlem3 (by positivity)
        _ = (1 / 64) * C_0 ^ 2 * (8 * τ / p) ^ (5 : ℕ) * (μ₀ ^ (4 : ℕ) * μ₀ ^ (-5 : ℤ)) *
              (N : ℝ) ^ (-5 : ℤ) := by ring
        _ = (1 / 64) * C_0 ^ 2 * (8 * τ / p) ^ (5 : ℕ) * μ₀⁻¹ * (N : ℝ) ^ (-5 : ℤ) := by
            rw [hμ_comb]
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ N / 4 - 2), cellInt k
        ≤ ((Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ N / 4 - 2)).card : ℝ) *
            ((1 / 64) * C_0 ^ 2 * (8 * τ / p) ^ (5 : ℕ) * μ₀⁻¹ * (N : ℝ) ^ (-5 : ℤ)) := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ (N : ℝ) *
            ((1 / 64) * C_0 ^ 2 * (8 * τ / p) ^ (5 : ℕ) * (N : ℝ)⁻¹ * (N : ℝ) ^ (-5 : ℤ)) := by
          have := card_filter_fin_le (fun k : Fin N ↦ k.1 ≤ N / 4 - 2); gcongr
      _ = ((N : ℝ) * (N : ℝ)⁻¹) *
            ((1 / 64) * C_0 ^ 2 * (8 * τ / p) ^ (5 : ℕ) * (N : ℝ) ^ (-5 : ℤ)) := by ring
      _ = (1 / 64) * C_0 ^ 2 * (8 * τ / p) ^ (5 : ℕ) * (N : ℝ) ^ (-5 : ℤ) := by
          rw [mul_inv_cancel₀ hNpos.ne', one_mul]
  have hright : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 ≤ N / 4 - 2), cellInt k ≤
      4 * C_0 ^ 2 * (5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ) := by
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 ≤ N / 4 - 2),
        cellInt k ≤ (x k.succ - x k.castSucc) *
          (4 * C_0 ^ 2 * (5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ)) := by
      intro k hk
      have hk_ge : N / 4 - 1 ≤ k.1 := by have := (Finset.mem_filter.mp hk).2; omega
      have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
      have hsub_cc : Icc (x k.castSucc) (x k.succ) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc (mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1
          (mesh_node_mem_Icc hx hx0 hx1 k.succ).2
      have hE_bd : ∀ t ∈ Icc (x k.castSucc) (x k.succ),
          |E₀ t| ≤ C_0 * (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ)) := fun t ht ↦ by
        have hnode : bakhvalovNode τ p μ₀ μ₁ N (N / 4 - 1) ≤ x k.castSucc := by
          simpa only [x, bakhvalovFin_apply, Fin.val_castSucc] using hx.monotone
            (Fin.mk_le_mk.mpr hk_ge : (⟨N / 4 - 1, by omega⟩ : Fin (N + 1)) ≤ k.castSucc)
        have h1 : Real.exp (-p * μ₀ * t) ≤
            Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N (N / 4 - 1)) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_pos hp hμ₀, hnode.trans ht.1])
        have h2 := exp_neg_left_transition_prev (τ := τ) (p := p) (μ₁ := μ₁) hp hτ_pos.le hN hdiv4
          hμ₀ hinv₀
        calc |E₀ t| ≤ C_0 * Real.exp (-p * μ₀ * t) := hE₀_0 t (hsub_cc ht)
          _ ≤ C_0 * Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N (N / 4 - 1)) :=
              mul_le_mul_of_nonneg_left h1 hC0.le
          _ ≤ C_0 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ)) := mul_le_mul_of_nonneg_left h2 hC0.le
          _ ≤ C_0 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (rpow_neg_tau_le hτ hN1) (by positivity)) hC0.le
          _ = C_0 * (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by ring
      have h5sq : ((5 : ℝ) ^ τ) ^ 2 = (5 : ℝ) ^ (2 * τ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; ring_nf
      calc cellInt k
          ≤ 4 * (x k.succ - x k.castSucc) * (C_0 * (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ))) ^ 2 :=
            intervalIntegral_sub_endpointLinearInterp_sq_le_linf hlt (by positivity)
              (hE₀.continuousOn.mono hsub_cc) hE_bd
        _ = (x k.succ - x k.castSucc) *
              (4 * C_0 ^ 2 * (5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ)) := by
            rw [mul_pow, mul_pow, h5sq, (rpow_sq_aux hNpos).2.1]; ring
    have hsum_h : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 ≤ N / 4 - 2),
        (x k.succ - x k.castSucc) ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun k ↦
        sub_nonneg.mpr (hx Fin.castSucc_lt_succ).le).trans_eq (sum_meshSize_eq_one hx0 hx1)
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 ≤ N / 4 - 2), cellInt k
        ≤ (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 ≤ N / 4 - 2),
            (x k.succ - x k.castSucc)) *
            (4 * C_0 ^ 2 * (5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ)) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ 1 * (4 * C_0 ^ 2 * (5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ)) :=
          mul_le_mul_of_nonneg_right hsum_h (by positivity)
      _ = 4 * C_0 ^ 2 * (5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ) := one_mul _
  exact (add_le_add hleft hright).trans_eq (by ring)

/-- `L²` Lagrange interpolation error bound for the left boundary-layer component `E₀`:
`‖E₀ - E₀^I‖ ≤ C N^{-5/2}`. -/
theorem interp_E0_l2Norm_le {p τ C_0 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC0 : 0 < C_0) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {E₀ : ℝ → ℝ} (hE₀ : ContDiffOn ℝ 2 E₀ (Icc (0 : ℝ) 1))
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Icc (0 : ℝ) 1, |E₀ x| ≤ C_0 * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 E₀ x| ≤ C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * x)) →
      l2Norm
        (contDiffOn_toH1 (hE₀.of_le one_le_two) -
          lagrangeInterpH1
            (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ_le.trans hinv₀)
              hσ₀ hσ₁)
            (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) E₀) ≤
        C * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have hτ_pos : 0 < τ := by linarith
  let K : ℝ := (1 / 64) * C_0 ^ 2 * (8 * τ / p) ^ (5 : ℕ) + 4 * C_0 ^ 2 * (5 : ℝ) ^ (2 * τ)
  have hK_pos : 0 < K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK_pos, ?_⟩
  intro μ₀ μ₁ N E₀ hE₀ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hE₀_0 hE₀_2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  apply l2Norm_le_of_sq_le (by positivity)
  rw [mul_pow, Real.sq_sqrt hK_pos.le, (rpow_sq_aux hNpos).2.1]
  exact interp_left_l2NormSq_le hp hτ hC0 hE₀ hμ₀ hμ₁ hN hdiv4 hinv₀ (hμ_le.trans hinv₀)
    hσ₀ hσ₁ hE₀_0 hE₀_2

/-- `L²` Lagrange interpolation error bound for the right boundary-layer component `E₁`:
`‖E₁ - E₁^I‖ ≤ C N^{-5/2}`. -/
theorem interp_E1_l2Norm_le {p τ C_1 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC1 : 0 < C_1) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {E₁ : ℝ → ℝ} (hE₁ : ContDiffOn ℝ 2 E₁ (Icc (0 : ℝ) 1))
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Icc (0 : ℝ) 1, |E₁ x| ≤ C_1 * Real.exp (-p * μ₁ * (1 - x))) →
      (∀ x ∈ Ioo (0 : ℝ) 1,
        |iteratedDeriv 2 E₁ x| ≤ C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - x))) →
      l2Norm
        (contDiffOn_toH1 (hE₁.of_le one_le_two) -
          lagrangeInterpH1
            (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ_le.trans hinv₀)
              hσ₀ hσ₁)
            (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) E₁) ≤
        C * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have hτ_pos : 0 < τ := by linarith
  let K : ℝ := (1 / 64) * C_1 ^ 2 * (8 * τ / p) ^ (5 : ℕ) + 4 * C_1 ^ 2 * (5 : ℝ) ^ (2 * τ)
  have hK_pos : 0 < K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK_pos, ?_⟩
  intro μ₀ μ₁ N E₁ hE₁ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hE₁_0 hE₁_2
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ_le.trans hinv₀
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hE₁' := contDiffOn_reflect_two hE₁
  apply l2Norm_le_of_sq_le (by positivity)
  rw [mul_pow, Real.sq_sqrt hK_pos.le, (rpow_sq_aux hNpos).2.1,
    l2NormSq_lagrangeInterp_reflect
      (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
      (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN)
      (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₁ hμ₀ hinv₁ hinv₀ hσ₁ hσ₀)
      (bakhvalovFin_zero τ p μ₁ μ₀ N) (bakhvalovFin_last τ p μ₁ μ₀ hN)
      (fun j ↦ by
        simp only [bakhvalovFin_apply, Fin.val_rev]
        have hj : N + 1 - (j.1 + 1) = N - j.1 := by omega
        rw [hj]
        exact (bakhvalovNode_reflect τ p μ₀ μ₁ hN hdiv4 (by omega)).symm)
      (hE₁.of_le one_le_two) (hE₁'.of_le one_le_two)]
  exact interp_left_l2NormSq_le hp hτ hC1 hE₁' hμ₁ hμ₀ hN hdiv4 hinv₁ hinv₀ hσ₁ hσ₀
    (fun t ht ↦ by
      simpa only [sub_sub_cancel] using hE₁_0 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ by
      rw [(deriv_reflect_Ioo hE₁ ht).2]
      simpa only [sub_sub_cancel] using hE₁_2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- `L²` Lagrange interpolation error bound for the smooth component `S`:
`‖S - S^I‖ ≤ C N^{-2}`. -/
theorem interp_S_l2Norm_le {p τ C_S : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hCS : 0 < C_S) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {S : ℝ → ℝ} (hS : ContDiffOn ℝ 2 S (Icc (0 : ℝ) 1))
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 S x| ≤ C_S) →
      l2Norm
        (contDiffOn_toH1 (hS.of_le one_le_two) -
          lagrangeInterpH1
            (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ_le.trans hinv₀)
              hσ₀ hσ₁)
            (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) S) ≤
        C * (N : ℝ) ^ (-2 : ℤ) := by
  have hτ_pos : 0 < τ := by linarith
  let Mh : ℝ := max 2 (4 * τ / p)
  have hMh_pos : 0 < Mh := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨(1 / 8) * C_S * Mh ^ 2, by positivity, ?_⟩
  intro μ₀ μ₁ N S hS hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hS_2
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ_le.trans hinv₀
  have hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
  have hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  apply l2Norm_le_of_sq_le (by positivity)
  rw [l2NormSq_sub_lagrangeInterpH1_eq hx hx0 hx1 (hS.of_le one_le_two)]
  let x := bakhvalovFin τ p μ₀ μ₁ N
  have hterm : ∀ k : Fin N,
      ∫ t in x k.castSucc..x k.succ,
        (S t - (S (x k.castSucc) +
          ((S (x k.succ) - S (x k.castSucc)) / (x k.succ - x k.castSucc)) *
            (t - x k.castSucc))) ^ 2 ≤
        (x k.succ - x k.castSucc) * (((1 / 8) * C_S * Mh ^ 2 * (N : ℝ) ^ (-2 : ℤ)) ^ 2) := by
    intro k
    have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
    have hsub_cc : Icc (x k.castSucc) (x k.succ) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1
        (mesh_node_mem_Icc hx hx0 hx1 k.succ).2
    have hloc := intervalIntegral_sub_endpointLinearInterp_sq_le_sup hlt (hS.mono hsub_cc)
      (fun t ht ↦ hS_2 t ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
        ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩)
    have hstep_le : x k.succ - x k.castSucc ≤ Mh * (N : ℝ)⁻¹ := by
      rw [bakhvalov_step_eq_meshSize]
      exact meshSize_le_inv_N hp hτ_pos.le hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ k.isLt
    have hh4 := pow_le_pow_left₀ (sub_nonneg.mpr hlt.le) hstep_le 4
    have hN4 : ((N : ℝ)⁻¹) ^ 4 = ((N : ℝ) ^ (-2 : ℤ)) ^ 2 := by
      rw [← zpow_neg_one, ← zpow_natCast _ 4, ← zpow_mul, ← zpow_natCast ((N : ℝ) ^ (-2 : ℤ)) 2,
        ← zpow_mul]; norm_num
    calc _ ≤ (1 / 64) * (x k.succ - x k.castSucc) ^ 5 * C_S ^ 2 := hloc
      _ = (x k.succ - x k.castSucc) * ((1 / 64) * C_S ^ 2 * (x k.succ - x k.castSucc) ^ 4) := by
          ring
      _ ≤ (x k.succ - x k.castSucc) * ((1 / 64) * C_S ^ 2 * (Mh * (N : ℝ)⁻¹) ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh4 (by positivity))
            (sub_nonneg.mpr hlt.le)
      _ = (x k.succ - x k.castSucc) * (((1 / 8) * C_S * Mh ^ 2 * (N : ℝ) ^ (-2 : ℤ)) ^ 2) := by
          rw [mul_pow, hN4]; ring
  calc _ ≤ (∑ k : Fin N, (x k.succ - x k.castSucc)) *
        (((1 / 8) * C_S * Mh ^ 2 * (N : ℝ) ^ (-2 : ℤ)) ^ 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ((1 / 8) * C_S * Mh ^ 2 * (N : ℝ) ^ (-2 : ℤ)) ^ 2 := by
        rw [sum_meshSize_eq_one hx0 hx1, one_mul]

/-- **Lemma 6**: Combined `L²(0, 1)` Lagrange interpolation error bounds
for the smooth and layer components `S, E₀, E₁` and the full solution `u = S + E₀ + E₁`. -/
theorem interp_l2Norm_bounds {p τ C_S C_0 C_1 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ)
    (hCS : 0 < C_S) (hC0 : 0 < C_0) (hC1 : 0 < C_1) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {u S E₀ E₁ : ℝ → ℝ}
      (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1)) (hS : ContDiffOn ℝ 2 S (Icc (0 : ℝ) 1))
      (hE₀ : ContDiffOn ℝ 2 E₀ (Icc (0 : ℝ) 1)) (hE₁ : ContDiffOn ℝ 2 E₁ (Icc (0 : ℝ) 1))
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Icc (0 : ℝ) 1, u x = S x + E₀ x + E₁ x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 S x| ≤ C_S) →
      (∀ x ∈ Icc (0 : ℝ) 1, |E₀ x| ≤ C_0 * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 E₀ x| ≤ C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Icc (0 : ℝ) 1, |E₁ x| ≤ C_1 * Real.exp (-p * μ₁ * (1 - x))) →
      (∀ x ∈ Ioo (0 : ℝ) 1,
        |iteratedDeriv 2 E₁ x| ≤ C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - x))) →
      let hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀
        (hμ_le.trans hinv₀) hσ₀ hσ₁
      let hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
      let hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
      l2Norm (contDiffOn_toH1 (hE₀.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 E₀) ≤
        C * (N : ℝ) ^ (-(5 / 2 : ℝ)) ∧
      l2Norm (contDiffOn_toH1 (hE₁.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 E₁) ≤
        C * (N : ℝ) ^ (-(5 / 2 : ℝ)) ∧
      l2Norm (contDiffOn_toH1 (hS.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 S) +
        l2Norm (contDiffOn_toH1 (hu.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 u) ≤
        C * (N : ℝ) ^ (-2 : ℤ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := interp_E0_l2Norm_le (τ := τ) hp hτ hC0
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := interp_E1_l2Norm_le (τ := τ) hp hτ hC1
  obtain ⟨Cₛ, hCₛ_pos, hCₛ⟩ := interp_S_l2Norm_le (τ := τ) hp hτ hCS
  let C : ℝ := max (max C₀ C₁) (2 * Cₛ + C₀ + C₁)
  refine ⟨C, lt_of_lt_of_le (lt_of_lt_of_le hC₀_pos (le_max_left _ _)) (le_max_left _ _), ?_⟩
  intro μ₀ μ₁ N u S E₀ E₁ hu hS hE₀ hE₁ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁
    hdec hS2 hE00 hE02 hE10 hE12
  have hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀
    (hμ_le.trans hinv₀) hσ₀ hσ₁
  have hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
  have hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  have hb0 := hC₀ hE₀ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hE00 hE02
  have hb1 := hC₁ hE₁ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hE10 hE12
  have hbS := hCₛ hS hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hS2
  have hN_pow : (N : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (N : ℝ) ^ (-2 : ℤ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    rw [← Real.rpow_intCast (N : ℝ) (-2 : ℤ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hu_err : l2Norm (contDiffOn_toH1 (hu.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 u) ≤
      (Cₛ + C₀ + C₁) * (N : ℝ) ^ (-2 : ℤ) := by
    have htri : l2Norm (contDiffOn_toH1 (hu.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 u) ≤
        l2Norm (contDiffOn_toH1 (hS.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 S) +
        l2Norm (contDiffOn_toH1 (hE₀.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 E₀) +
        l2Norm (contDiffOn_toH1 (hE₁.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 E₁) := by
      rw [interpErr_decomp hx hx0 hx1 (hu.of_le one_le_two) (hS.of_le one_le_two)
        (hE₀.of_le one_le_two) (hE₁.of_le one_le_two) hdec]
      exact (l2Norm_add_le _ _).trans (add_le_add (l2Norm_add_le _ _) le_rfl)
    have h0' := hb0.trans (mul_le_mul_of_nonneg_left hN_pow hC₀_pos.le)
    have h1' := hb1.trans (mul_le_mul_of_nonneg_left hN_pow hC₁_pos.le)
    linarith
  refine ⟨hb0.trans (mul_le_mul_of_nonneg_right ((le_max_left C₀ C₁).trans (le_max_left _ _))
      (by positivity)),
    hb1.trans (mul_le_mul_of_nonneg_right ((le_max_right C₀ C₁).trans (le_max_left _ _))
      (by positivity)), ?_⟩
  calc _ ≤ Cₛ * (N : ℝ) ^ (-2 : ℤ) + (Cₛ + C₀ + C₁) * (N : ℝ) ^ (-2 : ℤ) := add_le_add hbS hu_err
    _ = (2 * Cₛ + C₀ + C₁) * (N : ℝ) ^ (-2 : ℤ) := by ring
    _ ≤ C * (N : ℝ) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### 3. Lemma 7: `H¹` Seminorm Interpolation Error Bounds -/

private lemma interp_left_h1SemiNormSq_le {p τ C_0 μ₀ μ₁ : ℝ} {N : ℕ} {E₀ : ℝ → ℝ}
    (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC0 : 0 < C_0) (hE₀ : ContDiffOn ℝ 2 E₀ (Icc (0 : ℝ) 1))
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4)
    (hE₀_0 : ∀ x ∈ Icc (0 : ℝ) 1, |E₀ x| ≤ C_0 * Real.exp (-p * μ₀ * x))
    (hE₀_1 : ∀ x ∈ Ioo (0 : ℝ) 1, |deriv E₀ x| ≤ C_0 * μ₀ * Real.exp (-p * μ₀ * x))
    (hE₀_2 : ∀ x ∈ Ioo (0 : ℝ) 1,
      |iteratedDeriv 2 E₀ x| ≤ C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * x)) :
    h1SemiNormSq
      (contDiffOn_toH1 (hE₀.of_le one_le_two) -
        lagrangeInterpH1
          (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
          (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) E₀) ≤
      C_0 ^ 2 * ((8 * τ / p) ^ (3 : ℕ) + (5 : ℝ) ^ (2 * τ) * (1 / p + 16 * p / τ) +
        (max 2 (4 * τ / p)) ^ 2) * μ₀ * (N : ℝ) ^ (-2 : ℤ) := by
  have hτ_pos : 0 < τ := by linarith
  let Mh : ℝ := max 2 (4 * τ / p)
  have hMh_pos : 0 < Mh := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hμ₀_ge1 : (1 : ℝ) ≤ μ₀ := hN1.trans ((inv_le_inv₀ hμ₀ hNpos).mp hinv₀)
  have hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
  have hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  rw [h1SemiNormSq_sub_lagrangeInterpH1_eq hx hx0 hx1 (hE₀.of_le one_le_two)]
  let x := bakhvalovFin τ p μ₀ μ₁ N
  let cellInt : Fin N → ℝ := fun k ↦
    ∫ t in x k.castSucc..x k.succ,
      (deriv E₀ t - (E₀ (x k.succ) - E₀ (x k.castSucc)) / (x k.succ - x k.castSucc)) ^ 2
  change ∑ k : Fin N, cellInt k ≤ _
  rw [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k.1 ≤ N / 4 - 2)
    cellInt).symm]
  have hpart2 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 ≤ N / 4 - 2), cellInt k =
      cellInt ⟨N / 4 - 1, by omega⟩ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ N / 4 ≤ k.1), cellInt k := by
    have hmem : (⟨N / 4 - 1, by omega⟩ : Fin N) ∈
        Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 ≤ N / 4 - 2) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← Finset.add_sum_erase _ _ hmem]
    refine congrArg (fun s ↦ cellInt ⟨N / 4 - 1, by omega⟩ + ∑ k ∈ s, cellInt k) ?_
    ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hge⟩; have hv : k.1 ≠ N / 4 - 1 := fun h ↦ hne (Fin.ext h); omega
    · intro hge; exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
  rw [hpart2]
  have h5sq : ((5 : ℝ) ^ τ) ^ 2 = (5 : ℝ) ^ (2 * τ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; ring_nf
  have hN5_le_N2 : (N : ℝ) ^ (-5 : ℤ) ≤ (N : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ hN1 (by norm_num)
  have hA : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ N / 4 - 2), cellInt k ≤
      C_0 ^ 2 * (8 * τ / p) ^ (3 : ℕ) * μ₀ * (N : ℝ) ^ (-2 : ℤ) := by
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ N / 4 - 2),
        cellInt k ≤ C_0 ^ 2 * (8 * τ / p) ^ (3 : ℕ) * μ₀ * (N : ℝ) ^ (-3 : ℤ) := by
      intro k hk
      have hk_le : k.1 ≤ N / 4 - 2 := (Finset.mem_filter.mp hk).2
      have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
      have hsub_cc : Icc (x k.castSucc) (x k.succ) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc (mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1
          (mesh_node_mem_Icc hx hx0 hx1 k.succ).2
      have hM₂ : ∀ t ∈ Ioo (x k.castSucc) (x k.succ),
          |iteratedDeriv 2 E₀ t| ≤
            C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N k.1) := fun t ht ↦ by
        refine (hE₀_2 t ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
          ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩).trans ?_
        have hle_t : bakhvalovNode τ p μ₀ μ₁ N k.1 ≤ t := by
          simpa only [x, bakhvalovFin_apply, Fin.val_castSucc] using ht.1.le
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [mul_pos hp hμ₀])) (by positivity)
      have hhi : x k.succ - x k.castSucc = meshSize τ p μ₀ μ₁ N k.1 :=
        bakhvalov_step_eq_meshSize τ p μ₀ μ₁ k
      have hloc := (intervalIntegral_deriv_sub_endpointLinearInterp_sq_le_sup hlt
        (hE₀.mono hsub_cc) hM₂).trans_eq (by rw [hhi])
      have hhi_pos : 0 < meshSize τ p μ₀ μ₁ N k.1 := hhi ▸ sub_pos.mpr hlt
      have hlem3 := pow_le_pow_left₀ (by positivity)
        (bakhvalov_meshSize_pow_mul_exp_left (τ := τ) (p := p) (μ₀ := μ₀) (μ₁ := μ₁)
          (m := (3 / 2 : ℝ)) hp hN hdiv4 hμ₀ hinv₀ (by norm_num) (by linarith) hk_le) 2
      have hμ_comb : μ₀ ^ (4 : ℕ) * μ₀ ^ (-3 : ℤ) = μ₀ := by
        rw [← zpow_natCast μ₀ 4, ← zpow_add₀ hμ₀.ne']; norm_num
      rw [mul_pow, (rpow_sq_aux hhi_pos).2.2.1, mul_pow, mul_pow,
        (rpow_sq_aux (by positivity)).2.2.1, (rpow_sq_aux hμ₀).2.2.2,
        (rpow_sq_aux hNpos).2.2.2] at hlem3
      calc cellInt k ≤ _ := hloc
        _ = C_0 ^ 2 * μ₀ ^ (4 : ℕ) * ((meshSize τ p μ₀ μ₁ N k.1) ^ (3 : ℕ) *
              (Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N k.1)) ^ 2) := by ring
        _ ≤ C_0 ^ 2 * μ₀ ^ (4 : ℕ) *
              ((8 * τ / p) ^ (3 : ℕ) * μ₀ ^ (-3 : ℤ) * (N : ℝ) ^ (-3 : ℤ)) :=
            mul_le_mul_of_nonneg_left hlem3 (by positivity)
        _ = C_0 ^ 2 * (8 * τ / p) ^ (3 : ℕ) * (μ₀ ^ (4 : ℕ) * μ₀ ^ (-3 : ℤ)) *
              (N : ℝ) ^ (-3 : ℤ) := by ring
        _ = C_0 ^ 2 * (8 * τ / p) ^ (3 : ℕ) * μ₀ * (N : ℝ) ^ (-3 : ℤ) := by rw [hμ_comb]
    have hNmul : (N : ℝ) * (N : ℝ) ^ (-3 : ℤ) = (N : ℝ) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]; field_simp [hNpos.ne']
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ N / 4 - 2), cellInt k
        ≤ ((Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ N / 4 - 2)).card : ℝ) *
            (C_0 ^ 2 * (8 * τ / p) ^ (3 : ℕ) * μ₀ * (N : ℝ) ^ (-3 : ℤ)) := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ (N : ℝ) * (C_0 ^ 2 * (8 * τ / p) ^ (3 : ℕ) * μ₀ * (N : ℝ) ^ (-3 : ℤ)) := by
          have := card_filter_fin_le (fun k : Fin N ↦ k.1 ≤ N / 4 - 2); gcongr
      _ = C_0 ^ 2 * (8 * τ / p) ^ (3 : ℕ) * μ₀ * ((N : ℝ) * (N : ℝ) ^ (-3 : ℤ)) := by ring
      _ = C_0 ^ 2 * (8 * τ / p) ^ (3 : ℕ) * μ₀ * (N : ℝ) ^ (-2 : ℤ) := by rw [hNmul]
  have hB : cellInt ⟨N / 4 - 1, by omega⟩ ≤
      C_0 ^ 2 * ((5 : ℝ) ^ (2 * τ) * (1 / p + 16 * p / τ)) * μ₀ * (N : ℝ) ^ (-2 : ℤ) := by
    let k₀ : Fin N := ⟨N / 4 - 1, by omega⟩
    have hlt : x k₀.castSucc < x k₀.succ := hx Fin.castSucc_lt_succ
    have hsub_cc : Icc (x k₀.castSucc) (x k₀.succ) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (mesh_node_mem_Icc hx hx0 hx1 k₀.castSucc).1
        (mesh_node_mem_Icc hx hx0 hx1 k₀.succ).2
    have hexp_le : Real.exp (-p * μ₀ * x k₀.castSucc) ≤ (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
      have h1 := exp_neg_left_transition_prev (τ := τ) (p := p) (μ₁ := μ₁) hp hτ_pos.le hN hdiv4
        hμ₀ hinv₀
      calc Real.exp (-p * μ₀ * x k₀.castSucc)
          = Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N (N / 4 - 1)) := by
            simp only [x, bakhvalovFin_apply, Fin.val_castSucc, k₀]
        _ ≤ (5 : ℝ) ^ τ * (N : ℝ) ^ (-τ) := h1
        _ ≤ (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (rpow_neg_tau_le hτ hN1) (by positivity)
    have hI₁ : ∫ t in x k₀.castSucc..x k₀.succ, (deriv E₀ t) ^ 2 ≤
        (C_0 ^ 2 / (2 * p)) * μ₀ * ((5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ)) := by
      have h1 := intervalIntegral_deriv_sq_le_of_exp_left hlt hC0 hp hμ₀
        ((hE₀.of_le one_le_two).mono hsub_cc) (fun t ht ↦ hE₀_1 t
          ⟨(mesh_node_mem_Icc hx hx0 hx1 k₀.castSucc).1.trans_lt ht.1,
           ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k₀.succ).2⟩)
      have hsq : Real.exp (-p * μ₀ * x k₀.castSucc) ^ 2 ≤
          (5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ) := by
        have := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2
        rwa [mul_pow, h5sq, (rpow_sq_aux hNpos).2.1] at this
      exact h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hE_bd : ∀ t ∈ Icc (x k₀.castSucc) (x k₀.succ),
        |E₀ t| ≤ C_0 * (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ)) := fun t ht ↦ by
      have hle : Real.exp (-p * μ₀ * t) ≤ Real.exp (-p * μ₀ * x k₀.castSucc) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_pos hp hμ₀, ht.1])
      calc |E₀ t| ≤ C_0 * Real.exp (-p * μ₀ * t) := hE₀_0 t (hsub_cc ht)
        _ ≤ C_0 * Real.exp (-p * μ₀ * x k₀.castSucc) := mul_le_mul_of_nonneg_left hle hC0.le
        _ ≤ C_0 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le hC0.le
        _ = C_0 * (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by ring
    have hinv_h : (x k₀.succ - x k₀.castSucc)⁻¹ ≤ (2 * p / τ) * μ₀ := by
      rw [show x k₀.succ - x k₀.castSucc = meshSize τ p μ₀ μ₁ N (N / 4 - 1) from
        bakhvalov_step_eq_meshSize τ p μ₀ μ₁ k₀]
      exact (inv_anti₀ (by positivity)
        (meshSize_quarter_sub_one_bounds (μ₁ := μ₁) hp hτ_pos.le hN hdiv4 hμ₀ hinv₀).1).trans_eq
        (by field_simp [hp.ne', hτ_pos.ne', hμ₀.ne'])
    have hMsq : (C_0 * (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ))) ^ 2 =
        C_0 ^ 2 * (5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ) := by
      rw [mul_pow, mul_pow, h5sq, (rpow_sq_aux hNpos).2.1]
    calc cellInt k₀
        ≤ 2 * ((C_0 ^ 2 / (2 * p)) * μ₀ * ((5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ))) +
          8 * (C_0 * (5 : ℝ) ^ τ * (N : ℝ) ^ (-(5 / 2 : ℝ))) ^ 2 * (x k₀.succ - x k₀.castSucc)⁻¹ :=
          intervalIntegral_deriv_sub_slope_sq_le hlt (by positivity)
            ((hE₀.of_le one_le_two).mono hsub_cc) hE_bd hI₁
      _ ≤ 2 * ((C_0 ^ 2 / (2 * p)) * μ₀ * ((5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ))) +
          8 * (C_0 ^ 2 * (5 : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-5 : ℤ)) * ((2 * p / τ) * μ₀) := by
          rw [hMsq]; gcongr
      _ = C_0 ^ 2 * ((5 : ℝ) ^ (2 * τ) * (1 / p + 16 * p / τ)) * μ₀ * (N : ℝ) ^ (-5 : ℤ) := by
          ring
      _ ≤ C_0 ^ 2 * ((5 : ℝ) ^ (2 * τ) * (1 / p + 16 * p / τ)) * μ₀ * (N : ℝ) ^ (-2 : ℤ) := by
          gcongr
  have hC : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ N / 4 ≤ k.1), cellInt k ≤
      C_0 ^ 2 * Mh ^ 2 * μ₀ * (N : ℝ) ^ (-2 : ℤ) := by
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin N ↦ N / 4 ≤ k.1),
        cellInt k ≤ (x k.succ - x k.castSucc) * (C_0 ^ 2 * Mh ^ 2 * μ₀ * (N : ℝ) ^ (-2 : ℤ)) := by
      intro k hk
      have hk_ge : N / 4 ≤ k.1 := (Finset.mem_filter.mp hk).2
      have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
      have hsub_cc : Icc (x k.castSucc) (x k.succ) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc (mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1
          (mesh_node_mem_Icc hx hx0 hx1 k.succ).2
      have hM₂ : ∀ t ∈ Ioo (x k.castSucc) (x k.succ),
          |iteratedDeriv 2 E₀ t| ≤ C_0 * μ₀ ^ 2 * μ₀ ^ (-(5 / 2 : ℝ)) := fun t ht ↦ by
        refine (hE₀_2 t ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
          ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩).trans ?_
        have h1 : bakhvalovNode τ p μ₀ μ₁ N (N / 4) ≤ x k.castSucc := by
          simpa only [x, bakhvalovFin_apply, Fin.val_castSucc] using
            hx.monotone (Fin.mk_le_mk.mpr hk_ge : (⟨N / 4, by omega⟩ : Fin (N + 1)) ≤ k.castSucc)
        have h2 : Real.exp (-p * μ₀ * t) ≤ Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N (N / 4)) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_pos hp hμ₀, h1.trans ht.1.le])
        rw [exp_neg_left_transition hp hN hdiv4 hμ₀ hinv₀] at h2
        exact mul_le_mul_of_nonneg_left (h2.trans (rpow_neg_tau_le hτ hμ₀_ge1)) (by positivity)
      have hstep_le : x k.succ - x k.castSucc ≤ Mh * (N : ℝ)⁻¹ := by
        rw [bakhvalov_step_eq_meshSize]
        exact meshSize_le_inv_N hp hτ_pos.le hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ k.isLt
      have hh2 := pow_le_pow_left₀ (sub_nonneg.mpr hlt.le) hstep_le 2
      have hμ_le_self : μ₀ ^ (4 : ℕ) * μ₀ ^ (-5 : ℤ) ≤ μ₀ := by
        rw [show μ₀ ^ (4 : ℕ) * μ₀ ^ (-5 : ℤ) = μ₀⁻¹ by
          rw [← zpow_natCast μ₀ 4, ← zpow_add₀ hμ₀.ne']; norm_num]
        exact (inv_le_one_of_one_le₀ hμ₀_ge1).trans hμ₀_ge1
      have hN2 : ((N : ℝ)⁻¹) ^ 2 = (N : ℝ) ^ (-2 : ℤ) := by rw [zpow_neg, zpow_ofNat, inv_pow]
      calc cellInt k
          ≤ (x k.succ - x k.castSucc) ^ 3 * (C_0 * μ₀ ^ 2 * μ₀ ^ (-(5 / 2 : ℝ))) ^ 2 :=
            intervalIntegral_deriv_sub_endpointLinearInterp_sq_le_sup hlt (hE₀.mono hsub_cc) hM₂
        _ = (x k.succ - x k.castSucc) * ((x k.succ - x k.castSucc) ^ 2 *
              (C_0 ^ 2 * (μ₀ ^ (4 : ℕ) * μ₀ ^ (-5 : ℤ)))) := by
            rw [mul_pow, mul_pow, (rpow_sq_aux hμ₀).2.1]; ring
        _ ≤ (x k.succ - x k.castSucc) * ((Mh * (N : ℝ)⁻¹) ^ 2 * (C_0 ^ 2 * μ₀)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hh2 (mul_le_mul_of_nonneg_left hμ_le_self (sq_nonneg C_0))
                (by positivity) (by positivity)) (sub_nonneg.mpr hlt.le)
        _ = (x k.succ - x k.castSucc) * (C_0 ^ 2 * Mh ^ 2 * μ₀ * (N : ℝ) ^ (-2 : ℤ)) := by
            rw [mul_pow, hN2]; ring
    have hsum_h : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ N / 4 ≤ k.1),
        (x k.succ - x k.castSucc) ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun k ↦
        sub_nonneg.mpr (hx Fin.castSucc_lt_succ).le).trans_eq (sum_meshSize_eq_one hx0 hx1)
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ N / 4 ≤ k.1), cellInt k
        ≤ (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ N / 4 ≤ k.1), (x k.succ - x k.castSucc)) *
            (C_0 ^ 2 * Mh ^ 2 * μ₀ * (N : ℝ) ^ (-2 : ℤ)) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ 1 * (C_0 ^ 2 * Mh ^ 2 * μ₀ * (N : ℝ) ^ (-2 : ℤ)) :=
          mul_le_mul_of_nonneg_right hsum_h (by positivity)
      _ = C_0 ^ 2 * Mh ^ 2 * μ₀ * (N : ℝ) ^ (-2 : ℤ) := one_mul _
  exact (add_le_add hA (add_le_add hB hC)).trans_eq (by simp only [Mh]; ring)

/-- `H¹` seminorm Lagrange interpolation error bound for the left boundary-layer component `E₀`:
`|E₀ - E₀^I|₁ ≤ C μ₀^{1/2} N⁻¹`. -/
theorem interp_E0_h1SemiNorm_le {p τ C_0 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC0 : 0 < C_0) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {E₀ : ℝ → ℝ} (hE₀ : ContDiffOn ℝ 2 E₀ (Icc (0 : ℝ) 1))
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Icc (0 : ℝ) 1, |E₀ x| ≤ C_0 * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |deriv E₀ x| ≤ C_0 * μ₀ * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 E₀ x| ≤ C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * x)) →
      h1SemiNorm
        (contDiffOn_toH1 (hE₀.of_le one_le_two) -
          lagrangeInterpH1
            (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ_le.trans hinv₀)
              hσ₀ hσ₁)
            (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) E₀) ≤
        C * Real.sqrt μ₀ * (N : ℝ)⁻¹ := by
  have hτ_pos : 0 < τ := by linarith
  have hMh_pos : 0 < max (2 : ℝ) (4 * τ / p) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let K : ℝ := C_0 ^ 2 * ((8 * τ / p) ^ (3 : ℕ) + (5 : ℝ) ^ (2 * τ) * (1 / p + 16 * p / τ) +
    (max 2 (4 * τ / p)) ^ 2)
  have hK_pos : 0 < K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK_pos, ?_⟩
  intro μ₀ μ₁ N E₀ hE₀ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hE₀_0 hE₀_1 hE₀_2
  apply h1SemiNorm_le_of_sq_le (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hK_pos.le, Real.sq_sqrt hμ₀.le,
    show ((N : ℝ)⁻¹) ^ 2 = (N : ℝ) ^ (-2 : ℤ) by rw [zpow_neg, zpow_ofNat, inv_pow]]
  exact interp_left_h1SemiNormSq_le hp hτ hC0 hE₀ hμ₀ hμ₁ hN hdiv4 hinv₀ (hμ_le.trans hinv₀)
    hσ₀ hσ₁ hE₀_0 hE₀_1 hE₀_2

/-- `H¹` seminorm Lagrange interpolation error bound for the right boundary-layer component `E₁`:
`|E₁ - E₁^I|₁ ≤ C μ₁^{1/2} N⁻¹`. -/
theorem interp_E1_h1SemiNorm_le {p τ C_1 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC1 : 0 < C_1) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {E₁ : ℝ → ℝ} (hE₁ : ContDiffOn ℝ 2 E₁ (Icc (0 : ℝ) 1))
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Icc (0 : ℝ) 1, |E₁ x| ≤ C_1 * Real.exp (-p * μ₁ * (1 - x))) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |deriv E₁ x| ≤ C_1 * μ₁ * Real.exp (-p * μ₁ * (1 - x))) →
      (∀ x ∈ Ioo (0 : ℝ) 1,
        |iteratedDeriv 2 E₁ x| ≤ C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - x))) →
      h1SemiNorm
        (contDiffOn_toH1 (hE₁.of_le one_le_two) -
          lagrangeInterpH1
            (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ_le.trans hinv₀)
              hσ₀ hσ₁)
            (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) E₁) ≤
        C * Real.sqrt μ₁ * (N : ℝ)⁻¹ := by
  have hτ_pos : 0 < τ := by linarith
  have hMh_pos : 0 < max (2 : ℝ) (4 * τ / p) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let K : ℝ := C_1 ^ 2 * ((8 * τ / p) ^ (3 : ℕ) + (5 : ℝ) ^ (2 * τ) * (1 / p + 16 * p / τ) +
    (max 2 (4 * τ / p)) ^ 2)
  have hK_pos : 0 < K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK_pos, ?_⟩
  intro μ₀ μ₁ N E₁ hE₁ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hE₁_0 hE₁_1 hE₁_2
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ_le.trans hinv₀
  have hE₁' := contDiffOn_reflect_two hE₁
  apply h1SemiNorm_le_of_sq_le (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hK_pos.le, Real.sq_sqrt hμ₁.le,
    show ((N : ℝ)⁻¹) ^ 2 = (N : ℝ) ^ (-2 : ℤ) by rw [zpow_neg, zpow_ofNat, inv_pow],
    h1SemiNormSq_lagrangeInterp_reflect
      (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
      (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN)
      (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₁ hμ₀ hinv₁ hinv₀ hσ₁ hσ₀)
      (bakhvalovFin_zero τ p μ₁ μ₀ N) (bakhvalovFin_last τ p μ₁ μ₀ hN)
      (fun j ↦ by
        simp only [bakhvalovFin_apply, Fin.val_rev]
        have hj : N + 1 - (j.1 + 1) = N - j.1 := by omega
        rw [hj]
        exact (bakhvalovNode_reflect τ p μ₀ μ₁ hN hdiv4 (by omega)).symm)
      (hE₁.of_le one_le_two) (hE₁'.of_le one_le_two)]
  exact interp_left_h1SemiNormSq_le hp hτ hC1 hE₁' hμ₁ hμ₀ hN hdiv4 hinv₁ hinv₀ hσ₁ hσ₀
    (fun t ht ↦ by
      simpa only [sub_sub_cancel] using hE₁_0 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ by
      rw [(deriv_reflect_Ioo hE₁ ht).1, abs_neg]
      simpa only [sub_sub_cancel] using hE₁_1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ by
      rw [(deriv_reflect_Ioo hE₁ ht).2]
      simpa only [sub_sub_cancel] using hE₁_2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- `H¹` seminorm Lagrange interpolation error bound for the smooth component `S`:
`|S - S^I|₁ ≤ C N⁻¹`. -/
theorem interp_S_h1SemiNorm_le {p τ C_S : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hCS : 0 < C_S) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {S : ℝ → ℝ} (hS : ContDiffOn ℝ 2 S (Icc (0 : ℝ) 1))
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 S x| ≤ C_S) →
      h1SemiNorm
        (contDiffOn_toH1 (hS.of_le one_le_two) -
          lagrangeInterpH1
            (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ_le.trans hinv₀)
              hσ₀ hσ₁)
            (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) S) ≤
        C * (N : ℝ)⁻¹ := by
  have hτ_pos : 0 < τ := by linarith
  let Mh : ℝ := max 2 (4 * τ / p)
  have hMh_pos : 0 < Mh := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C_S * Mh, by positivity, ?_⟩
  intro μ₀ μ₁ N S hS hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hS_2
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ_le.trans hinv₀
  have hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
  have hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  apply h1SemiNorm_le_of_sq_le (by positivity)
  rw [h1SemiNormSq_sub_lagrangeInterpH1_eq hx hx0 hx1 (hS.of_le one_le_two)]
  let x := bakhvalovFin τ p μ₀ μ₁ N
  have hterm : ∀ k : Fin N,
      ∫ t in x k.castSucc..x k.succ,
        (deriv S t - (S (x k.succ) - S (x k.castSucc)) / (x k.succ - x k.castSucc)) ^ 2 ≤
        (x k.succ - x k.castSucc) * ((C_S * Mh * (N : ℝ)⁻¹) ^ 2) := by
    intro k
    have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
    have hsub_cc : Icc (x k.castSucc) (x k.succ) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1
        (mesh_node_mem_Icc hx hx0 hx1 k.succ).2
    have hloc := intervalIntegral_deriv_sub_endpointLinearInterp_sq_le_sup hlt (hS.mono hsub_cc)
      (fun t ht ↦ hS_2 t ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
        ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩)
    have hstep_le : x k.succ - x k.castSucc ≤ Mh * (N : ℝ)⁻¹ := by
      rw [bakhvalov_step_eq_meshSize]
      exact meshSize_le_inv_N hp hτ_pos.le hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ k.isLt
    have hh2 := pow_le_pow_left₀ (sub_nonneg.mpr hlt.le) hstep_le 2
    calc _ ≤ (x k.succ - x k.castSucc) ^ 3 * C_S ^ 2 := hloc
      _ = (x k.succ - x k.castSucc) * (C_S ^ 2 * (x k.succ - x k.castSucc) ^ 2) := by ring
      _ ≤ (x k.succ - x k.castSucc) * (C_S ^ 2 * (Mh * (N : ℝ)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh2 (sq_nonneg C_S))
            (sub_nonneg.mpr hlt.le)
      _ = (x k.succ - x k.castSucc) * ((C_S * Mh * (N : ℝ)⁻¹) ^ 2) := by ring
  calc _ ≤ (∑ k : Fin N, (x k.succ - x k.castSucc)) * ((C_S * Mh * (N : ℝ)⁻¹) ^ 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (C_S * Mh * (N : ℝ)⁻¹) ^ 2 := by rw [sum_meshSize_eq_one hx0 hx1, one_mul]

/-- **Lemma 7**: Combined `H¹(0, 1)` seminorm Lagrange interpolation error
bounds for the smooth and boundary-layer components `S, E₀, E₁`. -/
theorem interp_h1SemiNorm_bounds {p τ C_S C_0 C_1 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ)
    (hCS : 0 < C_S) (hC0 : 0 < C_0) (hC1 : 0 < C_1) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {S E₀ E₁ : ℝ → ℝ}
      (hS : ContDiffOn ℝ 2 S (Icc (0 : ℝ) 1))
      (hE₀ : ContDiffOn ℝ 2 E₀ (Icc (0 : ℝ) 1)) (hE₁ : ContDiffOn ℝ 2 E₁ (Icc (0 : ℝ) 1))
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 S x| ≤ C_S) →
      (∀ x ∈ Icc (0 : ℝ) 1, |E₀ x| ≤ C_0 * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |deriv E₀ x| ≤ C_0 * μ₀ * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 E₀ x| ≤ C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Icc (0 : ℝ) 1, |E₁ x| ≤ C_1 * Real.exp (-p * μ₁ * (1 - x))) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |deriv E₁ x| ≤ C_1 * μ₁ * Real.exp (-p * μ₁ * (1 - x))) →
      (∀ x ∈ Ioo (0 : ℝ) 1,
        |iteratedDeriv 2 E₁ x| ≤ C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - x))) →
      let hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀
        (hμ_le.trans hinv₀) hσ₀ hσ₁
      let hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
      let hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
      h1SemiNorm (contDiffOn_toH1 (hE₀.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 E₀) ≤
        C * Real.sqrt μ₀ * (N : ℝ)⁻¹ ∧
      h1SemiNorm (contDiffOn_toH1 (hE₁.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 E₁) ≤
        C * Real.sqrt μ₁ * (N : ℝ)⁻¹ ∧
      h1SemiNorm (contDiffOn_toH1 (hS.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 S) ≤
        C * (N : ℝ)⁻¹ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := interp_E0_h1SemiNorm_le (τ := τ) hp hτ hC0
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := interp_E1_h1SemiNorm_le (τ := τ) hp hτ hC1
  obtain ⟨Cₛ, hCₛ_pos, hCₛ⟩ := interp_S_h1SemiNorm_le (τ := τ) hp hτ hCS
  let C : ℝ := max (max C₀ C₁) Cₛ
  refine ⟨C, lt_of_lt_of_le (lt_of_lt_of_le hC₀_pos (le_max_left _ _)) (le_max_left _ _), ?_⟩
  intro μ₀ μ₁ N S E₀ E₁ hS hE₀ hE₁ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁
    hS2 hE00 hE01 hE02 hE10 hE11 hE12
  refine ⟨(hC₀ hE₀ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hE00 hE01 hE02).trans ?_,
    (hC₁ hE₁ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hE10 hE11 hE12).trans ?_,
    (hCₛ hS hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁ hS2).trans ?_⟩
  · have : C₀ ≤ C := (le_max_left C₀ C₁).trans (le_max_left _ _); gcongr
  · have : C₁ ≤ C := (le_max_right C₀ C₁).trans (le_max_left _ _); gcongr
  · have : Cₛ ≤ C := le_max_right _ _; gcongr

/-! ### 4. Theorem 1: Energy-Norm Interpolation Bound -/

/-- **Theorem 1 (component form)**: Energy-norm Lagrange
interpolation error bound `‖u - u^I‖_E ≤ C (ε₂ + √ε₁)^{1/2} N⁻¹ + C N^{-2}` from the solution
decomposition `u = S + E₀ + E₁`. -/
theorem interp_energyNorm_le_of_decomp {p τ C_S C_0 C_1 C_mu : ℝ}
    (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hCS : 0 < C_S) (hC0 : 0 < C_0) (hC1 : 0 < C_1)
    (hCmu : 0 < C_mu) :
    ∃ C > 0, ∀ {ε₁ ε₂ μ₀ μ₁ : ℝ} {N : ℕ} {u S E₀ E₁ : ℝ → ℝ}
      (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1)) (hS : ContDiffOn ℝ 2 S (Icc (0 : ℝ) 1))
      (hE₀ : ContDiffOn ℝ 2 E₀ (Icc (0 : ℝ) 1)) (hE₁ : ContDiffOn ℝ 2 E₁ (Icc (0 : ℝ) 1)),
      0 < ε₁ → 0 < ε₂ →
      ∀ (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
        (hμ_le : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
        (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      ε₁ * μ₁ ≤ C_mu * (ε₂ + Real.sqrt ε₁) →
      (∀ x ∈ Icc (0 : ℝ) 1, u x = S x + E₀ x + E₁ x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 S x| ≤ C_S) →
      (∀ x ∈ Icc (0 : ℝ) 1, |E₀ x| ≤ C_0 * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |deriv E₀ x| ≤ C_0 * μ₀ * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 E₀ x| ≤ C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Icc (0 : ℝ) 1, |E₁ x| ≤ C_1 * Real.exp (-p * μ₁ * (1 - x))) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |deriv E₁ x| ≤ C_1 * μ₁ * Real.exp (-p * μ₁ * (1 - x))) →
      (∀ x ∈ Ioo (0 : ℝ) 1,
        |iteratedDeriv 2 E₁ x| ≤ C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - x))) →
      energyNorm ε₁
        (contDiffOn_toH1 (hu.of_le one_le_two) -
          lagrangeInterpH1
            (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ_le.trans hinv₀)
              hσ₀ hσ₁)
            (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) u) ≤
        C * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ + C * (N : ℝ) ^ (-2 : ℤ) := by
  obtain ⟨CL2, hCL2_pos, hCL2⟩ := interp_l2Norm_bounds (τ := τ) hp hτ hCS hC0 hC1
  obtain ⟨CH1, hCH1_pos, hCH1⟩ := interp_h1SemiNorm_bounds (τ := τ) hp hτ hCS hC0 hC1
  let C : ℝ := max CL2 (3 * CH1 * Real.sqrt C_mu)
  refine ⟨C, lt_of_lt_of_le hCL2_pos (le_max_left _ _), ?_⟩
  intro ε₁ ε₂ μ₀ μ₁ N u S E₀ E₁ hu hS hE₀ hE₁ hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁
    hεμ hdec hS2 hE00 hE01 hE02 hE10 hE11 hE12
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ_le.trans hinv₀
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hμ₀_le_μ₁ : μ₀ ≤ μ₁ := (inv_le_inv₀ hμ₁ hμ₀).mp hμ_le
  have hμ₁_ge1 : (1 : ℝ) ≤ μ₁ :=
    (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N).trans ((inv_le_inv₀ hμ₁ hNpos).mp hinv₁)
  have hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
  have hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  have hl2_u : l2Norm (contDiffOn_toH1 (hu.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 u) ≤
      CL2 * (N : ℝ) ^ (-2 : ℤ) :=
    (le_add_of_nonneg_left (l2Norm_nonneg _)).trans
      (hCL2 hu hS hE₀ hE₁ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁
        hdec hS2 hE00 hE02 hE10 hE12).2.2
  obtain ⟨hh1_E0, hh1_E1, hh1_S⟩ := hCH1 hS hE₀ hE₁ hμ₀ hμ₁ hN hdiv4 hμ_le hinv₀ hσ₀ hσ₁
    hS2 hE00 hE01 hE02 hE10 hE11 hE12
  have hsqrt_eps1 : Real.sqrt ε₁ ≤ Real.sqrt C_mu * Real.sqrt (ε₂ + Real.sqrt ε₁) := by
    rw [← Real.sqrt_mul hCmu.le]
    exact Real.sqrt_le_sqrt ((le_mul_of_one_le_right hε₁.le hμ₁_ge1).trans hεμ)
  have hsqrt_0 : Real.sqrt ε₁ * Real.sqrt μ₀ ≤ Real.sqrt C_mu * Real.sqrt (ε₂ + Real.sqrt ε₁) := by
    rw [← Real.sqrt_mul hε₁.le, ← Real.sqrt_mul hCmu.le]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hμ₀_le_μ₁ hε₁.le).trans hεμ)
  have hsqrt_1 : Real.sqrt ε₁ * Real.sqrt μ₁ ≤ Real.sqrt C_mu * Real.sqrt (ε₂ + Real.sqrt ε₁) := by
    rw [← Real.sqrt_mul hε₁.le, ← Real.sqrt_mul hCmu.le]; exact Real.sqrt_le_sqrt hεμ
  have hh1_u : Real.sqrt ε₁ *
      h1SemiNorm (contDiffOn_toH1 (hu.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 u) ≤
      3 * CH1 * Real.sqrt C_mu * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ := by
    have htri : h1SemiNorm (contDiffOn_toH1 (hu.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 u) ≤
        h1SemiNorm (contDiffOn_toH1 (hS.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 S) +
        h1SemiNorm (contDiffOn_toH1 (hE₀.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 E₀) +
        h1SemiNorm (contDiffOn_toH1 (hE₁.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 E₁) := by
      rw [interpErr_decomp hx hx0 hx1 (hu.of_le one_le_two) (hS.of_le one_le_two)
        (hE₀.of_le one_le_two) (hE₁.of_le one_le_two) hdec]
      exact (h1SemiNorm_add_le _ _).trans (add_le_add (h1SemiNorm_add_le _ _) le_rfl)
    calc _ ≤ Real.sqrt ε₁ * (CH1 * (N : ℝ)⁻¹ + CH1 * Real.sqrt μ₀ * (N : ℝ)⁻¹ +
            CH1 * Real.sqrt μ₁ * (N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (htri.trans (by linarith)) (Real.sqrt_nonneg _)
      _ = CH1 * (Real.sqrt ε₁ + Real.sqrt ε₁ * Real.sqrt μ₀ + Real.sqrt ε₁ * Real.sqrt μ₁) *
            (N : ℝ)⁻¹ := by ring
      _ ≤ CH1 * (Real.sqrt C_mu * Real.sqrt (ε₂ + Real.sqrt ε₁) +
            Real.sqrt C_mu * Real.sqrt (ε₂ + Real.sqrt ε₁) +
            Real.sqrt C_mu * Real.sqrt (ε₂ + Real.sqrt ε₁)) * (N : ℝ)⁻¹ := by gcongr
      _ = 3 * CH1 * Real.sqrt C_mu * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ := by ring
  have h1 : 3 * CH1 * Real.sqrt C_mu * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ ≤
      C * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ := by
    have : 3 * CH1 * Real.sqrt C_mu ≤ C := le_max_right _ _; gcongr
  have h2 : CL2 * (N : ℝ) ^ (-2 : ℤ) ≤ C * (N : ℝ) ^ (-2 : ℤ) := by
    have : CL2 ≤ C := le_max_left _ _; gcongr
  exact (energyNorm_le_add hε₁.le _).trans (add_le_add (hh1_u.trans h1) (hl2_u.trans h2))

end Papers.arxiv_2011_05631
