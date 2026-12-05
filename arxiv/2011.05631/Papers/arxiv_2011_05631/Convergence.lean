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

public import Papers.arxiv_2011_05631.Benchmark
public import Papers.arxiv_2011_05631.ConvectionBounds
public import Papers.arxiv_2011_05631.ConvectionLeft
public import Papers.arxiv_2011_05631.Decomposition
public import Papers.arxiv_2011_05631.Defs
public import Papers.arxiv_2011_05631.FiniteElement
public import Papers.arxiv_2011_05631.Interpolation
public import Papers.arxiv_2011_05631.Mesh
public import Papers.arxiv_2011_05631.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Supercloseness and Uniform Convergence in the Energy Norm

Section 4 convergence analysis and the three headline theorems of Zhang and Lv (`arXiv:2011.05631`)
for the linear Galerkin finite element method on the two-layer Bakhvalov-type mesh:

- `bilinearForm_piU_sub_eq_eight_terms`: exact eight-term Galerkin error decomposition
  `a(Π u - u, χ) = I + II + III + IV + V + VI + VII + VIII` (Eq. (22)).
- `terms_II_VI_VII_VIII_le`: combined estimate `|(II + VIII) + (VI + VII)| ≤ C N⁻² ‖χ‖_E`
  (Eq. (24)).
- `chi_energyNorm_le`: modified-interpolant supercloseness bound
  `‖Π u - u^N‖_E ≤ C √ε₂ N⁻² √(ln N) + C N⁻²` (Eq. (40)).
- `interp_energyNorm_le`: **Theorem 1**, energy-norm Lagrange interpolation estimate
  `‖u - u^I‖_E ≤ C (ε₂ + √ε₁)^{1/2} N⁻¹ + C N⁻²` directly for the exact weak solution
  `u ∈ H¹₀(0, 1)`.
- `supercloseness_energyNorm_le`: **Theorem 2**, energy-norm supercloseness
  `‖u^I - u^N‖_E ≤ C √ε₂ N⁻² √(ln N) + C N⁻²`.
- `uniform_convergence_energyNorm_le`: **Theorem 3**, parameter-uniform optimal convergence
  `‖u - u^N‖_E ≤ C (ε₂ + √ε₁)^{1/2} N⁻¹ + C N⁻²`.
- `benchmark_headline_theorems_inhabited`: direct instantiation of Theorems 1–3 on the Section 5
  exact-solution benchmark witness.

## Source correspondence

Corresponds to Theorem 1 (Section 3) and Section 4 (Eq. (22), Eq. (24), Eq. (40), Theorems 2–3)
of Jin Zhang and Yanhui Lv, *Supercloseness of finite element method on a Bakhvalov-type mesh for
a singularly perturbed problem with two parameters*, `arXiv:2011.05631`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open MeasureTheory Set
open scoped InnerProductSpace

/-! ### Private Sobolev, integration-by-parts, and Cauchy–Schwarz helpers -/

private lemma ae_uIoc_of_ae_Ioo' {a b : ℝ} (hab : a ≤ b) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b → P t := by
  rw [uIoc_of_le hab, ← ae_restrict_iff' measurableSet_Ioc]
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private lemma contRep_injective' {u v : H1Unit} (h : ∀ t, contRep u t = contRep v t) : u = v := by
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  ext t; simpa only [contRep_def] using h t

private def contRepL' : H1Unit →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one

private lemma contRep_eq_contRepL' (u : H1Unit) : contRep u = contRepL' u := contRep_def u

private lemma contRep_add_apply' (u v : H1Unit) (t : Icc (0 : ℝ) 1) :
    contRep (u + v) t = contRep u t + contRep v t := by
  rw [contRep_eq_contRepL', contRep_eq_contRepL', contRep_eq_contRepL', map_add]; rfl

private lemma contRep_sub_apply' (u v : H1Unit) (t : Icc (0 : ℝ) 1) :
    contRep (u - v) t = contRep u t - contRep v t := by
  rw [contRep_eq_contRepL', contRep_eq_contRepL', contRep_eq_contRepL', map_sub]; rfl

private lemma value_ae_eq_contRep' (u : H1Unit) :
    TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ contRep u (projIcc (0 : ℝ) 1 zero_le_one t) := by
  simp only [contRep_def]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u

private lemma ae_hasDerivAt_contRep' (u : H1Unit) :
    ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ contRep u (projIcc (0 : ℝ) 1 zero_le_one s))
        (TauCeti.W1p.gradient u t) t := by
  simp only [contRep_def]
  exact TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one u

private lemma memLp_two_mul_continuousOn' {a f : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun t ↦ a t * f t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have ha_m : AEStronglyMeasurable a (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (ha.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  refine (hf.norm.const_mul (max M 0)).mono' (ha_m.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_left M 0)) (norm_nonneg _)

private lemma intervalIntegrable_mul_mul_of_continuousOn' {a f g : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ a t * f t * g t) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ((memLp_two_mul_continuousOn' ha hf).integrable_mul hg)

private lemma abs_integral_mul_lp_le' (f g : Lp ℝ 2 (volume.restrict (unitOpen : Set ℝ))) :
    |∫ t in (0 : ℝ)..1, f t * g t| ≤ ‖f‖ * ‖g‖ := by
  have heq : ∫ t in (0 : ℝ)..1, f t * g t = ⟪f, g⟫_ℝ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [RCLike.inner_apply, mul_comm])
  rw [heq]; exact abs_real_inner_le_norm f g

private lemma abs_integral_mul_mul_lp_le' {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, |a t| ≤ M)
    (f g : Lp ℝ 2 (volume.restrict (unitOpen : Set ℝ))) :
    |∫ t in (0 : ℝ)..1, a t * f t * g t| ≤ M * ‖f‖ * ‖g‖ := by
  have hmem : MemLp (fun t ↦ a t * f t) 2 (volume.restrict (unitOpen : Set ℝ)) :=
    memLp_two_mul_continuousOn' ha (Lp.memLp f)
  let af : Lp ℝ 2 (volume.restrict (unitOpen : Set ℝ)) := hmem.toLp (fun t ↦ a t * f t)
  have hcongr : ∫ t in (0 : ℝ)..1, a t * f t * g t = ∫ t in (0 : ℝ)..1, af t * g t := by
    refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo' zero_le_one ?_)
    filter_upwards [hmem.coeFn_toLp] with t ht; dsimp only [af]; rw [ht]
  have hnorm : ‖af‖ ≤ M * ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) ?_
    calc eLpNorm af 2 (volume.restrict (Ioo (0 : ℝ) 1))
        = eLpNorm (fun t ↦ a t * f t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
          eLpNorm_congr_ae hmem.coeFn_toLp
      _ ≤ eLpNorm (M • (f : ℝ → ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
          refine eLpNorm_mono_ae hmem.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, norm_mul,
            Real.norm_of_nonneg hM]
          exact mul_le_mul_of_nonneg_right (hbound t (Ioo_subset_Icc_self ht)) (norm_nonneg _)
      _ = ENNReal.ofReal M * eLpNorm f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]
  rw [hcongr]
  exact (abs_integral_mul_lp_le' af g).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg g))

private lemma exists_bound_pos_on_Icc' {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ∃ M > 0, ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  have h := hM₀ t ht
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

private lemma integral_b_mul_gradient_mul_value_eq {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1)) (w : H1Unit) (χ : H10Unit) :
    ∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.gradient w t * TauCeti.W1p.value (χ : H1Unit) t =
      -(∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.value w t * TauCeti.W1p.gradient (χ : H1Unit) t) -
        ∫ t in (0 : ℝ)..1, derivWithin b (Icc (0 : ℝ) 1) t * TauCeti.W1p.value w t *
          TauCeti.W1p.value (χ : H1Unit) t := by
  let wc : ℝ → ℝ := fun t ↦ contRep w (projIcc (0 : ℝ) 1 zero_le_one t)
  let χc : ℝ → ℝ := fun t ↦ contRep (χ : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)
  have hw_ac : AbsolutelyContinuousOnInterval wc 0 1 := by
    simpa only [wc, contRep_def] using
      TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one w
  have hχ_ac : AbsolutelyContinuousOnInterval χc 0 1 := by
    simpa only [χc, contRep_def] using
      TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one (χ : H1Unit)
  have hb_ac : AbsolutelyContinuousOnInterval b 0 1 := by
    have h := hb; rw [← uIcc_of_le zero_le_one] at h; exact h.absolutelyContinuousOnInterval
  have hbχ_ac : AbsolutelyContinuousOnInterval (fun t ↦ b t * χc t) 0 1 :=
    (hb_ac.prodMk hχ_ac).comp_of_contDiffAt (φ := fun p : ℝ × ℝ ↦ p.1 * p.2)
      (fun _ _ ↦ contDiff_mul.contDiffAt)
  have hb_der : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt b (derivWithin b (Icc (0 : ℝ) 1) t) t := by
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ (1 : ℝ))] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have hopen : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hdw := (hb.differentiableOn one_ne_zero t (Ioo_subset_Icc_self hopen)).hasDerivWithinAt
    exact hdw.hasDerivAt (Icc_mem_nhds hopen.1 hopen.2)
  have hbχ_der : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ b s * χc s)
        (derivWithin b (Icc (0 : ℝ) 1) t * χc t + b t * TauCeti.W1p.gradient (χ : H1Unit) t) t := by
    filter_upwards [hb_der, ae_hasDerivAt_contRep' (χ : H1Unit)] with t htb htχ hmem
    exact (htb hmem).mul (htχ hmem)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hbχ_ac hw_ac hbχ_der (ae_hasDerivAt_contRep' w)
  have hχ0 : χc 0 = 0 := by
    simp only [χc, projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one), Set.Icc.mk_zero,
      contRep_h10_zero]
  have hχ1 : χc 1 = 0 := by
    simp only [χc, projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one), Set.Icc.mk_one,
      contRep_h10_one]
  simp only [hχ0, hχ1, mul_zero, zero_mul, sub_self, zero_sub] at hibp
  have hb'_cont : ContinuousOn (derivWithin b (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hb.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hw_val := value_ae_eq_contRep' w
  have hχ_val := value_ae_eq_contRep' (χ : H1Unit)
  have hLHS : ∫ t in (0 : ℝ)..1, b t * χc t * TauCeti.W1p.gradient w t =
      ∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.gradient w t * TauCeti.W1p.value (χ : H1Unit) t :=
    intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_Ioo' zero_le_one (hχ_val.mono fun t ht ↦ by rw [ht]; dsimp only [χc]; ring))
  have hRHS : ∫ t in (0 : ℝ)..1,
        (derivWithin b (Icc (0 : ℝ) 1) t * χc t + b t * TauCeti.W1p.gradient (χ : H1Unit) t) *
          wc t =
      (∫ t in (0 : ℝ)..1, derivWithin b (Icc (0 : ℝ) 1) t * TauCeti.W1p.value w t *
          TauCeti.W1p.value (χ : H1Unit) t) +
      (∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.value w t * TauCeti.W1p.gradient (χ : H1Unit) t) := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_mul_mul_of_continuousOn' hb'_cont
        (Lp.memLp (TauCeti.W1p.value w)) (Lp.memLp (TauCeti.W1p.value (χ : H1Unit))))
      (intervalIntegrable_mul_mul_of_continuousOn' hb.continuousOn
        (Lp.memLp (TauCeti.W1p.value w)) (Lp.memLp (TauCeti.W1p.gradient (χ : H1Unit))))]
    refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo' zero_le_one ?_)
    filter_upwards [hw_val, hχ_val] with t hwt hχt
    rw [hwt, hχt]; dsimp only [wc, χc]; ring
  rw [hLHS, hRHS] at hibp; linarith

private lemma eq_contDiffOn_toH1_of_contRep {u : H1Unit} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hrep : ∀ t : Icc (0 : ℝ) 1, contRep u t = g t.1) :
    u = contDiffOn_toH1 hg :=
  contRep_injective' fun t ↦ (hrep t).trans (contRep_contDiffOn_toH1 hg t).symm

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv' (k : ℕ) (g : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDerivWithin k g (Icc (0 : ℝ) 1) x = iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hev : iteratedDerivWithin k g (Icc (0 : ℝ) 1) =ᶠ[nhds x] iteratedDeriv k g :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ ih hy
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hev.deriv_eq]

private lemma inv_N_sq_mul_sqrt_log_le_inv_N {N : ℕ} (hN : 16 ≤ N) :
    (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) ≤ (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : Real.log (N : ℝ) ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos hN_pos
    nlinarith
  have hsq : Real.sqrt (Real.log (N : ℝ)) ≤ (N : ℝ) := by
    simpa only [Real.sqrt_sq hN_pos.le] using Real.sqrt_le_sqrt hlog_le
  have hpow : (N : ℝ) ^ (-2 : ℤ) * (N : ℝ) = (N : ℝ)⁻¹ := by
    rw [zpow_neg, show (N : ℝ) ^ (2 : ℤ) = (N : ℝ) ^ (2 : ℕ) from zpow_natCast (N : ℝ) 2, sq,
      mul_inv, mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one]
  exact (mul_le_mul_of_nonneg_left hsq (zpow_nonneg hN_pos.le _)).trans_eq hpow

/-! ### 1. Eight-Term Galerkin Error Decomposition (Eq. (22)) -/

/-- **Eight-term error identity** (Eq. (22)): for `u = S + E₀ + E₁`,
`a(Π u - u, χ) = I + II + III + IV + V + VI + VII + VIII`, where `I = 0` for `χ ∈ V^N` and the
right-layer convection integral has been integrated by parts using `χ(0) = χ(1) = 0`. -/
theorem bilinearForm_piU_sub_eq_eight_terms {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    {N : ℕ} {x : Fin (N + 1) → ℝ} (hN3 : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1)
    {u : H10Unit} {u_cl S E₀ E₁ : ℝ → ℝ}
    (hS : ContDiffOn ℝ 1 S (Icc (0 : ℝ) 1)) (hE₀ : ContDiffOn ℝ 1 E₀ (Icc (0 : ℝ) 1))
    (hE₁ : ContDiffOn ℝ 1 E₁ (Icc (0 : ℝ) 1))
    (hrep : ∀ t : Icc (0 : ℝ) 1, contRep (u : H1Unit) t = u_cl t.1)
    (hdec : ∀ t, u_cl t = S t + E₀ t + E₁ t)
    (h0 : S 0 + E₀ 0 + E₁ 0 = 0) (h1 : S 1 + E₀ 1 + E₁ 1 = 0)
    (χ : H10Unit) :
    bilinearFormRaw ε₁ ε₂ b c
        ((piUH10 hN3 hx hx0 hx1 S E₀ E₁ h0 h1 : H1Unit) - (u : H1Unit)) (χ : H1Unit) =
      (ε₁ * ∫ t in (0 : ℝ)..1,
          TauCeti.W1p.gradient (lagrangeInterpH1 hx hx0 hx1 u_cl - (u : H1Unit)) t *
            TauCeti.W1p.gradient (χ : H1Unit) t) +
      (-(ε₁ * ∫ t in (0 : ℝ)..1,
          TauCeti.W1p.gradient (projE1H10 hN3 hx hx0 hx1 E₁ : H1Unit) t *
            TauCeti.W1p.gradient (χ : H1Unit) t)) +
      (ε₂ * ∫ t in (0 : ℝ)..1,
          b t * TauCeti.W1p.gradient (lagrangeInterpH1 hx hx0 hx1 S - contDiffOn_toH1 hS) t *
            TauCeti.W1p.value (χ : H1Unit) t) +
      (ε₂ * ∫ t in (0 : ℝ)..1,
          b t * TauCeti.W1p.gradient (lagrangeInterpH1 hx hx0 hx1 E₀ - contDiffOn_toH1 hE₀) t *
            TauCeti.W1p.value (χ : H1Unit) t) +
      (-(ε₂ * ∫ t in (0 : ℝ)..1,
          b t * TauCeti.W1p.value (piE1H1 hN3 hx hx0 hx1 E₁ - contDiffOn_toH1 hE₁) t *
            TauCeti.W1p.gradient (χ : H1Unit) t)) +
      (-(ε₂ * ∫ t in (0 : ℝ)..1,
          derivWithin b (Icc (0 : ℝ) 1) t *
            TauCeti.W1p.value (piE1H1 hN3 hx hx0 hx1 E₁ - contDiffOn_toH1 hE₁) t *
            TauCeti.W1p.value (χ : H1Unit) t)) +
      (∫ t in (0 : ℝ)..1,
          c t * TauCeti.W1p.value (lagrangeInterpH1 hx hx0 hx1 u_cl - (u : H1Unit)) t *
            TauCeti.W1p.value (χ : H1Unit) t) +
      (-(∫ t in (0 : ℝ)..1,
          c t * TauCeti.W1p.value (projE1H10 hN3 hx hx0 hx1 E₁ : H1Unit) t *
            TauCeti.W1p.value (χ : H1Unit) t)) := by
  set err : H1Unit := (piUH10 hN3 hx hx0 hx1 S E₀ E₁ h0 h1 : H1Unit) - (u : H1Unit)
  set eU : H1Unit := lagrangeInterpH1 hx hx0 hx1 u_cl - (u : H1Unit)
  set pE : H1Unit := (projE1H10 hN3 hx hx0 hx1 E₁ : H1Unit)
  set eS : H1Unit := lagrangeInterpH1 hx hx0 hx1 S - contDiffOn_toH1 hS
  set eE₀ : H1Unit := lagrangeInterpH1 hx hx0 hx1 E₀ - contDiffOn_toH1 hE₀
  set eE₁ : H1Unit := piE1H1 hN3 hx hx0 hx1 E₁ - contDiffOn_toH1 hE₁
  have herr1 : err = eU - pE := by
    apply contRep_injective'; intro t
    simp only [err, eU, pE, contRep_sub_apply', contRep_piUH10, contRep_lagrangeInterpH1,
      contRep_projE1H10, piU_eq_lagrangeInterp_sub_projE1 (le_of_lt hN3) x hdec]
    ring
  have herr2 : err = eS + eE₀ + eE₁ := by
    apply contRep_injective'; intro t
    simp only [err, eS, eE₀, eE₁, contRep_add_apply', contRep_sub_apply', contRep_piUH10,
      contRep_lagrangeInterpH1, contRep_piE1H1, contRep_contDiffOn_toH1, hrep t, piU_def, hdec]
    ring
  have hdiff : ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.gradient err t * TauCeti.W1p.gradient (χ : H1Unit) t =
      (∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient eU t * TauCeti.W1p.gradient (χ : H1Unit) t) -
      (∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient pE t * TauCeti.W1p.gradient (χ : H1Unit) t) := by
    have hintU : IntervalIntegrable
        (fun t ↦ TauCeti.W1p.gradient eU t * TauCeti.W1p.gradient (χ : H1Unit) t) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        ((Lp.memLp (TauCeti.W1p.gradient eU)).integrable_mul
          (Lp.memLp (TauCeti.W1p.gradient (χ : H1Unit))))
    have hintP : IntervalIntegrable
        (fun t ↦ TauCeti.W1p.gradient pE t * TauCeti.W1p.gradient (χ : H1Unit) t) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        ((Lp.memLp (TauCeti.W1p.gradient pE)).integrable_mul
          (Lp.memLp (TauCeti.W1p.gradient (χ : H1Unit))))
    rw [← intervalIntegral.integral_sub hintU hintP]
    have hg : TauCeti.W1p.gradient err =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ TauCeti.W1p.gradient eU t - TauCeti.W1p.gradient pE t := by
      rw [herr1, ← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply]
      exact Lp.coeFn_sub _ _
    exact intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_Ioo' zero_le_one (hg.mono fun t ht ↦ by rw [ht]; ring))
  have hreac : ∫ t in (0 : ℝ)..1,
        c t * TauCeti.W1p.value err t * TauCeti.W1p.value (χ : H1Unit) t =
      (∫ t in (0 : ℝ)..1, c t * TauCeti.W1p.value eU t * TauCeti.W1p.value (χ : H1Unit) t) -
      (∫ t in (0 : ℝ)..1, c t * TauCeti.W1p.value pE t * TauCeti.W1p.value (χ : H1Unit) t) := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_mul_mul_of_continuousOn' hc
        (Lp.memLp (TauCeti.W1p.value eU)) (Lp.memLp (TauCeti.W1p.value (χ : H1Unit))))
      (intervalIntegrable_mul_mul_of_continuousOn' hc
        (Lp.memLp (TauCeti.W1p.value pE)) (Lp.memLp (TauCeti.W1p.value (χ : H1Unit))))]
    have hv : TauCeti.W1p.value err =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ TauCeti.W1p.value eU t - TauCeti.W1p.value pE t := by
      rw [herr1, ← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
      exact Lp.coeFn_sub _ _
    exact intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_Ioo' zero_le_one (hv.mono fun t ht ↦ by rw [ht]; ring))
  have hconv : ∫ t in (0 : ℝ)..1,
        b t * TauCeti.W1p.gradient err t * TauCeti.W1p.value (χ : H1Unit) t =
      (∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.gradient eS t * TauCeti.W1p.value (χ : H1Unit) t) +
      (∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.gradient eE₀ t * TauCeti.W1p.value (χ : H1Unit) t) +
      (∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.gradient eE₁ t * TauCeti.W1p.value (χ : H1Unit) t) := by
    have hI_S := intervalIntegrable_mul_mul_of_continuousOn' hb.continuousOn
      (Lp.memLp (TauCeti.W1p.gradient eS)) (Lp.memLp (TauCeti.W1p.value (χ : H1Unit)))
    have hI_E0 := intervalIntegrable_mul_mul_of_continuousOn' hb.continuousOn
      (Lp.memLp (TauCeti.W1p.gradient eE₀)) (Lp.memLp (TauCeti.W1p.value (χ : H1Unit)))
    have hI_E1 := intervalIntegrable_mul_mul_of_continuousOn' hb.continuousOn
      (Lp.memLp (TauCeti.W1p.gradient eE₁)) (Lp.memLp (TauCeti.W1p.value (χ : H1Unit)))
    rw [← intervalIntegral.integral_add hI_S hI_E0,
      ← intervalIntegral.integral_add (hI_S.add hI_E0) hI_E1]
    have hg1 : TauCeti.W1p.gradient (eS + eE₀) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ TauCeti.W1p.gradient eS t + TauCeti.W1p.gradient eE₀ t := by
      rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
    have hg2 : TauCeti.W1p.gradient err =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ TauCeti.W1p.gradient (eS + eE₀) t + TauCeti.W1p.gradient eE₁ t := by
      rw [herr2, TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
    refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo' zero_le_one ?_)
    filter_upwards [hg1, hg2] with t h1t h2t
    rw [h2t, h1t]; ring
  rw [bilinearFormRaw_def, hdiff, hreac, hconv, integral_b_mul_gradient_mul_value_eq hb eE₁ χ]
  ring

/-! ### 2. Combined Estimate for `II, VI, VII, VIII` (Eq. (24)) -/

/-- **Combined estimate for Terms `II, VI, VII, VIII`** (Eq. (24)):
`|(II + VIII) + (VI + VII)| ≤ C N⁻² ‖χ‖_E` uniformly in `ε₁, ε₂, N` and `χ ∈ H¹₀(0, 1)`. -/
theorem terms_II_VI_VII_VIII_le {b c : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    {p τ C_S C_0 C_1 C_mu C_e : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ)
    (hCS : 0 < C_S) (hC0 : 0 < C_0) (hC1 : 0 < C_1) (hCmu : 0 < C_mu) (hCe : 0 < C_e) :
    ∃ C > 0, ∀ {ε₁ ε₂ μ₀ μ₁ : ℝ} {N : ℕ} {u : H10Unit} {u_cl S E₀ E₁ : ℝ → ℝ}
      (hu_cl : ContDiffOn ℝ 2 u_cl (Icc (0 : ℝ) 1)) (hS : ContDiffOn ℝ 2 S (Icc (0 : ℝ) 1))
      (hE₀ : ContDiffOn ℝ 2 E₀ (Icc (0 : ℝ) 1)) (hE₁ : ContDiffOn ℝ 2 E₁ (Icc (0 : ℝ) 1))
      {χ : H10Unit},
      0 < ε₁ → 0 < ε₂ → ∀ (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
      (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) (hμ₁₀ : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      ε₁ * μ₁ ≤ C_mu * (ε₂ + Real.sqrt ε₁) →
      ε₂ ≤ C_e * (N : ℝ)⁻¹ → Real.sqrt ε₁ ≤ C_e * (N : ℝ)⁻¹ →
      (∀ t : Icc (0 : ℝ) 1, contRep (u : H1Unit) t = u_cl t.1) →
      (∀ x ∈ Icc (0 : ℝ) 1, u_cl x = S x + E₀ x + E₁ x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 S x| ≤ C_S) →
      (∀ x ∈ Icc (0 : ℝ) 1, |E₀ x| ≤ C_0 * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 E₀ x| ≤ C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * x)) →
      (∀ x ∈ Icc (0 : ℝ) 1, |E₁ x| ≤ C_1 * Real.exp (-p * μ₁ * (1 - x))) →
      (∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 E₁ x| ≤ C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - x))) →
      let hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀
        (hμ₁₀.trans hinv₀) hσ₀ hσ₁
      let hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
      let hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
      |((-(ε₁ * ∫ t in (0 : ℝ)..1,
            TauCeti.W1p.gradient (projE1H10 (by omega) hx hx0 hx1 E₁ : H1Unit) t *
              TauCeti.W1p.gradient (χ : H1Unit) t)) +
        (-(∫ t in (0 : ℝ)..1,
            c t * TauCeti.W1p.value (projE1H10 (by omega) hx hx0 hx1 E₁ : H1Unit) t *
              TauCeti.W1p.value (χ : H1Unit) t))) +
        ((-(ε₂ * ∫ t in (0 : ℝ)..1,
            derivWithin b (Icc (0 : ℝ) 1) t *
              TauCeti.W1p.value (piE1H1 (by omega) hx hx0 hx1 E₁ -
                contDiffOn_toH1 (hE₁.of_le one_le_two)) t *
              TauCeti.W1p.value (χ : H1Unit) t)) +
        (∫ t in (0 : ℝ)..1,
            c t * TauCeti.W1p.value (lagrangeInterpH1 hx hx0 hx1 u_cl - (u : H1Unit)) t *
              TauCeti.W1p.value (χ : H1Unit) t))| ≤
        C * (N : ℝ) ^ (-2 : ℤ) * energyNorm ε₁ (χ : H1Unit) := by
  have hb'_cont : ContinuousOn (derivWithin b (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hb.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨Mb', hMb', hb'_bd⟩ := exists_bound_pos_on_Icc' hb'_cont
  obtain ⟨Mc, hMc, hc_bd⟩ := exists_bound_pos_on_Icc' hc
  obtain ⟨CP, hCP, hPE⟩ := projE1_energyNorm_le hp hτ hC1 hCmu
  obtain ⟨CPL2, hCPL2, hPL2⟩ := projE1_l2Norm_le hp hτ hC1
  obtain ⟨CL2, hCL2, hIL2⟩ := interp_l2Norm_bounds hp hτ hCS hC0 hC1
  set Ctot : ℝ := (1 + Mc) * (CP * (Real.sqrt (2 * C_e) + 1)) +
    Mb' * C_e * (CL2 + CPL2) + Mc * CL2
  refine ⟨Ctot, by positivity, ?_⟩
  intro ε₁ ε₂ μ₀ μ₁ N u u_cl S E₀ E₁ hu_cl hS hE₀ hE₁ χ hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀
    hσ₀ hσ₁ hεμ hε₂_le hε₁_le hrep hdec hS2 hE00 hE02 hE10 hE12
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ₁₀.trans hinv₀
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set hx := bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  set hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
  set hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  set pE : H1Unit := (projE1H10 (by omega) hx hx0 hx1 E₁ : H1Unit)
  have hN3_le_2 : (N : ℝ) ^ (-3 : ℤ) ≤ (N : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ hN1 (by norm_num)
  have hN52_le_2 : (N : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (N : ℝ) ^ (-2 : ℤ) := by
    rw [← Real.rpow_intCast (N : ℝ) (-2 : ℤ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hinv_le_1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hpE_E : energyNorm ε₁ pE ≤ CP * (Real.sqrt (2 * C_e) + 1) * (N : ℝ) ^ (-2 : ℤ) := by
    have h1 := hPE hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁ hεμ hE10
    have hsq : Real.sqrt (ε₂ + Real.sqrt ε₁) ≤ Real.sqrt (2 * C_e) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hsum : ε₂ + Real.sqrt ε₁ ≤ (2 * C_e) * (N : ℝ)⁻¹ := by linarith
      calc Real.sqrt (ε₂ + Real.sqrt ε₁)
          ≤ Real.sqrt ((2 * C_e) * (N : ℝ)⁻¹) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (2 * C_e) * Real.sqrt (N : ℝ)⁻¹ := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * C_e) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_inv, Real.sqrt_eq_rpow (N : ℝ), ← Real.rpow_neg hN_pos.le]
    have hNpow : (N : ℝ) ^ (-(5 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (-3 : ℤ) := by
      rw [← Real.rpow_add hN_pos, show -(5 / 2 : ℝ) + -(1 / 2 : ℝ) = (-3 : ℤ) by norm_num,
        Real.rpow_intCast]
    have hterm1 : CP * (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (ε₂ + Real.sqrt ε₁) ≤
        CP * Real.sqrt (2 * C_e) * (N : ℝ) ^ (-2 : ℤ) := by
      calc CP * (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (ε₂ + Real.sqrt ε₁)
          ≤ CP * (N : ℝ) ^ (-(5 / 2 : ℝ)) * (Real.sqrt (2 * C_e) * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = CP * Real.sqrt (2 * C_e) * ((N : ℝ) ^ (-(5 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
            ring
        _ = CP * Real.sqrt (2 * C_e) * (N : ℝ) ^ (-3 : ℤ) := by rw [hNpow]
        _ ≤ CP * Real.sqrt (2 * C_e) * (N : ℝ) ^ (-2 : ℤ) :=
            mul_le_mul_of_nonneg_left hN3_le_2 (by positivity)
    have hterm2 : CP * (N : ℝ) ^ (-3 : ℤ) ≤ CP * (N : ℝ) ^ (-2 : ℤ) :=
      mul_le_mul_of_nonneg_left hN3_le_2 hCP.le
    linarith [h1, hterm1, hterm2]
  have hII : |-(ε₁ * ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.gradient pE t * TauCeti.W1p.gradient (χ : H1Unit) t)| ≤
      energyNorm ε₁ pE * energyNorm ε₁ (χ : H1Unit) := by
    rw [abs_neg, abs_mul, abs_of_pos hε₁]
    have hcs := abs_integral_mul_lp_le'
      (TauCeti.W1p.gradient pE) (TauCeti.W1p.gradient (χ : H1Unit))
    rw [← h1SemiNorm_def, ← h1SemiNorm_def] at hcs
    have hrew : ε₁ * (h1SemiNorm pE * h1SemiNorm (χ : H1Unit)) =
        (Real.sqrt ε₁ * h1SemiNorm pE) * (Real.sqrt ε₁ * h1SemiNorm (χ : H1Unit)) := by
      have hsq : Real.sqrt ε₁ * Real.sqrt ε₁ = ε₁ := Real.mul_self_sqrt hε₁.le
      linear_combination -(h1SemiNorm pE * h1SemiNorm (χ : H1Unit)) * hsq
    exact (mul_le_mul_of_nonneg_left hcs hε₁.le).trans
      ((le_of_eq hrew).trans (mul_le_mul
        (sqrt_eps1_mul_h1SemiNorm_le_energyNorm hε₁.le pE)
        (sqrt_eps1_mul_h1SemiNorm_le_energyNorm hε₁.le (χ : H1Unit))
        (mul_nonneg (Real.sqrt_nonneg _) (h1SemiNorm_nonneg _)) (energyNorm_nonneg _ _)))
  have hVIII : |-(∫ t in (0 : ℝ)..1,
      c t * TauCeti.W1p.value pE t * TauCeti.W1p.value (χ : H1Unit) t)| ≤
      Mc * energyNorm ε₁ pE * energyNorm ε₁ (χ : H1Unit) := by
    rw [abs_neg]
    have hcs := abs_integral_mul_mul_lp_le' hc hMc.le hc_bd
      (TauCeti.W1p.value pE) (TauCeti.W1p.value (χ : H1Unit))
    rw [← l2Norm_def, ← l2Norm_def] at hcs
    exact hcs.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (l2Norm_le_energyNorm hε₁.le pE) hMc.le)
      (l2Norm_le_energyNorm hε₁.le (χ : H1Unit)) (l2Norm_nonneg _)
      (mul_nonneg hMc.le (energyNorm_nonneg _ _)))
  obtain ⟨-, hE1_L2, hSu_L2⟩ := hIL2 hu_cl hS hE₀ hE₁ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁
    hdec hS2 hE00 hE02 hE10 hE12
  have hpE_L2 := hPL2 hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁ hE10
  have hVI : |-(ε₂ * ∫ t in (0 : ℝ)..1,
      derivWithin b (Icc (0 : ℝ) 1) t *
        TauCeti.W1p.value (piE1H1 (by omega) hx hx0 hx1 E₁ -
          contDiffOn_toH1 (hE₁.of_le one_le_two)) t *
        TauCeti.W1p.value (χ : H1Unit) t)| ≤
      Mb' * C_e * (CL2 + CPL2) * (N : ℝ) ^ (-2 : ℤ) * energyNorm ε₁ (χ : H1Unit) := by
    rw [abs_neg, abs_mul, abs_of_pos hε₂]
    set eE1 : H1Unit := piE1H1 (by omega) hx hx0 hx1 E₁ - contDiffOn_toH1 (hE₁.of_le one_le_two)
    have hcs := abs_integral_mul_mul_lp_le' hb'_cont hMb'.le hb'_bd
      (TauCeti.W1p.value eE1) (TauCeti.W1p.value (χ : H1Unit))
    rw [← l2Norm_def, ← l2Norm_def] at hcs
    have heE1_eq : eE1 = -(contDiffOn_toH1 (hE₁.of_le one_le_two) -
        lagrangeInterpH1 hx hx0 hx1 E₁) + (-pE) := by
      simp only [eE1, piE1H1_eq_sub, pE]; abel
    have hl2_eE1 : l2Norm eE1 ≤ (CL2 + CPL2) * (N : ℝ) ^ (-2 : ℤ) := by
      have htri : l2Norm eE1 ≤
          l2Norm (contDiffOn_toH1 (hE₁.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 E₁) +
          l2Norm pE := by
        rw [heE1_eq]
        simpa only [l2Norm_neg] using
          l2Norm_add_le (-(contDiffOn_toH1 (hE₁.of_le one_le_two) -
            lagrangeInterpH1 hx hx0 hx1 E₁)) (-pE)
      have h1 := hE1_L2.trans (mul_le_mul_of_nonneg_left hN52_le_2 hCL2.le)
      have h2 := hpE_L2.trans (mul_le_mul_of_nonneg_left hN3_le_2 hCPL2.le)
      linarith
    have hε₂_bd : ε₂ ≤ C_e := hε₂_le.trans (mul_le_of_le_one_right hCe.le hinv_le_1)
    have h1 := (mul_le_mul_of_nonneg_left hcs hε₂.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left hl2_eE1 hMb'.le)
        (l2Norm_le_energyNorm hε₁.le (χ : H1Unit)) (l2Norm_nonneg _) (by positivity)) hε₂.le)
    refine h1.trans ?_
    rw [show ε₂ * (Mb' * ((CL2 + CPL2) * (N : ℝ) ^ (-2 : ℤ)) * energyNorm ε₁ (χ : H1Unit)) =
        ε₂ * (Mb' * (CL2 + CPL2) * (N : ℝ) ^ (-2 : ℤ) * energyNorm ε₁ (χ : H1Unit)) by ring,
      show Mb' * C_e * (CL2 + CPL2) * (N : ℝ) ^ (-2 : ℤ) * energyNorm ε₁ (χ : H1Unit) =
        C_e * (Mb' * (CL2 + CPL2) * (N : ℝ) ^ (-2 : ℤ) * energyNorm ε₁ (χ : H1Unit)) by ring]
    exact mul_le_mul_of_nonneg_right hε₂_bd
      (mul_nonneg (by positivity) (energyNorm_nonneg _ _))
  have hVII : |∫ t in (0 : ℝ)..1,
      c t * TauCeti.W1p.value (lagrangeInterpH1 hx hx0 hx1 u_cl - (u : H1Unit)) t *
        TauCeti.W1p.value (χ : H1Unit) t| ≤
      Mc * CL2 * (N : ℝ) ^ (-2 : ℤ) * energyNorm ε₁ (χ : H1Unit) := by
    have hu_eq : (u : H1Unit) = contDiffOn_toH1 (hu_cl.of_le one_le_two) :=
      eq_contDiffOn_toH1_of_contRep (hu_cl.of_le one_le_two) hrep
    have hcs := abs_integral_mul_mul_lp_le' hc hMc.le hc_bd
      (TauCeti.W1p.value (lagrangeInterpH1 hx hx0 hx1 u_cl - (u : H1Unit)))
      (TauCeti.W1p.value (χ : H1Unit))
    have hl2_eq : l2Norm (lagrangeInterpH1 hx hx0 hx1 u_cl - (u : H1Unit)) =
        l2Norm (contDiffOn_toH1 (hu_cl.of_le one_le_two) - lagrangeInterpH1 hx hx0 hx1 u_cl) := by
      rw [hu_eq, ← neg_sub, l2Norm_neg]
    rw [← l2Norm_def, ← l2Norm_def, hl2_eq] at hcs
    have hu_L2 : l2Norm (contDiffOn_toH1 (hu_cl.of_le one_le_two) -
        lagrangeInterpH1 hx hx0 hx1 u_cl) ≤ CL2 * (N : ℝ) ^ (-2 : ℤ) :=
      (le_add_of_nonneg_left (l2Norm_nonneg _)).trans hSu_L2
    exact hcs.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hu_L2 hMc.le)
      (l2Norm_le_energyNorm hε₁.le (χ : H1Unit)) (l2Norm_nonneg _) (by positivity)).trans_eq
      (by ring))
  have htri1 := abs_add_le
    ((-(ε₁ * ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.gradient pE t * TauCeti.W1p.gradient (χ : H1Unit) t)) +
      (-(∫ t in (0 : ℝ)..1,
        c t * TauCeti.W1p.value pE t * TauCeti.W1p.value (χ : H1Unit) t)))
    ((-(ε₂ * ∫ t in (0 : ℝ)..1,
        derivWithin b (Icc (0 : ℝ) 1) t *
          TauCeti.W1p.value (piE1H1 (by omega) hx hx0 hx1 E₁ -
            contDiffOn_toH1 (hE₁.of_le one_le_two)) t *
          TauCeti.W1p.value (χ : H1Unit) t)) +
      (∫ t in (0 : ℝ)..1,
        c t * TauCeti.W1p.value (lagrangeInterpH1 hx hx0 hx1 u_cl - (u : H1Unit)) t *
          TauCeti.W1p.value (χ : H1Unit) t))
  have htri2 := abs_add_le
    (-(ε₁ * ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.gradient pE t * TauCeti.W1p.gradient (χ : H1Unit) t))
    (-(∫ t in (0 : ℝ)..1,
        c t * TauCeti.W1p.value pE t * TauCeti.W1p.value (χ : H1Unit) t))
  have htri3 := abs_add_le
    (-(ε₂ * ∫ t in (0 : ℝ)..1,
        derivWithin b (Icc (0 : ℝ) 1) t *
          TauCeti.W1p.value (piE1H1 (by omega) hx hx0 hx1 E₁ -
            contDiffOn_toH1 (hE₁.of_le one_le_two)) t *
          TauCeti.W1p.value (χ : H1Unit) t))
    (∫ t in (0 : ℝ)..1,
        c t * TauCeti.W1p.value (lagrangeInterpH1 hx hx0 hx1 u_cl - (u : H1Unit)) t *
          TauCeti.W1p.value (χ : H1Unit) t)
  have h1Mc : (1 + Mc) * energyNorm ε₁ pE * energyNorm ε₁ (χ : H1Unit) ≤
      (1 + Mc) * (CP * (Real.sqrt (2 * C_e) + 1)) * (N : ℝ) ^ (-2 : ℤ) *
        energyNorm ε₁ (χ : H1Unit) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpE_E (by positivity))
      (energyNorm_nonneg _ _)).trans_eq (by ring)
  have hcomb : energyNorm ε₁ pE * energyNorm ε₁ (χ : H1Unit) +
      Mc * energyNorm ε₁ pE * energyNorm ε₁ (χ : H1Unit) =
      (1 + Mc) * energyNorm ε₁ pE * energyNorm ε₁ (χ : H1Unit) := by ring
  dsimp only [Ctot]
  linarith

/-! ### 3. Theorem 1: Interpolation Error on Exact Solution -/

/-- Strict monotonicity of the Bakhvalov-type mesh nodes derived from the PDE coefficient bounds
`b ≥ λ > 0`, `c ≥ β > 0`, `μ₀⁻¹ ≤ N⁻¹`, `σ₀, σ₁ ≤ 1/4`, `N ≥ 16`, `4 ∣ N`. -/
theorem bakhvalovFin_strictMono_pde {b c : ℝ → ℝ} {lam β p τ ε₁ ε₂ : ℝ} {N : ℕ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hlam : 0 < lam) (hβ : 0 < β)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hp : 0 < p) (hτ : 1 ≤ τ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hinv₀ : (mu0 ε₁ ε₂ b c)⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p (mu0 ε₁ ε₂ b c) ≤ 1 / 4) (hσ₁ : sigma τ p (mu1 ε₁ ε₂ b c) ≤ 1 / 4) :
    StrictMono (bakhvalovFin τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) N) :=
  bakhvalovFin_strictMono hp hτ hN hdiv4 (mu0_pos hε₁ hβ hb hc hc_ge)
    (mu1_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge) hinv₀
    ((inv_anti₀ (mu0_pos hε₁ hβ hb hc hc_ge) (mu0_le_mu1 hε₁ hε₂ hlam hb hc hb_ge)).trans hinv₀)
    hσ₀ hσ₁

/-- **Theorem 1**: Under `b, c, f ∈ C²([0, 1])`, `b ≥ λ > 0`,
`c ≥ β > 0`, `p, κ ∈ (0, 1)`, `τ ≥ 5/2`, `2 ‖b'‖_∞ ε₂ ≤ κ (1 - p)`, `μ₀⁻¹ ≤ N⁻¹`,
`σ₀, σ₁ ≤ 1/4`, `N ≥ 16` with `4 ∣ N`, the exact weak solution `u ∈ H¹₀(0, 1)` satisfies
`‖u - u^I‖_E ≤ C (ε₂ + √ε₁)^{1/2} N⁻¹ + C N⁻²` with `C > 0` independent of `ε₁, ε₂, N`. -/
theorem interp_energyNorm_le {b c f : ℝ → ℝ}
    (hb : ContDiffOn ℝ 2 b (Icc (0 : ℝ) 1)) (hc : ContDiffOn ℝ 2 c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1))
    {lam β p κ τ : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hτ : 5 / 2 ≤ τ) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {N : ℕ} {u : H10Unit}
      (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂),
      (2 : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) →
      ∀ (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
        (hinv₀ : (mu0 ε₁ ε₂ b c)⁻¹ ≤ (N : ℝ)⁻¹)
        (hσ₀ : sigma τ p (mu0 ε₁ ε₂ b c) ≤ 1 / 4)
        (hσ₁ : sigma τ p (mu1 ε₁ ε₂ b c) ≤ 1 / 4),
      IsWeakSolution ε₁ ε₂ b c f u →
      let hx := bakhvalovFin_strictMono_pde hb.continuousOn hc.continuousOn hlam hβ hb_ge hc_ge
        hp.1 (by linarith) hε₁ hε₂ hN hdiv4 hinv₀ hσ₀ hσ₁
      let hx0 := bakhvalovFin_zero τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) N
      let hx1 := bakhvalovFin_last τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) hN
      energyNorm ε₁ ((u : H1Unit) -
          lagrangeInterpH1 hx hx0 hx1
            (fun t ↦ contRep (u : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t))) ≤
        C * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ + C * (N : ℝ) ^ (-2 : ℤ) := by
  obtain ⟨Cdec, hCdec, hdec_all⟩ := exists_shishkin_decomposition (q := 2) (by norm_num)
    hb hc hf hlam hβ hb_ge hc_ge hp hκ
  obtain ⟨Cmu, hCmu, hmu_all⟩ := max_inv_mu0_eps1_mu1_le hlam hβ hb.continuousOn hc.continuousOn
    hb_ge hc_ge
  obtain ⟨C, hC, hThm1⟩ := interp_energyNorm_le_of_decomp hp.1 hτ hCdec hCdec hCdec hCmu
  refine ⟨C, hC, ?_⟩
  intro ε₁ ε₂ N u hε₁ hε₂ hb'_small hN hdiv4 hinv₀ hσ₀ hσ₁ hu
  have hμ₀ := mu0_pos (ε₂ := ε₂) hε₁ hβ hb.continuousOn hc.continuousOn hc_ge
  have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
  have hμ₁₀ : (mu1 ε₁ ε₂ b c)⁻¹ ≤ (mu0 ε₁ ε₂ b c)⁻¹ :=
    inv_anti₀ hμ₀ (mu0_le_mu1 hε₁ hε₂ hlam hb.continuousOn hc.continuousOn hb_ge)
  set u_cl : ℝ → ℝ := fun t ↦ contRep (u : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)
  have hu_cl := weakSolution_isClassicalSolution hε₁ hb.continuousOn hc.continuousOn
    hf.continuousOn hu
  have hu_cd2 : ContDiffOn ℝ 2 u_cl (Icc (0 : ℝ) 1) := ((isClassicalSolution_iff ..).mp hu_cl).1
  obtain ⟨S, E₀, E₁, hS, hE₀, hE₁, hdec, hbd⟩ := hdec_all hε₁ hε₂ hb'_small hu_cl
  have hu_eq : (u : H1Unit) = contDiffOn_toH1 (hu_cd2.of_le one_le_two) :=
    eq_contDiffOn_toH1_of_contRep (hu_cd2.of_le one_le_two) fun t ↦ by
      simp only [u_cl, projIcc_of_mem zero_le_one t.2]
  rw [hu_eq]
  exact hThm1 hu_cd2 hS hE₀ hE₁ hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁
    ((le_max_right _ _).trans (hmu_all hε₁ hε₂))
    (fun x _ ↦ hdec x)
    (fun x hx' ↦ by
      rw [← iteratedDerivWithin_Icc_eq_iteratedDeriv' 2 S hx']
      exact (hbd 2 le_rfl x (Ioo_subset_Icc_self hx')).1)
    (fun x hx' ↦ by
      have h0 := (hbd 0 (by norm_num) x hx').2.1
      simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using h0)
    (fun x hx' ↦ by
      have h1 := (hbd 1 (by norm_num) x (Ioo_subset_Icc_self hx')).2.1
      rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Icc_mem_nhds hx'.1 hx'.2),
        pow_one] at h1
      exact h1)
    (fun x hx' ↦ by
      rw [← iteratedDerivWithin_Icc_eq_iteratedDeriv' 2 E₀ hx']
      exact (hbd 2 le_rfl x (Ioo_subset_Icc_self hx')).2.1)
    (fun x hx' ↦ by
      have h0 := (hbd 0 (by norm_num) x hx').2.2
      simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using h0)
    (fun x hx' ↦ by
      have h1 := (hbd 1 (by norm_num) x (Ioo_subset_Icc_self hx')).2.2
      rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Icc_mem_nhds hx'.1 hx'.2),
        pow_one] at h1
      exact h1)
    (fun x hx' ↦ by
      rw [← iteratedDerivWithin_Icc_eq_iteratedDeriv' 2 E₁ hx']
      exact (hbd 2 le_rfl x (Ioo_subset_Icc_self hx')).2.2)

/-! ### 4. Modified-Interpolant Error (Eq. (40)) and Theorems 2–3 -/

/-- **Modified-interpolant supercloseness** (Eq. (40)): `‖Π u - u^N‖_E ≤ C √ε₂ N⁻² √(ln N) + C N⁻²`
for the Shishkin decomposition `u = S + E₀ + E₁` of the weak solution `u`. -/
theorem chi_energyNorm_le {b c f : ℝ → ℝ}
    (hb : ContDiffOn ℝ 3 b (Icc (0 : ℝ) 1)) (hc : ContDiffOn ℝ 3 c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ 3 f (Icc (0 : ℝ) 1))
    {lam β γ p κ τ : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hγ : 0 < γ)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hτ : 5 / 2 ≤ τ) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {N : ℕ} {u uN : H10Unit}
      (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂),
      (3 : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) →
      (∀ x ∈ Icc (0 : ℝ) 1, γ ≤ c x - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x) →
      ∀ (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
        (hinv₀ : (mu0 ε₁ ε₂ b c)⁻¹ ≤ (N : ℝ)⁻¹)
        (hσ₀ : sigma τ p (mu0 ε₁ ε₂ b c) ≤ 1 / 4)
        (hσ₁ : sigma τ p (mu1 ε₁ ε₂ b c) ≤ 1 / 4),
      let hx := bakhvalovFin_strictMono_pde hb.continuousOn hc.continuousOn hlam hβ hb_ge hc_ge
        hp.1 (by linarith) hε₁ hε₂ hN hdiv4 hinv₀ hσ₀ hσ₁
      let hx0 := bakhvalovFin_zero τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) N
      let hx1 := bakhvalovFin_last τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) hN
      IsWeakSolution ε₁ ε₂ b c f u →
      IsFESolution ε₁ ε₂ b c f (feSpace hx hx0 hx1) uN →
      ∃ S E₀ E₁ : ℝ → ℝ, ∃ (h0 : S 0 + E₀ 0 + E₁ 0 = 0) (h1 : S 1 + E₀ 1 + E₁ 1 = 0),
        (∀ x, contRep (u : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one x) = S x + E₀ x + E₁ x) ∧
        energyNorm ε₁ ((piUH10 (by omega) hx hx0 hx1 S E₀ E₁ h0 h1 : H1Unit) - (uN : H1Unit)) ≤
          C * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
            C * (N : ℝ) ^ (-2 : ℤ) ∧
        energyNorm ε₁ (projE1H10 (by omega) hx hx0 hx1 E₁ : H1Unit) ≤ C * (N : ℝ) ^ (-2 : ℤ) := by
  have hb1 : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1) := hb.of_le (by norm_num)
  obtain ⟨Cdec, hCdec, hdec_all⟩ := exists_shishkin_decomposition (q := 3) (by norm_num)
    hb hc hf hlam hβ hb_ge hc_ge hp hκ
  obtain ⟨Cmu, hCmu, hmu_all⟩ := max_inv_mu0_eps1_mu1_le hlam hβ hb.continuousOn hc.continuousOn
    hb_ge hc_ge
  obtain ⟨Ce, hCe, he_all⟩ := eps2_and_sqrt_eps1_le_inv_N hlam hβ hb.continuousOn hc.continuousOn
    hb_ge hc_ge
  have hCe2mu0_pos : 0 < lam⁻¹ * supNormOn c :=
    mul_pos (inv_pos.mpr hlam) (supNormOn_pos hβ hc.continuousOn hc_ge)
  have hClam_pos : 0 < (Real.sqrt lam)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hlam)
  obtain ⟨C2678, hC2678, h2678⟩ := terms_II_VI_VII_VIII_le hb1 hc.continuousOn hp.1 hτ
    hCdec hCdec hCdec hCmu hCe
  obtain ⟨CIII, hCIII, hIII_all⟩ := termIII_smooth_convection_le hb1 hp.1 hτ hCdec hCe
  obtain ⟨CIV, hCIV, hIV_all⟩ := termIV_leftLayer_convection_le hb1 hp.1 hτ hCdec hCe2mu0_pos
  obtain ⟨CV, hCV, hV_all⟩ := termV_rightLayer_convection_le hb.continuousOn hp.1 hτ hCdec hClam_pos
  obtain ⟨CP, hCP, hPE_all⟩ := projE1_energyNorm_le hp.1 hτ hCdec hCmu
  set α : ℝ := min 1 γ
  have hα : 0 < α := lt_min zero_lt_one hγ
  set C1 : ℝ := (CIII + CIV + CV) / α
  set C2 : ℝ := (C2678 + CIV) / α
  set C3 : ℝ := CP * (Real.sqrt (2 * Ce) + 1)
  refine ⟨max (max C1 C2) C3, lt_of_lt_of_le (lt_of_lt_of_le (by positivity : 0 < C1)
    (le_max_left _ _)) (le_max_left _ _), ?_⟩
  intro ε₁ ε₂ N u uN hε₁ hε₂ hb'_small hcoer hN hdiv4 hinv₀ hσ₀ hσ₁
  dsimp only
  intro hu huN
  have hμ₀ := mu0_pos (ε₂ := ε₂) hε₁ hβ hb.continuousOn hc.continuousOn hc_ge
  have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
  have hμ₁₀ : (mu1 ε₁ ε₂ b c)⁻¹ ≤ (mu0 ε₁ ε₂ b c)⁻¹ :=
    inv_anti₀ hμ₀ (mu0_le_mu1 hε₁ hε₂ hlam hb.continuousOn hc.continuousOn hb_ge)
  have hinv₁ : (mu1 ε₁ ε₂ b c)⁻¹ ≤ (N : ℝ)⁻¹ := hμ₁₀.trans hinv₀
  set hx := bakhvalovFin_strictMono hp.1 (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  set hx0 := bakhvalovFin_zero τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) N
  set hx1 := bakhvalovFin_last τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) hN
  set u_cl : ℝ → ℝ := fun t ↦ contRep (u : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)
  have hu_cl := weakSolution_isClassicalSolution hε₁ hb.continuousOn hc.continuousOn
    hf.continuousOn hu
  have hu_cl' := (isClassicalSolution_iff ..).mp hu_cl
  obtain ⟨S, E₀, E₁, hS, hE₀, hE₁, hdec, hbd⟩ := hdec_all hε₁ hε₂ hb'_small hu_cl
  have h0 : S 0 + E₀ 0 + E₁ 0 = 0 := (hdec 0).symm.trans hu_cl'.2.1
  have h1 : S 1 + E₀ 1 + E₁ 1 = 0 := (hdec 1).symm.trans hu_cl'.2.2.1
  set pi_u : H10Unit := piUH10 (by omega) hx hx0 hx1 S E₀ E₁ h0 h1
  set χ : H10Unit := pi_u - uN
  have hχ_mem : χ ∈ feSpace hx hx0 hx1 :=
    Submodule.sub_mem _ (piUH10_mem_feSpace (by omega) hx hx0 hx1 S E₀ E₁ h0 h1)
      (((isFESolution_iff ..).mp huN).1)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN3_le_2 : (N : ℝ) ^ (-3 : ℤ) ≤ (N : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ hN1 (by norm_num)
  have hlog1 : (1 : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) := one_le_sqrt_log_of_ge_sixteen hN
  obtain ⟨hε₂_le, hε₁_le⟩ := he_all hε₁ hε₂ hinv₀
  have hεμ : ε₁ * mu1 ε₁ ε₂ b c ≤ Cmu * (ε₂ + Real.sqrt ε₁) :=
    (le_max_right _ _).trans (hmu_all hε₁ hε₂)
  have hPE_bd : energyNorm ε₁ (projE1H10 (by omega) hx hx0 hx1 E₁ : H1Unit) ≤
      C3 * (N : ℝ) ^ (-2 : ℤ) := by
    have hE10 : ∀ x ∈ Icc (0 : ℝ) 1,
        |E₁ x| ≤ Cdec * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)) := fun x hx' ↦ by
      simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using (hbd 0 (by norm_num) x hx').2.2
    have h1 := hPE_all hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁ hεμ hE10
    have hsq : Real.sqrt (ε₂ + Real.sqrt ε₁) ≤ Real.sqrt (2 * Ce) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc Real.sqrt (ε₂ + Real.sqrt ε₁)
          ≤ Real.sqrt ((2 * Ce) * (N : ℝ)⁻¹) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (2 * Ce) * Real.sqrt (N : ℝ)⁻¹ := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * Ce) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_inv, Real.sqrt_eq_rpow (N : ℝ), ← Real.rpow_neg hN_pos.le]
    have hNpow : (N : ℝ) ^ (-(5 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (-3 : ℤ) := by
      rw [← Real.rpow_add hN_pos, show -(5 / 2 : ℝ) + -(1 / 2 : ℝ) = (-3 : ℤ) by norm_num,
        Real.rpow_intCast]
    have ht1 : CP * (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (ε₂ + Real.sqrt ε₁) ≤
        CP * Real.sqrt (2 * Ce) * (N : ℝ) ^ (-2 : ℤ) := by
      calc CP * (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (ε₂ + Real.sqrt ε₁)
          ≤ CP * (N : ℝ) ^ (-(5 / 2 : ℝ)) * (Real.sqrt (2 * Ce) * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = CP * Real.sqrt (2 * Ce) * ((N : ℝ) ^ (-(5 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
            ring
        _ = CP * Real.sqrt (2 * Ce) * (N : ℝ) ^ (-3 : ℤ) := by rw [hNpow]
        _ ≤ CP * Real.sqrt (2 * Ce) * (N : ℝ) ^ (-2 : ℤ) :=
            mul_le_mul_of_nonneg_left hN3_le_2 (by positivity)
    have ht2 : CP * (N : ℝ) ^ (-3 : ℤ) ≤ CP * (N : ℝ) ^ (-2 : ℤ) :=
      mul_le_mul_of_nonneg_left hN3_le_2 hCP.le
    dsimp only [C3]; linarith
  -- Coercivity + Galerkin orthogonality + 8-term identity
  have hcoer_χ : α * (energyNorm ε₁ (χ : H1Unit)) ^ 2 ≤
      bilinearFormRaw ε₁ ε₂ b c ((pi_u : H1Unit) - (u : H1Unit)) (χ : H1Unit) := by
    have hgal := galerkin_orthogonality hb.continuousOn hc.continuousOn hu huN hχ_mem
    have hsplit : (χ : H1Unit) = ((pi_u : H1Unit) - (u : H1Unit)) +
        ((u : H1Unit) - (uN : H1Unit)) := by simp only [χ, Submodule.coe_sub]; abel
    have h1 := bilinearForm_coercive_energy hε₁ hb1 hc.continuousOn hcoer χ
    rw [← energyNorm_sq hε₁.le] at h1
    have hsplit_bf : bilinearFormRaw ε₁ ε₂ b c (χ : H1Unit) (χ : H1Unit) =
        bilinearFormRaw ε₁ ε₂ b c ((pi_u : H1Unit) - (u : H1Unit)) (χ : H1Unit) := by
      conv_lhs => arg 5; rw [hsplit]
      rw [bilinearFormRaw_add_left ε₁ ε₂ hb.continuousOn hc.continuousOn, hgal, add_zero]
    rw [hsplit_bf] at h1
    exact h1
  have h8 := bilinearForm_piU_sub_eq_eight_terms (ε₁ := ε₁) (ε₂ := ε₂) (u := u)
    hb1 hc.continuousOn (by omega) hx hx0 hx1 (hS.of_le (by norm_num)) (hE₀.of_le (by norm_num))
    (hE₁.of_le (by norm_num)) (fun t ↦ by simp only [projIcc_of_mem zero_le_one t.2])
    hdec h0 h1 χ
  have hI : ε₁ * ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.gradient (lagrangeInterpH1 hx hx0 hx1 u_cl - (u : H1Unit)) t *
        TauCeti.W1p.gradient (χ : H1Unit) t = 0 := by
    rw [termI_eq_zero hx hx0 hx1 (u : H1Unit) hχ_mem, mul_zero]
  have h2678' := h2678 (u := u) hu_cl'.1 (hS.of_le (by norm_num)) (hE₀.of_le (by norm_num))
    (hE₁.of_le (by norm_num)) hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁ hεμ hε₂_le hε₁_le
    (fun t ↦ by simp only [projIcc_of_mem zero_le_one t.2]) (fun x _ ↦ hdec x)
    (fun x hx' ↦ by
      rw [← iteratedDerivWithin_Icc_eq_iteratedDeriv' 2 S hx']
      exact (hbd 2 (by norm_num) x (Ioo_subset_Icc_self hx')).1)
    (fun x hx' ↦ by
      simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using
        (hbd 0 (by norm_num) x hx').2.1)
    (fun x hx' ↦ by
      rw [← iteratedDerivWithin_Icc_eq_iteratedDeriv' 2 E₀ hx']
      exact (hbd 2 (by norm_num) x (Ioo_subset_Icc_self hx')).2.1)
    (fun x hx' ↦ by
      simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using
        (hbd 0 (by norm_num) x hx').2.2)
    (fun x hx' ↦ by
      rw [← iteratedDerivWithin_Icc_eq_iteratedDeriv' 2 E₁ hx']
      exact (hbd 2 (by norm_num) x (Ioo_subset_Icc_self hx')).2.2) (χ := χ)
  have hIII' := hIII_all hS hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁ hε₂_le
    (fun k hk x hx' ↦ (hbd k hk x hx').1) hχ_mem
  have hIV' := hIV_all hE₀ hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁
    (eps2_mul_mu0_le hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge)
    (fun k hk x hx' ↦ (hbd k hk x hx').2.1) hχ_mem
  have hV' := hV_all (hE₁.of_le (by norm_num)) hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁
    (eps2_mul_inv_sqrt_eps1_mu1_le hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge)
    (fun k hk x hx' ↦ (hbd k (by omega) x hx').2.2) hχ_mem
  have hIV_N2 : CIV * (Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
      (N : ℝ) ^ (-3 : ℤ)) * energyNorm ε₁ (χ : H1Unit) ≤
      (CIV * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
        CIV * (N : ℝ) ^ (-2 : ℤ)) * energyNorm ε₁ (χ : H1Unit) := by
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ))))
        hN3_le_2) hCIV.le
    exact (mul_le_mul_of_nonneg_right h (energyNorm_nonneg _ _)).trans_eq (by ring)
  have hV_log : CV * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * energyNorm ε₁ (χ : H1Unit) ≤
      CV * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) *
        energyNorm ε₁ (χ : H1Unit) := by
    have h := mul_le_mul_of_nonneg_left hlog1
      (by positivity : 0 ≤ CV * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ))
    rw [mul_one] at h
    exact mul_le_mul_of_nonneg_right h (energyNorm_nonneg _ _)
  have hquad : α * (energyNorm ε₁ (χ : H1Unit)) ^ 2 ≤
      ((CIII + CIV + CV) * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
        (C2678 + CIV) * (N : ℝ) ^ (-2 : ℤ)) * energyNorm ε₁ (χ : H1Unit) := by
    have hcomb : ∀ {lhs t1 t2 t3 t4 t5 t6 t7 t8 b2678 b3 b4 b5 : ℝ},
        lhs ≤ t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 →
        t1 = 0 → |(t2 + t8) + (t6 + t7)| ≤ b2678 →
        |t3| ≤ b3 → |t4| ≤ b4 → |t5| ≤ b5 →
        lhs ≤ b2678 + b3 + b4 + b5 :=
      fun {_ _ t2 t3 t4 t5 t6 t7 t8 _ _ _ _} h0' ht1 hA hB hC' hD ↦ by
        linarith [le_abs_self ((t2 + t8) + (t6 + t7)), le_abs_self t3, le_abs_self t4,
          le_abs_self t5]
    dsimp only at h2678'
    have hraw := hcomb (hcoer_χ.trans_eq h8) hI h2678' hIII' (hIV'.trans hIV_N2) (hV'.trans hV_log)
    exact hraw.trans_eq (by ring)
  have hχ_bd : energyNorm ε₁ (χ : H1Unit) ≤
      C1 * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
        C2 * (N : ℝ) ^ (-2 : ℤ) := by
    by_cases hz : energyNorm ε₁ (χ : H1Unit) = 0
    · rw [hz]; positivity
    · have hpos : 0 < energyNorm ε₁ (χ : H1Unit) :=
        lt_of_le_of_ne (energyNorm_nonneg _ _) (Ne.symm hz)
      have hdiv : α * energyNorm ε₁ (χ : H1Unit) ≤
          (CIII + CIV + CV) * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
            (C2678 + CIV) * (N : ℝ) ^ (-2 : ℤ) :=
        le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hquad) hpos
      rw [show C1 * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
          C2 * (N : ℝ) ^ (-2 : ℤ) =
          ((CIII + CIV + CV) * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
            (C2678 + CIV) * (N : ℝ) ^ (-2 : ℤ)) / α by simp only [C1, C2]; field_simp [hα.ne']]
      exact (le_div_iff₀ hα).mpr (by rw [mul_comm]; exact hdiv)
  refine ⟨S, E₀, E₁, h0, h1, hdec, ?_, ?_⟩
  · have hC1_le : C1 ≤ max (max C1 C2) C3 := (le_max_left _ _).trans (le_max_left _ _)
    have hC2_le : C2 ≤ max (max C1 C2) C3 := (le_max_right _ _).trans (le_max_left _ _)
    exact hχ_bd.trans (add_le_add (by gcongr) (by gcongr))
  · have hC3_le : C3 ≤ max (max C1 C2) C3 := le_max_right _ _
    exact hPE_bd.trans (by gcongr)

/-- **Theorem 2 (Energy-Norm Supercloseness)**: Under `b, c, f ∈ C³([0, 1])`,
`b ≥ λ > 0`, `c ≥ β > 0`, `c - (1/2) ε₂ b' ≥ γ > 0`, `p, κ ∈ (0, 1)`, `τ ≥ 5/2`,
`3 ‖b'‖_∞ ε₂ ≤ κ (1 - p)`, `μ₀⁻¹ ≤ N⁻¹`, `σ₀, σ₁ ≤ 1/4`, `N ≥ 16` with `4 ∣ N`, the Lagrange
interpolant `u^I` of the exact weak solution `u ∈ H¹₀(0, 1)` and the Galerkin FEM solution
`u^N ∈ V^N` on the Bakhvalov-type mesh satisfy
`‖u^I - u^N‖_E ≤ C √ε₂ N⁻² √(ln N) + C N⁻²` with `C > 0` independent of `ε₁, ε₂, N`. -/
theorem supercloseness_energyNorm_le {b c f : ℝ → ℝ}
    (hb : ContDiffOn ℝ 3 b (Icc (0 : ℝ) 1)) (hc : ContDiffOn ℝ 3 c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ 3 f (Icc (0 : ℝ) 1))
    {lam β γ p κ τ : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hγ : 0 < γ)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hτ : 5 / 2 ≤ τ) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {N : ℕ} {u uN : H10Unit}
      (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂),
      (3 : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) →
      (∀ x ∈ Icc (0 : ℝ) 1, γ ≤ c x - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x) →
      ∀ (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
        (hinv₀ : (mu0 ε₁ ε₂ b c)⁻¹ ≤ (N : ℝ)⁻¹)
        (hσ₀ : sigma τ p (mu0 ε₁ ε₂ b c) ≤ 1 / 4)
        (hσ₁ : sigma τ p (mu1 ε₁ ε₂ b c) ≤ 1 / 4),
      let hx := bakhvalovFin_strictMono_pde hb.continuousOn hc.continuousOn hlam hβ hb_ge hc_ge
        hp.1 (by linarith) hε₁ hε₂ hN hdiv4 hinv₀ hσ₀ hσ₁
      let hx0 := bakhvalovFin_zero τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) N
      let hx1 := bakhvalovFin_last τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) hN
      IsWeakSolution ε₁ ε₂ b c f u →
      IsFESolution ε₁ ε₂ b c f (feSpace hx hx0 hx1) uN →
      energyNorm ε₁
          (lagrangeInterpH1 hx hx0 hx1
            (fun t ↦ contRep (u : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)) - (uN : H1Unit)) ≤
        C * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
          C * (N : ℝ) ^ (-2 : ℤ) := by
  obtain ⟨C₀, hC₀, hchi⟩ := chi_energyNorm_le hb hc hf hlam hβ hγ hb_ge hc_ge hp hκ hτ
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro ε₁ ε₂ N u uN hε₁ hε₂ hb'_small hcoer hN hdiv4 hinv₀ hσ₀ hσ₁
  dsimp only
  intro hu huN
  obtain ⟨S, E₀, E₁, h0, h1, hdec, hχ_bd, hPE_bd⟩ :=
    hchi hε₁ hε₂ hb'_small hcoer hN hdiv4 hinv₀ hσ₀ hσ₁ hu huN
  set hx := bakhvalovFin_strictMono_pde hb.continuousOn hc.continuousOn hlam hβ hb_ge hc_ge
    hp.1 (by linarith) hε₁ hε₂ hN hdiv4 hinv₀ hσ₀ hσ₁
  set hx0 := bakhvalovFin_zero τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) N
  set hx1 := bakhvalovFin_last τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) hN
  have hdiff : lagrangeInterpH1 hx hx0 hx1
        (fun t ↦ contRep (u : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)) - (uN : H1Unit) =
      ((piUH10 (by omega) hx hx0 hx1 S E₀ E₁ h0 h1 : H1Unit) - (uN : H1Unit)) +
        (projE1H10 (by omega) hx hx0 hx1 E₁ : H1Unit) := by
    apply contRep_injective'; intro t
    simp only [contRep_add_apply', contRep_sub_apply', contRep_lagrangeInterpH1, contRep_piUH10,
      contRep_projE1H10, piU_eq_lagrangeInterp_sub_projE1 (N := N) (by omega) _ hdec]
    ring
  rw [hdiff]
  have htri := (energyNorm_add_le hε₁.le _ _).trans (add_le_add hχ_bd hPE_bd)
  have h1 : C₀ * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) ≤
      2 * C₀ * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) := by
    have : 0 ≤ C₀ * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) := by
      positivity
    linarith
  linarith

/-- **Theorem 3 (Optimal Uniform Convergence in the Energy Norm)**: Under
`b, c, f ∈ C³([0, 1])`, `b ≥ λ > 0`, `c ≥ β > 0`, `c - (1/2) ε₂ b' ≥ γ > 0`, `p, κ ∈ (0, 1)`,
`τ ≥ 5/2`, `3 ‖b'‖_∞ ε₂ ≤ κ (1 - p)`, `μ₀⁻¹ ≤ N⁻¹`, `σ₀, σ₁ ≤ 1/4`, `N ≥ 16` with `4 ∣ N`,
the Galerkin FEM solution `u^N ∈ V^N` on the Bakhvalov-type mesh satisfies
`‖u - u^N‖_E ≤ C (ε₂ + √ε₁)^{1/2} N⁻¹ + C N⁻²` with `C > 0` independent of `ε₁, ε₂, N`. -/
theorem uniform_convergence_energyNorm_le {b c f : ℝ → ℝ}
    (hb : ContDiffOn ℝ 3 b (Icc (0 : ℝ) 1)) (hc : ContDiffOn ℝ 3 c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ 3 f (Icc (0 : ℝ) 1))
    {lam β γ p κ τ : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hγ : 0 < γ)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hτ : 5 / 2 ≤ τ) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {N : ℕ} {u uN : H10Unit}
      (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂),
      (3 : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) →
      (∀ x ∈ Icc (0 : ℝ) 1, γ ≤ c x - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x) →
      ∀ (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
        (hinv₀ : (mu0 ε₁ ε₂ b c)⁻¹ ≤ (N : ℝ)⁻¹)
        (hσ₀ : sigma τ p (mu0 ε₁ ε₂ b c) ≤ 1 / 4)
        (hσ₁ : sigma τ p (mu1 ε₁ ε₂ b c) ≤ 1 / 4),
      IsWeakSolution ε₁ ε₂ b c f u →
      IsFESolution ε₁ ε₂ b c f
        (feSpace
          (bakhvalovFin_strictMono_pde hb.continuousOn hc.continuousOn hlam hβ hb_ge hc_ge
            hp.1 (by linarith) hε₁ hε₂ hN hdiv4 hinv₀ hσ₀ hσ₁)
          (bakhvalovFin_zero τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) N)
          (bakhvalovFin_last τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) hN)) uN →
      energyNorm ε₁ ((u : H1Unit) - (uN : H1Unit)) ≤
        C * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ + C * (N : ℝ) ^ (-2 : ℤ) := by
  obtain ⟨C₁, hC₁, hThm1⟩ := interp_energyNorm_le (hb.of_le (by norm_num))
    (hc.of_le (by norm_num)) (hf.of_le (by norm_num)) hlam hβ hb_ge hc_ge hp hκ hτ
  obtain ⟨C₂, hC₂, hThm2⟩ := supercloseness_energyNorm_le hb hc hf hlam hβ hγ hb_ge hc_ge hp hκ hτ
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro ε₁ ε₂ N u uN hε₁ hε₂ hb'_small hcoer hN hdiv4 hinv₀ hσ₀ hσ₁ hu huN
  have hsup_nn : 0 ≤ supNormOn (deriv b) := by
    rw [supNormOn_def]
    exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)
  have hb'_2 : (2 : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) := by
    nlinarith [mul_nonneg hsup_nn hε₂.le]
  have h1 := hThm1 hε₁ hε₂ hb'_2 hN hdiv4 hinv₀ hσ₀ hσ₁ hu
  dsimp only at h1
  have h2 := hThm2 hε₁ hε₂ hb'_small hcoer hN hdiv4 hinv₀ hσ₀ hσ₁ hu huN
  set hx := bakhvalovFin_strictMono_pde hb.continuousOn hc.continuousOn hlam hβ hb_ge hc_ge
    hp.1 (by linarith) hε₁ hε₂ hN hdiv4 hinv₀ hσ₀ hσ₁
  set hx0 := bakhvalovFin_zero τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) N
  set hx1 := bakhvalovFin_last τ p (mu0 ε₁ ε₂ b c) (mu1 ε₁ ε₂ b c) hN
  have hsq_le : Real.sqrt ε₂ ≤ Real.sqrt (ε₂ + Real.sqrt ε₁) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.sqrt_nonneg ε₁))
  have hlog_le := inv_N_sq_mul_sqrt_log_le_inv_N hN
  have h2_term : C₂ * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) ≤
      C₂ * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ := by
    calc C₂ * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ))
        = C₂ * (Real.sqrt ε₂ * ((N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)))) := by ring
      _ ≤ C₂ * (Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsq_le hlog_le (by positivity)
            (Real.sqrt_nonneg _)) hC₂.le
      _ = C₂ * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ := by ring
  have htri := energyNorm_sub_le_add hε₁.le (u : H1Unit)
    (lagrangeInterpH1 hx hx0 hx1 (fun t ↦ contRep (u : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)))
    (uN : H1Unit)
  linarith

/-! ### 5. Joint Intended-Domain Instantiation of Theorems 1–3 on the Section 5 Benchmark -/

/-- Direct instantiation of Theorems 1, 2, and 3 on the Section 5 exact-solution benchmark
`-10⁻⁸ u'' + 10⁻⁴ u' + u = cos(π x)` (`p = κ = 1/2`, `τ = 5/2`, `N = 16`), verifying that all
three headline theorems are simultaneously inhabited on a concrete non-zero solution. -/
theorem benchmark_headline_theorems_inhabited :
    let b : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun x ↦ Real.cos (Real.pi * x)
    let ε₁ : ℝ := 1e-8
    let ε₂ : ℝ := 1e-4
    let p : ℝ := 1 / 2
    let τ : ℝ := 5 / 2
    let N : ℕ := 16
    let μ₀ := mu0 ε₁ ε₂ b c
    let μ₁ := mu1 ε₁ ε₂ b c
    ∃ (C : ℝ) (u uN : H10Unit) (hx : StrictMono (bakhvalovFin τ p μ₀ μ₁ N))
      (hx0 : bakhvalovFin τ p μ₀ μ₁ N 0 = 0)
      (hx1 : bakhvalovFin τ p μ₀ μ₁ N (Fin.last N) = 1),
      0 < C ∧ u ≠ 0 ∧ IsWeakSolution ε₁ ε₂ b c f u ∧
      IsFESolution ε₁ ε₂ b c f (feSpace hx hx0 hx1) uN ∧
      energyNorm ε₁ ((u : H1Unit) - lagrangeInterpH1 hx hx0 hx1
        (fun t ↦ contRep (u : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t))) ≤
        C * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ + C * (N : ℝ) ^ (-2 : ℤ) ∧
      energyNorm ε₁ (lagrangeInterpH1 hx hx0 hx1
        (fun t ↦ contRep (u : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)) - (uN : H1Unit)) ≤
        C * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
          C * (N : ℝ) ^ (-2 : ℤ) ∧
      energyNorm ε₁ ((u : H1Unit) - (uN : H1Unit)) ≤
        C * Real.sqrt (ε₂ + Real.sqrt ε₁) * (N : ℝ)⁻¹ + C * (N : ℝ) ^ (-2 : ℤ) := by
  intro b c f ε₁ ε₂ p τ N μ₀ μ₁
  obtain ⟨hε₁, hε₂, hb3, hc3, hf3, hb_ge, hc_ge, hcoer, hb'_small, hp, hκ, hτ, hN, hdiv4,
    _, _, _, hinv₀, hσ₀, hσ₁, u_cl, u, uN, hx, hx0, hx1, _, hcl, hu_rep, hu_weak, huN⟩ :=
    benchmark_joint_hypotheses_inhabited
  obtain ⟨C₁, hC₁, hT1⟩ := interp_energyNorm_le (hb3.of_le (by norm_num))
    (hc3.of_le (by norm_num)) (hf3.of_le (by norm_num)) zero_lt_one zero_lt_one hb_ge hc_ge
    hp hκ hτ
  obtain ⟨C₂, hC₂, hT2⟩ := supercloseness_energyNorm_le hb3 hc3 hf3 zero_lt_one zero_lt_one
    zero_lt_one hb_ge hc_ge hp hκ hτ
  obtain ⟨C₃, hC₃, hT3⟩ := uniform_convergence_energyNorm_le hb3 hc3 hf3 zero_lt_one zero_lt_one
    zero_lt_one hb_ge hc_ge hp hκ hτ
  have hsup_nn : 0 ≤ supNormOn (deriv b) := by
    rw [supNormOn_def]
    exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)
  have hb'_2 : (2 : ℝ) * supNormOn (deriv b) * ε₂ ≤ (1 / 2 : ℝ) * (1 - p) := by
    nlinarith [mul_nonneg hsup_nn hε₂.le]
  have h1 := hT1 hε₁ hε₂ hb'_2 hN hdiv4 hinv₀ hσ₀ hσ₁ hu_weak
  dsimp only at h1
  have h2 := hT2 hε₁ hε₂ hb'_small hcoer hN hdiv4 hinv₀ hσ₀ hσ₁ hu_weak huN
  have h3 := hT3 hε₁ hε₂ hb'_small hcoer hN hdiv4 hinv₀ hσ₀ hσ₁ hu_weak huN
  have hu_ne0 : u ≠ 0 := by
    intro hzero
    have hzero_on : ∀ t ∈ Icc (0 : ℝ) 1, u_cl t = 0 := fun t ht ↦ by
      have h0 := hu_rep ⟨t, ht⟩
      rw [hzero, ZeroMemClass.coe_zero, contRep_eq_contRepL', map_zero] at h0
      exact h0.symm
    have hev : u_cl =ᶠ[nhds (1 / 4 : ℝ)] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) hzero_on
    have hev1 : deriv u_cl =ᶠ[nhds (1 / 4 : ℝ)] fun _ ↦ (0 : ℝ) :=
      hev.deriv.trans (Filter.EventuallyEq.of_eq (funext fun _ ↦ deriv_const _ _))
    have hode := ((isClassicalSolution_iff ..).mp hcl).2.2.2 (1 / 4) (by norm_num)
    rw [hev1.deriv_eq, deriv_const, hev.deriv_eq, deriv_const,
      hzero_on (1 / 4) (by norm_num)] at hode
    have hpos : 0 < Real.cos (Real.pi * (1 / 4 : ℝ)) := by
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]; positivity
    linarith
  set C : ℝ := max (max C₁ C₂) C₃
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : C₃ ≤ C := le_max_right _ _
  refine ⟨C, u, uN, hx, hx0, hx1, lt_of_lt_of_le hC₁ hC1, hu_ne0, hu_weak, huN, ?_, ?_, ?_⟩
  · exact h1.trans (add_le_add (by gcongr) (by gcongr))
  · exact h2.trans (add_le_add (by gcongr) (by gcongr))
  · exact h3.trans (add_le_add (by gcongr) (by gcongr))

end Papers.arxiv_2011_05631
