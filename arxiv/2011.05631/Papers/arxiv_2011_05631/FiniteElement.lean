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

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Papers.arxiv_2011_05631.Defs
public import Papers.arxiv_2011_05631.ElementCalculus
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Linear Finite Element Space, Coercivity, Lax–Milgram Well-Posedness, and Term `I = 0`

Sobolev `H¹(0, 1)` and `H¹₀(0, 1)` lifting of `C¹([0, 1])` functions, piecewise linear hat basis
functions `θ_i`, Lagrange interpolants `v^I`, and the modified interpolants `P E₁`, `π E₁`, `Π u`;
the finite element subspace `V^N ≤ H¹₀(0, 1)` and exact basis norms; coercivity of the bilinear
form in the energy norm (Section 2.2), Lax–Milgram well-posedness for both the weak problem
(Eq. (10)) and the Galerkin FEM (Eq. (11)), Galerkin orthogonality, and exact orthogonality of the
diffusion interpolation error `I = 0` (Eq. (23)).

## Main declarations

- `contDiffOn_toH1`, `contDiffOn_toH10`: lift `C¹([0, 1])` functions to `H1Unit` and `H10Unit`.
- `hatFunH1`, `hatFunH10`, `lagrangeInterpH1`, `lagrangeInterpH10`, `projE1H10`, `piE1H1`,
  `piUH10`: Sobolev lifts of hat basis functions, Lagrange interpolant, and modified interpolants.
- `feSpace`, `instFiniteDimensional_feSpace`, `instCompleteSpace_feSpace`,
  `mem_feSpace_eq_lagrangeInterp`: linear finite element subspace `V^N` on an arbitrary strict mesh.
- `l2NormSq_eq_integral_value_sq`, `l2NormSq_eq_sum_mesh`, `h1SemiNormSq_eq_integral_gradient_sq`,
  `h1SemiNormSq_eq_sum_mesh`, `l2NormSq_hatFunH10`, `h1SemiNormSq_hatFunH10`: mesh norm splitting
  and exact interior hat-function norms.
- `bilinearForm_coercive_energy`, `bilinearFormCLM`, `rhsFunctionalCLM`,
  `isCoercive_bilinearFormCLM`, `existsUnique_weakSolution`, `existsUnique_feSolution`,
  `galerkin_orthogonality`: energy-norm coercivity, weak and FE well-posedness (Eqs. (10)–(11)),
  and Galerkin orthogonality.
- `termI_eq_zero`: exact vanishing of the diffusion interpolation term `I = 0` (Eq. (23)).

## Source correspondence

Corresponds to Sections 2.2, 3, and 4 of Jin Zhang and Yanhui Lv, *Supercloseness of finite
element method on a Bakhvalov-type mesh for a singularly perturbed problem with two parameters*,
`arXiv:2011.05631` (Eqs. (10)–(11), Section 2.2 coercivity, Eq. (23)).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Private `contRep`, `L²(0, 1)`, and interval-integral helpers -/

private def contRepL : H1Unit →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one

private lemma contRep_eq_contRepL (u : H1Unit) : contRep u = contRepL u := contRep_def u

private lemma contRep_zero_apply (t : Icc (0 : ℝ) 1) : contRep 0 t = 0 := by
  rw [contRep_eq_contRepL, map_zero]; rfl

private lemma contRep_add_apply (u v : H1Unit) (t : Icc (0 : ℝ) 1) :
    contRep (u + v) t = contRep u t + contRep v t := by
  rw [contRep_eq_contRepL, contRep_eq_contRepL, contRep_eq_contRepL, map_add]; rfl

private lemma contRep_sub_apply (u v : H1Unit) (t : Icc (0 : ℝ) 1) :
    contRep (u - v) t = contRep u t - contRep v t := by
  rw [contRep_eq_contRepL, contRep_eq_contRepL, contRep_eq_contRepL, map_sub]; rfl

private lemma contRep_smul_apply (r : ℝ) (u : H1Unit) (t : Icc (0 : ℝ) 1) :
    contRep (r • u) t = r * contRep u t := by
  rw [contRep_eq_contRepL, contRep_eq_contRepL, map_smul]; rfl

private lemma contRep_sum_apply {ι : Type*} (s : Finset ι) (f : ι → H1Unit) (t : Icc (0 : ℝ) 1) :
    contRep (∑ i ∈ s, f i) t = ∑ i ∈ s, contRep (f i) t := by
  rw [contRep_eq_contRepL, map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [contRep_eq_contRepL]

private lemma contRep_injective {u v : H1Unit} (h : ∀ t, contRep u t = contRep v t) : u = v := by
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  ext t
  have ht := h t
  rwa [contRep_def, contRep_def] at ht

private lemma existsUnique_contRep_eq {g : ℝ → ℝ} (hac : AbsolutelyContinuousOnInterval g 0 1)
    (hdg : MemLp (deriv g) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃! u : H1Unit, ∀ t : Icc (0 : ℝ) 1, contRep u t = g t.1 := by
  simp only [contRep_def]
  exact TauCeti.W1p.existsUnique_intervalRepresentativeL_eq zero_lt_one hac hdg

private lemma value_ae_eq_contRep (u : H1Unit) :
    TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ contRep u (projIcc (0 : ℝ) 1 zero_le_one t) := by
  simp only [contRep_def]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u

private lemma ae_hasDerivAt_contRep (u : H1Unit) :
    ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ contRep u (projIcc (0 : ℝ) 1 zero_le_one s))
        (TauCeti.W1p.gradient u t) t := by
  simp only [contRep_def]
  exact TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one u

private lemma integral_gradient_eq_contRep_sub (u : H1Unit) (a b : Icc (0 : ℝ) 1) :
    ∫ t in a.1..b.1, TauCeti.W1p.gradient u t = contRep u b - contRep u a := by
  simp only [contRep_def]
  exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u a b

private lemma mem_h10_iff_contRep (u : H1Unit) :
    u ∈ TauCeti.w1p0Submodule (volume : Measure ℝ) unitOpen 2 ↔
      contRep u ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
      contRep u ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
  let u' : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := u
  change u' ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ↔ _
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one,
    TauCeti.W1p.intervalTraceL_apply, Prod.mk_eq_zero]
  simp only [contRep_def, u']

private lemma ae_uIoc_of_ae_Ioo {a b : ℝ} (hab : a ≤ b) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), p t) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b → p t := by
  rw [uIoc_of_le hab, ← ae_restrict_iff' measurableSet_Ioc]
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private lemma intervalIntegrable_of_integrableOn_Ioo {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) : IntervalIntegrable g volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hg

private lemma memLp_two_of_continuousOn_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma memLp_two_mul_continuousOn {a f : ℝ → ℝ}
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

private lemma intervalIntegrable_mul_of_memLp_two {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ f t * g t) volume 0 1 :=
  intervalIntegrable_of_integrableOn_Ioo zero_le_one (hf.integrable_mul hg)

private lemma intervalIntegrable_mul_mul_of_continuousOn {a f g : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ a t * f t * g t) volume 0 1 :=
  intervalIntegrable_mul_of_memLp_two (memLp_two_mul_continuousOn ha hf) hg

private lemma intervalIntegrable_mul_sq_of_continuousOn {a f : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ a t * (f t) ^ 2) volume 0 1 := by
  rw [show (fun t ↦ a t * (f t) ^ 2) = fun t ↦ a t * f t * f t by ext t; ring]
  exact intervalIntegrable_mul_mul_of_continuousOn ha hf hf

private lemma integral_mul_add_left_ae {a w u v z : ℝ → ℝ} (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hv : MemLp v 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hz : MemLp z 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (h : w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ u t + v t) :
    ∫ t in (0 : ℝ)..1, a t * w t * z t =
      (∫ t in (0 : ℝ)..1, a t * u t * z t) + (∫ t in (0 : ℝ)..1, a t * v t * z t) := by
  rw [← intervalIntegral.integral_add (intervalIntegrable_mul_mul_of_continuousOn ha hu hz)
    (intervalIntegrable_mul_mul_of_continuousOn ha hv hz)]
  exact intervalIntegral.integral_congr_ae
    (ae_uIoc_of_ae_Ioo zero_le_one (h.mono fun t ht ↦ by rw [ht]; ring))

private lemma integral_mul_add_right_ae {a z w u v : ℝ → ℝ} (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hz : MemLp z 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hv : MemLp v 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (h : w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ u t + v t) :
    ∫ t in (0 : ℝ)..1, a t * z t * w t =
      (∫ t in (0 : ℝ)..1, a t * z t * u t) + (∫ t in (0 : ℝ)..1, a t * z t * v t) := by
  rw [← intervalIntegral.integral_add (intervalIntegrable_mul_mul_of_continuousOn ha hz hu)
    (intervalIntegrable_mul_mul_of_continuousOn ha hz hv)]
  exact intervalIntegral.integral_congr_ae
    (ae_uIoc_of_ae_Ioo zero_le_one (h.mono fun t ht ↦ by rw [ht]; ring))

private lemma integral_mul_smul_left_ae {a w u z : ℝ → ℝ} (r : ℝ)
    (h : w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ r * u t) :
    ∫ t in (0 : ℝ)..1, a t * w t * z t = r * ∫ t in (0 : ℝ)..1, a t * u t * z t := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_ae
    (ae_uIoc_of_ae_Ioo zero_le_one (h.mono fun t ht ↦ by rw [ht]; ring))

private lemma integral_mul_smul_right_ae {a z w u : ℝ → ℝ} (r : ℝ)
    (h : w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ r * u t) :
    ∫ t in (0 : ℝ)..1, a t * z t * w t = r * ∫ t in (0 : ℝ)..1, a t * z t * u t := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_ae
    (ae_uIoc_of_ae_Ioo zero_le_one (h.mono fun t ht ↦ by rw [ht]; ring))

private lemma abs_integral_mul_lp_le (f g : Lp ℝ 2 (volume.restrict (unitOpen : Set ℝ))) :
    |∫ t in (0 : ℝ)..1, f t * g t| ≤ ‖f‖ * ‖g‖ := by
  have heq : ∫ t in (0 : ℝ)..1, f t * g t = ⟪f, g⟫_ℝ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [RCLike.inner_apply, mul_comm])
  rw [heq]; exact abs_real_inner_le_norm f g

private lemma abs_integral_mul_mul_lp_le {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, |a t| ≤ M)
    (f g : Lp ℝ 2 (volume.restrict (unitOpen : Set ℝ))) :
    |∫ t in (0 : ℝ)..1, a t * f t * g t| ≤ M * ‖f‖ * ‖g‖ := by
  have hmem : MemLp (fun t ↦ a t * f t) 2 (volume.restrict (unitOpen : Set ℝ)) :=
    memLp_two_mul_continuousOn ha (Lp.memLp f)
  let af : Lp ℝ 2 (volume.restrict (unitOpen : Set ℝ)) := hmem.toLp (fun t ↦ a t * f t)
  have hcongr : ∫ t in (0 : ℝ)..1, a t * f t * g t = ∫ t in (0 : ℝ)..1, af t * g t := by
    refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo zero_le_one ?_)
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
  exact (abs_integral_mul_lp_le af g).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg g))

private lemma value_ae_of_contRep {u : H1Unit} {g : ℝ → ℝ}
    (h : ∀ t : Icc (0 : ℝ) 1, contRep u t = g t.1) :
    TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
  filter_upwards [value_ae_eq_contRep u, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
  exact h ⟨t, Ioo_subset_Icc_self hmem⟩

/-! ### Lifting `C¹([0, 1])` functions to `H¹(0, 1)` and `H¹₀(0, 1)` -/

private lemma existsUnique_contDiffOn_toH1 {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) :
    ∃! u : H1Unit, ∀ t : Icc (0 : ℝ) 1, contRep u t = g t.1 := by
  have hac : AbsolutelyContinuousOnInterval g 0 1 := by
    have h := hg; rw [← uIcc_of_le zero_le_one] at h; exact h.absolutelyContinuousOnInterval
  have hdg_mem : MemLp (deriv g) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (memLp_two_of_continuousOn_Icc
      (hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  exact existsUnique_contRep_eq hac hdg_mem

/-- Canonical lift of a `C¹([0, 1])` function to `H¹(0, 1)`. -/
def contDiffOn_toH1 {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) : H1Unit :=
  (existsUnique_contDiffOn_toH1 hg).choose

/-- The continuous representative of `contDiffOn_toH1 hg` agrees pointwise with `g` on `[0, 1]`. -/
@[simp]
theorem contRep_contDiffOn_toH1 {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (t : Icc (0 : ℝ) 1) : contRep (contDiffOn_toH1 hg) t = g t.1 :=
  (existsUnique_contDiffOn_toH1 hg).choose_spec.1 t

/-- The `L²` value of `contDiffOn_toH1 hg` equals `g` almost everywhere on `(0, 1)`. -/
theorem value_contDiffOn_toH1_ae {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) :
    TauCeti.W1p.value (contDiffOn_toH1 hg) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g :=
  value_ae_of_contRep (contRep_contDiffOn_toH1 hg)

/-- The weak gradient of `contDiffOn_toH1 hg` equals `deriv g` almost everywhere on `(0, 1)`. -/
theorem gradient_contDiffOn_toH1_ae {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) :
    TauCeti.W1p.gradient (contDiffOn_toH1 hg) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv g := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_hasDerivAt_contRep (contDiffOn_toH1 hg)] with t ht hmem
  have hd := ht (uIoc_of_le (zero_le_one (α := ℝ)) ▸ Ioo_subset_Ioc_self hmem)
  have heq : (fun s ↦ contRep (contDiffOn_toH1 hg) (projIcc (0 : ℝ) 1 zero_le_one s)) =ᶠ[nhds t]
      g := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
    exact contRep_contDiffOn_toH1 hg ⟨s, Ioo_subset_Icc_self hs⟩
  exact (hd.congr_of_eventuallyEq heq.symm).deriv.symm

/-- Canonical lift of a `C¹([0, 1])` function vanishing at `0` and `1` to `H¹₀(0, 1)`. -/
def contDiffOn_toH10 {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) : H10Unit :=
  ⟨contDiffOn_toH1 hg, (mem_h10_iff_contRep _).mpr
    ⟨(contRep_contDiffOn_toH1 hg _).trans hg0, (contRep_contDiffOn_toH1 hg _).trans hg1⟩⟩

/-- Coercing `contDiffOn_toH10` to `H¹(0, 1)` recovers `contDiffOn_toH1`. -/
@[simp]
theorem coe_contDiffOn_toH10 {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    (contDiffOn_toH10 hg hg0 hg1 : H1Unit) = contDiffOn_toH1 hg := by rfl

/-! ### `H¹`/`H¹₀` lifting of hat basis functions, Lagrange, and modified interpolants -/

private def hatSlope {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (t : ℝ) : ℝ :=
  ∑ k : Fin N, if t ∈ Ioo (x k.castSucc) (x k.succ) then
    if i = k.succ then (x k.succ - x k.castSucc)⁻¹
    else if i = k.castSucc then -(x k.succ - x k.castSucc)⁻¹ else 0
  else 0

private lemma hatSlope_eq_on_Ioo {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (k : Fin N) (i : Fin (N + 1)) {t : ℝ} (ht : t ∈ Ioo (x k.castSucc) (x k.succ)) :
    hatSlope x i t =
      if i = k.succ then (x k.succ - x k.castSucc)⁻¹
      else if i = k.castSucc then -(x k.succ - x k.castSucc)⁻¹ else 0 := by
  unfold hatSlope
  rw [Finset.sum_eq_single k]
  · exact ite_eq_left ht
  · intro k' _ hk'
    refine ite_eq_right fun ht' ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk') with hlt | hgt
    · have : x k'.succ ≤ x k.castSucc := hx.monotone (Fin.mk_le_mk.mpr hlt)
      linarith [ht.1, ht'.2]
    · have : x k.succ ≤ x k'.castSucc := hx.monotone (Fin.mk_le_mk.mpr hgt)
      linarith [ht.2, ht'.1]
  · intro h; exact absurd (Finset.mem_univ k) h

section Mesh

variable {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (hx0 : x 0 = 0)
  (hx1 : x (Fin.last N) = 1)
include hx hx0 hx1

private lemma existsUnique_hatFunH1 (i : Fin (N + 1)) :
    ∃! u : H1Unit, ∀ t : Icc (0 : ℝ) 1, contRep u t = hatFun x i t.1 := by
  have hmeas : Measurable (hatSlope x i) :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.ite measurableSet_Ioo measurable_const
  let M : ℝ := ∑ k : Fin N,
    |if i = k.succ then (x k.succ - x k.castSucc)⁻¹
     else if i = k.castSucc then -(x k.succ - x k.castSucc)⁻¹ else 0|
  have hsl_mem : MemLp (hatSlope x i) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound hmeas.aestronglyMeasurable M (Filter.Eventually.of_forall fun t ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    by_cases h : t ∈ Ioo (x k.castSucc) (x k.succ) <;> simp [h, Real.norm_eq_abs]
  have hhd : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max 0 1) \ Set.range x,
      HasDerivAt (hatFun x i) (hatSlope x i t) t := by
    intro t ⟨ht, hnot⟩
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    obtain ⟨k, hk⟩ := exists_mesh_interval_of_mem_Ioo hx0 hx1 ht hnot
    rw [hatSlope_eq_on_Ioo hx k i hk]
    exact hasDerivAt_hatFun_of_mem_Ioo hx k i hk
  have hac : AbsolutelyContinuousOnInterval (hatFun x i) 0 1 :=
    (continuous_hatFun hx i).continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (Set.finite_range x).countable hhd
      (intervalIntegrable_of_integrableOn_Ioo zero_le_one (hsl_mem.integrable one_le_two))
  have hderiv_mem : MemLp (deriv (hatFun x i)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine hsl_mem.ae_eq ?_
    have hnot : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ∉ Set.range x := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [compl_mem_ae_iff.mpr ((Set.finite_range x).countable.measure_zero volume)]
        with t ht _ using ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot] with t ht hnt
    exact (hhd t ⟨by rwa [min_eq_left zero_le_one, max_eq_right zero_le_one], hnt⟩).deriv.symm
  exact existsUnique_contRep_eq hac hderiv_mem

/-- Canonical lift of the piecewise linear hat basis function `θ_i` to `H¹(0, 1)`. -/
def hatFunH1 (i : Fin (N + 1)) : H1Unit := (existsUnique_hatFunH1 hx hx0 hx1 i).choose

/-- The continuous representative of `hatFunH1` equals `hatFun x i` pointwise on `[0, 1]`. -/
@[simp]
theorem contRep_hatFunH1 (i : Fin (N + 1)) (t : Icc (0 : ℝ) 1) :
    contRep (hatFunH1 hx hx0 hx1 i) t = hatFun x i t.1 :=
  (existsUnique_hatFunH1 hx hx0 hx1 i).choose_spec.1 t

/-- The `L²` value of `hatFunH1` agrees with `hatFun x i` almost everywhere on `(0, 1)`. -/
theorem value_hatFunH1_ae (i : Fin (N + 1)) :
    TauCeti.W1p.value (hatFunH1 hx hx0 hx1 i) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] hatFun x i :=
  value_ae_of_contRep (contRep_hatFunH1 hx hx0 hx1 i)

/-- Exact weak gradient of `hatFunH1` on each open mesh subinterval `(x_k, x_{k+1})`. -/
theorem gradient_hatFunH1_ae_on_Ioo (i : Fin (N + 1)) (k : Fin N) :
    TauCeti.W1p.gradient (hatFunH1 hx hx0 hx1 i) =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
      fun _ ↦ if i = k.succ then (x k.succ - x k.castSucc)⁻¹
        else if i = k.castSucc then -(x k.succ - x k.castSucc)⁻¹ else 0 := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_hasDerivAt_contRep (hatFunH1 hx hx0 hx1 i)] with t ht hmem
  have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt hmem.1,
     hmem.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩
  have hd := ht (uIoc_of_le (zero_le_one (α := ℝ)) ▸ Ioo_subset_Ioc_self ht01)
  have heq : (fun s ↦ contRep (hatFunH1 hx hx0 hx1 i) (projIcc (0 : ℝ) 1 zero_le_one s))
      =ᶠ[nhds t] hatFun x i := by
    filter_upwards [isOpen_Ioo.mem_nhds ht01] with s hs
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
    exact contRep_hatFunH1 hx hx0 hx1 i ⟨s, Ioo_subset_Icc_self hs⟩
  exact (hd.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_hatFun_of_mem_Ioo hx k i hmem)

/-- Canonical lift of an interior hat basis function `θ_i` (`0 < i < N`) to `H¹₀(0, 1)`. -/
def hatFunH10 (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) : H10Unit :=
  ⟨hatFunH1 hx hx0 hx1 i, (mem_h10_iff_contRep _).mpr
    ⟨by rw [contRep_hatFunH1]; dsimp only
        rw [← hx0, hatFun_ne_node hx (i := i) (j := 0) (fun h ↦ by simp [h] at hi0), hx0],
     by rw [contRep_hatFunH1]; dsimp only; rw [← hx1]
        exact hatFun_ne_node hx (i := i) (j := Fin.last N) (fun h ↦ by simp [h] at hiN)⟩⟩

/-- Coercing `hatFunH10` to `H¹(0, 1)` recovers `hatFunH1`. -/
@[simp]
theorem coe_hatFunH10 (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) :
    (hatFunH10 hx hx0 hx1 i hi0 hiN : H1Unit) = hatFunH1 hx hx0 hx1 i := by rfl

/-- The `H¹(0, 1)` Lagrange interpolant `v^I = ∑_{i=0}^N v(x_i) θ_i`. -/
def lagrangeInterpH1 (v : ℝ → ℝ) : H1Unit := ∑ i : Fin (N + 1), v (x i) • hatFunH1 hx hx0 hx1 i

theorem lagrangeInterpH1_def (v : ℝ → ℝ) :
    lagrangeInterpH1 hx hx0 hx1 v = ∑ i : Fin (N + 1), v (x i) • hatFunH1 hx hx0 hx1 i := by rfl

/-- The continuous representative of `lagrangeInterpH1` equals `lagrangeInterp x v` on `[0, 1]`. -/
@[simp]
theorem contRep_lagrangeInterpH1 (v : ℝ → ℝ) (t : Icc (0 : ℝ) 1) :
    contRep (lagrangeInterpH1 hx hx0 hx1 v) t = lagrangeInterp x v t.1 := by
  rw [lagrangeInterpH1_def, contRep_sum_apply, lagrangeInterp_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [contRep_smul_apply, contRep_hatFunH1]

/-- The `L²` value of `lagrangeInterpH1` agrees with `lagrangeInterp x v` a.e. on `(0, 1)`. -/
theorem value_lagrangeInterpH1_ae (v : ℝ → ℝ) :
    TauCeti.W1p.value (lagrangeInterpH1 hx hx0 hx1 v) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      lagrangeInterp x v :=
  value_ae_of_contRep (contRep_lagrangeInterpH1 hx hx0 hx1 v)

/-- Exact weak gradient of `lagrangeInterpH1` on each open mesh cell `(x_k, x_{k+1})`. -/
theorem gradient_lagrangeInterpH1_ae_on_Ioo (v : ℝ → ℝ) (k : Fin N) :
    TauCeti.W1p.gradient (lagrangeInterpH1 hx hx0 hx1 v)
        =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
      fun _ ↦ (v (x k.succ) - v (x k.castSucc)) / (x k.succ - x k.castSucc) := by
  have hsum : TauCeti.W1p.gradient (lagrangeInterpH1 hx hx0 hx1 v) =
      ∑ i : Fin (N + 1), v (x i) • TauCeti.W1p.gradient (hatFunH1 hx hx0 hx1 i) := by
    rw [lagrangeInterpH1_def, ← TauCeti.W1p.gradientL_apply, map_sum]
    simp only [map_smul, TauCeti.W1p.gradientL_apply]
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpen : Set ℝ) := fun t ht ↦
    ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
     ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩
  have hfa := ae_restrict_of_ae_restrict_of_subset hsub
    (Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin (N + 1)))
      (fun i ↦ v (x i) • TauCeti.W1p.gradient (hatFunH1 hx hx0 hx1 i)))
  have hsm := ae_all_iff.mpr fun i ↦ ae_restrict_of_ae_restrict_of_subset hsub
    (Lp.coeFn_smul (v (x i)) (TauCeti.W1p.gradient (hatFunH1 hx hx0 hx1 i)))
  have hgrad := ae_all_iff.mpr fun i ↦ gradient_hatFunH1_ae_on_Ioo hx hx0 hx1 i k
  filter_upwards [hfa, hsm, hgrad] with t hft hsmt hgt
  rw [hsum, hft]
  have hterm : ∑ i : Fin (N + 1), (v (x i) • TauCeti.W1p.gradient (hatFunH1 hx hx0 hx1 i)) t =
      ∑ i : Fin (N + 1), v (x i) *
        (if i = k.succ then (x k.succ - x k.castSucc)⁻¹
         else if i = k.castSucc then -(x k.succ - x k.castSucc)⁻¹ else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hsmt i, Pi.smul_apply, smul_eq_mul, hgt i]
  rw [hterm]
  have hne : k.succ ≠ k.castSucc := ne_of_gt Fin.castSucc_lt_succ
  have hm2 : k.succ ∈ (Finset.univ : Finset (Fin (N + 1))).erase k.castSucc :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc), ← Finset.add_sum_erase _ _ hm2]
  have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin (N + 1))).erase k.castSucc).erase k.succ,
      v (x i) * (if i = k.succ then (x k.succ - x k.castSucc)⁻¹
        else if i = k.castSucc then -(x k.succ - x k.castSucc)⁻¹ else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      rw [ite_eq_right hi.1, ite_eq_right hi.2.1, mul_zero]
  rw [hrest, add_zero, ite_eq_right hne.symm, ite_eq_left rfl, ite_eq_left rfl]
  ring

/-- The `H¹₀(0, 1)` Lagrange interpolant of a function vanishing at `0` and `1`. -/
def lagrangeInterpH10 (v : ℝ → ℝ) (hv0 : v 0 = 0) (hv1 : v 1 = 0) : H10Unit :=
  ⟨lagrangeInterpH1 hx hx0 hx1 v, (mem_h10_iff_contRep _).mpr
    ⟨by rw [contRep_lagrangeInterpH1]; dsimp only; rw [← hx0, lagrangeInterp_node hx, hx0, hv0],
     by rw [contRep_lagrangeInterpH1]; dsimp only; rw [← hx1, lagrangeInterp_node hx, hx1, hv1]⟩⟩

/-- Coercing `lagrangeInterpH10` to `H¹(0, 1)` recovers `lagrangeInterpH1`. -/
@[simp]
theorem coe_lagrangeInterpH10 (v : ℝ → ℝ) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    (lagrangeInterpH10 hx hx0 hx1 v hv0 hv1 : H1Unit) = lagrangeInterpH1 hx hx0 hx1 v := by rfl

end Mesh

/-- The `H¹₀(0, 1)` lift of the transition-node projection `P E₁ = E₁(x_{3N/4+1}) θ_{3N/4+1}`. -/
def projE1H10 {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (E₁ : ℝ → ℝ) : H10Unit :=
  E₁ (x ⟨3 * N / 4 + 1, by omega⟩) •
    hatFunH10 hx hx0 hx1 ⟨3 * N / 4 + 1, by omega⟩ (Nat.succ_pos _) hN

/-- Continuous representative of `projE1H10` equals `projE1` on `[0, 1]`. -/
@[simp]
theorem contRep_projE1H10 {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (E₁ : ℝ → ℝ)
    (t : Icc (0 : ℝ) 1) :
    contRep (projE1H10 hN hx hx0 hx1 E₁ : H1Unit) t = projE1 (le_of_lt hN) x E₁ t.1 := by
  rw [projE1H10, Submodule.coe_smul_of_tower, coe_hatFunH10, contRep_smul_apply, contRep_hatFunH1,
    projE1_def]

/-- The `H¹(0, 1)` lift of the modified right-layer interpolant `π E₁ = E₁^I - P E₁`. -/
def piE1H1 {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (E₁ : ℝ → ℝ) : H1Unit :=
  lagrangeInterpH1 hx hx0 hx1 E₁ - (projE1H10 hN hx hx0 hx1 E₁ : H1Unit)

/-- `π E₁ = E₁^I - P E₁` in `H¹(0, 1)`. -/
theorem piE1H1_eq_sub {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (E₁ : ℝ → ℝ) :
    piE1H1 hN hx hx0 hx1 E₁ =
      lagrangeInterpH1 hx hx0 hx1 E₁ - (projE1H10 hN hx hx0 hx1 E₁ : H1Unit) := by rfl

/-- Continuous representative of `piE1H1` equals `piE1` on `[0, 1]`. -/
@[simp]
theorem contRep_piE1H1 {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (E₁ : ℝ → ℝ)
    (t : Icc (0 : ℝ) 1) :
    contRep (piE1H1 hN hx hx0 hx1 E₁) t = piE1 (le_of_lt hN) x E₁ t.1 := by
  rw [piE1H1_eq_sub, contRep_sub_apply, contRep_lagrangeInterpH1, contRep_projE1H10, piE1_def]

/-- The `H¹₀(0, 1)` lift of the modified interpolant `Π u = S^I + E₀^I + π E₁`. -/
def piUH10 {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1)
    (S E₀ E₁ : ℝ → ℝ) (h0 : S 0 + E₀ 0 + E₁ 0 = 0) (h1 : S 1 + E₀ 1 + E₁ 1 = 0) : H10Unit :=
  lagrangeInterpH10 hx hx0 hx1 (fun t ↦ S t + E₀ t + E₁ t) h0 h1 - projE1H10 hN hx hx0 hx1 E₁

/-- Continuous representative of `piUH10` equals `piU` on `[0, 1]`. -/
@[simp]
theorem contRep_piUH10 {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1)
    (S E₀ E₁ : ℝ → ℝ) (h0 : S 0 + E₀ 0 + E₁ 0 = 0) (h1 : S 1 + E₀ 1 + E₁ 1 = 0)
    (t : Icc (0 : ℝ) 1) :
    contRep (piUH10 hN hx hx0 hx1 S E₀ E₁ h0 h1 : H1Unit) t = piU (le_of_lt hN) x S E₀ E₁ t.1 := by
  rw [piUH10, Submodule.coe_sub, coe_lagrangeInterpH10, contRep_sub_apply,
    contRep_lagrangeInterpH1, contRep_projE1H10,
    piU_eq_lagrangeInterp_sub_projE1 (le_of_lt hN) x (fun _ ↦ rfl)]

/-- Identity `Π u = u^I - P E₁` in `H¹₀(0, 1)` for `u = S + E₀ + E₁`. -/
theorem piUH10_eq_sub {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1)
    {u S E₀ E₁ : ℝ → ℝ} (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hdecomp : ∀ t, u t = S t + E₀ t + E₁ t)
    {h0 : S 0 + E₀ 0 + E₁ 0 = 0} {h1 : S 1 + E₀ 1 + E₁ 1 = 0} :
    piUH10 hN hx hx0 hx1 S E₀ E₁ h0 h1 =
      lagrangeInterpH10 hx hx0 hx1 u hu0 hu1 - projE1H10 hN hx hx0 hx1 E₁ := by
  refine Subtype.ext (contRep_injective fun t ↦ ?_)
  rw [contRep_piUH10, Submodule.coe_sub, coe_lagrangeInterpH10, contRep_sub_apply,
    contRep_lagrangeInterpH1, contRep_projE1H10]
  exact piU_eq_lagrangeInterp_sub_projE1 (le_of_lt hN) x hdecomp t.1

/-! ### Finite element space `V^N`, norm splitting, and exact hat-function norms -/

section FESpace

variable {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (hx0 : x 0 = 0)
  (hx1 : x (Fin.last N) = 1)
include hx hx0 hx1

/-- The linear finite element space `V^N ≤ H¹₀(0, 1)` spanned by the interior hat functions
`{θ_1, ..., θ_{N-1}}`. -/
def feSpace : Submodule ℝ H10Unit :=
  Submodule.span ℝ (Set.range fun j : Fin (N - 1) ↦
    hatFunH10 hx hx0 hx1 ⟨j.1 + 1, by have := j.isLt; omega⟩ (Nat.succ_pos j.1)
      (by dsimp only; have := j.isLt; omega))

instance instFiniteDimensional_feSpace : FiniteDimensional ℝ (feSpace hx hx0 hx1) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

instance instCompleteSpace_feSpace : CompleteSpace (feSpace hx hx0 hx1) :=
  (feSpace hx hx0 hx1).isComplete_of_finiteDimensional.completeSpace_coe

/-- Every interior hat basis function `θ_i` (`0 < i < N`) belongs to `V^N`. -/
theorem hatFunH10_mem_feSpace (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) :
    hatFunH10 hx hx0 hx1 i hi0 hiN ∈ feSpace hx hx0 hx1 := by
  refine Submodule.subset_span ⟨⟨i.1 - 1, by omega⟩, Subtype.ext ?_⟩
  simp only [coe_hatFunH10]
  congr 1; exact Fin.ext (Nat.sub_add_cancel hi0)

/-- The `H¹₀` Lagrange interpolant of any function vanishing at `0` and `1` lies in `V^N`. -/
theorem lagrangeInterpH10_mem_feSpace (v : ℝ → ℝ) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    lagrangeInterpH10 hx hx0 hx1 v hv0 hv1 ∈ feSpace hx hx0 hx1 := by
  have heq : lagrangeInterpH10 hx hx0 hx1 v hv0 hv1 =
      ∑ i : Fin (N + 1), if h : 0 < i.1 ∧ i.1 < N then
        v (x i) • hatFunH10 hx hx0 hx1 i h.1 h.2 else 0 := by
    apply Subtype.ext
    rw [coe_lagrangeInterpH10, lagrangeInterpH1_def, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : 0 < i.1 ∧ i.1 < N
    · simp [h]
    · rw [dite_eq_right h, ZeroMemClass.coe_zero]
      have hbd : i = 0 ∨ i = Fin.last N := by
        rcases eq_or_ne i.1 0 with h0 | h0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by have := i.isLt; simp; omega))
      rcases hbd with rfl | rfl
      · rw [hx0, hv0, zero_smul]
      · rw [hx1, hv1, zero_smul]
  rw [heq]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases h : 0 < i.1 ∧ i.1 < N
  · rw [dite_eq_left h]
    exact Submodule.smul_mem _ _ (hatFunH10_mem_feSpace hx hx0 hx1 i h.1 h.2)
  · rw [dite_eq_right h]; exact Submodule.zero_mem _

/-- Every element `w ∈ V^N` equals its own Lagrange interpolant in `H¹(0, 1)`. -/
theorem mem_feSpace_eq_lagrangeInterp {w : H10Unit} (hw : w ∈ feSpace hx hx0 hx1) :
    (w : H1Unit) =
      lagrangeInterpH1 hx hx0 hx1
        (fun t ↦ contRep (w : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)) := by
  rw [feSpace] at hw
  refine Submodule.span_induction (p := fun (w : H10Unit) _ ↦ (w : H1Unit) =
    lagrangeInterpH1 hx hx0 hx1
      (fun t ↦ contRep (w : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)))
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨j, rfl⟩
    rw [coe_hatFunH10, lagrangeInterpH1_def]
    symm
    rw [Finset.sum_eq_single (⟨j.1 + 1, by have := j.isLt; omega⟩ : Fin (N + 1))]
    · rw [projIcc_of_mem zero_le_one (mesh_node_mem_Icc hx hx0 hx1 _), contRep_hatFunH1,
        hatFun_self hx, one_smul]
    · intro k _ hk
      rw [projIcc_of_mem zero_le_one (mesh_node_mem_Icc hx hx0 hx1 k), contRep_hatFunH1,
        hatFun_ne_node hx hk.symm, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [lagrangeInterpH1_def, contRep_zero_apply]
  · intro u v _ _ hu hv
    rw [lagrangeInterpH1_def] at hu hv
    rw [Submodule.coe_add, lagrangeInterpH1_def]
    simp_rw [contRep_add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hu, ← hv]
  · intro c u _ hu
    rw [lagrangeInterpH1_def] at hu
    rw [Submodule.coe_smul_of_tower, lagrangeInterpH1_def]
    simp_rw [contRep_smul_apply, ← smul_smul, ← Finset.smul_sum]
    rw [← hu]

end FESpace

/-- The transition-node projection `P E₁` lies in `V^N`. -/
theorem projE1H10_mem_feSpace {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (E₁ : ℝ → ℝ) :
    projE1H10 hN hx hx0 hx1 E₁ ∈ feSpace hx hx0 hx1 :=
  Submodule.smul_mem _ _ (hatFunH10_mem_feSpace hx hx0 hx1 _ (Nat.succ_pos _) hN)

/-- The modified interpolant `Π u` lies in `V^N`. -/
theorem piUH10_mem_feSpace {N : ℕ} {x : Fin (N + 1) → ℝ} (hN : 3 * N / 4 + 1 < N)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1)
    (S E₀ E₁ : ℝ → ℝ) (h0 : S 0 + E₀ 0 + E₁ 0 = 0) (h1 : S 1 + E₀ 1 + E₁ 1 = 0) :
    piUH10 hN hx hx0 hx1 S E₀ E₁ h0 h1 ∈ feSpace hx hx0 hx1 :=
  Submodule.sub_mem _ (lagrangeInterpH10_mem_feSpace hx hx0 hx1 _ h0 h1)
    (projE1H10_mem_feSpace hN hx hx0 hx1 E₁)

/-- The squared `L²` norm `l2NormSq v` equals `∫₀¹ (value v)²`. -/
theorem l2NormSq_eq_integral_value_sq (v : H1Unit) :
    l2NormSq v = ∫ t in (0 : ℝ)..1, (TauCeti.W1p.value v t) ^ 2 := by
  rw [l2NormSq_def, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq v,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rfl

/-- The squared `L²` norm `l2NormSq v` equals `∫₀¹ (contRep v)²`. -/
theorem l2NormSq_eq_integral_contRep_sq (v : H1Unit) :
    l2NormSq v = ∫ t in (0 : ℝ)..1, (contRep v (projIcc (0 : ℝ) 1 zero_le_one t)) ^ 2 := by
  rw [l2NormSq_eq_integral_value_sq]
  exact intervalIntegral.integral_congr_ae
    (ae_uIoc_of_ae_Ioo zero_le_one ((value_ae_eq_contRep v).mono fun t ht ↦ by rw [ht]))

/-- Mesh splitting of the squared `L²` norm `l2NormSq v`. -/
theorem l2NormSq_eq_sum_mesh {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (v : H1Unit) :
    l2NormSq v = ∑ k : Fin N, ∫ t in x k.castSucc..x k.succ, (TauCeti.W1p.value v t) ^ 2 := by
  rw [l2NormSq_eq_integral_value_sq]
  exact integral_zero_one_eq_sum_mesh hx hx0 hx1
    (intervalIntegrable_of_integrableOn_Ioo zero_le_one
      ((memLp_two_iff_integrable_sq (Lp.memLp (TauCeti.W1p.value v)).aestronglyMeasurable).mp
        (Lp.memLp (TauCeti.W1p.value v))))

/-- The squared `H¹` seminorm `h1SemiNormSq v` equals `∫₀¹ (gradient v)²`. -/
theorem h1SemiNormSq_eq_integral_gradient_sq (v : H1Unit) :
    h1SemiNormSq v = ∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient v t) ^ 2 := by
  rw [h1SemiNormSq_def, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Mesh splitting of the squared `H¹` seminorm `h1SemiNormSq v`. -/
theorem h1SemiNormSq_eq_sum_mesh {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (v : H1Unit) :
    h1SemiNormSq v =
      ∑ k : Fin N, ∫ t in x k.castSucc..x k.succ, (TauCeti.W1p.gradient v t) ^ 2 := by
  rw [h1SemiNormSq_eq_integral_gradient_sq]
  exact integral_zero_one_eq_sum_mesh hx hx0 hx1
    (intervalIntegrable_of_integrableOn_Ioo zero_le_one
      ((memLp_two_iff_integrable_sq (Lp.memLp (TauCeti.W1p.gradient v)).aestronglyMeasurable).mp
        (Lp.memLp (TauCeti.W1p.gradient v))))

private lemma sum_fin_eq_two_cells {N : ℕ} (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N)
    (F : Fin N → ℝ) (hzero : ∀ k : Fin N, i ≠ k.castSucc → i ≠ k.succ → F k = 0) :
    ∑ k : Fin N, F k = F ⟨i.1 - 1, by omega⟩ + F ⟨i.1, hiN⟩ := by
  let kL : Fin N := ⟨i.1 - 1, by omega⟩
  let kR : Fin N := ⟨i.1, hiN⟩
  have hkLR : kR ≠ kL := fun h ↦ by have := congrArg Fin.val h; simp [kL, kR] at this; omega
  have hm2 : kR ∈ (Finset.univ : Finset (Fin N)).erase kL :=
    Finset.mem_erase.mpr ⟨hkLR, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kL), ← Finset.add_sum_erase _ _ hm2]
  have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin N)).erase kL).erase kR, F k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      refine hzero k (fun h ↦ hk.1 (Fin.ext (by simp [kR, h]))) (fun h ↦ hk.2.1 (Fin.ext ?_))
      have hv := congrArg Fin.val h; simp [kL] at hv ⊢; omega
  rw [hrest, add_zero]

/-- Exact squared `L²` norm of an interior hat basis function `θ_i` (`0 < i < N`). -/
theorem l2NormSq_hatFunH10 {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) :
    l2NormSq (hatFunH10 hx hx0 hx1 i hi0 hiN : H1Unit) =
      ((x i - x ⟨i.1 - 1, by omega⟩) + (x ⟨i.1 + 1, by omega⟩ - x i)) / 3 := by
  rw [coe_hatFunH10, l2NormSq_eq_integral_contRep_sq]
  have hcongr : ∫ t in (0 : ℝ)..1,
      (contRep (hatFunH1 hx hx0 hx1 i) (projIcc (0 : ℝ) 1 zero_le_one t)) ^ 2 =
      ∫ t in (0 : ℝ)..1, (hatFun x i t) ^ 2 :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      rw [projIcc_of_mem zero_le_one ht, contRep_hatFunH1]
  have hcont : Continuous fun t ↦ (hatFun x i t) ^ 2 := (continuous_hatFun hx i).pow 2
  rw [hcongr, integral_zero_one_eq_sum_mesh hx hx0 hx1 (hcont.intervalIntegrable 0 1)]
  rw [sum_fin_eq_two_cells i hi0 hiN _ fun k hne1 hne2 ↦ by
    have h0 : ∫ t in x k.castSucc..x k.succ, (hatFun x i t) ^ 2 =
        ∫ _ in x k.castSucc..x k.succ, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (hx.monotone Fin.castSucc_lt_succ.le)] at ht
        rw [hatFun_eq_zero_of_outside hx k hne1 hne2 ht, zero_pow two_ne_zero]
    rw [h0, intervalIntegral.integral_zero]]
  let kL : Fin N := ⟨i.1 - 1, by omega⟩
  let kR : Fin N := ⟨i.1, hiN⟩
  have hkL_succ : kL.succ = i := Fin.ext (by simp [kL]; omega)
  have hltL : x kL.castSucc < x kL.succ := hx Fin.castSucc_lt_succ
  have hltR : x kR.castSucc < x kR.succ := hx Fin.castSucc_lt_succ
  have hL : ∫ t in x kL.castSucc..x kL.succ, (hatFun x i t) ^ 2 =
      (x i - x ⟨i.1 - 1, by omega⟩) / 3 := by
    have h : ∫ t in x kL.castSucc..x kL.succ, (hatFun x i t) ^ 2 =
        ∫ t in x kL.castSucc..x kL.succ,
          (0 + ((1 - 0) / (x kL.succ - x kL.castSucc)) * (t - x kL.castSucc)) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hltL.le] at ht
        rw [← hkL_succ, hatFun_eq_right_on_Icc hx kL ht]
        ring
    have hkL_cast : kL.castSucc = ⟨i.1 - 1, by omega⟩ := Fin.ext rfl
    rw [h, intervalIntegral_affine_sq hltL 0 1, hkL_cast, hkL_succ]; ring
  have hR : ∫ t in x kR.castSucc..x kR.succ, (hatFun x i t) ^ 2 =
      (x ⟨i.1 + 1, by omega⟩ - x i) / 3 := by
    have hne : x kR.succ - x kR.castSucc ≠ 0 := sub_ne_zero.mpr hltR.ne'
    have h : ∫ t in x kR.castSucc..x kR.succ, (hatFun x i t) ^ 2 =
        ∫ t in x kR.castSucc..x kR.succ,
          (1 + ((0 - 1) / (x kR.succ - x kR.castSucc)) * (t - x kR.castSucc)) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hltR.le] at ht
        change (hatFun x kR.castSucc t) ^ 2 = _
        rw [hatFun_eq_left_on_Icc kR ht]; field_simp [hne]; ring
    rw [h, intervalIntegral_affine_sq hltR 1 0]
    change (x ⟨i.1 + 1, by omega⟩ - x i) / 3 * _ = _; ring
  rw [hL, hR]; ring

/-- Exact squared `H¹` seminorm of an interior hat basis function `θ_i` (`0 < i < N`). -/
theorem h1SemiNormSq_hatFunH10 {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) :
    h1SemiNormSq (hatFunH10 hx hx0 hx1 i hi0 hiN : H1Unit) =
      (x i - x ⟨i.1 - 1, by omega⟩)⁻¹ + (x ⟨i.1 + 1, by omega⟩ - x i)⁻¹ := by
  rw [coe_hatFunH10, h1SemiNormSq_eq_sum_mesh hx hx0 hx1]
  have hcell : ∀ k : Fin N, ∫ t in x k.castSucc..x k.succ,
      (TauCeti.W1p.gradient (hatFunH1 hx hx0 hx1 i) t) ^ 2 =
      (x k.succ - x k.castSucc) *
        (if i = k.succ then (x k.succ - x k.castSucc)⁻¹
         else if i = k.castSucc then -(x k.succ - x k.castSucc)⁻¹ else 0) ^ 2 := fun k ↦ by
    have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
    have hcongr : ∫ t in x k.castSucc..x k.succ,
        (TauCeti.W1p.gradient (hatFunH1 hx hx0 hx1 i) t) ^ 2 =
        ∫ _ in x k.castSucc..x k.succ,
          (if i = k.succ then (x k.succ - x k.castSucc)⁻¹
           else if i = k.castSucc then -(x k.succ - x k.castSucc)⁻¹ else 0) ^ 2 := by
      refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo hlt.le ?_)
      filter_upwards [gradient_hatFunH1_ae_on_Ioo hx hx0 hx1 i k] with t ht; rw [ht]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  rw [sum_fin_eq_two_cells i hi0 hiN _ fun k hne1 hne2 ↦ by
    rw [hcell k, ite_eq_right hne2, ite_eq_right hne1]; norm_num]
  let kL : Fin N := ⟨i.1 - 1, by omega⟩
  let kR : Fin N := ⟨i.1, hiN⟩
  have hkL_succ : kL.succ = i := Fin.ext (by simp [kL]; omega)
  have hposL : x i - x ⟨i.1 - 1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (hx (Fin.mk_lt_mk.mpr (by omega))))
  have hposR : x ⟨i.1 + 1, by omega⟩ - x i ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (hx (Fin.mk_lt_mk.mpr (by omega))))
  rw [hcell kL, hcell kR, ite_eq_left hkL_succ.symm,
    ite_eq_right (ne_of_lt (show i < kR.succ from Fin.mk_lt_mk.mpr (by simp))),
    ite_eq_left (Fin.ext rfl : i = kR.castSucc), hkL_succ]
  change (x i - x ⟨i.1 - 1, by omega⟩) * (x i - x ⟨i.1 - 1, by omega⟩)⁻¹ ^ 2 +
    (x ⟨i.1 + 1, by omega⟩ - x i) * (-(x ⟨i.1 + 1, by omega⟩ - x i)⁻¹) ^ 2 = _
  field_simp [hposL, hposR]

/-! ### Weak formulation, coercivity, Lax–Milgram, and Galerkin orthogonality -/

/-- Endpoint vanishing of the continuous representative of any `v ∈ H¹₀(0, 1)` at `0`. -/
@[simp]
theorem contRep_h10_zero (v : H10Unit) : contRep (v : H1Unit) 0 = 0 :=
  ((mem_h10_iff_contRep (v : H1Unit)).mp v.2).1

/-- Endpoint vanishing of the continuous representative of any `v ∈ H¹₀(0, 1)` at `1`. -/
@[simp]
theorem contRep_h10_one (v : H10Unit) : contRep (v : H1Unit) 1 = 0 :=
  ((mem_h10_iff_contRep (v : H1Unit)).mp v.2).2

/-- Left additivity of `bilinearFormRaw` for continuous coefficients `b, c` on `[0, 1]`. -/
theorem bilinearFormRaw_add_left (ε₁ ε₂ : ℝ) {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (u₁ u₂ v : H1Unit) :
    bilinearFormRaw ε₁ ε₂ b c (u₁ + u₂) v =
      bilinearFormRaw ε₁ ε₂ b c u₁ v + bilinearFormRaw ε₁ ε₂ b c u₂ v := by
  have hg : TauCeti.W1p.gradient (u₁ + u₂) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ TauCeti.W1p.gradient u₁ t + TauCeti.W1p.gradient u₂ t := by
    rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
  have hv : TauCeti.W1p.value (u₁ + u₂) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ TauCeti.W1p.value u₁ t + TauCeti.W1p.value u₂ t := TauCeti.W1p.value_add_ae u₁ u₂
  have hI1 := integral_mul_add_left_ae (a := fun _ ↦ (1 : ℝ)) continuousOn_const
    (Lp.memLp (TauCeti.W1p.gradient u₁)) (Lp.memLp (TauCeti.W1p.gradient u₂))
    (Lp.memLp (TauCeti.W1p.gradient v)) hg
  simp only [one_mul] at hI1
  have hI2 := integral_mul_add_left_ae hb (Lp.memLp (TauCeti.W1p.gradient u₁))
    (Lp.memLp (TauCeti.W1p.gradient u₂)) (Lp.memLp (TauCeti.W1p.value v)) hg
  have hI3 := integral_mul_add_left_ae hc (Lp.memLp (TauCeti.W1p.value u₁))
    (Lp.memLp (TauCeti.W1p.value u₂)) (Lp.memLp (TauCeti.W1p.value v)) hv
  simp only [bilinearFormRaw_def, hI1, hI2, hI3]; ring

/-- Left homogeneity of `bilinearFormRaw`. -/
theorem bilinearFormRaw_smul_left (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) (r : ℝ) (u v : H1Unit) :
    bilinearFormRaw ε₁ ε₂ b c (r • u) v = r * bilinearFormRaw ε₁ ε₂ b c u v := by
  have hg : TauCeti.W1p.gradient (r • u) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ r * TauCeti.W1p.gradient u t := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    exact Lp.coeFn_smul r _
  have hv : TauCeti.W1p.value (r • u) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ r * TauCeti.W1p.value u t := TauCeti.W1p.value_smul_ae r u
  have hI1 := integral_mul_smul_left_ae (a := fun _ ↦ (1 : ℝ))
    (z := TauCeti.W1p.gradient v) r hg
  simp only [one_mul] at hI1
  have hI2 := integral_mul_smul_left_ae (a := b) (z := TauCeti.W1p.value v) r hg
  have hI3 := integral_mul_smul_left_ae (a := c) (z := TauCeti.W1p.value v) r hv
  simp only [bilinearFormRaw_def, hI1, hI2, hI3]; ring

/-- Left subtractivity of `bilinearFormRaw` for continuous coefficients `b, c` on `[0, 1]`. -/
theorem bilinearFormRaw_sub_left (ε₁ ε₂ : ℝ) {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (u₁ u₂ v : H1Unit) :
    bilinearFormRaw ε₁ ε₂ b c (u₁ - u₂) v =
      bilinearFormRaw ε₁ ε₂ b c u₁ v - bilinearFormRaw ε₁ ε₂ b c u₂ v := by
  rw [show u₁ - u₂ = u₁ + ((-1 : ℝ) • u₂) by rw [neg_one_smul ℝ u₂, sub_eq_add_neg],
    bilinearFormRaw_add_left ε₁ ε₂ hb hc, bilinearFormRaw_smul_left]; ring

/-- Right additivity of `bilinearFormRaw` for continuous coefficients `b, c` on `[0, 1]`. -/
theorem bilinearFormRaw_add_right (ε₁ ε₂ : ℝ) {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (u v₁ v₂ : H1Unit) :
    bilinearFormRaw ε₁ ε₂ b c u (v₁ + v₂) =
      bilinearFormRaw ε₁ ε₂ b c u v₁ + bilinearFormRaw ε₁ ε₂ b c u v₂ := by
  have hg : TauCeti.W1p.gradient (v₁ + v₂) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ TauCeti.W1p.gradient v₁ t + TauCeti.W1p.gradient v₂ t := by
    rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
  have hv : TauCeti.W1p.value (v₁ + v₂) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ TauCeti.W1p.value v₁ t + TauCeti.W1p.value v₂ t := TauCeti.W1p.value_add_ae v₁ v₂
  have hI1 := integral_mul_add_right_ae (a := fun _ ↦ (1 : ℝ)) continuousOn_const
    (Lp.memLp (TauCeti.W1p.gradient u)) (Lp.memLp (TauCeti.W1p.gradient v₁))
    (Lp.memLp (TauCeti.W1p.gradient v₂)) hg
  simp only [one_mul] at hI1
  have hI2 := integral_mul_add_right_ae hb (Lp.memLp (TauCeti.W1p.gradient u))
    (Lp.memLp (TauCeti.W1p.value v₁)) (Lp.memLp (TauCeti.W1p.value v₂)) hv
  have hI3 := integral_mul_add_right_ae hc (Lp.memLp (TauCeti.W1p.value u))
    (Lp.memLp (TauCeti.W1p.value v₁)) (Lp.memLp (TauCeti.W1p.value v₂)) hv
  simp only [bilinearFormRaw_def, hI1, hI2, hI3]; ring

/-- Right homogeneity of `bilinearFormRaw`. -/
theorem bilinearFormRaw_smul_right (ε₁ ε₂ : ℝ) (b c : ℝ → ℝ) (r : ℝ) (u v : H1Unit) :
    bilinearFormRaw ε₁ ε₂ b c u (r • v) = r * bilinearFormRaw ε₁ ε₂ b c u v := by
  have hg : TauCeti.W1p.gradient (r • v) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ r * TauCeti.W1p.gradient v t := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    exact Lp.coeFn_smul r _
  have hv : TauCeti.W1p.value (r • v) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ r * TauCeti.W1p.value v t := TauCeti.W1p.value_smul_ae r v
  have hI1 := integral_mul_smul_right_ae (a := fun _ ↦ (1 : ℝ))
    (z := TauCeti.W1p.gradient u) r hg
  simp only [one_mul] at hI1
  have hI2 := integral_mul_smul_right_ae (a := b) (z := TauCeti.W1p.gradient u) r hv
  have hI3 := integral_mul_smul_right_ae (a := c) (z := TauCeti.W1p.value u) r hv
  simp only [bilinearFormRaw_def, hI1, hI2, hI3]; ring

/-- Integration by parts for the convection diagonal term on `H¹₀(0, 1)`:
`∫₀¹ b v' v = -(1/2) ∫₀¹ b' v²`. -/
theorem integral_mul_gradient_mul_value_eq {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1))
    (v : H10Unit) :
    ∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.gradient (v : H1Unit) t *
        TauCeti.W1p.value (v : H1Unit) t =
      -(1 / 2 : ℝ) *
        ∫ t in (0 : ℝ)..1, derivWithin b (Icc (0 : ℝ) 1) t *
          (TauCeti.W1p.value (v : H1Unit) t) ^ 2 := by
  let vc : ℝ → ℝ := fun t ↦ contRep (v : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)
  have hvc_ac : AbsolutelyContinuousOnInterval vc 0 1 := by
    simpa only [vc, contRep_def] using
      TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one (v : H1Unit)
  have hvc2_ac : AbsolutelyContinuousOnInterval (fun t ↦ vc t * vc t) 0 1 :=
    hvc_ac.comp_of_contDiffAt (φ := fun s : ℝ ↦ s * s)
      (fun _ _ ↦ (contDiff_id.mul contDiff_id).contDiffAt)
  have hb_ac : AbsolutelyContinuousOnInterval b 0 1 := by
    have h := hb; rw [← uIcc_of_le zero_le_one] at h; exact h.absolutelyContinuousOnInterval
  have hb_der : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt b (derivWithin b (Icc (0 : ℝ) 1) t) t := by
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ (1 : ℝ))] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have hopen : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hdw := (hb.differentiableOn one_ne_zero t (Ioo_subset_Icc_self hopen)).hasDerivWithinAt
    exact hdw.hasDerivAt (Icc_mem_nhds hopen.1 hopen.2)
  have hvc2_der : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ vc s * vc s)
        (2 * TauCeti.W1p.gradient (v : H1Unit) t * vc t) t := by
    filter_upwards [ae_hasDerivAt_contRep (v : H1Unit)] with t ht hmem
    convert (ht hmem).mul (ht hmem) using 1; dsimp only [vc]; ring
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hb_ac hvc2_ac hb_der hvc2_der
  have hvc0 : vc 0 = 0 := by
    simp only [vc, projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one), Set.Icc.mk_zero,
      contRep_h10_zero]
  have hvc1 : vc 1 = 0 := by
    simp only [vc, projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one), Set.Icc.mk_one,
      contRep_h10_one]
  simp only [hvc0, hvc1, mul_zero, sub_self, zero_sub] at hibp
  have hval := value_ae_eq_contRep (v : H1Unit)
  have hLHS : ∫ t in (0 : ℝ)..1, b t * (2 * TauCeti.W1p.gradient (v : H1Unit) t * vc t) =
      2 * ∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.gradient (v : H1Unit) t *
        TauCeti.W1p.value (v : H1Unit) t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_Ioo zero_le_one (hval.mono fun t ht ↦ by rw [ht]; dsimp only [vc]; ring))
  have hRHS : ∫ t in (0 : ℝ)..1, derivWithin b (Icc (0 : ℝ) 1) t * (vc t * vc t) =
      ∫ t in (0 : ℝ)..1, derivWithin b (Icc (0 : ℝ) 1) t *
        (TauCeti.W1p.value (v : H1Unit) t) ^ 2 :=
    intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_Ioo zero_le_one (hval.mono fun t ht ↦ by rw [ht]; dsimp only [vc]; ring))
  rw [hLHS, hRHS] at hibp; linarith

/-- **Coercivity in the energy norm** (Section 2.2): under `0 < ε₁`, `b ∈ C¹([0, 1])`,
`c ∈ C([0, 1])`, and `c - (1/2) ε₂ b' ≥ γ` on `[0, 1]`,
`min 1 γ * ‖v‖_E² ≤ a(v, v)` for all `v ∈ H¹₀(0, 1)`. -/
theorem bilinearForm_coercive_energy {ε₁ ε₂ γ : ℝ} (hε₁ : 0 < ε₁) {b c : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hcoer : ∀ x ∈ Icc (0 : ℝ) 1, γ ≤ c x - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x)
    (v : H10Unit) :
    min 1 γ * energyNormSq ε₁ (v : H1Unit) ≤
      bilinearFormRaw ε₁ ε₂ b c (v : H1Unit) (v : H1Unit) := by
  have hibp := integral_mul_gradient_mul_value_eq hb v
  have h1 : ∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient (v : H1Unit) t *
      TauCeti.W1p.gradient (v : H1Unit) t = h1SemiNormSq (v : H1Unit) := by
    rw [h1SemiNormSq_eq_integral_gradient_sq]; simp_rw [sq]
  have hb'_cont : ContinuousOn (derivWithin b (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hb.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hsub := intervalIntegral.integral_sub
    (intervalIntegrable_mul_sq_of_continuousOn hc (Lp.memLp (TauCeti.W1p.value (v : H1Unit))))
    ((intervalIntegrable_mul_sq_of_continuousOn hb'_cont
      (Lp.memLp (TauCeti.W1p.value (v : H1Unit)))).const_mul ((1 / 2) * ε₂))
  rw [intervalIntegral.integral_const_mul] at hsub
  have hcomb : ε₂ * (-(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, derivWithin b (Icc (0 : ℝ) 1) t *
        (TauCeti.W1p.value (v : H1Unit) t) ^ 2) +
      ∫ t in (0 : ℝ)..1, c t * TauCeti.W1p.value (v : H1Unit) t *
        TauCeti.W1p.value (v : H1Unit) t =
      ∫ t in (0 : ℝ)..1, (c t - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) t) *
        (TauCeti.W1p.value (v : H1Unit) t) ^ 2 := by
    have heq1 : ∫ t in (0 : ℝ)..1, c t * TauCeti.W1p.value (v : H1Unit) t *
        TauCeti.W1p.value (v : H1Unit) t =
        ∫ t in (0 : ℝ)..1, c t * (TauCeti.W1p.value (v : H1Unit) t) ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    have heq2 : ∫ t in (0 : ℝ)..1,
        (c t * (TauCeti.W1p.value (v : H1Unit) t) ^ 2 -
          (1 / 2) * ε₂ * (derivWithin b (Icc (0 : ℝ) 1) t *
            (TauCeti.W1p.value (v : H1Unit) t) ^ 2)) =
        ∫ t in (0 : ℝ)..1, (c t - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) t) *
          (TauCeti.W1p.value (v : H1Unit) t) ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [heq1, ← heq2, hsub]; ring
  have hlower : γ * l2NormSq (v : H1Unit) ≤
      ∫ t in (0 : ℝ)..1, (c t - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) t) *
        (TauCeti.W1p.value (v : H1Unit) t) ^ 2 := by
    rw [l2NormSq_eq_integral_value_sq, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_mul_sq_of_continuousOn continuousOn_const
        (Lp.memLp (TauCeti.W1p.value (v : H1Unit))))
      (intervalIntegrable_mul_sq_of_continuousOn (hc.sub (continuousOn_const.mul hb'_cont))
        (Lp.memLp (TauCeti.W1p.value (v : H1Unit))))
      fun t ht ↦ mul_le_mul_of_nonneg_right (hcoer t ht) (sq_nonneg _)
  have hmin1 : min 1 γ * (ε₁ * h1SemiNormSq (v : H1Unit)) ≤ ε₁ * h1SemiNormSq (v : H1Unit) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 γ)
      (mul_nonneg hε₁.le (h1SemiNormSq_nonneg (v : H1Unit)))
  have hmin2 : min 1 γ * l2NormSq (v : H1Unit) ≤ γ * l2NormSq (v : H1Unit) :=
    mul_le_mul_of_nonneg_right (min_le_right 1 γ) (l2NormSq_nonneg (v : H1Unit))
  rw [bilinearFormRaw_def, h1, hibp, add_assoc, hcomb, energyNormSq_def, mul_add]
  linarith

private lemma bilinearFormRaw_exists_bound (ε₁ ε₂ : ℝ) {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1)) :
    ∃ C : ℝ, ∀ u v : H10Unit,
      |bilinearFormRaw ε₁ ε₂ b c (u : H1Unit) (v : H1Unit)| ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨Mb0, hMb0⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  obtain ⟨Mc0, hMc0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set Mb := max Mb0 0
  set Mc := max Mc0 0
  have hb_bd : ∀ t ∈ Icc (0 : ℝ) 1, |b t| ≤ Mb := fun t ht ↦
    le_trans (by simpa only [Real.norm_eq_abs] using hMb0 t ht) (le_max_left _ _)
  have hc_bd : ∀ t ∈ Icc (0 : ℝ) 1, |c t| ≤ Mc := fun t ht ↦
    le_trans (by simpa only [Real.norm_eq_abs] using hMc0 t ht) (le_max_left _ _)
  refine ⟨|ε₁| + |ε₂| * Mb + Mc, fun u v ↦ ?_⟩
  have h1 : |∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient (u : H1Unit) t *
      TauCeti.W1p.gradient (v : H1Unit) t| ≤ ‖u‖ * ‖v‖ :=
    (abs_integral_mul_lp_le _ _).trans (mul_le_mul (TauCeti.W1p.norm_gradient_le (u : H1Unit))
      (TauCeti.W1p.norm_gradient_le (v : H1Unit)) (norm_nonneg _) (norm_nonneg _))
  have h2 : |∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.gradient (u : H1Unit) t *
      TauCeti.W1p.value (v : H1Unit) t| ≤ Mb * ‖u‖ * ‖v‖ :=
    (abs_integral_mul_mul_lp_le hb (le_max_right _ _) hb_bd _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le (u : H1Unit))
        (le_max_right _ _)) (TauCeti.W1p.norm_value_le (v : H1Unit)) (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) (norm_nonneg _)))
  have h3 : |∫ t in (0 : ℝ)..1, c t * TauCeti.W1p.value (u : H1Unit) t *
      TauCeti.W1p.value (v : H1Unit) t| ≤ Mc * ‖u‖ * ‖v‖ :=
    (abs_integral_mul_mul_lp_le hc (le_max_right _ _) hc_bd _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le (u : H1Unit))
        (le_max_right _ _)) (TauCeti.W1p.norm_value_le (v : H1Unit)) (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) (norm_nonneg _)))
  rw [bilinearFormRaw_def]
  have ha := abs_add_le
    (ε₁ * ∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient (u : H1Unit) t *
      TauCeti.W1p.gradient (v : H1Unit) t)
    (ε₂ * ∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.gradient (u : H1Unit) t *
      TauCeti.W1p.value (v : H1Unit) t)
  have hb' := abs_add_le
    (ε₁ * (∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient (u : H1Unit) t *
        TauCeti.W1p.gradient (v : H1Unit) t) +
      ε₂ * (∫ t in (0 : ℝ)..1, b t * TauCeti.W1p.gradient (u : H1Unit) t *
        TauCeti.W1p.value (v : H1Unit) t))
    (∫ t in (0 : ℝ)..1, c t * TauCeti.W1p.value (u : H1Unit) t *
      TauCeti.W1p.value (v : H1Unit) t)
  rw [abs_mul, abs_mul] at ha
  have hm1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ε₁)
  have hm2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg ε₂)
  linarith [show (|ε₁| + |ε₂| * Mb + Mc) * ‖u‖ * ‖v‖ =
    |ε₁| * (‖u‖ * ‖v‖) + |ε₂| * (Mb * ‖u‖ * ‖v‖) + Mc * ‖u‖ * ‖v‖ by ring]

/-- The continuous bilinear form `a : H¹₀(0, 1) →L[ℝ] H¹₀(0, 1) →L[ℝ] ℝ`. -/
def bilinearFormCLM (ε₁ ε₂ : ℝ) {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1)) :
    H10Unit →L[ℝ] H10Unit →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ bilinearFormRaw ε₁ ε₂ b c (u : H1Unit) (v : H1Unit)
          map_add' := fun v₁ v₂ ↦ bilinearFormRaw_add_right ε₁ ε₂ hb hc u v₁ v₂
          map_smul' := fun r v ↦ by
            simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul,
              bilinearFormRaw_smul_right] }
      map_add' := fun u₁ u₂ ↦ by ext v; exact bilinearFormRaw_add_left ε₁ ε₂ hb hc u₁ u₂ v
      map_smul' := fun r u ↦ by
        ext v
        simp only [Submodule.coe_smul_of_tower, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, bilinearFormRaw_smul_left] }
    (bilinearFormRaw_exists_bound ε₁ ε₂ hb hc).choose
    (fun u v ↦ (bilinearFormRaw_exists_bound ε₁ ε₂ hb hc).choose_spec u v)

/-- Pointwise evaluation of `bilinearFormCLM`. -/
@[simp]
theorem bilinearFormCLM_apply (ε₁ ε₂ : ℝ) {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (u v : H10Unit) :
    bilinearFormCLM ε₁ ε₂ hb hc u v = bilinearFormRaw ε₁ ε₂ b c (u : H1Unit) (v : H1Unit) := by
  rw [bilinearFormCLM]
  exact LinearMap.mkContinuous₂_apply _ _ u v

/-- The continuous forcing functional `v ↦ ∫₀¹ f(x) v(x) dx` on `H¹₀(0, 1)`. -/
def rhsFunctionalCLM {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : StrongDual ℝ H10Unit :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ t in (0 : ℝ)..1, f t * TauCeti.W1p.value (v : H1Unit) t
      map_add' := fun v₁ v₂ ↦ by
        have h := integral_mul_add_right_ae (a := fun _ ↦ (1 : ℝ)) continuousOn_const
          (memLp_two_of_continuousOn_Icc hf)
          (Lp.memLp (TauCeti.W1p.value (v₁ : H1Unit)))
          (Lp.memLp (TauCeti.W1p.value (v₂ : H1Unit)))
          (TauCeti.W1p.value_add_ae (v₁ : H1Unit) (v₂ : H1Unit))
        simpa only [Submodule.coe_add, one_mul] using h
      map_smul' := fun r v ↦ by
        have h := integral_mul_smul_right_ae (a := fun _ ↦ (1 : ℝ)) (z := f) r
          (TauCeti.W1p.value_smul_ae r (v : H1Unit))
        simpa only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul, one_mul] using h }
    ‖(memLp_two_of_continuousOn_Icc hf).toLp f‖
    (fun v ↦ by
      have hcongr : ∫ t in (0 : ℝ)..1, f t * TauCeti.W1p.value (v : H1Unit) t =
          ∫ t in (0 : ℝ)..1,
            ((memLp_two_of_continuousOn_Icc hf).toLp f) t * TauCeti.W1p.value (v : H1Unit) t := by
        refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo zero_le_one ?_)
        filter_upwards [(memLp_two_of_continuousOn_Icc hf).coeFn_toLp] with t ht; rw [ht]
      change |∫ t in (0 : ℝ)..1, f t * TauCeti.W1p.value (v : H1Unit) t| ≤ _
      rw [hcongr]
      exact (abs_integral_mul_lp_le _ (TauCeti.W1p.value (v : H1Unit))).trans
        (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le (v : H1Unit)) (norm_nonneg _)))

/-- Pointwise evaluation of `rhsFunctionalCLM`. -/
@[simp]
theorem rhsFunctionalCLM_apply {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (v : H10Unit) :
    rhsFunctionalCLM hf v = ∫ t in (0 : ℝ)..1, f t * TauCeti.W1p.value (v : H1Unit) t := by
  rw [rhsFunctionalCLM]
  exact LinearMap.mkContinuous_apply _ _ _ v

/-- Coercivity of `bilinearFormCLM` on the Hilbert space `H¹₀(0, 1)`. -/
theorem isCoercive_bilinearFormCLM {ε₁ ε₂ γ : ℝ} (hε₁ : 0 < ε₁) {b c : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hγ : 0 < γ)
    (hcoer : ∀ x ∈ Icc (0 : ℝ) 1, γ ≤ c x - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x) :
    IsCoercive (bilinearFormCLM ε₁ ε₂ hb.continuousOn hc) := by
  refine ⟨min 1 γ * min ε₁ 1, by positivity, fun v ↦ ?_⟩
  rw [bilinearFormCLM_apply]
  have he := bilinearForm_coercive_energy hε₁ hb hc hcoer v
  have hnorm : ‖v‖ ^ 2 = l2NormSq (v : H1Unit) + h1SemiNormSq (v : H1Unit) := by
    rw [l2NormSq_def, h1SemiNormSq_def]
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (v : H1Unit)
  have hminE : min ε₁ 1 * ‖v‖ ^ 2 ≤ energyNormSq ε₁ (v : H1Unit) := by
    rw [hnorm, energyNormSq_def, mul_add]
    have h1 := mul_le_mul_of_nonneg_right (min_le_right ε₁ 1) (l2NormSq_nonneg (v : H1Unit))
    have h2 := mul_le_mul_of_nonneg_right (min_le_left ε₁ 1) (h1SemiNormSq_nonneg (v : H1Unit))
    linarith
  have hprod : min 1 γ * min ε₁ 1 * ‖v‖ * ‖v‖ ≤ min 1 γ * energyNormSq ε₁ (v : H1Unit) := by
    have h := mul_le_mul_of_nonneg_left hminE (le_min zero_le_one hγ.le)
    linarith [show min 1 γ * min ε₁ 1 * ‖v‖ * ‖v‖ = min 1 γ * (min ε₁ 1 * ‖v‖ ^ 2) by ring]
  exact hprod.trans he

/-- **Existence and uniqueness of the weak solution** (Eq. (10)): under coercivity, there
is a unique `u ∈ H¹₀(0, 1)` solving `a(u, v) = (f, v)` for all `v ∈ H¹₀(0, 1)`. -/
theorem existsUnique_weakSolution {ε₁ ε₂ γ : ℝ} (hε₁ : 0 < ε₁) {b c f : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hγ : 0 < γ)
    (hcoer : ∀ x ∈ Icc (0 : ℝ) 1, γ ≤ c x - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x) :
    ∃! u : H10Unit, IsWeakSolution ε₁ ε₂ b c f u := by
  have h := (isCoercive_bilinearFormCLM hε₁ hb hc hγ hcoer).existsUnique_forall_eq
    (rhsFunctionalCLM hf)
  simpa only [isWeakSolution_iff, bilinearFormCLM_apply, rhsFunctionalCLM_apply] using h

/-- **Existence and uniqueness of the Galerkin FEM solution** (Eq. (11)): on any complete
subspace `VN ≤ H¹₀(0, 1)` (in particular `feSpace`), there is a unique `u^N ∈ VN` solving
`a(u^N, v^N) = (f, v^N)` for all `v^N ∈ VN`. -/
theorem existsUnique_feSolution {ε₁ ε₂ γ : ℝ} (hε₁ : 0 < ε₁) {b c f : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hγ : 0 < γ)
    (hcoer : ∀ x ∈ Icc (0 : ℝ) 1, γ ≤ c x - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x)
    (VN : Submodule ℝ H10Unit) [CompleteSpace VN] :
    ∃! uN : H10Unit, IsFESolution ε₁ ε₂ b c f VN uN := by
  have h := (isCoercive_bilinearFormCLM hε₁ hb hc hγ hcoer).existsUnique_mem_forall_eq VN
    (rhsFunctionalCLM hf)
  simpa only [isFESolution_iff, bilinearFormCLM_apply, rhsFunctionalCLM_apply] using h

/-- **Galerkin orthogonality**: `a(u - u^N, v^N) = 0` for all `v^N ∈ VN`. -/
theorem galerkin_orthogonality {ε₁ ε₂ : ℝ} {b c f : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    {VN : Submodule ℝ H10Unit} {u uN : H10Unit}
    (hu : IsWeakSolution ε₁ ε₂ b c f u) (huN : IsFESolution ε₁ ε₂ b c f VN uN)
    {vN : H10Unit} (hvN : vN ∈ VN) :
    bilinearFormRaw ε₁ ε₂ b c ((u : H1Unit) - (uN : H1Unit)) (vN : H1Unit) = 0 := by
  rw [bilinearFormRaw_sub_left ε₁ ε₂ hb hc, (isWeakSolution_iff ε₁ ε₂ b c f u).mp hu vN,
    ((isFESolution_iff ε₁ ε₂ b c f VN uN).mp huN).2 vN hvN, sub_self]

/-! ### Exact vanishing of the diffusion interpolation term `I = 0` (Eq. (23)) -/

/-- **Term `I = 0`** (Eq. (23)): for every `u ∈ H¹(0, 1)` and `χ ∈ V^N`,
`∫₀¹ (u^I - u)' χ' = 0`. -/
theorem termI_eq_zero {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (hx0 : x 0 = 0)
    (hx1 : x (Fin.last N) = 1) (u : H1Unit) {χ : H10Unit} (hχ : χ ∈ feSpace hx hx0 hx1) :
    ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.gradient
        (lagrangeInterpH1 hx hx0 hx1
          (fun s ↦ contRep u (projIcc (0 : ℝ) 1 zero_le_one s)) - u) t *
      TauCeti.W1p.gradient (χ : H1Unit) t = 0 := by
  set e : H1Unit :=
    lagrangeInterpH1 hx hx0 hx1 (fun s ↦ contRep u (projIcc (0 : ℝ) 1 zero_le_one s)) - u
  rw [integral_zero_one_eq_sum_mesh hx hx0 hx1
    (intervalIntegrable_mul_of_memLp_two (Lp.memLp (TauCeti.W1p.gradient e))
      (Lp.memLp (TauCeti.W1p.gradient (χ : H1Unit))))]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
  let χv : ℝ → ℝ := fun s ↦ contRep (χ : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one s)
  have hχ_eq : (χ : H1Unit) = lagrangeInterpH1 hx hx0 hx1 χv :=
    mem_feSpace_eq_lagrangeInterp hx hx0 hx1 hχ
  set slope : ℝ := (χv (x k.succ) - χv (x k.castSucc)) / (x k.succ - x k.castSucc)
  have hcongr : ∫ t in x k.castSucc..x k.succ,
      TauCeti.W1p.gradient e t * TauCeti.W1p.gradient (χ : H1Unit) t =
      slope * ∫ t in x k.castSucc..x k.succ, TauCeti.W1p.gradient e t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo hlt.le ?_)
    have hgrad := gradient_lagrangeInterpH1_ae_on_Ioo hx hx0 hx1 χv k
    rw [← hχ_eq] at hgrad
    filter_upwards [hgrad] with t ht; rw [ht, mul_comm]
  have hftc := integral_gradient_eq_contRep_sub e
    ⟨x k.castSucc, mesh_node_mem_Icc hx hx0 hx1 k.castSucc⟩
    ⟨x k.succ, mesh_node_mem_Icc hx hx0 hx1 k.succ⟩
  dsimp only at hftc
  have hnode : ∀ j : Fin (N + 1),
      contRep e ⟨x j, mesh_node_mem_Icc hx hx0 hx1 j⟩ = 0 := fun j ↦ by
    simp only [e, contRep_sub_apply, contRep_lagrangeInterpH1, lagrangeInterp_node hx,
      projIcc_of_mem zero_le_one (mesh_node_mem_Icc hx hx0 hx1 j), sub_self]
  rw [hcongr, hftc, hnode k.succ, hnode k.castSucc, sub_self, mul_zero]

end Papers.arxiv_2011_05631
