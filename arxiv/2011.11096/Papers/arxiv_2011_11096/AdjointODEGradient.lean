module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryeongkyung Yoon, Harish S. Bhat, Braxton
   Osting, "A non-autonomous equation discovery method for time signal classification",
   arXiv:2011.11096 (v1), https://arxiv.org/abs/2011.11096v1, DOI:
   https://doi.org/10.1137/21M1405216. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2011_11096.AdjointGradient
public import Papers.arxiv_2011_11096.Stability
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# End-to-End ODE-Constrained Adjoint Gradients for NAED (Theorem 2.2)

This module proves Theorem 2.2 (, equations `(10a)`–`(10b)` and `(11a)`–`(11b)`)
of R. Yoon, H. S. Bhat, and B. Osting, *"A non-autonomous equation discovery method for time
signal classification"* (`arXiv:2011.11096v1`), directly for the true ODE-constrained dataset loss
`naedODEConstrainedLoss` with full Fréchet differentiability in all four parameters
$(\beta, B, A, b)$ and without decoupled bridge hypotheses, under standard Lean axioms:

1. **Adjoint ODE Solution (`(11a)`–`(11b)`)**: `naedAdjointTrajectory` via
   `TauCeti.dysonSeriesLeft` and `TauCeti.dysonSeries`, existence
   (`isNAEDAdjointSolutionOn_naedAdjointTrajectory`), and uniqueness
   (`eqOn_naedAdjointTrajectory_of_isNAEDAdjointSolutionOn`) on `uIcc 0 T`.
2. **Linearized Variational ODE Solution**: Duhamel solution `naedVariationTrajectory` via
   `TauCeti.dysonSeriesLeft` and `TauCeti.dysonSeries`, everywhere differentiability
   (`hasDerivAt_naedVariationTrajectory`), and `IsNAEDVariationOn` on `[0, T]`
   (`isNAEDVariationOn_naedVariationTrajectory`).
3. **Parameter Differentiability of the Forward Trajectory**: variational linear operator
   `naedVariationCLM`, full Fréchet differentiability (`hasFDerivAt_naedTrajectory_param`) with
   respect to $(\beta, B)$, and directional derivative (`hasDerivAt_naedTrajectory_param`) for
   $s \mapsto \mathrm{naedTrajectory}\ (\mathrm{naedDictMap}\ \xi)\ (\beta + s\,\delta\beta)\
   (B + s\,\delta B)\ h_0\ x\ t$ at $s = 0$.
4. **Headline Theorem 2.2 and Non-Vacuity Witness**: full Fréchet
   differentiability of `naedODEConstrainedLoss` with respect to $b$
   (`hasFDerivAt_naedODEConstrainedLoss_b`), $A$ (`hasFDerivAt_naedODEConstrainedLoss_A`), and
   $(\beta, B)$ (`naedLossFDerivBetaBAdj`, `hasFDerivAt_naedODEConstrainedLoss_of_adjointTerminal`,
   `naedLossFDerivBetaBLag`, `hasFDerivAt_naedODEConstrainedLoss_of_lagrangianTerminal`), together
   with directional and Frobenius matrix gradient identities (`naedGradBetaAdj`,
   `naedGradBInputAdj`, `naed_directionalDeriv_loss_of_adjointTerminal`, `naedGradBetaLag`,
   `naedGradBInputLag`, `naed_directionalDeriv_loss_of_lagrangianTerminal`) and the 2D Fourier
   witness `naed_adjoint_gradient_intended_domain_witness`.

## Source correspondence

- : `Papers.arxiv_2011_11096.naedODEConstrainedLoss`
- ,  (`(10a)`–`(10b)`):
  `hasFDerivAt_naedODEConstrainedLoss_b`, `hasFDerivAt_naedODEConstrainedLoss_A`,
  `naedLossFDerivBetaBAdj`, `naedLossFDerivBetaBLag`,
  `hasFDerivAt_naedODEConstrainedLoss_of_adjointTerminal`,
  `hasFDerivAt_naedODEConstrainedLoss_of_lagrangianTerminal`,
  `naedGradBetaAdj`, `naedGradBetaLag`, `naedGradBInputAdj`, `naedGradBInputLag`,
  `naed_directionalDeriv_loss_of_adjointTerminal`,
  `naed_directionalDeriv_loss_of_lagrangianTerminal`,
  `naed_adjoint_gradient_intended_domain_witness`
-  (`(11a)`–`(11b)`): `naedAdjointTrajectory`,
  `isNAEDAdjointSolutionOn_naedAdjointTrajectory`,
  `eqOn_naedAdjointTrajectory_of_isNAEDAdjointSolutionOn`
- Appendix A (lines 1187–1214): `naedVariationTrajectory`, `naedVariationCLM`,
  `isNAEDVariationOn_naedVariationTrajectory`, `hasFDerivAt_naedTrajectory_param`,
  `hasDerivAt_naedTrajectory_param`
-/

public section

namespace Papers.arxiv_2011_11096

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

/-! ### Section 1: Existence and Uniqueness of the Adjoint ODE Solution (`(11a)`–`(11b)`) -/

/-- Canonical backward-propagated solution of the NAED adjoint ODE
$\frac{d}{dt}\lambda(t) = -[\beta D_h\Xi(h(t))]^t \lambda(t)$ with terminal condition
$\lambda(T) = \lambda_T$, defined via `TauCeti.dysonSeriesLeft` and `TauCeti.dysonSeries`. -/
@[expose] noncomputable def naedAdjointTrajectory {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (T : ℝ) (lam_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  let A_adj := fun s ↦ -ContinuousLinearMap.adjoint (β.comp (fderiv ℝ (naedDictMap ξ) (h s)))
  TauCeti.dysonSeriesLeft A_adj t (TauCeti.dysonSeries (-A_adj) T lam_T)

theorem naedAdjointTrajectory_def {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (T : ℝ) (lam_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    naedAdjointTrajectory ξ β h T lam_T t =
      let A_adj := fun s ↦ -ContinuousLinearMap.adjoint (β.comp (fderiv ℝ (naedDictMap ξ) (h s)))
      TauCeti.dysonSeriesLeft A_adj t (TauCeti.dysonSeries (-A_adj) T lam_T) := rfl

private lemma continuous_naedLinOp {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EuclideanSpace ℝ (Fin m)} (hh : Continuous h) :
    Continuous (fun s ↦ β.comp (fderiv ℝ (naedDictMap ξ) (h s))) :=
  ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin m))) β).continuous.comp
      ((contDiff_one_iff_fderiv.mp hΞ).2.comp hh)

private lemma continuous_naedAdjointOp {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EuclideanSpace ℝ (Fin m)} (hh : Continuous h) :
    Continuous
      (fun s ↦ -ContinuousLinearMap.adjoint (β.comp (fderiv ℝ (naedDictMap ξ) (h s)))) :=
  (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.continuous.comp
    (continuous_naedLinOp hΞ β hh)).neg

/-- At the terminal time $T$, `naedAdjointTrajectory` attains $\lambda_T$. -/
@[simp, grind =]
theorem naedAdjointTrajectory_terminal {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EuclideanSpace ℝ (Fin m)} (hh : Continuous h)
    (T : ℝ) (lam_T : EuclideanSpace ℝ (Fin m)) :
    naedAdjointTrajectory ξ β h T lam_T T = lam_T := by
  rw [naedAdjointTrajectory_def]
  have hinv := DFunLike.congr_fun
    (TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_naedAdjointOp hΞ β hh) T) lam_T
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using hinv

/-- Negating the terminal adjoint vector $\lambda_T$ negates `naedAdjointTrajectory` pointwise. -/
theorem naedAdjointTrajectory_neg_terminal {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (T : ℝ) (lam_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    naedAdjointTrajectory ξ β h T (-lam_T) t = -naedAdjointTrajectory ξ β h T lam_T t := by
  simp [naedAdjointTrajectory_def, map_neg]

/-- **Existence of the NAED Adjoint ODE Solution (`(11a)`–`(11b)`)**: when $\Xi$ is $C^1$ and
$h$ is continuous, `naedAdjointTrajectory ξ β h T lam_T` solves `IsNAEDAdjointSolutionOn` on
$\mathrm{uIcc}\ 0\ T$ with terminal value $\lambda_T$. -/
theorem isNAEDAdjointSolutionOn_naedAdjointTrajectory {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EuclideanSpace ℝ (Fin m)} (hh : Continuous h)
    (T : ℝ) (lam_T : EuclideanSpace ℝ (Fin m)) :
    IsNAEDAdjointSolutionOn ξ β h T lam_T (uIcc 0 T)
      (naedAdjointTrajectory ξ β h T lam_T) := by
  have hA := continuous_naedAdjointOp hΞ β hh
  refine IsNAEDAdjointSolutionOn.of_hasDerivWithinAt
    (naedAdjointTrajectory_terminal hΞ β hh T lam_T) fun t _ ↦ ?_
  refine (TauCeti.hasDerivAt_dysonSeriesLeft_apply hA _ t).congr_deriv ?_ |>.hasDerivWithinAt
  simp [naedAdjointTrajectory_def, naedAdjointVectorField_def, ContinuousLinearMap.comp_apply]

/-- **Uniqueness of the NAED Adjoint ODE Solution**: any trajectory $\lambda'$ satisfying
`IsNAEDAdjointSolutionOn ξ β h T lam_T (uIcc 0 T) lam'` agrees with
`naedAdjointTrajectory ξ β h T lam_T` everywhere on $\mathrm{uIcc}\ 0\ T$. -/
theorem eqOn_naedAdjointTrajectory_of_isNAEDAdjointSolutionOn {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EuclideanSpace ℝ (Fin m)} (hh : Continuous h)
    (T : ℝ) (lam_T : EuclideanSpace ℝ (Fin m)) {lam' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hlam' : IsNAEDAdjointSolutionOn ξ β h T lam_T (uIcc 0 T) lam') :
    EqOn lam' (naedAdjointTrajectory ξ β h T lam_T) (uIcc 0 T) := by
  by_cases h0T : (0 : ℝ) = T
  · subst h0T; intro t ht; rw [uIcc_self, mem_singleton_iff] at ht; subst ht
    rw [hlam'.terminal, naedAdjointTrajectory_terminal hΞ β hh 0 lam_T]
  · set A_adj :=
      fun s ↦ -ContinuousLinearMap.adjoint (β.comp (fderiv ℝ (naedDictMap ξ) (h s)))
    have hA : Continuous A_adj := continuous_naedAdjointOp hΞ β hh
    set g : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ TauCeti.dysonSeries (-A_adj) t (lam' t)
    have hg_deriv : ∀ t ∈ uIcc 0 T, HasDerivWithinAt g 0 (uIcc 0 T) t := fun t ht ↦ by
      refine (((TauCeti.hasDerivAt_dysonSeries hA.neg t).hasDerivWithinAt
        (s := uIcc 0 T)).clm_apply (hlam'.hasDerivWithinAt t ht)).congr_deriv ?_
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, Pi.neg_apply,
        neg_apply, naedAdjointVectorField_def, A_adj, map_neg, neg_add_cancel]
    have hg_const : ∀ t ∈ uIcc 0 T, g t = g T := fun t ht ↦
      (convex_uIcc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hg_deriv s hs).differentiableWithinAt)
        (fun s hs ↦ by
          have hud : UniqueDiffOn ℝ (uIcc 0 T) := by
            rw [uIcc]; exact uniqueDiffOn_Icc (min_lt_max.mpr h0T)
          rw [(hg_deriv s hs).hasFDerivWithinAt.fderivWithin (hud s hs)]; ext; simp)
        ht right_mem_uIcc
    intro t ht
    have hgt : g t = TauCeti.dysonSeries (-A_adj) T lam_T := by
      rw [hg_const t ht]; dsimp only [g]; rw [hlam'.terminal]
    have hinv := DFunLike.congr_fun (TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t) (lam' t)
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hinv
    calc lam' t = TauCeti.dysonSeriesLeft A_adj t (g t) := hinv.symm
      _ = TauCeti.dysonSeriesLeft A_adj t (TauCeti.dysonSeries (-A_adj) T lam_T) := by rw [hgt]
      _ = naedAdjointTrajectory ξ β h T lam_T t := rfl

/-! ### Section 2: Existence and Differentiability of the Linearized Variational ODE Solution -/

/-- Canonical Duhamel / variation-of-constants solution of the linearized NAED sensitivity ODE
$\frac{d}{dt}\delta h(t) = \beta D\Xi(h(t))\delta h(t) + \delta\beta\,\Xi(h(t)) + \delta B\,x(t)$
with initial condition $\delta h(0) = 0$. -/
@[expose] noncomputable def naedVariationTrajectory {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  let A_lin := fun s ↦ β.comp (fderiv ℝ (naedDictMap ξ) (h s))
  TauCeti.dysonSeriesLeft A_lin t
    (∫ τ in (0 : ℝ)..t, TauCeti.dysonSeries (-A_lin) τ (δβ (naedDictMap ξ (h τ)) + δB (x τ)))

theorem naedVariationTrajectory_def {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    naedVariationTrajectory ξ β δβ δB h x t =
      let A_lin := fun s ↦ β.comp (fderiv ℝ (naedDictMap ξ) (h s))
      TauCeti.dysonSeriesLeft A_lin t
        (∫ τ in (0 : ℝ)..t,
          TauCeti.dysonSeries (-A_lin) τ (δβ (naedDictMap ξ (h τ)) + δB (x τ))) := rfl

/-- At $t = 0$, `naedVariationTrajectory` vanishes. -/
@[simp, grind =]
theorem naedVariationTrajectory_zero {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    naedVariationTrajectory ξ β δβ δB h x 0 = 0 := by
  simp [naedVariationTrajectory_def]

/-- Everywhere differentiability of `naedVariationTrajectory`: when $\Xi$ is $C^1$ and $h, x$ are
continuous, `naedVariationTrajectory ξ β δβ δB h x` has derivative
$\beta D\Xi(h(t))\delta h(t) + \delta\beta\,\Xi(h(t)) + \delta B\,x(t)$ at every $t \in \mathbb{R}$.
-/
theorem hasDerivAt_naedVariationTrajectory {m n d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EuclideanSpace ℝ (Fin m)} (hh : Continuous h)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (t : ℝ) :
    HasDerivAt (naedVariationTrajectory ξ β δβ δB h x)
      (β (fderiv ℝ (naedDictMap ξ) (h t) (naedVariationTrajectory ξ β δβ δB h x t)) +
        δβ (naedDictMap ξ (h t)) + δB (x t)) t := by
  set A_lin := fun s ↦ β.comp (fderiv ℝ (naedDictMap ξ) (h s))
  have hA : Continuous A_lin := continuous_naedLinOp hΞ β hh
  have hf_cont : Continuous (fun τ ↦ δβ (naedDictMap ξ (h τ)) + δB (x τ)) :=
    (δβ.continuous.comp (hΞ.continuous.comp hh)).add (δB.continuous.comp hx)
  have hd := TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hA hf_cont 0 t
  simp only [zero_add] at hd
  refine hd.congr_deriv ?_
  simp only [A_lin, naedVariationTrajectory_def, ContinuousLinearMap.comp_apply, add_assoc]

/-- **Existence of the Linearized Variational ODE Solution on `[0, T]`**: when $\Xi$ is $C^1$ and
$h, x$ are continuous, `naedVariationTrajectory ξ β δβ δB h x` solves `IsNAEDVariationOn` on
$\mathrm{Icc}\ 0\ T$. -/
theorem isNAEDVariationOn_naedVariationTrajectory {m n d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EuclideanSpace ℝ (Fin m)} (hh : Continuous h)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (T : ℝ) :
    IsNAEDVariationOn ξ β δβ δB h x (Icc 0 T) (naedVariationTrajectory ξ β δβ δB h x) :=
  IsNAEDVariationOn.of_hasDerivWithinAt (naedVariationTrajectory_zero ξ β δβ δB h x)
    fun t _ ↦ (hasDerivAt_naedVariationTrajectory hΞ β δβ δB hh hx t).hasDerivWithinAt

/-! ### Section 3: Parameter Differentiability of the Forward NAED Trajectory -/

private lemma intervalIntegral_finset_sum {ι α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (s : Finset ι) (g : ι → ℝ → α) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert z s hz ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hint_z := hg z (Finset.mem_insert_self z s)
    simp_rw [Finset.sum_insert hz]
    exact ⟨hint_z.add hint_s, by rw [intervalIntegral.integral_add hint_z hint_s, heq_s]⟩

/-- Continuous linear variational sensitivity map
$(\delta\beta, \delta B) \mapsto \mathrm{naedVariationTrajectory}\ \xi\ \beta\ \delta\beta\ \delta
B\
h\ x\ t$ as a continuous linear operator on the finite-dimensional parameter space
$(\mathbb{R}^d \to_L \mathbb{R}^m) \times (\mathbb{R}^n \to_L \mathbb{R}^m)$. -/
@[expose] noncomputable def naedVariationCLM {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
  let A_lin := fun s ↦ β.comp (fderiv ℝ (naedDictMap ξ) (h s))
  let Φ_β : Fin d → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := fun k ↦
    ∫ τ in (0 : ℝ)..t, naedDictMap ξ (h τ) k • TauCeti.dysonSeries (-A_lin) τ
  let Φ_B : Fin n → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := fun l ↦
    ∫ τ in (0 : ℝ)..t, x τ l • TauCeti.dysonSeries (-A_lin) τ
  let L : ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    { toFun := fun p ↦ TauCeti.dysonSeriesLeft A_lin t
        ((∑ k : Fin d, Φ_β k (p.1 (EuclideanSpace.basisFun (Fin d) ℝ k))) +
          (∑ l : Fin n, Φ_B l (p.2 (EuclideanSpace.basisFun (Fin n) ℝ l))))
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_apply, map_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, map_smul, RingHom.id_apply,
          ← Finset.smul_sum, ← smul_add] }
  L.toContinuousLinearMap

theorem naedVariationCLM_apply {m n d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EuclideanSpace ℝ (Fin m)} (hh : Continuous h)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (t : ℝ) :
    naedVariationCLM ξ β h x t (δβ, δB) = naedVariationTrajectory ξ β δβ δB h x t := by
  dsimp only [naedVariationCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [naedVariationTrajectory_def]
  congr 1
  set A_lin := fun s ↦ β.comp (fderiv ℝ (naedDictMap ξ) (h s))
  have hA : Continuous A_lin := continuous_naedLinOp hΞ β hh
  have hS : Continuous (TauCeti.dysonSeries (-A_lin)) := TauCeti.continuous_dysonSeries hA.neg
  have hΞ_comp : Continuous (fun τ ↦ naedDictMap ξ (h τ)) := hΞ.continuous.comp hh
  have hint_β : ∀ k : Fin d, IntervalIntegrable
      (fun τ ↦ naedDictMap ξ (h τ) k • TauCeti.dysonSeries (-A_lin) τ) volume 0 t :=
    fun k ↦
      (((continuous_apply k).comp
        (PiLp.continuous_ofLp 2 _ |>.comp hΞ_comp)).smul hS).intervalIntegrable 0 t
  have hint_B : ∀ l : Fin n, IntervalIntegrable
      (fun τ ↦ x τ l • TauCeti.dysonSeries (-A_lin) τ) volume 0 t :=
    fun l ↦
      (((continuous_apply l).comp
        (PiLp.continuous_ofLp 2 _ |>.comp hx)).smul hS).intervalIntegrable 0 t
  have h_eval_β : ∀ k : Fin d,
      (∫ τ in (0 : ℝ)..t, naedDictMap ξ (h τ) k • TauCeti.dysonSeries (-A_lin) τ)
          (δβ (EuclideanSpace.basisFun (Fin d) ℝ k)) =
        ∫ τ in (0 : ℝ)..t,
          naedDictMap ξ (h τ) k • TauCeti.dysonSeries (-A_lin) τ
            (δβ (EuclideanSpace.basisFun (Fin d) ℝ k)) := fun k ↦ by
    change (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
      (δβ (EuclideanSpace.basisFun (Fin d) ℝ k)))
      (∫ τ in (0 : ℝ)..t, naedDictMap ξ (h τ) k • TauCeti.dysonSeries (-A_lin) τ) = _
    rw [← (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
      (δβ (EuclideanSpace.basisFun (Fin d) ℝ k))).intervalIntegral_comp_comm (hint_β k)]
    rfl
  have h_eval_B : ∀ l : Fin n,
      (∫ τ in (0 : ℝ)..t, x τ l • TauCeti.dysonSeries (-A_lin) τ)
          (δB (EuclideanSpace.basisFun (Fin n) ℝ l)) =
        ∫ τ in (0 : ℝ)..t,
          x τ l • TauCeti.dysonSeries (-A_lin) τ
            (δB (EuclideanSpace.basisFun (Fin n) ℝ l)) := fun l ↦ by
    change (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
      (δB (EuclideanSpace.basisFun (Fin n) ℝ l)))
      (∫ τ in (0 : ℝ)..t, x τ l • TauCeti.dysonSeries (-A_lin) τ) = _
    rw [← (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
      (δB (EuclideanSpace.basisFun (Fin n) ℝ l))).intervalIntegral_comp_comm (hint_B l)]
    rfl
  simp_rw [h_eval_β, h_eval_B]
  have hint_βv : ∀ k ∈ (Finset.univ : Finset (Fin d)), IntervalIntegrable
      (fun τ ↦ naedDictMap ξ (h τ) k • TauCeti.dysonSeries (-A_lin) τ
        (δβ (EuclideanSpace.basisFun (Fin d) ℝ k))) volume 0 t := fun k _ ↦
    (((continuous_apply k).comp (PiLp.continuous_ofLp 2 _ |>.comp hΞ_comp)).smul
      (hS.clm_apply continuous_const)).intervalIntegrable 0 t
  have hint_Bv : ∀ l ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable
      (fun τ ↦ x τ l • TauCeti.dysonSeries (-A_lin) τ
        (δB (EuclideanSpace.basisFun (Fin n) ℝ l))) volume 0 t := fun l _ ↦
    (((continuous_apply l).comp (PiLp.continuous_ofLp 2 _ |>.comp hx)).smul
      (hS.clm_apply continuous_const)).intervalIntegrable 0 t
  obtain ⟨hi_βsum, heq_βsum⟩ := intervalIntegral_finset_sum Finset.univ _ 0 t hint_βv
  obtain ⟨hi_Bsum, heq_Bsum⟩ := intervalIntegral_finset_sum Finset.univ _ 0 t hint_Bv
  rw [← heq_βsum, ← heq_Bsum, ← intervalIntegral.integral_add hi_βsum hi_Bsum]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have h_repr_d : ∑ k : Fin d, naedDictMap ξ (h τ) k • EuclideanSpace.basisFun (Fin d) ℝ k =
      naedDictMap ξ (h τ) := by
    simpa [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (naedDictMap ξ (h τ))
  have h_repr_n : ∑ l : Fin n, x τ l • EuclideanSpace.basisFun (Fin n) ℝ l = x τ := by
    simpa [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (x τ)
  conv_rhs => rw [← h_repr_d, ← h_repr_n]
  rw [map_add, map_sum, map_sum, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by simp only [map_smul]

private lemma opNorm_fderiv_le_of_lipschitz {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) (x : E) :
    ‖fderiv ℝ f x‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using (hf x).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hfx.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ f x v)) := by
    simpa [slope_def_field] using hcomp.tendsto_slope_zero
  refine le_of_tendsto' htend.norm fun t ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  calc |t|⁻¹ * ‖f (x + t • v) - f x‖
      ≤ |t|⁻¹ * (L * ‖(x + t • v) - x‖) :=
        mul_le_mul_of_nonneg_left (hlip _ _) (inv_nonneg.mpr (abs_nonneg _))
    _ = |t|⁻¹ * (L * (|t| * ‖v‖)) := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    _ ≤ L * ‖v‖ := by
        by_cases ht : t = 0
        · simp only [ht, abs_zero, inv_zero, zero_mul]; positivity
        · have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
          calc |t|⁻¹ * (L * (|t| * ‖v‖)) = (|t|⁻¹ * |t|) * (L * ‖v‖) := by ring
            _ = L * ‖v‖ := by rw [inv_mul_cancel₀ habs, one_mul]
            _ ≤ L * ‖v‖ := le_rfl

private lemma gronwallBound_zero_le {K ε τ T : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hτ : τ ∈ Icc 0 T) : gronwallBound 0 K ε τ ≤ ε * T * Real.exp (K * T) := by
  have h1 : gronwallBound 0 K ε τ ≤ gronwallBound 0 K ε T := gronwallBound_mono le_rfl hε hK hτ.2
  rcases hK.eq_or_lt with rfl | hKpos
  · simpa [gronwallBound_K0] using h1
  · rw [gronwallBound_of_K_ne_0 hKpos.ne'] at h1 ⊢
    dsimp only at h1 ⊢
    have hexp_sub : Real.exp (K * T) - 1 ≤ K * T * Real.exp (K * T) := by
      have := Real.add_one_le_exp (-(K * T))
      have hpos : 0 < Real.exp (K * T) := Real.exp_pos _
      rw [Real.exp_neg] at this
      have hmul := mul_le_mul_of_nonneg_right this hpos.le
      rw [add_mul, one_mul, inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    have hdiv : ε / K * (Real.exp (K * T) - 1) ≤ ε * T * Real.exp (K * T) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
      calc ε * (Real.exp (K * T) - 1) ≤ ε * (K * T * Real.exp (K * T)) :=
            mul_le_mul_of_nonneg_left hexp_sub hε
        _ = ε * T * Real.exp (K * T) * K := by ring
    linarith

private lemma norm_naedTrajectory_param_sub_le {m n d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ_cont : Continuous (naedDictMap ξ))
    {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ_lip : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
        (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        ‖(δβ, δB)‖ ≤ 1 → ∀ τ ∈ Icc 0 T,
          ‖naedTrajectory (naedDictMap ξ) (β + δβ) (B + δB) h₀ x τ -
            naedTrajectory (naedDictMap ξ) β B h₀ x τ‖ ≤ C₁ * ‖(δβ, δB)‖ := by
  let Ξ := naedDictMap ξ
  let h_star := naedTrajectory Ξ β B h₀ x
  have hh_star_cont : Continuous h_star := continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_naedTrajectory ξ hL hΞ_lip β B h₀ hx u).continuousAt
  obtain ⟨M_Ξ, hM_Ξ⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (hΞ_cont.comp hh_star_cont).continuousOn
  obtain ⟨M_x, hM_x⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hx.continuousOn
  let K : ℝ := (‖β‖ + 1) * L_Ξ
  let M_rhs : ℝ := max M_Ξ 0 + max M_x 0
  refine ⟨M_rhs * T * Real.exp (K * T), by positivity, fun δβ δB hδ τ hτ ↦ ?_⟩
  have hδβ_le : ‖δβ‖ ≤ ‖(δβ, δB)‖ := norm_fst_le (δβ, δB)
  have hδB_le : ‖δB‖ ≤ ‖(δβ, δB)‖ := norm_snd_le (δβ, δB)
  have hδβ_one : ‖δβ‖ ≤ 1 := hδβ_le.trans hδ
  let h_p := naedTrajectory Ξ (β + δβ) (B + δB) h₀ x
  have hdiff : ∀ u : ℝ, HasDerivAt (fun r ↦ h_p r - h_star r)
      (naedVectorField ξ (β + δβ) (B + δB) (h_p u) (x u) -
        naedVectorField ξ β B (h_star u) (x u)) u := fun u ↦
    (hasDerivAt_naedTrajectory ξ hL hΞ_lip (β + δβ) (B + δB) h₀ hx u).sub
      (hasDerivAt_naedTrajectory ξ hL hΞ_lip β B h₀ hx u)
  have hbound : ∀ u ∈ Ico 0 T,
      ‖naedVectorField ξ (β + δβ) (B + δB) (h_p u) (x u) -
        naedVectorField ξ β B (h_star u) (x u)‖ ≤
        K * ‖h_p u - h_star u‖ + M_rhs * ‖(δβ, δB)‖ := fun u hu ↦ by
    have hu_icc : u ∈ Icc 0 T := Ico_subset_Icc_self hu
    have hdecomp : naedVectorField ξ (β + δβ) (B + δB) (h_p u) (x u) -
        naedVectorField ξ β B (h_star u) (x u) =
        β (Ξ (h_p u) - Ξ (h_star u)) + δβ (Ξ (h_p u) - Ξ (h_star u)) +
          δβ (Ξ (h_star u)) + δB (x u) := by
      simp only [naedVectorField_def, add_apply, map_sub]; abel
    rw [hdecomp]
    have h1 : ‖β (Ξ (h_p u) - Ξ (h_star u))‖ ≤ ‖β‖ * L_Ξ * ‖h_p u - h_star u‖ :=
      (β.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (hΞ_lip _ _) (norm_nonneg β)).trans_eq (by ring))
    have h2 : ‖δβ (Ξ (h_p u) - Ξ (h_star u))‖ ≤ 1 * L_Ξ * ‖h_p u - h_star u‖ := by
      calc ‖δβ (Ξ (h_p u) - Ξ (h_star u))‖
          ≤ ‖δβ‖ * (L_Ξ * ‖h_p u - h_star u‖) :=
            (δβ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hΞ_lip _ _) (norm_nonneg δβ))
        _ ≤ 1 * (L_Ξ * ‖h_p u - h_star u‖) :=
            mul_le_mul_of_nonneg_right hδβ_one (by positivity)
        _ = 1 * L_Ξ * ‖h_p u - h_star u‖ := by ring
    have h3 : ‖δβ (Ξ (h_star u))‖ ≤ max M_Ξ 0 * ‖(δβ, δB)‖ := by
      rw [mul_comm (max M_Ξ 0)]
      exact (δβ.le_opNorm _).trans (mul_le_mul hδβ_le
        ((hM_Ξ u hu_icc).trans (le_max_left M_Ξ 0)) (norm_nonneg _) (norm_nonneg _))
    have h4 : ‖δB (x u)‖ ≤ max M_x 0 * ‖(δβ, δB)‖ := by
      rw [mul_comm (max M_x 0)]
      exact (δB.le_opNorm _).trans (mul_le_mul hδB_le
        ((hM_x u hu_icc).trans (le_max_left M_x 0)) (norm_nonneg _) (norm_nonneg _))
    calc ‖β (Ξ (h_p u) - Ξ (h_star u)) + δβ (Ξ (h_p u) - Ξ (h_star u)) +
            δβ (Ξ (h_star u)) + δB (x u)‖
        ≤ ‖β (Ξ (h_p u) - Ξ (h_star u))‖ + ‖δβ (Ξ (h_p u) - Ξ (h_star u))‖ +
            ‖δβ (Ξ (h_star u))‖ + ‖δB (x u)‖ := by
          grw [norm_add_le, norm_add_le, norm_add_le]
      _ ≤ ‖β‖ * L_Ξ * ‖h_p u - h_star u‖ + 1 * L_Ξ * ‖h_p u - h_star u‖ +
            (max M_Ξ 0 * ‖(δβ, δB)‖ + max M_x 0 * ‖(δβ, δB)‖) := by
          linarith [h1, h2, h3, h4]
      _ = K * ‖h_p u - h_star u‖ + M_rhs * ‖(δβ, δB)‖ := by
          dsimp [K, M_rhs]; ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K)
    (ε := M_rhs * ‖(δβ, δB)‖) (a := 0) (b :=
      T) (fun u _ ↦ (hdiff u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hdiff u).hasDerivWithinAt)
    (by simp [h_p, h_star, naedTrajectory_zero]) hbound τ hτ
  rw [sub_zero] at hgron
  exact (hgron.trans
    (gronwallBound_zero_le (K := K) (ε := M_rhs * ‖(δβ, δB)‖)
      (by positivity) (by positivity) hτ)).trans_eq (by ring)

private lemma norm_dictMap_taylor_rem_le {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ_c1 : ContDiff ℝ 1 (naedDictMap ξ))
    {R η δ₁ : ℝ}
    (hunif : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      ‖v - u‖ < δ₁ → ‖fderiv ℝ (naedDictMap ξ) v - fderiv ℝ (naedDictMap ξ) u‖ ≤ η)
    {u v : EuclideanSpace ℝ (Fin m)} (hu : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
    (hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R) (huv : ‖v - u‖ < δ₁) :
    ‖naedDictMap ξ v - naedDictMap ξ u - fderiv ℝ (naedDictMap ξ) u (v - u)‖ ≤ η * ‖v - u‖ := by
  let Ξ := naedDictMap ξ
  let DΞ := fderiv ℝ Ξ
  let g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) := fun w ↦ Ξ w - DΞ u w
  have hΞ_diff : Differentiable ℝ Ξ := (contDiff_one_iff_fderiv.mp hΞ_c1).1
  have hg_deriv : ∀ w ∈ segment ℝ u v, HasFDerivWithinAt g (DΞ w - DΞ u) (segment ℝ u v) w :=
    fun w _ ↦ ((hΞ_diff w).hasFDerivAt.sub (DΞ u).hasFDerivAt).hasFDerivWithinAt
  have hg_bound : ∀ w ∈ segment ℝ u v, ‖DΞ w - DΞ u‖ ≤ η := fun w hw ↦ by
    have hw_ball : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).segment_subset hu hv hw
    rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
    have hwu : ‖(a • u + b • v) - u‖ ≤ ‖v - u‖ := by
      have ha_eq : a = 1 - b := by linarith
      have hvec : (1 - b) • u + b • v - u = b • (v - u) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [ha_eq, hvec, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact hunif u hu (a • u + b • v) hw_ball (hwu.trans_lt huv)
  have hmv := (convex_segment u v).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_deriv hg_bound (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
  refine hmv.trans_eq' ?_
  dsimp [g, Ξ, DΞ]; rw [map_sub]; abel_nf

/-- **Parameter Fréchet Differentiability of the Forward NAED Trajectory**: when $\Xi$ is globally
$\mathcal{L}$-Lipschitz ($\mathcal{L} \ge 0$) and $C^1$, $x$ is continuous, and $0 \le T$, the
forward NAED trajectory $p = (\beta', B') \mapsto \mathrm{naedTrajectory}\ (\mathrm{naedDictMap}\
\xi)\ \beta'\ B'\ h_0\ x\ t$ is Fréchet differentiable at $(\beta, B)$ with derivative
`naedVariationCLM ξ β (naedTrajectory (naedDictMap ξ) β B h₀ x) x t` for every $t \in [0, T]$. -/
theorem hasFDerivAt_naedTrajectory_param {m n d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ_c1 : ContDiff ℝ 1 (naedDictMap ξ))
    {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ_lip : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        naedTrajectory (naedDictMap ξ) p.1 p.2 h₀ x t)
      (naedVariationCLM ξ β (naedTrajectory (naedDictMap ξ) β B h₀ x) x t) (β, B) := by
  let Ξ := naedDictMap ξ
  let DΞ := fderiv ℝ Ξ
  let h_star : ℝ → EuclideanSpace ℝ (Fin m) := naedTrajectory Ξ β B h₀ x
  have hΞ_diff : Differentiable ℝ Ξ := (contDiff_one_iff_fderiv.mp hΞ_c1).1
  have hDΞ_cont : Continuous DΞ := (contDiff_one_iff_fderiv.mp hΞ_c1).2
  have hDΞ_norm : ∀ w : EuclideanSpace ℝ (Fin m), ‖DΞ w‖ ≤ L_Ξ :=
    opNorm_fderiv_le_of_lipschitz hΞ_diff hL hΞ_lip
  have hh_star_cont : Continuous h_star := continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_naedTrajectory ξ hL hΞ_lip β B h₀ hx u).continuousAt
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := norm_naedTrajectory_param_sub_le
    hΞ_c1.continuous hL hΞ_lip β B h₀ hx hT
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hh_star_cont.continuousOn
  let R : ℝ := max R₀ 0 + C₁ + 1
  have hunif_c : UniformContinuousOn DΞ (closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).uniformContinuousOn_of_continuous
      hDΞ_cont.continuousOn
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := ‖β‖ * L_Ξ
  let E_T : ℝ := T * Real.exp (K * T)
  have hE_T_nonneg : 0 ≤ E_T := by positivity
  let η : ℝ := ε / (4 * (‖β‖ * C₁ * E_T + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hunif_δ₁⟩ := Metric.uniformContinuousOn_iff.mp hunif_c η hη_pos
  let δ_unif : ℝ := δ₁ / (C₁ + 1)
  let δ_quad : ℝ := ε / (4 * (L_Ξ * C₁ * E_T + 1))
  let δ : ℝ := min 1 (min δ_unif δ_quad)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (β, B) hδ_pos) fun p hp ↦ ?_
  have hp_norm : ‖p - (β, B)‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hp
  have hp_le_one : ‖p - (β, B)‖ ≤ 1 := (hp_norm.trans_le (min_le_left _ _)).le
  have hp_lt_unif : ‖p - (β, B)‖ < δ_unif :=
    hp_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hp_lt_quad : ‖p - (β, B)‖ < δ_quad :=
    hp_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let δβ := p.1 - β
  let δB := p.2 - B
  have hp1 : p.1 = β + δβ := by simp [δβ]
  have hp2 : p.2 = B + δB := by simp [δB]
  have hδ_pair : (δβ, δB) = p - (β, B) := rfl
  let h_p : ℝ → EuclideanSpace ℝ (Fin m) := naedTrajectory Ξ p.1 p.2 h₀ x
  let δh : ℝ → EuclideanSpace ℝ (Fin m) := naedVariationTrajectory ξ β δβ δB h_star x
  let r_p : ℝ → EuclideanSpace ℝ (Fin m) := fun τ ↦ h_p τ - h_star τ - δh τ
  have hr_deriv : ∀ τ : ℝ, HasDerivAt r_p
      (β (Ξ (h_p τ) - Ξ (h_star τ) - DΞ (h_star τ) (h_p τ - h_star τ)) +
        β (DΞ (h_star τ) (r_p τ)) + δβ (Ξ (h_p τ) - Ξ (h_star τ))) τ := fun τ ↦ by
    have hd1 := hasDerivAt_naedTrajectory ξ hL hΞ_lip p.1 p.2 h₀ hx τ
    have hd2 := hasDerivAt_naedTrajectory ξ hL hΞ_lip β B h₀ hx τ
    have hd3 := hasDerivAt_naedVariationTrajectory hΞ_c1 β δβ δB hh_star_cont hx τ
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    simp only [r_p, Ξ, DΞ, naedVectorField_def, h_p, h_star, δh, hp1, hp2, add_apply, map_sub]
    abel
  have hr_bound : ∀ τ ∈ Ico 0 T,
      ‖β (Ξ (h_p τ) - Ξ (h_star τ) - DΞ (h_star τ) (h_p τ - h_star τ)) +
        β (DΞ (h_star τ) (r_p τ)) + δβ (Ξ (h_p τ) - Ξ (h_star τ))‖ ≤
        K * ‖r_p τ‖ + (‖β‖ * η * C₁ + L_Ξ * C₁ * ‖p - (β, B)‖) * ‖p - (β, B)‖ := fun τ hτ ↦ by
    have hτ_icc : τ ∈ Icc 0 T := Ico_subset_Icc_self hτ
    have hu_ball : h_star τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
      rw [mem_closedBall, dist_zero_right]
      calc ‖h_star τ‖ ≤ max R₀ 0 := (hR₀ τ hτ_icc).trans (le_max_left R₀ 0)
        _ ≤ R := by dsimp [R]; linarith
    have hdiff_p : ‖h_p τ - h_star τ‖ ≤ C₁ * ‖p - (β, B)‖ := by
      simpa [h_p, h_star, hp1, hp2, hδ_pair] using hC₁ δβ δB hp_le_one τ hτ_icc
    have hv_ball : h_p τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
      rw [mem_closedBall, dist_zero_right]
      calc ‖h_p τ‖ = ‖h_star τ + (h_p τ - h_star τ)‖ := by rw [add_sub_cancel]
        _ ≤ ‖h_star τ‖ + ‖h_p τ - h_star τ‖ := norm_add_le _ _
        _ ≤ max R₀ 0 + C₁ * 1 := add_le_add ((hR₀ τ hτ_icc).trans (le_max_left _ _))
              (hdiff_p.trans (mul_le_mul_of_nonneg_left hp_le_one hC₁_nonneg))
        _ ≤ R := by dsimp [R]; linarith
    have hdiff_lt_δ₁ : ‖h_p τ - h_star τ‖ < δ₁ := by
      calc ‖h_p τ - h_star τ‖ ≤ C₁ * ‖p - (β, B)‖ := hdiff_p
        _ < (C₁ + 1) * δ_unif := by nlinarith [norm_nonneg (p - (β, B))]
        _ = δ₁ := by dsimp [δ_unif]; field_simp
    have hrem := norm_dictMap_taylor_rem_le hΞ_c1
      (fun u hu v hv huv ↦ by
        simpa only [DΞ, Ξ, dist_eq_norm] using (hunif_δ₁ v hv u hu (by rwa [dist_eq_norm])).le)
      hu_ball hv_ball hdiff_lt_δ₁
    have hterm1 : ‖β (Ξ (h_p τ) - Ξ (h_star τ) - DΞ (h_star τ) (h_p τ - h_star τ))‖ ≤
        ‖β‖ * η * C₁ * ‖p - (β, B)‖ :=
      (β.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        (hrem.trans (mul_le_mul_of_nonneg_left hdiff_p hη_pos.le)) (norm_nonneg β)).trans_eq
        (by ring))
    have hterm2 : ‖β (DΞ (h_star τ) (r_p τ))‖ ≤ K * ‖r_p τ‖ :=
      (β.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        ((DΞ (h_star τ)).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hDΞ_norm _) (norm_nonneg _))) (norm_nonneg β)).trans_eq
        (by dsimp [K]; ring))
    have hterm3 : ‖δβ (Ξ (h_p τ) - Ξ (h_star τ))‖ ≤
        L_Ξ * C₁ * ‖p - (β, B)‖ * ‖p - (β, B)‖ := by
      have hδβ_le : ‖δβ‖ ≤ ‖p - (β, B)‖ := norm_fst_le (p - (β, B))
      calc ‖δβ (Ξ (h_p τ) - Ξ (h_star τ))‖
          ≤ ‖δβ‖ * (L_Ξ * (C₁ * ‖p - (β, B)‖)) :=
            (δβ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              ((hΞ_lip _ _).trans (mul_le_mul_of_nonneg_left hdiff_p hL)) (norm_nonneg δβ))
        _ ≤ ‖p - (β, B)‖ * (L_Ξ * (C₁ * ‖p - (β, B)‖)) :=
            mul_le_mul_of_nonneg_right hδβ_le (by positivity)
        _ = L_Ξ * C₁ * ‖p - (β, B)‖ * ‖p - (β, B)‖ := by ring
    calc ‖β (Ξ (h_p τ) - Ξ (h_star τ) - DΞ (h_star τ) (h_p τ - h_star τ)) +
            β (DΞ (h_star τ) (r_p τ)) + δβ (Ξ (h_p τ) - Ξ (h_star τ))‖
        ≤ ‖β (Ξ (h_p τ) - Ξ (h_star τ) - DΞ (h_star τ) (h_p τ - h_star τ))‖ +
            ‖β (DΞ (h_star τ) (r_p τ))‖ + ‖δβ (Ξ (h_p τ) - Ξ (h_star τ))‖ := by
          grw [norm_add_le, norm_add_le]
      _ ≤ K * ‖r_p τ‖ + (‖β‖ * η * C₁ + L_Ξ * C₁ * ‖p - (β, B)‖) * ‖p - (β, B)‖ := by
          linarith
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ := 0) (K := K) (ε := (‖β‖ * η * C₁ + L_Ξ * C₁ * ‖p - (β, B)‖) * ‖p - (β, B)‖)
    (a := 0) (b := T) (fun τ _ ↦ (hr_deriv τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hr_deriv τ).hasDerivWithinAt)
    (by simp [r_p, h_p, h_star, δh, naedTrajectory_zero]) hr_bound t ht
  rw [sub_zero] at hgron
  have hr_t : ‖r_p t‖ ≤ (ε / 2) * ‖p - (β, B)‖ := by
    have h1 := hgron.trans
      (gronwallBound_zero_le (K := K)
        (ε := (‖β‖ * η * C₁ + L_Ξ * C₁ * ‖p - (β, B)‖) * ‖p - (β, B)‖)
        (by positivity) (by positivity) ht)
    have hcoeff1 : ‖β‖ * η * C₁ * E_T ≤ ε / 4 := by
      have hden : 0 < ‖β‖ * C₁ * E_T + 1 := by positivity
      calc ‖β‖ * η * C₁ * E_T = (ε / 4) * ((‖β‖ * C₁ * E_T) / (‖β‖ * C₁ * E_T + 1)) := by
            dsimp [η]; field_simp
        _ ≤ (ε / 4) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith)) (by positivity)
        _ = ε / 4 := mul_one _
    have hcoeff2 : L_Ξ * C₁ * ‖p - (β, B)‖ * E_T ≤ ε / 4 := by
      have hden : 0 < L_Ξ * C₁ * E_T + 1 := by positivity
      calc L_Ξ * C₁ * ‖p - (β, B)‖ * E_T ≤ L_Ξ * C₁ * δ_quad * E_T := by gcongr
        _ = (ε / 4) * ((L_Ξ * C₁ * E_T) / (L_Ξ * C₁ * E_T + 1)) := by
            dsimp [δ_quad]; field_simp
        _ ≤ (ε / 4) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith)) (by positivity)
        _ = ε / 4 := mul_one _
    calc ‖r_p t‖
        ≤ (‖β‖ * η * C₁ + L_Ξ * C₁ * ‖p - (β, B)‖) * ‖p - (β, B)‖ * T * Real.exp (K * T) := h1
      _ = (‖β‖ * η * C₁ * E_T + L_Ξ * C₁ * ‖p - (β, B)‖ * E_T) * ‖p - (β, B)‖ := by
            dsimp [E_T]; ring
      _ ≤ (ε / 4 + ε / 4) * ‖p - (β, B)‖ :=
            mul_le_mul_of_nonneg_right (add_le_add hcoeff1 hcoeff2) (norm_nonneg _)
      _ = (ε / 2) * ‖p - (β, B)‖ := by ring
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  have hclm_eq : naedVariationCLM ξ β h_star x t (p - (β, B)) = δh t :=
    naedVariationCLM_apply hΞ_c1 β δβ δB hh_star_cont hx t
  change ‖p - (β, B)‖⁻¹ * ‖h_p t - h_star t - naedVariationCLM ξ β h_star x t (p - (β, B))‖ < ε
  rw [hclm_eq]
  change ‖p - (β, B)‖⁻¹ * ‖r_p t‖ < ε
  by_cases hp0 : p - (β, B) = 0
  · simp [hp0, hε]
  · have hpos : 0 < ‖p - (β, B)‖ := norm_pos_iff.mpr hp0
    calc ‖p - (β, B)‖⁻¹ * ‖r_p t‖ ≤ ‖p - (β, B)‖⁻¹ * ((ε / 2) * ‖p - (β, B)‖) :=
          mul_le_mul_of_nonneg_left hr_t (inv_nonneg.mpr (norm_nonneg _))
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

private lemma hasDerivAt_prod_linear_param {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (a₁ v₁ : E₁) (a₂ v₂ : E₂) :
    HasDerivAt (fun s : ℝ ↦ (a₁ + s • v₁, a₂ + s • v₂)) (v₁, v₂) 0 :=
  ((((hasDerivAt_id (0 : ℝ)).smul_const v₁).const_add a₁).hasFDerivAt.prodMk
    (((hasDerivAt_id (0 : ℝ)).smul_const v₂).const_add a₂).hasFDerivAt).hasDerivAt.congr_deriv
    (by simp)

/-- **Parameter Directional Differentiability of the Forward NAED Trajectory**: when $\Xi$ is
globally $\mathcal{L}$-Lipschitz ($\mathcal{L} \ge 0$) and $C^1$, $x$ is continuous, and
$0 \le T$, the forward NAED trajectory $s \mapsto \mathrm{naedTrajectory}\ (\mathrm{naedDictMap}\
\xi)\ (\beta + s\,\delta\beta)\ (B + s\,\delta B)\ h_0\ x\ t$ is differentiable at $s = 0$ with
derivative equal to `naedVariationTrajectory ξ β δβ δB h* x t` for every $t \in [0, T]$. -/
theorem hasDerivAt_naedTrajectory_param {m n d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ_c1 : ContDiff ℝ 1 (naedDictMap ξ))
    {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ_lip : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ naedTrajectory (naedDictMap ξ) (β + s • δβ) (B + s • δB) h₀ x t)
      (naedVariationTrajectory ξ β δβ δB (naedTrajectory (naedDictMap ξ) β B h₀ x) x t) 0 := by
  have hh_star_cont : Continuous (naedTrajectory (naedDictMap ξ) β B h₀ x) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_naedTrajectory ξ hL hΞ_lip β B h₀ hx u).continuousAt
  have hfd : HasFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        naedTrajectory (naedDictMap ξ) p.1 p.2 h₀ x t)
      (naedVariationCLM ξ β (naedTrajectory (naedDictMap ξ) β B h₀ x) x t)
      ((fun s : ℝ ↦ (β + s • δβ, B + s • δB)) 0) := by
    simpa only [zero_smul, add_zero] using
      hasFDerivAt_naedTrajectory_param hΞ_c1 hL hΞ_lip β B h₀ hx hT ht
  simpa only [Function.comp_def,
    naedVariationCLM_apply hΞ_c1 β δβ δB hh_star_cont hx t] using
    hfd.comp_hasDerivAt 0 (hasDerivAt_prod_linear_param β δβ B δB)

/-! ### Section 4: Headline Theorem 2.2 for `naedODEConstrainedLoss` -/

/-- The true ODE-constrained NAED dataset cross-entropy loss $J(\beta, B, A, b)$ evaluated along
the forward ODE solutions $h_i(T_i) = \mathrm{naedTrajectory}\ (\mathrm{naedDictMap}\ \xi)\ \beta\
B\ h_0\ x_i\ (T_i)$. -/
@[expose] noncomputable def naedODEConstrainedLoss {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  naedLoss y A b (fun i ↦ naedTrajectory (naedDictMap ξ) β B h₀ (x i) (T i))

theorem naedODEConstrainedLoss_def {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    naedODEConstrainedLoss ξ y A b h₀ x T β B =
      naedLoss y A b (fun i ↦ naedTrajectory (naedDictMap ξ) β B h₀ (x i) (T i)) := rfl

/-- **Theorem 2.2 Bias Gradient for `naedODEConstrainedLoss`**: for any
globally Lipschitz dictionary $\Xi$, probability-simplex labels $\sum_{j \in \mathcal{Y}}
(y_i)_j = 1$, continuous input signals $x_i$, and horizons $T_i \ge 0$, the Fréchet derivative of
$b' \mapsto \mathrm{naedODEConstrainedLoss}\ \xi\ y\ A\ b'\ h_0\ x\ T\ \beta\ B$ at $b$ is
represented by `naedGradB`, and `naedTrajectory` solves the forward NAED ODE on $[0, T_i]$. -/
theorem hasFDerivAt_naedODEConstrainedLoss_b {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ_lip : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun b' : EuclideanSpace ℝ Y ↦ naedODEConstrainedLoss ξ y A b' h₀ x T β B)
      (innerSL ℝ (naedGradB y A b (fun i ↦ naedTrajectory (naedDictMap ξ) β B h₀ (x i) (T i))))
      b ∧
      ∀ i : Fin N,
        IsNAEDSolutionOn ξ β B (x i) h₀ (Icc 0 (T i))
          (naedTrajectory (naedDictMap ξ) β B h₀ (x i)) :=
  ⟨hasFDerivAt_naedLoss_b y A b _ hy,
    fun i ↦ isNAEDSolutionOn_naedTrajectory ξ hL (hT i) hΞ_lip β B h₀ (hx i)⟩

/-- **Theorem 2.2 Readout Matrix Gradient for `naedODEConstrainedLoss`**: for
any globally Lipschitz dictionary $\Xi$, probability-simplex labels $\sum_{j \in \mathcal{Y}}
(y_i)_j = 1$, continuous input signals $x_i$, and horizons $T_i \ge 0$, the Fréchet derivative of
$A' \mapsto \mathrm{naedODEConstrainedLoss}\ \xi\ y\ A'\ b\ h_0\ x\ T\ \beta\ B$ at $A$ is
`naedLossFDerivA` (matching `naedGradA` via `naedLossFDerivA_apply_eq_frobeniusInner`), and
`naedTrajectory` solves the forward NAED ODE on $[0, T_i]$. -/
theorem hasFDerivAt_naedODEConstrainedLoss_A {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ_lip : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt
      (fun A' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y ↦
        naedODEConstrainedLoss ξ y A' b h₀ x T β B)
      (naedLossFDerivA y A b (fun i ↦ naedTrajectory (naedDictMap ξ) β B h₀ (x i) (T i))) A ∧
      ∀ i : Fin N,
        IsNAEDSolutionOn ξ β B (x i) h₀ (Icc 0 (T i))
          (naedTrajectory (naedDictMap ξ) β B h₀ (x i)) :=
  ⟨hasFDerivAt_naedLoss_A y A b _ hy,
    fun i ↦ isNAEDSolutionOn_naedTrajectory ξ hL (hT i) hΞ_lip β B h₀ (hx i)⟩

/-- The dataset gradient matrix $\nabla_\beta J = +\sum_{i \in [N]} \int_0^{T_i} \lambda_i(t)
\Xi(h_i(t))^t \, dt$ paired with the `(11b)` terminal adjoint condition
$\lambda_i(T_i) = -\frac{1}{N} A^t (y_i - \sigma(A h_i(T_i) + b))$. -/
@[expose] noncomputable def naedGradBetaAdj {m d N : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (h lam : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (T : Fin N → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun j k ↦ ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
    euclideanOuter (lam i t) (naedDictMap ξ (h i t)) j k

theorem naedGradBetaAdj_def {m d N : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (h lam : Fin N → ℝ → EuclideanSpace ℝ (Fin m)) (T : Fin N → ℝ) :
    naedGradBetaAdj ξ h lam T = Matrix.of fun j k ↦ ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
      euclideanOuter (lam i t) (naedDictMap ξ (h i t)) j k := rfl

/-- The dataset gradient matrix $\nabla_\beta J = -\sum_{i \in [N]} \int_0^{T_i}
\lambda_{\mathrm{lag}, i}(t) \Xi(h_i(t))^t \, dt$ (`(10a)`) paired with the Appendix A
Lagrangian stationary terminal condition
$\lambda_{\mathrm{lag}, i}(T_i) = +\frac{1}{N} A^t (y_i - \sigma(A h_i(T_i) + b))$. -/
@[expose] noncomputable def naedGradBetaLag {m d N : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (h lam_lag : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (T : Fin N → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  -naedGradBetaAdj ξ h lam_lag T

theorem naedGradBetaLag_def {m d N : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (h lam_lag : Fin N → ℝ → EuclideanSpace ℝ (Fin m)) (T : Fin N → ℝ) :
    naedGradBetaLag ξ h lam_lag T = -naedGradBetaAdj ξ h lam_lag T := rfl

/-- The dataset gradient matrix $\nabla_B J = +\sum_{i \in [N]} \int_0^{T_i} \lambda_i(t)
x_i(t)^t \, dt$ paired with the `(11b)` terminal adjoint condition
$\lambda_i(T_i) = -\frac{1}{N} A^t (y_i - \sigma(A h_i(T_i) + b))$. -/
@[expose] noncomputable def naedGradBInputAdj {m n N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (lam : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (T : Fin N → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j k ↦ ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i), euclideanOuter (lam i t) (x i t) j k

theorem naedGradBInputAdj_def {m n N : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (lam : Fin N → ℝ → EuclideanSpace ℝ (Fin m)) (T : Fin N → ℝ) :
    naedGradBInputAdj x lam T = Matrix.of fun j k ↦ ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
      euclideanOuter (lam i t) (x i t) j k := rfl

/-- The dataset gradient matrix $\nabla_B J = -\sum_{i \in [N]} \int_0^{T_i}
\lambda_{\mathrm{lag}, i}(t) x_i(t)^t \, dt$ (`(10b)`) paired with the Appendix A Lagrangian
stationary terminal condition
$\lambda_{\mathrm{lag}, i}(T_i) = +\frac{1}{N} A^t (y_i - \sigma(A h_i(T_i) + b))$. -/
@[expose] noncomputable def naedGradBInputLag {m n N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (lam_lag : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (T : Fin N → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  -naedGradBInputAdj x lam_lag T

theorem naedGradBInputLag_def {m n N : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (lam_lag : Fin N → ℝ → EuclideanSpace ℝ (Fin m)) (T : Fin N → ℝ) :
    naedGradBInputLag x lam_lag T = -naedGradBInputAdj x lam_lag T := rfl

private lemma frobeniusInner_sum_integral_left {α β ι : Type*} [Fintype α] [Fintype β]
    (s : Finset ι) (T : ι → ℝ) (f : ι → ℝ → α → β → ℝ) (W : Matrix α β ℝ)
    (hf : ∀ i ∈ s, ∀ j k, ContinuousOn (fun t ↦ f i t j k) (uIcc 0 (T i))) :
    frobeniusInner (Matrix.of fun j k ↦ ∑ i ∈ s, ∫ t in (0 : ℝ)..(T i), f i t j k) W =
      ∑ i ∈ s, ∫ t in (0 : ℝ)..(T i), frobeniusInner (Matrix.of fun j k ↦ f i t j k) W := by
  simp only [frobeniusInner_def, Matrix.of_apply, Finset.sum_mul]
  have h1 : ∀ j : α,
      (∑ k : β, ∑ i ∈ s, (∫ t in (0 : ℝ)..(T i), f i t j k) * W j k) =
        ∑ i ∈ s, ∑ k : β, (∫ t in (0 : ℝ)..(T i), f i t j k) * W j k := fun _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hint : ∀ j k, IntervalIntegrable (fun t ↦ f i t j k * W j k) volume 0 (T i) :=
    fun j k ↦ ((hf i hi j k).mul continuousOn_const).intervalIntegrable
  simp_rw [← intervalIntegral.integral_mul_const]
  have hrow : ∀ j : α, (∑ k : β, ∫ t in (0 : ℝ)..(T i), f i t j k * W j k) =
      ∫ t in (0 : ℝ)..(T i), ∑ k : β, f i t j k * W j k :=
    fun j ↦ (intervalIntegral_finset_sum Finset.univ _ 0 (T i) fun k _ ↦ hint j k).2.symm
  simp_rw [hrow]
  exact (intervalIntegral_finset_sum Finset.univ _ 0 (T i) fun j _ ↦
    (intervalIntegral_finset_sum Finset.univ _ 0 (T i) fun k _ ↦ hint j k).1).2.symm

/-- Continuous linear functional representing the joint Fréchet derivative of
`naedODEConstrainedLoss` with respect to $(\beta, B)$ under the `(11b)` adjoint terminal
condition, pairing against `naedGradBetaAdj` and `naedGradBInputAdj`. -/
@[expose] noncomputable def naedLossFDerivBetaBAdj {m n d N : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (h lam : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ) :
    ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ :=
  let toMatBeta := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let toMatB := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let L : ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦
        frobeniusInner (naedGradBetaAdj ξ h lam T) (toMatBeta p.1.toLinearMap) +
          frobeniusInner (naedGradBInputAdj x lam T) (toMatB p.2.toLinearMap)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.toLinearMap_add, map_add,
          frobeniusInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, ContinuousLinearMap.toLinearMap_smul, map_smul,
          frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm, ← Finset.mul_sum]; ring }
  L.toContinuousLinearMap

@[simp, grind =]
theorem naedLossFDerivBetaBAdj_apply {m n d N : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (h lam : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ)
    (δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    naedLossFDerivBetaBAdj ξ h lam x T (δβ, δB) =
      frobeniusInner (naedGradBetaAdj ξ h lam T)
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin m) ℝ).toBasis δβ.toLinearMap) +
        frobeniusInner (naedGradBInputAdj x lam T)
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin m) ℝ).toBasis δB.toLinearMap) := by
  simp [naedLossFDerivBetaBAdj]

/-- Evaluating `naedLossFDerivBetaBAdj` at $(\delta\beta, \delta B)$ equals the adjoint-weighted
integral pairing $\sum_{i \in [N]} \int_0^{T_i} (\langle \lambda_i(t), \delta\beta\,\Xi(h_i(t))
\rangle + \langle \lambda_i(t), \delta B\,x_i(t) \rangle)\,dt$. -/
theorem naedLossFDerivBetaBAdj_apply_eq_integral {m n d N : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ_cont : Continuous (naedDictMap ξ))
    {h lam : Fin N → ℝ → EuclideanSpace ℝ (Fin m)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)} (T : Fin N → ℝ)
    (hh_cont : ∀ i : Fin N, ContinuousOn (h i) (uIcc 0 (T i)))
    (hlam_cont : ∀ i : Fin N, ContinuousOn (lam i) (uIcc 0 (T i)))
    (hx_cont : ∀ i : Fin N, ContinuousOn (x i) (uIcc 0 (T i)))
    (δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    naedLossFDerivBetaBAdj ξ h lam x T (δβ, δB) =
      ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
        (⟪lam i t, δβ (naedDictMap ξ (h i t))⟫ + ⟪lam i t, δB (x i t)⟫) := by
  rw [naedLossFDerivBetaBAdj_apply]
  have h_frob_beta :
      frobeniusInner (naedGradBetaAdj ξ h lam T)
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin m) ℝ).toBasis δβ.toLinearMap) =
        ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i), ⟪lam i t, δβ (naedDictMap ξ (h i t))⟫ := by
    rw [naedGradBetaAdj_def, frobeniusInner_sum_integral_left Finset.univ T
      (fun i t j k ↦ euclideanOuter (lam i t) (naedDictMap ξ (h i t)) j k)]
    · refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
      exact (inner_adjoint_dictMap_eq_frobeniusInner ξ δβ (h i t) (lam i t)).symm
    · intro i _ j k
      exact ((continuous_apply j).comp_continuousOn
        ((PiLp.continuous_ofLp 2 _).comp_continuousOn (hlam_cont i))).mul
        ((continuous_apply k).comp_continuousOn
          ((PiLp.continuous_ofLp 2 _).comp_continuousOn
            (hΞ_cont.comp_continuousOn (hh_cont i))))
  have h_frob_B :
      frobeniusInner (naedGradBInputAdj x lam T)
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin m) ℝ).toBasis δB.toLinearMap) =
        ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i), ⟪lam i t, δB (x i t)⟫ := by
    rw [naedGradBInputAdj_def, frobeniusInner_sum_integral_left Finset.univ T
      (fun i t j k ↦ euclideanOuter (lam i t) (x i t) j k)]
    · refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
      exact (inner_adjoint_input_eq_frobeniusInner δB (x i t) (lam i t)).symm
    · intro i _ j k
      exact ((continuous_apply j).comp_continuousOn
        ((PiLp.continuous_ofLp 2 _).comp_continuousOn (hlam_cont i))).mul
        ((continuous_apply k).comp_continuousOn
          ((PiLp.continuous_ofLp 2 _).comp_continuousOn (hx_cont i)))
  rw [h_frob_beta, h_frob_B, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi1 : IntervalIntegrable (fun t ↦ ⟪lam i t, δβ (naedDictMap ξ (h i t))⟫)
      volume 0 (T i) :=
    ((hlam_cont i).inner
      (δβ.continuous.comp_continuousOn (hΞ_cont.comp_continuousOn (hh_cont i)))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ ⟪lam i t, δB (x i t)⟫) volume 0 (T i) :=
    ((hlam_cont i).inner (δB.continuous.comp_continuousOn (hx_cont i))).intervalIntegrable
  rw [intervalIntegral.integral_add hi1 hi2]

/-- Continuous linear functional representing the joint Fréchet derivative of
`naedODEConstrainedLoss` with respect to $(\beta, B)$ under the Appendix A Lagrangian stationary
terminal condition, pairing against `naedGradBetaLag` and `naedGradBInputLag`. -/
@[expose] noncomputable def naedLossFDerivBetaBLag {m n d N : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (h lam_lag : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ) :
    ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ :=
  -naedLossFDerivBetaBAdj ξ h lam_lag x T

theorem naedLossFDerivBetaBLag_def {m n d N : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (h lam_lag : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ) :
    naedLossFDerivBetaBLag ξ h lam_lag x T = -naedLossFDerivBetaBAdj ξ h lam_lag x T := rfl

@[simp, grind =]
theorem naedLossFDerivBetaBLag_apply {m n d N : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (h lam_lag : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ)
    (δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    naedLossFDerivBetaBLag ξ h lam_lag x T (δβ, δB) =
      frobeniusInner (naedGradBetaLag ξ h lam_lag T)
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin m) ℝ).toBasis δβ.toLinearMap) +
        frobeniusInner (naedGradBInputLag x lam_lag T)
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin m) ℝ).toBasis δB.toLinearMap) := by
  rw [naedLossFDerivBetaBLag_def, neg_apply, naedLossFDerivBetaBAdj_apply,
    naedGradBetaLag_def, naedGradBInputLag_def, frobeniusInner_neg_left,
    frobeniusInner_neg_left, neg_add]

theorem naedLossFDerivBetaBLag_apply_eq_integral {m n d N : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ_cont : Continuous (naedDictMap ξ))
    {h lam_lag : Fin N → ℝ → EuclideanSpace ℝ (Fin m)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)} (T : Fin N → ℝ)
    (hh_cont : ∀ i : Fin N, ContinuousOn (h i) (uIcc 0 (T i)))
    (hlam_cont : ∀ i : Fin N, ContinuousOn (lam_lag i) (uIcc 0 (T i)))
    (hx_cont : ∀ i : Fin N, ContinuousOn (x i) (uIcc 0 (T i)))
    (δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    naedLossFDerivBetaBLag ξ h lam_lag x T (δβ, δB) =
      -∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
        (⟪lam_lag i t, δβ (naedDictMap ξ (h i t))⟫ + ⟪lam_lag i t, δB (x i t)⟫) := by
  simp [naedLossFDerivBetaBLag_def,
    naedLossFDerivBetaBAdj_apply_eq_integral hΞ_cont T hh_cont hlam_cont hx_cont δβ δB]

/-- **Theorem 2.2 Full Fréchet Differentiability under the `(11b)` Adjoint
Terminal Condition**: for any globally Lipschitz $C^1$ dictionary $\Xi$, probability-simplex labels
$\sum_j (y_i)_j = 1$, continuous input signals $x_i$, and horizons $T_i \ge 0$, the joint parameter
map $(\beta', B') \mapsto \mathrm{naedODEConstrainedLoss}\ \xi\ y\ A\ b\ h_0\ x\ T\ \beta'\ B'$ is
Fréchet differentiable at $(\beta, B)$ with Fréchet derivative `naedLossFDerivBetaBAdj ξ h lam x T`.
-/
theorem hasFDerivAt_naedODEConstrainedLoss_of_adjointTerminal {m n d N : ℕ} {Y : Type*}
    [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (hΞ_c1 : ContDiff ℝ 1 (naedDictMap ξ))
    {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ_lip : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    let h := fun i : Fin N ↦ naedTrajectory (naedDictMap ξ) β B h₀ (x i)
    let lam := fun i : Fin N ↦
      naedAdjointTrajectory ξ β (h i) (T i) (naedAdjointTerminal N (y i) A b (h i (T i)))
    HasFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        naedODEConstrainedLoss ξ y A b h₀ x T p.1 p.2)
      (naedLossFDerivBetaBAdj ξ h lam x T) (β, B) := by
  intro h lam
  have hh_cont : ∀ i : Fin N, Continuous (h i) := fun i ↦
    continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_naedTrajectory ξ hL hΞ_lip β B h₀ (hx i) u).continuousAt
  have hlam_sol : ∀ i : Fin N,
      IsNAEDAdjointSolutionOn ξ β (h i) (T i)
        (naedAdjointTerminal N (y i) A b (h i (T i))) (uIcc 0 (T i)) (lam i) := fun i ↦
    isNAEDAdjointSolutionOn_naedAdjointTrajectory hΞ_c1 β (hh_cont i) (T i) _
  have h_sample : ∀ i : Fin N,
      HasFDerivAt
        ((fun w : EuclideanSpace ℝ (Fin m) ↦ (N : ℝ)⁻¹ * naedSampleLoss (y i) (A w + b)) ∘
          fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
              (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
            naedTrajectory (naedDictMap ξ) p.1 p.2 h₀ (x i) (T i))
        ((innerSL ℝ (naedAdjointTerminal N (y i) A b (h i (T i)))).comp
          (naedVariationCLM ξ β (h i) (x i) (T i))) (β, B) := fun i ↦
    HasFDerivAt.comp (β, B)
      (hasFDerivAt_sampleTerm_hT N (y i) A b (h i (T i)) (hy i))
      (hasFDerivAt_naedTrajectory_param hΞ_c1 hL hΞ_lip β B h₀ (hx i) (hT i) ⟨hT i, le_rfl⟩)
  have h_sum := HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦ h_sample i
  have h_fun :
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        ∑ i : Fin N, ((fun w : EuclideanSpace ℝ (Fin m) ↦
          (N : ℝ)⁻¹ * naedSampleLoss (y i) (A w + b)) ∘
            fun q : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
                (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
              naedTrajectory (naedDictMap ξ) q.1 q.2 h₀ (x i) (T i)) p) =
      fun p ↦ naedODEConstrainedLoss ξ y A b h₀ x T p.1 p.2 := by
    ext p; simp [naedODEConstrainedLoss_def, naedLoss_def, Finset.mul_sum]
  rw [h_fun] at h_sum
  refine h_sum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨δβ, δB⟩
  simp only [sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have h_each : ∀ i : Fin N,
      ⟪naedAdjointTerminal N (y i) A b (h i (T i)),
          naedVariationCLM ξ β (h i) (x i) (T i) (δβ, δB)⟫ =
        ∫ t in (0 : ℝ)..(T i),
          (⟪lam i t, δβ (naedDictMap ξ (h i t))⟫ + ⟪lam i t, δB (x i t)⟫) := fun i ↦ by
    rw [naedVariationCLM_apply hΞ_c1 β δβ δB (hh_cont i) (hx i) (T i)]
    refine adjoint_terminal_inner_eq_integral ξ β δβ δB (h i) (x i) (T i) _ (lam i) _
      (hlam_sol i) ?_ (hΞ_c1.continuous.comp (hh_cont i)).continuousOn (hx i).continuousOn
    rw [uIcc_of_le (hT i)]
    exact isNAEDVariationOn_naedVariationTrajectory hΞ_c1 β δβ δB (hh_cont i) (hx i) (T i)
  simp_rw [h_each]
  exact (naedLossFDerivBetaBAdj_apply_eq_integral hΞ_c1.continuous T
    (fun i ↦ (hh_cont i).continuousOn) (fun i ↦ (hlam_sol i).continuousOn)
    (fun i ↦ (hx i).continuousOn) δβ δB).symm

/-- **Theorem 2.2 (, `(10a)`–`(10b)`) Full Fréchet Differentiability under the
Appendix A Lagrangian Terminal Condition**: under the stationary Lagrangian terminal condition
$\lambda_{\mathrm{lag}, i}(T_i) = -\nabla_{h_i(T_i)} J =
+\frac{1}{N} A^t (y_i - \sigma(A h_i(T_i) + b))$, the joint parameter map $(\beta', B') \mapsto
\mathrm{naedODEConstrainedLoss}\ \xi\ y\ A\ b\ h_0\ x\ T\ \beta'\ B'$ is Fréchet differentiable
at $(\beta, B)$ with Fréchet derivative `naedLossFDerivBetaBLag ξ h lam_lag x T`. -/
theorem hasFDerivAt_naedODEConstrainedLoss_of_lagrangianTerminal {m n d N : ℕ} {Y : Type*}
    [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (hΞ_c1 : ContDiff ℝ 1 (naedDictMap ξ))
    {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ_lip : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    let h := fun i : Fin N ↦ naedTrajectory (naedDictMap ξ) β B h₀ (x i)
    let lam_lag := fun i : Fin N ↦
      naedAdjointTrajectory ξ β (h i) (T i) (-naedAdjointTerminal N (y i) A b (h i (T i)))
    HasFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        naedODEConstrainedLoss ξ y A b h₀ x T p.1 p.2)
      (naedLossFDerivBetaBLag ξ h lam_lag x T) (β, B) := by
  intro h lam_lag
  let lam := fun i : Fin N ↦
    naedAdjointTrajectory ξ β (h i) (T i) (naedAdjointTerminal N (y i) A b (h i (T i)))
  have hfd := hasFDerivAt_naedODEConstrainedLoss_of_adjointTerminal
    ξ hΞ_c1 hL hΞ_lip y hy A b h₀ x hx T hT β B
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨δβ, δB⟩
  have hlam_rel : ∀ i : Fin N, ∀ t : ℝ, lam_lag i t = -lam i t := fun i t ↦
    naedAdjointTrajectory_neg_terminal ξ β (h i) (T i) _ t
  rw [naedLossFDerivBetaBAdj_apply, naedLossFDerivBetaBLag_apply]
  have h_beta_eq : naedGradBetaLag ξ h lam_lag T = naedGradBetaAdj ξ h lam T := by
    ext j k; simp_rw [naedGradBetaLag_def, Matrix.neg_apply, naedGradBetaAdj_def, Matrix.of_apply,
      hlam_rel, euclideanOuter_apply, PiLp.neg_apply, neg_mul, intervalIntegral.integral_neg,
      Finset.sum_neg_distrib, neg_neg]
  have h_B_eq : naedGradBInputLag x lam_lag T = naedGradBInputAdj x lam T := by
    ext j k; simp_rw [naedGradBInputLag_def, Matrix.neg_apply, naedGradBInputAdj_def,
      Matrix.of_apply, hlam_rel, euclideanOuter_apply, PiLp.neg_apply, neg_mul,
      intervalIntegral.integral_neg, Finset.sum_neg_distrib, neg_neg]
  rw [h_beta_eq, h_B_eq]

/-- **Theorem 2.2 under the `(11b)` Adjoint Terminal Condition**: for any
globally Lipschitz $C^1$ dictionary $\Xi$, probability-simplex labels $\sum_j (y_i)_j = 1$,
continuous input signals $x_i$, and horizons $T_i \ge 0$, the directional derivative of the true
ODE-constrained loss `naedODEConstrainedLoss` at $(\beta, B)$ along $(\delta\beta, \delta B)$
equals $+\sum_{i \in [N]} \int_0^{T_i} (\langle \lambda_i(t), \delta\beta\,\Xi(h_i(t)) \rangle +
\langle \lambda_i(t), \delta B\,x_i(t) \rangle)\,dt$, coinciding with the Frobenius inner product
pairing against `naedGradBetaAdj` and `naedGradBInputAdj`. -/
theorem naed_directionalDeriv_loss_of_adjointTerminal {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (hΞ_c1 : ContDiff ℝ 1 (naedDictMap ξ))
    {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ_lip : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    let h := fun i : Fin N ↦ naedTrajectory (naedDictMap ξ) β B h₀ (x i)
    let lam := fun i : Fin N ↦
      naedAdjointTrajectory ξ β (h i) (T i) (naedAdjointTerminal N (y i) A b (h i (T i)))
    let toMatBeta := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    let toMatB := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    HasDerivAt
        (fun s : ℝ ↦ naedODEConstrainedLoss ξ y A b h₀ x T (β + s • δβ) (B + s • δB))
        (∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
          (⟪lam i t, δβ (naedDictMap ξ (h i t))⟫ + ⟪lam i t, δB (x i t)⟫)) 0 ∧
      (∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
          (⟪lam i t, δβ (naedDictMap ξ (h i t))⟫ + ⟪lam i t, δB (x i t)⟫)) =
        frobeniusInner (naedGradBetaAdj ξ h lam T) (toMatBeta δβ.toLinearMap) +
          frobeniusInner (naedGradBInputAdj x lam T) (toMatB δB.toLinearMap) := by
  intro h lam toMatBeta toMatB
  have hh_cont : ∀ i : Fin N, Continuous (h i) := fun i ↦
    continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_naedTrajectory ξ hL hΞ_lip β B h₀ (hx i) u).continuousAt
  have hlam_sol : ∀ i : Fin N,
      IsNAEDAdjointSolutionOn ξ β (h i) (T i)
        (naedAdjointTerminal N (y i) A b (h i (T i))) (uIcc 0 (T i)) (lam i) := fun i ↦
    isNAEDAdjointSolutionOn_naedAdjointTrajectory hΞ_c1 β (hh_cont i) (T i) _
  have h_eq :
      naedLossFDerivBetaBAdj ξ h lam x T (δβ, δB) =
        ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
          (⟪lam i t, δβ (naedDictMap ξ (h i t))⟫ + ⟪lam i t, δB (x i t)⟫) :=
    naedLossFDerivBetaBAdj_apply_eq_integral hΞ_c1.continuous T (fun i ↦ (hh_cont i).continuousOn)
      (fun i ↦ (hlam_sol i).continuousOn) (fun i ↦ (hx i).continuousOn) δβ δB
  have hfd : HasFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        naedODEConstrainedLoss ξ y A b h₀ x T p.1 p.2)
      (naedLossFDerivBetaBAdj ξ h lam x T) ((fun s : ℝ ↦ (β + s • δβ, B + s • δB)) 0) := by
    simpa only [zero_smul, add_zero] using
      hasFDerivAt_naedODEConstrainedLoss_of_adjointTerminal
        ξ hΞ_c1 hL hΞ_lip y hy A b h₀ x hx T hT β B
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, h_eq] using
      hfd.comp_hasDerivAt 0 (hasDerivAt_prod_linear_param β δβ B δB)
  · rw [← h_eq, naedLossFDerivBetaBAdj_apply]

/-- **Theorem 2.2 (, `(10a)`–`(10b)`) under the Appendix A Lagrangian Terminal
Condition**: under the stationary Lagrangian terminal condition
$\lambda_{\mathrm{lag}, i}(T_i) = -\nabla_{h_i(T_i)} J =
+\frac{1}{N} A^t (y_i - \sigma(A h_i(T_i) + b))$, the directional derivative of
`naedODEConstrainedLoss` equals $-\sum_{i \in [N]} \int_0^{T_i}
(\langle \lambda_{\mathrm{lag}, i}(t), \delta\beta\,\Xi(h_i(t)) \rangle +
\langle \lambda_{\mathrm{lag}, i}(t), \delta B\,x_i(t) \rangle)\,dt$, matching `(10a)`–`(10b)`
via `naedGradBetaLag` and `naedGradBInputLag`. -/
theorem naed_directionalDeriv_loss_of_lagrangianTerminal {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (hΞ_c1 : ContDiff ℝ 1 (naedDictMap ξ))
    {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ_lip : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    let h := fun i : Fin N ↦ naedTrajectory (naedDictMap ξ) β B h₀ (x i)
    let lam_lag := fun i : Fin N ↦
      naedAdjointTrajectory ξ β (h i) (T i) (-naedAdjointTerminal N (y i) A b (h i (T i)))
    let toMatBeta := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    let toMatB := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    HasDerivAt
        (fun s : ℝ ↦ naedODEConstrainedLoss ξ y A b h₀ x T (β + s • δβ) (B + s • δB))
        (- ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
          (⟪lam_lag i t, δβ (naedDictMap ξ (h i t))⟫ + ⟪lam_lag i t, δB (x i t)⟫)) 0 ∧
      (- ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
          (⟪lam_lag i t, δβ (naedDictMap ξ (h i t))⟫ + ⟪lam_lag i t, δB (x i t)⟫)) =
        frobeniusInner (naedGradBetaLag ξ h lam_lag T) (toMatBeta δβ.toLinearMap) +
          frobeniusInner (naedGradBInputLag x lam_lag T) (toMatB δB.toLinearMap) := by
  intro h lam_lag toMatBeta toMatB
  let lam := fun i : Fin N ↦
    naedAdjointTrajectory ξ β (h i) (T i) (naedAdjointTerminal N (y i) A b (h i (T i)))
  obtain ⟨h_deriv, h_frob⟩ := naed_directionalDeriv_loss_of_adjointTerminal
    ξ hΞ_c1 hL hΞ_lip y hy A b h₀ x hx T hT β δβ B δB
  have hlam_rel : ∀ i : Fin N, ∀ t : ℝ, lam_lag i t = -lam i t := fun i t ↦
    naedAdjointTrajectory_neg_terminal ξ β (h i) (T i) _ t
  have h_sum_eq :
      (- ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
        (⟪lam_lag i t, δβ (naedDictMap ξ (h i t))⟫ + ⟪lam_lag i t, δB (x i t)⟫)) =
      ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
        (⟪lam i t, δβ (naedDictMap ξ (h i t))⟫ + ⟪lam i t, δB (x i t)⟫) := by
    simp_rw [hlam_rel, inner_neg_left, ← neg_add, intervalIntegral.integral_neg,
      Finset.sum_neg_distrib, neg_neg]
  have h_beta_eq : naedGradBetaLag ξ h lam_lag T = naedGradBetaAdj ξ h lam T := by
    ext j k; simp_rw [naedGradBetaLag_def, Matrix.neg_apply, naedGradBetaAdj_def, Matrix.of_apply,
      hlam_rel, euclideanOuter_apply, PiLp.neg_apply, neg_mul, intervalIntegral.integral_neg,
      Finset.sum_neg_distrib, neg_neg]
  have h_B_eq : naedGradBInputLag x lam_lag T = naedGradBInputAdj x lam T := by
    ext j k; simp_rw [naedGradBInputLag_def, Matrix.neg_apply, naedGradBInputAdj_def,
      Matrix.of_apply, hlam_rel, euclideanOuter_apply, PiLp.neg_apply, neg_mul,
      intervalIntegral.integral_neg, Finset.sum_neg_distrib, neg_neg]
  rw [h_sum_eq, h_beta_eq, h_B_eq]; exact ⟨h_deriv, h_frob⟩

/-! ### Section 5: Intended-Domain Joint Non-Vacuity Witness (2D Fourier Dictionary) -/

private lemma contDiff_univariateFourier (L : ℝ) (mode : ℕ) :
    ContDiff ℝ ⊤ (univariateFourier L mode) := by
  rw [show univariateFourier L mode = fun u ↦ if mode = 0 then 1
      else if mode % 2 = 1 then Real.cos (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L)
      else Real.sin (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L)
    from funext (univariateFourier_def L mode)]
  split_ifs
  · exact contDiff_const
  · exact Real.contDiff_cos.comp (by fun_prop)
  · exact Real.contDiff_sin.comp (by fun_prop)

private lemma contDiff_fourierDictElem {m : ℕ} (L : ℝ) (modes : Fin m → ℕ) :
    ContDiff ℝ ⊤ (fourierDictElem L modes) := by
  rw [show fourierDictElem L modes = fun h ↦ ∏ i : Fin m, univariateFourier L (modes i) (h.ofLp i)
    from funext (fourierDictElem_def L modes)]
  refine contDiff_prod fun i _ ↦ (contDiff_univariateFourier L (modes i)).comp ?_
  exact (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin m ↦ ℝ) i).contDiff

private lemma contDiff_naedDictMap {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hξ : ∀ j : Fin d, ContDiff ℝ ⊤ (ξ j)) :
    ContDiff ℝ 1 (naedDictMap ξ) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr hξ)).of_le le_top

/-- **Intended-domain joint non-vacuity witness for Theorem 2.2**: on the
9-element 2D Fourier dictionary ($m = 2, L = 10, K = 1, d = 9$) with nonzero coupling $\beta$,
nonzero input matrix $B$, nonzero readout $A$, and nonzero forcing $x_0$, both the `(11b)`
adjoint gradient identity (`naed_directionalDeriv_loss_of_adjointTerminal`) and `(10a)`–`(10b)`
Lagrangian gradient identity (`naed_directionalDeriv_loss_of_lagrangianTerminal`) hold
unconditionally on `naedODEConstrainedLoss`. -/
theorem naed_adjoint_gradient_intended_domain_witness :
    let ξ : Fin 9 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun j h ↦ fourierDictElem 10 ![j.val / 3, j.val % 3] h
    let L_Ξ : ℝ := 6 * Real.pi / 5
    let β : EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(EuclideanSpace.proj (1 : Fin 9) : EuclideanSpace ℝ (Fin 9) →L[ℝ] ℝ),
            (EuclideanSpace.proj (2 : Fin 9) : EuclideanSpace ℝ (Fin 9) →L[ℝ] ℝ)])
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let h₀ : EuclideanSpace ℝ (Fin 2) := 0
    let y : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let x : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ t ↦ WithLp.toLp 2 ![Real.sin t, Real.cos t]
    let T : Fin 1 → ℝ := fun _ ↦ 1
    let h := fun i : Fin 1 ↦ naedTrajectory (naedDictMap ξ) β B h₀ (x i)
    let lam := fun i : Fin 1 ↦
      naedAdjointTrajectory ξ β (h i) (T i) (naedAdjointTerminal 1 (y i) A b (h i (T i)))
    let toMatBeta := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 9) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let toMatB := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    β ≠ 0 ∧ B ≠ 0 ∧ A ≠ 0 ∧ x 0 ≠ 0 ∧
      ContDiff ℝ 1 (naedDictMap ξ) ∧ 0 < L_Ξ ∧
      (∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖) ∧
      HasDerivAt
        (fun s : ℝ ↦ naedODEConstrainedLoss ξ y A b h₀ x T (β + s • β) (B + s • B))
        (frobeniusInner (naedGradBetaAdj ξ h lam T) (toMatBeta β.toLinearMap) +
          frobeniusInner (naedGradBInputAdj x lam T) (toMatB B.toLinearMap)) 0 := by
  intro ξ L_Ξ β B A b h₀ y x T h lam toMatBeta toMatB
  have hβ_ne : β ≠ 0 := fun hzero ↦ by
    have h0 := congrArg
      (fun M : EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        M (WithLp.toLp 2 fun j : Fin 9 ↦ if j = 1 then (1 : ℝ) else 0) 0) hzero
    simp [β] at h0
  have hv_ne : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun hzero ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero; simp at h0
  have hB_ne : B ≠ 0 := fun hzero ↦
    hv_ne (congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      M (WithLp.toLp 2 ![1, 0])) hzero)
  have hx0_ne : x 0 ≠ 0 := fun hzero ↦ by
    have h0 := congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 2) ↦ f 0 1) hzero; simp [x] at h0
  have hΞ_c1 : ContDiff ℝ 1 (naedDictMap ξ) :=
    contDiff_naedDictMap fun j ↦ contDiff_fourierDictElem 10 ![j.val / 3, j.val % 3]
  have hLΞ_pos : 0 < L_Ξ := by dsimp [L_Ξ]; positivity
  have hΞ_lip : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖ :=
    norm_naedDictMap_fourierM2K1_sub_le
  have hy_sum : ∀ i : Fin 1, ∑ j : Fin 2, y i j = 1 := fun _ ↦ by simp [y, Fin.sum_univ_two]
  have hx_cont : ∀ i : Fin 1, Continuous (x i) := fun _ ↦ by
    dsimp [x]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simpa using (by fun_prop : Continuous fun t : ℝ ↦ Real.sin t)
    · simpa using (by fun_prop : Continuous fun t : ℝ ↦ Real.cos t)
  obtain ⟨h_deriv, h_frob⟩ := naed_directionalDeriv_loss_of_adjointTerminal
    ξ hΞ_c1 hLΞ_pos.le hΞ_lip y hy_sum A b h₀ x hx_cont T (fun _ ↦ zero_le_one) β β B B
  rw [h_frob] at h_deriv
  exact ⟨hβ_ne, hB_ne, hB_ne, hx0_ne, hΞ_c1, hLΞ_pos, hΞ_lip, h_deriv⟩

end Papers.arxiv_2011_11096
