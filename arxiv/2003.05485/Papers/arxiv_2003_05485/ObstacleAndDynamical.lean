module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, Salvatore Iacono, "A
   Non-Iterative Transformation Method for a Class of Free Boundary Value Problems Governed by
   ODEs", arXiv:2003.05485 (v1), https://arxiv.org/abs/2003.05485. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2003_05485.TransformationMethod

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Section 4: Nonlinear Dynamical Free BVPs (Meyer and Na)

This module formalizes Section 4 (including the exact benchmarks underlying Table 2) of Riccardo
Fazio and Salvatore Iacono, *"A Non-Iterative Transformation Method for a Class of Free Boundary
Value Problems Governed by ODEs"* (`arXiv:2003.05485v1`), under standard Lean axioms.

We instantiate `IsSecondOrderFreeBVPSol` from `Papers.arxiv_2003_05485.TransformationMethod` on
both nonlinear dynamical free boundary problems studied in Section 4:

1. **Meyer's nonlinear dynamical free BVP**:
   $$\frac{\mathrm{d}^2 u}{\mathrm{d}x^2} = -1 - u - \left(\frac{\mathrm{d}u}{\mathrm{d}x}\right)^2,
     \qquad u(0) = 0, \qquad u(s) = 1, \qquad \frac{\mathrm{d}u}{\mathrm{d}x}(s) = 0.$$
   Using the integrating-factor invariant $E(u, v) = e^{2 u}(v^2 + u + \tfrac{1}{2})$ and the
   autonomous compact-exit theorem on the backward phase flow, we prove global existence and
   uniqueness of $(s, u)$, prove that the missing initial velocity equals
   $+\sqrt{\tfrac{3}{2} e^2 - \tfrac{1}{2}} \approx 3.2532421$, and establish tight analytic bounds
   on $s$ ($0.5 < s < 1 < 1.3$).
2. **Na's exponential-force free BVP and countably infinite multiplicity**:
   $$\frac{\mathrm{d}^2 u}{\mathrm{d}x^2} = -u e^{-u}, \qquad
     u(0) = 0, \qquad u(s) = 1, \qquad \frac{\mathrm{d}u}{\mathrm{d}x}(s) = 0.$$
   Via conservation of mechanical energy $\tfrac{1}{2} v^2 + (1 - (u + 1)e^{-u})$, compact trapping
   of the global backward trajectory in $[-1, 1] \times [-2, 2]$, and phase-plane oscillation, we
   prove that every solution has initial slope $\pm\sqrt{2 - 4 e^{-1}} \approx \pm 0.726967837$ and
   that the set of free boundaries admitting a solution is countably infinite, realized by a
   strictly increasing sequence $s_k > 0$ alternating between positive and negative initial slopes.

## Main declarations

* **Meyer's dynamical free BVP**:
  `meyerDynamicalOmega`, `contDiff_meyerDynamicalOmega`, `locallyLipschitz_meyerDynamicalOmega`,
  `meyerEnergy`, `meyerVelocitySq`, `meyerEnergy_conserved`, `meyerInitVelocity`,
  `meyerDynamical_initSlope_sq`, `meyerDynamical_initSlope_eq`, `meyerInitVelocity_bounds`,
  `isSecondOrderFreeBVPSol_meyerDynamical_unique`, `exists_isSecondOrderFreeBVPSol_meyerDynamical`,
  `existsUnique_isSecondOrderFreeBVPSol_meyerDynamical`, `meyerDynamical_freeBoundary_bounds`.
* **Na's exponential-force free BVP**:
  `naExponentialOmega`, `contDiff_naExponentialOmega`, `locallyLipschitz_naExponentialOmega`,
  `naPotential`, `hasDerivAt_naPotential`, `naMechanicalEnergy`, `naMechanicalEnergy_conserved`,
  `naInitSpeed`, `naExponential_initSlope_eq_or_neg`, `naInitSpeed_bounds`,
  `naInitSpeed_paper_approx`, `exists_strictMono_isSecondOrderFreeBVPSol_naExponential`,
  `naExponentialFreeBoundarySet`, `countable_and_infinite_naExponential_freeBoundaries`.

## Source correspondence

* `FazioNTMFree2019.tex`, Section 4 (lines 218–250) and `TAB2.tex`:
  * `\label{eq:free:dyn}` and `\label{Fazio:Iacono:tb3}` (`TAB2.tex`): `meyerDynamicalOmega`,
    `meyerEnergy`, `meyerEnergy_conserved`, `meyerDynamical_initSlope_eq`,
    `meyerInitVelocity_bounds`, `existsUnique_isSecondOrderFreeBVPSol_meyerDynamical`,
    `meyerDynamical_freeBoundary_bounds`.
  * Lines 245–250 (Na's exponential-force problem): `naExponentialOmega`, `naPotential`,
    `naMechanicalEnergy`, `naMechanicalEnergy_conserved`, `naInitSpeed`,
    `naExponential_initSlope_eq_or_neg`, `naInitSpeed_paper_approx`,
    `exists_strictMono_isSecondOrderFreeBVPSol_naExponential`,
    `countable_and_infinite_naExponential_freeBoundaries`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Interval NNReal Topology

namespace Papers.arxiv_2003_05485

private lemma eq_of_continuousOn_hasDerivAt_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f x = f y := by
  wlog hle : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (hf_cont.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz ↦ hf_deriv z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩)
    have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiv_zero : (f y - f x) / (y - x) = 0 := hslope.symm
    linarith [(div_eq_zero_iff.mp hdiv_zero).resolve_right hsub_ne]

/-! ## 1. Meyer's Nonlinear Dynamical Free BVP -/

/-- Nonlinear force right-hand side $\Omega(u, v) = -1 - u - v^2$ governing a unit-mass particle
moving against position-dependent restoring force and quadratic drag. -/
def meyerDynamicalOmega (u v : ℝ) : ℝ :=
  -1 - u - v ^ 2

/-- Defining equation for `meyerDynamicalOmega`. -/
theorem meyerDynamicalOmega_def (u v : ℝ) :
    meyerDynamicalOmega u v = -1 - u - v ^ 2 :=
  rfl

@[simp, grind =]
lemma meyerDynamicalOmega_apply (u v : ℝ) :
    meyerDynamicalOmega u v = -1 - u - v ^ 2 :=
  rfl

/-- `Function.uncurry meyerDynamicalOmega` is $C^n$ smooth of every order $n$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_meyerDynamicalOmega {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry meyerDynamicalOmega) :=
  (contDiff_const.sub contDiff_fst).sub (contDiff_snd.pow 2)

/-- `Function.uncurry meyerDynamicalOmega` is locally Lipschitz on $\mathbb{R} \times \mathbb{R}$.
-/
theorem locallyLipschitz_meyerDynamicalOmega :
    LocallyLipschitz (Function.uncurry meyerDynamicalOmega) :=
  (contDiff_meyerDynamicalOmega (n := 1)).locallyLipschitz

private lemma exists_lipschitzOnWith_meyerDynamicalOmega :
    ∀ p : ℝ × ℝ, ∃ r > 0, ∃ K,
      LipschitzOnWith K (Function.uncurry meyerDynamicalOmega) (Metric.ball p r) :=
  locallyLipschitz_uncurry_iff.mp locallyLipschitz_meyerDynamicalOmega

/-- Integrating-factor energy invariant
$E(u, v) = e^{2 u}\bigl(v^2 + u + \tfrac{1}{2}\bigr)$ conserved along trajectories of
$u'' = -1 - u - (u')^2$. -/
noncomputable def meyerEnergy (u v : ℝ) : ℝ :=
  Real.exp (2 * u) * (v ^ 2 + u + 1 / 2)

/-- Defining equation for `meyerEnergy`. -/
theorem meyerEnergy_def (u v : ℝ) :
    meyerEnergy u v = Real.exp (2 * u) * (v ^ 2 + u + 1 / 2) :=
  rfl

@[simp, grind =]
lemma meyerEnergy_apply (u v : ℝ) :
    meyerEnergy u v = Real.exp (2 * u) * (v ^ 2 + u + 1 / 2) :=
  rfl

/-- Reduced squared-velocity curve
$g(u) = \tfrac{3}{2} e^{2(1 - u)} - u - \tfrac{1}{2}$ along the terminal energy level
$E(1, 0) = \tfrac{3}{2} e^2$ of Meyer's dynamical problem. -/
noncomputable def meyerVelocitySq (u : ℝ) : ℝ :=
  (3 / 2) * Real.exp (2 * (1 - u)) - u - 1 / 2

/-- Defining equation for `meyerVelocitySq`. -/
theorem meyerVelocitySq_def (u : ℝ) :
    meyerVelocitySq u = (3 / 2) * Real.exp (2 * (1 - u)) - u - 1 / 2 :=
  rfl

@[simp, grind =]
lemma meyerVelocitySq_apply (u : ℝ) :
    meyerVelocitySq u = (3 / 2) * Real.exp (2 * (1 - u)) - u - 1 / 2 :=
  rfl

private lemma meyerVelocitySq_eq_iff {u v : ℝ} :
    meyerEnergy u v = meyerEnergy 1 0 ↔ v ^ 2 = meyerVelocitySq u := by
  rw [meyerEnergy_apply, meyerEnergy_apply, meyerVelocitySq_apply]
  have hexp_pos : 0 < Real.exp (2 * u) := Real.exp_pos (2 * u)
  have hexp_split : Real.exp (2 * (1 - u)) * Real.exp (2 * u) = Real.exp (2 * 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · intro h
    apply mul_right_cancel₀ hexp_pos.ne'
    calc v ^ 2 * Real.exp (2 * u)
        = Real.exp (2 * u) * (v ^ 2 + u + 1 / 2) - (u + 1 / 2) * Real.exp (2 * u) := by ring
      _ = Real.exp (2 * 1) * (0 ^ 2 + 1 + 1 / 2) - (u + 1 / 2) * Real.exp (2 * u) := by rw [h]
      _ = ((3 / 2) * Real.exp (2 * (1 - u)) - u - 1 / 2) * Real.exp (2 * u) := by
          rw [← hexp_split]; ring
  · intro h
    rw [h]
    calc Real.exp (2 * u) * ((3 / 2) * Real.exp (2 * (1 - u)) - u - 1 / 2 + u + 1 / 2)
        = (3 / 2) * (Real.exp (2 * (1 - u)) * Real.exp (2 * u)) := by ring
      _ = Real.exp (2 * 1) * (0 ^ 2 + 1 + 1 / 2) := by rw [hexp_split]; ring

private lemma strictAnti_meyerVelocitySq : StrictAnti meyerVelocitySq := by
  refine strictAnti_of_deriv_neg fun u ↦ ?_
  have hlin : HasDerivAt (fun z : ℝ ↦ 2 * (1 - z)) (-2) u := by
    simpa using ((hasDerivAt_id u).const_sub 1).const_mul 2
  have hd : HasDerivAt meyerVelocitySq ((3 / 2) * (Real.exp (2 * (1 - u)) * (-2)) - 1) u := by
    rw [funext meyerVelocitySq_apply]
    exact ((hlin.exp.const_mul (3 / 2)).sub (hasDerivAt_id u)).sub_const (1 / 2)
  rw [hd.deriv]
  linarith [Real.exp_pos (2 * (1 - u))]

private lemma meyerVelocitySq_one : meyerVelocitySq 1 = 0 := by
  simp [meyerVelocitySq_apply]
  ring

private lemma meyerVelocitySq_pos_of_lt_one {u : ℝ} (hu : u < 1) : 0 < meyerVelocitySq u := by
  rw [← meyerVelocitySq_one]
  exact strictAnti_meyerVelocitySq hu

/-- **Conservation of `meyerEnergy`** along any solution of `IsRightFreeBoundaryODESol` for
`meyerDynamicalOmega`. -/
theorem meyerEnergy_conserved {B C a b : ℝ} {u : ℝ → ℝ}
    (h : IsRightFreeBoundaryODESol meyerDynamicalOmega B C a b u) :
    ∀ x ∈ Icc a b, meyerEnergy (u x) (derivWithin u (Icc a b) x) = meyerEnergy B C := by
  let f : ℝ → ℝ := fun x ↦ meyerEnergy (u x) (derivWithin u (Icc a b) x)
  have hf_cont : ContinuousOn f (Icc a b) := by
    have hE_cont : Continuous (Function.uncurry meyerEnergy) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (((continuous_snd.pow 2).add continuous_fst).add continuous_const)
    exact hE_cont.comp_continuousOn (h.continuousOn.prodMk h.continuousOn_derivWithin)
  have hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x := by
    intro x hx
    let g : ℝ → ℝ := fun y ↦ meyerEnergy (u y) (deriv u y)
    have hfg : f =ᶠ[𝓝 x] g :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
        simp only [f, g, derivWithin_Icc_eq_deriv_of_mem_Ioo u hy]
    have hu_d := h.hasDerivAt hx
    have hv_d := h.hasDerivAt_deriv hx
    have hexp_d : HasDerivAt (fun y ↦ Real.exp (2 * u y))
        (Real.exp (2 * u x) * (2 * deriv u x)) x :=
      (hu_d.const_mul 2).exp
    have hquad_d : HasDerivAt (fun y ↦ deriv u y ^ 2 + u y + 1 / 2)
        (2 * deriv u x * meyerDynamicalOmega (u x) (deriv u x) + deriv u x) x := by
      have hsq : HasDerivAt (fun y ↦ deriv u y ^ 2)
          (2 * deriv u x * meyerDynamicalOmega (u x) (deriv u x)) x :=
        (hv_d.fun_pow 2).congr_deriv (by ring)
      exact (hsq.add hu_d).add_const (1 / 2)
    have hg_d := hexp_d.mul hquad_d
    have hzero : Real.exp (2 * u x) * (2 * deriv u x) * (deriv u x ^ 2 + u x + 1 / 2) +
        Real.exp (2 * u x) *
          (2 * deriv u x * meyerDynamicalOmega (u x) (deriv u x) + deriv u x) = 0 := by
      rw [meyerDynamicalOmega_apply]
      ring
    rw [hzero] at hg_d
    exact hg_d.congr_of_eventuallyEq hfg
  intro x hx
  have heq := eq_of_continuousOn_hasDerivAt_zero hf_cont hf_deriv hx ⟨h.lt.le, le_rfl⟩
  simpa [f, h.eval_right, h.derivWithin_right] using heq

/-- Conservation of `meyerEnergy` along any local forward trajectory of
`backwardPhaseField meyerDynamicalOmega` starting at `(1, 0)`. -/
private lemma meyerEnergy_backward_conserved {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol (backwardPhaseField meyerDynamicalOmega) univ (1, 0) T γ) :
    ∀ t ∈ Icc 0 T, (γ t).2 ^ 2 = meyerVelocitySq (γ t).1 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hγ.apply_zero, meyerVelocitySq_one]
    norm_num
  · have hγ_t : ODE.IsLocalForwardODESol (backwardPhaseField meyerDynamicalOmega) univ
        (1, -(0 : ℝ)) t γ := by
      simpa only [neg_zero] using hγ.restrict_Icc ht_pos.le ht.2
    have hsol := isRightFreeBoundaryODESol_of_isLocalForwardODESol_backward (sStar := t)
      hγ_t ht_pos
    have hcons := meyerEnergy_conserved hsol 0 ⟨by linarith, ht_pos.le⟩
    have hd0 := derivWithin_of_isLocalForwardODESol_backward (sStar := t)
      hγ_t ht_pos (xStar := 0) ⟨by linarith, ht_pos.le⟩
    rw [sub_zero] at hd0 hcons
    rw [hd0] at hcons
    have hsq := meyerVelocitySq_eq_iff.mp hcons
    simpa [neg_sq] using hsq

/-- Exact missing initial velocity $v_0 = \sqrt{\tfrac{3}{2} e^2 - \tfrac{1}{2}}$ for Meyer's
dynamical free BVP. -/
noncomputable def meyerInitVelocity : ℝ :=
  Real.sqrt ((3 / 2) * Real.exp 2 - 1 / 2)

/-- Defining equation for `meyerInitVelocity`. -/
theorem meyerInitVelocity_def :
    meyerInitVelocity = Real.sqrt ((3 / 2) * Real.exp 2 - 1 / 2) :=
  rfl

/-- Positivity of $\tfrac{3}{2} e^2 - \tfrac{1}{2}$. -/
theorem meyerInitVelocity_radicand_pos : 0 < (3 / 2 : ℝ) * Real.exp 2 - 1 / 2 := by
  have he2 : 4 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
    nlinarith [Real.exp_one_gt_two]
  linarith

/-- Positivity of `meyerInitVelocity`. -/
theorem meyerInitVelocity_pos : 0 < meyerInitVelocity :=
  Real.sqrt_pos.mpr meyerInitVelocity_radicand_pos

/-- Squared initial velocity identity $u'(0)^2 = \tfrac{3}{2} e^2 - \tfrac{1}{2}$ for every
solution $(s, u)$ of Meyer's dynamical free BVP. -/
theorem meyerDynamical_initSlope_sq {s : ℝ} {u : ℝ → ℝ}
    (hsol : IsSecondOrderFreeBVPSol meyerDynamicalOmega 1 0 0 1 0 s u) :
    (derivWithin u (Icc 0 s) 0) ^ 2 = (3 / 2) * Real.exp 2 - 1 / 2 := by
  have hcons := meyerEnergy_conserved hsol.to_isRightFreeBoundaryODESol 0 ⟨le_rfl, hsol.pos.le⟩
  have hu0 : u 0 = 0 := by simpa [leftBoundaryEval_apply] using hsol.left_boundary
  rw [hu0] at hcons
  have hsq := meyerVelocitySq_eq_iff.mp hcons
  rw [meyerVelocitySq_apply] at hsq
  linarith [hsq]

/-- Helper: at a first hitting time `sInf (Icc a b ∩ {t | c ≤ f t})` strictly inside `(a, b]`, a
continuous function `f` takes value `≤ c` (hence `= c`). -/
private lemma csInf_inter_Ici_eq {a b c : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {t_in : ℝ} (ht_in : t_in ∈ Icc a b) (hge : c ≤ f t_in)
    (ha : f a < c) :
    let Z := Icc a b ∩ f ⁻¹' Ici c
    sInf Z ∈ Ioc a b ∧ f (sInf Z) = c ∧ ∀ t ∈ Ico a (sInf Z), f t < c := by
  intro Z
  have hZ_ne : Z.Nonempty := ⟨t_in, ht_in, hge⟩
  have hZ_closed : IsClosed Z := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hZ_bdd : BddBelow Z := ⟨a, fun _ ht ↦ ht.1.1⟩
  have hm : sInf Z ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hgt_a : a < sInf Z :=
    lt_of_le_of_ne hm.1.1 (fun heq ↦ ha.not_ge (heq ▸ hm.2))
  have hbefore : ∀ t ∈ Ico a (sInf Z), f t < c := fun t ht ↦ by
    by_contra hnot
    exact ht.2.not_ge (csInf_le hZ_bdd ⟨⟨ht.1, ht.2.le.trans hm.1.2⟩, not_lt.mp hnot⟩)
  have heq_c : f (sInf Z) = c := by
    apply le_antisymm _ hm.2
    by_contra hgt_c
    push Not at hgt_c
    have hev : f ⁻¹' Ioi c ∈ 𝓝[Icc a b] (sInf Z) := hf (sInf Z) hm.1 (Ioi_mem_nhds hgt_c)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let τ := max a (sInf Z - r / 2)
    have hτ_lt : τ < sInf Z := max_lt hgt_a (by linarith)
    have hτ_Icc : τ ∈ Icc a b := ⟨le_max_left _ _, hτ_lt.le.trans hm.1.2⟩
    have hτ_ball : τ ∈ Metric.ball (sInf Z) r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ_lt)]
      have : sInf Z - r / 2 ≤ τ := le_max_right _ _
      linarith
    exact hτ_lt.not_ge (csInf_le hZ_bdd ⟨hτ_Icc, (hsub ⟨hτ_ball, hτ_Icc⟩).le⟩)
  exact ⟨⟨hgt_a, hm.1.2⟩, heq_c, hbefore⟩

/-- Helper lemma: along any local forward solution $\gamma$ of
`backwardPhaseField meyerDynamicalOmega` starting at `(1, 0)` on `[0, T]` ($T > 0$), `(γ t).2 < 0`
for all $t \in (0, T]$ and `t ↦ (γ t).1` is strictly decreasing on `[0, T]`. -/
private lemma meyer_backward_strictAnti {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hT : 0 < T)
    (hγ : ODE.IsLocalForwardODESol (backwardPhaseField meyerDynamicalOmega) univ (1, 0) T γ) :
    (∀ t ∈ Ioc 0 T, (γ t).2 < 0) ∧ StrictAntiOn (fun t ↦ (γ t).1) (Icc 0 T) := by
  have hy2_deriv0 : HasDerivWithinAt (fun t ↦ (γ t).2) (-2) (Icc 0 T) 0 := by
    have hd : HasDerivWithinAt (fun t ↦ (γ t).2)
        ((backwardPhaseField meyerDynamicalOmega (γ 0)).2) (Icc 0 T) 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
        (hγ.hasDerivWithinAt ⟨le_rfl, hT.le⟩)
    have hval : (backwardPhaseField meyerDynamicalOmega (γ 0)).2 = -2 := by
      rw [hγ.apply_zero, backwardPhaseField_apply, meyerDynamicalOmega_apply]
      norm_num
    exact hd.congr_deriv hval
  have hsmall_neg : ∃ δ ∈ Ioo 0 T, ∀ t ∈ Ioo 0 δ, (γ t).2 < 0 := by
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hy2_deriv0
    have hev : slope (fun t ↦ (γ t).2) 0 ⁻¹' Iio (-1) ∈ 𝓝[Icc 0 T \ {0}] 0 :=
      htend (Iio_mem_nhds (by norm_num : (-2 : ℝ) < -1))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨min (r / 2) (T / 2), ⟨by positivity, min_lt_of_right_lt (half_lt_self hT)⟩,
      fun t ht ↦ ?_⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_left _ _).trans (by linarith))
    have ht_set : t ∈ Icc 0 T \ {0} :=
      ⟨⟨ht.1.le, ht.2.le.trans ((min_le_right _ _).trans (by linarith [hT]))⟩, ht.1.ne'⟩
    have hsl : slope (fun τ ↦ (γ τ).2) 0 t < -1 := hsub ⟨ht_ball, ht_set⟩
    rw [slope_def_field, show (γ 0).2 = 0 by rw [hγ.apply_zero], sub_zero, sub_zero,
      div_lt_iff₀ ht.1] at hsl
    linarith [ht.1]
  obtain ⟨δ, hδ, hneg_Ioo⟩ := hsmall_neg
  have hy2_neg : ∀ t ∈ Ioc 0 T, (γ t).2 < 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad, hnonneg⟩ := hnot
    let ε := min (δ / 2) (t_bad / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ.1) (half_pos ht_bad.1)
    have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ.1)
    have hε_le_bad : ε ≤ t_bad := (min_le_right _ _).trans (by linarith [ht_bad.1])
    have hcont2 : ContinuousOn (fun τ ↦ (γ τ).2) (Icc ε t_bad) :=
      hγ.continuousOn.snd.mono (Icc_subset_Icc hε_pos.le ht_bad.2)
    obtain ⟨htStar_Ioc, hy2_zero, hy2_before⟩ := csInf_inter_Ici_eq hcont2
      ⟨hε_le_bad, le_rfl⟩ hnonneg (hneg_Ioo ε ⟨hε_pos, hε_lt_δ⟩)
    let tStar := sInf (Icc ε t_bad ∩ (fun τ ↦ (γ τ).2) ⁻¹' Ici 0)
    have htStar_pos : 0 < tStar := hε_pos.trans htStar_Ioc.1
    have hy1_anti : StrictAntiOn (fun τ ↦ (γ τ).1) (Icc 0 tStar) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 tStar)
        (hγ.continuousOn.fst.mono (Icc_subset_Icc le_rfl (htStar_Ioc.2.trans ht_bad.2))) ?_
      intro τ hτ
      rw [interior_Icc] at hτ
      have hd1 : HasDerivAt (fun z ↦ (γ z).1) (γ τ).2 τ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ
          (hγ.hasDerivAt ⟨hτ.1, hτ.2.trans_le (htStar_Ioc.2.trans ht_bad.2)⟩)
      rw [hd1.deriv]
      by_cases hτ_lt : τ < ε
      · exact hneg_Ioo τ ⟨hτ.1, hτ_lt.trans hε_lt_δ⟩
      · exact hy2_before τ ⟨not_lt.mp hτ_lt, hτ.2⟩
    have hy1_lt : (γ tStar).1 < 1 := by
      have := hy1_anti ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩ htStar_pos
      simpa [hγ.apply_zero] using this
    have hcons_star := meyerEnergy_backward_conserved hγ tStar
      ⟨htStar_pos.le, htStar_Ioc.2.trans ht_bad.2⟩
    rw [hy2_zero, zero_pow two_ne_zero] at hcons_star
    linarith [meyerVelocitySq_pos_of_lt_one hy1_lt]
  have hy1_anti_all : StrictAntiOn (fun t ↦ (γ t).1) (Icc 0 T) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 T) hγ.continuousOn.fst ?_
    intro t ht
    rw [interior_Icc] at ht
    have hd1 : HasDerivAt (fun z ↦ (γ z).1) (γ t).2 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ.hasDerivAt ht)
    rw [hd1.deriv]
    exact hy2_neg t ⟨ht.1, ht.2.le⟩
  exact ⟨hy2_neg, hy1_anti_all⟩

/-- **Exact Positive Initial Velocity Formula for Meyer's Free BVP**: every solution $(s, u)$ of
Meyer's dynamical free BVP satisfies
$\frac{\mathrm{d}u}{\mathrm{d}x}(0) = \sqrt{\tfrac{3}{2} e^2 - \tfrac{1}{2}}$. -/
theorem meyerDynamical_initSlope_eq {s : ℝ} {u : ℝ → ℝ}
    (hsol : IsSecondOrderFreeBVPSol meyerDynamicalOmega 1 0 0 1 0 s u) :
    derivWithin u (Icc 0 s) 0 = meyerInitVelocity := by
  have hΩ_cont := locallyLipschitz_meyerDynamicalOmega.continuous
  have hback := isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol hΩ_cont
    hsol.to_isRightFreeBoundaryODESol
  simp only [sub_zero, neg_zero] at hback
  obtain ⟨hy2_neg, _⟩ := meyer_backward_strictAnti hsol.pos hback
  have hv0_pos : 0 < derivWithin u (Icc 0 s) 0 := by
    have hneg_s := hy2_neg s ⟨hsol.pos, le_rfl⟩
    simpa [sub_self] using hneg_s
  rw [meyerInitVelocity_def, ← Real.sqrt_sq hv0_pos.le, meyerDynamical_initSlope_sq hsol]

/-- Eight-digit numerical bounds $3.2532420 < \text{meyerInitVelocity} < 3.2532422$, matching the
numerical limit `3.253241934` at $\Delta x = -0.0001953125$. -/
theorem meyerInitVelocity_bounds :
    3.2532420 < meyerInitVelocity ∧ meyerInitVelocity < 3.2532422 := by
  rw [meyerInitVelocity_def]
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
  constructor
  · rw [Real.lt_sqrt (by norm_num), he2_eq]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num), he2_eq]
    nlinarith

/-- **Uniqueness of Solutions for Meyer's Dynamical Free BVP**: any two solutions $(s_1, u_1)$ and
$(s_2, u_2)$ of Meyer's free BVP have $s_1 = s_2$ and coincide on $[0, s_1]$. -/
theorem isSecondOrderFreeBVPSol_meyerDynamical_unique {s₁ s₂ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (h₁ : IsSecondOrderFreeBVPSol meyerDynamicalOmega 1 0 0 1 0 s₁ u₁)
    (h₂ : IsSecondOrderFreeBVPSol meyerDynamicalOmega 1 0 0 1 0 s₂ u₂) :
    s₁ = s₂ ∧ EqOn u₁ u₂ (Icc 0 s₁) := by
  have hΩ_cont := locallyLipschitz_meyerDynamicalOmega.continuous
  have haux₁ : IsAuxBackwardIVPSol meyerDynamicalOmega 1 0 s₁ 0 u₁ :=
    isAuxBackwardIVPSol_iff.mpr h₁.to_isRightFreeBoundaryODESol
  have haux₂ : IsAuxBackwardIVPSol meyerDynamicalOmega 1 0 s₂ 0 u₂ :=
    isAuxBackwardIVPSol_iff.mpr h₂.to_isRightFreeBoundaryODESol
  have hfirst : ∀ {s : ℝ} {u : ℝ → ℝ},
      IsSecondOrderFreeBVPSol meyerDynamicalOmega 1 0 0 1 0 s u →
      ∀ x ∈ Ioc 0 s, leftBoundaryEval 1 0 (u x) (derivWithin u (Icc 0 s) x) ≠ 0 := by
    intro s u hsol x hx
    have hback := isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol hΩ_cont
      hsol.to_isRightFreeBoundaryODESol
    simp only [sub_zero, neg_zero] at hback
    obtain ⟨_, hanti⟩ := meyer_backward_strictAnti hsol.pos hback
    have hu0 : u 0 = 0 := by simpa [leftBoundaryEval_apply] using hsol.left_boundary
    have hlt_arg : s - x < s := sub_lt_self s hx.1
    have hux_pos : 0 < u x := by
      have hcmp := hanti ⟨sub_nonneg.mpr hx.2, hlt_arg.le⟩ ⟨hsol.pos.le, le_rfl⟩ hlt_arg
      change u (s - s) < u (s - (s - x)) at hcmp
      rwa [sub_self, sub_sub_cancel, hu0] at hcmp
    simp [leftBoundaryEval_apply, hux_pos.ne']
  obtain ⟨hs_eq, heq⟩ := ntmReconstruct_independent_of_sStar
    exists_lipschitzOnWith_meyerDynamicalOmega haux₁ haux₂
    h₁.left_boundary (hfirst h₁) h₂.left_boundary (hfirst h₂)
  simp only [ntmFreeBoundary_apply, sub_zero, ntmReconstructProfile_def, neg_zero,
    translateProfile_zero] at hs_eq heq
  exact ⟨hs_eq, heq⟩

/-- **Global Existence for Meyer's Dynamical Free BVP**: there exists a solution $(s, u)$ of
`IsSecondOrderFreeBVPSol meyerDynamicalOmega 1 0 0 1 0 s u`. -/
theorem exists_isSecondOrderFreeBVPSol_meyerDynamical :
    ∃ s u, IsSecondOrderFreeBVPSol meyerDynamicalOmega 1 0 0 1 0 s u := by
  have hlip : LocallyLipschitzOn univ (backwardPhaseField meyerDynamicalOmega) :=
    (locallyLipschitz_backwardPhaseField
      exists_lipschitzOnWith_meyerDynamicalOmega).locallyLipschitzOn
  have hex_neg : ∃ T > (0 : ℝ), ∃ γ : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (backwardPhaseField meyerDynamicalOmega) univ (1, 0) T γ ∧
        (γ T).1 < 0 := by
    rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hlip (mem_univ (1, 0)) with
      ⟨γ, hγ, _⟩ | ⟨T_max, hT_pos, γ, _, hγ, _, hexit⟩
    · have hγ1 := hγ.restrict_Icc zero_le_one
      obtain ⟨_, hanti1⟩ := meyer_backward_strictAnti zero_lt_one hγ1
      have hy1_1 : (γ 1).1 < 1 := by
        have := hanti1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
        simpa [hγ.apply_zero] using this
      let c := Real.sqrt (meyerVelocitySq (γ 1).1)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (meyerVelocitySq_pos_of_lt_one hy1_1)
      let T := 1 + 2 / c
      have hT_gt_1 : 1 < T := lt_add_of_pos_right 1 (div_pos zero_lt_two hc_pos)
      have hT_pos : 0 < T := zero_lt_one.trans hT_gt_1
      have hγT := hγ.restrict_Icc hT_pos.le
      obtain ⟨hy2_neg, hantiT⟩ := meyer_backward_strictAnti hT_pos hγT
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (γ t).1) (fun t ↦ (γ t).2)
        hT_gt_1 (hγT.continuousOn.fst.mono (Icc_subset_Icc zero_le_one le_rfl))
        (fun t ht ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          (hγT.hasDerivAt ⟨zero_lt_one.trans ht.1, ht.2⟩))
      have hy1_ξ : (γ ξ).1 < (γ 1).1 :=
        hantiT ⟨zero_le_one, hT_gt_1.le⟩ ⟨(zero_lt_one.trans hξ.1).le, hξ.2.le⟩ hξ.1
      have hg_gt : meyerVelocitySq (γ 1).1 < meyerVelocitySq (γ ξ).1 :=
        strictAnti_meyerVelocitySq hy1_ξ
      have hcons_ξ := meyerEnergy_backward_conserved hγT ξ ⟨(zero_lt_one.trans hξ.1).le, hξ.2.le⟩
      have hy2_ξ_neg : (γ ξ).2 < 0 := hy2_neg ξ ⟨zero_lt_one.trans hξ.1, hξ.2.le⟩
      have hc_sq : c ^ 2 = meyerVelocitySq (γ 1).1 :=
        Real.sq_sqrt (meyerVelocitySq_pos_of_lt_one hy1_1).le
      have hy2_ξ_lt : (γ ξ).2 < -c := by
        have hsq : c ^ 2 < (γ ξ).2 ^ 2 := by rw [hc_sq, hcons_ξ]; exact hg_gt
        have habs : c < |(γ ξ).2| := by
          rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg c) hsq
        rw [abs_of_neg hy2_ξ_neg] at habs
        linarith
      have hdiff_lt : (γ T).1 - (γ 1).1 < -2 := by
        have hsub_pos : 0 < T - 1 := sub_pos.mpr hT_gt_1
        have h1 : (γ T).1 - (γ 1).1 = (γ ξ).2 * (T - 1) := by
          rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
        have h2 : T - 1 = 2 / c := by dsimp [T]; ring
        rw [h1, h2]
        have hc_div : -c * (2 / c) = -2 := by field_simp [hc_pos.ne']
        nlinarith [div_pos (zero_lt_two' ℝ) hc_pos]
      exact ⟨T, hT_pos, γ, hγT, by linarith⟩
    · let M := Real.sqrt (meyerVelocitySq 0) + 1
      let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-M) M
      obtain ⟨t₀, ht₀, hout⟩ := hexit K (isCompact_Icc.prod isCompact_Icc) (subset_univ K)
      let T := (t₀ + T_max) / 2
      have hT_pos' : 0 < T := by dsimp [T]; linarith [ht₀.1, ht₀.2]
      have hT_lt : T < T_max := by dsimp [T]; linarith [ht₀.2]
      have hγT := hγ.restrict_Icc hT_pos'.le hT_lt
      have hnotK : γ T ∉ K := hout T ⟨by dsimp [T]; linarith [ht₀.2], hT_lt⟩
      obtain ⟨_, hantiT⟩ := meyer_backward_strictAnti hT_pos' hγT
      have hy1_le_1 : (γ T).1 ≤ 1 := by
        have := hantiT.antitoneOn ⟨le_rfl, hT_pos'.le⟩ ⟨hT_pos'.le, le_rfl⟩ hT_pos'.le
        simpa [hγT.apply_zero] using this
      have hy1_neg : (γ T).1 < 0 := by
        by_contra hge0
        push Not at hge0
        apply hnotK
        refine ⟨⟨hge0, hy1_le_1⟩, ?_⟩
        have hcons := meyerEnergy_backward_conserved hγT T ⟨hT_pos'.le, le_rfl⟩
        have hg_le : meyerVelocitySq (γ T).1 ≤ meyerVelocitySq 0 :=
          strictAnti_meyerVelocitySq.antitone hge0
        have habs_le : |(γ T).2| ≤ Real.sqrt (meyerVelocitySq 0) := by
          rw [← Real.sqrt_sq_eq_abs, hcons]
          exact Real.sqrt_le_sqrt hg_le
        have hM_lt : Real.sqrt (meyerVelocitySq 0) ≤ M := by dsimp [M]; linarith
        exact abs_le.mp (habs_le.trans hM_lt)
      exact ⟨T, hT_pos', γ, hγT, hy1_neg⟩
  obtain ⟨T, hT_pos, γ, hγT, hy1_T_neg⟩ := hex_neg
  have h0_mem : (0 : ℝ) ∈ Icc ((γ T).1) ((γ 0).1) := by
    rw [hγT.apply_zero]; exact ⟨hy1_T_neg.le, zero_le_one⟩
  obtain ⟨s, hs_Icc, hs_zero⟩ := intermediate_value_Icc' hT_pos.le hγT.continuousOn.fst h0_mem
  have hs_zero' : (γ s).1 = 0 := hs_zero
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs_Icc.1 with rfl | hpos
    · exfalso; rw [hγT.apply_zero] at hs_zero'; norm_num at hs_zero'
    · exact hpos
  have hγs : ODE.IsLocalForwardODESol (backwardPhaseField meyerDynamicalOmega) univ
      (1, -(0 : ℝ)) s γ := by
    simpa only [neg_zero] using hγT.restrict_Icc hs_pos.le hs_Icc.2
  have hright := isRightFreeBoundaryODESol_of_isLocalForwardODESol_backward (sStar := s) hγs hs_pos
  rw [sub_self] at hright
  refine ⟨s, fun x ↦ (γ (s - x)).1, isSecondOrderFreeBVPSol_iff_rightODESol.mpr ⟨hright, ?_⟩⟩
  simp [leftBoundaryEval_apply, hs_zero']

/-- **Global Existence and Uniqueness for Meyer's Dynamical Free BVP**. -/
theorem existsUnique_isSecondOrderFreeBVPSol_meyerDynamical :
    ∃ s u, IsSecondOrderFreeBVPSol meyerDynamicalOmega 1 0 0 1 0 s u ∧
      ∀ s' u', IsSecondOrderFreeBVPSol meyerDynamicalOmega 1 0 0 1 0 s' u' →
        s' = s ∧ EqOn u' u (Icc 0 s') := by
  obtain ⟨s, u, hsol⟩ := exists_isSecondOrderFreeBVPSol_meyerDynamical
  exact ⟨s, u, hsol, fun _ _ h' ↦ isSecondOrderFreeBVPSol_meyerDynamical_unique h' hsol⟩

/-- **Analytic Enclosure of Meyer's Free Boundary $s$**: every solution $(s, u)$ of Meyer's
dynamical free BVP satisfies $0.5 < s < 1$ (in fact $0.61 < s < 1$), strictly sharpening Meyer's
invariant-imbedding estimate $1.2651$ (around the true value $s \approx 0.871230929$). -/
theorem meyerDynamical_freeBoundary_bounds {s : ℝ} {u : ℝ → ℝ}
    (hsol : IsSecondOrderFreeBVPSol meyerDynamicalOmega 1 0 0 1 0 s u) :
    0.5 < s ∧ s < 1 := by
  have hΩ_cont := locallyLipschitz_meyerDynamicalOmega.continuous
  have hback := isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol hΩ_cont
    hsol.to_isRightFreeBoundaryODESol
  simp only [sub_zero, neg_zero] at hback
  let γ : ℝ → ℝ × ℝ := fun t ↦ (u (s - t), -derivWithin u (Icc 0 s) (s - t))
  have hγ : ODE.IsLocalForwardODESol (backwardPhaseField meyerDynamicalOmega) univ (1, 0) s γ :=
    hback
  obtain ⟨hy2_neg, hanti⟩ := meyer_backward_strictAnti hsol.pos hγ
  have hu0 : u 0 = 0 := by simpa [leftBoundaryEval_apply] using hsol.left_boundary
  have hy1_s : (γ s).1 = 0 := by simp [γ, hu0]
  have hy1_Ioo : ∀ t ∈ Ioo 0 s, 0 < (γ t).1 ∧ (γ t).1 < 1 := fun t ht ↦ by
    have h1 : (γ s).1 < (γ t).1 := hanti ⟨ht.1.le, ht.2.le⟩ ⟨hsol.pos.le, le_rfl⟩ ht.2
    have h2 : (γ t).1 < (γ 0).1 := hanti ⟨le_rfl, hsol.pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    rw [hy1_s] at h1
    rw [hγ.apply_zero] at h2
    exact ⟨h1, h2⟩
  have hg₀_eq : meyerVelocitySq 0 = meyerInitVelocity ^ 2 := by
    rw [meyerVelocitySq_apply, meyerInitVelocity_def,
      Real.sq_sqrt meyerInitVelocity_radicand_pos.le]
    norm_num
  have hg_bounds : ∀ y ∈ Ioo (0 : ℝ) 1, 4 * (1 - y) < meyerVelocitySq y ∧
      meyerVelocitySq y ≤ meyerVelocitySq 0 * (1 - y) := by
    intro y hy
    constructor
    · have hexp_gt : 1 + 2 * (1 - y) < Real.exp (2 * (1 - y)) := by
        have hle := Real.add_one_le_exp (2 * (1 - y))
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso
          have hz2 : 1 + (1 - y) ≤ Real.exp (1 - y) := by
            linarith [Real.add_one_le_exp (1 - y)]
          have hexp_sq : Real.exp (2 * (1 - y)) = Real.exp (1 - y) * Real.exp (1 - y) := by
            rw [show 2 * (1 - y) = (1 - y) + (1 - y) by ring, Real.exp_add]
          nlinarith [hy.2]
        · linarith
      rw [meyerVelocitySq_apply]
      linarith
    · have hconv := convexOn_exp.2 (mem_univ (2 : ℝ)) (mem_univ (0 : ℝ))
        (by linarith [hy.2] : 0 ≤ 1 - y) hy.1.le (by ring : 1 - y + y = 1)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
      rw [show (1 - y) * 2 = 2 * (1 - y) by ring] at hconv
      rw [meyerVelocitySq_apply, meyerVelocitySq_apply, show (2 : ℝ) * (1 - 0) = 2 by norm_num]
      nlinarith
  let F : ℝ → ℝ := fun t ↦ Real.sqrt (1 - (γ t).1)
  have hF_cont : ContinuousOn F (Icc 0 s) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub hγ.continuousOn.fst)
  have hF0 : F 0 = 0 := by simp [F, hγ.apply_zero]
  have hFs : F s = 1 := by simp [F, hy1_s]
  have hF_deriv : ∀ t ∈ Ioo 0 s,
      HasDerivAt F (-(γ t).2 / (2 * Real.sqrt (1 - (γ t).1))) t := by
    intro t ht
    have hd_fst : HasDerivAt (fun τ ↦ (γ τ).1) (γ t).2 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ.hasDerivAt ht)
    have hd1 : HasDerivAt (fun τ ↦ 1 - (γ τ).1) (-(γ t).2) t :=
      (hd_fst.const_sub 1).congr_deriv (by ring)
    have hne : 1 - (γ t).1 ≠ 0 := sub_ne_zero.mpr (hy1_Ioo t ht).2.ne'
    exact ((Real.hasDerivAt_sqrt hne).comp t hd1).congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F
    (fun t ↦ -(γ t).2 / (2 * Real.sqrt (1 - (γ t).1))) hsol.pos hF_cont hF_deriv
  rw [hFs, hF0, sub_zero, sub_zero] at hslope
  have hy_ξ := hy1_Ioo ξ hξ
  obtain ⟨hg_gt, hg_le⟩ := hg_bounds (γ ξ).1 hy_ξ
  have hcons_ξ := meyerEnergy_backward_conserved hγ ξ (Ioo_subset_Icc_self hξ)
  have hy2_ξ_eq : -(γ ξ).2 = Real.sqrt (meyerVelocitySq (γ ξ).1) := by
    have hneg := hy2_neg ξ ⟨hξ.1, hξ.2.le⟩
    rw [← Real.sqrt_sq (neg_pos.mpr hneg).le, neg_sq, hcons_ξ]
  have hw_pos : 0 < Real.sqrt (1 - (γ ξ).1) := Real.sqrt_pos.mpr (sub_pos.mpr hy_ξ.2)
  constructor
  · have hnum_le : -(γ ξ).2 ≤ meyerInitVelocity * Real.sqrt (1 - (γ ξ).1) := by
      rw [hy2_ξ_eq, ← Real.sqrt_sq meyerInitVelocity_pos.le, ← Real.sqrt_mul (sq_nonneg _),
        ← hg₀_eq]
      exact Real.sqrt_le_sqrt hg_le
    have hquot_le : 1 / s ≤ meyerInitVelocity / 2 := by
      rw [← hslope, div_le_div_iff₀ (mul_pos zero_lt_two hw_pos) zero_lt_two]
      linarith
    have hinv_lt : 1 / s < 2 := by linarith [meyerInitVelocity_bounds.2]
    rw [div_lt_iff₀ hsol.pos] at hinv_lt
    linarith
  · have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hnum_gt : 2 * Real.sqrt (1 - (γ ξ).1) < -(γ ξ).2 := by
      rw [hy2_ξ_eq, hsqrt4, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) (sub_pos.mpr hy_ξ.2).le) hg_gt
    have hquot_gt : 1 < 1 / s := by
      rw [← hslope, one_lt_div (mul_pos zero_lt_two hw_pos)]
      linarith
    rwa [lt_div_iff₀ hsol.pos, one_mul] at hquot_gt

/-! ## 2. Na's Exponential-Force Free BVP and Countably Infinite Multiplicity -/

/-- Conservative nonlinear force $\Omega(u, v) = -u e^{-u}$ studied by Na and Fazio, yielding a
free BVP with countably infinitely many solutions. -/
noncomputable def naExponentialOmega (u _v : ℝ) : ℝ :=
  -u * Real.exp (-u)

/-- Defining equation for `naExponentialOmega`. -/
theorem naExponentialOmega_def (u v : ℝ) :
    naExponentialOmega u v = -u * Real.exp (-u) :=
  rfl

@[simp, grind =]
lemma naExponentialOmega_apply (u v : ℝ) :
    naExponentialOmega u v = -u * Real.exp (-u) :=
  rfl

/-- `Function.uncurry naExponentialOmega` is $C^n$ smooth of every order $n$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_naExponentialOmega {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry naExponentialOmega) :=
  contDiff_fst.neg.mul (Real.contDiff_exp.comp contDiff_fst.neg)

/-- `Function.uncurry naExponentialOmega` is locally Lipschitz on $\mathbb{R} \times \mathbb{R}$.
-/
theorem locallyLipschitz_naExponentialOmega :
    LocallyLipschitz (Function.uncurry naExponentialOmega) :=
  (contDiff_naExponentialOmega (n := 1)).locallyLipschitz

private lemma exists_lipschitzOnWith_naExponentialOmega :
    ∀ p : ℝ × ℝ, ∃ r > 0, ∃ K,
      LipschitzOnWith K (Function.uncurry naExponentialOmega) (Metric.ball p r) :=
  locallyLipschitz_uncurry_iff.mp locallyLipschitz_naExponentialOmega

/-- Potential energy $V(u) = 1 - (u + 1) e^{-u}$ satisfying $V(0) = 0$ and $V'(u) = u e^{-u} =
-\Omega(u, v)$. -/
noncomputable def naPotential (u : ℝ) : ℝ :=
  1 - (u + 1) * Real.exp (-u)

/-- Defining equation for `naPotential`. -/
theorem naPotential_def (u : ℝ) :
    naPotential u = 1 - (u + 1) * Real.exp (-u) :=
  rfl

@[simp, grind =]
lemma naPotential_apply (u : ℝ) :
    naPotential u = 1 - (u + 1) * Real.exp (-u) :=
  rfl

/-- Pointwise derivative `HasDerivAt` of `naPotential`: $V'(u) = u e^{-u}$. -/
theorem hasDerivAt_naPotential (u : ℝ) :
    HasDerivAt naPotential (u * Real.exp (-u)) u := by
  rw [funext naPotential_apply]
  have h1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 u := (hasDerivAt_id u).add_const 1
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
    (hasDerivAt_id u).fun_neg.exp
  exact ((h1.mul h2).const_sub 1).congr_deriv (by ring)

/-- Total mechanical energy $H(u, v) = \tfrac{1}{2} v^2 + V(u)$ for Na's exponential-force ODE. -/
noncomputable def naMechanicalEnergy (u v : ℝ) : ℝ :=
  v ^ 2 / 2 + naPotential u

/-- Defining equation for `naMechanicalEnergy`. -/
theorem naMechanicalEnergy_def (u v : ℝ) :
    naMechanicalEnergy u v = v ^ 2 / 2 + naPotential u :=
  rfl

@[simp, grind =]
lemma naMechanicalEnergy_apply (u v : ℝ) :
    naMechanicalEnergy u v = v ^ 2 / 2 + naPotential u :=
  rfl

/-- **Conservation of `naMechanicalEnergy`** along any solution of `IsRightFreeBoundaryODESol` for
`naExponentialOmega`. -/
theorem naMechanicalEnergy_conserved {B C a b : ℝ} {u : ℝ → ℝ}
    (h : IsRightFreeBoundaryODESol naExponentialOmega B C a b u) :
    ∀ x ∈ Icc a b, naMechanicalEnergy (u x) (derivWithin u (Icc a b) x) =
      naMechanicalEnergy B C := by
  let f : ℝ → ℝ := fun x ↦ naMechanicalEnergy (u x) (derivWithin u (Icc a b) x)
  have hf_cont : ContinuousOn f (Icc a b) := by
    have hH_cont : Continuous (Function.uncurry naMechanicalEnergy) :=
      ((continuous_snd.pow 2).div_const 2).add
        ((continuous_const.sub ((continuous_fst.add continuous_const).mul
          (Real.continuous_exp.comp continuous_fst.neg))))
    exact hH_cont.comp_continuousOn (h.continuousOn.prodMk h.continuousOn_derivWithin)
  have hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x := by
    intro x hx
    let g : ℝ → ℝ := fun y ↦ naMechanicalEnergy (u y) (deriv u y)
    have hfg : f =ᶠ[𝓝 x] g :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
        simp only [f, g, derivWithin_Icc_eq_deriv_of_mem_Ioo u hy]
    have hu_d := h.hasDerivAt hx
    have hv_d := h.hasDerivAt_deriv hx
    have hkin_d : HasDerivAt (fun y ↦ deriv u y ^ 2 / 2)
        (deriv u x * naExponentialOmega (u x) (deriv u x)) x :=
      ((hv_d.fun_pow 2).div_const 2).congr_deriv (by ring)
    have hpot_d : HasDerivAt (fun y ↦ naPotential (u y))
        (u x * Real.exp (-u x) * deriv u x) x :=
      (hasDerivAt_naPotential (u x)).comp x hu_d
    have hg_d : HasDerivAt g 0 x :=
      (hkin_d.add hpot_d).congr_deriv (by rw [naExponentialOmega_apply]; ring)
    exact hg_d.congr_of_eventuallyEq hfg
  intro x hx
  have heq := eq_of_continuousOn_hasDerivAt_zero hf_cont hf_deriv hx ⟨h.lt.le, le_rfl⟩
  simpa [f, h.eval_right, h.derivWithin_right] using heq

/-- Exact missing initial speed $\sqrt{2 - 4 e^{-1}}$ for Na's exponential-force free BVP. -/
noncomputable def naInitSpeed : ℝ :=
  Real.sqrt (2 - 4 * Real.exp (-1))

/-- Defining equation for `naInitSpeed`. -/
theorem naInitSpeed_def :
    naInitSpeed = Real.sqrt (2 - 4 * Real.exp (-1)) :=
  rfl

private lemma naInitSpeed_radicand_pos : 0 < 2 - 4 * Real.exp (-1) := by
  linarith [Real.exp_neg_one_lt_d9]

/-- Positivity of `naInitSpeed`. -/
theorem naInitSpeed_pos : 0 < naInitSpeed :=
  Real.sqrt_pos.mpr naInitSpeed_radicand_pos

/-- **Exact Missing Initial Conditions for Na's Free BVP**: for every solution $(s, u)$ of Na's
exponential-force free BVP, $\frac{\mathrm{d}u}{\mathrm{d}x}(0) = \pm\sqrt{2 - 4 e^{-1}}$. -/
theorem naExponential_initSlope_eq_or_neg {s : ℝ} {u : ℝ → ℝ}
    (hsol : IsSecondOrderFreeBVPSol naExponentialOmega 1 0 0 1 0 s u) :
    derivWithin u (Icc 0 s) 0 = naInitSpeed ∨
      derivWithin u (Icc 0 s) 0 = -naInitSpeed := by
  have hcons := naMechanicalEnergy_conserved hsol.to_isRightFreeBoundaryODESol 0
    ⟨le_rfl, hsol.pos.le⟩
  have hu0 : u 0 = 0 := by simpa [leftBoundaryEval_apply] using hsol.left_boundary
  rw [hu0] at hcons
  simp only [naMechanicalEnergy_apply, naPotential_apply, zero_add, neg_zero, Real.exp_zero,
    mul_one, sub_self, add_zero, zero_pow two_ne_zero, zero_div] at hcons
  have hsq : (derivWithin u (Icc 0 s) 0) ^ 2 = naInitSpeed ^ 2 := by
    rw [naInitSpeed_def, Real.sq_sqrt naInitSpeed_radicand_pos.le]
    linarith
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- Sharp numerical bounds $0.726967836 < \text{naInitSpeed} < 0.726967837$ from `exp (-1)` bounds.
-/
theorem naInitSpeed_bounds :
    0.726967836 < naInitSpeed ∧ naInitSpeed < 0.726967837 := by
  rw [naInitSpeed_def]
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

/-- Verification against the seven-decimal approximation `0.726967811` (`< 3e-8`). -/
theorem naInitSpeed_paper_approx :
    |naInitSpeed - 0.726967811| < 3e-8 := by
  obtain ⟨hlo, hhi⟩ := naInitSpeed_bounds
  rw [abs_lt]
  constructor <;> linarith

private lemma strictMonoOn_naPotential_Ici : StrictMonoOn naPotential (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun u _ ↦ (hasDerivAt_naPotential u).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ici] at hu
  rw [(hasDerivAt_naPotential u).deriv]
  exact mul_pos (mem_Ioi.mp hu) (Real.exp_pos (-u))

private lemma strictAntiOn_naPotential_Iic : StrictAntiOn naPotential (Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0)
    (fun u _ ↦ (hasDerivAt_naPotential u).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Iic] at hu
  rw [(hasDerivAt_naPotential u).deriv]
  exact mul_neg_of_neg_of_pos (mem_Iio.mp hu) (Real.exp_pos (-u))

private lemma naPotential_one_bounds :
    0.26 < naPotential 1 ∧ naPotential 1 < 0.27 := by
  rw [naPotential_apply]
  have hlo := Real.exp_neg_one_gt_d9
  have hhi := Real.exp_neg_one_lt_d9
  constructor <;> linarith

private lemma naMechanicalEnergy_backward_conserved {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol (backwardPhaseField naExponentialOmega) univ (1, 0) T γ) :
    ∀ t ∈ Icc 0 T, naMechanicalEnergy (γ t).1 (γ t).2 = naPotential 1 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hγ.apply_zero, naMechanicalEnergy_apply]
    norm_num
  · have hγ_t : ODE.IsLocalForwardODESol (backwardPhaseField naExponentialOmega) univ
        (1, -(0 : ℝ)) t γ := by
      simpa only [neg_zero] using hγ.restrict_Icc ht_pos.le ht.2
    have hsol := isRightFreeBoundaryODESol_of_isLocalForwardODESol_backward (sStar := t)
      hγ_t ht_pos
    have hcons := naMechanicalEnergy_conserved hsol 0 ⟨by linarith, ht_pos.le⟩
    have hd0 := derivWithin_of_isLocalForwardODESol_backward (sStar := t)
      hγ_t ht_pos (xStar := 0) ⟨by linarith, ht_pos.le⟩
    rw [sub_zero] at hd0 hcons
    rw [hd0] at hcons
    simpa [naMechanicalEnergy_apply, neg_sq] using hcons

private lemma exists_global_backward_naExponential :
    ∃ γ : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (backwardPhaseField naExponentialOmega) univ (1, 0) γ ∧
      (∀ t ∈ Ici 0, (γ t).1 ∈ Icc (-1) 1 ∧ (γ t).2 ∈ Icc (-2) 2 ∧
        naMechanicalEnergy (γ t).1 (γ t).2 = naPotential 1) ∧
      ∀ η : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (backwardPhaseField naExponentialOmega) univ (1, 0) η →
          EqOn η γ (Ici 0) := by
  have hlip : LocallyLipschitzOn univ (backwardPhaseField naExponentialOmega) :=
    (locallyLipschitz_backwardPhaseField
      exists_lipschitzOnWith_naExponentialOmega).locallyLipschitzOn
  let K : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-2) 2
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have htrap : ∀ T ≥ 0, ∀ γ : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (backwardPhaseField naExponentialOmega) univ (1, 0) T γ →
      ∀ t ∈ Icc 0 T, γ t ∈ K := by
    intro T _ γ hγ t ht
    have hcons := naMechanicalEnergy_backward_conserved hγ t ht
    have hpot_le : naPotential (γ t).1 ≤ naPotential 1 := by
      rw [← hcons, naMechanicalEnergy_apply]
      linarith [sq_nonneg (γ t).2]
    have hp1_lt : naPotential 1 < 1 := by linarith [naPotential_one_bounds.2]
    have hu_ge : -1 ≤ (γ t).1 := by
      by_contra hlt
      push Not at hlt
      have hge1 : 1 ≤ naPotential (γ t).1 := by
        rw [naPotential_apply]
        have hmul_nonpos : ((γ t).1 + 1) * Real.exp (-(γ t).1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
        linarith
      linarith
    have hu_le : (γ t).1 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hgt_pot : naPotential 1 < naPotential (γ t).1 :=
        strictMonoOn_naPotential_Ici zero_le_one (zero_le_one.trans hgt.le) hgt
      linarith
    have hpot_nonneg : 0 ≤ naPotential (γ t).1 := by
      have h0_pot : naPotential 0 = 0 := by simp [naPotential_apply]
      rcases le_or_gt 0 (γ t).1 with h0 | h0
      · rw [← h0_pot]; exact strictMonoOn_naPotential_Ici.monotoneOn le_rfl h0 h0
      · rw [← h0_pot]; exact strictAntiOn_naPotential_Iic.antitoneOn h0.le le_rfl h0.le
    have hv_sq : (γ t).2 ^ 2 ≤ 4 := by
      have : (γ t).2 ^ 2 / 2 ≤ naPotential 1 := by
        rw [← hcons, naMechanicalEnergy_apply]; linarith
      linarith [naPotential_one_bounds.2]
    have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hv_abs : |(γ t).2| ≤ 2 := by
      rw [← Real.sqrt_sq_eq_abs, hsqrt4]
      exact Real.sqrt_le_sqrt hv_sq
    exact ⟨⟨hu_ge, hu_le⟩, abs_le.mp hv_abs⟩
  obtain ⟨γ, hγ, hγK, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ hlip hK_comp (subset_univ K) (by simp [K]) htrap
  refine ⟨γ, hγ, fun t ht ↦ ⟨(hγK t ht).1, (hγK t ht).2,
    naMechanicalEnergy_backward_conserved (hγ.restrict_Icc ht) t ⟨ht, le_rfl⟩⟩, huniq⟩

/-- Generic sign-crossing lemma for a planar curve `(y₁, y₂)` with `y₁' = y₂`:
if `y₁ ≤ 1`, `|y₂| ≤ 2`, `|y₂| > 1/2` whenever `|y₁| ≤ 1/4`, and `y₂' < -1/12` whenever
`y₁ ≥ 1/4`, then `y₁` must take a strictly negative value at some `T > t₀`. -/
private lemma exists_gt_neg_of_band_and_drift {y₁ y₂ y₂' : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀)
    (hc₁ : ContinuousOn y₁ (Ici 0)) (hc₂ : ContinuousOn y₂ (Ici 0))
    (hd₁ : ∀ t > 0, HasDerivAt y₁ (y₂ t) t) (hd₂ : ∀ t > 0, HasDerivAt y₂ (y₂' t) t)
    (hbnd₂ : ∀ t ≥ 0, |y₂ t| ≤ 2)
    (hband : ∀ t ≥ 0, |y₁ t| ≤ 1 / 4 → 1 / 2 < |y₂ t|)
    (hdrift : ∀ t ≥ 0, 1 / 4 ≤ y₁ t → y₂' t < -1 / 12) :
    ∃ T > t₀, y₁ T < 0 := by
  by_contra hnonneg
  push Not at hnonneg
  have hno_zero₂ : ∀ {a b : ℝ}, t₀ < a → a ≤ b → (∀ t ∈ Icc a b, y₁ t ≤ 1 / 4) →
      ∀ t ∈ Icc a b, 1 / 2 < |y₂ t| := by
    intro a b ha _ hle t ht
    have ht_gt : t₀ < t := ha.trans_le ht.1
    exact hband t (ht₀.trans ht_gt.le) (by rw [abs_of_nonneg (hnonneg t ht_gt)]; exact hle t ht)
  have hex_below : ∀ a > t₀, ∃ r > a, y₁ r < 1 / 4 := by
    intro a ha
    by_contra hge
    push Not at hge
    have hab : a < a + 50 := by linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y₂ y₂' hab
      (hc₂.mono fun τ hτ ↦ ht₀.trans (ha.le.trans hτ.1))
      (fun τ hτ ↦ hd₂ τ (ht₀.trans_lt (ha.trans hτ.1)))
    have hξ_ge0 : 0 ≤ ξ := ht₀.trans (ha.trans hξ.1).le
    have hd_lt : y₂' ξ < -1 / 12 := hdrift ξ hξ_ge0 (hge ξ hξ.1)
    have ha_b := abs_le.mp (hbnd₂ a (ht₀.trans ha.le))
    have hb_b := abs_le.mp (hbnd₂ (a + 50) (by linarith))
    rw [add_sub_cancel_left, eq_div_iff (by norm_num : (50 : ℝ) ≠ 0)] at hslope
    linarith
  obtain ⟨s₁, hs₁_gt1, hs₁_lt⟩ := hex_below (t₀ + 1) (lt_add_of_pos_right t₀ zero_lt_one)
  have hs₁_gt : t₀ < s₁ := (lt_add_of_pos_right t₀ zero_lt_one).trans hs₁_gt1
  have hex_above : ∃ r₁ > t₀, 1 / 4 ≤ y₁ r₁ := by
    by_contra hbelow
    push Not at hbelow
    have hab : s₁ < s₁ + 1 := lt_add_of_pos_right s₁ zero_lt_one
    have hle_ab : ∀ t ∈ Icc s₁ (s₁ + 1), y₁ t ≤ 1 / 4 :=
      fun t ht ↦ (hbelow t (hs₁_gt.trans_le ht.1)).le
    have hsp_ab := hno_zero₂ hs₁_gt hab.le hle_ab
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y₁ y₂ hab
      (hc₁.mono fun τ hτ ↦ ht₀.trans (hs₁_gt.le.trans hτ.1))
      (fun τ hτ ↦ hd₁ τ (ht₀.trans_lt (hs₁_gt.trans hτ.1)))
    rw [add_sub_cancel_left, div_one] at hslope
    have hsp_ξ := hsp_ab ξ (Ioo_subset_Icc_self hξ)
    have hy1_lo_a := hnonneg s₁ hs₁_gt
    have hy1_hi_a := hle_ab s₁ ⟨le_rfl, hab.le⟩
    have hy1_lo_b := hnonneg (s₁ + 1) (hs₁_gt.trans hab)
    have hy1_hi_b := hle_ab (s₁ + 1) ⟨hab.le, le_rfl⟩
    rcases abs_cases (y₂ ξ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  obtain ⟨r₁, hr₁_gt, hr₁_ge⟩ := hex_above
  obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := hex_below r₁ hr₁_gt
  let rev (τ : ℝ) : ℝ := y₁ (r₁ + r₂ - τ)
  have hrev_cont : ContinuousOn rev (Icc r₁ r₂) :=
    hc₁.comp (continuous_const.sub continuous_id).continuousOn
      fun τ (hτ : τ ∈ Icc r₁ r₂) ↦ show 0 ≤ r₁ + r₂ - τ by linarith [ht₀, hr₁_gt, hτ.2]
  have hrev_r₂ : 1 / 4 ≤ rev r₂ := by
    dsimp [rev]; rw [show r₁ + r₂ - r₂ = r₁ by ring]; exact hr₁_ge
  have hrev_r₁ : rev r₁ < 1 / 4 := by
    dsimp [rev]; rw [show r₁ + r₂ - r₁ = r₂ by ring]; exact hr₂_lt
  obtain ⟨hτStar_Ioc, hrev_eq, hrev_before⟩ :=
    csInf_inter_Ici_eq hrev_cont ⟨hr₂_gt.le, le_rfl⟩ hrev_r₂ hrev_r₁
  let τStar := sInf (Icc r₁ r₂ ∩ rev ⁻¹' Ici (1 / 4))
  have hτ_gt_r₁ : r₁ < τStar := hτStar_Ioc.1
  have hτ_le_r₂ : τStar ≤ r₂ := hτStar_Ioc.2
  let q := r₁ + r₂ - τStar
  have hq_lt_r₂ : q < r₂ := by dsimp [q]; linarith
  have hr₁_le_q : r₁ ≤ q := by dsimp [q]; linarith
  have hq_gt_t₀ : t₀ < q := hr₁_gt.trans_le hr₁_le_q
  have hy1_q : y₁ q = 1 / 4 := hrev_eq
  have hy1_qr₂ : ∀ t ∈ Ioc q r₂, y₁ t < 1 / 4 := by
    intro t ht
    have hmem : r₁ + r₂ - t ∈ Ico r₁ τStar :=
      ⟨by linarith [ht.2], by have : q < t := ht.1; dsimp [q] at this; linarith⟩
    have hrev_t := hrev_before (r₁ + r₂ - t) hmem
    dsimp [rev] at hrev_t
    rwa [show r₁ + r₂ - (r₁ + r₂ - t) = t by ring] at hrev_t
  have hle_qr₂ : ∀ t ∈ Icc q r₂, y₁ t ≤ 1 / 4 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact hy1_q.le
    · exact (hy1_qr₂ t ⟨hgt, ht.2⟩).le
  have hy2_q_neg : y₂ q < -1 / 2 := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y₁ y₂ hq_lt_r₂
      (hc₁.mono fun τ (hτ : τ ∈ Icc q r₂) ↦ ht₀.trans (hq_gt_t₀.le.trans hτ.1))
      (fun τ hτ ↦ hd₁ τ (ht₀.trans_lt (hq_gt_t₀.trans hτ.1)))
    have hy2_ξ_neg : y₂ ξ < 0 := by
      rw [hslope]
      exact div_neg_of_neg_of_pos (by linarith [hy1_q, hr₂_lt]) (sub_pos.mpr hq_lt_r₂)
    by_contra hge_q
    push Not at hge_q
    have hsp_q := hno_zero₂ hq_gt_t₀ hq_lt_r₂.le hle_qr₂ q ⟨le_rfl, hq_lt_r₂.le⟩
    have hpos_q : 1 / 2 < y₂ q := by
      rcases abs_cases (y₂ q) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have h0_in : (0 : ℝ) ∈ Icc (y₂ ξ) (y₂ q) := ⟨hy2_ξ_neg.le, by linarith⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hξ.1.le
      (hc₂.mono fun τ (hτ : τ ∈ Icc q ξ) ↦ ht₀.trans (hq_gt_t₀.le.trans hτ.1)) h0_in
    have hsp_z := hno_zero₂ hq_gt_t₀ hq_lt_r₂.le hle_qr₂ z ⟨hz.1, hz.2.trans hξ.2.le⟩
    rw [hz0, abs_zero] at hsp_z
    norm_num at hsp_z
  have hy2_neg_q1 : ∀ t ∈ Icc q (q + 1), y₂ t < -1 / 2 := by
    have hy2_lt0 : ∀ t ∈ Icc q (q + 1), y₂ t < 0 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨t_bad, ht_bad, hge0⟩ := hnot
      obtain ⟨hz_Ioc, hy2_z0, hy2_before⟩ := csInf_inter_Ici_eq
        (hc₂.mono fun τ (hτ : τ ∈ Icc q (q + 1)) ↦ ht₀.trans (hq_gt_t₀.le.trans hτ.1))
        ht_bad hge0 (by linarith [hy2_q_neg])
      let z := sInf (Icc q (q + 1) ∩ y₂ ⁻¹' Ici 0)
      have hz_gt_q : q < z := hz_Ioc.1
      obtain ⟨ζ, hζ, hslope_z⟩ := exists_hasDerivAt_eq_slope y₁ y₂ hz_gt_q
        (hc₁.mono fun τ (hτ : τ ∈ Icc q z) ↦ ht₀.trans (hq_gt_t₀.le.trans hτ.1))
        (fun τ hτ ↦ hd₁ τ (ht₀.trans_lt (hq_gt_t₀.trans hτ.1)))
      have hy2_ζ_neg : y₂ ζ < 0 := hy2_before ζ ⟨hζ.1.le, hζ.2⟩
      have hy1_z_le : y₁ z ≤ 1 / 4 := by
        have hden : 0 < z - q := sub_pos.mpr hz_gt_q
        have : y₁ z - y₁ q = y₂ ζ * (z - q) := by rw [hslope_z, div_mul_cancel₀ _ hden.ne']
        nlinarith [hy1_q]
      have hz_gt_t₀ : t₀ < z := hq_gt_t₀.trans hz_gt_q
      have hsp_z := hband z (ht₀.trans hz_gt_t₀.le)
        (by rw [abs_of_nonneg (hnonneg z hz_gt_t₀)]; exact hy1_z_le)
      rw [hy2_z0, abs_zero] at hsp_z
      norm_num at hsp_z
    intro t ht
    have hy1_t_le : y₁ t ≤ 1 / 4 := by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact hy1_q.le
      · obtain ⟨ζ, hζ, hslope_t⟩ := exists_hasDerivAt_eq_slope y₁ y₂ hgt
          (hc₁.mono fun τ (hτ : τ ∈ Icc q t) ↦ ht₀.trans (hq_gt_t₀.le.trans hτ.1))
          (fun τ hτ ↦ hd₁ τ (ht₀.trans_lt (hq_gt_t₀.trans hτ.1)))
        have hy2_ζ_neg : y₂ ζ < 0 := hy2_lt0 ζ ⟨hζ.1.le, hζ.2.le.trans ht.2⟩
        have hden : 0 < t - q := sub_pos.mpr hgt
        have : y₁ t - y₁ q = y₂ ζ * (t - q) := by rw [hslope_t, div_mul_cancel₀ _ hden.ne']
        nlinarith [hy1_q]
    have ht_gt_t₀ : t₀ < t := hq_gt_t₀.trans_le ht.1
    have hsp_t := hband t (ht₀.trans ht_gt_t₀.le)
      (by rw [abs_of_nonneg (hnonneg t ht_gt_t₀)]; exact hy1_t_le)
    rw [abs_of_neg (hy2_lt0 t ht)] at hsp_t
    linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y₁ y₂
    (lt_add_of_pos_right q zero_lt_one)
    (hc₁.mono fun τ (hτ : τ ∈ Icc q (q + 1)) ↦ ht₀.trans (hq_gt_t₀.le.trans hτ.1))
    (fun τ hτ ↦ hd₁ τ (ht₀.trans_lt (hq_gt_t₀.trans hτ.1)))
  rw [add_sub_cancel_left, div_one] at hslope
  have hneg_end : y₁ (q + 1) < 0 := by linarith [hy1_q, hy2_neg_q1 ξ (Ioo_subset_Icc_self hξ)]
  exact hneg_end.not_ge (hnonneg (q + 1) (hq_gt_t₀.trans (lt_add_of_pos_right q zero_lt_one)))

/-- Helper: extract the first zero `t₁ ∈ (t₀, T)` of `y₁` when `y₁ t₀ > 0`, `y₁ T < 0`, `y₁' = y₂`,
and `|y₂| > 1/2` at zeros of `y₁`. -/
private lemma first_zero_crossing_of_pos_to_neg {y₁ y₂ : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (hT : t₀ < T) (h0_pos : 0 < y₁ t₀) (hT_neg : y₁ T < 0)
    (hc₁ : ContinuousOn y₁ (Ici 0)) (hd₁ : ∀ t > 0, HasDerivAt y₁ (y₂ t) t)
    (hband0 : ∀ t ≥ 0, y₁ t = 0 → 1 / 2 < |y₂ t|) :
    ∃ t₁ > t₀, t₁ < T ∧ y₁ t₁ = 0 ∧ y₂ t₁ < 0 := by
  have hc_neg : ContinuousOn (fun τ ↦ -y₁ τ) (Icc t₀ T) :=
    (hc₁.mono fun τ (hτ : τ ∈ Icc t₀ T) ↦ ht₀.trans hτ.1).neg
  obtain ⟨ht₁_Ioc, hneg_eq, hbefore⟩ := csInf_inter_Ici_eq hc_neg
    ⟨hT.le, le_rfl⟩ (neg_nonneg.mpr hT_neg.le) (neg_neg_of_pos h0_pos)
  let t₁ := sInf (Icc t₀ T ∩ (fun τ ↦ -y₁ τ) ⁻¹' Ici 0)
  have hy1_t₁ : y₁ t₁ = 0 := neg_eq_zero.mp hneg_eq
  have ht₁_lt_T : t₁ < T := lt_of_le_of_ne ht₁_Ioc.2 (fun heq ↦ by linarith [heq ▸ hy1_t₁, hT_neg])
  have hy2_le : y₂ t₁ ≤ 0 := by
    by_contra hpos_v
    push Not at hpos_v
    have htend := hasDerivAt_iff_tendsto_slope.mp (hd₁ t₁ (ht₀.trans_lt ht₁_Ioc.1))
    have hev : slope y₁ t₁ ⁻¹' Ioi (y₂ t₁ / 2) ∈ 𝓝[≠] t₁ :=
      htend (Ioi_mem_nhds (half_lt_self hpos_v))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let τ := max t₀ (t₁ - r / 2)
    have hτ_lt : τ < t₁ := max_lt ht₁_Ioc.1 (by linarith)
    have hτ_ball : τ ∈ Metric.ball t₁ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ_lt)]
      have : t₁ - r / 2 ≤ τ := le_max_right _ _
      linarith
    have hsl : y₂ t₁ / 2 < slope y₁ t₁ τ := hsub ⟨hτ_ball, hτ_lt.ne⟩
    rw [slope_def_field, hy1_t₁, sub_zero] at hsl
    have hden_neg : τ - t₁ < 0 := sub_neg.mpr hτ_lt
    have hmul := mul_lt_mul_of_neg_right hsl hden_neg
    rw [div_mul_cancel₀ _ hden_neg.ne] at hmul
    have hτ_neg : y₁ τ < 0 := by nlinarith [half_pos hpos_v]
    have hτ_pos : 0 < y₁ τ := neg_neg_iff_pos.mp (hbefore τ ⟨le_max_left _ _, hτ_lt⟩)
    linarith
  have hsp := hband0 t₁ (ht₀.trans ht₁_Ioc.1.le) hy1_t₁
  have hy2_neg : y₂ t₁ < 0 := by
    rcases abs_cases (y₂ t₁) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  exact ⟨t₁, ht₁_Ioc.1, ht₁_lt_T, hy1_t₁, hy2_neg⟩

/-- Phase-plane half-oscillation lemma for Na's global backward trajectory. -/
private lemma naExponential_oscillation_step {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (backwardPhaseField naExponentialOmega) univ (1, 0) γ)
    (hH : ∀ t ∈ Ici 0, (γ t).1 ∈ Icc (-1) 1 ∧ (γ t).2 ∈ Icc (-2) 2 ∧
      naMechanicalEnergy (γ t).1 (γ t).2 = naPotential 1) :
    (∀ t₀ ≥ 0, 0 < (γ t₀).1 →
      ∃ t₁ > t₀, ∃ t₂ > t₁, (γ t₁).1 = 0 ∧ (γ t₁).2 < 0 ∧ (γ t₂).1 < 0) ∧
    (∀ t₀ ≥ 0, (γ t₀).1 < 0 →
      ∃ t₁ > t₀, ∃ t₂ > t₁, (γ t₁).1 = 0 ∧ 0 < (γ t₁).2 ∧ 0 < (γ t₂).1) := by
  have hband_speed : ∀ t ≥ 0, |(γ t).1| ≤ 1 / 4 → 1 / 2 < |(γ t).2| := by
    intro t ht habs
    obtain ⟨_, _, hcons⟩ := hH t ht
    have hexp_neg : 3 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hpot_lt : naPotential (γ t).1 < 0.12 := by
      obtain ⟨hlo_u, hhi_u⟩ := abs_le.mp habs
      rcases le_or_gt 0 (γ t).1 with h0 | h0
      · have hle := strictMonoOn_naPotential_Ici.monotoneOn h0 (by norm_num) hhi_u
        have h14 : naPotential (1 / 4) < 0.12 := by rw [naPotential_apply]; linarith
        exact hle.trans_lt h14
      · have hle := strictAntiOn_naPotential_Iic.antitoneOn (by norm_num) h0.le hlo_u
        have hexp_lo : 5 / 4 ≤ Real.exp (1 / 4 : ℝ) := by
          linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        have hm14 : naPotential (-(1 / 4)) < 0.12 := by
          rw [naPotential_apply, neg_neg]; linarith
        exact hle.trans_lt hm14
    have hv_sq : (1 / 2 : ℝ) ^ 2 < (γ t).2 ^ 2 := by
      rw [naMechanicalEnergy_apply] at hcons
      linarith [naPotential_one_bounds.1]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (by norm_num) hv_sq
  have hd1 : ∀ t > 0, HasDerivAt (fun τ ↦ (γ τ).1) (γ t).2 t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ.hasDerivAt ht)
  have hd2 : ∀ t > 0, HasDerivAt (fun τ ↦ (γ τ).2)
      (-(γ t).1 * Real.exp (-(γ t).1)) t := fun t ht ↦ by
    have hd : HasDerivAt (fun τ ↦ (γ τ).2)
        ((backwardPhaseField naExponentialOmega (γ t)).2) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ.hasDerivAt ht)
    exact hd.congr_deriv (by simp [backwardPhaseField_apply, naExponentialOmega_apply])
  have hbnd2 : ∀ t ≥ 0, |(γ t).2| ≤ 2 := fun t ht ↦ abs_le.mpr (hH t ht).2.1
  constructor
  · intro t₀ ht₀ hpos
    have hdrift_pos : ∀ t ≥ 0, 1 / 4 ≤ (γ t).1 →
        -(γ t).1 * Real.exp (-(γ t).1) < -1 / 12 := by
      intro t ht hge
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-(γ t).1) :=
        Real.exp_le_exp.mpr (by linarith [(hH t ht).1.2])
      have hprod : (1 / 4 : ℝ) * Real.exp (-1) ≤ (γ t).1 * Real.exp (-(γ t).1) :=
        mul_le_mul hge hexp_ge (Real.exp_pos _).le (by linarith)
      linarith [Real.exp_neg_one_gt_d9]
    obtain ⟨T, hT_gt, hy1_T⟩ := exists_gt_neg_of_band_and_drift ht₀
      hγ.continuousOn.fst hγ.continuousOn.snd hd1 hd2 hbnd2 hband_speed hdrift_pos
    obtain ⟨t₁, ht₁_gt, ht₁_lt_T, hy1_0, hy2_neg⟩ := first_zero_crossing_of_pos_to_neg
      ht₀ hT_gt hpos hy1_T hγ.continuousOn.fst hd1
      (fun t ht hz ↦ hband_speed t ht (by rw [hz, abs_zero]; norm_num))
    exact ⟨t₁, ht₁_gt, T, ht₁_lt_T, hy1_0, hy2_neg, hy1_T⟩
  · intro t₀ ht₀ hneg
    have hdrift_neg : ∀ t ≥ 0, 1 / 4 ≤ -(γ t).1 →
        -(-(γ t).1 * Real.exp (-(γ t).1)) < -1 / 12 := by
      intro t _ hge
      have hexp_ge : 1 ≤ Real.exp (-(γ t).1) := Real.one_le_exp (by linarith)
      nlinarith
    obtain ⟨T, hT_gt, hy1_T⟩ := exists_gt_neg_of_band_and_drift
      (y₁ := fun τ ↦ -(γ τ).1) (y₂ := fun τ ↦ -(γ τ).2)
      (y₂' := fun τ ↦ -(-(γ τ).1 * Real.exp (-(γ τ).1))) ht₀
      hγ.continuousOn.fst.neg hγ.continuousOn.snd.neg
      (fun t ht ↦ (hd1 t ht).fun_neg) (fun t ht ↦ (hd2 t ht).fun_neg)
      (fun t ht ↦ by rw [abs_neg]; exact hbnd2 t ht)
      (fun t ht habs ↦ by rw [abs_neg] at habs ⊢; exact hband_speed t ht habs)
      hdrift_neg
    obtain ⟨t₁, ht₁_gt, ht₁_lt_T, hy1_0, hy2_neg⟩ := first_zero_crossing_of_pos_to_neg
      (y₁ := fun τ ↦ -(γ τ).1) (y₂ := fun τ ↦ -(γ τ).2)
      ht₀ hT_gt (neg_pos.mpr hneg) hy1_T hγ.continuousOn.fst.neg
      (fun t ht ↦ (hd1 t ht).fun_neg)
      (fun t ht hz ↦ by
        rw [abs_neg]
        exact hband_speed t ht (by rw [neg_eq_zero.mp hz, abs_zero]; norm_num))
    exact ⟨t₁, ht₁_gt, T, ht₁_lt_T, neg_eq_zero.mp hy1_0, neg_neg_iff_pos.mp hy2_neg,
      neg_neg_iff_pos.mp hy1_T⟩

/-- **Existence of a Strictly Increasing Infinite Family of Solutions for Na's Free BVP**:
there exist a strictly increasing sequence $s : \mathbb{N} \to \mathbb{R}$ of positive free
boundaries and profiles $u : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ solving Na's free BVP whose
initial slopes alternate between $+\sqrt{2 - 4 e^{-1}}$ on even indices and $-\sqrt{2 - 4 e^{-1}}$
on odd indices. -/
theorem exists_strictMono_isSecondOrderFreeBVPSol_naExponential :
    ∃ (s : ℕ → ℝ) (u : ℕ → ℝ → ℝ),
      StrictMono s ∧
      (∀ k, 0 < s k ∧ IsSecondOrderFreeBVPSol naExponentialOmega 1 0 0 1 0 (s k) (u k)) ∧
      (∀ m, derivWithin (u (2 * m)) (Icc 0 (s (2 * m))) 0 = naInitSpeed) ∧
      (∀ m, derivWithin (u (2 * m + 1)) (Icc 0 (s (2 * m + 1))) 0 = -naInitSpeed) := by
  classical
  obtain ⟨γ, hγ, hH, _⟩ := exists_global_backward_naExponential
  obtain ⟨hdown, hup⟩ := naExponential_oscillation_step hγ hH
  let stepPos (t₀ : ℝ) : ℝ × ℝ :=
    if h : 0 ≤ t₀ ∧ 0 < (γ t₀).1 then
      let s1 := Classical.choose (hdown t₀ h.1 h.2)
      let hs1 := Classical.choose_spec (hdown t₀ h.1 h.2)
      (s1, Classical.choose hs1.2)
    else (0, 0)
  let stepNeg (t₀ : ℝ) : ℝ × ℝ :=
    if h : 0 ≤ t₀ ∧ (γ t₀).1 < 0 then
      let s2 := Classical.choose (hup t₀ h.1 h.2)
      let hs2 := Classical.choose_spec (hup t₀ h.1 h.2)
      (s2, Classical.choose hs2.2)
    else (0, 0)
  have hstepPos_spec : ∀ {t₀ : ℝ}, 0 ≤ t₀ → 0 < (γ t₀).1 →
      t₀ < (stepPos t₀).1 ∧ (stepPos t₀).1 < (stepPos t₀).2 ∧
        (γ (stepPos t₀).1).1 = 0 ∧ (γ (stepPos t₀).1).2 < 0 ∧
        (γ (stepPos t₀).2).1 < 0 := by
    intro t₀ ht₀ hpos
    have h : 0 ≤ t₀ ∧ 0 < (γ t₀).1 := ⟨ht₀, hpos⟩
    have hdef : stepPos t₀ =
        (Classical.choose (hdown t₀ h.1 h.2),
          Classical.choose (Classical.choose_spec (hdown t₀ h.1 h.2)).2) :=
      dite_eq_left h
    rw [hdef]
    let hs1 := Classical.choose_spec (hdown t₀ h.1 h.2)
    let ht2 := Classical.choose_spec hs1.2
    exact ⟨hs1.1, ht2.1, ht2.2.1, ht2.2.2.1, ht2.2.2.2⟩
  have hstepNeg_spec : ∀ {t₀ : ℝ}, 0 ≤ t₀ → (γ t₀).1 < 0 →
      t₀ < (stepNeg t₀).1 ∧ (stepNeg t₀).1 < (stepNeg t₀).2 ∧
        (γ (stepNeg t₀).1).1 = 0 ∧ 0 < (γ (stepNeg t₀).1).2 ∧
        0 < (γ (stepNeg t₀).2).1 := by
    intro t₀ ht₀ hneg
    have h : 0 ≤ t₀ ∧ (γ t₀).1 < 0 := ⟨ht₀, hneg⟩
    have hdef : stepNeg t₀ =
        (Classical.choose (hup t₀ h.1 h.2),
          Classical.choose (Classical.choose_spec (hup t₀ h.1 h.2)).2) :=
      dite_eq_left h
    rw [hdef]
    let hs2 := Classical.choose_spec (hup t₀ h.1 h.2)
    let ht3 := Classical.choose_spec hs2.2
    exact ⟨hs2.1, ht3.1, ht3.2.1, ht3.2.2.1, ht3.2.2.2⟩
  let nextAnchor (t : ℝ) : ℝ := (stepNeg (stepPos t).2).2
  let anchor (m : ℕ) : ℝ := nextAnchor^[m] 0
  have hanchor_zero : anchor 0 = 0 := rfl
  have hanchor_succ : ∀ m, anchor (m + 1) = (stepNeg (stepPos (anchor m)).2).2 :=
    fun m ↦ Function.iterate_succ_apply' nextAnchor m 0
  have hanchor : ∀ m, 0 ≤ anchor m ∧ 0 < (γ (anchor m)).1 := by
    intro m
    induction m with
    | zero =>
        rw [hanchor_zero, hγ.apply_zero]
        exact ⟨le_rfl, zero_lt_one⟩
    | succ m ih =>
        rw [hanchor_succ]
        obtain ⟨hs1_gt, ht2_gt, _, _, ht2_neg⟩ := hstepPos_spec ih.1 ih.2
        have ht2_ge : 0 ≤ (stepPos (anchor m)).2 := by linarith [ih.1]
        obtain ⟨hs2_gt, ht3_gt, _, _, ht3_pos⟩ := hstepNeg_spec ht2_ge ht2_neg
        exact ⟨by linarith, ht3_pos⟩
  let s : ℕ → ℝ := fun k ↦
    if k % 2 = 0 then (stepPos (anchor (k / 2))).1
    else (stepNeg (stepPos (anchor (k / 2))).2).1
  let u : ℕ → ℝ → ℝ := fun k x ↦ (γ (s k - x)).1
  have hs_even : ∀ m, s (2 * m) = (stepPos (anchor m)).1 := fun m ↦ by simp [s]
  have hs_odd : ∀ m, s (2 * m + 1) = (stepNeg (stepPos (anchor m)).2).1 := fun m ↦ by
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp [s, hmod, hdiv]
  have hstep_lt : ∀ k, s k < s (k + 1) := by
    intro k
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [hs_even m, hs_odd m]
      obtain ⟨h0, hp⟩ := hanchor m
      obtain ⟨_, ht2_gt, _, _, ht2_neg⟩ := hstepPos_spec h0 hp
      obtain ⟨hs2_gt, _, _, _, _⟩ := hstepNeg_spec (by linarith) ht2_neg
      linarith
    · rw [hs_odd m, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, hs_even (m + 1)]
      obtain ⟨h0, hp⟩ := hanchor m
      obtain ⟨_, ht2_gt, _, _, ht2_neg⟩ := hstepPos_spec h0 hp
      obtain ⟨_, ht3_gt, _, _, _⟩ := hstepNeg_spec (by linarith) ht2_neg
      have hs_next : anchor (m + 1) < (stepPos (anchor (m + 1))).1 :=
        (hstepPos_spec (hanchor (m + 1)).1 (hanchor (m + 1)).2).1
      rw [← hanchor_succ] at ht3_gt
      exact ht3_gt.trans hs_next
  have hstrict : StrictMono s := strictMono_nat_of_lt_succ hstep_lt
  have hs0_pos : 0 < s 0 := by
    have h0 : anchor 0 < (stepPos (anchor 0)).1 :=
      (hstepPos_spec (hanchor 0).1 (hanchor 0).2).1
    have hs0_eq : s 0 = (stepPos (anchor 0)).1 := hs_even 0
    rw [hs0_eq]
    linarith [hanchor_zero]
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hs0_pos
    · exact hs0_pos.trans (hstrict hk)
  have hs_zero : ∀ k, (γ (s k)).1 = 0 := by
    intro k
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [hs_even m]
      exact (hstepPos_spec (hanchor m).1 (hanchor m).2).2.2.1
    · rw [hs_odd m]
      obtain ⟨h0, hp⟩ := hanchor m
      obtain ⟨_, ht2_gt, _, _, ht2_neg⟩ := hstepPos_spec h0 hp
      exact (hstepNeg_spec (by linarith) ht2_neg).2.2.1
  have hγ_sk : ∀ k, ODE.IsLocalForwardODESol (backwardPhaseField naExponentialOmega) univ
      (1, -(0 : ℝ)) (s k) γ := fun k ↦ by
    simpa only [neg_zero] using hγ.restrict_Icc (hs_pos k).le
  have hsol_all : ∀ k, IsSecondOrderFreeBVPSol naExponentialOmega 1 0 0 1 0 (s k) (u k) := by
    intro k
    have hright := isRightFreeBoundaryODESol_of_isLocalForwardODESol_backward
      (sStar := s k) (hγ_sk k) (hs_pos k)
    rw [sub_self] at hright
    refine isSecondOrderFreeBVPSol_iff_rightODESol.mpr ⟨hright, ?_⟩
    simp [u, leftBoundaryEval_apply, hs_zero k]
  refine ⟨s, u, hstrict, fun k ↦ ⟨hs_pos k, hsol_all k⟩, ?_, ?_⟩
  · intro m
    have hm_pos := hs_pos (2 * m)
    have hmem0 : (0 : ℝ) ∈ Icc (s (2 * m) - s (2 * m)) (s (2 * m)) := by
      rw [sub_self]; exact ⟨le_rfl, hm_pos.le⟩
    have hd0 := derivWithin_of_isLocalForwardODESol_backward (sStar := s (2 * m))
      (hγ_sk (2 * m)) hm_pos hmem0
    rw [sub_self, sub_zero] at hd0
    have hy2_neg : (γ (s (2 * m))).2 < 0 := by
      rw [hs_even m]
      exact (hstepPos_spec (hanchor m).1 (hanchor m).2).2.2.2.1
    have hpos_slope : 0 < derivWithin (u (2 * m)) (Icc 0 (s (2 * m))) 0 := by
      change 0 < derivWithin (fun y ↦ (γ (s (2 * m) - y)).1) (Icc 0 (s (2 * m))) 0
      rw [hd0]
      linarith
    rcases naExponential_initSlope_eq_or_neg (hsol_all (2 * m)) with heq | heq
    · exact heq
    · exfalso; linarith [naInitSpeed_pos]
  · intro m
    have hm_pos := hs_pos (2 * m + 1)
    have hmem0 : (0 : ℝ) ∈ Icc (s (2 * m + 1) - s (2 * m + 1)) (s (2 * m + 1)) := by
      rw [sub_self]; exact ⟨le_rfl, hm_pos.le⟩
    have hd0 := derivWithin_of_isLocalForwardODESol_backward (sStar := s (2 * m + 1))
      (hγ_sk (2 * m + 1)) hm_pos hmem0
    rw [sub_self, sub_zero] at hd0
    have hy2_pos : 0 < (γ (s (2 * m + 1))).2 := by
      rw [hs_odd m]
      obtain ⟨h0, hp⟩ := hanchor m
      obtain ⟨_, ht2_gt, _, _, ht2_neg⟩ := hstepPos_spec h0 hp
      exact (hstepNeg_spec (by linarith) ht2_neg).2.2.2.1
    have hneg_slope : derivWithin (u (2 * m + 1)) (Icc 0 (s (2 * m + 1))) 0 < 0 := by
      change derivWithin (fun y ↦ (γ (s (2 * m + 1) - y)).1) (Icc 0 (s (2 * m + 1))) 0 < 0
      rw [hd0]
      linarith
    rcases naExponential_initSlope_eq_or_neg (hsol_all (2 * m + 1)) with heq | heq
    · exfalso; linarith [naInitSpeed_pos]
    · exact heq

/-- Set of all free boundaries $s > 0$ admitting a solution $u$ of Na's exponential-force free BVP.
-/
def naExponentialFreeBoundarySet : Set ℝ :=
  {s : ℝ | ∃ u, IsSecondOrderFreeBVPSol naExponentialOmega 1 0 0 1 0 s u}

/-- Defining equation for `naExponentialFreeBoundarySet`. -/
theorem naExponentialFreeBoundarySet_def :
    naExponentialFreeBoundarySet =
      {s : ℝ | ∃ u, IsSecondOrderFreeBVPSol naExponentialOmega 1 0 0 1 0 s u} :=
  rfl

@[simp, grind =]
lemma mem_naExponentialFreeBoundarySet_iff {s : ℝ} :
    s ∈ naExponentialFreeBoundarySet ↔
      ∃ u, IsSecondOrderFreeBVPSol naExponentialOmega 1 0 0 1 0 s u :=
  Iff.rfl

/-- **Countably Infinite Multiplicity for Na's Exponential-Force Free BVP**: the set of free
boundaries admitting a solution of Na's free BVP is both countable (`Set.Countable`) and infinite
(`Set.Infinite`), and at every fixed $s \in \text{naExponentialFreeBoundarySet}$ the solution
profile on $[0, s]$ is uniquely determined. -/
theorem countable_and_infinite_naExponential_freeBoundaries :
    naExponentialFreeBoundarySet.Countable ∧
      naExponentialFreeBoundarySet.Infinite ∧
      ∀ s ∈ naExponentialFreeBoundarySet, ∀ u₁ u₂,
        IsSecondOrderFreeBVPSol naExponentialOmega 1 0 0 1 0 s u₁ →
        IsSecondOrderFreeBVPSol naExponentialOmega 1 0 0 1 0 s u₂ →
          EqOn u₁ u₂ (Icc 0 s) := by
  classical
  obtain ⟨γ, hγ, _, _⟩ := exists_global_backward_naExponential
  have hΩ_cont := locallyLipschitz_naExponentialOmega.continuous
  have hlip : LocallyLipschitzOn univ (backwardPhaseField naExponentialOmega) :=
    (locallyLipschitz_backwardPhaseField
      exists_lipschitzOnWith_naExponentialOmega).locallyLipschitzOn
  have hprof_eq_γ : ∀ {s : ℝ} {u : ℝ → ℝ},
      IsSecondOrderFreeBVPSol naExponentialOmega 1 0 0 1 0 s u →
      (∀ x ∈ Icc 0 s, u x = (γ (s - x)).1) ∧ (γ s).1 = 0 ∧ |(γ s).2| = naInitSpeed := by
    intro s u hsol
    have hback := isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol hΩ_cont
      hsol.to_isRightFreeBoundaryODESol
    simp only [sub_zero, neg_zero] at hback
    have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hlip hback (hγ.restrict_Icc hsol.pos.le)
    have hu_eq : ∀ x ∈ Icc 0 s, u x = (γ (s - x)).1 := fun x hx ↦ by
      have ht : s - x ∈ Icc 0 s := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simpa using congr_arg Prod.fst (heq ht)
    have hu0 : u 0 = 0 := by simpa [leftBoundaryEval_apply] using hsol.left_boundary
    have hγs1 : (γ s).1 = 0 := by simpa [hu0] using (hu_eq 0 ⟨le_rfl, hsol.pos.le⟩).symm
    have hγs2 : -(derivWithin u (Icc 0 s) 0) = (γ s).2 := by
      have hs_mem : s ∈ Icc 0 s := ⟨hsol.pos.le, le_rfl⟩
      simpa [sub_self] using congr_arg Prod.snd (heq hs_mem)
    have habs : |(γ s).2| = naInitSpeed := by
      rw [← hγs2, abs_neg]
      rcases naExponential_initSlope_eq_or_neg hsol with h1 | h1
      · rw [h1, abs_of_pos naInitSpeed_pos]
      · rw [h1, abs_neg, abs_of_pos naInitSpeed_pos]
    exact ⟨hu_eq, hγs1, habs⟩
  have hisol : ∀ s ∈ naExponentialFreeBoundarySet,
      ∃ r > 0, ∀ s' ∈ naExponentialFreeBoundarySet, s' ∈ Metric.ball s r → s' = s := by
    rintro s ⟨u, hsol⟩
    obtain ⟨_, hγs1, hγs2⟩ := hprof_eq_γ hsol
    have hd1 : HasDerivAt (fun τ ↦ (γ τ).1) (γ s).2 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ.hasDerivAt hsol.pos)
    have htend := hasDerivAt_iff_tendsto_slope.mp hd1
    have hev : slope (fun τ ↦ (γ τ).1) s ⁻¹' Metric.ball ((γ s).2) (naInitSpeed / 2) ∈ 𝓝[≠] s :=
      htend (Metric.ball_mem_nhds _ (half_pos naInitSpeed_pos))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨r, hr, fun s' ⟨u', hsol'⟩ hs' ↦ ?_⟩
    by_contra hne
    obtain ⟨_, hγs'1, _⟩ := hprof_eq_γ hsol'
    have hsl_mem : slope (fun τ ↦ (γ τ).1) s s' ∈ Metric.ball ((γ s).2) (naInitSpeed / 2) :=
      hsub ⟨hs', hne⟩
    rw [slope_def_field, hγs'1, hγs1, sub_zero, zero_div, Metric.mem_ball, Real.dist_eq,
      zero_sub, abs_neg, hγs2] at hsl_mem
    linarith [naInitSpeed_pos]
  choose rad hrad_pos hrad_isol using fun s : naExponentialFreeBoundarySet ↦ hisol s.1 s.2
  have hdisj : Pairwise (Disjoint on fun s : naExponentialFreeBoundarySet ↦
      Metric.ball s.1 (rad s / 2)) := by
    intro s₁ s₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (Subtype.ext ?_)
    rw [Metric.mem_ball] at hz₁ hz₂
    rcases le_total (rad s₁) (rad s₂) with hle | hle
    · refine hrad_isol s₂ s₁.1 s₁.2 ?_
      rw [Metric.mem_ball]
      calc dist s₁.1 s₂.1 ≤ dist s₁.1 z + dist z s₂.1 := dist_triangle _ _ _
        _ = dist z s₁.1 + dist z s₂.1 := by rw [dist_comm s₁.1 z]
        _ < rad s₁ / 2 + rad s₂ / 2 := add_lt_add hz₁ hz₂
        _ ≤ rad s₂ := by linarith
    · refine (hrad_isol s₁ s₂.1 s₂.2 ?_).symm
      rw [Metric.mem_ball]
      calc dist s₂.1 s₁.1 ≤ dist s₂.1 z + dist z s₁.1 := dist_triangle _ _ _
        _ = dist z s₂.1 + dist z s₁.1 := by rw [dist_comm s₂.1 z]
        _ < rad s₂ / 2 + rad s₁ / 2 := add_lt_add hz₂ hz₁
        _ ≤ rad s₁ := by linarith
  have hcnt_sub : Countable naExponentialFreeBoundarySet :=
    hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
      (fun s ↦ Metric.nonempty_ball.mpr (half_pos (hrad_pos s)))
  obtain ⟨sSeq, uSeq, hstrict, hsolSeq, _, _⟩ :=
    exists_strictMono_isSecondOrderFreeBVPSol_naExponential
  have hinf : naExponentialFreeBoundarySet.Infinite :=
    Set.infinite_of_injective_forall_mem hstrict.injective fun k ↦ ⟨uSeq k, (hsolSeq k).2⟩
  refine ⟨Set.countable_coe_iff.mp hcnt_sub, hinf, fun s _ u₁ u₂ h₁ h₂ x hx ↦ ?_⟩
  rw [(hprof_eq_γ h₁).1 x hx, (hprof_eq_γ h₂).1 x hx]

end Papers.arxiv_2003_05485
