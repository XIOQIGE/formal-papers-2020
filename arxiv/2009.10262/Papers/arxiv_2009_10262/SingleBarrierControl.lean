module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Andrew W. Singletary,
   Gabor Orosz, Aaron D. Ames, "Safety-Critical Control of Compartmental Epidemiological Models
   with Measurement Delays", arXiv:2009.10262 (v2), https://arxiv.org/abs/2009.10262, DOI:
   https://doi.org/10.1109/LCSYS.2020.3040948. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_10262.CompartmentalModel
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Delay-Free Single-Compartment Safety-Critical Control

Formalizes the scalar minimum-norm quadratic-program control barrier function (CBF) controller
and its ReLU closed form (Eqs. (8), (12), and (13)), forward invariance and optimality for a
single multiplicative compartment (**Theorem 1**, Section III-A), dynamic extension and forward
invariance for a single outlet compartment (**Theorem 2**, Section III-B), and the explicit
feedback laws for the SIR infected compartment (Eq. (14)) and SIHRD hospitalized and deceased
compartments (Eqs. (23) and (24)).

## Main declarations

* `Papers.arxiv_2009_10262.relu`, `Papers.arxiv_2009_10262.minNormBarrierController`:
  rectified linear unit and scalar min-norm QP barrier controller.
* `Papers.arxiv_2009_10262.phiMulti`, `Papers.arxiv_2009_10262.controllerMulti`,
  `Papers.arxiv_2009_10262.multiplicative_compartment_safe`: multiplicative compartment CBF
  controller and **Theorem 1**.
* `Papers.arxiv_2009_10262.lieDeriv`, `Papers.arxiv_2009_10262.extendedBarrier`,
  `Papers.arxiv_2009_10262.phiOutlet`, `Papers.arxiv_2009_10262.controllerOutlet`,
  `Papers.arxiv_2009_10262.outlet_compartment_safe`: extended CBF controller and **Theorem 2**.
* `Papers.arxiv_2009_10262.sirControllerI`, `Papers.arxiv_2009_10262.sihrdControllerH`,
  `Papers.arxiv_2009_10262.sihrdControllerD`: closed-form SIR and SIHRD safety controllers.

## Source correspondence

* `arXiv:2009.10262v2` (`lcss_acc.tex`), Section III-A: Theorem 1 (Eqs. (8)–(13)) and SIR
  controller (Eq. (14)).
* `arXiv:2009.10262v2` (`lcss_acc.tex`), Section III-B: Theorem 2 (Eqs. (16)–(22)) and SIHRD
  controllers (Eqs. (23) and (24)).
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2009_10262

/-! ## 1. Rectified Linear Unit and Scalar Min-Norm QP Barrier Controller -/

/-- Rectified linear unit $\mathrm{ReLU}(y) = \max\{0, y\}$ (Eq. (8)). -/
def relu (y : ℝ) : ℝ :=
  max 0 y

/-- Defining identity for `relu`. -/
theorem relu_def (y : ℝ) : relu y = max 0 y := rfl

@[simp]
theorem relu_of_nonpos {y : ℝ} (hy : y ≤ 0) : relu y = 0 :=
  max_eq_left hy

@[simp]
theorem relu_of_nonneg {y : ℝ} (hy : 0 ≤ y) : relu y = y :=
  max_eq_right hy

theorem relu_nonneg (y : ℝ) : 0 ≤ relu y :=
  le_max_left 0 y

theorem le_relu_self (y : ℝ) : y ≤ relu y :=
  le_max_right 0 y

/-- Closed-form scalar min-norm QP barrier controller
`-\mathrm{sign}(\gamma)\,\mathrm{ReLU}(\varphi / |\gamma|)` (Eqs. (8) and (16)). -/
noncomputable def minNormBarrierController (phi gamma : ℝ) : ℝ :=
  -Real.sign gamma * relu (phi / |gamma|)

/-- Defining identity for `minNormBarrierController`. -/
theorem minNormBarrierController_def (phi gamma : ℝ) :
    minNormBarrierController phi gamma = -Real.sign gamma * relu (phi / |gamma|) := rfl

/-- Piecewise equivalence between the ReLU form (Eq. (8)) and the explicit KKT solution (Eq. (13))
when `gamma ≠ 0`. -/
theorem minNormBarrierController_eq_piecewise (phi : ℝ) {gamma : ℝ} (hgamma : gamma ≠ 0) :
    minNormBarrierController phi gamma = if 0 ≤ -phi then 0 else -phi / gamma := by
  rw [minNormBarrierController_def]
  split_ifs with hphi
  · have hdiv : phi / |gamma| ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg gamma)
    rw [relu_of_nonpos hdiv, mul_zero]
  · have hpos : 0 < phi := by linarith
    have hdiv : 0 ≤ phi / |gamma| := div_nonneg hpos.le (abs_nonneg gamma)
    rw [relu_of_nonneg hdiv]
    rcases lt_or_gt_of_ne hgamma with hneg | hpos_g
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
      field_simp [hgamma]
    · rw [Real.sign_of_pos hpos_g, abs_of_pos hpos_g]
      field_simp [hgamma]

/-- Feasibility of `minNormBarrierController phi gamma` for the affine safety inequality
`-\varphi - \gamma u \ge 0` (Eqs. (11) and (20)). -/
theorem minNormBarrierController_feasible (phi : ℝ) {gamma : ℝ} (hgamma : gamma ≠ 0) :
    0 ≤ -phi - gamma * minNormBarrierController phi gamma := by
  rw [minNormBarrierController_eq_piecewise phi hgamma]
  split_ifs with hphi
  · linarith
  · rw [mul_div_cancel₀ (-phi) hgamma, sub_self]

/-- Minimum-norm optimality of `minNormBarrierController phi gamma` among all inputs satisfying
`-\varphi - \gamma u \ge 0` (Eqs. (12) and (21)). -/
theorem minNormBarrierController_min_norm (phi : ℝ) {gamma u : ℝ} (hgamma : gamma ≠ 0)
    (hu : 0 ≤ -phi - gamma * u) :
    (minNormBarrierController phi gamma) ^ 2 ≤ u ^ 2 := by
  rw [minNormBarrierController_eq_piecewise phi hgamma]
  split_ifs with hphi
  · simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using sq_nonneg u
  · have hphi_pos : 0 < phi := by linarith
    have h1 : phi ≤ -gamma * u := by linarith
    have hsq : phi ^ 2 ≤ (-gamma * u) ^ 2 := by nlinarith
    have hg2 : 0 < gamma ^ 2 := sq_pos_of_ne_zero hgamma
    have hmul : (-phi / gamma) ^ 2 * gamma ^ 2 ≤ u ^ 2 * gamma ^ 2 := by
      have hid : (-phi / gamma) ^ 2 * gamma ^ 2 = phi ^ 2 := by
        field_simp [hgamma]
      nlinarith [show (-gamma * u) ^ 2 = u ^ 2 * gamma ^ 2 by ring]
    exact le_of_mul_le_mul_right hmul hg2

/-- Uniqueness of the minimum-norm optimizer: equality `u ^ 2 = (minNormBarrierController ...) ^ 2`
holds for a feasible input `u` if and only if `u = minNormBarrierController phi gamma`. -/
theorem minNormBarrierController_norm_sq_eq_iff (phi : ℝ) {gamma u : ℝ} (hgamma : gamma ≠ 0)
    (hu : 0 ≤ -phi - gamma * u) :
    u ^ 2 = (minNormBarrierController phi gamma) ^ 2 ↔ u = minNormBarrierController phi gamma := by
  refine ⟨fun hsq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [minNormBarrierController_eq_piecewise phi hgamma] at hsq ⊢
  split_ifs at hsq ⊢ with hphi
  · exact sq_eq_zero_iff.mp (by simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using hsq)
  · have hphi_pos : 0 < phi := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
    · rfl
    · exfalso
      rw [hneg] at hu
      have hcancel : gamma * -(-phi / gamma) = phi := by field_simp [hgamma]
      linarith

/-! ## 2. Theorem 1: Safety Guarantees for Multiplicative Compartments -/

section Multiplicative

variable {n m : ℕ}

/-- Drift term $\varphi_i(w) = f_i(w) - \alpha (C_i - w_i)$ for the `i`-th multiplicative
compartment (Eq. (9)). -/
def phiMulti (sys : CompartmentalSystem n m) (i : Fin n) (C α : ℝ) (w : Fin n → ℝ) : ℝ :=
  sys.f w i - α * (C - w i)

theorem phiMulti_def (sys : CompartmentalSystem n m) (i : Fin n) (C α : ℝ) (w : Fin n → ℝ) :
    phiMulti sys i C α w = sys.f w i - α * (C - w i) := rfl

@[simp]
theorem phiMulti_apply (sys : CompartmentalSystem n m) (i : Fin n) (C α : ℝ) (w : Fin n → ℝ) :
    phiMulti sys i C α w = sys.f w i - α * (C - w i) := rfl

/-- Safety-critical active intervention controller $A_i(x)$ keeping the `i`-th multiplicative
compartment below `C` (Eq. (8)). -/
noncomputable def controllerMulti (sys : CompartmentalSystem n m) (i : Fin n) (C α : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  minNormBarrierController (phiMulti sys i C α x.1) (sys.g x.1 i)

theorem controllerMulti_def (sys : CompartmentalSystem n m) (i : Fin n) (C α : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    controllerMulti sys i C α x =
      minNormBarrierController (phiMulti sys i C α x.1) (sys.g x.1 i) := rfl

@[simp]
theorem controllerMulti_apply (sys : CompartmentalSystem n m) (i : Fin n) (C α : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    controllerMulti sys i C α x =
      minNormBarrierController (phiMulti sys i C α x.1) (sys.g x.1 i) := rfl

/-- Piecewise KKT expression (Eq. (13)) for `controllerMulti`. -/
theorem controllerMulti_eq_piecewise (sys : CompartmentalSystem n m) (i : Fin n) (C α : ℝ)
    {x : (Fin n → ℝ) × (Fin m → ℝ)} (hg : sys.g x.1 i ≠ 0) :
    controllerMulti sys i C α x =
      if 0 ≤ -phiMulti sys i C α x.1 then 0 else -phiMulti sys i C α x.1 / sys.g x.1 i :=
  minNormBarrierController_eq_piecewise (phiMulti sys i C α x.1) hg

/-- `controllerMulti` satisfies the multiplicative CBF safety inequality (Eq. (11)). -/
theorem controllerMulti_safetyCondition (sys : CompartmentalSystem n m) (i : Fin n) (C α : ℝ)
    {x : (Fin n → ℝ) × (Fin m → ℝ)} (hg : sys.g x.1 i ≠ 0) :
    0 ≤ -phiMulti sys i C α x.1 - sys.g x.1 i * controllerMulti sys i C α x :=
  minNormBarrierController_feasible (phiMulti sys i C α x.1) hg

/-- `controllerMulti` has minimum squared norm among all inputs satisfying Eq. (11) (Eq. (12)). -/
theorem controllerMulti_min_norm (sys : CompartmentalSystem n m) (i : Fin n) (C α : ℝ)
    {x : (Fin n → ℝ) × (Fin m → ℝ)} (hg : sys.g x.1 i ≠ 0) {u : ℝ}
    (hu : 0 ≤ -phiMulti sys i C α x.1 - sys.g x.1 i * u) :
    (controllerMulti sys i C α x) ^ 2 ≤ u ^ 2 :=
  minNormBarrierController_min_norm (phiMulti sys i C α x.1) hg hu

private lemma hasDerivWithinAt_fst_coord
    {v : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ))}
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ (x τ).1 i) ((v (x s)).1 i) (Ici s) s :=
  (((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
    ((hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)))

/-- **Theorem 1** (Section III-A): under the closed-loop controller
`controllerMulti sys i C α` with `0 < α` and `g_i(w) ≠ 0` on `Ω`, the safe set
`{x | C - w_i ≥ 0}` of the `i`-th multiplicative compartment is forward invariant on `Ω`. -/
theorem multiplicative_compartment_safe (sys : CompartmentalSystem n m) (i : Fin n) (C α : ℝ)
    (_hα : 0 < α) (Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))) (hg : ∀ x ∈ Ω, sys.g x.1 i ≠ 0) :
    ODE.IsForwardInvariantOn (sys.closedLoopField (controllerMulti sys i C α)) Ω
      (safeSet (multiplicativeBarrier i C)) := by
  intro x₀ hx₀ x hx t ht
  let V : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun y ↦ -multiplicativeBarrier i C y
  have hV_cont : ContinuousOn (V ∘ x) (Ici 0) :=
    ((continuous_const.sub ((continuous_apply i).comp continuous_fst)).neg).comp_continuousOn
      hx.continuousOn
  have hV_deriv : ∀ s, 0 ≤ s →
      HasDerivWithinAt (V ∘ x)
        (((sys.closedLoopField (controllerMulti sys i C α) (x s)).1 i)) (Ici s) s := by
    intro s hs
    simpa only [Function.comp_def, V, multiplicativeBarrier_apply, neg_sub] using
      (hasDerivWithinAt_fst_coord hx i hs).sub_const C
  have hV_le : ∀ s, 0 ≤ s →
      ((sys.closedLoopField (controllerMulti sys i C α) (x s)).1 i) ≤ -α * V (x s) := by
    intro s hs
    have hsafe := controllerMulti_safetyCondition sys i C α (hg (x s) (hx.mem_domain hs))
    rw [CompartmentalSystem.closedLoopField_fst]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, phiMulti_apply, V,
      multiplicativeBarrier_apply] at hsafe ⊢
    linarith
  have hdecay := (ODE.barrier_le_mul_exp_of_hasDerivWithinAt hV_cont hV_deriv hV_le ht).1
  have hx₀_nonpos : V (x 0) ≤ 0 := by
    rw [hx.apply_zero]
    simp only [V, multiplicativeBarrier_apply, mem_safeSet_iff] at hx₀ ⊢
    linarith
  have hxt_nonpos : V (x t) ≤ 0 :=
    hdecay.trans (mul_nonpos_of_nonpos_of_nonneg hx₀_nonpos (Real.exp_pos _).le)
  simp only [V, multiplicativeBarrier_apply, mem_safeSet_iff] at hxt_nonpos ⊢
  linarith

end Multiplicative

/-! ## 3. Theorem 2: Safety Guarantees for Outlet Compartments -/

section Outlet

/-- Directional (Lie) derivative $L_v \varphi(x) = D\varphi(x)\,v(x)$ on a real normed space. -/
noncomputable def lieDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (v : E → E) (x : E) : ℝ :=
  fderiv ℝ φ x (v x)

theorem lieDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (v : E → E) (x : E) :
    lieDeriv φ v x = fderiv ℝ φ x (v x) := rfl

@[simp]
theorem lieDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (v : E → E) (x : E) :
    lieDeriv φ v x = fderiv ℝ φ x (v x) := rfl

variable {n m : ℕ}

/-- Extended control barrier function $h^{\rm e}(x) = -(q_j(w) + r_j(z)) + \alpha(C_j - z_j)$
for the `j`-th outlet compartment (Eq. (18)). -/
def extendedBarrier (sys : CompartmentalSystem n m) (j : Fin m) (C α : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  -(sys.q x.1 j + sys.r x.2 j) + α * (C - x.2 j)

theorem extendedBarrier_def (sys : CompartmentalSystem n m) (j : Fin m) (C α : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    extendedBarrier sys j C α x = -(sys.q x.1 j + sys.r x.2 j) + α * (C - x.2 j) := rfl

@[simp]
theorem extendedBarrier_apply (sys : CompartmentalSystem n m) (j : Fin m) (C α : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    extendedBarrier sys j C α x = -(sys.q x.1 j + sys.r x.2 j) + α * (C - x.2 j) := rfl

/-- Extended drift term $\varphi_j^{\rm e}(x)$ (Eq. (17)) for the `j`-th outlet compartment. -/
noncomputable def phiOutlet (sys : CompartmentalSystem n m) (j : Fin m) (C α αe : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  lieDeriv (fun w ↦ sys.q w j) sys.f x.1 +
    lieDeriv (fun z ↦ sys.r z j) (fun z ↦ sys.q x.1 + sys.r z) x.2 +
    (α + αe) * (sys.q x.1 j + sys.r x.2 j) - αe * α * (C - x.2 j)

theorem phiOutlet_def (sys : CompartmentalSystem n m) (j : Fin m) (C α αe : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    phiOutlet sys j C α αe x =
      lieDeriv (fun w ↦ sys.q w j) sys.f x.1 +
        lieDeriv (fun z ↦ sys.r z j) (fun z ↦ sys.q x.1 + sys.r z) x.2 +
        (α + αe) * (sys.q x.1 j + sys.r x.2 j) - αe * α * (C - x.2 j) := rfl

@[simp]
theorem phiOutlet_apply (sys : CompartmentalSystem n m) (j : Fin m) (C α αe : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    phiOutlet sys j C α αe x =
      lieDeriv (fun w ↦ sys.q w j) sys.f x.1 +
        lieDeriv (fun z ↦ sys.r z j) (fun z ↦ sys.q x.1 + sys.r z) x.2 +
        (α + αe) * (sys.q x.1 j + sys.r x.2 j) - αe * α * (C - x.2 j) := rfl

/-- Safety-critical active intervention controller $A_j(x)$ keeping the `j`-th outlet
compartment below `C` (Eq. (16)). -/
noncomputable def controllerOutlet (sys : CompartmentalSystem n m) (j : Fin m) (C α αe : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  minNormBarrierController (phiOutlet sys j C α αe x)
    (lieDeriv (fun w ↦ sys.q w j) sys.g x.1)

theorem controllerOutlet_def (sys : CompartmentalSystem n m) (j : Fin m) (C α αe : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    controllerOutlet sys j C α αe x =
      minNormBarrierController (phiOutlet sys j C α αe x)
        (lieDeriv (fun w ↦ sys.q w j) sys.g x.1) := rfl

@[simp]
theorem controllerOutlet_apply (sys : CompartmentalSystem n m) (j : Fin m) (C α αe : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    controllerOutlet sys j C α αe x =
      minNormBarrierController (phiOutlet sys j C α αe x)
        (lieDeriv (fun w ↦ sys.q w j) sys.g x.1) := rfl

/-- Piecewise KKT expression (Eq. (22)) for `controllerOutlet`. -/
theorem controllerOutlet_eq_piecewise (sys : CompartmentalSystem n m) (j : Fin m) (C α αe : ℝ)
    {x : (Fin n → ℝ) × (Fin m → ℝ)} (hLg : lieDeriv (fun w ↦ sys.q w j) sys.g x.1 ≠ 0) :
    controllerOutlet sys j C α αe x =
      if 0 ≤ -phiOutlet sys j C α αe x then 0
      else -phiOutlet sys j C α αe x / lieDeriv (fun w ↦ sys.q w j) sys.g x.1 :=
  minNormBarrierController_eq_piecewise (phiOutlet sys j C α αe x) hLg

/-- `controllerOutlet` satisfies the extended CBF safety inequality (Eq. (20)). -/
theorem controllerOutlet_safetyCondition (sys : CompartmentalSystem n m) (j : Fin m)
    (C α αe : ℝ) {x : (Fin n → ℝ) × (Fin m → ℝ)}
    (hLg : lieDeriv (fun w ↦ sys.q w j) sys.g x.1 ≠ 0) :
    0 ≤ -phiOutlet sys j C α αe x -
      lieDeriv (fun w ↦ sys.q w j) sys.g x.1 * controllerOutlet sys j C α αe x :=
  minNormBarrierController_feasible (phiOutlet sys j C α αe x) hLg

/-- `controllerOutlet` has minimum squared norm among all inputs satisfying Eq. (20)
(Eq. (21)). -/
theorem controllerOutlet_min_norm (sys : CompartmentalSystem n m) (j : Fin m) (C α αe : ℝ)
    {x : (Fin n → ℝ) × (Fin m → ℝ)} (hLg : lieDeriv (fun w ↦ sys.q w j) sys.g x.1 ≠ 0)
    {u : ℝ} (hu : 0 ≤ -phiOutlet sys j C α αe x -
      lieDeriv (fun w ↦ sys.q w j) sys.g x.1 * u) :
    (controllerOutlet sys j C α αe x) ^ 2 ≤ u ^ 2 :=
  minNormBarrierController_min_norm (phiOutlet sys j C α αe x) hLg hu

private lemma hasDerivWithinAt_fst_vec
    {v : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ))}
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ (x τ).1) (v (x s)).1 (Ici s) s :=
  (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
    ((hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs))

private lemma hasDerivWithinAt_snd_vec
    {v : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ))}
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ (x τ).2) (v (x s)).2 (Ici s) s :=
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
    ((hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs))

private lemma hasDerivWithinAt_snd_coord
    {v : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ))}
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) (j : Fin m) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ (x τ).2 j) ((v (x s)).2 j) (Ici s) s :=
  (((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
    ((hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)))

/-- **Theorem 2** (Section III-B): under the closed-loop controller
`controllerOutlet sys j C α αe` with `0 < α`, `0 < αe`, `L_g q_j(w) ≠ 0` on `Ω`, and initial
conditions `x₀ ∈ safeSet (outletBarrier j C)` and `0 ≤ extendedBarrier sys j C α x₀`, both the
safe set `{x | C - z_j ≥ 0}` and the extended superlevel set `{x | h^e(x) ≥ 0}` hold along every
global forward solution in `Ω`. -/
theorem outlet_compartment_safe (sys : CompartmentalSystem n m) (j : Fin m) (C α αe : ℝ)
    (_hα : 0 < α) (_hαe : 0 < αe) (Ω : Set ((Fin n → ℝ) × (Fin m → ℝ)))
    (hreg : ∀ x ∈ Ω, DifferentiableAt ℝ (fun w ↦ sys.q w j) x.1 ∧
      DifferentiableAt ℝ (fun z ↦ sys.r z j) x.2 ∧
      lieDeriv (fun w ↦ sys.q w j) sys.g x.1 ≠ 0)
    {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    (hx₀_safe : x₀ ∈ safeSet (outletBarrier j C))
    (hx₀_ext : 0 ≤ extendedBarrier sys j C α x₀)
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol (sys.closedLoopField (controllerOutlet sys j C α αe)) Ω x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ safeSet (outletBarrier j C) ∧ 0 ≤ extendedBarrier sys j C α (x t) := by
  let A := controllerOutlet sys j C α αe
  let v := sys.closedLoopField A
  let he := extendedBarrier sys j C α
  let Ve : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun y ↦ -he y
  let de : ℝ → ℝ := fun s ↦
    (lieDeriv (fun w ↦ sys.q w j) sys.f (x s).1 +
      A (x s) * lieDeriv (fun w ↦ sys.q w j) sys.g (x s).1) +
    lieDeriv (fun z ↦ sys.r z j) (fun z ↦ sys.q (x s).1 + sys.r z) (x s).2 +
    α * (sys.q (x s).1 j + sys.r (x s).2 j)
  have hVe_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (Ve ∘ x) (de s) (Ici s) s := by
    intro s hs
    obtain ⟨hq_diff, hr_diff, _⟩ := hreg (x s) (hx.mem_domain hs)
    have hq_t : HasDerivWithinAt (fun τ ↦ sys.q (x τ).1 j)
        (lieDeriv (fun w ↦ sys.q w j) sys.f (x s).1 +
          A (x s) * lieDeriv (fun w ↦ sys.q w j) sys.g (x s).1) (Ici s) s := by
      have hcomp := hq_diff.hasFDerivAt.comp_hasDerivWithinAt s (hasDerivWithinAt_fst_vec hx hs)
      have hlin : fderiv ℝ (fun w ↦ sys.q w j) (x s).1 ((v (x s)).1) =
          lieDeriv (fun w ↦ sys.q w j) sys.f (x s).1 +
            A (x s) * lieDeriv (fun w ↦ sys.q w j) sys.g (x s).1 := by
        simp only [v, CompartmentalSystem.closedLoopField_fst, map_add, map_smul, smul_eq_mul,
          lieDeriv_apply]
      rwa [hlin] at hcomp
    have hr_t : HasDerivWithinAt (fun τ ↦ sys.r (x τ).2 j)
        (lieDeriv (fun z ↦ sys.r z j) (fun z ↦ sys.q (x s).1 + sys.r z) (x s).2) (Ici s) s := by
      have hcomp := hr_diff.hasFDerivAt.comp_hasDerivWithinAt s (hasDerivWithinAt_snd_vec hx hs)
      simpa only [Function.comp_def, v, CompartmentalSystem.closedLoopField_snd,
        lieDeriv_apply] using hcomp
    have hz_t : HasDerivWithinAt (fun τ ↦ -(α * (C - (x τ).2 j)))
        (α * (sys.q (x s).1 j + sys.r (x s).2 j)) (Ici s) s := by
      have h1 := ((hasDerivWithinAt_snd_coord hx j hs).const_sub C).const_mul α
      have h2 := h1.neg
      convert h2 using 1
      simp only [CompartmentalSystem.closedLoopField_snd, Pi.add_apply]
      ring
    convert (hq_t.add hr_t).add hz_t using 1
    ext τ
    simp only [Function.comp_def, Pi.add_apply, Ve, he, extendedBarrier_apply]
    ring
  have hVe_cont : ContinuousOn (Ve ∘ x) (Ici 0) := by
    intro s hs
    obtain ⟨hq_diff, hr_diff, _⟩ := hreg (x s) (hx.mem_domain hs)
    have hq_c : ContinuousAt (fun y : (Fin n → ℝ) × (Fin m → ℝ) ↦ sys.q y.1 j) (x s) :=
      hq_diff.continuousAt.comp continuous_fst.continuousAt
    have hr_c : ContinuousAt (fun y : (Fin n → ℝ) × (Fin m → ℝ) ↦ sys.r y.2 j) (x s) :=
      hr_diff.continuousAt.comp continuous_snd.continuousAt
    have hz_c : ContinuousAt (fun y : (Fin n → ℝ) × (Fin m → ℝ) ↦ y.2 j) (x s) :=
      (continuous_apply j).continuousAt.comp continuous_snd.continuousAt
    have hVe_at : ContinuousAt Ve (x s) :=
      ((hq_c.add hr_c).neg.add (continuousAt_const.mul (continuousAt_const.sub hz_c))).neg
    exact hVe_at.comp_continuousWithinAt (hx.continuousOn s hs)
  have hVe_le : ∀ s, 0 ≤ s → de s ≤ -αe * Ve (x s) := by
    intro s hs
    obtain ⟨_, _, hLg⟩ := hreg (x s) (hx.mem_domain hs)
    have hsafe := controllerOutlet_safetyCondition sys j C α αe hLg
    simp only [de, Ve, he, extendedBarrier_apply, phiOutlet_apply, A] at hsafe ⊢
    linarith
  have he_nonneg : ∀ s, 0 ≤ s → 0 ≤ extendedBarrier sys j C α (x s) := by
    intro s hs
    have hdecay := (ODE.barrier_le_mul_exp_of_hasDerivWithinAt hVe_cont hVe_deriv hVe_le hs).1
    have hx₀_nonpos : Ve (x 0) ≤ 0 := by
      rw [hx.apply_zero]
      simp only [Ve, he]
      linarith
    have hxt_nonpos : Ve (x s) ≤ 0 :=
      hdecay.trans (mul_nonpos_of_nonpos_of_nonneg hx₀_nonpos (Real.exp_pos _).le)
    simp only [Ve, he] at hxt_nonpos
    linarith
  let V : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun y ↦ -outletBarrier j C y
  have hV_cont : ContinuousOn (V ∘ x) (Ici 0) :=
    ((continuous_const.sub ((continuous_apply j).comp continuous_snd)).neg).comp_continuousOn
      hx.continuousOn
  have hV_deriv : ∀ s, 0 ≤ s →
      HasDerivWithinAt (V ∘ x) (((v (x s)).2 j)) (Ici s) s := by
    intro s hs
    simpa only [Function.comp_def, V, outletBarrier_apply, neg_sub] using
      (hasDerivWithinAt_snd_coord hx j hs).sub_const C
  have hV_le : ∀ s, 0 ≤ s → ((v (x s)).2 j) ≤ -α * V (x s) := by
    intro s hs
    have he_s := he_nonneg s hs
    simp only [v, CompartmentalSystem.closedLoopField_snd, Pi.add_apply, V, outletBarrier_apply,
      extendedBarrier_apply] at he_s ⊢
    linarith
  have hdecay := (ODE.barrier_le_mul_exp_of_hasDerivWithinAt hV_cont hV_deriv hV_le ht).1
  have hx₀_nonpos : V (x 0) ≤ 0 := by
    rw [hx.apply_zero]
    simp only [V, outletBarrier_apply, mem_safeSet_iff] at hx₀_safe ⊢
    linarith
  have hxt_nonpos : V (x t) ≤ 0 :=
    hdecay.trans (mul_nonpos_of_nonpos_of_nonneg hx₀_nonpos (Real.exp_pos _).le)
  refine ⟨?_, he_nonneg t ht⟩
  simp only [V, outletBarrier_apply, mem_safeSet_iff] at hxt_nonpos ⊢
  linarith

end Outlet

/-! ## 4. Concrete SIR and SIHRD Safety-Critical Controllers -/

section ConcreteControllers

private lemma fderiv_const_mul_proj {k : ℕ} (c : ℝ) (idx : Fin k) (w : Fin k → ℝ) :
    fderiv ℝ (fun y : Fin k → ℝ ↦ c * y idx) w =
      c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx :=
  ((c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx).hasFDerivAt).fderiv

/-- Explicit safety-critical controller $A_I(x)$ keeping the SIR infected compartment $I$ below
$I_{\max}$ (Eq. (14)). -/
noncomputable def sirControllerI (p : SIRParams) (Imax αI : ℝ)
    (x : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  relu (1 - (αI * (Imax - x.1 1) + p.γ * x.1 1) / (p.β₀ * x.1 0 * x.1 1 / p.N))

/-- Specialization of `controllerMulti` to the SIR infected compartment (`i = 1`) agrees with
`sirControllerI` whenever `0 < S` and `0 < I` (Eq. (14)). -/
theorem controllerMulti_sirSystem_eq_sirControllerI (p : SIRParams) (Imax αI : ℝ)
    {x : (Fin 2 → ℝ) × (Fin 1 → ℝ)} (hS : 0 < x.1 0) (hI : 0 < x.1 1) :
    controllerMulti (sirSystem p) 1 Imax αI x = sirControllerI p Imax αI x := by
  rw [controllerMulti_apply, minNormBarrierController_def, sirControllerI]
  have hden_pos : 0 < p.β₀ * x.1 0 * x.1 1 / p.N :=
    div_pos (mul_pos (mul_pos p.hβ₀ hS) hI) p.hN
  have hg_eq : (sirSystem p).g x.1 1 = -(p.β₀ * x.1 0 * x.1 1 / p.N) := by
    rw [sirSystem_g_one]
    ring
  have hg_neg : (sirSystem p).g x.1 1 < 0 := by linarith
  have habs : |(sirSystem p).g x.1 1| = p.β₀ * x.1 0 * x.1 1 / p.N := by
    rw [abs_of_neg hg_neg, hg_eq, neg_neg]
  rw [Real.sign_of_neg hg_neg, habs, phiMulti_apply, sirSystem_f_one]
  have hphi_eq : (p.β₀ / p.N) * x.1 0 * x.1 1 - p.γ * x.1 1 - αI * (Imax - x.1 1) =
      (p.β₀ * x.1 0 * x.1 1 / p.N) - (αI * (Imax - x.1 1) + p.γ * x.1 1) := by ring
  rw [hphi_eq]
  have hdiv :
      ((p.β₀ * x.1 0 * x.1 1 / p.N) - (αI * (Imax - x.1 1) + p.γ * x.1 1)) /
        (p.β₀ * x.1 0 * x.1 1 / p.N) =
      1 - (αI * (Imax - x.1 1) + p.γ * x.1 1) / (p.β₀ * x.1 0 * x.1 1 / p.N) := by
    rw [sub_div, div_self hden_pos.ne']
  rw [hdiv]
  ring

/-- Explicit safety-critical controller $A_H(x)$ keeping the SIHRD hospitalized compartment $H$
below $H_{\max}$ (Eq. (23)). -/
noncomputable def sihrdControllerH (p : SIHRDParams) (Hmax αH αHe : ℝ)
    (x : (Fin 2 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  relu (1 - αHe * αH * (Hmax - x.2 0) / (p.lam * p.β₀ * x.1 0 * x.1 1 / p.N) -
    ((p.ν - αH - αHe) * (p.lam * x.1 1 - p.ν * x.2 0) + (p.γ + p.lam + p.μ) * p.lam * x.1 1) /
      (p.lam * p.β₀ * x.1 0 * x.1 1 / p.N))

/-- Explicit safety-critical controller $A_D(x)$ keeping the SIHRD deceased compartment $D$
below $D_{\max}$ (Eq. (24)). -/
noncomputable def sihrdControllerD (p : SIHRDParams) (Dmax αD αDe : ℝ)
    (x : (Fin 2 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  relu (1 - αDe * αD * (Dmax - x.2 2) / (p.μ * p.β₀ * x.1 0 * x.1 1 / p.N) -
    ((p.γ + p.lam + p.μ - αD - αDe) * p.μ * x.1 1) /
      (p.μ * p.β₀ * x.1 0 * x.1 1 / p.N))

/-- Specialization of `controllerOutlet` to the SIHRD hospitalized compartment (`j = 0`) agrees
with `sihrdControllerH` whenever `0 < S` and `0 < I` (Eq. (23)). -/
theorem controllerOutlet_sihrdSystem_H_eq (p : SIHRDParams) (Hmax αH αHe : ℝ)
    {x : (Fin 2 → ℝ) × (Fin 3 → ℝ)} (hS : 0 < x.1 0) (hI : 0 < x.1 1) :
    controllerOutlet (sihrdSystem p) 0 Hmax αH αHe x = sihrdControllerH p Hmax αH αHe x := by
  rw [controllerOutlet_apply, minNormBarrierController_def, sihrdControllerH]
  have hden_pos : 0 < p.lam * p.β₀ * x.1 0 * x.1 1 / p.N :=
    div_pos (mul_pos (mul_pos (mul_pos p.hlam p.hβ₀) hS) hI) p.hN
  have hq_fn : (fun w : Fin 2 → ℝ ↦ (sihrdSystem p).q w 0) = fun w ↦ p.lam * w 1 := rfl
  have hr_fn : (fun z : Fin 3 → ℝ ↦ (sihrdSystem p).r z 0) = fun z ↦ -p.ν * z 0 := rfl
  have hLg_eq : lieDeriv (fun w ↦ (sihrdSystem p).q w 0) (sihrdSystem p).g x.1 =
      -(p.lam * p.β₀ * x.1 0 * x.1 1 / p.N) := by
    rw [lieDeriv_apply, hq_fn, fderiv_const_mul_proj]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, sihrdSystem_g_one, smul_eq_mul]
    ring
  have hLf_eq : lieDeriv (fun w ↦ (sihrdSystem p).q w 0) (sihrdSystem p).f x.1 =
      p.lam * ((p.β₀ / p.N) * x.1 0 * x.1 1 - (p.γ + p.lam + p.μ) * x.1 1) := by
    rw [lieDeriv_apply, hq_fn, fderiv_const_mul_proj]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, sihrdSystem_f_one, smul_eq_mul]
  have hLr_eq :
      lieDeriv (fun z ↦ (sihrdSystem p).r z 0) (fun z ↦ (sihrdSystem p).q x.1 + (sihrdSystem p).r z)
        x.2 = -p.ν * (p.lam * x.1 1 - p.ν * x.2 0) := by
    rw [lieDeriv_apply, hr_fn, fderiv_const_mul_proj]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
      sihrdSystem_q_zero, sihrdSystem_r_zero, smul_eq_mul]
    ring
  have hLg_neg : lieDeriv (fun w ↦ (sihrdSystem p).q w 0) (sihrdSystem p).g x.1 < 0 := by
    linarith
  have habs : |lieDeriv (fun w ↦ (sihrdSystem p).q w 0) (sihrdSystem p).g x.1| =
      p.lam * p.β₀ * x.1 0 * x.1 1 / p.N := by
    rw [abs_of_neg hLg_neg, hLg_eq, neg_neg]
  rw [Real.sign_of_neg hLg_neg, habs, phiOutlet_apply, hLf_eq, hLr_eq, sihrdSystem_q_zero,
    sihrdSystem_r_zero]
  set D := p.lam * p.β₀ * x.1 0 * x.1 1 / p.N
  have hphi_eq :
      p.lam * ((p.β₀ / p.N) * x.1 0 * x.1 1 - (p.γ + p.lam + p.μ) * x.1 1) +
        -p.ν * (p.lam * x.1 1 - p.ν * x.2 0) +
        (αH + αHe) * (p.lam * x.1 1 + -p.ν * x.2 0) - αHe * αH * (Hmax - x.2 0) =
      D - αHe * αH * (Hmax - x.2 0) -
        ((p.ν - αH - αHe) * (p.lam * x.1 1 - p.ν * x.2 0) +
          (p.γ + p.lam + p.μ) * p.lam * x.1 1) := by
    dsimp only [D]
    ring
  rw [hphi_eq]
  have hdiv :
      (D - αHe * αH * (Hmax - x.2 0) -
        ((p.ν - αH - αHe) * (p.lam * x.1 1 - p.ν * x.2 0) +
          (p.γ + p.lam + p.μ) * p.lam * x.1 1)) / D =
      1 - αHe * αH * (Hmax - x.2 0) / D -
        ((p.ν - αH - αHe) * (p.lam * x.1 1 - p.ν * x.2 0) +
          (p.γ + p.lam + p.μ) * p.lam * x.1 1) / D := by
    field_simp [hden_pos.ne']
  rw [hdiv]
  ring

/-- Specialization of `controllerOutlet` to the SIHRD deceased compartment (`j = 2`) agrees with
`sihrdControllerD` whenever `0 < S` and `0 < I` (Eq. (24)). -/
theorem controllerOutlet_sihrdSystem_D_eq (p : SIHRDParams) (Dmax αD αDe : ℝ)
    {x : (Fin 2 → ℝ) × (Fin 3 → ℝ)} (hS : 0 < x.1 0) (hI : 0 < x.1 1) :
    controllerOutlet (sihrdSystem p) 2 Dmax αD αDe x = sihrdControllerD p Dmax αD αDe x := by
  rw [controllerOutlet_apply, minNormBarrierController_def, sihrdControllerD]
  have hden_pos : 0 < p.μ * p.β₀ * x.1 0 * x.1 1 / p.N :=
    div_pos (mul_pos (mul_pos (mul_pos p.hμ p.hβ₀) hS) hI) p.hN
  have hq_fn : (fun w : Fin 2 → ℝ ↦ (sihrdSystem p).q w 2) = fun w ↦ p.μ * w 1 := rfl
  have hr_fn : (fun z : Fin 3 → ℝ ↦ (sihrdSystem p).r z 2) = fun z ↦ (0 : ℝ) * z 2 := by
    ext z; simp
  have hLg_eq : lieDeriv (fun w ↦ (sihrdSystem p).q w 2) (sihrdSystem p).g x.1 =
      -(p.μ * p.β₀ * x.1 0 * x.1 1 / p.N) := by
    rw [lieDeriv_apply, hq_fn, fderiv_const_mul_proj]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, sihrdSystem_g_one, smul_eq_mul]
    ring
  have hLf_eq : lieDeriv (fun w ↦ (sihrdSystem p).q w 2) (sihrdSystem p).f x.1 =
      p.μ * ((p.β₀ / p.N) * x.1 0 * x.1 1 - (p.γ + p.lam + p.μ) * x.1 1) := by
    rw [lieDeriv_apply, hq_fn, fderiv_const_mul_proj]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, sihrdSystem_f_one, smul_eq_mul]
  have hLr_eq :
      lieDeriv (fun z ↦ (sihrdSystem p).r z 2) (fun z ↦ (sihrdSystem p).q x.1 + (sihrdSystem p).r z)
        x.2 = 0 := by
    rw [lieDeriv_apply, hr_fn, fderiv_const_mul_proj]
    simp
  have hLg_neg : lieDeriv (fun w ↦ (sihrdSystem p).q w 2) (sihrdSystem p).g x.1 < 0 := by
    linarith
  have habs : |lieDeriv (fun w ↦ (sihrdSystem p).q w 2) (sihrdSystem p).g x.1| =
      p.μ * p.β₀ * x.1 0 * x.1 1 / p.N := by
    rw [abs_of_neg hLg_neg, hLg_eq, neg_neg]
  rw [Real.sign_of_neg hLg_neg, habs, phiOutlet_apply, hLf_eq, hLr_eq, sihrdSystem_q_two,
    sihrdSystem_r_two]
  set D := p.μ * p.β₀ * x.1 0 * x.1 1 / p.N
  have hphi_eq :
      p.μ * ((p.β₀ / p.N) * x.1 0 * x.1 1 - (p.γ + p.lam + p.μ) * x.1 1) + 0 +
        (αD + αDe) * (p.μ * x.1 1 + 0) - αDe * αD * (Dmax - x.2 2) =
      D - αDe * αD * (Dmax - x.2 2) - ((p.γ + p.lam + p.μ - αD - αDe) * p.μ * x.1 1) := by
    dsimp only [D]
    ring
  rw [hphi_eq]
  have hdiv :
      (D - αDe * αD * (Dmax - x.2 2) - ((p.γ + p.lam + p.μ - αD - αDe) * p.μ * x.1 1)) / D =
      1 - αDe * αD * (Dmax - x.2 2) / D -
        ((p.γ + p.lam + p.μ - αD - αDe) * p.μ * x.1 1) / D := by
    field_simp [hden_pos.ne']
  rw [hdiv]
  ring

end ConcreteControllers

end Papers.arxiv_2009_10262
