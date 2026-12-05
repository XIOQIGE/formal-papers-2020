module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Josef Diblík, Alexandra
   Rodkina, Zdeněk Šmarda, "Stabilization of cycles for difference equations with a noisy PF
   control", arXiv:2012.11071, https://arxiv.org/abs/2012.11071, DOI:
   https://doi.org/10.1016/j.automatica.2020.108862. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Proportional Feedback Impulse Cycle Stabilization: Deterministic Preliminaries

Deterministic foundations for proportional feedback (PF) control applied at every $k$-th step of a
one-dimensional difference equation $x_{n+1} = f(x_n)$ (`arXiv:2012.11071v1`, Sections 1–3).

Given a map $f : \mathbb{R} \to \mathbb{R}$ satisfying the right-neighborhood monotonicity and
secant-slope monotonicity conditions on $[0, b]$ (`IsPFSlopeMap`), we construct its
local inverse `pfInv` on $[0, f(b)]$, the strictly decreasing preimage threshold sequence
$b_0 = f(b), b_1 = b, b_{j+1} = f^{-1}(b_j)$ (`pfThreshold`), and the $k$-step inverse
`pfIterInv`. We prove that $f^k$ inherits the slope assumption with threshold $b_k$,
study the ratio map $\Psi_k(x) = x / f^k(x)$ (`pfPsi`) extended to $0$ by its right-hand
limit together with its inverse `pfPsiInv`, construct the cycle-targeting control
parameter $\nu(x^*) = \Psi_k(f^{-k}(x^*))$ (`pfControlParam`), and establish the
$k$-cycle decomposition linking the variable-intensity impulsive trajectory (`varPFOrbit`)
and deterministic PF trajectory (`detPFOrbit`) to the $k$-step skeleton iteration
(`varPFSkeleton`).

## Main declarations

- `IsPFSlopeMap`: standing local monotonicity and decreasing secant-slope condition on
  $f$ with threshold $b > 0$, together with restriction (`IsPFSlopeMap.mono`) and
  iteration (`IsPFSlopeMap.iterate`) closure.
- `pfInv`, `pfThreshold`, `pfIterInv`: single-step inverse on
  $[0, f(b)]$, strictly decreasing preimage thresholds $b_j$, and $k$-step inverse $f^{-k}$ on
  $[0, f(b)]$.
- `pfPsi`, `pfPsiInv`: ratio function $\Psi_k(x) = x / f^k(x)$ with right-hand
  limit extension at $0$, and its inverse on $(\Psi_k(0), \Psi_k(b_k))$.
- `pfControlParam`: control parameter $\nu(x^*) = \Psi_k(f^{-k}(x^*))$ making
  $x^* \in (0, f(b))$ a fixed point of $x \mapsto f^k(\nu x)$.
- `varPFOrbit`, `detPFOrbit`, `varPFSkeleton`: variable-intensity PF
  trajectory, constant-intensity PF trajectory, $k$-step skeleton recurrence, and the cycle-phase
  decomposition theorems `varPFOrbit_mul_add` and
  `varPFOrbit_mul_eq_varPFSkeleton`.

## Source correspondence

Corresponds to `PF_impulse_cycle_AUT_for_arxiv.tex`
(`arXiv:2012.11071v1`, lines 178–206, 259–311, 350–579):

- Equation `\label{2}`: `detPFOrbit`, `detPFOrbit_mul_add`,
  `detPFOrbit_mul_eq_varPFSkeleton`.
- Assumption `\label{as:slope}`: `IsPFSlopeMap`, `exists_isPFSlopeMap`.
- Remark `\label{rem:bb1}`: `IsPFSlopeMap.mono`.
- Equations `\label{def_bk}` and `\label{bk_ineq}`: `pfInv`, `pfThreshold`,
  `pfIterInv`, `IsPFSlopeMap.pfThreshold_one`,
  `IsPFSlopeMap.map_pfThreshold_succ`, `IsPFSlopeMap.pfThreshold_pos`,
  `IsPFSlopeMap.pfThreshold_strictAnti`.
- Lemma `\label{iterate}`: `IsPFSlopeMap.iterate`.
- Equations `\label{def:Psi}`, `\label{def:psi0}` and Lemma `\label{lem:psi-1}`:
  `pfPsi`, `pfPsiInv`,
  `IsPFSlopeMap.tendsto_div_iterate_nhdsWithin_Ioi_zero`, `pfPsi_zero_eq_sInf`,
  `bijOn_pfPsi_Ioo`, `bijOn_pfPsiInv_Ioo`, `pfPsi_zero_nonneg`,
  `pfPsi_zero_lt_pfPsi_threshold`, `pfPsi_threshold_lt_one`,
  `strictMonoOn_pfPsi_Icc`, `continuousOn_pfPsi_Icc`,
  `strictMonoOn_pfPsiInv_Ioo`, `continuousOn_pfPsiInv_Ioo`.
- Equation `\label{def:nux*}` and Lemma `\label{lem:fixg}`: `pfControlParam`,
  `pfControlParam_eq_div`, `iterate_pfControlParam_mul_self`,
  `pfControlParam_mem_Ioo_pfPsi`, `Ioo_pfPsi_subset_Ioo_zero_one`,
  `strictMonoOn_pfControlParam_Ioo`.
- Equations `\label{eq:var_imp}` and `\label{eq:var}`: `varPFOrbit`,
  `varPFSkeleton`, `varPFOrbit_mul_add`,
  `varPFOrbit_mul_eq_varPFSkeleton`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Function
open scoped Topology

namespace Papers.arxiv_2012_11071

/-! ### Order-topological inverse helpers on connected real intervals -/

private lemma bijOn_invFunOn_of_image {g : ℝ → ℝ} {s t : Set ℝ} (hg : StrictMonoOn g s)
    (himg : g '' s = t) : Set.BijOn (Function.invFunOn g s) t s := by
  have hbij : Set.BijOn g s t := himg ▸ hg.injOn.bijOn_image
  exact hbij.invOn_invFunOn.symm.bijOn hbij.surjOn.mapsTo_invFunOn hbij.mapsTo

private lemma strictMonoOn_invFunOn_of_image {g : ℝ → ℝ} {s t : Set ℝ} (hg : StrictMonoOn g s)
    (himg : g '' s = t) : StrictMonoOn (Function.invFunOn g s) t := by
  have hbij : Set.BijOn g s t := himg ▸ hg.injOn.bijOn_image
  intro y₁ hy₁ y₂ hy₂ hlt
  have hx₁ : Function.invFunOn g s y₁ ∈ s := hbij.surjOn.mapsTo_invFunOn hy₁
  have hx₂ : Function.invFunOn g s y₂ ∈ s := hbij.surjOn.mapsTo_invFunOn hy₂
  rw [← hg.lt_iff_lt hx₁ hx₂, hbij.surjOn.rightInvOn_invFunOn hy₁,
    hbij.surjOn.rightInvOn_invFunOn hy₂]
  exact hlt

private lemma continuousOn_invFunOn_of_image {g : ℝ → ℝ} {s t : Set ℝ} [OrdConnected s]
    [OrdConnected t] (hg : StrictMonoOn g s) (himg : g '' s = t) :
    ContinuousOn (Function.invFunOn g s) t := by
  have hbij : Set.BijOn g s t := himg ▸ hg.injOn.bijOn_image
  let e : s ≃o t := (hg.orderIso g s).trans (Set.orderIsoOfEq (g '' s) t himg)
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : t.domRestrict (Function.invFunOn g s) = fun y : t ↦ (e.symm y : ℝ) := by
    ext y
    let x : s := ⟨Function.invFunOn g s y.1, hbij.surjOn.mapsTo_invFunOn y.2⟩
    have hex : e x = y := by
      ext
      exact hbij.surjOn.rightInvOn_invFunOn y.2
    exact congrArg Subtype.val (e.symm_apply_eq.mpr hex.symm).symm
  rw [heq]
  exact continuous_subtype_val.comp e.symm.continuous

/-! ### Assumption 1 and Remark 1 -/

/-- Standing local monotonicity and secant-slope condition on $f : \mathbb{R} \to \mathbb{R}$ with
threshold $b > 0$: $f$ maps $[0, \infty)$ continuously into $[0, \infty)$ with $f(0) = 0$, $f$ is
strictly increasing and $x \mapsto f(x) / x$ is strictly decreasing on $(0, b]$, $b < f(b)$, and
$f(x) / x < f(b) / b$ for all $x > b$. -/
def IsPFSlopeMap (f : ℝ → ℝ) (b : ℝ) : Prop :=
  0 < b ∧
  Set.MapsTo f (Set.Ici 0) (Set.Ici 0) ∧
  ContinuousOn f (Set.Ici 0) ∧
  f 0 = 0 ∧
  StrictMonoOn f (Set.Ioc 0 b) ∧
  StrictAntiOn (fun x ↦ f x / x) (Set.Ioc 0 b) ∧
  b < f b ∧
  ∀ ⦃x : ℝ⦄, b < x → f x / x < f b / b

/-- Definitional unfolding of `IsPFSlopeMap`. -/
theorem isPFSlopeMap_def (f : ℝ → ℝ) (b : ℝ) :
    IsPFSlopeMap f b =
      (0 < b ∧
        Set.MapsTo f (Set.Ici 0) (Set.Ici 0) ∧
        ContinuousOn f (Set.Ici 0) ∧
        f 0 = 0 ∧
        StrictMonoOn f (Set.Ioc 0 b) ∧
        StrictAntiOn (fun x ↦ f x / x) (Set.Ioc 0 b) ∧
        b < f b ∧
        ∀ ⦃x : ℝ⦄, b < x → f x / x < f b / b) := rfl

@[simp, grind =]
theorem isPFSlopeMap_iff {f : ℝ → ℝ} {b : ℝ} :
    IsPFSlopeMap f b ↔
      0 < b ∧
        Set.MapsTo f (Set.Ici 0) (Set.Ici 0) ∧
        ContinuousOn f (Set.Ici 0) ∧
        f 0 = 0 ∧
        StrictMonoOn f (Set.Ioc 0 b) ∧
        StrictAntiOn (fun x ↦ f x / x) (Set.Ioc 0 b) ∧
        b < f b ∧
        ∀ ⦃x : ℝ⦄, b < x → f x / x < f b / b := Iff.rfl

section IsPFSlopeMapAPI

variable {f : ℝ → ℝ} {b : ℝ}

/-- The threshold parameter $b$ of `IsPFSlopeMap f b` is strictly positive. -/
theorem IsPFSlopeMap.b_pos (hf : IsPFSlopeMap f b) : 0 < b := hf.1

/-- `f` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem IsPFSlopeMap.mapsTo_nonneg (hf : IsPFSlopeMap f b) :
    Set.MapsTo f (Set.Ici 0) (Set.Ici 0) := hf.2.1

/-- `f x` is nonnegative for every $x \ge 0$. -/
theorem IsPFSlopeMap.nonneg (hf : IsPFSlopeMap f b) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf.mapsTo_nonneg hx

/-- `f` is continuous on $[0, \infty)$. -/
theorem IsPFSlopeMap.continuousOn_nonneg (hf : IsPFSlopeMap f b) :
    ContinuousOn f (Set.Ici 0) := hf.2.2.1

/-- `f` vanishes at the origin. -/
theorem IsPFSlopeMap.map_zero (hf : IsPFSlopeMap f b) : f 0 = 0 := hf.2.2.2.1

/-- `f` is strictly increasing on $(0, b]$. -/
theorem IsPFSlopeMap.strictMonoOn_Ioc (hf : IsPFSlopeMap f b) :
    StrictMonoOn f (Set.Ioc 0 b) := hf.2.2.2.2.1

/-- The secant slope $x \mapsto f(x) / x$ is strictly decreasing on $(0, b]$. -/
theorem IsPFSlopeMap.strictAntiOn_div_Ioc (hf : IsPFSlopeMap f b) :
    StrictAntiOn (fun x ↦ f x / x) (Set.Ioc 0 b) := hf.2.2.2.2.2.1

/-- Strict expansion $b < f(b)$ at the threshold $b$. -/
theorem IsPFSlopeMap.lt_map_self (hf : IsPFSlopeMap f b) : b < f b := hf.2.2.2.2.2.2.1

/-- For every $x > b$, the secant slope $f(x) / x$ is strictly below $f(b) / b$. -/
theorem IsPFSlopeMap.div_lt_div_of_gt (hf : IsPFSlopeMap f b) {x : ℝ} (hx : b < x) :
    f x / x < f b / b := hf.2.2.2.2.2.2.2 hx

/-- Positivity $0 < f(b)$ of the value at the threshold $b$. -/
theorem IsPFSlopeMap.map_b_pos (hf : IsPFSlopeMap f b) : 0 < f b :=
  hf.b_pos.trans hf.lt_map_self

/-- Continuity of `f` on $[0, b]$. -/
theorem IsPFSlopeMap.continuousOn_Icc (hf : IsPFSlopeMap f b) : ContinuousOn f (Set.Icc 0 b) :=
  hf.continuousOn_nonneg.mono Set.Icc_subset_Ici_self

/-- Continuity of `f` on $(0, b)$. -/
theorem IsPFSlopeMap.continuousOn_Ioo (hf : IsPFSlopeMap f b) : ContinuousOn f (Set.Ioo 0 b) :=
  hf.continuousOn_Icc.mono Set.Ioo_subset_Icc_self

/-- The secant slope at $b$ exceeds $1$. -/
theorem IsPFSlopeMap.one_lt_div_b (hf : IsPFSlopeMap f b) : 1 < f b / b :=
  (one_lt_div hf.b_pos).mpr hf.lt_map_self

/-- For every $x \in (0, b]$, the secant slope $f(x) / x$ exceeds $1$. -/
theorem IsPFSlopeMap.one_lt_div (hf : IsPFSlopeMap f b) {x : ℝ} (hx : x ∈ Set.Ioc 0 b) :
    1 < f x / x := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · exact hf.one_lt_div_b
  · exact hf.one_lt_div_b.trans (hf.strictAntiOn_div_Ioc hx ⟨hf.b_pos, le_rfl⟩ hlt)

/-- For every $x \in (0, b]$, we have $x < f(x)$. -/
theorem IsPFSlopeMap.lt_apply_of_mem_Ioc (hf : IsPFSlopeMap f b) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 b) : x < f x :=
  (_root_.one_lt_div hx.1).mp (hf.one_lt_div hx)

/-- For every $x \in (0, b]$, $f(x)$ is strictly positive. -/
theorem IsPFSlopeMap.pos_of_mem_Ioc (hf : IsPFSlopeMap f b) {x : ℝ} (hx : x ∈ Set.Ioc 0 b) :
    0 < f x :=
  hx.1.trans (hf.lt_apply_of_mem_Ioc hx)

/-- `f` is strictly increasing on the closed interval $[0, b]$. -/
theorem IsPFSlopeMap.strictMonoOn_Icc (hf : IsPFSlopeMap f b) :
    StrictMonoOn f (Set.Icc 0 b) := by
  intro x hx y hy hxy
  have hyIoc : y ∈ Set.Ioc 0 b := ⟨hx.1.trans_lt hxy, hy.2⟩
  rcases hx.1.eq_or_lt with rfl | hxpos
  · rw [hf.map_zero]
    exact hf.pos_of_mem_Ioc hyIoc
  · exact hf.strictMonoOn_Ioc ⟨hxpos, hx.2⟩ hyIoc hxy

/-- `f` is strictly increasing on the open interval $(0, b)$. -/
theorem IsPFSlopeMap.strictMonoOn_Ioo (hf : IsPFSlopeMap f b) :
    StrictMonoOn f (Set.Ioo 0 b) :=
  hf.strictMonoOn_Icc.mono Set.Ioo_subset_Icc_self

/-- The image of $[0, b]$ under `f` is $[0, f(b)]$. -/
theorem IsPFSlopeMap.image_Icc (hf : IsPFSlopeMap f b) :
    f '' Set.Icc 0 b = Set.Icc 0 (f b) := by
  simpa [hf.map_zero] using
    hf.continuousOn_Icc.image_Icc_of_monotoneOn hf.b_pos.le hf.strictMonoOn_Icc.monotoneOn

/-- The image of $(0, b)$ under `f` is $(0, f(b))$. -/
theorem IsPFSlopeMap.image_Ioo (hf : IsPFSlopeMap f b) :
    f '' Set.Ioo 0 b = Set.Ioo 0 (f b) := by
  simpa [hf.map_zero] using
    hf.continuousOn_Icc.image_Ioo_of_strictMonoOn hf.b_pos.le hf.strictMonoOn_Icc

/-- `f` maps $[0, b]$ bijectively onto $[0, f(b)]$. -/
theorem IsPFSlopeMap.bijOn_Icc (hf : IsPFSlopeMap f b) :
    Set.BijOn f (Set.Icc 0 b) (Set.Icc 0 (f b)) :=
  hf.image_Icc ▸ hf.strictMonoOn_Icc.injOn.bijOn_image

/-- `f` maps $(0, b)$ bijectively onto $(0, f(b))$. -/
theorem IsPFSlopeMap.bijOn_Ioo (hf : IsPFSlopeMap f b) :
    Set.BijOn f (Set.Ioo 0 b) (Set.Ioo 0 (f b)) :=
  hf.image_Ioo ▸ hf.strictMonoOn_Ioo.injOn.bijOn_image

/-- Restriction closure of `IsPFSlopeMap`: if $f$ satisfies the slope assumption with threshold
$b > 0$, then it also satisfies the slope assumption for every smaller threshold
$b_1 \in (0, b]$. -/
theorem IsPFSlopeMap.mono (hf : IsPFSlopeMap f b) {b₁ : ℝ} (hb₁ : b₁ ∈ Set.Ioc 0 b) :
    IsPFSlopeMap f b₁ := by
  refine ⟨hb₁.1, hf.mapsTo_nonneg, hf.continuousOn_nonneg, hf.map_zero,
    hf.strictMonoOn_Ioc.mono (Set.Ioc_subset_Ioc_right hb₁.2),
    hf.strictAntiOn_div_Ioc.mono (Set.Ioc_subset_Ioc_right hb₁.2),
    hf.lt_apply_of_mem_Ioc hb₁, ?_⟩
  intro x hxb₁
  rcases le_or_gt x b with hxb | hbx
  · exact hf.strictAntiOn_div_Ioc hb₁ ⟨hb₁.1.trans hxb₁, hxb⟩ hxb₁
  · have hfb_le : f b / b ≤ f b₁ / b₁ :=
      hf.strictAntiOn_div_Ioc.antitoneOn hb₁ ⟨hf.b_pos, le_rfl⟩ hb₁.2
    exact (hf.div_lt_div_of_gt hbx).trans_le hfb_le

end IsPFSlopeMapAPI

/-- Concrete non-vacuity witness: the truncated logistic map $x \mapsto \max(3 x (1 - x), 0)$
satisfies `IsPFSlopeMap` at threshold $b = 1 / 2$. -/
theorem exists_isPFSlopeMap : ∃ (f : ℝ → ℝ) (b : ℝ), IsPFSlopeMap f b := by
  refine ⟨fun x ↦ max (3 * x * (1 - x)) 0, 1 / 2, by norm_num, ?_, ?_, by norm_num, ?_, ?_,
    by norm_num, ?_⟩
  · intro x _
    exact le_max_right _ _
  · exact ((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id)).max continuous_const |>.continuousOn
  · intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    have h1 : 0 < 3 * x₁ * (1 - x₁) := by nlinarith [hx₁.1, hx₁.2]
    have h2 : 0 < 3 * x₂ * (1 - x₂) := by nlinarith [hx₂.1, hx₂.2]
    rw [max_eq_left h1.le, max_eq_left h2.le]
    have hdiff : 3 * x₂ * (1 - x₂) - 3 * x₁ * (1 - x₁) =
        3 * (x₂ - x₁) * (1 - x₁ - x₂) := by ring
    linarith [mul_pos (by linarith : 0 < 3 * (x₂ - x₁)) (by linarith [hx₁.2, hx₂.2] :
      0 < 1 - x₁ - x₂)]
  · intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    have h1 : 0 < 3 * x₁ * (1 - x₁) := by nlinarith [hx₁.1, hx₁.2]
    have h2 : 0 < 3 * x₂ * (1 - x₂) := by nlinarith [hx₂.1, hx₂.2]
    have eq1 : max (3 * x₁ * (1 - x₁)) 0 / x₁ = 3 * (1 - x₁) := by
      rw [max_eq_left h1.le, mul_right_comm, mul_div_cancel_right₀ _ hx₁.1.ne']
    have eq2 : max (3 * x₂ * (1 - x₂)) 0 / x₂ = 3 * (1 - x₂) := by
      rw [max_eq_left h2.le, mul_right_comm, mul_div_cancel_right₀ _ hx₂.1.ne']
    linarith
  · intro x hx
    dsimp only
    have hxpos : 0 < x := by linarith
    have hfb : max (3 * (1 / 2 : ℝ) * (1 - 1 / 2)) 0 / (1 / 2) = 3 / 2 := by norm_num
    rw [hfb]
    rcases le_or_gt (3 * x * (1 - x)) 0 with hnonpos | hpos
    · rw [max_eq_right hnonpos, zero_div]
      norm_num
    · rw [max_eq_left hpos.le, mul_right_comm, mul_div_cancel_right₀ _ hxpos.ne']
      linarith

/-! ### Local inverse `pfInv`, threshold sequence `pfThreshold`, and $k$-step inverse `pfIterInv` -/

/-- Local inverse $f^{-1} : [0, f(b)] \to [0, b]$ of $f$ on $[0, b]$. -/
noncomputable def pfInv (f : ℝ → ℝ) (b y : ℝ) : ℝ :=
  Function.invFunOn f (Set.Icc 0 b) y

/-- Definitional unfolding of `pfInv`. -/
theorem pfInv_def (f : ℝ → ℝ) (b y : ℝ) :
    pfInv f b y = Function.invFunOn f (Set.Icc 0 b) y := rfl

section pfInvAPI

variable {f : ℝ → ℝ} {b : ℝ}

/-- `pfInv f b` maps $[0, f(b)]$ bijectively onto $[0, b]$. -/
theorem bijOn_pfInv_Icc (hf : IsPFSlopeMap f b) :
    Set.BijOn (pfInv f b) (Set.Icc 0 (f b)) (Set.Icc 0 b) :=
  bijOn_invFunOn_of_image hf.strictMonoOn_Icc hf.image_Icc

/-- `pfInv f b` maps $[0, f(b)]$ into $[0, b]$. -/
theorem pfInv_mem_Icc (hf : IsPFSlopeMap f b) {y : ℝ} (hy : y ∈ Set.Icc 0 (f b)) :
    pfInv f b y ∈ Set.Icc 0 b :=
  (bijOn_pfInv_Icc hf).mapsTo hy

/-- Right-inverse identity $f(f^{-1}(y)) = y$ for $y \in [0, f(b)]$. -/
theorem apply_pfInv (hf : IsPFSlopeMap f b) {y : ℝ} (hy : y ∈ Set.Icc 0 (f b)) :
    f (pfInv f b y) = y :=
  hf.bijOn_Icc.surjOn.rightInvOn_invFunOn hy

/-- Left-inverse identity $f^{-1}(f(x)) = x$ for $x \in [0, b]$. -/
theorem pfInv_apply (hf : IsPFSlopeMap f b) {x : ℝ} (hx : x ∈ Set.Icc 0 b) :
    pfInv f b (f x) = x :=
  hf.bijOn_Icc.injOn.leftInvOn_invFunOn hx

/-- `pfInv f b` fixes $0$. -/
theorem pfInv_zero (hf : IsPFSlopeMap f b) : pfInv f b 0 = 0 := by
  simpa [hf.map_zero] using pfInv_apply hf ⟨le_rfl, hf.b_pos.le⟩

/-- `pfInv f b` sends $f(b)$ to $b$. -/
theorem pfInv_map_b (hf : IsPFSlopeMap f b) : pfInv f b (f b) = b :=
  pfInv_apply hf ⟨hf.b_pos.le, le_rfl⟩

/-- `pfInv f b` is strictly increasing on $[0, f(b)]$. -/
theorem strictMonoOn_pfInv_Icc (hf : IsPFSlopeMap f b) :
    StrictMonoOn (pfInv f b) (Set.Icc 0 (f b)) :=
  strictMonoOn_invFunOn_of_image hf.strictMonoOn_Icc hf.image_Icc

/-- `pfInv f b` is strictly increasing on $(0, f(b))$. -/
theorem strictMonoOn_pfInv_Ioo (hf : IsPFSlopeMap f b) :
    StrictMonoOn (pfInv f b) (Set.Ioo 0 (f b)) :=
  (strictMonoOn_pfInv_Icc hf).mono Set.Ioo_subset_Icc_self

/-- `pfInv f b` is continuous on $[0, f(b)]$. -/
theorem continuousOn_pfInv_Icc (hf : IsPFSlopeMap f b) :
    ContinuousOn (pfInv f b) (Set.Icc 0 (f b)) :=
  continuousOn_invFunOn_of_image hf.strictMonoOn_Icc hf.image_Icc

/-- `pfInv f b` is continuous on $(0, f(b))$. -/
theorem continuousOn_pfInv_Ioo (hf : IsPFSlopeMap f b) :
    ContinuousOn (pfInv f b) (Set.Ioo 0 (f b)) :=
  (continuousOn_pfInv_Icc hf).mono Set.Ioo_subset_Icc_self

/-- `pfInv f b` maps $(0, f(b))$ bijectively onto $(0, b)$. -/
theorem bijOn_pfInv_Ioo (hf : IsPFSlopeMap f b) :
    Set.BijOn (pfInv f b) (Set.Ioo 0 (f b)) (Set.Ioo 0 b) := by
  refine ⟨fun y hy ↦ ?_, (strictMonoOn_pfInv_Ioo hf).injOn, fun x hx ↦ ?_⟩
  · have hyIcc : y ∈ Set.Icc 0 (f b) := Set.Ioo_subset_Icc_self hy
    have h0 : 0 ∈ Set.Icc 0 (f b) := ⟨le_rfl, hf.map_b_pos.le⟩
    have hfb : f b ∈ Set.Icc 0 (f b) := ⟨hf.map_b_pos.le, le_rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [pfInv_zero hf] using strictMonoOn_pfInv_Icc hf h0 hyIcc hy.1
    · simpa [pfInv_map_b hf] using strictMonoOn_pfInv_Icc hf hyIcc hfb hy.2
  · exact ⟨f x, hf.bijOn_Ioo.mapsTo hx, pfInv_apply hf (Set.Ioo_subset_Icc_self hx)⟩

/-- `pfInv f b` maps $(0, f(b))$ into $(0, b)$. -/
theorem pfInv_mem_Ioo (hf : IsPFSlopeMap f b) {y : ℝ} (hy : y ∈ Set.Ioo 0 (f b)) :
    pfInv f b y ∈ Set.Ioo 0 b :=
  (bijOn_pfInv_Ioo hf).mapsTo hy

/-- Strict contraction $f^{-1}(y) < y$ on $(0, f(b)]$. -/
theorem pfInv_lt_self (hf : IsPFSlopeMap f b) {y : ℝ} (hy : y ∈ Set.Ioc 0 (f b)) :
    pfInv f b y < y := by
  have hyIcc : y ∈ Set.Icc 0 (f b) := Set.Ioc_subset_Icc_self hy
  have h0 : 0 ∈ Set.Icc 0 (f b) := ⟨le_rfl, hf.map_b_pos.le⟩
  have hpos : 0 < pfInv f b y := by
    simpa [pfInv_zero hf] using strictMonoOn_pfInv_Icc hf h0 hyIcc hy.1
  have hmem : pfInv f b y ∈ Set.Ioc 0 b := ⟨hpos, (pfInv_mem_Icc hf hyIcc).2⟩
  simpa [apply_pfInv hf hyIcc] using hf.lt_apply_of_mem_Ioc hmem

end pfInvAPI

/-- Preimage threshold sequence $b_j = f^{1-j}(b)$ with $b_0 = f(b)$, $b_1 = b$, and
$b_{j+1} = f^{-1}(b_j)$ for $j \in \mathbb{N}$. -/
noncomputable def pfThreshold (f : ℝ → ℝ) (b : ℝ) : ℕ → ℝ
  | 0 => f b
  | j + 1 => pfInv f b (pfThreshold f b j)

@[simp, grind =]
theorem pfThreshold_zero (f : ℝ → ℝ) (b : ℝ) : pfThreshold f b 0 = f b := rfl

@[simp, grind =]
theorem pfThreshold_succ (f : ℝ → ℝ) (b : ℝ) (j : ℕ) :
    pfThreshold f b (j + 1) = pfInv f b (pfThreshold f b j) := rfl

section pfThresholdAPI

variable {f : ℝ → ℝ} {b : ℝ}

/-- At index $1$, the preimage threshold equals $b_1 = b$. -/
theorem IsPFSlopeMap.pfThreshold_one (hf : IsPFSlopeMap f b) : pfThreshold f b 1 = b := by
  simp [pfInv_map_b hf]

private lemma pfThreshold_mem_Ioc_map_b (hf : IsPFSlopeMap f b) (j : ℕ) :
    pfThreshold f b j ∈ Set.Ioc 0 (f b) := by
  induction j with
  | zero => exact ⟨hf.map_b_pos, le_rfl⟩
  | succ j ih =>
    have hjIcc : pfThreshold f b j ∈ Set.Icc 0 (f b) := Set.Ioc_subset_Icc_self ih
    have h0 : 0 ∈ Set.Icc 0 (f b) := ⟨le_rfl, hf.map_b_pos.le⟩
    have hpos : 0 < pfInv f b (pfThreshold f b j) := by
      simpa [pfInv_zero hf] using strictMonoOn_pfInv_Icc hf h0 hjIcc ih.1
    exact ⟨hpos, (pfInv_mem_Icc hf hjIcc).2.trans hf.lt_map_self.le⟩

/-- Every threshold $b_j$ is strictly positive. -/
theorem IsPFSlopeMap.pfThreshold_pos (hf : IsPFSlopeMap f b) (j : ℕ) :
    0 < pfThreshold f b j :=
  (pfThreshold_mem_Ioc_map_b hf j).1

/-- Applying $f$ shifts the threshold index down by one: $f(b_{j+1}) = b_j$. -/
theorem IsPFSlopeMap.map_pfThreshold_succ (hf : IsPFSlopeMap f b) (j : ℕ) :
    f (pfThreshold f b (j + 1)) = pfThreshold f b j :=
  apply_pfInv hf (Set.Ioc_subset_Icc_self (pfThreshold_mem_Ioc_map_b hf j))

/-- Iterating $f$ $j$ times sends $b_{j + k}$ to $b_k$. -/
theorem IsPFSlopeMap.iterate_pfThreshold_add (hf : IsPFSlopeMap f b) (j k : ℕ) :
    (f^[j]) (pfThreshold f b (j + k)) = pfThreshold f b k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply, hf.map_pfThreshold_succ, ih]

/-- Iterating $f$ $k$ times sends $b_k$ to $f(b)$. -/
theorem IsPFSlopeMap.iterate_pfThreshold (hf : IsPFSlopeMap f b) (k : ℕ) :
    (f^[k]) (pfThreshold f b k) = f b := by
  simpa using hf.iterate_pfThreshold_add k 0

/-- The threshold sequence $b_0 = f(b) > b_1 = b > b_2 > \dots > b_k > 0$ is strictly
decreasing. -/
theorem IsPFSlopeMap.pfThreshold_strictAnti (hf : IsPFSlopeMap f b) :
    StrictAnti (pfThreshold f b) :=
  strictAnti_nat_of_succ_lt fun j ↦ pfInv_lt_self hf (pfThreshold_mem_Ioc_map_b hf j)

/-- For $k \ge 1$, the $k$-th threshold satisfies $b_k \le b$. -/
theorem IsPFSlopeMap.pfThreshold_le_self (hf : IsPFSlopeMap f b) {k : ℕ} (hk : 1 ≤ k) :
    pfThreshold f b k ≤ b :=
  (hf.pfThreshold_strictAnti.antitone hk).trans_eq hf.pfThreshold_one

/-- For $k \ge 1$, the $k$-th threshold lies in $(0, b]$. -/
theorem IsPFSlopeMap.pfThreshold_mem_Ioc (hf : IsPFSlopeMap f b) {k : ℕ} (hk : 1 ≤ k) :
    pfThreshold f b k ∈ Set.Ioc 0 b :=
  ⟨hf.pfThreshold_pos k, hf.pfThreshold_le_self hk⟩

end pfThresholdAPI

/-- Iterated local inverse $f^{-k} : [0, f(b)] \to [0, b_k]$ defined by $k$-fold iteration of
`pfInv f b`. -/
noncomputable def pfIterInv (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (pfInv f b)^[k] y

/-- Definitional unfolding of `pfIterInv`. -/
theorem pfIterInv_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (y : ℝ) :
    pfIterInv f b k y = (pfInv f b)^[k] y := rfl

@[simp, grind =]
theorem pfIterInv_zero (f : ℝ → ℝ) (b y : ℝ) : pfIterInv f b 0 y = y := rfl

/-- Step recurrence `pfIterInv f b (k + 1) y = pfInv f b (pfIterInv f b k y)`. -/
theorem pfIterInv_succ (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (y : ℝ) :
    pfIterInv f b (k + 1) y = pfInv f b (pfIterInv f b k y) :=
  Function.iterate_succ_apply' (pfInv f b) k y

/-- Evaluating `pfIterInv` at $f(b)$ recovers `pfThreshold`. -/
theorem pfIterInv_map_b (f : ℝ → ℝ) (b : ℝ) (k : ℕ) :
    pfIterInv f b k (f b) = pfThreshold f b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pfIterInv_succ, ih, pfThreshold_succ]

section pfIterInvAPI

variable {f : ℝ → ℝ} {b : ℝ}

/-- `pfIterInv f b k` fixes $0$. -/
theorem pfIterInv_zero_right (hf : IsPFSlopeMap f b) (k : ℕ) :
    pfIterInv f b k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pfIterInv_succ, ih, pfInv_zero hf]

/-- `pfIterInv f b k` maps $[0, f(b)]$ bijectively onto $[0, b_k]$. -/
theorem bijOn_pfIterInv_Icc (hf : IsPFSlopeMap f b) (k : ℕ) :
    Set.BijOn (pfIterInv f b k) (Set.Icc 0 (f b)) (Set.Icc 0 (pfThreshold f b k)) := by
  induction k with
  | zero => exact Set.bijOn_id (Set.Icc 0 (f b))
  | succ k ih =>
    have hsub : Set.Icc 0 (pfThreshold f b k) ⊆ Set.Icc 0 (f b) :=
      Set.Icc_subset_Icc_right (pfThreshold_mem_Ioc_map_b hf k).2
    have hcont : ContinuousOn (pfInv f b) (Set.Icc 0 (pfThreshold f b k)) :=
      (continuousOn_pfInv_Icc hf).mono hsub
    have hmono : StrictMonoOn (pfInv f b) (Set.Icc 0 (pfThreshold f b k)) :=
      (strictMonoOn_pfInv_Icc hf).mono hsub
    have himg : pfInv f b '' Set.Icc 0 (pfThreshold f b k) =
        Set.Icc 0 (pfThreshold f b (k + 1)) := by
      simpa [pfInv_zero hf, pfThreshold_succ] using
        hcont.image_Icc_of_monotoneOn (hf.pfThreshold_pos k).le hmono.monotoneOn
    have hstep : Set.BijOn (pfInv f b) (Set.Icc 0 (pfThreshold f b k))
        (Set.Icc 0 (pfThreshold f b (k + 1))) :=
      himg ▸ hmono.injOn.bijOn_image
    change Set.BijOn ((pfInv f b)^[k + 1]) (Set.Icc 0 (f b)) (Set.Icc 0 (pfThreshold f b (k + 1)))
    rw [Function.iterate_succ']
    exact hstep.comp ih

/-- `pfIterInv f b k` maps $(0, f(b))$ bijectively onto $(0, b_k)$. -/
theorem bijOn_pfIterInv_Ioo (hf : IsPFSlopeMap f b) (k : ℕ) :
    Set.BijOn (pfIterInv f b k) (Set.Ioo 0 (f b)) (Set.Ioo 0 (pfThreshold f b k)) := by
  induction k with
  | zero => exact Set.bijOn_id (Set.Ioo 0 (f b))
  | succ k ih =>
    have hsub : Set.Icc 0 (pfThreshold f b k) ⊆ Set.Icc 0 (f b) :=
      Set.Icc_subset_Icc_right (pfThreshold_mem_Ioc_map_b hf k).2
    have hcont : ContinuousOn (pfInv f b) (Set.Icc 0 (pfThreshold f b k)) :=
      (continuousOn_pfInv_Icc hf).mono hsub
    have hmono : StrictMonoOn (pfInv f b) (Set.Icc 0 (pfThreshold f b k)) :=
      (strictMonoOn_pfInv_Icc hf).mono hsub
    have himg : pfInv f b '' Set.Ioo 0 (pfThreshold f b k) =
        Set.Ioo 0 (pfThreshold f b (k + 1)) := by
      simpa [pfInv_zero hf, pfThreshold_succ] using
        hcont.image_Ioo_of_strictMonoOn (hf.pfThreshold_pos k).le hmono
    have hstep : Set.BijOn (pfInv f b) (Set.Ioo 0 (pfThreshold f b k))
        (Set.Ioo 0 (pfThreshold f b (k + 1))) :=
      himg ▸ (hmono.mono Set.Ioo_subset_Icc_self).injOn.bijOn_image
    change Set.BijOn ((pfInv f b)^[k + 1]) (Set.Ioo 0 (f b)) (Set.Ioo 0 (pfThreshold f b (k + 1)))
    rw [Function.iterate_succ']
    exact hstep.comp ih

/-- `pfIterInv f b k` maps $[0, f(b)]$ into $[0, b_k]$. -/
theorem pfIterInv_mem_Icc (hf : IsPFSlopeMap f b) (k : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc 0 (f b)) : pfIterInv f b k y ∈ Set.Icc 0 (pfThreshold f b k) :=
  (bijOn_pfIterInv_Icc hf k).mapsTo hy

/-- `pfIterInv f b k` maps $(0, f(b))$ into $(0, b_k)$. -/
theorem pfIterInv_mem_Ioo (hf : IsPFSlopeMap f b) (k : ℕ) {y : ℝ}
    (hy : y ∈ Set.Ioo 0 (f b)) : pfIterInv f b k y ∈ Set.Ioo 0 (pfThreshold f b k) :=
  (bijOn_pfIterInv_Ioo hf k).mapsTo hy

/-- `pfIterInv f b k` is strictly increasing on $[0, f(b)]$. -/
theorem strictMonoOn_pfIterInv_Icc (hf : IsPFSlopeMap f b) (k : ℕ) :
    StrictMonoOn (pfIterInv f b k) (Set.Icc 0 (f b)) := by
  induction k with
  | zero => exact strictMonoOn_id
  | succ k ih =>
    have hmaps : Set.MapsTo (pfIterInv f b k) (Set.Icc 0 (f b)) (Set.Icc 0 (f b)) :=
      (bijOn_pfIterInv_Icc hf k).mapsTo.mono_right
        (Set.Icc_subset_Icc_right (pfThreshold_mem_Ioc_map_b hf k).2)
    change StrictMonoOn ((pfInv f b)^[k + 1]) (Set.Icc 0 (f b))
    rw [Function.iterate_succ']
    exact (strictMonoOn_pfInv_Icc hf).comp ih hmaps

/-- `pfIterInv f b k` is strictly increasing on $(0, f(b))$. -/
theorem strictMonoOn_pfIterInv_Ioo (hf : IsPFSlopeMap f b) (k : ℕ) :
    StrictMonoOn (pfIterInv f b k) (Set.Ioo 0 (f b)) :=
  (strictMonoOn_pfIterInv_Icc hf k).mono Set.Ioo_subset_Icc_self

/-- `pfIterInv f b k` is continuous on $[0, f(b)]$. -/
theorem continuousOn_pfIterInv_Icc (hf : IsPFSlopeMap f b) (k : ℕ) :
    ContinuousOn (pfIterInv f b k) (Set.Icc 0 (f b)) := by
  induction k with
  | zero => exact continuousOn_id
  | succ k ih =>
    have hmaps : Set.MapsTo (pfIterInv f b k) (Set.Icc 0 (f b)) (Set.Icc 0 (f b)) :=
      (bijOn_pfIterInv_Icc hf k).mapsTo.mono_right
        (Set.Icc_subset_Icc_right (pfThreshold_mem_Ioc_map_b hf k).2)
    change ContinuousOn ((pfInv f b)^[k + 1]) (Set.Icc 0 (f b))
    rw [Function.iterate_succ']
    exact (continuousOn_pfInv_Icc hf).comp ih hmaps

/-- `pfIterInv f b k` is continuous on $(0, f(b))$. -/
theorem continuousOn_pfIterInv_Ioo (hf : IsPFSlopeMap f b) (k : ℕ) :
    ContinuousOn (pfIterInv f b k) (Set.Ioo 0 (f b)) :=
  (continuousOn_pfIterInv_Icc hf k).mono Set.Ioo_subset_Icc_self

/-- Right-inverse identity $f^k(f^{-k}(y)) = y$ for $y \in [0, f(b)]$. -/
theorem iterate_pfIterInv (hf : IsPFSlopeMap f b) (k : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc 0 (f b)) : (f^[k]) (pfIterInv f b k y) = y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmem : pfIterInv f b k y ∈ Set.Icc 0 (f b) :=
      Set.Icc_subset_Icc_right (pfThreshold_mem_Ioc_map_b hf k).2 (pfIterInv_mem_Icc hf k hy)
    rw [Function.iterate_succ_apply, pfIterInv_succ, apply_pfInv hf hmem, ih]

/-- Left-inverse identity $f^{-k}(f^k(x)) = x$ for $x \in [0, b_k]$. -/
theorem pfIterInv_iterate (hf : IsPFSlopeMap f b) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (pfThreshold f b k)) : pfIterInv f b k ((f^[k]) x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hxb : x ∈ Set.Icc 0 b :=
      Set.Icc_subset_Icc_right (hf.pfThreshold_le_self (Nat.succ_pos k)) hx
    have hfx : f x ∈ Set.Icc 0 (pfThreshold f b k) := by
      refine ⟨hf.nonneg hx.1, ?_⟩
      calc
        f x ≤ f (pfThreshold f b (k + 1)) :=
          hf.strictMonoOn_Icc.monotoneOn hxb
            ⟨(hf.pfThreshold_pos (k + 1)).le, hf.pfThreshold_le_self (Nat.succ_pos k)⟩ hx.2
        _ = pfThreshold f b k := hf.map_pfThreshold_succ k
    rw [Function.iterate_succ_apply, pfIterInv_succ, ih hfx, pfInv_apply hf hxb]

end pfIterInvAPI

/-! ### Lemma 1: Iteration Closure of `IsPFSlopeMap` -/

/-- If $f$ satisfies `IsPFSlopeMap f b`, then for every $k \ge 1$ the $k$-th iterate $f^k$
satisfies `IsPFSlopeMap (f^[k]) (pfThreshold f b k)`. -/
theorem IsPFSlopeMap.iterate {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) {k : ℕ}
    (hk : 1 ≤ k) : IsPFSlopeMap (f^[k]) (pfThreshold f b k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    change IsPFSlopeMap f (pfThreshold f b 1)
    rwa [hf.pfThreshold_one]
  | succ n ih =>
    let k' : ℕ := n + 1
    let bn1 : ℝ := pfThreshold f b (k' + 1)
    have hbn1_lt_bn : bn1 < pfThreshold f b k' :=
      hf.pfThreshold_strictAnti (Nat.lt_succ_self k')
    have ih' : IsPFSlopeMap (f^[k']) bn1 :=
      ih.mono ⟨hf.pfThreshold_pos (k' + 1), hbn1_lt_bn.le⟩
    have hiter_bn1 : (f^[k']) bn1 = b := by
      calc
        (f^[k']) (pfThreshold f b (k' + 1)) = pfThreshold f b 1 :=
          hf.iterate_pfThreshold_add k' 1
        _ = b := hf.pfThreshold_one
    have hmaps_Ioc : Set.MapsTo (f^[k']) (Set.Ioc 0 bn1) (Set.Ioc 0 b) := by
      intro x hx
      refine ⟨ih'.pos_of_mem_Ioc hx, ?_⟩
      calc
        (f^[k']) x ≤ (f^[k']) bn1 :=
          ih'.strictMonoOn_Ioc.monotoneOn hx ⟨ih'.b_pos, le_rfl⟩ hx.2
        _ = b := hiter_bn1
    change IsPFSlopeMap (f^[k' + 1]) bn1
    refine ⟨hf.pfThreshold_pos (k' + 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ']
      exact hf.mapsTo_nonneg.comp ih.mapsTo_nonneg
    · rw [Function.iterate_succ']
      exact hf.continuousOn_nonneg.comp ih.continuousOn_nonneg ih.mapsTo_nonneg
    · rw [Function.iterate_succ_apply', ih.map_zero, hf.map_zero]
    · rw [Function.iterate_succ']
      exact hf.strictMonoOn_Ioc.comp ih'.strictMonoOn_Ioc hmaps_Ioc
    · intro x₁ hx₁ x₂ hx₂ hlt
      dsimp only
      rw [Function.iterate_succ_apply' f k', Function.iterate_succ_apply' f k']
      have hu₁ : (f^[k']) x₁ ∈ Set.Ioc 0 b := hmaps_Ioc hx₁
      have hu₂ : (f^[k']) x₂ ∈ Set.Ioc 0 b := hmaps_Ioc hx₂
      have hu_lt : (f^[k']) x₁ < (f^[k']) x₂ := ih'.strictMonoOn_Ioc hx₁ hx₂ hlt
      have hq1 : f ((f^[k']) x₂) / (f^[k']) x₂ <
          f ((f^[k']) x₁) / (f^[k']) x₁ :=
        hf.strictAntiOn_div_Ioc hu₁ hu₂ hu_lt
      have hq2 : (f^[k']) x₂ / x₂ < (f^[k']) x₁ / x₁ :=
        ih'.strictAntiOn_div_Ioc hx₁ hx₂ hlt
      have hpos1 : 0 < f ((f^[k']) x₂) / (f^[k']) x₂ :=
        div_pos (hf.pos_of_mem_Ioc hu₂) hu₂.1
      have hpos2 : 0 < (f^[k']) x₂ / x₂ := div_pos hu₂.1 hx₂.1
      have hprod := mul_lt_mul'' hq1 hq2 hpos1.le hpos2.le
      rwa [div_mul_div_cancel₀ hu₂.1.ne', div_mul_div_cancel₀ hu₁.1.ne'] at hprod
    · rw [hf.iterate_pfThreshold (k' + 1), ← pfThreshold_zero f b]
      exact hf.pfThreshold_strictAnti (Nat.succ_pos k')
    · intro x hxb
      have hx_pos : 0 < x := ih'.b_pos.trans hxb
      have hu_nonneg : 0 ≤ (f^[k']) x := ih'.nonneg hx_pos.le
      rw [Function.iterate_succ_apply' f k', hf.iterate_pfThreshold (k' + 1)]
      rcases lt_or_ge ((f^[k']) x) b with hub | hbu
      · have hfu_lt : f ((f^[k']) x) < f b :=
          hf.strictMonoOn_Icc ⟨hu_nonneg, hub.le⟩ ⟨hf.b_pos.le, le_rfl⟩ hub
        exact (div_lt_div_of_pos_right hfu_lt hx_pos).trans
          (div_lt_div_of_pos_left hf.map_b_pos ih'.b_pos hxb)
      · have hu_pos : 0 < (f^[k']) x := hf.b_pos.trans_le hbu
        have hfu_le : f ((f^[k']) x) / (f^[k']) x ≤ f b / b := by
          rcases hbu.eq_or_lt with heq | hgt
          · rw [heq]
          · exact (hf.div_lt_div_of_gt hgt).le
        have hux_lt : (f^[k']) x / x < b / bn1 := by
          simpa [hiter_bn1] using ih'.div_lt_div_of_gt hxb
        have hux_pos : 0 < (f^[k']) x / x := div_pos hu_pos hx_pos
        calc
          f ((f^[k']) x) / x =
              (f ((f^[k']) x) / (f^[k']) x) * ((f^[k']) x / x) := by
            rw [div_mul_div_cancel₀ hu_pos.ne']
          _ ≤ (f b / b) * ((f^[k']) x / x) :=
            mul_le_mul_of_nonneg_right hfu_le hux_pos.le
          _ < (f b / b) * (b / bn1) :=
            mul_lt_mul_of_pos_left hux_lt (div_pos hf.map_b_pos hf.b_pos)
          _ = f b / bn1 := div_mul_div_cancel₀ hf.b_pos.ne'

/-! ### Ratio Function $\Psi_k$, Right-Hand Limit at $0$, and Lemma 2 -/

/-- The ratio map $\Psi_k(x) = x / f^k(x)$ for $x \ne 0$, extended to $x = 0$ by the right-hand
limit $\lim_{y \to 0^+} y / f^k(y)$. -/
noncomputable def pfPsi (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then limUnder (𝓝[>] (0 : ℝ)) (fun y ↦ y / (f^[k]) y)
  else x / (f^[k]) x

/-- Definitional unfolding of `pfPsi`. -/
theorem pfPsi_def (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    pfPsi f k x =
      if x = 0 then limUnder (𝓝[>] (0 : ℝ)) (fun y ↦ y / (f^[k]) y)
      else x / (f^[k]) x := rfl

@[simp, grind =]
theorem pfPsi_zero (f : ℝ → ℝ) (k : ℕ) :
    pfPsi f k 0 = limUnder (𝓝[>] (0 : ℝ)) (fun y ↦ y / (f^[k]) y) := by
  simp [pfPsi]

/-- Away from $0$, `pfPsi f k x` equals $x / f^k(x)$. -/
theorem pfPsi_of_ne_zero (f : ℝ → ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    pfPsi f k x = x / (f^[k]) x := by
  simp [pfPsi, hx]

/-- For $x > 0$, `pfPsi f k x` equals $x / f^k(x)$. -/
theorem pfPsi_of_pos (f : ℝ → ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    pfPsi f k x = x / (f^[k]) x :=
  pfPsi_of_ne_zero f k hx.ne'

/-- Inverse $\Psi_k^{-1} : (\Psi_k(0), \Psi_k(b_k)) \to (0, b_k)$ of `pfPsi f k` on
$(0, b_k)$. -/
noncomputable def pfPsiInv (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (μ : ℝ) : ℝ :=
  Function.invFunOn (pfPsi f k) (Set.Ioo 0 (pfThreshold f b k)) μ

/-- Definitional unfolding of `pfPsiInv`. -/
theorem pfPsiInv_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (μ : ℝ) :
    pfPsiInv f b k μ = Function.invFunOn (pfPsi f k) (Set.Ioo 0 (pfThreshold f b k)) μ := rfl

section pfPsiAPI

variable {f : ℝ → ℝ} {b : ℝ} {k : ℕ}

private lemma strictMonoOn_div_iterate_Ioc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    StrictMonoOn (fun x ↦ x / (f^[k]) x) (Set.Ioc 0 (pfThreshold f b k)) := by
  have hfk := hf.iterate hk
  intro x₁ hx₁ x₂ hx₂ hlt
  have hanti : (f^[k]) x₂ / x₂ < (f^[k]) x₁ / x₁ := hfk.strictAntiOn_div_Ioc hx₁ hx₂ hlt
  have hpos : 0 < (f^[k]) x₂ / x₂ := div_pos (hfk.pos_of_mem_Ioc hx₂) hx₂.1
  simpa [inv_div] using inv_strictAnti₀ hpos hanti

private lemma bddBelow_image_div_iterate_Ioc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    BddBelow ((fun x ↦ x / (f^[k]) x) '' Set.Ioc 0 (pfThreshold f b k)) := by
  have hfk := hf.iterate hk
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (div_pos hx.1 (hfk.pos_of_mem_Ioc hx)).le

private lemma sInf_image_div_iterate_Ioo_eq_Ioc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    sInf ((fun x ↦ x / (f^[k]) x) '' Set.Ioo 0 (pfThreshold f b k)) =
      sInf ((fun x ↦ x / (f^[k]) x) '' Set.Ioc 0 (pfThreshold f b k)) := by
  let q : ℝ → ℝ := fun x ↦ x / (f^[k]) x
  have hB : 0 < pfThreshold f b k := hf.pfThreshold_pos k
  have hmono := strictMonoOn_div_iterate_Ioc hf hk
  have hbddIoc := bddBelow_image_div_iterate_Ioc hf hk
  have hbddIoo : BddBelow (q '' Set.Ioo 0 (pfThreshold f b k)) :=
    hbddIoc.mono (Set.image_mono Set.Ioo_subset_Ioc_self)
  have hneIoo : (q '' Set.Ioo 0 (pfThreshold f b k)).Nonempty :=
    (Set.nonempty_Ioo.mpr hB).image q
  have hneIoc : (q '' Set.Ioc 0 (pfThreshold f b k)).Nonempty :=
    (Set.nonempty_Ioc.mpr hB).image q
  refine le_antisymm ?_
    (csInf_le_csInf hbddIoc hneIoo (Set.image_mono Set.Ioo_subset_Ioc_self))
  refine le_csInf hneIoc ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases hx.2.eq_or_lt with rfl | hlt
  · have hhalf : pfThreshold f b k / 2 ∈ Set.Ioo 0 (pfThreshold f b k) :=
      ⟨half_pos hB, half_lt_self hB⟩
    exact (csInf_le hbddIoo (Set.mem_image_of_mem q hhalf)).trans
      (hmono (Set.Ioo_subset_Ioc_self hhalf) ⟨hB, le_rfl⟩ hhalf.2).le
  · exact csInf_le hbddIoo (Set.mem_image_of_mem q ⟨hx.1, hlt⟩)

private lemma tendsto_div_iterate_sInf_Ioc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    Filter.Tendsto (fun x ↦ x / (f^[k]) x) (𝓝[>] (0 : ℝ))
      (𝓝 (sInf ((fun x ↦ x / (f^[k]) x) '' Set.Ioc 0 (pfThreshold f b k)))) := by
  let q : ℝ → ℝ := fun x ↦ x / (f^[k]) x
  have hB : 0 < pfThreshold f b k := hf.pfThreshold_pos k
  have hmonoIoo : MonotoneOn q (Set.Ioo 0 (pfThreshold f b k)) :=
    ((strictMonoOn_div_iterate_Ioc hf hk).mono Set.Ioo_subset_Ioc_self).monotoneOn
  have hbddIoo : BddBelow (q '' Set.Ioo 0 (pfThreshold f b k)) :=
    (bddBelow_image_div_iterate_Ioc hf hk).mono (Set.image_mono Set.Ioo_subset_Ioc_self)
  rw [← sInf_image_div_iterate_Ioo_eq_Ioc hf hk]
  exact hmonoIoo.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.mpr hB) hbddIoo

/-- At $x = 0$, $\Psi_k(0)$ coincides with the infimum of $x / f^k(x)$ over $(0, b_k]$. -/
theorem pfPsi_zero_eq_sInf (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    pfPsi f k 0 = sInf ((fun x ↦ x / (f^[k]) x) '' Set.Ioc 0 (pfThreshold f b k)) := by
  rw [pfPsi_zero, (tendsto_div_iterate_sInf_Ioc hf hk).limUnder_eq]

/-- Existence and evaluation of the right-hand limit $\lim_{x \to 0^+} x / f^k(x) = \Psi_k(0)$. -/
theorem IsPFSlopeMap.tendsto_div_iterate_nhdsWithin_Ioi_zero (hf : IsPFSlopeMap f b)
    (hk : 1 ≤ k) :
    Filter.Tendsto (fun x ↦ x / (f^[k]) x) (𝓝[>] 0) (𝓝 (pfPsi f k 0)) := by
  rw [pfPsi_zero_eq_sInf hf hk]
  exact tendsto_div_iterate_sInf_Ioc hf hk

/-- Nonnegativity $0 \le \Psi_k(0)$ of the right-hand limit at $0$. -/
theorem pfPsi_zero_nonneg (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    0 ≤ pfPsi f k 0 := by
  have hfk := hf.iterate hk
  rw [pfPsi_zero_eq_sInf hf hk]
  refine le_csInf ((Set.nonempty_Ioc.mpr hfk.b_pos).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (div_pos hx.1 (hfk.pos_of_mem_Ioc hx)).le

/-- Strict lower bound $\Psi_k(0) < \Psi_k(x)$ for every $x \in (0, b_k]$. -/
theorem pfPsi_zero_lt_pfPsi (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (pfThreshold f b k)) : pfPsi f k 0 < pfPsi f k x := by
  have hhalf : x / 2 ∈ Set.Ioc 0 (pfThreshold f b k) :=
    ⟨half_pos hx.1, (half_lt_self hx.1).le.trans hx.2⟩
  have hle : pfPsi f k 0 ≤ (x / 2) / (f^[k]) (x / 2) := by
    rw [pfPsi_zero_eq_sInf hf hk]
    exact csInf_le (bddBelow_image_div_iterate_Ioc hf hk) (Set.mem_image_of_mem _ hhalf)
  have hlt : (x / 2) / (f^[k]) (x / 2) < x / (f^[k]) x :=
    strictMonoOn_div_iterate_Ioc hf hk hhalf hx (half_lt_self hx.1)
  simpa [pfPsi_of_pos f k hx.1] using hle.trans_lt hlt

/-- Strict inequality $\Psi_k(0) < \Psi_k(b_k)$. -/
theorem pfPsi_zero_lt_pfPsi_threshold (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    pfPsi f k 0 < pfPsi f k (pfThreshold f b k) :=
  pfPsi_zero_lt_pfPsi hf hk ⟨hf.pfThreshold_pos k, le_rfl⟩

/-- At $b_k$, $\Psi_k(b_k) = b_k / f(b)$. -/
theorem pfPsi_threshold_eq (hf : IsPFSlopeMap f b) :
    pfPsi f k (pfThreshold f b k) = pfThreshold f b k / f b := by
  rw [pfPsi_of_pos f k (hf.pfThreshold_pos k), hf.iterate_pfThreshold k]

/-- For $k \ge 1$, $\Psi_k(b_k) < 1$. -/
theorem pfPsi_threshold_lt_one (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    pfPsi f k (pfThreshold f b k) < 1 := by
  rw [pfPsi_threshold_eq hf, div_lt_one hf.map_b_pos]
  simpa using hf.pfThreshold_strictAnti (Nat.pos_of_ne_zero (by omega))

/-- `pfPsi f k` is strictly increasing on $[0, b_k]$. -/
theorem strictMonoOn_pfPsi_Icc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    StrictMonoOn (pfPsi f k) (Set.Icc 0 (pfThreshold f b k)) := by
  intro x hx y hy hxy
  have hyIoc : y ∈ Set.Ioc 0 (pfThreshold f b k) := ⟨hx.1.trans_lt hxy, hy.2⟩
  rcases hx.1.eq_or_lt with rfl | hxpos
  · exact pfPsi_zero_lt_pfPsi hf hk hyIoc
  · rw [pfPsi_of_pos f k hxpos, pfPsi_of_pos f k hyIoc.1]
    exact strictMonoOn_div_iterate_Ioc hf hk ⟨hxpos, hx.2⟩ hyIoc hxy

/-- `pfPsi f k` is strictly increasing on $(0, b_k)$. -/
theorem strictMonoOn_pfPsi_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    StrictMonoOn (pfPsi f k) (Set.Ioo 0 (pfThreshold f b k)) :=
  (strictMonoOn_pfPsi_Icc hf hk).mono Set.Ioo_subset_Icc_self

/-- `pfPsi f k` is continuous on $[0, b_k]$. -/
theorem continuousOn_pfPsi_Icc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    ContinuousOn (pfPsi f k) (Set.Icc 0 (pfThreshold f b k)) := by
  have hfk := hf.iterate hk
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hxpos
  · have htend : Filter.Tendsto (pfPsi f k) (𝓝[>] 0) (𝓝 (pfPsi f k 0)) := by
      refine (hf.tendsto_div_iterate_nhdsWithin_Ioi_zero hk).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (pfPsi_of_pos f k hy).symm
    have hIci : ContinuousWithinAt (pfPsi f k) (Set.Ici 0) 0 :=
      continuousWithinAt_Ioi_iff_Ici.mp htend
    exact hIci.mono Set.Icc_subset_Ici_self
  · have hfx_ne : (f^[k]) x ≠ 0 := (hfk.pos_of_mem_Ioc ⟨hxpos, hx.2⟩).ne'
    have hcont_q : ContinuousWithinAt (fun y ↦ y / (f^[k]) y)
        (Set.Icc 0 (pfThreshold f b k)) x :=
      continuousWithinAt_id.div
        ((hfk.continuousOn_nonneg.mono Set.Icc_subset_Ici_self) x hx) hfx_ne
    refine hcont_q.congr_of_eventuallyEq ?_ (pfPsi_of_pos f k hxpos)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hxpos)] with y hy
    exact pfPsi_of_pos f k hy

/-- `pfPsi f k` is continuous on $(0, b_k)$. -/
theorem continuousOn_pfPsi_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    ContinuousOn (pfPsi f k) (Set.Ioo 0 (pfThreshold f b k)) :=
  (continuousOn_pfPsi_Icc hf hk).mono Set.Ioo_subset_Icc_self

private lemma image_pfPsi_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    pfPsi f k '' Set.Ioo 0 (pfThreshold f b k) =
      Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k)) :=
  (continuousOn_pfPsi_Icc hf hk).image_Ioo_of_strictMonoOn (hf.pfThreshold_pos k).le
    (strictMonoOn_pfPsi_Icc hf hk)

/-- `pfPsi f k` maps $[0, b_k]$ bijectively onto $[\Psi_k(0), \Psi_k(b_k)]$. -/
theorem bijOn_pfPsi_Icc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    Set.BijOn (pfPsi f k) (Set.Icc 0 (pfThreshold f b k))
      (Set.Icc (pfPsi f k 0) (pfPsi f k (pfThreshold f b k))) := by
  have himg := (continuousOn_pfPsi_Icc hf hk).image_Icc_of_monotoneOn (hf.pfThreshold_pos k).le
    (strictMonoOn_pfPsi_Icc hf hk).monotoneOn
  exact himg ▸ (strictMonoOn_pfPsi_Icc hf hk).injOn.bijOn_image

/-- `pfPsi f k` maps $(0, b_k)$ bijectively onto $(\Psi_k(0), \Psi_k(b_k))$. -/
theorem bijOn_pfPsi_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    Set.BijOn (pfPsi f k) (Set.Ioo 0 (pfThreshold f b k))
      (Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k))) :=
  image_pfPsi_Ioo hf hk ▸ (strictMonoOn_pfPsi_Ioo hf hk).injOn.bijOn_image

/-- `pfPsiInv f b k` maps $(\Psi_k(0), \Psi_k(b_k))$ bijectively onto $(0, b_k)$. -/
theorem bijOn_pfPsiInv_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    Set.BijOn (pfPsiInv f b k)
      (Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k)))
      (Set.Ioo 0 (pfThreshold f b k)) :=
  bijOn_invFunOn_of_image (strictMonoOn_pfPsi_Ioo hf hk) (image_pfPsi_Ioo hf hk)

/-- `pfPsiInv f b k` maps $(\Psi_k(0), \Psi_k(b_k))$ into $(0, b_k)$. -/
theorem pfPsiInv_mem_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k))) :
    pfPsiInv f b k μ ∈ Set.Ioo 0 (pfThreshold f b k) :=
  (bijOn_pfPsiInv_Ioo hf hk).mapsTo hμ

/-- Right-inverse identity $\Psi_k(\Psi_k^{-1}(\mu)) = \mu$ on $(\Psi_k(0), \Psi_k(b_k))$. -/
theorem pfPsi_pfPsiInv (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k))) :
    pfPsi f k (pfPsiInv f b k μ) = μ :=
  (bijOn_pfPsi_Ioo hf hk).surjOn.rightInvOn_invFunOn hμ

/-- Left-inverse identity $\Psi_k^{-1}(\Psi_k(x)) = x$ on $(0, b_k)$. -/
theorem pfPsiInv_pfPsi (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (pfThreshold f b k)) :
    pfPsiInv f b k (pfPsi f k x) = x :=
  (bijOn_pfPsi_Ioo hf hk).injOn.leftInvOn_invFunOn hx

/-- `pfPsiInv f b k` is strictly increasing on $(\Psi_k(0), \Psi_k(b_k))$. -/
theorem strictMonoOn_pfPsiInv_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    StrictMonoOn (pfPsiInv f b k)
      (Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k))) :=
  strictMonoOn_invFunOn_of_image (strictMonoOn_pfPsi_Ioo hf hk) (image_pfPsi_Ioo hf hk)

/-- `pfPsiInv f b k` is continuous on $(\Psi_k(0), \Psi_k(b_k))$. -/
theorem continuousOn_pfPsiInv_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    ContinuousOn (pfPsiInv f b k)
      (Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k))) :=
  continuousOn_invFunOn_of_image (strictMonoOn_pfPsi_Ioo hf hk) (image_pfPsi_Ioo hf hk)

end pfPsiAPI

/-! ### Control Parameter $\nu(x^*)$ and Lemma 3 -/

/-- Control parameter $\nu(x^*) = \Psi_k(f^{-k}(x^*))$ associated with a target state
$x^* \in (0, f(b))$. -/
noncomputable def pfControlParam (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar : ℝ) : ℝ :=
  pfPsi f k (pfIterInv f b k xStar)

/-- Definitional unfolding of `pfControlParam`. -/
theorem pfControlParam_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar : ℝ) :
    pfControlParam f b k xStar = pfPsi f k (pfIterInv f b k xStar) := rfl

section pfControlParamAPI

variable {f : ℝ → ℝ} {b : ℝ} {k : ℕ}

/-- Explicit quotient formula $\nu(x^*) = f^{-k}(x^*) / x^*$ for $x^* \in (0, f(b))$. -/
theorem pfControlParam_eq_div (hf : IsPFSlopeMap f b) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    pfControlParam f b k xStar = pfIterInv f b k xStar / xStar := by
  have hxHat : pfIterInv f b k xStar ∈ Set.Ioo 0 (pfThreshold f b k) :=
    pfIterInv_mem_Ioo hf k hxStar
  rw [pfControlParam_def, pfPsi_of_pos f k hxHat.1,
    iterate_pfIterInv hf k (Set.Ioo_subset_Icc_self hxStar)]

/-- Scaling identity $\nu(x^*) x^* = f^{-k}(x^*)$ for $x^* \in (0, f(b))$. -/
theorem pfControlParam_mul_self (hf : IsPFSlopeMap f b) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    pfControlParam f b k xStar * xStar = pfIterInv f b k xStar := by
  rw [pfControlParam_eq_div hf hxStar, div_mul_cancel₀ _ hxStar.1.ne']

/-- Fixed-point identity $f^k(\nu(x^*) x^*) = x^*$ for $x^* \in (0, f(b))$. -/
theorem iterate_pfControlParam_mul_self (hf : IsPFSlopeMap f b) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    (f^[k]) (pfControlParam f b k xStar * xStar) = xStar := by
  rw [pfControlParam_mul_self hf hxStar,
    iterate_pfIterInv hf k (Set.Ioo_subset_Icc_self hxStar)]

/-- Recovering $\hat{x} = f^{-k}(x^*)$ via $\Psi_k^{-1}(\nu(x^*)) = f^{-k}(x^*)$. -/
theorem pfPsiInv_pfControlParam (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    pfPsiInv f b k (pfControlParam f b k xStar) = pfIterInv f b k xStar :=
  pfPsiInv_pfPsi hf hk (pfIterInv_mem_Ioo hf k hxStar)

/-- For $x^* \in (0, f(b))$, $\nu(x^*)$ lies in $(\Psi_k(0), \Psi_k(b_k))$. -/
theorem pfControlParam_mem_Ioo_pfPsi (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    pfControlParam f b k xStar ∈
      Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k)) :=
  (bijOn_pfPsi_Ioo hf hk).mapsTo (pfIterInv_mem_Ioo hf k hxStar)

/-- Inclusion $(\Psi_k(0), \Psi_k(b_k)) \subseteq (0, 1)$ for $k \ge 1$. -/
theorem Ioo_pfPsi_subset_Ioo_zero_one (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k)) ⊆ Set.Ioo 0 1 :=
  Set.Ioo_subset_Ioo (pfPsi_zero_nonneg hf hk) (pfPsi_threshold_lt_one hf hk).le

/-- For $x^* \in (0, f(b))$ and $k \ge 1$, $\nu(x^*) \in (0, 1)$. -/
theorem pfControlParam_mem_Ioo_zero_one (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    pfControlParam f b k xStar ∈ Set.Ioo 0 1 :=
  Ioo_pfPsi_subset_Ioo_zero_one hf hk (pfControlParam_mem_Ioo_pfPsi hf hk hxStar)

/-- `pfControlParam f b k` is strictly increasing on $(0, f(b))$. -/
theorem strictMonoOn_pfControlParam_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    StrictMonoOn (pfControlParam f b k) (Set.Ioo 0 (f b)) :=
  (strictMonoOn_pfPsi_Ioo hf hk).comp (strictMonoOn_pfIterInv_Ioo hf k)
    (bijOn_pfIterInv_Ioo hf k).mapsTo

/-- `pfControlParam f b k` is continuous on $(0, f(b))$. -/
theorem continuousOn_pfControlParam_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    ContinuousOn (pfControlParam f b k) (Set.Ioo 0 (f b)) :=
  (continuousOn_pfPsi_Ioo hf hk).comp (continuousOn_pfIterInv_Ioo hf k)
    (bijOn_pfIterInv_Ioo hf k).mapsTo

/-- `pfControlParam f b k` maps $(0, f(b))$ bijectively onto $(\Psi_k(0), \Psi_k(b_k))$. -/
theorem bijOn_pfControlParam_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) :
    Set.BijOn (pfControlParam f b k) (Set.Ioo 0 (f b))
      (Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k))) :=
  (bijOn_pfPsi_Ioo hf hk).comp (bijOn_pfIterInv_Ioo hf k)

end pfControlParamAPI

/-! ### Deterministic and Variable-Intensity PF Trajectories and $k$-Cycle Decomposition -/

/-- Trajectory of the proportional feedback difference equation with variable control intensity
sequence `νSeq` applied at every step $n$ divisible by $k$:
$x_0$ at $n = 0$, $x_{n+1} = f(\nu_n x_n)$ when $k \mid n$, and $x_{n+1} = f(x_n)$ otherwise. -/
noncomputable def varPFOrbit (f : ℝ → ℝ) (k : ℕ) (νSeq : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    if k ∣ n then f (νSeq n * varPFOrbit f k νSeq x₀ n)
    else f (varPFOrbit f k νSeq x₀ n)

@[simp, grind =]
theorem varPFOrbit_zero (f : ℝ → ℝ) (k : ℕ) (νSeq : ℕ → ℝ) (x₀ : ℝ) :
    varPFOrbit f k νSeq x₀ 0 = x₀ := rfl

/-- One-step unfolding of `varPFOrbit`. -/
theorem varPFOrbit_succ (f : ℝ → ℝ) (k : ℕ) (νSeq : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    varPFOrbit f k νSeq x₀ (n + 1) =
      if k ∣ n then f (νSeq n * varPFOrbit f k νSeq x₀ n)
      else f (varPFOrbit f k νSeq x₀ n) := rfl

@[simp]
theorem varPFOrbit_succ_of_dvd (f : ℝ → ℝ) {k : ℕ} (νSeq : ℕ → ℝ) (x₀ : ℝ) {n : ℕ}
    (h : k ∣ n) :
    varPFOrbit f k νSeq x₀ (n + 1) = f (νSeq n * varPFOrbit f k νSeq x₀ n) := by
  simp [varPFOrbit_succ, h]

@[simp]
theorem varPFOrbit_succ_of_not_dvd (f : ℝ → ℝ) {k : ℕ} (νSeq : ℕ → ℝ) (x₀ : ℝ) {n : ℕ}
    (h : ¬ k ∣ n) :
    varPFOrbit f k νSeq x₀ (n + 1) = f (varPFOrbit f k νSeq x₀ n) := by
  simp [varPFOrbit_succ, h]

/-- Deterministic proportional feedback trajectory with constant reduction factor $\nu$ applied at
every $k$-th step ($k \mid n$). -/
noncomputable def detPFOrbit (f : ℝ → ℝ) (k : ℕ) (ν x₀ : ℝ) : ℕ → ℝ :=
  varPFOrbit f k (fun _ ↦ ν) x₀

/-- Definitional unfolding of `detPFOrbit`. -/
theorem detPFOrbit_def (f : ℝ → ℝ) (k : ℕ) (ν x₀ : ℝ) :
    detPFOrbit f k ν x₀ = varPFOrbit f k (fun _ ↦ ν) x₀ := rfl

@[simp, grind =]
theorem detPFOrbit_zero (f : ℝ → ℝ) (k : ℕ) (ν x₀ : ℝ) :
    detPFOrbit f k ν x₀ 0 = x₀ := rfl

/-- One-step unfolding of `detPFOrbit`. -/
theorem detPFOrbit_succ (f : ℝ → ℝ) (k : ℕ) (ν x₀ : ℝ) (n : ℕ) :
    detPFOrbit f k ν x₀ (n + 1) =
      if k ∣ n then f (ν * detPFOrbit f k ν x₀ n)
      else f (detPFOrbit f k ν x₀ n) := rfl

@[simp]
theorem detPFOrbit_succ_of_dvd (f : ℝ → ℝ) {k : ℕ} (ν x₀ : ℝ) {n : ℕ} (h : k ∣ n) :
    detPFOrbit f k ν x₀ (n + 1) = f (ν * detPFOrbit f k ν x₀ n) := by
  simp [detPFOrbit_succ, h]

@[simp]
theorem detPFOrbit_succ_of_not_dvd (f : ℝ → ℝ) {k : ℕ} (ν x₀ : ℝ) {n : ℕ} (h : ¬ k ∣ n) :
    detPFOrbit f k ν x₀ (n + 1) = f (detPFOrbit f k ν x₀ n) := by
  simp [detPFOrbit_succ, h]

/-- $k$-step skeleton trajectory $z_0$ at $m = 0$ and $z_{m+1} = f^k(\nu_m z_m)$. -/
noncomputable def varPFSkeleton (f : ℝ → ℝ) (k : ℕ) (νSeq : ℕ → ℝ) (z₀ : ℝ) : ℕ → ℝ
  | 0 => z₀
  | m + 1 => (f^[k]) (νSeq m * varPFSkeleton f k νSeq z₀ m)

@[simp, grind =]
theorem varPFSkeleton_zero (f : ℝ → ℝ) (k : ℕ) (νSeq : ℕ → ℝ) (z₀ : ℝ) :
    varPFSkeleton f k νSeq z₀ 0 = z₀ := rfl

@[simp, grind =]
theorem varPFSkeleton_succ (f : ℝ → ℝ) (k : ℕ) (νSeq : ℕ → ℝ) (z₀ : ℝ) (m : ℕ) :
    varPFSkeleton f k νSeq z₀ (m + 1) = (f^[k]) (νSeq m * varPFSkeleton f k νSeq z₀ m) := rfl

section OrbitDecomposition

/-- Cycle-phase evaluation of `varPFOrbit`: for $1 \le j \le k$, the $(m k + j)$-th state equals
$f^j(\nu_{m k} x_{m k})$. -/
theorem varPFOrbit_mul_add {f : ℝ → ℝ} {k : ℕ} {νSeq : ℕ → ℝ} {x₀ : ℝ}
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) (m : ℕ) :
    varPFOrbit f k νSeq x₀ (m * k + j) =
      (f^[j]) (νSeq (m * k) * varPFOrbit f k νSeq x₀ (m * k)) := by
  induction j with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · have hnot_dvd : ¬ k ∣ (m * k + i) := by
        intro hdvd
        have hdvd_i : k ∣ i := (Nat.dvd_add_right (dvd_mul_left k m)).mp hdvd
        exact absurd (Nat.le_of_dvd hi_pos hdvd_i) (by omega)
      rw [← Nat.add_assoc, varPFOrbit_succ_of_not_dvd f νSeq x₀ hnot_dvd,
        ih (by omega) (by omega), Function.iterate_succ_apply']

/-- Subsequence reduction of `varPFOrbit` along multiples of $k$: for $k \ge 1$, the sampled states
$x_{m k}$ satisfy the $k$-step skeleton recurrence `varPFSkeleton` with control sequence
$m \mapsto \nu_{m k}$. -/
theorem varPFOrbit_mul_eq_varPFSkeleton {f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) {νSeq : ℕ → ℝ}
    {x₀ : ℝ} (m : ℕ) :
    varPFOrbit f k νSeq x₀ (m * k) = varPFSkeleton f k (fun m ↦ νSeq (m * k)) x₀ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      varPFOrbit f k νSeq x₀ ((m + 1) * k) = varPFOrbit f k νSeq x₀ (m * k + k) := by
        rw [Nat.succ_mul]
      _ = (f^[k]) (νSeq (m * k) * varPFOrbit f k νSeq x₀ (m * k)) :=
        varPFOrbit_mul_add hk le_rfl m
      _ = (f^[k]) (νSeq (m * k) * varPFSkeleton f k (fun m ↦ νSeq (m * k)) x₀ m) := by
        rw [ih]
      _ = varPFSkeleton f k (fun m ↦ νSeq (m * k)) x₀ (m + 1) := rfl

/-- Cycle-phase evaluation of `detPFOrbit` for $1 \le j \le k$. -/
theorem detPFOrbit_mul_add {f : ℝ → ℝ} {k : ℕ} {ν x₀ : ℝ} {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) (m : ℕ) :
    detPFOrbit f k ν x₀ (m * k + j) = (f^[j]) (ν * detPFOrbit f k ν x₀ (m * k)) :=
  varPFOrbit_mul_add hj₁ hj₂ m

/-- Subsequence reduction of `detPFOrbit` along multiples of $k$. -/
theorem detPFOrbit_mul_eq_varPFSkeleton {f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) {ν x₀ : ℝ} (m : ℕ) :
    detPFOrbit f k ν x₀ (m * k) = varPFSkeleton f k (fun _ ↦ ν) x₀ m :=
  varPFOrbit_mul_eq_varPFSkeleton hk m

/-- Nonnegativity preservation along `varPFOrbit` under nonnegative control intensities. -/
theorem IsPFSlopeMap.varPFOrbit_nonneg {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (k : ℕ)
    {νSeq : ℕ → ℝ} (hν : ∀ n, 0 ≤ νSeq n) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (n : ℕ) :
    0 ≤ varPFOrbit f k νSeq x₀ n := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    rw [varPFOrbit_succ]
    split_ifs
    · exact hf.nonneg (mul_nonneg (hν n) ih)
    · exact hf.nonneg ih

/-- Nonnegativity preservation along `varPFSkeleton` under nonnegative control intensities. -/
theorem IsPFSlopeMap.varPFSkeleton_nonneg {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (k : ℕ)
    {νSeq : ℕ → ℝ} (hν : ∀ m, 0 ≤ νSeq m) {z₀ : ℝ} (hz₀ : 0 ≤ z₀) (m : ℕ) :
    0 ≤ varPFSkeleton f k νSeq z₀ m := by
  have hiter_nonneg : ∀ (j : ℕ) {u : ℝ}, 0 ≤ u → 0 ≤ (f^[j]) u := by
    intro j
    induction j with
    | zero => exact id
    | succ j ihj =>
      intro u hu
      rw [Function.iterate_succ_apply']
      exact hf.nonneg (ihj hu)
  induction m with
  | zero => exact hz₀
  | succ m ih =>
    rw [varPFSkeleton_succ]
    exact hiter_nonneg k (mul_nonneg (hν m) ih)

end OrbitDecomposition

end Papers.arxiv_2012_11071
