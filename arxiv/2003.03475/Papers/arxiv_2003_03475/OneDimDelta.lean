module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Beta Critical for the
   Schrodinger Operator with Delta Potential", arXiv:2003.03475 (v1),
   https://arxiv.org/abs/2003.03475. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_03475.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Half-Line Schrödinger Operator with Delta Potential

Formalizes Section 2 (`thm1` and `eq8`) of Rajan Puri, "Beta Critical for the Schrodinger Operator
with Delta Potential" (`arXiv:2003.03475v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_03475.IsHalfLineDeltaEq.weak_eq`: integration-by-parts weak formulation
  on `(0, ∞)`.
* `Papers.arxiv_2003_03475.IsHalfLineDeltaEq.eq_exp_on_Ici`,
  `Papers.arxiv_2003_03475.IsHalfLineDeltaEq.hasDerivWithinAt_right_at`,
  `Papers.arxiv_2003_03475.IsHalfLineDeltaEq.exists_eq_sinh_sub_cosh_on_Icc`,
  `Papers.arxiv_2003_03475.IsHalfLineDeltaEq.apply_at_ne_zero`: ODE classification on `[0, a]`
  and `[a, ∞)`.
* `Papers.arxiv_2003_03475.dirichletProfile1D`,
  `Papers.arxiv_2003_03475.isHalfLineDirichletEigen_iff_coupling`,
  `Papers.arxiv_2003_03475.dirichlet_exp_eq`,
  `Papers.arxiv_2003_03475.hasDirichletNegEigen_iff_gt`,
  `Papers.arxiv_2003_03475.isCriticalCoupling_dirichlet`,
  `Papers.arxiv_2003_03475.betaCritical_dirichlet`: Dirichlet problem (`β_cr = 1 / a > 0`,
  with strict boundary `1 / a < β`).
* `Papers.arxiv_2003_03475.neumannProfile1D`,
  `Papers.arxiv_2003_03475.isHalfLineNeumannEigen_iff_coupling`,
  `Papers.arxiv_2003_03475.neumann_exp_eq`,
  `Papers.arxiv_2003_03475.hasNeumannNegEigen_iff_pos`,
  `Papers.arxiv_2003_03475.isCriticalCoupling_neumann`,
  `Papers.arxiv_2003_03475.betaCritical_neumann`: Neumann problem (`β_cr = 0`).
* `Papers.arxiv_2003_03475.robinProfile1D`,
  `Papers.arxiv_2003_03475.robin_at_zero`,
  `Papers.arxiv_2003_03475.robin_coupling_of_gt_one`,
  `Papers.arxiv_2003_03475.robin_exp_eq`,
  `Papers.arxiv_2003_03475.hasRobinNegEigen_of_nonneg`,
  `Papers.arxiv_2003_03475.isCriticalCoupling_robin`,
  `Papers.arxiv_2003_03475.betaCritical_robin`: Robin problem (`β_cr = 0`, noting that
  `β / 2 ≤ k` holds for `1 ≤ k`; see `README.md#formalization-notes`).
* `Papers.arxiv_2003_03475.theorem_thm1`,
  `Papers.arxiv_2003_03475.dirichlet_tendsto_atTop`: Theorems `thm1` and `eq8`.

## Source correspondence

Corresponds to `beta_critical.tex` (`arXiv:2003.03475v1`),
Section 2, lines 123–254.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2003_03475

/-! ### Shared Calculus, L², and Hyperbolic Helpers -/

private lemma memLp_two_Ici_of_exp {a k C : ℝ} (ha : 0 < a) (hk : 0 < k) {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Ici 0))
    (hy_exp : ∀ x : ℝ, a ≤ x → y x = C * Real.exp (k * (a - x))) :
    MemLp y 2 (volume.restrict (Set.Ici 0)) := by
  have hmeas : AEStronglyMeasurable y (volume.restrict (Set.Ici 0)) :=
    hy_cont.aestronglyMeasurable measurableSet_Ici
  rw [memLp_two_iff_integrable_sq hmeas]
  have h_icc : IntegrableOn (fun x ↦ y x ^ 2) (Set.Icc 0 a) :=
    ((hy_cont.mono Set.Icc_subset_Ici_self).pow 2).integrableOn_Icc
  have h_exp : IntegrableOn (fun x ↦ (C * Real.exp (k * a)) ^ 2 * Real.exp (-(2 * k) * x))
      (Set.Ioi a) :=
    (exp_neg_integrableOn_Ioi a (by linarith)).const_mul _
  have h_ioi : IntegrableOn (fun x ↦ y x ^ 2) (Set.Ioi a) := by
    refine h_exp.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hy_exp x hx.le]
    have hmul : Real.exp (k * (a - x)) ^ 2 = Real.exp (2 * k * a) * Real.exp (-(2 * k) * x) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hexp_sq : Real.exp (k * a) ^ 2 = Real.exp (2 * k * a) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, mul_pow, hmul, hexp_sq]
    ring
  have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 a ∪ Set.Ioi a := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
    constructor
    · intro hx
      rcases le_or_gt x a with hxa | hax
      · exact Or.inl ⟨hx, hxa⟩
      · exact Or.inr hax
    · rintro (⟨hx, _⟩ | hax)
      · exact hx
      · exact ha.le.trans hax.le
  change Integrable (fun x ↦ y x ^ 2) (volume.restrict (Set.Ici 0))
  rw [hunion]
  exact h_icc.union h_ioi

private lemma eqOn_deriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g U) : Set.EqOn (deriv f) (deriv g) U :=
  fun _ hx ↦ (hfg.eventuallyEq_of_mem (hU.mem_nhds hx)).deriv_eq

private lemma eqOn_deriv_deriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g U) {x : ℝ} (hx : x ∈ U) :
    deriv (deriv f) x = deriv (deriv g) x :=
  eqOn_deriv_of_isOpen hU (eqOn_deriv_of_isOpen hU hfg) hx

private lemma hasDerivAt_of_contDiffOn_two {U : Set ℝ} (hU : IsOpen U) {y : ℝ → ℝ}
    (hy_cd : ContDiffOn ℝ 2 y U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (deriv (deriv y) x) x := by
  have hy_diff : DifferentiableOn ℝ y U := hy_cd.differentiableOn (by decide)
  have hy'_cd : ContDiffOn ℝ 1 (deriv y) U := hy_cd.deriv_of_isOpen hU (by norm_num)
  have hy'_diff : DifferentiableOn ℝ (deriv y) U := hy'_cd.differentiableOn (by decide)
  exact ⟨((hy_diff x hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt,
    ((hy'_diff x hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt⟩

private lemma isHalfLineDeltaEq_of_piecewise_exp {a β k dL : ℝ} (ha : 0 < a) (hk : 0 < k)
    {f₁ y : ℝ → ℝ} (hf₁_cont : Continuous f₁) (hf₁_cd : ContDiff ℝ 2 f₁)
    (hf₁_dd : ∀ x : ℝ, -deriv (deriv f₁) x = -(k ^ 2) * f₁ x)
    (hf₁_a : f₁ a = 1) (hf₁_da : HasDerivAt f₁ dL a)
    (hjump : -(-k - dL) - β = 0)
    (hy_eq : ∀ x : ℝ, y x = if x ≤ a then f₁ x else Real.exp (k * (a - x))) :
    IsHalfLineDeltaEq a β (-(k ^ 2)) y := by
  let f₂ : ℝ → ℝ := fun x ↦ Real.exp (k * (a - x))
  have hf₂_cont : Continuous f₂ :=
    (continuous_const.mul (continuous_const.sub continuous_id)).rexp
  have hy_fun : y = fun x ↦ if x ≤ a then f₁ x else f₂ x := funext hy_eq
  have hf₁₂_a : f₁ a = f₂ a := by simp [f₂, hf₁_a]
  have hy_cont : Continuous y := by
    rw [hy_fun]
    exact continuous_if_le continuous_id continuous_const hf₁_cont.continuousOn
      hf₂_cont.continuousOn fun _ h ↦ by rw [h, hf₁₂_a]
  have hy_lp : MemLp y 2 (volume.restrict (Set.Ici 0)) :=
    memLp_two_Ici_of_exp (C := 1) ha hk hy_cont.continuousOn fun x hx ↦ by
      rw [hy_eq x]
      by_cases hxa : x ≤ a
      · have hxa_eq : x = a := le_antisymm hxa hx
        subst hxa_eq
        simp [hf₁_a]
      · simp [hxa]
  have hya : y a = 1 := by rw [hy_eq a]; simp [hf₁_a]
  have hf₂_cd : ContDiff ℝ 2 f₂ :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hy_eq1 : Set.EqOn y f₁ (Set.Ioo 0 a) := fun x hx ↦ by
    rw [hy_eq x, ite_eq_left_iff.mpr fun h ↦ absurd hx.2.le h]
  have hy_eq2 : Set.EqOn y f₂ (Set.Ioi a) := fun x hx ↦ by
    rw [hy_eq x, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)]
  have hf₂_dd : ∀ x : ℝ, -deriv (deriv f₂) x = -(k ^ 2) * f₂ x := fun x ↦ by
    have hd_lin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ k * (a - s)) (-k) t := fun t ↦ by
      simpa using (((hasDerivAt_const t a).sub (hasDerivAt_id t)).const_mul k)
    have hd1 : ∀ t : ℝ, HasDerivAt f₂ (-k * Real.exp (k * (a - t))) t := fun t ↦ by
      dsimp [f₂]
      convert (hd_lin t).exp using 1
      ring
    have hfun : deriv f₂ = fun t ↦ -k * Real.exp (k * (a - t)) := funext fun t ↦ (hd1 t).deriv
    have hd2 : HasDerivAt (fun t ↦ -k * Real.exp (k * (a - t)))
        (-k * (-k * Real.exp (k * (a - x)))) x := by
      convert ((hd_lin x).exp).const_mul (-k) using 1
      ring
    rw [hfun, hd2.deriv]
    dsimp [f₂]
    ring
  have hdL : HasDerivWithinAt y dL (Set.Icc 0 a) a :=
    hf₁_da.hasDerivWithinAt.congr
      (fun x hx ↦ by rw [hy_eq x, ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h])
      (by rw [hya, hf₁_a])
  have hdR : HasDerivWithinAt y (-k) (Set.Ici a) a := by
    have hd_lin : HasDerivAt (fun s : ℝ ↦ k * (a - s)) (-k) a := by
      simpa using (((hasDerivAt_const a a).sub (hasDerivAt_id a)).const_mul k)
    have hd2 : HasDerivAt f₂ (-k) a := by
      dsimp [f₂]
      convert hd_lin.exp using 1
      simp
    refine hd2.hasDerivWithinAt.congr (fun x hx ↦ ?_) (by dsimp [f₂]; simp [hya])
    rw [hy_eq x]
    by_cases hxa : x ≤ a
    · have hxa_eq : x = a := le_antisymm hxa hx
      subst hxa_eq
      simp [f₂, hf₁_a]
    · simp [f₂, hxa]
  rw [isHalfLineDeltaEq_iff]
  refine ⟨hy_cont.continuousOn, hy_lp, ⟨a, ha.le, by rw [hya]; exact one_ne_zero⟩,
    hf₁_cd.contDiffOn.congr hy_eq1, hf₂_cd.contDiffOn.congr hy_eq2, ?_, ?_,
    dL, -k, hdL, hdR, by rw [hya, mul_one]; exact hjump⟩
  · intro x hx
    rw [eqOn_deriv_deriv_of_isOpen isOpen_Ioo hy_eq1 hx, hf₁_dd x, hy_eq1 hx]
  · intro x hx
    rw [eqOn_deriv_deriv_of_isOpen isOpen_Ioi hy_eq2 hx, hf₂_dd x, hy_eq2 hx]

private lemma one_sub_exp_neg_two_ne_zero {u : ℝ} (hu : u ≠ 0) :
    1 - Real.exp (-2 * u) ≠ 0 := by
  intro h
  have h1 : Real.exp (-2 * u) = Real.exp 0 := by rw [Real.exp_zero]; linarith
  exact hu (by linarith [Real.exp_injective h1])

private lemma coth_eq_one_add_exp_div {u : ℝ} (hu : u ≠ 0) :
    Real.coth u = (1 + Real.exp (-2 * u)) / (1 - Real.exp (-2 * u)) := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
  have he1 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-2 * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden : Real.exp u - Real.exp (-u) ≠ 0 := by
    intro h
    have hmul : (Real.exp u - Real.exp (-u)) * Real.exp (-u) = 0 := by rw [h, zero_mul]
    rw [sub_mul, he1, he2] at hmul
    exact one_sub_exp_neg_two_ne_zero hu hmul
  rw [div_eq_div_iff (div_ne_zero hden two_ne_zero) (one_sub_exp_neg_two_ne_zero hu)]
  have hcore : (Real.exp u + Real.exp (-u)) * (1 - Real.exp (-2 * u)) =
      (1 + Real.exp (-2 * u)) * (Real.exp u - Real.exp (-u)) := by
    calc
      (Real.exp u + Real.exp (-u)) * (1 - Real.exp (-2 * u))
          = (Real.exp u + Real.exp (-u)) *
              (Real.exp u * Real.exp (-u) - Real.exp (-u) * Real.exp (-u)) := by rw [he1, he2]
      _ = (Real.exp u * Real.exp (-u) + Real.exp (-u) * Real.exp (-u)) *
            (Real.exp u - Real.exp (-u)) := by ring
      _ = (1 + Real.exp (-2 * u)) * (Real.exp u - Real.exp (-u)) := by rw [he1, he2]
  linarith

private lemma tanh_eq_one_sub_exp_div (u : ℝ) :
    Real.tanh u = (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he1 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-2 * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden1 : Real.exp u + Real.exp (-u) ≠ 0 :=
    (add_pos (Real.exp_pos u) (Real.exp_pos (-u))).ne'
  have hden2 : 1 + Real.exp (-2 * u) ≠ 0 :=
    (add_pos zero_lt_one (Real.exp_pos (-2 * u))).ne'
  rw [div_eq_div_iff (div_ne_zero hden1 two_ne_zero) hden2]
  have hcore : (Real.exp u - Real.exp (-u)) * (1 + Real.exp (-2 * u)) =
      (1 - Real.exp (-2 * u)) * (Real.exp u + Real.exp (-u)) := by
    calc
      (Real.exp u - Real.exp (-u)) * (1 + Real.exp (-2 * u))
          = (Real.exp u - Real.exp (-u)) *
              (Real.exp u * Real.exp (-u) + Real.exp (-u) * Real.exp (-u)) := by rw [he1, he2]
      _ = (Real.exp u * Real.exp (-u) - Real.exp (-u) * Real.exp (-u)) *
            (Real.exp u + Real.exp (-u)) := by ring
      _ = (1 - Real.exp (-2 * u)) * (Real.exp u + Real.exp (-u)) := by rw [he1, he2]
  linarith

private lemma tanh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)

private lemma coth_antitone_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.coth y ≤ Real.coth x := by
  have hy : 0 < y := hx.trans_le hxy
  rw [Real.coth_def, Real.coth_def, div_le_div_iff₀ (Real.sinh_pos_iff.mpr hy)
    (Real.sinh_pos_iff.mpr hx)]
  have hsub : Real.sinh (y - x) = Real.sinh y * Real.cosh x - Real.cosh y * Real.sinh x :=
    Real.sinh_sub y x
  have hnn : 0 ≤ Real.sinh (y - x) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hxy)
  linarith

/-! ### General 1D ODE Classification and Weak Formulation -/

private lemma hasDerivWithinAt_of_Ioo_continuous {a b : ℝ} (hab : a < b) {y F : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Icc a b)) (hF_cont : ContinuousOn F (Set.Icc a b))
    (hy_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt y (F x) x) :
    ∀ x ∈ Set.Icc a b, HasDerivWithinAt y (F x) (Set.Icc a b) x := by
  let x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b :=
    fun _ ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc a b, clamp t = t := fun t ht ↦ by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let F_ext : ℝ → ℝ := fun t ↦ F (clamp t)
  have hF_ext_cont : Continuous F_ext := hF_cont.comp_continuous hclamp_cont hclamp_mem
  have hF_ext_eq : ∀ t ∈ Set.Icc a b, F_ext t = F t := fun t ht ↦ by simp [F_ext, hclamp_eq t ht]
  let G : ℝ → ℝ := fun x ↦ y x₀ + ∫ t in x₀..x, F_ext t
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (F_ext x) x := fun x ↦ by
    simpa [G] using (intervalIntegral.integral_hasDerivAt_right
      (hF_ext_cont.intervalIntegrable x₀ x)
      hF_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hF_ext_cont.continuousAt).const_add (y x₀)
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG_deriv x).continuousAt
  have hG_eq : Set.EqOn y G (Set.Ioo a b) := fun x hx ↦ by
    have hsub : [[x₀, x]] ⊆ Set.Ioo a b := fun t ht ↦ by
      simp only [Set.mem_uIcc, Set.mem_Ioo] at ht ⊢
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hx₀.1.trans_le h1, h2.trans_lt hx.2⟩
      · exact ⟨hx.1.trans_le h1, h2.trans_lt hx₀.2⟩
    have hftc : ∫ t in x₀..x, F_ext t = y x - y x₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ (hy_deriv t (hsub ht)).congr_deriv
          (hF_ext_eq t (Set.Ioo_subset_Icc_self (hsub ht))).symm)
        (hF_ext_cont.intervalIntegrable x₀ x)
    dsimp only [G]; linarith
  have hyG : Set.EqOn y G (Set.Icc a b) :=
    hG_eq.of_subset_closure hy_cont hG_cont.continuousOn Set.Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  exact fun x hx ↦ ((hG_deriv x).hasDerivWithinAt.congr_deriv (hF_ext_eq x hx)).congr
    (fun _ ht ↦ hyG ht) (hyG hx)

private lemma hasDerivAt_extension_on_Icc {a b lam : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Icc a b)) (hy_cd : ContDiffOn ℝ 2 y (Set.Ioo a b))
    (hy_ode : ∀ x ∈ Set.Ioo a b, -deriv (deriv y) x = lam * y x) :
    ∃ F : ℝ → ℝ,
      (∀ x ∈ Set.Icc a b, HasDerivAt F (-lam * y x) x) ∧
      Continuous F ∧
      (∀ x ∈ Set.Ioo a b, F x = deriv y x) ∧
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt y (F x) (Set.Icc a b) x) := by
  let x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b :=
    fun _ ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc a b, clamp t = t := fun t ht ↦ by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let f : ℝ → ℝ := fun t ↦ -lam * y (clamp t)
  have hf_cont : Continuous f :=
    continuous_const.mul (hy_cont.comp_continuous hclamp_cont hclamp_mem)
  let F : ℝ → ℝ := fun x ↦ deriv y x₀ + ∫ t in x₀..x, f t
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (f x) x := fun x ↦ by
    simpa [F] using (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable x₀ x)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hf_cont.continuousAt).const_add (deriv y x₀)
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF_deriv x).continuousAt
  have hF_eq : ∀ x ∈ Set.Ioo a b, F x = deriv y x := fun x hx ↦ by
    have hsub : [[x₀, x]] ⊆ Set.Ioo a b := fun t ht ↦ by
      simp only [Set.mem_uIcc, Set.mem_Ioo] at ht ⊢
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hx₀.1.trans_le h1, h2.trans_lt hx.2⟩
      · exact ⟨hx.1.trans_le h1, h2.trans_lt hx₀.2⟩
    have hftc : ∫ t in x₀..x, f t = deriv y x - deriv y x₀ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
        (hf_cont.intervalIntegrable x₀ x)
      have ht_oo := hsub ht
      refine (hasDerivAt_of_contDiffOn_two isOpen_Ioo hy_cd ht_oo).2.congr_deriv ?_
      dsimp [f]; rw [hclamp_eq t (Set.Ioo_subset_Icc_self ht_oo)]; linarith [hy_ode t ht_oo]
    dsimp only [F]; linarith
  have hy_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt y (F x) x := fun x hx ↦
    (hasDerivAt_of_contDiffOn_two isOpen_Ioo hy_cd hx).1.congr_deriv (hF_eq x hx).symm
  exact ⟨F, fun x hx ↦ (hF_deriv x).congr_deriv (by dsimp [f]; rw [hclamp_eq x hx]), hF_cont,
    hF_eq, hasDerivWithinAt_of_Ioo_continuous hab hy_cont hF_cont.continuousOn hy_deriv⟩

/-- Integration-by-parts weak formulation of the 1D half-line delta-potential Schrödinger
equation `-y'' - β δ(x - a) y = λ y` for `C¹` compactly supported test functions `φ` with
`φ 0 = 0` (in particular, test functions vanishing near `0`). -/
theorem IsHalfLineDeltaEq.weak_eq {a β lam : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (hy : IsHalfLineDeltaEq a β lam y)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ)
    (hφ_zero : φ 0 = 0) :
    ∫ x in Set.Ioi 0, (deriv y x * deriv φ x - lam * y x * φ x) = β * y a * φ a := by
  rw [isHalfLineDeltaEq_iff] at hy
  rcases hy with ⟨hy_cont, _, _, hy_cd1, hy_cd2, hy_ode1, hy_ode2, dL, dR, hy_dL, hy_dR, hy_jump⟩
  have hjump : dL - dR = β * y a := by linarith
  have hφ_diff : Differentiable ℝ φ := (contDiff_one_iff_deriv.mp hφ_cd).1
  have hφ'_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ_cd).2
  have hφ_cont : Continuous φ := hφ_diff.continuous
  obtain ⟨M, hM⟩ := hφ_cs.isCompact.bddAbove
  let R : ℝ := max (a + 1) (M + 1)
  have haR : a < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hMR : M < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hφ_out : ∀ x : ℝ, R ≤ x → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (not_le_of_gt (lt_of_lt_of_le hMR hx)) (hM hmem)
  have hφ'_out : ∀ x ∈ Set.Ioi R, deriv φ x = 0 := fun x hx ↦ by
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact hφ_out t ht.le
    exact ((hasDerivAt_const x 0).congr_of_eventuallyEq hev).deriv
  obtain ⟨F, hF_deriv, hF_cont, hF_eq, hy_wd1⟩ := hasDerivAt_extension_on_Icc ha
    (hy_cont.mono Set.Icc_subset_Ici_self) hy_cd1 hy_ode1
  obtain ⟨G, hG_deriv, hG_cont, hG_eq, hy_wd2⟩ := hasDerivAt_extension_on_Icc haR
    (hy_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha.le)))
    (hy_cd2.mono Set.Ioo_subset_Ioi_self) (fun x hx ↦ hy_ode2 x hx.1)
  have hFa : F a = dL :=
    UniqueDiffWithinAt.eq_deriv (Set.Icc 0 a)
      (uniqueDiffOn_Icc ha a (Set.right_mem_Icc.mpr ha.le))
      (hy_wd1 a (Set.right_mem_Icc.mpr ha.le)) hy_dL
  have hGa : G a = dR :=
    UniqueDiffWithinAt.eq_deriv (Set.Icc a R)
      (uniqueDiffOn_Icc haR a (Set.left_mem_Icc.mpr haR.le))
      (hy_wd2 a (Set.left_mem_Icc.mpr haR.le)) (hy_dR.mono Set.Icc_subset_Ici_self)
  have h_ibp1 : ∫ x in (0 : ℝ)..a, F x * deriv φ x =
      dL * φ a - ∫ x in (0 : ℝ)..a, (-lam * y x) * φ x := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := F) (v := φ) (u' := fun x ↦ -lam * y x) (v' := deriv φ)
      (fun x hx ↦ hF_deriv x (by rwa [Set.uIcc_of_le ha.le] at hx))
      (fun x _ ↦ (hφ_diff x).hasDerivAt)
      ((continuousOn_const.mul (hy_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc
        ha.le)
      (hφ'_cont.intervalIntegrable 0 a)
    rw [hFa, hφ_zero, mul_zero, sub_zero] at h1
    exact h1
  have h_int1 : ∫ x in Set.Ioo 0 a, (deriv y x * deriv φ x - lam * y x * φ x) = dL * φ a := by
    have hint_f : IntervalIntegrable (fun x ↦ F x * deriv φ x) volume 0 a :=
      (hF_cont.mul hφ'_cont).intervalIntegrable 0 a
    have hint_y : IntervalIntegrable (fun x ↦ lam * y x * φ x) volume 0 a :=
      ((continuousOn_const.mul (hy_cont.mono Set.Icc_subset_Ici_self)).mul
        hφ_cont.continuousOn).intervalIntegrable_of_Icc ha.le
    have h_ae : Set.EqOn (fun x ↦ deriv y x * deriv φ x - lam * y x * φ x)
        (fun x ↦ F x * deriv φ x - lam * y x * φ x) (Set.Ioo 0 a) := fun x hx ↦ by
      dsimp only
      rw [hF_eq x hx]
    rw [setIntegral_congr_fun measurableSet_Ioo h_ae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_sub hint_f hint_y,
      h_ibp1]
    have hneg : ∫ x in (0 : ℝ)..a, (-lam * y x) * φ x = -∫ x in (0 : ℝ)..a, lam * y x * φ x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    rw [hneg]
    ring
  have h_ibp2 : ∫ x in a..R, G x * deriv φ x =
      -dR * φ a - ∫ x in a..R, (-lam * y x) * φ x := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := G) (v := φ) (u' := fun x ↦ -lam * y x) (v' := deriv φ)
      (fun x hx ↦ hG_deriv x (by rwa [Set.uIcc_of_le haR.le] at hx))
      (fun x _ ↦ (hφ_diff x).hasDerivAt)
      ((continuousOn_const.mul (hy_cont.mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha.le)))).intervalIntegrable_of_Icc
        haR.le)
      (hφ'_cont.intervalIntegrable a R)
    rw [hGa, hφ_out R le_rfl, mul_zero, zero_sub] at h1
    linarith
  have h_int2_ioc :
      ∫ x in Set.Ioc a R, (deriv y x * deriv φ x - lam * y x * φ x) = -dR * φ a := by
    have hint_g : IntervalIntegrable (fun x ↦ G x * deriv φ x) volume a R :=
      (hG_cont.mul hφ'_cont).intervalIntegrable a R
    have hint_y : IntervalIntegrable (fun x ↦ lam * y x * φ x) volume a R :=
      ((continuousOn_const.mul (hy_cont.mono (Set.Icc_subset_Ici_self.trans
        (Set.Ici_subset_Ici.mpr ha.le)))).mul hφ_cont.continuousOn).intervalIntegrable_of_Icc
        haR.le
    have h_ae : Set.EqOn (fun x ↦ deriv y x * deriv φ x - lam * y x * φ x)
        (fun x ↦ G x * deriv φ x - lam * y x * φ x) (Set.Ioo a R) := fun x hx ↦ by
      dsimp only
      rw [hG_eq x hx]
    rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo h_ae,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le haR.le,
      intervalIntegral.integral_sub hint_g hint_y, h_ibp2]
    have hneg : ∫ x in a..R, (-lam * y x) * φ x = -∫ x in a..R, lam * y x * φ x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    rw [hneg]
    ring
  have hint_oo :
      IntegrableOn (fun x ↦ deriv y x * deriv φ x - lam * y x * φ x) (Set.Ioo 0 a) := by
    have h_cont : ContinuousOn (fun x ↦ F x * deriv φ x - lam * y x * φ x) (Set.Icc 0 a) :=
      (hF_cont.continuousOn.mul hφ'_cont.continuousOn).sub
        ((continuousOn_const.mul (hy_cont.mono Set.Icc_subset_Ici_self)).mul hφ_cont.continuousOn)
    exact (h_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ by dsimp only; rw [hF_eq x hx]) measurableSet_Ioo
  have hint_ioc : IntegrableOn (fun x ↦ deriv y x * deriv φ x - lam * y x * φ x)
      (Set.Ioc a R) := by
    have h_cont : ContinuousOn (fun x ↦ G x * deriv φ x - lam * y x * φ x) (Set.Icc a R) :=
      (hG_cont.continuousOn.mul hφ'_cont.continuousOn).sub
        ((continuousOn_const.mul (hy_cont.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr ha.le)))).mul hφ_cont.continuousOn)
    have h_oo : IntegrableOn (fun x ↦ deriv y x * deriv φ x - lam * y x * φ x) (Set.Ioo a R) :=
      (h_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
        (fun x hx ↦ by dsimp only; rw [hG_eq x hx]) measurableSet_Ioo
    exact h_oo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have h_zero_oir : ∀ x ∈ Set.Ioi R, deriv y x * deriv φ x - lam * y x * φ x = 0 := fun x hx ↦ by
    rw [hφ_out x hx.le, hφ'_out x hx, mul_zero, mul_zero, sub_zero]
  have hint_oir : IntegrableOn (fun x ↦ deriv y x * deriv φ x - lam * y x * φ x) (Set.Ioi R) :=
    integrableOn_zero.congr_fun (fun x hx ↦ (h_zero_oir x hx).symm) measurableSet_Ioi
  have h_ioi_a : Set.Ioi a = Set.Ioc a R ∪ Set.Ioi R := (Set.Ioc_union_Ioi_eq_Ioi haR.le).symm
  have hint_ioi_a : IntegrableOn (fun x ↦ deriv y x * deriv φ x - lam * y x * φ x)
      (Set.Ioi a) := by
    rw [h_ioi_a]
    exact hint_ioc.union hint_oir
  have h_int2 : ∫ x in Set.Ioi a, (deriv y x * deriv φ x - lam * y x * φ x) = -dR * φ a := by
    rw [h_ioi_a, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc hint_oir,
      setIntegral_eq_zero_of_forall_eq_zero h_zero_oir, add_zero, h_int2_ioc]
  have h_ioi_0 : Set.Ioi (0 : ℝ) = Set.Ioo 0 a ∪ Set.Ici a := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro hx
      rcases lt_or_ge x a with hxa | hax
      · exact Or.inl ⟨hx, hxa⟩
      · exact Or.inr hax
    · rintro (⟨hx, _⟩ | hax)
      · exact hx
      · exact ha.trans_le hax
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) a) (Set.Ici a) :=
    Set.disjoint_left.mpr fun _ hx h2 ↦ not_le_of_gt hx.2 h2
  have hint_ici_a : IntegrableOn (fun x ↦ deriv y x * deriv φ x - lam * y x * φ x) (Set.Ici a) :=
    hint_ioi_a.congr_set_ae Ioi_ae_eq_Ici.symm
  have h_ici_eq : ∫ x in Set.Ici a, (deriv y x * deriv φ x - lam * y x * φ x) = -dR * φ a := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, h_int2]
  rw [h_ioi_0, setIntegral_union hdisj measurableSet_Ici hint_oo hint_ici_a, h_int1, h_ici_eq]
  calc
    dL * φ a + -dR * φ a = (dL - dR) * φ a := by ring
    _ = β * y a * φ a := by rw [hjump]

/-- Any `L²([0, ∞))` solution of `-y'' = -k² y` on `(a, ∞)` (`k > 0`) decays exponentially as
`y(x) = y(a) exp(k (a - x))` for `x ≥ a`. -/
theorem IsHalfLineDeltaEq.eq_exp_on_Ici {a β k : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (hk : 0 < k) (hy : IsHalfLineDeltaEq a β (-(k ^ 2)) y) :
    ∀ x : ℝ, a ≤ x → y x = y a * Real.exp (k * (a - x)) := by
  rw [isHalfLineDeltaEq_iff] at hy
  rcases hy with ⟨hy_cont, hy_lp, _, _, hy_cd2, _, hy_ode2, _⟩
  have hode : ∀ x ∈ Set.Ioi a, deriv (deriv y) x = k ^ 2 * y x := fun x hx ↦ by
    linarith [hy_ode2 x hx]
  let u : ℝ → ℝ := fun x ↦ Real.exp (-k * x) * (deriv y x + k * y x)
  let v : ℝ → ℝ := fun x ↦ Real.exp (k * x) * (deriv y x - k * y x)
  have hu_deriv : ∀ x ∈ Set.Ioi a, HasDerivAt u 0 x := fun x hx ↦ by
    obtain ⟨hy1, hy2⟩ := hasDerivAt_of_contDiffOn_two isOpen_Ioi hy_cd2 hx
    have hexp : HasDerivAt (fun t ↦ Real.exp (-k * t)) (-k * Real.exp (-k * x)) x := by
      convert ((hasDerivAt_id' x).const_mul (-k)).exp using 1
      ring
    have hsum : HasDerivAt (fun t ↦ deriv y t + k * y t) (k ^ 2 * y x + k * deriv y x) x :=
      (hy2.congr_deriv (hode x hx)).add (hy1.const_mul k)
    convert hexp.mul hsum using 1
    ring
  have hv_deriv : ∀ x ∈ Set.Ioi a, HasDerivAt v 0 x := fun x hx ↦ by
    obtain ⟨hy1, hy2⟩ := hasDerivAt_of_contDiffOn_two isOpen_Ioi hy_cd2 hx
    have hexp : HasDerivAt (fun t ↦ Real.exp (k * t)) (k * Real.exp (k * x)) x := by
      convert ((hasDerivAt_id' x).const_mul k).exp using 1
      ring
    have hdiff : HasDerivAt (fun t ↦ deriv y t - k * y t) (k ^ 2 * y x - k * deriv y x) x :=
      (hy2.congr_deriv (hode x hx)).sub (hy1.const_mul k)
    convert hexp.mul hdiff using 1
    ring
  obtain ⟨C₁, hC₁⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi a).isPreconnected
    (fun x hx ↦ (HasDerivAt.differentiableAt (hu_deriv x hx)).differentiableWithinAt)
    fun x hx ↦ (hu_deriv x hx).deriv
  obtain ⟨C₂, hC₂⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi a).isPreconnected
    (fun x hx ↦ (HasDerivAt.differentiableAt (hv_deriv x hx)).differentiableWithinAt)
    fun x hx ↦ (hv_deriv x hx).deriv
  let A : ℝ := C₁ / (2 * k)
  let B : ℝ := -C₂ / (2 * k)
  have hlin : ∀ x ∈ Set.Ioi a, y x = A * Real.exp (k * x) + B * Real.exp (-k * x) := by
    intro x hx
    have hu_eq : deriv y x + k * y x = C₁ * Real.exp (k * x) := by
      have h1 := hC₁ x hx
      dsimp only [u] at h1
      calc
        deriv y x + k * y x
            = Real.exp (k * x) * (Real.exp (-k * x) * (deriv y x + k * y x)) := by
              rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
        _ = C₁ * Real.exp (k * x) := by rw [h1]; ring
    have hv_eq : deriv y x - k * y x = C₂ * Real.exp (-(k * x)) := by
      have h2 := hC₂ x hx
      dsimp only [v] at h2
      calc
        deriv y x - k * y x
            = Real.exp (-(k * x)) * (Real.exp (k * x) * (deriv y x - k * y x)) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = C₂ * Real.exp (-(k * x)) := by rw [h2]; ring
    have h2k : (2 * k) ≠ 0 := by linarith
    dsimp only [A, B]
    rw [neg_mul]
    field_simp [h2k]
    linarith
  have hA0 : A = 0 := by
    by_contra hAne
    have hApos : 0 < |A| := abs_pos.mpr hAne
    have hexp_lim : Tendsto (fun x : ℝ ↦ |B| * Real.exp (-2 * k * x)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * k * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using h0.const_mul |B|
    obtain ⟨M₁, hM₁⟩ :=
      (hexp_lim.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < |A| / 2))).exists_forall_of_atTop
    let M : ℝ := max (a + 1) (max 0 M₁)
    have hMa : a < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hM0 : 0 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hMM₁ : M₁ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have h_sq_int : IntegrableOn (fun x ↦ y x ^ 2) (Set.Ici M) :=
      IntegrableOn.mono_set hy_lp.integrable_sq (Set.Ici_subset_Ici.mpr hM0)
    have h_lower : ∀ x ∈ Set.Ici M, (A / 2) ^ 2 ≤ y x ^ 2 := by
      intro x hx
      have hxa : x ∈ Set.Ioi a := hMa.trans_le hx
      have hxM₁ : M₁ ≤ x := hMM₁.trans hx
      have hx0 : 0 ≤ x := hM0.trans hx
      have he1 : 1 ≤ Real.exp (k * x) := Real.one_le_exp (mul_nonneg hk.le hx0)
      have he_mul : Real.exp (k * x) * Real.exp (-2 * k * x) = Real.exp (-k * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hy_eq : y x = Real.exp (k * x) * (A + B * Real.exp (-2 * k * x)) := by
        rw [hlin x hxa]
        calc
          A * Real.exp (k * x) + B * Real.exp (-k * x)
              = Real.exp (k * x) * A + B * (Real.exp (k * x) * Real.exp (-2 * k * x)) := by
                rw [he_mul]; ring
          _ = Real.exp (k * x) * (A + B * Real.exp (-2 * k * x)) := by ring
      have htri : |A| / 2 ≤ |A + B * Real.exp (-2 * k * x)| := by
        have h1 : |A| - |B * Real.exp (-2 * k * x)| ≤ |A + B * Real.exp (-2 * k * x)| := by
          have := abs_sub_abs_le_abs_sub A (-(B * Real.exp (-2 * k * x)))
          simpa using this
        have h2 : |B * Real.exp (-2 * k * x)| ≤ |A| / 2 := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact hM₁ x hxM₁
        linarith
      have habs_y : |A / 2| ≤ |y x| := by
        rw [hy_eq, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_two]
        calc
          |A| / 2 = 1 * (|A| / 2) := (one_mul _).symm
          _ ≤ Real.exp (k * x) * |A + B * Real.exp (-2 * k * x)| :=
            mul_le_mul he1 htri (by positivity) (Real.exp_pos _).le
      nlinarith [sq_abs (A / 2), sq_abs (y x), abs_nonneg (A / 2)]
    have h_const_int : IntegrableOn (fun _ : ℝ ↦ (A / 2) ^ 2) (Set.Ici M) := by
      refine h_sq_int.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (A / 2))]
      exact h_lower x hx
    have hc_ne : (A / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hAne two_ne_zero)
    have h_vol : volume (Set.Ici M) < ⊤ :=
      ((integrableOn_const_iff (C := (A / 2) ^ 2) (hC := eNorm_ne_top)).mp
        h_const_int).resolve_left (mt eNorm_eq_zero.mp hc_ne)
    simp [Real.volume_Ici] at h_vol
  have hB_eq : Set.EqOn y (fun x ↦ B * Real.exp (-k * x)) (Set.Ioi a) := fun x hx ↦ by
    rw [hlin x hx, hA0, zero_mul, zero_add]
  have h_ici : Set.EqOn y (fun x ↦ B * Real.exp (-k * x)) (Set.Ici a) :=
    hB_eq.of_subset_closure (hy_cont.mono (Set.Ici_subset_Ici.mpr ha.le))
      (continuous_const.mul (continuous_const.mul continuous_id).rexp).continuousOn
      Set.Ioi_subset_Ici_self (by rw [closure_Ioi])
  have hya : y a = B * Real.exp (-k * a) := h_ici Set.self_mem_Ici
  intro x hx
  rw [h_ici hx, hya]
  have he : Real.exp (-k * a) * Real.exp (k * (a - x)) = Real.exp (-k * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    B * Real.exp (-k * x) = B * (Real.exp (-k * a) * Real.exp (k * (a - x))) := by rw [he]
    _ = B * Real.exp (-k * a) * Real.exp (k * (a - x)) := by ring

/-- Right-hand derivative of an `L²([0, ∞))` solution of `-y'' = -k² y` at `x = a`. -/
theorem IsHalfLineDeltaEq.hasDerivWithinAt_right_at {a β k : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (hk : 0 < k) (hy : IsHalfLineDeltaEq a β (-(k ^ 2)) y) :
    HasDerivWithinAt y (-k * y a) (Set.Ici a) a := by
  have hexp := hy.eq_exp_on_Ici ha hk
  have hd_lin : HasDerivAt (fun s : ℝ ↦ k * (a - s)) (-k) a := by
    simpa using (((hasDerivAt_const a a).sub (hasDerivAt_id a)).const_mul k)
  have hd : HasDerivAt (fun x ↦ y a * Real.exp (k * (a - x))) (-k * y a) a := by
    convert (hd_lin.exp).const_mul (y a) using 1
    simp [mul_comm]
  exact hd.hasDerivWithinAt.congr (fun x hx ↦ hexp x hx) (hexp a le_rfl)

/-- General hyperbolic ODE representation on `[0, a]` for solutions of `-y'' = -k² y`
(`k > 0`), together with right derivative at `0` and left derivative at `a`. -/
theorem IsHalfLineDeltaEq.exists_eq_sinh_sub_cosh_on_Icc {a β k : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (hk : 0 < k) (hy : IsHalfLineDeltaEq a β (-(k ^ 2)) y) :
    ∃ c₁ c₂ : ℝ,
      (∀ x ∈ Set.Icc 0 a, k * y x = c₁ * Real.sinh (k * x) - c₂ * Real.cosh (k * x)) ∧
      HasDerivWithinAt y c₁ (Set.Ici 0) 0 ∧
      HasDerivWithinAt y (c₁ * Real.cosh (k * a) - c₂ * Real.sinh (k * a)) (Set.Icc 0 a) a := by
  rw [isHalfLineDeltaEq_iff] at hy
  rcases hy with ⟨hy_cont, _, _, hy_cd1, _, hy_ode1, _, _⟩
  have hode : ∀ x ∈ Set.Ioo 0 a, deriv (deriv y) x = k ^ 2 * y x := fun x hx ↦ by
    linarith [hy_ode1 x hx]
  let f₁ : ℝ → ℝ := fun x ↦ deriv y x * Real.cosh (k * x) - k * y x * Real.sinh (k * x)
  let f₂ : ℝ → ℝ := fun x ↦ deriv y x * Real.sinh (k * x) - k * y x * Real.cosh (k * x)
  have hf₁_deriv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt f₁ 0 x := fun x hx ↦ by
    obtain ⟨hy1, hy2⟩ := hasDerivAt_of_contDiffOn_two isOpen_Ioo hy_cd1 hx
    have hch : HasDerivAt (fun t ↦ Real.cosh (k * t)) (k * Real.sinh (k * x)) x := by
      convert ((hasDerivAt_id' x).const_mul k).cosh using 1
      ring
    have hsh : HasDerivAt (fun t ↦ Real.sinh (k * t)) (k * Real.cosh (k * x)) x := by
      convert ((hasDerivAt_id' x).const_mul k).sinh using 1
      ring
    have h1 := (hy2.congr_deriv (hode x hx)).mul hch
    have h2 := (hy1.const_mul k).mul hsh
    convert h1.sub h2 using 1
    ring
  have hf₂_deriv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt f₂ 0 x := fun x hx ↦ by
    obtain ⟨hy1, hy2⟩ := hasDerivAt_of_contDiffOn_two isOpen_Ioo hy_cd1 hx
    have hch : HasDerivAt (fun t ↦ Real.cosh (k * t)) (k * Real.sinh (k * x)) x := by
      convert ((hasDerivAt_id' x).const_mul k).cosh using 1
      ring
    have hsh : HasDerivAt (fun t ↦ Real.sinh (k * t)) (k * Real.cosh (k * x)) x := by
      convert ((hasDerivAt_id' x).const_mul k).sinh using 1
      ring
    have h1 := (hy2.congr_deriv (hode x hx)).mul hsh
    have h2 := (hy1.const_mul k).mul hch
    convert h1.sub h2 using 1
    ring
  obtain ⟨c₁, hc₁⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 a).isPreconnected
    (fun x hx ↦ (HasDerivAt.differentiableAt (hf₁_deriv x hx)).differentiableWithinAt)
    fun x hx ↦ (hf₁_deriv x hx).deriv
  obtain ⟨c₂, hc₂⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 a).isPreconnected
    (fun x hx ↦ (HasDerivAt.differentiableAt (hf₂_deriv x hx)).differentiableWithinAt)
    fun x hx ↦ (hf₂_deriv x hx).deriv
  have hoo : Set.EqOn (fun x ↦ k * y x)
      (fun x ↦ c₁ * Real.sinh (k * x) - c₂ * Real.cosh (k * x)) (Set.Ioo 0 a) := by
    intro x hx
    have h1 := hc₁ x hx
    have h2 := hc₂ x hx
    dsimp only [f₁, f₂] at h1 h2
    have hpyth := Real.cosh_sq_sub_sinh_sq (k * x)
    calc
      k * y x = k * y x * (Real.cosh (k * x) ^ 2 - Real.sinh (k * x) ^ 2) := by
        rw [hpyth, mul_one]
      _ = (deriv y x * Real.cosh (k * x) - k * y x * Real.sinh (k * x)) * Real.sinh (k * x) -
            (deriv y x * Real.sinh (k * x) - k * y x * Real.cosh (k * x)) *
              Real.cosh (k * x) := by ring
      _ = c₁ * Real.sinh (k * x) - c₂ * Real.cosh (k * x) := by rw [h1, h2]
  have hicc : Set.EqOn (fun x ↦ k * y x)
      (fun x ↦ c₁ * Real.sinh (k * x) - c₂ * Real.cosh (k * x)) (Set.Icc 0 a) :=
    hoo.of_subset_closure (continuousOn_const.mul (hy_cont.mono Set.Icc_subset_Ici_self))
      ((continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul
          (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).continuousOn
      Set.Ioo_subset_Icc_self (by rw [closure_Ioo ha.ne])
  let g : ℝ → ℝ := fun x ↦ (c₁ / k) * Real.sinh (k * x) - (c₂ / k) * Real.cosh (k * x)
  have hg_eq : ∀ x ∈ Set.Icc 0 a, y x = g x := fun x hx ↦ by
    have hk_ne : k ≠ 0 := hk.ne'
    have hx' := hicc hx
    dsimp only [g]
    field_simp [hk_ne]
    linarith
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (c₁ * Real.cosh (k * x) - c₂ * Real.sinh (k * x)) x := by
    intro x
    have hsh : HasDerivAt (fun t ↦ (c₁ / k) * Real.sinh (k * t))
        ((c₁ / k) * (k * Real.cosh (k * x))) x := by
      convert (((hasDerivAt_id' x).const_mul k).sinh).const_mul (c₁ / k) using 1
      ring
    have hch : HasDerivAt (fun t ↦ (c₂ / k) * Real.cosh (k * t))
        ((c₂ / k) * (k * Real.sinh (k * x))) x := by
      convert (((hasDerivAt_id' x).const_mul k).cosh).const_mul (c₂ / k) using 1
      ring
    have hsub := hsh.sub hch
    convert hsub using 1
    field_simp [hk.ne']
  have hd0 : HasDerivWithinAt y c₁ (Set.Ici 0) 0 := by
    have hg0 : HasDerivAt g c₁ 0 := by simpa using hg_deriv 0
    have hev : y =ᶠ[𝓝[Set.Ici 0] 0] g := by
      filter_upwards [Ico_mem_nhdsGE ha] with x hx
      exact hg_eq x ⟨hx.1, hx.2.le⟩
    exact hg0.hasDerivWithinAt.congr_of_eventuallyEq hev (hg_eq 0 (Set.left_mem_Icc.mpr ha.le))
  have hda : HasDerivWithinAt y (c₁ * Real.cosh (k * a) - c₂ * Real.sinh (k * a))
      (Set.Icc 0 a) a :=
    (hg_deriv a).hasDerivWithinAt.congr (fun x hx ↦ hg_eq x hx)
      (hg_eq a (Set.right_mem_Icc.mpr ha.le))
  exact ⟨c₁, c₂, fun x hx ↦ hicc hx, hd0, hda⟩

/-- Any nontrivial `L²([0, ∞))` solution of `-y'' - β δ(x - a) y = -k² y` (`a > 0, k > 0`)
must be nonzero at the delta point `a`. -/
theorem IsHalfLineDeltaEq.apply_at_ne_zero {a β k : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (hk : 0 < k) (hy : IsHalfLineDeltaEq a β (-(k ^ 2)) y) : y a ≠ 0 := by
  intro hya
  have hexp := hy.eq_exp_on_Ici ha hk
  have hdR_true := hy.hasDerivWithinAt_right_at ha hk
  obtain ⟨c₁, c₂, hy_icc, _, hdL_true⟩ := hy.exists_eq_sinh_sub_cosh_on_Icc ha hk
  rw [isHalfLineDeltaEq_iff] at hy
  rcases hy with ⟨_, _, ⟨x₀, hx₀, hx₀_ne⟩, _, _, _, _, dL, dR, hy_dL, hy_dR, hy_jump⟩
  have hdR_eq : dR = 0 := by
    have h1 := UniqueDiffWithinAt.eq_deriv (Set.Ici a)
      (uniqueDiffOn_Ici a a Set.self_mem_Ici) hy_dR hdR_true
    rw [hya, mul_zero] at h1
    exact h1
  have hdL_eq : dL = 0 := by
    rw [hya, mul_zero] at hy_jump
    linarith [hy_jump, hdR_eq]
  have hdL_form : c₁ * Real.cosh (k * a) - c₂ * Real.sinh (k * a) = 0 := by
    have h1 := UniqueDiffWithinAt.eq_deriv (Set.Icc 0 a)
      (uniqueDiffOn_Icc ha a (Set.right_mem_Icc.mpr ha.le)) hy_dL hdL_true
    linarith [h1, hdL_eq]
  have hya_form : c₁ * Real.sinh (k * a) - c₂ * Real.cosh (k * a) = 0 := by
    have h1 := hy_icc a (Set.right_mem_Icc.mpr ha.le)
    rw [hya, mul_zero] at h1
    exact h1.symm
  have hpyth := Real.cosh_sq_sub_sinh_sq (k * a)
  have hc₁ : c₁ = 0 := by
    calc
      c₁ = c₁ * (Real.cosh (k * a) ^ 2 - Real.sinh (k * a) ^ 2) := by rw [hpyth, mul_one]
      _ = (c₁ * Real.cosh (k * a) - c₂ * Real.sinh (k * a)) * Real.cosh (k * a) -
            (c₁ * Real.sinh (k * a) - c₂ * Real.cosh (k * a)) * Real.sinh (k * a) := by ring
      _ = 0 := by rw [hdL_form, hya_form]; ring
  have hc₂ : c₂ = 0 := by
    calc
      c₂ = c₂ * (Real.cosh (k * a) ^ 2 - Real.sinh (k * a) ^ 2) := by rw [hpyth, mul_one]
      _ = (c₁ * Real.cosh (k * a) - c₂ * Real.sinh (k * a)) * Real.sinh (k * a) -
            (c₁ * Real.sinh (k * a) - c₂ * Real.cosh (k * a)) * Real.cosh (k * a) := by ring
      _ = 0 := by rw [hdL_form, hya_form]; ring
  rcases le_or_gt x₀ a with hle | hlt
  · have hky : k * y x₀ = 0 := by
      rw [hy_icc x₀ ⟨hx₀, hle⟩, hc₁, hc₂]
      ring
    exact hx₀_ne (mul_eq_zero.mp hky |>.resolve_left hk.ne')
  · have h0 : y x₀ = 0 := by
      rw [hexp x₀ hlt.le, hya, zero_mul]
    exact hx₀_ne h0

/-! ### Dirichlet Boundary Condition (`y(0) = 0`) -/

/-- Explicit normalized 1D Dirichlet eigenfunction with `y(a) = 1` for
`-y'' - β δ(x - a) y = -k² y`. -/
def dirichletProfile1D (a k x : ℝ) : ℝ :=
  if x ≤ a then Real.sinh (k * x) / Real.sinh (k * a) else Real.exp (k * (a - x))

/-- Evaluates `dirichletProfile1D`. -/
@[simp, grind =]
theorem dirichletProfile1D_apply (a k x : ℝ) :
    dirichletProfile1D a k x =
      if x ≤ a then Real.sinh (k * x) / Real.sinh (k * a) else Real.exp (k * (a - x)) := by
  rfl

/-- `dirichletProfile1D a k` is a genuine 1D Dirichlet eigenfunction with eigenvalue `-k²` and
coupling `β = dirichletCoupling1D a k` whenever `0 < a` and `0 < k`. -/
theorem isHalfLineDirichletEigen_dirichletProfile1D {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    IsHalfLineDirichletEigen a (dirichletCoupling1D a k) (-(k ^ 2))
      (dirichletProfile1D a k) := by
  have hsh_ne : Real.sinh (k * a) ≠ 0 := Real.sinh_ne_zero.mpr (mul_pos hk ha).ne'
  let f₁ : ℝ → ℝ := fun x ↦ Real.sinh (k * x) / Real.sinh (k * a)
  have hf₁_cont : Continuous f₁ :=
    (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const _
  have hf₁_cd : ContDiff ℝ 2 f₁ :=
    (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _
  have hf₁_d1 : ∀ t : ℝ, HasDerivAt f₁ (k * Real.cosh (k * t) / Real.sinh (k * a)) t :=
    fun t ↦ by
      dsimp [f₁]
      convert (((hasDerivAt_id' t).const_mul k).sinh).div_const (Real.sinh (k * a)) using 1
      ring
  have hf₁_dd : ∀ x : ℝ, -deriv (deriv f₁) x = -(k ^ 2) * f₁ x := fun x ↦ by
    have hfun : deriv f₁ = fun t ↦ k * Real.cosh (k * t) / Real.sinh (k * a) :=
      funext fun t ↦ (hf₁_d1 t).deriv
    have hd2 : HasDerivAt (fun t ↦ k * Real.cosh (k * t) / Real.sinh (k * a))
        (k * (k * Real.sinh (k * x)) / Real.sinh (k * a)) x := by
      convert ((((hasDerivAt_id' x).const_mul k).cosh).const_mul k).div_const
        (Real.sinh (k * a)) using 1
      ring
    rw [hfun, hd2.deriv]
    dsimp [f₁]
    ring
  have hf₁_da : HasDerivAt f₁ (k * Real.coth (k * a)) a := by
    convert hf₁_d1 a using 1
    rw [Real.coth_def]
    ring
  have hdeq : IsHalfLineDeltaEq a (dirichletCoupling1D a k) (-(k ^ 2))
      (dirichletProfile1D a k) :=
    isHalfLineDeltaEq_of_piecewise_exp ha hk hf₁_cont hf₁_cd hf₁_dd
      (by dsimp [f₁]; exact div_self hsh_ne) hf₁_da
      (by rw [dirichletCoupling1D_apply]; ring) (dirichletProfile1D_apply a k)
  rw [isHalfLineDirichletEigen_iff]
  exact ⟨hdeq, by simp [ha.le]⟩

/-- Equivalence between existence of a 1D Dirichlet eigenfunction at `-k²` (`a > 0, k > 0`) and
the dispersion relation `dirichletCoupling1D a k = β`. -/
theorem isHalfLineDirichletEigen_iff_coupling {a β k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    (∃ y : ℝ → ℝ, IsHalfLineDirichletEigen a β (-(k ^ 2)) y) ↔
      dirichletCoupling1D a k = β := by
  constructor
  · rintro ⟨y, hy⟩
    rw [isHalfLineDirichletEigen_iff] at hy
    rcases hy with ⟨hy_eq, hy0⟩
    have hya : y a ≠ 0 := hy_eq.apply_at_ne_zero ha hk
    have hdR_true := hy_eq.hasDerivWithinAt_right_at ha hk
    obtain ⟨c₁, c₂, hy_icc, _, hdL_true⟩ := hy_eq.exists_eq_sinh_sub_cosh_on_Icc ha hk
    have hc₂ : c₂ = 0 := by
      have h0 := hy_icc 0 (Set.left_mem_Icc.mpr ha.le)
      rw [hy0, mul_zero, Real.sinh_zero, Real.cosh_zero] at h0
      linarith
    have hya_eq : k * y a = c₁ * Real.sinh (k * a) := by
      have h1 := hy_icc a (Set.right_mem_Icc.mpr ha.le)
      rw [hc₂, zero_mul, sub_zero] at h1
      exact h1
    have hsh_ne : Real.sinh (k * a) ≠ 0 := Real.sinh_ne_zero.mpr (mul_pos hk ha).ne'
    have hdL_val : c₁ * Real.cosh (k * a) - c₂ * Real.sinh (k * a) =
        k * Real.coth (k * a) * y a := by
      rw [hc₂, zero_mul, sub_zero, Real.coth_def]
      have hc₁ : c₁ = k * y a / Real.sinh (k * a) := by
        field_simp [hsh_ne]
        linarith
      rw [hc₁]
      ring
    rw [isHalfLineDeltaEq_iff] at hy_eq
    rcases hy_eq with ⟨_, _, _, _, _, _, _, dL, dR, hy_dL, hy_dR, hy_jump⟩
    have hdL_eq : dL = k * Real.coth (k * a) * y a := by
      have h1 := UniqueDiffWithinAt.eq_deriv (Set.Icc 0 a)
        (uniqueDiffOn_Icc ha a (Set.right_mem_Icc.mpr ha.le)) hy_dL hdL_true
      linarith [h1, hdL_val]
    have hdR_eq : dR = -k * y a :=
      UniqueDiffWithinAt.eq_deriv (Set.Ici a)
        (uniqueDiffOn_Ici a a Set.self_mem_Ici) hy_dR hdR_true
    have hmul : (dirichletCoupling1D a k - β) * y a = 0 := by
      rw [dirichletCoupling1D_apply]
      linarith [hy_jump, hdL_eq, hdR_eq]
    exact sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_right hya)
  · intro hc
    subst hc
    exact ⟨dirichletProfile1D a k, isHalfLineDirichletEigen_dirichletProfile1D ha hk⟩

/-- Exponential equation `exp(-2 k a) = 1 - 2 k a / (β a)` and energy bound `k ≤ β / 2`
(`-(β²)/4 ≤ -k²`) for the 1D Dirichlet problem. -/
theorem dirichlet_exp_eq {a k β : ℝ} (ha : 0 < a) (hk : 0 < k) (hβ : 0 < β)
    (hc : dirichletCoupling1D a k = β) :
    Real.exp (-2 * (k * a)) = 1 - 2 * (k * a) / (β * a) ∧
      k ≤ β / 2 ∧ -(β ^ 2) / 4 ≤ -(k ^ 2) := by
  rw [dirichletCoupling1D_apply, coth_eq_one_add_exp_div (mul_pos hk ha).ne'] at hc
  set e : ℝ := Real.exp (-2 * (k * a))
  have hden : 1 - e ≠ 0 := one_sub_exp_neg_two_ne_zero (mul_pos hk ha).ne'
  have hβ_eq : β * (1 - e) = 2 * k := by
    rw [← hc]
    field_simp [hden]
    ring
  have hBa : (β * a) ≠ 0 := (mul_pos hβ ha).ne'
  have h1_sub : 1 - e = 2 * (k * a) / (β * a) := by
    field_simp [hBa]
    nlinarith [hβ_eq]
  have hexp_eq : e = 1 - 2 * (k * a) / (β * a) := by linarith
  have hlt : 2 * (k * a) / (β * a) < 1 := by
    have hp : 0 < e := Real.exp_pos _
    linarith
  have hka_lt : 2 * (k * a) < β * a := (div_lt_one (mul_pos hβ ha)).mp hlt
  have hk_le : k ≤ β / 2 := by
    have : 2 * k < β := by nlinarith
    linarith
  have hk_sq : -(β ^ 2) / 4 ≤ -(k ^ 2) := by nlinarith
  exact ⟨hexp_eq, hk_le, hk_sq⟩

/-- Sharp characterization of negative Dirichlet eigenvalues:
`hasDirichletNegEigen a β ↔ 1 / a < β` for all `a > 0` (with strict failure at `β = 1 / a`). -/
theorem hasDirichletNegEigen_iff_gt {a β : ℝ} (ha : 0 < a) :
    hasDirichletNegEigen a β ↔ 1 / a < β := by
  rw [hasDirichletNegEigen_iff]
  constructor
  · rintro ⟨lam, hlam, y, hy⟩
    let k : ℝ := Real.sqrt (-lam)
    have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
    have hlam_eq : lam = -(k ^ 2) := by
      dsimp [k]
      rw [Real.sq_sqrt (neg_pos.mpr hlam).le, neg_neg]
    rw [hlam_eq] at hy
    have hc : dirichletCoupling1D a k = β :=
      (isHalfLineDirichletEigen_iff_coupling ha hk).mp ⟨y, hy⟩
    have hmul_coth : 1 < Real.mulCoth (k * a) :=
      Real.one_lt_mulCoth_of_ne_zero (mul_pos hk ha).ne'
    have h_eq : dirichletCoupling1D a k = k + Real.mulCoth (k * a) / a := by
      rw [dirichletCoupling1D_apply, Real.mulCoth_of_ne_zero (mul_pos hk ha).ne']
      field_simp [ha.ne']
    rw [← hc, h_eq]
    have h1a : 1 / a < Real.mulCoth (k * a) / a := div_lt_div_of_pos_right hmul_coth ha
    linarith
  · intro hgt
    have hβ_pos : 0 < β := lt_trans (one_div_pos.mpr ha) hgt
    let g : ℝ → ℝ := fun k ↦ k + Real.mulCoth (k * a) / a
    have hg_cont : Continuous g :=
      continuous_id.add
        ((Real.continuous_mulCoth.comp (continuous_id.mul continuous_const)).div_const a)
    have hg0 : g 0 = 1 / a := by simp [g]
    have hgβ : β < g β := by
      have h1 : 1 ≤ Real.mulCoth (β * a) := Real.one_le_mulCoth (β * a)
      have hpos : 0 < Real.mulCoth (β * a) / a := div_pos (by linarith) ha
      dsimp [g]
      linarith
    have hmem : β ∈ Set.Ioo (g 0) (g β) := ⟨by rw [hg0]; exact hgt, hgβ⟩
    obtain ⟨k, hk_mem, hk_eq⟩ := intermediate_value_Ioo hβ_pos.le hg_cont.continuousOn hmem
    have hk_pos : 0 < k := hk_mem.1
    have hc : dirichletCoupling1D a k = β := by
      rw [dirichletCoupling1D_apply]
      have hmc : Real.mulCoth (k * a) = (k * a) * Real.coth (k * a) :=
        Real.mulCoth_of_ne_zero (mul_pos hk_pos ha).ne'
      dsimp [g] at hk_eq
      rw [hmc] at hk_eq
      have : k * a * Real.coth (k * a) / a = k * Real.coth (k * a) := by
        field_simp [ha.ne']
      linarith
    refine ⟨-(k ^ 2), neg_lt_zero.mpr (sq_pos_of_pos hk_pos), dirichletProfile1D a k, ?_⟩
    rw [← hc]
    exact isHalfLineDirichletEigen_dirichletProfile1D ha hk_pos

/-- `1 / a` satisfies `IsCriticalCoupling` for the 1D Dirichlet problem (`a > 0`). -/
theorem isCriticalCoupling_dirichlet {a : ℝ} (ha : 0 < a) :
    IsCriticalCoupling (hasDirichletNegEigen a) (1 / a) := by
  rw [isCriticalCoupling_def]
  refine ⟨(one_div_pos.mpr ha).le, fun β _ hlt hneg ↦ ?_, fun β hgt ↦ ?_⟩
  · exact not_lt_of_gt ((hasDirichletNegEigen_iff_gt ha).mp hneg) hlt
  · exact (hasDirichletNegEigen_iff_gt ha).mpr hgt

/-- Exact critical coupling `betaCritical (hasDirichletNegEigen a) = 1 / a` for `a > 0`. -/
theorem betaCritical_dirichlet {a : ℝ} (ha : 0 < a) :
    betaCritical (hasDirichletNegEigen a) = 1 / a :=
  (isCriticalCoupling_dirichlet ha).betaCritical_eq

/-- Positivity `0 < betaCritical (hasDirichletNegEigen a)` for `a > 0`. -/
theorem betaCritical_dirichlet_pos {a : ℝ} (ha : 0 < a) :
    0 < betaCritical (hasDirichletNegEigen a) := by
  rw [betaCritical_dirichlet ha]
  exact one_div_pos.mpr ha

/-! ### Neumann Boundary Condition (`y'(0⁺) = 0`) -/

/-- Explicit normalized 1D Neumann eigenfunction with `y(a) = 1` for
`-y'' - β δ(x - a) y = -k² y`. -/
def neumannProfile1D (a k x : ℝ) : ℝ :=
  if x ≤ a then Real.cosh (k * x) / Real.cosh (k * a) else Real.exp (k * (a - x))

/-- Evaluates `neumannProfile1D`. -/
@[simp, grind =]
theorem neumannProfile1D_apply (a k x : ℝ) :
    neumannProfile1D a k x =
      if x ≤ a then Real.cosh (k * x) / Real.cosh (k * a) else Real.exp (k * (a - x)) := by
  rfl

/-- `neumannProfile1D a k` is a genuine 1D Neumann eigenfunction with eigenvalue `-k²` and
coupling `β = neumannCoupling1D a k` whenever `0 < a` and `0 < k`. -/
theorem isHalfLineNeumannEigen_neumannProfile1D {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    IsHalfLineNeumannEigen a (neumannCoupling1D a k) (-(k ^ 2)) (neumannProfile1D a k) := by
  have hch_ne : Real.cosh (k * a) ≠ 0 := (Real.cosh_pos (k * a)).ne'
  let f₁ : ℝ → ℝ := fun x ↦ Real.cosh (k * x) / Real.cosh (k * a)
  have hf₁_cont : Continuous f₁ :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).div_const _
  have hf₁_cd : ContDiff ℝ 2 f₁ :=
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).div_const _
  have hf₁_d1 : ∀ t : ℝ, HasDerivAt f₁ (k * Real.sinh (k * t) / Real.cosh (k * a)) t :=
    fun t ↦ by
      dsimp [f₁]
      convert (((hasDerivAt_id' t).const_mul k).cosh).div_const (Real.cosh (k * a)) using 1
      ring
  have hf₁_dd : ∀ x : ℝ, -deriv (deriv f₁) x = -(k ^ 2) * f₁ x := fun x ↦ by
    have hfun : deriv f₁ = fun t ↦ k * Real.sinh (k * t) / Real.cosh (k * a) :=
      funext fun t ↦ (hf₁_d1 t).deriv
    have hd2 : HasDerivAt (fun t ↦ k * Real.sinh (k * t) / Real.cosh (k * a))
        (k * (k * Real.cosh (k * x)) / Real.cosh (k * a)) x := by
      convert ((((hasDerivAt_id' x).const_mul k).sinh).const_mul k).div_const
        (Real.cosh (k * a)) using 1
      ring
    rw [hfun, hd2.deriv]
    dsimp [f₁]
    ring
  have hf₁_da : HasDerivAt f₁ (k * Real.tanh (k * a)) a := by
    convert hf₁_d1 a using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  have hdeq : IsHalfLineDeltaEq a (neumannCoupling1D a k) (-(k ^ 2)) (neumannProfile1D a k) :=
    isHalfLineDeltaEq_of_piecewise_exp ha hk hf₁_cont hf₁_cd hf₁_dd
      (by dsimp [f₁]; exact div_self hch_ne) hf₁_da
      (by rw [neumannCoupling1D_apply]; ring) (neumannProfile1D_apply a k)
  have hd0 : HasDerivWithinAt (neumannProfile1D a k) 0 (Set.Ici 0) 0 := by
    have hf1_0 : HasDerivAt f₁ 0 0 := by simpa using hf₁_d1 0
    have hev : neumannProfile1D a k =ᶠ[𝓝[Set.Ici 0] 0] f₁ := by
      filter_upwards [Ico_mem_nhdsGE ha] with x hx
      simp [f₁, hx.2.le]
    exact hf1_0.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [f₁, ha.le])
  rw [isHalfLineNeumannEigen_iff]
  exact ⟨hdeq, hd0⟩

/-- Equivalence between existence of a 1D Neumann eigenfunction at `-k²` (`a > 0, k > 0`) and
the dispersion relation `neumannCoupling1D a k = β`. -/
theorem isHalfLineNeumannEigen_iff_coupling {a β k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    (∃ y : ℝ → ℝ, IsHalfLineNeumannEigen a β (-(k ^ 2)) y) ↔ neumannCoupling1D a k = β := by
  constructor
  · rintro ⟨y, hy⟩
    rw [isHalfLineNeumannEigen_iff] at hy
    rcases hy with ⟨hy_eq, hy_neu⟩
    have hya : y a ≠ 0 := hy_eq.apply_at_ne_zero ha hk
    have hdR_true := hy_eq.hasDerivWithinAt_right_at ha hk
    obtain ⟨c₁, c₂, hy_icc, hd0_true, hdL_true⟩ := hy_eq.exists_eq_sinh_sub_cosh_on_Icc ha hk
    have hc₁ : c₁ = 0 :=
      UniqueDiffWithinAt.eq_deriv (Set.Ici 0)
        (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici) hd0_true hy_neu
    have hya_eq : k * y a = -c₂ * Real.cosh (k * a) := by
      have h1 := hy_icc a (Set.right_mem_Icc.mpr ha.le)
      rw [hc₁, zero_mul, zero_sub] at h1
      linarith
    have hch_ne : Real.cosh (k * a) ≠ 0 := (Real.cosh_pos (k * a)).ne'
    have hdL_val : c₁ * Real.cosh (k * a) - c₂ * Real.sinh (k * a) =
        k * Real.tanh (k * a) * y a := by
      rw [hc₁, zero_mul, zero_sub, Real.tanh_eq_sinh_div_cosh]
      have hc₂ : -c₂ = k * y a / Real.cosh (k * a) := by
        field_simp [hch_ne]
        linarith
      calc
        -(c₂ * Real.sinh (k * a)) = (-c₂) * Real.sinh (k * a) := by ring
        _ = (k * y a / Real.cosh (k * a)) * Real.sinh (k * a) := by rw [hc₂]
        _ = k * (Real.sinh (k * a) / Real.cosh (k * a)) * y a := by ring
    rw [isHalfLineDeltaEq_iff] at hy_eq
    rcases hy_eq with ⟨_, _, _, _, _, _, _, dL, dR, hy_dL, hy_dR, hy_jump⟩
    have hdL_eq : dL = k * Real.tanh (k * a) * y a := by
      have h1 := UniqueDiffWithinAt.eq_deriv (Set.Icc 0 a)
        (uniqueDiffOn_Icc ha a (Set.right_mem_Icc.mpr ha.le)) hy_dL hdL_true
      linarith [h1, hdL_val]
    have hdR_eq : dR = -k * y a :=
      UniqueDiffWithinAt.eq_deriv (Set.Ici a)
        (uniqueDiffOn_Ici a a Set.self_mem_Ici) hy_dR hdR_true
    have hmul : (neumannCoupling1D a k - β) * y a = 0 := by
      rw [neumannCoupling1D_apply]
      linarith [hy_jump, hdL_eq, hdR_eq]
    exact sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_right hya)
  · intro hc
    subst hc
    exact ⟨neumannProfile1D a k, isHalfLineNeumannEigen_neumannProfile1D ha hk⟩

/-- Exponential equation `exp(-2 k a) = 2 k a / (β a) - 1` and energy bound `β / 2 ≤ k`
(`-k² ≤ -β² / 4`) for the 1D Neumann problem. -/
theorem neumann_exp_eq {a k β : ℝ} (ha : 0 < a) (hk : 0 < k) (hβ : 0 < β)
    (hc : neumannCoupling1D a k = β) :
    Real.exp (-2 * (k * a)) = 2 * (k * a) / (β * a) - 1 ∧
      β / 2 ≤ k ∧ -(k ^ 2) ≤ -(β ^ 2) / 4 := by
  rw [neumannCoupling1D_apply, tanh_eq_one_sub_exp_div (k * a)] at hc
  set e : ℝ := Real.exp (-2 * (k * a))
  have hden : 1 + e ≠ 0 := (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have hβ_eq : β * (1 + e) = 2 * k := by
    rw [← hc]
    field_simp [hden]
    ring
  have hBa : (β * a) ≠ 0 := (mul_pos hβ ha).ne'
  have h1_add : 1 + e = 2 * (k * a) / (β * a) := by
    field_simp [hBa]
    nlinarith [hβ_eq]
  have hexp_eq : e = 2 * (k * a) / (β * a) - 1 := by linarith
  have hlt : 1 < 2 * (k * a) / (β * a) := by
    have hp : 0 < e := Real.exp_pos _
    linarith
  have hka_lt : β * a < 2 * (k * a) := (one_lt_div (mul_pos hβ ha)).mp hlt
  have hk_ge : β / 2 ≤ k := by
    have : β < 2 * k := by nlinarith
    linarith
  have hk_sq : -(k ^ 2) ≤ -(β ^ 2) / 4 := by nlinarith
  exact ⟨hexp_eq, hk_ge, hk_sq⟩

/-- Characterization of negative Neumann eigenvalues: `hasNeumannNegEigen a β ↔ 0 < β`
for all `a > 0`. -/
theorem hasNeumannNegEigen_iff_pos {a β : ℝ} (ha : 0 < a) :
    hasNeumannNegEigen a β ↔ 0 < β := by
  rw [hasNeumannNegEigen_iff]
  constructor
  · rintro ⟨lam, hlam, y, hy⟩
    let k : ℝ := Real.sqrt (-lam)
    have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
    have hlam_eq : lam = -(k ^ 2) := by
      dsimp [k]
      rw [Real.sq_sqrt (neg_pos.mpr hlam).le, neg_neg]
    rw [hlam_eq] at hy
    have hc : neumannCoupling1D a k = β :=
      (isHalfLineNeumannEigen_iff_coupling ha hk).mp ⟨y, hy⟩
    have hth : 0 < Real.tanh (k * a) := tanh_pos_of_pos (mul_pos hk ha)
    rw [← hc, neumannCoupling1D_apply]
    nlinarith
  · intro hβ
    let g : ℝ → ℝ := fun k ↦ neumannCoupling1D a k
    have hg_cont : Continuous g := by
      have : g = fun k ↦ k + k * Real.tanh (k * a) := funext fun k ↦ neumannCoupling1D_apply a k
      rw [this]
      exact continuous_id.add (continuous_id.mul
        (Real.continuous_tanh.comp (continuous_id.mul continuous_const)))
    have hg0 : g 0 = 0 := by simp [g]
    have hgβ : β < g β := by
      have hth : 0 < Real.tanh (β * a) := tanh_pos_of_pos (mul_pos hβ ha)
      dsimp [g]
      rw [neumannCoupling1D_apply]
      nlinarith
    have hmem : β ∈ Set.Ioo (g 0) (g β) := ⟨by rw [hg0]; exact hβ, hgβ⟩
    obtain ⟨k, hk_mem, hk_eq⟩ := intermediate_value_Ioo hβ.le hg_cont.continuousOn hmem
    have hk_pos : 0 < k := hk_mem.1
    refine ⟨-(k ^ 2), neg_lt_zero.mpr (sq_pos_of_pos hk_pos), neumannProfile1D a k, ?_⟩
    rw [← hk_eq]
    exact isHalfLineNeumannEigen_neumannProfile1D ha hk_pos

/-- `0` satisfies `IsCriticalCoupling` for the 1D Neumann problem (`a > 0`). -/
theorem isCriticalCoupling_neumann {a : ℝ} (ha : 0 < a) :
    IsCriticalCoupling (hasNeumannNegEigen a) 0 := by
  rw [isCriticalCoupling_def]
  refine ⟨le_rfl, fun β h0 hlt _ ↦ by linarith,
    fun β hgt ↦ (hasNeumannNegEigen_iff_pos ha).mpr hgt⟩

/-- Exact critical coupling `betaCritical (hasNeumannNegEigen a) = 0` for `a > 0`. -/
theorem betaCritical_neumann {a : ℝ} (ha : 0 < a) :
    betaCritical (hasNeumannNegEigen a) = 0 :=
  (isCriticalCoupling_neumann ha).betaCritical_eq

/-! ### Robin Boundary Condition (`y'(0⁺) + y(0) = 0`) -/

/-- Explicit normalized 1D Robin eigenfunction with `y(a) = 1` for
`-y'' - β δ(x - a) y = -k² y`. -/
def robinProfile1D (a k x : ℝ) : ℝ :=
  if x ≤ a then
    (k * Real.cosh (k * x) - Real.sinh (k * x)) /
      (k * Real.cosh (k * a) - Real.sinh (k * a))
  else Real.exp (k * (a - x))

/-- Evaluates `robinProfile1D`. -/
@[simp, grind =]
theorem robinProfile1D_apply (a k x : ℝ) :
    robinProfile1D a k x =
      if x ≤ a then
        (k * Real.cosh (k * x) - Real.sinh (k * x)) /
          (k * Real.cosh (k * a) - Real.sinh (k * a))
      else Real.exp (k * (a - x)) := by
  rfl

/-- At `k = 1`, `x ↦ exp(-x)` is a 1D Robin eigenfunction with `β = 0` and `λ = -1`. -/
theorem robin_at_zero {a : ℝ} (ha : 0 < a) :
    IsHalfLineRobinEigen a 0 (-1) (fun x ↦ Real.exp (-x)) := by
  let y : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hy_cont : Continuous y := continuous_neg.rexp
  have hy_lp : MemLp y 2 (volume.restrict (Set.Ici 0)) :=
    memLp_two_Ici_of_exp (C := Real.exp (-a)) ha one_pos hy_cont.continuousOn fun x _ ↦ by
      dsimp [y]
      rw [← Real.exp_add]
      congr 1
      ring
  have hy_cd : ContDiff ℝ 2 y := Real.contDiff_exp.comp contDiff_neg
  have hd_neg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -s) (-1) t := fun t ↦ by
    convert (hasDerivAt_id' t).const_mul (-1) using 1
    · ext s; ring
    · ring
  have hd1 : ∀ t : ℝ, HasDerivAt y (-Real.exp (-t)) t := fun t ↦ by
    dsimp [y]
    convert (hd_neg t).exp using 1
    ring
  have hy_dd : ∀ x : ℝ, -deriv (deriv y) x = (-1 : ℝ) * y x := fun x ↦ by
    have hfun : deriv y = fun t ↦ -Real.exp (-t) := funext fun t ↦ (hd1 t).deriv
    have hd2 : HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-x)) x := by
      convert (hd_neg x).exp.neg using 1
      ring
    rw [hfun, hd2.deriv]
    dsimp [y]
    ring
  have hda : HasDerivAt y (-Real.exp (-a)) a := hd1 a
  have hd0 : HasDerivAt y (-1) 0 := by simpa using hd1 0
  rw [isHalfLineRobinEigen_iff, isHalfLineDeltaEq_iff]
  refine ⟨⟨hy_cont.continuousOn, hy_lp, ⟨0, Set.self_mem_Ici, by simp⟩,
    hy_cd.contDiffOn, hy_cd.contDiffOn, fun x _ ↦ hy_dd x, fun x _ ↦ hy_dd x,
    -Real.exp (-a), -Real.exp (-a), hda.hasDerivWithinAt, hda.hasDerivWithinAt, by ring⟩,
    -1, hd0.hasDerivWithinAt, by simp⟩

/-- Existence of a negative Robin eigenvalue at zero coupling `β = 0`. -/
theorem hasRobinNegEigen_zero {a : ℝ} (ha : 0 < a) : hasRobinNegEigen a 0 := by
  rw [hasRobinNegEigen_iff]
  exact ⟨-1, by norm_num, fun x ↦ Real.exp (-x), robin_at_zero ha⟩

/-- For `a > 0` and `1 < k`, the Robin dispersion denominator `k coth(k a) - 1` is nonzero and
`robinProfile1D a k` is a genuine 1D Robin eigenfunction with coupling `robinCoupling1D a k` and
eigenvalue `-k²`. -/
theorem robin_coupling_of_gt_one {a k : ℝ} (ha : 0 < a) (hk : 1 < k) :
    k * Real.coth (k * a) - 1 ≠ 0 ∧
      IsHalfLineRobinEigen a (robinCoupling1D a k) (-(k ^ 2)) (robinProfile1D a k) := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hka : 0 < k * a := mul_pos hk_pos ha
  have hcoth : 1 < Real.coth (k * a) := Real.one_lt_coth_of_pos hka
  have hden_coth : 0 < k * Real.coth (k * a) - 1 := by nlinarith
  have hsh_pos : 0 < Real.sinh (k * a) := Real.sinh_pos_iff.mpr hka
  have hsh_lt_ch : Real.sinh (k * a) < Real.cosh (k * a) := by
    rw [Real.coth_def, one_lt_div hsh_pos] at hcoth
    exact hcoth
  let D : ℝ := k * Real.cosh (k * a) - Real.sinh (k * a)
  have hD_pos : 0 < D := by
    dsimp [D]
    nlinarith [Real.cosh_pos (k * a)]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let f₁ : ℝ → ℝ := fun x ↦ (k * Real.cosh (k * x) - Real.sinh (k * x)) / D
  have hf₁_cont : Continuous f₁ :=
    ((continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).sub
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).div_const D
  have hf₁_cd : ContDiff ℝ 2 f₁ :=
    ((contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).sub
      (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))).div_const D
  have hf₁_d1 : ∀ t : ℝ, HasDerivAt f₁
      ((k ^ 2 * Real.sinh (k * t) - k * Real.cosh (k * t)) / D) t := fun t ↦ by
    dsimp [f₁]
    have hch := (((hasDerivAt_id' t).const_mul k).cosh).const_mul k
    have hsh := ((hasDerivAt_id' t).const_mul k).sinh
    convert (hch.sub hsh).div_const D using 1
    ring
  have hf₁_dd : ∀ x : ℝ, -deriv (deriv f₁) x = -(k ^ 2) * f₁ x := fun x ↦ by
    have hfun : deriv f₁ = fun t ↦ (k ^ 2 * Real.sinh (k * t) - k * Real.cosh (k * t)) / D :=
      funext fun t ↦ (hf₁_d1 t).deriv
    have hsh := (((hasDerivAt_id' x).const_mul k).sinh).const_mul (k ^ 2)
    have hch := (((hasDerivAt_id' x).const_mul k).cosh).const_mul k
    have hd2 : HasDerivAt (fun t ↦ (k ^ 2 * Real.sinh (k * t) - k * Real.cosh (k * t)) / D)
        ((k ^ 2 * (k * Real.cosh (k * x)) - k * (k * Real.sinh (k * x))) / D) x := by
      convert (hsh.sub hch).div_const D using 1
      ring
    rw [hfun, hd2.deriv]
    dsimp [f₁]
    ring
  let dL_val : ℝ := (k ^ 2 * Real.sinh (k * a) - k * Real.cosh (k * a)) / D
  have hjump : -(-k - dL_val) - robinCoupling1D a k = 0 := by
    rw [robinCoupling1D_apply]
    dsimp [dL_val, D]
    rw [Real.coth_def]
    field_simp [hD_ne, hsh_pos.ne', hden_coth.ne']
    ring
  have hdeq : IsHalfLineDeltaEq a (robinCoupling1D a k) (-(k ^ 2)) (robinProfile1D a k) :=
    isHalfLineDeltaEq_of_piecewise_exp ha hk_pos hf₁_cont hf₁_cd hf₁_dd
      (by dsimp [f₁, D]; exact div_self hD_ne) (hf₁_d1 a) hjump (robinProfile1D_apply a k)
  have hd0 : HasDerivWithinAt (robinProfile1D a k) (-k / D) (Set.Ici 0) 0 := by
    have hf1_0 : HasDerivAt f₁ (-k / D) 0 := by simpa using hf₁_d1 0
    have hev : robinProfile1D a k =ᶠ[𝓝[Set.Ici 0] 0] f₁ := by
      filter_upwards [Ico_mem_nhdsGE ha] with x hx
      simp [f₁, D, hx.2.le]
    exact hf1_0.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [f₁, D, ha.le])
  refine ⟨hden_coth.ne', ?_⟩
  rw [isHalfLineRobinEigen_iff]
  refine ⟨hdeq, -k / D, hd0, ?_⟩
  have hy0 : robinProfile1D a k 0 = k / D := by simp [D, ha.le]
  rw [hy0]
  ring

/-- Exponential equation for the 1D Robin problem (`A = k a`, `B = β a`), together with the
lower bound `β / 2 ≤ k` (`-k² ≤ -β² / 4`) when `1 ≤ k`. -/
theorem robin_exp_eq {a k β : ℝ} (ha : 0 < a) (hk : 0 < k) (hβ : 0 < β)
    (hden : k * Real.coth (k * a) - 1 ≠ 0) (hc : robinCoupling1D a k = β) :
    Real.exp (-2 * (k * a)) =
      (2 * (k * a) ^ 2 - 2 * (k * a) * a - (k * a) * (β * a) + (β * a) * a) /
        ((k * a) * (β * a) + (β * a) * a) ∧
      (1 ≤ k → β / 2 ≤ k ∧ -(k ^ 2) ≤ -(β ^ 2) / 4) := by
  set e : ℝ := Real.exp (-2 * (k * a))
  have hcoth_eq : Real.coth (k * a) = (1 + e) / (1 - e) :=
    coth_eq_one_add_exp_div (mul_pos hk ha).ne'
  have h1e_ne : 1 - e ≠ 0 := one_sub_exp_neg_two_ne_zero (mul_pos hk ha).ne'
  have h_sub_simp : k * Real.coth (k * a) - 1 = ((k + 1) * e + (k - 1)) / (1 - e) := by
    rw [hcoth_eq]
    field_simp [h1e_ne]
    ring
  have hden2 : (k + 1) * e + (k - 1) ≠ 0 := by
    intro h
    apply hden
    rw [h_sub_simp, h, zero_div]
  have h_num_simp : k - Real.coth (k * a) = ((k - 1) - (k + 1) * e) / (1 - e) := by
    rw [hcoth_eq]
    field_simp [h1e_ne]
    ring
  have hβ_eq : β * ((k + 1) * e + (k - 1)) = 2 * k * (k - 1) := by
    rw [← hc, robinCoupling1D_apply, h_sub_simp, h_num_simp]
    field_simp [h1e_ne, hden2]
    ring
  have h_mul_a : (β * a) * (((k * a) + a) * e + ((k * a) - a)) =
      2 * (k * a) * ((k * a) - a) := by
    calc
      (β * a) * (((k * a) + a) * e + ((k * a) - a))
          = a ^ 2 * (β * ((k + 1) * e + (k - 1))) := by ring
      _ = a ^ 2 * (2 * k * (k - 1)) := by rw [hβ_eq]
      _ = 2 * (k * a) * ((k * a) - a) := by ring
  have h_denom_pos : 0 < (k * a) * (β * a) + (β * a) * a := by positivity
  have hexp_eq : e =
      (2 * (k * a) ^ 2 - 2 * (k * a) * a - (k * a) * (β * a) + (β * a) * a) /
        ((k * a) * (β * a) + (β * a) * a) := by
    rw [eq_div_iff h_denom_pos.ne']
    linarith [h_mul_a]
  refine ⟨hexp_eq, fun hk1 ↦ ?_⟩
  have he_pos : 0 < e := Real.exp_pos _
  have hnum_pos : 0 < 2 * (k * a) ^ 2 - 2 * (k * a) * a - (k * a) * (β * a) + (β * a) * a := by
    rw [hexp_eq, div_pos_iff] at he_pos
    rcases he_pos with ⟨hn, _⟩ | ⟨_, hd⟩
    · exact hn
    · linarith
  have hfac : 2 * (k * a) ^ 2 - 2 * (k * a) * a - (k * a) * (β * a) + (β * a) * a =
      (2 * (k * a) - β * a) * (k * a - a) := by ring
  rw [hfac] at hnum_pos
  have hka_ge : 0 ≤ k * a - a := by nlinarith
  have hk_ne1 : k * a - a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnum_pos
    exact lt_irrefl 0 hnum_pos
  have hka_pos : 0 < k * a - a := lt_of_le_of_ne hka_ge hk_ne1.symm
  have h2AB : 0 < 2 * (k * a) - β * a := (mul_pos_iff_of_pos_right hka_pos).mp hnum_pos
  have hle : β / 2 ≤ k := by
    have : β * a < 2 * (k * a) := by linarith
    have : β < 2 * k := by nlinarith
    linarith
  exact ⟨hle, by nlinarith⟩

/-- When `1 ≤ k` and `0 < a, 0 < β`, `robinCoupling1D a k = β` automatically implies `β / 2 ≤ k`
and `-(k ^ 2) ≤ -(β ^ 2) / 4`. -/
theorem robin_le_of_one_le {a k β : ℝ} (ha : 0 < a) (hk : 1 ≤ k) (hβ : 0 < β)
    (hc : robinCoupling1D a k = β) : β / 2 ≤ k ∧ -(k ^ 2) ≤ -(β ^ 2) / 4 := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hden : k * Real.coth (k * a) - 1 ≠ 0 := by
    have hcoth : 1 < Real.coth (k * a) := Real.one_lt_coth_of_pos (mul_pos hk_pos ha)
    nlinarith
  exact (robin_exp_eq ha hk_pos hβ hden hc).2 hk

/-- Existence of a negative Robin eigenvalue for every nonnegative coupling `β ≥ 0` (`a > 0`). -/
theorem hasRobinNegEigen_of_nonneg {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) :
    hasRobinNegEigen a β := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · exact hasRobinNegEigen_zero ha
  · let K : ℝ := max (Real.coth a) (β + 1)
    have hcoth_a : 1 < Real.coth a := Real.one_lt_coth_of_pos ha
    have hK_coth : Real.coth a ≤ K := le_max_left _ _
    have hK_β : β + 1 ≤ K := le_max_right _ _
    have h1K : 1 < K := lt_of_lt_of_le hcoth_a hK_coth
    let g : ℝ → ℝ := fun k ↦ robinCoupling1D a k
    have hg_cont : ContinuousOn g (Set.Icc 1 K) := by
      have hden_ne : ∀ k ∈ Set.Icc 1 K, k * Real.coth (k * a) - 1 ≠ 0 := fun k hk ↦ by
        have hk_pos : 0 < k := zero_lt_one.trans_le hk.1
        have hcoth : 1 < Real.coth (k * a) := Real.one_lt_coth_of_pos (mul_pos hk_pos ha)
        nlinarith [hk.1]
      have hcoth_cont : ContinuousOn (fun k ↦ Real.coth (k * a)) (Set.Icc 1 K) := fun k hk ↦
        (ContinuousAt.comp (g := Real.coth) (f := fun t : ℝ ↦ t * a)
          (Real.continuousAt_coth (mul_pos (zero_lt_one.trans_le hk.1) ha).ne')
          (continuousAt_id.mul continuousAt_const)).continuousWithinAt
      have hg_eq : g = fun k ↦ k + k * ((k - Real.coth (k * a)) /
          (k * Real.coth (k * a) - 1)) := funext fun k ↦ robinCoupling1D_apply a k
      rw [hg_eq]
      refine continuousOn_id.add (continuousOn_id.mul ?_)
      exact (continuousOn_id.sub hcoth_cont).div
        ((continuousOn_id.mul hcoth_cont).sub continuousOn_const) hden_ne
    have hg1 : g 1 = 0 := by
      dsimp [g]
      rw [robinCoupling1D_apply, one_mul]
      have hca : Real.coth a - 1 ≠ 0 := by linarith
      field_simp [hca]
      ring
    have hgK : β < g K := by
      have hcoth_Ka : Real.coth (K * a) ≤ Real.coth a :=
        coth_antitone_pos ha (le_mul_of_one_le_left ha.le h1K.le)
      have hnum : 0 ≤ K - Real.coth (K * a) := by linarith
      have hden : 0 < K * Real.coth (K * a) - 1 := by
        have hcoth : 1 < Real.coth (K * a) :=
          Real.one_lt_coth_of_pos (mul_pos (zero_lt_one.trans h1K) ha)
        nlinarith [h1K]
      have hfrac : 0 ≤ (K - Real.coth (K * a)) / (K * Real.coth (K * a) - 1) :=
        div_nonneg hnum hden.le
      dsimp [g]
      rw [robinCoupling1D_apply]
      nlinarith
    have hmem : β ∈ Set.Ioo (g 1) (g K) := ⟨by rw [hg1]; exact hβ_pos, hgK⟩
    obtain ⟨k, hk_mem, hk_eq⟩ := intermediate_value_Ioo h1K.le hg_cont hmem
    have hk_gt : 1 < k := hk_mem.1
    rw [hasRobinNegEigen_iff]
    refine ⟨-(k ^ 2), neg_lt_zero.mpr (sq_pos_of_pos (zero_lt_one.trans hk_gt)),
      robinProfile1D a k, ?_⟩
    rw [← hk_eq]
    exact (robin_coupling_of_gt_one ha hk_gt).2

/-- `0` satisfies `IsCriticalCoupling` for the 1D Robin problem (`a > 0`). -/
theorem isCriticalCoupling_robin {a : ℝ} (ha : 0 < a) :
    IsCriticalCoupling (hasRobinNegEigen a) 0 := by
  rw [isCriticalCoupling_def]
  refine ⟨le_rfl, fun β h0 hlt _ ↦ by linarith, fun β hgt ↦
    hasRobinNegEigen_of_nonneg ha hgt.le⟩

/-- Exact critical coupling `betaCritical (hasRobinNegEigen a) = 0` for `a > 0`. -/
theorem betaCritical_robin {a : ℝ} (ha : 0 < a) :
    betaCritical (hasRobinNegEigen a) = 0 :=
  (isCriticalCoupling_robin ha).betaCritical_eq

/-! ### Main Theorems (`thm1` and `eq8`) -/

/-- For the 1D half-line Schrödinger operator with delta potential at `a > 0`, `β_{cr} > 0`
under Dirichlet boundary conditions (specifically `1 / a`) and `β_{cr} = 0` under Neumann and
Robin boundary conditions. -/
theorem theorem_thm1 {a : ℝ} (ha : 0 < a) :
    0 < betaCritical (hasDirichletNegEigen a) ∧
      betaCritical (hasNeumannNegEigen a) = 0 ∧
      betaCritical (hasRobinNegEigen a) = 0 :=
  ⟨betaCritical_dirichlet_pos ha, betaCritical_neumann ha, betaCritical_robin ha⟩

/-- Divergence of the 1D Dirichlet critical coupling `β_{cr}(aₙ) → +∞` as the delta-potential
support approaches the boundary (`aₙ → 0⁺` with `aₙ > 0`). -/
theorem dirichlet_tendsto_atTop {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hlim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n ↦ betaCritical (hasDirichletNegEigen (a n))) atTop atTop := by
  have h_eq : (fun n ↦ betaCritical (hasDirichletNegEigen (a n))) = fun n ↦ (a n)⁻¹ := by
    ext n
    rw [betaCritical_dirichlet (ha n), one_div]
  rw [h_eq]
  have h_within : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a hlim
      (Eventually.of_forall fun n ↦ ha n)
  exact tendsto_inv_nhdsGT_zero.comp h_within

end Papers.arxiv_2003_03475
