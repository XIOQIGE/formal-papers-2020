module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahya Aghaee, William W. Hager, "The Switch
   Point Algorithm", arXiv:2011.10022 (2021 revision), https://arxiv.org/abs/2011.10022, DOI:
   https://doi.org/10.1137/21M1393315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2011_10022.Case2Derivative

import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

/-!
# Switch Point Algorithm Case 2: Adjoint Boundary Identity and Initial-Costate Sensitivity

Coupled forward state-costate defect integral identity, Banach-space adjoint integration-by-parts
identity, combined boundary-Hamiltonian terminal-cost representation, Fréchet gradient of the
terminal objective with respect to the initial costate `p₀`, state-only vanishing corollary, and a
two-dimensional costate-feedback witness for `arXiv:2011.10022` (Section 3) under standard Lean
axioms.

## Main declarations

* `IsCase2CoupledSol.absolutelyContinuousOnInterval_state`,
  `IsCase2CoupledSol.absolutelyContinuousOnInterval_costate`,
  `IsCase2CoupledSol.initial_state_eq`, `IsCase2CoupledSol.initial_costate_eq`,
  `IsCase2CoupledSol.ae_hasDerivAt_subinterval`.
* `sum_integral_case2_defect_eq_zero`, `sum_integral_case2_deriv_defect_eq_zero`.
* `neg_sum_integral_case2_pairing_deriv_eq`,
  `fderiv_cost_terminal_eq_case2_boundary_add_sum_integral`.
* `eventually_isCase2CoupledSol_initialCostate`, `hasFDerivAt_cost_case2_initialCostate`,
  `hasFDerivAt_fderiv_cost_case2_initialCostate`,
  `hasFDerivAt_cost_case2_initialCostate_of_family`, `fderiv_cost_case2_initialCostate`,
  `fderiv_cost_case2_initialCostate_of_family`,
  `hasFDerivAt_cost_case2_initialCostate_stateOnly`,
  `fderiv_cost_case2_initialCostate_eq_zero_stateOnly`.
* `witness_case2_initialCostate_sensitivity_twoDim`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`), Section 3 (`\label{int}`,
  `\label{boundary}`, `\label{partial_p0}`, Remark 3.1 `\label{nop}` initial-costate vanishing,
  lines 1106–1180).
-/

public section

namespace Papers.arxiv_2011_10022

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Component accessors and coupled defect integral identity -/

section Case2DefectIdentity

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
  {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}

/-- State component absolute continuity on `[a, b]` for a Case 2 coupled solution. -/
theorem IsCase2CoupledSol.absolutelyContinuousOnInterval_state {a b : ℝ} {s : Fin (k + 2) → ℝ}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
    (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p) (hs : IsOrderedPartition a b s) :
    AbsolutelyContinuousOnInterval x a b := by
  let π₁ : E × (E →L[ℝ] ℝ) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)
  change AbsolutelyContinuousOnInterval (π₁ ∘ fun t ↦ (x t, p t)) a b
  exact π₁.lipschitzWith.comp_absolutelyContinuousOnInterval
    ((isCase2CoupledSol_iff.mp hsol).absolutelyContinuousOnInterval_of_partition hs)

/-- Costate component absolute continuity on `[a, b]` for a Case 2 coupled solution. -/
theorem IsCase2CoupledSol.absolutelyContinuousOnInterval_costate {a b : ℝ} {s : Fin (k + 2) → ℝ}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
    (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p) (hs : IsOrderedPartition a b s) :
    AbsolutelyContinuousOnInterval p a b := by
  let π₂ : E × (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)
  change AbsolutelyContinuousOnInterval (π₂ ∘ fun t ↦ (x t, p t)) a b
  exact π₂.lipschitzWith.comp_absolutelyContinuousOnInterval
    ((isCase2CoupledSol_iff.mp hsol).absolutelyContinuousOnInterval_of_partition hs)

/-- Initial state condition `x a = x₀` for a Case 2 coupled solution on `[a, b]`. -/
theorem IsCase2CoupledSol.initial_state_eq {a b : ℝ} {s : Fin (k + 2) → ℝ}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
    (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p) (hs : IsOrderedPartition a b s) :
    x a = x₀ :=
  (Prod.mk.inj (hs.zero_eq ▸ (isCase2CoupledSol_iff.mp hsol).initial_eq)).1

/-- Initial costate condition `p a = p₀` for a Case 2 coupled solution on `[a, b]`. -/
theorem IsCase2CoupledSol.initial_costate_eq {a b : ℝ} {s : Fin (k + 2) → ℝ}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
    (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p) (hs : IsOrderedPartition a b s) :
    p a = p₀ :=
  (Prod.mk.inj (hs.zero_eq ▸ (isCase2CoupledSol_iff.mp hsol).initial_eq)).2

/-- Subinterval almost-everywhere derivatives of `(x, p)` for a Case 2 coupled solution. -/
theorem IsCase2CoupledSol.ae_hasDerivAt_subinterval {s : Fin (k + 2) → ℝ}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
    (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p) (j : Fin (k + 1)) :
    ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt x (f j (x t) (p t) t) t ∧
        HasDerivAt p (-(p t).comp (f_x j (x t) (p t) t)) t := by
  let π₁ : E × (E →L[ℝ] ℝ) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)
  let π₂ : E × (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)
  filter_upwards [(isCase2CoupledSol_iff.mp hsol).ae_hasDerivAt_subinterval j] with t hd
  rw [case2CoupledField_apply] at hd
  exact ⟨π₁.hasFDerivAt.comp_hasDerivAt t hd, π₂.hasFDerivAt.comp_hasDerivAt t hd⟩

/-- **Coupled forward state-costate defect integral identity** for arbitrary almost-everywhere
derivatives `(x', p')` and arbitrary dual test trajectories `(y₁, y₂)`. -/
theorem sum_integral_case2_defect_eq_zero {T : ℝ} {s : Fin (k + 2) → ℝ}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x x' : ℝ → E} {p p' : ℝ → (E →L[ℝ] ℝ)}
    (hs : IsOrderedPartition 0 T s) (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p)
    (hx'p' : ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt x (x' t) t ∧ HasDerivAt p (p' t) t)
    (y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) :
    ∑ j : Fin (k + 1), ∫ t in (s j.castSucc)..(s j.succ),
      ((y₁ t) (f j (x t) (p t) t - x' t) -
        (y₂ t) ((p t).comp (f_x j (x t) (p t) t) + p' t)) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hle := hs.castSucc_le_succ j
  refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hsol.ae_hasDerivAt_subinterval j),
    (ae_restrict_iff' measurableSet_Icc).mp (hx'p' j)] with t hsol_t hxp_t hmem
  have ht : t ∈ Icc (s j.castSucc) (s j.succ) := Ioc_subset_Icc_self (uIoc_of_le hle ▸ hmem)
  obtain ⟨hdx, hdp⟩ := hsol_t ht
  obtain ⟨hdx', hdp'⟩ := hxp_t ht
  rw [hdx'.unique hdx, hdp'.unique hdp, sub_self, add_neg_cancel, map_zero, map_zero, sub_zero]

/-- **Coupled forward state-costate defect integral identity** expressed directly in terms of
`deriv x` and `deriv p`. -/
theorem sum_integral_case2_deriv_defect_eq_zero {T : ℝ} {s : Fin (k + 2) → ℝ}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
    (hs : IsOrderedPartition 0 T s) (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p)
    (y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) :
    ∑ j : Fin (k + 1), ∫ t in (s j.castSucc)..(s j.succ),
      ((y₁ t) (f j (x t) (p t) t - deriv x t) -
        (y₂ t) ((p t).comp (f_x j (x t) (p t) t) + deriv p t)) = 0 := by
  refine sum_integral_case2_defect_eq_zero hs hsol (fun j ↦ ?_) y₁ y₂
  filter_upwards [hsol.ae_hasDerivAt_subinterval j] with t ⟨hdx, hdp⟩
  exact ⟨hdx.deriv ▸ hdx, hdp.deriv ▸ hdp⟩

end Case2DefectIdentity

/-! ### Coupled adjoint integration by parts and boundary-Hamiltonian representation -/

section Case2BoundaryAndHamiltonianIdentity

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ae_uIoc_of_ae_restrict_Icc {a b : ℝ} {P : ℝ → Prop} (hle : a ≤ b)
    (h : ∀ᵐ t ∂volume.restrict (Icc a b), P t) : ∀ᵐ t, t ∈ uIoc a b → P t := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h] with t ht hmem
  exact ht (Ioc_subset_Icc_self (uIoc_of_le hle ▸ hmem))

private lemma intervalIntegrable_dual_apply_deriv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
    {p : ℝ → (F →L[ℝ] ℝ)} {z z' : ℝ → F}
    (hp : ContinuousOn p (uIcc a b)) (hz : AbsolutelyContinuousOnInterval z a b)
    (hz' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt z (z' t) t) :
    IntervalIntegrable (fun t ↦ p t (z' t)) volume a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact IntervalIntegrable.refl
  let lo := min a b; let hi := max a b
  have hlo_le_hi : lo ≤ hi := (min_lt_max.mpr hab).le
  let clamp : ℝ → ℝ := fun r ↦ max lo (min hi r)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ r : ℝ, clamp r ∈ uIcc a b :=
    fun _ ↦ ⟨le_max_left _ _, max_le hlo_le_hi (min_le_left _ _)⟩
  have hclamp_eq : ∀ {r : ℝ}, r ∈ Icc lo hi → clamp r = r := fun hr ↦ by
    dsimp only [clamp]; rw [min_eq_right hr.2, max_eq_right hr.1]
  let P : ℝ → (F →L[ℝ] ℝ) := p ∘ clamp; let Z : ℝ → F := z ∘ clamp
  have hP_cont : Continuous P := hp.comp_continuous hclamp_cont hclamp_mem
  have hZ_cont : Continuous Z := hz.continuousOn.comp_continuous hclamp_cont hclamp_mem
  let φ : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1) * (P t (Z (t + 1 / ((n : ℝ) + 1))) - P t (Z t))
  have hφ_meas : ∀ n : ℕ, AEStronglyMeasurable (φ n) (volume.restrict (uIoc a b)) := fun n ↦ by
    have hshift : Continuous (fun t : ℝ ↦ t + 1 / ((n : ℝ) + 1)) :=
      continuous_id.add continuous_const
    have hc1 := isBoundedBilinearMap_apply.continuous.comp
      (hP_cont.prodMk (hZ_cont.comp hshift))
    have hc2 := isBoundedBilinearMap_apply.continuous.comp (hP_cont.prodMk hZ_cont)
    exact (continuous_const.mul (hc1.sub hc2)).aestronglyMeasurable
  have hφ_lim : ∀ᵐ t ∂volume.restrict (uIoc a b),
      Tendsto (fun n : ℕ ↦ φ n t) atTop (𝓝 (p t (z' t))) := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hz', volume.ae_ne hi] with t hzt hne_hi hmem
    have ht_Ioo : t ∈ Ioo lo hi := ⟨hmem.1, hmem.2.lt_of_ne hne_hi⟩
    have hZ_eq : Z =ᶠ[𝓝 t] z := by
      filter_upwards [Icc_mem_nhds ht_Ioo.1 ht_Ioo.2] with r hr using congrArg z (hclamp_eq hr)
    have hZ_deriv : HasDerivAt Z (z' t) t := (hzt hmem).congr_of_eventuallyEq hZ_eq
    have hseq : Tendsto (fun n : ℕ ↦ t + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] t) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [add_zero] using
            (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat,
         Eventually.of_forall fun _ ↦ by
           simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, one_div, inv_eq_zero]
           positivity⟩
    have hslope := ((p t).continuous.tendsto (z' t)).comp (hZ_deriv.tendsto_slope.comp hseq)
    have hPt : P t = p t := congrArg p (hclamp_eq (Ioo_subset_Icc_self ht_Ioo))
    exact hslope.congr fun n ↦ by
      simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, one_div, inv_inv,
        map_smul, map_sub, smul_eq_mul, φ, hPt]
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop hφ_meas hφ_lim
  obtain ⟨M₀, hM₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn hp
  let M : ℝ := max M₀ 0
  have hfin : HasFiniteIntegral (fun t ↦ p t (z' t)) (volume.restrict (uIoc a b)) := by
    rw [HasFiniteIntegral]
    have hdom : ∀ᵐ t ∂volume.restrict (uIoc a b),
        ‖p t (z' t)‖ₑ ≤ ENNReal.ofReal M * TauCeti.metricDerivative z t := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hz'] with t hzt hmem
      have hp_le : ‖p t‖ ≤ M := (hM₀ t (uIoc_subset_uIcc hmem)).trans (le_max_left _ _)
      have hle_real : ‖p t (z' t)‖ ≤ M * ‖z' t‖ :=
        ((p t).le_opNorm (z' t)).trans (mul_le_mul_of_nonneg_right hp_le (norm_nonneg _))
      rw [(hzt hmem).metricDerivative_eq, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (le_max_right M₀ 0)]
      exact ENNReal.ofReal_le_ofReal hle_real
    refine (lintegral_mono_ae hdom).trans_lt ?_
    rw [lintegral_const_mul'' _ hz.aemeasurable_metricDerivative]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz.lintegral_metricDerivative_lt_top
  exact intervalIntegrable_iff.mpr ⟨hmeas, hfin⟩

private lemma intervalIntegrable_deriv_dual_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
    {p p' : ℝ → (F →L[ℝ] ℝ)} {z z' : ℝ → F}
    (hp : AbsolutelyContinuousOnInterval p a b) (hz : AbsolutelyContinuousOnInterval z a b)
    (hp' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt p (p' t) t)
    (hz' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt z (z' t) t) :
    IntervalIntegrable (fun t ↦ p' t (z t)) volume a b := by
  have hpair_ac : AbsolutelyContinuousOnInterval (fun t ↦ p t (z t)) a b :=
    (hp.prodMk hz).comp_of_contDiffAt (φ := fun q : (F →L[ℝ] ℝ) × F ↦ q.1 q.2)
      fun _ _ ↦ isBoundedBilinearMap_apply.contDiff.contDiffAt
  have hsum_int : IntervalIntegrable (fun t ↦ p' t (z t) + p t (z' t)) volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hpair_ac.intervalIntegrable_deriv).congr
      ((ae_restrict_iff' measurableSet_uIoc).mpr (by
        filter_upwards [hp', hz'] with t hpt hzt hmem
        exact ((hpt hmem).clm_apply (hzt hmem)).deriv)))
  simpa only [add_sub_cancel_right] using
    hsum_int.sub (intervalIntegrable_dual_apply_deriv hp.continuousOn hz hz')

private lemma sum_subinterval_sub_eq_partition (ψ : ℝ → ℝ) (s : Fin (k + 2) → ℝ) :
    (∑ j : Fin (k + 1), (ψ (s j.succ) - ψ (s j.castSucc))) =
      ψ (s (Fin.last (k + 1))) - ψ (s 0) := by
  induction k with
  | zero => rw [Fin.sum_univ_one]; rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i : Fin (k + 2) ↦ s i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hprev ⊢
    rw [hprev, Fin.succ_last]; ring

/-- **Coupled adjoint integration-by-parts identity** across a switched partition of `[0, T]`. -/
theorem neg_sum_integral_case2_pairing_deriv_eq {T : ℝ} {s : Fin (k + 2) → ℝ}
    {C : E → ℝ} {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x x_bar x' : ℝ → E}
    {p p' y₁ y₁' : ℝ → (E →L[ℝ] ℝ)} {y₂ y₂' : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)}
    (hs : IsOrderedPartition 0 T s)
    (hx : AbsolutelyContinuousOnInterval x 0 T) (hp : AbsolutelyContinuousOnInterval p 0 T)
    (hx0 : x 0 = x₀) (hp0 : p 0 = p₀)
    (hy₁ : AbsolutelyContinuousOnInterval y₁ 0 T) (hy₂ : AbsolutelyContinuousOnInterval y₂ 0 T)
    (hy₁T : y₁ T = fderiv ℝ C (x_bar T)) (hy₂T : y₂ T = 0)
    (hx' : ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt x (x' t) t)
    (hp' : ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt p (p' t) t)
    (hy₁' : ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt y₁ (y₁' t) t)
    (hy₂' : ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt y₂ (y₂' t) t) :
    -(∑ j : Fin (k + 1), ∫ t in (s j.castSucc)..(s j.succ), ((y₁ t) (x' t) + (y₂ t) (p' t))) =
      (∑ j : Fin (k + 1), ∫ t in (s j.castSucc)..(s j.succ), ((y₁' t) (x t) + (y₂' t) (p t))) +
        y₁ 0 x₀ + y₂ 0 p₀ - fderiv ℝ C (x_bar T) (x T) := by
  have hcell : ∀ j : Fin (k + 1),
      (∫ t in (s j.castSucc)..(s j.succ), ((y₁' t) (x t) + (y₂' t) (p t))) +
        (∫ t in (s j.castSucc)..(s j.succ), ((y₁ t) (x' t) + (y₂ t) (p' t))) =
        (y₁ (s j.succ) (x (s j.succ)) + y₂ (s j.succ) (p (s j.succ))) -
          (y₁ (s j.castSucc) (x (s j.castSucc)) + y₂ (s j.castSucc) (p (s j.castSucc))) := by
    intro j
    have hle := hs.castSucc_le_succ j
    have hsub : uIcc (s j.castSucc) (s j.succ) ⊆ uIcc 0 T := by
      rw [uIcc_of_le hle, uIcc_of_le hs.le_horizon]
      exact Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2
    have hx'_j := ae_uIoc_of_ae_restrict_Icc hle (hx' j)
    have hp'_j := ae_uIoc_of_ae_restrict_Icc hle (hp' j)
    have hy₁'_j := ae_uIoc_of_ae_restrict_Icc hle (hy₁' j)
    have hy₂'_j := ae_uIoc_of_ae_restrict_Icc hle (hy₂' j)
    have hi_y₁x' := intervalIntegrable_dual_apply_deriv (hy₁.mono hsub).continuousOn
      (hx.mono hsub) hx'_j
    have hi_y₂p' := intervalIntegrable_dual_apply_deriv (hy₂.mono hsub).continuousOn
      (hp.mono hsub) hp'_j
    have hi_y₁'x := intervalIntegrable_deriv_dual_apply (hy₁.mono hsub) (hx.mono hsub) hy₁'_j hx'_j
    have hi_y₂'p := intervalIntegrable_deriv_dual_apply (hy₂.mono hsub) (hp.mono hsub) hy₂'_j hp'_j
    have hpair₁ := dual_pairing_sub_eq_integral (hy₁.mono hsub) (hx.mono hsub) hy₁'_j hx'_j
    have hpair₂ := dual_pairing_sub_eq_integral (hy₂.mono hsub) (hp.mono hsub) hy₂'_j hp'_j
    rw [intervalIntegral.integral_add hi_y₁'x hi_y₁x'] at hpair₁
    rw [intervalIntegral.integral_add hi_y₂'p hi_y₂p'] at hpair₂
    rw [intervalIntegral.integral_add hi_y₁'x hi_y₂'p,
      intervalIntegral.integral_add hi_y₁x' hi_y₂p']
    linarith
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hcell j
  rw [Finset.sum_add_distrib,
    sum_subinterval_sub_eq_partition (fun t ↦ y₁ t (x t) + y₂ t (p t)) s,
    hs.zero_eq, hs.last_eq, hx0, hp0, hy₁T, hy₂T, zero_apply] at hsum
  linarith

/-- **Combined boundary-Hamiltonian representation of `fderiv ℝ C (x_bar T) (x T)`:**
combines the coupled defect identity with the switched integration-by-parts identity for any
forward coupled solution `(x, p)` and any generalized costate `(y₁, y₂)` associated with
`(x_bar, p_bar)`. -/
theorem fderiv_cost_terminal_eq_case2_boundary_add_sum_integral {T : ℝ} {s : Fin (k + 2) → ℝ}
    {C : E → ℝ} {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x x_bar : ℝ → E} {p p_bar y₁ : ℝ → (E →L[ℝ] ℝ)}
    {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s) (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p)
    (hy : IsCase2GenCostateSol s C f f_x x_bar p_bar y₁ y₂) :
    fderiv ℝ C (x_bar T) (x T) =
      y₁ 0 x₀ + y₂ 0 p₀ +
        ∑ j : Fin (k + 1), ∫ t in (s j.castSucc)..(s j.succ),
          (generalizedHamiltonian f f_x j (x t) (p t) (y₁ t) (y₂ t) t -
            fderiv ℝ (fun z ↦ generalizedHamiltonian f f_x j z (p_bar t) (y₁ t) (y₂ t) t)
              (x_bar t) (x t) -
            fderiv ℝ (fun q ↦ generalizedHamiltonian f f_x j (x_bar t) q (y₁ t) (y₂ t) t)
              (p_bar t) (p t)) := by
  have hpart := hs.isOrderedPartition
  obtain ⟨hy₁_ac0, hy₂_ac0, hy₁T0, hy₂T0, hy_ae⟩ := isCase2GenCostateSol_iff.mp hy
  have hy₁_ac : AbsolutelyContinuousOnInterval y₁ 0 T := by
    simpa only [hs.zero_eq, hs.last_eq] using hy₁_ac0
  have hy₂_ac : AbsolutelyContinuousOnInterval y₂ 0 T := by
    simpa only [hs.zero_eq, hs.last_eq] using hy₂_ac0
  have hy₁T : y₁ T = fderiv ℝ C (x_bar T) := by simpa only [hs.last_eq] using hy₁T0
  have hy₂T : y₂ T = 0 := by simpa only [hs.last_eq] using hy₂T0
  have hx_ac := hsol.absolutelyContinuousOnInterval_state hpart
  have hp_ac := hsol.absolutelyContinuousOnInterval_costate hpart
  have hx_ae (j : Fin (k + 1)) : ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt x (deriv x t) t := by
    filter_upwards [hsol.ae_hasDerivAt_subinterval j] with t ⟨hdx, _⟩ using hdx.deriv ▸ hdx
  have hp_ae (j : Fin (k + 1)) : ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt p (deriv p t) t := by
    filter_upwards [hsol.ae_hasDerivAt_subinterval j] with t ⟨_, hdp⟩ using hdp.deriv ▸ hdp
  have hy₁_ae (j : Fin (k + 1)) : ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt y₁ (deriv y₁ t) t := by
    filter_upwards [hy_ae j] with t ⟨hd₁, _⟩ using hd₁.deriv ▸ hd₁
  have hy₂_ae (j : Fin (k + 1)) : ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt y₂ (deriv y₂ t) t := by
    filter_upwards [hy_ae j] with t ⟨_, hd₂⟩ using hd₂.deriv ▸ hd₂
  have hdef := sum_integral_case2_deriv_defect_eq_zero hpart hsol y₁ y₂
  have hibp := neg_sum_integral_case2_pairing_deriv_eq hpart hx_ac hp_ac
    (hsol.initial_state_eq hpart) (hsol.initial_costate_eq hpart)
    hy₁_ac hy₂_ac hy₁T hy₂T hx_ae hp_ae hy₁_ae hy₂_ae
  have hcell_merge (j : Fin (k + 1)) :
      (∫ t in (s j.castSucc)..(s j.succ),
          ((y₁ t) (f j (x t) (p t) t - deriv x t) -
            (y₂ t) ((p t).comp (f_x j (x t) (p t) t) + deriv p t))) +
        (∫ t in (s j.castSucc)..(s j.succ), ((y₁ t) (deriv x t) + (y₂ t) (deriv p t))) +
        (∫ t in (s j.castSucc)..(s j.succ), ((deriv y₁ t) (x t) + (deriv y₂ t) (p t))) =
      ∫ t in (s j.castSucc)..(s j.succ),
        (generalizedHamiltonian f f_x j (x t) (p t) (y₁ t) (y₂ t) t -
          fderiv ℝ (fun z ↦ generalizedHamiltonian f f_x j z (p_bar t) (y₁ t) (y₂ t) t)
            (x_bar t) (x t) -
          fderiv ℝ (fun q ↦ generalizedHamiltonian f f_x j (x_bar t) q (y₁ t) (y₂ t) t)
            (p_bar t) (p t)) := by
    have hle := hs.castSucc_le_succ j
    have hsub : uIcc (s j.castSucc) (s j.succ) ⊆ uIcc 0 T := by
      rw [uIcc_of_le hle, uIcc_of_le hpart.le_horizon]
      exact Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2
    have hx'_j := ae_uIoc_of_ae_restrict_Icc hle (hx_ae j)
    have hp'_j := ae_uIoc_of_ae_restrict_Icc hle (hp_ae j)
    have hy₁'_j := ae_uIoc_of_ae_restrict_Icc hle (hy₁_ae j)
    have hy₂'_j := ae_uIoc_of_ae_restrict_Icc hle (hy₂_ae j)
    have hi_def : IntervalIntegrable
        (fun t ↦ (y₁ t) (f j (x t) (p t) t - deriv x t) -
          (y₂ t) ((p t).comp (f_x j (x t) (p t) t) + deriv p t))
        volume (s j.castSucc) (s j.succ) :=
      intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
        (intervalIntegrable_const (c := (0 : ℝ)))).congr
        ((ae_restrict_iff' measurableSet_uIoc).mpr (by
          filter_upwards [ae_uIoc_of_ae_restrict_Icc hle (hsol.ae_hasDerivAt_subinterval j)]
            with t hsol_t hmem
          obtain ⟨hdx, hdp⟩ := hsol_t hmem
          rw [hdx.deriv, hdp.deriv, sub_self, add_neg_cancel, map_zero, map_zero, sub_zero])))
    have hi_pair := (intervalIntegrable_dual_apply_deriv (hy₁_ac.mono hsub).continuousOn
        (hx_ac.mono hsub) hx'_j).add
      (intervalIntegrable_dual_apply_deriv (hy₂_ac.mono hsub).continuousOn
        (hp_ac.mono hsub) hp'_j)
    have hi_d_pair := (intervalIntegrable_deriv_dual_apply (hy₁_ac.mono hsub) (hx_ac.mono hsub)
        hy₁'_j hx'_j).add
      (intervalIntegrable_deriv_dual_apply (hy₂_ac.mono hsub) (hp_ac.mono hsub) hy₂'_j hp'_j)
    rw [← intervalIntegral.integral_add hi_def hi_pair,
      ← intervalIntegral.integral_add (hi_def.add hi_pair) hi_d_pair]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_restrict_Icc hle (hy_ae j)] with t hyt hmem
    obtain ⟨hd₁, hd₂⟩ := hyt hmem
    rw [hd₁.deriv, hd₂.deriv]
    simp only [generalizedHamiltonian_apply, map_sub, map_add, neg_apply]
    ring
  have hsum_merge := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hcell_merge j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdef, zero_add] at hsum_merge
  linarith

end Case2BoundaryAndHamiltonianIdentity

/-! ### Initial-costate objective Fréchet gradient and state-only vanishing -/

section Case2InitialCostateSensitivity

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ} {s : Fin (k + 2) → ℝ} {C : E → ℝ}
  {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
  {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
  {x₀ : E} {p_bar₀ : E →L[ℝ] ℝ} {x_bar : ℝ → E} {p_bar y₁ : ℝ → (E →L[ℝ] ℝ)}
  {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)}

/-- For initial costates `p₀` near `p_bar₀`, `(case2StateTrajectory, case2CostateTrajectory)`
solves the Case 2 coupled IVP on `[0, T]`. -/
theorem eventually_isCase2CoupledSol_initialCostate (hs : IsSwitchSchedule T s)
    (hsol : IsCase2CoupledSol s f f_x x₀ p_bar₀ x_bar p_bar)
    (hreg : HasGeneralizedStateRegularity s f f_x x_bar p_bar) :
    ∀ᶠ p₀ in 𝓝 p_bar₀, IsCase2CoupledSol s f f_x x₀ p₀
      (case2StateTrajectory f f_x x₀ p₀ s) (case2CostateTrajectory f f_x x₀ p₀ s) := by
  have hev := ((continuous_const.prodMk continuous_id).continuousAt (x := p_bar₀)).eventually
    (eventually_isSwitchedIVPSol_switchedTrajectory_initialState hs
      (isCase2CoupledSol_iff.mp hsol) (hreg.hasStateRegularity hs hsol))
  refine hev.mono fun p₀ hp₀ ↦ ?_
  rw [isCase2CoupledSol_iff]
  simp only [case2StateTrajectory_apply, case2CostateTrajectory_apply, Prod.mk.eta]
  exact hp₀

/-- **Canonical Case 2 initial-costate objective Fréchet derivative:**
the Fréchet derivative of `p₀ ↦ C (case2StateTrajectory f f_x x₀ p₀ s T)` at `p_bar₀` equals
`y₂ 0 : (E →L[ℝ] ℝ) →L[ℝ] ℝ`. -/
theorem hasFDerivAt_cost_case2_initialCostate (hs : IsSwitchSchedule T s)
    (hsol : IsCase2CoupledSol s f f_x x₀ p_bar₀ x_bar p_bar)
    (hreg : HasGeneralizedStateRegularity s f f_x x_bar p_bar)
    (hC : DifferentiableAt ℝ C (x_bar T))
    (hy : IsCase2GenCostateSol s C f f_x x_bar p_bar y₁ y₂) :
    HasFDerivAt (fun p₀ ↦ C (case2StateTrajectory f f_x x₀ p₀ s T)) (y₂ 0) p_bar₀ := by
  have hC_prod : DifferentiableAt ℝ (fun q : E × (E →L[ℝ] ℝ) ↦ C q.1) (x_bar T, p_bar T) :=
    hC.comp (x_bar T, p_bar T) differentiableAt_fst
  have hy_c1 := (isCase2GenCostateSol_iff_isCase1CostateSol hs hsol hreg hC).mp hy
  have hd_q := hasFDerivAt_cost_initialState hs (isCase2CoupledSol_iff.mp hsol)
    (hreg.hasStateRegularity hs hsol) hC_prod hy_c1
  have hemb : HasFDerivAt (fun p₀ : E →L[ℝ] ℝ ↦ (x₀, p₀))
      (ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)) p_bar₀ :=
    (hasFDerivAt_const x₀ p_bar₀).prodMk (hasFDerivAt_id p_bar₀)
  have hlin : ((y₁ 0).coprod (y₂ 0)).comp (ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)) = y₂ 0 := by
    ext w; simp
  have hfn : (fun p₀ ↦ C (case2StateTrajectory f f_x x₀ p₀ s T)) =
      (fun q₀ : E × (E →L[ℝ] ℝ) ↦ C (switchedTrajectory (case2CoupledField f f_x) q₀ s T).1) ∘
        fun p₀ : E →L[ℝ] ℝ ↦ (x₀, p₀) := by
    ext p₀; simp only [Function.comp_apply, case2StateTrajectory_apply]
  rw [hfn, ← hlin]
  exact hd_q.comp p_bar₀ hemb

/-- **Linearized terminal-state initial-costate Fréchet derivative:**
`p₀ ↦ fderiv ℝ C (x_bar T) (case2StateTrajectory f f_x x₀ p₀ s T)` also has Fréchet derivative
`y₂ 0` at `p_bar₀`. -/
theorem hasFDerivAt_fderiv_cost_case2_initialCostate (hs : IsSwitchSchedule T s)
    (hsol : IsCase2CoupledSol s f f_x x₀ p_bar₀ x_bar p_bar)
    (hreg : HasGeneralizedStateRegularity s f f_x x_bar p_bar)
    (hy : IsCase2GenCostateSol s C f f_x x_bar p_bar y₁ y₂) :
    HasFDerivAt (fun p₀ ↦ fderiv ℝ C (x_bar T) (case2StateTrajectory f f_x x₀ p₀ s T))
      (y₂ 0) p_bar₀ := by
  let L : E →L[ℝ] ℝ := fderiv ℝ C (x_bar T)
  have hy_L : IsCase2GenCostateSol s (fun z ↦ L z) f f_x x_bar p_bar y₁ y₂ := by
    rw [isCase2GenCostateSol_iff] at hy ⊢
    refine ⟨hy.1, hy.2.1, ?_, hy.2.2.2⟩
    rw [hs.last_eq, L.fderiv]; simpa only [hs.last_eq] using hy.2.2.1
  exact hasFDerivAt_cost_case2_initialCostate hs hsol hreg L.differentiableAt hy_L

/-- **Case 2 initial-costate objective Fréchet derivative along any coupled trajectory family.** -/
theorem hasFDerivAt_cost_case2_initialCostate_of_family
    {x_fam : (E →L[ℝ] ℝ) → ℝ → E} {p_fam : (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s) (hsol : IsCase2CoupledSol s f f_x x₀ p_bar₀ x_bar p_bar)
    (hreg : HasGeneralizedStateRegularity s f f_x x_bar p_bar)
    (hC : DifferentiableAt ℝ C (x_bar T))
    (hy : IsCase2GenCostateSol s C f f_x x_bar p_bar y₁ y₂)
    (hfam : ∀ᶠ p₀ in 𝓝 p_bar₀, IsCase2CoupledSol s f f_x x₀ p₀ (x_fam p₀) (p_fam p₀)) :
    HasFDerivAt (fun p₀ ↦ C (x_fam p₀ T)) (y₂ 0) p_bar₀ := by
  obtain ⟨ρ, L, s_minus, s_plus, hρ, hL, hb, hcd, hlip⟩ :=
    hasStateRegularity_iff.mp (hreg.hasStateRegularity hs hsol)
  obtain ⟨K_lip, _, hK_lip, _, hf_cont, _, _, hf_lip, _⟩ :=
    exists_uniform_tube_bounds hs (isCase2CoupledSol_iff.mp hsol) hρ hL hb hcd hlip
  have hrad : 0 < ρ / Real.exp (K_lip * T) := div_pos hρ (Real.exp_pos _)
  have hev_eq : (fun p₀ ↦ C (x_fam p₀ T)) =ᶠ[𝓝 p_bar₀]
      fun p₀ ↦ C (case2StateTrajectory f f_x x₀ p₀ s T) := by
    filter_upwards [hfam, eventually_isCase2CoupledSol_initialCostate hs hsol hreg,
      Metric.ball_mem_nhds p_bar₀ hrad] with p₀ hfam_sol hcan_sol hp₀_ball
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, lt_div_iff₀' (Real.exp_pos _)] at hp₀_ball
    have hlt_rho : Real.exp (K_lip * T) * ‖(x₀, p_bar₀) - (x₀, p₀)‖ < ρ := by
      rwa [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    obtain ⟨y_p, _, _, _, huniq⟩ := exists_switchedIVPSol_of_tubeLipschitz hs
      (isCase2CoupledSol_iff.mp hsol) hρ hK_lip
      (fun j ↦ (hf_cont j).mono fun _ hq ↦
        mem_stateTube_iff.mpr ⟨hb.subinterval_subset j hq.1, hq.2⟩)
      (fun j t ht ↦ hf_lip j t (hb.subinterval_subset j ht)) hlt_rho.le
    have hT_mem : T ∈ Icc 0 T := ⟨hs.nonneg_horizon, le_rfl⟩
    have heq₁ := huniq hlt_rho (fun t ↦ (x_fam p₀ t, p_fam p₀ t))
      (isCase2CoupledSol_iff.mp hfam_sol) hT_mem
    have heq₂ := huniq hlt_rho
      (fun t ↦ (case2StateTrajectory f f_x x₀ p₀ s t, case2CostateTrajectory f f_x x₀ p₀ s t))
      (isCase2CoupledSol_iff.mp hcan_sol) hT_mem
    exact congrArg C (congrArg Prod.fst (heq₁.trans heq₂.symm))
  exact (hasFDerivAt_cost_case2_initialCostate hs hsol hreg hC hy).congr_of_eventuallyEq hev_eq

/-- Explicit `fderiv ℝ` formula for the Case 2 terminal cost with respect to `p₀`. -/
theorem fderiv_cost_case2_initialCostate (hs : IsSwitchSchedule T s)
    (hsol : IsCase2CoupledSol s f f_x x₀ p_bar₀ x_bar p_bar)
    (hreg : HasGeneralizedStateRegularity s f f_x x_bar p_bar)
    (hC : DifferentiableAt ℝ C (x_bar T))
    (hy : IsCase2GenCostateSol s C f f_x x_bar p_bar y₁ y₂) :
    fderiv ℝ (fun p₀ ↦ C (case2StateTrajectory f f_x x₀ p₀ s T)) p_bar₀ = y₂ 0 :=
  (hasFDerivAt_cost_case2_initialCostate hs hsol hreg hC hy).fderiv

/-- Explicit `fderiv ℝ` formula for the Case 2 terminal cost along any coupled trajectory family. -/
theorem fderiv_cost_case2_initialCostate_of_family
    {x_fam : (E →L[ℝ] ℝ) → ℝ → E} {p_fam : (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s) (hsol : IsCase2CoupledSol s f f_x x₀ p_bar₀ x_bar p_bar)
    (hreg : HasGeneralizedStateRegularity s f f_x x_bar p_bar)
    (hC : DifferentiableAt ℝ C (x_bar T))
    (hy : IsCase2GenCostateSol s C f f_x x_bar p_bar y₁ y₂)
    (hfam : ∀ᶠ p₀ in 𝓝 p_bar₀, IsCase2CoupledSol s f f_x x₀ p₀ (x_fam p₀) (p_fam p₀)) :
    fderiv ℝ (fun p₀ ↦ C (x_fam p₀ T)) p_bar₀ = y₂ 0 :=
  (hasFDerivAt_cost_case2_initialCostate_of_family hs hsol hreg hC hy hfam).fderiv

/-- **Vanishing of the initial-costate `HasFDerivAt` under state-only feedback:**
when `f` and `f_x` do not depend on `p`, `y₂ = 0` on `[0, T]` and the initial-costate objective
gradient vanishes. -/
theorem hasFDerivAt_cost_case2_initialCostate_stateOnly
    {f₀ : Fin (k + 1) → E → ℝ → E} {f₀_x : Fin (k + 1) → E → ℝ → (E →L[ℝ] E)}
    (hs : IsSwitchSchedule T s)
    (hsol : IsCase2CoupledSol s (fun j z _ t ↦ f₀ j z t) (fun j z _ t ↦ f₀_x j z t)
      x₀ p_bar₀ x_bar p_bar)
    (hreg : HasGeneralizedStateRegularity s (fun j z _ t ↦ f₀ j z t)
      (fun j z _ t ↦ f₀_x j z t) x_bar p_bar)
    (hC : DifferentiableAt ℝ C (x_bar T)) :
    HasFDerivAt (fun p₀ ↦ C (case2StateTrajectory (fun j z _ t ↦ f₀ j z t)
      (fun j z _ t ↦ f₀_x j z t) x₀ p₀ s T)) (0 : (E →L[ℝ] ℝ) →L[ℝ] ℝ) p_bar₀ := by
  obtain ⟨y₁, y₂, hy, _⟩ := exists_case2GenCostateSol C hs hsol hreg hC
  have hy₂0 : y₂ 0 = 0 :=
    eq_zero_of_isCase2GenCostateSol_stateOnly hs hsol hreg hy 0 ⟨le_rfl, hs.nonneg_horizon⟩
  exact hy₂0 ▸ hasFDerivAt_cost_case2_initialCostate hs hsol hreg hC hy

/-- **Vanishing of `fderiv ℝ` with respect to `p₀` under state-only feedback.** -/
theorem fderiv_cost_case2_initialCostate_eq_zero_stateOnly
    {f₀ : Fin (k + 1) → E → ℝ → E} {f₀_x : Fin (k + 1) → E → ℝ → (E →L[ℝ] E)}
    (hs : IsSwitchSchedule T s)
    (hsol : IsCase2CoupledSol s (fun j z _ t ↦ f₀ j z t) (fun j z _ t ↦ f₀_x j z t)
      x₀ p_bar₀ x_bar p_bar)
    (hreg : HasGeneralizedStateRegularity s (fun j z _ t ↦ f₀ j z t)
      (fun j z _ t ↦ f₀_x j z t) x_bar p_bar)
    (hC : DifferentiableAt ℝ C (x_bar T)) :
    fderiv ℝ (fun p₀ ↦ C (case2StateTrajectory (fun j z _ t ↦ f₀ j z t)
      (fun j z _ t ↦ f₀_x j z t) x₀ p₀ s T)) p_bar₀ = 0 :=
  (hasFDerivAt_cost_case2_initialCostate_stateOnly hs hsol hreg hC).fderiv

end Case2InitialCostateSensitivity

/-! ### Two-dimensional costate-feedback non-vacuity witness -/

section Witnesses

private abbrev WitnessSpace : Type := EuclideanSpace ℝ (Fin 2)

/-- Explicit two-dimensional (`EuclideanSpace ℝ (Fin 2)`) Case 2 problem with costate-dependent
feedback satisfying all regularity and generalized-costate hypotheses jointly and exhibiting a
nonzero initial-costate objective gradient `fderiv ℝ (...) p_bar₀ ≠ 0`. -/
theorem witness_case2_initialCostate_sensitivity_twoDim :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let s : Fin 2 → ℝ := uniformSwitchSchedule 0 1
    let C : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let f : Fin 1 → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ p _ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p e₀ else 0)
    let f_x : Fin 1 → EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) → ℝ →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun _ _ _ _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := e₁
    let p_bar₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let x_bar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e₁ + t • e₀
    let p_bar : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun _ ↦ p_bar₀
    let y₁ : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun _ ↦ p_bar₀
    let y₂ : ℝ → ((EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ) :=
      fun t ↦ (1 - t) • ContinuousLinearMap.apply ℝ ℝ e₀
    IsSwitchSchedule 1 s ∧ IsCase2CoupledSol s f f_x x₀ p_bar₀ x_bar p_bar ∧
      HasGeneralizedStateRegularity s f f_x x_bar p_bar ∧ DifferentiableAt ℝ C (x_bar 1) ∧
      IsCase2GenCostateSol s C f f_x x_bar p_bar y₁ y₂ ∧
      fderiv ℝ (fun p₀ ↦ C (case2StateTrajectory f f_x x₀ p₀ s 1)) p_bar₀ ≠ 0 := by
  intro e₀ e₁ s C f f_x x₀ p_bar₀ x_bar p_bar y₁ y₂
  have hs : IsSwitchSchedule 1 s := isSwitchSchedule_uniformSwitchSchedule zero_lt_one
  let eval₀ : (WitnessSpace →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e₀
  let lin_f : (WitnessSpace →L[ℝ] ℝ) →L[ℝ] WitnessSpace := eval₀.smulRight e₀
  have hf_eq (j : Fin 1) (x : WitnessSpace) (p : WitnessSpace →L[ℝ] ℝ) (t : ℝ) :
      f j x p t = lin_f p := by
    ext i; fin_cases i <;> simp [f, lin_f, eval₀, e₀]
  have hp_e₀ : p_bar₀ e₀ = 1 := by simp [p_bar₀, e₀]
  have hlin_pbar : lin_f p_bar₀ = e₀ := by simp [lin_f, eval₀, hp_e₀]
  have hsol : IsCase2CoupledSol s f f_x x₀ p_bar₀ x_bar p_bar := by
    rw [isCase2CoupledSol_iff, isSwitchedIVPSol_iff]
    let L_x : ℝ →L[ℝ] WitnessSpace := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
    have hx_ac : AbsolutelyContinuousOnInterval x_bar (s 0) (s (Fin.last 1)) := by
      change AbsolutelyContinuousOnInterval (fun t ↦ e₁ + L_x t) (s 0) (s (Fin.last 1))
      exact ((LipschitzWith.const e₁).add L_x.lipschitzWith
        ).lipschitzOnWith.absolutelyContinuousOnInterval
    have hp_ac : AbsolutelyContinuousOnInterval p_bar (s 0) (s (Fin.last 1)) :=
      (LipschitzWith.const p_bar₀).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨hx_ac.prodMk hp_ac, by rw [hs.zero_eq]; simp [x_bar, p_bar, x₀],
      fun j ↦ Eventually.of_forall fun t ↦ ?_⟩
    have hdx : HasDerivAt x_bar e₀ t :=
      ((hasDerivAt_const t e₁).fun_add ((hasDerivAt_id t).smul_const e₀)).congr_deriv (by simp)
    have hval : case2CoupledField f f_x j (x_bar t, p_bar t) t = (e₀, 0) := by
      rw [case2CoupledField_apply, hf_eq j (x_bar t) (p_bar t) t]; simp [p_bar, f_x, hlin_pbar]
    exact hval ▸ hdx.prodMk (hasDerivAt_const t p_bar₀)
  have hreg : HasGeneralizedStateRegularity s f f_x x_bar p_bar := by
    let π_p : ((WitnessSpace × (WitnessSpace →L[ℝ] ℝ)) × ℝ) →L[ℝ] (WitnessSpace →L[ℝ] ℝ) :=
      (ContinuousLinearMap.snd ℝ WitnessSpace (WitnessSpace →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.fst ℝ (WitnessSpace × (WitnessSpace →L[ℝ] ℝ)) ℝ)
    let L_tot : ((WitnessSpace × (WitnessSpace →L[ℝ] ℝ)) × ℝ) →L[ℝ]
        WitnessSpace × (WitnessSpace →L[ℝ] WitnessSpace) := (lin_f.comp π_p).prod 0
    let L_xp : (WitnessSpace × (WitnessSpace →L[ℝ] ℝ)) →L[ℝ]
        WitnessSpace × (WitnessSpace →L[ℝ] WitnessSpace) :=
      (lin_f.comp (ContinuousLinearMap.snd ℝ WitnessSpace (WitnessSpace →L[ℝ] ℝ))).prod 0
    refine hasGeneralizedStateRegularity_of_contDiff hs zero_lt_one le_rfl
      (fun j q _ ↦ ?_) (fun j t _ ↦ ?_)
    · rw [show (fun z : (WitnessSpace × (WitnessSpace →L[ℝ] ℝ)) × ℝ ↦
        (f j z.1.1 z.1.2 z.2, f_x j z.1.1 z.1.2 z.2)) = L_tot from
          funext fun z ↦ Prod.ext (hf_eq j z.1.1 z.1.2 z.2) rfl]
      exact L_tot.contDiff.contDiffAt
    · have hfn : (fun χ : WitnessSpace × (WitnessSpace →L[ℝ] ℝ) ↦
          fderiv ℝ (fun z : WitnessSpace × (WitnessSpace →L[ℝ] ℝ) ↦
            (f j z.1 z.2 t, f_x j z.1 z.2 t)) χ) = fun _ ↦ L_xp := funext fun χ ↦ by
        rw [show (fun z : WitnessSpace × (WitnessSpace →L[ℝ] ℝ) ↦
          (f j z.1 z.2 t, f_x j z.1 z.2 t)) = L_xp from
            funext fun w ↦ Prod.ext (hf_eq j w.1 w.2 t) rfl, L_xp.fderiv]
      rw [hfn]; exact ((LipschitzWith.const L_xp).weaken (by simp)).lipschitzOnWith
  have hC_eq : C = (p_bar₀ : WitnessSpace → ℝ) := rfl
  have hC : DifferentiableAt ℝ C (x_bar 1) := hC_eq ▸ p_bar₀.differentiableAt
  have hy : IsCase2GenCostateSol s C f f_x x_bar p_bar y₁ y₂ := by
    rw [isCase2GenCostateSol_iff, hs.zero_eq, hs.last_eq]
    let L_y₂ : ℝ →L[ℝ] ((WitnessSpace →L[ℝ] ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight eval₀
    have hy₁_ac : AbsolutelyContinuousOnInterval y₁ 0 1 :=
      (LipschitzWith.const p_bar₀).lipschitzOnWith.absolutelyContinuousOnInterval
    have hy₂_ac : AbsolutelyContinuousOnInterval y₂ 0 1 := by
      change AbsolutelyContinuousOnInterval (fun t ↦ L_y₂ (1 - t)) 0 1
      exact (L_y₂.lipschitzWith.comp
        ((LipschitzWith.const (1 : ℝ)).sub LipschitzWith.id)
        ).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨hy₁_ac, hy₂_ac, by rw [hC_eq, p_bar₀.fderiv], by simp [y₂],
      fun j ↦ Eventually.of_forall fun t ↦ ⟨?_, ?_⟩⟩
    · have hHz : (fun z ↦ generalizedHamiltonian f f_x j z (p_bar t) (y₁ t) (y₂ t) t) =
          fun _ ↦ (1 : ℝ) := by
        ext z; rw [generalizedHamiltonian_apply, hf_eq j z (p_bar t) t]
        simp [f_x, p_bar, y₁, lin_f, eval₀, hp_e₀]
      rw [hHz, fderiv_const_apply, neg_zero]; exact hasDerivAt_const t p_bar₀
    · have hHq : (fun q ↦ generalizedHamiltonian f f_x j (x_bar t) q (y₁ t) (y₂ t) t) =
          eval₀ := by
        ext q; rw [generalizedHamiltonian_apply, hf_eq j (x_bar t) q t]
        simp [f_x, y₁, lin_f, eval₀, hp_e₀]
      rw [hHq, eval₀.fderiv]
      exact (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const
        eval₀).congr_deriv (by simp)
  refine ⟨hs, hsol, hreg, hC, hy, ?_⟩
  rw [fderiv_cost_case2_initialCostate hs hsol hreg hC hy]
  intro hzero
  have heval := DFunLike.congr_fun hzero p_bar₀
  simp only [y₂, sub_zero, one_smul, ContinuousLinearMap.apply_apply, zero_apply, hp_e₀,
    one_ne_zero] at heval

end Witnesses

end Papers.arxiv_2011_10022
