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

public import Papers.arxiv_2009_10262.SingleBarrierControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Compartment Safety-Critical Control and Epidemiological Applications

Formalizes Section III-C of Molnár, Singletary, Orosz, and Ames (`arXiv:2009.10262v2`):
the uniform negative control-gain sign assumption (**Assumption 1**), the combined analytical
controller (**Proposition 3**, Eq. (25)), its equivalence to the ReLU-of-minima quadratic program
solution (Eqs. (26)–(28)), simultaneous forward invariance across arbitrary sets of multiplicative
and outlet compartments, and concrete safety theorems for the SIR controller $A_I$ (Eq. (14))
and the combined SIHRD hospitalization-and-death controller $A_{HD} = \max\{A_H, A_D\}$.

## Main declarations

* `Papers.arxiv_2009_10262.SameNegativeSignCondition`: uniform negative sign condition on
  $g_i(w)$ ($i \in \mathcal{I}$) and $L_g q_j(w)$ ($j \in \mathcal{J}$) (**Assumption 1**).
* `Papers.arxiv_2009_10262.combinedSafeSet`: simultaneous 0-superlevel safe set across
  multiplicative compartments $\mathcal{I}$ and outlet compartments $\mathcal{J}$.
* `Papers.arxiv_2009_10262.controllerCombined`: combined safety-critical controller taking
  the maximum of individual controllers (**Proposition 3**).
* `Papers.arxiv_2009_10262.controllerCombined_min_norm`,
  `Papers.arxiv_2009_10262.combined_compartments_safe`: minimum-norm optimality and
  simultaneous forward invariance (**Proposition 3**).
* `Papers.arxiv_2009_10262.sir_infected_safe`, `Papers.arxiv_2009_10262.sihrdControllerHD`,
  `Papers.arxiv_2009_10262.sihrd_hospitalized_and_deceased_safe`: concrete SIR and SIHRD
  closed-loop safety theorems.

## Source correspondence

* `arXiv:2009.10262v2` (`lcss_acc.tex`), Section III-C: Assumption 1, Proposition 3
  (Eqs. (25)–(28)), and SIHRD combined controller $A_{HD}(x) = \max\{A_H(x), A_D(x)\}$.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2009_10262

/-! ## 1. Auxiliary Finite-Maximum Lemmas on `ℝ` -/

private lemma le_finset_fold_max_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_max_of_le_right ih

private lemma apply_le_finset_fold_max_zero {ι : Type*} {s : Finset ι}
    (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih hi')

private lemma finset_fold_max_zero_le_iff {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (y : ℝ) :
    s.fold max 0 f ≤ y ↔ 0 ≤ y ∧ ∀ i ∈ s, f i ≤ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.fold_insert ha, max_le_iff, ih, Finset.forall_mem_insert]
      tauto

private lemma real_sign_eq_neg_one_iff {y : ℝ} : Real.sign y = -1 ↔ y < 0 := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg, hneg]
  · simp
  · simp only [Real.sign_of_pos hpos, not_lt.mpr hpos.le, iff_false]
    norm_num

/-! ## 2. Assumption 1 and Combined Safe Set -/

section Combined

variable {n m : ℕ}

/-- **Assumption 1**: at state `w`, every selected multiplicative control gain `g_i(w)` (`i ∈ I`)
and every selected outlet Lie derivative `L_g q_j(w)` (`j ∈ J`) has negative sign (`-1`). -/
def SameNegativeSignCondition (sys : CompartmentalSystem n m)
    (I : Finset (Fin n)) (J : Finset (Fin m)) (w : Fin n → ℝ) : Prop :=
  (∀ i ∈ I, Real.sign (sys.g w i) = -1) ∧
    (∀ j ∈ J, Real.sign (lieDeriv (fun y ↦ sys.q y j) sys.g w) = -1)

theorem sameNegativeSignCondition_def (sys : CompartmentalSystem n m)
    (I : Finset (Fin n)) (J : Finset (Fin m)) (w : Fin n → ℝ) :
    SameNegativeSignCondition sys I J w =
      ((∀ i ∈ I, Real.sign (sys.g w i) = -1) ∧
        (∀ j ∈ J, Real.sign (lieDeriv (fun y ↦ sys.q y j) sys.g w) = -1)) := rfl

/-- `SameNegativeSignCondition` is equivalent to strict negativity of `g_i(w)` for all `i ∈ I`
and `L_g q_j(w)` for all `j ∈ J`. -/
theorem sameNegativeSignCondition_iff_neg {sys : CompartmentalSystem n m}
    {I : Finset (Fin n)} {J : Finset (Fin m)} {w : Fin n → ℝ} :
    SameNegativeSignCondition sys I J w ↔
      (∀ i ∈ I, sys.g w i < 0) ∧
        (∀ j ∈ J, lieDeriv (fun y ↦ sys.q y j) sys.g w < 0) := by
  simp only [SameNegativeSignCondition, real_sign_eq_neg_one_iff]

/-- Joint safe set requiring `w_i ≤ Cm i` for all `i ∈ I` and `z_j ≤ Co j` for all `j ∈ J`. -/
def combinedSafeSet (I : Finset (Fin n)) (J : Finset (Fin m))
    (Cm : Fin n → ℝ) (Co : Fin m → ℝ) : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
  {x | (∀ i ∈ I, x ∈ safeSet (multiplicativeBarrier i (Cm i))) ∧
    (∀ j ∈ J, x ∈ safeSet (outletBarrier j (Co j)))}

theorem combinedSafeSet_def (I : Finset (Fin n)) (J : Finset (Fin m))
    (Cm : Fin n → ℝ) (Co : Fin m → ℝ) :
    combinedSafeSet I J Cm Co =
      {x | (∀ i ∈ I, x ∈ safeSet (multiplicativeBarrier i (Cm i))) ∧
        (∀ j ∈ J, x ∈ safeSet (outletBarrier j (Co j)))} := rfl

@[simp]
theorem mem_combinedSafeSet_iff {I : Finset (Fin n)} {J : Finset (Fin m)}
    {Cm : Fin n → ℝ} {Co : Fin m → ℝ} {x : (Fin n → ℝ) × (Fin m → ℝ)} :
    x ∈ combinedSafeSet I J Cm Co ↔
      (∀ i ∈ I, x ∈ safeSet (multiplicativeBarrier i (Cm i))) ∧
        (∀ j ∈ J, x ∈ safeSet (outletBarrier j (Co j))) := Iff.rfl

/-! ## 3. Proposition 3: Combined Safety-Critical Controller -/

/-- Combined safety-critical active intervention controller (Eq. (25)) taking the maximum of the
individual multiplicative controllers `A_i(x)` (`i ∈ I`) and outlet controllers `A_j(x)`
(`j ∈ J`). -/
noncomputable def controllerCombined (sys : CompartmentalSystem n m)
    (I : Finset (Fin n)) (J : Finset (Fin m))
    (Cm : Fin n → ℝ) (Co : Fin m → ℝ)
    (αm : Fin n → ℝ) (αo αe : Fin m → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  max (I.fold max 0 fun i ↦ controllerMulti sys i (Cm i) (αm i) x)
    (J.fold max 0 fun j ↦ controllerOutlet sys j (Co j) (αo j) (αe j) x)

theorem controllerCombined_def (sys : CompartmentalSystem n m)
    (I : Finset (Fin n)) (J : Finset (Fin m))
    (Cm : Fin n → ℝ) (Co : Fin m → ℝ)
    (αm : Fin n → ℝ) (αo αe : Fin m → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    controllerCombined sys I J Cm Co αm αo αe x =
      max (I.fold max 0 fun i ↦ controllerMulti sys i (Cm i) (αm i) x)
        (J.fold max 0 fun j ↦ controllerOutlet sys j (Co j) (αo j) (αe j) x) := rfl

/-- `controllerCombined` is always nonnegative. -/
theorem controllerCombined_nonneg (sys : CompartmentalSystem n m)
    (I : Finset (Fin n)) (J : Finset (Fin m))
    (Cm : Fin n → ℝ) (Co : Fin m → ℝ)
    (αm : Fin n → ℝ) (αo αe : Fin m → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    0 ≤ controllerCombined sys I J Cm Co αm αo αe x :=
  le_max_of_le_left (le_finset_fold_max_zero I _)

/-- Each individual multiplicative controller `A_i(x)` (`i ∈ I`) is bounded above by
`controllerCombined`. -/
theorem controllerMulti_le_controllerCombined (sys : CompartmentalSystem n m)
    {I : Finset (Fin n)} (J : Finset (Fin m))
    (Cm : Fin n → ℝ) (Co : Fin m → ℝ)
    (αm : Fin n → ℝ) (αo αe : Fin m → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) {i : Fin n} (hi : i ∈ I) :
    controllerMulti sys i (Cm i) (αm i) x ≤ controllerCombined sys I J Cm Co αm αo αe x :=
  le_max_of_le_left
    (apply_le_finset_fold_max_zero (fun k ↦ controllerMulti sys k (Cm k) (αm k) x) hi)

/-- Each individual outlet controller `A_j(x)` (`j ∈ J`) is bounded above by
`controllerCombined`. -/
theorem controllerOutlet_le_controllerCombined (sys : CompartmentalSystem n m)
    (I : Finset (Fin n)) {J : Finset (Fin m)}
    (Cm : Fin n → ℝ) (Co : Fin m → ℝ)
    (αm : Fin n → ℝ) (αo αe : Fin m → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) {j : Fin m} (hj : j ∈ J) :
    controllerOutlet sys j (Co j) (αo j) (αe j) x ≤
      controllerCombined sys I J Cm Co αm αo αe x :=
  le_max_of_le_right
    (apply_le_finset_fold_max_zero (fun k ↦ controllerOutlet sys k (Co k) (αo k) (αe k) x) hj)

/-- Under Assumption 1 (`SameNegativeSignCondition`), `controllerCombined` simultaneously
satisfies every multiplicative safety inequality (Eq. (11)) and every extended outlet safety
inequality (Eq. (20)). -/
theorem controllerCombined_safetyConditions (sys : CompartmentalSystem n m)
    {I : Finset (Fin n)} {J : Finset (Fin m)}
    (Cm : Fin n → ℝ) (Co : Fin m → ℝ)
    (αm : Fin n → ℝ) (αo αe : Fin m → ℝ)
    {x : (Fin n → ℝ) × (Fin m → ℝ)} (hsign : SameNegativeSignCondition sys I J x.1) :
    (∀ i ∈ I, 0 ≤ -phiMulti sys i (Cm i) (αm i) x.1 -
      sys.g x.1 i * controllerCombined sys I J Cm Co αm αo αe x) ∧
    (∀ j ∈ J, 0 ≤ -phiOutlet sys j (Co j) (αo j) (αe j) x -
      lieDeriv (fun y ↦ sys.q y j) sys.g x.1 * controllerCombined sys I J Cm Co αm αo αe x) := by
  obtain ⟨hg_neg, hLg_neg⟩ := sameNegativeSignCondition_iff_neg.mp hsign
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hgi : sys.g x.1 i < 0 := hg_neg i hi
    have h1 := controllerMulti_safetyCondition sys i (Cm i) (αm i) hgi.ne
    have hle := controllerMulti_le_controllerCombined sys J Cm Co αm αo αe x hi
    nlinarith
  · have hLgj : lieDeriv (fun y ↦ sys.q y j) sys.g x.1 < 0 := hLg_neg j hj
    have h1 := controllerOutlet_safetyCondition sys j (Co j) (αo j) (αe j) hLgj.ne
    have hle := controllerOutlet_le_controllerCombined sys I Cm Co αm αo αe x hj
    nlinarith

/-- Under Assumption 1 (`SameNegativeSignCondition`), `controllerCombined` solves the
multi-constraint minimum-norm quadratic program (Eq. (27)): any input `u : ℝ` satisfying all
individual safety conditions has squared norm at least `(controllerCombined ...) ^ 2`. -/
theorem controllerCombined_min_norm (sys : CompartmentalSystem n m)
    {I : Finset (Fin n)} {J : Finset (Fin m)}
    (Cm : Fin n → ℝ) (Co : Fin m → ℝ)
    (αm : Fin n → ℝ) (αo αe : Fin m → ℝ)
    {x : (Fin n → ℝ) × (Fin m → ℝ)} (hsign : SameNegativeSignCondition sys I J x.1) {u : ℝ}
    (hum : ∀ i ∈ I, 0 ≤ -phiMulti sys i (Cm i) (αm i) x.1 - sys.g x.1 i * u)
    (huo : ∀ j ∈ J, 0 ≤ -phiOutlet sys j (Co j) (αo j) (αe j) x -
      lieDeriv (fun y ↦ sys.q y j) sys.g x.1 * u) :
    (controllerCombined sys I J Cm Co αm αo αe x) ^ 2 ≤ u ^ 2 := by
  obtain ⟨hg_neg, hLg_neg⟩ := sameNegativeSignCondition_iff_neg.mp hsign
  have hnonneg : 0 ≤ controllerCombined sys I J Cm Co αm αo αe x :=
    controllerCombined_nonneg sys I J Cm Co αm αo αe x
  rcases le_or_gt 0 u with hu_nonneg | hu_neg
  · have hle_u : controllerCombined sys I J Cm Co αm αo αe x ≤ u := by
      rw [controllerCombined_def, max_le_iff, finset_fold_max_zero_le_iff,
        finset_fold_max_zero_le_iff]
      refine ⟨⟨hu_nonneg, fun i hi ↦ ?_⟩, ⟨hu_nonneg, fun j hj ↦ ?_⟩⟩
      · have hgi : sys.g x.1 i < 0 := hg_neg i hi
        have hAi := controllerMulti_min_norm sys i (Cm i) (αm i) hgi.ne (hum i hi)
        have hAi_nonneg : 0 ≤ controllerMulti sys i (Cm i) (αm i) x := by
          rw [controllerMulti_apply, minNormBarrierController_def, Real.sign_of_neg hgi]
          simp only [neg_neg, one_mul]
          exact relu_nonneg _
        nlinarith
      · have hLgj : lieDeriv (fun y ↦ sys.q y j) sys.g x.1 < 0 := hLg_neg j hj
        have hAj := controllerOutlet_min_norm sys j (Co j) (αo j) (αe j) hLgj.ne (huo j hj)
        have hAj_nonneg : 0 ≤ controllerOutlet sys j (Co j) (αo j) (αe j) x := by
          rw [controllerOutlet_apply, minNormBarrierController_def, Real.sign_of_neg hLgj]
          simp only [neg_neg, one_mul]
          exact relu_nonneg _
        nlinarith
    nlinarith
  · have hzero : controllerCombined sys I J Cm Co αm αo αe x = 0 := by
      apply le_antisymm _ hnonneg
      rw [controllerCombined_def, max_le_iff, finset_fold_max_zero_le_iff,
        finset_fold_max_zero_le_iff]
      refine ⟨⟨le_rfl, fun i hi ↦ ?_⟩, ⟨le_rfl, fun j hj ↦ ?_⟩⟩
      · have hgi : sys.g x.1 i < 0 := hg_neg i hi
        have hphi : 0 ≤ -phiMulti sys i (Cm i) (αm i) x.1 := by nlinarith [hum i hi]
        rw [controllerMulti_eq_piecewise sys i (Cm i) (αm i) hgi.ne]
        split_ifs
        rfl
      · have hLgj : lieDeriv (fun y ↦ sys.q y j) sys.g x.1 < 0 := hLg_neg j hj
        have hphi : 0 ≤ -phiOutlet sys j (Co j) (αo j) (αe j) x := by nlinarith [huo j hj]
        rw [controllerOutlet_eq_piecewise sys j (Co j) (αo j) (αe j) hLgj.ne]
        split_ifs
        rfl
    rw [hzero]
    nlinarith

private lemma hasDerivWithinAt_fst_coord_c
    {v : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ))}
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ (x τ).1 i) ((v (x s)).1 i) (Ici s) s :=
  (((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
    ((hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)))

private lemma hasDerivWithinAt_fst_vec_c
    {v : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ))}
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ (x τ).1) (v (x s)).1 (Ici s) s :=
  (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
    ((hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs))

private lemma hasDerivWithinAt_snd_vec_c
    {v : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ))}
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ (x τ).2) (v (x s)).2 (Ici s) s :=
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
    ((hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs))

private lemma hasDerivWithinAt_snd_coord_c
    {v : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ))}
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) (j : Fin m) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ (x τ).2 j) ((v (x s)).2 j) (Ici s) s :=
  (((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
    ((hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)))

/-- **Proposition 3** (Eq. (25)): Under Assumption 1 (`SameNegativeSignCondition sys I J x.1`
on `Ω`), differentiability of `q_j` and `r_j` on `Ω` (`j ∈ J`), and initial conditions
`x₀ ∈ combinedSafeSet I J Cm Co` with `0 ≤ extendedBarrier sys j (Co j) (αo j) x₀` for all
`j ∈ J`, the combined controller `controllerCombined` renders `combinedSafeSet I J Cm Co` forward
invariant along every global forward ODE solution in `Ω`. -/
theorem combined_compartments_safe (sys : CompartmentalSystem n m)
    (I : Finset (Fin n)) (J : Finset (Fin m))
    (Cm : Fin n → ℝ) (Co : Fin m → ℝ)
    (αm : Fin n → ℝ) (αo αe : Fin m → ℝ)
    (Ω : Set ((Fin n → ℝ) × (Fin m → ℝ)))
    (hsign : ∀ x ∈ Ω, SameNegativeSignCondition sys I J x.1)
    (hreg : ∀ x ∈ Ω, ∀ j ∈ J,
      DifferentiableAt ℝ (fun w ↦ sys.q w j) x.1 ∧
      DifferentiableAt ℝ (fun z ↦ sys.r z j) x.2)
    {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    (hx₀_safe : x₀ ∈ combinedSafeSet I J Cm Co)
    (hx₀_ext : ∀ j ∈ J, 0 ≤ extendedBarrier sys j (Co j) (αo j) x₀)
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol
      (sys.closedLoopField (controllerCombined sys I J Cm Co αm αo αe)) Ω x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ combinedSafeSet I J Cm Co := by
  let A := controllerCombined sys I J Cm Co αm αo αe
  let v := sys.closedLoopField A
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · let V : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun y ↦ -multiplicativeBarrier i (Cm i) y
    have hV_cont : ContinuousOn (V ∘ x) (Ici 0) :=
      ((continuous_const.sub ((continuous_apply i).comp continuous_fst)).neg).comp_continuousOn
        hx.continuousOn
    have hV_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (V ∘ x) (((v (x s)).1 i)) (Ici s) s := by
      intro s hs
      simpa only [Function.comp_def, V, multiplicativeBarrier_apply, neg_sub] using
        (hasDerivWithinAt_fst_coord_c hx i hs).sub_const (Cm i)
    have hV_le : ∀ s, 0 ≤ s → ((v (x s)).1 i) ≤ -αm i * V (x s) := by
      intro s hs
      have hsafe := (controllerCombined_safetyConditions sys Cm Co αm αo αe
        (hsign (x s) (hx.mem_domain hs))).1 i hi
      rw [CompartmentalSystem.closedLoopField_fst]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, phiMulti_apply, V,
        multiplicativeBarrier_apply] at hsafe ⊢
      linarith
    have hdecay := (ODE.barrier_le_mul_exp_of_hasDerivWithinAt hV_cont hV_deriv hV_le ht).1
    have hx₀_nonpos : V (x 0) ≤ 0 := by
      rw [hx.apply_zero]
      have h0 := hx₀_safe.1 i hi
      simp only [V, multiplicativeBarrier_apply, mem_safeSet_iff] at h0 ⊢
      linarith
    have hxt_nonpos : V (x t) ≤ 0 :=
      hdecay.trans (mul_nonpos_of_nonpos_of_nonneg hx₀_nonpos (Real.exp_pos _).le)
    simp only [V, multiplicativeBarrier_apply, mem_safeSet_iff] at hxt_nonpos ⊢
    linarith
  · let he := extendedBarrier sys j (Co j) (αo j)
    let Ve : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun y ↦ -he y
    let de : ℝ → ℝ := fun s ↦
      (lieDeriv (fun w ↦ sys.q w j) sys.f (x s).1 +
        A (x s) * lieDeriv (fun w ↦ sys.q w j) sys.g (x s).1) +
      lieDeriv (fun z ↦ sys.r z j) (fun z ↦ sys.q (x s).1 + sys.r z) (x s).2 +
      αo j * (sys.q (x s).1 j + sys.r (x s).2 j)
    have hVe_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (Ve ∘ x) (de s) (Ici s) s := by
      intro s hs
      obtain ⟨hq_diff, hr_diff⟩ := hreg (x s) (hx.mem_domain hs) j hj
      have hq_t : HasDerivWithinAt (fun τ ↦ sys.q (x τ).1 j)
          (lieDeriv (fun w ↦ sys.q w j) sys.f (x s).1 +
            A (x s) * lieDeriv (fun w ↦ sys.q w j) sys.g (x s).1) (Ici s) s := by
        have hcomp := hq_diff.hasFDerivAt.comp_hasDerivWithinAt s (hasDerivWithinAt_fst_vec_c hx hs)
        have hlin : fderiv ℝ (fun w ↦ sys.q w j) (x s).1 ((v (x s)).1) =
            lieDeriv (fun w ↦ sys.q w j) sys.f (x s).1 +
              A (x s) * lieDeriv (fun w ↦ sys.q w j) sys.g (x s).1 := by
          simp only [v, CompartmentalSystem.closedLoopField_fst, map_add, map_smul, smul_eq_mul,
            lieDeriv_apply]
        rwa [hlin] at hcomp
      have hr_t : HasDerivWithinAt (fun τ ↦ sys.r (x τ).2 j)
          (lieDeriv (fun z ↦ sys.r z j) (fun z ↦ sys.q (x s).1 + sys.r z) (x s).2) (Ici s) s := by
        have hcomp := hr_diff.hasFDerivAt.comp_hasDerivWithinAt s (hasDerivWithinAt_snd_vec_c hx hs)
        simpa only [Function.comp_def, v, CompartmentalSystem.closedLoopField_snd,
          lieDeriv_apply] using hcomp
      have hz_t : HasDerivWithinAt (fun τ ↦ -(αo j * (Co j - (x τ).2 j)))
          (αo j * (sys.q (x s).1 j + sys.r (x s).2 j)) (Ici s) s := by
        have h1 := ((hasDerivWithinAt_snd_coord_c hx j hs).const_sub (Co j)).const_mul (αo j)
        convert h1.neg using 1
        simp only [CompartmentalSystem.closedLoopField_snd, Pi.add_apply]
        ring
      convert (hq_t.add hr_t).add hz_t using 1
      ext τ
      simp only [Function.comp_def, Pi.add_apply, Ve, he, extendedBarrier_apply]
      ring
    have hVe_cont : ContinuousOn (Ve ∘ x) (Ici 0) := by
      intro s hs
      obtain ⟨hq_diff, hr_diff⟩ := hreg (x s) (hx.mem_domain hs) j hj
      have hq_c : ContinuousAt (fun y : (Fin n → ℝ) × (Fin m → ℝ) ↦ sys.q y.1 j) (x s) :=
        hq_diff.continuousAt.comp continuous_fst.continuousAt
      have hr_c : ContinuousAt (fun y : (Fin n → ℝ) × (Fin m → ℝ) ↦ sys.r y.2 j) (x s) :=
        hr_diff.continuousAt.comp continuous_snd.continuousAt
      have hz_c : ContinuousAt (fun y : (Fin n → ℝ) × (Fin m → ℝ) ↦ y.2 j) (x s) :=
        (continuous_apply j).continuousAt.comp continuous_snd.continuousAt
      have hVe_at : ContinuousAt Ve (x s) :=
        ((hq_c.add hr_c).neg.add (continuousAt_const.mul (continuousAt_const.sub hz_c))).neg
      exact hVe_at.comp_continuousWithinAt (hx.continuousOn s hs)
    have hVe_le : ∀ s, 0 ≤ s → de s ≤ -αe j * Ve (x s) := by
      intro s hs
      have hsafe := (controllerCombined_safetyConditions sys Cm Co αm αo αe
        (hsign (x s) (hx.mem_domain hs))).2 j hj
      simp only [de, Ve, he, extendedBarrier_apply, phiOutlet_apply, A] at hsafe ⊢
      linarith
    have he_nonneg : ∀ s, 0 ≤ s → 0 ≤ extendedBarrier sys j (Co j) (αo j) (x s) := by
      intro s hs
      have hdecay := (ODE.barrier_le_mul_exp_of_hasDerivWithinAt hVe_cont hVe_deriv hVe_le hs).1
      have hx₀_nonpos : Ve (x 0) ≤ 0 := by
        rw [hx.apply_zero]
        have h0 := hx₀_ext j hj
        simp only [Ve, he]
        linarith
      have hxt_nonpos : Ve (x s) ≤ 0 :=
        hdecay.trans (mul_nonpos_of_nonpos_of_nonneg hx₀_nonpos (Real.exp_pos _).le)
      simp only [Ve, he] at hxt_nonpos
      linarith
    let V : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun y ↦ -outletBarrier j (Co j) y
    have hV_cont : ContinuousOn (V ∘ x) (Ici 0) :=
      ((continuous_const.sub ((continuous_apply j).comp continuous_snd)).neg).comp_continuousOn
        hx.continuousOn
    have hV_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (V ∘ x) (((v (x s)).2 j)) (Ici s) s := by
      intro s hs
      simpa only [Function.comp_def, V, outletBarrier_apply, neg_sub] using
        (hasDerivWithinAt_snd_coord_c hx j hs).sub_const (Co j)
    have hV_le : ∀ s, 0 ≤ s → ((v (x s)).2 j) ≤ -αo j * V (x s) := by
      intro s hs
      have he_s := he_nonneg s hs
      simp only [v, CompartmentalSystem.closedLoopField_snd, Pi.add_apply, V, outletBarrier_apply,
        extendedBarrier_apply] at he_s ⊢
      linarith
    have hdecay := (ODE.barrier_le_mul_exp_of_hasDerivWithinAt hV_cont hV_deriv hV_le ht).1
    have hx₀_nonpos : V (x 0) ≤ 0 := by
      rw [hx.apply_zero]
      have h0 := hx₀_safe.2 j hj
      simp only [V, outletBarrier_apply, mem_safeSet_iff] at h0 ⊢
      linarith
    have hxt_nonpos : V (x t) ≤ 0 :=
      hdecay.trans (mul_nonpos_of_nonpos_of_nonneg hx₀_nonpos (Real.exp_pos _).le)
    simp only [V, outletBarrier_apply, mem_safeSet_iff] at hxt_nonpos ⊢
    linarith

end Combined

/-! ## 4. Concrete SIR and SIHRD Safety Theorems -/

/-- Positive susceptible-and-infected domain `{x | 0 < S ∧ 0 < I}` for 2-multiplicative-compartment
models. -/
def positiveInfectiousDomain (m : ℕ) : Set ((Fin 2 → ℝ) × (Fin m → ℝ)) :=
  {x | 0 < x.1 0 ∧ 0 < x.1 1}

/-- **SIR Infected-Population Safety** (Eq. (14)): On `{x | 0 < S ∧ 0 < I}`, the explicit
controller `sirControllerI p Imax αI` (`0 < αI`) keeps `I(t) ≤ Imax` for all `t ≥ 0`. -/
theorem sir_infected_safe (p : SIRParams) (Imax αI : ℝ) (hαI : 0 < αI) :
    ODE.IsForwardInvariantOn ((sirSystem p).closedLoopField (sirControllerI p Imax αI))
      (positiveInfectiousDomain 1) (safeSet (multiplicativeBarrier 1 Imax)) := by
  have hgen := multiplicative_compartment_safe (sirSystem p) 1 Imax αI hαI
    (positiveInfectiousDomain 1) (fun x hx ↦ by
      rw [sirSystem_g_one]
      have hpos : 0 < (p.β₀ / p.N) * x.1 0 * x.1 1 :=
        mul_pos (mul_pos (div_pos p.hβ₀ p.hN) hx.1) hx.2
      linarith)
  intro x₀ hx₀ x hx t ht
  refine hgen x₀ hx₀ x ?_ t ht
  refine ⟨hx.apply_zero, fun s hs ↦ hx.mem_domain hs, fun s hs ↦ ?_⟩
  have hdom := hx.mem_domain hs
  have heq : controllerMulti (sirSystem p) 1 Imax αI (x s) =
      sirControllerI p Imax αI (x s) :=
    controllerMulti_sirSystem_eq_sirControllerI p Imax αI hdom.1 hdom.2
  have hfld : (sirSystem p).closedLoopField (controllerMulti (sirSystem p) 1 Imax αI) (x s) =
      (sirSystem p).closedLoopField (sirControllerI p Imax αI) (x s) := by
    simp only [CompartmentalSystem.closedLoopField_def, heq]
  rw [hfld]
  exact hx.hasDerivWithinAt hs

/-- Combined SIHRD active intervention controller `A_{HD}(x) = max(A_H(x), A_D(x))` keeping both
hospitalizations `H ≤ Hmax` and deaths `D ≤ Dmax` safe (Section III-C). -/
noncomputable def sihrdControllerHD (p : SIHRDParams) (Hmax Dmax αH αHe αD αDe : ℝ)
    (x : (Fin 2 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  max (sihrdControllerH p Hmax αH αHe x) (sihrdControllerD p Dmax αD αDe x)

/-- Specialization of `controllerCombined` on `sihrdSystem p` for outlet compartments `J = {0, 2}`
(`H` and `D`) agrees with `sihrdControllerHD` on `{x | 0 < S ∧ 0 < I}`. -/
theorem controllerCombined_sihrdSystem_HD_eq (p : SIHRDParams) (Hmax Dmax αH αHe αD αDe : ℝ)
    {x : (Fin 2 → ℝ) × (Fin 3 → ℝ)} (hS : 0 < x.1 0) (hI : 0 < x.1 1) :
    controllerCombined (sihrdSystem p) ∅ {0, 2} (fun _ ↦ 0) ![Hmax, 0, Dmax]
      (fun _ ↦ 1) ![αH, 1, αD] ![αHe, 1, αDe] x =
      sihrdControllerHD p Hmax Dmax αH αHe αD αDe x := by
  have hH_nonneg : 0 ≤ sihrdControllerH p Hmax αH αHe x := relu_nonneg _
  have hD_nonneg : 0 ≤ sihrdControllerD p Dmax αD αDe x := relu_nonneg _
  have h02 : ({0, 2} : Finset (Fin 3)) = insert 0 {2} := rfl
  rw [controllerCombined_def, Finset.fold_empty, h02,
    Finset.fold_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.fold_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [controllerOutlet_sihrdSystem_H_eq p Hmax αH αHe hS hI,
    controllerOutlet_sihrdSystem_D_eq p Dmax αD αDe hS hI, sihrdControllerHD]
  rw [max_eq_right (le_max_of_le_left hH_nonneg), max_eq_left hD_nonneg]

/-- **SIHRD Simultaneous Hospitalization and Death Safety** (Section III-C):
On `{x | 0 < S ∧ 0 < I}`, the combined controller `sihrdControllerHD` simultaneously keeps
`H(t) ≤ Hmax` and `D(t) ≤ Dmax` for all `t ≥ 0` whenever initial conditions satisfy
`H(0) ≤ Hmax`, `D(0) ≤ Dmax`, `0 ≤ extendedBarrier (sihrdSystem p) 0 Hmax αH x₀`, and
`0 ≤ extendedBarrier (sihrdSystem p) 2 Dmax αD x₀`. -/
theorem sihrd_hospitalized_and_deceased_safe (p : SIHRDParams) (Hmax Dmax αH αHe αD αDe : ℝ)
    {x₀ : (Fin 2 → ℝ) × (Fin 3 → ℝ)}
    (hH₀ : x₀ ∈ safeSet (outletBarrier 0 Hmax))
    (hD₀ : x₀ ∈ safeSet (outletBarrier 2 Dmax))
    (hHe₀ : 0 ≤ extendedBarrier (sihrdSystem p) 0 Hmax αH x₀)
    (hDe₀ : 0 ≤ extendedBarrier (sihrdSystem p) 2 Dmax αD x₀)
    {x : ℝ → (Fin 2 → ℝ) × (Fin 3 → ℝ)}
    (hx : ODE.IsGlobalForwardODESol
      ((sihrdSystem p).closedLoopField (sihrdControllerHD p Hmax Dmax αH αHe αD αDe))
      (positiveInfectiousDomain 3) x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ safeSet (outletBarrier 0 Hmax) ∧ x t ∈ safeSet (outletBarrier 2 Dmax) := by
  let Co : Fin 3 → ℝ := ![Hmax, 0, Dmax]
  let αo : Fin 3 → ℝ := ![αH, 1, αD]
  let αe : Fin 3 → ℝ := ![αHe, 1, αDe]
  have hsign : ∀ y ∈ positiveInfectiousDomain 3,
      SameNegativeSignCondition (sihrdSystem p) ∅ ({0, 2} : Finset (Fin 3)) y.1 := by
    intro y hy
    rw [sameNegativeSignCondition_iff_neg]
    refine ⟨by simp, fun j hj ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · have hq : (fun w : Fin 2 → ℝ ↦ (sihrdSystem p).q w 0) =
          ⇑(p.lam • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2)) := rfl
      rw [lieDeriv_apply, hq,
        ((p.lam • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
          (1 : Fin 2)).hasFDerivAt).fderiv]
      simp only [smul_apply, ContinuousLinearMap.proj_apply, sihrdSystem_g_one, smul_eq_mul]
      have hpos : 0 < p.lam * ((p.β₀ / p.N) * y.1 0 * y.1 1) :=
        mul_pos p.hlam (mul_pos (mul_pos (div_pos p.hβ₀ p.hN) hy.1) hy.2)
      linarith
    · have hq : (fun w : Fin 2 → ℝ ↦ (sihrdSystem p).q w 2) =
          ⇑(p.μ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2)) := rfl
      rw [lieDeriv_apply, hq,
        ((p.μ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
          (1 : Fin 2)).hasFDerivAt).fderiv]
      simp only [smul_apply, ContinuousLinearMap.proj_apply, sihrdSystem_g_one, smul_eq_mul]
      have hpos : 0 < p.μ * ((p.β₀ / p.N) * y.1 0 * y.1 1) :=
        mul_pos p.hμ (mul_pos (mul_pos (div_pos p.hβ₀ p.hN) hy.1) hy.2)
      linarith
  have hreg : ∀ y ∈ positiveInfectiousDomain 3, ∀ j ∈ ({0, 2} : Finset (Fin 3)),
      DifferentiableAt ℝ (fun w ↦ (sihrdSystem p).q w j) y.1 ∧
      DifferentiableAt ℝ (fun z ↦ (sihrdSystem p).r z j) y.2 := by
    intro y _ j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · refine ⟨?_, ?_⟩
      · exact ((p.lam • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
          (1 : Fin 2)).differentiableAt)
      · exact (((-p.ν) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
          (0 : Fin 3)).differentiableAt)
    · refine ⟨?_, ?_⟩
      · exact ((p.μ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
          (1 : Fin 2)).differentiableAt)
      · exact differentiableAt_const (0 : ℝ)
  have hx₀_comb : x₀ ∈ combinedSafeSet ∅ ({0, 2} : Finset (Fin 3)) (fun _ ↦ 0) Co := by
    refine ⟨by simp, fun j hj ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa [Co] using hH₀
    · simpa [Co] using hD₀
  have hx₀_ext_comb : ∀ j ∈ ({0, 2} : Finset (Fin 3)),
      0 ≤ extendedBarrier (sihrdSystem p) j (Co j) (αo j) x₀ := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa [Co, αo] using hHe₀
    · simpa [Co, αo] using hDe₀
  have hx_comb : ODE.IsGlobalForwardODESol
      ((sihrdSystem p).closedLoopField
        (controllerCombined (sihrdSystem p) ∅ {0, 2} (fun _ ↦ 0) Co (fun _ ↦ 1) αo αe))
      (positiveInfectiousDomain 3) x₀ x := by
    refine ⟨hx.apply_zero, fun s hs ↦ hx.mem_domain hs, fun s hs ↦ ?_⟩
    have hdom := hx.mem_domain hs
    have heq := controllerCombined_sihrdSystem_HD_eq p Hmax Dmax αH αHe αD αDe hdom.1 hdom.2
    have hfld : (sihrdSystem p).closedLoopField
        (controllerCombined (sihrdSystem p) ∅ {0, 2} (fun _ ↦ 0) Co (fun _ ↦ 1) αo αe) (x s) =
        (sihrdSystem p).closedLoopField (sihrdControllerHD p Hmax Dmax αH αHe αD αDe) (x s) := by
      simp only [CompartmentalSystem.closedLoopField_def, Co, αo, αe, heq]
    rw [hfld]
    exact hx.hasDerivWithinAt hs
  have hres := combined_compartments_safe (sihrdSystem p) ∅ {0, 2} (fun _ ↦ 0) Co
    (fun _ ↦ 1) αo αe (positiveInfectiousDomain 3) hsign hreg hx₀_comb hx₀_ext_comb hx_comb ht
  refine ⟨?_, ?_⟩
  · have h0 := hres.2 0 (by simp)
    simpa [Co] using h0
  · have h2 := hres.2 2 (by simp)
    simpa [Co] using h2

end Papers.arxiv_2009_10262
