module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Abuin, Alejandro Anderson, Antonio
   Ferramosca, Esteban A. Hernandez-Vargas, Alejandro H. Gonzalez, "Dynamical Characterization
   of Antiviral Effects in COVID-19", arXiv:2012.15585 (v1), https://arxiv.org/abs/2012.15585.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2012_15585.Model

/-!
# Two-State Quasi-Steady-State (QSS) Within-Host Viral Dynamics

Formalizes the two-state quasi-steady-state (QSS) reduced system `\eqref{eq:SysOrigAcutApp}`
(Section 3.2 `Remark \ref{cor:Vmax}`) and Appendix 1 `Lemma \ref{lem:Rt}` of
Abuin–Anderson–Ferramosca–Hernandez-Vargas–Gonzalez (`arXiv:2012.15585v1`) under standard Lean
axioms on `EuclideanSpace ℝ (Fin 2)`:
$$\dot{U}(t) = -\beta U(t) V(t), \qquad
  \dot{V}(t) = \left(\frac{p \beta}{c} U(t) - \delta\right) V(t)
    = (\mathcal{R}(U(t)) - 1)\,\delta\, V(t).$$

## Main declarations

* `Papers.arxiv_2012_15585.qssMkState`, `Papers.arxiv_2012_15585.qssStateSet`,
  `Papers.arxiv_2012_15585.qssActiveSet`, `Papers.arxiv_2012_15585.qssField`: 2-state carriers,
  state regions, and smooth vector field.
* `Papers.arxiv_2012_15585.IsQssSol`, `Papers.arxiv_2012_15585.existsUnique_qssSol`,
  `Papers.arxiv_2012_15585.qssSol`: global forward solutions on `[0, ∞)` with existence,
  uniqueness, positivity, and bounds.
* `Papers.arxiv_2012_15585.IsQssSol.firstIntegral_eq`,
  `Papers.arxiv_2012_15585.IsQssSol.virusLoad_eq_of_targetCells`,
  `Papers.arxiv_2012_15585.IsQssSol.tendsto_virusLoad_zero`,
  `Papers.arxiv_2012_15585.IsQssSol.tendsto_targetCells`: conserved first integral and exact
  Lambert-`W` final-size limit.
* `Papers.arxiv_2012_15585.qssPeakTime`,
  `Papers.arxiv_2012_15585.qss_virusLoad_strictMax_at_peak`,
  `Papers.arxiv_2012_15585.qss_virusLoad_at_peak`,
  `Papers.arxiv_2012_15585.qss_secondDeriv_virusLoad_at_peak`: unique viral peak time, peak
  height, and concavity at the peak.
* `Papers.arxiv_2012_15585.qssPeakTimeIntegral`,
  `Papers.arxiv_2012_15585.qssPeakTime_eq_integral`,
  `Papers.arxiv_2012_15585.qssPeakTime_strictAnti_virusLoad`,
  `Papers.arxiv_2012_15585.qssPeakTime_continuousOn_virusLoad`,
  `Papers.arxiv_2012_15585.qssPeakTime_continuousOn_inhibit_p`,
  `Papers.arxiv_2012_15585.qssPeakTime_le_sub_div`,
  `Papers.arxiv_2012_15585.qssPeakTime_tendsto_atTop_of_virusLoad_nhdsGT`,
  `Papers.arxiv_2012_15585.qssPeakTime_lt_of_reprodNumber_lt_of_small_virusLoad`: exact integral
  formula, regularity, upper bound, zero-load blow-up, and small-`V_0` monotonicity in `R`.

## Source correspondence

* `ms.tex` (`arXiv:2012.15585v1`):
  - Section 3.2, `Remark \ref{cor:Vmax}`, `\eqref{eq:SysOrigAcutApp}`:
    `Papers.arxiv_2012_15585.qssField`, `Papers.arxiv_2012_15585.IsQssSol`,
    `Papers.arxiv_2012_15585.qssPeakTime`,
    `Papers.arxiv_2012_15585.qss_virusLoad_strictMax_at_peak`,
    `Papers.arxiv_2012_15585.qss_virusLoad_at_peak`,
    `Papers.arxiv_2012_15585.qss_secondDeriv_virusLoad_at_peak`.
  - Appendix 1 `\ref{sec:app1}`, `Lemma \ref{lem:Rt}`:
    `Papers.arxiv_2012_15585.qssPeakTimeIntegral`,
    `Papers.arxiv_2012_15585.qssPeakTime_eq_integral`,
    `Papers.arxiv_2012_15585.qssPeakTime_lt_of_reprodNumber_lt_of_small_virusLoad`.

## Formalization Notes

* In `arXiv:2012.15585v1`, Appendix 1 `Lemma \ref{lem:Rt}` writes `\eta_p > \eta_p^c` instead of
  `\eta_p < \eta_p^c` (and `(\mathcal{R}(t_{tr}^-), 1)` in its proof), and uses an approximation
  to `\ln z`; for the exact QSS ODE, `qssPeakTime` decreases with `R` in the small-`V_0` regime
  (`Papers.arxiv_2012_15585.qssPeakTime_lt_of_reprodNumber_lt_of_small_virusLoad`), while for
  large `V_0` the integral scales like `(1 / (δ k)) ln R` and reverses monotonicity.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set
open scoped Interval Topology intervalIntegral

namespace Papers.arxiv_2012_15585

/-! ### Two-State QSS Coordinates, State Sets, and Vector Field -/

/-- Constructs a two-state QSS vector `(U, V)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def qssMkState (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]

/-- Definitional unfolding of `qssMkState`. -/
theorem qssMkState_def (u v : ℝ) : qssMkState u v = WithLp.toLp 2 ![u, v] := rfl

@[simp, grind =]
theorem qssMkState_apply_zero (u v : ℝ) : qssMkState u v 0 = u := rfl

@[simp, grind =]
theorem qssMkState_apply_one (u v : ℝ) : qssMkState u v 1 = v := rfl

@[simp]
theorem qssMkState_coords (y : EuclideanSpace ℝ (Fin 2)) : qssMkState (y 0) (y 1) = y := by
  ext k; fin_cases k <;> rfl

/-- Coordinatewise extensionality for `EuclideanSpace ℝ (Fin 2)`. -/
theorem qss_ext_coords {y₁ y₂ : EuclideanSpace ℝ (Fin 2)}
    (h0 : y₁ 0 = y₂ 0) (h1 : y₁ 1 = y₂ 1) : y₁ = y₂ := by
  ext k; fin_cases k <;> assumption

private noncomputable def qssBasisE0 : EuclideanSpace ℝ (Fin 2) := qssMkState 1 0
private noncomputable def qssBasisE1 : EuclideanSpace ℝ (Fin 2) := qssMkState 0 1

private theorem qssMkState_eq_smul (u v : ℝ) :
    qssMkState u v = u • qssBasisE0 + v • qssBasisE1 := by
  ext k; fin_cases k <;> simp [qssBasisE0, qssBasisE1]

private theorem qss_coords_sum_eq (y : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    ((fun z ↦ y z 0 • qssBasisE0) + fun z ↦ y z 1 • qssBasisE1) τ = y τ := by
  change y τ 0 • qssBasisE0 + y τ 1 • qssBasisE1 = y τ
  rw [← qssMkState_eq_smul, qssMkState_coords]

/-- Assembles `HasDerivWithinAt` on `EuclideanSpace ℝ (Fin 2)` from coordinate derivatives. -/
theorem hasDerivWithinAt_of_qssCoords {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {d₀ d₁ : ℝ} {s : Set ℝ} {t : ℝ}
    (h0 : HasDerivWithinAt (fun τ ↦ y τ 0) d₀ s t)
    (h1 : HasDerivWithinAt (fun τ ↦ y τ 1) d₁ s t) :
    HasDerivWithinAt y (qssMkState d₀ d₁) s t :=
  (((h0.smul_const qssBasisE0).add (h1.smul_const qssBasisE1)).congr
    (fun τ _ ↦ (qss_coords_sum_eq y τ).symm) (qss_coords_sum_eq y t).symm).congr_deriv
    (qssMkState_eq_smul d₀ d₁).symm

/-- Assembles `HasDerivAt` on `EuclideanSpace ℝ (Fin 2)` from coordinate derivatives. -/
theorem hasDerivAt_of_qssCoords {y : ℝ → EuclideanSpace ℝ (Fin 2)} {d₀ d₁ t : ℝ}
    (h0 : HasDerivAt (fun τ ↦ y τ 0) d₀ t) (h1 : HasDerivAt (fun τ ↦ y τ 1) d₁ t) :
    HasDerivAt y (qssMkState d₀ d₁) t :=
  (((h0.smul_const qssBasisE0).add (h1.smul_const qssBasisE1)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (qss_coords_sum_eq y τ).symm)).congr_deriv
    (qssMkState_eq_smul d₀ d₁).symm

/-- Nonnegative orthant `{y ∈ ℝ^2 | 0 ≤ y 0 ∧ 0 ≤ y 1}` for the two-state QSS system. -/
def qssStateSet : Set (EuclideanSpace ℝ (Fin 2)) := ODE.nonnegOrthant (Fin 2)

/-- Definitional unfolding of `qssStateSet`. -/
theorem qssStateSet_def : qssStateSet = ODE.nonnegOrthant (Fin 2) := rfl

@[simp, grind =]
theorem mem_qssStateSet_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ qssStateSet ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 := by
  rw [qssStateSet_def, ODE.mem_nonnegOrthant_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> assumption⟩

/-- Active positive quadrant `{y ∈ qssStateSet | 0 < y 0 ∧ 0 < y 1}` for the QSS system. -/
def qssActiveSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y ∈ qssStateSet ∧ 0 < y 0 ∧ 0 < y 1}

/-- Definitional unfolding of `qssActiveSet`. -/
theorem qssActiveSet_def :
    qssActiveSet = {y : EuclideanSpace ℝ (Fin 2) | y ∈ qssStateSet ∧ 0 < y 0 ∧ 0 < y 1} := rfl

@[simp, grind =]
theorem mem_qssActiveSet_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ qssActiveSet ↔ 0 < y 0 ∧ 0 < y 1 := by
  rw [qssActiveSet_def, Set.mem_ofPred_eq, mem_qssStateSet_iff]
  exact ⟨fun ⟨_, h0, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0.le, h1.le⟩, h0, h1⟩⟩

/-- Every point of `qssActiveSet` belongs to `qssStateSet`. -/
theorem qssActiveSet_subset_qssStateSet : qssActiveSet ⊆ qssStateSet := fun _ hy ↦ hy.1

/-- Two-state QSS vector field `(U, V) ↦ (-β U V, (p β / c * U - δ) V)`. -/
noncomputable def qssField (r : TargetCellRates) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  qssMkState (-(r.beta * y 0 * y 1)) ((r.p * r.beta / r.c * y 0 - r.delta) * y 1)

/-- Definitional unfolding of `qssField`. -/
theorem qssField_def (r : TargetCellRates) (y : EuclideanSpace ℝ (Fin 2)) :
    qssField r y =
      qssMkState (-(r.beta * y 0 * y 1)) ((r.p * r.beta / r.c * y 0 - r.delta) * y 1) := rfl

@[simp, grind =]
theorem qssField_apply_zero (r : TargetCellRates) (y : EuclideanSpace ℝ (Fin 2)) :
    qssField r y 0 = -(r.beta * y 0 * y 1) := rfl

@[simp, grind =]
theorem qssField_apply_one (r : TargetCellRates) (y : EuclideanSpace ℝ (Fin 2)) :
    qssField r y 1 = (r.p * r.beta / r.c * y 0 - r.delta) * y 1 := rfl

/-- `qssField r` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_qssField (r : TargetCellRates) : ContDiff ℝ ⊤ (qssField r) := by
  have heq : qssField r = fun y ↦
      (-(r.beta * (EuclideanSpace.proj (0 : Fin 2) y) * (EuclideanSpace.proj (1 : Fin 2) y))) •
        qssBasisE0 +
      ((r.p * r.beta / r.c * (EuclideanSpace.proj (0 : Fin 2) y) - r.delta) *
        (EuclideanSpace.proj (1 : Fin 2) y)) • qssBasisE1 := by
    ext y k; rw [qssField_def, qssMkState_eq_smul]; rfl
  rw [heq]
  have h0 : ContDiff ℝ ⊤ ⇑(EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ ⊤ ⇑(EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := ContinuousLinearMap.contDiff _
  exact (((contDiff_const.mul h0).mul h1).neg.smul contDiff_const).add
    ((((contDiff_const.mul h0).sub contDiff_const).mul h1).smul contDiff_const)

/-- `qssField r` is locally Lipschitz everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyLipschitzOn_qssField (r : TargetCellRates) :
    LocallyLipschitzOn Set.univ (qssField r) :=
  ((contDiff_qssField r).of_le (by simp)).locallyLipschitz.locallyLipschitzOn

/-! ### Global QSS Solutions, Well-Posedness, Positivity, and First Integral -/

/-- Global forward ODE solution predicate on `[0, ∞)` for the two-state QSS system. -/
def IsQssSol (r : TargetCellRates) (y₀ : EuclideanSpace ℝ (Fin 2))
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ODE.IsGlobalForwardODESol (qssField r) Set.univ y₀ y

/-- Definitional unfolding of `IsQssSol`. -/
theorem isQssSol_def (r : TargetCellRates) (y₀ : EuclideanSpace ℝ (Fin 2))
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsQssSol r y₀ y = ODE.IsGlobalForwardODESol (qssField r) Set.univ y₀ y := rfl

@[grind =]
theorem isQssSol_iff {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsQssSol r y₀ y ↔ ODE.IsGlobalForwardODESol (qssField r) Set.univ y₀ y := Iff.rfl

private theorem qss_coord_hasDerivWithinAt {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {d : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} (hd : HasDerivWithinAt y d s t)
    (k : Fin 2) : HasDerivWithinAt (fun τ ↦ y τ k) (d k) s t := by
  have hk := (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivWithinAt t hd
  convert hk using 1 <;> rfl

private theorem qss_coord_hasDerivAt {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {d : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hd : HasDerivAt y d t) (k : Fin 2) :
    HasDerivAt (fun τ ↦ y τ k) (d k) t := by
  have hk := (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt t hd
  convert hk using 1 <;> rfl

/-- Coordinatewise right-derivative equations on `[0, ∞)` for `IsQssSol`. -/
theorem IsQssSol.hasDerivWithinAt_coords {r : TargetCellRates}
    {y₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsQssSol r y₀ y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ y τ 0) (-(r.beta * y t 0 * y t 1)) (Ici 0) t ∧
      HasDerivWithinAt (fun τ ↦ y τ 1) ((r.p * r.beta / r.c * y t 0 - r.delta) * y t 1)
        (Ici 0) t :=
  ⟨qss_coord_hasDerivWithinAt (hy.hasDerivWithinAt ht) 0,
    qss_coord_hasDerivWithinAt (hy.hasDerivWithinAt ht) 1⟩

/-- Coordinatewise two-sided derivatives on `(0, ∞)` for `IsQssSol`. -/
theorem IsQssSol.hasDerivAt_coords {r : TargetCellRates}
    {y₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsQssSol r y₀ y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ y τ 0) (-(r.beta * y t 0 * y t 1)) t ∧
      HasDerivAt (fun τ ↦ y τ 1) ((r.p * r.beta / r.c * y t 0 - r.delta) * y t 1) t :=
  ⟨qss_coord_hasDerivAt (hy.hasDerivAt ht) 0, qss_coord_hasDerivAt (hy.hasDerivAt ht) 1⟩

private theorem hasDerivAt_coords_of_qssLocal {r : TargetCellRates}
    {y₀ : EuclideanSpace ℝ (Fin 2)} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : ODE.IsLocalForwardODESol (qssField r) Set.univ y₀ T y) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ y τ 0) (-(r.beta * y t 0 * y t 1)) t ∧
      HasDerivAt (fun τ ↦ y τ 1) ((r.p * r.beta / r.c * y t 0 - r.delta) * y t 1) t :=
  ⟨qss_coord_hasDerivAt (hy.hasDerivAt ht) 0, qss_coord_hasDerivAt (hy.hasDerivAt ht) 1⟩

private theorem qss_coord_continuousOn {y : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hy : ContinuousOn y s) (k : Fin 2) : ContinuousOn (fun t ↦ y t k) s :=
  (EuclideanSpace.proj k).continuous.comp_continuousOn hy

private theorem is_const_of_deriv_eq_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hfd : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) :
    ∀ ⦃s₁ s₂⦄, s₁ ∈ Icc a b → s₂ ∈ Icc a b → f s₁ = f s₂ := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hf
    (fun s hs ↦ (hfd s (by simpa [interior_Icc] using hs)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf
    (fun s hs ↦ (hfd s (by simpa [interior_Icc] using hs)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  intro s₁ s₂ h1 h2
  rcases le_total s₁ s₂ with hle | hle
  · exact le_antisymm (hm h1 h2 hle) (ha h1 h2 hle)
  · exact le_antisymm (ha h2 h1 hle) (hm h2 h1 hle)

private theorem eq_mul_exp_integral_of_Icc {f q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hq_cont : ContinuousOn q (Icc 0 T))
    (hf_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt f (q s * f s) s) :
    ∀ t ∈ Icc 0 T, f t = f 0 * Real.exp (∫ s in (0 : ℝ)..t, q s) := by
  let Q : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, q τ
  have hQ_cont : ContinuousOn Q (Icc 0 T) := by
    have hq_u : ContinuousOn q (uIcc 0 T) := by rwa [uIcc_of_le hT]
    simpa only [Q, uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hq_u.intervalIntegrable left_mem_uIcc
  have hQ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt Q (q s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hq_cont.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le))
        |>.intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hq_cont.mono Ioo_subset_Icc_self) s hs)
      ((hq_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hs))
  have hP_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s ↦ f s * Real.exp (-(Q s))) 0 s := fun s hs ↦ by
    convert (hf_deriv s hs).mul (hQ_deriv s hs).neg.exp using 1; ring
  intro t ht
  have hP_const := is_const_of_deriv_eq_zero_Icc
    (hf_cont.mul (Real.continuous_exp.comp_continuousOn hQ_cont.neg)) hP_deriv
    (left_mem_Icc.mpr hT) ht
  have hPt : f t * Real.exp (-(Q t)) = f 0 := by simpa [Q] using hP_const.symm
  simpa only [Q, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] using
    congrArg (· * Real.exp (Q t)) hPt

private theorem targetCells_eq_exp_of_local (r : TargetCellRates)
    {y₀ : EuclideanSpace ℝ (Fin 2)} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : ODE.IsLocalForwardODESol (qssField r) Set.univ y₀ T y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t 0 = y₀ 0 * Real.exp (-(∫ s in (0 : ℝ)..t, r.beta * y s 1)) := by
  have hq : ContinuousOn (fun s ↦ -(r.beta * y s 1)) (Icc 0 T) :=
    (continuousOn_const.mul (qss_coord_continuousOn hy.continuousOn 1)).neg
  simpa only [hy.apply_zero, intervalIntegral.integral_neg] using
    eq_mul_exp_integral_of_Icc hy.nonneg (qss_coord_continuousOn hy.continuousOn 0) hq
      (fun s hs ↦ by convert (hasDerivAt_coords_of_qssLocal hy hs).1 using 1; ring) t ht

private theorem virusLoad_eq_exp_of_local (r : TargetCellRates)
    {y₀ : EuclideanSpace ℝ (Fin 2)} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : ODE.IsLocalForwardODESol (qssField r) Set.univ y₀ T y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t 1 = y₀ 1 * Real.exp (∫ s in (0 : ℝ)..t, r.p * r.beta / r.c * y s 0 - r.delta) := by
  have hq : ContinuousOn (fun s ↦ r.p * r.beta / r.c * y s 0 - r.delta) (Icc 0 T) :=
    (continuousOn_const.mul (qss_coord_continuousOn hy.continuousOn 0)).sub continuousOn_const
  simpa only [hy.apply_zero] using
    eq_mul_exp_integral_of_Icc hy.nonneg (qss_coord_continuousOn hy.continuousOn 1) hq
      (fun s hs ↦ (hasDerivAt_coords_of_qssLocal hy hs).2) t ht

private theorem mem_qssStateSet_of_local (r : TargetCellRates)
    {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : y₀ ∈ qssStateSet) {T : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : ODE.IsLocalForwardODESol (qssField r) Set.univ y₀ T y) :
    ∀ t ∈ Icc 0 T, y t ∈ qssStateSet := fun t ht ↦ by
  have hnn := mem_qssStateSet_iff.mp hy₀
  rw [mem_qssStateSet_iff, targetCells_eq_exp_of_local r hy ht, virusLoad_eq_exp_of_local r hy ht]
  exact ⟨mul_nonneg hnn.1 (Real.exp_pos _).le, mul_nonneg hnn.2 (Real.exp_pos _).le⟩

private theorem bounds_of_qssLocal (r : TargetCellRates) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : ODE.IsLocalForwardODESol (qssField r) Set.univ y₀ T y) :
    ∀ t ∈ Icc 0 T, y t 0 + (r.c / r.p) * y t 1 ≤ y₀ 0 + (r.c / r.p) * y₀ 1 := by
  have hX := mem_qssStateSet_of_local r hy₀ hy
  have hS_anti : AntitoneOn (fun s ↦ y s 0 + (r.c / r.p) * y s 1) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      ((qss_coord_continuousOn hy.continuousOn 0).add
        (continuousOn_const.mul (qss_coord_continuousOn hy.continuousOn 1)))
      (f' := fun s ↦ -(r.c * r.delta / r.p * y s 1)) ?_ ?_
    · intro s hs
      have hc := hasDerivAt_coords_of_qssLocal hy (by simpa [interior_Icc] using hs)
      convert (hc.1.add (hc.2.const_mul (r.c / r.p))).hasDerivWithinAt using 1
      field_simp [r.p_pos.ne', r.c_pos.ne']; ring
    · intro s hs
      have h1nn := (mem_qssStateSet_iff.mp (hX s (Ioo_subset_Icc_self
        (by simpa [interior_Icc] using hs)))).2
      exact neg_nonpos.mpr (mul_nonneg (div_nonneg (mul_nonneg r.c_pos.le r.delta_pos.le)
        r.p_pos.le) h1nn)
  intro t ht
  simpa [hy.apply_zero] using hS_anti ⟨le_rfl, hy.nonneg⟩ ht ht.1

private theorem isCompact_boxCube_finTwo (l u : ℝ) : IsCompact (ODE.boxCube (Fin 2) l u) := by
  refine Metric.isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 2) l u)
    (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt 2 * max |l| |u|, fun x hx ↦ ?_⟩)
  rw [ODE.mem_boxCube_iff] at hx
  have hcoord : ∀ i : Fin 2, (x i) ^ 2 ≤ (max |l| |u|) ^ 2 := fun i ↦ by
    have habs : |x i| ≤ max |l| |u| := abs_le.mpr
      ⟨(neg_le.mp ((neg_le_abs l).trans (le_max_left _ _))).trans (hx i).1,
       (hx i).2.trans ((le_abs_self u).trans (le_max_right _ _))⟩
    rw [← sq_abs (x i)]
    exact sq_le_sq' (by linarith [abs_nonneg (x i), le_max_left |l| |u|, abs_nonneg l]) habs
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2 * max |l| |u|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    calc ∑ i : Fin 2, (x i) ^ 2 ≤ ∑ _i : Fin 2, (max |l| |u|) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 2 * (max |l| |u|) ^ 2 := by simp
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Global existence and uniqueness** of forward ODE solutions to the two-state QSS system
for every initial condition `y₀ ∈ qssStateSet`, remaining in `qssStateSet`. -/
theorem existsUnique_qssSol (r : TargetCellRates) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 2), IsQssSol r y₀ y ∧
      (∀ t ≥ 0, y t ∈ qssStateSet) ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 2), IsQssSol r y₀ z → EqOn z y (Ici 0) := by
  let B : ℝ := y₀ 0 + (r.c / r.p) * y₀ 1
  let M : ℝ := max B (r.p / r.c * B)
  let K : Set (EuclideanSpace ℝ (Fin 2)) := ODE.boxCube (Fin 2) 0 M
  have hbox : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u + (r.c / r.p) * v ≤ B → qssMkState u v ∈ K :=
    fun {u v} hu hv hB k ↦ by
      fin_cases k
      · exact ⟨hu, ((le_add_of_nonneg_right (mul_nonneg (div_nonneg r.c_pos.le r.p_pos.le)
          hv)).trans hB).trans (le_max_left _ _)⟩
      · have heq : v = r.p / r.c * ((r.c / r.p) * v) := by field_simp [r.p_pos.ne', r.c_pos.ne']
        have h1 : v ≤ r.p / r.c * B := by
          rw [heq]; exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hu).trans hB)
            (div_nonneg r.p_pos.le r.c_pos.le)
        exact ⟨hv, h1.trans (le_max_right _ _)⟩
  have hy₀_nn := mem_qssStateSet_iff.mp hy₀
  obtain ⟨y, hy, hyK, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_qssField r) (isCompact_boxCube_finTwo 0 M) (subset_univ K)
    (by simpa using hbox hy₀_nn.1 hy₀_nn.2 le_rfl) fun _ _ z hz t ht ↦ by
      have hnn := mem_qssStateSet_iff.mp (mem_qssStateSet_of_local r hy₀ hz t ht)
      simpa using hbox hnn.1 hnn.2 (bounds_of_qssLocal r hy₀ hz t ht)
  exact ⟨y, hy, fun t ht ↦ mem_qssStateSet_iff.mpr ⟨(hyK t ht 0).1, (hyK t ht 1).1⟩, huniq⟩

/-- Canonical global forward solution of the two-state QSS system starting at `y₀`. -/
noncomputable def qssSol (r : TargetCellRates) (y₀ : EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  let _ := Classical.propDecidable
  if hy₀ : y₀ ∈ qssStateSet then Classical.choose (existsUnique_qssSol r hy₀) else fun _ ↦ y₀

/-- Definitional unfolding of `qssSol`. -/
theorem qssSol_def (r : TargetCellRates) (y₀ : EuclideanSpace ℝ (Fin 2)) :
    qssSol r y₀ =
      let _ := Classical.propDecidable
      if hy₀ : y₀ ∈ qssStateSet then Classical.choose (existsUnique_qssSol r hy₀)
      else fun _ ↦ y₀ := rfl

/-- `qssSol r y₀` is the unique global forward solution in `qssStateSet` for `y₀ ∈ qssStateSet`. -/
theorem qssSol_spec (r : TargetCellRates) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) :
    IsQssSol r y₀ (qssSol r y₀) ∧ (∀ t ≥ 0, qssSol r y₀ t ∈ qssStateSet) ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 2), IsQssSol r y₀ z → EqOn z (qssSol r y₀) (Ici 0) := by
  classical
  rw [qssSol_def, dite_eq_left hy₀]
  exact Classical.choose_spec (existsUnique_qssSol r hy₀)

/-- Uniqueness bridge identifying any global QSS solution `z` with `qssSol r y₀`. -/
theorem IsQssSol.eqOn_qssSol {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : IsQssSol r y₀ z) :
    EqOn z (qssSol r y₀) (Ici 0) :=
  (qssSol_spec r hy₀).2.2 z hz

@[simp]
theorem qssSol_zero (r : TargetCellRates) (y₀ : EuclideanSpace ℝ (Fin 2)) :
    qssSol r y₀ 0 = y₀ := by
  classical
  rw [qssSol_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_qssSol r h)).1.apply_zero
  · rfl

/-! ### QSS Positivity, Bounds, First Integral, and Asymptotics -/

/-- Any global QSS solution starting in `qssStateSet` stays in `qssStateSet` for all `t ≥ 0`. -/
theorem IsQssSol.mem_qssStateSet {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y)
    {t : ℝ} (ht : 0 ≤ t) : y t ∈ qssStateSet :=
  mem_qssStateSet_of_local r hy₀ (hy.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Exponential representation of `U(t)` for any global QSS solution. -/
theorem IsQssSol.targetCells_eq_exp {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y) {t : ℝ} (ht : 0 ≤ t) :
    y t 0 = y₀ 0 * Real.exp (-(∫ s in (0 : ℝ)..t, r.beta * y s 1)) :=
  targetCells_eq_exp_of_local r (hy.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- Exponential representation of `V(t)` for any global QSS solution. -/
theorem IsQssSol.virusLoad_eq_exp {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y) {t : ℝ} (ht : 0 ≤ t) :
    y t 1 = y₀ 1 * Real.exp (∫ s in (0 : ℝ)..t, r.p * r.beta / r.c * y s 0 - r.delta) :=
  virusLoad_eq_exp_of_local r (hy.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- If `y₀ 0 > 0`, then `y t 0 > 0` for all `t ≥ 0`. -/
theorem IsQssSol.targetCells_pos {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y) (hu₀ : 0 < y₀ 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < y t 0 := by
  rw [hy.targetCells_eq_exp ht]; exact mul_pos hu₀ (Real.exp_pos _)

/-- Exponential lower bound `V(t) ≥ V₀ * exp (-δ * t)` along global QSS solutions. -/
theorem IsQssSol.virusLoad_ge_mul_exp {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y)
    {t : ℝ} (ht : 0 ≤ t) : y₀ 1 * Real.exp (-r.delta * t) ≤ y t 1 := by
  rw [hy.virusLoad_eq_exp ht]
  have hcont : ContinuousOn (fun s ↦ r.p * r.beta / r.c * y s 0 - r.delta) (Icc 0 t) :=
    (continuousOn_const.mul (qss_coord_continuousOn
      (hy.continuousOn.mono Icc_subset_Ici_self) 0)).sub continuousOn_const
  have hint_le : ∫ _ in (0 : ℝ)..t, (-r.delta) ≤
      ∫ s in (0 : ℝ)..t, r.p * r.beta / r.c * y s 0 - r.delta := by
    refine intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (hcont.mono (by rw [uIcc_of_le ht])).intervalIntegrable fun s hs ↦ ?_
    have hnn := (mem_qssStateSet_iff.mp (hy.mem_qssStateSet hy₀ hs.1)).1
    linarith [mul_nonneg (div_nonneg (mul_nonneg r.p_pos.le r.beta_pos.le) r.c_pos.le) hnn]
  have hconst : ∫ _ in (0 : ℝ)..t, (-r.delta) = -r.delta * t := by
    simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hconst] at hint_le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (mem_qssStateSet_iff.mp hy₀).2

/-- If `y₀ 1 > 0`, then `y t 1 > 0` for all `t ≥ 0`. -/
theorem IsQssSol.virusLoad_pos {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y) (hv₀ : 0 < y₀ 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 < y t 1 := by
  rw [hy.virusLoad_eq_exp ht]; exact mul_pos hv₀ (Real.exp_pos _)

/-- If `y₀ ∈ qssActiveSet`, then `y t ∈ qssActiveSet` for all `t ≥ 0`. -/
theorem IsQssSol.mem_qssActiveSet {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssActiveSet) {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y)
    {t : ℝ} (ht : 0 ≤ t) : y t ∈ qssActiveSet := by
  rw [mem_qssActiveSet_iff] at hy₀ ⊢
  exact ⟨hy.targetCells_pos hy₀.1 ht, hy.virusLoad_pos hy₀.2 ht⟩

/-- If `y₀ ∈ qssActiveSet`, then `U(t)` is strictly decreasing on `[0, ∞)`. -/
theorem IsQssSol.strictAnti_targetCells {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssActiveSet) {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y) :
    StrictAntiOn (fun t ↦ y t 0) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (qss_coord_continuousOn hy.continuousOn 0)
    fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hy.hasDerivAt_coords ht).1.deriv]
  have hy₀' := mem_qssActiveSet_iff.mp hy₀
  exact neg_neg_of_pos (mul_pos (mul_pos r.beta_pos (hy.targetCells_pos hy₀'.1 ht.le))
    (hy.virusLoad_pos hy₀'.2 ht.le))

/-- Uniform mass bound `U(t) + (c / p) V(t) ≤ U₀ + (c / p) V₀` along global QSS solutions. -/
theorem IsQssSol.bounds {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y)
    {t : ℝ} (ht : 0 ≤ t) : y t 0 + (r.c / r.p) * y t 1 ≤ y₀ 0 + (r.c / r.p) * y₀ 1 :=
  bounds_of_qssLocal r hy₀ (hy.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Exact conserved first integral** along any global QSS solution starting with `0 < y₀ 0`:
`U(t) + (c / p) * V(t) - U_c * log (U(t)) = U₀ + (c / p) * V₀ - U_c * log (U₀)`. -/
theorem IsQssSol.firstIntegral_eq {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y) (hu₀ : 0 < y₀ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    y t 0 + (r.c / r.p) * y t 1 - criticalTargetCells r * Real.log (y t 0) =
      y₀ 0 + (r.c / r.p) * y₀ 1 - criticalTargetCells r * Real.log (y₀ 0) := by
  let H : ℝ → ℝ := fun s ↦
    y s 0 + (r.c / r.p) * y s 1 - criticalTargetCells r * Real.log (y s 0)
  have h0 : ContinuousOn (fun s ↦ y s 0) (Icc 0 t) :=
    qss_coord_continuousOn (hy.continuousOn.mono Icc_subset_Ici_self) 0
  have h1 : ContinuousOn (fun s ↦ y s 1) (Icc 0 t) :=
    qss_coord_continuousOn (hy.continuousOn.mono Icc_subset_Ici_self) 1
  have hH_cont : ContinuousOn H (Icc 0 t) :=
    (h0.add (continuousOn_const.mul h1)).sub (continuousOn_const.mul
      (Real.continuousOn_log.comp h0 fun s hs ↦ (hy.targetCells_pos hu₀ hs.1).ne'))
  have hH_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt H 0 s := fun s hs ↦ by
    have hc := hy.hasDerivAt_coords hs.1
    have hus : y s 0 ≠ 0 := (hy.targetCells_pos hu₀ hs.1.le).ne'
    have hd := (hc.1.add (hc.2.const_mul (r.c / r.p))).sub
      ((hc.1.log hus).const_mul (criticalTargetCells r))
    convert hd using 1
    rw [criticalTargetCells_def]; field_simp [r.p_pos.ne', r.beta_pos.ne', r.c_pos.ne', hus]; ring
  simpa [H, hy.apply_zero] using
    (is_const_of_deriv_eq_zero_Icc hH_cont hH_deriv ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩).symm

/-- Expresses `V(t)` explicitly in terms of `U(t)` via the first integral when `0 < y₀ 0`. -/
theorem IsQssSol.virusLoad_eq_of_targetCells {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y) (hu₀ : 0 < y₀ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    y t 1 = y₀ 1 + (r.p / r.c) * (y₀ 0 - y t 0) +
      (r.delta / r.beta) * Real.log (y t 0 / y₀ 0) := by
  have hmul := congrArg ((r.p / r.c) * ·) (hy.firstIntegral_eq hu₀ ht)
  rw [criticalTargetCells_def] at hmul
  rw [Real.log_div (hy.targetCells_pos hu₀ ht).ne' hu₀.ne']
  field_simp [r.p_pos.ne', r.c_pos.ne', r.beta_pos.ne'] at hmul ⊢; linarith

private theorem qss_targetCells_tendsto_pos_of_active {r : TargetCellRates}
    {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : y₀ ∈ qssActiveSet)
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y) :
    ∃ u_inf : ℝ, 0 < u_inf ∧ u_inf ≤ y₀ 0 ∧ (∀ t ≥ 0, u_inf < y t 0) ∧
      Tendsto (fun t ↦ y t 0) atTop (𝓝 u_inf) := by
  have hy₀' := mem_qssActiveSet_iff.mp hy₀
  have hanti := hy.strictAnti_targetCells hy₀
  let h : ℝ → ℝ := fun t ↦ y (max t 0) 0
  have hh_anti : Antitone h := fun a b hab ↦
    hanti.antitoneOn (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hh_bdd : BddBelow (range h) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hy.targetCells_pos hy₀'.1
    (le_max_right t 0)).le⟩
  let u_inf : ℝ := ⨅ t : ℝ, h t
  have hlim_u : Tendsto (fun t ↦ y t 0) atTop (𝓝 u_inf) :=
    (tendsto_atTop_ciInf hh_anti hh_bdd).congr'
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ by simp [h, max_eq_left ht])
  let C₀ : ℝ := y₀ 0 + (r.c / r.p) * y₀ 1 - criticalTargetCells r * Real.log (y₀ 0)
  have hlow : ∀ t ≥ 0, Real.exp (-(C₀ / criticalTargetCells r)) ≤ y t 0 := fun t ht ↦ by
    have hfi := hy.firstIntegral_eq hy₀'.1 ht
    have hpos_c : 0 < (r.c / r.p) * y t 1 := mul_pos (div_pos r.c_pos r.p_pos)
      (hy.virusLoad_pos hy₀'.2 ht)
    have hnn_u : 0 ≤ y t 0 := (hy.targetCells_pos hy₀'.1 ht).le
    have h1 : -C₀ ≤ criticalTargetCells r * Real.log (y t 0) := by
      dsimp [C₀] at hfi ⊢; linarith
    have hlog_ge : -(C₀ / criticalTargetCells r) ≤ Real.log (y t 0) := by
      rw [← neg_div]
      exact (div_le_iff₀' (criticalTargetCells_pos r)).mpr (by linarith)
    simpa [Real.exp_log (hy.targetCells_pos hy₀'.1 ht)] using Real.exp_le_exp.mpr hlog_ge
  refine ⟨u_inf, (Real.exp_pos _).trans_le (le_ciInf fun t ↦ hlow (max t 0) (le_max_right t 0)),
    by simpa [h, hy.apply_zero] using ciInf_le hh_bdd 0, fun t ht ↦ ?_, hlim_u⟩
  have hlt : y (t + 1) 0 < y t 0 := hanti ht (ht.trans (le_add_of_nonneg_right zero_le_one))
    (lt_add_one t)
  have hle : u_inf ≤ y (t + 1) 0 := by
    simpa [h, max_eq_left (by linarith : 0 ≤ t + 1)] using ciInf_le hh_bdd (t + 1)
  exact hle.trans_lt hlt

/-- Along any global QSS solution in `qssStateSet`, the viral load converges to `0` as `t → ∞`. -/
theorem IsQssSol.tendsto_virusLoad_zero {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y) :
    Tendsto (fun t ↦ y t 1) atTop (𝓝 0) := by
  have hy₀_nn := mem_qssStateSet_iff.mp hy₀
  rcases eq_or_lt_of_le hy₀_nn.2 with hv0 | hv_pos
  · refine tendsto_const_nhds.congr' (eventually_ge_atTop 0 |>.mono fun t ht ↦ ?_)
    dsimp only; rw [hy.virusLoad_eq_exp ht, ← hv0, zero_mul]
  rcases eq_or_lt_of_le hy₀_nn.1 with hu0 | hu_pos
  · have hlim : Tendsto (fun t ↦ y₀ 1 * Real.exp (-r.delta * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr r.delta_pos))).const_mul (y₀ 1)
    refine hlim.congr' (eventually_ge_atTop 0 |>.mono fun t ht ↦ ?_)
    dsimp only; rw [hy.virusLoad_eq_exp ht]; congr 1
    have hzero : EqOn (fun s ↦ r.p * r.beta / r.c * y s 0 - r.delta) (fun _ ↦ -r.delta)
        (Icc 0 t) := fun s hs ↦ by
      have hus : y s 0 = 0 := by rw [hy.targetCells_eq_exp hs.1, ← hu0, zero_mul]
      simp [hus]
    rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le ht]),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  · obtain ⟨u_inf, hu_inf_pos, _, hu_lt, hlim_u⟩ :=
      qss_targetCells_tendsto_pos_of_active (mem_qssActiveSet_iff.mpr ⟨hu_pos, hv_pos⟩) hy
    let v_inf : ℝ :=
      y₀ 1 + (r.p / r.c) * (y₀ 0 - u_inf) + (r.delta / r.beta) * Real.log (u_inf / y₀ 0)
    have hlim_v : Tendsto (fun t ↦ y t 1) atTop (𝓝 v_inf) := by
      have hlog := (Real.continuousAt_log (div_pos hu_inf_pos hu_pos).ne').tendsto.comp
        (hlim_u.div_const (y₀ 0))
      exact ((tendsto_const_nhds.add ((tendsto_const_nhds.sub hlim_u).const_mul (r.p / r.c))).add
        (hlog.const_mul (r.delta / r.beta))).congr'
        (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hy.virusLoad_eq_of_targetCells hu_pos ht).symm)
    have hv_nonneg : 0 ≤ v_inf := ge_of_tendsto hlim_v
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hy.virusLoad_pos hv_pos ht).le)
    rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos'
    · rwa [← hv0] at hlim_v
    · exfalso
      obtain ⟨T, hT⟩ :=
        (hlim_v.eventually (Ici_mem_nhds (half_lt_self hv_pos'))).exists_forall_of_atTop
      set T₀ : ℝ := max T 0
      have hT0 : 0 ≤ T₀ := le_max_right T 0
      have hv_cont : ContinuousOn (fun s ↦ r.beta * y s 1) (Ici 0) :=
        continuousOn_const.mul (qss_coord_continuousOn hy.continuousOn 1)
      have hint_low : ∀ t ≥ T₀, r.beta * (v_inf / 2) * (t - T₀) ≤
          ∫ s in (0 : ℝ)..t, r.beta * y s 1 := fun t ht ↦ by
        have hi0T : IntervalIntegrable (fun s ↦ r.beta * y s 1) volume 0 T₀ :=
          (hv_cont.mono (by rw [uIcc_of_le hT0]; exact Icc_subset_Ici_self)).intervalIntegrable
        have hiTt : IntervalIntegrable (fun s ↦ r.beta * y s 1) volume T₀ t :=
          (hv_cont.mono (by rw [uIcc_of_le ht]; exact fun _ hs ↦ hT0.trans hs.1)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hi0T hiTt]
        have h1_nn : 0 ≤ ∫ s in (0 : ℝ)..T₀, r.beta * y s 1 :=
          intervalIntegral.integral_nonneg hT0 fun s hs ↦
            mul_nonneg r.beta_pos.le (hy.virusLoad_pos hv_pos hs.1).le
        have h2_ge : r.beta * (v_inf / 2) * (t - T₀) ≤ ∫ s in T₀..t, r.beta * y s 1 := by
          rw [show r.beta * (v_inf / 2) * (t - T₀) = ∫ _ in T₀..t, r.beta * (v_inf / 2) by
            simp only [intervalIntegral.integral_const, smul_eq_mul]; ring]
          exact intervalIntegral.integral_mono_on ht intervalIntegrable_const hiTt fun s hs ↦
            mul_le_mul_of_nonneg_left (hT s ((le_max_left T 0).trans hs.1)) r.beta_pos.le
        linarith
      have h_exp_lim : Tendsto (fun t ↦ y₀ 0 * Real.exp (-(r.beta * (v_inf / 2) * (t - T₀))))
          atTop (𝓝 0) := by
        have hlin := tendsto_atBot_add_const_right atTop (r.beta * (v_inf / 2) * T₀)
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos r.beta_pos
            (half_pos hv_pos'))))
        exact (by simpa only [Function.comp_def, id_eq, mul_zero] using
          (Real.tendsto_exp_atBot.comp hlin).const_mul (y₀ 0) :
            Tendsto (fun t ↦ y₀ 0 * Real.exp (-(r.beta * (v_inf / 2)) * t +
              r.beta * (v_inf / 2) * T₀)) atTop (𝓝 0)).congr fun t ↦ by ring_nf
      obtain ⟨t, ht_lt, ht0⟩ :=
        ((h_exp_lim.eventually (Iio_mem_nhds hu_inf_pos)).and (eventually_ge_atTop T₀)).exists
      have hu_le := hy.targetCells_eq_exp (hT0.trans ht0) ▸
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hint_low t ht0))) hu_pos.le
      linarith [hu_lt t (hT0.trans ht0)]

/-- Exact asymptotic final value of `U(t)` along any active QSS solution (`y₀ ∈ qssActiveSet`),
satisfying `0 < U_∞ < U_c` and given explicitly via `Real.lambertW`. -/
theorem IsQssSol.tendsto_targetCells {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssActiveSet) {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hy : IsQssSol r y₀ y) :
    0 < -(criticalTargetCells r) * Real.lambertW (-(reprodNumber r (y₀ 0) *
        Real.exp (-(reprodNumber r (y₀ 0) + (r.beta / r.delta) * y₀ 1)))) ∧
      -(criticalTargetCells r) * Real.lambertW (-(reprodNumber r (y₀ 0) *
        Real.exp (-(reprodNumber r (y₀ 0) + (r.beta / r.delta) * y₀ 1)))) <
        criticalTargetCells r ∧
      Tendsto (fun t ↦ y t 0) atTop (𝓝 (-(criticalTargetCells r) * Real.lambertW
        (-(reprodNumber r (y₀ 0) *
          Real.exp (-(reprodNumber r (y₀ 0) + (r.beta / r.delta) * y₀ 1)))))) := by
  have hy₀' := mem_qssActiveSet_iff.mp hy₀
  obtain ⟨u_inf, hu_inf_pos, _, hu_lt, hlim_u⟩ := qss_targetCells_tendsto_pos_of_active hy₀ hy
  have hlim_v := hy.tendsto_virusLoad_zero (qssActiveSet_subset_qssStateSet hy₀)
  have hu_lt_Uc : u_inf < criticalTargetCells r := by
    by_contra hle; push Not at hle
    have hge_v₀ : ∀ t ≥ (0 : ℝ), y₀ 1 ≤ y t 1 := fun t ht ↦ by
      rw [hy.virusLoad_eq_exp ht]
      refine le_mul_of_one_le_right hy₀'.2.le (Real.one_le_exp
        (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_))
      have hus : criticalTargetCells r ≤ y s 0 := hle.trans (hu_lt s hs.1).le
      rw [criticalTargetCells_def, div_le_iff₀ (mul_pos r.p_pos r.beta_pos)] at hus
      have hmul : r.delta ≤ r.p * r.beta / r.c * y s 0 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ r.c_pos]; linarith
      linarith
    linarith [ge_of_tendsto hlim_v (eventually_ge_atTop (0 : ℝ) |>.mono hge_v₀), hy₀'.2]
  set U_c := criticalTargetCells r
  set R₀ := reprodNumber r (y₀ 0)
  set K₀ := (r.beta / r.delta) * y₀ 1
  set z := u_inf / U_c
  have hUc_pos : 0 < U_c := criticalTargetCells_pos r
  have hz_pos : 0 < z := div_pos hu_inf_pos hUc_pos
  have hz_lt : z < 1 := (div_lt_one hUc_pos).mpr hu_lt_Uc
  have hR₀_pos : 0 < R₀ := by
    dsimp [R₀]; rw [reprodNumber_eq_div_criticalTargetCells]; exact div_pos hy₀'.1 hUc_pos
  have hlim_fi := ((hlim_u.add (hlim_v.const_mul (r.c / r.p))).sub
    (((Real.continuousAt_log hu_inf_pos.ne').tendsto.comp hlim_u).const_mul U_c))
  have heq_fi : u_inf - U_c * Real.log u_inf =
      y₀ 0 + (r.c / r.p) * y₀ 1 - U_c * Real.log (y₀ 0) := by
    simpa only [mul_zero, add_zero] using tendsto_nhds_unique hlim_fi
      (tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
        (hy.firstIntegral_eq hy₀'.1 ht).symm))
  have hlog_eq : Real.log z - z = Real.log R₀ - (R₀ + K₀) := by
    have hlog_u : Real.log u_inf - Real.log (y₀ 0) = Real.log z - Real.log R₀ := by
      rw [← Real.log_div hu_inf_pos.ne' hy₀'.1.ne', ← Real.log_div hz_pos.ne' hR₀_pos.ne']
      congr 1; dsimp [z, R₀, U_c]; rw [reprodNumber_eq_div_criticalTargetCells]
      field_simp [(criticalTargetCells_pos r).ne', hy₀'.1.ne']
    have hdiv := congrArg (· / U_c) heq_fi
    have hK₀_eq : (r.c / r.p) * y₀ 1 / U_c = K₀ := by
      dsimp [U_c, K₀]; rw [criticalTargetCells_def]
      field_simp [r.p_pos.ne', r.beta_pos.ne', r.c_pos.ne', r.delta_pos.ne']
    have hR₀_eq : y₀ 0 / U_c = R₀ := (reprodNumber_eq_div_criticalTargetCells r (y₀ 0)).symm
    rw [sub_div, sub_div, add_div, mul_div_cancel_left₀ _ hUc_pos.ne',
      mul_div_cancel_left₀ _ hUc_pos.ne', show u_inf / U_c = z from rfl, hR₀_eq, hK₀_eq] at hdiv
    linarith [hlog_u, hdiv]
  have hexp_eq : (-z) * Real.exp (-z) = -(R₀ * Real.exp (-(R₀ + K₀))) := by
    have h1 := congrArg Real.exp hlog_eq
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hz_pos, Real.exp_log hR₀_pos] at h1
    have h2 : z * Real.exp (-z) = R₀ * Real.exp (-(R₀ + K₀)) := by
      simpa only [div_eq_mul_inv, Real.exp_neg] using h1
    linarith
  have hW : Real.lambertW (-(R₀ * Real.exp (-(R₀ + K₀)))) = -z := by
    rw [← hexp_eq]; exact Real.lambertW_mul_exp_self (by linarith)
  have hu_eq : u_inf = -U_c * Real.lambertW (-(R₀ * Real.exp (-(R₀ + K₀)))) := by
    rw [hW]; dsimp [z]; field_simp [hUc_pos.ne']
  rw [← hu_eq]; exact ⟨hu_inf_pos, hu_lt_Uc, hlim_u⟩

/-! ### QSS Peak Time, Second Derivative, and Exact Time-to-Peak Integral -/

/-- Existence and uniqueness of the positive time `t_c` where `U(t_c) = U_c` when `U_c < u₀`
and `0 < v₀`. -/
theorem existsUnique_qssPeakTime (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    ∃! t_c : ℝ, 0 < t_c ∧ qssSol r (qssMkState u₀ v₀) t_c 0 = criticalTargetCells r := by
  let y₀ := qssMkState u₀ v₀
  have hy₀_act : y₀ ∈ qssActiveSet := by
    simp [y₀, mem_qssActiveSet_iff, (criticalTargetCells_pos r).trans hu, hv]
  have hy := (qssSol_spec r (qssActiveSet_subset_qssStateSet hy₀_act)).1
  obtain ⟨_, hu_lt, hlim⟩ := hy.tendsto_targetCells hy₀_act
  obtain ⟨T, hT_lt, hT_ge⟩ :=
    ((hlim.eventually (Iio_mem_nhds hu_lt)).and (eventually_ge_atTop (0 : ℝ))).exists
  have h0c : ContinuousOn (fun τ ↦ qssSol r y₀ τ 0) (Icc 0 T) :=
    qss_coord_continuousOn (hy.continuousOn.mono Icc_subset_Ici_self) 0
  have hmem : criticalTargetCells r ∈ Icc (qssSol r y₀ T 0) (qssSol r y₀ 0 0) := by
    simpa [y₀] using ⟨hT_lt.le, hu.le⟩
  obtain ⟨t_c, ht_mem, ht_eq⟩ := intermediate_value_Icc' hT_ge h0c hmem
  have ht_pos : 0 < t_c := lt_of_le_of_ne ht_mem.1 fun h0 ↦ by
    dsimp only at ht_eq; rw [← h0, qssSol_zero] at ht_eq
    exact hu.ne' (by simpa [y₀] using ht_eq)
  refine ⟨t_c, ⟨ht_pos, ht_eq⟩, fun t' ⟨ht'_pos, ht'_eq⟩ ↦ ?_⟩
  exact (hy.strictAnti_targetCells hy₀_act).injOn ht'_pos.le ht_pos.le (ht'_eq.trans ht_eq.symm)

/-- Unique viral load peak time `t_c > 0` for the QSS trajectory from `(u₀, v₀)` whenever
`U_c < u₀` and `0 < v₀` (and `0` otherwise). -/
noncomputable def qssPeakTime (r : TargetCellRates) (u₀ v₀ : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if h : criticalTargetCells r < u₀ ∧ 0 < v₀ then
    Classical.choose (existsUnique_qssPeakTime r h.1 h.2).exists
  else 0

/-- Definitional unfolding of `qssPeakTime`. -/
theorem qssPeakTime_def (r : TargetCellRates) (u₀ v₀ : ℝ) :
    qssPeakTime r u₀ v₀ =
      let _ := Classical.propDecidable
      if h : criticalTargetCells r < u₀ ∧ 0 < v₀ then
        Classical.choose (existsUnique_qssPeakTime r h.1 h.2).exists
      else 0 := rfl

/-- Positivity of `qssPeakTime r u₀ v₀` when `U_c < u₀` and `0 < v₀`. -/
theorem qssPeakTime_pos (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) : 0 < qssPeakTime r u₀ v₀ := by
  classical
  rw [qssPeakTime_def, dite_eq_left ⟨hu, hv⟩]
  exact (Classical.choose_spec (existsUnique_qssPeakTime r hu hv).exists).1

/-- At `t = qssPeakTime r u₀ v₀`, the target-cell count reaches `criticalTargetCells r`. -/
theorem qssSol_targetCells_at_qssPeakTime (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    qssSol r (qssMkState u₀ v₀) (qssPeakTime r u₀ v₀) 0 = criticalTargetCells r := by
  classical
  rw [qssPeakTime_def, dite_eq_left ⟨hu, hv⟩]
  exact (Classical.choose_spec (existsUnique_qssPeakTime r hu hv).exists).2

private theorem qssSol_active_spec (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    qssMkState u₀ v₀ ∈ qssActiveSet ∧
      IsQssSol r (qssMkState u₀ v₀) (qssSol r (qssMkState u₀ v₀)) := by
  have hy₀ : qssMkState u₀ v₀ ∈ qssActiveSet := by
    simp [mem_qssActiveSet_iff, (criticalTargetCells_pos r).trans hu, hv]
  exact ⟨hy₀, (qssSol_spec r (qssActiveSet_subset_qssStateSet hy₀)).1⟩

private theorem qss_drift_eq_reprodNumber (r : TargetCellRates) (u : ℝ) :
    r.p * r.beta / r.c * u - r.delta = (reprodNumber r u - 1) * r.delta := by
  rw [reprodNumber_def]; field_simp [r.c_pos.ne', r.delta_pos.ne']

/-- For `0 < t < qssPeakTime r u₀ v₀`, the QSS viral load has strictly positive derivative. -/
theorem qss_deriv_virusLoad_pos_of_lt (r : TargetCellRates) {u₀ v₀ t : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) (ht0 : 0 < t)
    (htc : t < qssPeakTime r u₀ v₀) :
    0 < deriv (fun τ ↦ qssSol r (qssMkState u₀ v₀) τ 1) t := by
  obtain ⟨hy₀, hy⟩ := qssSol_active_spec r hu hv
  rw [(hy.hasDerivAt_coords ht0).2.deriv, qss_drift_eq_reprodNumber]
  have hu_gt : criticalTargetCells r < qssSol r (qssMkState u₀ v₀) t 0 := by
    rw [← qssSol_targetCells_at_qssPeakTime r hu hv]
    exact hy.strictAnti_targetCells hy₀ ht0.le (qssPeakTime_pos r hu hv).le htc
  exact mul_pos (mul_pos (sub_pos.mpr ((one_lt_reprodNumber_iff r _).mp hu_gt)) r.delta_pos)
    (hy.virusLoad_pos (by simp [hv]) ht0.le)

/-- At `t = qssPeakTime r u₀ v₀`, the derivative of the QSS viral load vanishes. -/
theorem qss_deriv_virusLoad_at_peak (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    deriv (fun τ ↦ qssSol r (qssMkState u₀ v₀) τ 1) (qssPeakTime r u₀ v₀) = 0 := by
  obtain ⟨_, hy⟩ := qssSol_active_spec r hu hv
  rw [(hy.hasDerivAt_coords (qssPeakTime_pos r hu hv)).2.deriv, qss_drift_eq_reprodNumber,
    qssSol_targetCells_at_qssPeakTime r hu hv,
    (reprodNumber_eq_one_iff r (criticalTargetCells r)).mp rfl]
  ring

/-- For `qssPeakTime r u₀ v₀ < t`, the QSS viral load has strictly negative derivative. -/
theorem qss_deriv_virusLoad_neg_of_gt (r : TargetCellRates) {u₀ v₀ t : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) (htc : qssPeakTime r u₀ v₀ < t) :
    deriv (fun τ ↦ qssSol r (qssMkState u₀ v₀) τ 1) t < 0 := by
  obtain ⟨hy₀, hy⟩ := qssSol_active_spec r hu hv
  have ht0 : 0 < t := (qssPeakTime_pos r hu hv).trans htc
  rw [(hy.hasDerivAt_coords ht0).2.deriv, qss_drift_eq_reprodNumber]
  have hu_lt : qssSol r (qssMkState u₀ v₀) t 0 < criticalTargetCells r := by
    rw [← qssSol_targetCells_at_qssPeakTime r hu hv]
    exact hy.strictAnti_targetCells hy₀ (qssPeakTime_pos r hu hv).le ht0.le htc
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr
    ((reprodNumber_lt_one_iff r _).mp hu_lt)) r.delta_pos) (hy.virusLoad_pos (by simp [hv]) ht0.le)

/-- Strict global maximum of `V(t)` at `t = qssPeakTime r u₀ v₀` on `[0, ∞)`. -/
theorem qss_virusLoad_strictMax_at_peak (r : TargetCellRates) {u₀ v₀ t : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) (ht0 : 0 ≤ t)
    (hne : t ≠ qssPeakTime r u₀ v₀) :
    qssSol r (qssMkState u₀ v₀) t 1 < qssSol r (qssMkState u₀ v₀) (qssPeakTime r u₀ v₀) 1 := by
  obtain ⟨_, hy⟩ := qssSol_active_spec r hu hv
  set t_c := qssPeakTime r u₀ v₀
  have htc_pos := qssPeakTime_pos r hu hv
  have hv_cont := qss_coord_continuousOn hy.continuousOn 1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (fun τ ↦ qssSol r (qssMkState u₀ v₀) τ 1) (Icc 0 t_c) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t_c) (hv_cont.mono Icc_subset_Ici_self)
        fun τ hτ ↦ by
          have hτ' : τ ∈ Ioo 0 t_c := by rwa [interior_Icc] at hτ
          exact qss_deriv_virusLoad_pos_of_lt r hu hv hτ'.1 hτ'.2
    exact hmono ⟨ht0, hlt.le⟩ ⟨htc_pos.le, le_rfl⟩ hlt
  · have hanti : StrictAntiOn (fun τ ↦ qssSol r (qssMkState u₀ v₀) τ 1) (Ici t_c) :=
      strictAntiOn_of_deriv_neg (convex_Ici t_c) (hv_cont.mono (Ici_subset_Ici.mpr htc_pos.le))
        fun τ hτ ↦ by
          have hτ' : t_c < τ := by rwa [interior_Ici] at hτ
          exact qss_deriv_virusLoad_neg_of_gt r hu hv hτ'
    exact hanti le_rfl hgt.le hgt

/-- Exact value of the QSS viral load at peak time `t_c = qssPeakTime r u₀ v₀`. -/
theorem qss_virusLoad_at_peak (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    qssSol r (qssMkState u₀ v₀) (qssPeakTime r u₀ v₀) 1 =
      v₀ + (r.p / r.c) * u₀ - (r.delta / r.beta) * (Real.log (reprodNumber r u₀) + 1) := by
  obtain ⟨_, hy⟩ := qssSol_active_spec r hu hv
  have hu₀_pos : 0 < u₀ := (criticalTargetCells_pos r).trans hu
  have heq := hy.virusLoad_eq_of_targetCells (by simp [hu₀_pos]) (qssPeakTime_pos r hu hv).le
  rw [qssSol_targetCells_at_qssPeakTime r hu hv] at heq
  simp only [qssMkState_apply_zero, qssMkState_apply_one] at heq
  have hlog : Real.log (criticalTargetCells r / u₀) = -Real.log (reprodNumber r u₀) := by
    rw [reprodNumber_eq_div_criticalTargetCells, ← Real.log_inv, inv_div]
  have hUc : (r.p / r.c) * criticalTargetCells r = r.delta / r.beta := by
    rw [criticalTargetCells_def]; field_simp [r.p_pos.ne', r.c_pos.ne', r.beta_pos.ne']
  rw [heq, hlog]; linarith [hUc]

/-- Second derivative of the QSS viral load at `t_c = qssPeakTime r u₀ v₀`. -/
theorem qss_secondDeriv_virusLoad_at_peak (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    HasDerivAt
      (fun t ↦ (r.p * r.beta / r.c * qssSol r (qssMkState u₀ v₀) t 0 - r.delta) *
        qssSol r (qssMkState u₀ v₀) t 1)
      (-(r.p * r.beta ^ 2 / r.c) * qssSol r (qssMkState u₀ v₀) (qssPeakTime r u₀ v₀) 0 *
        (qssSol r (qssMkState u₀ v₀) (qssPeakTime r u₀ v₀) 1) ^ 2)
      (qssPeakTime r u₀ v₀) := by
  obtain ⟨_, hy⟩ := qssSol_active_spec r hu hv
  set t_c := qssPeakTime r u₀ v₀
  have hc := hy.hasDerivAt_coords (qssPeakTime_pos r hu hv)
  have hd_fac := ((hc.1.const_mul (r.p * r.beta / r.c)).sub_const r.delta).mul hc.2
  have hvan : r.p * r.beta / r.c * qssSol r (qssMkState u₀ v₀) t_c 0 - r.delta = 0 := by
    rw [qssSol_targetCells_at_qssPeakTime r hu hv, criticalTargetCells_def]
    field_simp [r.c_pos.ne', r.p_pos.ne', r.beta_pos.ne']; ring
  convert hd_fac using 1
  rw [hvan, zero_mul, add_zero]; ring

/-- Exact integral formula for the QSS peak time:
`(1 / δ) ∫_{R₀⁻¹}^1 (u ((β / δ) v₀ + R₀ (1 - u) + ln u))⁻¹ du`. -/
noncomputable def qssPeakTimeIntegral (r : TargetCellRates) (u₀ v₀ : ℝ) : ℝ :=
  (1 / r.delta) * ∫ u in (reprodNumber r u₀)⁻¹..1,
    1 / (u * ((r.beta / r.delta) * v₀ + reprodNumber r u₀ * (1 - u) + Real.log u))

/-- Definitional unfolding of `qssPeakTimeIntegral`. -/
theorem qssPeakTimeIntegral_def (r : TargetCellRates) (u₀ v₀ : ℝ) :
    qssPeakTimeIntegral r u₀ v₀ =
      (1 / r.delta) * ∫ u in (reprodNumber r u₀)⁻¹..1,
        1 / (u * ((r.beta / r.delta) * v₀ + reprodNumber r u₀ * (1 - u) + Real.log u)) := rfl

private theorem qss_phi_strictAntiOn {R : ℝ} (hR : 1 < R) :
    StrictAntiOn (fun u ↦ R * (1 - u) + Real.log u) (Icc R⁻¹ 1) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  refine strictAntiOn_of_deriv_neg (convex_Icc R⁻¹ 1) ?_ fun u hu ↦ ?_
  · refine (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add
      (Real.continuousOn_log.mono fun x hx ↦ (inv_pos.mpr hR_pos |>.trans_le hx.1).ne')
  · rw [interior_Icc] at hu
    have hu_pos : 0 < u := (inv_pos.mpr hR_pos).trans hu.1
    have hd : HasDerivAt (fun x ↦ R * (1 - x) + Real.log x) (-R + u⁻¹) u := by
      convert (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).const_mul R).add
        (Real.hasDerivAt_log hu_pos.ne') using 1; ring
    rw [hd.deriv]
    have hinv_lt : u⁻¹ < R := (inv_lt_comm₀ hu_pos hR_pos).mpr hu.1
    linarith

private theorem qss_integrand_pos_of_mem_Icc {k R u : ℝ} (hk : 0 < k) (hR : 1 < R)
    (hu : u ∈ Icc R⁻¹ 1) :
    k ≤ k + R * (1 - u) + Real.log u ∧ 0 < u * (k + R * (1 - u) + Real.log u) := by
  have hphi : 0 ≤ R * (1 - u) + Real.log u := by
    simpa using (qss_phi_strictAntiOn hR).antitoneOn hu
      (right_mem_Icc.mpr (inv_le_one_of_one_le₀ hR.le)) hu.2
  have hu_pos : 0 < u := (inv_pos.mpr (zero_lt_one.trans hR)).trans_le hu.1
  exact ⟨by linarith, mul_pos hu_pos (by linarith)⟩

private theorem qss_integrand_continuousOn {k R : ℝ} (hk : 0 < k) (hR : 1 < R) :
    ContinuousOn (fun u ↦ 1 / (u * (k + R * (1 - u) + Real.log u))) (Icc R⁻¹ 1) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  refine continuousOn_const.div ?_ fun u hu ↦ (qss_integrand_pos_of_mem_Icc hk hR hu).2.ne'
  refine continuousOn_id.mul ((continuousOn_const.add
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).add
    (Real.continuousOn_log.mono fun u hu ↦ (inv_pos.mpr hR_pos |>.trans_le hu.1).ne'))

/-- For `U_c < u₀` and `0 < v₀`, `qssPeakTime r u₀ v₀` equals `qssPeakTimeIntegral r u₀ v₀`. -/
theorem qssPeakTime_eq_integral (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    qssPeakTime r u₀ v₀ = qssPeakTimeIntegral r u₀ v₀ := by
  obtain ⟨hy₀, hy⟩ := qssSol_active_spec r hu hv
  set t_c := qssPeakTime r u₀ v₀
  set R := reprodNumber r u₀
  set k := (r.beta / r.delta) * v₀
  have hR : 1 < R := (one_lt_reprodNumber_iff r u₀).mp hu
  have hk : 0 < k := mul_pos (div_pos r.beta_pos r.delta_pos) hv
  have hu₀_pos : 0 < u₀ := (criticalTargetCells_pos r).trans hu
  have htc_pos := qssPeakTime_pos r hu hv
  let g : ℝ → ℝ := fun u ↦ 1 / (u * (k + R * (1 - u) + Real.log u))
  have hg_cont : ContinuousOn g (Icc R⁻¹ 1) := qss_integrand_continuousOn hk hR
  have hg_u : ContinuousOn g (uIcc R⁻¹ 1) := by rwa [uIcc_of_le (inv_le_one_of_one_le₀ hR.le)]
  let F : ℝ → ℝ := fun s ↦ (1 / r.delta) * ∫ u in s..1, g u
  have hF_cont : ContinuousOn F (Icc R⁻¹ 1) := by
    have hprim : ContinuousOn (fun s ↦ ∫ u in R⁻¹..s, g u) (Icc R⁻¹ 1) := by
      simpa only [uIcc_of_le (inv_le_one_of_one_le₀ hR.le)] using
        intervalIntegral.continuousOn_primitive_interval' hg_u.intervalIntegrable left_mem_uIcc
    have hsub : ContinuousOn (fun s ↦ (1 / r.delta) * ((∫ u in R⁻¹..1, g u) - ∫ u in R⁻¹..s, g u))
        (Icc R⁻¹ 1) :=
      continuousOn_const.mul (continuousOn_const.sub hprim)
    refine hsub.congr fun s hs ↦ ?_
    have hi1 : IntervalIntegrable g volume R⁻¹ s :=
      (hg_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have hi2 : IntervalIntegrable g volume s 1 :=
      (hg_cont.mono (by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1)).intervalIntegrable
    dsimp [F]; rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
  have hF_deriv : ∀ s ∈ Ioo R⁻¹ 1, HasDerivAt F ((1 / r.delta) * (-g s)) s := fun s hs ↦
    (intervalIntegral.integral_hasDerivAt_left
      (hg_cont.mono (by rw [uIcc_of_le hs.2.le]; exact Icc_subset_Icc_left hs.1.le)
        |>.intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Ioo_subset_Icc_self) s hs)
      ((hg_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hs))).const_mul
      (1 / r.delta)
  let u_fn : ℝ → ℝ := fun τ ↦ qssSol r (qssMkState u₀ v₀) τ 0 / u₀
  have hu_maps : MapsTo u_fn (Icc 0 t_c) (Icc R⁻¹ 1) := fun τ hτ ↦ by
    have hanti := (hy.strictAnti_targetCells hy₀).antitoneOn
    have hlo : criticalTargetCells r ≤ qssSol r (qssMkState u₀ v₀) τ 0 := by
      rw [← qssSol_targetCells_at_qssPeakTime r hu hv]; exact hanti hτ.1 htc_pos.le hτ.2
    have hhi : qssSol r (qssMkState u₀ v₀) τ 0 ≤ u₀ := by simpa using hanti le_rfl hτ.1 hτ.1
    refine ⟨?_, (div_le_one hu₀_pos).mpr hhi⟩
    dsimp [R, u_fn]; rw [reprodNumber_eq_div_criticalTargetCells, inv_div]
    exact div_le_div_of_nonneg_right hlo hu₀_pos.le
  let G : ℝ → ℝ := fun τ ↦ F (u_fn τ) - τ
  have hG_cont : ContinuousOn G (Icc 0 t_c) :=
    (hF_cont.comp ((qss_coord_continuousOn (hy.continuousOn.mono Icc_subset_Ici_self) 0).div_const
      u₀) hu_maps).sub continuousOn_id
  have hG_deriv : ∀ τ ∈ Ioo 0 t_c, HasDerivAt G 0 τ := fun τ hτ ↦ by
    have hanti := hy.strictAnti_targetCells hy₀
    have hlo : criticalTargetCells r < qssSol r (qssMkState u₀ v₀) τ 0 := by
      rw [← qssSol_targetCells_at_qssPeakTime r hu hv]; exact hanti hτ.1.le htc_pos.le hτ.2
    have hhi : qssSol r (qssMkState u₀ v₀) τ 0 < u₀ := by simpa using hanti le_rfl hτ.1.le hτ.1
    have hu_mem : u_fn τ ∈ Ioo R⁻¹ 1 := by
      refine ⟨?_, (div_lt_one hu₀_pos).mpr hhi⟩
      dsimp [R, u_fn]; rw [reprodNumber_eq_div_criticalTargetCells, inv_div]
      exact div_lt_div_of_pos_right hlo hu₀_pos
    have hcomp := (hF_deriv (u_fn τ) hu_mem).comp τ ((hy.hasDerivAt_coords hτ.1).1.div_const u₀)
    have huτ_pos : qssSol r (qssMkState u₀ v₀) τ 0 ≠ 0 :=
      (hy.targetCells_pos (by simp [hu₀_pos]) hτ.1.le).ne'
    have hvτ_pos : qssSol r (qssMkState u₀ v₀) τ 1 ≠ 0 :=
      (hy.virusLoad_pos (by simp [hv]) hτ.1.le).ne'
    have hv_rel : k + R * (1 - u_fn τ) + Real.log (u_fn τ) =
        (r.beta / r.delta) * qssSol r (qssMkState u₀ v₀) τ 1 := by
      have hveq := hy.virusLoad_eq_of_targetCells (by simp [hu₀_pos]) hτ.1.le
      simp only [qssMkState_apply_zero, qssMkState_apply_one] at hveq
      have hmul := congrArg ((r.beta / r.delta) * ·) hveq
      dsimp [u_fn, k, R]; rw [reprodNumber_def]
      field_simp [r.delta_pos.ne', r.c_pos.ne', r.beta_pos.ne', hu₀_pos.ne', huτ_pos] at hmul ⊢
      linarith
    have hF_one : (1 / r.delta) * (-g (u_fn τ)) *
        (-(r.beta * qssSol r (qssMkState u₀ v₀) τ 0 * qssSol r (qssMkState u₀ v₀) τ 1) / u₀) =
        1 := by
      dsimp [g]; rw [hv_rel]; dsimp [u_fn]
      field_simp [r.delta_pos.ne', r.beta_pos.ne', hu₀_pos.ne', huτ_pos, hvτ_pos]
    have hd := (hcomp.sub (hasDerivAt_id τ)).congr_deriv (by rw [hF_one, sub_self])
    exact hd
  have hG_const := is_const_of_deriv_eq_zero_Icc hG_cont hG_deriv
    (left_mem_Icc.mpr htc_pos.le) (right_mem_Icc.mpr htc_pos.le)
  have hG0 : G 0 = 0 := by simp [G, F, u_fn, div_self hu₀_pos.ne']
  have hrat : u_fn t_c = R⁻¹ := by
    dsimp [u_fn, R]
    rw [qssSol_targetCells_at_qssPeakTime r hu hv, reprodNumber_eq_div_criticalTargetCells, inv_div]
  have hGtc : G t_c = qssPeakTimeIntegral r u₀ v₀ - t_c := by
    dsimp [G, F]; rw [hrat, qssPeakTimeIntegral_def]
  linarith [hG_const, hG0, hGtc]

/-! ### Monotonicity, Continuity, Upper Bound, Blow-up, and Small-`V` Monotonicity in `R` -/

/-- `qssPeakTime r u₀` is strictly decreasing in `v₀ > 0` whenever `U_c < u₀`. -/
theorem qssPeakTime_strictAnti_virusLoad (r : TargetCellRates) {u₀ v₁ v₂ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv₁ : 0 < v₁) (hv₁₂ : v₁ < v₂) :
    qssPeakTime r u₀ v₂ < qssPeakTime r u₀ v₁ := by
  have hv₂ : 0 < v₂ := hv₁.trans hv₁₂
  rw [qssPeakTime_eq_integral r hu hv₁, qssPeakTime_eq_integral r hu hv₂,
    qssPeakTimeIntegral_def, qssPeakTimeIntegral_def]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr r.delta_pos)
  set R := reprodNumber r u₀
  have hR : 1 < R := (one_lt_reprodNumber_iff r u₀).mp hu
  have hRinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hk₁ : 0 < (r.beta / r.delta) * v₁ := mul_pos (div_pos r.beta_pos r.delta_pos) hv₁
  have hk₂ : 0 < (r.beta / r.delta) * v₂ := mul_pos (div_pos r.beta_pos r.delta_pos) hv₂
  have hk₁₂ : (r.beta / r.delta) * v₁ < (r.beta / r.delta) * v₂ :=
    mul_lt_mul_of_pos_left hv₁₂ (div_pos r.beta_pos r.delta_pos)
  have hpt : ∀ u ∈ Icc R⁻¹ 1,
      1 / (u * ((r.beta / r.delta) * v₂ + R * (1 - u) + Real.log u)) <
        1 / (u * ((r.beta / r.delta) * v₁ + R * (1 - u) + Real.log u)) := fun u hu' ↦
    one_div_lt_one_div_of_lt (qss_integrand_pos_of_mem_Icc hk₁ hR hu').2
      (mul_lt_mul_of_pos_left (by linarith) ((inv_pos.mpr (zero_lt_one.trans hR)).trans_le hu'.1))
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hRinv
    (qss_integrand_continuousOn hk₂ hR) (qss_integrand_continuousOn hk₁ hR)
    (fun u hu' ↦ (hpt u (Ioc_subset_Icc_self hu')).le)
    ⟨1, right_mem_Icc.mpr hRinv.le, hpt 1 (right_mem_Icc.mpr hRinv.le)⟩

private theorem continuousOn_qssIntegral_prod :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ u in p.2⁻¹..1, 1 / (u * (p.1 + p.2 * (1 - u) + Real.log u)))
      (Ioi 0 ×ˢ Ioi 1) := by
  intro ⟨k₀, R₀⟩ ⟨hk₀, hR₀⟩
  have hk₀' : 0 < k₀ := hk₀
  have hR₀' : 1 < R₀ := hR₀
  have hkR₀ : (k₀, R₀) ∈ Ioi (0 : ℝ) ×ˢ Ioi (1 : ℝ) := ⟨hk₀, hR₀⟩
  rw [ContinuousWithinAt, (isOpen_Ioi.prod isOpen_Ioi).nhdsWithin_eq hkR₀]
  set k_lo := k₀ / 2; set R_lo := (1 + R₀) / 2; set R_hi := R₀ + 1
  have hk_lo_pos : 0 < k_lo := half_pos hk₀'
  have hR_lo_gt : 1 < R_lo := by dsimp [R_lo]; linarith
  have hR_hi_pos : 0 < R_hi := by dsimp [R_hi]; linarith
  let N : Set (ℝ × ℝ) := Icc k_lo (k₀ + 1) ×ˢ Icc R_lo R_hi
  have hN_nhds : N ∈ 𝓝 (k₀, R₀) := prod_mem_nhds
    (Icc_mem_nhds (by dsimp [k_lo]; linarith) (by linarith))
    (Icc_mem_nhds (by dsimp [R_lo]; linarith) (by dsimp [R_hi]; linarith))
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦ (1 - p.2⁻¹) / (((1 - p.2⁻¹) * s + p.2⁻¹) *
    (p.1 + p.2 * (1 - ((1 - p.2⁻¹) * s + p.2⁻¹)) + Real.log ((1 - p.2⁻¹) * s + p.2⁻¹)))
  have hF_meas : ∀ᶠ p in 𝓝 (k₀, R₀), AEStronglyMeasurable (F p) (volume.restrict (Ι 0 1)) := by
    refine Filter.mem_of_superset hN_nhds fun p hp ↦ ?_
    have hk_p : 0 < p.1 := hk_lo_pos.trans_le hp.1.1
    have hR_p : 1 < p.2 := hR_lo_gt.trans_le hp.2.1
    have hc : 0 < 1 - p.2⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hR_p)
    have hu_mem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - p.2⁻¹) * s + p.2⁻¹ ∈ Icc p.2⁻¹ 1 := fun s hs ↦
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hcont : ContinuousOn (F p) (Icc 0 1) := by
      have hu_c : ContinuousOn (fun s ↦ (1 - p.2⁻¹) * s + p.2⁻¹) (Icc 0 1) :=
        (continuousOn_const.mul continuousOn_id).add continuousOn_const
      refine continuousOn_const.div (hu_c.mul ((continuousOn_const.add
        (continuousOn_const.mul (continuousOn_const.sub hu_c))).add
        (Real.continuousOn_log.comp hu_c fun s hs ↦
          ((inv_pos.mpr (zero_lt_one.trans hR_p)).trans_le (hu_mem s hs).1).ne'))) fun s hs ↦
        (qss_integrand_pos_of_mem_Icc hk_p hR_p (hu_mem s hs)).2.ne'
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl)
  have hF_bound : ∀ᶠ p in 𝓝 (k₀, R₀),
      ∀ᵐ s ∂volume, s ∈ Ι 0 1 → ‖F p s‖ ≤ (R_hi⁻¹ * k_lo)⁻¹ := by
    refine Filter.mem_of_superset hN_nhds fun p hp ↦ ae_of_all volume fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hk_p : 0 < p.1 := hk_lo_pos.trans_le hp.1.1
    have hR_p : 1 < p.2 := hR_lo_gt.trans_le hp.2.1
    set u := (1 - p.2⁻¹) * s + p.2⁻¹
    have hc_pos : 0 < 1 - p.2⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hR_p)
    have hu_mem : u ∈ Icc p.2⁻¹ 1 := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hden_ge : R_hi⁻¹ * k_lo ≤ u * (p.1 + p.2 * (1 - u) + Real.log u) :=
      mul_le_mul ((inv_anti₀ (zero_lt_one.trans hR_p) hp.2.2).trans hu_mem.1)
        (hp.1.1.trans (qss_integrand_pos_of_mem_Icc hk_p hR_p hu_mem).1) hk_lo_pos.le
        ((inv_nonneg.mpr hR_hi_pos.le).trans ((inv_anti₀ (zero_lt_one.trans hR_p)
          hp.2.2).trans hu_mem.1))
    have hden_pos : 0 < u * (p.1 + p.2 * (1 - u) + Real.log u) :=
      (mul_pos (inv_pos.mpr hR_hi_pos) hk_lo_pos).trans_le hden_ge
    rw [Real.norm_of_nonneg (div_nonneg hc_pos.le hden_pos.le)]
    calc (1 - p.2⁻¹) / (u * (p.1 + p.2 * (1 - u) + Real.log u))
        ≤ 1 / (u * (p.1 + p.2 * (1 - u) + Real.log u)) :=
          div_le_div_of_nonneg_right (by linarith [inv_pos.mpr (zero_lt_one.trans hR_p)])
            hden_pos.le
      _ ≤ (R_hi⁻¹ * k_lo)⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (mul_pos (inv_pos.mpr hR_hi_pos) hk_lo_pos) hden_ge
  have hF_cont : ∀ᵐ s ∂volume, s ∈ Ι 0 1 → ContinuousAt (fun p ↦ F p s) (k₀, R₀) :=
    ae_of_all volume fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      have hR₀_ne : R₀ ≠ 0 := (zero_lt_one.trans hR₀').ne'
      set u₀ := (1 - R₀⁻¹) * s + R₀⁻¹
      have hc : 0 < 1 - R₀⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hR₀')
      have hu₀_mem : u₀ ∈ Icc R₀⁻¹ 1 := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      have hu₀_pos : 0 < u₀ := (inv_pos.mpr (zero_lt_one.trans hR₀')).trans_le hu₀_mem.1
      have hinv : ContinuousAt (fun p : ℝ × ℝ ↦ p.2⁻¹) (k₀, R₀) :=
        continuousAt_snd.inv₀ hR₀_ne
      have hc_cont : ContinuousAt (fun p : ℝ × ℝ ↦ 1 - p.2⁻¹) (k₀, R₀) :=
        continuousAt_const.sub hinv
      have hu_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (1 - p.2⁻¹) * s + p.2⁻¹) (k₀, R₀) :=
        (hc_cont.mul continuousAt_const).add hinv
      exact hc_cont.div
        (hu_cont.mul ((continuousAt_fst.add
          (continuousAt_snd.mul (continuousAt_const.sub hu_cont))).add
          ((Real.continuousAt_log hu₀_pos.ne').comp_of_eq hu_cont rfl)))
        (qss_integrand_pos_of_mem_Icc hk₀' hR₀' hu₀_mem).2.ne'
  have hlim_F := intervalIntegral.continuousAt_of_dominated_interval hF_meas hF_bound
    intervalIntegrable_const hF_cont
  have hev_eq : (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, F p s) =ᶠ[𝓝 (k₀, R₀)]
      (fun p : ℝ × ℝ ↦ ∫ u in p.2⁻¹..1, 1 / (u * (p.1 + p.2 * (1 - u) + Real.log u))) := by
    refine Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hkR₀) fun p _ ↦ ?_
    rw [Set.mem_ofPred_eq]; dsimp only
    have hsm : (fun s ↦ F p s) = fun s ↦ (1 - p.2⁻¹) •
        (1 / (((1 - p.2⁻¹) * s + p.2⁻¹) * (p.1 + p.2 * (1 - ((1 - p.2⁻¹) * s + p.2⁻¹)) +
          Real.log ((1 - p.2⁻¹) * s + p.2⁻¹)))) := funext fun s ↦ by
      dsimp only [F]; rw [smul_eq_mul, mul_one_div]
    rw [hsm, intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_mul_add
        (fun u ↦ 1 / (u * (p.1 + p.2 * (1 - u) + Real.log u))) (1 - p.2⁻¹) p.2⁻¹]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
  exact hlim_F.congr_of_eventuallyEq hev_eq.symm

/-- Continuity of `v₀ ↦ qssPeakTime r u₀ v₀` on `Ioi 0` when `U_c < u₀`. -/
theorem qssPeakTime_continuousOn_virusLoad (r : TargetCellRates) {u₀ : ℝ}
    (hu : criticalTargetCells r < u₀) :
    ContinuousOn (fun v₀ ↦ qssPeakTime r u₀ v₀) (Ioi 0) := by
  have hmaps : MapsTo (fun v₀ ↦ ((r.beta / r.delta) * v₀, reprodNumber r u₀))
      (Ioi 0) (Ioi 0 ×ˢ Ioi 1) :=
    fun v₀ hv₀ ↦ ⟨mul_pos (div_pos r.beta_pos r.delta_pos) hv₀,
      (one_lt_reprodNumber_iff r u₀).mp hu⟩
  exact (continuousOn_const.mul (continuousOn_qssIntegral_prod.comp
    ((continuousOn_const.mul continuousOn_id).prodMk continuousOn_const) hmaps)).congr
    fun v₀ hv₀ ↦ qssPeakTime_eq_integral r hu hv₀

/-- Continuity of `η ↦ qssPeakTime (r.inhibit 0 η ...) u₀ v₀` on `Ico 0 (1 - U_c / u₀)`. -/
theorem qssPeakTime_continuousOn_inhibit_p (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    ContinuousOn
      (fun η ↦
        let _ := Classical.propDecidable
        if h : η < 1 then qssPeakTime (r.inhibit 0 η zero_lt_one h) u₀ v₀ else 0)
      (Ico 0 (1 - criticalTargetCells r / u₀)) := by
  have hu₀_pos : 0 < u₀ := (criticalTargetCells_pos r).trans hu
  have hk : 0 < (r.beta / r.delta) * v₀ := mul_pos (div_pos r.beta_pos r.delta_pos) hv
  have hmaps : MapsTo (fun η ↦ ((r.beta / r.delta) * v₀, (1 - η) * reprodNumber r u₀))
      (Ico 0 (1 - criticalTargetCells r / u₀)) (Ioi 0 ×ˢ Ioi 1) := by
    intro η hη; refine ⟨hk, ?_⟩
    rw [reprodNumber_eq_div_criticalTargetCells]
    have hmul : criticalTargetCells r / u₀ * (u₀ / criticalTargetCells r) <
        (1 - η) * (u₀ / criticalTargetCells r) :=
      mul_lt_mul_of_pos_right (by linarith [hη.2]) (div_pos hu₀_pos (criticalTargetCells_pos r))
    have h1 : criticalTargetCells r / u₀ * (u₀ / criticalTargetCells r) = 1 := by
      field_simp [hu₀_pos.ne', (criticalTargetCells_pos r).ne']
    rwa [h1] at hmul
  have hcont : ContinuousOn (fun η ↦ (1 / r.delta) *
      ∫ u in ((1 - η) * reprodNumber r u₀)⁻¹..1,
        1 / (u * ((r.beta / r.delta) * v₀ + ((1 - η) * reprodNumber r u₀) * (1 - u) +
          Real.log u)))
      (Ico 0 (1 - criticalTargetCells r / u₀)) :=
    continuousOn_const.mul (continuousOn_qssIntegral_prod.comp
      (continuousOn_const.prodMk ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))
      hmaps)
  refine hcont.congr fun η hη ↦ ?_
  have hη_lt : η < 1 := by linarith [hη.2, div_pos (criticalTargetCells_pos r) hu₀_pos]
  classical
  dsimp only
  rw [dite_eq_left hη_lt]
  have hR_η : reprodNumber (r.inhibit 0 η zero_lt_one hη_lt) u₀ =
      (1 - η) * reprodNumber r u₀ := by
    rw [reprodNumber_def, reprodNumber_def]; simp; ring
  have hu_η : criticalTargetCells (r.inhibit 0 η zero_lt_one hη_lt) < u₀ := by
    rw [one_lt_reprodNumber_iff, hR_η]; exact (hmaps hη).2
  rw [qssPeakTime_eq_integral _ hu_η hv, qssPeakTimeIntegral_def, hR_η]; simp

/-- Elementary upper bound `qssPeakTime r u₀ v₀ ≤ (u₀ - U_c) / (β * U_c * v₀)`. -/
theorem qssPeakTime_le_sub_div (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    qssPeakTime r u₀ v₀ ≤ (u₀ - criticalTargetCells r) / (r.beta * criticalTargetCells r * v₀) := by
  rw [qssPeakTime_eq_integral r hu hv, qssPeakTimeIntegral_def]
  set R := reprodNumber r u₀; set k := (r.beta / r.delta) * v₀
  have hR : 1 < R := (one_lt_reprodNumber_iff r u₀).mp hu
  have hk : 0 < k := mul_pos (div_pos r.beta_pos r.delta_pos) hv
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hi : IntervalIntegrable (fun u ↦ 1 / (u * (k + R * (1 - u) + Real.log u))) volume R⁻¹ 1 :=
    ((qss_integrand_continuousOn hk hR).mono
      (by rw [uIcc_of_le (inv_le_one_of_one_le₀ hR.le)])).intervalIntegrable
  have hbd : ∀ u ∈ Icc R⁻¹ 1, 1 / (u * (k + R * (1 - u) + Real.log u)) ≤ (R⁻¹ * k)⁻¹ :=
    fun u hu' ↦ by
      have hden := mul_le_mul hu'.1 (qss_integrand_pos_of_mem_Icc hk hR hu').1 hk.le
        ((inv_pos.mpr hR_pos).le.trans hu'.1)
      simpa only [one_div] using inv_anti₀ (mul_pos (inv_pos.mpr hR_pos) hk) hden
  have hmono := intervalIntegral.integral_mono_on (inv_le_one_of_one_le₀ hR.le) hi
    intervalIntegrable_const hbd
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have heq : 1 / r.delta * ((1 - R⁻¹) * (R⁻¹ * k)⁻¹) =
      (u₀ - criticalTargetCells r) / (r.beta * criticalTargetCells r * v₀) := by
    dsimp [R, k]; rw [reprodNumber_eq_div_criticalTargetCells]
    field_simp [r.delta_pos.ne', r.beta_pos.ne', (criticalTargetCells_pos r).ne',
      ((criticalTargetCells_pos r).trans hu).ne', hv.ne']
  exact (mul_le_mul_of_nonneg_left hmono (one_div_pos.mpr r.delta_pos).le).trans_eq heq

private theorem integral_one_div_add_mul_one_sub {k α c : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hc : c ≤ 1) :
    ∫ u in c..1, 1 / (k + α * (1 - u)) = α⁻¹ * (Real.log (k + α * (1 - c)) - Real.log k) := by
  have hpos : ∀ u ∈ uIcc c 1, 0 < k + α * (1 - u) := fun u hu ↦ by
    rw [uIcc_of_le hc] at hu; nlinarith [hu.2]
  have hf_cont : ContinuousOn (fun u ↦ 1 / (k + α * (1 - u))) (uIcc c 1) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id))) fun u hu ↦ (hpos u hu).ne'
  have hF_deriv : ∀ u ∈ uIcc c 1,
      HasDerivAt (fun x ↦ -α⁻¹ * Real.log (k + α * (1 - x))) (1 / (k + α * (1 - u))) u :=
    fun u hu ↦ by
      have hd_arg : HasDerivAt (fun x ↦ k + α * (1 - x)) (-α) u := by
        convert (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).const_mul α).const_add k
          using 1; ring
      convert (hd_arg.log (hpos u hu).ne').const_mul (-α⁻¹) using 1
      field_simp [hα.ne', (hpos u hu).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hf_cont.intervalIntegrable]
  simp only [sub_self, mul_zero, add_zero]; ring

private theorem qssPeakTime_integral_lower_bound {k R c : ℝ} (hk : 0 < k) (hR : 1 < R)
    (hRc : R⁻¹ ≤ c) (hc : c ≤ 1) :
    (R - 1)⁻¹ * (Real.log (k + (R - 1) * (1 - c)) - Real.log k) ≤
      ∫ u in R⁻¹..1, 1 / (u * (k + R * (1 - u) + Real.log u)) := by
  have hg_int : IntervalIntegrable (fun u ↦ 1 / (u * (k + R * (1 - u) + Real.log u)))
      volume R⁻¹ 1 :=
    ((qss_integrand_continuousOn hk hR).mono (by rw [uIcc_of_le (inv_le_one_of_one_le₀ hR.le)]))
      |>.intervalIntegrable
  have h_sub : ∫ u in c..1, 1 / (u * (k + R * (1 - u) + Real.log u)) ≤
      ∫ u in R⁻¹..1, 1 / (u * (k + R * (1 - u) + Real.log u)) :=
    intervalIntegral.integral_mono_interval hRc hc le_rfl
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu ↦
        div_nonneg zero_le_one (qss_integrand_pos_of_mem_Icc hk hR (Ioc_subset_Icc_self hu)).2.le))
      hg_int
  have h_mono : ∫ u in c..1, 1 / (k + (R - 1) * (1 - u)) ≤
      ∫ u in c..1, 1 / (u * (k + R * (1 - u) + Real.log u)) := by
    have hg_cont : ContinuousOn (fun u ↦ 1 / (k + (R - 1) * (1 - u))) (Icc c 1) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id))) fun u hu ↦
          (show 0 < k + (R - 1) * (1 - u) by nlinarith [sub_pos.mpr hR, hu.2]).ne'
    refine intervalIntegral.integral_mono_on hc
      (hg_cont.mono (by rw [uIcc_of_le hc])).intervalIntegrable
      ((qss_integrand_continuousOn hk hR).mono
        (by rw [uIcc_of_le hc]; exact Icc_subset_Icc_left hRc)).intervalIntegrable
      fun u hu ↦ ?_
    have hu' := Icc_subset_Icc_left hRc hu
    have hden_pos := (qss_integrand_pos_of_mem_Icc hk hR hu').2
    have hlog_le := Real.log_le_sub_one_of_pos ((inv_pos.mpr (zero_lt_one.trans hR)).trans_le hu'.1)
    have hden_le : u * (k + R * (1 - u) + Real.log u) ≤ k + (R - 1) * (1 - u) := calc
      u * (k + R * (1 - u) + Real.log u) ≤ 1 * (k + R * (1 - u) + Real.log u) :=
        mul_le_mul_of_nonneg_right hu.2 (by linarith [(qss_integrand_pos_of_mem_Icc hk hR hu').1])
      _ ≤ k + (R - 1) * (1 - u) := by linarith
    exact one_div_le_one_div_of_le hden_pos hden_le
  rw [integral_one_div_add_mul_one_sub hk (sub_pos.mpr hR) hc] at h_mono
  exact h_mono.trans h_sub

private theorem qssPeakTime_integral_upper_bound {k R c : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hR : 1 < R) (hRc : R⁻¹ < c) (hc : c < 1) :
    ∫ u in R⁻¹..1, 1 / (u * (k + R * (1 - u) + Real.log u)) ≤
      (c - R⁻¹) * (R⁻¹ * (R * (1 - c) + Real.log c))⁻¹ +
        (c * (R - c⁻¹))⁻¹ * Real.log (1 + (R - c⁻¹) * (1 - c)) +
        (c * (R - c⁻¹))⁻¹ * (-Real.log k) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hc_pos : 0 < c := (inv_pos.mpr hR_pos).trans hRc
  have hα_pos : 0 < R - c⁻¹ := by
    have : c⁻¹ < R := (inv_lt_comm₀ hc_pos hR_pos).mpr hRc
    linarith
  have hphi_c : 0 < R * (1 - c) + Real.log c := by
    simpa using (qss_phi_strictAntiOn hR) ⟨hRc.le, hc.le⟩
      (right_mem_Icc.mpr (inv_le_one_of_one_le₀ hR.le)) hc
  have hg_cont := qss_integrand_continuousOn hk hR
  have hi_l : IntervalIntegrable (fun u ↦ 1 / (u * (k + R * (1 - u) + Real.log u)))
      volume R⁻¹ c :=
    (hg_cont.mono (by rw [uIcc_of_le hRc.le]; exact Icc_subset_Icc_right hc.le)).intervalIntegrable
  have hi_r : IntervalIntegrable (fun u ↦ 1 / (u * (k + R * (1 - u) + Real.log u)))
      volume c 1 :=
    (hg_cont.mono (by rw [uIcc_of_le hc.le]; exact Icc_subset_Icc_left hRc.le)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r]
  have hup_l : ∫ u in R⁻¹..c, 1 / (u * (k + R * (1 - u) + Real.log u)) ≤
      (c - R⁻¹) * (R⁻¹ * (R * (1 - c) + Real.log c))⁻¹ := by
    have hbd : ∀ u ∈ Icc R⁻¹ c, 1 / (u * (k + R * (1 - u) + Real.log u)) ≤
        (R⁻¹ * (R * (1 - c) + Real.log c))⁻¹ := fun u hu ↦ by
      have hphi_le := (qss_phi_strictAntiOn hR).antitoneOn ⟨hu.1, hu.2.trans hc.le⟩
        ⟨hRc.le, hc.le⟩ hu.2
      have hmid : R * (1 - c) + Real.log c ≤ k + R * (1 - u) + Real.log u := by linarith [hk.le]
      have hden_ge := mul_le_mul hu.1 hmid hphi_c.le ((inv_pos.mpr hR_pos).le.trans hu.1)
      simpa only [one_div] using inv_anti₀ (mul_pos (inv_pos.mpr hR_pos) hphi_c) hden_ge
    exact (intervalIntegral.integral_mono_on hRc.le hi_l intervalIntegrable_const hbd).trans_eq
      (by simp [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hup_r : ∫ u in c..1, 1 / (u * (k + R * (1 - u) + Real.log u)) ≤
      (c * (R - c⁻¹))⁻¹ * Real.log (1 + (R - c⁻¹) * (1 - c)) +
        (c * (R - c⁻¹))⁻¹ * (-Real.log k) := by
    have hden_cont : ContinuousOn (fun u ↦ c⁻¹ * (1 / (k + (R - c⁻¹) * (1 - u)))) (Icc c 1) :=
      continuousOn_const.mul (continuousOn_const.div (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))) fun u hu ↦
          (show 0 < k + (R - c⁻¹) * (1 - u) by nlinarith [hu.2]).ne')
    have hpt : ∀ u ∈ Icc c 1, 1 / (u * (k + R * (1 - u) + Real.log u)) ≤
        c⁻¹ * (1 / (k + (R - c⁻¹) * (1 - u))) := fun u hu ↦ by
      have hu_pos : 0 < u := hc_pos.trans_le hu.1
      have hlog_inv : -Real.log u ≤ c⁻¹ * (1 - u) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
        have h2 : u⁻¹ - 1 = u⁻¹ * (1 - u) := by field_simp [hu_pos.ne']
        rw [Real.log_inv, h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos hu.1) (sub_nonneg.mpr hu.2))
      have hlin_pos : 0 < k + (R - c⁻¹) * (1 - u) := by nlinarith [hu.2]
      have hden_ge := mul_le_mul hu.1 (by linarith : k + (R - c⁻¹) * (1 - u) ≤
        k + R * (1 - u) + Real.log u) hlin_pos.le (hc_pos.le.trans hu.1)
      simpa only [one_div, mul_inv] using one_div_le_one_div_of_le (mul_pos hc_pos hlin_pos) hden_ge
    have hmono := intervalIntegral.integral_mono_on hc.le hi_r
      (hden_cont.mono (by rw [uIcc_of_le hc.le])).intervalIntegrable hpt
    rw [intervalIntegral.integral_const_mul,
      integral_one_div_add_mul_one_sub hk hα_pos hc.le] at hmono
    have hlog_le : Real.log (k + (R - c⁻¹) * (1 - c)) ≤
        Real.log (1 + (R - c⁻¹) * (1 - c)) :=
      Real.log_le_log (by nlinarith [sub_pos.mpr hc]) (by linarith)
    have heqA : c⁻¹ * ((R - c⁻¹)⁻¹ * (Real.log (k + (R - c⁻¹) * (1 - c)) - Real.log k)) =
        (c * (R - c⁻¹))⁻¹ * Real.log (k + (R - c⁻¹) * (1 - c)) +
          (c * (R - c⁻¹))⁻¹ * (-Real.log k) := by rw [mul_inv]; ring
    rw [heqA] at hmono
    linarith [hmono, mul_le_mul_of_nonneg_left hlog_le
      (inv_pos.mpr (mul_pos hc_pos hα_pos)).le]
  exact (add_le_add hup_l hup_r).trans_eq (by ring)

private theorem tendsto_mul_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun v₀ ↦ a * v₀) (𝓝[>] 0) (𝓝[>] 0) := by
  have hcont : Continuous (fun v₀ : ℝ ↦ a * v₀) := continuous_const.mul continuous_id
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ hv ↦ mul_pos ha hv⟩

/-- As `v₀ → 0⁺`, `qssPeakTime r u₀ v₀ → +∞` whenever `U_c < u₀`. -/
theorem qssPeakTime_tendsto_atTop_of_virusLoad_nhdsGT (r : TargetCellRates) {u₀ : ℝ}
    (hu : criticalTargetCells r < u₀) :
    Tendsto (fun v₀ ↦ qssPeakTime r u₀ v₀) (𝓝[>] 0) atTop := by
  set R := reprodNumber r u₀
  have hR : 1 < R := (one_lt_reprodNumber_iff r u₀).mp hu
  have hlim_neg := (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero).comp
    (tendsto_mul_nhdsGT_zero (div_pos r.beta_pos r.delta_pos))
  have hlim_low := ((tendsto_atTop_add_const_left (𝓝[>] 0) (Real.log ((R - 1) * (1 - R⁻¹)))
    hlim_neg).const_mul_atTop (inv_pos.mpr (sub_pos.mpr hR))).const_mul_atTop
    (one_div_pos.mpr r.delta_pos)
  refine tendsto_atTop_mono' _ ?_ hlim_low
  filter_upwards [self_mem_nhdsWithin] with v₀ (hv₀ : 0 < v₀)
  have hk : 0 < (r.beta / r.delta) * v₀ := mul_pos (div_pos r.beta_pos r.delta_pos) hv₀
  have hlow := qssPeakTime_integral_lower_bound hk hR le_rfl (inv_le_one_of_one_le₀ hR.le)
  have hlog_le := Real.log_le_log
    (mul_pos (sub_pos.mpr hR) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hR)))
    (by linarith : (R - 1) * (1 - R⁻¹) ≤ (r.beta / r.delta) * v₀ + (R - 1) * (1 - R⁻¹))
  rw [qssPeakTime_eq_integral r hu hv₀, qssPeakTimeIntegral_def]
  dsimp only [Function.comp_def] at hlim_low ⊢
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (by linarith)
    (inv_pos.mpr (sub_pos.mpr hR)).le).trans hlow) (one_div_pos.mpr r.delta_pos).le

/-- Repaired small-`V₀` monotonicity in `R`: for `η₁ < η₂ < 1` with `1 < R(η₂)`, there exists
`v_* > 0` such that for all `v₀ ∈ (0, v_*)`, the higher-inhibition (lower-`R`) system peaks
strictly later than the lower-inhibition system. -/
theorem qssPeakTime_lt_of_reprodNumber_lt_of_small_virusLoad
    (r : TargetCellRates) {u₀ η₁ η₂ : ℝ} (hu₀ : 0 < u₀) (hη₁₂ : η₁ < η₂) (hη₂ : η₂ < 1)
    (hR₂ : 1 < reprodNumber (r.inhibit 0 η₂ zero_lt_one hη₂) u₀) :
    ∃ v_star > (0 : ℝ), ∀ v₀ ∈ Ioo 0 v_star,
      qssPeakTime (r.inhibit 0 η₁ zero_lt_one (hη₁₂.trans hη₂)) u₀ v₀ <
        qssPeakTime (r.inhibit 0 η₂ zero_lt_one hη₂) u₀ v₀ := by
  let r₁ := r.inhibit 0 η₁ zero_lt_one (hη₁₂.trans hη₂)
  let r₂ := r.inhibit 0 η₂ zero_lt_one hη₂
  set R₁ := reprodNumber r₁ u₀; set R₂ := reprodNumber r₂ u₀
  have hR₁₂ : R₂ < R₁ := by
    dsimp [R₁, R₂, r₁, r₂]; rw [reprodNumber_def, reprodNumber_def]
    simp only [TargetCellRates.inhibit_beta, sub_zero, mul_one, TargetCellRates.inhibit_p,
      TargetCellRates.inhibit_c, TargetCellRates.inhibit_delta]
    have hnum : r.beta * (r.p * (1 - η₂)) < r.beta * (r.p * (1 - η₁)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) r.p_pos) r.beta_pos
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hnum (mul_pos r.c_pos r.delta_pos)) hu₀
  have hR₁ : 1 < R₁ := hR₂.trans hR₁₂
  have hR₂_pos : 0 < R₂ := zero_lt_one.trans hR₂
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans hR₁
  set m := max R₂⁻¹ (R₂ / R₁)
  have hm_lt : m < 1 := max_lt (inv_lt_one_of_one_lt₀ hR₂) ((div_lt_one hR₁_pos).mpr hR₁₂)
  set c := (m + 1) / 2
  have hc_gt_m : m < c := by dsimp [c]; linarith
  have hc_lt : c < 1 := by dsimp [c]; linarith
  have hc_gt_R₂inv : R₂⁻¹ < c := (le_max_left _ _).trans_lt hc_gt_m
  have hc_gt_R₁inv : R₁⁻¹ < c := (inv_strictAnti₀ hR₂_pos hR₁₂).trans hc_gt_R₂inv
  have hc_pos : 0 < c := (inv_pos.mpr hR₂_pos).trans hc_gt_R₂inv
  have h_rate : R₂ - 1 < c * (R₁ - c⁻¹) := by
    have hmul : R₂ < c * R₁ := (div_lt_iff₀ hR₁_pos).mp ((le_max_right _ _).trans_lt hc_gt_m)
    have heq : c * (R₁ - c⁻¹) = c * R₁ - 1 := by field_simp [hc_pos.ne']
    linarith
  set A₁ := (c * (R₁ - c⁻¹))⁻¹; set A₂ := (R₂ - 1)⁻¹
  have hA₁₂ : A₁ < A₂ := inv_strictAnti₀ (sub_pos.mpr hR₂) h_rate
  let Cconst : ℝ := A₂ * Real.log ((R₂ - 1) * (1 - c)) -
    ((c - R₁⁻¹) * (R₁⁻¹ * (R₁ * (1 - c) + Real.log c))⁻¹ +
      A₁ * Real.log (1 + (R₁ - c⁻¹) * (1 - c)))
  have hlim_k := tendsto_mul_nhdsGT_zero (div_pos r.beta_pos r.delta_pos)
  have hlim_bd : Tendsto (fun v₀ ↦ (A₂ - A₁) * (-Real.log ((r.beta / r.delta) * v₀)) + Cconst)
      (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right (𝓝[>] 0) Cconst
      (((tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero).comp hlim_k).const_mul_atTop
        (sub_pos.mpr hA₁₂))
  have hev := (hlim_bd.eventually (eventually_gt_atTop 0)).and
    (hlim_k.eventually (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)))
  obtain ⟨v_star, hv_star_pos, hv_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨v_star, hv_star_pos, fun v₀ hv₀ ↦ ?_⟩
  obtain ⟨hbd_pos, hk_le⟩ := hv_ball ⟨by simpa [Real.dist_eq, abs_of_pos hv₀.1] using hv₀.2, hv₀.1⟩
  set k := (r.beta / r.delta) * v₀
  have hk_pos : 0 < k := mul_pos (div_pos r.beta_pos r.delta_pos) hv₀.1
  have hI₁ : qssPeakTime r₁ u₀ v₀ =
      (1 / r.delta) * ∫ u in R₁⁻¹..1, 1 / (u * (k + R₁ * (1 - u) + Real.log u)) := by
    rw [qssPeakTime_eq_integral r₁ ((one_lt_reprodNumber_iff r₁ u₀).mpr hR₁) hv₀.1,
      qssPeakTimeIntegral_def]
    dsimp only [R₁, k, r₁]; simp
  have hI₂ : qssPeakTime r₂ u₀ v₀ =
      (1 / r.delta) * ∫ u in R₂⁻¹..1, 1 / (u * (k + R₂ * (1 - u) + Real.log u)) := by
    rw [qssPeakTime_eq_integral r₂ ((one_lt_reprodNumber_iff r₂ u₀).mpr hR₂) hv₀.1,
      qssPeakTimeIntegral_def]
    dsimp only [R₂, k, r₂]; simp
  change qssPeakTime r₁ u₀ v₀ < qssPeakTime r₂ u₀ v₀
  rw [hI₁, hI₂]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr r.delta_pos)
  have hlow₂ : A₂ * Real.log ((R₂ - 1) * (1 - c)) + A₂ * (-Real.log k) ≤
      ∫ u in R₂⁻¹..1, 1 / (u * (k + R₂ * (1 - u) + Real.log u)) := by
    have h1 := qssPeakTime_integral_lower_bound hk_pos hR₂ hc_gt_R₂inv.le hc_lt.le
    have hlg := Real.log_le_log (mul_pos (sub_pos.mpr hR₂) (sub_pos.mpr hc_lt))
      (by linarith : (R₂ - 1) * (1 - c) ≤ k + (R₂ - 1) * (1 - c))
    exact (by nlinarith [inv_pos.mpr (sub_pos.mpr hR₂)] :
      A₂ * Real.log ((R₂ - 1) * (1 - c)) + A₂ * (-Real.log k) ≤
        A₂ * (Real.log (k + (R₂ - 1) * (1 - c)) - Real.log k)).trans h1
  have hup₁ := qssPeakTime_integral_upper_bound hk_pos hk_le hR₁ hc_gt_R₁inv hc_lt
  linarith

end Papers.arxiv_2012_15585
