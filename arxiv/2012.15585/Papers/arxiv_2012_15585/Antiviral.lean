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


public import Papers.arxiv_2012_15585.Asymptotics
public import Papers.arxiv_2012_15585.QssModel
public import Papers.arxiv_2012_15585.VirusBehavior

/-!
# Antiviral Treatment Dynamics and Super-Threshold Characterization

Formalizes Section 4 and Section 4.1 of
Abuin–Anderson–Ferramosca–Hernandez-Vargas–Gonzalez (`arXiv:2012.15585v1`) under standard Lean
axioms on `EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 2)` (with sub-threshold delay and
ordering continued in `Papers.arxiv_2012_15585.AntiviralDelay`):

1. Step-inhibition schedules `\eqref{eq:etas}` and piecewise treated flows
   `\eqref{eq:SysOrigAcutAntiv}` (`treatedSol`, `qssTreatedSol`), continuity, pre- and
   post-treatment derivatives, forward invariance, zero-inhibition semiflow, and
   `qssPeakTime_eq_add_at_treatment`.
2. Effectiveness predicates (`Definition \ref{def:anttreat}`: `TreatmentEffective`,
   `TreatmentIneffective`) and `qssTreatedPeakTime`.
3. Critical efficacy monotonicity (`\eqref{eq:eta_p}`, `\eqref{eq:eta_beta}`,
   `Figure \ref{fig:eta_c_tr}`): strictly increasing on `(0, ∞)` and strictly decreasing along
   active untreated 3-state and QSS trajectories, reaching `0` at `U = U_c`.
4. `Theorem \ref{theo:mainresult}` items (i)–(ii) for both `η_p` and `η_β` across the QSS reduced
   system and the exact three-state ODE (`hjump` condition for `η_p`, local/interval maximum at
   `t_tr`), together with compiling counterexamples for pure `η_β` and pure `η_p` in the exact
   three-state model.

## Main declarations

* `Papers.arxiv_2012_15585.stepInhibit`, `Papers.arxiv_2012_15585.treatedSol`,
  `Papers.arxiv_2012_15585.qssTreatedSol`,
  `Papers.arxiv_2012_15585.qssPeakTime_eq_add_at_treatment`,
  `Papers.arxiv_2012_15585.TreatmentEffective`, `Papers.arxiv_2012_15585.TreatmentIneffective`,
  `Papers.arxiv_2012_15585.qssTreatedPeakTime`.
* `Papers.arxiv_2012_15585.criticalInhibitP_strictMonoOn`,
  `Papers.arxiv_2012_15585.criticalInhibitP_strictAntiOn_untreated`,
  `Papers.arxiv_2012_15585.criticalInhibitP_strictAntiOn_qss`.
* `Papers.arxiv_2012_15585.qss_antiviral_effective_of_treatedReprodNumber_lt_one`,
  `Papers.arxiv_2012_15585.qss_antiviral_effective_of_gt_criticalInhibitP`,
  `Papers.arxiv_2012_15585.qss_antiviral_effective_of_gt_criticalInhibitBeta`,
  `Papers.arxiv_2012_15585.threeState_virusLoad_strictAnti_of_gt_criticalInhibitP`,
  `Papers.arxiv_2012_15585.threeState_antiviral_localMax_of_gt_criticalInhibitP`,
  `Papers.arxiv_2012_15585.threeState_antiviral_effective_of_gt_criticalInhibitP`.
* `Papers.arxiv_2012_15585.qss_antiviral_compare_inhibitP`,
  `Papers.arxiv_2012_15585.qss_antiviral_compare_inhibitBeta`,
  `Papers.arxiv_2012_15585.threeState_antiviral_compare_inhibitP`,
  `Papers.arxiv_2012_15585.threeState_antiviral_compare_inhibitBeta`.
* `Papers.arxiv_2012_15585.treatedSol_not_localMax_at_treatment_of_pure_inhibitBeta`,
  `Papers.arxiv_2012_15585.treatedSol_not_localMax_at_treatment_of_pure_inhibitP`,
  `Papers.arxiv_2012_15585.exists_pure_inhibitP_not_localMax_of_spreads`.

## Source correspondence

* `ms.tex` (`arXiv:2012.15585v1`, lines 496–628):
  `\eqref{eq:etas}`, `\eqref{eq:SysOrigAcutAntiv}`, `Definition \ref{def:anttreat}`,
  `\eqref{eq:eta_p}`, `\eqref{eq:eta_beta}`, `Figure \ref{fig:eta_c_tr}`, and
  `Theorem \ref{theo:mainresult}` (i)–(ii).
-/

@[expose] public section

open Filter Metric Real Set
open scoped Topology

namespace Papers.arxiv_2012_15585
/-! ### Step-Inhibition Schedule (`\eqref{eq:etas}`) and Treated Flows
(`\eqref{eq:SysOrigAcutAntiv}`) -/

/-- Piecewise-constant antiviral inhibition schedule jumping from `0` to `η` at `t_tr`. -/
noncomputable def stepInhibit (t_tr η t : ℝ) : ℝ := if t < t_tr then 0 else η

/-- Definitional unfolding of `stepInhibit`. -/
theorem stepInhibit_def (t_tr η t : ℝ) : stepInhibit t_tr η t = if t < t_tr then 0 else η := rfl

@[simp]
theorem stepInhibit_of_lt {t_tr η t : ℝ} (ht : t < t_tr) : stepInhibit t_tr η t = 0 := by
  rw [stepInhibit_def, ite_eq_left ht]

@[simp]
theorem stepInhibit_of_ge {t_tr η t : ℝ} (ht : t_tr ≤ t) : stepInhibit t_tr η t = η := by
  rw [stepInhibit_def, ite_eq_right (not_lt.mpr ht)]

/-- Piecewise-autonomous three-state trajectory applying inhibition `(η_β, η_p)` at time `t_tr`. -/
noncomputable def treatedSol (r : TargetCellRates) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t_tr η_β η_p : ℝ) (hβ : η_β < 1) (hp : η_p < 1) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if t < t_tr then untreatedSol r x₀ t
  else untreatedSol (r.inhibit η_β η_p hβ hp) (untreatedSol r x₀ t_tr) (t - t_tr)

/-- Definitional unfolding of `treatedSol`. -/
theorem treatedSol_def (r : TargetCellRates) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t_tr η_β η_p : ℝ) (hβ : η_β < 1) (hp : η_p < 1) (t : ℝ) :
    treatedSol r x₀ t_tr η_β η_p hβ hp t =
      if t < t_tr then untreatedSol r x₀ t
      else untreatedSol (r.inhibit η_β η_p hβ hp) (untreatedSol r x₀ t_tr) (t - t_tr) := rfl

@[simp]
theorem treatedSol_of_lt {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {t_tr η_β η_p t : ℝ} {hβ : η_β < 1} {hp : η_p < 1} (ht : t < t_tr) :
    treatedSol r x₀ t_tr η_β η_p hβ hp t = untreatedSol r x₀ t := by
  rw [treatedSol_def, ite_eq_left ht]

@[simp]
theorem treatedSol_of_ge {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {t_tr η_β η_p t : ℝ} {hβ : η_β < 1} {hp : η_p < 1} (ht : t_tr ≤ t) :
    treatedSol r x₀ t_tr η_β η_p hβ hp t =
      untreatedSol (r.inhibit η_β η_p hβ hp) (untreatedSol r x₀ t_tr) (t - t_tr) := by
  rw [treatedSol_def, ite_eq_right (not_lt.mpr ht)]

/-- Value of `treatedSol` at the treatment initiation time `t_tr`. -/
theorem treatedSol_at_treatment (r : TargetCellRates) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t_tr η_β η_p : ℝ) (hβ : η_β < 1) (hp : η_p < 1) :
    treatedSol r x₀ t_tr η_β η_p hβ hp t_tr = untreatedSol r x₀ t_tr := by
  rw [treatedSol_of_ge le_rfl, sub_self, untreatedSol_zero]

private theorem ici_zero_eq_union (t_tr : ℝ) (ht_tr : 0 ≤ t_tr) :
    Icc 0 t_tr ∪ Ici t_tr = Ici 0 := by
  ext t; simp only [mem_union, mem_Icc, mem_Ici]
  exact ⟨fun h ↦ h.elim (·.1) (ht_tr.trans ·), fun ht ↦ (le_total t t_tr).imp (⟨ht, ·⟩) id⟩

private theorem coord3_hasDerivAt {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hd : HasDerivAt x d t) (k : Fin n) :
    HasDerivAt (fun τ ↦ x τ k) (d k) t := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
  convert h using 1 <;> rfl

private theorem coord3_hasDerivWithinAt {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} (hd : HasDerivWithinAt x d s t)
    (k : Fin n) : HasDerivWithinAt (fun τ ↦ x τ k) (d k) s t := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt t hd
  convert h using 1 <;> rfl

private abbrev coord2_hasDerivAt := @coord3_hasDerivAt 2
private abbrev coord2_hasDerivWithinAt := @coord3_hasDerivWithinAt 2

private theorem hasDerivWithinAt_shift_sub {g : ℝ → ℝ} {d : ℝ} (t_tr : ℝ)
    (hg : HasDerivWithinAt g d (Ici 0) 0) :
    HasDerivWithinAt (fun s ↦ g (s - t_tr)) d (Ici t_tr) t_tr := by
  let f : ℝ → ℝ := fun s ↦ s - t_tr
  have hg' : HasDerivWithinAt g d (Ici 0) (f t_tr) := by dsimp [f]; simpa [sub_self] using hg
  have hin : HasDerivWithinAt f 1 (Ici t_tr) t_tr :=
    ((hasDerivAt_id' t_tr).sub_const t_tr).hasDerivWithinAt
  simpa [f, Function.comp_def] using
    (hg'.comp t_tr hin fun _ hs ↦ sub_nonneg.mpr hs).congr_deriv (mul_one _)

/-- Continuity of `treatedSol` on `[0, ∞)` when `0 ≤ t_tr` and `x₀ ∈ stateSetX`. -/
theorem treatedSol_continuousOn (r : TargetCellRates) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {t_tr η_β η_p : ℝ} (ht_tr : 0 ≤ t_tr) (hβ : η_β < 1) (hp : η_p < 1) :
    ContinuousOn (treatedSol r x₀ t_tr η_β η_p hβ hp) (Ici 0) := by
  have hx1 := (untreatedSol_spec r hx₀).1; have hxtr := hx1.mem_stateSetX hx₀ ht_tr
  have hx2 := (untreatedSol_spec (r.inhibit η_β η_p hβ hp) hxtr).1
  rw [← ici_zero_eq_union t_tr ht_tr]
  exact ((hx1.continuousOn.mono Icc_subset_Ici_self).congr fun t ht ↦
      (eq_or_lt_of_le ht.2).elim (· ▸ treatedSol_at_treatment r x₀ t η_β η_p hβ hp)
        treatedSol_of_lt).union_of_isClosed
    ((hx2.continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun _ ht ↦ sub_nonneg.mpr ht).congr fun _ ht ↦ treatedSol_of_ge ht)
    isClosed_Icc isClosed_Ici

/-- Pre-treatment derivative of `treatedSol` on `(0, t_tr)`. -/
theorem treatedSol_hasDerivAt_of_mem_Ioo (r : TargetCellRates) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {t_tr η_β η_p t : ℝ} (hβ : η_β < 1) (hp : η_p < 1)
    (ht : t ∈ Ioo 0 t_tr) :
    HasDerivAt (treatedSol r x₀ t_tr η_β η_p hβ hp)
      (targetCellField r (treatedSol r x₀ t_tr η_β η_p hβ hp t)) t := by
  rw [treatedSol_of_lt ht.2]
  exact ((untreatedSol_spec r hx₀).1.hasDerivAt ht.1).congr_of_eventuallyEq
    (Filter.mem_of_superset (Iio_mem_nhds ht.2) fun _ hs ↦ treatedSol_of_lt hs)

/-- Post-treatment derivative of `treatedSol` on `(t_tr, ∞)`. -/
theorem treatedSol_hasDerivAt_of_gt (r : TargetCellRates) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {t_tr η_β η_p t : ℝ} (ht_tr : 0 ≤ t_tr) (hβ : η_β < 1) (hp : η_p < 1)
    (ht : t_tr < t) :
    HasDerivAt (treatedSol r x₀ t_tr η_β η_p hβ hp)
      (targetCellField (r.inhibit η_β η_p hβ hp) (treatedSol r x₀ t_tr η_β η_p hβ hp t)) t := by
  have hxtr := (untreatedSol_spec r hx₀).1.mem_stateSetX hx₀ ht_tr
  have hc := (untreatedSol_spec (r.inhibit η_β η_p hβ hp) hxtr).1.hasDerivAt_coords (sub_pos.mpr ht)
  have hin : HasDerivAt (fun s : ℝ ↦ s - t_tr) 1 t := (hasDerivAt_id' t).sub_const t_tr
  have h0 := by simpa [Function.comp_def] using (hc.1.comp t hin).congr_deriv (mul_one _)
  have h1 := by simpa [Function.comp_def] using (hc.2.1.comp t hin).congr_deriv (mul_one _)
  have h2 := by simpa [Function.comp_def] using (hc.2.2.comp t hin).congr_deriv (mul_one _)
  rw [treatedSol_of_ge ht.le, targetCellField_def]
  exact (hasDerivAt_of_coords h0 h1 h2).congr_of_eventuallyEq
    (Filter.mem_of_superset (Ioi_mem_nhds ht) fun _ hs ↦ treatedSol_of_ge (le_of_lt hs))

/-- Right-hand derivative of `treatedSol` at the treatment initiation time `t_tr`. -/
theorem treatedSol_hasDerivWithinAt_at_treatment (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ stateSetX) {t_tr η_β η_p : ℝ}
    (ht_tr : 0 ≤ t_tr) (hβ : η_β < 1) (hp : η_p < 1) :
    HasDerivWithinAt (treatedSol r x₀ t_tr η_β η_p hβ hp)
      (targetCellField (r.inhibit η_β η_p hβ hp) (untreatedSol r x₀ t_tr)) (Ici t_tr) t_tr := by
  have hxtr := (untreatedSol_spec r hx₀).1.mem_stateSetX hx₀ ht_tr
  have hc := (untreatedSol_spec (r.inhibit η_β η_p hβ hp) hxtr).1.hasDerivWithinAt_coords le_rfl
  simp only [untreatedSol_zero] at hc
  rw [targetCellField_def]
  exact (hasDerivWithinAt_of_coords (hasDerivWithinAt_shift_sub t_tr hc.1)
    (hasDerivWithinAt_shift_sub t_tr hc.2.1) (hasDerivWithinAt_shift_sub t_tr hc.2.2)).congr
    (fun _ hs ↦ treatedSol_of_ge hs) (treatedSol_of_ge le_rfl)

/-- Forward invariance of `stateSetX` along `treatedSol`. -/
theorem treatedSol_mem_stateSetX (r : TargetCellRates) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {t_tr η_β η_p t : ℝ} (ht_tr : 0 ≤ t_tr) (hβ : η_β < 1) (hp : η_p < 1)
    (ht : 0 ≤ t) : treatedSol r x₀ t_tr η_β η_p hβ hp t ∈ stateSetX := by
  have hx1 := (untreatedSol_spec r hx₀).1
  rcases lt_or_ge t t_tr with hlt | hge
  · rw [treatedSol_of_lt hlt]; exact hx1.mem_stateSetX hx₀ ht
  · rw [treatedSol_of_ge hge]; have hxtr := hx1.mem_stateSetX hx₀ ht_tr
    exact (untreatedSol_spec (r.inhibit η_β η_p hβ hp) hxtr).1.mem_stateSetX hxtr
      (sub_nonneg.mpr hge)

/-- Forward invariance of `activeStateSetX` along `treatedSol`. -/
theorem treatedSol_mem_activeStateSetX (r : TargetCellRates) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ activeStateSetX) {t_tr η_β η_p t : ℝ} (ht_tr : 0 ≤ t_tr) (hβ : η_β < 1)
    (hp : η_p < 1) (ht : 0 ≤ t) : treatedSol r x₀ t_tr η_β η_p hβ hp t ∈ activeStateSetX := by
  have hx1 := (untreatedSol_spec r (activeStateSetX_subset_stateSetX hx₀)).1
  rcases lt_or_ge t t_tr with hlt | hge
  · rw [treatedSol_of_lt hlt]; exact hx1.mem_activeStateSetX hx₀ ht
  · rw [treatedSol_of_ge hge]; have hxtr := hx1.mem_activeStateSetX hx₀ ht_tr
    exact (untreatedSol_spec (r.inhibit η_β η_p hβ hp)
      (activeStateSetX_subset_stateSetX hxtr)).1.mem_activeStateSetX hxtr (sub_nonneg.mpr hge)

/-- Semiflow identity: zero inhibition recovers the untreated 3-state trajectory. -/
theorem treatedSol_zero_zero (r : TargetCellRates) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {t_tr : ℝ} (ht_tr : 0 ≤ t_tr) (t : ℝ) :
    treatedSol r x₀ t_tr 0 0 zero_lt_one zero_lt_one t = untreatedSol r x₀ t := by
  rcases lt_or_ge t t_tr with hlt | hge
  · exact treatedSol_of_lt hlt
  · rw [treatedSol_of_ge hge, TargetCellRates.inhibit_zero_zero]
    have hx := (untreatedSol_spec r hx₀).1
    simpa [sub_add_cancel] using (IsUntreatedSol.eqOn_untreatedSol (hx.mem_stateSetX hx₀ ht_tr)
      (hx.shift ht_tr) (sub_nonneg.mpr hge)).symm

/-- Piecewise-autonomous two-state QSS trajectory applying inhibition `(η_β, η_p)` at `t_tr`. -/
noncomputable def qssTreatedSol (r : TargetCellRates) (y₀ : EuclideanSpace ℝ (Fin 2))
    (t_tr η_β η_p : ℝ) (hβ : η_β < 1) (hp : η_p < 1) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t < t_tr then qssSol r y₀ t
  else qssSol (r.inhibit η_β η_p hβ hp) (qssSol r y₀ t_tr) (t - t_tr)

/-- Definitional unfolding of `qssTreatedSol`. -/
theorem qssTreatedSol_def (r : TargetCellRates) (y₀ : EuclideanSpace ℝ (Fin 2))
    (t_tr η_β η_p : ℝ) (hβ : η_β < 1) (hp : η_p < 1) (t : ℝ) :
    qssTreatedSol r y₀ t_tr η_β η_p hβ hp t =
      if t < t_tr then qssSol r y₀ t
      else qssSol (r.inhibit η_β η_p hβ hp) (qssSol r y₀ t_tr) (t - t_tr) := rfl

@[simp]
theorem qssTreatedSol_of_lt {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {t_tr η_β η_p t : ℝ} {hβ : η_β < 1} {hp : η_p < 1} (ht : t < t_tr) :
    qssTreatedSol r y₀ t_tr η_β η_p hβ hp t = qssSol r y₀ t := by
  rw [qssTreatedSol_def, ite_eq_left ht]

@[simp]
theorem qssTreatedSol_of_ge {r : TargetCellRates} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {t_tr η_β η_p t : ℝ} {hβ : η_β < 1} {hp : η_p < 1} (ht : t_tr ≤ t) :
    qssTreatedSol r y₀ t_tr η_β η_p hβ hp t =
      qssSol (r.inhibit η_β η_p hβ hp) (qssSol r y₀ t_tr) (t - t_tr) := by
  rw [qssTreatedSol_def, ite_eq_right (not_lt.mpr ht)]

/-- Value of `qssTreatedSol` at the treatment initiation time `t_tr`. -/
theorem qssTreatedSol_at_treatment (r : TargetCellRates) (y₀ : EuclideanSpace ℝ (Fin 2))
    (t_tr η_β η_p : ℝ) (hβ : η_β < 1) (hp : η_p < 1) :
    qssTreatedSol r y₀ t_tr η_β η_p hβ hp t_tr = qssSol r y₀ t_tr := by
  rw [qssTreatedSol_of_ge le_rfl, sub_self, qssSol_zero]

/-- Continuity of `qssTreatedSol` on `[0, ∞)` when `0 ≤ t_tr` and `y₀ ∈ qssStateSet`. -/
theorem qssTreatedSol_continuousOn (r : TargetCellRates) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {t_tr η_β η_p : ℝ} (ht_tr : 0 ≤ t_tr) (hβ : η_β < 1) (hp : η_p < 1) :
    ContinuousOn (qssTreatedSol r y₀ t_tr η_β η_p hβ hp) (Ici 0) := by
  have hy1 := (qssSol_spec r hy₀).1; have hytr := hy1.mem_qssStateSet hy₀ ht_tr
  have hy2 := (qssSol_spec (r.inhibit η_β η_p hβ hp) hytr).1
  rw [← ici_zero_eq_union t_tr ht_tr]
  exact ((hy1.continuousOn.mono Icc_subset_Ici_self).congr fun t ht ↦
      (eq_or_lt_of_le ht.2).elim (· ▸ qssTreatedSol_at_treatment r y₀ t η_β η_p hβ hp)
        qssTreatedSol_of_lt).union_of_isClosed
    ((hy2.continuousOn.comp (continuousOn_id.sub continuousOn_const)
      fun _ ht ↦ sub_nonneg.mpr ht).congr fun _ ht ↦ qssTreatedSol_of_ge ht)
    isClosed_Icc isClosed_Ici

/-- Pre-treatment derivative of `qssTreatedSol` on `(0, t_tr)`. -/
theorem qssTreatedSol_hasDerivAt_of_mem_Ioo (r : TargetCellRates) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {t_tr η_β η_p t : ℝ} (hβ : η_β < 1) (hp : η_p < 1)
    (ht : t ∈ Ioo 0 t_tr) :
    HasDerivAt (qssTreatedSol r y₀ t_tr η_β η_p hβ hp)
      (qssField r (qssTreatedSol r y₀ t_tr η_β η_p hβ hp t)) t := by
  rw [qssTreatedSol_of_lt ht.2]
  exact ((qssSol_spec r hy₀).1.hasDerivAt ht.1).congr_of_eventuallyEq
    (Filter.mem_of_superset (Iio_mem_nhds ht.2) fun _ hs ↦ qssTreatedSol_of_lt hs)

/-- Post-treatment derivative of `qssTreatedSol` on `(t_tr, ∞)`. -/
theorem qssTreatedSol_hasDerivAt_of_gt (r : TargetCellRates) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {t_tr η_β η_p t : ℝ} (ht_tr : 0 ≤ t_tr) (hβ : η_β < 1) (hp : η_p < 1)
    (ht : t_tr < t) :
    HasDerivAt (qssTreatedSol r y₀ t_tr η_β η_p hβ hp)
      (qssField (r.inhibit η_β η_p hβ hp) (qssTreatedSol r y₀ t_tr η_β η_p hβ hp t)) t := by
  have hytr := (qssSol_spec r hy₀).1.mem_qssStateSet hy₀ ht_tr
  have hc := (qssSol_spec (r.inhibit η_β η_p hβ hp) hytr).1.hasDerivAt_coords (sub_pos.mpr ht)
  have hin : HasDerivAt (fun s : ℝ ↦ s - t_tr) 1 t := (hasDerivAt_id' t).sub_const t_tr
  have h0 := by simpa [Function.comp_def] using (hc.1.comp t hin).congr_deriv (mul_one _)
  have h1 := by simpa [Function.comp_def] using (hc.2.comp t hin).congr_deriv (mul_one _)
  rw [qssTreatedSol_of_ge ht.le, qssField_def]
  exact (hasDerivAt_of_qssCoords h0 h1).congr_of_eventuallyEq
    (Filter.mem_of_superset (Ioi_mem_nhds ht) fun _ hs ↦ qssTreatedSol_of_ge (le_of_lt hs))

/-- Right-hand derivative of `qssTreatedSol` at the treatment initiation time `t_tr`. -/
theorem qssTreatedSol_hasDerivWithinAt_at_treatment (r : TargetCellRates)
    {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : y₀ ∈ qssStateSet) {t_tr η_β η_p : ℝ}
    (ht_tr : 0 ≤ t_tr) (hβ : η_β < 1) (hp : η_p < 1) :
    HasDerivWithinAt (qssTreatedSol r y₀ t_tr η_β η_p hβ hp)
      (qssField (r.inhibit η_β η_p hβ hp) (qssSol r y₀ t_tr)) (Ici t_tr) t_tr := by
  have hytr := (qssSol_spec r hy₀).1.mem_qssStateSet hy₀ ht_tr
  have hc := (qssSol_spec (r.inhibit η_β η_p hβ hp) hytr).1.hasDerivWithinAt_coords le_rfl
  simp only [qssSol_zero] at hc; rw [qssField_def]
  exact (hasDerivWithinAt_of_qssCoords (hasDerivWithinAt_shift_sub t_tr hc.1)
    (hasDerivWithinAt_shift_sub t_tr hc.2)).congr (fun _ hs ↦ qssTreatedSol_of_ge hs)
    (qssTreatedSol_of_ge le_rfl)

/-- Forward invariance of `qssStateSet` along `qssTreatedSol`. -/
theorem qssTreatedSol_mem_qssStateSet (r : TargetCellRates) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {t_tr η_β η_p t : ℝ} (ht_tr : 0 ≤ t_tr) (hβ : η_β < 1) (hp : η_p < 1)
    (ht : 0 ≤ t) : qssTreatedSol r y₀ t_tr η_β η_p hβ hp t ∈ qssStateSet := by
  have hy1 := (qssSol_spec r hy₀).1
  rcases lt_or_ge t t_tr with hlt | hge
  · rw [qssTreatedSol_of_lt hlt]; exact hy1.mem_qssStateSet hy₀ ht
  · rw [qssTreatedSol_of_ge hge]; have hytr := hy1.mem_qssStateSet hy₀ ht_tr
    exact (qssSol_spec (r.inhibit η_β η_p hβ hp) hytr).1.mem_qssStateSet hytr (sub_nonneg.mpr hge)

/-- Forward invariance of `qssActiveSet` along `qssTreatedSol`. -/
theorem qssTreatedSol_mem_qssActiveSet (r : TargetCellRates) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssActiveSet) {t_tr η_β η_p t : ℝ} (ht_tr : 0 ≤ t_tr) (hβ : η_β < 1) (hp : η_p < 1)
    (ht : 0 ≤ t) : qssTreatedSol r y₀ t_tr η_β η_p hβ hp t ∈ qssActiveSet := by
  have hy1 := (qssSol_spec r (qssActiveSet_subset_qssStateSet hy₀)).1
  rcases lt_or_ge t t_tr with hlt | hge
  · rw [qssTreatedSol_of_lt hlt]; exact hy1.mem_qssActiveSet hy₀ ht
  · rw [qssTreatedSol_of_ge hge]; have hytr := hy1.mem_qssActiveSet hy₀ ht_tr
    exact (qssSol_spec (r.inhibit η_β η_p hβ hp)
      (qssActiveSet_subset_qssStateSet hytr)).1.mem_qssActiveSet hytr (sub_nonneg.mpr hge)

/-- Semiflow identity: zero inhibition recovers the untreated QSS trajectory. -/
theorem qssTreatedSol_zero_zero (r : TargetCellRates) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssStateSet) {t_tr : ℝ} (ht_tr : 0 ≤ t_tr) (t : ℝ) :
    qssTreatedSol r y₀ t_tr 0 0 zero_lt_one zero_lt_one t = qssSol r y₀ t := by
  rcases lt_or_ge t t_tr with hlt | hge
  · exact qssTreatedSol_of_lt hlt
  · rw [qssTreatedSol_of_ge hge, TargetCellRates.inhibit_zero_zero]
    have hy := (qssSol_spec r hy₀).1
    simpa [sub_add_cancel] using (IsQssSol.eqOn_qssSol (hy.mem_qssStateSet hy₀ ht_tr)
      (hy.shift ht_tr) (sub_nonneg.mpr hge)).symm

private theorem qss_active_of_gt_critical (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) :
    qssMkState u₀ v₀ ∈ qssActiveSet ∧
      IsQssSol r (qssMkState u₀ v₀) (qssSol r (qssMkState u₀ v₀)) := by
  have hy₀ : qssMkState u₀ v₀ ∈ qssActiveSet := by
    simp [mem_qssActiveSet_iff, (criticalTargetCells_pos r).trans hu, hv]
  exact ⟨hy₀, (qssSol_spec r (qssActiveSet_subset_qssStateSet hy₀)).1⟩

private theorem qssSol_targetCells_pos_of_gt_critical (r : TargetCellRates) {u₀ v₀ t : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) (ht : 0 ≤ t) :
    0 < qssSol r (qssMkState u₀ v₀) t 0 :=
  (qss_active_of_gt_critical r hu hv).2.targetCells_pos
    (by simp [(criticalTargetCells_pos r).trans hu]) ht

/-- Semiflow decomposition of `qssPeakTime` across an intermediate time `0 ≤ t_tr < qssPeakTime`. -/
theorem qssPeakTime_eq_add_at_treatment (r : TargetCellRates) {u₀ v₀ t_tr : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) (ht_tr : 0 ≤ t_tr)
    (ht_lt : t_tr < qssPeakTime r u₀ v₀) :
    qssPeakTime r u₀ v₀ =
      t_tr + qssPeakTime r (qssSol r (qssMkState u₀ v₀) t_tr 0)
        (qssSol r (qssMkState u₀ v₀) t_tr 1) := by
  obtain ⟨hy₀_act, hy⟩ := qss_active_of_gt_critical r hu hv
  have hytr_act := hy.mem_qssActiveSet hy₀_act ht_tr
  have hu_tr : criticalTargetCells r < qssSol r (qssMkState u₀ v₀) t_tr 0 := by
    rw [← qssSol_targetCells_at_qssPeakTime r hu hv]
    exact hy.strictAnti_targetCells hy₀_act ht_tr (qssPeakTime_pos r hu hv).le ht_lt
  have hv_tr : 0 < qssSol r (qssMkState u₀ v₀) t_tr 1 := (mem_qssActiveSet_iff.mp hytr_act).2
  have heq : qssSol r (qssMkState (qssSol r (qssMkState u₀ v₀) t_tr 0)
      (qssSol r (qssMkState u₀ v₀) t_tr 1)) (qssPeakTime r u₀ v₀ - t_tr) 0 =
      criticalTargetCells r := by
    rw [qssMkState_coords]
    have h0 : qssSol r (qssMkState u₀ v₀) (qssPeakTime r u₀ v₀ - t_tr + t_tr) =
        qssSol r (qssSol r (qssMkState u₀ v₀) t_tr) (qssPeakTime r u₀ v₀ - t_tr) :=
      IsQssSol.eqOn_qssSol (qssActiveSet_subset_qssStateSet hytr_act) (hy.shift ht_tr)
        (sub_nonneg.mpr ht_lt.le)
    rw [sub_add_cancel] at h0
    rw [← h0, qssSol_targetCells_at_qssPeakTime r hu hv]
  have huniq := (existsUnique_qssPeakTime r hu_tr hv_tr).unique
    ⟨sub_pos.mpr ht_lt, heq⟩
    ⟨qssPeakTime_pos r hu_tr hv_tr, qssSol_targetCells_at_qssPeakTime r hu_tr hv_tr⟩
  linarith

/-! ### Antiviral Treatment Effectiveness (`Definition \ref{def:anttreat}`) -/

/-- A treatment with viral peak time `t_peak_tr` is effective relative to `t_peak` if
`t_peak_tr < t_peak`. -/
def TreatmentEffective (t_peak t_peak_tr : ℝ) : Prop := t_peak_tr < t_peak

/-- Definitional unfolding of `TreatmentEffective`. -/
theorem treatmentEffective_def (t_peak t_peak_tr : ℝ) :
    TreatmentEffective t_peak t_peak_tr = (t_peak_tr < t_peak) := rfl

@[simp]
theorem treatmentEffective_iff (t_peak t_peak_tr : ℝ) :
    TreatmentEffective t_peak t_peak_tr ↔ t_peak_tr < t_peak := Iff.rfl

/-- A treatment with viral peak time `t_peak_tr` is ineffective relative to `t_peak` if
`t_peak ≤ t_peak_tr`. -/
def TreatmentIneffective (t_peak t_peak_tr : ℝ) : Prop := t_peak ≤ t_peak_tr

/-- Definitional unfolding of `TreatmentIneffective`. -/
theorem treatmentIneffective_def (t_peak t_peak_tr : ℝ) :
    TreatmentIneffective t_peak t_peak_tr = (t_peak ≤ t_peak_tr) := rfl

@[simp]
theorem treatmentIneffective_iff (t_peak t_peak_tr : ℝ) :
    TreatmentIneffective t_peak t_peak_tr ↔ t_peak ≤ t_peak_tr := Iff.rfl

/-- Viral load peak time for the QSS trajectory under inhibition `(η_β, η_p)` at `t_tr`. -/
noncomputable def qssTreatedPeakTime (r : TargetCellRates) (u₀ v₀ t_tr η_β η_p : ℝ)
    (hβ : η_β < 1) (hp : η_p < 1) : ℝ :=
  t_tr + qssPeakTime (r.inhibit η_β η_p hβ hp)
    (qssSol r (qssMkState u₀ v₀) t_tr 0) (qssSol r (qssMkState u₀ v₀) t_tr 1)

/-- Definitional unfolding of `qssTreatedPeakTime`. -/
theorem qssTreatedPeakTime_def (r : TargetCellRates) (u₀ v₀ t_tr η_β η_p : ℝ)
    (hβ : η_β < 1) (hp : η_p < 1) :
    qssTreatedPeakTime r u₀ v₀ t_tr η_β η_p hβ hp =
      t_tr + qssPeakTime (r.inhibit η_β η_p hβ hp)
        (qssSol r (qssMkState u₀ v₀) t_tr 0) (qssSol r (qssMkState u₀ v₀) t_tr 1) := rfl

/-! ### Critical Inhibition Threshold Monotonicity (`\eqref{eq:eta_p}`, `\eqref{eq:eta_beta}`,
`Figure \ref{fig:eta_c_tr}`) -/

/-- `criticalInhibitP r` (and hence `criticalInhibitBeta r`) is strictly increasing on `(0, ∞)`. -/
theorem criticalInhibitP_strictMonoOn (r : TargetCellRates) :
    StrictMonoOn (criticalInhibitP r) (Ioi 0) := fun _ hu₁ _ _ hlt ↦ by
  rw [criticalInhibitP_eq_one_sub_div, criticalInhibitP_eq_one_sub_div]
  linarith [div_lt_div_of_pos_left (criticalTargetCells_pos r) hu₁ hlt]

/-- Along any active untreated 3-state trajectory, `t_tr ↦ criticalInhibitP r (U(t_tr))` is
strictly decreasing on `[0, ∞)`. -/
theorem criticalInhibitP_strictAntiOn_untreated (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX) :
    StrictAntiOn (fun t_tr ↦ criticalInhibitP r (untreatedSol r x₀ t_tr 0)) (Ici 0) := by
  have hx := (untreatedSol_spec r (activeStateSetX_subset_stateSetX hx₀)).1
  have hu₀ := (mem_activeStateSetX_iff.mp hx₀).1
  exact fun _ ht₁ _ ht₂ hlt ↦ criticalInhibitP_strictMonoOn r (hx.targetCells_pos hu₀ ht₂)
    (hx.targetCells_pos hu₀ ht₁) (hx.strictAnti_targetCells hx₀ ht₁ ht₂ hlt)

/-- Along any active untreated QSS trajectory, `t_tr ↦ criticalInhibitP r (U(t_tr))` is strictly
decreasing on `[0, ∞)` and vanishes at `t_c` whenever `U(t_c) = criticalTargetCells r`. -/
theorem criticalInhibitP_strictAntiOn_qss (r : TargetCellRates) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ qssActiveSet) :
    StrictAntiOn (fun t_tr ↦ criticalInhibitP r (qssSol r y₀ t_tr 0)) (Ici 0) ∧
      ∀ t_c : ℝ, qssSol r y₀ t_c 0 = criticalTargetCells r →
        criticalInhibitP r (qssSol r y₀ t_c 0) = 0 := by
  have hy := (qssSol_spec r (qssActiveSet_subset_qssStateSet hy₀)).1
  have hu₀ := (mem_qssActiveSet_iff.mp hy₀).1
  refine ⟨fun _ ht₁ _ ht₂ hlt ↦ criticalInhibitP_strictMonoOn r (hy.targetCells_pos hu₀ ht₂)
      (hy.targetCells_pos hu₀ ht₁) (hy.strictAnti_targetCells hy₀ ht₁ ht₂ hlt), fun t_c htc ↦ ?_⟩
  rw [htc, criticalInhibitP_eq_one_sub_div, div_self (criticalTargetCells_pos r).ne', sub_self]

/-! ### Private Algebraic and Neighborhood Helpers -/

private theorem treatedReprodNumber_lt_one_of_gt_criticalInhibitP (r : TargetCellRates)
    {u η_p : ℝ} (hu : 0 < u) (hη : criticalInhibitP r u < η_p) :
    treatedReprodNumber r u 0 η_p < 1 := by
  rw [treatedReprodNumber_eq_mul_reprodNumber, sub_zero, one_mul,
    reprodNumber_eq_div_criticalTargetCells, criticalInhibitP_eq_one_sub_div] at *
  have h2 := mul_lt_mul_of_pos_right (by linarith : 1 - η_p < criticalTargetCells r / u)
    (div_pos hu (criticalTargetCells_pos r))
  rwa [show criticalTargetCells r / u * (u / criticalTargetCells r) = 1 by
    field_simp [hu.ne', (criticalTargetCells_pos r).ne'] ] at h2

private theorem treatedReprodNumber_lt_one_of_gt_criticalInhibitBeta (r : TargetCellRates)
    {u η_β : ℝ} (hu : 0 < u) (hη : criticalInhibitBeta r u < η_β) :
    treatedReprodNumber r u η_β 0 < 1 := by
  rw [treatedReprodNumber_eq_mul_reprodNumber, sub_zero, mul_one]
  simpa [treatedReprodNumber_eq_mul_reprodNumber] using
    treatedReprodNumber_lt_one_of_gt_criticalInhibitP r hu
      (by simpa [criticalInhibitBeta_eq_criticalInhibitP] using hη)

private theorem one_lt_treatedReprodNumber_of_lt_criticalInhibitP (r : TargetCellRates)
    {u η_p : ℝ} (hu : 0 < u) (hη : η_p < criticalInhibitP r u) :
    1 < treatedReprodNumber r u 0 η_p := by
  rw [treatedReprodNumber_eq_mul_reprodNumber, sub_zero, one_mul,
    reprodNumber_eq_div_criticalTargetCells, criticalInhibitP_eq_one_sub_div] at *
  have h2 := mul_lt_mul_of_pos_right (by linarith : criticalTargetCells r / u < 1 - η_p)
    (div_pos hu (criticalTargetCells_pos r))
  rwa [show criticalTargetCells r / u * (u / criticalTargetCells r) = 1 by
    field_simp [hu.ne', (criticalTargetCells_pos r).ne'] ] at h2

private theorem one_lt_treatedReprodNumber_of_lt_criticalInhibitBeta (r : TargetCellRates)
    {u η_β : ℝ} (hu : 0 < u) (hη : η_β < criticalInhibitBeta r u) :
    1 < treatedReprodNumber r u η_β 0 := by
  rw [treatedReprodNumber_eq_mul_reprodNumber, sub_zero, mul_one]
  simpa [treatedReprodNumber_eq_mul_reprodNumber] using
    one_lt_treatedReprodNumber_of_lt_criticalInhibitP r hu
      (by simpa [criticalInhibitBeta_eq_criticalInhibitP] using hη)

private theorem qssPeakTime_eq_zero_of_le (r : TargetCellRates) {u v : ℝ}
    (hu : u ≤ criticalTargetCells r) : qssPeakTime r u v = 0 := by
  classical rw [qssPeakTime_def, dite_eq_right]; exact fun h ↦ not_lt_of_ge hu h.1

private theorem exists_Ioc_neg_of_hasDerivWithinAt_neg {f : ℝ → ℝ} {a d : ℝ}
    (hfa : f a = 0) (hd : HasDerivWithinAt f d (Ici a) a) (hd_neg : d < 0) :
    ∃ t_star > a, ∀ t ∈ Ioc a t_star, f t < 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivWithinAt_iff_tendsto_slope.mp hd).eventually (Iio_mem_nhds hd_neg))
  refine ⟨a + δ / 2, by linarith, fun t ht ↦ ?_⟩
  have hdt : 0 < t - a := sub_pos.mpr ht.1
  have hmem : t ∈ Metric.ball a δ ∩ (Ici a \ {a}) :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hdt]; linarith [ht.2], ⟨ht.1.le, ht.1.ne'⟩⟩
  have hsl : (t - a)⁻¹ * (f t - f a) < 0 := by
    simpa [slope_def_field, div_eq_inv_mul] using hball hmem
  rw [hfa, sub_zero] at hsl
  by_contra hge
  exact not_le_of_gt hsl (mul_nonneg (inv_nonneg.mpr hdt.le) (not_lt.mp hge))

/-! ### Super-Threshold Effectiveness (`Theorem \ref{theo:mainresult}` Item (i)) -/

/-- Under the two-state QSS model, any antiviral treatment `(η_β, η_p)` initiated at
`0 < t_tr < qssPeakTime r u₀ v₀` with `treatedReprodNumber r (U(t_tr)) η_β η_p < 1` is effective,
has strictly negative post-treatment viral derivative, and attains its strict global maximum on
`[0, ∞)` at `t_tr`. -/
theorem qss_antiviral_effective_of_treatedReprodNumber_lt_one (r : TargetCellRates)
    {u₀ v₀ t_tr η_β η_p : ℝ} (hu : criticalTargetCells r < u₀) (hv : 0 < v₀)
    (ht_pos : 0 < t_tr) (ht_lt : t_tr < qssPeakTime r u₀ v₀) (hβ : η_β < 1) (hp : η_p < 1)
    (hR : treatedReprodNumber r (qssSol r (qssMkState u₀ v₀) t_tr 0) η_β η_p < 1) :
    qssTreatedPeakTime r u₀ v₀ t_tr η_β η_p hβ hp = t_tr ∧
      TreatmentEffective (qssPeakTime r u₀ v₀) (qssTreatedPeakTime r u₀ v₀ t_tr η_β η_p hβ hp) ∧
      (∀ t > t_tr,
        deriv (fun s ↦ qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β η_p hβ hp s 1) t < 0) ∧
      ∀ t ≥ 0, t ≠ t_tr →
        qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β η_p hβ hp t 1 <
          qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β η_p hβ hp t_tr 1 := by
  obtain ⟨hy₀_act, hy1⟩ := qss_active_of_gt_critical r hu hv
  let y₀ := qssMkState u₀ v₀; let r' := r.inhibit η_β η_p hβ hp
  have hy₀_st := qssActiveSet_subset_qssStateSet hy₀_act
  have hytr_act := hy1.mem_qssActiveSet hy₀_act ht_pos.le
  have hy2 := (qssSol_spec r' (qssActiveSet_subset_qssStateSet hytr_act)).1
  have hu_lt_Uc' : qssSol r y₀ t_tr 0 < criticalTargetCells r' := by
    rw [reprodNumber_lt_one_iff, reprodNumber_inhibit]; exact hR
  have hpeak_eq : qssTreatedPeakTime r u₀ v₀ t_tr η_β η_p hβ hp = t_tr := by
    rw [qssTreatedPeakTime_def, qssPeakTime_eq_zero_of_le r' hu_lt_Uc'.le, add_zero]
  have hderiv_neg : ∀ t > t_tr,
      deriv (fun s ↦ qssTreatedSol r y₀ t_tr η_β η_p hβ hp s 1) t < 0 := fun t ht ↦ by
    have hd1 := coord2_hasDerivAt (qssTreatedSol_hasDerivAt_of_gt r hy₀_st ht_pos.le hβ hp ht) 1
    rw [hd1.deriv, qssField_apply_one, qssTreatedSol_of_ge ht.le]
    have hu_le : qssSol r' (qssSol r y₀ t_tr) (t - t_tr) 0 ≤ qssSol r y₀ t_tr 0 := by
      simpa [qssSol_zero] using (hy2.strictAnti_targetCells hytr_act).antitoneOn le_rfl
        (sub_nonneg.mpr ht.le) (sub_nonneg.mpr ht.le)
    have hR_lt := (reprodNumber_lt_one_iff r' _).mp (hu_le.trans_lt hu_lt_Uc')
    have hdrift : r'.p * r'.beta / r'.c * qssSol r' (qssSol r y₀ t_tr) (t - t_tr) 0 - r'.delta =
        (reprodNumber r' (qssSol r' (qssSol r y₀ t_tr) (t - t_tr) 0) - 1) * r'.delta := by
      rw [reprodNumber_def]; field_simp [r'.c_pos.ne', r'.delta_pos.ne']
    rw [hdrift]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hR_lt) r'.delta_pos)
      (hy2.virusLoad_pos (mem_qssActiveSet_iff.mp hytr_act).2 (sub_nonneg.mpr ht.le))
  refine ⟨hpeak_eq, by simpa [hpeak_eq] using ht_lt, hderiv_neg, fun t ht0 hne ↦ ?_⟩
  have hv_cont : ContinuousOn (fun s ↦ qssTreatedSol r y₀ t_tr η_β η_p hβ hp s 1) (Ici 0) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn
      (qssTreatedSol_continuousOn r hy₀_st ht_pos.le hβ hp)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_of_deriv_pos (convex_Icc 0 t_tr) (hv_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hev : (fun τ ↦ qssTreatedSol r y₀ t_tr η_β η_p hβ hp τ 1) =ᶠ[𝓝 s]
            (fun τ ↦ qssSol r y₀ τ 1) :=
          Filter.mem_of_superset (Iio_mem_nhds hs.2) fun _ (hτ : _ < t_tr) ↦
            congrArg (· 1) (qssTreatedSol_of_lt hτ)
        rw [hev.deriv_eq]; exact qss_deriv_virusLoad_pos_of_lt r hu hv hs.1 (hs.2.trans ht_lt))
      ⟨ht0, hlt.le⟩ ⟨ht_pos.le, le_rfl⟩ hlt
  · exact strictAntiOn_of_deriv_neg (convex_Ici t_tr)
      (hv_cont.mono (Ici_subset_Ici.mpr ht_pos.le)) (fun s hs ↦ hderiv_neg s (by simpa using hs))
      le_rfl hgt.le hgt

/-- Super-threshold replication inhibition (`η_p > η_p^c(t_tr)`, `η_β = 0`) is effective under the
two-state QSS model, with strict global maximum of viral load at `t_tr`. -/
theorem qss_antiviral_effective_of_gt_criticalInhibitP (r : TargetCellRates)
    {u₀ v₀ t_tr η_p : ℝ} (hu : criticalTargetCells r < u₀) (hv : 0 < v₀)
    (ht_pos : 0 < t_tr) (ht_lt : t_tr < qssPeakTime r u₀ v₀) (hp : η_p < 1)
    (hη : criticalInhibitP r (qssSol r (qssMkState u₀ v₀) t_tr 0) < η_p) :
    qssTreatedPeakTime r u₀ v₀ t_tr 0 η_p zero_lt_one hp = t_tr ∧
      TreatmentEffective (qssPeakTime r u₀ v₀)
        (qssTreatedPeakTime r u₀ v₀ t_tr 0 η_p zero_lt_one hp) ∧
      (∀ t > t_tr,
        deriv (fun s ↦ qssTreatedSol r (qssMkState u₀ v₀) t_tr 0 η_p zero_lt_one hp s 1) t < 0) ∧
      ∀ t ≥ 0, t ≠ t_tr →
        qssTreatedSol r (qssMkState u₀ v₀) t_tr 0 η_p zero_lt_one hp t 1 <
          qssTreatedSol r (qssMkState u₀ v₀) t_tr 0 η_p zero_lt_one hp t_tr 1 :=
  qss_antiviral_effective_of_treatedReprodNumber_lt_one r hu hv ht_pos ht_lt zero_lt_one hp
    (treatedReprodNumber_lt_one_of_gt_criticalInhibitP r
      (qssSol_targetCells_pos_of_gt_critical r hu hv ht_pos.le) hη)

/-- Super-threshold infection inhibition (`η_β > η_β^c(t_tr)`, `η_p = 0`) is effective under the
two-state QSS model, with strict global maximum of viral load at `t_tr`. -/
theorem qss_antiviral_effective_of_gt_criticalInhibitBeta (r : TargetCellRates)
    {u₀ v₀ t_tr η_β : ℝ} (hu : criticalTargetCells r < u₀) (hv : 0 < v₀)
    (ht_pos : 0 < t_tr) (ht_lt : t_tr < qssPeakTime r u₀ v₀) (hβ : η_β < 1)
    (hη : criticalInhibitBeta r (qssSol r (qssMkState u₀ v₀) t_tr 0) < η_β) :
    qssTreatedPeakTime r u₀ v₀ t_tr η_β 0 hβ zero_lt_one = t_tr ∧
      TreatmentEffective (qssPeakTime r u₀ v₀)
        (qssTreatedPeakTime r u₀ v₀ t_tr η_β 0 hβ zero_lt_one) ∧
      (∀ t > t_tr,
        deriv (fun s ↦ qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β 0 hβ zero_lt_one s 1) t < 0) ∧
      ∀ t ≥ 0, t ≠ t_tr →
        qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β 0 hβ zero_lt_one t 1 <
          qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β 0 hβ zero_lt_one t_tr 1 :=
  qss_antiviral_effective_of_treatedReprodNumber_lt_one r hu hv ht_pos ht_lt hβ zero_lt_one
    (treatedReprodNumber_lt_one_of_gt_criticalInhibitBeta r
      (qssSol_targetCells_pos_of_gt_critical r hu hv ht_pos.le) hη)

/-- Exact three-state super-threshold replication inhibition: if `η_p > η_p^c(U(t_tr))` and
`p (1 - η_p) I(t_tr) ≤ c V(t_tr)`, then `V_tr` has strictly negative derivative on `(t_tr, ∞)` and
is strictly decreasing on `[t_tr, ∞)`. -/
theorem threeState_virusLoad_strictAnti_of_gt_criticalInhibitP (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX) {t_tr η_p : ℝ}
    (ht_pos : 0 < t_tr) (hp : η_p < 1)
    (hη : criticalInhibitP r (untreatedSol r x₀ t_tr 0) < η_p)
    (hjump : r.p * (1 - η_p) * untreatedSol r x₀ t_tr 1 ≤ r.c * untreatedSol r x₀ t_tr 2) :
    (∀ t > t_tr, deriv (fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2) t < 0) ∧
      StrictAntiOn (fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2) (Ici t_tr) := by
  let r' := r.inhibit 0 η_p zero_lt_one hp; let xtr := untreatedSol r x₀ t_tr
  have hx₀_st := activeStateSetX_subset_stateSetX hx₀
  have hxtr_act := (untreatedSol_spec r hx₀_st).1.mem_activeStateSetX hx₀ ht_pos.le
  have hxtr_st := activeStateSetX_subset_stateSetX hxtr_act
  have hx2 := (untreatedSol_spec r' hxtr_st).1
  have hu_lt_Uc' : xtr 0 < criticalTargetCells r' := by
    rw [reprodNumber_lt_one_iff, reprodNumber_inhibit]
    exact treatedReprodNumber_lt_one_of_gt_criticalInhibitP r
      (mem_activeStateSetX_iff.mp hxtr_act).1 hη
  let z : ℝ → ℝ := fun τ ↦ r'.p * untreatedSol r' xtr τ 1 - r'.c * untreatedSol r' xtr τ 2
  have hz_cont : ContinuousOn z (Ici 0) :=
    (continuousOn_const.mul ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn
      hx2.continuousOn)).sub
    (continuousOn_const.mul ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
      hx2.continuousOn))
  have hz_neg : ∀ τ > 0, z τ < 0 := fun τ hτ ↦ by
    let g : ℝ → ℝ := fun s ↦ z s * Real.exp ((r'.delta + r'.c) * s)
    have hg_cont : ContinuousOn g (Icc 0 τ) :=
      (hz_cont.mono Icc_subset_Ici_self).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hg_anti : StrictAntiOn g (Icc 0 τ) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 τ) hg_cont fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hc := hx2.hasDerivAt_coords hs.1
      have hdz : HasDerivAt z
          (r'.c * r'.delta * (reprodNumber r' (untreatedSol r' xtr s 0) - 1) *
            untreatedSol r' xtr s 2 - (r'.delta + r'.c) * z s) s := by
        convert (hc.2.1.const_mul r'.p).sub (hc.2.2.const_mul r'.c) using 1
        dsimp only [z]; rw [reprodNumber_def]; field_simp [r'.c_pos.ne', r'.delta_pos.ne']; ring
      have hd_exp : HasDerivAt (fun u ↦ Real.exp ((r'.delta + r'.c) * u))
          ((r'.delta + r'.c) * Real.exp ((r'.delta + r'.c) * s)) s :=
        (((hasDerivAt_id' s).const_mul (r'.delta + r'.c)).exp).congr_deriv (by ring)
      have hdg : HasDerivAt g
          (r'.c * r'.delta * (reprodNumber r' (untreatedSol r' xtr s 0) - 1) *
            untreatedSol r' xtr s 2 * Real.exp ((r'.delta + r'.c) * s)) s := by
        convert hdz.mul hd_exp using 1; ring
      rw [hdg.deriv]
      have hu_le : untreatedSol r' xtr s 0 ≤ xtr 0 := by
        simpa [untreatedSol_zero] using hx2.antitone_targetCells hxtr_st le_rfl hs.1.le hs.1.le
      have hR_lt := (reprodNumber_lt_one_iff r' _).mp (hu_le.trans_lt hu_lt_Uc')
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos r'.c_pos r'.delta_pos) (sub_neg.mpr hR_lt))
        (hx2.virusLoad_pos hxtr_act hs.1.le)) (Real.exp_pos _)
    have hg0 : g 0 ≤ 0 := by
      simp only [g, z, untreatedSol_zero, mul_zero, Real.exp_zero, mul_one]
      simpa [r', TargetCellRates.inhibit_p, TargetCellRates.inhibit_c] using sub_nonpos.mpr hjump
    exact neg_of_mul_neg_left ((hg_anti ⟨le_rfl, hτ.le⟩ ⟨hτ.le, le_rfl⟩ hτ).trans_le hg0)
      (Real.exp_pos _).le
  have hderiv_neg : ∀ t > t_tr,
      deriv (fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2) t < 0 := fun t ht ↦ by
    have hd2 := coord3_hasDerivAt
      (treatedSol_hasDerivAt_of_gt r hx₀_st ht_pos.le zero_lt_one hp ht) 2
    rw [hd2.deriv, targetCellField_apply_two, treatedSol_of_ge ht.le]
    exact hz_neg (t - t_tr) (sub_pos.mpr ht)
  exact ⟨hderiv_neg, strictAntiOn_of_deriv_neg (convex_Ici t_tr)
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
      ((treatedSol_continuousOn r hx₀_st ht_pos.le zero_lt_one hp).mono
        (Ici_subset_Ici.mpr ht_pos.le))) fun s hs ↦ hderiv_neg s (by simpa using hs)⟩


/-- Exact three-state local maximum under super-threshold replication inhibition: when untreated
viral load is increasing (`0 < deriv V t_tr`), `η_p > η_p^c(U(t_tr))`, and
`p (1 - η_p) I(t_tr) ≤ c V(t_tr)`, the treated viral load is strictly decreasing on `[t_tr, ∞)` and
attains a local maximum at `t_tr`. -/
theorem threeState_antiviral_localMax_of_gt_criticalInhibitP (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX) {t_tr η_p : ℝ}
    (ht_pos : 0 < t_tr) (hp : η_p < 1)
    (hinc : 0 < deriv (fun s ↦ untreatedSol r x₀ s 2) t_tr)
    (hη : criticalInhibitP r (untreatedSol r x₀ t_tr 0) < η_p)
    (hjump : r.p * (1 - η_p) * untreatedSol r x₀ t_tr 1 ≤ r.c * untreatedSol r x₀ t_tr 2) :
    (∀ t > t_tr, deriv (fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2) t < 0) ∧
      StrictAntiOn (fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2) (Ici t_tr) ∧
      IsLocalMax (fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2) t_tr := by
  obtain ⟨hneg, hanti⟩ :=
    threeState_virusLoad_strictAnti_of_gt_criticalInhibitP r hx₀ ht_pos hp hη hjump
  refine ⟨hneg, hanti, ?_⟩
  have hx₀_st := activeStateSetX_subset_stateSetX hx₀
  have hx := (untreatedSol_spec r hx₀_st).1
  let vel : ℝ → ℝ := fun s ↦ r.p * untreatedSol r x₀ s 1 - r.c * untreatedSol r x₀ s 2
  have hvel_cont : ContinuousAt vel t_tr := by
    have h1 := ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn
      hx.continuousOn).continuousAt (Ici_mem_nhds ht_pos)
    have h2 := ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
      hx.continuousOn).continuousAt (Ici_mem_nhds ht_pos)
    exact (continuousAt_const.mul h1).sub (continuousAt_const.mul h2)
  have hvel_pos : 0 < vel t_tr := by
    have hd := ((hx.hasDerivAt_coords ht_pos).2.2).deriv
    dsimp [vel]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    ((hvel_cont.eventually (Ioi_mem_nhds hvel_pos)).and (Ioi_mem_nhds ht_pos))
  have hmem_δ : ∀ s ∈ Icc (t_tr - δ / 2) t_tr, s ∈ Metric.ball t_tr δ := fun s hs ↦
    Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hV_cont : ContinuousOn (fun s ↦ untreatedSol r x₀ s 2) (Icc (t_tr - δ / 2) t_tr) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).mono
      fun s hs ↦ ((hδ (hmem_δ s hs)).2).le
  have hmono : StrictMonoOn (fun s ↦ untreatedSol r x₀ s 2) (Icc (t_tr - δ / 2) t_tr) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (t_tr - δ / 2) t_tr) hV_cont fun s hs ↦ ?_
    have hs_mem := hmem_δ s (interior_subset hs)
    have hs_pos : 0 < s := (hδ hs_mem).2
    rw [((hx.hasDerivAt_coords hs_pos).2.2).deriv]
    exact (hδ hs_mem).1
  have hIoo_sub : Ioo (t_tr - δ / 2) (t_tr + 1) ∈ 𝓝 t_tr := Ioo_mem_nhds (by linarith) (by linarith)
  refine IsMaxOn.isLocalMax (s := Ioo (t_tr - δ / 2) (t_tr + 1)) (fun s hs ↦ ?_) hIoo_sub
  have heq_tr : treatedSol r x₀ t_tr 0 η_p zero_lt_one hp t_tr 2 = untreatedSol r x₀ t_tr 2 :=
    congrArg (· 2) (treatedSol_at_treatment r x₀ t_tr 0 η_p zero_lt_one hp)
  rcases le_or_gt s t_tr with hle | hgt
  · have heq : treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2 = untreatedSol r x₀ s 2 := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact heq_tr
      · exact congrArg (· 2) (treatedSol_of_lt hlt)
    change treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2 ≤
      treatedSol r x₀ t_tr 0 η_p zero_lt_one hp t_tr 2
    rw [heq, heq_tr]
    exact hmono.monotoneOn ⟨hs.1.le, hle⟩ ⟨by linarith [hδ_pos], le_rfl⟩ hle
  · exact (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt).le

/-- Exact three-state effectiveness on the viral spreading interval `(t_check_V, t_hat_V)`: if
`0 < t_check_V`, `t_tr ∈ (t_check_V, t_hat_V)` with `0 < deriv V` across `(t_check_V, t_hat_V)`,
`η_p > η_p^c(U(t_tr))`, and `p (1 - η_p) I(t_tr) ≤ c V(t_tr)`, then `V_tr` has strictly negative
derivative on `(t_tr, ∞)`, attains a local maximum at `t_tr`, and attains its strict global maximum
on `[t_check_V, ∞)` at `t_tr`. -/
theorem threeState_antiviral_effective_of_gt_criticalInhibitP (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX)
    {t_check_V t_hat_V t_tr η_p : ℝ} (ht_check : 0 < t_check_V)
    (ht_mem : t_tr ∈ Ioo t_check_V t_hat_V)
    (hd_pos : ∀ t ∈ Ioo t_check_V t_hat_V, 0 < deriv (fun s ↦ untreatedSol r x₀ s 2) t)
    (hp : η_p < 1) (hη : criticalInhibitP r (untreatedSol r x₀ t_tr 0) < η_p)
    (hjump : r.p * (1 - η_p) * untreatedSol r x₀ t_tr 1 ≤ r.c * untreatedSol r x₀ t_tr 2) :
    let V_tr := fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2
    (∀ t > t_tr, deriv V_tr t < 0) ∧
      StrictAntiOn V_tr (Ici t_tr) ∧
      IsLocalMax V_tr t_tr ∧
      ∀ t ∈ Ici t_check_V, t ≠ t_tr → V_tr t < V_tr t_tr := by
  intro V_tr
  have ht_pos : 0 < t_tr := ht_check.trans ht_mem.1
  obtain ⟨hneg, hanti, hlocal⟩ := threeState_antiviral_localMax_of_gt_criticalInhibitP r hx₀ ht_pos
    hp (hd_pos t_tr ht_mem) hη hjump
  refine ⟨hneg, hanti, hlocal, fun t ht hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn V_tr (Icc t_check_V t_tr) :=
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
        (treatedSol_continuousOn r (activeStateSetX_subset_stateSetX hx₀) ht_pos.le
          zero_lt_one hp)).mono fun _ hs ↦ ht_check.le.trans hs.1
    have hmono : StrictMonoOn V_tr (Icc t_check_V t_tr) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t_check_V t_tr) hcont fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hev : V_tr =ᶠ[𝓝 s] fun τ ↦ untreatedSol r x₀ τ 2 :=
        Filter.mem_of_superset (Iio_mem_nhds hs.2) fun _ hτ ↦ congrArg (· 2) (treatedSol_of_lt hτ)
      rw [hev.deriv_eq]
      exact hd_pos s ⟨hs.1, hs.2.trans ht_mem.2⟩
    exact hmono ⟨ht, hlt.le⟩ ⟨ht_mem.1.le, le_rfl⟩ hlt
  · exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
/-! ### Super-Threshold Treatment Comparison (`Theorem \ref{theo:mainresult}` Item (ii)) -/

private theorem qss_compare_virusLoad_aux (r : TargetCellRates) {u₀ v₀ t_tr η_β₁ η_p₁ η_β₂ η_p₂ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) (ht_pos : 0 < t_tr)
    (hβ₁ : η_β₁ < 1) (hp₁ : η_p₁ < 1) (hβ₂ : η_β₂ < 1) (hp₂ : η_p₂ < 1)
    (hprod : (1 - η_p₂) * (1 - η_β₂) < (1 - η_p₁) * (1 - η_β₁)) :
    ∃ t_star > t_tr, ∀ t ∈ Ioc t_tr t_star,
      qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β₂ η_p₂ hβ₂ hp₂ t 1 <
        qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β₁ η_p₁ hβ₁ hp₁ t 1 := by
  obtain ⟨hy₀_act, hy1⟩ := qss_active_of_gt_critical r hu hv
  have hy₀_st := qssActiveSet_subset_qssStateSet hy₀_act
  have hytr := mem_qssActiveSet_iff.mp (hy1.mem_qssActiveSet hy₀_act ht_pos.le)
  have h1 := coord2_hasDerivWithinAt
    (qssTreatedSol_hasDerivWithinAt_at_treatment r hy₀_st ht_pos.le hβ₁ hp₁) 1
  have h2 := coord2_hasDerivWithinAt
    (qssTreatedSol_hasDerivWithinAt_at_treatment r hy₀_st ht_pos.le hβ₂ hp₂) 1
  have hd_diff : HasDerivWithinAt
      (fun s ↦ qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β₂ η_p₂ hβ₂ hp₂ s 1 -
        qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β₁ η_p₁ hβ₁ hp₁ s 1)
      ((r.p * r.beta / r.c * ((1 - η_p₂) * (1 - η_β₂) - (1 - η_p₁) * (1 - η_β₁))) *
        qssSol r (qssMkState u₀ v₀) t_tr 0 * qssSol r (qssMkState u₀ v₀) t_tr 1)
      (Ici t_tr) t_tr := by
    convert h2.fun_sub h1 using 1
    simp only [qssField_apply_one, TargetCellRates.inhibit_p, TargetCellRates.inhibit_beta,
      TargetCellRates.inhibit_c, TargetCellRates.inhibit_delta]; ring
  have hd_neg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (div_pos (mul_pos r.p_pos r.beta_pos) r.c_pos) (sub_neg.mpr hprod)) hytr.1) hytr.2
  obtain ⟨t_star, hts_gt, hts⟩ := exists_Ioc_neg_of_hasDerivWithinAt_neg (by simp) hd_diff hd_neg
  exact ⟨t_star, hts_gt, fun t ht ↦ sub_neg.mp (hts t ht)⟩

/-- QSS comparison of two super-threshold replication inhibitions `η_p^c(t_tr) < η₁ < η₂ < 1`:
both treatments are effective and `V₂(t) < V₁(t)` on `(t_tr, t_star]` for some `t_star > t_tr`. -/
theorem qss_antiviral_compare_inhibitP (r : TargetCellRates) {u₀ v₀ t_tr η₁ η₂ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀)
    (ht_pos : 0 < t_tr) (ht_lt : t_tr < qssPeakTime r u₀ v₀)
    (hη₁ : criticalInhibitP r (qssSol r (qssMkState u₀ v₀) t_tr 0) < η₁)
    (hη₁₂ : η₁ < η₂) (hη₂ : η₂ < 1) :
    TreatmentEffective (qssPeakTime r u₀ v₀)
        (qssTreatedPeakTime r u₀ v₀ t_tr 0 η₁ zero_lt_one (hη₁₂.trans hη₂)) ∧
      TreatmentEffective (qssPeakTime r u₀ v₀)
        (qssTreatedPeakTime r u₀ v₀ t_tr 0 η₂ zero_lt_one hη₂) ∧
      ∃ t_star > t_tr, ∀ t ∈ Ioc t_tr t_star,
        qssTreatedSol r (qssMkState u₀ v₀) t_tr 0 η₂ zero_lt_one hη₂ t 1 <
          qssTreatedSol r (qssMkState u₀ v₀) t_tr 0 η₁ zero_lt_one (hη₁₂.trans hη₂) t 1 :=
  ⟨(qss_antiviral_effective_of_gt_criticalInhibitP r hu hv ht_pos ht_lt (hη₁₂.trans hη₂) hη₁).2.1,
    (qss_antiviral_effective_of_gt_criticalInhibitP r hu hv ht_pos ht_lt hη₂
      (hη₁.trans hη₁₂)).2.1,
    qss_compare_virusLoad_aux r hu hv ht_pos zero_lt_one (hη₁₂.trans hη₂) zero_lt_one hη₂
      (by linarith)⟩

/-- QSS comparison of two super-threshold infection inhibitions `η_β^c(t_tr) < η₁ < η₂ < 1`:
both treatments are effective and `V₂(t) < V₁(t)` on `(t_tr, t_star]` for some `t_star > t_tr`. -/
theorem qss_antiviral_compare_inhibitBeta (r : TargetCellRates) {u₀ v₀ t_tr η₁ η₂ : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀)
    (ht_pos : 0 < t_tr) (ht_lt : t_tr < qssPeakTime r u₀ v₀)
    (hη₁ : criticalInhibitBeta r (qssSol r (qssMkState u₀ v₀) t_tr 0) < η₁)
    (hη₁₂ : η₁ < η₂) (hη₂ : η₂ < 1) :
    TreatmentEffective (qssPeakTime r u₀ v₀)
        (qssTreatedPeakTime r u₀ v₀ t_tr η₁ 0 (hη₁₂.trans hη₂) zero_lt_one) ∧
      TreatmentEffective (qssPeakTime r u₀ v₀)
        (qssTreatedPeakTime r u₀ v₀ t_tr η₂ 0 hη₂ zero_lt_one) ∧
      ∃ t_star > t_tr, ∀ t ∈ Ioc t_tr t_star,
        qssTreatedSol r (qssMkState u₀ v₀) t_tr η₂ 0 hη₂ zero_lt_one t 1 <
          qssTreatedSol r (qssMkState u₀ v₀) t_tr η₁ 0 (hη₁₂.trans hη₂) zero_lt_one t 1 :=
  ⟨(qss_antiviral_effective_of_gt_criticalInhibitBeta r hu hv ht_pos ht_lt (hη₁₂.trans hη₂)
      hη₁).2.1,
    (qss_antiviral_effective_of_gt_criticalInhibitBeta r hu hv ht_pos ht_lt hη₂
      (hη₁.trans hη₁₂)).2.1,
    qss_compare_virusLoad_aux r hu hv ht_pos (hη₁₂.trans hη₂) zero_lt_one hη₂ zero_lt_one
      (by linarith)⟩

/-- Exact three-state comparison for replication inhibition (`η₁ < η₂ < 1`) at `t_tr > 0`:
there exists `t_star > t_tr` such that `V₂(t) < V₁(t)` for all `t ∈ (t_tr, t_star]`. -/
theorem threeState_antiviral_compare_inhibitP (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX) {t_tr η₁ η₂ : ℝ}
    (ht_pos : 0 < t_tr) (hη₁₂ : η₁ < η₂) (hη₂ : η₂ < 1) :
    ∃ t_star > t_tr, ∀ t ∈ Ioc t_tr t_star,
      treatedSol r x₀ t_tr 0 η₂ zero_lt_one hη₂ t 2 <
        treatedSol r x₀ t_tr 0 η₁ zero_lt_one (hη₁₂.trans hη₂) t 2 := by
  have hx₀_st := activeStateSetX_subset_stateSetX hx₀
  have hi_pos := (untreatedSol_spec r hx₀_st).1.infectedCells_pos hx₀ ht_pos
  have h1 := coord3_hasDerivWithinAt
    (treatedSol_hasDerivWithinAt_at_treatment r hx₀_st ht_pos.le zero_lt_one (hη₁₂.trans hη₂)) 2
  have h2 := coord3_hasDerivWithinAt
    (treatedSol_hasDerivWithinAt_at_treatment r hx₀_st ht_pos.le zero_lt_one hη₂) 2
  have hd_diff : HasDerivWithinAt
      (fun s ↦ treatedSol r x₀ t_tr 0 η₂ zero_lt_one hη₂ s 2 -
        treatedSol r x₀ t_tr 0 η₁ zero_lt_one (hη₁₂.trans hη₂) s 2)
      (r.p * (η₁ - η₂) * untreatedSol r x₀ t_tr 1) (Ici t_tr) t_tr := by
    convert h2.fun_sub h1 using 1
    simp only [targetCellField_apply_two, TargetCellRates.inhibit_p, TargetCellRates.inhibit_c]
    ring
  have hd_neg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg r.p_pos (sub_neg.mpr hη₁₂)) hi_pos
  obtain ⟨t_star, hts_gt, hts⟩ := exists_Ioc_neg_of_hasDerivWithinAt_neg (by simp) hd_diff hd_neg
  exact ⟨t_star, hts_gt, fun t ht ↦ sub_neg.mp (hts t ht)⟩

/-- Exact three-state comparison for infection inhibition (`η₁ < η₂ < 1`) at `t_tr > 0`:
there exists `t_star > t_tr` such that `V₂(t) < V₁(t)` for all `t ∈ (t_tr, t_star]`. -/
theorem threeState_antiviral_compare_inhibitBeta (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX) {t_tr η₁ η₂ : ℝ}
    (ht_pos : 0 < t_tr) (hη₁₂ : η₁ < η₂) (hη₂ : η₂ < 1) :
    ∃ t_star > t_tr, ∀ t ∈ Ioc t_tr t_star,
      treatedSol r x₀ t_tr η₂ 0 hη₂ zero_lt_one t 2 <
        treatedSol r x₀ t_tr η₁ 0 (hη₁₂.trans hη₂) zero_lt_one t 2 := by
  have hx₀_st := activeStateSetX_subset_stateSetX hx₀
  have hxtr := mem_activeStateSetX_iff.mp ((untreatedSol_spec r hx₀_st).1.mem_activeStateSetX hx₀
    ht_pos.le)
  let x₁ := treatedSol r x₀ t_tr η₁ 0 (hη₁₂.trans hη₂) zero_lt_one
  let x₂ := treatedSol r x₀ t_tr η₂ 0 hη₂ zero_lt_one
  let dV : ℝ → ℝ := fun s ↦ r.p * (x₂ s 1 - x₁ s 1) - r.c * (x₂ s 2 - x₁ s 2)
  have hd₁ := treatedSol_hasDerivWithinAt_at_treatment r hx₀_st ht_pos.le (hη₁₂.trans hη₂)
    zero_lt_one
  have hd₂ := treatedSol_hasDerivWithinAt_at_treatment r hx₀_st ht_pos.le hη₂ zero_lt_one
  have hd_dV : HasDerivWithinAt dV
      (r.p * r.beta * (η₁ - η₂) * untreatedSol r x₀ t_tr 0 * untreatedSol r x₀ t_tr 2)
      (Ici t_tr) t_tr := by
    convert (((coord3_hasDerivWithinAt hd₂ 1).fun_sub (coord3_hasDerivWithinAt hd₁ 1)).const_mul
      r.p).fun_sub
      (((coord3_hasDerivWithinAt hd₂ 2).fun_sub (coord3_hasDerivWithinAt hd₁ 2)).const_mul r.c)
      using 1
    simp only [targetCellField_apply_one, targetCellField_apply_two, TargetCellRates.inhibit_beta,
      TargetCellRates.inhibit_delta, TargetCellRates.inhibit_p, TargetCellRates.inhibit_c]; ring
  have hdV_neg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos r.p_pos r.beta_pos) (sub_neg.mpr hη₁₂)) hxtr.1) hxtr.2.2
  obtain ⟨t_star, hts_gt, hts⟩ := exists_Ioc_neg_of_hasDerivWithinAt_neg (by simp [dV, x₁, x₂])
    hd_dV hdV_neg
  refine ⟨t_star, hts_gt, fun t ht ↦ ?_⟩
  have hsub_tr : Icc t_tr t_star ⊆ Ici 0 := fun _ hs ↦ ht_pos.le.trans hs.1
  have hcont : ContinuousOn (fun s ↦ x₂ s 2 - x₁ s 2) (Icc t_tr t_star) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
      ((treatedSol_continuousOn r hx₀_st ht_pos.le hη₂ zero_lt_one).mono hsub_tr)).sub
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
      ((treatedSol_continuousOn r hx₀_st ht_pos.le (hη₁₂.trans hη₂) zero_lt_one).mono hsub_tr))
  have hanti : StrictAntiOn (fun s ↦ x₂ s 2 - x₁ s 2) (Icc t_tr t_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t_tr t_star) hcont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hsub := (coord3_hasDerivAt
        (treatedSol_hasDerivAt_of_gt r hx₀_st ht_pos.le hη₂ zero_lt_one hs.1) 2).fun_sub
      (coord3_hasDerivAt
        (treatedSol_hasDerivAt_of_gt r hx₀_st ht_pos.le (hη₁₂.trans hη₂) zero_lt_one hs.1) 2)
    have hsub' : HasDerivAt (fun τ ↦ x₂ τ 2 - x₁ τ 2) (dV s) s := by
      convert hsub using 1
      simp only [dV, x₁, x₂, targetCellField_apply_two, TargetCellRates.inhibit_p,
        TargetCellRates.inhibit_c]; ring
    rw [hsub'.deriv]; exact hts s ⟨hs.1, hs.2.le⟩
  have hlt := hanti (left_mem_Icc.mpr hts_gt.le) ⟨ht.1.le, ht.2⟩ ht.1
  dsimp only at hlt; rw [show x₂ t_tr 2 - x₁ t_tr 2 = 0 by simp [x₁, x₂] ] at hlt
  exact sub_neg.mp hlt


/-! ### Compiling Counterexamples for Three-State Super-Threshold Antivirals -/

/-- Counterexample for the full three-state model under pure infection inhibition `η_β < 1`
(`η_p = 0`): whenever the untreated viral load is strictly increasing at `t_tr > 0`, the right
derivative of the treated viral load at `t_tr` equals the same positive value, so `V_tr` cannot
attain a local maximum at `t_tr` (even when `η_β > η_β^c(U(t_tr))`). -/
theorem treatedSol_not_localMax_at_treatment_of_pure_inhibitBeta (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX) {t_tr η_β : ℝ}
    (ht_pos : 0 < t_tr) (hβ : η_β < 1)
    (hinc : 0 < deriv (fun s ↦ untreatedSol r x₀ s 2) t_tr) :
    HasDerivWithinAt (fun s ↦ treatedSol r x₀ t_tr η_β 0 hβ zero_lt_one s 2)
        (deriv (fun s ↦ untreatedSol r x₀ s 2) t_tr) (Ici t_tr) t_tr ∧
      ¬ IsLocalMax (fun s ↦ treatedSol r x₀ t_tr η_β 0 hβ zero_lt_one s 2) t_tr := by
  have hx₀_st := activeStateSetX_subset_stateSetX hx₀
  have hd_unt : deriv (fun s ↦ untreatedSol r x₀ s 2) t_tr =
      r.p * untreatedSol r x₀ t_tr 1 - r.c * untreatedSol r x₀ t_tr 2 :=
    ((untreatedSol_spec r hx₀_st).1.hasDerivAt_coords ht_pos).2.2.deriv
  have hd2 : HasDerivWithinAt (fun s ↦ treatedSol r x₀ t_tr η_β 0 hβ zero_lt_one s 2)
      (deriv (fun s ↦ untreatedSol r x₀ s 2) t_tr) (Ici t_tr) t_tr := by
    have h := coord3_hasDerivWithinAt
      (treatedSol_hasDerivWithinAt_at_treatment r hx₀_st ht_pos.le hβ zero_lt_one) 2
    exact h.congr_deriv (by rw [hd_unt, targetCellField_apply_two]; simp)
  refine ⟨hd2, fun hmax ↦ ?_⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd2).eventually (Ioi_mem_nhds hinc)
  have hle : ∀ᶠ s in 𝓝[Ioi t_tr] t_tr,
      treatedSol r x₀ t_tr η_β 0 hβ zero_lt_one s 2 ≤
        treatedSol r x₀ t_tr η_β 0 hβ zero_lt_one t_tr 2 := hmax.filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ s in 𝓝[Ioi t_tr] t_tr,
      treatedSol r x₀ t_tr η_β 0 hβ zero_lt_one t_tr 2 <
        treatedSol r x₀ t_tr η_β 0 hβ zero_lt_one s 2 := by
    have hsub_nhds : 𝓝[Ioi t_tr] t_tr ≤ 𝓝[Ici t_tr \ {t_tr}] t_tr :=
      nhdsWithin_mono t_tr fun _ hs ↦ ⟨le_of_lt hs, ne_of_gt hs⟩
    filter_upwards [hslope.filter_mono hsub_nhds, self_mem_nhdsWithin] with s hsl hs
    have hpos : 0 < (s - t_tr)⁻¹ * (treatedSol r x₀ t_tr η_β 0 hβ zero_lt_one s 2 -
        treatedSol r x₀ t_tr η_β 0 hβ zero_lt_one t_tr 2) := by
      simpa [slope_def_field, div_eq_inv_mul] using hsl
    linarith [pos_of_mul_pos_right hpos (inv_pos.mpr (sub_pos.mpr hs)).le]
  obtain ⟨_, h1, h2⟩ := (hle.and hgt).exists; exact not_lt_of_ge h1 h2


/-- Counterexample for the full three-state model under pure replication inhibition `η_p < 1`
(`η_β = 0`): whenever `c V(t_tr) < p (1 - η_p) I(t_tr)` (i.e., `η_p < 1 - c V(t_tr) / (p I(t_tr))`),
the treated viral load has strictly positive right-hand derivative at `t_tr`, cannot attain a local
maximum at `t_tr`, and is not strictly decreasing on `[t_tr, ∞)`. -/
theorem treatedSol_not_localMax_at_treatment_of_pure_inhibitP (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX) {t_tr η_p : ℝ}
    (ht_pos : 0 < t_tr) (hp : η_p < 1)
    (hpos : r.c * untreatedSol r x₀ t_tr 2 < r.p * (1 - η_p) * untreatedSol r x₀ t_tr 1) :
    HasDerivWithinAt (fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2)
        (r.p * (1 - η_p) * untreatedSol r x₀ t_tr 1 - r.c * untreatedSol r x₀ t_tr 2)
        (Ici t_tr) t_tr ∧
      0 < r.p * (1 - η_p) * untreatedSol r x₀ t_tr 1 - r.c * untreatedSol r x₀ t_tr 2 ∧
      ¬ IsLocalMax (fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2) t_tr ∧
      ¬ StrictAntiOn (fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2) (Ici t_tr) := by
  have hx₀_st := activeStateSetX_subset_stateSetX hx₀
  have hd_pos : 0 < r.p * (1 - η_p) * untreatedSol r x₀ t_tr 1 - r.c * untreatedSol r x₀ t_tr 2 :=
    sub_pos.mpr hpos
  have hd2 : HasDerivWithinAt (fun s ↦ treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2)
      (r.p * (1 - η_p) * untreatedSol r x₀ t_tr 1 - r.c * untreatedSol r x₀ t_tr 2)
      (Ici t_tr) t_tr := by
    have h := coord3_hasDerivWithinAt
      (treatedSol_hasDerivWithinAt_at_treatment r hx₀_st ht_pos.le zero_lt_one hp) 2
    refine h.congr_deriv ?_
    rw [targetCellField_apply_two]
    simp [TargetCellRates.inhibit_p, TargetCellRates.inhibit_c]
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd2).eventually (Ioi_mem_nhds hd_pos)
  have hsub_nhds : 𝓝[Ioi t_tr] t_tr ≤ 𝓝[Ici t_tr \ {t_tr}] t_tr :=
    nhdsWithin_mono t_tr fun _ hs ↦ ⟨mem_Ici.mpr (le_of_lt hs), ne_of_gt hs⟩
  have hgt : ∀ᶠ s in 𝓝[Ioi t_tr] t_tr,
      treatedSol r x₀ t_tr 0 η_p zero_lt_one hp t_tr 2 <
        treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2 := by
    filter_upwards [hslope.filter_mono hsub_nhds, self_mem_nhdsWithin] with s hsl hs
    have hmul : 0 < (s - t_tr)⁻¹ * (treatedSol r x₀ t_tr 0 η_p zero_lt_one hp s 2 -
        treatedSol r x₀ t_tr 0 η_p zero_lt_one hp t_tr 2) := by
      simpa [slope_def_field, div_eq_inv_mul] using hsl
    linarith [pos_of_mul_pos_right hmul (inv_pos.mpr (sub_pos.mpr hs)).le]
  refine ⟨hd2, hd_pos, fun hmax ↦ ?_, fun hanti ↦ ?_⟩
  · obtain ⟨_, h1, h2⟩ := ((hmax.filter_mono nhdsWithin_le_nhds).and hgt).exists
    exact not_lt_of_ge h1 h2
  · obtain ⟨s, hs_gt, hs_mem⟩ := (hgt.and self_mem_nhdsWithin).exists
    exact not_lt_of_gt hs_gt (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs_mem.le) hs_mem)

/-- Universal three-state counterexample to unguarded pure-`η_p` peak stopping: along any
spreading untreated three-state trajectory starting from `mkState u₀ 0 v₀` (`0 < u₀`, `0 < v₀`),
there exist `t_tr ∈ (t_check_V, t_hat_V)` (with `0 < deriv V t_tr`) and a super-threshold
replication inhibition `η_p ∈ (η_p^c(U(t_tr)), 1)` (`0 < η_p^c(U(t_tr))`) such that `V_tr` neither
attains a local maximum at `t_tr` nor decreases strictly on `[t_tr, ∞)`. -/
theorem exists_pure_inhibitP_not_localMax_of_spreads (r : TargetCellRates)
    {u₀ v₀ : ℝ} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hsp : Spreads (untreatedSol r (mkState u₀ 0 v₀))) :
    ∃ t_check_V t_hat_V : ℝ,
      0 < t_check_V ∧ t_check_V < t_hat_V ∧
      IsLocalMin (fun t ↦ untreatedSol r (mkState u₀ 0 v₀) t 2) t_check_V ∧
      IsLocalMax (fun t ↦ untreatedSol r (mkState u₀ 0 v₀) t 2) t_hat_V ∧
      ∃ t_tr ∈ Ioo t_check_V t_hat_V, ∃ η_p : ℝ, ∃ hp : η_p < 1,
        0 < criticalInhibitP r (untreatedSol r (mkState u₀ 0 v₀) t_tr 0) ∧
        criticalInhibitP r (untreatedSol r (mkState u₀ 0 v₀) t_tr 0) < η_p ∧
        0 < deriv (fun s ↦ untreatedSol r (mkState u₀ 0 v₀) s 2) t_tr ∧
        ¬ IsLocalMax (fun s ↦ treatedSol r (mkState u₀ 0 v₀) t_tr 0 η_p zero_lt_one hp s 2)
          t_tr ∧
        ¬ StrictAntiOn (fun s ↦ treatedSol r (mkState u₀ 0 v₀) t_tr 0 η_p zero_lt_one hp s 2)
          (Ici t_tr) := by
  let x₀ := mkState u₀ 0 v₀
  have hx₀ : x₀ ∈ activeStateSetX := mem_activeStateSetX_iff.mpr ⟨hu₀, le_rfl, hv₀⟩
  have hx := (untreatedSol_spec r (activeStateSetX_subset_stateSetX hx₀)).1
  obtain ⟨_, _, _, _, t_check_V, t_hat_I, t_c, t_hat_V, h1, h2, h3, h4,
      hminV, _, huc_eq, hmaxV, _, hd2, _⟩ := virus_behavior_from_infection r hu₀ hv₀ hx hsp
  have htc_mem : t_c ∈ Ioo t_check_V t_hat_V := ⟨h2.trans h3, h4⟩
  have htc_pos : 0 < t_c := h1.trans (h2.trans h3)
  have hV_c_deriv : 0 < deriv (fun s ↦ untreatedSol r x₀ s 2) t_c := hd2 t_c htc_mem
  have hd_eq_c : deriv (fun s ↦ untreatedSol r x₀ s 2) t_c =
      r.p * untreatedSol r x₀ t_c 1 - r.c * untreatedSol r x₀ t_c 2 :=
    ((hx.hasDerivAt_coords htc_pos).2.2).deriv
  have hI_c_pos : 0 < untreatedSol r x₀ t_c 1 := hx.infectedCells_pos hx₀ htc_pos
  have hV_c_pos : 0 < untreatedSol r x₀ t_c 2 := hx.virusLoad_pos hx₀ htc_pos.le
  let hi : ℝ → ℝ := fun t ↦ 1 - (r.c * untreatedSol r x₀ t 2) / (r.p * untreatedSol r x₀ t 1)
  let g : ℝ → ℝ := fun t ↦ hi t - criticalInhibitP r (untreatedSol r x₀ t 0)
  have hcrit_c : criticalInhibitP r (untreatedSol r x₀ t_c 0) = 0 := by
    rw [huc_eq, criticalInhibitP_eq_one_sub_div, div_self (criticalTargetCells_pos r).ne', sub_self]
  have hg_c_pos : 0 < g t_c := by
    dsimp only [g]
    rw [hcrit_c, sub_zero]
    dsimp [hi]
    rw [sub_pos, div_lt_one (mul_pos r.p_pos hI_c_pos)]
    linarith
  have hg_cont : ContinuousAt g t_c := by
    have hcont0 : ContinuousAt (fun t ↦ untreatedSol r x₀ t 0) t_c :=
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).continuousAt
        (Ici_mem_nhds htc_pos)
    have hcont1 : ContinuousAt (fun t ↦ untreatedSol r x₀ t 1) t_c :=
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).continuousAt
        (Ici_mem_nhds htc_pos)
    have hcont2 : ContinuousAt (fun t ↦ untreatedSol r x₀ t 2) t_c :=
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).continuousAt
        (Ici_mem_nhds htc_pos)
    have hu_c_pos : 0 < untreatedSol r x₀ t_c 0 := by rw [huc_eq]; exact criticalTargetCells_pos r
    have hcrit_cont : ContinuousAt (fun t ↦ criticalInhibitP r (untreatedSol r x₀ t 0)) t_c := by
      simp only [criticalInhibitP_eq_one_sub_div]
      exact continuousAt_const.sub (continuousAt_const.div hcont0 hu_c_pos.ne')
    exact (continuousAt_const.sub ((continuousAt_const.mul hcont2).div
      (continuousAt_const.mul hcont1) (mul_pos r.p_pos hI_c_pos).ne')).sub hcrit_cont
  have hev_g : ∀ᶠ t in 𝓝 t_c, 0 < g t := hg_cont.eventually (Ioi_mem_nhds hg_c_pos)
  have hev_I : ∀ᶠ t in 𝓝 t_c, 0 < untreatedSol r x₀ t 1 :=
    (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).continuousAt
      (Ici_mem_nhds htc_pos)).eventually (Ioi_mem_nhds hI_c_pos)
  have hev_V : ∀ᶠ t in 𝓝 t_c, 0 < untreatedSol r x₀ t 2 :=
    (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).continuousAt
      (Ici_mem_nhds htc_pos)).eventually (Ioi_mem_nhds hV_c_pos)
  have hmem_Ioo : ∀ᶠ t in 𝓝[<] t_c, t ∈ Ioo t_check_V t_c := Ioo_mem_nhdsLT (h2.trans h3)
  obtain ⟨t_tr, ⟨ht_gt_check, ht_lt_c⟩, hg_tr, hI_tr, hV_tr⟩ :=
    (hmem_Ioo.and ((hev_g.filter_mono nhdsWithin_le_nhds).and
      ((hev_I.filter_mono nhdsWithin_le_nhds).and
        (hev_V.filter_mono nhdsWithin_le_nhds)))).exists
  have ht_tr_pos : 0 < t_tr := h1.trans ht_gt_check
  have ht_tr_mem : t_tr ∈ Ioo t_check_V t_hat_V := ⟨ht_gt_check, ht_lt_c.trans h4⟩
  have hu_tr_gt : criticalTargetCells r < untreatedSol r x₀ t_tr 0 := by
    rw [← huc_eq]
    exact hx.strictAnti_targetCells hx₀ ht_tr_pos.le htc_pos.le ht_lt_c
  have hcrit_pos : 0 < criticalInhibitP r (untreatedSol r x₀ t_tr 0) :=
    (criticalInhibitP_pos_iff r
      (hx.targetCells_pos (mem_activeStateSetX_iff.mp hx₀).1 ht_tr_pos.le)).mpr hu_tr_gt
  have hcrit_lt_hi : criticalInhibitP r (untreatedSol r x₀ t_tr 0) < hi t_tr := sub_pos.mp hg_tr
  have hi_lt_one : hi t_tr < 1 := by
    dsimp [hi]
    linarith [div_pos (mul_pos r.c_pos hV_tr) (mul_pos r.p_pos hI_tr)]
  let η_p : ℝ := (criticalInhibitP r (untreatedSol r x₀ t_tr 0) + hi t_tr) / 2
  have hcrit_lt_η : criticalInhibitP r (untreatedSol r x₀ t_tr 0) < η_p := by dsimp [η_p]; linarith
  have hη_lt_hi : η_p < hi t_tr := by dsimp [η_p]; linarith
  have hp : η_p < 1 := hη_lt_hi.trans hi_lt_one
  have hvel_pos : r.c * untreatedSol r x₀ t_tr 2 < r.p * (1 - η_p) * untreatedSol r x₀ t_tr 1 := by
    have h1_gt : (r.c * untreatedSol r x₀ t_tr 2) / (r.p * untreatedSol r x₀ t_tr 1) < 1 - η_p := by
      dsimp [hi] at hη_lt_hi
      linarith
    have hmul := (div_lt_iff₀ (mul_pos r.p_pos hI_tr)).mp h1_gt
    linarith
  obtain ⟨_, _, hnot_max, hnot_anti⟩ :=
    treatedSol_not_localMax_at_treatment_of_pure_inhibitP r hx₀ ht_tr_pos hp hvel_pos
  exact ⟨t_check_V, t_hat_V, h1, h2.trans (h3.trans h4), hminV, hmaxV, t_tr, ht_tr_mem, η_p, hp,
    hcrit_pos, hcrit_lt_η, hd2 t_tr ht_tr_mem, hnot_max, hnot_anti⟩

end Papers.arxiv_2012_15585
