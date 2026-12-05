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


public import Papers.arxiv_2012_15585.Antiviral

/-!
# Sub-Threshold Viral Peak Delay, Ordering, and Counterexamples

Formalizes Section 4.1 (`Theorem \ref{theo:mainresult}` items (iii)–(iv)) of
Abuin–Anderson–Ferramosca–Hernandez-Vargas–Gonzalez (`arXiv:2012.15585v1`) under standard Lean
axioms on `EuclideanSpace ℝ (Fin 2)`:

1. Unique post-treatment QSS viral load maximum strictly after `t_tr` for sub-threshold replication
   and infection inhibition (`qss_antiviral_subthreshold_peak_inhibitP`,
   `qss_antiviral_subthreshold_peak_inhibitBeta`).
2. Rescaling identity (`qssPeakTime_inhibitBeta_eq_inhibitP`) and joint continuity of
   `qssPeakTime` on `(U_c(r'), ∞) × (0, ∞)` (`qssPeakTime_continuousOn_prod`).
3. Repaired small-`V₀` early-treatment delay window and counter-intuitive sub-threshold peak-time
   ordering (`qss_antiviral_early_delay_inhibitP`, `qss_antiviral_early_delay_inhibitBeta`,
   `qss_antiviral_subthreshold_order_inhibitP`, `qss_antiviral_subthreshold_order_inhibitBeta`).
4. Compiling boundary (`η = 0`) and large-`V₀` reversal counterexamples
   (`qssTreatedPeakTime_eq_untreated_of_zero`, `qssTreatedPeakTime_lt_untreated_counterexample`).

## Main declarations

* `Papers.arxiv_2012_15585.qss_antiviral_subthreshold_peak_inhibitP`,
  `Papers.arxiv_2012_15585.qss_antiviral_subthreshold_peak_inhibitBeta`.
* `Papers.arxiv_2012_15585.qssPeakTime_inhibitBeta_eq_inhibitP`,
  `Papers.arxiv_2012_15585.qssPeakTime_continuousOn_prod`.
* `Papers.arxiv_2012_15585.qss_antiviral_early_delay_inhibitP`,
  `Papers.arxiv_2012_15585.qss_antiviral_early_delay_inhibitBeta`,
  `Papers.arxiv_2012_15585.qss_antiviral_subthreshold_order_inhibitP`,
  `Papers.arxiv_2012_15585.qss_antiviral_subthreshold_order_inhibitBeta`.
* `Papers.arxiv_2012_15585.qssTreatedPeakTime_eq_untreated_of_zero`,
  `Papers.arxiv_2012_15585.qssTreatedPeakTime_lt_untreated_counterexample`.

## Source correspondence

* `ms.tex` (`arXiv:2012.15585v1`, lines 581–624):
  `Theorem \ref{theo:mainresult}` (iii)–(iv) and `\eqref{eq:theo1}`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set
open scoped Interval Topology intervalIntegral

namespace Papers.arxiv_2012_15585

private theorem coord2_hasDerivAt {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hd : HasDerivAt x d t) (k : Fin n) :
    HasDerivAt (fun τ ↦ x τ k) (d k) t := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
  convert h using 1 <;> rfl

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
/-! ### Sub-Threshold Peak Characterization and Repaired Early-Treatment Delay
(`Theorem \ref{theo:mainresult}` Items (iii)–(iv)) -/

private theorem qss_antiviral_subthreshold_peak_aux (r : TargetCellRates)
    {u₀ v₀ t_tr η_β η_p : ℝ} (hu : criticalTargetCells r < u₀) (hv : 0 < v₀)
    (ht_pos : 0 < t_tr) (ht_lt : t_tr < qssPeakTime r u₀ v₀) (hβ : η_β < 1) (hp : η_p < 1)
    (hR : 1 < treatedReprodNumber r (qssSol r (qssMkState u₀ v₀) t_tr 0) η_β η_p) :
    let t_p := qssTreatedPeakTime r u₀ v₀ t_tr η_β η_p hβ hp
    let U_tr := fun s ↦ qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β η_p hβ hp s 0
    let V_tr := fun s ↦ qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β η_p hβ hp s 1
    let r' := r.inhibit η_β η_p hβ hp
    t_tr < t_p ∧ deriv V_tr t_p = 0 ∧
      HasDerivAt (fun s ↦ (r'.p * r'.beta / r'.c * U_tr s - r'.delta) * V_tr s)
        (-(r'.p * r'.beta ^ 2 / r'.c) * U_tr t_p * (V_tr t_p) ^ 2) t_p ∧
      -(r'.p * r'.beta ^ 2 / r'.c) * U_tr t_p * (V_tr t_p) ^ 2 < 0 ∧
      ∀ t ≥ 0, t ≠ t_p → V_tr t < V_tr t_p := by
  dsimp only
  obtain ⟨hy₀_act, hy1⟩ := qss_active_of_gt_critical r hu hv
  let y₀ := qssMkState u₀ v₀; let r' := r.inhibit η_β η_p hβ hp
  have hytr_act := hy1.mem_qssActiveSet hy₀_act ht_pos.le
  set u_tr := qssSol r y₀ t_tr 0; set v_tr := qssSol r y₀ t_tr 1
  have hmk : qssSol r y₀ t_tr = qssMkState u_tr v_tr := (qssMkState_coords _).symm
  have hu_tr : criticalTargetCells r' < u_tr := by
    rw [one_lt_reprodNumber_iff, reprodNumber_inhibit]; exact hR
  have hv_tr : 0 < v_tr := (mem_qssActiveSet_iff.mp hytr_act).2
  set Δ := qssPeakTime r' u_tr v_tr
  have hΔ_pos : 0 < Δ := qssPeakTime_pos r' hu_tr hv_tr
  set t_p := qssTreatedPeakTime r u₀ v₀ t_tr η_β η_p hβ hp
  have ht_p_eq : t_p = t_tr + Δ := qssTreatedPeakTime_def r u₀ v₀ t_tr η_β η_p hβ hp
  have hsub : t_p - t_tr = Δ := by linarith [ht_p_eq]
  have htp_gt : t_tr < t_p := by linarith
  have hev_sol : qssTreatedSol r y₀ t_tr η_β η_p hβ hp =ᶠ[𝓝 t_p]
      fun s ↦ qssSol r' (qssMkState u_tr v_tr) (s - t_tr) :=
    Filter.mem_of_superset (Ioi_mem_nhds htp_gt) fun s (hs : t_tr < s) ↦
      (qssTreatedSol_of_ge hs.le).trans (by rw [hmk])
  have hin : HasDerivAt (fun s : ℝ ↦ s - t_tr) 1 t_p := (hasDerivAt_id' t_p).sub_const t_tr
  have hderiv0 : deriv (fun s ↦ qssTreatedSol r y₀ t_tr η_β η_p hβ hp s 1) t_p = 0 := by
    have hev1 : (fun s ↦ qssTreatedSol r y₀ t_tr η_β η_p hβ hp s 1) =ᶠ[𝓝 t_p]
        fun s ↦ qssSol r' (qssMkState u_tr v_tr) (s - t_tr) 1 :=
      hev_sol.mono fun _ hs ↦ congrArg (· 1) hs
    rw [hev1.deriv_eq]
    have hytr_mk : qssMkState u_tr v_tr ∈ qssStateSet :=
      hmk ▸ qssActiveSet_subset_qssStateSet hytr_act
    have hd_peak : HasDerivAt (fun τ ↦ qssSol r' (qssMkState u_tr v_tr) τ 1) 0 Δ := by
      have h := ((qssSol_spec r' hytr_mk).1.hasDerivAt_coords hΔ_pos).2
      rwa [← h.deriv, qss_deriv_virusLoad_at_peak r' hu_tr hv_tr] at h
    have hd_peak' : HasDerivAt (fun τ ↦ qssSol r' (qssMkState u_tr v_tr) τ 1) 0 (t_p - t_tr) :=
      hsub.symm ▸ hd_peak
    have hcomp : HasDerivAt (fun s ↦ qssSol r' (qssMkState u_tr v_tr) (s - t_tr) 1) 0 t_p := by
      simpa [Function.comp_def, mul_one] using hd_peak'.comp t_p hin
    exact hcomp.deriv
  have hsecond : HasDerivAt
      (fun s ↦ (r'.p * r'.beta / r'.c * qssTreatedSol r y₀ t_tr η_β η_p hβ hp s 0 - r'.delta) *
        qssTreatedSol r y₀ t_tr η_β η_p hβ hp s 1)
      (-(r'.p * r'.beta ^ 2 / r'.c) * qssTreatedSol r y₀ t_tr η_β η_p hβ hp t_p 0 *
        (qssTreatedSol r y₀ t_tr η_β η_p hβ hp t_p 1) ^ 2) t_p := by
    let d2 := -(r'.p * r'.beta ^ 2 / r'.c) * qssSol r' (qssMkState u_tr v_tr) Δ 0 *
      (qssSol r' (qssMkState u_tr v_tr) Δ 1) ^ 2
    have hs2 : HasDerivAt
        (fun t ↦ (r'.p * r'.beta / r'.c * qssSol r' (qssMkState u_tr v_tr) t 0 - r'.delta) *
          qssSol r' (qssMkState u_tr v_tr) t 1) d2 (t_p - t_tr) :=
      hsub.symm ▸ qss_secondDeriv_virusLoad_at_peak r' hu_tr hv_tr
    have hcomp' : HasDerivAt (fun s ↦ (r'.p * r'.beta / r'.c *
        qssSol r' (qssMkState u_tr v_tr) (s - t_tr) 0 - r'.delta) *
        qssSol r' (qssMkState u_tr v_tr) (s - t_tr) 1) d2 t_p := by
      simpa [Function.comp_def] using (hs2.comp t_p hin).congr_deriv (mul_one _)
    have hev2 : (fun s ↦ (r'.p * r'.beta / r'.c *
          qssSol r' (qssMkState u_tr v_tr) (s - t_tr) 0 - r'.delta) *
          qssSol r' (qssMkState u_tr v_tr) (s - t_tr) 1) =ᶠ[𝓝 t_p]
        fun s ↦ (r'.p * r'.beta / r'.c *
          qssTreatedSol r y₀ t_tr η_β η_p hβ hp s 0 - r'.delta) *
          qssTreatedSol r y₀ t_tr η_β η_p hβ hp s 1 :=
      hev_sol.mono fun _ hs ↦ by dsimp only at hs ⊢; rw [hs]
    have hat : qssTreatedSol r y₀ t_tr η_β η_p hβ hp t_p = qssSol r' (qssMkState u_tr v_tr) Δ := by
      rw [qssTreatedSol_of_ge htp_gt.le, hmk, hsub]
    rw [hat]; exact hcomp'.congr_of_eventuallyEq hev2.symm
  have htp_act := mem_qssActiveSet_iff.mp
    (qssTreatedSol_mem_qssActiveSet r hy₀_act ht_pos.le hβ hp (ht_pos.le.trans htp_gt.le))
  have hsecond_neg : -(r'.p * r'.beta ^ 2 / r'.c) *
      qssTreatedSol r y₀ t_tr η_β η_p hβ hp t_p 0 *
      (qssTreatedSol r y₀ t_tr η_β η_p hβ hp t_p 1) ^ 2 < 0 := by
    have hpos := mul_pos (mul_pos (div_pos (mul_pos r'.p_pos (sq_pos_of_pos r'.beta_pos)) r'.c_pos)
      htp_act.1) (sq_pos_of_pos htp_act.2)
    linarith
  refine ⟨htp_gt, hderiv0, hsecond, hsecond_neg, fun t ht0 hne ↦ ?_⟩
  rcases le_or_gt t_tr t with hge | hlt
  · rw [qssTreatedSol_of_ge hge, qssTreatedSol_of_ge htp_gt.le, hmk, hsub]
    exact qss_virusLoad_strictMax_at_peak r' hu_tr hv_tr (sub_nonneg.mpr hge)
      fun heq ↦ hne (by linarith)
  · have hmono : StrictMonoOn (fun s ↦ qssSol r y₀ s 1) (Icc 0 t_tr) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t_tr)
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn
          (hy1.continuousOn.mono Icc_subset_Ici_self)) fun s hs ↦ by
        rw [interior_Icc] at hs
        exact qss_deriv_virusLoad_pos_of_lt r hu hv hs.1 (hs.2.trans ht_lt)
    have hlt_tr : qssTreatedSol r y₀ t_tr η_β η_p hβ hp t 1 <
        qssTreatedSol r y₀ t_tr η_β η_p hβ hp t_tr 1 := by
      rw [qssTreatedSol_of_lt hlt, qssTreatedSol_at_treatment]
      exact hmono ⟨ht0, hlt.le⟩ ⟨ht_pos.le, le_rfl⟩ hlt
    have htr_lt_tp : qssTreatedSol r y₀ t_tr η_β η_p hβ hp t_tr 1 <
        qssTreatedSol r y₀ t_tr η_β η_p hβ hp t_p 1 := by
      rw [qssTreatedSol_at_treatment, qssTreatedSol_of_ge htp_gt.le, hsub]
      have h0 := qss_virusLoad_strictMax_at_peak r' hu_tr hv_tr le_rfl hΔ_pos.ne
      rwa [qssSol_zero, ← hmk] at h0
    exact hlt_tr.trans htr_lt_tp

/-- Under the two-state QSS model, sub-threshold replication inhibition (`η_p < η_p^c(t_tr)`)
produces a strict global viral load maximum strictly after `t_tr` at `qssTreatedPeakTime`, with
zero first derivative and strictly negative second derivative. -/
theorem qss_antiviral_subthreshold_peak_inhibitP (r : TargetCellRates)
    {u₀ v₀ t_tr η_p : ℝ} (hu : criticalTargetCells r < u₀) (hv : 0 < v₀)
    (ht_pos : 0 < t_tr) (ht_lt : t_tr < qssPeakTime r u₀ v₀) (hp : η_p < 1)
    (hη : η_p < criticalInhibitP r (qssSol r (qssMkState u₀ v₀) t_tr 0)) :
    let t_p := qssTreatedPeakTime r u₀ v₀ t_tr 0 η_p zero_lt_one hp
    let U_tr := fun s ↦ qssTreatedSol r (qssMkState u₀ v₀) t_tr 0 η_p zero_lt_one hp s 0
    let V_tr := fun s ↦ qssTreatedSol r (qssMkState u₀ v₀) t_tr 0 η_p zero_lt_one hp s 1
    let r' := r.inhibit 0 η_p zero_lt_one hp
    t_tr < t_p ∧ deriv V_tr t_p = 0 ∧
      HasDerivAt (fun s ↦ (r'.p * r'.beta / r'.c * U_tr s - r'.delta) * V_tr s)
        (-(r'.p * r'.beta ^ 2 / r'.c) * U_tr t_p * (V_tr t_p) ^ 2) t_p ∧
      -(r'.p * r'.beta ^ 2 / r'.c) * U_tr t_p * (V_tr t_p) ^ 2 < 0 ∧
      ∀ t ≥ 0, t ≠ t_p → V_tr t < V_tr t_p :=
  qss_antiviral_subthreshold_peak_aux r hu hv ht_pos ht_lt zero_lt_one hp
    (one_lt_treatedReprodNumber_of_lt_criticalInhibitP r
      (qssSol_targetCells_pos_of_gt_critical r hu hv ht_pos.le) hη)

/-- Under the two-state QSS model, sub-threshold infection inhibition (`η_β < η_β^c(t_tr)`)
produces a strict global viral load maximum strictly after `t_tr` at `qssTreatedPeakTime`, with
zero first derivative and strictly negative second derivative. -/
theorem qss_antiviral_subthreshold_peak_inhibitBeta (r : TargetCellRates)
    {u₀ v₀ t_tr η_β : ℝ} (hu : criticalTargetCells r < u₀) (hv : 0 < v₀)
    (ht_pos : 0 < t_tr) (ht_lt : t_tr < qssPeakTime r u₀ v₀) (hβ : η_β < 1)
    (hη : η_β < criticalInhibitBeta r (qssSol r (qssMkState u₀ v₀) t_tr 0)) :
    let t_p := qssTreatedPeakTime r u₀ v₀ t_tr η_β 0 hβ zero_lt_one
    let U_tr := fun s ↦ qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β 0 hβ zero_lt_one s 0
    let V_tr := fun s ↦ qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β 0 hβ zero_lt_one s 1
    let r' := r.inhibit η_β 0 hβ zero_lt_one
    t_tr < t_p ∧ deriv V_tr t_p = 0 ∧
      HasDerivAt (fun s ↦ (r'.p * r'.beta / r'.c * U_tr s - r'.delta) * V_tr s)
        (-(r'.p * r'.beta ^ 2 / r'.c) * U_tr t_p * (V_tr t_p) ^ 2) t_p ∧
      -(r'.p * r'.beta ^ 2 / r'.c) * U_tr t_p * (V_tr t_p) ^ 2 < 0 ∧
      ∀ t ≥ 0, t ≠ t_p → V_tr t < V_tr t_p :=
  qss_antiviral_subthreshold_peak_aux r hu hv ht_pos ht_lt hβ zero_lt_one
    (one_lt_treatedReprodNumber_of_lt_criticalInhibitBeta r
      (qssSol_targetCells_pos_of_gt_critical r hu hv ht_pos.le) hη)

/-- Exact scaling identity connecting QSS peak times under pure infection inhibition `η_β` and pure
replication inhibition `η_p = η_β`: inhibiting `β` rescales `v` to `(1 - η_β) * v`. -/
theorem qssPeakTime_inhibitBeta_eq_inhibitP (r : TargetCellRates) {u v η_β : ℝ}
    (hβ : η_β < 1) (hu : criticalTargetCells (r.inhibit η_β 0 hβ zero_lt_one) < u) (hv : 0 < v) :
    qssPeakTime (r.inhibit η_β 0 hβ zero_lt_one) u v =
      qssPeakTime (r.inhibit 0 η_β zero_lt_one hβ) u ((1 - η_β) * v) := by
  have hR_eq : reprodNumber (r.inhibit η_β 0 hβ zero_lt_one) u =
      reprodNumber (r.inhibit 0 η_β zero_lt_one hβ) u := by
    rw [reprodNumber_inhibit, reprodNumber_inhibit, treatedReprodNumber_eq_mul_reprodNumber,
      treatedReprodNumber_eq_mul_reprodNumber]; ring
  have hu_p : criticalTargetCells (r.inhibit 0 η_β zero_lt_one hβ) < u := by
    rw [one_lt_reprodNumber_iff, ← hR_eq, ← one_lt_reprodNumber_iff]; exact hu
  rw [qssPeakTime_eq_integral _ hu hv, qssPeakTime_eq_integral _ hu_p (mul_pos (sub_pos.mpr hβ) hv),
    qssPeakTimeIntegral_def, qssPeakTimeIntegral_def, hR_eq]
  simp only [TargetCellRates.inhibit_delta, TargetCellRates.inhibit_beta, sub_zero, mul_one]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring_nf

private theorem qss_phi_nonneg_of_mem_Icc {R s : ℝ} (hR : 1 < R) (hs : s ∈ Icc R⁻¹ 1) :
    0 ≤ R * (1 - s) + Real.log s := by
  have hR_pos := zero_lt_one.trans hR
  have hanti : StrictAntiOn (fun u ↦ R * (1 - u) + Real.log u) (Icc R⁻¹ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc R⁻¹ 1)
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add
        (Real.continuousOn_log.mono fun _ hx ↦ ((inv_pos.mpr hR_pos).trans_le hx.1).ne'))
      fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu_pos := (inv_pos.mpr hR_pos).trans hu.1
    have hd : HasDerivAt (fun x ↦ R * (1 - x) + Real.log x) (-R + u⁻¹) u := by
      convert (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).const_mul R).add
        (Real.hasDerivAt_log hu_pos.ne') using 1; ring
    rw [hd.deriv]; linarith [(inv_lt_comm₀ hu_pos hR_pos).mpr hu.1]
  simpa using hanti.antitoneOn hs (right_mem_Icc.mpr (inv_le_one_of_one_le₀ hR.le)) hs.2

private theorem qss_integrand_pos_of_mem {k R s : ℝ} (hk : 0 < k) (hR : 1 < R)
    (hs : s ∈ Icc R⁻¹ 1) :
    k ≤ k + R * (1 - s) + Real.log s ∧ 0 < s * (k + R * (1 - s) + Real.log s) :=
  ⟨by linarith [qss_phi_nonneg_of_mem_Icc hR hs],
    mul_pos ((inv_pos.mpr (zero_lt_one.trans hR)).trans_le hs.1)
      (by linarith [qss_phi_nonneg_of_mem_Icc hR hs])⟩

private theorem qss_integrand_continuousOn {k R : ℝ} (hk : 0 < k) (hR : 1 < R) :
    ContinuousOn (fun s ↦ 1 / (s * (k + R * (1 - s) + Real.log s))) (Icc R⁻¹ 1) :=
  continuousOn_const.div (continuousOn_id.mul ((continuousOn_const.add
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).add
    (Real.continuousOn_log.mono fun _ hs ↦
      ((inv_pos.mpr (zero_lt_one.trans hR)).trans_le hs.1).ne')))
    fun _ hs ↦ (qss_integrand_pos_of_mem hk hR hs).2.ne'

private theorem continuousOn_qssIntegral_prod_aux :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ u in p.2⁻¹..1, 1 / (u * (p.1 + p.2 * (1 - u) + Real.log u)))
      (Ioi 0 ×ˢ Ioi 1) := by
  intro ⟨k₀, R₀⟩ hkR₀
  have hk₀ : 0 < k₀ := hkR₀.1; have hR₀ : 1 < R₀ := hkR₀.2
  rw [ContinuousWithinAt, (isOpen_Ioi.prod isOpen_Ioi).nhdsWithin_eq hkR₀]
  set k_lo := k₀ / 2; set R_lo := (1 + R₀) / 2; set R_hi := R₀ + 1
  have hk_lo_pos : 0 < k_lo := half_pos hk₀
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
    have hk_p := hk_lo_pos.trans_le hp.1.1; have hR_p := hR_lo_gt.trans_le hp.2.1
    have hc := sub_pos.mpr (inv_lt_one_of_one_lt₀ hR_p)
    have hu_mem : MapsTo (fun s ↦ (1 - p.2⁻¹) * s + p.2⁻¹) (Icc 0 1) (Icc p.2⁻¹ 1) := fun _ hs ↦
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hu_c : ContinuousOn (fun s ↦ (1 - p.2⁻¹) * s + p.2⁻¹) (Icc 0 1) :=
      (continuousOn_const.mul continuousOn_id).add continuousOn_const
    have hcont : ContinuousOn (F p) (Icc 0 1) :=
      ((continuousOn_const (c := 1 - p.2⁻¹)).mul
        ((qss_integrand_continuousOn hk_p hR_p).comp hu_c hu_mem)).congr
        fun _ _ ↦ by simp only [F, Pi.mul_apply, Function.comp_apply, mul_one_div]
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl)
  have hF_bound : ∀ᶠ p in 𝓝 (k₀, R₀),
      ∀ᵐ s ∂volume, s ∈ Ι 0 1 → ‖F p s‖ ≤ (R_hi⁻¹ * k_lo)⁻¹ := by
    refine Filter.mem_of_superset hN_nhds fun p hp ↦ ae_of_all volume fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hk_p := hk_lo_pos.trans_le hp.1.1; have hR_p := hR_lo_gt.trans_le hp.2.1
    set u := (1 - p.2⁻¹) * s + p.2⁻¹
    have hc_pos := sub_pos.mpr (inv_lt_one_of_one_lt₀ hR_p)
    have hu_mem : u ∈ Icc p.2⁻¹ 1 := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hden_ge : R_hi⁻¹ * k_lo ≤ u * (p.1 + p.2 * (1 - u) + Real.log u) :=
      mul_le_mul ((inv_anti₀ (zero_lt_one.trans hR_p) hp.2.2).trans hu_mem.1)
        (hp.1.1.trans (qss_integrand_pos_of_mem hk_p hR_p hu_mem).1) hk_lo_pos.le
        ((inv_nonneg.mpr hR_hi_pos.le).trans ((inv_anti₀ (zero_lt_one.trans hR_p)
          hp.2.2).trans hu_mem.1))
    have hden_pos := (mul_pos (inv_pos.mpr hR_hi_pos) hk_lo_pos).trans_le hden_ge
    rw [Real.norm_of_nonneg (div_nonneg hc_pos.le hden_pos.le)]
    calc (1 - p.2⁻¹) / (u * (p.1 + p.2 * (1 - u) + Real.log u))
        ≤ 1 / (u * (p.1 + p.2 * (1 - u) + Real.log u)) :=
          div_le_div_of_nonneg_right (by linarith [inv_pos.mpr (zero_lt_one.trans hR_p)])
            hden_pos.le
      _ ≤ (R_hi⁻¹ * k_lo)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (mul_pos (inv_pos.mpr hR_hi_pos) hk_lo_pos) hden_ge
  have hF_cont : ∀ᵐ s ∂volume, s ∈ Ι 0 1 → ContinuousAt (fun p ↦ F p s) (k₀, R₀) :=
    ae_of_all volume fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      set u₀ := (1 - R₀⁻¹) * s + R₀⁻¹
      have hc := sub_pos.mpr (inv_lt_one_of_one_lt₀ hR₀)
      have hu₀_mem : u₀ ∈ Icc R₀⁻¹ 1 := ⟨by nlinarith [hs.1, hc], by nlinarith [hs.2, hc]⟩
      have hu₀_pos := (inv_pos.mpr (zero_lt_one.trans hR₀)).trans_le hu₀_mem.1
      have hinv : ContinuousAt (fun p : ℝ × ℝ ↦ p.2⁻¹) (k₀, R₀) :=
        continuousAt_snd.inv₀ (zero_lt_one.trans hR₀).ne'
      have hc_cont : ContinuousAt (fun p : ℝ × ℝ ↦ 1 - p.2⁻¹) (k₀, R₀) :=
        continuousAt_const.sub hinv
      have hu_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (1 - p.2⁻¹) * s + p.2⁻¹) (k₀, R₀) :=
        (hc_cont.mul continuousAt_const).add hinv
      have hlog_cont : ContinuousAt
          (fun p : ℝ × ℝ ↦ Real.log ((1 - p.2⁻¹) * s + p.2⁻¹)) (k₀, R₀) :=
        (Real.continuousAt_log hu₀_pos.ne').comp_of_eq hu_cont rfl
      exact hc_cont.div (hu_cont.mul ((continuousAt_fst.add
          (continuousAt_snd.mul (continuousAt_const.sub hu_cont))).add hlog_cont))
        (qss_integrand_pos_of_mem hk₀ hR₀ hu₀_mem).2.ne'
  have hlim_F := intervalIntegral.continuousAt_of_dominated_interval hF_meas hF_bound
    intervalIntegrable_const hF_cont
  have hev_eq : (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, F p s) =ᶠ[𝓝 (k₀, R₀)]
      (fun p : ℝ × ℝ ↦ ∫ u in p.2⁻¹..1, 1 / (u * (p.1 + p.2 * (1 - u) + Real.log u))) := by
    refine Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hkR₀) fun p _ ↦ ?_
    rw [Set.mem_ofPred_eq]; dsimp only
    have hsm : (fun s ↦ F p s) = fun s ↦ (1 - p.2⁻¹) •
        (1 / (((1 - p.2⁻¹) * s + p.2⁻¹) * (p.1 + p.2 * (1 - ((1 - p.2⁻¹) * s + p.2⁻¹)) +
          Real.log ((1 - p.2⁻¹) * s + p.2⁻¹)))) := funext fun _ ↦ by
      dsimp only [F]; rw [smul_eq_mul, mul_one_div]
    rw [hsm, intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_mul_add
        (fun u ↦ 1 / (u * (p.1 + p.2 * (1 - u) + Real.log u))) (1 - p.2⁻¹) p.2⁻¹]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
  exact hlim_F.congr_of_eventuallyEq hev_eq.symm

/-- Joint continuity of `(u, v) ↦ qssPeakTime r' u v` on `(U_c(r'), ∞) × (0, ∞)`. -/
theorem qssPeakTime_continuousOn_prod (r' : TargetCellRates) :
    ContinuousOn (fun q : ℝ × ℝ ↦ qssPeakTime r' q.1 q.2)
      (Ioi (criticalTargetCells r') ×ˢ Ioi 0) := by
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ ((r'.beta / r'.delta) * q.2, reprodNumber r' q.1))
      (Ioi (criticalTargetCells r') ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 1) := fun q hq ↦
    ⟨mul_pos (div_pos r'.beta_pos r'.delta_pos) hq.2, (one_lt_reprodNumber_iff r' q.1).mp hq.1⟩
  have hmap_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ((r'.beta / r'.delta) * q.2, reprodNumber r' q.1))
      (Ioi (criticalTargetCells r') ×ˢ Ioi 0) :=
    (continuousOn_const.mul continuousOn_snd).prodMk
      (by simp only [reprodNumber_def]; exact continuousOn_fst.mul continuousOn_const)
  exact (continuousOn_const.mul (continuousOn_qssIntegral_prod_aux.comp hmap_cont hmaps)).congr
    fun _ hq ↦ qssPeakTime_eq_integral r' hq.1 hq.2

private theorem qssTreatedPeakTime_continuousWithinAt_zero (r : TargetCellRates)
    {u₀ v₀ η_β η_p : ℝ} (hu : criticalTargetCells r < u₀) (hv : 0 < v₀)
    (hβ : η_β < 1) (hp : η_p < 1) (hR : 1 < treatedReprodNumber r u₀ η_β η_p) :
    ContinuousWithinAt (fun t_tr ↦ qssTreatedPeakTime r u₀ v₀ t_tr η_β η_p hβ hp) (Ici 0) 0 := by
  obtain ⟨_, hy⟩ := qss_active_of_gt_critical r hu hv
  let y₀ := qssMkState u₀ v₀; let r' := r.inhibit η_β η_p hβ hp
  let pair : ℝ → ℝ × ℝ := fun t ↦ (qssSol r y₀ t 0, qssSol r y₀ t 1)
  have hu' : criticalTargetCells r' < u₀ := by
    rw [one_lt_reprodNumber_iff, reprodNumber_inhibit]; exact hR
  have hpair_cont : ContinuousWithinAt pair (Ici 0) 0 :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hy.continuousOn 0 le_rfl).prodMk
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hy.continuousOn 0 le_rfl)
  have hmem0 : pair 0 ∈ Ioi (criticalTargetCells r') ×ˢ Ioi (0 : ℝ) := by
    simpa [pair, y₀] using ⟨hu', hv⟩
  exact continuousWithinAt_id.add (((qssPeakTime_continuousOn_prod r').continuousAt
    ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem0)).comp_continuousWithinAt hpair_cont)

private theorem exists_early_window_of_lt_at_zero {f g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousWithinAt f (Ici 0) 0) (hg : ContinuousWithinAt g (Ici 0) 0) (h0 : f 0 < g 0) :
    ∃ t_e ∈ Ioo 0 T, ∀ t_tr ∈ Ioc 0 t_e, f t_tr < g t_tr := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hg.sub hf).eventually (Ioi_mem_nhds (sub_pos.mpr h0)) |>.mono fun _ h ↦ sub_pos.mp h)
  refine ⟨min (δ / 2) (T / 2), ⟨lt_min (half_pos hδ) (half_pos hT),
    (min_le_right _ _).trans_lt (half_lt_self hT)⟩, fun t_tr ht ↦ hball ⟨?_, ht.1.le⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))

private theorem exists_early_window_of_lt2_at_zero {f g h : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousWithinAt f (Ici 0) 0) (hg : ContinuousWithinAt g (Ici 0) 0)
    (hh : ContinuousWithinAt h (Ici 0) 0) (hfg : f 0 < g 0) (hgh : g 0 < h 0) :
    ∃ t_e ∈ Ioo 0 T, ∀ t_tr ∈ Ioc 0 t_e, f t_tr < g t_tr ∧ g t_tr < h t_tr := by
  obtain ⟨t₁, ht₁_m, ht₁⟩ := exists_early_window_of_lt_at_zero hT hf hg hfg
  obtain ⟨t₂, ht₂_m, ht₂⟩ := exists_early_window_of_lt_at_zero hT hg hh hgh
  exact ⟨min t₁ t₂, ⟨lt_min ht₁_m.1 ht₂_m.1, (min_le_left _ _).trans_lt ht₁_m.2⟩,
    fun t ht ↦ ⟨ht₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
      ht₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩⟩⟩

private theorem qssTreatedPeakTime_zero_inhibitBeta (r : TargetCellRates) {u₀ v₀ η_β : ℝ}
    (hu₀_pos : 0 < u₀) (hv₀ : 0 < v₀) (hβ : η_β < 1) (hη_lt : η_β < criticalInhibitBeta r u₀) :
    qssTreatedPeakTime r u₀ v₀ 0 η_β 0 hβ zero_lt_one =
      qssPeakTime (r.inhibit 0 η_β zero_lt_one hβ) u₀ ((1 - η_β) * v₀) := by
  have hR := one_lt_treatedReprodNumber_of_lt_criticalInhibitBeta r hu₀_pos hη_lt
  rw [qssTreatedPeakTime_def, zero_add, qssSol_zero, qssMkState_apply_zero, qssMkState_apply_one,
    qssPeakTime_inhibitBeta_eq_inhibitP r hβ
      ((one_lt_reprodNumber_iff _ u₀).mpr (by rwa [reprodNumber_inhibit])) hv₀]

/-- Repaired early-treatment peak delay for sub-threshold replication inhibition
(`0 < η_p < η_p^c`): for sufficiently small `v₀ ∈ (0, v_star)`, there exists an early-treatment
window `t_e ∈ (0, qssPeakTime r u₀ v₀)` such that every treatment initiated at `t_tr ∈ (0, t_e]`
delays the QSS viral peak strictly beyond the untreated peak time (and is ineffective). -/
theorem qss_antiviral_early_delay_inhibitP (r : TargetCellRates) {u₀ η_p : ℝ}
    (hu : criticalTargetCells r < u₀) (hη_pos : 0 < η_p) (hη_lt : η_p < criticalInhibitP r u₀) :
    let hp : η_p < 1 :=
      hη_lt.trans (criticalInhibitP_lt_one r ((criticalTargetCells_pos r).trans hu))
    ∃ v_star > (0 : ℝ), ∀ v₀ ∈ Ioo 0 v_star,
      ∃ t_e ∈ Ioo 0 (qssPeakTime r u₀ v₀), ∀ t_tr ∈ Ioc 0 t_e,
        TreatmentIneffective (qssPeakTime r u₀ v₀)
          (qssTreatedPeakTime r u₀ v₀ t_tr 0 η_p zero_lt_one hp) ∧
        qssPeakTime r u₀ v₀ < qssTreatedPeakTime r u₀ v₀ t_tr 0 η_p zero_lt_one hp := by
  dsimp only; have hu₀_pos := (criticalTargetCells_pos r).trans hu
  have hp := hη_lt.trans (criticalInhibitP_lt_one r hu₀_pos)
  have hR_tr := one_lt_treatedReprodNumber_of_lt_criticalInhibitP r hu₀_pos hη_lt
  obtain ⟨v_star, hv_pos, hv_lt⟩ := qssPeakTime_lt_of_reprodNumber_lt_of_small_virusLoad r hu₀_pos
    hη_pos hp (by rwa [reprodNumber_inhibit])
  refine ⟨v_star, hv_pos, fun v₀ hv₀ ↦ ?_⟩
  have h0 : qssPeakTime r u₀ v₀ < qssTreatedPeakTime r u₀ v₀ 0 0 η_p zero_lt_one hp := by
    simpa [qssTreatedPeakTime_def, qssSol_zero] using hv_lt v₀ hv₀
  obtain ⟨t_e, hte_mem, hte⟩ := exists_early_window_of_lt_at_zero (qssPeakTime_pos r hu hv₀.1)
    continuousWithinAt_const
    (qssTreatedPeakTime_continuousWithinAt_zero r hu hv₀.1 zero_lt_one hp hR_tr) h0
  exact ⟨t_e, hte_mem, fun t_tr ht ↦ ⟨(hte t_tr ht).le, hte t_tr ht⟩⟩

/-- Repaired early-treatment peak delay for sub-threshold infection inhibition
(`0 < η_β < η_β^c`): for sufficiently small `v₀ ∈ (0, v_star)`, there exists an early-treatment
window `t_e ∈ (0, qssPeakTime r u₀ v₀)` such that every treatment initiated at `t_tr ∈ (0, t_e]`
delays the QSS viral peak strictly beyond the untreated peak time (and is ineffective). -/
theorem qss_antiviral_early_delay_inhibitBeta (r : TargetCellRates) {u₀ η_β : ℝ}
    (hu : criticalTargetCells r < u₀) (hη_pos : 0 < η_β)
    (hη_lt : η_β < criticalInhibitBeta r u₀) :
    let hβ : η_β < 1 :=
      hη_lt.trans (criticalInhibitP_lt_one r ((criticalTargetCells_pos r).trans hu))
    ∃ v_star > (0 : ℝ), ∀ v₀ ∈ Ioo 0 v_star,
      ∃ t_e ∈ Ioo 0 (qssPeakTime r u₀ v₀), ∀ t_tr ∈ Ioc 0 t_e,
        TreatmentIneffective (qssPeakTime r u₀ v₀)
          (qssTreatedPeakTime r u₀ v₀ t_tr η_β 0 hβ zero_lt_one) ∧
        qssPeakTime r u₀ v₀ < qssTreatedPeakTime r u₀ v₀ t_tr η_β 0 hβ zero_lt_one := by
  dsimp only; have hu₀_pos := (criticalTargetCells_pos r).trans hu
  have hβ := hη_lt.trans (criticalInhibitP_lt_one r hu₀_pos)
  have hR_tr := one_lt_treatedReprodNumber_of_lt_criticalInhibitBeta r hu₀_pos hη_lt
  have hR_p : 1 < reprodNumber (r.inhibit 0 η_β zero_lt_one hβ) u₀ := by
    rw [reprodNumber_inhibit]
    exact one_lt_treatedReprodNumber_of_lt_criticalInhibitP r hu₀_pos hη_lt
  obtain ⟨v_star, hv_pos, hv_lt⟩ := qssPeakTime_lt_of_reprodNumber_lt_of_small_virusLoad r hu₀_pos
    hη_pos hβ hR_p
  refine ⟨v_star, hv_pos, fun v₀ hv₀ ↦ ?_⟩
  have h0_p : qssPeakTime r u₀ v₀ < qssPeakTime (r.inhibit 0 η_β zero_lt_one hβ) u₀ v₀ := by
    simpa using hv_lt v₀ hv₀
  have h0 : qssPeakTime r u₀ v₀ < qssTreatedPeakTime r u₀ v₀ 0 η_β 0 hβ zero_lt_one := by
    rw [qssTreatedPeakTime_zero_inhibitBeta r hu₀_pos hv₀.1 hβ hη_lt]
    exact h0_p.trans (qssPeakTime_strictAnti_virusLoad _ ((one_lt_reprodNumber_iff _ u₀).mpr hR_p)
      (mul_pos (sub_pos.mpr hβ) hv₀.1) (by nlinarith [hv₀.1]))
  obtain ⟨t_e, hte_mem, hte⟩ := exists_early_window_of_lt_at_zero (qssPeakTime_pos r hu hv₀.1)
    continuousWithinAt_const
    (qssTreatedPeakTime_continuousWithinAt_zero r hu hv₀.1 hβ zero_lt_one hR_tr) h0
  exact ⟨t_e, hte_mem, fun t_tr ht ↦ ⟨(hte t_tr ht).le, hte t_tr ht⟩⟩

/-- Repaired counter-intuitive peak-time ordering for two sub-threshold replication inhibitions
`0 < η₁ < η₂ < η_p^c(u₀)`: for sufficiently small `v₀ ∈ (0, v_star)`, there exists an
early-treatment window `t_e ∈ (0, qssPeakTime r u₀ v₀)` on which
`qssPeakTime < qssTreatedPeakTime(η₁) < qssTreatedPeakTime(η₂)`. -/
theorem qss_antiviral_subthreshold_order_inhibitP (r : TargetCellRates) {u₀ η₁ η₂ : ℝ}
    (hu : criticalTargetCells r < u₀) (hη₁_pos : 0 < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂_lt : η₂ < criticalInhibitP r u₀) :
    let hp₂ : η₂ < 1 :=
      hη₂_lt.trans (criticalInhibitP_lt_one r ((criticalTargetCells_pos r).trans hu))
    let hp₁ : η₁ < 1 := hη₁₂.trans hp₂
    ∃ v_star > (0 : ℝ), ∀ v₀ ∈ Ioo 0 v_star,
      ∃ t_e ∈ Ioo 0 (qssPeakTime r u₀ v₀), ∀ t_tr ∈ Ioc 0 t_e,
        qssPeakTime r u₀ v₀ < qssTreatedPeakTime r u₀ v₀ t_tr 0 η₁ zero_lt_one hp₁ ∧
        qssTreatedPeakTime r u₀ v₀ t_tr 0 η₁ zero_lt_one hp₁ <
          qssTreatedPeakTime r u₀ v₀ t_tr 0 η₂ zero_lt_one hp₂ := by
  dsimp only; have hu₀_pos := (criticalTargetCells_pos r).trans hu
  have hp₂ := hη₂_lt.trans (criticalInhibitP_lt_one r hu₀_pos); have hp₁ := hη₁₂.trans hp₂
  have hR₁ := one_lt_treatedReprodNumber_of_lt_criticalInhibitP r hu₀_pos (hη₁₂.trans hη₂_lt)
  have hR₂ := one_lt_treatedReprodNumber_of_lt_criticalInhibitP r hu₀_pos hη₂_lt
  obtain ⟨v₁, hv₁_pos, hv₁_lt⟩ := qssPeakTime_lt_of_reprodNumber_lt_of_small_virusLoad r hu₀_pos
    hη₁_pos hp₁ (by rwa [reprodNumber_inhibit])
  obtain ⟨v₂, hv₂_pos, hv₂_lt⟩ := qssPeakTime_lt_of_reprodNumber_lt_of_small_virusLoad r hu₀_pos
    hη₁₂ hp₂ (by rwa [reprodNumber_inhibit])
  refine ⟨min v₁ v₂, lt_min hv₁_pos hv₂_pos, fun v₀ hv₀ ↦ ?_⟩
  refine exists_early_window_of_lt2_at_zero (qssPeakTime_pos r hu hv₀.1) continuousWithinAt_const
    (qssTreatedPeakTime_continuousWithinAt_zero r hu hv₀.1 zero_lt_one hp₁ hR₁)
    (qssTreatedPeakTime_continuousWithinAt_zero r hu hv₀.1 zero_lt_one hp₂ hR₂) ?_ ?_
  · simpa [qssTreatedPeakTime_def, qssSol_zero] using
      hv₁_lt v₀ ⟨hv₀.1, hv₀.2.trans_le (min_le_left _ _)⟩
  · simpa [qssTreatedPeakTime_def, qssSol_zero] using
      hv₂_lt v₀ ⟨hv₀.1, hv₀.2.trans_le (min_le_right _ _)⟩

/-- Repaired counter-intuitive peak-time ordering for two sub-threshold infection inhibitions
`0 < η₁ < η₂ < η_β^c(u₀)`: for sufficiently small `v₀ ∈ (0, v_star)`, there exists an
early-treatment window `t_e ∈ (0, qssPeakTime r u₀ v₀)` on which
`qssPeakTime < qssTreatedPeakTime(η₁) < qssTreatedPeakTime(η₂)`. -/
theorem qss_antiviral_subthreshold_order_inhibitBeta (r : TargetCellRates) {u₀ η₁ η₂ : ℝ}
    (hu : criticalTargetCells r < u₀) (hη₁_pos : 0 < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂_lt : η₂ < criticalInhibitBeta r u₀) :
    let hβ₂ : η₂ < 1 :=
      hη₂_lt.trans (criticalInhibitP_lt_one r ((criticalTargetCells_pos r).trans hu))
    let hβ₁ : η₁ < 1 := hη₁₂.trans hβ₂
    ∃ v_star > (0 : ℝ), ∀ v₀ ∈ Ioo 0 v_star,
      ∃ t_e ∈ Ioo 0 (qssPeakTime r u₀ v₀), ∀ t_tr ∈ Ioc 0 t_e,
        qssPeakTime r u₀ v₀ < qssTreatedPeakTime r u₀ v₀ t_tr η₁ 0 hβ₁ zero_lt_one ∧
        qssTreatedPeakTime r u₀ v₀ t_tr η₁ 0 hβ₁ zero_lt_one <
          qssTreatedPeakTime r u₀ v₀ t_tr η₂ 0 hβ₂ zero_lt_one := by
  dsimp only; have hu₀_pos := (criticalTargetCells_pos r).trans hu
  have hβ₂ := hη₂_lt.trans (criticalInhibitP_lt_one r hu₀_pos); have hβ₁ := hη₁₂.trans hβ₂
  have hR₁ := one_lt_treatedReprodNumber_of_lt_criticalInhibitBeta r hu₀_pos (hη₁₂.trans hη₂_lt)
  have hR₂ := one_lt_treatedReprodNumber_of_lt_criticalInhibitBeta r hu₀_pos hη₂_lt
  have hRp₁ : 1 < reprodNumber (r.inhibit 0 η₁ zero_lt_one hβ₁) u₀ := by
    rw [reprodNumber_inhibit]
    exact one_lt_treatedReprodNumber_of_lt_criticalInhibitP r hu₀_pos (hη₁₂.trans hη₂_lt)
  have hRp₂ : 1 < reprodNumber (r.inhibit 0 η₂ zero_lt_one hβ₂) u₀ := by
    rw [reprodNumber_inhibit]
    exact one_lt_treatedReprodNumber_of_lt_criticalInhibitP r hu₀_pos hη₂_lt
  obtain ⟨v₁, hv₁_pos, hv₁_lt⟩ := qssPeakTime_lt_of_reprodNumber_lt_of_small_virusLoad r hu₀_pos
    hη₁_pos hβ₁ hRp₁
  obtain ⟨v₂, hv₂_pos, hv₂_lt⟩ := qssPeakTime_lt_of_reprodNumber_lt_of_small_virusLoad r hu₀_pos
    hη₁₂ hβ₂ hRp₂
  refine ⟨min v₁ v₂, lt_min hv₁_pos hv₂_pos, fun v₀ hv₀ ↦ ?_⟩
  have hw₁_pos := mul_pos (sub_pos.mpr hβ₁) hv₀.1
  have hw₁_lt : (1 - η₁) * v₀ < v₂ :=
    (by nlinarith [hv₀.1] : (1 - η₁) * v₀ < v₀).trans (hv₀.2.trans_le (min_le_right _ _))
  have h01_p : qssPeakTime r u₀ v₀ < qssPeakTime (r.inhibit 0 η₁ zero_lt_one hβ₁) u₀ v₀ := by
    simpa using hv₁_lt v₀ ⟨hv₀.1, hv₀.2.trans_le (min_le_left _ _)⟩
  refine exists_early_window_of_lt2_at_zero (qssPeakTime_pos r hu hv₀.1) continuousWithinAt_const
    (qssTreatedPeakTime_continuousWithinAt_zero r hu hv₀.1 hβ₁ zero_lt_one hR₁)
    (qssTreatedPeakTime_continuousWithinAt_zero r hu hv₀.1 hβ₂ zero_lt_one hR₂) ?_ ?_
  · rw [qssTreatedPeakTime_zero_inhibitBeta r hu₀_pos hv₀.1 hβ₁ (hη₁₂.trans hη₂_lt)]
    exact h01_p.trans (qssPeakTime_strictAnti_virusLoad _ ((one_lt_reprodNumber_iff _ u₀).mpr hRp₁)
      hw₁_pos (by nlinarith [hv₀.1]))
  · rw [qssTreatedPeakTime_zero_inhibitBeta r hu₀_pos hv₀.1 hβ₁ (hη₁₂.trans hη₂_lt),
      qssTreatedPeakTime_zero_inhibitBeta r hu₀_pos hv₀.1 hβ₂ hη₂_lt]
    exact (hv₂_lt ((1 - η₁) * v₀) ⟨hw₁_pos, hw₁_lt⟩).trans
      (qssPeakTime_strictAnti_virusLoad _ ((one_lt_reprodNumber_iff _ u₀).mpr hRp₂)
        (mul_pos (sub_pos.mpr hβ₂) hv₀.1) (by nlinarith [hv₀.1]))


/-! ### Boundary and Large-`V₀` Counterexamples -/

/-- Boundary counterexample at `η_β = η_p = 0`: the QSS treated peak time equals the untreated peak
time whenever `0 ≤ t_tr < qssPeakTime r u₀ v₀`, disproving strict delay at zero inhibition. -/
theorem qssTreatedPeakTime_eq_untreated_of_zero (r : TargetCellRates) {u₀ v₀ t_tr : ℝ}
    (hu : criticalTargetCells r < u₀) (hv : 0 < v₀) (ht_tr : 0 ≤ t_tr)
    (ht_lt : t_tr < qssPeakTime r u₀ v₀) :
    qssTreatedPeakTime r u₀ v₀ t_tr 0 0 zero_lt_one zero_lt_one = qssPeakTime r u₀ v₀ := by
  rw [qssTreatedPeakTime_def, TargetCellRates.inhibit_zero_zero,
    ← qssPeakTime_eq_add_at_treatment r hu hv ht_tr ht_lt]

private theorem qss_integrand_intble {k R : ℝ} (hk : 0 < k) (hR : 1 < R) :
    IntervalIntegrable (fun s ↦ 1 / (s * (k + R * (1 - s) + Real.log s))) volume R⁻¹ 1 :=
  ((qss_integrand_continuousOn hk hR).mono
    (by rw [uIcc_of_le (inv_le_one_of_one_le₀ hR.le)])).intervalIntegrable

private theorem inv_mul_const_intble (c : ℝ) {R : ℝ} (hR : 1 < R) :
    IntervalIntegrable (fun s ↦ 1 / (s * c)) volume R⁻¹ 1 ∧
      ∫ s in R⁻¹..1, 1 / (s * c) = Real.log R / c := by
  have hR_pos := zero_lt_one.trans hR
  have heq : (fun s : ℝ ↦ 1 / (s * c)) = fun s ↦ (1 / c) * s⁻¹ :=
    funext fun s ↦ by rw [one_div, one_div, mul_inv, mul_comm]
  rw [heq]
  have hcont : ContinuousOn (fun s ↦ (1 / c) * s⁻¹) (Icc R⁻¹ 1) :=
    continuousOn_const.mul (continuousOn_inv₀.mono fun _ hs ↦
      ((inv_pos.mpr hR_pos).trans_le hs.1).ne')
  refine ⟨(hcont.mono (by rw [uIcc_of_le (inv_le_one_of_one_le₀ hR.le)])).intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_const_mul,
    integral_inv_of_pos (inv_pos.mpr hR_pos) zero_lt_one, div_inv_eq_mul, one_mul]; ring

private theorem qssPeakTimeIntegral_lt_of_large_k {k R₁ R₂ : ℝ} (hk_ge : 25 ≤ k)
    (hR₂_gt : 1 < R₂) (hR₁_le : R₁ ≤ 3) (hR₂_eq : R₂ = (2 / 3) * R₁) :
    ∫ s in R₂⁻¹..1, 1 / (s * (k + R₂ * (1 - s) + Real.log s)) <
      ∫ s in R₁⁻¹..1, 1 / (s * (k + R₁ * (1 - s) + Real.log s)) := by
  have hk_pos : 0 < k := by linarith
  have hR₁_gt : 1 < R₁ := by linarith
  have hR₂_le : R₂ ≤ 2 := by linarith
  have hR₁_pos := zero_lt_one.trans hR₁_gt; have hR₂_pos := zero_lt_one.trans hR₂_gt
  have hup : ∫ s in R₂⁻¹..1, 1 / (s * (k + R₂ * (1 - s) + Real.log s)) ≤ Real.log R₂ / k := by
    obtain ⟨hi_r, hlog_r⟩ := inv_mul_const_intble k hR₂_gt
    refine (intervalIntegral.integral_mono_on (inv_le_one_of_one_le₀ hR₂_gt.le)
      (qss_integrand_intble hk_pos hR₂_gt) hi_r fun s hs ↦ ?_).trans_eq hlog_r
    have hs_pos := (inv_pos.mpr hR₂_pos).trans_le hs.1
    exact one_div_le_one_div_of_le (mul_pos hs_pos hk_pos)
      (mul_le_mul_of_nonneg_left (qss_integrand_pos_of_mem hk_pos hR₂_gt hs).1 hs_pos.le)
  have hlow : Real.log R₁ / (k + 3) ≤
      ∫ s in R₁⁻¹..1, 1 / (s * (k + R₁ * (1 - s) + Real.log s)) := by
    obtain ⟨hi_l, hlog_l⟩ := inv_mul_const_intble (k + 3) hR₁_gt
    refine hlog_l.symm.trans_le (intervalIntegral.integral_mono_on
      (inv_le_one_of_one_le₀ hR₁_gt.le) hi_l (qss_integrand_intble hk_pos hR₁_gt) fun s hs ↦ ?_)
    have hs_pos := (inv_pos.mpr hR₁_pos).trans_le hs.1
    have hlog_nonpos := Real.log_nonpos hs_pos.le hs.2
    have hR1s : R₁ * (1 - s) ≤ 3 := by nlinarith [hs.1, hs.2, inv_pos.mpr hR₁_pos]
    exact one_div_le_one_div_of_le (qss_integrand_pos_of_mem hk_pos hR₁_gt hs).2
      (mul_le_mul_of_nonneg_left (by linarith : k + R₁ * (1 - s) + Real.log s ≤ k + 3) hs_pos.le)
  have hlog_diff : Real.log R₁ - Real.log R₂ = Real.log (3 / 2) := by
    rw [← Real.log_div hR₁_pos.ne' hR₂_pos.ne']; congr 1; rw [hR₂_eq]; field_simp [hR₁_pos.ne']
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have h1 := Real.add_one_le_exp (-Real.log (3 / 2))
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at h1; linarith
  have hgap : Real.log R₂ / k < Real.log R₁ / (k + 3) := by
    rw [div_lt_div_iff₀ hk_pos (by linarith : 0 < k + 3)]
    nlinarith [hlog_diff, hlog32, Real.log_le_sub_one_of_pos hR₂_pos, hR₂_le, hk_ge]
  exact (hup.trans_lt hgap).trans_le hlow

/-- Large-`V₀` counterexample to unconditional sub-threshold peak delay: for rates
`β = 0.5, δ = 0.2, p = 2, c = 5` (`U_c = 1`), `u₀ = 3`, `v₀ = 10`, and
`η_p = 1/3 < η_p^c(3) = 2/3`, every `t_tr ∈ (0, qssPeakTime r 3 10)` with
`1/3 < criticalInhibitP r (U(t_tr))` gives `qssTreatedPeakTime < qssPeakTime`. -/
theorem qssTreatedPeakTime_lt_untreated_counterexample :
    let r : TargetCellRates :=
      ⟨0.5, 0.2, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    criticalTargetCells r < 3 ∧ (1 / 3 : ℝ) < criticalInhibitP r 3 ∧
      ∀ t_tr ∈ Ioo 0 (qssPeakTime r 3 10),
        (1 / 3 : ℝ) < criticalInhibitP r (qssSol r (qssMkState 3 10) t_tr 0) →
        qssTreatedPeakTime r 3 10 t_tr 0 (1 / 3) zero_lt_one (by norm_num) <
          qssPeakTime r 3 10 := by
  dsimp only
  let r : TargetCellRates := ⟨0.5, 0.2, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hUc : criticalTargetCells r = 1 := by rw [criticalTargetCells_def]; dsimp [r]; norm_num
  have hu3 : criticalTargetCells r < 3 := by rw [hUc]; norm_num
  have hcrit3 : criticalInhibitP r 3 = 2 / 3 := by
    rw [criticalInhibitP_eq_one_sub_div, hUc]; norm_num
  refine ⟨hu3, by rw [hcrit3]; norm_num, fun t_tr ht_mem hη_sub ↦ ?_⟩
  have hv10 : (0 : ℝ) < 10 := by norm_num
  rw [qssTreatedPeakTime_def, qssPeakTime_eq_add_at_treatment r hu3 hv10 ht_mem.1.le ht_mem.2]
  let r₂ := r.inhibit 0 (1 / 3) zero_lt_one (by norm_num)
  obtain ⟨hy₀_act, hy⟩ := qss_active_of_gt_critical r hu3 hv10
  generalize hu_eq : qssSol r (qssMkState 3 10) t_tr 0 = u at hη_sub ⊢
  generalize hv_eq : qssSol r (qssMkState 3 10) t_tr 1 = v
  suffices qssPeakTime r₂ u v < qssPeakTime r u v from add_lt_add_of_le_of_lt le_rfl this
  have hu_le : u ≤ 3 := by
    have h := (hy.strictAnti_targetCells hy₀_act).antitoneOn le_rfl ht_mem.1.le ht_mem.1.le
    rwa [hu_eq, qssSol_zero, qssMkState_apply_zero] at h
  have hu_gt1 : criticalTargetCells r < u := by
    rw [← qssSol_targetCells_at_qssPeakTime r hu3 hv10, ← hu_eq]
    exact hy.strictAnti_targetCells hy₀_act ht_mem.1.le (qssPeakTime_pos r hu3 hv10).le ht_mem.2
  have hv_ge : 10 ≤ v := by
    have hmono : StrictMonoOn (fun s ↦ qssSol r (qssMkState 3 10) s 1) (Icc 0 t_tr) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t_tr)
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn
          (hy.continuousOn.mono Icc_subset_Ici_self)) fun s hs ↦ by
        rw [interior_Icc] at hs
        exact qss_deriv_virusLoad_pos_of_lt r hu3 hv10 hs.1 (hs.2.trans ht_mem.2)
    have h := (hmono ⟨le_rfl, ht_mem.1.le⟩ ⟨ht_mem.1.le, le_rfl⟩ ht_mem.1).le
    dsimp only at h; rwa [hv_eq, qssSol_zero, qssMkState_apply_one] at h
  have hv_pos : 0 < v := by linarith
  have hu_pos : 0 < u := by linarith [hUc]
  have hR₁_eq : reprodNumber r u = u := by
    rw [reprodNumber_eq_div_criticalTargetCells, hUc, div_one]
  have hR₂_gt : 1 < reprodNumber r₂ u := by
    rw [reprodNumber_inhibit]
    exact one_lt_treatedReprodNumber_of_lt_criticalInhibitP r hu_pos hη_sub
  rw [qssPeakTime_eq_integral r₂ ((one_lt_reprodNumber_iff r₂ u).mpr hR₂_gt) hv_pos,
    qssPeakTime_eq_integral r hu_gt1 hv_pos, qssPeakTimeIntegral_def, qssPeakTimeIntegral_def]
  have hδ_eq : r₂.delta = r.delta := rfl
  have hβ_eq : r₂.beta = r.beta := by simp [r₂]
  have hbd : r.beta / r.delta = 5 / 2 := by dsimp [r]; norm_num
  rw [hδ_eq, hβ_eq]
  refine mul_lt_mul_of_pos_left (qssPeakTimeIntegral_lt_of_large_k ?_ hR₂_gt ?_ ?_)
    (one_div_pos.mpr r.delta_pos)
  · rw [hbd]; linarith
  · rwa [hR₁_eq]
  · rw [reprodNumber_inhibit, treatedReprodNumber_eq_mul_reprodNumber]; ring

end Papers.arxiv_2012_15585
