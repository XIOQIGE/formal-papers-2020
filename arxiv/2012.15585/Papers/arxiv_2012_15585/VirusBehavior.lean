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

/-!
# Three-State Virus Behavior from Infection Time

Formalizes Section 3.2 (`Theorem \ref{theo:key0}`, `Remark \ref{rem:alphaneg}`, and
`Remark \ref{rem:sufcond}`, `ms.tex` lines 434–455) of
Abuin–Anderson–Ferramosca–Hernandez-Vargas–Gonzalez (`arXiv:2012.15585v1`) under standard Lean
axioms for the untreated three-state target-cell-limited within-host viral dynamics model on
`EuclideanSpace ℝ (Fin 3)`:

1. Higher-derivative identities for the viral load `V(t) = x t 2` along `IsUntreatedSol`:
   exact second-derivative formula, critical-point reduction
   `d/dt (p I - c V) = p β (U - U_c) V` whenever `p I - c V = 0`, and third-derivative negativity
   `-(p β^2 U_c V^2) < 0` at any degenerate critical inflection where `U = U_c` and `p I = c V`.
2. Subcritical viral clearance (`Remark \ref{rem:sufcond}`): whenever `U_0 ≤ U_c` (equivalently
   `R_0 ≤ 1`) and `I_0 = 0`, `V_0 > 0`, the viral load satisfies `deriv V(t) < 0` for all `t > 0`,
   is strictly decreasing on `[0, ∞)`, and is cleared (`Cleared x`).
3. Explicit positive lower bound `spreadabilityLowerBound r v₀ = (β / (c + δ)) v₀` on the
   spreadability threshold correction (`Remark \ref{rem:alphaneg}`), proving `1 + α_0 < R_0`
   whenever the virus spreads from `(U_0, 0, V_0)`, non-necessity of `R_0 < 1` for viral clearance
   (`Remark \ref{rem:sufcond}`), and an explicit conserved-integral sufficient condition for viral
   spreadability.
4. Complete peak-ordering characterization (`Theorem \ref{theo:key0}`): when the virus spreads
   from `(U_0, 0, V_0)` with `U_0 > 0` and `V_0 > 0`, there exist `α_0 > 0` with `1 + α_0 < R_0`
   and ordered positive times `0 < t_check_V < t_hat_I < t_c < t_hat_V` where `V` attains a local
   minimum at `t_check_V`, `I` attains a local maximum at `t_hat_I`, `U` crosses `U_c` at `t_c`,
   `V` attains a local maximum at `t_hat_V`, `deriv V < 0` on `(0, t_check_V)`, `deriv V > 0` on
   `(t_check_V, t_hat_V)`, and `deriv V < 0` on `(t_hat_V, ∞)`.

## Main declarations

* `Papers.arxiv_2012_15585.IsUntreatedSol.deriv_virusLoad`,
  `Papers.arxiv_2012_15585.IsUntreatedSol.hasDerivAt_virusLoad_vel`,
  `Papers.arxiv_2012_15585.IsUntreatedSol.hasDerivAt_virusLoad_vel_of_crit`,
  `Papers.arxiv_2012_15585.IsUntreatedSol.secondDeriv_virusLoad_of_crit`,
  `Papers.arxiv_2012_15585.IsUntreatedSol.degenerate_inflection_virusLoad`: higher-derivative
  identities along untreated trajectories.
* `Papers.arxiv_2012_15585.cleared_of_targetCells_le_critical`,
  `Papers.arxiv_2012_15585.cleared_of_basicReprodNumber_le_one`: subcritical clearance
  (`Remark \ref{rem:sufcond}`).
* `Papers.arxiv_2012_15585.spreadabilityLowerBound`,
  `Papers.arxiv_2012_15585.spreads_reprodNumber_gt_one_add`,
  `Papers.arxiv_2012_15585.exists_one_lt_basicReprodNumber_and_cleared`,
  `Papers.arxiv_2012_15585.spreads_of_virusLoad_lt_excessTargetCells`: spreadability threshold
  lower bound, non-necessity of `R_0 < 1` for clearance, and sufficient condition for spreadability
  (`Remark \ref{rem:alphaneg}`, `Remark \ref{rem:sufcond}`).
* `Papers.arxiv_2012_15585.virus_behavior_from_infection`: ordered extrema and viral-load phase
  characterization (`Theorem \ref{theo:key0}`).

## Source correspondence

* `ms.tex` (`arXiv:2012.15585v1`, Section 3.2):
  - `Theorem \ref{theo:key0}` (`ms.tex` lines 436–445):
    `Papers.arxiv_2012_15585.virus_behavior_from_infection`,
    `Papers.arxiv_2012_15585.spreads_reprodNumber_gt_one_add`.
  - `Remark \ref{rem:alphaneg}` (`ms.tex` lines 448–450):
    `Papers.arxiv_2012_15585.spreadabilityLowerBound`,
    `Papers.arxiv_2012_15585.spreadabilityLowerBound_pos`,
    `Papers.arxiv_2012_15585.tendsto_spreadabilityLowerBound_zero`.
  - `Remark \ref{rem:sufcond}` (`ms.tex` lines 452–454):
    `Papers.arxiv_2012_15585.cleared_of_targetCells_le_critical`,
    `Papers.arxiv_2012_15585.cleared_of_basicReprodNumber_le_one`,
    `Papers.arxiv_2012_15585.exists_one_lt_basicReprodNumber_and_cleared`.

## Formalization Notes

None in `Theorem \ref{theo:key0}`, `Remark \ref{rem:alphaneg}`, or `Remark \ref{rem:sufcond}`.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2012_15585

/-! ### Higher-Derivative Identities along Untreated Trajectories -/

private theorem p_mul_infected_vel_of_crit (r : TargetCellRates) {u i v : ℝ}
    (hcrit : r.p * i - r.c * v = 0) :
    r.p * (r.beta * u * v - r.delta * i) =
      r.p * r.beta * (u - criticalTargetCells r) * v := by
  have hp_eq : r.p * i = r.c * v := sub_eq_zero.mp hcrit
  rw [criticalTargetCells_def]
  calc r.p * (r.beta * u * v - r.delta * i)
      = r.p * r.beta * u * v - r.delta * (r.p * i) := by ring
    _ = r.p * r.beta * u * v - r.delta * (r.c * v) := by rw [hp_eq]
    _ = r.p * r.beta * (u - r.c * r.delta / (r.p * r.beta)) * v := by
        field_simp [r.p_pos.ne', r.beta_pos.ne']

/-- For `t > 0` along any untreated trajectory, `deriv (fun s ↦ x s 2) t = p I(t) - c V(t)`. -/
theorem IsUntreatedSol.deriv_virusLoad {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ x s 2) t = r.p * x t 1 - r.c * x t 2 :=
  (hx.hasDerivAt_coords ht).2.2.deriv

/-- Exact derivative of the viral-load velocity `s ↦ p I(s) - c V(s)` at any `t > 0` along an
untreated trajectory. -/
theorem IsUntreatedSol.hasDerivAt_virusLoad_vel {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ r.p * x s 1 - r.c * x s 2)
      (r.p * (r.beta * x t 0 * x t 2 - r.delta * x t 1) -
        r.c * (r.p * x t 1 - r.c * x t 2)) t := by
  have hc := hx.hasDerivAt_coords ht
  exact (hc.2.1.const_mul r.p).fun_sub (hc.2.2.const_mul r.c)

/-- Critical-point derivative identity: at any `t > 0` where `p I(t) - c V(t) = 0`, the derivative
of `s ↦ p I(s) - c V(s)` simplifies to `p β (U(t) - U_c) V(t)`. -/
theorem IsUntreatedSol.hasDerivAt_virusLoad_vel_of_crit {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) {t : ℝ} (ht : 0 < t)
    (hcrit : r.p * x t 1 - r.c * x t 2 = 0) :
    HasDerivAt (fun s ↦ r.p * x s 1 - r.c * x s 2)
      (r.p * r.beta * (x t 0 - criticalTargetCells r) * x t 2) t := by
  refine (hx.hasDerivAt_virusLoad_vel ht).congr_deriv ?_
  rw [hcrit, mul_zero, sub_zero, p_mul_infected_vel_of_crit r hcrit]

/-- Critical-point second-derivative formula for `V(t) = x t 2`: at any `t > 0` with
`deriv (fun s ↦ x s 2) t = 0`, `deriv (deriv (fun s ↦ x s 2)) t = p β (U(t) - U_c) V(t)`. -/
theorem IsUntreatedSol.secondDeriv_virusLoad_of_crit {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) {t : ℝ} (ht : 0 < t)
    (hcrit : deriv (fun s ↦ x s 2) t = 0) :
    deriv (deriv (fun s ↦ x s 2)) t =
      r.p * r.beta * (x t 0 - criticalTargetCells r) * x t 2 := by
  rw [hx.deriv_virusLoad ht] at hcrit
  have hev : deriv (fun s ↦ x s 2) =ᶠ[𝓝 t] fun s ↦ r.p * x s 1 - r.c * x s 2 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hx.deriv_virusLoad hs
  exact ((hx.hasDerivAt_virusLoad_vel_of_crit ht hcrit).congr_of_eventuallyEq hev).deriv

/-- Degenerate inflection identity: if `U(t) = U_c` and `p I(t) - c V(t) = 0` at `t > 0`, then
`β U(t) V(t) - δ I(t) = 0`, the second derivative of `V` vanishes at `t`, and the derivative of the
viral-load acceleration at `t` equals `-(p β^2 U_c V(t)^2)` (which is strictly negative whenever
`V(t) > 0`). -/
theorem IsUntreatedSol.degenerate_inflection_virusLoad {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) {t : ℝ} (ht : 0 < t)
    (hu : x t 0 = criticalTargetCells r) (hcrit : r.p * x t 1 - r.c * x t 2 = 0) :
    r.beta * x t 0 * x t 2 - r.delta * x t 1 = 0 ∧
      deriv (deriv (fun s ↦ x s 2)) t = 0 ∧
      HasDerivAt
        (fun s ↦ r.p * (r.beta * x s 0 * x s 2 - r.delta * x s 1) -
          r.c * (r.p * x s 1 - r.c * x s 2))
        (-(r.p * r.beta ^ 2 * criticalTargetCells r * (x t 2) ^ 2)) t ∧
      (0 < x t 2 → -(r.p * r.beta ^ 2 * criticalTargetCells r * (x t 2) ^ 2) < 0) := by
  have hi_zero : r.beta * x t 0 * x t 2 - r.delta * x t 1 = 0 := by
    have hp_mul := p_mul_infected_vel_of_crit r (u := x t 0) hcrit
    rw [hu] at hp_mul ⊢
    rw [sub_self, mul_zero, zero_mul] at hp_mul
    exact (mul_eq_zero.mp hp_mul).resolve_left r.p_pos.ne'
  have hd2_zero : deriv (deriv (fun s ↦ x s 2)) t = 0 := by
    rw [hx.secondDeriv_virusLoad_of_crit ht (by rwa [hx.deriv_virusLoad ht]), hu, sub_self,
      mul_zero, zero_mul]
  have hc := hx.hasDerivAt_coords ht
  have hprod : HasDerivAt (fun s ↦ r.beta * x s 0 * x s 2)
      (r.beta * (-(r.beta * x t 0 * x t 2) * x t 2 +
        x t 0 * (r.p * x t 1 - r.c * x t 2))) t := by
    convert (hc.1.fun_mul hc.2.2).const_mul r.beta using 1
    ext s; ring
  have hd_acc : HasDerivAt
      (fun s ↦ r.p * (r.beta * x s 0 * x s 2 - r.delta * x s 1) -
        r.c * (r.p * x s 1 - r.c * x s 2))
      (-(r.p * r.beta ^ 2 * criticalTargetCells r * (x t 2) ^ 2)) t := by
    refine (((hprod.fun_sub (hc.2.1.const_mul r.delta)).const_mul r.p).fun_sub
      ((hx.hasDerivAt_virusLoad_vel ht).const_mul r.c)).congr_deriv ?_
    rw [hi_zero, hcrit, hu]; ring
  refine ⟨hi_zero, hd2_zero, hd_acc, fun hv ↦ neg_neg_of_pos ?_⟩
  exact mul_pos (mul_pos (mul_pos r.p_pos (pow_pos r.beta_pos 2)) (criticalTargetCells_pos r))
    (pow_pos hv 2)

/-! ### Private Calculus and First-Hitting Helpers -/

private theorem eventually_gt_right_of_hasDerivAt_pos {f : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivAt f d t) (hpos : 0 < d) :
    ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), f t < f s := by
  have hev : {s : ℝ | 0 < slope f t s} ∈ 𝓝[>] t :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hmem : s ∈ Metric.ball t δ ∩ Ioi t :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2], hs.1⟩
  have hsl : 0 < (f s - f t) / (s - t) := by simpa [slope_def_field] using hball hmem
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hs.1)).mp hsl)

private theorem eventually_lt_left_of_hasDerivAt_pos {f : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivAt f d t) (hpos : 0 < d) :
    ∃ δ > 0, ∀ s ∈ Ioo (t - δ) t, f s < f t := by
  have hev : {s : ℝ | 0 < slope f t s} ∈ 𝓝[<] t :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hmem : s ∈ Metric.ball t δ ∩ Iio t :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]; linarith [hs.1], hs.2⟩
  have hsl : 0 < (f s - f t) / (s - t) := by simpa [slope_def_field] using hball hmem
  have hmul := mul_neg_of_pos_of_neg hsl (sub_neg.mpr hs.2)
  rw [div_mul_cancel₀ _ (sub_neg.mpr hs.2).ne] at hmul
  exact sub_neg.mp hmul

private theorem eventually_lt_right_of_hasDerivAt_neg {f : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivAt f d t) (hneg : d < 0) :
    ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), f s < f t := by
  obtain ⟨δ, hδ, h⟩ := eventually_gt_right_of_hasDerivAt_pos hd.neg (neg_pos.mpr hneg)
  exact ⟨δ, hδ, fun s hs ↦ neg_lt_neg_iff.mp (h s hs)⟩

private theorem eventually_gt_left_of_hasDerivAt_neg {f : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivAt f d t) (hneg : d < 0) :
    ∃ δ > 0, ∀ s ∈ Ioo (t - δ) t, f t < f s := by
  obtain ⟨δ, hδ, h⟩ := eventually_lt_left_of_hasDerivAt_pos hd.neg (neg_pos.mpr hneg)
  exact ⟨δ, hδ, fun s hs ↦ neg_lt_neg_iff.mp (h s hs)⟩

private theorem exists_Ioo_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hd : HasDerivAt f d a) (hpos : 0 < d) :
    ∃ s ∈ Ioo a b, f a < f s := by
  obtain ⟨δ, hδ, hgt⟩ := eventually_gt_right_of_hasDerivAt_pos hd hpos
  let s : ℝ := a + min (δ / 2) ((b - a) / 2)
  have hm : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
  exact ⟨s, ⟨lt_add_of_pos_right a hm, by dsimp [s]; linarith [min_le_right (δ / 2) ((b - a) / 2)]⟩,
    hgt s ⟨lt_add_of_pos_right a hm, by dsimp [s]; linarith [min_le_left (δ / 2) ((b - a) / 2)]⟩⟩

private theorem exists_Ioo_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hd : HasDerivAt f d b) (hneg : d < 0) :
    ∃ s ∈ Ioo a b, f b < f s := by
  obtain ⟨δ, hδ, hgt⟩ := eventually_gt_left_of_hasDerivAt_neg hd hneg
  let s : ℝ := b - min (δ / 2) ((b - a) / 2)
  have hm : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
  exact ⟨s, ⟨by dsimp [s]; linarith [min_le_right (δ / 2) ((b - a) / 2)], by dsimp [s]; linarith⟩,
    hgt s ⟨by dsimp [s]; linarith [min_le_left (δ / 2) ((b - a) / 2)], by dsimp [s]; linarith⟩⟩

private theorem false_of_hasDerivAt_neg_of_neg_Ico {f : ℝ → ℝ} {a t d : ℝ}
    (hat : a < t) (hzero : f t = 0) (hneg_before : ∀ s ∈ Ico a t, f s < 0)
    (hd : HasDerivAt f d t) (hneg : d < 0) : False := by
  obtain ⟨s, hs, hgt⟩ := exists_Ioo_gt_of_hasDerivAt_neg hat hd hneg
  linarith [hneg_before s ⟨hs.1.le, hs.2⟩, hgt, hzero]

private theorem false_of_hasDerivAt_pos_of_pos_Ico {f : ℝ → ℝ} {a t d : ℝ}
    (hat : a < t) (hzero : f t = 0) (hpos_before : ∀ s ∈ Ico a t, 0 < f s)
    (hd : HasDerivAt f d t) (hpos : 0 < d) : False :=
  false_of_hasDerivAt_neg_of_neg_Ico (f := fun s ↦ -f s) hat (neg_eq_zero.mpr hzero)
    (fun s hs ↦ neg_neg_of_pos (hpos_before s hs)) hd.neg (neg_neg_of_pos hpos)

private theorem exists_first_zero_of_neg_of_nonneg {g : ℝ → ℝ} {a T : ℝ}
    (hg : ContinuousOn g (Ici a)) (ha : g a < 0) (hT : a ≤ T) (hT_nn : 0 ≤ g T) :
    ∃ t₁ : ℝ, a < t₁ ∧ t₁ ≤ T ∧ g t₁ = 0 ∧ ∀ s ∈ Ico a t₁, g s < 0 := by
  let S : Set ℝ := {t | a ≤ t ∧ 0 ≤ g t}
  have hS_ne : S.Nonempty := ⟨T, hT, hT_nn⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1⟩
  let t₁ : ℝ := sInf S
  have ha_le : a ≤ t₁ := le_csInf hS_ne fun _ ht ↦ ht.1
  have ht₁_le : t₁ ≤ T := csInf_le hS_bdd ⟨hT, hT_nn⟩
  have hlt_before : ∀ s ∈ Ico a t₁, g s < 0 := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact hs.2.not_ge (csInf_le hS_bdd ⟨hs.1, hge⟩)
  have hgt₁_nn : 0 ≤ g t₁ := by
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg t₁ ha_le) (-g t₁)
      (neg_pos.mpr hlt)
    obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t₁ hδ)
    have hdist : dist s t₁ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hsS))]; linarith
    have hd := hball hsS.1 hdist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2, hsS.2]
  have ha_lt : a < t₁ := lt_of_le_of_ne ha_le fun heq ↦ by linarith [heq ▸ hgt₁_nn]
  have hgt₁_le : g t₁ ≤ 0 := by
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg t₁ ha_le) (g t₁) hgt
    let s : ℝ := max a (t₁ - δ / 2)
    have hs_mem : s ∈ Ico a t₁ := ⟨le_max_left _ _, max_lt ha_lt (by linarith)⟩
    have hdist : dist s t₁ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
      linarith [le_max_right a (t₁ - δ / 2)]
    have hd := hball hs_mem.1 hdist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1, hlt_before s hs_mem]
  exact ⟨t₁, ha_lt, ht₁_le, le_antisymm hgt₁_le hgt₁_nn, hlt_before⟩

private theorem exists_first_zero_of_pos_of_nonpos {g : ℝ → ℝ} {a T : ℝ}
    (hg : ContinuousOn g (Ici a)) (ha : 0 < g a) (hT : a ≤ T) (hT_np : g T ≤ 0) :
    ∃ t₁ : ℝ, a < t₁ ∧ t₁ ≤ T ∧ g t₁ = 0 ∧ ∀ s ∈ Ico a t₁, 0 < g s := by
  obtain ⟨t₁, ha_lt, ht₁_le, hz, hneg⟩ := exists_first_zero_of_neg_of_nonneg hg.neg
    (neg_neg_of_pos ha) hT (neg_nonneg.mpr hT_np)
  exact ⟨t₁, ha_lt, ht₁_le, neg_eq_zero.mp hz,
    fun s hs ↦ neg_lt_zero.mp (by simpa using hneg s hs)⟩

private theorem continuousOn_virusLoad_vel {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) :
    ContinuousOn (fun s ↦ r.p * x s 1 - r.c * x s 2) (Ici 0) :=
  (continuousOn_const.mul ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn
    hx.continuousOn)).sub
    (continuousOn_const.mul ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
      hx.continuousOn))

/-- Subcritical trapping invariant: if `x₀ ∈ activeStateSetX`, `U(a) ≤ U_c` at `a ≥ 0`, and
`p I - c V < 0` on `(a, a + δ)` for some `δ > 0`, then `p I(t) - c V(t) < 0` for all `t > a`. -/
private theorem virusLoad_vel_neg_after_of_targetCells_le_critical {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {a δ : ℝ} (ha : 0 ≤ a) (hua : x a 0 ≤ criticalTargetCells r) (hδ : 0 < δ)
    (hinit : ∀ s ∈ Ioo a (a + δ), r.p * x s 1 - r.c * x s 2 < 0) :
    ∀ t > a, r.p * x t 1 - r.c * x t 2 < 0 := by
  intro T hT
  by_contra hge; push Not at hge
  let a' : ℝ := a + min (δ / 2) ((T - a) / 2)
  have hmin_pos : 0 < min (δ / 2) ((T - a) / 2) :=
    lt_min (half_pos hδ) (half_pos (sub_pos.mpr hT))
  have ha'_gt : a < a' := lt_add_of_pos_right a hmin_pos
  have ha'_lt_T : a' < T := by dsimp [a']; linarith [min_le_right (δ / 2) ((T - a) / 2)]
  have ha'_neg : r.p * x a' 1 - r.c * x a' 2 < 0 :=
    hinit a' ⟨ha'_gt, by dsimp [a']; linarith [min_le_left (δ / 2) ((T - a) / 2)]⟩
  obtain ⟨t₁, ha'_lt_t₁, _, hcrit, hneg⟩ := exists_first_zero_of_neg_of_nonneg
    ((continuousOn_virusLoad_vel hx).mono (Ici_subset_Ici.mpr (ha.trans ha'_gt.le)))
    ha'_neg ha'_lt_T.le hge
  have ht₁_gt_a : a < t₁ := ha'_gt.trans ha'_lt_t₁
  have ht₁_pos : 0 < t₁ := ha.trans_lt ht₁_gt_a
  have hu_lt : x t₁ 0 < criticalTargetCells r :=
    (hx.strictAnti_targetCells hx₀ ha ht₁_pos.le ht₁_gt_a).trans_le hua
  have hd_neg : r.p * r.beta * (x t₁ 0 - criticalTargetCells r) * x t₁ 2 < 0 :=
    mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos r.p_pos r.beta_pos) (sub_neg.mpr hu_lt))
      (hx.virusLoad_pos hx₀ ht₁_pos.le)
  exact false_of_hasDerivAt_neg_of_neg_Ico ha'_lt_t₁ hcrit hneg
    (hx.hasDerivAt_virusLoad_vel_of_crit ht₁_pos hcrit) hd_neg

/-! ### Subcritical Viral Clearance (`Remark \ref{rem:sufcond}`) -/

/-- Subcritical clearance by target-cell count: if `0 < u₀ ≤ U_c` and `0 < v₀` with `I(0) = 0`,
then along any untreated solution `x`, `deriv V(t) < 0` for all `t > 0`, `V` is strictly
decreasing on `[0, ∞)`, and `Cleared x` holds. -/
theorem cleared_of_targetCells_le_critical (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (huc : u₀ ≤ criticalTargetCells r) (hv₀ : 0 < v₀)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r (mkState u₀ 0 v₀) x) :
    (∀ t > 0, deriv (fun s ↦ x s 2) t < 0) ∧
      StrictAntiOn (fun s ↦ x s 2) (Ici 0) ∧
      Cleared x := by
  let x₀ := mkState u₀ 0 v₀
  have hx₀ : x₀ ∈ activeStateSetX := mem_activeStateSetX_iff.mpr ⟨hu₀, le_rfl, hv₀⟩
  have hg0 : r.p * x 0 1 - r.c * x 0 2 < 0 := by
    rw [hx.apply_zero]; simpa [x₀] using neg_neg_of_pos (mul_pos r.c_pos hv₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_virusLoad_vel hx 0 self_mem_Ici) (-(r.p * x 0 1 - r.c * x 0 2))
    (neg_pos.mpr hg0)
  have hinit : ∀ s ∈ Ioo 0 (0 + δ), r.p * x s 1 - r.c * x s 2 < 0 := fun s hs ↦ by
    have hd := hball hs.1.le (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2])
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
  have hvel_neg := virusLoad_vel_neg_after_of_targetCells_le_critical hx₀ hx le_rfl
    (by simpa [x₀, hx.apply_zero] using huc) hδ hinit
  have hderiv_neg : ∀ t > 0, deriv (fun s ↦ x s 2) t < 0 := fun t ht ↦
    (hx.deriv_virusLoad ht).trans_lt (hvel_neg t ht)
  have hanti : StrictAntiOn (fun s ↦ x s 2) (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn)
      fun t ht ↦ hderiv_neg t (by simpa [interior_Ici] using ht)
  exact ⟨hderiv_neg, hanti, cleared_iff.mpr fun t ht ↦ (hderiv_neg t ht).le⟩

/-- Subcritical clearance by basic reproduction number: if `0 < u₀`, `R₀ ≤ 1`, and `0 < v₀` with
`I(0) = 0`, then along any untreated solution `x`, `deriv V(t) < 0` for all `t > 0`, `V` is
strictly decreasing on `[0, ∞)`, and `Cleared x` holds. -/
theorem cleared_of_basicReprodNumber_le_one (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hR₀ : basicReprodNumber r u₀ ≤ 1) (hv₀ : 0 < v₀)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r (mkState u₀ 0 v₀) x) :
    (∀ t > 0, deriv (fun s ↦ x s 2) t < 0) ∧
      StrictAntiOn (fun s ↦ x s 2) (Ici 0) ∧
      Cleared x := by
  rw [basicReprodNumber_def, reprodNumber_eq_div_criticalTargetCells,
    div_le_one (criticalTargetCells_pos r)] at hR₀
  exact cleared_of_targetCells_le_critical r hu₀ hR₀ hv₀ hx

/-! ### Explicit Spreadability Threshold (`Remark \ref{rem:alphaneg}`, `\ref{rem:sufcond}`) -/

/-- Explicit lower bound `(β / (c + δ)) * v₀` on the initial reproduction-number threshold
correction term at initial viral load `v₀`. -/
noncomputable def spreadabilityLowerBound (r : TargetCellRates) (v₀ : ℝ) : ℝ :=
  (r.beta / (r.c + r.delta)) * v₀

/-- Definitional unfolding of `spreadabilityLowerBound`. -/
theorem spreadabilityLowerBound_def (r : TargetCellRates) (v₀ : ℝ) :
    spreadabilityLowerBound r v₀ = (r.beta / (r.c + r.delta)) * v₀ := by rfl

@[simp, grind =]
theorem spreadabilityLowerBound_zero (r : TargetCellRates) :
    spreadabilityLowerBound r 0 = 0 := by
  simp [spreadabilityLowerBound_def]

/-- Strict positivity of `spreadabilityLowerBound r v₀` whenever `0 < v₀`. -/
theorem spreadabilityLowerBound_pos (r : TargetCellRates) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    0 < spreadabilityLowerBound r v₀ := by
  rw [spreadabilityLowerBound_def]
  exact mul_pos (div_pos r.beta_pos (add_pos r.c_pos r.delta_pos)) hv₀

/-- As the initial viral load `v₀ → 0`, `spreadabilityLowerBound r v₀ → 0`. -/
theorem tendsto_spreadabilityLowerBound_zero (r : TargetCellRates) :
    Tendsto (spreadabilityLowerBound r) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun v₀ ↦ spreadabilityLowerBound r v₀) := by
    simp only [spreadabilityLowerBound_def]
    exact continuous_const.mul continuous_id
  simpa using (hc.continuousAt (x := 0)).tendsto

/-- First viral-load critical point when the virus spreads: there is a first positive time
`t_check > 0` where `p I(t_check) - c V(t_check) = 0`, with `p I - c V < 0` on `[0, t_check)` and
strictly supercritical target-cell count `U_c < U(t_check)`. -/
private theorem exists_first_virusLoad_crit_of_spreads {r : TargetCellRates} {u₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r (mkState u₀ 0 v₀) x) (hsp : Spreads x) :
    ∃ t_check > 0, r.p * x t_check 1 - r.c * x t_check 2 = 0 ∧
      (∀ s ∈ Ico 0 t_check, r.p * x s 1 - r.c * x s 2 < 0) ∧
      criticalTargetCells r < x t_check 0 := by
  let x₀ := mkState u₀ 0 v₀
  have hx₀ : x₀ ∈ activeStateSetX := mem_activeStateSetX_iff.mpr ⟨hu₀, le_rfl, hv₀⟩
  obtain ⟨t_sp, ht_sp_pos, ht_sp_deriv⟩ := spreads_iff.mp hsp
  rw [hx.deriv_virusLoad ht_sp_pos] at ht_sp_deriv
  have hg0 : r.p * x 0 1 - r.c * x 0 2 < 0 := by
    rw [hx.apply_zero]; simpa [x₀] using neg_neg_of_pos (mul_pos r.c_pos hv₀)
  obtain ⟨t_check, ht_check_pos, _, hcrit, hneg_before⟩ :=
    exists_first_zero_of_neg_of_nonneg (continuousOn_virusLoad_vel hx) hg0 ht_sp_pos.le
      ht_sp_deriv.le
  refine ⟨t_check, ht_check_pos, hcrit, hneg_before, ?_⟩
  by_contra hle; push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have hd_neg : r.p * r.beta * (x t_check 0 - criticalTargetCells r) * x t_check 2 < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos r.p_pos r.beta_pos) (sub_neg.mpr hlt))
        (hx.virusLoad_pos hx₀ ht_check_pos.le)
    exact false_of_hasDerivAt_neg_of_neg_Ico ht_check_pos hcrit hneg_before
      (hx.hasDerivAt_virusLoad_vel_of_crit ht_check_pos hcrit) hd_neg
  · obtain ⟨hi_z, _, hd_acc, hacc_neg⟩ :=
      hx.degenerate_inflection_virusLoad ht_check_pos heq hcrit
    obtain ⟨δ, hδ, hacc_lt⟩ := eventually_lt_right_of_hasDerivAt_neg hd_acc
      (hacc_neg (hx.virusLoad_pos hx₀ ht_check_pos.le))
    have hacc_at : r.p * (r.beta * x t_check 0 * x t_check 2 - r.delta * x t_check 1) -
        r.c * (r.p * x t_check 1 - r.c * x t_check 2) = 0 := by rw [hi_z, hcrit]; ring
    have hg_anti : StrictAntiOn (fun s ↦ r.p * x s 1 - r.c * x s 2)
        (Icc t_check (t_check + δ / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc t_check (t_check + δ / 2))
        ((continuousOn_virusLoad_vel hx).mono (fun _ hs ↦ ht_check_pos.le.trans hs.1))
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hx.hasDerivAt_virusLoad_vel (ht_check_pos.trans hs.1)).deriv]
      linarith [hacc_lt s ⟨hs.1, by linarith [hs.2]⟩, hacc_at]
    have hinit : ∀ s ∈ Ioo t_check (t_check + δ / 2), r.p * x s 1 - r.c * x s 2 < 0 :=
      fun s hs ↦ by linarith [hg_anti ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self hs) hs.1, hcrit]
    have hafter := virusLoad_vel_neg_after_of_targetCells_le_critical hx₀ hx ht_check_pos.le
      heq.le (half_pos hδ) hinit
    rcases lt_trichotomy t_sp t_check with hlt_sp | rfl | hgt_sp
    · linarith [hneg_before t_sp ⟨ht_sp_pos.le, hlt_sp⟩, ht_sp_deriv]
    · linarith [hcrit, ht_sp_deriv]
    · linarith [hafter t_sp hgt_sp, ht_sp_deriv]

/-- Explicit necessary reproduction-number threshold for viral spreadability: if the virus spreads
from `x₀ = mkState u₀ 0 v₀` (`u₀ > 0`, `v₀ > 0`), then
`1 + spreadabilityLowerBound r v₀ < basicReprodNumber r u₀` and `U_c < u₀`. -/
theorem spreads_reprodNumber_gt_one_add (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r (mkState u₀ 0 v₀) x) (hsp : Spreads x) :
    1 + spreadabilityLowerBound r v₀ < basicReprodNumber r u₀ ∧
      criticalTargetCells r < u₀ := by
  let x₀ := mkState u₀ 0 v₀
  have hx₀ : x₀ ∈ activeStateSetX := mem_activeStateSetX_iff.mpr ⟨hu₀, le_rfl, hv₀⟩
  have hx₀X : x₀ ∈ stateSetX := activeStateSetX_subset_stateSetX hx₀
  obtain ⟨t_check, ht_check_pos, hcrit, _, hu_check⟩ :=
    exists_first_virusLoad_crit_of_spreads hu₀ hv₀ hx hsp
  let W : ℝ → ℝ := fun s ↦ x s 1 + (r.delta / r.p) * x s 2
  have hW_cont : ContinuousOn W (Icc 0 t_check) :=
    (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).add
      (continuousOn_const.mul
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn))).mono
      Icc_subset_Ici_self
  have hW_mono : StrictMonoOn W (Icc 0 t_check) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t_check) hW_cont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hc := hx.hasDerivAt_coords hs.1
    have hdW : HasDerivAt W (r.beta * (x s 0 - criticalTargetCells r) * x s 2) s := by
      convert hc.2.1.fun_add (hc.2.2.const_mul (r.delta / r.p)) using 1
      rw [criticalTargetCells_def]; field_simp [r.p_pos.ne', r.beta_pos.ne']; ring
    rw [hdW.deriv]
    have hus : criticalTargetCells r < x s 0 :=
      hu_check.trans (hx.strictAnti_targetCells hx₀ hs.1.le ht_check_pos.le hs.2)
    exact mul_pos (mul_pos r.beta_pos (sub_pos.mpr hus)) (hx.virusLoad_pos hx₀ hs.1.le)
  have hW_lt : W 0 < W t_check :=
    hW_mono ⟨le_rfl, ht_check_pos.le⟩ ⟨ht_check_pos.le, le_rfl⟩ ht_check_pos
  have hW0 : W 0 = (r.delta / r.p) * v₀ := by simp [W, hx.apply_zero]
  have hv_eq : x t_check 2 = (r.p / r.c) * x t_check 1 := by
    have hp_eq : r.p * x t_check 1 = r.c * x t_check 2 := sub_eq_zero.mp hcrit
    field_simp [r.c_pos.ne']; linarith
  have hWt : W t_check = ((r.c + r.delta) / r.c) * x t_check 1 := by
    dsimp [W]; rw [hv_eq]; field_simp [r.p_pos.ne', r.c_pos.ne']
  rw [hW0, hWt] at hW_lt
  have hcd_pos : 0 < r.c + r.delta := add_pos r.c_pos r.delta_pos
  have hi_gt : criticalTargetCells r * spreadabilityLowerBound r v₀ < x t_check 1 := by
    have hmul := mul_lt_mul_of_pos_left hW_lt (div_pos r.c_pos hcd_pos)
    have hleft : (r.c / (r.c + r.delta)) * ((r.delta / r.p) * v₀) =
        criticalTargetCells r * spreadabilityLowerBound r v₀ := by
      rw [criticalTargetCells_def, spreadabilityLowerBound_def]
      field_simp [r.p_pos.ne', r.beta_pos.ne', hcd_pos.ne']
    have hright : (r.c / (r.c + r.delta)) * (((r.c + r.delta) / r.c) * x t_check 1) =
        x t_check 1 := by field_simp [r.c_pos.ne', hcd_pos.ne']
    rwa [hleft, hright] at hmul
  have hbd : x t_check 0 + x t_check 1 ≤ u₀ := by
    simpa [x₀] using (hx.bounds hx₀X ht_check_pos.le).1
  have hR₀_gt : 1 + spreadabilityLowerBound r v₀ < basicReprodNumber r u₀ := by
    rw [basicReprodNumber_def, reprodNumber_eq_div_criticalTargetCells,
      lt_div_iff₀ (criticalTargetCells_pos r)]
    nlinarith [hu_check, hi_gt, hbd]
  exact ⟨hR₀_gt, (one_lt_reprodNumber_iff r u₀).mpr
    (by rw [← basicReprodNumber_def]; linarith [spreadabilityLowerBound_pos r hv₀])⟩

/-- Non-necessity of `R₀ < 1` for viral clearance: for every parameter set `r` and initial viral
load `v₀ > 0`, there exists `u₀` with `1 < R₀` whose untreated infection trajectory is cleared. -/
theorem exists_one_lt_basicReprodNumber_and_cleared (r : TargetCellRates) {v₀ : ℝ}
    (hv₀ : 0 < v₀) :
    ∃ u₀ : ℝ, 1 < basicReprodNumber r u₀ ∧
      Cleared (untreatedSol r (mkState u₀ 0 v₀)) := by
  let α : ℝ := spreadabilityLowerBound r v₀
  have hα_pos : 0 < α := spreadabilityLowerBound_pos r hv₀
  let u₀ : ℝ := criticalTargetCells r * (1 + α / 2)
  have hUc_pos : 0 < criticalTargetCells r := criticalTargetCells_pos r
  have hu₀_pos : 0 < u₀ := mul_pos hUc_pos (by linarith)
  have hR₀_eq : basicReprodNumber r u₀ = 1 + α / 2 := by
    rw [basicReprodNumber_def, reprodNumber_eq_div_criticalTargetCells]
    dsimp [u₀]; field_simp [hUc_pos.ne']
  refine ⟨u₀, by linarith [hR₀_eq, hα_pos], ?_⟩
  rw [cleared_def]
  intro hsp
  have hx₀ : mkState u₀ 0 v₀ ∈ stateSetX := mem_stateSetX_iff.mpr ⟨hu₀_pos.le, le_rfl, hv₀.le⟩
  linarith [hR₀_eq, (spreads_reprodNumber_gt_one_add r hu₀_pos hv₀
    (untreatedSol_spec r hx₀).1 hsp).1]

/-- Crossing time to `U_c`: if `x₀ ∈ activeStateSetX` and `U(a) > U_c` at `a ≥ 0`, then there is a
time `t_c > a` with `U(t_c) = U_c`. -/
private theorem exists_critical_crossing_after {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {a : ℝ} (ha : 0 ≤ a) (hua : criticalTargetCells r < x a 0) :
    ∃ t_c > a, x t_c 0 = criticalTargetCells r := by
  obtain ⟨u_inf, hu_inf, _, hlim⟩ := hx.exists_tendsto_stableEquilSet hx₀
  have hu0_lim : Tendsto (fun t ↦ x t 0) atTop (𝓝 u_inf) := by
    simpa [Function.comp_def, mkState_apply_zero] using
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.tendsto _).comp hlim
  obtain ⟨T, hT_lt, hT_ge⟩ :=
    ((hu0_lim.eventually (Iio_mem_nhds hu_inf.2)).and (eventually_ge_atTop a)).exists
  have h0_cont : ContinuousOn (fun s ↦ x s 0) (Icc a T) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).mono
      (fun _ hs ↦ ha.trans hs.1)
  obtain ⟨t_c, ht_c_mem, ht_c_eq⟩ := intermediate_value_Icc' hT_ge h0_cont ⟨hT_lt.le, hua.le⟩
  exact ⟨t_c, lt_of_le_of_ne ht_c_mem.1 fun heq ↦ by
    dsimp only at ht_c_eq; linarith [heq ▸ ht_c_eq], ht_c_eq⟩

/-- Explicit sufficient condition for viral spreadability via the conserved first integral:
whenever `U_c < u₀`, `0 < v₀`, and `(c / p) v₀ < u₀ - U_c - U_c log (u₀ / U_c)`, the virus
spreads along any untreated trajectory from `mkState u₀ 0 v₀`. -/
theorem spreads_of_virusLoad_lt_excessTargetCells (r : TargetCellRates) {u₀ v₀ : ℝ}
    (huc : criticalTargetCells r < u₀) (hv₀ : 0 < v₀)
    (hlt : (r.c / r.p) * v₀ <
      u₀ - criticalTargetCells r -
        criticalTargetCells r * Real.log (u₀ / criticalTargetCells r))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r (mkState u₀ 0 v₀) x) :
    Spreads x := by
  by_contra hnot
  have hcl : Cleared x := hnot
  have hUc_pos : 0 < criticalTargetCells r := criticalTargetCells_pos r
  have hu₀ : 0 < u₀ := hUc_pos.trans huc
  let x₀ := mkState u₀ 0 v₀
  have hx₀ : x₀ ∈ activeStateSetX := mem_activeStateSetX_iff.mpr ⟨hu₀, le_rfl, hv₀⟩
  obtain ⟨t_c, ht_c_pos, ht_c_eq⟩ := exists_critical_crossing_after hx₀ hx le_rfl
    (by simpa [x₀, hx.apply_zero] using huc)
  have hv_anti : AntitoneOn (fun s ↦ x s 2) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn)
      (f' := fun s ↦ r.p * x s 1 - r.c * x s 2)
      (fun s hs ↦ ((hx.hasDerivAt_coords (by simpa [interior_Ici] using hs)).2.2).hasDerivWithinAt)
      fun s hs ↦ by
        rw [interior_Ici] at hs; rw [← hx.deriv_virusLoad hs]; exact cleared_iff.mp hcl s hs
  have hvc_le : x t_c 2 ≤ v₀ := by
    simpa [x₀, hx.apply_zero] using hv_anti le_rfl ht_c_pos.le ht_c_pos.le
  have hic_le : x t_c 1 ≤ (r.c / r.p) * v₀ := by
    have hd_np : r.p * x t_c 1 - r.c * x t_c 2 ≤ 0 := by
      rw [← hx.deriv_virusLoad ht_c_pos]; exact cleared_iff.mp hcl t_c ht_c_pos
    have hic_v : x t_c 1 ≤ (r.c / r.p) * x t_c 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ r.p_pos]; linarith
    exact hic_v.trans (mul_le_mul_of_nonneg_left hvc_le (div_pos r.c_pos r.p_pos).le)
  have hfi := hx.firstIntegral_eq (by simpa [x₀] using hu₀) ht_c_pos.le
  simp only [mkState_apply_zero, mkState_apply_one, mkState_apply_two, add_zero] at hfi
  rw [ht_c_eq] at hfi
  have hv_diff_np : (r.delta / r.p) * (x t_c 2 - v₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_pos r.delta_pos r.p_pos).le (sub_nonpos.mpr hvc_le)
  rw [Real.log_div hu₀.ne' hUc_pos.ne'] at hlt
  linarith [hfi, hic_le, hv_diff_np, hlt]

/-! ### Three-State Virus Behavior from Infection (`Theorem \ref{theo:key0}`) -/

/-- Positivity of `p I - c V` across `(t_check_V, t_c]` between the viral-load local minimum and
the critical target-cell crossing. -/
private theorem virusLoad_vel_pos_on_Ioc_check_crit {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {t_check t_c : ℝ} (ht_check_pos : 0 < t_check) (ht_lt : t_check < t_c)
    (hcrit : r.p * x t_check 1 - r.c * x t_check 2 = 0)
    (hu_check : criticalTargetCells r < x t_check 0)
    (hu_c : x t_c 0 = criticalTargetCells r) :
    ∀ t ∈ Ioc t_check t_c, 0 < r.p * x t 1 - r.c * x t 2 := by
  have hd_check_pos : 0 < r.p * r.beta * (x t_check 0 - criticalTargetCells r) * x t_check 2 :=
    mul_pos (mul_pos (mul_pos r.p_pos r.beta_pos) (sub_pos.mpr hu_check))
      (hx.virusLoad_pos hx₀ ht_check_pos.le)
  intro T hT
  by_contra hle; push Not at hle
  obtain ⟨a', ha'_ioo, ha'_gt_zero⟩ := exists_Ioo_gt_of_hasDerivAt_pos hT.1
    (hx.hasDerivAt_virusLoad_vel_of_crit ht_check_pos hcrit) hd_check_pos
  rw [hcrit] at ha'_gt_zero
  obtain ⟨s, ha'_lt_s, hs_le_T, hgs, hpos_before⟩ := exists_first_zero_of_pos_of_nonpos
    ((continuousOn_virusLoad_vel hx).mono (Ici_subset_Ici.mpr (ht_check_pos.le.trans ha'_ioo.1.le)))
    ha'_gt_zero ha'_ioo.2.le hle
  have hs_pos : 0 < s := ht_check_pos.trans (ha'_ioo.1.trans ha'_lt_s)
  rcases (hs_le_T.trans hT.2).lt_or_eq with hs_lt_c | rfl
  · have hus : criticalTargetCells r < x s 0 := by
      rw [← hu_c]
      exact hx.strictAnti_targetCells hx₀ hs_pos.le (ht_check_pos.trans ht_lt).le hs_lt_c
    have hds_pos : 0 < r.p * r.beta * (x s 0 - criticalTargetCells r) * x s 2 :=
      mul_pos (mul_pos (mul_pos r.p_pos r.beta_pos) (sub_pos.mpr hus))
        (hx.virusLoad_pos hx₀ hs_pos.le)
    exact false_of_hasDerivAt_pos_of_pos_Ico ha'_lt_s hgs hpos_before
      (hx.hasDerivAt_virusLoad_vel_of_crit hs_pos hgs) hds_pos
  · obtain ⟨hi_z, _, hd_acc, hacc_neg⟩ := hx.degenerate_inflection_virusLoad hs_pos hu_c hgs
    obtain ⟨η, hη, hacc_gt⟩ := eventually_gt_left_of_hasDerivAt_neg hd_acc
      (hacc_neg (hx.virusLoad_pos hx₀ hs_pos.le))
    have hacc_at : r.p * (r.beta * x s 0 * x s 2 - r.delta * x s 1) -
        r.c * (r.p * x s 1 - r.c * x s 2) = 0 := by rw [hi_z, hgs]; ring
    let b : ℝ := max a' (s - η / 2)
    have hb_mem : b ∈ Ico a' s := ⟨le_max_left _ _, max_lt ha'_lt_s (by linarith)⟩
    have hb_pos : 0 < b := (ht_check_pos.trans ha'_ioo.1).trans_le hb_mem.1
    have hg_mono : StrictMonoOn (fun τ ↦ r.p * x τ 1 - r.c * x τ 2) (Icc b s) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc b s)
        ((continuousOn_virusLoad_vel hx).mono (fun _ hτ ↦ hb_pos.le.trans hτ.1)) fun τ hτ ↦ ?_
      rw [interior_Icc] at hτ
      rw [(hx.hasDerivAt_virusLoad_vel (hb_pos.trans hτ.1)).deriv]
      linarith [hacc_gt τ ⟨by linarith [le_max_right a' (s - η / 2), hτ.1], hτ.2⟩, hacc_at]
    linarith [hpos_before b hb_mem,
      hg_mono ⟨le_rfl, hb_mem.2.le⟩ ⟨hb_mem.2.le, le_rfl⟩ hb_mem.2, hgs]

/-- Existence of a local maximum `t_hat_I ∈ (t_check_V, t_c)` of the infected-cell population
`I(t) = x t 1`. -/
private theorem exists_infectedCells_localMax_Ioo {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {t_check t_c : ℝ} (ht_check_pos : 0 < t_check) (ht_lt : t_check < t_c)
    (hcrit : r.p * x t_check 1 - r.c * x t_check 2 = 0)
    (hu_check : criticalTargetCells r < x t_check 0)
    (hu_c : x t_c 0 = criticalTargetCells r)
    (hvel_c : 0 < r.p * x t_c 1 - r.c * x t_c 2) :
    ∃ t_hat_I ∈ Ioo t_check t_c, IsLocalMax (fun t ↦ x t 1) t_hat_I := by
  have hI_cont : ContinuousOn (fun t ↦ x t 1) (Icc t_check t_c) :=
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).mono
      (fun _ hs ↦ ht_check_pos.le.trans hs.1)
  obtain ⟨t_hat_I, ht_mem, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_lt.le) hI_cont
  have hne_left : t_hat_I ≠ t_check := fun heq ↦ by
    have hrhs_pos : 0 < r.p * r.beta * (x t_check 0 - criticalTargetCells r) * x t_check 2 :=
      mul_pos (mul_pos (mul_pos r.p_pos r.beta_pos) (sub_pos.mpr hu_check))
        (hx.virusLoad_pos hx₀ ht_check_pos.le)
    have hdI_pos : 0 < r.beta * x t_check 0 * x t_check 2 - r.delta * x t_check 1 :=
      pos_of_mul_pos_right
        (hrhs_pos.trans_eq (p_mul_infected_vel_of_crit r (u := x t_check 0) hcrit).symm)
        r.p_pos.le
    obtain ⟨s, hs_ioo, hs_gt⟩ := exists_Ioo_gt_of_hasDerivAt_pos ht_lt
      (hx.hasDerivAt_coords ht_check_pos).2.1 hdI_pos
    have hs_le : x s 1 ≤ x t_check 1 := heq ▸ hmax (Ioo_subset_Icc_self hs_ioo)
    linarith
  have hne_right : t_hat_I ≠ t_c := fun heq ↦ by
    have ht_c_pos : 0 < t_c := ht_check_pos.trans ht_lt
    have hp_mul : r.p * (r.beta * x t_c 0 * x t_c 2 - r.delta * x t_c 1) =
        -(r.delta * (r.p * x t_c 1 - r.c * x t_c 2)) := by
      rw [hu_c, criticalTargetCells_def]; field_simp [r.p_pos.ne', r.beta_pos.ne']; ring
    have hmul_neg : r.p * (r.beta * x t_c 0 * x t_c 2 - r.delta * x t_c 1) < 0 :=
      hp_mul.symm ▸ neg_neg_of_pos (mul_pos r.delta_pos hvel_c)
    have hdI_neg : r.beta * x t_c 0 * x t_c 2 - r.delta * x t_c 1 < 0 := by nlinarith [r.p_pos]
    obtain ⟨s, hs_ioo, hs_gt⟩ := exists_Ioo_gt_of_hasDerivAt_neg ht_lt
      (hx.hasDerivAt_coords ht_c_pos).2.1 hdI_neg
    have hs_le : x s 1 ≤ x t_c 1 := heq ▸ hmax (Ioo_subset_Icc_self hs_ioo)
    linarith
  have ht_ioo : t_hat_I ∈ Ioo t_check t_c :=
    ⟨lt_of_le_of_ne ht_mem.1 hne_left.symm, lt_of_le_of_ne ht_mem.2 hne_right⟩
  exact ⟨t_hat_I, ht_ioo, hmax.isLocalMax (Icc_mem_nhds ht_ioo.1 ht_ioo.2)⟩

/-- Three-state virus behavior from infection: if `0 < u₀`, `0 < v₀`, and the virus spreads along
an untreated trajectory `x` starting from `mkState u₀ 0 v₀`, then there exist `α₀ > 0` with
`1 + α₀ < R₀` (and `U_c < u₀`) and strictly ordered positive times
`0 < t_check_V < t_hat_I < t_c < t_hat_V` where `V` attains a local minimum at `t_check_V`, `I`
attains a local maximum at `t_hat_I`, `U` crosses `U_c` at `t_c`, `V` attains a local maximum at
`t_hat_V`, `deriv V < 0` on `(0, t_check_V)`, `0 < deriv V` on `(t_check_V, t_hat_V)`, and
`deriv V < 0` for all `t > t_hat_V`. -/
theorem virus_behavior_from_infection (r : TargetCellRates) {u₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r (mkState u₀ 0 v₀) x) (hsp : Spreads x) :
    ∃ α₀ > 0, 1 + α₀ < basicReprodNumber r u₀ ∧ criticalTargetCells r < u₀ ∧
      ∃ t_check_V t_hat_I t_c t_hat_V : ℝ,
        0 < t_check_V ∧ t_check_V < t_hat_I ∧ t_hat_I < t_c ∧ t_c < t_hat_V ∧
        IsLocalMin (fun t ↦ x t 2) t_check_V ∧
        IsLocalMax (fun t ↦ x t 1) t_hat_I ∧
        x t_c 0 = criticalTargetCells r ∧
        IsLocalMax (fun t ↦ x t 2) t_hat_V ∧
        (∀ t ∈ Ioo 0 t_check_V, deriv (fun s ↦ x s 2) t < 0) ∧
        (∀ t ∈ Ioo t_check_V t_hat_V, 0 < deriv (fun s ↦ x s 2) t) ∧
        (∀ t > t_hat_V, deriv (fun s ↦ x s 2) t < 0) := by
  let x₀ := mkState u₀ 0 v₀
  have hx₀ : x₀ ∈ activeStateSetX := mem_activeStateSetX_iff.mpr ⟨hu₀, le_rfl, hv₀⟩
  have hx₀X : x₀ ∈ stateSetX := activeStateSetX_subset_stateSetX hx₀
  obtain ⟨hR₀_gt, hu₀_gt⟩ := spreads_reprodNumber_gt_one_add r hu₀ hv₀ hx hsp
  have hα_pos : 0 < spreadabilityLowerBound r v₀ / 2 :=
    half_pos (spreadabilityLowerBound_pos r hv₀)
  refine ⟨spreadabilityLowerBound r v₀ / 2, hα_pos, by linarith, hu₀_gt, ?_⟩
  obtain ⟨t_check_V, ht_check_pos, hcrit_check, hneg_before, hu_check⟩ :=
    exists_first_virusLoad_crit_of_spreads hu₀ hv₀ hx hsp
  obtain ⟨t_c, ht_check_lt_c, hu_c⟩ :=
    exists_critical_crossing_after hx₀ hx ht_check_pos.le hu_check
  have ht_c_pos : 0 < t_c := ht_check_pos.trans ht_check_lt_c
  have hpos_ioc := virusLoad_vel_pos_on_Ioc_check_crit hx₀ hx ht_check_pos ht_check_lt_c
    hcrit_check hu_check hu_c
  have hvel_c : 0 < r.p * x t_c 1 - r.c * x t_c 2 := hpos_ioc t_c ⟨ht_check_lt_c, le_rfl⟩
  obtain ⟨t_hat_I, ht_I_ioo, hmax_I⟩ := exists_infectedCells_localMax_Ioo hx₀ hx ht_check_pos
    ht_check_lt_c hcrit_check hu_check hu_c hvel_c
  have hex_nonpos_after_c : ∃ T ≥ t_c, r.p * x T 1 - r.c * x T 2 ≤ 0 := by
    by_contra hall; push Not at hall
    have hv_mono : MonotoneOn (fun s ↦ x s 2) (Ici t_c) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t_c)
        (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).mono
          (Ici_subset_Ici.mpr ht_c_pos.le))
        (f' := fun s ↦ r.p * x s 1 - r.c * x s 2)
        (fun s hs ↦ ((hx.hasDerivAt_coords
          (ht_c_pos.trans (by simpa [interior_Ici] using hs))).2.2).hasDerivWithinAt)
        fun s hs ↦ (hall s (interior_subset hs)).le
    have hvc_le_zero : x t_c 2 ≤ 0 := ge_of_tendsto (hx.tendsto_virusLoad_zero hx₀X)
      (eventually_atTop.mpr ⟨t_c, fun t ht ↦ hv_mono le_rfl ht ht⟩)
    linarith [hx.virusLoad_pos hx₀ ht_c_pos.le, hvc_le_zero]
  obtain ⟨T_np, hT_np_ge, hT_np_le⟩ := hex_nonpos_after_c
  obtain ⟨t_hat_V, ht_c_lt_hat, _, hcrit_hat, hpos_c_hat⟩ := exists_first_zero_of_pos_of_nonpos
    ((continuousOn_virusLoad_vel hx).mono (Ici_subset_Ici.mpr ht_c_pos.le))
    hvel_c hT_np_ge hT_np_le
  have ht_hat_pos : 0 < t_hat_V := ht_c_pos.trans ht_c_lt_hat
  have ht_check_lt_hat : t_check_V < t_hat_V := ht_check_lt_c.trans ht_c_lt_hat
  have hu_hat_lt : x t_hat_V 0 < criticalTargetCells r := by
    rw [← hu_c]; exact hx.strictAnti_targetCells hx₀ ht_c_pos.le ht_hat_pos.le ht_c_lt_hat
  have hd_hat_neg : r.p * r.beta * (x t_hat_V 0 - criticalTargetCells r) * x t_hat_V 2 < 0 :=
    mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos r.p_pos r.beta_pos) (sub_neg.mpr hu_hat_lt))
      (hx.virusLoad_pos hx₀ ht_hat_pos.le)
  obtain ⟨η, hη, hneg_init_hat⟩ := eventually_lt_right_of_hasDerivAt_neg
    (hx.hasDerivAt_virusLoad_vel_of_crit ht_hat_pos hcrit_hat) hd_hat_neg
  have hneg_after_hat : ∀ t > t_hat_V, r.p * x t 1 - r.c * x t 2 < 0 :=
    virusLoad_vel_neg_after_of_targetCells_le_critical hx₀ hx ht_hat_pos.le hu_hat_lt.le hη
      fun s hs ↦ by linarith [hneg_init_hat s hs, hcrit_hat]
  have hderiv_neg_initial : ∀ t ∈ Ioo 0 t_check_V, deriv (fun s ↦ x s 2) t < 0 := fun t ht ↦ by
    rw [hx.deriv_virusLoad ht.1]; exact hneg_before t ⟨ht.1.le, ht.2⟩
  have hderiv_pos_mid : ∀ t ∈ Ioo t_check_V t_hat_V, 0 < deriv (fun s ↦ x s 2) t := fun t ht ↦ by
    rw [hx.deriv_virusLoad (ht_check_pos.trans ht.1)]
    rcases le_or_gt t t_c with hle_c | hgt_c
    · exact hpos_ioc t ⟨ht.1, hle_c⟩
    · exact hpos_c_hat t ⟨hgt_c.le, ht.2⟩
  have hderiv_neg_tail : ∀ t > t_hat_V, deriv (fun s ↦ x s 2) t < 0 := fun t ht ↦ by
    rw [hx.deriv_virusLoad (ht_hat_pos.trans ht)]; exact hneg_after_hat t ht
  have hV_cont : ContinuousOn (fun s ↦ x s 2) (Ici 0) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn
  have hV_anti_init : StrictAntiOn (fun s ↦ x s 2) (Icc 0 t_check_V) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 t_check_V) (hV_cont.mono Icc_subset_Ici_self)
      fun s hs ↦ hderiv_neg_initial s (by simpa [interior_Icc] using hs)
  have hV_mono_mid : StrictMonoOn (fun s ↦ x s 2) (Icc t_check_V t_hat_V) :=
    strictMonoOn_of_deriv_pos (convex_Icc t_check_V t_hat_V)
      (hV_cont.mono (fun _ hs ↦ ht_check_pos.le.trans hs.1))
      fun s hs ↦ hderiv_pos_mid s (by simpa [interior_Icc] using hs)
  have hV_anti_tail : StrictAntiOn (fun s ↦ x s 2) (Icc t_hat_V (t_hat_V + 1)) :=
    strictAntiOn_of_deriv_neg (convex_Icc t_hat_V (t_hat_V + 1))
      (hV_cont.mono (fun _ hs ↦ ht_hat_pos.le.trans hs.1)) fun s hs ↦ by
        rw [interior_Icc] at hs; exact hderiv_neg_tail s hs.1
  have hmin_V : IsLocalMin (fun t ↦ x t 2) t_check_V :=
    IsMinOn.isLocalMin (s := Icc 0 t_hat_V) (fun s hs ↦ by
      rcases le_total s t_check_V with hle | hge
      · exact hV_anti_init.antitoneOn ⟨hs.1, hle⟩ ⟨ht_check_pos.le, le_rfl⟩ hle
      · exact hV_mono_mid.monotoneOn ⟨le_rfl, ht_check_lt_hat.le⟩ ⟨hge, hs.2⟩ hge)
      (Icc_mem_nhds ht_check_pos ht_check_lt_hat)
  have hmax_V : IsLocalMax (fun t ↦ x t 2) t_hat_V :=
    IsMaxOn.isLocalMax (s := Icc t_check_V (t_hat_V + 1)) (fun s hs ↦ by
      rcases le_total s t_hat_V with hle | hge
      · exact hV_mono_mid.monotoneOn ⟨hs.1, hle⟩ ⟨ht_check_lt_hat.le, le_rfl⟩ hle
      · exact hV_anti_tail.antitoneOn ⟨le_rfl, (lt_add_one t_hat_V).le⟩ ⟨hge, hs.2⟩ hge)
      (Icc_mem_nhds ht_check_lt_hat (lt_add_one t_hat_V))
  exact ⟨t_check_V, t_hat_I, t_c, t_hat_V, ht_check_pos, ht_I_ioo.1, ht_I_ioo.2, ht_c_lt_hat,
    hmin_V, hmax_I, hu_c, hmax_V, hderiv_neg_initial, hderiv_pos_mid, hderiv_neg_tail⟩

end Papers.arxiv_2012_15585
