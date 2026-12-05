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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set-Level Equilibrium Stability, Critical-Point Stability, and Minimality

Completes the dynamical stability and minimality analysis of Section 3.1
(`\label{sec:equilset}`, `Theorem \ref{theo:AS}`, `ms.tex` lines 376–394) of
Abuin–Anderson–Ferramosca–Hernandez-Vargas–Gonzalez (`arXiv:2012.15585v1`) under standard Lean
axioms on `EuclideanSpace ℝ (Fin 3)`:

1. Pointwise Lyapunov stability of the critical boundary equilibrium
   `mkState (criticalTargetCells r) 0 0 ∈ unstableEquilSet r` on `stateSetX` via the nonnegative
   conserved Lyapunov function `u - U_c - U_c log (u / U_c) + I + (δ / p) V`.
2. Set-level Lyapunov stability of `stableEquilSet r` on `stateSetX` (`Metric.infDist` uniform
   stability across `[0, U_c) × {0} × {0}`).
3. Set-level Lyapunov instability of `unstableEquilSet r`: a uniform distance lower bound
   `ε > 0` achieved along trajectories starting arbitrarily close to `unstableEquilSet r` in
   `activeStateSetX`.
4. Pointwise-limit minimality of `stableEquilSet r` over `stateSetX \ equilSet`.
5. Analysis of the punctured subset `puncturedStableEquilSet r := stableEquilSet r \ {0}`:
   strict inclusion, pointwise attraction of all of `activeStateSetX`, exact equality
   `Metric.infDist · (puncturedStableEquilSet r) = Metric.infDist · (stableEquilSet r)` (hence
   identical set-level stability and `infDist` attraction even on `stateSetX \ equilSet`), and
   nonexistence of an open `stateSetX`-neighborhood of attraction for `stableEquilSet r`.

## Main declarations

* `Papers.arxiv_2012_15585.lyapunovStable_criticalTargetCells`: pointwise Lyapunov stability
  of `(U_c, 0, 0) ∈ unstableEquilSet r` on `stateSetX`.
* `Papers.arxiv_2012_15585.lyapunovStable_set_stableEquilSet`: set-level Lyapunov stability of
  `stableEquilSet r` on `stateSetX`.
* `Papers.arxiv_2012_15585.not_lyapunovStable_set_unstableEquilSet`: set-level Lyapunov
  instability of `unstableEquilSet r`.
* `Papers.arxiv_2012_15585.stableEquilSet_minimal_attractor_of_notMem_equilSet`: minimality of
  `stableEquilSet r` for pointwise attraction of `stateSetX \ equilSet`.
* `Papers.arxiv_2012_15585.puncturedStableEquilSet`,
  `Papers.arxiv_2012_15585.puncturedStableEquilSet_ssubset_stableEquilSet`,
  `Papers.arxiv_2012_15585.exists_tendsto_puncturedStableEquilSet_of_mem_activeStateSetX`,
  `Papers.arxiv_2012_15585.infDist_puncturedStableEquilSet_eq`,
  `Papers.arxiv_2012_15585.lyapunovStable_set_puncturedStableEquilSet`,
  `Papers.arxiv_2012_15585.tendsto_infDist_puncturedStableEquilSet_zero_of_notMem_equilSet`,
  `Papers.arxiv_2012_15585.not_uniformlyAttracting_stableEquilSet_in_stateSetX`: boundary and
  subset characterization for `Theorem \ref{theo:AS}`.

## Source correspondence

* `ms.tex` (`arXiv:2012.15585v1`, Section 3.1,
  `Theorem \ref{theo:AS}`):
  - Set-level Lyapunov stability of `\eqref{ec:setXs1}`: `lyapunovStable_set_stableEquilSet`.
  - Instability of `\eqref{ec:setXs2}`: `not_lyapunovStable_set_unstableEquilSet` (repaired for
    boundary point `(U_c, 0, 0)` in `lyapunovStable_criticalTargetCells`).
  - Minimality on `\mathbb{X} \setminus \mathcal{X}_s`:
    `stableEquilSet_minimal_attractor_of_notMem_equilSet`.

## Formalization Notes

* `ms.tex` lines 376–380 assert that `\mathcal{X}_s^2` (`unstableEquilSet r`) is unstable; the
  boundary equilibrium `(U_c, 0, 0) ∈ unstableEquilSet r` is in fact pointwise Lyapunov stable on
  `stateSetX` (`lyapunovStable_criticalTargetCells`), while `unstableEquilSet r` is set-level
  Lyapunov unstable (`not_lyapunovStable_set_unstableEquilSet`).
* `ms.tex` lines 383–384 and 393 assert that `\mathcal{X}_s^1` is the smallest asymptotically
  stable set with domain of attraction `\mathcal{X}` (`activeStateSetX`). On `activeStateSetX`,
  every trajectory converges pointwise into the strict subset
  `puncturedStableEquilSet r = stableEquilSet r \ {mkState 0 0 0}`
  (`exists_tendsto_puncturedStableEquilSet_of_mem_activeStateSetX`); moreover
  `Metric.infDist · (puncturedStableEquilSet r) = Metric.infDist · (stableEquilSet r)` everywhere
  (`infDist_puncturedStableEquilSet_eq`), giving `puncturedStableEquilSet r` identical set-level
  stability and `infDist` attraction even on `stateSetX \ equilSet`, and `stableEquilSet r`
  admits no uniform `stateSetX`-neighborhood of attraction
  (`not_uniformlyAttracting_stableEquilSet_in_stateSetX`).
-/

public section

open Filter Metric Real Set
open scoped Topology

namespace Papers.arxiv_2012_15585

/-! ### Private Lyapunov Function and Coordinate Helpers -/

private noncomputable def lyapPhi (r : TargetCellRates) (u : ℝ) : ℝ :=
  u - criticalTargetCells r * Real.log u

private theorem continuousOn_lyapPhi (r : TargetCellRates) : ContinuousOn (lyapPhi r) (Ioi 0) :=
  continuousOn_id.sub (continuousOn_const.mul (Real.continuousOn_log.mono fun _ h ↦ h.ne'))

private theorem hasDerivAt_lyapPhi (r : TargetCellRates) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (lyapPhi r) (1 - criticalTargetCells r / u) u := by
  have h : HasDerivAt (fun s : ℝ ↦ s - criticalTargetCells r * Real.log s)
      (1 - criticalTargetCells r / u) u := by
    simpa [div_eq_mul_inv] using
      (hasDerivAt_id' u).fun_sub ((Real.hasDerivAt_log hu.ne').const_mul (criticalTargetCells r))
  exact h

private theorem strictAntiOn_lyapPhi (r : TargetCellRates) :
    StrictAntiOn (lyapPhi r) (Ioc 0 (criticalTargetCells r)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (criticalTargetCells r))
    ((continuousOn_lyapPhi r).mono Ioc_subset_Ioi_self) fun u hu ↦ ?_
  rw [interior_Ioc] at hu
  rw [(hasDerivAt_lyapPhi r hu.1).deriv]
  linarith [(one_lt_div hu.1).mpr hu.2]

private theorem strictMonoOn_lyapPhi (r : TargetCellRates) :
    StrictMonoOn (lyapPhi r) (Ici (criticalTargetCells r)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (criticalTargetCells r))
    ((continuousOn_lyapPhi r).mono (fun _ hu ↦ (criticalTargetCells_pos r).trans_le hu))
    fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have hu_pos : 0 < u := (criticalTargetCells_pos r).trans hu
  rw [(hasDerivAt_lyapPhi r hu_pos).deriv]
  linarith [(div_lt_one hu_pos).mpr hu]

private theorem lyapPhi_critical_le (r : TargetCellRates) {u : ℝ} (hu : 0 < u) :
    lyapPhi r (criticalTargetCells r) ≤ lyapPhi r u := by
  rcases le_or_gt u (criticalTargetCells r) with hle | hgt
  · exact (strictAntiOn_lyapPhi r).antitoneOn ⟨hu, hle⟩ ⟨criticalTargetCells_pos r, le_rfl⟩ hle
  · exact (strictMonoOn_lyapPhi r).monotoneOn le_rfl hgt.le hgt.le

private theorem coord_dist_lt {x y : EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (h : dist x y < δ) (k : Fin 3) : |x k - y k| < δ := by
  simpa [Real.dist_eq] using (PiLp.dist_apply_le x y k).trans_lt h

private theorem norm_sub_lt_of_coords_lt {x y : EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hε : 0 < ε)
    (h0 : |x 0 - y 0| < ε / 2) (h1 : |x 1 - y 1| < ε / 2) (h2 : |x 2 - y 2| < ε / 2) :
    dist x y < ε := by
  have hsq : ‖x - y‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    nlinarith [abs_lt.mp h0, abs_lt.mp h1, abs_lt.mp h2, sq_nonneg ε]
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

private theorem continuous_mkState_zero_zero : Continuous (fun u : ℝ ↦ mkState u 0 0) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / 2, half_pos hε, fun u' hu' ↦ ?_⟩
  rw [Real.dist_eq] at hu'
  exact norm_sub_lt_of_coords_lt hε (by simpa using hu') (by simp [hε]) (by simp [hε])

private theorem hasDerivWithinAt_infectPlusScaledVirus {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ x τ 1 + (r.delta / r.p) * x τ 2)
      (r.beta * (x t 0 - criticalTargetCells r) * x t 2) (Ici 0) t := by
  have hd := hx.hasDerivWithinAt_coords ht
  convert hd.2.1.add (hd.2.2.const_mul (r.delta / r.p)) using 1
  rw [criticalTargetCells_def]
  field_simp [r.p_pos.ne', r.beta_pos.ne']; ring

private theorem infectPlusScaledVirus_antitone {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ stateSetX)
    (hu_le : x₀ 0 ≤ criticalTargetCells r) :
    AntitoneOn (fun t ↦ untreatedSol r x₀ t 1 + (r.delta / r.p) * untreatedSol r x₀ t 2)
      (Ici 0) := by
  have hx := (untreatedSol_spec r hx₀).1
  have hcont : ContinuousOn
      (fun t ↦ untreatedSol r x₀ t 1 + (r.delta / r.p) * untreatedSol r x₀ t 2) (Ici 0) :=
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).add
      (continuousOn_const.mul
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn))
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (f' := fun s ↦ r.beta * (untreatedSol r x₀ s 0 - criticalTargetCells r) *
      untreatedSol r x₀ s 2)
    (fun s hs ↦ (hasDerivWithinAt_infectPlusScaledVirus hx (interior_subset hs)).mono
      interior_subset) fun s hs ↦ ?_
  rw [interior_Ici] at hs
  have hanti := hx.antitone_targetCells hx₀ le_rfl hs.le hs.le
  dsimp only at hanti; rw [hx.apply_zero] at hanti
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos r.beta_pos.le (sub_nonpos.mpr (hanti.trans hu_le)))
    (mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ hs.le)).2.2

/-! ### Critical Boundary Equilibrium Stability (`(U_c, 0, 0) ∈ unstableEquilSet r`) -/

/-- **Pointwise Lyapunov stability of `(criticalTargetCells r, 0, 0)`**: although
`mkState (criticalTargetCells r) 0 0 ∈ unstableEquilSet r`, it is Lyapunov stable relative to
trajectories starting in `stateSetX`. -/
theorem lyapunovStable_criticalTargetCells (r : TargetCellRates) :
    mkState (criticalTargetCells r) 0 0 ∈ unstableEquilSet r ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ stateSetX,
        dist x₀ (mkState (criticalTargetCells r) 0 0) < δ → ∀ t ≥ (0 : ℝ),
          dist (untreatedSol r x₀ t) (mkState (criticalTargetCells r) 0 0) < ε := by
  refine ⟨mem_unstableEquilSet_iff.mpr ⟨le_rfl, rfl, rfl⟩, fun ε hε ↦ ?_⟩
  set Uc := criticalTargetCells r
  have hUc_pos : 0 < Uc := criticalTargetCells_pos r
  let u_lo : ℝ := max (Uc / 2) (Uc - ε / 2)
  let u_hi : ℝ := Uc + ε / 2
  have hu_lo_pos : 0 < u_lo := lt_of_lt_of_le (half_pos hUc_pos) (le_max_left _ _)
  have hu_lo_lt : u_lo < Uc := max_lt (by linarith) (by linarith)
  have hu_hi_gt : Uc < u_hi := by dsimp [u_hi]; linarith
  have hφ_lo : 0 < lyapPhi r u_lo - lyapPhi r Uc :=
    sub_pos.mpr (strictAntiOn_lyapPhi r ⟨hu_lo_pos, hu_lo_lt.le⟩ ⟨hUc_pos, le_rfl⟩ hu_lo_lt)
  have hφ_hi : 0 < lyapPhi r u_hi - lyapPhi r Uc :=
    sub_pos.mpr (strictMonoOn_lyapPhi r le_rfl hu_hi_gt.le hu_hi_gt)
  have hdp : 0 < r.delta / r.p := div_pos r.delta_pos r.p_pos
  have hpd : 0 < r.p / r.delta := div_pos r.p_pos r.delta_pos
  let k : ℝ := 1 + r.delta / r.p + r.p / r.delta
  have hk_pos : 0 < k := add_pos (add_pos zero_lt_one hdp) hpd
  let η : ℝ := min (min (lyapPhi r u_lo - lyapPhi r Uc) (lyapPhi r u_hi - lyapPhi r Uc))
    (min (ε / 2) (ε / (2 * k)))
  have hη_pos : 0 < η :=
    lt_min (lt_min hφ_lo hφ_hi) (lt_min (half_pos hε) (div_pos hε (mul_pos zero_lt_two hk_pos)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_lyapPhi r).continuousAt (Ioi_mem_nhds hUc_pos)) (η / 2) (half_pos hη_pos)
  let δ : ℝ := min (min (Uc / 2) δ₁) (η / (2 * (1 + r.delta / r.p)))
  have h1dp_pos : 0 < 1 + r.delta / r.p := add_pos zero_lt_one hdp
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hUc_pos) hδ₁_pos) (div_pos hη_pos (mul_pos zero_lt_two h1dp_pos))
  refine ⟨δ, hδ_pos, fun x₀ hx₀ hdist t ht ↦ ?_⟩
  have hx := (untreatedSol_spec r hx₀).1
  let x := untreatedSol r x₀
  have hxt_nn := mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ ht)
  have hd0 := coord_dist_lt hdist 0
  have hd1 := coord_dist_lt hdist 1
  have hd2 := coord_dist_lt hdist 2
  rw [mkState_apply_zero] at hd0
  rw [mkState_apply_one, sub_zero, abs_of_nonneg (mem_stateSetX_iff.mp hx₀).2.1] at hd1
  rw [mkState_apply_two, sub_zero, abs_of_nonneg (mem_stateSetX_iff.mp hx₀).2.2] at hd2
  have hx₀0_pos : 0 < x₀ 0 := by
    have hδ_half : δ ≤ Uc / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [(abs_lt.mp hd0).1]
  have hφ0_lt : lyapPhi r (x₀ 0) - lyapPhi r Uc < η / 2 := by
    have hdist_u : dist (x₀ 0) Uc < δ₁ := by
      rw [Real.dist_eq]
      exact hd0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h := hδ₁ hdist_u
    rw [Real.dist_eq] at h
    exact (abs_lt.mp h).2
  have hW0_lt : x₀ 1 + (r.delta / r.p) * x₀ 2 < η / 2 := by
    have hδ_w : δ ≤ η / (2 * (1 + r.delta / r.p)) := min_le_right _ _
    have hprod : (1 + r.delta / r.p) * δ ≤ η / 2 := by
      calc (1 + r.delta / r.p) * δ ≤ (1 + r.delta / r.p) * (η / (2 * (1 + r.delta / r.p))) :=
            mul_le_mul_of_nonneg_left hδ_w h1dp_pos.le
        _ = η / 2 := by field_simp [h1dp_pos.ne']
    linarith [mul_lt_mul_of_pos_left hd2 hdp]
  have hfi := hx.firstIntegral_eq hx₀0_pos ht
  have hx0_1 : x 0 1 = x₀ 1 := congrArg (· 1) hx.apply_zero
  have hx0_2 : x 0 2 = x₀ 2 := congrArg (· 2) hx.apply_zero
  have hsum_lt :
      (lyapPhi r (x t 0) - lyapPhi r Uc) + (x t 1 + (r.delta / r.p) * x t 2) < η := by
    have heq : (lyapPhi r (x t 0) - lyapPhi r Uc) + (x t 1 + (r.delta / r.p) * x t 2) =
        (lyapPhi r (x₀ 0) - lyapPhi r Uc) + (x₀ 1 + (r.delta / r.p) * x₀ 2) := by
      change untreatedSol r x₀ t 0 - Uc * Real.log (untreatedSol r x₀ t 0) -
          (Uc - Uc * Real.log Uc) +
          (untreatedSol r x₀ t 1 + (r.delta / r.p) * untreatedSol r x₀ t 2) =
        x₀ 0 - Uc * Real.log (x₀ 0) - (Uc - Uc * Real.log Uc) +
          (x₀ 1 + (r.delta / r.p) * x₀ 2)
      linarith [hfi]
    linarith
  have hφt_nn : 0 ≤ lyapPhi r (x t 0) - lyapPhi r Uc :=
    sub_nonneg.mpr (lyapPhi_critical_le r (hx.targetCells_pos hx₀0_pos ht))
  have hWt_nn : 0 ≤ x t 1 + (r.delta / r.p) * x t 2 :=
    add_nonneg hxt_nn.2.1 (mul_nonneg hdp.le hxt_nn.2.2)
  have hφt_lt : lyapPhi r (x t 0) - lyapPhi r Uc < η := by linarith
  have hWt_lt : x t 1 + (r.delta / r.p) * x t 2 < η := by linarith
  have h1_lt : |x t 1 - mkState Uc 0 0 1| < ε / 2 := by
    rw [mkState_apply_one, sub_zero, abs_of_nonneg hxt_nn.2.1]
    have hη_eps : η ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [mul_nonneg hdp.le hxt_nn.2.2]
  have h2_lt : |x t 2 - mkState Uc 0 0 2| < ε / 2 := by
    rw [mkState_apply_two, sub_zero, abs_of_nonneg hxt_nn.2.2]
    have hpd_w : (r.delta / r.p) * x t 2 < η := by linarith [hxt_nn.2.1]
    have hx2_lt : x t 2 < (r.p / r.delta) * η := by
      calc x t 2 = (r.p / r.delta) * ((r.delta / r.p) * x t 2) := by
            field_simp [r.p_pos.ne', r.delta_pos.ne']
        _ < (r.p / r.delta) * η := mul_lt_mul_of_pos_left hpd_w hpd
    have hη_k : η ≤ ε / (2 * k) := (min_le_right _ _).trans (min_le_right _ _)
    have hpk : (r.p / r.delta) * η ≤ ε / 2 := by
      calc (r.p / r.delta) * η ≤ k * η :=
            mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) hη_pos.le
        _ ≤ k * (ε / (2 * k)) := mul_le_mul_of_nonneg_left hη_k hk_pos.le
        _ = ε / 2 := by field_simp [hk_pos.ne']
    exact hx2_lt.trans_le hpk
  have h0_lt : |x t 0 - mkState Uc 0 0 0| < ε / 2 := by
    rw [mkState_apply_zero]
    rcases le_or_gt (x t 0) Uc with hle | hgt
    · have hlo_lt : u_lo < x t 0 := by
        by_contra hnot; push Not at hnot
        have hanti := (strictAntiOn_lyapPhi r).antitoneOn
          ⟨hx.targetCells_pos hx₀0_pos ht, hle⟩ ⟨hu_lo_pos, hu_lo_lt.le⟩ hnot
        have hη_lo : η ≤ lyapPhi r u_lo - lyapPhi r Uc :=
          (min_le_left _ _).trans (min_le_left _ _)
        linarith
      exact abs_lt.mpr ⟨by linarith [le_max_right (Uc / 2) (Uc - ε / 2)], by linarith⟩
    · have hhi_lt : x t 0 < u_hi := by
        by_contra hnot; push Not at hnot
        have hmono := (strictMonoOn_lyapPhi r).monotoneOn hu_hi_gt.le (le_rfl.trans hgt.le) hnot
        have hη_hi : η ≤ lyapPhi r u_hi - lyapPhi r Uc :=
          (min_le_left _ _).trans (min_le_right _ _)
        linarith
      exact abs_lt.mpr ⟨by linarith, by dsimp [u_hi] at hhi_lt; linarith⟩
  exact norm_sub_lt_of_coords_lt hε h0_lt h1_lt h2_lt

/-! ### Set-Level Stability, Set-Level Instability, and Minimality (`Theorem \ref{theo:AS}`) -/

private theorem mkState_mem_closure_stableEquilSet (r : TargetCellRates) {z : ℝ}
    (hz0 : 0 ≤ z) (hzc : z ≤ criticalTargetCells r) :
    mkState z 0 0 ∈ closure (stableEquilSet r) := by
  rcases hzc.eq_or_lt with rfl | hlt
  · set Uc := criticalTargetCells r
    have hUc_pos : 0 < Uc := criticalTargetCells_pos r
    refine mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦
        mkState (Uc - min (Uc / 2) (1 / ((n : ℝ) + 1))) 0 0, fun n ↦ ?_, ?_⟩
    · rw [mem_stableEquilSet_iff, mkState_apply_zero, mkState_apply_one, mkState_apply_two]
      have hpos_m : 0 < min (Uc / 2) (1 / ((n : ℝ) + 1)) :=
        lt_min (half_pos hUc_pos) (one_div_pos.mpr (by positivity))
      exact ⟨by linarith [min_le_left (Uc / 2) (1 / ((n : ℝ) + 1))], by linarith, rfl, rfl⟩
    · have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hmin : Tendsto (fun n : ℕ ↦ min (Uc / 2) (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := Uc / 2)).min hinv
        rwa [min_eq_right (half_pos hUc_pos).le] at h
      have hlim0 : Tendsto (fun n : ℕ ↦ Uc - min (Uc / 2) (1 / ((n : ℝ) + 1))) atTop (𝓝 Uc) := by
        simpa using tendsto_const_nhds.sub hmin
      exact continuous_mkState_zero_zero.continuousAt.tendsto.comp hlim0
  · exact subset_closure (mem_stableEquilSet_iff.mpr ⟨hz0, hlt, rfl, rfl⟩)

/-- **Set-level Lyapunov stability of `stableEquilSet r`**: for every `ε > 0`, there exists a
uniform `δ > 0` such that any trajectory starting in `stateSetX` within `Metric.infDist · < δ`
of `stableEquilSet r` remains within `Metric.infDist · < ε` of `stableEquilSet r` for all
`t ≥ 0`. -/
theorem lyapunovStable_set_stableEquilSet (r : TargetCellRates) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ stateSetX,
      Metric.infDist x₀ (stableEquilSet r) < δ → ∀ t ≥ (0 : ℝ),
        Metric.infDist (untreatedSol r x₀ t) (stableEquilSet r) < ε := by
  intro ε hε
  obtain ⟨δ_c, hδ_c_pos, hstab_c⟩ :=
    (lyapunovStable_criticalTargetCells r).2 (ε / 2) (half_pos hε)
  have hdp : 0 < r.delta / r.p := div_pos r.delta_pos r.p_pos
  have hpd : 0 < r.p / r.delta := div_pos r.p_pos r.delta_pos
  let k : ℝ := 1 + r.delta / r.p + r.p / r.delta
  have hk_pos : 0 < k := add_pos (add_pos zero_lt_one hdp) hpd
  let δ : ℝ := min (δ_c / 2) (min (ε / 4) (ε / (4 * k)))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hδ_c_pos) (lt_min (div_pos hε (by norm_num))
      (div_pos hε (mul_pos (by norm_num) hk_pos)))
  have hne : (stableEquilSet r).Nonempty :=
    ⟨mkState 0 0 0, mem_stableEquilSet_iff.mpr ⟨le_rfl, criticalTargetCells_pos r, rfl, rfl⟩⟩
  refine ⟨δ, hδ_pos, fun x₀ hx₀ hinf t ht ↦ ?_⟩
  obtain ⟨x_s, hx_s_mem, hdist⟩ := (Metric.infDist_lt_iff hne).mp hinf
  have hx_s := mem_stableEquilSet_iff.mp hx_s_mem
  have hx := (untreatedSol_spec r hx₀).1
  let x := untreatedSol r x₀
  have hx₀_nn := mem_stateSetX_iff.mp hx₀
  have hxt_nn := mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ ht)
  rcases le_or_gt (x₀ 0) (criticalTargetCells r) with hle | hgt
  · have hxt0_le : x t 0 ≤ criticalTargetCells r := by
      have h := hx.antitone_targetCells hx₀ le_rfl ht ht
      dsimp only at h; rw [hx.apply_zero] at h; exact h.trans hle
    have hmem_cl : mkState (x t 0) 0 0 ∈ closure (stableEquilSet r) :=
      mkState_mem_closure_stableEquilSet r hxt_nn.1 hxt0_le
    have hd1 : x₀ 1 < δ := by
      have h := coord_dist_lt hdist 1
      rwa [hx_s.2.2.1, sub_zero, abs_of_nonneg hx₀_nn.2.1] at h
    have hd2 : x₀ 2 < δ := by
      have h := coord_dist_lt hdist 2
      rwa [hx_s.2.2.2, sub_zero, abs_of_nonneg hx₀_nn.2.2] at h
    have hW_le0 : x t 1 + (r.delta / r.p) * x t 2 ≤ x₀ 1 + (r.delta / r.p) * x₀ 2 := by
      simpa [hx.apply_zero] using infectPlusScaledVirus_antitone hx₀ hle le_rfl ht ht
    have hW0_lt : x₀ 1 + (r.delta / r.p) * x₀ 2 < (1 + r.delta / r.p) * δ := by
      linarith [mul_lt_mul_of_pos_left hd2 hdp]
    have hkδ : k * δ ≤ ε / 4 := by
      have hδ_k : δ ≤ ε / (4 * k) := (min_le_right _ _).trans (min_le_right _ _)
      calc k * δ ≤ k * (ε / (4 * k)) := mul_le_mul_of_nonneg_left hδ_k hk_pos.le
        _ = ε / 4 := by field_simp [hk_pos.ne']
    have h1_lt : |x t 1 - mkState (x t 0) 0 0 1| < ε / 2 := by
      rw [mkState_apply_one, sub_zero, abs_of_nonneg hxt_nn.2.1]
      have h1_le : x t 1 ≤ x t 1 + (r.delta / r.p) * x t 2 :=
        le_add_of_nonneg_right (mul_nonneg hdp.le hxt_nn.2.2)
      have h1k : 1 + r.delta / r.p ≤ k := by dsimp [k]; linarith
      linarith [mul_le_mul_of_nonneg_right h1k hδ_pos.le]
    have h2_lt : |x t 2 - mkState (x t 0) 0 0 2| < ε / 2 := by
      rw [mkState_apply_two, sub_zero, abs_of_nonneg hxt_nn.2.2]
      have hx2_le_W : x t 2 ≤ (r.p / r.delta) * (x t 1 + (r.delta / r.p) * x t 2) := by
        calc x t 2 = (r.p / r.delta) * ((r.delta / r.p) * x t 2) := by
              field_simp [r.p_pos.ne', r.delta_pos.ne']
          _ ≤ (r.p / r.delta) * (x t 1 + (r.delta / r.p) * x t 2) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hxt_nn.2.1) hpd.le
      have h2k : (r.p / r.delta) * (1 + r.delta / r.p) ≤ k := by
        have hid : (r.p / r.delta) * (1 + r.delta / r.p) = r.p / r.delta + 1 := by
          field_simp [r.p_pos.ne', r.delta_pos.ne']
        dsimp [k]; linarith
      have hx2_lt : x t 2 < ε / 4 := by
        calc x t 2 ≤ (r.p / r.delta) * (x t 1 + (r.delta / r.p) * x t 2) := hx2_le_W
          _ ≤ (r.p / r.delta) * (x₀ 1 + (r.delta / r.p) * x₀ 2) :=
              mul_le_mul_of_nonneg_left hW_le0 hpd.le
          _ < (r.p / r.delta) * ((1 + r.delta / r.p) * δ) := mul_lt_mul_of_pos_left hW0_lt hpd
          _ = ((r.p / r.delta) * (1 + r.delta / r.p)) * δ := by ring
          _ ≤ k * δ := mul_le_mul_of_nonneg_right h2k hδ_pos.le
          _ ≤ ε / 4 := hkδ
      linarith
    have hdist_pt : dist (x t) (mkState (x t 0) 0 0) < ε :=
      norm_sub_lt_of_coords_lt hε (by simp [hε]) h1_lt h2_lt
    rw [← Metric.infDist_closure]
    exact (Metric.infDist_le_dist_of_mem hmem_cl).trans_lt hdist_pt
  · have hδ_half : δ ≤ δ_c / 2 := min_le_left _ _
    have hd0 : |x₀ 0 - mkState (criticalTargetCells r) 0 0 0| < δ_c / 2 := by
      have h0 := coord_dist_lt hdist 0
      rw [abs_of_pos (sub_pos.mpr (hx_s.2.1.trans hgt))] at h0
      rw [mkState_apply_zero, abs_of_pos (sub_pos.mpr hgt)]
      linarith [hx_s.2.1]
    have hd1 : |x₀ 1 - mkState (criticalTargetCells r) 0 0 1| < δ_c / 2 := by
      have h1 := coord_dist_lt hdist 1
      rw [hx_s.2.2.1] at h1
      rw [mkState_apply_one]; exact h1.trans_le hδ_half
    have hd2 : |x₀ 2 - mkState (criticalTargetCells r) 0 0 2| < δ_c / 2 := by
      have h2 := coord_dist_lt hdist 2
      rw [hx_s.2.2.2] at h2
      rw [mkState_apply_two]; exact h2.trans_le hδ_half
    have hdist_c : dist x₀ (mkState (criticalTargetCells r) 0 0) < δ_c :=
      norm_sub_lt_of_coords_lt hδ_c_pos hd0 hd1 hd2
    have hmem_cl : mkState (criticalTargetCells r) 0 0 ∈ closure (stableEquilSet r) :=
      mkState_mem_closure_stableEquilSet r (criticalTargetCells_pos r).le le_rfl
    rw [← Metric.infDist_closure]
    exact (Metric.infDist_le_dist_of_mem hmem_cl).trans_lt
      ((hstab_c x₀ hx₀ hdist_c t ht).trans (half_lt_self hε))

/-- **Set-level Lyapunov instability of `unstableEquilSet r`**: there exists `ε > 0` such that
every `δ`-neighborhood of `unstableEquilSet r` contains an initial state `x₀ ∈ activeStateSetX`
whose trajectory stays at distance at least `ε` from `unstableEquilSet r` for all sufficiently
large `t`. -/
theorem not_lyapunovStable_set_unstableEquilSet (r : TargetCellRates) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ x₀ ∈ activeStateSetX,
      Metric.infDist x₀ (unstableEquilSet r) < δ ∧
      ∀ᶠ t in atTop, ε ≤ Metric.infDist (untreatedSol r x₀ t) (unstableEquilSet r) := by
  set Uc := criticalTargetCells r
  have hUc_pos : 0 < Uc := criticalTargetCells_pos r
  set u_max := finalTargetCells r (Uc + 1) 0 0
  have hu_max_lt : u_max < Uc :=
    finalTargetCells_lt_criticalTargetCells_of_ne r (by linarith) le_rfl le_rfl
  refine ⟨(Uc - u_max) / 2, half_pos (sub_pos.mpr hu_max_lt), fun δ hδ ↦ ?_⟩
  let v₀ : ℝ := min (δ / 3) 1
  have hv₀_pos : 0 < v₀ := lt_min (div_pos hδ (by norm_num)) zero_lt_one
  let x₀ : EuclideanSpace ℝ (Fin 3) := mkState (Uc + 1) 0 v₀
  have hx₀ : x₀ ∈ activeStateSetX := by
    rw [mem_activeStateSetX_iff, mkState_apply_zero, mkState_apply_one, mkState_apply_two]
    exact ⟨by linarith, le_rfl, hv₀_pos⟩
  have hmem_u : mkState (Uc + 1) 0 0 ∈ unstableEquilSet r := by
    rw [mem_unstableEquilSet_iff, mkState_apply_zero, mkState_apply_one, mkState_apply_two]
    exact ⟨by linarith, rfl, rfl⟩
  have hdist_lt : Metric.infDist x₀ (unstableEquilSet r) < δ := by
    refine (Metric.infDist_le_dist_of_mem hmem_u).trans_lt ?_
    refine norm_sub_lt_of_coords_lt hδ (by simp [x₀, hδ]) (by simp [x₀, hδ]) ?_
    rw [mkState_apply_two, mkState_apply_two, sub_zero, abs_of_pos hv₀_pos]
    exact (min_le_left (δ / 3) 1).trans_lt (by linarith)
  refine ⟨x₀, hx₀, hdist_lt, ?_⟩
  have hx := (untreatedSol_spec r (activeStateSetX_subset_stateSetX hx₀)).1
  have hlim := hx.tendsto_equil_finalTargetCells hx₀
  set u_inf := finalTargetCells r (x₀ 0) (x₀ 1) (x₀ 2)
  have hu_inf_lt : u_inf < u_max := by
    have hx₀_eq : x₀ 0 = Uc + 1 ∧ x₀ 1 = 0 ∧ x₀ 2 = v₀ := ⟨rfl, rfl, rfl⟩
    dsimp only [u_inf, u_max]
    rw [hx₀_eq.1, hx₀_eq.2.1, hx₀_eq.2.2, finalTargetCells_def, finalTargetCells_def]
    have hK_pos : 0 < initialConstant r 0 v₀ := initialConstant_pos r le_rfl hv₀_pos
    have hR_pos : 0 < reprodNumber r (Uc + 1) := by
      rw [reprodNumber_eq_div_criticalTargetCells]; exact div_pos (by linarith) hUc_pos
    have hexp_lt : Real.exp (-(reprodNumber r (Uc + 1) + initialConstant r 0 v₀)) <
        Real.exp (-(reprodNumber r (Uc + 1) + initialConstant r 0 0)) :=
      Real.exp_lt_exp.mpr (by rw [initialConstant_zero_zero]; linarith)
    have harg_lt : -(reprodNumber r (Uc + 1) *
          Real.exp (-(reprodNumber r (Uc + 1) + initialConstant r 0 0))) <
        -(reprodNumber r (Uc + 1) *
          Real.exp (-(reprodNumber r (Uc + 1) + initialConstant r 0 v₀))) :=
      neg_lt_neg (mul_lt_mul_of_pos_left hexp_lt hR_pos)
    have hW_lt := Real.lambertW_strictMonoOn
      (neg_reprodNumber_mul_exp_mem_Icc r (by linarith) le_rfl le_rfl).1
      (neg_reprodNumber_mul_exp_mem_Icc r (by linarith) le_rfl hv₀_pos.le).1 harg_lt
    exact mul_lt_mul_of_neg_left hW_lt (neg_lt_zero.mpr hUc_pos)
  have hgap : Uc - u_max < Metric.infDist (mkState u_inf 0 0) (unstableEquilSet r) := by
    have hle_inf : Uc - u_inf ≤ Metric.infDist (mkState u_inf 0 0) (unstableEquilSet r) := by
      refine (Metric.le_infDist ⟨mkState Uc 0 0,
        (lyapunovStable_criticalTargetCells r).1⟩).mpr fun y hy ↦ ?_
      have hy_mem := mem_unstableEquilSet_iff.mp hy
      have h0 : |mkState u_inf 0 0 0 - y 0| ≤ dist (mkState u_inf 0 0) y := by
        simpa [Real.dist_eq] using PiLp.dist_apply_le (mkState u_inf 0 0) y 0
      rw [mkState_apply_zero, abs_sub_comm, abs_of_pos (by linarith [hy_mem.1])] at h0
      linarith [hy_mem.1]
    linarith
  have hinf_lim :
      Tendsto (fun t ↦ Metric.infDist (untreatedSol r x₀ t) (unstableEquilSet r)) atTop
        (𝓝 (Metric.infDist (mkState u_inf 0 0) (unstableEquilSet r))) :=
    (Metric.continuous_infDist_pt (unstableEquilSet r)).continuousAt.tendsto.comp hlim
  exact (hinf_lim.eventually (Ioi_mem_nhds (by linarith : (Uc - u_max) / 2 <
    Metric.infDist (mkState u_inf 0 0) (unstableEquilSet r)))).mono fun _ h ↦ h.le

/-- **Pointwise-limit minimality of `stableEquilSet r` on `stateSetX \ equilSet`**: any target set
`S` receiving the `t → +∞` limit of every trajectory starting in `stateSetX \ equilSet` must
contain `stableEquilSet r`. -/
theorem stableEquilSet_minimal_attractor_of_notMem_equilSet (r : TargetCellRates)
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ x₀ ∈ stateSetX \ equilSet, ∃ y ∈ S, Tendsto (untreatedSol r x₀) atTop (𝓝 y)) :
    stableEquilSet r ⊆ S := by
  intro x_s hx_s
  rw [mem_stableEquilSet_iff] at hx_s
  rcases hx_s.1.eq_or_lt with h0_eq | h0_pos
  · have hx_s_eq : x_s = mkState 0 0 0 := state_ext_coords h0_eq.symm hx_s.2.2.1 hx_s.2.2.2
    obtain ⟨x₀, hx₀, hx₀_ne, _, hlim⟩ :=
      exists_mem_stateSetX_ne_equilSet_tendsto_zero r zero_lt_one
    obtain ⟨y, hyS, hlim_y⟩ := hS x₀ ⟨hx₀, hx₀_ne⟩
    rw [hx_s_eq, tendsto_nhds_unique hlim hlim_y]
    exact hyS
  · have hx_s_eq : x_s = mkState (x_s 0) 0 0 := state_ext_coords rfl hx_s.2.2.1 hx_s.2.2.2
    obtain ⟨x₀, hx₀, _, hlim⟩ :=
      exists_mem_activeStateSetX_tendsto_mkState r ⟨h0_pos, hx_s.2.1⟩ zero_lt_one
    have hx₀_diff : x₀ ∈ stateSetX \ equilSet :=
      ⟨activeStateSetX_subset_stateSetX hx₀, fun hmem ↦
        (mem_activeStateSetX_iff.mp hx₀).2.2.ne' (mem_equilSet_iff.mp hmem).2.2⟩
    obtain ⟨y, hyS, hlim_y⟩ := hS x₀ hx₀_diff
    rw [hx_s_eq, tendsto_nhds_unique hlim hlim_y]
    exact hyS

/-! ### Punctured Subset `stableEquilSet r \ {0}` and `stateSetX`-Neighborhood Erratum -/

/-- Strict subset `stableEquilSet r \ {mkState 0 0 0}` obtained by removing the zero equilibrium
from `stableEquilSet r`. -/
@[expose] noncomputable def puncturedStableEquilSet (r : TargetCellRates) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  stableEquilSet r \ {mkState 0 0 0}

/-- Definitional unfolding of `puncturedStableEquilSet`. -/
theorem puncturedStableEquilSet_def (r : TargetCellRates) :
    puncturedStableEquilSet r = stableEquilSet r \ {mkState 0 0 0} := rfl

@[simp, grind =]
theorem mem_puncturedStableEquilSet_iff {r : TargetCellRates} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ puncturedStableEquilSet r ↔
      0 < x 0 ∧ x 0 < criticalTargetCells r ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [puncturedStableEquilSet_def, Set.mem_sdiff, mem_singleton_iff, mem_stableEquilSet_iff]
  constructor
  · rintro ⟨⟨h0, hlt, h1, h2⟩, hne⟩
    refine ⟨h0.lt_of_ne' fun h0_eq ↦ hne (state_ext_coords h0_eq h1 h2), hlt, h1, h2⟩
  · rintro ⟨h0, hlt, h1, h2⟩
    refine ⟨⟨h0.le, hlt, h1, h2⟩, fun h_eq ↦ h0.ne' (congrArg (· 0) h_eq)⟩

/-- `puncturedStableEquilSet r` is a strict subset of `stableEquilSet r`. -/
theorem puncturedStableEquilSet_ssubset_stableEquilSet (r : TargetCellRates) :
    puncturedStableEquilSet r ⊂ stableEquilSet r := by
  refine ⟨sdiff_subset, fun hsub ↦ ?_⟩
  have h0 : mkState 0 0 0 ∈ stableEquilSet r := by
    rw [mem_stableEquilSet_iff, mkState_apply_zero, mkState_apply_one, mkState_apply_two]
    exact ⟨le_rfl, criticalTargetCells_pos r, rfl, rfl⟩
  have hmem := hsub h0
  rw [mem_puncturedStableEquilSet_iff, mkState_apply_zero] at hmem
  exact hmem.1.ne' rfl

/-- Every trajectory starting in `activeStateSetX` converges pointwise into the strict subset
`puncturedStableEquilSet r`. -/
theorem exists_tendsto_puncturedStableEquilSet_of_mem_activeStateSetX (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX) :
    ∃ x_s ∈ puncturedStableEquilSet r, Tendsto (untreatedSol r x₀) atTop (𝓝 x_s) := by
  have hx := (untreatedSol_spec r (activeStateSetX_subset_stateSetX hx₀)).1
  obtain ⟨u_inf, hu_mem, _, hlim⟩ := hx.exists_tendsto_stableEquilSet hx₀
  exact ⟨mkState u_inf 0 0,
    mem_puncturedStableEquilSet_iff.mpr ⟨hu_mem.1, hu_mem.2, rfl, rfl⟩, hlim⟩

/-- Every point has identical distance to `puncturedStableEquilSet r` and `stableEquilSet r`. -/
theorem infDist_puncturedStableEquilSet_eq (r : TargetCellRates)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Metric.infDist x (puncturedStableEquilSet r) = Metric.infDist x (stableEquilSet r) := by
  have hcl : closure (puncturedStableEquilSet r) = closure (stableEquilSet r) := by
    refine le_antisymm (closure_mono sdiff_subset) (closure_minimal ?_ isClosed_closure)
    intro y hy
    rcases (mem_stableEquilSet_iff.mp hy).1.eq_or_lt with h0_eq | h0_pos
    · have hy_eq : y = mkState 0 0 0 :=
        state_ext_coords h0_eq.symm (mem_stableEquilSet_iff.mp hy).2.2.1
          (mem_stableEquilSet_iff.mp hy).2.2.2
      rw [hy_eq]
      refine mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦
          mkState (min (criticalTargetCells r / 2) (1 / ((n : ℝ) + 1))) 0 0, fun n ↦ ?_, ?_⟩
      · rw [mem_puncturedStableEquilSet_iff, mkState_apply_zero, mkState_apply_one,
          mkState_apply_two]
        have hpos_m : 0 < min (criticalTargetCells r / 2) (1 / ((n : ℝ) + 1)) :=
          lt_min (half_pos (criticalTargetCells_pos r)) (one_div_pos.mpr (by positivity))
        exact ⟨hpos_m, (min_le_left _ _).trans_lt (half_lt_self (criticalTargetCells_pos r)),
          rfl, rfl⟩
      · have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hmin : Tendsto
            (fun n : ℕ ↦ min (criticalTargetCells r / 2) (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          have h := (tendsto_const_nhds (x := criticalTargetCells r / 2)).min hinv
          rwa [min_eq_right (half_pos (criticalTargetCells_pos r)).le] at h
        exact continuous_mkState_zero_zero.continuousAt.tendsto.comp hmin
    · have hy_mem := mem_stableEquilSet_iff.mp hy
      exact subset_closure (mem_puncturedStableEquilSet_iff.mpr
        ⟨h0_pos, hy_mem.2.1, hy_mem.2.2.1, hy_mem.2.2.2⟩)
  rw [← Metric.infDist_closure, hcl, Metric.infDist_closure]

/-- The strict subset `puncturedStableEquilSet r` is also set-level Lyapunov stable on
`stateSetX`. -/
theorem lyapunovStable_set_puncturedStableEquilSet (r : TargetCellRates) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ stateSetX,
      Metric.infDist x₀ (puncturedStableEquilSet r) < δ → ∀ t ≥ (0 : ℝ),
        Metric.infDist (untreatedSol r x₀ t) (puncturedStableEquilSet r) < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hstab⟩ := lyapunovStable_set_stableEquilSet r ε hε
  refine ⟨δ, hδ_pos, fun x₀ hx₀ hinf t ht ↦ ?_⟩
  rw [infDist_puncturedStableEquilSet_eq] at hinf ⊢
  exact hstab x₀ hx₀ hinf t ht

/-- Every trajectory starting in `stateSetX \ equilSet` also converges in `Metric.infDist` to the
strict subset `puncturedStableEquilSet r`. -/
theorem tendsto_infDist_puncturedStableEquilSet_zero_of_notMem_equilSet (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ stateSetX) (hne : x₀ ∉ equilSet) :
    Tendsto (fun t ↦ Metric.infDist (untreatedSol r x₀ t) (puncturedStableEquilSet r)) atTop
      (𝓝 0) := by
  obtain ⟨x_s, hx_s_mem, hlim⟩ := exists_tendsto_stableEquilSet_of_notMem_equilSet r hx₀ hne
  have hcl : x_s ∈ closure (puncturedStableEquilSet r) := by
    have h0 : Metric.infDist x_s (puncturedStableEquilSet r) = 0 := by
      rw [infDist_puncturedStableEquilSet_eq]
      exact Metric.infDist_zero_of_mem hx_s_mem
    exact (Metric.mem_closure_iff_infDist_zero ⟨mkState (criticalTargetCells r / 2) 0 0,
      mem_puncturedStableEquilSet_iff.mpr ⟨half_pos (criticalTargetCells_pos r),
        half_lt_self (criticalTargetCells_pos r), rfl, rfl⟩⟩).mpr h0
  have hlim_cl : Tendsto
      (fun t ↦ Metric.infDist (untreatedSol r x₀ t) (closure (puncturedStableEquilSet r)))
      atTop (𝓝 (Metric.infDist x_s (closure (puncturedStableEquilSet r)))) :=
    (Metric.continuous_infDist_pt (closure (puncturedStableEquilSet r))).continuousAt.tendsto.comp
      hlim
  rw [Metric.infDist_zero_of_mem hcl] at hlim_cl
  simpa only [Metric.infDist_closure] using hlim_cl

/-- `stableEquilSet r` admits no uniform `stateSetX`-neighborhood of attraction: every `δ`-tube
around `stableEquilSet r` in `stateSetX` contains a stationary supercritical equilibrium
`x₀ ∈ equilSet \ stableEquilSet r` whose trajectory stays at `x₀` and never converges into
`stableEquilSet r`. -/
theorem not_uniformlyAttracting_stableEquilSet_in_stateSetX (r : TargetCellRates) :
    ∀ δ > (0 : ℝ), ∃ x₀ ∈ stateSetX,
      Metric.infDist x₀ (stableEquilSet r) < δ ∧
      ¬ ∃ x_s ∈ stableEquilSet r, Tendsto (untreatedSol r x₀) atTop (𝓝 x_s) := by
  intro δ hδ
  set Uc := criticalTargetCells r
  let η : ℝ := min (δ / 5) (Uc / 3)
  have hη_pos : 0 < η := lt_min (div_pos hδ (by norm_num)) (div_pos (criticalTargetCells_pos r)
    (by norm_num))
  let x₀ : EuclideanSpace ℝ (Fin 3) := mkState (Uc + η) 0 0
  let x_s : EuclideanSpace ℝ (Fin 3) := mkState (Uc - η) 0 0
  have hx₀_eq : x₀ ∈ equilSet := by
    rw [mem_equilSet_iff, mkState_apply_zero, mkState_apply_one, mkState_apply_two]
    exact ⟨by linarith [criticalTargetCells_pos r], rfl, rfl⟩
  have hx₀X : x₀ ∈ stateSetX := equilSet_subset_stateSetX hx₀_eq
  have hx_s_mem : x_s ∈ stableEquilSet r := by
    rw [mem_stableEquilSet_iff, mkState_apply_zero, mkState_apply_one, mkState_apply_two]
    exact ⟨by linarith [min_le_right (δ / 5) (Uc / 3)], by linarith, rfl, rfl⟩
  have hdist_lt : Metric.infDist x₀ (stableEquilSet r) < δ := by
    refine (Metric.infDist_le_dist_of_mem hx_s_mem).trans_lt ?_
    refine norm_sub_lt_of_coords_lt hδ ?_ (by simp [x₀, x_s, hδ]) (by simp [x₀, x_s, hδ])
    rw [mkState_apply_zero, mkState_apply_zero, show (Uc + η) - (Uc - η) = 2 * η by ring,
      abs_of_pos (by linarith)]
    linarith [min_le_left (δ / 5) (Uc / 3)]
  refine ⟨x₀, hx₀X, hdist_lt, ?_⟩
  rintro ⟨y, hy_mem, hlim⟩
  have hstat : Tendsto (untreatedSol r x₀) atTop (𝓝 x₀) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨(0 : ℝ), fun t ht ↦
      (untreatedSol_eq_self_of_mem_equilSet r hx₀_eq ht).symm⟩)
  rw [tendsto_nhds_unique hlim hstat] at hy_mem
  linarith [(mem_stableEquilSet_iff.mp hy_mem).2.1, show x₀ 0 = Uc + η from rfl]

end Papers.arxiv_2012_15585
