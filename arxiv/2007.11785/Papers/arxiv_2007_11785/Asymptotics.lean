module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, "Optimal
   management of harvested population at the edge of extinction", arXiv:2007.11785v1,
   https://arxiv.org/abs/2007.11785v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_11785.HarvestThresholds
public import Papers.arxiv_2007_11785.ParabolicKPPH

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# KPPH Asymptotic Convergence, Warning Time, and Extinction Time

Asymptotic convergence and intervention-time analysis for the harvested
Kolmogorov–Petrovsky–Piskunov (KPPH) equation with homogeneous Neumann boundary conditions on a
domain `Ω ⊂ ℝᵈ` in `W^{1,2}(Ω)`:

1. Strong `L²(Ω)` convergence (`tendsto_L2_of_ae_antitone`,
   `tendsto_L2_maximalStationaryKPPH_from_p0`) via Bochner time-averages and the weak Neumann
   resolvent, Dini's uniform convergence theorem (`dini_uniform_tendsto_of_antitone`), uniform
   convergence on `closure Ω` (`tendsto_uniform_maximalStationaryKPPH_from_p0`), and Theorem 2.1
   (v)–(vi) on population resilience (`thm_RC07_population_resilience`) and extinction
   (`thm_RC07_population_extinction`).
2. Warning time `τ > 0` (`exists_warningTime`), spatial maximum `maxPop` and first extinction time
   `T > 0` (`continuousOn_maxPop`, `antitoneOn_maxPop`, `exists_extinctionTime`), and strict
   ordering `τ < T` under `P_c > (ε / φ₁_min) |Ω|` (`warningTime_lt_extinctionTime`).

## Source correspondence

Formalizes Section 2.2 Theorem 2.1 (v)–(vi) and Section 2.3 warning/extinction times of
`arXiv:2007.11785v1` (`KPP_optimal_control_arXiv.tex`):

- Theorem 2.1 (v)–(vi): `tendsto_L2_maximalStationaryKPPH_from_p0`,
  `dini_uniform_tendsto_of_antitone`, `tendsto_uniform_maximalStationaryKPPH_from_p0`,
  `thm_RC07_population_resilience`, `thm_RC07_population_extinction`.
- eq. (2.10), eq. (2.11): `exists_warningTime`, `maxPop`, `exists_extinctionTime`,
  `warningTime_lt_extinctionTime`.

-/

@[expose] public section

namespace Papers.arxiv_2007_11785

open MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Asymptotic convergence in `L²(Ω)` and uniformly on `closure Ω` (Theorem 2.1 (v)–(vi)) -/

section AsymptoticConvergence

variable {d : ℕ}

private lemma isFiniteMeasure_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma integrable_sq_of_lp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ (u x) ^ 2) (volume.restrict ↑Ω) :=
  ((Lp.memLp u).integrable_mul (Lp.memLp u)).congr (Eventually.of_forall fun _ ↦ (sq _).symm)

/-- Continuous-time bounded a.e. antitone trajectories in `L²(Ω)` converge strongly in `L²(Ω)` as
`t → ∞`. -/
theorem tendsto_L2_of_ae_antitone {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {M : ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hlo : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ u t x)
    (hhi : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, u t x ≤ M)
    (hanti : ∀ s t, 0 ≤ s → s ≤ t → ∀ᵐ x ∂volume.restrict ↑Ω, u t x ≤ u s x) :
    ∃ w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      Tendsto u atTop (𝓝 w) ∧ (∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, w x ≤ u t x) ∧
      (∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ w x ∧ w x ≤ M) ∧
      (∀ᵐ x ∂volume.restrict ↑Ω, Tendsto (fun n : ℕ ↦ u (n : ℝ) x) atTop (𝓝 (w x))) := by
  obtain ⟨w, hwL2, hwPt⟩ := ae_antitone_tendsto_L2 hΩfin (u := fun n : ℕ ↦ u (n : ℝ))
    (fun n ↦ hlo n (Nat.cast_nonneg n)) (fun n ↦ hhi n (Nat.cast_nonneg n))
    (fun n ↦ hanti n ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg n) (by push_cast; linarith))
  have hw_le : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, w x ≤ u t x := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    have hall : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ n : ℕ, u ((n + m : ℕ) : ℝ) x ≤ u t x :=
      ae_all_iff.mpr fun n ↦
        hanti t ((n + m : ℕ) : ℝ) ht (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    filter_upwards [hwPt, hall] with x hpt hle
    exact le_of_tendsto (hpt.comp (tendsto_add_atTop_nat m)) (Eventually.of_forall hle)
  have hw_bnd : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ w x ∧ w x ≤ M := by
    filter_upwards [hwPt, ae_all_iff.mpr fun n : ℕ ↦ hlo n (Nat.cast_nonneg n),
      ae_all_iff.mpr fun n : ℕ ↦ hhi n (Nat.cast_nonneg n)] with x hpt h0 hM
    exact ⟨ge_of_tendsto hpt (Eventually.of_forall h0), le_of_tendsto hpt (Eventually.of_forall hM)⟩
  have hnorm_le : ∀ t ≥ 0, ‖u t - w‖ ≤ ‖u (Nat.floor t : ℝ) - w‖ := fun t ht ↦
    Lp.norm_le_norm_of_ae_le <| by
      filter_upwards [Lp.coeFn_sub (u t) w, Lp.coeFn_sub (u (Nat.floor t : ℝ)) w,
        hw_le t ht, hanti (Nat.floor t : ℝ) t (Nat.cast_nonneg _) (Nat.floor_le ht)] with
        x hs1 hs2 hwt hfl
      rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hwt), abs_of_nonneg (sub_nonneg.mpr (hwt.trans hfl))]
      linarith
  refine ⟨w, ?_, hw_le, hw_bnd, hwPt⟩
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop] at hwL2 ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hwL2 ε hε
  refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have hNd := hN (Nat.floor t) (Nat.le_floor ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hNd ⊢
  exact (hnorm_le t (le_trans (Nat.cast_nonneg N) ht)).trans_lt hNd

private lemma tendsto_intervalIntegral_unit_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E} {L : E}
    (hF : ContinuousOn F (Ici 0)) (hlim : Tendsto F atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ∫ s in (n : ℝ)..((n : ℝ) + 1), F s) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε; obtain ⟨R, hR⟩ := hlim (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_ge (max R 0)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hI : IntervalIntegrable F volume (n : ℝ) ((n : ℝ) + 1) :=
    (hF.mono (fun _ (hs : _ ∈ Icc (n : ℝ) ((n : ℝ) + 1)) ↦
      le_trans (Nat.cast_nonneg n) hs.1)).intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have hL : ∫ _s in (n : ℝ)..((n : ℝ) + 1), L = L := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
  rw [dist_eq_norm, ← hL, ← intervalIntegral.integral_sub hI intervalIntegrable_const]
  have hbd : ‖∫ s in (n : ℝ)..((n : ℝ) + 1), (F s - L)‖ ≤ (ε / 2) * |((n : ℝ) + 1) - (n : ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le (by linarith)] at hs
      exact (dist_eq_norm (F s) L ▸ hR s
        (((le_max_left R 0).trans (hN.trans (Nat.cast_le.mpr hn))).trans hs.1.le)).le
  rw [add_sub_cancel_left, abs_one, mul_one] at hbd; linarith

private lemma wAvg_eq_neumannResolvent {Ω : Opens (EuclideanSpace ℝ (Fin d))} {D δ M' : ℝ}
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ} {p₀ : W1p volume Ω 2}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {N : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (n : ℕ) (hsol : IsWeakParabolicKPPH Ω D μ ν δ ρ ((n : ℝ) + 1) p₀ y y')
    (hyBnd' : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M')
    (hNae : ∀ u, N u =ᵐ[volume.restrict ↑Ω] fun x ↦ clampedReact 0 M' μ ν δ ρ x (u x))
    (hNcont : Continuous N) :
    (∫ s in (n : ℝ)..((n : ℝ) + 1), y s) = neumannResolventW1p Ω one_pos
      (W1p.value (∫ s in (n : ℝ)..((n : ℝ) + 1), y s) +
        D⁻¹ • (∫ s in (n : ℝ)..((n : ℝ) + 1), N (W1p.value (y s))) -
        D⁻¹ • (W1p.value (y ((n : ℝ) + 1)) - W1p.value (y (n : ℝ)))) := by
  have := isFiniteMeasure_Ioo_local 0 ((n : ℝ) + 1)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  rcases isSemilinearNeumannParabolicSolution_iff.mp hsol with ⟨hyC, _, hy'Mem, hyFtc, hpde⟩
  have hsub : Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Icc 0 ((n : ℝ) + 1) :=
    fun _ hs ↦ ⟨le_trans hn0 hs.1, hs.2⟩
  have hsubO : Ioo (n : ℝ) ((n : ℝ) + 1) ⊆ Ioo 0 ((n : ℝ) + 1) :=
    fun _ hs ↦ ⟨lt_of_le_of_lt hn0 hs.1, hs.2⟩
  have hyInt : IntervalIntegrable y volume (n : ℝ) ((n : ℝ) + 1) :=
    (hyC.mono hsub).intervalIntegrable_of_Icc (μ := volume) hn1
  have hfInt : IntervalIntegrable (fun s ↦ N (W1p.value (y s))) volume (n : ℝ) ((n : ℝ) + 1) :=
    ((hNcont.comp_continuousOn (((W1p.valueL (mu := volume) (Omega := Ω)
      (p := 2)).continuous.comp_continuousOn (hyC.mono hsub)).congr
        fun s _ ↦ (W1p.valueL_apply (y s)).symm))).intervalIntegrable_of_Icc (μ := volume) hn1
  have hy'Int0n : IntervalIntegrable y' volume 0 (n : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hn0).mpr
      ((hy'Mem.integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right hn1) le_rfl))
  have hy'Int0n1 : IntervalIntegrable y' volume 0 ((n : ℝ) + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr (hy'Mem.integrable one_le_two)
  have hy'Int : IntervalIntegrable y' volume (n : ℝ) ((n : ℝ) + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hn1).mpr
      ((hy'Mem.integrable one_le_two).mono_measure (Measure.restrict_mono hsubO le_rfl))
  have hdiff_eq : W1p.value (y ((n : ℝ) + 1)) - W1p.value (y (n : ℝ)) =
      ∫ s in (n : ℝ)..((n : ℝ) + 1), y' s := by
    rw [hyFtc ((n : ℝ) + 1) ⟨by linarith, le_rfl⟩, hyFtc (n : ℝ) ⟨hn0, hn1⟩,
      add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hy'Int0n1 hy'Int0n]
  refine eq_neumannResolventW1p Ω one_pos fun v ↦ ?_
  let Lgrad : W1p volume Ω 2 →L[ℝ] ℝ :=
    ((innerSL ℝ (E := Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).flip
      (W1p.gradient v)).comp (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
  let Lval : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ :=
    (innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).flip
      (W1p.value v)
  have hG : ⟪W1p.gradient (∫ s in (n : ℝ)..((n : ℝ) + 1), y s), W1p.gradient v⟫_ℝ =
      ∫ s in (n : ℝ)..((n : ℝ) + 1), ⟪W1p.gradient (y s), W1p.gradient v⟫_ℝ := by
    simpa only [Lgrad, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      innerSL_apply_apply, W1p.gradientL_apply] using (Lgrad.intervalIntegral_comp_comm hyInt).symm
  have hY' : ⟪W1p.value (y ((n : ℝ) + 1)) - W1p.value (y (n : ℝ)), W1p.value v⟫_ℝ =
      ∫ s in (n : ℝ)..((n : ℝ) + 1), ⟪y' s, W1p.value v⟫_ℝ := by
    rw [hdiff_eq]
    simpa only [Lval, ContinuousLinearMap.flip_apply, innerSL_apply_apply] using
      (Lval.intervalIntegral_comp_comm hy'Int).symm
  have hF : ⟪∫ s in (n : ℝ)..((n : ℝ) + 1), N (W1p.value (y s)), W1p.value v⟫_ℝ =
      ∫ s in (n : ℝ)..((n : ℝ) + 1), ⟪N (W1p.value (y s)), W1p.value v⟫_ℝ := by
    simpa only [Lval, ContinuousLinearMap.flip_apply, innerSL_apply_apply] using
      (Lval.intervalIntegral_comp_comm hfInt).symm
  have hIntY' :
      IntervalIntegrable (fun s ↦ ⟪y' s, W1p.value v⟫_ℝ) volume (n : ℝ) ((n : ℝ) + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hn1]
    exact (Lval.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hn1).mp hy'Int)).congr
      (Eventually.of_forall fun _ ↦ by
        simp only [Lval, ContinuousLinearMap.flip_apply, innerSL_apply_apply])
  have hIntG : IntervalIntegrable (fun s ↦ ⟪W1p.gradient (y s), W1p.gradient v⟫_ℝ)
      volume (n : ℝ) ((n : ℝ) + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hn1]
    exact (Lgrad.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hn1).mp hyInt)).congr
      (Eventually.of_forall fun _ ↦ by
        simp only [Lgrad, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, innerSL_apply_apply, W1p.gradientL_apply])
  have hpde_int : D⁻¹ * (∫ s in (n : ℝ)..((n : ℝ) + 1), ⟪y' s, W1p.value v⟫_ℝ) +
      (∫ s in (n : ℝ)..((n : ℝ) + 1), ⟪W1p.gradient (y s), W1p.gradient v⟫_ℝ) =
      D⁻¹ * (∫ s in (n : ℝ)..((n : ℝ) + 1), ⟪N (W1p.value (y s)), W1p.value v⟫_ℝ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hIntY'.const_mul D⁻¹) hIntG,
      intervalIntegral.integral_of_le hn1, intervalIntegral.integral_of_le hn1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubO hpde,
      ae_restrict_mem measurableSet_Ioo] with s hs hsMem
    refine (hs.2 v).trans ?_; rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hNae (W1p.value (y s)), hyBnd' s (le_trans hn0 hsMem.1.le)] with x hnx hbx
    simp only [RCLike.inner_apply, conj_trivial, hnx, clampedReact_def,
      clamp0M_eq_self hbx.1 hbx.2, zero_mul, zero_add]; ring
  rw [neumannForm_apply, one_mul, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hG, hY', hF]
  linarith [hpde_int]

/-- **Dini's uniform convergence theorem** on a compact set `K`: a pointwise convergent antitone
family `t ↦ f t` (`t ≥ 0`) of continuous functions on `K` with continuous limit `g` converges
uniformly to `g` on `K`. -/
theorem dini_uniform_tendsto_of_antitone {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : ℝ → X → ℝ} {g : X → ℝ}
    (hfCont : ∀ t ≥ 0, ContinuousOn (f t) K) (hgCont : ContinuousOn g K)
    (hanti : ∀ s t, 0 ≤ s → s ≤ t → ∀ x ∈ K, f t x ≤ f s x)
    (hpt : ∀ x ∈ K, Tendsto (fun t ↦ f t x) atTop (𝓝 (g x))) :
    (∀ ε > 0, ∃ T₀ ≥ 0, ∀ t ≥ T₀, ∀ x ∈ K, |f t x - g x| < ε) ∧
    (K.Nonempty → Tendsto (fun t ↦ ⨆ x : K, |f t x - g x|) atTop (𝓝 0)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hg_le : ∀ t ≥ 0, ∀ x ∈ K, g x ≤ f t x := fun t ht x hx ↦
    le_of_tendsto (hpt x hx) (eventually_atTop.mpr ⟨t, fun s hs ↦ hanti t s ht hs x hx⟩)
  have hunif : ∀ ε > 0, ∃ T₀ ≥ 0, ∀ t ≥ T₀, ∀ x ∈ K, |f t x - g x| < ε := fun ε hε ↦ by
    let U : ℕ → Set K := fun n ↦ {x : K | f (n : ℝ) x.1 - g x.1 < ε}
    have hUopen : ∀ n : ℕ, IsOpen (U n) := fun n ↦
      isOpen_lt (((hfCont n (Nat.cast_nonneg n)).comp_continuous continuous_subtype_val
        fun x ↦ x.2).sub (hgCont.comp_continuous continuous_subtype_val fun x ↦ x.2))
        continuous_const
    have hcov : (Set.univ : Set K) ⊆ ⋃ n : ℕ, U n := fun x _ ↦ by
      obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp (hpt x.1 x.2)) ε hε
      obtain ⟨n, hn⟩ := exists_nat_ge (max R 0)
      refine mem_iUnion.mpr ⟨n, ?_⟩
      have hd := hR n ((le_max_left R 0).trans hn)
      rwa [Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hg_le n (Nat.cast_nonneg n) x.1 x.2))] at hd
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hUopen hcov
    refine ⟨(F.sup id : ℕ), Nat.cast_nonneg _, fun t ht x hx ↦ ?_⟩
    obtain ⟨n, hnF, hxn⟩ := mem_iUnion₂.mp (hF (mem_univ (⟨x, hx⟩ : K)))
    have h1 := hanti n t (Nat.cast_nonneg n)
      (le_trans (Nat.cast_le.mpr (Finset.le_sup (f := id) hnF)) ht) x hx
    rw [abs_of_nonneg (sub_nonneg.mpr (hg_le t (le_trans (Nat.cast_nonneg _) ht) x hx))]
    exact lt_of_le_of_lt (sub_le_sub_right h1 (g x)) hxn
  refine ⟨hunif, fun hKne ↦ ?_⟩
  have : Nonempty K := hKne.to_subtype
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, _, hT₀⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have hbdd : BddAbove (range fun x : K ↦ |f t x.1 - g x.1|) :=
    ⟨ε / 2, by rintro _ ⟨x, rfl⟩; exact (hT₀ t ht x.1 x.2).le⟩
  have hnn : 0 ≤ ⨆ x : K, |f t x.1 - g x.1| := by
    obtain ⟨x₀⟩ := ‹Nonempty K›; exact le_trans (abs_nonneg _) (le_ciSup hbdd x₀)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact (ciSup_le fun x : K ↦ (hT₀ t ht x.1 x.2).le).trans_lt (by linarith)

private lemma ae_le_closure {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure ↑Ω)) (hg : ContinuousOn g (closure ↑Ω))
    (hae : ∀ᵐ x ∂volume.restrict ↑Ω, f x ≤ g x) :
    ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), f x ≤ g x := fun x hx ↦ by
  have hsig : IsSignificantOn Ω 0 1 (fun z ↦ g z - f z) := by
    rw [isSignificantOn_def, zero_div]; exact hae.mono fun _ h ↦ sub_nonneg.mpr h
  have hcont := hsig.isSignificantContinuousOn (hg.sub hf) x hx
  rw [zero_div, Pi.sub_apply] at hcont; linarith

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {D : ℝ}
  {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMin nuMax lam1 phi1Min δ ε M : ℝ}
  {ρ : ℝ → ℝ} {φ₁ p₀ pMax : W1p volume Ω 2} {y : ℝ → W1p volume Ω 2}
  {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
  {yCont : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {pCont : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma exists_clampedReactLp_continuous
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {M' : ℝ} (hM'0 : 0 ≤ M')
    (hμm : AEStronglyMeasurable μ (volume.restrict ↑Ω)) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict ↑Ω))
    (hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax) (hρ : IsHarvestingFunc ε ρ) :
    ∃ N : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      (∀ u, N u =ᵐ[volume.restrict ↑Ω] fun x ↦ clampedReact 0 M' μ ν δ ρ x (u x)) ∧
      Continuous N := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩfin
  obtain ⟨Lρ, hLρ⟩ := hρ.exists_lipschitzWith hρ.eps_pos.le
  refine ⟨fun u ↦ (memLp_clampedReact hΩfin (α := 0) (δ := δ) hM'0 hμm hμb hνm hνb hρ u).toLp
      (fun x ↦ clampedReact 0 M' μ ν δ ρ x (u x)), fun _ ↦ MemLp.coeFn_toLp _, ?_⟩
  refine LipschitzWith.continuous
    (K := ⟨|0| + max Mμ 0 + 2 * max nuMax 0 * M' + |δ| * (Lρ : ℝ), by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_clampedReactLp_sub_le hM'0 hμb hνb hLρ (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)

/-- **`L²(Ω)` asymptotic convergence to the maximal stationary KPPH solution.**
Starting from `y₀ = p₀` (a stationary solution at `δ = 0`), every bounded nonnegative global weak
parabolic KPPH solution `(y, y')` at `δ ≥ 0` converges strongly in `L²(Ω)` to any maximal bounded
nonnegative stationary solution `pMax` at `δ` satisfying `pMax ≤ p₀` a.e. -/
theorem tendsto_L2_maximalStationaryKPPH_from_p0
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) (hD : 0 < D)
    (hμm : AEStronglyMeasurable μ (volume.restrict ↑Ω)) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict ↑Ω))
    (hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax) (hδ : 0 ≤ δ) (hρ : IsHarvestingFunc ε ρ)
    (hp₀Sol : IsWeakStationaryKPPH Ω D μ ν 0 ρ p₀)
    (hpMaxSol : IsWeakStationaryKPPH Ω D μ ν δ ρ pMax)
    (hpMaxBnd : ∃ Mp, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value pMax x ∧ W1p.value pMax x ≤ Mp)
    (hpMax_le_p₀ : ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value pMax x ≤ W1p.value p₀ x)
    (hpMax_max : ∀ q : W1p volume Ω 2, IsWeakStationaryKPPH Ω D μ ν δ ρ q →
      (∃ Mq, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value q x ∧ W1p.value q x ≤ Mq) →
      ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value q x ≤ W1p.value pMax x)
    (hySol : IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ p₀ y y')
    (hyBnd : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M) :
    Tendsto (fun t ↦ W1p.value (y t)) atTop (𝓝 (W1p.value pMax)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩfin
  obtain ⟨_, hanti, hsand⟩ := weakParabolicKPPH_antitone_from_p0 hΩfin hD hμm hμb hνm hνb hδ hρ
    hp₀Sol hySol hyBnd
  set M' : ℝ := max M 0; have hM'0 : 0 ≤ M' := le_max_right _ _
  have hyBnd' : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω,
      0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M' := fun t ht ↦
    (hyBnd t ht).mono fun _ hx ↦ ⟨hx.1, hx.2.trans (le_max_left _ _)⟩
  obtain ⟨w, hwTend, _, hwBnd, hwPt⟩ := tendsto_L2_of_ae_antitone hΩfin
    (u := fun t ↦ W1p.value (y t)) (fun t ht ↦ (hyBnd' t ht).mono fun _ h ↦ h.1)
    (fun t ht ↦ (hyBnd' t ht).mono fun _ h ↦ h.2) hanti
  obtain ⟨N, hNae, hNcont⟩ := exists_clampedReactLp_continuous hΩfin hM'0 hμm hμb hνm hνb hρ
  have hyContIci : ContinuousOn y (Ici 0) := hySol.continuousOn_Ici
  have hvalContIci : ContinuousOn (fun s ↦ W1p.value (y s)) (Ici 0) :=
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn hyContIci).congr
      fun s _ ↦ (W1p.valueL_apply (y s)).symm
  have hwVal_lim : Tendsto (fun n : ℕ ↦ W1p.value (∫ s in (n : ℝ)..((n : ℝ) + 1), y s))
      atTop (𝓝 w) := by
    have heq : ∀ n : ℕ, W1p.value (∫ s in (n : ℝ)..((n : ℝ) + 1), y s) =
        ∫ s in (n : ℝ)..((n : ℝ) + 1), W1p.value (y s) := fun n ↦ by
      simp only [← W1p.valueL_apply]
      exact ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).intervalIntegral_comp_comm
        ((hyContIci.mono fun _ (hs : _ ∈ Icc (n : ℝ) ((n : ℝ) + 1)) ↦
          le_trans (Nat.cast_nonneg n) hs.1).intervalIntegrable_of_Icc (μ := volume)
            (by linarith))).symm
    simp_rw [heq]; exact tendsto_intervalIntegral_unit_shift hvalContIci hwTend
  have hfAvg_lim : Tendsto (fun n : ℕ ↦ ∫ s in (n : ℝ)..((n : ℝ) + 1), N (W1p.value (y s)))
      atTop (𝓝 (N w)) :=
    tendsto_intervalIntegral_unit_shift (F := fun s ↦ N (W1p.value (y s)))
      (hNcont.comp_continuousOn hvalContIci) ((hNcont.tendsto w).comp hwTend)
  have hdiff_lim : Tendsto (fun n : ℕ ↦ W1p.value (y ((n : ℝ) + 1)) - W1p.value (y (n : ℝ)))
      atTop (𝓝 0) := by
    simpa [sub_self] using
      (hwTend.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
        (hwTend.comp tendsto_natCast_atTop_atTop)
  have harg_lim : Tendsto (fun n : ℕ ↦ W1p.value (∫ s in (n : ℝ)..((n : ℝ) + 1), y s) +
        D⁻¹ • (∫ s in (n : ℝ)..((n : ℝ) + 1), N (W1p.value (y s))) -
        D⁻¹ • (W1p.value (y ((n : ℝ) + 1)) - W1p.value (y (n : ℝ))))
      atTop (𝓝 (w + D⁻¹ • N w)) := by
    simpa only [smul_zero, sub_zero] using
      (hwVal_lim.add (hfAvg_lim.const_smul D⁻¹)).sub (hdiff_lim.const_smul D⁻¹)
  obtain ⟨pInf, hpInf_eq⟩ : ∃ pInf : W1p volume Ω 2,
      pInf = neumannResolventW1p Ω one_pos (w + D⁻¹ • N w) := ⟨_, rfl⟩
  have hpInf_lim : Tendsto (fun n : ℕ ↦ W1p.value (∫ s in (n : ℝ)..((n : ℝ) + 1), y s))
      atTop (𝓝 (W1p.value pInf)) := by
    have hcont : Continuous (fun f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        ↦ W1p.value (neumannResolventW1p Ω one_pos f)) := by
      simp only [← W1p.valueL_apply]
      exact W1p.valueL.continuous.comp (neumannResolventW1p Ω one_pos).continuous
    rw [hpInf_eq]
    exact ((hcont.tendsto (w + D⁻¹ • N w)).comp harg_lim).congr fun n ↦
      congrArg W1p.value (wAvg_eq_neumannResolvent n (hySol ((n : ℝ) + 1) (by positivity))
        hyBnd' hNae hNcont).symm
  have hpInf_val : W1p.value pInf = w := tendsto_nhds_unique hpInf_lim hwVal_lim
  have hpInf_bnd : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value pInf x ∧ W1p.value pInf x ≤ M' := by
    simpa only [hpInf_val] using hwBnd
  have hpInf_sol : IsWeakStationaryKPPH Ω D μ ν δ ρ pInf := fun v ↦ by
    have hnf : ⟪W1p.gradient pInf, W1p.gradient v⟫_ℝ + 1 * ⟪W1p.value pInf, W1p.value v⟫_ℝ =
        ⟪w + D⁻¹ • N w, W1p.value v⟫_ℝ := by
      rw [hpInf_eq]
      simpa only [neumannForm_apply] using
        neumannForm_neumannResolventW1p Ω one_pos (w + D⁻¹ • N w) v
    rw [one_mul, inner_add_left, real_inner_smul_left, ← hpInf_val] at hnf
    have h2 : D * ⟪W1p.gradient pInf, W1p.gradient v⟫_ℝ = ⟪N (W1p.value pInf), W1p.value v⟫_ℝ := by
      rw [show ⟪W1p.gradient pInf, W1p.gradient v⟫_ℝ = D⁻¹ * ⟪N (W1p.value pInf), W1p.value v⟫_ℝ
        by linarith, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
    rw [h2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hNae (W1p.value pInf), hpInf_bnd] with x hnx hbx
    simp only [RCLike.inner_apply, conj_trivial, hnx, clampedReact_def,
      clamp0M_eq_self hbx.1 hbx.2, zero_mul, zero_add, mul_comm]
  have hle1 := hpMax_max pInf hpInf_sol ⟨M', hpInf_bnd⟩
  have hle2 : ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value pMax x ≤ W1p.value pInf x := by
    filter_upwards [hwPt, ae_all_iff.mpr fun n : ℕ ↦
      hsand pMax hpMaxSol hpMaxBnd hpMax_le_p₀ n (Nat.cast_nonneg n)] with x hpt hle
    rw [hpInf_val]; exact ge_of_tendsto hpt (Eventually.of_forall hle)
  have hw_eq : w = W1p.value pMax := by
    rw [← hpInf_val]; exact Lp.ext <| by
      filter_upwards [hle1, hle2] with _ h1 h2; exact le_antisymm h1 h2
  rwa [hw_eq] at hwTend

/-- **Uniform asymptotic convergence on `closure Ω`** for equicontinuous continuous representatives
of a bounded nonnegative global weak parabolic KPPH solution starting from `p₀`. -/
theorem tendsto_uniform_maximalStationaryKPPH_from_p0
    (hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) (hD : 0 < D)
    (hμm : AEStronglyMeasurable μ (volume.restrict ↑Ω)) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict ↑Ω))
    (hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax) (hδ : 0 ≤ δ) (hρ : IsHarvestingFunc ε ρ)
    (hp₀Sol : IsWeakStationaryKPPH Ω D μ ν 0 ρ p₀)
    (hpMaxSol : IsWeakStationaryKPPH Ω D μ ν δ ρ pMax)
    (hpMaxBnd : ∃ Mp, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value pMax x ∧ W1p.value pMax x ≤ Mp)
    (hpMax_le_p₀ : ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value pMax x ≤ W1p.value p₀ x)
    (hpMax_max : ∀ q : W1p volume Ω 2, IsWeakStationaryKPPH Ω D μ ν δ ρ q →
      (∃ Mq, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value q x ∧ W1p.value q x ≤ Mq) →
      ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value q x ≤ W1p.value pMax x)
    (hySol : IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ p₀ y y')
    (hyBnd : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M)
    (hyCont : ∀ t ≥ 0, ContinuousOn (yCont t) (closure ↑Ω))
    (hpCont : ContinuousOn pCont (closure ↑Ω))
    (hyEqui : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ η > 0, ∃ r > 0,
      ∀ t ≥ 0, ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        dist z x < r → |yCont t z - yCont t x| < η)
    (hyAe : ∀ t ≥ 0, (W1p.value (y t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] yCont t)
    (hpAe : (W1p.value pMax : _ → ℝ) =ᵐ[volume.restrict ↑Ω] pCont) :
    (∀ s t, 0 ≤ s → s ≤ t → ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      yCont t x ≤ yCont s x) ∧
    (∀ η > 0, ∃ T₀ ≥ 0, ∀ t ≥ T₀, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |yCont t x - pCont x| < η) ∧
    ((Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
      Tendsto (fun t ↦ ⨆ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), |yCont t x - pCont x|)
        atTop (𝓝 0)) := by
  have hΩlt : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (measure_mono subset_closure).trans_lt hK.measure_lt_top
  have hL2 := tendsto_L2_maximalStationaryKPPH_from_p0 hΩlt.ne hD hμm hμb hνm hνb hδ hρ
    hp₀Sol hpMaxSol hpMaxBnd hpMax_le_p₀ hpMax_max hySol hyBnd
  obtain ⟨_, hantiAe, hsand⟩ := weakParabolicKPPH_antitone_from_p0 hΩlt.ne hD hμm hμb hνm hνb hδ hρ
    hp₀Sol hySol hyBnd
  have hanti : ∀ s t, 0 ≤ s → s ≤ t → ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      yCont t x ≤ yCont s x := fun s t hs hst ↦
    ae_le_closure (hyCont t (hs.trans hst)) (hyCont s hs) (by
      filter_upwards [hyAe t (hs.trans hst), hyAe s hs, hantiAe s t hs hst] with _ h1 h2 h3
      rwa [← h1, ← h2])
  have hpLe : ∀ t ≥ 0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), pCont x ≤ yCont t x :=
    fun t ht ↦ ae_le_closure hpCont (hyCont t ht) (by
      filter_upwards [hpAe, hyAe t ht, hsand pMax hpMaxSol hpMaxBnd hpMax_le_p₀ t ht] with
        _ h1 h2 h3; rwa [← h1, ← h2])
  have hpt : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Tendsto (fun t ↦ yCont t x) atTop (𝓝 (pCont x)) := fun x hx ↦ by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨r₁, hr₁, hEqui⟩ := hyEqui x hx (η / 3) (by positivity)
    obtain ⟨r₂, hr₂, hpNear⟩ :=
      Metric.continuousWithinAt_iff.mp (hpCont x hx) (η / 3) (by positivity)
    set r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
    let U : Set (EuclideanSpace ℝ (Fin d)) := (Ω : Set _) ∩ Metric.ball x r
    have hUopen : IsOpen U := Ω.isOpen.inter Metric.isOpen_ball
    have hUne : U.Nonempty := by
      obtain ⟨z, hzB, hzΩ⟩ := mem_closure_iff.mp hx (Metric.ball x r) Metric.isOpen_ball
        (Metric.mem_ball_self hr)
      exact ⟨z, hzΩ, hzB⟩
    have hUfin : volume U ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hΩlt).ne
    have hUpos : 0 < volume.real U := ENNReal.toReal_pos (hUopen.measure_pos volume hUne).ne' hUfin
    have hL2sq : Tendsto (fun t ↦ ‖W1p.value (y t) - W1p.value pMax‖ ^ 2) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hL2; simpa using hL2.pow 2
    obtain ⟨T₀, hT₀⟩ :=
      (Metric.tendsto_atTop.mp hL2sq) ((η / 3) ^ 2 * volume.real U) (by positivity)
    refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hpLe t ht0 x hx))]
    by_contra hnot; push Not at hnot
    have hsq_eq : ‖W1p.value (y t) - W1p.value pMax‖ ^ 2 =
        ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin d))), (yCont t z - pCont z) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.value (y t)) (W1p.value pMax), hyAe t ht0, hpAe] with
        z hsub h1 h2
      simp only [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, h1, h2, sq]
    have hsq_int : IntegrableOn (fun z ↦ (yCont t z - pCont z) ^ 2) ↑Ω volume :=
      (integrable_sq_of_lp (W1p.value (y t) - W1p.value pMax)).congr <| by
        filter_upwards [Lp.coeFn_sub (W1p.value (y t)) (W1p.value pMax), hyAe t ht0, hpAe] with
          z hsub h1 h2; simp only [hsub, Pi.sub_apply, h1, h2]
    have hlow : (η / 3) ^ 2 * volume.real U ≤ ‖W1p.value (y t) - W1p.value pMax‖ ^ 2 := by
      rw [hsq_eq]
      calc (η / 3) ^ 2 * volume.real U = ∫ _z in U, (η / 3) ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in U, (yCont t z - pCont z) ^ 2 :=
            setIntegral_mono_on (integrableOn_const (hs := hUfin))
              (hsq_int.mono_set inter_subset_left) hUopen.measurableSet fun z hz ↦ by
              have he1 := hEqui t ht0 z (subset_closure hz.1)
                (lt_of_lt_of_le (Metric.mem_ball.mp hz.2) (min_le_left _ _))
              have he2 : |pCont z - pCont x| < η / 3 := by
                simpa [Real.dist_eq] using hpNear (subset_closure hz.1)
                  (lt_of_lt_of_le (Metric.mem_ball.mp hz.2) (min_le_right _ _))
              exact pow_le_pow_left₀ (by positivity) (by
                linarith [neg_abs_le (yCont t z - yCont t x), le_abs_self (pCont z - pCont x)]) 2
        _ ≤ ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin d))), (yCont t z - pCont z) ^ 2 :=
            setIntegral_mono_set hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
              inter_subset_left.eventuallySubset
    have hlt := hT₀ t (le_trans (le_max_left _ _) ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt; linarith
  obtain ⟨hunif, hsup⟩ := dini_uniform_tendsto_of_antitone hK hyCont hpCont hanti hpt
  exact ⟨hanti, hunif, fun hne ↦ hsup (hne.mono subset_closure)⟩

/-- **Theorem 2.1 (v): Population resilience (`0 ≤ δ ≤ δ*`).**
When `λ₁ < 0`, `ε / φ₁_min ≤ -λ₁ φ₁_min / (ν_max (1 + φ₁_min))`, and `0 ≤ δ ≤ δ*`, the unique
maximal bounded nonnegative stationary solution `p_δ` is significant (satisfying
`p_δ ≥ -λ₁ φ₁ / (ν_max (1 + φ₁_min))` when `δ ≤ δ₁`). Every bounded nonnegative global weak
parabolic KPPH solution starting from `p₀` is a.e. antitone and converges to `p_δ` in `L²(Ω)`, and
uniformly on compact `closure Ω` for equicontinuous continuous representatives. -/
theorem thm_RC07_population_resilience
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) (hD : 0 < D)
    (hμm : AEStronglyMeasurable μ (volume.restrict ↑Ω)) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict ↑Ω))
    (hνlo : ∀ᵐ x ∂volume.restrict ↑Ω, nuMin ≤ ν x) (hνhi : ∀ᵐ x ∂volume.restrict ↑Ω, ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hρ : IsHarvestingFunc ε ρ) (hφ : IsWeakEigenpairKPPH Ω D μ lam1 φ₁)
    (hlam : lam1 < 0) (hphi1Min : 0 < phi1Min)
    (hφlo : ∀ᵐ x ∂volume.restrict ↑Ω, phi1Min ≤ W1p.value φ₁ x)
    (hφhi : ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value φ₁ x ≤ 1)
    (hεSmall : ε / phi1Min ≤ -lam1 * phi1Min / (nuMax * (1 + phi1Min)))
    (hδ0 : 0 ≤ δ) (hδStar : δ ≤ sSup (significantHarvestSet Ω D μ ν ε phi1Min ρ))
    (hp₀Sol : IsWeakStationaryKPPH Ω D μ ν 0 ρ p₀)
    (hp₀Max : ∀ q : W1p volume Ω 2, IsWeakKPPHSubsolution Ω D μ ν 0 ρ q →
      (∃ Mq, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value q x ∧ W1p.value q x ≤ Mq) →
      ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value q x ≤ W1p.value p₀ x)
    (hySol : IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ p₀ y y')
    (hyBnd : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M) :
    ∃ pMax : W1p volume Ω 2,
      IsWeakStationaryKPPH Ω D μ ν δ ρ pMax ∧ IsSignificantOn Ω ε phi1Min (W1p.value pMax) ∧
      (∀ q : W1p volume Ω 2, IsWeakKPPHSubsolution Ω D μ ν δ ρ q →
        (∃ Mq, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value q x ∧ W1p.value q x ≤ Mq) →
        ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value q x ≤ W1p.value pMax x) ∧
      (δ ≤ thresholdDelta1 lam1 phi1Min nuMax →
        ∀ᵐ x ∂volume.restrict ↑Ω,
          -lam1 / (nuMax * (1 + phi1Min)) * W1p.value φ₁ x ≤ W1p.value pMax x) ∧
      (∀ s t, 0 ≤ s → s ≤ t → ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value (y t) x ≤ W1p.value (y s) x) ∧
      Tendsto (fun t ↦ W1p.value (y t)) atTop (𝓝 (W1p.value pMax)) ∧
      (∀ {yCont : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {pCont : EuclideanSpace ℝ (Fin d) → ℝ},
        IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        (∀ t ≥ 0, ContinuousOn (yCont t) (closure ↑Ω)) → ContinuousOn pCont (closure ↑Ω) →
        (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ η > 0, ∃ r > 0,
          ∀ t ≥ 0, ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
            dist z x < r → |yCont t z - yCont t x| < η) →
        (∀ t ≥ 0, (W1p.value (y t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] yCont t) →
        (W1p.value pMax : _ → ℝ) =ᵐ[volume.restrict ↑Ω] pCont →
        IsSignificantContinuousOn Ω ε phi1Min pCont ∧
        ∀ η > 0, ∃ T₀ ≥ 0, ∀ t ≥ T₀, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
          |yCont t x - pCont x| < η) := by
  have hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax := by
    filter_upwards [hνlo, hνhi] with x h1 h2; rw [abs_of_nonneg (hnuMin.le.trans h1)]; exact h2
  obtain ⟨pMax, ⟨hpMaxSol, hpMaxBnd, hpMaxMax⟩, _⟩ :=
    exists_unique_maximal_weakStationaryKPPH hΩfin hD hμm hμb hνm hνlo hνhi hnuMin hδ0 hρ
  obtain ⟨δStar, hδStarPos, _, _, hleStar, hgtStar⟩ := exists_critical_harvest_threshold hΩfin hD
    hμm hμb hνm hνlo hνhi hnuMin hρ hφ hlam hphi1Min hφlo hφhi hεSmall
  have hS_eq : sSup (significantHarvestSet Ω D μ ν ε phi1Min ρ) = δStar := by
    have hmem : δStar ∈ significantHarvestSet Ω D μ ν ε phi1Min ρ :=
      ⟨hδStarPos.le, hleStar δStar hδStarPos.le le_rfl⟩
    have hbdd : ∀ d' ∈ significantHarvestSet Ω D μ ν ε phi1Min ρ, d' ≤ δStar := by
      rintro d' ⟨_, q, hqB, hqS, hqSig⟩; by_contra hgt
      exact hgtStar d' (not_le.mp hgt) q hqB hqS hqSig
    exact le_antisymm (csSup_le ⟨δStar, hmem⟩ hbdd) (le_csSup ⟨δStar, hbdd⟩ hmem)
  rw [hS_eq] at hδStar
  obtain ⟨qSig, hqBnd, hqSol, hqSig⟩ := hleStar δ hδ0 hδStar
  have hpMaxSig : IsSignificantOn Ω ε phi1Min (W1p.value pMax) := by
    rw [isSignificantOn_def] at hqSig ⊢
    filter_upwards [hqSig, hpMaxMax qSig hqSol.isWeakKPPHSubsolution hqBnd] with _ h1 h2
    exact h1.trans h2
  have hpMax_le := maximalStationaryKPPH_antitone hμm hμb hνm hνb hρ hδ0 hp₀Max hpMaxBnd hpMaxSol
  obtain ⟨_, hanti, _⟩ := weakParabolicKPPH_antitone_from_p0 hΩfin hD hμm hμb hνm hνb hδ0 hρ
    hp₀Sol hySol hyBnd
  have hL2 := tendsto_L2_maximalStationaryKPPH_from_p0 hΩfin hD hμm hμb hνm hνb hδ0 hρ
    hp₀Sol hpMaxSol ⟨_, hpMaxBnd⟩ hpMax_le
    (fun q hq hqB ↦ hpMaxMax q hq.isWeakKPPHSubsolution hqB) hySol hyBnd
  refine ⟨pMax, hpMaxSol, hpMaxSig, hpMaxMax, fun hδ1 ↦ ?_, hanti, hL2,
    fun hK hyCont hpCont hyEqui hyAe hpAe ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨p1, hp1Sol, hp1Bnd, hp1Ge⟩ := exists_weakStationaryKPPH_ge_eigenScale hΩfin hD
      hμm hμb hνm hνlo hνhi hnuMin hρ hφ hlam hphi1Min hφlo hφhi hδ0 hδ1
    filter_upwards [hp1Ge, hpMaxMax p1 hp1Sol.isWeakKPPHSubsolution ⟨_, hp1Bnd⟩] with _ h1 h2
    exact h1.trans h2
  · exact IsSignificantOn.isSignificantContinuousOn hpCont (by
      rw [isSignificantOn_def] at hpMaxSig ⊢
      filter_upwards [hpAe, hpMaxSig] with _ h1 h2; rwa [← h1])
  · exact (tendsto_uniform_maximalStationaryKPPH_from_p0 hK hD hμm hμb hνm hνb hδ0 hρ
      hp₀Sol hpMaxSol ⟨_, hpMaxBnd⟩ hpMax_le
      (fun q hq hqB ↦ hpMaxMax q hq.isWeakKPPHSubsolution hqB) hySol hyBnd hyCont hpCont hyEqui
      hyAe hpAe).2.1

/-- **Theorem 2.1 (vi): Population extinction (`δ > δ₂`).**
When `δ > δ₂`, the unique maximal bounded nonnegative stationary solution `p_δ` is remnant on `Ω`.
Every bounded nonnegative global weak parabolic KPPH solution starting from `p₀` is a.e. antitone
and converges to `p_δ` in `L²(Ω)`, and uniformly on compact `closure Ω` (with
`IsRemnantContinuousOn`) for equicontinuous continuous representatives. -/
theorem thm_RC07_population_extinction
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) (hD : 0 < D)
    (hμm : AEStronglyMeasurable μ (volume.restrict ↑Ω)) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict ↑Ω))
    (hνlo : ∀ᵐ x ∂volume.restrict ↑Ω, nuMin ≤ ν x) (hνhi : ∀ᵐ x ∂volume.restrict ↑Ω, ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hρ : IsHarvestingFunc ε ρ) (hφ : IsWeakEigenpairKPPH Ω D μ lam1 φ₁)
    (hphi1Min : 0 < phi1Min) (hφlo : ∀ᵐ x ∂volume.restrict ↑Ω, phi1Min ≤ W1p.value φ₁ x)
    (hφhi : ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value φ₁ x ≤ 1) (hδ2 : thresholdDelta2 lam1 nuMin < δ)
    (hp₀Sol : IsWeakStationaryKPPH Ω D μ ν 0 ρ p₀)
    (hp₀Max : ∀ q : W1p volume Ω 2, IsWeakKPPHSubsolution Ω D μ ν 0 ρ q →
      (∃ Mq, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value q x ∧ W1p.value q x ≤ Mq) →
      ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value q x ≤ W1p.value p₀ x)
    (hySol : IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ p₀ y y')
    (hyBnd : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M) :
    ∃ pMax : W1p volume Ω 2,
      IsWeakStationaryKPPH Ω D μ ν δ ρ pMax ∧ IsRemnantOn Ω ε phi1Min (W1p.value pMax) ∧
      (∀ s t, 0 ≤ s → s ≤ t → ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value (y t) x ≤ W1p.value (y s) x) ∧
      Tendsto (fun t ↦ W1p.value (y t)) atTop (𝓝 (W1p.value pMax)) ∧
      (∀ {yCont : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {pCont : EuclideanSpace ℝ (Fin d) → ℝ},
        IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        (∀ t ≥ 0, ContinuousOn (yCont t) (closure ↑Ω)) → ContinuousOn pCont (closure ↑Ω) →
        (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ η > 0, ∃ r > 0,
          ∀ t ≥ 0, ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
            dist z x < r → |yCont t z - yCont t x| < η) →
        (∀ t ≥ 0, (W1p.value (y t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] yCont t) →
        (W1p.value pMax : _ → ℝ) =ᵐ[volume.restrict ↑Ω] pCont →
        IsRemnantContinuousOn Ω ε phi1Min pCont ∧
        ∀ η > 0, ∃ T₀ ≥ 0, ∀ t ≥ T₀, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
          |yCont t x - pCont x| < η) := by
  have hδ0 : 0 ≤ δ := le_trans (by rw [thresholdDelta2_def]; positivity) hδ2.le
  have hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax := by
    filter_upwards [hνlo, hνhi] with x h1 h2; rw [abs_of_nonneg (hnuMin.le.trans h1)]; exact h2
  obtain ⟨pMax, ⟨hpMaxSol, hpMaxBnd, hpMaxMax⟩, _⟩ :=
    exists_unique_maximal_weakStationaryKPPH hΩfin hD hμm hμb hνm hνlo hνhi hnuMin hδ0 hρ
  have hpMaxRem := isRemnantOn_of_gt_thresholdDelta2 hD hμm hμb hνm hνlo hνhi hnuMin hρ hφ
    hphi1Min hφlo hφhi hδ2 hpMaxBnd hpMaxSol
  have hpMax_le := maximalStationaryKPPH_antitone hμm hμb hνm hνb hρ hδ0 hp₀Max hpMaxBnd hpMaxSol
  obtain ⟨_, hanti, _⟩ := weakParabolicKPPH_antitone_from_p0 hΩfin hD hμm hμb hνm hνb hδ0 hρ
    hp₀Sol hySol hyBnd
  have hL2 := tendsto_L2_maximalStationaryKPPH_from_p0 hΩfin hD hμm hμb hνm hνb hδ0 hρ
    hp₀Sol hpMaxSol ⟨_, hpMaxBnd⟩ hpMax_le
    (fun q hq hqB ↦ hpMaxMax q hq.isWeakKPPHSubsolution hqB) hySol hyBnd
  refine ⟨pMax, hpMaxSol, hpMaxRem, hanti, hL2, fun hK hyCont hpCont hyEqui hyAe hpAe ↦
    ⟨isRemnantContinuousOn_of_gt_thresholdDelta2 hD hμm hμb hνm hνlo hνhi hnuMin hρ hφ hphi1Min
      hφlo hφhi hδ2 hpMaxBnd hpMaxSol hpCont hpAe,
    (tendsto_uniform_maximalStationaryKPPH_from_p0 hK hD hμm hμb hνm hνb hδ0 hρ
      hp₀Sol hpMaxSol ⟨_, hpMaxBnd⟩ hpMax_le
      (fun q hq hqB ↦ hpMaxMax q hq.isWeakKPPHSubsolution hqB) hySol hyBnd hyCont hpCont hyEqui
      hyAe hpAe).2.1⟩⟩

end AsymptoticConvergence

/-! ### Section 2.3 Warning time `τ` and extinction time `T` -/

section WarningAndExtinctionTimes

variable {d : ℕ}

/-- Instantaneous spatial maximum population `maxPop Ω yCont t = ⨆ x : closure Ω, yCont t x`. -/
noncomputable def maxPop (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (yCont : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : ℝ :=
  ⨆ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), yCont t x

theorem maxPop_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (yCont : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    maxPop Ω yCont t = ⨆ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), yCont t x := rfl

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {D : ℝ}
  {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMin nuMax lam1 phi1Min δ ε β M : ℝ}
  {ρ : ℝ → ℝ} {φ₁ p₀ pMax : W1p volume Ω 2} {y : ℝ → W1p volume Ω 2}
  {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
  {yCont : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {pCont : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma bddAbove_range_continuousOn_closure
    (hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (closure ↑Ω)) :
    BddAbove (range fun x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ↦ f x.1) := by
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isCompact_iff_compactSpace.mp hK
  exact (isCompact_univ.image (hf.comp_continuous continuous_subtype_val fun x ↦ x.2)).bddAbove.mono
    (by rintro _ ⟨x, rfl⟩; exact ⟨x, mem_univ x, rfl⟩)

private lemma maxPop_gt_of_integral_gt
    (hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) {t c : ℝ}
    {u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hcont : ContinuousOn (yCont t) (closure ↑Ω)) (hae : (u : _ → ℝ) =ᵐ[volume.restrict ↑Ω] yCont t)
    (hInt : c * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) <
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (u : _ → ℝ) x) :
    c < maxPop Ω yCont t := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  by_contra hle; push Not at hle
  have hbd := bddAbove_range_continuousOn_closure hK hcont
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (u : _ → ℝ) x ≤
      c * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (u : _ → ℝ) x
        ≤ ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin d))), c :=
          integral_mono_ae ((Lp.memLp u).integrable one_le_two) (integrable_const _) <| by
            filter_upwards [hae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
            rw [hx]; exact (le_ciSup hbd ⟨x, subset_closure hxΩ⟩).trans hle
      _ = c * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith

/-- **Existence of the warning time `τ > 0` (`Def_Pc`, `Pc_cond`).**
Under over-harvesting `δ > δ₂`, for `β < 1`, `0 < ∫_Ω p₀`, and
`P_c = β ∫_Ω p₀ > (ε / φ₁_min) |Ω|` (which automatically implies `0 < β`), there exists `τ > 0`
with `∫_Ω y(τ, x) dx = P_c`. -/
theorem exists_warningTime
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) (hD : 0 < D)
    (hμm : AEStronglyMeasurable μ (volume.restrict ↑Ω)) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict ↑Ω))
    (hνlo : ∀ᵐ x ∂volume.restrict ↑Ω, nuMin ≤ ν x) (hνhi : ∀ᵐ x ∂volume.restrict ↑Ω, ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hρ : IsHarvestingFunc ε ρ) (hφ : IsWeakEigenpairKPPH Ω D μ lam1 φ₁)
    (hphi1Min : 0 < phi1Min) (hφlo : ∀ᵐ x ∂volume.restrict ↑Ω, phi1Min ≤ W1p.value φ₁ x)
    (hφhi : ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value φ₁ x ≤ 1) (hδ2 : thresholdDelta2 lam1 nuMin < δ)
    (hp₀Sol : IsWeakStationaryKPPH Ω D μ ν 0 ρ p₀)
    (hp₀Max : ∀ q : W1p volume Ω 2, IsWeakKPPHSubsolution Ω D μ ν 0 ρ q →
      (∃ Mq, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value q x ∧ W1p.value q x ≤ Mq) →
      ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value q x ≤ W1p.value p₀ x)
    (hySol : IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ p₀ y y')
    (hyBnd : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M)
    (hβ1 : β < 1)
    (hp₀Int : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value p₀ : _ → ℝ) x)
    (hPc : (ε / phi1Min) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) <
      warningThreshold β Ω (W1p.value p₀)) :
    ∃ τ > 0, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value (y τ) : _ → ℝ) x =
      warningThreshold β Ω (W1p.value p₀) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩfin
  obtain ⟨pMax, _, ⟨η, hη, hrem⟩, _, hL2, _⟩ := thm_RC07_population_extinction hΩfin hD hμm hμb hνm
    hνlo hνhi hnuMin hρ hφ hphi1Min hφlo hφhi hδ2 hp₀Sol hp₀Max hySol hyBnd
  let oneLp := Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)
  let I : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ :=
    (innerSL ℝ).flip oneLp
  have hI_eq : ∀ u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      I u = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (u : _ → ℝ) x := fun u ↦ by
    change ⟪u, oneLp⟫_ℝ = _; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (1 : ℝ)] with x hx
    simp only [RCLike.inner_apply, conj_trivial]; change (oneLp : _ → ℝ) x * (u : _ → ℝ) x = _
    rw [hx]; simp
  let P : ℝ → ℝ := fun t ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value (y t) : _ → ℝ) x
  have hP_cont : ContinuousOn P (Ici 0) :=
    (I.continuous.comp_continuousOn ((W1p.valueL (mu := volume) (Omega := Ω)
      (p := 2)).continuous.comp_continuousOn hySol.continuousOn_Ici)).congr fun _ _ ↦ by
        simp only [Function.comp_apply, W1p.valueL_apply, hI_eq, P]
  have hP_lim : Tendsto P atTop
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value pMax : _ → ℝ) x)) := by
    simpa only [Function.comp_def, hI_eq] using (I.continuous.tendsto (W1p.value pMax)).comp hL2
  have hPMax_lt : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value pMax : _ → ℝ) x <
      warningThreshold β Ω (W1p.value p₀) := by
    have hle : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value pMax : _ → ℝ) x ≤
        (ε / phi1Min - η) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value pMax : _ → ℝ) x
          ≤ ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (ε / phi1Min - η) :=
            integral_mono_ae ((Lp.memLp (W1p.value pMax)).integrable one_le_two)
              (integrable_const _) hrem
        _ = (ε / phi1Min - η) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact lt_of_le_of_lt
      (hle.trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)) hPc
  obtain ⟨T₁, hT₁⟩ := (hP_lim.eventually (gt_mem_nhds hPMax_lt)).exists_forall_of_atTop
  set T : ℝ := max T₁ 1
  have hP0 : warningThreshold β Ω (W1p.value p₀) < P 0 := by
    dsimp only [P]; rw [hySol.eval_zero, warningThreshold_def]; nlinarith
  obtain ⟨τ, hτIcc, hτEq⟩ := intermediate_value_Icc' (le_trans zero_le_one (le_max_right T₁ 1))
    (hP_cont.mono fun _ ht ↦ ht.1) ⟨(hT₁ T (le_max_left _ _)).le, hP0.le⟩
  exact ⟨τ, lt_of_le_of_ne hτIcc.1 (by rintro rfl; linarith), hτEq⟩

/-- On a domain with nonempty compact closure, `t ↦ maxPop Ω yCont t` is continuous on `[0, ∞)`
whenever `yCont` is jointly continuous on `[0, ∞) × closure Ω`. -/
theorem continuousOn_maxPop (hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hne : (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).Nonempty)
    (hcont : ContinuousOn (Function.uncurry yCont) (Ici 0 ×ˢ closure ↑Ω)) :
    ContinuousOn (maxPop Ω yCont) (Ici 0) := by
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isCompact_iff_compactSpace.mp hK
  have : Nonempty (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hne.to_subtype
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro η hη
  let K := closure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hball : ∀ x : K, ∃ r > 0, ∃ δ > 0, ∀ t ∈ Ici (0 : ℝ), ∀ z ∈ K,
      dist t t₀ < δ → dist z x.1 < r → |yCont t z - yCont t₀ x.1| < η / 4 := fun x ↦ by
    obtain ⟨ρ, hρ, hnear⟩ := Metric.continuousWithinAt_iff.mp
      (hcont (t₀, x.1) ⟨ht₀, x.2⟩) (η / 4) (by positivity)
    exact ⟨ρ, hρ, ρ, hρ, fun t ht z hz hdt hdz ↦ by
      have hdist : dist (t, z) (t₀, x.1) < ρ := by rw [Prod.dist_eq]; exact max_lt hdt hdz
      simpa [Real.dist_eq] using hnear ⟨ht, hz⟩ hdist⟩
  choose r hr δ hδ hnear using hball
  let U : K → Set K := fun x ↦ {z : K | dist z.1 x.1 < r x}
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U
    (fun x ↦ isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, by simpa [U] using hr z⟩)
  have hFne : F.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty K›; obtain ⟨x, hxF, _⟩ := mem_iUnion₂.mp (hF (mem_univ x₀))
    exact ⟨x, hxF⟩
  refine ⟨F.inf' hFne δ, (Finset.lt_inf'_iff hFne).mpr fun x _ ↦ hδ x, fun t ht hdt ↦ ?_⟩
  have hclose : ∀ z : K, |yCont t z.1 - yCont t₀ z.1| < η / 2 := fun z ↦ by
    obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hF (mem_univ z))
    have h1 := hnear x t ht z.1 z.2 (lt_of_lt_of_le hdt (Finset.inf'_le δ hxF)) hzx
    have h2 := hnear x t₀ ht₀ z.1 z.2 (by simp [hδ x]) hzx
    calc |yCont t z.1 - yCont t₀ z.1|
        = |(yCont t z.1 - yCont t₀ x.1) - (yCont t₀ z.1 - yCont t₀ x.1)| := by ring_nf
      _ ≤ |yCont t z.1 - yCont t₀ x.1| + |yCont t₀ z.1 - yCont t₀ x.1| := abs_sub _ _
      _ < η / 2 := by linarith
  have hbdd : ∀ s ∈ Ici (0 : ℝ), BddAbove (range fun z : K ↦ yCont s z.1) := fun s hs ↦
    bddAbove_range_continuousOn_closure hK
      (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨hs, hx⟩)
  have h1 : maxPop Ω yCont t ≤ maxPop Ω yCont t₀ + η / 2 := by
    rw [maxPop_def, maxPop_def]
    exact ciSup_le fun z ↦ by
      linarith [(le_abs_self _).trans (hclose z).le, le_ciSup (hbdd t₀ ht₀) z]
  have h2 : maxPop Ω yCont t₀ ≤ maxPop Ω yCont t + η / 2 := by
    rw [maxPop_def, maxPop_def]
    exact ciSup_le fun z ↦ by
      linarith [(neg_le_abs _).trans (hclose z).le, le_ciSup (hbdd t ht) z]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- `t ↦ maxPop Ω yCont t` is antitone on `[0, ∞)` when `yCont` is pointwise antitone on compact
`closure Ω`. -/
theorem antitoneOn_maxPop (hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hyCont : ∀ t ≥ 0, ContinuousOn (yCont t) (closure ↑Ω))
    (hanti : ∀ s t, 0 ≤ s → s ≤ t → ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      yCont t x ≤ yCont s x) :
    AntitoneOn (maxPop Ω yCont) (Ici 0) := fun s hs t _ hst ↦
  ciSup_mono (bddAbove_range_continuousOn_closure hK (hyCont s hs)) fun x ↦ hanti s t hs hst x.1 x.2

/-- **Strict ordering `τ < T` between warning time and extinction time (`Pc_cond`).**
Whenever `y(τ)` has total mass `P_c > (ε / φ₁_min) |Ω|` and `maxPop Ω yCont` is antitone with
`maxPop Ω yCont T = ε / φ₁_min`, the warning time `τ` strictly precedes extinction `T`. -/
theorem warningTime_lt_extinctionTime
    (hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hyCont : ContinuousOn (yCont τ) (closure ↑Ω))
    (hyAe : (W1p.value (y τ) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] yCont τ)
    (hanti : AntitoneOn (maxPop Ω yCont) (Ici 0)) (hTeq : maxPop Ω yCont T = ε / phi1Min)
    (hτEq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value (y τ) : _ → ℝ) x =
      warningThreshold β Ω (W1p.value p₀))
    (hPc : (ε / phi1Min) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) <
      warningThreshold β Ω (W1p.value p₀)) :
    τ < T := by
  have hmaxτ := maxPop_gt_of_integral_gt hK hyCont hyAe (hτEq.symm ▸ hPc)
  by_contra hge; linarith [hanti hT hτ (not_lt.mp hge), hTeq]

/-- **Existence and uniqueness of the first extinction time `T > 0`.**
Under `δ > δ₂`, for a continuous space-time equicontinuous representative `yCont` starting with
`ε / φ₁_min < maxPop Ω yCont 0`, `t ↦ maxPop Ω yCont t` is continuous, antitone, and converges to
`⨆ x : closure Ω, pCont x < ε / φ₁_min`. Hence `T = sInf {t ≥ 0 | maxPop Ω yCont t ≤ ε / φ₁_min}`
is the unique positive first-hitting time with `maxPop Ω yCont T = ε / φ₁_min`, and every `τ ≥ 0`
with `∫_Ω y(τ) > (ε / φ₁_min) |Ω|` satisfies `τ < T`. -/
theorem exists_extinctionTime (hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hD : 0 < D)
    (hμm : AEStronglyMeasurable μ (volume.restrict ↑Ω)) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict ↑Ω))
    (hνlo : ∀ᵐ x ∂volume.restrict ↑Ω, nuMin ≤ ν x) (hνhi : ∀ᵐ x ∂volume.restrict ↑Ω, ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hρ : IsHarvestingFunc ε ρ) (hφ : IsWeakEigenpairKPPH Ω D μ lam1 φ₁)
    (hphi1Min : 0 < phi1Min) (hφlo : ∀ᵐ x ∂volume.restrict ↑Ω, phi1Min ≤ W1p.value φ₁ x)
    (hφhi : ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value φ₁ x ≤ 1) (hδ2 : thresholdDelta2 lam1 nuMin < δ)
    (hp₀Sol : IsWeakStationaryKPPH Ω D μ ν 0 ρ p₀)
    (hp₀Max : ∀ q : W1p volume Ω 2, IsWeakKPPHSubsolution Ω D μ ν 0 ρ q →
      (∃ Mq, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value q x ∧ W1p.value q x ≤ Mq) →
      ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value q x ≤ W1p.value p₀ x)
    (hpMaxSol : IsWeakStationaryKPPH Ω D μ ν δ ρ pMax)
    (hpMaxBnd : ∃ Mp, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value pMax x ∧ W1p.value pMax x ≤ Mp)
    (hpMaxMax : ∀ q : W1p volume Ω 2, IsWeakStationaryKPPH Ω D μ ν δ ρ q →
      (∃ Mq, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value q x ∧ W1p.value q x ≤ Mq) →
      ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value q x ≤ W1p.value pMax x)
    (hySol : IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ p₀ y y')
    (hyBnd : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M)
    (hyJoint : ContinuousOn (Function.uncurry yCont) (Ici 0 ×ˢ closure ↑Ω))
    (hpCont : ContinuousOn pCont (closure ↑Ω))
    (hyEqui : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ η > 0, ∃ r > 0,
      ∀ t ≥ 0, ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        dist z x < r → |yCont t z - yCont t x| < η)
    (hyAe : ∀ t ≥ 0, (W1p.value (y t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] yCont t)
    (hpAe : (W1p.value pMax : _ → ℝ) =ᵐ[volume.restrict ↑Ω] pCont)
    (hinit : ε / phi1Min < maxPop Ω yCont 0) :
    let T : ℝ := sInf {t : ℝ | 0 ≤ t ∧ maxPop Ω yCont t ≤ ε / phi1Min}
    ContinuousOn (maxPop Ω yCont) (Ici 0) ∧ AntitoneOn (maxPop Ω yCont) (Ici 0) ∧
    Tendsto (maxPop Ω yCont) atTop
      (𝓝 (⨆ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), pCont x)) ∧
    (⨆ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), pCont x) < ε / phi1Min ∧
    0 < T ∧ maxPop Ω yCont T = ε / phi1Min ∧
    (∀ t ∈ Ico 0 T, ε / phi1Min < maxPop Ω yCont t) ∧
    (∀ T' ≥ 0, maxPop Ω yCont T' ≤ ε / phi1Min →
      (∀ t ∈ Ico 0 T', ε / phi1Min < maxPop Ω yCont t) → T' = T) ∧
    (∀ τ ≥ 0, (ε / phi1Min) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) <
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value (y τ) : _ → ℝ) x → τ < T) := by
  have hKne : (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := hΩne.mono subset_closure
  have : Nonempty (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hKne.to_subtype
  have hδ0 : 0 ≤ δ := le_trans (by rw [thresholdDelta2_def]; positivity) hδ2.le
  have hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax := by
    filter_upwards [hνlo, hνhi] with x h1 h2; rw [abs_of_nonneg (hnuMin.le.trans h1)]; exact h2
  have hyCont : ∀ t ≥ 0, ContinuousOn (yCont t) (closure ↑Ω) := fun t ht ↦
    hyJoint.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩
  obtain ⟨Mp, hpMaxB⟩ := hpMaxBnd
  have hpMax_le := maximalStationaryKPPH_antitone hμm hμb hνm hνb hρ hδ0 hp₀Max hpMaxB hpMaxSol
  obtain ⟨hantiPt, hunif, _⟩ := tendsto_uniform_maximalStationaryKPPH_from_p0 hK hD hμm hμb hνm
    hνb hδ0 hρ hp₀Sol hpMaxSol ⟨Mp, hpMaxB⟩ hpMax_le hpMaxMax hySol hyBnd hyCont hpCont hyEqui
    hyAe hpAe
  have hmaxCont := continuousOn_maxPop hK hKne hyJoint
  have hmaxAnti := antitoneOn_maxPop hK hyCont hantiPt
  have hremCont := isRemnantContinuousOn_of_gt_thresholdDelta2 hD hμm hμb hνm hνlo hνhi hnuMin hρ
    hφ hphi1Min hφlo hφhi hδ2 hpMaxB hpMaxSol hpCont hpAe
  have hpBdd := bddAbove_range_continuousOn_closure hK hpCont
  have hpSup_lt : (⨆ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), pCont x) < ε / phi1Min := by
    obtain ⟨x₀, hx₀, hx₀max⟩ := hK.exists_isMaxOn hKne hpCont
    exact lt_of_le_of_lt (ciSup_le fun x ↦ hx₀max x.2) (hremCont x₀ hx₀)
  have hmaxLim : Tendsto (maxPop Ω yCont) atTop
      (𝓝 (⨆ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), pCont x)) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨T₀, _, hT₀⟩ := hunif (η / 2) (half_pos hη)
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have h1 : maxPop Ω yCont t ≤
        (⨆ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), pCont x) + η / 2 := by
      rw [maxPop_def]; exact ciSup_le fun x ↦ by
        linarith [(le_abs_self _).trans (hT₀ t ht x.1 x.2).le, le_ciSup hpBdd x]
    have hyBdd_t : BddAbove (range fun x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ↦
        yCont t x.1) :=
      ⟨(⨆ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), pCont x) + η / 2, by
        rintro _ ⟨x, rfl⟩; linarith [(le_abs_self _).trans (hT₀ t ht x.1 x.2).le, le_ciSup hpBdd x]⟩
    have h2 : (⨆ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), pCont x) ≤
        maxPop Ω yCont t + η / 2 := by
      rw [maxPop_def]; exact ciSup_le fun x ↦ by
        linarith [(neg_le_abs _).trans (hT₀ t ht x.1 x.2).le, le_ciSup hyBdd_t x]
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ maxPop Ω yCont t ≤ ε / phi1Min}
  set T : ℝ := sInf S
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨t₁, ht₁⟩ := (hmaxLim.eventually (gt_mem_nhds hpSup_lt)).exists_forall_of_atTop
    exact ⟨max t₁ 0, le_max_right _ _, (ht₁ (max t₁ 0) (le_max_left _ _)).le⟩
  have hT_mem : T ∈ S :=
    (hmaxCont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).csInf_mem hS_ne hS_bdd
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 ↦ by
    have hmem0 : (0 : ℝ) ∈ S := h0 ▸ hT_mem; linarith [hmem0.2]
  have hgt_before : ∀ t ∈ Ico 0 T, ε / phi1Min < maxPop Ω yCont t := fun t ht ↦ by
    by_contra hle; exact not_le_of_gt ht.2 (csInf_le hS_bdd ⟨ht.1, not_lt.mp hle⟩)
  have hT_eq : maxPop Ω yCont T = ε / phi1Min := by
    refine le_antisymm hT_mem.2 ?_
    let seq : ℕ → ℝ := fun n ↦ T * (1 - ((n : ℝ) + 2)⁻¹)
    have hseq_mem : ∀ n, seq n ∈ Ico 0 T := fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      have hle1 : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨mul_nonneg hT_pos.le (sub_nonneg.mpr hle1), by nlinarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝[Ici 0] T) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul T)
        (Eventually.of_forall fun n ↦ (hseq_mem n).1)
    exact ge_of_tendsto ((hmaxCont T hT_mem.1).tendsto.comp hseq_lim)
      (Eventually.of_forall fun n ↦ (hgt_before (seq n) (hseq_mem n)).le)
  have hT_uniq : ∀ T' ≥ 0, maxPop Ω yCont T' ≤ ε / phi1Min →
      (∀ t ∈ Ico 0 T', ε / phi1Min < maxPop Ω yCont t) → T' = T := fun T' hT'0 hle hbef ↦
    le_antisymm (by by_contra hlt; exact not_lt_of_ge hT_mem.2 (hbef T ⟨hT_mem.1, not_le.mp hlt⟩))
      (csInf_le hS_bdd ⟨hT'0, hle⟩)
  have hτ_lt_T : ∀ τ ≥ 0, (ε / phi1Min) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) <
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value (y τ) : _ → ℝ) x → τ < T :=
    fun τ hτ0 hInt ↦ by
      have hmaxτ := maxPop_gt_of_integral_gt hK (hyCont τ hτ0) (hyAe τ hτ0) hInt
      by_contra hge; linarith [hmaxAnti hT_mem.1 hτ0 (not_lt.mp hge), hT_eq]
  exact ⟨hmaxCont, hmaxAnti, hmaxLim, hpSup_lt, hT_pos, hT_eq, hgt_before, hT_uniq, hτ_lt_T⟩

end WarningAndExtinctionTimes

end Papers.arxiv_2007_11785
