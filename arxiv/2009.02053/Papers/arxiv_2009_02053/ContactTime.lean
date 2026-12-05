module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartika Singh, Veeraruna Kavitha,
   "Asymmetric Information Acquisition Games", arXiv:2009.02053v1,
   https://arxiv.org/abs/2009.02053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_02053.Model
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# Canonical Product Exponential Space and Non-Homogeneous Poisson Contact Times

This module formalizes the canonical product exponential probability space and first-contact
epoch calculus for `arXiv:2009.02053v1`.

## Main declarations

- `GameSampleSpace`, `gameMeasure`, `instIsProbabilityMeasureGameMeasure`: product probability
  space $\Omega = \mathbb{R}^{n \times M}$ equipped with independent unit-rate exponential laws.
- `contactTime`, `monotone_contactTime`, `measurable_contactTime`, `contactTime_ge_of_nonneg`,
  `contactTime_le_horizon_add_one`, `contactTime_lt_iff`, `contactTime_le_horizon_iff`,
  `contactTime_le_iff_of_ne`: non-homogeneous Poisson first-contact time $\tau(s, a, \omega)$.
- `measure_contactTime_le`, `measureReal_contactTime_le`, `measureReal_contactTime_gt`,
  `integral_min_contactTime_of_lipschitz`, `integral_indicator_contactTime_of_lipschitz`:
  exponential CDF/survival formulas and Stieltjes-type expectation identities for Lipschitz
  functionals of contact epochs.

## Source correspondence

- `CDC_Partial_2M_Locks.tex` Section 2 & `Appendix_2M_locks.tex`: non-homogeneous Poisson
  first-contact clock law and integral representations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Section 4: Canonical Product Exponential Space and Contact Times -/

/-- Canonical product sample space $\Omega = \mathbb{R}^{n \times M}$ carrying independent
unit-rate exponential clocks for each player and lock. -/
abbrev GameSampleSpace (n M : ℕ) := (Fin n × Fin M) → ℝ

/-- Canonical probability measure $\mathbb{P} = \bigotimes_{m, k} \mathrm{Exp}(1)$ on
`GameSampleSpace n M`. -/
noncomputable def gameMeasure (n M : ℕ) : Measure (GameSampleSpace n M) :=
  Measure.pi fun _ ↦ expMeasure 1

/-- Definitional unfolding of `gameMeasure`. -/
theorem gameMeasure_def (n M : ℕ) :
    gameMeasure n M = Measure.pi fun _ ↦ expMeasure 1 :=
  rfl

/-- `gameMeasure n M` is a probability measure as the product of `Exp(1)` probability laws. -/
noncomputable instance instIsProbabilityMeasureGameMeasure (n M : ℕ) :
    IsProbabilityMeasure (gameMeasure n M) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  rw [gameMeasure_def]
  infer_instance

/-- Non-homogeneous Poisson first-contact time $\tau(s, a, \omega)$ starting from epoch `s` under
open-loop rate `a` and unit-rate exponential draw `ω`, taking value `T + 1` if no contact occurs
before horizon `T`. -/
noncomputable def contactTime (T s : ℝ) (a : OpenLoopPolicy) (ω : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if _ : ∃ t ∈ Set.Icc s T, ω < cumRate a s t then
    sInf { t : ℝ | t ∈ Set.Icc s T ∧ ω < cumRate a s t }
  else
    T + 1

/-- Definitional unfolding of `contactTime`. -/
theorem contactTime_def (T s : ℝ) (a : OpenLoopPolicy) (ω : ℝ) :
    contactTime T s a ω =
      let _ := Classical.propDecidable
      if _ : ∃ t ∈ Set.Icc s T, ω < cumRate a s t then
        sInf { t : ℝ | t ∈ Set.Icc s T ∧ ω < cumRate a s t }
      else
        T + 1 :=
  rfl

theorem contactTime_of_exists {T s : ℝ} {a : OpenLoopPolicy} {ω : ℝ}
    (h : ∃ t ∈ Set.Icc s T, ω < cumRate a s t) :
    contactTime T s a ω = sInf { t : ℝ | t ∈ Set.Icc s T ∧ ω < cumRate a s t } := by
  classical
  rw [contactTime_def, dite_eq_left h]

theorem contactTime_of_not_exists {T s : ℝ} {a : OpenLoopPolicy} {ω : ℝ}
    (h : ¬ ∃ t ∈ Set.Icc s T, ω < cumRate a s t) :
    contactTime T s a ω = T + 1 := by
  classical
  rw [contactTime_def, dite_eq_right h]

theorem monotone_contactTime (T s : ℝ) (a : OpenLoopPolicy) :
    Monotone (contactTime T s a) := by
  classical
  intro ω₁ ω₂ hω
  dsimp only [contactTime]
  split_ifs with h₁ h₂ h₂
  · have hbdd : BddBelow { t : ℝ | t ∈ Set.Icc s T ∧ ω₁ < cumRate a s t } :=
      ⟨s, fun _ ht ↦ ht.1.1⟩
    have hne₂ : { t : ℝ | t ∈ Set.Icc s T ∧ ω₂ < cumRate a s t }.Nonempty := h₂
    exact csInf_le_csInf hbdd hne₂ fun t ht ↦ ⟨ht.1, hω.trans_lt ht.2⟩
  · rcases h₁ with ⟨t₀, ht₀⟩
    have hbdd : BddBelow { t : ℝ | t ∈ Set.Icc s T ∧ ω₁ < cumRate a s t } :=
      ⟨s, fun _ ht ↦ ht.1.1⟩
    exact (csInf_le hbdd ht₀).trans (ht₀.1.2.trans (le_add_of_nonneg_right zero_le_one))
  · exact absurd (let ⟨t, ht, hlt⟩ := h₂; ⟨t, ht, hω.trans_lt hlt⟩) h₁
  · exact le_rfl

theorem measurable_contactTime (T s : ℝ) (a : OpenLoopPolicy) :
    Measurable (contactTime T s a) :=
  (monotone_contactTime T s a).measurable

theorem contactTime_ge_of_nonneg {T s : ℝ} (hsT : s ≤ T) (a : OpenLoopPolicy) {ω : ℝ} :
    s ≤ contactTime T s a ω := by
  classical
  dsimp only [contactTime]
  split_ifs with h
  · exact le_csInf h fun _ ht ↦ ht.1.1
  · linarith

theorem contactTime_le_horizon_add_one {T s : ℝ} (_hsT : s ≤ T) (a : OpenLoopPolicy) {ω : ℝ} :
    contactTime T s a ω ≤ T + 1 := by
  classical
  dsimp only [contactTime]
  split_ifs with h
  · rcases h with ⟨t₀, ht₀⟩
    have hbdd : BddBelow { t : ℝ | t ∈ Set.Icc s T ∧ ω < cumRate a s t } :=
      ⟨s, fun _ ht ↦ ht.1.1⟩
    exact (csInf_le hbdd ht₀).trans (ht₀.1.2.trans (by linarith))
  · exact le_rfl

theorem contactTime_lt_iff {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    {i : Fin p.numPlayers} {s : ℝ} (hsT : s ≤ p.horizon) {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) {x : ℝ} (hx : x ∈ Set.Ioc s p.horizon) (ω : ℝ) :
    contactTime p.horizon s a ω < x ↔ ω < cumRate a s x := by
  classical
  constructor
  · intro hlt
    dsimp only [contactTime] at hlt
    split_ifs at hlt with h
    · have hbdd : BddBelow { t : ℝ | t ∈ Set.Icc s p.horizon ∧ ω < cumRate a s t } :=
        ⟨s, fun _ ht ↦ ht.1.1⟩
      obtain ⟨t, ht, hωt⟩ := (csInf_lt_iff hbdd h).mp hlt
      have hint := ha.intervalIntegrable le_rfl hsT le_rfl
      have hint_x : IntervalIntegrable a volume s x :=
        hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hx.1.le hx.2))
      have hmono := cumRate_mono ht.1.1 hωt.le hint_x fun u hu ↦
        ha.nonneg ⟨ht.1.1.trans hu.1, hu.2.trans hx.2⟩
      exact ht.2.trans_le hmono
    · linarith [hx.2]
  · intro hlt
    have hcont := (continuousOn_cumRate hp ha hsT).continuousWithinAt ⟨hx.1.le, hx.2⟩
    have hlt_nhds : ∀ᶠ t in 𝓝[Set.Icc s p.horizon] x, ω < cumRate a s t :=
      hcont.eventually (eventually_gt_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt_nhds
    obtain ⟨δ, hδ, hball⟩ := hlt_nhds
    set t := max s (x - δ / 2)
    have htx : t < x := max_lt hx.1 (by linarith)
    have ht_mem : t ∈ Set.Icc s p.horizon := ⟨le_max_left _ _, htx.le.trans hx.2⟩
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htx), neg_sub]
      linarith [le_max_right s (x - δ / 2)]
    have hωt : ω < cumRate a s t := hball hdist ht_mem
    have hex : ∃ u ∈ Set.Icc s p.horizon, ω < cumRate a s u := ⟨t, ht_mem, hωt⟩
    dsimp only [contactTime]
    rw [dite_eq_left hex]
    have hbdd : BddBelow { u : ℝ | u ∈ Set.Icc s p.horizon ∧ ω < cumRate a s u } :=
      ⟨s, fun _ hu ↦ hu.1.1⟩
    exact (csInf_le hbdd ⟨ht_mem, hωt⟩).trans_lt htx

theorem contactTime_le_horizon_iff {p : AcquisitionGameParams} (_hp : IsValidGameParams p)
    {i : Fin p.numPlayers} {s : ℝ} (hsT : s ≤ p.horizon) {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) (ω : ℝ) :
    contactTime p.horizon s a ω ≤ p.horizon ↔ ω < cumRate a s p.horizon := by
  classical
  constructor
  · intro hle
    dsimp only [contactTime] at hle
    split_ifs at hle with h
    · rcases h with ⟨t, ⟨hts, htT⟩, hωt⟩
      have hint := ha.intervalIntegrable le_rfl hsT le_rfl
      have hmono := cumRate_mono hts htT hint fun u hu ↦
        ha.nonneg ⟨hts.trans hu.1, hu.2⟩
      exact hωt.trans_le hmono
    · linarith
  · intro hlt
    have hex : ∃ t ∈ Set.Icc s p.horizon, ω < cumRate a s t :=
      ⟨p.horizon, right_mem_Icc.mpr hsT, hlt⟩
    dsimp only [contactTime]
    rw [dite_eq_left hex]
    have hbdd : BddBelow { t : ℝ | t ∈ Set.Icc s p.horizon ∧ ω < cumRate a s t } :=
      ⟨s, fun _ ht ↦ ht.1.1⟩
    exact csInf_le hbdd ⟨right_mem_Icc.mpr hsT, hlt⟩

theorem contactTime_le_iff_of_ne {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    {i : Fin p.numPlayers} {s : ℝ} (hsT : s ≤ p.horizon) {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) {x : ℝ} (hx : x ∈ Set.Icc s p.horizon)
    {ω : ℝ} (hne : ω ≠ cumRate a s x) :
    contactTime p.horizon s a ω ≤ x ↔ ω < cumRate a s x := by
  classical
  constructor
  · intro hle
    by_contra! hle_ω
    have hlt_ω : cumRate a s x < ω := lt_of_le_of_ne hle_ω hne.symm
    dsimp only [contactTime] at hle
    split_ifs at hle with h
    · set S_ge : Set ℝ := { t : ℝ | t ∈ Set.Icc s p.horizon ∧ ω ≤ cumRate a s t }
      have hS_closed : IsClosed S_ge := by
        have hcont := continuousOn_cumRate hp ha hsT
        have hEq : S_ge = Set.Icc s p.horizon ∩ cumRate a s ⁻¹' Set.Ici ω := by
          ext t
          simp [S_ge]
        rw [hEq]
        exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_ne : S_ge.Nonempty := by
        rcases h with ⟨t, ht, hlt⟩
        exact ⟨t, ht, hlt.le⟩
      have hmem : sInf S_ge ∈ S_ge :=
        hS_closed.csInf_mem hS_ne ⟨s, fun _ ht ↦ ht.1.1⟩
      have hbdd : BddBelow S_ge := ⟨s, fun _ ht ↦ ht.1.1⟩
      have hsInf_le :
          sInf S_ge ≤ sInf { t : ℝ | t ∈ Set.Icc s p.horizon ∧ ω < cumRate a s t } :=
        csInf_le_csInf hbdd h fun t ht ↦ ⟨ht.1, ht.2.le⟩
      have ht_le_x : sInf S_ge ≤ x := hsInf_le.trans hle
      have hint := ha.intervalIntegrable le_rfl hsT le_rfl
      have hint_x : IntervalIntegrable a volume s x :=
        hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hx.1 hx.2))
      have hmono := cumRate_mono hmem.1.1 ht_le_x hint_x fun u hu ↦
        ha.nonneg ⟨hmem.1.1.trans hu.1, hu.2.trans hx.2⟩
      linarith [hmem.2]
    · linarith [hx.2]
  · intro hlt
    have h : ∃ t ∈ Set.Icc s p.horizon, ω < cumRate a s t := ⟨x, hx, hlt⟩
    dsimp only [contactTime]
    rw [dite_eq_left h]
    have hbdd : BddBelow { t : ℝ | t ∈ Set.Icc s p.horizon ∧ ω < cumRate a s t } :=
      ⟨s, fun _ ht ↦ ht.1.1⟩
    exact csInf_le hbdd ⟨hx, hlt⟩

theorem measure_contactTime_le {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    {i : Fin p.numPlayers} {s : ℝ} (hsT : s ≤ p.horizon) {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) {x : ℝ} (hx : x ∈ Set.Icc s p.horizon) :
    (expMeasure 1) { ω : ℝ | contactTime p.horizon s a ω ≤ x } =
      ENNReal.ofReal (1 - Real.exp (-cumRate a s x)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (expMeasure 1) := nullSingletonClass_expMeasure 1
  have hmeas_gt : MeasurableSet { ω : ℝ | x < contactTime p.horizon s a ω } :=
    (measurable_contactTime p.horizon s a) measurableSet_Ioi
  have hne_ae : ∀ᵐ ω ∂(expMeasure 1), ω ≠ cumRate a s x :=
    ae_iff.mpr (by simp)
  have hae : ({ ω : ℝ | x < contactTime p.horizon s a ω } : Set ℝ) =ᵐ[expMeasure 1]
      Set.Ioi (cumRate a s x) := by
    filter_upwards [hne_ae] with ω hne
    change (x < contactTime p.horizon s a ω) ↔ (cumRate a s x < ω)
    rw [← not_le, contactTime_le_iff_of_ne hp hsT ha hx hne, not_lt]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle hne.symm, le_of_lt⟩
  have hcompl : { ω : ℝ | contactTime p.horizon s a ω ≤ x } =
      { ω : ℝ | x < contactTime p.horizon s a ω }ᶜ := by
    ext ω
    simp
  have hnn : 0 ≤ cumRate a s x :=
    cumRate_nonneg hx.1 fun u hu ↦ ha.nonneg ⟨hu.1, hu.2.trans hx.2⟩
  have hIoi : (expMeasure 1) { ω : ℝ | x < contactTime p.horizon s a ω } =
      ENNReal.ofReal (Real.exp (-cumRate a s x)) := by
    rw [measure_congr hae, measure_Ioi_expMeasure one_pos (cumRate a s x), ite_eq_left hnn,
      one_mul]
  have hadd : (expMeasure 1) { ω : ℝ | contactTime p.horizon s a ω ≤ x } +
      (expMeasure 1) { ω : ℝ | x < contactTime p.horizon s a ω } = 1 := by
    rw [hcompl, add_comm, measure_add_measure_compl hmeas_gt, measure_univ]
  rw [hIoi] at hadd
  have hexp_le : ENNReal.ofReal (Real.exp (-cumRate a s x)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn))
  have hsub := ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd
  rw [hsub, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]

theorem measureReal_contactTime_le {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    {i : Fin p.numPlayers} {s : ℝ} (hsT : s ≤ p.horizon) {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) {x : ℝ} (hx : x ∈ Set.Icc s p.horizon) :
    (expMeasure 1).real { ω : ℝ | contactTime p.horizon s a ω ≤ x } =
      1 - Real.exp (-cumRate a s x) := by
  rw [measureReal_def, measure_contactTime_le hp hsT ha hx, ENNReal.toReal_ofReal]
  have hnn : 0 ≤ cumRate a s x :=
    cumRate_nonneg hx.1 fun u hu ↦ ha.nonneg ⟨hu.1, hu.2.trans hx.2⟩
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)]

theorem measureReal_contactTime_gt {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    {i : Fin p.numPlayers} {s : ℝ} (hsT : s ≤ p.horizon) {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) {x : ℝ} (hx : x ∈ Set.Icc s p.horizon) :
    (expMeasure 1).real { ω : ℝ | x < contactTime p.horizon s a ω } =
      Real.exp (-cumRate a s x) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hmeas : MeasurableSet { ω : ℝ | contactTime p.horizon s a ω ≤ x } :=
    (measurable_contactTime p.horizon s a) measurableSet_Iic
  have hcompl : { ω : ℝ | x < contactTime p.horizon s a ω } =
      { ω : ℝ | contactTime p.horizon s a ω ≤ x }ᶜ := by
    ext ω
    simp
  rw [hcompl, measureReal_compl hmeas, probReal_univ, measureReal_contactTime_le hp hsT ha hx]
  ring

theorem integral_min_contactTime_of_lipschitz {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {i : Fin p.numPlayers} {s : ℝ} (hsT : s ≤ p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a)
    {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzOnWith K F (Set.Icc s p.horizon)) :
    ∫ ω, F (min p.horizon (contactTime p.horizon s a ω)) ∂(expMeasure 1) =
      F p.horizon * Real.exp (-cumRate a s p.horizon) +
        ∫ t in s..p.horizon, F t * Real.exp (-cumRate a s t) * a t := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hac_F : AbsolutelyContinuousOnInterval F s p.horizon := by
    rw [← Set.uIcc_of_le hsT] at hF
    exact hF.absolutelyContinuousOnInterval
  set F' : ℝ → ℝ := deriv F
  have hF'_int : IntervalIntegrable F' volume s p.horizon := hac_F.intervalIntegrable_deriv
  have hF'_ioc : IntegrableOn F' (Set.Ioc s p.horizon) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mp hF'_int
  have hae_eq : ∀ᵐ ω ∂(expMeasure 1),
      F (min p.horizon (contactTime p.horizon s a ω)) =
        F p.horizon - ∫ t in s..p.horizon,
          (if contactTime p.horizon s a ω ≤ t then F' t else 0) := by
    filter_upwards [ae_pos_expMeasure 1] with ω _
    set τ := min p.horizon (contactTime p.horizon s a ω)
    have hτ_mem : τ ∈ Set.Icc s p.horizon :=
      ⟨le_min hsT (contactTime_ge_of_nonneg hsT a), min_le_left _ _⟩
    have hac_sub : AbsolutelyContinuousOnInterval F τ p.horizon :=
      hac_F.mono (Set.uIcc_subset_uIcc_right (by rwa [Set.uIcc_of_le hsT]))
    have hftc := hac_sub.integral_deriv_eq_sub
    have hsplit : ∫ t in s..p.horizon, (if contactTime p.horizon s a ω ≤ t then F' t else 0) =
        ∫ t in τ..p.horizon, F' t := by
      have hzero1 : EqOn (fun _ : ℝ ↦ (0 : ℝ))
          (fun t ↦ if contactTime p.horizon s a ω ≤ t then F' t else 0) (Set.uIoo s τ) := by
        rw [Set.uIoo_of_le hτ_mem.1]
        intro t ht
        have hlt : t < contactTime p.horizon s a ω := lt_of_lt_of_le ht.2 (min_le_right _ _)
        dsimp only
        rw [ite_eq_right (not_le.mpr hlt)]
      have hint1 : IntervalIntegrable (fun t ↦ if contactTime p.horizon s a ω ≤ t then F' t else 0)
          volume s τ :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo hzero1
      have heq2 : EqOn F'
          (fun t ↦ if contactTime p.horizon s a ω ≤ t then F' t else 0)
          (Set.uIoo τ p.horizon) := by
        rw [Set.uIoo_of_le hτ_mem.2]
        intro t ht
        have hτc : τ = contactTime p.horizon s a ω :=
          min_eq_right (le_of_not_gt fun hgt ↦ by
            have ht' := ht
            have hτp : τ = p.horizon := min_eq_left hgt.le
            rw [hτp] at ht'
            exact absurd ht'.1 (not_lt.mpr ht'.2.le))
        dsimp only
        rw [ite_eq_left (hτc ▸ ht.1.le)]
      have hint2 : IntervalIntegrable (fun t ↦ if contactTime p.horizon s a ω ≤ t then F' t else 0)
          volume τ p.horizon :=
        (hF'_int.mono_set (Set.uIcc_subset_uIcc_right (by rwa [Set.uIcc_of_le hsT]))).congr_uIoo
          heq2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h1 : ∫ t in s..τ, (if contactTime p.horizon s a ω ≤ t then F' t else 0) = 0 := by
        rw [← intervalIntegral.integral_congr_uIoo hzero1, intervalIntegral.integral_zero]
      have h2 : ∫ t in τ..p.horizon, (if contactTime p.horizon s a ω ≤ t then F' t else 0) =
          ∫ t in τ..p.horizon, F' t :=
        (intervalIntegral.integral_congr_uIoo heq2).symm
      rw [h1, zero_add, h2]
    rw [hsplit, hftc]
    ring
  rw [integral_congr_ae hae_eq]
  set G : ℝ × ℝ → ℝ := fun q ↦ if contactTime p.horizon s a q.1 ≤ q.2 then F' q.2 else 0
  have hprod_abs : Integrable (fun q : ℝ × ℝ ↦ (1 : ℝ) * ‖F' q.2‖)
      ((expMeasure 1).prod (volume.restrict (Set.Ioc s p.horizon))) :=
    (integrable_const (1 : ℝ)).mul_prod hF'_ioc.norm
  have hG_meas : AEStronglyMeasurable G
      ((expMeasure 1).prod (volume.restrict (Set.Ioc s p.horizon))) := by
    have hset : MeasurableSet { q : ℝ × ℝ | contactTime p.horizon s a q.1 ≤ q.2 } :=
      measurableSet_le ((measurable_contactTime p.horizon s a).comp measurable_fst) measurable_snd
    have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ F' q.2)
        ((expMeasure 1).prod (volume.restrict (Set.Ioc s p.horizon))) :=
      hF'_ioc.aestronglyMeasurable.comp_snd
    exact (h1.indicator hset).congr (ae_of_all _ fun q ↦ Set.indicator_apply _ _ q)
  have hG_int : Integrable G ((expMeasure 1).prod (volume.restrict (Set.Ioc s p.horizon))) := by
    refine hprod_abs.mono' hG_meas (ae_of_all _ fun q ↦ ?_)
    dsimp only [G]
    split_ifs <;> simp
  have hint_swap : ∫ ω, (∫ t in s..p.horizon, G (ω, t)) ∂(expMeasure 1) =
      ∫ t in s..p.horizon, ∫ ω, G (ω, t) ∂(expMeasure 1) := by
    simp_rw [intervalIntegral.integral_of_le hsT]
    exact integral_integral_swap hG_int
  have hint_inner : Integrable (fun ω ↦ ∫ t in s..p.horizon, G (ω, t)) (expMeasure 1) := by
    simp_rw [intervalIntegral.integral_of_le hsT]
    exact hG_int.integral_prod_left
  rw [integral_sub (integrable_const _) hint_inner, integral_const, probReal_univ, one_smul,
    hint_swap]
  have houter : ∫ t in s..p.horizon, (∫ ω, G (ω, t) ∂(expMeasure 1)) =
      ∫ t in s..p.horizon, (1 - Real.exp (-cumRate a s t)) * F' t := by
    rw [intervalIntegral.integral_of_le hsT, intervalIntegral.integral_of_le hsT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hmeas : MeasurableSet { ω : ℝ | contactTime p.horizon s a ω ≤ t } :=
      (measurable_contactTime p.horizon s a) measurableSet_Iic
    have hG_t : (fun ω ↦ G (ω, t)) =
        { ω : ℝ | contactTime p.horizon s a ω ≤ t }.indicator (fun _ ↦ F' t) := by
      ext ω
      simp [G, Set.indicator_apply]
    rw [hG_t, integral_indicator hmeas, setIntegral_const, smul_eq_mul,
      measureReal_contactTime_le hp hsT ha ⟨ht.1.le, ht.2⟩]
  rw [houter]
  have hac_u : AbsolutelyContinuousOnInterval (fun t ↦ 1 - Real.exp (-cumRate a s t)) s p.horizon :=
    (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (ac_exp_neg_cumRate hsT ha)
  have hibp := hac_u.integral_mul_deriv_eq_deriv_mul hac_F
  have hae_u' : ∀ᵐ t, t ∈ Set.uIoc s p.horizon →
      deriv (fun x ↦ 1 - Real.exp (-cumRate a s x)) t * F t =
        (Real.exp (-cumRate a s t) * a t) * F t := by
    filter_upwards [ae_hasDerivAt_exp_neg_cumRate hsT ha] with t ht htmem
    have hd : HasDerivAt (fun x ↦ 1 - Real.exp (-cumRate a s x))
        (Real.exp (-cumRate a s t) * a t) t := by
      simpa using (ht htmem).const_sub 1
    rw [hd.deriv]
  rw [intervalIntegral.integral_congr_ae hae_u'] at hibp
  have hsub0 : (1 - Real.exp (-cumRate a s s)) * F s = 0 := by simp
  rw [hibp, hsub0, sub_zero]
  have heq_int : ∫ t in s..p.horizon, (Real.exp (-cumRate a s t) * a t) * F t =
      ∫ t in s..p.horizon, F t * Real.exp (-cumRate a s t) * a t :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [heq_int]
  ring

theorem integral_indicator_contactTime_of_lipschitz {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {i : Fin p.numPlayers} {s : ℝ} (hsT : s ≤ p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a)
    {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzOnWith K G (Set.Icc s p.horizon)) :
    ∫ ω, (if contactTime p.horizon s a ω ≤ p.horizon then
        G (contactTime p.horizon s a ω) else 0) ∂(expMeasure 1) =
      ∫ t in s..p.horizon, G t * Real.exp (-cumRate a s t) * a t := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hG0 : LipschitzOnWith K (fun t ↦ G t - G p.horizon) (Set.Icc s p.horizon) := by
    simpa using hG.sub (LipschitzWith.const (G p.horizon)).lipschitzOnWith
  have hmin := integral_min_contactTime_of_lipschitz hp hsT ha hG0
  have heq_fn : (fun ω ↦ if contactTime p.horizon s a ω ≤ p.horizon then
      G (contactTime p.horizon s a ω) else 0) =
      fun ω ↦ (G (min p.horizon (contactTime p.horizon s a ω)) - G p.horizon) +
        (if contactTime p.horizon s a ω ≤ p.horizon then G p.horizon else 0) := by
    ext ω
    by_cases hle : contactTime p.horizon s a ω ≤ p.horizon
    · rw [ite_eq_left hle, ite_eq_left hle, min_eq_right hle]
      ring
    · have hgt : p.horizon < contactTime p.horizon s a ω := not_le.mp hle
      rw [ite_eq_right hle, ite_eq_right hle, min_eq_left hgt.le, sub_self, zero_add]
  have hint1 : Integrable (fun ω ↦ G (min p.horizon (contactTime p.horizon s a ω)) - G p.horizon)
      (expMeasure 1) := by
    have hcont_proj : Continuous (fun t : ℝ ↦
        G (Set.projIcc s p.horizon hsT t) - G p.horizon) :=
      (continuousOn_iff_continuous_domRestrict.mp hG0.continuousOn).comp continuous_projIcc
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG0.continuousOn
    have hmeas_min : Measurable (fun ω ↦ min p.horizon (contactTime p.horizon s a ω)) :=
      measurable_const.min (measurable_contactTime p.horizon s a)
    have heq_comp : (fun ω ↦ G (min p.horizon (contactTime p.horizon s a ω)) - G p.horizon) =
        fun ω ↦ G (Set.projIcc s p.horizon hsT
          (min p.horizon (contactTime p.horizon s a ω))) - G p.horizon := by
      ext ω
      have hmem : min p.horizon (contactTime p.horizon s a ω) ∈ Set.Icc s p.horizon :=
        ⟨le_min hsT (contactTime_ge_of_nonneg hsT a), min_le_left _ _⟩
      rw [Set.projIcc_of_mem hsT hmem]
    rw [heq_comp]
    refine Integrable.of_bound (hcont_proj.measurable.comp hmeas_min).aestronglyMeasurable M ?_
    refine ae_of_all _ fun ω ↦ ?_
    exact hM _ (Set.projIcc s p.horizon hsT (min p.horizon (contactTime p.horizon s a ω))).2
  have hint2 : Integrable
      (fun ω ↦ if contactTime p.horizon s a ω ≤ p.horizon then G p.horizon else 0)
      (expMeasure 1) := by
    have hset : MeasurableSet { ω : ℝ | contactTime p.horizon s a ω ≤ p.horizon } :=
      (measurable_contactTime p.horizon s a) measurableSet_Iic
    exact ((integrable_const (G p.horizon)).indicator hset).congr
      (ae_of_all _ fun ω ↦ Set.indicator_apply _ _ ω)
  rw [heq_fn, integral_add hint1 hint2, hmin]
  have hconst_int : ∫ ω, (if contactTime p.horizon s a ω ≤ p.horizon then G p.horizon else 0)
      ∂(expMeasure 1) = G p.horizon * (1 - Real.exp (-cumRate a s p.horizon)) := by
    have hset : MeasurableSet { ω : ℝ | contactTime p.horizon s a ω ≤ p.horizon } :=
      (measurable_contactTime p.horizon s a) measurableSet_Iic
    have heq_ind : (fun ω ↦ if contactTime p.horizon s a ω ≤ p.horizon then G p.horizon else 0) =
        { ω : ℝ | contactTime p.horizon s a ω ≤ p.horizon }.indicator (fun _ ↦ G p.horizon) := by
      ext ω
      simp [Set.indicator_apply]
    rw [heq_ind, integral_indicator hset, setIntegral_const, smul_eq_mul,
      measureReal_contactTime_le hp hsT ha (right_mem_Icc.mpr hsT), mul_comm]
  rw [hconst_int, sub_self, zero_mul, zero_add, ← integral_exp_neg_cumRate_mul hsT ha,
    ← intervalIntegral.integral_const_mul]
  have hint_a : IntervalIntegrable (fun t ↦ G t * Real.exp (-cumRate a s t) * a t)
      volume s p.horizon := by
    have hint_exp := intervalIntegrable_exp_neg_cumRate_mul hp hsT ha
    have hG_u : ContinuousOn G (Set.uIcc s p.horizon) := by
      rw [Set.uIcc_of_le hsT]
      exact hG.continuousOn
    simpa [mul_assoc] using hint_exp.continuousOn_mul hG_u
  have hint_b : IntervalIntegrable (fun t ↦ G p.horizon * (Real.exp (-cumRate a s t) * a t))
      volume s p.horizon :=
    (intervalIntegrable_exp_neg_cumRate_mul hp hsT ha).const_mul (G p.horizon)
  have hsub_eq : ∫ t in s..p.horizon, (G t - G p.horizon) * Real.exp (-cumRate a s t) * a t =
      ∫ t in s..p.horizon,
        (G t * Real.exp (-cumRate a s t) * a t -
          G p.horizon * (Real.exp (-cumRate a s t) * a t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hsub_eq, ← intervalIntegral.integral_add (hint_a.sub hint_b) hint_b]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

end Papers.arxiv_2009_02053

end
