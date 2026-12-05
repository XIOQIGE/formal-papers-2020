module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Tzamos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Ilias Zadik, "Optimal Private Median Estimation under Minimal
   Distributional Assumptions", arXiv:2011.06202v1, https://arxiv.org/abs/2011.06202. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06202.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Cdf

/-!
# Sample-Complexity and Bound Discrepancies (`arXiv:2011.06202v1`)

Standard-Lean-axiom counterexamples and disproofs for the sample-complexity and lower-bound
statement discrepancies in Tzamos, Vlatakis-Gkaragkounis, and Zadik (`arXiv:2011.06202v1`):

## Main declarations

- `Papers.arxiv_2011_06202.midrangeEst`, `Papers.arxiv_2011_06202.midrangeEst_def`,
  `Papers.arxiv_2011_06202.midrangeAlg`, `Papers.arxiv_2011_06202.midrangeAlg_def`,
  `Papers.arxiv_2011_06202.midrangeAlg_isRandomizedAlg`: deterministic sample midrange estimator.
- `Papers.arxiv_2011_06202.erratum_uniform_midrange_beats_quad`,
  `Papers.arxiv_2011_06202.erratum_uniform_midrange_unif_witness`,
  `Papers.arxiv_2011_06202.erratum_uniform_midrange_beats_quad_sample`: refutation of `propLB1`
  at `L * r = 1 / 2` and the `Ω(r^2 log(1 / β) / α^2)` uniform-mean claim.
- `Papers.arxiv_2011_06202.twoPointDPAlg`, `Papers.arxiv_2011_06202.twoPointDPAlg_def`,
  `Papers.arxiv_2011_06202.twoPointDPAlg_isPureDPAlg`: pure `ε`-DP 1-sample two-point coin.
- `Papers.arxiv_2011_06202.erratum_propLB1_near_half`,
  `Papers.arxiv_2011_06202.erratum_propLB3_near_half`: disproofs of universal-constant lower
  bounds in `propLB1` and `propLB3` near `β = 1 / 2` (and when `R < 2 * α`).
- `Papers.arxiv_2011_06202.erratum_avgCase_threshold_needs_sq`: counterexample to the
  `n ≥ D₀ * log(1 / (L * r)) / (L * r)` average-case threshold.

## Source correspondence

- `\label{propLB1}` (`MainStatistical.tex:108-110`, `AppendixMedian.tex:336`):
  `erratum_uniform_midrange_beats_quad`, `erratum_uniform_midrange_unif_witness`,
  `erratum_uniform_midrange_beats_quad_sample`, `erratum_propLB1_near_half`.
- `\label{propLB3}` (`MainStatistical.tex:123-125`): `erratum_propLB3_near_half`.
- `\label{appendix:average-case}` (`MainAlgorithm.tex:742-745`):
  `erratum_avgCase_threshold_needs_sq`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_06202

/-! ### 1. Non-Private Midrange Estimator & `propLB1` / `AppendixMedian.tex:336` -/

section MidrangeCounterexample

/-- Sample midrange `(min x + max x) / 2` for `x : Fin n → ℝ` (`n ≥ 1`). -/
noncomputable def midrangeEst {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty x + Finset.univ.sup' Finset.univ_nonempty x) / 2

/-- Unfolding formula for `midrangeEst`. -/
lemma midrangeEst_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    midrangeEst x = (Finset.univ.inf' Finset.univ_nonempty x +
      Finset.univ.sup' Finset.univ_nonempty x) / 2 := by rw [midrangeEst]

/-- Deterministic midrange randomized-algorithm wrapper `Measure.dirac (midrangeEst x)`. -/
noncomputable def midrangeAlg {n : ℕ} [NeZero n] (x : Fin n → ℝ) : Measure ℝ :=
  Measure.dirac (midrangeEst x)

/-- Unfolding formula for `midrangeAlg`. -/
lemma midrangeAlg_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    midrangeAlg x = Measure.dirac (midrangeEst x) := by rw [midrangeAlg]

private lemma measurable_midrangeEst {n : ℕ} [NeZero n] : Measurable (midrangeEst (n := n)) := by
  have hinf : Measurable fun x : Fin n → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty x :=
    measurable_of_Ici fun t ↦ by
      rw [show (fun x : Fin n → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty x) ⁻¹' Set.Ici t =
          ⋂ i : Fin n, {x | t ≤ x i} from by ext x; simp [Finset.le_inf'_iff]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have hsup : Measurable fun x : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x :=
    measurable_of_Iic fun t ↦ by
      rw [show (fun x : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) ⁻¹' Set.Iic t =
          ⋂ i : Fin n, {x | x i ≤ t} from by ext x; simp [Finset.sup'_le_iff]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
  rw [show midrangeEst (n := n) = fun x ↦
      (Finset.univ.inf' Finset.univ_nonempty x + Finset.univ.sup' Finset.univ_nonempty x) / 2 from
    funext midrangeEst_def]
  exact (hinf.add hsup).div_const 2

/-- `midrangeAlg` is a valid measurable randomized algorithm (`IsRandomizedAlg`). -/
lemma midrangeAlg_isRandomizedAlg {n : ℕ} [NeZero n] : IsRandomizedAlg (midrangeAlg (n := n)) := by
  rw [isRandomizedAlg_iff]; refine ⟨fun x ↦ ?_, ?_⟩
  · rw [midrangeAlg_def]; infer_instance
  · rw [show midrangeAlg (n := n) = fun x ↦ Measure.dirac (midrangeEst x) from
      funext midrangeAlg_def]
    exact Measure.measurable_dirac.comp measurable_midrangeEst

/-- Refutation of `propLB1` at `L * r = 1 / 2` and `AppendixMedian.tex:336` (`Ω(r^2 log(1/β)/α^2)`):
for every `0 < L, R, r` with `L * r = 1 / 2`, every `α ∈ (0, r)`, and every `(L, R, r)`-admissible
distribution `μ`, `midrangeAlg` achieves `estRisk μ (midrangeAlg (n := n)) α ≤ 2 * (1 - α / r) ^ n ≤
2 * Real.exp (-2 * L * α * (n : ℝ))`. -/
theorem erratum_uniform_midrange_beats_quad {n : ℕ} [NeZero n] {L R r α : ℝ}
    (_hL : 0 < L) (_hR : 0 < R) (hr : 0 < r) (hLr : L * r = 1 / 2)
    (_hα0 : 0 < α) (hαr : α < r) {μ : Measure ℝ} (hμ : IsAdmissibleDist L R r μ) :
    IsRandomizedAlg (midrangeAlg (n := n)) ∧
      estRisk μ (midrangeAlg (n := n)) α ≤ 2 * (1 - α / r) ^ n ∧
      2 * (1 - α / r) ^ n ≤ 2 * Real.exp (-2 * L * α * (n : ℝ)) := by
  classical
  have hAlg : IsRandomizedAlg (midrangeAlg (n := n)) := midrangeAlg_isRandomizedAlg
  have _ := hμ.prob
  let m : ℝ := popMedian μ; let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have _ : IsProbabilityMeasure P := inferInstance
  have hIoc_ge_one : 1 ≤ μ.real (Set.Ioc (m - r) (m + r)) := by
    have h1 := hμ.measureReal_Ioc_ge (a := m - r) (b := m + r) le_rfl le_rfl (by linarith)
    linarith [show L * (m + r - (m - r)) = 1 by rw [show m + r - (m - r) = 2 * r by ring]; linarith]
  have hIcc_one : μ (Set.Icc (m - r) (m + r)) = 1 := by
    have hreal := le_antisymm measureReal_le_one
      (hIoc_ge_one.trans (measureReal_mono Set.Ioc_subset_Icc_self))
    rw [← ENNReal.ofReal_one, ← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  let A : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (m - r) (m + r)
  have hAc_zero : P (Aᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (measure_ne_top P A),
      Measure.pi_pi]; simp [hIcc_one]
  let S : Set ℝ := {ω : ℝ | α ≤ |ω - m|}
  let E : Set (Fin n → ℝ) := {x : Fin n → ℝ | α ≤ |midrangeEst x - m|}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const m))
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_midrangeEst.sub_const m))
  have hrisk_eq : estRisk μ (midrangeAlg (n := n)) α = P.real E := by
    rw [estRisk_eq_integral hAlg α, show (fun x : Fin n → ℝ ↦ (midrangeAlg (n := n) x).real S) =
        E.indicator (1 : (Fin n → ℝ) → ℝ) from funext fun x ↦ by
      rw [midrangeAlg_def, measureReal_def, Measure.dirac_apply' _ hS_meas]
      by_cases hx : x ∈ E
      · have hx' : midrangeEst x ∈ S := hx; simp [hx, hx']
      · have hx' : midrangeEst x ∉ S := hx; simp [hx, hx']]
    exact integral_indicator_one hE_meas
  let E_lo : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ici (m - r + 2 * α)
  let E_hi : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Iic (m + r - 2 * α)
  have hEA_sub : E ∩ A ⊆ E_lo ∪ E_hi := fun x ⟨hxE, hxA⟩ ↦ by
    have hinf_ge := Finset.le_inf' Finset.univ_nonempty x fun i _ ↦ (hxA i (Set.mem_univ i)).1
    have hsup_le := Finset.sup'_le Finset.univ_nonempty x fun i _ ↦ (hxA i (Set.mem_univ i)).2
    have hmid : α ≤ |midrangeEst x - m| := hxE; rw [midrangeEst_def] at hmid
    rcases le_abs.mp hmid with hpos | hneg
    · exact Or.inl fun i _ ↦ (by linarith : m - r + 2 * α ≤ _).trans
        (Finset.inf'_le x (Finset.mem_univ i))
    · exact Or.inr fun i _ ↦ (Finset.le_sup' x (Finset.mem_univ i)).trans (by linarith)
  have hPE_le : P.real E ≤ P.real E_lo + P.real E_hi := by
    have hdisj : Disjoint (E ∩ A) (E \ A) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hE_eq : P E = P (E ∩ A) := by
      conv_lhs => rw [← Set.inter_union_sdiff E A]
      rw [measure_union hdisj (hE_meas.diff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)),
        measure_mono_null (Set.sdiff_subset_compl E A) hAc_zero, add_zero]
    rw [show P.real E = P.real (E ∩ A) by rw [measureReal_def, hE_eq]; rfl]
    exact (measureReal_mono hEA_sub).trans (measureReal_union_le E_lo E_hi)
  have hL_eq : L = 1 / (2 * r) := by rw [eq_div_iff (by positivity), mul_comm, mul_assoc]; linarith
  have hμ_lo : μ.real (Set.Ici (m - r + 2 * α)) ≤ 1 - α / r := by
    have hs0 : μ.real {m - r + 2 * α} = 0 := by
      rw [measureReal_def, hμ.measure_singleton_eq_zero_of_mem ⟨by linarith, by linarith⟩,
        ENNReal.toReal_zero]
    have hdisj1 : Disjoint ({m - r + 2 * α} : Set ℝ) (Set.Ioi (m - r + 2 * α)) :=
      Set.disjoint_singleton_left.mpr (lt_irrefl _)
    have hU1 : {m - r + 2 * α} ∪ Set.Ioi (m - r + 2 * α) = Set.Ici (m - r + 2 * α) := by
      ext y; simp [le_iff_eq_or_lt, eq_comm]
    have hIoi_eq : μ.real (Set.Ici (m - r + 2 * α)) = μ.real (Set.Ioi (m - r + 2 * α)) := by
      rw [← hU1, measureReal_union hdisj1 measurableSet_Ioi, hs0, zero_add]
    have hdisj2 : Disjoint (Set.Ioc (m - r) (m - r + 2 * α)) (Set.Ioi (m - r + 2 * α)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
    have hsum_le : μ.real (Set.Ioc (m - r) (m - r + 2 * α)) + μ.real (Set.Ioi (m - r + 2 * α)) ≤
        1 := by rw [← measureReal_union hdisj2 measurableSet_Ioi]; exact measureReal_le_one
    have hleft_ge := hμ.measureReal_Ioc_ge (a := m - r) (b := m - r + 2 * α) le_rfl
      (by linarith) (by linarith)
    have heq : L * (m - r + 2 * α - (m - r)) = α / r := by rw [hL_eq]; field_simp [hr.ne']; ring
    linarith
  have hμ_hi : μ.real (Set.Iic (m + r - 2 * α)) ≤ 1 - α / r := by
    have hdisj : Disjoint (Set.Iic (m + r - 2 * α)) (Set.Ioc (m + r - 2 * α) (m + r)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2.1
    have hsum_le : μ.real (Set.Iic (m + r - 2 * α)) + μ.real (Set.Ioc (m + r - 2 * α) (m + r)) ≤
        1 := by rw [← measureReal_union hdisj measurableSet_Ioc]; exact measureReal_le_one
    have hright_ge := hμ.measureReal_Ioc_ge (a := m + r - 2 * α) (b := m + r) (by linarith)
      le_rfl (by linarith)
    have heq : L * (m + r - (m + r - 2 * α)) = α / r := by rw [hL_eq]; field_simp [hr.ne']; ring
    linarith
  have hpi_le : ∀ {T : Set ℝ}, μ.real T ≤ 1 - α / r →
      P.real (Set.univ.pi fun _ : Fin n ↦ T) ≤ (1 - α / r) ^ n := fun {T} hT ↦ by
    rw [measureReal_def, show P (Set.univ.pi fun _ : Fin n ↦ T) = (μ T) ^ n by
      rw [Measure.pi_pi]; simp, ENNReal.toReal_pow, ← measureReal_def]
    exact pow_le_pow_left₀ measureReal_nonneg hT n
  have hPE_lo := hpi_le hμ_lo; have hPE_hi := hpi_le hμ_hi
  have hexp_bound : 2 * (1 - α / r) ^ n ≤ 2 * Real.exp (-2 * L * α * (n : ℝ)) := by
    have h2L : 2 * L * α = α / r := by rw [hL_eq]; field_simp [hr.ne']
    have hpow := pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hr]; exact hαr.le)
      (by linarith [Real.add_one_le_exp (-2 * L * α)] : 1 - α / r ≤ Real.exp (-2 * L * α)) n
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ)] at hpow; linarith
  exact ⟨hAlg, by linarith, hexp_bound⟩

/-- Explicit uniform non-vacuity witness for `erratum_uniform_midrange_beats_quad`. -/
theorem erratum_uniform_midrange_unif_witness {n : ℕ} [NeZero n] {R r α : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hα0 : 0 < α) (hαr : α < r) :
    let L : ℝ := 1 / (2 * r); let μ := TauCeti.Probability.uniformMeasure (-r) r
    IsAdmissibleDist L R r μ ∧
      estRisk μ (midrangeAlg (n := n)) α ≤ 2 * Real.exp (-(α / r) * (n : ℝ)) := by
  intro L μ; have hL : 0 < L := by dsimp [L]; positivity
  have hLr : L * r = 1 / 2 := by dsimp [L]; field_simp [hr.ne']
  obtain ⟨hAdm, _⟩ := isAdmissibleDist_uniformMeasure_neg_self hL hR hr hLr.le
  have hbd := (erratum_uniform_midrange_beats_quad (n := n) hL hR hr hLr hα0 hαr hAdm).2
  have heq : -2 * L * α * (n : ℝ) = -(α / r) * (n : ℝ) := by dsimp [L]; field_simp [hr.ne']
  exact ⟨hAdm, le_trans hbd.1 (heq ▸ hbd.2)⟩

/-- Sample-complexity separation refuting `propLB1` (at `L * r = 1 / 2`) and
`AppendixMedian.tex:336`: for any `c > 0`, `β ∈ (0, 1 / 2)`, and `L, R, r > 0` with `L * r = 1 / 2`,
there exist `α ∈ (0, min r R)` and `n = k + 1 ≥ 1` where `midrangeAlg` achieves risk `≤ β` while
`n` beats both quadratic bounds. -/
theorem erratum_uniform_midrange_beats_quad_sample {L R r β c : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r = 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hc : 0 < c) :
    ∃ (α : ℝ) (k : ℕ),
      let n : ℕ := k + 1
      0 < α ∧ α < min r R ∧
      (∀ μ : Measure ℝ, IsAdmissibleDist L R r μ →
        estRisk μ (midrangeAlg (n := n)) α ≤ β) ∧
      (n : ℝ) < c * Real.log (1 / β) / (L ^ 2 * α ^ 2) ∧
      (n : ℝ) < c * r ^ 2 * Real.log (1 / β) / α ^ 2 := by
  have hlog2 : 0 < Real.log (2 / β) := Real.log_pos (by rw [lt_div_iff₀ hβ0]; linarith)
  have hlog1 : 0 < Real.log (1 / β) := Real.log_pos (by rw [lt_div_iff₀ hβ0]; linarith)
  let K : ℝ := Real.log (2 / β) / (2 * L); have hK_pos : 0 < K := div_pos hlog2 (by linarith)
  let B₁ : ℝ := c * Real.log (1 / β) / (L ^ 2 * (K + 1))
  let B₂ : ℝ := c * r ^ 2 * Real.log (1 / β) / (K + 1)
  let M : ℝ := min (min r R) (min 1 (min B₁ B₂))
  have hM_pos : 0 < M := lt_min (lt_min hr hR) (lt_min one_pos (lt_min
    (div_pos (mul_pos hc hlog1) (mul_pos (sq_pos_of_pos hL) (by linarith)))
    (div_pos (mul_pos (mul_pos hc (sq_pos_of_pos hr)) hlog1) (by linarith))))
  let α : ℝ := M / 2; have hα_pos : 0 < α := half_pos hM_pos
  have hα_min : α < min r R := (half_lt_self hM_pos).trans_le (min_le_left _ _)
  have hα_le1 : α ≤ 1 :=
    ((half_lt_self hM_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  let n : ℕ := Nat.ceil (K / α)
  have hn_pos : 1 ≤ n := by exact_mod_cast (Nat.ceil_pos.mpr (div_pos hK_pos hα_pos))
  let k : ℕ := n - 1; have hn_eq : k + 1 = n := Nat.sub_add_cancel hn_pos
  have hn_lt_div : (n : ℝ) < (K + 1) / α :=
    (Nat.ceil_lt_add_one (div_pos hK_pos hα_pos).le).trans_le (by
      rw [le_div_iff₀ hα_pos, add_mul, div_mul_cancel₀ _ hα_pos.ne', one_mul]; linarith [hα_le1])
  have hbound1 : (n : ℝ) < c * Real.log (1 / β) / (L ^ 2 * α ^ 2) := by
    have hmul : α * (L ^ 2 * (K + 1)) < c * Real.log (1 / β) := by
      rw [← lt_div_iff₀ (mul_pos (sq_pos_of_pos hL) (by linarith))]
      exact (half_lt_self hM_pos).trans_le
        (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    refine hn_lt_div.trans ?_
    rw [div_lt_div_iff₀ hα_pos (mul_pos (sq_pos_of_pos hL) (sq_pos_of_pos hα_pos))]
    nlinarith only [hmul, hα_pos]
  have hbound2 : (n : ℝ) < c * r ^ 2 * Real.log (1 / β) / α ^ 2 := by
    have hmul : α * (K + 1) < c * r ^ 2 * Real.log (1 / β) := by
      rw [← lt_div_iff₀ (by linarith)]
      exact (half_lt_self hM_pos).trans_le
        (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    refine hn_lt_div.trans ?_
    rw [div_lt_div_iff₀ hα_pos (sq_pos_of_pos hα_pos)]; nlinarith only [hmul, hα_pos]
  refine ⟨α, k, hα_pos, hα_min, fun μ hμ ↦ ?_, by rwa [hn_eq], by rwa [hn_eq]⟩
  have hmid := (erratum_uniform_midrange_beats_quad (n := k + 1) hL hR hr hLr hα_pos
    (hα_min.trans_le (min_le_left _ _)) hμ).2
  have h1 : K ≤ α * ((k + 1 : ℕ) : ℝ) := by
    rw [hn_eq, ← div_le_iff₀' hα_pos]; exact Nat.le_ceil (K / α)
  have h2 : 2 * L * K = Real.log (2 / β) := by dsimp [K]; field_simp [hL.ne']
  have harg : -2 * L * α * ((k + 1 : ℕ) : ℝ) ≤ -Real.log (2 / β) := by
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * L)]
  exact (hmid.1.trans hmid.2).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
    (by norm_num)).trans_eq (by
      rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hβ0)]; field_simp [hβ0.ne']))

end MidrangeCounterexample

/-! ### 2. Two-Point 1-Sample Estimator for `R < 2 * α` (`propLB1` & `propLB3`) -/

section TwoPointNearHalf

/-- Pure `ε`-DP 1-sample two-point biased-coin estimator on `{-R / 2, R / 2}`. -/
noncomputable def twoPointDPAlg (R ε : ℝ) (x : Fin 1 → ℝ) : Measure ℝ :=
  let p₁ : ℝ := Real.exp ε / (1 + Real.exp ε)
  let p₂ : ℝ := 1 / (1 + Real.exp ε)
  if x 0 ≤ 0 then
    ENNReal.ofReal p₁ • Measure.dirac (-R / 2) + ENNReal.ofReal p₂ • Measure.dirac (R / 2)
  else
    ENNReal.ofReal p₂ • Measure.dirac (-R / 2) + ENNReal.ofReal p₁ • Measure.dirac (R / 2)

/-- Unfolding formula for `twoPointDPAlg`. -/
lemma twoPointDPAlg_def (R ε : ℝ) (x : Fin 1 → ℝ) :
    twoPointDPAlg R ε x =
      if x 0 ≤ 0 then
        ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)) • Measure.dirac (-R / 2) +
          ENNReal.ofReal (1 / (1 + Real.exp ε)) • Measure.dirac (R / 2)
      else
        ENNReal.ofReal (1 / (1 + Real.exp ε)) • Measure.dirac (-R / 2) +
          ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)) • Measure.dirac (R / 2) := by
  rw [twoPointDPAlg]

private lemma twoPointMix_isProbabilityMeasure (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (c₁ c₂ : ℝ) :
    IsProbabilityMeasure (ENNReal.ofReal a • Measure.dirac c₁ +
      ENNReal.ofReal b • Measure.dirac c₂) := ⟨by
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩

private lemma twoPointMix_real_apply {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c₁ c₂ : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (ENNReal.ofReal a • Measure.dirac c₁ + ENNReal.ofReal b • Measure.dirac c₂).real E =
      a * E.indicator 1 c₁ + b * E.indicator 1 c₂ := by
  classical
  rw [measureReal_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' c₁ hE,
    Measure.dirac_apply' c₂ hE, smul_eq_mul, smul_eq_mul]
  by_cases h1 : c₁ ∈ E <;> by_cases h2 : c₂ ∈ E <;> simp [h1, h2, ENNReal.toReal_add, ha, hb]

private lemma twoPointDPAlg_real_apply (R ε : ℝ) (x : Fin 1 → ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    let p₁ : ℝ := Real.exp ε / (1 + Real.exp ε); let p₂ : ℝ := 1 / (1 + Real.exp ε)
    (twoPointDPAlg R ε x).real E =
      if x 0 ≤ 0 then p₁ * E.indicator 1 (-R / 2) + p₂ * E.indicator 1 (R / 2)
      else p₂ * E.indicator 1 (-R / 2) + p₁ * E.indicator 1 (R / 2) := by
  intro p₁ p₂; rw [twoPointDPAlg_def]; split_ifs <;>
    exact twoPointMix_real_apply (by positivity) (by positivity) (-R / 2) (R / 2) hE

/-- `twoPointDPAlg R ε` is measurable and pure `ε`-differentially private for all `0 ≤ ε`. -/
lemma twoPointDPAlg_isPureDPAlg (R : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsPureDPAlg (twoPointDPAlg R ε) ε := by
  let p₁ : ℝ := Real.exp ε / (1 + Real.exp ε); let p₂ : ℝ := 1 / (1 + Real.exp ε)
  have hden : 0 < 1 + Real.exp ε := by positivity
  have hp₁_nn : 0 ≤ p₁ := by positivity
  have hp₂_nn : 0 ≤ p₂ := by positivity
  have hp_sum : p₁ + p₂ = 1 := by dsimp [p₁, p₂]; field_simp [hden.ne']; ring
  have hprob : ∀ x : Fin 1 → ℝ, IsProbabilityMeasure (twoPointDPAlg R ε x) := fun x ↦ by
    rw [twoPointDPAlg_def]; split_ifs
    · exact twoPointMix_isProbabilityMeasure p₁ p₂ hp₁_nn hp₂_nn hp_sum (-R / 2) (R / 2)
    · exact twoPointMix_isProbabilityMeasure p₂ p₁ hp₂_nn hp₁_nn (by linarith) (-R / 2) (R / 2)
  have hmeas : Measurable (twoPointDPAlg R ε) := by
    rw [show twoPointDPAlg R ε = fun x ↦ if x 0 ≤ 0 then
        ENNReal.ofReal p₁ • Measure.dirac (-R / 2) + ENNReal.ofReal p₂ • Measure.dirac (R / 2)
        else ENNReal.ofReal p₂ • Measure.dirac (-R / 2) +
          ENNReal.ofReal p₁ • Measure.dirac (R / 2) from funext (twoPointDPAlg_def R ε)]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
      measurable_const measurable_const
  rw [isPureDPAlg_iff]; refine ⟨(isRandomizedAlg_iff _).mpr ⟨hprob, hmeas⟩, ?_⟩
  rw [InformationTheory.isDifferentiallyPrivate_iff]; intro x y _
  have _ := hprob x; have _ := hprob y
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]; intro E hE
  rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hstep : ∀ u v : ℝ, (u = p₁ ∨ u = p₂) → (v = p₁ ∨ v = p₂) → u ≤ Real.exp ε * v := by
    rintro u v (rfl | rfl) (rfl | rfl)
    · exact le_mul_of_one_le_left hp₁_nn h1
    · dsimp [p₁, p₂]; rw [mul_one_div]
    · exact (div_le_div_of_nonneg_right h1 hden.le).trans (le_mul_of_one_le_left hp₁_nn h1)
    · exact le_mul_of_one_le_left hp₂_nn h1
  have hle_any : ∀ a b : Fin 1 → ℝ,
      (twoPointDPAlg R ε a).real E ≤ Real.exp ε * (twoPointDPAlg R ε b).real E := fun a b ↦ by
    have hi₁ : (0 : ℝ) ≤ E.indicator 1 (-R / 2) := Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
    have hi₂ : (0 : ℝ) ≤ E.indicator 1 (R / 2) := Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
    have hpair : ∀ u₁ u₂ v₁ v₂ : ℝ, (u₁ = p₁ ∨ u₁ = p₂) → (u₂ = p₁ ∨ u₂ = p₂) →
        (v₁ = p₁ ∨ v₁ = p₂) → (v₂ = p₁ ∨ v₂ = p₂) →
        u₁ * E.indicator 1 (-R / 2) + u₂ * E.indicator 1 (R / 2) ≤
          Real.exp ε * (v₁ * E.indicator 1 (-R / 2) + v₂ * E.indicator 1 (R / 2)) :=
      fun u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ ↦
        (add_le_add (mul_le_mul_of_nonneg_right (hstep u₁ v₁ hu₁ hv₁) hi₁)
          (mul_le_mul_of_nonneg_right (hstep u₂ v₂ hu₂ hv₂) hi₂)).trans_eq (by ring)
    rw [twoPointDPAlg_real_apply R ε a hE, twoPointDPAlg_real_apply R ε b hE]
    split_ifs <;> refine hpair _ _ _ _ ?_ ?_ ?_ ?_ <;>
      (first | exact Or.inl rfl | exact Or.inr rfl)
  exact ⟨hle_any x y, hle_any y x⟩

private lemma twoPointDPAlg_estRisk_le {L R r α ε : ℝ} (hL : 0 < L) (_hR : 0 < R) (hr : 0 < r)
    (_hα0 : 0 < α) (_hαr : α < r) (hR_lt : R < 2 * α) (hε : 0 ≤ ε)
    {μ : Measure ℝ} (hμ : IsAdmissibleDist L R r μ) :
    estRisk μ (twoPointDPAlg R ε) α ≤
      1 / 2 - L * min r (α - R / 2) * ((Real.exp ε - 1) / (Real.exp ε + 1)) := by
  classical
  have _ := hμ.prob
  have hAlg : IsRandomizedAlg (twoPointDPAlg R ε) :=
    ((isPureDPAlg_iff _ _).mp (twoPointDPAlg_isPureDPAlg R hε)).1
  obtain ⟨hAlg_prob, hAlg_meas⟩ := (isRandomizedAlg_iff _).mp hAlg
  let m : ℝ := popMedian μ; let S : Set ℝ := {ω : ℝ | α ≤ |ω - m|}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const m))
  let δ : ℝ := min r (α - R / 2); have hδ_pos : 0 < δ := lt_min hr (by linarith)
  have hδ_le1 : δ ≤ r := min_le_left _ _
  have hδ_le2 : δ ≤ α - R / 2 := min_le_right _ _
  let p₁ : ℝ := Real.exp ε / (1 + Real.exp ε); let p₂ : ℝ := 1 / (1 + Real.exp ε)
  have hden : 0 < 1 + Real.exp ε := by positivity
  have hgap_nn : 0 ≤ (Real.exp ε - 1) / (Real.exp ε + 1) :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (by positivity)
  let P : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ μ
  let B : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ≤ 0}
  have hB_meas : MeasurableSet B := measurableSet_le (measurable_pi_apply 0) measurable_const
  have hside : ∀ wNeg wPos : ℝ,
      (∀ x : Fin 1 → ℝ, (twoPointDPAlg R ε x).real S ≤ if x 0 ≤ 0 then wNeg else wPos) →
      estRisk μ (twoPointDPAlg R ε) α ≤
        ProbabilityTheory.cdf μ 0 * wNeg + (1 - ProbabilityTheory.cdf μ 0) * wPos := by
    intro wNeg wPos hval
    have hsp : ∀ x : Fin 1 → ℝ, (if x 0 ≤ 0 then wNeg else wPos) =
        B.indicator (fun _ ↦ wNeg) x + Bᶜ.indicator (fun _ ↦ wPos) x := fun x ↦ by
      by_cases hx : x 0 ≤ 0 <;> simp [B, hx]
    have hB_eq : P.real B = ProbabilityTheory.cdf μ 0 := by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ μ) (0 : Fin 1)
      rw [measureReal_def, show B = (Function.eval (0 : Fin 1)) ⁻¹' Set.Iic 0 from rfl,
        hmp.measure_preimage measurableSet_Iic.nullMeasurableSet, ← measureReal_def,
        ProbabilityTheory.cdf_eq_real]
    have hInt1 : Integrable (fun x : Fin 1 → ℝ ↦ (twoPointDPAlg R ε x).real S) P :=
      Integrable.of_bound
        (((Measure.measurable_coe hS_meas).comp hAlg_meas).ennreal_toReal.aestronglyMeasurable)
        1 (ae_of_all P fun x ↦ by
          have _ := hAlg_prob x; change ‖(twoPointDPAlg R ε x).real S‖ ≤ 1
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hInt2 : Integrable (fun x : Fin 1 → ℝ ↦ if x 0 ≤ 0 then wNeg else wPos) P := by
      simp_rw [hsp]
      exact ((integrable_const wNeg).indicator hB_meas).add
        ((integrable_const wPos).indicator hB_meas.compl)
    rw [estRisk_eq_integral hAlg α]
    refine (integral_mono hInt1 hInt2 hval).trans_eq ?_
    simp_rw [hsp]; rw [integral_add ((integrable_const wNeg).indicator hB_meas)
        ((integrable_const wPos).indicator hB_meas.compl),
      integral_indicator_const _ hB_meas, integral_indicator_const _ hB_meas.compl,
      smul_eq_mul, smul_eq_mul, probReal_compl_eq_one_sub hB_meas, hB_eq]
  have hnotS : ∀ z : ℝ, m - α < z → z < m + α → z ∉ S := fun z h1 h2 hmem ↦ by
    have hlt : |z - m| < α := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    linarith [show α ≤ |z - m| from hmem]
  rcases le_or_gt m (-δ) with hm_le | hm_gt
  · have hneg := hnotS (-R / 2) (by linarith [hm_le, hδ_pos, hR_lt])
      (by linarith [hμ.med_mem.1, hR_lt])
    have h1 := hside p₂ p₁ fun x ↦ by
      rw [twoPointDPAlg_real_apply R ε x hS_meas, Set.indicator_of_notMem hneg, mul_zero, zero_add]
      by_cases hx : R / 2 ∈ S <;> split_ifs <;>
        simp [hx, p₁, p₂, div_nonneg, (Real.exp_pos ε).le, hden.le]
    have hinc := hμ.cdf_sub_cdf_ge (a := m) (b := min 0 (m + r)) (by linarith) (min_le_right _ _)
      (le_min (by linarith [hm_le, hδ_pos]) (by linarith))
    have hδ_diff : δ ≤ min 0 (m + r) - m := by
      rw [le_sub_iff_add_le]; exact le_min (by linarith [hm_le]) (by linarith [hδ_le1])
    have hL_mul := mul_le_mul_of_nonneg_left hδ_diff hL.le
    have hcdf0 : L * δ ≤ ProbabilityTheory.cdf μ 0 - 1 / 2 := by
      linarith [hL_mul, hinc, hμ.cdf_med,
        ProbabilityTheory.monotone_cdf μ (min_le_left (0 : ℝ) (m + r))]
    rw [show ProbabilityTheory.cdf μ 0 * p₂ + (1 - ProbabilityTheory.cdf μ 0) * p₁ =
        1 / 2 - (ProbabilityTheory.cdf μ 0 - 1 / 2) * ((Real.exp ε - 1) / (Real.exp ε + 1)) by
      dsimp [p₁, p₂]; field_simp [hden.ne']; ring] at h1
    linarith [mul_le_mul_of_nonneg_right hcdf0 hgap_nn]
  · rcases lt_or_ge m δ with hm_small | hm_hi
    · rw [estRisk_eq_integral hAlg α]
      have hzero : ∀ x : Fin 1 → ℝ, (twoPointDPAlg R ε x).real S = 0 := fun x ↦ by
        rw [twoPointDPAlg_real_apply R ε x hS_meas,
          Set.indicator_of_notMem (hnotS _ (by linarith [hm_small, hδ_le2])
            (by linarith [hm_gt, hδ_le2, _hR])),
          Set.indicator_of_notMem (hnotS _ (by linarith [hm_small, hδ_le2, _hR])
            (by linarith [hm_gt, hδ_le2]))]; simp
      change ∫ x : Fin 1 → ℝ, (twoPointDPAlg R ε x).real S ∂P ≤ _; simp_rw [hzero, integral_zero]
      linarith [mul_le_mul
        ((mul_le_mul_of_nonneg_left (min_le_left r (α - R / 2)) hL.le).trans hμ.Lr_le)
        ((div_le_one (by positivity)).mpr (by linarith) : (Real.exp ε - 1) / (Real.exp ε + 1) ≤ 1)
        hgap_nn (by positivity)]
    · have hpos := hnotS (R / 2) (by linarith [hμ.med_mem.2, hR_lt])
        (by linarith [hm_hi, hδ_pos, hR_lt])
      have h1 := hside p₁ p₂ fun x ↦ by
        rw [twoPointDPAlg_real_apply R ε x hS_meas, Set.indicator_of_notMem hpos,
          mul_zero, add_zero]
        by_cases hx : -R / 2 ∈ S <;> split_ifs <;>
          simp [hx, p₁, p₂, div_nonneg, (Real.exp_pos ε).le, hden.le]
      have hinc := hμ.cdf_sub_cdf_ge (a := max 0 (m - r)) (b := m) (le_max_right _ _) (by linarith)
        (max_le (by linarith [hm_hi, hδ_pos]) (by linarith))
      have hdiff : δ ≤ m - max 0 (m - r) := by
        have hmax : max 0 (m - r) ≤ m - δ := max_le (by linarith [hm_hi]) (by linarith [hδ_le1])
        linarith
      have hcdf0 : L * δ ≤ 1 / 2 - ProbabilityTheory.cdf μ 0 := by
        linarith [hinc, hμ.cdf_med, mul_le_mul_of_nonneg_left hdiff hL.le,
          ProbabilityTheory.monotone_cdf μ (le_max_left (0 : ℝ) (m - r))]
      rw [show ProbabilityTheory.cdf μ 0 * p₁ + (1 - ProbabilityTheory.cdf μ 0) * p₂ =
          1 / 2 - (1 / 2 - ProbabilityTheory.cdf μ 0) * ((Real.exp ε - 1) / (Real.exp ε + 1)) by
        dsimp [p₁, p₂]; field_simp [hden.ne']; ring] at h1
      linarith [mul_le_mul_of_nonneg_right hcdf0 hgap_nn]

private lemma twoPointDPAlg_beta_props {L r α ε : ℝ} (hL : 0 < L) (hα0 : 0 < α) (hαr : α < r)
    (hLr : L * r ≤ 1 / 2) (hε : 0 < ε) :
    let R : ℝ := (3 / 2) * α
    let β : ℝ := 1 / 2 - L * min r (α - R / 2) * ((Real.exp ε - 1) / (Real.exp ε + 1))
    0 < R ∧ α < min r R ∧ 0 < β ∧ β < 1 / 2 ∧
      ∀ μ : Measure ℝ, IsAdmissibleDist L R r μ → estRisk μ (twoPointDPAlg R ε) α ≤ β := by
  intro R β; have hR : 0 < R := mul_pos (by norm_num) hα0; have hr : 0 < r := hα0.trans hαr
  have hmin_eq : min r (α - R / 2) = α / 4 := by
    rw [show α - R / 2 = α / 4 by dsimp [R]; ring, min_eq_right (by linarith)]
  have hgap_pos : 0 < (Real.exp ε - 1) / (Real.exp ε + 1) :=
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)) (by positivity)
  have hgap_lt : (Real.exp ε - 1) / (Real.exp ε + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have hLα : L * α < 1 / 2 := (mul_lt_mul_of_pos_left hαr hL).trans_le hLr
  have hδ_lt : L * min r (α - R / 2) * ((Real.exp ε - 1) / (Real.exp ε + 1)) < 1 / 2 := by
    rw [hmin_eq]; linarith [mul_lt_mul_of_pos_left hgap_lt (by positivity : 0 < L * (α / 4))]
  exact ⟨hR, lt_min hαr (by dsimp [R]; linarith), by dsimp [β]; linarith,
    by dsimp [β]; rw [hmin_eq]; linarith [mul_pos (by positivity : 0 < L * (α / 4)) hgap_pos],
    fun μ hμ ↦ twoPointDPAlg_estRisk_le hL hR hr hα0 hαr (by dsimp [R]; linarith) hε.le hμ⟩

/-- Disproof of any universal constant in `propLB1` (`MainStatistical.tex:108-110`) near
`β = 1 / 2`. -/
theorem erratum_propLB1_near_half (c : ℝ) (hc : 0 < c) (r α : ℝ)
    (hα0 : 0 < α) (hαr : α < r) :
    ∃ (L R β : ℝ) (A : (Fin 1 → ℝ) → Measure ℝ),
      0 < L ∧ 0 < R ∧ L * r ≤ 1 / 2 ∧ α < min r R ∧ 0 < β ∧ β < 1 / 2 ∧
      IsRandomizedAlg A ∧
      (∀ μ : Measure ℝ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) ∧
      (1 : ℝ) < c * Real.log (1 / β) / (L ^ 2 * α ^ 2) := by
  have hr : 0 < r := hα0.trans hαr
  let R : ℝ := (3 / 2) * α; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L₀ : ℝ := Real.sqrt (c * Real.log 2) / (2 * α); let L : ℝ := min (1 / (2 * r)) L₀
  have hL_pos : 0 < L := lt_min (by positivity)
    (div_pos (Real.sqrt_pos.mpr (mul_pos hc hlog2)) (mul_pos two_pos hα0))
  have hLr : L * r ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * r)) L₀) hr.le,
      show (1 / (2 * r)) * r = 1 / 2 by field_simp [hr.ne']]
  obtain ⟨hR, hα_min, hβ_pos, hβ_half, hRisk⟩ := twoPointDPAlg_beta_props hL_pos hα0 hαr hLr one_pos
  let β : ℝ := 1 / 2 - L * min r (α - R / 2) * ((Real.exp 1 - 1) / (Real.exp 1 + 1))
  refine ⟨L, R, β, twoPointDPAlg R 1, hL_pos, hR, hLr, hα_min, hβ_pos, hβ_half,
    ((isPureDPAlg_iff _ _).mp (twoPointDPAlg_isPureDPAlg R zero_le_one)).1, hRisk, ?_⟩
  have hLα_sq : L ^ 2 * α ^ 2 ≤ (c * Real.log 2) / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * r)) L₀) hα0.le
    have h2 : L ^ 2 * α ^ 2 ≤ (L₀ * α) ^ 2 := by
      linarith [sq_le_sq' (by nlinarith only [h1, hL_pos, hα0]) h1,
        show (L * α) ^ 2 = L ^ 2 * α ^ 2 by ring]
    rw [show L₀ * α = Real.sqrt (c * Real.log 2) / 2 by dsimp [L₀]; field_simp [hα0.ne'],
      div_pow, Real.sq_sqrt (mul_pos hc hlog2).le] at h2; linarith
  have hlog_gt : Real.log 2 < Real.log (1 / β) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hβ_pos]; linarith)
  rw [lt_div_iff₀ (mul_pos (sq_pos_of_pos hL_pos) (sq_pos_of_pos hα0)), one_mul]
  calc L ^ 2 * α ^ 2 ≤ (c * Real.log 2) / 4 := hLα_sq
    _ < c * Real.log 2 := by linarith [mul_pos hc hlog2]
    _ < c * Real.log (1 / β) := mul_lt_mul_of_pos_left hlog_gt hc

/-- Disproof of any universal constant in `propLB3` (`MainStatistical.tex:123-125`) when
`R < 2 * α`. -/
theorem erratum_propLB3_near_half (c ε : ℝ) (hc : 0 < c) (hε0 : 0 < ε) (_hε1 : ε < 1)
    (r α : ℝ) (hα0 : 0 < α) (hαr : α < r) :
    ∃ (L R β : ℝ) (A : (Fin 1 → ℝ) → Measure ℝ),
      0 < L ∧ 0 < R ∧ R = (3 / 2) * α ∧ L * r ≤ 1 / 2 ∧ α < min r R ∧ 0 < β ∧ β < 1 / 2 ∧
      IsPureDPAlg A ε ∧
      (∀ μ : Measure ℝ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) ∧
      minimaxRisk 1 ε L R r α ≤ β ∧
      (1 : ℝ) < c * Real.log (R / α + 1) / (ε * L * r) := by
  let R : ℝ := (3 / 2) * α; have hr : 0 < r := hα0.trans hαr
  have hlog52 : 0 < Real.log (5 / 2) := Real.log_pos (by norm_num)
  let L₁ : ℝ := c * Real.log (5 / 2) / (2 * ε * r); let L : ℝ := min (1 / (2 * r)) L₁
  have hL_pos : 0 < L := lt_min (by positivity) (div_pos (mul_pos hc hlog52) (by positivity))
  have hLr : L * r ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * r)) L₁) hr.le,
      show (1 / (2 * r)) * r = 1 / 2 by field_simp [hr.ne']]
  obtain ⟨hR, hα_min, hβ_pos, hβ_half, hRisk⟩ := twoPointDPAlg_beta_props hL_pos hα0 hαr hLr hε0
  let β : ℝ := 1 / 2 - L * min r (α - R / 2) * ((Real.exp ε - 1) / (Real.exp ε + 1))
  have hDP := twoPointDPAlg_isPureDPAlg R hε0.le
  refine ⟨L, R, β, twoPointDPAlg R ε, hL_pos, hR, rfl, hLr, hα_min, hβ_pos, hβ_half, hDP, hRisk,
    minimaxRisk_le_of_exists hL_pos hR hr hLr ⟨twoPointDPAlg R ε, hDP, hRisk⟩, ?_⟩
  rw [show R / α + 1 = 5 / 2 by dsimp [R]; field_simp [hα0.ne']; ring,
    lt_div_iff₀ (by positivity), one_mul]
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * r)) L₁) hr.le) hε0.le
  have h2 : ε * L₁ * r = c * Real.log (5 / 2) / 2 := by dsimp [L₁]; field_simp [hε0.ne', hr.ne']
  linarith [mul_pos hc hlog52]

end TwoPointNearHalf

/-! ### 3. Average-Case Threshold `1 / (L r)` vs `1 / (L^2 r^2)` (`MainAlgorithm.tex:743`) -/

section AvgCaseThreshold

private lemma sum_choose_upper_half_odd (m : ℕ) :
    let n : ℕ := 2 * m + 1
    ∑ k ∈ Finset.Icc (m + 1) n, (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n = 1 / 2 := by
  intro n
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) n) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have hsplit := Finset.sum_union hdisj (f := fun k ↦ (n.choose k : ℝ))
  rw [show Finset.range (m + 1) ∪ Finset.Icc (m + 1) n = Finset.range (n + 1) by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega,
    show ∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ) = (4 : ℝ) ^ m from by
      exact_mod_cast Nat.sum_range_choose_halfway m,
    show ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n from by
      exact_mod_cast Nat.sum_range_choose n] at hsplit
  have h2n : (2 : ℝ) ^ n = 2 * (4 : ℝ) ^ m := by dsimp [n]; rw [pow_succ', pow_mul]; norm_num
  rw [← Finset.sum_mul,
    show ∑ k ∈ Finset.Icc (m + 1) n, (n.choose k : ℝ) = (4 : ℝ) ^ m by linarith [hsplit, h2n],
    one_div_pow, h2n]
  field_simp

private lemma sum_range_choose_pascal (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * f k =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (f k + f (k + 1)) := by
  rw [Finset.sum_range_succ' (fun k ↦ ((n + 1).choose k : ℝ) * f k) (n + 1)]
  have hzero : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) * f (k + 1) =
      ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * f (k + 1) := by
    rw [Finset.sum_range_succ]; simp [Nat.choose_succ_self]
  have h1 : ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℝ) * f (k + 1) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f (k + 1) +
        ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * f (k + 1) := by
    rw [← hzero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ n k]; push_cast; ring
  have h3 := Finset.sum_range_succ' (fun k ↦ (n.choose k : ℝ) * f k) n
  simp only [mul_add, Finset.sum_add_distrib, Nat.choose_zero_right, Nat.cast_one, one_mul] at *
  linarith

private lemma sum_sq_dev_choose_half (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) - (n : ℝ) / 2) ^ 2 * ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n) = (n : ℝ) / 4 := by
  induction n with
  | zero => simp
  | succ m ih =>
    let f : ℕ → ℝ := fun k ↦ ((k : ℝ) - ((m + 1 : ℕ) : ℝ) / 2) ^ 2
    have hcomb : ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * f k =
        2 * (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((k : ℝ) - (m : ℝ) / 2) ^ 2) +
          (1 / 2) * (2 : ℝ) ^ m := by
      rw [sum_range_choose_pascal m f, Finset.mul_sum,
        ← show (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ)) = (2 : ℝ) ^ m from by
          exact_mod_cast Nat.sum_range_choose m,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; push_cast; ring
    change ∑ k ∈ Finset.range (m + 2), f k * (((m + 1).choose k : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) = _
    rw [show ∑ k ∈ Finset.range (m + 2), f k * (((m + 1).choose k : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) =
        (∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * f k) * (1 / 2 : ℝ) ^ (m + 1) from by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring, hcomb, pow_succ, add_mul,
      show (2 * ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * ((k : ℝ) - (m : ℝ) / 2) ^ 2) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) =
          ∑ k ∈ Finset.range (m + 1),
            ((k : ℝ) - (m : ℝ) / 2) ^ 2 * ((m.choose k : ℝ) * (1 / 2 : ℝ) ^ m) from by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring, ih,
      show (1 / 2 : ℝ) * (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) =
          ((2 : ℝ) * (1 / 2 : ℝ)) ^ m * (1 / 4 : ℝ) by rw [mul_pow]; ring]
    norm_num; ring

private lemma binom_tail_lower_bound (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hnd2 : ((2 * m + 1 : ℕ) : ℝ) * δ ^ 2 ≤ 1 / 64) :
    let n : ℕ := 2 * m + 1; let p : ℝ := 1 / 2 - δ
    (1 / 8 : ℝ) ≤ ∑ k ∈ Finset.Icc (m + 1) n,
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  intro n p; have hn_pos : 1 ≤ n := by omega
  let f : ℕ → ℝ := fun k ↦ ((k : ℝ) - (n : ℝ) / 2) ^ 2 * ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n)
  have hsymm_var : ∑ k ∈ Finset.Icc (m + 1) n, f k = (n : ℝ) / 8 := by
    have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) n) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    have htot :
        ∑ k ∈ Finset.range (m + 1), f k + ∑ k ∈ Finset.Icc (m + 1) n, f k = (n : ℝ) / 4 := by
      rw [← Finset.sum_union hdisj,
        show Finset.range (m + 1) ∪ Finset.Icc (m + 1) n = Finset.range (n + 1) by
          ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega]
      exact sum_sq_dev_choose_half n
    have hsym : ∑ k ∈ Finset.range (m + 1), f k = ∑ k ∈ Finset.Icc (m + 1) n, f k := by
      refine Finset.sum_bij (fun k _ ↦ n - k)
        (fun k hk ↦ Finset.mem_Icc.mpr (by simp only [Finset.mem_range] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_range] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hj; omega),
          by simp only [Finset.mem_Icc] at hj; omega⟩) fun k hk ↦ ?_
      have hle : k ≤ n := by simp only [Finset.mem_range] at hk; omega
      dsimp [f]; rw [Nat.choose_symm hle, Nat.cast_sub hle,
        show ((n : ℝ) - (k : ℝ) - (n : ℝ) / 2) ^ 2 = ((k : ℝ) - (n : ℝ) / 2) ^ 2 by ring]
    linarith
  let S_good := (Finset.Icc (m + 1) n).filter fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) / 2) ^ 2 ≤ (n : ℝ)
  let S_bad := (Finset.Icc (m + 1) n).filter fun k : ℕ ↦ (n : ℝ) < ((k : ℝ) - (n : ℝ) / 2) ^ 2
  have hbad_bound : ∑ k ∈ S_bad, (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 / 8 := by
    have h1 : (n : ℝ) * ∑ k ∈ S_bad, (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n ≤ ∑ k ∈ S_bad, f k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
        (Finset.mem_filter.mp hk).2.le (by positivity)
    have h2 : ∑ k ∈ S_bad, f k ≤ (n : ℝ) / 8 := hsymm_var ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    exact le_of_mul_le_mul_left (a := (n : ℝ)) (by linarith only [h1, h2]) (by positivity)
  have hgood_bound : (3 / 8 : ℝ) ≤ ∑ k ∈ S_good, (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc (m + 1) n)
      (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) / 2) ^ 2 ≤ (n : ℝ)) (fun k ↦ (n.choose k : ℝ) * (1 / 2) ^ n)
    simp only [not_le] at hsplit; linarith only [hbad_bound, hsplit, sum_choose_upper_half_odd m]
  have hδ_le_eighth : δ ≤ 1 / 8 := (sq_le_sq₀ hδ0.le (by norm_num)).mp (by
    linarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast hn_pos : (1 : ℝ) ≤ n)
      (sq_nonneg δ), hnd2] : δ ^ 2 ≤ (1 / 8 : ℝ) ^ 2)
  have hratio : ∀ k ∈ S_good, (15 / 32 : ℝ) * ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n) ≤
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    intro k hk
    obtain ⟨⟨hk_lo, hk_hi⟩, hk_sq⟩ := (Finset.mem_filter.mp hk).imp Finset.mem_Icc.mp id
    let t : ℕ := 2 * k - n; have hk_eq : k = (n - k) + t := by omega
    have hprod_eq : p ^ k * (1 - p) ^ (n - k) =
        (1 / 2 : ℝ) ^ n * (1 - 4 * δ ^ 2) ^ (n - k) * (1 - 2 * δ) ^ t := by
      have hp1 : p = (1 / 2 : ℝ) * (1 - 2 * δ) := by dsimp [p]; ring
      have hp2 : 1 - p = (1 / 2 : ℝ) * (1 + 2 * δ) := by dsimp [p]; ring
      calc p ^ k * (1 - p) ^ (n - k)
          = ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n - k)) *
              (((1 - 2 * δ) ^ (n - k) * (1 + 2 * δ) ^ (n - k)) * (1 - 2 * δ) ^ t) := by
            rw [hp2, hp1, mul_pow, mul_pow]; nth_rw 2 [hk_eq]; rw [pow_add]; ring
        _ = (1 / 2 : ℝ) ^ n * (1 - 4 * δ ^ 2) ^ (n - k) * (1 - 2 * δ) ^ t := by
            rw [← pow_add, show k + (n - k) = n by omega, ← mul_pow,
              show (1 - 2 * δ) * (1 + 2 * δ) = 1 - 4 * δ ^ 2 by ring, ← mul_assoc]
    have h1_4δ : (15 / 16 : ℝ) ≤ (1 - 4 * δ ^ 2) ^ (n - k) := by
      have hb := one_add_mul_le_pow (by nlinarith only [hδ_le_eighth, hδ0] : -2 ≤ -(4 * δ ^ 2))
        (n - k)
      have hnk := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k :
        ((n - k : ℕ) : ℝ) ≤ n) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg δ))
      rw [sub_eq_add_neg]; linarith only [hb, hnk, hnd2]
    have ht_δ_le : (t : ℝ) * δ ≤ 1 / 4 := (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg t) hδ0.le)
      (by norm_num)).mp (by
        rw [show (t : ℝ) = 2 * ((k : ℝ) - (n : ℝ) / 2) by
          dsimp [t]; rw [Nat.cast_sub (by omega)]; push_cast; ring, mul_pow]
        linarith only [mul_le_mul_of_nonneg_right hk_sq (sq_nonneg δ), hnd2])
    have h1_2δ : (1 / 2 : ℝ) ≤ (1 - 2 * δ) ^ t := by
      have hb := one_add_mul_le_pow (by linarith only [hδ_le_eighth] : -2 ≤ -(2 * δ)) t
      rw [sub_eq_add_neg]; linarith only [hb, ht_δ_le]
    have hprod_lb : (15 / 32 : ℝ) * (1 / 2 : ℝ) ^ n ≤ p ^ k * (1 - p) ^ (n - k) := by
      rw [hprod_eq, mul_assoc]
      calc (15 / 32 : ℝ) * (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * ((15 / 16) * (1 / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul h1_4δ h1_2δ (by norm_num) (by positivity)) (by positivity)
    rw [show (15 / 32 : ℝ) * ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n) =
        (n.choose k : ℝ) * ((15 / 32 : ℝ) * (1 / 2 : ℝ) ^ n) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod_lb (Nat.cast_nonneg _)
  have h1 : (1 / 8 : ℝ) ≤ (15 / 32 : ℝ) * ∑ k ∈ S_good, (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n := by
    linarith only [hgood_bound]
  have h2 : (15 / 32 : ℝ) * ∑ k ∈ S_good, (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n ≤
      ∑ k ∈ S_good, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hratio
  exact (h1.trans h2).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (by change 0 ≤ 1 / 2 - δ; linarith) _))
      (pow_nonneg (by change 0 ≤ 1 - (1 / 2 - δ); linarith) _))

private lemma pi_count_mem_eq_binom {n : ℕ} {μ : Measure ℝ} (hprob : IsProbabilityMeasure μ)
    {U : Set ℝ} [∀ x : ℝ, Decidable (x ∈ U)] (hU : MeasurableSet U) (k : ℕ) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
    P.real {X : Fin n → ℝ | (Finset.univ.filter fun i : Fin n ↦ X i ∈ U).card = k} =
      (n.choose k : ℝ) * (μ.real U) ^ k * (1 - μ.real U) ^ (n - k) := by
  intro P; have _ := hprob
  let cyl : Finset (Fin n) → Set (Fin n → ℝ) := fun s ↦ Set.univ.pi fun i ↦ if i ∈ s then U else Uᶜ
  have hcyl_prob : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      P (cyl s) = (μ U) ^ k * (μ (Uᶜ)) ^ (n - k) := fun s hs ↦ by
    have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    rw [Measure.pi_pi, ← Finset.prod_mul_prod_compl s]; congr 1
    · rw [Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_left hi], Finset.prod_const, hcard]
    · rw [Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_compl.mp hi)],
        Finset.prod_const, Finset.card_compl, Fintype.card_fin, hcard]
  have hset_eq : {X : Fin n → ℝ | (Finset.univ.filter fun i : Fin n ↦ X i ∈ U).card = k} =
      ⋃ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, cyl s := by
    ext X; simp only [Set.mem_ofPred, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, cyl, Set.mem_univ_pi]
    refine ⟨fun hc ↦ ⟨Finset.univ.filter fun i ↦ X i ∈ U, hc,
      fun i ↦ by by_cases h : X i ∈ U <;> simp [h]⟩, fun ⟨s, hs, hX⟩ ↦ ?_⟩
    rw [show (Finset.univ.filter fun i : Fin n ↦ X i ∈ U) = s from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases his : i ∈ s <;> [simpa [his] using hX i; simpa [his] using hX i], hs]
  have hdisj : ((Finset.univ : Finset (Fin n)).powersetCard k :
      Set (Finset (Fin n))).PairwiseDisjoint cyl := fun s₁ _ s₂ _ hne ↦ by
    rw [ne_eq, Finset.ext_iff, not_forall] at hne; obtain ⟨i, hi⟩ := hne
    rw [Function.onFun, Set.disjoint_left]; intro X h1 h2
    have hi1 := h1 i (Set.mem_univ i); have hi2 := h2 i (Set.mem_univ i); dsimp only at hi1 hi2
    by_cases h1' : i ∈ s₁ <;> by_cases h2' : i ∈ s₂ <;> simp_all
  rw [measureReal_def,
    show P {X : Fin n → ℝ | (Finset.univ.filter fun i : Fin n ↦ X i ∈ U).card = k} =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, P (cyl s) from by
      rw [hset_eq, ← measure_biUnion_finset hdisj
        (fun s _ ↦ MeasurableSet.univ_pi fun i ↦ by split_ifs <;> [exact hU; exact hU.compl])],
    Finset.sum_congr rfl hcyl_prob, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def,
    probReal_compl_eq_one_sub hU, mul_assoc]

private lemma four_le_sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2m : 2 * m + 1 ≤ m ^ 2 := by nlinarith only [hm]
    calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      _ ≤ 2 ^ m + 2 ^ m := by linarith
      _ = 2 ^ (m + 1) := by ring

private lemma avgCase_params_bounds (D₀ M : ℝ) (hD₀ : 0 < D₀) :
    ∃ k₀ m : ℕ,
      let L : ℝ := (1 / 2 : ℝ) ^ k₀; let n : ℕ := 2 * m + 1
      0 < L ∧ L ≤ 1 / 16 ∧ D₀ * Real.log (1 / (L * 1)) / (L * 1) ≤ (n : ℝ) ∧
      (n : ℝ) * (L / 2) ^ 2 ≤ 1 / 64 ∧
      M * (n : ℝ) * Real.log (n : ℝ) < (1 / 16 : ℝ) * (n : ℝ) ^ 4 := by
  let S₀ : ℝ := 16 * max M 1 + 1
  have hS₀_pos : 0 < S₀ := by dsimp [S₀]; linarith [le_max_right M 1]
  let k₀ : ℕ := Nat.ceil (32 * (D₀ + S₀) + 10)
  have hk₀_ge : 4 ≤ k₀ := by
    exact_mod_cast (by linarith : (4 : ℝ) ≤ 32 * (D₀ + S₀) + 10).trans (Nat.le_ceil _)
  let L : ℝ := (1 / 2 : ℝ) ^ k₀; have hL_pos : 0 < L := by dsimp [L]; positivity
  have hL_le : L ≤ 1 / 16 := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk₀_ge
    dsimp [L]; rw [one_div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_num at hpow; linarith
  let m : ℕ := Nat.ceil ((D₀ * (k₀ : ℝ) + S₀) / (2 * L)); let n : ℕ := 2 * m + 1
  have hn_eq : (n : ℝ) = 2 * (m : ℝ) + 1 := by push_cast [n]; ring
  have hn_ge_KS : (D₀ * (k₀ : ℝ) + S₀) / L ≤ (n : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((D₀ * (k₀ : ℝ) + S₀) / (2 * L)))
      (by positivity : 0 ≤ 2 * L)
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    have h3 : D₀ * (k₀ : ℝ) + S₀ ≤ (n : ℝ) * L := by
      rw [hn_eq, add_mul]; linarith [hL_pos, show 2 * (m : ℝ) * L = (m : ℝ) * (2 * L) by ring]
    exact (div_le_iff₀ hL_pos).mpr h3
  have hn_ge_S₀ : S₀ ≤ (n : ℝ) := ((le_div_iff₀ hL_pos).mpr (by
    have := mul_le_mul_of_nonneg_left (by linarith : L ≤ 1) hS₀_pos.le
    linarith [mul_nonneg hD₀.le (Nat.cast_nonneg k₀)])).trans hn_ge_KS
  have hn_thresh : D₀ * Real.log (1 / (L * 1)) / (L * 1) ≤ (n : ℝ) := by
    have hlog_le : Real.log (1 / (L * 1)) ≤ (k₀ : ℝ) := by
      rw [show 1 / (L * 1) = (2 : ℝ) ^ k₀ by dsimp [L]; rw [mul_one, one_div_pow, one_div_one_div],
        Real.log_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k₀)
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
    rw [mul_one] at hlog_le ⊢
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hD₀.le) hL_pos.le).trans
      ((div_le_div_of_nonneg_right (by linarith [hS₀_pos]) hL_pos.le).trans hn_ge_KS)
  have hnd2_le : (n : ℝ) * (L / 2) ^ 2 ≤ 1 / 64 := by
    have hn_ub : (n : ℝ) ≤ (D₀ * (k₀ : ℝ) + S₀) / L + 3 := by
      have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity :
        0 ≤ (D₀ * (k₀ : ℝ) + S₀) / (2 * L))) (by positivity : 0 < 2 * L)
      rw [add_mul, div_mul_cancel₀ _ (by positivity)] at hmul
      have hdiv := div_le_div_of_nonneg_right (by
        linarith [hmul, show 2 * (m : ℝ) * L = (m : ℝ) * (2 * L) by ring] :
        2 * (m : ℝ) * L ≤ D₀ * (k₀ : ℝ) + S₀ + 2 * L) hL_pos.le
      rw [mul_div_cancel_right₀ _ hL_pos.ne', add_div, mul_div_cancel_right₀ _ hL_pos.ne'] at hdiv
      linarith [hn_eq]
    have hk0_pos : (0 : ℝ) < k₀ := by exact_mod_cast (by omega : 0 < k₀)
    have hk_bound : 32 * (D₀ + S₀) + 10 ≤ (k₀ : ℝ) := Nat.le_ceil _
    have hL_inv : L ≤ 1 / (k₀ : ℝ) ^ 2 := by
      dsimp [L]; rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      exact_mod_cast four_le_sq_le_two_pow k₀ hk₀_ge
    have hD_term : D₀ * (k₀ : ℝ) * L ≤ 1 / 32 := by
      have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hL_inv hk0_pos.le).trans_eq
        (by field_simp [hk0_pos.ne'] : (k₀ : ℝ) * (1 / (k₀ : ℝ) ^ 2) = 1 / (k₀ : ℝ))) hD₀.le
      have h2 : D₀ * (1 / (k₀ : ℝ)) ≤ 1 / 32 := by rw [mul_one_div, div_le_iff₀ hk0_pos]; linarith
      linarith
    have hS_term : (S₀ + 3 * L) * L ≤ 1 / 32 := by
      have h4 : (4 : ℝ) ≤ k₀ := by exact_mod_cast hk₀_ge
      have hk_sq : 4 * (k₀ : ℝ) ≤ (k₀ : ℝ) ^ 2 := by nlinarith only [h4, hk0_pos]
      refine (mul_le_mul_of_nonneg_left hL_inv (by positivity)).trans ?_
      rw [mul_one_div, div_le_iff₀ (sq_pos_of_pos hk0_pos)]
      linarith only [hk_sq, hk_bound, hD₀, hS₀_pos, hL_le]
    have hmul := mul_le_mul_of_nonneg_right hn_ub (by positivity : 0 ≤ (L / 2) ^ 2)
    rw [show ((D₀ * (k₀ : ℝ) + S₀) / L + 3) * (L / 2) ^ 2 =
        (D₀ * (k₀ : ℝ) * L + (S₀ + 3 * L) * L) / 4 by field_simp [hL_pos.ne']; ring] at hmul
    linarith
  have hM_bound : M * (n : ℝ) * Real.log (n : ℝ) < (1 / 16 : ℝ) * (n : ℝ) ^ 4 := by
    have hn_gt0 : (0 : ℝ) < n := by dsimp [S₀] at hn_ge_S₀; linarith [le_max_right M 1]
    have hn_ge1 : (1 : ℝ) ≤ n := by dsimp [S₀] at hn_ge_S₀; linarith [le_max_right M 1]
    have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_gt0]
    have hM_lt : max M 1 < (n : ℝ) / 16 := by dsimp [S₀] at hn_ge_S₀; linarith
    calc M * (n : ℝ) * Real.log (n : ℝ)
        ≤ max M 1 * (n : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left M 1) hn_gt0.le) (Real.log_nonneg hn_ge1)
      _ ≤ max M 1 * (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hlog_n (by positivity)
      _ = max M 1 * (n : ℝ) ^ 2 := by ring
      _ < ((n : ℝ) / 16) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hM_lt (sq_pos_of_pos hn_gt0)
      _ = (1 / 16 : ℝ) * (n : ℝ) ^ 3 := by ring
      _ ≤ (1 / 16 : ℝ) * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_left
          (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hn_ge1) (by norm_num)
  exact ⟨k₀, m, hL_pos, hL_le, hn_thresh, hnd2_le, hM_bound⟩

private lemma uniformMeasure_restrict_Icc {a b : ℝ} :
    (TauCeti.Probability.uniformMeasure a b).restrict (Set.Icc a b) =
      (volume.restrict (Set.Icc a b)).withDensity fun _ ↦ ENNReal.ofReal ((b - a)⁻¹) := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  have h1 : volume.withDensity (fun x ↦ pdf.uniformPDF (Set.Ioc a b) x volume) =
      volume.withDensity ((Set.Icc a b).indicator fun _ ↦ ENNReal.ofReal (b - a)⁻¹) := by
    refine withDensity_congr_ae ?_
    filter_upwards [(Ioc_ae_eq_Icc (a := a) (b := b)).mem_iff] with x hx
    rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
    by_cases hx_cc : x ∈ Set.Icc a b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem (hx.mpr hx_cc), Set.indicator_of_mem hx_cc]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem (fun h ↦ hx_cc (hx.mp h)),
        Set.indicator_of_notMem hx_cc, ENNReal.ofReal_zero]
  rw [h1, restrict_withDensity measurableSet_Icc]
  exact withDensity_congr_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; rw [Set.indicator_of_mem hx])

/-- Refutation of the `n ≥ D₀ * log(1 / (L * r)) / (L * r)` average-case threshold in
`MainAlgorithm.tex:743`. -/
theorem erratum_avgCase_threshold_needs_sq (D₀ M : ℝ) (hD₀ : 0 < D₀) :
    ∃ (L R r : ℝ) (k : ℕ) (μ : Measure ℝ),
      let n : ℕ := k + 1
      0 < L ∧ 0 < R ∧ 0 < r ∧ L * r ≤ 1 / 2 ∧ IsAdmissibleDist L R r μ ∧
      (n : ℝ) ≥ D₀ * Real.log (1 / (L * r)) / (L * r) ∧
      (1 / 16 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ μ).real
        {X | leftMedian X ∉ Set.Icc (-R - r / 2) (R + r / 2)} ∧
      M * (n : ℝ) * Real.log (n : ℝ) < (1 / 16 : ℝ) * (n : ℝ) ^ 4 := by
  classical
  obtain ⟨k₀, m, hL_pos, hL_le, hn_thresh, hnd2_le, hM_bound⟩ := avgCase_params_bounds D₀ M hD₀
  let r : ℝ := 1; let R : ℝ := 1 / 4; let L : ℝ := (1 / 2 : ℝ) ^ k₀; let n : ℕ := 2 * m + 1
  have hLr_le : L * r ≤ 1 / 2 := by dsimp [r]; linarith
  let ν := TauCeti.Probability.uniformMeasure (R - r) (R + r)
  let μ : Measure ℝ := ENNReal.ofReal (1 / 2 - L * r) • Measure.dirac (-2 * r) +
    ENNReal.ofReal (1 / 2 - L * r) • Measure.dirac (3 * r) + ENNReal.ofReal (2 * L * r) • ν
  have hunif_lt : R - r < R + r := by norm_num [R, r]
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hunif_lt
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one, measure_univ]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by positivity),
      show (1 / 2 - L * r) + (1 / 2 - L * r) + 2 * L * r = 1 by ring, ENNReal.ofReal_one]⟩
  have hcdf_R : ProbabilityTheory.cdf μ R = 1 / 2 := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
    simp only [μ, add_apply, smul_apply, smul_eq_mul]
    have hu : ν (Set.Iic R) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def,
        ← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure hunif_lt R,
        ite_eq_right (by norm_num [R, r] : ¬ R ≤ R - r),
        ite_eq_right (by norm_num [R, r] : ¬ R + r ≤ R)]; norm_num [R, r]
    rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (by norm_num [R, r]),
      Pi.one_apply, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (by norm_num [R, r]), hu, mul_one, mul_zero, add_zero,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by linarith) (by positivity),
      ENNReal.toReal_ofReal (by linarith)]; ring
  have hdens_μ : ∃ f : ℝ → ℝ, Measurable f ∧ (∀ u ∈ Set.Icc (R - r) (R + r), L ≤ f u) ∧
      μ.restrict (Set.Icc (R - r) (R + r)) =
        (volume.restrict (Set.Icc (R - r) (R + r))).withDensity fun u ↦ ENNReal.ofReal (f u) := by
    refine ⟨fun _ ↦ L, measurable_const, fun _ _ ↦ le_rfl, ?_⟩
    have hdz : ∀ c ∉ Set.Icc (R - r) (R + r),
        (Measure.dirac c).restrict (Set.Icc (R - r) (R + r)) = 0 := fun c hc ↦ by
      ext s hs; rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter measurableSet_Icc)]
      by_cases hm : c ∈ s ∩ Set.Icc (R - r) (R + r) <;> [exact absurd hm.2 hc; simp [hm]]
    simp only [μ, Measure.restrict_add, Measure.restrict_smul]
    rw [hdz _ (by norm_num [R, r]), hdz _ (by norm_num [R, r]), smul_zero, zero_add, zero_add,
      uniformMeasure_restrict_Icc, ← withDensity_smul _ measurable_const]
    exact withDensity_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [R, r]; ring)
  obtain ⟨hAdm, _⟩ := isAdmissibleDist_of_median (R := R) (r := r) (m := R) hL_pos
    (by norm_num [R]) (by norm_num [r]) hLr_le ⟨by norm_num [R], by norm_num [R]⟩ hcdf_R hdens_μ
  let U : Set ℝ := Set.Ioi (R + r / 2); have hU_meas : MeasurableSet U := measurableSet_Ioi
  have hμ_U : μ.real U = 1 / 2 - L / 2 := by
    rw [measureReal_def]; simp only [μ, U, add_apply, smul_apply, smul_eq_mul]
    have hu : ν (Set.Ioi (R + r / 2)) = ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def,
        Measure.measureReal_Ioi_eq_one_sub_cdf,
        TauCeti.Probability.cdf_uniformMeasure hunif_lt (R + r / 2),
        ite_eq_right (by norm_num [R, r] : ¬ R + r / 2 ≤ R - r),
        ite_eq_right (by norm_num [R, r] : ¬ R + r ≤ R + r / 2)]; norm_num [R, r]
    rw [Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem (by norm_num [R, r]),
      Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_mem (by norm_num [R, r]),
      Pi.one_apply, hu, mul_zero, zero_add, mul_one, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by linarith) (by positivity), ENNReal.toReal_ofReal (by linarith)]
    dsimp [r]; ring
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hset_sub : (⋃ k ∈ Finset.Icc (m + 1) n,
      {X : Fin n → ℝ | (Finset.univ.filter fun i : Fin n ↦ X i ∈ U).card = k}) ⊆
      {X : Fin n → ℝ | leftMedian X ∉ Set.Icc (-R - r / 2) (R + r / 2)} := fun X hX hmem ↦ by
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred] at hX
    obtain ⟨k, ⟨hk_lo, _⟩, hk_eq⟩ := hX
    have hle := (leftMedian_le_iff X (R + r / 2)).mp hmem.2
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ X i ≤ R + r / 2)
        (Finset.univ.filter fun i : Fin n ↦ X i ∈ U) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Set.mem_Ioi] at h1 h2; linarith
    have huniv := (Finset.card_le_univ (Finset.univ.filter (fun i : Fin n ↦ X i ≤ R + r / 2) ∪
      Finset.univ.filter (fun i : Fin n ↦ X i ∈ U))).trans_eq (Fintype.card_fin n)
    rw [Finset.card_union_of_disjoint hdisj, hk_eq] at huniv; omega
  have hsum_real :
      P.real (⋃ k ∈ Finset.Icc (m + 1) n,
        {X : Fin n → ℝ | (Finset.univ.filter fun i : Fin n ↦ X i ∈ U).card = k}) =
      ∑ k ∈ Finset.Icc (m + 1) n,
        (n.choose k : ℝ) * (1 / 2 - L / 2) ^ k * (1 - (1 / 2 - L / 2)) ^ (n - k) := by
    have hdisj_sets : (Finset.Icc (m + 1) n : Set ℕ).PairwiseDisjoint
        fun k ↦ {X : Fin n → ℝ | (Finset.univ.filter fun i : Fin n ↦ X i ∈ U).card = k} :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hmeas_sets : ∀ k ∈ Finset.Icc (m + 1) n, MeasurableSet
        {X : Fin n → ℝ | (Finset.univ.filter fun i : Fin n ↦ X i ∈ U).card = k} := fun k _ ↦ by
      refine measurableSet_eq_fun ?_ measurable_const
      rw [show (fun X : Fin n → ℝ ↦ (Finset.univ.filter fun i : Fin n ↦ X i ∈ U).card) =
          fun X ↦ ∑ i : Fin n, if X i ∈ U then (1 : ℕ) else 0 from
        funext fun X ↦ Finset.card_filter _ _]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Measurable.ite (hU_meas.preimage (measurable_pi_apply i)) measurable_const measurable_const
    rw [measureReal_def, measure_biUnion_finset hdisj_sets hmeas_sets,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [P]; rw [← measureReal_def, ← hμ_U]; exact pi_count_mem_eq_binom hprob_μ hU_meas k
  have htail := binom_tail_lower_bound m (by positivity : 0 < L / 2) hnd2_le
  dsimp only at htail; rw [← hsum_real] at htail
  exact ⟨L, R, r, 2 * m, μ, hL_pos, by norm_num [R], by norm_num [r], hLr_le, hAdm,
    hn_thresh,
    (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8).trans (htail.trans (measureReal_mono hset_sub)), hM_bound⟩

end AvgCaseThreshold

end Papers.arxiv_2011_06202
