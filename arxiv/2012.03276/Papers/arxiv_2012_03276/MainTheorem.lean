module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Aoun, "Short proof of the sharpness
   of the phase transition for the random-cluster model with $q=2$", arXiv:2012.03276,
   https://arxiv.org/abs/2012.03276. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2012_03276.DifferentialInequality
public import «Papers».arxiv_2012_03276.SubcriticalSharpness

/-!
# Sharpness of the Phase Transition for the $q = 2$ Random-Cluster Model

Main theorems and corollaries of Yacine Aoun (2020), *Short proof of the sharpness of the phase
transition for the random-cluster model with $q=2$* (`arXiv:2012.03276`):

- `box_crossing_prob_ge_one_sub_sqrt_div` and `supercritical_inf_cluster_ge`: integration of the
  repaired Lemma 2 differential inequality (`box_crossing_deriv_ge` with $q = 2$) yielding
  $$\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow \infty) \ge
    1 - \sqrt{\tilde{p}_c(2) / p} \ge \frac{p - \tilde{p}_c(2)}{2p} > 0$$
  for all $p \in (\tilde{p}_c(2), 1]$ (Theorem 1(1)).
- `sharpness_rcm_q_two`: complete Theorem 1 combining supercritical percolation (`Theorem 1(1)`)
  and subcritical exponential decay (`Theorem 1(2)`).
- `critProb_eq_tildeCritProb`: Corollary 1, proving $p_c(2) = \tilde{p}_c(2)$ on $\mathbb{Z}^d$.
- `ising_twoPoint_exp_decay` and `ising_twoPoint_exp_decay_set`: Corollary 2, deducing uniform
  exponential decay of the ferromagnetic Ising two-point correlation function
  $\langle \sigma_0 \sigma_x \rangle_{\Lambda_n, \beta} \le \exp(-c \|x\|_1)$ whenever
  $1 - e^{-2\beta} < \tilde{p}_c(2)$ via the Edwards–Sokal coupling.
- `exists_subcritical_exp_decay_witness` and `exists_subcritical_ising_witness`: concrete
  non-vacuity witnesses verifying joint hypotheses on $\mathbb{Z}^2$.

## Main declarations
- `Papers.«arxiv-2012.03276».box_crossing_prob_ge_one_sub_sqrt_div`.
- `Papers.«arxiv-2012.03276».supercritical_inf_cluster_ge`.
- `Papers.«arxiv-2012.03276».sharpness_rcm_q_two`.
- `Papers.«arxiv-2012.03276».critProb_eq_tildeCritProb`.
- `Papers.«arxiv-2012.03276».ising_twoPoint_exp_decay`,
  `Papers.«arxiv-2012.03276».ising_twoPoint_exp_decay_set`.
- `Papers.«arxiv-2012.03276».exists_subcritical_exp_decay_witness`,
  `Papers.«arxiv-2012.03276».exists_subcritical_ising_witness`.

## Source correspondence
- `Short_proof_RCM.tex`, Section 1 (`Theorem 1`, `Corollary 1`,
  `Corollary 2`, lines 48–65) and Section 2 (lines 94 and 142).
-/

@[expose] public section

namespace Papers.arxiv_2012_03276

open Combinatorics.Grid Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal Topology

/-! ### Integration of Lemma 2 and supercritical percolation (Theorem 1(1)) -/

section SupercriticalPercolation

private lemma monotoneOn_rcBoxBoundaryConn_real (d n : ℕ) :
    MonotoneOn (fun r ↦ (rcBoxMeasure d n r 2).real (rcBoxBoundaryConnEvent d n))
      (Set.Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  dsimp only
  let Λ := boxVertices d n
  let A := rcBoxBoundaryConnEvent d n
  have hmA : MeasurableSet A :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d Λ)).symm ▸ trivial
  have hmono : Monotone (A.indicator (1 : (latticeSubgraphEdges d Λ → Bool) → ℝ)) :=
    fun ω₁ ω₂ hω ↦ by
      by_cases h1 : ω₁ ∈ A
      · rw [Set.indicator_of_mem h1,
          Set.indicator_of_mem (isUpperSet_rcBoxBoundaryConnEvent d n hω h1)]
        exact le_rfl
      · rw [Set.indicator_of_notMem h1]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hint := holley_integral_weightedFKMeasure (latticeSubgraphEnds d Λ) one_le_two zero_lt_two
    le_rfl (fun _ ↦ hr₁) (fun _ ↦ hr₂) (fun _ ↦ hle) hmono
  rw [rcBoxMeasure_def, rcSetMeasure_def, rcBoxMeasure_def, rcSetMeasure_def]
  rwa [integral_indicator_one hmA, integral_indicator_one hmA] at hint

/-- **Integrated finite-box differential inequality**: for every $d, n \in \mathbb{N}$ and
$\tilde{p}_c(2) < p_0 \le p < 1$,
$$1 - \sqrt{p_0 / p} \le \mu_{\Lambda_n, p, 2}(0 \overset{\Lambda_n}{\leftrightarrow}
\partial \Lambda_n).$$ -/
theorem box_crossing_prob_ge_one_sub_sqrt_div (d n : ℕ) {p₀ p : ℝ}
    (hp₀_gt : rcTildeCritProb d 2 < p₀) (hp₀_le : p₀ ≤ p) (hp_lt1 : p < 1) :
    1 - Real.sqrt (p₀ / p) ≤
      (rcBoxMeasure d n p 2).real (rcBoxBoundaryConnEvent d n) := by
  let f : ℝ → ℝ := fun r ↦ (rcBoxMeasure d n r 2).real (rcBoxBoundaryConnEvent d n)
  have hp₀_pos : 0 < p₀ := (rcTildeCritProb_mem_Icc d 2).1.trans_lt hp₀_gt
  have hp_pos : 0 < p := hp₀_pos.trans_le hp₀_le
  have hp_icc : p ∈ Set.Icc 0 1 := ⟨hp_pos.le, hp_lt1.le⟩
  let _ : IsProbabilityMeasure (rcBoxMeasure d n p 2) :=
    isProbabilityMeasure_rcBoxMeasure zero_lt_two hp_icc
  by_cases hfp_ge : 1 ≤ f p
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (p₀ / p) := Real.sqrt_nonneg _
    dsimp only [f] at hfp_ge ⊢
    linarith
  · push Not at hfp_ge
    have hfr_lt1 : ∀ r ∈ Set.Icc p₀ p, f r < 1 := fun r hr ↦
      (monotoneOn_rcBoxBoundaryConn_real d n ⟨hp₀_pos.le.trans hr.1, hr.2.trans hp_lt1.le⟩
        hp_icc hr.2).trans_lt hfp_ge
    let φ : ℝ → ℝ := fun r ↦ -Real.log (1 - f r) - (1 / 2) * Real.log r
    have hφ_deriv : ∀ r ∈ Set.Icc p₀ p,
        HasDerivAt φ (deriv f r / (1 - f r) - 1 / (2 * r)) r := by
      intro r hr
      have hr_pos : 0 < r := hp₀_pos.trans_le hr.1
      have hr_lt1 : r < 1 := hr.2.trans_lt hp_lt1
      have hf_raw := hasDerivAt_rcSetMeasure_real (boxVertices d n) zero_lt_two hr_pos hr_lt1
        (rcBoxBoundaryConnEvent d n)
      have hf_r : HasDerivAt f (deriv f r) r := by
        have hd : deriv f r = _ := hf_raw.deriv
        exact hd ▸ hf_raw
      have h1sub : HasDerivAt (fun t ↦ 1 - f t) (0 - deriv f r) r :=
        (hasDerivAt_const r (1 : ℝ)).sub hf_r
      have hlog1 : HasDerivAt (fun t ↦ -Real.log (1 - f t)) (deriv f r / (1 - f r)) r := by
        refine (h1sub.log (sub_pos.mpr (hfr_lt1 r hr)).ne').neg.congr_deriv ?_
        ring
      have hlog2 : HasDerivAt (fun t ↦ (1 / 2) * Real.log t) (1 / (2 * r)) r := by
        refine (((hasDerivAt_id r).log hr_pos.ne').const_mul (1 / 2)).congr_deriv ?_
        simp only [id_eq]; ring
      exact hlog1.sub hlog2
    have hφ_mono : MonotoneOn φ (Set.Icc p₀ p) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p₀ p)
        (fun r hr ↦ (hφ_deriv r hr).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hφ_deriv r (interior_subset hr)).hasDerivWithinAt)
        (fun r hr ↦ ?_)
      have hr' := interior_subset hr
      have hr_pos : 0 < r := hp₀_pos.trans_le hr'.1
      have hr_lt1 : r < 1 := hr'.2.trans_lt hp_lt1
      have hr_gt : rcTildeCritProb d 2 < r := hp₀_gt.trans_le hr'.1
      have hbox := box_crossing_deriv_ge (d := d) (n := n) one_le_two ⟨hr_pos, hr_lt1⟩ hr_gt
      have h1sub_pos : 0 < 1 - f r := sub_pos.mpr (hfr_lt1 r hr')
      have hdiv : 1 / (2 * r) ≤ deriv f r / (1 - f r) := by
        rw [le_div_iff₀ h1sub_pos]
        simpa [f] using hbox
      linarith
    have hle_endpoints : φ p₀ ≤ φ p :=
      hφ_mono ⟨le_rfl, hp₀_le⟩ ⟨hp₀_le, le_rfl⟩ hp₀_le
    have hp₀_mem : p₀ ∈ Set.Icc p₀ p := ⟨le_rfl, hp₀_le⟩
    have hlog_p₀_nonpos : Real.log (1 - f p₀) ≤ 0 := by
      refine Real.log_nonpos (sub_pos.mpr (hfr_lt1 p₀ hp₀_mem)).le ?_
      have : 0 ≤ f p₀ := ENNReal.toReal_nonneg
      linarith
    have hlog_fp_le : Real.log (1 - f p) ≤ Real.log (Real.sqrt (p₀ / p)) := by
      rw [Real.log_sqrt (div_nonneg hp₀_pos.le hp_pos.le),
        Real.log_div hp₀_pos.ne' hp_pos.ne']
      dsimp only [φ] at hle_endpoints
      linarith
    have h1fp_le : 1 - f p ≤ Real.sqrt (p₀ / p) := by
      have hsqrt_pos : 0 < Real.sqrt (p₀ / p) :=
        Real.sqrt_pos.mpr (div_pos hp₀_pos hp_pos)
      rw [← Real.log_le_log_iff (sub_pos.mpr hfp_ge) hsqrt_pos]
      exact hlog_fp_le
    dsimp only [f] at h1fp_le ⊢
    linarith

/-- **Theorem 1(1) (Supercritical percolation above $\tilde{p}_c(2)$)**: for every
$d \in \mathbb{N}$ and every $p \in (\tilde{p}_c(2), 1]$,
$$\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow \infty) \ge
  1 - \sqrt{\tilde{p}_c(2) / p} \ge \frac{p - \tilde{p}_c(2)}{2p} > 0.$$ -/
theorem supercritical_inf_cluster_ge {d : ℕ} {p : ℝ}
    (hgt : rcTildeCritProb d 2 < p) (hp1 : p ≤ 1) :
    1 - Real.sqrt (rcTildeCritProb d 2 / p) ≤
        (rcInfMeasure d p 2).real (rcInfClusterEvent d) ∧
      (p - rcTildeCritProb d 2) / (2 * p) ≤
        (rcInfMeasure d p 2).real (rcInfClusterEvent d) ∧
      0 < (rcInfMeasure d p 2).real (rcInfClusterEvent d) := by
  have htc_nonneg : 0 ≤ rcTildeCritProb d 2 := (rcTildeCritProb_mem_Icc d 2).1
  have hp_pos : 0 < p := htc_nonneg.trans_lt hgt
  have hsqrt_bound : 1 - Real.sqrt (rcTildeCritProb d 2 / p) ≤
      (rcInfMeasure d p 2).real (rcInfClusterEvent d) := by
    have h_lt1 : ∀ r ∈ Set.Ioo (rcTildeCritProb d 2) 1,
        1 - Real.sqrt (rcTildeCritProb d 2 / r) ≤
          (rcInfMeasure d r 2).real (rcInfClusterEvent d) := by
      rintro r ⟨hr_gt, hr_lt1⟩
      have h_p0 : ∀ p₀ ∈ Set.Ioo (rcTildeCritProb d 2) r,
          1 - Real.sqrt (p₀ / r) ≤ (rcInfMeasure d r 2).real (rcInfClusterEvent d) := by
        rintro p₀ ⟨hp₀_gt, hp₀_lt⟩
        refine le_rcInfMeasure_real_infCluster_of_eventually_box d one_le_two
          ⟨(htc_nonneg.trans_lt hr_gt).le, hr_lt1.le⟩ ?_
        exact Filter.eventually_atTop.mpr ⟨0, fun n _ ↦
          box_crossing_prob_ge_one_sub_sqrt_div d n hp₀_gt hp₀_lt.le hr_lt1⟩
      let c := (rcInfMeasure d r 2).real (rcInfClusterEvent d)
      let g : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (t / r)
      change g (rcTildeCritProb d 2) ≤ c
      by_contra! hc_lt
      have hg_cont : Continuous g :=
        continuous_const.sub ((continuous_id.div_const r).sqrt)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
        (g (rcTildeCritProb d 2) - c) (sub_pos.mpr hc_lt)
      let p₀ := rcTildeCritProb d 2 + min (δ / 2) ((r - rcTildeCritProb d 2) / 2)
      have hp₀_gt : rcTildeCritProb d 2 < p₀ := by
        dsimp only [p₀]; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hr_gt))]
      have hp₀_lt : p₀ < r := by
        dsimp only [p₀]
        have hmin : min (δ / 2) ((r - rcTildeCritProb d 2) / 2) ≤ (r - rcTildeCritProb d 2) / 2 :=
          min_le_right _ _
        linarith
      have hdist : dist p₀ (rcTildeCritProb d 2) < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp₀_gt)]
        dsimp only [p₀]
        have hmin : min (δ / 2) ((r - rcTildeCritProb d 2) / 2) ≤ δ / 2 := min_le_left _ _
        linarith
      have hgd := hδ hdist
      rw [Real.dist_eq] at hgd
      have habs : g (rcTildeCritProb d 2) - g p₀ ≤ |g p₀ - g (rcTildeCritProb d 2)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have hp₀_le := h_p0 p₀ ⟨hp₀_gt, hp₀_lt⟩
      change g p₀ ≤ c at hp₀_le
      linarith
    rcases lt_or_eq_of_le hp1 with hp_lt1 | rfl
    · exact h_lt1 p ⟨hgt, hp_lt1⟩
    · have h_r : ∀ r ∈ Set.Ioo (rcTildeCritProb d 2) 1,
          1 - Real.sqrt (rcTildeCritProb d 2 / r) ≤
            (rcInfMeasure d 1 2).real (rcInfClusterEvent d) := by
        rintro r ⟨hr_gt, hr_lt1⟩
        have hr_pos : 0 < r := htc_nonneg.trans_lt hr_gt
        have hr_icc : r ∈ Set.Icc 0 1 := ⟨hr_pos.le, hr_lt1.le⟩
        have h1_icc : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
        have h_p0 : ∀ p₀ ∈ Set.Ioo (rcTildeCritProb d 2) r,
            1 - Real.sqrt (p₀ / r) ≤ (rcInfMeasure d 1 2).real (rcInfClusterEvent d) := by
          rintro p₀ ⟨hp₀_gt, hp₀_lt⟩
          refine le_rcInfMeasure_real_infCluster_of_eventually_box d one_le_two h1_icc ?_
          refine Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
          exact (box_crossing_prob_ge_one_sub_sqrt_div d n hp₀_gt hp₀_lt.le hr_lt1).trans
            (monotoneOn_rcBoxBoundaryConn_real d n hr_icc h1_icc hr_lt1.le)
        let c := (rcInfMeasure d 1 2).real (rcInfClusterEvent d)
        let g : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (t / r)
        change g (rcTildeCritProb d 2) ≤ c
        by_contra! hc_lt
        have hg_cont : Continuous g :=
          continuous_const.sub ((continuous_id.div_const r).sqrt)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
          (g (rcTildeCritProb d 2) - c) (sub_pos.mpr hc_lt)
        let p₀ := rcTildeCritProb d 2 + min (δ / 2) ((r - rcTildeCritProb d 2) / 2)
        have hp₀_gt : rcTildeCritProb d 2 < p₀ := by
          dsimp only [p₀]; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hr_gt))]
        have hp₀_lt : p₀ < r := by
          dsimp only [p₀]
          have hmin : min (δ / 2) ((r - rcTildeCritProb d 2) / 2) ≤ (r - rcTildeCritProb d 2) / 2 :=
            min_le_right _ _
          linarith
        have hdist : dist p₀ (rcTildeCritProb d 2) < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp₀_gt)]
          dsimp only [p₀]
          have hmin : min (δ / 2) ((r - rcTildeCritProb d 2) / 2) ≤ δ / 2 := min_le_left _ _
          linarith
        have hgd := hδ hdist
        rw [Real.dist_eq] at hgd
        have habs : g (rcTildeCritProb d 2) - g p₀ ≤ |g p₀ - g (rcTildeCritProb d 2)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have hp₀_le := h_p0 p₀ ⟨hp₀_gt, hp₀_lt⟩
        change g p₀ ≤ c at hp₀_le
        linarith
      let c := (rcInfMeasure d 1 2).real (rcInfClusterEvent d)
      let h : ℝ → ℝ := fun r ↦ 1 - Real.sqrt (rcTildeCritProb d 2 / r)
      change h 1 ≤ c
      by_contra! hc_lt
      have hh_cont : ContinuousAt h 1 :=
        continuousAt_const.sub ((continuousAt_const.div continuousAt_id one_ne_zero).sqrt)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh_cont (h 1 - c) (sub_pos.mpr hc_lt)
      let r := 1 - min (δ / 2) ((1 - rcTildeCritProb d 2) / 2)
      have hr_gt : rcTildeCritProb d 2 < r := by
        dsimp only [r]
        have hmin : min (δ / 2) ((1 - rcTildeCritProb d 2) / 2) ≤ (1 - rcTildeCritProb d 2) / 2 :=
          min_le_right _ _
        linarith
      have hr_lt1 : r < 1 := by
        dsimp only [r]; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hgt))]
      have hdist : dist r 1 < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hr_lt1)]
        dsimp only [r]
        have hmin : min (δ / 2) ((1 - rcTildeCritProb d 2) / 2) ≤ δ / 2 := min_le_left _ _
        linarith
      have hhd := hδ hdist
      rw [Real.dist_eq] at hhd
      have habs : h 1 - h r ≤ |h r - h 1| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have hr_le := h_r r ⟨hr_gt, hr_lt1⟩
      change h r ≤ c at hr_le
      linarith
  let u : ℝ := Real.sqrt (rcTildeCritProb d 2 / p)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = rcTildeCritProb d 2 / p :=
    Real.sq_sqrt (div_nonneg htc_nonneg hp_pos.le)
  have hu_lt1 : u < 1 := by
    have hdiv_lt : rcTildeCritProb d 2 / p < 1 := (div_lt_one hp_pos).mpr hgt
    nlinarith
  have hlin_le : (p - rcTildeCritProb d 2) / (2 * p) ≤ 1 - u := by
    have hid : (1 - u) * (1 + u) = 1 - rcTildeCritProb d 2 / p := by linarith [hu_sq]
    have hdiv : (1 - rcTildeCritProb d 2 / p) / 2 ≤ 1 - u := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have heq : (p - rcTildeCritProb d 2) / (2 * p) = (1 - rcTildeCritProb d 2 / p) / 2 := by
      field_simp [hp_pos.ne']
    linarith
  have hlin_pos : 0 < (p - rcTildeCritProb d 2) / (2 * p) :=
    div_pos (sub_pos.mpr hgt) (by positivity)
  exact ⟨hsqrt_bound, hlin_le.trans hsqrt_bound, hlin_pos.trans_le (hlin_le.trans hsqrt_bound)⟩

end SupercriticalPercolation

/-! ### Theorem 1, Corollary 1 ($p_c = \tilde{p}_c$), and Corollary 2 (Ising exponential decay) -/

section MainTheoremsAndCorollaries

/-- **Theorem 1 (Sharpness of the phase transition for the $q = 2$ random-cluster model)**:
1. For every $p \in (\tilde{p}_c(2), 1]$,
   $\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow \infty) \ge 1 - \sqrt{\tilde{p}_c(2) / p} \ge
   \frac{p - \tilde{p}_c(2)}{2p} > 0$.
2. For every $p \in [0, \tilde{p}_c(2))$, there exists $c = c(p) > 0$ such that for all
   $x \in \mathbb{Z}^d$, $\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow x) \le \exp(-c \|x\|_1)$. -/
theorem sharpness_rcm_q_two (d : ℕ) :
    (∀ {p : ℝ}, rcTildeCritProb d 2 < p → p ≤ 1 →
      1 - Real.sqrt (rcTildeCritProb d 2 / p) ≤
          (rcInfMeasure d p 2).real (rcInfClusterEvent d) ∧
        (p - rcTildeCritProb d 2) / (2 * p) ≤
          (rcInfMeasure d p 2).real (rcInfClusterEvent d) ∧
        0 < (rcInfMeasure d p 2).real (rcInfClusterEvent d)) ∧
    (∀ {p : ℝ}, 0 ≤ p → p < rcTildeCritProb d 2 →
      ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℤ,
        (rcInfMeasure d p 2).real (rcInfConnEvent d 0 x) ≤
          Real.exp (-c * (intL1Norm x : ℝ))) :=
  ⟨fun hgt hp1 ↦ supercritical_inf_cluster_ge hgt hp1,
   fun hp0 hlt ↦ subcritical_exp_decay hp0 hlt⟩

private lemma rcInfMeasure_real_infCluster_zero_of_lt_rcTildeCritProb {d : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hlt : p < rcTildeCritProb d 2) :
    (rcInfMeasure d p 2).real (rcInfClusterEvent d) = 0 := by
  have hp1 : p < 1 := hlt.trans_le (rcTildeCritProb_mem_Icc d 2).2
  have hp : p ∈ Set.Icc 0 1 := ⟨hp0, hp1.le⟩
  obtain ⟨c, hc_pos, hdecay⟩ := subcritical_exp_decay hp0 hlt
  refine le_antisymm ?_ ENNReal.toReal_nonneg
  refine ge_of_tendsto' (x := (Filter.atTop : Filter ℕ))
    (f := fun n : ℕ ↦ ((2 * (n : ℝ) + 1) ^ d) * Real.exp (-c * (n : ℝ))) ?_ fun n ↦ ?_
  · have hcomp : Tendsto (fun n : ℕ ↦ ((c * (n : ℝ)) ^ d) * Real.exp (-(c * (n : ℝ))))
        Filter.atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc_pos)
    have hupper : Tendsto
        (fun n : ℕ ↦ (3 / c) ^ d * (((c * (n : ℝ)) ^ d) * Real.exp (-(c * (n : ℝ)))))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (3 / c) ^ d)).mul hcomp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.eventually_atTop.mpr ⟨0, fun _ _ ↦ by positivity⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hbase_le : 2 * (n : ℝ) + 1 ≤ (3 / c) * (c * (n : ℝ)) := by
      have hdiv : (3 / c) * (c * (n : ℝ)) = 3 * (n : ℝ) := by field_simp [hc_pos.ne']
      linarith
    have hpow_le : (2 * (n : ℝ) + 1) ^ d ≤ (3 / c) ^ d * (c * (n : ℝ)) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase_le d
    rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring]
    calc (2 * (n : ℝ) + 1) ^ d * Real.exp (-(c * (n : ℝ)))
      _ ≤ ((3 / c) ^ d * (c * (n : ℝ)) ^ d) * Real.exp (-(c * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = (3 / c) ^ d * ((c * (n : ℝ)) ^ d * Real.exp (-(c * (n : ℝ)))) := by ring
  · have hcard : ((boxInnerBoundary d n).card : ℝ) ≤ (2 * (n : ℝ) + 1) ^ d := by
      have hsub : boxInnerBoundary d n ⊆ boxVertices d n := boxInnerBoundary_subset_boxVertices d n
      have hbox_card : (boxVertices d n).card = (2 * n + 1) ^ d := by
        rw [boxVertices_def, intLInfBall, Fintype.card_piFinset]
        simp only [Int.card_Icc, Pi.zero_apply, zero_add, zero_sub, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        congr 1; omega
      have hle : (boxInnerBoundary d n).card ≤ (2 * n + 1) ^ d :=
        (Finset.card_le_card hsub).trans_eq hbox_card
      exact_mod_cast hle
    calc (rcInfMeasure d p 2).real (rcInfClusterEvent d)
      _ ≤ ∑ y ∈ boxInnerBoundary d n, (rcInfMeasure d p 2).real (rcInfConnEvent d 0 y) :=
          rcInfMeasure_real_infCluster_le_sum_boundary d n one_le_two hp
      _ ≤ ∑ _y ∈ boxInnerBoundary d n, Real.exp (-c * (n : ℝ)) := by
          refine Finset.sum_le_sum fun y hy ↦ (hdecay y).trans (Real.exp_le_exp.mpr ?_)
          have hy_inf : intLInfNorm y = n := mem_boxInnerBoundary.mp hy
          have hy_l1 : n ≤ intL1Norm y := hy_inf ▸ intLInfNorm_le_intL1Norm y
          have hy_real : (n : ℝ) ≤ (intL1Norm y : ℝ) := by exact_mod_cast hy_l1
          nlinarith
      _ = ((boxInnerBoundary d n).card : ℝ) * Real.exp (-c * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ) + 1) ^ d * Real.exp (-c * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

/-- **Corollary 1 (Sharpness of the phase transition)**: for every dimension $d \in \mathbb{N}$,
$$p_c(2) = \tilde{p}_c(2).$$ -/
theorem critProb_eq_tildeCritProb (d : ℕ) :
    rcCritProb d 2 = rcTildeCritProb d 2 := by
  let S_crit : Set ℝ :=
    {p : ℝ | p ∈ Set.Icc 0 1 ∧ (rcInfMeasure d p 2).real (rcInfClusterEvent d) = 0}
  have h0_mem : (0 : ℝ) ∈ S_crit :=
    ⟨⟨le_rfl, zero_le_one⟩,
      rcInfMeasure_real_infCluster_zero_of_lt_rcTildeCritProb le_rfl
        (rcTildeCritProb_pos d zero_lt_two)⟩
  have hne : S_crit.Nonempty := ⟨0, h0_mem⟩
  have hbdd : BddAbove S_crit := ⟨1, fun _ hp ↦ hp.1.2⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne fun p hp ↦ ?_
    by_contra! hgt
    have hpos := (supercritical_inf_cluster_ge hgt hp.1.2).2.2
    linarith [hp.2]
  · refine le_of_forall_lt fun r hr ↦ ?_
    by_cases hr0 : r < 0
    · exact hr0.trans_le (le_csSup hbdd h0_mem)
    · push Not at hr0
      let p := (r + rcTildeCritProb d 2) / 2
      have hrp : r < p := by dsimp only [p]; linarith
      have hptc : p < rcTildeCritProb d 2 := by dsimp only [p]; linarith
      have hp0 : 0 ≤ p := hr0.trans hrp.le
      have hp1 : p ≤ 1 := hptc.le.trans (rcTildeCritProb_mem_Icc d 2).2
      have hp_mem : p ∈ S_crit :=
        ⟨⟨hp0, hp1⟩, rcInfMeasure_real_infCluster_zero_of_lt_rcTildeCritProb hp0 hptc⟩
      exact hrp.trans_le (le_csSup hbdd hp_mem)

/-- **Corollary 2 (Exponential decay of the subcritical Ising two-point correlation function,
finite-set form)**: for every $d \in \mathbb{N}$ and ferromagnetic coupling $\beta \ge 0$ in the
subcritical regime $1 - e^{-2\beta} < \tilde{p}_c(2)$, there exists $c = c(\beta) > 0$ such that
for every finite subset $S \subseteq \mathbb{Z}^d$ containing $0$ and $x$,
$$\langle \sigma_0 \sigma_x \rangle_{S, \beta} \le \exp(-c \|x\|_1).$$ -/
theorem ising_twoPoint_exp_decay_set {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (hsub : 1 - Real.exp (-2 * β) < rcTildeCritProb d 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset (Fin d → ℤ)) (h0S : (0 : Fin d → ℤ) ∈ S)
      (x : Fin d → ℤ) (hxS : x ∈ S),
      fkMultiIsingExpect (latticeSubgraphEnds d S) (fun _ ↦ β)
          (fun σ ↦ isingSpin (σ ⟨0, h0S⟩) * isingSpin (σ ⟨x, hxS⟩)) ≤
        Real.exp (-c * (intL1Norm x : ℝ)) := by
  let p : ℝ := 1 - Real.exp (-2 * β)
  have hp0 : 0 ≤ p := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hp1 : p ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
  obtain ⟨c, hc_pos, hdecay⟩ := subcritical_exp_decay hp0 hsub
  refine ⟨c, hc_pos, fun S h0S x hxS ↦ ?_⟩
  let n : ℕ := S.sup intLInfNorm
  have hSn : S ⊆ boxVertices d n := fun u hu ↦
    mem_boxVertices.mpr (Finset.le_sup (f := intLInfNorm) hu)
  have hp_eq : fkIsingEdgeProb (fun _ : latticeSubgraphEdges d S ↦ β) = fun _ ↦ p := by
    funext _; rfl
  have hes : fkMultiIsingExpect (latticeSubgraphEnds d S) (fun _ ↦ β)
      (fun σ ↦ isingSpin (σ ⟨0, h0S⟩) * isingSpin (σ ⟨x, hxS⟩)) =
      (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 x) := by
    rw [fkMultiIsingExpect_twoPoint_eq_weightedFKMeasure_reachable _ (fun _ ↦ hβ),
      hp_eq, rcSetMeasure_def]
    congr 1; ext ω; simp only [mem_rcSetConnEvent, Set.mem_ofPred_eq]
    exact ⟨fun hr ↦ ⟨h0S, hxS, hr⟩, fun ⟨_, _, hr⟩ ↦ hr⟩
  have hmono_box : (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 x) ≤
      (rcBoxMeasure d n p 2).real (rcSetConnEvent d (boxVertices d n) 0 x) := by
    let _ : IsProbabilityMeasure (rcBoxMeasure d n p 2) :=
      isProbabilityMeasure_rcBoxMeasure zero_lt_two ⟨hp0, hp1⟩
    calc (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 x)
      _ ≤ (rcBoxMeasure d n p 2).real
            (restrictSubgraphConfig hSn ⁻¹' rcSetConnEvent d S 0 x) :=
          rcSetMeasure_real_mono_of_isUpperSet hSn (by norm_num) ⟨hp0, hp1⟩
            (isUpperSet_rcSetConnEvent d S 0 x)
      _ ≤ (rcBoxMeasure d n p 2).real (rcSetConnEvent d (boxVertices d n) 0 x) := by
          refine measureReal_mono ?_
          rintro ω ⟨_, _, ⟨w⟩⟩
          refine ⟨hSn h0S, hSn hxS, ?_⟩
          suffices hwalk : ∀ (u v : S),
              (multiOpenGraph (latticeSubgraphEnds d S) (restrictSubgraphConfig hSn ω)).Walk u v →
              (multiOpenGraph (latticeSubgraphEnds d (boxVertices d n)) ω).Reachable
                ⟨u.1, hSn u.2⟩ ⟨v.1, hSn v.2⟩ from hwalk _ _ w
          intro u v w'
          induction w' with
          | nil => exact Reachable.refl _
          | @cons a b c hadj _ ih =>
            refine (Adj.reachable ?_).trans ih
            rcases hadj with ⟨hne, e, he, hω⟩
            rw [latticeSubgraphEnds_apply] at he
            refine ⟨fun h ↦ hne (Subtype.ext
                (congrArg (Subtype.val : boxVertices d n → Fin d → ℤ) h)),
              embedSubgraphEdge hSn e, ?_, hω⟩
            simp [embedSubgraphEdge, latticeSubgraphEnds_apply, he, Sym2.map_mk]
  rw [hes]
  exact hmono_box.trans
    ((rcBoxMeasure_real_conn_le_rcInfMeasure d n 0 x (by norm_num) ⟨hp0, hp1⟩).trans (hdecay x))

/-- **Corollary 2 (Exponential decay of the subcritical Ising two-point correlation function,
box form)**: for every $d \in \mathbb{N}$ and ferromagnetic coupling $\beta \ge 0$ with
$1 - e^{-2\beta} < \tilde{p}_c(2)$, there exists $c = c(\beta) > 0$ uniform in $n \in \mathbb{N}$
such that for all $n \in \mathbb{N}$ and $x \in \Lambda_n$,
$$\langle \sigma_0 \sigma_x \rangle_{\Lambda_n, \beta} \le \exp(-c \|x\|_1).$$ -/
theorem ising_twoPoint_exp_decay {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (hsub : 1 - Real.exp (-2 * β) < rcTildeCritProb d 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (x : Fin d → ℤ) (hx : x ∈ boxVertices d n),
      fkMultiIsingExpect (latticeSubgraphEnds d (boxVertices d n)) (fun _ ↦ β)
          (fun σ ↦ isingSpin (σ ⟨0, zero_mem_boxVertices d n⟩) * isingSpin (σ ⟨x, hx⟩)) ≤
        Real.exp (-c * (intL1Norm x : ℝ)) := by
  obtain ⟨c, hc_pos, hset⟩ := ising_twoPoint_exp_decay_set hβ hsub
  exact ⟨c, hc_pos, fun n x hx ↦ hset (boxVertices d n) (zero_mem_boxVertices d n) x hx⟩

end MainTheoremsAndCorollaries

/-! ### Non-vacuity witnesses on $\mathbb{Z}^2$ -/

section NonVacuity

/-- Concrete non-vacuity witness for `subcritical_exp_decay` on $\mathbb{Z}^2$ at $p = 1/16$. -/
theorem exists_subcritical_exp_decay_witness :
    ∃ (p c : ℝ), 0 < p ∧ p < rcTildeCritProb 2 2 ∧ 0 < c ∧
      ∀ x : Fin 2 → ℤ,
        (rcInfMeasure 2 p 2).real (rcInfConnEvent 2 0 x) ≤
          Real.exp (-c * (intL1Norm x : ℝ)) := by
  let S_tc : Set ℝ := {r : ℝ | r ∈ Set.Icc 0 1 ∧ ∃ S : Finset (Fin 2 → ℤ),
    (0 : Fin 2 → ℤ) ∈ S ∧ rcPhi 2 r 2 S < 1}
  have hbdd_tc : BddAbove S_tc := ⟨1, fun _ hr ↦ hr.1.2⟩
  have hp_pos : (0 : ℝ) < 1 / 16 := by norm_num
  have hp_le : (1 / 16 : ℝ) ≤ 1 := by norm_num
  have hphi : rcPhi 2 (1 / 16) 2 {0} < 1 := by
    rw [rcPhi_singleton_zero zero_lt_two ⟨hp_pos.le, hp_le⟩]; norm_num
  have hlt : (1 / 16 : ℝ) < rcTildeCritProb 2 2 := by
    have hmem : (1 / 16 : ℝ) ∈ S_tc :=
      ⟨⟨hp_pos.le, hp_le⟩, {0}, Finset.mem_singleton_self 0, hphi⟩
    have hle := le_csSup hbdd_tc hmem
    rw [← rcTildeCritProb_def] at hle
    have hne : (1 / 16 : ℝ) ≠ rcTildeCritProb 2 2 := by
      intro heq
      have hphi2 : rcPhi 2 (1 / 8) 2 {0} < 1 := by
        rw [rcPhi_singleton_zero zero_lt_two ⟨by norm_num, by norm_num⟩]; norm_num
      have hmem2 : (1 / 8 : ℝ) ∈ S_tc :=
        ⟨⟨by norm_num, by norm_num⟩, {0}, Finset.mem_singleton_self 0, hphi2⟩
      have hle2 := le_csSup hbdd_tc hmem2
      rw [← rcTildeCritProb_def] at hle2
      linarith
    exact lt_of_le_of_ne hle hne
  obtain ⟨c, hc_pos, hdecay⟩ := subcritical_exp_decay hp_pos.le hlt
  exact ⟨1 / 16, c, hp_pos, hlt, hc_pos, hdecay⟩

/-- Concrete non-vacuity witness for `ising_twoPoint_exp_decay` on $\mathbb{Z}^2$ at
$\beta = -\frac{1}{2}\log(15/16) > 0$. -/
theorem exists_subcritical_ising_witness :
    ∃ (β c : ℝ), 0 < β ∧ 1 - Real.exp (-2 * β) < rcTildeCritProb 2 2 ∧ 0 < c ∧
      ∀ (n : ℕ) (x : Fin 2 → ℤ) (hx : x ∈ boxVertices 2 n),
        fkMultiIsingExpect (latticeSubgraphEnds 2 (boxVertices 2 n)) (fun _ ↦ β)
            (fun σ ↦ isingSpin (σ ⟨0, zero_mem_boxVertices 2 n⟩) * isingSpin (σ ⟨x, hx⟩)) ≤
          Real.exp (-c * (intL1Norm x : ℝ)) := by
  obtain ⟨p, _, hp_pos, hp_lt, _, _⟩ := exists_subcritical_exp_decay_witness
  have hp1 : p < 1 := hp_lt.trans_le (rcTildeCritProb_mem_Icc 2 2).2
  let β : ℝ := -Real.log (1 - p) / 2
  have hβ_pos : 0 < β := by
    dsimp only [β]
    have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp1) (by linarith)
    linarith
  have hp_eq : 1 - Real.exp (-2 * β) = p := by
    dsimp only [β]
    have hmul : -2 * (-Real.log (1 - p) / 2) = Real.log (1 - p) := by ring
    rw [hmul, Real.exp_log (sub_pos.mpr hp1)]
    ring
  have hsub : 1 - Real.exp (-2 * β) < rcTildeCritProb 2 2 := hp_eq ▸ hp_lt
  obtain ⟨c, hc_pos, hdecay⟩ := ising_twoPoint_exp_decay hβ_pos.le hsub
  exact ⟨β, c, hβ_pos, hsub, hc_pos, hdecay⟩

end NonVacuity

end Papers.arxiv_2012_03276
