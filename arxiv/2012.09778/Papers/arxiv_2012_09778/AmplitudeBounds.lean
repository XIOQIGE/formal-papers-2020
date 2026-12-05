module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco De Angelis, Marco Behrendt, Liam
   Comerford, Yuanjin Zhang, Michael Beer, "Interval propagation through the discrete Fourier
   transform", arXiv:2012.09778 (v1), https://arxiv.org/abs/2012.09778. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09778.IntervalBox
public import Papers.arxiv_2012_09778.SelectiveHull
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Exact DFT Amplitude Bounds, Interval-Arithmetic Comparison, and Counterexample

Characterizes the exact range of $k$-th discrete Fourier transform (DFT) amplitudes
$\{\|\mathcal{F}(x)_k\| \mid x \in \overline{\underline{x}}\}$ over an interval-valued signal,
proves attainment of the maximum amplitude at extreme vertices of the selective convex hull,
establishes the exact origin-enclosure criterion for zero minimum amplitude, proves outer enclosure
by the real interval-arithmetic amplitude `iaAmplitude`, and constructs an explicit counterexample
showing that when $0 \notin \mathrm{conv}(H_N)$ the minimum amplitude need not be attained
at a convex-hull vertex. All results are proved under standard Lean axioms.

## Main results

- `Papers.arxiv_2012_09778.amplitudeRange`: exact set of realizable $k$-th DFT amplitudes.
- `Papers.arxiv_2012_09778.amplitudeRange_eq_norm_image_convexHull`: identification of
  `amplitudeRange X k` with the norm image of `convexHull ℝ (H (Fin.last N))`.
- `Papers.arxiv_2012_09778.amplitudeRange_isCompact`,
  `Papers.arxiv_2012_09778.amplitudeRange_eq_Icc`: compactness and closed-interval structure
  `Set.Icc (sInf (amplitudeRange X k)) (sSup (amplitudeRange X k))`.
- `Papers.arxiv_2012_09778.sup_amplitudeRange_eq_max_selective`,
  `Papers.arxiv_2012_09778.sup_amplitudeRange_eq_max_bruteForce`: exact equality between the
  supremum amplitude and the maximum vertex norm over any selective trace or brute-force set.
- `Papers.arxiv_2012_09778.exists_signal_sup_amplitudeRange`,
  `Papers.arxiv_2012_09778.exists_corner_sup_amplitudeRange`: attainment of the maximum
  amplitude by an admissible corner signal.
- `Papers.arxiv_2012_09778.exists_signal_inf_amplitudeRange`,
  `Papers.arxiv_2012_09778.inf_amplitudeRange_eq_inf_convexHull`,
  `Papers.arxiv_2012_09778.inf_amplitudeRange_eq_zero_iff`,
  `Papers.arxiv_2012_09778.inf_amplitudeRange_le_min_selective`: exact minimum amplitude
  characterization and upper bound by vertex minima.
- `Papers.arxiv_2012_09778.iaAmplitude_encloses_amplitudeRange`,
  `Papers.arxiv_2012_09778.amplitudeRange_subset_iaAmplitude`: outer enclosure of
  `amplitudeRange X k` inside `iaAmplitude X k`.
- `Papers.arxiv_2012_09778.errata_vertex_min_counterexample`: explicit $N = 4, k = 1$
  counterexample with $0 \notin \mathrm{conv}(H_4)$ where every vertex in $H_4$ has modulus
  $\sqrt{2}$ while the true minimum amplitude is $1 < \sqrt{2}$.

## Source correspondence

Formalizes Section 7 and the Abstract of `arXiv:2012.09778v1`:
- Section 7 (Figures 6–7, Listing 6): maximum and minimum amplitude bounds from the selective
  convex hull and the origin-enclosure condition $0 \in \mathrm{conv}(H_N)$.
- Abstract & Sections 6–7 (Listing 7): comparison of the exact selective amplitude interval with
  the outer real interval-arithmetic bound `iaAmplitude`.

## Formalization Notes

In `arXiv:2012.09778v1`, Section 7 (lines 335–336) and Listing 6 (`AmplitudeBounds`, lines
360–364) take `numpy.argmin([abs(h) for h in convhull])` as the lower amplitude bound whenever
`origin_in_complex_hull(convhull)` is false. Theorem `errata_vertex_min_counterexample` constructs
an explicit $N = 4, k = 1$ interval signal where $0 \notin \mathrm{conv}(H_4)$ and all vertices of
$H_4$ have norm $\sqrt{2}$, whereas the admissible signal $x = (1, 0, 0, 0)$ attains the true
minimum norm $1 < \sqrt{2}$.
-/

public section

namespace Papers.arxiv_2012_09778

open NumericalAnalysis

/-! ### Exact amplitude range set and topological properties -/

/-- The exact set of $k$-th discrete Fourier transform amplitudes $\|\mathcal{F}(x)_k\|$
realized by real signals $x$ belonging to the interval signal `X`. -/
@[expose] def amplitudeRange {N : ℕ} (X : IntervalSignal N) (k : ℕ) : Set ℝ :=
  { r : ℝ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ ‖dftCoeff x k‖ = r }

/-- Definitional unfolding lemma for `amplitudeRange`. -/
theorem amplitudeRange_def {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    amplitudeRange X k =
      { r : ℝ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ ‖dftCoeff x k‖ = r } :=
  rfl

/-- Membership characterization for `amplitudeRange`. -/
@[simp]
theorem mem_amplitudeRange {N : ℕ} {X : IntervalSignal N} {k : ℕ} {r : ℝ} :
    r ∈ amplitudeRange X k ↔ ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ ‖dftCoeff x k‖ = r :=
  Iff.rfl

/-- `amplitudeRange X k` is the image under `z ↦ ‖z‖` of the convex hull of the brute-force
endpoint set. -/
theorem amplitudeRange_eq_norm_image_bruteForce {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    amplitudeRange X k =
      (fun z : ℂ ↦ ‖z‖) '' convexHull ℝ (bruteForceEndpoints X k : Set ℂ) := by
  rw [← dftCoeff_image_eq_convexHull_bruteForce X k]
  ext r
  simp only [mem_amplitudeRange, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨dftCoeff x k, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- `amplitudeRange X k` is the image under `z ↦ ‖z‖` of the convex hull of the terminal point
set `H (Fin.last N)` of any selective trace `H`. -/
theorem amplitudeRange_eq_norm_image_convexHull {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) :
    amplitudeRange X k = (fun z : ℂ ↦ ‖z‖) '' convexHull ℝ (H (Fin.last N) : Set ℂ) := by
  rw [← dftCoeff_image_eq_convexHull_selective hH]
  ext r
  simp only [mem_amplitudeRange, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨dftCoeff x k, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- `amplitudeRange X k` is nonempty (witnessed by `lowerSignal X`). -/
theorem amplitudeRange_nonempty {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (amplitudeRange X k).Nonempty :=
  ⟨‖dftCoeff (lowerSignal X) k‖, lowerSignal X, lowerSignal_mem X, rfl⟩

/-- `amplitudeRange X k` is bounded below by `0`. -/
theorem amplitudeRange_bddBelow {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    BddBelow (amplitudeRange X k) :=
  ⟨0, by
    rintro r ⟨x, _, rfl⟩
    exact norm_nonneg _⟩

/-- `amplitudeRange X k` is bounded above by `(iaAmplitude X k).hi`. -/
theorem amplitudeRange_bddAbove {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    BddAbove (amplitudeRange X k) :=
  ⟨(iaAmplitude X k).hi, by
    rintro r ⟨x, hx, rfl⟩
    exact norm_le_iaAmplitude_hi hx k⟩

/-- `amplitudeRange X k` is a compact subset of `ℝ`. -/
theorem amplitudeRange_isCompact {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    IsCompact (amplitudeRange X k) := by
  rw [amplitudeRange_eq_norm_image_bruteForce X k]
  have hfin : IsCompact (bruteForceEndpoints X k : Set ℂ) :=
    (Finset.finite_toSet _).isCompact
  exact hfin.convexHull.image continuous_norm

/-- `amplitudeRange X k` is a connected subset of `ℝ`. -/
theorem amplitudeRange_isConnected {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    IsConnected (amplitudeRange X k) := by
  rw [amplitudeRange_eq_norm_image_bruteForce X k]
  have hne : (bruteForceEndpoints X k : Set ℂ).Nonempty :=
    Finset.coe_nonempty.mpr (bruteForceEndpoints_nonempty X k)
  exact ((convex_convexHull ℝ _).isConnected hne.convexHull).image _ continuous_norm.continuousOn

/-- The exact amplitude range equals the closed interval `[sInf, sSup]`. -/
theorem amplitudeRange_eq_Icc {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    amplitudeRange X k = Set.Icc (sInf (amplitudeRange X k)) (sSup (amplitudeRange X k)) := by
  have hc := amplitudeRange_isCompact X k
  have hne := amplitudeRange_nonempty X k
  apply Set.Subset.antisymm
  · intro r hr
    exact ⟨csInf_le (amplitudeRange_bddBelow X k) hr, le_csSup (amplitudeRange_bddAbove X k) hr⟩
  · exact (amplitudeRange_isConnected X k).isPreconnected.Icc_subset
      (hc.sInf_mem hne) (hc.sSup_mem hne)

/-! ### Maximum amplitude attainment at convex-hull vertices -/

private lemma norm_le_finset_sup'_of_mem_convexHull {S : Finset ℂ} (hS : S.Nonempty)
    {z : ℂ} (hz : z ∈ convexHull ℝ (S : Set ℂ)) :
    ‖z‖ ≤ S.sup' hS (fun w ↦ ‖w‖) := by
  set M := S.sup' hS (fun w ↦ ‖w‖)
  have hsub : convexHull ℝ (S : Set ℂ) ⊆ Metric.closedBall (0 : ℂ) M := by
    refine (convex_closedBall (0 : ℂ) M).convexHull_subset_iff.mpr ?_
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Finset.le_sup' (fun u ↦ ‖u‖) (Finset.mem_coe.mp hw)
  have hball := hsub hz
  rwa [Metric.mem_closedBall, dist_zero_right] at hball

/-- The supremum of `amplitudeRange X k` equals the supremum of norms on the selective convex
hull `convexHull ℝ (H (Fin.last N))`. -/
theorem sup_amplitudeRange_eq_sup_convexHull {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) :
    sSup (amplitudeRange X k) =
      sSup ((fun z : ℂ ↦ ‖z‖) '' convexHull ℝ (H (Fin.last N) : Set ℂ)) := by
  rw [amplitudeRange_eq_norm_image_convexHull hH]

/-- **Maximum Amplitude Theorem (Selective Method)**: for any selective trace `H`, the maximum
realizable DFT amplitude equals the maximum modulus among the terminal selective vertices
`H (Fin.last N)`. -/
theorem sup_amplitudeRange_eq_max_selective {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) :
    sSup (amplitudeRange X k) =
      (H (Fin.last N)).sup' (selectiveTrace_nonempty hH (Fin.last N)) (fun z ↦ ‖z‖) := by
  set S := H (Fin.last N)
  have hS : S.Nonempty := selectiveTrace_nonempty hH (Fin.last N)
  apply le_antisymm
  · refine csSup_le (amplitudeRange_nonempty X k) ?_
    intro r hr
    rw [amplitudeRange_eq_norm_image_convexHull hH] at hr
    rcases hr with ⟨z, hz, rfl⟩
    exact norm_le_finset_sup'_of_mem_convexHull hS hz
  · obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun z ↦ ‖z‖)
    rw [hmax]
    refine le_csSup (amplitudeRange_bddAbove X k) ?_
    rw [amplitudeRange_eq_norm_image_convexHull hH]
    exact ⟨z₀, subset_convexHull ℝ (S : Set ℂ) (Finset.mem_coe.mpr hz₀), rfl⟩

/-- **Maximum Amplitude Theorem (Brute-Force Endpoints)**: the maximum realizable DFT amplitude
equals the maximum modulus among `bruteForceEndpoints X k`. -/
theorem sup_amplitudeRange_eq_max_bruteForce {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    sSup (amplitudeRange X k) =
      (bruteForceEndpoints X k).sup' (bruteForceEndpoints_nonempty X k) (fun z ↦ ‖z‖) := by
  set S := bruteForceEndpoints X k
  have hS : S.Nonempty := bruteForceEndpoints_nonempty X k
  apply le_antisymm
  · refine csSup_le (amplitudeRange_nonempty X k) ?_
    intro r hr
    rw [amplitudeRange_eq_norm_image_bruteForce X k] at hr
    rcases hr with ⟨z, hz, rfl⟩
    exact norm_le_finset_sup'_of_mem_convexHull hS hz
  · obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun z ↦ ‖z‖)
    rw [hmax]
    refine le_csSup (amplitudeRange_bddAbove X k) ?_
    rw [amplitudeRange_eq_norm_image_bruteForce X k]
    exact ⟨z₀, subset_convexHull ℝ (S : Set ℂ) (Finset.mem_coe.mpr hz₀), rfl⟩

/-- There exists an admissible signal `x` in `X` whose $k$-th DFT amplitude attains
`sSup (amplitudeRange X k)`. -/
theorem exists_signal_sup_amplitudeRange {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ ‖dftCoeff x k‖ = sSup (amplitudeRange X k) :=
  (amplitudeRange_isCompact X k).sSup_mem (amplitudeRange_nonempty X k)

/-- There exists an extreme corner signal `x` (taking endpoint values `(X n).lo` or `(X n).hi` at
every sample) attaining the maximum DFT amplitude `sSup (amplitudeRange X k)`. -/
theorem exists_corner_sup_amplitudeRange {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∃ x : Fin N → ℝ,
      (∀ n : Fin N, x n = (X n).lo ∨ x n = (X n).hi) ∧
      InIntervalSignal X x ∧
      ‖dftCoeff x k‖ = sSup (amplitudeRange X k) := by
  obtain ⟨z₀, hz₀, hmax⟩ :=
    Finset.exists_mem_eq_sup' (bruteForceEndpoints_nonempty X k) (fun z ↦ ‖z‖)
  obtain ⟨x, hcorner, hx, hdft⟩ := bruteForceEndpoints_subset_image X k hz₀
  refine ⟨x, hcorner, hx, ?_⟩
  rw [hdft, ← hmax, sup_amplitudeRange_eq_max_bruteForce]

/-! ### Minimum amplitude characterization and origin-enclosure criterion -/

/-- There exists an admissible signal `x` in `X` whose $k$-th DFT amplitude attains
`sInf (amplitudeRange X k)`. -/
theorem exists_signal_inf_amplitudeRange {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ ‖dftCoeff x k‖ = sInf (amplitudeRange X k) :=
  (amplitudeRange_isCompact X k).sInf_mem (amplitudeRange_nonempty X k)

/-- The infimum of `amplitudeRange X k` equals the infimum of norms over the selective convex
hull `convexHull ℝ (H (Fin.last N))`. -/
theorem inf_amplitudeRange_eq_inf_convexHull {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) :
    sInf (amplitudeRange X k) =
      sInf ((fun z : ℂ ↦ ‖z‖) '' convexHull ℝ (H (Fin.last N) : Set ℂ)) := by
  rw [amplitudeRange_eq_norm_image_convexHull hH]

/-- **Zero Minimum Amplitude Criterion**: the minimum realizable DFT amplitude is `0` if and
only if the origin `0 : ℂ` lies inside the selective convex hull `convexHull ℝ (H (Fin.last N))`.
-/
theorem inf_amplitudeRange_eq_zero_iff {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) :
    sInf (amplitudeRange X k) = 0 ↔ (0 : ℂ) ∈ convexHull ℝ (H (Fin.last N) : Set ℂ) := by
  constructor
  · intro hzero
    have hmem : (0 : ℝ) ∈ amplitudeRange X k := by
      rw [← hzero]
      exact (amplitudeRange_isCompact X k).sInf_mem (amplitudeRange_nonempty X k)
    rw [amplitudeRange_eq_norm_image_convexHull hH] at hmem
    rcases hmem with ⟨z, hz, hnorm⟩
    rw [norm_eq_zero] at hnorm
    rwa [← hnorm]
  · intro h0
    have hmem : (0 : ℝ) ∈ amplitudeRange X k := by
      rw [amplitudeRange_eq_norm_image_convexHull hH]
      exact ⟨0, h0, norm_zero⟩
    refine le_antisymm (csInf_le (amplitudeRange_bddBelow X k) hmem) ?_
    refine le_csInf (amplitudeRange_nonempty X k) ?_
    rintro r ⟨x, _, rfl⟩
    exact norm_nonneg _

/-- The true minimum DFT amplitude is always at most the minimum modulus among the terminal
selective vertices `H (Fin.last N)`. -/
theorem inf_amplitudeRange_le_min_selective {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) :
    sInf (amplitudeRange X k) ≤
      (H (Fin.last N)).inf' (selectiveTrace_nonempty hH (Fin.last N)) (fun z ↦ ‖z‖) := by
  set S := H (Fin.last N)
  have hS : S.Nonempty := selectiveTrace_nonempty hH (Fin.last N)
  obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun z ↦ ‖z‖)
  rw [hmin]
  refine csInf_le (amplitudeRange_bddBelow X k) ?_
  rw [amplitudeRange_eq_norm_image_convexHull hH]
  exact ⟨z₀, subset_convexHull ℝ (S : Set ℂ) (Finset.mem_coe.mpr hz₀), rfl⟩

/-! ### Comparison with bounding-box interval-arithmetic amplitude bounds -/

/-- The real interval-arithmetic amplitude bound `iaAmplitude X k` encloses the exact minimum and
maximum DFT amplitudes. -/
theorem iaAmplitude_encloses_amplitudeRange {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (iaAmplitude X k).lo ≤ sInf (amplitudeRange X k) ∧
      sSup (amplitudeRange X k) ≤ (iaAmplitude X k).hi := by
  refine ⟨le_csInf (amplitudeRange_nonempty X k) ?_, csSup_le (amplitudeRange_nonempty X k) ?_⟩
  · rintro r ⟨x, hx, rfl⟩
    exact iaAmplitude_lo_le_norm hx k
  · rintro r ⟨x, hx, rfl⟩
    exact norm_le_iaAmplitude_hi hx k

/-- The exact amplitude range `amplitudeRange X k` is a subset of the closed interval
`Set.Icc (iaAmplitude X k).lo (iaAmplitude X k).hi`. -/
theorem amplitudeRange_subset_iaAmplitude {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    amplitudeRange X k ⊆ Set.Icc (iaAmplitude X k).lo (iaAmplitude X k).hi := by
  rintro r ⟨x, hx, rfl⟩
  exact norm_dftCoeff_mem_iaAmplitude hx k

/-! ### Source discrepancy counterexample (Section 7, Listing 6) -/

private noncomputable def counterexampleSignal : IntervalSignal 4 :=
  ![RealInterval.singleton 1, RealInterval.unitInterval,
    RealInterval.singleton 0, RealInterval.singleton 0]

private noncomputable def counterexampleTrace : Fin 5 → Finset ℂ
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1}
  | ⟨2, _⟩ => {1 + Complex.I, 1 - Complex.I}
  | ⟨3, _⟩ => {1 + Complex.I, 1 - Complex.I}
  | ⟨4, _⟩ => {1 + Complex.I, 1 - Complex.I}

private lemma dftWeight_four_one_one : dftWeight 4 1 1 = -Complex.I := by
  apply Complex.ext
  · rw [dftWeight_re]
    have hang : 2 * Real.pi * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 := by
      norm_num
      ring
    rw [hang, Real.cos_pi_div_two]
    simp
  · rw [dftWeight_im]
    have hang : 2 * Real.pi * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 := by
      norm_num
      ring
    rw [hang, Real.sin_pi_div_two]
    simp

private lemma counterexampleTrace_isSelective :
    IsSelectiveTrace counterexampleSignal 1 counterexampleTrace := by
  refine ⟨rfl, fun m hm ↦ ?_⟩
  interval_cases m
  · have hstep :
        bruteForceStep (counterexampleTrace 0) (counterexampleSignal 0) (dftWeight 4 1 0) =
          counterexampleTrace 1 := by
      ext w
      simp [counterexampleTrace, counterexampleSignal, mem_bruteForceStep]
    rw [isHullPrunedStep_def]
    change counterexampleTrace 1 ⊆
        bruteForceStep (counterexampleTrace 0) (counterexampleSignal 0) (dftWeight 4 1 0) ∧
      convexHull ℝ (counterexampleTrace 1 : Set ℂ) =
        convexHull ℝ
          (bruteForceStep (counterexampleTrace 0) (counterexampleSignal 0)
            (dftWeight 4 1 0) : Set ℂ)
    rw [hstep]
    exact ⟨Finset.Subset.rfl, rfl⟩
  · have hlo : (counterexampleSignal 1).lo = -1 := rfl
    have hhi : (counterexampleSignal 1).hi = 1 := rfl
    have hstep :
        bruteForceStep (counterexampleTrace 1) (counterexampleSignal 1) (dftWeight 4 1 1) =
          counterexampleTrace 2 := by
      ext w
      simp only [counterexampleTrace, mem_bruteForceStep, Finset.mem_singleton, exists_eq_left]
      rw [hlo, hhi, dftWeight_four_one_one]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)
      · rintro (rfl | rfl)
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)
    rw [isHullPrunedStep_def]
    change counterexampleTrace 2 ⊆
        bruteForceStep (counterexampleTrace 1) (counterexampleSignal 1) (dftWeight 4 1 1) ∧
      convexHull ℝ (counterexampleTrace 2 : Set ℂ) =
        convexHull ℝ
          (bruteForceStep (counterexampleTrace 1) (counterexampleSignal 1)
            (dftWeight 4 1 1) : Set ℂ)
    rw [hstep]
    exact ⟨Finset.Subset.rfl, rfl⟩
  · have hstep :
        bruteForceStep (counterexampleTrace 2) (counterexampleSignal 2) (dftWeight 4 1 2) =
          counterexampleTrace 3 := by
      ext w
      simp [counterexampleTrace, counterexampleSignal, mem_bruteForceStep]
    rw [isHullPrunedStep_def]
    change counterexampleTrace 3 ⊆
        bruteForceStep (counterexampleTrace 2) (counterexampleSignal 2) (dftWeight 4 1 2) ∧
      convexHull ℝ (counterexampleTrace 3 : Set ℂ) =
        convexHull ℝ
          (bruteForceStep (counterexampleTrace 2) (counterexampleSignal 2)
            (dftWeight 4 1 2) : Set ℂ)
    rw [hstep]
    exact ⟨Finset.Subset.rfl, rfl⟩
  · have hstep :
        bruteForceStep (counterexampleTrace 3) (counterexampleSignal 3) (dftWeight 4 1 3) =
          counterexampleTrace 4 := by
      ext w
      simp [counterexampleTrace, counterexampleSignal, mem_bruteForceStep]
    rw [isHullPrunedStep_def]
    change counterexampleTrace 4 ⊆
        bruteForceStep (counterexampleTrace 3) (counterexampleSignal 3) (dftWeight 4 1 3) ∧
      convexHull ℝ (counterexampleTrace 4 : Set ℂ) =
        convexHull ℝ
          (bruteForceStep (counterexampleTrace 3) (counterexampleSignal 3)
            (dftWeight 4 1 3) : Set ℂ)
    rw [hstep]
    exact ⟨Finset.Subset.rfl, rfl⟩

private lemma origin_not_mem_counterexampleHull :
    (0 : ℂ) ∉ convexHull ℝ (counterexampleTrace (Fin.last 4) : Set ℂ) := by
  have hconv : Convex ℝ { z : ℂ | z.re = 1 } := by
    intro z hz w hw a b _ _ hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hz hw ⊢
    rw [hz, hw, mul_one, mul_one, hab]
  have hsub : convexHull ℝ (counterexampleTrace (Fin.last 4) : Set ℂ) ⊆ { z : ℂ | z.re = 1 } := by
    refine hconv.convexHull_subset_iff.mpr ?_
    intro z hz
    simp only [counterexampleTrace, Fin.last, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> simp
  intro h0
  have hre := hsub h0
  simp at hre

private lemma norm_eq_sqrt_two_on_counterexampleTrace :
    ∀ z ∈ counterexampleTrace (Fin.last 4), ‖z‖ = Real.sqrt 2 := by
  intro z hz
  simp only [counterexampleTrace, Fin.last, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  · rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num

private lemma sInf_counterexample_eq_one :
    sInf (amplitudeRange counterexampleSignal 1) = 1 := by
  apply le_antisymm
  · let x₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
    have hx₀ : InIntervalSignal counterexampleSignal x₀ := by
      intro n
      fin_cases n <;> simp [counterexampleSignal, x₀, RealInterval.mem_unitInterval_iff]
    have hdft : dftCoeff x₀ 1 = 1 := by
      rw [dftCoeff_def, Fin.sum_univ_four]
      simp [x₀, dftWeight_zero_index]
    have hmem : (1 : ℝ) ∈ amplitudeRange counterexampleSignal 1 :=
      ⟨x₀, hx₀, by rw [hdft, norm_one]⟩
    exact csInf_le (amplitudeRange_bddBelow counterexampleSignal 1) hmem
  · refine le_csInf (amplitudeRange_nonempty counterexampleSignal 1) ?_
    rintro r ⟨x, hx, rfl⟩
    have hx0 : x 0 = 1 := by
      have h0 := hx 0
      simpa [counterexampleSignal] using h0
    have hx2 : x 2 = 0 := by
      have h2 := hx 2
      simpa [counterexampleSignal] using h2
    have hx3 : x 3 = 0 := by
      have h3 := hx 3
      simpa [counterexampleSignal] using h3
    have hre1 : (dftCoeff x 1).re = 1 := by
      rw [dftCoeff_re, Fin.sum_univ_four]
      have hw1 : (dftWeight 4 1 1).re = 0 := by
        rw [dftWeight_four_one_one]
        simp
      dsimp
      rw [hx0, hx2, hx3, hw1]
      simp
    have habs : |(dftCoeff x 1).re| ≤ ‖dftCoeff x 1‖ := Complex.abs_re_le_norm _
    rw [hre1, abs_one] at habs
    exact habs

/-- **Source Discrepancy Counterexample (Section 7, Listing 6)**: for $N = 4$, $k = 1$, and
$\overline{\underline{x}} = ([1, 1], [-1, 1], [0, 0], [0, 0])$, the selective convex hull
$H_4 = \{1 + i, 1 - i\}$ does not contain the origin $0 \in \mathbb{C}$ and every vertex in
$H_4$ has modulus $\sqrt{2}$, yet the true minimum DFT amplitude is $1 < \sqrt{2}$ (attained at
the interior edge point $1 = \mathcal{F}(1, 0, 0, 0)_1$). -/
theorem errata_vertex_min_counterexample :
    ∃ (X : IntervalSignal 4) (H : Fin 5 → Finset ℂ),
      X 0 = RealInterval.singleton 1 ∧
      X 1 = RealInterval.unitInterval ∧
      X 2 = RealInterval.singleton 0 ∧
      X 3 = RealInterval.singleton 0 ∧
      IsSelectiveTrace X 1 H ∧
      (0 : ℂ) ∉ convexHull ℝ (H (Fin.last 4) : Set ℂ) ∧
      (∀ z ∈ H (Fin.last 4), ‖z‖ = Real.sqrt 2) ∧
      sInf (amplitudeRange X 1) = 1 ∧
      1 < Real.sqrt 2 := by
  refine ⟨counterexampleSignal, counterexampleTrace, rfl, rfl, rfl, rfl,
    counterexampleTrace_isSelective, origin_not_mem_counterexampleHull,
    norm_eq_sqrt_two_on_counterexampleTrace, sInf_counterexample_eq_one, ?_⟩
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Papers.arxiv_2012_09778
