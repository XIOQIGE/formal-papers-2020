module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos P. Bakas, Vagelis Plevris, Andreas
   Langousis, Savvas A. Chatzichristofis, "ITSO: A novel Inverse Transform Sampling-based
   Optimization algorithm for stochastic search", arXiv:2001.02500v3,
   https://arxiv.org/abs/2001.02500v3, DOI: https://doi.org/10.1007/s00477-021-02025-w. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2001_02500.SamplingKernels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Short-ITSO Elite Bounding-Box Search, Performance Metrics, and Benchmark Suite

This module formalizes under standard Lean axioms the Short-ITSO elite bounding-box optimization
algorithm, the multi-run normalized convergence history metric, and the complete thirteen-function
benchmark suite from Sections 4 and 5 and Appendix B of Bakas, Plevris, Langousis, and
Chatzichristofis, *ITSO: A novel Inverse Transform Sampling-based Optimization algorithm for
stochastic search* (`arXiv:2001.02500v3`).

## Main declarations

* `Papers.arxiv_2001_02500.ShortItsoState`, `Papers.arxiv_2001_02500.shortItsoInit`,
  `Papers.arxiv_2001_02500.eliteCoordSamples`, `Papers.arxiv_2001_02500.shortItsoSample`,
  `Papers.arxiv_2001_02500.shortItsoCoordStep`, `Papers.arxiv_2001_02500.shortItsoOuterStep`,
  `Papers.arxiv_2001_02500.shortItsoTrajectory`: pure-data state and execution semantics of the
  Short-ITSO elite bounding-box algorithm, together with monotone incumbent decrease
  (`Papers.arxiv_2001_02500.shortItsoTrajectory_optiF_antitone`), history optimality invariants
  (`Papers.arxiv_2001_02500.shortItsoTrajectory_optiF_eq`,
  `Papers.arxiv_2001_02500.shortItsoTrajectory_history_eval_eq`,
  `Papers.arxiv_2001_02500.shortItsoTrajectory_optiF_le_history`), and hyperrectangular
  search-box invariance (`Papers.arxiv_2001_02500.shortItsoSample_mem_Icc`,
  `Papers.arxiv_2001_02500.shortItsoTrajectory_mem_searchBox`).
* `Papers.arxiv_2001_02500.meanRunEval`, `Papers.arxiv_2001_02500.minMaxNormalize`,
  `Papers.arxiv_2001_02500.optimizationHistoryMetric`,
  `Papers.arxiv_2001_02500.lt_rpow_one_tenth_of_mem_Ioo`: multi-run average objective evaluation,
  `[0, 1]` min-max trajectory normalization, cross-benchmark tenth-root performance metric `h`, and
  strict terminal-step magnification `t < t ^ (1 / 10)` on `(0, 1)`.
* `Papers.arxiv_2001_02500.fElliptic`, `Papers.arxiv_2001_02500.fCigar`,
  `Papers.arxiv_2001_02500.fCigtab`, `Papers.arxiv_2001_02500.fGriewank`,
  `Papers.arxiv_2001_02500.fQuartic`, `Papers.arxiv_2001_02500.fSchwefel`,
  `Papers.arxiv_2001_02500.fRastrigin`, `Papers.arxiv_2001_02500.fSphere`,
  `Papers.arxiv_2001_02500.fEllipsoid`, `Papers.arxiv_2001_02500.fAlpine`,
  `Papers.arxiv_2001_02500.fXj`, `Papers.arxiv_2001_02500.fX5`,
  `Papers.arxiv_2001_02500.fSinX`: all thirteen `n`-dimensional benchmark objectives, with
  continuity, sharp global lower bounds, exact global minimum values, and complete characterizations
  of `argMinSet` on `Set.univ` (and on `[-1/20, 1/20]ⁿ` for `fAlpine`).

## Source correspondence

* Section 4, Algorithm 2 (`main.tex`, lines 336–366): `ShortItsoState`, `shortItsoInit`,
  `eliteCoordSamples`, `shortItsoSample`, `shortItsoCoordStep`, `shortItsoOuterStep`,
  `shortItsoTrajectory`, `shortItsoSample_cons_mem_Icc`, `shortItsoSample_mem_Icc`,
  `shortItsoTrajectory_optiF_eq`, `shortItsoTrajectory_optiF_antitone`,
  `shortItsoTrajectory_history_eval_eq`, `shortItsoTrajectory_optiF_le_history`,
  `shortItsoTrajectory_mem_searchBox`.
* Section 5 (`main.tex`, lines 370–386, Equations 20–22): `meanRunEval`, `meanRunEval_const`,
  `inf'_le_meanRunEval`, `meanRunEval_le_sup'`, `minMaxNormalize`, `minMaxNormalize_mem_Icc`,
  `exists_minMaxNormalize_eq_zero`, `exists_minMaxNormalize_eq_one`, `minMaxNormalize_mono`,
  `optimizationHistoryMetric`, `optimizationHistoryMetric_mem_Icc`,
  `optimizationHistoryMetric_eq_zero_iff`, `optimizationHistoryMetric_strictMono`,
  `lt_rpow_one_tenth_of_mem_Ioo`.
* Appendix B (`main.tex`, lines 463–532, Equations 23–35): `fElliptic`, `fCigar`, `fCigtab`,
  `fGriewank`, `fQuartic`, `fSchwefel`, `fRastrigin`, `fSphere`, `fEllipsoid`, `fAlpine`, `fXj`,
  `fX5`, `fSinX`, and their global minimizer characterizations.

## Implementation notes

* Routine formalization conventions:
  - In Algorithm 2 (`main.tex`, lines 348–351), when the requested elite
    count `alpha` is `0` (or the sample list is empty), `shortItsoSample` returns the incumbent
    coordinate `optiX j` as a total fallback; for `alpha ≥ 1`, `shortItsoTrajectory` always has a
    nonempty evaluation history initialized by `[(x0, f x0)]`.
  - In Section 5 (`main.tex`, line 375 and Equation 21), `\hat{f}(\mathbf{x}_1),
    \hat{f}(\mathbf{x}_1), \dots` is a minor typographical repetition for `\hat{f}(\mathbf{x}_1),
    \hat{f}(\mathbf{x}_2), \dots, \hat{f}(\mathbf{x}_{f_e})`, and `[0, 1]` min-max normalization
    requires a non-constant evaluation vector `\min \mathbf{v} < \max \mathbf{v}` so that the
    denominator `\max \mathbf{v} - \min \mathbf{v}` is strictly positive.
  - In Appendix B (`main.tex`, Equation 23), the weight vector
    `10^3 \{0, \frac{1}{n-1}, \dots, 1\}` requires `2 ≤ n` for `1 / (n - 1)` to have a nonzero
    denominator, and because the first weight is `0`, `argMinSet fElliptic Set.univ` is the
    one-dimensional affine line `{x | ∀ j, j.1 ≠ 0 → x j = -3 / 2}`. Similarly, `fCigar` (Eq. 24)
    and `fCigtab` (Eq. 25) assume `[NeZero n]` so the boundary coordinates exist, `fEllipsoid`
    (Eq. 31, spelled `f_{elipsoid}` in the display) has unit coordinate weights matching the
    displayed formula `\sum_{j=1}^n (x_{ij} - \sqrt{2})^2`, and `fAlpine` (Eq. 32) vanishes on
    `Set.univ` whenever `x j = 0 ∨ Real.sin (x j) = -1 / 10` while having `{0}` as its unique
    global minimizer on `[-1 / 20, 1 / 20]ⁿ`.
-/

public section

open Set

namespace Papers.arxiv_2001_02500

/-! ### Section 1: Short-ITSO Elite Bounding-Box Algorithm -/

/-- Pure-data state of the Short-ITSO elite bounding-box optimization algorithm in dimension `n`,
recording the current probe vector `curX`, the incumbent best design vector `optiX`, the incumbent
best objective value `optiF`, and the chronological evaluation history `history`. -/
@[ext]
structure ShortItsoState (n : ℕ) where
  /-- Current probe vector mutated coordinate-by-coordinate during an inner sweep. -/
  curX : EuclideanSpace ℝ (Fin n)
  /-- Incumbent best design vector found so far. -/
  optiX : EuclideanSpace ℝ (Fin n)
  /-- Incumbent minimum objective value found so far. -/
  optiF : ℝ
  /-- Chronological list of evaluated pairs `(x, f x)`. -/
  history : List (EuclideanSpace ℝ (Fin n) × ℝ)

/-- Initial state of the Short-ITSO algorithm at starting vector `x0` for objective `f`. -/
def shortItsoInit {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) : ShortItsoState n :=
  ⟨x0, x0, f x0, [(x0, f x0)]⟩

/-- Explicit constructor formula for `shortItsoInit`. -/
theorem shortItsoInit_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    shortItsoInit f x0 = ⟨x0, x0, f x0, [(x0, f x0)]⟩ := by rfl

/-- Initial probe vector `curX` of `shortItsoInit`. -/
@[simp, grind =]
theorem shortItsoInit_curX {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    (shortItsoInit f x0).curX = x0 := by rfl

/-- Initial incumbent vector `optiX` of `shortItsoInit`. -/
@[simp, grind =]
theorem shortItsoInit_optiX {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    (shortItsoInit f x0).optiX = x0 := by rfl

/-- Initial incumbent value `optiF` of `shortItsoInit`. -/
@[simp, grind =]
theorem shortItsoInit_optiF {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    (shortItsoInit f x0).optiF = f x0 := by rfl

/-- Initial singleton evaluation history of `shortItsoInit`. -/
@[simp, grind =]
theorem shortItsoInit_history {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    (shortItsoInit f x0).history = [(x0, f x0)] := by rfl

/-- Coordinate `j` values extracted from the `alpha` lowest-objective entries of `history` after
sorting by objective evaluation in nondecreasing order. -/
noncomputable def eliteCoordSamples {n : ℕ} (alpha : ℕ)
    (history : List (EuclideanSpace ℝ (Fin n) × ℝ)) (j : Fin n) : List ℝ :=
  ((history.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))).take alpha).map (fun p ↦ p.1 j)

/-- Explicit formula for `eliteCoordSamples`. -/
theorem eliteCoordSamples_def {n : ℕ} (alpha : ℕ)
    (history : List (EuclideanSpace ℝ (Fin n) × ℝ)) (j : Fin n) :
    eliteCoordSamples alpha history j =
      ((history.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))).take alpha).map (fun p ↦ p.1 j) := by rfl

/-- Every coordinate value in `eliteCoordSamples alpha history j` arises from some entry of
`history`. -/
theorem exists_mem_history_of_mem_eliteCoordSamples {n : ℕ} {alpha : ℕ}
    {history : List (EuclideanSpace ℝ (Fin n) × ℝ)} {j : Fin n} {v : ℝ}
    (hv : v ∈ eliteCoordSamples alpha history j) :
    ∃ entry ∈ history, entry.1 j = v := by
  rw [eliteCoordSamples_def, List.mem_map] at hv
  rcases hv with ⟨entry, hentry_take, rfl⟩
  have hentry_sort := List.mem_of_mem_take hentry_take
  exact ⟨entry, List.mem_mergeSort.mp hentry_sort, rfl⟩

/-- Affine uniform sample across the empirical bounding interval `[min inpX, max inpX]` of a list
of elite coordinate values, returning `fallback` when `inpX` is empty. -/
def shortItsoSample (fallback : ℝ) (inpX : List ℝ) (u : ℝ) : ℝ :=
  match inpX with
  | [] => fallback
  | head :: tail =>
    let lo := tail.foldl min head
    let hi := tail.foldl max head
    lo + u * (hi - lo)

/-- Explicit match characterization of `shortItsoSample`. -/
theorem shortItsoSample_def (fallback : ℝ) (inpX : List ℝ) (u : ℝ) :
    shortItsoSample fallback inpX u =
      match inpX with
      | [] => fallback
      | head :: tail =>
        let lo := tail.foldl min head
        let hi := tail.foldl max head
        lo + u * (hi - lo) := by rfl

/-- Fallback value of `shortItsoSample` on an empty coordinate list. -/
@[simp, grind =]
theorem shortItsoSample_nil (fallback u : ℝ) :
    shortItsoSample fallback [] u = fallback := by rfl

/-- Empirical bounding-interval formula for `shortItsoSample` on a nonempty coordinate list. -/
@[simp, grind =]
theorem shortItsoSample_cons (fallback head : ℝ) (tail : List ℝ) (u : ℝ) :
    shortItsoSample fallback (head :: tail) u =
      tail.foldl min head + u * (tail.foldl max head - tail.foldl min head) := by rfl

private theorem foldl_min_le_init (acc : ℝ) (l : List ℝ) : l.foldl min acc ≤ acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih (min acc x)).trans (min_le_left acc x)

private theorem init_le_foldl_max (acc : ℝ) (l : List ℝ) : acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left acc x).trans (ih (max acc x))

private theorem le_foldl_min {a acc : ℝ} {l : List ℝ} (hacc : a ≤ acc)
    (hl : ∀ x ∈ l, a ≤ x) : a ≤ l.foldl min acc := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    exact ih (le_min hacc (hl x List.mem_cons_self)) fun y hy ↦ hl y (List.mem_cons_of_mem x hy)

private theorem foldl_max_le {b acc : ℝ} {l : List ℝ} (hacc : acc ≤ b)
    (hl : ∀ x ∈ l, x ≤ b) : l.foldl max acc ≤ b := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    exact ih (max_le hacc (hl x List.mem_cons_self)) fun y hy ↦ hl y (List.mem_cons_of_mem x hy)

/-- For a nonempty sample list `head :: tail` and uniform parameter `u ∈ [0, 1]`,
`shortItsoSample fallback (head :: tail) u` lies in the empirical bounding interval
`[tail.foldl min head, tail.foldl max head]`. -/
theorem shortItsoSample_cons_mem_Icc (fallback head : ℝ) (tail : List ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    shortItsoSample fallback (head :: tail) u ∈
      Set.Icc (tail.foldl min head) (tail.foldl max head) := by
  rw [shortItsoSample_cons]
  have hle : tail.foldl min head ≤ tail.foldl max head :=
    (foldl_min_le_init head tail).trans (init_le_foldl_max head tail)
  have hdiff : 0 ≤ tail.foldl max head - tail.foldl min head := sub_nonneg.mpr hle
  refine ⟨?_, ?_⟩
  · have hmul : 0 ≤ u * (tail.foldl max head - tail.foldl min head) := mul_nonneg hu.1 hdiff
    linarith
  · have hmul : u * (tail.foldl max head - tail.foldl min head) ≤
        1 * (tail.foldl max head - tail.foldl min head) :=
      mul_le_mul_of_nonneg_right hu.2 hdiff
    linarith

/-- If every element of `inpX` and `fallback` belong to `[a, b]` and `u ∈ [0, 1]`, then
`shortItsoSample fallback inpX u` belongs to `[a, b]`. -/
theorem shortItsoSample_mem_Icc {a b fallback : ℝ} {inpX : List ℝ} {u : ℝ}
    (hinp : ∀ x ∈ inpX, x ∈ Set.Icc a b) (hfb : fallback ∈ Set.Icc a b)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    shortItsoSample fallback inpX u ∈ Set.Icc a b := by
  cases inpX with
  | nil => exact hfb
  | cons head tail =>
    have hmem := shortItsoSample_cons_mem_Icc fallback head tail hu
    have hhead := hinp head List.mem_cons_self
    have hlo : a ≤ tail.foldl min head :=
      le_foldl_min hhead.1 fun x hx ↦ (hinp x (List.mem_cons_of_mem head hx)).1
    have hhi : tail.foldl max head ≤ b :=
      foldl_max_le hhead.2 fun x hx ↦ (hinp x (List.mem_cons_of_mem head hx)).2
    exact ⟨hlo.trans hmem.1, hmem.2.trans hhi⟩

/-- Single-coordinate Short-ITSO update along dimension `j` with uniform level `u`: updates
coordinate `j` of `s.curX` using `shortItsoSample`, evaluates `f`, records `(xNew, fNew)` in
`history`, updates `(curX, optiX, optiF)` if `fNew ≤ s.optiF`, and otherwise resets `curX` to
`s.optiX` while preserving `(optiX, optiF)`. -/
noncomputable def shortItsoCoordStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (alpha : ℕ)
    (s : ShortItsoState n) (j : Fin n) (u : ℝ) : ShortItsoState n :=
  let xNew := updateCoord s.curX j
    (shortItsoSample (s.optiX j) (eliteCoordSamples alpha s.history j) u)
  let fNew := f xNew
  let histNew := (xNew, fNew) :: s.history
  if fNew ≤ s.optiF then
    ⟨xNew, xNew, fNew, histNew⟩
  else
    ⟨s.optiX, s.optiX, s.optiF, histNew⟩

/-- Explicit conditional formula for `shortItsoCoordStep`. -/
theorem shortItsoCoordStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (alpha : ℕ)
    (s : ShortItsoState n) (j : Fin n) (u : ℝ) :
    shortItsoCoordStep f alpha s j u =
      let xNew := updateCoord s.curX j
        (shortItsoSample (s.optiX j) (eliteCoordSamples alpha s.history j) u)
      let fNew := f xNew
      let histNew := (xNew, fNew) :: s.history
      if fNew ≤ s.optiF then
        ⟨xNew, xNew, fNew, histNew⟩
      else
        ⟨s.optiX, s.optiX, s.optiF, histNew⟩ := by
  rfl

/-- Full outer iteration of Short-ITSO sweeping across all coordinates `j : Fin n` with uniform
levels `u : Fin n → ℝ`. -/
noncomputable def shortItsoOuterStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (alpha : ℕ)
    (s : ShortItsoState n) (u : Fin n → ℝ) : ShortItsoState n :=
  Fin.foldl n (fun acc j ↦ shortItsoCoordStep f alpha acc j (u j)) s

/-- Explicit `Fin.foldl` formula for `shortItsoOuterStep`. -/
theorem shortItsoOuterStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (alpha : ℕ)
    (s : ShortItsoState n) (u : Fin n → ℝ) :
    shortItsoOuterStep f alpha s u =
      Fin.foldl n (fun acc j ↦ shortItsoCoordStep f alpha acc j (u j)) s := by
  rfl

/-- Trajectory of Short-ITSO states indexed by outer iteration `k : ℕ`, initialized at `x0` and
driven by uniform sample arrays `u : ℕ → Fin n → ℝ`. -/
noncomputable def shortItsoTrajectory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (alpha : ℕ)
    (x0 : EuclideanSpace ℝ (Fin n)) (u : ℕ → Fin n → ℝ) : ℕ → ShortItsoState n
  | 0 => shortItsoInit f x0
  | k + 1 => shortItsoOuterStep f alpha (shortItsoTrajectory f alpha x0 u k) (u k)

/-- Initial state of `shortItsoTrajectory` at outer iteration `0`. -/
@[simp]
theorem shortItsoTrajectory_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (alpha : ℕ)
    (x0 : EuclideanSpace ℝ (Fin n)) (u : ℕ → Fin n → ℝ) :
    shortItsoTrajectory f alpha x0 u 0 = shortItsoInit f x0 := by rfl

/-- One-step outer recursion for `shortItsoTrajectory` at outer iteration `k + 1`. -/
@[simp]
theorem shortItsoTrajectory_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (alpha : ℕ)
    (x0 : EuclideanSpace ℝ (Fin n)) (u : ℕ → Fin n → ℝ) (k : ℕ) :
    shortItsoTrajectory f alpha x0 u (k + 1) =
      shortItsoOuterStep f alpha (shortItsoTrajectory f alpha x0 u k) (u k) := by rfl

private theorem fin_foldl_preserve {α : Type*} (P : α → Prop) :
    ∀ (n : ℕ) (step : α → Fin n → α) (init : α),
      P init → (∀ acc j, P acc → P (step acc j)) → P (Fin.foldl n step init)
  | 0, step, init, h0, _ => by simpa [Fin.foldl_zero] using h0
  | n + 1, step, init, h0, hstep => by
    rw [Fin.foldl_succ]
    exact fin_foldl_preserve P n (fun acc i ↦ step acc i.succ) (step init 0)
      (hstep init 0 h0) (fun acc i hacc ↦ hstep acc i.succ hacc)

private theorem shortItsoOuterStep_preserve {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {alpha : ℕ} {s : ShortItsoState n} {u : Fin n → ℝ} (P : ShortItsoState n → Prop)
    (h0 : P s) (hstep : ∀ acc j, P acc → P (shortItsoCoordStep f alpha acc j (u j))) :
    P (shortItsoOuterStep f alpha s u) :=
  fin_foldl_preserve P n (fun acc j ↦ shortItsoCoordStep f alpha acc j (u j)) s h0 hstep

/-- A single coordinate step of Short-ITSO never increases the incumbent value `optiF`. -/
theorem shortItsoCoordStep_optiF_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (alpha : ℕ)
    (s : ShortItsoState n) (j : Fin n) (u : ℝ) :
    (shortItsoCoordStep f alpha s j u).optiF ≤ s.optiF := by
  rw [shortItsoCoordStep_def]
  dsimp only
  split_ifs with h
  · exact h
  · exact le_rfl

/-- A full outer sweep of Short-ITSO never increases the incumbent value `optiF`. -/
theorem shortItsoOuterStep_optiF_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (alpha : ℕ)
    (s : ShortItsoState n) (u : Fin n → ℝ) :
    (shortItsoOuterStep f alpha s u).optiF ≤ s.optiF := by
  exact shortItsoOuterStep_preserve (fun acc ↦ acc.optiF ≤ s.optiF) le_rfl fun acc j hacc ↦
    (shortItsoCoordStep_optiF_le f alpha acc j (u j)).trans hacc

/-- At every outer iteration `k`, the incumbent value `optiF` equals `f` evaluated at the incumbent
design vector `optiX`. -/
theorem shortItsoTrajectory_optiF_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (alpha : ℕ)
    (x0 : EuclideanSpace ℝ (Fin n)) (u : ℕ → Fin n → ℝ) (k : ℕ) :
    (shortItsoTrajectory f alpha x0 u k).optiF =
      f (shortItsoTrajectory f alpha x0 u k).optiX := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [shortItsoTrajectory_succ]
    refine shortItsoOuterStep_preserve (fun acc ↦ acc.optiF = f acc.optiX) ih ?_
    intro acc j hacc
    rw [shortItsoCoordStep_def]
    dsimp only
    split_ifs
    · rfl
    · exact hacc

/-- Incumbent objective values `optiF` along any Short-ITSO trajectory form a monotonically
nonincreasing sequence. -/
theorem shortItsoTrajectory_optiF_antitone {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (alpha : ℕ) (x0 : EuclideanSpace ℝ (Fin n)) (u : ℕ → Fin n → ℝ) :
    Antitone (fun k ↦ (shortItsoTrajectory f alpha x0 u k).optiF) := by
  exact antitone_nat_of_succ_le fun k ↦
    shortItsoOuterStep_optiF_le f alpha (shortItsoTrajectory f alpha x0 u k) (u k)

/-- Every `(p, val)` stored in the evaluation history of `shortItsoTrajectory` satisfies
`val = f p`. -/
theorem shortItsoTrajectory_history_eval_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (alpha : ℕ) (x0 : EuclideanSpace ℝ (Fin n)) (u : ℕ → Fin n → ℝ) (k : ℕ) :
    ∀ {p : EuclideanSpace ℝ (Fin n)} {val : ℝ},
      (p, val) ∈ (shortItsoTrajectory f alpha x0 u k).history → val = f p := by
  induction k with
  | zero =>
    intro p val hmem
    simp only [shortItsoTrajectory_zero, shortItsoInit_history, List.mem_singleton,
      Prod.mk.injEq] at hmem
    rw [hmem.1, hmem.2]
  | succ k ih =>
    rw [shortItsoTrajectory_succ]
    refine shortItsoOuterStep_preserve
      (fun acc ↦ ∀ {p val}, (p, val) ∈ acc.history → val = f p) ih ?_
    intro acc j hacc p val hmem
    have hhist : (shortItsoCoordStep f alpha acc j (u k j)).history =
        (updateCoord acc.curX j
          (shortItsoSample (acc.optiX j) (eliteCoordSamples alpha acc.history j) (u k j)),
          f (updateCoord acc.curX j
            (shortItsoSample (acc.optiX j) (eliteCoordSamples alpha acc.history j) (u k j)))) ::
          acc.history := by
      rw [shortItsoCoordStep_def]
      dsimp only
      split_ifs <;> rfl
    rw [hhist, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · rw [Prod.mk.injEq] at heq
      rw [heq.1, heq.2]
    · exact hacc htail

/-- The incumbent objective value `optiF` at outer iteration `k` is less than or equal to every
objective evaluation recorded in the history up to iteration `k`. -/
theorem shortItsoTrajectory_optiF_le_history {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (alpha : ℕ) (x0 : EuclideanSpace ℝ (Fin n)) (u : ℕ → Fin n → ℝ) (k : ℕ) :
    ∀ {p : EuclideanSpace ℝ (Fin n)} {val : ℝ},
      (p, val) ∈ (shortItsoTrajectory f alpha x0 u k).history →
        (shortItsoTrajectory f alpha x0 u k).optiF ≤ val := by
  induction k with
  | zero =>
    intro p val hmem
    simp only [shortItsoTrajectory_zero, shortItsoInit_history, List.mem_singleton,
      Prod.mk.injEq] at hmem
    simp only [shortItsoTrajectory_zero, shortItsoInit_optiF, hmem.2, le_rfl]
  | succ k ih =>
    rw [shortItsoTrajectory_succ]
    refine shortItsoOuterStep_preserve
      (fun acc ↦ ∀ {p val}, (p, val) ∈ acc.history → acc.optiF ≤ val) ih ?_
    intro acc j hacc p val hmem
    rw [shortItsoCoordStep_def] at hmem ⊢
    dsimp only at hmem ⊢
    split_ifs at hmem ⊢ with hle
    · rw [List.mem_cons] at hmem
      rcases hmem with heq | htail
      · rw [Prod.mk.injEq] at heq
        exact heq.2.ge
      · exact hle.trans (hacc htail)
    · rw [List.mem_cons] at hmem
      rcases hmem with heq | htail
      · rw [Prod.mk.injEq] at heq
        linarith [heq.2]
      · exact hacc htail

/-- Search-box invariance of `shortItsoTrajectory`: if `x0 ∈ searchBox lb ub` and all uniform
inputs lie in `[0, 1]`, then at every outer iteration `k`, `optiX`, `curX`, and all design vectors
stored in `history` belong to `searchBox lb ub`. -/
theorem shortItsoTrajectory_mem_searchBox {n : ℕ} {lb ub : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {alpha : ℕ} {x0 : EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Fin n → ℝ} (hx0 : x0 ∈ searchBox lb ub)
    (hu : ∀ k j, u k j ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (shortItsoTrajectory f alpha x0 u k).optiX ∈ searchBox lb ub ∧
      (shortItsoTrajectory f alpha x0 u k).curX ∈ searchBox lb ub ∧
      ∀ {p : EuclideanSpace ℝ (Fin n)} {val : ℝ},
        (p, val) ∈ (shortItsoTrajectory f alpha x0 u k).history → p ∈ searchBox lb ub := by
  induction k with
  | zero =>
    refine ⟨hx0, hx0, ?_⟩
    intro p val hmem
    simp only [shortItsoTrajectory_zero, shortItsoInit_history, List.mem_singleton,
      Prod.mk.injEq] at hmem
    rwa [hmem.1]
  | succ k ih =>
    rw [shortItsoTrajectory_succ]
    refine shortItsoOuterStep_preserve
      (fun acc ↦ acc.optiX ∈ searchBox lb ub ∧ acc.curX ∈ searchBox lb ub ∧
        ∀ {p val}, (p, val) ∈ acc.history → p ∈ searchBox lb ub) ih ?_
    intro acc j ⟨hopt, hcur, hhist⟩
    have hinp : ∀ v ∈ eliteCoordSamples alpha acc.history j, v ∈ Set.Icc (lb j) (ub j) := by
      intro v hv
      rcases exists_mem_history_of_mem_eliteCoordSamples hv with ⟨⟨p, val⟩, hp_mem, rfl⟩
      exact mem_searchBox_iff.mp (hhist hp_mem) j
    have hfb : acc.optiX j ∈ Set.Icc (lb j) (ub j) := mem_searchBox_iff.mp hopt j
    have hsample : shortItsoSample (acc.optiX j) (eliteCoordSamples alpha acc.history j)
        (u k j) ∈ Set.Icc (lb j) (ub j) :=
      shortItsoSample_mem_Icc hinp hfb (hu k j)
    have hxNew : updateCoord acc.curX j
        (shortItsoSample (acc.optiX j) (eliteCoordSamples alpha acc.history j) (u k j)) ∈
        searchBox lb ub :=
      updateCoord_mem_searchBox hcur hsample
    rw [shortItsoCoordStep_def]
    dsimp only
    split_ifs
    · refine ⟨hxNew, hxNew, ?_⟩
      intro p val hmem
      rw [List.mem_cons] at hmem
      rcases hmem with heq | htail
      · rw [Prod.mk.injEq] at heq
        rwa [heq.1]
      · exact hhist htail
    · refine ⟨hopt, hopt, ?_⟩
      intro p val hmem
      rw [List.mem_cons] at hmem
      rcases hmem with heq | htail
      · rw [Prod.mk.injEq] at heq
        rwa [heq.1]
      · exact hhist htail

/-! ### Section 2: Multi-Run Average, Min-Max Normalization, and `h`-Metric -/

/-- Arithmetic mean `(∑ k, evals k) / r` of `r` independent optimization run evaluations at a fixed
iteration step. -/
noncomputable def meanRunEval {r : ℕ} (evals : Fin r → ℝ) : ℝ :=
  (∑ k : Fin r, evals k) / (r : ℝ)

/-- Explicit formula for `meanRunEval`. -/
theorem meanRunEval_def {r : ℕ} (evals : Fin r → ℝ) :
    meanRunEval evals = (∑ k : Fin r, evals k) / (r : ℝ) := by
  rfl

/-- For `r ≠ 0`, the multi-run average of a constant evaluation family equals that constant. -/
@[simp]
theorem meanRunEval_const {r : ℕ} [NeZero r] (c : ℝ) :
    meanRunEval (fun _ : Fin r ↦ c) = c := by
  rw [meanRunEval_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (NeZero.ne r))]

/-- For `r ≠ 0`, `meanRunEval evals` is bounded below by the minimum run evaluation. -/
theorem inf'_le_meanRunEval {r : ℕ} [NeZero r] (evals : Fin r → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty evals ≤ meanRunEval evals := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  rw [meanRunEval_def, le_div_iff₀ hr_pos]
  have hconst : Finset.univ.inf' Finset.univ_nonempty evals * (r : ℝ) =
      ∑ _ : Fin r, Finset.univ.inf' Finset.univ_nonempty evals := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [hconst]
  exact Finset.sum_le_sum fun k _ ↦ Finset.inf'_le evals (Finset.mem_univ k)

/-- For `r ≠ 0`, `meanRunEval evals` is bounded above by the maximum run evaluation. -/
theorem meanRunEval_le_sup' {r : ℕ} [NeZero r] (evals : Fin r → ℝ) :
    meanRunEval evals ≤ Finset.univ.sup' Finset.univ_nonempty evals := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  rw [meanRunEval_def, div_le_iff₀ hr_pos]
  have hsup : Finset.univ.sup' Finset.univ_nonempty evals * (r : ℝ) =
      ∑ _ : Fin r, Finset.univ.sup' Finset.univ_nonempty evals := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [hsup]
  exact Finset.sum_le_sum fun k _ ↦ Finset.le_sup' (f := evals) (Finset.mem_univ k)

/-- Min-max normalization `(v i - min v) / (max v - min v)` mapping a finite trajectory `v` of
length `T ≥ 1` into `[0, 1]`. -/
noncomputable def minMaxNormalize {T : ℕ} [NeZero T] (v : Fin T → ℝ) (i : Fin T) : ℝ :=
  (v i - Finset.univ.inf' Finset.univ_nonempty v) /
    (Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v)

/-- Explicit formula for `minMaxNormalize`. -/
theorem minMaxNormalize_def {T : ℕ} [NeZero T] (v : Fin T → ℝ) (i : Fin T) :
    minMaxNormalize v i =
      (v i - Finset.univ.inf' Finset.univ_nonempty v) /
        (Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v) := by
  rfl

/-- When `v` is non-constant (`min v < max v`), every normalized entry `minMaxNormalize v i` lies
in `[0, 1]`. -/
theorem minMaxNormalize_mem_Icc {T : ℕ} [NeZero T] {v : Fin T → ℝ}
    (h : Finset.univ.inf' Finset.univ_nonempty v < Finset.univ.sup' Finset.univ_nonempty v)
    (i : Fin T) :
    minMaxNormalize v i ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < Finset.univ.sup' Finset.univ_nonempty v -
      Finset.univ.inf' Finset.univ_nonempty v := sub_pos.mpr h
  have hlo : Finset.univ.inf' Finset.univ_nonempty v ≤ v i :=
    Finset.inf'_le v (Finset.mem_univ i)
  have hhi : v i ≤ Finset.univ.sup' Finset.univ_nonempty v :=
    Finset.le_sup' (f := v) (Finset.mem_univ i)
  rw [minMaxNormalize_def]
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le, (div_le_one hden).mpr (sub_le_sub_right hhi _)⟩

/-- When `min v < max v`, `minMaxNormalize v i = 0` if and only if `v i` attains the trajectory
minimum. -/
theorem minMaxNormalize_eq_zero_iff {T : ℕ} [NeZero T] {v : Fin T → ℝ}
    (h : Finset.univ.inf' Finset.univ_nonempty v < Finset.univ.sup' Finset.univ_nonempty v)
    (i : Fin T) :
    minMaxNormalize v i = 0 ↔ v i = Finset.univ.inf' Finset.univ_nonempty v := by
  have hden_ne : Finset.univ.sup' Finset.univ_nonempty v -
      Finset.univ.inf' Finset.univ_nonempty v ≠ 0 := sub_ne_zero.mpr h.ne'
  rw [minMaxNormalize_def, div_eq_zero_iff, or_iff_left hden_ne, sub_eq_zero]

/-- When `min v < max v`, at least one step `i` satisfies `minMaxNormalize v i = 0`. -/
theorem exists_minMaxNormalize_eq_zero {T : ℕ} [NeZero T] {v : Fin T → ℝ}
    (h : Finset.univ.inf' Finset.univ_nonempty v < Finset.univ.sup' Finset.univ_nonempty v) :
    ∃ i : Fin T, minMaxNormalize v i = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  exact ⟨i, (minMaxNormalize_eq_zero_iff h i).mpr hi.symm⟩

/-- When `min v < max v`, `minMaxNormalize v i = 1` if and only if `v i` attains the trajectory
maximum. -/
theorem minMaxNormalize_eq_one_iff {T : ℕ} [NeZero T] {v : Fin T → ℝ}
    (h : Finset.univ.inf' Finset.univ_nonempty v < Finset.univ.sup' Finset.univ_nonempty v)
    (i : Fin T) :
    minMaxNormalize v i = 1 ↔ v i = Finset.univ.sup' Finset.univ_nonempty v := by
  have hden_ne : Finset.univ.sup' Finset.univ_nonempty v -
      Finset.univ.inf' Finset.univ_nonempty v ≠ 0 := sub_ne_zero.mpr h.ne'
  rw [minMaxNormalize_def, div_eq_one_iff_eq hden_ne, sub_left_inj]

/-- When `min v < max v`, at least one step `i` satisfies `minMaxNormalize v i = 1`. -/
theorem exists_minMaxNormalize_eq_one {T : ℕ} [NeZero T] {v : Fin T → ℝ}
    (h : Finset.univ.inf' Finset.univ_nonempty v < Finset.univ.sup' Finset.univ_nonempty v) :
    ∃ i : Fin T, minMaxNormalize v i = 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  exact ⟨i, (minMaxNormalize_eq_one_iff h i).mpr hi.symm⟩

/-- When `min v < max v`, `minMaxNormalize v` preserves order between any two trajectory entries. -/
theorem minMaxNormalize_mono {T : ℕ} [NeZero T] {v : Fin T → ℝ}
    (h : Finset.univ.inf' Finset.univ_nonempty v < Finset.univ.sup' Finset.univ_nonempty v)
    {i j : Fin T} (hij : v i ≤ v j) :
    minMaxNormalize v i ≤ minMaxNormalize v j := by
  have hden : 0 < Finset.univ.sup' Finset.univ_nonempty v -
      Finset.univ.inf' Finset.univ_nonempty v := sub_pos.mpr h
  rw [minMaxNormalize_def, minMaxNormalize_def, div_le_div_iff_of_pos_right hden]
  exact sub_le_sub_right hij _

/-- Tenth-root cross-benchmark optimization history metric
`((∑ l, fNorm l i) / m) ^ (1 / 10)` aggregating `m` normalized trajectories at iteration `i`. -/
noncomputable def optimizationHistoryMetric {m T : ℕ} (fNorm : Fin m → Fin T → ℝ)
    (i : Fin T) : ℝ :=
  ((∑ l : Fin m, fNorm l i) / (m : ℝ)) ^ ((1 : ℝ) / 10)

/-- Explicit formula for `optimizationHistoryMetric`. -/
theorem optimizationHistoryMetric_def {m T : ℕ} (fNorm : Fin m → Fin T → ℝ) (i : Fin T) :
    optimizationHistoryMetric fNorm i =
      ((∑ l : Fin m, fNorm l i) / (m : ℝ)) ^ ((1 : ℝ) / 10) := by
  rfl

private theorem mean_fNorm_mem_Icc {m T : ℕ} [NeZero m] {fNorm : Fin m → Fin T → ℝ} {i : Fin T}
    (hf : ∀ l, fNorm l i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ l : Fin m, fNorm l i) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨div_nonneg (Finset.sum_nonneg fun l _ ↦ (hf l).1) hm_pos.le,
    (div_le_one hm_pos).mpr ?_⟩
  calc ∑ l : Fin m, fNorm l i ≤ ∑ _ : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun l _ ↦ (hf l).2
    _ = (m : ℝ) := by simp [Finset.sum_const]

/-- For `m ≠ 0`, if each normalized benchmark value `fNorm l i` lies in `[0, 1]`, then
`optimizationHistoryMetric fNorm i` lies in `[0, 1]`. -/
theorem optimizationHistoryMetric_mem_Icc {m T : ℕ} [NeZero m] {fNorm : Fin m → Fin T → ℝ}
    {i : Fin T} (hf : ∀ l, fNorm l i ∈ Set.Icc (0 : ℝ) 1) :
    optimizationHistoryMetric fNorm i ∈ Set.Icc (0 : ℝ) 1 := by
  have havg := mean_fNorm_mem_Icc hf
  rw [optimizationHistoryMetric_def]
  exact ⟨Real.rpow_nonneg havg.1 _, Real.rpow_le_one havg.1 havg.2 (by norm_num)⟩

/-- For `m ≠ 0` and `[0, 1]`-valued normalized evaluations, `optimizationHistoryMetric fNorm i = 0`
if and only if every benchmark l attains `fNorm l i = 0` simultaneously at step `i`. -/
theorem optimizationHistoryMetric_eq_zero_iff {m T : ℕ} [NeZero m] {fNorm : Fin m → Fin T → ℝ}
    {i : Fin T} (hf : ∀ l, fNorm l i ∈ Set.Icc (0 : ℝ) 1) :
    optimizationHistoryMetric fNorm i = 0 ↔ ∀ l, fNorm l i = 0 := by
  have havg := mean_fNorm_mem_Icc hf
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [optimizationHistoryMetric_def, Real.rpow_eq_zero havg.1 (by norm_num), div_eq_zero_iff,
    or_iff_left hm_ne, Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ (hf l).1)]
  simp

/-- Strict monotonicity of `optimizationHistoryMetric` with respect to the nonnegative cross-suite
average `(∑ l, fNorm l i) / m`. -/
theorem optimizationHistoryMetric_strictMono {m T : ℕ}
    {fNorm₁ fNorm₂ : Fin m → Fin T → ℝ} {i₁ i₂ : Fin T}
    (hnn : 0 ≤ (∑ l : Fin m, fNorm₁ l i₁) / (m : ℝ))
    (hlt : (∑ l : Fin m, fNorm₁ l i₁) / (m : ℝ) < (∑ l : Fin m, fNorm₂ l i₂) / (m : ℝ)) :
    optimizationHistoryMetric fNorm₁ i₁ < optimizationHistoryMetric fNorm₂ i₂ := by
  rw [optimizationHistoryMetric_def, optimizationHistoryMetric_def]
  exact Real.rpow_lt_rpow hnn hlt (by norm_num)

/-- Terminal-step magnification of the tenth-root exponent: for every `t ∈ (0, 1)`,
`t < t ^ (1 / 10)`. -/
theorem lt_rpow_one_tenth_of_mem_Ioo :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < t ^ ((1 : ℝ) / 10) := by
  intro t ht
  simpa [Real.rpow_one] using
    Real.rpow_lt_rpow_of_exponent_gt ht.1 ht.2 (by norm_num : (1 : ℝ) / 10 < 1)

/-! ### Section 3: Appendix B Benchmark Function Suite -/

private theorem continuous_coord {n : ℕ} (j : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
  (continuous_apply j).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

private theorem continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t ha ih =>
    have hcons : (fun x ↦ ∑ i ∈ t.cons a ha, g i x) =
        fun x ↦ g a x + ∑ i ∈ t, g i x := funext fun _ ↦ Finset.sum_cons ha
    rw [hcons]
    exact (hg a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private theorem continuous_prod {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∏ i ∈ s, g i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t ha ih =>
    have hcons : (fun x ↦ ∏ i ∈ t.cons a ha, g i x) =
        fun x ↦ g a x * ∏ i ∈ t, g i x := funext fun _ ↦ Finset.prod_cons ha
    rw [hcons]
    exact (hg a (Finset.mem_cons_self a t)).mul
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private theorem argMinSet_univ_eq_singleton_of_unique_min {α : Type*} {f : α → ℝ} {xStar : α}
    {c : ℝ} (hval : f xStar = c) (hle : ∀ x, c ≤ f x) (huniq : ∀ x, f x ≤ c → x = xStar) :
    argMinSet f Set.univ = {xStar} := by
  ext x
  rw [mem_argMinSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    exact huniq x ((hmin xStar (Set.mem_univ xStar)).trans_eq hval)
  · rintro rfl
    exact ⟨Set.mem_univ x, fun y _ ↦ hval.trans_le (hle y)⟩

private theorem argMinSet_sum_eq_singleton {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (g : Fin n → ℝ → ℝ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, f x = ∑ j : Fin n, g j (x j)) (hval : f xStar = 0)
    (hnn : ∀ j t, 0 ≤ g j t) (hzero : ∀ j t, g j t = 0 → t = xStar j) :
    argMinSet f Set.univ = {xStar} := by
  refine argMinSet_univ_eq_singleton_of_unique_min hval
    (fun x ↦ by rw [hf]; exact Finset.sum_nonneg fun j _ ↦ hnn j (x j)) fun x hx ↦ ?_
  have heq0 : ∑ j : Fin n, g j (x j) = 0 :=
    le_antisymm ((hf x).symm.trans_le hx) (Finset.sum_nonneg fun j _ ↦ hnn j (x j))
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnn j (x j))] at heq0
  ext j
  exact hzero j (x j) (heq0 j (Finset.mem_univ j))

/-! #### 1. Elliptic benchmark `fElliptic` -/

/-- Shifted elliptic benchmark
`∑ j, (1000 * (j / (n - 1))) * (x j + 3 / 2) ^ 2` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fElliptic {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, (1000 * ((j.1 : ℝ) / ((n : ℝ) - 1))) * (x j + 3 / 2) ^ 2

/-- Explicit formula for `fElliptic`. -/
theorem fElliptic_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fElliptic x = ∑ j : Fin n, (1000 * ((j.1 : ℝ) / ((n : ℝ) - 1))) * (x j + 3 / 2) ^ 2 := by
  rfl

/-- Continuity of `fElliptic`. -/
theorem continuous_fElliptic {n : ℕ} : Continuous (fElliptic (n := n)) := by
  unfold fElliptic
  exact continuous_sum _ fun j _ ↦
    continuous_const.mul (((continuous_coord j).add continuous_const).pow 2)

/-- For `2 ≤ n`, `fElliptic` is nonnegative everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem fElliptic_nonneg {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fElliptic x := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden : 0 < (n : ℝ) - 1 := by linarith
  rw [fElliptic_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
  exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hj hden.le)) (sq_nonneg _)

/-- `fElliptic` vanishes at the constant vector `constVec n (-3 / 2)`. -/
@[simp]
theorem fElliptic_constVec {n : ℕ} : fElliptic (constVec n (-3 / 2)) = 0 := by
  rw [fElliptic_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [constVec_apply]
  ring

/-- For `2 ≤ n`, the global minimizers of `fElliptic` on `Set.univ` are precisely the vectors `x`
satisfying `x j = -3 / 2` for every coordinate `j` with `j.1 ≠ 0` (since the `j = 0` weight is
zero). -/
theorem mem_argMinSet_fElliptic_univ_iff {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ argMinSet fElliptic Set.univ ↔ ∀ j : Fin n, j.1 ≠ 0 → x j = -3 / 2 := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden : 0 < (n : ℝ) - 1 := by linarith
  rw [mem_argMinSet_iff]
  constructor
  · rintro ⟨_, hmin⟩ j hj
    have hle0 : fElliptic x ≤ 0 :=
      (hmin (constVec n (-3 / 2)) (Set.mem_univ _)).trans_eq fElliptic_constVec
    have heq0 : fElliptic x = 0 := le_antisymm hle0 (fElliptic_nonneg hn x)
    rw [fElliptic_def, Finset.sum_eq_zero_iff_of_nonneg] at heq0
    · have hterm := heq0 j (Finset.mem_univ j)
      have hj_pos : (0 : ℝ) < (j.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
      have hw_pos : 0 < 1000 * ((j.1 : ℝ) / ((n : ℝ) - 1)) :=
        mul_pos (by norm_num) (div_pos hj_pos hden)
      have hsq : (x j + 3 / 2) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hw_pos.ne'
      linarith [sq_eq_zero_iff.mp hsq]
    · intro k _
      exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg k.1) hden.le))
        (sq_nonneg _)
  · intro hx
    have hval : fElliptic x = 0 := by
      rw [fElliptic_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.1 = 0
      · simp [hj]
      · rw [hx j hj]
        ring
    exact ⟨Set.mem_univ x, fun y _ ↦ hval.trans_le (fElliptic_nonneg hn y)⟩

/-! #### 2. Cigar benchmark `fCigar` -/

/-- Hybrid quadratic-`L¹` cigar benchmark `x 0 ^ 2 + ∑ j ≠ 0, |x j|` for `n ≥ 1`. -/
noncomputable def fCigar {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x 0 ^ 2 + ∑ j ∈ Finset.univ.erase 0, |x j|

/-- Explicit formula for `fCigar`. -/
theorem fCigar_def {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    fCigar x = x 0 ^ 2 + ∑ j ∈ Finset.univ.erase 0, |x j| := by
  rfl

/-- Continuity of `fCigar`. -/
theorem continuous_fCigar {n : ℕ} [NeZero n] : Continuous (fCigar (n := n)) := by
  unfold fCigar
  exact ((continuous_coord 0).pow 2).add (continuous_sum _ fun j _ ↦ (continuous_coord j).abs)

/-- `fCigar` is nonnegative everywhere. -/
theorem fCigar_nonneg {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ fCigar x := by
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `fCigar` vanishes at the origin `0`. -/
@[simp]
theorem fCigar_zero {n : ℕ} [NeZero n] : fCigar (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [fCigar_def]

/-- The unique global minimizer of `fCigar` on `Set.univ` is `0`. -/
theorem argMinSet_fCigar_univ {n : ℕ} [NeZero n] :
    argMinSet (fCigar (n := n)) Set.univ = {0} := by
  refine argMinSet_univ_eq_singleton_of_unique_min fCigar_zero fCigar_nonneg fun x hx ↦ ?_
  rw [fCigar_def] at hx
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin n), |x j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hsum_eq : ∑ j ∈ Finset.univ.erase (0 : Fin n), |x j| = 0 :=
    le_antisymm (by linarith [sq_nonneg (x 0)]) hsum_nn
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hsum_eq
  ext j
  by_cases hj : j = 0
  · subst hj; simpa using hx0
  · simpa using abs_eq_zero.mp (hsum_eq j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))

/-! #### 3. Cigtab benchmark `fCigtab` -/

/-- Hybrid quadratic-`L¹` cigtab benchmark combining squared first and last coordinates with `L¹`
penalties on interior coordinates for `n ≥ 1`. -/
noncomputable def fCigtab {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x 0 ^ 2 + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 + 1 < n), |x j|) +
    x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2

/-- Explicit formula for `fCigtab`. -/
theorem fCigtab_def {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    fCigtab x =
      x 0 ^ 2 + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 + 1 < n), |x j|) +
        x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 := by rfl

/-- Continuity of `fCigtab`. -/
theorem continuous_fCigtab {n : ℕ} [NeZero n] : Continuous (fCigtab (n := n)) := by
  unfold fCigtab
  exact (((continuous_coord 0).pow 2).add
    (continuous_sum _ fun j _ ↦ (continuous_coord j).abs)).add ((continuous_coord _).pow 2)

/-- `fCigtab` is nonnegative everywhere. -/
theorem fCigtab_nonneg {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ fCigtab x := by
  exact add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (sq_nonneg _)

/-- `fCigtab` vanishes at the origin `0`. -/
@[simp]
theorem fCigtab_zero {n : ℕ} [NeZero n] : fCigtab (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [fCigtab_def]

/-- The unique global minimizer of `fCigtab` on `Set.univ` is `0`. -/
theorem argMinSet_fCigtab_univ {n : ℕ} [NeZero n] :
    argMinSet (fCigtab (n := n)) Set.univ = {0} := by
  refine argMinSet_univ_eq_singleton_of_unique_min fCigtab_zero fCigtab_nonneg fun x hx ↦ ?_
  rw [fCigtab_def] at hx
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let midSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 0 < j.1 ∧ j.1 + 1 < n)
  have hmid_nn : 0 ≤ ∑ j ∈ midSet, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (x lastIdx)])
    (sq_nonneg _))
  have hxlast : x lastIdx = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (x 0)])
    (sq_nonneg _))
  have hmid_eq : ∑ j ∈ midSet, |x j| = 0 :=
    le_antisymm (by linarith [sq_nonneg (x 0), sq_nonneg (x lastIdx)]) hmid_nn
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hmid_eq
  ext j
  by_cases hj0 : j.1 = 0
  · have hjeq : j = 0 := Fin.ext (by simpa [Fin.val_zero] using hj0)
    simpa [hjeq] using hx0
  · by_cases hjn : j.1 + 1 < n
    · exact abs_eq_zero.mp
        (hmid_eq j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hj0, hjn⟩))
    · have hjeq : j = lastIdx := Fin.ext (by change j.1 = n - 1; omega)
      simpa [hjeq] using hxlast

/-! #### 4. Griewank benchmark `fGriewank` -/

/-- Multimodal Griewank benchmark
`1 + (1 / 4000) * ∑ j, x j ^ 2 - ∏ j, cos (x j / √(j + 1))`. -/
noncomputable def fGriewank {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + (1 / 4000 : ℝ) * (∑ j : Fin n, x j ^ 2) -
    ∏ j : Fin n, Real.cos (x j / Real.sqrt ((j.1 : ℝ) + 1))

/-- Explicit formula for `fGriewank`. -/
theorem fGriewank_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fGriewank x =
      1 + (1 / 4000 : ℝ) * (∑ j : Fin n, x j ^ 2) -
        ∏ j : Fin n, Real.cos (x j / Real.sqrt ((j.1 : ℝ) + 1)) := by rfl

/-- Continuity of `fGriewank`. -/
theorem continuous_fGriewank {n : ℕ} : Continuous (fGriewank (n := n)) := by
  unfold fGriewank
  exact (continuous_const.add (continuous_const.mul
    (continuous_sum _ fun j _ ↦ (continuous_coord j).pow 2))).sub
    (continuous_prod _ fun j _ ↦ Real.continuous_cos.comp ((continuous_coord j).div_const _))

private theorem prod_cos_le_one {n : ℕ} (θ : Fin n → ℝ) :
    (∏ j : Fin n, Real.cos (θ j)) ≤ 1 := by
  have hbd : ∀ s : Finset (Fin n), (∏ j ∈ s, |Real.cos (θ j)|) ≤ 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons ha]
      have hnn : 0 ≤ ∏ j ∈ t, |Real.cos (θ j)| := Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [Real.abs_cos_le_one (θ a)]
  exact (le_abs_self _).trans ((Finset.abs_prod _ _).trans_le (hbd Finset.univ))

/-- `fGriewank` is nonnegative everywhere. -/
theorem fGriewank_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ fGriewank x := by
  rw [fGriewank_def]
  have hsq : 0 ≤ (1 / 4000 : ℝ) * ∑ j : Fin n, x j ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [prod_cos_le_one fun j : Fin n ↦ x j / Real.sqrt ((j.1 : ℝ) + 1)]

/-- `fGriewank` vanishes at the origin `0`. -/
@[simp]
theorem fGriewank_zero {n : ℕ} : fGriewank (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [fGriewank_def]

/-- The unique global minimizer of `fGriewank` on `Set.univ` is `0`. -/
theorem argMinSet_fGriewank_univ {n : ℕ} :
    argMinSet (fGriewank (n := n)) Set.univ = {0} := by
  refine argMinSet_univ_eq_singleton_of_unique_min fGriewank_zero fGriewank_nonneg fun x hx ↦ ?_
  rw [fGriewank_def] at hx
  have hprod := prod_cos_le_one fun j : Fin n ↦ x j / Real.sqrt ((j.1 : ℝ) + 1)
  have hsum_nn : 0 ≤ ∑ j : Fin n, x j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_eq : ∑ j : Fin n, x j ^ 2 = 0 := le_antisymm (by linarith) hsum_nn
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_eq
  ext j
  simpa using sq_eq_zero_iff.mp (hsum_eq j (Finset.mem_univ j))

/-! #### 5. Quartic benchmark `fQuartic` -/

/-- Shifted weighted quartic benchmark `∑ j, (j + 1) * (x j - 2) ^ 4`. -/
noncomputable def fQuartic {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, ((j.1 : ℝ) + 1) * (x j - 2) ^ 4

/-- Explicit formula for `fQuartic`. -/
theorem fQuartic_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fQuartic x = ∑ j : Fin n, ((j.1 : ℝ) + 1) * (x j - 2) ^ 4 := by rfl

/-- Continuity of `fQuartic`. -/
theorem continuous_fQuartic {n : ℕ} : Continuous (fQuartic (n := n)) := by
  unfold fQuartic
  exact continuous_sum _ fun j _ ↦
    continuous_const.mul (((continuous_coord j).sub continuous_const).pow 4)

/-- `fQuartic` is nonnegative everywhere. -/
theorem fQuartic_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ fQuartic x := by
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `fQuartic` vanishes at `constVec n 2`. -/
@[simp]
theorem fQuartic_constVec {n : ℕ} : fQuartic (constVec n 2) = 0 := by
  rw [fQuartic_def]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [constVec_apply]; ring

/-- The unique global minimizer of `fQuartic` on `Set.univ` is `constVec n 2`. -/
theorem argMinSet_fQuartic_univ {n : ℕ} :
    argMinSet (fQuartic (n := n)) Set.univ = {constVec n 2} := by
  refine argMinSet_sum_eq_singleton (fun j t ↦ ((j.1 : ℝ) + 1) * (t - 2) ^ 4)
    fQuartic_def fQuartic_constVec (fun _ _ ↦ by positivity) fun j t ht ↦ ?_
  have hw_pos : 0 < (j.1 : ℝ) + 1 := by positivity
  have hsub : t - 2 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ht).resolve_left hw_pos.ne')
  rw [constVec_apply]
  linarith

/-! #### 6. Schwefel 1.2 benchmark `fSchwefel` -/

/-- Non-separable rotated/prefix-sum Schwefel benchmark
`∑ j, (∑ k ≤ j, (x k - 9)) ^ 2`. -/
noncomputable def fSchwefel {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, (∑ k ∈ Finset.univ.filter (· ≤ j), (x k - 9)) ^ 2

/-- Explicit formula for `fSchwefel`. -/
theorem fSchwefel_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fSchwefel x = ∑ j : Fin n, (∑ k ∈ Finset.univ.filter (· ≤ j), (x k - 9)) ^ 2 := by rfl

/-- Continuity of `fSchwefel`. -/
theorem continuous_fSchwefel {n : ℕ} : Continuous (fSchwefel (n := n)) := by
  unfold fSchwefel
  refine continuous_sum _ fun j _ ↦ ?_
  exact (continuous_sum (g := fun k (x : EuclideanSpace ℝ (Fin n)) ↦ x k - 9) _
    fun k _ ↦ (continuous_coord k).sub continuous_const).pow 2

/-- `fSchwefel` is nonnegative everywhere. -/
theorem fSchwefel_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ fSchwefel x := by
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `fSchwefel` vanishes at `constVec n 9`. -/
@[simp]
theorem fSchwefel_constVec {n : ℕ} : fSchwefel (constVec n 9) = 0 := by
  rw [fSchwefel_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hinner : ∑ k ∈ Finset.univ.filter (· ≤ j), (constVec n 9 k - 9) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [constVec_apply, sub_self]
  rw [hinner, sq, mul_zero]

/-- The unique global minimizer of `fSchwefel` on `Set.univ` is `constVec n 9`. -/
theorem argMinSet_fSchwefel_univ {n : ℕ} :
    argMinSet (fSchwefel (n := n)) Set.univ = {constVec n 9} := by
  refine argMinSet_univ_eq_singleton_of_unique_min fSchwefel_constVec fSchwefel_nonneg
    fun x hx ↦ ?_
  have heq0 : fSchwefel x = 0 := le_antisymm hx (fSchwefel_nonneg x)
  rw [fSchwefel_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at heq0
  have hprefix : ∀ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≤ j), (x k - 9) = 0 := fun j ↦
    sq_eq_zero_iff.mp (heq0 j (Finset.mem_univ j))
  ext ⟨m, hm⟩
  rw [constVec_apply]
  cases m with
  | zero =>
    have hset : Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin n)) = {⟨0, hm⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.mk_le_mk, Nat.le_zero_eq,
        Finset.mem_singleton, Fin.mk.injEq]
    have h0 := hprefix ⟨0, hm⟩
    rw [hset, Finset.sum_singleton] at h0
    linarith
  | succ m =>
    let jPrev : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩
    let jCur : Fin n := ⟨m + 1, hm⟩
    have hnotMem : jCur ∉ Finset.univ.filter (· ≤ jPrev) := by simp [jCur, jPrev]
    have hset : Finset.univ.filter (· ≤ jCur) =
        insert jCur (Finset.univ.filter (· ≤ jPrev)) := by
      ext ⟨k, hk⟩
      simp only [jCur, jPrev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.mk_le_mk, Fin.mk.injEq]
      omega
    have hcur := hprefix jCur
    rw [hset, Finset.sum_insert hnotMem, hprefix jPrev, add_zero] at hcur
    change x jCur = 9
    linarith

/-! #### 7. Rastrigin benchmark `fRastrigin` -/

/-- Shifted multimodal Rastrigin-type benchmark
`10 * n + ∑ j, (x j + 7 / 10) ^ 2 - 10 * ∑ j, cos (2 * π * (x j + 7 / 10) ^ 2)`. -/
noncomputable def fRastrigin {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  10 * (n : ℝ) + (∑ j : Fin n, (x j + 7 / 10) ^ 2) -
    10 * ∑ j : Fin n, Real.cos (2 * Real.pi * (x j + 7 / 10) ^ 2)

/-- Explicit formula for `fRastrigin`. -/
theorem fRastrigin_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fRastrigin x =
      10 * (n : ℝ) + (∑ j : Fin n, (x j + 7 / 10) ^ 2) -
        10 * ∑ j : Fin n, Real.cos (2 * Real.pi * (x j + 7 / 10) ^ 2) := by rfl

private theorem fRastrigin_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fRastrigin x =
      ∑ j : Fin n,
        ((x j + 7 / 10) ^ 2 + 10 * (1 - Real.cos (2 * Real.pi * (x j + 7 / 10) ^ 2))) := by
  rw [fRastrigin_def, Finset.mul_sum]
  have h10n : 10 * (n : ℝ) = ∑ _ : Fin n, (10 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [h10n, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuity of `fRastrigin`. -/
theorem continuous_fRastrigin {n : ℕ} : Continuous (fRastrigin (n := n)) := by
  unfold fRastrigin
  refine (continuous_const.add ?_).sub (continuous_const.mul ?_)
  · exact continuous_sum _ fun j _ ↦ ((continuous_coord j).add continuous_const).pow 2
  · exact continuous_sum _ fun j _ ↦ Real.continuous_cos.comp
      (continuous_const.mul (((continuous_coord j).add continuous_const).pow 2))

/-- `fRastrigin` is nonnegative everywhere. -/
theorem fRastrigin_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ fRastrigin x := by
  rw [fRastrigin_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦ by
    linarith [Real.cos_le_one (2 * Real.pi * (x j + 7 / 10) ^ 2), sq_nonneg (x j + 7 / 10)]

/-- `fRastrigin` vanishes at `constVec n (-7 / 10)`. -/
@[simp]
theorem fRastrigin_constVec {n : ℕ} : fRastrigin (constVec n (-7 / 10)) = 0 := by
  rw [fRastrigin_eq_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [constVec_apply]; norm_num

/-- The unique global minimizer of `fRastrigin` on `Set.univ` is `constVec n (-7 / 10)`. -/
theorem argMinSet_fRastrigin_univ {n : ℕ} :
    argMinSet (fRastrigin (n := n)) Set.univ = {constVec n (-7 / 10)} := by
  refine argMinSet_sum_eq_singleton
    (fun _ t ↦ (t + 7 / 10) ^ 2 + 10 * (1 - Real.cos (2 * Real.pi * (t + 7 / 10) ^ 2)))
    fRastrigin_eq_sum fRastrigin_constVec
    (fun _ t ↦ by
      linarith [Real.cos_le_one (2 * Real.pi * (t + 7 / 10) ^ 2), sq_nonneg (t + 7 / 10)])
    fun j t ht ↦ ?_
  have hsq0 : (t + 7 / 10) ^ 2 = 0 := le_antisymm
    (by linarith [Real.cos_le_one (2 * Real.pi * (t + 7 / 10) ^ 2)]) (sq_nonneg _)
  rw [constVec_apply]
  linarith [sq_eq_zero_iff.mp hsq0]

/-! #### 8. Sphere benchmark `fSphere` -/

/-- Shifted sphere benchmark `∑ j, (x j - 13 / 10) ^ 2`. -/
noncomputable def fSphere {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, (x j - 13 / 10) ^ 2

/-- Explicit formula for `fSphere`. -/
theorem fSphere_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fSphere x = ∑ j : Fin n, (x j - 13 / 10) ^ 2 := by rfl

/-- Continuity of `fSphere`. -/
theorem continuous_fSphere {n : ℕ} : Continuous (fSphere (n := n)) := by
  unfold fSphere
  exact continuous_sum _ fun j _ ↦ ((continuous_coord j).sub continuous_const).pow 2

/-- `fSphere` is nonnegative everywhere. -/
theorem fSphere_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ fSphere x := by
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `fSphere` vanishes at `constVec n (13 / 10)`. -/
@[simp]
theorem fSphere_constVec {n : ℕ} : fSphere (constVec n (13 / 10)) = 0 := by
  rw [fSphere_def]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [constVec_apply]; ring

/-- The unique global minimizer of `fSphere` on `Set.univ` is `constVec n (13 / 10)`. -/
theorem argMinSet_fSphere_univ {n : ℕ} :
    argMinSet (fSphere (n := n)) Set.univ = {constVec n (13 / 10)} := by
  exact argMinSet_sum_eq_singleton (fun _ t ↦ (t - 13 / 10) ^ 2)
    fSphere_def fSphere_constVec (fun _ _ ↦ sq_nonneg _) fun j t ht ↦ by
      rw [constVec_apply]; linarith [sq_eq_zero_iff.mp ht]

/-! #### 9. Ellipsoid benchmark `fEllipsoid` -/

/-- Irrational-center quadratic benchmark `∑ j, (x j - √2) ^ 2`. -/
noncomputable def fEllipsoid {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, (x j - Real.sqrt 2) ^ 2

/-- Explicit formula for `fEllipsoid`. -/
theorem fEllipsoid_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fEllipsoid x = ∑ j : Fin n, (x j - Real.sqrt 2) ^ 2 := by rfl

/-- Continuity of `fEllipsoid`. -/
theorem continuous_fEllipsoid {n : ℕ} : Continuous (fEllipsoid (n := n)) := by
  unfold fEllipsoid
  exact continuous_sum _ fun j _ ↦ ((continuous_coord j).sub continuous_const).pow 2

/-- `fEllipsoid` is nonnegative everywhere. -/
theorem fEllipsoid_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ fEllipsoid x := by
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `fEllipsoid` vanishes at `constVec n (Real.sqrt 2)`. -/
@[simp]
theorem fEllipsoid_constVec {n : ℕ} : fEllipsoid (constVec n (Real.sqrt 2)) = 0 := by
  rw [fEllipsoid_def]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [constVec_apply]; ring

/-- The unique global minimizer of `fEllipsoid` on `Set.univ` is `constVec n (Real.sqrt 2)`. -/
theorem argMinSet_fEllipsoid_univ {n : ℕ} :
    argMinSet (fEllipsoid (n := n)) Set.univ = {constVec n (Real.sqrt 2)} := by
  exact argMinSet_sum_eq_singleton (fun _ t ↦ (t - Real.sqrt 2) ^ 2)
    fEllipsoid_def fEllipsoid_constVec (fun _ _ ↦ sq_nonneg _) fun j t ht ↦ by
      rw [constVec_apply]; linarith [sq_eq_zero_iff.mp ht]

/-! #### 10. Alpine N.1 benchmark `fAlpine` -/

/-- Non-smooth multimodal Alpine benchmark `∑ j, |x j * sin (x j) + (1 / 10) * x j|`. -/
noncomputable def fAlpine {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, |x j * Real.sin (x j) + (1 / 10) * x j|

/-- Explicit formula for `fAlpine`. -/
theorem fAlpine_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fAlpine x = ∑ j : Fin n, |x j * Real.sin (x j) + (1 / 10) * x j| := by rfl

/-- Continuity of `fAlpine`. -/
theorem continuous_fAlpine {n : ℕ} : Continuous (fAlpine (n := n)) := by
  unfold fAlpine
  exact continuous_sum _ fun j _ ↦
    (((continuous_coord j).mul (Real.continuous_sin.comp (continuous_coord j))).add
      (continuous_const.mul (continuous_coord j))).abs

/-- `fAlpine` is nonnegative everywhere. -/
theorem fAlpine_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ fAlpine x := by
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `fAlpine` vanishes at the origin `0`. -/
@[simp]
theorem fAlpine_zero {n : ℕ} : fAlpine (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [fAlpine_def]

private theorem alpineTerm_eq_zero_iff (t : ℝ) :
    |t * Real.sin t + (1 / 10) * t| = 0 ↔ t = 0 ∨ Real.sin t = -1 / 10 := by
  rw [abs_eq_zero]
  have hfac : t * Real.sin t + (1 / 10) * t = t * (Real.sin t + 1 / 10) := by ring
  rw [hfac, mul_eq_zero]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On `Set.univ`, `x` is a global minimizer of `fAlpine` if and only if every coordinate `x j`
either vanishes or satisfies `Real.sin (x j) = -1 / 10`. -/
theorem mem_argMinSet_fAlpine_univ_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ argMinSet fAlpine Set.univ ↔ ∀ j : Fin n, x j = 0 ∨ Real.sin (x j) = -1 / 10 := by
  rw [mem_argMinSet_iff]
  constructor
  · rintro ⟨_, hmin⟩ j
    have heq0 : fAlpine x = 0 :=
      le_antisymm ((hmin 0 (Set.mem_univ 0)).trans_eq fAlpine_zero) (fAlpine_nonneg x)
    rw [fAlpine_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at heq0
    exact (alpineTerm_eq_zero_iff (x j)).mp (heq0 j (Finset.mem_univ j))
  · intro hx
    have hval : fAlpine x = 0 := by
      rw [fAlpine_def]
      exact Finset.sum_eq_zero fun j _ ↦ (alpineTerm_eq_zero_iff (x j)).mpr (hx j)
    exact ⟨Set.mem_univ x, fun y _ ↦ hval.trans_le (fAlpine_nonneg y)⟩

/-- On the hypercube `searchBox (fun _ ↦ -1 / 20) (fun _ ↦ 1 / 20)`, `0` is the unique global
minimizer of `fAlpine`. -/
theorem argMinSet_fAlpine_searchBox {n : ℕ} :
    argMinSet fAlpine (searchBox (fun _ : Fin n ↦ (-1 / 20 : ℝ)) (fun _ ↦ (1 / 20 : ℝ))) = {0} := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
      searchBox (fun _ : Fin n ↦ (-1 / 20 : ℝ)) (fun _ ↦ (1 / 20 : ℝ)) := by
    rw [mem_searchBox_iff]; intro j; simp only [PiLp.zero_apply, Set.mem_Icc]; norm_num
  ext x
  rw [mem_argMinSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx_mem, hmin⟩
    have heq0 : fAlpine x = 0 :=
      le_antisymm ((hmin 0 h0_mem).trans_eq fAlpine_zero) (fAlpine_nonneg x)
    rw [fAlpine_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at heq0
    ext j
    rcases (alpineTerm_eq_zero_iff (x j)).mp (heq0 j (Finset.mem_univ j)) with hj0 | hsin
    · simpa using hj0
    · exfalso
      have hj_box := mem_searchBox_iff.mp hx_mem j
      have habs_x : |x j| ≤ 1 / 20 := abs_le.mpr ⟨by linarith [hj_box.1], hj_box.2⟩
      have habs_sin : |Real.sin (x j)| ≤ |x j| := Real.abs_sin_le_abs
      rw [hsin] at habs_sin
      norm_num at habs_sin
      linarith
  · rintro rfl
    exact ⟨h0_mem, fun y _ ↦ fAlpine_zero.trans_le (fAlpine_nonneg y)⟩

/-! #### 11. Coordinate-dependent quadratic benchmark `fXj` -/

/-- Anisotropic-shift quadratic benchmark `∑ j, (x j - (j + 1) - 21 / 10) ^ 2`. -/
noncomputable def fXj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, (x j - ((j.1 : ℝ) + 1) - 21 / 10) ^ 2

/-- Explicit formula for `fXj`. -/
theorem fXj_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fXj x = ∑ j : Fin n, (x j - ((j.1 : ℝ) + 1) - 21 / 10) ^ 2 := by rfl

/-- Continuity of `fXj`. -/
theorem continuous_fXj {n : ℕ} : Continuous (fXj (n := n)) := by
  unfold fXj
  exact continuous_sum _ fun j _ ↦
    (((continuous_coord j).sub continuous_const).sub continuous_const).pow 2

/-- `fXj` is nonnegative everywhere. -/
theorem fXj_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ fXj x := by
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `fXj` vanishes at `WithLp.toLp 2 (fun j ↦ (j.1 : ℝ) + 1 + 21 / 10)`. -/
@[simp]
theorem fXj_minimizer {n : ℕ} :
    fXj (WithLp.toLp 2 (fun j : Fin n ↦ (j.1 : ℝ) + 1 + 21 / 10)) = 0 := by
  rw [fXj_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change ((j.1 : ℝ) + 1 + 21 / 10 - ((j.1 : ℝ) + 1) - 21 / 10) ^ 2 = 0
  ring

/-- The unique global minimizer of `fXj` on `Set.univ` is
`WithLp.toLp 2 (fun j ↦ (j.1 : ℝ) + 1 + 21 / 10)`. -/
theorem argMinSet_fXj_univ {n : ℕ} :
    argMinSet (fXj (n := n)) Set.univ =
      {WithLp.toLp 2 (fun j : Fin n ↦ (j.1 : ℝ) + 1 + 21 / 10)} := by
  exact argMinSet_sum_eq_singleton (fun j t ↦ (t - ((j.1 : ℝ) + 1) - 21 / 10) ^ 2)
    fXj_def fXj_minimizer (fun _ _ ↦ sq_nonneg _) fun j t ht ↦ by
      change t = (j.1 : ℝ) + 1 + 21 / 10; linarith [sq_eq_zero_iff.mp ht]

/-! #### 12. Negative-minimum quadratic benchmark `fX5` -/

/-- Shifted negative-minimum quadratic benchmark `(∑ j, (x j - 5) ^ 2) - 5`. -/
noncomputable def fX5 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j : Fin n, (x j - 5) ^ 2) - 5

/-- Explicit formula for `fX5`. -/
theorem fX5_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fX5 x = (∑ j : Fin n, (x j - 5) ^ 2) - 5 := by rfl

/-- Continuity of `fX5`. -/
theorem continuous_fX5 {n : ℕ} : Continuous (fX5 (n := n)) := by
  unfold fX5
  exact (continuous_sum _ fun j _ ↦ ((continuous_coord j).sub continuous_const).pow 2).sub
    continuous_const

/-- `fX5` attains `-5` at `constVec n 5`. -/
@[simp]
theorem fX5_constVec {n : ℕ} : fX5 (constVec n 5) = -5 := by
  rw [fX5_def]
  have hsum : ∑ j : Fin n, (constVec n 5 j - 5) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [constVec_apply]; ring
  linarith

/-- Sharp global lower bound `-5 ≤ fX5 x` across all `x : EuclideanSpace ℝ (Fin n)`. -/
theorem neg_five_le_fX5 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : -5 ≤ fX5 x := by
  rw [fX5_def]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (x j - 5)]

/-- The unique global minimizer of `fX5` on `Set.univ` is `constVec n 5`. -/
theorem argMinSet_fX5_univ {n : ℕ} :
    argMinSet (fX5 (n := n)) Set.univ = {constVec n 5} := by
  refine argMinSet_univ_eq_singleton_of_unique_min fX5_constVec neg_five_le_fX5 fun x hx ↦ ?_
  rw [fX5_def] at hx
  have hsum_nn : 0 ≤ ∑ j : Fin n, (x j - 5) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_eq : ∑ j : Fin n, (x j - 5) ^ 2 = 0 := le_antisymm (by linarith) hsum_nn
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_eq
  ext j
  rw [constVec_apply]
  linarith [sq_eq_zero_iff.mp (hsum_eq j (Finset.mem_univ j))]

/-! #### 13. Separable oscillatory-quadratic benchmark `fSinX` -/

/-- Separable `n`-dimensional oscillatory-quadratic benchmark `∑ j, fig2Objective (x j)` whose
coordinates equal `sin (x j + 7 / 10) + (x j + 7 / 10) ^ 2 / 100`. -/
noncomputable def fSinX {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, fig2Objective (x j)

/-- Explicit formula for `fSinX` in terms of `fig2Objective`. -/
theorem fSinX_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fSinX x = ∑ j : Fin n, fig2Objective (x j) := by rfl

/-- Expanded trigonometric-quadratic formula for `fSinX`. -/
theorem fSinX_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fSinX x = ∑ j : Fin n, (Real.sin (x j + 7 / 10) + (x j + 7 / 10) ^ 2 / 100) := by
  rw [fSinX_def]
  exact Finset.sum_congr rfl fun j _ ↦ fig2Objective_def (x j)

private theorem continuous_fig2Objective : Continuous fig2Objective := by
  have heq : fig2Objective = fun t : ℝ ↦ Real.sin (t + 7 / 10) + (t + 7 / 10) ^ 2 / 100 :=
    funext fig2Objective_def
  rw [heq]
  fun_prop

/-- Continuity of `fSinX`. -/
theorem continuous_fSinX {n : ℕ} : Continuous (fSinX (n := n)) := by
  unfold fSinX
  exact continuous_sum _ fun j _ ↦ continuous_fig2Objective.comp (continuous_coord j)

/-- Coordinatewise characterization of global minimizers of `fSinX` on `Set.univ`: a vector `x`
minimizes `fSinX` globally if and only if each coordinate `x j` globally minimizes `fig2Objective`
on `ℝ`. -/
theorem mem_argMinSet_fSinX_univ_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ argMinSet fSinX Set.univ ↔ ∀ j : Fin n, x j ∈ argMinSet fig2Objective Set.univ := by
  rw [mem_argMinSet_iff]
  constructor
  · rintro ⟨_, hmin⟩ j
    rw [mem_argMinSet_iff]
    refine ⟨Set.mem_univ (x j), fun t _ ↦ ?_⟩
    have hle := hmin (updateCoord x j t) (Set.mem_univ _)
    rw [fSinX_def, fSinX_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), updateCoord_same] at hle
    have hrest : ∑ k ∈ Finset.univ.erase j, fig2Objective (updateCoord x j t k) =
        ∑ k ∈ Finset.univ.erase j, fig2Objective (x k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [updateCoord_of_ne x t (Finset.ne_of_mem_erase hk)]
    linarith
  · intro hx
    refine ⟨Set.mem_univ x, fun y _ ↦ ?_⟩
    rw [fSinX_def, fSinX_def]
    exact Finset.sum_le_sum fun j _ ↦ (mem_argMinSet_iff.mp (hx j)).2 (y j) (Set.mem_univ (y j))

/-- `fSinX` possesses a unique global minimizer `x_m` on `Set.univ`, namely `constVec n t_m` where
`t_m` is the unique global minimizer of `fig2Objective`. -/
theorem existsUnique_mem_argMinSet_fSinX_univ {n : ℕ} :
    ∃! x_m : EuclideanSpace ℝ (Fin n), x_m ∈ argMinSet fSinX Set.univ := by
  obtain ⟨t_m, htm, htm_uniq⟩ := existsUnique_mem_argMinSet_fig2Objective_univ
  refine ⟨constVec n t_m, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [mem_argMinSet_fSinX_univ_iff]
    intro j
    simpa [constVec_apply] using htm
  · dsimp only at hy
    rw [mem_argMinSet_fSinX_univ_iff] at hy
    ext j
    rw [constVec_apply]
    exact htm_uniq (y j) (hy j)

/-- At its unique global minimizer `x_m`, `fSinX` attains `n` times the univariate minimum value
of `fig2Objective`. -/
theorem fSinX_eq_of_mem_argMinSet_univ {n : ℕ} {x_m : EuclideanSpace ℝ (Fin n)} {t_m : ℝ}
    (hxm : x_m ∈ argMinSet fSinX Set.univ) (htm : t_m ∈ argMinSet fig2Objective Set.univ) :
    fSinX x_m = (n : ℝ) * fig2Objective t_m := by
  obtain ⟨u_m, _, hum_uniq⟩ := existsUnique_mem_argMinSet_fig2Objective_univ
  have ht_eq : t_m = u_m := hum_uniq t_m htm
  have hx_coord := mem_argMinSet_fSinX_univ_iff.mp hxm
  rw [fSinX_def]
  have hcongr : ∑ j : Fin n, fig2Objective (x_m j) = ∑ _ : Fin n, fig2Objective t_m :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hum_uniq (x_m j) (hx_coord j), ht_eq]
  rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Every coordinate of the unique global minimizer `x_m` of `fSinX` on `Set.univ` lies strictly
inside `(-2.24, -2.2399)`. -/
theorem mem_Ioo_of_mem_argMinSet_fSinX_univ {n : ℕ} :
    ∀ x_m ∈ argMinSet (fSinX (n := n)) Set.univ,
      ∀ j : Fin n, x_m j ∈ Set.Ioo (-2.24) (-2.2399) := by
  intro x_m hxm j
  exact mem_Ioo_of_mem_argMinSet_fig2Objective_univ (x_m j)
    ((mem_argMinSet_fSinX_univ_iff.mp hxm) j)

end Papers.arxiv_2001_02500
