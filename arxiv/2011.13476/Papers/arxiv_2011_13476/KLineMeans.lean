module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adiel Statman, Liat Rozenberg, Dan Feldman,
   "Faster Projective Clustering Approximation of Big Data", arXiv:2011.13476,
   https://arxiv.org/abs/2011.13476. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2011_13476.ClusteringPP
public import Papers.arxiv_2011_13476.Defs
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_13476.LineMetric

/-!
# `k-Line-Means++` Approximation, Counterexample, and Bi-Criteria Tail (`arXiv:2011.13476`)

This module formalizes Algorithm `\ref{2a}` (`k-Line-Means++`) and Theorem `\ref{badconst}` of
Statman, Rozenberg, and Feldman (*"Faster Projective Clustering Approximation of Big Data"*,
`arXiv:2011.13476`), together with the counterexample to the unweighted literal call in
Algorithm `\ref{2a}` (`main.tex:626`) and the bi-criteria exponential tail bound for
`k-Line-Means++`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2011_13476.kLineMeansPP`: repaired Algorithm `\ref{2a}` passing the
  norm-squared lifted weight `w_ℓ(p) = w(p) ‖p‖²`.
- `Papers.arxiv_2011_13476.kLineMeansPPUnweighted`: literal unweighted call of Algorithm
  `\ref{2a}` (`main.tex:626`).
- `Papers.arxiv_2011_13476.linesOfCenters`: canonical mapping from sampled centers to lines
  through the origin in `𝕊(1)`.
- `Papers.arxiv_2011_13476.kLineMeansPPFlops`: exact scalar arithmetic operation count.
- `Papers.arxiv_2011_13476.badClusterCount`: count of clusters exceeding the bi-criteria
  threshold `8 ρ²` times their optimal cluster cost.

## Main results

- `Papers.arxiv_2011_13476.theorem_badconst`, `kLineMeansPP_time_bound`:
  `O(log k)` approximation with probability `≥ 1 - δ` and `O(n k d)` operation bound
  (Theorem `\ref{badconst}`, `main.tex:628-647`).
- `Papers.arxiv_2011_13476.theorem_badconst_unweighted_counterexample`:
  concrete 11-point counterexample in `ℝ²` refuting the literal unweighted call in Algorithm
  `\ref{2a}` (`main.tex:626`).
- `Papers.arxiv_2011_13476.clusteringPP_bicriteria_tail`, `kLineMeansPP_bicriteria_prob`:
  exponential bi-criteria tail `Pr[cost₀ > 128 opt₀(P, w, m, 1)] ≤ δ` for `1 + ⌈8 m + 8 ln(1/δ)⌉`
  steps of `k-Line-Means++`.
-/

public section

namespace Papers.arxiv_2011_13476

/-! ### Algorithm 2 (`k-Line-Means++`) and center-to-line bridge -/

/-- Repaired `k-Line-Means++(P, w, X, t)` (Algorithm `\ref{2a}`, `main.tex:619-627`, using the
norm-squared lifted weights `w_ℓ(p) = w(p) ‖p‖²` from line 529 and the proof of Theorem
`\ref{badconst}` on line 640). -/
noncomputable def kLineMeansPP {d : ℕ} (P : Finset (Euc d)) (hP : P.Nonempty)
    (w : Euc d → ℝ) (X : Finset (Euc d)) (t : ℕ) : PMF (Finset (Euc d)) :=
  clusteringPP P hP (lineWeight w) lineDist X t

/-- Literal unweighted call `Clustering++(P, w, X, t, f_ℓ)` as written in Algorithm `\ref{2a}`
(`main.tex:626`), omitting the `‖p‖²` weight factor. -/
noncomputable def kLineMeansPPUnweighted {d : ℕ} (P : Finset (Euc d)) (hP : P.Nonempty)
    (w : Euc d → ℝ) (X : Finset (Euc d)) (t : ℕ) : PMF (Finset (Euc d)) :=
  clusteringPP P hP w lineDist X t

/-- The set of lines through nonzero points of `Y` (or `{lineThrough e0}` if `Y` contains only
`0`), mapping `k-Line-Means++` outputs to collections of 1-dimensional subspaces in `𝕊(1)`. -/
noncomputable def linesOfCenters {d : ℕ} (hd : 1 ≤ d) (Y : Finset (Euc d)) :
    Finset (Submodule ℝ (Euc d)) := by
  classical
  let Ynz := Y.filter (fun q ↦ q ≠ 0)
  exact if Ynz.Nonempty then Ynz.image lineThrough
    else {lineThrough (EuclideanSpace.single ⟨0, hd⟩ 1)}

theorem linesOfCenters_nonempty {d : ℕ} (hd : 1 ≤ d) (Y : Finset (Euc d)) :
    (linesOfCenters hd Y).Nonempty := by
  classical
  unfold linesOfCenters
  dsimp only
  split_ifs with h
  · exact h.image lineThrough
  · exact Finset.singleton_nonempty _

theorem linesOfCenters_mem_subspaceFamily {d : ℕ} (hd : 1 ≤ d) (Y : Finset (Euc d))
    {U : Submodule ℝ (Euc d)} (hU : U ∈ linesOfCenters hd Y) : U ∈ subspaceFamily d 1 := by
  classical
  unfold linesOfCenters at hU
  dsimp only at hU
  split_ifs at hU with h
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hU
    exact lineThrough_mem_subspaceFamily (Finset.mem_filter.mp hq).2
  · rw [Finset.mem_singleton.mp hU]
    refine lineThrough_mem_subspaceFamily ?_
    intro h0
    have := congrArg (fun v : Euc d ↦ v ⟨0, hd⟩) h0
    simp at this

theorem linesOfCenters_card_le {d : ℕ} (hd : 1 ≤ d) {Y : Finset (Euc d)} (hY : Y.Nonempty) :
    (linesOfCenters hd Y).card ≤ Y.card := by
  classical
  unfold linesOfCenters
  dsimp only
  split_ifs with h
  · exact Finset.card_image_le.trans (Finset.card_filter_le Y _)
  · simpa using Finset.card_pos.mpr hY

theorem linesOfCenters_eq_image_of_nonzero {d : ℕ} (hd : 1 ≤ d)
    {Y : Finset (Euc d)} (hY : Y.Nonempty) (hYnz : ∀ q ∈ Y, q ≠ 0) :
    linesOfCenters hd Y = Y.image lineThrough := by
  classical
  have hYfilt : Y.filter (fun q ↦ q ≠ 0) = Y :=
    Finset.filter_true_of_mem fun q hq ↦ hYnz q hq
  unfold linesOfCenters
  simp [hYfilt, hY]

theorem cost0_linesOfCenters_le_cost_lineDist {d : ℕ} (hd : 1 ≤ d)
    (P : Finset (Euc d)) {w : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {Y : Finset (Euc d)} (hY : Y.Nonempty) (hYnz : ∀ q ∈ Y, q ≠ 0) :
    cost0 P w (linesOfCenters hd Y) ≤ cost lineDist P (lineWeight w) Y := by
  classical
  have hL : linesOfCenters hd Y = Y.image lineThrough :=
    linesOfCenters_eq_image_of_nonzero hd hY hYnz
  have hLne : (linesOfCenters hd Y).Nonempty := linesOfCenters_nonempty hd Y
  have hLfam : ∀ U ∈ linesOfCenters hd Y, U ∈ subspaceFamily d 1 := fun U hU ↦
    linesOfCenters_mem_subspaceFamily hd Y hU
  calc cost0 P w (linesOfCenters hd Y)
      ≤ costLine P w (linesOfCenters hd Y) :=
        (lemma_2app_cost_of_nonempty le_rfl hw hLne hLfam).1
    _ = costLine P w (Y.image lineThrough) := by rw [hL]
    _ = cost lineDist P (lineWeight w) Y := costLine_image_lineThrough_eq_cost P w hYnz

/-- For every finite collection `S` of `≤ k` 1-dimensional subspaces of `ℝ^d`, there exists a
nonempty finite set of nonzero generators `Cstar` of size `≤ k` with identical `costLine`. -/
theorem optAmbient_lineDist_le_optLine {d : ℕ} (hd : 1 ≤ d) {k : ℕ} (hk : 1 ≤ k)
    (P : Finset (Euc d)) {w : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) :
    optAmbient lineDist P (lineWeight w) k ≤ optLine P w k := by
  classical
  let e0 : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Euc d ↦ v ⟨0, hd⟩) h
    simp [e0] at h0
  have hne : ∃ S : Finset (Submodule ℝ (Euc d)),
      S.Nonempty ∧ S.card ≤ k ∧ ∀ U ∈ S, U ∈ subspaceFamily d 1 :=
    ⟨{lineThrough e0}, Finset.singleton_nonempty _, by simp [hk],
      fun U hU ↦ by rw [Finset.mem_singleton.mp hU]; exact lineThrough_mem_subspaceFamily he0⟩
  refine le_optLine hne fun S hSne hScard hSfam ↦ ?_
  have hgen : ∀ U ∈ S, ∃ q ∈ U, q ≠ 0 ∧ lineThrough q = U := by
    intro U hU
    have hfr : Module.finrank ℝ U = 1 := mem_subspaceFamily_iff.mp (hSfam U hU)
    have hne_bot : U ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hfr
      omega
    obtain ⟨q, hqU, hq0⟩ : ∃ q ∈ U, q ≠ 0 := by
      by_contra h
      push Not at h
      exact hne_bot ((Submodule.eq_bot_iff U).mpr h)
    refine ⟨q, hqU, hq0, ?_⟩
    have hle : lineThrough q ≤ U := lineThrough_le_iff.mpr hqU
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_lineThrough hq0, hfr])
  choose gen hgen_mem hgen_ne hgen_eq using hgen
  let Cstar : Finset (Euc d) := S.attach.image (fun x ↦ gen x.1 x.2)
  have hCne : Cstar.Nonempty := (Finset.attach_nonempty_iff.mpr hSne).image _
  have hCcard : Cstar.card ≤ k :=
    Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hScard)
  have hCimg : Cstar.image lineThrough = S := by
    ext U
    simp only [Cstar, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨q, ⟨W, hWS, rfl⟩, rfl⟩
      rw [hgen_eq W hWS]
      exact hWS
    · intro hUS
      exact ⟨gen U hUS, ⟨U, hUS, rfl⟩, hgen_eq U hUS⟩
  have hCnz : ∀ q ∈ Cstar, q ≠ 0 := by
    intro q hq
    simp only [Cstar, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hq
    obtain ⟨U, hUS, rfl⟩ := hq
    exact hgen_ne U hUS
  have hcost_eq : cost lineDist P (lineWeight w) Cstar = costLine P w S := by
    rw [← hCimg, costLine_image_lineThrough_eq_cost P w hCnz]
  rw [← hcost_eq]
  exact optAmbient_le_cost lineDist_nonneg (fun p hp ↦ lineWeight_nonneg (hw p hp)) hCne hCcard

theorem kLineMeansPP_apply_eq_zero_of_not_mem {d : ℕ}
    (P : Finset (Euc d)) (hP : P.Nonempty) (w : Euc d → ℝ) (X : Finset (Euc d)) (t : ℕ)
    (Y : Finset (Euc d)) (hY : Y ∉ clusteringPPSupport P X) :
    kLineMeansPP P hP w X t Y = 0 :=
  clusteringPP_apply_eq_zero_of_not_mem P hP (lineWeight w) lineDist X t Y hY

theorem kLineMeansPP_support_props {d : ℕ} (P : Finset (Euc d)) (hP : P.Nonempty)
    (w : Euc d → ℝ) (X : Finset (Euc d)) (t : ℕ) {Y : Finset (Euc d)}
    (hY : Y ∈ (kLineMeansPP P hP w X t).support) :
    X ⊆ Y ∧ Y ⊆ X ∪ P ∧ Y.card ≤ X.card + t ∧ (1 ≤ t → Y.Nonempty) :=
  clusteringPP_support_props P hP (lineWeight w) lineDist t X Y hY

theorem kLineMeansPP_support_nonzero {d : ℕ} {P : Finset (Euc d)} (hP : P.Nonempty)
    (w : Euc d → ℝ) (hPnz : ∀ p ∈ P, p ≠ 0)
    (X : Finset (Euc d)) (hXnz : ∀ q ∈ X, q ≠ 0) (t : ℕ)
    {Y : Finset (Euc d)} (hY : Y ∈ (kLineMeansPP P hP w X t).support) :
    ∀ q ∈ Y, q ≠ 0 := by
  have hsub := (clusteringPP_support_props P hP (lineWeight w) lineDist t X Y hY).2.1
  intro q hq
  rcases Finset.mem_union.mp (hsub hq) with hqX | hqP
  · exact hXnz q hqX
  · exact hPnz q hqP

/-! ### Theorem 12 (`\ref{badconst}`): Approximation and Running Time -/

/-- **Theorem `\ref{badconst}`** (`main.tex:628-647`, repaired with `w_ℓ(p) = w(p) ‖p‖²`):
for `d ≥ 1`, `k ≥ 2`, `δ ∈ (0, 1]`, nonnegative weights `w`, and nonzero point set `P ⊆ ℝ^d \ {0}`
(as in Definition `\ref{k-lines metric}`), the line set `L = linesOfCenters hd Y` produced by
repaired `k-Line-Means++(P, w, ∅, k)` satisfies with probability at least `1 - δ`:
`cost₀(P, w, L) ≤ (1024 / δ²) (1 + ln k) opt₀(P, w, k, 1)`. -/
theorem theorem_badconst {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    (P : Finset (Euc d)) (hP : P.Nonempty) (hPnz : ∀ p ∈ P, p ≠ 0)
    {w : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ ((kLineMeansPP P hP w ∅ k).toOuterMeasure
      { Y | cost0 P w (linesOfCenters hd Y) ≤
        (1024 / δ ^ 2) * (1 + Real.log k) * opt0 P w k 1 }).toReal := by
  have hwL : ∀ p ∈ P, 0 ≤ lineWeight w p := fun p hp ↦ lineWeight_nonneg (hw p hp)
  have hExp := clusteringPP_expected_cost_le_optAmbient (lemma_2dist (d := d)) P hP hwL hk
  have hopt_amb : optAmbient lineDist P (lineWeight w) k ≤ optLine P w k :=
    optAmbient_lineDist_le_optLine hd (by omega) P hw
  have hopt_2app : optLine P w k ≤ 2 * opt0 P w k 1 :=
    (lemma_2app_opt hd (by omega) hw).2
  have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hfac_nn : 0 ≤ 8 * (8 : ℝ) ^ 2 * (1 + Real.log k) :=
    mul_nonneg (by norm_num) (by linarith)
  have hExp_opt0 :
      pmfExpect (kLineMeansPP P hP w ∅ k) (fun Y ↦ cost lineDist P (lineWeight w) Y) ≤
        1024 * (1 + Real.log k) * opt0 P w k 1 := by
    calc pmfExpect (kLineMeansPP P hP w ∅ k) (fun Y ↦ cost lineDist P (lineWeight w) Y)
        ≤ 8 * (8 : ℝ) ^ 2 * (1 + Real.log k) * optAmbient lineDist P (lineWeight w) k := hExp
      _ ≤ 8 * (8 : ℝ) ^ 2 * (1 + Real.log k) * (2 * opt0 P w k 1) :=
          mul_le_mul_of_nonneg_left (hopt_amb.trans hopt_2app) hfac_nn
      _ = 1024 * (1 + Real.log k) * opt0 P w k 1 := by ring
  have hopt0_nn : 0 ≤ opt0 P w k 1 := by
    let e0 : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
    have he0 : e0 ≠ 0 := by
      intro h
      have := congrArg (fun v : Euc d ↦ v ⟨0, hd⟩) h
      simp [e0] at this
    refine le_opt0 ⟨{lineThrough e0}, Finset.singleton_nonempty _, by simp; omega,
      fun U hU ↦ by rw [Finset.mem_singleton.mp hU]; exact lineThrough_mem_subspaceFamily he0⟩ ?_
    intro S _ _ _
    exact cost0_nonneg hw S
  have hB : 0 ≤ 1024 * (1 + Real.log k) * opt0 P w k 1 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hopt0_nn
  have hmarkov := pmf_prob_le_of_expect_le (kLineMeansPP P hP w ∅ k) (clusteringPPSupport P ∅)
    (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ k)
    (fun Y _ ↦ cost_nonneg lineDist_nonneg hwL Y) hB hδ0 hExp_opt0
  have hprob_eq :
      ((kLineMeansPP P hP w ∅ k).toOuterMeasure
        { Y | cost lineDist P (lineWeight w) Y ≤
          1024 * (1 + Real.log k) * opt0 P w k 1 / δ }).toReal ≤
      ((kLineMeansPP P hP w ∅ k).toOuterMeasure
        { Y | cost0 P w (linesOfCenters hd Y) ≤
          (1024 / δ ^ 2) * (1 + Real.log k) * opt0 P w k 1 }).toReal := by
    rw [pmf_toOuterMeasure_toReal_eq_sum _ (clusteringPPSupport P ∅)
        (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ k),
      pmf_toOuterMeasure_toReal_eq_sum _ (clusteringPPSupport P ∅)
        (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ k)]
    refine Finset.sum_le_sum fun Y _ ↦ ?_
    by_cases h0 : kLineMeansPP P hP w ∅ k Y = 0
    · simp [h0]
    · have hmem : Y ∈ (kLineMeansPP P hP w ∅ k).support := Function.mem_support.mpr h0
      have hYne : Y.Nonempty :=
        (clusteringPP_support_props P hP (lineWeight w) lineDist k ∅ Y hmem).2.2.2 (by omega)
      have hYnz : ∀ q ∈ Y, q ≠ 0 :=
        kLineMeansPP_support_nonzero hP w hPnz ∅ (by simp) k hmem
      have hcost_le := cost0_linesOfCenters_le_cost_lineDist hd P hw hYne hYnz
      by_cases hE1 : Y ∈ { Y | cost lineDist P (lineWeight w) Y ≤
          1024 * (1 + Real.log k) * opt0 P w k 1 / δ }
      · have hE1' : cost lineDist P (lineWeight w) Y ≤
            1024 * (1 + Real.log k) * opt0 P w k 1 / δ := hE1
        have hδ_inv : 1 / δ ≤ 1 / δ ^ 2 := by
          rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
          nlinarith
        have hE2 : Y ∈ { Y | cost0 P w (linesOfCenters hd Y) ≤
            (1024 / δ ^ 2) * (1 + Real.log k) * opt0 P w k 1 } := by
          change cost0 P w (linesOfCenters hd Y) ≤
            (1024 / δ ^ 2) * (1 + Real.log k) * opt0 P w k 1
          calc cost0 P w (linesOfCenters hd Y)
              ≤ cost lineDist P (lineWeight w) Y := hcost_le
            _ ≤ 1024 * (1 + Real.log k) * opt0 P w k 1 / δ := hE1'
            _ = (1024 * (1 + Real.log k) * opt0 P w k 1) * (1 / δ) := by ring
            _ ≤ (1024 * (1 + Real.log k) * opt0 P w k 1) * (1 / δ ^ 2) :=
                mul_le_mul_of_nonneg_left hδ_inv hB
            _ = (1024 / δ ^ 2) * (1 + Real.log k) * opt0 P w k 1 := by ring
        rw [Set.indicator_of_mem hE1, Set.indicator_of_mem hE2]
      · rw [Set.indicator_of_notMem hE1, mul_zero]
        refine mul_nonneg ENNReal.toReal_nonneg ?_
        by_cases hE2 : Y ∈ { Y | cost0 P w (linesOfCenters hd Y) ≤
            (1024 / δ ^ 2) * (1 + Real.log k) * opt0 P w k 1 }
        · simp [Set.indicator_of_mem hE2]
        · simp [Set.indicator_of_notMem hE2]
  exact hmarkov.trans hprob_eq

/-- Exact scalar arithmetic operation count for `k`-step `k-Line-Means++` on `n` points in `ℝ^d`:
computing unit vectors takes `3 n d` operations, and each of the `k` seeding iterations evaluates
`n` inner products in `ℝ^d` (`2 n d` operations) plus `3 n` weight/min/prefix-sum updates. -/
def kLineMeansPPFlops (n k d : ℕ) : ℕ :=
  3 * n * d + k * (2 * n * d + 3 * n)

/-- **Theorem `\ref{badconst}` (running time clause, `main.tex:634`)**: for `d ≥ 1` and `k ≥ 1`,
`k-Line-Means++` performs at most `8 n k d = O(n k d)` scalar arithmetic operations. -/
theorem kLineMeansPP_time_bound {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    kLineMeansPPFlops n k d ≤ 8 * n * k * d := by
  unfold kLineMeansPPFlops
  have h1 : 3 * n * d ≤ 3 * n * k * d := by
    calc 3 * n * d = 3 * n * 1 * d := by ring
      _ ≤ 3 * n * k * d := by gcongr
  have h2 : k * (3 * n) ≤ 3 * n * k * d := by
    calc k * (3 * n) = 3 * n * k * 1 := by ring
      _ ≤ 3 * n * k * d := by gcongr
  have h3 : k * (2 * n * d) = 2 * n * k * d := by ring
  linarith [show k * (2 * n * d + 3 * n) = k * (2 * n * d) + k * (3 * n) by ring]

/-! ### Counterexample to literal unweighted Algorithm `\ref{2a}` (`main.tex:626`) -/

private noncomputable def ce11E0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) 1
private noncomputable def ce11E1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) 1
private noncomputable def ce11APt (i : Fin 5) : Euc 2 := (((i : ℕ) + 1 : ℝ) / 1000) • ce11E0
private noncomputable def ce11BPt (i : Fin 5) : Euc 2 := (((i : ℕ) + 1 : ℝ) / 1000) • ce11E1
private noncomputable def ce11BigPt : Euc 2 := (10 ^ 6 : ℝ) • (ce11E0 + ce11E1)
private noncomputable def ce11Pa : Finset (Euc 2) := by
  classical exact Finset.univ.image ce11APt
private noncomputable def ce11Pb : Finset (Euc 2) := by
  classical exact Finset.univ.image ce11BPt
private noncomputable def ce11Set : Finset (Euc 2) := by
  classical exact insert ce11BigPt (ce11Pa ∪ ce11Pb)

private theorem ce11_basics :
    ce11Set.Nonempty ∧ ce11Set.card = 11 ∧ (∀ p ∈ ce11Set, p ≠ 0) ∧
    Disjoint ce11Pa ce11Pb ∧ ce11BigPt ∉ ce11Pa ∪ ce11Pb ∧
    ce11Pa.card = 5 ∧ ce11Pb.card = 5 ∧
    opt0 ce11Set (fun _ ↦ 1) 2 1 ≤ 1 ∧ 0 ≤ opt0 ce11Set (fun _ ↦ 1) 2 1 := by
  classical
  have hPa_eq : ce11Pa = Finset.univ.image ce11APt := by unfold ce11Pa; congr
  have hPb_eq : ce11Pb = Finset.univ.image ce11BPt := by unfold ce11Pb; congr
  have hSet_eq : ce11Set = insert ce11BigPt (ce11Pa ∪ ce11Pb) := by unfold ce11Set; congr
  have he0_0 : ce11E0 0 = 1 := by simp [ce11E0]
  have he0_1 : ce11E0 1 = 0 := by simp [ce11E0]
  have he1_0 : ce11E1 0 = 0 := by simp [ce11E1]
  have he1_1 : ce11E1 1 = 1 := by simp [ce11E1]
  have hne0 : ‖ce11E0‖ = 1 := by simp [ce11E0]
  have hne1 : ‖ce11E1‖ = 1 := by simp [ce11E1]
  have he0 : ce11E0 ≠ 0 := by intro h; rw [h, norm_zero] at hne0; norm_num at hne0
  have he1 : ce11E1 ≠ 0 := by intro h; rw [h, norm_zero] at hne1; norm_num at hne1
  have hbig_0 : ce11BigPt 0 = 10 ^ 6 := by simp [ce11BigPt, he0_0, he1_0]
  have hbig_1 : ce11BigPt 1 = 10 ^ 6 := by simp [ce11BigPt, he0_1, he1_1]
  have hbig_nz : ce11BigPt ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Euc 2 ↦ v 0) h
    rw [hbig_0] at h0; norm_num at h0
  have hcoeff_pos : ∀ i : Fin 5, (0 : ℝ) < ((i : ℕ) + 1 : ℝ) / 1000 := fun i ↦ by positivity
  have ha_inj : Function.Injective ce11APt := by
    intro i j hij
    have h0 := congrArg (fun v : Euc 2 ↦ v 0) hij
    simp only [ce11APt, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one] at h0
    have hnat : (i : ℕ) = (j : ℕ) := by
      have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    exact Fin.ext hnat
  have hb_inj : Function.Injective ce11BPt := by
    intro i j hij
    have h1 := congrArg (fun v : Euc 2 ↦ v 1) hij
    simp only [ce11BPt, PiLp.smul_apply, smul_eq_mul, he1_1, mul_one] at h1
    have hnat : (i : ℕ) = (j : ℕ) := by
      have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    exact Fin.ext hnat
  have hdisj_ab : Disjoint ce11Pa ce11Pb := by
    rw [hPa_eq, hPb_eq, Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpa
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hpb
    have h0 := congrArg (fun v : Euc 2 ↦ v 0) hj
    simp only [ce11APt, ce11BPt, PiLp.smul_apply, smul_eq_mul, he0_0, he1_0, mul_one,
      mul_zero] at h0
    linarith [hcoeff_pos i]
  have hbig_notMem : ce11BigPt ∉ ce11Pa ∪ ce11Pb := by
    intro h
    rw [hPa_eq, hPb_eq] at h
    rcases Finset.mem_union.mp h with hpa | hpb
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hpa
      have h1 := congrArg (fun v : Euc 2 ↦ v 1) hi
      simp only [ce11APt, PiLp.smul_apply, smul_eq_mul, he0_1, mul_zero, hbig_1] at h1
      norm_num at h1
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hpb
      have h0 := congrArg (fun v : Euc 2 ↦ v 0) hi
      simp only [ce11BPt, PiLp.smul_apply, smul_eq_mul, he1_0, mul_zero, hbig_0] at h0
      norm_num at h0
  have hPa_card : ce11Pa.card = 5 := by
    rw [hPa_eq, Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
  have hPb_card : ce11Pb.card = 5 := by
    rw [hPb_eq, Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  have hP_card : ce11Set.card = 11 := by
    rw [hSet_eq, Finset.card_insert_of_notMem hbig_notMem, Finset.card_union_of_disjoint hdisj_ab,
      hPa_card, hPb_card]
  have hPnz : ∀ p ∈ ce11Set, p ≠ 0 := by
    intro p hp
    rw [hSet_eq] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hbig_nz
    · rw [hPa_eq, hPb_eq] at hp'
      rcases Finset.mem_union.mp hp' with hpa | hpb
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpa; exact smul_ne_zero (hcoeff_pos i).ne' he0
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpb; exact smul_ne_zero (hcoeff_pos i).ne' he1
  let Sopt : Finset (Submodule ℝ (Euc 2)) := {lineThrough ce11E0, lineThrough ce11BigPt}
  have hSopt_fam : ∀ U ∈ Sopt, U ∈ subspaceFamily 2 1 := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hU'
    · exact lineThrough_mem_subspaceFamily he0
    · rw [Finset.mem_singleton.mp hU']; exact lineThrough_mem_subspaceFamily hbig_nz
  have hopt_le : opt0 ce11Set (fun _ ↦ 1) 2 1 ≤ 1 := by
    refine (opt0_le_cost0 (fun _ _ ↦ zero_le_one) (Finset.insert_nonempty _ _)
      ((Finset.card_insert_le _ _).trans (by simp)) hSopt_fam).trans ?_
    rw [cost0_eq_sum, hSet_eq, Finset.sum_insert hbig_notMem, Finset.sum_union hdisj_ab]
    have hbig0 : sqDistToSubspaces ce11BigPt Sopt = 0 :=
      le_antisymm ((sqDistToSubspaces_le ce11BigPt (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))).trans
        (by rw [sqDistToSubspace_of_mem (mem_lineThrough_self ce11BigPt)]))
        (sqDistToSubspaces_nonneg _ _)
    have ha0 : ∑ p ∈ ce11Pa, (1 : ℝ) * sqDistToSubspaces p Sopt = 0 := by
      rw [hPa_eq]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      have hmem : ce11APt i ∈ lineThrough ce11E0 :=
        Submodule.smul_mem _ _ (mem_lineThrough_self ce11E0)
      have hd0 : sqDistToSubspaces (ce11APt i) Sopt = 0 :=
        le_antisymm ((sqDistToSubspaces_le _ (Finset.mem_insert_self _ _)).trans
          (by rw [sqDistToSubspace_of_mem hmem])) (sqDistToSubspaces_nonneg _ _)
      simp [hd0]
    have hb_le : ∑ p ∈ ce11Pb, (1 : ℝ) * sqDistToSubspaces p Sopt ≤ 1 := by
      rw [hPb_eq, Finset.sum_image (fun i _ j _ h ↦ hb_inj h)]
      have hterm : ∀ i : Fin 5, (1 : ℝ) * sqDistToSubspaces (ce11BPt i) Sopt ≤ 1 / 5 := by
        intro i
        rw [one_mul]
        refine (sqDistToSubspaces_le (ce11BPt i) (Finset.mem_insert_self _ _)).trans ?_
        refine (sqDistToSubspace_le_sqDist (ce11BPt i) (lineThrough ce11E0)
          (Submodule.zero_mem _)).trans ?_
        rw [sqDist_eq_norm_sub_sq, sub_zero]
        have hnb : ‖ce11BPt i‖ = ((i : ℕ) + 1 : ℝ) / 1000 := by
          rw [ce11BPt, norm_smul, Real.norm_eq_abs, abs_of_pos (hcoeff_pos i), hne1, mul_one]
        rw [hnb]
        have hi : ((i : ℕ) : ℝ) ≤ 5 := by exact_mod_cast i.isLt.le
        have h1 : ((i : ℕ) + 1 : ℝ) / 1000 ≤ 6 / 1000 := by linarith
        have h0 : (0 : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / 1000 := by positivity
        calc (((i : ℕ) + 1 : ℝ) / 1000) ^ 2
            ≤ (6 / 1000 : ℝ) ^ 2 := sq_le_sq' (by linarith) h1
          _ ≤ 1 / 5 := by norm_num
      calc ∑ i : Fin 5, (1 : ℝ) * sqDistToSubspaces (ce11BPt i) Sopt
          ≤ ∑ _ : Fin 5, (1 / 5 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 1 := by norm_num
    rw [hbig0, mul_zero, zero_add, ha0, zero_add]
    exact hb_le
  have hopt_nn : 0 ≤ opt0 ce11Set (fun _ ↦ 1) 2 1 :=
    le_opt0 ⟨Sopt, Finset.insert_nonempty _ _, (Finset.card_insert_le _ _).trans (by simp),
      hSopt_fam⟩ (fun S _ _ _ ↦ cost0_nonneg (fun _ _ ↦ zero_le_one) S)
  exact ⟨by rw [hSet_eq]; exact Finset.insert_nonempty _ _, hP_card, hPnz, hdisj_ab,
    hbig_notMem, hPa_card, hPb_card, hopt_le, hopt_nn⟩

private theorem ce11_miss_cost (Y : Finset (Euc 2)) (hYne : Y.Nonempty)
    (hYsub : Y ⊆ ce11Pa ∪ ce11Pb) :
    10000 < cost0 ce11Set (fun _ ↦ 1) (linesOfCenters (by omega) Y) := by
  classical
  have hPa_eq : ce11Pa = Finset.univ.image ce11APt := by unfold ce11Pa; congr
  have hPb_eq : ce11Pb = Finset.univ.image ce11BPt := by unfold ce11Pb; congr
  have hSet_eq : ce11Set = insert ce11BigPt (ce11Pa ∪ ce11Pb) := by unfold ce11Set; congr
  obtain ⟨-, -, hPnz, -, hbig_notMem, -, -, -, -⟩ := ce11_basics
  have hne0 : ‖ce11E0‖ = 1 := by simp [ce11E0]
  have hne1 : ‖ce11E1‖ = 1 := by simp [ce11E1]
  have hbig_0 : ce11BigPt 0 = 10 ^ 6 := by simp [ce11BigPt, ce11E0, ce11E1]
  have hbig_1 : ce11BigPt 1 = 10 ^ 6 := by simp [ce11BigPt, ce11E0, ce11E1]
  have hinner_e0_big : inner ℝ ce11E0 ce11BigPt = 10 ^ 6 := by
    simp [ce11E0, EuclideanSpace.inner_single_left, hbig_0]
  have hinner_e1_big : inner ℝ ce11E1 ce11BigPt = 10 ^ 6 := by
    simp [ce11E1, EuclideanSpace.inner_single_left, hbig_1]
  have hcoeff_pos : ∀ i : Fin 5, (0 : ℝ) < ((i : ℕ) + 1 : ℝ) / 1000 := fun i ↦ by positivity
  have hbig_dist : 10000 < sqDistToSubspaces ce11BigPt (linesOfCenters (by omega) Y) := by
    have hLne := linesOfCenters_nonempty (by omega) Y
    rw [sqDistToSubspaces_nonempty ce11BigPt hLne, Finset.lt_inf'_iff]
    intro U hU
    have hYnz : ∀ q ∈ Y, q ≠ 0 := fun q hq ↦
      hPnz q (by rw [hSet_eq]; exact Finset.mem_insert_of_mem (hYsub hq))
    rw [linesOfCenters_eq_image_of_nonzero (by omega) hYne hYnz] at hU
    obtain ⟨q, hqY, rfl⟩ := Finset.mem_image.mp hU
    have hqab := hYsub hqY
    rw [hPa_eq, hPb_eq] at hqab
    rcases Finset.mem_union.mp hqab with hqa | hqb
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hqa
      rw [ce11APt, lineThrough_smul (hcoeff_pos i).ne', sqDistToSubspace_eq_norm_sub_sq,
        starProjection_lineThrough, hinner_e0_big, hne0, one_pow, div_one]
      have hdiff : ce11BigPt - (10 ^ 6 : ℝ) • ce11E0 = (10 ^ 6 : ℝ) • ce11E1 := by
        simp only [ce11BigPt, smul_add]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hne1, mul_one]
      norm_num
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hqb
      rw [ce11BPt, lineThrough_smul (hcoeff_pos i).ne', sqDistToSubspace_eq_norm_sub_sq,
        starProjection_lineThrough, hinner_e1_big, hne1, one_pow, div_one]
      have hdiff : ce11BigPt - (10 ^ 6 : ℝ) • ce11E1 = (10 ^ 6 : ℝ) • ce11E0 := by
        simp only [ce11BigPt, smul_add]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hne0, mul_one]
      norm_num
  rw [cost0_eq_sum, hSet_eq, Finset.sum_insert hbig_notMem, one_mul]
  have hrest : 0 ≤ ∑ p ∈ ce11Pa ∪ ce11Pb,
      (1 : ℝ) * sqDistToSubspaces p (linesOfCenters (by omega) Y) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg zero_le_one (sqDistToSubspaces_nonneg p _)
  linarith

private theorem ce11_bad_prob (hP : ce11Set.Nonempty) :
    (25 / 33 : ℝ) ≤ ((kLineMeansPPUnweighted ce11Set hP (fun _ ↦ 1) ∅ 2).toOuterMeasure
      { Y | Y.Nonempty ∧ Y ⊆ ce11Pa ∪ ce11Pb }).toReal := by
  classical
  have hPa_eq : ce11Pa = Finset.univ.image ce11APt := by unfold ce11Pa; congr
  have hPb_eq : ce11Pb = Finset.univ.image ce11BPt := by unfold ce11Pb; congr
  have hSet_eq : ce11Set = insert ce11BigPt (ce11Pa ∪ ce11Pb) := by unfold ce11Set; congr
  obtain ⟨-, hP_card, hPnz, hdisj_ab, hbig_notMem, hPa_card, hPb_card, -, -⟩ := ce11_basics
  have hne0 : ‖ce11E0‖ = 1 := by simp [ce11E0]
  have hne1 : ‖ce11E1‖ = 1 := by simp [ce11E1]
  have he0 : ce11E0 ≠ 0 := by intro h; rw [h, norm_zero] at hne0; norm_num at hne0
  have he1 : ce11E1 ≠ 0 := by intro h; rw [h, norm_zero] at hne1; norm_num at hne1
  have hbig_nz : ce11BigPt ≠ 0 := hPnz ce11BigPt (by rw [hSet_eq]; exact Finset.mem_insert_self _ _)
  have hcoeff_pos : ∀ i : Fin 5, (0 : ℝ) < ((i : ℕ) + 1 : ℝ) / 1000 := fun i ↦ by positivity
  have hinner_e0_e1 : inner ℝ ce11E0 ce11E1 = 0 := by
    simp [ce11E0, ce11E1, EuclideanSpace.inner_single_left]
  have hline_e0_e1 : lineDist ce11E0 ce11E1 = 2 := by
    rw [lineDist_eq_two_mul_one_sub_abs_inner he0 he1,
      unitVec_eq_inv_norm_smul, unitVec_eq_inv_norm_smul, hne0, hne1, inv_one, one_smul, one_smul,
      hinner_e0_e1, abs_zero]
    norm_num
  have hline_le_two : ∀ p q : Euc 2, p ≠ 0 → q ≠ 0 → lineDist p q ≤ 2 := fun p q hp hq ↦ by
    rw [lineDist_eq_two_mul_one_sub_abs_inner hp hq]
    linarith [abs_nonneg (inner ℝ (unitVec p) (unitVec q))]
  let Bad : Set (Finset (Euc 2)) := { Y | Y.Nonempty ∧ Y ⊆ ce11Pa ∪ ce11Pb }
  have hExp_eq :
      ((kLineMeansPPUnweighted ce11Set hP (fun _ ↦ 1) ∅ 2).toOuterMeasure Bad).toReal =
        pmfExpect (kLineMeansPPUnweighted ce11Set hP (fun _ ↦ 1) ∅ 2) (Bad.indicator 1) := by
    unfold kLineMeansPPUnweighted
    rw [pmf_toOuterMeasure_toReal_eq_sum _ (clusteringPPSupport ce11Set ∅)
        (clusteringPP_apply_eq_zero_of_not_mem ce11Set hP (fun _ ↦ 1) lineDist ∅ 2),
      pmfExpect_eq_sum _ _ (clusteringPPSupport ce11Set ∅)
        (clusteringPP_apply_eq_zero_of_not_mem ce11Set hP (fun _ ↦ 1) lineDist ∅ 2)]
  rw [hExp_eq]
  unfold kLineMeansPPUnweighted
  have hS1 : ∀ Z, Z ∉ ce11Set.image (fun y ↦ ({y} : Finset (Euc 2))) →
      clusteringPPStep ce11Set hP (fun _ ↦ 1) lineDist ∅ Z = 0 := by
    intro Z hZ
    by_contra hne
    obtain ⟨y, hyP, rfl⟩ := clusteringPPStep_support_subset ce11Set hP (fun _ ↦ 1) lineDist ∅
      (Function.mem_support.mpr hne)
    exact hZ (Finset.mem_image_of_mem _ hyP)
  have hT1 : ∀ Z ∈ ce11Set.image (fun y ↦ ({y} : Finset (Euc 2))), ∀ Y,
      Y ∉ clusteringPPSupport ce11Set ∅ →
        clusteringPP ce11Set hP (fun _ ↦ 1) lineDist Z 1 Y = 0 := by
    intro Z hZ Y hY
    obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hZ
    by_contra hne
    obtain ⟨-, h2, -, -⟩ := clusteringPP_support_props ce11Set hP (fun _ ↦ 1) lineDist 1 {y} Y
      (Function.mem_support.mpr hne)
    apply hY
    rw [mem_clusteringPPSupport]
    refine ⟨Y, ?_, Finset.empty_union Y⟩
    intro z hz
    rcases Finset.mem_union.mp (h2 hz) with hz1 | hz2
    · rw [Finset.mem_singleton.mp hz1]; exact hyP
    · exact hz2
  rw [clusteringPP_succ, pmfExpect_bind_of_finSupport _ _ _ (ce11Set.image fun y ↦ {y}) hS1
      (clusteringPPSupport ce11Set ∅) hT1]
  rw [clusteringPPStep_eq, pmfExpect_map_of_finSupport _ _ _ ce11Set (fun p hp ↦ by
    by_contra hne
    exact hp (weightedSamplePMF_support_subset ce11Set hP _ (Function.mem_support.mpr hne)))]
  have hμ1 : (fun p : Euc 2 ↦ (1 : ℝ) * pointSetDist lineDist p ∅) = fun _ ↦ 1 := by
    ext p; simp [pointSetDist_empty]
  rw [hμ1, pmfExpect_weightedSamplePMF ce11Set hP (fun _ _ ↦ zero_le_one) (by simp [hP_card])]
  simp only [Finset.insert_empty, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hP_card,
    Nat.cast_ofNat]
  have hstep2_ge : ∀ y ∈ ce11Pa ∪ ce11Pb,
      (5 / 6 : ℝ) ≤ pmfExpect (clusteringPP ce11Set hP (fun _ ↦ 1) lineDist {y} 1)
        (Bad.indicator 1) := by
    intro y hy
    rw [clusteringPP_succ]
    simp only [clusteringPP_zero, PMF.bind_pure]
    rw [clusteringPPStep_eq, pmfExpect_map_of_finSupport _ _ _ ce11Set (fun p hp ↦ by
        by_contra hne
        exact hp (weightedSamplePMF_support_subset ce11Set hP _ (Function.mem_support.mpr hne)))]
    have hμ2_eq : (fun p : Euc 2 ↦ (1 : ℝ) * pointSetDist lineDist p {y}) =
        fun p ↦ lineDist p y := by ext p; simp [pointSetDist_singleton]
    rw [hμ2_eq]
    have hsum_ab : ∑ p ∈ ce11Pa ∪ ce11Pb, lineDist p y = 10 := by
      rw [Finset.sum_union hdisj_ab]
      rcases Finset.mem_union.mp hy with hya | hyb
      · rw [hPa_eq] at hya
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hya
        have hPa0 : ∑ p ∈ ce11Pa, lineDist p (ce11APt i) = 0 := by
          rw [hPa_eq]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
          rw [ce11APt, ce11APt, lineDist_smul_left (hcoeff_pos j).ne',
            lineDist_smul_right (hcoeff_pos i).ne', lineDist_self]
        have hPb10 : ∑ p ∈ ce11Pb, lineDist p (ce11APt i) = 10 := by
          have hconst : ∀ p ∈ ce11Pb, lineDist p (ce11APt i) = 2 := by
            intro p hp
            rw [hPb_eq] at hp
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
            rw [ce11BPt, ce11APt, lineDist_smul_left (hcoeff_pos j).ne',
              lineDist_smul_right (hcoeff_pos i).ne', lineDist_symm, hline_e0_e1]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hPb_card]; norm_num
        rw [hPa0, hPb10, zero_add]
      · rw [hPb_eq] at hyb
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyb
        have hPb0 : ∑ p ∈ ce11Pb, lineDist p (ce11BPt i) = 0 := by
          rw [hPb_eq]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
          rw [ce11BPt, ce11BPt, lineDist_smul_left (hcoeff_pos j).ne',
            lineDist_smul_right (hcoeff_pos i).ne', lineDist_self]
        have hPa10 : ∑ p ∈ ce11Pa, lineDist p (ce11BPt i) = 10 := by
          have hconst : ∀ p ∈ ce11Pa, lineDist p (ce11BPt i) = 2 := by
            intro p hp
            rw [hPa_eq] at hp
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
            rw [ce11APt, ce11BPt, lineDist_smul_left (hcoeff_pos j).ne',
              lineDist_smul_right (hcoeff_pos i).ne', hline_e0_e1]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hPa_card]; norm_num
        rw [hPa10, hPb0, add_zero]
    have hden_eq : ∑ p ∈ ce11Set, lineDist p y = lineDist ce11BigPt y + 10 := by
      rw [hSet_eq, Finset.sum_insert hbig_notMem, hsum_ab]
    have hden_pos : 0 < ∑ p ∈ ce11Set, lineDist p y := by
      rw [hden_eq]; linarith [lineDist_nonneg ce11BigPt y]
    have hden_le : ∑ p ∈ ce11Set, lineDist p y ≤ 12 := by
      rw [hden_eq]
      have hynz : y ≠ 0 := hPnz y (by rw [hSet_eq]; exact Finset.mem_insert_of_mem hy)
      linarith [hline_le_two ce11BigPt y hbig_nz hynz]
    rw [pmfExpect_weightedSamplePMF ce11Set hP (fun p _ ↦ lineDist_nonneg p y) hden_pos]
    have hnum_ge : 10 ≤ ∑ p ∈ ce11Set, lineDist p y * Bad.indicator 1 {p, y} := by
      rw [hSet_eq, Finset.sum_insert hbig_notMem]
      have hbig_nn : 0 ≤ lineDist ce11BigPt y * Bad.indicator 1 {ce11BigPt, y} := by
        refine mul_nonneg (lineDist_nonneg _ _) ?_
        by_cases h : ({ce11BigPt, y} : Finset (Euc 2)) ∈ Bad
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h]
      have hab_eq : ∑ p ∈ ce11Pa ∪ ce11Pb, lineDist p y * Bad.indicator 1 {p, y} = 10 := by
        have h1 : ∀ p ∈ ce11Pa ∪ ce11Pb, lineDist p y * Bad.indicator 1 {p, y} = lineDist p y := by
          intro p hp
          have hmem : ({p, y} : Finset (Euc 2)) ∈ Bad := by
            refine ⟨Finset.insert_nonempty _ _, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hp
            · rw [Finset.mem_singleton.mp hz']; exact hy
          simp [Set.indicator_of_mem hmem]
        rw [Finset.sum_congr rfl h1, hsum_ab]
      linarith
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hsum_split :
      ∑ y ∈ ce11Set, pmfExpect (clusteringPP ce11Set hP (fun _ ↦ 1) lineDist {y} 1)
          (Bad.indicator 1) =
        pmfExpect (clusteringPP ce11Set hP (fun _ ↦ 1) lineDist {ce11BigPt} 1)
          (Bad.indicator 1) +
        ∑ y ∈ ce11Pa ∪ ce11Pb, pmfExpect (clusteringPP ce11Set hP (fun _ ↦ 1) lineDist {y} 1)
          (Bad.indicator 1) := by
    have h1 := Finset.sum_insert
      (f := fun y ↦
        pmfExpect (clusteringPP ce11Set hP (fun _ ↦ 1) lineDist {y} 1) (Bad.indicator 1))
      hbig_notMem
    simpa only [← hSet_eq] using h1
  rw [hsum_split]
  have hbig_exp_nn : 0 ≤ pmfExpect (clusteringPP ce11Set hP (fun _ ↦ 1) lineDist {ce11BigPt} 1)
      (Bad.indicator 1) := by
    rw [pmfExpect_eq_sum _ _ (clusteringPPSupport ce11Set {ce11BigPt})
      (clusteringPP_apply_eq_zero_of_not_mem ce11Set hP (fun _ ↦ 1) lineDist {ce11BigPt} 1)]
    refine Finset.sum_nonneg fun Y _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    by_cases h : Y ∈ Bad
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  have hsum_ge : (50 / 6 : ℝ) ≤
      ∑ y ∈ ce11Pa ∪ ce11Pb, pmfExpect (clusteringPP ce11Set hP (fun _ ↦ 1) lineDist {y} 1)
        (Bad.indicator 1) := by
    calc (50 / 6 : ℝ) = ∑ _ ∈ ce11Pa ∪ ce11Pb, (5 / 6 : ℝ) := by
          rw [Finset.sum_const, Finset.card_union_of_disjoint hdisj_ab, hPa_card, hPb_card]
          norm_num
      _ ≤ ∑ y ∈ ce11Pa ∪ ce11Pb, pmfExpect (clusteringPP ce11Set hP (fun _ ↦ 1) lineDist {y} 1)
            (Bad.indicator 1) := Finset.sum_le_sum hstep2_ge
  linarith

/-- Counterexample witnessing that calling `Clustering++(P, w, ∅, k, f_ℓ)` with unweighted `w`
(literal Algorithm `\ref{2a}`, `main.tex:626`) rather than `w_ℓ(p) = w(p) ‖p‖²` violates
Theorem `\ref{badconst}` (`main.tex:628-633`): in `ℝ²` with `k = 2`, `δ = 1/2`, and uniform weight
`w ≡ 1`, five tiny points on the `x`-axis, five tiny points on the `y`-axis, and one distant point
`(10^6, 10^6)` have `opt₀(P, 2, 1) ≤ 1`, yet unweighted `k-Line-Means++` misses `(10^6, 10^6)`
with probability at least `25 / 33 > 1 / 2`, yielding cost `≥ 10^12`. -/
theorem theorem_badconst_unweighted_counterexample :
    ∃ (P : Finset (Euc 2)) (hP : P.Nonempty),
      (∀ p ∈ P, p ≠ 0) ∧
      ((kLineMeansPPUnweighted P hP (fun _ ↦ 1) ∅ 2).toOuterMeasure
        { Y | cost0 P (fun _ ↦ 1) (linesOfCenters (by omega) Y) ≤
          (1024 / ((1 / 2 : ℝ) ^ 2)) * (1 + Real.log 2) * opt0 P (fun _ ↦ 1) 2 1 }).toReal <
        1 - (1 / 2 : ℝ) := by
  obtain ⟨hP, -, hPnz, -, -, -, -, hopt_le, hopt_nn⟩ := ce11_basics
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hthresh : (1024 / ((1 / 2 : ℝ) ^ 2)) * (1 + Real.log 2) *
      opt0 ce11Set (fun _ ↦ 1) 2 1 ≤ 10000 := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hBad_prob := ce11_bad_prob hP
  refine ⟨ce11Set, hP, hPnz, ?_⟩
  let Bad : Set (Finset (Euc 2)) := { Y | Y.Nonempty ∧ Y ⊆ ce11Pa ∪ ce11Pb }
  have hsub : { Y | cost0 ce11Set (fun _ ↦ 1) (linesOfCenters (by omega) Y) ≤
      (1024 / ((1 / 2 : ℝ) ^ 2)) * (1 + Real.log 2) *
        opt0 ce11Set (fun _ ↦ 1) 2 1 } ⊆ Badᶜ := by
    intro Y hY hYbad
    have hY' : cost0 ce11Set (fun _ ↦ 1) (linesOfCenters (by omega) Y) ≤
        (1024 / ((1 / 2 : ℝ) ^ 2)) * (1 + Real.log 2) *
          opt0 ce11Set (fun _ ↦ 1) 2 1 := hY
    have hgt := ce11_miss_cost Y hYbad.1 hYbad.2
    linarith
  have hle_compl := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
    (kLineMeansPPUnweighted ce11Set hP (fun _ ↦ 1) ∅ 2) hsub
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (kLineMeansPPUnweighted ce11Set hP (fun _ ↦ 1) ∅ 2) Bad
  linarith

/-! ### Bi-criteria exponential tail bound for `Clustering++` and `k-Line-Means++` -/

/-- Number of "bad" clusters in a Voronoi partition over `Cstar` whose current cost under `X`
strictly exceeds `8 ρ²` times their optimal cluster cost. -/
noncomputable def badClusterCount {α : Type*}
    (ρ : ℝ) (f : α → α → ℝ) (w : α → ℝ) (Cstar : Finset α) (parts : α → Finset α)
    (X : Finset α) : ℕ := by
  classical
  exact (Cstar.filter fun c ↦ 8 * ρ ^ 2 * cost f (parts c) w {c} < cost f (parts c) w X).card

/-- One-step bi-criteria supermartingale inequality: if `cost(P, w, X) > 16 ρ² cost(P, w, C*)`,
then one `Clustering++` step reduces `badClusterCount` by at least `1` with probability `≥ 1 / 4`,
multiplying `2 ^ badClusterCount` by at most `7 / 8` in expectation. -/
private theorem clusteringPPStep_bicriteria_one_step {α : Type*} [DecidableEq α]
    {ρ : ℝ} {f : α → α → ℝ} (hf : IsRhoDistance ρ f)
    (P : Finset α) (hP : P.Nonempty) {w : α → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {Cstar : Finset α}
    {parts : α → Finset α} (hpair : (Cstar : Set α).PairwiseDisjoint parts)
    (hbi : Cstar.biUnion parts = P)
    (hopt_eq : ∑ c ∈ Cstar, cost f (parts c) w {c} = cost f P w Cstar)
    {X : Finset α} (hX : X.Nonempty) :
    pmfExpect (clusteringPPStep P hP w f X)
        (fun Y ↦ if 16 * ρ ^ 2 * cost f P w Cstar < cost f P w Y then
          (2 : ℝ) ^ badClusterCount ρ f w Cstar parts Y else 0) ≤
      (7 / 8 : ℝ) *
        (if 16 * ρ ^ 2 * cost f P w Cstar < cost f P w X then
          (2 : ℝ) ^ badClusterCount ρ f w Cstar parts X else 0) := by
  classical
  set τ := 16 * ρ ^ 2 * cost f P w Cstar
  by_cases hgt : τ < cost f P w X
  · simp only [hgt, ↓reduceIte]
    have hopt_nn : 0 ≤ cost f P w Cstar := cost_nonneg hf.nonneg hw Cstar
    have hCPpos : 0 < cost f P w X := lt_of_le_of_lt (mul_nonneg (by positivity) hopt_nn) hgt
    set B := Cstar.filter fun c ↦ 8 * ρ ^ 2 * cost f (parts c) w {c} < cost f (parts c) w X
    set G := Cstar.filter fun c ↦ ¬ (8 * ρ ^ 2 * cost f (parts c) w {c} < cost f (parts c) w X)
    have hBG_disj : Disjoint B G := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hBG_union : B ∪ G = Cstar := Finset.filter_union_filter_not_eq _ Cstar
    have hbad_eq : badClusterCount ρ f w Cstar parts X = B.card := by
      unfold badClusterCount; rfl
    have hw_c : ∀ c ∈ Cstar, ∀ p ∈ parts c, 0 ≤ w p := fun c hc p hp ↦
      hw p (hbi ▸ Finset.mem_biUnion.mpr ⟨c, hc, hp⟩)
    have hcost_G : ∑ c ∈ G, cost f (parts c) w X ≤ 8 * ρ ^ 2 * cost f P w Cstar := by
      calc ∑ c ∈ G, cost f (parts c) w X
          ≤ ∑ c ∈ G, 8 * ρ ^ 2 * cost f (parts c) w {c} :=
            Finset.sum_le_sum fun c hc ↦ not_lt.mp (Finset.mem_filter.mp hc).2
        _ = 8 * ρ ^ 2 * ∑ c ∈ G, cost f (parts c) w {c} := (Finset.mul_sum _ _ _).symm
        _ ≤ 8 * ρ ^ 2 * ∑ c ∈ Cstar, cost f (parts c) w {c} := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Cstar)
              fun c hc _ ↦ cost_nonneg hf.nonneg (hw_c c hc) {c}
        _ = 8 * ρ ^ 2 * cost f P w Cstar := by rw [hopt_eq]
    have hcost_B : (1 / 2 : ℝ) * cost f P w X ≤ ∑ c ∈ B, cost f (parts c) w X := by
      have htot : ∑ c ∈ B, cost f (parts c) w X + ∑ c ∈ G, cost f (parts c) w X = cost f P w X := by
        rw [← Finset.sum_union hBG_disj, hBG_union, ← cost_biUnion_disjoint f hpair, hbi]
      linarith
    have hbad_mono : ∀ y : α,
        badClusterCount ρ f w Cstar parts (insert y X) ≤ badClusterCount ρ f w Cstar parts X := by
      intro y
      unfold badClusterCount
      refine Finset.card_le_card fun c hc ↦ ?_
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.trans_le (cost_anti f (hw_c c hc.1) hX (Finset.subset_insert y X))⟩
    have hbad_drop : ∀ c ∈ B, ∀ y : α,
        cost f (parts c) w (insert y X) ≤ 8 * ρ ^ 2 * cost f (parts c) w {c} →
        (2 : ℝ) ^ badClusterCount ρ f w Cstar parts (insert y X) ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ badClusterCount ρ f w Cstar parts X := by
      intro c hc y hgood
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨c, hc⟩
      have hsub : (Cstar.filter fun c' ↦
          8 * ρ ^ 2 * cost f (parts c') w {c'} < cost f (parts c') w (insert y X)) ⊆ B.erase c := by
        intro c' hc'
        rw [Finset.mem_filter] at hc'
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_filter.mpr ⟨hc'.1, hc'.2.trans_le
          (cost_anti f (hw_c c' hc'.1) hX (Finset.subset_insert y X))⟩⟩
        rintro rfl
        linarith
      have hlt : badClusterCount ρ f w Cstar parts (insert y X) ≤ B.card - 1 := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hc] at h1
        exact h1
      rw [hbad_eq]
      have hpow : (2 : ℝ) ^ badClusterCount ρ f w Cstar parts (insert y X) ≤
          (2 : ℝ) ^ (B.card - 1) := pow_le_pow_right₀ (by norm_num) hlt
      have hhalf : (2 : ℝ) ^ (B.card - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ B.card := by
        have hsucc : B.card = (B.card - 1) + 1 := (Nat.sub_add_cancel hBpos).symm
        conv_rhs => rw [hsucc, pow_succ]
        ring
      linarith
    have hgood_weight : ∀ c ∈ B,
        (1 / 2 : ℝ) * cost f (parts c) w X ≤
          ∑ y ∈ (parts c).filter (fun y ↦
            cost f (parts c) w (insert y X) ≤ 8 * ρ ^ 2 * cost f (parts c) w {c}),
            w y * pointSetDist f y X := by
      intro c hc
      have hcC : c ∈ Cstar := (Finset.mem_filter.mp hc).1
      set Sc := parts c
      set thr := 8 * ρ ^ 2 * cost f Sc w {c}
      have hthr_pos : 0 ≤ thr :=
        mul_nonneg (by positivity) (cost_nonneg hf.nonneg (hw_c c hcC) {c})
      set GoodY := Sc.filter (fun y ↦ cost f Sc w (insert y X) ≤ thr)
      set BadY := Sc.filter (fun y ↦ ¬ (cost f Sc w (insert y X) ≤ thr))
      have hdisjY : Disjoint GoodY BadY := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunionY : GoodY ∪ BadY = Sc := Finset.filter_union_filter_not_eq _ Sc
      have hBadY_sum : thr * ∑ y ∈ BadY, w y * pointSetDist f y X ≤
          cost f Sc w X * (4 * ρ ^ 2 * cost f Sc w {c}) := by
        calc thr * ∑ y ∈ BadY, w y * pointSetDist f y X
            = ∑ y ∈ BadY, (w y * pointSetDist f y X) * thr := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
          _ ≤ ∑ y ∈ BadY, (w y * pointSetDist f y X) * cost f Sc w (insert y X) := by
              refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
                (le_of_lt (not_le.mp (Finset.mem_filter.mp hy).2))
                (mul_nonneg (hw_c c hcC y (Finset.mem_filter.mp hy).1)
                  (pointSetDist_nonneg hf.nonneg y X))
          _ ≤ ∑ y ∈ Sc, (w y * pointSetDist f y X) * cost f Sc w (insert y X) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Sc) fun y hy _ ↦
                mul_nonneg (mul_nonneg (hw_c c hcC y hy) (pointSetDist_nonneg hf.nonneg y X))
                  (cost_nonneg hf.nonneg (hw_c c hcC) (insert y X))
          _ ≤ cost f Sc w X * (4 * ρ ^ 2 * cost f Sc w {c}) :=
              d2_single_cluster_bound hf Sc (hw_c c hcC) hX c
      have htotY : ∑ y ∈ GoodY, w y * pointSetDist f y X + ∑ y ∈ BadY, w y * pointSetDist f y X =
          cost f Sc w X := by
        rw [← Finset.sum_union hdisjY, hunionY, cost_eq_sum]
      by_cases hthr0 : thr = 0
      · have hopt0 : cost f Sc w {c} = 0 := by
          have h8 : (0 : ℝ) < 8 * ρ ^ 2 := by have := hf.rho_pos; positivity
          exact (mul_eq_zero.mp hthr0).resolve_left h8.ne'
        have hzero : ∑ y ∈ Sc, (w y * pointSetDist f y X) * cost f Sc w (insert y X) = 0 := by
          refine le_antisymm ?_ (Finset.sum_nonneg fun y hy ↦
            mul_nonneg (mul_nonneg (hw_c c hcC y hy) (pointSetDist_nonneg hf.nonneg y X))
              (cost_nonneg hf.nonneg (hw_c c hcC) (insert y X)))
          have hbd := d2_single_cluster_bound hf Sc (hw_c c hcC) hX c
          rw [hopt0, mul_zero, mul_zero] at hbd
          exact hbd
        have hBadY0 : ∑ y ∈ BadY, w y * pointSetDist f y X = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hySc : y ∈ Sc := (Finset.mem_filter.mp hy).1
          have hpos_y : 0 < cost f Sc w (insert y X) := by
            have := not_le.mp (Finset.mem_filter.mp hy).2
            linarith
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
            mul_nonneg (mul_nonneg (hw_c c hcC z hz) (pointSetDist_nonneg hf.nonneg z X))
              (cost_nonneg hf.nonneg (hw_c c hcC) (insert z X))).mp hzero y hySc
          exact (mul_eq_zero.mp hall).resolve_right hpos_y.ne'
        linarith [cost_nonneg hf.nonneg (hw_c c hcC) X]
      · have hthr_pos' : 0 < thr := lt_of_le_of_ne hthr_pos (Ne.symm hthr0)
        have hBadY_le : ∑ y ∈ BadY, w y * pointSetDist f y X ≤ (1 / 2 : ℝ) * cost f Sc w X := by
          have h2 : thr * ((1 / 2 : ℝ) * cost f Sc w X) =
              cost f Sc w X * (4 * ρ ^ 2 * cost f Sc w {c}) := by simp only [thr]; ring
          nlinarith
        linarith
    rw [clusteringPPStep_eq, pmfExpect_map_of_finSupport _ _ _ P (fun p hp ↦ by
      by_contra hne
      exact hp (weightedSamplePMF_support_subset P hP _ (Function.mem_support.mpr hne)))]
    have hμnn : ∀ p ∈ P, 0 ≤ w p * pointSetDist f p X := fun p hp ↦
      mul_nonneg (hw p hp) (pointSetDist_nonneg hf.nonneg p X)
    rw [pmfExpect_weightedSamplePMF P hP hμnn (by rwa [← cost_eq_sum]), ← cost_eq_sum,
      div_le_iff₀ hCPpos]
    set M := (2 : ℝ) ^ badClusterCount ρ f w Cstar parts X
    have hMpos : 0 < M := by positivity
    have hsum_P_eq :
        ∑ y ∈ P, (w y * pointSetDist f y X) *
            (if τ < cost f P w (insert y X) then
              (2 : ℝ) ^ badClusterCount ρ f w Cstar parts (insert y X) else 0) =
        (∑ c ∈ B, ∑ y ∈ parts c, (w y * pointSetDist f y X) *
            (if τ < cost f P w (insert y X) then
              (2 : ℝ) ^ badClusterCount ρ f w Cstar parts (insert y X) else 0)) +
        (∑ c ∈ G, ∑ y ∈ parts c, (w y * pointSetDist f y X) *
            (if τ < cost f P w (insert y X) then
              (2 : ℝ) ^ badClusterCount ρ f w Cstar parts (insert y X) else 0)) := by
      rw [← Finset.sum_union hBG_disj, hBG_union, ← Finset.sum_biUnion hpair, hbi]
    rw [hsum_P_eq]
    have hG_bound : ∑ c ∈ G, ∑ y ∈ parts c, (w y * pointSetDist f y X) *
          (if τ < cost f P w (insert y X) then
            (2 : ℝ) ^ badClusterCount ρ f w Cstar parts (insert y X) else 0) ≤
        ∑ c ∈ G, cost f (parts c) w X * M := by
      refine Finset.sum_le_sum fun c hc ↦ ?_
      rw [cost_eq_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (hw_c c (Finset.mem_filter.mp hc).1 y hy) (pointSetDist_nonneg hf.nonneg y X))
      split_ifs
      · exact pow_le_pow_right₀ (by norm_num) (hbad_mono y)
      · exact hMpos.le
    have hB_bound : ∑ c ∈ B, ∑ y ∈ parts c, (w y * pointSetDist f y X) *
          (if τ < cost f P w (insert y X) then
            (2 : ℝ) ^ badClusterCount ρ f w Cstar parts (insert y X) else 0) ≤
        ∑ c ∈ B, (3 / 4 : ℝ) * cost f (parts c) w X * M := by
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hcC : c ∈ Cstar := (Finset.mem_filter.mp hc).1
      set Sc := parts c
      set GoodY := Sc.filter (fun y ↦
        cost f Sc w (insert y X) ≤ 8 * ρ ^ 2 * cost f Sc w {c})
      set BadY := Sc.filter (fun y ↦
        ¬ (cost f Sc w (insert y X) ≤ 8 * ρ ^ 2 * cost f Sc w {c}))
      have hdisjY : Disjoint GoodY BadY := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunionY : GoodY ∪ BadY = Sc := Finset.filter_union_filter_not_eq _ Sc
      rw [← hunionY, Finset.sum_union hdisjY]
      have hGood_sum : ∑ y ∈ GoodY, (w y * pointSetDist f y X) *
            (if τ < cost f P w (insert y X) then
              (2 : ℝ) ^ badClusterCount ρ f w Cstar parts (insert y X) else 0) ≤
          (∑ y ∈ GoodY, w y * pointSetDist f y X) * ((1 / 2 : ℝ) * M) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (hw_c c hcC y (Finset.mem_filter.mp hy).1)
            (pointSetDist_nonneg hf.nonneg y X))
        split_ifs
        · exact hbad_drop c hc y (Finset.mem_filter.mp hy).2
        · positivity
      have hBad_sum : ∑ y ∈ BadY, (w y * pointSetDist f y X) *
            (if τ < cost f P w (insert y X) then
              (2 : ℝ) ^ badClusterCount ρ f w Cstar parts (insert y X) else 0) ≤
          (∑ y ∈ BadY, w y * pointSetDist f y X) * M := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (hw_c c hcC y (Finset.mem_filter.mp hy).1)
            (pointSetDist_nonneg hf.nonneg y X))
        split_ifs
        · exact pow_le_pow_right₀ (by norm_num) (hbad_mono y)
        · exact hMpos.le
      have htotY : ∑ y ∈ GoodY, w y * pointSetDist f y X + ∑ y ∈ BadY, w y * pointSetDist f y X =
          cost f Sc w X := by
        rw [← Finset.sum_union hdisjY, hunionY, cost_eq_sum]
      have hgw : (1 / 2 : ℝ) * cost f Sc w X ≤ ∑ y ∈ GoodY, w y * pointSetDist f y X :=
        hgood_weight c hc
      rw [hunionY]
      nlinarith
    have hsum_tot : ∑ c ∈ B, cost f (parts c) w X + ∑ c ∈ G, cost f (parts c) w X =
        cost f P w X := by
      rw [← Finset.sum_union hBG_disj, hBG_union, ← cost_biUnion_disjoint f hpair, hbi]
    have hsum_G_eq : ∑ c ∈ G, cost f (parts c) w X * M = (∑ c ∈ G, cost f (parts c) w X) * M :=
      (Finset.sum_mul _ _ _).symm
    have hsum_B_eq : ∑ c ∈ B, (3 / 4 : ℝ) * cost f (parts c) w X * M =
        (3 / 4 : ℝ) * (∑ c ∈ B, cost f (parts c) w X) * M := by
      rw [Finset.mul_sum, Finset.sum_mul]
    nlinarith
  · simp only [hgt, ↓reduceIte, mul_zero]
    rw [pmfExpect_eq_sum _ _ (P.image fun y ↦ insert y X) (fun Z hZ ↦ by
      by_contra hne
      obtain ⟨y, hyP, rfl⟩ := clusteringPPStep_support_subset P hP w f X
        (Function.mem_support.mpr hne)
      exact hZ (Finset.mem_image_of_mem _ hyP))]
    have hzero : ∑ Z ∈ P.image (fun y ↦ insert y X),
        (clusteringPPStep P hP w f X Z).toReal *
          (if τ < cost f P w Z then (2 : ℝ) ^ badClusterCount ρ f w Cstar parts Z else 0) = 0 := by
      refine Finset.sum_eq_zero fun Z hZ ↦ ?_
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hZ
      have hle : cost f P w (insert y X) ≤ τ :=
        (cost_anti f hw hX (Finset.subset_insert y X)).trans (not_lt.mp hgt)
      simp [not_lt.mpr hle]
    rw [hzero]

/-- Bi-criteria exponential tail bound for `Clustering++`: starting from any nonempty `X` and
sampling `t` additional centers, the probability that `cost(P, w, Y) > 16 ρ² cost(P, w, C*)` is
at most `(7 / 8)^t · 2^|C*|`. -/
theorem clusteringPP_bicriteria_tail {α : Type*} [DecidableEq α]
    {ρ : ℝ} {f : α → α → ℝ} (hf : IsRhoDistance ρ f)
    (P : Finset α) (hP : P.Nonempty) {w : α → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {Cstar : Finset α} (hCne : Cstar.Nonempty) {X : Finset α} (hX : X.Nonempty) (t : ℕ) :
    ((clusteringPP P hP w f X t).toOuterMeasure
      { Y | 16 * ρ ^ 2 * cost f P w Cstar < cost f P w Y }).toReal ≤
      (7 / 8 : ℝ) ^ t * (2 : ℝ) ^ Cstar.card := by
  classical
  obtain ⟨parts, hpair, hbi, hassign⟩ := exists_voronoi_partition f P hCne
  have hopt_eq : ∑ c ∈ Cstar, cost f (parts c) w {c} = cost f P w Cstar := by
    rw [← hbi, cost_biUnion_disjoint f hpair]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [cost_eq_sum, cost_eq_sum]
    refine Finset.sum_congr rfl fun p hp ↦ by rw [pointSetDist_singleton, hassign c hc p hp]
  set τ := 16 * ρ ^ 2 * cost f P w Cstar
  have hpot : ∀ (s : ℕ) (Z : Finset α), Z.Nonempty →
      pmfExpect (clusteringPP P hP w f Z s)
          (fun Y ↦ if τ < cost f P w Y then (2 : ℝ) ^ badClusterCount ρ f w Cstar parts Y else 0) ≤
        (7 / 8 : ℝ) ^ s *
          (if τ < cost f P w Z then (2 : ℝ) ^ badClusterCount ρ f w Cstar parts Z else 0) := by
    intro s
    induction s with
    | zero =>
      intro Z _
      simp [clusteringPP_zero, pmfExpect_pure]
    | succ s ih =>
      intro Z hZ
      rw [clusteringPP_succ]
      have hSstep : ∀ W, W ∉ P.image (fun y ↦ insert y Z) →
          clusteringPPStep P hP w f Z W = 0 := by
        intro W hW
        by_contra hne
        obtain ⟨y, hyP, rfl⟩ := clusteringPPStep_support_subset P hP w f Z
          (Function.mem_support.mpr hne)
        exact hW (Finset.mem_image_of_mem _ hyP)
      have hTsupp : ∀ W ∈ P.image (fun y ↦ insert y Z), ∀ Y,
          Y ∉ clusteringPPSupport P Z → clusteringPP P hP w f W s Y = 0 := by
        intro W hW Y hY
        obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hW
        by_contra hne
        obtain ⟨h1, h2, -, -⟩ := clusteringPP_support_props P hP w f s (insert y Z) Y
          (Function.mem_support.mpr hne)
        apply hY
        rw [mem_clusteringPPSupport]
        have hZY : Z ⊆ Y := (Finset.subset_insert y Z).trans h1
        refine ⟨Y \ Z, ?_, Finset.union_sdiff_of_subset hZY⟩
        intro z hz
        rw [Finset.mem_sdiff] at hz
        rcases Finset.mem_union.mp (h2 hz.1) with hz1 | hz2
        · rcases Finset.mem_insert.mp hz1 with rfl | hzZ
          · exact hyP
          · exact absurd hzZ hz.2
        · exact hz2
      rw [pmfExpect_bind_of_finSupport _ _ _ (P.image fun y ↦ insert y Z) hSstep
          (clusteringPPSupport P Z) hTsupp]
      have hstep_le :
          pmfExpect (clusteringPPStep P hP w f Z) (fun W ↦
            pmfExpect (clusteringPP P hP w f W s)
              (fun Y ↦ if τ < cost f P w Y then
                (2 : ℝ) ^ badClusterCount ρ f w Cstar parts Y else 0)) ≤
          (7 / 8 : ℝ) ^ s * pmfExpect (clusteringPPStep P hP w f Z) (fun W ↦
            if τ < cost f P w W then (2 : ℝ) ^ badClusterCount ρ f w Cstar parts W else 0) := by
        rw [pmfExpect_eq_sum _ _ (P.image fun y ↦ insert y Z) hSstep,
          pmfExpect_eq_sum _ _ (P.image fun y ↦ insert y Z) hSstep, Finset.mul_sum]
        refine Finset.sum_le_sum fun W hW ↦ ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hW
        have hih := ih (insert y Z) (Finset.insert_nonempty y Z)
        have := mul_le_mul_of_nonneg_left hih
          (ENNReal.toReal_nonneg (a := clusteringPPStep P hP w f Z (insert y Z)))
        linarith
      have hone := clusteringPPStep_bicriteria_one_step hf P hP hw hpair hbi hopt_eq hZ
      have hpow : (7 / 8 : ℝ) ^ (s + 1) = (7 / 8 : ℝ) ^ s * (7 / 8 : ℝ) := pow_succ _ s
      rw [hpow]
      have h78 : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ s := by positivity
      calc _ ≤ (7 / 8 : ℝ) ^ s * pmfExpect (clusteringPPStep P hP w f Z) (fun W ↦
                if τ < cost f P w W then (2 : ℝ) ^ badClusterCount ρ f w Cstar parts W else 0) :=
              hstep_le
        _ ≤ (7 / 8 : ℝ) ^ s * ((7 / 8 : ℝ) *
              (if τ < cost f P w Z then (2 : ℝ) ^ badClusterCount ρ f w Cstar parts Z else 0)) :=
              mul_le_mul_of_nonneg_left hone h78
        _ = _ := by ring
  have hind_le :
      ((clusteringPP P hP w f X t).toOuterMeasure { Y | τ < cost f P w Y }).toReal ≤
        pmfExpect (clusteringPP P hP w f X t)
          (fun Y ↦ if τ < cost f P w Y then
            (2 : ℝ) ^ badClusterCount ρ f w Cstar parts Y else 0) := by
    rw [pmf_toOuterMeasure_toReal_eq_sum _ (clusteringPPSupport P X)
        (clusteringPP_apply_eq_zero_of_not_mem P hP w f X t),
      pmfExpect_eq_sum _ _ (clusteringPPSupport P X)
        (clusteringPP_apply_eq_zero_of_not_mem P hP w f X t)]
    refine Finset.sum_le_sum fun Y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hY : Y ∈ { Y | τ < cost f P w Y }
    · have hY' : τ < cost f P w Y := hY
      simp only [Set.indicator_of_mem hY, Pi.one_apply, hY', ↓reduceIte]
      exact one_le_pow₀ (by norm_num)
    · have hY' : ¬ τ < cost f P w Y := hY
      simp only [Set.indicator_of_notMem hY, hY', ↓reduceIte, le_refl]
  have hbad_le : badClusterCount ρ f w Cstar parts X ≤ Cstar.card :=
    Finset.card_filter_le _ _
  have hinit : (if τ < cost f P w X then (2 : ℝ) ^ badClusterCount ρ f w Cstar parts X else 0) ≤
      (2 : ℝ) ^ Cstar.card := by
    split_ifs
    · exact pow_le_pow_right₀ (by norm_num) hbad_le
    · positivity
  exact hind_le.trans ((hpot t X hX).trans (mul_le_mul_of_nonneg_left hinit (by positivity)))

/-- **Bi-criteria high-probability bound for `k-Line-Means++`**: for any `d ≥ 1`, `m ≥ 1`,
`δ ∈ (0, 1]`, and `t ≥ 8 m + 8 ln(1/δ)`, running `1 + t` iterations of repaired
`k-Line-Means++(P, w, ∅, 1 + t)` satisfies
`cost₀(P, w, linesOfCenters hd Y) ≤ 128 · opt₀(P, w, m, 1)` with probability at least `1 - δ`.
(In particular, taking `δ = 1 / n` yields `O(m + log n) ≤ O(m log n)` centers.) -/
theorem kLineMeansPP_bicriteria_prob {d m t : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (P : Finset (Euc d)) (hP : P.Nonempty) (hPnz : ∀ p ∈ P, p ≠ 0)
    {w : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {δ : ℝ} (hδ0 : 0 < δ)
    (ht : 8 * (m : ℝ) + 8 * Real.log (1 / δ) ≤ t) :
    1 - δ ≤ ((kLineMeansPP P hP w ∅ (1 + t)).toOuterMeasure
      { Y | cost0 P w (linesOfCenters hd Y) ≤ 128 * opt0 P w m 1 }).toReal := by
  classical
  have hwL : ∀ p ∈ P, 0 ≤ lineWeight w p := fun p hp ↦ lineWeight_nonneg (hw p hp)
  have hexp_le : (7 / 8 : ℝ) ^ t * (2 : ℝ) ^ m ≤ δ := by
    have hlog78 : Real.log (7 / 8 : ℝ) ≤ -(1 / 8 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hpos_lhs : 0 < (7 / 8 : ℝ) ^ t * (2 : ℝ) ^ m := by positivity
    rw [← Real.exp_log hpos_lhs, ← Real.exp_log hδ0]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hlog_inv : Real.log (1 / δ) = -Real.log δ := by
      rw [one_div, Real.log_inv]
    have h1 : (t : ℝ) * Real.log (7 / 8) ≤ (t : ℝ) * (-(1 / 8)) :=
      mul_le_mul_of_nonneg_left hlog78 (Nat.cast_nonneg t)
    have h2 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg m)
    linarith
  have hfail_le_of_centers : ∀ (Cstar : Finset (Euc d)), Cstar.Nonempty → Cstar.card ≤ m →
      ((kLineMeansPP P hP w ∅ (1 + t)).toOuterMeasure
        { Y | 64 * cost lineDist P (lineWeight w) Cstar <
          cost lineDist P (lineWeight w) Y }).toReal ≤ δ := by
    intro Cstar hCne hCcard
    have h1t : kLineMeansPP P hP w ∅ (1 + t) =
        (kLineMeansPP P hP w ∅ 1).bind (fun X ↦ clusteringPP P hP (lineWeight w) lineDist X t) :=
      clusteringPP_add P hP (lineWeight w) lineDist ∅ 1 t
    set E : Set (Finset (Euc d)) :=
      { Y | 64 * cost lineDist P (lineWeight w) Cstar < cost lineDist P (lineWeight w) Y }
    have hprob_eq : ((kLineMeansPP P hP w ∅ (1 + t)).toOuterMeasure E).toReal =
        pmfExpect (kLineMeansPP P hP w ∅ (1 + t)) (E.indicator 1) := by
      rw [pmf_toOuterMeasure_toReal_eq_sum _ (clusteringPPSupport P ∅)
          (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ (1 + t)),
        pmfExpect_eq_sum _ _ (clusteringPPSupport P ∅)
          (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ (1 + t))]
    rw [hprob_eq, h1t]
    have hTsupp : ∀ Z ∈ clusteringPPSupport P ∅, ∀ Y, Y ∉ clusteringPPSupport P ∅ →
        clusteringPP P hP (lineWeight w) lineDist Z t Y = 0 := by
      intro Z hZ Y hY
      rw [mem_clusteringPPSupport] at hZ
      obtain ⟨A, hAP, rfl⟩ := hZ
      rw [Finset.empty_union]
      by_contra hne
      obtain ⟨-, h2, -, -⟩ := clusteringPP_support_props P hP (lineWeight w) lineDist t A Y
        (Function.mem_support.mpr hne)
      apply hY
      rw [mem_clusteringPPSupport]
      refine ⟨Y, ?_, Finset.empty_union Y⟩
      intro z hz
      rcases Finset.mem_union.mp (h2 hz) with hzA | hzP
      · exact hAP hzA
      · exact hzP
    rw [pmfExpect_bind_of_finSupport _ _ _ (clusteringPPSupport P ∅)
      (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ 1)
      (clusteringPPSupport P ∅) hTsupp]
    rw [pmfExpect_eq_sum _ _ (clusteringPPSupport P ∅)
      (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ 1)]
    calc ∑ X ∈ clusteringPPSupport P ∅,
          (kLineMeansPP P hP w ∅ 1 X).toReal *
            pmfExpect (clusteringPP P hP (lineWeight w) lineDist X t) (E.indicator 1)
        ≤ ∑ X ∈ clusteringPPSupport P ∅, (kLineMeansPP P hP w ∅ 1 X).toReal * δ := by
          refine Finset.sum_le_sum fun X _ ↦ ?_
          by_cases h0 : kLineMeansPP P hP w ∅ 1 X = 0
          · simp [h0]
          · have hXne : X.Nonempty :=
              (clusteringPP_support_props P hP (lineWeight w) lineDist 1 ∅ X
                (Function.mem_support.mpr h0)).2.2.2 le_rfl
            have hX_eq : pmfExpect (clusteringPP P hP (lineWeight w) lineDist X t)
                (E.indicator 1) =
                ((clusteringPP P hP (lineWeight w) lineDist X t).toOuterMeasure E).toReal := by
              rw [pmf_toOuterMeasure_toReal_eq_sum _ (clusteringPPSupport P X)
                  (clusteringPP_apply_eq_zero_of_not_mem P hP (lineWeight w) lineDist X t),
                pmfExpect_eq_sum _ _ (clusteringPPSupport P X)
                  (clusteringPP_apply_eq_zero_of_not_mem P hP (lineWeight w) lineDist X t)]
            rw [hX_eq]
            have htail := clusteringPP_bicriteria_tail (lineDist_isTwoDistance (d := d)) P hP
              hwL hCne hXne t
            have h64 : (16 : ℝ) * 2 ^ 2 = 64 := by norm_num
            rw [h64] at htail
            have hpow_le : (2 : ℝ) ^ Cstar.card ≤ (2 : ℝ) ^ m :=
              pow_le_pow_right₀ (by norm_num) hCcard
            have hle_δ : ((clusteringPP P hP (lineWeight w) lineDist X t).toOuterMeasure E).toReal ≤
                δ :=
              htail.trans ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hexp_le)
            exact mul_le_mul_of_nonneg_left hle_δ ENNReal.toReal_nonneg
      _ = (∑ X ∈ clusteringPPSupport P ∅, (kLineMeansPP P hP w ∅ 1 X).toReal) * δ :=
          (Finset.sum_mul _ _ _).symm
      _ = δ := by
          rw [pmf_sum_toReal_eq_one _ _ (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ 1), one_mul]
  have hfail_optAmb :
      ((kLineMeansPP P hP w ∅ (1 + t)).toOuterMeasure
        { Y | 64 * optAmbient lineDist P (lineWeight w) m <
          cost lineDist P (lineWeight w) Y }).toReal ≤ δ := by
    let S := clusteringPPSupport P ∅
    let F := S.filter fun Y ↦
      64 * optAmbient lineDist P (lineWeight w) m < cost lineDist P (lineWeight w) Y
    by_cases hF : F.Nonempty
    · obtain ⟨Ymin, hYmin, hmin⟩ :=
        Finset.exists_mem_eq_inf' hF (fun Y ↦ cost lineDist P (lineWeight w) Y)
      have hgap : 64 * optAmbient lineDist P (lineWeight w) m <
          cost lineDist P (lineWeight w) Ymin := (Finset.mem_filter.mp hYmin).2
      have hlt : optAmbient lineDist P (lineWeight w) m <
          cost lineDist P (lineWeight w) Ymin / 64 := by linarith
      have ⟨p0, _⟩ := hP
      obtain ⟨Cstar, hCne, hCcard, hc0_lt⟩ := exists_lt_of_optAmbient_lt
        ⟨{p0}, Finset.singleton_nonempty p0, by simp [hm]⟩ hlt
      have hsub :
          ((kLineMeansPP P hP w ∅ (1 + t)).toOuterMeasure
            { Y | 64 * optAmbient lineDist P (lineWeight w) m <
              cost lineDist P (lineWeight w) Y }).toReal ≤
          ((kLineMeansPP P hP w ∅ (1 + t)).toOuterMeasure
            { Y | 64 * cost lineDist P (lineWeight w) Cstar <
              cost lineDist P (lineWeight w) Y }).toReal := by
        rw [pmf_toOuterMeasure_toReal_eq_sum _ S
            (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ (1 + t)),
          pmf_toOuterMeasure_toReal_eq_sum _ S
            (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ (1 + t))]
        refine Finset.sum_le_sum fun Y hYS ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hY : Y ∈ { Y | 64 * optAmbient lineDist P (lineWeight w) m <
            cost lineDist P (lineWeight w) Y }
        · have hYF : Y ∈ F := Finset.mem_filter.mpr ⟨hYS, hY⟩
          have hYge : cost lineDist P (lineWeight w) Ymin ≤ cost lineDist P (lineWeight w) Y := by
            rw [← hmin]; exact Finset.inf'_le _ hYF
          have hYC : Y ∈ { Y | 64 * cost lineDist P (lineWeight w) Cstar <
              cost lineDist P (lineWeight w) Y } := by
            change 64 * cost lineDist P (lineWeight w) Cstar < cost lineDist P (lineWeight w) Y
            linarith
          rw [Set.indicator_of_mem hY, Set.indicator_of_mem hYC]
        · rw [Set.indicator_of_notMem hY]
          by_cases hYC : Y ∈ { Y | 64 * cost lineDist P (lineWeight w) Cstar <
              cost lineDist P (lineWeight w) Y }
          · simp [Set.indicator_of_mem hYC]
          · simp [Set.indicator_of_notMem hYC]
      exact hsub.trans (hfail_le_of_centers Cstar hCne hCcard)
    · have hzero :
          ((kLineMeansPP P hP w ∅ (1 + t)).toOuterMeasure
            { Y | 64 * optAmbient lineDist P (lineWeight w) m <
              cost lineDist P (lineWeight w) Y }).toReal = 0 := by
        rw [pmf_toOuterMeasure_toReal_eq_sum _ S
          (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ (1 + t))]
        refine Finset.sum_eq_zero fun Y hYS ↦ ?_
        have hnot : Y ∉ { Y | 64 * optAmbient lineDist P (lineWeight w) m <
            cost lineDist P (lineWeight w) Y } := fun h ↦ hF ⟨Y, Finset.mem_filter.mpr ⟨hYS, h⟩⟩
        simp [Set.indicator_of_notMem hnot]
      rw [hzero]
      exact hδ0.le
  have hopt_chain : 64 * optAmbient lineDist P (lineWeight w) m ≤ 128 * opt0 P w m 1 := by
    have h1 := optAmbient_lineDist_le_optLine hd hm P hw
    have h2 := (lemma_2app_opt hd hm hw).2
    linarith
  have hcompl_add := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (kLineMeansPP P hP w ∅ (1 + t))
    { Y | 64 * optAmbient lineDist P (lineWeight w) m < cost lineDist P (lineWeight w) Y }
  have hgood_prob : 1 - δ ≤ ((kLineMeansPP P hP w ∅ (1 + t)).toOuterMeasure
      { Y | cost lineDist P (lineWeight w) Y ≤
        64 * optAmbient lineDist P (lineWeight w) m }).toReal := by
    have hceq : { Y | 64 * optAmbient lineDist P (lineWeight w) m <
        cost lineDist P (lineWeight w) Y }ᶜ =
      { Y | cost lineDist P (lineWeight w) Y ≤ 64 * optAmbient lineDist P (lineWeight w) m } := by
      ext Y; simp [not_lt]
    rw [hceq] at hcompl_add
    linarith
  refine hgood_prob.trans ?_
  rw [pmf_toOuterMeasure_toReal_eq_sum _ (clusteringPPSupport P ∅)
      (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ (1 + t)),
    pmf_toOuterMeasure_toReal_eq_sum _ (clusteringPPSupport P ∅)
      (kLineMeansPP_apply_eq_zero_of_not_mem P hP w ∅ (1 + t))]
  refine Finset.sum_le_sum fun Y _ ↦ ?_
  by_cases h0 : kLineMeansPP P hP w ∅ (1 + t) Y = 0
  · simp [h0]
  · have hmem : Y ∈ (kLineMeansPP P hP w ∅ (1 + t)).support := Function.mem_support.mpr h0
    have hYne : Y.Nonempty :=
      (clusteringPP_support_props P hP (lineWeight w) lineDist (1 + t) ∅ Y hmem).2.2.2 (by omega)
    have hYnz : ∀ q ∈ Y, q ≠ 0 :=
      kLineMeansPP_support_nonzero hP w hPnz ∅ (by simp) (1 + t) hmem
    have hcost_le := cost0_linesOfCenters_le_cost_lineDist hd P hw hYne hYnz
    by_cases hE1 : Y ∈ { Y | cost lineDist P (lineWeight w) Y ≤
        64 * optAmbient lineDist P (lineWeight w) m }
    · have hE1' : cost lineDist P (lineWeight w) Y ≤
          64 * optAmbient lineDist P (lineWeight w) m := hE1
      have hE2 : Y ∈ { Y | cost0 P w (linesOfCenters hd Y) ≤ 128 * opt0 P w m 1 } :=
        hcost_le.trans (hE1'.trans hopt_chain)
      rw [Set.indicator_of_mem hE1, Set.indicator_of_mem hE2]
    · rw [Set.indicator_of_notMem hE1, mul_zero]
      refine mul_nonneg ENNReal.toReal_nonneg ?_
      by_cases hE2 : Y ∈ { Y | cost0 P w (linesOfCenters hd Y) ≤ 128 * opt0 P w m 1 }
      · simp [Set.indicator_of_mem hE2]
      · simp [Set.indicator_of_notMem hE2]

end Papers.arxiv_2011_13476
