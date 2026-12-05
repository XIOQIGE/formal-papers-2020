module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2012_07933.Problem
public import Papers.arxiv_2012_07933.ProphetBound
public import Papers.arxiv_2012_07933.Regularity
public import Papers.arxiv_2012_07933.ResourceIndepATP2
public import Papers.arxiv_2012_07933.ResourceIndepBound
public import Papers.arxiv_2012_07933.Sensitivity
public import Papers.arxiv_2012_07933.Thresholds

/-!
# Direct Threshold Convexity and Sensitivity Wrappers for `subLPThreshold` and `sharedThreshold`

This module specializes the threshold convexity and second-order sensitivity estimates from
`Sensitivity` directly to the paper's sub-LP thresholds `subLPThreshold` (`\eqref{up2}`) and
shared resource-independent threshold `sharedThreshold` (`\eqref{TR3}`).

## Main declarations

* `convexOn_inv_subLPThreshold`: Lemma `\ref{newlemma1}` expressed directly in terms of
  `subLPThreshold` as a function of coordinate `subLPOrder M i k` for `k ≤ j`.
* `cdfExt_subLPThreshold_sub_le`: Lemma `\ref{newlemma2}` (`\eqref{sep04}`) expressed directly in
  terms of `subLPThreshold` under the boundary condition `subLPThreshold ≤ ENNReal.ofReal ωbar`.
* `convexOn_inv_sharedThreshold`: Lemma `\ref{aplemma2}` expressed directly in terms of
  `sharedThreshold` as a function of capacity coordinate `c j`.

## Source correspondence

* Section 3.2 and Appendix D, Lemma `\ref{newlemma1}` and Lemma `\ref{newlemma2}` (`\eqref{sep04}`):
  `convexOn_inv_subLPThreshold`, `cdfExt_subLPThreshold_sub_le`.
* Appendix F, Lemma `\ref{aplemma2}`: `convexOn_inv_sharedThreshold`.

## Formalization notes

See `Papers/arxiv-2012.07933/Errata.lean` for counterexamples demonstrating why the upper cutoff
conditions (`≤ intSize ... ωbar` / `≤ ENNReal.ofReal ωbar`) are necessary.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_07933

private lemma subLPCapTarget_update_eq {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {rem : ℕ} (hrem : rem ≠ 0) (cRow : Fin m → ℝ)
    {j k : Fin m} (hkj : k ≤ j) (x : ℝ) :
    let s := (∑ t : Fin m,
        if t.1 < j.1 + 1 ∧ t ≠ k then cRow (subLPOrder M i t) / M.b i (subLPOrder M i t) else 0) /
      ((rem : ℝ) * M.p i)
    let scale := 1 / ((rem : ℝ) * M.p i * M.b i (subLPOrder M i k))
    subLPCapTarget M i rem (Function.update cRow (subLPOrder M i k) x) (j.1 + 1) =
      s + scale * x := by
  classical
  have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp)
  have hrem_pos : (0 : ℝ) < rem := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrem)
  have hb_pos : 0 < M.b i (subLPOrder M i k) := M.b_pos i _
  have hk_lt : k.1 < j.1 + 1 := Nat.lt_succ_of_le hkj
  rw [subLPCapTarget_def]
  have hsplit : ∑ t : Fin m, (if t.1 < j.1 + 1 then
        Function.update cRow (subLPOrder M i k) x (subLPOrder M i t) /
          M.b i (subLPOrder M i t) else 0) =
      (∑ t : Fin m, if t.1 < j.1 + 1 ∧ t ≠ k then
        cRow (subLPOrder M i t) / M.b i (subLPOrder M i t) else 0) +
        x / M.b i (subLPOrder M i k) := by
    have hpt : ∀ t : Fin m, (if t.1 < j.1 + 1 then
          Function.update cRow (subLPOrder M i k) x (subLPOrder M i t) /
            M.b i (subLPOrder M i t) else 0) =
        (if t.1 < j.1 + 1 ∧ t ≠ k then
          cRow (subLPOrder M i t) / M.b i (subLPOrder M i t) else 0) +
          if t = k then x / M.b i (subLPOrder M i k) else 0 := fun t ↦ by
      by_cases ht : t = k
      · subst ht; simp [hk_lt, Function.update_self]
      · have hne : subLPOrder M i t ≠ subLPOrder M i k := fun h ↦ ht ((subLPOrder M i).injective h)
        by_cases hlt : t.1 < j.1 + 1
        · simp [ht, hlt]
        · simp [ht, hlt]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  rw [hsplit]
  dsimp only
  field_simp [hp_pos.ne', hrem_pos.ne', hb_pos.ne']

/-- Under `IsTypicalClass`, `M.p i ≠ 0`, `rem ≠ 0`, `0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar`,
and `k ≤ j`, the reciprocal sub-LP threshold
`c ↦ ((subLPThreshold M i rem (Function.update cRow (subLPOrder M i k) c) (j.1 + 1)).toReal)⁻¹`
is convex on the region where the capacity target lies in
`(0, intSize (M.sizeLaw i) ωbar]`. -/
theorem convexOn_inv_subLPThreshold {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {rem : ℕ} (hrem : rem ≠ 0)
    {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : IsTypicalClass (M.sizeLaw i) f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    (cRow : Fin m → ℝ) (j k : Fin m) (hkj : k ≤ j) :
    ConvexOn ℝ
      {c : ℝ |
        0 < subLPCapTarget M i rem (Function.update cRow (subLPOrder M i k) c) (j.1 + 1) ∧
        subLPCapTarget M i rem (Function.update cRow (subLPOrder M i k) c) (j.1 + 1) ≤
          intSize (M.sizeLaw i) ωbar}
      (fun c : ℝ ↦
        ((subLPThreshold M i rem (Function.update cRow (subLPOrder M i k) c)
          (j.1 + 1)).toReal)⁻¹) := by
  let s := (∑ t : Fin m,
      if t.1 < j.1 + 1 ∧ t ≠ k then cRow (subLPOrder M i t) / M.b i (subLPOrder M i t) else 0) /
    ((rem : ℝ) * M.p i)
  let scale := 1 / ((rem : ℝ) * M.p i * M.b i (subLPOrder M i k))
  have hshift := convexOn_inv_thresholdFun_shift hTyp hω s scale
  have hdom :
      {c : ℝ |
        0 < subLPCapTarget M i rem (Function.update cRow (subLPOrder M i k) c) (j.1 + 1) ∧
        subLPCapTarget M i rem (Function.update cRow (subLPOrder M i k) c) (j.1 + 1) ≤
          intSize (M.sizeLaw i) ωbar} =
      {c : ℝ | 0 < s + scale * c ∧ s + scale * c ≤ intSize (M.sizeLaw i) ωbar} := by
    ext c
    simp only [Set.mem_ofPred_eq, subLPCapTarget_update_eq M hp hrem cRow hkj c]
    rfl
  rw [hdom]
  refine hshift.congr fun c _ ↦ ?_
  rw [subLPThreshold_eq_thresholdFun M hp hrem _ (Nat.succ_ne_zero j.1),
    subLPCapTarget_update_eq M hp hrem cRow hkj c]

/-- Under `IsTypicalClass`, `M.p i ≠ 0`, `rem ≠ 0`, `0 ≤ cRow`, `0 < cRow (subLPOrder M i k)`,
`k ≤ j`, and `subLPThreshold M i rem cRow (j.1 + 1) ≤ ENNReal.ofReal ωbar`, for any
`u ∈ [0, cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)]`, the CDF drop after deducting
`M.b i (subLPOrder M i k) * u` from `cRow (subLPOrder M i k)` satisfies the quadratic second-order
sensitivity bound. -/
theorem cdfExt_subLPThreshold_sub_le {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {rem : ℕ} (hrem : rem ≠ 0)
    {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : IsTypicalClass (M.sizeLaw i) f ωbar lam gam1 gam2)
    {cRow : Fin m → ℝ} (hc : ∀ t, 0 ≤ cRow t)
    (j k : Fin m) (hkj : k ≤ j) (hc_pos : 0 < cRow (subLPOrder M i k))
    (hbound : subLPThreshold M i rem cRow (j.1 + 1) ≤ ENNReal.ofReal ωbar)
    {u : ℝ} (hu : u ∈ Set.Icc 0 (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k))) :
    cdfExt (M.sizeLaw i) (subLPThreshold M i rem cRow (j.1 + 1)) -
        cdfExt (M.sizeLaw i)
          (subLPThreshold M i rem
            (Function.update cRow (subLPOrder M i k)
              (cRow (subLPOrder M i k) - M.b i (subLPOrder M i k) * u))
            (j.1 + 1)) ≤
      (typicalM lam gam1 gam2 - 1) * u ^ 2 /
          ((cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)) *
            M.p i * (rem : ℝ) * (subLPThreshold M i rem cRow (j.1 + 1)).toReal) +
        u / (M.p i * (rem : ℝ) * (subLPThreshold M i rem cRow (j.1 + 1)).toReal) := by
  have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp)
  have hrem_pos : (0 : ℝ) < rem := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrem)
  have hden_pos : 0 < (rem : ℝ) * M.p i := mul_pos hrem_pos hp_pos
  let scale : ℝ := 1 / ((rem : ℝ) * M.p i)
  let s_rem : ℝ := ∑ t : Fin m,
    if t.1 < j.1 + 1 ∧ t ≠ k then cRow (subLPOrder M i t) / M.b i (subLPOrder M i t) else 0
  let a : ℝ := cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)
  have hs_nn : 0 ≤ s_rem := Finset.sum_nonneg fun t _ ↦ by
    split_ifs
    · exact div_nonneg (hc _) (M.b_pos i _).le
    · exact le_rfl
  have ha_pos : 0 < a := div_pos hc_pos (M.b_pos i _)
  have hscale_pos : 0 < scale := one_div_pos.mpr hden_pos
  have hcap1 : subLPCapTarget M i rem cRow (j.1 + 1) = scale * (s_rem + a) := by
    have hupd := subLPCapTarget_update_eq M hp hrem cRow hkj (cRow (subLPOrder M i k))
    rw [Function.update_eq_self] at hupd
    rw [hupd]
    dsimp only [scale, s_rem, a]
    field_simp [hp_pos.ne', hrem_pos.ne', (M.b_pos i (subLPOrder M i k)).ne']
  have hcap2 :
      subLPCapTarget M i rem
          (Function.update cRow (subLPOrder M i k)
            (cRow (subLPOrder M i k) - M.b i (subLPOrder M i k) * u))
          (j.1 + 1) =
        scale * (s_rem + a - u) := by
    have hupd := subLPCapTarget_update_eq M hp hrem cRow hkj
      (cRow (subLPOrder M i k) - M.b i (subLPOrder M i k) * u)
    rw [hupd]
    dsimp only [scale, s_rem, a]
    field_simp [hp_pos.ne', hrem_pos.ne', (M.b_pos i (subLPOrder M i k)).ne']
    ring
  have hth1 : subLPThreshold M i rem cRow (j.1 + 1) =
      thresholdFun (M.sizeLaw i) (scale * (s_rem + a)) := by
    rw [subLPThreshold_eq_thresholdFun M hp hrem cRow (Nat.succ_ne_zero j.1), hcap1]
  have hth2 :
      subLPThreshold M i rem
          (Function.update cRow (subLPOrder M i k)
            (cRow (subLPOrder M i k) - M.b i (subLPOrder M i k) * u))
          (j.1 + 1) =
        thresholdFun (M.sizeLaw i) (scale * (s_rem + a - u)) := by
    rw [subLPThreshold_eq_thresholdFun M hp hrem _ (Nat.succ_ne_zero j.1), hcap2]
  have hsens := cdfExt_thresholdFun_sub_le hTyp hs_nn ha_pos hscale_pos (hth1 ▸ hbound) hu
  rw [← hth1, ← hth2] at hsens
  refine hsens.trans_eq ?_
  dsimp only [scale, a]
  ring_nf

/-- Under `0 < m`, resource independence, `rem ≠ 0`, `IsTypicalClass`,
`0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar`, and an active positive-reward type
`∃ i, 0 < M.p i ∧ 0 < rVal i`, the reciprocal shared threshold
`x ↦ ((sharedThreshold M rVal rem (Function.update c j x)).toReal)⁻¹` is convex on the capacity
region where `(∑ t, Function.update c j x t) / rem` lies in
`(0, sharedIntSize M rVal (ωbar / maxReward rVal)]`. -/
theorem convexOn_inv_sharedThreshold {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (hm : 0 < m) (hr : IsResourceIndep M rVal) {rem : ℕ} (hrem : rem ≠ 0)
    {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    (hpos : ∃ i, 0 < M.p i ∧ 0 < rVal i) (c : Fin m → ℝ) (j : Fin m) :
    ConvexOn ℝ
      {x : ℝ |
        0 < (∑ t, Function.update c j x t) / (rem : ℝ) ∧
        (∑ t, Function.update c j x t) / (rem : ℝ) ≤
          sharedIntSize M rVal (ωbar / maxReward rVal)}
      (fun x : ℝ ↦ ((sharedThreshold M rVal rem (Function.update c j x)).toReal)⁻¹) := by
  have hr_nn := rVal_nonneg_of_isResourceIndep hr hm
  obtain ⟨i₀, hpi₀, hi₀⟩ := hpos
  have hrMax_pos : 0 < maxReward rVal := maxReward_pos rVal ⟨i₀, hi₀⟩
  let s : ℝ := (∑ t ∈ Finset.univ.erase j, c t) / (rem : ℝ)
  let scale : ℝ := 1 / (rem : ℝ)
  have hsum_upd : ∀ x : ℝ, (∑ t, Function.update c j x t) / (rem : ℝ) = s + scale * x := by
    intro x
    have hsum : ∑ t, Function.update c j x t = (∑ t ∈ Finset.univ.erase j, c t) + x := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update c j x) (Finset.mem_univ j),
        Function.update_self, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun t ht ↦ Function.update_of_ne (Finset.ne_of_mem_erase ht) x c
    rw [hsum]
    dsimp only [s, scale]
    ring
  have hshift := convexOn_inv_weightedThreshold_shift M.p_nonneg hr_nn ⟨i₀, hpi₀, hi₀⟩ hTyp hω
    hrMax_pos (le_maxReward rVal) s scale
  have hdom :
      {x : ℝ |
        0 < (∑ t, Function.update c j x t) / (rem : ℝ) ∧
        (∑ t, Function.update c j x t) / (rem : ℝ) ≤
          sharedIntSize M rVal (ωbar / maxReward rVal)} =
      {x : ℝ | 0 < s + scale * x ∧
        s + scale * x ≤ weightedIntSize M.p rVal M.sizeLaw (ωbar / maxReward rVal)} := by
    ext x
    simp only [Set.mem_ofPred_eq, hsum_upd x, sharedIntSize_eq_weightedIntSize]
  rw [hdom]
  refine hshift.congr fun x _ ↦ ?_
  rw [sharedThreshold_eq_weightedThreshold M rVal hrem (Function.update c j x), hsum_upd x]

end Papers.arxiv_2012_07933

end
