module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Andrea Serio, "Concrete
   method for recovering the Euler characteristic of quantum graphs", arXiv:2002.02911,
   https://arxiv.org/abs/2002.02911v2, DOI: https://doi.org/10.1088/1751-8121/ab95c1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02911.Benchmarks
public import Papers.arxiv_2002_02911.GraphModels
public import Papers.arxiv_2002_02911.OptimalOrder
public import Papers.arxiv_2002_02911.SmallLoopPerturbation
public import Papers.arxiv_2002_02911.SpectralTruncation
public import Papers.arxiv_2002_02911.TraceFormula

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Algebra.Order.Floor.Defs

/-!
# End-to-End Euler Characteristic Recovery Theorems

Formalization of Sections 3 and 4.1 of `arXiv:2002.02911v2`
(`main.tex`, lines 142, 353--491, 514--547):

- Nearest-integer exact recovery Theorem 3.1,
  strict exclusion of half-integer ties (line 374), necessity of the $\ell_{\min}$ lower bound
  via small-loop attachment (lines 142, 376--378), and Weyl upper bound on $\mathcal{L}$ from an
  edge-count cap $\overline{N}$ (line 380).
- Approximate-spectrum recovery Theorem 3.3.
- Section 4.1 cosine-power recovery for $\varphi_d$ under `IsFeasibleOrder` (Remark 3.2 and
  ).

## Source correspondence

- `main.tex`: lines 142, 353--491, 514--547.

## Formalization Notes

None (Section 3.2 uses the repaired integral bound
`abs_approxTruncatedSum_sub_truncatedSum_le_integral` leading to `maxFreqError`; see
`README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory MetricGraph Set
open scoped Real Topology

namespace Papers.arxiv_2002_02911

section NearestIntegerAndExactRecovery

private lemma round_eq_of_abs_sub_lt_half {x : ℝ} {χ : ℤ} (h : |x - (χ : ℝ)| < 1 / 2) :
    round x = χ := by
  rw [abs_sub_lt_iff] at h
  rw [round_eq, Int.floor_eq_iff]
  exact ⟨by linarith, by linarith⟩

private lemma exists_exactErrorBound_lt_half {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) (u : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ J : ℕ, exactErrorBound φ ((J : ℝ) - u) s < 1 / 2 := by
  have hlim : Tendsto (fun J : ℕ ↦ exactErrorBound φ ((J : ℝ) - u) s) atTop (𝓝 0) :=
    (tendsto_exactErrorBound_atTop_zero hφ hs).comp
      ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  exact ⟨J, hJ J le_rfl⟩

/-- Minimum eigenvalue count $J_{\min}(u, s) := \min \{J \in \mathbb{N} \mid
\mathcal{E}_\varphi(J - u, s) < 1/2\}$ (`main.tex` line 354). -/
noncomputable def minEigCountExact {T : ℝ} (φ : ℝ → ℝ) (hφ : IsAdmissibleTestFun T φ)
    (u s : ℝ) (hs : 0 < s) : ℕ := by
  classical exact Nat.find (exists_exactErrorBound_lt_half hφ u hs)

/-- Minimality and defining bound of `minEigCountExact`. -/
theorem minEigCountExact_spec {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ) (u : ℝ)
    {s : ℝ} (hs : 0 < s) :
    exactErrorBound φ ((minEigCountExact φ hφ u s hs : ℝ) - u) s < 1 / 2 ∧
      ∀ J : ℕ, exactErrorBound φ ((J : ℝ) - u) s < 1 / 2 →
        minEigCountExact φ hφ u s hs ≤ J := by
  classical
  exact ⟨Nat.find_spec (exists_exactErrorBound_lt_half hφ u hs),
    fun J hJ ↦ Nat.find_min' (exists_exactErrorBound_lt_half hφ u hs) hJ⟩

/-- Monotonicity of `exactErrorBound` in both arguments `u` (antitone) and `s` (monotone). -/
theorem exactErrorBound_le_exactErrorBound {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ)
    {u₁ u₂ s₁ s₂ : ℝ} (hu : u₁ ≤ u₂) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) :
    exactErrorBound φ u₂ s₁ ≤ exactErrorBound φ u₁ s₂ := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs
  exact ((strictAnti_exactErrorBound_fst hφ hs₁).antitone hu).trans
    ((strictMonoOn_exactErrorBound_snd hφ u₁).monotoneOn hs₁ hs₂ hs)

/-- **Theorem 3.1 (, Eq. )**: given upper bounds
$M \le \overline{M}$, $\mathcal{L} \le \overline{\mathcal{L}}$ and a positive lower bound
$0 < \underline{\ell_{\min}} \le \ell_{\min}$, taking $t = 1 / \underline{\ell_{\min}}$ and
$J \ge J_{\min}(\overline{M}, \overline{\mathcal{L}} t)$ guarantees $|S_J(t) - \chi(\Gamma)| < 1/2$
(strictly excluding half-integer ties, `main.tex` line 374) and
$\chi(\Gamma) = \mathrm{nint}[S_J(t)]$. -/
theorem thm_estimate_exact {V BEdge : Type*} [Fintype V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun 1 φ) {MBar LBar lMinUnder : ℝ}
    (hM : (Fintype.card V : ℝ) ≤ MBar) (hL : G.totalLen ≤ LBar)
    (hl_pos : 0 < lMinUnder) (hl : lMinUnder ≤ G.minOrbitLength) {J : ℕ}
    (hJ : minEigCountExact φ hφ MBar (LBar * (1 / lMinUnder))
      (mul_pos (G.totalLen_pos.trans_le hL) (one_div_pos.mpr hl_pos)) ≤ J) :
    let t : ℝ := 1 / lMinUnder
    |truncatedSum G φ J t - (G.eulerChar : ℝ)| < 1 / 2 ∧
      (∀ k : ℤ, truncatedSum G φ J t ≠ (G.eulerChar : ℝ) + (2 * k + 1) / 2) ∧
      round (truncatedSum G φ J t) = G.eulerChar := by
  intro t
  have ht_pos : 0 < t := one_div_pos.mpr hl_pos
  have ht_ge : 1 / G.minOrbitLength ≤ t := one_div_le_one_div_of_le hl_pos hl
  have hspec := eulerChar_eq_spectralSeries_rescale G hG hφ ht_ge
  have htri := abs_truncatedSum_sub_eulerChar_le G hG hφ ht_pos J
  rw [← hspec, sub_self, abs_zero, zero_add] at htri
  have hrem := abs_spectralRemainder_le_exactErrorBound G hφ J ht_pos
  have hL_pos : 0 < LBar := G.totalLen_pos.trans_le hL
  have hLt_pos : 0 < G.totalLen * t := mul_pos G.totalLen_pos ht_pos
  have hmono_par :
      exactErrorBound φ ((J : ℝ) - Fintype.card V) (G.totalLen * t) ≤
        exactErrorBound φ ((J : ℝ) - MBar) (LBar * t) :=
    exactErrorBound_le_exactErrorBound hφ (by linarith) hLt_pos
      (mul_le_mul_of_nonneg_right hL ht_pos.le)
  have hmono_J :
      exactErrorBound φ ((J : ℝ) - MBar) (LBar * t) ≤
        exactErrorBound φ ((minEigCountExact φ hφ MBar (LBar * t)
          (mul_pos hL_pos ht_pos) : ℝ) - MBar) (LBar * t) :=
    (strictAnti_exactErrorBound_fst hφ (mul_pos hL_pos ht_pos)).antitone (by
      have hJ' : (minEigCountExact φ hφ MBar (LBar * t) (mul_pos hL_pos ht_pos) : ℝ) ≤
          (J : ℝ) := by exact_mod_cast hJ
      linarith)
  have hmin_lt := (minEigCountExact_spec hφ MBar (mul_pos hL_pos ht_pos)).1
  have habs_lt : |truncatedSum G φ J t - (G.eulerChar : ℝ)| < 1 / 2 :=
    (htri.trans hrem).trans_lt ((hmono_par.trans hmono_J).trans_lt hmin_lt)
  refine ⟨habs_lt, fun k hk ↦ ?_, round_eq_of_abs_sub_lt_half habs_lt⟩
  rw [hk, add_sub_cancel_left, abs_div, abs_two] at habs_lt
  have h1 : |(2 * (k : ℝ) + 1)| < 1 := by linarith
  have h2 : (-1 : ℝ) < 2 * (k : ℝ) + 1 ∧ 2 * (k : ℝ) + 1 < 1 := abs_lt.mp h1
  have hk_neg : (-1 : ℤ) < 2 * k + 1 := by exact_mod_cast h2.1
  have hk_pos : 2 * k + 1 < (1 : ℤ) := by exact_mod_cast h2.2
  omega

/-- **Necessity of the shortest-orbit lower bound $\ell_{\min} \ge \underline{\ell_{\min}}$**
(`main.tex` lines 142, 376--378): for any connected finite rayless metric graph `G`, vertex `v₀`,
integer count `J`, test function `φ`, scaling `t > 0`, and tolerance `ε > 0`, attaching a
sufficiently small loop `η > 0` decreases the Euler characteristic by `1` while shifting the first
`J` eigenfrequencies and the truncated sum `S_J(t)` by less than `ε`. -/
theorem exists_attachLoop_eulerChar_ne_and_truncatedSum_close {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected)
    (v₀ : V) {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ) (J : ℕ) {t : ℝ} (ht : 0 < t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ η (hη : 0 < η), η < η₀ →
      (attachLoop G v₀ η hη).IsConnected ∧
      (attachLoop G v₀ η hη).eulerChar = G.eulerChar - 1 ∧
      (attachLoop G v₀ η hη).minOrbitLength ≤ η ∧
      (∀ j < J, |(attachLoop G v₀ η hη).kirchhoffEigenfreq j - G.kirchhoffEigenfreq j| < ε) ∧
      |truncatedSum (attachLoop G v₀ η hη) φ J t - truncatedSum G φ J t| < ε := by
  have hcont : Continuous (fun k : ℝ ↦ (fourierWaveReal (rescaleTestFun t φ) k).re) := by
    have hr := hφ.rescale ht
    rw [show (fun k : ℝ ↦ (fourierWaveReal (rescaleTestFun t φ) k).re) =
        fun k ↦ ∫ ℓ : ℝ, Real.cos (ℓ * k) * rescaleTestFun t φ ℓ from
      funext fun k ↦ re_fourierWaveReal_eq_integral hr.integrable k]
    refine continuous_of_dominated (bound := fun ℓ ↦ |rescaleTestFun t φ ℓ|)
      (fun k ↦ ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
        hr.continuous).aestronglyMeasurable)
      (fun k ↦ Eventually.of_forall fun ℓ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr.nonneg ℓ)]
        exact mul_le_of_le_one_left (hr.nonneg ℓ) (Real.abs_cos_le_one _))
      hr.integrable.abs (Eventually.of_forall fun ℓ ↦ by fun_prop)
  let δ : ℝ := ε / (2 * ((J : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hfin_δ : ∀ j : ℕ, ∃ ηⱼ > 0, ∀ η (hη : 0 < η), η < ηⱼ →
      |(fourierWaveReal (rescaleTestFun t φ)
          ((attachLoop G v₀ η hη).kirchhoffEigenfreq j)).re -
        (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq j)).re| < δ := by
    intro j
    obtain ⟨ρⱼ, hρⱼ_pos, hρⱼ⟩ := Metric.continuousAt_iff.mp
      (hcont.continuousAt (x := G.kirchhoffEigenfreq j)) δ hδ_pos
    obtain ⟨ηⱼ, hηⱼ_pos, hclose⟩ :=
      forall_eps_exists_attachLoop_eigenfreqs_close G hG v₀ (j + 1) ρⱼ hρⱼ_pos
    refine ⟨ηⱼ, hηⱼ_pos, fun η hη hη_lt ↦ ?_⟩
    have hj := hclose η hη hη_lt j (Nat.lt_succ_self j)
    have hdist : dist ((attachLoop G v₀ η hη).kirchhoffEigenfreq j)
        (G.kirchhoffEigenfreq j) < ρⱼ := by
      simpa [Real.dist_eq, kirchhoffEigenfreq_def, kirchhoffEigval_def] using hj
    simpa [Real.dist_eq] using hρⱼ hdist
  have hspec_all : ∃ η₁ > 0, ∀ η (hη : 0 < η), η < η₁ →
      ∀ j ∈ Finset.range J,
        |(fourierWaveReal (rescaleTestFun t φ)
            ((attachLoop G v₀ η hη).kirchhoffEigenfreq j)).re -
          (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq j)).re| < δ := by
    suffices h : ∀ N : ℕ, ∃ η₁ > 0, ∀ η (hη : 0 < η), η < η₁ →
        ∀ j ∈ Finset.range N,
          |(fourierWaveReal (rescaleTestFun t φ)
              ((attachLoop G v₀ η hη).kirchhoffEigenfreq j)).re -
            (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq j)).re| < δ from h J
    intro N
    induction N with
    | zero => exact ⟨1, zero_lt_one, fun _ _ _ _ hj ↦ by simp at hj⟩
    | succ N' ih =>
      obtain ⟨ηa, hηa, ha⟩ := ih
      obtain ⟨ηb, hηb, hb⟩ := hfin_δ N'
      refine ⟨min ηa ηb, lt_min hηa hηb, fun η hη hη_lt j hj ↦ ?_⟩
      rw [Finset.mem_range] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact ha η hη (hη_lt.trans_le (min_le_left _ _)) j (Finset.mem_range.mpr hj')
      · exact hb η hη (hη_lt.trans_le (min_le_right _ _))
  obtain ⟨η₁, hη₁, hsum_close⟩ := hspec_all
  obtain ⟨η₂, hη₂, hfreq_close⟩ := forall_eps_exists_attachLoop_eigenfreqs_close G hG v₀ J ε hε
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hη_lt ↦ ?_⟩
  refine ⟨isConnected_attachLoop G v₀ η hη hG, eulerChar_attachLoop G v₀ η hη,
    minOrbitLength_attachLoop_le G v₀ η hη, fun j hj ↦ ?_, ?_⟩
  · simpa [kirchhoffEigenfreq_def, kirchhoffEigval_def] using
      hfreq_close η hη (hη_lt.trans_le (min_le_right _ _)) j hj
  · rw [truncatedSum_def, truncatedSum_def, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_sub_distrib]
    have hsum_le :
        |∑ m ∈ Finset.range J,
          ((fourierWaveReal (rescaleTestFun t φ)
              ((attachLoop G v₀ η hη).kirchhoffEigenfreq m)).re -
            (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq m)).re)| ≤
          ∑ _m ∈ Finset.range J, δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun m hm ↦
        (hsum_close η hη (hη_lt.trans_le (min_le_left _ _)) m hm).le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    calc 2 * |∑ m ∈ Finset.range J, _|
        ≤ 2 * ((J : ℝ) * δ) := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = ε * ((J : ℝ) / ((J : ℝ) + 1)) := by dsimp [δ]; field_simp
      _ < ε * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith
      _ = ε := mul_one ε

/-- **Upper bound on total length from an edge-count bound $\overline{N}$** (`main.tex` line 380):
if $|\mathcal{E}_{\mathrm{b}}| \le \overline{N}$, then for every `1 ≤ m` (matching 1-indexed
$j \ge 2$), $\mathcal{L} \le (m + 1 + \overline{N}) \pi / k_m$. -/
theorem totalLen_le_of_card_bEdge_le {V BEdge : Type*} [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {NBar : ℝ}
    (hN : (Fintype.card BEdge : ℝ) ≤ NBar) {m : ℕ} (hm : 1 ≤ m) :
    G.totalLen ≤ ((m : ℝ) + 1 + NBar) * Real.pi / G.kirchhoffEigenfreq m := by
  have hk_pos : 0 < G.kirchhoffEigenfreq m := (G.kirchhoffEigenfreq_pos_iff hG m).mpr hm
  have hup := G.weyl_upper_kirchhoffEigenfreq m
  have hup' : G.kirchhoffEigenfreq m ≤ ((m : ℝ) + 1 + NBar) * Real.pi / G.totalLen :=
    hup.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)
      G.totalLen_pos.le)
  rw [le_div_iff₀ hk_pos]
  rw [le_div_iff₀ G.totalLen_pos] at hup'
  linarith

end NearestIntegerAndExactRecovery

section ApproximateRecovery

private lemma exists_approx_cond {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ)
    (u : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ J : ℕ, u < (J : ℝ) ∧ exactErrorBound φ ((J : ℝ) - u) s < 1 / 4 := by
  have hlim : Tendsto (fun J : ℕ ↦ exactErrorBound φ ((J : ℝ) - u) s) atTop (𝓝 0) :=
    (tendsto_exactErrorBound_atTop_zero hφ hs).comp
      ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  have hev₁ : ∀ᶠ J : ℕ in atTop, u < (J : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop u
  have hev₂ : ∀ᶠ J : ℕ in atTop, exactErrorBound φ ((J : ℝ) - u) s < 1 / 4 :=
    hlim (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨J, hJ⟩ := (hev₁.and hev₂).exists
  exact ⟨J, hJ⟩

/-- Minimum eigenvalue count $\widetilde{J}_{\min}(u, s) := \min \{J \in \mathbb{N} \mid J > u
\land \mathcal{E}_\varphi(J - u, s) < 1/4\}$ (`main.tex` line 438, Eq. ). -/
noncomputable def minEigCountApprox {T : ℝ} (φ : ℝ → ℝ) (hφ : IsAdmissibleTestFun T φ)
    (u s : ℝ) (hs : 0 < s) : ℕ := by
  classical exact Nat.find (exists_approx_cond hφ u hs)

/-- Defining specification of `minEigCountApprox`. -/
theorem minEigCountApprox_spec {T : ℝ} {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun T φ) (u : ℝ)
    {s : ℝ} (hs : 0 < s) :
    u < (minEigCountApprox φ hφ u s hs : ℝ) ∧
      exactErrorBound φ ((minEigCountApprox φ hφ u s hs : ℝ) - u) s < 1 / 4 ∧
      ∀ J : ℕ, u < (J : ℝ) → exactErrorBound φ ((J : ℝ) - u) s < 1 / 4 →
        minEigCountApprox φ hφ u s hs ≤ J := by
  classical
  have h := Nat.find_spec (exists_approx_cond hφ u hs)
  exact ⟨h.1, h.2, fun J hJu hJe ↦ Nat.find_min' (exists_approx_cond hφ u hs) ⟨hJu, hJe⟩⟩

/-- Maximum tolerated frequency measurement error $\widetilde{\delta}_{\max}(t, J) = t / (8J)$
(`main.tex` line 446, Eq. ). -/
noncomputable def maxFreqError (t : ℝ) (J : ℕ) : ℝ := t / (8 * (J : ℝ))

/-- **Theorem 3.3 (, Eq. )**: under the exact
recovery hypotheses (`M ≤ MBar`, `L ≤ LBar`, `0 < lMinUnder ≤ lMin`, `t = 1 / lMinUnder`), if
`J ≥ minEigCountApprox φ MBar (LBar * t)` and the measured eigenfrequencies `kTilde m` satisfy
`|kTilde m - G.kirchhoffEigenfreq m| ≤ δ` for all `m < J` with `0 ≤ δ ≤ maxFreqError t J`,
then `|\widetilde{S}_J(t) - \chi(\Gamma)| < 1/2` and
`\chi(\Gamma) = \mathrm{nint}[\widetilde{S}_J(t)]`. -/
theorem thm_estimate_approx {V BEdge : Type*} [Fintype V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun 1 φ) {MBar LBar lMinUnder : ℝ}
    (hM : (Fintype.card V : ℝ) ≤ MBar) (hL : G.totalLen ≤ LBar)
    (hl_pos : 0 < lMinUnder) (hl : lMinUnder ≤ G.minOrbitLength)
    (kTilde : ℕ → ℝ) {J : ℕ} {δ : ℝ}
    (hJ : minEigCountApprox φ hφ MBar (LBar * (1 / lMinUnder))
      (mul_pos (G.totalLen_pos.trans_le hL) (one_div_pos.mpr hl_pos)) ≤ J)
    (hδ_nn : 0 ≤ δ) (hδ : δ ≤ maxFreqError (1 / lMinUnder) J)
    (hk : ∀ m < J, |kTilde m - G.kirchhoffEigenfreq m| ≤ δ) :
    let t : ℝ := 1 / lMinUnder
    |approxTruncatedSum φ kTilde J t - (G.eulerChar : ℝ)| < 1 / 2 ∧
      round (approxTruncatedSum φ kTilde J t) = G.eulerChar := by
  intro t
  have ht_pos : 0 < t := one_div_pos.mpr hl_pos
  have ht_ge : 1 / G.minOrbitLength ≤ t := one_div_le_one_div_of_le hl_pos hl
  have hL_pos : 0 < LBar := G.totalLen_pos.trans_le hL
  have hLt_pos : 0 < G.totalLen * t := mul_pos G.totalLen_pos ht_pos
  have hJ_pos : 0 < J := by
    have hspec_min := (minEigCountApprox_spec hφ MBar (mul_pos hL_pos ht_pos)).1
    have hM_nn : (0 : ℝ) ≤ MBar := (Nat.cast_nonneg _).trans hM
    have hJ0 : (0 : ℝ) < (minEigCountApprox φ hφ MBar (LBar * t) (mul_pos hL_pos ht_pos) : ℝ) :=
      hM_nn.trans_lt hspec_min
    have hpos_nat : 0 < minEigCountApprox φ hφ MBar (LBar * t) (mul_pos hL_pos ht_pos) := by
      exact_mod_cast hJ0
    exact hpos_nat.trans_le hJ
  have hspec := eulerChar_eq_spectralSeries_rescale G hG hφ ht_ge
  have htri := abs_truncatedSum_sub_eulerChar_le G hG hφ ht_pos J
  rw [← hspec, sub_self, abs_zero, zero_add] at htri
  have hrem := abs_spectralRemainder_le_exactErrorBound G hφ J ht_pos
  have hmono_par :
      exactErrorBound φ ((J : ℝ) - Fintype.card V) (G.totalLen * t) ≤
        exactErrorBound φ ((J : ℝ) - MBar) (LBar * t) :=
    exactErrorBound_le_exactErrorBound hφ (by linarith) hLt_pos
      (mul_le_mul_of_nonneg_right hL ht_pos.le)
  have hmono_J :
      exactErrorBound φ ((J : ℝ) - MBar) (LBar * t) ≤
        exactErrorBound φ ((minEigCountApprox φ hφ MBar (LBar * t)
          (mul_pos hL_pos ht_pos) : ℝ) - MBar) (LBar * t) :=
    (strictAnti_exactErrorBound_fst hφ (mul_pos hL_pos ht_pos)).antitone (by
      have hJ' : (minEigCountApprox φ hφ MBar (LBar * t) (mul_pos hL_pos ht_pos) : ℝ) ≤
          (J : ℝ) := by exact_mod_cast hJ
      linarith)
  have hrem_lt : |truncatedSum G φ J t - (G.eulerChar : ℝ)| < 1 / 4 :=
    (htri.trans hrem).trans_lt
      ((hmono_par.trans hmono_J).trans_lt
        (minEigCountApprox_spec hφ MBar (mul_pos hL_pos ht_pos)).2.1)
  have happ := abs_approxTruncatedSum_sub_truncatedSum_le G hφ kTilde J ht_pos hδ_nn hk
  have hpert_le : 2 * δ * (J : ℝ) / t ≤ 1 / 4 := by
    have hJ_r : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
    calc 2 * δ * (J : ℝ) / t ≤ 2 * (t / (8 * (J : ℝ))) * (J : ℝ) / t := by
          gcongr; exact hδ
      _ = 1 / 4 := by field_simp [ht_pos.ne', hJ_r.ne']; norm_num
  have habs_lt : |approxTruncatedSum φ kTilde J t - (G.eulerChar : ℝ)| < 1 / 2 := by
    calc |approxTruncatedSum φ kTilde J t - (G.eulerChar : ℝ)|
        = |(approxTruncatedSum φ kTilde J t - truncatedSum G φ J t) +
            (truncatedSum G φ J t - (G.eulerChar : ℝ))| := by ring_nf
      _ ≤ |approxTruncatedSum φ kTilde J t - truncatedSum G φ J t| +
            |truncatedSum G φ J t - (G.eulerChar : ℝ)| := abs_add_le _ _
      _ < 1 / 4 + 1 / 4 := by linarith [happ, hrem_lt, hpert_le]
      _ = 1 / 2 := by norm_num
  exact ⟨habs_lt, round_eq_of_abs_sub_lt_half habs_lt⟩

end ApproximateRecovery

section CosinePowerRecovery

private lemma abs_spectralRemainder_cosPowTestFun_lt_remUpperBound_param {V BEdge : Type*}
    [Fintype V] [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty)
    {MBar LBar t : ℝ} (ht : 0 < t) (hM : (Fintype.card V : ℝ) ≤ MBar) (hL : G.totalLen ≤ LBar)
    (d : ℕ+) {J : ℕ} (hJ : MBar + 2 * t * LBar * (d : ℝ) < (J : ℝ)) :
    |spectralRemainder G (cosPowTestFun d) J t| < remUpperBound MBar (2 * t * LBar) d J := by
  have hd : 1 ≤ (d : ℕ) := d.pos
  have hL_pos : 0 < LBar := G.totalLen_pos.trans_le hL
  have htot_pos : 0 < G.totalLen := G.totalLen_pos
  have hLt_pos : 0 < G.totalLen * t := mul_pos htot_pos ht
  have hLBar_t_pos : 0 < LBar * t := mul_pos hL_pos ht
  have hgamma_pos : 0 < 2 * t * LBar := by positivity
  have hd_pos : (0 : ℝ) < (d : ℕ) := by exact_mod_cast hd
  have hJ_gt_M : MBar + 2 * t * LBar * (d : ℕ) < (J : ℝ) := hJ
  have ha_pos : 0 < Real.pi * ((J : ℝ) - MBar) / (LBar * t) := by
    have : 0 < (J : ℝ) - MBar := by linarith [mul_pos hgamma_pos hd_pos]
    positivity
  have ha_num_nn : 0 ≤ Real.pi * ((J : ℝ) - Fintype.card V) := by
    have : 0 < (J : ℝ) - MBar := by linarith [mul_pos hgamma_pos hd_pos]
    exact mul_nonneg Real.pi_pos.le (by linarith)
  have ha_ge : Real.pi * ((J : ℝ) - MBar) / (LBar * t) ≤
      Real.pi * ((J : ℝ) - Fintype.card V) / (G.totalLen * t) := by
    refine div_le_div₀ ha_num_nn ?_ hLt_pos (mul_le_mul_of_nonneg_right hL ht.le)
    exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  have ha_gt : 2 * Real.pi * (d : ℝ) < Real.pi * ((J : ℝ) - MBar) / (LBar * t) := by
    rw [lt_div_iff₀ hLBar_t_pos]
    nlinarith [Real.pi_pos]
  let F : ℝ → ℝ := fun k ↦
    ((d : ℕ).factorial : ℝ) ^ 2 / (2 * Real.pi * (k / (2 * Real.pi) - (d : ℕ)) ^ (2 * (d : ℕ) + 1))
  have hF_nn : ∀ x ∈ Set.Ioi (Real.pi * ((J : ℝ) - MBar) / (LBar * t)), 0 ≤ F x := by
    intro x hx
    have hx_gt : 2 * Real.pi * (d : ℝ) < x := ha_gt.trans (Set.mem_Ioi.mp hx)
    have hbase : 0 < x / (2 * Real.pi) - (d : ℕ) := by
      rw [sub_pos, lt_div_iff₀ Real.two_pi_pos]; linarith
    dsimp only [F]
    positivity
  have hF_anti_bar : AntitoneOn F (Set.Ioi (Real.pi * ((J : ℝ) - MBar) / (LBar * t))) := by
    intro x hx y hy hxy
    dsimp only [F]
    have hx_gt : 2 * Real.pi * (d : ℝ) < x := ha_gt.trans (Set.mem_Ioi.mp hx)
    have hbase_pos : 0 < x / (2 * Real.pi) - (d : ℕ) := by
      rw [sub_pos, lt_div_iff₀ Real.two_pi_pos]; linarith
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hbase_pos.le
        (sub_le_sub_right (div_le_div_of_nonneg_right hxy Real.two_pi_pos.le) _) _)
      Real.two_pi_pos.le
  have hF_anti_G := hF_anti_bar.mono (Set.Ioi_subset_Ioi ha_ge)
  have hbound_eq :
      Real.pi * ((J : ℝ) - MBar) / (LBar * t) =
        2 * Real.pi * ((J : ℝ) - MBar) / (2 * t * LBar) := by
    field_simp [ht.ne', hL_pos.ne']
  have hF_int_bar : IntegrableOn F (Set.Ioi (Real.pi * ((J : ℝ) - MBar) / (LBar * t))) := by
    rw [hbound_eq]
    exact (integral_cosPowMajorant_eq hd hgamma_pos hJ_gt_M).1
  have hF_int_G := hF_int_bar.mono_set (Set.Ioi_subset_Ioi ha_ge)
  have hF_maj : ∀ y : ℝ, G.kirchhoffEigenfreq J / t ≤ y →
      |(fourierWaveReal (cosPowTestFun d) y).re| ≤ F y := by
    intro y hy
    have hweyl := G.weyl_lower_kirchhoffEigenfreq J
    have hy_gt : 2 * Real.pi * (d : ℝ) < y := by
      have h1 : Real.pi * ((J : ℝ) - Fintype.card V) / (G.totalLen * t) ≤
          G.kirchhoffEigenfreq J / t := by
        calc Real.pi * ((J : ℝ) - Fintype.card V) / (G.totalLen * t)
            ≤ ((J : ℝ) + 1 - Fintype.card V) * Real.pi / G.totalLen / t := by
              rw [div_div, mul_comm Real.pi]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le) hLt_pos.le
          _ ≤ G.kirchhoffEigenfreq J / t := div_le_div_of_nonneg_right hweyl ht.le
      exact (ha_gt.trans_le ha_ge).trans_le (h1.trans hy)
    exact (abs_re_fourierWaveReal_le_testMajorant _ y).trans (testMajorant_cosPowTestFun_le hy_gt)
  have hrem := abs_spectralRemainder_le_of_antitone_majorant G (cosPowTestFun d) F J ht
    hF_anti_G hF_int_G hF_maj
  have hmono_int :
      (2 * G.totalLen * t / Real.pi) *
          ∫ x in Set.Ioi (Real.pi * ((J : ℝ) - Fintype.card V) / (G.totalLen * t)), F x ≤
        (2 * LBar * t / Real.pi) *
          ∫ x in Set.Ioi (Real.pi * ((J : ℝ) - MBar) / (LBar * t)), F x := by
    have hset :
        ∫ x in Set.Ioi (Real.pi * ((J : ℝ) - Fintype.card V) / (G.totalLen * t)), F x ≤
          ∫ x in Set.Ioi (Real.pi * ((J : ℝ) - MBar) / (LBar * t)), F x :=
      setIntegral_mono_set hF_int_bar
        (ae_restrict_of_forall_mem measurableSet_Ioi hF_nn)
        (Filter.EventuallySubset.of_subset (Set.Ioi_subset_Ioi ha_ge))
    exact mul_le_mul (by gcongr) hset
      (setIntegral_nonneg measurableSet_Ioi fun x hx ↦ hF_nn x (Set.Ioi_subset_Ioi ha_ge hx))
      (by positivity)
  have hrew_bar :
      (2 * LBar * t / Real.pi) *
          ∫ x in Set.Ioi (Real.pi * ((J : ℝ) - MBar) / (LBar * t)), F x =
        ((2 * t * LBar) / Real.pi) *
          ∫ x in Set.Ioi (2 * Real.pi * ((J : ℝ) - MBar) / (2 * t * LBar)), F x := by
    rw [hbound_eq]
    ring
  have h_eq_maj := (integral_cosPowMajorant_eq hd hgamma_pos hJ_gt_M).2
  have h_rem_lt :
      (((d : ℕ).factorial : ℝ) ^ 2 * (2 * t * LBar) ^ (2 * (d : ℕ) + 1)) /
          (2 * Real.pi * (d : ℕ) * ((J : ℝ) - MBar - 2 * t * LBar * (d : ℕ)) ^ (2 * (d : ℕ))) <
        remUpperBound MBar (2 * t * LBar) d J := by
    have hlt_str := Real.factorial_lt_stirling_robbins hd
    have hdiff_pos : 0 < (J : ℝ) - MBar - 2 * t * LBar * (d : ℕ) := by linarith
    have hfac_pos : (0 : ℝ) < ((d : ℕ).factorial : ℝ) := by positivity
    have hexp_pow : (((d : ℕ) : ℝ) / Real.exp 1) ^ (d : ℕ) =
        ((d : ℕ) : ℝ) ^ (d : ℕ) * Real.exp (-((d : ℕ) : ℝ)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
    have hexp_le : Real.exp (1 / (12 * ((d : ℕ) : ℝ))) ≤ Real.exp (1 / 12) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [show (1 : ℝ) ≤ (d : ℕ) from by exact_mod_cast hd]))
    have hstr_strict : ((d : ℕ).factorial : ℝ) <
        Real.sqrt (2 * Real.pi * (d : ℕ)) * ((d : ℕ) : ℝ) ^ (d : ℕ) *
          Real.exp (-((d : ℕ) : ℝ) + 1 / 12) := by
      refine hlt_str.trans_le ?_
      rw [hexp_pow, show Real.sqrt (2 * Real.pi * (d : ℕ)) *
          (((d : ℕ) : ℝ) ^ (d : ℕ) * Real.exp (-((d : ℕ) : ℝ))) *
          Real.exp (1 / (12 * ((d : ℕ) : ℝ))) =
          Real.sqrt (2 * Real.pi * (d : ℕ)) * ((d : ℕ) : ℝ) ^ (d : ℕ) * Real.exp (-((d : ℕ) : ℝ)) *
            Real.exp (1 / (12 * ((d : ℕ) : ℝ))) by ring]
      refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq ?_
      rw [Real.exp_add]; ring
    have hsq_lt : ((d : ℕ).factorial : ℝ) ^ 2 <
        (2 * Real.pi * (d : ℕ)) * ((d : ℕ) : ℝ) ^ (2 * (d : ℕ)) *
          Real.exp (-2 * ((d : ℕ) : ℝ) + 1 / 6) := by
      have hpow := pow_lt_pow_left₀ hstr_strict hfac_pos.le (by norm_num : 2 ≠ 0)
      refine hpow.trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← Real.exp_nat_mul]
      congr 2
      · rw [mul_comm (d : ℕ) 2]
      · push_cast; ring
    have hdiv_lt :
        (((d : ℕ).factorial : ℝ) ^ 2 * (2 * t * LBar) ^ (2 * (d : ℕ) + 1)) /
            (2 * Real.pi * ((d : ℕ) : ℝ) *
              ((J : ℝ) - MBar - 2 * t * LBar * (d : ℕ)) ^ (2 * (d : ℕ))) <
          ((2 * Real.pi * (d : ℕ)) * ((d : ℕ) : ℝ) ^ (2 * (d : ℕ)) *
              Real.exp (-2 * ((d : ℕ) : ℝ) + 1 / 6) * (2 * t * LBar) ^ (2 * (d : ℕ) + 1)) /
            (2 * Real.pi * ((d : ℕ) : ℝ) *
              ((J : ℝ) - MBar - 2 * t * LBar * (d : ℕ)) ^ (2 * (d : ℕ))) := by
      gcongr
    refine hdiv_lt.trans_eq ?_
    rw [remUpperBound_def,
      show ((d : ℕ) : ℝ) ^ (2 * ((d : ℕ) : ℝ)) = ((d : ℕ) : ℝ) ^ (2 * (d : ℕ)) from by
        rw [show 2 * ((d : ℕ) : ℝ) = ((2 * (d : ℕ) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
      show (2 * t * LBar) ^ (2 * ((d : ℕ) : ℝ) + 1) = (2 * t * LBar) ^ (2 * (d : ℕ) + 1) from by
        rw [show 2 * ((d : ℕ) : ℝ) + 1 = ((2 * (d : ℕ) + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast],
      show ((J : ℝ) - MBar - 2 * t * LBar * (d : ℕ)) ^ (2 * ((d : ℕ) : ℝ)) =
          ((J : ℝ) - MBar - 2 * t * LBar * (d : ℕ)) ^ (2 * (d : ℕ)) from by
        rw [show 2 * ((d : ℕ) : ℝ) = ((2 * (d : ℕ) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]]
    have hpi_d : (2 * Real.pi * ((d : ℕ) : ℝ)) ≠ 0 := by positivity
    have hdiff_pow : ((J : ℝ) - MBar - 2 * t * LBar * (d : ℕ)) ^ (2 * (d : ℕ)) ≠ 0 :=
      pow_ne_zero _ hdiff_pos.ne'
    field_simp [hpi_d, hdiff_pow]
  have h_chain := (hrem.trans hmono_int).trans ((le_of_eq hrew_bar).trans h_eq_maj.le)
  exact h_chain.trans_lt h_rem_lt

/-- **Eq.  (`main.tex` lines 514--522)**: for `d : ℕ+`, `t > 0`, and
`|V| + 2 t \mathcal{L} d < J`, $|R_{d, J}(t)| \le \varepsilon(|V|, 2 t \mathcal{L}, d, J)$. -/
theorem abs_spectralRemainder_cosPowTestFun_le_remUpperBound {V BEdge : Type*} [Fintype V]
    [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) {t : ℝ} (ht : 0 < t)
    (d : ℕ+) {J : ℕ} (hJ : (Fintype.card V : ℝ) + 2 * t * G.totalLen * (d : ℝ) < (J : ℝ)) :
    |spectralRemainder G (cosPowTestFun d) J t| ≤
      remUpperBound (Fintype.card V) (2 * t * G.totalLen) d J :=
  (abs_spectralRemainder_cosPowTestFun_lt_remUpperBound_param G ht le_rfl le_rfl d hJ).le

/-- **Exact and approximate Section 4.1 recovery with $\varphi_d$** (`main.tex` lines 514--528):
for `G` connected with `|V| ≤ MBar`, `totalLen ≤ LBar`, `0 < lMinUnder ≤ minOrbitLength`,
`t = 1 / lMinUnder`, `ρ = 2 * t * LBar`, and any feasible `(d, J)` with `εBar < 1/2`:
1. Exact recovery yields `|S_J(t) - χ(G)| < 1/2` and `round (S_J(t)) = χ(G)`.
2. When `εBar ≤ 1/4` and approximate eigenfrequencies satisfy `|kTilde m - k_m| ≤ δ` with
   `0 ≤ δ ≤ maxFreqError t J`, `|S̃_J(t) - χ(G)| < 1/2` and `round (S̃_J(t)) = χ(G)`. -/
theorem recovery_cosPowTestFun_of_isFeasibleOrder {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected)
    {MBar LBar lMinUnder εBar : ℝ} (hM : (Fintype.card V : ℝ) ≤ MBar) (hL : G.totalLen ≤ LBar)
    (hl_pos : 0 < lMinUnder) (hl : lMinUnder ≤ G.minOrbitLength) (_hε_pos : 0 < εBar)
    (hε_lt : εBar < 1 / 2) (d : ℕ+) {J : ℕ}
    (hfeas : IsFeasibleOrder MBar (2 * (1 / lMinUnder) * LBar) εBar d J) :
    let t : ℝ := 1 / lMinUnder
    |truncatedSum G (cosPowTestFun d) J t - (G.eulerChar : ℝ)| < 1 / 2 ∧
      round (truncatedSum G (cosPowTestFun d) J t) = G.eulerChar ∧
      (εBar ≤ 1 / 4 → ∀ kTilde : ℕ → ℝ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ maxFreqError t J →
        (∀ m < J, |kTilde m - G.kirchhoffEigenfreq m| ≤ δ) →
        |approxTruncatedSum (cosPowTestFun d) kTilde J t - (G.eulerChar : ℝ)| < 1 / 2 ∧
          round (approxTruncatedSum (cosPowTestFun d) kTilde J t) = G.eulerChar) := by
  intro t
  have ht_pos : 0 < t := one_div_pos.mpr hl_pos
  have ht_ge : 1 / G.minOrbitLength ≤ t := one_div_le_one_div_of_le hl_pos hl
  have hadm := isAdmissibleTestFun_cosPowTestFun d.pos
  have hspec := eulerChar_eq_spectralSeries_rescale G hG hadm ht_ge
  have htri := abs_truncatedSum_sub_eulerChar_le G hG hadm ht_pos J
  rw [← hspec, sub_self, abs_zero, zero_add] at htri
  obtain ⟨hdom, hrem_ub⟩ := (isFeasibleOrder_def _ _ _ _ _).mp hfeas
  have hrem := abs_spectralRemainder_cosPowTestFun_lt_remUpperBound_param G ht_pos hM hL d hdom
  have hS_lt : |truncatedSum G (cosPowTestFun d) J t - (G.eulerChar : ℝ)| < εBar :=
    htri.trans_lt (hrem.trans_le hrem_ub)
  refine ⟨hS_lt.trans hε_lt, round_eq_of_abs_sub_lt_half (hS_lt.trans hε_lt), ?_⟩
  intro hε_quarter kTilde δ hδ_nn hδ hk
  have hJ_pos : 0 < J := by
    have hM_nn : (0 : ℝ) ≤ MBar := (Nat.cast_nonneg _).trans hM
    have hL_pos : 0 < LBar := G.totalLen_pos.trans_le hL
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
    have hJ0 : (0 : ℝ) < (J : ℝ) := lt_of_le_of_lt (by positivity) hdom
    exact_mod_cast hJ0
  have hJ_r : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
  have happ := abs_approxTruncatedSum_sub_truncatedSum_le G hadm kTilde J ht_pos hδ_nn hk
  have hpert_le : 2 * δ * (J : ℝ) / t ≤ 1 / 4 := by
    calc 2 * δ * (J : ℝ) / t ≤ 2 * (t / (8 * (J : ℝ))) * (J : ℝ) / t := by
          gcongr; exact hδ
      _ = 1 / 4 := by field_simp [ht_pos.ne', hJ_r.ne']; norm_num
  have habs_lt : |approxTruncatedSum (cosPowTestFun d) kTilde J t - (G.eulerChar : ℝ)| < 1 / 2 := by
    calc |approxTruncatedSum (cosPowTestFun d) kTilde J t - (G.eulerChar : ℝ)|
        = |(approxTruncatedSum (cosPowTestFun d) kTilde J t -
              truncatedSum G (cosPowTestFun d) J t) +
            (truncatedSum G (cosPowTestFun d) J t - (G.eulerChar : ℝ))| := by ring_nf
      _ ≤ |approxTruncatedSum (cosPowTestFun d) kTilde J t -
              truncatedSum G (cosPowTestFun d) J t| +
            |truncatedSum G (cosPowTestFun d) J t - (G.eulerChar : ℝ)| := abs_add_le _ _
      _ < 1 / 4 + 1 / 4 := by linarith [happ, hS_lt, hε_quarter, hpert_le]
      _ = 1 / 2 := by norm_num
  exact ⟨habs_lt, round_eq_of_abs_sub_lt_half habs_lt⟩

end CosinePowerRecovery

end Papers.arxiv_2002_02911
