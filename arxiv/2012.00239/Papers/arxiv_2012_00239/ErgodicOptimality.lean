module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi, Mohammad M. Baharloo, Amir
   G. Aghdam, "Optimal Distributed Control for Leader-Follower Networks: A Scalable Design",
   arXiv:2012.00239 (v1), https://arxiv.org/abs/2012.00239. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00239.InfiniteHorizonDiscounted

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Infinite-Horizon Ergodic Average-Cost Optimality for Leader-Follower Networks

Complete $\beta = 1$ ergodic average-cost optimality for the stationary distributed feedback
strategy `infOptimalStrategy` of Arabneydi, Baharloo, and Aghdam (2020) in Lean with standard
axioms. Discrete time stages are zero-indexed in `ℕ`.

## Main declarations

- Closed-loop boundedness & exact optimal ergodic value:
  `bounded_infOptimalStrategy_infStageQuadValue`,
  `decentralizedErgodicCost_infOptimalStrategy_eq_limsup_noise`,
  `decentralizedErgodicCostENNReal_infOptimalStrategy_eq_limsup_noise`.
- Unconditional ergodic optimality (Theorem 2B):
  `infOptimalStrategy_ergodic_le_centralized_real`,
  `infOptimalStrategy_ergodic_le_centralized`,
  `infOptimalStrategy_ergodic_le_decentralized`,
  `infOptimalStrategy_ergodic_le_decentralized_real`.
- Cesàro-limit specializations for convergent or stationary noise traces:
  `decentralizedErgodicCost_infOptimalStrategy_of_tendsto`,
  `decentralizedErgodicCostENNReal_infOptimalStrategy_of_tendsto`,
  `decentralizedErgodicCost_infOptimalStrategy_of_eq`,
  `decentralizedErgodicCostENNReal_infOptimalStrategy_of_eq`,
  `infOptimalStrategy_ergodic_le_centralized_of_tendsto`,
  `infOptimalStrategy_ergodic_le_decentralized_of_tendsto`.

## Source correspondence

From `final1.tex` (`arXiv:2012.00239v1`, Section IV `\ref{sec:inf}`):
- Theorem 2 (`\ref{thm:inf}`), undiscounted ($\beta = 1$) ergodic average-cost regime:
  `bounded_infOptimalStrategy_infStageQuadValue`,
  `decentralizedErgodicCost_infOptimalStrategy_eq_limsup_noise`,
  `decentralizedErgodicCostENNReal_infOptimalStrategy_eq_limsup_noise`,
  `infOptimalStrategy_ergodic_le_centralized`,
  `infOptimalStrategy_ergodic_le_decentralized`,
  `infOptimalStrategy_ergodic_le_centralized_of_tendsto`,
  `infOptimalStrategy_ergodic_le_decentralized_of_tendsto`.

## Formalization Notes

- For general noise with positive steady-state variance, the unaveraged $\beta = 1$ infinite sum in
  eq. (16) diverges to `⊤` for every measurable policy; under the standard ergodic average-cost
  formulation (`centralizedErgodicCostENNReal` / `centralizedErgodicCost`) and the repaired
  detectability condition `IsRepairedInfiniteAssumptions` (using $(Q + P + H)^{1/2}$ rather than
  $Q^{1/2}$), `infOptimalStrategy` at $\beta = 1$ is unconditionally optimal over all measurable
  centralized and decentralized strategies.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2012_00239

section PrivateErgodicHelpers
private lemma measurable_sumElim {d₁ d₂ : Type*} :
    Measurable (fun p : (d₁ → ℝ) × (d₂ → ℝ) ↦ Sum.elim p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  cases k with
  | inl k => exact (measurable_pi_apply k).comp measurable_fst
  | inr k => exact (measurable_pi_apply k).comp measurable_snd

private lemma memLp_sumElim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] {f : Ω → d₁ → ℝ} {g : Ω → d₂ → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun ω ↦ Sum.elim (f ω) (g ω)) p μ := by
  rw [memLp_pi_iff]; rintro (k | k)
  · exact hf.eval k
  · exact hg.eval k

private lemma integrable_dotProduct_self_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : Type*} [Fintype d] {f : Ω → d → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ f ω) μ := by
  classical
  simpa using integrable_dotProduct_mulVec_of_memLp (1 : Matrix d d ℝ) hf hf

private lemma integrable_infStageQuadValue'' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ)
    (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0 : Ω → dx → ℝ} {x : Ω → Fin n → dx → ℝ}
    (hx0 : MemLp x0 2 μ) (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ) :
    Integrable (fun ω ↦ infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R (x0 ω) (x ω)) μ := by
  simp_rw [infStageQuadValue_def]
  exact (integrable_dotProduct_mulVec_of_memLp _
      (memLp_sumElim hx0 (memLp_meanField_fun hx))
      (memLp_sumElim hx0 (memLp_meanField_fun hx))).add
    ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_dotProduct_mulVec_of_memLp _
      (memLp_devField hx i) (memLp_devField hx i)).const_mul _)

private lemma sum_range_reflect_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (T : ℕ) :
    ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) ≤ (1 - γ)⁻¹ := by
  have h1 : ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) = ∑ k ∈ Finset.range T, γ ^ k := by
    simpa [Nat.add_comm] using Finset.sum_range_reflect (fun k ↦ γ ^ k) T
  rw [h1, ← tsum_geometric_of_lt_one hγ0 hγ1]
  exact (summable_geometric_of_lt_one hγ0 hγ1).sum_le_tsum (Finset.range T)
    (fun _ _ ↦ pow_nonneg hγ0 _)

private lemma sum_stageCost_eq_centralizedFiniteCost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (g : CentralizedStrategy n dx du) (T : ℕ)
    (hu : ∀ t < T,
      MemLp (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) :
    ∑ t ∈ Finset.range T, ∫ ω, stageCost Q0 Q P H R0 R
      (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g t)
      (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g t)
      (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g t)
      (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g t) ∂μ =
      centralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H) (fun _ ↦ R0)
        (fun _ ↦ R) x0_init x_init w0 w T g := by
  rw [centralizedFiniteCost_def]
  exact (integral_finsetSum (Finset.range T) fun t ht ↦
    integrable_stageCost_of_memLp_actions (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
      (fun _ ↦ R0) (fun _ ↦ R) hp g T hu t (Finset.mem_range.mp ht)).symm

private lemma finiteCostENNReal_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ)
    (g : CentralizedStrategy n dx du) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
        (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T₁ g ≤
      centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
        (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T₂ g := by
  simp only [centralizedFiniteCostENNReal_def]
  exact lintegral_mono fun _ ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hT)

private lemma limsup_ennreal_ofReal_ne_top {a : ℕ → ℝ} (ha : ∀ T, 0 ≤ a T)
    (hfin : Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (a T)) Filter.atTop ≠ ⊤) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a ∧
      Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (a T)) Filter.atTop =
        ENNReal.ofReal (Filter.limsup a Filter.atTop) := by
  set M := Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (a T)) Filter.atTop
  have hM_eq : ENNReal.ofReal M.toReal = M := ENNReal.ofReal_toReal hfin
  have hpos1 : 0 < M.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := M)]
  have hM_lt_one : M < ENNReal.ofReal (M.toReal + 1) := by
    have h := (ENNReal.ofReal_lt_ofReal_iff hpos1).mpr
      (by linarith : M.toReal < M.toReal + 1)
    rwa [hM_eq] at h
  have hev_lt : ∀ᶠ T in Filter.atTop, a T ≤ M.toReal + 1 :=
    (Filter.eventually_lt_of_limsup_lt hM_lt_one).mono fun _ hT ↦
      ((ENNReal.ofReal_lt_ofReal_iff hpos1).mp hT).le
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a :=
    ⟨M.toReal + 1, Filter.eventually_map.mpr hev_lt⟩
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop a :=
    Filter.IsCoboundedUnder.of_frequently_ge (Filter.Frequently.of_forall ha)
  set L := Filter.limsup a Filter.atTop
  have h1 : M.toReal ≤ L := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hev : ∀ᶠ T in Filter.atTop, ENNReal.ofReal (a T) ≤ ENNReal.ofReal (L + ε / 2) :=
      ((Filter.limsup_le_iff hcob hbdd).mp le_rfl (L + ε / 2) (by linarith)).mono
        fun _ h ↦ ENNReal.ofReal_le_ofReal h.le
    have hM_le : M ≤ ENNReal.ofReal (L + ε / 2) := Filter.limsup_le_of_le (by isBoundedDefault) hev
    rw [← hM_eq] at hM_le
    have hL_nn : 0 ≤ L := Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall ha) hbdd
    exact ((ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hM_le).trans_lt (by linarith)
  have h2 : L ≤ M.toReal := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hpos : 0 < M.toReal + ε / 2 := by linarith [ENNReal.toReal_nonneg (a := M)]
    have hM_lt : M < ENNReal.ofReal (M.toReal + ε / 2) := by
      have h := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
        (by linarith : M.toReal < M.toReal + ε / 2)
      rwa [hM_eq] at h
    have hev : ∀ᶠ T in Filter.atTop, a T ≤ M.toReal + ε / 2 :=
      (Filter.eventually_lt_of_limsup_lt hM_lt).mono fun _ hT ↦
        ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hT).le
    exact (Filter.limsup_le_of_le hcob hev).trans_lt (by linarith)
  exact ⟨hbdd, by rw [← hM_eq, le_antisymm h1 h2]⟩

private lemma limsup_le_of_sub_tendsto_zero {u v : ℕ → ℝ}
    (hcu : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u)
    (hbv : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v)
    (hcv : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop v)
    (hd : Tendsto (fun T ↦ u T - v T) Filter.atTop (𝓝 0)) :
    Filter.limsup u Filter.atTop ≤ Filter.limsup v Filter.atTop := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hv_ev : ∀ᶠ T in Filter.atTop, v T < Filter.limsup v Filter.atTop + ε / 3 :=
    (Filter.limsup_le_iff hcv hbv).mp le_rfl _ (by linarith)
  have hd_ev : ∀ᶠ T in Filter.atTop, u T - v T < ε / 3 :=
    hd (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
  have hu_ev : ∀ᶠ T in Filter.atTop, u T ≤ Filter.limsup v Filter.atTop + 2 * (ε / 3) :=
    (hv_ev.and hd_ev).mono fun _ ⟨hv, hdv⟩ ↦ by linarith
  exact (Filter.limsup_le_of_le hcu hu_ev).trans_lt (by linarith)

private lemma limsup_eq_of_sub_tendsto_zero {a b : ℕ → ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop b)
    (hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop b)
    (hdiff : Tendsto (fun T ↦ a T - b T) Filter.atTop (𝓝 0)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop a ∧
      Filter.limsup a Filter.atTop = Filter.limsup b Filter.atTop := by
  have ⟨B, hB⟩ := hbdd
  rw [Filter.eventually_map] at hB
  have hdiff_1 : ∀ᶠ T in Filter.atTop, -(1 : ℝ) < a T - b T ∧ a T - b T < 1 :=
    hdiff (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hbdd_a : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a :=
    ⟨B + 1, Filter.eventually_map.mpr ((hB.and hdiff_1).mono fun _ ⟨hb, _, h2⟩ ↦ by linarith)⟩
  have hcob_a : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop a := by
    have ⟨c, hc⟩ := hcob
    refine ⟨c - 1, fun x hx ↦ ?_⟩
    rw [Filter.eventually_map] at hx
    have hbx : ∀ᶠ x_1 in Filter.map b Filter.atTop, x_1 ≤ x + 1 :=
      Filter.eventually_map.mpr ((hx.and hdiff_1).mono fun _ ⟨ha, h1, _⟩ ↦ by linarith)
    linarith [hc (x + 1) hbx]
  have hdiff' : Tendsto (fun T ↦ b T - a T) Filter.atTop (𝓝 0) := by
    simpa only [neg_zero, neg_sub] using hdiff.neg
  exact ⟨hbdd_a, hcob_a, le_antisymm
    (limsup_le_of_sub_tendsto_zero hcob_a hbdd hcob hdiff)
    (limsup_le_of_sub_tendsto_zero hcob hbdd_a hcob_a hdiff')⟩

private lemma tendsto_cesaro_of_tendsto {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f Filter.atTop (𝓝 c)) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f t) Filter.atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp
    (hf (Ioo_mem_nhds (by linarith : c - ε / 2 < c) (by linarith : c < c + ε / 2))))
  let S : ℝ := |∑ t ∈ Finset.range N, (f t - c)|
  have hinv : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * S) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const S
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hinv (Iio_mem_nhds (half_pos hε)))
  refine ⟨max (max N M) 1, fun T hT ↦ ?_⟩
  have hTN : N ≤ T := (le_max_left N M |>.trans (le_max_left _ 1)).trans hT
  have hTM : M ≤ T := (le_max_right N M |>.trans (le_max_left _ 1)).trans hT
  have hT1 : (1 : ℕ) ≤ T := (le_max_right _ 1).trans hT
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsub : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, f t) - c =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f t - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
  have hsplit : ∑ t ∈ Finset.range T, (f t - c) =
      (∑ t ∈ Finset.range N, (f t - c)) + ∑ t ∈ Finset.Ico N T, (f t - c) := by
    rw [← Finset.sum_range_add_sum_Ico _ hTN]
  have htail : |∑ t ∈ Finset.Ico N T, (f t - c)| ≤ ((T - N : ℕ) : ℝ) * (ε / 2) := by
    calc |∑ t ∈ Finset.Ico N T, (f t - c)|
        ≤ ∑ t ∈ Finset.Ico N T, |f t - c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.Ico N T, (ε / 2) := Finset.sum_le_sum fun t ht ↦ by
            have htN := hN t (Finset.mem_Ico.mp ht).1
            exact abs_lt.mpr ⟨by linarith [htN.1], by linarith [htN.2]⟩ |>.le
      _ = ((T - N : ℕ) : ℝ) * (ε / 2) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have htail_le : (T : ℝ)⁻¹ * (((T - N : ℕ) : ℝ) * (ε / 2)) ≤ ε / 2 := by
    have hTN_cast : ((T - N : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T N
    calc (T : ℝ)⁻¹ * (((T - N : ℕ) : ℝ) * (ε / 2))
        ≤ (T : ℝ)⁻¹ * ((T : ℝ) * (ε / 2)) := by gcongr
      _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
  have hhead : (T : ℝ)⁻¹ * S < ε / 2 := hM T hTM
  rw [Real.dist_eq, hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le), hsplit]
  have habs : |(∑ t ∈ Finset.range N, (f t - c)) + ∑ t ∈ Finset.Ico N T, (f t - c)| ≤
      S + ((T - N : ℕ) : ℝ) * (ε / 2) :=
    (abs_add_le _ _).trans (add_le_add le_rfl htail)
  calc (T : ℝ)⁻¹ * |(∑ t ∈ Finset.range N, (f t - c)) + ∑ t ∈ Finset.Ico N T, (f t - c)|
      ≤ (T : ℝ)⁻¹ * (S + ((T - N : ℕ) : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hT_pos.le)
    _ = (T : ℝ)⁻¹ * S + (T : ℝ)⁻¹ * (((T - N : ℕ) : ℝ) * (ε / 2)) := mul_add _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead htail_le
    _ = ε := add_halves ε

private lemma nonneg_of_bounded_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {dx : Type*} [Fintype dx] {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    {Cw : ℝ} (hCw : ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ Cw) :
    0 ≤ Cw := by
  have h0 : 0 ≤ (∫ ω, w0 0 ω ⬝ᵥ w0 0 ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w 0 i ω ⬝ᵥ w 0 i ω ∂μ :=
    add_nonneg (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  exact h0.trans (hCw 0)

private lemma sum_noiseStageTrace_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {dx du : Type*}
    [Fintype dx] [Fintype du] [DecidableEq du]
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    {Cw : ℝ} (hCw : ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ Cw) (T : ℕ) :
    let K_n := max (∑ i : dx ⊕ dx, ∑ j : dx ⊕ dx,
        |(infBarM 1 A0 D0 B0 A D E B Q0 Q P R0 R) i j|)
      (∑ i : dx, ∑ j : dx, |(infBreveM 1 A B Q P H R) i j|)
    ∑ t ∈ Finset.range T, noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t ≤
      (T : ℝ) * (K_n * Cw) := by
  intro K_n
  have hK_nn : 0 ≤ K_n := le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    abs_nonneg _) (le_max_left _ _)
  calc ∑ t ∈ Finset.range T, noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t
      ≤ ∑ _t ∈ Finset.range T, (K_n * Cw) := Finset.sum_le_sum fun t _ ↦
          (noiseStageTrace_le_const_mul hn 1 A0 D0 B0 A D E B Q0 Q P H R0 R hp t).trans
            (mul_le_mul_of_nonneg_left (hCw t) hK_nn)
    _ = (T : ℝ) * (K_n * Cw) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma inv_sum_noiseStageTrace_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {dx du : Type*}
    [Fintype dx] [Fintype du] [DecidableEq du]
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    {Cw : ℝ} (hCw : ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ Cw) (T : ℕ) :
    let K_n := max (∑ i : dx ⊕ dx, ∑ j : dx ⊕ dx,
        |(infBarM 1 A0 D0 B0 A D E B Q0 Q P R0 R) i j|)
      (∑ i : dx, ∑ j : dx, |(infBreveM 1 A B Q P H R) i j|)
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t ≤
      K_n * Cw := by
  intro K_n
  have hCw_nn : 0 ≤ Cw := nonneg_of_bounded_noise hCw
  have hK_nn : 0 ≤ K_n := le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    abs_nonneg _) (le_max_left _ _)
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp only [Nat.cast_zero, _root_.inv_zero, zero_mul]
    exact mul_nonneg hK_nn hCw_nn
  · have hT_pos : (0 : ℝ) < T := by positivity
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t
        ≤ (T : ℝ)⁻¹ * ((T : ℝ) * (K_n * Cw)) := mul_le_mul_of_nonneg_left
            (sum_noiseStageTrace_le hn A0 D0 B0 A D E B Q0 Q P H R0 R hp hCw T)
            (inv_nonneg.mpr hT_pos.le)
      _ = K_n * Cw := by rw [← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
end PrivateErgodicHelpers

/-! ### 1. Closed-loop boundedness and exact ergodic value of `infOptimalStrategy` -/

section ErgodicValue
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ} {dx du : Type*} [Fintype dx] [DecidableEq dx] [Fintype du] [DecidableEq du]

/-- Uniform second-moment boundedness of `infStageQuadValue` along the closed-loop trajectory of
`infOptimalStrategy` at $\beta = 1$ under uniformly bounded primitive noise second moments. -/
theorem bounded_infOptimalStrategy_infStageQuadValue (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ,
      ∫ ω, infStageQuadValue 1 A0 D0 B0 A D E B Q0 Q P H R0 R
        (decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω)
          (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) T)
        (decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
          (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) T) ∂μ ≤ C := by
  obtain ⟨Cw, hCw⟩ := hbdd
  have hCw_nn : 0 ≤ Cw := nonneg_of_bounded_noise hCw
  let gopt := infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R
  let x0s (t : ℕ) (ω : Ω) := decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
    (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t
  let xs (t : ℕ) (ω : Ω) := decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
    (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t
  have hml := memLp_infOptimalStrategy 1 A0 D0 B0 A D E B Q0 Q P H R0 R hp
  let Lbar := infBarGain 1 A0 D0 B0 A D E B R0 R (infBarM 1 A0 D0 B0 A D E B Q0 Q P R0 R)
  let Lbr := infBreveGain 1 A B R (infBreveM 1 A B Q P H R)
  have hbar_schur : (augmentedA A0 D0 E A D + augmentedB B0 B * Lbar).IsSchurStable := by
    simpa only [Real.sqrt_one, one_smul] using
      isSchurStable_closedLoop_infBarGain zero_lt_one hw hinf
  have hdev_schur : (A + B * Lbr).IsSchurStable := by
    simpa only [Real.sqrt_one, one_smul] using
      isSchurStable_closedLoop_infBreveGain zero_lt_one hw hinf
  let zbar (t : ℕ) (ω : Ω) : dx ⊕ dx → ℝ := Sum.elim (x0s t ω) (meanField (xs t ω))
  let wbar (t : ℕ) (ω : Ω) : dx ⊕ dx → ℝ := Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))
  have hzbar_lp : ∀ t, MemLp (zbar t) 2 μ := fun t ↦
    memLp_sumElim (hml t).1 (memLp_meanField_fun (hml t).2.1)
  have hwbar_lp : ∀ k, MemLp (wbar k) 2 μ := fun k ↦
    memLp_sumElim (hp.2.2.2.2.2.2.2.1 k) (memLp_meanField (hp.2.2.2.2.2.2.2.2.1 k))
  have hwbar_mean : ∀ k c, ∫ ω, wbar k ω c ∂μ = 0 := fun k c ↦ by
    rcases c with c | c
    · exact hp.2.2.2.2.2.2.2.2.2.1 k c
    · exact integral_meanField_zero (hp.2.2.2.2.2.2.2.2.1 k) (hp.2.2.2.2.2.2.2.2.2.2 k) c
  have hz_step : ∀ t ω, zbar (t + 1) ω =
      (augmentedA A0 D0 E A D + augmentedB B0 B * Lbar) *ᵥ zbar t ω + 0 + wbar t ω :=
    fun t ω ↦ by
      have hact := infOptimalStrategy_sumElim_meanField_eq hn 1 A0 D0 B0 A D E B Q0 Q P H R0 R
        t (x0s t ω) (xs t ω)
      dsimp only [zbar, wbar, x0s, xs]
      rw [decentralizedLeaderState_def, decentralizedFollowerState_def,
        centralizedLeaderState_succ, centralizedFollowerState_succ,
        sumElim_leaderStep_meanField_followerStep hn]
      have hu_eq : Sum.elim (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
            (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω)
            (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
          (meanField (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
            (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω)
            (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)) =
          Lbar *ᵥ Sum.elim (x0s t ω) (meanField (xs t ω)) := hact
      change _ = (augmentedA A0 D0 E A D + augmentedB B0 B * Lbar) *ᵥ
          Sum.elim (x0s t ω) (meanField (xs t ω)) + 0 + _
      rw [hu_eq, add_mulVec, mulVec_mulVec, add_zero]
      rfl
  obtain ⟨Mb, hMb, γb, ⟨hγb0, hγb1⟩, hpt_b, _⟩ := schur_trajectory_second_moment_bounds hp
    hbar_schur zbar (fun _ _ ↦ 0) wbar (fun _ p ↦ Sum.elim p.1 (meanField p.2))
    (fun _ ↦ measurable_sumElim.comp (measurable_fst.prodMk
      (measurable_meanField.comp measurable_snd)))
    (fun _ _ ↦ rfl) hzbar_lp (fun _ ↦ MemLp.zero) hwbar_lp hwbar_mean hz_step
  let Cb : ℝ := 4 * Mb ^ 2 * ∫ ω, zbar 0 ω ⬝ᵥ zbar 0 ω ∂μ + 2 * Mb ^ 2 * ((1 - γb)⁻¹ * Cw)
  have hz0_nn : 0 ≤ ∫ ω, zbar 0 ω ⬝ᵥ zbar 0 ω ∂μ :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hCb_nn : 0 ≤ Cb :=
    add_nonneg (mul_nonneg (by positivity) hz0_nn)
      (mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hγb1).le) hCw_nn))
  have hzbar_bd : ∀ T : ℕ, ∫ ω, zbar T ω ⬝ᵥ zbar T ω ∂μ ≤ Cb := fun T ↦ by
    have hwbar_bd : ∀ k, ∫ ω, wbar k ω ⬝ᵥ wbar k ω ∂μ ≤ Cw := fun k ↦ by
      have hwb := wbar_second_moment_le hn zero_lt_one hp k
      simp only [Real.sqrt_one, one_smul, one_pow, one_mul] at hwb
      exact hwb.trans (hCw k)
    have hpow_le : γb ^ T ≤ 1 := pow_le_one₀ hγb0.le hγb1.le
    have h1 : 4 * Mb ^ 2 * γb ^ T * ∫ ω, zbar 0 ω ⬝ᵥ zbar 0 ω ∂μ ≤
        4 * Mb ^ 2 * ∫ ω, zbar 0 ω ⬝ᵥ zbar 0 ω ∂μ := by
      have := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 4 * Mb ^ 2)
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this hz0_nn
    have hd0 : (∑ k ∈ Finset.range T, γb ^ (T - 1 - k) * ∫ ω, (0 : dx ⊕ dx → ℝ) ⬝ᵥ 0 ∂μ) = 0 := by
      simp
    have hsum_w : ∑ k ∈ Finset.range T, γb ^ (T - 1 - k) * ∫ ω, wbar k ω ⬝ᵥ wbar k ω ∂μ ≤
        (1 - γb)⁻¹ * Cw := by
      calc ∑ k ∈ Finset.range T, γb ^ (T - 1 - k) * ∫ ω, wbar k ω ⬝ᵥ wbar k ω ∂μ
          ≤ ∑ k ∈ Finset.range T, γb ^ (T - 1 - k) * Cw := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hwbar_bd k) (pow_nonneg hγb0.le _)
        _ = (∑ k ∈ Finset.range T, γb ^ (T - 1 - k)) * Cw := by rw [← Finset.sum_mul]
        _ ≤ (1 - γb)⁻¹ * Cw :=
              mul_le_mul_of_nonneg_right (sum_range_reflect_geom_le hγb0.le hγb1 T) hCw_nn
    have h2 : 2 * Mb ^ 2 * ∑ k ∈ Finset.range T, γb ^ (T - 1 - k) * ∫ ω, wbar k ω ⬝ᵥ wbar k ω ∂μ ≤
        2 * Mb ^ 2 * ((1 - γb)⁻¹ * Cw) := mul_le_mul_of_nonneg_left hsum_w (by positivity)
    have hT := hpt_b T
    rw [hd0, mul_zero, add_zero] at hT
    exact hT.trans (add_le_add h1 h2)
  have hdev_exists : ∀ i : Fin n, ∃ Ci : ℝ, 0 ≤ Ci ∧
      ∀ T : ℕ, ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ ≤ Ci := fun i ↦ by
    let devx (t : ℕ) (ω : Ω) : dx → ℝ := devField (xs t ω) i
    let devw (t : ℕ) (ω : Ω) : dx → ℝ := devField (fun j ↦ w t j ω) i
    have hdx_lp : ∀ t, MemLp (devx t) 2 μ := fun t ↦ memLp_devField (hml t).2.1 i
    have hdw_lp : ∀ k, MemLp (devw k) 2 μ := fun k ↦
      memLp_devField (x := fun ω j ↦ w k j ω) (hp.2.2.2.2.2.2.2.2.1 k) i
    have hdw_mean : ∀ k c, ∫ ω, devw k ω c ∂μ = 0 := fun k c ↦
      integral_devField_zero (hp.2.2.2.2.2.2.2.2.1 k) (hp.2.2.2.2.2.2.2.2.2.2 k) i c
    have hdx_step : ∀ t ω, devx (t + 1) ω = (A + B * Lbr) *ᵥ devx t ω + 0 + devw t ω :=
      fun t ω ↦ by
        have hact := infOptimalStrategy_devField_eq hn 1 A0 D0 B0 A D E B Q0 Q P H R0 R
          t (x0s t ω) (xs t ω) i
        dsimp only [devx, devw, x0s, xs]
        rw [decentralizedFollowerState_def, centralizedFollowerState_succ, devField_followerStep hn]
        change A *ᵥ devField (xs t ω) i + B *ᵥ devField (fun j ↦
            gopt.toCentralized.follower t j (x0s t ω) (xs t ω)) i + devw t ω = _
        rw [hact, add_mulVec, mulVec_mulVec, add_zero]
    obtain ⟨Md, hMd, γd, ⟨hγd0, hγd1⟩, hpt_d, _⟩ := schur_trajectory_second_moment_bounds hp
      hdev_schur devx (fun _ _ ↦ 0) devw (fun _ p ↦ p.2 i - meanField p.2)
      (fun _ ↦ ((measurable_pi_apply i).comp measurable_snd).sub
        (measurable_meanField.comp measurable_snd))
      (fun _ _ ↦ rfl) hdx_lp (fun _ ↦ MemLp.zero) hdw_lp hdw_mean hdx_step
    have hdx0_nn : 0 ≤ ∫ ω, devx 0 ω ⬝ᵥ devx 0 ω ∂μ :=
      integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    refine ⟨4 * Md ^ 2 * ∫ ω, devx 0 ω ⬝ᵥ devx 0 ω ∂μ +
        2 * Md ^ 2 * ((1 - γd)⁻¹ * ((n : ℝ) * Cw)),
      add_nonneg (mul_nonneg (by positivity) hdx0_nn)
        (mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hγd1).le)
          (mul_nonneg (by positivity) hCw_nn))), fun T ↦ ?_⟩
    have hdw_bd : ∀ k, ∫ ω, devw k ω ⬝ᵥ devw k ω ∂μ ≤ (n : ℝ) * Cw := fun k ↦ by
      have hdw := devw_second_moment_le hn zero_lt_one hp i k
      simp only [Real.sqrt_one, one_smul, one_pow, one_mul] at hdw
      exact hdw.trans (mul_le_mul_of_nonneg_left (hCw k) (by positivity))
    have hpow_le : γd ^ T ≤ 1 := pow_le_one₀ hγd0.le hγd1.le
    have h1 : 4 * Md ^ 2 * γd ^ T * ∫ ω, devx 0 ω ⬝ᵥ devx 0 ω ∂μ ≤
        4 * Md ^ 2 * ∫ ω, devx 0 ω ⬝ᵥ devx 0 ω ∂μ := by
      have := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 4 * Md ^ 2)
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this hdx0_nn
    have hd0 : (∑ k ∈ Finset.range T, γd ^ (T - 1 - k) * ∫ ω, (0 : dx → ℝ) ⬝ᵥ 0 ∂μ) = 0 := by
      simp
    have hsum_w : ∑ k ∈ Finset.range T, γd ^ (T - 1 - k) * ∫ ω, devw k ω ⬝ᵥ devw k ω ∂μ ≤
        (1 - γd)⁻¹ * ((n : ℝ) * Cw) := by
      calc ∑ k ∈ Finset.range T, γd ^ (T - 1 - k) * ∫ ω, devw k ω ⬝ᵥ devw k ω ∂μ
          ≤ ∑ k ∈ Finset.range T, γd ^ (T - 1 - k) * ((n : ℝ) * Cw) :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hdw_bd k) (pow_nonneg hγd0.le _)
        _ = (∑ k ∈ Finset.range T, γd ^ (T - 1 - k)) * ((n : ℝ) * Cw) := by rw [← Finset.sum_mul]
        _ ≤ (1 - γd)⁻¹ * ((n : ℝ) * Cw) :=
              mul_le_mul_of_nonneg_right (sum_range_reflect_geom_le hγd0.le hγd1 T)
                (mul_nonneg (by positivity) hCw_nn)
    have h2 : 2 * Md ^ 2 * ∑ k ∈ Finset.range T, γd ^ (T - 1 - k) * ∫ ω, devw k ω ⬝ᵥ devw k ω ∂μ ≤
        2 * Md ^ 2 * ((1 - γd)⁻¹ * ((n : ℝ) * Cw)) :=
      mul_le_mul_of_nonneg_left hsum_w (by positivity)
    have hT := hpt_d T
    rw [hd0, mul_zero, add_zero] at hT
    exact hT.trans (add_le_add h1 h2)
  choose Ci hCi_nn hCi_bd using hdev_exists
  let K := max (∑ i : dx ⊕ dx, ∑ j : dx ⊕ dx,
      |(infBarM 1 A0 D0 B0 A D E B Q0 Q P R0 R) i j|)
    (∑ i : dx, ∑ j : dx, |(infBreveM 1 A B Q P H R) i j|)
  have hKnn : 0 ≤ K := le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    abs_nonneg _) (le_max_left _ _)
  refine ⟨K * (Cb + (n : ℝ)⁻¹ * ∑ i : Fin n, Ci i),
      mul_nonneg hKnn (add_nonneg hCb_nn (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ hCi_nn i))),
      fun T ↦ ?_⟩
  have hz_int : Integrable (fun ω ↦ zbar T ω ⬝ᵥ zbar T ω) μ :=
    integrable_dotProduct_self_of_memLp (hzbar_lp T)
  have hd_int : ∀ i, Integrable (fun ω ↦ devField (xs T ω) i ⬝ᵥ devField (xs T ω) i) μ :=
    fun i ↦ integrable_dotProduct_self_of_memLp (memLp_devField (hml T).2.1 i)
  have hrhs_int : Integrable (fun ω ↦ K * (zbar T ω ⬝ᵥ zbar T ω +
      (n : ℝ)⁻¹ * ∑ i : Fin n, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i)) μ :=
    (hz_int.add ((integrable_finsetSum Finset.univ fun i _ ↦ hd_int i).const_mul _)).const_mul K
  have hmono := integral_mono
    (integrable_infStageQuadValue'' 1 A0 D0 B0 A D E B Q0 Q P H R0 R (hml T).1 (hml T).2.1)
    hrhs_int fun ω ↦ by
      refine (infStageQuadValue_le_const_mul hn 1 A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s T ω) (xs T ω)).trans_eq ?_
      rw [← meanField_add_devField_dotProduct hn (xs T ω), ← add_assoc,
        ← sumElim_dotProduct_sumElim]
  rw [integral_const_mul, integral_add hz_int ((integrable_finsetSum Finset.univ
      fun i _ ↦ hd_int i).const_mul _),
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hd_int i] at hmono
  have hsum_ci : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, Ci i :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hCi_bd i T) (by positivity)
  exact hmono.trans (mul_le_mul_of_nonneg_left (add_le_add (hzbar_bd T) hsum_ci) hKnn)

/-- Exact $\mathbb{R}$-valued ergodic average cost of `infOptimalStrategy` at $\beta = 1$:
`decentralizedErgodicCost ... (infOptimalStrategy 1 ...) =
limsup (T⁻¹ * ∑_{t < T} noiseStageTrace t)`. -/
theorem decentralizedErgodicCost_infOptimalStrategy_eq_limsup_noise (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C) :
    decentralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) =
      Filter.limsup (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t) Filter.atTop := by
  obtain ⟨Cw, hCw⟩ := hbdd
  obtain ⟨CV, hCV_nn, hCV_bd⟩ := bounded_infOptimalStrategy_infStageQuadValue hn A0 D0 B0 A D E B
    Q0 Q P H R0 R hp hw hinf ⟨Cw, hCw⟩
  let gopt := infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R
  have hgopt : IsMeasurableCentralized gopt.toCentralized :=
    (isMeasurableDecentralized_infOptimalStrategy 1 A0 D0 B0 A D E B Q0 Q P H R0 R).toCentralized
  have hml := memLp_infOptimalStrategy 1 A0 D0 B0 A D E B Q0 Q P H R0 R hp
  have hu : ∀ t : ℕ,
      MemLp (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t i) 2 μ := fun t ↦
    ⟨(hml t).2.2.1, (hml t).2.2.2⟩
  let V0 : ℝ := ∫ ω, infStageQuadValue 1 A0 D0 B0 A D E B Q0 Q P H R0 R
    (x0_init ω) (fun i ↦ x_init i ω) ∂μ
  have hV0_nn : 0 ≤ V0 := integral_nonneg fun _ ↦ infStageQuadValue_nonneg hw hinf _ _
  let a (T : ℕ) : ℝ := (T : ℝ)⁻¹ * decentralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
    (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T gopt
  let b (T : ℕ) : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
    noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t
  let K_n := max (∑ i : dx ⊕ dx, ∑ j : dx ⊕ dx,
      |(infBarM 1 A0 D0 B0 A D E B Q0 Q P R0 R) i j|)
    (∑ i : dx, ∑ j : dx, |(infBreveM 1 A B Q P H R) i j|)
  have hb_bd : ∀ T : ℕ, b T ≤ K_n * Cw :=
    fun T ↦ inv_sum_noiseStageTrace_le hn A0 D0 B0 A D E B Q0 Q P H R0 R hp hCw T
  have hb_nn : ∀ T : ℕ, 0 ≤ b T := fun T ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ noiseStageTrace_nonneg hw hinf w0 w t)
  have htel : ∀ T : ℕ,
      decentralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H) (fun _ ↦ R0)
        (fun _ ↦ R) x0_init x_init w0 w T gopt +
        ∫ ω, infStageQuadValue 1 A0 D0 B0 A D E B Q0 Q P H R0 R
          (decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) gopt T)
          (decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt T) ∂μ =
      V0 + ∑ t ∈ Finset.range T,
        noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t := fun T ↦ by
    have hcomp := inf_finite_sum_completion_of_squares hn zero_lt_one A0 D0 B0 A D E B Q0 Q P H
      R0 R hp hw hinf hgopt T fun s _ ↦ hu s
    have hgap0 : ∀ t : ℕ, ∫ ω, infStageGap 1 A0 D0 B0 A D E B Q0 Q P H R0 R
        (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt.toCentralized t)
        (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt.toCentralized t)
        (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt.toCentralized t)
        (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt.toCentralized t) ∂μ = 0 := fun t ↦ by
      have hpt : ∀ ω, infStageGap 1 A0 D0 B0 A D E B Q0 Q P H R0 R
          (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t) = 0 := fun ω ↦
        infOptimalStrategy_gap_zero hn 1 A0 D0 B0 A D E B Q0 Q P H R0 R t _ _
      simp only [hpt, integral_zero]
    simp only [one_pow, one_mul, hgap0, Finset.sum_const_zero, add_zero] at hcomp
    rw [sum_stageCost_eq_centralizedFiniteCost A0 D0 B0 A D E B Q0 Q P H R0 R hp
      gopt.toCentralized T fun t _ ↦ hu t] at hcomp
    exact hcomp
  have hdiff_bound : ∀ T : ℕ, -((T : ℝ)⁻¹ * (V0 + CV)) ≤ a T - b T ∧
      a T - b T ≤ (T : ℝ)⁻¹ * (V0 + CV) := fun T ↦ by
    have hVT_nn : 0 ≤ ∫ ω, infStageQuadValue 1 A0 D0 B0 A D E B Q0 Q P H R0 R
        (decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt T)
        (decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt T) ∂μ :=
      integral_nonneg fun _ ↦ infStageQuadValue_nonneg hw hinf _ _
    have hsub_eq : a T - b T = (T : ℝ)⁻¹ * (V0 - ∫ ω, infStageQuadValue 1 A0 D0 B0 A D E B Q0 Q P H
        R0 R (decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt T)
        (decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt T) ∂μ) := by
      have htelT := htel T
      dsimp only [a, b]
      rw [← mul_sub]
      congr 1
      linarith
    rw [hsub_eq]
    have hVT_le := hCV_bd T
    have hinv_nn : 0 ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
    exact ⟨by nlinarith, by nlinarith⟩
  have hlim_hi : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * (V0 + CV)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (V0 + CV)
  have hlim_lo : Tendsto (fun T : ℕ ↦ -((T : ℝ)⁻¹ * (V0 + CV))) Filter.atTop (𝓝 0) := by
    simpa only [neg_zero] using hlim_hi.neg
  have hdiff : Tendsto (fun T ↦ a T - b T) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi
      (fun T ↦ (hdiff_bound T).1) (fun T ↦ (hdiff_bound T).2)
  have hbdd_b : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop b :=
    ⟨K_n * Cw, Filter.eventually_map.mpr (Filter.Eventually.of_forall hb_bd)⟩
  have hcob_b : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop b :=
    Filter.IsCoboundedUnder.of_frequently_ge (Filter.Frequently.of_forall hb_nn)
  rw [decentralizedErgodicCost_def, centralizedErgodicCost_def]
  exact (limsup_eq_of_sub_tendsto_zero hbdd_b hcob_b hdiff).2.2

/-- Exact `ℝ≥0∞`-valued ergodic average cost of `infOptimalStrategy` at $\beta = 1$:
`decentralizedErgodicCostENNReal ... (infOptimalStrategy 1 ...) =
ENNReal.ofReal (limsup (T⁻¹ * ∑_{t < T} noiseStageTrace t))`. -/
theorem decentralizedErgodicCostENNReal_infOptimalStrategy_eq_limsup_noise (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C) :
    decentralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) =
      ENNReal.ofReal (Filter.limsup (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t) Filter.atTop) := by
  let gopt := infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R
  have hgopt : IsMeasurableDecentralized gopt :=
    isMeasurableDecentralized_infOptimalStrategy 1 A0 D0 B0 A D E B Q0 Q P H R0 R
  have hml := memLp_infOptimalStrategy 1 A0 D0 B0 A D E B Q0 Q P H R0 R hp
  have hu : ∀ T t : ℕ, t < T →
      MemLp (fun ω ↦ decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t i) 2 μ := fun _ t _ ↦
    ⟨(hml t).2.2.1, (hml t).2.2.2⟩
  let a (T : ℕ) : ℝ := (T : ℝ)⁻¹ * decentralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
    (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T gopt
  have hev_eq : ∀ᶠ T : ℕ in Filter.atTop,
      (ENNReal.ofReal (T : ℝ))⁻¹ * centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0)
        (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q)
        (fun _ ↦ P) (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T
        gopt.toCentralized = ENNReal.ofReal (a T) := by
    refine (Filter.eventually_ge_atTop 1).mono fun T hT ↦ ?_
    have hTpos : (0 : ℝ) < T := by positivity
    have hfin := decentralizedFiniteCostENNReal_eq_ofReal (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
      (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) hn hp T (fun _ _ ↦ hw) hgopt
      ((decentralizedFiniteCostENNReal_ne_top_iff (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
        (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) hn hp T (fun _ _ ↦ hw) hgopt).mpr (hu T))
    rw [decentralizedFiniteCostENNReal_def] at hfin
    dsimp only [a]
    rw [hfin, ← ENNReal.ofReal_inv_of_pos hTpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hTpos.le)]
  have ha_nn : ∀ T : ℕ, 0 ≤ a T := fun T ↦ by
    dsimp only [a]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) ?_
    rw [decentralizedFiniteCost_def, centralizedFiniteCost_def]
    exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ stageCost_nonneg hn hw _ _ _ _
  have hreal_eq := decentralizedErgodicCost_infOptimalStrategy_eq_limsup_noise hn A0 D0 B0 A D E B
    Q0 Q P H R0 R hp hw hinf hbdd
  have hne_top : Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (a T)) Filter.atTop ≠ ⊤ := by
    obtain ⟨Cw, hCw⟩ := hbdd
    let K_n := max (∑ i : dx ⊕ dx, ∑ j : dx ⊕ dx,
        |(infBarM 1 A0 D0 B0 A D E B Q0 Q P R0 R) i j|)
      (∑ i : dx, ∑ j : dx, |(infBreveM 1 A B Q P H R) i j|)
    let V0 : ℝ := ∫ ω, infStageQuadValue 1 A0 D0 B0 A D E B Q0 Q P H R0 R
      (x0_init ω) (fun i ↦ x_init i ω) ∂μ
    have hbound : ∀ᶠ T : ℕ in Filter.atTop, a T ≤ V0 + K_n * Cw := by
      refine (Filter.eventually_ge_atTop 1).mono fun T hT ↦ ?_
      have hTpos : (0 : ℝ) < T := by positivity
      have hcomp := inf_finite_sum_completion_of_squares hn zero_lt_one A0 D0 B0 A D E B Q0 Q P H
        R0 R hp hw hinf hgopt.toCentralized T fun s hs ↦ hu T s hs
      have hgap0 : ∀ t : ℕ, ∫ ω, infStageGap 1 A0 D0 B0 A D E B Q0 Q P H R0 R
          (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t) ∂μ = 0 := fun t ↦ by
        have hpt : ∀ ω, infStageGap 1 A0 D0 B0 A D E B Q0 Q P H R0 R
            (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
              (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
            (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
              (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
            (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
              (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
            (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
              (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t) = 0 := fun ω ↦
          infOptimalStrategy_gap_zero hn 1 A0 D0 B0 A D E B Q0 Q P H R0 R t _ _
        simp only [hpt, integral_zero]
      simp only [one_pow, one_mul, hgap0, Finset.sum_const_zero, add_zero] at hcomp
      rw [sum_stageCost_eq_centralizedFiniteCost A0 D0 B0 A D E B Q0 Q P H R0 R hp
        gopt.toCentralized T fun s hs ↦ hu T s hs] at hcomp
      have hVT_nn : 0 ≤ ∫ ω, infStageQuadValue 1 A0 D0 B0 A D E B Q0 Q P H R0 R
          (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized T)
          (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized T) ∂μ :=
        integral_nonneg fun _ ↦ infStageQuadValue_nonneg hw hinf _ _
      have hsum_ns : ∑ t ∈ Finset.range T,
          noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t ≤ (T : ℝ) * (K_n * Cw) :=
        sum_noiseStageTrace_le hn A0 D0 B0 A D E B Q0 Q P H R0 R hp hCw T
      have hcost_le : decentralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
            (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
            (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T gopt ≤
          V0 + (T : ℝ) * (K_n * Cw) := by
        rw [decentralizedFiniteCost_def]
        dsimp only [V0]
        linarith [hcomp, hVT_nn, hsum_ns]
      calc a T ≤ (T : ℝ)⁻¹ * (V0 + (T : ℝ) * (K_n * Cw)) :=
            mul_le_mul_of_nonneg_left hcost_le (inv_nonneg.mpr hTpos.le)
        _ = (T : ℝ)⁻¹ * V0 + K_n * Cw := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
        _ ≤ 1 * V0 + K_n * Cw := by
            have hV0_nn : 0 ≤ V0 := integral_nonneg fun _ ↦ infStageQuadValue_nonneg hw hinf _ _
            exact add_le_add (mul_le_mul_of_nonneg_right
              (inv_le_one_of_one_le₀ (by exact_mod_cast hT : (1 : ℝ) ≤ T)) hV0_nn) le_rfl
        _ = V0 + K_n * Cw := by ring
    have hle : Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (a T)) Filter.atTop ≤
        ENNReal.ofReal (V0 + K_n * Cw) :=
      Filter.limsup_le_of_le (by isBoundedDefault)
        (hbound.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  rw [decentralizedErgodicCost_def, centralizedErgodicCost_def] at hreal_eq
  have hlim_eq : Filter.limsup a Filter.atTop = Filter.limsup (fun T : ℕ ↦ (T : ℝ)⁻¹ *
      ∑ t ∈ Finset.range T, noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t)
      Filter.atTop := by
    dsimp only [a, gopt]
    simp_rw [decentralizedFiniteCost_def]
    exact hreal_eq
  rw [decentralizedErgodicCostENNReal_def, centralizedErgodicCostENNReal_def,
    Filter.limsup_congr hev_eq, (limsup_ennreal_ofReal_ne_top ha_nn hne_top).2, hlim_eq]
end ErgodicValue

/-! ### 2. Unconditional ergodic optimality and Cesàro specializations (Theorem 2B) -/

section ErgodicOptimality
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ} {dx du : Type*} [Fintype dx] [DecidableEq dx] [Fintype du] [DecidableEq du]

/-- Unconditional $\mathbb{R}$-valued ergodic average-cost optimality of `infOptimalStrategy` at
$\beta = 1$ over all finite-ergodic-cost measurable centralized strategies under bounded primitive
noise second moments (Theorem 2B). -/
theorem infOptimalStrategy_ergodic_le_centralized_real (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (hfin : centralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ≠ ⊤) :
    decentralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) ≤
      centralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g := by
  obtain ⟨Cw, hCw⟩ := hbdd
  have hCw_nn : 0 ≤ Cw := nonneg_of_bounded_noise hCw
  have hfin_T : ∀ T : ℕ, centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
      (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g ≠ ⊤ := fun T ↦ by
    have hlt_top : centralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g < ⊤ := lt_top_iff_ne_top.mpr hfin
    rw [centralizedErgodicCostENNReal_def] at hlt_top
    have hev := Filter.eventually_lt_of_limsup_lt hlt_top
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
    let T₁ := max (max T M) 1
    have hT₁_lt := hM T₁ ((le_max_right T M).trans (le_max_left _ 1))
    have hinv_ne : (ENNReal.ofReal (T₁ : ℝ))⁻¹ ≠ 0 := by
      rw [ne_eq, ENNReal.inv_eq_zero]
      exact ENNReal.ofReal_ne_top
    have hfc₁_lt : centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
        (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T₁ g < ⊤ := by
      by_contra hge
      rw [not_lt, top_le_iff] at hge
      rw [hge, ENNReal.mul_top hinv_ne] at hT₁_lt
      exact not_top_lt hT₁_lt
    have hmono := finiteCostENNReal_mono (μ := μ) A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ((le_max_left T M).trans (le_max_left _ 1))
    exact (hmono.trans_lt hfc₁_lt).ne
  have hu : ∀ t : ℕ,
      MemLp (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ := fun t ↦
    (centralizedFiniteCostENNReal_ne_top_iff (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
      (fun _ ↦ R0) (fun _ ↦ R) hn hp (t + 1) (fun _ _ ↦ hw) hg).mp (hfin_T (t + 1)) t
      (Nat.lt_succ_self t)
  let a (T : ℕ) : ℝ := (T : ℝ)⁻¹ * centralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
    (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g
  let b (T : ℕ) : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
    noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t
  have ha_nn : ∀ T : ℕ, 0 ≤ a T := fun T ↦ by
    dsimp only [a]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) ?_
    rw [centralizedFiniteCost_def]
    exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ stageCost_nonneg hn hw _ _ _ _
  have hev_a : ∀ᶠ T : ℕ in Filter.atTop,
      (ENNReal.ofReal (T : ℝ))⁻¹ * centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0)
        (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q)
        (fun _ ↦ P) (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g =
      ENNReal.ofReal (a T) := by
    refine (Filter.eventually_ge_atTop 1).mono fun T hT ↦ ?_
    have hTpos : (0 : ℝ) < T := by positivity
    have hof := centralizedFiniteCostENNReal_eq_ofReal (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
      (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) hn hp T (fun _ _ ↦ hw) hg (hfin_T T)
    rw [hof, ← ENNReal.ofReal_inv_of_pos hTpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hTpos.le)]
  have hfin_a : Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (a T)) Filter.atTop ≠ ⊤ := by
    rwa [← Filter.limsup_congr hev_a]
  obtain ⟨hbdd_a, _⟩ := limsup_ennreal_ofReal_ne_top ha_nn hfin_a
  have hcob_a : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop a :=
    Filter.IsCoboundedUnder.of_frequently_ge (Filter.Frequently.of_forall ha_nn)
  have hb_nn : ∀ T : ℕ, 0 ≤ b T := fun T ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ noiseStageTrace_nonneg hw hinf w0 w t)
  have hcob_b : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop b :=
    Filter.IsCoboundedUnder.of_frequently_ge (Filter.Frequently.of_forall hb_nn)
  rw [decentralizedErgodicCost_infOptimalStrategy_eq_limsup_noise hn A0 D0 B0 A D E B Q0 Q P H
    R0 R hp hw hinf ⟨Cw, hCw⟩, centralizedErgodicCost_def]
  change Filter.limsup b Filter.atTop ≤ Filter.limsup a Filter.atTop
  by_contra! hlt
  set La := Filter.limsup a Filter.atTop
  set Lb := Filter.limsup b Filter.atTop
  have hLa_nn : 0 ≤ La :=
    Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall ha_nn) hbdd_a
  let ε : ℝ := (Lb - La) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hLa_ev : ∀ᶠ T in Filter.atTop, a T < La + ε :=
    (Filter.limsup_le_iff hcob_a hbdd_a).mp le_rfl (La + ε) (by linarith)
  obtain ⟨T_0, hT_0⟩ := Filter.eventually_atTop.mp hLa_ev
  let T_1 := max T_0 1
  have ha_le : ∀ T ≥ T_1, a T ≤ La + ε := fun T hT ↦
    (hT_0 T ((le_max_left T_0 1).trans hT)).le
  have hfreq_b : ∃ᶠ T in Filter.atTop, Lb - ε < b T :=
    Filter.frequently_lt_of_lt_limsup hcob_b (by linarith : Lb - ε < Lb)
  let δ : ℝ := ε / (La + ε)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδ_mul : δ * (La + ε) = ε := div_mul_cancel₀ ε (by linarith : La + ε ≠ 0)
  obtain ⟨D0_c, D1_c, D2_c, hD0_c, hD1_c, hD2_c, hdet_bd⟩ :=
    sum_range_discounted_infStageQuadValue_le hn zero_lt_one A0 D0 B0 A D E B Q0 Q P H R0 R
      hp hw hinf hu
  let x0s (t : ℕ) (ω : Ω) := centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
    (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
  let xs (t : ℕ) (ω : Ω) := centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
    (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
  let v (T : ℕ) : ℝ := ∫ ω, infStageQuadValue 1 A0 D0 B0 A D E B Q0 Q P H R0 R
    (x0s T ω) (xs T ω) ∂μ
  have hv_nn : ∀ T, 0 ≤ v T := fun T ↦
    integral_nonneg fun _ ↦ infStageQuadValue_nonneg hw hinf _ _
  let C_V : ℝ := D1_c * (La + ε) + D2_c * Cw
  have hC_V_nn : 0 ≤ C_V :=
    add_nonneg (mul_nonneg hD1_c (by linarith)) (mul_nonneg hD2_c hCw_nn)
  have hv_sum_bd : ∀ N : ℕ, T_1 ≤ N → ∑ k ∈ Finset.range N, v k ≤ D0_c + C_V * N := by
    intro N hN
    have hbdN := hdet_bd N
    simp only [one_pow, one_mul] at hbdN
    rw [sum_stageCost_eq_centralizedFiniteCost A0 D0 B0 A D E B Q0 Q P H R0 R hp g N
      fun s _ ↦ hu s] at hbdN
    have hN1 : 1 ≤ N := (le_max_right T_0 1).trans hN
    have hNpos : (0 : ℝ) < N := by positivity
    have hfc_le : centralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
        (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w N g ≤ (La + ε) * N := by
      have h1 := mul_le_mul_of_nonneg_left (ha_le N hN) hNpos.le
      dsimp only [a] at h1
      rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul, mul_comm (N : ℝ) (La + ε)] at h1
      exact h1
    have hw_le : ∑ k ∈ Finset.range N, ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w k i ω ⬝ᵥ w k i ω ∂μ) ≤ Cw * N := by
      calc ∑ k ∈ Finset.range N, ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
              (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w k i ω ⬝ᵥ w k i ω ∂μ)
          ≤ ∑ _k ∈ Finset.range N, Cw := Finset.sum_le_sum fun k _ ↦ hCw k
        _ = Cw * N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    have h1 := mul_le_mul_of_nonneg_left hfc_le hD1_c
    have h2 := mul_le_mul_of_nonneg_left hw_le hD2_c
    calc ∑ k ∈ Finset.range N, v k
        ≤ D0_c + D1_c * _ + D2_c * _ := hbdN
      _ ≤ D0_c + D1_c * ((La + ε) * N) + D2_c * (Cw * N) := by linarith
      _ = D0_c + C_V * N := by dsimp only [C_V]; ring
  have hv_lower : ∀ T' : ℕ,
      (∑ t ∈ Finset.range T', noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t) -
        centralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H) (fun _ ↦ R0)
          (fun _ ↦ R) x0_init x_init w0 w T' g ≤ v T' := fun T' ↦ by
    have hcomp := inf_finite_sum_completion_of_squares hn zero_lt_one A0 D0 B0 A D E B Q0 Q P H
      R0 R hp hw hinf hg T' fun s _ ↦ hu s
    simp only [one_pow, one_mul] at hcomp
    rw [sum_stageCost_eq_centralizedFiniteCost A0 D0 B0 A D E B Q0 Q P H R0 R hp g T'
      fun s _ ↦ hu s] at hcomp
    have hV0_nn : 0 ≤ ∫ ω, infStageQuadValue 1 A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0_init ω) (fun i ↦ x_init i ω) ∂μ :=
      integral_nonneg fun _ ↦ infStageQuadValue_nonneg hw hinf _ _
    have hgap_nn : 0 ≤ ∑ t ∈ Finset.range T', ∫ ω, infStageGap 1 A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s t ω) (xs t ω)
        (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t)
        (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t) ∂μ :=
      Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ infStageGap_nonneg hw hinf _ _ _ _
    dsimp only [v, x0s, xs]
    linarith [hcomp]
  let K_1 : ℝ := D0_c + C_V
  let K_2 : ℝ := C_V * (1 + δ)
  have hK_1_nn : 0 ≤ K_1 := add_nonneg hD0_c hC_V_nn
  let T_big : ℕ := Nat.ceil ((K_2 + K_1 + 1) / (δ * ε)) + T_1 + 1
  obtain ⟨T, hT_ge, hTb⟩ := Filter.frequently_atTop.mp hfreq_b T_big
  have hT_1 : T_1 ≤ T := (Nat.le_add_left T_1 _).trans ((Nat.le_add_right _ 1).trans hT_ge)
  have hT_pos : (0 : ℝ) < T := by
    have : 1 ≤ T := (le_max_right T_0 1).trans hT_1
    positivity
  have hT_big_real : (K_2 + K_1 + 1) / (δ * ε) ≤ T := by
    have hle : Nat.ceil ((K_2 + K_1 + 1) / (δ * ε)) ≤ T :=
      (Nat.le_add_right _ T_1).trans ((Nat.le_add_right _ 1).trans hT_ge)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hquad_big : K_2 * T + K_1 < δ * ε * (T : ℝ) ^ 2 := by
    have h1 : K_2 + K_1 + 1 ≤ δ * ε * T := by
      rwa [div_le_iff₀ (mul_pos hδ hε), mul_comm ((T : ℝ))] at hT_big_real
    have hT1_r : (1 : ℝ) ≤ T := by
      have : 1 ≤ T := (le_max_right T_0 1).trans hT_1
      exact_mod_cast this
    calc K_2 * T + K_1
        ≤ K_2 * T + K_1 * T := by nlinarith
      _ = (K_2 + K_1) * T := by ring
      _ < (K_2 + K_1 + 1) * T := by nlinarith
      _ ≤ (δ * ε * T) * T := by nlinarith
      _ = δ * ε * (T : ℝ) ^ 2 := by ring
  let M_j : ℕ := Nat.floor (δ * T) + 1
  have hMj_gt : δ * T < M_j := by
    dsimp only [M_j]; push_cast; exact Nat.lt_floor_add_one (δ * T)
  have hMj_le : (M_j : ℝ) ≤ δ * T + 1 := by
    dsimp only [M_j]; push_cast; linarith [Nat.floor_le (mul_nonneg hδ.le hT_pos.le)]
  have hv_block : ∀ j ∈ Finset.range M_j, ε * T ≤ v (T + j) := by
    intro j hj
    have hj_lt : j < M_j := Finset.mem_range.mp hj
    have hj_le_floor : j ≤ Nat.floor (δ * T) := Nat.lt_succ_iff.mp hj_lt
    have hj_real : (j : ℝ) ≤ δ * T :=
      (by exact_mod_cast hj_le_floor : (j : ℝ) ≤ (Nat.floor (δ * T) : ℝ)).trans
        (Nat.floor_le (mul_nonneg hδ.le hT_pos.le))
    have hTj1 : T_1 ≤ T + j := hT_1.trans (Nat.le_add_right T j)
    have hTj_pos : (0 : ℝ) < (T + j : ℕ) := by
      have : 1 ≤ T + j := (le_max_right T_0 1).trans hTj1
      positivity
    have hSn_ge : (T : ℝ) * (Lb - ε) ≤
        ∑ t ∈ Finset.range (T + j),
          noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t := by
      have hSnT : (T : ℝ) * (Lb - ε) ≤ ∑ t ∈ Finset.range T,
          noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t := by
        have h1 := mul_le_mul_of_nonneg_left hTb.le hT_pos.le
        dsimp only [b] at h1
        rwa [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul] at h1
      have hmono := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_add_right T j))
        (fun t _ _ ↦ noiseStageTrace_nonneg (μ := μ) hw hinf w0 w t)
      exact hSnT.trans hmono
    have hfc_le : centralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
        (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w (T + j) g ≤ (T : ℝ) * (La + 2 * ε) := by
      have h1 := mul_le_mul_of_nonneg_left (ha_le (T + j) hTj1) hTj_pos.le
      dsimp only [a] at h1
      rw [← mul_assoc, mul_inv_cancel₀ hTj_pos.ne', one_mul] at h1
      have hTj_real : ((T + j : ℕ) : ℝ) ≤ (1 + δ) * T := by push_cast; linarith
      calc centralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
              (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
              (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w (T + j) g
          ≤ ((T + j : ℕ) : ℝ) * (La + ε) := h1
        _ ≤ ((1 + δ) * T) * (La + ε) := mul_le_mul_of_nonneg_right hTj_real (by linarith)
        _ = (T : ℝ) * (La + ε + δ * (La + ε)) := by ring
        _ = (T : ℝ) * (La + 2 * ε) := by rw [hδ_mul]; ring
    have hLb_eq : Lb - ε = La + 3 * ε := by dsimp only [ε]; ring
    have hlow := hv_lower (T + j)
    rw [hLb_eq] at hSn_ge
    nlinarith
  have hsum_lower : δ * ε * (T : ℝ) ^ 2 < ∑ k ∈ Finset.range (T + M_j), v k := by
    have h1 : (M_j : ℝ) * (ε * T) ≤ ∑ j ∈ Finset.range M_j, v (T + j) := by
      calc (M_j : ℝ) * (ε * T) = ∑ _j ∈ Finset.range M_j, (ε * T) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range M_j, v (T + j) :=
            Finset.sum_le_sum fun j hj ↦ hv_block j hj
    have h2 : ∑ j ∈ Finset.range M_j, v (T + j) ≤ ∑ k ∈ Finset.range (T + M_j), v k := by
      rw [Finset.sum_range_add v T M_j]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ hv_nn k)
    have h3 : δ * ε * (T : ℝ) ^ 2 < (M_j : ℝ) * (ε * T) := by
      have hlt' := mul_lt_mul_of_pos_right hMj_gt (mul_pos hε hT_pos)
      calc δ * ε * (T : ℝ) ^ 2 = (δ * T) * (ε * T) := by ring
        _ < (M_j : ℝ) * (ε * T) := hlt'
    exact h3.trans_le (h1.trans h2)
  have hsum_upper : ∑ k ∈ Finset.range (T + M_j), v k ≤ K_2 * T + K_1 := by
    have h1 := hv_sum_bd (T + M_j) (hT_1.trans (Nat.le_add_right T M_j))
    have hTM : ((T + M_j : ℕ) : ℝ) ≤ (1 + δ) * T + 1 := by push_cast; linarith
    calc ∑ k ∈ Finset.range (T + M_j), v k
        ≤ D0_c + C_V * ((T + M_j : ℕ) : ℝ) := h1
      _ ≤ D0_c + C_V * ((1 + δ) * T + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hTM hC_V_nn)
      _ = K_2 * T + K_1 := by dsimp only [K_1, K_2]; ring
  linarith [hquad_big, hsum_lower, hsum_upper]

/-- Unconditional `ℝ≥0∞`-valued ergodic average-cost optimality of `infOptimalStrategy` at
$\beta = 1$ over all measurable centralized strategies under bounded primitive noise second moments
(Theorem 2B). -/
theorem infOptimalStrategy_ergodic_le_centralized (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) :
    decentralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) ≤
      centralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g := by
  by_cases hfin : centralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g = ⊤
  · rw [hfin]; exact le_top
  · have hfin_T : ∀ T : ℕ, centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
        (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g ≠ ⊤ := fun T ↦ by
      have hlt_top : centralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
          x0_init x_init w0 w g < ⊤ := lt_top_iff_ne_top.mpr hfin
      rw [centralizedErgodicCostENNReal_def] at hlt_top
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt_top)
      let T₁ := max (max T M) 1
      have hT₁_lt := hM T₁ ((le_max_right T M).trans (le_max_left _ 1))
      have hinv_ne : (ENNReal.ofReal (T₁ : ℝ))⁻¹ ≠ 0 := by
        rw [ne_eq, ENNReal.inv_eq_zero]; exact ENNReal.ofReal_ne_top
      have hfc₁_lt : centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
          (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
          (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T₁ g < ⊤ := by
        by_contra hge
        rw [not_lt, top_le_iff] at hge
        rw [hge, ENNReal.mul_top hinv_ne] at hT₁_lt
        exact not_top_lt hT₁_lt
      exact ((finiteCostENNReal_mono (μ := μ) A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g
        ((le_max_left T M).trans (le_max_left _ 1))).trans_lt hfc₁_lt).ne
    have hu : ∀ t : ℕ,
        MemLp (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
        ∀ i, MemLp (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
          (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ := fun t ↦
      (centralizedFiniteCostENNReal_ne_top_iff (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
        (fun _ ↦ R0) (fun _ ↦ R) hn hp (t + 1) (fun _ _ ↦ hw) hg).mp (hfin_T (t + 1)) t
        (Nat.lt_succ_self t)
    let a (T : ℕ) : ℝ := (T : ℝ)⁻¹ * centralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0)
      (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q)
      (fun _ ↦ P) (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g
    have ha_nn : ∀ T : ℕ, 0 ≤ a T := fun T ↦ by
      dsimp only [a]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) ?_
      rw [centralizedFiniteCost_def]
      exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ stageCost_nonneg hn hw _ _ _ _
    have hev_a : ∀ᶠ T : ℕ in Filter.atTop,
        (ENNReal.ofReal (T : ℝ))⁻¹ * centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0)
          (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q)
          (fun _ ↦ P) (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g =
        ENNReal.ofReal (a T) := by
      refine (Filter.eventually_ge_atTop 1).mono fun T hT ↦ ?_
      have hTpos : (0 : ℝ) < T := by positivity
      have hof := centralizedFiniteCostENNReal_eq_ofReal (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
        (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) hn hp T (fun _ _ ↦ hw) hg (hfin_T T)
      rw [hof, ← ENNReal.ofReal_inv_of_pos hTpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hTpos.le)]
    have hfin_a : Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (a T)) Filter.atTop ≠ ⊤ := by
      rwa [← Filter.limsup_congr hev_a]
    have hcg_eq : centralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
          x0_init x_init w0 w g =
        ENNReal.ofReal (centralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R
          x0_init x_init w0 w g) := by
      rw [centralizedErgodicCostENNReal_def, Filter.limsup_congr hev_a,
        (limsup_ennreal_ofReal_ne_top ha_nn hfin_a).2, centralizedErgodicCost_def]
    rw [decentralizedErgodicCostENNReal_infOptimalStrategy_eq_limsup_noise hn A0 D0 B0 A D E B
        Q0 Q P H R0 R hp hw hinf hbdd,
      ← decentralizedErgodicCost_infOptimalStrategy_eq_limsup_noise hn A0 D0 B0 A D E B Q0 Q P H
        R0 R hp hw hinf hbdd,
      hcg_eq]
    exact ENNReal.ofReal_le_ofReal (infOptimalStrategy_ergodic_le_centralized_real hn A0 D0 B0 A D E
      B Q0 Q P H R0 R hp hw hinf hbdd hg hfin)

/-- Unconditional `ℝ≥0∞`-valued ergodic average-cost optimality of `infOptimalStrategy` at
$\beta = 1$ over all measurable decentralized strategies under bounded primitive noise second
moments. -/
theorem infOptimalStrategy_ergodic_le_decentralized (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g) :
    decentralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) ≤
      decentralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g :=
  infOptimalStrategy_ergodic_le_centralized hn A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf hbdd
    hg.toCentralized

/-- Unconditional $\mathbb{R}$-valued ergodic average-cost optimality of `infOptimalStrategy` at
$\beta = 1$ over all finite-ergodic-cost measurable decentralized strategies. -/
theorem infOptimalStrategy_ergodic_le_decentralized_real (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g)
    (hfin : decentralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ≠ ⊤) :
    decentralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) ≤
      decentralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g :=
  infOptimalStrategy_ergodic_le_centralized_real hn A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf hbdd
    hg.toCentralized hfin
end ErgodicOptimality

/-! ### 3. Cesàro-limit specializations for convergent or stationary noise traces -/

section CesaroSpecializations
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ} {dx du : Type*} [Fintype dx] [DecidableEq dx] [Fintype du] [DecidableEq du]

/-- Exact $\mathbb{R}$-valued ergodic average cost of `infOptimalStrategy` when `noiseStageTrace`
converges to `c`. -/
theorem decentralizedErgodicCost_infOptimalStrategy_of_tendsto (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {c : ℝ} (hc : Tendsto (noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w)
      Filter.atTop (𝓝 c)) :
    decentralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) = c := by
  rw [decentralizedErgodicCost_infOptimalStrategy_eq_limsup_noise hn A0 D0 B0 A D E B Q0 Q P H
    R0 R hp hw hinf hbdd]
  exact (tendsto_cesaro_of_tendsto hc).limsup_eq

/-- Exact `ℝ≥0∞`-valued ergodic average cost of `infOptimalStrategy` when `noiseStageTrace`
converges to `c`. -/
theorem decentralizedErgodicCostENNReal_infOptimalStrategy_of_tendsto (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {c : ℝ} (hc : Tendsto (noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w)
      Filter.atTop (𝓝 c)) :
    decentralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) =
      ENNReal.ofReal c := by
  rw [decentralizedErgodicCostENNReal_infOptimalStrategy_eq_limsup_noise hn A0 D0 B0 A D E B
    Q0 Q P H R0 R hp hw hinf hbdd, (tendsto_cesaro_of_tendsto hc).limsup_eq]

/-- Exact $\mathbb{R}$-valued ergodic average cost of `infOptimalStrategy` for stationary
noise-trace covariance `∀ t, noiseStageTrace ... t = c`. -/
theorem decentralizedErgodicCost_infOptimalStrategy_of_eq (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {c : ℝ} (hc : ∀ t : ℕ, noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t = c) :
    decentralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) = c :=
  decentralizedErgodicCost_infOptimalStrategy_of_tendsto hn A0 D0 B0 A D E B Q0 Q P H R0 R hp hw
    hinf hbdd (tendsto_const_nhds.congr fun t ↦ (hc t).symm)

/-- Exact `ℝ≥0∞`-valued ergodic average cost of `infOptimalStrategy` for stationary noise-trace
covariance `∀ t, noiseStageTrace ... t = c`. -/
theorem decentralizedErgodicCostENNReal_infOptimalStrategy_of_eq (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {c : ℝ} (hc : ∀ t : ℕ, noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t = c) :
    decentralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) 1 A0 D0 B0 A D E B Q0 Q P H R0 R) = ENNReal.ofReal c :=
  decentralizedErgodicCostENNReal_infOptimalStrategy_of_tendsto hn A0 D0 B0 A D E B Q0 Q P H R0 R
    hp hw hinf hbdd (tendsto_const_nhds.congr fun t ↦ (hc t).symm)

/-- Lower bound on the `ℝ≥0∞`-valued ergodic average cost of any measurable centralized strategy `g`
when `noiseStageTrace` converges to `c`. -/
theorem infOptimalStrategy_ergodic_le_centralized_of_tendsto (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {c : ℝ} (hc : Tendsto (noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w)
      Filter.atTop (𝓝 c))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) :
    ENNReal.ofReal c ≤
      centralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g := by
  rw [← decentralizedErgodicCostENNReal_infOptimalStrategy_of_tendsto hn A0 D0 B0 A D E B Q0 Q P H
    R0 R hp hw hinf hbdd hc]
  exact infOptimalStrategy_ergodic_le_centralized hn A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf
    hbdd hg

/-- Lower bound on the `ℝ≥0∞`-valued ergodic average cost of any measurable decentralized strategy
`g` when `noiseStageTrace` converges to `c`. -/
theorem infOptimalStrategy_ergodic_le_decentralized_of_tendsto (hn : 1 ≤ n)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions 1 A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {c : ℝ} (hc : Tendsto (noiseStageTrace μ 1 A0 D0 B0 A D E B Q0 Q P H R0 R w0 w)
      Filter.atTop (𝓝 c))
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g) :
    ENNReal.ofReal c ≤
      decentralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g :=
  infOptimalStrategy_ergodic_le_centralized_of_tendsto hn A0 D0 B0 A D E B Q0 Q P H R0 R hp hw
    hinf hbdd hc hg.toCentralized
end CesaroSpecializations

end Papers.arxiv_2012_00239
