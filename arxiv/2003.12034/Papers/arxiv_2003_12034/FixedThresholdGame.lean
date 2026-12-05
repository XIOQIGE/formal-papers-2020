module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Mitev, Arsenia Chorti, E. Veronica
   Belmega, Martin Reed, "Man-in-the-Middle and Denial of Service Attacks in Wireless Secret Key
   Generation", arXiv:2003.12034 (v1), https://arxiv.org/abs/2003.12034. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2003_12034.SecretKeyRate

import Mathlib.Analysis.Convex.Jensen

/-!
# Stackelberg Equilibrium with Fixed Jamming Sensing Threshold

This module formalizes Section IV-A (lines 233–368) of Mitev, Chorti, Belmega, and Reed
(`arXiv:2003.12034v1`), modeling the zero-sum hierarchical Stackelberg game
$\mathcal{G} = (\{L, J\}, \{\mathcal{A}_L, \mathcal{A}_J(p)\}, C_K(p, \underline{\gamma}))$
between the legitimate users (leader $L$) and a reactive jammer (follower $J$) with a fixed
carrier-sensing threshold $p_{\text{th}}$.

## Main declarations

- `Papers.arxiv_2003_12034.leaderActionSet`: feasible transmit power interval
  $\mathcal{A}_L = [0, P]$.
- `Papers.arxiv_2003_12034.jammerActionSet`: threshold-dependent feasible jamming allocation
  set $\mathcal{A}_J(p)$ from Eq. (19).
- `Papers.arxiv_2003_12034.IsJammerBestResponse`,
  `Papers.arxiv_2003_12034.jammerBestResponseFn`: follower best response relation and uniform
  allocation map $\underline{\gamma}^*(p)$ from Eqs. (21)–(22).
- `Papers.arxiv_2003_12034.jammerBestResponseFn_isBestResponse`,
  `Papers.arxiv_2003_12034.isJammerBestResponse_iff_eq`: Lemma 2 (Eq. (22)), proving that
  uniform jamming across all $N$ subcarriers is the unique best response when $p > p_{\text{th}}$.
- `Papers.arxiv_2003_12034.IsFixedThresholdStackelbergEq`,
  `Papers.arxiv_2003_12034.isFixedThresholdStackelbergEq_iff_of_threshold_lt`: Theorem 1
  (Eq. (25)), characterizing the unique or two-point Stackelberg equilibria according to
  $P \lesseqqgtr p_{\text{th}}(\sigma_J^2 \Gamma + 1)$.
- `Papers.arxiv_2003_12034.deviationLossFullPower`,
  `Papers.arxiv_2003_12034.deviationLossThreshold`: relative deviation loss metrics $F$ and $D$
  from Eqs. (27)–(28).

## Source correspondence

Anchored to `main.tex` (`arXiv:2003.12034v1`, Section IV-A,
lines 233–368):

- Eq. (19) (`main.tex:236-241`): `leaderActionSet`, `jammerActionSet`.
- Eqs. (20)–(22) (`main.tex:245-267`): `IsJammerBestResponse`, `jammerBestResponseFn`,
  `IsFixedThresholdStackelbergEq`.
- Lemma 2 & Eq. (22) (`main.tex:260-286`): `jammerBestResponseFn_isBestResponse`,
  `isJammerBestResponse_iff_eq`.
- Eq. (24) (`main.tex:289-294`): `sumKeyRate_jammerBestResponseFn`.
- Trivial regime $P \le p_{\text{th}}$ (`main.tex:258`):
  `isFixedThresholdStackelbergEq_of_le_threshold`.
- Theorem 1 & Eq. (25) (`main.tex:297-345`): `subcarrierRate_full_lt_threshold_iff`,
  `subcarrierRate_threshold_lt_full_iff`, `subcarrierRate_full_eq_threshold_iff`,
  `isFixedThresholdStackelbergEq_iff_of_threshold_lt`.
- Eqs. (27)–(28) (`main.tex:363-366`): `deviationLossFullPower`, `deviationLossThreshold`.
-/

public section

namespace Papers.arxiv_2003_12034

/-- Feasible action set $\mathcal{A}_L = [0, P]$ of the legitimate leader $L$. -/
@[expose] def leaderActionSet (P : ℝ) : Set ℝ :=
  Set.Icc 0 P

/-- Feasible jamming power allocation set $\mathcal{A}_J(p)$ of the reactive jammer $J$ with
fixed sensing threshold $p_{\text{th}}$ and average power budget $\Gamma$
(Eq. (19) of `arXiv:2003.12034v1`). -/
@[expose] noncomputable def jammerActionSet (N : ℕ) (Γ pTh p : ℝ) : Set (Fin N → ℝ) :=
  if p ≤ pTh then
    {fun _ ↦ 0}
  else
    {γ : Fin N → ℝ | (∀ i, 0 ≤ γ i) ∧ ∑ i : Fin N, γ i ≤ (N : ℝ) * Γ}

/-- Predicate stating that $\underline{\gamma}$ is a best response of player $J$ in
$\mathcal{A}_J(p)$ to leader power $p$ (Eq. (21)). -/
@[expose] def IsJammerBestResponse {N : ℕ} (σSq σJSq Γ pTh p : ℝ) (γ : Fin N → ℝ) : Prop :=
  γ ∈ jammerActionSet N Γ pTh p ∧
    ∀ γ' ∈ jammerActionSet N Γ pTh p, sumKeyRate σSq σJSq p γ ≤ sumKeyRate σSq σJSq p γ'

/-- Closed-form uniform best response allocation $\underline{\gamma}^*(p)$ of player $J$
(Eq. (22)): $(0, \dots, 0)$ if $p \le p_{\text{th}}$, and $(\Gamma, \dots, \Gamma)$
if $p > p_{\text{th}}$. -/
@[expose] noncomputable def jammerBestResponseFn (N : ℕ) (Γ pTh p : ℝ) : Fin N → ℝ :=
  if p ≤ pTh then fun _ ↦ 0 else fun _ ↦ Γ

/-- Stackelberg equilibrium predicate for the fixed-threshold game $\mathcal{G}$ (Eq. (20)):
$p^{\text{SE}} \in \mathcal{A}_L$, $\underline{\gamma}^{\text{SE}}$ is a jammer best response to
$p^{\text{SE}}$, and $p^{\text{SE}}$ maximizes $C_K(p, \underline{\gamma}^*(p))$ over
$\mathcal{A}_L$. -/
@[expose] def IsFixedThresholdStackelbergEq {N : ℕ} (σSq σJSq P Γ pTh : ℝ)
    (p : ℝ) (γ : Fin N → ℝ) : Prop :=
  p ∈ leaderActionSet P ∧
    IsJammerBestResponse σSq σJSq Γ pTh p γ ∧
    ∀ p' ∈ leaderActionSet P,
      sumKeyRate σSq σJSq p' (jammerBestResponseFn N Γ pTh p') ≤ sumKeyRate σSq σJSq p γ

/-- Membership in `jammerActionSet` when $p \le p_{\text{th}}$. -/
@[simp]
theorem mem_jammerActionSet_of_le {N : ℕ} {Γ pTh p : ℝ} (hp : p ≤ pTh) {γ : Fin N → ℝ} :
    γ ∈ jammerActionSet N Γ pTh p ↔ γ = fun _ ↦ 0 := by
  simp [jammerActionSet, hp]

/-- Membership in `jammerActionSet` when $p > p_{\text{th}}$. -/
@[simp]
theorem mem_jammerActionSet_of_gt {N : ℕ} {Γ pTh p : ℝ} (hp : pTh < p) {γ : Fin N → ℝ} :
    γ ∈ jammerActionSet N Γ pTh p ↔ (∀ i, 0 ≤ γ i) ∧ ∑ i : Fin N, γ i ≤ (N : ℝ) * Γ := by
  simp [jammerActionSet, not_le.mpr hp]

/-- Unfolding of `jammerBestResponseFn` when $p \le p_{\text{th}}$. -/
@[simp]
theorem jammerBestResponseFn_of_le {N : ℕ} {Γ pTh p : ℝ} (hp : p ≤ pTh) :
    jammerBestResponseFn N Γ pTh p = fun _ ↦ 0 := by
  simp [jammerBestResponseFn, hp]

/-- Unfolding of `jammerBestResponseFn` when $p > p_{\text{th}}$. -/
@[simp]
theorem jammerBestResponseFn_of_gt {N : ℕ} {Γ pTh p : ℝ} (hp : pTh < p) :
    jammerBestResponseFn N Γ pTh p = fun _ ↦ Γ := by
  simp [jammerBestResponseFn, not_le.mpr hp]

/-- Simplified sum-rate $C_K(p, \underline{\gamma}^*(p))$ under the jammer's best response
(Eq. (24) of `arXiv:2003.12034v1`). -/
theorem sumKeyRate_jammerBestResponseFn (N : ℕ) (σSq σJSq Γ pTh p : ℝ) :
    sumKeyRate σSq σJSq p (jammerBestResponseFn N Γ pTh p) =
      if p ≤ pTh then
        (N : ℝ) * subcarrierRate σSq σJSq p 0
      else
        (N : ℝ) * subcarrierRate σSq σJSq p Γ := by
  by_cases hp : p ≤ pTh
  · simp [hp]
  · have hp' : pTh < p := not_le.mp hp
    simp [hp, hp']

/-- Average power of a feasible jamming allocation is bounded by $\Gamma$ when $N \ge 1$. -/
private lemma avg_le_of_sum_le {N : ℕ} (hN : 0 < N) {Γ : ℝ} {γ : Fin N → ℝ}
    (hsum : ∑ i : Fin N, γ i ≤ (N : ℝ) * Γ) :
    (∑ i : Fin N, γ i) / (N : ℝ) ≤ Γ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rwa [div_le_iff₀ hNpos, mul_comm]

/-- Jensen lower bound $N R(p, \bar{\gamma}) \le C_K(p, \underline{\gamma})$ on $N$ subcarriers. -/
private lemma mul_subcarrierRate_avg_le_sumKeyRate {N : ℕ} (hN : 0 < N)
    {σSq σJSq p : ℝ} (hσ : 0 ≤ σSq) (hσJ : 0 ≤ σJSq) (hp : 0 ≤ p)
    {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    (N : ℝ) * subcarrierRate σSq σJSq p ((∑ i : Fin N, γ i) / (N : ℝ)) ≤
      sumKeyRate σSq σJSq p γ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hconv := subcarrierRate_convexOn_gamma hσ hσJ hp
  have hj := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin N ↦ (1 : ℝ) / N)
    (p := γ) (fun _ _ ↦ by positivity) (by simp [hNne]) (fun i _ ↦ hγ i)
  have havg : ∑ i : Fin N, ((1 : ℝ) / N) • γ i = (∑ i : Fin N, γ i) / (N : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
    ring
  have hsum : ∑ i : Fin N, ((1 : ℝ) / N) • subcarrierRate σSq σJSq p (γ i) =
      sumKeyRate σSq σJSq p γ / (N : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, sumKeyRate_def]
    ring
  rw [havg, hsum, le_div_iff₀ hNpos, mul_comm] at hj
  exact hj

/-- **Lemma 2 (Eq. (22)) — Optimality of uniform jamming**:
for any $p \in \mathcal{A}_L$, the uniform allocation $\underline{\gamma}^*(p)$ (equal to
$(0, \dots, 0)$ for $p \le p_{\text{th}}$ and $(\Gamma, \dots, \Gamma)$ for $p > p_{\text{th}}$)
is a best response minimizing $C_K(p, \underline{\gamma})$ over $\mathcal{A}_J(p)$. -/
theorem jammerBestResponseFn_isBestResponse {N : ℕ} (hN : 0 < N)
    {σSq σJSq Γ pTh p : ℝ} (hσ : 0 ≤ σSq) (hσJ : 0 ≤ σJSq) (hΓ : 0 ≤ Γ) (hp : 0 ≤ p) :
    IsJammerBestResponse σSq σJSq Γ pTh p (jammerBestResponseFn N Γ pTh p) := by
  by_cases hpTh : p ≤ pTh
  · refine ⟨(mem_jammerActionSet_of_le hpTh).mpr (jammerBestResponseFn_of_le hpTh),
      fun γ' hγ' ↦ ?_⟩
    rw [mem_jammerActionSet_of_le hpTh] at hγ'
    rw [jammerBestResponseFn_of_le hpTh, hγ']
  · have hpGt : pTh < p := not_le.mp hpTh
    rw [jammerBestResponseFn_of_gt hpGt]
    refine ⟨(mem_jammerActionSet_of_gt hpGt).mpr ⟨fun _ ↦ hΓ, by simp⟩, fun γ' hγ' ↦ ?_⟩
    rcases (mem_jammerActionSet_of_gt hpGt).mp hγ' with ⟨hγ'0, hγ'sum⟩
    rw [sumKeyRate_const]
    have havg_le : (∑ i : Fin N, γ' i) / (N : ℝ) ≤ Γ := avg_le_of_sum_le hN hγ'sum
    have havg_nonneg : 0 ≤ (∑ i : Fin N, γ' i) / (N : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ hγ'0 i) (Nat.cast_nonneg N)
    have hanti := subcarrierRate_antitoneOn_gamma hσ hσJ hp havg_nonneg hΓ havg_le
    calc
      (N : ℝ) * subcarrierRate σSq σJSq p Γ ≤
          (N : ℝ) * subcarrierRate σSq σJSq p ((∑ i : Fin N, γ' i) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg N)
      _ ≤ sumKeyRate σSq σJSq p γ' :=
        mul_subcarrierRate_avg_le_sumKeyRate hN hσ hσJ hp hγ'0

/-- **Uniqueness strengthening of Lemma 2**: when $N \ge 1$, $\sigma^2 > 0$,
$\sigma_J^2 > 0$, $\Gamma > 0$, and $p > 0$, $\underline{\gamma}^*(p)$ is the *unique* best
response of player $J$ in $\mathcal{A}_J(p)$. -/
theorem isJammerBestResponse_iff_eq {N : ℕ} (hN : 0 < N)
    {σSq σJSq Γ pTh p : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) (hp : 0 < p)
    {γ : Fin N → ℝ} :
    IsJammerBestResponse σSq σJSq Γ pTh p γ ↔ γ = jammerBestResponseFn N Γ pTh p := by
  constructor
  · intro ⟨hγ_mem, hγ_min⟩
    by_cases hpTh : p ≤ pTh
    · rw [jammerBestResponseFn_of_le hpTh]
      exact (mem_jammerActionSet_of_le hpTh).mp hγ_mem
    · have hpGt : pTh < p := not_le.mp hpTh
      rw [jammerBestResponseFn_of_gt hpGt]
      rcases (mem_jammerActionSet_of_gt hpGt).mp hγ_mem with ⟨hγ0, hγsum⟩
      have hunif_mem : (fun _ : Fin N ↦ Γ) ∈ jammerActionSet N Γ pTh p :=
        (mem_jammerActionSet_of_gt hpGt).mpr ⟨fun _ ↦ hΓ.le, by simp⟩
      have hle_unif := hγ_min _ hunif_mem
      rw [sumKeyRate_const] at hle_unif
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      have havg_nonneg : 0 ≤ (∑ i : Fin N, γ i) / (N : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun i _ ↦ hγ0 i) hNpos.le
      have havg_le : (∑ i : Fin N, γ i) / (N : ℝ) ≤ Γ := avg_le_of_sum_le hN hγsum
      have hanti_le : subcarrierRate σSq σJSq p Γ ≤
          subcarrierRate σSq σJSq p ((∑ i : Fin N, γ i) / (N : ℝ)) :=
        (subcarrierRate_strictAntiOn_gamma hσ hσJ hp).antitoneOn havg_nonneg hΓ.le havg_le
      have hj_le := mul_subcarrierRate_avg_le_sumKeyRate hN hσ.le hσJ.le hp.le hγ0
      have havg_eq_Γ : (∑ i : Fin N, γ i) / (N : ℝ) = Γ := by
        by_contra hne
        have hlt : (∑ i : Fin N, γ i) / (N : ℝ) < Γ := lt_of_le_of_ne havg_le hne
        have hstrict := subcarrierRate_strictAntiOn_gamma hσ hσJ hp havg_nonneg hΓ.le hlt
        have hmul_lt : (N : ℝ) * subcarrierRate σSq σJSq p Γ <
            (N : ℝ) * subcarrierRate σSq σJSq p ((∑ i : Fin N, γ i) / (N : ℝ)) :=
          mul_lt_mul_of_pos_left hstrict hNpos
        linarith
      have hsum_eq : sumKeyRate σSq σJSq p γ =
          (N : ℝ) * subcarrierRate σSq σJSq p ((∑ i : Fin N, γ i) / (N : ℝ)) := by
        have hmul_eq : (N : ℝ) * subcarrierRate σSq σJSq p ((∑ i : Fin N, γ i) / (N : ℝ)) =
            (N : ℝ) * subcarrierRate σSq σJSq p Γ := by
          rw [havg_eq_Γ]
        linarith
      have hsconv := subcarrierRate_strictConvexOn_gamma hσ hσJ hp
      have heq_on := (hsconv.map_sum_eq_iff (t := Finset.univ) (w := fun _ : Fin N ↦ (1 : ℝ) / N)
        (p := γ) (fun _ _ ↦ by positivity) (by simp [hNne]) (fun i _ ↦ hγ0 i)).mp ?_
      · ext i
        have hi := heq_on i (Finset.mem_univ i)
        have havg' : ∑ j : Fin N, ((1 : ℝ) / N) • γ j = Γ := by
          simp only [smul_eq_mul, ← Finset.mul_sum]
          calc
            (1 : ℝ) / N * ∑ j : Fin N, γ j = (∑ j : Fin N, γ j) / (N : ℝ) := by ring
            _ = Γ := havg_eq_Γ
        rw [havg'] at hi
        exact hi
      · have havg' : ∑ j : Fin N, ((1 : ℝ) / N) • γ j = (∑ j : Fin N, γ j) / (N : ℝ) := by
          simp only [smul_eq_mul, ← Finset.mul_sum]
          ring
        have hsum' : ∑ j : Fin N, ((1 : ℝ) / N) • subcarrierRate σSq σJSq p (γ j) =
            sumKeyRate σSq σJSq p γ / (N : ℝ) := by
          simp only [smul_eq_mul, ← Finset.mul_sum, sumKeyRate_def]
          ring
        rw [havg', hsum', hsum_eq]
        field_simp [hNne]
  · rintro rfl
    exact jammerBestResponseFn_isBestResponse hN hσ.le hσJ.le hΓ.le hp.le

/-- **Trivial regime $P \le p_{\text{th}}$ (`main.tex:258`)**: when the jammer's sensing
threshold exceeds the maximum available pilot power ($P \le p_{\text{th}}$), the jammer never
detects any transmission and the unique Stackelberg equilibrium is $(P, (0, \dots, 0))$. -/
theorem isFixedThresholdStackelbergEq_of_le_threshold {N : ℕ} (hN : 0 < N)
    {σSq σJSq P Γ pTh : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ)
    (hP : 0 < P) (hPTh : P ≤ pTh) {p : ℝ} {γ : Fin N → ℝ} :
    IsFixedThresholdStackelbergEq σSq σJSq P Γ pTh p γ ↔ p = P ∧ γ = fun _ ↦ 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · intro ⟨hp_mem, hbr, hmax⟩
    rcases hp_mem with ⟨hp0, hpP⟩
    have hp_le_Th : p ≤ pTh := le_trans hpP hPTh
    have hγ_eq : γ = fun _ ↦ 0 := (mem_jammerActionSet_of_le hp_le_Th).mp hbr.1
    have hp_eq : p = P := by
      by_contra hne
      have hlt : p < P := lt_of_le_of_ne hpP hne
      have hP_mem : P ∈ leaderActionSet P := ⟨hP.le, le_rfl⟩
      have hopt := hmax P hP_mem
      rw [jammerBestResponseFn_of_le hPTh, hγ_eq, sumKeyRate_const, sumKeyRate_const] at hopt
      have hmono := subcarrierRate_strictMonoOn_power hσ hσJ.le le_rfl hp0 hP.le hlt
      linarith [mul_lt_mul_of_pos_left hmono hNpos]
    exact ⟨hp_eq, hγ_eq⟩
  · rintro ⟨rfl, rfl⟩
    have hbrP := jammerBestResponseFn_isBestResponse (pTh := pTh) hN hσ.le hσJ.le hΓ.le hP.le
    rw [jammerBestResponseFn_of_le hPTh] at hbrP
    refine ⟨⟨hP.le, le_rfl⟩, hbrP, fun p' hp' ↦ ?_⟩
    have hp'Th : p' ≤ pTh := le_trans hp'.2 hPTh
    rw [jammerBestResponseFn_of_le hp'Th, sumKeyRate_const, sumKeyRate_const]
    exact mul_le_mul_of_nonneg_left
      (subcarrierRate_monotoneOn_power hσ.le hσJ.le le_rfl hp'.1 hP.le hp'.2) hNpos.le

/-- Polynomial factorization underlying the quadratic comparison in the proof of Theorem 1
(`main.tex:342`): comparing $R(P, \Gamma)$ with $R(p_{\text{th}}, 0)$ reduces to the sign of
$P - p_{\text{th}}(\sigma_J^2 \Gamma + 1)$. -/
private lemma rate_full_sub_threshold_sign (σSq σJSq P Γ pTh : ℝ) :
    (P * σSq + (1 + Γ * σJSq)) ^ 2 * (2 * (pTh * σSq) + 1) -
      (pTh * σSq + 1) ^ 2 * ((1 + Γ * σJSq) * (2 * (P * σSq) + (1 + Γ * σJSq))) =
      σSq ^ 2 * (P - pTh * (σJSq * Γ + 1)) *
        (P * (2 * pTh * σSq + 1) + (σJSq * Γ + 1) * pTh) := by
  ring

/-- Core rate comparison in Theorem 1 (`main.tex:340-345`):
$R(P, \Gamma) < R(p_{\text{th}}, 0)$ iff $P < p_{\text{th}}(\sigma_J^2 \Gamma + 1)$. -/
theorem subcarrierRate_full_lt_threshold_iff {σSq σJSq P Γ pTh : ℝ}
    (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) (hpTh : 0 ≤ pTh) (hP : 0 < P) :
    subcarrierRate σSq σJSq P Γ < subcarrierRate σSq σJSq pTh 0 ↔
      P < pTh * (σJSq * Γ + 1) := by
  rcases eq_or_lt_of_le hpTh with rfl | hpTh'
  · simp only [subcarrierRate_zero_left, zero_mul]
    exact ⟨fun h ↦ False.elim ((subcarrierRate_pos hσ hσJ.le hP hΓ.le).not_gt h),
      fun h ↦ False.elim (hP.not_gt h)⟩
  · rw [subcarrierRate_eq_logb_div hσ hσJ.le hP hΓ.le,
      subcarrierRate_eq_logb_div hσ hσJ.le hpTh' le_rfl]
    simp only [zero_mul, add_zero, one_mul]
    have hden1 : 0 < (1 + Γ * σJSq) * (2 * (P * σSq) + (1 + Γ * σJSq)) := by positivity
    have hden2 : 0 < 2 * (pTh * σSq) + 1 := by positivity
    have hnum1 : 0 < (P * σSq + (1 + Γ * σJSq)) ^ 2 := by positivity
    have hnum2 : 0 < (pTh * σSq + 1) ^ 2 := by positivity
    rw [Real.logb_lt_logb_iff (by norm_num) (div_pos hnum1 hden1) (div_pos hnum2 hden2),
      div_lt_div_iff₀ hden1 hden2, ← sub_neg,
      rate_full_sub_threshold_sign]
    have hfac : 0 < σSq ^ 2 * (P * (2 * pTh * σSq + 1) + (σJSq * Γ + 1) * pTh) := by positivity
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

/-- Symmetric strict inequality
$R(p_{\text{th}}, 0) < R(P, \Gamma) \iff p_{\text{th}}(\sigma_J^2 \Gamma + 1) < P$. -/
theorem subcarrierRate_threshold_lt_full_iff {σSq σJSq P Γ pTh : ℝ}
    (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) (hpTh : 0 ≤ pTh) (hP : 0 < P) :
    subcarrierRate σSq σJSq pTh 0 < subcarrierRate σSq σJSq P Γ ↔
      pTh * (σJSq * Γ + 1) < P := by
  rcases eq_or_lt_of_le hpTh with rfl | hpTh'
  · simp only [subcarrierRate_zero_left, zero_mul]
    exact ⟨fun _ ↦ hP, fun _ ↦ subcarrierRate_pos hσ hσJ.le hP hΓ.le⟩
  · rw [subcarrierRate_eq_logb_div hσ hσJ.le hP hΓ.le,
      subcarrierRate_eq_logb_div hσ hσJ.le hpTh' le_rfl]
    simp only [zero_mul, add_zero, one_mul]
    have hden1 : 0 < (1 + Γ * σJSq) * (2 * (P * σSq) + (1 + Γ * σJSq)) := by positivity
    have hden2 : 0 < 2 * (pTh * σSq) + 1 := by positivity
    have hnum1 : 0 < (P * σSq + (1 + Γ * σJSq)) ^ 2 := by positivity
    have hnum2 : 0 < (pTh * σSq + 1) ^ 2 := by positivity
    rw [Real.logb_lt_logb_iff (by norm_num) (div_pos hnum2 hden2) (div_pos hnum1 hden1),
      div_lt_div_iff₀ hden2 hden1, ← sub_pos,
      rate_full_sub_threshold_sign]
    have hfac : 0 < σSq ^ 2 * (P * (2 * pTh * σSq + 1) + (σJSq * Γ + 1) * pTh) := by positivity
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

/-- Tie condition
$R(P, \Gamma) = R(p_{\text{th}}, 0) \iff P = p_{\text{th}}(\sigma_J^2 \Gamma + 1)$. -/
theorem subcarrierRate_full_eq_threshold_iff {σSq σJSq P Γ pTh : ℝ}
    (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) (hpTh : 0 ≤ pTh) (hP : 0 < P) :
    subcarrierRate σSq σJSq P Γ = subcarrierRate σSq σJSq pTh 0 ↔
      P = pTh * (σJSq * Γ + 1) := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((subcarrierRate_full_lt_threshold_iff hσ hσJ hΓ hpTh hP).mpr hlt).ne heq
    · exact ((subcarrierRate_threshold_lt_full_iff hσ hσJ hΓ hpTh hP).mpr hgt).ne' heq
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((subcarrierRate_full_lt_threshold_iff hσ hσJ hΓ hpTh hP).mp hlt).ne heq
    · exact ((subcarrierRate_threshold_lt_full_iff hσ hσJ hΓ hpTh hP).mp hgt).ne' heq

/-- **Theorem 1 (Eq. (25)) — Stackelberg equilibrium with fixed
$p_{\text{th}}$**: for $N \ge 1$, $\sigma^2 > 0$, $\sigma_J^2 > 0$, $\Gamma > 0$, and
$0 \le p_{\text{th}} < P$, the Stackelberg equilibrium set of $\mathcal{G}$ is:
- $\{(p_{\text{th}}, (0, \dots, 0))\}$ when $P < p_{\text{th}}(\sigma_J^2 \Gamma + 1)$,
- $\{(P, (\Gamma, \dots, \Gamma))\}$ when $P > p_{\text{th}}(\sigma_J^2 \Gamma + 1)$, and
- $\{(p_{\text{th}}, (0, \dots, 0)), (P, (\Gamma, \dots, \Gamma))\}$ when
  $P = p_{\text{th}}(\sigma_J^2 \Gamma + 1)$. -/
theorem isFixedThresholdStackelbergEq_iff_of_threshold_lt {N : ℕ} (hN : 0 < N)
    {σSq σJSq P Γ pTh : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ)
    (hpTh : 0 ≤ pTh) (hThP : pTh < P) {p : ℝ} {γ : Fin N → ℝ} :
    IsFixedThresholdStackelbergEq σSq σJSq P Γ pTh p γ ↔
      (P < pTh * (σJSq * Γ + 1) ∧ p = pTh ∧ γ = fun _ ↦ 0) ∨
      (pTh * (σJSq * Γ + 1) < P ∧ p = P ∧ γ = fun _ ↦ Γ) ∨
      (P = pTh * (σJSq * Γ + 1) ∧
        ((p = pTh ∧ γ = fun _ ↦ 0) ∨ (p = P ∧ γ = fun _ ↦ Γ))) := by
  have hP : 0 < P := lt_of_le_of_lt hpTh hThP
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpTh_mem : pTh ∈ leaderActionSet P := ⟨hpTh, hThP.le⟩
  have hP_mem : P ∈ leaderActionSet P := ⟨hP.le, le_rfl⟩
  have hcand : ∀ q ∈ leaderActionSet P,
      sumKeyRate σSq σJSq q (jammerBestResponseFn N Γ pTh q) ≤
        max ((N : ℝ) * subcarrierRate σSq σJSq pTh 0)
          ((N : ℝ) * subcarrierRate σSq σJSq P Γ) := by
    intro q ⟨hq0, hqP⟩
    rw [sumKeyRate_jammerBestResponseFn]
    split_ifs with hqTh
    · apply le_max_of_le_left
      exact mul_le_mul_of_nonneg_left
        (subcarrierRate_monotoneOn_power hσ.le hσJ.le le_rfl hq0 hpTh hqTh) hNpos.le
    · apply le_max_of_le_right
      exact mul_le_mul_of_nonneg_left
        (subcarrierRate_monotoneOn_power hσ.le hσJ.le hΓ.le hq0 hP.le hqP) hNpos.le
  constructor
  · intro ⟨⟨hp0, hpP⟩, hbr, hmax⟩
    have hγ_eq : γ = jammerBestResponseFn N Γ pTh p :=
      (isJammerBestResponse_iff_eq hN hσ hσJ hΓ (by
        by_contra hp_le
        have hp_zero : p = 0 := le_antisymm (not_lt.mp hp_le) hp0
        subst hp_zero
        have hoptP := hmax P hP_mem
        rw [jammerBestResponseFn_of_gt hThP, sumKeyRate_const] at hoptP
        have hzero : sumKeyRate σSq σJSq 0 γ = 0 := by simp [sumKeyRate_def]
        rw [hzero] at hoptP
        have hposP := mul_pos hNpos (subcarrierRate_pos hσ hσJ.le hP hΓ.le)
        linarith)).mp hbr
    have hval_p : sumKeyRate σSq σJSq p γ =
        if p ≤ pTh then (N : ℝ) * subcarrierRate σSq σJSq p 0
        else (N : ℝ) * subcarrierRate σSq σJSq p Γ := by
      rw [hγ_eq, sumKeyRate_jammerBestResponseFn]
    have hp_two : (p = pTh ∧ γ = fun _ ↦ 0) ∨ (p = P ∧ γ = fun _ ↦ Γ) := by
      by_cases hpTh_le : p ≤ pTh
      · left
        have hp_eq : p = pTh := by
          by_contra hne
          have hlt : p < pTh := lt_of_le_of_ne hpTh_le hne
          have hoptTh := hmax pTh hpTh_mem
          simp only [hval_p, hpTh_le, ↓reduceIte, jammerBestResponseFn_of_le le_rfl,
            sumKeyRate_const] at hoptTh
          have hmono := subcarrierRate_strictMonoOn_power hσ hσJ.le le_rfl hp0 hpTh hlt
          linarith [mul_lt_mul_of_pos_left hmono hNpos]
        subst hp_eq
        exact ⟨rfl, by rw [hγ_eq, jammerBestResponseFn_of_le le_rfl]⟩
      · right
        have hpTh_gt : pTh < p := not_le.mp hpTh_le
        have hp_eq : p = P := by
          by_contra hne
          have hlt : p < P := lt_of_le_of_ne hpP hne
          have hoptP := hmax P hP_mem
          simp only [hval_p, hpTh_le, ↓reduceIte, jammerBestResponseFn_of_gt hThP,
            sumKeyRate_const] at hoptP
          have hmono := subcarrierRate_strictMonoOn_power hσ hσJ.le hΓ.le hp0 hP.le hlt
          linarith [mul_lt_mul_of_pos_left hmono hNpos]
        subst hp_eq
        exact ⟨rfl, by rw [hγ_eq, jammerBestResponseFn_of_gt hThP]⟩
    rcases lt_trichotomy P (pTh * (σJSq * Γ + 1)) with hlt | heq | hgt
    · left
      refine ⟨hlt, ?_⟩
      rcases hp_two with h1 | ⟨rfl, rfl⟩
      · exact h1
      · exfalso
        have hoptTh := hmax pTh hpTh_mem
        rw [jammerBestResponseFn_of_le le_rfl, sumKeyRate_const, sumKeyRate_const] at hoptTh
        have hr_lt := (subcarrierRate_full_lt_threshold_iff hσ hσJ hΓ hpTh hP).mpr hlt
        linarith [mul_lt_mul_of_pos_left hr_lt hNpos]
    · right; right
      exact ⟨heq, hp_two⟩
    · right; left
      refine ⟨hgt, ?_⟩
      rcases hp_two with ⟨rfl, rfl⟩ | h2
      · exfalso
        have hoptP := hmax P hP_mem
        rw [jammerBestResponseFn_of_gt hThP, sumKeyRate_const, sumKeyRate_const] at hoptP
        have hr_gt := (subcarrierRate_threshold_lt_full_iff hσ hσJ hΓ hpTh hP).mpr hgt
        linarith [mul_lt_mul_of_pos_left hr_gt hNpos]
      · exact h2
  · intro hcases
    have hle_case : subcarrierRate σSq σJSq P Γ ≤ subcarrierRate σSq σJSq pTh 0 →
        IsFixedThresholdStackelbergEq σSq σJSq P Γ pTh pTh (fun _ : Fin N ↦ 0) := by
      intro hr_le
      have hbrTh := jammerBestResponseFn_isBestResponse (pTh := pTh) hN hσ.le hσJ.le hΓ.le hpTh
      rw [jammerBestResponseFn_of_le le_rfl] at hbrTh
      refine ⟨hpTh_mem, hbrTh, fun q hq ↦ ?_⟩
      rw [sumKeyRate_const]
      have h1 := hcand q hq
      have h2 : max ((N : ℝ) * subcarrierRate σSq σJSq pTh 0)
          ((N : ℝ) * subcarrierRate σSq σJSq P Γ) =
          (N : ℝ) * subcarrierRate σSq σJSq pTh 0 :=
        max_eq_left (mul_le_mul_of_nonneg_left hr_le hNpos.le)
      linarith
    have hge_case : subcarrierRate σSq σJSq pTh 0 ≤ subcarrierRate σSq σJSq P Γ →
        IsFixedThresholdStackelbergEq σSq σJSq P Γ pTh P (fun _ : Fin N ↦ Γ) := by
      intro hr_ge
      have hbrP := jammerBestResponseFn_isBestResponse (pTh := pTh) hN hσ.le hσJ.le hΓ.le hP.le
      rw [jammerBestResponseFn_of_gt hThP] at hbrP
      refine ⟨hP_mem, hbrP, fun q hq ↦ ?_⟩
      rw [sumKeyRate_const]
      have h1 := hcand q hq
      have h2 : max ((N : ℝ) * subcarrierRate σSq σJSq pTh 0)
          ((N : ℝ) * subcarrierRate σSq σJSq P Γ) =
          (N : ℝ) * subcarrierRate σSq σJSq P Γ :=
        max_eq_right (mul_le_mul_of_nonneg_left hr_ge hNpos.le)
      linarith
    rcases hcases with ⟨hlt, rfl, rfl⟩ | ⟨hgt, rfl, rfl⟩ | ⟨heq, hbranch⟩
    · exact hle_case ((subcarrierRate_full_lt_threshold_iff hσ hσJ hΓ hpTh hP).mpr hlt).le
    · exact hge_case ((subcarrierRate_threshold_lt_full_iff hσ hσJ hΓ hpTh hP).mpr hgt).le
    · have hr_eq := (subcarrierRate_full_eq_threshold_iff hσ hσJ hΓ hpTh hP).mpr heq
      rcases hbranch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hle_case hr_eq.le
      · exact hge_case hr_eq.ge

/-- Equilibrium sum-rate $C_K^{\text{SE}}$ in the fixed-threshold game for
$0 \le p_{\text{th}} < P$. -/
@[expose] noncomputable def fixedThresholdEqRate (N : ℕ) (σSq σJSq P Γ pTh : ℝ) : ℝ :=
  if P < pTh * (σJSq * Γ + 1) then
    (N : ℝ) * subcarrierRate σSq σJSq pTh 0
  else
    (N : ℝ) * subcarrierRate σSq σJSq P Γ

/-- Definitional unfolding lemma for `fixedThresholdEqRate`. -/
theorem fixedThresholdEqRate_def (N : ℕ) (σSq σJSq P Γ pTh : ℝ) :
    fixedThresholdEqRate N σSq σJSq P Γ pTh =
      if P < pTh * (σJSq * Γ + 1) then
        (N : ℝ) * subcarrierRate σSq σJSq pTh 0
      else
        (N : ℝ) * subcarrierRate σSq σJSq P Γ :=
  rfl

/-- Relative sum-rate loss
$F = (C_K^{\text{SE}} - C_K(P, (\Gamma, \dots, \Gamma))) / C_K^{\text{SE}}$
when player $L$ always transmits at full power $P$ (Eq. (27) of `arXiv:2003.12034v1`). -/
@[expose] noncomputable def deviationLossFullPower (N : ℕ) (σSq σJSq P Γ pTh : ℝ) : ℝ :=
  (fixedThresholdEqRate N σSq σJSq P Γ pTh - sumKeyRate σSq σJSq P (fun _ : Fin N ↦ Γ)) /
    fixedThresholdEqRate N σSq σJSq P Γ pTh

/-- Definitional unfolding lemma for `deviationLossFullPower`. -/
theorem deviationLossFullPower_def (N : ℕ) (σSq σJSq P Γ pTh : ℝ) :
    deviationLossFullPower N σSq σJSq P Γ pTh =
      (fixedThresholdEqRate N σSq σJSq P Γ pTh - sumKeyRate σSq σJSq P (fun _ : Fin N ↦ Γ)) /
        fixedThresholdEqRate N σSq σJSq P Γ pTh :=
  rfl

/-- Relative sum-rate loss
$D = (C_K^{\text{SE}} - C_K(p_{\text{th}}, (0, \dots, 0))) / C_K^{\text{SE}}$
when player $L$ always transmits at threshold $p_{\text{th}}$ (Eq. (28) of `arXiv:2003.12034v1`). -/
@[expose] noncomputable def deviationLossThreshold (N : ℕ) (σSq σJSq P Γ pTh : ℝ) : ℝ :=
  (fixedThresholdEqRate N σSq σJSq P Γ pTh - sumKeyRate σSq σJSq pTh (fun _ : Fin N ↦ 0)) /
    fixedThresholdEqRate N σSq σJSq P Γ pTh

/-- Definitional unfolding lemma for `deviationLossThreshold`. -/
theorem deviationLossThreshold_def (N : ℕ) (σSq σJSq P Γ pTh : ℝ) :
    deviationLossThreshold N σSq σJSq P Γ pTh =
      (fixedThresholdEqRate N σSq σJSq P Γ pTh - sumKeyRate σSq σJSq pTh (fun _ : Fin N ↦ 0)) /
        fixedThresholdEqRate N σSq σJSq P Γ pTh :=
  rfl

/-- The relative deviation loss $F$ is nonnegative for all $0 \le p_{\text{th}} < P$. -/
theorem deviationLossFullPower_nonneg {N : ℕ} (hN : 0 < N)
    {σSq σJSq P Γ pTh : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ)
    (hpTh : 0 ≤ pTh) (hThP : pTh < P) :
    0 ≤ deviationLossFullPower N σSq σJSq P Γ pTh := by
  have hP : 0 < P := lt_of_le_of_lt hpTh hThP
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [deviationLossFullPower_def, fixedThresholdEqRate_def]
  split_ifs with hlt
  · have hr_lt := (subcarrierRate_full_lt_threshold_iff hσ hσJ hΓ hpTh hP).mpr hlt
    have hpTh_pos : 0 < pTh := by
      by_contra h0
      have hpTh0 : pTh = 0 := le_antisymm (not_lt.mp h0) hpTh
      rw [hpTh0, zero_mul] at hlt
      linarith
    have hden : 0 < (N : ℝ) * subcarrierRate σSq σJSq pTh 0 :=
      mul_pos hNpos (subcarrierRate_pos hσ hσJ.le hpTh_pos le_rfl)
    rw [sumKeyRate_const]
    exact div_nonneg (by nlinarith) hden.le
  · simp

/-- The relative deviation loss $D$ is nonnegative for all $0 \le p_{\text{th}} < P$. -/
theorem deviationLossThreshold_nonneg {N : ℕ} (hN : 0 < N)
    {σSq σJSq P Γ pTh : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ)
    (hpTh : 0 ≤ pTh) (hThP : pTh < P) :
    0 ≤ deviationLossThreshold N σSq σJSq P Γ pTh := by
  have hP : 0 < P := lt_of_le_of_lt hpTh hThP
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [deviationLossThreshold_def, fixedThresholdEqRate_def]
  split_ifs with hlt
  · simp
  · have hge : pTh * (σJSq * Γ + 1) ≤ P := not_lt.mp hlt
    have hr_ge : subcarrierRate σSq σJSq pTh 0 ≤ subcarrierRate σSq σJSq P Γ := by
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact ((subcarrierRate_full_eq_threshold_iff hσ hσJ hΓ hpTh hP).mpr heq.symm).ge
      · exact ((subcarrierRate_threshold_lt_full_iff hσ hσJ hΓ hpTh hP).mpr hgt).le
    have hden : 0 < (N : ℝ) * subcarrierRate σSq σJSq P Γ :=
      mul_pos hNpos (subcarrierRate_pos hσ hσJ.le hP hΓ.le)
    rw [sumKeyRate_const]
    exact div_nonneg (by nlinarith) hden.le

end Papers.arxiv_2003_12034
