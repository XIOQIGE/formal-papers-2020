module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guidan Yao, Ahmed M. Bedewy, Ness B.
   Shroff, "Battle between Rate and Error in Minimizing Age of Information", arXiv:2012.09351
   (v1), https://arxiv.org/abs/2012.09351. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2012_09351.MultiRateModel

/-!
# Multi-Rate Non-Supermodularity and Non-Monotonicity Counterexamples

This module proves that for $N = 3$ transmission rates with strictly decreasing delays
$d = (3, 2, 1)$, strictly increasing error probabilities $p = (1/10, 2/3, 7/8)$, and strictly
increasing mean delays $(10/3, 6, 8)$, the multi-rate monotonicity and $Q^\alpha$ supermodularity
claims in Section 5 of Guidan Yao, Ahmed M. Bedewy, and Ness B. Shroff, *"Battle
between Rate and Error in Minimizing Age of Information"* (`arXiv:2012.09351v1`), do not hold.

## Main declarations

- `erratum3Delays`, `erratum3Probs`, `erratum3CounterPolicy`, `erratum3AvgPot`: explicit $3$-rate
  parameters, non-monotone optimal policy `0 ↦ 1, 1 ↦ 2, a ≥ 2 ↦ 0`, and average-cost potential.
- `erratum_multirate_qval_not_supermodular`, `erratum_multirate_qval_not_submodular`: refutation
  of $Q^\alpha(a, u)$ supermodularity and submodularity.
- `erratum_multirate_disc_policy_not_monotone`,
  `erratum_multirate_vanishing_discount_avg_policy_not_monotone`: refutation of monotonicity for
  both $\alpha$-discounted optimal and average-cost optimal stationary policies.

## Source correspondence

- `simu_conclusion.tex` (Section 5 `\label{diss}`, lines 6–11).

## Formalization Notes

- Formalizes the $N = 3$ multi-rate counterexamples documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2012_09351

section MultiRateCounterexamples

/-- Transmission delays $(3, 2, 1)$ for the $3$-rate counterexample, satisfying
$d_0 > d_1 > d_2 > 0$. -/
noncomputable def erratum3Delays : Fin 3 → ℝ := ![3, 2, 1]

/-- Transmission error probabilities $(1/10, 2/3, 7/8)$ for the $3$-rate counterexample,
satisfying $0 < p_0 < p_1 < p_2 < 1$ and strictly increasing mean delays $10/3 < 6 < 8$. -/
noncomputable def erratum3Probs : Fin 3 → ℝ := ![1 / 10, 2 / 3, 7 / 8]

private lemma erratum3_d_vals :
    erratum3Delays 0 = 3 ∧ erratum3Delays 1 = 2 ∧ erratum3Delays 2 = 1 := by
  norm_num [erratum3Delays]

private lemma erratum3_p_vals :
    erratum3Probs 0 = 1 / 10 ∧ erratum3Probs 1 = 2 / 3 ∧ erratum3Probs 2 = 7 / 8 := by
  norm_num [erratum3Probs]

/-- Positivity of all three transmission delays in `erratum3Delays`. -/
lemma erratum3_hd : ∀ j : Fin 3, 0 < erratum3Delays j := by
  intro j; fin_cases j <;> norm_num [erratum3Delays]

/-- Nonnegativity of all three error probabilities in `erratum3Probs`. -/
lemma erratum3_hp₀ : ∀ j : Fin 3, 0 ≤ erratum3Probs j := by
  intro j; fin_cases j <;> norm_num [erratum3Probs]

/-- Every error probability in `erratum3Probs` is strictly less than $1$. -/
lemma erratum3_hp₁ : ∀ j : Fin 3, erratum3Probs j < 1 := by
  intro j; fin_cases j <;> norm_num [erratum3Probs]

private lemma fin3_cases (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp

private lemma multiBellmanOp_fin3 (d p : Fin 3 → ℝ) (β α : ℝ)
    (f : MultiAgeState d → ℝ) (a : MultiAgeState d) :
    multiBellmanOp d p β α f a =
      min (multiQVal d p β α f a 0)
        (min (multiQVal d p β α f a 1) (multiQVal d p β α f a 2)) := by
  rw [multiBellmanOp_def]
  refine le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ 0))
    (le_min (Finset.inf'_le _ (Finset.mem_univ 1)) (Finset.inf'_le _ (Finset.mem_univ 2))))
    ((Finset.le_inf'_iff Finset.univ_nonempty (fun u ↦ multiQVal d p β α f a u)).mpr fun u _ ↦ ?_)
  rcases fin3_cases u with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma erratum3_multiAge_nat (a : MultiAgeState erratum3Delays) :
    (a : ℝ) = 0 ∨ (a : ℝ) = 1 ∨ 2 ≤ (a : ℝ) := by
  rcases a with ⟨x, c, hx⟩
  obtain ⟨hd0, hd1, hd2⟩ := erratum3_d_vals
  have heq : x = ((3 * c 0 + 2 * c 1 + c 2 : ℕ) : ℝ) := by
    rw [hx, Fin.sum_univ_three, hd0, hd1, hd2]; push_cast; ring
  change x = 0 ∨ x = 1 ∨ 2 ≤ x; rw [heq]
  set m : ℕ := 3 * c 0 + 2 * c 1 + c 2
  rcases Nat.lt_trichotomy m 1 with hm0 | hm1 | hm2
  · left; exact_mod_cast (by omega : m = 0)
  · right; left; simp [hm1]
  · right; right; exact_mod_cast hm2

private noncomputable def erratum3DiscVal (a : MultiAgeState erratum3Delays) : ℝ :=
  if (a : ℝ) = 0 then -111535 / 1802
  else if (a : ℝ) = 1 then -36514450 / 631601
  else 3000 / 901 * (a : ℝ) - 55050 / 901

private lemma erratum3DiscVal_bound :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ a : MultiAgeState erratum3Delays, |erratum3DiscVal a| ≤ C₁ * (a : ℝ) + C₀ := by
  refine ⟨100, 10, by norm_num, fun a ↦ ?_⟩
  have ha := MultiAgeState.nonneg (fun j ↦ (erratum3_hd j).le) a
  dsimp only [erratum3DiscVal]; split_ifs with h0 h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [abs_le]; constructor <;> linarith

private lemma erratum3DiscVal_q_ge2 (a : MultiAgeState erratum3Delays) (ha2 : 2 ≤ (a : ℝ)) :
    multiQVal erratum3Delays erratum3Probs 5 (99 / 100) erratum3DiscVal a 0 = erratum3DiscVal a ∧
    erratum3DiscVal a + 1 / 2 ≤
      multiQVal erratum3Delays erratum3Probs 5 (99 / 100) erratum3DiscVal a 1 ∧
    erratum3DiscVal a + 1 / 2 ≤
      multiQVal erratum3Delays erratum3Probs 5 (99 / 100) erratum3DiscVal a 2 := by
  obtain ⟨hd0, hd1, hd2⟩ := erratum3_d_vals
  obtain ⟨hp0, hp1, hp2⟩ := erratum3_p_vals
  rw [multiQVal_def, multiQVal_def, multiQVal_def]
  dsimp only [erratum3DiscVal]
  simp only [multiInstCost_def, MultiAgeState.coe_addDelay, MultiAgeState.coe_ofDelay,
    hd0, hd1, hd2, hp0, hp1, hp2]
  have hne : (a : ℝ) ≠ 0 ∧ (a : ℝ) ≠ 1 ∧ (a : ℝ) + 3 ≠ 0 ∧ (a : ℝ) + 3 ≠ 1 ∧
      (a : ℝ) + 2 ≠ 0 ∧ (a : ℝ) + 2 ≠ 1 ∧ (a : ℝ) + 1 ≠ 0 ∧ (a : ℝ) + 1 ≠ 1 := by
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
    hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2, ↓reduceIte]
  norm_num; refine ⟨by ring, by linarith, by linarith⟩

private lemma erratum3DiscVal_q_evals :
    let a0 : MultiAgeState erratum3Delays := 0
    let a1 : MultiAgeState erratum3Delays := MultiAgeState.ofDelay erratum3Delays 2
    let a2 : MultiAgeState erratum3Delays := MultiAgeState.ofDelay erratum3Delays 1
    let Q := multiQVal erratum3Delays erratum3Probs 5 (99 / 100) erratum3DiscVal
    Q a0 0 = -55050 / 901 ∧ Q a0 1 = -111535 / 1802 ∧ Q a0 2 = -38991510 / 631601 ∧
    Q a1 0 = -52050 / 901 ∧ Q a1 1 = -103971 / 1802 ∧ Q a1 2 = -36514450 / 631601 ∧
    Q a2 0 = -49050 / 901 ∧ Q a2 1 = -107 / 2 ∧ Q a2 2 = -136244501 / 2526404 := by
  intro a0 a1 a2 Q
  obtain ⟨hd0, hd1, hd2⟩ := erratum3_d_vals
  obtain ⟨hp0, hp1, hp2⟩ := erratum3_p_vals
  dsimp only [Q, a0, a1, a2]
  simp only [multiQVal_def, multiInstCost_def]
  dsimp only [erratum3DiscVal]
  simp only [MultiAgeState.coe_zero, MultiAgeState.coe_addDelay, MultiAgeState.coe_ofDelay,
    hd0, hd1, hd2, hp0, hp1, hp2]
  norm_num

private lemma erratum3DiscVal_bellman_fix (a : MultiAgeState erratum3Delays) :
    multiBellmanOp erratum3Delays erratum3Probs 5 (99 / 100) erratum3DiscVal a =
      erratum3DiscVal a := by
  have hev := erratum3DiscVal_q_evals
  obtain ⟨_, _, hd2⟩ := erratum3_d_vals
  rw [multiBellmanOp_fin3]
  rcases erratum3_multiAge_nat a with h0 | h1 | h2
  · have ha : a = 0 := MultiAgeState.ext h0; subst ha
    rw [hev.1, hev.2.1, hev.2.2.1]
    simp only [erratum3DiscVal, MultiAgeState.coe_zero, ↓reduceIte]
    norm_num
  · have ha : a = MultiAgeState.ofDelay erratum3Delays 2 := MultiAgeState.ext h1; subst ha
    rw [hev.2.2.2.1, hev.2.2.2.2.1, hev.2.2.2.2.2.1]
    simp only [erratum3DiscVal, MultiAgeState.coe_ofDelay, hd2]; norm_num
  · obtain ⟨h0, h1', h2'⟩ := erratum3DiscVal_q_ge2 a h2
    rw [h0, min_eq_left (le_min (by linarith) (by linarith))]

/-- Non-monotone stationary policy `0 ↦ 1, 1 ↦ 2, a ≥ 2 ↦ 0` on `erratum3Delays`. -/
noncomputable def erratum3CounterPolicy : MultiStationaryPolicy erratum3Delays := fun a ↦
  if (a : ℝ) = 0 then 1 else if (a : ℝ) = 1 then 2 else 0

private lemma erratum3CounterPolicy_greedy (a : MultiAgeState erratum3Delays) :
    multiQVal erratum3Delays erratum3Probs 5 (99 / 100) erratum3DiscVal a
      (erratum3CounterPolicy a) = erratum3DiscVal a := by
  have hev := erratum3DiscVal_q_evals
  obtain ⟨_, _, hd2⟩ := erratum3_d_vals
  rcases erratum3_multiAge_nat a with h0 | h1 | h2
  · have ha : a = 0 := MultiAgeState.ext h0; subst ha
    rw [show erratum3CounterPolicy 0 = 1 by simp [erratum3CounterPolicy, MultiAgeState.coe_zero],
      show erratum3DiscVal 0 = -111535 / 1802 by simp [erratum3DiscVal, MultiAgeState.coe_zero],
      hev.2.1]
  · have ha : a = MultiAgeState.ofDelay erratum3Delays 2 := MultiAgeState.ext h1; subst ha
    rw [show erratum3CounterPolicy (MultiAgeState.ofDelay erratum3Delays 2) = 2 by
        simp [erratum3CounterPolicy, MultiAgeState.coe_ofDelay, hd2],
      show erratum3DiscVal (MultiAgeState.ofDelay erratum3Delays 2) = -36514450 / 631601 by
        simp [erratum3DiscVal, MultiAgeState.coe_ofDelay, hd2], hev.2.2.2.2.2.1]
  · have ha0 : (a : ℝ) ≠ 0 := by linarith
    have ha1 : (a : ℝ) ≠ 1 := by linarith
    rw [show erratum3CounterPolicy a = 0 by simp [erratum3CounterPolicy, ha0, ha1]]
    exact (erratum3DiscVal_q_ge2 a h2).1

/-- For the $3$-rate MDP with $d = (3, 2, 1)$, $p = (1/10, 2/3, 7/8)$, mean delays
$(10/3, 6, 8)$, $\beta = 5$, and $\alpha = 99/100$, the $\alpha$-discounted $Q$-function violates
supermodularity at $a_1 = 0 < a_2 = 1$ and $u_1 = 1 < u_2 = 2$:
$Q^\alpha(1, 2) - Q^\alpha(1, 1) = -145229/1263202 < 203015/1263202 =
Q^\alpha(0, 2) - Q^\alpha(0, 1)$. -/
theorem erratum_multirate_qval_not_supermodular :
    let d := erratum3Delays
    let p := erratum3Probs
    let a₁ : MultiAgeState d := 0
    let a₂ : MultiAgeState d := MultiAgeState.ofDelay d 2
    let Q := multiQVal d p 5 (99 / 100)
      (fun x ↦ multiOptDiscCost d p erratum3_hp₀ (fun j ↦ (erratum3_hp₁ j).le) x 5 (99 / 100))
    d 2 < d 1 ∧ d 1 < d 0 ∧ 0 < d 2 ∧
    0 < p 0 ∧ p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < 1 ∧
    meanDelay (d 0) (p 0) < meanDelay (d 1) (p 1) ∧
    meanDelay (d 1) (p 1) < meanDelay (d 2) (p 2) ∧
    a₁ < a₂ ∧ (1 : Fin 3) < (2 : Fin 3) ∧
    Q a₂ 2 - Q a₂ 1 < Q a₁ 2 - Q a₁ 1 := by
  intro d p a₁ a₂ Q
  obtain ⟨hd0, hd1, hd2⟩ := erratum3_d_vals
  obtain ⟨hp0, hp1, hp2⟩ := erratum3_p_vals
  have hV_eq := (multiOptDiscCost_eq_of_bellman_fix erratum3_hd erratum3_hp₀ erratum3_hp₁ 5
    (by norm_num) (by norm_num) erratum3DiscVal erratum3DiscVal_bound erratum3DiscVal_bellman_fix
    erratum3CounterPolicy erratum3CounterPolicy_greedy).1
  have hQ_eq : Q = multiQVal d p 5 (99 / 100) erratum3DiscVal := by
    ext a u; dsimp only [Q, d, p]; rw [multiQVal_def, multiQVal_def, hV_eq, hV_eq]
  have hev := erratum3DiscVal_q_evals
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith,
    by rw [meanDelay_def, meanDelay_def]; dsimp only [d, p]; rw [hd0, hd1, hp0, hp1]; norm_num,
    by rw [meanDelay_def, meanDelay_def]; dsimp only [d, p]; rw [hd1, hd2, hp1, hp2]; norm_num,
    by change (a₁ : ℝ) < (a₂ : ℝ); dsimp only [a₁, a₂, d]; rw [MultiAgeState.coe_zero,
      MultiAgeState.coe_ofDelay, hd2]; norm_num,
    by decide, by rw [hQ_eq]; dsimp only [a₁, a₂, d, p]; rw [hev.2.1, hev.2.2.1,
      hev.2.2.2.2.1, hev.2.2.2.2.2.1]; norm_num⟩

/-- For the $3$-rate MDP with $d = (3, 2, 1)$ and $p = (1/10, 2/3, 7/8)$, $Q^\alpha$ violates
submodularity at $a_0 = 0 < a_1 = 1$ and $u_1 = 0 < u_2 = 1$:
$Q^\alpha(0, 1) - Q^\alpha(0, 0) = -1435/1802 < 129/1802 = Q^\alpha(1, 1) - Q^\alpha(1, 0)$. -/
theorem erratum_multirate_qval_not_submodular :
    let d := erratum3Delays
    let p := erratum3Probs
    let a₀ : MultiAgeState d := 0
    let a₁ : MultiAgeState d := MultiAgeState.ofDelay d 2
    let Q := multiQVal d p 5 (99 / 100)
      (fun x ↦ multiOptDiscCost d p erratum3_hp₀ (fun j ↦ (erratum3_hp₁ j).le) x 5 (99 / 100))
    a₀ < a₁ ∧ (0 : Fin 3) < (1 : Fin 3) ∧
    Q a₀ 1 - Q a₀ 0 < Q a₁ 1 - Q a₁ 0 := by
  intro d p a₀ a₁ Q
  obtain ⟨_, _, hd2⟩ := erratum3_d_vals
  have hV_eq := (multiOptDiscCost_eq_of_bellman_fix erratum3_hd erratum3_hp₀ erratum3_hp₁ 5
    (by norm_num) (by norm_num) erratum3DiscVal erratum3DiscVal_bound erratum3DiscVal_bellman_fix
    erratum3CounterPolicy erratum3CounterPolicy_greedy).1
  have hQ_eq : Q = multiQVal d p 5 (99 / 100) erratum3DiscVal := by
    ext a u; dsimp only [Q, d, p]; rw [multiQVal_def, multiQVal_def, hV_eq, hV_eq]
  have hev := erratum3DiscVal_q_evals
  exact ⟨by change (a₀ : ℝ) < (a₁ : ℝ); dsimp only [a₀, a₁, d]; rw [MultiAgeState.coe_zero,
      MultiAgeState.coe_ofDelay, hd2]; norm_num,
    by decide,
    by rw [hQ_eq]; dsimp only [a₀, a₁, d, p]; rw [hev.1, hev.2.1, hev.2.2.2.1, hev.2.2.2.2.1]
       norm_num⟩

/-- Every stationary policy $\pi : \mathcal{S}_3 \to \mathrm{Fin}\,3$ achieving optimal
$\alpha$-discounted cost from all initial states for `erratum3Delays` and `erratum3Probs` at
$\beta = 5$ and $\alpha = 99/100$ must satisfy $\pi(0) = 1$, $\pi(1) = 2$, $\pi(2) = 0$, and is
therefore neither non-increasing nor non-decreasing. -/
theorem erratum_multirate_disc_policy_not_monotone :
    let d := erratum3Delays
    let p := erratum3Probs
    let a0 : MultiAgeState d := 0
    let a1 : MultiAgeState d := MultiAgeState.ofDelay d 2
    let a2 : MultiAgeState d := MultiAgeState.ofDelay d 1
    (∀ π : MultiStationaryPolicy d,
      (∀ a₀ : MultiAgeState d,
        multiDiscCostFrom d p erratum3_hp₀ (fun j ↦ (erratum3_hp₁ j).le)
          π.toCausalPolicy a₀ 5 (99 / 100) =
        multiOptDiscCost d p erratum3_hp₀ (fun j ↦ (erratum3_hp₁ j).le) a₀ 5 (99 / 100)) →
      π a0 = 1 ∧ π a1 = 2 ∧ π a2 = 0 ∧ ¬ Antitone π ∧ ¬ Monotone π) := by
  intro d p a0 a1 a2 π hπ
  obtain ⟨_, hd1, hd2⟩ := erratum3_d_vals
  have hbell := (multiOptDiscCost_eq_of_bellman_fix erratum3_hd erratum3_hp₀ erratum3_hp₁ 5
    (by norm_num) (by norm_num) erratum3DiscVal erratum3DiscVal_bound erratum3DiscVal_bellman_fix
    erratum3CounterPolicy erratum3CounterPolicy_greedy).2 π hπ
  have hev := erratum3DiscVal_q_evals
  have hpi0 : π a0 = 1 := by
    have hq := hbell a0
    have hV0 : erratum3DiscVal a0 = -111535 / 1802 := by
      simp [a0, d, erratum3DiscVal, MultiAgeState.coe_zero]
    rcases fin3_cases (π a0) with h | h | h
    · rw [h, hV0, hev.1] at hq; norm_num at hq
    · exact h
    · rw [h, hV0, hev.2.2.1] at hq; norm_num at hq
  have hpi1 : π a1 = 2 := by
    have hq := hbell a1
    have hV1 : erratum3DiscVal a1 = -36514450 / 631601 := by
      simp [a1, d, erratum3DiscVal, MultiAgeState.coe_ofDelay, hd2]
    rcases fin3_cases (π a1) with h | h | h
    · rw [h, hV1, hev.2.2.2.1] at hq; norm_num at hq
    · rw [h, hV1, hev.2.2.2.2.1] at hq; norm_num at hq
    · exact h
  have hpi2 : π a2 = 0 := by
    have hq := hbell a2
    have hV2 : erratum3DiscVal a2 = -49050 / 901 := by
      simp [a2, d, erratum3DiscVal, MultiAgeState.coe_ofDelay, hd1]; norm_num
    rcases fin3_cases (π a2) with h | h | h
    · exact h
    · rw [h, hV2, hev.2.2.2.2.2.2.2.1] at hq; norm_num at hq
    · rw [h, hV2, hev.2.2.2.2.2.2.2.2] at hq; norm_num at hq
  have h01 : a0 ≤ a1 := by
    change (a0 : ℝ) ≤ (a1 : ℝ)
    dsimp only [a0, a1, d]; rw [MultiAgeState.coe_zero, MultiAgeState.coe_ofDelay, hd2]; norm_num
  have h12 : a1 ≤ a2 := by
    change (a1 : ℝ) ≤ (a2 : ℝ)
    dsimp only [a1, a2, d]; rw [MultiAgeState.coe_ofDelay, MultiAgeState.coe_ofDelay, hd1, hd2]
    norm_num
  exact ⟨hpi0, hpi1, hpi2,
    fun (hant : Antitone π) ↦ by
      have h := hant h01; rw [hpi0, hpi1] at h; exact absurd h (by decide),
    fun (hmon : Monotone π) ↦ by
      have h := hmon h12; rw [hpi1, hpi2] at h; exact absurd h (by decide)⟩

/-- Average-cost relative potential on `erratum3Delays`. -/
noncomputable def erratum3AvgPot (a : MultiAgeState erratum3Delays) : ℝ :=
  if (a : ℝ) = 0 then 0 else if (a : ℝ) = 1 then 57 / 14 else 10 / 3 * (a : ℝ) + 5 / 6

/-- The non-monotone policy `π* : 0 ↦ 1, 1 ↦ 2, a ≥ 2 ↦ 0` uniquely attains the strict minimum
in the average-cost Poisson optimality equation at $(g, h)$ ($g = -1/2$, $h(0) = 0$,
$h(1) = 57/14$, $h(a) = \frac{10}{3} a + \frac{5}{6}$ for $a \ge 2$), achieves optimal average
cost `-1/2` from every initial state, and is neither non-increasing nor non-decreasing. -/
theorem erratum_multirate_vanishing_discount_avg_policy_not_monotone :
    let d := erratum3Delays
    let p := erratum3Probs
    let πstar : MultiStationaryPolicy d := erratum3CounterPolicy
    let g : ℝ := -1 / 2
    let h := erratum3AvgPot
    (∀ a, g + h a = multiInstCost d a (πstar a) 5 +
      p (πstar a) * h (MultiAgeState.addDelay d a (πstar a)) +
      (1 - p (πstar a)) * h (MultiAgeState.ofDelay d (πstar a))) ∧
    (∀ a u, u ≠ πstar a → g + h a < multiInstCost d a u 5 +
      p u * h (MultiAgeState.addDelay d a u) +
      (1 - p u) * h (MultiAgeState.ofDelay d u)) ∧
    (∀ a₀, multiAvgCostFrom d p erratum3_hp₀ (fun j ↦ (erratum3_hp₁ j).le)
      πstar.toCausalPolicy a₀ 5 = g ∧
      multiOptAvgCostFrom d p erratum3_hp₀ (fun j ↦ (erratum3_hp₁ j).le) a₀ 5 = g) ∧
    ¬ Antitone πstar ∧ ¬ Monotone πstar := by
  intro d p πstar g h
  obtain ⟨hd0, hd1, hd2⟩ := erratum3_d_vals
  obtain ⟨hp0, hp1, hp2⟩ := erratum3_p_vals
  have hQ : ∀ a : MultiAgeState d,
      (multiInstCost d a 0 5 + p 0 * h (MultiAgeState.addDelay d a 0) +
        (1 - p 0) * h (MultiAgeState.ofDelay d 0) =
        if (a : ℝ) = 0 then 1 / 3 else if (a : ℝ) = 1 then 11 / 3
        else 10 / 3 * (a : ℝ) + 1 / 3) ∧
      (multiInstCost d a 1 5 + p 1 * h (MultiAgeState.addDelay d a 1) +
        (1 - p 1) * h (MultiAgeState.ofDelay d 1) =
        if (a : ℝ) = 0 then -1 / 2 else if (a : ℝ) = 1 then 67 / 18
        else 38 / 9 * (a : ℝ) - 1 / 2) ∧
      (multiInstCost d a 2 5 + p 2 * h (MultiAgeState.addDelay d a 2) +
        (1 - p 2) * h (MultiAgeState.ofDelay d 2) =
        if (a : ℝ) = 0 then -3 / 7 else if (a : ℝ) = 1 then 25 / 7
        else 47 / 12 * (a : ℝ) - 29 / 84) := fun a ↦ by
    rcases erratum3_multiAge_nat a with h0 | h1 | h2
    · have ha : a = 0 := MultiAgeState.ext h0; subst ha
      dsimp only [h, erratum3AvgPot, d, p]
      simp only [multiInstCost_def, MultiAgeState.coe_zero, MultiAgeState.coe_addDelay,
        MultiAgeState.coe_ofDelay, hd0, hd1, hd2, hp0, hp1, hp2]; norm_num
    · have ha : a = MultiAgeState.ofDelay erratum3Delays 2 := MultiAgeState.ext h1; subst ha
      dsimp only [h, erratum3AvgPot, d, p]
      simp only [multiInstCost_def, MultiAgeState.coe_addDelay, MultiAgeState.coe_ofDelay,
        hd0, hd1, hd2, hp0, hp1, hp2]; norm_num
    · dsimp only [h, erratum3AvgPot, d, p]
      simp only [multiInstCost_def, MultiAgeState.coe_addDelay, MultiAgeState.coe_ofDelay,
        hd0, hd1, hd2, hp0, hp1, hp2]
      have hne : (a : ℝ) ≠ 0 ∧ (a : ℝ) ≠ 1 ∧ (a : ℝ) + 3 ≠ 0 ∧ (a : ℝ) + 3 ≠ 1 ∧
          (a : ℝ) + 2 ≠ 0 ∧ (a : ℝ) + 2 ≠ 1 ∧ (a : ℝ) + 1 ≠ 0 ∧ (a : ℝ) + 1 ≠ 1 :=
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith⟩
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2, ↓reduceIte]
      norm_num; refine ⟨by ring, by ring, by ring⟩
  have hpi : ∀ a : MultiAgeState d,
      (a = 0 → πstar a = 1) ∧ (a = MultiAgeState.ofDelay d 2 → πstar a = 2) ∧
      (2 ≤ (a : ℝ) → πstar a = 0) := fun a ↦
    ⟨fun h0 ↦ by subst h0; simp [πstar, erratum3CounterPolicy, MultiAgeState.coe_zero],
     fun h1 ↦ by subst h1; simp [πstar, erratum3CounterPolicy, MultiAgeState.coe_ofDelay, d, hd2],
     fun h2 ↦ by
       have ha0 : (a : ℝ) ≠ 0 := by linarith
       have ha1 : (a : ℝ) ≠ 1 := by linarith
       simp [πstar, erratum3CounterPolicy, ha0, ha1]⟩
  have heq : ∀ a, g + h a = multiInstCost d a (πstar a) 5 +
      p (πstar a) * h (MultiAgeState.addDelay d a (πstar a)) +
      (1 - p (πstar a)) * h (MultiAgeState.ofDelay d (πstar a)) := fun a ↦ by
    obtain ⟨hq0, hq1, hq2⟩ := hQ a
    rcases erratum3_multiAge_nat a with h0 | h1 | h2
    · have ha : a = 0 := MultiAgeState.ext h0; subst ha; rw [(hpi 0).1 rfl, hq1]
      dsimp only [g, h, erratum3AvgPot]; simp only [MultiAgeState.coe_zero, ↓reduceIte]; norm_num
    · have ha : a = MultiAgeState.ofDelay erratum3Delays 2 := MultiAgeState.ext h1; subst ha
      rw [(hpi _).2.1 rfl, hq2]
      dsimp only [g, h, erratum3AvgPot]; simp only [MultiAgeState.coe_ofDelay, d, hd2]; norm_num
    · have ha0 : (a : ℝ) ≠ 0 := by linarith
      have ha1 : (a : ℝ) ≠ 1 := by linarith
      rw [(hpi a).2.2 h2, hq0]
      dsimp only [g, h, erratum3AvgPot]; simp only [ha0, ha1, ↓reduceIte]; ring
  have hstrict : ∀ a u, u ≠ πstar a → g + h a < multiInstCost d a u 5 +
      p u * h (MultiAgeState.addDelay d a u) +
      (1 - p u) * h (MultiAgeState.ofDelay d u) := fun a u hu ↦ by
    obtain ⟨hq0, hq1, hq2⟩ := hQ a
    rcases erratum3_multiAge_nat a with h0 | h1 | h2
    · have ha : a = 0 := MultiAgeState.ext h0; subst ha
      have hl : g + h 0 = -1 / 2 := by
        dsimp only [g, h, erratum3AvgPot]; simp [MultiAgeState.coe_zero]
      rcases fin3_cases u with rfl | rfl | rfl
      · rw [hl, hq0]; simp [MultiAgeState.coe_zero]; norm_num
      · exact absurd ((hpi 0).1 rfl).symm hu
      · rw [hl, hq2]; simp [MultiAgeState.coe_zero]; norm_num
    · have ha : a = MultiAgeState.ofDelay erratum3Delays 2 := MultiAgeState.ext h1; subst ha
      have hl : g + h (MultiAgeState.ofDelay d 2) = 25 / 7 := by
        dsimp only [g, h, erratum3AvgPot]; simp [MultiAgeState.coe_ofDelay, d, hd2]; norm_num
      rcases fin3_cases u with rfl | rfl | rfl
      · rw [hl, hq0]; simp [MultiAgeState.coe_ofDelay, d, hd2]; norm_num
      · rw [hl, hq1]; simp [MultiAgeState.coe_ofDelay, d, hd2]; norm_num
      · exact absurd ((hpi _).2.1 rfl).symm hu
    · have ha0 : (a : ℝ) ≠ 0 := by linarith
      have ha1 : (a : ℝ) ≠ 1 := by linarith
      have hl : g + h a = 10 / 3 * (a : ℝ) + 1 / 3 := by
        dsimp only [g, h, erratum3AvgPot]; simp [ha0, ha1]; ring
      rcases fin3_cases u with rfl | rfl | rfl
      · exact absurd ((hpi a).2.2 h2).symm hu
      · rw [hl, hq1]; simp [ha0, ha1]; linarith
      · rw [hl, hq2]; simp [ha0, ha1]; linarith
  have hineq : ∀ a u, g + h a ≤ multiInstCost d a u 5 +
      p u * h (MultiAgeState.addDelay d a u) +
      (1 - p u) * h (MultiAgeState.ofDelay d u) := fun a u ↦
    if hu : u = πstar a then hu ▸ (heq a).le else (hstrict a u hu).le
  have hbd : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ a : MultiAgeState erratum3Delays, |h a| ≤ C₁ * (a : ℝ) + C₀ := by
    refine ⟨10, 4, by norm_num, fun a ↦ ?_⟩
    have ha := MultiAgeState.nonneg (fun j ↦ (erratum3_hd j).le) a
    dsimp only [h, erratum3AvgPot]; split_ifs with h0 h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
    · rw [abs_le]; constructor <;> linarith
  have h01 : (0 : MultiAgeState d) ≤ MultiAgeState.ofDelay d 2 := by
    change ((0 : MultiAgeState d) : ℝ) ≤ (MultiAgeState.ofDelay d 2 : ℝ)
    rw [MultiAgeState.coe_zero, MultiAgeState.coe_ofDelay]; dsimp only [d]; rw [hd2]; norm_num
  have h12 : MultiAgeState.ofDelay d 2 ≤ MultiAgeState.ofDelay d 1 := by
    change (MultiAgeState.ofDelay d 2 : ℝ) ≤ (MultiAgeState.ofDelay d 1 : ℝ)
    rw [MultiAgeState.coe_ofDelay, MultiAgeState.coe_ofDelay]; dsimp only [d]; rw [hd1, hd2]
    norm_num
  refine ⟨heq, hstrict, multiAvgCostFrom_eq_and_le_of_poisson erratum3_hd erratum3_hp₀
      erratum3_hp₁ 5 g h hbd hineq πstar heq,
    fun (hant : Antitone πstar) ↦ ?_, fun (hmon : Monotone πstar) ↦ ?_⟩
  · have hm := hant h01
    rw [(hpi 0).1 rfl, (hpi _).2.1 rfl] at hm
    exact absurd hm (by decide)
  · have hm := hmon h12
    have hge2 : 2 ≤ (MultiAgeState.ofDelay d 1 : ℝ) := by
      rw [MultiAgeState.coe_ofDelay]; dsimp only [d]; rw [hd1]
    rw [(hpi _).2.1 rfl, (hpi _).2.2 hge2] at hm
    exact absurd hm (by decide)


end MultiRateCounterexamples

end Papers.arxiv_2012_09351
