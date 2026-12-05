module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weina Wang, Qiaomin Xie, Mor
   Harchol-Balter, "Zero Queueing for Multi-Server Jobs", arXiv:2011.10521 (v2),
   https://arxiv.org/abs/2011.10521. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10521.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Stability and Diminishing Queueing Probability (`arXiv:2011.10521v2`)

This module formalizes the stability and diminishing queueing probability analysis of
Wang--Xie--Harchol-Balter ("Zero Queueing for Multi-Server Jobs", `arXiv:2011.10521v2`):

* `lyapunovG` (Eq. (9)) and `driftBoundH` (Eq. (11)): expected-work Lyapunov potential,
  exact generator drift `ctmcDrift_lyapunovG_eq` (Eq. (12)), and drift upper bound
  `drift_lyapunovG_le` (Lemma 5.1, Eq. (10)).
* `stability_condition` (Theorem 4.1): Foster--Lyapunov positive recurrence at every state and
  existence/uniqueness of the stationary probability measure when `ρ < 1 - m_max / n`.
* `bounds_via_drift` (Lemma 5.2), `stationary_lyapunovG_lt_top` (Lemma 5.3), and
  `stationary_ssc_bound` (Lemma 5.4, Eq. (14)): Hajek/BGT stationary bounds on `g` and
  `(n ρ_i - m_i X_i)^+`.
* `diminishing_queueing_upper_bound` (Theorem 4.2, Eq. (5)) and
  `diminishing_queueing_limit` (Eq. (6)).
* `scaling_regime_diminishing`, `region1_constant_constant`, `region2_constant_scaling`,
  `region3_heavy_constant`, `region4_joint_scaling` (Figure 3), and
  `simulationSetI_1024_witness` (Section 7, Table 2).

## Source correspondence

* Section 5 (`diminishing.tex`: Lemmas 5.1--5.4, proofs of Theorems 4.1 and 4.2).
* Section 4 (`results.tex`: Theorems 4.1 and 4.2, Eqs. (4)--(6)).
* Section 1 (`introduction.tex`: Figure 3, Regions 1--4).
* Section 7 (`simulations.tex`: Table 2).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2011_10521

/-! ### Expected-Work Lyapunov Function `g` and Drift Bound `h` -/

/-- Expected-work Lyapunov function `g(u) = ∑ i, m_i * X_i(u) / μ_i` (Eq. (9)). -/
def lyapunovG {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) : ℝ :=
  ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) / Q.mu i

/-- Unfolding lemma for `lyapunovG`. -/
theorem lyapunovG_def {K : ℕ} (Q : MultiServerFCFS K) :
    lyapunovG Q = fun u ↦ ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) / Q.mu i := by
  ext u
  simp only [lyapunovG]

/-- Pointwise evaluation of `lyapunovG`. -/
@[simp]
theorem lyapunovG_apply {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    lyapunovG Q u = ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) / Q.mu i := by
  simp only [lyapunovG]

/-- Nonnegativity of `lyapunovG Q u`. -/
theorem lyapunovG_nonneg {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    0 ≤ lyapunovG Q u := by
  rw [lyapunovG_apply]
  exact Finset.sum_nonneg fun i _ ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Q.mu_pos i).le

/-- Value of `lyapunovG` at the empty list. -/
theorem lyapunovG_nil {K : ℕ} (Q : MultiServerFCFS K) : lyapunovG Q [] = 0 := by
  simp [lyapunovG_apply]

private lemma classCount_append_singleton {K : ℕ} (u : List (Fin K)) (j i : Fin K) :
    classCount (u ++ [j]) i = classCount u i + if i = j then 1 else 0 := by
  rw [classCount_apply, classCount_apply, List.count_append, List.count_singleton]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

private lemma classCount_eraseIdx_add {K : ℕ} :
    ∀ {u : List (Fin K)} {k : ℕ} (hk : k < u.length) (i : Fin K),
      classCount (u.eraseIdx k) i + (if i = u[k] then 1 else 0) = classCount u i
  | [], k, hk, _ => by simp at hk
  | a :: tl, 0, _, i => by
    simp only [List.eraseIdx_zero, List.tail_cons, List.getElem_cons_zero,
      classCount_apply, List.count_cons, beq_iff_eq]
    by_cases h : a = i
    · simp [h]
    · simp [h, Ne.symm h]
  | a :: tl, k + 1, hk, i => by
    have hk' : k < tl.length := Nat.lt_of_succ_lt_succ hk
    have ih := classCount_eraseIdx_add hk' i
    simp only [classCount_apply] at ih
    rw [classCount_apply, List.eraseIdx_cons_succ, List.getElem_cons_succ,
      classCount_apply, List.count_cons, List.count_cons]
    omega

/-- Exact increment of `lyapunovG` on a class-`j` arrival `u ↦ u ++ [j]`. -/
theorem lyapunovG_append_singleton_sub {K : ℕ} (Q : MultiServerFCFS K)
    (u : List (Fin K)) (j : Fin K) :
    lyapunovG Q (u ++ [j]) - lyapunovG Q u = (Q.m j : ℝ) / Q.mu j := by
  rw [lyapunovG_apply, lyapunovG_apply, ← Finset.sum_sub_distrib]
  have hterm (i : Fin K) :
      (Q.m i : ℝ) * (classCount (u ++ [j]) i : ℝ) / Q.mu i -
          (Q.m i : ℝ) * (classCount u i : ℝ) / Q.mu i =
        if i = j then (Q.m j : ℝ) / Q.mu j else 0 := by
    rw [classCount_append_singleton]
    push_cast
    split_ifs with hij
    · subst hij
      ring
    · ring
  simp_rw [hterm]
  simp

/-- Exact decrement of `lyapunovG` on a departure `u ↦ u.eraseIdx k` (`k < u.length`). -/
theorem lyapunovG_eraseIdx_sub {K : ℕ} (Q : MultiServerFCFS K)
    {u : List (Fin K)} {k : ℕ} (hk : k < u.length) :
    lyapunovG Q (u.eraseIdx k) - lyapunovG Q u = -((Q.m u[k] : ℝ) / Q.mu u[k]) := by
  rw [lyapunovG_apply, lyapunovG_apply, ← Finset.sum_sub_distrib]
  have hterm (i : Fin K) :
      (Q.m i : ℝ) * (classCount (u.eraseIdx k) i : ℝ) / Q.mu i -
          (Q.m i : ℝ) * (classCount u i : ℝ) / Q.mu i =
        if i = u[k] then -((Q.m u[k] : ℝ) / Q.mu u[k]) else 0 := by
    have hnat := classCount_eraseIdx_add hk i
    have hreal : (classCount (u.eraseIdx k) i : ℝ) =
        (classCount u i : ℝ) - (if i = u[k] then (1 : ℝ) else 0) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast
      split_ifs at hcast ⊢ <;> linarith
    rw [hreal]
    split_ifs with hiu
    · subst hiu
      ring
    · ring
  simp_rw [hterm]
  simp

/-- Uniform increment bound `|g(u ++ [j]) - g(u)| ≤ m_max / μ_min`. -/
theorem abs_lyapunovG_append_singleton_sub_le {K : ℕ} (Q : MultiServerFCFS K)
    (u : List (Fin K)) (j : Fin K) :
    |lyapunovG Q (u ++ [j]) - lyapunovG Q u| ≤ (Q.mMax : ℝ) / Q.muMin := by
  rw [lyapunovG_append_singleton_sub,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Q.mu_pos j).le)]
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Q.m_le_mMax j))
    Q.muMin_pos (Q.muMin_le j)

/-- Uniform increment bound `|g(u.eraseIdx k) - g(u)| ≤ m_max / μ_min`. -/
theorem abs_lyapunovG_eraseIdx_sub_le {K : ℕ} (Q : MultiServerFCFS K)
    (u : List (Fin K)) (k : ℕ) :
    |lyapunovG Q (u.eraseIdx k) - lyapunovG Q u| ≤ (Q.mMax : ℝ) / Q.muMin := by
  by_cases hk : k < u.length
  · rw [lyapunovG_eraseIdx_sub Q hk, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Q.mu_pos u[k]).le)]
    exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Q.m_le_mMax u[k]))
      Q.muMin_pos (Q.muMin_le u[k])
  · rw [List.eraseIdx_of_length_le (not_lt.mp hk), sub_self, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) Q.muMin_pos.le

/-- Piecewise upper-bounding function `h(x)` (Eq. (11)). -/
def driftBoundH {K : ℕ} (Q : MultiServerFCFS K) (x : Fin K → ℕ) : ℝ := by
  classical
  exact if ∑ i : Fin K, (Q.m i : ℝ) * (x i : ℝ) ≤ (Q.n : ℝ) - (Q.mMax : ℝ)
    then (Q.n : ℝ) * Q.totalLoad - ∑ i : Fin K, (Q.m i : ℝ) * (x i : ℝ)
    else -((Q.n : ℝ) * (1 - Q.totalLoad))

/-- Unfolding lemma for `driftBoundH`. -/
theorem driftBoundH_def {K : ℕ} (Q : MultiServerFCFS K) :
    driftBoundH Q = fun x ↦ by
      classical
      exact if ∑ i : Fin K, (Q.m i : ℝ) * (x i : ℝ) ≤ (Q.n : ℝ) - (Q.mMax : ℝ)
        then (Q.n : ℝ) * Q.totalLoad - ∑ i : Fin K, (Q.m i : ℝ) * (x i : ℝ)
        else -((Q.n : ℝ) * (1 - Q.totalLoad)) := by
  classical
  ext x
  simp only [driftBoundH]

/-- Pointwise evaluation of `driftBoundH`. -/
@[simp]
theorem driftBoundH_apply {K : ℕ} (Q : MultiServerFCFS K) (x : Fin K → ℕ) :
    driftBoundH Q x = by
      classical
      exact if ∑ i : Fin K, (Q.m i : ℝ) * (x i : ℝ) ≤ (Q.n : ℝ) - (Q.mMax : ℝ)
        then (Q.n : ℝ) * Q.totalLoad - ∑ i : Fin K, (Q.m i : ℝ) * (x i : ℝ)
        else -((Q.n : ℝ) * (1 - Q.totalLoad)) := by
  classical
  simp only [driftBoundH]

/-- Evaluation of `driftBoundH` in the low-load region `∑ m_i x_i ≤ n - m_max`. -/
theorem driftBoundH_of_le {K : ℕ} (Q : MultiServerFCFS K) {x : Fin K → ℕ}
    (hle : ∑ i : Fin K, (Q.m i : ℝ) * (x i : ℝ) ≤ (Q.n : ℝ) - (Q.mMax : ℝ)) :
    driftBoundH Q x = (Q.n : ℝ) * Q.totalLoad - ∑ i : Fin K, (Q.m i : ℝ) * (x i : ℝ) := by
  classical
  rw [driftBoundH_apply]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot

/-- Evaluation of `driftBoundH` in the high-load region `∑ m_i x_i > n - m_max`. -/
theorem driftBoundH_of_gt {K : ℕ} (Q : MultiServerFCFS K) {x : Fin K → ℕ}
    (hgt : (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (x i : ℝ)) :
    driftBoundH Q x = -((Q.n : ℝ) * (1 - Q.totalLoad)) := by
  classical
  rw [driftBoundH_apply]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)

/-! ### Exact Generator Drift (Eq. (12)) and Lemma 5.1 -/

private lemma servicePrefix_length_le {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    (servicePrefix Q u).length ≤ u.length := by
  have h := congrArg List.length (servicePrefix_append_queuedList Q u)
  rw [List.length_append] at h
  omega

private lemma getElem_eq_servicePrefix {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K))
    (k : Fin (servicePrefix Q u).length) :
    u[k.1]'(k.2.trans_le (servicePrefix_length_le Q u)) = (servicePrefix Q u)[k] := by
  have hsplit := servicePrefix_append_queuedList Q u
  have hlt : k.1 < (servicePrefix Q u ++ queuedList Q u).length := by
    rw [List.length_append]
    exact lt_of_lt_of_le k.2 (Nat.le_add_right _ _)
  calc u[k.1]'(k.2.trans_le (servicePrefix_length_le Q u))
      = (servicePrefix Q u ++ queuedList Q u)[k.1]'hlt := by simp only [hsplit]
    _ = (servicePrefix Q u)[k] := List.getElem_append_left k.2

private lemma sum_list_getElem_eq_count {K : ℕ} (g : Fin K → ℝ) :
    ∀ w : List (Fin K), (∑ k : Fin w.length, g w[k]) = ∑ i : Fin K, (w.count i : ℝ) * g i
  | [] => by simp
  | a :: rest => by
    change (∑ k : Fin (rest.length + 1), g (a :: rest)[k]) = _
    rw [Fin.sum_univ_succ]
    have hhead : (a :: rest)[(0 : Fin (rest.length + 1))] = a := rfl
    have htail (k : Fin rest.length) : (a :: rest)[k.succ] = rest[k] := rfl
    simp_rw [hhead, htail, sum_list_getElem_eq_count g rest, List.count_cons, Nat.cast_add,
      add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp [beq_iff_eq]

/-- Exact generator drift `Δg(u) = n ρ - ∑ i, m_i Z_i(u)` in service-count form. -/
theorem ctmcDrift_lyapunovG_eq_inService {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    ctmcDrift (qRate Q) (lyapunovG Q) u =
      (Q.n : ℝ) * Q.totalLoad - ∑ i : Fin K, (Q.m i : ℝ) * (inServiceCount Q u i : ℝ) := by
  rw [ctmcDrift_qRate_eq]
  have h1 : (∑ i : Fin K, Q.arrivalRate i * (lyapunovG Q (u ++ [i]) - lyapunovG Q u)) =
      (Q.n : ℝ) * Q.totalLoad := by
    simp_rw [lyapunovG_append_singleton_sub, mul_div_assoc']
    exact Q.sum_arrivalRate_mul_m_div_mu
  have h2_term (k : Fin (servicePrefix Q u).length) :
      Q.mu (servicePrefix Q u)[k] * (lyapunovG Q (u.eraseIdx k.1) - lyapunovG Q u) =
        -((Q.m (servicePrefix Q u)[k] : ℝ)) := by
    have hk : k.1 < u.length := k.2.trans_le (servicePrefix_length_le Q u)
    rw [lyapunovG_eraseIdx_sub Q hk, getElem_eq_servicePrefix Q u k]
    have hmu : Q.mu (servicePrefix Q u)[k] ≠ 0 := (Q.mu_pos _).ne'
    field_simp [hmu]
  have h2 : (∑ k : Fin (servicePrefix Q u).length,
        Q.mu (servicePrefix Q u)[k] * (lyapunovG Q (u.eraseIdx k.1) - lyapunovG Q u)) =
      -(∑ i : Fin K, (Q.m i : ℝ) * (inServiceCount Q u i : ℝ)) := by
    simp_rw [h2_term, Finset.sum_neg_distrib]
    congr 1
    rw [sum_list_getElem_eq_count (fun i ↦ (Q.m i : ℝ)) (servicePrefix Q u)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inServiceCount_apply, mul_comm]
  rw [h1, h2, sub_eq_add_neg]

/-- Exact generator drift `Δg(u) = n ρ - ∑ i, m_i (X_i(u) - Q_i(u))` (Eq. (12)). -/
theorem ctmcDrift_lyapunovG_eq {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    ctmcDrift (qRate Q) (lyapunovG Q) u =
      (Q.n : ℝ) * Q.totalLoad -
        ∑ i : Fin K, (Q.m i : ℝ) * ((classCount u i : ℝ) - (queueCount Q u i : ℝ)) := by
  rw [ctmcDrift_lyapunovG_eq_inService]
  simp_rw [classCount_sub_queueCount_real]

/-- Lemma 5.1 (Eq. (10)): `Δg(u) ≤ m_max + h(X(u))`. -/
theorem drift_lyapunovG_le {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    ctmcDrift (qRate Q) (lyapunovG Q) u ≤ (Q.mMax : ℝ) + driftBoundH Q (classCount u) := by
  rw [ctmcDrift_lyapunovG_eq_inService]
  by_cases hle : ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) ≤ (Q.n : ℝ) - (Q.mMax : ℝ)
  · rw [driftBoundH_of_le Q hle]
    have hnat_le : totalServers Q.m u ≤ Q.n := by
      have hr : (totalServers Q.m u : ℝ) ≤ (Q.n : ℝ) := by
        have heq : totalServers Q.m u = ∑ i : Fin K, Q.m i * classCount u i := by
          simp_rw [classCount_apply, sum_mul_count_eq_totalServers]
        rw [heq]
        push_cast
        linarith [show (0 : ℝ) ≤ (Q.mMax : ℝ) from Nat.cast_nonneg _]
      exact_mod_cast hr
    have hq_nil := queuedList_eq_nil_of_totalServers_le Q hnat_le
    have hZ_eq (i : Fin K) : inServiceCount Q u i = classCount u i := by
      have h := inServiceCount_add_queueCount Q u i
      rw [queueCount_apply, hq_nil, List.count_nil, add_zero] at h
      exact h
    simp_rw [hZ_eq]
    linarith [show (0 : ℝ) ≤ (Q.mMax : ℝ) from Nat.cast_nonneg _]
  · have hgt : (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) :=
      not_le.mp hle
    rw [driftBoundH_of_gt Q hgt]
    have hZ_gt := n_sub_mMax_lt_sum_mul_inServiceCount_of_lt Q hgt
    linarith

/-! ### Stability Condition (Theorem 4.1) -/

private lemma length_le_totalServers {K : ℕ} (Q : MultiServerFCFS K) :
    ∀ u : List (Fin K), u.length ≤ totalServers Q.m u
  | [] => by simp
  | a :: rest => by
    rw [List.length_cons, totalServers_cons]
    have hm : 1 ≤ Q.m a := Q.m_pos a
    have ih := length_le_totalServers Q rest
    omega

private lemma eq_ofFn_getElem {α : Type*} :
    ∀ u : List α, List.ofFn (fun j : Fin u.length ↦ u[j]) = u
  | [] => rfl
  | a :: rest => by
    rw [List.ofFn_succ]
    exact congrArg (a :: ·) (eq_ofFn_getElem rest)

private lemma finite_set_totalServers_le {K : ℕ} (Q : MultiServerFCFS K) (N : ℕ) :
    ({u : List (Fin K) | totalServers Q.m u ≤ N} : Set (List (Fin K))).Finite := by
  let f : (Σ k : Fin (N + 1), Fin k → Fin K) → List (Fin K) := fun p ↦ List.ofFn p.2
  refine (Set.finite_range f).subset fun u hu ↦ ?_
  have hlen : u.length ≤ N := (length_le_totalServers Q u).trans hu
  refine ⟨⟨⟨u.length, Nat.lt_succ_of_le hlen⟩, fun j ↦ u[j.1]⟩, ?_⟩
  exact eq_ofFn_getElem u

/-- Theorem 4.1: when `ρ < 1 - m_max / n`, the uniformized multi-server FCFS chain
is positive recurrent at every state and admits a unique invariant probability measure. -/
theorem stability_condition {K : ℕ} (Q : MultiServerFCFS K)
    (hload : Q.totalLoad < 1 - (Q.mMax : ℝ) / (Q.n : ℝ)) :
    (∀ u₀ : List (Fin K),
      @Kernel.IsPositiveRecurrent (List (Fin K)) _
        (unifKernel (qRate Q) Q.unifRate)
        (isMarkovKernel_unifKernel (isUniformizableRate_qRate Q)) u₀) ∧
      (∃! π : Measure (List (Fin K)),
        IsProbabilityMeasure π ∧ (unifKernel (qRate Q) Q.unifRate).Invariant π) := by
  have hq := isUniformizableRate_qRate Q
  have hirr := isIrreducible_unifKernel_qRate Q
  let A : Set (List (Fin K)) :=
    {u | ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) ≤ (Q.n : ℝ) - (Q.mMax : ℝ)}
  have hA_fin : A.Finite := by
    refine (finite_set_totalServers_le Q (Q.n - Q.mMax)).subset fun u hu ↦ ?_
    change (∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ)) ≤ (Q.n : ℝ) - (Q.mMax : ℝ) at hu
    have heq : totalServers Q.m u = ∑ i : Fin K, Q.m i * classCount u i := by
      simp_rw [classCount_apply, sum_mul_count_eq_totalServers]
    have hr : (totalServers Q.m u : ℝ) ≤ (Q.n : ℝ) - (Q.mMax : ℝ) := by
      rw [heq]
      push_cast
      exact hu
    have hm_le := Q.mMax_le_n
    have hr' : (totalServers Q.m u : ℝ) ≤ ((Q.n - Q.mMax : ℕ) : ℝ) := by
      rwa [Nat.cast_sub hm_le]
    exact_mod_cast hr'
  have hA_ne : A.Nonempty := ⟨[], by
    have hm_le : (Q.mMax : ℝ) ≤ (Q.n : ℝ) := Nat.cast_le.mpr Q.mMax_le_n
    simp only [A, Set.mem_ofPred_eq, classCount_apply, List.count_nil, Nat.cast_zero,
      mul_zero, Finset.sum_const_zero]
    linarith⟩
  let ε : ℝ := (Q.n : ℝ) * (1 - Q.totalLoad) - (Q.mMax : ℝ)
  have hn_pos : (0 : ℝ) < (Q.n : ℝ) := Nat.cast_pos.mpr Q.n_pos
  have hε : 0 < ε := by
    have h1 := mul_lt_mul_of_pos_left hload hn_pos
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hn_pos.ne'] at h1
    dsimp only [ε]
    linarith
  have hdrift : ∀ u ∉ A,
      Summable (fun v ↦ qRate Q u v * (lyapunovG Q v - lyapunovG Q u)) ∧
        ctmcDrift (qRate Q) (lyapunovG Q) u ≤ -ε := fun u hu ↦ by
    refine ⟨summable_qRate_mul_sub Q (lyapunovG Q) u, ?_⟩
    have hgt : (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) :=
      not_le.mp hu
    have hle := drift_lyapunovG_le Q u
    rw [driftBoundH_of_gt Q hgt] at hle
    dsimp only [ε]
    linarith
  refine ⟨isPositiveRecurrent_unifKernel_of_drift hq A hA_fin hA_ne ε hε (lyapunovG Q)
      (lyapunovG_nonneg Q) hdrift (fun a _ ↦ summable_qRate_mul_sub Q (lyapunovG Q) a),
    existsUnique_invariant_unifKernel_of_drift hq A hA_fin hA_ne ε hε (lyapunovG Q)
      (lyapunovG_nonneg Q) hdrift (fun a _ ↦ summable_qRate_mul_sub Q (lyapunovG Q) a)⟩

/-! ### Stationary Bounds via Drift (Lemmas 5.2, 5.3, 5.4) -/

private lemma integrable_of_summable_measureReal_nonneg {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (π : Measure S) [IsFiniteMeasure π]
    {V : S → ℝ} (hV : ∀ s, 0 ≤ V s) (hsum : Summable fun s ↦ π.real {s} * V s) :
    Integrable V π := by
  rw [← Measure.sum_smul_dirac π, integrable_sum_dirac_iff fun s ↦ measure_ne_top π {s}]
  refine hsum.congr fun s ↦ ?_
  rw [Measure.real_def, Real.norm_eq_abs, abs_of_nonneg (hV s)]

/-- Lemma 5.2 (Hajek / BGT bounds for countable uniformizable CTMCs):
geometric tail bound, stationary summability, `∑'` and Bochner `∫` moment bounds. -/
theorem bounds_via_drift {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ) {π : Measure S}
    [IsProbabilityMeasure π] (hπ : (unifKernel q Λ).Invariant π) {V : S → ℝ}
    (hV : ∀ s, 0 ≤ V s) {vMax δMax B γ : ℝ} (hvMax0 : 0 ≤ vMax) (hδMax0 : 0 ≤ δMax)
    (hB0 : 0 ≤ B) (hγ : 0 < γ)
    (hvMax : ∀ s s', s ≠ s' → 0 < q s s' → |V s' - V s| ≤ vMax)
    (hδMax : ∀ s, (∑' s',
      {s' : S | s' ≠ s ∧ V s < V s'}.indicator (fun s' ↦ q s s' * (V s' - V s)) s') ≤ δMax)
    (hdrift : ∀ s, B < V s → ctmcDrift q V s ≤ -γ) :
    (∀ m : ℕ, π.real {s | B + 2 * (m : ℝ) * vMax < V s} ≤ (δMax / (δMax + γ)) ^ (m + 1)) ∧
      Summable (fun s ↦ π.real {s} * V s) ∧
      (∑' s, π.real {s} * V s ≤ B + 2 * vMax * δMax / γ) ∧
      Integrable V π ∧
      (∫ s, V s ∂π ≤ B + 2 * vMax * δMax / γ) := by
  have hmean := tsum_mul_le_of_ctmcDrift hq hπ hV hvMax0 hδMax0 hB0 hγ hvMax hδMax hdrift
  have hint := integrable_of_summable_measureReal_nonneg π hV hmean.1
  have hint_eq : ∫ s, V s ∂π = ∑' s, π.real {s} * V s := by
    simpa only [smul_eq_mul] using integral_countable hint
  exact ⟨measureReal_gt_le_of_ctmcDrift hq hπ hV hvMax0 hδMax0 hB0 hγ hvMax hδMax hdrift,
    hmean.1, hmean.2, hint, hint_eq.symm ▸ hmean.2⟩

private lemma exists_eq_append_or_eraseIdx_of_qRate_pos {K : ℕ} (Q : MultiServerFCFS K)
    {u v : List (Fin K)} (hpos : 0 < qRate Q u v) :
    (∃ j : Fin K, v = u ++ [j]) ∨
      (∃ k : Fin (servicePrefix Q u).length, v = u.eraseIdx k.1) := by
  by_contra hnot
  push Not at hnot
  have hz : qRate Q u v = 0 := by
    rw [qRate_apply]
    simp [hnot.1, hnot.2]
  linarith

private lemma qRate_append_singleton {K : ℕ} (Q : MultiServerFCFS K)
    (u : List (Fin K)) (i : Fin K) :
    qRate Q u (u ++ [i]) = Q.arrivalRate i := by
  rw [qRate_apply]
  have h1 : (∑ j : Fin K, if u ++ [i] = u ++ [j] then Q.arrivalRate j else 0) =
      Q.arrivalRate i := by
    have hrw (j : Fin K) :
        (if u ++ [i] = u ++ [j] then Q.arrivalRate j else 0) =
          if j = i then Q.arrivalRate i else 0 := by
      by_cases hij : j = i
      · subst hij
        simp
      · have hne : u ++ [i] ≠ u ++ [j] := fun h ↦
          hij (List.cons.inj (List.append_cancel_left h)).1.symm
        simp [hij, hne]
    simp_rw [hrw]
    simp
  have h2 : (∑ k : Fin (servicePrefix Q u).length,
      if u ++ [i] = u.eraseIdx k.1 then Q.mu (servicePrefix Q u)[k] else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    have hk : k.1 < u.length := k.2.trans_le (servicePrefix_length_le Q u)
    have hlen := congrArg List.length h
    rw [List.length_append, List.length_singleton, List.length_eraseIdx_of_lt hk] at hlen
    omega
  rw [h1, h2, add_zero]

private lemma append_singleton_ne_self {α : Type*} (u : List α) (a : α) : u ++ [a] ≠ u := by
  intro h
  have := congrArg List.length h
  simp at this

/-- Lemma 5.3: when `ρ < 1 - m_max / n`, the Lyapunov potential `g` is stationary
summable and integrable with explicit moment bound. -/
theorem stationary_lyapunovG_lt_top {K : ℕ} (Q : MultiServerFCFS K)
    (hload : Q.totalLoad < 1 - (Q.mMax : ℝ) / (Q.n : ℝ))
    {π : Measure (List (Fin K))} [IsProbabilityMeasure π]
    (hπ : (unifKernel (qRate Q) Q.unifRate).Invariant π) :
    Summable (fun u ↦ π.real {u} * lyapunovG Q u) ∧
      (∑' u, π.real {u} * lyapunovG Q u ≤
        ((Q.n : ℝ) - (Q.mMax : ℝ)) / Q.muMin +
          2 * ((Q.mMax : ℝ) / Q.muMin) * ((Q.n : ℝ) * Q.totalLoad) /
            ((Q.n : ℝ) * (1 - Q.totalLoad) - (Q.mMax : ℝ))) ∧
      Integrable (lyapunovG Q) π ∧
      (∫ u, lyapunovG Q u ∂π ≤
        ((Q.n : ℝ) - (Q.mMax : ℝ)) / Q.muMin +
          2 * ((Q.mMax : ℝ) / Q.muMin) * ((Q.n : ℝ) * Q.totalLoad) /
            ((Q.n : ℝ) * (1 - Q.totalLoad) - (Q.mMax : ℝ))) := by
  have hq := isUniformizableRate_qRate Q
  let B : ℝ := ((Q.n : ℝ) - (Q.mMax : ℝ)) / Q.muMin
  let vMax : ℝ := (Q.mMax : ℝ) / Q.muMin
  let δMax : ℝ := (Q.n : ℝ) * Q.totalLoad
  let γ : ℝ := (Q.n : ℝ) * (1 - Q.totalLoad) - (Q.mMax : ℝ)
  have hB0 : 0 ≤ B := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr Q.mMax_le_n)) Q.muMin_pos.le
  have hvMax0 : 0 ≤ vMax := div_nonneg (Nat.cast_nonneg _) Q.muMin_pos.le
  have hδMax0 : 0 ≤ δMax := mul_nonneg (Nat.cast_nonneg _) Q.totalLoad_pos.le
  have hn_pos : (0 : ℝ) < (Q.n : ℝ) := Nat.cast_pos.mpr Q.n_pos
  have hγ : 0 < γ := by
    have h1 := mul_lt_mul_of_pos_left hload hn_pos
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hn_pos.ne'] at h1
    dsimp only [γ]
    linarith
  have hvMax : ∀ u v, u ≠ v → 0 < qRate Q u v →
      |lyapunovG Q v - lyapunovG Q u| ≤ vMax := by
    intro u v _ hpos
    rcases exists_eq_append_or_eraseIdx_of_qRate_pos Q hpos with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact abs_lyapunovG_append_singleton_sub_le Q u j
    · exact abs_lyapunovG_eraseIdx_sub_le Q u k.1
  have hδMax : ∀ u : List (Fin K),
      (∑' v : List (Fin K),
        {v : List (Fin K) | v ≠ u ∧ lyapunovG Q u < lyapunovG Q v}.indicator
          (fun v ↦ qRate Q u v * (lyapunovG Q v - lyapunovG Q u)) v) ≤ δMax := by
    intro u
    let S : Finset (List (Fin K)) := Finset.univ.image (fun i : Fin K ↦ u ++ [i])
    have hout : ∀ v ∉ S,
        {v : List (Fin K) | v ≠ u ∧ lyapunovG Q u < lyapunovG Q v}.indicator
          (fun v ↦ qRate Q u v * (lyapunovG Q v - lyapunovG Q u)) v = 0 := by
      intro v hv
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hv
      by_cases hmem : v ∈ {v : List (Fin K) | v ≠ u ∧ lyapunovG Q u < lyapunovG Q v}
      · rw [Set.indicator_of_mem hmem]
        rcases le_or_gt (qRate Q u v) 0 with hqle | hqpos
        · have hq0 : qRate Q u v = 0 :=
            le_antisymm hqle (hasNonnegOffDiag_qRate Q hmem.1.symm)
          rw [hq0, zero_mul]
        · rcases exists_eq_append_or_eraseIdx_of_qRate_pos Q hqpos with ⟨j, rfl⟩ | ⟨k, rfl⟩
          · exact absurd rfl (hv j)
          · have hk : k.1 < u.length := k.2.trans_le (servicePrefix_length_le Q u)
            have hle : lyapunovG Q (u.eraseIdx k.1) ≤ lyapunovG Q u := by
              have hsub := lyapunovG_eraseIdx_sub Q hk
              have hneg : -((Q.m u[k.1] : ℝ) / Q.mu u[k.1]) ≤ 0 :=
                neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (Q.mu_pos _).le)
              linarith
            exact absurd hmem.2 (not_lt.mpr hle)
      · rw [Set.indicator_of_notMem hmem]
    rw [tsum_eq_sum hout, Finset.sum_image (fun i _ j _ hij ↦
      (List.cons.inj (List.append_cancel_left hij)).1)]
    have hterm (i : Fin K) :
        {v : List (Fin K) | v ≠ u ∧ lyapunovG Q u < lyapunovG Q v}.indicator
            (fun v ↦ qRate Q u v * (lyapunovG Q v - lyapunovG Q u)) (u ++ [i]) =
          Q.arrivalRate i * ((Q.m i : ℝ) / Q.mu i) := by
      have hinc : lyapunovG Q u < lyapunovG Q (u ++ [i]) := by
        have hsub := lyapunovG_append_singleton_sub Q u i
        have hpos : 0 < (Q.m i : ℝ) / Q.mu i :=
          div_pos (Nat.cast_pos.mpr (Q.m_pos i)) (Q.mu_pos i)
        linarith
      have hs_mem : u ++ [i] ∈
          {v : List (Fin K) | v ≠ u ∧ lyapunovG Q u < lyapunovG Q v} :=
        ⟨append_singleton_ne_self u i, hinc⟩
      rw [Set.indicator_of_mem hs_mem,
        qRate_append_singleton, lyapunovG_append_singleton_sub]
    simp_rw [hterm, mul_div_assoc']
    exact Q.sum_arrivalRate_mul_m_div_mu.le
  have hdrift : ∀ u : List (Fin K), B < lyapunovG Q u →
      ctmcDrift (qRate Q) (lyapunovG Q) u ≤ -γ := by
    intro u hgt
    have hmul : (Q.n : ℝ) - (Q.mMax : ℝ) < Q.muMin * lyapunovG Q u := by
      have h1 := mul_lt_mul_of_pos_left hgt Q.muMin_pos
      rwa [mul_div_cancel₀ _ Q.muMin_pos.ne'] at h1
    have hle_sum : Q.muMin * lyapunovG Q u ≤
        ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) := by
      rw [lyapunovG_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc Q.muMin * ((Q.m i : ℝ) * (classCount u i : ℝ) / Q.mu i)
          = ((Q.m i : ℝ) * (classCount u i : ℝ)) * (Q.muMin / Q.mu i) := by ring
        _ ≤ ((Q.m i : ℝ) * (classCount u i : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (Q.mu_pos i)).mpr (Q.muMin_le i))
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = (Q.m i : ℝ) * (classCount u i : ℝ) := mul_one _
    have hgt_sum : (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) :=
      hmul.trans_le hle_sum
    have hdr := drift_lyapunovG_le Q u
    rw [driftBoundH_of_gt Q hgt_sum] at hdr
    dsimp only [γ]
    linarith
  have hb := bounds_via_drift hq hπ (lyapunovG_nonneg Q) hvMax0 hδMax0 hB0 hγ hvMax hδMax hdrift
  exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [ha, hb]
  · simp only [max_eq_left ha, max_eq_right (not_le.mp hb).le, sub_zero]
    rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · simp only [max_eq_right (not_le.mp ha).le, max_eq_left hb, zero_sub, abs_neg]
    rw [abs_of_nonneg hb, abs_of_nonpos (by linarith)]
    linarith
  · simp [not_le.mp ha |>.le, not_le.mp hb |>.le]

/-- Lemma 5.4 (Eq. (14)): for every class `i` and invariant probability measure `π`,
`E[(n ρ_i - m_i X_i(∞))^+] ≤ 3 √(n m_i)` in both `tsum` and Bochner `∫` forms. -/
theorem stationary_ssc_bound {K : ℕ} (Q : MultiServerFCFS K)
    {π : Measure (List (Fin K))} [IsProbabilityMeasure π]
    (hπ : (unifKernel (qRate Q) Q.unifRate).Invariant π) (i : Fin K) :
    Summable (fun u ↦
        π.real {u} * max ((Q.n : ℝ) * Q.classLoad i - (Q.m i : ℝ) * (classCount u i : ℝ)) 0) ∧
      (∑' u, π.real {u} *
          max ((Q.n : ℝ) * Q.classLoad i - (Q.m i : ℝ) * (classCount u i : ℝ)) 0 ≤
        3 * Real.sqrt ((Q.n : ℝ) * (Q.m i : ℝ))) ∧
      Integrable (fun u ↦
        max ((Q.n : ℝ) * Q.classLoad i - (Q.m i : ℝ) * (classCount u i : ℝ)) 0) π ∧
      (∫ u, max ((Q.n : ℝ) * Q.classLoad i - (Q.m i : ℝ) * (classCount u i : ℝ)) 0 ∂π ≤
        3 * Real.sqrt ((Q.n : ℝ) * (Q.m i : ℝ))) := by
  have hq := isUniformizableRate_qRate Q
  let lin : List (Fin K) → ℝ := fun u ↦
    (Q.n : ℝ) * Q.classLoad i - (Q.m i : ℝ) * (classCount u i : ℝ)
  let f : List (Fin K) → ℝ := fun u ↦ max (lin u) 0
  have hf_nn : ∀ u, 0 ≤ f u := fun _ ↦ le_max_right _ _
  let B : ℝ := Real.sqrt ((Q.n : ℝ) * (Q.m i : ℝ))
  let vMax : ℝ := (Q.m i : ℝ)
  let δMax : ℝ := (Q.n : ℝ) * Q.mu i
  let γ : ℝ := Q.mu i * B
  have hn_pos : (0 : ℝ) < (Q.n : ℝ) := Nat.cast_pos.mpr Q.n_pos
  have hm_pos : (0 : ℝ) < (Q.m i : ℝ) := Nat.cast_pos.mpr (Q.m_pos i)
  have hm_le_n : (Q.m i : ℝ) ≤ (Q.n : ℝ) := Nat.cast_le.mpr (Q.m_le i)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (mul_pos hn_pos hm_pos)
  have hm_le_B : (Q.m i : ℝ) ≤ B := by
    have hsq : (Q.m i : ℝ) ^ 2 ≤ (Q.n : ℝ) * (Q.m i : ℝ) := by
      nlinarith
    calc (Q.m i : ℝ)
        = Real.sqrt ((Q.m i : ℝ) ^ 2) := (Real.sqrt_sq hm_pos.le).symm
      _ ≤ Real.sqrt ((Q.n : ℝ) * (Q.m i : ℝ)) := Real.sqrt_le_sqrt hsq
  have hvMax0 : 0 ≤ vMax := hm_pos.le
  have hδMax0 : 0 ≤ δMax := mul_nonneg hn_pos.le (Q.mu_pos i).le
  have hγ : 0 < γ := mul_pos (Q.mu_pos i) hB_pos
  have hlin_app (u : List (Fin K)) (j : Fin K) :
      lin (u ++ [j]) = lin u - (if j = i then (Q.m i : ℝ) else 0) := by
    dsimp only [lin]
    rw [classCount_append_singleton]
    push_cast
    by_cases hij : j = i
    · subst hij
      simp
      ring
    · have hne : i ≠ j := fun h ↦ hij h.symm
      simp [hij, hne]
  have hlin_era (u : List (Fin K)) {k : ℕ} (hk : k < u.length) :
      lin (u.eraseIdx k) = lin u + (if u[k] = i then (Q.m i : ℝ) else 0) := by
    dsimp only [lin]
    have hnat := classCount_eraseIdx_add hk i
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    by_cases hki : u[k] = i
    · simp only [hki, ↓reduceIte] at hcast ⊢
      rw [← hcast]
      ring
    · have hine : i ≠ u[k] := fun h ↦ hki h.symm
      simp only [hki, hine, ↓reduceIte, add_zero] at hcast ⊢
      rw [hcast]
  have hf_app_le (u : List (Fin K)) (j : Fin K) : f (u ++ [j]) ≤ f u := by
    refine max_le_max_right 0 ?_
    rw [hlin_app]
    split_ifs <;> linarith
  have hvMax : ∀ u v, u ≠ v → 0 < qRate Q u v → |f v - f u| ≤ vMax := by
    intro u v _ hpos
    rcases exists_eq_append_or_eraseIdx_of_qRate_pos Q hpos with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
      rw [hlin_app]
      split_ifs <;> simp [vMax, abs_of_nonneg hm_pos.le]
    · have hk : k.1 < u.length := k.2.trans_le (servicePrefix_length_le Q u)
      refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
      rw [hlin_era u hk]
      split_ifs <;> simp [vMax, abs_of_nonneg hm_pos.le]
  have hδMax : ∀ u : List (Fin K),
      (∑' v : List (Fin K),
        {v : List (Fin K) | v ≠ u ∧ f u < f v}.indicator
          (fun v ↦ qRate Q u v * (f v - f u)) v) ≤ δMax := by
    intro u
    let S : Finset (List (Fin K)) :=
      Finset.univ.image (fun k : Fin (servicePrefix Q u).length ↦ u.eraseIdx k.1)
    let maj : List (Fin K) → ℝ := fun v ↦
      ∑ k : Fin (servicePrefix Q u).length,
        if v = u.eraseIdx k.1 ∧ (servicePrefix Q u)[k] = i
          then Q.mu i * (Q.m i : ℝ)
          else 0
    have hpt (v : List (Fin K)) :
        {v : List (Fin K) | v ≠ u ∧ f u < f v}.indicator
          (fun v ↦ qRate Q u v * (f v - f u)) v ≤ maj v := by
      have hmaj_nn : 0 ≤ maj v := Finset.sum_nonneg fun k _ ↦ by
        split_ifs
        · exact mul_nonneg (Q.mu_pos i).le hm_pos.le
        · exact le_rfl
      by_cases hmem : v ∈ {v : List (Fin K) | v ≠ u ∧ f u < f v}
      · rw [Set.indicator_of_mem hmem]
        rcases le_or_gt (qRate Q u v) 0 with hqle | hqpos
        · have hq0 : qRate Q u v = 0 :=
            le_antisymm hqle (hasNonnegOffDiag_qRate Q hmem.1.symm)
          rwa [hq0, zero_mul]
        · have hnot_app : ∀ j : Fin K, v ≠ u ++ [j] := fun j hv ↦ by
            subst hv
            exact not_lt.mpr (hf_app_le u j) hmem.2
          have hfv_le : f v - f u ≤ (Q.m i : ℝ) :=
            (le_abs_self _).trans (hvMax u v hmem.1.symm hqpos)
          have hq_eq : qRate Q u v =
              ∑ k : Fin (servicePrefix Q u).length,
                if v = u.eraseIdx k.1 ∧ (servicePrefix Q u)[k] = i then Q.mu i else 0 := by
            rw [qRate_apply]
            have ha0 : (∑ j : Fin K, if v = u ++ [j] then Q.arrivalRate j else 0) = 0 := by
              simp [hnot_app]
            rw [ha0, zero_add]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hvk : v = u.eraseIdx k.1
            · have hk : k.1 < u.length := k.2.trans_le (servicePrefix_length_le Q u)
              have hki : (servicePrefix Q u)[k] = i := by
                by_contra hne
                have hu_ne : u[k.1] ≠ i := by
                  rwa [getElem_eq_servicePrefix Q u k]
                have hfv : f v = f u := by
                  dsimp only [f]
                  rw [hvk, hlin_era u hk, ite_eq_right_iff.mpr (fun h ↦ absurd h hu_ne), add_zero]
                have hfv_lt := hfv ▸ hmem.2
                exact lt_irrefl _ hfv_lt
              simp [hvk, hki]
            · simp [hvk]
          calc qRate Q u v * (f v - f u)
              ≤ qRate Q u v * (Q.m i : ℝ) :=
                mul_le_mul_of_nonneg_left hfv_le hqpos.le
            _ = maj v := by
                rw [hq_eq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                split_ifs <;> ring
      · rw [Set.indicator_of_notMem hmem]
        exact hmaj_nn
    have hout : ∀ v ∉ S,
        {v : List (Fin K) | v ≠ u ∧ f u < f v}.indicator
          (fun v ↦ qRate Q u v * (f v - f u)) v = 0 := by
      intro v hv
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hv
      by_cases hmem : v ∈ {v : List (Fin K) | v ≠ u ∧ f u < f v}
      · rw [Set.indicator_of_mem hmem]
        rcases le_or_gt (qRate Q u v) 0 with hqle | hqpos
        · have hq0 : qRate Q u v = 0 :=
            le_antisymm hqle (hasNonnegOffDiag_qRate Q hmem.1.symm)
          rw [hq0, zero_mul]
        · rcases exists_eq_append_or_eraseIdx_of_qRate_pos Q hqpos with ⟨j, rfl⟩ | ⟨k, rfl⟩
          · exact absurd hmem.2 (not_lt.mpr (hf_app_le u j))
          · exact absurd rfl (hv k)
      · rw [Set.indicator_of_notMem hmem]
    calc (∑' v, {v : List (Fin K) | v ≠ u ∧ f u < f v}.indicator
            (fun v ↦ qRate Q u v * (f v - f u)) v)
        = ∑ v ∈ S, {v : List (Fin K) | v ≠ u ∧ f u < f v}.indicator
            (fun v ↦ qRate Q u v * (f v - f u)) v := tsum_eq_sum hout
      _ ≤ ∑ v ∈ S, maj v := Finset.sum_le_sum fun v _ ↦ hpt v
      _ = ∑ k : Fin (servicePrefix Q u).length,
            ∑ v ∈ S, if v = u.eraseIdx k.1 ∧ (servicePrefix Q u)[k] = i
              then Q.mu i * (Q.m i : ℝ) else 0 := by
          dsimp only [maj]
          exact Finset.sum_comm
      _ = ∑ k : Fin (servicePrefix Q u).length,
            if (servicePrefix Q u)[k] = i then Q.mu i * (Q.m i : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hkS : u.eraseIdx k.1 ∈ S :=
            Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
          by_cases hki : (servicePrefix Q u)[k] = i
          · simp_rw [hki]
            simp [hkS]
          · simp_rw [hki]
            simp
      _ = (inServiceCount Q u i : ℝ) * (Q.mu i * (Q.m i : ℝ)) := by
          rw [sum_list_getElem_eq_count
            (fun j ↦ if j = i then Q.mu i * (Q.m i : ℝ) else 0) (servicePrefix Q u)]
          simp [inServiceCount_apply]
      _ ≤ ((Q.n : ℝ) / (Q.m i : ℝ)) * (Q.mu i * (Q.m i : ℝ)) :=
          mul_le_mul_of_nonneg_right (inServiceCount_le_div Q u i)
            (mul_nonneg (Q.mu_pos i).le hm_pos.le)
      _ = δMax := by
          dsimp only [δMax]
          field_simp [hm_pos.ne']
  have hdrift : ∀ u : List (Fin K), B < f u → ctmcDrift (qRate Q) f u ≤ -γ := by
    intro u hgt
    have hlin_gt : B < lin u := by
      have hne0 : f u ≠ 0 := (hB_pos.trans hgt).ne'
      have hf_eq : f u = lin u := by
        by_contra hne
        have : f u = 0 := max_eq_right (not_le.mp fun hle ↦ hne (max_eq_left hle)).le
        exact hne0 this
      rwa [← hf_eq]
    have hm_lt : (Q.m i : ℝ) < lin u := hm_le_B.trans_lt hlin_gt
    rw [ctmcDrift_qRate_eq]
    have h1 : (∑ j : Fin K, Q.arrivalRate j * (f (u ++ [j]) - f u)) =
        -(Q.arrivalRate i * (Q.m i : ℝ)) := by
      have hterm (j : Fin K) :
          Q.arrivalRate j * (f (u ++ [j]) - f u) =
            if j = i then -(Q.arrivalRate i * (Q.m i : ℝ)) else 0 := by
        by_cases hji : j = i
        · subst hji
          have hf0 : f u = lin u := max_eq_left (by linarith)
          have hf1 : f (u ++ [j]) = lin u - (Q.m j : ℝ) := by
            rw [show f (u ++ [j]) = max (lin (u ++ [j])) 0 from rfl, hlin_app,
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            exact max_eq_left (by linarith)
          rw [hf0, hf1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          ring
        · have hf_eq : f (u ++ [j]) = f u := by
            dsimp only [f]
            rw [hlin_app, ite_eq_right_iff.mpr (fun h ↦ absurd h hji), sub_zero]
          rw [hf_eq, sub_self, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
      simp_rw [hterm]
      simp
    have h2 : (∑ k : Fin (servicePrefix Q u).length,
          Q.mu (servicePrefix Q u)[k] * (f (u.eraseIdx k.1) - f u)) =
        (inServiceCount Q u i : ℝ) * (Q.mu i * (Q.m i : ℝ)) := by
      have hterm (k : Fin (servicePrefix Q u).length) :
          Q.mu (servicePrefix Q u)[k] * (f (u.eraseIdx k.1) - f u) =
            if (servicePrefix Q u)[k] = i then Q.mu i * (Q.m i : ℝ) else 0 := by
        have hk : k.1 < u.length := k.2.trans_le (servicePrefix_length_le Q u)
        by_cases hki : (servicePrefix Q u)[k] = i
        · have huki : u[k.1] = i := (getElem_eq_servicePrefix Q u k).trans hki
          have hf0 : f u = lin u := max_eq_left (by linarith)
          have hf1 : f (u.eraseIdx k.1) = lin u + (Q.m i : ℝ) := by
            rw [show f (u.eraseIdx k.1) = max (lin (u.eraseIdx k.1)) 0 from rfl,
              hlin_era u hk, ite_eq_left_iff.mpr (fun h ↦ absurd huki h)]
            exact max_eq_left (by linarith)
          rw [hf0, hf1]
          simp only [hki, ↓reduceIte]
          ring
        · have huki : u[k.1] ≠ i := by
            rwa [getElem_eq_servicePrefix Q u k]
          have hf_eq : f (u.eraseIdx k.1) = f u := by
            dsimp only [f]
            rw [hlin_era u hk, ite_eq_right_iff.mpr (fun h ↦ absurd h huki), add_zero]
          rw [hf_eq, sub_self, mul_zero]
          simp only [hki, ↓reduceIte]
      simp_rw [hterm]
      rw [sum_list_getElem_eq_count
        (fun j ↦ if j = i then Q.mu i * (Q.m i : ℝ) else 0) (servicePrefix Q u)]
      simp [inServiceCount_apply]
    have hZ_le_X : (inServiceCount Q u i : ℝ) ≤ (classCount u i : ℝ) := by
      have hnat := inServiceCount_add_queueCount Q u i
      exact_mod_cast (by omega : inServiceCount Q u i ≤ classCount u i)
    have harrival : Q.arrivalRate i * (Q.m i : ℝ) = (Q.n : ℝ) * Q.classLoad i * Q.mu i :=
      Q.arrivalRate_mul_m_eq i
    rw [h1, h2, harrival]
    have hle_Z : (inServiceCount Q u i : ℝ) * (Q.mu i * (Q.m i : ℝ)) ≤
        (classCount u i : ℝ) * (Q.mu i * (Q.m i : ℝ)) :=
      mul_le_mul_of_nonneg_right hZ_le_X (mul_nonneg (Q.mu_pos i).le hm_pos.le)
    calc -(Q.n * Q.classLoad i * Q.mu i) +
          (inServiceCount Q u i : ℝ) * (Q.mu i * (Q.m i : ℝ))
        ≤ -(Q.n * Q.classLoad i * Q.mu i) +
            (classCount u i : ℝ) * (Q.mu i * (Q.m i : ℝ)) := by linarith
      _ = -(Q.mu i * lin u) := by
          dsimp only [lin]
          ring
      _ ≤ -(Q.mu i * B) := by
          linarith [mul_le_mul_of_nonneg_left hlin_gt.le (Q.mu_pos i).le]
  have hb := bounds_via_drift hq hπ hf_nn hvMax0 hδMax0 hB0 hγ hvMax hδMax hdrift
  have hsqrt_eq : B + 2 * vMax * δMax / γ = 3 * Real.sqrt ((Q.n : ℝ) * (Q.m i : ℝ)) := by
    dsimp only [vMax, δMax, γ]
    have hdiv : ((Q.n : ℝ) * (Q.m i : ℝ)) / B = B := by
      dsimp only [B]
      exact Real.div_sqrt
    calc B + 2 * (Q.m i : ℝ) * ((Q.n : ℝ) * Q.mu i) / (Q.mu i * B)
        = B + 2 * (((Q.n : ℝ) * (Q.m i : ℝ)) / B) := by
          field_simp [(Q.mu_pos i).ne', hB_pos.ne']
      _ = B + 2 * B := by rw [hdiv]
      _ = 3 * B := by ring
  exact ⟨hb.2.1, hb.2.2.1.trans_eq hsqrt_eq, hb.2.2.2.1, hb.2.2.2.2.trans_eq hsqrt_eq⟩

/-! ### Diminishing Queueing Probability (Theorem 4.2) -/

private lemma summable_measureReal_singleton {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : Measure S) [IsProbabilityMeasure π] :
    Summable fun s : S ↦ π.real {s} := by
  have hpi_univ : ∑' s : S, π {s} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton π Set.univ MeasurableSet.univ
  exact ENNReal.summable_toReal (hpi_univ ▸ ENNReal.one_ne_top)

private lemma tsum_measureReal_singleton {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : Measure S) [IsProbabilityMeasure π] :
    ∑' s : S, π.real {s} = 1 := by
  have hpi_univ : ∑' s : S, π {s} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton π Set.univ MeasurableSet.univ
  have hr := congrArg ENNReal.toReal hpi_univ
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top π _), ENNReal.toReal_one] at hr
  simpa only [Measure.real_def] using hr

private lemma tsum_indicator_measureReal_mul {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : Measure S) [IsFiniteMeasure π] (E : Set S) (c : ℝ) :
    Summable (fun s ↦ E.indicator (fun s ↦ π.real {s} * c) s) ∧
      ∑' s, E.indicator (fun s ↦ π.real {s} * c) s = π.real E * c := by
  have hind := Measure.tsum_indicator_apply_singleton π E (Set.to_countable E).measurableSet
  have hterm (s : S) :
      (E.indicator (fun s ↦ π {s}) s).toReal = E.indicator (fun s ↦ π.real {s}) s := by
    by_cases hs : s ∈ E <;> simp [hs, Measure.real_def]
  have hs0 : Summable fun s ↦ E.indicator (fun s ↦ π.real {s}) s :=
    (ENNReal.summable_toReal (hind.symm ▸ measure_ne_top π E)).congr hterm
  have hsum : ∑' s, E.indicator (fun s ↦ π.real {s}) s = π.real E := by
    have hr := congrArg ENNReal.toReal hind
    rw [ENNReal.tsum_toReal_eq fun s ↦ by
      by_cases hs : s ∈ E <;> simp [hs, measure_ne_top π]] at hr
    simpa only [hterm, Measure.real_def] using hr
  have heq : (fun s ↦ E.indicator (fun s ↦ π.real {s} * c) s) =
      fun s ↦ E.indicator (fun s ↦ π.real {s}) s * c := by
    ext s
    by_cases hs : s ∈ E <;> simp [hs]
  rw [heq]
  exact ⟨hs0.mul_right c, by rw [tsum_mul_right, hsum]⟩

/-- Theorem 4.2 (Eq. (5)):
under `ρ < 1 - m_max / n`, the stationary queueing probability is bounded by
`(1 / (1 - ρ)) * (3 K √(m_max / n) + m_max / n)`. -/
theorem diminishing_queueing_upper_bound {K : ℕ} (Q : MultiServerFCFS K)
    (hload : Q.totalLoad < 1 - (Q.mMax : ℝ) / (Q.n : ℝ))
    {π : Measure (List (Fin K))} [IsProbabilityMeasure π]
    (hπ : (unifKernel (qRate Q) Q.unifRate).Invariant π) :
    queueingProb Q π ≤
      (1 / (1 - Q.totalLoad)) *
        (3 * (K : ℝ) * Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) +
          (Q.mMax : ℝ) / (Q.n : ℝ)) := by
  have hq := isUniformizableRate_qRate Q
  have hG := stationary_lyapunovG_lt_top Q hload hπ
  have hzero := tsum_ctmcDrift_eq_zero_of_invariant_of_summable hq hπ
    (lyapunovG_nonneg Q) hG.1 (summable_qRate_mul_sub Q (lyapunovG Q))
  let E : Set (List (Fin K)) :=
    {u | (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ)}
  let posPart : Fin K → List (Fin K) → ℝ := fun i u ↦
    max ((Q.n : ℝ) * Q.classLoad i - (Q.m i : ℝ) * (classCount u i : ℝ)) 0
  let sumPos : List (Fin K) → ℝ := fun u ↦ ∑ i : Fin K, posPart i u
  have hsumPos_nn (u : List (Fin K)) : 0 ≤ sumPos u :=
    Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hpt (u : List (Fin K)) :
      ctmcDrift (qRate Q) (lyapunovG Q) u ≤
        (Q.mMax : ℝ) + sumPos u - E.indicator (fun _ ↦ (Q.n : ℝ) * (1 - Q.totalLoad)) u := by
    have hdr := drift_lyapunovG_le Q u
    by_cases hu : u ∈ E
    · have hgt : (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) :=
        hu
      rw [driftBoundH_of_gt Q hgt] at hdr
      rw [Set.indicator_of_mem hu]
      linarith [hsumPos_nn u]
    · have hle : ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) ≤ (Q.n : ℝ) - (Q.mMax : ℝ) :=
        not_lt.mp hu
      rw [driftBoundH_of_le Q hle] at hdr
      rw [Set.indicator_of_notMem hu, sub_zero]
      have hdiff_le : (Q.n : ℝ) * Q.totalLoad - ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ) ≤
          sumPos u := by
        rw [Q.totalLoad_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ ↦ le_max_left _ _
      linarith
  have hs_mMax : Summable fun u : List (Fin K) ↦ π.real {u} * (Q.mMax : ℝ) :=
    (summable_measureReal_singleton π).mul_right _
  have hs_pos_i (i : Fin K) : Summable fun u : List (Fin K) ↦ π.real {u} * posPart i u :=
    (stationary_ssc_bound Q hπ i).1
  have hs_pos : Summable fun u : List (Fin K) ↦ π.real {u} * sumPos u := by
    have heq : (fun u : List (Fin K) ↦ π.real {u} * sumPos u) =
        fun u ↦ ∑ i : Fin K, π.real {u} * posPart i u := by
      ext u
      simp only [sumPos, Finset.mul_sum]
    rw [heq]
    exact summable_sum fun i _ ↦ hs_pos_i i
  obtain ⟨hs_ind, htsum_ind⟩ :=
    tsum_indicator_measureReal_mul π E ((Q.n : ℝ) * (1 - Q.totalLoad))
  have hrhs_sum : Summable fun u : List (Fin K) ↦
      π.real {u} * (Q.mMax : ℝ) + π.real {u} * sumPos u -
        E.indicator (fun u ↦ π.real {u} * ((Q.n : ℝ) * (1 - Q.totalLoad))) u :=
    (hs_mMax.add hs_pos).sub hs_ind
  have hle_tsum : ∑' u : List (Fin K), π.real {u} * ctmcDrift (qRate Q) (lyapunovG Q) u ≤
      ∑' u : List (Fin K),
        (π.real {u} * (Q.mMax : ℝ) + π.real {u} * sumPos u -
          E.indicator (fun u ↦ π.real {u} * ((Q.n : ℝ) * (1 - Q.totalLoad))) u) := by
    refine hzero.1.tsum_le_tsum (fun u ↦ ?_) hrhs_sum
    have hm := mul_le_mul_of_nonneg_left (hpt u) (measureReal_nonneg (μ := π) (s := {u}))
    by_cases hu : u ∈ E
    · simp only [Set.indicator_of_mem hu] at hm ⊢
      linarith
    · simp only [Set.indicator_of_notMem hu, sub_zero] at hm ⊢
      linarith
  rw [hzero.2, (hs_mMax.add hs_pos).tsum_sub hs_ind, hs_mMax.tsum_add hs_pos,
    tsum_mul_right, tsum_measureReal_singleton, one_mul, htsum_ind] at hle_tsum
  have hsum_pos_le : (∑' u : List (Fin K), π.real {u} * sumPos u) ≤
      3 * (K : ℝ) * Real.sqrt ((Q.n : ℝ) * (Q.mMax : ℝ)) := by
    have heq : (∑' u : List (Fin K), π.real {u} * sumPos u) =
        ∑ i : Fin K, ∑' u : List (Fin K), π.real {u} * posPart i u := by
      simp_rw [sumPos, Finset.mul_sum]
      exact Summable.tsum_finsetSum fun i _ ↦ hs_pos_i i
    rw [heq]
    calc ∑ i : Fin K, ∑' u : List (Fin K), π.real {u} * posPart i u
        ≤ ∑ i : Fin K, 3 * Real.sqrt ((Q.n : ℝ) * (Q.m i : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ (stationary_ssc_bound Q hπ i).2.1
      _ ≤ ∑ _i : Fin K, 3 * Real.sqrt ((Q.n : ℝ) * (Q.mMax : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Q.m_le_mMax i)) (Nat.cast_nonneg _)
      _ = 3 * (K : ℝ) * Real.sqrt ((Q.n : ℝ) * (Q.mMax : ℝ)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have hE_mul : π.real E * ((Q.n : ℝ) * (1 - Q.totalLoad)) ≤
      (Q.mMax : ℝ) + 3 * (K : ℝ) * Real.sqrt ((Q.n : ℝ) * (Q.mMax : ℝ)) := by
    linarith
  have hn_pos : (0 : ℝ) < (Q.n : ℝ) := Nat.cast_pos.mpr Q.n_pos
  have h1ρ_pos : 0 < 1 - Q.totalLoad := by
    have hm_nn : 0 ≤ (Q.mMax : ℝ) / (Q.n : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hn_pos.le
    linarith
  have hdenom_pos : 0 < (Q.n : ℝ) * (1 - Q.totalLoad) := mul_pos hn_pos h1ρ_pos
  have hE_le : π.real E ≤
      (1 / (1 - Q.totalLoad)) *
        (3 * (K : ℝ) * Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) + (Q.mMax : ℝ) / (Q.n : ℝ)) := by
    have hsqrt_div :
        Real.sqrt ((Q.n : ℝ) * (Q.mMax : ℝ)) / (Q.n : ℝ) =
          Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) := by
      have hm_nn : 0 ≤ (Q.mMax : ℝ) := Nat.cast_nonneg _
      calc Real.sqrt ((Q.n : ℝ) * (Q.mMax : ℝ)) / (Q.n : ℝ)
          = Real.sqrt ((Q.n : ℝ) * (Q.mMax : ℝ)) / Real.sqrt ((Q.n : ℝ) ^ 2) := by
            rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt (((Q.n : ℝ) * (Q.mMax : ℝ)) / (Q.n : ℝ) ^ 2) := by
            rw [Real.sqrt_div (mul_nonneg hn_pos.le hm_nn)]
        _ = Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) := by
            congr 1
            field_simp [hn_pos.ne']
    have hE_div := (le_div_iff₀ hdenom_pos).mpr hE_mul
    refine hE_div.trans_eq ?_
    calc ((Q.mMax : ℝ) + 3 * (K : ℝ) * Real.sqrt ((Q.n : ℝ) * (Q.mMax : ℝ))) /
            ((Q.n : ℝ) * (1 - Q.totalLoad))
        = (1 / (1 - Q.totalLoad)) *
            (3 * (K : ℝ) * (Real.sqrt ((Q.n : ℝ) * (Q.mMax : ℝ)) / (Q.n : ℝ)) +
              (Q.mMax : ℝ) / (Q.n : ℝ)) := by
          field_simp [hn_pos.ne', h1ρ_pos.ne']
          ring
      _ = (1 / (1 - Q.totalLoad)) *
            (3 * (K : ℝ) * Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) +
              (Q.mMax : ℝ) / (Q.n : ℝ)) := by
          rw [hsqrt_div]
  exact (queueingProb_le Q π).trans hE_le

/-- Eq. (6): if `(1 - ρ^(n))⁻¹ √(m_max^(n) / n) → 0` and
eventually `ρ^(n) < 1 - m_max^(n) / n`, then `P_Q^(n) → 0`. -/
theorem diminishing_queueing_limit {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (π : ℕ → Measure (List (Fin K)))
    (hprob : ∀ᶠ s in atTop, IsProbabilityMeasure (π s))
    (hinv : ∀ᶠ s in atTop, (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π s))
    (hload : ∀ᶠ s in atTop, (Q s).totalLoad < 1 - ((Q s).mMax : ℝ) / ((Q s).n : ℝ))
    (hscale : Tendsto (fun s ↦
      (1 / (1 - (Q s).totalLoad)) *
        Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun s ↦ queueingProb (Q s) (π s)) atTop (𝓝 0) := by
  have hzero : ∀ᶠ s in atTop, 0 ≤ queueingProb (Q s) (π s) := by
    filter_upwards with s
    rw [queueingProb_def]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg ((Q s).p_pos j).le measureReal_nonneg
  have hupper : ∀ᶠ s in atTop,
      queueingProb (Q s) (π s) ≤
        (3 * (K : ℝ) + 1) *
          ((1 / (1 - (Q s).totalLoad)) *
            Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ))) := by
    filter_upwards [hprob, hinv, hload] with s hs_prob hs_inv hs_load
    have hbd := diminishing_queueing_upper_bound (Q s) hs_load hs_inv
    have hn_pos : (0 : ℝ) < ((Q s).n : ℝ) := Nat.cast_pos.mpr (Q s).n_pos
    have hm_nn : (0 : ℝ) ≤ ((Q s).mMax : ℝ) := Nat.cast_nonneg _
    have hr_nn : 0 ≤ ((Q s).mMax : ℝ) / ((Q s).n : ℝ) := div_nonneg hm_nn hn_pos.le
    have hr_le1 : ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Q s).mMax_le_n)
    have hr_le_sqrt :
        ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ≤
          Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) := by
      have hsq : (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) ^ 2 ≤ ((Q s).mMax : ℝ) / ((Q s).n : ℝ) := by
        nlinarith
      calc ((Q s).mMax : ℝ) / ((Q s).n : ℝ)
          = Real.sqrt ((((Q s).mMax : ℝ) / ((Q s).n : ℝ)) ^ 2) := (Real.sqrt_sq hr_nn).symm
        _ ≤ Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) := Real.sqrt_le_sqrt hsq
    have h1ρ_pos : 0 < 1 - (Q s).totalLoad := by linarith
    have hinv_nn : 0 ≤ 1 / (1 - (Q s).totalLoad) := (one_div_pos.mpr h1ρ_pos).le
    refine hbd.trans ?_
    calc (1 / (1 - (Q s).totalLoad)) *
            (3 * (K : ℝ) * Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) +
              ((Q s).mMax : ℝ) / ((Q s).n : ℝ))
        ≤ (1 / (1 - (Q s).totalLoad)) *
            (3 * (K : ℝ) * Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) +
              Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hr_le_sqrt _) hinv_nn
      _ = (3 * (K : ℝ) + 1) *
            ((1 / (1 - (Q s).totalLoad)) *
              Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ))) := by ring
  have hlim_rhs : Tendsto (fun s ↦
      (3 * (K : ℝ) + 1) *
        ((1 / (1 - (Q s).totalLoad)) *
          Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hscale.const_mul (3 * (K : ℝ) + 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs hzero hupper

/-! ### Joint Scaling Regimes (Figure 3) -/

/-- Unified scaling-regime theorem (Figure 3): for `ρ^(n) = 1 - β n^{-α}` and
`m_max^(n) ≤ C n^γ` with `0 < β`, `0 ≤ C`, and `2 α + γ < 1` as `n → ∞`, the system is
eventually stable and has diminishing queueing probability. -/
theorem scaling_regime_diminishing {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (hn : Tendsto (fun s ↦ (Q s).n) atTop atTop)
    {β C α γ : ℝ} (hβ0 : 0 < β) (hC : 0 ≤ C) (hreg : 2 * α + γ < 1)
    (hload : ∀ s, (Q s).totalLoad = 1 - β * ((Q s).n : ℝ) ^ (-α))
    (hmMax : ∀ s, ((Q s).mMax : ℝ) ≤ C * ((Q s).n : ℝ) ^ γ) :
    (∀ᶠ s in atTop,
      (Q s).totalLoad < 1 - ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ∧
        (∀ u₀ : List (Fin K),
          @Kernel.IsPositiveRecurrent (List (Fin K)) _
            (unifKernel (qRate (Q s)) (Q s).unifRate)
            (isMarkovKernel_unifKernel (isUniformizableRate_qRate (Q s))) u₀) ∧
        (∃! π : Measure (List (Fin K)),
          IsProbabilityMeasure π ∧ (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant π)) ∧
      (∀ (π : ℕ → Measure (List (Fin K))),
        (∀ᶠ s in atTop, IsProbabilityMeasure (π s) ∧
          (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π s)) →
        Tendsto (fun s ↦ queueingProb (Q s) (π s)) atTop (𝓝 0)) := by
  let δ : ℝ := (1 - (2 * α + γ)) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  have hnr : Tendsto (fun s ↦ ((Q s).n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hrpow_zero : Tendsto (fun s ↦ ((Q s).n : ℝ) ^ (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp hnr
  have hmaj_zero : Tendsto (fun s ↦ (Real.sqrt C / β) * ((Q s).n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrpow_zero.const_mul (Real.sqrt C / β)
  have hbound : ∀ s,
      0 ≤ (1 / (1 - (Q s).totalLoad)) *
        Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) ∧
      (1 / (1 - (Q s).totalLoad)) *
          Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) ≤
        (Real.sqrt C / β) * ((Q s).n : ℝ) ^ (-δ) := by
    intro s
    have hn_pos : (0 : ℝ) < ((Q s).n : ℝ) := Nat.cast_pos.mpr (Q s).n_pos
    have h1ρ_eq : 1 - (Q s).totalLoad = β * ((Q s).n : ℝ) ^ (-α) := by
      rw [hload s]
      ring
    have h1ρ_pos : 0 < 1 - (Q s).totalLoad := by
      rw [h1ρ_eq]
      exact mul_pos hβ0 (Real.rpow_pos_of_pos hn_pos _)
    refine ⟨mul_nonneg (one_div_pos.mpr h1ρ_pos).le (Real.sqrt_nonneg _), ?_⟩
    have hdiv_inv : 1 / (1 - (Q s).totalLoad) = (1 / β) * ((Q s).n : ℝ) ^ α := by
      rw [h1ρ_eq, one_div, mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg, one_div]
    have hm_le : ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ≤ C * ((Q s).n : ℝ) ^ (γ - 1) := by
      calc ((Q s).mMax : ℝ) / ((Q s).n : ℝ)
          ≤ (C * ((Q s).n : ℝ) ^ γ) / ((Q s).n : ℝ) :=
            div_le_div_of_nonneg_right (hmMax s) hn_pos.le
        _ = C * (((Q s).n : ℝ) ^ γ / ((Q s).n : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one, mul_div_assoc]
        _ = C * ((Q s).n : ℝ) ^ (γ - 1) := by
            rw [← Real.rpow_sub hn_pos]
    have hsqrt_le : Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) ≤
        Real.sqrt C * ((Q s).n : ℝ) ^ ((γ - 1) / 2) := by
      calc Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ))
          ≤ Real.sqrt (C * ((Q s).n : ℝ) ^ (γ - 1)) := Real.sqrt_le_sqrt hm_le
        _ = Real.sqrt C * Real.sqrt (((Q s).n : ℝ) ^ (γ - 1)) := Real.sqrt_mul hC _
        _ = Real.sqrt C * ((Q s).n : ℝ) ^ ((γ - 1) / 2) := by
            rw [Real.sqrt_eq_rpow (((Q s).n : ℝ) ^ (γ - 1)), ← Real.rpow_mul hn_pos.le]
            congr 2
            ring
    have hpow_comb : ((Q s).n : ℝ) ^ α * ((Q s).n : ℝ) ^ ((γ - 1) / 2) =
        ((Q s).n : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      dsimp only [δ]
      ring
    calc (1 / (1 - (Q s).totalLoad)) * Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ))
        = ((1 / β) * ((Q s).n : ℝ) ^ α) *
            Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) := by rw [hdiv_inv]
      _ ≤ ((1 / β) * ((Q s).n : ℝ) ^ α) *
            (Real.sqrt C * ((Q s).n : ℝ) ^ ((γ - 1) / 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_le
            (mul_nonneg (one_div_pos.mpr hβ0).le (Real.rpow_pos_of_pos hn_pos _).le)
      _ = (Real.sqrt C / β) * (((Q s).n : ℝ) ^ α * ((Q s).n : ℝ) ^ ((γ - 1) / 2)) := by
          ring
      _ = (Real.sqrt C / β) * ((Q s).n : ℝ) ^ (-δ) := by rw [hpow_comb]
  have hscale : Tendsto (fun s ↦
      (1 / (1 - (Q s).totalLoad)) *
        Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj_zero
      (fun s ↦ (hbound s).1) (fun s ↦ (hbound s).2)
  have hev_lt1 : ∀ᶠ s in atTop,
      (1 / (1 - (Q s).totalLoad)) * Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) < 1 :=
    (tendsto_order.mp hscale).2 1 zero_lt_one
  have hev_load : ∀ᶠ s in atTop,
      (Q s).totalLoad < 1 - ((Q s).mMax : ℝ) / ((Q s).n : ℝ) := by
    filter_upwards [hev_lt1] with s hs
    have hn_pos : (0 : ℝ) < ((Q s).n : ℝ) := Nat.cast_pos.mpr (Q s).n_pos
    have h1ρ_pos : 0 < 1 - (Q s).totalLoad := by
      rw [hload s]
      have : 0 < β * ((Q s).n : ℝ) ^ (-α) := mul_pos hβ0 (Real.rpow_pos_of_pos hn_pos _)
      linarith
    have hr_nn : 0 ≤ ((Q s).mMax : ℝ) / ((Q s).n : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hr_le1 : ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Q s).mMax_le_n)
    have hr_le_sqrt :
        ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ≤
          Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) := by
      have hsq : (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) ^ 2 ≤ ((Q s).mMax : ℝ) / ((Q s).n : ℝ) := by
        nlinarith
      calc ((Q s).mMax : ℝ) / ((Q s).n : ℝ)
          = Real.sqrt ((((Q s).mMax : ℝ) / ((Q s).n : ℝ)) ^ 2) := (Real.sqrt_sq hr_nn).symm
        _ ≤ Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) := Real.sqrt_le_sqrt hsq
    have hsqrt_lt : Real.sqrt (((Q s).mMax : ℝ) / ((Q s).n : ℝ)) < 1 - (Q s).totalLoad := by
      rwa [one_div_mul_eq_div, div_lt_one h1ρ_pos] at hs
    linarith [hr_le_sqrt.trans_lt hsqrt_lt]
  refine ⟨?_, fun π hπ_ev ↦ ?_⟩
  · filter_upwards [hev_load] with s hs
    exact ⟨hs, (stability_condition (Q s) hs).1, (stability_condition (Q s) hs).2⟩
  · exact diminishing_queueing_limit Q π
      (hπ_ev.mono fun _ h ↦ h.1) (hπ_ev.mono fun _ h ↦ h.2) hev_load hscale

/-- Region 1 (Figure 3): constant load (`α = 0`, `ρ = 1 - β` with `0 < β`) and
bounded server needs (`m_max ≤ C`). -/
theorem region1_constant_constant {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (hn : Tendsto (fun s ↦ (Q s).n) atTop atTop)
    {β C : ℝ} (hβ0 : 0 < β) (hC : 0 ≤ C)
    (hload : ∀ s, (Q s).totalLoad = 1 - β)
    (hmMax : ∀ s, ((Q s).mMax : ℝ) ≤ C) :
    (∀ᶠ s in atTop,
      (Q s).totalLoad < 1 - ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ∧
        (∀ u₀ : List (Fin K),
          @Kernel.IsPositiveRecurrent (List (Fin K)) _
            (unifKernel (qRate (Q s)) (Q s).unifRate)
            (isMarkovKernel_unifKernel (isUniformizableRate_qRate (Q s))) u₀) ∧
        (∃! π : Measure (List (Fin K)),
          IsProbabilityMeasure π ∧ (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant π)) ∧
      (∀ (π : ℕ → Measure (List (Fin K))),
        (∀ᶠ s in atTop, IsProbabilityMeasure (π s) ∧
          (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π s)) →
        Tendsto (fun s ↦ queueingProb (Q s) (π s)) atTop (𝓝 0)) :=
  scaling_regime_diminishing Q hn hβ0 hC (α := 0) (γ := 0) (by norm_num)
    (fun s ↦ by simpa using hload s) (fun s ↦ by simpa using hmMax s)

/-- Region 2 (Figure 3): constant load (`α = 0`, `ρ = 1 - β` with `0 < β`) and
scaling server needs (`m_max ≤ C n^γ` with `γ < 1`). -/
theorem region2_constant_scaling {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (hn : Tendsto (fun s ↦ (Q s).n) atTop atTop)
    {β C γ : ℝ} (hβ0 : 0 < β) (hC : 0 ≤ C) (hγ1 : γ < 1)
    (hload : ∀ s, (Q s).totalLoad = 1 - β)
    (hmMax : ∀ s, ((Q s).mMax : ℝ) ≤ C * ((Q s).n : ℝ) ^ γ) :
    (∀ᶠ s in atTop,
      (Q s).totalLoad < 1 - ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ∧
        (∀ u₀ : List (Fin K),
          @Kernel.IsPositiveRecurrent (List (Fin K)) _
            (unifKernel (qRate (Q s)) (Q s).unifRate)
            (isMarkovKernel_unifKernel (isUniformizableRate_qRate (Q s))) u₀) ∧
        (∃! π : Measure (List (Fin K)),
          IsProbabilityMeasure π ∧ (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant π)) ∧
      (∀ (π : ℕ → Measure (List (Fin K))),
        (∀ᶠ s in atTop, IsProbabilityMeasure (π s) ∧
          (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π s)) →
        Tendsto (fun s ↦ queueingProb (Q s) (π s)) atTop (𝓝 0)) :=
  scaling_regime_diminishing Q hn hβ0 hC (α := 0) (by linarith)
    (fun s ↦ by simpa using hload s) hmMax

/-- Region 3 (Figure 3): heavy traffic (`ρ = 1 - β n^{-α}` with `2 α < 1`) and
constant server needs (`γ = 0`, `m_max ≤ C`). -/
theorem region3_heavy_constant {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (hn : Tendsto (fun s ↦ (Q s).n) atTop atTop)
    {β C α : ℝ} (hβ0 : 0 < β) (hC : 0 ≤ C) (hα1 : 2 * α < 1)
    (hload : ∀ s, (Q s).totalLoad = 1 - β * ((Q s).n : ℝ) ^ (-α))
    (hmMax : ∀ s, ((Q s).mMax : ℝ) ≤ C) :
    (∀ᶠ s in atTop,
      (Q s).totalLoad < 1 - ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ∧
        (∀ u₀ : List (Fin K),
          @Kernel.IsPositiveRecurrent (List (Fin K)) _
            (unifKernel (qRate (Q s)) (Q s).unifRate)
            (isMarkovKernel_unifKernel (isUniformizableRate_qRate (Q s))) u₀) ∧
        (∃! π : Measure (List (Fin K)),
          IsProbabilityMeasure π ∧ (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant π)) ∧
      (∀ (π : ℕ → Measure (List (Fin K))),
        (∀ᶠ s in atTop, IsProbabilityMeasure (π s) ∧
          (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π s)) →
        Tendsto (fun s ↦ queueingProb (Q s) (π s)) atTop (𝓝 0)) :=
  scaling_regime_diminishing Q hn hβ0 hC (γ := 0) (by linarith)
    hload (fun s ↦ by simpa using hmMax s)

/-- Region 4 (Figure 3): joint scaling (`ρ = 1 - β n^{-α}`, `m_max ≤ C n^γ`,
`2 α + γ < 1`). -/
theorem region4_joint_scaling {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (hn : Tendsto (fun s ↦ (Q s).n) atTop atTop)
    {β C α γ : ℝ} (hβ0 : 0 < β) (hC : 0 ≤ C) (hreg : 2 * α + γ < 1)
    (hload : ∀ s, (Q s).totalLoad = 1 - β * ((Q s).n : ℝ) ^ (-α))
    (hmMax : ∀ s, ((Q s).mMax : ℝ) ≤ C * ((Q s).n : ℝ) ^ γ) :
    (∀ᶠ s in atTop,
      (Q s).totalLoad < 1 - ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ∧
        (∀ u₀ : List (Fin K),
          @Kernel.IsPositiveRecurrent (List (Fin K)) _
            (unifKernel (qRate (Q s)) (Q s).unifRate)
            (isMarkovKernel_unifKernel (isUniformizableRate_qRate (Q s))) u₀) ∧
        (∃! π : Measure (List (Fin K)),
          IsProbabilityMeasure π ∧ (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant π)) ∧
      (∀ (π : ℕ → Measure (List (Fin K))),
        (∀ᶠ s in atTop, IsProbabilityMeasure (π s) ∧
          (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π s)) →
        Tendsto (fun s ↦ queueingProb (Q s) (π s)) atTop (𝓝 0)) :=
  scaling_regime_diminishing Q hn hβ0 hC hreg hload hmMax

/-! ### Non-Vacuity Witnesses (Section 7, Table 2) -/

private lemma queueingProb_lt_one_of_invariant {K : ℕ} (Q : MultiServerFCFS K)
    {π : Measure (List (Fin K))} [IsProbabilityMeasure π]
    (hπ : (unifKernel (qRate Q) Q.unifRate).Invariant π) :
    queueingProb Q π < 1 := by
  let _ := isMarkovKernel_unifKernel (isUniformizableRate_qRate Q)
  have hirr := isIrreducible_unifKernel_qRate Q
  have hnil_pos : 0 < π ({[]} : Set (List (Fin K))) :=
    hπ.apply_singleton_pos_of_isIrreducible []
  have hnil_real_pos : 0 < π.real {[]} := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hnil_pos.ne' (measure_ne_top π {[]})
  have hev_lt1 (j : Fin K) : π.real (queueingEvent Q j) < 1 := by
    have hnot : ([] : List (Fin K)) ∉ queueingEvent Q j := by
      rw [mem_queueingEvent, queuedList_nil, servicePrefix_nil, totalServers_nil, zero_add]
      push Not
      exact ⟨rfl, Q.m_le j⟩
    have hsub : queueingEvent Q j ⊆ ({[]} : Set (List (Fin K)))ᶜ := fun u hu hnil ↦
      hnot (hnil ▸ hu)
    have hm := measureReal_mono hsub (μ := π)
    rw [probReal_compl_eq_one_sub (measurableSet_singleton [])] at hm
    linarith
  rw [queueingProb_def]
  calc ∑ j : Fin K, Q.p j * π.real (queueingEvent Q j)
      < ∑ j : Fin K, Q.p j * 1 :=
        Finset.sum_lt_sum_of_nonempty Q.univ_nonempty fun j _ ↦
          mul_lt_mul_of_pos_left (hev_lt1 j) (Q.p_pos j)
    _ = 1 := by
        simp_rw [mul_one, Q.p_sum]

/-- Concrete witness reproducing Simulation Set I (`simulations.tex`, Table 2)
at `n = 1024`, `m = ![3, 10, 32]`, `μ = ![0.25, 0.5, 1]`, and `ρ = 0.875`: verifies
`ρ < 1 - m_max / n`, positive recurrence, unique stationary distribution, the
Theorem 4.2 upper bound, and strict queueing probability `< 1`. -/
theorem simulationSetI_1024_witness :
    let Q : MultiServerFCFS 3 :=
      { n := 1024
        m := ![3, 10, 32]
        lam := 42
        p := ![1 / 3, 1 / 3, 1 / 3]
        mu := ![1 / 4, 1 / 2, 1]
        K_pos := by norm_num
        n_pos := by norm_num
        m_pos := fun i ↦ by fin_cases i <;> norm_num
        m_le := fun i ↦ by fin_cases i <;> norm_num
        lam_pos := by norm_num
        p_pos := fun i ↦ by fin_cases i <;> norm_num
        p_sum := by simp [Fin.sum_univ_three]; norm_num
        mu_pos := fun i ↦ by fin_cases i <;> norm_num }
    Q.n = 1024 ∧ Q.mMax = 32 ∧ Q.totalLoad = 0.875 ∧
      Q.totalLoad < 1 - (Q.mMax : ℝ) / (Q.n : ℝ) ∧
      (∀ u₀ : List (Fin 3),
        @Kernel.IsPositiveRecurrent (List (Fin 3)) _
          (unifKernel (qRate Q) Q.unifRate)
          (isMarkovKernel_unifKernel (isUniformizableRate_qRate Q)) u₀) ∧
      (∃! π : Measure (List (Fin 3)),
        IsProbabilityMeasure π ∧ (unifKernel (qRate Q) Q.unifRate).Invariant π) ∧
      (∀ (π : Measure (List (Fin 3))) [IsProbabilityMeasure π],
        (unifKernel (qRate Q) Q.unifRate).Invariant π →
          queueingProb Q π ≤
            (1 / (1 - Q.totalLoad)) *
              (3 * (3 : ℝ) * Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) +
                (Q.mMax : ℝ) / (Q.n : ℝ)) ∧
          queueingProb Q π < 1) := by
  intro Q
  have hmMax : Q.mMax = 32 := by
    rw [Q.mMax_def]
    decide
  have hload_eq : Q.totalLoad = 0.875 := by
    rw [Q.totalLoad_def, Fin.sum_univ_three]
    simp only [Q.classLoad_apply, Q.arrivalRate_apply]
    norm_num [Q]
  have hstab_cond : Q.totalLoad < 1 - (Q.mMax : ℝ) / (Q.n : ℝ) := by
    rw [hload_eq, hmMax]
    norm_num [Q]
  have hstab := stability_condition Q hstab_cond
  refine ⟨rfl, hmMax, hload_eq, hstab_cond, hstab.1, hstab.2, fun π _ hπ ↦ ?_⟩
  have hbd : queueingProb Q π ≤
      (1 / (1 - Q.totalLoad)) *
        (3 * (3 : ℝ) * Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) +
          (Q.mMax : ℝ) / (Q.n : ℝ)) := by
    simpa using diminishing_queueing_upper_bound Q hstab_cond hπ
  exact ⟨hbd, queueingProb_lt_one_of_invariant Q hπ⟩

/-- Concrete Region-4 witness at `n = 2 ^ 40` (`m = ![3, 40, 2 ^ 20]`, `μ = ![0.25, 0.5, 1]`,
`ρ = 1 - (1 / 4) * n ^ (-0.1) = 63 / 64`) where the explicit Theorem 4.2
upper bound itself is strictly less than `1`. -/
theorem region4_nontrivial_bound_witness :
    let Q : MultiServerFCFS 3 :=
      { n := 2 ^ 40
        m := ![3, 40, 2 ^ 20]
        lam := (63 / 64 : ℝ) * (3 * (2 ^ 40 : ℝ)) / (92 + (2 ^ 20 : ℝ))
        p := ![1 / 3, 1 / 3, 1 / 3]
        mu := ![1 / 4, 1 / 2, 1]
        K_pos := by norm_num
        n_pos := by norm_num
        m_pos := fun i ↦ by fin_cases i <;> norm_num
        m_le := fun i ↦ by fin_cases i <;> norm_num
        lam_pos := by norm_num
        p_pos := fun i ↦ by fin_cases i <;> norm_num
        p_sum := by simp [Fin.sum_univ_three]; norm_num
        mu_pos := fun i ↦ by fin_cases i <;> norm_num }
    Q.mMax = 2 ^ 20 ∧ Q.totalLoad = 63 / 64 ∧
      Q.totalLoad < 1 - (Q.mMax : ℝ) / (Q.n : ℝ) ∧
      (1 / (1 - Q.totalLoad)) *
        (3 * (3 : ℝ) * Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) +
          (Q.mMax : ℝ) / (Q.n : ℝ)) < 1 ∧
      (∃! π : Measure (List (Fin 3)),
        IsProbabilityMeasure π ∧ (unifKernel (qRate Q) Q.unifRate).Invariant π) ∧
      (∀ (π : Measure (List (Fin 3))) [IsProbabilityMeasure π],
        (unifKernel (qRate Q) Q.unifRate).Invariant π → queueingProb Q π < 1) := by
  intro Q
  have hmMax : Q.mMax = 2 ^ 20 := by
    rw [Q.mMax_def]
    decide
  have hload_eq : Q.totalLoad = 63 / 64 := by
    rw [Q.totalLoad_def, Fin.sum_univ_three]
    simp only [Q.classLoad_apply, Q.arrivalRate_apply]
    norm_num [Q]
  have hstab_cond : Q.totalLoad < 1 - (Q.mMax : ℝ) / (Q.n : ℝ) := by
    rw [hload_eq, hmMax]
    norm_num [Q]
  have hsqrt : Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) = 1 / 1024 := by
    rw [hmMax]
    have hq : ((2 ^ 20 : ℕ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) = (1 / 1024 : ℝ) ^ 2 := by
      norm_num
    rw [show (Q.n : ℝ) = ((2 ^ 40 : ℕ) : ℝ) by rfl, hq, Real.sqrt_sq (by norm_num)]
  have hbd_lt1 :
      (1 / (1 - Q.totalLoad)) *
        (3 * (3 : ℝ) * Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) +
          (Q.mMax : ℝ) / (Q.n : ℝ)) < 1 := by
    rw [hload_eq, hsqrt, hmMax]
    norm_num [Q]
  refine ⟨hmMax, hload_eq, hstab_cond, hbd_lt1, (stability_condition Q hstab_cond).2,
    fun π _ hπ ↦ ?_⟩
  have hbd : queueingProb Q π ≤
      (1 / (1 - Q.totalLoad)) *
        (3 * (3 : ℝ) * Real.sqrt ((Q.mMax : ℝ) / (Q.n : ℝ)) +
          (Q.mMax : ℝ) / (Q.n : ℝ)) := by
    simpa using diminishing_queueing_upper_bound Q hstab_cond hπ
  exact hbd.trans_lt hbd_lt1

end Papers.arxiv_2011_10521
