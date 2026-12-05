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

public import PaperLib.Probability.MarkovProcess.UniformizedErgodicity
public import TauCeti.MeasureTheory.MeasurableSpace.List

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Multi-Server FCFS Queueing System: State Space, CTMC Rates, and Queueing Probability

This module formalizes Section 3 (`model.tex`) of
Wang--Xie--Harchol-Balter ("Zero Queueing for Multi-Server Jobs", `arXiv:2011.10521v2`):

* `MultiServerFCFS K`: system parameters `(n, m, lam, p, mu)` for `n` servers and `K` job classes.
* `servicePrefix`, `queuedList`, `classCount`, `inServiceCount`, `queueCount`: FCFS ordered-list
  decomposition on the canonical state space `List (Fin K)` (`model.tex` and Figure 2).
* `qRate`, `unifRate`: continuous-time Markov jump rate matrix and uniformization clock rate,
  with `isUniformizableRate_qRate`, `isIrreducible_unifKernel_qRate`,
  `isAperiodic_unifKernel_qRate`, and the exact generator drift formula `ctmcDrift_qRate_eq`.
* `queueingEvent`, `queueingProb`, `queueingProb_le`: steady-state queueing probability `P_Q^(n)`
  and the upper bound Eq. (3) in `model.tex`.

## Source correspondence

* Section 3 (`model.tex`: Table 1, Eq. (3), state descriptor `\mathbf{U}^{(n)}(t) \in \mathcal{U}`),
  Section 1 (`introduction.tex`: Figure 2), and Section 5 (`diminishing.tex`: head-of-queue
  blocking in Lemma 5.1).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2011_10521

/-! ### System Parameters and Derived Loads -/

/-- Parameter specification of a `K`-class `n`-server FCFS multi-server job queueing system.
Every class has positive arrival rate `lam * p i > 0`, positive service rate `mu i > 0`, and
positive server need `1 ≤ m i ≤ n`. -/
@[ext]
structure MultiServerFCFS (K : ℕ) where
  /-- Total number of servers `n ≥ 1`. -/
  n : ℕ
  /-- Server need `m_i ≥ 1` of each job class `i`. -/
  m : Fin K → ℕ
  /-- Total Poisson arrival rate `λ > 0`. -/
  lam : ℝ
  /-- Arrival class probability distribution `p_i > 0` summing to `1`. -/
  p : Fin K → ℝ
  /-- Exponential service rate `μ_i > 0` of each job class `i`. -/
  mu : Fin K → ℝ
  K_pos : 0 < K
  n_pos : 0 < n
  m_pos : ∀ i, 0 < m i
  m_le : ∀ i, m i ≤ n
  lam_pos : 0 < lam
  p_pos : ∀ i, 0 < p i
  p_sum : ∑ i, p i = 1
  mu_pos : ∀ i, 0 < mu i

namespace MultiServerFCFS

/-- `NeZero K` extracted from `Q.K_pos`. -/
theorem neZero_K {K : ℕ} (Q : MultiServerFCFS K) : NeZero K := ⟨Q.K_pos.ne'⟩

/-- `Finset.univ` on `Fin K` is nonempty. -/
theorem univ_nonempty {K : ℕ} (Q : MultiServerFCFS K) : (Finset.univ : Finset (Fin K)).Nonempty :=
  ⟨⟨0, Q.K_pos⟩, Finset.mem_univ _⟩

/-- Effective Poisson arrival rate `λ_i = λ * p_i` of class `i`. -/
def arrivalRate {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : ℝ := Q.lam * Q.p i

/-- Unfolding lemma for `arrivalRate`. -/
theorem arrivalRate_def {K : ℕ} (Q : MultiServerFCFS K) :
    Q.arrivalRate = fun i ↦ Q.lam * Q.p i := by
  ext i; simp only [arrivalRate]

/-- Pointwise evaluation of `arrivalRate`. -/
@[simp]
theorem arrivalRate_apply {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    Q.arrivalRate i = Q.lam * Q.p i := by
  simp only [arrivalRate]

/-- Positivity of `arrivalRate i`. -/
theorem arrivalRate_pos {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : 0 < Q.arrivalRate i := by
  rw [arrivalRate_apply]
  exact mul_pos Q.lam_pos (Q.p_pos i)

/-- Nonnegativity of `arrivalRate i`. -/
theorem arrivalRate_nonneg {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : 0 ≤ Q.arrivalRate i :=
  (Q.arrivalRate_pos i).le

/-- Total arrival rate across all classes equals `Q.lam`. -/
theorem sum_arrivalRate {K : ℕ} (Q : MultiServerFCFS K) : ∑ i : Fin K, Q.arrivalRate i = Q.lam := by
  simp_rw [arrivalRate_apply, ← Finset.mul_sum, Q.p_sum, mul_one]

/-- Class-`i` traffic load `ρ_i = λ_i * m_i / (n * μ_i)`. -/
def classLoad {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : ℝ :=
  Q.arrivalRate i * (Q.m i : ℝ) / ((Q.n : ℝ) * Q.mu i)

/-- Unfolding lemma for `classLoad`. -/
theorem classLoad_def {K : ℕ} (Q : MultiServerFCFS K) :
    Q.classLoad = fun i ↦ Q.arrivalRate i * (Q.m i : ℝ) / ((Q.n : ℝ) * Q.mu i) := by
  ext i; simp only [classLoad]

/-- Pointwise evaluation of `classLoad`. -/
@[simp]
theorem classLoad_apply {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    Q.classLoad i = Q.arrivalRate i * (Q.m i : ℝ) / ((Q.n : ℝ) * Q.mu i) := by
  simp only [classLoad]

/-- Positivity of `classLoad i`. -/
theorem classLoad_pos {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : 0 < Q.classLoad i := by
  rw [classLoad_apply]
  exact div_pos (mul_pos (Q.arrivalRate_pos i) (Nat.cast_pos.mpr (Q.m_pos i)))
    (mul_pos (Nat.cast_pos.mpr Q.n_pos) (Q.mu_pos i))

/-- Key identity `λ_i * m_i / μ_i = n * ρ_i`. -/
theorem arrivalRate_mul_m_div_mu {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    Q.arrivalRate i * (Q.m i : ℝ) / Q.mu i = (Q.n : ℝ) * Q.classLoad i := by
  rw [classLoad_apply]
  have hn : (Q.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Q.n_pos.ne'
  have hmu : Q.mu i ≠ 0 := (Q.mu_pos i).ne'
  field_simp [hn, hmu]

/-- Key identity `λ_i * m_i = n * ρ_i * μ_i`. -/
theorem arrivalRate_mul_m_eq {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    Q.arrivalRate i * (Q.m i : ℝ) = (Q.n : ℝ) * Q.classLoad i * Q.mu i := by
  have hmu : Q.mu i ≠ 0 := (Q.mu_pos i).ne'
  have h := Q.arrivalRate_mul_m_div_mu i
  field_simp [hmu] at h ⊢
  linarith

/-- Total system load `ρ = ∑ i, ρ_i`. -/
def totalLoad {K : ℕ} (Q : MultiServerFCFS K) : ℝ := ∑ i : Fin K, Q.classLoad i

/-- Unfolding lemma for `totalLoad`. -/
theorem totalLoad_def {K : ℕ} (Q : MultiServerFCFS K) :
    Q.totalLoad = ∑ i : Fin K, Q.classLoad i := by
  simp only [totalLoad]

/-- Positivity of `totalLoad`. -/
theorem totalLoad_pos {K : ℕ} (Q : MultiServerFCFS K) : 0 < Q.totalLoad := by
  rw [totalLoad_def]
  obtain ⟨i₀, hi₀⟩ := Q.univ_nonempty
  exact (Q.classLoad_pos i₀).trans_le
    (Finset.single_le_sum (fun j _ ↦ (Q.classLoad_pos j).le) hi₀)

/-- Sum of expected work arrival rates equals `n * ρ`. -/
theorem sum_arrivalRate_mul_m_div_mu {K : ℕ} (Q : MultiServerFCFS K) :
    ∑ i : Fin K, Q.arrivalRate i * (Q.m i : ℝ) / Q.mu i = (Q.n : ℝ) * Q.totalLoad := by
  simp_rw [Q.arrivalRate_mul_m_div_mu, ← Finset.mul_sum, totalLoad_def]

/-- Maximum server need `m_max = max_i m_i`. -/
def mMax {K : ℕ} (Q : MultiServerFCFS K) : ℕ := Finset.univ.sup' Q.univ_nonempty Q.m

/-- Unfolding lemma for `mMax`. -/
theorem mMax_def {K : ℕ} (Q : MultiServerFCFS K) :
    Q.mMax = Finset.univ.sup' Q.univ_nonempty Q.m := by
  simp only [mMax]

/-- Every class server need is bounded above by `Q.mMax`. -/
theorem m_le_mMax {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : Q.m i ≤ Q.mMax := by
  rw [mMax_def]
  exact Finset.le_sup' Q.m (Finset.mem_univ i)

/-- Positivity of `Q.mMax`. -/
theorem mMax_pos {K : ℕ} (Q : MultiServerFCFS K) : 0 < Q.mMax := by
  obtain ⟨i₀, _⟩ := Q.univ_nonempty
  exact (Q.m_pos i₀).trans_le (Q.m_le_mMax i₀)

/-- Upper bound `Q.mMax ≤ Q.n`. -/
theorem mMax_le_n {K : ℕ} (Q : MultiServerFCFS K) : Q.mMax ≤ Q.n := by
  rw [mMax_def]
  exact (Finset.sup'_le Q.univ_nonempty Q.m) fun i _ ↦ Q.m_le i

/-- Minimum service rate `μ_min = min_i μ_i`. -/
def muMin {K : ℕ} (Q : MultiServerFCFS K) : ℝ := Finset.univ.inf' Q.univ_nonempty Q.mu

/-- Unfolding lemma for `muMin`. -/
theorem muMin_def {K : ℕ} (Q : MultiServerFCFS K) :
    Q.muMin = Finset.univ.inf' Q.univ_nonempty Q.mu := by
  simp only [muMin]

/-- Lower bound `Q.muMin ≤ Q.mu i`. -/
theorem muMin_le {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : Q.muMin ≤ Q.mu i := by
  rw [muMin_def]
  exact Finset.inf'_le Q.mu (Finset.mem_univ i)

/-- Positivity of `Q.muMin`. -/
theorem muMin_pos {K : ℕ} (Q : MultiServerFCFS K) : 0 < Q.muMin := by
  rw [muMin_def, Finset.lt_inf'_iff]
  intro i _
  exact Q.mu_pos i

/-- Maximum service rate `μ_max = max_i μ_i`. -/
def muMax {K : ℕ} (Q : MultiServerFCFS K) : ℝ := Finset.univ.sup' Q.univ_nonempty Q.mu

/-- Unfolding lemma for `muMax`. -/
theorem muMax_def {K : ℕ} (Q : MultiServerFCFS K) :
    Q.muMax = Finset.univ.sup' Q.univ_nonempty Q.mu := by
  simp only [muMax]

/-- Upper bound `Q.mu i ≤ Q.muMax`. -/
theorem le_muMax {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : Q.mu i ≤ Q.muMax := by
  rw [muMax_def]
  exact Finset.le_sup' Q.mu (Finset.mem_univ i)

/-- Positivity of `Q.muMax`. -/
theorem muMax_pos {K : ℕ} (Q : MultiServerFCFS K) : 0 < Q.muMax := by
  obtain ⟨i₀, _⟩ := Q.univ_nonempty
  exact (Q.mu_pos i₀).trans_le (Q.le_muMax i₀)

/-- Uniformization clock rate `Λ = λ + ∑ i, μ_i * (n / m_i)`. -/
def unifRate {K : ℕ} (Q : MultiServerFCFS K) : ℝ :=
  Q.lam + ∑ i : Fin K, Q.mu i * ((Q.n : ℝ) / (Q.m i : ℝ))

/-- Unfolding lemma for `unifRate`. -/
theorem unifRate_def {K : ℕ} (Q : MultiServerFCFS K) :
    Q.unifRate = Q.lam + ∑ i : Fin K, Q.mu i * ((Q.n : ℝ) / (Q.m i : ℝ)) := by
  simp only [unifRate]

/-- Positivity of `unifRate`. -/
theorem unifRate_pos {K : ℕ} (Q : MultiServerFCFS K) : 0 < Q.unifRate := by
  rw [unifRate_def]
  have hsum : 0 ≤ ∑ i : Fin K, Q.mu i * ((Q.n : ℝ) / (Q.m i : ℝ)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Q.mu_pos i).le
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  linarith [Q.lam_pos]

/-- Strict excess `Q.lam < Q.unifRate`. -/
theorem lam_lt_unifRate {K : ℕ} (Q : MultiServerFCFS K) : Q.lam < Q.unifRate := by
  rw [unifRate_def]
  obtain ⟨i₀, hi₀⟩ := Q.univ_nonempty
  have hterm : 0 < Q.mu i₀ * ((Q.n : ℝ) / (Q.m i₀ : ℝ)) :=
    mul_pos (Q.mu_pos i₀)
      (div_pos (Nat.cast_pos.mpr Q.n_pos) (Nat.cast_pos.mpr (Q.m_pos i₀)))
  have hle := Finset.single_le_sum (f := fun i ↦ Q.mu i * ((Q.n : ℝ) / (Q.m i : ℝ)))
    (fun i _ ↦ mul_nonneg (Q.mu_pos i).le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hi₀
  linarith

end MultiServerFCFS

/-! ### FCFS Prefix / Queue Decomposition on `List (Fin K)` -/

/-- Recursive FCFS admission prefix consuming remaining server capacity `rem`. -/
def takeFit {K : ℕ} (m : Fin K → ℕ) : ℕ → List (Fin K) → List (Fin K)
  | _, [] => []
  | rem, i :: rest => if m i ≤ rem then i :: takeFit m (rem - m i) rest else []

/-- Pointwise evaluation of `takeFit` on the empty list. -/
@[simp]
theorem takeFit_nil {K : ℕ} (m : Fin K → ℕ) (rem : ℕ) : takeFit m rem [] = [] := by
  simp only [takeFit]

/-- Pointwise evaluation of `takeFit` on a cons list. -/
@[simp]
theorem takeFit_cons {K : ℕ} (m : Fin K → ℕ) (rem : ℕ) (i : Fin K) (rest : List (Fin K)) :
    takeFit m rem (i :: rest) =
      if m i ≤ rem then i :: takeFit m (rem - m i) rest else [] := by
  simp only [takeFit]

/-- Total servers requested by a list `u` under server-need map `m`. -/
def totalServers {K : ℕ} (m : Fin K → ℕ) (u : List (Fin K)) : ℕ :=
  (u.map m).sum

/-- Total servers on empty list. -/
@[simp]
theorem totalServers_nil {K : ℕ} (m : Fin K → ℕ) : totalServers m [] = 0 := by
  simp only [totalServers, List.map_nil, List.sum_nil]

/-- Total servers on cons list. -/
@[simp]
theorem totalServers_cons {K : ℕ} (m : Fin K → ℕ) (i : Fin K) (u : List (Fin K)) :
    totalServers m (i :: u) = m i + totalServers m u := by
  simp only [totalServers, List.map_cons, List.sum_cons]

/-- Total servers on concatenated lists. -/
@[simp]
theorem totalServers_append {K : ℕ} (m : Fin K → ℕ) (u v : List (Fin K)) :
    totalServers m (u ++ v) = totalServers m u + totalServers m v := by
  simp [totalServers]

private lemma takeFit_isPrefix {K : ℕ} (m : Fin K → ℕ) :
    ∀ (rem : ℕ) (u : List (Fin K)), takeFit m rem u <+: u
  | _, [] => List.prefix_rfl
  | rem, i :: rest => by
    rw [takeFit_cons]
    split_ifs
    · exact List.cons_prefix_cons.mpr ⟨rfl, takeFit_isPrefix m (rem - m i) rest⟩
    · exact List.nil_prefix

private lemma takeFit_length_le {K : ℕ} (m : Fin K → ℕ) (rem : ℕ) (u : List (Fin K)) :
    (takeFit m rem u).length ≤ u.length :=
  (takeFit_isPrefix m rem u).length_le

private lemma takeFit_append_drop {K : ℕ} (m : Fin K → ℕ) :
    ∀ (rem : ℕ) (u : List (Fin K)),
      takeFit m rem u ++ u.drop (takeFit m rem u).length = u
  | _, [] => rfl
  | rem, i :: rest => by
    rw [takeFit_cons]
    split_ifs with hi
    · rw [List.length_cons, List.drop_succ_cons, List.cons_append,
        takeFit_append_drop m (rem - m i) rest]
    · simp

private lemma totalServers_takeFit_le {K : ℕ} (m : Fin K → ℕ) :
    ∀ (rem : ℕ) (u : List (Fin K)), totalServers m (takeFit m rem u) ≤ rem
  | _, [] => Nat.zero_le _
  | rem, i :: rest => by
    rw [takeFit_cons]
    split_ifs with h
    · rw [totalServers_cons]
      have hrec := totalServers_takeFit_le m (rem - m i) rest
      omega
    · simp

private lemma totalServers_takeFit_head_drop {K : ℕ} (m : Fin K → ℕ) :
    ∀ (rem : ℕ) (u : List (Fin K)) {j : Fin K} {tl : List (Fin K)},
      u.drop (takeFit m rem u).length = j :: tl →
        rem < totalServers m (takeFit m rem u) + m j
  | _, [], _, _, h => by simp at h
  | rem, i :: rest, j, tl, h => by
    rw [takeFit_cons] at h ⊢
    split_ifs at h with hi
    · rw [List.length_cons, List.drop_succ_cons] at h
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hi h', totalServers_cons]
      have hrec := totalServers_takeFit_head_drop m (rem - m i) rest h
      omega
    · simp only [List.length_nil, List.drop_zero, List.cons.injEq] at h
      rcases h with ⟨rfl, _⟩
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hi, totalServers_nil, zero_add]
      omega

private lemma takeFit_eq_self_of_totalServers_le {K : ℕ} (m : Fin K → ℕ) :
    ∀ (rem : ℕ) (u : List (Fin K)), totalServers m u ≤ rem → takeFit m rem u = u
  | _, [], _ => rfl
  | rem, i :: rest, h => by
    rw [totalServers_cons] at h
    rw [takeFit_cons, ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega) hnot]
    congr 1
    exact takeFit_eq_self_of_totalServers_le m (rem - m i) rest (by omega)

/-- Prefix of `u` currently in service under FCFS capacity `Q.n`. -/
def servicePrefix {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) : List (Fin K) :=
  takeFit Q.m Q.n u

/-- Unfolding lemma for `servicePrefix`. -/
theorem servicePrefix_def {K : ℕ} (Q : MultiServerFCFS K) :
    servicePrefix Q = takeFit Q.m Q.n := by
  ext u; simp only [servicePrefix]

/-- Pointwise evaluation of `servicePrefix` at `[]`. -/
@[simp]
theorem servicePrefix_nil {K : ℕ} (Q : MultiServerFCFS K) : servicePrefix Q [] = [] := by
  simp only [servicePrefix, takeFit_nil]

/-- Suffix of `u` currently waiting in the FCFS queue. -/
def queuedList {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) : List (Fin K) :=
  u.drop (servicePrefix Q u).length

/-- Unfolding lemma for `queuedList`. -/
theorem queuedList_def {K : ℕ} (Q : MultiServerFCFS K) :
    queuedList Q = fun u ↦ u.drop (servicePrefix Q u).length := by
  ext u; simp only [queuedList]

/-- Pointwise evaluation of `queuedList` at `[]`. -/
@[simp]
theorem queuedList_nil {K : ℕ} (Q : MultiServerFCFS K) : queuedList Q [] = [] := by
  simp only [queuedList, servicePrefix_nil, List.length_nil, List.drop_zero]

/-- Partition identity: `servicePrefix Q u ++ queuedList Q u = u`. -/
@[simp]
theorem servicePrefix_append_queuedList {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    servicePrefix Q u ++ queuedList Q u = u := by
  rw [servicePrefix_def, queuedList_def, servicePrefix_def]
  exact takeFit_append_drop Q.m Q.n u

/-- Total servers occupied by in-service jobs never exceeds `Q.n`. -/
theorem totalServers_servicePrefix_le {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    totalServers Q.m (servicePrefix Q u) ≤ Q.n := by
  rw [servicePrefix_def]
  exact totalServers_takeFit_le Q.m Q.n u

/-- Head-of-queue blocking: if `queuedList Q u = j :: tl`, then
`Q.n < totalServers Q.m (servicePrefix Q u) + Q.m j`. -/
theorem n_lt_totalServers_servicePrefix_add_head {K : ℕ} (Q : MultiServerFCFS K)
    {u : List (Fin K)} {j : Fin K} {tl : List (Fin K)}
    (hq : queuedList Q u = j :: tl) :
    Q.n < totalServers Q.m (servicePrefix Q u) + Q.m j := by
  rw [queuedList_def] at hq
  rw [servicePrefix_def] at hq ⊢
  exact totalServers_takeFit_head_drop Q.m Q.n u hq

/-- If all jobs in `u` fit inside `Q.n` servers, every job is in service and the queue is empty. -/
theorem servicePrefix_eq_self_of_totalServers_le {K : ℕ} (Q : MultiServerFCFS K)
    {u : List (Fin K)} (hle : totalServers Q.m u ≤ Q.n) :
    servicePrefix Q u = u := by
  rw [servicePrefix_def]
  exact takeFit_eq_self_of_totalServers_le Q.m Q.n u hle

/-- If all jobs in `u` fit inside `Q.n` servers, `queuedList Q u = []`. -/
theorem queuedList_eq_nil_of_totalServers_le {K : ℕ} (Q : MultiServerFCFS K)
    {u : List (Fin K)} (hle : totalServers Q.m u ≤ Q.n) :
    queuedList Q u = [] := by
  simp [queuedList_def, servicePrefix_eq_self_of_totalServers_le Q hle]

/-- Number of class-`i` jobs in the system `X_i(u)`. -/
def classCount {K : ℕ} (u : List (Fin K)) (i : Fin K) : ℕ :=
  u.count i

/-- Unfolding lemma for `classCount`. -/
theorem classCount_def {K : ℕ} (u : List (Fin K)) :
    classCount u = fun i ↦ u.count i := by
  ext i; simp only [classCount]

/-- Pointwise evaluation of `classCount`. -/
@[simp]
theorem classCount_apply {K : ℕ} (u : List (Fin K)) (i : Fin K) :
    classCount u i = u.count i := by
  simp only [classCount]

/-- Number of class-`i` jobs in service `Z_i(u)`. -/
def inServiceCount {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (i : Fin K) : ℕ :=
  (servicePrefix Q u).count i

/-- Unfolding lemma for `inServiceCount`. -/
theorem inServiceCount_def {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    inServiceCount Q u = fun i ↦ (servicePrefix Q u).count i := by
  ext i; simp only [inServiceCount]

/-- Pointwise evaluation of `inServiceCount`. -/
@[simp]
theorem inServiceCount_apply {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (i : Fin K) :
    inServiceCount Q u i = (servicePrefix Q u).count i := by
  simp only [inServiceCount]

/-- Number of class-`i` jobs waiting in the queue `Q_i(u)`. -/
def queueCount {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (i : Fin K) : ℕ :=
  (queuedList Q u).count i

/-- Unfolding lemma for `queueCount`. -/
theorem queueCount_def {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    queueCount Q u = fun i ↦ (queuedList Q u).count i := by
  ext i; simp only [queueCount]

/-- Pointwise evaluation of `queueCount`. -/
@[simp]
theorem queueCount_apply {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (i : Fin K) :
    queueCount Q u i = (queuedList Q u).count i := by
  simp only [queueCount]

/-- Exact decomposition `Z_i(u) + Q_i(u) = X_i(u)`. -/
theorem inServiceCount_add_queueCount {K : ℕ} (Q : MultiServerFCFS K)
    (u : List (Fin K)) (i : Fin K) :
    inServiceCount Q u i + queueCount Q u i = classCount u i := by
  rw [inServiceCount_apply, queueCount_apply, classCount_apply, ← List.count_append,
    servicePrefix_append_queuedList]

/-- Real subtraction identity `(X_i(u) : ℝ) - (Q_i(u) : ℝ) = (Z_i(u) : ℝ)`. -/
theorem classCount_sub_queueCount_real {K : ℕ} (Q : MultiServerFCFS K)
    (u : List (Fin K)) (i : Fin K) :
    (classCount u i : ℝ) - (queueCount Q u i : ℝ) = (inServiceCount Q u i : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (inServiceCount_add_queueCount Q u i)
  push_cast at h
  linarith

/-- Sum of `m_i * u.count i` equals `totalServers m u`. -/
theorem sum_mul_count_eq_totalServers {K : ℕ} (m : Fin K → ℕ) (u : List (Fin K)) :
    ∑ i : Fin K, m i * u.count i = totalServers m u := by
  induction u with
  | nil => simp
  | cons a rest ih =>
    rw [totalServers_cons, ← ih]
    simp_rw [List.count_cons, mul_add]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    simp [beq_iff_eq, mul_ite]

/-- In-service server usage satisfies `∑ i, m_i * Z_i(u) ≤ Q.n`. -/
theorem sum_mul_inServiceCount_le {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    ∑ i : Fin K, Q.m i * inServiceCount Q u i ≤ Q.n := by
  simp_rw [inServiceCount_apply, sum_mul_count_eq_totalServers]
  exact totalServers_servicePrefix_le Q u

/-- Per-class upper bound `Z_i(u) ≤ n / m_i` in `ℝ`. -/
theorem inServiceCount_le_div {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (i : Fin K) :
    (inServiceCount Q u i : ℝ) ≤ (Q.n : ℝ) / (Q.m i : ℝ) := by
  have hm : (0 : ℝ) < Q.m i := Nat.cast_pos.mpr (Q.m_pos i)
  rw [le_div_iff₀ hm, mul_comm]
  have hle : Q.m i * inServiceCount Q u i ≤ ∑ j : Fin K, Q.m j * inServiceCount Q u j :=
    Finset.single_le_sum (f := fun j : Fin K ↦ Q.m j * inServiceCount Q u j)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact_mod_cast hle.trans (sum_mul_inServiceCount_le Q u)

/-- Head-of-queue blocking in real coordinates: in any state `u`, either `queuedList Q u = []`
(so `inServiceCount = classCount`) or `n - m_max < ∑ i, m_i * Z_i(u)`. -/
theorem sum_mul_inServiceCount_gt_of_queued_ne_nil {K : ℕ} (Q : MultiServerFCFS K)
    {u : List (Fin K)} (hne : queuedList Q u ≠ []) :
    (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (inServiceCount Q u i : ℝ) := by
  cases hq : queuedList Q u with
  | nil => exact absurd hq hne
  | cons j tl =>
    have hlt := n_lt_totalServers_servicePrefix_add_head Q hq
    have hm : Q.m j ≤ Q.mMax := Q.m_le_mMax j
    have heq :
        totalServers Q.m (servicePrefix Q u) = ∑ i : Fin K, Q.m i * inServiceCount Q u i := by
      simp_rw [inServiceCount_apply, sum_mul_count_eq_totalServers]
    have hnat : Q.n < (∑ i : Fin K, Q.m i * inServiceCount Q u i) + Q.mMax := by omega
    have hreal : (Q.n : ℝ) < (∑ i : Fin K, (Q.m i : ℝ) * (inServiceCount Q u i : ℝ)) +
        (Q.mMax : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- Total server usage `∑ i, m_i * (X_i - Q_i)` exceeds `n - m_max` whenever
`∑ i, m_i * X_i > n - m_max` (the key blocking step in Lemma 5.1). -/
theorem n_sub_mMax_lt_sum_mul_inServiceCount_of_lt {K : ℕ} (Q : MultiServerFCFS K)
    {u : List (Fin K)}
    (hgt : (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ)) :
    (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (inServiceCount Q u i : ℝ) := by
  by_cases hq : queuedList Q u = []
  · have heq : ∀ i : Fin K, inServiceCount Q u i = classCount u i := fun i ↦ by
      have h := inServiceCount_add_queueCount Q u i
      rw [queueCount_apply, hq, List.count_nil, add_zero] at h
      exact h
    simpa only [heq] using hgt
  · exact sum_mul_inServiceCount_gt_of_queued_ne_nil Q hq

/-! ### Figure 2 Explicit Verification -/

/-- Exact reproduction of Figure 2 (`introduction.tex`): with `n = 9`, `K = 4`, `m_i = i`, and
arrival-order descriptor `[3, 1, 4, 3, 4, 1, 4, 1]` (shifted to `Fin 4`), the first three jobs
`[3, 1, 4]` enter service (consuming `8` servers, leaving `1` idle), while the head-of-queue job
of class `3` (`m_3 = 3 > 1`) blocks the remaining `[3, 4, 1, 4, 1]`. -/
theorem figure2_multiserver_example :
    let Q : MultiServerFCFS 4 :=
      { n := 9
        m := ![1, 2, 3, 4]
        lam := 1
        p := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
        mu := ![1, 1, 1, 1]
        K_pos := by norm_num
        n_pos := by norm_num
        m_pos := fun i ↦ by fin_cases i <;> norm_num
        m_le := fun i ↦ by fin_cases i <;> norm_num
        lam_pos := by norm_num
        p_pos := fun i ↦ by fin_cases i <;> norm_num
        p_sum := by simp [Fin.sum_univ_four]; norm_num
        mu_pos := fun i ↦ by fin_cases i <;> norm_num }
    let u : List (Fin 4) := [2, 0, 3, 2, 3, 0, 3, 0]
    servicePrefix Q u = [2, 0, 3] ∧
      queuedList Q u = [2, 3, 0, 3, 0] ∧
      totalServers Q.m (servicePrefix Q u) = 8 ∧
      Q.n - totalServers Q.m (servicePrefix Q u) = 1 := by
  intro Q u
  rw [servicePrefix_def, queuedList_def, servicePrefix_def]
  decide

/-! ### CTMC Rate Kernel `qRate`, Uniformizability, Irreducibility, and Aperiodicity -/

/-- Continuous-time Markov chain jump rate `q(u, v)` on `List (Fin K)` for the multi-server
FCFS queueing model: class-`i` arrivals `u ↦ u ++ [i]` at rate `λ_i`, and in-service departures
`u ↦ u.eraseIdx k` at rate `μ_{u[k]}` summed over in-service indices `k`. -/
def qRate {K : ℕ} (Q : MultiServerFCFS K) (u v : List (Fin K)) : ℝ :=
  (∑ i : Fin K, if v = u ++ [i] then Q.arrivalRate i else 0) +
    ∑ k : Fin (servicePrefix Q u).length,
      if v = u.eraseIdx k.1 then Q.mu ((servicePrefix Q u)[k]) else 0

/-- Unfolding lemma for `qRate`. -/
theorem qRate_def {K : ℕ} (Q : MultiServerFCFS K) :
    qRate Q = fun u v ↦
      (∑ i : Fin K, if v = u ++ [i] then Q.arrivalRate i else 0) +
        ∑ k : Fin (servicePrefix Q u).length,
          if v = u.eraseIdx k.1 then Q.mu ((servicePrefix Q u)[k]) else 0 := by
  ext u v; simp only [qRate]

/-- Pointwise evaluation of `qRate`. -/
theorem qRate_apply {K : ℕ} (Q : MultiServerFCFS K) (u v : List (Fin K)) :
    qRate Q u v =
      (∑ i : Fin K, if v = u ++ [i] then Q.arrivalRate i else 0) +
        ∑ k : Fin (servicePrefix Q u).length,
          if v = u.eraseIdx k.1 then Q.mu ((servicePrefix Q u)[k]) else 0 := by
  simp only [qRate]

/-- Diagonal entries of `qRate Q` vanish. -/
@[simp]
theorem qRate_self {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    qRate Q u u = 0 := by
  rw [qRate_apply]
  have h1 : ∀ i : Fin K, u ≠ u ++ [i] := fun i h ↦ by
    have := congrArg List.length h
    simp at this
  have h2 : ∀ k : Fin (servicePrefix Q u).length, u ≠ u.eraseIdx k.1 := fun k h ↦ by
    have hlen_le : (servicePrefix Q u).length ≤ u.length := by
      rw [servicePrefix_def]
      exact takeFit_length_le Q.m Q.n u
    have hlt : k.1 < u.length := k.2.trans_le hlen_le
    have hlen := congrArg List.length h
    rw [List.length_eraseIdx_of_lt hlt] at hlen
    omega
  simp [h1, h2]

/-- Off-diagonal nonnegativity of `qRate Q`. -/
theorem hasNonnegOffDiag_qRate {K : ℕ} (Q : MultiServerFCFS K) :
    HasNonnegOffDiag (qRate Q) := by
  intro u v _
  rw [qRate_apply]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun k _ ↦ ?_)
  · split_ifs <;> [exact Q.arrivalRate_nonneg i; exact le_rfl]
  · split_ifs <;> [exact (Q.mu_pos _).le; exact le_rfl]

private theorem qRate_eq_zero_of_notMem_targets {K : ℕ} (Q : MultiServerFCFS K)
    (u v : List (Fin K))
    (h1 : ∀ i : Fin K, v ≠ u ++ [i])
    (h2 : ∀ k : Fin (servicePrefix Q u).length, v ≠ u.eraseIdx k.1) :
    qRate Q u v = 0 := by
  rw [qRate_apply]
  simp [h1, h2]

private def qTargets {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    Finset (List (Fin K)) :=
  Finset.univ.image (fun i : Fin K ↦ u ++ [i]) ∪
    Finset.univ.image (fun k : Fin (servicePrefix Q u).length ↦ u.eraseIdx k.1)

private theorem qRate_eq_zero_of_notMem_qTargets {K : ℕ} (Q : MultiServerFCFS K)
    {u v : List (Fin K)} (hv : v ∉ qTargets Q u) : qRate Q u v = 0 := by
  simp only [qTargets, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    not_or, not_exists] at hv
  exact qRate_eq_zero_of_notMem_targets Q u v (fun i heq ↦ hv.1 i heq.symm)
    (fun k heq ↦ hv.2 k heq.symm)

private theorem tsum_qRate_mul {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K))
    (f : List (Fin K) → ℝ) :
    (∑' v, qRate Q u v * f v) =
      (∑ i : Fin K, Q.arrivalRate i * f (u ++ [i])) +
        ∑ k : Fin (servicePrefix Q u).length,
          Q.mu ((servicePrefix Q u)[k]) * f (u.eraseIdx k.1) := by
  rw [tsum_eq_sum (s := qTargets Q u) fun v hv ↦ by
    rw [qRate_eq_zero_of_notMem_qTargets Q hv, zero_mul]]
  have hrw : ∀ v : List (Fin K), qRate Q u v * f v =
      (∑ i : Fin K, if v = u ++ [i] then Q.arrivalRate i * f (u ++ [i]) else 0) +
        ∑ k : Fin (servicePrefix Q u).length,
          if v = u.eraseIdx k.1 then
            Q.mu ((servicePrefix Q u)[k]) * f (u.eraseIdx k.1)
          else 0 := fun v ↦ by
    rw [qRate_apply, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ ?_
    · split_ifs with h <;> simp [h]
    · split_ifs with h <;> simp [h]
  simp_rw [hrw, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [qTargets]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [qTargets]

/-- Any state function `V : List (Fin K) → ℝ` is `qRate`-drift summable at every state `u`. -/
theorem summable_qRate_mul_sub {K : ℕ} (Q : MultiServerFCFS K)
    (V : List (Fin K) → ℝ) (u : List (Fin K)) :
    Summable fun v ↦ qRate Q u v * (V v - V u) :=
  summable_of_ne_finset_zero (s := qTargets Q u) fun v hv ↦ by
    rw [qRate_eq_zero_of_notMem_qTargets Q hv, zero_mul]

/-- Exact generator drift formula for `qRate Q` and any potential `V : List (Fin K) → ℝ`. -/
theorem ctmcDrift_qRate_eq {K : ℕ} (Q : MultiServerFCFS K)
    (V : List (Fin K) → ℝ) (u : List (Fin K)) :
    ctmcDrift (qRate Q) V u =
      (∑ i : Fin K, Q.arrivalRate i * (V (u ++ [i]) - V u)) +
        ∑ k : Fin (servicePrefix Q u).length,
          Q.mu ((servicePrefix Q u)[k]) * (V (u.eraseIdx k.1) - V u) := by
  rw [ctmcDrift_apply]
  exact tsum_qRate_mul Q u fun v ↦ V v - V u

private theorem sum_list_get_eq_count {K : ℕ} (g : Fin K → ℝ) :
    ∀ w : List (Fin K),
      (∑ k : Fin w.length, g (w[k])) = ∑ i : Fin K, (w.count i : ℝ) * g i
  | [] => by simp
  | a :: rest => by
    change (∑ k : Fin (rest.length + 1), g ((a :: rest)[k])) = _
    rw [Fin.sum_univ_succ]
    have hhead : (a :: rest)[(0 : Fin (rest.length + 1))] = a := rfl
    have htail : ∀ k : Fin rest.length, (a :: rest)[k.succ] = rest[k] := fun k ↦ rfl
    simp_rw [hhead, htail, sum_list_get_eq_count g rest]
    simp_rw [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp [beq_iff_eq]

private theorem sum_servicePrefix_mu_eq {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K))
    (g : Fin K → ℝ) :
    (∑ k : Fin (servicePrefix Q u).length, g ((servicePrefix Q u)[k])) =
      ∑ i : Fin K, (inServiceCount Q u i : ℝ) * g i := by
  simp_rw [inServiceCount_apply]
  exact sum_list_get_eq_count g (servicePrefix Q u)

/-- Exact exit rate `exitRate (qRate Q) u = λ + ∑ i, μ_i * Z_i(u)`. -/
theorem exitRate_qRate_eq {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    exitRate (qRate Q) u =
      Q.lam + ∑ i : Fin K, Q.mu i * (inServiceCount Q u i : ℝ) := by
  rw [exitRate_apply]
  have hrew : (fun v ↦ if v = u then 0 else qRate Q u v) = fun v ↦ qRate Q u v * 1 := by
    ext v
    by_cases hv : v = u
    · subst hv; simp only [↓reduceIte, qRate_self, zero_mul]
    · simp only [hv, ↓reduceIte, mul_one]
  rw [hrew, tsum_qRate_mul Q u (fun _ ↦ 1)]
  simp_rw [mul_one, Q.sum_arrivalRate, sum_servicePrefix_mu_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- At the empty state `[]`, `exitRate (qRate Q) [] = Q.lam`. -/
theorem exitRate_qRate_nil {K : ℕ} (Q : MultiServerFCFS K) :
    exitRate (qRate Q) [] = Q.lam := by
  rw [exitRate_qRate_eq]
  simp

/-- `qRate Q` is uniformizable at clock rate `Q.unifRate`. -/
theorem isUniformizableRate_qRate {K : ℕ} (Q : MultiServerFCFS K) :
    IsUniformizableRate (qRate Q) Q.unifRate := by
  rw [isUniformizableRate_iff]
  refine ⟨Q.unifRate_pos, hasNonnegOffDiag_qRate Q, fun u ↦ ⟨?_, ?_⟩⟩
  · refine summable_of_ne_finset_zero (s := qTargets Q u) fun v hv ↦ ?_
    split_ifs
    · rfl
    · exact qRate_eq_zero_of_notMem_qTargets Q hv
  · rw [exitRate_qRate_eq, Q.unifRate_def]
    refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) Q.lam
    exact mul_le_mul_of_nonneg_left (inServiceCount_le_div Q u i) (Q.mu_pos i).le

/-- Positive arrival transition rate `0 < qRate Q u (u ++ [i])`. -/
theorem qRate_append_pos {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (i : Fin K) :
    0 < qRate Q u (u ++ [i]) := by
  rw [qRate_apply]
  have h1 : Q.arrivalRate i ≤
      ∑ j : Fin K, if u ++ [i] = u ++ [j] then Q.arrivalRate j else 0 := by
    have hi := Finset.single_le_sum
      (f := fun j : Fin K ↦ if u ++ [i] = u ++ [j] then Q.arrivalRate j else 0)
      (fun j _ ↦ by split_ifs <;> [exact Q.arrivalRate_nonneg j; exact le_rfl])
      (Finset.mem_univ i)
    simpa only [↓reduceIte] using hi
  have h2 : 0 ≤ ∑ k : Fin (servicePrefix Q u).length,
      if u ++ [i] = u.eraseIdx k.1 then Q.mu ((servicePrefix Q u)[k]) else 0 :=
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact (Q.mu_pos _).le; exact le_rfl]
  linarith [Q.arrivalRate_pos i]

/-- Positive head departure rate `0 < qRate Q (i :: rest) rest`. -/
theorem qRate_cons_tail_pos {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (rest : List (Fin K)) :
    0 < qRate Q (i :: rest) rest := by
  have hlen : 0 < (servicePrefix Q (i :: rest)).length := by
    rw [servicePrefix_def, takeFit_cons, ite_eq_left_iff.mpr fun h ↦ absurd (Q.m_le i) h]
    simp
  let k₀ : Fin (servicePrefix Q (i :: rest)).length := ⟨0, hlen⟩
  rw [qRate_apply]
  have h1 : 0 ≤ ∑ j : Fin K, if rest = (i :: rest) ++ [j] then Q.arrivalRate j else 0 :=
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact Q.arrivalRate_nonneg j; exact le_rfl]
  have hk0 : Q.mu ((servicePrefix Q (i :: rest))[k₀]) ≤
      ∑ k : Fin (servicePrefix Q (i :: rest)).length,
        if rest = (i :: rest).eraseIdx k.1 then Q.mu ((servicePrefix Q (i :: rest))[k]) else 0 := by
    have hk := Finset.single_le_sum
      (f := fun k : Fin (servicePrefix Q (i :: rest)).length ↦
        if rest = (i :: rest).eraseIdx k.1 then Q.mu ((servicePrefix Q (i :: rest))[k]) else 0)
      (fun k _ ↦ by split_ifs <;> [exact (Q.mu_pos _).le; exact le_rfl])
      (Finset.mem_univ k₀)
    simpa only [k₀, List.eraseIdx_zero, List.tail_cons, ↓reduceIte] using hk
  linarith [Q.mu_pos ((servicePrefix Q (i :: rest))[k₀])]

/-- Irreducibility of `unifKernel (qRate Q) Q.unifRate` on `List (Fin K)` with respect to
counting measure. -/
theorem isIrreducible_unifKernel_qRate {K : ℕ} (Q : MultiServerFCFS K) :
    (unifKernel (qRate Q) Q.unifRate).IsIrreducible Measure.count := by
  have hq := isUniformizableRate_qRate Q
  have hdown (u : List (Fin K)) :
      (unifKernel (qRate Q) Q.unifRate).Reaches u [] := by
    induction u with
    | nil => exact Kernel.Reaches.refl []
    | cons a rest ih =>
      refine Kernel.Reaches.trans ?_ ih
      refine Kernel.reaches_of_pos ?_
      rw [unifKernel_apply_singleton, ENNReal.ofReal_pos,
        unifMatrix_of_ne _ _ (fun h ↦ by have := congrArg List.length h; simp at this)]
      exact div_pos (qRate_cons_tail_pos Q a rest) Q.unifRate_pos
  have hup (v : List (Fin K)) :
      (unifKernel (qRate Q) Q.unifRate).Reaches [] v := by
    induction v using List.reverseRecOn with
    | nil => exact Kernel.Reaches.refl []
    | append_singleton rest a ih =>
      refine ih.trans (Kernel.reaches_of_pos ?_)
      rw [unifKernel_apply_singleton, ENNReal.ofReal_pos,
        unifMatrix_of_ne _ _ (fun h ↦ by have := congrArg List.length h; simp at this)]
      exact div_pos (qRate_append_pos Q rest a) Q.unifRate_pos
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro u v
  exact (hdown u).trans (hup v)

/-- Aperiodicity of `unifKernel (qRate Q) Q.unifRate` (via strict exit-rate slack at `[]`). -/
theorem isAperiodic_unifKernel_qRate {K : ℕ} (Q : MultiServerFCFS K) :
    (unifKernel (qRate Q) Q.unifRate).IsAperiodic := by
  have hq := isUniformizableRate_qRate Q
  have hirr := isIrreducible_unifKernel_qRate Q
  refine isAperiodic_unifKernel_of_exists_exitRate_lt hq ⟨[], ?_⟩
  rw [exitRate_qRate_nil]
  exact Q.lam_lt_unifRate

/-! ### Stationary Queueing Probability `P_Q^(n)` and Eq. (3) -/

/-- Event that an arriving class-`j` job cannot enter service immediately at pre-arrival state `u`:
either the queue is nonempty or idle servers are strictly fewer than `m_j`. -/
def queueingEvent {K : ℕ} (Q : MultiServerFCFS K) (j : Fin K) : Set (List (Fin K)) :=
  {u | queuedList Q u ≠ [] ∨ Q.n < totalServers Q.m (servicePrefix Q u) + Q.m j}

/-- Membership characterization for `queueingEvent`. -/
@[simp]
theorem mem_queueingEvent {K : ℕ} (Q : MultiServerFCFS K) (j : Fin K) (u : List (Fin K)) :
    u ∈ queueingEvent Q j ↔
      queuedList Q u ≠ [] ∨ Q.n < totalServers Q.m (servicePrefix Q u) + Q.m j := by
  simp only [queueingEvent, Set.mem_ofPred_eq]

/-- Steady-state queueing probability `P_Q^(n)` under an invariant probability measure `π`
(by PASTA for Poisson arrivals of class probabilities `p_j`). -/
def queueingProb {K : ℕ} (Q : MultiServerFCFS K) (π : Measure (List (Fin K))) : ℝ :=
  ∑ j : Fin K, Q.p j * π.real (queueingEvent Q j)

/-- Unfolding lemma for `queueingProb`. -/
theorem queueingProb_def {K : ℕ} (Q : MultiServerFCFS K) (π : Measure (List (Fin K))) :
    queueingProb Q π = ∑ j : Fin K, Q.p j * π.real (queueingEvent Q j) := by
  simp only [queueingProb]

/-- Arrival-flux characterization of PASTA: `P_Q^(n)` equals the total stationary queueing
arrival rate divided by `λ`. -/
theorem queueingProb_eq_arrivalFlux_div_lam {K : ℕ} (Q : MultiServerFCFS K)
    (π : Measure (List (Fin K))) :
    queueingProb Q π =
      (∑ j : Fin K, Q.arrivalRate j * π.real (queueingEvent Q j)) / Q.lam := by
  rw [queueingProb_def]
  simp_rw [Q.arrivalRate_apply, mul_assoc, ← Finset.mul_sum]
  field_simp [Q.lam_pos.ne']

/-- Every queueing event is contained in `{u | n - m_max < ∑ i, m_i * X_i(u)}`. -/
theorem queueingEvent_subset_totalLoad_gt {K : ℕ} (Q : MultiServerFCFS K) (j : Fin K) :
    queueingEvent Q j ⊆
      {u : List (Fin K) |
        (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ)} := by
  intro u hu
  rw [mem_queueingEvent] at hu
  change (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ)
  have hsum_le : totalServers Q.m (servicePrefix Q u) ≤ ∑ i : Fin K, Q.m i * classCount u i := by
    have hnat : ∀ i : Fin K, inServiceCount Q u i ≤ classCount u i := fun i ↦ by
      have h := inServiceCount_add_queueCount Q u i
      omega
    have heq :
        totalServers Q.m (servicePrefix Q u) = ∑ i : Fin K, Q.m i * inServiceCount Q u i := by
      simp_rw [inServiceCount_apply, sum_mul_count_eq_totalServers]
    rw [heq]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (Q.m i) (hnat i)
  have hgt_nat : Q.n < (∑ i : Fin K, Q.m i * classCount u i) + Q.mMax := by
    rcases hu with hq | hidle
    · cases hql : queuedList Q u with
      | nil => exact absurd hql hq
      | cons head tl =>
        have hlt := n_lt_totalServers_servicePrefix_add_head Q hql
        have hm := Q.m_le_mMax head
        omega
    · have hm := Q.m_le_mMax j
      omega
  have hgt_real : (Q.n : ℝ) < (∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ)) +
      (Q.mMax : ℝ) := by
    exact_mod_cast hgt_nat
  linarith

/-- Eq. (3) (`model.tex`):
`P_Q^(n) ≤ P(∑ i, m_i X_i(∞) > n - m_max)`. -/
theorem queueingProb_le {K : ℕ} (Q : MultiServerFCFS K)
    (π : Measure (List (Fin K))) [IsFiniteMeasure π] :
    queueingProb Q π ≤
      π.real {u : List (Fin K) |
        (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ)} := by
  rw [queueingProb_def]
  calc
    ∑ j : Fin K, Q.p j * π.real (queueingEvent Q j)
      ≤ ∑ j : Fin K, Q.p j * π.real {u : List (Fin K) |
          (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ)} := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (measureReal_mono (queueingEvent_subset_totalLoad_gt Q j)) (Q.p_pos j).le
    _ = π.real {u : List (Fin K) |
          (Q.n : ℝ) - (Q.mMax : ℝ) < ∑ i : Fin K, (Q.m i : ℝ) * (classCount u i : ℝ)} := by
        rw [← Finset.sum_mul, Q.p_sum, one_mul]

end Papers.arxiv_2011_10521
