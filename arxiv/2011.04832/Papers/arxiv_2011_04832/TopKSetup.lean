module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govinda M. Kamath, Tavor Z. Baharav, Ilan
   Shomorony, "Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment",
   arXiv:2011.04832 (v1), https://arxiv.org/abs/2011.04832. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04832.Defs
public import Papers.arxiv_2011_04832.SpectralConfidence
public import Mathlib.Analysis.Matrix.MeasurableSpace

import Mathlib.Probability.Independence.Basic

/-!
# Adaptive Top-k Bandit Setup and Round-Independence Infrastructure (`arXiv:2011.04832v1`)

Formalization of top-`k` recovery sets (`topKSet`), non-adaptive uniform spectral estimation
(Eqs. (13)–(14)), Algorithm 2 sequential halving with clean-up, the Appendix E sample-budget
lemma (Lemma 5, `banditTopK_budget_le`), and the snap-to-binary finite-partition independence
infrastructure used in Section 4, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Section 4.1 (`adaptivity.tex:20-73`, Eqs. (13)–(14), Algorithm 2)
* Appendix E (`app_spectral.tex:334-375`, Lemma 5)
-/

public section

noncomputable section

namespace Papers.arxiv_2011_04832

open Finset MeasureTheory ProbabilityTheory Set
open scoped Real

/-! ### 1. Top-k Recovery and Non-Adaptive Uniform Spectral Estimation -/

/-- Set of the top `min k n` arms under `sortedOrder u`. -/
def topKSet {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.image fun i : Fin (min k n) ↦ sortedOrder u (Fin.castLE (min_le_right k n) i)

lemma topKSet_def {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : topKSet u k = Finset.univ.image
    fun i : Fin (min k n) ↦ sortedOrder u (Fin.castLE (min_le_right k n) i) := by
  rw [topKSet]

@[simp] lemma topKSet_card {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : (topKSet u k).card = min k n := by
  rw [topKSet_def, Finset.card_image_of_injective _
    (fun _ _ h ↦ Fin.castLE_injective _ ((sortedOrder u).injective h)), Finset.card_fin]

lemma mem_topKSet_iff {n : ℕ} (u : Fin n → ℝ) (k : ℕ) (x : Fin n) :
    x ∈ topKSet u k ↔ ((sortedOrder u).symm x).1 < k := by
  rw [topKSet_def, Finset.mem_image]
  exact ⟨by rintro ⟨i, -, rfl⟩; simpa using lt_of_lt_of_le i.2 (min_le_left k n), fun hx ↦
    ⟨⟨((sortedOrder u).symm x).1, lt_min hx ((sortedOrder u).symm x).2⟩,
      Finset.mem_univ _, (sortedOrder u).apply_symm_apply x⟩⟩

/-- If `A` has cardinality `k ≤ n` and every arm in `A` strictly beats every arm outside `A`
under `uhat`, then `topKSet uhat k = A`. -/
lemma topKSet_eq_of_strict_sep {n k : ℕ} {uhat : Fin n → ℝ} {A : Finset (Fin n)}
    (hkn : k ≤ n) (hA : A.card = k) (hsep : ∀ x ∈ A, ∀ y ∉ A, uhat y < uhat x) :
    topKSet uhat k = A := by
  by_contra hne
  have hc : (topKSet uhat k).card = A.card := by rw [topKSet_card, min_eq_left hkn, hA]
  obtain ⟨x, hxA, hxT⟩ :=
    Finset.not_subset.mp fun h ↦ hne (Finset.eq_of_subset_of_card_le h hc.le).symm
  obtain ⟨y, hyT, hyA⟩ :=
    Finset.not_subset.mp fun h ↦ hne (Finset.eq_of_subset_of_card_le h hc.ge)
  rw [mem_topKSet_iff] at hxT hyT; push Not at hxT
  exact (hsep x hxA y hyA).not_ge
    (by simpa using sortedOrder_antitone uhat (hyT.le.trans hxT : (sortedOrder uhat).symm y ≤ _))

/-- Separation between any top-`k` arm `x` and non-top-`k` arm `y` is at least `Δ_{k+1}`. -/
lemma armGap_le_sub_of_topK {n k : ℕ} {u : Fin n → ℝ} (hk0 : 0 < k) (hkn : k < n)
    {x y : Fin n} (hx : x ∈ topKSet u k) (hy : y ∉ topKSet u k) :
    armGap u k (k + 1) ≤ u x - u y := by
  rw [mem_topKSet_iff] at hx hy; push Not at hy
  have hux : u (sortedOrder u ⟨k - 1, by omega⟩) ≤ u x := by
    simpa using sortedOrder_antitone u
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt hx) : (sortedOrder u).symm x ≤ ⟨k - 1, by omega⟩)
  have huy : u y ≤ u (sortedOrder u ⟨k, hkn⟩) := by
    simpa using sortedOrder_antitone u (Fin.le_def.mpr hy : ⟨k, hkn⟩ ≤ (sortedOrder u).symm y)
  have := armGap_apply u hk0 hkn.le (Nat.succ_pos k) hkn
  simp only [show k + 1 - 1 = k from by omega] at this; linarith

/-- Every arm gap `Δ_i` lies strictly below `1` when `u` takes values in `[c, C] ⊆ (0, 1)`. -/
lemma armGap_lt_one_gen {n k i : ℕ} {c C : ℝ} {u : Fin n → ℝ} (hc0 : 0 < c)
    (hC1 : C < 1) (hu : ∀ j : Fin n, u j ∈ Set.Icc c C) (hk0 : 1 ≤ k) (hkn : k ≤ n)
    (hi0 : 1 ≤ i) (hin : i ≤ n) : armGap u k i < 1 := by
  rw [armGap_apply u hk0 hkn hi0 hin]
  linarith [(hu (sortedOrder u ⟨k - 1, by omega⟩)).2, (hu (sortedOrder u ⟨i - 1, by omega⟩)).1]

/-- If every coordinate estimate `uhat i` lies strictly within `Δ_{k+1} / 2` of `u i`, then
`topKSet uhat k = topKSet u k`. -/
theorem topKSet_eq_of_linf_lt {n k : ℕ} {u uhat : Fin n → ℝ} (hk0 : 0 < k) (hkn : k < n)
    (hlinf : ∀ i : Fin n, |uhat i - u i| < armGap u k (k + 1) / 2) :
    topKSet uhat k = topKSet u k := by
  refine topKSet_eq_of_strict_sep hkn.le (by rw [topKSet_card, min_eq_left hkn.le])
    fun x hx y hy ↦ ?_
  have := armGap_le_sub_of_topK hk0 hkn hx hy
  have := abs_sub_lt_iff.mp (hlinf x); have := abs_sub_lt_iff.mp (hlinf y); linarith

/-- Non-adaptive uniform top-`k` failure probability (`eq:nonadaptiveprob`,
`adaptivity.tex:31-36`) with `m = T / n` samples per read. -/
theorem nonadaptive_topK_failure_prob {n m k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (hX : IsBoundedRankOneModel n m μ c C u v X)
    (hn : 2 ≤ n) (hk0 : 1 ≤ k) (hkn : k < n) (hgap : 0 < armGap u k (k + 1))
    (hm0 : 1 ≤ m) (hmn : m ≤ n) :
    μ.real {ω | topKSet (spectralEstimate ‖WithLp.toLp 2 v‖ (X ω)) k ≠ topKSet u k} ≤
      3 * (n : ℝ) ^ 2 * Real.exp (-(constC1 c / 4) * armGap u k (k + 1) ^ 2 * m) := by
  have : IsProbabilityMeasure μ := hX.isRankOne.isProbabilityMeasure
  let ε : ℝ := armGap u k (k + 1) / 2
  have hε1 : ε < 1 := by
    have := armGap_lt_one_gen hX.c_pos hX.C_lt_one hX.u_mem hk0 hkn.le (by omega) hkn
    dsimp [ε]; linarith
  have hsub : {ω | topKSet (spectralEstimate ‖WithLp.toLp 2 v‖ (X ω)) k ≠ topKSet u k} ⊆
      ⋃ i : Fin n, {ω | ε ≤ |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} := fun ω hω ↦ by
    by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    exact hω (topKSet_eq_of_linf_lt hk0 hkn hnot)
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦
      final_confidence_le hX hn hm0 hmn (by positivity) hε1 i))).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [ε]; ring_nf)

/-- Exponential inversion helper: if `Real.log (a / δ) ≤ L` with `0 < a, δ`, then
`Real.exp (-L) ≤ δ / a`. -/
lemma exp_neg_le_div_of_log_le {a L δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (h : Real.log (a / δ) ≤ L) : Real.exp (-L) ≤ δ / a :=
  (Real.exp_le_exp.mpr (neg_le_neg h)).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (div_pos ha hδ), inv_div])

/-- Non-adaptive top-`k` sample complexity (`eq:nonadaptiveT`, `adaptivity.tex:37-41`). -/
theorem nonadaptive_topK_sample_complexity {n m k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C δ : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (hX : IsBoundedRankOneModel n m μ c C u v X)
    (hn : 2 ≤ n) (hk0 : 1 ≤ k) (hkn : k < n) (hgap : 0 < armGap u k (k + 1))
    (hm0 : 1 ≤ m) (hmn : m ≤ n) (hδ : 0 < δ)
    (hm_bd : 4 * Real.log (3 * (n : ℝ) ^ 2 / δ) /
      (constC1 c * armGap u k (k + 1) ^ 2) ≤ m) :
    μ.real {ω | topKSet (spectralEstimate ‖WithLp.toLp 2 v‖ (X ω)) k ≠ topKSet u k} ≤ δ := by
  have hC1 := constC1_pos hX.c_pos; have hn_pos : (0 : ℝ) < 3 * (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)] at hm_bd
  have hexp' : Real.exp (-(constC1 c / 4) * armGap u k (k + 1) ^ 2 * m) ≤ δ / (3 * (n : ℝ) ^ 2) :=
    (show -(constC1 c / 4) * armGap u k (k + 1) ^ 2 * m =
      -((constC1 c / 4) * armGap u k (k + 1) ^ 2 * m) from by ring) ▸
      exp_neg_le_div_of_log_le hn_pos hδ (by linarith)
  exact (nonadaptive_topK_failure_prob hX hn hk0 hkn hgap hm0 hmn).trans
    ((mul_le_mul_of_nonneg_left hexp' hn_pos.le).trans_eq (by field_simp [hn_pos.ne']))

/-! ### 2. Algorithm 2 (`alg:bandit_topk`): Parameters, Execution, and Budget -/

/-- Number of elimination rounds `R = ⌈log₂(n / √T)⌉` in Algorithm 2 (`adaptivity.tex:58`). -/
def banditRounds (n T : ℕ) : ℕ := Nat.ceil (Real.log ((n : ℝ) / Real.sqrt T) / Real.log 2)

lemma banditRounds_def (n T : ℕ) :
    banditRounds n T = Nat.ceil (Real.log ((n : ℝ) / Real.sqrt T) / Real.log 2) := by
  rw [banditRounds]

/-- Active candidate set size `|S_r|` after `r` halving rounds (`adaptivity.tex:65`). -/
def banditActiveSize (n : ℕ) : ℕ → ℕ
  | 0 => n
  | r + 1 => (banditActiveSize n r + 1) / 2

@[simp] lemma banditActiveSize_zero (n : ℕ) : banditActiveSize n 0 = n := by rw [banditActiveSize]

@[simp] lemma banditActiveSize_succ (n r : ℕ) :
    banditActiveSize n (r + 1) = (banditActiveSize n r + 1) / 2 := by rw [banditActiveSize]

lemma banditActiveSize_eq {n : ℕ} (hn : 1 ≤ n) :
    ∀ r : ℕ, banditActiveSize n r = (n - 1) / 2 ^ r + 1
  | 0 => by simp; omega
  | r + 1 => by
      rw [banditActiveSize_succ, banditActiveSize_eq hn r,
        show ((n - 1) / 2 ^ r + 1 + 1) / 2 = (n - 1) / 2 ^ r / 2 + 1 by omega,
        Nat.div_div_eq_div_mul, pow_succ]

lemma banditActiveSize_pos {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : 1 ≤ banditActiveSize n r :=
  banditActiveSize_eq hn r ▸ Nat.le_add_left 1 _

lemma banditActiveSize_succ_le (n r : ℕ) : banditActiveSize n (r + 1) ≤ banditActiveSize n r := by
  rw [banditActiveSize_succ]; omega

lemma banditActiveSize_antitone (n : ℕ) : Antitone (banditActiveSize n) :=
  antitone_nat_of_succ_le (banditActiveSize_succ_le n)

lemma banditActiveSize_le_self (n r : ℕ) : banditActiveSize n r ≤ n :=
  banditActiveSize_antitone n (Nat.zero_le r)

/-- Real-valued upper and lower bounds `n / 2^r ≤ |S_r| ≤ n / 2^r + 1`. -/
lemma banditActiveSize_real_bounds {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (n : ℝ) / 2 ^ r ≤ (banditActiveSize n r : ℝ) ∧
      (banditActiveSize n r : ℝ) ≤ (n : ℝ) / 2 ^ r + 1 := by
  rw [banditActiveSize_eq hn r]; have h2p : (0 : ℝ) < 2 ^ r := by positivity
  have := Nat.div_add_mod (n - 1) (2 ^ r); have := Nat.mod_lt (n - 1) (by positivity : 0 < 2 ^ r)
  have hdiv : (((n - 1) / 2 ^ r : ℕ) : ℝ) ≤ (n : ℝ) / 2 ^ r := (le_div_iff₀ h2p).mpr
    (by exact_mod_cast (Nat.div_mul_le_self (n - 1) (2 ^ r)).trans (by omega))
  exact ⟨(div_le_iff₀ h2p).mpr (by exact_mod_cast (by nlinarith [Nat.sub_add_cancel hn] :
    n ≤ ((n - 1) / 2 ^ r + 1) * 2 ^ r)), by push_cast; linarith⟩

private lemma two_pow_lt_of_lt_log_div {x : ℝ} (hx : 0 < x) {r : ℕ}
    (hr : (r : ℝ) < Real.log x / Real.log 2) : (2 : ℝ) ^ r < x := by
  rw [lt_div_iff₀ (Real.log_pos one_lt_two)] at hr
  rw [← Real.exp_log hx, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]
  exact Real.exp_lt_exp.mpr (by linarith)

lemma banditActiveSize_lt_sqrt_bounds {n T : ℕ} (hn : 1 ≤ n) (hT0 : 1 ≤ T)
    (hT : (T : ℝ) ≤ (n : ℝ) ^ 2) :
    Real.sqrt T / 2 ≤ (banditActiveSize n (banditRounds n T) : ℝ) ∧
      (banditActiveSize n (banditRounds n T) : ℝ) ≤ 2 * Real.sqrt T := by
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by positivity)
  have hpow_ge : (n : ℝ) / Real.sqrt T ≤ (2 : ℝ) ^ banditRounds n T := by
    have hceil : Real.log ((n : ℝ) / Real.sqrt T) / Real.log 2 ≤ banditRounds n T := by
      rw [banditRounds_def]; exact Nat.le_ceil _
    rw [div_le_iff₀ (Real.log_pos one_lt_two)] at hceil
    rw [← Real.exp_log (div_pos (by positivity) hsqrt_pos), ← Real.rpow_natCast,
      Real.rpow_def_of_pos zero_lt_two]
    exact Real.exp_le_exp.mpr (by linarith)
  have hn_div_le : (n : ℝ) / 2 ^ banditRounds n T ≤ Real.sqrt T :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ banditRounds n T)).mpr
      (by rw [div_le_iff₀ hsqrt_pos] at hpow_ge; linarith)
  obtain ⟨hlb, hub⟩ := banditActiveSize_real_bounds hn (banditRounds n T)
  refine ⟨?_, hub.trans (by linarith [Real.one_le_sqrt.mpr (by exact_mod_cast hT0 : (1 : ℝ) ≤ T)])⟩
  by_cases hR0 : banditRounds n T = 0
  · simp [hR0]; linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hT⟩]
  have hpow_lt := two_pow_lt_of_lt_log_div (x := (n : ℝ) / Real.sqrt T)
    (r := banditRounds n T - 1) (div_pos (by positivity) hsqrt_pos) (by_contra fun hle ↦ by
      have : banditRounds n T ≤ banditRounds n T - 1 := by
        rw [banditRounds_def]; exact Nat.ceil_le.mpr (not_lt.mp hle)
      omega)
  have h2R : (2 : ℝ) ^ banditRounds n T = 2 * (2 : ℝ) ^ (banditRounds n T - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hR0)]
  rw [lt_div_iff₀ hsqrt_pos] at hpow_lt
  exact ((div_lt_div_iff₀ zero_lt_two (by positivity)).mpr
    (by rw [h2R]; linarith) : Real.sqrt T / 2 < (n : ℝ) / 2 ^ banditRounds n T).le.trans hlb

lemma sqrt_lt_banditActiveSize_of_lt {n T r : ℕ} (hn : 1 ≤ n) (hT0 : 1 ≤ T)
    (hr : r < banditRounds n T) : Real.sqrt T < (banditActiveSize n r : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by positivity)
  have hpow_lt := two_pow_lt_of_lt_log_div (x := (n : ℝ) / Real.sqrt T) (r := r)
    (div_pos (by positivity) hsqrt_pos) (by_contra fun hle ↦ by
      have hceil : banditRounds n T ≤ r := by
        rw [banditRounds_def]; exact Nat.ceil_le.mpr (not_lt.mp hle)
      exact hceil.not_gt hr)
  rw [lt_div_iff₀ hsqrt_pos] at hpow_lt
  exact ((lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ r)).mpr (by linarith)).trans_le
    (banditActiveSize_real_bounds hn r).1

/-- Per-arm samples in round `r` of Algorithm 2 (`adaptivity.tex:60`). -/
def banditRoundPulls (n T r : ℕ) : ℕ := T / (2 * banditActiveSize n r * banditRounds n T)

lemma banditRoundPulls_def (n T r : ℕ) :
    banditRoundPulls n T r = T / (2 * banditActiveSize n r * banditRounds n T) := by
  rw [banditRoundPulls]

/-- Per-arm samples in the clean-up stage of Algorithm 2 (`app_spectral.tex:454`). -/
def banditCleanupPulls (n T : ℕ) : ℕ := T / (2 * banditActiveSize n (banditRounds n T))

lemma banditCleanupPulls_def (n T : ℕ) :
    banditCleanupPulls n T = T / (2 * banditActiveSize n (banditRounds n T)) := by
  rw [banditCleanupPulls]

/-- Pull count indexed by `Option (Fin R)`: `some r` for round `r`, `none` for clean-up. -/
abbrev banditPullCount (n T : ℕ) : Option (Fin (banditRounds n T)) → ℕ
  | some r => banditRoundPulls n T r.1
  | none => banditCleanupPulls n T

/-- Unified `Option (Fin R)`-indexed observation family combining round matrices and clean-up. -/
def banditRoundFamily {n T : ℕ} {Ω : Type*}
    (X_round : (r : Fin (banditRounds n T)) → Ω →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ)
    (X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ) :
    (q : Option (Fin (banditRounds n T))) → Ω → Matrix (Fin n) (Fin (banditPullCount n T q)) ℝ
  | some r => X_round r
  | none => X_clean

lemma banditRoundFamily_def {n T : ℕ} {Ω : Type*}
    (X_round : (r : Fin (banditRounds n T)) → Ω →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ)
    (X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ)
    (q : Option (Fin (banditRounds n T))) :
    banditRoundFamily X_round X_clean q = match q with
      | some r => X_round r
      | none => X_clean := by
  cases q <;> rw [banditRoundFamily]

@[simp] lemma banditRoundFamily_some {n T : ℕ} {Ω : Type*}
    (X_round : (r : Fin (banditRounds n T)) → Ω →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ)
    (X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ)
    (r : Fin (banditRounds n T)) :
    banditRoundFamily X_round X_clean (some r) = X_round r := by
  rw [banditRoundFamily]

@[simp] lemma banditRoundFamily_none {n T : ℕ} {Ω : Type*}
    (X_round : (r : Fin (banditRounds n T)) → Ω →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ)
    (X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ) :
    banditRoundFamily X_round X_clean none = X_clean := by
  rw [banditRoundFamily]

/-- Submatrix of `M` keeping the `s` rows indexed by `S : Finset (Fin n)` in sorted order. -/
def topKSubmatrixRows {n m s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (M : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin s) (Fin m) ℝ :=
  Matrix.of fun i j ↦ M (S.orderEmbOfFin hS i) j

lemma topKSubmatrixRows_def {n m s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (M : Matrix (Fin n) (Fin m) ℝ) :
    topKSubmatrixRows S hS M = Matrix.of fun i j ↦ M (S.orderEmbOfFin hS i) j := by
  rw [topKSubmatrixRows]

@[simp] lemma topKSubmatrixRows_apply {n m s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (M : Matrix (Fin n) (Fin m) ℝ) (i : Fin s) (j : Fin m) :
    topKSubmatrixRows S hS M i j = M (S.orderEmbOfFin hS i) j := by
  rw [topKSubmatrixRows_def]; rfl

/-- One elimination step of Algorithm 2 (`adaptivity.tex:62-65`) on active set `S`. -/
def adaptiveTopKStep {n T R : ℕ} (r : Fin R) (v_r : Fin (banditRoundPulls n T r.1) → ℝ)
    (X_r : Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  if hS : S.card = banditActiveSize n r.1 then
    let uhat := spectralEstimate ‖WithLp.toLp 2 v_r‖ (topKSubmatrixRows S hS X_r)
    (topKSet uhat (banditActiveSize n (r.1 + 1))).image (S.orderEmbOfFin hS)
  else S

lemma adaptiveTopKStep_def {n T R : ℕ} (r : Fin R) (v_r : Fin (banditRoundPulls n T r.1) → ℝ)
    (X_r : Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ) (S : Finset (Fin n)) :
    adaptiveTopKStep r v_r X_r S =
      if hS : S.card = banditActiveSize n r.1 then
        let uhat := spectralEstimate ‖WithLp.toLp 2 v_r‖ (topKSubmatrixRows S hS X_r)
        (topKSet uhat (banditActiveSize n (r.1 + 1))).image (S.orderEmbOfFin hS)
      else S := by
  rw [adaptiveTopKStep]

lemma adaptiveTopKStep_card {n T R : ℕ} (r : Fin R) (v_r : Fin (banditRoundPulls n T r.1) → ℝ)
    (X_r : Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ)
    {S : Finset (Fin n)} (hS : S.card = banditActiveSize n r.1) :
    (adaptiveTopKStep r v_r X_r S).card = banditActiveSize n (r.1 + 1) := by
  rw [adaptiveTopKStep_def]; split_ifs
  rw [Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective,
    topKSet_card, min_eq_left (banditActiveSize_succ_le n r.1)]

lemma adaptiveTopKStep_subset {n T R : ℕ} (r : Fin R) (v_r : Fin (banditRoundPulls n T r.1) → ℝ)
    (X_r : Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ) (S : Finset (Fin n)) :
    adaptiveTopKStep r v_r X_r S ⊆ S := by
  rw [adaptiveTopKStep_def]; split_ifs with hS
  · rintro _ hx; rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
    exact Finset.orderEmbOfFin_mem S hS a
  · exact Finset.Subset.rfl

/-- Sequential active candidate set `S_r` produced after `r` rounds of Algorithm 2. -/
def adaptiveTopKRun {n T : ℕ}
    (v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ)
    (X_round : (r : Fin (banditRounds n T)) →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ) : ℕ → Finset (Fin n)
  | 0 => Finset.univ
  | r + 1 =>
    if hr : r < banditRounds n T then
      adaptiveTopKStep ⟨r, hr⟩ (v_round ⟨r, hr⟩) (X_round ⟨r, hr⟩)
        (adaptiveTopKRun v_round X_round r)
    else adaptiveTopKRun v_round X_round r

@[simp] lemma adaptiveTopKRun_zero {n T : ℕ}
    (v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ)
    (X_round : (r : Fin (banditRounds n T)) →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ) :
    adaptiveTopKRun v_round X_round 0 = Finset.univ := by
  rw [adaptiveTopKRun]

lemma adaptiveTopKRun_succ {n T : ℕ}
    (v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ)
    (X_round : (r : Fin (banditRounds n T)) →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ) (r : ℕ) :
    adaptiveTopKRun v_round X_round (r + 1) =
      if hr : r < banditRounds n T then
        adaptiveTopKStep ⟨r, hr⟩ (v_round ⟨r, hr⟩) (X_round ⟨r, hr⟩)
          (adaptiveTopKRun v_round X_round r)
      else adaptiveTopKRun v_round X_round r := by
  rw [adaptiveTopKRun]

lemma adaptiveTopKRun_card {n T : ℕ}
    (v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ)
    (X_round : (r : Fin (banditRounds n T)) →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ) :
    ∀ r ≤ banditRounds n T, (adaptiveTopKRun v_round X_round r).card = banditActiveSize n r
  | 0, _ => by simp
  | r + 1, hr => by
      have hr' := Nat.lt_of_succ_le hr; rw [adaptiveTopKRun_succ]; split_ifs
      exact adaptiveTopKStep_card ⟨r, hr'⟩ _ _ (adaptiveTopKRun_card v_round X_round r hr'.le)

lemma adaptiveTopKRun_succ_subset {n T : ℕ}
    (v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ)
    (X_round : (r : Fin (banditRounds n T)) →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ) (r : ℕ) :
    adaptiveTopKRun v_round X_round (r + 1) ⊆ adaptiveTopKRun v_round X_round r := by
  rw [adaptiveTopKRun_succ]; split_ifs
  · exact adaptiveTopKStep_subset _ _ _ _
  · exact Finset.Subset.rfl

lemma adaptiveTopKRun_antitone {n T : ℕ}
    (v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ)
    (X_round : (r : Fin (banditRounds n T)) →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ) :
    Antitone (adaptiveTopKRun v_round X_round) :=
  antitone_nat_of_succ_le (adaptiveTopKRun_succ_subset v_round X_round)

/-- Final top-`k` output returned by Algorithm 2 (`adaptivity.tex:67-68`). -/
def adaptiveTopKOut {n T : ℕ} (k : ℕ)
    (v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ)
    (v_clean : Fin (banditCleanupPulls n T) → ℝ)
    (X_round : (r : Fin (banditRounds n T)) →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ)
    (X_clean : Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ) : Finset (Fin n) :=
  let S_R := adaptiveTopKRun v_round X_round (banditRounds n T)
  if hS : S_R.card = banditActiveSize n (banditRounds n T) then
    let uhat := spectralEstimate ‖WithLp.toLp 2 v_clean‖ (topKSubmatrixRows S_R hS X_clean)
    (topKSet uhat k).image (S_R.orderEmbOfFin hS)
  else ∅

lemma adaptiveTopKOut_def {n T : ℕ} (k : ℕ)
    (v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ)
    (v_clean : Fin (banditCleanupPulls n T) → ℝ)
    (X_round : (r : Fin (banditRounds n T)) →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ)
    (X_clean : Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ) :
    adaptiveTopKOut k v_round v_clean X_round X_clean =
      let S_R := adaptiveTopKRun v_round X_round (banditRounds n T)
      if hS : S_R.card = banditActiveSize n (banditRounds n T) then
        let uhat := spectralEstimate ‖WithLp.toLp 2 v_clean‖ (topKSubmatrixRows S_R hS X_clean)
        (topKSet uhat k).image (S_R.orderEmbOfFin hS)
      else ∅ := by
  rw [adaptiveTopKOut]

/-- Appendix E Budget Lemma (Lemma 5, `app_spectral.tex:343-360`): total sample queries across all
`R` elimination rounds and the clean-up stage never exceed `T`. -/
theorem banditTopK_budget_le (n T : ℕ) :
    ∑ r ∈ Finset.range (banditRounds n T), banditActiveSize n r * banditRoundPulls n T r +
      banditActiveSize n (banditRounds n T) * banditCleanupPulls n T ≤ T := by
  set R := banditRounds n T
  have hdiv a b (hb : 0 < b) : a * (T / (2 * a * b)) ≤ T / (2 * b) := by
    by_cases ha : a = 0; · simp [ha]
    · exact (Nat.le_div_iff_mul_le (by positivity)).mpr
        ((Nat.mul_div_le T (2 * a * b)).trans_eq' (by ring))
  have hclean : banditActiveSize n R * banditCleanupPulls n T ≤ T / 2 := by
    simpa [banditCleanupPulls_def] using hdiv (banditActiveSize n R) 1 Nat.zero_lt_one
  have hrounds : ∑ r ∈ Finset.range R, banditActiveSize n r * banditRoundPulls n T r ≤ T / 2 := by
    by_cases hR0 : R = 0; · simp [hR0]
    · refine (Finset.sum_le_sum fun r _ ↦ hdiv _ R (Nat.pos_of_ne_zero hR0)).trans ?_
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.le_div_iff_mul_le zero_lt_two]
      exact (Nat.mul_div_le T (2 * R)).trans_eq' (by ring)
  omega

/-! ### 3. Measurability, Snap-to-Binary Equivalence, and Round Independence -/

/-- Entrywise indicator `Bool` matrix encoding where `M i j = 1`. -/
def topKBoolMat {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (p : Fin r × Fin c) : Bool :=
  if M p.1 p.2 = 1 then true else false

lemma topKBoolMat_def {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (p : Fin r × Fin c) :
    topKBoolMat M p = if M p.1 p.2 = 1 then true else false := by
  rw [topKBoolMat]

/-- Real `{0, 1}` matrix reconstructed from a `Bool` entry table. -/
def topKMatOfBool {r c : ℕ} (B : Fin r × Fin c → Bool) : Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun i j ↦ if B (i, j) then 1 else 0

lemma topKMatOfBool_def {r c : ℕ} (B : Fin r × Fin c → Bool) :
    topKMatOfBool B = Matrix.of fun i j ↦ if B (i, j) then 1 else 0 := by
  rw [topKMatOfBool]

/-- Reconstructing a real matrix from `topKBoolMat M` equals `snap01 M`. -/
lemma topKMatOfBool_topKBoolMat {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    topKMatOfBool (topKBoolMat M) = snap01 M := by
  ext i j; simp [topKMatOfBool_def, topKBoolMat_def, snap01_apply]

/-- `topKBoolMat` is measurable from `Matrix (Fin r) (Fin c) ℝ` to discrete `Bool` grids. -/
lemma measurable_topKBoolMat {r c : ℕ} : Measurable (topKBoolMat (r := r) (c := c)) :=
  measurable_pi_iff.mpr fun p ↦ .ite ((Matrix.measurable_apply (i := p.1) (j := p.2))
    (measurableSet_singleton 1)) measurable_const measurable_const

/-- Finset of `Option (Fin R)` indices strictly preceding round `r₀`. -/
def roundPriorDomain (R r₀ : ℕ) : Finset (Option (Fin R)) :=
  (Finset.univ.filter fun r : Fin R ↦ r.1 < r₀).image some

lemma roundPriorDomain_def (R r₀ : ℕ) :
    roundPriorDomain R r₀ = (Finset.univ.filter fun r : Fin R ↦ r.1 < r₀).image some := by
  rw [roundPriorDomain]

/-- Prior round indices up to `r₀` are disjoint from `{some r₀}`. -/
lemma disjoint_roundPriorDomain_some (R : ℕ) (r₀ : Fin R) :
    Disjoint (roundPriorDomain R r₀.1) {some r₀} := Finset.disjoint_singleton_right.mpr fun h ↦ by
  rw [roundPriorDomain_def] at h
  rcases Finset.mem_image.mp h with ⟨_, hr, h'⟩; cases Option.some.inj h'
  exact (Finset.mem_filter.mp hr).2.ne rfl

/-- Prior round indices are always disjoint from the clean-up index `{none}`. -/
lemma disjoint_roundPriorDomain_none (R r₀ : ℕ) :
    Disjoint (roundPriorDomain R r₀) {none} := Finset.disjoint_singleton_right.mpr fun h ↦ by
  rw [roundPriorDomain_def] at h
  rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h'

private lemma adaptiveTopKRun_congr_prior {n T : ℕ}
    (v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ)
    (X₁ X₂ : (r : Fin (banditRounds n T)) →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ) :
    ∀ r₀ : ℕ, (∀ r : Fin (banditRounds n T), r.1 < r₀ → X₁ r = X₂ r) →
      adaptiveTopKRun v_round X₁ r₀ = adaptiveTopKRun v_round X₂ r₀
  | 0, _ => rfl
  | r + 1, h => by
      have ih := adaptiveTopKRun_congr_prior v_round X₁ X₂ r fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
      simp only [adaptiveTopKRun_succ]; split_ifs with hr
      · rw [h ⟨r, hr⟩ (Nat.lt_succ_self r), ih]
      · exact ih

/-- Restricting a bounded rank-one Bernoulli model to the `s` rows in `S` preserves the model
with restricted mean vector `fun i ↦ u (S.orderEmbOfFin hS i)`. -/
lemma topKSubmatrixRows_isBoundedRankOneModel {n m s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (hX : IsBoundedRankOneModel n m μ c C u v X)
    (S : Finset (Fin n)) (hS : S.card = s) :
    IsBoundedRankOneModel s m μ c C (fun i ↦ u (S.orderEmbOfFin hS i)) v
      (fun ω ↦ topKSubmatrixRows S hS (X ω)) := by
  rw [isBoundedRankOneModel_def, isRankOneBernoulliModel_def]; have h1 := hX.isRankOne
  exact ⟨hX.c_pos, hX.c_lt_C, hX.C_lt_one, fun _ ↦ hX.u_mem _, hX.v_mem, h1.isProbabilityMeasure,
    fun i j ↦ by simpa [topKSubmatrixRows_apply] using h1.measurable_entry (S.orderEmbOfFin hS i) j,
    h1.iIndepFun.precomp (g := fun p : Fin s × Fin m ↦ (S.orderEmbOfFin hS p.1, p.2))
      fun _ _ h ↦ Prod.ext ((S.orderEmbOfFin hS).injective (Prod.ext_iff.mp h).1)
        (Prod.ext_iff.mp h).2,
    fun i j ↦ by simpa [topKSubmatrixRows_apply] using h1.hasLaw_entry (S.orderEmbOfFin hS i) j⟩

/-- Applying `snap01` entrywise preserves `IsBoundedRankOneModel`. -/
lemma isBoundedRankOneModel_snap01 {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (hX : IsBoundedRankOneModel n m μ c C u v X) :
    IsBoundedRankOneModel n m μ c C u v (fun ω ↦ snap01 (X ω)) := by
  rw [isBoundedRankOneModel_def, isRankOneBernoulliModel_def]; have h1 := hX.isRankOne
  exact ⟨hX.c_pos, hX.c_lt_C, hX.C_lt_one, hX.u_mem, hX.v_mem, h1.isProbabilityMeasure,
    fun i j ↦ by
      simp only [snap01_apply]
      exact .ite ((h1.measurable_entry i j) (measurableSet_singleton 1))
        measurable_const measurable_const,
    h1.iIndepFun.congr fun p ↦ (ae_eq_snap01 h1).mono fun ω hω ↦ by dsimp only; rw [← hω],
    fun i j ↦ ⟨(h1.hasLaw_entry i j).1, (h1.hasLaw_entry i j).2.congr
      ((ae_eq_snap01 h1).mono fun ω hω ↦ by dsimp only; rw [← hω])⟩⟩

/-- Finite-partition independence bound: if event `E` is almost surely implied by `S_{r₀} = S ∈ ℱ`
together with `P S (snap01 (obs q₀))`, and `q₀` is disjoint from rounds `< r₀`, then `μ.real E`
is bounded by the worst-case bound over `S ∈ ℱ`. -/
lemma finite_partition_indep_bound {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ}
    {v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ}
    {v_clean : Fin (banditCleanupPulls n T) → ℝ}
    {X_round : (r : Fin (banditRounds n T)) → Ω →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ}
    {X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ}
    (hX_round : ∀ j, IsBoundedRankOneModel n (banditRoundPulls n T j.1) μ c C u
      (v_round j) (X_round j))
    (hX_clean : IsBoundedRankOneModel n (banditCleanupPulls n T) μ c C u v_clean X_clean)
    (hIndep : iIndepFun (banditRoundFamily X_round X_clean) μ)
    (r₀ : ℕ) (q₀ : Option (Fin (banditRounds n T)))
    (hdisj : Disjoint (roundPriorDomain (banditRounds n T) r₀) {q₀})
    (ℱ : Finset (Finset (Fin n))) (E : Set Ω)
    (P : Finset (Fin n) → Matrix (Fin n) (Fin (banditPullCount n T q₀)) ℝ → Prop)
    (hE_ae : ∀ᵐ ω ∂μ, ω ∈ E → ∃ S ∈ ℱ,
      adaptiveTopKRun v_round (fun j ↦ snap01 (X_round j ω)) r₀ = S ∧
      P S (snap01 (banditRoundFamily X_round X_clean q₀ ω)))
    {bound : ℝ} (hbound_nn : 0 ≤ bound)
    (hB : ∀ S ∈ ℱ, μ.real {ω | P S (banditRoundFamily X_round X_clean q₀ ω)} ≤ bound) :
    μ.real E ≤ bound := by
  have : IsProbabilityMeasure μ := hX_clean.isRankOne.isProbabilityMeasure
  let dom := roundPriorDomain (banditRounds n T) r₀
  let obs q ω := topKBoolMat (banditRoundFamily X_round X_clean q ω)
  have hae_q₀ : ∀ᵐ ω ∂μ, snap01 (banditRoundFamily X_round X_clean q₀ ω) =
      banditRoundFamily X_round X_clean q₀ ω := by
    cases q₀ with
    | some j => exact (ae_eq_snap01 (hX_round j).isRankOne).mono fun _ h ↦ h.symm
    | none => exact (ae_eq_snap01 hX_clean.isRankOne).mono fun _ h ↦ h.symm
  have hMeasFam q : Measurable (obs q) := measurable_topKBoolMat.comp (Measurable.of_eval_matrix _
    fun i j ↦ match q with
    | some j' => (hX_round j').isRankOne.measurable_entry i j
    | none => hX_clean.isRankOne.measurable_entry i j)
  have hIndepFin :=
    ((hIndep.comp (fun _ M ↦ topKBoolMat M) fun _ ↦ measurable_topKBoolMat).indepFun_finset dom
      {q₀} hdisj hMeasFam).comp measurable_id
      (measurable_pi_apply ⟨q₀, Finset.mem_singleton_self _⟩)
  let extB (B : (q : dom) → Fin n × Fin (banditPullCount n T q.1) → Bool)
      (q : Option (Fin (banditRounds n T))) : Fin n × Fin (banditPullCount n T q) → Bool :=
    if hq : q ∈ dom then B ⟨q, hq⟩ else fun _ ↦ false
  let E_snap S : Set Ω := {ω | adaptiveTopKRun v_round (fun j ↦ snap01 (X_round j ω)) r₀ = S}
  let B_snap S : Set Ω := {ω | P S (snap01 (banditRoundFamily X_round X_clean q₀ ω))}
  let E_dom S : Set ((q : dom) → Fin n × Fin (banditPullCount n T q.1) → Bool) :=
    {B | adaptiveTopKRun v_round (fun j ↦ topKMatOfBool (extB B (some j))) r₀ = S}
  have hE_eq S : E_snap S = (fun ω (q : dom) ↦ obs q.1 ω) ⁻¹' E_dom S := by
    ext ω; simp only [E_snap, Set.mem_preimage, E_dom, Set.mem_ofPred_eq]
    rw [adaptiveTopKRun_congr_prior v_round _ (fun j ↦ topKMatOfBool (extB (fun q ↦ obs q.1 ω)
        (some j))) r₀ fun j hj ↦ by
      dsimp only [extB]; split_ifs with hq
      · simp [obs, topKMatOfBool_topKBoolMat]
      · exact absurd (by
          dsimp only [dom]; rw [roundPriorDomain_def]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩) hq]
  have hB_eq S : B_snap S = obs q₀ ⁻¹' {B | P S (topKMatOfBool B)} := by
    ext ω; simp [B_snap, obs, topKMatOfBool_topKBoolMat]
  have hE_meas S : MeasurableSet (E_snap S) :=
    hE_eq S ▸ (measurable_pi_iff.mpr fun q ↦ hMeasFam q.1) MeasurableSet.of_discrete
  have hdisj_inter :
      PairwiseDisjoint (↑ℱ : Set (Finset (Fin n))) (fun S ↦ E_snap S ∩ B_snap S) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hdisj_snap : PairwiseDisjoint (↑ℱ : Set (Finset (Fin n))) E_snap :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  calc μ.real E
      ≤ μ.real (⋃ S ∈ ℱ, E_snap S ∩ B_snap S) := ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono_ae (hE_ae.mono fun ω hω hE ↦ by
          obtain ⟨S, hS, h1, h2⟩ := hω hE; exact Set.mem_biUnion hS ⟨h1, h2⟩))
    _ = ∑ S ∈ ℱ, μ.real (E_snap S) * μ.real (B_snap S) := by
        rw [measureReal_biUnion_finset hdisj_inter fun S _ ↦
          (hE_meas S).inter (hB_eq S ▸ (hMeasFam q₀) MeasurableSet.of_discrete)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [hE_eq, hB_eq, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
        exact congrArg ENNReal.toReal (hIndepFin.measure_inter_preimage_eq_mul (E_dom S)
          {B | P S (topKMatOfBool B)} MeasurableSet.of_discrete MeasurableSet.of_discrete)
    _ ≤ ∑ S ∈ ℱ, μ.real (E_snap S) * bound := Finset.sum_le_sum fun S hS ↦
        mul_le_mul_of_nonneg_left ((measureReal_congr (hae_q₀.mono fun ω hω ↦ by
          simp [B_snap, hω])).le.trans (hB S hS)) measureReal_nonneg
    _ = μ.real (⋃ S ∈ ℱ, E_snap S) * bound := by
        rw [← Finset.sum_mul, measureReal_biUnion_finset hdisj_snap fun S _ ↦ hE_meas S]
    _ ≤ bound := (mul_le_mul_of_nonneg_right measureReal_le_one hbound_nn).trans_eq (one_mul _)

end Papers.arxiv_2011_04832
