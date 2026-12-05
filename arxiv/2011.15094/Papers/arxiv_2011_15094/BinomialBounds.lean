module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Bergamaschi, "Simulated Quantum
   Annealing is Efficient on the Spike Hamiltonian", arXiv:2011.15094,
   https://arxiv.org/abs/2011.15094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15094.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Asymptotic Binomial Point and Spike-Region Probability Bounds

This module proves exact non-asymptotic upper and lower bounds on Binomial point probabilities
and on the spike-region probability `ℙ[Bin(n, p) ∈ R]` used in both the low-moment bound
(Lemma 4.2) and the refutation of the leakage-probability claim
(Lemma 4.1) of `arXiv:2011.15094`:

- `bernProb` and `binomProb`: Bernoulli weight on `Bool` and Binomial point probability
  `C(n, k) p^k (1 - p)^(n - k)`.
- `sum_prod_bernProb_spikeRegion`: exact identity relating the i.i.d. `Bern(p)^⊗n` probability
  of `spikeRegion n η` to a finite sum of `binomProb n p k`.
- `binomProb_le_stirling`: exact non-asymptotic upper bound
  `binomProb n p k ≤ (√(2 π))⁻¹ √(n / (k (n - k)))` for all `1 ≤ k < n` and `p ∈ [0, 1]`.
- `binomProb_ge_stirling`: exact non-asymptotic lower bound via Stirling and reverse KL
  divergence for all `1 ≤ k < n` and `p ∈ (0, 1)`.
- `binomSpikeProb_le_of_window` and `binomSpikeProb_le_rpow`: upper bounds on
  `ℙ[Bin(n, p) ∈ R]`, including `< n^(η - 1/2)` for `η ∈ (0, 1)` and large `n`.
- `binomSpikeProb_ge_of_near_quarter`: lower bound `≥ (1 / 40) n^(η - 1/2)` whenever `p` is
  within `1 / (8 √n)` of `1 / 4`.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators Real Nat

/-! ### Bernoulli and Binomial Probabilities on Bitstrings -/

/-- Single-bit Bernoulli weight `p` on `true` and `1 - p` on `false`. -/
@[expose] def bernProb (p : ℝ) (b : Bool) : ℝ :=
  if b = true then p else 1 - p

/-- Value of `bernProb p` on `true`. -/
theorem bernProb_true (p : ℝ) : bernProb p true = p := rfl

/-- Value of `bernProb p` on `false`. -/
theorem bernProb_false (p : ℝ) : bernProb p false = 1 - p := rfl

/-- Binomial point probability `C(n, k) p^k (1 - p)^(n - k)`. -/
@[expose] def binomProb (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Sum of `bernProb p b` over `b : Bool` equals `1`. -/
theorem sum_bernProb (p : ℝ) : ∑ b : Bool, bernProb p b = 1 := by
  rw [Fintype.sum_bool]
  simp [bernProb]

/-- Nonnegativity of `bernProb p b` for `p ∈ [0, 1]`. -/
theorem bernProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bernProb p b := by
  cases b <;> simp [bernProb] <;> linarith

/-- Nonnegativity of `binomProb n p k` for `p ∈ [0, 1]`. -/
theorem binomProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) : 0 ≤ binomProb n p k := by
  dsimp only [binomProb]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private theorem hammingWeight_eq_card {n : ℕ} (w : Fin n → Bool) :
    hammingWeight w = (Finset.univ.filter fun j : Fin n ↦ w j = true).card := by
  have h : (hammingWeight w : ℝ) =
      ((Finset.univ.filter fun j : Fin n ↦ w j = true).card : ℝ) := by
    rw [hammingWeight_eq_sum]
    simp
  exact_mod_cast h

/-- The product of `bernProb p (w j)` over `j : Fin n` depends only on `hammingWeight w`. -/
theorem prod_bernProb_eq_pow {n : ℕ} (p : ℝ) (w : Fin n → Bool) :
    ∏ j : Fin n, bernProb p (w j) = p ^ hammingWeight w * (1 - p) ^ (n - hammingWeight w) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ w j = true
  have hS_card : S.card = hammingWeight w := (hammingWeight_eq_card w).symm
  have hSc_card : Sᶜ.card = n - hammingWeight w := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]
  rw [← Finset.prod_mul_prod_compl S (fun j : Fin n ↦ bernProb p (w j))]
  have h1 : ∏ j ∈ S, bernProb p (w j) = p ^ hammingWeight w := by
    have hcongr : ∏ j ∈ S, bernProb p (w j) = ∏ _j ∈ S, p :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [bernProb, hj]
    rw [hcongr, Finset.prod_const, hS_card]
  have h2 : ∏ j ∈ Sᶜ, bernProb p (w j) = (1 - p) ^ (n - hammingWeight w) := by
    have hcongr : ∏ j ∈ Sᶜ, bernProb p (w j) = ∏ _j ∈ Sᶜ, (1 - p) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [bernProb, hj]
    rw [hcongr, Finset.prod_const, hSc_card]
  rw [h1, h2]

/-- The number of `n`-bit strings of Hamming weight `k` equals `Nat.choose n k`. -/
theorem card_hammingWeight_eq_choose (n k : ℕ) :
    (Finset.univ.filter fun w : Fin n → Bool ↦ hammingWeight w = k).card = Nat.choose n k := by
  have hbij :
      (Finset.univ.filter fun w : Fin n → Bool ↦ hammingWeight w = k).card =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun w _ ↦ Finset.univ.filter fun j : Fin n ↦ w j = true) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (hammingWeight_eq_card w).symm.trans hw⟩
    · intro w1 _ w2 _ heq
      funext j
      have hj : (w1 j = true) ↔ (w2 j = true) := by
        have hmem := Finset.ext_iff.mp heq j
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
      cases h1 : w1 j <;> cases h2 : w2 j <;> simp_all
    · intro A hA
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hA
      refine ⟨fun j ↦ decide (j ∈ A), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfilt : (Finset.univ.filter fun j : Fin n ↦ decide (j ∈ A) = true) = A := by
          ext j; simp
        rw [hammingWeight_eq_card, hfilt, hcard]
      · ext j; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The finite set of Hamming weights belonging to `spikeRegion n η`. -/
noncomputable def spikeWeightSet (n : ℕ) (η : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun k ↦
    (n : ℝ) / 4 - (n : ℝ) ^ η / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) / 4 + (n : ℝ) ^ η / 2

/-- Membership characterization for `spikeWeightSet`. -/
theorem mem_spikeWeightSet {n k : ℕ} {η : ℝ} :
    k ∈ spikeWeightSet n η ↔
      k ≤ n ∧ (n : ℝ) / 4 - (n : ℝ) ^ η / 2 ≤ (k : ℝ) ∧
        (k : ℝ) ≤ (n : ℝ) / 4 + (n : ℝ) ^ η / 2 := by
  classical
  simp [spikeWeightSet]

/-- Probability that an i.i.d. `Bin(n, p)` variable falls in `spikeRegion n η`. -/
@[expose] noncomputable def binomSpikeProb (n : ℕ) (η p : ℝ) : ℝ :=
  ∑ k ∈ spikeWeightSet n η, binomProb n p k

/-- Exact identity relating the i.i.d. `Bern(p)^⊗n` spike-region probability to
`binomSpikeProb n η p`. -/
theorem sum_prod_bernProb_spikeRegion (n : ℕ) (η p : ℝ) [DecidablePred (· ∈ spikeRegion n η)] :
    ∑ w : Fin n → Bool,
      (if w ∈ spikeRegion n η then ∏ j : Fin n, bernProb p (w j) else 0) =
      binomSpikeProb n η p := by
  classical
  have hpart :
      ∑ w : Fin n → Bool,
        (if w ∈ spikeRegion n η then ∏ j : Fin n, bernProb p (w j) else 0) =
      ∑ k ∈ spikeWeightSet n η,
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ hammingWeight w = k),
          ∏ j : Fin n, bernProb p (w j) := by
    rw [← Finset.sum_filter]
    have hEq : Finset.univ.filter (fun w : Fin n → Bool ↦ w ∈ spikeRegion n η) =
        (spikeWeightSet n η).biUnion
          (fun k ↦ Finset.univ.filter (fun w : Fin n → Bool ↦ hammingWeight w = k)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        mem_spikeWeightSet, mem_spikeRegion_iff]
      exact ⟨fun hw ↦ ⟨hammingWeight w, ⟨hammingWeight_le w, hw⟩, rfl⟩,
        fun ⟨_, ⟨_, hk⟩, heq⟩ ↦ heq ▸ hk⟩
    rw [hEq, Finset.sum_biUnion]
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwa hwb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwa hwb
    exact hab (hwa.symm.trans hwb)
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ hammingWeight w = k),
        ∏ j : Fin n, bernProb p (w j) =
      ∑ _w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ hammingWeight w = k),
        p ^ k * (1 - p) ^ (n - k) :=
    Finset.sum_congr rfl fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [prod_bernProb_eq_pow, hw]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_hammingWeight_eq_choose]
  dsimp only [binomProb]; ring

/-- Nonnegativity of `binomSpikeProb n η p` for `p ∈ [0, 1]`. -/
theorem binomSpikeProb_nonneg {n : ℕ} {η p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomSpikeProb n η p :=
  Finset.sum_nonneg fun k _ ↦ binomProb_nonneg hp0 hp1 n k

/-- `binomSpikeProb n η p ≤ 1` for `p ∈ [0, 1]`. -/
theorem binomSpikeProb_le_one {n : ℕ} {η p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomSpikeProb n η p ≤ 1 := by
  calc binomSpikeProb n η p
      ≤ ∑ k ∈ Finset.range (n + 1), binomProb n p k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ ↦ binomProb_nonneg hp0 hp1 n k
    _ = (p + (1 - p)) ^ n := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [binomProb]; ring
    _ = 1 := by norm_num

/-! ### Exact Stirling Representation and Non-Asymptotic Point Bounds -/

private theorem binomProb_self_eq_stirling {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    binomProb n ((k : ℝ) / (n : ℝ)) k =
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
        Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have h1sub : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
  have hchoose : (Nat.choose n k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k) ! : ℝ)) := by
    have hnat : Nat.choose n k * (k ! * (n - k) !) = n ! := by
      have := Nat.choose_mul_factorial_mul_factorial hkn.le
      linarith
    have hreal : (Nat.choose n k : ℝ) * ((k ! : ℝ) * ((n - k) ! : ℝ)) = (n ! : ℝ) := by
      exact_mod_cast hnat
    rw [eq_div_iff (by positivity)]
    exact hreal
  have hfac : ∀ m : ℕ, 0 < m →
      (m ! : ℝ) = Stirling.stirlingSeq m * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) :=
    fun m hm ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      dsimp only [Stirling.stirlingSeq]
      rw [div_mul_cancel₀ _ (by positivity)]
  have hpow_n : ((n : ℝ) / Real.exp 1) ^ n =
      ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn.le]
  have hsqrt :
      Real.sqrt (2 * (n : ℝ)) / (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((n - k : ℕ) : ℝ))) =
        Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne']
  dsimp only [binomProb]
  rw [hchoose, h1sub, hfac n (by omega), hfac k (by omega), hfac (n - k) (by omega), hpow_n,
    ← hsqrt]
  have hsk : Stirling.stirlingSeq k ≠ 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (Stirling.stirlingSeq'_pos m).ne'
  have hsnk : Stirling.stirlingSeq (n - k) ≠ 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
    rw [hm]; exact (Stirling.stirlingSeq'_pos m).ne'
  rw [div_pow, div_pow, div_pow, div_pow, div_pow, div_pow]
  field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne', hsk, hsnk, (Real.exp_pos 1).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (k : ℝ))).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * ((n - k : ℕ) : ℝ))).ne']

/-- Gibbs' inequality for Binomial likelihoods: `p^k (1 - p)^(n - k)` is maximized at `p = k / n`.
-/
theorem pow_mul_one_sub_pow_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ k * (1 - p) ^ (n - k) ≤
      ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hq0 : 0 < (k : ℝ) / (n : ℝ) := div_pos hk_pos hn_pos
  have h1q0 : 0 < 1 - (k : ℝ) / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hkn
  rcases hp0.eq_or_lt with rfl | hp_pos
  · rw [zero_pow (by omega), zero_mul]; positivity
  rcases hp1.eq_or_lt with rfl | hp_lt1
  · rw [sub_self, zero_pow (by omega), mul_zero]; positivity
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  have hlog1 : Real.log (p / ((k : ℝ) / (n : ℝ))) ≤ p / ((k : ℝ) / (n : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp_pos hq0)
  have hlog2 : Real.log ((1 - p) / (1 - (k : ℝ) / (n : ℝ))) ≤
      (1 - p) / (1 - (k : ℝ) / (n : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1p_pos h1q0)
  rw [Real.log_div hp_pos.ne' hq0.ne'] at hlog1
  rw [Real.log_div h1p_pos.ne' h1q0.ne'] at hlog2
  have h1 : (k : ℝ) * (Real.log p - Real.log ((k : ℝ) / (n : ℝ))) ≤
      (k : ℝ) * (p / ((k : ℝ) / (n : ℝ)) - 1) :=
    mul_le_mul_of_nonneg_left hlog1 hk_pos.le
  have h2 : ((n - k : ℕ) : ℝ) * (Real.log (1 - p) - Real.log (1 - (k : ℝ) / (n : ℝ))) ≤
      ((n - k : ℕ) : ℝ) * ((1 - p) / (1 - (k : ℝ) / (n : ℝ)) - 1) :=
    mul_le_mul_of_nonneg_left hlog2 hnk_pos.le
  have hsum_zero :
      (k : ℝ) * (p / ((k : ℝ) / (n : ℝ)) - 1) +
        ((n - k : ℕ) : ℝ) * ((1 - p) / (1 - (k : ℝ) / (n : ℝ)) - 1) = 0 := by
    rw [Nat.cast_sub hkn.le]
    have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
      have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
      linarith
    field_simp [hn_pos.ne', hk_pos.ne', hnk_ne]
    ring
  linarith

/-- **Exact non-asymptotic Stirling upper bound** for Binomial point probabilities:
for all `1 ≤ k < n` and all `p ∈ [0, 1]`,
`binomProb n p k ≤ (√(2 π))⁻¹ * √(n / (k (n - k)))`. -/
theorem binomProb_le_stirling {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomProb n p k ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by
  have hgibbs : binomProb n p k ≤ binomProb n ((k : ℝ) / (n : ℝ)) k := by
    dsimp only [binomProb]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_mul_one_sub_pow_le hk1 hkn hp0 hp1) (Nat.cast_nonneg _)
  refine hgibbs.trans ?_
  rw [binomProb_self_eq_stirling hk1 hkn]
  have hsn_le : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq (n - k) := by
    obtain ⟨m1, hm1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨m2, hm2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
    rw [hm2, hm1]
    exact Stirling.stirlingSeq'_antitone (by omega)
  have hsk_ge : Real.sqrt Real.pi ≤ Stirling.stirlingSeq k :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hsnk_pos : 0 < Stirling.stirlingSeq (n - k) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
    rw [hm]; exact Stirling.stirlingSeq'_pos m
  have hsk_pos : 0 < Stirling.stirlingSeq k := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hm]; exact Stirling.stirlingSeq'_pos m
  have hratio :
      Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k)) ≤
        (Real.sqrt Real.pi)⁻¹ := by
    rw [div_le_iff₀ (mul_pos hsk_pos hsnk_pos)]
    have h1 : Stirling.stirlingSeq n ≤
        (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi * Stirling.stirlingSeq (n - k)) := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', one_mul]
      exact hsn_le
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsk_ge hsnk_pos.le) (by positivity))
  have hsqrt_split :
      Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) =
        (Real.sqrt 2)⁻¹ * Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by
    have h2 : (n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) =
        (2 : ℝ)⁻¹ * ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by ring
    rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_inv]
  have hpi2 : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2)⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_mul (by norm_num), mul_inv, mul_comm]
  calc (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
        Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ)))
      ≤ (Real.sqrt Real.pi)⁻¹ * Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg _)
    _ = ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2)⁻¹) *
          Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by rw [hsqrt_split]; ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by
        rw [hpi2]

/-- Reverse-KL lower bound on Binomial likelihood ratios:
`p^k (1 - p)^(n - k) ≥ (k/n)^k (1 - k/n)^(n - k) * exp(-n (k/n - p)^2 / (p (1 - p)))`. -/
theorem pow_mul_one_sub_pow_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) *
        Real.exp (-((n : ℝ) * ((k : ℝ) / (n : ℝ) - p) ^ 2 / (p * (1 - p)))) ≤
      p ^ k * (1 - p) ^ (n - k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hq0 : 0 < (k : ℝ) / (n : ℝ) := div_pos hk_pos hn_pos
  have h1q0 : 0 < 1 - (k : ℝ) / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hkn
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  have hlog1 : Real.log (((k : ℝ) / (n : ℝ)) / p) ≤ ((k : ℝ) / (n : ℝ)) / p - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  have hlog2 : Real.log ((1 - (k : ℝ) / (n : ℝ)) / (1 - p)) ≤
      (1 - (k : ℝ) / (n : ℝ)) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1q0 h1p_pos)
  rw [Real.log_div hq0.ne' hp0.ne'] at hlog1
  rw [Real.log_div h1q0.ne' h1p_pos.ne'] at hlog2
  have h1 := mul_le_mul_of_nonneg_left hlog1 hk_pos.le
  have h2 := mul_le_mul_of_nonneg_left hlog2 hnk_pos.le
  have hid :
      (k : ℝ) * (((k : ℝ) / (n : ℝ)) / p - 1) +
        ((n - k : ℕ) : ℝ) * ((1 - (k : ℝ) / (n : ℝ)) / (1 - p) - 1) =
      (n : ℝ) * ((k : ℝ) / (n : ℝ) - p) ^ 2 / (p * (1 - p)) := by
    rw [Nat.cast_sub hkn.le]
    field_simp [hn_pos.ne', hp0.ne', h1p_pos.ne']
    ring
  linarith

/-- **Exact non-asymptotic Stirling + reverse-KL lower bound** for Binomial point probabilities:
for all `1 ≤ k < n` and all `p ∈ (0, 1)`,
`binomProb n p k ≥ (2 √(2 π) / e^2) * n^(-1/2) * exp(-n (k/n - p)^2 / (p (1 - p)))`. -/
theorem binomProb_ge_stirling {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 * Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2) / Real.sqrt (n : ℝ) *
        Real.exp (-((n : ℝ) * ((k : ℝ) / (n : ℝ) - p) ^ 2 / (p * (1 - p)))) ≤
      binomProb n p k := by
  have hrev :
      binomProb n ((k : ℝ) / (n : ℝ)) k *
          Real.exp (-((n : ℝ) * ((k : ℝ) / (n : ℝ) - p) ^ 2 / (p * (1 - p)))) ≤
        binomProb n p k := by
    dsimp only [binomProb]
    have h1 := mul_le_mul_of_nonneg_left (pow_mul_one_sub_pow_ge hk1 hkn hp0 hp1)
      (Nat.cast_nonneg (Nat.choose n k))
    linarith
  refine le_trans ?_ hrev
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [binomProb_self_eq_stirling hk1 hkn]
  have hsn_ge : Real.sqrt Real.pi ≤ Stirling.stirlingSeq n :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hsk_le : Stirling.stirlingSeq k ≤ Real.exp 1 / Real.sqrt 2 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hm, ← Stirling.stirlingSeq_one]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hsnk_le : Stirling.stirlingSeq (n - k) ≤ Real.exp 1 / Real.sqrt 2 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
    rw [hm, ← Stirling.stirlingSeq_one]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hsk_pos : 0 < Stirling.stirlingSeq k := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hm]; exact Stirling.stirlingSeq'_pos m
  have hsnk_pos : 0 < Stirling.stirlingSeq (n - k) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
    rw [hm]; exact Stirling.stirlingSeq'_pos m
  have hprod_le : Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) ≤
      Real.exp 1 ^ 2 / 2 := by
    calc Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k)
        ≤ (Real.exp 1 / Real.sqrt 2) * (Real.exp 1 / Real.sqrt 2) :=
          mul_le_mul hsk_le hsnk_le hsnk_pos.le (by positivity)
      _ = Real.exp 1 ^ 2 / Real.sqrt 2 ^ 2 := by ring
      _ = Real.exp 1 ^ 2 / 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hratio_ge :
      Real.sqrt Real.pi / (Real.exp 1 ^ 2 / 2) ≤
        Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k)) := by
    calc Real.sqrt Real.pi / (Real.exp 1 ^ 2 / 2)
        ≤ Real.sqrt Real.pi / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k)) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (mul_pos hsk_pos hsnk_pos) hprod_le
      _ ≤ Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k)) :=
          div_le_div_of_nonneg_right hsn_ge (mul_pos hsk_pos hsnk_pos).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hamgm : (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    rw [Nat.cast_sub hkn.le]
    nlinarith [sq_nonneg (2 * (k : ℝ) - (n : ℝ))]
  have hsqrt_ge :
      Real.sqrt 2 / Real.sqrt (n : ℝ) ≤
        Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
    rw [← Real.sqrt_div (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    nlinarith
  have hident :
      (Real.sqrt Real.pi / (Real.exp 1 ^ 2 / 2)) * (Real.sqrt 2 / Real.sqrt (n : ℝ)) =
        (2 * Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2) / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    field_simp [(Real.exp_pos 1).ne', (Real.sqrt_pos.mpr hn_pos).ne']
  rw [← hident]
  exact mul_le_mul hratio_ge hsqrt_ge (by positivity)
    (div_nonneg (by linarith [Real.sqrt_nonneg Real.pi, hsn_ge]) (mul_pos hsk_pos hsnk_pos).le)

/-! ### Spike-Region Probability Upper and Lower Bounds -/

private theorem card_spikeWeightSet_le (n : ℕ) (η : ℝ) :
    ((spikeWeightSet n η).card : ℝ) ≤ (n : ℝ) ^ η + 1 := by
  by_cases hemp : (spikeWeightSet n η).Nonempty
  · obtain ⟨kmin, hkmin_mem, hkmin_le⟩ := Finset.exists_min_image _ id hemp
    obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := Finset.exists_max_image _ id hemp
    have hsub : spikeWeightSet n η ⊆ Finset.Icc kmin kmax := fun k hk ↦
      Finset.mem_Icc.mpr ⟨hkmin_le k hk, hkmax_ge k hk⟩
    have hcard_nat : (spikeWeightSet n η).card ≤ kmax - kmin + 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    have hmin_ge : (n : ℝ) / 4 - (n : ℝ) ^ η / 2 ≤ (kmin : ℝ) :=
      (mem_spikeWeightSet.mp hkmin_mem).2.1
    have hmax_le : (kmax : ℝ) ≤ (n : ℝ) / 4 + (n : ℝ) ^ η / 2 :=
      (mem_spikeWeightSet.mp hkmax_mem).2.2
    have hle_nat : kmin ≤ kmax := hkmin_le kmax hkmax_mem
    have hcard_r : ((spikeWeightSet n η).card : ℝ) ≤ (kmax : ℝ) - (kmin : ℝ) + 1 := by
      have h1 : ((spikeWeightSet n η).card : ℝ) ≤ ((kmax - kmin + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      rw [Nat.cast_add, Nat.cast_sub hle_nat, Nat.cast_one] at h1
      exact h1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (n : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg n) η
    linarith

/-- Non-asymptotic upper bound on `binomSpikeProb n η p`: whenever `n ≥ 200` and
`(n : ℝ) ^ η ≤ (n : ℝ) / 100`, every `p ∈ [0, 1]` satisfies
`binomSpikeProb n η p ≤ ((n : ℝ) ^ η + 1) * (93 / 100) / √n`. -/
theorem binomSpikeProb_le_of_window {n : ℕ} {η p : ℝ} (hn : 200 ≤ n)
    (hwin : (n : ℝ) ^ η ≤ (n : ℝ) / 100) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomSpikeProb n η p ≤ ((n : ℝ) ^ η + 1) * ((93 / 100 : ℝ) / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpoint : ∀ k ∈ spikeWeightSet n η,
      binomProb n p k ≤ (93 / 100 : ℝ) / Real.sqrt (n : ℝ) := by
    intro k hk
    obtain ⟨hkn_le, hlo, hhi⟩ := mem_spikeWeightSet.mp hk
    have hk_lo_r : (49 / 200 : ℝ) * (n : ℝ) ≤ (k : ℝ) := by linarith
    have hk_hi_r : (k : ℝ) ≤ (51 / 200 : ℝ) * (n : ℝ) := by linarith
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by
        have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact_mod_cast this
    have hkn : k < n := by
      have : (k : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    refine (binomProb_le_stirling hk1 hkn hp0 hp1).trans ?_
    have hprod_ge : (1849 / 10000 : ℝ) * (n : ℝ) ^ 2 ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn.le]
      have h1 : (49 / 200 : ℝ) * (n : ℝ) ≤ (k : ℝ) := hk_lo_r
      have h2 : (149 / 200 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (k : ℝ) := by linarith
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hden_ge : (2 * Real.pi) * ((k : ℝ) * ((n - k : ℕ) : ℝ)) ≥
        (1 / (93 / 100 : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
      have hnum : (1 / (93 / 100 : ℝ) ^ 2 : ℝ) ≤ 2 * 3.14 * (1849 / 10000) := by norm_num
      have h1 : 2 * 3.14 * ((1849 / 10000 : ℝ) * (n : ℝ) ^ 2) ≤
          (2 * Real.pi) * ((k : ℝ) * ((n - k : ℕ) : ℝ)) :=
        mul_le_mul (by linarith) hprod_ge (by positivity) (by positivity)
      nlinarith
    have hrew :
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) =
          Real.sqrt ((n : ℝ) / ((2 * Real.pi) * ((k : ℝ) * ((n - k : ℕ) : ℝ)))) := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hrhs : (93 / 100 : ℝ) / Real.sqrt (n : ℝ) =
        Real.sqrt ((93 / 100 : ℝ) ^ 2 / (n : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hrew, hrhs]
    refine Real.sqrt_le_sqrt ?_
    have hpos_den : 0 < (2 * Real.pi) * ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
      have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    rw [div_le_div_iff₀ hpos_den hn_pos]
    have h93 : (93 / 100 : ℝ) ^ 2 * ((1 / (93 / 100 : ℝ) ^ 2) * (n : ℝ) ^ 2) = (n : ℝ) ^ 2 := by
      ring
    have hmul := mul_le_mul_of_nonneg_left hden_ge (by norm_num : (0 : ℝ) ≤ (93 / 100 : ℝ) ^ 2)
    nlinarith
  calc binomSpikeProb n η p
      ≤ ∑ _k ∈ spikeWeightSet n η, ((93 / 100 : ℝ) / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum hpoint
    _ = ((spikeWeightSet n η).card : ℝ) * ((93 / 100 : ℝ) / Real.sqrt (n : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ η + 1) * ((93 / 100 : ℝ) / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (card_spikeWeightSet_le n η) (by positivity)

/-- For `η ∈ (0, 1)`, once `n ≥ 200`, `n^η ≤ n / 100`, and `14 ≤ n^η`, every `p ∈ [0, 1]`
satisfies `binomSpikeProb n η p ≤ (n : ℝ) ^ (η - 1 / 2)` (strict leading constant `< 1`). -/
theorem binomSpikeProb_le_rpow {n : ℕ} {η p : ℝ} (hn : 200 ≤ n)
    (hwin : (n : ℝ) ^ η ≤ (n : ℝ) / 100) (h14 : 14 ≤ (n : ℝ) ^ η)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomSpikeProb n η p ≤ (n : ℝ) ^ (η - 1 / 2) := by
  refine (binomSpikeProb_le_of_window hn hwin hp0 hp1).trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfactor : ((n : ℝ) ^ η + 1) * (93 / 100 : ℝ) ≤ (n : ℝ) ^ η := by linarith
  have hrpow : (n : ℝ) ^ η / Real.sqrt (n : ℝ) = (n : ℝ) ^ (η - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
  calc ((n : ℝ) ^ η + 1) * ((93 / 100 : ℝ) / Real.sqrt (n : ℝ))
      = (((n : ℝ) ^ η + 1) * (93 / 100 : ℝ)) / Real.sqrt (n : ℝ) := by ring
    _ ≤ (n : ℝ) ^ η / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right hfactor (Real.sqrt_nonneg _)
    _ = (n : ℝ) ^ (η - 1 / 2) := hrpow

/-- Non-asymptotic lower bound on `binomSpikeProb n η p`: whenever `n ≥ 64`, `0 ≤ η`,
`(n : ℝ) ^ η ≤ Real.sqrt n / 2`, and `|p - 1 / 4| ≤ 1 / (8 * Real.sqrt n)`,
`binomSpikeProb n η p ≥ (1 / 40) * (n : ℝ) ^ (η - 1 / 2)`. -/
theorem binomSpikeProb_ge_of_near_quarter {n : ℕ} {η p : ℝ} (hn : 64 ≤ n) (hη0 : 0 ≤ η)
    (hwin : (n : ℝ) ^ η ≤ Real.sqrt (n : ℝ) / 2)
    (hp_near : |p - 1 / 4| ≤ 1 / (8 * Real.sqrt (n : ℝ))) :
    (1 / 40 : ℝ) * (n : ℝ) ^ (η - 1 / 2) ≤ binomSpikeProb n η p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_ge8 : (8 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_num; linarith
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hp_lo : (1 / 8 : ℝ) ≤ p := by
    have h1 := (abs_le.mp hp_near).1
    have h2 : 1 / (8 * Real.sqrt (n : ℝ)) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hp_hi : p ≤ (3 / 8 : ℝ) := by
    have h1 := (abs_le.mp hp_near).2
    have h2 : 1 / (8 * Real.sqrt (n : ℝ)) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  -- Step 1: Lower bound every k ∈ spikeWeightSet n η by (1 / 20) / √n
  have hpoint : ∀ k ∈ spikeWeightSet n η,
      (1 / 20 : ℝ) / Real.sqrt (n : ℝ) ≤ binomProb n p k := by
    intro k hk
    obtain ⟨_, hlo, hhi⟩ := mem_spikeWeightSet.mp hk
    have hk_lo_r : (1 / 8 : ℝ) * (n : ℝ) ≤ (k : ℝ) := by
      have : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 8 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      linarith
    have hk_hi_r : (k : ℝ) ≤ (3 / 8 : ℝ) * (n : ℝ) := by
      have : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 8 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      linarith
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have hkn : k < n := by
      have : (k : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    refine le_trans ?_ (binomProb_ge_stirling hk1 hkn hp0 hp1)
    have hkn_dist : |(k : ℝ) / (n : ℝ) - 1 / 4| ≤ 1 / (4 * Real.sqrt (n : ℝ)) := by
      rw [abs_le]
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hn_pos]
        have hmul : (-(1 / (4 * Real.sqrt (n : ℝ))) + 1 / 4) * (n : ℝ) =
            (n : ℝ) / 4 - Real.sqrt (n : ℝ) / 4 := by
          field_simp [hsqn_pos.ne']; linarith
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
        have hmul : (1 / (4 * Real.sqrt (n : ℝ)) + 1 / 4) * (n : ℝ) =
            (n : ℝ) / 4 + Real.sqrt (n : ℝ) / 4 := by
          field_simp [hsqn_pos.ne']; linarith
        linarith
    have hkp_dist : |(k : ℝ) / (n : ℝ) - p| ≤ 3 / (8 * Real.sqrt (n : ℝ)) := by
      have htri := abs_sub_le ((k : ℝ) / (n : ℝ)) (1 / 4) p
      rw [abs_sub_comm (1 / 4) p] at htri
      have hsum : 1 / (4 * Real.sqrt (n : ℝ)) + 1 / (8 * Real.sqrt (n : ℝ)) =
          3 / (8 * Real.sqrt (n : ℝ)) := by ring
      linarith
    have hsq_le : ((k : ℝ) / (n : ℝ) - p) ^ 2 ≤ 9 / (64 * (n : ℝ)) := by
      have h1 : |(k : ℝ) / (n : ℝ) - p| ^ 2 ≤ (3 / (8 * Real.sqrt (n : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hkp_dist 2
      rw [sq_abs] at h1
      have h2 : (3 / (8 * Real.sqrt (n : ℝ))) ^ 2 = 9 / (64 * (n : ℝ)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
      rwa [h2] at h1
    have hp1p : (7 / 64 : ℝ) ≤ p * (1 - p) := by nlinarith
    have hkl_le : (n : ℝ) * ((k : ℝ) / (n : ℝ) - p) ^ 2 / (p * (1 - p)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hnum : (n : ℝ) * ((k : ℝ) / (n : ℝ) - p) ^ 2 ≤ 9 / 64 := by
        calc (n : ℝ) * ((k : ℝ) / (n : ℝ) - p) ^ 2
            ≤ (n : ℝ) * (9 / (64 * (n : ℝ))) := mul_le_mul_of_nonneg_left hsq_le hn_pos.le
          _ = 9 / 64 := by field_simp [hn_pos.ne']
      linarith
    have hexp_ge : (Real.exp 1 ^ 2)⁻¹ ≤
        Real.exp (-((n : ℝ) * ((k : ℝ) / (n : ℝ) - p) ^ 2 / (p * (1 - p)))) := by
      calc (Real.exp 1 ^ 2)⁻¹ = Real.exp (-2) := by
            rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (-((n : ℝ) * ((k : ℝ) / (n : ℝ) - p) ^ 2 / (p * (1 - p)))) :=
            Real.exp_le_exp.mpr (by linarith)
    have hconst_ge : (1 / 20 : ℝ) ≤ 2 * Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 4 := by
      have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he4_lt : Real.exp 1 ^ 4 < (2.72 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      have hsqrt_gt : (2.5 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Real.pi_gt_d2]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hnum : (2.72 : ℝ) ^ 4 < 100 := by norm_num
      nlinarith
    calc (1 / 20 : ℝ) / Real.sqrt (n : ℝ)
        ≤ (2 * Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 4) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right hconst_ge hsqn_pos.le
      _ = (2 * Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2) / Real.sqrt (n : ℝ) *
            (Real.exp 1 ^ 2)⁻¹ := by
          field_simp [(Real.exp_pos 1).ne', hsqn_pos.ne']
      _ ≤ (2 * Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2) / Real.sqrt (n : ℝ) *
            Real.exp (-((n : ℝ) * ((k : ℝ) / (n : ℝ) - p) ^ 2 / (p * (1 - p)))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  -- Step 2: Lower bound |(spikeWeightSet n η)| ≥ (n : ℝ)^η / 2
  have hcard_ge : (n : ℝ) ^ η / 2 ≤ ((spikeWeightSet n η).card : ℝ) := by
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ η := Real.one_le_rpow (by linarith) hη0
    let m : ℕ := Nat.floor ((n : ℝ) ^ η)
    have hm1 : 1 ≤ m := Nat.le_floor (by norm_num; exact hpow_ge1)
    have hm_ge_half : (n : ℝ) ^ η / 2 ≤ (m : ℝ) := by
      have hlt : (n : ℝ) ^ η < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    let a : ℝ := (n : ℝ) / 4 - (n : ℝ) ^ η / 2
    have ha_nonneg : 0 ≤ a := by
      have : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 8 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      dsimp only [a]; linarith
    let k0 : ℕ := Nat.ceil a
    have hk0_ge : a ≤ (k0 : ℝ) := Nat.le_ceil a
    have hk0_lt : (k0 : ℝ) < a + 1 := Nat.ceil_lt_add_one ha_nonneg
    have hsub : (Finset.range m).image (fun j ↦ k0 + j) ⊆ spikeWeightSet n η := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hjm : j < m := Finset.mem_range.mp hj
      have hj_le : (j : ℝ) ≤ (m : ℝ) - 1 := by
        have : j + 1 ≤ m := hjm
        have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      have hm_le : (m : ℝ) ≤ (n : ℝ) ^ η := Nat.floor_le (by positivity)
      have hhi : ((k0 + j : ℕ) : ℝ) ≤ (n : ℝ) / 4 + (n : ℝ) ^ η / 2 := by
        rw [Nat.cast_add]; dsimp only [a] at hk0_lt; linarith
      have hlo : (n : ℝ) / 4 - (n : ℝ) ^ η / 2 ≤ ((k0 + j : ℕ) : ℝ) := by
        rw [Nat.cast_add]; dsimp only [a] at hk0_ge
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hle_n : k0 + j ≤ n := by
        have : ((k0 + j : ℕ) : ℝ) ≤ (n : ℝ) := by
          have : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 8 := by
            rw [Real.sqrt_le_left (by positivity)]; nlinarith
          linarith
        exact_mod_cast this
      exact mem_spikeWeightSet.mpr ⟨hle_n, hlo, hhi⟩
    have hcard_nat : m ≤ (spikeWeightSet n η).card := by
      calc m = (Finset.range m).card := (Finset.card_range m).symm
        _ = ((Finset.range m).image (fun j ↦ k0 + j)).card :=
            (Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)).symm
        _ ≤ (spikeWeightSet n η).card := Finset.card_le_card hsub
    have hcard_r : (m : ℝ) ≤ ((spikeWeightSet n η).card : ℝ) := by exact_mod_cast hcard_nat
    exact hm_ge_half.trans hcard_r
  have hrpow : (n : ℝ) ^ η / Real.sqrt (n : ℝ) = (n : ℝ) ^ (η - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
  calc (1 / 40 : ℝ) * (n : ℝ) ^ (η - 1 / 2)
      = ((n : ℝ) ^ η / 2) * ((1 / 20 : ℝ) / Real.sqrt (n : ℝ)) := by rw [← hrpow]; ring
    _ ≤ ((spikeWeightSet n η).card : ℝ) * ((1 / 20 : ℝ) / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    _ = ∑ _k ∈ spikeWeightSet n η, ((1 / 20 : ℝ) / Real.sqrt (n : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ binomSpikeProb n η p := Finset.sum_le_sum hpoint

/-! ### Elementary Chernoff Lower-Tail Bound for `Bin(n, p)` -/

private theorem exp_neg_le_one_sub_add_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 := by
  have hsum : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hden_pos : 0 < 1 + t + t ^ 2 / 2 := by nlinarith
  have hprod : 1 ≤ (1 - t + t ^ 2) * (1 + t + t ^ 2 / 2) := by
    nlinarith [sq_nonneg t]
  calc Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    _ ≤ (1 + t + t ^ 2 / 2)⁻¹ := inv_anti₀ hden_pos hsum
    _ = 1 / (1 + t + t ^ 2 / 2) := (one_div _).symm
    _ ≤ 1 - t + t ^ 2 := (div_le_iff₀ hden_pos).mpr hprod

/-- Elementary Chernoff lower-tail bound for `Bin(n, p)`:
for `n ≥ 1`, `p ∈ [0, 1]`, and `c ≤ p * n`,
`ℙ[Bin(n, p) ≤ c] ≤ exp (-(p n - c)^2 / (4 n))`. -/
theorem binom_lower_tail_le_exp {n : ℕ} (hn : 1 ≤ n) {p c : ℝ}
    [DecidablePred fun k : ℕ ↦ (k : ℝ) ≤ c]
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : c ≤ p * (n : ℝ)) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ c), binomProb n p k ≤
      Real.exp (-((p * (n : ℝ) - c) ^ 2 / (4 * (n : ℝ)))) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let t : ℝ := (p * (n : ℝ) - c) / (2 * (n : ℝ))
  have ht : 0 ≤ t := by
    dsimp only [t]
    exact div_nonneg (sub_nonneg.mpr hc) (by positivity)
  have hterm : ∀ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ c),
      binomProb n p k ≤ Real.exp (t * (c - (k : ℝ))) * binomProb n p k := by
    intro k hk
    have hkc : (k : ℝ) ≤ c := (Finset.mem_filter.mp hk).2
    have hexp : 1 ≤ Real.exp (t * (c - (k : ℝ))) :=
      Real.one_le_exp (mul_nonneg ht (sub_nonneg.mpr hkc))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (binomProb_nonneg hp0 hp1 n k)
  have hmgf :
      ∑ k ∈ Finset.range (n + 1), Real.exp (t * (c - (k : ℝ))) * binomProb n p k =
        Real.exp (t * c) * (p * Real.exp (-t) + (1 - p)) ^ n := by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [binomProb]
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp_split :
        Real.exp (t * (c - (k : ℝ))) = Real.exp (t * c) * Real.exp ((k : ℝ) * -t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    ring
  have hbase_le : p * Real.exp (-t) + (1 - p) ≤ Real.exp (-p * t + t ^ 2) := by
    have h1 : p * Real.exp (-t) + (1 - p) ≤ 1 - p * t + t ^ 2 := by
      have he := exp_neg_le_one_sub_add_sq ht
      have hmul := mul_le_mul_of_nonneg_left he hp0
      nlinarith [sq_nonneg t]
    have h2 := Real.add_one_le_exp (-p * t + t ^ 2)
    linarith
  have hbase_nonneg : 0 ≤ p * Real.exp (-t) + (1 - p) := by
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ c), binomProb n p k
      ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ c),
          Real.exp (t * (c - (k : ℝ))) * binomProb n p k := Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range (n + 1), Real.exp (t * (c - (k : ℝ))) * binomProb n p k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (Real.exp_pos _).le (binomProb_nonneg hp0 hp1 n k)
    _ = Real.exp (t * c) * (p * Real.exp (-t) + (1 - p)) ^ n := hmgf
    _ ≤ Real.exp (t * c) * (Real.exp (-p * t + t ^ 2)) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nonneg hbase_le n) (Real.exp_pos _).le
    _ = Real.exp (t * c + (n : ℝ) * (-p * t + t ^ 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ = Real.exp (-((p * (n : ℝ) - c) ^ 2 / (4 * (n : ℝ)))) := by
        congr 1
        dsimp only [t]
        field_simp [hn_pos.ne']
        ring

/-- Exponential upper bound on `binomSpikeProb n η p` when `p * n` lies above the spike region. -/
theorem binomSpikeProb_le_exp_of_gt {n : ℕ} (hn : 1 ≤ n) {η p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (habove : (n : ℝ) / 4 + (n : ℝ) ^ η / 2 ≤ p * (n : ℝ)) :
    binomSpikeProb n η p ≤
      Real.exp (-((p * (n : ℝ) - ((n : ℝ) / 4 + (n : ℝ) ^ η / 2)) ^ 2 / (4 * (n : ℝ)))) := by
  classical
  have hsub : spikeWeightSet n η ⊆
      (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (n : ℝ) / 4 + (n : ℝ) ^ η / 2) := by
    intro k hk
    obtain ⟨hkn, _, hhi⟩ := mem_spikeWeightSet.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hhi⟩
  calc binomSpikeProb n η p
      ≤ ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ ↦ (k : ℝ) ≤ (n : ℝ) / 4 + (n : ℝ) ^ η / 2),
          binomProb n p k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ binomProb_nonneg hp0 hp1 n k
    _ ≤ Real.exp (-((p * (n : ℝ) - ((n : ℝ) / 4 + (n : ℝ) ^ η / 2)) ^ 2 / (4 * (n : ℝ)))) :=
        binom_lower_tail_le_exp hn hp0 hp1 habove

end Papers.arxiv_2011_15094
