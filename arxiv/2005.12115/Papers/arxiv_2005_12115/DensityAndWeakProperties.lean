module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zelinsky, "Must a Primitive
   Non-Deficient Number Always Have a Small Component?", arXiv:2005.12115v5,
   https://arxiv.org/abs/2005.12115. Original paper copyright (c) 2026 Joshua Zelinsky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2005_12115.Defs
public import Papers.arxiv_2005_12115.AnalyticBounds
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import PaperLib.Combinatorics.Additive.ProgressionDensity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Density Results, Density-Zero Refutation for $B$, and Infinitude of $D$

Formalization of Section 3 of Joshua Zelinsky's *Must a Primitive Non-Deficient Number Always Have
a Small Component?* (`arXiv:2005.12115v5`, `namespace Papers.arxiv_2005_12115`):
* **Natural density $1$ of $A$** (`main.tex:293`):
  - `hasAsymptoticDensity_radicalSubSet` and `hasAsymptoticDensity_setA`;
  - `tendsto_countUpTo_div_radicalSubSet` and `tendsto_countUpTo_div_setA`.
* **Positive lower density of $B$** (refuting the Section 3 remark at `main.tex:293` that $B$ has
  natural density $0$):
  - `eventually_lower_density_setB`: for sufficiently large $N$,
    $\frac{1}{100} \le \mathrm{natInitialDensity}(B, N)$;
  - `not_hasAsymptoticDensity_setB_zero` and `not_tendsto_countUpTo_div_setB_zero`.
* **Infinitude of $D$** (`main.tex:384`):
  - `exists_squarefree_mem_setD_gt`: starting from any odd prime and multiplying by consecutive
    primes until first non-deficient produces a squarefree element of $D$;
  - `infinite_setD`: the set $D$ is infinite.

## Main declarations

* `hasAsymptoticDensity_radicalSubSet`
* `hasAsymptoticDensity_setA`
* `tendsto_countUpTo_div_radicalSubSet`
* `tendsto_countUpTo_div_setA`
* `eventually_lower_density_setB`
* `not_hasAsymptoticDensity_setB_zero`
* `not_tendsto_countUpTo_div_setB_zero`
* `exists_squarefree_mem_setD_gt`
* `infinite_setD`
-/

public section

namespace Papers.arxiv_2005_12115

open Finset Filter Topology UniqueFactorizationMonoid

section DensityOfA

private lemma sum_inv_sq_Icc_succ_le {a b : ℕ} (ha : 1 ≤ a) :
    (∑ m ∈ Icc (a + 1) b, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  · have hs : ∀ k, a ≤ k →
        (∑ m ∈ Icc (a + 1) k, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (a : ℝ) - 1 / (k : ℝ) :=
      Nat.le_induction (by simp) fun k hk ih ↦ by
        rw [sum_Icc_succ_top (by omega)]
        have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hstep : 1 / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          rw [show 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by
            push_cast; field_simp [hkp.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        linarith
    exact (hs b (by omega)).trans (sub_le_self _ (by positivity))

private def exactPrimeResidues (p : ℕ) : Finset (ZMod (p ^ 2)) :=
  (Ico 1 p).image (fun k ↦ ((p * k : ℕ) : ZMod (p ^ 2)))

private lemma card_exactPrimeResidues {p : ℕ} (hp : p.Prime) :
    (exactPrimeResidues p).card = p - 1 := by
  refine (card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq ↦ ?_).trans (by simp)
  rw [coe_Ico, Set.mem_Ico] at hk₁ hk₂
  have hm := (ZMod.natCast_eq_natCast_iff (p * k₁) (p * k₂) (p ^ 2)).mp heq
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hk₁.2 hp.pos),
    Nat.mod_eq_of_lt (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hk₂.2 hp.pos)] at hm
  exact Nat.eq_of_mul_eq_mul_left hp.pos hm

private lemma mem_pf_fac_one_of_res {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hres : (n : ZMod (p ^ 2)) ∈ exactPrimeResidues p) :
    p ∈ n.primeFactors ∧ n.factorization p = 1 := by
  obtain ⟨k, hk, hcast⟩ := mem_image.mp hres; rw [mem_Ico] at hk
  have hm := (ZMod.natCast_eq_natCast_iff n (p * k) (p ^ 2)).mp hcast.symm
  have hpk : p * k % p ^ 2 = p * k :=
    Nat.mod_eq_of_lt (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hk.2 hp.pos)
  rw [Nat.ModEq, hpk] at hm; have hdm := Nat.div_add_mod n (p ^ 2); rw [hm] at hdm
  have hd : p ∣ n := ⟨p * (n / p ^ 2) + k, by rw [Nat.mul_add, ← mul_assoc, ← sq, hdm]⟩
  have hp2 : ¬ p ^ 2 ∣ n := fun h ↦ by
    have := Nat.mod_eq_zero_of_dvd h; have := Nat.mul_pos hp.pos hk.1; omega
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩, by
    have := mt (hp.pow_dvd_iff_le_factorization hn.ne').mpr hp2
    have := hp.factorization_pos_of_dvd hn.ne' hd; omega⟩

private lemma not_summable_one_div_prime_subtype :
    ¬ Summable (fun p : {p : ℕ // p.Prime} ↦ (1 : ℝ) / (p.1 : ℝ)) := fun hs ↦
  ProbabilityTheory.not_summable_one_div_prime_modEq (q := 1) (r := 0) one_ne_zero
    (Nat.coprime_one_right 0) <| (⟨fun p ↦ ⟨p.1, p.2.1⟩, fun p ↦ ⟨p.1, p.2, Nat.modEq_one⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : {p : ℕ // p.Prime ∧ p ≡ 0 [MOD 1]} ≃
        {p : ℕ // p.Prime}).summable_iff.mpr hs

private lemma not_summable_exactPrimeDensity :
    ¬ Summable (fun p : {p : ℕ // p.Prime} ↦ ((p.1 - 1 : ℕ) : ℝ) / ((p.1 ^ 2 : ℕ) : ℝ)) := by
  refine fun hs ↦ not_summable_one_div_prime_subtype <|
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) (hs.mul_left 2)
  have hp2 := p.2.two_le; have hpp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
  rw [Nat.cast_pow, sq, mul_div_assoc', div_le_div_iff₀ hpp (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : p.1 ≤ 2 * (p.1 - 1))) hpp.le

private lemma card_filter_smooth_le (K N : ℕ) :
    ((range N).filter (fun n ↦ 0 < n ∧ ∀ q ∈ n.primeFactors, q ≤ K)).card ≤
      (Nat.log 2 N + 1) ^ (Nat.primesLE K).card := by
  let φ : ℕ → (Nat.primesLE K → Fin (Nat.log 2 N + 1)) := fun n q ↦
    ⟨min (n.factorization q.1) (Nat.log 2 N), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hprod : ∀ n, 0 < n → (∀ q ∈ n.primeFactors, q ≤ K) →
      n = ∏ q ∈ Nat.primesLE K, q ^ n.factorization q := fun n hn0 hsm ↦ by
    conv_lhs => rw [← show ∏ q ∈ n.primeFactors, q ^ n.factorization q = n by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn0.ne']
    exact prod_subset (fun q hq ↦ Nat.mem_primesLE.mpr ⟨hsm q hq,
      Nat.prime_of_mem_primeFactors hq⟩) fun q _ hq ↦ by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq; rw [hq, pow_zero]
  refine (card_le_card_of_injOn φ
    (t := (univ : Finset (Nat.primesLE K → Fin (Nat.log 2 N + 1))))
    (fun _ _ ↦ mem_univ _) fun n₁ hn₁ n₂ hn₂ heq ↦ ?_).trans (by simp)
  rcases mem_filter.mp hn₁ with ⟨hn₁R, h₁0, h₁s⟩
  rcases mem_filter.mp hn₂ with ⟨hn₂R, h₂0, h₂s⟩
  rw [hprod n₁ h₁0 h₁s, hprod n₂ h₂0 h₂s]; refine prod_congr rfl fun q hq ↦ ?_
  have hfac : ∀ n, 0 < n → n < N → n.factorization q ≤ Nat.log 2 N := fun n hn0 hnN ↦
    if h0 : n.factorization q = 0 then by omega else Nat.le_log_of_pow_le one_lt_two
      (((Nat.pow_le_pow_left (Nat.prime_of_mem_primesLE hq).two_le _).trans
        (Nat.le_of_dvd hn0 (Nat.ordProj_dvd n q))).trans hnN.le)
  have hq_eq := congrArg Fin.val (congrFun heq ⟨q, hq⟩); dsimp only [φ] at hq_eq
  rw [min_eq_left (hfac n₁ h₁0 (mem_range.mp hn₁R)),
    min_eq_left (hfac n₂ h₂0 (mem_range.mp hn₂R))] at hq_eq; rw [hq_eq]

private lemma tendsto_smooth_ratio_zero (K : ℕ) :
    Tendsto (fun N : ℕ ↦ ((Nat.log 2 N + 1 : ℝ) ^ (Nat.primesLE K).card) / (N : ℝ))
      atTop (𝓝 0) := by
  let C := (Nat.primesLE K).card
  have hlog_bd : ∀ᶠ N : ℕ in atTop, ((Nat.log 2 N + 1 : ℝ) ^ C) / (N : ℝ) ≤
      (1 / Real.log 2 + 1) ^ C * (Real.log N ^ C / (N : ℝ)) := by
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 1), eventually_ge_atTop (1 : ℕ)] with N hlogN hN1
    dsimp only [Function.comp_apply] at hlogN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlp := Real.log_le_log (by positivity)
      (Nat.cast_le (α := ℝ).mpr (Nat.pow_log_le_self 2 (by omega : N ≠ 0)))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlp
    have hnl : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlp
    have hlin : (Nat.log 2 N : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * Real.log N := by
      rw [add_mul, one_div_mul_eq_div, one_mul]; linarith
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlin C)
      hN_pos.le).trans_eq (by rw [mul_pow]; ring)
  have hlog_tend : Tendsto (fun N : ℕ ↦ Real.log N ^ C / (N : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop (C : ℝ) one_pos).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr fun N ↦ by simp [Real.rpow_natCast]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hlog_bd
    (by simpa using tendsto_const_nhds.mul hlog_tend)

/-- The set $A_1 = \{n > 0 \mid \exists p^a \parallel n,\ p^{a+1} < R(n)\}$ has density $1$. -/
theorem hasAsymptoticDensity_radicalSubSet :
    ProbabilityTheory.HasAsymptoticDensity radicalSubSet 1 := by
  have hcompl : ProbabilityTheory.HasAsymptoticDensity radicalSubSetᶜ 0 := by
    rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨s, hs_lt⟩ := ProbabilityTheory.exists_finset_prod_one_sub_lt_of_not_summable
      (fun _ ↦ by positivity) (fun p ↦ div_le_one_of_le₀
        (by exact_mod_cast (Nat.sub_le _ _).trans (Nat.le_self_pow (by decide) p.1))
        (by positivity)) not_summable_exactPrimeDensity (half_pos hε)
    let G : Set ℕ := {n : ℕ | ∃ p ∈ s, (n : ZMod (p.1 ^ 2)) ∈ exactPrimeResidues p.1}
    have hG := ProbabilityTheory.hasAsymptoticDensity_setOf_exists_natCast_mem s
      (fun p _ ↦ pow_ne_zero 2 p.2.ne_zero) (fun p _ q _ hpq ↦ ((Nat.coprime_primes p.2 q.2).mpr
        (mt Subtype.ext hpq)).pow 2 2) (fun p ↦ exactPrimeResidues p.1)
    have hev1 := (ProbabilityTheory.hasAsymptoticDensity_iff.mp hG.compl).eventually (gt_mem_nhds
      (by rw [prod_congr rfl fun p _ ↦ by rw [card_exactPrimeResidues p.2]]; linarith :
        1 - (1 - ∏ p ∈ s, (1 - ((exactPrimeResidues p.1).card : ℝ) / ((p.1 ^ 2 : ℕ) : ℝ))) <
          ε / 2))
    let M := s.sup Subtype.val
    have hzero := tendsto_one_div_atTop_nhds_zero_nat.add (tendsto_smooth_ratio_zero (M ^ 2))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev1.and ((hzero.eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) + 0 < ε / 2))).and (eventually_ge_atTop (1 : ℕ))))
    refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨h1, h2, hN1⟩ := hN₀ N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    classical
    let sm := (range N).filter (fun n ↦ 0 < n ∧ ∀ q ∈ n.primeFactors, q ≤ M ^ 2)
    have hsub : (range N).filter (· ∈ radicalSubSetᶜ) ⊆
        insert 0 ((range N).filter (· ∈ Gᶜ) ∪ sm) := fun n hn ↦ by
      rcases mem_filter.mp hn with ⟨hnR, hnot⟩; rcases eq_or_ne n 0 with rfl | hn0
      · exact mem_insert_self 0 _
      · by_cases hg : n ∈ G
        · refine mem_insert_of_mem (mem_union_right _ (mem_filter.mpr
            ⟨hnR, Nat.pos_of_ne_zero hn0, fun q hq ↦ by_contra fun hgt ↦ ?_⟩))
          obtain ⟨p, hps, hres⟩ := hg
          obtain ⟨hp_mem, hfac⟩ := mem_pf_fac_one_of_res (Nat.pos_of_ne_zero hn0) p.2 hres
          exact hnot (mem_radicalSubSet_iff.mpr ⟨Nat.pos_of_ne_zero hn0, p.1, hp_mem, by
            rw [hfac]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (le_sup hps) 2)
              ((lt_of_not_ge hgt).trans_le (Nat.le_of_dvd (Nat.radical_pos n)
                (Nat.radical_eq_prod_primeFactors (n := n) ▸ dvd_prod_of_mem id hq)))⟩)
        · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hnR, hg⟩))
    have hdens_le : ProbabilityTheory.natInitialDensity radicalSubSetᶜ N ≤ (1 : ℝ) / (N : ℝ) +
        ProbabilityTheory.natInitialDensity Gᶜ N +
        ((Nat.log 2 N + 1 : ℝ) ^ (Nat.primesLE (M ^ 2)).card) / (N : ℝ) := by
      simp only [ProbabilityTheory.natInitialDensity_def,
        ProbabilityTheory.natInitialCount_eq_card_filter]
      rw [← add_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ hN_pos.le
      have hs : (sm.card : ℝ) ≤ (Nat.log 2 N + 1 : ℝ) ^ (Nat.primesLE (M ^ 2)).card := by
        exact_mod_cast card_filter_smooth_le (M ^ 2) N
      have hc : (((range N).filter (· ∈ radicalSubSetᶜ)).card : ℝ) ≤
          (((range N).filter (· ∈ Gᶜ)).card : ℝ) + (sm.card : ℝ) + 1 := by
        exact_mod_cast (card_le_card hsub).trans
          ((card_insert_le 0 _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
      linarith
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (ProbabilityTheory.natInitialDensity_nonneg radicalSubSetᶜ N)]; linarith
  simpa using hcompl.compl

/-- **Section 3 (`main.tex:293`)**: the set
$A = \{n > 0 \mid \exists p^a \parallel n,\ p^{a+1} < 2 R(n)\}$ has natural density $1$. -/
theorem hasAsymptoticDensity_setA :
    ProbabilityTheory.HasAsymptoticDensity setA 1 :=
  ProbabilityTheory.hasAsymptoticDensity_iff.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ProbabilityTheory.hasAsymptoticDensity_iff.mp hasAsymptoticDensity_radicalSubSet)
    tendsto_const_nhds (Eventually.of_forall (ProbabilityTheory.natInitialDensity_mono_set
      radicalSubSet_subset_setA))
    (Eventually.of_forall (ProbabilityTheory.natInitialDensity_le_one setA))

private lemma tendsto_countUpTo_div_of_hasAsymptoticDensity_one {S : Set ℕ}
    (hS : ProbabilityTheory.HasAsymptoticDensity S 1) :
    Tendsto (fun x : ℝ ↦ (countUpTo S x : ℝ) / x) atTop (𝓝 1) := by
  classical
  have hdens : Tendsto (fun x : ℝ ↦ ProbabilityTheory.natInitialDensity S (⌊x⌋₊ + 1)) atTop
      (𝓝 1) := (ProbabilityTheory.hasAsymptoticDensity_iff.mp hS).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun x hx ↦ by have := Nat.le_floor hx; omega⟩)
  have hinv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hratio : Tendsto (fun x : ℝ ↦ ((⌊x⌋₊ + 1 : ℕ) : ℝ) / x) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hinv)
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        rw [le_div_iff₀ (by linarith), one_mul]; push_cast; exact (Nat.lt_floor_add_one x).le)
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        have h1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x + 1 := by
          push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ x)]
        exact (div_le_div_of_nonneg_right h1 (by linarith)).trans_eq (by field_simp))
  have hbd : ∀ᶠ x : ℝ in atTop,
      ProbabilityTheory.natInitialDensity S (⌊x⌋₊ + 1) * (((⌊x⌋₊ + 1 : ℕ) : ℝ) / x) - 1 / x ≤
        (countUpTo S x : ℝ) / x ∧ (countUpTo S x : ℝ) / x ≤
      ProbabilityTheory.natInitialDensity S (⌊x⌋₊ + 1) * (((⌊x⌋₊ + 1 : ℕ) : ℝ) / x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [ProbabilityTheory.natInitialDensity_def, div_mul_div_cancel₀ (by positivity),
      ProbabilityTheory.natInitialCount_eq_card_filter, countUpTo_eq_card_filter]
    have hc1 : (((range (⌊x⌋₊ + 1)).filter (· ∈ S)).card : ℝ) ≤
        (((Icc 1 ⌊x⌋₊).filter (· ∈ S)).card : ℝ) + 1 := by
      exact_mod_cast (card_le_card (t := insert 0 ((Icc 1 ⌊x⌋₊).filter (· ∈ S))) fun n hn ↦ by
        rcases mem_filter.mp hn with ⟨hnR, hnS⟩; rw [mem_range] at hnR
        rcases eq_or_ne n 0 with rfl | hne
        · exact mem_insert_self 0 _
        · exact mem_insert_of_mem (mem_filter.mpr
            ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne, by omega⟩, hnS⟩)).trans (card_insert_le 0 _)
    have hc2 := card_le_card (filter_subset_filter (· ∈ S) (fun _ hn ↦
      mem_range.mpr (by have := (mem_Icc.mp hn).2; omega) : Icc 1 ⌊x⌋₊ ⊆ range (⌊x⌋₊ + 1)))
    exact ⟨by rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hc2) (by linarith)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [mul_one, sub_zero] using (hdens.mul hratio).sub hinv)
    (by simpa only [mul_one] using hdens.mul hratio)
    (hbd.mono fun _ ↦ And.left) (hbd.mono fun _ ↦ And.right)

/-- Continuous counting-ratio form: $A_1(x) / x \to 1$ as $x \to \infty$. -/
theorem tendsto_countUpTo_div_radicalSubSet :
    Tendsto (fun x : ℝ ↦ (countUpTo radicalSubSet x : ℝ) / x) atTop (𝓝 1) :=
  tendsto_countUpTo_div_of_hasAsymptoticDensity_one hasAsymptoticDensity_radicalSubSet

/-- Continuous counting-ratio form (**Section 3, `main.tex:293`**): $A(x) / x \to 1$ as
$x \to \infty$. -/
theorem tendsto_countUpTo_div_setA :
    Tendsto (fun x : ℝ ↦ (countUpTo setA x : ℝ) / x) atTop (𝓝 1) :=
  tendsto_countUpTo_div_of_hasAsymptoticDensity_one hasAsymptoticDensity_setA

end DensityOfA

section SetBPositiveLowerDensity

private lemma card_filter_pos_dvd_le (d N : ℕ) (hd : 0 < d) :
    ((range N).filter (fun n ↦ 0 < n ∧ d ∣ n)).card ≤ N / d := by
  have hsub : (range N).filter (fun n ↦ 0 < n ∧ d ∣ n) ⊆ (Icc 1 (N / d)).image (d * ·) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnR, hn0, k, rfl⟩
    rw [mem_range] at hnR
    refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra! hk0
      have : k = 0 := by omega
      simp [this] at hn0
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

private lemma theta_sub_theta_pred {k : ℕ} (hk : 1 ≤ k) :
    Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ) =
      if k.Prime then Real.log (k : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  by_cases hp : k.Prime
  · simp only [hp, ↓reduceIte]
    have hins : Nat.primesLE k = insert k (Nat.primesLE (k - 1)) := by
      ext p
      simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨hle, hpr⟩
        by_cases hpk : p = k
        · exact Or.inl hpk
        · exact Or.inr ⟨by omega, hpr⟩
      · rintro (rfl | ⟨hle, hpr⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpr⟩
    have hnot : k ∉ Nat.primesLE (k - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [hins, sum_insert hnot, add_sub_cancel_right]
  · simp only [hp, ↓reduceIte]
    have heq : Nat.primesLE k = Nat.primesLE (k - 1) := by
      ext p
      simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hle, hpr⟩
        refine ⟨?_, hpr⟩
        have hne : p ≠ k := fun h ↦ hp (h ▸ hpr)
        omega
      · rintro ⟨hle, hpr⟩; exact ⟨by omega, hpr⟩
    rw [heq, sub_self]

private lemma abel_sum_Icc (T f : ℕ → ℝ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Icc (A + 1) B, (T k - T (k - 1)) * f k =
      T B * f B - T A * f A + ∑ k ∈ Icc A (B - 1), T k * (f k - f (k + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    rw [Icc_eq_empty (by omega), sum_empty, Icc_eq_empty (by omega), sum_empty]; ring
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hIcc : Icc A m = insert m (Icc A (m - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot : m ∉ Icc A (m - 1) := by simp only [mem_Icc]; omega
    rw [hIcc, sum_insert hnot]
    ring

private lemma inv_mul_log_le_log_log_sub {k : ℕ} (hk : 3 ≤ k) :
    1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk1_gt1 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos hk1_gt1
  have hstep1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne', inv_div] at h1
    have halg : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    linarith
  have hstep2 : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hlogk1_pos hlogk_pos)
    rw [Real.log_div hlogk1_pos.ne' hlogk_pos.ne', inv_div] at h2
    have halg : 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) =
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
      field_simp [hlogk1_pos.ne']
    linarith
  have hdiv : 1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [show 1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) =
        (1 / ((k + 1 : ℕ) : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) by ring]
    exact div_le_div_of_nonneg_right hstep1 hlogk1_pos.le
  exact hdiv.trans hstep2

private lemma sum_telescoping_sub (g : ℕ → ℝ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Icc A (B - 1), (g (k + 1) - g k) = g B - g A := by
  induction B, hAB using Nat.le_induction with
  | base => rw [Icc_eq_empty (by omega), sum_empty, sub_self]
  | succ m hm ih =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hIcc : Icc A m = insert m (Icc A (m - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot : m ∉ Icc A (m - 1) := by simp only [mem_Icc]; omega
    rw [hIcc, sum_insert hnot, ih]; ring

private lemma sum_inv_primes_Icc_le {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    (∑ p ∈ (Icc (A + 1) B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log 4 * (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) +
        1 / Real.log (A : ℝ) + 1 / Real.log (B : ℝ)) := by
  let T : ℕ → ℝ := fun k ↦ Chebyshev.theta (k : ℝ)
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) * Real.log (k : ℝ))
  have hT_nonneg : ∀ k : ℕ, 0 ≤ T k := fun k ↦ by
    dsimp only [T]; rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_nonneg fun p hp ↦
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  have hT_le : ∀ k : ℕ, T k ≤ Real.log 4 * (k : ℝ) := fun k ↦
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg k)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hsum_eq : (∑ p ∈ (Icc (A + 1) B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ k ∈ Icc (A + 1) B, (T k - T (k - 1)) * f k := by
    rw [sum_filter]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by have := (mem_Icc.mp hk).1; omega
    dsimp only [T, f]
    rw [theta_sub_theta_pred (by omega)]
    split_ifs with hpr
    · have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      field_simp [hlog_ne, hk_ne]
    · simp
  rw [hsum_eq, abel_sum_Icc T f (by omega) hAB]
  have hA_gt1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
  have hB_gt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hTA_nn : 0 ≤ T A * f A := by
    have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos hA_gt1
    have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
    exact mul_nonneg (hT_nonneg A) (by dsimp only [f]; positivity)
  have hTB_le : T B * f B ≤ Real.log 4 * (1 / Real.log (B : ℝ)) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
    have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB_gt1
    have hfB_nn : 0 ≤ f B := by dsimp only [f]; positivity
    calc T B * f B ≤ (Real.log 4 * (B : ℝ)) * f B := mul_le_mul_of_nonneg_right (hT_le B) hfB_nn
      _ = Real.log 4 * (1 / Real.log (B : ℝ)) := by
        dsimp only [f]; field_simp [hB_pos.ne', hlogB_pos.ne']
  have hterm_le : ∀ k ∈ Icc A (B - 1),
      T k * (f k - f (k + 1)) ≤
        Real.log 4 * ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) := by
    intro k hk
    have hk3 : 3 ≤ k := by have := (mem_Icc.mp hk).1; omega
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hk1_gt1 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by linarith
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos hk1_gt1
    have hf_diff_nn : 0 ≤ f k - f (k + 1) := by
      dsimp only [f]
      have hle : (k : ℝ) * Real.log (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul (by exact_mod_cast (by omega : k ≤ k + 1))
          (Real.log_le_log hk_pos (by exact_mod_cast (by omega : k ≤ k + 1)))
          hlogk_pos.le hk1_pos.le
      have h1 : 1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
          1 / ((k : ℝ) * Real.log (k : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hk_pos hlogk_pos) hle
      linarith
    have hmul_id : (k : ℝ) * (f k - f (k + 1)) =
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
          1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
      dsimp only [f]
      push_cast
      field_simp [hk_pos.ne', (by linarith : (k : ℝ) + 1 ≠ 0), hlogk_pos.ne', hlogk1_pos.ne']
      ring
    have hstep := inv_mul_log_le_log_log_sub hk3
    calc T k * (f k - f (k + 1))
        ≤ (Real.log 4 * (k : ℝ)) * (f k - f (k + 1)) :=
          mul_le_mul_of_nonneg_right (hT_le k) hf_diff_nn
      _ = Real.log 4 * ((k : ℝ) * (f k - f (k + 1))) := by ring
      _ = Real.log 4 * ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
            1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) := by rw [hmul_id]
      _ ≤ Real.log 4 * ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hlog4_nn
  have hsum_le : ∑ k ∈ Icc A (B - 1), T k * (f k - f (k + 1)) ≤
      Real.log 4 * ((1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) +
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))) := by
    calc ∑ k ∈ Icc A (B - 1), T k * (f k - f (k + 1))
        ≤ ∑ k ∈ Icc A (B - 1),
            Real.log 4 * ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
              (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) :=
          sum_le_sum hterm_le
      _ = Real.log 4 * (∑ k ∈ Icc A (B - 1),
            ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
              (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))))) :=
          (mul_sum _ _ _).symm
      _ = Real.log 4 * ((1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) +
            (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))) := by
          rw [sum_add_distrib]
          have ht1 : ∑ k ∈ Icc A (B - 1),
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
              1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) := by
            have := sum_telescoping_sub (fun k ↦ -(1 / Real.log (k : ℝ))) (by omega) hAB
            simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using this
          have ht2 := sum_telescoping_sub (fun k ↦ Real.log (Real.log (k : ℝ))) (by omega) hAB
          rw [ht1, ht2]
  have hlogB_nn : 0 ≤ 1 / Real.log (B : ℝ) := by
    have := Real.log_pos hB_gt1; positivity
  nlinarith

private lemma exists_smallPrimeCap :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ}, 0 < n →
      (∀ p ∈ Nat.primesLE 100, ¬ p ^ 8 ∣ n) →
      (∀ p, p.Prime → 100 < p → ¬ p ^ 2 ∣ n) →
      n ≤ C * radical n := by
  refine ⟨∏ p ∈ Nat.primesLE 100, p ^ 6,
    prod_pos fun _p hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos 6, ?_⟩
  intro n hn hsmall hlarge
  have hfac_eq : n = radical n * ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
    rw [Nat.radical_eq_prod_primeFactors, ← prod_mul_distrib]
    have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn.ne'
    conv_lhs => rw [← hprod]
    refine prod_congr rfl fun p hp ↦ ?_
    have hpos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    conv_lhs => rw [show n.factorization p = 1 + (n.factorization p - 1) by omega, pow_add, pow_one]
  have hquot_le : (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) ≤
      ∏ p ∈ Nat.primesLE 100, p ^ 6 := by
    have hsplit : (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) =
        ∏ p ∈ n.primeFactors.filter (· ≤ 100), p ^ (n.factorization p - 1) := by
      symm
      refine prod_subset (filter_subset _ _) fun p hp hp_not ↦ ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hgt : 100 < p := by
        by_contra! hle
        exact hp_not (mem_filter.mpr ⟨hp, hle⟩)
      have hnot2 := hlarge p hpr hgt
      have hlt2 : n.factorization p < 2 := by
        by_contra! hge2
        exact hnot2 ((hpr.pow_dvd_iff_le_factorization hn.ne').mpr hge2)
      have hpos : 1 ≤ n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
      have : n.factorization p - 1 = 0 := by omega
      rw [this, pow_zero]
    rw [hsplit]
    have hsub : n.primeFactors.filter (· ≤ 100) ⊆ Nat.primesLE 100 := fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpf, hle⟩
      exact Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primeFactors hpf⟩
    calc ∏ p ∈ n.primeFactors.filter (· ≤ 100), p ^ (n.factorization p - 1)
        ≤ ∏ p ∈ n.primeFactors.filter (· ≤ 100), p ^ 6 := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          have hmem_le : p ∈ Nat.primesLE 100 := hsub hp
          have hpr := Nat.prime_of_mem_primesLE hmem_le
          have hnot8 := hsmall p hmem_le
          have hlt8 : n.factorization p < 8 := by
            by_contra! hge8
            exact hnot8 ((hpr.pow_dvd_iff_le_factorization hn.ne').mpr hge8)
          exact Nat.pow_le_pow_right hpr.pos (by omega)
      _ ≤ ∏ p ∈ Nat.primesLE 100, p ^ 6 :=
          prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦
            one_le_pow₀ (Nat.prime_of_mem_primesLE hp).one_le
  conv_lhs => rw [hfac_eq, mul_comm]
  exact Nat.mul_le_mul_right (radical n) hquot_le

private lemma eventually_log_log_prime_bound (C : ℕ) (hC_pos : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      Real.log 4 * (Real.log (Real.log (N : ℝ)) -
        Real.log (Real.log ((Nat.sqrt (N / C) : ℕ) : ℝ)) +
        1 / Real.log ((Nat.sqrt (N / C) : ℕ) : ℝ) + 1 / Real.log (N : ℝ)) < 962 / 1000 := by
  have hC_pos_r : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
  let M : ℕ → ℕ := fun N ↦ Nat.sqrt (N / C)
  have hM_atTop : Tendsto M atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨C * b ^ 2, fun N hN ↦ ?_⟩
    exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hC_pos).mpr (by rw [← sq, mul_comm]; exact hN))
  have hM_sq_le : ∀ N : ℕ, C * (M N) ^ 2 ≤ N := fun N ↦ by
    have h1 : (M N) ^ 2 ≤ N / C := by rw [sq]; exact Nat.sqrt_le (N / C)
    have h2 := (Nat.le_div_iff_mul_le hC_pos).mp h1
    linarith
  have hlogM_atTop : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hM_atTop)
  have hlogN_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2log2_lt : Real.log 4 * Real.log 2 < 9615 / 10000 := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog4]
    have h2 := Real.log_two_lt_d9
    have h0 : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith
  have hratio_tend : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / Real.log (M N : ℝ)) atTop (𝓝 2) := by
    have hlo : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log (N : ℝ) / Real.log (M N : ℝ) := by
      filter_upwards [hM_atTop.eventually (eventually_ge_atTop 2),
        hlogM_atTop.eventually (eventually_gt_atTop 0)] with N hM2 hlogM_pos
      have hM_sq_le_N : (M N : ℝ) ^ 2 ≤ (N : ℝ) := by
        have h1 : (M N) ^ 2 ≤ N := le_trans (Nat.le_mul_of_pos_left _ hC_pos) (hM_sq_le N)
        exact_mod_cast h1
      have hlog_le : 2 * Real.log (M N : ℝ) ≤ Real.log (N : ℝ) := by
        have hM_pos : (0 : ℝ) < (M N : ℝ) := by exact_mod_cast (by omega : 0 < M N)
        have := Real.log_le_log (pow_pos hM_pos 2) hM_sq_le_N
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      exact (le_div_iff₀ hlogM_pos).mpr hlog_le
    have hhi : ∀ᶠ N : ℕ in atTop,
        Real.log (N : ℝ) / Real.log (M N : ℝ) ≤
          2 * Real.log (N : ℝ) / (Real.log (N : ℝ) - Real.log (4 * (C : ℝ))) := by
      filter_upwards [hM_atTop.eventually (eventually_ge_atTop 3),
        hlogM_atTop.eventually (eventually_gt_atTop 0),
        hlogN_atTop.eventually (eventually_gt_atTop (Real.log (4 * (C : ℝ)) + 1))] with
          N hM3 hlogM_pos hlogN_big
      have hN_lt : N < 4 * C * (M N) ^ 2 := by
        have h1 : N / C < (M N + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (N / C)
        have h2 : N < C * (M N + 1) ^ 2 := by
          have := Nat.div_add_mod N C
          have := Nat.mod_lt N hC_pos
          nlinarith
        have h3 : (M N + 1) ^ 2 ≤ 4 * (M N) ^ 2 := by nlinarith
        nlinarith
      have hM_pos : (0 : ℝ) < (M N : ℝ) := by exact_mod_cast (by omega : 0 < M N)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have : 0 < N := by
          have := hM_sq_le N
          have : 0 < (M N) ^ 2 := by positivity
          nlinarith
        exact_mod_cast this
      have hlog_lt : Real.log (N : ℝ) ≤ Real.log (4 * (C : ℝ)) + 2 * Real.log (M N : ℝ) := by
        have h1 : (N : ℝ) ≤ (4 * (C : ℝ)) * (M N : ℝ) ^ 2 := by exact_mod_cast hN_lt.le
        have h2 := Real.log_le_log hN_pos h1
        rw [Real.log_mul (by positivity) (pow_pos hM_pos 2).ne',
          Real.log_pow, Nat.cast_ofNat] at h2
        exact h2
      have hdenom_pos : 0 < Real.log (N : ℝ) - Real.log (4 * (C : ℝ)) := by linarith
      have hM_lb : (Real.log (N : ℝ) - Real.log (4 * (C : ℝ))) / 2 ≤ Real.log (M N : ℝ) := by
        linarith
      rw [div_le_div_iff₀ hlogM_pos hdenom_pos]
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by
          have := hM_sq_le N; exact_mod_cast (by nlinarith : 1 ≤ N)
        exact Real.log_nonneg this
      nlinarith
    have hupper_tend : Tendsto
        (fun N : ℕ ↦ 2 * Real.log (N : ℝ) / (Real.log (N : ℝ) - Real.log (4 * (C : ℝ))))
        atTop (𝓝 2) := by
      have hc : Tendsto (fun N : ℕ ↦ Real.log (4 * (C : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlogN_atTop
      have h1 : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (1 - Real.log (4 * (C : ℝ)) / Real.log (N : ℝ)))
          atTop (𝓝 (2 / (1 - 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub hc) (by norm_num)
      rw [sub_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [hlogN_atTop.eventually (eventually_gt_atTop 0)] with N hlogN_pos
      field_simp [hlogN_pos.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend hlo hhi
  have hfull_tend : Tendsto (fun N : ℕ ↦ Real.log 4 *
      (Real.log (Real.log (N : ℝ) / Real.log (M N : ℝ)) +
        1 / Real.log (M N : ℝ) + 1 / Real.log (N : ℝ)))
      atTop (𝓝 (Real.log 4 * (Real.log 2 + 0 + 0))) := by
    refine tendsto_const_nhds.mul (((Real.continuousAt_log two_ne_zero).tendsto.comp hratio_tend
      |>.add (tendsto_const_nhds.div_atTop hlogM_atTop)).add
        (tendsto_const_nhds.div_atTop hlogN_atTop))
  have hlt_ev := hfull_tend.eventually (gt_mem_nhds (by linarith :
    Real.log 4 * (Real.log 2 + 0 + 0) < 962 / 1000))
  filter_upwards [hlt_ev, hlogM_atTop.eventually (eventually_gt_atTop 0),
    hlogN_atTop.eventually (eventually_gt_atTop 0)] with N hN hlogM_pos hlogN_pos
  rwa [Real.log_div hlogN_pos.ne' hlogM_pos.ne'] at hN

private lemma card_filter_setB_compl_le {C N M : ℕ} [DecidablePred (· ∈ setBᶜ)] (hC_pos : 0 < C)
    (hC_bd : ∀ {n : ℕ}, 0 < n → (∀ p ∈ Nat.primesLE 100, ¬ p ^ 8 ∣ n) →
      (∀ p, p.Prime → 100 < p → ¬ p ^ 2 ∣ n) → n ≤ C * radical n)
    (hN1 : 1 ≤ N) (hM3 : 3 ≤ M) (hM_le_N : M ≤ N) (hCM2 : C * M ^ 2 ≤ N)
    (hlogM_pos : 0 < Real.log (M : ℝ))
    (hX : (Nat.primeCounting M : ℝ) ≤ (Real.log 4 + 1) * (M : ℝ) / Real.log (M : ℝ))
    (hloglog_lt : Real.log 4 * (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) +
      1 / Real.log (M : ℝ) + 1 / Real.log (N : ℝ)) < 962 / 1000) :
    (((range N).filter (· ∈ setBᶜ)).card : ℝ) ≤
      ((C * 100 ^ 8 + 1 : ℕ) : ℝ) + (N : ℝ) / 64 + (N : ℝ) / 100 +
        (N : ℝ) * ((Real.log 4 + 1) / Real.log (M : ℝ)) + (N : ℝ) * (962 / 1000) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let E1 : Finset ℕ := (range N).filter (fun n ↦ n ≤ C * 100 ^ 8)
  let E2 : Finset ℕ := (Icc (2 : ℕ) (min 100 N)).biUnion fun m ↦
    (range N).filter (fun n ↦ 0 < n ∧ m ^ 8 ∣ n)
  let E3 : Finset ℕ := (Icc 101 N).biUnion fun m ↦
    (range N).filter (fun n ↦ 0 < n ∧ m ^ 2 ∣ n)
  let E4a : Finset ℕ := (Nat.primesLE M).biUnion fun p ↦
    (Icc 1 (C * p)).image (p * ·)
  let E4b : Finset ℕ := ((Icc (M + 1) N).filter Nat.Prime).biUnion fun p ↦
    (range N).filter (fun n ↦ 0 < n ∧ p ∣ n)
  have hcover : (range N).filter (· ∈ setBᶜ) ⊆ E1 ∪ E2 ∪ E3 ∪ E4a ∪ E4b := by
    intro n hn
    have hnR : n ∈ range N := (Finset.mem_filter.mp hn).1
    have hn_notB : n ∈ setBᶜ := (Finset.mem_filter.mp hn).2
    have hn_lt_N : n < N := mem_range.mp hnR
    simp only [mem_union]
    by_cases h1 : n ≤ C * 100 ^ 8
    · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hnR, h1⟩))))
    push Not at h1
    have hn_pos : 0 < n := by omega
    by_cases h2 : ∃ p ∈ Nat.primesLE 100, p ^ 8 ∣ n
    · obtain ⟨p, hp, hdvd⟩ := h2
      rcases Nat.mem_primesLE.mp hp with ⟨hp_le, hpr⟩
      have hp_le_N : p ≤ N := by
        have h1 : p ≤ p ^ 8 := Nat.le_self_pow (by decide) p
        have h2 : p ^ 8 ≤ n := Nat.le_of_dvd hn_pos hdvd
        omega
      have hm : n ∈ E2 := mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hpr.two_le, le_min hp_le hp_le_N⟩,
        mem_filter.mpr ⟨hnR, hn_pos, hdvd⟩⟩
      exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
    push Not at h2
    by_cases h3 : ∃ p, p.Prime ∧ 100 < p ∧ p ^ 2 ∣ n
    · obtain ⟨p, hpr, hp100, hdvd⟩ := h3
      have hp_le_N : p ≤ N := by
        have hle1 : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_self p
        have hle2 : p ^ 2 ≤ n := Nat.le_of_dvd hn_pos hdvd
        omega
      have hm : n ∈ E3 := mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨by omega, hp_le_N⟩,
        mem_filter.mpr ⟨hnR, hn_pos, hdvd⟩⟩
      exact Or.inl (Or.inl (Or.inr hm))
    push Not at h3
    have hrad_bd : n ≤ C * radical n := hC_bd hn_pos h2 h3
    have hnot_all : ¬ ∀ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < 2 * radical n :=
      fun hall ↦ hn_notB (mem_setB_iff.mpr ⟨hn_pos, hall⟩)
    push Not at hnot_all
    obtain ⟨p, hp_mem, hp_ge⟩ := hnot_all
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_gt100 : 100 < p := by
      by_contra! hle100
      have hmem100 : p ∈ Nat.primesLE 100 := Nat.mem_primesLE.mpr ⟨hle100, hpr⟩
      have hlt8 : n.factorization p < 8 := by
        by_contra! hge8
        exact h2 p hmem100 ((hpr.pow_dvd_iff_le_factorization hn_pos.ne').mpr hge8)
      have hpow_le : p ^ (n.factorization p + 1) ≤ 100 ^ 8 :=
        (Nat.pow_le_pow_right hpr.pos (by omega : n.factorization p + 1 ≤ 8)).trans
          (Nat.pow_le_pow_left hle100 8)
      have : n ≤ C * 100 ^ 8 := by nlinarith
      omega
    have hfac1 : n.factorization p = 1 := by
      have hpos : 1 ≤ n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem))
      have hlt2 : n.factorization p < 2 := by
        by_contra! hge2
        exact h3 p hpr hp_gt100 ((hpr.pow_dvd_iff_le_factorization hn_pos.ne').mpr hge2)
      omega
    rw [hfac1, show (1 + 1 : ℕ) = 2 by rfl] at hp_ge
    have hn_le_Cp2 : n ≤ C * p ^ 2 := by nlinarith
    by_cases hpM : p ≤ M
    · obtain ⟨k, rfl⟩ := hp_dvd
      have hk_pos : 1 ≤ k := by
        by_contra! hk0
        have : k = 0 := by omega
        simp [this] at hn_pos
      have hk_le : k ≤ C * p := by
        have : p * k ≤ p * (C * p) := by linarith [hn_le_Cp2]
        exact Nat.le_of_mul_le_mul_left this hpr.pos
      have hm : p * k ∈ E4a := mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hpM, hpr⟩,
        mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩⟩
      exact Or.inl (Or.inr hm)
    · have hp_le_N : p ≤ N := (Nat.le_of_dvd hn_pos hp_dvd).trans hn_lt_N.le
      have hm : n ∈ E4b := mem_biUnion.mpr
        ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hp_le_N⟩, hpr⟩,
          mem_filter.mpr ⟨hnR, hn_pos, hp_dvd⟩⟩
      exact Or.inr hm
  have hE1 : (E1.card : ℝ) ≤ ((C * 100 ^ 8 + 1 : ℕ) : ℝ) := by
    have hsub : E1 ⊆ range (C * 100 ^ 8 + 1) := fun n hn ↦
      mem_range.mpr (by have := (mem_filter.mp hn).2; omega)
    exact_mod_cast (card_le_card hsub).trans (by simp)
  have hE2 : (E2.card : ℝ) ≤ (N : ℝ) / 64 := by
    have h1 : (E2.card : ℝ) ≤ ∑ m ∈ Icc (2 : ℕ) (min 100 N), (N : ℝ) / (m : ℝ) ^ 8 := by
      have hcard := card_biUnion_le (s := Icc (2 : ℕ) (min 100 N))
        (t := fun m ↦ (range N).filter (fun n ↦ 0 < n ∧ m ^ 8 ∣ n))
      refine (Nat.cast_le.mpr hcard).trans ?_
      rw [Nat.cast_sum]
      refine sum_le_sum fun m hm ↦ ?_
      have hm_pos : 0 < m := by have := (mem_Icc.mp hm).1; omega
      have hle := card_filter_pos_dvd_le (m ^ 8) N (pow_pos hm_pos 8)
      exact (Nat.cast_le.mpr hle).trans (by
        rw [← Nat.cast_pow]; exact Nat.cast_div_le)
    have h3 : ∑ m ∈ Icc (2 : ℕ) (min 100 N), (N : ℝ) / (m : ℝ) ^ 8 ≤
        ((N : ℝ) / 64) * ∑ m ∈ Icc (2 : ℕ) (min 100 N), (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun m hm ↦ ?_
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      have hpow : (64 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 8 := by
        have h6 : (64 : ℝ) ≤ (m : ℝ) ^ 6 := by
          calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
            _ ≤ (m : ℝ) ^ 6 := pow_le_pow_left₀ zero_le_two hm2 6
        calc (64 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 6 * (m : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = (m : ℝ) ^ 8 := by ring
      rw [show (N : ℝ) / 64 * (1 / (m : ℝ) ^ 2) = (N : ℝ) / (64 * (m : ℝ) ^ 2) by ring]
      exact div_le_div_of_nonneg_left hN_pos.le (by positivity) hpow
    have h4 : (∑ m ∈ Icc (2 : ℕ) (min 100 N), (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 := by
      have h := sum_inv_sq_Icc_succ_le (a := 1) (b := min 100 N) le_rfl
      simpa only [Nat.cast_one, div_one] using h
    nlinarith
  have hE3 : (E3.card : ℝ) ≤ (N : ℝ) / 100 := by
    have h1 : (E3.card : ℝ) ≤ ∑ m ∈ Icc 101 N, (N : ℝ) / (m : ℝ) ^ 2 := by
      have hcard := card_biUnion_le (s := Icc 101 N)
        (t := fun m ↦ (range N).filter (fun n ↦ 0 < n ∧ m ^ 2 ∣ n))
      refine (Nat.cast_le.mpr hcard).trans ?_
      rw [Nat.cast_sum]
      refine sum_le_sum fun m hm ↦ ?_
      have hm_pos : 0 < m := by have := (mem_Icc.mp hm).1; omega
      have hle := card_filter_pos_dvd_le (m ^ 2) N (pow_pos hm_pos 2)
      exact (Nat.cast_le.mpr hle).trans (by
        rw [← Nat.cast_pow]; exact Nat.cast_div_le)
    have h2 : ∑ m ∈ Icc 101 N, (N : ℝ) / (m : ℝ) ^ 2 =
        (N : ℝ) * ∑ m ∈ Icc 101 N, (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ m ∈ Icc 101 N, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / 100 := by
      have h := sum_inv_sq_Icc_succ_le (a := 100) (b := N) (by omega)
      simpa only [Nat.cast_ofNat] using h
    nlinarith
  have hE4a : (E4a.card : ℝ) ≤ (N : ℝ) * ((Real.log 4 + 1) / Real.log (M : ℝ)) := by
    have h1 : (E4a.card : ℝ) ≤ (C : ℝ) * (M : ℝ) * (Nat.primeCounting M : ℝ) := by
      have hcard : E4a.card ≤ ∑ p ∈ Nat.primesLE M, C * p :=
        card_biUnion_le.trans (sum_le_sum fun p _ ↦ card_image_le.trans (by simp))
      have hsum : ∑ p ∈ Nat.primesLE M, C * p ≤ (Nat.primesLE M).card * (C * M) := by
        calc ∑ p ∈ Nat.primesLE M, C * p
            ≤ ∑ _p ∈ Nat.primesLE M, C * M :=
              sum_le_sum fun p hp ↦ Nat.mul_le_mul_left C (Nat.mem_primesLE.mp hp).1
          _ = (Nat.primesLE M).card * (C * M) := by rw [sum_const, smul_eq_mul]
      rw [Nat.primesLE_card_eq_primeCounting] at hsum
      have hle : E4a.card ≤ C * M * Nat.primeCounting M := by
        calc E4a.card ≤ Nat.primeCounting M * (C * M) := hcard.trans hsum
          _ = C * M * Nat.primeCounting M := by ring
      exact_mod_cast hle
    have hCM_le_N : (C : ℝ) * (M : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hCM2
    have hlog4_nn : 0 ≤ Real.log 4 + 1 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
    calc (E4a.card : ℝ)
        ≤ (C : ℝ) * (M : ℝ) * ((Real.log 4 + 1) * (M : ℝ) / Real.log (M : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hX (by positivity))
      _ = ((C : ℝ) * (M : ℝ) ^ 2) * ((Real.log 4 + 1) / Real.log (M : ℝ)) := by ring
      _ ≤ (N : ℝ) * ((Real.log 4 + 1) / Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hCM_le_N (div_nonneg hlog4_nn hlogM_pos.le)
  have hE4b : (E4b.card : ℝ) ≤ (N : ℝ) * (962 / 1000) := by
    have h1 : (E4b.card : ℝ) ≤
        (N : ℝ) * ∑ p ∈ (Icc (M + 1) N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      have hcard := card_biUnion_le (s := (Icc (M + 1) N).filter Nat.Prime)
        (t := fun p ↦ (range N).filter (fun n ↦ 0 < n ∧ p ∣ n))
      refine (Nat.cast_le.mpr hcard).trans ?_
      rw [Nat.cast_sum, mul_sum]
      refine sum_le_sum fun p hp ↦ ?_
      have hpr := (mem_filter.mp hp).2
      have hle := card_filter_pos_dvd_le p N hpr.pos
      exact (Nat.cast_le.mpr hle).trans (by
        rw [mul_one_div]; exact Nat.cast_div_le)
    have h2 := (sum_inv_primes_Icc_le hM3 hM_le_N).trans hloglog_lt.le
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hN_pos.le)
  have hcard_le : (((range N).filter (· ∈ setBᶜ)).card : ℝ) ≤
      (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4a.card : ℝ) + (E4b.card : ℝ) := by
    have hnat : ((range N).filter (· ∈ setBᶜ)).card ≤
        E1.card + E2.card + E3.card + E4a.card + E4b.card := by
      calc ((range N).filter (· ∈ setBᶜ)).card
          ≤ (E1 ∪ E2 ∪ E3 ∪ E4a ∪ E4b).card := card_le_card hcover
        _ ≤ (E1 ∪ E2 ∪ E3 ∪ E4a).card + E4b.card := card_union_le _ _
        _ ≤ (E1 ∪ E2 ∪ E3).card + E4a.card + E4b.card :=
            Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ (E1 ∪ E2).card + E3.card + E4a.card + E4b.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ E1.card + E2.card + E3.card + E4a.card + E4b.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
              (card_union_le _ _) _) _) _
    exact_mod_cast hnat
  exact hcard_le.trans (add_le_add (add_le_add (add_le_add (add_le_add hE1 hE2) hE3) hE4a) hE4b)

/-- **Section 3 refutation (`main.tex:293`)**: contrary to the Section 3 remark that
$B = \{n > 0 \mid \forall p^a \parallel n,\ p^{a+1} < 2 R(n)\}$ has natural density $0$,
$B$ has lower natural density at least $1 / 100$. -/
theorem eventually_lower_density_setB :
    ∀ᶠ N : ℕ in atTop, (1 / 100 : ℝ) ≤ ProbabilityTheory.natInitialDensity setB N := by
  classical
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_smallPrimeCap
  let M : ℕ → ℕ := fun N ↦ Nat.sqrt (N / C)
  have hM_atTop : Tendsto M atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨C * b ^ 2, fun N hN ↦ ?_⟩
    exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hC_pos).mpr (by rw [← sq, mul_comm]; exact hN))
  have hM_sq_le : ∀ N : ℕ, C * (M N) ^ 2 ≤ N := fun N ↦ by
    have h1 : (M N) ^ 2 ≤ N / C := by rw [sq]; exact Nat.sqrt_le (N / C)
    have h2 := (Nat.le_div_iff_mul_le hC_pos).mp h1
    linarith
  have hlogM_atTop : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hM_atTop)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hsmall_p_ev : ∀ᶠ N : ℕ in atTop,
      ((Real.log 4 + 1) / Real.log (M N : ℝ)) < 1 / 1000 :=
    (tendsto_const_nhds.div_atTop hlogM_atTop).eventually (gt_mem_nhds (by norm_num))
  have hsmall_n_ev : ∀ᶠ N : ℕ in atTop,
      ((C * 100 ^ 8 + 1 : ℕ) : ℝ) / (N : ℝ) < 1 / 1000 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [hM_atTop.eventually (eventually_ge_atTop (max 3 ⌈X₀⌉₊)),
    hlogM_atTop.eventually (eventually_gt_atTop 0),
    eventually_log_log_prime_bound C hC_pos, hsmall_p_ev, hsmall_n_ev,
    eventually_ge_atTop (1 : ℕ)] with N hM_big hlogM_pos hloglog_lt hsmall_p hsmall_n hN1
  have hM3 : 3 ≤ M N := le_trans (le_max_left _ _) hM_big
  have hMX₀ : X₀ ≤ (M N : ℝ) :=
    (Nat.le_ceil X₀).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hM_big))
  have hM_le_N : M N ≤ N := by
    have h1 : M N ≤ (M N) ^ 2 := by rw [sq]; exact Nat.le_mul_self (M N)
    exact h1.trans ((Nat.le_mul_of_pos_left _ hC_pos).trans (hM_sq_le N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hX : (Nat.primeCounting (M N) : ℝ) ≤ (Real.log 4 + 1) * (M N : ℝ) / Real.log (M N : ℝ) := by
    have h := hX₀ (M N : ℝ) hMX₀
    rwa [Nat.floor_natCast] at h
  have hcard := card_filter_setB_compl_le hC_pos hC_bd hN1 hM3 hM_le_N (hM_sq_le N)
    hlogM_pos hX hloglog_lt
  have hcompl_le : ProbabilityTheory.natInitialDensity setBᶜ N ≤ 99 / 100 := by
    rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter,
      div_le_iff₀ hN_pos]
    have h1 : ((C * 100 ^ 8 + 1 : ℕ) : ℝ) ≤ (N : ℝ) * (1 / 1000) := by
      have hlt := (div_lt_iff₀ hN_pos).mp hsmall_n
      nlinarith
    have h2 : (N : ℝ) * ((Real.log 4 + 1) / Real.log (M N : ℝ)) ≤ (N : ℝ) * (1 / 1000) :=
      mul_le_mul_of_nonneg_left hsmall_p.le hN_pos.le
    nlinarith
  have hcompl_eq := ProbabilityTheory.natInitialDensity_compl (B := setB) (by omega : N ≠ 0)
  linarith

/-- **Section 3 refutation (`main.tex:293`)**: the set $B$ does **not** have natural density $0$. -/
theorem not_hasAsymptoticDensity_setB_zero :
    ¬ ProbabilityTheory.HasAsymptoticDensity setB 0 := by
  intro h0
  have hge := ge_of_tendsto (ProbabilityTheory.hasAsymptoticDensity_iff.mp h0)
    eventually_lower_density_setB
  linarith

/-- **Section 3 refutation (`main.tex:293`, continuous counting-ratio form)**:
$B(x) / x$ does **not** tend to $0$ as $x \to \infty$. -/
theorem not_tendsto_countUpTo_div_setB_zero :
    ¬ Tendsto (fun x : ℝ ↦ (countUpTo setB x : ℝ) / x) atTop (𝓝 0) := by
  classical
  intro h0
  have hnat : Tendsto (fun N : ℕ ↦ (countUpTo setB (N : ℝ) : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    h0.comp tendsto_natCast_atTop_atTop
  have hge : ∀ᶠ N : ℕ in atTop, (1 / 100 : ℝ) ≤ (countUpTo setB (N : ℝ) : ℝ) / (N : ℝ) := by
    filter_upwards [eventually_lower_density_setB, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    refine hN.trans ?_
    rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter,
      countUpTo_eq_card_filter, Nat.floor_natCast]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun n hn ↦ ?_)) hN_pos.le
    rcases mem_filter.mp hn with ⟨hnR, hnB⟩
    have hn_pos := (mem_setB_iff.mp hnB).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn_pos, (mem_range.mp hnR).le⟩, hnB⟩
  linarith [ge_of_tendsto hnat hge]

end SetBPositiveLowerDensity

section InfinitudeOfD

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hih := ih hfs
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hfs
    nlinarith

private lemma nth_prime_succ_le_two_mul (j : ℕ) :
    Nat.nth Nat.Prime (j + 1) ≤ 2 * Nat.nth Nat.Prime j := by
  have hp : (Nat.nth Nat.Prime j).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  obtain ⟨q, hq_pr, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul _ hp.ne_zero
  have hle : Nat.nth Nat.Prime (j + 1) ≤ q := by
    by_contra! hlt
    exact absurd (Nat.le_nth_of_lt_nth_succ hlt hq_pr) (not_le_of_gt hq_gt)
  exact hle.trans hq_le

private lemma not_summable_one_div_nth_prime :
    ¬ Summable (fun i : ℕ ↦ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) := by
  intro hs
  let e : ℕ ≃ {p : ℕ // p.Prime} :=
    { toFun := fun i ↦
        ⟨Nat.nth Nat.Prime i, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
      invFun := fun p ↦ Nat.count Nat.Prime p.1
      left_inv := fun i ↦ Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
      right_inv := fun p ↦ Subtype.ext (Nat.nth_count p.2) }
  exact not_summable_one_div_prime_subtype (e.summable_iff.mp hs)

private lemma exists_tail_sum_one_div_nth_prime_ge (m : ℕ) :
    ∃ t : ℕ, (1 : ℝ) ≤ ∑ i ∈ Ico m (m + t), (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ) := by
  by_contra! hlt
  have hsum : Summable (fun i : ℕ ↦ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) := by
    refine summable_of_sum_range_le (c := (∑ i ∈ range m, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) + 1)
      (fun _ ↦ by positivity) fun N ↦ ?_
    by_cases hNm : N ≤ m
    · have hle : ∑ i ∈ range N, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ) ≤
          ∑ i ∈ range m, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hNm) (fun _ _ _ ↦ by positivity)
      linarith
    · have hsplit : range N = range m ∪ Ico m (m + (N - m)) := by
        ext i; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdisj : Disjoint (range m) (Ico m (m + (N - m))) :=
        disjoint_left.mpr fun i h1 h2 ↦ by
          have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
      rw [hsplit, sum_union hdisj]
      linarith [hlt (N - m)]
  exact not_summable_one_div_nth_prime hsum

private noncomputable def consecPrimeProd (m t : ℕ) : ℕ :=
  ∏ i ∈ Ico m (m + t), Nat.nth Nat.Prime i

private lemma consecPrimeProd_eq_fin_prod (m t : ℕ) :
    consecPrimeProd m t = ∏ i : Fin t, (Nat.nth Nat.Prime (m + i.1)) ^ 1 := by
  rw [consecPrimeProd]
  refine prod_bij (fun i hi ↦ ⟨i - m, by
    have := (mem_Ico.mp hi).1; have := (mem_Ico.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro a ha b hb h
    simp only [Fin.mk.injEq] at h
    have := (mem_Ico.mp ha).1; have := (mem_Ico.mp hb).1
    omega
  · intro j _
    refine ⟨m + j.1, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    ext; simp
  · intro i hi
    have := (mem_Ico.mp hi).1
    rw [pow_one, Nat.add_sub_cancel' this]

/-- **Section 3 (`main.tex:384`)**: starting from any odd prime $p_m$ ($m \ge 1$) and multiplying by
consecutive primes until the product first becomes non-deficient produces a squarefree element of
$D$ strictly greater than $m$. -/
theorem exists_squarefree_mem_setD_gt (M : ℕ) :
    ∃ n ∈ setD, Squarefree n ∧ M < n := by
  classical
  let m : ℕ := max 1 M
  have hm1 : 1 ≤ m := le_max_left 1 M
  have hM_le_m : M ≤ m := le_max_right 1 M
  have hmono_nth : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp_nth : ∀ i, (Nat.nth Nat.Prime i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have hprod_I_eq : ∀ t : ℕ,
      ((consecPrimeProd m t).abundancyIndex : ℝ) =
        ∏ i ∈ Ico m (m + t), (1 + 1 / (Nat.nth Nat.Prime i : ℝ)) := fun t ↦ by
    have hfin := consecPrimeProd_eq_fin_prod m t
    have hp_fin : ∀ i : Fin t, (Nat.nth Nat.Prime (m + i.1)).Prime := fun i ↦ hp_nth (m + i.1)
    have hmono_fin : StrictMono (fun i : Fin t ↦ Nat.nth Nat.Prime (m + i.1)) :=
      fun i j hij ↦ hmono_nth (by omega)
    have hpos : consecPrimeProd m t ≠ 0 := by
      rw [consecPrimeProd]
      exact prod_ne_zero_iff.mpr fun i _ ↦ (hp_nth i).ne_zero
    rw [Nat.cast_abundancyIndex_eq_prod_geom_sum_real hpos]
    have hpf : (consecPrimeProd m t).primeFactors = (Ico m (m + t)).image (Nat.nth Nat.Prime) := by
      rw [hfin, primeFactors_prod_prime_pow hp_fin (fun _ ↦ le_rfl)]
      ext x
      simp only [mem_image, mem_univ, true_and, mem_Ico]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨m + i.1, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨⟨j - m, by omega⟩, by rw [Nat.add_sub_cancel' hj1]⟩
    rw [hpf, prod_image (fun a _ b _ h ↦ hmono_nth.injective h)]
    refine prod_congr rfl fun i hi ↦ ?_
    have hfac1 : (consecPrimeProd m t).factorization (Nat.nth Nat.Prime i) = 1 := by
      have hi1 := (mem_Ico.mp hi).1; have hi2 := (mem_Ico.mp hi).2
      rw [hfin]
      have h := factorization_prod_prime_pow_apply
        (p := fun j : Fin t ↦ Nat.nth Nat.Prime (m + j.1))
        (a := fun _ ↦ 1) hp_fin hmono_fin.injective ⟨i - m, by omega⟩
      rwa [Nat.add_sub_cancel' hi1] at h
    rw [hfac1, show (1 + 1 : ℕ) = 2 by rfl, sum_range_succ, sum_range_one, pow_zero, pow_one,
      div_one]
  have hex : ∃ t : ℕ, 2 ≤ (consecPrimeProd m t).abundancyIndex := by
    obtain ⟨t, ht⟩ := exists_tail_sum_one_div_nth_prime_ge m
    refine ⟨t, ?_⟩
    have hreal : (2 : ℝ) ≤ ((consecPrimeProd m t).abundancyIndex : ℝ) := by
      rw [hprod_I_eq t]
      have h1 := one_add_sum_le_prod_one_add (Ico m (m + t))
        (fun i ↦ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) (fun _ _ ↦ by positivity)
      linarith
    exact_mod_cast hreal
  let t : ℕ := Nat.find hex
  have ht_ge2 : 2 ≤ (consecPrimeProd m t).abundancyIndex := Nat.find_spec hex
  have ht_min : ∀ s < t, (consecPrimeProd m s).abundancyIndex < 2 :=
    fun s hs ↦ lt_of_not_ge (Nat.find_min hex hs)
  have ht_pos : 1 ≤ t := by
    by_contra! ht0
    have h0 : t = 0 := by omega
    rw [h0, consecPrimeProd, add_zero, Ico_self, prod_empty, Nat.abundancyIndex_one] at ht_ge2
    norm_num at ht_ge2
  set n : ℕ := consecPrimeProd m t
  have hn_fin : n = ∏ i : Fin t, (Nat.nth Nat.Prime (m + i.1)) ^ 1 :=
    consecPrimeProd_eq_fin_prod m t
  have hp_fin : ∀ i : Fin t, (Nat.nth Nat.Prime (m + i.1)).Prime := fun i ↦ hp_nth (m + i.1)
  have hmono_fin : StrictMono (fun i : Fin t ↦ Nat.nth Nat.Prime (m + i.1)) :=
    fun i j hij ↦ hmono_nth (by omega)
  have hn_pos : 0 < n := by
    rw [show n = consecPrimeProd m t from rfl, consecPrimeProd]
    exact prod_pos fun i _ ↦ (hp_nth i).pos
  have hpf : n.primeFactors = (Ico m (m + t)).image (Nat.nth Nat.Prime) := by
    rw [hn_fin, primeFactors_prod_prime_pow hp_fin (fun _ ↦ le_rfl)]
    ext x
    simp only [mem_image, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨m + i.1, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      exact ⟨⟨j - m, by omega⟩, by rw [Nat.add_sub_cancel' hj1]⟩
  have hfac : ∀ i ∈ Ico m (m + t), n.factorization (Nat.nth Nat.Prime i) = 1 := fun i hi ↦ by
    have hi1 := (mem_Ico.mp hi).1; have hi2 := (mem_Ico.mp hi).2
    rw [hn_fin]
    have h := factorization_prod_prime_pow_apply (p := fun j : Fin t ↦ Nat.nth Nat.Prime (m + j.1))
      (a := fun _ ↦ 1) hp_fin hmono_fin.injective ⟨i - m, by omega⟩
    rwa [Nat.add_sub_cancel' hi1] at h
  have hprim : n.PrimitiveNonDeficient := by
    rw [Nat.primitiveNonDeficient_iff_div_primeFactors]
    refine ⟨ht_ge2, fun q hq ↦ ?_⟩
    have hq_mem := hq
    rw [hpf] at hq
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
    have hj1 := (mem_Ico.mp hj).1; have hj2 := (mem_Ico.mp hj).2
    let pk : ℕ := Nat.nth Nat.Prime (m + t - 1)
    have hpk_mem : pk ∈ n.primeFactors := by
      rw [hpf]; exact mem_image.mpr ⟨m + t - 1, mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
    have hdiv_pos : 0 < n / Nat.nth Nat.Prime j :=
      Nat.div_pos (Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hq_mem)) (hp_nth j).pos
    rw [Nat.deficient_iff_abundancyIndex_lt_two hdiv_pos]
    have hmul_q := Nat.abundancyIndex_mul_div_prime hq_mem
    have hmul_pk := Nat.abundancyIndex_mul_div_prime hpk_mem
    rw [hfac j hj, Nat.sub_self, pow_zero, Nat.abundancyIndex_one, one_mul, pow_one] at hmul_q
    rw [hfac (m + t - 1) (mem_Ico.mpr ⟨by omega, by omega⟩), Nat.sub_self, pow_zero,
      Nat.abundancyIndex_one, one_mul, pow_one] at hmul_pk
    have hdiv_pk : n / pk = consecPrimeProd m (t - 1) := by
      have hsplit : n = consecPrimeProd m (t - 1) * pk := by
        rw [show n = consecPrimeProd m t from rfl, consecPrimeProd, consecPrimeProd,
          show m + t = (m + (t - 1)) + 1 by omega, prod_Ico_succ_top (by omega)]
        dsimp only [pk]
        rw [show m + (t - 1) = m + t - 1 by omega]
      rw [hsplit, Nat.mul_div_cancel _ (hp_nth (m + t - 1)).pos]
    have hpk_lt2 : (n / pk).abundancyIndex < 2 := by
      rw [hdiv_pk]; exact ht_min (t - 1) (by omega)
    have hI_q_ge_pk : pk.abundancyIndex ≤ (Nat.nth Nat.Prime j).abundancyIndex := by
      have hprime_I : ∀ p : ℕ, p.Prime → p.abundancyIndex = 1 + 1 / (p : ℚ) := fun p hp ↦ by
        have h1 := hp.abundancyIndex_pow_eq_sub_div 1
        rw [pow_one] at h1; rw [h1]
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hp1_ne : (p : ℚ) - 1 ≠ 0 := by
          have : (2 : ℚ) ≤ (p : ℚ) := Nat.ofNat_le_cast.mpr hp.two_le; linarith
        field_simp [hp_ne, hp1_ne]; ring
      rw [hprime_I (Nat.nth Nat.Prime j) (hp_nth j), hprime_I pk (hp_nth (m + t - 1))]
      have hle_nat : Nat.nth Nat.Prime j ≤ pk := hmono_nth.monotone (by omega)
      have hq_pos : (0 : ℚ) < (Nat.nth Nat.Prime j : ℚ) := Nat.cast_pos.mpr (hp_nth j).pos
      linarith [one_div_le_one_div_of_le hq_pos (Nat.cast_le (α := ℚ).mpr hle_nat)]
    have hpk_I_pos : (0 : ℚ) < pk.abundancyIndex := by
      have h1 := (hp_nth (m + t - 1)).abundancyIndex_pow_eq_sub_div 1
      rw [pow_one] at h1
      dsimp only [pk]; rw [h1, pow_one]
      have : (2 : ℚ) ≤ (Nat.nth Nat.Prime (m + t - 1) : ℚ) :=
        Nat.ofNat_le_cast.mpr (hp_nth (m + t - 1)).two_le
      have hnum : (0 : ℚ) < (Nat.nth Nat.Prime (m + t - 1) : ℚ) ^ (1 + 1) - 1 := by
        rw [show (1 + 1 : ℕ) = 2 by rfl]; nlinarith
      have hden : (0 : ℚ) < (Nat.nth Nat.Prime (m + t - 1) : ℚ) *
          ((Nat.nth Nat.Prime (m + t - 1) : ℚ) - 1) := by nlinarith
      exact div_pos hnum hden
    have hdiv_q_le : (n / Nat.nth Nat.Prime j).abundancyIndex ≤ (n / pk).abundancyIndex := by
      have hnn : (0 : ℚ) ≤ (n / Nat.nth Nat.Prime j).abundancyIndex := by
        rw [Nat.abundancyIndex_eq_sigma_one_div]; positivity
      nlinarith
    exact lt_of_le_of_lt hdiv_q_le hpk_lt2
  have hn_odd : Odd n := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn_pos.ne'⟩
    rw [hpf] at h2_mem
    obtain ⟨j, hj, hj_eq⟩ := mem_image.mp h2_mem
    have hj1 := (mem_Ico.mp hj).1
    have hgt : 2 < Nat.nth Nat.Prime j := by
      rw [← Nat.nth_prime_zero_eq_two]; exact hmono_nth (by omega)
    omega
  have hcard : n.primeFactors.card = t := by
    rw [hn_fin, card_primeFactors_prod_prime_pow hp_fin hmono_fin.injective (fun _ ↦ le_rfl)]
  have ht3 : 3 ≤ t := by
    have := Nat.three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex hn_odd
      hprim.two_le_abundancyIndex
    omega
  have hrad_eq : radical n = n := by
    rw [hn_fin, radical_prod_prime_pow hp_fin hmono_fin.injective (fun _ ↦ le_rfl)]
    refine prod_congr rfl fun i _ ↦ (pow_one _).symm
  have hminFac : n.minFac = Nat.nth Nat.Prime m := by
    rw [hn_fin, minFac_prod_prime_pow (by omega : 0 < t) hp_fin hmono_fin (fun _ ↦ le_rfl)]
    simp
  have hgreatest : n.greatestPrimeFactor = Nat.nth Nat.Prime (m + t - 1) := by
    rw [hn_fin, greatestPrimeFactor_prod_prime_pow (by omega : 0 < t) hp_fin hmono_fin
      (fun _ ↦ le_rfl)]
    simp [Nat.add_sub_assoc ht_pos]
  -- Verify Equation (14): p_k^2 < radical n
  have hEq14 : SatisfiesSmallGreatestPrime n := by
    rw [satisfiesSmallGreatestPrime_iff_sq_lt]
    refine ⟨hn_pos, ?_⟩
    rw [hgreatest, hrad_eq]
    set pk : ℕ := Nat.nth Nat.Prime (m + t - 1)
    set pprev : ℕ := Nat.nth Nat.Prime (m + t - 2)
    have hpk_le : pk ≤ 2 * pprev := by
      have : m + t - 1 = (m + t - 2) + 1 := by omega
      dsimp only [pk, pprev]; rw [this]; exact nth_prime_succ_le_two_mul (m + t - 2)
    have hpm_ge3 : 3 ≤ Nat.nth Nat.Prime m := by
      rw [← Nat.nth_prime_one_eq_three]; exact hmono_nth.monotone hm1
    have hpk_lt_pair : pk < Nat.nth Nat.Prime m * pprev := by
      have hpprev_pos : 0 < pprev := (hp_nth (m + t - 2)).pos
      nlinarith
    have hpair_le : Nat.nth Nat.Prime m * pprev ≤ consecPrimeProd m (t - 1) := by
      rw [consecPrimeProd]
      have hne : m ≠ m + t - 2 := by omega
      have hsub : ({m, m + t - 2} : Finset ℕ) ⊆ Ico m (m + (t - 1)) := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact mem_Ico.mpr ⟨by omega, by omega⟩
      have hle := prod_le_prod_of_subset_of_one_le (f := Nat.nth Nat.Prime) hsub
        (fun i _ _ ↦ (hp_nth i).one_le)
      rwa [prod_pair hne] at hle
    have hn_split : n = consecPrimeProd m (t - 1) * pk := by
      rw [show n = consecPrimeProd m t from rfl, consecPrimeProd, consecPrimeProd,
        show m + t = (m + (t - 1)) + 1 by omega, prod_Ico_succ_top (by omega)]
      dsimp only [pk]
      rw [show m + (t - 1) = m + t - 1 by omega]
    rw [hn_split, sq]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hpk_lt_pair hpair_le) (hp_nth (m + t - 1)).pos
  -- Verify Equation (15): p_1^2 < (t + 2 + p_1) * (p_k - 1)
  have hEq15 : SatisfiesSmallComponentRelGreatest n := by
    rw [satisfiesSmallComponentRelGreatest_def]
    refine ⟨hn_pos, Nat.nth Nat.Prime m, ?_, ?_⟩
    · rw [hpf]; exact mem_image.mpr ⟨m, mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
    · rw [hfac m (mem_Ico.mpr ⟨le_rfl, by omega⟩), hcard, hminFac, hgreatest]
      have hpm_lt_pk : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + t - 1) :=
        hmono_nth (by omega)
      have hpm_pos : 0 < Nat.nth Nat.Prime m := (hp_nth m).pos
      rw [show (1 + 1 : ℕ) = 2 by rfl, sq]
      exact Nat.mul_lt_mul_of_lt_of_le
        (by omega : Nat.nth Nat.Prime m < t + 2 + Nat.nth Nat.Prime m)
        (by omega : Nat.nth Nat.Prime m ≤ Nat.nth Nat.Prime (m + t - 1) - 1)
        (by omega : 0 < Nat.nth Nat.Prime (m + t - 1) - 1)
  -- Verify squarefree and M < n
  have hsqf : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hpr hpp
    have hp_mem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans (dvd_mul_left p p) hpp, hn_pos.ne'⟩
    rw [hpf] at hp_mem
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp_mem
    have hfac1 := hfac j hj
    have hge2 : 2 ≤ n.factorization (Nat.nth Nat.Prime j) :=
      (hpr.pow_dvd_iff_le_factorization hn_pos.ne').mp (by rwa [sq])
    omega
  have hM_lt_n : M < n := by
    have hpm_gt : m < Nat.nth Nat.Prime m := by
      have h1 : ∀ k, k + 2 ≤ Nat.nth Nat.Prime k := fun k ↦ by
        induction k with
        | zero => rw [Nat.nth_prime_zero_eq_two]
        | succ k ih =>
          have := hmono_nth (Nat.lt_succ_self k)
          rw [Nat.succ_eq_add_one] at this
          omega
      have := h1 m
      omega
    have hpm_le_n : Nat.nth Nat.Prime m ≤ n := by
      have hmem : Nat.nth Nat.Prime m ∈ n.primeFactors := by
        rw [hpf]; exact mem_image.mpr ⟨m, mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
      exact Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hmem)
    omega
  exact ⟨n, mem_setD_iff.mpr ⟨mem_setCOdd_iff.mpr ⟨hn_odd, hprim⟩, hEq14, hEq15⟩, hsqf, hM_lt_n⟩

/-- **Section 3 (`main.tex:384`)**: the set $D$ of odd primitive non-deficient numbers satisfying
both Equations (14) and (15) is infinite. -/
theorem infinite_setD : setD.Infinite :=
  Set.infinite_of_forall_exists_gt fun M ↦ by
    obtain ⟨n, hnD, _, hgt⟩ := exists_squarefree_mem_setD_gt M
    exact ⟨n, hnD, hgt⟩

end InfinitudeOfD

end Papers.arxiv_2005_12115
