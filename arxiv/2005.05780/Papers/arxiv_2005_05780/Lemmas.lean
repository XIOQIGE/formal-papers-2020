module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "On uniqueness of two
   meromorphic functions sharing three sets with finite weights", arXiv:2005.05780v1,
   https://arxiv.org/abs/2005.05780v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_05780.Defs

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Section 2 Lemmas and Case 1 Reduction for Three-Set Weighted Uniqueness

This module establishes the Nevanlinna-theoretic lemmas of Section 2 of Ahamed's paper together
with the Case 1 contradiction (`Papers.arxiv_2005_05780.theorem_1_2_case1_contra`) used in
the proof of the main uniqueness theorem (`Papers.arxiv_2005_05780.lem2_1` through `lem2_5`).

## Main declarations

* `Papers.arxiv_2005_05780.valiron_mohonko_poly`, `Papers.arxiv_2005_05780.lem2_1`
* `Papers.arxiv_2005_05780.lem2_2`, `Papers.arxiv_2005_05780.lem2_2_ge_one`
* `Papers.arxiv_2005_05780.isSmallError_of_share_S2_S3`,
  `Papers.arxiv_2005_05780.isSmallError_symm_of_share_S2_S3`
* `Papers.arxiv_2005_05780.lem2_3`,
  `Papers.arxiv_2005_05780.meromorphicOrderAt_hyperbolicLogDerivDiff_nonneg_of_pole_eq`
* `Papers.arxiv_2005_05780.lem2_4`, `Papers.arxiv_2005_05780.lem2_5`
* `Papers.arxiv_2005_05780.auxH_eq_zero_of_auxPsi_eq_zero`,
  `Papers.arxiv_2005_05780.theorem_1_2_case1_contra`

## Source correspondence

* `main.tex` (`arXiv:2005.05780v1`):
  - Section 2, Lemmas 2.1–2.5 (–): `valiron_mohonko_poly`,
    `lem2_1`–`lem2_5`.
  - Section 3, Theorem 1.1 (, Case 1): `auxH_eq_zero_of_auxPsi_eq_zero`,
    `theorem_1_2_case1_contra`.

## Formalization Notes

* Lemma 2.1 (, `arXiv:2005.05780v1`, Section 2): the compiled LaTeX writes the
  numerator and denominator sums starting at index `1` (`\sum_{i=1}^n a_i h^i /
  \sum_{j=1}^m b_j h^j`) and refers to an irreducible rational function in `g` rather than `h`.
  General rational functions can have nonzero constant terms, so `lem2_1` indexes `0..n` and `0..m`
  with `IsCoprime` numerator and denominator polynomials in `h`.
* Lemma 2.3 (, `arXiv:2005.05780v1`, Section 2): the compiled statement omits the
  sharing hypothesis `E_f(S_1, 0) = E_g(S_1, 0)` (and `b ≠ 0`, so `δ ≠ 0`), even though the proof
  invokes `E_f(S_1, 0) = E_g(S_1, 0)` at `main.tex:190` to deduce `Ψ(z₀) = 0` in `(2.5)`.
  `lem2_3` makes `hb : b ≠ 0` and `ShareSetWithWeight f g (S1 a b n) 0` explicit;
  see `README.md#formalization-notes` and `errata_lem2_3_missing_S1_counterexample`.
-/

@[expose] public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology ValueDistribution

namespace Papers.arxiv_2005_05780

/-! ### Section 2: Valiron--Mohon'ko, Auxiliary Estimates, and External Uniqueness Lemmas -/

section Section2Lemmas

/-- Valiron--Mohon'ko rational characteristic identity in polynomial form: for nonzero coprime
polynomials `P, Q : Polynomial ℂ` and non-codiscretely-constant meromorphic `h : ℂ → ℂ`,
`characteristic (fun z ↦ P.eval (h z) / Q.eval (h z)) ⊤ r - max P.natDegree Q.natDegree * T(r, h)`
is `IsSmallError h`. -/
theorem valiron_mohonko_poly {P Q : Polynomial ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) {h : ℂ → ℂ} (hh : Meromorphic h)
    (hnh : ¬ ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ValueDistribution.IsSmallError h (fun r ↦
      ValueDistribution.characteristic (fun z ↦ P.eval (h z) / Q.eval (h z)) ⊤ r -
        (max P.natDegree Q.natDegree : ℝ) * ValueDistribution.characteristic h ⊤ r) :=
  ValueDistribution.IsSmallError.of_isBigO_one_of_not_const hh hnh
    (ValueDistribution.isBigO_characteristic_polynomial_div_comp_sub_of_coprime
      hP hQ hcop hh hnh)

private lemma natDegree_sum_range_succ {n : ℕ} {a : ℕ → ℂ} (han : a n ≠ 0) :
    (∑ i ∈ Finset.range (n + 1), Polynomial.C (a i) * Polynomial.X ^ i).natDegree = n := by
  let P : Polynomial ℂ := ∑ i ∈ Finset.range (n + 1), Polynomial.C (a i) * Polynomial.X ^ i
  have hP_le : P.natDegree ≤ n := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i hi ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (a i) i).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hcoeff : P.coeff n = a n := by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hne
      simp [hne.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem
  have hge : n ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (hcoeff.symm ▸ han)
  exact le_antisymm hP_le hge

/-- Repaired Valiron--Mohon'ko rational characteristic identity (`0..n`, `0..m` irreducible
rational function): for nonzero leading coefficients `a n ≠ 0`, `b m ≠ 0`, coprime numerator and
denominator polynomials, and non-codiscretely-constant meromorphic `h : ℂ → ℂ`,
`characteristic (R ∘ h) ⊤ r - max n m * characteristic h ⊤ r` is `IsSmallError h`. -/
theorem lem2_1 {n m : ℕ} {a b : ℕ → ℂ} (han : a n ≠ 0) (hbm : b m ≠ 0)
    (hcop : IsCoprime
      (∑ i ∈ Finset.range (n + 1), Polynomial.C (a i) * Polynomial.X ^ i)
      (∑ j ∈ Finset.range (m + 1), Polynomial.C (b j) * Polynomial.X ^ j))
    {h : ℂ → ℂ} (hh : Meromorphic h)
    (hnh : ¬ ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ValueDistribution.IsSmallError h (fun r ↦
      ValueDistribution.characteristic
        (fun z ↦ (∑ i ∈ Finset.range (n + 1), a i * h z ^ i) /
          (∑ j ∈ Finset.range (m + 1), b j * h z ^ j)) ⊤ r -
        (max n m : ℝ) * ValueDistribution.characteristic h ⊤ r) := by
  let P : Polynomial ℂ := ∑ i ∈ Finset.range (n + 1), Polynomial.C (a i) * Polynomial.X ^ i
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (m + 1), Polynomial.C (b j) * Polynomial.X ^ j
  have hdegP : P.natDegree = n := natDegree_sum_range_succ han
  have hdegQ : Q.natDegree = m := natDegree_sum_range_succ hbm
  have hP0 : P ≠ 0 := fun h0 ↦ han <| by
    have := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) h0
    dsimp only [P] at this
    rw [← Polynomial.lcoeff_apply, map_sum] at this
    simp only [Polynomial.lcoeff_apply] at this
    rw [Finset.sum_eq_single n
      (fun i _ hne ↦ by simp [hne.symm])
      (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hm)] at this
    simpa using this
  have hQ0 : Q ≠ 0 := fun h0 ↦ hbm <| by
    have := congrArg (fun p : Polynomial ℂ ↦ p.coeff m) h0
    dsimp only [Q] at this
    rw [← Polynomial.lcoeff_apply, map_sum] at this
    simp only [Polynomial.lcoeff_apply] at this
    rw [Finset.sum_eq_single m
      (fun j _ hne ↦ by simp [hne.symm])
      (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm)] at this
    simpa using this
  have heval : (fun z ↦ P.eval (h z) / Q.eval (h z)) =
      fun z ↦ (∑ i ∈ Finset.range (n + 1), a i * h z ^ i) /
        (∑ j ∈ Finset.range (m + 1), b j * h z ^ j) := by
    ext z
    change Polynomial.evalRingHom (h z) P / Polynomial.evalRingHom (h z) Q = _
    dsimp only [P, Q]
    simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  have hvm := valiron_mohonko_poly hP0 hQ0 hcop hh hnh
  rw [heval, hdegP, hdegQ] at hvm
  exact hvm

/-- Common simple `1`-point counting bound for `auxF`: whenever `auxH a b c n f g` is not
codiscretely zero, `sharedSimpleCounting F G 1 r = sharedSimpleCounting G F 1 r ≤
logCounting H ⊤ r + S₁ r + S₂ r` with `IsSmallError F S₁` and `IsSmallError G S₂`. The
weight-`q` sharing assumption in the source statement is omitted here because it is unneeded for
common simple `1`-points (`lem2_2_ge_one` specializes to `filteredLogCounting` when `1 ≤ q`). -/
theorem lem2_2 {a b c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hH : ¬ (auxH a b c n f g =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ,
      ValueDistribution.IsSmallError (auxF a b c n f) S₁ ∧
      ValueDistribution.IsSmallError (auxF a b c n g) S₂ ∧
      ∀ r : ℝ, 1 ≤ r →
        ValueDistribution.sharedSimpleCounting (auxF a b c n f) (auxF a b c n g) (1 : ℂ) r =
          ValueDistribution.sharedSimpleCounting (auxF a b c n g) (auxF a b c n f) (1 : ℂ) r ∧
        ValueDistribution.sharedSimpleCounting (auxF a b c n f) (auxF a b c n g) (1 : ℂ) r ≤
          ValueDistribution.logCounting (auxH a b c n f g) ⊤ r + S₁ r + S₂ r := by
  let F := auxF a b c n f
  let G := auxF a b c n g
  let H := auxH a b c n f g
  have hF : Meromorphic F := meromorphic_auxF a b c n hf
  have hG : Meromorphic G := meromorphic_auxF a b c n hg
  have hnF := not_const_auxF ha b hc hn hf hnf
  have hnG := not_const_auxF ha b hc hn hg hng
  have hHm : Meromorphic H := by
    rw [show H = hyperbolicLogDerivDiff F G from funext fun z ↦ auxH_def a b c n f g z]
    exact meromorphic_hyperbolicLogDerivDiff hF hG
  have hH_ntop : ∀ z : ℂ, meromorphicOrderAt H z ≠ ⊤ := fun z htop ↦
    hH (hHm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  have hdiv_le : sharedSimpleDivisor F G (1 : ℂ) ≤ (divisor H univ)⁺ := fun z ↦ by
    rw [sharedSimpleDivisor_apply]
    split_ifs with h1
    · have hpos : 0 < meromorphicOrderAt H z := by
        rw [show H = hyperbolicLogDerivDiff F G from funext fun w ↦ auxH_def a b c n f g w]
        exact meromorphicOrderAt_hyperbolicLogDerivDiff_pos_of_simple_one h1.1 h1.2
      rw [Function.locallyFinsuppWithin.posPart_apply, divisor_apply hHm.meromorphicOn (mem_univ z)]
      cases ho : meromorphicOrderAt H z with
      | top => exact absurd ho (hH_ntop z)
      | coe m =>
        have hm : (1 : ℤ) ≤ m := by
          have := WithTop.coe_lt_coe.mp (ho ▸ hpos)
          omega
        rw [WithTop.untop₀_coe]
        exact hm.trans (le_posPart m)
    · rw [Function.locallyFinsuppWithin.posPart_apply]
      exact posPart_nonneg _
  obtain ⟨CH, hCH_nn, hCH⟩ := exists_logCounting_le_characteristic_add_const hHm 0
  obtain ⟨S₁, S₂, hS₁, hS₂, hprox⟩ :=
    proximity_hyperbolicLogDerivDiff_le_isSmallError hF hG hnF hnG
  refine ⟨fun r ↦ S₁ r + CH, S₂,
    hS₁.add (IsSmallError.of_const_of_not_const hF hnF CH), hS₂, fun r hr ↦ ?_⟩
  refine ⟨sharedSimpleCounting_symm F G (1 : ℂ) r, ?_⟩
  have hN_le : sharedSimpleCounting F G (1 : ℂ) r ≤ logCounting H 0 r := by
    rw [sharedSimpleCounting_def, logCounting_zero]
    exact Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  have hfmt := hCH r hr
  have hchar_def : characteristic H ⊤ r = proximity H ⊤ r + logCounting H ⊤ r := rfl
  have hprox_r : proximity H ⊤ r ≤ S₁ r + S₂ r := by
    rw [show H = hyperbolicLogDerivDiff F G from funext fun z ↦ auxH_def a b c n f g z]
    exact hprox r
  linarith

/-- Filtered simple `1`-point counting bound for `auxF` when `auxF f` and `auxF g` share `1`
with weight `1 ≤ q`. -/
theorem lem2_2_ge_one {a b c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    {q : ℕ} (hq : 1 ≤ q) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare : ValueDistribution.ShareValueWithWeight (auxF a b c n f) (auxF a b c n g) (1 : ℂ) q)
    (hH : ¬ (auxH a b c n f g =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ,
      ValueDistribution.IsSmallError (auxF a b c n f) S₁ ∧
      ValueDistribution.IsSmallError (auxF a b c n g) S₂ ∧
      ∀ r : ℝ, 1 ≤ r →
        ValueDistribution.filteredLogCounting (auxF a b c n f) (1 : ℂ) (· = 1) r =
          ValueDistribution.filteredLogCounting (auxF a b c n g) (1 : ℂ) (· = 1) r ∧
        ValueDistribution.filteredLogCounting (auxF a b c n f) (1 : ℂ) (· = 1) r ≤
          ValueDistribution.logCounting (auxH a b c n f g) ⊤ r + S₁ r + S₂ r := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hbd⟩ := lem2_2 ha hc hn hf hg hnf hng hH
  have hq' : (1 : ℕ∞) ≤ (q : ℕ∞) := by exact_mod_cast hq
  refine ⟨S₁, S₂, hS₁, hS₂, fun r hr ↦ ?_⟩
  obtain ⟨hsym, hle⟩ := hbd r hr
  have hsf := sharedSimpleCounting_eq_filteredLogCounting_of_shareValueWithWeight hq' hshare r
  have hsg := sharedSimpleCounting_eq_filteredLogCounting_of_shareValueWithWeight hq'
    (shareValueWithWeight_symm hshare) r
  rw [hsf] at hsym hle
  rw [hsg] at hsym
  exact ⟨hsym, hle⟩

private lemma isSmallError_of_share_S2_S3_forward {a b c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable) {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g S3 (n - 2)) :
    ∀ {S : ℝ → ℝ}, ValueDistribution.IsSmallError f S → ValueDistribution.IsSmallError g S := by
  let F := auxF a b c n f
  let G := auxF a b c n g
  have hG : Meromorphic G := meromorphic_auxF a b c n hg
  let s : Finset (WithTop ℂ) := insert ⊤ (S2Finset a b c n)
  have hcard : s.card = n + 1 := by
    rw [Finset.card_insert_of_notMem (top_notMem_S2Finset a b c n),
      S2Finset_card ha (b := b) (c := c) (n := n) (by omega) hsep]
  obtain ⟨S_smt, hS_smt, hsmt⟩ := second_main_theorem_meromorphic hf hnf s
  have hshF : ShareValueWithWeight F G (1 : ℂ) n :=
    (shareSetWithWeight_S2_iff_shareValueWithWeight_auxF ha hc (by omega) hsep hf hg n).mp hshare2
  have hsh3 : ShareValueWithWeight f g ⊤ (n - 2) := (shareSetWithWeight_S3_iff f g _).mp hshare3
  obtain ⟨CG, _, hCG⟩ := exists_logCounting_le_characteristic_add_const hG (1 : ℂ)
  obtain ⟨Cval, hCval⟩ :=
    (isBigO_characteristic_auxF_sub ha b hc (n := n) (by omega) hg).bound
  obtain ⟨E_smt, hE_smt, hS_smt_bd⟩ := (isSmallError_def f S_smt).mp hS_smt
  have hT_lim := tendsto_characteristic_top_atTop hg hng
  let C_tot : ℝ := CG + Cval
  have hbd_f : ∀ᶠ r in atTop, r ∉ E_smt →
      characteristic f ⊤ r ≤ (n + 2 : ℝ) * characteristic g ⊤ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hCval,
      hT_lim.eventually_ge_atTop (max C_tot 0), hS_smt_bd (1 / 2) (by norm_num)]
      with r hr1 hrC hrT hrS hrE
    have hsmt_r := hsmt r hr1
    have hcard_r : ((s.card : ℝ) - 2) = (n : ℝ) - 1 := by
      rw [hcard]; push_cast; ring
    have hsum : ∑ α ∈ s, truncatedLogCounting f α r =
        truncatedLogCounting f ⊤ r + truncatedLogCounting F (1 : ℂ) r := by
      dsimp only [s]
      rw [Finset.sum_insert (top_notMem_S2Finset a b c n),
        sum_truncatedLogCounting_S2Finset_eq ha hc (by omega) hsep hf r]
    rw [hcard_r, hsum] at hsmt_r
    have hF_eq : truncatedLogCounting F (1 : ℂ) r = truncatedLogCounting G (1 : ℂ) r := by
      rw [truncatedLogCounting_eq_of_shareValueWithWeight hshF]
    have htop_eq : truncatedLogCounting f ⊤ r = truncatedLogCounting g ⊤ r := by
      rw [truncatedLogCounting_eq_of_shareValueWithWeight hsh3]
    have hG_le : truncatedLogCounting G (1 : ℂ) r ≤ characteristic G ⊤ r + CG :=
      (truncatedLogCounting_le hr1).trans (hCG r hr1)
    have htop_le : truncatedLogCounting g ⊤ r ≤ characteristic g ⊤ r :=
      (truncatedLogCounting_le hr1).trans (le_add_of_nonneg_left (proximity_nonneg r))
    rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hrC
    have hCG_le : characteristic G ⊤ r ≤ (n : ℝ) * characteristic g ⊤ r + Cval := by
      linarith [(abs_le.mp hrC).2]
    have hS_le : S_smt r ≤ (1 / 2 : ℝ) * characteristic f ⊤ r := (abs_le.mp (hrS hrE)).2
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hCtot_le : C_tot ≤ characteristic g ⊤ r := (le_max_left C_tot 0).trans hrT
    have hlhs_le : ((n : ℝ) - 3 / 2) * characteristic f ⊤ r ≤
        ((n : ℝ) + 2) * characteristic g ⊤ r := by dsimp only [C_tot] at hCtot_le; linarith
    have hf_le : (3 / 2 : ℝ) * characteristic f ⊤ r ≤ ((n : ℝ) + 2) * characteristic g ⊤ r := by
      nlinarith [characteristic_nonneg hr1 (f := f) (a := ⊤)]
    linarith [characteristic_nonneg hr1 (f := f) (a := ⊤)]
  exact fun {S} hS ↦ ValueDistribution.IsSmallError.of_characteristic_le_mul
    (by positivity : (0 : ℝ) < (n : ℝ) + 2) ⟨E_smt, hE_smt, hbd_f⟩ hS

/-- Small-error transfer under `ShareSetWithWeight f g (S2 a b c n) n` and
`ShareSetWithWeight f g S3 (n - 2)`: any `IsSmallError g S` is also `IsSmallError f S`. -/
theorem isSmallError_of_share_S2_S3 {a b c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (hsep : (polyP a b c n).Separable) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g S3 (n - 2)) :
    ∀ {S : ℝ → ℝ}, ValueDistribution.IsSmallError g S → ValueDistribution.IsSmallError f S :=
  isSmallError_of_share_S2_S3_forward ha hc hn hsep hg hf hng hnf
    (shareSetWithWeight_symm hshare2) (shareSetWithWeight_symm hshare3)

/-- Symmetric small-error equivalence under `ShareSetWithWeight f g (S2 a b c n) n` and
`ShareSetWithWeight f g S3 (n - 2)`. -/
theorem isSmallError_symm_of_share_S2_S3 {a b c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable) {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g S3 (n - 2)) (S : ℝ → ℝ) :
    ValueDistribution.IsSmallError f S ↔ ValueDistribution.IsSmallError g S :=
  ⟨isSmallError_of_share_S2_S3 ha hc hn hsep hg hf hng hnf
      (shareSetWithWeight_symm hshare2) (shareSetWithWeight_symm hshare3),
    isSmallError_of_share_S2_S3 ha hc hn hsep hf hg hnf hng hshare2 hshare3⟩

private lemma meromorphicOrderAt_logDeriv_sub_one_nonneg_of_zero {u : ℂ → ℂ} (hu : Meromorphic u)
    (hnu : ¬ ∃ w : ℂ, u =ᶠ[codiscrete ℂ] fun _ ↦ w) {z : ℂ}
    (h1 : valueMultiplicity u (1 : ℂ) z = 0) (hp : poleMultiplicity u z = 0) :
    0 ≤ meromorphicOrderAt (logDeriv fun w ↦ u w - 1) z := by
  have hntop : meromorphicOrderAt (fun w ↦ u w - 1) z ≠ ⊤ := fun htop ↦
    hnu ⟨1, ((hu.fun_sub (Meromorphic.const 1)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      |>.mp ⟨z, htop⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩
  have hu_nn : 0 ≤ meromorphicOrderAt u z := by
    rw [poleMultiplicity_def, divisor_apply hu.meromorphicOn (mem_univ z)] at hp
    cases ho : meromorphicOrderAt u z with
    | top => exact le_top
    | coe m => rw [ho, WithTop.untop₀_coe] at hp; exact WithTop.coe_le_coe.mpr (by omega)
  have hsub_nn : 0 ≤ meromorphicOrderAt (fun w ↦ u w - 1) z := by
    rw [show (fun w ↦ u w - 1) = u + fun _ ↦ (-1 : ℂ) from funext fun w ↦ sub_eq_add_neg _ _]
    exact (le_min hu_nn analyticAt_const.meromorphicOrderAt_nonneg).trans
      (meromorphicOrderAt_add (hu z) (MeromorphicAt.const (-1) z))
  have hord0 : meromorphicOrderAt (fun w ↦ u w - 1) z = 0 := by
    cases ho : meromorphicOrderAt (fun w ↦ u w - 1) z with
    | top => exact absurd ho hntop
    | coe m =>
      have hm_nn : 0 ≤ m := WithTop.coe_le_coe.mp (ho ▸ hsub_nn)
      rcases eq_or_lt_of_le hm_nn with rfl | hm_pos
      · rfl
      · rw [valueMultiplicity_coe,
          divisor_apply (hu.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z),
          ho, WithTop.untop₀_coe] at h1
        omega
  exact meromorphicOrderAt_logDeriv_nonneg ((hu z).fun_sub (MeromorphicAt.const 1 z)) hord0

private lemma meromorphicOrderAt_logDeriv_auxF_sub_one_pos_of_S1 {a b c : ℂ} (ha : a ≠ 0)
    (hc : c ≠ 0) {n : ℕ} (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable) {u : ℂ → ℂ}
    (hu : Meromorphic u) {z : ℂ}
    (hS1 : 0 < valueMultiplicity u 0 z ∨ 0 < valueMultiplicity u (deltaParam a b n : ℂ) z) :
    0 < meromorphicOrderAt
      (fun w ↦ deriv (auxF a b c n u) w / (auxF a b c n u w - 1)) z := by
  have hu_nn : 0 ≤ meromorphicOrderAt u z := by
    by_contra! hneg
    have hsub_lt : ∀ α : ℂ, meromorphicOrderAt (fun w ↦ u w - α) z = meromorphicOrderAt u z :=
      fun α ↦ by
        rw [show (fun w ↦ u w - α) = u + fun _ ↦ -α from funext fun w ↦ sub_eq_add_neg _ _]
        exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-α) z)
          (hneg.trans_le analyticAt_const.meromorphicOrderAt_nonneg)
    have hneg_zero : ∀ α : ℂ, valueMultiplicity u (α : WithTop ℂ) z = 0 := fun α ↦ by
      rw [valueMultiplicity_coe,
        divisor_apply (hu.fun_sub (Meromorphic.const α)).meromorphicOn (mem_univ z), hsub_lt α]
      cases ho : meromorphicOrderAt u z with
      | top => simp [ho] at hneg
      | coe m =>
        have := WithTop.coe_lt_coe.mp (ho ▸ hneg)
        rw [WithTop.untop₀_coe]; omega
    rcases hS1 with h0 | hd
    · exact absurd h0 (by rw [← WithTop.coe_zero, hneg_zero 0]; exact Nat.not_lt_zero _)
    · exact absurd hd (by rw [hneg_zero (deltaParam a b n)]; exact Nat.not_lt_zero _)
  let u₀ := toMeromorphicNFAt u z
  have hu₀_an : AnalyticAt ℂ u₀ z :=
    (hu z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hu_nn
  have hu₀_eq : u =ᶠ[𝓝[≠] z] u₀ := (hu z).eq_nhdsNE_toMeromorphicNFAt
  have hu₀_val : u₀ z = 0 ∨ u₀ z = deltaParam a b n := by
    have hval_eq : ∀ α : ℂ, 0 < valueMultiplicity u (α : WithTop ℂ) z → u₀ z = α := by
      intro α hα
      have hsub_eq : (fun w ↦ u w - α) =ᶠ[𝓝[≠] z] fun w ↦ u₀ w - α :=
        hu₀_eq.mono fun w hw ↦ by dsimp only; rw [hw]
      have hpos : 0 < meromorphicOrderAt (fun w ↦ u₀ w - α) z := by
        rw [valueMultiplicity_coe,
          divisor_apply (hu.fun_sub (Meromorphic.const α)).meromorphicOn (mem_univ z)] at hα
        rw [← meromorphicOrderAt_congr hsub_eq]
        cases ho : meromorphicOrderAt (fun w ↦ u w - α) z with
        | top => exact WithTop.coe_lt_top 0
        | coe m =>
          rw [ho, WithTop.untop₀_coe] at hα
          exact WithTop.coe_pos.mpr (by omega)
      exact sub_eq_zero.mp (tendsto_nhds_unique
        (hu₀_an.sub analyticAt_const).continuousAt.continuousWithinAt.tendsto
        (tendsto_zero_of_meromorphicOrderAt_pos hpos))
    rcases hS1 with h0 | hd
    · exact Or.inl (hval_eq 0 h0)
    · exact Or.inr (hval_eq (deltaParam a b n) hd)
  have hP_ne0 : (polyP a b c n).eval (u₀ z) ≠ 0 := by
    rcases hu₀_val with hz0 | hzd
    · rw [hz0, polyP_eval_zero a b c (by omega)]; exact hc
    · rw [hzd]; exact polyP_eval_deltaParam_ne_zero ha (by omega) hsep
  have hP'_eq0 : (polyP a b c n).derivative.eval (u₀ z) = 0 := by
    rw [polyP_derivative_eq ha b c (by omega)]
    rcases hu₀_val with hz0 | hzd
    · simp [hz0, zero_pow (by omega : n - 2 ≠ 0)]
    · simp [hzd]
  have hF₀_eq : (fun w ↦ auxF a b c n u₀ w - 1) = fun w ↦ (polyP a b c n).eval (u₀ w) / (-c) := by
    ext w; exact auxF_sub_one_eq a b hc (by omega) u₀ w
  have hd_F₀ : deriv (auxF a b c n u₀) =ᶠ[𝓝 z]
      fun w ↦ (polyP a b c n).derivative.eval (u₀ w) * deriv u₀ w / (-c) := by
    filter_upwards [hu₀_an.eventually_analyticAt] with w hwu
    rw [show deriv (auxF a b c n u₀) w = deriv (fun y ↦ auxF a b c n u₀ y - 1) w from
      (deriv_sub_const 1).symm, hF₀_eq]
    have hP_deriv : HasDerivAt (fun y ↦ (polyP a b c n).eval (u₀ y))
        ((polyP a b c n).derivative.eval (u₀ w) * deriv u₀ w) w :=
      ((polyP a b c n).hasDerivAt (u₀ w)).comp w hwu.differentiableAt.hasDerivAt
    exact (hP_deriv.div_const (-c)).deriv
  let R : ℂ → ℂ := fun w ↦
    (polyP a b c n).derivative.eval (u₀ w) * deriv u₀ w / (polyP a b c n).eval (u₀ w)
  have hR_an : AnalyticAt ℂ R z :=
    ((hu₀_an.aeval_polynomial (polyP a b c n).derivative).mul hu₀_an.deriv).div
      (hu₀_an.aeval_polynomial (polyP a b c n)) hP_ne0
  have hR0 : R z = 0 := by simp [R, hP'_eq0]
  have hF_eq : (fun w ↦ deriv (auxF a b c n u) w / (auxF a b c n u w - 1)) =ᶠ[𝓝[≠] z] R := by
    have hF_congr : auxF a b c n u =ᶠ[𝓝[≠] z] auxF a b c n u₀ :=
      hu₀_eq.mono fun w hw ↦ by simp only [auxF_def, hw]
    filter_upwards [hd_F₀.filter_mono nhdsWithin_le_nhds, hF_congr,
      hF_congr.nhdsNE_deriv] with w hd0 hw hdw
    rw [hdw, hw, hd0, auxF_sub_one_eq a b hc (by omega) u₀ w]
    have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
    dsimp only [R]
    field_simp [hnc]
  have hR_pos : 0 < meromorphicOrderAt R z := by
    rw [hR_an.meromorphicOrderAt_eq]
    have hne0 := hR_an.analyticOrderAt_ne_zero.mpr hR0
    cases ho : analyticOrderAt R z with
    | top => exact WithTop.coe_lt_top 0
    | coe m =>
      rw [ho] at hne0
      have hm : 0 < m := Nat.pos_of_ne_zero (by simpa using hne0)
      simpa using (WithTop.coe_pos.mpr (Int.natCast_pos.mpr hm) :
        (0 : WithTop ℤ) < (m : ℤ))
  rwa [meromorphicOrderAt_congr hF_eq]

private lemma eq_of_min_natCast_eq_of_le {a b k : ℕ}
    (hmin : min (a : ℕ∞) ((k : ℕ∞) + 1) = min (b : ℕ∞) ((k : ℕ∞) + 1)) (ha : a ≤ k) : a = b := by
  have hmin_a : min (a : ℕ∞) ((k : ℕ∞) + 1) = (a : ℕ∞) :=
    min_eq_left (by exact_mod_cast (by omega : a ≤ k + 1))
  rw [hmin_a] at hmin
  by_cases hb : b ≤ k
  · have hmin_b : min (b : ℕ∞) ((k : ℕ∞) + 1) = (b : ℕ∞) :=
      min_eq_left (by exact_mod_cast (by omega : b ≤ k + 1))
    rw [hmin_b] at hmin
    exact_mod_cast hmin
  · have hge : (k : ℕ∞) + 1 ≤ (b : ℕ∞) := by exact_mod_cast (by omega : k + 1 ≤ b)
    rw [min_eq_right hge] at hmin
    have : a = k + 1 := by exact_mod_cast hmin
    omega

private lemma ge_of_min_natCast_eq_of_ge {a b k : ℕ}
    (hmin : min (a : ℕ∞) ((k : ℕ∞) + 1) = min (b : ℕ∞) ((k : ℕ∞) + 1)) (ha : k + 1 ≤ a) :
    k + 1 ≤ b := by
  have hmin_a : min (a : ℕ∞) ((k : ℕ∞) + 1) = (k : ℕ∞) + 1 :=
    min_eq_right (by exact_mod_cast ha)
  rw [hmin_a] at hmin
  have hle : (k : ℕ∞) + 1 ≤ (b : ℕ∞) := hmin ▸ min_le_left _ _
  exact_mod_cast hle

private lemma poleMultiplicity_auxPsi_le_sum {a b c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable) {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g S3 (n - 2)) (z : ℂ) :
    ValueDistribution.poleMultiplicity (auxPsi a b c n f g) z ≤
      (if n + 1 ≤ ValueDistribution.valueMultiplicity (auxF a b c n f) (1 : ℂ) z then 1 else 0) +
        (if n - 1 ≤ ValueDistribution.poleMultiplicity f z then 1 else 0) := by
  let F := auxF a b c n f
  let G := auxF a b c n g
  have hF : Meromorphic F := meromorphic_auxF a b c n hf
  have hG : Meromorphic G := meromorphic_auxF a b c n hg
  have hnF := not_const_auxF ha b hc hn hf hnf
  have hnG := not_const_auxF ha b hc hn hg hng
  have hshF : ShareValueWithWeight F G (1 : ℂ) n :=
    (shareSetWithWeight_S2_iff_shareValueWithWeight_auxF ha hc (by omega) hsep hf hg n).mp hshare2
  have hsh3 : ShareValueWithWeight f g ⊤ (n - 2) := (shareSetWithWeight_S3_iff f g _).mp hshare3
  have h1_iff : min (valueMultiplicity F (1 : ℂ) z : ℕ∞) ((n : ℕ∞) + 1) =
      min (valueMultiplicity G (1 : ℂ) z : ℕ∞) ((n : ℕ∞) + 1) := by
    simpa using shareValueWithWeight_iff.mp hshF z
  have hp_iff : min (poleMultiplicity f z : ℕ∞) (((n - 2 : ℕ) : ℕ∞) + 1) =
      min (poleMultiplicity g z : ℕ∞) (((n - 2 : ℕ) : ℕ∞) + 1) := by
    simpa [poleMultiplicity_def, ← valueMultiplicity_top] using shareValueWithWeight_iff.mp hsh3 z
  have hPsi_eq : auxPsi a b c n f g = logDerivDiff F G 1 := by
    ext w; exact auxPsi_def a b c n f g w
  rw [hPsi_eq]
  have hle1 : poleMultiplicity (logDerivDiff F G 1) z ≤ 1 :=
    poleMultiplicity_logDerivDiff_le_one hF hG 1 z
  by_cases hFn1 : n + 1 ≤ valueMultiplicity F (1 : ℂ) z
  · change poleMultiplicity (logDerivDiff F G 1) z ≤
      (if n + 1 ≤ valueMultiplicity F (1 : ℂ) z then 1 else 0) + _
    rw [ite_eq_left hFn1]
    omega
  · by_cases hfp : n - 1 ≤ poleMultiplicity f z
    · rw [ite_eq_left hfp]
      omega
    · have hF_eq : valueMultiplicity F (1 : ℂ) z = valueMultiplicity G (1 : ℂ) z :=
        eq_of_min_natCast_eq_of_le h1_iff (by omega)
      have hfp_eq : poleMultiplicity f z = poleMultiplicity g z :=
        eq_of_min_natCast_eq_of_le hp_iff (by omega)
      have hnn : 0 ≤ meromorphicOrderAt (logDerivDiff F G 1) z := by
        by_cases hF_pos : 0 < valueMultiplicity F (1 : ℂ) z
        · exact meromorphicOrderAt_logDerivDiff_nonneg_of_eq hF_pos hF_eq
        · by_cases hp_pos : 0 < poleMultiplicity f z
          · have hFp_pos : 0 < poleMultiplicity F z := by
              rw [valueMultiplicity_auxF_top_eq ha b hc hn hf z]
              exact Nat.mul_pos (by omega) hp_pos
            have hFp_eq : poleMultiplicity F z = poleMultiplicity G z := by
              rw [valueMultiplicity_auxF_top_eq ha b hc hn hf z,
                valueMultiplicity_auxF_top_eq ha b hc hn hg z, hfp_eq]
            exact meromorphicOrderAt_logDerivDiff_nonneg_of_pole_eq hFp_pos hFp_eq
          · have hF0 : valueMultiplicity F (1 : ℂ) z = 0 := Nat.eq_zero_of_not_pos hF_pos
            have hG0 : valueMultiplicity G (1 : ℂ) z = 0 := hF_eq ▸ hF0
            have hfp0 : poleMultiplicity f z = 0 := Nat.eq_zero_of_not_pos hp_pos
            have hgp0 : poleMultiplicity g z = 0 := hfp_eq ▸ hfp0
            have hFp0 : poleMultiplicity F z = 0 := by
              rw [valueMultiplicity_auxF_top_eq ha b hc hn hf z, hfp0, mul_zero]
            have hGp0 : poleMultiplicity G z = 0 := by
              rw [valueMultiplicity_auxF_top_eq ha b hc hn hg z, hgp0, mul_zero]
            have h1 := meromorphicOrderAt_logDeriv_sub_one_nonneg_of_zero hF hnF hF0 hFp0
            have h2 : 0 ≤ meromorphicOrderAt (fun w ↦ -logDeriv (fun y ↦ G y - 1) w) z := by
              rw [← meromorphicOrderAt_fun_neg]
              exact meromorphicOrderAt_logDeriv_sub_one_nonneg_of_zero hG hnG hG0 hGp0
            rw [show logDerivDiff F G 1 =
                (logDeriv fun y ↦ F y - 1) + fun w ↦ -logDeriv (fun y ↦ G y - 1) w
              from funext fun w ↦ by simp [logDerivDiff_def, logDeriv_apply, sub_eq_add_neg]]
            exact (le_min h1 h2).trans (meromorphicOrderAt_add
              ((hF z).fun_sub (MeromorphicAt.const 1 z)).logDeriv
              ((hG z).fun_sub (MeromorphicAt.const 1 z)).logDeriv.neg)
      have hp0 := poleMultiplicity_eq_zero_of_nonneg (meromorphic_logDerivDiff 1 hF hG) hnn
      omega

/-- Repaired critical-point counting estimate for `f`: under `S1` IM sharing, `S2` weight-`n`
sharing, `S3` weight-`(n - 2)` sharing, and `auxPsi ≠ᶠ 0`,
`N̄(r, 0, f) + N̄(r, δ, f) ≤ N̄(r, 1, F | ≥ n + 1) + N̄(r, ∞, f | ≥ n - 1) + S(r, f)`. -/
theorem lem2_3 {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (hsep : (polyP a b c n).Separable) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare1 : ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g S3 (n - 2))
    (hPsi : ¬ (auxPsi a b c n f g =ᶠ[codiscrete ℂ] 0)) :
    ∃ S : ℝ → ℝ, ValueDistribution.IsSmallError f S ∧
      ∀ r : ℝ, 1 ≤ r →
        ValueDistribution.truncatedLogCounting f 0 r +
          ValueDistribution.truncatedLogCounting f (deltaParam a b n : ℂ) r ≤
          ValueDistribution.reducedFilteredLogCounting (auxF a b c n f) (1 : ℂ) (n + 1 ≤ ·) r +
            ValueDistribution.reducedFilteredLogCounting f ⊤ (n - 1 ≤ ·) r + S r := by
  let F := auxF a b c n f
  let G := auxF a b c n g
  let Ψ := auxPsi a b c n f g
  have hF : Meromorphic F := meromorphic_auxF a b c n hf
  have hG : Meromorphic G := meromorphic_auxF a b c n hg
  have hnF := not_const_auxF ha b hc hn hf hnf
  have hnG := not_const_auxF ha b hc hn hg hng
  have hPsim : Meromorphic Ψ := by
    rw [show Ψ = logDerivDiff F G 1 from funext fun w ↦ auxPsi_def a b c n f g w]
    exact meromorphic_logDerivDiff 1 hF hG
  have hPsi_ntop : ∀ z : ℂ, meromorphicOrderAt Ψ z ≠ ⊤ := fun z htop ↦
    hPsi (hPsim.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  have hδ_ne0 : deltaParam a b n ≠ 0 := deltaParam_ne_zero ha hb hn
  have hsh1_iff := (shareSetWithWeight_S1_zero_iff a b n f g).mp hshare1
  have hdiv_zero :
      (valueDivisor f 0).truncate₁ + (valueDivisor f (deltaParam a b n : ℂ)).truncate₁ ≤
        (divisor Ψ univ)⁺ := fun z ↦ by
    rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.truncate_apply,
      valueDivisor_apply, valueDivisor_apply]
    by_cases hS1f : 0 < valueMultiplicity f 0 z ∨
        0 < valueMultiplicity f (deltaParam a b n : ℂ) z
    · have hS1g : 0 < valueMultiplicity g 0 z ∨
          0 < valueMultiplicity g (deltaParam a b n : ℂ) z := (hsh1_iff z).mp hS1f
      have h1f := meromorphicOrderAt_logDeriv_auxF_sub_one_pos_of_S1 ha hc hn hsep hf hS1f
      have h1g := meromorphicOrderAt_logDeriv_auxF_sub_one_pos_of_S1 ha hc hn hsep hg hS1g
      have hPsi_pos : 0 < meromorphicOrderAt Ψ z := by
        have hfn : Ψ = (fun w ↦ deriv F w / (F w - 1)) + fun w ↦ -(deriv G w / (G w - 1)) := by
          ext w; dsimp only [Ψ, F, G]; rw [auxPsi_def, logDerivDiff_def, sub_eq_add_neg]; rfl
        have h1g' : 0 < meromorphicOrderAt (fun w ↦ -(deriv G w / (G w - 1))) z := by
          rw [← meromorphicOrderAt_fun_neg]; exact h1g
        rw [hfn]
        exact (lt_min h1f h1g').trans_le (meromorphicOrderAt_add
          (hF.deriv.div (hF.fun_sub (Meromorphic.const 1)) z)
          (hG.deriv.div (hG.fun_sub (Meromorphic.const 1)) z).neg)
      have hdisj : ¬ (0 < valueMultiplicity f 0 z ∧
          0 < valueMultiplicity f (deltaParam a b n : ℂ) z) := fun ⟨h0, hd⟩ ↦ by
        have heq := valueMultiplicity_eq_of_pos_of_pos hf h0 hd
        exact hδ_ne0 (WithTop.coe_eq_coe.mp heq.symm)
      have hlhs : min (valueMultiplicity f 0 z : ℤ) 1 +
          min (valueMultiplicity f (deltaParam a b n : ℂ) z : ℤ) 1 ≤ 1 := by
        rcases hS1f with h0 | hd
        · have hd0 : valueMultiplicity f (deltaParam a b n : ℂ) z = 0 :=
            Nat.eq_zero_of_not_pos fun hd ↦ hdisj ⟨h0, hd⟩
          rw [hd0, Nat.cast_zero, min_eq_left zero_le_one, add_zero]
          exact min_le_right _ _
        · have h00 : valueMultiplicity f 0 z = 0 :=
            Nat.eq_zero_of_not_pos fun h0 ↦ hdisj ⟨h0, hd⟩
          rw [h00, Nat.cast_zero, min_eq_left zero_le_one, zero_add]
          exact min_le_right _ _
      rw [Function.locallyFinsuppWithin.posPart_apply,
        divisor_apply hPsim.meromorphicOn (mem_univ z)]
      cases ho : meromorphicOrderAt Ψ z with
      | top => exact absurd ho (hPsi_ntop z)
      | coe m =>
        have hm : (1 : ℤ) ≤ m := by
          have := WithTop.coe_lt_coe.mp (ho ▸ hPsi_pos)
          omega
        rw [WithTop.untop₀_coe]
        exact hlhs.trans (hm.trans (le_posPart m))
    · push Not at hS1f
      have h00 : valueMultiplicity f 0 z = 0 := Nat.eq_zero_of_le_zero hS1f.1
      have hd0 : valueMultiplicity f (deltaParam a b n : ℂ) z = 0 := Nat.eq_zero_of_le_zero hS1f.2
      simp only [h00, hd0, Nat.cast_zero, zero_le_one, min_eq_left, add_zero]
      rw [Function.locallyFinsuppWithin.posPart_apply]
      exact posPart_nonneg _
  have hdiv_pole : (divisor Ψ univ)⁻ ≤
      reducedFilterDivisor (valueDivisor F (1 : ℂ)) (n + 1 ≤ ·) +
        reducedFilterDivisor (valueDivisor f ⊤) (n - 1 ≤ ·) := fun z ↦ by
    rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      reducedFilterDivisor_valueDivisor_apply, reducedFilterDivisor_valueDivisor_apply,
      Function.locallyFinsuppWithin.negPart_apply, negPart_def]
    have hpt := poleMultiplicity_auxPsi_le_sum ha hc hn hsep hf hg hnf hng hshare2 hshare3 z
    have hpt' : (poleMultiplicity Ψ z : ℤ) ≤
        (if n + 1 ≤ valueMultiplicity F (1 : ℂ) z then 1 else 0) +
          (if n - 1 ≤ poleMultiplicity f z then 1 else 0) := by exact_mod_cast hpt
    rw [poleMultiplicity_def] at hpt'
    have hmax : max (-(divisor Ψ univ z)) 0 = ((-(divisor Ψ univ z)).toNat : ℤ) := by omega
    rw [hmax]
    refine hpt'.trans (add_le_add ?_ ?_)
    · dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd ⟨by omega, h1⟩ h2
      · exact absurd h2.2 h1
      · exact le_rfl
    · dsimp only
      rw [valueMultiplicity_top, ← poleMultiplicity_def]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd ⟨by omega, h1⟩ h2
      · exact absurd h2.2 h1
      · exact le_rfl
  obtain ⟨C, _, hC⟩ := exists_logCounting_le_characteristic_add_const hPsim 0
  obtain ⟨S₁, S₂, hS₁, hS₂, hprox⟩ := proximity_logDerivDiff_le_isSmallError hF hG hnF hnG 1
  have hS₁_f : IsSmallError f S₁ := (isSmallError_auxF_iff ha b hc hn hf hnf S₁).mp hS₁
  have hS₂_g : IsSmallError g S₂ := (isSmallError_auxF_iff ha b hc hn hg hng S₂).mp hS₂
  have hS₂_f : IsSmallError f S₂ :=
    isSmallError_of_share_S2_S3 ha hc hn hsep hf hg hnf hng hshare2 hshare3 hS₂_g
  refine ⟨fun r ↦ S₁ r + S₂ r + C,
    (hS₁_f.add hS₂_f).add (IsSmallError.of_const_of_not_const hf hnf C), fun r hr ↦ ?_⟩
  have hzero_le := Function.locallyFinsuppWithin.logCounting_le hdiv_zero hr
  simp only [map_add, Pi.add_apply, logCounting_valueDivisor_truncate₁, ← logCounting_zero]
    at hzero_le
  have hpole_le := Function.locallyFinsuppWithin.logCounting_le hdiv_pole hr
  simp only [map_add, Pi.add_apply, ← logCounting_top, ← reducedFilteredLogCounting_def]
    at hpole_le
  have hfmt := hC r hr
  have hchar_def : characteristic Ψ ⊤ r = proximity Ψ ⊤ r + logCounting Ψ ⊤ r := rfl
  have hprox_r : proximity Ψ ⊤ r ≤ S₁ r + S₂ r := by
    rw [show Ψ = logDerivDiff F G 1 from funext fun w ↦ auxPsi_def a b c n f g w]
    exact hprox r
  linarith

private lemma meromorphicOrderAt_sub_const_of_pole_pos {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    {m : ℕ} (hm : 0 < m) (hpm : poleMultiplicity f z = m) (α : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - α) z = (-(m : ℤ) : WithTop ℤ) := by
  have hord_f : meromorphicOrderAt f z = (-(m : ℤ) : WithTop ℤ) := by
    rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)] at hpm
    cases ho : meromorphicOrderAt f z with
    | top => simp [ho] at hpm; omega
    | coe k => rw [ho, WithTop.untop₀_coe] at hpm; exact_mod_cast (by omega : k = -(m : ℤ))
  have hm_z : 0 < (m : ℤ) := Int.natCast_pos.mpr hm
  have hlt : meromorphicOrderAt f z < meromorphicOrderAt (fun _ : ℂ ↦ -α) z := by
    rw [hord_f]
    exact (WithTop.coe_lt_coe.mpr (by omega : -(m : ℤ) < 0)).trans_le
      analyticAt_const.meromorphicOrderAt_nonneg
  rw [show (fun w ↦ f w - α) = f + fun _ ↦ -α from funext fun w ↦ sub_eq_add_neg _ _]
  exact (meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-α) z) hlt).trans hord_f

private lemma logDeriv_eventuallyEq_zpow_add_local {u : ℂ → ℂ} {z : ℂ} {k : ℤ}
    (hu : MeromorphicAt u z) (hord : meromorphicOrderAt u z = (k : WithTop ℤ)) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ U z ≠ 0 ∧
      logDeriv u =ᶠ[𝓝[≠] z] fun w ↦ (k : ℂ) / (w - z) + deriv U w / U w := by
  obtain ⟨U, hUa, hU0, hUeq⟩ := (meromorphicOrderAt_eq_int_iff hu).mp hord
  refine ⟨U, hUa, hU0, ?_⟩
  have hUeq' : u =ᶠ[𝓝[≠] z] fun y ↦ (y - z) ^ k * U y :=
    hUeq.mono fun y hy ↦ by simpa [smul_eq_mul] using hy
  filter_upwards [hUa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hUa.continuousAt.eventually_ne hU0).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin, hUeq', hUeq'.nhdsNE_deriv]
    with w hUw hUw0 hwne hw_eq hdw_eq
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hwne
  have hpow : HasDerivAt (fun y ↦ (y - z) ^ k) ((k : ℂ) * (w - z) ^ (k - 1)) w := by
    convert (hasDerivAt_zpow k (w - z) (Or.inl hwz)).comp w ((hasDerivAt_id w).sub_const z)
      using 1
    <;> [rfl; ring]
  have hdu : deriv u w = (k : ℂ) * (w - z) ^ (k - 1) * U w + (w - z) ^ k * deriv U w := by
    rw [hdw_eq, (hpow.fun_mul hUw.differentiableAt.hasDerivAt).deriv]
  have hzw_pow : (w - z) ^ k = (w - z) ^ (k - 1) * (w - z) := by
    rw [← zpow_add_one₀ hwz, sub_add_cancel]
  rw [logDeriv_apply, hdu, hw_eq, hzw_pow]
  field_simp [zpow_ne_zero (k - 1) hwz, hwz, hUw0]

private lemma hyperbolicTerm_eq_logDeriv_deriv_inv_sub_one_local {u : ℂ → ℂ} {z : ℂ}
    (hu : MeromorphicAt u z) (h1_ntop : meromorphicOrderAt (fun w ↦ u w - 1) z ≠ ⊤)
    (hdu_ntop : meromorphicOrderAt (deriv fun w ↦ (u w - 1)⁻¹) z ≠ ⊤) :
    (fun w ↦ iteratedDeriv 2 u w / deriv u w - 2 * deriv u w / (u w - 1)) =ᶠ[𝓝[≠] z]
      logDeriv (deriv fun w ↦ (u w - 1)⁻¹) := by
  have hu1_ne : ∀ᶠ w in 𝓝[≠] z, u w - 1 ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hu.fun_sub (MeromorphicAt.const 1 z))).mp
      h1_ntop
  have hdu_ne : ∀ᶠ w in 𝓝[≠] z, deriv u w ≠ 0 := by
    rcases hu.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      have hd_inv : deriv (fun w ↦ (u w - 1)⁻¹) =ᶠ[𝓝[≠] z] 0 := by
        filter_upwards [hu.eventually_analyticAt, hu1_ne, h0] with w hwa hw1 hdw
        have hsub : HasDerivAt (fun y ↦ u y - 1) (deriv u w) w := by
          simpa using hwa.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ))
        simpa [hdw] using (hsub.fun_inv hw1).deriv
      exact hdu_ntop (meromorphicOrderAt_eq_top_iff.mpr hd_inv)
    · exact hne
  filter_upwards [hu.eventually_analyticAt, hu1_ne, hdu_ne] with w hwa hw1 hwd
  let invu : ℂ → ℂ := fun y ↦ (u y - 1)⁻¹
  have hdu_ev : deriv invu =ᶠ[𝓝 w] fun y ↦ -deriv u y / (u y - 1) ^ 2 := by
    filter_upwards [hwa.eventually_analyticAt.and
      ((hwa.sub analyticAt_const).continuousAt.eventually_ne hw1)] with y ⟨hyu, hy1⟩
    have hsub : HasDerivAt (fun t ↦ u t - 1) (deriv u y) y := by
      simpa using hyu.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const y (1 : ℂ))
    exact (hsub.fun_inv hy1).deriv
  have hd2u : deriv (deriv invu) w =
      (-iteratedDeriv 2 u w * (u w - 1) ^ 2 + 2 * deriv u w ^ 2 * (u w - 1)) /
        (u w - 1) ^ 4 := by
    rw [hdu_ev.deriv_eq]
    have hd_f : HasDerivAt (fun y ↦ -deriv u y) (-iteratedDeriv 2 u w) w := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hwa.deriv.differentiableAt.hasDerivAt.neg
    have hd_den : HasDerivAt (fun y ↦ (u y - 1) ^ 2) (2 * (u w - 1) * deriv u w) w := by
      convert (hwa.differentiableAt.hasDerivAt.sub_const (1 : ℂ)).pow 2 using 1
      ring
    rw [(hd_f.fun_div hd_den (pow_ne_zero 2 hw1)).deriv]
    field_simp [hw1]
    ring
  rw [logDeriv_apply, hd2u, hdu_ev.eq_of_nhds]
  field_simp [hw1, hwd]
  ring

/-- Regularity of `hyperbolicLogDerivDiff F G` at a common pole of any equal positive
multiplicity `0 < poleMultiplicity F z = poleMultiplicity G z`. -/
theorem meromorphicOrderAt_hyperbolicLogDerivDiff_nonneg_of_pole_eq {F G : ℂ → ℂ} {z : ℂ}
    (hF_pos : 0 < ValueDistribution.poleMultiplicity F z)
    (heq : ValueDistribution.poleMultiplicity F z = ValueDistribution.poleMultiplicity G z) :
    0 ≤ meromorphicOrderAt (ValueDistribution.hyperbolicLogDerivDiff F G) z := by
  have hFm : Meromorphic F := by
    by_contra hnf
    rw [poleMultiplicity_def, divisor_eq_zero_of_not_meromorphicOn
      (fun hm ↦ hnf fun w ↦ hm w (mem_univ w))] at hF_pos
    simp at hF_pos
  have hGm : Meromorphic G := by
    by_contra hng
    have hG_pos : 0 < poleMultiplicity G z := heq ▸ hF_pos
    rw [poleMultiplicity_def, divisor_eq_zero_of_not_meromorphicOn
      (fun hm ↦ hng fun w ↦ hm w (mem_univ w))] at hG_pos
    simp at hG_pos
  set m : ℕ := poleMultiplicity F z
  have hm_nz : ((m : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hord1_F := meromorphicOrderAt_sub_const_of_pole_pos hFm hF_pos rfl 1
  have hord1_G := meromorphicOrderAt_sub_const_of_pole_pos hGm (heq ▸ hF_pos) rfl 1
  have hinv_F : meromorphicOrderAt (fun w ↦ (F w - 1)⁻¹) z = ((m : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (fun w ↦ F w - 1)⁻¹ z = _
    rw [meromorphicOrderAt_inv, hord1_F]
    exact_mod_cast (by ring : -(-(m : ℤ)) = (m : ℤ))
  have hinv_G : meromorphicOrderAt (fun w ↦ (G w - 1)⁻¹) z = ((m : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (fun w ↦ G w - 1)⁻¹ z = _
    rw [meromorphicOrderAt_inv, hord1_G, ← heq]
    exact_mod_cast (by ring : -(-(m : ℤ)) = (m : ℤ))
  have hord_dF : meromorphicOrderAt (deriv fun w ↦ (F w - 1)⁻¹) z =
      (((m : ℤ) - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one hm_nz hinv_F
  have hord_dG : meromorphicOrderAt (deriv fun w ↦ (G w - 1)⁻¹) z =
      (((m : ℤ) - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one hm_nz hinv_G
  have hcongr : hyperbolicLogDerivDiff F G =ᶠ[𝓝[≠] z]
      fun w ↦ logDeriv (deriv fun y ↦ (F y - 1)⁻¹) w -
        logDeriv (deriv fun y ↦ (G y - 1)⁻¹) w := by
    have hF_t := hyperbolicTerm_eq_logDeriv_deriv_inv_sub_one_local (hFm z)
      (by rw [hord1_F]; exact WithTop.coe_ne_top)
      (by rw [hord_dF]; exact WithTop.coe_ne_top)
    have hG_t := hyperbolicTerm_eq_logDeriv_deriv_inv_sub_one_local (hGm z)
      (by rw [hord1_G]; exact WithTop.coe_ne_top)
      (by rw [hord_dG]; exact WithTop.coe_ne_top)
    exact (hF_t.and hG_t).mono fun _ ⟨hw1, hw2⟩ ↦ by
      dsimp only at hw1 hw2 ⊢
      rw [hyperbolicLogDerivDiff_def, hw1, hw2]
  obtain ⟨U, hUa, hU0, hUeq⟩ := logDeriv_eventuallyEq_zpow_add_local
    ((hFm z).fun_sub (MeromorphicAt.const 1 z)).inv.deriv hord_dF
  obtain ⟨V, hVa, hV0, hVeq⟩ := logDeriv_eventuallyEq_zpow_add_local
    ((hGm z).fun_sub (MeromorphicAt.const 1 z)).inv.deriv hord_dG
  have hdiff : hyperbolicLogDerivDiff F G =ᶠ[𝓝[≠] z]
      fun w ↦ deriv U w / U w - deriv V w / V w :=
    (hcongr.and (hUeq.and hVeq)).mono fun w ⟨hc, h1, h2⟩ ↦ by
      have hc' : hyperbolicLogDerivDiff F G w =
          logDeriv (deriv fun y ↦ (F y - 1)⁻¹) w - logDeriv (deriv fun y ↦ (G y - 1)⁻¹) w := hc
      have h1' : logDeriv (deriv fun y ↦ (F y - 1)⁻¹) w =
          (((m : ℤ) - 1 : ℤ) : ℂ) / (w - z) + deriv U w / U w := h1
      have h2' : logDeriv (deriv fun y ↦ (G y - 1)⁻¹) w =
          (((m : ℤ) - 1 : ℤ) : ℂ) / (w - z) + deriv V w / V w := h2
      rw [hc', h1', h2']
      ring
  rw [meromorphicOrderAt_congr hdiff]
  exact ((hUa.deriv.div hUa hU0).sub (hVa.deriv.div hVa hV0)).meromorphicOrderAt_nonneg

/-- Nevanlinna's Four-Value Theorem for four distinct values in `WithTop ℂ` shared CM. -/
theorem lem2_4 {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (a₁ a₂ a₃ a₄ : WithTop ℂ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₁₄ : a₁ ≠ a₄)
    (h₂₃ : a₂ ≠ a₃) (h₂₄ : a₂ ≠ a₄) (h₃₄ : a₃ ≠ a₄)
    (hs₁ : ValueDistribution.ShareValueWithWeight f g a₁ ⊤)
    (hs₂ : ValueDistribution.ShareValueWithWeight f g a₂ ⊤)
    (hs₃ : ValueDistribution.ShareValueWithWeight f g a₃ ⊤)
    (hs₄ : ValueDistribution.ShareValueWithWeight f g a₄ ⊤) :
    ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
      ∀ᶠ z in codiscrete ℂ, f z = (α * g z + β) / (γ * g z + δ) :=
  ValueDistribution.nevanlinna_four_value_theorem' hf hg hnf hng a₁ a₂ a₃ a₄
    h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hs₁ hs₂ hs₃ hs₄

/-- Fang's `1`-CM + `δ₂`-sum uniqueness theorem: if `f` and `g` share `1` CM and
`δ₂(0, f) + δ₂(0, g) + δ₂(∞, f) + δ₂(∞, g) > 3`, then `f * g = 1` or `f = g` codiscretely. -/
theorem lem2_5 {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare : ValueDistribution.ShareValueWithWeight f g (1 : ℂ) ⊤)
    (hdelta : 3 < ValueDistribution.truncatedDeficiency f 0 2 +
      ValueDistribution.truncatedDeficiency g 0 2 +
      ValueDistribution.truncatedDeficiency f ⊤ 2 +
      ValueDistribution.truncatedDeficiency g ⊤ 2) :
    (∀ᶠ z in codiscrete ℂ, f z * g z = 1) ∨ (f =ᶠ[codiscrete ℂ] g) :=
  ValueDistribution.uniqueness_of_share_one_cm_of_sum_truncatedDeficiency_gt_three
    hf hg hnf hng hshare hdelta

end Section2Lemmas

/-! ### Section 3: Case 1 Contradiction and `auxPsi` Rigidity -/

section Theorem12Case1

/-- If `auxPsi a b c n f g` vanishes codiscretely, then `auxH a b c n f g` vanishes
codiscretely. -/
theorem auxH_eq_zero_of_auxPsi_eq_zero {a b c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hPsi : auxPsi a b c n f g =ᶠ[codiscrete ℂ] 0) :
    auxH a b c n f g =ᶠ[codiscrete ℂ] 0 := by
  let F := auxF a b c n f
  let G := auxF a b c n g
  have hF : Meromorphic F := meromorphic_auxF a b c n hf
  have hG : Meromorphic G := meromorphic_auxF a b c n hg
  have hnF := not_const_auxF ha b hc hn hf hnf
  have hnG := not_const_auxF ha b hc hn hg hng
  have hlog : (fun z ↦ deriv (fun w ↦ F w - 1) z / (F z - 1)) =ᶠ[codiscrete ℂ]
      fun z ↦ deriv (fun w ↦ G w - 1) z / (G z - 1) := by
    filter_upwards [hPsi] with z hz
    dsimp only [Pi.zero_apply] at hz
    rw [auxPsi_def, logDerivDiff_def, sub_eq_zero] at hz
    simpa only [deriv_sub_const] using hz
  obtain ⟨A, hA0, hmul⟩ := eventuallyEq_mul_const_of_deriv_div_eq
    (hF.fun_sub (Meromorphic.const 1)) (hG.fun_sub (Meromorphic.const 1))
    (not_eventuallyEq_codiscrete_zero_of_not_const hnF 1)
    (not_eventuallyEq_codiscrete_zero_of_not_const hnG 1) hlog
  have hFG : F =ᶠ[codiscrete ℂ] fun z ↦ A * G z + (1 - A) :=
    hmul.mono fun z hz ↦ by dsimp only at hz ⊢; linear_combination hz
  have hG_an : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ G z :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦ (hG z).eventually_analyticAt
  have hdG_an : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ (deriv G) z := hG_an.mono fun _ hz ↦ hz.deriv
  have hdF_eq : deriv F =ᶠ[codiscrete ℂ] fun z ↦ A * deriv G z := by
    have hd : deriv F =ᶠ[codiscrete ℂ] deriv (fun z ↦ A * G z + (1 - A)) :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦ by
        have hz' : F =ᶠ[𝓝[≠] z] fun z ↦ A * G z + (1 - A) :=
          mem_codiscrete_iff_forall_mem_nhdsNE.mp hFG z
        exact hz'.nhdsNE_deriv
    filter_upwards [hd, hG_an] with z hdz hz
    rw [hdz, deriv_add_const (1 - A), deriv_const_mul _ hz.differentiableAt]
  have hd2F_eq : iteratedDeriv 2 F =ᶠ[codiscrete ℂ] fun z ↦ A * iteratedDeriv 2 G z := by
    have hd : deriv (deriv F) =ᶠ[codiscrete ℂ] deriv (fun z ↦ A * deriv G z) :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦ by
        have hz' : deriv F =ᶠ[𝓝[≠] z] fun z ↦ A * deriv G z :=
          mem_codiscrete_iff_forall_mem_nhdsNE.mp hdF_eq z
        exact hz'.nhdsNE_deriv
    filter_upwards [hd, hdG_an] with z hdz hz
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hdz,
      deriv_const_mul _ hz.differentiableAt]
  have hdG_ne0 : ∀ᶠ z in codiscrete ℂ, deriv G z ≠ 0 :=
    ne_zero_codiscrete_of_not_zero hG.deriv fun hd0 ↦
      hnG (eventuallyEq_const_of_deriv_eventuallyEq_zero hG hd0)
  filter_upwards [hFG, hdF_eq, hd2F_eq, hdG_ne0, ne_const_codiscrete_of_not_const hG hnG 1]
    with z hFz hF1 hF2 hGd hG1
  have hG1' : G z - 1 ≠ 0 := sub_ne_zero.mpr hG1
  rw [auxH_def, hyperbolicLogDerivDiff_def]
  change iteratedDeriv 2 F z / deriv F z - 2 * deriv F z / (F z - 1) -
      (iteratedDeriv 2 G z / deriv G z - 2 * deriv G z / (G z - 1)) = 0
  rw [hF2, hF1, hFz, show A * G z + (1 - A) - 1 = A * (G z - 1) by ring]
  field_simp [hA0, hGd, hG1']
  ring

private lemma valueMultiplicity_pos_of_nf_eq {u u₀ : ℂ → ℂ} (hu : Meromorphic u)
    (hnu : ¬ ∃ w : ℂ, u =ᶠ[codiscrete ℂ] fun _ ↦ w) {z : ℂ}
    (hu₀_an : AnalyticAt ℂ u₀ z) (hu₀_eq : u =ᶠ[𝓝[≠] z] u₀) {α : ℂ} (hval : u₀ z = α) :
    0 < valueMultiplicity u (α : WithTop ℂ) z := by
  have hntop : meromorphicOrderAt (fun w ↦ u w - α) z ≠ ⊤ := fun htop ↦
    hnu ⟨α, ((hu.fun_sub (Meromorphic.const α)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      |>.mp ⟨z, htop⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩
  have hsub_an : AnalyticAt ℂ (fun w ↦ u₀ w - α) z := hu₀_an.sub analyticAt_const
  have hsub_pos : 0 < analyticOrderAt (fun w ↦ u₀ w - α) z :=
    pos_iff_ne_zero.mpr (hsub_an.analyticOrderAt_ne_zero.mpr (by simp [hval]))
  have hsub_eq : (fun w ↦ u w - α) =ᶠ[𝓝[≠] z] fun w ↦ u₀ w - α :=
    hu₀_eq.mono fun w hw ↦ by dsimp only; rw [hw]
  have hord_pos : 0 < meromorphicOrderAt (fun w ↦ u w - α) z := by
    rw [meromorphicOrderAt_congr hsub_eq, hsub_an.meromorphicOrderAt_eq]
    cases ho : analyticOrderAt (fun w ↦ u₀ w - α) z with
    | top => simp
    | coe m =>
      rw [ho] at hsub_pos
      exact WithTop.coe_pos.mpr (Int.natCast_pos.mpr (by exact_mod_cast hsub_pos))
  rw [valueMultiplicity_coe,
    divisor_apply (hu.fun_sub (Meromorphic.const α)).meromorphicOn (mem_univ z)]
  cases ho : meromorphicOrderAt (fun w ↦ u w - α) z with
  | top => exact absurd ho hntop
  | coe m =>
    have hm : 0 < m := WithTop.coe_lt_coe.mp (ho ▸ hord_pos)
    rw [WithTop.untop₀_coe]; omega

private lemma meromorphicOrderAt_hyperbolicTerm_auxF_nonneg_of_cases {a b c : ℂ} (ha : a ≠ 0)
    (hc : c ≠ 0) {n : ℕ} (hn : 3 ≤ n) {u : ℂ → ℂ} (hu : Meromorphic u)
    (hnu : ¬ ∃ w : ℂ, u =ᶠ[codiscrete ℂ] fun _ ↦ w) {z : ℂ}
    (hp0 : poleMultiplicity u z = 0)
    (hF1 : valueMultiplicity (auxF a b c n u) (1 : ℂ) z = 0)
    (hu0 : valueMultiplicity u 0 z = 0)
    (hud : valueMultiplicity u (deltaParam a b n : ℂ) z = 0)
    (hram : ramificationDivisor u (insert ⊤ (insert (0 : WithTop ℂ)
      (insert ((deltaParam a b n : ℂ) : WithTop ℂ) (S2Finset a b c n)))) z = 0) :
    0 ≤ meromorphicOrderAt (fun w ↦
      iteratedDeriv 2 (auxF a b c n u) w / deriv (auxF a b c n u) w -
        2 * deriv (auxF a b c n u) w / (auxF a b c n u w - 1)) z := by
  let F := auxF a b c n u
  have hF : Meromorphic F := meromorphic_auxF a b c n hu
  have hnF := not_const_auxF ha b hc hn hu hnu
  have hu_nn : 0 ≤ meromorphicOrderAt u z := by
    rw [poleMultiplicity_def, divisor_apply hu.meromorphicOn (mem_univ z)] at hp0
    cases ho : meromorphicOrderAt u z with
    | top => exact le_top
    | coe m => rw [ho, WithTop.untop₀_coe] at hp0; exact WithTop.coe_le_coe.mpr (by omega)
  let u₀ := toMeromorphicNFAt u z
  have hu₀_an : AnalyticAt ℂ u₀ z :=
    (hu z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hu_nn
  have hu₀_eq : u =ᶠ[𝓝[≠] z] u₀ := (hu z).eq_nhdsNE_toMeromorphicNFAt
  have hu₀_ne0 : u₀ z ≠ 0 := fun h ↦ by
    have := valueMultiplicity_pos_of_nf_eq hu hnu hu₀_an hu₀_eq h
    rw [WithTop.coe_zero, hu0] at this; omega
  have hu₀_ned : u₀ z ≠ deltaParam a b n := fun h ↦ by
    have := valueMultiplicity_pos_of_nf_eq hu hnu hu₀_an hu₀_eq h
    rw [hud] at this; omega
  let F₀ : ℂ → ℂ := auxF a b c n u₀
  have hF₀_an : AnalyticAt ℂ F₀ z :=
    ((hu₀_an.pow (n - 1)).mul ((analyticAt_const.mul hu₀_an).add analyticAt_const)).div
      analyticAt_const (neg_ne_zero.mpr hc)
  have hF_eq : F =ᶠ[𝓝[≠] z] F₀ := hu₀_eq.mono fun w hw ↦ by simp only [F, F₀, auxF_def, hw]
  have hF₀_ne1 : F₀ z ≠ 1 := fun h ↦ by
    have := valueMultiplicity_pos_of_nf_eq hF hnF hF₀_an hF_eq h
    change 0 < valueMultiplicity F (1 : ℂ) z at this
    exact absurd this (by
      rw [show valueMultiplicity F (1 : ℂ) z = 0 from hF1]; exact Nat.not_lt_zero _)
  have hP_ne0 : (polyP a b c n).eval (u₀ z) ≠ 0 := fun h0 ↦ hF₀_ne1 <| by
    have hsub := auxF_sub_one_eq a b hc (n := n) (by omega) u₀ z
    rw [h0, zero_div] at hsub; exact sub_eq_zero.mp hsub
  let S_ram : Finset (WithTop ℂ) := insert ⊤ (insert (0 : WithTop ℂ)
    (insert ((deltaParam a b n : ℂ) : WithTop ℂ) (S2Finset a b c n)))
  have hcond1 : 0 ≤ divisor u univ z := by
    rw [divisor_apply hu.meromorphicOn (mem_univ z)]; exact WithTop.untop₀_nonneg.mpr hu_nn
  have hcond2 : ∀ α ∈ S_ram, ∀ α₀ : ℂ, α = (α₀ : WithTop ℂ) →
      divisor (fun w ↦ u w - α₀) univ z ≤ 0 := by
    intro α hα α₀ hα₀; subst hα₀
    have hu₀_ne : u₀ z ≠ α₀ := fun heq ↦ by
      simp only [S_ram, Finset.mem_insert, WithTop.coe_ne_top, WithTop.coe_eq_coe,
        false_or] at hα
      rcases hα with h0 | hd | hS2
      · exact hu₀_ne0 (heq.trans (WithTop.coe_eq_coe.mp (h0.trans WithTop.coe_zero.symm)))
      · exact hu₀_ned (heq.trans hd)
      · rw [S2Finset_def, Finset.mem_image] at hS2
        obtain ⟨β, hβ, hβα⟩ := hS2
        exact hP_ne0 (by
          rw [heq, ← WithTop.coe_eq_coe.mp hβα]
          exact (Polynomial.mem_roots (polyP_ne_zero ha b c (by omega))).mp
            (Multiset.mem_toFinset.mp hβ))
    have hsub_eq : (fun w ↦ u w - α₀) =ᶠ[𝓝[≠] z] fun w ↦ u₀ w - α₀ :=
      hu₀_eq.mono fun w hw ↦ by dsimp only; rw [hw]
    have han_sub : AnalyticAt ℂ (fun w ↦ u₀ w - α₀) z := hu₀_an.sub analyticAt_const
    have hord0 : meromorphicOrderAt (fun w ↦ u w - α₀) z = 0 := by
      rw [meromorphicOrderAt_congr hsub_eq, han_sub.meromorphicOrderAt_eq,
        han_sub.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hu₀_ne)]; simp
    rw [divisor_apply (hu.fun_sub (Meromorphic.const α₀)).meromorphicOn (mem_univ z), hord0]; simp
  rw [ramificationDivisor_apply_pos hcond1 hcond2] at hram
  have hdu₀_ne0 : deriv u₀ z ≠ 0 := fun hdz0 ↦ by
    have hntop_du : meromorphicOrderAt (deriv u) z ≠ ⊤ := fun htop ↦
      hnu (eventuallyEq_const_of_deriv_eventuallyEq_zero hu
        (hu.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩))
    have hpos_an : 0 < analyticOrderAt (deriv u₀) z :=
      pos_iff_ne_zero.mpr (hu₀_an.deriv.analyticOrderAt_ne_zero.mpr hdz0)
    have hpos_m : 0 < meromorphicOrderAt (deriv u) z := by
      rw [meromorphicOrderAt_congr hu₀_eq.nhdsNE_deriv, hu₀_an.deriv.meromorphicOrderAt_eq]
      cases ho : analyticOrderAt (deriv u₀) z with
      | top => simp
      | coe m =>
        rw [ho] at hpos_an
        exact WithTop.coe_pos.mpr (Int.natCast_pos.mpr (by exact_mod_cast hpos_an))
    rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def,
      divisor_apply hu.deriv.meromorphicOn (mem_univ z)] at hram
    cases ho : meromorphicOrderAt (deriv u) z with
    | top => exact hntop_du ho
    | coe m => have hm : 0 < m := WithTop.coe_lt_coe.mp (ho ▸ hpos_m)
               rw [ho, WithTop.untop₀_coe] at hram; omega
  have hd_F₀ : deriv F₀ =ᶠ[𝓝 z]
      fun w ↦ (polyP a b c n).derivative.eval (u₀ w) * deriv u₀ w / (-c) := by
    filter_upwards [hu₀_an.eventually_analyticAt] with w hwu
    have hF₀_eq : (fun y ↦ F₀ y - 1) = fun y ↦ (polyP a b c n).eval (u₀ y) / (-c) := by
      ext y; exact auxF_sub_one_eq a b hc (by omega) u₀ y
    rw [show deriv F₀ w = deriv (fun y ↦ F₀ y - 1) w from (deriv_sub_const 1).symm, hF₀_eq]
    exact (((polyP a b c n).hasDerivAt (u₀ w)).comp w
      hwu.differentiableAt.hasDerivAt |>.div_const (-c)).deriv
  have hd_F₀_ne0 : deriv F₀ z ≠ 0 := by
    rw [hd_F₀.eq_of_nhds, polyP_derivative_eq ha b c (by omega)]
    have hnum_ne0 : (Polynomial.C ((n : ℂ) * a) * Polynomial.X ^ (n - 2) *
        (Polynomial.X - Polynomial.C (deltaParam a b n))).eval (u₀ z) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ha)
        (pow_ne_zero _ hu₀_ne0)) (sub_ne_zero.mpr hu₀_ned)
    exact div_ne_zero (mul_ne_zero hnum_ne0 hdu₀_ne0) (neg_ne_zero.mpr hc)
  have hd2_fn : ∀ u : ℂ → ℂ, iteratedDeriv 2 u = deriv (deriv u) := fun _ ↦
    funext fun _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd2_F₀_an : AnalyticAt ℂ (iteratedDeriv 2 F₀) z := by
    rw [hd2_fn]; exact hF₀_an.deriv.deriv
  have hterm_an : AnalyticAt ℂ
      (fun w ↦ iteratedDeriv 2 F₀ w / deriv F₀ w - 2 * deriv F₀ w / (F₀ w - 1)) z :=
    (hd2_F₀_an.div hF₀_an.deriv hd_F₀_ne0).sub
      ((analyticAt_const.mul hF₀_an.deriv).div (hF₀_an.sub analyticAt_const)
        (sub_ne_zero.mpr hF₀_ne1))
  have hd2_eq : iteratedDeriv 2 F =ᶠ[𝓝[≠] z] iteratedDeriv 2 F₀ := by
    rw [hd2_fn, hd2_fn]; exact hF_eq.nhdsNE_deriv.nhdsNE_deriv
  have hterm_eq : (fun w ↦ iteratedDeriv 2 F w / deriv F w - 2 * deriv F w / (F w - 1))
      =ᶠ[𝓝[≠] z] fun w ↦ iteratedDeriv 2 F₀ w / deriv F₀ w - 2 * deriv F₀ w / (F₀ w - 1) := by
    filter_upwards [hF_eq, hF_eq.nhdsNE_deriv, hd2_eq] with w hw hw1 hw2
    simp [hw, hw1, hw2]
  rw [meromorphicOrderAt_congr hterm_eq]; exact hterm_an.meromorphicOrderAt_nonneg

private lemma poleMultiplicity_auxH_le_sum {a b c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable) {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare1 : ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g S3 (n - 2)) (z : ℂ) :
    ValueDistribution.poleMultiplicity (auxH a b c n f g) z ≤
      (if n + 1 ≤ ValueDistribution.valueMultiplicity (auxF a b c n f) (1 : ℂ) z then 1 else 0) +
        (if n - 1 ≤ ValueDistribution.poleMultiplicity f z then 1 else 0) +
        (if 0 < ValueDistribution.valueMultiplicity f 0 z then 1 else 0) +
        (if 0 < ValueDistribution.valueMultiplicity f (deltaParam a b n : ℂ) z then 1 else 0) +
        (ramificationDivisor f (insert ⊤ (insert (0 : WithTop ℂ)
          (insert ((deltaParam a b n : ℂ) : WithTop ℂ) (S2Finset a b c n)))) z).toNat +
        (ramificationDivisor g (insert ⊤ (insert (0 : WithTop ℂ)
          (insert ((deltaParam a b n : ℂ) : WithTop ℂ) (S2Finset a b c n)))) z).toNat := by
  let F := auxF a b c n f
  let G := auxF a b c n g
  let S_ram : Finset (WithTop ℂ) := insert ⊤ (insert (0 : WithTop ℂ)
    (insert ((deltaParam a b n : ℂ) : WithTop ℂ) (S2Finset a b c n)))
  have hF : Meromorphic F := meromorphic_auxF a b c n hf
  have hG : Meromorphic G := meromorphic_auxF a b c n hg
  have hshF : ShareValueWithWeight F G (1 : ℂ) n :=
    (shareSetWithWeight_S2_iff_shareValueWithWeight_auxF ha hc (by omega) hsep hf hg n).mp hshare2
  have hsh3 : ShareValueWithWeight f g ⊤ (n - 2) := (shareSetWithWeight_S3_iff f g _).mp hshare3
  have hsh1_iff := (shareSetWithWeight_S1_zero_iff a b n f g).mp hshare1 z
  have h1_iff : min (valueMultiplicity F (1 : ℂ) z : ℕ∞) ((n : ℕ∞) + 1) =
      min (valueMultiplicity G (1 : ℂ) z : ℕ∞) ((n : ℕ∞) + 1) := by
    simpa using shareValueWithWeight_iff.mp hshF z
  have hp_iff : min (poleMultiplicity f z : ℕ∞) (((n - 2 : ℕ) : ℕ∞) + 1) =
      min (poleMultiplicity g z : ℕ∞) (((n - 2 : ℕ) : ℕ∞) + 1) := by
    simpa [poleMultiplicity_def, ← valueMultiplicity_top] using shareValueWithWeight_iff.mp hsh3 z
  rw [show auxH a b c n f g = hyperbolicLogDerivDiff F G from funext fun w ↦ auxH_def a b c n f g w]
  have hle1 : poleMultiplicity (hyperbolicLogDerivDiff F G) z ≤ 1 :=
    poleMultiplicity_hyperbolicLogDerivDiff_le_one hF hG z
  by_cases h_exc : n + 1 ≤ valueMultiplicity F (1 : ℂ) z ∨ n - 1 ≤ poleMultiplicity f z ∨
      0 < valueMultiplicity f 0 z ∨ 0 < valueMultiplicity f (deltaParam a b n : ℂ) z ∨
      0 < ramificationDivisor f S_ram z ∨ 0 < ramificationDivisor g S_ram z
  · change poleMultiplicity (hyperbolicLogDerivDiff F G) z ≤
      (if n + 1 ≤ valueMultiplicity F (1 : ℂ) z then 1 else 0) +
        (if n - 1 ≤ poleMultiplicity f z then 1 else 0) +
        (if 0 < valueMultiplicity f 0 z then 1 else 0) +
        (if 0 < valueMultiplicity f (deltaParam a b n : ℂ) z then 1 else 0) +
        (ramificationDivisor f S_ram z).toNat + (ramificationDivisor g S_ram z).toNat
    rcases h_exc with h | h | h | h | h | h
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_left h]; omega
    · have : 1 ≤ (ramificationDivisor f S_ram z).toNat := by omega
      omega
    · have : 1 ≤ (ramificationDivisor g S_ram z).toNat := by omega
      omega
  · push Not at h_exc
    rcases h_exc with ⟨hFn1, hfp, hf0, hfd, hrf, hrg⟩
    have hF_eq : valueMultiplicity F (1 : ℂ) z = valueMultiplicity G (1 : ℂ) z :=
      eq_of_min_natCast_eq_of_le h1_iff (by omega)
    have hfp_eq : poleMultiplicity f z = poleMultiplicity g z :=
      eq_of_min_natCast_eq_of_le hp_iff (by omega)
    by_cases hF_pos : 0 < valueMultiplicity F (1 : ℂ) z
    · have := poleMultiplicity_eq_zero_of_nonneg (meromorphic_hyperbolicLogDerivDiff hF hG)
        (meromorphicOrderAt_hyperbolicLogDerivDiff_nonneg_of_one_eq hF_pos hF_eq)
      omega
    · by_cases hp_pos : 0 < poleMultiplicity f z
      · have hFp_pos : 0 < poleMultiplicity F z := by
          rw [valueMultiplicity_auxF_top_eq ha b hc hn hf z]; exact Nat.mul_pos (by omega) hp_pos
        have hFp_eq : poleMultiplicity F z = poleMultiplicity G z := by
          rw [valueMultiplicity_auxF_top_eq ha b hc hn hf z,
            valueMultiplicity_auxF_top_eq ha b hc hn hg z, hfp_eq]
        have := poleMultiplicity_eq_zero_of_nonneg (meromorphic_hyperbolicLogDerivDiff hF hG)
          (meromorphicOrderAt_hyperbolicLogDerivDiff_nonneg_of_pole_eq hFp_pos hFp_eq)
        omega
      · have hF0 : valueMultiplicity F (1 : ℂ) z = 0 := Nat.eq_zero_of_not_pos hF_pos
        have hG0 : valueMultiplicity G (1 : ℂ) z = 0 := hF_eq ▸ hF0
        have hfp0 : poleMultiplicity f z = 0 := Nat.eq_zero_of_not_pos hp_pos
        have hgp0 : poleMultiplicity g z = 0 := hfp_eq ▸ hfp0
        have hf0' : valueMultiplicity f 0 z = 0 := Nat.eq_zero_of_le_zero hf0
        have hfd' : valueMultiplicity f (deltaParam a b n : ℂ) z = 0 := Nat.eq_zero_of_le_zero hfd
        have hSg0 : ¬ (0 < valueMultiplicity g 0 z ∨
            0 < valueMultiplicity g (deltaParam a b n : ℂ) z) := fun h ↦ by
          rcases hsh1_iff.mpr h with h' | h' <;> omega
        push Not at hSg0
        have hnn_f := meromorphicOrderAt_hyperbolicTerm_auxF_nonneg_of_cases ha hc hn hf hnf
          hfp0 hF0 hf0' hfd' (le_antisymm hrf (ramificationDivisor_nonneg f S_ram z))
        have hnn_g := meromorphicOrderAt_hyperbolicTerm_auxF_nonneg_of_cases ha hc hn hg hng
          hgp0 hG0 (Nat.eq_zero_of_le_zero hSg0.1) (Nat.eq_zero_of_le_zero hSg0.2)
          (le_antisymm hrg (ramificationDivisor_nonneg g S_ram z))
        have hnn_g' : 0 ≤ meromorphicOrderAt (fun w ↦ -(iteratedDeriv 2 G w / deriv G w -
            2 * deriv G w / (G w - 1))) z := by rw [← meromorphicOrderAt_fun_neg]; exact hnn_g
        have hmterm : ∀ (u : ℂ → ℂ), Meromorphic u →
            MeromorphicAt (fun w ↦ iteratedDeriv 2 u w / deriv u w - 2 * deriv u w / (u w - 1))
              z := fun u hu ↦ by
          rw [show (fun w ↦ iteratedDeriv 2 u w / deriv u w - 2 * deriv u w / (u w - 1)) =
              fun w ↦ deriv (deriv u) w / deriv u w - 2 * deriv u w / (u w - 1) from
            funext fun w ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
          exact ((hu.deriv.deriv z).div (hu.deriv z)).sub
            (((MeromorphicAt.const 2 z).mul (hu.deriv z)).div
              ((hu z).sub (MeromorphicAt.const 1 z)))
        have hnn : 0 ≤ meromorphicOrderAt (hyperbolicLogDerivDiff F G) z :=
          (le_min hnn_f hnn_g').trans (meromorphicOrderAt_add (hmterm F hF) (hmterm G hG).neg)
        have := poleMultiplicity_eq_zero_of_nonneg (meromorphic_hyperbolicLogDerivDiff hF hG) hnn
        omega

/-- Case 1 contradiction for the main theorem: if `auxH a b c n f g` is not codiscretely zero
under `S1` IM sharing, `S2` weight-`n` sharing, and `S3` weight-`(n - 2)` sharing for `n ≥ 3`,
a contradiction arises via Nevanlinna's Second Main Theorem. -/
theorem theorem_1_2_case1_contra {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable) {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare1 : ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g S3 (n - 2))
    (hH : ¬ (auxH a b c n f g =ᶠ[codiscrete ℂ] 0)) : False := by
  let F := auxF a b c n f
  let G := auxF a b c n g
  let H := auxH a b c n f g
  let δ := deltaParam a b n
  have hF : Meromorphic F := meromorphic_auxF a b c n hf
  have hG : Meromorphic G := meromorphic_auxF a b c n hg
  have hPsi : ¬ (auxPsi a b c n f g =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
    hH (auxH_eq_zero_of_auxPsi_eq_zero ha hc hn hf hg hnf hng h0)
  have hshF : ShareValueWithWeight F G (1 : ℂ) n :=
    (shareSetWithWeight_S2_iff_shareValueWithWeight_auxF ha hc (by omega) hsep hf hg n).mp hshare2
  have hsh3 : ShareValueWithWeight f g ⊤ (n - 2) := (shareSetWithWeight_S3_iff f g _).mp hshare3
  obtain ⟨S₁, S₂, hS₁, hS₂, hlem22⟩ :=
    lem2_2_ge_one ha hc hn (by omega : 1 ≤ n) hf hg hnf hng hshF hH
  obtain ⟨S₃, hS₃, hlem23⟩ :=
    lem2_3 ha hb hc hn hsep hf hg hnf hng hshare1 hshare2 hshare3 hPsi
  let S_ram : Finset (WithTop ℂ) :=
    insert ⊤ (insert (0 : WithTop ℂ) (insert (δ : WithTop ℂ) (S2Finset a b c n)))
  have hδ_ne0 : δ ≠ 0 := deltaParam_ne_zero ha hb hn
  have h0_not_S2 : (0 : WithTop ℂ) ∉ S2Finset a b c n := by
    simpa [WithTop.coe_zero] using zero_notMem_S2Finset a b hc (by omega)
  have hd_not_S2 : (δ : WithTop ℂ) ∉ S2Finset a b c n :=
    deltaParam_notMem_S2Finset ha (by omega) hsep
  have h0_ne_d : (0 : WithTop ℂ) ≠ (δ : WithTop ℂ) := by
    rw [← WithTop.coe_zero]; exact fun h ↦ hδ_ne0 (WithTop.coe_eq_coe.mp h).symm
  have h0_not_rest : (0 : WithTop ℂ) ∉ insert (δ : WithTop ℂ) (S2Finset a b c n) := by
    simp [Finset.mem_insert, h0_ne_d, h0_not_S2]
  have htop_not_rest : (⊤ : WithTop ℂ) ∉
      insert (0 : WithTop ℂ) (insert (δ : WithTop ℂ) (S2Finset a b c n)) := by
    simp [Finset.mem_insert, WithTop.top_ne_coe, top_notMem_S2Finset a b c n]
  have hcard : S_ram.card = n + 3 := by
    dsimp only [S_ram]
    rw [Finset.card_insert_of_notMem htop_not_rest, Finset.card_insert_of_notMem h0_not_rest,
      Finset.card_insert_of_notMem hd_not_S2,
      S2Finset_card ha (b := b) (c := c) (n := n) (by omega) hsep]
  obtain ⟨Sf, hSf, hsmtf⟩ := second_main_theorem_meromorphic_ramified hf hnf S_ram
  obtain ⟨Sg, hSg, hsmtg⟩ := second_main_theorem_meromorphic_ramified hg hng S_ram
  have hdiv_H : (divisor H univ)⁻ ≤
      reducedFilterDivisor (valueDivisor F (1 : ℂ)) (n + 1 ≤ ·) +
        reducedFilterDivisor (valueDivisor f ⊤) (n - 1 ≤ ·) +
        (valueDivisor f 0).truncate₁ + (valueDivisor f (δ : WithTop ℂ)).truncate₁ +
        ramificationDivisor f S_ram + ramificationDivisor g S_ram := fun z ↦ by
    have hpt_z : (poleMultiplicity H z : ℤ) ≤
        ((if n + 1 ≤ valueMultiplicity F (1 : ℂ) z then 1 else 0) +
          (if n - 1 ≤ poleMultiplicity f z then 1 else 0) +
          (if 0 < valueMultiplicity f 0 z then 1 else 0) +
          (if 0 < valueMultiplicity f (δ : ℂ) z then 1 else 0) +
          (ramificationDivisor f S_ram z).toNat +
          (ramificationDivisor g S_ram z).toNat : ℤ) := by
      exact_mod_cast poleMultiplicity_auxH_le_sum ha hc hn hsep hf hg hnf hng
        hshare1 hshare2 hshare3 z
    have hmax : (divisor H univ)⁻ z = (poleMultiplicity H z : ℤ) := by
      rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def, poleMultiplicity_def]; omega
    have hred_eq : ∀ (u : ℂ → ℂ) (α : WithTop ℂ) {m : ℕ}, 1 ≤ m →
        reducedFilterDivisor (valueDivisor u α) (m ≤ ·) z =
          if m ≤ valueMultiplicity u α z then 1 else 0 := fun u α {m} hm ↦ by
      rw [reducedFilterDivisor_valueDivisor_apply]
      by_cases h : m ≤ valueMultiplicity u α z
      · rw [ite_eq_left h, ite_eq_left ⟨by omega, h⟩]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.2)]
    have htr_eq : ∀ α : WithTop ℂ, (valueDivisor f α).truncate₁ z =
        if 0 < valueMultiplicity f α z then 1 else 0 := fun α ↦ by
      rw [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply]
      by_cases h : 0 < valueMultiplicity f α z
      · rw [ite_eq_left h, min_eq_right (by omega)]
      · rw [ite_eq_right h, Nat.eq_zero_of_not_pos h]; simp
    have htoNat : ∀ u : ℂ → ℂ,
        (ramificationDivisor u S_ram z).toNat = ramificationDivisor u S_ram z :=
      fun u ↦ Int.toNat_of_nonneg (ramificationDivisor_nonneg u S_ram z)
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
    rw [hmax, hred_eq F (1 : ℂ) (by omega), hred_eq f ⊤ (by omega),
      show valueMultiplicity f ⊤ z = poleMultiplicity f z by
        rw [poleMultiplicity_def, ← valueMultiplicity_top],
      htr_eq 0, htr_eq (δ : WithTop ℂ), ← htoNat f, ← htoNat g]
    dsimp only [F, H, δ] at hpt_z ⊢; exact hpt_z
  have hdiv_s1 : (valueDivisor g 0).truncate₁ + (valueDivisor g (δ : WithTop ℂ)).truncate₁ =
      (valueDivisor f 0).truncate₁ + (valueDivisor f (δ : WithTop ℂ)).truncate₁ := by
    ext z
    have hsh1 := (shareSetWithWeight_S1_zero_iff a b n f g).mp hshare1 z
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply]
    have hm_eq : ∀ (u : ℂ → ℂ), Meromorphic u →
        min (valueMultiplicity u 0 z : ℤ) 1 + min (valueMultiplicity u (δ : WithTop ℂ) z : ℤ) 1 =
          if 0 < valueMultiplicity u 0 z ∨ 0 < valueMultiplicity u (δ : ℂ) z then 1 else 0 :=
      fun u hu ↦ by
        by_cases hu0 : 0 < valueMultiplicity u 0 z
        · have hud0 : valueMultiplicity u (δ : ℂ) z = 0 := by
            by_contra hne
            exact h0_ne_d (valueMultiplicity_eq_of_pos_of_pos hu hu0 (Nat.pos_of_ne_zero hne))
          rw [ite_eq_left (Or.inl hu0), hud0, Nat.cast_zero, min_eq_left zero_le_one, add_zero,
            min_eq_right (by omega)]
        · have hu0' : valueMultiplicity u 0 z = 0 := Nat.eq_zero_of_not_pos hu0
          by_cases hud : 0 < valueMultiplicity u (δ : ℂ) z
          · rw [ite_eq_left (Or.inr hud), hu0', Nat.cast_zero, min_eq_left zero_le_one, zero_add,
              min_eq_right (by omega)]
          · rw [ite_eq_right (fun h ↦ by rcases h with h | h <;> omega), hu0',
              Nat.eq_zero_of_not_pos hud]; simp
    rw [hm_eq g hg, hm_eq f hf]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hsh1.mpr h1) h2
    · exact absurd (hsh1.mp h2) h1
    · rfl
  have hS1_sum_eq : ∀ r : ℝ,
      truncatedLogCounting g 0 r + truncatedLogCounting g (δ : WithTop ℂ) r =
        truncatedLogCounting f 0 r + truncatedLogCounting f (δ : WithTop ℂ) r := fun r ↦ by
    have h := congrArg (fun D : Function.locallyFinsupp ℂ ℤ ↦ D.logCounting r) hdiv_s1
    simpa only [map_add, Pi.add_apply, logCounting_valueDivisor_truncate₁] using h
  have htop_bd : ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting f ⊤ r + truncatedLogCounting g ⊤ r +
        4 * reducedFilteredLogCounting f ⊤ (n - 1 ≤ ·) r ≤
        ((n : ℝ) / ((n : ℝ) - 1)) * (characteristic f ⊤ r + characteristic g ⊤ r) := fun r hr1 ↦ by
    let k : ℕ := n - 1
    have hdiv_top :
        k • ((valueDivisor f ⊤).truncate₁ + (valueDivisor g ⊤).truncate₁ +
            4 • reducedFilterDivisor (valueDivisor f ⊤) (n - 1 ≤ ·)) ≤
          k • ((valueDivisor f ⊤).truncate (k : ℤ) (Int.natCast_nonneg k) +
              (valueDivisor g ⊤).truncate (k : ℤ) (Int.natCast_nonneg k)) +
            valueDivisor f ⊤ + valueDivisor g ⊤ := fun z ↦ by
      have hp_iff : min (poleMultiplicity f z : ℕ∞) (((n - 2 : ℕ) : ℕ∞) + 1) =
          min (poleMultiplicity g z : ℕ∞) (((n - 2 : ℕ) : ℕ∞) + 1) := by
        simpa [poleMultiplicity_def, ← valueMultiplicity_top] using
          shareValueWithWeight_iff.mp hsh3 z
      have hk_eq : ((n - 2 : ℕ) : ℕ∞) + 1 = (k : ℕ∞) := by
        exact_mod_cast (by omega : n - 2 + 1 = k)
      rw [hk_eq] at hp_iff
      set mf := poleMultiplicity f z
      set mg := poleMultiplicity g z
      have hmin_k : min mf k = min mg k := by
        simp only [min_def, Nat.cast_le] at hp_iff ⊢
        split_ifs at hp_iff ⊢ <;> exact_mod_cast hp_iff
      have hfv : valueMultiplicity f ⊤ z = mf := by
        dsimp only [mf]; rw [poleMultiplicity_def, ← valueMultiplicity_top]
      have hgv : valueMultiplicity g ⊤ z = mg := by
        dsimp only [mg]; rw [poleMultiplicity_def, ← valueMultiplicity_top]
      have h4i : ((4 : ℕ) : ℤ) = 4 := by norm_num
      simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
        Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply,
        Pi.natCast_apply, Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply,
        reducedFilterDivisor_valueDivisor_apply, hfv, hgv, h4i]
      by_cases hmf0 : mf = 0
      · have hmg0 : mg = 0 := by omega
        simp [hmf0, hmg0]
      · have hm1 : (1 : ℤ) ≤ mf := by exact_mod_cast (by omega : 1 ≤ mf)
        have hm2 : (1 : ℤ) ≤ mg := by exact_mod_cast (by omega : 1 ≤ mg)
        by_cases hmf_ge : k ≤ mf
        · have hmg_ge : k ≤ mg := by omega
          rw [ite_eq_left (⟨by omega, by omega⟩ : 0 < mf ∧ n - 1 ≤ mf), min_eq_right hm1,
            min_eq_right hm2, min_eq_right (by exact_mod_cast hmf_ge),
            min_eq_right (by exact_mod_cast hmg_ge)]
          have hkmf : (k : ℤ) ≤ mf := by exact_mod_cast hmf_ge
          have hkmg : (k : ℤ) ≤ mg := by exact_mod_cast hmg_ge
          have hk_sq : (4 : ℤ) * k ≤ k * (k + k) := by
            have hk0 : (0 : ℤ) ≤ k := by omega
            have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
            nlinarith [mul_nonneg hk0 (by omega : (0 : ℤ) ≤ (k : ℤ) - 2)]
          linarith
        · have hmf_lt : mf < k := by omega
          have hmg_eq : mf = mg := by omega
          rw [ite_eq_right (fun h : 0 < mf ∧ n - 1 ≤ mf ↦ by omega), min_eq_right hm1,
            min_eq_right hm2, min_eq_left (by exact_mod_cast hmf_lt.le),
            min_eq_left (by exact_mod_cast (hmg_eq ▸ hmf_lt.le))]
          nlinarith [(by positivity : (0 : ℤ) ≤ k)]
    have hlog := Function.locallyFinsuppWithin.logCounting_le hdiv_top hr1
    have h4r : ((4 : ℕ) : ℝ) = 4 := by norm_num
    simp only [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, logCounting_valueDivisor_truncate₁, logCounting_valueDivisor, h4r] at hlog
    rw [← kTruncatedLogCounting_def, ← kTruncatedLogCounting_def,
      ← reducedFilteredLogCounting_def] at hlog
    have hlog_le : ∀ u : ℂ → ℂ, logCounting u ⊤ r ≤ characteristic u ⊤ r := fun u ↦ by
      change logCounting u ⊤ r ≤ proximity u ⊤ r + logCounting u ⊤ r
      exact le_add_of_nonneg_left (proximity_nonneg r)
    have hkf := (kTruncatedLogCounting_le_logCounting f ⊤ k hr1).trans (hlog_le f)
    have hkg := (kTruncatedLogCounting_le_logCounting g ⊤ k hr1).trans (hlog_le g)
    have hlf := hlog_le f; have hlg := hlog_le g
    have hk_real : (k : ℝ) = (n : ℝ) - 1 := by
      dsimp only [k]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hmul_k := mul_le_mul_of_nonneg_left (add_le_add hkf hkg) hk_pos.le
    have hmul : ((n : ℝ) - 1) * (truncatedLogCounting f ⊤ r + truncatedLogCounting g ⊤ r +
        4 * reducedFilteredLogCounting f ⊤ (n - 1 ≤ ·) r) ≤
        (n : ℝ) * (characteristic f ⊤ r + characteristic g ⊤ r) := by
      rw [hk_real] at hlog hmul_k
      linarith [show ((n : ℝ) - 1) * (characteristic f ⊤ r + characteristic g ⊤ r) +
          characteristic f ⊤ r + characteristic g ⊤ r =
          (n : ℝ) * (characteristic f ⊤ r + characteristic g ⊤ r) by ring]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by rw [← hk_real]; exact hk_pos)]; linarith
  obtain ⟨CF1, _, hCF1⟩ := exists_logCounting_le_characteristic_add_const hF (1 : ℂ)
  obtain ⟨CG1, _, hCG1⟩ := exists_logCounting_le_characteristic_add_const hG (1 : ℂ)
  obtain ⟨CFv, hCFv⟩ := (isBigO_characteristic_auxF_sub ha b hc (n := n) (by omega) hf).bound
  obtain ⟨CGv, hCGv⟩ := (isBigO_characteristic_auxF_sub ha b hc (n := n) (by omega) hg).bound
  have h1_bd : ∀ᶠ r in atTop,
      truncatedLogCounting F (1 : ℂ) r + truncatedLogCounting G (1 : ℂ) r -
        filteredLogCounting F (1 : ℂ) (· = 1) r +
        4 * reducedFilteredLogCounting F (1 : ℂ) (n + 1 ≤ ·) r ≤
        ((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1))) *
          (characteristic f ⊤ r + characteristic g ⊤ r) +
          ((1 / 2 + 1 / ((n : ℝ) + 1)) * (CF1 + CG1 + CFv + CGv)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hCFv, hCGv] with r hr1 hrFv hrGv
    have htrF := truncatedLogCounting_eq_filtered_le_one_add_reduced_ge_two F (1 : ℂ) r
    have htrG := truncatedLogCounting_eq_filtered_le_one_add_reduced_ge_two G (1 : ℂ) r
    have h1eq : ∀ u : ℂ → ℂ, filteredLogCounting u (1 : ℂ) (· ≤ 1) r =
        filteredLogCounting u (1 : ℂ) (· = 1) r := fun u ↦
      congrFun (filteredLogCounting_congr_pred u (1 : ℂ) (P := (· ≤ 1)) (Q := (· = 1))
        fun k hk ↦ by omega) r
    have hF1_eq := h1eq F; have hG1_eq := h1eq G; have hFG_eq1 := (hlem22 r hr1).1
    have hFG_n1 : reducedFilteredLogCounting F (1 : ℂ) (n + 1 ≤ ·) r =
        reducedFilteredLogCounting G (1 : ℂ) (n + 1 ≤ ·) r := by
      have hdiv : reducedFilterDivisor (valueDivisor F (1 : ℂ)) (n + 1 ≤ ·) =
          reducedFilterDivisor (valueDivisor G (1 : ℂ)) (n + 1 ≤ ·) := by
        ext z
        have h1_iff : min (valueMultiplicity F (1 : ℂ) z : ℕ∞) ((n : ℕ∞) + 1) =
            min (valueMultiplicity G (1 : ℂ) z : ℕ∞) ((n : ℕ∞) + 1) := by
          simpa using shareValueWithWeight_iff.mp hshF z
        simp only [reducedFilterDivisor_valueDivisor_apply]
        by_cases h1 : n + 1 ≤ valueMultiplicity F (1 : ℂ) z
        · have h2 := ge_of_min_natCast_eq_of_ge h1_iff h1
          rw [ite_eq_left ⟨by omega, h1⟩, ite_eq_left ⟨by omega, h2⟩]
        · have h2 : ¬ n + 1 ≤ valueMultiplicity G (1 : ℂ) z := fun hg1 ↦
            h1 (ge_of_min_natCast_eq_of_ge h1_iff.symm hg1)
          rw [ite_eq_right (fun h ↦ h1 h.2), ite_eq_right (fun h ↦ h2 h.2)]
      rw [reducedFilteredLogCounting_def, reducedFilteredLogCounting_def, hdiv]
    have hhalfF := half_filtered_le_one_add_reduced_ge_two_add_two_mul_ge_succ_le F (1 : ℂ) hn hr1
    have hhalfG := half_filtered_le_one_add_reduced_ge_two_add_two_mul_ge_succ_le G (1 : ℂ) hn hr1
    have hNF_le := hCF1 r hr1; have hNG_le := hCG1 r hr1
    rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hrFv hrGv
    have hTF_le := (abs_le.mp hrFv).2; have hTG_le := (abs_le.mp hrGv).2
    have hsum_FG : logCounting F (1 : ℂ) r + logCounting G (1 : ℂ) r ≤
        (n : ℝ) * (characteristic f ⊤ r + characteristic g ⊤ r) + (CF1 + CG1 + CFv + CGv) := by
      linarith
    have hmul_c :=
      mul_le_mul_of_nonneg_left hsum_FG (by positivity : (0 : ℝ) ≤ 1 / 2 + 1 / ((n : ℝ) + 1))
    have hcoef_id : (1 / 2 + 1 / ((n : ℝ) + 1)) * (n : ℝ) =
        (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]; ring
    have hcomb := add_le_add hhalfF hhalfG
    dsimp only [F, G] at htrF htrG hF1_eq hG1_eq hFG_n1 hhalfF hhalfG hsum_FG hcomb ⊢
    linarith [show (1 / 2 + 1 / ((n : ℝ) + 1)) *
        ((n : ℝ) * (characteristic f ⊤ r + characteristic g ⊤ r) + (CF1 + CG1 + CFv + CGv)) =
        ((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1))) *
          (characteristic f ⊤ r + characteristic g ⊤ r) +
          ((1 / 2 + 1 / ((n : ℝ) + 1)) * (CF1 + CG1 + CFv + CGv)) by
      rw [mul_add, ← mul_assoc, hcoef_id]]
  let C_const : ℝ := (1 / 2 + 1 / ((n : ℝ) + 1)) * (CF1 + CG1 + CFv + CGv)
  let S_tot : ℝ → ℝ := fun r ↦ Sf r + Sg r + S₁ r + S₂ r + 3 * S₃ r + C_const
  have hS_to_f : ∀ {S}, IsSmallError g S → IsSmallError f S := fun {_} ↦
    isSmallError_of_share_S2_S3 ha hc hn hsep hf hg hnf hng hshare2 hshare3
  have hS_tot : IsSmallError f S_tot :=
    (((((hSf.add (hS_to_f hSg)).add ((isSmallError_auxF_iff ha b hc hn hf hnf S₁).mp hS₁)).add
      (hS_to_f ((isSmallError_auxF_iff ha b hc hn hg hng S₂).mp hS₂))).add
      (hS₃.const_mul 3)).add (IsSmallError.of_const_of_not_const hf hnf C_const))
  let gap : ℝ := ((n : ℝ) + 1) -
    ((n : ℝ) / ((n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)))
  have hgap_pos : 0 < gap := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have ⟨hm1, hp1⟩ : 0 < (n : ℝ) - 1 ∧ 0 < (n : ℝ) + 1 := ⟨by linarith, by linarith⟩
    have hgap_eq : gap = (((n : ℝ) - 3) * ((n : ℝ) ^ 2 + (n : ℝ) + 2) + 4) /
        (2 * ((n : ℝ) - 1) * ((n : ℝ) + 1)) := by
      dsimp only [gap]; field_simp [hm1.ne', hp1.ne']; ring
    rw [hgap_eq]; exact div_pos (by nlinarith) (mul_pos (mul_pos two_pos hm1) hp1)
  obtain ⟨E, hE, hS_bd⟩ := (isSmallError_def f S_tot).mp hS_tot
  have hTf_pos := (tendsto_characteristic_top_atTop hf hnf).eventually_gt_atTop 0
  have hTg_nn : ∀ᶠ r in atTop, 0 ≤ characteristic g ⊤ r :=
    (eventually_ge_atTop (1 : ℝ)).mono fun _ hr1 ↦ characteristic_nonneg hr1
  have hev : ∀ᶠ r in atTop, r ∉ E → False := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), h1_bd, hS_bd (gap / 2) (half_pos hgap_pos),
      hTf_pos, hTg_nn] with r hr1 h1r hSr hTfp hTgn hrE
    have hlogH : logCounting H ⊤ r ≤
        reducedFilteredLogCounting F (1 : ℂ) (n + 1 ≤ ·) r +
          reducedFilteredLogCounting f ⊤ (n - 1 ≤ ·) r +
          truncatedLogCounting f 0 r + truncatedLogCounting f (δ : WithTop ℂ) r +
          ramificationCounting f S_ram r + ramificationCounting g S_ram r := by
      have := Function.locallyFinsuppWithin.logCounting_le hdiv_H hr1
      simpa only [map_add, Pi.add_apply, ← logCounting_top, ← reducedFilteredLogCounting_def,
        logCounting_valueDivisor_truncate₁, ← ramificationCounting_def] using this
    have hsum_fg : ∀ (u : ℂ → ℂ), Meromorphic u →
        ∑ α ∈ S_ram, truncatedLogCounting u α r =
          truncatedLogCounting u ⊤ r + truncatedLogCounting u 0 r +
            truncatedLogCounting u (δ : WithTop ℂ) r +
            truncatedLogCounting (auxF a b c n u) (1 : ℂ) r := fun u hu ↦ by
      dsimp only [S_ram]
      rw [Finset.sum_insert htop_not_rest, Finset.sum_insert h0_not_rest,
        Finset.sum_insert hd_not_S2,
        sum_truncatedLogCounting_S2Finset_eq ha hc (by omega) hsep hu r]
      ring
    have hcard_r : (S_ram.card : ℝ) - 2 = (n : ℝ) + 1 := by rw [hcard]; push_cast; ring
    have hsf_r := hsmtf r hr1; rw [hcard_r, hsum_fg f hf] at hsf_r
    have hsg_r := hsmtg r hr1; rw [hcard_r, hsum_fg g hg] at hsg_r
    have hS1_r := hS1_sum_eq r; have h22 := (hlem22 r hr1).2
    have h23 := hlem23 r hr1; have htop := htop_bd r hr1
    dsimp only [F, G, H, δ] at hlogH hS1_r h1r
    have hS_le : S_tot r ≤ (gap / 2) * characteristic f ⊤ r := (abs_le.mp (hSr hrE)).2
    have hgap_le : gap * (characteristic f ⊤ r + characteristic g ⊤ r) ≤ S_tot r := by
      dsimp only [gap, S_tot, C_const]; linarith
    nlinarith [show 0 < characteristic f ⊤ r + characteristic g ⊤ r by linarith]
  obtain ⟨r, hrE, hr_imp⟩ := (hE.frequently_notMem.and_eventually hev).exists
  exact hr_imp hrE

end Theorem12Case1
end Papers.arxiv_2005_05780
