module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Brandes and Igor E. Shparlinski, "Two-dimensional Weyl sums failing square-root
cancellation along lines", arXiv:2012.08877v1 (https://arxiv.org/abs/2012.08877v1; Arkiv för
Matematik 61 (2023), no. 2, Art. 1, DOI: https://doi.org/10.4310/arkiv.2023.v61.n2.a1). Original
paper copyright (c) 2020, 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2012_08877.Defs

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierWeil
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Data.ZMod.Count

/-!
# Rational Approximation of Linear-Polynomial Weyl Sums and Weil Curve Bounds

This module establishes the Weil exponential sum bound for univariate polynomials over prime
fields $\mathbb{Z}/p\mathbb{Z}$, sharpens it to the complete modular sum
`Papers.«arxiv_2012_08877».completeLinearPolySum`, proves Vaughan's Lemma 4.2 comparing the
linear exponential
sum against `Papers.«arxiv_2012_08877».linearOscIntegral`, and derives the major-arc rational
approximation
theorem (Lemma 1) for `Papers.«arxiv_2012_08877».linearPolyWeylSum`, together with compiling
counterexamples
for statement and proof discrepancies in the source.

## Main declarations

- `Papers.«arxiv_2012_08877».norm_sum_stdAddChar_poly_eval_le`: Weil bound
  $\|\sum_{x \in \mathbb{F}_p} e_p(P(x))\| \le (\deg P - 1)\sqrt{p}$ for $P \in \mathbb{F}_p[X]$
  with $1 \le \deg P$ and $p \nmid \deg P$.
- `Papers.«arxiv_2012_08877».norm_completeLinearPolySum_le_of_not_dvd`: bound
  $\|S(p; a, c)\| \le (\deg \varphi - 1)\sqrt{p}$ when $p \nmid \mathrm{lc}(\varphi)$,
  $p \nmid \deg \varphi$, and $p \nmid c$.
- `Papers.«arxiv_2012_08877».norm_completeLinearPolySum_le_of_prime`: sharpened bound
  $\|S(p; a, c)\| \le (\deg \varphi - 1)\sqrt{p}$ requiring only $p \ne 2 \vee \deg \varphi \ne 2$
  when $p \nmid \mathrm{lc}(\varphi)$ and $p \nmid c$.
- `Papers.«arxiv_2012_08877».norm_linearSum_sub_linearOscIntegral_le`: Vaughan's Lemma 4.2, giving
  $\|\sum_{1 \le x \le P} e(\eta x) - I(\eta)\| \le 4$ for $P \ge 0$ and $|\eta| \le 1/2$.
- `Papers.«arxiv_2012_08877».exists_const_norm_linearPolyWeylSum_sub_le`: Lemma 1, proving
  $\|g(\alpha, c/p) - p^{-1} S(p; a, c) I(\alpha - a/p)\| \le C \sqrt{p} \log p$ uniformly for
  all primes $p$, $\gcd(c, p) = 1$, $P \ge 0$, and $|\alpha - a/p| \le (2p)^{-1}$.
- `Papers.«arxiv_2012_08877».erratum_S_bd_inverted_dvd`,
  `Papers.«arxiv_2012_08877».erratum_S_bd_p_dvd_leadingCoeff`,
  `Papers.«arxiv_2012_08877».erratum_S_bd_p_two_deg_two`,
  `Papers.«arxiv_2012_08877».erratum_S_bd_nonreal`,
  `Papers.«arxiv_2012_08877».erratum_L1_proof_f_ne_g`,
  `Papers.«arxiv_2012_08877».erratum_L1_proof_vaughan_at_b_eq_p`:
  formal witnesses documenting the source discrepancies around Eq. (2.3) and Lemma 1 (see
  `README.md`).

## Source correspondence

- `main.tex` (`arXiv:2012.08877v1`):
  - Eq. (2.3) (Section 2.1): `Papers.«arxiv_2012_08877».norm_sum_stdAddChar_poly_eval_le`,
    `Papers.«arxiv_2012_08877».norm_completeLinearPolySum_le_of_not_dvd`,
    `Papers.«arxiv_2012_08877».norm_completeLinearPolySum_le_of_prime`.
  - Section 2.1, proof of Lemma 1 (Vaughan, *The Hardy--Littlewood Method*, Lemma 4.2):
    `Papers.«arxiv_2012_08877».norm_linearSum_sub_linearOscIntegral_le`.
  - Lemma 1 (Section 2.1): `Papers.«arxiv_2012_08877».exists_const_norm_linearPolyWeylSum_sub_le`.
-/

public section

open scoped Polynomial
open CircleMethod

namespace Papers.«arxiv_2012_08877»

/-! ### Weil exponential sum bounds for polynomials over `ZMod p` -/

/-- **Weil exponential sum bound for polynomials over prime fields**: for a prime $p$ and a
polynomial $P \in (\mathbb{Z}/p\mathbb{Z})[X]$ with $1 \le \deg P$ and $p \nmid \deg P$,
$\|\sum_{x \in \mathbb{F}_p} e_p(P(x))\| \le (\deg P - 1)\sqrt{p}$. -/
theorem norm_sum_stdAddChar_poly_eval_le {p : ℕ} [Fact p.Prime] {P : (ZMod p)[X]}
    (hdeg : 1 ≤ P.natDegree) (hndvd : ¬ p ∣ P.natDegree) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (P.eval x) : ℂ)‖ ≤
      ((P.natDegree : ℝ) - 1) * Real.sqrt p := by
  classical
  have hK : TauCeti.IsFunctionField (ZMod p) (RatFunc (ZMod p)) :=
    TauCeti.IsFunctionField.ratFunc (ZMod p)
  have hex : IsIntegrallyClosedIn (ZMod p) (RatFunc (ZMod p)) :=
    TauCeti.isIntegrallyClosedIn_ratFunc
  let S : Finset (TauCeti.Place (ZMod p) (RatFunc (ZMod p))) := {TauCeti.Place.infty (ZMod p)}
  let m : TauCeti.Place (ZMod p) (RatFunc (ZMod p)) → ℕ := fun _ ↦ P.natDegree
  let x : RatFunc (ZMod p) := algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  have hx0 : x ≠ 0 := RatFunc.algebraMap_ne_zero hP0
  have hord : ∀ Q ∈ S, Q.ord x = -(m Q : ℤ) := by
    intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    rw [TauCeti.Place.ord_def, TauCeti.Place.valuation_infty_apply hx0, WithZero.log_exp,
      show x = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P from rfl,
      RatFunc.intDegree_polynomial]
  have hprime : ∀ Q ∈ S, ¬ p ∣ m Q := fun _ _ ↦ hndvd
  have hreg : ∀ Q : TauCeti.Place (ZMod p) (RatFunc (ZMod p)), Q ∉ S → x ∈ Q.integers := by
    intro Q hQS
    rcases TauCeti.Place.eq_infty_or_exists_eq_ofPrime Q with rfl | ⟨q, rfl⟩
    · exact (hQS (Finset.mem_singleton_self _)).elim
    · exact TauCeti.Place.algebraMap_mem_integers_ofPrime (ZMod p) (RatFunc (ZMod p)) q P
  have hbound := TauCeti.norm_sum_stdAddChar_placeTraceEval_le hK hex S m
    (Finset.singleton_nonempty _) hord hprime hreg
  have hsum_eq : ∑ Q ∈ (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (ZMod.stdAddChar (TauCeti.placeTraceEval Q x) : ℂ) =
      ∑ a : ZMod p, (ZMod.stdAddChar (P.eval a) : ℂ) := by
    symm
    refine Finset.sum_nbij
      (fun a : ZMod p ↦ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a))
      ?_ ?_ ?_ ?_
    · intro a _
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      exact ⟨TauCeti.Place.degree_adicOfIrreducible_X_sub_C a,
        TauCeti.Place.adicOfIrreducible_ne_infty _⟩
    · intro a _ b _ h
      exact TauCeti.Place.adicOfIrreducible_X_sub_C_injective h
    · intro Q hQ
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton] at hQ
      rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hQ.1 with
        rfl | ⟨a, rfl⟩
      · exact (hQ.2 rfl).elim
      · exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
    · intro a _
      let Q := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
      have hQa : Q ∉ S := by
        rw [Finset.mem_singleton]
        exact TauCeti.Place.adicOfIrreducible_ne_infty _
      have hxQ : x ∈ Q.integers := hreg Q hQa
      have hX : (RatFunc.X : RatFunc (ZMod p)) ∈ Q.integers :=
        TauCeti.Place.X_mem_integers_adicOfIrreducible _
      have hx_aeval : (⟨x, hxQ⟩ : Q.integers) =
          Polynomial.aeval (⟨RatFunc.X, hX⟩ : Q.integers) P := by
        apply Subtype.ext
        rw [TauCeti.Place.coe_aeval_integers]
        change algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P =
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod p)) P
        rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
          Polynomial.aeval_X_left_apply]
      have hres : IsLocalRing.residue Q.integers ⟨x, hxQ⟩ =
          algebraMap (ZMod p) Q.ResidueField (P.eval a) := by
        rw [hx_aeval, TauCeti.Place.residue_aeval,
          TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C, Polynomial.aeval_def]
        exact (Polynomial.hom_eval₂ P (RingHom.id (ZMod p))
          (algebraMap (ZMod p) Q.ResidueField) a).symm
      rw [TauCeti.placeTraceEval_eq_of_degree_eq_one
        (TauCeti.Place.degree_adicOfIrreducible_X_sub_C a) hxQ (P.eval a) hres]
  have hrhs : ((2 * (TauCeti.genus (ZMod p) (RatFunc (ZMod p)) : ℤ) - 2 +
        ∑ Q ∈ S, ((m Q : ℤ) + 1) * (Q.degree : ℤ) : ℤ) : ℝ) * Real.sqrt p =
      ((P.natDegree : ℝ) - 1) * Real.sqrt p := by
    rw [TauCeti.genus_ratFunc (ZMod p), Finset.sum_singleton, TauCeti.Place.degree_infty]
    push_cast
    ring
  rw [hsum_eq, hrhs] at hbound
  exact hbound

/-- **Weil bound on `CircleMethod.completeLinearPolySum`**: for $\varphi \in \mathbb{Z}[X]$ with
$\deg \varphi \ge 2$, any $a, c \in \mathbb{Z}$, and a prime $p$ dividing neither $\deg \varphi$,
$\mathrm{lc}(\varphi)$, nor $c$, one has $\|S(p; a, c)\| \le (\deg \varphi - 1)\sqrt{p}$. -/
theorem norm_completeLinearPolySum_le_of_not_dvd {φ : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hdeg : 2 ≤ φ.natDegree) (hlc : ¬ (p : ℤ) ∣ φ.leadingCoeff)
    (hpdeg : ¬ p ∣ φ.natDegree) (a : ℤ) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    ‖completeLinearPolySum φ p a c‖ ≤ ((φ.natDegree : ℝ) - 1) * Real.sqrt p := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  rw [completeLinearPolySum_eq_sum_stdAddChar]
  let P : (ZMod p)[X] :=
    Polynomial.C (a : ZMod p) * Polynomial.X +
      Polynomial.C (c : ZMod p) * φ.map (Int.castRingHom (ZMod p))
  have hsum : ∑ x : ZMod p, (ZMod.stdAddChar
        ((a : ZMod p) * x + (c : ZMod p) * (φ.map (Int.castRingHom (ZMod p))).eval x) : ℂ) =
      ∑ x : ZMod p, (ZMod.stdAddChar (P.eval x) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [P]
  have hlc_ne : (φ.leadingCoeff : ZMod p) ≠ 0 := by
    intro h0
    exact hlc ((ZMod.intCast_zmod_eq_zero_iff_dvd φ.leadingCoeff p).mp h0)
  have hmap_deg : (φ.map (Int.castRingHom (ZMod p))).natDegree = φ.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by simpa using hlc_ne)
  have hc_ne : (c : ZMod p) ≠ 0 := by
    intro h0
    exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  have hcmul_deg :
      (Polynomial.C (c : ZMod p) * φ.map (Int.castRingHom (ZMod p))).natDegree = φ.natDegree := by
    rw [Polynomial.natDegree_C_mul hc_ne, hmap_deg]
  have hlin_deg : (Polynomial.C (a : ZMod p) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hP_deg : P.natDegree = φ.natDegree := by
    dsimp [P]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hcmul_deg]
  rw [hsum]
  have hbd := norm_sum_stdAddChar_poly_eval_le (p := p) (P := P) (by omega) (by rwa [hP_deg])
  rwa [hP_deg] at hbd

/-- **Sharpened Weil bound on `CircleMethod.completeLinearPolySum`** for prime moduli: for
$\varphi \in \mathbb{Z}[X]$ with $\deg \varphi \ge 2$, any $a, c \in \mathbb{Z}$, and a prime $p$
with $p \nmid \mathrm{lc}(\varphi)$, $p \nmid c$, and $(p, \deg \varphi) \ne (2, 2)$, one has
$\|S(p; a, c)\| \le (\deg \varphi - 1)\sqrt{p}$ (when $p \mid \deg \varphi$ and
$(p, \deg \varphi) \ne (2, 2)$, the trivial bound $p$ already satisfies
$p \le (\deg \varphi - 1)\sqrt{p}$). -/
theorem norm_completeLinearPolySum_le_of_prime {φ : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hdeg : 2 ≤ φ.natDegree) (hlc : ¬ (p : ℤ) ∣ φ.leadingCoeff)
    (hpk : p ≠ 2 ∨ φ.natDegree ≠ 2) (a : ℤ) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    ‖completeLinearPolySum φ p a c‖ ≤ ((φ.natDegree : ℝ) - 1) * Real.sqrt p := by
  by_cases hpdeg : p ∣ φ.natDegree
  · have htriv := norm_completeLinearPolySum_le φ p a c
    have hle : p ≤ φ.natDegree := Nat.le_of_dvd (by omega) hpdeg
    have hp2 : 2 ≤ p := hp.two_le
    have hsq_nat : p ≤ (φ.natDegree - 1) ^ 2 := by
      rcases eq_or_ne p 2 with rfl | hp_ne2
      · have hk_ne2 : φ.natDegree ≠ 2 := hpk.resolve_left (by simp)
        obtain ⟨m, hm⟩ := hpdeg
        have hk3 : 3 ≤ φ.natDegree - 1 := by omega
        calc 2 ≤ 3 * 3 := by norm_num
          _ ≤ (φ.natDegree - 1) * (φ.natDegree - 1) := Nat.mul_le_mul hk3 hk3
          _ = (φ.natDegree - 1) ^ 2 := (sq _).symm
      · have hp3 : 3 ≤ p := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp3
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, show 3 + k + d - 1 = 2 + k + d by omega]
        nlinarith
    have hsq_real : (p : ℝ) ≤ ((φ.natDegree : ℝ) - 1) ^ 2 := by
      have h1 : (p : ℝ) ≤ ((φ.natDegree - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hsq_nat
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
      exact h1
    have hsqrt_le : Real.sqrt p ≤ (φ.natDegree : ℝ) - 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith [show (2 : ℝ) ≤ φ.natDegree by exact_mod_cast hdeg],
        hsq_real⟩
    have hp_le : (p : ℝ) ≤ ((φ.natDegree : ℝ) - 1) * Real.sqrt p := by
      calc (p : ℝ) = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
        _ ≤ ((φ.natDegree : ℝ) - 1) * Real.sqrt p :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg p)
    exact htriv.trans hp_le
  · exact norm_completeLinearPolySum_le_of_not_dvd hp hdeg hlc hpdeg a hc

/-! ### Linear sum–integral comparison and major-arc rational approximation -/

private lemma abs_mul_cos_sub_sin_le (θ : ℝ) : |θ * Real.cos θ - Real.sin θ| ≤ |θ| ^ 3 / 2 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → |t * Real.cos t - Real.sin t| ≤ t ^ 3 / 2 := by
    intro t ht
    have h1 : t * Real.cos t - Real.sin t ≤ t ^ 3 / 2 := by
      have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one t) ht
      have hs := Real.sin_ge_sub_cube ht
      have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
      linarith
    have h2 : -(t ^ 3 / 2) ≤ t * Real.cos t - Real.sin t := by
      have hc := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := t)) ht
      have hs := Real.sin_le ht
      linarith [show t * (1 - t ^ 2 / 2) = t - t ^ 3 / 2 by ring]
    exact abs_le.mpr ⟨h2, h1⟩
  rcases le_or_gt 0 θ with hθ | hθ
  · rw [abs_of_nonneg hθ]
    exact hnonneg θ hθ
  · have hneg : |θ * Real.cos θ - Real.sin θ| = |(-θ) * Real.cos (-θ) - Real.sin (-θ)| := by
      rw [Real.cos_neg, Real.sin_neg, ← abs_neg]
      congr 1
      ring
    rw [hneg, abs_of_neg hθ]
    exact hnonneg (-θ) (neg_pos.mpr hθ).le

private lemma norm_stdExp_div_sub_one_sub_inv_le {η : ℝ} (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) :
    ‖stdExp η / (stdExp η - 1) - 1 / (2 * Real.pi * Complex.I * η)‖ ≤ 3 / 2 := by
  set θ : ℝ := Real.pi * η
  have hθ0 : θ ≠ 0 := mul_ne_zero Real.pi_ne_zero hη0
  have hθ_abs : |θ| ≤ Real.pi / 2 := by
    rw [show θ = Real.pi * η from rfl, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin_lb : (2 / Real.pi) * |θ| ≤ |Real.sin θ| := Real.mul_abs_le_abs_sin hθ_abs
  have hsin_pos : 0 < |Real.sin θ| := lt_of_lt_of_le (by positivity) hsin_lb
  have hsin_ne : Real.sin θ ≠ 0 := abs_pos.mp hsin_pos
  have hcot : stdExp η / (stdExp η - 1) - 1 / (2 * Real.pi * Complex.I * η) =
      (1 / 2 : ℂ) - Complex.I * (((Real.cos θ / Real.sin θ - 1 / θ) / 2 : ℝ) : ℂ) := by
    set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set winv : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
    have hw_mul : w * winv = 1 := by
      dsimp [w, winv]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hw_eq : w = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      dsimp [w]
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hwinv_eq : winv = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      dsimp [winv]
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have hstd : stdExp η = w * w := by
      rw [stdExp_def]
      dsimp [w]
      rw [← Complex.exp_add]
      congr 1
      dsimp [θ]
      push_cast
      ring
    have hsub : stdExp η - 1 = w * (2 * (Real.sin θ : ℂ) * Complex.I) := by
      rw [hstd, ← hw_mul]
      have hdiff : w - winv = 2 * (Real.sin θ : ℂ) * Complex.I := by
        rw [hw_eq, hwinv_eq]
        ring
      calc w * w - w * winv = w * (w - winv) := by ring
        _ = w * (2 * (Real.sin θ : ℂ) * Complex.I) := by rw [hdiff]
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hsinC_ne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
    have hθC_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ0
    have hpiη : (2 : ℂ) * Real.pi * Complex.I * η = 2 * (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [hsub, hstd, mul_div_mul_left _ _ hw_ne, hw_eq, hpiη]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hsinC_ne, hθC_ne, Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcot_abs : |Real.cos θ / Real.sin θ - 1 / θ| ≤ Real.pi ^ 2 / 8 := by
    rw [div_sub_div _ _ hsin_ne hθ0, mul_one, mul_comm (Real.cos θ) θ, abs_div, abs_mul]
    have hnum := abs_mul_cos_sub_sin_le θ
    have hden_pos : 0 < (2 / Real.pi) * |θ| ^ 2 := by positivity
    have hden_le : (2 / Real.pi) * |θ| ^ 2 ≤ |Real.sin θ| * |θ| := by
      calc (2 / Real.pi) * |θ| ^ 2 = ((2 / Real.pi) * |θ|) * |θ| := by ring
        _ ≤ |Real.sin θ| * |θ| := mul_le_mul_of_nonneg_right hsin_lb (abs_nonneg θ)
    calc |θ * Real.cos θ - Real.sin θ| / (|Real.sin θ| * |θ|)
        ≤ (|θ| ^ 3 / 2) / ((2 / Real.pi) * |θ| ^ 2) :=
          div_le_div₀ (by positivity) hnum hden_pos hden_le
      _ = Real.pi * |θ| / 4 := by
          have hθ_ne : |θ| ≠ 0 := abs_ne_zero.mpr hθ0
          field_simp [Real.pi_ne_zero, hθ_ne]
          ring
      _ ≤ Real.pi * (Real.pi / 2) / 4 := by gcongr
      _ = Real.pi ^ 2 / 8 := by ring
  rw [hcot]
  have hpi2 : Real.pi ^ 2 / 8 < 5 / 4 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  calc ‖(1 / 2 : ℂ) - Complex.I * (((Real.cos θ / Real.sin θ - 1 / θ) / 2 : ℝ) : ℂ)‖
      ≤ ‖(1 / 2 : ℂ)‖ + ‖Complex.I * (((Real.cos θ / Real.sin θ - 1 / θ) / 2 : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ = 1 / 2 + |Real.cos θ / Real.sin θ - 1 / θ| / 2 := by
        rw [norm_div, norm_one, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ 1 / 2 + (Real.pi ^ 2 / 8) / 2 := by gcongr
    _ ≤ 3 / 2 := by linarith

/-- **Linear exponential sum–oscillatory integral comparison**: for $P \ge 0$ and
$|\eta| \le 1/2$, the linear exponential sum $\sum_{1 \le x \le P} e(\eta x)$ agrees with
`CircleMethod.linearOscIntegral P η` within $4$. -/
theorem norm_linearSum_sub_linearOscIntegral_le {P η : ℝ} (hP : 0 ≤ P) (hη : |η| ≤ 1 / 2) :
    ‖(∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (η * (x : ℝ))) - linearOscIntegral P η‖ ≤ 4 := by
  by_cases hη0 : η = 0
  · subst hη0
    simp only [zero_mul, stdExp_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one, linearOscIntegral_zero_freq]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hlo : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le hP
    have hhi : P < (⌊P⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one P
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · set N : ℕ := ⌊P⌋₊
    have hN_lo : (N : ℝ) ≤ P := Nat.floor_le hP
    have hN_hi : P < (N : ℝ) + 1 := Nat.lt_floor_add_one P
    have hcont : Continuous fun x : ℝ ↦ stdExp (η * x) := by fun_prop
    have hI_diff : ‖linearOscIntegral (N : ℝ) η - linearOscIntegral P η‖ ≤ 1 := by
      rw [linearOscIntegral_def, linearOscIntegral_def,
        intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _)
          (hcont.intervalIntegrable _ _)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := P)
        (b := (N : ℝ)) (f := fun x ↦ stdExp (η * x)) fun x _ ↦ (norm_stdExp _).le
      rw [one_mul, abs_sub_comm, abs_of_nonneg (by linarith)] at hbd
      linarith
    have hz_ne : stdExp η ≠ 1 := by
      intro h1
      have h4 := four_mul_distInt_le_norm_stdExp_sub_one η
      rw [h1, sub_self, norm_zero] at h4
      have hd0 : Real.distInt η = 0 := by linarith [Real.distInt_nonneg η]
      obtain ⟨m, rfl⟩ := Real.distInt_eq_zero_iff.mp hd0
      have hm0 : m ≠ 0 := by exact_mod_cast hη0
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      linarith
    have hgeom : ∑ x ∈ Finset.Icc 1 N, stdExp (η * (x : ℝ)) =
        (stdExp η / (stdExp η - 1)) * (stdExp (η * (N : ℝ)) - 1) := by
      have hbij : ∑ x ∈ Finset.Icc 1 N, stdExp (η * (x : ℝ)) =
          stdExp η * ∑ k ∈ Finset.range N, stdExp η ^ k := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun k ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc]
          omega
        · intro k₁ _ k₂ _ heq
          dsimp only at heq
          omega
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_Icc] at hx
          refine ⟨x - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
          dsimp only
          omega
        · intro k _
          rw [← stdExp_nat_mul, show η * ((k + 1 : ℕ) : ℝ) = η + (k : ℕ) * η by
            push_cast; ring, stdExp_add]
      rw [hbij, geom_sum_eq hz_ne, ← stdExp_nat_mul, mul_comm (N : ℝ) η]
      ring
    have hfac_norm := norm_stdExp_div_sub_one_sub_inv_le hη0 hη
    have hS_diff : ‖(∑ x ∈ Finset.Icc 1 N, stdExp (η * (x : ℝ))) -
        linearOscIntegral (N : ℝ) η‖ ≤ 3 := by
      rw [hgeom, linearOscIntegral_eq_div (N : ℝ) hη0]
      have hrew : (stdExp η / (stdExp η - 1)) * (stdExp (η * (N : ℝ)) - 1) -
            (stdExp (η * (N : ℝ)) - 1) / (2 * Real.pi * Complex.I * η) =
          (stdExp (η * (N : ℝ)) - 1) *
            (stdExp η / (stdExp η - 1) - 1 / (2 * Real.pi * Complex.I * η)) := by ring
      rw [hrew, norm_mul]
      have h1 : ‖stdExp (η * (N : ℝ)) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_stdExp, norm_one]; norm_num)
      nlinarith [norm_nonneg (stdExp (η * (N : ℝ)) - 1),
        norm_nonneg (stdExp η / (stdExp η - 1) - 1 / (2 * Real.pi * Complex.I * η))]
    have htri : (∑ x ∈ Finset.Icc 1 N, stdExp (η * (x : ℝ))) - linearOscIntegral P η =
        ((∑ x ∈ Finset.Icc 1 N, stdExp (η * (x : ℝ))) - linearOscIntegral (N : ℝ) η) +
          (linearOscIntegral (N : ℝ) η - linearOscIntegral P η) := by ring
    rw [htri]
    exact (norm_add_le _ _).trans (by linarith)

private lemma linearPolyWeylSum_eq_sum_range_completeLinearPolySum
    (φ : ℤ[X]) {p : ℕ} (hp : 0 < p) (a c : ℤ) (P β : ℝ) :
    linearPolyWeylSum φ P ((a : ℝ) / p + β) ((c : ℝ) / p) =
      (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p,
        completeLinearPolySum φ p (a + b) c *
          ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ)) := by
  have hp_nz : NeZero p := ⟨hp.ne'⟩
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpR_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hsum_b : ∀ b ∈ Finset.range p,
      completeLinearPolySum φ p (a + b) c *
          ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ)) =
        ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, ∑ y ∈ Finset.range p,
          stdExp (β * (x : ℝ) + ((a * (y : ℤ) + c * φ.eval (y : ℤ) : ℤ) : ℝ) / p) *
            stdExp ((((b : ℤ) * ((y : ℤ) - (x : ℤ)) : ℤ) : ℝ) / p) := by
    intro b _
    rw [completeLinearPolySum_eq_sum_range, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← stdExp_add, ← stdExp_add]
    congr 1
    push_cast
    field_simp [hpR_ne]
    ring
  rw [Finset.sum_congr rfl hsum_b, Finset.sum_comm]
  have hinner : ∀ x ∈ Finset.Icc 1 ⌊P⌋₊,
      (∑ b ∈ Finset.range p, ∑ y ∈ Finset.range p,
        stdExp (β * (x : ℝ) + ((a * (y : ℤ) + c * φ.eval (y : ℤ) : ℤ) : ℝ) / p) *
          stdExp ((((b : ℤ) * ((y : ℤ) - (x : ℤ)) : ℤ) : ℝ) / p)) =
      (p : ℂ) * stdExp (((a : ℝ) / p + β) * (x : ℝ) +
        ((c : ℝ) / p) * ((φ.eval (x : ℤ) : ℤ) : ℝ)) := by
    intro x _
    rw [Finset.sum_comm]
    have hortho : ∀ y ∈ Finset.range p,
        (∑ b ∈ Finset.range p,
          stdExp (β * (x : ℝ) + ((a * (y : ℤ) + c * φ.eval (y : ℤ) : ℤ) : ℝ) / p) *
            stdExp ((((b : ℤ) * ((y : ℤ) - (x : ℤ)) : ℤ) : ℝ) / p)) =
        if y = x % p then
          (p : ℂ) * stdExp (β * (x : ℝ) + ((a * (y : ℤ) + c * φ.eval (y : ℤ) : ℤ) : ℝ) / p)
        else 0 := by
      intro y hy
      rw [← Finset.mul_sum]
      have hchar : ∑ b ∈ Finset.range p,
            stdExp ((((b : ℤ) * ((y : ℤ) - (x : ℤ)) : ℤ) : ℝ) / p) =
          ∑ b : ZMod p, (ZMod.stdAddChar (b * (((y : ℤ) - (x : ℤ) : ℤ) : ZMod p)) : ℂ) := by
        rw [← ZMod.sum_val_eq_sum_range]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [stdExp_div_eq_stdAddChar]
        congr 1
        simp
      rw [hchar, ZMod.sum_stdAddChar_mul_right]
      have hmod_iff : (((y : ℤ) - (x : ℤ) : ℤ) : ZMod p) = 0 ↔ y = x % p := by
        rw [Int.cast_sub, sub_eq_zero, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.mp hy)]
      simp_rw [hmod_iff]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hortho, Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.mod_lt x hp, ↓reduceIte]
    congr 1
    set y : ℕ := x % p
    have hy_mod : ((y : ℤ) : ZMod p) = ((x : ℤ) : ZMod p) := by
      simp [y]
    have hpoly_mod : ((φ.eval (y : ℤ) : ℤ) : ZMod p) = ((φ.eval (x : ℤ) : ℤ) : ZMod p) := by
      change (Int.castRingHom (ZMod p)) (φ.eval (y : ℤ)) =
        (Int.castRingHom (ZMod p)) (φ.eval (x : ℤ))
      rw [← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply]
      exact congrArg (fun z : ZMod p ↦ (φ.map (Int.castRingHom (ZMod p))).eval z) hy_mod
    have hcongr_diff : ((a * (y : ℤ) + c * φ.eval (y : ℤ) -
        (a * (x : ℤ) + c * φ.eval (x : ℤ)) : ℤ) : ZMod p) = 0 := by
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, hy_mod, hpoly_mod, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcongr_diff
    have harg : β * (x : ℝ) + ((a * (y : ℤ) + c * φ.eval (y : ℤ) : ℤ) : ℝ) / p =
        (((a : ℝ) / p + β) * (x : ℝ) + ((c : ℝ) / p) * ((φ.eval (x : ℤ) : ℤ) : ℝ)) +
          (k : ℝ) := by
      have hkR : (a : ℝ) * (y : ℝ) + (c : ℝ) * ((φ.eval (y : ℤ) : ℤ) : ℝ) -
          ((a : ℝ) * (x : ℝ) + (c : ℝ) * ((φ.eval (x : ℤ) : ℤ) : ℝ)) = (p : ℝ) * (k : ℝ) := by
        exact_mod_cast hk
      push_cast
      field_simp [hpR_ne]
      linarith
    rw [harg, stdExp_add_intCast]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hpC_ne,
    one_mul, linearPolyWeylSum_def]

private lemma distInt_sub_div_ge_min {p b : ℕ} {β : ℝ} (hb1 : 1 ≤ b) (hbp : b ≤ p - 1)
    (hβ : |β| ≤ 1 / (2 * (p : ℝ))) :
    ((min b (p - b) : ℕ) : ℝ) / (2 * (p : ℝ)) ≤ Real.distInt (β - (b : ℝ) / p) := by
  set m : ℕ := min b (p - b)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hm1 : 1 ≤ m := le_min hb1 (by omega)
  have hrat : (m : ℝ) / p ≤ Real.distInt ((b : ℝ) / p) := by
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq ((b : ℝ) / p)
    rw [hk]
    rcases le_or_gt k 0 with hk0 | hk1
    · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      have hm_le : (m : ℝ) ≤ b := by exact_mod_cast min_le_left b (p - b)
      have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) / p := by positivity
      have h0 : 0 ≤ (b : ℝ) / p - k := by linarith
      rw [abs_of_nonneg h0]
      calc (m : ℝ) / p ≤ (b : ℝ) / p := div_le_div_of_nonneg_right hm_le hp_pos.le
        _ ≤ (b : ℝ) / p - k := by linarith
    · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hbpR : (b : ℝ) ≤ p := by exact_mod_cast (by omega : b ≤ p)
      have hm_le : (m : ℝ) ≤ ((p - b : ℕ) : ℝ) := by exact_mod_cast min_le_right b (p - b)
      have hsub_cast : ((p - b : ℕ) : ℝ) = (p : ℝ) - b := by
        rw [Nat.cast_sub (by omega)]
      have h0 : (b : ℝ) / p - k ≤ 0 := by
        rw [sub_nonpos]
        calc (b : ℝ) / p ≤ (p : ℝ) / p := div_le_div_of_nonneg_right hbpR hp_pos.le
          _ = 1 := div_self hp_pos.ne'
          _ ≤ k := hkR
      rw [abs_of_nonpos h0, neg_sub]
      calc (m : ℝ) / p ≤ ((p - b : ℕ) : ℝ) / p := div_le_div_of_nonneg_right hm_le hp_pos.le
        _ = 1 - (b : ℝ) / p := by rw [hsub_cast]; field_simp [hp_pos.ne']
        _ ≤ k - (b : ℝ) / p := by linarith
  have htri : Real.distInt ((b : ℝ) / p) ≤ Real.distInt (β - (b : ℝ) / p) + Real.distInt β := by
    have h1 := Real.distInt_add_le ((b : ℝ) / p - β) β
    rw [sub_add_cancel, Real.distInt_sub_comm] at h1
    exact h1
  have hβ_dist : Real.distInt β ≤ 1 / (2 * (p : ℝ)) :=
    (Real.distInt_le_abs_sub_int β 0).trans (by simpa using hβ)
  have hm_div : 1 / (2 * (p : ℝ)) ≤ (m : ℝ) / (2 * (p : ℝ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hm1) (by positivity)
  have hsub : (m : ℝ) / p - (m : ℝ) / (2 * (p : ℝ)) = (m : ℝ) / (2 * (p : ℝ)) := by
    field_simp [hp_pos.ne']; ring
  linarith

private lemma sum_Icc_inv_min_le (p : ℕ) (hp : 2 ≤ p) :
    ∑ b ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / ((min b (p - b) : ℕ) : ℝ) ≤ 5 * Real.log p := by
  have hpt : ∀ b ∈ Finset.Icc 1 (p - 1),
      (1 : ℝ) / ((min b (p - b) : ℕ) : ℝ) ≤ 1 / (b : ℝ) + 1 / ((p - b : ℕ) : ℝ) := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    rcases le_total b (p - b) with hle | hle
    · rw [min_eq_left hle]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hle]
      exact le_add_of_nonneg_left (by positivity)
  have hsymm : ∑ b ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / ((p - b : ℕ) : ℝ) =
      ∑ b ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / (b : ℝ) := by
    refine Finset.sum_nbij (fun b ↦ p - b) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro b hb
      rw [Finset.mem_Icc] at hb ⊢
      omega
    · intro b₁ hb₁ b₂ hb₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂
      dsimp only at heq
      omega
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_Icc] at hb
      refine ⟨p - b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
  have hharm : ∑ b ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / (b : ℝ) ≤ 1 + Real.log p := by
    calc ∑ b ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / (b : ℝ)
        = ∑ b ∈ Finset.Icc 1 (p - 1), (b : ℝ)⁻¹ := by simp [one_div]
      _ ≤ ∑ b ∈ Finset.Icc 1 p, (b : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
            fun _ _ _ ↦ by positivity
      _ = (harmonic p : ℝ) := by simp [harmonic_eq_sum_Icc]
      _ ≤ 1 + Real.log p := harmonic_le_one_add_log p
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log p := by
    have hle : Real.log 2 ≤ Real.log p := Real.log_le_log zero_lt_two (by exact_mod_cast hp)
    linarith [Real.log_two_gt_d9]
  calc ∑ b ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / ((min b (p - b) : ℕ) : ℝ)
      ≤ ∑ b ∈ Finset.Icc 1 (p - 1), (1 / (b : ℝ) + 1 / ((p - b : ℕ) : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ b ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / (b : ℝ) := by
        rw [Finset.sum_add_distrib, hsymm, two_mul]
    _ ≤ 2 * (1 + Real.log p) := by linarith
    _ ≤ 5 * Real.log p := by linarith

private lemma norm_tail_sum_le (φ : ℤ[X]) {p : ℕ} (hp : 2 ≤ p) (a c : ℤ) (P : ℝ) {β B : ℝ}
    (hβ : |β| ≤ 1 / (2 * (p : ℝ))) (hB : 0 ≤ B)
    (hS : ∀ b ∈ Finset.Icc 1 (p - 1), ‖completeLinearPolySum φ p (a + b) c‖ ≤ B) :
    ‖(p : ℂ)⁻¹ * ∑ b ∈ Finset.Icc 1 (p - 1), completeLinearPolySum φ p (a + b) c *
        ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ))‖ ≤
      10 * B * Real.log p := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlin_bd : ∀ b ∈ Finset.Icc 1 (p - 1),
      ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ))‖ ≤
        2 * (p : ℝ) / ((min b (p - b) : ℕ) : ℝ) := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hbij : ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ)) =
        ∑ k ∈ Finset.Ioc (0 : ℤ) (⌊P⌋₊ : ℤ), stdExp (k * (β - (b : ℝ) / p)) := by
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_Icc] at hx
        rw [Finset.mem_Ioc]; omega
      · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Ioc] at hk
        exact ⟨k.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩
      · intro x _; simp [mul_comm]
    rw [hbij]
    have hcap := norm_sum_Ioc_stdExp_le_expSumCap (by omega : (0 : ℤ) ≤ ⌊P⌋₊) (β - (b : ℝ) / p)
    have hdist := distInt_sub_div_ge_min hb.1 hb.2 hβ
    have hm_pos : (0 : ℝ) < ((min b (p - b) : ℕ) : ℝ) / (2 * (p : ℝ)) := by
      have : 1 ≤ min b (p - b) := le_min hb.1 (by omega)
      positivity
    have hinv : (Real.distInt (β - (b : ℝ) / p))⁻¹ ≤
        2 * (p : ℝ) / ((min b (p - b) : ℕ) : ℝ) := by
      rw [← one_div, ← one_div_div ((min b (p - b) : ℕ) : ℝ) (2 * (p : ℝ))]
      exact one_div_le_one_div_of_le hm_pos hdist
    exact hcap.trans ((Real.expSumCap_le_inv_distInt (hm_pos.trans_le hdist)).trans hinv)
  have hS_each : ∀ b ∈ Finset.Icc 1 (p - 1),
      ‖completeLinearPolySum φ p (a + b) c *
          ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ))‖ ≤
        B * (2 * (p : ℝ) / ((min b (p - b) : ℕ) : ℝ)) := fun b hb ↦ by
    rw [norm_mul]
    exact mul_le_mul (hS b hb) (hlin_bd b hb) (norm_nonneg _) hB
  have hsum_le : ‖∑ b ∈ Finset.Icc 1 (p - 1), completeLinearPolySum φ p (a + b) c *
        ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ))‖ ≤
      B * (2 * (p : ℝ)) * (5 * Real.log p) := by
    calc ‖∑ b ∈ Finset.Icc 1 (p - 1), completeLinearPolySum φ p (a + b) c *
            ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ))‖
        ≤ ∑ b ∈ Finset.Icc 1 (p - 1), ‖completeLinearPolySum φ p (a + b) c *
            ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ b ∈ Finset.Icc 1 (p - 1), B * (2 * (p : ℝ) / ((min b (p - b) : ℕ) : ℝ)) :=
          Finset.sum_le_sum hS_each
      _ = B * (2 * (p : ℝ)) * ∑ b ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / ((min b (p - b) : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ ≤ B * (2 * (p : ℝ)) * (5 * Real.log p) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_min_le p hp) (by positivity)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (p : ℝ)⁻¹ * ‖∑ b ∈ Finset.Icc 1 (p - 1), completeLinearPolySum φ p (a + b) c *
          ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ))‖
      ≤ (p : ℝ)⁻¹ * (B * (2 * (p : ℝ)) * (5 * Real.log p)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 10 * B * Real.log p := by
        field_simp [hp_pos.ne']
        ring

/-- **Major-arc rational approximation for linear-polynomial Weyl sums**: for any polynomial
$\varphi \in \mathbb{Z}[X]$ with $\deg \varphi \ge 2$, there exists $C > 0$ depending only on
$\varphi$ such that for every prime $p$, $a, c \in \mathbb{Z}$ with $\gcd(c, p) = 1$, $P \ge 0$,
and $\alpha \in \mathbb{R}$ with $|\alpha - a/p| \le (2p)^{-1}$,
$\|g(\alpha, c/p) - p^{-1} S(p; a, c) I(\alpha - a/p)\| \le C \sqrt{p} \log p$. -/
theorem exists_const_norm_linearPolyWeylSum_sub_le (φ : ℤ[X]) (hφ : 2 ≤ φ.natDegree) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ), p.Prime → ∀ (a c : ℤ) (P α : ℝ),
        0 ≤ P → IsCoprime c (p : ℤ) → |α - (a : ℝ) / p| ≤ 1 / (2 * (p : ℝ)) →
        ‖linearPolyWeylSum φ P α ((c : ℝ) / p) -
            (p : ℂ)⁻¹ * completeLinearPolySum φ p a c *
              linearOscIntegral P (α - (a : ℝ) / p)‖ ≤
          C * Real.sqrt p * Real.log p := by
  let M : ℕ := max 2 φ.leadingCoeff.natAbs
  let C : ℝ := 10 * ((φ.natDegree : ℝ) - 1 + Real.sqrt M) + 5
  have hk_one : (1 : ℝ) ≤ (φ.natDegree : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ φ.natDegree by exact_mod_cast hφ]
  refine ⟨C, by dsimp [C]; linarith [Real.sqrt_nonneg M], ?_⟩
  intro p hp a c P α hP hcop hα
  set β : ℝ := α - (a : ℝ) / p
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < p := by positivity
  have hc_ndvd : ¬ (p : ℤ) ∣ c := fun hdvd ↦ by
    have hunit : IsUnit (p : ℤ) := hcop.symm.isUnit_of_dvd' (dvd_refl _) hdvd
    have hle : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd one_pos hunit.dvd)
    omega
  have hβ_half : |β| ≤ 1 / 2 := hα.trans <|
    one_div_le_one_div_of_le two_pos (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le])
  rw [show α = (a : ℝ) / p + β by dsimp [β]; ring,
    linearPolyWeylSum_eq_sum_range_completeLinearPolySum φ hp.pos a c P β]
  have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), mul_add]
  have hsplit : (p : ℂ)⁻¹ * (completeLinearPolySum φ p (a + (0 : ℕ)) c *
        ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - ((0 : ℕ) : ℝ) / p) * (x : ℝ))) +
      (p : ℂ)⁻¹ * ∑ b ∈ Finset.Icc 1 (p - 1), completeLinearPolySum φ p (a + b) c *
        ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ)) -
      (p : ℂ)⁻¹ * completeLinearPolySum φ p a c * linearOscIntegral P β =
      (p : ℂ)⁻¹ * completeLinearPolySum φ p a c *
        ((∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (β * (x : ℝ))) - linearOscIntegral P β) +
      (p : ℂ)⁻¹ * ∑ b ∈ Finset.Icc 1 (p - 1), completeLinearPolySum φ p (a + b) c *
        ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ)) := by
    simp only [Nat.cast_zero, add_zero, zero_div, sub_zero]; ring
  rw [hsplit]
  have hlog_ge : (0.69 : ℝ) < Real.log p :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9])
      (Real.log_le_log zero_lt_two (by exact_mod_cast hp2))
  have hsqrt_ge : (1.4 : ℝ) ≤ Real.sqrt p :=
    Real.le_sqrt_of_sq_le (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp2])
  have hmain_err : ‖(p : ℂ)⁻¹ * completeLinearPolySum φ p a c *
      ((∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (β * (x : ℝ))) - linearOscIntegral P β)‖ ≤
      5 * Real.sqrt p * Real.log p := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hS_le : (p : ℝ)⁻¹ * ‖completeLinearPolySum φ p a c‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (norm_completeLinearPolySum_le φ p a c)
        (by positivity)).trans_eq (inv_mul_cancel₀ hp_pos.ne')
    exact (mul_le_mul hS_le (norm_linearSum_sub_linearOscIntegral_le hP hβ_half)
      (norm_nonneg _) zero_le_one).trans (by nlinarith)
  have htail_err : ‖(p : ℂ)⁻¹ * ∑ b ∈ Finset.Icc 1 (p - 1), completeLinearPolySum φ p (a + b) c *
      ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((β - (b : ℝ) / p) * (x : ℝ))‖ ≤
      10 * ((φ.natDegree : ℝ) - 1 + Real.sqrt M) * Real.sqrt p * Real.log p := by
    by_cases hgood : ¬ (p : ℤ) ∣ φ.leadingCoeff ∧ (p ≠ 2 ∨ φ.natDegree ≠ 2)
    · refine (norm_tail_sum_le φ hp2 a c P hα
        (mul_nonneg (by linarith) (Real.sqrt_nonneg p)) fun b _ ↦
        norm_completeLinearPolySum_le_of_prime hp hφ hgood.1 hgood.2 (a + b) hc_ndvd).trans ?_
      have hM_term : 0 ≤ 10 * Real.sqrt M * Real.sqrt p * Real.log p :=
        mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg p)) (by linarith)
      linarith [show 10 * ((φ.natDegree : ℝ) - 1 + Real.sqrt M) * Real.sqrt p * Real.log p =
        10 * (((φ.natDegree : ℝ) - 1) * Real.sqrt p) * Real.log p +
          10 * Real.sqrt M * Real.sqrt p * Real.log p by ring]
    · have hp_le_M : p ≤ M := by
        rw [not_and_or, not_not, not_or, not_not, not_not] at hgood
        rcases hgood with hdvd | ⟨rfl, _⟩
        · have hlc0 : φ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
            (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
          exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hlc0) (Int.ofNat_dvd_left.mp hdvd)).trans
            (le_max_right _ _)
        · exact le_max_left _ _
      refine (norm_tail_sum_le φ hp2 a c P hα hp_pos.le fun b _ ↦
        norm_completeLinearPolySum_le φ p (a + b) c).trans ?_
      have hp_sq : (p : ℝ) ≤ Real.sqrt M * Real.sqrt p :=
        calc (p : ℝ) = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp_pos.le).symm
          _ ≤ Real.sqrt M * Real.sqrt p := mul_le_mul_of_nonneg_right
              (Real.sqrt_le_sqrt (by exact_mod_cast hp_le_M)) (Real.sqrt_nonneg p)
      have hk_term : 0 ≤ 10 * ((φ.natDegree : ℝ) - 1) * Real.sqrt p * Real.log p :=
        mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg p)) (by linarith)
      have hstep : 10 * (p : ℝ) * Real.log p ≤ 10 * (Real.sqrt M * Real.sqrt p) * Real.log p :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith [show 10 * ((φ.natDegree : ℝ) - 1 + Real.sqrt M) * Real.sqrt p * Real.log p =
        10 * ((φ.natDegree : ℝ) - 1) * Real.sqrt p * Real.log p +
          10 * (Real.sqrt M * Real.sqrt p) * Real.log p by ring]
  exact (norm_add_le _ _).trans
    ((add_le_add hmain_err htail_err).trans_eq (by dsimp [C]; ring))

/-! ### Counterexamples for modular sum and major-arc approximation hypotheses -/

/-- Counterexample to the complete modular sum bound
$\|S(p; a, c)\| \le (\deg \varphi - 1)\sqrt{p}$ under the inverted divisibility condition
$c \nmid p$: for $\varphi = X^2$, $p = 3$, $a = 0$, and $c = 6$, one has $3$ prime and $6 \nmid 3$,
yet $\|S(3; 0, 6)\| = 3 > (2 - 1)\sqrt{3}$. -/
theorem erratum_S_bd_inverted_dvd :
    Nat.Prime 3 ∧ ¬ (6 : ℤ) ∣ 3 ∧
      ((2 : ℝ) - 1) * Real.sqrt 3 < ‖completeLinearPolySum (Polynomial.X ^ 2) 3 0 6‖ := by
  refine ⟨Nat.prime_three, by omega, ?_⟩
  have hsum : completeLinearPolySum (Polynomial.X ^ 2) 3 0 6 = 3 := by
    rw [completeLinearPolySum_def, Finset.sum_Icc_succ_top (by norm_num),
      Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
      Finset.Icc_eq_empty (by norm_num : ¬ 1 ≤ 0), Finset.sum_empty]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, zero_mul, zero_add]
    push_cast
    rw [show (6 : ℝ) / 3 = ((2 : ℤ) : ℝ) by norm_num,
      show (24 : ℝ) / 3 = ((8 : ℤ) : ℝ) by norm_num,
      show (54 : ℝ) / 3 = ((18 : ℤ) : ℝ) by norm_num,
      stdExp_intCast, stdExp_intCast, stdExp_intCast]
    norm_num
  rw [hsum, Complex.norm_ofNat]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

/-- Counterexample to the complete modular sum bound
$\|S(p; a, c)\| \le (\deg \varphi - 1)\sqrt{p}$ when $p \mid \mathrm{lc}(\varphi)$: for
$\varphi = 5 X^2$, $p = 5$, $a = 0$, and $c = 1$, one has $\|S(5; 0, 1)\| = 5 > (2 - 1)\sqrt{5}$. -/
theorem erratum_S_bd_p_dvd_leadingCoeff :
    ((2 : ℝ) - 1) * Real.sqrt 5 < ‖completeLinearPolySum (5 * Polynomial.X ^ 2) 5 0 1‖ := by
  have hsum : completeLinearPolySum (5 * Polynomial.X ^ 2) 5 0 1 = 5 := by
    rw [completeLinearPolySum_def]
    have heq : ∀ x ∈ Finset.Icc (1 : ℕ) 5,
        stdExp (((0 * (x : ℤ) + 1 * (5 * Polynomial.X ^ 2).eval (x : ℤ) : ℤ) : ℝ) /
          (5 : ℕ)) = 1 := by
      intro x _
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
        zero_mul, zero_add, one_mul]
      rw [show ((5 * (x : ℤ) ^ 2 : ℤ) : ℝ) / (5 : ℕ) = ((x ^ 2 : ℤ) : ℝ) by push_cast; ring,
        stdExp_intCast]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Icc]
    norm_num
  rw [hsum, Complex.norm_ofNat]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

/-- Counterexample to the complete modular sum bound
$\|S(p; a, c)\| \le (\deg \varphi - 1)\sqrt{p}$ at $(p, \deg \varphi) = (2, 2)$: for
$\varphi = X^2 + X$, $p = 2$, $a = 0$, and $c = 1$, one has
$\|S(2; 0, 1)\| = 2 > (2 - 1)\sqrt{2}$. -/
theorem erratum_S_bd_p_two_deg_two :
    ((2 : ℝ) - 1) * Real.sqrt 2 <
      ‖completeLinearPolySum (Polynomial.X ^ 2 + Polynomial.X) 2 0 1‖ := by
  have hsum : completeLinearPolySum (Polynomial.X ^ 2 + Polynomial.X) 2 0 1 = 2 := by
    rw [completeLinearPolySum_def, Finset.sum_Icc_succ_top (by norm_num),
      Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_eq_empty (by norm_num : ¬ 1 ≤ 0),
      Finset.sum_empty]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, zero_mul, zero_add,
      one_mul]
    push_cast
    rw [show (2 : ℝ) / 2 = ((1 : ℤ) : ℝ) by norm_num,
      show (6 : ℝ) / 2 = ((3 : ℤ) : ℝ) by norm_num,
      stdExp_intCast, stdExp_intCast]
    norm_num
  rw [hsum, Complex.norm_ofNat]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- Witness that the complete modular sum $S(p; a, c)$ need not be real (so an un-normed real
inequality $S(p; a, c) \le (k - 1) p^{1/2}$ is ill-posed): for $\varphi = X^2$, $p = 3$, $a = 0$,
and $c = 1$, `CircleMethod.completeLinearPolySum` has nonzero imaginary part. -/
theorem erratum_S_bd_nonreal :
    (completeLinearPolySum (Polynomial.X ^ 2) 3 0 1).im ≠ 0 := by
  have hsum : completeLinearPolySum (Polynomial.X ^ 2) 3 0 1 =
      2 * stdExp (1 / 3 : ℝ) + 1 := by
    rw [completeLinearPolySum_def, Finset.sum_Icc_succ_top (by norm_num),
      Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
      Finset.Icc_eq_empty (by norm_num : ¬ 1 ≤ 0), Finset.sum_empty]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, zero_mul, zero_add, one_mul]
    push_cast
    rw [show (4 : ℝ) / 3 = (1 / 3 : ℝ) + ((1 : ℤ) : ℝ) by norm_num,
      show (9 : ℝ) / 3 = ((3 : ℤ) : ℝ) by norm_num,
      stdExp_add_intCast, stdExp_intCast]
    ring
  rw [hsum, Complex.add_im, Complex.one_im, add_zero, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, add_zero, stdExp_def,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 3 : ℝ) : ℂ) =
      (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-- Counterexample distinguishing $f(\eta, 0)$ from the linear exponential sum $g(\eta, 0)$ in the
residue-class expansion of $g(\alpha, c/p)$: for $\varphi = X^2$, $P = 2$, and $\alpha = 1/3$,
`CircleMethod.twoDimWeylSum` differs from `CircleMethod.linearPolyWeylSum` at $(\alpha, 0)$. -/
theorem erratum_L1_proof_f_ne_g :
    twoDimWeylSum (Polynomial.X ^ 2) 2 (1 / 3) 0 ≠
      linearPolyWeylSum (Polynomial.X ^ 2) 2 (1 / 3) 0 := by
  intro heq
  rw [twoDimWeylSum_def, linearPolyWeylSum_def, Nat.floor_ofNat] at heq
  simp_rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2),
    Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1),
    Finset.Icc_eq_empty (by norm_num : ¬ 1 ≤ 0), Finset.sum_empty] at heq
  simp only [Polynomial.eval_pow, Polynomial.eval_X, zero_mul, add_zero, zero_add] at heq
  push_cast at heq
  rw [show (1 / 3 : ℝ) * 6 = ((2 : ℤ) : ℝ) by norm_num, stdExp_intCast] at heq
  have h1 : stdExp (1 / 3 : ℝ) = 1 := by
    rw [show (1 / 3 : ℝ) = (1 / 3 : ℝ) * 1 by ring]
    linear_combination -heq
  have him := congrArg Complex.im h1
  rw [stdExp_def, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 3 : ℝ) : ℂ) =
      (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-- Failure of the $O(1)$ linear sum–oscillatory integral comparison at frequency $\eta = -1$ (the
$b = p, \beta = 0$ endpoint of an unshifted residue-class sum over $1 \le b \le p$): for every
$P \ge 1$, $g(-1, 0) = \lfloor P \rfloor_+$ while $\|I(-1)\| \le 1$, so
$\|g(-1, 0) - I(-1)\| \ge \lfloor P \rfloor_+ - 1$. -/
theorem erratum_L1_proof_vaughan_at_b_eq_p (P : ℝ) (hP : 1 ≤ P) :
    (⌊P⌋₊ : ℝ) - 1 ≤
      ‖linearPolyWeylSum (Polynomial.X ^ 2) P (-1) 0 - linearOscIntegral P (-1)‖ := by
  have hg : linearPolyWeylSum (Polynomial.X ^ 2) P (-1) 0 = (⌊P⌋₊ : ℂ) := by
    rw [linearPolyWeylSum_zero_right]
    have heq : ∀ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp ((-1 : ℝ) * (x : ℝ)) = 1 := by
      intro x _
      rw [show (-1 : ℝ) * (x : ℝ) = ((-(x : ℤ) : ℤ) : ℝ) by push_cast; ring, stdExp_intCast]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Icc]
    simp
  have hI : ‖linearOscIntegral P (-1)‖ ≤ 1 := by
    have h1 := norm_linearOscIntegral_le_min (by linarith) (by norm_num : (-1 : ℝ) ≠ 0)
    have h2 : min P |(-1 : ℝ)|⁻¹ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    exact h1.trans h2
  have hrev := norm_sub_norm_le (linearPolyWeylSum (Polynomial.X ^ 2) P (-1) 0)
    (linearOscIntegral P (-1))
  rw [hg] at hrev ⊢
  rw [Complex.norm_natCast] at hrev
  linarith

end Papers.«arxiv_2012_08877»
