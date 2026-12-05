module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Eischen and Stephan Ramon Garcia,
   "A Gallery of Gaussian Periods", arXiv:2012.10015 (v1), https://arxiv.org/abs/2012.10015v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2012_10015.Defs

import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.NormNum.Prime

/-!
# Asymptotic Behavior and Cyclotomic Laurent Polynomials for Gaussian Periods

This module formalizes the asymptotic "filling-out" theory for Gaussian period plots
$\mathsf{G}(q, \omega)$ at prime-power moduli $q = p^a$ with
$\mathrm{ord}_q(\omega) = d \mid p - 1$, including the cyclotomic Laurent polynomial parametrization
$g_d : \mathbb{T}^{\varphi(d)} \to \mathbb{C}$, image containment, Hausdorff convergence, the
explicit $d = 3$ filled deltoid, and the Figure 4 caption typo analysis.

## Main declarations

- **Cyclotomic Laurent polynomial**:
  - `Complex.cyclotomicRemCoeff`, `Complex.cyclotomicRemCoeff_def`,
    `Complex.cyclotomic_rem_spec`, `Complex.cyclotomicLaurentMap`,
    `Complex.cyclotomicLaurentMap_def`, `Complex.continuous_cyclotomicLaurentMap`,
    `Complex.isCompact_range_cyclotomicLaurentMap`,
    `Complex.isBounded_range_cyclotomicLaurentMap`,
    `Complex.range_cyclotomicLaurentMap_nonempty`.
- **Image containment**:
  - `Complex.orderOf_zmod_prime_eq_of_dvd_pred`,
    `Complex.prime_pow_dvd_eval_cyclotomic`,
    `Complex.gaussianPeriod_eq_cyclotomicLaurentMap`,
    `Complex.gaussianPeriodSet_subset_range_cyclotomicLaurentMap`.
- **Explicit deltoid ($d = 3$) and Figure 4 caption discrepancy**:
  - `Complex.cyclotomicLaurentMap_three`, `Complex.range_cyclotomicLaurentMap_three`,
    `Complex.zero_mem_range_cyclotomicLaurentMap_three`,
    `Complex.one_le_norm_typo_deltoid`, `Complex.norm_gaussianPeriod_13_3_1_lt_one`,
    `Complex.gaussianPeriod_13_3_1_not_in_typo_deltoid`,
    `Complex.gaussianPeriodSet_3019_239_subset_deltoid`,
    `Complex.gaussianPeriodSet_13063_1347_subset_deltoid`,
    `Complex.gaussianPeriodSet_9114361_3082638_subset_deltoid`.
- **Asymptotic Hausdorff convergence**:
  - `Complex.prime_pow_le_sum_abs_pow_totient`,
    `Complex.exists_threshold_hausdorffDist_gaussianPeriodSet_lt`,
    `Complex.tendsto_hausdorffDist_gaussianPeriodSet_zero`.

## Source correspondence

Formalizes the "Asymptotic behavior" section and Figure 4 of
`GaussianFinal.tex` (`arXiv:2012.10015v1`):
- Laurent polynomial parametrization $g : \mathbb{T}^{\varphi(d)} \to \mathbb{C}$ and image
  containment $\mathsf{G}(q, \omega) \subseteq g(\mathbb{T}^{\varphi(d)})$:
  `Complex.cyclotomicRemCoeff`, `Complex.cyclotomic_rem_spec`, `Complex.cyclotomicLaurentMap`,
  `Complex.gaussianPeriod_eq_cyclotomicLaurentMap`,
  `Complex.gaussianPeriodSet_subset_range_cyclotomicLaurentMap`.
- Asymptotic filling out of $g(\mathbb{T}^{\varphi(d)})$ as $q \to \infty$:
  `Complex.prime_pow_le_sum_abs_pow_totient`,
  `Complex.exists_threshold_hausdorffDist_gaussianPeriodSet_lt`,
  `Complex.tendsto_hausdorffDist_gaussianPeriodSet_zero`.
- Figure 4 ($d = 3$ deltoid examples $(3019, 239)$, $(13063, 1347)$, $(9114361, 3082638)$):
  `Complex.cyclotomicLaurentMap_three`, `Complex.gaussianPeriodSet_3019_239_subset_deltoid`,
  `Complex.gaussianPeriodSet_13063_1347_subset_deltoid`,
  `Complex.gaussianPeriodSet_9114361_3082638_subset_deltoid`.

## Formalization notes

In the Figure 4 caption (`GaussianFinal.tex`, line 311), the $d = 3$ deltoid Laurent polynomial
$g(z_1, z_2) = z_1 + z_2 + 1 / (z_1 z_2)$ is printed with a typographical duplication as
$g(z_1, z_2) = z_1 + z_1 + 1 / (z_1 z_2)$. Every point in the image of the printed formula has norm
at least $1$ (`Complex.one_le_norm_typo_deltoid`), whereas $0$ lies in the image of the actual
$d = 3$ deltoid map (`Complex.zero_mem_range_cyclotomicLaurentMap_three`) and even for the prime
modulus $p = 13$, $\omega = 3$ (order $3 \mid 12$), $\eta_{13, 3, 1}$ has norm strictly less than
$1$ (`Complex.norm_gaussianPeriod_13_3_1_lt_one`,
`Complex.gaussianPeriod_13_3_1_not_in_typo_deltoid`).
-/

public section

namespace Papers.arxiv_2012_10015

namespace Complex

/-! ### Cyclotomic Laurent polynomial parametrization -/

/-- The integer coefficient $b_{k, j}$ of $t^j$ in $t^k \bmod \Phi_d(t)$ over $\mathbb{Z}[t]$. -/
noncomputable def cyclotomicRemCoeff (d k j : ℕ) : ℤ :=
  (Polynomial.modByMonic (Polynomial.X ^ k) (Polynomial.cyclotomic d ℤ)).coeff j

/-- Definitional unfolding of `Complex.cyclotomicRemCoeff`. -/
theorem cyclotomicRemCoeff_def (d k j : ℕ) :
    cyclotomicRemCoeff d k j =
      (Polynomial.modByMonic (Polynomial.X ^ k) (Polynomial.cyclotomic d ℤ)).coeff j := by
  rfl

/-- For `0 < d` and `k : ℕ`, $t^k$ is congruent to $\sum_{j=0}^{\varphi(d)-1} b_{k, j} t^j$
modulo the $d$-th cyclotomic polynomial $\Phi_d(t)$ in $\mathbb{Z}[t]$. -/
theorem cyclotomic_rem_spec {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ∃ q : Polynomial ℤ,
      Polynomial.X ^ k -
          ∑ j ∈ Finset.range d.totient, Polynomial.C (cyclotomicRemCoeff d k j) * Polynomial.X ^ j =
        Polynomial.cyclotomic d ℤ * q := by
  set Φ := Polynomial.cyclotomic d ℤ
  set r := Polynomial.modByMonic (Polynomial.X ^ k) Φ
  set q := Polynomial.divByMonic (Polynomial.X ^ k) Φ
  have hmonic : Φ.Monic := Polynomial.cyclotomic.monic d ℤ
  have hdiv : r + Φ * q = Polynomial.X ^ k := Polynomial.modByMonic_add_div (Polynomial.X ^ k) Φ
  have htot_pos : 0 < d.totient := Nat.totient_pos.mpr hd
  have hr_natDeg : r.natDegree < d.totient := by
    by_cases hr0 : r = 0
    · simpa [hr0] using htot_pos
    · have hdeg_lt : r.degree < Φ.degree :=
        Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) hmonic
      have hnat_lt : r.natDegree < Φ.natDegree :=
        Polynomial.natDegree_lt_natDegree hr0 hdeg_lt
      simpa [Φ, Polynomial.natDegree_cyclotomic] using hnat_lt
  have hr_sum :
      ∑ j ∈ Finset.range d.totient, Polynomial.C (cyclotomicRemCoeff d k j) * Polynomial.X ^ j =
        r := by
    simp only [cyclotomicRemCoeff_def]
    exact (Polynomial.as_sum_range_C_mul_X_pow' r hr_natDeg).symm
  refine ⟨q, ?_⟩
  rw [hr_sum]
  linear_combination -hdiv

/-- The cyclotomic Laurent polynomial map
$g_d(z_0, \dots, z_{\varphi(d)-1}) = \sum_{k=0}^{d-1} \prod_{j=0}^{\varphi(d)-1} z_j^{b_{k, j}}$
from $\mathbb{T}^{\varphi(d)}$ to $\mathbb{C}$. -/
noncomputable def cyclotomicLaurentMap (d : ℕ) (z : Fin d.totient → Circle) : ℂ :=
  ∑ k ∈ Finset.range d, ∏ j : Fin d.totient, ((z j : ℂ) ^ cyclotomicRemCoeff d k j.val)

/-- Definitional unfolding of `Complex.cyclotomicLaurentMap`. -/
theorem cyclotomicLaurentMap_def (d : ℕ) (z : Fin d.totient → Circle) :
    cyclotomicLaurentMap d z =
      ∑ k ∈ Finset.range d, ∏ j : Fin d.totient, ((z j : ℂ) ^ cyclotomicRemCoeff d k j.val) := by
  rfl

/-- The cyclotomic Laurent polynomial map `cyclotomicLaurentMap d` is continuous on
`Fin d.totient → Circle`. -/
theorem continuous_cyclotomicLaurentMap (d : ℕ) : Continuous (cyclotomicLaurentMap d) := by
  have hfun : cyclotomicLaurentMap d = fun z ↦
      ∑ k ∈ Finset.range d, ∏ j : Fin d.totient, ((z j : ℂ) ^ cyclotomicRemCoeff d k j.val) :=
    funext (cyclotomicLaurentMap_def d)
  rw [hfun]
  refine continuous_finsetSum _ fun k _ ↦ continuous_finsetProd _ fun j _ ↦ ?_
  exact (continuous_subtype_val.comp (continuous_apply j)).zpow₀ _
    fun z ↦ Or.inl (Circle.coe_ne_zero (z j))

/-- The image of `cyclotomicLaurentMap d` is compact in `ℂ`. -/
theorem isCompact_range_cyclotomicLaurentMap (d : ℕ) :
    IsCompact (Set.range (cyclotomicLaurentMap d)) :=
  isCompact_range (continuous_cyclotomicLaurentMap d)

/-- The image of `cyclotomicLaurentMap d` is bounded in `ℂ`. -/
theorem isBounded_range_cyclotomicLaurentMap (d : ℕ) :
    Bornology.IsBounded (Set.range (cyclotomicLaurentMap d)) :=
  (isCompact_range_cyclotomicLaurentMap d).isBounded

/-- The image of `cyclotomicLaurentMap d` is nonempty. -/
theorem range_cyclotomicLaurentMap_nonempty (d : ℕ) :
    (Set.range (cyclotomicLaurentMap d)).Nonempty :=
  ⟨cyclotomicLaurentMap d (fun _ ↦ 1), ⟨fun _ ↦ 1, rfl⟩⟩

/-! ### Image containment for prime powers -/

private lemma prime_pow_dvd_pow_prime_pow_sub_one {p : ℕ} {x : ℤ}
    (hx : (p : ℤ) ∣ x - 1) (k : ℕ) :
    ((p ^ (k + 1) : ℕ) : ℤ) ∣ x ^ p ^ k - 1 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have hx_eq : x ^ p ^ k = 1 + ((p ^ (k + 1) : ℕ) : ℤ) * m := by linarith
    have hpow : x ^ p ^ (k + 1) = (1 + ((p ^ (k + 1) : ℕ) : ℤ) * m) ^ p := by
      conv_lhs => rw [Nat.pow_succ, pow_mul, hx_eq]
    rw [hpow, add_comm 1 _, add_pow]
    have hsplit := Finset.sum_range_succ'
      (fun i ↦ (((p ^ (k + 1) : ℕ) : ℤ) * m) ^ i * 1 ^ (p - i) * (Nat.choose p i : ℤ)) p
    rw [hsplit]
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right,
      Nat.cast_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rcases i with _ | i
    · simp only [zero_add, pow_one, Nat.choose_one_right]
      refine ⟨m, ?_⟩
      push_cast
      ring
    · have hpow_le : k + 2 ≤ (k + 1) * (i + 2) := by nlinarith
      have hdvd_pow : (p ^ (k + 2) : ℕ) ∣ (p ^ (k + 1)) ^ (i + 2) := by
        rw [← pow_mul]
        exact Nat.pow_dvd_pow p hpow_le
      have hdvd_int : ((p ^ (k + 2) : ℕ) : ℤ) ∣ (((p ^ (k + 1) : ℕ) : ℤ)) ^ (i + 2) := by
        exact_mod_cast hdvd_pow
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_int _) _

/-- If $p$ is prime, $a > 0$, $\omega$ is coprime to $p^a$, and $d = \mathrm{ord}_{p^a}(\omega)$
divides $p - 1$, then $\mathrm{ord}_p(\omega) = \mathrm{ord}_{p^a}(\omega)$. -/
theorem orderOf_zmod_prime_eq_of_dvd_pred {p a : ℕ} (hp : p.Prime) (ha : 0 < a) {ω : ℤ}
    (hω : IsCoprime ω ((p ^ a : ℕ) : ℤ)) (hd : orderOf (ω : ZMod (p ^ a)) ∣ p - 1) :
    orderOf (ω : ZMod p) = orderOf (ω : ZMod (p ^ a)) := by
  set d := orderOf (ω : ZMod (p ^ a)) with hd_def
  set d₀ := orderOf (ω : ZMod p) with hd₀_def
  have hd₀_dvd_d : d₀ ∣ d :=
    orderOf_intCast_zmod_dvd_of_dvd hp.pos (dvd_pow_self p ha.ne') hω
  have hp_dvd : (p : ℤ) ∣ ω ^ d₀ - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hd₀_def, pow_orderOf_eq_one, sub_self]
  have hlift : ((p ^ a : ℕ) : ℤ) ∣ ω ^ (d₀ * p ^ (a - 1)) - 1 := by
    have ha_eq : a - 1 + 1 = a := Nat.sub_add_cancel ha
    simpa [ha_eq, pow_mul] using prime_pow_dvd_pow_prime_pow_sub_one hp_dvd (a - 1)
  have hpow_pa : (ω : ZMod (p ^ a)) ^ (d₀ * p ^ (a - 1)) = 1 := by
    rw [← sub_eq_zero]
    have h0 : (((ω ^ (d₀ * p ^ (a - 1)) - 1 : ℤ)) : ZMod (p ^ a)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hlift
    simpa using h0
  have hd_dvd_mul : d ∣ d₀ * p ^ (a - 1) := orderOf_dvd_of_pow_eq_one hpow_pa
  have hcop_pred : Nat.Coprime (p - 1) p := by
    have h1 : 1 ≤ p := hp.one_le
    rw [Nat.coprime_iff_gcd_eq_one]
    have : Nat.gcd (p - 1) p = Nat.gcd (p - 1) ((p - 1) + 1) := by congr 1; omega
    rw [this, Nat.gcd_self_add_right]
    simp
  have hcop_d_p : Nat.Coprime d p := hcop_pred.coprime_dvd_left hd
  have hcop_d_pow : Nat.Coprime d (p ^ (a - 1)) := hcop_d_p.pow_right (a - 1)
  have hd_dvd_d₀ : d ∣ d₀ := hcop_d_pow.dvd_of_dvd_mul_right hd_dvd_mul
  exact Nat.dvd_antisymm hd₀_dvd_d hd_dvd_d₀

/-- Under the hypotheses $p$ prime, $a > 0$, $\gcd(\omega, p^a) = 1$, and
$d = \mathrm{ord}_{p^a}(\omega) \mid p - 1$, we have $p^a \mid \Phi_d(\omega)$. -/
theorem prime_pow_dvd_eval_cyclotomic {p a : ℕ} (hp : p.Prime) (ha : 0 < a) {ω : ℤ}
    (hω : IsCoprime ω ((p ^ a : ℕ) : ℤ)) (hd : orderOf (ω : ZMod (p ^ a)) ∣ p - 1) :
    ((p ^ a : ℕ) : ℤ) ∣ (Polynomial.cyclotomic (orderOf (ω : ZMod (p ^ a))) ℤ).eval ω := by
  set d := orderOf (ω : ZMod (p ^ a)) with hd_def
  have hq_pos : 0 < p ^ a := pow_pos hp.pos a
  have hd_pos : 0 < d := orderOf_intCast_zmod_pos hq_pos hω
  have hprod_poly :
      (Polynomial.cyclotomic d ℤ) * ∏ i ∈ d.properDivisors, Polynomial.cyclotomic i ℤ =
        Polynomial.X ^ d - 1 := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ,
      ← Nat.cons_self_properDivisors hd_pos.ne', Finset.prod_cons]
  have heval_prod :
      (Polynomial.cyclotomic d ℤ).eval ω *
          ∏ i ∈ d.properDivisors, (Polynomial.cyclotomic i ℤ).eval ω =
        ω ^ d - 1 := by
    have h := congrArg (Polynomial.eval ω) hprod_poly
    simpa [Polynomial.eval_mul, Polynomial.eval_prod] using h
  have hpow_d : ((p ^ a : ℕ) : ℤ) ∣ ω ^ d - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hd_def, pow_orderOf_eq_one, sub_self]
  have hnot_dvd_p : ¬ (p : ℤ) ∣ ∏ i ∈ d.properDivisors, (Polynomial.cyclotomic i ℤ).eval ω := by
    intro hdiv
    have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨i, hi_mem, hi_dvd⟩ := hp_prime_int.exists_mem_finset_dvd hdiv
    have hi_prop := Nat.mem_properDivisors.mp hi_mem
    have hi_dvd_pow : (p : ℤ) ∣ ω ^ i - 1 := by
      refine dvd_trans hi_dvd ?_
      have hpoly_dvd : Polynomial.cyclotomic i ℤ ∣ Polynomial.X ^ i - 1 :=
        Polynomial.cyclotomic.dvd_X_pow_sub_one i ℤ
      rcases hpoly_dvd with ⟨r, hr⟩
      have hev := congrArg (Polynomial.eval ω) hr
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_mul] at hev
      exact ⟨r.eval ω, hev⟩
    have hpow_i : (ω : ZMod p) ^ i = 1 := by
      rw [← sub_eq_zero]
      have h0 : (((ω ^ i - 1 : ℤ)) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hi_dvd_pow
      simpa using h0
    have hd₀_dvd : orderOf (ω : ZMod p) ∣ i := orderOf_dvd_of_pow_eq_one hpow_i
    rw [orderOf_zmod_prime_eq_of_dvd_pred hp ha hω hd] at hd₀_dvd
    have hi_pos : 0 < i := Nat.pos_of_dvd_of_pos hi_prop.1 hd_pos
    exact (Nat.le_of_dvd hi_pos hd₀_dvd).not_gt hi_prop.2
  have hcop_p : IsCoprime (p : ℤ) (∏ i ∈ d.properDivisors, (Polynomial.cyclotomic i ℤ).eval ω) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hnot_dvd_p ?_
    exact Int.natCast_dvd.mpr hdvd
  have hcop_pa :
      IsCoprime ((p ^ a : ℕ) : ℤ)
        (∏ i ∈ d.properDivisors, (Polynomial.cyclotomic i ℤ).eval ω) := by
    push_cast
    exact hcop_p.pow_left
  rw [← heval_prod] at hpow_d
  exact hcop_pa.dvd_of_dvd_mul_right hpow_d

/-- For $q = p^a$ with $p$ prime, $a > 0$, $\gcd(\omega, q) = 1$, and
$d = \mathrm{ord}_q(\omega) \mid p - 1$, every Gaussian period $\eta_{q, \omega, m}$ equals
$g_d(e^{2\pi i m / q}, e^{2\pi i \omega m / q}, \dots, e^{2\pi i \omega^{\varphi(d)-1} m / q})$. -/
theorem gaussianPeriod_eq_cyclotomicLaurentMap {p a : ℕ} (hp : p.Prime) (ha : 0 < a) {ω : ℤ}
    (hω : IsCoprime ω ((p ^ a : ℕ) : ℤ)) (hd : orderOf (ω : ZMod (p ^ a)) ∣ p - 1) (m : ℤ) :
    gaussianPeriod (p ^ a) ω m =
      cyclotomicLaurentMap (orderOf (ω : ZMod (p ^ a)))
        (fun j ↦ Circle.exp (2 * Real.pi * ((ω ^ j.val * m : ℤ) : ℝ) / ((p ^ a : ℕ) : ℝ))) := by
  set q := p ^ a with hq_def
  set d := orderOf (ω : ZMod q) with hd_def
  have hq_pos : 0 < q := pow_pos hp.pos a
  have hd_pos : 0 < d := orderOf_intCast_zmod_pos hq_pos hω
  have hPhi_dvd : (q : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval ω :=
    prime_pow_dvd_eval_cyclotomic hp ha hω hd
  rw [gaussianPeriod_def, cyclotomicLaurentMap_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrem := cyclotomic_rem_spec hd_pos k
  rcases hrem with ⟨qPoly, hqPoly⟩
  have hev := congrArg (Polynomial.evalRingHom ω) hqPoly
  simp only [map_sub, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    map_sum, map_mul, Polynomial.eval_C] at hev
  have hcongr_sum :
      ω ^ k - ∑ j : Fin d.totient, cyclotomicRemCoeff d k j.val * ω ^ j.val =
        (Polynomial.cyclotomic d ℤ).eval ω * qPoly.eval ω := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ cyclotomicRemCoeff d k j * ω ^ j)]
    exact hev
  have hdvd_diff :
      (q : ℤ) ∣ ω ^ k - ∑ j : Fin d.totient, cyclotomicRemCoeff d k j.val * ω ^ j.val := by
    rw [hcongr_sum]
    exact dvd_mul_of_dvd_left hPhi_dvd _
  have hdvd_mul :
      (q : ℤ) ∣ (ω ^ k - ∑ j : Fin d.totient, cyclotomicRemCoeff d k j.val * ω ^ j.val) * m :=
    dvd_mul_of_dvd_left hdvd_diff m
  obtain ⟨t, ht⟩ := hdvd_mul
  have harg_eq :
      2 * Real.pi * Complex.I * ((ω ^ k * m : ℤ) : ℂ) / (q : ℂ) =
        ∑ j : Fin d.totient,
          (cyclotomicRemCoeff d k j.val : ℂ) *
            ((2 * Real.pi * ((ω ^ j.val * m : ℤ) : ℝ) / (q : ℝ) : ℝ) * Complex.I) +
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have ht_eq :
        (ω ^ k * m : ℤ) =
          (∑ j : Fin d.totient, cyclotomicRemCoeff d k j.val * (ω ^ j.val * m)) + (q : ℤ) * t := by
      have hsum_mul :
          (∑ j : Fin d.totient, cyclotomicRemCoeff d k j.val * ω ^ j.val) * m =
            ∑ j : Fin d.totient, cyclotomicRemCoeff d k j.val * (ω ^ j.val * m) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      linarith
    have ht_C : ((ω ^ k * m : ℤ) : ℂ) =
        (∑ j : Fin d.totient, (cyclotomicRemCoeff d k j.val : ℂ) * ((ω ^ j.val * m : ℤ) : ℂ)) +
          (q : ℂ) * (t : ℂ) := by
      exact_mod_cast ht_eq
    rw [ht_C]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
      Complex.ofReal_natCast]
    have hsum_dist :
        ∑ j : Fin d.totient,
            (cyclotomicRemCoeff d k j.val : ℂ) *
              (2 * Real.pi * ((ω ^ j.val * m : ℤ) : ℂ) / (q : ℂ) * Complex.I) =
          2 * Real.pi * Complex.I *
            (∑ j : Fin d.totient,
              (cyclotomicRemCoeff d k j.val : ℂ) * ((ω ^ j.val * m : ℤ) : ℂ)) / (q : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_dist]
    field_simp [hq0]
  rw [harg_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Circle.coe_exp, ← Complex.exp_int_mul]

/-- For $q = p^a$ with $p$ prime, $a > 0$, $\gcd(\omega, q) = 1$, and
$d = \mathrm{ord}_q(\omega) \mid p - 1$, the plot set $\mathsf{G}(p^a, \omega)$ is contained in
the image of `cyclotomicLaurentMap d`. -/
theorem gaussianPeriodSet_subset_range_cyclotomicLaurentMap {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    {ω : ℤ} (hω : IsCoprime ω ((p ^ a : ℕ) : ℤ)) (hd : orderOf (ω : ZMod (p ^ a)) ∣ p - 1) :
    gaussianPeriodSet (p ^ a) ω ⊆
      Set.range (cyclotomicLaurentMap (orderOf (ω : ZMod (p ^ a)))) := by
  intro z hz
  rw [mem_gaussianPeriodSet_iff] at hz
  rcases hz with ⟨k, -, rfl⟩
  exact ⟨_, (gaussianPeriod_eq_cyclotomicLaurentMap hp ha hω hd (k : ℤ)).symm⟩

/-! ### Explicit $d = 3$ deltoid formula and Figure 4 caption discrepancy -/

private lemma modByMonic_X_pow_cyclotomic_three_of_lt {k : ℕ} (hk : k < 2) :
    Polynomial.modByMonic (Polynomial.X ^ k) (Polynomial.cyclotomic 3 ℤ) = Polynomial.X ^ k := by
  rw [Polynomial.modByMonic_eq_self_iff (Polynomial.cyclotomic.monic 3 ℤ)]
  have hdeg_phi : (Polynomial.cyclotomic 3 ℤ).degree = (2 : WithBot ℕ) := by
    rw [Polynomial.degree_cyclotomic]
    have h3 : Nat.totient 3 = 2 := by decide
    rw [h3]
    rfl
  have hdeg_x : (Polynomial.X ^ k : Polynomial ℤ).degree = (k : WithBot ℕ) :=
    Polynomial.degree_X_pow k
  rw [hdeg_phi, hdeg_x]
  exact_mod_cast hk

private lemma modByMonic_X_sq_cyclotomic_three :
    Polynomial.modByMonic (Polynomial.X ^ 2) (Polynomial.cyclotomic 3 ℤ) = -Polynomial.X - 1 := by
  have hmonic : (Polynomial.cyclotomic 3 ℤ).Monic := Polynomial.cyclotomic.monic 3 ℤ
  refine (Polynomial.div_modByMonic_unique (1 : Polynomial ℤ) (-Polynomial.X - 1) hmonic ?_).2
  constructor
  · rw [Polynomial.cyclotomic_three]; ring
  · have hdeg_phi : (Polynomial.cyclotomic 3 ℤ).degree = (2 : WithBot ℕ) := by
      rw [Polynomial.degree_cyclotomic]
      have h3 : Nat.totient 3 = 2 := by decide
      rw [h3]
      rfl
    rw [hdeg_phi]
    have hle : (-Polynomial.X - 1 : Polynomial ℤ).degree ≤ (1 : WithBot ℕ) := by
      refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.degree_neg, Polynomial.degree_X]
      · rw [Polynomial.degree_one]; exact by decide
    exact lt_of_le_of_lt hle (by decide)

private lemma cyclotomicRemCoeff_three_zero_zero : cyclotomicRemCoeff 3 0 0 = 1 := by
  rw [cyclotomicRemCoeff_def, modByMonic_X_pow_cyclotomic_three_of_lt (by decide),
    Polynomial.coeff_X_pow]
  decide

private lemma cyclotomicRemCoeff_three_zero_one : cyclotomicRemCoeff 3 0 1 = 0 := by
  rw [cyclotomicRemCoeff_def, modByMonic_X_pow_cyclotomic_three_of_lt (by decide),
    Polynomial.coeff_X_pow]
  decide

private lemma cyclotomicRemCoeff_three_one_zero : cyclotomicRemCoeff 3 1 0 = 0 := by
  rw [cyclotomicRemCoeff_def, modByMonic_X_pow_cyclotomic_three_of_lt (by decide),
    Polynomial.coeff_X_pow]
  decide

private lemma cyclotomicRemCoeff_three_one_one : cyclotomicRemCoeff 3 1 1 = 1 := by
  rw [cyclotomicRemCoeff_def, modByMonic_X_pow_cyclotomic_three_of_lt (by decide),
    Polynomial.coeff_X_pow]
  decide

private lemma cyclotomicRemCoeff_three_two_zero : cyclotomicRemCoeff 3 2 0 = -1 := by
  rw [cyclotomicRemCoeff_def, modByMonic_X_sq_cyclotomic_three]
  simp

private lemma cyclotomicRemCoeff_three_two_one : cyclotomicRemCoeff 3 2 1 = -1 := by
  rw [cyclotomicRemCoeff_def, modByMonic_X_sq_cyclotomic_three]
  simp [Polynomial.coeff_one]

/-- For $d = 3$ ($\varphi(3) = 2$), the cyclotomic Laurent polynomial map is the deltoid map
$g_3(z_0, z_1) = z_0 + z_1 + (z_0 z_1)^{-1}$. -/
theorem cyclotomicLaurentMap_three (z : Fin 2 → Circle) :
    cyclotomicLaurentMap 3 (z ∘ Fin.cast (by decide)) =
      (z 0 : ℂ) + (z 1 : ℂ) + ((z 0 : ℂ) * (z 1 : ℂ))⁻¹ := by
  rw [cyclotomicLaurentMap_def]
  have hprod : ∀ k : ℕ,
      ∏ j : Fin (Nat.totient 3),
          (((z ∘ Fin.cast (by decide)) j : ℂ) ^ cyclotomicRemCoeff 3 k j.val) =
        ∏ j : Fin 2, ((z j : ℂ) ^ cyclotomicRemCoeff 3 k j.val) := by
    intro k
    refine Fintype.prod_equiv (Fin.castOrderIso (by decide : Nat.totient 3 = 2)).toEquiv
      _ _ fun j ↦ rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hprod 0, hprod 1, hprod 2]
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  rw [cyclotomicRemCoeff_three_zero_zero, cyclotomicRemCoeff_three_zero_one,
    cyclotomicRemCoeff_three_one_zero, cyclotomicRemCoeff_three_one_one,
    cyclotomicRemCoeff_three_two_zero, cyclotomicRemCoeff_three_two_one]
  simp only [zpow_one, zpow_zero, zpow_neg_one, one_mul, mul_inv_rev, mul_comm]

/-- The image of `cyclotomicLaurentMap 3` coincides with the image of the deltoid map
$(z_1, z_2) \mapsto z_1 + z_2 + (z_1 z_2)^{-1}$ on $\mathbb{T}^2$. -/
theorem range_cyclotomicLaurentMap_three :
    Set.range (cyclotomicLaurentMap 3) =
      Set.range (fun z : Circle × Circle ↦
        (z.1 : ℂ) + (z.2 : ℂ) + ((z.1 : ℂ) * (z.2 : ℂ))⁻¹) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    let z' : Fin 2 → Circle := z ∘ Fin.cast (by decide : 2 = Nat.totient 3)
    have hcomp : z' ∘ Fin.cast (by decide : Nat.totient 3 = 2) = z := by
      ext j
      simp [z']
    refine ⟨(z' 0, z' 1), ?_⟩
    simpa [hcomp] using (cyclotomicLaurentMap_three z').symm
  · rintro ⟨⟨z₁, z₂⟩, rfl⟩
    refine ⟨![z₁, z₂] ∘ Fin.cast (by decide), ?_⟩
    simpa using cyclotomicLaurentMap_three ![z₁, z₂]

/-- The origin $0 \in \mathbb{C}$ lies in the image of the $d = 3$ filled deltoid
`cyclotomicLaurentMap 3`. -/
theorem zero_mem_range_cyclotomicLaurentMap_three :
    (0 : ℂ) ∈ Set.range (cyclotomicLaurentMap 3) := by
  rw [range_cyclotomicLaurentMap_three]
  refine ⟨(1, Circle.exp (2 * Real.pi / 3)), ?_⟩
  dsimp only
  have hz0 : ((1 : Circle) : ℂ) = 1 := Circle.coe_one
  have hz1 : (Circle.exp (2 * Real.pi / 3) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
    rw [Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [hz0, hz1, one_mul]
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by decide)
  have hcube : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := hprim.pow_eq_one
  have hinv : (Complex.exp (2 * Real.pi * Complex.I / 3))⁻¹ =
      Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
    apply inv_eq_of_mul_eq_one_left
    calc Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I / 3)
        = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 := by ring
      _ = 1 := hcube
  rw [hinv]
  simpa [Finset.sum_range_succ, pow_two] using hprim.geom_sum_eq_zero (by decide)

/-- Every point of the form $z_1 + z_1 + (z_1 z_2)^{-1}$ for $z_1, z_2 \in \mathbb{T}$ has norm at
least $1$. -/
theorem one_le_norm_typo_deltoid (z₁ z₂ : Circle) :
    1 ≤ ‖(z₁ : ℂ) + (z₁ : ℂ) + ((z₁ : ℂ) * (z₂ : ℂ))⁻¹‖ := by
  have hnorm2 : ‖(z₁ : ℂ) + (z₁ : ℂ)‖ = 2 := by
    rw [← two_mul, norm_mul, Complex.norm_ofNat, Circle.norm_coe, mul_one]
  have hnorm_inv : ‖-((z₁ : ℂ) * (z₂ : ℂ))⁻¹‖ = 1 := by
    rw [norm_neg, norm_inv, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, inv_one]
  have htri : ‖(z₁ : ℂ) + (z₁ : ℂ)‖ - ‖-((z₁ : ℂ) * (z₂ : ℂ))⁻¹‖ ≤
      ‖(z₁ : ℂ) + (z₁ : ℂ) - -((z₁ : ℂ) * (z₂ : ℂ))⁻¹‖ :=
    norm_sub_norm_le _ _
  rw [sub_neg_eq_add, hnorm2, hnorm_inv] at htri
  linarith

private lemma orderOf_three_of_mod_three {n : ℕ} (hn : 1 < n) {ω : ℤ}
    (hpow : ω ^ 3 ≡ 1 [ZMOD (n : ℤ)]) (hne : ¬ (n : ℤ) ∣ ω - 1) :
    orderOf (ω : ZMod n) = 3 := by
  have : NeZero n := ⟨by omega⟩
  have hpow_zmod : (ω : ZMod n) ^ 3 = 1 := by
    have h0 : ((ω ^ 3 : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) :=
      (ZMod.intCast_eq_intCast_iff _ _ n).mpr hpow
    simpa using h0
  refine orderOf_eq_of_pow_and_pow_div_prime hpow_zmod fun q hq hdvd ↦ ?_
  have hq3 : q = 3 := ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left hq.ne_one
  subst hq3
  simp only [Nat.div_self (by decide : 0 < 3), pow_one]
  intro h1
  apply hne
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr h1

private lemma isCoprime_of_cube_sub_one_eq_mul {n : ℕ} {ω q : ℤ}
    (h : ω ^ 3 - (n : ℤ) * q = 1) : IsCoprime ω (n : ℤ) :=
  ⟨ω ^ 2, -q, by linear_combination h⟩

/-- For the prime modulus $p = 13$ and generator $\omega = 3$ (of order $3 \mid 12$), the Gaussian
period $\eta_{13, 3, 1}$ has norm strictly less than $1$. -/
theorem norm_gaussianPeriod_13_3_1_lt_one : ‖gaussianPeriod 13 3 1‖ < 1 := by
  have hord : orderOf ((3 : ℤ) : ZMod 13) = 3 :=
    orderOf_three_of_mod_three (by decide) (by decide) (by decide)
  rw [gaussianPeriod_def, hord, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [pow_zero, pow_one, mul_one]
  have hexp9 :
      Complex.exp (2 * Real.pi * Complex.I * ((3 ^ 2 : ℤ) : ℂ) / ((13 : ℕ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((-4 : ℤ) : ℂ) / ((13 : ℕ) : ℂ)) := by
    have h9 : 2 * Real.pi * Complex.I * ((3 ^ 2 : ℤ) : ℂ) / ((13 : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * ((-4 : ℤ) : ℂ) / ((13 : ℕ) : ℂ) +
          (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h9, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp9]
  set θ₁ : ℝ := 2 * Real.pi / 13
  set θ₃ : ℝ := 6 * Real.pi / 13
  set θ₄ : ℝ := -8 * Real.pi / 13
  have ha : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((13 : ℕ) : ℂ) =
      (θ₁ : ℂ) * Complex.I := by
    simp only [θ₁]; push_cast; ring
  have hb : 2 * Real.pi * Complex.I * ((3 : ℤ) : ℂ) / ((13 : ℕ) : ℂ) =
      (θ₃ : ℂ) * Complex.I := by
    simp only [θ₃]; push_cast; ring
  have hc : 2 * Real.pi * Complex.I * ((-4 : ℤ) : ℂ) / ((13 : ℕ) : ℂ) =
      (θ₄ : ℂ) * Complex.I := by
    simp only [θ₄]; push_cast; ring
  rw [ha, hb, hc]
  set u := Complex.exp ((θ₁ : ℂ) * Complex.I)
  set v := Complex.exp ((θ₃ : ℂ) * Complex.I)
  set w := Complex.exp ((θ₄ : ℂ) * Complex.I)
  have hnorm_sq : ‖u + v + w‖ ^ 2 =
      3 + 2 * Real.cos (4 * Real.pi / 13) - 2 * Real.cos (3 * Real.pi / 13) -
        2 * Real.cos (Real.pi / 13) := by
    have hsq : ‖u + v + w‖ ^ 2 = (u + v + w).re ^ 2 + (u + v + w).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hu_re : u.re = Real.cos θ₁ := Complex.exp_ofReal_mul_I_re θ₁
    have hu_im : u.im = Real.sin θ₁ := Complex.exp_ofReal_mul_I_im θ₁
    have hv_re : v.re = Real.cos θ₃ := Complex.exp_ofReal_mul_I_re θ₃
    have hv_im : v.im = Real.sin θ₃ := Complex.exp_ofReal_mul_I_im θ₃
    have hw_re : w.re = Real.cos θ₄ := Complex.exp_ofReal_mul_I_re θ₄
    have hw_im : w.im = Real.sin θ₄ := Complex.exp_ofReal_mul_I_im θ₄
    have hcos_sq : ∀ x : ℝ, Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq
    have htrig1 : Real.cos (θ₃ - θ₁) = Real.cos (4 * Real.pi / 13) := by
      congr 1; simp only [θ₁, θ₃]; ring
    have htrig2 : Real.cos (θ₁ - θ₄) = -Real.cos (3 * Real.pi / 13) := by
      have harg : θ₁ - θ₄ = Real.pi - 3 * Real.pi / 13 := by
        simp only [θ₁, θ₄]; ring
      rw [harg, Real.cos_pi_sub]
    have htrig3 : Real.cos (θ₃ - θ₄) = -Real.cos (Real.pi / 13) := by
      have harg : θ₃ - θ₄ = Real.pi + Real.pi / 13 := by
        simp only [θ₃, θ₄]; ring
      rw [harg, Real.cos_add, Real.cos_pi, Real.sin_pi]
      ring
    rw [hsq]
    simp only [Complex.add_re, Complex.add_im, hu_re, hv_re, hw_re, hu_im, hv_im, hw_im]
    have h1 := hcos_sq θ₁
    have h2 := hcos_sq θ₃
    have h3 := hcos_sq θ₄
    have hc1 : Real.cos θ₃ * Real.cos θ₁ + Real.sin θ₃ * Real.sin θ₁ = Real.cos (θ₃ - θ₁) :=
      (Real.cos_sub θ₃ θ₁).symm
    have hc2 : Real.cos θ₁ * Real.cos θ₄ + Real.sin θ₁ * Real.sin θ₄ = Real.cos (θ₁ - θ₄) :=
      (Real.cos_sub θ₁ θ₄).symm
    have hc3 : Real.cos θ₃ * Real.cos θ₄ + Real.sin θ₃ * Real.sin θ₄ = Real.cos (θ₃ - θ₄) :=
      (Real.cos_sub θ₃ θ₄).symm
    rw [htrig1] at hc1
    rw [htrig2] at hc2
    rw [htrig3] at hc3
    linarith [h1, h2, h3, hc1, hc2, hc3]
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcos1 : 1 - (Real.pi / 13) ^ 2 / 2 ≤ Real.cos (Real.pi / 13) :=
    Real.one_sub_sq_div_two_le_cos
  have hcos1_gt : (0.97 : ℝ) < Real.cos (Real.pi / 13) := by
    have hsq_lt : (Real.pi / 13) ^ 2 / 2 < 0.03 := by nlinarith
    linarith
  have hsub_cos : Real.cos (3 * Real.pi / 13) - Real.cos (4 * Real.pi / 13) =
      2 * Real.sin (7 * Real.pi / 26) * Real.sin (Real.pi / 26) := by
    rw [Real.cos_sub_cos]
    have ha1 : (3 * Real.pi / 13 + 4 * Real.pi / 13) / 2 = 7 * Real.pi / 26 := by ring
    have ha2 : (3 * Real.pi / 13 - 4 * Real.pi / 13) / 2 = -(Real.pi / 26) := by ring
    rw [ha1, ha2, Real.sin_neg]
    ring
  have hsin1 : (7 : ℝ) / 13 ≤ Real.sin (7 * Real.pi / 26) := by
    have h := Real.mul_le_sin (x := 7 * Real.pi / 26) (by positivity) (by linarith)
    have hsimp : 2 / Real.pi * (7 * Real.pi / 26) = 7 / 13 := by
      field_simp [hpi_pos.ne']
      ring
    linarith
  have hsin2 : (1 : ℝ) / 13 ≤ Real.sin (Real.pi / 26) := by
    have h := Real.mul_le_sin (x := Real.pi / 26) (by positivity) (by linarith)
    have hsimp : 2 / Real.pi * (Real.pi / 26) = 1 / 13 := by
      field_simp [hpi_pos.ne']
      ring
    linarith
  have hdiff_ge : (14 : ℝ) / 169 ≤ Real.cos (3 * Real.pi / 13) - Real.cos (4 * Real.pi / 13) := by
    rw [hsub_cos]
    nlinarith
  have hnorm_sq_lt : ‖u + v + w‖ ^ 2 < 1 := by
    rw [hnorm_sq]
    linarith
  nlinarith [norm_nonneg (u + v + w)]

/-- For $p = 13$ and $\omega = 3$, the Gaussian period $\eta_{13, 3, 1} \in \mathsf{G}(13, 3)$
does not equal $z_1 + z_1 + (z_1 z_2)^{-1}$ for any $z_1, z_2 \in \mathbb{T}$. -/
theorem gaussianPeriod_13_3_1_not_in_typo_deltoid :
    gaussianPeriod 13 3 1 ∈ gaussianPeriodSet 13 3 ∧
      ∀ z₁ z₂ : Circle,
        gaussianPeriod 13 3 1 ≠ (z₁ : ℂ) + (z₁ : ℂ) + ((z₁ : ℂ) * (z₂ : ℂ))⁻¹ := by
  refine ⟨gaussianPeriod_mem_gaussianPeriodSet (by decide) 3 1, ?_⟩
  intro z₁ z₂ heq
  have hge := one_le_norm_typo_deltoid z₁ z₂
  rw [← heq] at hge
  exact absurd norm_gaussianPeriod_13_3_1_lt_one (not_lt_of_ge hge)

/-- The modulus $n = 3019$ is prime, $\omega = 239$ has multiplicative order $3$ modulo $3019$,
$3 \mid 3018$, and $\mathsf{G}(3019, 239)$ is contained in the $d = 3$ deltoid image. -/
theorem gaussianPeriodSet_3019_239_subset_deltoid :
    Nat.Prime 3019 ∧ orderOf ((239 : ℤ) : ZMod 3019) = 3 ∧ 3 ∣ 3019 - 1 ∧
      gaussianPeriodSet 3019 239 ⊆ Set.range (cyclotomicLaurentMap 3) := by
  have hp : Nat.Prime 3019 := by norm_num
  have hcop : IsCoprime (239 : ℤ) ((3019 ^ 1 : ℕ) : ℤ) :=
    isCoprime_of_cube_sub_one_eq_mul (q := 4522) (by norm_num)
  have hord : orderOf ((239 : ℤ) : ZMod (3019 ^ 1)) = 3 :=
    orderOf_three_of_mod_three (by decide) (by rw [Int.modEq_iff_dvd]; exact ⟨-4522, by norm_num⟩)
      (by norm_num)
  have hdvd : 3 ∣ 3019 - 1 := by decide
  have hord' : orderOf ((239 : ℤ) : ZMod 3019) = 3 := by simpa using hord
  refine ⟨hp, hord', hdvd, ?_⟩
  have hsub := gaussianPeriodSet_subset_range_cyclotomicLaurentMap hp one_pos hcop
    (hord.symm ▸ hdvd)
  rw [pow_one, hord'] at hsub
  exact hsub

/-- The modulus $n = 13063$ is prime, $\omega = 1347$ has multiplicative order $3$ modulo $13063$,
$3 \mid 13062$, and $\mathsf{G}(13063, 1347)$ is contained in the $d = 3$ deltoid image. -/
theorem gaussianPeriodSet_13063_1347_subset_deltoid :
    Nat.Prime 13063 ∧ orderOf ((1347 : ℤ) : ZMod 13063) = 3 ∧ 3 ∣ 13063 - 1 ∧
      gaussianPeriodSet 13063 1347 ⊆ Set.range (cyclotomicLaurentMap 3) := by
  have hp : Nat.Prime 13063 := by norm_num
  have hcop : IsCoprime (1347 : ℤ) ((13063 ^ 1 : ℕ) : ℤ) :=
    isCoprime_of_cube_sub_one_eq_mul (q := 187094) (by norm_num)
  have hord : orderOf ((1347 : ℤ) : ZMod (13063 ^ 1)) = 3 :=
    orderOf_three_of_mod_three (by decide) (by rw [Int.modEq_iff_dvd]; exact ⟨-187094, by norm_num⟩)
      (by norm_num)
  have hdvd : 3 ∣ 13063 - 1 := by decide
  have hord' : orderOf ((1347 : ℤ) : ZMod 13063) = 3 := by simpa using hord
  refine ⟨hp, hord', hdvd, ?_⟩
  have hsub := gaussianPeriodSet_subset_range_cyclotomicLaurentMap hp one_pos hcop
    (hord.symm ▸ hdvd)
  rw [pow_one, hord'] at hsub
  exact hsub

/-- The modulus $n = 9114361$ satisfies $3019^2 = 9114361$, $\omega = 3082638$ has multiplicative
order $3$ modulo $9114361$, and $\mathsf{G}(9114361, 3082638)$ is contained in the $d = 3$ deltoid
image. -/
theorem gaussianPeriodSet_9114361_3082638_subset_deltoid :
    3019 ^ 2 = 9114361 ∧ orderOf ((3082638 : ℤ) : ZMod 9114361) = 3 ∧
      gaussianPeriodSet 9114361 3082638 ⊆ Set.range (cyclotomicLaurentMap 3) := by
  have hp : Nat.Prime 3019 := by norm_num
  have hsq : 3019 ^ 2 = 9114361 := by norm_num
  have hcop : IsCoprime (3082638 : ℤ) ((3019 ^ 2 : ℕ) : ℤ) :=
    isCoprime_of_cube_sub_one_eq_mul (q := 3213966584111) (by norm_num)
  have hord : orderOf ((3082638 : ℤ) : ZMod (3019 ^ 2)) = 3 :=
    orderOf_three_of_mod_three (by decide)
      (by rw [Int.modEq_iff_dvd]; exact ⟨-3213966584111, by norm_num⟩) (by norm_num)
  have hdvd : 3 ∣ 3019 - 1 := by decide
  have hord' : orderOf ((3082638 : ℤ) : ZMod 9114361) = 3 := by simpa [hsq] using hord
  refine ⟨hsq, hord', ?_⟩
  have hsub := gaussianPeriodSet_subset_range_cyclotomicLaurentMap hp (by decide) hcop
    (hord.symm ▸ hdvd)
  rw [hsq, hord'] at hsub
  exact hsub

/-! ### Dual-lattice norm bound and asymptotic Hausdorff convergence -/

private lemma card_filter_Icc_coprime (d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 d).filter (·.Coprime d)).card = d.totient := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd1
  · simp
  have hset : (Finset.Icc 1 d).filter (·.Coprime d) = (Finset.range d).filter d.Coprime := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm]
    refine ⟨fun ⟨⟨_, had⟩, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨had, hcop⟩ ↦ ⟨⟨?_, had.le⟩, hcop⟩⟩
    · rcases eq_or_lt_of_le had with rfl | hlt
      · rw [Nat.coprime_self] at hcop; omega
      · exact hlt
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [Nat.coprime_zero_right] at hcop; omega
      · omega
  rw [hset, ← Nat.totient_eq_card_coprime]

private lemma bijOn_mul_mod_Icc_coprime {d a : ℕ} (hd : 0 < d) (ha : a.Coprime d) :
    Set.BijOn (fun m ↦ if d = 1 then 1 else (a * m) % d)
      ↑((Finset.Icc 1 d).filter (·.Coprime d))
      ↑((Finset.Icc 1 d).filter (·.Coprime d)) := by
  classical
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd1
  · refine ⟨fun m hm ↦ ?_, fun m₁ hm₁ m₂ hm₂ _ ↦ ?_, fun m hm ↦ ⟨1, by simp, ?_⟩⟩ <;>
      simp_all
  let f : ℕ → ℕ := fun m ↦ (a * m) % d
  have hmaps : Set.MapsTo f
      ↑((Finset.Icc 1 d).filter (·.Coprime d))
      ↑((Finset.Icc 1 d).filter (·.Coprime d)) := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    have hcop : (f m).Coprime d := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec d (a * m)]
      exact (ha.mul_left hm.2).symm.gcd_eq_one
    have hne0 : f m ≠ 0 := by
      intro h0
      rw [h0, Nat.coprime_zero_left] at hcop
      omega
    exact ⟨⟨Nat.pos_of_ne_zero hne0, (Nat.mod_lt _ hd).le⟩, hcop⟩
  have hinj : Set.InjOn f ↑((Finset.Icc 1 d).filter (·.Coprime d)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁' := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).1
    have hm₂' := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).1
    have hm₁_lt : m₁ < d := lt_of_le_of_ne hm₁'.2 fun h ↦ by
      have hc := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
      rw [h, Nat.coprime_self] at hc
      omega
    have hm₂_lt : m₂ < d := lt_of_le_of_ne hm₂'.2 fun h ↦ by
      have hc := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
      rw [h, Nat.coprime_self] at hc
      omega
    have hmod : a * m₁ ≡ a * m₂ [MOD d] := heq
    exact (hmod.cancel_left_of_coprime ha.symm).eq_of_lt_of_lt hm₁_lt hm₂_lt
  have hsurj : Set.SurjOn f
      ↑((Finset.Icc 1 d).filter (·.Coprime d))
      ↑((Finset.Icc 1 d).filter (·.Coprime d)) :=
    Finset.surjOn_of_injOn_of_card_le f hmaps hinj le_rfl
  refine ⟨fun m hm ↦ ?_, fun m₁ hm₁ m₂ hm₂ heq ↦ ?_, fun m hm ↦ ?_⟩
  · simp only [hd1.ne', ↓reduceIte]
    exact hmaps hm
  · simp only [hd1.ne', ↓reduceIte] at heq
    exact hinj hm₁ hm₂ heq
  · obtain ⟨x, hx, hfx⟩ := hsurj hm
    refine ⟨x, hx, ?_⟩
    simp only [hd1.ne', ↓reduceIte]
    exact hfx

/-- Dual-lattice $\ell^1$ lower bound: for prime $p$, $a > 0$, $\omega$ coprime to $p^a$ with
$d = \mathrm{ord}_{p^a}(\omega) \mid p - 1$, any nonzero vector $u \in \mathbb{Z}^{\varphi(d)}$
satisfying $p^a \mid \sum_{j=0}^{\varphi(d)-1} u_j \omega^j$ satisfies
$p^a \le \bigl(\sum_{j=0}^{\varphi(d)-1} |u_j|\bigr)^{\varphi(d)}$. -/
theorem prime_pow_le_sum_abs_pow_totient {p a : ℕ} (hp : p.Prime) (ha : 0 < a) {ω : ℤ}
    (hω : IsCoprime ω ((p ^ a : ℕ) : ℤ))
    (hd : orderOf (ω : ZMod (p ^ a)) ∣ p - 1)
    {u : Fin (orderOf (ω : ZMod (p ^ a))).totient → ℤ} (hu : u ≠ 0)
    (hdvd : ((p ^ a : ℕ) : ℤ) ∣ ∑ j, u j * ω ^ j.val) :
    p ^ a ≤ (∑ j, (u j).natAbs) ^ (orderOf (ω : ZMod (p ^ a))).totient := by
  classical
  let d := orderOf (ω : ZMod (p ^ a))
  let r := d.totient
  have hq_pos : 0 < p ^ a := pow_pos hp.pos a
  have hd_pos : 0 < d := orderOf_intCast_zmod_pos hq_pos hω
  let P : Polynomial ℤ := ∑ j : Fin r, Polynomial.C (u j) * Polynomial.X ^ j.val
  have hP_coeff : ∀ j : Fin r, P.coeff j.val = u j := by
    intro j
    change (Polynomial.lcoeff ℤ j.val) P = u j
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hne : j.val ≠ k.val := mt (fun h ↦ Fin.ext h.symm) hkj
      simp [hne]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hP_ne0 : P ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
    intro hP0
    have hc := hP_coeff j₀
    rw [hP0, Polynomial.coeff_zero] at hc
    exact hj₀ hc.symm
  have hP_deg_lt : P.degree < (r : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr fun j _ ↦ ?_
    refine (Polynomial.degree_C_mul_X_pow_le j.val (u j)).trans_lt ?_
    exact Nat.cast_lt.mpr j.isLt
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd_pos.ne'
  set S : Finset ℕ := (Finset.Icc 1 d).filter (·.Coprime d)
  have haeval_ne0 : ∀ m ∈ S, Polynomial.aeval (ζ ^ m) P ≠ (0 : ℂ) := by
    intro m hm h0
    have hm_cop : m.Coprime d := (Finset.mem_filter.mp hm).2
    have hζm : IsPrimitiveRoot (ζ ^ m) d := hζ.pow_of_coprime m hm_cop
    let P_rat : Polynomial ℚ := P.map (Int.castRingHom ℚ)
    have hP_rat_ne0 : P_rat ≠ 0 := by
      intro h0
      apply hP_ne0
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      simpa [P_rat] using h0
    have hP_rat_eval : Polynomial.aeval (ζ ^ m) P_rat = (0 : ℂ) := by
      rw [Polynomial.aeval_def] at h0 ⊢
      rw [Polynomial.eval₂_map, Subsingleton.elim ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
        (Int.castRingHom ℂ)]
      exact h0
    have hmin_dvd : minpoly ℚ (ζ ^ m) ∣ P_rat := minpoly.dvd ℚ (ζ ^ m) hP_rat_eval
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζm hd_pos] at hmin_dvd
    have hdeg_le : (Polynomial.cyclotomic d ℚ).degree ≤ P_rat.degree :=
      Polynomial.degree_le_of_dvd hmin_dvd hP_rat_ne0
    have hP_rat_deg : P_rat.degree ≤ P.degree := Polynomial.degree_map_le
    have hcyc_deg : (Polynomial.cyclotomic d ℚ).degree = (r : WithBot ℕ) :=
      Polynomial.degree_cyclotomic d ℚ
    rw [hcyc_deg] at hdeg_le
    exact not_le_of_gt (hP_rat_deg.trans_lt hP_deg_lt) hdeg_le
  let F : Polynomial ℤ := ∏ m ∈ S, P.comp (Polynomial.X ^ m)
  set W : ℂ := ∏ m ∈ S, Polynomial.aeval (ζ ^ m) P
  have hW_ne0 : W ≠ 0 := Finset.prod_ne_zero_iff.mpr haeval_ne0
  have hF_const : ∀ a ∈ Finset.Icc 1 d, a.Coprime d →
      Polynomial.aeval (ζ ^ a) F = W := by
    intro k _ hk_cop
    simp only [F, map_prod, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, ← pow_mul]
    refine Finset.prod_nbij (fun m ↦ if d = 1 then 1 else (k * m) % d) ?_ ?_ ?_ ?_
    · intro m hm
      exact (bijOn_mul_mod_Icc_coprime hd_pos hk_cop).mapsTo hm
    · exact (bijOn_mul_mod_Icc_coprime hd_pos hk_cop).injOn
    · exact (bijOn_mul_mod_Icc_coprime hd_pos hk_cop).surjOn
    · intro m _
      split_ifs with hd1
      · have hd1' : d = 1 := hd1
        have hζ1 : ζ = 1 := by simpa [hd1'] using hζ.pow_eq_one
        simp [hζ1]
      · have hmod : ζ ^ (k * m) = ζ ^ ((k * m) % d) := by
          have hdiv : k * m = d * (k * m / d) + (k * m) % d := (Nat.div_add_mod (k * m) d).symm
          conv_lhs => rw [hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        rw [hmod]
  obtain ⟨N, hN⟩ := Complex.mem_range_intCast_of_forall_coprime_aeval_exp_pow_eq hd_pos hF_const
  have hN_eq : (N : ℂ) = W := hN
  have hN_ne0 : N ≠ 0 := by
    intro hN0
    rw [hN0, Int.cast_zero] at hN_eq
    exact hW_ne0 hN_eq.symm
  have hroot : Polynomial.aeval ζ (F - Polynomial.C N) = 0 := by
    have h1 := hF_const 1 (Finset.mem_Icc.mpr ⟨le_rfl, hd_pos⟩) (Nat.coprime_one_left d)
    rw [pow_one] at h1
    simp [map_sub, h1, hN_eq]
  have hcyc_dvd : Polynomial.cyclotomic d ℤ ∣ F - Polynomial.C N := by
    rw [Polynomial.cyclotomic_eq_minpoly hζ hd_pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hd_pos) hroot
  have hPhi_dvd : ((p ^ a : ℕ) : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval ω :=
    prime_pow_dvd_eval_cyclotomic hp ha hω hd
  have hdiff_dvd : ((p ^ a : ℕ) : ℤ) ∣ F.eval ω - N := by
    rcases hcyc_dvd with ⟨qPoly, hqPoly⟩
    have hev := congrArg (Polynomial.eval ω) hqPoly
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul] at hev
    rw [hev]
    exact dvd_mul_of_dvd_left hPhi_dvd _
  have h1S : 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hd_pos⟩, Nat.coprime_one_left d⟩
  have hP_dvd_F : P ∣ F := by
    have h1 : P.comp (Polynomial.X ^ 1) ∣ F := Finset.dvd_prod_of_mem _ h1S
    simpa using h1
  have hP_eval : P.eval ω = ∑ j : Fin r, u j * ω ^ j.val := by
    have hev : P.eval ω = (Polynomial.evalRingHom ω) P := rfl
    rw [hev]
    simp [P]
  have hF_dvd : ((p ^ a : ℕ) : ℤ) ∣ F.eval ω := by
    rcases hP_dvd_F with ⟨qPoly, hqPoly⟩
    have hev := congrArg (Polynomial.eval ω) hqPoly
    rw [Polynomial.eval_mul, hP_eval] at hev
    rw [hev]
    exact dvd_mul_of_dvd_left hdvd _
  have hN_dvd : ((p ^ a : ℕ) : ℤ) ∣ N := by
    have h := dvd_sub hF_dvd hdiff_dvd
    simpa using h
  have hpa_le_N : p ^ a ≤ N.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hN_ne0) (Int.natCast_dvd.mp hN_dvd)
  have hnorm_W : ‖W‖ ≤ (∑ j : Fin r, ((u j).natAbs : ℝ)) ^ r := by
    have hζ_norm : ‖ζ‖ = 1 := by
      simp only [ζ]
      have harg : 2 * Real.pi * Complex.I / (d : ℂ) =
          ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hfactor : ∀ m ∈ S, ‖Polynomial.aeval (ζ ^ m) P‖ ≤ ∑ j : Fin r, ((u j).natAbs : ℝ) := by
      intro m _
      simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_X, eq_intCast, map_intCast]
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, norm_pow, norm_pow, hζ_norm, one_pow, one_pow, mul_one,
        Complex.norm_intCast, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    calc ‖W‖ = ∏ m ∈ S, ‖Polynomial.aeval (ζ ^ m) P‖ := norm_prod _ _
      _ ≤ ∏ _m ∈ S, ∑ j : Fin r, ((u j).natAbs : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor
      _ = (∑ j : Fin r, ((u j).natAbs : ℝ)) ^ S.card := Finset.prod_const _
      _ = (∑ j : Fin r, ((u j).natAbs : ℝ)) ^ r := by rw [card_filter_Icc_coprime d hd_pos]
  have hpa_real : ((p ^ a : ℕ) : ℝ) ≤ (∑ j : Fin r, ((u j).natAbs : ℝ)) ^ r := by
    have h1 : ((p ^ a : ℕ) : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hpa_le_N
    have h2 : (N.natAbs : ℝ) = ‖W‖ := by
      rw [← hN_eq, Complex.norm_intCast, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    linarith
  exact_mod_cast hpa_real

private lemma integral_fourier_haarAddCircle (k : ℤ) :
    ∫ t : UnitAddCircle, fourier k t ∂AddCircle.haarAddCircle =
      if k = 0 then (1 : ℂ) else 0 := by
  have hT : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hc := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
  have hLHS : fourierCoeff (T := (1 : ℝ)) (fourier k) 0 =
      ∫ t : UnitAddCircle, fourier k t ∂AddCircle.haarAddCircle := by
    simp [fourierCoeff]
  rw [hLHS] at hc
  rw [hc, Pi.single_apply]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

private lemma integral_mFourier_pi {r : ℕ} (u : Fin r → ℤ) :
    ∫ x : UnitAddTorus (Fin r), UnitAddTorus.mFourier u x
      ∂(MeasureTheory.Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) =
      if u = 0 then (1 : ℂ) else 0 := by
  have hT : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [integral_fourier_haarAddCircle]
  by_cases hu : u = 0
  · subst hu
    simp
  · simp only [hu, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    have hj' : u j ≠ 0 := hj
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj'])

private lemma cyclotomicLaurentMap_congr_order {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (z₁ : Fin d₁.totient → Circle) (z₂ : Fin d₂.totient → Circle)
    (hz : ∀ (j₁ : Fin d₁.totient) (j₂ : Fin d₂.totient), j₁.val = j₂.val → z₁ j₁ = z₂ j₂) :
    cyclotomicLaurentMap d₁ z₁ = cyclotomicLaurentMap d₂ z₂ := by
  subst hd
  congr 1
  ext j
  exact congrArg Subtype.val (hz j j rfl)

private lemma exists_threshold_for_center (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : UnitAddTorus (Fin d.totient)) :
    ∃ Q : ℕ, ∀ {p a : ℕ} {ω : ℤ},
      Q ≤ p ^ a → p.Prime → 0 < a →
      IsCoprime ω ((p ^ a : ℕ) : ℤ) →
      orderOf (ω : ZMod (p ^ a)) = d →
      d ∣ p - 1 →
      ∃ m : ℤ, dist (gaussianPeriod (p ^ a) ω m)
        (cyclotomicLaurentMap d (fun j ↦ AddCircle.toCircle (x₀ j))) < δ := by
  classical
  let r := d.totient
  have hT : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let e : UnitAddTorus (Fin r) → (Fin r → Circle) := fun x j ↦ AddCircle.toCircle (x j)
  have he_cont : Continuous e :=
    continuous_pi fun j ↦ AddCircle.continuous_toCircle.comp (continuous_apply j)
  let f : C(UnitAddTorus (Fin r), ℂ) :=
    ⟨fun x ↦ cyclotomicLaurentMap d (e x), (continuous_cyclotomicLaurentMap d).comp he_cont⟩
  let h : C(UnitAddTorus (Fin r), ℝ) :=
    ⟨fun x ↦ max 0 (δ - dist (f x) (f x₀)),
      continuous_const.max (continuous_const.sub (f.continuous.dist continuous_const))⟩
  let μ : MeasureTheory.Measure (UnitAddTorus (Fin r)) :=
    MeasureTheory.Measure.pi (fun _ ↦ AddCircle.haarAddCircle)
  have hI_pos : 0 < ∫ x, h x ∂μ := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (μ := μ) (x := x₀) h.continuous (HasCompactSupport.of_compactSpace h)
      (fun x ↦ le_max_left _ _) ?_
    have hx₀_eq : h x₀ = δ := by simp [h, hδ.le]
    rw [hx₀_eq]
    exact hδ.ne'
  set I_h := ∫ x, h x ∂μ
  let hC : C(UnitAddTorus (Fin r), ℂ) :=
    ⟨fun x ↦ (h x : ℂ), Complex.continuous_ofReal.comp h.continuous⟩
  have hhC_mem : hC ∈
      (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin r)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  obtain ⟨T, hT_mem, hT_dist⟩ :=
    Metric.mem_closure_iff.mp hhC_mem (I_h / 3) (by positivity)
  obtain ⟨c, hc_sum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hT_mem
  let M : ℕ := c.support.sup (fun u ↦ ∑ j : Fin r, (u j).natAbs)
  refine ⟨M ^ r + 1, ?_⟩
  intro p a ω hQ hp ha hω hord hdvd_pred
  set q := p ^ a with hq_def
  have hq_pos : 0 < q := pow_pos hp.pos a
  have hdvd_pred' : orderOf (ω : ZMod (p ^ a)) ∣ p - 1 := by rwa [hord]
  let y : ℕ → UnitAddTorus (Fin r) :=
    fun m j ↦ (((ω ^ j.val * (m : ℤ) : ℤ) : ℝ) / (q : ℝ) : UnitAddCircle)
  have hT_eq : ∀ x, T x = ∑ u ∈ c.support, c u * UnitAddTorus.mFourier u x := by
    intro x
    rw [← hc_sum, Finsupp.sum]
    simp [ContinuousMap.coe_sum, ContinuousMap.coe_smul]
  have hmFourier_ym : ∀ u (m : ℕ),
      UnitAddTorus.mFourier u (y m) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((∑ j : Fin r, u j * ω ^ j.val : ℤ) : ℂ)) / (q : ℂ)) ^ m := by
    intro u m
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    have hterm : ∀ j : Fin r,
        fourier (u j) (y m j) =
          Complex.exp (2 * Real.pi * Complex.I * ((u j * ω ^ j.val * (m : ℤ) : ℤ) : ℂ) /
            (q : ℂ)) := by
      intro j
      simp only [y]
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    rw [← Complex.exp_sum, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_mFourier : ∀ u ∈ c.support,
      ∑ m ∈ Finset.range q, UnitAddTorus.mFourier u (y m) =
        if u = 0 then (q : ℂ) else 0 := by
    intro u hu
    simp_rw [hmFourier_ym]
    set A : ℤ := ∑ j : Fin r, u j * ω ^ j.val
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (A : ℂ) / (q : ℂ))
    by_cases hu0 : u = 0
    · subst hu0
      have hA0 : A = 0 := by simp [A]
      have hζ1 : ζ = 1 := by simp [ζ, hA0]
      simp [hζ1]
    · simp only [hu0, ↓reduceIte]
      have hζ_pow : ζ ^ q = 1 := by
        simp only [ζ, ← Complex.exp_nat_mul]
        have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        have harg : (q : ℂ) * (2 * Real.pi * Complex.I * (A : ℂ) / (q : ℂ)) =
            (A : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hq0]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hnot_dvd : ¬ ((q : ℤ) ∣ A) := by
        intro hdvdA
        let eFin : Fin (orderOf (ω : ZMod (p ^ a))).totient ≃ Fin r :=
          (Fin.castOrderIso (congrArg Nat.totient hord)).toEquiv
        let u' : Fin (orderOf (ω : ZMod (p ^ a))).totient → ℤ := fun j ↦ u (eFin j)
        have hu'_ne : u' ≠ 0 := by
          intro h0
          apply hu0
          ext j
          have hjj := congrFun h0 (eFin.symm j)
          simpa [u'] using hjj
        have hsum_u' : ∑ j, u' j * ω ^ j.val = A := by
          refine Fintype.sum_equiv eFin
            (fun j ↦ u' j * ω ^ j.val) (fun j ↦ u j * ω ^ j.val) fun j ↦ ?_
          simp [u', eFin]
        have hdvd' : ((p ^ a : ℕ) : ℤ) ∣ ∑ j, u' j * ω ^ j.val := by
          rwa [hsum_u']
        have hbound := prime_pow_le_sum_abs_pow_totient hp ha hω hdvd_pred' hu'_ne hdvd'
        have hsum_abs : ∑ j, (u' j).natAbs = ∑ j : Fin r, (u j).natAbs := by
          refine Fintype.sum_equiv eFin
            (fun j ↦ (u' j).natAbs) (fun j ↦ (u j).natAbs) fun j ↦ ?_
          simp [u']
        rw [hsum_abs, hord] at hbound
        change p ^ a ≤ (∑ j : Fin r, (u j).natAbs) ^ r at hbound
        have hle_M : ∑ j : Fin r, (u j).natAbs ≤ M :=
          Finset.le_sup (f := fun u ↦ ∑ j : Fin r, (u j).natAbs) hu
        have hpow_le : (∑ j : Fin r, (u j).natAbs) ^ r ≤ M ^ r := Nat.pow_le_pow_left hle_M r
        omega
      have hζ_ne1 : ζ ≠ 1 := by
        intro hζ1
        apply hnot_dvd
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hζ1
        have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hmul : (A : ℂ) * (2 * Real.pi * Complex.I) =
            ((q : ℂ) * (k : ℂ)) * (2 * Real.pi * Complex.I) := by
          calc (A : ℂ) * (2 * Real.pi * Complex.I)
              = (2 * Real.pi * Complex.I * (A : ℂ) / (q : ℂ)) * (q : ℂ) := by
                field_simp [hq0]
            _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) * (q : ℂ) := by rw [hk]
            _ = ((q : ℂ) * (k : ℂ)) * (2 * Real.pi * Complex.I) := by ring
        have hC : ((A : ℤ) : ℂ) = (((q : ℤ) * k : ℤ) : ℂ) := by
          push_cast
          exact mul_right_cancel₀ h2piI hmul
        exact ⟨k, Int.cast_injective hC⟩
      have hgeom : (∑ m ∈ Finset.range q, ζ ^ m) * (ζ - 1) = 0 := by
        rw [geom_sum_mul, hζ_pow, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have hsum_T : ∑ m ∈ Finset.range q, T (y m) = (q : ℂ) * c 0 := by
    simp_rw [hT_eq]
    rw [Finset.sum_comm]
    have h2 : ∑ u ∈ c.support, ∑ m ∈ Finset.range q, c u * UnitAddTorus.mFourier u (y m) =
        ∑ u ∈ c.support, c u * if u = 0 then (q : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.mul_sum, hsum_mFourier u hu]
    rw [h2]
    by_cases h0 : (0 : Fin r → ℤ) ∈ c.support
    · rw [Finset.sum_eq_single 0]
      · simp [mul_comm]
      · intro u _ hu0; simp [hu0]
      · intro hnot; exact absurd h0 hnot
    · have hc0 : c 0 = 0 := Finsupp.notMem_support_iff.mp h0
      rw [hc0, mul_zero]
      exact Finset.sum_eq_zero fun u hu ↦ by
        have hu0 : u ≠ 0 := fun h ↦ h0 (h ▸ hu)
        simp [hu0]
  have hint_T : ∫ x, T x ∂μ = c 0 := by
    simp_rw [hT_eq]
    rw [MeasureTheory.integral_finsetSum]
    · have h2 : ∑ u ∈ c.support, ∫ x, c u * UnitAddTorus.mFourier u x ∂μ =
          ∑ u ∈ c.support, c u * if u = 0 then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [MeasureTheory.integral_const_mul, integral_mFourier_pi]
      rw [h2]
      by_cases h0 : (0 : Fin r → ℤ) ∈ c.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro u _ hu0; simp [hu0]
        · intro hnot; exact absurd h0 hnot
      · have hc0 : c 0 = 0 := Finsupp.notMem_support_iff.mp h0
        rw [hc0]
        exact Finset.sum_eq_zero fun u hu ↦ by
          have hu0 : u ≠ 0 := fun h ↦ h0 (h ▸ hu)
          simp [hu0]
    · intro u _
      have hu_cont : Continuous fun x ↦ c u * UnitAddTorus.mFourier u x :=
        continuous_const.mul (UnitAddTorus.mFourier u).continuous
      exact hu_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have havg_eq : (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q, T (y m) = ∫ x, T x ∂μ := by
    rw [hsum_T, hint_T]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    field_simp [hq0]
  have hint_re_bound : 2 * I_h / 3 < (∫ x, T x ∂μ).re := by
    have hint_diff : ‖∫ x, ((h x : ℂ) - T x) ∂μ‖ ≤ dist hC T := by
      have hint1 : ‖∫ x, (hC x - T x) ∂μ‖ ≤ ∫ x, ‖hC x - T x‖ ∂μ :=
        MeasureTheory.norm_integral_le_integral_norm _
      have hint2 : ∫ x, ‖hC x - T x‖ ∂μ ≤ ∫ _x : UnitAddTorus (Fin r), dist hC T ∂μ := by
        refine MeasureTheory.integral_mono ?_ ?_ fun x ↦ ?_
        · exact (hC.continuous.sub T.continuous).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact continuous_const.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · rw [← dist_eq_norm]
          exact ContinuousMap.dist_apply_le_dist x
      have hint3 : ∫ _x : UnitAddTorus (Fin r), dist hC T ∂μ = dist hC T := by
        simp [μ]
      exact hint1.trans (hint2.trans_eq hint3)
    have hint_sub : (∫ x, hC x ∂μ) - (∫ x, T x ∂μ) = ∫ x, (hC x - T x) ∂μ := by
      rw [← MeasureTheory.integral_sub]
      · exact hC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact T.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_hC : (∫ x, hC x ∂μ) = (I_h : ℂ) := by
      simp only [hC, ContinuousMap.coe_mk, I_h]
      exact integral_ofReal
    have hre : I_h - (∫ x, T x ∂μ).re ≤ ‖∫ x, (hC x - T x) ∂μ‖ := by
      rw [← hint_sub, hint_hC]
      have := Complex.re_le_norm ((I_h : ℂ) - ∫ x, T x ∂μ)
      simpa using this
    linarith [hre.trans hint_diff, hT_dist]
  have hdisc_bound : I_h / 3 < (q : ℝ)⁻¹ * ∑ m ∈ Finset.range q, h (y m) := by
    have hpt : ∀ m ∈ Finset.range q, (T (y m)).re - h (y m) ≤ dist hC T := by
      intro m _
      have hre : (T (y m)).re - h (y m) = (T (y m) - hC (y m)).re := by simp [hC]
      rw [hre]
      calc (T (y m) - hC (y m)).re ≤ ‖T (y m) - hC (y m)‖ := Complex.re_le_norm _
        _ = dist (hC (y m)) (T (y m)) := by rw [norm_sub_rev, dist_eq_norm]
        _ ≤ dist hC T := ContinuousMap.dist_apply_le_dist (y m)
    have hsum_pt : ∑ m ∈ Finset.range q, ((T (y m)).re - h (y m)) ≤ (q : ℝ) * dist hC T := by
      calc ∑ m ∈ Finset.range q, ((T (y m)).re - h (y m))
          ≤ ∑ _m ∈ Finset.range q, dist hC T := Finset.sum_le_sum hpt
        _ = (q : ℝ) * dist hC T := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib] at hsum_pt
    have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have havg_T_re : (q : ℝ)⁻¹ * ∑ m ∈ Finset.range q, (T (y m)).re = (∫ x, T x ∂μ).re := by
      have h1 := congrArg Complex.re havg_eq
      rw [Complex.mul_re, Complex.re_sum] at h1
      have hqre : ((q : ℂ)⁻¹).re = (q : ℝ)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      have hqim : ((q : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
      rw [hqre, hqim, zero_mul, sub_zero] at h1
      exact h1
    have hdiv_pt : (q : ℝ)⁻¹ * ∑ m ∈ Finset.range q, (T (y m)).re -
        (q : ℝ)⁻¹ * ∑ m ∈ Finset.range q, h (y m) ≤ dist hC T := by
      have := mul_le_mul_of_nonneg_left hsum_pt (inv_nonneg.mpr hq_real_pos.le)
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hq_real_pos.ne', one_mul] at this
      exact this
    rw [havg_T_re] at hdiv_pt
    linarith [hT_dist]
  have hex_m : ∃ m ∈ Finset.range q, 0 < h (y m) := by
    by_contra hnone
    push Not at hnone
    have hsum_le : ∑ m ∈ Finset.range q, h (y m) ≤ 0 :=
      Finset.sum_nonpos hnone
    have havg_le : (q : ℝ)⁻¹ * ∑ m ∈ Finset.range q, h (y m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg q)) hsum_le
    linarith
  rcases hex_m with ⟨m, -, hm_pos⟩
  have hm_lt : dist (f (y m)) (f x₀) < δ := by
    simp only [h, ContinuousMap.coe_mk] at hm_pos
    rcases le_max_iff.mp (lt_of_le_of_lt (le_refl 0) hm_pos).le with h0 | _
    · have : 0 < δ - dist (f (y m)) (f x₀) := by
        by_contra hle
        rw [max_eq_left (not_lt.mp hle)] at hm_pos
        exact lt_irrefl 0 hm_pos
      linarith
    · by_contra hle
      have hmax : max 0 (δ - dist (f (y m)) (f x₀)) = 0 := max_eq_left (by linarith)
      rw [hmax] at hm_pos
      exact lt_irrefl 0 hm_pos
  refine ⟨(m : ℤ), ?_⟩
  have hgp_eq : gaussianPeriod (p ^ a) ω (m : ℤ) = f (y m) := by
    rw [gaussianPeriod_eq_cyclotomicLaurentMap hp ha hω hdvd_pred' (m : ℤ)]
    refine cyclotomicLaurentMap_congr_order hord _ _ fun j₁ j₂ hj ↦ ?_
    simp only [e, y]
    rw [AddCircle.toCircle_apply_mk, div_one, hj]
    congr 1
    push_cast [hq_def]
    ring
  rw [hgp_eq]
  change dist (f (y m)) (f x₀) < δ
  exact hm_lt

/-- **Asymptotic filling-out theorem**: for any $d \in \mathbb{N}$ and $\varepsilon > 0$, there
exists a threshold $Q$ such that for every prime $p$, $a > 0$, and $\omega \in \mathbb{Z}$ coprime
to $p^a$ with $\mathrm{ord}_{p^a}(\omega) = d \mid p - 1$ and $p^a \ge Q$, the Hausdorff distance
between $\mathsf{G}(p^a, \omega)$ and the image of `cyclotomicLaurentMap d` is strictly less than
$\varepsilon$. -/
theorem exists_threshold_hausdorffDist_gaussianPeriodSet_lt (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ {p a : ℕ} {ω : ℤ},
      Q ≤ p ^ a → p.Prime → 0 < a →
      IsCoprime ω ((p ^ a : ℕ) : ℤ) →
      orderOf (ω : ZMod (p ^ a)) = d →
      d ∣ p - 1 →
      Metric.hausdorffDist (gaussianPeriodSet (p ^ a) ω)
        (Set.range (cyclotomicLaurentMap d)) < ε := by
  classical
  set r := d.totient with hr_def
  have hT : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let e : UnitAddTorus (Fin r) → (Fin r → Circle) := fun x j ↦ AddCircle.toCircle (x j)
  have he_cont : Continuous e :=
    continuous_pi fun j ↦ AddCircle.continuous_toCircle.comp (continuous_apply j)
  have he_surj : Function.Surjective e := by
    intro z
    have hsurj1 : Function.Surjective (AddCircle.toCircle (T := (1 : ℝ))) := by
      intro w
      obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective w
      refine ⟨x, ?_⟩
      simpa [AddCircle.homeomorphCircle_apply one_ne_zero] using hx
    choose g hg using fun j ↦ hsurj1 (z j)
    exact ⟨g, funext hg⟩
  let f : C(UnitAddTorus (Fin r), ℂ) :=
    ⟨fun x ↦ cyclotomicLaurentMap d (e x), (continuous_cyclotomicLaurentMap d).comp he_cont⟩
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hcover : (Set.univ : Set (UnitAddTorus (Fin r))) ⊆
      ⋃ x : UnitAddTorus (Fin r), f ⁻¹' Metric.ball (f x) δ := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self hδ⟩
  have hopen : ∀ x : UnitAddTorus (Fin r), IsOpen (f ⁻¹' Metric.ball (f x) δ) :=
    fun x ↦ Metric.isOpen_ball.preimage f.continuous
  obtain ⟨I, hI_cover⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  choose Q_of hQ_of using fun x : UnitAddTorus (Fin r) ↦ exists_threshold_for_center d hδ x
  refine ⟨I.sup Q_of, ?_⟩
  intro p a ω hQ hp ha hω hord hdvd_pred
  have hq_pos : 0 < p ^ a := pow_pos hp.pos a
  have hdvd_pred' : orderOf (ω : ZMod (p ^ a)) ∣ p - 1 := by rwa [hord]
  have hsub : gaussianPeriodSet (p ^ a) ω ⊆ Set.range (cyclotomicLaurentMap d) := by
    have := gaussianPeriodSet_subset_range_cyclotomicLaurentMap hp ha hω hdvd_pred'
    rwa [hord] at this
  have hle : Metric.hausdorffDist (gaussianPeriodSet (p ^ a) ω)
      (Set.range (cyclotomicLaurentMap d)) ≤ 2 * δ := by
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro z hz
      exact ⟨z, hsub hz, by simp [δ, hδ.le]⟩
    · rintro w ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := he_surj z
      have hy_mem : y ∈ ⋃ x ∈ I, f ⁻¹' Metric.ball (f x) δ := hI_cover (Set.mem_univ y)
      simp only [Set.mem_iUnion, Set.mem_preimage, Metric.mem_ball, exists_prop] at hy_mem
      rcases hy_mem with ⟨x₀, hx₀I, hy_dist⟩
      have hQx₀ : Q_of x₀ ≤ p ^ a := (Finset.le_sup hx₀I).trans hQ
      obtain ⟨m, hm_dist⟩ := hQ_of x₀ hQx₀ hp ha hω hord hdvd_pred
      refine ⟨gaussianPeriod (p ^ a) ω m,
        gaussianPeriod_mem_gaussianPeriodSet hq_pos ω m, ?_⟩
      have htri := dist_triangle (f y) (f x₀) (gaussianPeriod (p ^ a) ω m)
      have hm_dist' : dist (f x₀) (gaussianPeriod (p ^ a) ω m) < δ := by
        simpa [dist_comm, f, e] using hm_dist
      have hsum_lt : dist (f y) (gaussianPeriod (p ^ a) ω m) < δ + δ :=
        htri.trans_lt (add_lt_add hy_dist hm_dist')
      have hdist_eq : dist (cyclotomicLaurentMap d (e y)) (gaussianPeriod (p ^ a) ω m) =
          dist (f y) (gaussianPeriod (p ^ a) ω m) := rfl
      rw [hdist_eq]
      linarith
  have h2δ : 2 * δ < ε := by
    simp only [δ]
    linarith
  exact hle.trans_lt h2δ

/-- Sequence-level **Hausdorff convergence**: for any $d \in \mathbb{N}$ and any sequence
$(p_n, a_n, \omega_n)$ with $p_n$ prime, $a_n > 0$, $\gcd(\omega_n, p_n^{a_n}) = 1$,
$\mathrm{ord}_{p_n^{a_n}}(\omega_n) = d \mid p_n - 1$, and $p_n^{a_n} \to \infty$, the Hausdorff
distance between $\mathsf{G}(p_n^{a_n}, \omega_n)$ and the image of `cyclotomicLaurentMap d`
converges to $0$. -/
theorem tendsto_hausdorffDist_gaussianPeriodSet_zero (d : ℕ)
    {p a : ℕ → ℕ} {ω : ℕ → ℤ}
    (hp : ∀ n, (p n).Prime) (ha : ∀ n, 0 < a n)
    (hω : ∀ n, IsCoprime (ω n) (((p n ^ a n : ℕ) : ℤ)))
    (hord : ∀ n, orderOf ((ω n : ZMod (p n ^ a n))) = d)
    (hdvd : ∀ n, d ∣ p n - 1)
    (htend : Filter.Tendsto (fun n ↦ p n ^ a n) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ Metric.hausdorffDist (gaussianPeriodSet (p n ^ a n) (ω n))
        (Set.range (cyclotomicLaurentMap d)))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Q, hQ⟩ := exists_threshold_hausdorffDist_gaussianPeriodSet_lt d hε
  have hEv : ∀ᶠ n in Filter.atTop, Q ≤ p n ^ a n := Filter.tendsto_atTop.mp htend Q
  filter_upwards [hEv] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact hQ hn (hp n) (ha n) (hω n) (hord n) (hdvd n)

end Complex

end Papers.arxiv_2012_10015
