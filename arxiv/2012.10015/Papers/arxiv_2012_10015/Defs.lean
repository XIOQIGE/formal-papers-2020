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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.ZMod.Units

import Mathlib.RingTheory.Int.Basic

/-!
# Gaussian Periods, Plot Sets, Coloring Schemes, and CRT Factorization

This module introduces the foundational definitions and basic structural properties for complex
Gaussian periods $\eta_{n, \omega, k}$, their plot sets $\mathsf{G}(n, \omega) \subset \mathbb{C}$,
Lutz's modular coloring classes, and Chinese Remainder Theorem factorization when the moduli and
multiplicative orders are coprime.

## Main declarations

- **Multiplicative order helpers**:
  - `Complex.isUnit_intCast_zmod`, `Complex.orderOf_intCast_zmod_pos`,
    `Complex.orderOf_intCast_zmod_dvd_of_dvd`, `Complex.isCoprime_intCast_of_dvd`.
- **Gaussian periods**:
  - `Complex.gaussianPeriod`, `Complex.gaussianPeriod_def`, `Complex.gaussianPeriod_zero_right`,
    `Complex.gaussianPeriod_one_left`, `Complex.gaussianPeriod_congr_mod_right`,
    `Complex.gaussianPeriod_congr_zmod_right`, `Complex.gaussianPeriod_congr_mod_mid`,
    `Complex.gaussianPeriod_add_modulus`, `Complex.gaussianPeriod_mul_pow`,
    `Complex.gaussianPeriod_mul_zpow_unit`, `Complex.star_gaussianPeriod`,
    `Complex.gaussianPeriod_mul_divisor`, `Complex.gaussianPeriod_eq_mul_div_gcd`,
    `Complex.orderOf_div_orderOf_div_gcd_pos`, `Complex.isCoprime_div_gcd`.
- **Gaussian period plot sets**:
  - `Complex.gaussianPeriodSet`, `Complex.gaussianPeriodSet_def`,
    `Complex.mem_gaussianPeriodSet_iff`, `Complex.gaussianPeriod_mem_gaussianPeriodSet`,
    `Complex.gaussianPeriodSet_eq_range_int`, `Complex.gaussianPeriodSet_eq_image_range`,
    `Complex.gaussianPeriodSet_nonempty`, `Complex.gaussianPeriodSet_finite`,
    `Complex.isCompact_gaussianPeriodSet`, `Complex.isBounded_gaussianPeriodSet`,
    `Complex.smul_gaussianPeriodSet_subset`, `Complex.smul_gaussianPeriodSet_div_gcd_subset`.
- **Coloring scheme**:
  - `Complex.gaussianPeriodColorClass`, `Complex.gaussianPeriodColorClass_def`,
    `Complex.mem_gaussianPeriodColorClass_iff`, `Complex.gaussianPeriodColorClass_congr_mod`,
    `Complex.gaussianPeriodColorClass_subset_gaussianPeriodSet`,
    `Complex.gaussianPeriodColorClass_eq_Icc`, `Complex.smul_gaussianPeriodSet_subset_colorClass`,
    `Complex.IsColoringCompatible`, `Complex.isColoringCompatible_def`,
    `Complex.isColoringCompatible_iff`, `Complex.colorEquiv`, `Complex.colorEquiv_def`,
    `Complex.isColoringCompatible_iff_colorEquiv`.
- **Chinese Remainder Theorem factorization**:
  - `Complex.orderOf_intCast_zmod_mul_of_coprime`, `Complex.gaussianPeriod_mul_of_coprime`,
    `Complex.gaussianPeriodSet_mul_of_coprime`.

## Source correspondence

Formalizes the core definitions and structural properties from
`GaussianFinal.tex` (`arXiv:2012.10015v1`):
- Introduction (definition of $\eta_{n, \omega, k}$ and rescaling by $\gcd(n, k)$):
  `Complex.gaussianPeriod`, `Complex.gaussianPeriod_mul_divisor`,
  `Complex.gaussianPeriod_eq_mul_div_gcd`, `Complex.orderOf_div_orderOf_div_gcd_pos`,
  `Complex.isCoprime_div_gcd`.
- "Creating and viewing plots of Gaussian periods" (plot set $\mathsf{G}(n, \omega)$):
  `Complex.gaussianPeriodSet`, `Complex.gaussianPeriodSet_eq_range_int`,
  `Complex.isCompact_gaussianPeriodSet`, `Complex.isBounded_gaussianPeriodSet`.
- "Using color to reveal structures" and "Algebraic structures" (coloring classes, invariance under
  multiplication by powers of $\omega$, rescaled sub-plots $\mathsf{G}(n / c, \omega)$):
  `Complex.gaussianPeriod_mul_pow`, `Complex.gaussianPeriod_mul_zpow_unit`,
  `Complex.gaussianPeriodColorClass`, `Complex.IsColoringCompatible`, `Complex.colorEquiv`,
  `Complex.smul_gaussianPeriodSet_subset`, `Complex.smul_gaussianPeriodSet_div_gcd_subset`,
  `Complex.smul_gaussianPeriodSet_subset_colorClass`.
- "Asymptotic behavior" (Chinese Remainder Theorem factorization):
  `Complex.orderOf_intCast_zmod_mul_of_coprime`, `Complex.gaussianPeriod_mul_of_coprime`,
  `Complex.gaussianPeriodSet_mul_of_coprime`.
-/

public section

namespace Papers.arxiv_2012_10015

namespace Complex

/-! ### Multiplicative order helpers -/

/-- If `n > 0` and `ω : ℤ` is coprime to `n`, then the image of `ω` in `ZMod n` is a unit. -/
theorem isUnit_intCast_zmod {n : ℕ} (hn : 0 < n) {ω : ℤ} (hω : IsCoprime ω (n : ℤ)) :
    IsUnit (ω : ZMod n) := by
  have : NeZero n := ⟨hn.ne'⟩
  rcases hω with ⟨a, b, hab⟩
  have hcast : ((a * ω + b * (n : ℤ) : ℤ) : ZMod n) = (1 : ZMod n) := by
    rw [hab, Int.cast_one]
  refine ⟨⟨(ω : ZMod n), (a : ZMod n), ?_, ?_⟩, rfl⟩
  · simpa [mul_comm] using hcast
  · simpa using hcast

/-- If `n > 0` and `ω : ℤ` is coprime to `n`, then `ω` has positive multiplicative order in
`ZMod n`. -/
theorem orderOf_intCast_zmod_pos {n : ℕ} (hn : 0 < n) {ω : ℤ} (hω : IsCoprime ω (n : ℤ)) :
    0 < orderOf (ω : ZMod n) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u, hu⟩ := isUnit_intCast_zmod hn hω
  rw [← hu]
  exact (Units.isOfFinOrder_val.mpr (isOfFinOrder_of_finite u)).orderOf_pos

/-- If `m ∣ n` and `ω : ℤ` is coprime to `n`, then `ω` is coprime to `m`. -/
theorem isCoprime_intCast_of_dvd {m n : ℕ} (hmn : m ∣ n) {ω : ℤ} (hω : IsCoprime ω (n : ℤ)) :
    IsCoprime ω (m : ℤ) := by
  rcases hmn with ⟨q, rfl⟩
  rw [Nat.cast_mul] at hω
  exact hω.of_mul_right_left

/-- If `0 < m`, `m ∣ n`, and `ω : ℤ` is coprime to `n`, then the multiplicative order of `ω` in
`ZMod m` divides its multiplicative order in `ZMod n`. -/
theorem orderOf_intCast_zmod_dvd_of_dvd {m n : ℕ} (hm : 0 < m) (hmn : m ∣ n) {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) :
    orderOf (ω : ZMod m) ∣ orderOf (ω : ZMod n) := by
  have hm_pos : 0 < orderOf (ω : ZMod m) :=
    orderOf_intCast_zmod_pos hm (isCoprime_intCast_of_dvd hmn hω)
  have hpow : (ω : ZMod m) ^ orderOf (ω : ZMod n) = 1 := by
    have hmap : ZMod.castHom hmn (ZMod m) ((ω : ZMod n) ^ orderOf (ω : ZMod n)) = 1 := by
      rw [pow_orderOf_eq_one, map_one]
    rw [map_pow, map_intCast] at hmap
    exact hmap
  have hrem : orderOf (ω : ZMod n) % orderOf (ω : ZMod m) = 0 := by
    by_contra hne
    have hlt : orderOf (ω : ZMod n) % orderOf (ω : ZMod m) < orderOf (ω : ZMod m) :=
      Nat.mod_lt _ hm_pos
    have hpow_rem : (ω : ZMod m) ^ (orderOf (ω : ZMod n) % orderOf (ω : ZMod m)) = 1 := by
      rw [pow_mod_orderOf, hpow]
    exact absurd (orderOf_le_of_pow_eq_one (Nat.pos_of_ne_zero hne) hpow_rem) (not_le_of_gt hlt)
  exact Nat.dvd_of_mod_eq_zero hrem

/-! ### Gaussian periods -/

/-- The Gaussian period $\eta_{n, \omega, k} = \sum_{j = 0}^{d - 1} e^{2 \pi i \omega^j k / n}$,
where $d = \mathrm{ord}_n(\omega)$ is the multiplicative order of $\omega$ in `ZMod n`. -/
noncomputable def gaussianPeriod (n : ℕ) (ω k : ℤ) : ℂ :=
  ∑ j ∈ Finset.range (orderOf (ω : ZMod n)),
    Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (n : ℂ))

/-- Definitional unfolding of `Complex.gaussianPeriod`. -/
theorem gaussianPeriod_def (n : ℕ) (ω k : ℤ) :
    gaussianPeriod n ω k =
      ∑ j ∈ Finset.range (orderOf (ω : ZMod n)),
        Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (n : ℂ)) := by
  rfl

private theorem exp_two_pi_I_div_congr_mod {n : ℕ} (hn : 0 < n) {a b : ℤ}
    (hab : a ≡ b [ZMOD (n : ℤ)]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ)) := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hab.symm
  have ha : (a : ℂ) = (b : ℂ) + (t : ℂ) * (n : ℂ) := by
    have h1 : a = b + (n : ℤ) * t := by linarith
    push_cast [h1]
    ring
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ha]
  have harg :
      2 * Real.pi * Complex.I * ((b : ℂ) + (t : ℂ) * (n : ℂ)) / (n : ℂ) =
        2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ) + (t : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp, grind =]
theorem gaussianPeriod_zero_right (n : ℕ) (ω : ℤ) :
    gaussianPeriod n ω 0 = (orderOf (ω : ZMod n) : ℂ) := by
  rw [gaussianPeriod_def]
  simp

@[simp, grind =]
theorem gaussianPeriod_one_left (ω k : ℤ) :
    gaussianPeriod 1 ω k = 1 := by
  rw [gaussianPeriod_def]
  have h1 : (ω : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h1, orderOf_one, Finset.sum_range_one]
  simp only [pow_zero, one_mul, Nat.cast_one, div_one]
  rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I) (k : ℂ)]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Gaussian periods depend on `k` only modulo `n` (for `0 < n`). -/
theorem gaussianPeriod_congr_mod_right {n : ℕ} (hn : 0 < n) (ω : ℤ) {k₁ k₂ : ℤ}
    (hk : k₁ ≡ k₂ [ZMOD (n : ℤ)]) :
    gaussianPeriod n ω k₁ = gaussianPeriod n ω k₂ := by
  rw [gaussianPeriod_def, gaussianPeriod_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact exp_two_pi_I_div_congr_mod hn (Int.ModEq.mul_left (ω ^ j) hk)

/-- Gaussian periods depend on `k` only through its image in `ZMod n` (for `0 < n`). -/
theorem gaussianPeriod_congr_zmod_right {n : ℕ} (hn : 0 < n) (ω : ℤ) {k₁ k₂ : ℤ}
    (hk : (k₁ : ZMod n) = (k₂ : ZMod n)) :
    gaussianPeriod n ω k₁ = gaussianPeriod n ω k₂ :=
  gaussianPeriod_congr_mod_right hn ω ((ZMod.intCast_eq_intCast_iff k₁ k₂ n).mp hk)

/-- Gaussian periods depend on the generator `ω` only modulo `n` (for `0 < n`). -/
theorem gaussianPeriod_congr_mod_mid {n : ℕ} (hn : 0 < n) {ω₁ ω₂ : ℤ}
    (hω : ω₁ ≡ ω₂ [ZMOD (n : ℤ)]) (k : ℤ) :
    gaussianPeriod n ω₁ k = gaussianPeriod n ω₂ k := by
  rw [gaussianPeriod_def, gaussianPeriod_def]
  have hcast : (ω₁ : ZMod n) = (ω₂ : ZMod n) := (ZMod.intCast_eq_intCast_iff ω₁ ω₂ n).mpr hω
  rw [hcast]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact exp_two_pi_I_div_congr_mod hn (Int.ModEq.mul_right k (hω.pow j))

/-- Shifting `k` by the modulus `n` leaves `gaussianPeriod n ω k` unchanged (for `0 < n`). -/
theorem gaussianPeriod_add_modulus {n : ℕ} (hn : 0 < n) (ω k : ℤ) :
    gaussianPeriod n ω (k + n) = gaussianPeriod n ω k :=
  gaussianPeriod_congr_mod_right hn ω (by simp [Int.ModEq])

private theorem gaussianPeriod_mul_omega {n : ℕ} (hn : 0 < n) {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    gaussianPeriod n ω (k * ω) = gaussianPeriod n ω k := by
  have hd_pos : 0 < orderOf (ω : ZMod n) := orderOf_intCast_zmod_pos hn hω
  set d := orderOf (ω : ZMod n) with hd_def
  rw [gaussianPeriod_def, gaussianPeriod_def]
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * (k * ω) : ℤ) : ℂ) / (n : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((ω ^ (j + 1) * k : ℤ) : ℂ) / (n : ℂ)) := by
    intro j
    congr 1
    have : ω ^ j * (k * ω) = ω ^ (j + 1) * k := by ring
    rw [this]
  simp_rw [hterm]
  have hpow_d : ω ^ d ≡ (1 : ℤ) [ZMOD (n : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [hd_def]
  have hlast :
      Complex.exp (2 * Real.pi * Complex.I * ((ω ^ d * k : ℤ) : ℂ) / (n : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((ω ^ 0 * k : ℤ) : ℂ) / (n : ℂ)) := by
    apply exp_two_pi_I_div_congr_mod hn
    simpa using hpow_d.mul_right k
  have hshift :
      ∑ j ∈ Finset.range d,
          Complex.exp (2 * Real.pi * Complex.I * ((ω ^ (j + 1) * k : ℤ) : ℂ) / (n : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * ((ω ^ 0 * k : ℤ) : ℂ) / (n : ℂ)) =
      ∑ j ∈ Finset.range d,
          Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (n : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * ((ω ^ d * k : ℤ) : ℂ) / (n : ℂ)) := by
    rw [← Finset.sum_range_succ,
      Finset.sum_range_succ'
        (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (n : ℂ)))]
  rw [hlast] at hshift
  exact add_right_cancel hshift

/-- Multiplying `k` by any nonnegative power of `ω` preserves `gaussianPeriod n ω k`. -/
theorem gaussianPeriod_mul_pow {n : ℕ} (hn : 0 < n) {ω : ℤ} (hω : IsCoprime ω (n : ℤ))
    (k : ℤ) (j : ℕ) :
    gaussianPeriod n ω (k * ω ^ j) = gaussianPeriod n ω k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, gaussianPeriod_mul_omega hn hω, ih]

/-- Multiplying `k` by any integer power (represented in `ZMod n`) of the unit `u` matching `ω`
preserves `gaussianPeriod n ω k`. -/
theorem gaussianPeriod_mul_zpow_unit {n : ℕ} (hn : 0 < n) {ω : ℤ} {u : (ZMod n)ˣ}
    (hu : (u : ZMod n) = (ω : ZMod n)) (k : ℤ) (j : ℤ) :
    gaussianPeriod n ω (k * (((u ^ j : (ZMod n)ˣ) : ZMod n).val : ℤ)) =
      gaussianPeriod n ω k := by
  have : NeZero n := ⟨hn.ne'⟩
  have hω : IsCoprime ω (n : ℤ) := by
    have hu_unit : IsUnit (ω : ZMod n) := hu ▸ u.isUnit
    have hinv : ∃ a : ZMod n, (ω : ZMod n) * a = 1 := ⟨(u⁻¹ : (ZMod n)ˣ), by simp [← hu]⟩
    rcases hinv with ⟨a, ha⟩
    have hmod : ω * (a.val : ℤ) ≡ 1 [ZMOD (n : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa [ZMod.natCast_zmod_val] using ha
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
    refine ⟨(a.val : ℤ), -t, ?_⟩
    linarith
  have hd_pos : 0 < orderOf u := (isOfFinOrder_of_finite u).orderOf_pos
  have hm : ∃ m : ℕ, u ^ m = u ^ j := by
    refine ⟨(j % (orderOf u : ℤ)).toNat, ?_⟩
    have hnonneg : 0 ≤ j % (orderOf u : ℤ) :=
      Int.emod_nonneg j (Nat.cast_ne_zero.mpr hd_pos.ne')
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_mod_orderOf]
  rcases hm with ⟨m, hm⟩
  have hcast :
      ((k * (((u ^ j : (ZMod n)ˣ) : ZMod n).val : ℤ) : ℤ) : ZMod n) =
        ((k * ω ^ m : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ← hm, Units.val_pow_eq_pow_val, hu]
  rw [gaussianPeriod_congr_zmod_right hn ω hcast]
  exact gaussianPeriod_mul_pow hn hω k m

/-- Complex conjugation maps `gaussianPeriod n ω k` to `gaussianPeriod n ω (-k)`. -/
theorem star_gaussianPeriod (n : ℕ) (ω k : ℤ) :
    starRingEnd ℂ (gaussianPeriod n ω k) = gaussianPeriod n ω (-k) := by
  rw [gaussianPeriod_def, gaussianPeriod_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast, map_pow, Int.cast_neg, Int.cast_mul, Int.cast_pow]
  ring

/-- Multiplying `k` by a positive divisor `c` of `n` rescales the Gaussian period of modulus
`n / c` by the ratio of multiplicative orders $\mathrm{ord}_n(\omega) / \mathrm{ord}_{n/c}(\omega)$.
-/
theorem gaussianPeriod_mul_divisor {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (hcn : c ∣ n)
    {ω : ℤ} (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    gaussianPeriod n ω (c * k) =
      ((orderOf (ω : ZMod n) / orderOf (ω : ZMod (n / c)) : ℕ) : ℂ) *
        gaussianPeriod (n / c) ω k := by
  set m := n / c with hm_def
  have hcm : c * m = n := Nat.mul_div_cancel' hcn
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hcn) hc
  have hmn : m ∣ n := ⟨c, by rw [mul_comm, hcm]⟩
  have hωm : IsCoprime ω (m : ℤ) := isCoprime_intCast_of_dvd hmn hω
  set d := orderOf (ω : ZMod n) with hd_def
  set d' := orderOf (ω : ZMod m) with hd'_def
  have hd'_pos : 0 < d' := orderOf_intCast_zmod_pos hm_pos hωm
  have hd'_dvd : d' ∣ d := orderOf_intCast_zmod_dvd_of_dvd hm_pos hmn hω
  set q := d / d' with hq_def
  have hqd' : d' * q = d := Nat.mul_div_cancel' hd'_dvd
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hterm_eq : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * ((c : ℤ) * k) : ℤ) : ℂ) / (n : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (m : ℂ)) := by
    intro j
    congr 1
    have hn_cast : (n : ℂ) = (c : ℂ) * (m : ℂ) := by exact_mod_cast hcm.symm
    rw [hn_cast]
    push_cast
    field_simp [hc0]
  have hper : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (m : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((ω ^ (j % d') * k : ℤ) : ℂ) / (m : ℂ)) := by
    intro j
    apply exp_two_pi_I_div_congr_mod hm_pos
    apply Int.ModEq.mul_right k
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact (pow_mod_orderOf (ω : ZMod m) j).symm
  rw [gaussianPeriod_def, gaussianPeriod_def]
  simp_rw [hterm_eq]
  change ∑ j ∈ Finset.range d,
      Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (m : ℂ)) =
    (q : ℂ) * ∑ j ∈ Finset.range d',
      Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (m : ℂ))
  have hsum_block : ∀ a : ℕ,
      ∑ j ∈ Finset.range (d' * a),
          Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (m : ℂ)) =
        (a : ℂ) * ∑ j ∈ Finset.range d',
          Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (m : ℂ)) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hshift :
          ∑ x ∈ Finset.range d',
              Complex.exp
                (2 * Real.pi * Complex.I * ((ω ^ (d' * a + x) * k : ℤ) : ℂ) / (m : ℂ)) =
            ∑ x ∈ Finset.range d',
              Complex.exp (2 * Real.pi * Complex.I * ((ω ^ x * k : ℤ) : ℂ) / (m : ℂ)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hper (d' * a + x), Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
      rw [hshift, Nat.cast_succ, add_mul, one_mul]
  rw [← hqd', hsum_block q]

/-- Every Gaussian period `gaussianPeriod n ω k` equals a positive integer multiple of the primitive
Gaussian period of modulus `n / gcd(n, |k|)` and index `k / gcd(n, |k|)`. -/
theorem gaussianPeriod_eq_mul_div_gcd {n : ℕ} (hn : 0 < n) {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    gaussianPeriod n ω k =
      ((orderOf (ω : ZMod n) / orderOf (ω : ZMod (n / Nat.gcd n k.natAbs)) : ℕ) : ℂ) *
        gaussianPeriod (n / Nat.gcd n k.natAbs) ω (k / (Nat.gcd n k.natAbs : ℤ)) := by
  set g := Nat.gcd n k.natAbs with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k.natAbs hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n k.natAbs
  have hgk_nat : g ∣ k.natAbs := Nat.gcd_dvd_right n k.natAbs
  have hgk : (g : ℤ) ∣ k := Int.natCast_dvd.mpr hgk_nat
  have hk_eq : (g : ℤ) * (k / (g : ℤ)) = k := Int.mul_ediv_cancel' hgk
  conv_lhs => rw [← hk_eq]
  exact gaussianPeriod_mul_divisor hn hg_pos hgn hω (k / (g : ℤ))

/-- The rescaling factor $\mathrm{ord}_n(\omega) / \mathrm{ord}_{n / \gcd(n, |k|)}(\omega)$ is
strictly positive whenever `0 < n` and `ω` is coprime to `n`. -/
theorem orderOf_div_orderOf_div_gcd_pos {n : ℕ} (hn : 0 < n) {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    0 < orderOf (ω : ZMod n) / orderOf (ω : ZMod (n / Nat.gcd n k.natAbs)) := by
  set g := Nat.gcd n k.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k.natAbs hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n k.natAbs
  have hm_pos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn hgn) hg_pos
  have hmn : n / g ∣ n := Nat.div_dvd_of_dvd hgn
  have hd_pos : 0 < orderOf (ω : ZMod n) := orderOf_intCast_zmod_pos hn hω
  have hdvd : orderOf (ω : ZMod (n / g)) ∣ orderOf (ω : ZMod n) :=
    orderOf_intCast_zmod_dvd_of_dvd hm_pos hmn hω
  exact Nat.div_pos (Nat.le_of_dvd hd_pos hdvd)
    (orderOf_intCast_zmod_pos hm_pos (isCoprime_intCast_of_dvd hmn hω))

/-- Dividing `k` and `n` by `gcd(n, |k|)` yields coprime integers (for `0 < n`). -/
theorem isCoprime_div_gcd {n : ℕ} (hn : 0 < n) (k : ℤ) :
    IsCoprime (k / (Nat.gcd n k.natAbs : ℤ)) ((n / Nat.gcd n k.natAbs : ℕ) : ℤ) := by
  set g := Nat.gcd n k.natAbs with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k.natAbs hn
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  have hnatAbs : (k / (g : ℤ)).natAbs = k.natAbs / g := by
    have hgk : (g : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.gcd_dvd_right n k.natAbs)
    have hmul : g * (k / (g : ℤ)).natAbs = k.natAbs := by
      have h1 : ((g : ℤ) * (k / (g : ℤ))).natAbs = k.natAbs := by
        rw [Int.mul_ediv_cancel' hgk]
      simpa [Int.natAbs_mul] using h1
    exact Nat.eq_div_of_mul_eq_right hg_pos.ne' hmul
  rw [hnatAbs, Nat.coprime_comm]
  exact Nat.coprime_div_gcd_div_gcd hg_pos

/-! ### Gaussian period plot sets -/

/-- The Gaussian period plot set $\mathsf{G}(n, \omega) = \{\eta_{n, \omega, k} : k = 1, \dots, n\}
\subset \mathbb{C}$. -/
def gaussianPeriodSet (n : ℕ) (ω : ℤ) : Set ℂ :=
  {z | ∃ k ∈ Finset.Icc (1 : ℕ) n, z = gaussianPeriod n ω (k : ℤ)}

/-- Definitional unfolding of `Complex.gaussianPeriodSet`. -/
theorem gaussianPeriodSet_def (n : ℕ) (ω : ℤ) :
    gaussianPeriodSet n ω =
      {z | ∃ k ∈ Finset.Icc (1 : ℕ) n, z = gaussianPeriod n ω (k : ℤ)} := by
  rfl

@[simp, grind =]
theorem mem_gaussianPeriodSet_iff (n : ℕ) (ω : ℤ) (z : ℂ) :
    z ∈ gaussianPeriodSet n ω ↔ ∃ k ∈ Finset.Icc (1 : ℕ) n, z = gaussianPeriod n ω (k : ℤ) := by
  rfl

/-- Every Gaussian period `gaussianPeriod n ω k` belongs to `gaussianPeriodSet n ω` (for `0 < n`).
-/
theorem gaussianPeriod_mem_gaussianPeriodSet {n : ℕ} (hn : 0 < n) (ω k : ℤ) :
    gaussianPeriod n ω k ∈ gaussianPeriodSet n ω := by
  rw [mem_gaussianPeriodSet_iff]
  have hn_ne : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set r := (k % (n : ℤ)).toNat with hr_def
  have hr_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn_ne
  have hr_lt : r < n := by
    have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hn)
    omega
  have hr_mod : (r : ℤ) ≡ k [ZMOD (n : ℤ)] := by
    rw [hr_def, Int.toNat_of_nonneg hr_nonneg]
    exact Int.mod_modEq k (n : ℤ)
  by_cases hr0 : r = 0
  · refine ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, ?_⟩
    apply gaussianPeriod_congr_mod_right hn ω
    have h0 : k ≡ 0 [ZMOD (n : ℤ)] := by
      simpa [hr0] using hr_mod.symm
    exact h0.trans (by simp [Int.ModEq])
  · refine ⟨r, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, hr_lt.le⟩, ?_⟩
    exact gaussianPeriod_congr_mod_right hn ω hr_mod.symm

/-- For `0 < n`, `gaussianPeriodSet n ω` coincides with the full range of `gaussianPeriod n ω` over
all integers `k : ℤ`. -/
theorem gaussianPeriodSet_eq_range_int {n : ℕ} (hn : 0 < n) (ω : ℤ) :
    gaussianPeriodSet n ω = Set.range (fun k : ℤ ↦ gaussianPeriod n ω k) := by
  ext z
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨(k : ℤ), rfl⟩
  · rintro ⟨k, rfl⟩
    exact gaussianPeriod_mem_gaussianPeriodSet hn ω k

/-- For `0 < n`, `gaussianPeriodSet n ω` equals the image of `Finset.range n` under
`k ↦ gaussianPeriod n ω k`. -/
theorem gaussianPeriodSet_eq_image_range {n : ℕ} (hn : 0 < n) (ω : ℤ) :
    gaussianPeriodSet n ω =
      (fun k : ℕ ↦ gaussianPeriod n ω (k : ℤ)) '' (Finset.range n : Set ℕ) := by
  ext z
  rw [gaussianPeriodSet_eq_range_int hn ω]
  constructor
  · rintro ⟨k, rfl⟩
    have hn_ne : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine ⟨(k % (n : ℤ)).toNat, ?_, ?_⟩
    · simp only [Finset.coe_range, Set.mem_Iio]
      have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hn)
      have hnonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn_ne
      omega
    · apply gaussianPeriod_congr_mod_right hn ω
      rw [Int.toNat_of_nonneg (Int.emod_nonneg k hn_ne)]
      exact Int.mod_modEq k (n : ℤ)
  · rintro ⟨k, -, rfl⟩
    exact ⟨(k : ℤ), rfl⟩

/-- `gaussianPeriodSet n ω` is nonempty whenever `0 < n`. -/
theorem gaussianPeriodSet_nonempty {n : ℕ} (hn : 0 < n) (ω : ℤ) :
    (gaussianPeriodSet n ω).Nonempty :=
  ⟨gaussianPeriod n ω 0, gaussianPeriod_mem_gaussianPeriodSet hn ω 0⟩

/-- `gaussianPeriodSet n ω` is always finite. -/
theorem gaussianPeriodSet_finite (n : ℕ) (ω : ℤ) :
    (gaussianPeriodSet n ω).Finite := by
  have heq :
      gaussianPeriodSet n ω =
        (fun k : ℕ ↦ gaussianPeriod n ω (k : ℤ)) '' (Finset.Icc (1 : ℕ) n : Set ℕ) := by
    ext z
    simp [gaussianPeriodSet_def, eq_comm]
  rw [heq]
  exact (Finset.finite_toSet (Finset.Icc (1 : ℕ) n)).image _

/-- `gaussianPeriodSet n ω` is compact in `ℂ`. -/
theorem isCompact_gaussianPeriodSet (n : ℕ) (ω : ℤ) :
    IsCompact (gaussianPeriodSet n ω) :=
  (gaussianPeriodSet_finite n ω).isCompact

/-- `gaussianPeriodSet n ω` is bounded in `ℂ`. -/
theorem isBounded_gaussianPeriodSet (n : ℕ) (ω : ℤ) :
    Bornology.IsBounded (gaussianPeriodSet n ω) :=
  (isCompact_gaussianPeriodSet n ω).isBounded

/-- For any positive divisor `c ∣ n`, `gaussianPeriodSet n ω` contains a copy of
`gaussianPeriodSet (n / c) ω` rescaled by $\mathrm{ord}_n(\omega) / \mathrm{ord}_{n/c}(\omega)$. -/
theorem smul_gaussianPeriodSet_subset {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (hcn : c ∣ n)
    {ω : ℤ} (hω : IsCoprime ω (n : ℤ)) :
    (fun z : ℂ ↦ ((orderOf (ω : ZMod n) / orderOf (ω : ZMod (n / c)) : ℕ) : ℂ) * z) ''
        gaussianPeriodSet (n / c) ω ⊆ gaussianPeriodSet n ω := by
  rintro _ ⟨z, ⟨k, -, rfl⟩, rfl⟩
  dsimp only
  rw [← gaussianPeriod_mul_divisor hn hc hcn hω (k : ℤ)]
  exact gaussianPeriod_mem_gaussianPeriodSet hn ω ((c : ℤ) * (k : ℤ))

/-- For any integer `k`, `gaussianPeriodSet n ω` contains a rescaled copy of
`gaussianPeriodSet (n / gcd(n, |k|)) ω`. -/
theorem smul_gaussianPeriodSet_div_gcd_subset {n : ℕ} (hn : 0 < n) {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    (fun z : ℂ ↦
        ((orderOf (ω : ZMod n) / orderOf (ω : ZMod (n / Nat.gcd n k.natAbs)) : ℕ) : ℂ) * z) ''
        gaussianPeriodSet (n / Nat.gcd n k.natAbs) ω ⊆ gaussianPeriodSet n ω :=
  smul_gaussianPeriodSet_subset hn (Nat.gcd_pos_of_pos_left k.natAbs hn)
    (Nat.gcd_dvd_left n k.natAbs) hω

/-! ### Coloring scheme -/

/-- The modular color class $\{\eta_{n, \omega, k} : k \equiv j \pmod{c}\} \subset \mathbb{C}$
for a coloring parameter `c` and residue `j`. -/
def gaussianPeriodColorClass (n : ℕ) (ω : ℤ) (c : ℕ) (j : ℤ) : Set ℂ :=
  {z | ∃ k : ℤ, k ≡ j [ZMOD (c : ℤ)] ∧ z = gaussianPeriod n ω k}

/-- Definitional unfolding of `Complex.gaussianPeriodColorClass`. -/
theorem gaussianPeriodColorClass_def (n : ℕ) (ω : ℤ) (c : ℕ) (j : ℤ) :
    gaussianPeriodColorClass n ω c j =
      {z | ∃ k : ℤ, k ≡ j [ZMOD (c : ℤ)] ∧ z = gaussianPeriod n ω k} := by
  rfl

@[simp, grind =]
theorem mem_gaussianPeriodColorClass_iff (n : ℕ) (ω : ℤ) (c : ℕ) (j : ℤ) (z : ℂ) :
    z ∈ gaussianPeriodColorClass n ω c j ↔
      ∃ k : ℤ, k ≡ j [ZMOD (c : ℤ)] ∧ z = gaussianPeriod n ω k := by
  rfl

/-- Color classes depend on `j` only modulo `c`. -/
theorem gaussianPeriodColorClass_congr_mod {n c : ℕ} (ω : ℤ) {j₁ j₂ : ℤ}
    (hj : j₁ ≡ j₂ [ZMOD (c : ℤ)]) :
    gaussianPeriodColorClass n ω c j₁ = gaussianPeriodColorClass n ω c j₂ := by
  ext z
  simp only [mem_gaussianPeriodColorClass_iff]
  exact ⟨fun ⟨k, hk, hz⟩ ↦ ⟨k, hk.trans hj, hz⟩, fun ⟨k, hk, hz⟩ ↦ ⟨k, hk.trans hj.symm, hz⟩⟩

/-- Every color class is contained in `gaussianPeriodSet n ω` (for `0 < n`). -/
theorem gaussianPeriodColorClass_subset_gaussianPeriodSet {n : ℕ} (hn : 0 < n) (ω : ℤ)
    (c : ℕ) (j : ℤ) :
    gaussianPeriodColorClass n ω c j ⊆ gaussianPeriodSet n ω := by
  rintro z ⟨k, -, rfl⟩
  exact gaussianPeriod_mem_gaussianPeriodSet hn ω k

/-- When `c ∣ n` with `0 < c` and `0 < n`, the color class `gaussianPeriodColorClass n ω c j`
can be indexed by `k ∈ Finset.Icc 1 n`. -/
theorem gaussianPeriodColorClass_eq_Icc {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (hcn : c ∣ n)
    (ω j : ℤ) :
    gaussianPeriodColorClass n ω c j =
      {z | ∃ k ∈ Finset.Icc (1 : ℕ) n,
        (k : ℤ) ≡ j [ZMOD (c : ℤ)] ∧ z = gaussianPeriod n ω (k : ℤ)} := by
  ext z
  constructor
  · rintro ⟨k, hkj, rfl⟩
    have hn_ne : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hc (Nat.le_of_dvd hn hcn)).ne'
    set r := (k % (n : ℤ)).toNat with hr_def
    have hr_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn_ne
    have hr_lt : r < n := by
      have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hn)
      omega
    have hr_mod_n : (r : ℤ) ≡ k [ZMOD (n : ℤ)] := by
      rw [hr_def, Int.toNat_of_nonneg hr_nonneg]
      exact Int.mod_modEq k (n : ℤ)
    have hcn_int : (c : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hcn
    by_cases hr0 : r = 0
    · refine ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, ?_, ?_⟩
      · have hnk : (n : ℤ) ≡ k [ZMOD (n : ℤ)] := by
          have h0 : (0 : ℤ) ≡ k [ZMOD (n : ℤ)] := by simpa [hr0] using hr_mod_n
          exact (by simp [Int.ModEq] : (n : ℤ) ≡ 0 [ZMOD (n : ℤ)]).trans h0
        exact (hnk.of_dvd hcn_int).trans hkj
      · apply gaussianPeriod_congr_mod_right hn ω
        have h0 : k ≡ 0 [ZMOD (n : ℤ)] := by simpa [hr0] using hr_mod_n.symm
        exact h0.trans (by simp [Int.ModEq])
    · refine ⟨r, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, hr_lt.le⟩, ?_, ?_⟩
      · exact (hr_mod_n.of_dvd hcn_int).trans hkj
      · exact gaussianPeriod_congr_mod_right hn ω hr_mod_n.symm
  · rintro ⟨k, -, hkj, rfl⟩
    exact ⟨(k : ℤ), hkj, rfl⟩

/-- The rescaled sub-plot of `gaussianPeriodSet (n / c) ω` lies inside the single color class
`gaussianPeriodColorClass n ω c c`. -/
theorem smul_gaussianPeriodSet_subset_colorClass {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (hcn : c ∣ n)
    {ω : ℤ} (hω : IsCoprime ω (n : ℤ)) :
    (fun z : ℂ ↦ ((orderOf (ω : ZMod n) / orderOf (ω : ZMod (n / c)) : ℕ) : ℂ) * z) ''
        gaussianPeriodSet (n / c) ω ⊆ gaussianPeriodColorClass n ω c (c : ℤ) := by
  rintro _ ⟨z, ⟨k, -, rfl⟩, rfl⟩
  dsimp only
  rw [← gaussianPeriod_mul_divisor hn hc hcn hω (k : ℤ)]
  refine ⟨(c : ℤ) * (k : ℤ), ?_, rfl⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨1 - (k : ℤ), by ring⟩

/-- A coloring `κ : ℂ → α` is compatible with the modular coloring scheme of parameter `c` if
it is constant on each color class `gaussianPeriodColorClass n ω c j` for `j ∈ {1, ..., c}`. -/
def IsColoringCompatible (n : ℕ) (ω : ℤ) (c : ℕ) {α : Type*} (κ : ℂ → α) : Prop :=
  ∀ j ∈ Finset.Icc (1 : ℕ) c,
    ∀ z ∈ gaussianPeriodColorClass n ω c (j : ℤ),
      ∀ w ∈ gaussianPeriodColorClass n ω c (j : ℤ), κ z = κ w

/-- Definitional unfolding of `Complex.IsColoringCompatible`. -/
theorem isColoringCompatible_def (n : ℕ) (ω : ℤ) (c : ℕ) {α : Type*} (κ : ℂ → α) :
    IsColoringCompatible n ω c κ ↔
      ∀ j ∈ Finset.Icc (1 : ℕ) c,
        ∀ z ∈ gaussianPeriodColorClass n ω c (j : ℤ),
          ∀ w ∈ gaussianPeriodColorClass n ω c (j : ℤ), κ z = κ w := by
  rfl

/-- For `0 < c`, `IsColoringCompatible n ω c κ` holds if and only if `κ` assigns the same color
to `gaussianPeriod n ω k₁` and `gaussianPeriod n ω k₂` whenever `k₁ ≡ k₂ [ZMOD c]`. -/
theorem isColoringCompatible_iff {n c : ℕ} (hc : 0 < c) (ω : ℤ) {α : Type*} (κ : ℂ → α) :
    IsColoringCompatible n ω c κ ↔
      ∀ k₁ k₂ : ℤ, k₁ ≡ k₂ [ZMOD (c : ℤ)] →
        κ (gaussianPeriod n ω k₁) = κ (gaussianPeriod n ω k₂) := by
  constructor
  · intro h k₁ k₂ hk
    have hc_ne : (c : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    set r := (k₂ % (c : ℤ)).toNat with hr_def
    have hr_nonneg : 0 ≤ k₂ % (c : ℤ) := Int.emod_nonneg k₂ hc_ne
    have hr_lt : r < c := by
      have hlt : k₂ % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos k₂ (Nat.cast_pos.mpr hc)
      omega
    have hr_mod : (r : ℤ) ≡ k₂ [ZMOD (c : ℤ)] := by
      rw [hr_def, Int.toNat_of_nonneg hr_nonneg]
      exact Int.mod_modEq k₂ (c : ℤ)
    by_cases hr0 : r = 0
    · have hk2c : k₂ ≡ (c : ℤ) [ZMOD (c : ℤ)] := by
        have h0 : k₂ ≡ 0 [ZMOD (c : ℤ)] := by simpa [hr0] using hr_mod.symm
        exact h0.trans (by simp [Int.ModEq])
      exact h c (Finset.mem_Icc.mpr ⟨hc, le_rfl⟩)
        (gaussianPeriod n ω k₁) ⟨k₁, hk.trans hk2c, rfl⟩
        (gaussianPeriod n ω k₂) ⟨k₂, hk2c, rfl⟩
    · exact h r (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, hr_lt.le⟩)
        (gaussianPeriod n ω k₁) ⟨k₁, hk.trans hr_mod.symm, rfl⟩
        (gaussianPeriod n ω k₂) ⟨k₂, hr_mod.symm, rfl⟩
  · intro h j _ z ⟨k₁, hk₁, hz⟩ w ⟨k₂, hk₂, hw⟩
    rw [hz, hw]
    exact h k₁ k₂ (hk₁.trans hk₂.symm)

/-- The equivalence relation on `ℂ` generated by co-membership in a color class
`gaussianPeriodColorClass n ω c j`. -/
def colorEquiv (n : ℕ) (ω : ℤ) (c : ℕ) : ℂ → ℂ → Prop :=
  Relation.EqvGen
    (fun z w ↦ ∃ j : ℤ, z ∈ gaussianPeriodColorClass n ω c j ∧ w ∈ gaussianPeriodColorClass n ω c j)

/-- Definitional unfolding of `Complex.colorEquiv`. -/
theorem colorEquiv_def (n : ℕ) (ω : ℤ) (c : ℕ) (z w : ℂ) :
    colorEquiv n ω c z w ↔
      Relation.EqvGen
        (fun z w ↦
          ∃ j : ℤ, z ∈ gaussianPeriodColorClass n ω c j ∧ w ∈ gaussianPeriodColorClass n ω c j)
        z w := by
  rfl

/-- For `0 < c`, `κ : ℂ → α` is compatible with the modular coloring scheme if and only if it is
invariant under the equivalence relation `colorEquiv n ω c`. -/
theorem isColoringCompatible_iff_colorEquiv {n c : ℕ} (hc : 0 < c) (ω : ℤ) {α : Type*}
    (κ : ℂ → α) :
    IsColoringCompatible n ω c κ ↔ ∀ z w : ℂ, colorEquiv n ω c z w → κ z = κ w := by
  rw [isColoringCompatible_iff hc ω κ]
  constructor
  · intro h z w hzw
    induction hzw with
    | rel x y hxy =>
      rcases hxy with ⟨j, ⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, rfl⟩⟩
      exact h k₁ k₂ (hk₁.trans hk₂.symm)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h k₁ k₂ hk
    apply h
    exact Relation.EqvGen.rel _ _ ⟨k₂, ⟨k₁, hk, rfl⟩, ⟨k₂, Int.ModEq.refl k₂, rfl⟩⟩

/-! ### Chinese Remainder Theorem factorization -/

/-- If `n₁` and `n₂` are coprime positive integers, `ω` is coprime to `n₁ * n₂`, and the
multiplicative orders of `ω` modulo `n₁` and `n₂` are coprime, then the multiplicative order of
`ω` modulo `n₁ * n₂` is the product of the two orders. -/
theorem orderOf_intCast_zmod_mul_of_coprime {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hcop : n₁.Coprime n₂) {ω : ℤ} (hω : IsCoprime ω ((n₁ * n₂ : ℕ) : ℤ))
    (hord : (orderOf (ω : ZMod n₁)).Coprime (orderOf (ω : ZMod n₂))) :
    orderOf (ω : ZMod (n₁ * n₂)) = orderOf (ω : ZMod n₁) * orderOf (ω : ZMod n₂) := by
  have hd₁ : orderOf (ω : ZMod n₁) ∣ orderOf (ω : ZMod (n₁ * n₂)) :=
    orderOf_intCast_zmod_dvd_of_dvd hn₁ (dvd_mul_right n₁ n₂) hω
  have hd₂ : orderOf (ω : ZMod n₂) ∣ orderOf (ω : ZMod (n₁ * n₂)) :=
    orderOf_intCast_zmod_dvd_of_dvd hn₂ (dvd_mul_left n₂ n₁) hω
  have hmul_dvd : orderOf (ω : ZMod n₁) * orderOf (ω : ZMod n₂) ∣ orderOf (ω : ZMod (n₁ * n₂)) :=
    hord.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hdvd_mul : orderOf (ω : ZMod (n₁ * n₂)) ∣ orderOf (ω : ZMod n₁) * orderOf (ω : ZMod n₂) := by
    apply orderOf_dvd_of_pow_eq_one
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_pow, map_one, map_intCast, Prod.ext_iff]
    constructor
    · change ((ω : ZMod n₁) ^ (orderOf (ω : ZMod n₁) * orderOf (ω : ZMod n₂))) = 1
      rw [pow_mul, pow_orderOf_eq_one, one_pow]
    · change ((ω : ZMod n₂) ^ (orderOf (ω : ZMod n₁) * orderOf (ω : ZMod n₂))) = 1
      rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  exact Nat.dvd_antisymm hdvd_mul hmul_dvd

/-- Chinese Remainder Theorem factorization of a Gaussian period for coprime moduli with coprime
multiplicative orders of `ω`. -/
theorem gaussianPeriod_mul_of_coprime {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hcop : n₁.Coprime n₂) {ω : ℤ} (hω : IsCoprime ω ((n₁ * n₂ : ℕ) : ℤ))
    (hord : (orderOf (ω : ZMod n₁)).Coprime (orderOf (ω : ZMod n₂)))
    {b₁ b₂ : ℤ} (hb₁ : (n₂ : ℤ) * b₁ ≡ 1 [ZMOD (n₁ : ℤ)])
    (hb₂ : (n₁ : ℤ) * b₂ ≡ 1 [ZMOD (n₂ : ℤ)]) (k : ℤ) :
    gaussianPeriod (n₁ * n₂) ω k =
      gaussianPeriod n₁ ω (k * b₁) * gaussianPeriod n₂ ω (k * b₂) := by
  have hn₁₂ : 0 < n₁ * n₂ := Nat.mul_pos hn₁ hn₂
  set d₁ := orderOf (ω : ZMod n₁) with hd₁_def
  set d₂ := orderOf (ω : ZMod n₂) with hd₂_def
  have hd₁_pos : 0 < d₁ :=
    orderOf_intCast_zmod_pos hn₁ (isCoprime_intCast_of_dvd (dvd_mul_right n₁ n₂) hω)
  have hd₂_pos : 0 < d₂ :=
    orderOf_intCast_zmod_pos hn₂ (isCoprime_intCast_of_dvd (dvd_mul_left n₂ n₁) hω)
  have hd₁₂ : orderOf (ω : ZMod (n₁ * n₂)) = d₁ * d₂ :=
    orderOf_intCast_zmod_mul_of_coprime hn₁ hn₂ hcop hω hord
  have hn₁_ne : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  have hn₂_ne : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
  have hbez : (n₂ : ℤ) * b₁ + (n₁ : ℤ) * b₂ ≡ 1 [ZMOD ((n₁ * n₂ : ℕ) : ℤ)] := by
    have h1 : (n₂ : ℤ) * b₁ + (n₁ : ℤ) * b₂ ≡ 1 [ZMOD (n₁ : ℤ)] := by
      have hmul : (n₁ : ℤ) * b₂ ≡ 0 [ZMOD (n₁ : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa using hb₁.add hmul
    have h2 : (n₂ : ℤ) * b₁ + (n₁ : ℤ) * b₂ ≡ 1 [ZMOD (n₂ : ℤ)] := by
      have hmul : (n₂ : ℤ) * b₁ ≡ 0 [ZMOD (n₂ : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa using hmul.add hb₂
    have hcop_int : IsCoprime (n₁ : ℤ) (n₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    rw [Int.modEq_iff_dvd] at h1 h2 ⊢
    rw [Nat.cast_mul]
    exact hcop_int.mul_dvd h1 h2
  have hexp_split : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / ((n₁ * n₂ : ℕ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * (k * b₁) : ℤ) : ℂ) / (n₁ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * (k * b₂) : ℤ) : ℂ) / (n₂ : ℂ)) := by
    intro j
    have hmod : ω ^ j * k ≡ ω ^ j * k * ((n₂ : ℤ) * b₁ + (n₁ : ℤ) * b₂)
        [ZMOD ((n₁ * n₂ : ℕ) : ℤ)] := by
      simpa using (Int.ModEq.refl (ω ^ j * k)).mul hbez.symm
    rw [exp_two_pi_I_div_congr_mod hn₁₂ hmod, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hn₁_ne, hn₂_ne]
  rw [gaussianPeriod_def, gaussianPeriod_def, gaussianPeriod_def, hd₁₂]
  simp_rw [hexp_split]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ (Nat.chineseRemainder hord p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_range.mpr
      (Nat.chineseRemainder_lt_mul hord p.1 p.2 hd₁_pos.ne' hd₂_pos.ne')
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have h1 : p₁.1 ≡ p₂.1 [MOD d₁] := by
      have ha := (Nat.chineseRemainder hord p₁.1 p₁.2).2.1
      have hb := (Nat.chineseRemainder hord p₂.1 p₂.2).2.1
      rw [heq] at ha
      exact ha.symm.trans hb
    have h2 : p₁.2 ≡ p₂.2 [MOD d₂] := by
      have ha := (Nat.chineseRemainder hord p₁.1 p₁.2).2.2
      have hb := (Nat.chineseRemainder hord p₂.1 p₂.2).2.2
      rw [heq] at ha
      exact ha.symm.trans hb
    exact Prod.ext (h1.eq_of_lt_of_lt hp₁.1 hp₂.1) (h2.eq_of_lt_of_lt hp₁.2 hp₂.2)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨(j % d₁, j % d₂), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.mod_lt j hd₁_pos, Nat.mod_lt j hd₂_pos⟩
    · set c := (Nat.chineseRemainder hord (j % d₁) (j % d₂) : ℕ)
      have hc_lt : c < d₁ * d₂ :=
        Nat.chineseRemainder_lt_mul hord (j % d₁) (j % d₂) hd₁_pos.ne' hd₂_pos.ne'
      have hmod1 : c ≡ j [MOD d₁] :=
        (Nat.chineseRemainder hord (j % d₁) (j % d₂)).2.1.trans (Nat.mod_modEq j d₁)
      have hmod2 : c ≡ j [MOD d₂] :=
        (Nat.chineseRemainder hord (j % d₁) (j % d₂)).2.2.trans (Nat.mod_modEq j d₂)
      have hmod12 : c ≡ j [MOD d₁ * d₂] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hord).mp ⟨hmod1, hmod2⟩
      exact hmod12.eq_of_lt_of_lt hc_lt hj
  · intro p _
    set c := (Nat.chineseRemainder hord p.1 p.2 : ℕ)
    have hpow1 : ω ^ p.1 ≡ ω ^ c [ZMOD (n₁ : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      have hmod : c ≡ p.1 [MOD orderOf (ω : ZMod n₁)] :=
        (Nat.chineseRemainder hord p.1 p.2).2.1
      rw [← pow_mod_orderOf (ω : ZMod n₁) p.1, ← pow_mod_orderOf (ω : ZMod n₁) c, hmod.symm]
    have hpow2 : ω ^ p.2 ≡ ω ^ c [ZMOD (n₂ : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      have hmod : c ≡ p.2 [MOD orderOf (ω : ZMod n₂)] :=
        (Nat.chineseRemainder hord p.1 p.2).2.2
      rw [← pow_mod_orderOf (ω : ZMod n₂) p.2, ← pow_mod_orderOf (ω : ZMod n₂) c, hmod.symm]
    rw [exp_two_pi_I_div_congr_mod hn₁ (hpow1.mul_right (k * b₁)),
      exp_two_pi_I_div_congr_mod hn₂ (hpow2.mul_right (k * b₂))]

/-- Under the Chinese Remainder Theorem hypotheses, the plot set `gaussianPeriodSet (n₁ * n₂) ω`
is the pointwise product of `gaussianPeriodSet n₁ ω` and `gaussianPeriodSet n₂ ω`. -/
theorem gaussianPeriodSet_mul_of_coprime {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hcop : n₁.Coprime n₂) {ω : ℤ} (hω : IsCoprime ω ((n₁ * n₂ : ℕ) : ℤ))
    (hord : (orderOf (ω : ZMod n₁)).Coprime (orderOf (ω : ZMod n₂))) :
    gaussianPeriodSet (n₁ * n₂) ω =
      Set.image2 (· * ·) (gaussianPeriodSet n₁ ω) (gaussianPeriodSet n₂ ω) := by
  have hn₁₂ : 0 < n₁ * n₂ := Nat.mul_pos hn₁ hn₂
  obtain ⟨b₂, b₁, hbez⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hb₁ : (n₂ : ℤ) * b₁ ≡ 1 [ZMOD (n₁ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨b₂, by linarith⟩
  have hb₂ : (n₁ : ℤ) * b₂ ≡ 1 [ZMOD (n₂ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨b₁, by linarith⟩
  ext z
  rw [gaussianPeriodSet_eq_range_int hn₁₂ ω]
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    rw [gaussianPeriod_mul_of_coprime hn₁ hn₂ hcop hω hord hb₁ hb₂ k]
    exact Set.mem_image2_of_mem
      (gaussianPeriod_mem_gaussianPeriodSet hn₁ ω (k * b₁))
      (gaussianPeriod_mem_gaussianPeriodSet hn₂ ω (k * b₂))
  · rintro ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rw [gaussianPeriodSet_eq_range_int hn₁ ω] at hz₁
    rw [gaussianPeriodSet_eq_range_int hn₂ ω] at hz₂
    rcases hz₁ with ⟨k₁, rfl⟩
    rcases hz₂ with ⟨k₂, rfl⟩
    refine ⟨(n₂ : ℤ) * k₁ + (n₁ : ℤ) * k₂, ?_⟩
    dsimp only
    rw [gaussianPeriod_mul_of_coprime hn₁ hn₂ hcop hω hord hb₁ hb₂ ((n₂ : ℤ) * k₁ + (n₁ : ℤ) * k₂)]
    have hmod₁ : ((n₂ : ℤ) * k₁ + (n₁ : ℤ) * k₂) * b₁ ≡ k₁ [ZMOD (n₁ : ℤ)] := by
      have h1 : (n₂ : ℤ) * k₁ * b₁ ≡ k₁ [ZMOD (n₁ : ℤ)] := by
        have := hb₁.mul_left k₁
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      have h2 : (n₁ : ℤ) * k₂ * b₁ ≡ 0 [ZMOD (n₁ : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr ⟨k₂ * b₁, by ring⟩
      simpa [add_mul] using h1.add h2
    have hmod₂ : ((n₂ : ℤ) * k₁ + (n₁ : ℤ) * k₂) * b₂ ≡ k₂ [ZMOD (n₂ : ℤ)] := by
      have h1 : (n₂ : ℤ) * k₁ * b₂ ≡ 0 [ZMOD (n₂ : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr ⟨k₁ * b₂, by ring⟩
      have h2 : (n₁ : ℤ) * k₂ * b₂ ≡ k₂ [ZMOD (n₂ : ℤ)] := by
        have := hb₂.mul_left k₂
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      simpa [add_mul] using h1.add h2
    rw [gaussianPeriod_congr_mod_right hn₁ ω hmod₁, gaussianPeriod_congr_mod_right hn₂ ω hmod₂]

end Complex

end Papers.arxiv_2012_10015
