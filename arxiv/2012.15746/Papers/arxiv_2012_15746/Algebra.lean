module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Kalpa Madhawa, "Octonionic Quadratic
   Equations", arXiv:2012.15746 (v1), https://arxiv.org/abs/2012.15746. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.NatPowAssoc
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Analysis.CayleyDickson.Quaternion

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Quaternions and Division Octonions

This module develops the foundational algebraic and norm identities for the real quaternions
`ℍ[ℝ]` and the real division octonions `TauCeti.DivisionOctonionReal` needed to solve monic left
octonionic quadratic equations and characterize the left spectrum of `2 × 2` octonionic matrices.

## Main definitions

* `Papers.arxiv_2012_15746.quatI`, `Papers.arxiv_2012_15746.quatJ`,
  `Papers.arxiv_2012_15746.quatK`: the three standard imaginary units of `ℍ[ℝ]`.
* `Papers.arxiv_2012_15746.octOfReal`: the canonical real embedding
  `ℝ → TauCeti.DivisionOctonionReal`.
* `Papers.arxiv_2012_15746.octRe` and `Papers.arxiv_2012_15746.octIm`: the real part and
  seven-dimensional imaginary part of a real division octonion.
* `Papers.arxiv_2012_15746.octI`, `Papers.arxiv_2012_15746.octJ`,
  `Papers.arxiv_2012_15746.octK`, `Papers.arxiv_2012_15746.octL`,
  `Papers.arxiv_2012_15746.octIL`, `Papers.arxiv_2012_15746.octJL`,
  `Papers.arxiv_2012_15746.octKL`: the seven standard imaginary units of
  `TauCeti.DivisionOctonionReal`.

## Main results

* Cyclic multiplication table for `quatI`, `quatJ`, `quatK`, complex-pair decomposition
  (`quat_eq_complex_pair`), inverse formula (`quat_inv_eq`), Euler's four-squares identity
  (`euler_four_squares`), unit imaginary quaternion square (`quat_unit_imag_mul_self`),
  quaternion exponential formula (`quat_exp_unit_imag`), and quaternion polar form
  (`quat_polar_form`).
* Algebraic laws for `octOfReal`, `octRe`, and `octIm`, including `octRe_eq_half_add_star`,
  `octIm_eq_half_sub_star`, `octRe_add_octIm`, `octIm_mem_imaginary`,
  `exists_octOfReal_iff_octIm_eq_zero`, and `octIm_mul_self`.
* Basis expansions (`oct_eq_basis_sum`, `octIm_eq_basis_sum`), eight-coordinate norm-square
  identities (`normSq_oct_eq_sum_sq`, `normSq_octIm_eq_sum_sq`), and the complete 49-entry Fano
  plane multiplication table.
* Octonionic inverse formula (`oct_inv_eq`), Degen's eight-squares identity
  (`degen_eight_squares`), non-associativity witness (`oct_nonassoc_witness`), power-associativity
  (`oct_pow_two`, `oct_pow_three`), rank-two identity (`oct_rank_two`), quadratic depression
  (`oct_depress_quadratic`), and coordinate splitting for real-linear-coefficient left octonionic
  quadratic equations (`oct_quadratic_real_b_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2012_15746

open scoped Quaternion

/-! ### Quaternions (`ℍ[ℝ]`) -/

/-- The first standard imaginary quaternion unit `i = ⟨0, 1, 0, 0⟩`. -/
def quatI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The second standard imaginary quaternion unit `j = ⟨0, 0, 1, 0⟩`. -/
def quatJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The third standard imaginary quaternion unit `k = ⟨0, 0, 0, 1⟩`. -/
def quatK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- Definitional unfolding lemma for `quatI`. -/
theorem quatI_def : quatI = ⟨0, 1, 0, 0⟩ := rfl

/-- Definitional unfolding lemma for `quatJ`. -/
theorem quatJ_def : quatJ = ⟨0, 0, 1, 0⟩ := rfl

/-- Definitional unfolding lemma for `quatK`. -/
theorem quatK_def : quatK = ⟨0, 0, 0, 1⟩ := rfl

@[simp] theorem quatI_re : quatI.re = 0 := rfl
@[simp] theorem quatI_imI : quatI.imI = 1 := rfl
@[simp] theorem quatI_imJ : quatI.imJ = 0 := rfl
@[simp] theorem quatI_imK : quatI.imK = 0 := rfl

@[simp] theorem quatJ_re : quatJ.re = 0 := rfl
@[simp] theorem quatJ_imI : quatJ.imI = 0 := rfl
@[simp] theorem quatJ_imJ : quatJ.imJ = 1 := rfl
@[simp] theorem quatJ_imK : quatJ.imK = 0 := rfl

@[simp] theorem quatK_re : quatK.re = 0 := rfl
@[simp] theorem quatK_imI : quatK.imI = 0 := rfl
@[simp] theorem quatK_imJ : quatK.imJ = 0 := rfl
@[simp] theorem quatK_imK : quatK.imK = 1 := rfl

/-- The square of `quatI` is `-1`. -/
theorem quatI_mul_self : quatI * quatI = -1 := by ext <;> simp

/-- The square of `quatJ` is `-1`. -/
theorem quatJ_mul_self : quatJ * quatJ = -1 := by ext <;> simp

/-- The square of `quatK` is `-1`. -/
theorem quatK_mul_self : quatK * quatK = -1 := by ext <;> simp

/-- Cyclic product `i * j = k`. -/
theorem quatI_mul_quatJ : quatI * quatJ = quatK := by ext <;> simp

/-- Anticyclic product `j * i = -k`. -/
theorem quatJ_mul_quatI : quatJ * quatI = -quatK := by ext <;> simp

/-- Cyclic product `j * k = i`. -/
theorem quatJ_mul_quatK : quatJ * quatK = quatI := by ext <;> simp

/-- Anticyclic product `k * j = -i`. -/
theorem quatK_mul_quatJ : quatK * quatJ = -quatI := by ext <;> simp

/-- Cyclic product `k * i = j`. -/
theorem quatK_mul_quatI : quatK * quatI = quatJ := by ext <;> simp

/-- Anticyclic product `i * k = -j`. -/
theorem quatI_mul_quatK : quatI * quatK = -quatJ := by ext <;> simp

/-- Expansion of a real quaternion in the standard basis `1, i, j, k`. -/
theorem quat_eq_basis_sum (q : ℍ[ℝ]) :
    q = ↑q.re + q.imI • quatI + q.imJ • quatJ + q.imK • quatK := by
  ext <;> simp

/-- Decomposition of a real quaternion as a pair of complex numbers `ℂ ⊕ ℂj`. -/
theorem quat_eq_complex_pair (q : ℍ[ℝ]) :
    q = ↑(⟨q.re, q.imI⟩ : ℂ) + ↑(⟨q.imJ, q.imK⟩ : ℂ) * quatJ := by
  ext <;> simp

/-- Multiplicative inverse of a nonzero real quaternion in terms of its conjugate and norm. -/
theorem quat_inv_eq {q : ℍ[ℝ]} (hq : q ≠ 0) :
    q⁻¹ = (Quaternion.normSq q)⁻¹ • star q := by
  have hns : Quaternion.normSq q ≠ 0 := Quaternion.normSq_ne_zero.mpr hq
  rw [← inv_mul_cancel_left₀ hq ((Quaternion.normSq q)⁻¹ • star q),
    Algebra.mul_smul_comm, Quaternion.self_mul_star, Quaternion.smul_coe,
    inv_mul_cancel₀ hns, Quaternion.coe_one, mul_one]

/-- Euler's four-squares identity, expressing the multiplicativity of the quaternion norm in real
coordinates. -/
theorem euler_four_squares (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℝ) :
    (p₁ * q₁ - p₂ * q₂ - p₃ * q₃ - p₄ * q₄) ^ 2 +
      (p₂ * q₁ + p₁ * q₂ - p₄ * q₃ + p₃ * q₄) ^ 2 +
      (p₃ * q₁ + p₄ * q₂ + p₁ * q₃ - p₂ * q₄) ^ 2 +
      (p₄ * q₁ - p₃ * q₂ + p₂ * q₃ + p₁ * q₄) ^ 2 =
    (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2) * (q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 + q₄ ^ 2) := by
  have h := map_mul Quaternion.normSq (⟨p₁, p₂, p₃, p₄⟩ : ℍ[ℝ]) ⟨q₁, q₂, q₃, q₄⟩
  simp only [Quaternion.normSq_def', Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] at h
  linear_combination h

/-- Every unit pure imaginary quaternion squares to `-1`. -/
theorem quat_unit_imag_mul_self {u : ℍ[ℝ]} (hu_re : u.re = 0)
    (hu_norm : Quaternion.normSq u = 1) : u * u = -1 := by
  rw [← sq, Quaternion.sq_eq_neg_normSq.mpr hu_re, hu_norm, Quaternion.coe_one]

/-- Exponential formula `exp (θ • u) = cos θ + sin θ • u` for a unit pure imaginary
quaternion `u`. -/
theorem quat_exp_unit_imag {u : ℍ[ℝ]} (hu_re : u.re = 0)
    (hu_norm : Quaternion.normSq u = 1) (θ : ℝ) :
    NormedSpace.exp (θ • u) = ↑(Real.cos θ) + Real.sin θ • u := by
  have hre : (θ • u).re = 0 := by simp [hu_re]
  have hu1 : ‖u‖ = 1 := by
    have hsq : ‖u‖ * ‖u‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, hu_norm]
    nlinarith [norm_nonneg u]
  have hnorm : ‖θ • u‖ = |θ| := by
    rw [norm_smul, hu1, mul_one, Real.norm_eq_abs]
  rw [Quaternion.exp_of_re_eq_zero (θ • u) hre, hnorm, Real.cos_abs, smul_smul]
  congr 1
  rcases lt_trichotomy θ 0 with hθ | rfl | hθ
  · have hne : θ ≠ 0 := hθ.ne
    rw [abs_of_neg hθ, Real.sin_neg]
    congr 1
    field_simp
  · simp
  · have hne : θ ≠ 0 := hθ.ne'
    rw [abs_of_pos hθ]
    congr 1
    field_simp

/-- Polar form of a real quaternion: every $q \in \mathbb{H}$ can be written as
$q = \|q\| \exp(\theta u)$ for a unit pure imaginary quaternion $u$ and angle
$\theta \in \mathbb{R}$. -/
theorem quat_polar_form (q : ℍ[ℝ]) :
    ∃ (u : ℍ[ℝ]) (θ : ℝ), u.re = 0 ∧ Quaternion.normSq u = 1 ∧
      q = ‖q‖ • NormedSpace.exp (θ • u) := by
  have hI_norm : Quaternion.normSq quatI = 1 := by
    simp [Quaternion.normSq_def']
  by_cases hq : q = 0
  · refine ⟨quatI, 0, quatI_re, hI_norm, ?_⟩
    simp [hq]
  · set r : ℝ := ‖q‖
    have hr : 0 < r := norm_pos_iff.mpr hq
    have hr_ne : r ≠ 0 := hr.ne'
    set qim : ℍ[ℝ] := q - ↑q.re
    have hqim_re : qim.re = 0 := by simp [qim]
    have hnorm_sq : r ^ 2 = q.re ^ 2 + ‖qim‖ ^ 2 := by
      have hq_ns : r * r = Quaternion.normSq q :=
        (Quaternion.normSq_eq_norm_mul_self q).symm
      have hqim_ns : ‖qim‖ * ‖qim‖ = Quaternion.normSq qim :=
        (Quaternion.normSq_eq_norm_mul_self qim).symm
      have hns_eq : Quaternion.normSq q = q.re ^ 2 + Quaternion.normSq qim := by
        simp [Quaternion.normSq_def', qim]
        ring
      nlinarith
    by_cases him : qim = 0
    · have hq_eq : q = ↑q.re := sub_eq_zero.mp him
      have hr_sq : r ^ 2 = q.re ^ 2 := by
        simpa [him] using hnorm_sq
      by_cases hre : 0 ≤ q.re
      · refine ⟨quatI, 0, quatI_re, hI_norm, ?_⟩
        have hr_eq : r = q.re := by nlinarith
        rw [quat_exp_unit_imag quatI_re hI_norm, Real.cos_zero, Real.sin_zero, zero_smul,
          add_zero, Quaternion.smul_coe, mul_one, hr_eq]
        exact hq_eq
      · refine ⟨quatI, Real.pi, quatI_re, hI_norm, ?_⟩
        have hr_eq : r = -q.re := by nlinarith
        rw [quat_exp_unit_imag quatI_re hI_norm, Real.cos_pi, Real.sin_pi, zero_smul,
          add_zero, Quaternion.smul_coe, mul_neg_one, hr_eq, neg_neg]
        exact hq_eq
    · have him_pos : 0 < ‖qim‖ := norm_pos_iff.mpr him
      have him_ne : ‖qim‖ ≠ 0 := him_pos.ne'
      set u : ℍ[ℝ] := ‖qim‖⁻¹ • qim
      set θ : ℝ := Real.arccos (q.re / r)
      have hu_re : u.re = 0 := by simp [u, hqim_re]
      have hu_norm : Quaternion.normSq u = 1 := by
        have hu1 : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr him_pos),
            inv_mul_cancel₀ him_ne]
        rw [Quaternion.normSq_eq_norm_mul_self, hu1, mul_one]
      have hdiv_sq : (q.re / r) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (pow_pos hr 2)]
        nlinarith [sq_nonneg ‖qim‖]
      have hdiv_ge : -1 ≤ q.re / r := by nlinarith
      have hdiv_le : q.re / r ≤ 1 := by nlinarith
      have hcos : Real.cos θ = q.re / r := Real.cos_arccos hdiv_ge hdiv_le
      have hsin : Real.sin θ = ‖qim‖ / r := by
        rw [Real.sin_arccos]
        have hsub : 1 - (q.re / r) ^ 2 = (‖qim‖ / r) ^ 2 := by
          field_simp
          linarith
        rw [hsub, Real.sqrt_sq (div_nonneg him_pos.le hr.le)]
      refine ⟨u, θ, hu_re, hu_norm, ?_⟩
      rw [quat_exp_unit_imag hu_re hu_norm, hcos, hsin, smul_add, Quaternion.smul_coe,
        mul_div_cancel₀ _ hr_ne, smul_smul, mul_div_cancel₀ _ hr_ne, smul_smul,
        mul_inv_cancel₀ him_ne, one_smul]
      simp [qim]

/-! ### Real Embedding, Real Part, and Imaginary Part of Division Octonions -/

/-- Canonical embedding of `ℝ` into the real division octonions `TauCeti.DivisionOctonionReal`. -/
def octOfReal (r : ℝ) : TauCeti.DivisionOctonionReal := ⟨(r : ℍ[ℝ]), 0⟩

/-- Definitional unfolding lemma for `octOfReal`. -/
theorem octOfReal_def (r : ℝ) : octOfReal r = ⟨(r : ℍ[ℝ]), 0⟩ := rfl

@[simp] theorem octOfReal_fst (r : ℝ) : (octOfReal r).fst = r := rfl
@[simp] theorem octOfReal_snd (r : ℝ) : (octOfReal r).snd = 0 := rfl

@[simp] theorem octOfReal_zero : octOfReal 0 = 0 := rfl
@[simp] theorem octOfReal_one : octOfReal 1 = 1 := rfl

@[simp] theorem octOfReal_add (r s : ℝ) : octOfReal (r + s) = octOfReal r + octOfReal s := by
  ext <;> simp

@[simp] theorem octOfReal_sub (r s : ℝ) : octOfReal (r - s) = octOfReal r - octOfReal s := by
  ext <;> simp

@[simp] theorem octOfReal_neg (r : ℝ) : octOfReal (-r) = -octOfReal r := by
  ext <;> simp

@[simp] theorem octOfReal_mul (r s : ℝ) : octOfReal (r * s) = octOfReal r * octOfReal s := by
  ext <;> simp

@[simp] theorem octOfReal_smul (r s : ℝ) : r • octOfReal s = octOfReal (r * s) := by
  ext <;> simp

@[simp] theorem octOfReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    octOfReal ofNat(n) = ofNat(n) := rfl

@[simp] theorem octOfReal_natCast (n : ℕ) : octOfReal n = n := rfl

@[simp] theorem octOfReal_intCast (z : ℤ) : octOfReal z = z := rfl

@[simp] theorem octOfReal_inj {r s : ℝ} : octOfReal r = octOfReal s ↔ r = s := by
  refine ⟨fun h => ?_, congrArg octOfReal⟩
  have hfst := congrArg (fun x : TauCeti.DivisionOctonionReal => x.fst.re) h
  simpa using hfst

@[simp] theorem star_octOfReal (r : ℝ) : star (octOfReal r) = octOfReal r := by
  ext <;> simp

@[simp] theorem normSq_octOfReal (r : ℝ) :
    TauCeti.CayleyDickson.normSq (octOfReal r) = r ^ 2 := by
  simp [TauCeti.CayleyDickson.normSq_def, Quaternion.normSq_coe]

/-- Real octonions are real scalar multiples of `1`. -/
theorem octOfReal_eq_smul_one (r : ℝ) :
    octOfReal r = r • (1 : TauCeti.DivisionOctonionReal) := by
  ext <;> simp

/-- Real octonions commute with every division octonion. -/
theorem octOfReal_mul_comm (r : ℝ) (x : TauCeti.DivisionOctonionReal) :
    octOfReal r * x = x * octOfReal r := by
  rw [octOfReal_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- Left multiplication by a real octonion associates with octonion multiplication. -/
theorem octOfReal_mul_assoc_left (r : ℝ) (x y : TauCeti.DivisionOctonionReal) :
    octOfReal r * x * y = octOfReal r * (x * y) := by
  simp only [octOfReal_eq_smul_one, smul_mul_assoc, one_mul]

/-- Middle multiplication by a real octonion associates with octonion multiplication. -/
theorem octOfReal_mul_assoc_mid (x : TauCeti.DivisionOctonionReal) (r : ℝ)
    (y : TauCeti.DivisionOctonionReal) :
    x * octOfReal r * y = x * (octOfReal r * y) := by
  simp only [octOfReal_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- Right multiplication by a real octonion associates with octonion multiplication. -/
theorem octOfReal_mul_assoc_right (x y : TauCeti.DivisionOctonionReal) (r : ℝ) :
    x * y * octOfReal r = x * (y * octOfReal r) := by
  simp only [octOfReal_eq_smul_one, mul_smul_comm, mul_one]

/-- A real octonion `octOfReal r` is nonzero if and only if `r ≠ 0`. -/
theorem octOfReal_ne_zero {r : ℝ} : octOfReal r ≠ 0 ↔ r ≠ 0 := by
  simpa using (octOfReal_inj (r := r) (s := 0)).not

/-- The real part `Re(x)` of a real division octonion. -/
def octRe (x : TauCeti.DivisionOctonionReal) : ℝ := x.fst.re

/-- The imaginary part `Im(x) = x - Re(x)` of a real division octonion. -/
def octIm (x : TauCeti.DivisionOctonionReal) : TauCeti.DivisionOctonionReal :=
  x - octOfReal (octRe x)

/-- Definitional unfolding lemma for `octRe`. -/
theorem octRe_def (x : TauCeti.DivisionOctonionReal) : octRe x = x.fst.re := rfl

/-- Definitional unfolding lemma for `octIm`. -/
theorem octIm_def (x : TauCeti.DivisionOctonionReal) : octIm x = x - octOfReal (octRe x) := rfl

/-- The real part of `octOfReal r` is `r`. -/
theorem octRe_octOfReal (r : ℝ) : octRe (octOfReal r) = r := rfl

@[simp] theorem octRe_fst_re (x : TauCeti.DivisionOctonionReal) : octRe x = x.fst.re := rfl
@[simp] theorem octIm_fst_re (x : TauCeti.DivisionOctonionReal) : (octIm x).fst.re = 0 := by
  simp [octIm_def]
@[simp] theorem octIm_fst_imI (x : TauCeti.DivisionOctonionReal) :
    (octIm x).fst.imI = x.fst.imI := by
  simp [octIm_def]
@[simp] theorem octIm_fst_imJ (x : TauCeti.DivisionOctonionReal) :
    (octIm x).fst.imJ = x.fst.imJ := by
  simp [octIm_def]
@[simp] theorem octIm_fst_imK (x : TauCeti.DivisionOctonionReal) :
    (octIm x).fst.imK = x.fst.imK := by
  simp [octIm_def]
@[simp] theorem octIm_snd_re (x : TauCeti.DivisionOctonionReal) :
    (octIm x).snd.re = x.snd.re := by
  simp [octIm_def]
@[simp] theorem octIm_snd_imI (x : TauCeti.DivisionOctonionReal) :
    (octIm x).snd.imI = x.snd.imI := by
  simp [octIm_def]
@[simp] theorem octIm_snd_imJ (x : TauCeti.DivisionOctonionReal) :
    (octIm x).snd.imJ = x.snd.imJ := by
  simp [octIm_def]
@[simp] theorem octIm_snd_imK (x : TauCeti.DivisionOctonionReal) :
    (octIm x).snd.imK = x.snd.imK := by
  simp [octIm_def]

@[simp] theorem octIm_zero : octIm 0 = 0 := by ext <;> simp
@[simp] theorem octIm_one : octIm 1 = 0 := by ext <;> simp
@[simp] theorem octIm_octOfReal (r : ℝ) : octIm (octOfReal r) = 0 := by ext <;> simp
@[simp] theorem octIm_add (x y : TauCeti.DivisionOctonionReal) :
    octIm (x + y) = octIm x + octIm y := by
  ext <;> simp
@[simp] theorem octIm_sub (x y : TauCeti.DivisionOctonionReal) :
    octIm (x - y) = octIm x - octIm y := by
  ext <;> simp
@[simp] theorem octIm_neg (x : TauCeti.DivisionOctonionReal) : octIm (-x) = -octIm x := by
  ext <;> simp
@[simp] theorem octIm_smul (r : ℝ) (x : TauCeti.DivisionOctonionReal) :
    octIm (r • x) = r • octIm x := by
  ext <;> simp
@[simp] theorem octIm_idem (x : TauCeti.DivisionOctonionReal) : octIm (octIm x) = octIm x := by
  ext <;> simp

/-- Expression of the real part as half the sum of an octonion and its conjugate. -/
theorem octRe_eq_half_add_star (x : TauCeti.DivisionOctonionReal) :
    octRe x = (x + star x).fst.re / 2 := by
  simp

/-- Expression of the imaginary part as half the difference of an octonion and its conjugate. -/
theorem octIm_eq_half_sub_star (x : TauCeti.DivisionOctonionReal) :
    octIm x = (2 : ℝ)⁻¹ • (x - star x) := by
  ext <;> simp <;> ring

/-- Decomposition of a division octonion into its real and imaginary parts. -/
theorem octRe_add_octIm (x : TauCeti.DivisionOctonionReal) :
    octOfReal (octRe x) + octIm x = x := by
  ext <;> simp

/-- Conjugation negates the imaginary part of a division octonion. -/
@[simp] theorem star_octIm (x : TauCeti.DivisionOctonionReal) :
    star (octIm x) = -octIm x := by
  ext <;> simp

/-- The imaginary part `octIm x` lies in the imaginary octonion subspace
`TauCeti.CayleyDickson.imaginary ℝ`. -/
theorem octIm_mem_imaginary (x : TauCeti.DivisionOctonionReal) :
    octIm x ∈ TauCeti.CayleyDickson.imaginary ℝ :=
  TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr (octIm_fst_re x)

/-- An octonion is real if and only if its imaginary part vanishes. -/
theorem exists_octOfReal_iff_octIm_eq_zero (x : TauCeti.DivisionOctonionReal) :
    (∃ r : ℝ, x = octOfReal r) ↔ octIm x = 0 := by
  refine ⟨?_, fun h => ⟨octRe x, (octRe_add_octIm x).symm.trans (by rw [h, add_zero])⟩⟩
  rintro ⟨r, rfl⟩
  simp

/-- A sum `octOfReal r + u` with pure imaginary `u` vanishes if and only if both parts vanish. -/
theorem octOfReal_add_eq_zero_iff {r : ℝ} {u : TauCeti.DivisionOctonionReal}
    (hu : u.fst.re = 0) : octOfReal r + u = 0 ↔ r = 0 ∧ u = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have hr : r = 0 := by
      have hfst := congrArg (fun z : TauCeti.DivisionOctonionReal => z.fst.re) h
      simpa [hu] using hfst
    subst hr
    simp only [octOfReal_zero, zero_add] at h
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The square of the imaginary part `octIm x` is `-octOfReal (normSq (octIm x))`. -/
theorem octIm_mul_self (x : TauCeti.DivisionOctonionReal) :
    octIm x * octIm x = -octOfReal (TauCeti.CayleyDickson.normSq (octIm x)) := by
  rw [TauCeti.CayleyDickson.mul_self, TauCeti.CayleyDickson.trace_apply, octIm_fst_re,
    mul_zero, zero_smul, zero_sub, octOfReal_eq_smul_one]

/-! ### Imaginary Octonion Basis and Fano Plane Multiplication Table -/

/-- The first standard imaginary octonion unit `i = ⟨⟨0, 1, 0, 0⟩, 0⟩`. -/
def octI : TauCeti.DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩

/-- The second standard imaginary octonion unit `j = ⟨⟨0, 0, 1, 0⟩, 0⟩`. -/
def octJ : TauCeti.DivisionOctonionReal := ⟨⟨0, 0, 1, 0⟩, 0⟩

/-- The third standard imaginary octonion unit `k = ⟨⟨0, 0, 0, 1⟩, 0⟩`. -/
def octK : TauCeti.DivisionOctonionReal := ⟨⟨0, 0, 0, 1⟩, 0⟩

/-- The fourth standard imaginary octonion unit `l = ⟨0, ⟨1, 0, 0, 0⟩⟩`. -/
def octL : TauCeti.DivisionOctonionReal := ⟨0, ⟨1, 0, 0, 0⟩⟩

/-- The fifth standard imaginary octonion unit `il = ⟨0, ⟨0, 1, 0, 0⟩⟩`. -/
def octIL : TauCeti.DivisionOctonionReal := ⟨0, ⟨0, 1, 0, 0⟩⟩

/-- The sixth standard imaginary octonion unit `jl = ⟨0, ⟨0, 0, 1, 0⟩⟩`. -/
def octJL : TauCeti.DivisionOctonionReal := ⟨0, ⟨0, 0, 1, 0⟩⟩

/-- The seventh standard imaginary octonion unit `kl = ⟨0, ⟨0, 0, 0, 1⟩⟩`. -/
def octKL : TauCeti.DivisionOctonionReal := ⟨0, ⟨0, 0, 0, 1⟩⟩

/-- Definitional unfolding lemma for `octI`. -/
theorem octI_def : octI = ⟨⟨0, 1, 0, 0⟩, 0⟩ := rfl

/-- Definitional unfolding lemma for `octJ`. -/
theorem octJ_def : octJ = ⟨⟨0, 0, 1, 0⟩, 0⟩ := rfl

/-- Definitional unfolding lemma for `octK`. -/
theorem octK_def : octK = ⟨⟨0, 0, 0, 1⟩, 0⟩ := rfl

/-- Definitional unfolding lemma for `octL`. -/
theorem octL_def : octL = ⟨0, ⟨1, 0, 0, 0⟩⟩ := rfl

/-- Definitional unfolding lemma for `octIL`. -/
theorem octIL_def : octIL = ⟨0, ⟨0, 1, 0, 0⟩⟩ := rfl

/-- Definitional unfolding lemma for `octJL`. -/
theorem octJL_def : octJL = ⟨0, ⟨0, 0, 1, 0⟩⟩ := rfl

/-- Definitional unfolding lemma for `octKL`. -/
theorem octKL_def : octKL = ⟨0, ⟨0, 0, 0, 1⟩⟩ := rfl

@[simp] theorem octI_fst : octI.fst = quatI := rfl
@[simp] theorem octI_snd : octI.snd = 0 := rfl

@[simp] theorem octJ_fst : octJ.fst = quatJ := rfl
@[simp] theorem octJ_snd : octJ.snd = 0 := rfl

@[simp] theorem octK_fst : octK.fst = quatK := rfl
@[simp] theorem octK_snd : octK.snd = 0 := rfl

@[simp] theorem octL_fst : octL.fst = 0 := rfl
@[simp] theorem octL_snd : octL.snd = 1 := rfl

@[simp] theorem octIL_fst : octIL.fst = 0 := rfl
@[simp] theorem octIL_snd : octIL.snd = quatI := rfl

@[simp] theorem octJL_fst : octJL.fst = 0 := rfl
@[simp] theorem octJL_snd : octJL.snd = quatJ := rfl

@[simp] theorem octKL_fst : octKL.fst = 0 := rfl
@[simp] theorem octKL_snd : octKL.snd = quatK := rfl

/-- Expansion of a real division octonion in the standard eight-element basis
`1, i, j, k, l, il, jl, kl`. -/
theorem oct_eq_basis_sum (x : TauCeti.DivisionOctonionReal) :
    x = octOfReal x.fst.re + x.fst.imI • octI + x.fst.imJ • octJ + x.fst.imK • octK +
      x.snd.re • octL + x.snd.imI • octIL + x.snd.imJ • octJL + x.snd.imK • octKL := by
  ext <;> simp

/-- Expansion of the imaginary part of a division octonion in the seven imaginary basis units. -/
theorem octIm_eq_basis_sum (x : TauCeti.DivisionOctonionReal) :
    octIm x = x.fst.imI • octI + x.fst.imJ • octJ + x.fst.imK • octK +
      x.snd.re • octL + x.snd.imI • octIL + x.snd.imJ • octJL + x.snd.imK • octKL := by
  ext <;> simp

/-- The octonion norm squared equals the sum of squares of its eight real coordinates. -/
theorem normSq_oct_eq_sum_sq (x : TauCeti.DivisionOctonionReal) :
    TauCeti.CayleyDickson.normSq x =
      x.fst.re ^ 2 + x.fst.imI ^ 2 + x.fst.imJ ^ 2 + x.fst.imK ^ 2 +
        x.snd.re ^ 2 + x.snd.imI ^ 2 + x.snd.imJ ^ 2 + x.snd.imK ^ 2 := by
  rw [TauCeti.CayleyDickson.normSq_def, Quaternion.normSq_def', Quaternion.normSq_def']
  ring

/-- The norm squared of `octIm x` equals the sum of squares of its seven imaginary coordinates. -/
theorem normSq_octIm_eq_sum_sq (x : TauCeti.DivisionOctonionReal) :
    TauCeti.CayleyDickson.normSq (octIm x) =
      x.fst.imI ^ 2 + x.fst.imJ ^ 2 + x.fst.imK ^ 2 +
        x.snd.re ^ 2 + x.snd.imI ^ 2 + x.snd.imJ ^ 2 + x.snd.imK ^ 2 := by
  rw [normSq_oct_eq_sum_sq]
  simp

/-! #### Squares of the Seven Imaginary Units -/

/-- The square of `octI` is `-1`. -/
theorem octI_mul_self : octI * octI = -1 := by ext <;> simp

/-- The square of `octJ` is `-1`. -/
theorem octJ_mul_self : octJ * octJ = -1 := by ext <;> simp

/-- The square of `octK` is `-1`. -/
theorem octK_mul_self : octK * octK = -1 := by ext <;> simp

/-- The square of `octL` is `-1`. -/
theorem octL_mul_self : octL * octL = -1 := by ext <;> simp

/-- The square of `octIL` is `-1`. -/
theorem octIL_mul_self : octIL * octIL = -1 := by ext <;> simp

/-- The square of `octJL` is `-1`. -/
theorem octJL_mul_self : octJL * octJL = -1 := by ext <;> simp

/-- The square of `octKL` is `-1`. -/
theorem octKL_mul_self : octKL * octKL = -1 := by ext <;> simp

/-! #### Fano Plane Line `(octI, octJ, octK)` -/

/-- Fano plane product `i * j = k`. -/
theorem octI_mul_octJ : octI * octJ = octK := by ext <;> simp

/-- Fano plane product `j * i = -k`. -/
theorem octJ_mul_octI : octJ * octI = -octK := by ext <;> simp

/-- Fano plane product `j * k = i`. -/
theorem octJ_mul_octK : octJ * octK = octI := by ext <;> simp

/-- Fano plane product `k * j = -i`. -/
theorem octK_mul_octJ : octK * octJ = -octI := by ext <;> simp

/-- Fano plane product `k * i = j`. -/
theorem octK_mul_octI : octK * octI = octJ := by ext <;> simp

/-- Fano plane product `i * k = -j`. -/
theorem octI_mul_octK : octI * octK = -octJ := by ext <;> simp

/-! #### Fano Plane Line `(octI, octL, octIL)` -/

/-- Fano plane product `i * l = il`. -/
theorem octI_mul_octL : octI * octL = octIL := by ext <;> simp

/-- Fano plane product `l * i = -il`. -/
theorem octL_mul_octI : octL * octI = -octIL := by ext <;> simp

/-- Fano plane product `l * il = i`. -/
theorem octL_mul_octIL : octL * octIL = octI := by ext <;> simp

/-- Fano plane product `il * l = -i`. -/
theorem octIL_mul_octL : octIL * octL = -octI := by ext <;> simp

/-- Fano plane product `il * i = l`. -/
theorem octIL_mul_octI : octIL * octI = octL := by ext <;> simp

/-- Fano plane product `i * il = -l`. -/
theorem octI_mul_octIL : octI * octIL = -octL := by ext <;> simp

/-! #### Fano Plane Line `(octJ, octL, octJL)` -/

/-- Fano plane product `j * l = jl`. -/
theorem octJ_mul_octL : octJ * octL = octJL := by ext <;> simp

/-- Fano plane product `l * j = -jl`. -/
theorem octL_mul_octJ : octL * octJ = -octJL := by ext <;> simp

/-- Fano plane product `l * jl = j`. -/
theorem octL_mul_octJL : octL * octJL = octJ := by ext <;> simp

/-- Fano plane product `jl * l = -j`. -/
theorem octJL_mul_octL : octJL * octL = -octJ := by ext <;> simp

/-- Fano plane product `jl * j = l`. -/
theorem octJL_mul_octJ : octJL * octJ = octL := by ext <;> simp

/-- Fano plane product `j * jl = -l`. -/
theorem octJ_mul_octJL : octJ * octJL = -octL := by ext <;> simp

/-! #### Fano Plane Line `(octK, octL, octKL)` -/

/-- Fano plane product `k * l = kl`. -/
theorem octK_mul_octL : octK * octL = octKL := by ext <;> simp

/-- Fano plane product `l * k = -kl`. -/
theorem octL_mul_octK : octL * octK = -octKL := by ext <;> simp

/-- Fano plane product `l * kl = k`. -/
theorem octL_mul_octKL : octL * octKL = octK := by ext <;> simp

/-- Fano plane product `kl * l = -k`. -/
theorem octKL_mul_octL : octKL * octL = -octK := by ext <;> simp

/-- Fano plane product `kl * k = l`. -/
theorem octKL_mul_octK : octKL * octK = octL := by ext <;> simp

/-- Fano plane product `k * kl = -l`. -/
theorem octK_mul_octKL : octK * octKL = -octL := by ext <;> simp

/-! #### Fano Plane Line `(octJL, octI, octKL)` -/

/-- Fano plane product `jl * i = kl`. -/
theorem octJL_mul_octI : octJL * octI = octKL := by ext <;> simp

/-- Fano plane product `i * jl = -kl`. -/
theorem octI_mul_octJL : octI * octJL = -octKL := by ext <;> simp

/-- Fano plane product `i * kl = jl`. -/
theorem octI_mul_octKL : octI * octKL = octJL := by ext <;> simp

/-- Fano plane product `kl * i = -jl`. -/
theorem octKL_mul_octI : octKL * octI = -octJL := by ext <;> simp

/-- Fano plane product `kl * jl = i`. -/
theorem octKL_mul_octJL : octKL * octJL = octI := by ext <;> simp

/-- Fano plane product `jl * kl = -i`. -/
theorem octJL_mul_octKL : octJL * octKL = -octI := by ext <;> simp

/-! #### Fano Plane Line `(octKL, octJ, octIL)` -/

/-- Fano plane product `kl * j = il`. -/
theorem octKL_mul_octJ : octKL * octJ = octIL := by ext <;> simp

/-- Fano plane product `j * kl = -il`. -/
theorem octJ_mul_octKL : octJ * octKL = -octIL := by ext <;> simp

/-- Fano plane product `j * il = kl`. -/
theorem octJ_mul_octIL : octJ * octIL = octKL := by ext <;> simp

/-- Fano plane product `il * j = -kl`. -/
theorem octIL_mul_octJ : octIL * octJ = -octKL := by ext <;> simp

/-- Fano plane product `il * kl = j`. -/
theorem octIL_mul_octKL : octIL * octKL = octJ := by ext <;> simp

/-- Fano plane product `kl * il = -j`. -/
theorem octKL_mul_octIL : octKL * octIL = -octJ := by ext <;> simp

/-! #### Fano Plane Line `(octIL, octK, octJL)` -/

/-- Fano plane product `il * k = jl`. -/
theorem octIL_mul_octK : octIL * octK = octJL := by ext <;> simp

/-- Fano plane product `k * il = -jl`. -/
theorem octK_mul_octIL : octK * octIL = -octJL := by ext <;> simp

/-- Fano plane product `k * jl = il`. -/
theorem octK_mul_octJL : octK * octJL = octIL := by ext <;> simp

/-- Fano plane product `jl * k = -il`. -/
theorem octJL_mul_octK : octJL * octK = -octIL := by ext <;> simp

/-- Fano plane product `jl * il = k`. -/
theorem octJL_mul_octIL : octJL * octIL = octK := by ext <;> simp

/-- Fano plane product `il * jl = -k`. -/
theorem octIL_mul_octJL : octIL * octJL = -octK := by ext <;> simp

/-! ### Division Algebra Properties and Non-Associativity -/

/-- Multiplicative inverse of a nonzero real division octonion in terms of its conjugate and
norm. -/
theorem oct_inv_eq {x : TauCeti.DivisionOctonionReal} (hx : x ≠ 0) :
    x⁻¹ = (TauCeti.CayleyDickson.normSq x)⁻¹ • star x := by
  have hns : TauCeti.CayleyDickson.normSq x ≠ 0 :=
    TauCeti.CayleyDickson.normSq_ne_zero.mpr hx
  rw [← TauCeti.CayleyDickson.inv_mul_cancel_left₀
    ((TauCeti.CayleyDickson.normSq x)⁻¹ • star x) hx,
    mul_smul_comm, TauCeti.CayleyDickson.self_mul_star, smul_smul,
    inv_mul_cancel₀ hns, one_smul, mul_one]

/-- Degen's eight-squares identity, expressing the multiplicativity of the octonion norm in real
coordinates. -/
theorem degen_eight_squares
    (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ : ℝ) :
    (x₁ * y₁ - x₂ * y₂ - x₃ * y₃ - x₄ * y₄ - x₅ * y₅ - x₆ * y₆ - x₇ * y₇ - x₈ * y₈) ^ 2 +
      (x₁ * y₂ + x₂ * y₁ + x₃ * y₄ - x₄ * y₃ + x₅ * y₆ - x₆ * y₅ - x₇ * y₈ + x₈ * y₇) ^ 2 +
      (x₁ * y₃ - x₂ * y₄ + x₃ * y₁ + x₄ * y₂ + x₅ * y₇ + x₆ * y₈ - x₇ * y₅ - x₈ * y₆) ^ 2 +
      (x₁ * y₄ + x₂ * y₃ - x₃ * y₂ + x₄ * y₁ + x₅ * y₈ - x₆ * y₇ + x₇ * y₆ - x₈ * y₅) ^ 2 +
      (x₁ * y₅ - x₂ * y₆ - x₃ * y₇ - x₄ * y₈ + x₅ * y₁ + x₆ * y₂ + x₇ * y₃ + x₈ * y₄) ^ 2 +
      (x₂ * y₅ + x₁ * y₆ + x₄ * y₇ - x₃ * y₈ - x₅ * y₂ + x₆ * y₁ - x₇ * y₄ + x₈ * y₃) ^ 2 +
      (x₃ * y₅ - x₄ * y₆ + x₁ * y₇ + x₂ * y₈ - x₅ * y₃ + x₆ * y₄ + x₇ * y₁ - x₈ * y₂) ^ 2 +
      (x₄ * y₅ + x₃ * y₆ - x₂ * y₇ + x₁ * y₈ - x₅ * y₄ - x₆ * y₃ + x₇ * y₂ + x₈ * y₁) ^ 2 =
    (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + x₆ ^ 2 + x₇ ^ 2 + x₈ ^ 2) *
      (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 + y₅ ^ 2 + y₆ ^ 2 + y₇ ^ 2 + y₈ ^ 2) := by
  let x : TauCeti.DivisionOctonionReal := ⟨⟨x₁, x₂, x₃, x₄⟩, ⟨x₅, x₆, x₇, x₈⟩⟩
  let y : TauCeti.DivisionOctonionReal := ⟨⟨y₁, y₂, y₃, y₄⟩, ⟨y₅, y₆, y₇, y₈⟩⟩
  have h := TauCeti.CayleyDickson.normSq_mul x y
  rw [normSq_oct_eq_sum_sq, normSq_oct_eq_sum_sq, normSq_oct_eq_sum_sq] at h
  simp only [x, y, TauCeti.CayleyDickson.mul_fst, TauCeti.CayleyDickson.mul_snd,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] at h
  linear_combination h

/-- Non-associativity witness `(i * j) * l = kl` and `i * (j * l) = -kl` for the real division
octonions. -/
theorem oct_nonassoc_witness :
    (octI * octJ) * octL = octKL ∧ octI * (octJ * octL) = -octKL := by
  rw [octI_mul_octJ, octK_mul_octL, octJ_mul_octL, octI_mul_octJL]
  exact ⟨rfl, rfl⟩

/-! ### Power-Associativity and Quadratic Identities -/

/-- Natural-number powers on `TauCeti.DivisionOctonionReal` via left-associated products. -/
scoped instance instPowDivisionOctonionRealNat : Pow TauCeti.DivisionOctonionReal ℕ :=
  ⟨fun x n => npowRec n x⟩

private theorem oct_pow_mem_adjoin (x : TauCeti.DivisionOctonionReal) (n : ℕ) :
    x ^ n ∈ NonUnitalAlgebra.adjoin ℝ ({1, x, x} : Set TauCeti.DivisionOctonionReal) := by
  induction n with
  | zero =>
    change npowRec 0 x ∈ _
    rw [npowRec]
    exact NonUnitalAlgebra.subset_adjoin ℝ (by simp)
  | succ n ih =>
    change npowRec (n + 1) x ∈ _
    rw [npowRec]
    exact mul_mem ih (NonUnitalAlgebra.subset_adjoin ℝ (by simp))

/-- Power-associativity of `TauCeti.DivisionOctonionReal` via Artin's theorem. -/
scoped instance instNatPowAssocDivisionOctonionReal :
    NatPowAssoc TauCeti.DivisionOctonionReal where
  npow_add k n x := by
    induction n with
    | zero =>
      change x ^ (k + 0) = x ^ k * npowRec 0 x
      rw [add_zero, npowRec, mul_one]
    | succ n ih =>
      change npowRec (k + n + 1) x = x ^ k * npowRec (n + 1) x
      rw [npowRec, npowRec]
      change (x ^ (k + n)) * x = x ^ k * (x ^ n * x)
      rw [ih]
      exact TauCeti.CayleyDickson.mul_assoc_of_mem_adjoin
        (oct_pow_mem_adjoin x k) (oct_pow_mem_adjoin x n)
        (NonUnitalAlgebra.subset_adjoin ℝ (by simp))
  npow_zero x := by
    change npowRec 0 x = 1
    rw [npowRec]
  npow_one x := by
    change npowRec 1 x = x
    rw [npowRec, npowRec, one_mul]

/-- The square `x ^ 2` of a real division octonion is `x * x`. -/
@[scoped simp] theorem oct_pow_two (x : TauCeti.DivisionOctonionReal) : x ^ 2 = x * x := by
  rw [← one_add_one_eq_two, npow_add, npow_one]

/-- The cube `x ^ 3` of a real division octonion is `(x * x) * x`. -/
theorem oct_pow_three (x : TauCeti.DivisionOctonionReal) : x ^ 3 = (x * x) * x := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, npow_add, npow_one, oct_pow_two]

/-- Quadratic depression identity: substituting `x = y - Re(b)/2` eliminates the real part of the
linear coefficient `b` in `x ^ 2 + b * x + c`. -/
theorem oct_depress_quadratic (b c y : TauCeti.DivisionOctonionReal) :
    let r := octRe b / 2
    (y - octOfReal r) ^ 2 + b * (y - octOfReal r) + c =
      y ^ 2 + octIm b * y + (c - octOfReal r * (b - octOfReal r)) := by
  intro r
  dsimp only [r]
  ext <;> simp [-Quaternion.coe_div] <;> ring

/-- Decomposition of `x ^ 2 + octOfReal b * x + c` into its real and imaginary octonion
components when `b : ℝ`. -/
theorem oct_quadratic_real_b_eq (b : ℝ) (c x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + octOfReal b * x + c =
      octOfReal (octRe x ^ 2 - TauCeti.CayleyDickson.normSq (octIm x) +
        b * octRe x + octRe c) +
        ((2 * octRe x + b) • octIm x + octIm c) := by
  ext <;>
    simp [TauCeti.CayleyDickson.normSq_def, Quaternion.normSq_def', -Quaternion.coe_pow] <;>
    ring

/-- Characterization of solutions to `x ^ 2 + octOfReal b * x + c = 0` for `b : ℝ` as a coupled
system of real and imaginary equations. -/
theorem oct_quadratic_real_b_iff (b : ℝ) (c x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + octOfReal b * x + c = 0 ↔
      (octRe x ^ 2 - TauCeti.CayleyDickson.normSq (octIm x) +
        b * octRe x + octRe c = 0) ∧
        (2 * octRe x + b) • octIm x + octIm c = 0 := by
  rw [oct_quadratic_real_b_eq]
  apply octOfReal_add_eq_zero_iff
  simp

/-- Sum of a division octonion and its conjugate in terms of its real part. -/
theorem oct_add_star (x : TauCeti.DivisionOctonionReal) :
    x + star x = octOfReal (2 * octRe x) := by
  rw [TauCeti.CayleyDickson.self_add_star, TauCeti.CayleyDickson.trace_apply,
    octRe_fst_re, octOfReal_eq_smul_one]

/-- Sum of the conjugate of a division octonion and the octonion itself. -/
theorem star_add_oct (x : TauCeti.DivisionOctonionReal) :
    star x + x = octOfReal (2 * octRe x) := by
  rw [add_comm, oct_add_star]

/-- Product of a division octonion with its conjugate in terms of its norm squared. -/
theorem oct_mul_star (x : TauCeti.DivisionOctonionReal) :
    x * star x = octOfReal (TauCeti.CayleyDickson.normSq x) := by
  rw [TauCeti.CayleyDickson.self_mul_star, octOfReal_eq_smul_one]

/-- Product of the conjugate of a division octonion with the octonion itself. -/
theorem star_mul_oct (x : TauCeti.DivisionOctonionReal) :
    star x * x = octOfReal (TauCeti.CayleyDickson.normSq x) := by
  rw [TauCeti.CayleyDickson.star_mul_self, octOfReal_eq_smul_one]

/-- Rank-two quadratic equation `x ^ 2 - 2 Re(x) x + N(x) = 0` satisfied by every real division
octonion. -/
theorem oct_rank_two (x : TauCeti.DivisionOctonionReal) :
    x ^ 2 - octOfReal (2 * octRe x) * x + octOfReal (TauCeti.CayleyDickson.normSq x) = 0 := by
  rw [oct_pow_two, TauCeti.CayleyDickson.mul_self, TauCeti.CayleyDickson.trace_apply,
    octRe_fst_re, octOfReal_eq_smul_one, octOfReal_eq_smul_one, smul_mul_assoc, one_mul]
  abel

/-- Adding any real octonion to a nonzero pure imaginary octonion yields a nonzero octonion. -/
theorem oct_imag_add_octOfReal_ne_zero {b : TauCeti.DivisionOctonionReal}
    (hb : b.fst.re = 0) (hb0 : b ≠ 0) (T : ℝ) : b + octOfReal T ≠ 0 := by
  intro h
  rw [add_comm, octOfReal_add_eq_zero_iff hb] at h
  exact hb0 h.2

end Papers.arxiv_2012_15746
