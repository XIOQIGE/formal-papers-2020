module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Papers.arxiv_2012_11752.Section6Fourier

/-!
# Algebraic Fourier Blocks and Invertibility Certificates on $\mathcal{C}_5^4$

This module develops the exact $\mathbb{Z}[\alpha]/(\alpha^2 + \alpha - 1)$ arithmetic
($\alpha = 2\cos(2\pi/5)$), its ring homomorphisms to $\mathbb{C}$ (injective) and
$\mathbb{Z}/11\mathbb{Z}$ ($\alpha \mapsto 3$), the parity-factored 1D discrete Fourier kernels on
$\mathbb{Z}_5$, and the symmetry-reduced Fourier kernel matrices on the radius-$3$ ball $B_3$ in
$\mathcal{C}_5^4$ together with explicit $\mathbb{Z}/11\mathbb{Z}$ inverse certificates proving
invertibility of all $7$ symmetry blocks (of sizes $5, 10, 4, 8, 6, 7, 3$).

## Main declarations

- `Papers.arxiv_2012_11752.SSL.ZAlpha`, `zAlphaToZMod11`, `alphaC`, `zAlphaToComplex`,
  `zAlphaToComplex_injective`, `matMulCheck`, `eq_zero_of_mulVec_toComplex_eq_zero`,
  `eq_zero_of_mulVec_toComplex_cert`.
- `Papers.arxiv_2012_11752.SSL.kEven`, `kOdd`, `kProd`, `omega5`, `beta5`, `beta5_ne_zero`,
  `sum_zmod5_even`, `sum_zmod5_odd`.
- `Papers.arxiv_2012_11752.SSL.permSwap01`, `permSwap23`, `permSwap12`, `permPairSwap`.
- `Papers.arxiv_2012_11752.SSL.reps2`, `reps1p`, `reps1m`, `reps0ppp`, `reps0ppm`, `reps0pm`,
  `reps0mm`, `mat2`, `mat1p`, `mat1m`, `mat0ppp`, `mat0ppm`, `mat0pm`, `mat0mm`, and their
  `eq_zero_of_mulVec_block*` invertibility theorems.

## Source correspondence

Supports Section 6 (`hl_jfaa_2020.tex`, lines 724–725) of
Hogan–Lakey (`arXiv:2012.11752`), proving injectivity of $P$ on $\mathrm{range}(Q)$ in
`Section6Injectivity.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_11752.SSL

open Finset

/-! ### 1. The Algebraic Ring `Z[α] / (α^2 + α - 1)` and Homomorphisms -/

/-- Elements `a + b α` of the quadratic integer ring `ℤ[α] / (α^2 + α - 1)` where
`α = 2 cos(2π / 5)`. -/
@[ext]
structure ZAlpha : Type where
  /-- Rational integer part. -/
  a : ℤ
  /-- Coefficient of `α`. -/
  b : ℤ
  deriving DecidableEq

instance : Zero ZAlpha := ⟨⟨0, 0⟩⟩
instance : One ZAlpha := ⟨⟨1, 0⟩⟩
instance : Add ZAlpha := ⟨fun u v ↦ ⟨u.a + v.a, u.b + v.b⟩⟩
instance : Neg ZAlpha := ⟨fun u ↦ ⟨-u.a, -u.b⟩⟩
instance : Sub ZAlpha := ⟨fun u v ↦ ⟨u.a - v.a, u.b - v.b⟩⟩
instance : Mul ZAlpha :=
  ⟨fun u v ↦ ⟨u.a * v.a + u.b * v.b, u.a * v.b + u.b * v.a - u.b * v.b⟩⟩

private lemma zAlpha_zero_a : (0 : ZAlpha).a = 0 := rfl
private lemma zAlpha_zero_b : (0 : ZAlpha).b = 0 := rfl
private lemma zAlpha_one_a : (1 : ZAlpha).a = 1 := rfl
private lemma zAlpha_one_b : (1 : ZAlpha).b = 0 := rfl
private lemma zAlpha_add_a (u v : ZAlpha) : (u + v).a = u.a + v.a := rfl
private lemma zAlpha_add_b (u v : ZAlpha) : (u + v).b = u.b + v.b := rfl
private lemma zAlpha_neg_a (u : ZAlpha) : (-u).a = -u.a := rfl
private lemma zAlpha_neg_b (u : ZAlpha) : (-u).b = -u.b := rfl
private lemma zAlpha_sub_a (u v : ZAlpha) : (u - v).a = u.a - v.a := rfl
private lemma zAlpha_sub_b (u v : ZAlpha) : (u - v).b = u.b - v.b := rfl
private lemma zAlpha_mul_a (u v : ZAlpha) : (u * v).a = u.a * v.a + u.b * v.b := rfl
private lemma zAlpha_mul_b (u v : ZAlpha) :
    (u * v).b = u.a * v.b + u.b * v.a - u.b * v.b := rfl

instance : CommRing ZAlpha where
  add_assoc x y z := by
    ext <;> simp only [zAlpha_add_a, zAlpha_add_b] <;> ring
  zero_add x := by
    ext <;> simp only [zAlpha_add_a, zAlpha_add_b, zAlpha_zero_a, zAlpha_zero_b] <;> ring
  add_zero x := by
    ext <;> simp only [zAlpha_add_a, zAlpha_add_b, zAlpha_zero_a, zAlpha_zero_b] <;> ring
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel x := by
    ext <;>
      simp only [zAlpha_add_a, zAlpha_add_b, zAlpha_neg_a, zAlpha_neg_b,
        zAlpha_zero_a, zAlpha_zero_b] <;> ring
  add_comm x y := by
    ext <;> simp only [zAlpha_add_a, zAlpha_add_b] <;> ring
  sub_eq_add_neg x y := by
    ext <;>
      simp only [zAlpha_sub_a, zAlpha_sub_b, zAlpha_add_a, zAlpha_add_b,
        zAlpha_neg_a, zAlpha_neg_b] <;> ring
  left_distrib x y z := by
    ext <;> simp only [zAlpha_mul_a, zAlpha_mul_b, zAlpha_add_a, zAlpha_add_b] <;> ring
  right_distrib x y z := by
    ext <;> simp only [zAlpha_mul_a, zAlpha_mul_b, zAlpha_add_a, zAlpha_add_b] <;> ring
  zero_mul x := by
    ext <;> simp only [zAlpha_mul_a, zAlpha_mul_b, zAlpha_zero_a, zAlpha_zero_b] <;> ring
  mul_zero x := by
    ext <;> simp only [zAlpha_mul_a, zAlpha_mul_b, zAlpha_zero_a, zAlpha_zero_b] <;> ring
  mul_assoc x y z := by
    ext <;> simp only [zAlpha_mul_a, zAlpha_mul_b] <;> ring
  one_mul x := by
    ext <;> simp only [zAlpha_mul_a, zAlpha_mul_b, zAlpha_one_a, zAlpha_one_b] <;> ring
  mul_one x := by
    ext <;> simp only [zAlpha_mul_a, zAlpha_mul_b, zAlpha_one_a, zAlpha_one_b] <;> ring
  mul_comm x y := by
    ext <;> simp only [zAlpha_mul_a, zAlpha_mul_b] <;> ring

/-- Reduction homomorphism `ℤ[α]/(α^2 + α - 1) →+* ZMod 11` sending `α ↦ 3`
(`3^2 + 3 - 1 = 11 ≡ 0`). -/
def zAlphaToZMod11 : ZAlpha →+* ZMod 11 where
  toFun u := (u.a : ZMod 11) + 3 * (u.b : ZMod 11)
  map_one' := by simp [zAlpha_one_a, zAlpha_one_b]
  map_mul' u v := by
    rw [zAlpha_mul_a, zAlpha_mul_b]
    push_cast
    have h11 : ((11 : ℤ) : ZMod 11) = 0 := by decide
    linear_combination -(u.b : ZMod 11) * (v.b : ZMod 11) * h11
  map_zero' := by simp [zAlpha_zero_a, zAlpha_zero_b]
  map_add' u v := by rw [zAlpha_add_a, zAlpha_add_b]; push_cast; ring

/-- The primitive fifth root `ω_5 = exp(-2π i / 5)`. -/
noncomputable def omega5 : ℂ := Complex.exp (-(2 * Real.pi * Complex.I / 5))

/-- Odd 1D Fourier scale factor `β_5 = ω_5 - ω_5⁻¹ = -2 i sin(2π / 5)`. -/
noncomputable def beta5 : ℂ := omega5 - omega5⁻¹

/-- Real algebraic generator `α = 2 cos(2π / 5)` inside `ℂ`. -/
noncomputable def alphaC : ℂ := 2 * Complex.cos (2 * Real.pi / 5)

lemma omega5_pow_five : omega5 ^ 5 = 1 := by
  rw [omega5, ← Complex.exp_nat_mul]
  exact Complex.exp_eq_one_iff.mpr ⟨-1, by push_cast; ring⟩

lemma omega5_ne_zero : omega5 ≠ 0 := Complex.exp_ne_zero _

lemma omega5_ne_one : omega5 ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [omega5, Complex.exp_re] at hre
  have him0 : (-(2 * Real.pi * Complex.I / 5)).re = 0 := by simp
  have him : (-(2 * Real.pi * Complex.I / 5)).im = -(2 * Real.pi / 5) := by simp
  rw [him0, Real.exp_zero, one_mul, him, Real.cos_neg, Complex.one_re] at hre
  have hlt : Real.cos (2 * Real.pi / 5) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
  rw [Real.cos_zero] at hlt
  linarith

/-- Nonvanishing of the odd Fourier factor `β_5 = ω_5 - ω_5⁻¹`. -/
theorem beta5_ne_zero : beta5 ≠ 0 := by
  rw [beta5, sub_ne_zero]
  intro h
  have h2 : omega5 ^ 2 = 1 := by
    calc omega5 ^ 2 = omega5 * omega5 := by ring
      _ = omega5 * omega5⁻¹ := by nth_rw 2 [h]
      _ = 1 := mul_inv_cancel₀ omega5_ne_zero
  have h5 := omega5_pow_five
  have h1 : omega5 = 1 := by
    calc omega5 = omega5 * (omega5 ^ 2) ^ 2 := by rw [h2]; ring
      _ = omega5 ^ 5 := by ring
      _ = 1 := h5
  exact omega5_ne_one h1

lemma omega5_add_inv : omega5 + omega5⁻¹ = alphaC := by
  have hp : -(2 * Real.pi * Complex.I / 5) = -((2 * Real.pi / 5 : ℂ) * Complex.I) := by ring
  rw [omega5, ← Complex.exp_neg, hp, neg_neg, alphaC, Complex.cos]
  ring_nf

/-- `α = 2 cos(2π / 5)` satisfies `α^2 + α - 1 = 0`. -/
theorem alphaC_sq_add_sub : alphaC ^ 2 + alphaC - 1 = 0 := by
  have hgeom := mul_geom_sum omega5 5
  rw [omega5_pow_five, sub_self, mul_eq_zero] at hgeom
  have hsum : ∑ i ∈ Finset.range 5, omega5 ^ i = 0 :=
    hgeom.resolve_left (sub_ne_zero.mpr omega5_ne_one)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h0 := omega5_ne_zero
  have hi2 : omega5⁻¹ ^ 2 = omega5 ^ 3 := by
    calc omega5⁻¹ ^ 2 = omega5⁻¹ ^ 2 * omega5 ^ 5 := by rw [omega5_pow_five, mul_one]
      _ = (omega5 * omega5⁻¹) ^ 2 * omega5 ^ 3 := by ring
      _ = omega5 ^ 3 := by rw [mul_inv_cancel₀ h0]; ring
  have hi1 : omega5⁻¹ = omega5 ^ 4 := by
    calc omega5⁻¹ = omega5⁻¹ * omega5 ^ 5 := by rw [omega5_pow_five, mul_one]
      _ = (omega5 * omega5⁻¹) * omega5 ^ 4 := by ring
      _ = omega5 ^ 4 := by rw [mul_inv_cancel₀ h0]; ring
  rw [← omega5_add_inv]
  calc (omega5 + omega5⁻¹) ^ 2 + (omega5 + omega5⁻¹) - 1
      = omega5 ^ 2 + 2 * (omega5 * omega5⁻¹) + omega5⁻¹ ^ 2 + omega5 + omega5⁻¹ - 1 := by ring
    _ = 1 + omega5 + omega5 ^ 2 + omega5⁻¹ ^ 2 + omega5⁻¹ := by
        rw [mul_inv_cancel₀ h0]; ring
    _ = omega5 ^ 0 + omega5 ^ 1 + omega5 ^ 2 + omega5 ^ 3 + omega5 ^ 4 := by
        rw [hi2, hi1]; ring
    _ = 0 := hsum

/-- Canonical embedding `ℤ[α]/(α^2 + α - 1) →+* ℂ` sending `α ↦ 2 cos(2π / 5)`. -/
noncomputable def zAlphaToComplex : ZAlpha →+* ℂ where
  toFun u := (u.a : ℂ) + (u.b : ℂ) * alphaC
  map_one' := by simp [zAlpha_one_a, zAlpha_one_b]
  map_mul' u v := by
    rw [zAlpha_mul_a, zAlpha_mul_b]
    push_cast
    linear_combination -(u.b : ℂ) * (v.b : ℂ) * alphaC_sq_add_sub
  map_zero' := by simp [zAlpha_zero_a, zAlpha_zero_b]
  map_add' u v := by rw [zAlpha_add_a, zAlpha_add_b]; push_cast; ring

@[simp] theorem zAlphaToComplex_mk (a b : ℤ) :
    zAlphaToComplex ⟨a, b⟩ = (a : ℂ) + (b : ℂ) * alphaC := by
  dsimp [zAlphaToComplex]

private lemma int_norm_descent (a b : ℤ) (h : a ^ 2 - a * b - b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  suffices hs : ∀ n : ℕ, ∀ x y : ℤ, x.natAbs + y.natAbs ≤ n →
      x ^ 2 - x * y - y ^ 2 = 0 → x = 0 ∧ y = 0 from hs (a.natAbs + b.natAbs) a b le_rfl h
  intro n
  induction n with
  | zero => intro x y hle _; omega
  | succ n ih =>
    intro x y hle hxy
    by_cases hx0 : x = 0
    · subst hx0
      have hy2 : y ^ 2 = 0 := by linarith
      exact ⟨rfl, sq_eq_zero_iff.mp hy2⟩
    · have hmod : ((x ^ 2 - x * y - y ^ 2 : ℤ) : ZMod 2) = 0 := by rw [hxy, Int.cast_zero]
      have heven : 2 ∣ x ∧ 2 ∣ y := by
        have hz (z : ℤ) : (z : ZMod 2) = 0 ∨ (z : ZMod 2) = 1 := by
          rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (z : ZMod 2) with ht | ht
          · exact Or.inl ht
          · exact Or.inr ht
        have h2 (z : ℤ) (h : (z : ZMod 2) = 0) : 2 ∣ z := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp h
          exact_mod_cast this
        rcases hz x with hxz | hxz <;> rcases hz y with hyz | hyz
        · exact ⟨h2 x hxz, h2 y hyz⟩
        · exfalso; push_cast at hmod; rw [hxz, hyz] at hmod; revert hmod; decide
        · exfalso; push_cast at hmod; rw [hxz, hyz] at hmod; revert hmod; decide
        · exfalso; push_cast at hmod; rw [hxz, hyz] at hmod; revert hmod; decide
      obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := heven
      have hxy' : x' ^ 2 - x' * y' - y' ^ 2 = 0 := by linarith
      have hlt : x'.natAbs + y'.natAbs ≤ n := by omega
      obtain ⟨rx, ry⟩ := ih x' y' hlt hxy'
      omega

/-- Injectivity of `zAlphaToComplex : ZAlpha →+* ℂ`. -/
theorem zAlphaToComplex_injective : Function.Injective zAlphaToComplex := by
  intro u v huv
  have hsub : zAlphaToComplex (u - v) = 0 := by
    rw [zAlphaToComplex.map_sub, huv, sub_self]
  set w := u - v
  have hw0 : (w.a : ℂ) + (w.b : ℂ) * alphaC = 0 := hsub
  have hwconj : zAlphaToComplex w * zAlphaToComplex ⟨w.a - w.b, -w.b⟩ = 0 := by
    dsimp [zAlphaToComplex]; rw [hw0, zero_mul]
  have hnormC : ((w.a ^ 2 - w.a * w.b - w.b ^ 2 : ℤ) : ℂ) = 0 := by
    have hcalc : zAlphaToComplex w * zAlphaToComplex ⟨w.a - w.b, -w.b⟩ =
        ((w.a ^ 2 - w.a * w.b - w.b ^ 2 : ℤ) : ℂ) := by
      dsimp [zAlphaToComplex]; push_cast
      linear_combination -(w.b : ℂ) * (w.b : ℂ) * alphaC_sq_add_sub
    rwa [hcalc] at hwconj
  have hnormZ : w.a ^ 2 - w.a * w.b - w.b ^ 2 = 0 := Int.cast_eq_zero.mp hnormC
  obtain ⟨ha, hb⟩ := int_norm_descent w.a w.b hnormZ
  have hw_zero : w = 0 := ZAlpha.ext (ha.trans zAlpha_zero_a.symm) (hb.trans zAlpha_zero_b.symm)
  exact sub_eq_zero.mp hw_zero

private def sumFinZMod11 : {n : ℕ} → (Fin n → ZMod 11) → ZMod 11
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinZMod11 (fun i ↦ f i.succ)

private lemma sumFinZMod11_eq_sum : ∀ {n : ℕ} (f : Fin n → ZMod 11),
    sumFinZMod11 f = ∑ i : Fin n, f i
  | 0, f => by simp [sumFinZMod11]
  | _ + 1, f => by rw [sumFinZMod11, Fin.sum_univ_succ, sumFinZMod11_eq_sum]

private def forallFinBool : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => p 0 && forallFinBool (fun i ↦ p i.succ)

private lemma forallFinBool_eq_true : ∀ {n : ℕ} {p : Fin n → Bool},
    forallFinBool p = true ↔ ∀ i : Fin n, p i = true
  | 0, p => by simp [forallFinBool]
  | _ + 1, p => by
    simp only [forallFinBool, Bool.and_eq_true, Fin.forall_fin_succ]
    rw [forallFinBool_eq_true]

/-- Decidable check that `A * B = 1` over `ZMod 11`. -/
def matMulCheck {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 11)) : Bool :=
  forallFinBool fun i ↦ forallFinBool fun j ↦
    decide (sumFinZMod11 (fun k ↦ A i k * B k j) = if i = j then 1 else 0)

private lemma mul_eq_one_of_matMulCheck {n : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod 11)}
    (h : matMulCheck A B = true) : A * B = 1 := by
  rw [matMulCheck, forallFinBool_eq_true] at h
  ext i j
  have hij := of_decide_eq_true (forallFinBool_eq_true.mp (h i) j)
  simpa [sumFinZMod11_eq_sum, Matrix.mul_apply, Matrix.one_apply] using hij

/-- If `M` over `ZAlpha` has a right inverse `U` modulo `11`, then
`Matrix.mulVec (M.map zAlphaToComplex) c = 0` forces `c = 0`. -/
theorem eq_zero_of_mulVec_toComplex_eq_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ZAlpha) (U : Matrix (Fin n) (Fin n) (ZMod 11))
    (hinv : matMulCheck (M.map zAlphaToZMod11) U = true)
    {c : Fin n → ℂ} (hc : Matrix.mulVec (M.map zAlphaToComplex) c = 0) : c = 0 := by
  have hmul : M.map zAlphaToZMod11 * U = 1 := mul_eq_one_of_matMulCheck hinv
  have hdet11 : (M.map zAlphaToZMod11).det * U.det = (1 : ZMod 11) := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hdet11_ne : zAlphaToZMod11 M.det ≠ 0 := by
    intro h0
    have hmap : (M.map zAlphaToZMod11).det = zAlphaToZMod11 M.det := by
      simpa using (RingHom.map_det zAlphaToZMod11 M).symm
    rw [hmap, h0, zero_mul] at hdet11
    exact absurd hdet11 (by decide)
  have hdet_ne : M.det ≠ 0 := fun h ↦ hdet11_ne (by rw [h]; exact zAlphaToZMod11.map_zero)
  have hdetC_ne : (M.map zAlphaToComplex).det ≠ 0 := by
    have hmap : (M.map zAlphaToComplex).det = zAlphaToComplex M.det := by
      simpa using (RingHom.map_det zAlphaToComplex M).symm
    rw [hmap]
    intro h0
    exact hdet_ne (zAlphaToComplex_injective (h0.trans zAlphaToComplex.map_zero.symm))
  exact Matrix.eq_zero_of_mulVec_eq_zero hdetC_ne hc

/-- Certified variant factoring the modulo-`11` matrix reduction `M11` before checking
`M11 * U = 1`. -/
theorem eq_zero_of_mulVec_toComplex_cert {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ZAlpha) (M11 U : Matrix (Fin n) (Fin n) (ZMod 11))
    (hmap : ∀ i j : Fin n, zAlphaToZMod11 (M i j) = M11 i j)
    (hinv : matMulCheck M11 U = true)
    {c : Fin n → ℂ} (hc : Matrix.mulVec (M.map zAlphaToComplex) c = 0) : c = 0 := by
  have hmat : M.map zAlphaToZMod11 = M11 := Matrix.ext hmap
  have hmul : M.map zAlphaToZMod11 * U = 1 := by
    rw [hmat]; exact mul_eq_one_of_matMulCheck hinv
  have hdet11 : (M.map zAlphaToZMod11).det * U.det = (1 : ZMod 11) := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hdet11_ne : zAlphaToZMod11 M.det ≠ 0 := by
    intro h0
    have hd : (M.map zAlphaToZMod11).det = zAlphaToZMod11 M.det := by
      simpa using (RingHom.map_det zAlphaToZMod11 M).symm
    rw [hd, h0, zero_mul] at hdet11
    exact absurd hdet11 (by decide)
  have hdet_ne : M.det ≠ 0 := fun h ↦ hdet11_ne (by rw [h]; exact zAlphaToZMod11.map_zero)
  have hdetC_ne : (M.map zAlphaToComplex).det ≠ 0 := by
    have hd : (M.map zAlphaToComplex).det = zAlphaToComplex M.det := by
      simpa using (RingHom.map_det zAlphaToComplex M).symm
    rw [hd]
    intro h0
    exact hdet_ne (zAlphaToComplex_injective (h0.trans zAlphaToComplex.map_zero.symm))
  exact Matrix.eq_zero_of_mulVec_eq_zero hdetC_ne hc

/-! ### 2. Parity-Factored 1D Fourier Kernels on `ZMod 5` -/

/-- Even 1D Fourier kernel over `ZAlpha` for canonical representatives `x, y ∈ {0, 1, 2}`. -/
def kEven (x y : ZMod 5) : ZAlpha :=
  if y = 0 then ⟨1, 0⟩
  else if x = 0 then ⟨2, 0⟩
  else if x = y then ⟨0, 1⟩
  else ⟨-1, -1⟩

/-- Odd 1D Fourier kernel over `ZAlpha` (divided by `β_5`) for `x, y ∈ {1, 2}`. -/
def kOdd (x y : ZMod 5) : ZAlpha :=
  if x = 1 ∧ y = 1 then ⟨1, 0⟩
  else if x = 2 ∧ y = 2 then ⟨-1, 0⟩
  else ⟨0, 1⟩

/-- Four-dimensional parity-factored Fourier kernel over `ZAlpha` with `w` odd coordinates. -/
def kProd (w : ℕ) (u v : Fin 4 → ZMod 5) : ZAlpha :=
  (if (0 : ℕ) < w then kOdd (u 0) (v 0) else kEven (u 0) (v 0)) *
  (if (1 : ℕ) < w then kOdd (u 1) (v 1) else kEven (u 1) (v 1)) *
  (if (2 : ℕ) < w then kOdd (u 2) (v 2) else kEven (u 2) (v 2)) *
  (if (3 : ℕ) < w then kOdd (u 3) (v 3) else kEven (u 3) (v 3))

theorem kProd_eq_prod (w : ℕ) (u v : Fin 4 → ZMod 5) :
    kProd w u v = ∏ j : Fin 4, if j.val < w then kOdd (u j) (v j) else kEven (u j) (v j) := by
  rw [kProd, Fin.prod_univ_four]; rfl

theorem kProd_w3_self : kProd 3 ![1, 1, 1, 0] ![1, 1, 1, 0] = 1 := by decide

private lemma zmod5_univ_eq :
    (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide

private lemma star_exp_zmod5 (a b : ZMod 5) :
    star (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) * (b.val : ℂ)) / 5)) =
      omega5 ^ (a.val * b.val) := by
  rw [Complex.star_def, ← Complex.exp_conj, omega5, ← Complex.exp_nat_mul]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast, Nat.cast_mul]
  ring

private lemma omega5_pow_four : omega5 ^ 4 = omega5⁻¹ := by
  calc omega5 ^ 4 = omega5 ^ 4 * (omega5 * omega5⁻¹) := by
        rw [mul_inv_cancel₀ omega5_ne_zero, mul_one]
    _ = omega5 ^ 5 * omega5⁻¹ := by ring
    _ = omega5⁻¹ := by rw [omega5_pow_five, one_mul]

private lemma omega5_pow_three : omega5 ^ 3 = omega5⁻¹ ^ 2 := by
  calc omega5 ^ 3 = omega5 ^ 3 * (omega5 * omega5⁻¹) ^ 2 := by
        rw [mul_inv_cancel₀ omega5_ne_zero, one_pow, mul_one]
    _ = omega5 ^ 5 * omega5⁻¹ ^ 2 := by ring
    _ = omega5⁻¹ ^ 2 := by rw [omega5_pow_five, one_mul]

private lemma omega5_pow_six : omega5 ^ 6 = omega5 := by
  calc omega5 ^ 6 = omega5 ^ 5 * omega5 := by ring
    _ = omega5 := by rw [omega5_pow_five, one_mul]

private lemma omega5_pow_eight : omega5 ^ 8 = omega5⁻¹ ^ 2 := by
  calc omega5 ^ 8 = omega5 ^ 5 * omega5 ^ 3 := by ring
    _ = omega5⁻¹ ^ 2 := by rw [omega5_pow_five, one_mul, omega5_pow_three]

private lemma omega5_sq_add_inv_sq : omega5 ^ 2 + omega5⁻¹ ^ 2 = -1 - alphaC := by
  have h1 : (omega5 + omega5⁻¹) ^ 2 = omega5 ^ 2 + 2 + omega5⁻¹ ^ 2 := by
    have h0 := omega5_ne_zero
    calc (omega5 + omega5⁻¹) ^ 2 = omega5 ^ 2 + 2 * (omega5 * omega5⁻¹) + omega5⁻¹ ^ 2 := by ring
      _ = omega5 ^ 2 + 2 + omega5⁻¹ ^ 2 := by rw [mul_inv_cancel₀ h0]; ring
  rw [omega5_add_inv] at h1
  linear_combination -h1 + alphaC_sq_add_sub

private lemma omega5_sq_sub_inv_sq : omega5 ^ 2 - omega5⁻¹ ^ 2 = alphaC * beta5 := by
  rw [← omega5_add_inv, beta5]; ring

private lemma kEven_0_0 : kEven 0 0 = ⟨1, 0⟩ := by decide
private lemma kEven_0_1 : kEven 0 1 = ⟨2, 0⟩ := by decide
private lemma kEven_0_2 : kEven 0 2 = ⟨2, 0⟩ := by decide
private lemma kEven_1_0 : kEven 1 0 = ⟨1, 0⟩ := by decide
private lemma kEven_1_1 : kEven 1 1 = ⟨0, 1⟩ := by decide
private lemma kEven_1_2 : kEven 1 2 = ⟨-1, -1⟩ := by decide
private lemma kEven_2_0 : kEven 2 0 = ⟨1, 0⟩ := by decide
private lemma kEven_2_1 : kEven 2 1 = ⟨-1, -1⟩ := by decide
private lemma kEven_2_2 : kEven 2 2 = ⟨0, 1⟩ := by decide
private lemma kOdd_1_1 : kOdd 1 1 = ⟨1, 0⟩ := by decide
private lemma kOdd_1_2 : kOdd 1 2 = ⟨0, 1⟩ := by decide
private lemma kOdd_2_1 : kOdd 2 1 = ⟨0, 1⟩ := by decide
private lemma kOdd_2_2 : kOdd 2 2 = ⟨-1, 0⟩ := by decide

/-- Even 1D sum reduction on `ZMod 5` for `x ∈ {0, 1, 2}`. -/
theorem sum_zmod5_even {h : ZMod 5 → ℂ} (heven : ∀ y : ZMod 5, h (-y) = h y)
    {x : ZMod 5} (hx : x = 0 ∨ x = 1 ∨ x = 2) :
    (∑ y : ZMod 5, h y *
      star (Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) * (y.val : ℂ)) / 5))) =
      h 0 * zAlphaToComplex (kEven x 0) +
      h 1 * zAlphaToComplex (kEven x 1) +
      h 2 * zAlphaToComplex (kEven x 2) := by
  simp_rw [star_exp_zmod5]
  rw [zmod5_univ_eq]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
    show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
    show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
    show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
    show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
    or_self, not_false_eq_true]
  have h4 : h 4 = h 1 := by rw [show (4 : ZMod 5) = -1 by decide, heven 1]
  have h3 : h 3 = h 2 := by rw [show (3 : ZMod 5) = -2 by decide, heven 2]
  rw [h4, h3]
  rcases hx with rfl | rfl | rfl
  · rw [kEven_0_0, kEven_0_1, kEven_0_2]
    simp [show (0 : ZMod 5).val = 0 by decide]
    ring
  · rw [kEven_1_0, kEven_1_1, kEven_1_2]
    simp only [zAlphaToComplex_mk, show (0 : ZMod 5).val = 0 by decide,
      show (1 : ZMod 5).val = 1 by decide, show (2 : ZMod 5).val = 2 by decide,
      show (3 : ZMod 5).val = 3 by decide, show (4 : ZMod 5).val = 4 by decide,
      mul_zero, mul_one, one_mul, pow_zero, pow_one, Int.cast_zero, Int.cast_one, Int.cast_neg,
      zero_add, neg_mul, omega5_pow_three, omega5_pow_four]
    have ha := omega5_add_inv
    have hb := omega5_sq_add_inv_sq
    linear_combination h 1 * ha + h 2 * hb
  · rw [kEven_2_0, kEven_2_1, kEven_2_2]
    simp only [zAlphaToComplex_mk, show (0 : ZMod 5).val = 0 by decide,
      show (1 : ZMod 5).val = 1 by decide, show (2 : ZMod 5).val = 2 by decide,
      show (3 : ZMod 5).val = 3 by decide, show (4 : ZMod 5).val = 4 by decide,
      mul_zero, pow_zero, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_add, neg_mul]
    rw [show (2 * 1 : ℕ) = 2 by rfl, show (2 * 2 : ℕ) = 4 by rfl,
      show (2 * 3 : ℕ) = 6 by rfl, show (2 * 4 : ℕ) = 8 by rfl,
      omega5_pow_four, omega5_pow_six, omega5_pow_eight]
    have ha := omega5_add_inv
    have hb := omega5_sq_add_inv_sq
    linear_combination h 1 * hb + h 2 * ha

/-- Odd 1D sum reduction on `ZMod 5` for `x ∈ {1, 2}`. -/
theorem sum_zmod5_odd {h : ZMod 5 → ℂ} (hodd : ∀ y : ZMod 5, h (-y) = -h y)
    {x : ZMod 5} (hx : x = 1 ∨ x = 2) :
    (∑ y : ZMod 5, h y *
      star (Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) * (y.val : ℂ)) / 5))) =
      beta5 * (h 1 * zAlphaToComplex (kOdd x 1) + h 2 * zAlphaToComplex (kOdd x 2)) := by
  simp_rw [star_exp_zmod5]
  rw [zmod5_univ_eq]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
    show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
    show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
    show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
    show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
    or_self, not_false_eq_true]
  have h0 : h 0 = 0 := by
    have hz : h (-0) = -h 0 := hodd 0
    rw [neg_zero] at hz
    linear_combination (1 / 2 : ℂ) * hz
  have h4 : h 4 = -h 1 := by rw [show (4 : ZMod 5) = -1 by decide, hodd 1]
  have h3 : h 3 = -h 2 := by rw [show (3 : ZMod 5) = -2 by decide, hodd 2]
  rw [h0, h4, h3, zero_mul, zero_add]
  rcases hx with rfl | rfl
  · rw [kOdd_1_1, kOdd_1_2]
    simp only [zAlphaToComplex_mk, show (1 : ZMod 5).val = 1 by decide,
      show (2 : ZMod 5).val = 2 by decide, show (3 : ZMod 5).val = 3 by decide,
      show (4 : ZMod 5).val = 4 by decide, one_mul, pow_one, Int.cast_one, Int.cast_zero,
      zero_add, omega5_pow_three, omega5_pow_four]
    have hs1 : omega5 - omega5⁻¹ = beta5 := rfl
    have hs2 : omega5 ^ 2 - omega5⁻¹ ^ 2 = alphaC * beta5 := omega5_sq_sub_inv_sq
    linear_combination h 1 * hs1 + h 2 * hs2
  · rw [kOdd_2_1, kOdd_2_2]
    simp only [zAlphaToComplex_mk, show (1 : ZMod 5).val = 1 by decide,
      show (2 : ZMod 5).val = 2 by decide, show (3 : ZMod 5).val = 3 by decide,
      show (4 : ZMod 5).val = 4 by decide, mul_one, Int.cast_zero, Int.cast_neg, Int.cast_one,
      zero_add]
    rw [show (2 * 2 : ℕ) = 4 by rfl, show (2 * 3 : ℕ) = 6 by rfl, show (2 * 4 : ℕ) = 8 by rfl,
      omega5_pow_four, omega5_pow_six, omega5_pow_eight]
    have hs1 : omega5 - omega5⁻¹ = beta5 := rfl
    have hs2 : omega5 ^ 2 - omega5⁻¹ ^ 2 = alphaC * beta5 := omega5_sq_sub_inv_sq
    linear_combination h 1 * hs2 - h 2 * hs1

/-! ### 3. Canonical Coordinates and Coordinate Permutations -/

/-- Transposition swapping coordinates `0` and `1`. -/
@[expose] def permSwap01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1

theorem permSwap01_def : permSwap01 = Equiv.swap 0 1 := by rfl

/-- Transposition swapping coordinates `2` and `3`. -/
@[expose] def permSwap23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3

theorem permSwap23_def : permSwap23 = Equiv.swap 2 3 := by rfl

/-- Transposition swapping coordinates `1` and `2`. -/
@[expose] def permSwap12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- Involution swapping `(0, 1)` with `(2, 3)`. -/
@[expose] def permPairSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

/-! ### 4. Explicit Symmetry Block Representatives and Invertibility Certificates -/

/-- Orbit representatives for block `w = 2` (size `5`). -/
@[expose] def reps2 : Fin 5 → (Fin 4 → ZMod 5) :=
  ![![1, 1, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, 0], ![1, 2, 0, 0], ![2, 1, 0, 0]]

/-- Block `w = 2` Fourier matrix (`5 × 5`) over `ZAlpha`. -/
def mat2 : Matrix (Fin 5) (Fin 5) ZAlpha :=
  Matrix.of fun i j ↦ kProd 2 (reps2 i) (reps2 j)

theorem mat2_apply (i j : Fin 5) : mat2 i j = kProd 2 (reps2 i) (reps2 j) := by rfl

private def inv2Mod11 : Matrix (Fin 5) (Fin 5) (ZMod 11) :=
  Matrix.of fun i j ↦
    (![![1, 9, 9, 8, 8], ![10, 1, 0, 0, 0], ![10, 0, 1, 0, 0],
       ![8, 0, 0, 1, 0], ![8, 0, 0, 0, 1]] : Fin 5 → Fin 5 → ZMod 11) i j

/-- Non-singularity of the `w = 2` (`5 × 5`) block over `ℂ`. -/
theorem eq_zero_of_mulVec_block2 {c : Fin 5 → ℂ}
    (hc : Matrix.mulVec (mat2.map zAlphaToComplex) c = 0) : c = 0 :=
  eq_zero_of_mulVec_toComplex_eq_zero mat2 inv2Mod11 (by decide) hc

/-- Orbit representatives for block `w = 1, +` (size `10`). -/
@[expose] def reps1p : Fin 10 → (Fin 4 → ZMod 5) :=
  ![![1, 0, 0, 0], ![1, 0, 0, 1], ![1, 0, 0, 2], ![1, 0, 1, 0], ![1, 0, 1, 1],
    ![1, 0, 2, 0], ![1, 1, 1, 0], ![2, 0, 0, 0], ![2, 0, 0, 1], ![2, 0, 1, 0]]

/-- Block `w = 1, +` Fourier matrix (`10 × 10`) over `ZAlpha`. -/
def mat1p : Matrix (Fin 10) (Fin 10) ZAlpha :=
  Matrix.of fun i j ↦
    let v := reps1p j
    let v' := v ∘ permSwap12
    if v' = v then kProd 1 (reps1p i) v else kProd 1 (reps1p i) v + kProd 1 (reps1p i) v'

theorem mat1p_apply (i j : Fin 10) :
    mat1p i j =
      let v := reps1p j
      let v' := v ∘ permSwap12
      if v' = v then kProd 1 (reps1p i) v else kProd 1 (reps1p i) v + kProd 1 (reps1p i) v' := by
  rfl

private def mat1pMod11 : Matrix (Fin 10) (Fin 10) (ZMod 11) :=
  Matrix.of fun i j ↦
    (![![1, 2, 2, 4, 8, 4, 4, 3, 6, 1], ![1, 3, 7, 4, 1, 4, 4, 3, 9, 1],
       ![1, 7, 3, 4, 6, 4, 4, 3, 10, 1], ![1, 2, 2, 5, 10, 9, 6, 3, 6, 4],
       ![1, 3, 7, 5, 4, 9, 6, 3, 9, 4], ![1, 2, 2, 9, 7, 5, 3, 3, 6, 5],
       ![1, 2, 2, 6, 1, 3, 9, 3, 6, 7], ![3, 6, 6, 1, 2, 1, 1, 10, 9, 7],
       ![3, 9, 10, 1, 3, 1, 1, 10, 8, 7], ![3, 6, 6, 4, 8, 5, 7, 10, 9, 6]] :
      Fin 10 → Fin 10 → ZMod 11) i j

private def inv1pMod11 : Matrix (Fin 10) (Fin 10) (ZMod 11) :=
  Matrix.of fun i j ↦
    (![![1, 3, 7, 6, 8, 3, 4, 1, 6, 1], ![7, 7, 8, 4, 7, 0, 0, 3, 8, 0],
       ![9, 8, 5, 0, 0, 0, 0, 0, 0, 0], ![7, 2, 0, 9, 9, 8, 9, 3, 0, 8],
       ![1, 10, 0, 10, 1, 0, 0, 0, 0, 0], ![9, 0, 0, 8, 0, 5, 0, 0, 0, 0],
       ![1, 0, 0, 9, 0, 0, 1, 0, 0, 0], ![1, 6, 0, 1, 0, 0, 0, 7, 9, 7],
       ![3, 8, 0, 0, 0, 0, 0, 10, 1, 0], ![3, 0, 0, 8, 0, 0, 0, 10, 0, 1]] :
      Fin 10 → Fin 10 → ZMod 11) i j

/-- Non-singularity of the `w = 1, +` (`10 × 10`) block over `ℂ`. -/
theorem eq_zero_of_mulVec_block1p {c : Fin 10 → ℂ}
    (hc : Matrix.mulVec (mat1p.map zAlphaToComplex) c = 0) : c = 0 :=
  eq_zero_of_mulVec_toComplex_cert mat1p mat1pMod11 inv1pMod11
    (fun i ↦ by fin_cases i <;> decide) (by decide) hc

/-- Orbit representatives for block `w = 1, -` (size `4`). -/
@[expose] def reps1m : Fin 4 → (Fin 4 → ZMod 5) :=
  ![![1, 0, 1, 0], ![1, 0, 1, 1], ![1, 0, 2, 0], ![2, 0, 1, 0]]

/-- Block `w = 1, -` Fourier matrix (`4 × 4`) over `ZAlpha`. -/
def mat1m : Matrix (Fin 4) (Fin 4) ZAlpha :=
  Matrix.of fun i j ↦ kProd 1 (reps1m i) (reps1m j) - kProd 1 (reps1m i) (reps1m j ∘ permSwap12)

theorem mat1m_apply (i j : Fin 4) :
    mat1m i j = kProd 1 (reps1m i) (reps1m j) - kProd 1 (reps1m i) (reps1m j ∘ permSwap12) := by
  rfl

private def inv1mMod11 : Matrix (Fin 4) (Fin 4) (ZMod 11) :=
  Matrix.of fun i j ↦
    (![![5, 9, 8, 8], ![10, 1, 0, 0], ![8, 0, 5, 0], ![8, 0, 0, 1]] :
      Fin 4 → Fin 4 → ZMod 11) i j

/-- Non-singularity of the `w = 1, -` (`4 × 4`) block over `ℂ`. -/
theorem eq_zero_of_mulVec_block1m {c : Fin 4 → ℂ}
    (hc : Matrix.mulVec (mat1m.map zAlphaToComplex) c = 0) : c = 0 :=
  eq_zero_of_mulVec_toComplex_eq_zero mat1m inv1mMod11 (by decide) hc

/-- Orbit representatives for block `w = 0, +++` (size `8`). -/
@[expose] def reps0ppp : Fin 8 → (Fin 4 → ZMod 5) :=
  ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 2], ![0, 0, 1, 1],
    ![0, 0, 1, 2], ![0, 1, 0, 1], ![0, 1, 0, 2], ![0, 1, 1, 1]]

/-- Orbit of `v` under the commuting pair transpositions `permSwap01` and `permSwap23`. -/
@[expose] def orbitFinset0pp (v : Fin 4 → ZMod 5) : Finset (Fin 4 → ZMod 5) :=
  {v, v ∘ permSwap01, v ∘ permSwap23, v ∘ permSwap01 ∘ permSwap23}

theorem orbitFinset0pp_def (v : Fin 4 → ZMod 5) :
    orbitFinset0pp v = {v, v ∘ permSwap01, v ∘ permSwap23, v ∘ permSwap01 ∘ permSwap23} := by rfl

/-- Orbit of `v` under `permSwap01`, `permSwap23`, and `permPairSwap`. -/
@[expose] def orbitFinset0ppp (v : Fin 4 → ZMod 5) : Finset (Fin 4 → ZMod 5) :=
  orbitFinset0pp v ∪ orbitFinset0pp (v ∘ permPairSwap)

theorem orbitFinset0ppp_def (v : Fin 4 → ZMod 5) :
    orbitFinset0ppp v = orbitFinset0pp v ∪ orbitFinset0pp (v ∘ permPairSwap) := by rfl

/-- Block `w = 0, +++` Fourier matrix (`8 × 8`) over `ZAlpha`. -/
def mat0ppp : Matrix (Fin 8) (Fin 8) ZAlpha :=
  Matrix.of fun i j ↦ ∑ w ∈ orbitFinset0ppp (reps0ppp j), kProd 0 (reps0ppp i) w

theorem mat0ppp_apply (i j : Fin 8) :
    mat0ppp i j = ∑ w ∈ orbitFinset0ppp (reps0ppp j), kProd 0 (reps0ppp i) w := by rfl

private def orbitList0ppp : Fin 8 → List (Fin 4 → ZMod 5) :=
  ![[![0, 0, 0, 0]],
    [![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]],
    [![0, 0, 0, 2], ![0, 0, 2, 0], ![0, 2, 0, 0], ![2, 0, 0, 0]],
    [![0, 0, 1, 1], ![1, 1, 0, 0]],
    [![0, 0, 1, 2], ![0, 0, 2, 1], ![1, 2, 0, 0], ![2, 1, 0, 0]],
    [![0, 1, 0, 1], ![1, 0, 0, 1], ![0, 1, 1, 0], ![1, 0, 1, 0]],
    [![0, 1, 0, 2], ![1, 0, 0, 2], ![0, 1, 2, 0], ![1, 0, 2, 0],
     ![0, 2, 0, 1], ![2, 0, 0, 1], ![0, 2, 1, 0], ![2, 0, 1, 0]],
    [![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]]

private lemma orbitList0ppp_spec (j : Fin 8) :
    (orbitList0ppp j).toFinset = orbitFinset0ppp (reps0ppp j) ∧ (orbitList0ppp j).Nodup := by
  fin_cases j <;> decide

private def mat0pppFast : Matrix (Fin 8) (Fin 8) ZAlpha :=
  Matrix.of fun i j ↦ ((orbitList0ppp j).map (kProd 0 (reps0ppp i))).sum

private lemma mat0ppp_eq_fast : mat0ppp = mat0pppFast := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [mat0ppp, mat0pppFast, Matrix.of_apply]
  rw [← (orbitList0ppp_spec j).1, List.sum_toFinset _ (orbitList0ppp_spec j).2]

private def mat0pppMod11 : Matrix (Fin 8) (Fin 8) (ZMod 11) :=
  Matrix.of fun i j ↦
    (![![1, 8, 8, 8, 5, 5, 10, 10], ![1, 9, 2, 10, 6, 9, 1, 0],
       ![1, 2, 9, 7, 6, 3, 1, 4], ![1, 10, 7, 2, 6, 2, 3, 5],
       ![1, 3, 3, 3, 0, 7, 3, 3], ![1, 10, 7, 1, 7, 3, 2, 5],
       ![1, 3, 3, 9, 7, 1, 7, 3], ![1, 0, 1, 4, 7, 8, 3, 4]] :
      Fin 8 → Fin 8 → ZMod 11) i j

private def inv0pppMod11 : Matrix (Fin 8) (Fin 8) (ZMod 11) :=
  Matrix.of fun i j ↦
    (![![2, 0, 9, 1, 10, 2, 9, 1], ![0, 8, 2, 9, 2, 7, 4, 1],
       ![8, 2, 2, 6, 1, 1, 2, 0], ![7, 9, 6, 2, 5, 8, 0, 7],
       ![2, 1, 6, 8, 5, 0, 0, 0], ![7, 9, 6, 4, 0, 6, 5, 7],
       ![2, 1, 6, 0, 0, 8, 5, 0], ![10, 3, 0, 10, 0, 9, 0, 1]] :
      Fin 8 → Fin 8 → ZMod 11) i j

/-- Non-singularity of the `w = 0, +++` (`8 × 8`) block over `ℂ`. -/
theorem eq_zero_of_mulVec_block0ppp {c : Fin 8 → ℂ}
    (hc : Matrix.mulVec (mat0ppp.map zAlphaToComplex) c = 0) : c = 0 := by
  rw [mat0ppp_eq_fast] at hc
  exact eq_zero_of_mulVec_toComplex_cert mat0pppFast mat0pppMod11 inv0pppMod11
    (fun i ↦ by fin_cases i <;> decide) (by decide) hc

/-- Orbit representatives for block `w = 0, ++-` (size `6`). -/
@[expose] def reps0ppm : Fin 6 → (Fin 4 → ZMod 5) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 2], ![0, 0, 1, 1], ![0, 0, 1, 2], ![0, 1, 0, 2], ![0, 1, 1, 1]]

/-- Block `w = 0, ++-` Fourier matrix (`6 × 6`) over `ZAlpha`. -/
def mat0ppm : Matrix (Fin 6) (Fin 6) ZAlpha :=
  Matrix.of fun i j ↦
    (∑ w ∈ orbitFinset0pp (reps0ppm j), kProd 0 (reps0ppm i) w) -
    (∑ w ∈ orbitFinset0pp (reps0ppm j ∘ permPairSwap), kProd 0 (reps0ppm i) w)

theorem mat0ppm_apply (i j : Fin 6) :
    mat0ppm i j =
      (∑ w ∈ orbitFinset0pp (reps0ppm j), kProd 0 (reps0ppm i) w) -
      (∑ w ∈ orbitFinset0pp (reps0ppm j ∘ permPairSwap), kProd 0 (reps0ppm i) w) := by rfl

private def orbitList0ppmPos : Fin 6 → List (Fin 4 → ZMod 5) :=
  ![[![0, 0, 0, 1], ![0, 0, 1, 0]], [![0, 0, 0, 2], ![0, 0, 2, 0]], [![0, 0, 1, 1]],
    [![0, 0, 1, 2], ![0, 0, 2, 1]],
    [![0, 1, 0, 2], ![1, 0, 0, 2], ![0, 1, 2, 0], ![1, 0, 2, 0]],
    [![0, 1, 1, 1], ![1, 0, 1, 1]]]

private def orbitList0ppmNeg : Fin 6 → List (Fin 4 → ZMod 5) :=
  ![[![0, 1, 0, 0], ![1, 0, 0, 0]], [![0, 2, 0, 0], ![2, 0, 0, 0]], [![1, 1, 0, 0]],
    [![1, 2, 0, 0], ![2, 1, 0, 0]],
    [![0, 2, 0, 1], ![2, 0, 0, 1], ![0, 2, 1, 0], ![2, 0, 1, 0]],
    [![1, 1, 0, 1], ![1, 1, 1, 0]]]

private lemma orbitList0ppm_spec (j : Fin 6) :
    ((orbitList0ppmPos j).toFinset = orbitFinset0pp (reps0ppm j) ∧
      (orbitList0ppmPos j).Nodup) ∧
    ((orbitList0ppmNeg j).toFinset = orbitFinset0pp (reps0ppm j ∘ permPairSwap) ∧
      (orbitList0ppmNeg j).Nodup) := by
  fin_cases j <;> decide

private def mat0ppmFast : Matrix (Fin 6) (Fin 6) ZAlpha :=
  Matrix.of fun i j ↦
    ((orbitList0ppmPos j).map (kProd 0 (reps0ppm i))).sum -
    ((orbitList0ppmNeg j).map (kProd 0 (reps0ppm i))).sum

private lemma mat0ppm_eq_fast : mat0ppm = mat0ppmFast := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [mat0ppm, mat0ppmFast, Matrix.of_apply]
  have h := orbitList0ppm_spec j
  rw [← h.1.1, List.sum_toFinset _ h.1.2, ← h.2.1, List.sum_toFinset _ h.2.2]

private def inv0ppmMod11 : Matrix (Fin 6) (Fin 6) (ZMod 11) :=
  Matrix.of fun i j ↦
    (![![7, 8, 6, 2, 9, 4], ![8, 2, 6, 1, 2, 0], ![6, 6, 2, 5, 0, 7],
       ![1, 6, 8, 5, 0, 0], ![5, 6, 0, 0, 5, 0], ![1, 0, 10, 0, 0, 1]] :
      Fin 6 → Fin 6 → ZMod 11) i j

/-- Non-singularity of the `w = 0, ++-` (`6 × 6`) block over `ℂ`. -/
theorem eq_zero_of_mulVec_block0ppm {c : Fin 6 → ℂ}
    (hc : Matrix.mulVec (mat0ppm.map zAlphaToComplex) c = 0) : c = 0 := by
  rw [mat0ppm_eq_fast] at hc
  exact eq_zero_of_mulVec_toComplex_eq_zero mat0ppmFast inv0ppmMod11 (by decide) hc

/-- Orbit representatives for block `w = 0, +-` (size `7`). -/
@[expose] def reps0pm : Fin 7 → (Fin 4 → ZMod 5) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 2], ![0, 0, 1, 2], ![0, 1, 0, 1],
    ![0, 1, 0, 2], ![0, 2, 0, 1], ![1, 1, 0, 1]]

/-- Orbit of `v` under `permSwap01`. -/
@[expose] def orbitFinset01 (v : Fin 4 → ZMod 5) : Finset (Fin 4 → ZMod 5) :=
  {v, v ∘ permSwap01}

theorem orbitFinset01_def (v : Fin 4 → ZMod 5) :
    orbitFinset01 v = {v, v ∘ permSwap01} := by rfl

/-- Block `w = 0, +-` Fourier matrix (`7 × 7`) over `ZAlpha`. -/
def mat0pm : Matrix (Fin 7) (Fin 7) ZAlpha :=
  Matrix.of fun i j ↦
    (∑ w ∈ orbitFinset01 (reps0pm j), kProd 0 (reps0pm i) w) -
    (∑ w ∈ orbitFinset01 (reps0pm j ∘ permSwap23), kProd 0 (reps0pm i) w)

theorem mat0pm_apply (i j : Fin 7) :
    mat0pm i j =
      (∑ w ∈ orbitFinset01 (reps0pm j), kProd 0 (reps0pm i) w) -
      (∑ w ∈ orbitFinset01 (reps0pm j ∘ permSwap23), kProd 0 (reps0pm i) w) := by rfl

private def inv0pmMod11 : Matrix (Fin 7) (Fin 7) (ZMod 11) :=
  Matrix.of fun i j ↦
    (![![7, 8, 10, 1, 1, 3, 4], ![8, 2, 1, 1, 2, 0, 0], ![5, 6, 5, 0, 0, 0, 0],
       ![3, 3, 0, 2, 8, 8, 9], ![3, 6, 0, 8, 5, 0, 0], ![9, 0, 0, 8, 0, 5, 0],
       ![1, 0, 0, 9, 0, 0, 1]] : Fin 7 → Fin 7 → ZMod 11) i j

/-- Non-singularity of the `w = 0, +-` (`7 × 7`) block over `ℂ`. -/
theorem eq_zero_of_mulVec_block0pm {c : Fin 7 → ℂ}
    (hc : Matrix.mulVec (mat0pm.map zAlphaToComplex) c = 0) : c = 0 :=
  eq_zero_of_mulVec_toComplex_eq_zero mat0pm inv0pmMod11 (by decide) hc

/-- Orbit representatives for block `w = 0, --` (size `3`). -/
@[expose] def reps0mm : Fin 3 → (Fin 4 → ZMod 5) :=
  ![![0, 1, 0, 1], ![0, 1, 0, 2], ![0, 2, 0, 1]]

/-- Block `w = 0, --` Fourier matrix (`3 × 3`) over `ZAlpha`. -/
def mat0mm : Matrix (Fin 3) (Fin 3) ZAlpha :=
  Matrix.of fun i j ↦
    kProd 0 (reps0mm i) (reps0mm j) -
    kProd 0 (reps0mm i) (reps0mm j ∘ permSwap01) -
    kProd 0 (reps0mm i) (reps0mm j ∘ permSwap23) +
    kProd 0 (reps0mm i) (reps0mm j ∘ permSwap01 ∘ permSwap23)

theorem mat0mm_apply (i j : Fin 3) :
    mat0mm i j =
      kProd 0 (reps0mm i) (reps0mm j) -
      kProd 0 (reps0mm i) (reps0mm j ∘ permSwap01) -
      kProd 0 (reps0mm i) (reps0mm j ∘ permSwap23) +
      kProd 0 (reps0mm i) (reps0mm j ∘ permSwap01 ∘ permSwap23) := by rfl

private def inv0mmMod11 : Matrix (Fin 3) (Fin 3) (ZMod 11) :=
  Matrix.of fun i j ↦
    (![![9, 8, 8], ![8, 5, 0], ![8, 0, 5]] : Fin 3 → Fin 3 → ZMod 11) i j

/-- Non-singularity of the `w = 0, --` (`3 × 3`) block over `ℂ`. -/
theorem eq_zero_of_mulVec_block0mm {c : Fin 3 → ℂ}
    (hc : Matrix.mulVec (mat0mm.map zAlphaToComplex) c = 0) : c = 0 :=
  eq_zero_of_mulVec_toComplex_eq_zero mat0mm inv0mmMod11 (by decide) hc

end Papers.arxiv_2012_11752.SSL
