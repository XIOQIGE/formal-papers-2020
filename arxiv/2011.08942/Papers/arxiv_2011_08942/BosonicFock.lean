module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gunlycke, Mark C. Palenik, Alex R.
   Emmert, Sean A. Fischer, "Efficient algorithm for generating Pauli coordinates for an
   arbitrary linear operator", arXiv:2011.08942, https://arxiv.org/abs/2011.08942. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relativistic Interacting Spin-Zero Bosons: Box Integrals, Fock Space, and Normal Ordering

This module formalizes the mathematical QFT construction in Section 4 (lines 338–391) of
Gunlycke, Palenik, Emmert, and Fischer (`arXiv:2011.08942`):

* Exact 1D box integrals on `[0, L]` via Mathlib's `intervalIntegral`:
  sine/cosine orthonormality `(2/L) ∫₀^L sin(μ π r / L) sin(ν π r / L) dr = δ_{μ,ν}`,
  `(2/L) ∫₀^L cos(μ π r / L) cos(ν π r / L) dr = δ_{μ,ν}`, and the exact 4-sine integral
  `(4/L²) ∫₀^L sin(μ π r/L) sin(ν π r/L) sin(ξ π r/L) sin(o π r/L) dr = fourSineSum / (4L)`.
* **Formalization Note 2**: proves that the literal sign factor `(-1)^{s_μ+s_ν+s_ξ+s_o}` in
  `main.tex:384` is identically `+1` and fails at `(μ, ν, ξ, o) = (1, 1, 1, 3)` (`+1/(2L)` vs
  `-1/(2L)`), proves the sharp repair using the sign product `s_μ s_ν s_ξ s_o`, and shows both
  agree whenever all mode indices lie in `{1, 2}`.
* Concrete algebraic bosonic Fock space `BosonicFock Mode = (Mode → ℕ) →₀ ℂ` with Hermitian
  inner product `fockInner`, creation/annihilation operators `createOp` / `annihilOp`, exact
  formal adjointness, exact bosonic CCRs (`[a_μ, a†_ν] = δ_{μ,ν}`, `[a_μ, a_ν] = 0`,
  `[a†_μ, a†_ν] = 0`), and the Fock-state generation formula
  `|n⟩ = ∏_μ (n_μ!)^{-1/2} (a†_μ)^{n_μ} |0⟩` (L390).
* Free Klein–Gordon diagonalization (L349, L361–373): exact reduction to
  `H₀^bare = ∑_μ ħ ω_μ (a†_μ a_μ + 1/2)` and normal-ordered `H₀ = ∑_μ ħ ω_μ a†_μ a_μ` with
  nonnegative spectrum and vacuum ground state `E₀ = 0`.
* Exact quartic normal ordering of `V` (L353, L376–386) with all nine integer coefficients
  `(3, 6, 12, 6, 1, 4, 6, 4, 1)` for any `S₄`-symmetric coupling tensor `V_{μνξo}` and in
  particular for the repaired 3D box coupling `boxCoupling`.

## Main definitions

* `Papers.arxiv_2011_08942.fourSineSum`, `Papers.arxiv_2011_08942.fourSineSumLiteral`
* `Papers.arxiv_2011_08942.BosonicFock`, `Papers.arxiv_2011_08942.fockKet`,
  `Papers.arxiv_2011_08942.fockInner`, `Papers.arxiv_2011_08942.annihilOp`,
  `Papers.arxiv_2011_08942.createOp`
* `Papers.arxiv_2011_08942.BosonBoxParams`, `Papers.arxiv_2011_08942.BoxMode`,
  `Papers.arxiv_2011_08942.modeEnergy`, `Papers.arxiv_2011_08942.boxCoupling`,
  `Papers.arxiv_2011_08942.freeHam`, `Papers.arxiv_2011_08942.quarticHam`,
  `Papers.arxiv_2011_08942.quarticHamNormal`

## Main results

* `Papers.arxiv_2011_08942.sin_mul_sin_box_integral`,
  `Papers.arxiv_2011_08942.cos_mul_cos_box_integral`,
  `Papers.arxiv_2011_08942.fourSineIntegral_eq`,
  `Papers.arxiv_2011_08942.fourSineSumLiteral_counterexample`
* `Papers.arxiv_2011_08942.comm_annihilOp_createOp`,
  `Papers.arxiv_2011_08942.fockInner_annihilOp`,
  `Papers.arxiv_2011_08942.fockKet_eq_prod_createOp`
* `Papers.arxiv_2011_08942.kleinGordon_bare_eq`,
  `Papers.arxiv_2011_08942.freeHam_vacuum_ground_state`
* `Papers.arxiv_2011_08942.quartic_normal_order`,
  `Papers.arxiv_2011_08942.quarticHam_eq_normal`
-/

public section

namespace Papers.arxiv_2011_08942

open Complex

/-! ### 1D Box Sine/Cosine Integrals and Formalization Note 2 (L357–386) -/

/-- Exact 1D cosine integral on `[0, L]`:
`∫₀^L cos(k π r / L) dr = L` if `k = 0` and `0` for every nonzero integer `k : ℤ`. -/
theorem cos_int_pi_div_integral {L : ℝ} (hL : 0 < L) (k : ℤ) :
    ∫ r in (0 : ℝ)..L, Real.cos ((k : ℝ) * Real.pi * r / L) = if k = 0 then L else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    set c : ℝ := (k : ℝ) * Real.pi / L
    have hc0 : c ≠ 0 := by
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact div_ne_zero (mul_ne_zero hkR Real.pi_ne_zero) (ne_of_gt hL)
    have hrew : (fun r : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * r / L)) =
        fun r : ℝ ↦ Real.cos (c * r) := by
      funext r; dsimp only [c]; ring_nf
    rw [hrew]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun r : ℝ ↦ c⁻¹ * Real.sin (c * r)) (Real.cos (c * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun r : ℝ ↦ c * r) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.sin (c * r)) (Real.cos (c * x) * c) x :=
        (Real.hasDerivAt_sin (c * x)).comp x h1
      have h3 := h2.const_mul c⁻¹
      convert h3 using 1
      field_simp [hc0]
    have hint : IntervalIntegrable (fun r : ℝ ↦ Real.cos (c * r)) MeasureTheory.volume 0 L :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hcL : c * L = (k : ℝ) * Real.pi := by
      dsimp only [c]; field_simp [ne_of_gt hL]
    rw [hcL, mul_zero, Real.sin_zero, Real.sin_int_mul_pi]
    ring

/-- 1D sine basis orthonormality on `[0, L]` (Sec. 4, L361–369):
`(2 / L) ∫₀^L sin(μ π r / L) sin(ν π r / L) dr = δ_{μ, ν}` for `μ, ν ≥ 1`. -/
theorem sin_mul_sin_box_integral {L : ℝ} (hL : 0 < L) {μ ν : ℕ} (hμ : 1 ≤ μ) (hν : 1 ≤ ν) :
    (2 / L) * ∫ r in (0 : ℝ)..L,
        Real.sin ((μ : ℝ) * Real.pi * r / L) * Real.sin ((ν : ℝ) * Real.pi * r / L) =
      if μ = ν then 1 else 0 := by
  have hid : (fun r : ℝ ↦
      Real.sin ((μ : ℝ) * Real.pi * r / L) * Real.sin ((ν : ℝ) * Real.pi * r / L)) =
      fun r : ℝ ↦
        (1 / 2 : ℝ) * (Real.cos ((((μ : ℤ) - (ν : ℤ) : ℤ) : ℝ) * Real.pi * r / L) -
          Real.cos ((((μ : ℤ) + (ν : ℤ) : ℤ) : ℝ) * Real.pi * r / L)) := by
    funext r
    have h2 := Real.two_mul_sin_mul_sin ((μ : ℝ) * Real.pi * r / L) ((ν : ℝ) * Real.pi * r / L)
    have hsub : (μ : ℝ) * Real.pi * r / L - (ν : ℝ) * Real.pi * r / L =
        (((μ : ℤ) - (ν : ℤ) : ℤ) : ℝ) * Real.pi * r / L := by push_cast; ring
    have hadd : (μ : ℝ) * Real.pi * r / L + (ν : ℝ) * Real.pi * r / L =
        (((μ : ℤ) + (ν : ℤ) : ℤ) : ℝ) * Real.pi * r / L := by push_cast; ring
    rw [hsub, hadd] at h2
    linarith
  rw [hid, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
  · rw [cos_int_pi_div_integral hL ((μ : ℤ) - (ν : ℤ)),
      cos_int_pi_div_integral hL ((μ : ℤ) + (ν : ℤ))]
    have hadd_ne : (μ : ℤ) + (ν : ℤ) ≠ 0 := by omega
    simp only [hadd_ne, ↓reduceIte, sub_zero]
    by_cases h : μ = ν
    · subst h
      simp only [sub_self, ↓reduceIte]
      field_simp [ne_of_gt hL]
    · have hsub_ne : (μ : ℤ) - (ν : ℤ) ≠ 0 := by omega
      simp [h, hsub_ne]
  · exact (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const L)).intervalIntegrable 0 L
  · exact (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const L)).intervalIntegrable 0 L

/-- 1D cosine derivative basis orthonormality on `[0, L]` (used in `∫ |∇φ|² d³r`):
`(2 / L) ∫₀^L cos(μ π r / L) cos(ν π r / L) dr = δ_{μ, ν}` for `μ, ν ≥ 1`. -/
theorem cos_mul_cos_box_integral {L : ℝ} (hL : 0 < L) {μ ν : ℕ} (hμ : 1 ≤ μ) (hν : 1 ≤ ν) :
    (2 / L) * ∫ r in (0 : ℝ)..L,
        Real.cos ((μ : ℝ) * Real.pi * r / L) * Real.cos ((ν : ℝ) * Real.pi * r / L) =
      if μ = ν then 1 else 0 := by
  have hid : (fun r : ℝ ↦
      Real.cos ((μ : ℝ) * Real.pi * r / L) * Real.cos ((ν : ℝ) * Real.pi * r / L)) =
      fun r : ℝ ↦
        (1 / 2 : ℝ) * (Real.cos ((((μ : ℤ) - (ν : ℤ) : ℤ) : ℝ) * Real.pi * r / L) +
          Real.cos ((((μ : ℤ) + (ν : ℤ) : ℤ) : ℝ) * Real.pi * r / L)) := by
    funext r
    have h2 := Real.two_mul_cos_mul_cos ((μ : ℝ) * Real.pi * r / L) ((ν : ℝ) * Real.pi * r / L)
    have hsub : (μ : ℝ) * Real.pi * r / L - (ν : ℝ) * Real.pi * r / L =
        (((μ : ℤ) - (ν : ℤ) : ℤ) : ℝ) * Real.pi * r / L := by push_cast; ring
    have hadd : (μ : ℝ) * Real.pi * r / L + (ν : ℝ) * Real.pi * r / L =
        (((μ : ℤ) + (ν : ℤ) : ℤ) : ℝ) * Real.pi * r / L := by push_cast; ring
    rw [hsub, hadd] at h2
    linarith
  rw [hid, intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
  · rw [cos_int_pi_div_integral hL ((μ : ℤ) - (ν : ℤ)),
      cos_int_pi_div_integral hL ((μ : ℤ) + (ν : ℤ))]
    have hadd_ne : (μ : ℤ) + (ν : ℤ) ≠ 0 := by omega
    simp only [hadd_ne, ↓reduceIte, add_zero]
    by_cases h : μ = ν
    · subst h
      simp only [sub_self, ↓reduceIte]
      field_simp [ne_of_gt hL]
    · have hsub_ne : (μ : ℤ) - (ν : ℤ) ≠ 0 := by omega
      simp [h, hsub_ne]
  · exact (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const L)).intervalIntegrable 0 L
  · exact (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const L)).intervalIntegrable 0 L

/-- Integer sign value `±1` indexed by `Bool`. -/
def signInt (b : Bool) : ℤ := if b then 1 else -1

/-- Repaired 1D four-sine wave-vector conservation sign sum (repaired `main.tex:384`):
`∑_{s₁,s₂,s₃,s₄ ∈ {±1}} (s₁ s₂ s₃ s₄) δ_{s₁ μ + s₂ ν + s₃ ξ + s₄ o, 0}`. -/
def fourSineSum (μ ν ξ o : ℕ) : ℤ :=
  ∑ s₁ : Bool, ∑ s₂ : Bool, ∑ s₃ : Bool, ∑ s₄ : Bool,
    if signInt s₁ * μ + signInt s₂ * ν + signInt s₃ * ξ + signInt s₄ * o = 0 then
      signInt s₁ * signInt s₂ * signInt s₃ * signInt s₄
    else 0

/-- Literal `main.tex:384` sign sum using `(-1)^{s_μ + s_ν + s_ξ + s_o}` (where `s ∈ {±1}`).
Since `s_μ + s_ν + s_ξ + s_o` is always even, `(-1)^{s_μ + s_ν + s_ξ + s_o} = +1` identically. -/
def fourSineSumLiteral (μ ν ξ o : ℕ) : ℤ :=
  ∑ s₁ : Bool, ∑ s₂ : Bool, ∑ s₃ : Bool, ∑ s₄ : Bool,
    if signInt s₁ * μ + signInt s₂ * ν + signInt s₃ * ξ + signInt s₄ * o = 0 then
      (-1 : ℤ) ^ (signInt s₁ + signInt s₂ + signInt s₃ + signInt s₄).natAbs
    else 0

private lemma sixteen_mul_four_sin (x₁ x₂ x₃ x₄ : ℝ) :
    16 * (Real.sin x₁ * Real.sin x₂ * Real.sin x₃ * Real.sin x₄) =
      ∑ s₁ : Bool, ∑ s₂ : Bool, ∑ s₃ : Bool, ∑ s₄ : Bool,
        ((signInt s₁ * signInt s₂ * signInt s₃ * signInt s₄ : ℤ) : ℝ) *
          Real.cos ((signInt s₁ : ℝ) * x₁ + (signInt s₂ : ℝ) * x₂ +
            (signInt s₃ : ℝ) * x₃ + (signInt s₄ : ℝ) * x₄) := by
  have h12 := Real.two_mul_sin_mul_sin x₁ x₂
  have h34 := Real.two_mul_sin_mul_sin x₃ x₄
  have hc1 := Real.two_mul_cos_mul_cos (x₁ - x₂) (x₃ - x₄)
  have hc2 := Real.two_mul_cos_mul_cos (x₁ - x₂) (x₃ + x₄)
  have hc3 := Real.two_mul_cos_mul_cos (x₁ + x₂) (x₃ - x₄)
  have hc4 := Real.two_mul_cos_mul_cos (x₁ + x₂) (x₃ + x₄)
  have hstep : 16 * (Real.sin x₁ * Real.sin x₂ * Real.sin x₃ * Real.sin x₄) =
      2 * (Real.cos (x₁ - x₂ - x₃ + x₄) + Real.cos (x₁ - x₂ + x₃ - x₄) -
        Real.cos (x₁ - x₂ - x₃ - x₄) - Real.cos (x₁ - x₂ + x₃ + x₄) -
        Real.cos (x₁ + x₂ - x₃ + x₄) - Real.cos (x₁ + x₂ + x₃ - x₄) +
        Real.cos (x₁ + x₂ - x₃ - x₄) + Real.cos (x₁ + x₂ + x₃ + x₄)) := by
    have a1 : x₁ - x₂ - (x₃ - x₄) = x₁ - x₂ - x₃ + x₄ := by ring
    have a2 : x₁ - x₂ + (x₃ - x₄) = x₁ - x₂ + x₃ - x₄ := by ring
    have a3 : x₁ - x₂ - (x₃ + x₄) = x₁ - x₂ - x₃ - x₄ := by ring
    have a4 : x₁ - x₂ + (x₃ + x₄) = x₁ - x₂ + x₃ + x₄ := by ring
    have a5 : x₁ + x₂ - (x₃ - x₄) = x₁ + x₂ - x₃ + x₄ := by ring
    have a6 : x₁ + x₂ + (x₃ - x₄) = x₁ + x₂ + x₃ - x₄ := by ring
    have a7 : x₁ + x₂ - (x₃ + x₄) = x₁ + x₂ - x₃ - x₄ := by ring
    have a8 : x₁ + x₂ + (x₃ + x₄) = x₁ + x₂ + x₃ + x₄ := by ring
    calc 16 * (Real.sin x₁ * Real.sin x₂ * Real.sin x₃ * Real.sin x₄)
        = 4 * ((2 * Real.sin x₁ * Real.sin x₂) * (2 * Real.sin x₃ * Real.sin x₄)) := by ring
      _ = 4 * ((Real.cos (x₁ - x₂) - Real.cos (x₁ + x₂)) *
            (Real.cos (x₃ - x₄) - Real.cos (x₃ + x₄))) := by rw [h12, h34]
      _ = 2 * (2 * Real.cos (x₁ - x₂) * Real.cos (x₃ - x₄) -
            2 * Real.cos (x₁ - x₂) * Real.cos (x₃ + x₄) -
            2 * Real.cos (x₁ + x₂) * Real.cos (x₃ - x₄) +
            2 * Real.cos (x₁ + x₂) * Real.cos (x₃ + x₄)) := by ring
      _ = 2 * (Real.cos (x₁ - x₂ - (x₃ - x₄)) + Real.cos (x₁ - x₂ + (x₃ - x₄)) -
            Real.cos (x₁ - x₂ - (x₃ + x₄)) - Real.cos (x₁ - x₂ + (x₃ + x₄)) -
            Real.cos (x₁ + x₂ - (x₃ - x₄)) - Real.cos (x₁ + x₂ + (x₃ - x₄)) +
            Real.cos (x₁ + x₂ - (x₃ + x₄)) + Real.cos (x₁ + x₂ + (x₃ + x₄))) := by
            rw [hc1, hc2, hc3, hc4]; ring
      _ = _ := by rw [a1, a2, a3, a4, a5, a6, a7, a8]
  rw [hstep]
  have hflip : ∀ s₂ s₃ s₄ : Bool,
      ((signInt false * signInt s₂ * signInt s₃ * signInt s₄ : ℤ) : ℝ) *
        Real.cos ((signInt false : ℝ) * x₁ + (signInt s₂ : ℝ) * x₂ +
          (signInt s₃ : ℝ) * x₃ + (signInt s₄ : ℝ) * x₄) =
      ((signInt true * signInt (!s₂) * signInt (!s₃) * signInt (!s₄) : ℤ) : ℝ) *
        Real.cos ((signInt true : ℝ) * x₁ + (signInt (!s₂) : ℝ) * x₂ +
          (signInt (!s₃) : ℝ) * x₃ + (signInt (!s₄) : ℝ) * x₄) := by
    intro s₂ s₃ s₄
    have hns : ∀ b : Bool, (signInt (!b) : ℝ) = -(signInt b : ℝ) := by
      intro b; cases b <;> simp [signInt]
    have hst : (signInt true : ℝ) = 1 := by simp [signInt]
    have hsf : (signInt false : ℝ) = -1 := by simp [signInt]
    simp only [Int.cast_mul, hns, hst, hsf]
    congr 1
    · ring
    · rw [← Real.cos_neg]; congr 1; ring
  rw [Fintype.sum_bool]
  let eNot : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩
  have heq_f :
      (∑ s₂ : Bool, ∑ s₃ : Bool, ∑ s₄ : Bool,
        ((signInt false * signInt s₂ * signInt s₃ * signInt s₄ : ℤ) : ℝ) *
          Real.cos ((signInt false : ℝ) * x₁ + (signInt s₂ : ℝ) * x₂ +
            (signInt s₃ : ℝ) * x₃ + (signInt s₄ : ℝ) * x₄)) =
      ∑ s₂ : Bool, ∑ s₃ : Bool, ∑ s₄ : Bool,
        ((signInt true * signInt s₂ * signInt s₃ * signInt s₄ : ℤ) : ℝ) *
          Real.cos ((signInt true : ℝ) * x₁ + (signInt s₂ : ℝ) * x₂ +
            (signInt s₃ : ℝ) * x₃ + (signInt s₄ : ℝ) * x₄) := by
    simp_rw [hflip]
    refine Fintype.sum_equiv eNot _ _ fun s₂ ↦
      Fintype.sum_equiv eNot _ _ fun s₃ ↦
        Fintype.sum_equiv eNot _ _ fun s₄ ↦ rfl
  rw [heq_f]
  simp only [Fintype.sum_bool, signInt, ↓reduceIte, Bool.false_eq_true, Int.cast_mul,
    Int.cast_one, Int.cast_neg, one_mul, neg_mul, ← sub_eq_add_neg]
  ring

private lemma integral_sum_bool {a b : ℝ} (f : Bool → ℝ → ℝ)
    (hf : ∀ s : Bool, IntervalIntegrable (f s) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ s : Bool, f s x) = ∑ s : Bool, ∫ x in a..b, f s x := by
  simp only [Fintype.sum_bool]
  exact intervalIntegral.integral_add (hf true) (hf false)

/-- Exact 1D four-sine box integral (repaired `main.tex:383–385`):
`(4 / L²) ∫₀^L sin(μ π r / L) sin(ν π r / L) sin(ξ π r / L) sin(o π r / L) dr =
fourSineSum μ ν ξ o / (4 L)`. -/
theorem fourSineIntegral_eq {L : ℝ} (hL : 0 < L) (μ ν ξ o : ℕ) :
    (4 / L ^ 2) * ∫ r in (0 : ℝ)..L,
        Real.sin ((μ : ℝ) * Real.pi * r / L) * Real.sin ((ν : ℝ) * Real.pi * r / L) *
          Real.sin ((ξ : ℝ) * Real.pi * r / L) * Real.sin ((o : ℝ) * Real.pi * r / L) =
      (fourSineSum μ ν ξ o : ℝ) / (4 * L) := by
  have hid : (fun r : ℝ ↦
      Real.sin ((μ : ℝ) * Real.pi * r / L) * Real.sin ((ν : ℝ) * Real.pi * r / L) *
        Real.sin ((ξ : ℝ) * Real.pi * r / L) * Real.sin ((o : ℝ) * Real.pi * r / L)) =
      fun r : ℝ ↦
        (1 / 16 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, ∑ s₃ : Bool, ∑ s₄ : Bool,
          ((signInt s₁ * signInt s₂ * signInt s₃ * signInt s₄ : ℤ) : ℝ) *
            Real.cos (((signInt s₁ * μ + signInt s₂ * ν +
              signInt s₃ * ξ + signInt s₄ * o : ℤ) : ℝ) * Real.pi * r / L) := by
    funext r
    have h16 := sixteen_mul_four_sin ((μ : ℝ) * Real.pi * r / L) ((ν : ℝ) * Real.pi * r / L)
      ((ξ : ℝ) * Real.pi * r / L) ((o : ℝ) * Real.pi * r / L)
    have harg : ∀ s₁ s₂ s₃ s₄ : Bool,
        (signInt s₁ : ℝ) * ((μ : ℝ) * Real.pi * r / L) +
          (signInt s₂ : ℝ) * ((ν : ℝ) * Real.pi * r / L) +
          (signInt s₃ : ℝ) * ((ξ : ℝ) * Real.pi * r / L) +
          (signInt s₄ : ℝ) * ((o : ℝ) * Real.pi * r / L) =
        ((signInt s₁ * μ + signInt s₂ * ν + signInt s₃ * ξ + signInt s₄ * o : ℤ) : ℝ) *
          Real.pi * r / L := by
      intro s₁ s₂ s₃ s₄; push_cast; ring
    simp_rw [harg] at h16
    linarith
  rw [hid, intervalIntegral.integral_const_mul]
  have hint_term : ∀ s₁ s₂ s₃ s₄ : Bool,
      IntervalIntegrable
        (fun r : ℝ ↦ ((signInt s₁ * signInt s₂ * signInt s₃ * signInt s₄ : ℤ) : ℝ) *
          Real.cos (((signInt s₁ * μ + signInt s₂ * ν +
            signInt s₃ * ξ + signInt s₄ * o : ℤ) : ℝ) * Real.pi * r / L))
        MeasureTheory.volume 0 L := fun s₁ s₂ s₃ s₄ ↦
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const L))).intervalIntegrable 0 L
  have hsum_int :
      (∫ r in (0 : ℝ)..L, ∑ s₁ : Bool, ∑ s₂ : Bool, ∑ s₃ : Bool, ∑ s₄ : Bool,
        ((signInt s₁ * signInt s₂ * signInt s₃ * signInt s₄ : ℤ) : ℝ) *
          Real.cos (((signInt s₁ * μ + signInt s₂ * ν +
            signInt s₃ * ξ + signInt s₄ * o : ℤ) : ℝ) * Real.pi * r / L)) =
      ∑ s₁ : Bool, ∑ s₂ : Bool, ∑ s₃ : Bool, ∑ s₄ : Bool,
        ((signInt s₁ * signInt s₂ * signInt s₃ * signInt s₄ : ℤ) : ℝ) *
          ∫ r in (0 : ℝ)..L,
            Real.cos (((signInt s₁ * μ + signInt s₂ * ν +
              signInt s₃ * ξ + signInt s₄ * o : ℤ) : ℝ) * Real.pi * r / L) := by
    rw [integral_sum_bool]
    · refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [integral_sum_bool]
      · refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        rw [integral_sum_bool]
        · refine Finset.sum_congr rfl fun s₃ _ ↦ ?_
          rw [integral_sum_bool]
          · refine Finset.sum_congr rfl fun s₄ _ ↦ intervalIntegral.integral_const_mul _ _
          · intro s₄; exact hint_term s₁ s₂ s₃ s₄
        · intro s₃
          simp only [Fintype.sum_bool]
          exact (hint_term s₁ s₂ s₃ true).add (hint_term s₁ s₂ s₃ false)
      · intro s₂
        simp only [Fintype.sum_bool]
        exact ((hint_term s₁ s₂ true true).add (hint_term s₁ s₂ true false)).add
          ((hint_term s₁ s₂ false true).add (hint_term s₁ s₂ false false))
    · intro s₁
      simp only [Fintype.sum_bool]
      exact (((hint_term s₁ true true true).add (hint_term s₁ true true false)).add
        ((hint_term s₁ true false true).add (hint_term s₁ true false false))).add
        (((hint_term s₁ false true true).add (hint_term s₁ false true false)).add
        ((hint_term s₁ false false true).add (hint_term s₁ false false false)))
  rw [hsum_int]
  simp_rw [cos_int_pi_div_integral hL]
  have hpull :
      (∑ s₁ : Bool, ∑ s₂ : Bool, ∑ s₃ : Bool, ∑ s₄ : Bool,
        ((signInt s₁ * signInt s₂ * signInt s₃ * signInt s₄ : ℤ) : ℝ) *
          if signInt s₁ * ↑μ + signInt s₂ * ↑ν + signInt s₃ * ↑ξ + signInt s₄ * ↑o = 0 then L
          else 0) =
      (fourSineSum μ ν ξ o : ℝ) * L := by
    rw [fourSineSum]
    push_cast
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦
      Finset.sum_congr rfl fun s₂ _ ↦
        Finset.sum_congr rfl fun s₃ _ ↦
          Finset.sum_congr rfl fun s₄ _ ↦ ?_
    split_ifs <;> ring
  rw [hpull]
  field_simp [ne_of_gt hL]
  ring

/-- **Formalization Note 2 (Disproof of literal `main.tex:384` sign factor)**:
for `(μ, ν, ξ, o) = (1, 1, 1, 3)` and any `L > 0`, the true 1D four-sine integral is
`-1 / (2 L) < 0` (`fourSineSum 1 1 1 3 = -2`), whereas the literal `(-1)^{s_μ+s_ν+s_ξ+s_o}`
factor in `main.tex:384` evaluates to `+2`, yielding `+1 / (2 L) ≠ -1 / (2 L)`. -/
theorem fourSineSumLiteral_counterexample {L : ℝ} (hL : 0 < L) :
    fourSineSum 1 1 1 3 = -2 ∧
      fourSineSumLiteral 1 1 1 3 = 2 ∧
      (4 / L ^ 2) * ∫ r in (0 : ℝ)..L,
        Real.sin ((1 : ℝ) * Real.pi * r / L) * Real.sin ((1 : ℝ) * Real.pi * r / L) *
          Real.sin ((1 : ℝ) * Real.pi * r / L) * Real.sin ((3 : ℝ) * Real.pi * r / L) =
        -(1 / (2 * L)) ∧
      (fourSineSumLiteral 1 1 1 3 : ℝ) / (4 * L) ≠ -(1 / (2 * L)) := by
  have h1 : fourSineSum 1 1 1 3 = -2 := by decide
  have h2 : fourSineSumLiteral 1 1 1 3 = 2 := by decide
  have h3 := fourSineIntegral_eq hL 1 1 1 3
  rw [h1] at h3
  have h3' : ((-2 : ℤ) : ℝ) / (4 * L) = -(1 / (2 * L)) := by
    push_cast; field_simp [ne_of_gt hL]; ring
  rw [h3'] at h3
  refine ⟨h1, h2, by simpa using h3, ?_⟩
  rw [h2]
  intro heq
  have hpos : (0 : ℝ) < (2 : ℝ) / (4 * L) := by positivity
  have hneg : -(1 / (2 * L)) < 0 := by
    have : 0 < 1 / (2 * L) := by positivity
    linarith
  push_cast at heq
  linarith

/-- Whenever all four mode indices lie in `{1, 2}` (as in Section 4's two-mode box), every
zero-sum sign tuple has two `+1`s and two `-1`s, so `fourSineSum` and `fourSineSumLiteral`
coincide identically. -/
theorem fourSineSum_eq_literal_of_le_two {μ ν ξ o : ℕ}
    (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2) (hν1 : 1 ≤ ν) (hν2 : ν ≤ 2)
    (hξ1 : 1 ≤ ξ) (hξ2 : ξ ≤ 2) (ho1 : 1 ≤ o) (ho2 : o ≤ 2) :
    fourSineSum μ ν ξ o = fourSineSumLiteral μ ν ξ o := by
  interval_cases μ <;> interval_cases ν <;> interval_cases ξ <;> interval_cases o <;> decide

private lemma fourSineSum_pair_term {μ ξ : ℕ} (hμ : 1 ≤ μ) (hξ : 1 ≤ ξ) (s₁ s₂ s₃ s₄ : Bool) :
    (if signInt s₁ * μ + signInt s₂ * μ + signInt s₃ * ξ + signInt s₄ * ξ = 0 then
      signInt s₁ * signInt s₂ * signInt s₃ * signInt s₄
    else 0) =
    if μ = ξ then
      if signInt s₁ + signInt s₂ + signInt s₃ + signInt s₄ = 0 then 1 else 0
    else
      if signInt s₁ + signInt s₂ = 0 ∧ signInt s₃ + signInt s₄ = 0 then 1 else 0 := by
  by_cases h : μ = ξ
  · subst h
    simp only [↓reduceIte]
    cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> simp only [signInt] <;>
      split_ifs <;> omega
  · simp only [h, ↓reduceIte]
    cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> simp only [signInt] <;>
      split_ifs <;> omega

/-- Closed form of `fourSineSum` on paired modes `(μ, μ, ξ, ξ)` (`μ, ξ ≥ 1`):
`6` when `μ = ξ` and `4` when `μ ≠ ξ`, i.e. `4 * (1 + δ_{μ, ξ} / 2)` (used in Eq. L419). -/
theorem fourSineSum_pair {μ ξ : ℕ} (hμ : 1 ≤ μ) (hξ : 1 ≤ ξ) :
    fourSineSum μ μ ξ ξ = if μ = ξ then 6 else 4 := by
  rw [fourSineSum]
  simp_rw [fourSineSum_pair_term hμ hξ]
  by_cases h : μ = ξ
  · simp only [h, ↓reduceIte]; decide
  · simp only [h, ↓reduceIte]; decide

/-- `fourSineSum` vanishes whenever `μ + ν + ξ + o` is odd (since `±a ≡ a (mod 2)`). -/
theorem fourSineSum_eq_zero_of_odd {μ ν ξ o : ℕ} (hodd : (μ + ν + ξ + o) % 2 = 1) :
    fourSineSum μ ν ξ o = 0 := by
  rw [fourSineSum]
  refine Finset.sum_eq_zero fun s₁ _ ↦ Finset.sum_eq_zero fun s₂ _ ↦
    Finset.sum_eq_zero fun s₃ _ ↦ Finset.sum_eq_zero fun s₄ _ ↦ ?_
  have hne : signInt s₁ * ↑μ + signInt s₂ * ↑ν + signInt s₃ * ↑ξ + signInt s₄ * ↑o ≠ 0 := by
    cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> simp only [signInt, ↓reduceIte,
      Bool.false_eq_true] <;> omega
  simp [hne]

/-- Adjacent-transposition symmetries of `fourSineSum` (generating full `S₄` invariance). -/
theorem fourSineSum_swap12 (μ ν ξ o : ℕ) : fourSineSum μ ν ξ o = fourSineSum ν μ ξ o := by
  simp only [fourSineSum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦
    Finset.sum_congr rfl fun s₃ _ ↦ Finset.sum_congr rfl fun s₄ _ ↦ ?_
  refine if_congr (iff_of_eq (congrArg (· = 0) (by ring))) (by ring) rfl

theorem fourSineSum_swap23 (μ ν ξ o : ℕ) : fourSineSum μ ν ξ o = fourSineSum μ ξ ν o := by
  simp only [fourSineSum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₃ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦
    Finset.sum_congr rfl fun s₄ _ ↦ ?_
  refine if_congr (iff_of_eq (congrArg (· = 0) (by ring))) (by ring) rfl

theorem fourSineSum_swap34 (μ ν ξ o : ℕ) : fourSineSum μ ν ξ o = fourSineSum μ ν o ξ := by
  simp only [fourSineSum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₄ _ ↦ Finset.sum_congr rfl fun s₃ _ ↦ ?_
  refine if_congr (iff_of_eq (congrArg (· = 0) (by ring))) (by ring) rfl

/-! ### Algebraic Bosonic Fock Space and Exact CCR Relations (L369–391) -/

/-- Algebraic bosonic Fock space on a finite mode index type `Mode`: finite `ℂ`-linear
combinations of occupation-number configurations `n : Mode → ℕ`. -/
abbrev BosonicFock (Mode : Type*) := (Mode → ℕ) →₀ ℂ

/-- Normalized Fock basis state `|n⟩` for occupation-number configuration `n : Mode → ℕ`. -/
noncomputable def fockKet {Mode : Type*} (n : Mode → ℕ) : BosonicFock Mode :=
  Finsupp.single n 1

/-- Hermitian bra-ket inner product `⟨u | v⟩` on `BosonicFock Mode` (conjugate-linear in `u`,
linear in `v`). -/
noncomputable def fockInner {Mode : Type*} (u v : BosonicFock Mode) : ℂ :=
  u.sum fun n c ↦ star c * v n

theorem fockInner_ket_left {Mode : Type*} (n : Mode → ℕ) (v : BosonicFock Mode) :
    fockInner (fockKet n) v = v n := by
  simp [fockInner, fockKet]

theorem fockInner_ket_self {Mode : Type*} (n : Mode → ℕ) :
    fockInner (fockKet n) (fockKet n) = 1 := by
  rw [fockInner_ket_left, fockKet, Finsupp.single_eq_same]

theorem fockInner_ket_of_ne {Mode : Type*} {n m : Mode → ℕ} (h : n ≠ m) :
    fockInner (fockKet n) (fockKet m) = 0 := by
  rw [fockInner_ket_left, fockKet, Finsupp.single_eq_of_ne h]

theorem fockInner_ket_right {Mode : Type*} (u : BosonicFock Mode) (m : Mode → ℕ) :
    fockInner u (fockKet m) = star (u m) := by
  classical
  simp only [fockInner, fockKet, Finsupp.sum]
  by_cases hm : m ∈ u.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hnm
      rw [Finsupp.single_eq_of_ne hnm, mul_zero]
    · intro h; exact (h hm).elim
  · have hu0 : u m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [hu0, star_zero]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnm : n ≠ m := fun h ↦ hm (h ▸ hn)
    rw [Finsupp.single_eq_of_ne hnm, mul_zero]

theorem fockInner_conj {Mode : Type*} (u v : BosonicFock Mode) :
    fockInner u v = star (fockInner v u) := by
  simp only [fockInner, Finsupp.sum, star_sum, star_mul', star_star]
  classical
  rw [← Finset.sum_subset (s₁ := u.support ∩ v.support) Finset.inter_subset_left,
    ← Finset.sum_subset (s₁ := u.support ∩ v.support) Finset.inter_subset_right]
  · refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  · intro n hnv hnot
    have hnu : n ∉ u.support := fun hu ↦ hnot (Finset.mem_inter.mpr ⟨hu, hnv⟩)
    simp [Finsupp.notMem_support_iff.mp hnu]
  · intro n hnu hnot
    have hnv : n ∉ v.support := fun hv ↦ hnot (Finset.mem_inter.mpr ⟨hnu, hv⟩)
    simp [Finsupp.notMem_support_iff.mp hnv]

theorem fockInner_zero_right {Mode : Type*} (u : BosonicFock Mode) :
    fockInner u 0 = 0 := by
  simp [fockInner]

theorem fockInner_zero_left {Mode : Type*} (v : BosonicFock Mode) :
    fockInner 0 v = 0 := by
  simp [fockInner]

theorem fockInner_add_right {Mode : Type*} (u v w : BosonicFock Mode) :
    fockInner u (v + w) = fockInner u v + fockInner u w := by
  simp only [fockInner, Finsupp.sum, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

theorem fockInner_smul_right {Mode : Type*} (u v : BosonicFock Mode) (c : ℂ) :
    fockInner u (c • v) = c * fockInner u v := by
  simp only [fockInner, Finsupp.sum, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

theorem fockInner_add_left {Mode : Type*} (u v w : BosonicFock Mode) :
    fockInner (u + v) w = fockInner u w + fockInner v w := by
  simp only [fockInner]
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; rw [star_add, add_mul]

theorem fockInner_smul_left {Mode : Type*} (u v : BosonicFock Mode) (c : ℂ) :
    fockInner (c • u) v = star c * fockInner u v := by
  simp only [fockInner, Finsupp.sum]
  rw [Finset.sum_subset Finsupp.support_smul]
  · simp only [Finsupp.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← Finset.mul_sum]
  · intro n _ hn
    have h0 : (c • u) n = 0 := Finsupp.notMem_support_iff.mp hn
    rw [h0, star_zero, zero_mul]

theorem fockInner_sum_right {Mode ι : Type*} (u : BosonicFock Mode) (s : Finset ι)
    (f : ι → BosonicFock Mode) :
    fockInner u (∑ i ∈ s, f i) = ∑ i ∈ s, fockInner u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fockInner_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fockInner_add_right, ih]

/-- Bosonic annihilation operator `a_μ` on `BosonicFock Mode`:
`a_μ |n⟩ = √(n_μ) |n - e_μ⟩` (and `0` if `n_μ = 0`). -/
noncomputable def annihilOp {Mode : Type*} [DecidableEq Mode] (μ : Mode) :
    Module.End ℂ (BosonicFock Mode) :=
  Finsupp.lsum ℂ fun n ↦
    LinearMap.smulRight LinearMap.id
      (if n μ = 0 then 0
       else ((Real.sqrt (n μ : ℝ) : ℂ)) • fockKet (Function.update n μ (n μ - 1)))

/-- Bosonic creation operator `a†_μ` on `BosonicFock Mode`:
`a†_μ |n⟩ = √(n_μ + 1) |n + e_μ⟩`. -/
noncomputable def createOp {Mode : Type*} [DecidableEq Mode] (μ : Mode) :
    Module.End ℂ (BosonicFock Mode) :=
  Finsupp.lsum ℂ fun n ↦
    LinearMap.smulRight LinearMap.id
      (((Real.sqrt ((n μ + 1 : ℕ) : ℝ) : ℂ)) • fockKet (Function.update n μ (n μ + 1)))

theorem annihilOp_ket {Mode : Type*} [DecidableEq Mode] (μ : Mode) (n : Mode → ℕ) :
    annihilOp μ (fockKet n) =
      if n μ = 0 then 0
      else ((Real.sqrt (n μ : ℝ) : ℂ)) • fockKet (Function.update n μ (n μ - 1)) := by
  simp [annihilOp, fockKet]

theorem createOp_ket {Mode : Type*} [DecidableEq Mode] (μ : Mode) (n : Mode → ℕ) :
    createOp μ (fockKet n) =
      ((Real.sqrt ((n μ + 1 : ℕ) : ℝ) : ℂ)) • fockKet (Function.update n μ (n μ + 1)) := by
  simp [createOp, fockKet]

theorem annihilOp_vacuum {Mode : Type*} [DecidableEq Mode] (μ : Mode) :
    annihilOp μ (fockKet (0 : Mode → ℕ)) = 0 := by
  simp [annihilOp_ket]

/-- Formal adjointness `⟨u | a_μ v⟩ = ⟨a†_μ u | v⟩` on `BosonicFock Mode`. -/
theorem fockInner_annihilOp {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    (u v : BosonicFock Mode) :
    fockInner u (annihilOp μ v) = fockInner (createOp μ u) v := by
  induction u using Finsupp.induction_linear with
  | zero => simp [fockInner]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [fockInner_add_left, map_add, fockInner_add_left, ih₁, ih₂]
  | single n a =>
    induction v using Finsupp.induction_linear with
    | zero => simp [fockInner]
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, fockInner_add_right, fockInner_add_right, ih₁, ih₂]
    | single m b =>
      have hs_n : Finsupp.single n a = a • fockKet n := by
        simp [fockKet, Finsupp.smul_single]
      have hs_m : Finsupp.single m b = b • fockKet m := by
        simp [fockKet, Finsupp.smul_single]
      rw [hs_n, hs_m, map_smul, map_smul, fockInner_smul_left, fockInner_smul_right,
        fockInner_smul_left, fockInner_smul_right]
      congr 1; congr 1
      rw [annihilOp_ket, createOp_ket, fockInner_smul_left]
      by_cases hm : m μ = 0
      · simp only [hm, ↓reduceIte]
        have hne : Function.update n μ (n μ + 1) ≠ m := fun h ↦ by
          have := congr_fun h μ
          simp [hm] at this
        rw [fockInner_ket_left, Finsupp.zero_apply, fockInner_ket_of_ne hne, mul_zero]
      · simp only [hm, ↓reduceIte, fockInner_smul_right, Complex.star_def, Complex.conj_ofReal]
        have hiff : n = Function.update m μ (m μ - 1) ↔ Function.update n μ (n μ + 1) = m := by
          constructor
          · intro h
            subst h
            ext ν
            by_cases hν : ν = μ
            · subst hν; simp; omega
            · simp [hν]
          · intro h
            subst h
            ext ν
            by_cases hν : ν = μ
            · subst hν; simp
            · simp [hν]
        by_cases heq : n = Function.update m μ (m μ - 1)
        · have heq2 := hiff.mp heq
          have hnμ : n μ + 1 = m μ := by
            have := congr_fun heq2 μ
            simpa using this
          rw [heq, fockInner_ket_self, ← heq, heq2, fockInner_ket_self, hnμ]
        · have heq2 : Function.update n μ (n μ + 1) ≠ m := fun h ↦ heq (hiff.mpr h)
          rw [fockInner_ket_of_ne heq, fockInner_ket_of_ne heq2, mul_zero, mul_zero]

/-- Formal adjointness `⟨u | a†_μ v⟩ = ⟨a_μ u | v⟩` on `BosonicFock Mode`. -/
theorem fockInner_createOp {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    (u v : BosonicFock Mode) :
    fockInner u (createOp μ v) = fockInner (annihilOp μ u) v := by
  rw [fockInner_conj u (createOp μ v), ← fockInner_annihilOp, ← fockInner_conj]

/-- **Bosonic Canonical Commutation Relation** `[a_μ, a†_ν] = δ_{μ, ν} id` (Sec. 4, L369). -/
theorem comm_annihilOp_createOp {Mode : Type*} [DecidableEq Mode] (μ ν : Mode) :
    annihilOp μ * createOp ν - createOp ν * annihilOp μ =
      if μ = ν then (1 : Module.End ℂ (BosonicFock Mode)) else 0 := by
  ext n m
  change (annihilOp μ (createOp ν (fockKet n)) - createOp ν (annihilOp μ (fockKet n))) m =
    ((if μ = ν then (1 : Module.End ℂ (BosonicFock Mode)) else 0) (fockKet n)) m
  by_cases hμν : μ = ν
  · subst hμν
    simp only [↓reduceIte, one_apply_eq_self]
    rw [createOp_ket, map_smul, annihilOp_ket]
    have hupd : Function.update n μ (n μ + 1) μ = n μ + 1 := Function.update_self μ _ n
    have hne0 : n μ + 1 ≠ 0 := Nat.succ_ne_zero _
    rw [hupd]
    simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, Function.update_idem, Function.update_eq_self,
      smul_smul]
    rw [annihilOp_ket]
    by_cases hn0 : n μ = 0
    · simp only [hn0, ↓reduceIte, map_zero, sub_zero, zero_add, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, mul_one, one_smul]
    · simp only [hn0, ↓reduceIte, map_smul, createOp_ket, Function.update_self]
      have hsub : n μ - 1 + 1 = n μ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
      rw [hsub, Function.update_idem, Function.update_eq_self, smul_smul]
      have h1 : (Real.sqrt ((n μ + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((n μ + 1 : ℕ) : ℝ) : ℂ) =
          ((n μ + 1 : ℕ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
      have h2 : (Real.sqrt (n μ : ℝ) : ℂ) * (Real.sqrt (n μ : ℝ) : ℂ) = (n μ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
      rw [h1, h2, ← sub_smul]
      push_cast
      have hdiff : ((n μ : ℂ) + 1) - (n μ : ℂ) = 1 := by ring
      rw [hdiff, one_smul]
  · simp only [hμν, ↓reduceIte, LinearMap.zero_apply, Finsupp.zero_apply]
    rw [createOp_ket, map_smul, annihilOp_ket, annihilOp_ket, Function.update_of_ne hμν]
    by_cases hn0 : n μ = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte, map_smul, createOp_ket,
        Function.update_of_ne (Ne.symm hμν), smul_smul, Function.update_comm hμν]
      rw [mul_comm ((Real.sqrt (n μ : ℝ) : ℂ)), sub_self, Finsupp.zero_apply]

/-- Bosonic commutation relation `[a_μ, a_ν] = 0` (Sec. 4, L369). -/
theorem comm_annihilOp_annihilOp {Mode : Type*} [DecidableEq Mode] (μ ν : Mode) :
    annihilOp μ * annihilOp ν = annihilOp ν * annihilOp μ := by
  ext n m
  change (annihilOp μ (annihilOp ν (fockKet n))) m = (annihilOp ν (annihilOp μ (fockKet n))) m
  by_cases hμν : μ = ν
  · subst hμν; rfl
  · rw [annihilOp_ket, annihilOp_ket]
    by_cases hν0 : n ν = 0 <;> by_cases hμ0 : n μ = 0
    · simp [hν0, hμ0]
    · simp [hν0, hμ0, annihilOp_ket, Function.update_of_ne (Ne.symm hμν)]
    · simp [hν0, hμ0, annihilOp_ket, Function.update_of_ne hμν]
    · simp only [hν0, hμ0, ↓reduceIte, map_smul, annihilOp_ket,
        Function.update_of_ne hμν, Function.update_of_ne (Ne.symm hμν),
        smul_smul, Function.update_comm hμν, mul_comm ((Real.sqrt (n μ : ℝ) : ℂ))]

/-- Bosonic commutation relation `[a†_μ, a†_ν] = 0` (Sec. 4, L369). -/
theorem comm_createOp_createOp {Mode : Type*} [DecidableEq Mode] (μ ν : Mode) :
    createOp μ * createOp ν = createOp ν * createOp μ := by
  ext n m
  change (createOp μ (createOp ν (fockKet n))) m = (createOp ν (createOp μ (fockKet n))) m
  by_cases hμν : μ = ν
  · subst hμν; rfl
  · simp only [createOp_ket, map_smul, Function.update_of_ne hμν,
      Function.update_of_ne (Ne.symm hμν), smul_smul, Function.update_comm hμν,
      mul_comm ((Real.sqrt ((n μ + 1 : ℕ) : ℝ) : ℂ))]

/-- Pairwise commutativity of powers `(a†_μ)^{n_μ}` on any finite set of modes. -/
theorem pairwise_commute_createOp_pow {Mode : Type*} [DecidableEq Mode]
    (n : Mode → ℕ) (s : Finset Mode) :
    (s : Set Mode).Pairwise (Function.onFun Commute fun μ ↦ createOp μ ^ n μ) :=
  fun μ _ ν _ _ ↦ Commute.pow_pow (comm_createOp_createOp μ ν) _ _

/-- Number operator eigenvalue equation `a†_μ a_μ |n⟩ = n_μ |n⟩` (Sec. 4, L371–373). -/
theorem numberOp_ket {Mode : Type*} [DecidableEq Mode] (μ : Mode) (n : Mode → ℕ) :
    (createOp μ * annihilOp μ) (fockKet n) = (n μ : ℂ) • fockKet n := by
  change createOp μ (annihilOp μ (fockKet n)) = _
  rw [annihilOp_ket]
  by_cases hn0 : n μ = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte, map_smul, createOp_ket, Function.update_self]
    have hsub : n μ - 1 + 1 = n μ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
    rw [hsub, Function.update_idem, Function.update_eq_self, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]

/-- Action of `(a†_μ)^k` on a Fock state with zero occupation in mode `μ`. -/
theorem createOp_pow_ket_of_zero {Mode : Type*} [DecidableEq Mode] (μ : Mode) (k : ℕ)
    {n : Mode → ℕ} (hn : n μ = 0) :
    (createOp μ ^ k) (fockKet n) =
      ((Real.sqrt (k.factorial : ℝ) : ℂ)) • fockKet (Function.update n μ k) := by
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one,
      Complex.ofReal_one, one_smul, ← hn, Function.update_eq_self]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, createOp_ket, Function.update_self,
      Function.update_idem, smul_smul, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    · congr 1
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      ring

/-- Fock-state generation formula (Sec. 4, Eq. L390):
`|n₁, ..., n_M⟩ = ∏_μ (n_μ!)^{-1/2} (a†_μ)^{n_μ} |0⟩`. -/
theorem fockKet_eq_prod_createOp {Mode : Type*} [Fintype Mode] [DecidableEq Mode]
    (n : Mode → ℕ) :
    fockKet n =
      (∏ μ : Mode, ((Real.sqrt ((n μ).factorial : ℝ) : ℂ))⁻¹) •
        (Finset.univ.noncommProd (fun μ : Mode ↦ createOp μ ^ n μ)
          (pairwise_commute_createOp_pow n Finset.univ))
          (fockKet (0 : Mode → ℕ)) := by
  have hgen : ∀ (s : Finset Mode),
      (s.noncommProd (fun μ : Mode ↦ createOp μ ^ n μ)
        (pairwise_commute_createOp_pow n s))
        (fockKet (0 : Mode → ℕ)) =
      (∏ μ ∈ s, (Real.sqrt ((n μ).factorial : ℝ) : ℂ)) •
        fockKet (fun μ ↦ if μ ∈ s then n μ else 0) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp
      rfl
    | cons a s ha ih =>
      rw [Finset.noncommProd_cons, mul_apply_eq_comp, ih, map_smul,
        createOp_pow_ket_of_zero a (n a) (by simp [ha]), smul_smul, Finset.prod_cons]
      congr 1
      · ring
      · congr 1
        funext μ
        by_cases hμa : μ = a
        · subst hμa; simp
        · simp [hμa]
  rw [hgen Finset.univ, smul_smul, ← Finset.prod_mul_distrib]
  have hprod : (∏ μ : Mode, ((Real.sqrt ((n μ).factorial : ℝ) : ℂ))⁻¹ *
      (Real.sqrt ((n μ).factorial : ℝ) : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun μ _ ↦ inv_mul_cancel₀ ?_
    have hpos : 0 < Real.sqrt ((n μ).factorial : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos (n μ))
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  rw [hprod, one_smul]
  congr 1
  funext μ
  simp

/-! ### 3D Relativistic Spin-Zero Bosons in a Box: `H₀` and `V` (Sec. 4, L345–386) -/

/-- Physical parameters of relativistic spin-zero bosons in a 3D box
`[0, L_x] × [0, L_y] × [0, L_z]` with `M_x × M_y × M_z` modes (Sec. 4, L349–357). -/
@[ext]
structure BosonBoxParams where
  /-- Number of discrete sine modes along the `x`-axis. -/ M_x : ℕ
  /-- Number of discrete sine modes along the `y`-axis. -/ M_y : ℕ
  /-- Number of discrete sine modes along the `z`-axis. -/ M_z : ℕ
  hM_x : 1 ≤ M_x
  hM_y : 1 ≤ M_y
  hM_z : 1 ≤ M_z
  /-- Box length along the `x`-axis (`L_x > 0`). -/ L_x : ℝ
  /-- Box length along the `y`-axis (`L_y > 0`). -/ L_y : ℝ
  /-- Box length along the `z`-axis (`L_z > 0`). -/ L_z : ℝ
  hL_x : 0 < L_x
  hL_y : 0 < L_y
  hL_z : 0 < L_z
  /-- Reduced Planck constant `ħ > 0`. -/ hbar : ℝ
  /-- Speed of light `c > 0`. -/ c_light : ℝ
  /-- Boson rest mass `m ≥ 0`. -/ mass : ℝ
  /-- Dimensionless quartic self-interaction coupling `λ`. -/ lam : ℝ
  hhbar : 0 < hbar
  hc : 0 < c_light
  hmass : 0 ≤ mass

/-- Mode index type `M_x × M_y × M_z` representing `(μ_x, μ_y, μ_z)` with
`μ_α = idx_α + 1 ∈ {1, ..., M_α}` (Sec. 4, L357). -/
abbrev BoxMode (p : BosonBoxParams) := Fin p.M_x × Fin p.M_y × Fin p.M_z

/-- Box volume `Ω = L_x L_y L_z`. -/
def BosonBoxParams.volume (p : BosonBoxParams) : ℝ :=
  p.L_x * p.L_y * p.L_z

theorem BosonBoxParams.volume_eq (p : BosonBoxParams) : p.volume = p.L_x * p.L_y * p.L_z := by
  rfl

theorem BosonBoxParams.volume_pos (p : BosonBoxParams) : 0 < p.volume :=
  mul_pos (mul_pos p.hL_x p.hL_y) p.hL_z

/-- Wave-vector squared `|k_μ|² = (μ_x π / L_x)² + (μ_y π / L_y)² + (μ_z π / L_z)²`. -/
noncomputable def waveVecSq (p : BosonBoxParams) (μ : BoxMode p) : ℝ :=
  (((μ.1.val + 1 : ℕ) : ℝ) * Real.pi / p.L_x) ^ 2 +
    (((μ.2.1.val + 1 : ℕ) : ℝ) * Real.pi / p.L_y) ^ 2 +
    (((μ.2.2.val + 1 : ℕ) : ℝ) * Real.pi / p.L_z) ^ 2

theorem waveVecSq_eq (p : BosonBoxParams) (μ : BoxMode p) :
    waveVecSq p μ =
      (((μ.1.val + 1 : ℕ) : ℝ) * Real.pi / p.L_x) ^ 2 +
        (((μ.2.1.val + 1 : ℕ) : ℝ) * Real.pi / p.L_y) ^ 2 +
        (((μ.2.2.val + 1 : ℕ) : ℝ) * Real.pi / p.L_z) ^ 2 := by
  rfl

theorem waveVecSq_pos (p : BosonBoxParams) (μ : BoxMode p) : 0 < waveVecSq p μ := by
  rw [waveVecSq]
  have hx : 0 < (((μ.1.val + 1 : ℕ) : ℝ) * Real.pi / p.L_x) ^ 2 := by
    have : 0 < ((μ.1.val + 1 : ℕ) : ℝ) * Real.pi / p.L_x :=
      div_pos (mul_pos (by positivity) Real.pi_pos) p.hL_x
    positivity
  have hy : 0 ≤ (((μ.2.1.val + 1 : ℕ) : ℝ) * Real.pi / p.L_y) ^ 2 := sq_nonneg _
  have hz : 0 ≤ (((μ.2.2.val + 1 : ℕ) : ℝ) * Real.pi / p.L_z) ^ 2 := sq_nonneg _
  linarith

/-- Relativistic mode energy `ħ ω_μ = √(|ħ c k_μ|² + (m c²)²)` (Sec. 4, Eq. 32). -/
noncomputable def modeEnergy (p : BosonBoxParams) (μ : BoxMode p) : ℝ :=
  Real.sqrt ((p.hbar * p.c_light) ^ 2 * waveVecSq p μ + (p.mass * p.c_light ^ 2) ^ 2)

theorem modeEnergy_eq (p : BosonBoxParams) (μ : BoxMode p) :
    modeEnergy p μ =
      Real.sqrt ((p.hbar * p.c_light) ^ 2 * waveVecSq p μ + (p.mass * p.c_light ^ 2) ^ 2) := by
  rfl

theorem modeEnergy_pos (p : BosonBoxParams) (μ : BoxMode p) : 0 < modeEnergy p μ := by
  rw [modeEnergy]
  refine Real.sqrt_pos.mpr ?_
  have h1 : 0 < (p.hbar * p.c_light) ^ 2 * waveVecSq p μ :=
    mul_pos (pow_pos (mul_pos p.hhbar p.hc) 2) (waveVecSq_pos p μ)
  have h2 : 0 ≤ (p.mass * p.c_light ^ 2) ^ 2 := sq_nonneg _
  linarith

theorem modeEnergy_sq (p : BosonBoxParams) (μ : BoxMode p) :
    modeEnergy p μ ^ 2 =
      (p.hbar * p.c_light) ^ 2 * waveVecSq p μ + (p.mass * p.c_light ^ 2) ^ 2 := by
  rw [modeEnergy, Real.sq_sqrt]
  have h1 : 0 ≤ (p.hbar * p.c_light) ^ 2 * waveVecSq p μ :=
    mul_nonneg (sq_nonneg _) (le_of_lt (waveVecSq_pos p μ))
  linarith [sq_nonneg (p.mass * p.c_light ^ 2)]

/-- Mode field amplitude `φ_μ = (2 ħ ω_μ)^{-1/2} (a_μ + a†_μ)` (Sec. 4, L361). -/
noncomputable def fieldModeOp (p : BosonBoxParams) (μ : BoxMode p) :
    Module.End ℂ (BosonicFock (BoxMode p)) :=
  (((Real.sqrt (2 * modeEnergy p μ) : ℂ))⁻¹) • (annihilOp μ + createOp μ)

/-- Conjugate momentum mode operator `π_μ = (-i) √(ħ ω_μ / 2) (a_μ - a†_μ)` (Sec. 4, L362). -/
noncomputable def momentumModeOp (p : BosonBoxParams) (μ : BoxMode p) :
    Module.End ℂ (BosonicFock (BoxMode p)) :=
  (-I * (Real.sqrt (modeEnergy p μ / 2) : ℂ)) • (annihilOp μ - createOp μ)

/-- Normal-ordered free Klein–Gordon Hamiltonian `H₀ = ∑_μ ħ ω_μ a†_μ a_μ` (Sec. 4, L371). -/
noncomputable def freeHam (p : BosonBoxParams) : Module.End ℂ (BosonicFock (BoxMode p)) :=
  ∑ μ : BoxMode p, (modeEnergy p μ : ℂ) • (createOp μ * annihilOp μ)

theorem freeHam_eq (p : BosonBoxParams) :
    freeHam p = ∑ μ : BoxMode p, (modeEnergy p μ : ℂ) • (createOp μ * annihilOp μ) := by
  rfl

/-- **Free Klein–Gordon Diagonalization Theorem** (Sec. 4, L349, L361–373):
substituting the orthonormal box mode fields into `H₀^bare` cancels all `a_μ²` and `(a†_μ)²`
terms and yields `H₀ + (1/2 ∑_μ ħ ω_μ) · id`. -/
theorem kleinGordon_bare_eq (p : BosonBoxParams) :
    (2 : ℂ)⁻¹ • ∑ μ : BoxMode p,
        (momentumModeOp p μ * momentumModeOp p μ +
          (((p.hbar * p.c_light) ^ 2 * waveVecSq p μ + (p.mass * p.c_light ^ 2) ^ 2 : ℝ) : ℂ) •
            (fieldModeOp p μ * fieldModeOp p μ)) =
      freeHam p + ((2 : ℂ)⁻¹ * ∑ μ : BoxMode p, (modeEnergy p μ : ℂ)) •
        (1 : Module.End ℂ (BosonicFock (BoxMode p))) := by
  rw [freeHam, Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hEpos : 0 < modeEnergy p μ := modeEnergy_pos p μ
  have hEne : (modeEnergy p μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hEpos)
  have hsq : ((p.hbar * p.c_light) ^ 2 * waveVecSq p μ + (p.mass * p.c_light ^ 2) ^ 2 : ℝ) =
      modeEnergy p μ ^ 2 := (modeEnergy_sq p μ).symm
  rw [hsq]
  simp only [momentumModeOp, fieldModeOp, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hpi : (-I * (Real.sqrt (modeEnergy p μ / 2) : ℂ)) *
      (-I * (Real.sqrt (modeEnergy p μ / 2) : ℂ)) = -((modeEnergy p μ : ℂ) / 2) := by
    have hsqrt : (Real.sqrt (modeEnergy p μ / 2) : ℂ) * (Real.sqrt (modeEnergy p μ / 2) : ℂ) =
        (modeEnergy p μ : ℂ) / 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    calc (-I * (Real.sqrt (modeEnergy p μ / 2) : ℂ)) * (-I * (Real.sqrt (modeEnergy p μ / 2) : ℂ))
        = (I * I) * ((Real.sqrt (modeEnergy p μ / 2) : ℂ) *
            (Real.sqrt (modeEnergy p μ / 2) : ℂ)) := by ring
      _ = -((modeEnergy p μ : ℂ) / 2) := by rw [Complex.I_mul_I, hsqrt]; ring
  have hphi : ((modeEnergy p μ ^ 2 : ℝ) : ℂ) *
      (((Real.sqrt (2 * modeEnergy p μ) : ℂ))⁻¹ * ((Real.sqrt (2 * modeEnergy p μ) : ℂ))⁻¹) =
      (modeEnergy p μ : ℂ) / 2 := by
    have hsqrt : (Real.sqrt (2 * modeEnergy p μ) : ℂ) * (Real.sqrt (2 * modeEnergy p μ) : ℂ) =
        2 * (modeEnergy p μ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    rw [← mul_inv, hsqrt]
    push_cast
    field_simp [hEne]
  rw [hpi, hphi]
  have hccr : annihilOp μ * createOp μ = createOp μ * annihilOp μ + 1 := by
    have hc := comm_annihilOp_createOp μ μ
    simp only [↓reduceIte] at hc
    exact eq_add_of_sub_eq' hc
  have hexp1 : (annihilOp μ - createOp μ) * (annihilOp μ - createOp μ) =
      annihilOp μ * annihilOp μ - annihilOp μ * createOp μ -
        createOp μ * annihilOp μ + createOp μ * createOp μ := by
    noncomm_ring
  have hexp2 : (annihilOp μ + createOp μ) * (annihilOp μ + createOp μ) =
      annihilOp μ * annihilOp μ + annihilOp μ * createOp μ +
        createOp μ * annihilOp μ + createOp μ * createOp μ := by
    noncomm_ring
  rw [hexp1, hexp2, hccr]
  module

/-- Eigenvalue equation for `freeHam`: `H₀ |n⟩ = (∑_μ ħ ω_μ n_μ) |n⟩` (Sec. 4, L373). -/
theorem freeHam_ket (p : BosonBoxParams) (n : BoxMode p → ℕ) :
    freeHam p (fockKet n) = (∑ μ : BoxMode p, (modeEnergy p μ * (n μ : ℝ) : ℂ)) • fockKet n := by
  simp only [freeHam, LinearMap.sum_apply, LinearMap.smul_apply, numberOp_ket, smul_smul,
    Finset.sum_smul]
  congr 1

/-- Ground-state theorem for the free Hamiltonian (Sec. 4, L373):
`H₀ |0⟩ = 0` and `Re ⟨ψ | H₀ ψ⟩ ≥ 0` for every state `ψ : BosonicFock (BoxMode p)`. -/
theorem freeHam_vacuum_ground_state (p : BosonBoxParams) :
    freeHam p (fockKet (0 : BoxMode p → ℕ)) = 0 ∧
      ∀ ψ : BosonicFock (BoxMode p), 0 ≤ (fockInner ψ (freeHam p ψ)).re := by
  refine ⟨?_, ?_⟩
  · rw [freeHam_ket]
    simp
  · intro ψ
    have hsum : fockInner ψ (freeHam p ψ) =
        ∑ μ : BoxMode p, (modeEnergy p μ : ℂ) * fockInner (annihilOp μ ψ) (annihilOp μ ψ) := by
      simp only [freeHam, LinearMap.sum_apply, LinearMap.smul_apply, fockInner_sum_right,
        fockInner_smul_right]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      congr 1
      exact fockInner_createOp μ ψ (annihilOp μ ψ)
    rw [hsum, Complex.re_sum]
    refine Finset.sum_nonneg fun μ _ ↦ ?_
    have hre : ((modeEnergy p μ : ℂ) * fockInner (annihilOp μ ψ) (annihilOp μ ψ)).re =
        modeEnergy p μ * (fockInner (annihilOp μ ψ) (annihilOp μ ψ)).re := by
      simp [Complex.mul_re]
    rw [hre]
    refine mul_nonneg (le_of_lt (modeEnergy_pos p μ)) ?_
    simp only [fockInner, Finsupp.sum, Complex.re_sum]
    refine Finset.sum_nonneg fun n _ ↦ ?_
    have hnn : (star (annihilOp μ ψ n) * annihilOp μ ψ n).re =
        (annihilOp μ ψ n).re ^ 2 + (annihilOp μ ψ n).im ^ 2 := by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, sq]
    rw [hnn]
    positivity

/-! ### Quartic Interaction `V` and Exact Normal Ordering (Sec. 4, L353, L376–386) -/

/-- Repaired 3D quartic interaction tensor `V_{μ ν ξ o}` (repaired `main.tex:383–385`),
obtained by multiplying the three 1D `fourSineIntegral_eq` factors over `x, y, z`. -/
noncomputable def boxCoupling (p : BosonBoxParams) (μ ν ξ o : BoxMode p) : ℝ :=
  (p.lam / 24) * (1 / p.volume) * (p.hbar * p.c_light / 4) ^ 3 *
    (1 / (4 * Real.sqrt (modeEnergy p μ * modeEnergy p ν * modeEnergy p ξ * modeEnergy p o))) *
    (fourSineSum (μ.1.val + 1) (ν.1.val + 1) (ξ.1.val + 1) (o.1.val + 1) : ℝ) *
    (fourSineSum (μ.2.1.val + 1) (ν.2.1.val + 1) (ξ.2.1.val + 1) (o.2.1.val + 1) : ℝ) *
    (fourSineSum (μ.2.2.val + 1) (ν.2.2.val + 1) (ξ.2.2.val + 1) (o.2.2.val + 1) : ℝ)

theorem boxCoupling_eq (p : BosonBoxParams) (μ ν ξ o : BoxMode p) :
    boxCoupling p μ ν ξ o =
      (p.lam / 24) * (1 / p.volume) * (p.hbar * p.c_light / 4) ^ 3 *
        (1 / (4 * Real.sqrt (modeEnergy p μ * modeEnergy p ν * modeEnergy p ξ * modeEnergy p o))) *
        (fourSineSum (μ.1.val + 1) (ν.1.val + 1) (ξ.1.val + 1) (o.1.val + 1) : ℝ) *
        (fourSineSum (μ.2.1.val + 1) (ν.2.1.val + 1) (ξ.2.1.val + 1) (o.2.1.val + 1) : ℝ) *
        (fourSineSum (μ.2.2.val + 1) (ν.2.2.val + 1) (ξ.2.2.val + 1) (o.2.2.val + 1) : ℝ) := by
  rfl

/-- Exact identity showing `boxCoupling` equals the product of the 3D box four-sine integrals
from `V = (λ / 4!) (ħ c)³ ∫ φ⁴(r) d³r` (Sec. 4, L353, L383–385). -/
theorem boxCoupling_eq_integrals (p : BosonBoxParams) (μ ν ξ o : BoxMode p) :
    boxCoupling p μ ν ξ o =
      (p.lam / 24) * (p.hbar * p.c_light) ^ 3 *
        (1 / (4 * Real.sqrt (modeEnergy p μ * modeEnergy p ν * modeEnergy p ξ * modeEnergy p o))) *
        ((4 / p.L_x ^ 2) * ∫ r in (0 : ℝ)..p.L_x,
          Real.sin (((μ.1.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_x) *
            Real.sin (((ν.1.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_x) *
            Real.sin (((ξ.1.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_x) *
            Real.sin (((o.1.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_x)) *
        ((4 / p.L_y ^ 2) * ∫ r in (0 : ℝ)..p.L_y,
          Real.sin (((μ.2.1.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_y) *
            Real.sin (((ν.2.1.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_y) *
            Real.sin (((ξ.2.1.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_y) *
            Real.sin (((o.2.1.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_y)) *
        ((4 / p.L_z ^ 2) * ∫ r in (0 : ℝ)..p.L_z,
          Real.sin (((μ.2.2.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_z) *
            Real.sin (((ν.2.2.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_z) *
            Real.sin (((ξ.2.2.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_z) *
            Real.sin (((o.2.2.val + 1 : ℕ) : ℝ) * Real.pi * r / p.L_z)) := by
  rw [fourSineIntegral_eq p.hL_x, fourSineIntegral_eq p.hL_y, fourSineIntegral_eq p.hL_z,
    boxCoupling, BosonBoxParams.volume]
  have hLx : p.L_x ≠ 0 := ne_of_gt p.hL_x
  have hLy : p.L_y ≠ 0 := ne_of_gt p.hL_y
  have hLz : p.L_z ≠ 0 := ne_of_gt p.hL_z
  field_simp [hLx, hLy, hLz]

/-- `S₄` symmetry of `boxCoupling` under all three adjacent transpositions. -/
theorem boxCoupling_swap12 (p : BosonBoxParams) (μ ν ξ o : BoxMode p) :
    boxCoupling p μ ν ξ o = boxCoupling p ν μ ξ o := by
  have he : modeEnergy p μ * modeEnergy p ν * modeEnergy p ξ * modeEnergy p o =
      modeEnergy p ν * modeEnergy p μ * modeEnergy p ξ * modeEnergy p o := by ring
  rw [boxCoupling, boxCoupling, he, fourSineSum_swap12 (μ.1.val + 1),
    fourSineSum_swap12 (μ.2.1.val + 1), fourSineSum_swap12 (μ.2.2.val + 1)]

theorem boxCoupling_swap23 (p : BosonBoxParams) (μ ν ξ o : BoxMode p) :
    boxCoupling p μ ν ξ o = boxCoupling p μ ξ ν o := by
  have he : modeEnergy p μ * modeEnergy p ν * modeEnergy p ξ * modeEnergy p o =
      modeEnergy p μ * modeEnergy p ξ * modeEnergy p ν * modeEnergy p o := by ring
  rw [boxCoupling, boxCoupling, he, fourSineSum_swap23 (μ.1.val + 1),
    fourSineSum_swap23 (μ.2.1.val + 1), fourSineSum_swap23 (μ.2.2.val + 1)]

theorem boxCoupling_swap34 (p : BosonBoxParams) (μ ν ξ o : BoxMode p) :
    boxCoupling p μ ν ξ o = boxCoupling p μ ν o ξ := by
  have he : modeEnergy p μ * modeEnergy p ν * modeEnergy p ξ * modeEnergy p o =
      modeEnergy p μ * modeEnergy p ν * modeEnergy p o * modeEnergy p ξ := by ring
  rw [boxCoupling, boxCoupling, he, fourSineSum_swap34 (μ.1.val + 1),
    fourSineSum_swap34 (μ.2.1.val + 1), fourSineSum_swap34 (μ.2.2.val + 1)]

/-- Unexpanded quartic interaction `V = ∑ V_{μνξo} (a_μ+a†_μ)(a_ν+a†_ν)(a_ξ+a†_ξ)(a_o+a†_o)`. -/
noncomputable def quarticHam (p : BosonBoxParams) : Module.End ℂ (BosonicFock (BoxMode p)) :=
  ∑ μ : BoxMode p, ∑ ν : BoxMode p, ∑ ξ : BoxMode p, ∑ o : BoxMode p,
    (boxCoupling p μ ν ξ o : ℂ) •
      ((annihilOp μ + createOp μ) * (annihilOp ν + createOp ν) *
       (annihilOp ξ + createOp ξ) * (annihilOp o + createOp o))

/-- Normal-ordered quartic interaction `V` from Sec. 4 (`main.tex:377–379`). -/
noncomputable def quarticHamNormal (p : BosonBoxParams) :
    Module.End ℂ (BosonicFock (BoxMode p)) :=
  ∑ μ : BoxMode p, ∑ ν : BoxMode p, ∑ ξ : BoxMode p, ∑ o : BoxMode p,
    (boxCoupling p μ ν ξ o : ℂ) •
      ((if μ = ν ∧ ξ = o then (3 : ℂ) else 0) • (1 : Module.End ℂ (BosonicFock (BoxMode p))) +
       (if μ = ν then (6 : ℂ) else 0) • (annihilOp ξ * annihilOp o) +
       (if μ = ν then (12 : ℂ) else 0) • (createOp ξ * annihilOp o) +
       (if μ = ν then (6 : ℂ) else 0) • (createOp ξ * createOp o) +
       annihilOp μ * annihilOp ν * annihilOp ξ * annihilOp o +
       (4 : ℂ) • (createOp μ * annihilOp ν * annihilOp ξ * annihilOp o) +
       (6 : ℂ) • (createOp μ * createOp ν * annihilOp ξ * annihilOp o) +
       (4 : ℂ) • (createOp μ * createOp ν * createOp ξ * annihilOp o) +
       createOp μ * createOp ν * createOp ξ * createOp o)

/-- Pointwise 16-term CCR normal ordering in any abstract ring `R`. -/
private lemma quartic_expand_ring {Mode R : Type*} [DecidableEq Mode] [Ring R]
    (a d : Mode → R)
    (had : ∀ x y, a x * d y = d y * a x + (if x = y then 1 else 0))
    (x y z w : Mode) :
    let δ : Mode → Mode → R := fun u v ↦ if u = v then 1 else 0
    (a x + d x) * (a y + d y) * (a z + d z) * (a w + d w) =
      a x * a y * a z * a w +
      (d x * a y * a z * a w + d y * a x * a z * a w +
        d z * a x * a y * a w + d w * a x * a y * a z) +
      (d x * d y * a z * a w + d x * d z * a y * a w + d x * d w * a y * a z +
        d y * d z * a x * a w + d y * d w * a x * a z + d z * d w * a x * a y) +
      (d x * d y * d z * a w + d x * d y * d w * a z +
        d x * d z * d w * a y + d y * d z * d w * a x) +
      d x * d y * d z * d w +
      (δ x y * (a z * a w) + δ x z * (a y * a w) + δ y z * (a x * a w) +
        δ x w * (a y * a z) + δ y w * (a x * a z) + δ z w * (a x * a y)) +
      (δ y z * (d x * a w) + δ y w * (d x * a z) + δ z w * (d x * a y) +
        δ x y * (d z * a w) + δ x z * (d y * a w) + δ x y * (d w * a z) +
        δ x w * (d y * a z) + δ z w * (d y * a x) + δ x z * (d w * a y) +
        δ x w * (d z * a y) + δ y z * (d w * a x) + δ y w * (d z * a x)) +
      (δ z w * (d x * d y) + δ y z * (d x * d w) + δ y w * (d x * d z) +
        δ x y * (d z * d w) + δ x z * (d y * d w) + δ x w * (d y * d z)) +
      (δ x y * δ z w + δ x z * δ y w + δ x w * δ y z) := by
  intro δ
  have hδc : ∀ u v (T : R), T * δ u v = δ u v * T := fun u v T ↦ by
    dsimp only [δ]; split_ifs <;> simp
  have h_a_dd : ∀ u v w, a u * (d v * d w) = d v * d w * a u + δ u v * d w + δ u w * d v := by
    intro u v w
    calc a u * (d v * d w) = (a u * d v) * d w := by noncomm_ring
      _ = (d v * a u + δ u v) * d w := by rw [had u v]
      _ = d v * (a u * d w) + δ u v * d w := by noncomm_ring
      _ = d v * (d w * a u + δ u w) + δ u v * d w := by rw [had u w]
      _ = d v * d w * a u + d v * δ u w + δ u v * d w := by noncomm_ring
      _ = d v * d w * a u + δ u w * d v + δ u v * d w := by rw [hδc u w (d v)]
      _ = d v * d w * a u + δ u v * d w + δ u w * d v := by noncomm_ring
  have h_aa_d : ∀ u v w, a u * a v * d w = d w * a u * a v + δ u w * a v + δ v w * a u := by
    intro u v w
    calc a u * a v * d w = a u * (a v * d w) := by noncomm_ring
      _ = a u * (d w * a v + δ v w) := by rw [had v w]
      _ = (a u * d w) * a v + a u * δ v w := by noncomm_ring
      _ = (d w * a u + δ u w) * a v + δ v w * a u := by rw [had u w, hδc v w (a u)]
      _ = d w * a u * a v + δ u w * a v + δ v w * a u := by noncomm_ring
  have t3 : a x * d y * a z * a w = d y * a x * a z * a w + δ x y * (a z * a w) := by
    rw [had x y]; noncomm_ring
  have t4 : a x * a y * d z * a w =
      d z * a x * a y * a w + δ x z * (a y * a w) + δ y z * (a x * a w) := by
    rw [h_aa_d x y z]; noncomm_ring
  have t5 : a x * a y * a z * d w =
      d w * a x * a y * a z + δ x w * (a y * a z) + δ y w * (a x * a z) +
        δ z w * (a x * a y) := by
    calc a x * a y * a z * d w = a x * (a y * a z * d w) := by noncomm_ring
      _ = a x * (d w * a y * a z + δ y w * a z + δ z w * a y) := by rw [h_aa_d y z w]
      _ = (a x * d w) * a y * a z + (a x * δ y w) * a z + (a x * δ z w) * a y := by noncomm_ring
      _ = (d w * a x + δ x w) * a y * a z + (δ y w * a x) * a z + (δ z w * a x) * a y := by
            rw [had x w, hδc y w (a x), hδc z w (a x)]
      _ = _ := by noncomm_ring
  have t7 : d x * a y * d z * a w = d x * d z * a y * a w + δ y z * (d x * a w) := by
    calc d x * a y * d z * a w = d x * (a y * d z) * a w := by noncomm_ring
      _ = d x * (d z * a y + δ y z) * a w := by rw [had y z]
      _ = d x * d z * a y * a w + (d x * δ y z) * a w := by noncomm_ring
      _ = _ := by rw [hδc y z (d x)]; noncomm_ring
  have t8 : d x * a y * a z * d w =
      d x * d w * a y * a z + δ y w * (d x * a z) + δ z w * (d x * a y) := by
    calc d x * a y * a z * d w = d x * (a y * a z * d w) := by noncomm_ring
      _ = d x * (d w * a y * a z + δ y w * a z + δ z w * a y) := by rw [h_aa_d y z w]
      _ = d x * d w * a y * a z + (d x * δ y w) * a z + (d x * δ z w) * a y := by noncomm_ring
      _ = _ := by rw [hδc y w (d x), hδc z w (d x)]; noncomm_ring
  have t9 : a x * d y * d z * a w =
      d y * d z * a x * a w + δ x y * (d z * a w) + δ x z * (d y * a w) := by
    calc a x * d y * d z * a w = (a x * (d y * d z)) * a w := by noncomm_ring
      _ = _ := by rw [h_a_dd x y z]; noncomm_ring
  have t10 : a x * d y * a z * d w =
      d y * d w * a x * a z + δ x y * (d w * a z) + δ x w * (d y * a z) +
        δ z w * (d y * a x) + δ x y * δ z w := by
    calc a x * d y * a z * d w = (d y * a x + δ x y) * (d w * a z + δ z w) := by
            rw [mul_assoc (a x * d y), had x y, had z w]
      _ = d y * (a x * d w) * a z + (d y * a x) * δ z w +
            δ x y * (d w * a z) + δ x y * δ z w := by noncomm_ring
      _ = d y * (d w * a x + δ x w) * a z + δ z w * (d y * a x) +
            δ x y * (d w * a z) + δ x y * δ z w := by rw [had x w, hδc z w (d y * a x)]
      _ = d y * d w * a x * a z + (d y * δ x w) * a z + δ z w * (d y * a x) +
            δ x y * (d w * a z) + δ x y * δ z w := by noncomm_ring
      _ = _ := by rw [hδc x w (d y)]; noncomm_ring
  have t11 : a x * a y * d z * d w =
      d z * d w * a x * a y + δ x z * (d w * a y) + δ x w * (d z * a y) +
        δ y z * (d w * a x) + δ y w * (d z * a x) + δ x z * δ y w + δ x w * δ y z := by
    calc a x * a y * d z * d w = a x * (a y * (d z * d w)) := by noncomm_ring
      _ = a x * (d z * d w * a y + δ y z * d w + δ y w * d z) := by rw [h_a_dd y z w]
      _ = (a x * (d z * d w)) * a y + (a x * δ y z) * d w + (a x * δ y w) * d z := by noncomm_ring
      _ = (d z * d w * a x + δ x z * d w + δ x w * d z) * a y +
            (δ y z * a x) * d w + (δ y w * a x) * d z := by
            rw [h_a_dd x z w, hδc y z (a x), hδc y w (a x)]
      _ = d z * d w * a x * a y + δ x z * (d w * a y) + δ x w * (d z * a y) +
            δ y z * (a x * d w) + δ y w * (a x * d z) := by noncomm_ring
      _ = d z * d w * a x * a y + δ x z * (d w * a y) + δ x w * (d z * a y) +
            δ y z * (d w * a x + δ x w) + δ y w * (d z * a x + δ x z) := by
            rw [had x w, had x z]
      _ = d z * d w * a x * a y + δ x z * (d w * a y) + δ x w * (d z * a y) +
            δ y z * (d w * a x) + δ y w * (d z * a x) + δ y w * δ x z + δ y z * δ x w := by
            noncomm_ring
      _ = _ := by rw [hδc x z (δ y w), hδc x w (δ y z)]
  have t13 : d x * d y * a z * d w = d x * d y * d w * a z + δ z w * (d x * d y) := by
    calc d x * d y * a z * d w = d x * d y * (a z * d w) := by noncomm_ring
      _ = d x * d y * (d w * a z + δ z w) := by rw [had z w]
      _ = d x * d y * d w * a z + (d x * d y) * δ z w := by noncomm_ring
      _ = _ := by rw [hδc z w (d x * d y)]
  have t14 : d x * a y * d z * d w =
      d x * d z * d w * a y + δ y z * (d x * d w) + δ y w * (d x * d z) := by
    calc d x * a y * d z * d w = d x * (a y * (d z * d w)) := by noncomm_ring
      _ = d x * (d z * d w * a y + δ y z * d w + δ y w * d z) := by rw [h_a_dd y z w]
      _ = d x * d z * d w * a y + (d x * δ y z) * d w + (d x * δ y w) * d z := by noncomm_ring
      _ = _ := by rw [hδc y z (d x), hδc y w (d x)]; noncomm_ring
  have t15 : a x * d y * d z * d w =
      d y * d z * d w * a x + δ x y * (d z * d w) + δ x z * (d y * d w) +
        δ x w * (d y * d z) := by
    calc a x * d y * d z * d w = (a x * (d y * d z)) * d w := by noncomm_ring
      _ = (d y * d z * a x + δ x y * d z + δ x z * d y) * d w := by rw [h_a_dd x y z]
      _ = d y * d z * (a x * d w) + δ x y * (d z * d w) + δ x z * (d y * d w) := by noncomm_ring
      _ = d y * d z * (d w * a x + δ x w) + δ x y * (d z * d w) + δ x z * (d y * d w) := by
            rw [had x w]
      _ = d y * d z * d w * a x + (d y * d z) * δ x w + δ x y * (d z * d w) +
            δ x z * (d y * d w) := by noncomm_ring
      _ = _ := by rw [hδc x w (d y * d z)]; noncomm_ring
  have hexpand : (a x + d x) * (a y + d y) * (a z + d z) * (a w + d w) =
      a x * a y * a z * a w + d x * a y * a z * a w + a x * d y * a z * a w +
      a x * a y * d z * a w + a x * a y * a z * d w + d x * d y * a z * a w +
      d x * a y * d z * a w + d x * a y * a z * d w + a x * d y * d z * a w +
      a x * d y * a z * d w + a x * a y * d z * d w + d x * d y * d z * a w +
      d x * d y * a z * d w + d x * a y * d z * d w + a x * d y * d z * d w +
      d x * d y * d z * d w := by
    noncomm_ring
  rw [hexpand, t3, t4, t5, t7, t8, t9, t10, t11, t13, t14, t15]
  abel

/-- Abstract `S₄`-symmetrized quartic normal ordering over any `ℂ`-algebra `R`. -/
private lemma quartic_normal_order_alg {Mode R : Type*} [Fintype Mode] [DecidableEq Mode]
    [Ring R] [Module ℂ R]
    (a d : Mode → R)
    (had : ∀ x y, a x * d y = d y * a x + (if x = y then 1 else 0))
    (V : Mode → Mode → Mode → Mode → ℂ)
    (h12 : ∀ x y z w, V x y z w = V y x z w)
    (h23 : ∀ x y z w, V x y z w = V x z y w)
    (h34 : ∀ x y z w, V x y z w = V x y w z) :
    (∑ μ : Mode, ∑ ν : Mode, ∑ ξ : Mode, ∑ o : Mode,
      V μ ν ξ o • ((a μ + d μ) * (a ν + d ν) * (a ξ + d ξ) * (a o + d o))) =
    ∑ μ : Mode, ∑ ν : Mode, ∑ ξ : Mode, ∑ o : Mode,
      V μ ν ξ o •
        ((if μ = ν ∧ ξ = o then (3 : ℂ) else 0) • (1 : R) +
         (if μ = ν then (6 : ℂ) else 0) • (a ξ * a o) +
         (if μ = ν then (12 : ℂ) else 0) • (d ξ * a o) +
         (if μ = ν then (6 : ℂ) else 0) • (d ξ * d o) +
         a μ * a ν * a ξ * a o +
         (4 : ℂ) • (d μ * a ν * a ξ * a o) +
         (6 : ℂ) • (d μ * d ν * a ξ * a o) +
         (4 : ℂ) • (d μ * d ν * d ξ * a o) +
         d μ * d ν * d ξ * d o) := by
  let δ : Mode → Mode → R := fun u v ↦ if u = v then 1 else 0
  let S : (Mode → Mode → Mode → Mode → R) → R :=
    fun F ↦ ∑ x, ∑ y, ∑ z, ∑ w, V x y z w • F x y z w
  have hS_add : ∀ F G, S (fun x y z w ↦ F x y z w + G x y z w) = S F + S G := fun F G ↦ by
    simp only [S, smul_add, Finset.sum_add_distrib]
  have hS_smul : ∀ (c : ℂ) F, S (fun x y z w ↦ c • F x y z w) = c • S F := fun c F ↦ by
    simp only [S, Finset.smul_sum, smul_comm c]
  have hS12 : ∀ F, S (fun x y z w ↦ F y x z w) = S F := fun F ↦ by
    dsimp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by rw [h12 x y z w]
  have hS23 : ∀ F, S (fun x y z w ↦ F x z y w) = S F := fun F ↦ by
    dsimp only [S]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun w _ ↦ by rw [h23 x y z w]
  have hS34 : ∀ F, S (fun x y z w ↦ F x y w z) = S F := fun F ↦ by
    dsimp only [S]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ by rw [h34 x y z w]
  have hδδ : ∀ x y z w : Mode,
      (if x = y ∧ z = w then (3 : ℂ) else 0) • (1 : R) = (3 : ℂ) • (δ x y * δ z w) := by
    intro x y z w; by_cases hxy : x = y <;> by_cases hzw : z = w <;> simp [δ, hxy, hzw]
  have hδT : ∀ (c : ℂ) (x y : Mode) (T : R),
      (if x = y then c else 0) • T = c • (δ x y * T) := by
    intro c x y T; by_cases hxy : x = y <;> simp [δ, hxy]
  change S (fun μ ν ξ o ↦ (a μ + d μ) * (a ν + d ν) * (a ξ + d ξ) * (a o + d o)) = S _
  have hL : S (fun μ ν ξ o ↦ (a μ + d μ) * (a ν + d ν) * (a ξ + d ξ) * (a o + d o)) =
      S (fun x y z w ↦ a x * a y * a z * a w) +
      S (fun x y z w ↦ d x * a y * a z * a w + d y * a x * a z * a w +
        d z * a x * a y * a w + d w * a x * a y * a z) +
      S (fun x y z w ↦ d x * d y * a z * a w + d x * d z * a y * a w + d x * d w * a y * a z +
        d y * d z * a x * a w + d y * d w * a x * a z + d z * d w * a x * a y) +
      S (fun x y z w ↦ d x * d y * d z * a w + d x * d y * d w * a z +
        d x * d z * d w * a y + d y * d z * d w * a x) +
      S (fun x y z w ↦ d x * d y * d z * d w) +
      S (fun x y z w ↦ δ x y * (a z * a w) + δ x z * (a y * a w) + δ y z * (a x * a w) +
        δ x w * (a y * a z) + δ y w * (a x * a z) + δ z w * (a x * a y)) +
      S (fun x y z w ↦ δ y z * (d x * a w) + δ y w * (d x * a z) + δ z w * (d x * a y) +
        δ x y * (d z * a w) + δ x z * (d y * a w) + δ x y * (d w * a z) +
        δ x w * (d y * a z) + δ z w * (d y * a x) + δ x z * (d w * a y) +
        δ x w * (d z * a y) + δ y z * (d w * a x) + δ y w * (d z * a x)) +
      S (fun x y z w ↦ δ z w * (d x * d y) + δ y z * (d x * d w) + δ y w * (d x * d z) +
        δ x y * (d z * d w) + δ x z * (d y * d w) + δ x w * (d y * d z)) +
      S (fun x y z w ↦ δ x y * δ z w + δ x z * δ y w + δ x w * δ y z) := by
    have hfun : (fun μ ν ξ o ↦ (a μ + d μ) * (a ν + d ν) * (a ξ + d ξ) * (a o + d o)) = _ :=
      funext fun μ ↦ funext fun ν ↦ funext fun ξ ↦ funext fun o ↦
        quartic_expand_ring a d had μ ν ξ o
    rw [hfun]
    iterate 8 rw [hS_add]
  have hR : S (fun μ ν ξ o ↦
        (if μ = ν ∧ ξ = o then (3 : ℂ) else 0) • (1 : R) +
        (if μ = ν then (6 : ℂ) else 0) • (a ξ * a o) +
        (if μ = ν then (12 : ℂ) else 0) • (d ξ * a o) +
        (if μ = ν then (6 : ℂ) else 0) • (d ξ * d o) +
        a μ * a ν * a ξ * a o +
        (4 : ℂ) • (d μ * a ν * a ξ * a o) +
        (6 : ℂ) • (d μ * d ν * a ξ * a o) +
        (4 : ℂ) • (d μ * d ν * d ξ * a o) +
        d μ * d ν * d ξ * d o) =
      (3 : ℂ) • S (fun x y z w ↦ δ x y * δ z w) +
      (6 : ℂ) • S (fun x y z w ↦ δ x y * (a z * a w)) +
      (12 : ℂ) • S (fun x y z w ↦ δ x y * (d z * a w)) +
      (6 : ℂ) • S (fun x y z w ↦ δ x y * (d z * d w)) +
      S (fun x y z w ↦ a x * a y * a z * a w) +
      (4 : ℂ) • S (fun x y z w ↦ d x * a y * a z * a w) +
      (6 : ℂ) • S (fun x y z w ↦ d x * d y * a z * a w) +
      (4 : ℂ) • S (fun x y z w ↦ d x * d y * d z * a w) +
      S (fun x y z w ↦ d x * d y * d z * d w) := by
    iterate 8 rw [hS_add]
    have e1 : S (fun x y z w ↦ (if x = y ∧ z = w then (3 : ℂ) else 0) • (1 : R)) =
        (3 : ℂ) • S (fun x y z w ↦ δ x y * δ z w) := by
      rw [← hS_smul]; exact congrArg S (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
        funext fun _ ↦ hδδ _ _ _ _)
    have e2 : S (fun x y z w ↦ (if x = y then (6 : ℂ) else 0) • (a z * a w)) =
        (6 : ℂ) • S (fun x y z w ↦ δ x y * (a z * a w)) := by
      rw [← hS_smul]; exact congrArg S (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
        funext fun _ ↦ hδT _ _ _ _)
    have e3 : S (fun x y z w ↦ (if x = y then (12 : ℂ) else 0) • (d z * a w)) =
        (12 : ℂ) • S (fun x y z w ↦ δ x y * (d z * a w)) := by
      rw [← hS_smul]; exact congrArg S (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
        funext fun _ ↦ hδT _ _ _ _)
    have e4 : S (fun x y z w ↦ (if x = y then (6 : ℂ) else 0) • (d z * d w)) =
        (6 : ℂ) • S (fun x y z w ↦ δ x y * (d z * d w)) := by
      rw [← hS_smul]; exact congrArg S (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
        funext fun _ ↦ hδT _ _ _ _)
    rw [e1, e2, e3, e4, hS_smul, hS_smul, hS_smul]
  have g1 : S (fun x y z w ↦ d x * a y * a z * a w + d y * a x * a z * a w +
        d z * a x * a y * a w + d w * a x * a y * a z) =
      (4 : ℂ) • S (fun x y z w ↦ d x * a y * a z * a w) := by
    simp only [hS_add]
    have q1 := hS12 (fun x y z w ↦ d x * a y * a z * a w)
    have q2 := (hS23 (fun x y z w ↦ d y * a x * a z * a w)).trans q1
    have q3 := (hS34 (fun x y z w ↦ d z * a x * a y * a w)).trans q2
    rw [q1, q2, q3]; module
  have g2 : S (fun x y z w ↦ d x * d y * a z * a w + d x * d z * a y * a w +
        d x * d w * a y * a z + d y * d z * a x * a w +
        d y * d w * a x * a z + d z * d w * a x * a y) =
      (6 : ℂ) • S (fun x y z w ↦ d x * d y * a z * a w) := by
    simp only [hS_add]
    have q2 := hS23 (fun x y z w ↦ d x * d y * a z * a w)
    have q3 := (hS34 (fun x y z w ↦ d x * d z * a y * a w)).trans q2
    have q4 := (hS12 (fun x y z w ↦ d x * d z * a y * a w)).trans q2
    have q5 := (hS12 (fun x y z w ↦ d x * d w * a y * a z)).trans q3
    have q6 := (hS23 (fun x y z w ↦ d y * d w * a x * a z)).trans q5
    rw [q2, q3, q4, q5, q6]; module
  have g3 : S (fun x y z w ↦ d x * d y * d z * a w + d x * d y * d w * a z +
        d x * d z * d w * a y + d y * d z * d w * a x) =
      (4 : ℂ) • S (fun x y z w ↦ d x * d y * d z * a w) := by
    simp only [hS_add]
    have q2 := hS34 (fun x y z w ↦ d x * d y * d z * a w)
    have q3 := (hS23 (fun x y z w ↦ d x * d y * d w * a z)).trans q2
    have q4 := (hS12 (fun x y z w ↦ d x * d z * d w * a y)).trans q3
    rw [q2, q3, q4]; module
  have g4 : S (fun x y z w ↦ δ x y * (a z * a w) + δ x z * (a y * a w) +
        δ y z * (a x * a w) + δ x w * (a y * a z) + δ y w * (a x * a z) +
        δ z w * (a x * a y)) =
      (6 : ℂ) • S (fun x y z w ↦ δ x y * (a z * a w)) := by
    simp only [hS_add]
    have q2 := hS23 (fun x y z w ↦ δ x y * (a z * a w))
    have q3 := (hS12 (fun x y z w ↦ δ x z * (a y * a w))).trans q2
    have q4 := (hS34 (fun x y z w ↦ δ x z * (a y * a w))).trans q2
    have q5 := (hS12 (fun x y z w ↦ δ x w * (a y * a z))).trans q4
    have q6 := (hS23 (fun x y z w ↦ δ y w * (a x * a z))).trans q5
    rw [q2, q3, q4, q5, q6]; module
  have g5 : S (fun x y z w ↦ δ y z * (d x * a w) + δ y w * (d x * a z) +
        δ z w * (d x * a y) + δ x y * (d z * a w) + δ x z * (d y * a w) +
        δ x y * (d w * a z) + δ x w * (d y * a z) + δ z w * (d y * a x) +
        δ x z * (d w * a y) + δ x w * (d z * a y) + δ y z * (d w * a x) +
        δ y w * (d z * a x)) =
      (12 : ℂ) • S (fun x y z w ↦ δ x y * (d z * a w)) := by
    simp only [hS_add]
    have q1 := hS34 (fun x y z w ↦ δ x y * (d z * a w))
    have q2 := hS23 (fun x y z w ↦ δ x y * (d z * a w))
    have q3 := (hS23 (fun x y z w ↦ δ x y * (d w * a z))).trans q1
    have q4 := (hS12 (fun x y z w ↦ δ x z * (d y * a w))).trans q2
    have q5 := (hS12 (fun x y z w ↦ δ x z * (d w * a y))).trans q3
    have q6 := (hS34 (fun x y z w ↦ δ x z * (d y * a w))).trans q2
    have q7 := (hS34 (fun x y z w ↦ δ x z * (d w * a y))).trans q3
    have q8 := (hS12 (fun x y z w ↦ δ x w * (d y * a z))).trans q6
    have q9 := (hS12 (fun x y z w ↦ δ x w * (d z * a y))).trans q7
    have q10 := (hS23 (fun x y z w ↦ δ y w * (d x * a z))).trans q8
    have q11 := (hS12 (fun x y z w ↦ δ z w * (d x * a y))).trans q10
    rw [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11]; module
  have g6 : S (fun x y z w ↦ δ z w * (d x * d y) + δ y z * (d x * d w) +
        δ y w * (d x * d z) + δ x y * (d z * d w) + δ x z * (d y * d w) +
        δ x w * (d y * d z)) =
      (6 : ℂ) • S (fun x y z w ↦ δ x y * (d z * d w)) := by
    simp only [hS_add]
    have q1 := hS23 (fun x y z w ↦ δ x y * (d z * d w))
    have q2 := (hS12 (fun x y z w ↦ δ x z * (d y * d w))).trans q1
    have q3 := (hS34 (fun x y z w ↦ δ x z * (d y * d w))).trans q1
    have q4 := (hS12 (fun x y z w ↦ δ x w * (d y * d z))).trans q3
    have q5 := (hS23 (fun x y z w ↦ δ y w * (d x * d z))).trans q4
    rw [q1, q2, q3, q4, q5]; module
  have g7 : S (fun x y z w ↦ δ x y * δ z w + δ x z * δ y w + δ x w * δ y z) =
      (3 : ℂ) • S (fun x y z w ↦ δ x y * δ z w) := by
    simp only [hS_add]
    have q1 := hS23 (fun x y z w ↦ δ x y * δ z w)
    have q2 := (hS34 (fun x y z w ↦ δ x z * δ y w)).trans q1
    rw [q1, q2]; module
  rw [hL, hR, g1, g2, g3, g4, g5, g6, g7]
  abel

/-- **General Quartic Normal-Ordering Theorem** (Sec. 4, `main.tex:377–379`):
for ANY finite mode set `Mode` and ANY `S₄`-symmetric coupling tensor `V : Mode⁴ → ℂ`,
expanding `(a_μ + a†_μ)(a_ν + a†_ν)(a_ξ + a†_ξ)(a_o + a†_o)` and normal-ordering via the
bosonic CCR yields exact coefficients `(3, 6, 12, 6, 1, 4, 6, 4, 1)`. -/
theorem quartic_normal_order {Mode : Type*} [Fintype Mode] [DecidableEq Mode]
    (V : Mode → Mode → Mode → Mode → ℂ)
    (h12 : ∀ a b c d, V a b c d = V b a c d)
    (h23 : ∀ a b c d, V a b c d = V a c b d)
    (h34 : ∀ a b c d, V a b c d = V a b d c) :
    (∑ μ : Mode, ∑ ν : Mode, ∑ ξ : Mode, ∑ o : Mode,
      V μ ν ξ o • ((annihilOp μ + createOp μ) * (annihilOp ν + createOp ν) *
        (annihilOp ξ + createOp ξ) * (annihilOp o + createOp o))) =
    ∑ μ : Mode, ∑ ν : Mode, ∑ ξ : Mode, ∑ o : Mode,
      V μ ν ξ o •
        ((if μ = ν ∧ ξ = o then (3 : ℂ) else 0) • (1 : Module.End ℂ (BosonicFock Mode)) +
         (if μ = ν then (6 : ℂ) else 0) • (annihilOp ξ * annihilOp o) +
         (if μ = ν then (12 : ℂ) else 0) • (createOp ξ * annihilOp o) +
         (if μ = ν then (6 : ℂ) else 0) • (createOp ξ * createOp o) +
         annihilOp μ * annihilOp ν * annihilOp ξ * annihilOp o +
         (4 : ℂ) • (createOp μ * annihilOp ν * annihilOp ξ * annihilOp o) +
         (6 : ℂ) • (createOp μ * createOp ν * annihilOp ξ * annihilOp o) +
         (4 : ℂ) • (createOp μ * createOp ν * createOp ξ * annihilOp o) +
         createOp μ * createOp ν * createOp ξ * createOp o) :=
  quartic_normal_order_alg annihilOp createOp
    (fun μ ν ↦ eq_add_of_sub_eq' (comm_annihilOp_createOp μ ν)) V h12 h23 h34

theorem quarticHam_eq (p : BosonBoxParams) :
    quarticHam p =
      ∑ μ : BoxMode p, ∑ ν : BoxMode p, ∑ ξ : BoxMode p, ∑ o : BoxMode p,
        (boxCoupling p μ ν ξ o : ℂ) •
          ((annihilOp μ + createOp μ) * (annihilOp ν + createOp ν) *
           (annihilOp ξ + createOp ξ) * (annihilOp o + createOp o)) := by
  rfl

theorem quarticHamNormal_eq (p : BosonBoxParams) :
    quarticHamNormal p =
      ∑ μ : BoxMode p, ∑ ν : BoxMode p, ∑ ξ : BoxMode p, ∑ o : BoxMode p,
        (boxCoupling p μ ν ξ o : ℂ) •
          ((if μ = ν ∧ ξ = o then (3 : ℂ) else 0) •
              (1 : Module.End ℂ (BosonicFock (BoxMode p))) +
           (if μ = ν then (6 : ℂ) else 0) • (annihilOp ξ * annihilOp o) +
           (if μ = ν then (12 : ℂ) else 0) • (createOp ξ * annihilOp o) +
           (if μ = ν then (6 : ℂ) else 0) • (createOp ξ * createOp o) +
           annihilOp μ * annihilOp ν * annihilOp ξ * annihilOp o +
           (4 : ℂ) • (createOp μ * annihilOp ν * annihilOp ξ * annihilOp o) +
           (6 : ℂ) • (createOp μ * createOp ν * annihilOp ξ * annihilOp o) +
           (4 : ℂ) • (createOp μ * createOp ν * createOp ξ * annihilOp o) +
           createOp μ * createOp ν * createOp ξ * createOp o) := by
  rfl

/-- **Normal-Ordering Theorem for the 3D Bosonic Interaction `V`** (Sec. 4, `main.tex:377–379`):
`quarticHam p = quarticHamNormal p`. -/
theorem quarticHam_eq_normal (p : BosonBoxParams) :
    quarticHam p = quarticHamNormal p :=
  quartic_normal_order (fun μ ν ξ o ↦ (boxCoupling p μ ν ξ o : ℂ))
    (fun μ ν ξ o ↦ by exact_mod_cast boxCoupling_swap12 p μ ν ξ o)
    (fun μ ν ξ o ↦ by exact_mod_cast boxCoupling_swap23 p μ ν ξ o)
    (fun μ ν ξ o ↦ by exact_mod_cast boxCoupling_swap34 p μ ν ξ o)

end Papers.arxiv_2011_08942
