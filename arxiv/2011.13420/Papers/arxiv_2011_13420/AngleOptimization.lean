module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2011_13420.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# MAX-$3$-CUT Angle Optimization Without Gradient Descent

Formalization of Appendix A (`sec:optnograddescent`, `main.tex:1009-1074`) and the Section 5
time-reversal energy symmetry (`main.tex:899`) of `arXiv:2011.13420`:

- $X$-eigenbasis expansion of two-qudit expectation values (`main.tex:1018`) and the
  `Z^r ⊗ Z^{-r}` formula `eq:zzexpectidentity` (`main.tex:1022`).
- Reduction of the $k = 3$ level-$1$ QAOA energy `E(β)` to
  `C + Re ∑_{a ∈ ZMod 3} g_a e^{i (3 β_a - \bar{β})}` (`main.tex:1039-1048`) and linear
  reparameterization to `θ₀ + θ₁ + θ₂ = 0`.
- Analytic maximization over `θ₁` (`main.tex:1059-1068`) yielding
  `F''(z) = Re(g_0 z) + |g_1 + g_2^* z|` on the unit circle `|z| = 1`.
- Exact degree-4 polynomial reduction `anglePoly g f` (`main.tex:1069-1073`): for `|z| = 1`,
  `F''(z) = f ↔ p_f(z) = 0 ∧ Re(g_0 z) ≤ f`.
- Energy time-reversal symmetry `E((β₀, β₁, β₂), γ) = E((-β₀, -β₂, -β₁), -γ)` (`main.tex:899`)
  and exact `γ ∈ [0, π]` domain reduction for level-$1$ QAOA, together with a concrete witness
  for the parenthetical index swap in `main.tex:899`.
-/

public section

namespace Papers.arxiv_2011_13420

open Complex Matrix Polynomial SimpleGraph
open scoped BigOperators Matrix Kronecker

/-! ### Two-Qudit $X$-Eigenbasis Expansion (`main.tex:1016-1023`) -/

/-- Helper for summing over `ZMod 3`. -/
private theorem sum_zmod_three {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ a : ZMod 3, f a = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- Two-qudit $X$-eigenbasis vector `|φ_p ⊗ φ_q⟩` on `ZMod k × ZMod k` (`main.tex:1016`). -/
noncomputable def phiPairVec (k : ℕ) (p q : ZMod k) : (ZMod k × ZMod k) → ℂ :=
  fun x ↦ phiVec k p x.1 * phiVec k q x.2

/-- Orthonormality of `{|φ_p ⊗ φ_q⟩}` on `ZMod k × ZMod k`. -/
theorem dotProduct_star_phiPairVec {k : ℕ} [NeZero k] (p q p' q' : ZMod k) :
    star (phiPairVec k p q) ⬝ᵥ phiPairVec k p' q' =
      by classical exact if p = p' ∧ q = q' then 1 else 0 := by
  classical
  have h1 :
      star (phiPairVec k p q) ⬝ᵥ phiPairVec k p' q' =
        (star (phiVec k p) ⬝ᵥ phiVec k p') * (star (phiVec k q) ⬝ᵥ phiVec k q') := by
    simp only [dotProduct, Pi.star_apply, phiPairVec, star_mul', Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    congr 1; ext a
    rw [Finset.mul_sum]
    congr 1; ext b; ring
  rw [h1, dotProduct_star_phiVec, dotProduct_star_phiVec]
  by_cases hp : p = p' <;> by_cases hq : q = q' <;> simp [hp, hq]

/-- Two-qudit matrix element `⟨φ_p ⊗ φ_q | M | φ_{p'} ⊗ φ_{q'}⟩`. -/
noncomputable def phiPairMatElem {k : ℕ} [NeZero k]
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) (p q p' q' : ZMod k) : ℂ :=
  star (phiPairVec k p q) ⬝ᵥ (M *ᵥ phiPairVec k p' q')

/-- Hermitian symmetry of `phiPairMatElem`:
`star ⟨φ_p ⊗ φ_q | ρ | φ_{p'} ⊗ φ_{q'}⟩ = ⟨φ_{p'} ⊗ φ_{q'} | ρ | φ_p ⊗ φ_q⟩`. -/
theorem star_phiPairMatElem_of_isHermitian {k : ℕ} [NeZero k]
    {ρ : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ} (hρ : ρ.IsHermitian)
    (p q p' q' : ZMod k) :
    star (phiPairMatElem ρ p q p' q') = phiPairMatElem ρ p' q' p q := by
  unfold phiPairMatElem
  calc star (star (phiPairVec k p q) ⬝ᵥ (ρ *ᵥ phiPairVec k p' q'))
      = star (ρ *ᵥ phiPairVec k p' q') ⬝ᵥ phiPairVec k p q := by
        rw [star_dotProduct, star_star, dotProduct_comm]
    _ = (star (phiPairVec k p' q') ᵥ* ρᴴ) ⬝ᵥ phiPairVec k p q := by
        rw [Matrix.star_mulVec]
    _ = star (phiPairVec k p' q') ⬝ᵥ (ρ *ᵥ phiPairVec k p q) := by
        rw [hρ.eq, Matrix.dotProduct_mulVec]

/-- Trace of any two-qudit matrix in the `{|φ_p ⊗ φ_q⟩}` orthonormal basis. -/
theorem trace_eq_sum_phiPairMatElem {k : ℕ} [NeZero k]
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    M.trace = ∑ p : ZMod k, ∑ q : ZMod k, phiPairMatElem M p q p q := by
  classical
  have hcomp :
      ∑ p : ZMod k, ∑ q : ZMod k,
          Matrix.of (fun x y : ZMod k × ZMod k ↦
            phiPairVec k p q x * star (phiPairVec k p q y)) = 1 := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply, phiPairVec, star_mul']
    have h1 := congrArg (fun A : Matrix (ZMod k) (ZMod k) ℂ ↦ A r₁ c₁) (sum_outer_phiVec (k := k))
    have h2 := congrArg (fun A : Matrix (ZMod k) (ZMod k) ℂ ↦ A r₂ c₂) (sum_outer_phiVec (k := k))
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply] at h1 h2
    have hprod :
        (∑ p : ZMod k, ∑ q : ZMod k,
            phiVec k p r₁ * phiVec k q r₂ * (star (phiVec k p c₁) * star (phiVec k q c₂))) =
          (∑ p : ZMod k, phiVec k p r₁ * star (phiVec k p c₁)) *
          (∑ q : ZMod k, phiVec k q r₂ * star (phiVec k q c₂)) := by
      rw [Finset.sum_mul]
      congr 1; ext p
      rw [Finset.mul_sum]
      congr 1; ext q; ring
    rw [hprod, h1, h2]
    by_cases ha : r₁ = c₁ <;> by_cases hb : r₂ = c₂ <;> simp [ha, hb]
  have htr : (M * 1).trace = M.trace := by rw [Matrix.mul_one]
  rw [← htr, ← hcomp, Matrix.mul_sum, Matrix.trace_sum]
  congr 1; ext p
  rw [Matrix.mul_sum, Matrix.trace_sum]
  congr 1; ext q
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, phiPairMatElem,
    dotProduct, Matrix.mulVec, Pi.star_apply]
  congr 1; ext x
  rw [Finset.mul_sum]
  congr 1; ext y; ring

/-- Action of `B(β) ⊗ B(β)` on `|φ_p ⊗ φ_q⟩`. -/
theorem kronecker_mixerB_mulVec_phiPairVec {k : ℕ} [NeZero k] (β : ZMod k → ℝ) (p q : ZMod k) :
    (mixerB k β ⊗ₖ mixerB k β) *ᵥ phiPairVec k p q =
      Complex.exp (I * ((β p : ℂ) + (β q : ℂ))) • phiPairVec k p q := by
  ext ⟨r₁, r₂⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, phiPairVec, Pi.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  have hsplit :
      (∑ c₁ : ZMod k, ∑ c₂ : ZMod k,
          mixerB k β r₁ c₁ * mixerB k β r₂ c₂ * (phiVec k p c₁ * phiVec k q c₂)) =
        ((mixerB k β *ᵥ phiVec k p) r₁) * ((mixerB k β *ᵥ phiVec k q) r₂) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    congr 1; ext c₁
    rw [Finset.mul_sum]
    congr 1; ext c₂; ring
  rw [hsplit, mixerB_mulVec_phiVec, mixerB_mulVec_phiVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Complex.exp_add]
  ring

/-- Action of `Z^r ⊗ Z^{-r}` on `|φ_p ⊗ φ_q⟩` (`main.tex:1020`). -/
theorem kronecker_pauliZ_pair_mulVec_phiPairVec {k : ℕ} [NeZero k] (r : ZMod k) (p q : ZMod k) :
    (Matrix.diagonal (fun a : ZMod k ↦ omegaPow k (r * a)) ⊗ₖ
      Matrix.diagonal (fun b : ZMod k ↦ omegaPow k (-r * b))) *ᵥ phiPairVec k p q =
      phiPairVec k (p + r) (q - r) := by
  classical
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    phiPairVec, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, phiVec_apply]
      have h1 : omegaPow k (r * a) * omegaPow k (p * a) = omegaPow k ((p + r) * a) := by
        rw [← omegaPow_add]; congr 1; ring
      have h2 : omegaPow k (-r * b) * omegaPow k (q * b) = omegaPow k ((q - r) * b) := by
        rw [← omegaPow_add]; congr 1; ring
      calc omegaPow k (r * a) * omegaPow k (-r * b) *
              (omegaPow k (p * a) * (Real.sqrt (k : ℝ) : ℂ)⁻¹ *
                (omegaPow k (q * b) * (Real.sqrt (k : ℝ) : ℂ)⁻¹))
          = (omegaPow k (r * a) * omegaPow k (p * a)) * (Real.sqrt (k : ℝ) : ℂ)⁻¹ *
              ((omegaPow k (-r * b) * omegaPow k (q * b)) * (Real.sqrt (k : ℝ) : ℂ)⁻¹) := by ring
        _ = omegaPow k ((p + r) * a) * (Real.sqrt (k : ℝ) : ℂ)⁻¹ *
              (omegaPow k ((q - r) * b) * (Real.sqrt (k : ℝ) : ℂ)⁻¹) := by rw [h1, h2]
    · intro b' _ hb'; simp [hb'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    simp [ha'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Two-qudit observable expectation
`\mu(O) = \mathrm{Tr}(\rho B(-\beta)^{\otimes 2} O B(\beta)^{\otimes 2})`
(`eq:rhouvbbetacomputation`, `main.tex:757`). -/
noncomputable def twoQuditExpect {k : ℕ} [NeZero k]
    (ρ : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) (β : ZMod k → ℝ)
    (O : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) : ℂ :=
  (ρ * (mixerB k (-β) ⊗ₖ mixerB k (-β)) * O * (mixerB k β ⊗ₖ mixerB k β)).trace

/-- Eigenbasis expansion of `twoQuditExpect` (`main.tex:1018`). -/
theorem twoQuditExpect_eq_sum_phiVec {k : ℕ} [NeZero k]
    (ρ : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) (β : ZMod k → ℝ)
    (O : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    twoQuditExpect ρ β O =
      ∑ p : ZMod k, ∑ q : ZMod k,
        Complex.exp (I * ((β p : ℂ) + (β q : ℂ))) *
          phiPairMatElem (ρ * (mixerB k (-β) ⊗ₖ mixerB k (-β)) * O) p q p q := by
  unfold twoQuditExpect
  rw [trace_eq_sum_phiPairMatElem]
  congr 1; ext p; congr 1; ext q
  unfold phiPairMatElem
  rw [← Matrix.mulVec_mulVec, kronecker_mixerB_mulVec_phiPairVec, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul]

/-- Exact formula for `\mu(Z^r \otimes Z^{-r})` (`eq:zzexpectidentity`, `main.tex:1022`). -/
theorem twoQuditExpect_pauliZ_pair {k : ℕ} [NeZero k]
    (ρ : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) (β : ZMod k → ℝ) (r : ZMod k) :
    twoQuditExpect ρ β
        (Matrix.diagonal (fun a : ZMod k ↦ omegaPow k (r * a)) ⊗ₖ
          Matrix.diagonal (fun b : ZMod k ↦ omegaPow k (-r * b))) =
      ∑ p : ZMod k, ∑ q : ZMod k,
        Complex.exp (I * ((β p : ℂ) + (β q : ℂ) - (β (p + r) : ℂ) - (β (q - r) : ℂ))) *
          phiPairMatElem ρ p q (p + r) (q - r) := by
  rw [twoQuditExpect_eq_sum_phiVec]
  congr 1; ext p; congr 1; ext q
  unfold phiPairMatElem
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_pauliZ_pair_mulVec_phiPairVec, kronecker_mixerB_mulVec_phiPairVec,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Pi.neg_apply, Complex.ofReal_neg]
  ring

/-! ### Exact $k = 3$ Energy Reduction (`main.tex:1026-1056`) -/

/-- Level-$1$ $k = 3$ QAOA energy evaluated from reduced two-qudit density matrices `ρ p q`
and Fourier couplings `h p q c` (`main.tex:1031`). -/
noncomputable def energy3FromDensity {n : ℕ}
    (h : Fin n → Fin n → ZMod 3 → ℂ)
    (ρ : Fin n → Fin n → Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ)
    (β : ZMod 3 → ℝ) : ℝ :=
  (∑ p : Fin n, ∑ q : Fin n, if p < q then
    ∑ c : ZMod 3, h p q c *
      twoQuditExpect (ρ p q) β
        (Matrix.diagonal (fun a : ZMod 3 ↦ omegaPow 3 (c * a)) ⊗ₖ
          Matrix.diagonal (fun b : ZMod 3 ↦ omegaPow 3 (-c * b)))
  else 0).re

/-- Constant term `C` in the $k = 3$ angle-optimization reduction (`main.tex:1043`). -/
noncomputable def angleConst {n : ℕ}
    (h : Fin n → Fin n → ZMod 3 → ℂ)
    (ρ : Fin n → Fin n → Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ) : ℝ :=
  ∑ p : Fin n, ∑ q : Fin n, if p < q then
    (h p q 0).re +
      2 * (∑ a : ZMod 3, h p q 1 * phiPairMatElem (ρ p q) a (a + 1) (a + 1) a).re
  else 0

/-- Complex Fourier coefficient `g_a` in the $k = 3$ angle-optimization reduction
(`main.tex:1047`). -/
noncomputable def angleCoeff {n : ℕ}
    (h : Fin n → Fin n → ZMod 3 → ℂ)
    (ρ : Fin n → Fin n → Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ) (a : ZMod 3) : ℂ :=
  2 * ∑ p : Fin n, ∑ q : Fin n, if p < q then
    h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
    star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)
  else 0

/-- Exact $k = 3$ angle-optimization identity (`main.tex:1039-1048`):
`E(β) = C + Re ∑_{a ∈ ZMod 3} g_a e^{i (3 β_a - (β₀ + β₁ + β₂))}`. -/
theorem energy3FromDensity_eq {n : ℕ}
    (h : Fin n → Fin n → ZMod 3 → ℂ)
    (hh : ∀ p q r, star (h p q r) = h p q (-r))
    (ρ : Fin n → Fin n → Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ)
    (hρ_herm : ∀ p q, (ρ p q).IsHermitian)
    (hρ_tr : ∀ p q, (ρ p q).trace = 1)
    (β : ZMod 3 → ℝ) :
    energy3FromDensity h ρ β =
      angleConst h ρ +
        (∑ a : ZMod 3,
          angleCoeff h ρ a *
            Complex.exp (I * ((3 * β a - (β 0 + β 1 + β 2) : ℝ) : ℂ))).re := by
  let βbar : ℝ := β 0 + β 1 + β 2
  have hterm : ∀ p q : Fin n,
      (∑ c : ZMod 3, h p q c *
        twoQuditExpect (ρ p q) β
          (Matrix.diagonal (fun a : ZMod 3 ↦ omegaPow 3 (c * a)) ⊗ₖ
            Matrix.diagonal (fun b : ZMod 3 ↦ omegaPow 3 (-c * b)))).re =
      (h p q 0).re +
        2 * (∑ a : ZMod 3, h p q 1 * phiPairMatElem (ρ p q) a (a + 1) (a + 1) a).re +
        (∑ a : ZMod 3,
          2 * (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
               star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
            Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))).re := by
    intro p q
    simp_rw [twoQuditExpect_pauliZ_pair]
    rw [sum_zmod_three]
    -- c = 0 term
    have hc0 :
        h p q 0 * ∑ a : ZMod 3, ∑ b : ZMod 3,
          Complex.exp (I * ((β a : ℂ) + (β b : ℂ) - (β (a + 0) : ℂ) - (β (b - 0) : ℂ))) *
            phiPairMatElem (ρ p q) a b (a + 0) (b - 0) = h p q 0 := by
      have h1 :
          (∑ a : ZMod 3, ∑ b : ZMod 3,
            Complex.exp (I * ((β a : ℂ) + (β b : ℂ) - (β (a + 0) : ℂ) - (β (b - 0) : ℂ))) *
              phiPairMatElem (ρ p q) a b (a + 0) (b - 0)) = (ρ p q).trace := by
        rw [trace_eq_sum_phiPairMatElem]
        congr 1; ext a; congr 1; ext b
        have h0 : (β a : ℂ) + (β b : ℂ) - (β (a + 0) : ℂ) - (β (b - 0) : ℂ) = 0 := by
          simp
        rw [h0, mul_zero, Complex.exp_zero, one_mul, add_zero, sub_zero]
      rw [h1, hρ_tr p q, mul_one]
    -- c = 2 = -1 term is the complex conjugate of c = 1 term
    have hc2_conj :
        (h p q 2 * ∑ a : ZMod 3, ∑ b : ZMod 3,
          Complex.exp (I * ((β a : ℂ) + (β b : ℂ) - (β (a + 2) : ℂ) - (β (b - 2) : ℂ))) *
            phiPairMatElem (ρ p q) a b (a + 2) (b - 2)) =
        star (h p q 1 * ∑ a : ZMod 3, ∑ b : ZMod 3,
          Complex.exp (I * ((β a : ℂ) + (β b : ℂ) - (β (a + 1) : ℂ) - (β (b - 1) : ℂ))) *
            phiPairMatElem (ρ p q) a b (a + 1) (b - 1)) := by
      have h2neg1 : (2 : ZMod 3) = -1 := by decide
      rw [star_mul', hh p q 1, ← h2neg1]
      congr 1
      symm
      rw [star_sum]
      refine Fintype.sum_equiv (M := ℂ) (Equiv.addRight (1 : ZMod 3)) _ _ fun a ↦ ?_
      rw [star_sum]
      refine Fintype.sum_equiv (M := ℂ) (Equiv.addRight (-1 : ZMod 3)) _ _ fun b ↦ ?_
      simp only [Equiv.coe_addRight]
      rw [star_mul', star_phiPairMatElem_of_isHermitian (hρ_herm p q)]
      have h3 : (3 : ZMod 3) = 0 := by decide
      have ha2 : a + 1 + 2 = a := by linear_combination h3
      have hb2 : b + -1 - 2 = b := by linear_combination -h3
      have hb1 : b - 1 = b + -1 := by ring
      rw [ha2, hb2, hb1]
      congr 1
      rw [RCLike.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, map_sub, map_add, Complex.conj_ofReal]
      ring
    rw [hc0, hc2_conj]
    have hadd_conj : ∀ z : ℂ, (z + star z).re = 2 * z.re := by
      intro z
      simp only [Complex.add_re, RCLike.star_def, Complex.conj_re]
      ring
    rw [add_assoc, Complex.add_re, hadd_conj]
    -- Now expand the 9 pairs `(a, b) ∈ ZMod 3 × ZMod 3` by `b = a + 1`, `b = a`, `b = a - 1`.
    have hsplit9 :
        (∑ a : ZMod 3, ∑ b : ZMod 3,
            h p q 1 *
              (Complex.exp (I * ((β a : ℂ) + (β b : ℂ) - (β (a + 1) : ℂ) - (β (b - 1) : ℂ))) *
                phiPairMatElem (ρ p q) a b (a + 1) (b - 1))).re =
        (∑ a : ZMod 3, h p q 1 * phiPairMatElem (ρ p q) a (a + 1) (a + 1) a).re +
        (∑ a : ZMod 3,
          (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
           star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
            Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))).re := by
      have h3cases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by
        intro a
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have h3sum : ∀ (f : ZMod 3 → ℂ) (a : ZMod 3),
          ∑ b : ZMod 3, f b = f (a + 1) + f a + f (a - 1) := by
        intro f a
        rw [sum_zmod_three]
        rcases h3cases a with rfl | rfl | rfl
        · simp only [show (0 + 1 : ZMod 3) = 1 by decide, show (0 - 1 : ZMod 3) = 2 by decide]; ring
        · simp only [show (1 + 1 : ZMod 3) = 2 by decide, show (1 - 1 : ZMod 3) = 0 by decide]; ring
        · simp only [show (2 + 1 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide]; ring
      conv_lhs =>
        arg 1; arg 2; ext a
        rw [h3sum _ a]
      simp only [Finset.sum_add_distrib, Complex.add_re]
      -- First piece: `b = a + 1`
      have hp1 :
          (∑ a : ZMod 3,
            h p q 1 *
              (Complex.exp (I * ((β a : ℂ) + (β (a + 1) : ℂ) - (β (a + 1) : ℂ) -
                (β (a + 1 - 1) : ℂ))) *
                phiPairMatElem (ρ p q) a (a + 1) (a + 1) (a + 1 - 1))) =
          ∑ a : ZMod 3, h p q 1 * phiPairMatElem (ρ p q) a (a + 1) (a + 1) a := by
        congr 1; ext a
        have ha : a + 1 - 1 = a := by ring
        rw [ha]
        have h0 : (β a : ℂ) + (β (a + 1) : ℂ) - (β (a + 1) : ℂ) - (β a : ℂ) = 0 := by ring
        rw [h0, mul_zero, Complex.exp_zero, one_mul]
      -- Exponent helper for `a ∈ ZMod 3`: `β a + β a - β (a + 1) - β (a - 1) = 3 * β a - βbar`
      have hexp3 : ∀ a : ZMod 3,
          (β a : ℂ) + (β a : ℂ) - (β (a + 1) : ℂ) - (β (a - 1) : ℂ) =
            ((3 * β a - βbar : ℝ) : ℂ) := by
        intro a
        dsimp only [βbar]
        rcases h3cases a with rfl | rfl | rfl
        · simp only [show (0 + 1 : ZMod 3) = 1 by decide, show (0 - 1 : ZMod 3) = 2 by decide]
          push_cast; ring
        · simp only [show (1 + 1 : ZMod 3) = 2 by decide, show (1 - 1 : ZMod 3) = 0 by decide]
          push_cast; ring
        · simp only [show (2 + 1 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide]
          push_cast; ring
      -- Second piece: `b = a`
      have hp2 :
          (∑ a : ZMod 3,
            h p q 1 *
              (Complex.exp (I * ((β a : ℂ) + (β a : ℂ) - (β (a + 1) : ℂ) - (β (a - 1) : ℂ))) *
                phiPairMatElem (ρ p q) a a (a + 1) (a - 1))) =
          ∑ a : ZMod 3,
            (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1)) *
              Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ)) := by
        congr 1; ext a
        rw [hexp3 a]
        ring
      -- Third piece: `b = a - 1`, reindex `a' = a + 1` and conjugate inside `re`
      have hp3 :
          (∑ a : ZMod 3,
            h p q 1 *
              (Complex.exp (I * ((β a : ℂ) + (β (a - 1) : ℂ) - (β (a + 1) : ℂ) -
                (β (a - 1 - 1) : ℂ))) *
                phiPairMatElem (ρ p q) a (a - 1) (a + 1) (a - 1 - 1))).re =
          (∑ a : ZMod 3,
            (star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
              Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))).re := by
        rw [← Complex.conj_re, ← RCLike.star_def, star_sum]
        congr 1
        refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod 3)) _ _ fun a ↦ ?_
        simp only [Equiv.coe_addRight]
        have ha1 : a + 1 - 1 = a := by ring
        have ha2 : a + 1 + 1 = a - 1 := by
          have : (2 : ZMod 3) = -1 := by decide
          calc a + 1 + 1 = a + 2 := by ring
            _ = a - 1 := by rw [this]; ring
        have ha3 : a - 1 - 1 = a + 1 := by
          have : (-2 : ZMod 3) = 1 := by decide
          calc a - 1 - 1 = a + (-2) := by ring
            _ = a + 1 := by rw [this]
        rw [ha1, ha2, ha3, star_mul', star_mul',
          star_phiPairMatElem_of_isHermitian (hρ_herm p q)]
        have hexp_conj :
            star (Complex.exp (I * ((β a : ℂ) + (β (a - 1) : ℂ) - (β (a + 1) : ℂ) -
              (β (a + 1) : ℂ)))) =
            Complex.exp (I * ((3 * β (a + 1) - βbar : ℝ) : ℂ)) := by
          rw [RCLike.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_mul, Complex.conj_I, map_sub, map_add, Complex.conj_ofReal]
          have h3 := hexp3 (a + 1)
          rw [ha1, ha2] at h3
          linear_combination I * h3
        rw [hexp_conj]
        ring
      rw [hp1, hp2, hp3, add_assoc]
      congr 1
      rw [← Complex.add_re, ← Finset.sum_add_distrib]
      congr 1; congr 1; ext a; ring
    rw [Finset.mul_sum]
    have hmul2 :
        (∑ a : ZMod 3, h p q 1 * ∑ b : ZMod 3,
          Complex.exp (I * ((β a : ℂ) + (β b : ℂ) - (β (a + 1) : ℂ) - (β (b - 1) : ℂ))) *
            phiPairMatElem (ρ p q) a b (a + 1) (b - 1)) =
        ∑ a : ZMod 3, ∑ b : ZMod 3,
          h p q 1 *
            (Complex.exp (I * ((β a : ℂ) + (β b : ℂ) - (β (a + 1) : ℂ) - (β (b - 1) : ℂ))) *
              phiPairMatElem (ρ p q) a b (a + 1) (b - 1)) := by
      congr 1; ext a; rw [Finset.mul_sum]
    rw [hmul2, hsplit9]
    have h2dist :
        2 * (∑ a : ZMod 3,
          (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
           star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
            Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))).re =
        (∑ a : ZMod 3,
          2 * (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
               star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
            Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))).re := by
      have : (2 : ℝ) * (∑ a : ZMod 3,
          (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
           star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
            Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))).re =
          ((2 : ℂ) * ∑ a : ZMod 3,
          (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
           star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
            Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))).re := by
        simp
      rw [this, Finset.mul_sum]
      congr 1; congr 1; ext a; ring
    linarith
  unfold energy3FromDensity angleConst angleCoeff
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum]
  have hinner :
      (∑ p : Fin n, ∑ q : Fin n,
        (if p < q then
          ∑ c : ZMod 3, h p q c *
            twoQuditExpect (ρ p q) β
              (Matrix.diagonal (fun a : ZMod 3 ↦ omegaPow 3 (c * a)) ⊗ₖ
                Matrix.diagonal (fun b : ZMod 3 ↦ omegaPow 3 (-c * b)))
        else 0).re) =
      (∑ p : Fin n, ∑ q : Fin n,
        if p < q then
          (h p q 0).re +
            2 * (∑ a : ZMod 3, h p q 1 * phiPairMatElem (ρ p q) a (a + 1) (a + 1) a).re
        else 0) +
      (∑ p : Fin n, ∑ q : Fin n,
        if p < q then
          (∑ a : ZMod 3,
            2 * (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
                 star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
              Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))).re
        else 0) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext p
    rw [← Finset.sum_add_distrib]
    congr 1; ext q
    split_ifs with hpq
    · exact hterm p q
    · simp
  rw [hinner]
  congr 1
  calc (∑ p : Fin n, ∑ q : Fin n,
          if p < q then
            (∑ a : ZMod 3,
              2 * (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
                    star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
                Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))).re
          else 0)
      = ∑ p : Fin n, ∑ q : Fin n, ∑ a : ZMod 3,
          (if p < q then
            2 * (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
                 star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
              Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))
          else 0).re := by
        congr 1; ext p; congr 1; ext q
        split_ifs
        · exact Complex.re_sum _ _
        · simp
    _ = ∑ a : ZMod 3, ∑ p : Fin n, ∑ q : Fin n,
          (if p < q then
            2 * (h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
                 star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)) *
              Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))
          else 0).re := by
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = (∑ a : ZMod 3,
          2 * (∑ p : Fin n, ∑ q : Fin n,
            if p < q then
              h p q 1 * phiPairMatElem (ρ p q) a a (a + 1) (a - 1) +
              star (h p q 1) * phiPairMatElem (ρ p q) a a (a - 1) (a + 1)
            else 0) * Complex.exp (I * ((3 * β a - βbar : ℝ) : ℂ))).re := by
        rw [Complex.re_sum]
        congr 1; ext a
        rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
        congr 1; ext p
        rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
        congr 1; ext q
        split_ifs <;> simp [mul_assoc]

/-! ### Analytic Elimination of `θ₁, θ₂` and Degree-4 Polynomial (`main.tex:1049-1074`) -/

/-- Reduced angle objective `F'(θ) = Re ∑_{a ∈ ZMod 3} g_a e^{i θ_a}` (`main.tex:1051`). -/
noncomputable def angleObjectiveF1 (g : ZMod 3 → ℂ) (θ : ZMod 3 → ℝ) : ℝ :=
  (∑ a : ZMod 3, g a * Complex.exp (I * (θ a : ℂ))).re

/-- Linear reparameterization `β ↦ (3 β_a - \bar{β})_a` maps `ℝ^3` onto the zero-sum
hyperplane `{θ | θ 0 + θ 1 + θ 2 = 0}` (`main.tex:1049-1056, 1073`). -/
theorem range_linear_angle_map :
    Set.range (fun (β : ZMod 3 → ℝ) (a : ZMod 3) ↦ 3 * β a - (β 0 + β 1 + β 2)) =
      { θ : ZMod 3 → ℝ | θ 0 + θ 1 + θ 2 = 0 } := by
  ext θ
  constructor
  · rintro ⟨β, rfl⟩
    simp only [Set.mem_ofPred_eq]
    ring
  · intro hθ
    refine ⟨fun a ↦ θ a / 3, ?_⟩
    ext a
    simp only [Set.mem_ofPred_eq] at hθ
    linarith

/-- Analytic identity `Re(g₁ e^{i θ₁} + g₂ e^{-i θ₀ - i θ₁}) ≤ |g₁ + g₂^* e^{i θ₀}|`
with equality attained at `θ₁ = -arg(g₁ + g₂^* e^{i θ₀})` (`main.tex:1059-1061`). -/
theorem re_angle_pair_le_norm (g₁ g₂ : ℂ) (θ₀ θ₁ : ℝ) :
    (g₁ * Complex.exp (I * (θ₁ : ℂ)) + g₂ * Complex.exp (I * ((-θ₀ - θ₁ : ℝ) : ℂ))).re ≤
      ‖g₁ + star g₂ * Complex.exp (I * (θ₀ : ℂ))‖ := by
  have hconj :
      (g₂ * Complex.exp (I * ((-θ₀ - θ₁ : ℝ) : ℂ))).re =
        (star g₂ * Complex.exp (I * (θ₀ : ℂ)) * Complex.exp (I * (θ₁ : ℂ))).re := by
    rw [← Complex.conj_re, map_mul, ← Complex.exp_conj, ← RCLike.star_def, mul_assoc,
      ← Complex.exp_add]
    congr 3
    simp only [Complex.ofReal_sub, Complex.ofReal_neg, RCLike.star_def, map_mul, map_sub, map_neg,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [Complex.add_re, hconj, ← Complex.add_re, ← add_mul]
  calc ((g₁ + star g₂ * Complex.exp (I * (θ₀ : ℂ))) * Complex.exp (I * (θ₁ : ℂ))).re
      ≤ ‖(g₁ + star g₂ * Complex.exp (I * (θ₀ : ℂ))) * Complex.exp (I * (θ₁ : ℂ))‖ :=
        Complex.re_le_norm _
    _ = ‖g₁ + star g₂ * Complex.exp (I * (θ₀ : ℂ))‖ * ‖Complex.exp (I * (θ₁ : ℂ))‖ :=
        norm_mul _ _
    _ = ‖g₁ + star g₂ * Complex.exp (I * (θ₀ : ℂ))‖ := by
        rw [mul_comm I (θ₁ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Attainment of the analytic maximum at `θ₁ = -arg(g₁ + g₂^* e^{i θ₀})` (`main.tex:1061`). -/
theorem re_angle_pair_eq_norm_at_neg_arg (g₁ g₂ : ℂ) (θ₀ : ℝ) :
    let w : ℂ := g₁ + star g₂ * Complex.exp (I * (θ₀ : ℂ))
    let θ₁ : ℝ := -w.arg
    (g₁ * Complex.exp (I * (θ₁ : ℂ)) + g₂ * Complex.exp (I * ((-θ₀ - θ₁ : ℝ) : ℂ))).re =
      ‖w‖ := by
  intro w θ₁
  have hconj :
      (g₂ * Complex.exp (I * ((-θ₀ - θ₁ : ℝ) : ℂ))).re =
        (star g₂ * Complex.exp (I * (θ₀ : ℂ)) * Complex.exp (I * (θ₁ : ℂ))).re := by
    rw [← Complex.conj_re, map_mul, ← Complex.exp_conj, ← RCLike.star_def, mul_assoc,
      ← Complex.exp_add]
    congr 3
    simp only [Complex.ofReal_sub, Complex.ofReal_neg, RCLike.star_def, map_mul, map_sub, map_neg,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [Complex.add_re, hconj, ← Complex.add_re, ← add_mul]
  change (w * Complex.exp (I * ((-w.arg : ℝ) : ℂ))).re = ‖w‖
  have hpolar := Complex.norm_mul_exp_arg_mul_I w
  calc (w * Complex.exp (I * ((-w.arg : ℝ) : ℂ))).re
      = (((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * I)) *
          Complex.exp (I * ((-w.arg : ℝ) : ℂ))).re := by rw [hpolar]
    _ = ((‖w‖ : ℂ) * (Complex.exp ((w.arg : ℂ) * I) *
          Complex.exp (I * ((-w.arg : ℝ) : ℂ)))).re := by rw [mul_assoc]
    _ = ((‖w‖ : ℂ) * 1).re := by
        rw [← Complex.exp_add]
        have h0 : (w.arg : ℂ) * I + I * ((-w.arg : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [h0, Complex.exp_zero]
    _ = ‖w‖ := by simp

/-- Unit-circle objective `F''(z) = Re(g₀ z) + |g₁ + g₂^* z|` (`main.tex:1064`). -/
noncomputable def angleObjectiveF2 (g : ZMod 3 → ℂ) (z : ℂ) : ℝ :=
  (g 0 * z).re + ‖g 1 + star (g 2) * z‖

/-- For every `θ₀ ∈ ℝ`, `F''(e^{i θ₀})` equals the exact maximum of `F'(θ)` over all
zero-sum triples `θ` with `θ 0 = θ₀` (`main.tex:1064`). -/
theorem angleObjectiveF1_le_F2 (g : ZMod 3 → ℂ) (θ : ZMod 3 → ℝ)
    (hθ : θ 0 + θ 1 + θ 2 = 0) :
    angleObjectiveF1 g θ ≤ angleObjectiveF2 g (Complex.exp (I * (θ 0 : ℂ))) := by
  unfold angleObjectiveF1 angleObjectiveF2
  have hsum : (∑ a : ZMod 3, g a * Complex.exp (I * (θ a : ℂ))) =
      g 0 * Complex.exp (I * (θ 0 : ℂ)) +
      (g 1 * Complex.exp (I * (θ 1 : ℂ)) + g 2 * Complex.exp (I * (θ 2 : ℂ))) := by
    rw [sum_zmod_three]; ring
  have hθ2 : θ 2 = -θ 0 - θ 1 := by linarith
  rw [hsum, Complex.add_re, hθ2]
  linarith [re_angle_pair_le_norm (g 1) (g 2) (θ 0) (θ 1)]

/-- For every `θ₀ ∈ ℝ`, there exist `θ₁, θ₂` with `θ₀ + θ₁ + θ₂ = 0` attaining `F''(e^{i θ₀})`. -/
theorem exists_angleObjectiveF1_eq_F2 (g : ZMod 3 → ℂ) (θ₀ : ℝ) :
    ∃ θ : ZMod 3 → ℝ, θ 0 = θ₀ ∧ θ 0 + θ 1 + θ 2 = 0 ∧
      angleObjectiveF1 g θ = angleObjectiveF2 g (Complex.exp (I * (θ₀ : ℂ))) := by
  let w : ℂ := g 1 + star (g 2) * Complex.exp (I * (θ₀ : ℂ))
  let θ₁ : ℝ := -w.arg
  let θ : ZMod 3 → ℝ := fun a ↦ match a with | 0 => θ₀ | 1 => θ₁ | 2 => -θ₀ - θ₁
  refine ⟨θ, rfl, by change θ₀ + θ₁ + (-θ₀ - θ₁) = 0; ring, ?_⟩
  unfold angleObjectiveF1 angleObjectiveF2
  have hsum : (∑ a : ZMod 3, g a * Complex.exp (I * (θ a : ℂ))) =
      g 0 * Complex.exp (I * (θ₀ : ℂ)) +
      (g 1 * Complex.exp (I * (θ₁ : ℂ)) + g 2 * Complex.exp (I * ((-θ₀ - θ₁ : ℝ) : ℂ))) := by
    rw [sum_zmod_three]
    change g 0 * Complex.exp (I * (θ₀ : ℂ)) + g 1 * Complex.exp (I * (θ₁ : ℂ)) +
      g 2 * Complex.exp (I * ((-θ₀ - θ₁ : ℝ) : ℂ)) = _
    ring
  rw [hsum, Complex.add_re, re_angle_pair_eq_norm_at_neg_arg (g 1) (g 2) θ₀]

/-- Degree-4 polynomial `p_f(z)` characterizing level sets `F''(z) = f` on `|z| = 1`
(`main.tex:1071`). -/
noncomputable def anglePoly (g : ZMod 3 → ℂ) (f : ℝ) : Polynomial ℂ :=
  Polynomial.C (-(g 0) ^ 2 / 4) * Polynomial.X ^ 4 +
  Polynomial.C (star (g 1) * star (g 2) + (f : ℂ) * g 0) * Polynomial.X ^ 3 +
  Polynomial.C (((‖g 1‖ ^ 2 + ‖g 2‖ ^ 2 - f ^ 2 - (1 / 2 : ℝ) * ‖g 0‖ ^ 2 : ℝ) : ℂ)) *
    Polynomial.X ^ 2 +
  Polynomial.C (g 1 * g 2 + (f : ℂ) * star (g 0)) * Polynomial.X +
  Polynomial.C (-(star (g 0)) ^ 2 / 4)

/-- `anglePoly g f` has degree at most `4` (`main.tex:1070`). -/
theorem anglePoly_natDegree_le_four (g : ZMod 3 → ℂ) (f : ℝ) :
    (anglePoly g f).natDegree ≤ 4 := by
  unfold anglePoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp

/-- Exact factorization identity on the unit circle `‖z‖ = 1`:
`(anglePoly g f).eval z = z^2 * (‖g₁ + g₂^* z‖^2 - (f - Re(g₀ z))^2)`. -/
theorem anglePoly_eval_unit_circle (g : ZMod 3 → ℂ) (f : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (anglePoly g f).eval z =
      z ^ 2 * ((‖g 1 + star (g 2) * z‖ ^ 2 - (f - (g 0 * z).re) ^ 2 : ℝ) : ℂ) := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  have hz_star : star z * z = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have hnorm_sq : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * star w := by
    intro w
    rw [← Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : ((g 0 * z).re : ℂ) = (g 0 * z + star (g 0) * star z) / 2 := by
    rw [Complex.re_eq_add_conj]
    simp [RCLike.star_def]
  have h1 : (‖g 1 + star (g 2) * z‖ : ℂ) ^ 2 =
      (g 1 * star (g 1) + g 2 * star (g 2)) +
      star (g 1) * star (g 2) * z + g 1 * g 2 * star z := by
    rw [hnorm_sq, star_add, star_mul', star_star]
    calc (g 1 + star (g 2) * z) * (star (g 1) + g 2 * star z)
        = g 1 * star (g 1) + g 2 * star (g 2) * (star z * z) +
            star (g 1) * star (g 2) * z + g 1 * g 2 * star z := by ring
      _ = (g 1 * star (g 1) + g 2 * star (g 2)) +
            star (g 1) * star (g 2) * z + g 1 * g 2 * star z := by rw [hz_star, mul_one]
  unfold anglePoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [h1, hre, hnorm_sq (g 0), hnorm_sq (g 1), hnorm_sq (g 2)]
  have hsz2 : z ^ 2 * star z = z := by
    calc z ^ 2 * star z = z * (star z * z) := by ring
      _ = z := by rw [hz_star, mul_one]
  have hsz3 : z ^ 2 * (star z) ^ 2 = 1 := by
    calc z ^ 2 * (star z) ^ 2 = (star z * z) ^ 2 := by ring
      _ = 1 := by rw [hz_star, one_pow]
  linear_combination
    (-(g 1 * g 2 + (f : ℂ) * star (g 0))) * hsz2 +
    ((star (g 0)) ^ 2 / 4) * hsz3 +
    (g 0 * star (g 0) * z ^ 2 / 2) * hz_star

/-- Necessary condition (`main.tex:1069`): if `|z| = 1` and `F''(z) = f`, then `p_f(z) = 0`. -/
theorem anglePoly_eval_eq_zero_of_eq (g : ZMod 3 → ℂ) (f : ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    (hf : angleObjectiveF2 g z = f) :
    (anglePoly g f).eval z = 0 := by
  rw [anglePoly_eval_unit_circle g f hz]
  unfold angleObjectiveF2 at hf
  have h0 : ‖g 1 + star (g 2) * z‖ ^ 2 - (f - (g 0 * z).re) ^ 2 = 0 := by
    have : ‖g 1 + star (g 2) * z‖ = f - (g 0 * z).re := by linarith
    rw [this, sub_self]
  rw [h0, Complex.ofReal_zero, mul_zero]

/-- Exact characterization of `F''(z) = f` on the unit circle via roots of `p_f(z)`
(`main.tex:1069-1073`): for `|z| = 1`, `F''(z) = f` iff `p_f(z) = 0` and `Re(g₀ z) ≤ f`. -/
theorem angleObjectiveF2_eq_iff_anglePoly_eval_eq_zero (g : ZMod 3 → ℂ) (f : ℝ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    angleObjectiveF2 g z = f ↔ (anglePoly g f).eval z = 0 ∧ (g 0 * z).re ≤ f := by
  constructor
  · intro hf
    refine ⟨anglePoly_eval_eq_zero_of_eq g f hz hf, ?_⟩
    unfold angleObjectiveF2 at hf
    linarith [norm_nonneg (g 1 + star (g 2) * z)]
  · rintro ⟨hroot, hle⟩
    rw [anglePoly_eval_unit_circle g f hz] at hroot
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have hsq_c : ((‖g 1 + star (g 2) * z‖ ^ 2 - (f - (g 0 * z).re) ^ 2 : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero 2 hz_ne)
    have hsq : ‖g 1 + star (g 2) * z‖ ^ 2 = (f - (g 0 * z).re) ^ 2 :=
      sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsq_c)
    have hnonneg1 : 0 ≤ ‖g 1 + star (g 2) * z‖ := norm_nonneg _
    have hnonneg2 : 0 ≤ f - (g 0 * z).re := by linarith
    have heq : ‖g 1 + star (g 2) * z‖ = f - (g 0 * z).re := by nlinarith
    unfold angleObjectiveF2
    linarith

/-! ### Time-Reversal Symmetry and Section 5 Remark (`main.tex:899`) -/

/-- Entrywise complex conjugation symmetry of `qaoaState` for any level `p` and dimension `k`:
`conj (|ψ(β, γ)⟩) = |ψ(-β∘neg, -γ)⟩`. -/
theorem qaoaState_conj_entrywise {p n k : ℕ} [NeZero k] (E : (Fin n → ZMod k) → ℝ)
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) (x : Fin n → ZMod k) :
    starRingEnd ℂ (qaoaState p n k E β γ x) =
      qaoaState p n k E (fun t a ↦ -β t (-a)) (-γ) x := by
  have hU : ∀ (q : ℕ) (β' : Fin q → ZMod k → ℝ) (γ' : Fin q → ℝ) (u v : Fin n → ZMod k),
      starRingEnd ℂ (qaoaUnitary q n k E β' γ' u v) =
        qaoaUnitary q n k E (fun t a ↦ -β' t (-a)) (-γ') u v := by
    intro q
    induction q with
    | zero =>
      intro _ _ u v
      classical
      rw [qaoaUnitary_zero, qaoaUnitary_zero]
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    | succ q' ih =>
      intro β' γ' u v
      rw [qaoaUnitary_succ, qaoaUnitary_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum]
      congr 1; ext z
      rw [map_mul]
      have h1 :
          starRingEnd ℂ
            ((tensorPow n k (mixerB k (β' (Fin.last q'))) *
              phaseSep n k E (γ' (Fin.last q'))) u z) =
          (tensorPow n k (mixerB k (fun a ↦ -β' (Fin.last q') (-a))) *
            phaseSep n k E (-γ' (Fin.last q'))) u z := by
        simp only [phaseSep_eq_diagonal, Matrix.mul_diagonal, tensorPow_apply, map_mul, map_prod,
          ← Complex.exp_conj]
        congr 1
        · refine Finset.prod_congr rfl fun w _ ↦ mixerB_conj_entrywise _ (u w) (z w)
        · congr 1
          simp only [map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
          ring
      have h2 := ih (fun t ↦ β' t.castSucc) (fun t ↦ γ' t.castSucc) z v
      rw [h1, h2]
      rfl
  rw [qaoaState_eq_mulVec, qaoaState_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  congr 1; ext y
  rw [hU p β γ x y]
  congr 1
  simp only [plusPowVec_apply, plusVec_apply, map_prod, map_inv₀, Complex.conj_ofReal]

/-- Energy time-reversal symmetry (`main.tex:899`): for every graph `G`, level `p`, and
dimension `k`, `E((β_a), γ) = E((-β_{-a}), -γ)`. For `k = 3`, this reads
`E((β₀, β₁, β₂), γ) = E((-β₀, -β₂, -β₁), -γ)`. -/
theorem qaoaEnergy_time_reversal {p n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n))
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    qaoaEnergy p G k (fun t a ↦ -β t (-a)) (-γ) = qaoaEnergy p G k β γ := by
  classical
  rw [qaoaEnergy_eq_stateExpect, qaoaEnergy_eq_stateExpect,
    maxKCutHamiltonian_eq_costHamiltonian, costHamiltonian_eq_diagonal,
    stateExpect_diagonal_ofReal, stateExpect_diagonal_ofReal]
  congr 1; ext x
  rw [← qaoaState_conj_entrywise, Complex.norm_conj]

/-- For level-$1$ MAX-$k$-CUT QAOA, periodicity `γ ↦ γ + 2π` and time-reversal `γ ↦ -γ`
imply that `maxQaoaEnergy 1 G k` is attained with `γ 0 ∈ [0, π]` (`main.tex:899`). -/
theorem exists_qaoaEnergy_one_eq_max_in_Icc_pi {n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n)) :
    ∃ (β : Fin 1 → ZMod k → ℝ) (γ : Fin 1 → ℝ),
      γ 0 ∈ Set.Icc (0 : ℝ) Real.pi ∧ qaoaEnergy 1 G k β γ = maxQaoaEnergy 1 G k := by
  obtain ⟨β, γ, hmax⟩ := exists_qaoaEnergy_eq_maxQaoaEnergy (p := 1) (k := k) G
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let m : ℤ := ⌊γ 0 / (2 * Real.pi)⌋
  let γ₁ : ℝ := γ 0 - 2 * Real.pi * (m : ℝ)
  have hγ₁_lo : 0 ≤ γ₁ := by
    have h := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (γ 0 / (2 * Real.pi)))
    dsimp [γ₁, m]; linarith
  have hγ₁_hi : γ₁ < 2 * Real.pi := by
    have h := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (γ 0 / (2 * Real.pi)))
    dsimp [γ₁, m]; linarith
  have hper : ∀ (β' : Fin 1 → ZMod k → ℝ) (δ : ℝ) (r : ℤ),
      qaoaEnergy 1 G k β' (fun _ ↦ δ + 2 * Real.pi * (r : ℝ)) =
        qaoaEnergy 1 G k β' (fun _ ↦ δ) := by
    intro β' δ r
    rw [qaoaEnergy_eq_stateExpect, qaoaEnergy_eq_stateExpect, qaoaState_eq_mulVec,
      qaoaState_eq_mulVec, qaoaUnitary_succ, qaoaUnitary_succ, qaoaUnitary_zero,
      qaoaUnitary_zero, Matrix.mul_one, Matrix.mul_one]
    congr 3
    ext x y
    classical
    simp only [phaseSep_eq_diagonal, Matrix.diagonal_apply]
    split_ifs with hxy
    · rw [costEnergy_maxKCutCouplings]
      have h : -I * ((δ + 2 * Real.pi * (r : ℝ) : ℝ) : ℂ) * ((kCutCost G k x : ℝ) : ℂ) =
          -I * (δ : ℂ) * ((kCutCost G k x : ℝ) : ℂ) +
            (((-r * (kCutCost G k x : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rfl
  have heq₁ : qaoaEnergy 1 G k β (fun _ ↦ γ₁) = maxQaoaEnergy 1 G k := by
    have hfun : (fun _ : Fin 1 ↦ γ₁ + 2 * Real.pi * (m : ℝ)) = γ := by
      ext t; fin_cases t; dsimp [γ₁]; ring
    rw [← hper β γ₁ m, hfun, hmax]
  by_cases hle : γ₁ ≤ Real.pi
  · exact ⟨β, fun _ ↦ γ₁, ⟨hγ₁_lo, hle⟩, heq₁⟩
  · push Not at hle
    refine ⟨fun t a ↦ -β t (-a), fun _ ↦ 2 * Real.pi - γ₁, ⟨by linarith, by linarith⟩, ?_⟩
    have htr := qaoaEnergy_time_reversal (p := 1) G β (fun _ ↦ γ₁)
    have h1 : (fun _ : Fin 1 ↦ 2 * Real.pi - γ₁) =
        (fun _ : Fin 1 ↦ (-γ₁) + 2 * Real.pi * ((1 : ℤ) : ℝ)) := by
      ext t; push_cast; ring
    have h2 : (-(fun _ : Fin 1 ↦ γ₁)) = fun _ : Fin 1 ↦ -γ₁ := rfl
    rw [h1, hper (fun t a ↦ -β t (-a)) (-γ₁) 1, ← h2, htr, heq₁]

/-- Counterexample witness for the parenthetical conjugation typo in `main.tex:899`:
for `k = 3`, entrywise complex conjugation satisfies
`conj (B(β₀, β₁, β₂)) = B(-β₀, -β₂, -β₁)` (proved in `mixerB_conj_entrywise`),
and does NOT generally equal `B(-β₀, -β₁, -β₂)`. -/
theorem mixerB_three_conj_ne_neg :
    ∃ (β : ZMod 3 → ℝ) (r c : ZMod 3),
      starRingEnd ℂ (mixerB 3 β r c) ≠ mixerB 3 (-β) r c := by
  let β : ZMod 3 → ℝ := fun a ↦ match a with | 0 => 0 | 1 => Real.pi / 2 | 2 => 0
  refine ⟨β, 0, 1, ?_⟩
  rw [mixerB_conj_entrywise]
  intro heq
  have h1 : mixerB 3 (fun a ↦ -β (-a)) 0 1 =
      ((1 : ℂ) + omegaPow 3 2 + (-I) * omegaPow 3 1) / 3 := by
    rw [mixerB_apply, sum_zmod_three]
    have hsq : ((Real.sqrt (3 : ℝ) : ℂ)⁻¹ * (Real.sqrt (3 : ℝ) : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hconj_inv : star ((Real.sqrt (3 : ℝ) : ℂ)⁻¹) = (Real.sqrt (3 : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal]
    have hexp_neg : Complex.exp (I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -I := by
      have h : I * ((-(Real.pi / 2) : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * I) := by
        push_cast; ring
      rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have h0 : (-0 : ZMod 3) = 0 := by decide
    have h1' : (-1 : ZMod 3) = 2 := by decide
    have h2' : (-2 : ZMod 3) = 1 := by decide
    rw [h0, h1', h2']
    simp only [β, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hexp_neg,
      phiVec_apply, star_mul', star_omegaPow, Nat.cast_ofNat, hconj_inv, mul_zero, omegaPow_zero,
      mul_one, show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide]
    calc (Real.sqrt (3 : ℝ) : ℂ)⁻¹ * (Real.sqrt (3 : ℝ) : ℂ)⁻¹ +
            (Real.sqrt (3 : ℝ) : ℂ)⁻¹ * (omegaPow 3 2 * (Real.sqrt (3 : ℝ) : ℂ)⁻¹) +
            -I * ((Real.sqrt (3 : ℝ) : ℂ)⁻¹ * (omegaPow 3 1 * (Real.sqrt (3 : ℝ) : ℂ)⁻¹))
        = ((Real.sqrt (3 : ℝ) : ℂ)⁻¹ * (Real.sqrt (3 : ℝ) : ℂ)⁻¹) *
            (1 + omegaPow 3 2 + (-I) * omegaPow 3 1) := by ring
      _ = ((1 : ℂ) + omegaPow 3 2 + (-I) * omegaPow 3 1) / 3 := by rw [hsq, div_eq_inv_mul]
  have h2 : mixerB 3 (-β) 0 1 =
      ((1 : ℂ) + (-I) * omegaPow 3 2 + omegaPow 3 1) / 3 := by
    rw [mixerB_apply, sum_zmod_three]
    have hsq : ((Real.sqrt (3 : ℝ) : ℂ)⁻¹ * (Real.sqrt (3 : ℝ) : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hconj_inv : star ((Real.sqrt (3 : ℝ) : ℂ)⁻¹) = (Real.sqrt (3 : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal]
    have hexp_neg : Complex.exp (I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -I := by
      have h : I * ((-(Real.pi / 2) : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * I) := by
        push_cast; ring
      rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    change Complex.exp (I * ((-β 0 : ℝ) : ℂ)) * (phiVec 3 0 0 * star (phiVec 3 0 1)) +
      Complex.exp (I * ((-β 1 : ℝ) : ℂ)) * (phiVec 3 1 0 * star (phiVec 3 1 1)) +
      Complex.exp (I * ((-β 2 : ℝ) : ℂ)) * (phiVec 3 2 0 * star (phiVec 3 2 1)) = _
    simp only [β, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hexp_neg,
      phiVec_apply, star_mul', star_omegaPow, Nat.cast_ofNat, hconj_inv, mul_zero, omegaPow_zero,
      mul_one, show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide]
    calc (Real.sqrt (3 : ℝ) : ℂ)⁻¹ * (Real.sqrt (3 : ℝ) : ℂ)⁻¹ +
            -I * ((Real.sqrt (3 : ℝ) : ℂ)⁻¹ * (omegaPow 3 2 * (Real.sqrt (3 : ℝ) : ℂ)⁻¹)) +
            (Real.sqrt (3 : ℝ) : ℂ)⁻¹ * (omegaPow 3 1 * (Real.sqrt (3 : ℝ) : ℂ)⁻¹)
        = ((Real.sqrt (3 : ℝ) : ℂ)⁻¹ * (Real.sqrt (3 : ℝ) : ℂ)⁻¹) *
            (1 + (-I) * omegaPow 3 2 + omegaPow 3 1) := by ring
      _ = ((1 : ℂ) + (-I) * omegaPow 3 2 + omegaPow 3 1) / 3 := by rw [hsq, div_eq_inv_mul]
  rw [h1, h2] at heq
  have hdiff : (1 + I) * (omegaPow 3 2 - omegaPow 3 1) = 0 := by
    have h3 : (1 : ℂ) + omegaPow 3 2 + (-I) * omegaPow 3 1 =
        1 + (-I) * omegaPow 3 2 + omegaPow 3 1 := by
      have h3ne : (3 : ℂ) ≠ 0 := by norm_num
      exact (div_left_inj₀ h3ne).mp heq
    linear_combination h3
  have h1I : (1 + I : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hom : omegaPow 3 2 = omegaPow 3 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h1I)
  have him : (omegaPow 3 1).im > 0 := by
    rw [omegaPow_eq_pow, omega_eq_exp]
    have hv : (1 : ZMod 3).val = 1 := rfl
    rw [hv, pow_one]
    have harg : (2 * Real.pi * I / ((3 : ℕ) : ℂ)) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have him2 : (omegaPow 3 2).im = -(omegaPow 3 1).im := by
    have h2 : (2 : ZMod 3) = -1 := by decide
    rw [h2, ← star_omegaPow, RCLike.star_def, Complex.conj_im]
  have hcontra := congrArg Complex.im hom
  linarith

end Papers.arxiv_2011_13420

end
