module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bobrow, Junjia Zhang, Yi Li, "Hund's
   coupling-assisted ferromagnetic percolation transition in a multiorbital flat band",
   arXiv:2011.10554 (v4), https://arxiv.org/abs/2011.10554, DOI:
   https://doi.org/10.1103/PhysRevB.104.064442. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10554.PercolationOperators
import all Papers.arxiv_2011_10554.FockAlgebra
import all Papers.arxiv_2011_10554.FlatBandSpectrum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Torus Bloch Modes and Single-Particle Bloch Diagonalization

Discrete reciprocal-lattice Bloch basis on the finite `L₁ × L₂` torus and exact Bloch
diagonalization of `singleParticleHam` at `μ_f = muFCrit` (Section II, `Eq. (9)`, and
Section III.B of `arXiv:2011.10554v4`):

* Five-orbital unit-cell indexing `cellOrbital` and torus momenta `torusMomentum L₁ L₂ q`.
* Fourier characters `torusChar`, translation identities, and orthogonality
  `sum_torusChar_star_mul_torusChar`.
* Bloch operators `blochCreate`, `blochAnnihilate`, adjointness, CAR, inverse Fourier expansion,
  `totalNumOp_eq_sum_blochCreate`, and `singleParticleHam_eq_sum_blochHam`.
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate Matrix

public section

/-! ### Five-Orbital Unit Cell Indexing -/

/-- The five orbitals `(p_{A,x}, p_{A,y}, p_{B,x}, p_{B,y}, f)` in Bravais unit cell `R`. -/
def cellOrbital {L₁ L₂ : ℕ} (R : FCell L₁ L₂) : Fin 5 → OrbitalSite L₁ L₂
  | 0 => .pSite (.A, R) .px | 1 => .pSite (.A, R) .py
  | 2 => .pSite (.B, R) .px | 3 => .pSite (.B, R) .py | 4 => .fSite R

@[simp] lemma cellOrbital_four {L₁ L₂ : ℕ} (R : FCell L₁ L₂) :
    cellOrbital R 4 = .fSite R := by unfold cellOrbital; rfl

/-- Explicit equivalence `(FCell L₁ L₂ × Fin 5) ≃ OrbitalSite L₁ L₂`. -/
def cellOrbitalEquiv (L₁ L₂ : ℕ) : (FCell L₁ L₂ × Fin 5) ≃ OrbitalSite L₁ L₂ where
  toFun p := cellOrbital p.1 p.2
  invFun
    | .pSite (.A, R) .px => (R, 0) | .pSite (.A, R) .py => (R, 1)
    | .pSite (.B, R) .px => (R, 2) | .pSite (.B, R) .py => (R, 3) | .fSite R => (R, 4)
  left_inv := by rintro ⟨R, α⟩; fin_cases α <;> rfl
  right_inv x := by
    cases x with | fSite R => rfl | pSite r o => rcases r with ⟨s, R⟩; cases s <;> cases o <;> rfl

lemma sum_orbitalSite_eq_sum_cellOrbital {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    {α : Type*} [AddCommMonoid α] (f : OrbitalSite L₁ L₂ → α) :
    (∑ m : OrbitalSite L₁ L₂, f m) =
      ∑ R : FCell L₁ L₂, ∑ j : Fin 5, f (cellOrbital R j) := by
  rw [← Equiv.sum_comp (cellOrbitalEquiv L₁ L₂), Fintype.sum_prod_type]; rfl

/-! ### Discrete Torus Momenta and Fourier Characters -/

section DiscreteBloch

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- Discrete reciprocal-lattice angle `θ₁(q₁) = 2π q₁ / L₁`. -/
noncomputable def torusTheta₁ (L₁ : ℕ) (q₁ : ZMod L₁) : ℝ :=
  2 * Real.pi * (q₁.val : ℝ) / (L₁ : ℝ)

/-- Discrete reciprocal-lattice angle `θ₂(q₂) = 2π q₂ / L₂`. -/
noncomputable def torusTheta₂ (L₂ : ℕ) (q₂ : ZMod L₂) : ℝ :=
  2 * Real.pi * (q₂.val : ℝ) / (L₂ : ℝ)

/-- Brillouin-zone wavevector `k(q)` satisfying `k(q) · w₁ = θ₁(q₁)` and `k(q) · w₂ = θ₂(q₂)`. -/
noncomputable def torusMomentum (L₁ L₂ : ℕ) (q : ZMod L₁ × ZMod L₂) : ℝ × ℝ :=
  ((2 * torusTheta₁ L₁ q.1 - torusTheta₂ L₂ q.2) / 3, torusTheta₂ L₂ q.2 / Real.sqrt 3)

omit [NeZero L₁] [NeZero L₂] in
lemma blochPhase₁_torusMomentum (q : ZMod L₁ × ZMod L₂) :
    blochPhase₁ (torusMomentum L₁ L₂ q) =
      Complex.exp ((torusTheta₁ L₁ q.1 : ℂ) * Complex.I) := by
  rw [blochPhase₁_def]; congr 2
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  exact_mod_cast (by simp only [torusMomentum]; field_simp [hs3]; ring :
    3 * (torusMomentum L₁ L₂ q).1 / 2 +
      Real.sqrt 3 * (torusMomentum L₁ L₂ q).2 / 2 = torusTheta₁ L₁ q.1)

omit [NeZero L₁] [NeZero L₂] in
lemma blochPhase₂_torusMomentum (q : ZMod L₁ × ZMod L₂) :
    blochPhase₂ (torusMomentum L₁ L₂ q) =
      Complex.exp ((torusTheta₂ L₂ q.2 : ℂ) * Complex.I) := by
  rw [blochPhase₂_def]; congr 2
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  exact_mod_cast (by simp only [torusMomentum]; field_simp [hs3] :
    Real.sqrt 3 * (torusMomentum L₁ L₂ q).2 = torusTheta₂ L₂ q.2)

/-- Discrete Fourier character `χ_q(R) = exp(i (θ₁(q₁) R₁ + θ₂(q₂) R₂))` on `FCell L₁ L₂`. -/
noncomputable def torusChar (q : ZMod L₁ × ZMod L₂) (R : FCell L₁ L₂) : ℂ :=
  Complex.exp (((torusTheta₁ L₁ q.1 * (R.1.val : ℝ) +
    torusTheta₂ L₂ q.2 * (R.2.val : ℝ)) : ℂ) * Complex.I)

private lemma exp_two_pi_div_pow_card {n : ℕ} [NeZero n] (q : ZMod n) :
    (Complex.exp (((2 * Real.pi * (q.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)) ^ n = 1 := by
  rw [← Complex.exp_nat_mul]
  have hr : (n : ℝ) * (2 * Real.pi * (q.val : ℝ) / n) = q.val * (2 * Real.pi) := by
    field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)]
  have hc : (n : ℂ) * (2 * (Real.pi : ℂ) * q.val / n) = q.val * (2 * Real.pi) := by
    exact_mod_cast hr
  push_cast; rw [← mul_assoc, hc, show (q.val : ℂ) * (2 * Real.pi) * Complex.I =
    ((q.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) from by ring, Complex.exp_nat_mul_two_pi_mul_I]

private lemma pow_zmod_add {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (a b : ZMod n) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add]; have h := congrArg (ζ ^ ·) (Nat.mod_add_div (a.val + b.val) n)
  rw [pow_add, pow_mul, hζ, one_pow, mul_one, pow_add] at h; exact h

lemma torusChar_add (q : ZMod L₁ × ZMod L₂) (R R' : FCell L₁ L₂) :
    torusChar q (R.1 + R'.1, R.2 + R'.2) = torusChar q R * torusChar q R' := by
  have hsplit (r₁ : ZMod L₁) (r₂ : ZMod L₂) : torusChar q (r₁, r₂) =
      (Complex.exp ((torusTheta₁ L₁ q.1 : ℂ) * Complex.I)) ^ r₁.val *
        (Complex.exp ((torusTheta₂ L₂ q.2 : ℂ) * Complex.I)) ^ r₂.val := by
    simp only [torusChar, add_mul, Complex.exp_add]
    congr 1 <;> [rw [← Complex.exp_nat_mul]; rw [← Complex.exp_nat_mul]] <;>
      · congr 1; push_cast; ring
  rw [hsplit, hsplit R.1 R.2, hsplit R'.1 R'.2,
    pow_zmod_add (by simpa [torusTheta₁] using exp_two_pi_div_pow_card q.1),
    pow_zmod_add (by simpa [torusTheta₂] using exp_two_pi_div_pow_card q.2)]; ring

private lemma star_exp_mul_self (θ : ℝ) :
    star (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, conj_ofReal, Complex.conj_I]
  rw [show (θ : ℂ) * -Complex.I + (θ : ℂ) * Complex.I = 0 from by ring, Complex.exp_zero]

omit [NeZero L₁] [NeZero L₂] in
lemma star_torusChar_mul_self (q : ZMod L₁ × ZMod L₂) (R : FCell L₁ L₂) :
    star (torusChar q R) * torusChar q R = 1 := by
  simpa [torusChar] using star_exp_mul_self
    (torusTheta₁ L₁ q.1 * (R.1.val : ℝ) + torusTheta₂ L₂ q.2 * (R.2.val : ℝ))

omit [NeZero L₁] [NeZero L₂] in
@[simp] lemma torusChar_zero (q : ZMod L₁ × ZMod L₂) :
    torusChar q (0, 0) = 1 := by simp [torusChar]

lemma torusChar_neg (q : ZMod L₁ × ZMod L₂) (R : FCell L₁ L₂) :
    torusChar q (-R.1, -R.2) = star (torusChar q R) := by
  have h := congrArg (· * star (torusChar q R)) (torusChar_add q (-R.1, -R.2) R)
  simp only [neg_add_cancel, torusChar_zero, one_mul] at h
  rw [mul_assoc, mul_comm (torusChar q R), star_torusChar_mul_self, mul_one] at h; exact h.symm

private lemma exp_zmod_one {n : ℕ} (θ : ℝ)
    (hpow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ n = 1) :
    Complex.exp ((θ : ℂ) * ((1 : ZMod n).val : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [show (θ : ℂ) * ((1 : ZMod n).val : ℂ) * Complex.I =
    ((1 : ZMod n).val : ℕ) * ((θ : ℂ) * Complex.I) from by ring, Complex.exp_nat_mul]
  have hdiv : (1 : ℕ) = (1 : ZMod n).val + n * (1 / n) := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_add_div]
  conv_rhs => rw [← pow_one (Complex.exp ((θ : ℂ) * Complex.I)), hdiv, pow_add, pow_mul, hpow,
    one_pow, mul_one]

omit [NeZero L₂] in
private lemma torusChar_1_0 (q : ZMod L₁ × ZMod L₂) :
    torusChar q (1, 0) = blochPhase₁ (torusMomentum L₁ L₂ q) := by
  rw [blochPhase₁_torusMomentum]; simp only [torusChar, ZMod.val_zero, Nat.cast_zero, ofReal_zero,
    mul_zero, add_zero]; push_cast
  exact exp_zmod_one _ (exp_two_pi_div_pow_card q.1)

omit [NeZero L₁] in
private lemma torusChar_0_1 (q : ZMod L₁ × ZMod L₂) :
    torusChar q (0, 1) = blochPhase₂ (torusMomentum L₁ L₂ q) := by
  rw [blochPhase₂_torusMomentum]; simp only [torusChar, ZMod.val_zero, Nat.cast_zero, ofReal_zero,
    mul_zero, zero_add]; push_cast
  exact exp_zmod_one _ (exp_two_pi_div_pow_card q.2)

private lemma torusChar_n1_0 (q : ZMod L₁ × ZMod L₂) :
    torusChar q (-1, 0) = star (blochPhase₁ (torusMomentum L₁ L₂ q)) := by
  rw [← neg_zero (G := ZMod L₂), torusChar_neg q (1, 0), torusChar_1_0]

private lemma torusChar_0_n1 (q : ZMod L₁ × ZMod L₂) :
    torusChar q (0, -1) = star (blochPhase₂ (torusMomentum L₁ L₂ q)) := by
  rw [← neg_zero (G := ZMod L₁), torusChar_neg q (0, 1), torusChar_0_1]

private lemma torusChar_1_n1 (q : ZMod L₁ × ZMod L₂) : torusChar q (1, -1) =
    blochPhase₁ (torusMomentum L₁ L₂ q) * star (blochPhase₂ (torusMomentum L₁ L₂ q)) := by
  have h := torusChar_add q (1, 0) (0, -1)
  simp only [add_zero, zero_add] at h; rw [h, torusChar_1_0, torusChar_0_n1]

private lemma torusChar_n1_1 (q : ZMod L₁ × ZMod L₂) : torusChar q (-1, 1) =
    star (blochPhase₁ (torusMomentum L₁ L₂ q)) * blochPhase₂ (torusMomentum L₁ L₂ q) := by
  have h := torusChar_add q (-1, 0) (0, 1)
  simp only [add_zero, zero_add] at h; rw [h, torusChar_n1_0, torusChar_0_1]

lemma torusChar_shift_one_zero (q : ZMod L₁ × ZMod L₂) (R : FCell L₁ L₂) :
    torusChar q (R.1 + 1, R.2) = blochPhase₁ (torusMomentum L₁ L₂ q) * torusChar q R := by
  rw [show (R.1 + 1, R.2) = (1 + R.1, 0 + R.2) from Prod.ext (add_comm _ _) (zero_add _).symm,
    torusChar_add (q := q) (R := (1, 0)) (R' := R), torusChar_1_0]

lemma torusChar_shift_zero_one (q : ZMod L₁ × ZMod L₂) (R : FCell L₁ L₂) :
    torusChar q (R.1, R.2 + 1) = blochPhase₂ (torusMomentum L₁ L₂ q) * torusChar q R := by
  rw [show (R.1, R.2 + 1) = (0 + R.1, 1 + R.2) from Prod.ext (zero_add _).symm (add_comm _ _),
    torusChar_add (q := q) (R := (0, 1)) (R' := R), torusChar_0_1]

private lemma sum_zmod_exp_eq_ite {n : ℕ} [NeZero n] (d : ZMod n) :
    (∑ q : ZMod n, Complex.exp
        (((2 * Real.pi * (q.val : ℝ) / (n : ℝ) * (d.val : ℝ) : ℝ) : ℂ) * Complex.I)) =
      if d = 0 then (n : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (((2 * Real.pi * (d.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hterm (q : ZMod n) : Complex.exp (((2 * Real.pi * (q.val : ℝ) / (n : ℝ) *
      (d.val : ℝ) : ℝ) : ℂ) * Complex.I) = ζ ^ q.val := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Finset.sum_nbij ZMod.val (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
    (fun a _ b _ hab ↦ ZMod.val_injective n hab) (fun k hk ↦ ⟨(k : ZMod n), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩) (fun _ _ ↦ rfl)]
  by_cases hd : d = 0
  · subst hd; simp [ζ]
  · simp only [hd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hre := congrArg Complex.im hk
      simp only [mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        add_zero, zero_mul, intCast_im, intCast_re, mul_re, sub_zero] at hre
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have hval_eq : (d.val : ℝ) = k * n := by
        have hmul := congrArg (· * (n : ℝ)) hre; dsimp at hmul
        field_simp [hn_pos.ne', Real.pi_ne_zero] at hmul ⊢; linarith
      have hk0 : k = 0 := by
        by_contra hkne; have hlt : (d.val : ℝ) < n := Nat.cast_lt.mpr (ZMod.val_lt d)
        have hnn : (0 : ℝ) ≤ d.val := Nat.cast_nonneg _
        rcases lt_or_gt_of_ne hkne with hk | hk
        · nlinarith [show (k : ℝ) ≤ -1 from by exact_mod_cast Int.le_sub_one_of_lt hk]
        · nlinarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]
      subst hk0
      simp only [Int.cast_zero, zero_mul, Nat.cast_eq_zero, ZMod.val_eq_zero] at hval_eq
      exact hd hval_eq
    have hgeom := geom_sum_mul ζ n; rw [exp_two_pi_div_pow_card d, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Discrete Fourier orthogonality `(1 / (L₁ L₂)) ∑_q χ_q(R)* χ_q(R') = δ_{R, R'}`. -/
theorem sum_torusChar_star_mul_torusChar (R R' : FCell L₁ L₂) :
    (∑ q : ZMod L₁ × ZMod L₂, star (torusChar q R) * torusChar q R') =
      if R = R' then ((L₁ * L₂ : ℕ) : ℂ) else 0 := by
  have hprod (q : ZMod L₁ × ZMod L₂) : star (torusChar q R) * torusChar q R' =
      Complex.exp (((2 * Real.pi * (q.1.val : ℝ) / (L₁ : ℝ) *
        ((R'.1 - R.1).val : ℝ) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * (q.2.val : ℝ) / (L₂ : ℝ) *
        ((R'.2 - R.2).val : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← torusChar_neg, ← torusChar_add,
      show (-R.1 + R'.1, -R.2 + R'.2) = (R'.1 - R.1, R'.2 - R.2) from
        Prod.ext (sub_eq_neg_add _ _).symm (sub_eq_neg_add _ _).symm]
    simp only [torusChar, torusTheta₁, torusTheta₂, add_mul, Complex.exp_add]; push_cast; rfl
  simp_rw [hprod, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_zmod_exp_eq_ite, sub_eq_zero]
  have heq : R = R' ↔ R'.1 = R.1 ∧ R'.2 = R.2 := by rw [Prod.ext_iff, eq_comm, @eq_comm _ R.2]
  by_cases h1 : R'.1 = R.1 <;> by_cases h2 : R'.2 = R.2 <;> simp [h1, h2, heq, Nat.cast_mul]

end DiscreteBloch

/-! ### Inner Product Linearity and Bloch Creation/Annihilation Operators -/

section FockInnerAPI
variable {M : Type*} [Fintype M]
private lemma fockInner_eq_sum (φ ψ : FockSpace M) :
    fockInner φ ψ = ∑ s : Finset (M × Spin), conj (φ s) * ψ s := rfl
lemma fockInner_zero_left (ψ : FockSpace M) : fockInner 0 ψ = 0 := by rw [fockInner_eq_sum]; simp
lemma fockInner_zero_right (φ : FockSpace M) : fockInner φ 0 = 0 := by rw [fockInner_eq_sum]; simp
lemma fockInner_add_left (φ₁ φ₂ ψ : FockSpace M) : fockInner (φ₁ + φ₂) ψ =
    fockInner φ₁ ψ + fockInner φ₂ ψ := by
  simp only [fockInner_eq_sum, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
lemma fockInner_smul_left (c : ℂ) (φ ψ : FockSpace M) : fockInner (c • φ) ψ =
    conj c * fockInner φ ψ := by
  simp only [fockInner_eq_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
lemma fockInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → FockSpace M) (ψ : FockSpace M) :
    fockInner (∑ i ∈ s, f i) ψ = ∑ i ∈ s, fockInner (f i) ψ := by
  simp only [fockInner_eq_sum, Finset.sum_apply, map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
lemma fockInner_add_right (φ ψ₁ ψ₂ : FockSpace M) : fockInner φ (ψ₁ + ψ₂) =
    fockInner φ ψ₁ + fockInner φ ψ₂ := by
  simp only [fockInner_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma fockInner_sub_right (φ ψ₁ ψ₂ : FockSpace M) : fockInner φ (ψ₁ - ψ₂) =
    fockInner φ ψ₁ - fockInner φ ψ₂ := by
  simp only [fockInner_eq_sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
lemma fockInner_smul_right (c : ℂ) (φ ψ : FockSpace M) :
    fockInner φ (c • ψ) = c * fockInner φ ψ := by
  simp only [fockInner_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
lemma fockInner_sum_right {ι : Type*} (s : Finset ι) (φ : FockSpace M) (g : ι → FockSpace M) :
    fockInner φ (∑ i ∈ s, g i) = ∑ i ∈ s, fockInner φ (g i) := by
  simp only [fockInner_eq_sum, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
lemma fockInner_self_re_eq_zero_iff (ψ : FockSpace M) : (fockInner ψ ψ).re = 0 ↔ ψ = 0 := by
  refine ⟨fun h ↦ (fockInner_self_eq_zero_iff ψ).mp ?_, fun h ↦ by
    subst h; simp [fockInner_eq_sum]⟩
  rw [fockInner_eq_sum, Complex.re_sum] at h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _).mp h
  rw [fockInner_eq_sum]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hs := hall s (Finset.mem_univ s)
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hs; simp [hs]
lemma fockInner_conj_symm (φ ψ : FockSpace M) : conj (fockInner φ ψ) = fockInner ψ φ := by
  simp only [fockInner_eq_sum, map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
@[simp] lemma fockInner_vacuumState [DecidableEq M] :
    fockInner (vacuumState : FockSpace M) vacuumState = 1 := by
  rw [fockInner_eq_sum, Finset.sum_eq_single ∅ (fun _ _ hs ↦ by simp [vacuumState_apply, hs])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [vacuumState_apply]
end FockInnerAPI

section BlochOperators

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

omit [NeZero L₁] [NeZero L₂] in
lemma torusChar_comm (q R : ZMod L₁ × ZMod L₂) : torusChar q R = torusChar R q := by
  simp only [torusChar, torusTheta₁, torusTheta₂]; congr 2; push_cast; ring

/-- Dual discrete Fourier orthogonality `(1 / (L₁ L₂)) ∑_R χ_q(R)* χ_{q'}(R) = δ_{q, q'}`. -/
theorem sum_torusChar_star_mul_torusChar_q (q q' : ZMod L₁ × ZMod L₂) :
    (∑ R : FCell L₁ L₂, star (torusChar q R) * torusChar q' R) =
      if q = q' then ((L₁ * L₂ : ℕ) : ℂ) else 0 :=
  (Finset.sum_congr rfl fun R _ ↦ by rw [torusChar_comm q R, torusChar_comm q' R]).trans
    (sum_torusChar_star_mul_torusChar q q')

private lemma inv_sqrt_card_sq_mul : (((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ)) *
    (((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ)) * ((L₁ * L₂ : ℕ) : ℂ) = 1 := by
  have hpos : (0 : ℝ) < (L₁ * L₂ : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos L₁) (NeZero.pos L₂))
  exact_mod_cast (by field_simp [(Real.sqrt_pos.mpr hpos).ne']
                     exact (Real.sq_sqrt hpos.le).symm :
    (1 / Real.sqrt (L₁ * L₂ : ℕ)) * (1 / Real.sqrt (L₁ * L₂ : ℕ)) * ((L₁ * L₂ : ℕ) : ℝ) = 1)

omit [NeZero L₁] [NeZero L₂] in
private lemma cellOrbital_eq_iff (R R' : FCell L₁ L₂) (α β : Fin 5) :
    cellOrbital R α = cellOrbital R' β ↔ R = R' ∧ α = β :=
  ⟨fun h ↦ Prod.ext_iff.mp ((cellOrbitalEquiv L₁ L₂).injective
    (show cellOrbitalEquiv L₁ L₂ (R, α) = cellOrbitalEquiv L₁ L₂ (R', β) from h)),
   fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩

/-- Bloch-basis fermionic creation operator `c†_{q, α, σ}` on the `L₁ × L₂` torus. -/
noncomputable def blochCreate (q : ZMod L₁ × ZMod L₂) (α : Fin 5) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ) •
    ∑ R : FCell L₁ L₂, torusChar q R • createOp (cellOrbital R α) σ

/-- Bloch-basis fermionic annihilation operator `c_{q, α, σ}` on the `L₁ × L₂` torus. -/
noncomputable def blochAnnihilate (q : ZMod L₁ × ZMod L₂) (α : Fin 5) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ) •
    ∑ R : FCell L₁ L₂, star (torusChar q R) • annihilateOp (cellOrbital R α) σ

lemma blochCreate_def (q : ZMod L₁ × ZMod L₂) (α : Fin 5) (σ : Spin) : blochCreate q α σ =
    ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ) •
      ∑ R : FCell L₁ L₂, torusChar q R • createOp (cellOrbital R α) σ := by
  unfold blochCreate; rfl
lemma blochAnnihilate_def (q : ZMod L₁ × ZMod L₂) (α : Fin 5) (σ : Spin) : blochAnnihilate q α σ =
    ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ) •
      ∑ R : FCell L₁ L₂, star (torusChar q R) • annihilateOp (cellOrbital R α) σ := by
  unfold blochAnnihilate; rfl

@[simp] lemma blochAnnihilate_vacuumState (q : ZMod L₁ × ZMod L₂) (α : Fin 5) (σ : Spin) :
    blochAnnihilate q α σ vacuumState = 0 := by
  have hv (R : FCell L₁ L₂) : annihilateOp (cellOrbital R α) σ
      (vacuumState : FockSpace (OrbitalSite L₁ L₂)) = 0 := by
    convert annihilateOp_vacuumState (M := OrbitalSite L₁ L₂) (cellOrbital R α) σ using 2
    ext s; simp [vacuumState_apply]
  rw [blochAnnihilate_def]; simp [LinearMap.smul_apply, LinearMap.sum_apply, hv]

/-- `blochAnnihilate q α σ` is the Hermitian adjoint of `blochCreate q α σ`. -/
theorem fockInner_blochCreate_left (q : ZMod L₁ × ZMod L₂) (α : Fin 5) (σ : Spin)
    (φ ψ : FockSpace (OrbitalSite L₁ L₂)) :
    fockInner (blochCreate q α σ φ) ψ = fockInner φ (blochAnnihilate q α σ ψ) := by
  rw [blochCreate_def, blochAnnihilate_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, fockInner_smul_left, fockInner_sum_left,
    fockInner_smul_right, fockInner_sum_right, fockInner_createOp_left, conj_ofReal]; rfl

omit [NeZero L₁] [NeZero L₂] in
private lemma smul_sum_anticomm (c : ℂ) {ι : Type*} (s : Finset ι)
    (f g : ι → FockOp (OrbitalSite L₁ L₂)) :
    (c • ∑ x ∈ s, f x) * (c • ∑ y ∈ s, g y) + (c • ∑ y ∈ s, g y) * (c • ∑ x ∈ s, f x) =
      (c * c) • ∑ x ∈ s, ∑ y ∈ s, (f x * g y + g y * f x) := by
  rw [show (c • ∑ x ∈ s, f x) * (c • ∑ y ∈ s, g y) + (c • ∑ y ∈ s, g y) * (c • ∑ x ∈ s, f x) =
      (c * c) • ((∑ x ∈ s, f x) * (∑ y ∈ s, g y) + (∑ y ∈ s, g y) * (∑ x ∈ s, f x)) by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]]
  congr 1; rw [Finset.sum_mul, Finset.sum_mul]; simp only [Finset.mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  exact Finset.sum_add_distrib.symm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib.symm)

/-- Bloch canonical anticommutation `{c_{q,α,σ}, c†_{q',β,σ'}} = δ_{q,q'} δ_{α,β} δ_{σ,σ'}`. -/
theorem blochAnnihilate_mul_blochCreate_add_swap (q q' : ZMod L₁ × ZMod L₂)
    (α β : Fin 5) (σ σ' : Spin) :
    blochAnnihilate q α σ * blochCreate q' β σ' +
        blochCreate q' β σ' * blochAnnihilate q α σ =
      if q = q' ∧ α = β ∧ σ = σ' then 1 else 0 := by
  rw [blochAnnihilate_def, blochCreate_def, smul_sum_anticomm]
  have hterm (R R' : FCell L₁ L₂) : (star (torusChar q R) • annihilateOp (cellOrbital R α) σ) *
      (torusChar q' R' • createOp (cellOrbital R' β) σ') +
      (torusChar q' R' • createOp (cellOrbital R' β) σ') *
      (star (torusChar q R) • annihilateOp (cellOrbital R α) σ) =
      if R = R' ∧ α = β ∧ σ = σ' then
        (star (torusChar q R) * torusChar q' R) • (1 : FockOp (OrbitalSite L₁ L₂)) else 0 := by
    have hc := createOp_mul_annihilateOp_add_swap (cellOrbital R' β) (cellOrbital R α) σ' σ
    simp only [Prod.mk.injEq, cellOrbital_eq_iff, smul_mul_assoc, mul_smul_comm, smul_smul]
      at hc ⊢
    rw [mul_comm (torusChar q' R'), ← smul_add, add_comm, hc]
    by_cases hcond : R = R' ∧ α = β ∧ σ = σ'
    · rcases hcond with ⟨rfl, rfl, rfl⟩; simp
    · simp only [show ¬((R' = R ∧ β = α) ∧ σ' = σ) from
        fun h ↦ hcond ⟨h.1.1.symm, h.1.2.symm, h.2.symm⟩, ↓reduceIte, hcond, smul_zero]
  simp_rw [hterm]; by_cases hcond : α = β ∧ σ = σ'
  · rcases hcond with ⟨rfl, rfl⟩; simp only [and_true]
    rw [show (∑ R : FCell L₁ L₂, ∑ R' : FCell L₁ L₂, if R = R' then
        (star (torusChar q R) * torusChar q' R) • (1 : FockOp (OrbitalSite L₁ L₂)) else 0) =
        (∑ R, star (torusChar q R) * torusChar q' R) • 1 from by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [Finset.sum_eq_single R (fun _ _ h ↦ by simp [h.symm])
        (fun h ↦ absurd (Finset.mem_univ R) h)]; simp,
      sum_torusChar_star_mul_torusChar_q q q', smul_smul]
    by_cases hq : q = q'
    · subst hq; simp only [↓reduceIte]; rw [inv_sqrt_card_sq_mul, one_smul]
    · simp [hq]
  · simp [hcond]

/-- Bloch creation operators anticommute. -/
theorem blochCreate_mul_blochCreate_add_swap (q q' : ZMod L₁ × ZMod L₂) (α β : Fin 5)
    (σ σ' : Spin) : blochCreate q α σ * blochCreate q' β σ' +
      blochCreate q' β σ' * blochCreate q α σ = 0 := by
  rw [blochCreate_def, blochCreate_def, smul_sum_anticomm,
    Finset.sum_eq_zero (fun R _ ↦ Finset.sum_eq_zero fun R' _ ↦ ?_), smul_zero]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (torusChar q' R'), ← smul_add,
    createOp_mul_createOp_add_swap (cellOrbital R α) (cellOrbital R' β) σ σ', smul_zero]

/-- Bloch annihilation operators anticommute. -/
theorem blochAnnihilate_mul_blochAnnihilate_add_swap (q q' : ZMod L₁ × ZMod L₂) (α β : Fin 5)
    (σ σ' : Spin) : blochAnnihilate q α σ * blochAnnihilate q' β σ' +
      blochAnnihilate q' β σ' * blochAnnihilate q α σ = 0 := by
  rw [blochAnnihilate_def, blochAnnihilate_def, smul_sum_anticomm,
    Finset.sum_eq_zero (fun R _ ↦ Finset.sum_eq_zero fun R' _ ↦ ?_), smul_zero]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (star (torusChar q' R')),
    ← smul_add, annihilateOp_mul_annihilateOp_add_swap (cellOrbital R α) (cellOrbital R' β) σ σ',
    smul_zero]

private lemma inv_fourier_sum {M : Type*} [AddCommGroup M] [Module ℂ M]
    (χ : ZMod L₁ × ZMod L₂ → FCell L₁ L₂ → ℂ)
    (hχ : ∀ R R', ∑ q, χ q R * star (χ q R') = if R = R' then ((L₁ * L₂ : ℕ) : ℂ) else 0)
    (f : FCell L₁ L₂ → M) (R : FCell L₁ L₂) :
    ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ) • ∑ q : ZMod L₁ × ZMod L₂, χ q R •
      (((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ) • ∑ R', star (χ q R') • f R') = f R := by
  set c : ℂ := ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ)
  simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hs (R' : FCell L₁ L₂) : (∑ q, c * (χ q R * (c * star (χ q R')))) =
      (c * c) * ∑ q, χ q R * star (χ q R') := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_eq_single R (fun R' _ hne ↦ by rw [← Finset.sum_smul, hs, hχ]; simp [hne.symm])
    (fun h ↦ absurd (Finset.mem_univ R) h), ← Finset.sum_smul, hs, hχ]
  simp only [↓reduceIte]; rw [inv_sqrt_card_sq_mul, one_smul]

/-- Inverse Fourier expansion of `createOp (cellOrbital R α) σ` in the Bloch basis. -/
theorem createOp_cellOrbital_eq_sum_blochCreate (R : FCell L₁ L₂) (α : Fin 5) (σ : Spin) :
    createOp (cellOrbital R α) σ = ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ) •
      ∑ q : ZMod L₁ × ZMod L₂, star (torusChar q R) • blochCreate q α σ := by
  simp only [blochCreate_def]
  simpa only [star_star] using (inv_fourier_sum (fun q R' ↦ star (torusChar q R'))
    (fun R₁ R₂ ↦ by simp only [star_star]; exact sum_torusChar_star_mul_torusChar R₁ R₂)
    (fun R' ↦ createOp (cellOrbital R' α) σ) R).symm

/-- Inverse Fourier expansion of `annihilateOp (cellOrbital R α) σ` in the Bloch basis. -/
theorem annihilateOp_cellOrbital_eq_sum_blochAnnihilate (R : FCell L₁ L₂) (α : Fin 5)
    (σ : Spin) : annihilateOp (cellOrbital R α) σ = ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ) •
      ∑ q : ZMod L₁ × ZMod L₂, torusChar q R • blochAnnihilate q α σ := by
  simp only [blochAnnihilate_def]
  exact (inv_fourier_sum torusChar (fun R₁ R₂ ↦ by
    simp_rw [mul_comm (torusChar _ R₁)]; rw [sum_torusChar_star_mul_torusChar R₂ R₁]
    by_cases h : R₁ = R₂ <;> simp [h, eq_comm])
    (fun R' ↦ annihilateOp (cellOrbital R' α) σ) R).symm

private noncomputable def blochBilin (q : ZMod L₁ × ZMod L₂) (σ : Spin) (α β : Fin 5) :
    FockOp (OrbitalSite L₁ L₂) := blochCreate q α σ * blochAnnihilate q β σ

private lemma sum_createOp_mul_annihilateOp_shift (Δ : FCell L₁ L₂) (α β : Fin 5) (σ : Spin) :
    (∑ R : FCell L₁ L₂, createOp (cellOrbital R α) σ *
        annihilateOp (cellOrbital (R.1 + Δ.1, R.2 + Δ.2) β) σ) =
      ∑ q : ZMod L₁ × ZMod L₂, torusChar q Δ • blochBilin q σ α β := by
  set c : ℂ := ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ)
  have hexp (R : FCell L₁ L₂) : createOp (cellOrbital R α) σ *
        annihilateOp (cellOrbital (R.1 + Δ.1, R.2 + Δ.2) β) σ = (c * c) • ∑ q, ∑ q',
      (star (torusChar q R) * torusChar q' R * torusChar q' Δ) •
        (blochCreate q α σ * blochAnnihilate q' β σ) := by
    rw [createOp_cellOrbital_eq_sum_blochCreate, annihilateOp_cellOrbital_eq_sum_blochAnnihilate,
      smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1
    rw [Finset.sum_mul]; simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [torusChar_add]; congr 1; ring
  simp_rw [hexp, ← Finset.smul_sum]; rw [Finset.sum_comm]
  have hinner (q : ZMod L₁ × ZMod L₂) : (∑ R : FCell L₁ L₂, ∑ q',
      (star (torusChar q R) * torusChar q' R * torusChar q' Δ) •
        (blochCreate q α σ * blochAnnihilate q' β σ)) =
      (((L₁ * L₂ : ℕ) : ℂ) * torusChar q Δ) • blochBilin q σ α β := by
    rw [Finset.sum_comm, Finset.sum_eq_single q (fun q' _ hne ↦ by
      simp_rw [← Finset.sum_smul, ← Finset.sum_mul, sum_torusChar_star_mul_torusChar_q q q']
      simp [hne.symm]) (fun h ↦ absurd (Finset.mem_univ q) h)]
    simp_rw [← Finset.sum_smul, ← Finset.sum_mul, sum_torusChar_star_mul_torusChar_q q q]
    simp [blochBilin]
  simp_rw [hinner, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, inv_sqrt_card_sq_mul, one_mul]

private lemma sum_createOp_shift_mul_annihilateOp (Δ : FCell L₁ L₂) (α β : Fin 5) (σ : Spin) :
    (∑ R : FCell L₁ L₂, createOp (cellOrbital (R.1 + Δ.1, R.2 + Δ.2) α) σ *
        annihilateOp (cellOrbital R β) σ) =
      ∑ q : ZMod L₁ × ZMod L₂, star (torusChar q Δ) • blochBilin q σ α β := by
  rw [← Equiv.sum_comp (Equiv.addRight (-Δ))]
  have heq : (∑ R : FCell L₁ L₂, createOp (cellOrbital ((Equiv.addRight (-Δ) R).1 + Δ.1,
        (Equiv.addRight (-Δ) R).2 + Δ.2) α) σ *
        annihilateOp (cellOrbital (Equiv.addRight (-Δ) R) β) σ) = ∑ R : FCell L₁ L₂,
      createOp (cellOrbital R α) σ * annihilateOp (cellOrbital (R.1 + -Δ.1, R.2 + -Δ.2) β) σ :=
    Finset.sum_congr rfl fun R _ ↦ by
      rw [show Equiv.addRight (-Δ) R = (R.1 + -Δ.1, R.2 + -Δ.2) from rfl]; simp [add_assoc]
  rw [heq, sum_createOp_mul_annihilateOp_shift (-Δ.1, -Δ.2) α β σ]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [torusChar_neg]

private lemma sum_cellOrbital_numOp (α : Fin 5) :
    (∑ R : FCell L₁ L₂, ∑ σ : Spin, numOp (cellOrbital R α) σ) =
      ∑ q : ZMod L₁ × ZMod L₂, ∑ σ : Spin, blochBilin q σ α α := by
  rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans Finset.sum_comm
  simpa [numOp_def] using
    sum_createOp_mul_annihilateOp_shift (L₁ := L₁) (L₂ := L₂) (0, 0) α α σ

private lemma sum_sum_sum_comm {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ b : β, ∑ c : γ, ∑ a : α, f a b c :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

private lemma totalNumOp_eq_sum_numOp :
    totalNumOp (OrbitalSite L₁ L₂) = ∑ m : OrbitalSite L₁ L₂, ∑ σ : Spin, numOp m σ := by
  refine LinearMap.ext fun φ ↦ funext fun s ↦ ?_
  have hexp : φ = ∑ t : Finset (OrbitalSite L₁ L₂ × Spin), φ t • basisState t := by
    ext u; rw [Finset.sum_apply, Finset.sum_eq_single u (fun _ _ ht ↦ by
      simp [basisState_apply, ht.symm]) (fun hu ↦ absurd (Finset.mem_univ u) hu)]
    simp [basisState_apply]
  have hb (t : Finset (OrbitalSite L₁ L₂ × Spin)) :
      totalNumOp (OrbitalSite L₁ L₂) (basisState t) s =
        (∑ m : OrbitalSite L₁ L₂, ∑ σ : Spin, numOp m σ) (basisState t) s := by
    rw [show totalNumOp (OrbitalSite L₁ L₂) (basisState t) = (t.card : ℂ) • basisState t from by
      convert totalNumOp_basisState (M := OrbitalSite L₁ L₂) t]
    simp only [LinearMap.sum_apply, Finset.sum_apply, numOp_apply, basisState_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hts : t = s
    · subst hts; simp only [↓reduceIte, mul_one]
      rw [show (t.card : ℂ) = ∑ x : OrbitalSite L₁ L₂ × Spin, if x ∈ t then (1 : ℂ) else 0 by
        simp, Fintype.sum_prod_type]
    · simp [Ne.symm hts]
  have hlin (T : FockOp (OrbitalSite L₁ L₂)) : T φ s = ∑ t, φ t * T (basisState t) s := by
    conv_lhs => rw [hexp, map_sum]; simp [Finset.sum_apply, map_smul, smul_eq_mul]
  rw [hlin, hlin]; exact Finset.sum_congr rfl fun t _ ↦ congrArg (φ t * ·) (hb t)

/-- Total particle number operator expressed in the Bloch basis. -/
theorem totalNumOp_eq_sum_blochCreate : totalNumOp (OrbitalSite L₁ L₂) =
    ∑ q : ZMod L₁ × ZMod L₂, ∑ α : Fin 5, ∑ σ : Spin,
      blochCreate q α σ * blochAnnihilate q α σ := by
  rw [totalNumOp_eq_sum_numOp, sum_orbitalSite_eq_sum_cellOrbital, Finset.sum_comm]
  simp_rw [sum_cellOrbital_numOp]
  rw [sum_sum_sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private def pOrbIdx : Sublattice → POrbital → Fin 5
  | .A, .px => 0 | .A, .py => 1 | .B, .px => 2 | .B, .py => 3
private def pCoord (d : ℝ × ℝ) : POrbital → ℂ | .px => (d.1 : ℂ) | .py => (d.2 : ℂ)
private lemma sum_pOrb {M : Type*} [AddCommMonoid M] (f : POrbital → M) :
    (∑ o : POrbital, f o) = f .px + f .py := by
  rw [← Equiv.sum_comp pOrbitalEquivFinTwo.symm, Fin.sum_univ_two]; rfl
private lemma pProjCreate_eq (s : Sublattice) (R : FCell L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    pProjCreate (s, R) d σ = ∑ o, pCoord d o • createOp (cellOrbital R (pOrbIdx s o)) σ := by
  rw [sum_pOrb]; cases s <;> simp [pProjCreate_def, pCreate_def, cellOrbital, pOrbIdx, pCoord]
private lemma pProjAnnihilate_eq (s : Sublattice) (R : FCell L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    pProjAnnihilate (s, R) d σ =
      ∑ o, pCoord d o • annihilateOp (cellOrbital R (pOrbIdx s o)) σ := by
  rw [sum_pOrb]
  cases s <;> simp [pProjAnnihilate_def, pAnnihilate_def, cellOrbital, pOrbIdx, pCoord]

private lemma sum_pProj_mul_shift (s₁ s₂ : Sublattice) (Δ : FCell L₁ L₂) (d₁ d₂ : ℝ × ℝ)
    (σ : Spin) : (∑ R : FCell L₁ L₂, pProjCreate (s₁, R) d₁ σ *
      pProjAnnihilate (s₂, (R.1 + Δ.1, R.2 + Δ.2)) d₂ σ) = ∑ q : ZMod L₁ × ZMod L₂, ∑ o₁, ∑ o₂,
      (pCoord d₁ o₁ * pCoord d₂ o₂ * torusChar q Δ) •
        blochBilin q σ (pOrbIdx s₁ o₁) (pOrbIdx s₂ o₂) := by
  simp_rw [pProjCreate_eq, pProjAnnihilate_eq, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_smul]; rw [sum_sum_sum_comm]
  simp_rw [← Finset.smul_sum, sum_createOp_mul_annihilateOp_shift, Finset.smul_sum, smul_smul]
  rw [sum_sum_sum_comm, sum_sum_sum_comm]

private lemma sum_pProj_shift_mul (s₁ s₂ : Sublattice) (Δ : FCell L₁ L₂) (d₁ d₂ : ℝ × ℝ)
    (σ : Spin) : (∑ R : FCell L₁ L₂, pProjCreate (s₁, (R.1 + Δ.1, R.2 + Δ.2)) d₁ σ *
      pProjAnnihilate (s₂, R) d₂ σ) = ∑ q : ZMod L₁ × ZMod L₂, ∑ o₁, ∑ o₂,
      (pCoord d₁ o₁ * pCoord d₂ o₂ * star (torusChar q Δ)) •
        blochBilin q σ (pOrbIdx s₁ o₁) (pOrbIdx s₂ o₂) := by
  simp_rw [pProjCreate_eq, pProjAnnihilate_eq, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_smul]; rw [sum_sum_sum_comm]
  simp_rw [← Finset.smul_sum, sum_createOp_shift_mul_annihilateOp, Finset.smul_sum, smul_smul]
  rw [sum_sum_sum_comm, sum_sum_sum_comm]

private lemma sum_f_mul_pProj_shift (s : Sublattice) (Δ : FCell L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    (∑ R : FCell L₁ L₂, fCreate R σ * pProjAnnihilate (s, (R.1 + Δ.1, R.2 + Δ.2)) d σ) =
      ∑ q : ZMod L₁ × ZMod L₂, ∑ o, (pCoord d o * torusChar q Δ) •
        blochBilin q σ 4 (pOrbIdx s o) := by
  simp_rw [show ∀ R : FCell L₁ L₂, fCreate R σ = createOp (cellOrbital R 4) σ from fun _ ↦ rfl,
    pProjAnnihilate_eq, Finset.mul_sum, mul_smul_comm]; rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, sum_createOp_mul_annihilateOp_shift, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

private lemma sum_pProj_shift_mul_f (s : Sublattice) (Δ : FCell L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    (∑ R : FCell L₁ L₂, pProjCreate (s, (R.1 + Δ.1, R.2 + Δ.2)) d σ * fAnnihilate R σ) =
      ∑ q : ZMod L₁ × ZMod L₂, ∑ o, (pCoord d o * star (torusChar q Δ)) •
        blochBilin q σ (pOrbIdx s o) 4 := by
  simp_rw [show ∀ R : FCell L₁ L₂, fAnnihilate R σ = annihilateOp (cellOrbital R 4) σ from
    fun _ ↦ rfl, pProjCreate_eq, Finset.sum_mul, smul_mul_assoc]; rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, sum_createOp_shift_mul_annihilateOp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

private lemma c_sqrt3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private def pStep (L₁ L₂ : ℕ) : Fin 3 → FCell L₁ L₂ | 0 => (1, -1) | 1 => (0, 0) | 2 => (0, -1)
omit [NeZero L₁] [NeZero L₂] in
private lemma honeycombNeighbor_eq_pStep (R : FCell L₁ L₂) (j : Fin 3) :
    honeycombNeighbor R j = (.B, (R.1 + (pStep L₁ L₂ j).1, R.2 + (pStep L₁ L₂ j).2)) := by
  fin_cases j <;> simp [pStep, sub_eq_add_neg]

private lemma bh_p (tp tf tfp mp : ℝ) (k : ℝ × ℝ) :
    blochHam tp tf tfp mp k 2 0 =
      (tp : ℂ) * (star (blochPhase₁ k) * blochPhase₂ k + (1 + blochPhase₂ k) / 4) ∧
    blochHam tp tf tfp mp k 2 1 = (tp : ℂ) * ((Real.sqrt 3 : ℝ) * (blochPhase₂ k - 1) / 4) ∧
    blochHam tp tf tfp mp k 3 0 = (tp : ℂ) * ((Real.sqrt 3 : ℝ) * (blochPhase₂ k - 1) / 4) ∧
    blochHam tp tf tfp mp k 3 1 = (tp : ℂ) * (3 * (1 + blochPhase₂ k) / 4) ∧
    blochHam tp tf tfp mp k 0 2 =
      (tp : ℂ) * (blochPhase₁ k * star (blochPhase₂ k) + (1 + star (blochPhase₂ k)) / 4) ∧
    blochHam tp tf tfp mp k 0 3 =
      (tp : ℂ) * ((Real.sqrt 3 : ℝ) * (star (blochPhase₂ k) - 1) / 4) ∧
    blochHam tp tf tfp mp k 1 2 =
      (tp : ℂ) * ((Real.sqrt 3 : ℝ) * (star (blochPhase₂ k) - 1) / 4) ∧
    blochHam tp tf tfp mp k 1 3 = (tp : ℂ) * (3 * (1 + star (blochPhase₂ k)) / 4) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma kineticP_eq_sum_bloch (t_p t_f t_fp μ_p : ℝ) :
    (kineticP t_p : FockOp (OrbitalSite L₁ L₂)) = ∑ q : ZMod L₁ × ZMod L₂, ∑ σ : Spin,
      ((∑ o₁, ∑ o₂, blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) (pOrbIdx .B o₁)
          (pOrbIdx .A o₂) • blochBilin q σ (pOrbIdx .B o₁) (pOrbIdx .A o₂)) +
        ∑ o₁, ∑ o₂, blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) (pOrbIdx .A o₁)
          (pOrbIdx .B o₂) • blochBilin q σ (pOrbIdx .A o₁) (pOrbIdx .B o₂)) := by
  have hL : (kineticP t_p : FockOp (OrbitalSite L₁ L₂)) = ∑ σ : Spin, (t_p : ℂ) • ∑ j : Fin 3,
      ∑ R : FCell L₁ L₂, (pProjCreate (honeycombNeighbor R j) (vVec j) σ *
        pProjAnnihilate (.A, R) (vVec j) σ + pProjCreate (.A, R) (vVec j) σ *
        pProjAnnihilate (honeycombNeighbor R j) (vVec j) σ) := by
    rw [kineticP_def, Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]
  rw [hL, Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [honeycombNeighbor_eq_pStep, Finset.sum_add_distrib, sum_pProj_shift_mul,
    sum_pProj_mul_shift]; rw [smul_add]; simp_rw [Finset.smul_sum]
  conv_lhs => arg 1; rw [Finset.sum_comm]; arg 2; intro q; rw [sum_sum_sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]; arg 2; intro q; rw [sum_sum_sum_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun q _ ↦ ?_ <;>
    (have hbh := bh_p t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q)
     refine Finset.sum_congr rfl fun o₁ _ ↦ Finset.sum_congr rfl fun o₂ _ ↦ ?_
     simp_rw [smul_smul, ← Finset.sum_smul]; congr 1; rw [Fin.sum_univ_three]
     cases o₁ <;> cases o₂ <;> simp only [pOrbIdx, pCoord, pStep, hbh.1, hbh.2.1, hbh.2.2.1,
       hbh.2.2.2.1, hbh.2.2.2.2.1, hbh.2.2.2.2.2.1, hbh.2.2.2.2.2.2.1, hbh.2.2.2.2.2.2.2,
       torusChar_1_n1, torusChar_zero, torusChar_0_n1, vVec_zero, vVec_one, vVec_two, star_one,
       star_mul', star_star] <;> push_cast <;> ring_nf; rw [c_sqrt3_sq]; ring)

private def fStep (L₁ L₂ : ℕ) : Fin 6 → FCell L₁ L₂
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 1) | 3 => (-1, 0) | 4 => (0, -1) | 5 => (1, -1)
omit [NeZero L₁] [NeZero L₂] in
private lemma fNeighbor_eq_fStep (R : FCell L₁ L₂) (i : Fin 6) :
    fNeighbor R i = (R.1 + (fStep L₁ L₂ i).1, R.2 + (fStep L₁ L₂ i).2) := by
  fin_cases i <;> simp [fStep, sub_eq_add_neg]

private lemma kineticF_eq_sum_bloch (t_f : ℝ) :
    (kineticF t_f : FockOp (OrbitalSite L₁ L₂)) = ∑ q : ZMod L₁ × ZMod L₂, ∑ σ : Spin,
      ((2 * t_f * blochG (torusMomentum L₁ L₂ q) : ℝ) : ℂ) • blochBilin q σ 4 4 := by
  have hL : (kineticF t_f : FockOp (OrbitalSite L₁ L₂)) = ∑ σ : Spin, (t_f : ℂ) • ∑ i : Fin 6,
      ∑ R : FCell L₁ L₂, fCreate (fNeighbor R i) σ * fAnnihilate R σ := by
    rw [kineticF_def, Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]
  have hstep (σ : Spin) (i : Fin 6) :
      (∑ R : FCell L₁ L₂, fCreate (fNeighbor R i) σ * fAnnihilate R σ) =
        ∑ q : ZMod L₁ × ZMod L₂, star (torusChar q (fStep L₁ L₂ i)) • blochBilin q σ 4 4 := by
    simp only [fCreate_def, fAnnihilate_def, fNeighbor_eq_fStep]
    exact sum_createOp_shift_mul_annihilateOp (fStep L₁ L₂ i) 4 4 σ
  rw [hL, Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [hstep]; rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_smul, smul_smul]; congr 1; rw [Fin.sum_univ_six]
  simp only [fStep, torusChar_1_0, torusChar_0_1, torusChar_n1_1, torusChar_n1_0, torusChar_0_n1,
    torusChar_1_n1, star_mul', star_star]
  push_cast; rw [mul_comm 2 (t_f : ℂ), mul_assoc, blochG_ofReal_eq_phases]; ring

private def hexSub : Fin 6 → Sublattice | 0 | 2 | 4 => .A | _ => .B
private def hexStep (L₁ L₂ : ℕ) : Fin 6 → FCell L₁ L₂
  | 0 | 1 => (0, 0) | 2 => (-1, 1) | 3 | 4 => (-1, 0) | 5 => (0, -1)
omit [NeZero L₁] [NeZero L₂] in
private lemma hexVertex_eq_hexStep (R : FCell L₁ L₂) (i : Fin 6) :
    hexVertex R i = (hexSub i, (R.1 + (hexStep L₁ L₂ i).1, R.2 + (hexStep L₁ L₂ i).2)) := by
  fin_cases i <;> simp [hexSub, hexStep, sub_eq_add_neg]

private lemma bh_fp (tp tf tfp mp : ℝ) (k : ℝ × ℝ) :
    blochHam tp tf tfp mp k 4 0 =
      (tfp : ℂ) * ((Real.sqrt 3 : ℝ) * star (blochPhase₁ k) * (1 - blochPhase₂ k) / 2) ∧
    blochHam tp tf tfp mp k 0 4 =
      (tfp : ℂ) * ((Real.sqrt 3 : ℝ) * blochPhase₁ k * (1 - star (blochPhase₂ k)) / 2) ∧
    blochHam tp tf tfp mp k 4 1 =
      (tfp : ℂ) * (1 - star (blochPhase₁ k) * (1 + blochPhase₂ k) / 2) ∧
    blochHam tp tf tfp mp k 1 4 =
      (tfp : ℂ) * (1 - blochPhase₁ k * (1 + star (blochPhase₂ k)) / 2) ∧
    blochHam tp tf tfp mp k 4 2 =
      (tfp : ℂ) * ((Real.sqrt 3 : ℝ) * (1 - star (blochPhase₂ k)) / 2) ∧
    blochHam tp tf tfp mp k 2 4 = (tfp : ℂ) * ((Real.sqrt 3 : ℝ) * (1 - blochPhase₂ k) / 2) ∧
    blochHam tp tf tfp mp k 4 3 =
      (tfp : ℂ) * (star (blochPhase₁ k) - (1 + star (blochPhase₂ k)) / 2) ∧
    blochHam tp tf tfp mp k 3 4 = (tfp : ℂ) * (blochPhase₁ k - (1 + blochPhase₂ k) / 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma kineticFP_eq_sum_bloch (t_p t_f t_fp μ_p : ℝ) :
    (kineticFP t_fp : FockOp (OrbitalSite L₁ L₂)) = ∑ q : ZMod L₁ × ZMod L₂, ∑ σ : Spin,
      ((∑ o : POrbital, (blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) 4 (pOrbIdx .A o) •
          blochBilin q σ 4 (pOrbIdx .A o) +
        blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) (pOrbIdx .A o) 4 •
          blochBilin q σ (pOrbIdx .A o) 4)) +
        ∑ o : POrbital, (blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) 4 (pOrbIdx .B o) •
          blochBilin q σ 4 (pOrbIdx .B o) +
        blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) (pOrbIdx .B o) 4 •
          blochBilin q σ (pOrbIdx .B o) 4)) := by
  have hL : (kineticFP t_fp : FockOp (OrbitalSite L₁ L₂)) = ∑ σ : Spin, (t_fp : ℂ) • ∑ i : Fin 6,
      ((-1 : ℂ) ^ i.val) • ∑ R : FCell L₁ L₂, (fCreate R σ * pProjAnnihilate (hexVertex R i)
        (uPerpVec i) σ + pProjCreate (hexVertex R i) (uPerpVec i) σ * fAnnihilate R σ) := by
    rw [kineticFP_def, Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact congrArg ((t_fp : ℂ) • ·) (Finset.sum_congr rfl fun _ _ ↦
      Finset.smul_sum.symm)
  have hcol (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃ e₄ : ℂ)
      (X₁ X₂ X₃ X₄ : FockOp (OrbitalSite L₁ L₂)) (h₁ : a₁ + a₂ + a₃ = e₁)
      (h₂ : b₁ + b₂ + b₃ = e₂) (h₃ : c₁ + c₂ + c₃ = e₃) (h₄ : d₁ + d₂ + d₃ = e₄) :
      (a₁ • X₁ + b₁ • X₂) + (c₁ • X₃ + d₁ • X₄) + (a₂ • X₁ + b₂ • X₂) + (c₂ • X₃ + d₂ • X₄) +
        (a₃ • X₁ + b₃ • X₂) + (c₃ • X₃ + d₃ • X₄) =
      (e₁ • X₁ + e₂ • X₂) + (e₃ • X₃ + e₄ • X₄) := by rw [← h₁, ← h₂, ← h₃, ← h₄]; module
  rw [hL, Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [hexVertex_eq_hexStep, Finset.sum_add_distrib, sum_f_mul_pProj_shift,
    sum_pProj_shift_mul_f, Finset.smul_sum, smul_add, Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Fin.sum_univ_six]
  simp only [hexSub, hexStep, Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two,
    neg_one_sq, show (-1 : ℂ) ^ (3 : Fin 6).val = -1 by norm_num, show (-1 : ℂ) ^ (4 : Fin 6).val
    = 1 by norm_num, show (-1 : ℂ) ^ (5 : Fin 6).val = -1 by norm_num, Fin.isValue, uPerpVec_zero,
    uPerpVec_one, uPerpVec_two, uPerpVec_three, uPerpVec_four, uPerpVec_five, torusChar_zero,
    torusChar_n1_1, torusChar_n1_0, torusChar_0_n1, star_one, star_mul', star_star, smul_smul,
    one_mul, neg_mul, ← Finset.sum_add_distrib]
  have hbh := bh_fp t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q)
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  cases o <;> simp only [pOrbIdx, pCoord, hbh.1, hbh.2.1, hbh.2.2.1, hbh.2.2.2.1, hbh.2.2.2.2.1,
      hbh.2.2.2.2.2.1, hbh.2.2.2.2.2.2.1, hbh.2.2.2.2.2.2.2] <;> exact hcol _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)

private lemma chemPotHam_eq_sum_bloch (μ_p μ_f : ℝ) :
    (chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)) = ∑ q : ZMod L₁ × ZMod L₂, ∑ σ : Spin,
      ((-(μ_p : ℂ)) • (blochBilin q σ 0 0 + blochBilin q σ 1 1 + blochBilin q σ 2 2 +
        blochBilin q σ 3 3) + (-(μ_f : ℂ)) • blochBilin q σ 4 4) := by
  have hps (s : Sublattice) (o : POrbital) : (∑ R : FCell L₁ L₂, ∑ σ : Spin,
      numOp (.pSite (s, R) o) σ) = ∑ q, ∑ σ, blochBilin q σ (pOrbIdx s o) (pOrbIdx s o) := by
    cases s <;> cases o <;> [exact sum_cellOrbital_numOp 0; exact sum_cellOrbital_numOp 1;
      exact sum_cellOrbital_numOp 2; exact sum_cellOrbital_numOp 3]
  have hp : (totalNumP : FockOp (OrbitalSite L₁ L₂)) = ∑ q : ZMod L₁ × ZMod L₂, ∑ σ : Spin,
      (blochBilin q σ 0 0 + blochBilin q σ 1 1 + blochBilin q σ 2 2 + blochBilin q σ 3 3) := by
    rw [totalNumP_def, Fintype.sum_prod_type, show (Finset.univ : Finset Sublattice) =
      insert .A {.B} from by ext s; cases s <;> simp, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp_rw [sum_pOrb, Finset.sum_add_distrib, pNumOp_def, hps, pOrbIdx, ← Finset.sum_add_distrib,
      add_assoc]
  have hf : (totalNumF : FockOp (OrbitalSite L₁ L₂)) = ∑ q, ∑ σ, blochBilin q σ 4 4 :=
    (show (totalNumF : FockOp (OrbitalSite L₁ L₂)) = ∑ R, ∑ σ, numOp (cellOrbital R 4) σ by
      rw [totalNumF_def]; rfl).trans (sum_cellOrbital_numOp 4)
  rw [chemPotHam_def, hp, hf, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg]
  simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.smul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [neg_smul]

/-- Exact Bloch diagonalization of `singleParticleHam` at `μ_f = muFCrit`. -/
theorem singleParticleHam_eq_sum_blochHam (t_p t_f t_fp μ_p : ℝ) :
    (singleParticleHam t_p t_f t_fp μ_p (muFCrit t_p t_f t_fp μ_p) :
        FockOp (OrbitalSite L₁ L₂)) =
      ∑ q : ZMod L₁ × ZMod L₂, ∑ α : Fin 5, ∑ β : Fin 5, ∑ σ : Spin,
        blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) α β •
          (blochCreate q α σ * blochAnnihilate q β σ) := by
  rw [singleParticleHam_def, kineticHam_def, kineticP_eq_sum_bloch t_p t_f t_fp μ_p,
    kineticF_eq_sum_bloch, kineticFP_eq_sum_bloch t_p t_f t_fp μ_p, chemPotHam_eq_sum_bloch,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hR : (∑ q : ZMod L₁ × ZMod L₂, ∑ α : Fin 5, ∑ β : Fin 5, ∑ σ : Spin, blochHam t_p t_f t_fp
      μ_p (torusMomentum L₁ L₂ q) α β • blochBilin q σ α β) = ∑ q : ZMod L₁ × ZMod L₂, ∑ σ : Spin,
      ∑ α : Fin 5, ∑ β : Fin 5, blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) α β •
      blochBilin q σ α β :=
    Finset.sum_congr rfl fun _ _ ↦ (sum_sum_sum_comm _).trans (sum_sum_sum_comm _)
  change _ = ∑ q, ∑ α : Fin 5, ∑ β : Fin 5, ∑ σ : Spin,
    blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) α β • blochBilin q σ α β
  rw [hR]; refine Finset.sum_congr rfl fun q _ ↦ ?_; simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; set k := torusMomentum L₁ L₂ q
  have hd : blochHam t_p t_f t_fp μ_p k 0 0 = -(μ_p : ℂ) ∧ blochHam t_p t_f t_fp μ_p k 1 1 =
      -(μ_p : ℂ) ∧ blochHam t_p t_f t_fp μ_p k 2 2 = -(μ_p : ℂ) ∧ blochHam t_p t_f t_fp μ_p k 3 3
      = -(μ_p : ℂ) ∧ blochHam t_p t_f t_fp μ_p k 0 1 = 0 ∧ blochHam t_p t_f t_fp μ_p k 1 0 = 0 ∧
      blochHam t_p t_f t_fp μ_p k 2 3 = 0 ∧ blochHam t_p t_f t_fp μ_p k 3 2 = 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp_rw [Fin.sum_univ_five, sum_pOrb, pOrbIdx, smul_add]
  rw [show blochHam t_p t_f t_fp μ_p k 4 4 • blochBilin q σ 4 4 = ((2 * t_f * blochG k : ℝ) : ℂ) •
      blochBilin q σ 4 4 + (-(muFCrit t_p t_f t_fp μ_p : ℂ)) • blochBilin q σ 4 4 from by
    rw [← add_smul, show blochHam t_p t_f t_fp μ_p k 4 4 =
      (2 * t_f * blochG k - muFCrit t_p t_f t_fp μ_p : ℂ) from rfl]; congr 1; push_cast; ring]
  simp only [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2, zero_smul, zero_add, add_zero]; abel

omit [NeZero L₁] [NeZero L₂] in
/-- Bravais translation invariance of `localizedWavefn` across unit cells `cellOrbital`. -/
lemma localizedWavefn_cellOrbital_shift (t_f t_fp : ℝ) (R₀ R : FCell L₁ L₂) (α : Fin 5) :
    localizedWavefn t_f t_fp R₀ (cellOrbital R α) =
      localizedWavefn t_f t_fp (R₀.1 - R.1, R₀.2 - R.2) (cellOrbital 0 α) := by
  have hshift (i : Fin 6) : hexVertex R₀ i = ((hexVertex (R₀.1 - R.1, R₀.2 - R.2) i).1,
      ((hexVertex (R₀.1 - R.1, R₀.2 - R.2) i).2.1 + R.1,
       (hexVertex (R₀.1 - R.1, R₀.2 - R.2) i).2.2 + R.2)) := by
    simp only [hexVertex_eq_hexStep]; exact Prod.ext rfl (Prod.ext (by ring) (by ring))
  have hhex (s : Sublattice) (i : Fin 6) : ((s, R) = hexVertex R₀ i) ↔
      ((s, ((0 : ZMod L₁), (0 : ZMod L₂))) = hexVertex (R₀.1 - R.1, R₀.2 - R.2) i) := by
    rw [hshift i]; rcases hexVertex (R₀.1 - R.1, R₀.2 - R.2) i with ⟨s', x, y⟩
    simp only [Prod.mk.injEq, and_congr_right_iff]; intro _; rw [Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩⟩
  have hp (s : Sublattice) (o : POrbital) : localizedWavefn t_f t_fp R₀ (.pSite (s, R) o) =
      localizedWavefn t_f t_fp (R₀.1 - R.1, R₀.2 - R.2) (.pSite (s, (0, 0)) o) := by
    cases o <;> simp only [localizedWavefn_pSite, lowerLoopWavefn_def, hhex]
  fin_cases α <;> first
    | exact hp .A .px | exact hp .A .py | exact hp .B .px | exact hp .B .py
    | simp [cellOrbital, localizedWavefn_fSite, Prod.ext_iff, sub_eq_zero, eq_comm]

end BlochOperators

end

end Papers.arxiv_2011_10554
