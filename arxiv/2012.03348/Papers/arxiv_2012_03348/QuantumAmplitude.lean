module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Giurgica-Tiron, Iordanis Kerenidis,
   Farrokh Labib, Anupam Prakash, William Zeng, "Low depth algorithms for quantum amplitude
   estimation", arXiv:2012.03348, https://arxiv.org/abs/2012.03348, DOI:
   https://doi.org/10.22331/q-2022-06-27-745. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Amplitude Amplification States and Depolarizing Noise

Formalizes the quantum state evolution and measurement probabilities for amplitude estimation
in `arXiv:2012.03348` ("Low depth algorithms for quantum amplitude estimation"):

- Standard amplitude amplification iterates (`eq:ae`, `main.tex:523`) on
  `EuclideanSpace ℂ (ι × Bool)` reusing `Cslib.Quantum.ket` and `Cslib.Quantum.measureProb`.
- Hadamard-basis amplitude amplification (`eq:hae`, `main.tex:530`) and Hadamard-basis measurement
  probabilities (`main.tex:628–630`), together with counterexamples documenting the missing final
  Hadamard basis change at `k = 0` and the need for equal ancilla states `x = x'` (or a 2D
  subspace Hadamard reflection).
- Depolarizing noise channel evolution on 2D density matrices (`Cslib.Quantum.IsDensityMatrix`,
  `Cslib.Quantum.pureState`) proving Proposition 2.4 (`prop:prob_under_noise`, `eq:depoldef`,
  `main.tex:408–413`).
-/

public section

namespace Papers.arxiv_2012_03348

open Finset Cslib.Quantum
open scoped Matrix ComplexOrder

private theorem cos_step_trig (α θ : ℝ) :
    2 * Real.cos (α + θ) * Real.cos θ - Real.cos α = Real.cos (α + 2 * θ) := by
  have h1 : Real.cos (α + 2 * θ) =
      Real.cos (α + θ) * Real.cos θ - Real.sin (α + θ) * Real.sin θ := by
    calc Real.cos (α + 2 * θ) = Real.cos ((α + θ) + θ) := by ring_nf
      _ = Real.cos (α + θ) * Real.cos θ - Real.sin (α + θ) * Real.sin θ := Real.cos_add _ _
  have h2 : Real.cos α = Real.cos (α + θ) * Real.cos θ + Real.sin (α + θ) * Real.sin θ := by
    calc Real.cos α = Real.cos ((α + θ) - θ) := by ring_nf
      _ = Real.cos (α + θ) * Real.cos θ + Real.sin (α + θ) * Real.sin θ := Real.cos_sub _ _
  linarith

private theorem sin_step_trig (α θ : ℝ) :
    2 * Real.cos (α + θ) * Real.sin θ + Real.sin α = Real.sin (α + 2 * θ) := by
  have h1 : Real.sin (α + 2 * θ) =
      Real.sin (α + θ) * Real.cos θ + Real.cos (α + θ) * Real.sin θ := by
    calc Real.sin (α + 2 * θ) = Real.sin ((α + θ) + θ) := by ring_nf
      _ = Real.sin (α + θ) * Real.cos θ + Real.cos (α + θ) * Real.sin θ := Real.sin_add _ _
  have h2 : Real.sin α = Real.sin (α + θ) * Real.cos θ - Real.cos (α + θ) * Real.sin θ := by
    calc Real.sin α = Real.sin ((α + θ) - θ) := by ring_nf
      _ = Real.sin (α + θ) * Real.cos θ - Real.cos (α + θ) * Real.sin θ := Real.sin_sub _ _
  linarith

private theorem cos_sub_pi_div_four_eq (θ : ℝ) :
    Real.cos (θ - Real.pi / 4) = (Real.sqrt 2)⁻¹ * (Real.cos θ + Real.sin θ) := by
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [hsq]

private theorem sin_sub_pi_div_four_eq (θ : ℝ) :
    Real.sin (θ - Real.pi / 4) = (Real.sqrt 2)⁻¹ * (Real.sin θ - Real.cos θ) := by
  rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [hsq]

private theorem cos_pi_div_four_sub_eq (θ : ℝ) :
    Real.cos (Real.pi / 4 - θ) = (Real.sqrt 2)⁻¹ * (Real.cos θ + Real.sin θ) := by
  have hneg : Real.pi / 4 - θ = -(θ - Real.pi / 4) := by ring
  rw [hneg, Real.cos_neg, cos_sub_pi_div_four_eq]

private theorem sin_pi_div_four_sub_eq (θ : ℝ) :
    Real.sin (Real.pi / 4 - θ) = (Real.sqrt 2)⁻¹ * (Real.cos θ - Real.sin θ) := by
  have hneg : Real.pi / 4 - θ = -(θ - Real.pi / 4) := by ring
  rw [hneg, Real.sin_neg, sin_sub_pi_div_four_eq]
  ring

private theorem inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, h2]

section AmplitudeAmplification

variable {ι : Type*}

/-- Measurement event where the second (flag) qubit is in basis state `|0⟩` (`false`). -/
def registerZeroSet (ι : Type*) [Fintype ι] : Finset (ι × Bool) :=
  univ.filter fun p ↦ p.2 = false

/-- Measurement event where the second (flag) qubit is in basis state `|1⟩` (`true`). -/
def registerOneSet (ι : Type*) [Fintype ι] : Finset (ι × Bool) :=
  univ.filter fun p ↦ p.2 = true

/-- Embed an ancilla state `|x⟩` into the `|0⟩` branch `|x, 0⟩`. -/
noncomputable def embedZero (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × Bool) :=
  WithLp.toLp 2 fun p ↦ if p.2 = false then x.ofLp p.1 else 0

/-- Embed an ancilla state `|x'⟩` into the `|1⟩` branch `|x', 1⟩`. -/
noncomputable def embedOne (x' : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × Bool) :=
  WithLp.toLp 2 fun p ↦ if p.2 = true then x'.ofLp p.1 else 0

/-- Initial state `U |0^t⟩ = cos θ |x, 0⟩ + sin θ |x', 1⟩` (`main.tex:192, 518`). -/
noncomputable def initState (x x' : EuclideanSpace ℂ ι) (θ : ℝ) :
    EuclideanSpace ℂ (ι × Bool) :=
  (Real.cos θ : ℂ) • embedZero x + (Real.sin θ : ℂ) • embedOne x'

/-- Householder reflection `2 |ψ⟩⟨ψ| - I` about a state `ψ` (`U R₀ U⁻¹` in `main.tex:523`). -/
noncomputable def stateReflection {κ : Type*} [Fintype κ]
    (ψ v : EuclideanSpace ℂ κ) : EuclideanSpace ℂ κ :=
  (2 * inner ℂ ψ v) • ψ - v

/-- Reflection `S₀` preserving `|x, 0⟩` and negating `|x, 1⟩` (`main.tex:520–521`). -/
noncomputable def standardRegisterReflection (v : EuclideanSpace ℂ (ι × Bool)) :
    EuclideanSpace ℂ (ι × Bool) :=
  WithLp.toLp 2 fun p ↦ if p.2 = false then v.ofLp p else -v.ofLp p

/-- One Grover / amplitude amplification operator `Q = U R₀ U⁻¹ S₀` (`main.tex:523`). -/
noncomputable def groverStep [Fintype ι] (ψ₀ v : EuclideanSpace ℂ (ι × Bool)) :
    EuclideanSpace ℂ (ι × Bool) :=
  stateReflection ψ₀ (standardRegisterReflection v)

/-- `k`-fold Grover iterate `|φ_k⟩ = (U R₀ U⁻¹ S₀)^k U|0^t⟩` (`eq:ae`, `main.tex:523`). -/
noncomputable def groverIterate [Fintype ι] (ψ₀ : EuclideanSpace ℂ (ι × Bool)) (k : ℕ)
    (v : EuclideanSpace ℂ (ι × Bool)) : EuclideanSpace ℂ (ι × Bool) :=
  (groverStep ψ₀)^[k] v

/-- Hadamard gate `I ⊗ H` applied to the second qubit (`main.tex:527–533, 628`). -/
noncomputable def hadamardSecond (v : EuclideanSpace ℂ (ι × Bool)) :
    EuclideanSpace ℂ (ι × Bool) :=
  WithLp.toLp 2 fun p ↦
    if p.2 = false then
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v.ofLp (p.1, false) + v.ofLp (p.1, true))
    else
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v.ofLp (p.1, false) - v.ofLp (p.1, true))

/-- Reflection `H₀ = I ⊗ X` fixing `|x, +⟩` and negating `|x, -⟩` (`main.tex:532`). -/
noncomputable def hadamardRegisterReflection (v : EuclideanSpace ℂ (ι × Bool)) :
    EuclideanSpace ℂ (ι × Bool) :=
  WithLp.toLp 2 fun p ↦ v.ofLp (p.1, !p.2)

/-- One Hadamard-basis Grover step `U R₀ U⁻¹ H₀` (`eq:hae`, `main.tex:530`). -/
noncomputable def hadamardGroverStep [Fintype ι] (ψ₀ v : EuclideanSpace ℂ (ι × Bool)) :
    EuclideanSpace ℂ (ι × Bool) :=
  stateReflection ψ₀ (hadamardRegisterReflection v)

/-- `k`-fold Hadamard-basis iterate `(U R₀ U⁻¹ H₀)^k v` (`eq:hae`, `main.tex:530`). -/
noncomputable def hadamardIterate [Fintype ι] (ψ₀ : EuclideanSpace ℂ (ι × Bool)) (k : ℕ)
    (v : EuclideanSpace ℂ (ι × Bool)) : EuclideanSpace ℂ (ι × Bool) :=
  (hadamardGroverStep ψ₀)^[k] v

/-- The 2D subspace diagonal state `|e₊⟩ = (|x, 0⟩ + |x', 1⟩) / √2`. -/
noncomputable def subspacePlus (x x' : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × Bool) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (embedZero x + embedOne x')

/-- The 2D subspace anti-diagonal state `|e₋⟩ = (|x, 0⟩ - |x', 1⟩) / √2`. -/
noncomputable def subspaceMinus (x x' : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × Bool) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (embedZero x - embedOne x')

/-- Reflection `2 |e₊⟩⟨e₊| - I` about the 2D subspace diagonal `|e₊⟩ = (|x,0⟩ + |x',1⟩)/√2`,
valid for arbitrary orthonormal `|x, 0⟩, |x', 1⟩` even when `x ≠ x'`. -/
noncomputable def subspaceHadamardReflection [Fintype ι] (x x' : EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ (ι × Bool)) : EuclideanSpace ℂ (ι × Bool) :=
  stateReflection (subspacePlus x x') v

/-- `k`-fold iterate using the 2D subspace Hadamard reflection. -/
noncomputable def subspaceHadamardIterate [Fintype ι] (x x' : EuclideanSpace ℂ ι)
    (ψ₀ : EuclideanSpace ℂ (ι × Bool)) (k : ℕ) (v : EuclideanSpace ℂ (ι × Bool)) :
    EuclideanSpace ℂ (ι × Bool) :=
  (fun w ↦ stateReflection ψ₀ (subspaceHadamardReflection x x' w))^[k] v

@[simp]
theorem embedZero_apply_false (x : EuclideanSpace ℂ ι) (a : ι) :
    (embedZero x).ofLp (a, false) = x.ofLp a := by
  simp [embedZero]

@[simp]
theorem embedZero_apply_true (x : EuclideanSpace ℂ ι) (a : ι) :
    (embedZero x).ofLp (a, true) = 0 := by
  simp [embedZero]

@[simp]
theorem embedOne_apply_false (x' : EuclideanSpace ℂ ι) (a : ι) :
    (embedOne x').ofLp (a, false) = 0 := by
  simp [embedOne]

@[simp]
theorem embedOne_apply_true (x' : EuclideanSpace ℂ ι) (a : ι) :
    (embedOne x').ofLp (a, true) = x'.ofLp a := by
  simp [embedOne]

@[simp]
theorem initState_apply_false (x x' : EuclideanSpace ℂ ι) (θ : ℝ) (a : ι) :
    (initState x x' θ).ofLp (a, false) = (Real.cos θ : ℂ) * x.ofLp a := by
  simp [initState]

@[simp]
theorem initState_apply_true (x x' : EuclideanSpace ℂ ι) (θ : ℝ) (a : ι) :
    (initState x x' θ).ofLp (a, true) = (Real.sin θ : ℂ) * x'.ofLp a := by
  simp [initState]

@[simp]
theorem standardRegisterReflection_embedZero (x : EuclideanSpace ℂ ι) :
    standardRegisterReflection (embedZero x) = embedZero x := by
  ext ⟨a, b⟩
  cases b <;> simp [standardRegisterReflection]

@[simp]
theorem standardRegisterReflection_embedOne (x' : EuclideanSpace ℂ ι) :
    standardRegisterReflection (embedOne x') = -embedOne x' := by
  ext ⟨a, b⟩
  cases b <;> simp [standardRegisterReflection]

theorem standardRegisterReflection_add (u v : EuclideanSpace ℂ (ι × Bool)) :
    standardRegisterReflection (u + v) =
      standardRegisterReflection u + standardRegisterReflection v := by
  ext ⟨a, b⟩
  cases b <;> simp [standardRegisterReflection]
  ring

theorem standardRegisterReflection_smul (c : ℂ) (v : EuclideanSpace ℂ (ι × Bool)) :
    standardRegisterReflection (c • v) = c • standardRegisterReflection v := by
  ext ⟨a, b⟩
  cases b <;> simp [standardRegisterReflection]

theorem inner_embedZero_embedZero [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    inner ℂ (embedZero x) (embedZero y) = inner ℂ x y := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type]

theorem inner_embedOne_embedOne [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    inner ℂ (embedOne x) (embedOne y) = inner ℂ x y := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type]

theorem inner_embedZero_embedOne [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    inner ℂ (embedZero x) (embedOne y) = 0 := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type]

theorem inner_embedOne_embedZero [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    inner ℂ (embedOne x) (embedZero y) = 0 := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type]

theorem norm_embedZero [Fintype ι] (x : EuclideanSpace ℂ ι) : ‖embedZero x‖ = ‖x‖ := by
  have h : ‖embedZero x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := @inner_self_eq_norm_sq ℂ _ _ _ _ (embedZero x)
    have h2 := @inner_self_eq_norm_sq ℂ _ _ _ _ x
    rw [inner_embedZero_embedZero] at h1
    exact_mod_cast h1.symm.trans h2
  nlinarith [norm_nonneg (embedZero x), norm_nonneg x]

theorem norm_embedOne [Fintype ι] (x' : EuclideanSpace ℂ ι) : ‖embedOne x'‖ = ‖x'‖ := by
  have h : ‖embedOne x'‖ ^ 2 = ‖x'‖ ^ 2 := by
    have h1 := @inner_self_eq_norm_sq ℂ _ _ _ _ (embedOne x')
    have h2 := @inner_self_eq_norm_sq ℂ _ _ _ _ x'
    rw [inner_embedOne_embedOne] at h1
    exact_mod_cast h1.symm.trans h2
  nlinarith [norm_nonneg (embedOne x'), norm_nonneg x']

/-- `initState x x' θ` is a unit vector whenever `x` and `x'` are unit vectors. -/
theorem norm_initState [Fintype ι] {x x' : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1)
    (θ : ℝ) : ‖initState x x' θ‖ = 1 := by
  have hsq : ‖initState x x' θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hsum :
        ∑ a : ι, ∑ b : Bool, ‖(initState x x' θ).ofLp (a, b)‖ ^ 2 =
          Real.cos θ ^ 2 * ‖x‖ ^ 2 + Real.sin θ ^ 2 * ‖x'‖ ^ 2 := by
      simp only [Fintype.sum_bool, initState_apply_true, initState_apply_false, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.sum_add_distrib,
        ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      ring
    rw [hsum, hx, hx', one_pow, mul_one, mul_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (initState x x' θ)]

/-- One Grover iteration advances the state angle by `2θ`:
`Q (cos α |x, 0⟩ + sin α |x', 1⟩) = cos (α + 2θ) |x, 0⟩ + sin (α + 2θ) |x', 1⟩`. -/
theorem groverStep_initState [Fintype ι] {x x' : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (θ α : ℝ) :
    groverStep (initState x x' θ) (initState x x' α) = initState x x' (α + 2 * θ) := by
  have hxInner : inner ℂ x x = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    simp
  have hx'Inner : inner ℂ x' x' = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hx']
    simp
  have hS : standardRegisterReflection (initState x x' α) =
      (Real.cos α : ℂ) • embedZero x - (Real.sin α : ℂ) • embedOne x' := by
    simp only [initState, standardRegisterReflection_add, standardRegisterReflection_smul,
      standardRegisterReflection_embedZero, standardRegisterReflection_embedOne, smul_neg,
      sub_eq_add_neg]
  have hInner : inner ℂ (initState x x' θ) (standardRegisterReflection (initState x x' α)) =
      (Real.cos (α + θ) : ℂ) := by
    rw [hS, initState, inner_add_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_embedZero_embedZero, inner_embedZero_embedOne, inner_embedOne_embedZero,
      inner_embedOne_embedOne, hxInner, hx'Inner]
    have hconj (r : ℝ) : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    rw [hconj, hconj]
    norm_cast
    rw [Real.cos_add]
    ring
  rw [groverStep, stateReflection, hInner, hS, initState, initState]
  have hcos : (2 * (Real.cos (α + θ) : ℂ) * (Real.cos θ : ℂ) - (Real.cos α : ℂ)) =
      (Real.cos (α + 2 * θ) : ℂ) := by
    exact_mod_cast cos_step_trig α θ
  have hsin : (2 * (Real.cos (α + θ) : ℂ) * (Real.sin θ : ℂ) + (Real.sin α : ℂ)) =
      (Real.sin (α + 2 * θ) : ℂ) := by
    exact_mod_cast sin_step_trig α θ
  calc
    (2 * (Real.cos (α + θ) : ℂ)) •
        ((Real.cos θ : ℂ) • embedZero x + (Real.sin θ : ℂ) • embedOne x') -
        ((Real.cos α : ℂ) • embedZero x - (Real.sin α : ℂ) • embedOne x')
      = (2 * (Real.cos (α + θ) : ℂ) * (Real.cos θ : ℂ) - (Real.cos α : ℂ)) • embedZero x +
        (2 * (Real.cos (α + θ) : ℂ) * (Real.sin θ : ℂ) + (Real.sin α : ℂ)) • embedOne x' := by
      simp only [smul_add, smul_smul, sub_smul, add_smul]
      abel
    _ = (Real.cos (α + 2 * θ) : ℂ) • embedZero x + (Real.sin (α + 2 * θ) : ℂ) • embedOne x' := by
      rw [hcos, hsin]

/-- **Equation (`eq:ae`, `main.tex:523`)**: `k` sequential Grover iterations prepare
`|φ_k⟩ = cos ((2k + 1) θ) |x, 0⟩ + sin ((2k + 1) θ) |x', 1⟩`. -/
theorem groverIterate_initState [Fintype ι] {x x' : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (θ : ℝ) (k : ℕ) :
    groverIterate (initState x x' θ) k (initState x x' θ) =
      initState x x' ((2 * (k : ℝ) + 1) * θ) := by
  induction k with
  | zero =>
    simp [groverIterate]
  | succ k ih =>
    rw [groverIterate, Function.iterate_succ_apply']
    change groverStep (initState x x' θ) (groverIterate (initState x x' θ) k (initState x x' θ)) = _
    rw [ih, groverStep_initState hx hx']
    congr 1
    push_cast
    ring

/-- Measuring `|φ_k⟩` on the second register in the standard basis yields outcome `0` with
probability `cos² ((2k + 1) θ)` (`main.tex:322–323, 523`). -/
theorem measureProb_groverIterate_zero [Fintype ι] {x x' : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (θ : ℝ) (k : ℕ) :
    measureProb (groverIterate (initState x x' θ) k (initState x x' θ)) (registerZeroSet ι) =
      Real.cos ((2 * (k : ℝ) + 1) * θ) ^ 2 := by
  rw [groverIterate_initState hx hx' θ k]
  unfold measureProb registerZeroSet
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, zero_add, initState_apply_false,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [← EuclideanSpace.norm_sq_eq, hx, one_pow, mul_one]

/-- Measuring `|φ_k⟩` on the second register in the standard basis yields outcome `1` with
probability `sin² ((2k + 1) θ)`. -/
theorem measureProb_groverIterate_one [Fintype ι] {x x' : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (θ : ℝ) (k : ℕ) :
    measureProb (groverIterate (initState x x' θ) k (initState x x' θ)) (registerOneSet ι) =
      Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 := by
  rw [groverIterate_initState hx hx' θ k]
  unfold measureProb registerOneSet
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, add_zero, initState_apply_true,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [← EuclideanSpace.norm_sq_eq, hx', one_pow, mul_one]

/-- Measuring `|φ_k⟩` in the Hadamard basis on the second qubit yields outcome `|+⟩` with
exact probability `(1 + sin (2 (2k + 1) θ) Re⟨x, x'⟩) / 2`. -/
theorem measureProb_hadamardSecond_groverIterate [Fintype ι] {x x' : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (θ : ℝ) (k : ℕ) :
    measureProb (hadamardSecond (groverIterate (initState x x' θ) k (initState x x' θ)))
        (registerZeroSet ι) =
      (1 + Real.sin (2 * ((2 * (k : ℝ) + 1) * θ)) * (inner ℂ x x').re) / 2 := by
  rw [groverIterate_initState hx hx' θ k]
  set α : ℝ := (2 * (k : ℝ) + 1) * θ
  unfold measureProb registerZeroSet
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, zero_add, hadamardSecond,
    initState_apply_false, initState_apply_true]
  have hnorm_sum :
      ∑ a : ι, ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((Real.cos α : ℂ) * x.ofLp a + (Real.sin α : ℂ) * x'.ofLp a)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖(Real.cos α : ℂ) • x + (Real.sin α : ℂ) • x'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  rw [hnorm_sum, @norm_add_sq ℂ, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, hx, hx', mul_one, mul_one, sq_abs, sq_abs]
  have hre : RCLike.re (inner ℂ ((Real.cos α : ℂ) • x) ((Real.sin α : ℂ) • x')) =
      Real.cos α * Real.sin α * (inner ℂ x x').re := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [hre]
  have hsin2 : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
  have hpyth : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  rw [hsin2]
  linear_combination hpyth / 2

/-- When the two ancilla states coincide (`x = x'`), measuring `|φ_k⟩` in the Hadamard basis gives
outcome `|+⟩` with probability `cos² ((2k + 1) θ - π / 4)`. This matches Algorithm 2 line 586
(`t = 0` when `|+⟩` is the majority outcome for `l ∈ [Nᵢ/6, 5Nᵢ/6]`). -/
theorem measureProb_hadamardSecond_groverIterate_same_ancilla [Fintype ι]
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (θ : ℝ) (k : ℕ) :
    measureProb (hadamardSecond (groverIterate (initState x x θ) k (initState x x θ)))
        (registerZeroSet ι) =
      Real.cos ((2 * (k : ℝ) + 1) * θ - Real.pi / 4) ^ 2 := by
  rw [measureProb_hadamardSecond_groverIterate hx hx θ k]
  have hxre : (inner ℂ x x).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    simp
  rw [hxre, mul_one]
  set α : ℝ := (2 * (k : ℝ) + 1) * θ
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_two_mul]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpyth : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  field_simp
  nlinarith

/-- Counterexample (`main.tex:628–630`): when `⟨x | x'⟩ = 0` (as in approximate counting where
`|x⟩` and `|x'⟩` are supported on disjoint sets), measuring only the second qubit of `|φ_k⟩` in the
Hadamard basis yields probability `1 / 2` identically, independent of `θ` and `k`. -/
theorem measureProb_hadamardSecond_groverIterate_orthogonal_ancilla [Fintype ι]
    {x x' : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1)
    (horth : inner ℂ x x' = 0) (θ : ℝ) (k : ℕ) :
    measureProb (hadamardSecond (groverIterate (initState x x' θ) k (initState x x' θ)))
        (registerZeroSet ι) = 1 / 2 := by
  rw [measureProb_hadamardSecond_groverIterate hx hx' θ k, horth]
  simp

theorem hadamardSecond_involutive (v : EuclideanSpace ℂ (ι × Bool)) :
    hadamardSecond (hadamardSecond v) = v := by
  ext ⟨a, b⟩
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ :=
    inv_sqrt_two_mul_self_complex
  cases b
  · simp only [hadamardSecond, ↓reduceIte, Bool.true_eq_false]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v.ofLp (a, false) + v.ofLp (a, true)) +
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v.ofLp (a, false) - v.ofLp (a, true)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (2 * v.ofLp (a, false)) := by ring
      _ = v.ofLp (a, false) := by rw [h2]; ring
  · simp only [hadamardSecond, ↓reduceIte, Bool.true_eq_false]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v.ofLp (a, false) + v.ofLp (a, true)) -
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v.ofLp (a, false) - v.ofLp (a, true)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (2 * v.ofLp (a, true)) := by ring
      _ = v.ofLp (a, true) := by rw [h2]; ring

theorem hadamardSecond_add (u v : EuclideanSpace ℂ (ι × Bool)) :
    hadamardSecond (u + v) = hadamardSecond u + hadamardSecond v := by
  ext ⟨a, b⟩
  cases b <;> simp [hadamardSecond] <;> ring

theorem hadamardSecond_sub (u v : EuclideanSpace ℂ (ι × Bool)) :
    hadamardSecond (u - v) = hadamardSecond u - hadamardSecond v := by
  ext ⟨a, b⟩
  cases b <;> simp [hadamardSecond] <;> ring

theorem hadamardSecond_smul (c : ℂ) (v : EuclideanSpace ℂ (ι × Bool)) :
    hadamardSecond (c • v) = c • hadamardSecond v := by
  ext ⟨a, b⟩
  cases b <;> simp [hadamardSecond] <;> ring

theorem inner_hadamardSecond [Fintype ι] (u v : EuclideanSpace ℂ (ι × Bool)) :
    inner ℂ (hadamardSecond u) (hadamardSecond v) = inner ℂ u v := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ :=
    inv_sqrt_two_mul_self_complex
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool, hadamardSecond,
    ↓reduceIte, Bool.true_eq_false]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hconj : (starRingEnd ℂ) ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  simp only [RCLike.inner_apply, map_mul, hconj, map_add, map_sub]
  calc
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v.ofLp (a, false) - v.ofLp (a, true)) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((starRingEnd ℂ) (u.ofLp (a, false)) - (starRingEnd ℂ) (u.ofLp (a, true)))) +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v.ofLp (a, false) + v.ofLp (a, true)) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((starRingEnd ℂ) (u.ofLp (a, false)) + (starRingEnd ℂ) (u.ofLp (a, true))))
      = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
          (2 * (v.ofLp (a, true) * (starRingEnd ℂ) (u.ofLp (a, true)) +
            v.ofLp (a, false) * (starRingEnd ℂ) (u.ofLp (a, false)))) := by ring
    _ = v.ofLp (a, true) * (starRingEnd ℂ) (u.ofLp (a, true)) +
        v.ofLp (a, false) * (starRingEnd ℂ) (u.ofLp (a, false)) := by rw [h2]; ring

theorem hadamardSecond_hadamardRegisterReflection (v : EuclideanSpace ℂ (ι × Bool)) :
    hadamardSecond (hadamardRegisterReflection v) =
      standardRegisterReflection (hadamardSecond v) := by
  ext ⟨a, b⟩
  cases b
  · simp only [hadamardSecond, hadamardRegisterReflection, standardRegisterReflection,
      ↓reduceIte, Bool.not_false, Bool.not_true]
    ring
  · simp only [hadamardSecond, hadamardRegisterReflection, standardRegisterReflection,
      Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true]
    ring

theorem hadamardSecond_hadamardGroverStep [Fintype ι]
    (ψ₀ v : EuclideanSpace ℂ (ι × Bool)) :
    hadamardSecond (hadamardGroverStep ψ₀ v) =
      groverStep (hadamardSecond ψ₀) (hadamardSecond v) := by
  unfold hadamardGroverStep groverStep stateReflection
  rw [hadamardSecond_sub, hadamardSecond_smul, ← inner_hadamardSecond ψ₀,
    hadamardSecond_hadamardRegisterReflection]

theorem hadamardSecond_hadamardIterate [Fintype ι]
    (ψ₀ v : EuclideanSpace ℂ (ι × Bool)) (k : ℕ) :
    hadamardSecond (hadamardIterate ψ₀ k v) =
      groverIterate (hadamardSecond ψ₀) k (hadamardSecond v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hadamardIterate, Function.iterate_succ_apply', groverIterate, Function.iterate_succ_apply']
    change hadamardSecond (hadamardGroverStep ψ₀ (hadamardIterate ψ₀ k v)) =
      groverStep (hadamardSecond ψ₀) (groverIterate (hadamardSecond ψ₀) k (hadamardSecond v))
    rw [hadamardSecond_hadamardGroverStep, ih]

/-- Applying `I ⊗ H` to `initState x x θ` yields `initState x x (π / 4 - θ)`. -/
theorem hadamardSecond_initState_same_ancilla (x : EuclideanSpace ℂ ι) (θ : ℝ) :
    hadamardSecond (initState x x θ) = initState x x (Real.pi / 4 - θ) := by
  ext ⟨a, b⟩
  have hcos : (Real.cos (Real.pi / 4 - θ) : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ)) := by
    exact_mod_cast cos_pi_div_four_sub_eq θ
  have hsin : (Real.sin (Real.pi / 4 - θ) : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ)) := by
    exact_mod_cast sin_pi_div_four_sub_eq θ
  cases b
  · simp only [hadamardSecond, ↓reduceIte, initState_apply_false, initState_apply_true, hcos]
    ring
  · simp only [hadamardSecond, Bool.true_eq_false, ↓reduceIte, initState_apply_false,
      initState_apply_true, hsin]
    ring

/-- **Repaired Equation (`eq:hae`, `main.tex:530`)**: when `x = x'`, measuring
`(U R₀ U⁻¹ H₀)^k U|0⟩` in the Hadamard basis (applying `I ⊗ H` before standard-basis measurement)
gives `cos ((2k + 1)(π/4 - θ)) |x, 0⟩ + sin ((2k + 1)(π/4 - θ)) |x, 1⟩`, so outcome `|+⟩` has
probability `cos² ((2k + 1)(θ - π/4))`. -/
theorem hadamardSecond_hadamardIterate_initState_same_ancilla [Fintype ι]
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (θ : ℝ) (k : ℕ) :
    hadamardSecond (hadamardIterate (initState x x θ) k (initState x x θ)) =
      initState x x ((2 * (k : ℝ) + 1) * (Real.pi / 4 - θ)) := by
  rw [hadamardSecond_hadamardIterate, hadamardSecond_initState_same_ancilla,
    groverIterate_initState hx hx]

/-- Measurement probability of outcome `0` after `I ⊗ H` on `(U R₀ U⁻¹ H₀)^k U|0⟩` equals
`cos² ((2k + 1)(θ - π/4))` (`main.tex:530, 637`). -/
theorem measureProb_hadamardIterate_same_ancilla [Fintype ι]
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (θ : ℝ) (k : ℕ) :
    measureProb (hadamardSecond (hadamardIterate (initState x x θ) k (initState x x θ)))
        (registerZeroSet ι) =
      Real.cos ((2 * (k : ℝ) + 1) * (θ - Real.pi / 4)) ^ 2 := by
  rw [hadamardSecond_hadamardIterate, hadamardSecond_initState_same_ancilla,
    measureProb_groverIterate_zero hx hx]
  have hneg : (2 * (k : ℝ) + 1) * (Real.pi / 4 - θ) = -((2 * (k : ℝ) + 1) * (θ - Real.pi / 4)) :=
    by ring
  rw [hneg, Real.cos_neg]

/-- Counterexample (`eq:hae`, `main.tex:530`): at `k = 0` and `θ = 0`, the literal LHS
`(U R₀ U⁻¹ H₀)^0 U|0⟩ = |x, 0⟩` does not equal the literal RHS
`cos(-π/4)|x, 0⟩ + sin(-π/4)|x, 1⟩` without applying the Hadamard basis change `I ⊗ H`. -/
theorem eq_hae_literal_k0_ne_counterexample :
    hadamardIterate (initState (ket (0 : Fin 1)) (ket 0) 0) 0
        (initState (ket (0 : Fin 1)) (ket 0) 0) ≠
      initState (ket (0 : Fin 1)) (ket 0) (0 - Real.pi / 4) := by
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 1 × Bool) ↦ (v.ofLp (0, false)).re) h
  simp only [hadamardIterate, Function.iterate_zero, id_eq, initState_apply_false, ket_apply,
    ↓reduceIte, mul_one, zero_sub, Real.cos_zero, Real.cos_neg, Real.cos_pi_div_four,
    Complex.ofReal_re] at h0
  have hlt : Real.sqrt 2 / 2 < 1 := by
    have hsq : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  linarith

/-- For arbitrary unit ancillas `x, x'`, the 2D subspace Hadamard iterate rotates by
`(2k + 1)(π/4 - θ)` in the `{|e₊⟩, |e₋⟩}` basis, so the squared overlap with `|e₊⟩` equals
`cos² ((2k + 1)(θ - π/4))`. -/
theorem subspaceHadamardIterate_initState [Fintype ι] {x x' : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (θ : ℝ) (k : ℕ) :
    subspaceHadamardIterate x x' (initState x x' θ) k (initState x x' θ) =
      (Real.cos ((2 * (k : ℝ) + 1) * (Real.pi / 4 - θ)) : ℂ) • subspacePlus x x' +
      (Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 4 - θ)) : ℂ) • subspaceMinus x x' := by
  have hxInner : inner ℂ x x = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have hx'Inner : inner ℂ x' x' = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hx']; simp
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ :=
    inv_sqrt_two_mul_self_complex
  have hconj (r : ℝ) : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have hconjInv : (starRingEnd ℂ) ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  have hpp : inner ℂ (subspacePlus x x') (subspacePlus x x') = 1 := by
    unfold subspacePlus
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_embedZero_embedZero, inner_embedZero_embedOne, inner_embedOne_embedZero,
      inner_embedOne_embedOne, hxInner, hx'Inner, hconjInv]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + 0 + (0 + 1)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * 2 := by ring
      _ = 1 := by rw [h2]; ring
  have hpm : inner ℂ (subspacePlus x x') (subspaceMinus x x') = 0 := by
    unfold subspacePlus subspaceMinus
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      inner_embedZero_embedZero, inner_embedZero_embedOne, inner_embedOne_embedZero,
      inner_embedOne_embedOne, hxInner, hx'Inner, hconjInv]
    ring
  have hmp : inner ℂ (subspaceMinus x x') (subspacePlus x x') = 0 := by
    rw [← inner_conj_symm, hpm, map_zero]
  have hmm : inner ℂ (subspaceMinus x x') (subspaceMinus x x') = 1 := by
    unfold subspaceMinus
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_embedZero_embedZero, inner_embedZero_embedOne, inner_embedOne_embedZero,
      inner_embedOne_embedOne, hxInner, hx'Inner, hconjInv]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - 0 - (0 - 1)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * 2 := by ring
      _ = 1 := by rw [h2]; ring
  have hinit : initState x x' θ =
      (Real.cos (Real.pi / 4 - θ) : ℂ) • subspacePlus x x' +
      (Real.sin (Real.pi / 4 - θ) : ℂ) • subspaceMinus x x' := by
    have hcosC : (Real.cos (Real.pi / 4 - θ) : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ)) := by
      exact_mod_cast cos_pi_div_four_sub_eq θ
    have hsinC : (Real.sin (Real.pi / 4 - θ) : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ)) := by
      exact_mod_cast sin_pi_div_four_sub_eq θ
    ext ⟨a, b⟩
    cases b
    · simp only [initState_apply_false, subspacePlus, subspaceMinus, WithLp.ofLp_add,
        WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        embedZero_apply_false, embedOne_apply_false, add_zero, sub_zero, hcosC, hsinC]
      calc
        (Real.cos θ : ℂ) * x.ofLp a
          = (2 : ℂ)⁻¹ * (2 * (Real.cos θ : ℂ) * x.ofLp a) := by ring
        _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (2 * (Real.cos θ : ℂ) * x.ofLp a) := by rw [h2]
        _ = _ := by ring
    · simp only [initState_apply_true, subspacePlus, subspaceMinus, WithLp.ofLp_add,
        WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        embedZero_apply_true, embedOne_apply_true, zero_add, zero_sub, hcosC, hsinC]
      calc
        (Real.sin θ : ℂ) * x'.ofLp a
          = (2 : ℂ)⁻¹ * (2 * (Real.sin θ : ℂ) * x'.ofLp a) := by ring
        _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (2 * (Real.sin θ : ℂ) * x'.ofLp a) := by rw [h2]
        _ = _ := by ring
  set θ' : ℝ := Real.pi / 4 - θ
  have hstep (α : ℝ) :
      stateReflection (initState x x' θ) (subspaceHadamardReflection x x'
        ((Real.cos α : ℂ) • subspacePlus x x' + (Real.sin α : ℂ) • subspaceMinus x x')) =
        (Real.cos (α + 2 * θ') : ℂ) • subspacePlus x x' +
        (Real.sin (α + 2 * θ') : ℂ) • subspaceMinus x x' := by
    have hH : subspaceHadamardReflection x x'
        ((Real.cos α : ℂ) • subspacePlus x x' + (Real.sin α : ℂ) • subspaceMinus x x') =
        (Real.cos α : ℂ) • subspacePlus x x' - (Real.sin α : ℂ) • subspaceMinus x x' := by
      unfold subspaceHadamardReflection stateReflection
      rw [inner_add_right, inner_smul_right, inner_smul_right, hpp, hpm]
      simp only [mul_one, mul_zero, add_zero]
      rw [two_mul, add_smul]
      abel
    rw [hH, hinit, stateReflection]
    have hIn : inner ℂ
        ((Real.cos θ' : ℂ) • subspacePlus x x' + (Real.sin θ' : ℂ) • subspaceMinus x x')
        ((Real.cos α : ℂ) • subspacePlus x x' - (Real.sin α : ℂ) • subspaceMinus x x') =
        (Real.cos (α + θ') : ℂ) := by
      rw [inner_add_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hpp, hpm, hmp, hmm, hconj, hconj]
      norm_cast
      rw [Real.cos_add]
      ring
    rw [hIn]
    have hcos : (2 * (Real.cos (α + θ') : ℂ) * (Real.cos θ' : ℂ) - (Real.cos α : ℂ)) =
        (Real.cos (α + 2 * θ') : ℂ) := by
      exact_mod_cast cos_step_trig α θ'
    have hsin : (2 * (Real.cos (α + θ') : ℂ) * (Real.sin θ' : ℂ) + (Real.sin α : ℂ)) =
        (Real.sin (α + 2 * θ') : ℂ) := by
      exact_mod_cast sin_step_trig α θ'
    calc
      (2 * (Real.cos (α + θ') : ℂ)) •
          ((Real.cos θ' : ℂ) • subspacePlus x x' + (Real.sin θ' : ℂ) • subspaceMinus x x') -
          ((Real.cos α : ℂ) • subspacePlus x x' - (Real.sin α : ℂ) • subspaceMinus x x')
        = (2 * (Real.cos (α + θ') : ℂ) * (Real.cos θ' : ℂ) - (Real.cos α : ℂ)) •
            subspacePlus x x' +
          (2 * (Real.cos (α + θ') : ℂ) * (Real.sin θ' : ℂ) + (Real.sin α : ℂ)) •
            subspaceMinus x x' := by
        simp only [smul_add, smul_smul, sub_smul, add_smul]
        abel
      _ = (Real.cos (α + 2 * θ') : ℂ) • subspacePlus x x' +
          (Real.sin (α + 2 * θ') : ℂ) • subspaceMinus x x' := by
        rw [hcos, hsin]
  induction k with
  | zero =>
    simpa [subspaceHadamardIterate, θ'] using hinit
  | succ k ih =>
    rw [subspaceHadamardIterate, Function.iterate_succ_apply']
    change stateReflection (initState x x' θ) (subspaceHadamardReflection x x'
      (subspaceHadamardIterate x x' (initState x x' θ) k (initState x x' θ))) = _
    rw [ih, hstep]
    have harg : (2 * (k : ℝ) + 1) * θ' + 2 * θ' = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ' := by
      push_cast
      ring
    rw [harg]

end AmplitudeAmplification

section DepolarizingNoise

/-- 2D state vector `(cos φ, sin φ)` in the Grover subspace `span {|x, 0⟩, |x', 1⟩}`. -/
noncomputable def groverSubspaceVec (φ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | 0 => (Real.cos φ : ℂ)
    | 1 => (Real.sin φ : ℂ)

/-- 2D Grover rotation unitary `R(2θ) = [[cos(2θ), -sin(2θ)], [sin(2θ), cos(2θ)]]`. -/
noncomputable def groverRotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (Real.cos (2 * θ) : ℂ)
    | 0, 1 => -(Real.sin (2 * θ) : ℂ)
    | 1, 0 => (Real.sin (2 * θ) : ℂ)
    | 1, 1 => (Real.cos (2 * θ) : ℂ)

/-- Single-step 2D depolarizing noise channel with per-oracle-call decay rate `γ ≥ 0`:
`ℰ_γ(ρ) = e^{-γ} ρ + ((1 - e^{-γ}) / 2) I₂` (`main.tex:408–413`, Tanaka et al. 2020). -/
noncomputable def depolarizingChannel (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Real.exp (-γ) • ρ + ((1 - Real.exp (-γ)) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- One noisy Grover oracle step: apply `R(2θ)` followed by `depolarizingChannel γ`. -/
noncomputable def noisyGroverStep (γ θ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  depolarizingChannel γ (groverRotationMatrix θ * ρ * (groverRotationMatrix θ)ᴴ)

/-- Density matrix after `k` noisy sequential Grover oracle calls starting from `|φ₀⟩⟨φ₀|`. -/
noncomputable def noisyGroverState (γ θ : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (noisyGroverStep γ θ)^[k] (pureState (groverSubspaceVec θ))

theorem norm_groverSubspaceVec (φ : ℝ) : ‖groverSubspaceVec φ‖ = 1 := by
  have hsq : ‖groverSubspaceVec φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [groverSubspaceVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq φ
  nlinarith [norm_nonneg (groverSubspaceVec φ)]

theorem groverRotationMatrix_mem_unitaryGroup (θ : ℝ) :
    groverRotationMatrix θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  have hpyth : (Real.cos (2 * θ) : ℂ) * (Real.cos (2 * θ) : ℂ) +
      (Real.sin (2 * θ) : ℂ) * (Real.sin (2 * θ) : ℂ) = 1 := by
    norm_cast
    simpa [sq] using Real.cos_sq_add_sin_sq (2 * θ)
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      groverRotationMatrix, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ne_eq, Fin.zero_eta,
      Fin.mk_one, Fin.reduceEq, not_false_eq_true, star_neg, hstar]
  · linear_combination hpyth
  · ring
  · ring
  · linear_combination hpyth

theorem groverRotationMatrix_mul_conj_one (θ : ℝ) :
    groverRotationMatrix θ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (groverRotationMatrix θ)ᴴ = 1 := by
  rw [Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp (groverRotationMatrix_mem_unitaryGroup θ)

theorem groverRotationMatrix_conj_pureState (θ φ : ℝ) :
    groverRotationMatrix θ * pureState (groverSubspaceVec φ) * (groverRotationMatrix θ)ᴴ =
      pureState (groverSubspaceVec (φ + 2 * θ)) := by
  ext i j
  have hcos : (Real.cos (2 * θ) : ℂ) * (Real.cos φ : ℂ) -
      (Real.sin (2 * θ) : ℂ) * (Real.sin φ : ℂ) = (Real.cos (φ + 2 * θ) : ℂ) := by
    norm_cast
    rw [Real.cos_add]
    ring
  have hsin : (Real.sin (2 * θ) : ℂ) * (Real.cos φ : ℂ) +
      (Real.cos (2 * θ) : ℂ) * (Real.sin φ : ℂ) = (Real.sin (φ + 2 * θ) : ℂ) := by
    norm_cast
    rw [Real.sin_add]
    ring
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply, groverSubspaceVec,
      groverRotationMatrix, Fin.sum_univ_two, Matrix.of_apply, star_neg, hstar] <;>
    (try rw [← hcos]) <;> (try rw [← hsin]) <;> ring

private theorem posSemidef_real_smul {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef) : (c • M).PosSemidef := by
  have heq : c • M = ((Real.sqrt c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M *
      ((Real.sqrt c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hc
    rw [hsq]
    ext i j
    simp [Complex.real_smul]
  rw [heq]
  exact hM.mul_mul_conjTranspose_same _

/-- The depolarizing channel preserves `Cslib.Quantum.IsDensityMatrix` for `γ ≥ 0`. -/
theorem isDensityMatrix_depolarizingChannel {γ : ℝ} (hγ : 0 ≤ γ)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolarizingChannel γ ρ) := by
  have hexp0 : 0 ≤ Real.exp (-γ) := le_of_lt (Real.exp_pos _)
  have hexp1 : Real.exp (-γ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hmix0 : 0 ≤ (1 - Real.exp (-γ)) / 2 := by linarith
  refine ⟨?_, ?_⟩
  · unfold depolarizingChannel
    exact (posSemidef_real_smul hexp0 hρ.posSemidef).add
      (posSemidef_real_smul hmix0 Matrix.PosSemidef.one)
  · unfold depolarizingChannel
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.trace_eq_one,
      Matrix.trace_one, Fintype.card_fin]
    simp only [Complex.real_smul, mul_one, Nat.cast_ofNat]
    push_cast
    ring

/-- Closed form for the noisy Grover density matrix after `k` sequential oracle calls:
`ρ_k = e^{-γ k} |φ_k⟩⟨φ_k| + ((1 - e^{-γ k}) / 2) I₂`. -/
theorem noisyGroverState_eq (γ θ : ℝ) (k : ℕ) :
    noisyGroverState γ θ k =
      Real.exp (-(γ * (k : ℝ))) • pureState (groverSubspaceVec ((2 * (k : ℝ) + 1) * θ)) +
      ((1 - Real.exp (-(γ * (k : ℝ)))) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction k with
  | zero =>
    simp [noisyGroverState]
  | succ k ih =>
    rw [noisyGroverState, Function.iterate_succ_apply']
    change noisyGroverStep γ θ (noisyGroverState γ θ k) = _
    rw [ih, noisyGroverStep]
    have hconj :
        groverRotationMatrix θ *
            (Real.exp (-(γ * (k : ℝ))) •
                pureState (groverSubspaceVec ((2 * (k : ℝ) + 1) * θ)) +
              ((1 - Real.exp (-(γ * (k : ℝ)))) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (groverRotationMatrix θ)ᴴ =
          Real.exp (-(γ * (k : ℝ))) •
              pureState (groverSubspaceVec ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ)) +
            ((1 - Real.exp (-(γ * (k : ℝ)))) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, groverRotationMatrix_conj_pureState,
        groverRotationMatrix_mul_conj_one]
      congr 2
      congr 2
      push_cast
      ring
    rw [hconj, depolarizingChannel]
    have hexp_mul :
        Real.exp (-γ) * Real.exp (-(γ * (k : ℝ))) = Real.exp (-(γ * ((k + 1 : ℕ) : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hcoeff :
        Real.exp (-γ) * ((1 - Real.exp (-(γ * (k : ℝ)))) / 2) + (1 - Real.exp (-γ)) / 2 =
          (1 - Real.exp (-(γ * ((k + 1 : ℕ) : ℝ)))) / 2 := by
      linear_combination -hexp_mul / 2
    rw [smul_add, smul_smul, smul_smul, hexp_mul, add_assoc, ← add_smul, hcoeff]

/-- `noisyGroverState γ θ k` is a valid density matrix for every `γ ≥ 0` and `k : ℕ`. -/
theorem noisyGroverState_isDensityMatrix {γ : ℝ} (hγ : 0 ≤ γ) (θ : ℝ) (k : ℕ) :
    IsDensityMatrix (noisyGroverState γ θ k) := by
  induction k with
  | zero =>
    simpa [noisyGroverState] using isDensityMatrix_pureState (norm_groverSubspaceVec θ)
  | succ k ih =>
    rw [noisyGroverState, Function.iterate_succ_apply']
    change IsDensityMatrix (noisyGroverStep γ θ (noisyGroverState γ θ k))
    exact isDensityMatrix_depolarizingChannel hγ
      (ih.conj_unitary (groverRotationMatrix_mem_unitaryGroup θ))

/-- **Proposition 2.4 (`prop:prob_under_noise`, `eq:depoldef`, `main.tex:408–413`)**:
under depolarizing noise rate `γ ≥ 0` per oracle call, measuring the `|1⟩` branch after `k`
sequential calls yields a Bernoulli outcome with probability
`p = 1/2 - (1/2) e^{-γ k} cos(2 (2k + 1) θ)`. -/
theorem depolarizing_prob_outcome_one (γ θ : ℝ) (k : ℕ) :
    (noisyGroverState γ θ k 1 1).re =
      1 / 2 - 1 / 2 * Real.exp (-(γ * (k : ℝ))) * Real.cos (2 * ((2 * (k : ℝ) + 1) * θ)) := by
  rw [noisyGroverState_eq]
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [Matrix.add_apply, Matrix.smul_apply, pureState_apply, groverSubspaceVec,
    Matrix.one_apply_eq, Complex.real_smul, Fin.isValue, hstar, mul_one, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcos2 : Real.cos (2 * ((2 * (k : ℝ) + 1) * θ)) =
      1 - 2 * Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 := by
    have h1 := Real.cos_two_mul' ((2 * (k : ℝ) + 1) * θ)
    have h2 := Real.cos_sq_add_sin_sq ((2 * (k : ℝ) + 1) * θ)
    linarith
  rw [hcos2]
  ring

/-- Companion outcome-`0` probability under depolarizing noise rate `γ ≥ 0`:
`p₀ = 1/2 + (1/2) e^{-γ k} cos(2 (2k + 1) θ)`, matching `cos²((2k+1)θ)` at `γ = 0`. -/
theorem depolarizing_prob_outcome_zero (γ θ : ℝ) (k : ℕ) :
    (noisyGroverState γ θ k 0 0).re =
      1 / 2 + 1 / 2 * Real.exp (-(γ * (k : ℝ))) * Real.cos (2 * ((2 * (k : ℝ) + 1) * θ)) := by
  rw [noisyGroverState_eq]
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [Matrix.add_apply, Matrix.smul_apply, pureState_apply, groverSubspaceVec,
    Matrix.one_apply_eq, Complex.real_smul, Fin.isValue, hstar, mul_one, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcos2 : Real.cos (2 * ((2 * (k : ℝ) + 1) * θ)) =
      2 * Real.cos ((2 * (k : ℝ) + 1) * θ) ^ 2 - 1 := Real.cos_two_mul _
  rw [hcos2]
  ring

end DepolarizingNoise

end Papers.arxiv_2012_03348
