module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhe Huang, Boris Kramer, "Balanced
   Reduced-Order Models for Iterative Nonlinear Control of Large-Scale Systems",
   arXiv:2012.02305 (v1), https://arxiv.org/abs/2012.02305, DOI:
   https://doi.org/10.1109/LCSYS.2020.3042835. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02305.QuadraticILQRErratum
public import Papers.arxiv_2012_02305.ModelReduction
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.WithLp

/-!
# Burgers Equation FEM Semi-Discretization, Petrov–Galerkin ROM, and Jacobians

Formalizes Section IV of Huang and Kramer (`arXiv:2012.02305v1`), covering:

1. **1D periodic Burgers PDE setup**: spatial initial condition $z_0(\xi)$ and equidistant
   distributed actuator indicator fields $\chi_{[(k-1)/m, k/m]}$ on $[0, 1]$.
2. **Semi-discrete P1 FEM mass inversion (`eq:BurgersODE`)**: invertibility of `Matrix.gramMass`,
   exact equivalence between weak-form mass ODE and `burgersOdeRhs`, and Hurwitz stability of
   $A = M^{-1}(-\varepsilon K)$.
3. **Petrov–Galerkin ROM (`eq:BurgersROM`)**: reduced operators `romA`, `romB`, `romC`, `romG`,
   `romInitState`, projection identities (`petrovGalerkin_burgersOdeRhs`, `romOutput_eq`,
   `romStateCost_eq`), and BT / LQG-BT integration via `btTruncLeftProj` / `btTruncRightProj`.
4. **Explicit Jacobians & Section IV discretization**: `jacX_burgersOdeRhs`, `jacU_burgersOdeRhs`,
   `jacX_burgersOdeRhs_zero`, Section IV parameters, and `backwardEulerResidual`.
5. **Concrete `Fin 2` witnesses**: non-vacuous FEM and `r = 1` Petrov–Galerkin / BT ROM witnesses.

All proofs use standard Lean axioms only.

## Source correspondence

Corresponds to `Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex`
(`arXiv:2012.02305v1`), Section IV (`\label{sec:Numerics}`, `\eqref{eq:BurgersODE}`,
`\eqref{eq:BurgersROM}`, lines 294–412).
-/

public section
noncomputable section

namespace Papers.arxiv_2012_02305

open scoped Matrix

/-! ### 1. 1D Periodic Burgers Initial Condition and Distributed Actuators -/

section PDESetup

/-- Spatial initial condition $z_0(\xi) = \frac{1}{2}\sin^2(2\pi\xi)$ on $[0, 1/2]$ and $0$
elsewhere (Section IV.A). -/
def burgersInitialCond (ξ : ℝ) : ℝ :=
  if ξ ∈ Set.Icc (0 : ℝ) (1 / 2) then (1 / 2 : ℝ) * (Real.sin (2 * Real.pi * ξ)) ^ 2 else 0

theorem burgersInitialCond_def :
    burgersInitialCond = fun ξ ↦
      if ξ ∈ Set.Icc (0 : ℝ) (1 / 2) then (1 / 2 : ℝ) * (Real.sin (2 * Real.pi * ξ)) ^ 2
      else 0 := by rfl

@[simp, grind =]
theorem burgersInitialCond_apply (ξ : ℝ) :
    burgersInitialCond ξ =
      if ξ ∈ Set.Icc (0 : ℝ) (1 / 2) then (1 / 2 : ℝ) * (Real.sin (2 * Real.pi * ξ)) ^ 2
      else 0 := by rfl

theorem burgersInitialCond_nonneg (ξ : ℝ) : 0 ≤ burgersInitialCond ξ := by
  rw [burgersInitialCond_apply]
  split_ifs
  · positivity
  · exact le_rfl

theorem burgersInitialCond_le_half (ξ : ℝ) : burgersInitialCond ξ ≤ 1 / 2 := by
  rw [burgersInitialCond_apply]
  split_ifs
  · linarith [Real.sin_sq_le_one (2 * Real.pi * ξ)]
  · norm_num

theorem burgersInitialCond_zero : burgersInitialCond 0 = 0 := by
  simp [burgersInitialCond_apply]

theorem burgersInitialCond_half : burgersInitialCond (1 / 2) = 0 := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  rw [burgersInitialCond_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
  rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
  norm_num

theorem burgersInitialCond_one : burgersInitialCond 1 = 0 := by
  have hnot : (1 : ℝ) ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2]
  rw [burgersInitialCond_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]

/-- Periodic boundary compatibility of `burgersInitialCond` at `ξ = 0` and `ξ = 1`. -/
theorem burgersInitialCond_periodic_boundary :
    burgersInitialCond 0 = burgersInitialCond 1 ∧ burgersInitialCond 0 = 0 :=
  ⟨burgersInitialCond_zero.trans burgersInitialCond_one.symm, burgersInitialCond_zero⟩

/-- Characteristic actuator indicator $\chi_{[k/m, (k+1)/m]}$ for the `(k + 1)`-th distributed
control on `[0, 1]` (Section IV.A). -/
def burgersActuatorField (m : ℕ) (k : Fin m) : ℝ → ℝ :=
  Set.indicator (Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m)) 1

theorem burgersActuatorField_def (m : ℕ) (k : Fin m) :
    burgersActuatorField m k =
      Set.indicator (Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m)) 1 := by rfl

@[simp, grind =]
theorem burgersActuatorField_apply (m : ℕ) (k : Fin m) (ξ : ℝ) :
    burgersActuatorField m k ξ =
      if ξ ∈ Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m) then 1 else 0 := by
  rw [burgersActuatorField_def, Set.indicator_apply, Pi.one_apply]

theorem burgersActuatorField_nonneg (m : ℕ) (k : Fin m) (ξ : ℝ) :
    0 ≤ burgersActuatorField m k ξ := by
  rw [burgersActuatorField_apply]; split_ifs <;> norm_num

theorem burgersActuatorField_le_one (m : ℕ) (k : Fin m) (ξ : ℝ) :
    burgersActuatorField m k ξ ≤ 1 := by
  rw [burgersActuatorField_apply]; split_ifs <;> norm_num

theorem support_burgersActuatorField (m : ℕ) (k : Fin m) :
    Function.support (burgersActuatorField m k) =
      Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m) := by
  rw [burgersActuatorField_def, Set.support_indicator]
  ext ξ; simp

theorem burgersActuatorField_eq_one_iff (m : ℕ) (k : Fin m) (ξ : ℝ) :
    burgersActuatorField m k ξ = 1 ↔ ξ ∈ Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m) := by
  rw [burgersActuatorField_apply]; split_ifs with h <;> simp [h]

/-- The `m` closed actuator subintervals partition-cover `[0, 1]` whenever `m > 0`. -/
theorem iUnion_actuator_Icc {m : ℕ} (hm : 0 < m) :
    (⋃ k : Fin m, Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m)) = Set.Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  ext ξ
  simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨k, hlo, hhi⟩
    have hk_hi : ((k : ℝ) + 1) / m ≤ 1 := by
      rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt k.isLt
    exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hlo, le_trans hhi hk_hi⟩
  · rintro ⟨h0, h1⟩
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · refine ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩,
        div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le m 1) hm_pos.le, ?_⟩
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast Nat.sub_add_cancel hm
      rw [hm1, div_self hm_pos.ne']
    · have hmul_nonneg : 0 ≤ ξ * m := mul_nonneg h0 hm_pos.le
      have hmul_lt : ξ * m < m := by nlinarith
      have hj_lt : Nat.floor (ξ * m) < m := by
        exact_mod_cast lt_of_le_of_lt (Nat.floor_le hmul_nonneg) hmul_lt
      exact ⟨⟨Nat.floor (ξ * m), hj_lt⟩, (div_le_iff₀ hm_pos).mpr (Nat.floor_le hmul_nonneg),
        (le_div_iff₀ hm_pos).mpr (Nat.lt_floor_add_one (ξ * m)).le⟩

/-- Open interiors of distinct distributed actuator subintervals are pairwise disjoint. -/
theorem pairwise_disjoint_actuator_Ioo (m : ℕ) :
    Pairwise fun j k : Fin m ↦
      Disjoint (Set.Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m))
        (Set.Ioo ((k : ℝ) / m) (((k : ℝ) + 1) / m)) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro ξ hξj hξk
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · have : ((j : ℝ) + 1) / m ≤ (k : ℝ) / m := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hξj.2, hξk.1]
  · have : ((k : ℝ) + 1) / m ≤ (j : ℝ) / m := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hξj.1, hξk.2]

/-- On the open interior of the `j`-th actuator interval, the actuator fields sum to `1`. -/
theorem sum_burgersActuatorField_eq_one_of_mem_Ioo {m : ℕ} {j : Fin m} {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m)) :
    ∑ k : Fin m, burgersActuatorField m k ξ = 1 := by
  rw [Finset.sum_eq_single j]
  · exact (burgersActuatorField_eq_one_iff m j ξ).mpr ⟨hξ.1.le, hξ.2.le⟩
  · intro k _ hkj
    rw [burgersActuatorField_apply, ite_eq_right_iff]
    rintro ⟨hlo, hhi⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
    · have : ((k : ℝ) + 1) / m ≤ (j : ℝ) / m := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hξ.1]
    · have : ((j : ℝ) + 1) / m ≤ (k : ℝ) / m := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hξ.2]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

end PDESetup

/-! ### 2. Semi-Discrete FEM Mass Inversion and Diffusion Stability (`eq:BurgersODE`) -/

section SemiDiscreteFEM

/-- Right-hand side of the mass-inverted quadratic-in-state Burgers ODE (`\eqref{eq:BurgersODE}`):
$\dot{x} = A x + G(x \otimes x) + B u$. -/
def burgersOdeRhs {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  A *ᵥ x + G *ᵥ Matrix.vecKron x x + B *ᵥ u

theorem burgersOdeRhs_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    burgersOdeRhs A G B = fun x u ↦ A *ᵥ x + G *ᵥ Matrix.vecKron x x + B *ᵥ u := by rfl

@[simp, grind =]
theorem burgersOdeRhs_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    burgersOdeRhs A G B x u = A *ᵥ x + G *ᵥ Matrix.vecKron x x + B *ᵥ u := by rfl

/-- Decomposition of `burgersOdeRhs` as linear drift `A *ᵥ x` plus `quadDynamics G B x u`. -/
theorem burgersOdeRhs_eq_add_quadDynamics {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    burgersOdeRhs A G B x u = A *ᵥ x + quadDynamics G B x u := by
  rw [burgersOdeRhs_apply, quadDynamics_def, add_assoc]

/-- Evaluating `burgersOdeRhs` at equilibrium state `x = 0` leaves `B *ᵥ u`. -/
theorem burgersOdeRhs_zero_left {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin m → ℝ) :
    burgersOdeRhs A G B 0 u = B *ᵥ u := by
  rw [burgersOdeRhs_eq_add_quadDynamics, Matrix.mulVec_zero, zero_add, quadDynamics_zero_left]

/-- Invertibility of `Matrix.gramMass ι Φ` for linearly independent `Φ` and injective `ι`. -/
theorem isUnit_gramMass {V H : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {ι : V →ₗ[ℝ] H} {Φ : Fin n → V}
    (hli : LinearIndependent ℝ Φ) (hinj : Function.Injective ι) :
    IsUnit (Matrix.gramMass ι Φ) :=
  (Matrix.posDef_gramMass hli fun _ _ h ↦ Subtype.ext (hinj (by simpa using h))).isUnit

/-- Equivalence between weak-form mass ODE
$M \dot{x} = -\varepsilon K x + N_{\mathrm{conv}}(x \otimes x) + B_{\mathrm{fem}} u$ and the
mass-inverted ODE $\dot{x} = A x + G(x \otimes x) + B u$. -/
theorem mass_ode_iff_burgersOdeRhs {n m : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) (ε : ℝ) (N_conv : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B_fem : Matrix (Fin n) (Fin m) ℝ) (x x' : Fin n → ℝ) (u : Fin m → ℝ) :
    M *ᵥ x' = (-ε) • (K *ᵥ x) + N_conv *ᵥ Matrix.vecKron x x + B_fem *ᵥ u ↔
      x' = burgersOdeRhs (M⁻¹ * ((-ε) • K)) (M⁻¹ * N_conv) (M⁻¹ * B_fem) x u := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  rw [burgersOdeRhs_apply]
  constructor
  · intro h
    calc
      x' = (M⁻¹ * M) *ᵥ x' := by rw [hL, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ x') := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ ((-ε) • (K *ᵥ x) + N_conv *ᵥ Matrix.vecKron x x + B_fem *ᵥ u) := by rw [h]
      _ = (M⁻¹ * ((-ε) • K)) *ᵥ x + (M⁻¹ * N_conv) *ᵥ Matrix.vecKron x x +
            (M⁻¹ * B_fem) *ᵥ u := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
            Matrix.smul_mulVec]
  · intro h
    rw [h]
    calc
      M *ᵥ ((M⁻¹ * ((-ε) • K)) *ᵥ x + (M⁻¹ * N_conv) *ᵥ Matrix.vecKron x x +
          (M⁻¹ * B_fem) *ᵥ u)
        = M *ᵥ (M⁻¹ *ᵥ ((-ε) • (K *ᵥ x) + N_conv *ᵥ Matrix.vecKron x x + B_fem *ᵥ u)) := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
            Matrix.smul_mulVec]
      _ = (M * M⁻¹) *ᵥ ((-ε) • (K *ᵥ x) + N_conv *ᵥ Matrix.vecKron x x + B_fem *ᵥ u) :=
          Matrix.mulVec_mulVec _ _ _
      _ = (-ε) • (K *ᵥ x) + N_conv *ᵥ Matrix.vecKron x x + B_fem *ᵥ u := by
          rw [hR, Matrix.one_mulVec]

/-- Galerkin FEM specialization of `mass_ode_iff_burgersOdeRhs` on `Matrix.gramMass ι Φ` and
`Matrix.galerkinStiffness a Φ`. -/
theorem galerkin_weakForm_iff_burgersOdeRhs {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m : ℕ}
    (ι : V →ₗ[ℝ] H) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : Fin n → V)
    (hli : LinearIndependent ℝ Φ) (hinj : Function.Injective ι)
    (ε : ℝ) (N_conv : Matrix (Fin n) (Fin (n * n)) ℝ) (B_fem : Matrix (Fin n) (Fin m) ℝ)
    (x x' : Fin n → ℝ) (u : Fin m → ℝ) :
    let M := Matrix.gramMass ι Φ
    let K := Matrix.galerkinStiffness a Φ
    M *ᵥ x' = (-ε) • (K *ᵥ x) + N_conv *ᵥ Matrix.vecKron x x + B_fem *ᵥ u ↔
      x' = burgersOdeRhs (M⁻¹ * ((-ε) • K)) (M⁻¹ * N_conv) (M⁻¹ * B_fem) x u :=
  mass_ode_iff_burgersOdeRhs (isUnit_gramMass hli hinj) ε N_conv B_fem x x' u

/-- **Hurwitz stability of mass-inverted diffusion** (Section IV.B, line 318): for `M.PosDef`,
`K.PosDef`, and `ε > 0`, $A = M^{-1} (-\varepsilon K)$ satisfies
$-(A^\top M + M A) = 2\varepsilon K$ and is Hurwitz stable. -/
theorem isHurwitzStable_massInv_neg_smul_stiffness {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hK : K.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (M⁻¹ * ((-ε) • K)).IsHurwitzStable := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMA : M * (M⁻¹ * ((-ε) • K)) = (-ε) • K := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet, Matrix.one_mul]
  have hAT_M : (M⁻¹ * ((-ε) • K))ᵀ * M = (-ε) • K := by
    rw [Matrix.transpose_mul, Matrix.transpose_smul, hK.isHermitian.isSymm.eq,
      Matrix.transpose_nonsing_inv, hM.isHermitian.isSymm.eq, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul M hdet, Matrix.mul_one]
  have hlyap : -((M⁻¹ * ((-ε) • K))ᵀ * M + M * (M⁻¹ * ((-ε) • K))) = (2 * ε) • K := by
    rw [hAT_M, hMA]
    ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine Matrix.isHurwitzStable_of_posDef_lyapunov hM ?_
  rw [hlyap]
  exact hK.smul (by positivity)

/-- Galerkin specialization of `isHurwitzStable_massInv_neg_smul_stiffness`. -/
theorem isHurwitzStable_galerkinDiffusion {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (ι : V →ₗ[ℝ] H) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : Fin n → V)
    (hli : LinearIndependent ℝ Φ) (hinj : Function.Injective ι)
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w) :
    ((Matrix.gramMass ι Φ)⁻¹ * ((-ε) • Matrix.galerkinStiffness a Φ)).IsHurwitzStable :=
  isHurwitzStable_massInv_neg_smul_stiffness
    (Matrix.posDef_gramMass hli fun _ _ h ↦ Subtype.ext (hinj (by simpa using h)))
    (Matrix.posDef_galerkinStiffness hli hsym hα hcoer) hε

end SemiDiscreteFEM

/-! ### 3. Petrov–Galerkin Reduced-Order Model and BT / LQG-BT Integration (`eq:BurgersROM`) -/

section PetrovGalerkinROM

/-- Reduced-order drift matrix $A_r = T_l A T_r$ (`\eqref{eq:BurgersROM}`, line 322). -/
def romA {n r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (T_r : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.btReducedA T_l A T_r

theorem romA_def {n r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (T_r : Matrix (Fin n) (Fin r) ℝ) :
    romA T_l A T_r = Matrix.btReducedA T_l A T_r := by rfl

@[simp, grind =]
theorem romA_eq {n r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (T_r : Matrix (Fin n) (Fin r) ℝ) :
    romA T_l A T_r = T_l * A * T_r := by
  rw [romA_def, Matrix.btReducedA_def]

/-- Reduced-order input matrix $B_r = T_l B$ (`\eqref{eq:BurgersROM}`, line 322). -/
def romB {n m r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin r) (Fin m) ℝ :=
  Matrix.btReducedB T_l B

theorem romB_def {n m r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    romB T_l B = Matrix.btReducedB T_l B := by rfl

@[simp, grind =]
theorem romB_eq {n m r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    romB T_l B = T_l * B := by
  rw [romB_def, Matrix.btReducedB_def]

/-- Reduced-order output matrix $C_r = C T_r$ (`\eqref{eq:BurgersROM}`, line 322). -/
def romC {n p r : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (T_r : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin p) (Fin r) ℝ :=
  Matrix.btReducedC C T_r

theorem romC_def {n p r : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (T_r : Matrix (Fin n) (Fin r) ℝ) :
    romC C T_r = Matrix.btReducedC C T_r := by rfl

@[simp, grind =]
theorem romC_eq {n p r : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (T_r : Matrix (Fin n) (Fin r) ℝ) :
    romC C T_r = C * T_r := by
  rw [romC_def, Matrix.btReducedC_def]

/-- Reduced-order quadratic operator $G_r = T_l G (T_r \otimes T_r)$ (`\eqref{eq:BurgersROM}`,
line 322). -/
def romG {n r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (T_r : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin r) (Fin (r * r)) ℝ :=
  T_l * G * Matrix.kronMat T_r T_r

@[simp, grind =]
theorem romG_def {n r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (T_r : Matrix (Fin n) (Fin r) ℝ) :
    romG T_l G T_r = T_l * G * Matrix.kronMat T_r T_r := by rfl

/-- Reduced-order initial state $x_r(0) = T_l x_0$ (`\eqref{eq:BurgersROM}`, line 322). -/
def romInitState {n r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ) (x₀ : Fin n → ℝ) : Fin r → ℝ :=
  T_l *ᵥ x₀

@[simp, grind =]
theorem romInitState_def {n r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    romInitState T_l x₀ = T_l *ᵥ x₀ := by rfl

/-- **Petrov–Galerkin projection of quadratic Burgers dynamics (`\eqref{eq:BurgersROM}`)**:
projecting `burgersOdeRhs A G B (T_r *ᵥ x_r) u` by `T_l` yields
`burgersOdeRhs (romA T_l A T_r) (romG T_l G T_r) (romB T_l B) x_r u`. -/
theorem petrovGalerkin_burgersOdeRhs {n m r : ℕ} (T_l : Matrix (Fin r) (Fin n) ℝ)
    (T_r : Matrix (Fin n) (Fin r) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_r : Fin r → ℝ) (u : Fin m → ℝ) :
    T_l *ᵥ burgersOdeRhs A G B (T_r *ᵥ x_r) u =
      burgersOdeRhs (romA T_l A T_r) (romG T_l G T_r) (romB T_l B) x_r u := by
  rw [burgersOdeRhs_apply, burgersOdeRhs_apply, romA_eq, romG_def, romB_eq]
  simp only [Matrix.mulVec_add]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc T_l A T_r,
    ← Matrix.vecKron_mulVec T_r T_r x_r x_r, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- Exact output compatibility `C *ᵥ (T_r *ᵥ x_r) = romC C T_r *ᵥ x_r`. -/
theorem romOutput_eq {n p r : ℕ} (C : Matrix (Fin p) (Fin n) ℝ)
    (T_r : Matrix (Fin n) (Fin r) ℝ) (x_r : Fin r → ℝ) :
    C *ᵥ (T_r *ᵥ x_r) = romC C T_r *ᵥ x_r := by
  rw [romC_eq, Matrix.mulVec_mulVec]

/-- Exact state-cost compatibility `(T_r *ᵥ x_r)ᵀ Q (T_r *ᵥ x_r) = x_rᵀ Q_r x_r` for
`Q = Cᵀ * C` and `Q_r = C_rᵀ * C_r`, with positive semidefiniteness of `Q_r` (line 339). -/
theorem romStateCost_eq {n p r : ℕ} (C : Matrix (Fin p) (Fin n) ℝ)
    (T_r : Matrix (Fin n) (Fin r) ℝ) (x_r : Fin r → ℝ) :
    let Q := Cᵀ * C
    let Q_r := (romC C T_r)ᵀ * romC C T_r
    (T_r *ᵥ x_r) ⬝ᵥ (Q *ᵥ (T_r *ᵥ x_r)) = x_r ⬝ᵥ (Q_r *ᵥ x_r) ∧ Q_r.PosSemidef := by
  intro Q Q_r
  refine ⟨?_, ?_⟩
  · have hlhs : (T_r *ᵥ x_r) ⬝ᵥ (Q *ᵥ (T_r *ᵥ x_r)) =
        (C *ᵥ (T_r *ᵥ x_r)) ⬝ᵥ (C *ᵥ (T_r *ᵥ x_r)) := by
      dsimp only [Q]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hrhs : x_r ⬝ᵥ (Q_r *ᵥ x_r) =
        (romC C T_r *ᵥ x_r) ⬝ᵥ (romC C T_r *ᵥ x_r) := by
      dsimp only [Q_r]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hlhs, hrhs, romOutput_eq]
  · simpa [Q_r, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (romC C T_r)

/-- **Balanced truncation bridge for Burgers ROMs (Section IV.B)**: under Hurwitz-stable
zero-equilibrium linearization `(A, B, C)` with Gramian square-root factors `P = R * Rᵀ`,
`Q = L * Lᵀ`, positive retained Hankel singular values, and a spectral gap at order `r`,
`btTruncLeftProj` and `btTruncRightProj` satisfy `T_l * T_r = I_r`, project `burgersOdeRhs`, and
preserve Hurwitz stability and balanced Gramians. -/
theorem btTrunc_burgersROM_preserves_stability_and_proj {n m p m_L m_R r : ℕ}
    {A P Q : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin n) (Fin (n * n)) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin m_L) ℝ} {R : Matrix (Fin n) (Fin m_R) ℝ}
    (hA : A.IsHurwitzStable) (hP : P = R * Rᵀ) (hQ : Q = L * Lᵀ)
    (hLyapP : A * P + P * Aᵀ + B * Bᵀ = 0) (hLyapQ : Q * A + Aᵀ * Q + Cᵀ * C = 0)
    (hr : r ≤ min m_L m_R)
    (hpos : ∀ i : Fin r, 0 < Matrix.btHankelSingularValues L R (Fin.castLE hr i))
    (hgap : ∀ (i : Fin r) (j : Fin (min m_L m_R)), r ≤ (j : ℕ) →
      Matrix.btHankelSingularValues L R (Fin.castLE hr i) ≠ Matrix.btHankelSingularValues L R j) :
    let T_l := btTruncLeftProj L R hr
    let T_r := btTruncRightProj L R hr
    let δ := Matrix.btHankelSingularValues L R ∘ Fin.castLE hr
    T_l * T_r = 1 ∧
      (∀ x_r u, T_l *ᵥ burgersOdeRhs A G B (T_r *ᵥ x_r) u =
        burgersOdeRhs (romA T_l A T_r) (romG T_l G T_r) (romB T_l B) x_r u) ∧
      (romA T_l A T_r).IsHurwitzStable ∧
      Matrix.infiniteControllabilityGramian (romA T_l A T_r) (romB T_l B) =
        Matrix.diagonal δ ∧
      Matrix.infiniteObservabilityGramian (romA T_l A T_r) (romC C T_r) =
        Matrix.diagonal δ := by
  intro T_l T_r δ
  have hbior := btTrunc_biorthogonal_and_balanced L R hr hpos
  have hstab := btTrunc_preserves_stability_and_gramians hA hP hQ hLyapP hLyapQ hr hpos hgap
  refine ⟨hbior.1, fun x_r u ↦ petrovGalerkin_burgersOdeRhs T_l T_r A G B x_r u, ?_⟩
  simpa only [romA_def, romB_def, romC_def] using hstab

/-- **LQG-BT bridge for Burgers ROMs (Section IV.B)**: for controllable `(A, B)` and observable
`(A, C)` with `R_cost.PosDef` and `r ≤ n`, `existsUnique_lqgBalancedTruncation` yields biorthogonal
projectors `(T_l, T_r)` projecting `burgersOdeRhs A G B` exactly onto the reduced quadratic ROM. -/
theorem lqgbt_burgersROM_exists {n m p r : ℕ} (hr : r ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin n) (Fin (n * n)) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {R_cost : Matrix (Fin m) (Fin m) ℝ} (hR : R_cost.PosDef)
    (hctrl : Matrix.IsControllable A B) (hobs : Matrix.IsObservable A C) :
    ∃ P Q R_lqg L_lqg : Matrix (Fin n) (Fin n) ℝ,
      P.PosDef ∧ IsLQGFilterARE A B C P ∧ Q.PosDef ∧ IsLQGControlARE A B C R_cost Q ∧
      R_lqg * R_lqgᵀ = P ∧ L_lqg * L_lqgᵀ = Q ∧
      let hrm : r ≤ min n n := by simpa [min_self] using hr
      let T_l := btTruncLeftProj L_lqg R_lqg hrm
      let T_r := btTruncRightProj L_lqg R_lqg hrm
      T_l * T_r = 1 ∧
        ∀ x_r u, T_l *ᵥ burgersOdeRhs A G B (T_r *ᵥ x_r) u =
          burgersOdeRhs (romA T_l A T_r) (romG T_l G T_r) (romB T_l B) x_r u := by
  obtain ⟨P, Q, R_lqg, L_lqg, hP, hPare, _, hQ, hQare, _, hRfac, hLfac, hrest⟩ :=
    existsUnique_lqgBalancedTruncation hr hR hctrl hobs
  refine ⟨P, Q, R_lqg, L_lqg, hP, hPare, hQ, hQare, hRfac, hLfac, ?_⟩
  intro hrm T_l T_r
  obtain ⟨_, hST, _⟩ := hrest
  exact ⟨hST, fun x_r u ↦ petrovGalerkin_burgersOdeRhs T_l T_r A G B x_r u⟩

end PetrovGalerkinROM

/-! ### 4. Explicit FOM and ROM Fréchet Jacobians (Section IV.B–C) -/

section Jacobians

/-- Exact Fréchet derivative of $y \mapsto A y + G(y \otimes y) + B u$ at `x`. -/
theorem hasFDerivAt_burgersOdeRhs_x {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (fun y ↦ burgersOdeRhs A G B y u)
      (A + G * (kronLeftId n x + kronRightId n x)).mulVecLin.toContinuousLinearMap x := by
  have hfn : (fun y ↦ burgersOdeRhs A G B y u) =
      (fun y ↦ A *ᵥ y) + (fun y ↦ quadDynamics G B y u) := by
    funext y; exact burgersOdeRhs_eq_add_quadDynamics A G B y u
  have hsum :
      A.mulVecLin.toContinuousLinearMap +
          (G * (kronLeftId n x + kronRightId n x)).mulVecLin.toContinuousLinearMap =
        (A + G * (kronLeftId n x + kronRightId n x)).mulVecLin.toContinuousLinearMap := by
    ext1 h; simp
  rw [hfn, ← hsum]
  exact A.mulVecLin.toContinuousLinearMap.hasFDerivAt.add (hasFDerivAt_quadDynamics_x G B x u)

/-- Exact Fréchet derivative of $v \mapsto A x + G(x \otimes x) + B v$ at `u`. -/
theorem hasFDerivAt_burgersOdeRhs_u {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (fun v ↦ burgersOdeRhs A G B x v) B.mulVecLin.toContinuousLinearMap u := by
  have hfn : (fun v ↦ burgersOdeRhs A G B x v) =
      (fun _ ↦ A *ᵥ x) + (fun v ↦ quadDynamics G B x v) := by
    funext v; exact burgersOdeRhs_eq_add_quadDynamics A G B x v
  rw [hfn, ← zero_add B.mulVecLin.toContinuousLinearMap]
  exact (hasFDerivAt_const (A *ᵥ x) u).add (hasFDerivAt_quadDynamics_u G B x u)

/-- Explicit state Jacobian
$D_x (A x + G(x \otimes x) + B u) = A + G(x \otimes I_n + I_n \otimes x)$ (Section IV.C, L337). -/
theorem jacX_burgersOdeRhs {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    jacX (burgersOdeRhs A G B) x u = A + G * (kronLeftId n x + kronRightId n x) := by
  ext i j
  have hmul : jacX (burgersOdeRhs A G B) x u *ᵥ Pi.single j 1 =
      (A + G * (kronLeftId n x + kronRightId n x)) *ᵥ Pi.single j 1 := by
    rw [jacX_mulVec_eq_fderiv, (hasFDerivAt_burgersOdeRhs_x A G B x u).fderiv]; rfl
  simpa [Matrix.mulVec_single] using congr_fun hmul i

/-- Explicit control Jacobian $D_u (A x + G(x \otimes x) + B u) = B$ (Section IV.C, L337). -/
@[simp, grind =]
theorem jacU_burgersOdeRhs {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    jacU (burgersOdeRhs A G B) x u = B := by
  ext i j
  have hmul : jacU (burgersOdeRhs A G B) x u *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1 := by
    rw [jacU_mulVec_eq_fderiv, (hasFDerivAt_burgersOdeRhs_u A G B x u).fderiv]; rfl
  simpa [Matrix.mulVec_single] using congr_fun hmul i

/-- Zero-equilibrium state linearization $D_x (A x + G(x \otimes x) + B u)|_{x=0} = A$
(Section IV.B, L318). -/
@[simp, grind =]
theorem jacX_burgersOdeRhs_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin m → ℝ) :
    jacX (burgersOdeRhs A G B) 0 u = A := by
  rw [jacX_burgersOdeRhs, kronLeftId_zero, kronRightId_zero, add_zero, Matrix.mul_zero, add_zero]

end Jacobians

/-! ### 5. Section IV Experimental Parameters and Backward Euler Discretization -/

section ExperimentalParametersAndBackwardEuler

/-- Section IV FOM state dimension $n = 101$ (line 313). -/
def secIVStateDim : ℕ := 101
/-- Section IV control input dimension $m = 5$ (line 313). -/
def secIVControlDim : ℕ := 5
/-- Section IV viscosity parameter $\varepsilon = 5 \times 10^{-3}$ (line 313). -/
def secIVEps : ℝ := 5 / 1000
/-- Section IV final simulation horizon $t_f = 5$ (line 313). -/
def secIVFinalTime : ℝ := 5
/-- Section IV number of time steps $N = 500$ (line 313). -/
def secIVNumSteps : ℕ := 500
/-- Section IV backward Euler time step $\Delta t = t_f / N = 5 / 500$ (line 313). -/
def secIVDt : ℝ := 5 / 500
/-- Section IV output matrix $C = I_{101}$ (line 313). -/
def secIVOutputMat : Matrix (Fin secIVStateDim) (Fin secIVStateDim) ℝ := 1
/-- Section IV state cost matrix $Q = Q_f = I_{101}$ (line 313). -/
def secIVStateCostQ : Matrix (Fin secIVStateDim) (Fin secIVStateDim) ℝ := 1
/-- Section IV control cost matrix $R = 10^3 I_5$ (line 313). -/
def secIVControlCostR : Matrix (Fin secIVControlDim) (Fin secIVControlDim) ℝ := (1000 : ℝ) • 1
/-- Section IV iLQR relative-cost tolerance $\mathrm{tol} = 3 \times 10^{-5}$ (line 337). -/
def secIVTol : ℝ := 3 / 100000
/-- Section IV nominal ROM dimension $r = 5$ (line 339). -/
def secIVRomDim : ℕ := 5

theorem secIVStateDim_def : secIVStateDim = 101 := by rfl
theorem secIVControlDim_def : secIVControlDim = 5 := by rfl
theorem secIVEps_def : secIVEps = 5 / 1000 := by rfl
theorem secIVFinalTime_def : secIVFinalTime = 5 := by rfl
theorem secIVNumSteps_def : secIVNumSteps = 500 := by rfl
theorem secIVDt_def : secIVDt = 5 / 500 := by rfl
theorem secIVOutputMat_def : secIVOutputMat = 1 := by rfl
theorem secIVStateCostQ_def : secIVStateCostQ = 1 := by rfl
theorem secIVControlCostR_def : secIVControlCostR = (1000 : ℝ) • 1 := by rfl
theorem secIVTol_def : secIVTol = 3 / 100000 := by rfl
theorem secIVRomDim_def : secIVRomDim = 5 := by rfl

/-- Positivity, step-size relation, cost identity $Q = C^\top C$, and definiteness properties
of the Section IV numerical experiment parameters (lines 313, 337, 339). -/
theorem secIV_params_properties :
    0 < secIVEps ∧ 0 < secIVFinalTime ∧ 0 < secIVNumSteps ∧ 0 < secIVDt ∧
      secIVDt = secIVFinalTime / secIVNumSteps ∧ 0 < secIVTol ∧
      secIVRomDim ≤ secIVStateDim ∧
      secIVStateCostQ = secIVOutputMatᵀ * secIVOutputMat ∧
      secIVStateCostQ.PosSemidef ∧ secIVStateCostQ.PosDef ∧ secIVControlCostR.PosDef := by
  refine ⟨by norm_num [secIVEps_def], by norm_num [secIVFinalTime_def], by decide,
    by norm_num [secIVDt_def], by norm_num [secIVDt_def, secIVFinalTime_def, secIVNumSteps_def],
    by norm_num [secIVTol_def], by decide, ?_, ?_, ?_, ?_⟩
  · rw [secIVStateCostQ_def, secIVOutputMat_def, Matrix.transpose_one, Matrix.one_mul]
  · rw [secIVStateCostQ_def]; exact Matrix.PosSemidef.one
  · rw [secIVStateCostQ_def]; exact Matrix.PosDef.one
  · rw [secIVControlCostR_def]; exact Matrix.PosDef.one.smul (by norm_num)

/-- Backward Euler residual $x_{k+1} - x_k - \Delta t f(x_{k+1}, u_k)$ (Section IV.A, L313). -/
def backwardEulerResidual {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Δt : ℝ) (xCurr xNext : Fin n → ℝ) (uCurr : Fin m → ℝ) : Fin n → ℝ :=
  xNext - xCurr - Δt • burgersOdeRhs A G B xNext uCurr

theorem backwardEulerResidual_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Δt : ℝ) (xCurr xNext : Fin n → ℝ) (uCurr : Fin m → ℝ) :
    backwardEulerResidual A G B Δt xCurr xNext uCurr =
      xNext - xCurr - Δt • burgersOdeRhs A G B xNext uCurr := by rfl

@[simp, grind =]
theorem backwardEulerResidual_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Δt : ℝ) (xCurr xNext : Fin n → ℝ) (uCurr : Fin m → ℝ) :
    backwardEulerResidual A G B Δt xCurr xNext uCurr =
      xNext - xCurr - Δt • burgersOdeRhs A G B xNext uCurr := by rfl

/-- Exact equivalence between vanishing backward Euler residual and implicit backward Euler step
$x_{k+1} = x_k + \Delta t (A x_{k+1} + G(x_{k+1} \otimes x_{k+1}) + B u_k)$. -/
theorem backwardEulerResidual_eq_zero_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Δt : ℝ) (xCurr xNext : Fin n → ℝ) (uCurr : Fin m → ℝ) :
    backwardEulerResidual A G B Δt xCurr xNext uCurr = 0 ↔
      xNext = xCurr + Δt • burgersOdeRhs A G B xNext uCurr := by
  rw [backwardEulerResidual_apply, sub_eq_zero, sub_eq_iff_eq_add, add_comm]

/-- For `Δt ≠ 0`, vanishing backward Euler residual equals the difference-quotient form. -/
theorem backwardEulerResidual_eq_zero_iff_div {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (xCurr xNext : Fin n → ℝ) (uCurr : Fin m → ℝ) :
    backwardEulerResidual A G B Δt xCurr xNext uCurr = 0 ↔
      Δt⁻¹ • (xNext - xCurr) = burgersOdeRhs A G B xNext uCurr := by
  rw [backwardEulerResidual_apply, sub_eq_zero]
  constructor
  · intro h; rw [h, smul_smul, inv_mul_cancel₀ hΔt, one_smul]
  · intro h; rw [← h, smul_smul, mul_inv_cancel₀ hΔt, one_smul]

/-- Exact Fréchet derivative of `xNext ↦ backwardEulerResidual A G B Δt xCurr xNext uCurr`
for the Levenberg–Marquardt implicit solver (line 313). -/
theorem hasFDerivAt_backwardEulerResidual {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Δt : ℝ) (xCurr xNext : Fin n → ℝ) (uCurr : Fin m → ℝ) :
    HasFDerivAt (fun y ↦ backwardEulerResidual A G B Δt xCurr y uCurr)
      (1 - Δt • (A + G * (kronLeftId n xNext +
        kronRightId n xNext))).mulVecLin.toContinuousLinearMap xNext := by
  let J : Matrix (Fin n) (Fin n) ℝ := A + G * (kronLeftId n xNext + kronRightId n xNext)
  have hsub : ContinuousLinearMap.id ℝ (Fin n → ℝ) - Δt • J.mulVecLin.toContinuousLinearMap =
      (1 - Δt • J).mulVecLin.toContinuousLinearMap := by
    ext1 h; simp
  rw [← hsub]
  exact ((hasFDerivAt_id xNext).sub_const xCurr).fun_sub
    ((hasFDerivAt_burgersOdeRhs_x A G B xNext uCurr).fun_const_smul Δt)

end ExperimentalParametersAndBackwardEuler

/-! ### 6. Concrete Non-Vacuous `Fin 2` Galerkin and Petrov–Galerkin ROM (`r = 1`) Witnesses -/

section ConcreteWitnesses

private lemma finProdFinEquiv_symm_zero : finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) := by
  decide

private lemma fin2Basis_linearIndependent :
    LinearIndependent ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun (congrArg WithLp.ofLp hc) i
  fin_cases i <;> simpa [Fin.sum_univ_two] using hi

private lemma fin2Basis_gramMass_eq_one :
    Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.gramMass_apply, PiLp.inner_apply]

/-- Concrete non-vacuous `Fin 2` Galerkin FEM + `r = 1` Petrov–Galerkin ROM witness on
`EuclideanSpace ℝ (Fin 2)` with `M = gramMass id Φ = I₂` positive definite, discrete Laplacian
`K = !![2, -1; -1, 2]`, nonzero `N_conv`, `B_fem`, Hurwitz-stable `A = M⁻¹ * ((-ε) • K)`, and
exact `r = 1` ROM projection and Jacobian checks. -/
theorem burgersFEM_rom_fin_two_witness :
    let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let ι : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
    let a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun x y ↦ 2 * x 0 * y 0 - x 0 * y 1 - x 1 * y 0 + 2 * x 1 * y 1)
        (fun x₁ x₂ y ↦ by simp only [PiLp.add_apply]; ring)
        (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by simp only [PiLp.add_apply]; ring)
        (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.gramMass ι Φ
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.galerkinStiffness a Φ
    let ε : ℝ := 1 / 2
    let N_conv : Matrix (Fin 2) (Fin (2 * 2)) ℝ := witnessQuadG
    let B_fem : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := M⁻¹ * ((-ε) • K)
    let G : Matrix (Fin 2) (Fin (2 * 2)) ℝ := M⁻¹ * N_conv
    let B : Matrix (Fin 2) (Fin 2) ℝ := M⁻¹ * B_fem
    let T_l : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let T_r : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    M.PosDef ∧ IsUnit M ∧ K ≠ 0 ∧ N_conv ≠ 0 ∧ B_fem ≠ 0 ∧
      K = !![2, -1; -1, 2] ∧ A.IsHurwitzStable ∧
      T_l * T_r = 1 ∧ romA T_l A T_r = !![(-1 : ℝ)] ∧ (romA T_l A T_r).IsHurwitzStable ∧
      romG T_l G T_r = !![(1 : ℝ)] ∧ romG T_l G T_r ≠ 0 ∧
      (∀ x_r u, T_l *ᵥ burgersOdeRhs A G B (T_r *ᵥ x_r) u =
        burgersOdeRhs (romA T_l A T_r) (romG T_l G T_r) (romB T_l B) x_r u) ∧
      jacX (burgersOdeRhs A G B) 0 0 = A ∧
      jacX (burgersOdeRhs A G B) ![1, 0] 0 = !![1, 1 / 2; 1 / 2, -1] ∧
      jacU (burgersOdeRhs A G B) ![1, 0] 0 = B := by
  intro Φ ι a M K ε N_conv B_fem A G B T_l T_r
  have hli : LinearIndependent ℝ Φ := fin2Basis_linearIndependent
  have hinj : Function.Injective ι := Function.injective_id
  have hM_pd : M.PosDef :=
    Matrix.posDef_gramMass hli fun _ _ h ↦ Subtype.ext (hinj (by simpa using h))
  have hM_unit : IsUnit M := isUnit_gramMass hli hinj
  have hM_eq : M = 1 := fin2Basis_gramMass_eq_one
  have hMinv : M⁻¹ = 1 := by rw [hM_eq]; exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hK_eq : K = !![2, -1; -1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.galerkinStiffness_apply, a, Φ]
  have hK_ne : K ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; rw [hK_eq] at h00; norm_num at h00
  have hN_ne : N_conv ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; simp [N_conv] at h00
  have hB_ne : B_fem ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; simp [B_fem] at h00
  have hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u := fun u _ v _ ↦ by
    change 2 * u 0 * v 0 - u 0 * v 1 - u 1 * v 0 + 2 * u 1 * v 1 =
      2 * v 0 * u 0 - v 0 * u 1 - v 1 * u 0 + 2 * v 1 * u 1; ring
  have hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), (1 : ℝ) * ‖w‖ ^ 2 ≤ a w w := fun w _ ↦ by
    change 1 * ‖w‖ ^ 2 ≤ 2 * w 0 * w 0 - w 0 * w 1 - w 1 * w 0 + 2 * w 1 * w 1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith [sq_nonneg (w 0 - w 1)]
  have hA_hurw : A.IsHurwitzStable :=
    isHurwitzStable_galerkinDiffusion ι a Φ hli hinj hsym one_pos (by norm_num [ε]) hcoer
  have hA_eq : A = !![(-1 : ℝ), 1 / 2; 1 / 2, -1] := by
    rw [show A = M⁻¹ * ((-ε) • K) from rfl, hMinv, Matrix.one_mul, hK_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ε]
  have hG_eq : G = witnessQuadG := by rw [show G = M⁻¹ * N_conv from rfl, hMinv, Matrix.one_mul]
  have hTlTr : T_l * T_r = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [T_l, T_r, Matrix.mul_apply]
  have hromA_eq : romA T_l A T_r = !![(-1 : ℝ)] := by
    rw [romA_eq, hA_eq]; ext i j; fin_cases i; fin_cases j; simp [T_l, T_r, Matrix.mul_apply]
  have hromA_hurw : (romA T_l A T_r).IsHurwitzStable := by
    rw [hromA_eq, show !![(-1 : ℝ)] = (-1 : Matrix (Fin 1) (Fin 1) ℝ) by
      ext i j; fin_cases i; fin_cases j; rfl]
    exact Matrix.isHurwitzStable_neg_one
  have hromG_eq : romG T_l G T_r = !![(1 : ℝ)] := by
    rw [romG_def, hG_eq]
    ext i j; fin_cases i; fin_cases j
    have hu4 : (Finset.univ : Finset (Fin (2 * 2))) = {0, 1, 2, 3} := by decide
    have h00 : (if (finProdFinEquiv.symm (0 : Fin (2 * 2))).2 = 0 then
        if (finProdFinEquiv.symm (0 : Fin (2 * 2))).1 = 0 then (1 : ℝ) else 0 else 0) = 1 := by
      rw [finProdFinEquiv_symm_zero]; simp
    simpa [Matrix.mul_apply, T_l, T_r, hu4] using h00
  have hromG_ne : romG T_l G T_r ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; rw [hromG_eq] at h00; norm_num at h00
  have hjac_x1 : jacX (burgersOdeRhs A G B) ![1, 0] 0 = !![1, 1 / 2; 1 / 2, -1] := by
    rw [jacX_burgersOdeRhs, hA_eq, hG_eq]
    have hu4 : (Finset.univ : Finset (Fin (2 * 2))) = {0, 1, 2, 3} := by decide
    have h00 : (-1 : ℝ) +
        ((if (finProdFinEquiv.symm (0 : Fin (2 * 2))).2 = 0 then
            ![(1 : ℝ), 0] (finProdFinEquiv.symm (0 : Fin (2 * 2))).1 else 0) +
          if (finProdFinEquiv.symm (0 : Fin (2 * 2))).1 = 0 then
            ![(1 : ℝ), 0] (finProdFinEquiv.symm (0 : Fin (2 * 2))).2 else 0) = 1 := by
      rw [finProdFinEquiv_symm_zero]; norm_num
    have h01 : (if (finProdFinEquiv.symm (0 : Fin (2 * 2))).2 = 1 then
          ![(1 : ℝ), 0] (finProdFinEquiv.symm (0 : Fin (2 * 2))).1 else 0) +
        (if (finProdFinEquiv.symm (0 : Fin (2 * 2))).1 = 1 then
          ![(1 : ℝ), 0] (finProdFinEquiv.symm (0 : Fin (2 * 2))).2 else 0) = 0 := by
      rw [finProdFinEquiv_symm_zero]; simp
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, kronLeftId_apply, kronRightId_apply, hu4] using h00
    · simpa [Matrix.mul_apply, kronLeftId_apply, kronRightId_apply, hu4] using h01
    · simp [Matrix.mul_apply, kronLeftId_apply, kronRightId_apply, hu4]
    · simp [Matrix.mul_apply, kronLeftId_apply, kronRightId_apply, hu4]
  exact ⟨hM_pd, hM_unit, hK_ne, hN_ne, hB_ne, hK_eq, hA_hurw, hTlTr, hromA_eq, hromA_hurw,
    hromG_eq, hromG_ne, fun x_r u ↦ petrovGalerkin_burgersOdeRhs T_l T_r A G B x_r u,
    jacX_burgersOdeRhs_zero A G B 0, hjac_x1, jacU_burgersOdeRhs A G B ![1, 0] 0⟩

/-- Concrete non-vacuous `Fin 2` Galerkin + `btTruncLeftProj` / `btTruncRightProj` balanced
truncation ROM (`r = 1`) witness connecting `Matrix.gramMass`, `Matrix.galerkinStiffness`,
`ModelReduction.lean` Lyapunov Gramians and Algorithm 2 truncation, and
`petrovGalerkin_burgersOdeRhs`. -/
theorem burgersBT_rom_fin_two_witness :
    let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let ι : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
    let a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 0 + 2 * (x 1 * y 1))
        (fun x₁ x₂ y ↦ by simp only [PiLp.add_apply]; ring)
        (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by simp only [PiLp.add_apply]; ring)
        (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.gramMass ι Φ
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.galerkinStiffness a Φ
    let ε : ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := M⁻¹ * ((-ε) • K)
    let G : Matrix (Fin 2) (Fin (2 * 2)) ℝ := M⁻¹ * witnessQuadG
    let B : Matrix (Fin 2) (Fin 2) ℝ := M⁻¹ * Matrix.diagonal ![Real.sqrt 2, 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * Real.sqrt 2, 2]
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let h1 : 1 ≤ min 2 2 := by decide
    let T_l := btTruncLeftProj L R h1
    let T_r := btTruncRightProj L R h1
    let δ := Matrix.btHankelSingularValues L R ∘ Fin.castLE h1
    M.PosDef ∧ K.PosDef ∧ A.IsHurwitzStable ∧
      T_l * T_r = 1 ∧ (romA T_l A T_r).IsHurwitzStable ∧
      Matrix.btHankelSingularValues L R ⟨0, by decide⟩ = 2 ∧
      Matrix.infiniteControllabilityGramian (romA T_l A T_r) (romB T_l B) =
        Matrix.diagonal δ ∧
      Matrix.infiniteObservabilityGramian (romA T_l A T_r) (romC C T_r) =
        Matrix.diagonal δ ∧
      (∀ x_r u, T_l *ᵥ burgersOdeRhs A G B (T_r *ᵥ x_r) u =
        burgersOdeRhs (romA T_l A T_r) (romG T_l G T_r) (romB T_l B) x_r u) ∧
      jacX (burgersOdeRhs A G B) 0 0 = A ∧
      jacU (burgersOdeRhs A G B) 0 0 = B := by
  intro Φ ι a M K ε A G B C L R h1 T_l T_r δ
  have hli : LinearIndependent ℝ Φ := fin2Basis_linearIndependent
  have hinj : Function.Injective ι := Function.injective_id
  have hM_pd : M.PosDef :=
    Matrix.posDef_gramMass hli fun _ _ h ↦ Subtype.ext (hinj (by simpa using h))
  have hM_eq : M = 1 := fin2Basis_gramMass_eq_one
  have hMinv : M⁻¹ = 1 := by rw [hM_eq]; exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hK_eq : K = Matrix.diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.galerkinStiffness_apply, a, Φ]
  have hK_pd : K.PosDef := by
    rw [hK_eq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hA_hurw : A.IsHurwitzStable := isHurwitzStable_massInv_neg_smul_stiffness hM_pd hK_pd one_pos
  have hA_eq : A = Matrix.diagonal ![-1, -2] := by
    rw [show A = M⁻¹ * ((-ε) • K) from rfl, hMinv, Matrix.one_mul, hK_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ε]
  have hB_eq : B = Matrix.diagonal ![Real.sqrt 2, 2] := by
    rw [show B = M⁻¹ * Matrix.diagonal ![Real.sqrt 2, 2] from rfl, hMinv, Matrix.one_mul]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hLyapP : A * (R * Rᵀ) + (R * Rᵀ) * Aᵀ + B * Bᵀ = 0 := by
    rw [hA_eq, hB_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [R] <;> nlinarith
  have hLyapQ : (L * Lᵀ) * A + Aᵀ * (L * Lᵀ) + Cᵀ * C = 0 := by
    rw [hA_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [L, C] <;> nlinarith
  let D : Matrix.CompactSVD 2 2 (min 2 2) :=
    ⟨Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0,
     fun i ↦ if i.1 = 0 then (2 : ℝ) else 1,
     Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0⟩
  have huniv : (Finset.univ : Finset (Fin (min 2 2))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    decide
  have hD : D.IsOrderedThinSVD (Lᵀ * R) := by
    rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [D]
    · ext i j
      rw [Matrix.CompactSVD.eval_apply, huniv]
      fin_cases i <;> fin_cases j <;> simp [D, L, R]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D]
  have hs_eq : Matrix.btHankelSingularValues L R = D.s := by
    rw [Matrix.btHankelSingularValues_def]
    exact (Matrix.isOrderedThinSVD_canonicalThinSVD (Lᵀ * R)).singularValues_unique hD
  have hs0 : Matrix.btHankelSingularValues L R ⟨0, by decide⟩ = 2 := by rw [hs_eq]; simp [D]
  have hpos : ∀ i : Fin 1, 0 < Matrix.btHankelSingularValues L R (Fin.castLE h1 i) := by
    intro i; fin_cases i
    change 0 < Matrix.btHankelSingularValues L R ⟨0, by decide⟩
    rw [hs0]; norm_num
  have hgap : ∀ (i : Fin 1) (j : Fin (min 2 2)), 1 ≤ (j : ℕ) →
      Matrix.btHankelSingularValues L R (Fin.castLE h1 i) ≠
        Matrix.btHankelSingularValues L R j := by
    intro i j hj
    fin_cases i; fin_cases j
    · simp at hj
    · rw [hs_eq]; simp [D]
  have hbt := btTrunc_burgersROM_preserves_stability_and_proj (G := G) hA_hurw rfl rfl hLyapP
    hLyapQ h1 hpos hgap
  exact ⟨hM_pd, hK_pd, hA_hurw, hbt.1, hbt.2.2.1, hs0, hbt.2.2.2.1, hbt.2.2.2.2, hbt.2.1,
    jacX_burgersOdeRhs_zero A G B 0, jacU_burgersOdeRhs A G B 0 0⟩

end ConcreteWitnesses

end Papers.arxiv_2012_02305
