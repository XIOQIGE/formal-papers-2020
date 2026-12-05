module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaowu Pan, Nicholas Arnold-Medabalimi,
   Karthik Duraisamy, "Sparsity-promoting algorithms for the discovery of informative Koopman
   invariant subspaces", arXiv:2002.10637, https://arxiv.org/abs/2002.10637, DOI:
   https://doi.org/10.1017/jfm.2021.271. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Koopman Eigenfunctions, Invariant Subspaces, and 2D Fixed-Point Exact Solvability

Formalization of Koopman-operator foundations, eigenfunction algebraic structure,
Koopman-invariant subspaces, global modal linearization, and the 2D fixed-point attractor from
Pan, Arnold-Medabalimi, and Duraisamy (`arXiv:2002.10637`).

## Main declarations

- **Eigenfunctions & bridges**: `IsDiscreteKoopmanEigenfunction`,
  `isDiscreteKoopmanEigenfunction_of_isKoopmanGenEigenfunction`,
  `isKoopmanEigenfunction_of_isDiscreteKoopmanEigenfunction`,
  `isDiscreteKoopmanEigenfunction_pow`, `isDiscreteKoopmanEigenfunction_mul`,
  `isKoopmanGenEigenfunction_pow`.
- **Nowhere-vanishing groups**: `NonvanishingDiscreteEigenfun`,
  `NonvanishingDiscreteEigenfun.eigvalHom`, `isKoopmanGenEigenfunction_inv`,
  `NonvanishingGenEigenfun`, `NonvanishingGenEigenfun.eigvalHom`,
  `NonvanishingGenEigenfun.eigvalAddHom`, `NonvanishingGenEigenfun.toDiscrete`,
  `nonvanishing_translation_group_witness`.
- **Invariant subspaces, linearization & snapshots**: `IsKoopmanInvariantSubspace`,
  `IsDiscreteKoopmanInvariantSubspace`, `isDiscreteKoopmanInvariantSubspace_span_iff`,
  `polyObservableEval`, `polyObservableSubspace`, `finite_polyObservableSubspace`,
  `isDiscreteKoopmanInvariantSubspace_polyObservableSubspace`, `linearFlow`,
  `isSemiflow_linearFlow`, `isKoopmanInvariantSubspace_polyObservableSubspace`,
  `IsStateSpanning`, `isStateSpanning_iff_exists_matrix`, `state_linear_evolution_of_eigenbasis`,
  `state_linear_evolution_of_discrete_eigenbasis`, `exists_modal_expansion_of_isStateSpanning`,
  `snapshotFeatureMatrix`, `stateSnapshotMatrix`, `trajPrev`, `trajNext`.
- **2D fixed-point attractor**: `fixedPointFlow`, `isSemiflow_fixedPointFlow`,
  `hasDerivAt_fixedPointFlow`, `fpEig₁`, `fpEig₁_def`, `fpEig₂`, `fpEig₂_def`, `fpEig₃`,
  `fpEig₃_def`, `hasContinuousKoopmanOrbit_fpEig₁`, `hasContinuousKoopmanOrbit_fpEig₂`,
  `hasContinuousKoopmanOrbit_fpEig₃`, `isKoopmanGenEigenfunction_fpEig₁`,
  `isKoopmanGenEigenfunction_fpEig₂`, `isKoopmanGenEigenfunction_fpEig₃`, `fpLift`, `fpMatrix`,
  `fpLift_eq_exp_matrix_mulVec`, `isKoopmanInvariantSubspace_fp`, `fpModesMatrix`,
  `isStateSpanning_fp`, `fixedPointFlow_modal_expansion`, `linearIndependent_fpEig`,
  `finrank_span_fpEig`, `three_le_rank_of_isKoopmanInvariantSubspace_of_mem_coords`,
  `paper_fp_parameters_witness`.

## Source correspondence

- **Section 1**: `IsKoopmanInvariantSubspace`, `IsStateSpanning`,
  `state_linear_evolution_of_eigenbasis`.
- **Section 2.1, Eqs. (2.1)–(2.5) and (2.11)–(2.17)**: `IsDiscreteKoopmanEigenfunction`,
  `IsDiscreteKoopmanInvariantSubspace`, `isDiscreteKoopmanInvariantSubspace_span_iff`,
  `snapshotFeatureMatrix`, `trajPrev`, `trajNext`,
  `isDiscreteKoopmanEigenfunction_of_isKoopmanGenEigenfunction`,
  `state_linear_evolution_of_discrete_eigenbasis`.
- **Section 3.1, Eq. (3.5)**: `stateSnapshotMatrix`, `snapshotFeatureMatrix`.
- **Section 2.3.1**: `NonvanishingDiscreteEigenfun`, `NonvanishingGenEigenfun`,
  `isKoopmanGenEigenfunction_inv`, `polyObservableSubspace`,
  `isDiscreteKoopmanInvariantSubspace_polyObservableSubspace`,
  `isKoopmanInvariantSubspace_polyObservableSubspace`.
- **Sections 4.1 and 4.1.1, Eqs. (4.1)–(4.3)**: `fixedPointFlow`, `isSemiflow_fixedPointFlow`,
  `hasDerivAt_fixedPointFlow`, `fpEig₁`–`fpEig₃`, `fpLift_eq_exp_matrix_mulVec`,
  `isKoopmanInvariantSubspace_fp`, `isStateSpanning_fp`, `linearIndependent_fpEig`,
  `finrank_span_fpEig`, `paper_fp_parameters_witness`.
-/

@[expose] public section

open Dynamics.Semigroup Set

noncomputable section

namespace Papers.arxiv_2002_10637

/-! ### 1. Discrete and continuous Koopman eigenfunctions and bridges -/

section Eigenfunctions
variable {X : Type*}

/-- Complex observable $g : X \to \mathbb{C}$ is a discrete-time Koopman eigenfunction of $T$
with eigenvalue $\lambda \in \mathbb{C}$ if $g$ is nonzero somewhere and $g(T(x)) = \lambda g(x)$.
-/
def IsDiscreteKoopmanEigenfunction (T : X → X) (g : X → ℂ) (lam : ℂ) : Prop :=
  (∃ x : X, g x ≠ 0) ∧ ∀ x : X, g (T x) = lam * g x
lemma isDiscreteKoopmanEigenfunction_def (T : X → X) (g : X → ℂ) (lam : ℂ) :
    IsDiscreteKoopmanEigenfunction T g lam =
      ((∃ x : X, g x ≠ 0) ∧ ∀ x : X, g (T x) = lam * g x) := rfl
@[simp, grind =] lemma isDiscreteKoopmanEigenfunction_iff {T : X → X} {g : X → ℂ} {lam : ℂ} :
    IsDiscreteKoopmanEigenfunction T g lam ↔
      (∃ x : X, g x ≠ 0) ∧ ∀ x : X, g (T x) = lam * g x := Iff.rfl

/-- Every discrete-time Koopman eigenfunction is nonvanishing at some point of $X$. -/
lemma IsDiscreteKoopmanEigenfunction.ne_zero {T : X → X} {g : X → ℂ} {lam : ℂ}
    (hg : IsDiscreteKoopmanEigenfunction T g lam) : ∃ x : X, g x ≠ 0 := hg.1
/-- Pointwise discrete-time Koopman eigenfunction equation $g(T(x)) = \lambda g(x)$. -/
lemma IsDiscreteKoopmanEigenfunction.apply {T : X → X} {g : X → ℂ} {lam : ℂ}
    (hg : IsDiscreteKoopmanEigenfunction T g lam) (x : X) : g (T x) = lam * g x := hg.2 x
/-- Operator form of a discrete-time Koopman eigenfunction: $U_T g = \lambda \cdot g$. -/
lemma IsDiscreteKoopmanEigenfunction.discreteKoopmanOp_eq {T : X → X} {g : X → ℂ} {lam : ℂ}
    (hg : IsDiscreteKoopmanEigenfunction T g lam) : discreteKoopmanOp T g = lam • g := by
  ext x; rw [discreteKoopmanOp_apply, hg.apply]; rfl
/-- Multi-step evolution $g(T^{[n]}(x)) = \lambda^n g(x)$ of a discrete-time eigenfunction. -/
theorem IsDiscreteKoopmanEigenfunction.iterate_eq {T : X → X} {g : X → ℂ} {lam : ℂ}
    (hg : IsDiscreteKoopmanEigenfunction T g lam) (n : ℕ) (x : X) :
    g (T^[n] x) = lam ^ n * g x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hg.apply, ih, pow_succ']; ring
/-- **Continuous-to-discrete Koopman eigenvalue bridge.** Along a semiflow $\Phi$, a
continuous-orbit generator eigenfunction $g$ with eigenvalue $\mu$ that is nonzero somewhere is a
discrete eigenfunction of $\Phi_{\Delta t}$ with eigenvalue $\exp(\mu \Delta t)$ for
$\Delta t \ge 0$. -/
theorem isDiscreteKoopmanEigenfunction_of_isKoopmanGenEigenfunction
    {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) {g : X → ℂ} {mu : ℂ}
    (hcont : HasContinuousKoopmanOrbit Φ g) (hgen : IsKoopmanGenEigenfunction Φ g mu)
    (hne : ∃ x : X, g x ≠ 0) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    IsDiscreteKoopmanEigenfunction (Φ Δt) g (Complex.exp (mu * (Δt : ℂ))) :=
  ⟨hne, fun x ↦ hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction hcont hgen hΔt x⟩
/-- **Pointwise-to-measurable Koopman eigenfunction bridge.** A discrete-time Koopman
eigenfunction $g$ of $T$ that is $\mu$-a.e. strongly measurable and not $\mu$-a.e. zero is a
measurable Koopman eigenfunction in `MeasureTheory.IsKoopmanEigenfunction`. -/
theorem isKoopmanEigenfunction_of_isDiscreteKoopmanEigenfunction [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {T : X → X} {g : X → ℂ} {lam : ℂ}
    (hg : IsDiscreteKoopmanEigenfunction T g lam)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g μ) (hg_ne : ¬ (g =ᵐ[μ] 0)) :
    MeasureTheory.IsKoopmanEigenfunction T μ lam g :=
  MeasureTheory.isKoopmanEigenfunction_iff.mpr
    ⟨hg_meas, hg_ne, Filter.Eventually.of_forall hg.apply⟩
/-- Power closure for discrete-time Koopman eigenfunctions: $g^n$ has eigenvalue $\lambda^n$. -/
theorem isDiscreteKoopmanEigenfunction_pow {T : X → X} {g : X → ℂ} {lam : ℂ}
    (hg : IsDiscreteKoopmanEigenfunction T g lam) (n : ℕ) :
    IsDiscreteKoopmanEigenfunction T (g ^ n) (lam ^ n) := by
  rcases hg.ne_zero with ⟨x₀, hx₀⟩
  refine ⟨⟨x₀, by simpa only [Pi.pow_apply] using pow_ne_zero n hx₀⟩, fun x ↦ ?_⟩
  simp only [Pi.pow_apply, hg.apply, mul_pow]
/-- Pointwise product closure for discrete-time Koopman eigenfunctions when $g_1 g_2$ does not
vanish identically. -/
theorem isDiscreteKoopmanEigenfunction_mul {T : X → X} {g₁ g₂ : X → ℂ} {lam₁ lam₂ : ℂ}
    (hg₁ : IsDiscreteKoopmanEigenfunction T g₁ lam₁)
    (hg₂ : IsDiscreteKoopmanEigenfunction T g₂ lam₂)
    (hne : ∃ x : X, g₁ x * g₂ x ≠ 0) :
    IsDiscreteKoopmanEigenfunction T (g₁ * g₂) (lam₁ * lam₂) :=
  ⟨hne, fun x ↦ by simp only [Pi.mul_apply, hg₁.apply, hg₂.apply]; ring⟩
/-- Power closure for continuous-time Koopman generator eigenfunctions along a semiflow: $g^n$ has
eigenvalue $n \mu$ for all $n \in \mathbb{N}$. -/
theorem isKoopmanGenEigenfunction_pow
    {𝕜 : Type*} [RCLike 𝕜] {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) {g : X → 𝕜} {mu : 𝕜}
    (hg : IsKoopmanGenEigenfunction Φ g mu) (n : ℕ) :
    IsKoopmanGenEigenfunction Φ (g ^ n) ((n : 𝕜) * mu) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, isKoopmanGenEigenfunction_iff_forall]
    exact fun _ ↦ by
      simpa only [Pi.one_apply, zero_mul] using hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (1 : 𝕜)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact hΦ.isKoopmanGenEigenfunction_mul ih hg
end Eigenfunctions

/-! ### 2. Abelian group of nowhere-vanishing Koopman eigenfunctions -/

section NonvanishingDiscreteGroup
variable {X : Type*} {T : X → X}

/-- Nowhere-vanishing discrete-time Koopman eigenfunction of $T : X \to X$ paired with its
eigenvalue $\lambda \in \mathbb{C}$. -/
@[ext]
structure NonvanishingDiscreteEigenfun (T : X → X) where
  /-- Underlying complex-valued observable. -/
  toFun : X → ℂ
  /-- Associated discrete-time Koopman eigenvalue. -/
  eigval : ℂ
  /-- Nowhere-vanishing hypothesis on $X$. -/
  ne_zero' : ∀ x : X, toFun x ≠ 0
  /-- Discrete-time Koopman eigenfunction relation along $T$. -/
  eigen_eq' : ∀ x : X, toFun (T x) = eigval * toFun x

namespace NonvanishingDiscreteEigenfun

instance : CoeFun (NonvanishingDiscreteEigenfun T) (fun _ ↦ X → ℂ) where coe f := f.toFun
/-- Pointwise nonvanishing of a `NonvanishingDiscreteEigenfun`. -/
lemma ne_zero (f : NonvanishingDiscreteEigenfun T) (x : X) : f x ≠ 0 := f.ne_zero' x
/-- Pointwise eigenfunction relation $f(T(x)) = \lambda f(x)$. -/
lemma eigen_eq (f : NonvanishingDiscreteEigenfun T) (x : X) : f (T x) = f.eigval * f x :=
  f.eigen_eq' x

/-- On a nonempty state space, the eigenvalue of a nowhere-vanishing eigenfunction is nonzero. -/
theorem eigval_ne_zero [Nonempty X] (f : NonvanishingDiscreteEigenfun T) : f.eigval ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro h0
  have heq := f.eigen_eq x
  rw [h0, zero_mul] at heq
  exact f.ne_zero (T x) heq

/-- On a nonempty state space, a `NonvanishingDiscreteEigenfun` is a discrete eigenfunction. -/
theorem isDiscreteKoopmanEigenfunction [Nonempty X] (f : NonvanishingDiscreteEigenfun T) :
    IsDiscreteKoopmanEigenfunction T f f.eigval :=
  ⟨let x := Classical.arbitrary X; ⟨x, f.ne_zero x⟩, f.eigen_eq⟩

/-- On a nonempty state space, `NonvanishingDiscreteEigenfun`s are determined by values. -/
theorem ext_coe [Nonempty X] {f g : NonvanishingDiscreteEigenfun T} (h : ∀ x : X, f x = g x) :
    f = g := by
  ext x
  · exact h x
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have h1 : f.eigval * f x₀ = g.eigval * g x₀ := by
      rw [← f.eigen_eq x₀, ← g.eigen_eq x₀, h (T x₀)]
    rw [h x₀] at h1; exact mul_right_cancel₀ (g.ne_zero x₀) h1

/-- Pointwise multiplication of nowhere-vanishing discrete-time Koopman eigenfunctions on a
nonempty state space forms an abelian group (Section 2.3.1). -/
instance [Nonempty X] : CommGroup (NonvanishingDiscreteEigenfun T) where
  one := { toFun := 1, eigval := 1, ne_zero' := fun _ ↦ one_ne_zero, eigen_eq' := fun _ ↦ by simp }
  mul f g :=
    { toFun := f * g, eigval := f.eigval * g.eigval
      ne_zero' := fun x ↦ mul_ne_zero (f.ne_zero x) (g.ne_zero x)
      eigen_eq' := fun x ↦ by simp only [Pi.mul_apply, f.eigen_eq, g.eigen_eq]; ring }
  inv f :=
    { toFun := fun x ↦ (f x)⁻¹, eigval := (f.eigval)⁻¹
      ne_zero' := fun x ↦ inv_ne_zero (f.ne_zero x)
      eigen_eq' := fun x ↦ by rw [f.eigen_eq, mul_inv_rev, mul_comm] }
  mul_assoc f g h := by
    ext x <;> [change (f x * g x) * h x = f x * (g x * h x);
      change (f.eigval * g.eigval) * h.eigval = f.eigval * (g.eigval * h.eigval)] <;> ring
  one_mul f := by
    ext x <;> [change (1 : ℂ) * f x = f x; change (1 : ℂ) * f.eigval = f.eigval] <;> ring
  mul_one f := by
    ext x <;> [change f x * (1 : ℂ) = f x; change f.eigval * (1 : ℂ) = f.eigval] <;> ring
  inv_mul_cancel f := by
    ext x
    · change (f x)⁻¹ * f x = 1; exact inv_mul_cancel₀ (f.ne_zero x)
    · change (f.eigval)⁻¹ * f.eigval = 1; exact inv_mul_cancel₀ f.eigval_ne_zero
  mul_comm f g := by
    ext x <;> [change f x * g x = g x * f x;
      change f.eigval * g.eigval = g.eigval * f.eigval] <;> ring

section GroupAPI
variable [Nonempty X]
@[simp, grind =] lemma one_apply (x : X) : (1 : NonvanishingDiscreteEigenfun T) x = 1 := rfl
@[simp, grind =] lemma mul_apply (f g : NonvanishingDiscreteEigenfun T) (x : X) :
    (f * g) x = f x * g x := rfl
@[simp, grind =] lemma inv_apply (f : NonvanishingDiscreteEigenfun T) (x : X) :
    (f⁻¹) x = (f x)⁻¹ := rfl
@[simp, grind =] lemma div_apply (f g : NonvanishingDiscreteEigenfun T) (x : X) :
    (f / g) x = f x / g x := by rw [div_eq_mul_inv, mul_apply, inv_apply, div_eq_mul_inv]
@[simp, grind =] lemma pow_apply (f : NonvanishingDiscreteEigenfun T) (n : ℕ) (x : X) :
    (f ^ n) x = f x ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, mul_apply, ih]
@[simp, grind =] lemma zpow_apply (f : NonvanishingDiscreteEigenfun T) (k : ℤ) (x : X) :
    (f ^ k) x = f x ^ k := by cases k with | ofNat n => simp | negSucc n => simp [zpow_negSucc]
@[simp, grind =] lemma eigval_one : (1 : NonvanishingDiscreteEigenfun T).eigval = 1 := rfl
@[simp, grind =] lemma eigval_mul (f g : NonvanishingDiscreteEigenfun T) :
    (f * g).eigval = f.eigval * g.eigval := rfl
@[simp, grind =] lemma eigval_inv (f : NonvanishingDiscreteEigenfun T) :
    (f⁻¹).eigval = (f.eigval)⁻¹ := rfl
@[simp, grind =] lemma eigval_div (f g : NonvanishingDiscreteEigenfun T) :
    (f / g).eigval = f.eigval / g.eigval := by
  rw [div_eq_mul_inv, eigval_mul, eigval_inv, div_eq_mul_inv]
@[simp, grind =] lemma eigval_pow (f : NonvanishingDiscreteEigenfun T) (n : ℕ) :
    (f ^ n).eigval = f.eigval ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, eigval_mul, ih]
@[simp, grind =] lemma eigval_zpow (f : NonvanishingDiscreteEigenfun T) (k : ℤ) :
    (f ^ k).eigval = f.eigval ^ k := by
  cases k with | ofNat n => simp | negSucc n => simp [zpow_negSucc]
/-- Group homomorphism sending a nowhere-vanishing discrete-time Koopman eigenfunction to its
nonzero complex eigenvalue in $\mathbb{C}^\times$. -/
def eigvalHom : NonvanishingDiscreteEigenfun T →* ℂˣ where
  toFun f := Units.mk0 f.eigval f.eigval_ne_zero
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
lemma eigvalHom_def (f : NonvanishingDiscreteEigenfun T) :
    eigvalHom f = Units.mk0 f.eigval f.eigval_ne_zero := rfl
@[simp, grind =] lemma eigvalHom_apply (f : NonvanishingDiscreteEigenfun T) :
    ((eigvalHom f : ℂˣ) : ℂ) = f.eigval := rfl
end GroupAPI

end NonvanishingDiscreteEigenfun
end NonvanishingDiscreteGroup

section NonvanishingGenGroup
variable {X : Type*} {Φ : ℝ → X → X}

/-- **Reciprocal closure for Koopman generator eigenfunctions.** Along a semiflow $\Phi$, if $g$
is a nowhere-vanishing Koopman generator eigenfunction with eigenvalue $\mu$, then $x \mapsto
(g(x))^{-1}$ is a Koopman generator eigenfunction with eigenvalue $-\mu$. -/
theorem isKoopmanGenEigenfunction_inv
    {𝕜 : Type*} [RCLike 𝕜] (hΦ : IsSemiflow Φ) {g : X → 𝕜} {mu : 𝕜}
    (hg : IsKoopmanGenEigenfunction Φ g mu) (hne : ∀ x : X, g x ≠ 0) :
    IsKoopmanGenEigenfunction Φ (fun x ↦ (g x)⁻¹) (-mu) := by
  rw [isKoopmanGenEigenfunction_iff_forall] at hg ⊢
  intro x
  have hx0 : g (Φ 0 x) ≠ 0 := by rw [hΦ.map_zero]; exact hne x
  have hinv := HasDerivWithinAt.fun_inv (hg x) hx0
  rw [hΦ.map_zero] at hinv
  have hval : -(mu * g x) / g x ^ 2 = -mu * (g x)⁻¹ := by have hnx := hne x; field_simp
  rwa [hval] at hinv

/-- Nowhere-vanishing continuous-time Koopman generator eigenfunction of $\Phi : \mathbb{R} \to X
\to X$ paired with its generator eigenvalue $\mu \in \mathbb{C}$. -/
@[ext]
structure NonvanishingGenEigenfun (Φ : ℝ → X → X) (hΦ : IsSemiflow Φ) where
  /-- Underlying complex-valued observable. -/
  toFun : X → ℂ
  /-- Associated continuous-time Koopman generator eigenvalue. -/
  eigval : ℂ
  /-- Nowhere-vanishing hypothesis on $X$. -/
  ne_zero' : ∀ x : X, toFun x ≠ 0
  /-- Continuous-time Koopman generator eigenfunction relation along $\Phi$. -/
  hasGen' : IsKoopmanGenEigenfunction Φ toFun eigval

namespace NonvanishingGenEigenfun
variable {hΦ : IsSemiflow Φ}

instance : CoeFun (NonvanishingGenEigenfun Φ hΦ) (fun _ ↦ X → ℂ) where coe f := f.toFun
/-- Pointwise nonvanishing of a `NonvanishingGenEigenfun`. -/
lemma ne_zero (f : NonvanishingGenEigenfun Φ hΦ) (x : X) : f x ≠ 0 := f.ne_zero' x
/-- Continuous-time Koopman generator eigenfunction witness for a `NonvanishingGenEigenfun`. -/
lemma isKoopmanGenEigenfunction (f : NonvanishingGenEigenfun Φ hΦ) :
    IsKoopmanGenEigenfunction Φ f f.eigval := f.hasGen'

/-- On a nonempty state space, `NonvanishingGenEigenfun`s are determined by values. -/
theorem ext_coe [Nonempty X] {f g : NonvanishingGenEigenfun Φ hΦ} (h : ∀ x : X, f x = g x) :
    f = g := by
  ext x
  · exact h x
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hf := (isKoopmanGenEigenfunction_iff_forall.mp f.hasGen') x₀
    have hg := (isKoopmanGenEigenfunction_iff_forall.mp g.hasGen') x₀
    have hg' : HasDerivWithinAt (fun t : ℝ ↦ f (Φ t x₀)) (g.eigval * g x₀) (Ici (0 : ℝ)) 0 :=
      hg.congr (fun t _ ↦ h (Φ t x₀)) (h (Φ 0 x₀))
    have hderiv := (hf.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hg'.derivWithin (uniqueDiffWithinAt_Ici 0))
    rw [h x₀] at hderiv; exact mul_right_cancel₀ (g.ne_zero x₀) hderiv

/-- Pointwise multiplication of nowhere-vanishing continuous-time Koopman generator eigenfunctions
along a semiflow $\Phi$ forms an abelian group (Section 2.3.1). -/
instance : CommGroup (NonvanishingGenEigenfun Φ hΦ) where
  one :=
    { toFun := 1, eigval := 0, ne_zero' := fun _ ↦ one_ne_zero
      hasGen' := isKoopmanGenEigenfunction_iff_forall.mpr fun _ ↦ by
        simpa only [Pi.one_apply, zero_mul] using
          hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (1 : ℂ) }
  mul f g :=
    { toFun := f * g, eigval := f.eigval + g.eigval
      ne_zero' := fun x ↦ mul_ne_zero (f.ne_zero x) (g.ne_zero x)
      hasGen' := hΦ.isKoopmanGenEigenfunction_mul f.hasGen' g.hasGen' }
  inv f :=
    { toFun := fun x ↦ (f x)⁻¹, eigval := -f.eigval
      ne_zero' := fun x ↦ inv_ne_zero (f.ne_zero x)
      hasGen' := isKoopmanGenEigenfunction_inv hΦ f.hasGen' f.ne_zero' }
  mul_assoc f g h := by
    ext x <;> [change (f x * g x) * h x = f x * (g x * h x);
      change (f.eigval + g.eigval) + h.eigval = f.eigval + (g.eigval + h.eigval)] <;> ring
  one_mul f := by
    ext x <;> [change (1 : ℂ) * f x = f x; change (0 : ℂ) + f.eigval = f.eigval] <;> ring
  mul_one f := by
    ext x <;> [change f x * (1 : ℂ) = f x; change f.eigval + (0 : ℂ) = f.eigval] <;> ring
  inv_mul_cancel f := by
    ext x
    · change (f x)⁻¹ * f x = 1; exact inv_mul_cancel₀ (f.ne_zero x)
    · change -f.eigval + f.eigval = 0; ring
  mul_comm f g := by
    ext x <;> [change f x * g x = g x * f x;
      change f.eigval + g.eigval = g.eigval + f.eigval] <;> ring

section GenGroupAPI
@[simp, grind =] lemma one_apply (x : X) : (1 : NonvanishingGenEigenfun Φ hΦ) x = 1 := rfl
@[simp, grind =] lemma mul_apply (f g : NonvanishingGenEigenfun Φ hΦ) (x : X) :
    (f * g) x = f x * g x := rfl
@[simp, grind =] lemma inv_apply (f : NonvanishingGenEigenfun Φ hΦ) (x : X) :
    (f⁻¹) x = (f x)⁻¹ := rfl
@[simp, grind =] lemma div_apply (f g : NonvanishingGenEigenfun Φ hΦ) (x : X) :
    (f / g) x = f x / g x := by rw [div_eq_mul_inv, mul_apply, inv_apply, div_eq_mul_inv]
@[simp, grind =] lemma pow_apply (f : NonvanishingGenEigenfun Φ hΦ) (n : ℕ) (x : X) :
    (f ^ n) x = f x ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, mul_apply, ih]
@[simp, grind =] lemma zpow_apply (f : NonvanishingGenEigenfun Φ hΦ) (k : ℤ) (x : X) :
    (f ^ k) x = f x ^ k := by
  cases k with | ofNat n => simp | negSucc n => simp [zpow_negSucc]
@[simp, grind =] lemma eigval_one : (1 : NonvanishingGenEigenfun Φ hΦ).eigval = 0 := rfl
@[simp, grind =] lemma eigval_mul (f g : NonvanishingGenEigenfun Φ hΦ) :
    (f * g).eigval = f.eigval + g.eigval := rfl
@[simp, grind =] lemma eigval_inv (f : NonvanishingGenEigenfun Φ hΦ) :
    (f⁻¹).eigval = -f.eigval := rfl
@[simp, grind =] lemma eigval_div (f g : NonvanishingGenEigenfun Φ hΦ) :
    (f / g).eigval = f.eigval - g.eigval := by
  rw [div_eq_mul_inv, eigval_mul, eigval_inv, sub_eq_add_neg]
@[simp, grind =] lemma eigval_pow (f : NonvanishingGenEigenfun Φ hΦ) (n : ℕ) :
    (f ^ n).eigval = (n : ℂ) * f.eigval := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, eigval_mul, ih, Nat.cast_succ]; ring
@[simp, grind =] lemma eigval_zpow (f : NonvanishingGenEigenfun Φ hΦ) (k : ℤ) :
    (f ^ k).eigval = (k : ℂ) * f.eigval := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    simp only [zpow_negSucc, eigval_inv, eigval_pow, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    ring
/-- Multiplicative-to-additive eigenvalue homomorphism
`NonvanishingGenEigenfun Φ hΦ →* Multiplicative ℂ`. -/
def eigvalHom : NonvanishingGenEigenfun Φ hΦ →* Multiplicative ℂ where
  toFun f := Multiplicative.ofAdd f.eigval
  map_one' := rfl
  map_mul' _ _ := rfl
lemma eigvalHom_def (f : NonvanishingGenEigenfun Φ hΦ) :
    eigvalHom f = Multiplicative.ofAdd f.eigval := rfl
@[simp, grind =] lemma eigvalHom_apply (f : NonvanishingGenEigenfun Φ hΦ) :
    Multiplicative.toAdd (eigvalHom f) = f.eigval := rfl
/-- Additive eigenvalue homomorphism `Additive (NonvanishingGenEigenfun Φ hΦ) →+ ℂ`. -/
def eigvalAddHom : Additive (NonvanishingGenEigenfun Φ hΦ) →+ ℂ where
  toFun f := (Additive.toMul f).eigval
  map_zero' := rfl
  map_add' _ _ := rfl
lemma eigvalAddHom_def (f : Additive (NonvanishingGenEigenfun Φ hΦ)) :
    eigvalAddHom f = (Additive.toMul f).eigval := rfl
@[simp, grind =] lemma eigvalAddHom_apply (f : NonvanishingGenEigenfun Φ hΦ) :
    eigvalAddHom (Additive.ofMul f) = f.eigval := rfl
/-- Time-step discretization of a continuous-orbit `NonvanishingGenEigenfun` at $\Delta t \ge 0$
yields a `NonvanishingDiscreteEigenfun (Φ Δt)` with eigenvalue $\exp(\mu \Delta t)$. -/
def toDiscrete (f : NonvanishingGenEigenfun Φ hΦ) (hcont : HasContinuousKoopmanOrbit Φ f)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) : NonvanishingDiscreteEigenfun (Φ Δt) where
  toFun := f
  eigval := Complex.exp (f.eigval * (Δt : ℂ))
  ne_zero' := f.ne_zero
  eigen_eq' := fun x ↦
    hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction
      hcont f.hasGen' hΔt x
lemma toDiscrete_def (f : NonvanishingGenEigenfun Φ hΦ) (hcont : HasContinuousKoopmanOrbit Φ f)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    toDiscrete f hcont hΔt =
      { toFun := f, eigval := Complex.exp (f.eigval * (Δt : ℂ)), ne_zero' := f.ne_zero
        eigen_eq' := fun x ↦
          hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction
            hcont f.hasGen' hΔt x } := rfl
@[simp, grind =] lemma toDiscrete_apply (f : NonvanishingGenEigenfun Φ hΦ)
    (hcont : HasContinuousKoopmanOrbit Φ f) {Δt : ℝ} (hΔt : 0 ≤ Δt) (x : X) :
    toDiscrete f hcont hΔt x = f x := rfl
@[simp, grind =] lemma toDiscrete_eigval (f : NonvanishingGenEigenfun Φ hΦ)
    (hcont : HasContinuousKoopmanOrbit Φ f) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    (toDiscrete f hcont hΔt).eigval = Complex.exp (f.eigval * (Δt : ℂ)) := rfl
end GenGroupAPI

end NonvanishingGenEigenfun

end NonvanishingGenGroup

/-- Non-trivial group-homomorphism witness on `NonvanishingGenEigenfun` and
`NonvanishingDiscreteEigenfun` for the translation semiflow $\Phi_t(x) = x + t$:
$g(x) = e^{i x}$ is a nowhere-vanishing generator eigenfunction with eigenvalue $i$,
so $g^2$ and $g^{-1}$ carry eigenvalues $2i$ and $-i$, and their discretizations at
$\Delta t = 1$ have eigenvalues $e^i$, $e^{2i}$, and $e^{-i}$. -/
theorem nonvanishing_translation_group_witness :
    let Φ : ℝ → ℝ → ℝ := fun t x ↦ x + t
    have hΦ : IsSemiflow Φ := ⟨fun _ ↦ add_zero _, fun _ _ _ _ x ↦ by simp [Φ]; ring⟩
    let g : NonvanishingGenEigenfun Φ hΦ :=
      { toFun := fun x ↦ Complex.exp (Complex.I * (x : ℂ))
        eigval := Complex.I
        ne_zero' := fun x ↦ Complex.exp_ne_zero _
        hasGen' := isKoopmanGenEigenfunction_iff_forall.mpr fun x ↦ by
          have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((x + t : ℝ) : ℂ)))
              (Complex.exp (Complex.I * (x : ℂ)) * (Complex.I * (1 : ℂ))) 0 := by
            have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((x + t : ℝ) : ℂ))
                (Complex.I * (1 : ℂ)) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).ofReal_comp.const_mul Complex.I
            simpa [zero_add] using hlin.cexp
          exact hd.hasDerivWithinAt.congr_deriv (by ring) }
    (g ^ 2).eigval = 2 * Complex.I ∧ (g⁻¹).eigval = -Complex.I ∧
    (g.toDiscrete (fun x ↦ Continuous.continuousOn (by
      change Continuous fun t : ℝ ↦ Complex.exp (Complex.I * ((x + t : ℝ) : ℂ)); fun_prop))
      zero_le_one).eigval = Complex.exp Complex.I ∧
    ((g ^ 2).toDiscrete (fun x ↦ Continuous.continuousOn (by
      change Continuous fun t : ℝ ↦ (g ^ 2) (x + t)
      simp_rw [NonvanishingGenEigenfun.pow_apply]
      change Continuous fun t : ℝ ↦ Complex.exp (Complex.I * ((x + t : ℝ) : ℂ)) ^ 2; fun_prop))
      zero_le_one).eigval = Complex.exp (2 * Complex.I) := by
  intro Φ hΦ g
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [NonvanishingGenEigenfun.eigval_pow]; simp [g]
  · rw [NonvanishingGenEigenfun.eigval_inv]
  · change Complex.exp (g.eigval * ((1 : ℝ) : ℂ)) = Complex.exp Complex.I; simp [g]
  · change Complex.exp ((g ^ 2).eigval * ((1 : ℝ) : ℂ)) = Complex.exp (2 * Complex.I)
    rw [NonvanishingGenEigenfun.eigval_pow]; simp [g]

/-! ### 3. Koopman-invariant subspaces and global linearization -/

section InvariantSubspaces
variable {X : Type*}

/-- A complex submodule $G \subseteq (X \to \mathbb{C})$ is **Koopman-invariant** under a
semiflow $\Phi$ if $K_\Phi^t g \in G$ for all $t \ge 0$ and $g \in G$ (Section 1). -/
def IsKoopmanInvariantSubspace (Φ : ℝ → X → X) (G : Submodule ℂ (X → ℂ)) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ g ∈ G, koopmanOp Φ t g ∈ G
lemma isKoopmanInvariantSubspace_def (Φ : ℝ → X → X) (G : Submodule ℂ (X → ℂ)) :
    IsKoopmanInvariantSubspace Φ G =
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ g ∈ G, koopmanOp Φ t g ∈ G := rfl
@[simp, grind =] lemma isKoopmanInvariantSubspace_iff
    {Φ : ℝ → X → X} {G : Submodule ℂ (X → ℂ)} :
    IsKoopmanInvariantSubspace Φ G ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ g ∈ G, koopmanOp Φ t g ∈ G := Iff.rfl
/-- A complex submodule $G \subseteq (X \to \mathbb{C})$ is **discrete-time Koopman-invariant**
under $T : X \to X$ if $U_T g \in G$ for all $g \in G$ (Section 2.1.1, Eq. (2.1)). -/
def IsDiscreteKoopmanInvariantSubspace (T : X → X) (G : Submodule ℂ (X → ℂ)) : Prop :=
  ∀ g ∈ G, discreteKoopmanOp T g ∈ G
lemma isDiscreteKoopmanInvariantSubspace_def (T : X → X) (G : Submodule ℂ (X → ℂ)) :
    IsDiscreteKoopmanInvariantSubspace T G = ∀ g ∈ G, discreteKoopmanOp T g ∈ G := rfl
@[simp, grind =] lemma isDiscreteKoopmanInvariantSubspace_iff
    {T : X → X} {G : Submodule ℂ (X → ℂ)} :
    IsDiscreteKoopmanInvariantSubspace T G ↔ ∀ g ∈ G, discreteKoopmanOp T g ∈ G := Iff.rfl
/-- Any continuous-time Koopman-invariant subspace is discrete-time Koopman-invariant under
$\Phi_{\Delta t}$ for $\Delta t \ge 0$. -/
theorem IsKoopmanInvariantSubspace.isDiscreteKoopmanInvariantSubspace {Φ : ℝ → X → X}
    {G : Submodule ℂ (X → ℂ)} (hG : IsKoopmanInvariantSubspace Φ G) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    IsDiscreteKoopmanInvariantSubspace (Φ Δt) G := fun g hg ↦ hG hΔt g hg
/-- Discrete-time Koopman invariance is preserved under all iterates $T^{[k]}$. -/
theorem IsDiscreteKoopmanInvariantSubspace.iterate_mem {T : X → X} {G : Submodule ℂ (X → ℂ)}
    (hG : IsDiscreteKoopmanInvariantSubspace T G) (k : ℕ) {g : X → ℂ} (hg : g ∈ G) :
    discreteKoopmanOp (T^[k]) g ∈ G := by
  rw [← discreteKoopmanOp_iterate]
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [Function.iterate_succ_apply']; exact hG _ ih
/-- The linear span of continuous-orbit Koopman generator eigenfunctions along a semiflow $\Phi$
is a continuous-time Koopman-invariant subspace. -/
theorem isKoopmanInvariantSubspace_span_eigenfunctions {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ)
    (S : Set (X → ℂ))
    (heig : ∀ g ∈ S, ∃ mu : ℂ,
      HasContinuousKoopmanOrbit Φ g ∧ IsKoopmanGenEigenfunction Φ g mu) :
    IsKoopmanInvariantSubspace Φ (Submodule.span ℂ S) := by
  intro t ht g hg
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨mu, hcont, hgen⟩ := heig f hf
    have hsmul : koopmanOp Φ t f = Complex.exp (mu * (t : ℂ)) • f := by
      ext x
      rw [koopmanOp_apply, hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction hcont hgen ht x]; rfl
    rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
  | zero => rw [koopmanOp_zero_fun]; exact Submodule.zero_mem _
  | add f₁ f₂ _ _ hf₁ hf₂ => rw [koopmanOp_add_fun]; exact Submodule.add_mem _ hf₁ hf₂
  | smul a f _ hf => rw [koopmanOp_smul_fun]; exact Submodule.smul_mem _ a hf
/-- **Finite-dictionary matrix characterization of discrete Koopman invariance
(Section 2.1.1, Eqs. (2.2)–(2.3)).**
The span of $\psi : \mathrm{Fin}\,L \to X \to \mathbb{C}$ is discrete Koopman-invariant under $T$
iff there exists $K \in \mathbb{C}^{L \times L}$ with $\psi_j(T(x)) = \sum_i \psi_i(x) K_{ij}$. -/
theorem isDiscreteKoopmanInvariantSubspace_span_iff {L : ℕ} (T : X → X) (ψ : Fin L → X → ℂ) :
    IsDiscreteKoopmanInvariantSubspace T (Submodule.span ℂ (Set.range ψ)) ↔
      ∃ K : Matrix (Fin L) (Fin L) ℂ, ∀ j x, ψ j (T x) = ∑ i, ψ i x * K i j := by
  constructor
  · intro hinv
    have hmem : ∀ j : Fin L, ∃ c : Fin L → ℂ, ∑ i : Fin L, c i • ψ i = discreteKoopmanOp T (ψ j) :=
      fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        (hinv (ψ j) (Submodule.subset_span ⟨j, rfl⟩))
    choose c hc using hmem
    refine ⟨Matrix.of fun i j ↦ c j i, fun j x ↦ ?_⟩
    have hpt := congrFun (hc j) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, discreteKoopmanOp_apply] at hpt
    rw [← hpt]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.of_apply, mul_comm]
  · rintro ⟨K, hK⟩ g hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨j, rfl⟩
      have heq : discreteKoopmanOp T (ψ j) = ∑ i : Fin L, K i j • ψ i := by
        ext x
        simp only [discreteKoopmanOp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hK j x]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | zero => change discreteKoopmanLinearMap ℂ T 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
    | add f₁ f₂ _ _ hf₁ hf₂ =>
      change discreteKoopmanLinearMap ℂ T (f₁ + f₂) ∈ _
      rw [map_add]; exact Submodule.add_mem _ hf₁ hf₂
    | smul a f _ hf =>
      change discreteKoopmanLinearMap ℂ T (a • f) ∈ _
      rw [map_smul]; exact Submodule.smul_mem _ a hf
/-- A dictionary $\psi : \mathrm{Fin}\,L \to X \to \mathbb{C}$ **spans the system state**
$\mathrm{eval} : X \to \mathbb{R}^N$ if every coordinate $x \mapsto (\mathrm{eval}(x)_j :
\mathbb{C})$ lies in $\mathrm{span}_\mathbb{C}(\mathrm{range}\,\psi)$ (Section 1). -/
def IsStateSpanning {N L : ℕ} (eval : X → EuclideanSpace ℝ (Fin N)) (ψ : Fin L → X → ℂ) :
    Prop :=
  ∀ j : Fin N, (fun x ↦ (eval x j : ℂ)) ∈ Submodule.span ℂ (Set.range ψ)
lemma isStateSpanning_def {N L : ℕ} (eval : X → EuclideanSpace ℝ (Fin N))
    (ψ : Fin L → X → ℂ) :
    IsStateSpanning eval ψ =
      ∀ j : Fin N, (fun x ↦ (eval x j : ℂ)) ∈ Submodule.span ℂ (Set.range ψ) := rfl
@[simp, grind =] lemma isStateSpanning_iff {N L : ℕ} {eval : X → EuclideanSpace ℝ (Fin N)}
    {ψ : Fin L → X → ℂ} :
    IsStateSpanning eval ψ ↔
      ∀ j : Fin N, (fun x ↦ (eval x j : ℂ)) ∈ Submodule.span ℂ (Set.range ψ) := Iff.rfl
/-- Matrix characterization of `IsStateSpanning`: $\mathrm{eval}(x)_j = \sum_{i=1}^L B_{ji}
\psi_i(x)$ for some Koopman mode matrix $B \in \mathbb{C}^{N \times L}$. -/
theorem isStateSpanning_iff_exists_matrix {N L : ℕ} (eval : X → EuclideanSpace ℝ (Fin N))
    (ψ : Fin L → X → ℂ) :
    IsStateSpanning eval ψ ↔
      ∃ B : Matrix (Fin N) (Fin L) ℂ, ∀ j x, (eval x j : ℂ) = ∑ i, B j i * ψ i x := by
  constructor
  · intro hspan
    have hmem : ∀ j : Fin N, ∃ b : Fin L → ℂ, ∑ i, b i • ψ i = fun x ↦ (eval x j : ℂ) :=
      fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan j)
    choose b hb using hmem
    refine ⟨Matrix.of fun j i ↦ b j i, fun j x ↦ ?_⟩
    have hpt := congrFun (hb j) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply] at hpt ⊢
    exact hpt.symm
  · rintro ⟨B, hB⟩ j
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun i ↦ B j i, funext fun x ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB j x]⟩
/-- **Continuous-time global linear modal expansion (Section 1).** State reconstruction from
continuous-orbit Koopman generator eigenfunctions yields global linear modal evolution
$\mathrm{eval}(\Phi_t(x))_j = \sum_i B_{ji} e^{\mu_i t} \varphi_i(x)$ for $t \ge 0$. -/
theorem state_linear_evolution_of_eigenbasis {N L : ℕ} {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ)
    {eval : X → EuclideanSpace ℝ (Fin N)} {φ : Fin L → X → ℂ} {B : Matrix (Fin N) (Fin L) ℂ}
    {mu : Fin L → ℂ} (hspan : ∀ j x, (eval x j : ℂ) = ∑ i, B j i * φ i x)
    (hcont : ∀ i, HasContinuousKoopmanOrbit Φ (φ i))
    (hgen : ∀ i, IsKoopmanGenEigenfunction Φ (φ i) (mu i))
    {t : ℝ} (ht : 0 ≤ t) (x : X) (j : Fin N) :
    (eval (Φ t x) j : ℂ) = ∑ i, B j i * (Complex.exp (mu i * (t : ℂ)) * φ i x) := by
  rw [hspan j (Φ t x)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction (hcont i) (hgen i) ht x]
/-- **Discrete-time global linear modal expansion (Section 2.1.1, Eqs. (2.11)–(2.12)).** Along
$T^{[k]}$, $\mathrm{eval}(T^{[k]}(x))_j = \sum_i B_{ji} \lambda_i^k \varphi_i(x)$. -/
theorem state_linear_evolution_of_discrete_eigenbasis {N L : ℕ} {T : X → X}
    {eval : X → EuclideanSpace ℝ (Fin N)} {φ : Fin L → X → ℂ} {B : Matrix (Fin N) (Fin L) ℂ}
    {lam : Fin L → ℂ} (hspan : ∀ j x, (eval x j : ℂ) = ∑ i, B j i * φ i x)
    (heig : ∀ i, IsDiscreteKoopmanEigenfunction T (φ i) (lam i))
    (k : ℕ) (x : X) (j : Fin N) :
    (eval (T^[k] x) j : ℂ) = ∑ i, B j i * (lam i ^ k * φ i x) := by
  rw [hspan j (T^[k] x)]; exact Finset.sum_congr rfl fun i _ ↦ by rw [(heig i).iterate_eq k x]
/-- Existence of a global linear modal expansion from `IsStateSpanning` and continuous-orbit
Koopman generator eigenfunctions. -/
theorem exists_modal_expansion_of_isStateSpanning {N L : ℕ} {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ)
    {eval : X → EuclideanSpace ℝ (Fin N)} {φ : Fin L → X → ℂ} {mu : Fin L → ℂ}
    (hspan : IsStateSpanning eval φ) (hcont : ∀ i, HasContinuousKoopmanOrbit Φ (φ i))
    (hgen : ∀ i, IsKoopmanGenEigenfunction Φ (φ i) (mu i)) :
    ∃ B : Matrix (Fin N) (Fin L) ℂ, ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x j,
      (eval (Φ t x) j : ℂ) = ∑ i, B j i * (Complex.exp (mu i * (t : ℂ)) * φ i x) := by
  obtain ⟨B, hB⟩ := (isStateSpanning_iff_exists_matrix eval φ).mp hspan
  exact ⟨B, fun _ ht x j ↦ state_linear_evolution_of_eigenbasis hΦ hB hcont hgen ht x j⟩
end InvariantSubspaces

section PolynomialLinearSystem

/-- `ℂ`-linear evaluation map sending `p ∈ MvPolynomial (Fin N) ℂ` to the observable
`x ↦ p(x_0, …, x_{N-1})` on `EuclideanSpace ℝ (Fin N)`. -/
def polyObservableEval (N : ℕ) : MvPolynomial (Fin N) ℂ →ₗ[ℂ] (EuclideanSpace ℝ (Fin N) → ℂ) where
  toFun p x := MvPolynomial.eval (fun j : Fin N ↦ (x j : ℂ)) p
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp [Algebra.smul_def]
lemma polyObservableEval_def (N : ℕ) (p : MvPolynomial (Fin N) ℂ) :
    polyObservableEval N p = fun x ↦ MvPolynomial.eval (fun j : Fin N ↦ (x j : ℂ)) p := rfl
@[simp, grind =] lemma polyObservableEval_apply (N : ℕ) (p : MvPolynomial (Fin N) ℂ)
    (x : EuclideanSpace ℝ (Fin N)) :
    polyObservableEval N p x = MvPolynomial.eval (fun j : Fin N ↦ (x j : ℂ)) p := rfl

/-- Subspace of complex multivariate polynomial observables of total degree at most `d` on
`EuclideanSpace ℝ (Fin N)` (Section 2.3.1). -/
def polyObservableSubspace (N d : ℕ) : Submodule ℂ (EuclideanSpace ℝ (Fin N) → ℂ) :=
  (MvPolynomial.restrictTotalDegree (Fin N) ℂ d).map (polyObservableEval N)
lemma polyObservableSubspace_def (N d : ℕ) :
    polyObservableSubspace N d =
      (MvPolynomial.restrictTotalDegree (Fin N) ℂ d).map (polyObservableEval N) := rfl

/-- Finite-dimensionality of `polyObservableSubspace N d` over `ℂ`. -/
theorem finite_polyObservableSubspace (N d : ℕ) : Module.Finite ℂ (polyObservableSubspace N d) := by
  have : Module.Finite ℂ (MvPolynomial.restrictTotalDegree (Fin N) ℂ d) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin N) ℂ d)
  exact Module.Finite.map (MvPolynomial.restrictTotalDegree (Fin N) ℂ d) (polyObservableEval N)

/-- **Polynomial observables evolve linearly under discrete-time linear dynamics
(Section 2.3.1).** For any matrix `A : Matrix (Fin N) (Fin N) ℝ` and degree bound `d : ℕ`,
`polyObservableSubspace N d` is discrete-time Koopman-invariant under `x ↦ A x`. -/
theorem isDiscreteKoopmanInvariantSubspace_polyObservableSubspace {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (d : ℕ) :
    IsDiscreteKoopmanInvariantSubspace
      (fun x : EuclideanSpace ℝ (Fin N) ↦ WithLp.toLp 2 (A.mulVec x.ofLp))
      (polyObservableSubspace N d) := by
  rintro g ⟨p, hp, rfl⟩
  let f : Fin N → MvPolynomial (Fin N) ℂ :=
    fun i ↦ ∑ j : Fin N, (A i j : ℂ) • MvPolynomial.X j
  have hf : ∀ i : Fin N, (f i).totalDegree ≤ 1 := fun i ↦ by
    rw [← MvPolynomial.mem_restrictTotalDegree (Fin N) 1 (f i)]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      ((MvPolynomial.mem_restrictTotalDegree (Fin N) 1 (MvPolynomial.X j)).mpr (by simp))
  refine ⟨MvPolynomial.aeval f p, MvPolynomial.aeval_mem_restrictTotalDegree hf hp, ?_⟩
  ext x
  let z : Fin N → ℂ := fun j ↦ (x j : ℂ)
  change MvPolynomial.eval z (MvPolynomial.aeval f p) =
    MvPolynomial.eval (fun i : Fin N ↦ ((A.mulVec x.ofLp) i : ℂ)) p
  have heval : ∀ q : MvPolynomial (Fin N) ℂ,
      MvPolynomial.eval z (MvPolynomial.aeval f q) =
        MvPolynomial.eval (fun i : Fin N ↦ MvPolynomial.eval z (f i)) q := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X q₁ i ih => simp [ih]
  have hf_eval : (fun i : Fin N ↦ MvPolynomial.eval z (f i)) =
      fun i : Fin N ↦ ((A.mulVec x.ofLp) i : ℂ) := by
    ext i
    simp only [f, z, map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
      Complex.ofReal_mul]
  rw [heval p, hf_eval]

/-- Continuous-time linear dynamical system `Φ_t(x) = exp(t A) x` on `EuclideanSpace ℝ (Fin N)`. -/
def linearFlow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 ((NormedSpace.exp (t • A)).mulVec x.ofLp)
lemma linearFlow_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    linearFlow A t x = WithLp.toLp 2 ((NormedSpace.exp (t • A)).mulVec x.ofLp) := rfl
@[simp, grind =] lemma linearFlow_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    linearFlow A t x i = ((NormedSpace.exp (t • A)).mulVec x.ofLp) i := rfl

/-- `linearFlow A` satisfies the semiflow axioms for every `A : Matrix (Fin N) (Fin N) ℝ`. -/
theorem isSemiflow_linearFlow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    IsSemiflow (linearFlow A) := by
  refine ⟨fun x ↦ ?_, fun s t _ _ x ↦ ?_⟩
  · ext i; simp [linearFlow_def, NormedSpace.exp_zero]
  · have hcomm : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
    ext i
    simp [linearFlow_def, add_smul, Matrix.exp_add_of_commute (s • A) (t • A) hcomm,
      Matrix.mulVec_mulVec]

/-- **Polynomial observables evolve linearly under continuous-time linear dynamics
(Section 2.3.1).** For any matrix `A : Matrix (Fin N) (Fin N) ℝ` and degree bound `d : ℕ`,
`polyObservableSubspace N d` is a continuous-time Koopman-invariant subspace of `linearFlow A`. -/
theorem isKoopmanInvariantSubspace_polyObservableSubspace {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (d : ℕ) :
    IsKoopmanInvariantSubspace (linearFlow A) (polyObservableSubspace N d) :=
  fun t _ g hg ↦ isDiscreteKoopmanInvariantSubspace_polyObservableSubspace
    (NormedSpace.exp (t • A)) d g hg

end PolynomialLinearSystem

section SnapshotMatrices
variable {X : Type*}

/-- Dictionary snapshot matrix $\mathbf{\Psi}_{\mathbf{x}} \in \mathbb{C}^{M \times L}$ with
$(m, l)$ entry $\psi_l(\mathbf{x}_m)$ (Sections 2.1.1, 2.2.1, and 3.1, Eqs. (2.5) and (3.5)). -/
def snapshotFeatureMatrix {M L : ℕ} (ψ : Fin L → X → ℂ) (x : Fin M → X) :
    Matrix (Fin M) (Fin L) ℂ :=
  Matrix.of fun m l ↦ ψ l (x m)
lemma snapshotFeatureMatrix_def {M L : ℕ} (ψ : Fin L → X → ℂ) (x : Fin M → X) :
    snapshotFeatureMatrix ψ x = Matrix.of fun m l ↦ ψ l (x m) := rfl
@[simp, grind =] lemma snapshotFeatureMatrix_apply {M L : ℕ} (ψ : Fin L → X → ℂ) (x : Fin M → X)
    (m : Fin M) (l : Fin L) : snapshotFeatureMatrix ψ x m l = ψ l (x m) := rfl

/-- State snapshot matrix $\mathbf{X} \in \mathbb{C}^{M \times N}$ with $(m, j)$ entry
$(\mathrm{eval}(\mathbf{x}_m))_j$ (Section 3.1, Eq. (3.5)). -/
def stateSnapshotMatrix {M N : ℕ} (eval : X → EuclideanSpace ℝ (Fin N)) (x : Fin M → X) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m j ↦ (eval (x m) j : ℂ)
lemma stateSnapshotMatrix_def {M N : ℕ} (eval : X → EuclideanSpace ℝ (Fin N)) (x : Fin M → X) :
    stateSnapshotMatrix eval x = Matrix.of fun m j ↦ (eval (x m) j : ℂ) := rfl
@[simp, grind =] lemma stateSnapshotMatrix_apply {M N : ℕ} (eval : X → EuclideanSpace ℝ (Fin N))
    (x : Fin M → X) (m : Fin M) (j : Fin N) :
    stateSnapshotMatrix eval x m j = (eval (x m) j : ℂ) := rfl

/-- First $M$ points $m \mapsto \mathbf{x}_m$ of a sequential trajectory $\mathbf{x} :
\mathrm{Fin}(M+1) \to X$. -/
def trajPrev {M : ℕ} (x : Fin (M + 1) → X) : Fin M → X := fun m ↦ x m.castSucc
lemma trajPrev_def {M : ℕ} (x : Fin (M + 1) → X) : trajPrev x = fun m ↦ x m.castSucc := rfl
@[simp, grind =] lemma trajPrev_apply {M : ℕ} (x : Fin (M + 1) → X) (m : Fin M) :
    trajPrev x m = x m.castSucc := rfl

/-- Shifted $M$ points $m \mapsto \mathbf{x}_{m+1}$ of a sequential trajectory $\mathbf{x} :
\mathrm{Fin}(M+1) \to X$. -/
def trajNext {M : ℕ} (x : Fin (M + 1) → X) : Fin M → X := fun m ↦ x m.succ
lemma trajNext_def {M : ℕ} (x : Fin (M + 1) → X) : trajNext x = fun m ↦ x m.succ := rfl
@[simp, grind =] lemma trajNext_apply {M : ℕ} (x : Fin (M + 1) → X) (m : Fin M) :
    trajNext x m = x m.succ := rfl
end SnapshotMatrices

/-! ### 4. 2D Fixed-Point Attractor Exact Solvability (Section 4.1, Eqs. (4.1)–(4.3)) -/

section FixedPointAttractor

/-- Explicit flow of $\dot{x}_1 = \mu x_1$, $\dot{x}_2 = \lambda(x_2 - x_1^2)$ on
`EuclideanSpace ℝ (Fin 2)` for $\lambda \ne 2\mu$ (Section 4.1, Eqs. (4.1)–(4.2)). -/
def fixedPointFlow (mu lam t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    Real.exp (mu * t) * x 0,
    Real.exp (lam * t) * (x 1 - (lam / (lam - 2 * mu)) * x 0 ^ 2) +
      (lam / (lam - 2 * mu)) * Real.exp (2 * mu * t) * x 0 ^ 2]
lemma fixedPointFlow_def (mu lam t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fixedPointFlow mu lam t x = WithLp.toLp 2 ![
      Real.exp (mu * t) * x 0,
      Real.exp (lam * t) * (x 1 - (lam / (lam - 2 * mu)) * x 0 ^ 2) +
        (lam / (lam - 2 * mu)) * Real.exp (2 * mu * t) * x 0 ^ 2] := rfl
@[simp, grind =] lemma fixedPointFlow_apply_zero (mu lam t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fixedPointFlow mu lam t x 0 = Real.exp (mu * t) * x 0 := rfl
@[simp, grind =] lemma fixedPointFlow_apply_one (mu lam t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fixedPointFlow mu lam t x 1 =
      Real.exp (lam * t) * (x 1 - (lam / (lam - 2 * mu)) * x 0 ^ 2) +
        (lam / (lam - 2 * mu)) * Real.exp (2 * mu * t) * x 0 ^ 2 := rfl

/-- The explicit 2D fixed-point solution `fixedPointFlow mu lam` satisfies the semiflow axioms
whenever $\lambda \ne 2\mu$. -/
theorem isSemiflow_fixedPointFlow {mu lam : ℝ} (h : lam ≠ 2 * mu) :
    IsSemiflow (fixedPointFlow mu lam) := by
  have hne : lam - 2 * mu ≠ 0 := sub_ne_zero.mpr h
  rw [isSemiflow_iff]
  refine ⟨fun x ↦ ?_, fun s t _ _ x ↦ ?_⟩
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k
    · simp only [Fin.zero_eta, fixedPointFlow_apply_zero, mul_add, Real.exp_add]; ring
    · simp only [Fin.mk_one, fixedPointFlow_apply_one, fixedPointFlow_apply_zero]
      have hsq : (Real.exp (mu * t) * x 0) ^ 2 = Real.exp (2 * mu * t) * x 0 ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      rw [hsq, show Real.exp (lam * t) * (x 1 - lam / (lam - 2 * mu) * x 0 ^ 2) +
            lam / (lam - 2 * mu) * Real.exp (2 * mu * t) * x 0 ^ 2 -
          lam / (lam - 2 * mu) * (Real.exp (2 * mu * t) * x 0 ^ 2) =
          Real.exp (lam * t) * (x 1 - lam / (lam - 2 * mu) * x 0 ^ 2) by ring,
        mul_add lam s t, mul_add (2 * mu) s t, Real.exp_add, Real.exp_add]
      field_simp
private lemma hasDerivAt_realExp_mul_const (a c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) * c) (a * (Real.exp (a * t) * c)) t := by
  have hm : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
  convert hm.exp.mul_const c using 1; ring
/-- Exact first-coordinate ODE derivative $\frac{d}{dt} x_1(t) = \mu x_1(t)$ for
$t \in \mathbb{R}$. -/
theorem hasDerivAt_fixedPointFlow_zero (mu lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fixedPointFlow mu lam s x 0)
      (mu * fixedPointFlow mu lam t x 0) t := by
  simpa only [fixedPointFlow_apply_zero] using hasDerivAt_realExp_mul_const mu (x 0) t
private lemma hasDerivAt_fixedPointFlow_sq (mu lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fixedPointFlow mu lam s x 0 ^ 2)
      ((2 * mu) * fixedPointFlow mu lam t x 0 ^ 2) t := by
  have hd := hasDerivAt_fixedPointFlow_zero mu lam x t
  convert hd.mul hd using 1 <;> [ext s; ring]
  simp [pow_two]
/-- Exact second-coordinate ODE derivative $\frac{d}{dt} x_2(t) = \lambda (x_2(t) - x_1(t)^2)$
for all $t \in \mathbb{R}$ when $\lambda \ne 2\mu$. -/
theorem hasDerivAt_fixedPointFlow_one {mu lam : ℝ} (h : lam ≠ 2 * mu)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fixedPointFlow mu lam s x 1)
      (lam * (fixedPointFlow mu lam t x 1 - fixedPointFlow mu lam t x 0 ^ 2)) t := by
  have hne : lam - 2 * mu ≠ 0 := sub_ne_zero.mpr h
  let c : ℝ := lam / (lam - 2 * mu)
  have hd := (hasDerivAt_realExp_mul_const lam (x 1 - c * x 0 ^ 2) t).add
    ((hasDerivAt_realExp_mul_const (2 * mu) (x 0 ^ 2) t).const_mul c)
  convert hd using 1
  · ext s; simp only [fixedPointFlow_apply_one, Pi.add_apply, c]; ring
  · simp only [fixedPointFlow_apply_one, fixedPointFlow_apply_zero, c]
    have hsq : (Real.exp (mu * t) * x 0) ^ 2 = Real.exp (2 * mu * t) * x 0 ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hsq]; field_simp; ring
/-- Combined exact ODE `HasDerivAt` for both coordinates of `fixedPointFlow` at all $t \in
\mathbb{R}$ when $\lambda \ne 2\mu$. -/
theorem hasDerivAt_fixedPointFlow {mu lam : ℝ} (h : lam ≠ 2 * mu)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fixedPointFlow mu lam s x 0)
      (mu * fixedPointFlow mu lam t x 0) t ∧
    HasDerivAt (fun s : ℝ ↦ fixedPointFlow mu lam s x 1)
      (lam * (fixedPointFlow mu lam t x 1 - fixedPointFlow mu lam t x 0 ^ 2)) t :=
  ⟨hasDerivAt_fixedPointFlow_zero mu lam x t, hasDerivAt_fixedPointFlow_one h x t⟩
/-- First analytic Koopman eigenfunction $\varphi_1(\mathbf{x}) = x_2 - \frac{\lambda}{\lambda -
2\mu} x_1^2$ (Section 4.1, Eq. (4.3)). -/
def fpEig₁ (mu lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((x 1 - (lam / (lam - 2 * mu)) * x 0 ^ 2 : ℝ) : ℂ)
lemma fpEig₁_def (mu lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fpEig₁ mu lam x = ((x 1 - (lam / (lam - 2 * mu)) * x 0 ^ 2 : ℝ) : ℂ) := rfl
@[simp, grind =] lemma fpEig₁_apply (mu lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fpEig₁ mu lam x = ((x 1 - (lam / (lam - 2 * mu)) * x 0 ^ 2 : ℝ) : ℂ) := rfl
/-- Second analytic Koopman eigenfunction $\varphi_2(\mathbf{x}) = x_1$ (Section 4.1, Eq. (4.3)).
-/
def fpEig₂ (x : EuclideanSpace ℝ (Fin 2)) : ℂ := (x 0 : ℂ)
lemma fpEig₂_def (x : EuclideanSpace ℝ (Fin 2)) : fpEig₂ x = (x 0 : ℂ) := rfl
@[simp, grind =] lemma fpEig₂_apply (x : EuclideanSpace ℝ (Fin 2)) : fpEig₂ x = (x 0 : ℂ) := rfl
/-- Third analytic Koopman eigenfunction $\varphi_3(\mathbf{x}) = x_1^2$ (Section 4.1, Eq. (4.3)).
-/
def fpEig₃ (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ((x 0 ^ 2 : ℝ) : ℂ)
lemma fpEig₃_def (x : EuclideanSpace ℝ (Fin 2)) : fpEig₃ x = ((x 0 ^ 2 : ℝ) : ℂ) := rfl
@[simp, grind =] lemma fpEig₃_apply (x : EuclideanSpace ℝ (Fin 2)) :
    fpEig₃ x = ((x 0 ^ 2 : ℝ) : ℂ) := rfl
private lemma continuous_fixedPointFlow_zero (mu lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun t : ℝ ↦ fixedPointFlow mu lam t x 0) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_fixedPointFlow_zero mu lam x t).continuousAt
private lemma continuous_fixedPointFlow_one {mu lam : ℝ} (h : lam ≠ 2 * mu)
    (x : EuclideanSpace ℝ (Fin 2)) : Continuous (fun t : ℝ ↦ fixedPointFlow mu lam t x 1) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_fixedPointFlow_one h x t).continuousAt
/-- Continuous forward Koopman orbits for `fpEig₁`. -/
theorem hasContinuousKoopmanOrbit_fpEig₁ {mu lam : ℝ} (h : lam ≠ 2 * mu) :
    HasContinuousKoopmanOrbit (fixedPointFlow mu lam) (fpEig₁ mu lam) :=
  hasContinuousKoopmanOrbit_iff.mpr fun x ↦
    (Complex.continuous_ofReal.comp ((continuous_fixedPointFlow_one h x).sub
      (continuous_const.mul ((continuous_fixedPointFlow_zero mu lam x).pow 2)))).continuousOn
/-- Continuous forward Koopman orbits for `fpEig₂`. -/
theorem hasContinuousKoopmanOrbit_fpEig₂ (mu lam : ℝ) :
    HasContinuousKoopmanOrbit (fixedPointFlow mu lam) fpEig₂ :=
  hasContinuousKoopmanOrbit_iff.mpr fun x ↦
    (Complex.continuous_ofReal.comp (continuous_fixedPointFlow_zero mu lam x)).continuousOn
/-- Continuous forward Koopman orbits for `fpEig₃`. -/
theorem hasContinuousKoopmanOrbit_fpEig₃ (mu lam : ℝ) :
    HasContinuousKoopmanOrbit (fixedPointFlow mu lam) fpEig₃ :=
  hasContinuousKoopmanOrbit_iff.mpr fun x ↦
    (Complex.continuous_ofReal.comp
      ((continuous_fixedPointFlow_zero mu lam x).pow 2)).continuousOn
private lemma isKoopmanGenEigenfunction_of_real_hasDerivAt {X : Type*} {Φ : ℝ → X → X}
    {f : X → ℝ} {a : ℝ} (hd : ∀ x : X, HasDerivAt (fun t : ℝ ↦ f (Φ t x)) (a * f (Φ 0 x)) 0)
    (h0 : ∀ x : X, Φ 0 x = x) :
    IsKoopmanGenEigenfunction Φ (fun x ↦ (f x : ℂ)) (a : ℂ) := by
  rw [isKoopmanGenEigenfunction_iff_forall]
  intro x
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
    ((hd x).hasDerivWithinAt (s := Ici (0 : ℝ)))
  rw [h0 x] at hc
  convert hc using 1 <;> [ext t; simp]
  rfl
/-- `fpEig₁ mu lam` is a Koopman generator eigenfunction of `fixedPointFlow mu lam` with
eigenvalue $\lambda \in \mathbb{C}$ when $\lambda \ne 2\mu$. -/
theorem isKoopmanGenEigenfunction_fpEig₁ {mu lam : ℝ} (h : lam ≠ 2 * mu) :
    IsKoopmanGenEigenfunction (fixedPointFlow mu lam) (fpEig₁ mu lam) (lam : ℂ) := by
  have hsf := isSemiflow_fixedPointFlow h
  have hne : lam - 2 * mu ≠ 0 := sub_ne_zero.mpr h
  refine isKoopmanGenEigenfunction_of_real_hasDerivAt
    (f := fun x ↦ x 1 - (lam / (lam - 2 * mu)) * x 0 ^ 2) (fun x ↦ ?_) hsf.map_zero
  have hd := (hasDerivAt_fixedPointFlow_one h x 0).sub
    ((hasDerivAt_fixedPointFlow_sq mu lam x 0).const_mul (lam / (lam - 2 * mu)))
  convert hd using 1
  simp only [hsf.map_zero]; field_simp; ring
/-- `fpEig₂` is a Koopman generator eigenfunction of `fixedPointFlow mu lam` with eigenvalue
$\mu \in \mathbb{C}$ when $\lambda \ne 2\mu$. -/
theorem isKoopmanGenEigenfunction_fpEig₂ {mu lam : ℝ} (h : lam ≠ 2 * mu) :
    IsKoopmanGenEigenfunction (fixedPointFlow mu lam) fpEig₂ (mu : ℂ) :=
  isKoopmanGenEigenfunction_of_real_hasDerivAt (f := fun x ↦ x 0)
    (fun x ↦ hasDerivAt_fixedPointFlow_zero mu lam x 0) (isSemiflow_fixedPointFlow h).map_zero
/-- `fpEig₃` is a Koopman generator eigenfunction of `fixedPointFlow mu lam` with eigenvalue
$2\mu \in \mathbb{C}$ when $\lambda \ne 2\mu$. -/
theorem isKoopmanGenEigenfunction_fpEig₃ {mu lam : ℝ} (h : lam ≠ 2 * mu) :
    IsKoopmanGenEigenfunction (fixedPointFlow mu lam) fpEig₃ ((2 * mu : ℝ) : ℂ) :=
  isKoopmanGenEigenfunction_of_real_hasDerivAt (f := fun x ↦ x 0 ^ 2)
    (fun x ↦ hasDerivAt_fixedPointFlow_sq mu lam x 0) (isSemiflow_fixedPointFlow h).map_zero

/-- Canonical 3D Koopman lifting observable $\mathbf{y}(x) = (x_1, x_2, x_1^2)$. -/
def fpLift (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ := ![x 0, x 1, x 0 ^ 2]
lemma fpLift_def (x : EuclideanSpace ℝ (Fin 2)) : fpLift x = ![x 0, x 1, x 0 ^ 2] := rfl
@[simp, grind =] lemma fpLift_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    fpLift x i = ![x 0, x 1, x 0 ^ 2] i := rfl
/-- Constant $3 \times 3$ Koopman generator matrix on $\mathbf{y}(x) = (x_1, x_2, x_1^2)$. -/
def fpMatrix (mu lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![mu, 0, 0], ![0, lam, -lam], ![0, 0, 2 * mu]]
lemma fpMatrix_def (mu lam : ℝ) :
    fpMatrix mu lam = Matrix.of ![![mu, 0, 0], ![0, lam, -lam], ![0, 0, 2 * mu]] := rfl
@[simp, grind =] lemma fpMatrix_apply (mu lam : ℝ) (i j : Fin 3) :
    fpMatrix mu lam i j = ![![mu, 0, 0], ![0, lam, -lam], ![0, 0, 2 * mu]] i j := rfl
/-- Continuous forward Koopman orbits for the 3D lifting `fpLift`. -/
theorem hasContinuousKoopmanOrbit_fpLift {mu lam : ℝ} (h : lam ≠ 2 * mu) :
    HasContinuousKoopmanOrbit (fixedPointFlow mu lam) fpLift := by
  rw [hasContinuousKoopmanOrbit_iff]
  intro x; refine (continuous_pi fun i ↦ ?_).continuousOn
  fin_cases i
  · exact continuous_fixedPointFlow_zero mu lam x
  · exact continuous_fixedPointFlow_one h x
  · exact (continuous_fixedPointFlow_zero mu lam x).pow 2
/-- Infinitesimal Koopman generator of `fpLift` is `(fpMatrix mu lam).mulVec ∘ fpLift`. -/
theorem hasKoopmanGenerator_fpLift {mu lam : ℝ} (h : lam ≠ 2 * mu) :
    HasKoopmanGenerator (fixedPointFlow mu lam) fpLift
      (fun x ↦ (fpMatrix mu lam).mulVec (fpLift x)) := by
  have hsf := isSemiflow_fixedPointFlow h
  rw [hasKoopmanGenerator_iff]; intro x; rw [hasDerivWithinAt_pi]; intro i
  fin_cases i <;> dsimp
  · rw [show (fpMatrix mu lam).mulVec (fpLift x) 0 = mu * fixedPointFlow mu lam 0 x 0 by
      rw [hsf.map_zero]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    exact (hasDerivAt_fixedPointFlow_zero mu lam x 0).hasDerivWithinAt
  · rw [show (fpMatrix mu lam).mulVec (fpLift x) 1 =
        lam * (fixedPointFlow mu lam 0 x 1 - fixedPointFlow mu lam 0 x 0 ^ 2) by
      rw [hsf.map_zero]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring]
    exact (hasDerivAt_fixedPointFlow_one h x 0).hasDerivWithinAt
  · rw [show (fpMatrix mu lam).mulVec (fpLift x) 2 =
        (2 * mu) * fixedPointFlow mu lam 0 x 0 ^ 2 by
      rw [hsf.map_zero]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    exact (hasDerivAt_fixedPointFlow_sq mu lam x 0).hasDerivWithinAt
/-- **Exact $3 \times 3$ matrix exponential lifting formula** via
`IsSemiflow.eq_exp_matrix_mulVec_of_hasKoopmanGenerator`:
$\mathbf{y}(\Phi_t(x)) = \exp(t A)\,\mathbf{y}(x)$ for all $t \ge 0$. -/
theorem fpLift_eq_exp_matrix_mulVec {mu lam : ℝ} (h : lam ≠ 2 * mu)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    fpLift (fixedPointFlow mu lam t x) =
      (NormedSpace.exp (t • fpMatrix mu lam)).mulVec (fpLift x) :=
  (isSemiflow_fixedPointFlow h).eq_exp_matrix_mulVec_of_hasKoopmanGenerator
    (hasContinuousKoopmanOrbit_fpLift h) (hasKoopmanGenerator_fpLift h) ht x
/-- The 3-dimensional span of $\{ \varphi_1, \varphi_2, \varphi_3 \}$ is an exact continuous-time
Koopman-invariant subspace of `fixedPointFlow mu lam` when $\lambda \ne 2\mu$. -/
theorem isKoopmanInvariantSubspace_fp {mu lam : ℝ} (h : lam ≠ 2 * mu) :
    IsKoopmanInvariantSubspace (fixedPointFlow mu lam)
      (Submodule.span ℂ {fpEig₁ mu lam, fpEig₂, fpEig₃}) := by
  refine isKoopmanInvariantSubspace_span_eigenfunctions (isSemiflow_fixedPointFlow h) _ ?_
  rintro g (rfl | rfl | rfl)
  · exact ⟨(lam : ℂ), hasContinuousKoopmanOrbit_fpEig₁ h, isKoopmanGenEigenfunction_fpEig₁ h⟩
  · exact ⟨(mu : ℂ), hasContinuousKoopmanOrbit_fpEig₂ mu lam, isKoopmanGenEigenfunction_fpEig₂ h⟩
  · exact ⟨((2 * mu : ℝ) : ℂ), hasContinuousKoopmanOrbit_fpEig₃ mu lam,
      isKoopmanGenEigenfunction_fpEig₃ h⟩
private lemma range_vec3_eq {α : Type*} (a b c : α) : Set.range ![a, b, c] = {a, b, c} := by
  ext y
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto
/-- Koopman mode matrix $B \in \mathbb{C}^{2 \times 3}$ reconstructing $x = (x_1, x_2)$ from
$(\varphi_1, \varphi_2, \varphi_3)$. -/
def fpModesMatrix (mu lam : ℝ) : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of ![![0, 1, 0], ![1, 0, ((lam / (lam - 2 * mu) : ℝ) : ℂ)]]
lemma fpModesMatrix_def (mu lam : ℝ) :
    fpModesMatrix mu lam =
      Matrix.of ![![0, 1, 0], ![1, 0, ((lam / (lam - 2 * mu) : ℝ) : ℂ)]] := rfl
@[simp, grind =] lemma fpModesMatrix_apply (mu lam : ℝ) (j : Fin 2) (i : Fin 3) :
    fpModesMatrix mu lam j i =
      ![![0, 1, 0], ![1, 0, ((lam / (lam - 2 * mu) : ℝ) : ℂ)]] j i := rfl
private lemma fpModesMatrix_reconstruct (mu lam : ℝ) (j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (x j : ℂ) = ∑ i : Fin 3, fpModesMatrix mu lam j i * ![fpEig₁ mu lam, fpEig₂, fpEig₃] i x := by
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- The analytic eigenfunction dictionary `![fpEig₁ mu lam, fpEig₂, fpEig₃]` spans the 2D state
space `id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` for all $\mu, \lambda \in
\mathbb{R}$. -/
theorem isStateSpanning_fp (mu lam : ℝ) :
    IsStateSpanning (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      ![fpEig₁ mu lam, fpEig₂, fpEig₃] :=
  (isStateSpanning_iff_exists_matrix _ _).mpr
    ⟨fpModesMatrix mu lam, fpModesMatrix_reconstruct mu lam⟩

/-- Explicit global linear modal expansion of `fixedPointFlow` for $t \ge 0$ obtained from
`state_linear_evolution_of_eigenbasis`. -/
theorem fixedPointFlow_modal_expansion {mu lam : ℝ} (h : lam ≠ 2 * mu)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    (fixedPointFlow mu lam t x j : ℂ) =
      ∑ i : Fin 3, fpModesMatrix mu lam j i *
        (Complex.exp (![(lam : ℂ), (mu : ℂ), ((2 * mu : ℝ) : ℂ)] i * (t : ℂ)) *
          ![fpEig₁ mu lam, fpEig₂, fpEig₃] i x) := by
  refine state_linear_evolution_of_eigenbasis (isSemiflow_fixedPointFlow h)
    (fpModesMatrix_reconstruct mu lam) ?_ ?_ ht x j <;>
    intro i <;> fin_cases i
  · exact hasContinuousKoopmanOrbit_fpEig₁ h
  · exact hasContinuousKoopmanOrbit_fpEig₂ mu lam
  · exact hasContinuousKoopmanOrbit_fpEig₃ mu lam
  · exact isKoopmanGenEigenfunction_fpEig₁ h
  · exact isKoopmanGenEigenfunction_fpEig₂ h
  · exact isKoopmanGenEigenfunction_fpEig₃ h

/-- The three observables `fpEig₁ mu lam`, `fpEig₂`, `fpEig₃` are linearly independent over
$\mathbb{C}$ for all $\mu, \lambda \in \mathbb{R}$. -/
theorem linearIndependent_fpEig (mu lam : ℝ) :
    LinearIndependent ℂ ![fpEig₁ mu lam, fpEig₂, fpEig₃] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hsum : ∀ x, a 0 * fpEig₁ mu lam x + a 1 * fpEig₂ x + a 2 * fpEig₃ x = 0 := fun x ↦ by
    simpa only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.zero_apply, add_assoc] using congrFun ha x
  have hp₁ := hsum (WithLp.toLp 2 ![0, 1])
  have hp₂ := hsum (WithLp.toLp 2 ![1, 0])
  have hp₃ := hsum (WithLp.toLp 2 ![-1, 0])
  simp only [fpEig₁_apply, fpEig₂_apply, fpEig₃_apply] at hp₁ hp₂ hp₃
  norm_num at hp₁ hp₂ hp₃
  have ha0 : a 0 = 0 := hp₁
  rw [ha0] at hp₂ hp₃
  have ha1 : a 1 = 0 :=
    (mul_eq_zero.mp (show 2 * a 1 = 0 by linear_combination hp₂ - hp₃)).resolve_left (by norm_num)
  have ha2 : a 2 = 0 := by linear_combination hp₂ - ha1
  intro i; fin_cases i <;> assumption

/-- The span of `{fpEig₁ mu lam, fpEig₂, fpEig₃}` has exact $\mathbb{C}$-dimension `3` for all
$\mu, \lambda \in \mathbb{R}$. -/
theorem finrank_span_fpEig (mu lam : ℝ) :
    Module.finrank ℂ (Submodule.span ℂ {fpEig₁ mu lam, fpEig₂, fpEig₃}) = 3 := by
  rw [← range_vec3_eq, finrank_span_eq_card (linearIndependent_fpEig mu lam), Fintype.card_fin]

/-- **Minimality of the 3D Koopman-invariant subspace (Section 4.1).** Any Koopman-invariant
subspace $G$ of `fixedPointFlow mu lam` ($\lambda \ne 0$, $\lambda \ne 2\mu$) containing both
state coordinates must contain $\mathrm{span}_{\mathbb{C}}\{\varphi_1, \varphi_2, \varphi_3\}$ and
hence satisfies $\mathrm{rank}_{\mathbb{C}}(G) \ge 3$. -/
theorem three_le_rank_of_isKoopmanInvariantSubspace_of_mem_coords {mu lam : ℝ}
    (hlam : lam ≠ 0) (h : lam ≠ 2 * mu) {G : Submodule ℂ (EuclideanSpace ℝ (Fin 2) → ℂ)}
    (hG : IsKoopmanInvariantSubspace (fixedPointFlow mu lam) G)
    (hx₀ : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℂ)) ∈ G)
    (hx₁ : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℂ)) ∈ G) :
    Submodule.span ℂ {fpEig₁ mu lam, fpEig₂, fpEig₃} ≤ G ∧ 3 ≤ Module.rank ℂ G := by
  have hne : lam - 2 * mu ≠ 0 := sub_ne_zero.mpr h
  have hexp_ne : Real.exp (2 * mu * 1) - Real.exp (lam * 1) ≠ 0 := fun heq ↦
    h (by linarith [Real.exp_injective (sub_eq_zero.mp heq)])
  let α : ℂ := ((lam / (lam - 2 * mu) * (Real.exp (2 * mu * 1) - Real.exp (lam * 1)) : ℝ) : ℂ)
  have hα_ne : α ≠ 0 := by
    simp only [α, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, div_eq_zero_iff]
    exact fun h0 ↦ h0.elim (fun h1 ↦ h1.elim hlam hne) hexp_ne
  have hdiff_mem : koopmanOp (fixedPointFlow mu lam) 1 (fun x ↦ (x 1 : ℂ)) -
      ((Real.exp (lam * 1) : ℝ) : ℂ) • (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℂ)) ∈ G :=
    G.sub_mem (hG zero_le_one _ hx₁) (G.smul_mem _ hx₁)
  have hdiff_eq : koopmanOp (fixedPointFlow mu lam) 1 (fun x ↦ (x 1 : ℂ)) -
      ((Real.exp (lam * 1) : ℝ) : ℂ) • (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℂ)) =
      α • fpEig₃ := by
    ext x
    simp only [Pi.sub_apply, koopmanOp_apply, fixedPointFlow_apply_one, Pi.smul_apply, smul_eq_mul,
      fpEig₃_apply, α, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_inj]
    ring
  have hfp₃ : fpEig₃ ∈ G := by
    rw [hdiff_eq] at hdiff_mem
    simpa [smul_smul, inv_mul_cancel₀ hα_ne] using G.smul_mem α⁻¹ hdiff_mem
  have hfp₁ : fpEig₁ mu lam ∈ G := by
    have hsub := G.sub_mem hx₁ (G.smul_mem ((lam / (lam - 2 * mu) : ℝ) : ℂ) hfp₃)
    convert hsub using 1; ext x; simp [fpEig₁_apply, fpEig₃_apply]
  have hle : Submodule.span ℂ {fpEig₁ mu lam, fpEig₂, fpEig₃} ≤ G := by
    rw [Submodule.span_le]; rintro g (rfl | rfl | rfl) <;> assumption
  have : Module.Finite ℂ (Submodule.span ℂ {fpEig₁ mu lam, fpEig₂, fpEig₃}) :=
    FiniteDimensional.span_of_finite ℂ (by simp)
  have hrank_span :
      (3 : Cardinal) ≤ Module.rank ℂ (Submodule.span ℂ {fpEig₁ mu lam, fpEig₂, fpEig₃}) := by
    rw [← Module.finrank_eq_rank, finrank_span_fpEig mu lam]; norm_num
  exact ⟨hle, hrank_span.trans (Submodule.rank_mono hle)⟩

/-- Verification of the concrete paper parameters $\mu = -1/20$, $\lambda = -1$
(Sections 4.1 and 4.1.1, Eq. (4.3)): $\lambda \ne 2\mu$, exact generator eigenvalues $-1$, $-1/20$,
$-1/10$, redundant cubic product eigenfunction `fpEig₂ * fpEig₃` with eigenvalue $-3/20$ outside the
minimal 3D span, and joint nonvanishing at $(1, 1)$. -/
theorem paper_fp_parameters_witness :
    ((-1 : ℝ) ≠ 2 * (-1 / 20 : ℝ)) ∧
    IsKoopmanGenEigenfunction (fixedPointFlow (-1 / 20) (-1))
      (fpEig₁ (-1 / 20) (-1)) (-1 : ℂ) ∧
    IsKoopmanGenEigenfunction (fixedPointFlow (-1 / 20) (-1)) fpEig₂ (-1 / 20 : ℂ) ∧
    IsKoopmanGenEigenfunction (fixedPointFlow (-1 / 20) (-1)) fpEig₃ (-1 / 10 : ℂ) ∧
    IsKoopmanGenEigenfunction (fixedPointFlow (-1 / 20) (-1)) (fpEig₂ * fpEig₃) (-3 / 20 : ℂ) ∧
    (fpEig₂ * fpEig₃) ∉ Submodule.span ℂ {fpEig₁ (-1 / 20) (-1), fpEig₂, fpEig₃} ∧
    (let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1];
      fpEig₁ (-1 / 20) (-1) x₀ ≠ 0 ∧ fpEig₂ x₀ ≠ 0 ∧ fpEig₃ x₀ ≠ 0) := by
  have hne : (-1 : ℝ) ≠ 2 * (-1 / 20 : ℝ) := by norm_num
  have hsf := isSemiflow_fixedPointFlow hne
  have he1 : IsKoopmanGenEigenfunction (fixedPointFlow (-1 / 20) (-1))
      (fpEig₁ (-1 / 20) (-1)) (-1 : ℂ) := by simpa using isKoopmanGenEigenfunction_fpEig₁ hne
  have he2 : IsKoopmanGenEigenfunction (fixedPointFlow (-1 / 20) (-1))
      fpEig₂ (-1 / 20 : ℂ) := by simpa using isKoopmanGenEigenfunction_fpEig₂ hne
  have he3 : IsKoopmanGenEigenfunction (fixedPointFlow (-1 / 20) (-1))
      fpEig₃ (-1 / 10 : ℂ) := by
    simpa only [show ((2 * (-1 / 20 : ℝ) : ℝ) : ℂ) = (-1 / 10 : ℂ) by norm_num] using
      isKoopmanGenEigenfunction_fpEig₃ hne
  have he23 : IsKoopmanGenEigenfunction (fixedPointFlow (-1 / 20) (-1))
      (fpEig₂ * fpEig₃) (-3 / 20 : ℂ) := by
    have hmul := hsf.isKoopmanGenEigenfunction_mul he2 he3
    rwa [show (-1 / 20 : ℂ) + (-1 / 10 : ℂ) = (-3 / 20 : ℂ) by norm_num] at hmul
  have hnot : (fpEig₂ * fpEig₃) ∉ Submodule.span ℂ {fpEig₁ (-1 / 20) (-1), fpEig₂, fpEig₃} := by
    intro hmem
    rw [← range_vec3_eq, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
        c 0 * fpEig₁ (-1 / 20) (-1) x + c 1 * fpEig₂ x + c 2 * fpEig₃ x =
          (fpEig₂ * fpEig₃) x := fun x ↦ by
      simpa only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, add_assoc] using congrFun hc x
    have h0 := hpt (WithLp.toLp 2 ![0, 1]); have h1 := hpt (WithLp.toLp 2 ![1, 0])
    have hm1 := hpt (WithLp.toLp 2 ![-1, 0]); have h2 := hpt (WithLp.toLp 2 ![2, 0])
    simp only [fpEig₁_apply, fpEig₂_apply, fpEig₃_apply, Pi.mul_apply] at h0 h1 hm1 h2
    norm_num at h0 h1 hm1 h2
    rw [h0] at h1 hm1 h2
    have hcontra : (6 : ℂ) = 0 := by linear_combination -h2 + 3 * h1 + hm1
    norm_num at hcontra
  refine ⟨hne, he1, he2, he3, he23, hnot, ?_⟩
  change fpEig₁ (-1 / 20) (-1) (WithLp.toLp 2 ![1, 1]) ≠ 0 ∧
    fpEig₂ (WithLp.toLp 2 ![1, 1]) ≠ 0 ∧ fpEig₃ (WithLp.toLp 2 ![1, 1]) ≠ 0
  simp only [fpEig₁_apply, fpEig₂_apply, fpEig₃_apply, ne_eq, Complex.ofReal_eq_zero]
  norm_num

end FixedPointAttractor
end Papers.arxiv_2002_10637
