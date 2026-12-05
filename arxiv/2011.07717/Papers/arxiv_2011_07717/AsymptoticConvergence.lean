module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, "Emergent
   behaviors in group ring flocks", arXiv:2011.07717 (v1), https://arxiv.org/abs/2011.07717.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2011_07717.GroupRingModel

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Asymptotic Convergence to the Equilibrium Manifold

Order-parameter and Lyapunov-functional dissipation theory and LaSalle asymptotic convergence for
the first-order aggregation model on a group `⋆`-algebra `MonoidAlgebra 𝕂 G` over `𝕂 = ℝ` or `ℂ`
(`[RCLike 𝕂]`):
- Ensemble order parameter `Papers.arxiv_2011_07717.orderParameter` (`R(X) = ‖flockCentroid X‖`)
  and pairwise-dispersion Lyapunov functional `Papers.arxiv_2011_07717.lyapunovFunctional`
  (`V(X) = (N ^ 2)⁻¹ * ∑ i, ∑ j, ‖X i - X j‖ ^ 2`), together with their inner-product expansions,
  unit-sphere bounds `0 ≤ R ≤ 1`, and identity `V = 2 - 2 * R ^ 2`.
- Exact orbital derivative identities along `Papers.arxiv_2011_07717.IsFlockSolution` for the
  pairwise Frobenius inner-product sum, `orderParameter X ^ 2`, and `lyapunovFunctional X`,
  establishing dissipation of `V` for positive coupling `0 < κ`, monotonicity `Antitone (V ∘ X)`,
  and existence of the asymptotic limit `lim_{t → ∞} V(X(t)) = V_∞`.
- Sharpness disproof `Papers.arxiv_2011_07717.not_tendsto_infDist_equilibriumSet_of_kappa_zero`
  refuting convergence to `equilibriumSet` at `κ = 0` on `ℝ[ℤ₃]`, the repaired LaSalle convergence
  theorem `Papers.arxiv_2011_07717.tendsto_infDist_equilibriumSet_zero` for `0 < κ` over finite
  groups, and a joint non-abelian intended-domain witness
  `Papers.arxiv_2011_07717.permFin3_flock_convergence_witness` on `ℂ[S₃]`.

## Main declarations

- `Papers.arxiv_2011_07717.orderParameter`, `Papers.arxiv_2011_07717.orderParameter_def`,
  `Papers.arxiv_2011_07717.orderParameter_nonneg`,
  `Papers.arxiv_2011_07717.orderParameter_sq_eq_norm_sq`,
  `Papers.arxiv_2011_07717.orderParameter_sq_eq_sum`,
  `Papers.arxiv_2011_07717.orderParameter_sq_eq_sum_re`,
  `Papers.arxiv_2011_07717.orderParameter_le_one`.
- `Papers.arxiv_2011_07717.lyapunovFunctional`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_def`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_nonneg`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_eq_sum_sub_inner`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_eq_sum_sub_inner_re`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_eq_two_sub_two_sq`.
- `Papers.arxiv_2011_07717.hasDerivAt_sum_inner`,
  `Papers.arxiv_2011_07717.hasDerivAt_orderParameter_sq`,
  `Papers.arxiv_2011_07717.hasDerivAt_lyapunovFunctional`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_deriv_nonpos`.
- `Papers.arxiv_2011_07717.antitone_lyapunovFunctional`,
  `Papers.arxiv_2011_07717.exists_tendsto_lyapunovFunctional`.
- `Papers.arxiv_2011_07717.not_tendsto_infDist_equilibriumSet_of_kappa_zero`,
  `Papers.arxiv_2011_07717.tendsto_infDist_equilibriumSet_zero`,
  `Papers.arxiv_2011_07717.permFin3_flock_convergence_witness`.

## Source correspondence

- Source file: `GR.tex`.
- Section 3.1, Eq. (3.3), Eq. (3.4): `Papers.arxiv_2011_07717.orderParameter`,
  `Papers.arxiv_2011_07717.orderParameter_def`, `Papers.arxiv_2011_07717.orderParameter_nonneg`,
  `Papers.arxiv_2011_07717.orderParameter_sq_eq_norm_sq`,
  `Papers.arxiv_2011_07717.orderParameter_sq_eq_sum`,
  `Papers.arxiv_2011_07717.orderParameter_sq_eq_sum_re`,
  `Papers.arxiv_2011_07717.orderParameter_le_one`, `Papers.arxiv_2011_07717.lyapunovFunctional`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_def`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_nonneg`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_eq_sum_sub_inner`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_eq_sum_sub_inner_re`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_eq_two_sub_two_sq`.
- Lemma 3.1, Eq. (3.5), Eq. (3.6): `Papers.arxiv_2011_07717.hasDerivAt_sum_inner`,
  `Papers.arxiv_2011_07717.hasDerivAt_orderParameter_sq`,
  `Papers.arxiv_2011_07717.hasDerivAt_lyapunovFunctional`,
  `Papers.arxiv_2011_07717.lyapunovFunctional_deriv_nonpos`.
- Remark 3.1(1): `Papers.arxiv_2011_07717.antitone_lyapunovFunctional`,
  `Papers.arxiv_2011_07717.exists_tendsto_lyapunovFunctional`.
- Theorem 3.1: `Papers.arxiv_2011_07717.not_tendsto_infDist_equilibriumSet_of_kappa_zero`,
  `Papers.arxiv_2011_07717.tendsto_infDist_equilibriumSet_zero`,
  `Papers.arxiv_2011_07717.permFin3_flock_convergence_witness`.

## Formalization notes

- Theorem 3.1 (`GR.tex`, lines 496–503) omits the strict
  positivity hypothesis `κ > 0` on the coupling constant, whereas Section 1 (line 126) permits any
  nonnegative `κ ≥ 0` and the proof (line 506) invokes Lemma 3.1 (`κ > 0`) to identify the
  zero-dissipation locus with `commutatorEquilibriumSet`. For `κ = 0`, the vector field vanishes
  identically and every constant trajectory solves the system, so any unit-norm initial ensemble
  outside the closed set `equilibriumSet` remains at a positive constant distance forever; this is
  proved on `ℝ[ℤ₃]` (`N = 2`) in
  `Papers.arxiv_2011_07717.not_tendsto_infDist_equilibriumSet_of_kappa_zero`, and the sharp
  repaired theorem for `0 < κ` is proved in
  `Papers.arxiv_2011_07717.tendsto_infDist_equilibriumSet_zero`.
-/

public section

open scoped GroupStarAlgebra

namespace Papers.arxiv_2011_07717

open MonoidAlgebra

/-! ### Order parameter and pairwise-dispersion Lyapunov functional -/

noncomputable section OrderParameterAndLyapunov

section GeneralN

variable {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ}

/-- Ensemble order parameter `R(X) = ‖flockCentroid X‖` measuring the Frobenius norm of the
centroid in `MonoidAlgebra 𝕂 G`. -/
def orderParameter (X : FlockEnsemble 𝕂 G N) : ℝ :=
  ‖flockCentroid X‖

/-- Definitional formula for `Papers.arxiv_2011_07717.orderParameter`. -/
theorem orderParameter_def (X : FlockEnsemble 𝕂 G N) :
    orderParameter X = ‖flockCentroid X‖ := (rfl)

@[simp, grind =]
theorem orderParameter_zero : orderParameter (0 : FlockEnsemble 𝕂 G N) = 0 := by
  simp [orderParameter_def, flockCentroid_def]

/-- Nonnegativity `0 ≤ orderParameter X` of the ensemble order parameter. -/
theorem orderParameter_nonneg (X : FlockEnsemble 𝕂 G N) : 0 ≤ orderParameter X :=
  norm_nonneg _

/-- Squared order parameter `orderParameter X ^ 2 = ‖flockCentroid X‖ ^ 2`. -/
theorem orderParameter_sq_eq_norm_sq (X : FlockEnsemble 𝕂 G N) :
    orderParameter X ^ 2 = ‖flockCentroid X‖ ^ 2 := (rfl)

/-- Pairwise-dispersion Lyapunov functional
`V(X) = ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, ‖X i - X j‖ ^ 2` on `FlockEnsemble 𝕂 G N`. -/
def lyapunovFunctional (X : FlockEnsemble 𝕂 G N) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ‖X.ofLp i - X.ofLp j‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2011_07717.lyapunovFunctional`. -/
theorem lyapunovFunctional_def (X : FlockEnsemble 𝕂 G N) :
    lyapunovFunctional X =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ‖X.ofLp i - X.ofLp j‖ ^ 2 := (rfl)

@[simp, grind =]
theorem lyapunovFunctional_zero : lyapunovFunctional (0 : FlockEnsemble 𝕂 G N) = 0 := by
  simp [lyapunovFunctional_def]

@[simp]
theorem lyapunovFunctional_const (x : MonoidAlgebra 𝕂 G) :
    lyapunovFunctional (WithLp.toLp 2 fun _ : Fin N ↦ x) = 0 := by
  simp [lyapunovFunctional_def]

/-- Nonnegativity `0 ≤ lyapunovFunctional X` of the pairwise-dispersion functional. -/
theorem lyapunovFunctional_nonneg (X : FlockEnsemble 𝕂 G N) : 0 ≤ lyapunovFunctional X := by
  rw [lyapunovFunctional_def]
  positivity

private lemma norm_sub_sq_eq_two_sub_re_inner {u v : MonoidAlgebra 𝕂 G} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 2 - RCLike.re (inner 𝕂 u v) - RCLike.re (inner 𝕂 v u) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕂), inner_sub_left, inner_sub_right,
    inner_sub_right, map_sub, map_sub, map_sub, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕂),
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕂), hu, hv]
  ring

private lemma ofReal_norm_sub_sq_eq_two_sub_inner {u v : MonoidAlgebra 𝕂 G} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) :
    (‖u - v‖ : 𝕂) ^ 2 = 2 - inner 𝕂 u v - inner 𝕂 v u := by
  rw [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕂), inner_sub_left, inner_sub_right,
    inner_sub_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv]
  push_cast
  ring

/-- Real inner-product expansion of `lyapunovFunctional X` for a unit-norm ensemble `X`. -/
theorem lyapunovFunctional_eq_sum_sub_inner_re {X : FlockEnsemble 𝕂 G N}
    (hX : ∀ i : Fin N, ‖X.ofLp i‖ = 1) :
    lyapunovFunctional X =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (2 - RCLike.re (inner 𝕂 (X.ofLp i) (X.ofLp j)) -
          RCLike.re (inner 𝕂 (X.ofLp j) (X.ofLp i))) := by
  rw [lyapunovFunctional_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ norm_sub_sq_eq_two_sub_re_inner (hX i) (hX j)

/-- `𝕂`-valued inner-product expansion of `lyapunovFunctional X` for a unit-norm ensemble `X`. -/
theorem lyapunovFunctional_eq_sum_sub_inner {X : FlockEnsemble 𝕂 G N}
    (hX : ∀ i : Fin N, ‖X.ofLp i‖ = 1) :
    (lyapunovFunctional X : 𝕂) =
      ((N : 𝕂) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (2 - inner 𝕂 (X.ofLp i) (X.ofLp j) - inner 𝕂 (X.ofLp j) (X.ofLp i)) := by
  rw [lyapunovFunctional_def]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ofReal_norm_sub_sq_eq_two_sub_inner (hX i) (hX j)

/-- Over `𝕂`, the squared order parameter expands as
`((N : 𝕂) ^ 2)⁻¹ * ∑ i, ∑ j, inner 𝕂 (X i) (X j)`. -/
theorem orderParameter_sq_eq_sum (X : FlockEnsemble 𝕂 G N) :
    (orderParameter X ^ 2 : 𝕂) =
      ((N : 𝕂) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, inner 𝕂 (X.ofLp i) (X.ofLp j) := by
  rw [orderParameter_def, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕂), flockCentroid_def,
    ← algebraMap_smul 𝕂 (N : ℝ)⁻¹, inner_smul_left, inner_smul_right]
  have hsum : inner 𝕂 (∑ i : Fin N, X.ofLp i) (∑ j : Fin N, X.ofLp j) =
      ∑ i : Fin N, ∑ j : Fin N, inner 𝕂 (X.ofLp i) (X.ofLp j) := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  rw [hsum]
  change starRingEnd 𝕂 (((N : ℝ)⁻¹ : ℝ) : 𝕂) *
      ((((N : ℝ)⁻¹ : ℝ) : 𝕂) * ∑ i : Fin N, ∑ j : Fin N, inner 𝕂 (X.ofLp i) (X.ofLp j)) = _
  rw [RCLike.conj_ofReal, ← mul_assoc]
  congr 1
  push_cast
  ring

/-- Real pairwise inner-product expansion of the squared order parameter:
`orderParameter X ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, re ⟪X i, X j⟫`. -/
theorem orderParameter_sq_eq_sum_re (X : FlockEnsemble 𝕂 G N) :
    orderParameter X ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, RCLike.re (inner 𝕂 (X.ofLp i) (X.ofLp j)) := by
  have hK := congrArg RCLike.re (orderParameter_sq_eq_sum X)
  have hcast : (((N : 𝕂) ^ 2)⁻¹ : 𝕂) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : 𝕂) := by push_cast; rfl
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re, hcast, RCLike.re_ofReal_mul, map_sum] at hK
  rw [hK]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ map_sum RCLike.re _ _

end GeneralN

section NeZeroN

variable {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ} [NeZero N]

@[simp]
theorem orderParameter_const (x : MonoidAlgebra 𝕂 G) :
    orderParameter (WithLp.toLp 2 fun _ : Fin N ↦ x) = ‖x‖ := by
  rw [orderParameter_def, flockCentroid_const]

/-- For any unit-norm ensemble (`∀ i, ‖X i‖ = 1`), the order parameter satisfies
`orderParameter X ≤ 1`. -/
theorem orderParameter_le_one {X : FlockEnsemble 𝕂 G N} (hX : ∀ i : Fin N, ‖X.ofLp i‖ = 1) :
    orderParameter X ≤ 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [orderParameter_def]
  refine (norm_flockCentroid_le X).trans ?_
  simp [hX, inv_mul_cancel₀ hN]

/-- On unit-norm ensembles, `lyapunovFunctional X = 2 - 2 * orderParameter X ^ 2`. -/
theorem lyapunovFunctional_eq_two_sub_two_sq {X : FlockEnsemble 𝕂 G N}
    (hX : ∀ i : Fin N, ‖X.ofLp i‖ = 1) :
    lyapunovFunctional X = 2 - 2 * orderParameter X ^ 2 := by
  have hN : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [lyapunovFunctional_eq_sum_sub_inner_re hX, orderParameter_sq_eq_sum_re]
  have hsplit :
      ∑ i : Fin N, ∑ j : Fin N,
          (2 - RCLike.re (inner 𝕂 (X.ofLp i) (X.ofLp j)) -
            RCLike.re (inner 𝕂 (X.ofLp j) (X.ofLp i))) =
        2 * (N : ℝ) ^ 2 -
          2 * ∑ i : Fin N, ∑ j : Fin N, RCLike.re (inner 𝕂 (X.ofLp i) (X.ofLp j)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_comm (f := fun i j : Fin N ↦ RCLike.re (inner 𝕂 (X.ofLp j) (X.ofLp i)))]
    ring
  rw [hsplit]
  linear_combination 2 * inv_mul_cancel₀ hN

end NeZeroN

end OrderParameterAndLyapunov

/-! ### Orbital derivatives and Lyapunov dissipation -/

section LyapunovDissipation

variable {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ}

private lemma two_mul_re_inner_mul_star_mul_sub (c x : MonoidAlgebra 𝕂 G) :
    2 * RCLike.re (inner 𝕂 c (c * star x * x - x * star c * x)) =
      ‖c * star x - x * star c‖ ^ 2 := by
  let v : MonoidAlgebra 𝕂 G := c * star x * x - x * star c * x
  let w : MonoidAlgebra 𝕂 G := c * star x - x * star c
  have hinner_eq : inner 𝕂 c v + inner 𝕂 v c = inner 𝕂 w w := by
    rw [frobenius_inner_eq_groupTrace, frobenius_inner_eq_groupTrace,
      frobenius_inner_eq_groupTrace]
    dsimp [v, w]
    have h1 : star c * (c * star x * x - x * star c * x) =
        star c * c * star x * x - star c * x * star c * x := by
      rw [mul_sub]
      simp only [mul_assoc]
    have h2 : star (c * star x * x - x * star c * x) * c =
        star x * x * star c * c - star x * c * star x * c := by
      simp only [star_sub, star_mul, star_star, sub_mul, mul_assoc]
    have h3 : star (c * star x - x * star c) * (c * star x - x * star c) =
        x * (star c * c * star x) + c * (star x * x * star c) -
          x * (star c * x * star c) - c * (star x * c * star x) := by
      simp only [star_sub, star_mul, star_star]
      noncomm_ring
    rw [h1, h2, h3, map_sub, map_sub, map_sub, map_sub, map_add]
    rw [groupTrace_mul_comm x (star c * c * star x),
      groupTrace_mul_comm c (star x * x * star c),
      groupTrace_mul_comm x (star c * x * star c),
      groupTrace_mul_comm c (star x * c * star x)]
    simp only [mul_assoc]
    ring
  have hre : 2 * RCLike.re (inner 𝕂 c v) = RCLike.re (inner 𝕂 c v + inner 𝕂 v c) := by
    rw [map_add, ← inner_conj_symm c v, RCLike.conj_re, two_mul]
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕂), ← hinner_eq, ← hre]

private lemma hasDerivAt_flockCentroid {κ : ℝ} {X : ℝ → FlockEnsemble 𝕂 G N}
    (hX : IsFlockSolution κ X) (t : ℝ) :
    HasDerivAt (fun s ↦ flockCentroid (X s))
      ((N : ℝ)⁻¹ • ∑ i : Fin N, (flockVectorField κ (X t)).ofLp i) t := by
  have hfun : (fun s ↦ flockCentroid (X s)) = fun s ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, (X s).ofLp i :=
    funext fun s ↦ flockCentroid_def (X s)
  rw [hfun]
  exact (HasDerivAt.fun_sum fun i _ ↦
    (isFlockSolution_iff_componentwise κ X).mp hX i t).const_smul (N : ℝ)⁻¹

/-- Along any solution `IsFlockSolution κ X`, the squared order parameter satisfies
`d/dt (orderParameter (X t) ^ 2) = (κ / N) * ∑ i, ‖x^c (x^i)* - x^i (x^c)*‖ ^ 2`. -/
theorem hasDerivAt_orderParameter_sq {κ : ℝ} {X : ℝ → FlockEnsemble 𝕂 G N}
    (hX : IsFlockSolution κ X) (t : ℝ) :
    HasDerivAt (fun s ↦ orderParameter (X s) ^ 2)
      ((κ / (N : ℝ)) * ∑ i : Fin N,
        ‖flockCentroid (X t) * star ((X t).ofLp i) -
          (X t).ofLp i * star (flockCentroid (X t))‖ ^ 2) t := by
  let f : ℝ → MonoidAlgebra 𝕂 G := fun s ↦ flockCentroid (X s)
  let f' : MonoidAlgebra 𝕂 G := (N : ℝ)⁻¹ • ∑ i : Fin N, (flockVectorField κ (X t)).ofLp i
  have hf : HasDerivAt f f' t := hasDerivAt_flockCentroid hX t
  have hnorm_sq : HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * RCLike.re (inner 𝕂 (f t) f')) t := by
    convert (RCLike.reCLM (K := 𝕂)).hasFDerivAt.comp_hasDerivAt t (hf.inner 𝕂 hf) using 1
    · ext s; exact InnerProductSpace.norm_sq_eq_re_inner (f s)
    · change 2 * RCLike.re (inner 𝕂 (f t) f') = RCLike.re (inner 𝕂 (f t) f' + inner 𝕂 f' (f t))
      rw [map_add, ← inner_conj_symm (f t) f', RCLike.conj_re, two_mul]
  have hd_eq : 2 * RCLike.re (inner 𝕂 (f t) f') =
      (κ / (N : ℝ)) * ∑ i : Fin N,
        ‖flockCentroid (X t) * star ((X t).ofLp i) -
          (X t).ofLp i * star (flockCentroid (X t))‖ ^ 2 := by
    dsimp [f, f']
    rw [← algebraMap_smul 𝕂 (N : ℝ)⁻¹, inner_smul_right, RCLike.re_ofReal_mul, inner_sum, map_sum]
    have hterm : ∀ i : Fin N,
        RCLike.re (inner 𝕂 (flockCentroid (X t)) ((flockVectorField κ (X t)).ofLp i)) =
          (κ / 2) * ‖flockCentroid (X t) * star ((X t).ofLp i) -
            (X t).ofLp i * star (flockCentroid (X t))‖ ^ 2 := fun i ↦ by
      rw [flockVectorField_apply, ← algebraMap_smul 𝕂 κ, inner_smul_right, RCLike.re_ofReal_mul,
        ← two_mul_re_inner_mul_star_mul_sub]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  have hfun : (fun s ↦ orderParameter (X s) ^ 2) = fun s ↦ ‖f s‖ ^ 2 :=
    funext fun s ↦ orderParameter_sq_eq_norm_sq (X s)
  rw [hfun, ← hd_eq]
  exact hnorm_sq

/-- Along any solution `IsFlockSolution κ X`, the `𝕂`-valued pairwise inner-product sum satisfies
`d/dt ∑ i, ∑ j, ⟪X t i, X t j⟫ = N * κ * ∑ i, ‖x^c (x^i)* - x^i (x^c)*‖ ^ 2`. -/
theorem hasDerivAt_sum_inner [NeZero N] {κ : ℝ} {X : ℝ → FlockEnsemble 𝕂 G N}
    (hX : IsFlockSolution κ X) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, inner 𝕂 ((X s).ofLp i) ((X s).ofLp j))
      ((((N : ℝ) * κ * ∑ i : Fin N,
        ‖flockCentroid (X t) * star ((X t).ofLp i) -
          (X t).ofLp i * star (flockCentroid (X t))‖ ^ 2 : ℝ) : 𝕂)) t := by
  have hN : (N : 𝕂) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hfun : (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, inner 𝕂 ((X s).ofLp i) ((X s).ofLp j)) =
      fun s ↦ (RCLike.ofRealCLM (K := 𝕂)) ((N : ℝ) ^ 2 * orderParameter (X s) ^ 2) := by
    ext s
    have hsq := orderParameter_sq_eq_sum (X s)
    have hmul := congrArg ((N : 𝕂) ^ 2 * ·) hsq
    dsimp at hmul
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at hmul
    rw [← hmul]
    change _ = (((N : ℝ) ^ 2 * orderParameter (X s) ^ 2 : ℝ) : 𝕂)
    push_cast
    rfl
  rw [hfun]
  refine ((RCLike.ofRealCLM (K := 𝕂)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_orderParameter_sq hX t).const_mul ((N : ℝ) ^ 2))).congr_deriv ?_
  exact congrArg (RCLike.ofRealCLM (K := 𝕂)) (by field_simp [hN_real])

/-- Along any unit-norm solution `IsFlockSolution κ X` (`∀ i, ‖X 0 i‖ = 1`), the Lyapunov
functional satisfies
`d/dt (lyapunovFunctional (X t)) = -(2 * κ / N) * ∑ i, ‖x^c (x^i)* - x^i (x^c)*‖ ^ 2`. -/
theorem hasDerivAt_lyapunovFunctional [NeZero N] {κ : ℝ} {X : ℝ → FlockEnsemble 𝕂 G N}
    (hX : IsFlockSolution κ X) (h0 : ∀ i : Fin N, ‖(X 0).ofLp i‖ = 1) (t : ℝ) :
    HasDerivAt (fun s ↦ lyapunovFunctional (X s))
      (-(2 * κ / (N : ℝ)) * ∑ i : Fin N,
        ‖flockCentroid (X t) * star ((X t).ofLp i) -
          (X t).ofLp i * star (flockCentroid (X t))‖ ^ 2) t := by
  have hfun : (fun s ↦ lyapunovFunctional (X s)) = fun s ↦ 2 - 2 * orderParameter (X s) ^ 2 :=
    funext fun s ↦ lyapunovFunctional_eq_two_sub_two_sq (unit_norm_of_isFlockSolution hX h0 s)
  rw [hfun]
  convert ((hasDerivAt_const t (2 : ℝ)).sub
    ((hasDerivAt_orderParameter_sq hX t).const_mul 2)) using 1
  ring

/-- Lyapunov dissipation identity and nonpositivity bound: for `0 < κ` and unit-norm initial data,
`lyapunovFunctional ∘ X` has derivative `-(2 * κ / N) * ∑ i, ‖x^c (x^i)* - x^i (x^c)*‖ ^ 2 ≤ 0`
at every time `t : ℝ`. -/
theorem lyapunovFunctional_deriv_nonpos [NeZero N] {κ : ℝ} {X : ℝ → FlockEnsemble 𝕂 G N}
    (hκ : 0 < κ) (hX : IsFlockSolution κ X) (h0 : ∀ i : Fin N, ‖(X 0).ofLp i‖ = 1) (t : ℝ) :
    HasDerivAt (fun s ↦ lyapunovFunctional (X s))
      (-(2 * κ / (N : ℝ)) * ∑ i : Fin N,
        ‖flockCentroid (X t) * star ((X t).ofLp i) -
          (X t).ofLp i * star (flockCentroid (X t))‖ ^ 2) t ∧
      -(2 * κ / (N : ℝ)) * ∑ i : Fin N,
        ‖flockCentroid (X t) * star ((X t).ofLp i) -
          (X t).ofLp i * star (flockCentroid (X t))‖ ^ 2 ≤ 0 := by
  refine ⟨hasDerivAt_lyapunovFunctional hX h0 t, ?_⟩
  have hpos : 0 ≤ (2 * κ / (N : ℝ)) * ∑ i : Fin N,
      ‖flockCentroid (X t) * star ((X t).ofLp i) -
        (X t).ofLp i * star (flockCentroid (X t))‖ ^ 2 := by positivity
  linarith

/-- For `0 ≤ κ` and unit-norm initial data, `t ↦ lyapunovFunctional (X t)` is antitone on `ℝ`. -/
theorem antitone_lyapunovFunctional [NeZero N] {κ : ℝ} {X : ℝ → FlockEnsemble 𝕂 G N}
    (hκ : 0 ≤ κ) (hX : IsFlockSolution κ X) (h0 : ∀ i : Fin N, ‖(X 0).ofLp i‖ = 1) :
    Antitone (fun t ↦ lyapunovFunctional (X t)) := by
  refine antitone_of_deriv_nonpos
    (fun s ↦ (hasDerivAt_lyapunovFunctional hX h0 s).differentiableAt) fun s ↦ ?_
  rw [(hasDerivAt_lyapunovFunctional hX h0 s).deriv]
  have hpos : 0 ≤ (2 * κ / (N : ℝ)) * ∑ i : Fin N,
      ‖flockCentroid (X s) * star ((X s).ofLp i) -
        (X s).ofLp i * star (flockCentroid (X s))‖ ^ 2 := by positivity
  linarith

/-- For `0 ≤ κ` and unit-norm initial data, `lyapunovFunctional (X t)` converges to a finite
nonnegative limit `V_inf` as `t → +∞`. -/
theorem exists_tendsto_lyapunovFunctional [NeZero N] {κ : ℝ} {X : ℝ → FlockEnsemble 𝕂 G N}
    (hκ : 0 ≤ κ) (hX : IsFlockSolution κ X) (h0 : ∀ i : Fin N, ‖(X 0).ofLp i‖ = 1) :
    ∃ V_inf : ℝ, Filter.Tendsto (fun t ↦ lyapunovFunctional (X t)) Filter.atTop (nhds V_inf) := by
  have hanti := antitone_lyapunovFunctional hκ hX h0
  have hbdd : BddBelow (Set.range fun t ↦ lyapunovFunctional (X t)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact lyapunovFunctional_nonneg (X t)⟩
  exact ⟨⨅ t, lyapunovFunctional (X t), tendsto_atTop_ciInf hanti hbdd⟩

end LyapunovDissipation

/-! ### LaSalle convergence, zero-coupling sharpness disproof, and `S₃` witness -/

section LaSalleConvergence

private lemma continuous_mul_frobenius {𝕂 G : Type*} [RCLike 𝕂] [Group G] [Finite G] :
    Continuous fun p : MonoidAlgebra 𝕂 G × MonoidAlgebra 𝕂 G ↦ p.1 * p.2 := by
  cases nonempty_fintype G
  exact ((LinearMap.mul 𝕂 (MonoidAlgebra 𝕂 G)).mkContinuous₂ √(Fintype.card G : ℝ)
    frobenius_norm_mul_le).continuous₂

private lemma continuous_star_frobenius {𝕂 G : Type*} [RCLike 𝕂] [Group G] :
    Continuous (star : MonoidAlgebra 𝕂 G → MonoidAlgebra 𝕂 G) :=
  (Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← star_sub, norm_star_of_group]).continuous

private lemma continuous_flockCentroid {𝕂 G : Type*} [RCLike 𝕂] [Group G] {N : ℕ} :
    Continuous (flockCentroid : FlockEnsemble 𝕂 G N → MonoidAlgebra 𝕂 G) := by
  rw [funext flockCentroid_def]
  have hproj : ∀ i : Fin N, Continuous fun Y : FlockEnsemble 𝕂 G N ↦ Y.ofLp i :=
    fun i ↦ PiLp.continuous_apply 2 _ i
  fun_prop

private lemma continuous_flockVectorField {𝕂 G : Type*} [RCLike 𝕂] [Group G] [Finite G]
    {N : ℕ} (κ : ℝ) :
    Continuous (flockVectorField κ : FlockEnsemble 𝕂 G N → FlockEnsemble 𝕂 G N) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N ↦ MonoidAlgebra 𝕂 G
  have heq : (flockVectorField κ : FlockEnsemble 𝕂 G N → FlockEnsemble 𝕂 G N) =
      e.symm ∘ fun Y i ↦ (flockVectorField κ Y).ofLp i := rfl
  rw [heq]
  refine e.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hfun : (fun Y : FlockEnsemble 𝕂 G N ↦ (flockVectorField κ Y).ofLp i) =
      fun Y ↦ κ • (flockCentroid Y * star (Y.ofLp i) * Y.ofLp i -
        Y.ofLp i * star (flockCentroid Y) * Y.ofLp i) :=
    funext fun Y ↦ flockVectorField_apply κ Y i
  rw [hfun]
  have hcent := continuous_flockCentroid (𝕂 := 𝕂) (G := G) (N := N)
  have hi : Continuous fun Y : FlockEnsemble 𝕂 G N ↦ Y.ofLp i := PiLp.continuous_apply 2 _ i
  have h1 := continuous_mul_frobenius.comp (hcent.prodMk (continuous_star_frobenius.comp hi))
  have h2 := continuous_mul_frobenius.comp (hi.prodMk (continuous_star_frobenius.comp hcent))
  exact ((continuous_mul_frobenius.comp (h1.prodMk hi)).sub
    (continuous_mul_frobenius.comp (h2.prodMk hi))).const_smul κ

/-- **Asymptotic convergence to the equilibrium manifold**: over any finite group `G` and `RCLike`
field `𝕂`, every unit-norm solution `X` of the group-ring flock system with positive coupling
`0 < κ` satisfies `lim_{t → +∞} Metric.infDist (X t) (equilibriumSet 𝕂 G N) = 0`. -/
theorem tendsto_infDist_equilibriumSet_zero {𝕂 G : Type*} [RCLike 𝕂] [Group G] [Finite G]
    {N : ℕ} [NeZero N] {κ : ℝ} {X : ℝ → FlockEnsemble 𝕂 G N}
    (hκ : 0 < κ) (hX : IsFlockSolution κ X) (h0 : ∀ i : Fin N, ‖(X 0).ofLp i‖ = 1) :
    Filter.Tendsto (fun t ↦ Metric.infDist (X t) (equilibriumSet 𝕂 G N))
      Filter.atTop (nhds 0) := by
  let K : Set (FlockEnsemble 𝕂 G N) := {Y | ∀ i : Fin N, ‖Y.ofLp i‖ = 1}
  have hK_closed : IsClosed K := by
    have heq : K = ⋂ i : Fin N, (fun Y : FlockEnsemble 𝕂 G N ↦ ‖Y.ofLp i‖) ⁻¹' {1} := by
      ext Y; simp [K]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_singleton.preimage (continuous_norm.comp (PiLp.continuous_apply 2 _ i))
  have hK_bdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : FlockEnsemble 𝕂 G N)) (r := √(N : ℝ))).subset
      fun Y hY ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖Y‖ ^ 2 = (√(N : ℝ)) ^ 2 := by
      have hYi : ∀ i : Fin N, ‖Y.ofLp i‖ = 1 := hY
      rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Nat.cast_nonneg N)]
      simp [hYi]
    exact nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) (by simpa only [sq] using hsq.le)
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hXK : ∀ t : ℝ, X t ∈ K := fun t i ↦ unit_norm_of_isFlockSolution hX h0 t i
  obtain ⟨M, hFM⟩ :=
    (hK.image (continuous_flockVectorField (𝕂 := 𝕂) (G := G) (N := N) κ)).isBounded.exists_norm_le
  have hXLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖X t - X s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (isFlockSolution_def κ X |>.mp hX r).hasDerivWithinAt)
        (fun r _ ↦ hFM (flockVectorField κ (X r)) ⟨X r, hXK r, rfl⟩) hs ht
  let H : FlockEnsemble 𝕂 G N → ℝ := fun Y ↦
    (2 * κ / (N : ℝ)) * ∑ i : Fin N,
      ‖flockCentroid Y * star (Y.ofLp i) - Y.ofLp i * star (flockCentroid Y)‖ ^ 2
  have hH_cont : Continuous H := by
    have hterm : ∀ i : Fin N, Continuous fun Y : FlockEnsemble 𝕂 G N ↦
        ‖flockCentroid Y * star (Y.ofLp i) - Y.ofLp i * star (flockCentroid Y)‖ ^ 2 := fun i ↦ by
      have hcent := continuous_flockCentroid (𝕂 := 𝕂) (G := G) (N := N)
      have hi : Continuous fun Y : FlockEnsemble 𝕂 G N ↦ Y.ofLp i := PiLp.continuous_apply 2 _ i
      have hsub :=
        (continuous_mul_frobenius.comp (hcent.prodMk (continuous_star_frobenius.comp hi))).sub
          (continuous_mul_frobenius.comp (hi.prodMk (continuous_star_frobenius.comp hcent)))
      exact (continuous_pow 2).comp (continuous_norm.comp hsub)
    dsimp [H]
    fun_prop
  let V : ℝ → ℝ := fun t ↦ lyapunovFunctional (X t)
  have hVd : ∀ t : ℝ, HasDerivAt V (-H (X t)) t := fun t ↦ by
    simpa only [V, H, neg_mul] using hasDerivAt_lyapunovFunctional hX h0 t
  have hVcont : ContinuousOn V (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hVd t).continuousAt).continuousOn
  have hVbdd : BddBelow (V '' Set.Ici 0) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; exact lyapunovFunctional_nonneg (X t)⟩
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose s hs_ge hs_dist using fun k : ℕ ↦ hfreq (k : ℝ)
  have hs0 : ∀ k : ℕ, 0 ≤ s k := fun k ↦ (Nat.cast_nonneg k).trans (hs_ge k)
  obtain ⟨Y_bar, hY_bar_K, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq fun k ↦ hXK (s k)
  have hτ_top : Filter.Tendsto (s ∘ φ) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_mono hs_ge tendsto_natCast_atTop_atTop).comp hφ_mono.tendsto_atTop
  have hH_nonneg : ∀ Y : FlockEnsemble 𝕂 G N, 0 ≤ H Y := fun Y ↦ by
    dsimp [H]; positivity
  have hH_zero : H Y_bar = 0 := by
    by_contra hne
    have hH_pos : 0 < H Y_bar := lt_of_le_of_ne (hH_nonneg Y_bar) (Ne.symm hne)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hH_cont.continuousAt (H Y_bar / 2)
      (half_pos hH_pos)
    let M' : ℝ := max M 0 + 1
    have hM'_pos : 0 < M' := by positivity
    let η : ℝ := δ / (2 * M')
    have hη_pos : 0 < η := div_pos hδ_pos (by positivity)
    obtain ⟨V_inf, hV_lim⟩ := exists_tendsto_lyapunovFunctional hκ.le hX h0
    have hV_anti : Antitone V := antitone_lyapunovFunctional hκ.le hX h0
    have hV_ge : ∀ t : ℝ, V_inf ≤ V t := fun t ↦
      le_of_tendsto hV_lim (Filter.eventually_atTop.mpr ⟨t, fun u hu ↦ hV_anti hu⟩)
    have hV_comp : Filter.Tendsto (fun k ↦ V (s (φ k))) Filter.atTop (nhds V_inf) :=
      hV_lim.comp hτ_top
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hφ_lim (δ / 2) (half_pos hδ_pos)
    obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hV_comp (η * (H Y_bar / 2))
      (mul_pos hη_pos (half_pos hH_pos))
    let k : ℕ := max k₁ k₂
    let t₀ : ℝ := s (φ k)
    have ht₀_ge : 0 ≤ t₀ := hs0 (φ k)
    have hXt₀_dist : dist (X t₀) Y_bar < δ / 2 := hk₁ k (le_max_left k₁ k₂)
    have hVt₀_lt : V t₀ < V_inf + η * (H Y_bar / 2) := by
      have hd := hk₂ k (le_max_right k₁ k₂)
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hderiv_bound : ∀ u ∈ Set.Icc t₀ (t₀ + η), -H (X u) ≤ -(H Y_bar / 2) := by
      intro u hu
      have hu_ge : 0 ≤ u := ht₀_ge.trans hu.1
      have hdist_u : dist (X u) Y_bar < δ := by
        calc
          dist (X u) Y_bar ≤ dist (X u) (X t₀) + dist (X t₀) Y_bar := dist_triangle _ _ _
          _ = ‖X u - X t₀‖ + dist (X t₀) Y_bar := by rw [dist_eq_norm]
          _ ≤ M * |u - t₀| + dist (X t₀) Y_bar := by gcongr; exact hXLip t₀ ht₀_ge u hu_ge
          _ ≤ M' * η + dist (X t₀) Y_bar := by
            have habs : |u - t₀| ≤ η := by
              rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
              linarith [hu.2]
            have hM_le : M ≤ M' := (le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)
            exact add_le_add (mul_le_mul hM_le habs (abs_nonneg _) hM'_pos.le) le_rfl
          _ < δ / 2 + δ / 2 := by
            have hMη : M' * η = δ / 2 := by
              dsimp [η]
              field_simp [hM'_pos.ne']
            linarith [hXt₀_dist]
          _ = δ := add_halves δ
      have hH_dist := hδ hdist_u
      rw [Real.dist_eq, abs_lt] at hH_dist
      linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope V (fun u ↦ -H (X u))
      (lt_add_of_pos_right t₀ hη_pos)
      (fun u _ ↦ (hVd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ hVd u)
    have hV_drop : V (t₀ + η) - V t₀ = η * (-H (X ξ)) := by
      calc
        V (t₀ + η) - V t₀ = (-H (X ξ)) * η :=
          (div_eq_iff hη_pos.ne').mp (by simpa [add_sub_cancel_left] using hξ_eq.symm)
        _ = η * (-H (X ξ)) := mul_comm _ _
    have hξ_le : -H (X ξ) ≤ -(H Y_bar / 2) := hderiv_bound ξ (Set.Ioo_subset_Icc_self hξ_mem)
    have hV_lt_inf : V (t₀ + η) < V_inf := by
      calc
        V (t₀ + η) = V t₀ + η * (-H (X ξ)) := by linarith [hV_drop]
        _ ≤ V t₀ + η * -(H Y_bar / 2) := by gcongr
        _ < V_inf := by linarith [hVt₀_lt]
    exact not_lt_of_ge (hV_ge (t₀ + η)) hV_lt_inf
  have hY_bar_eq : Y_bar ∈ equilibriumSet 𝕂 G N := by
    rw [equilibriumSet_eq_commutatorEquilibriumSet, mem_commutatorEquilibriumSet_iff]
    have hpos_coef : (2 * κ / (N : ℝ)) ≠ 0 := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
      positivity
    have hsum_zero : ∑ i : Fin N,
        ‖flockCentroid Y_bar * star (Y_bar.ofLp i) -
          Y_bar.ofLp i * star (flockCentroid Y_bar)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hH_zero).resolve_left hpos_coef
    have hterm_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero
    intro i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hterm_zero i (Finset.mem_univ i)))
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
  have hle1 : ε ≤ Metric.infDist (X (s (φ k₀))) (equilibriumSet 𝕂 G N) := by
    have hd := hs_dist (φ k₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
  have hle2 : Metric.infDist (X (s (φ k₀))) (equilibriumSet 𝕂 G N) ≤ dist (X (s (φ k₀))) Y_bar :=
    Metric.infDist_le_dist_of_mem hY_bar_eq
  exact not_lt_of_ge (hle1.trans hle2) (hk₀ k₀ le_rfl)

/-- **Sharpness counterexample at zero coupling (`κ = 0`)**: on `ℝ[ℤ₃]` with `N = 2`, the constant
unit-norm trajectory `X _ = (1_G, g)` (`g = Multiplicative.ofAdd 1`) solves `IsFlockSolution 0 X`
and satisfies `∀ i, ‖X 0 i‖ = 1`, yet its distance to `equilibriumSet ℝ (Multiplicative (ZMod 3)) 2`
does not converge to `0` as `t → +∞`, demonstrating that `0 < κ` cannot be omitted. -/
theorem not_tendsto_infDist_equilibriumSet_of_kappa_zero :
    let X : ℝ → FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2 :=
      fun _ ↦ WithLp.toLp 2 ![single 1 1, single (Multiplicative.ofAdd 1) 1]
    IsFlockSolution 0 X ∧
      (∀ i : Fin 2, ‖(X 0).ofLp i‖ = 1) ∧
      ¬ Filter.Tendsto
        (fun t ↦ Metric.infDist (X t) (equilibriumSet ℝ (Multiplicative (ZMod 3)) 2))
        Filter.atTop (nhds 0) := by
  intro X
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  let X₀ : FlockEnsemble ℝ (Multiplicative (ZMod 3)) 2 :=
    WithLp.toLp 2 ![single 1 1, single g 1]
  have hsol : IsFlockSolution 0 X := by
    rw [isFlockSolution_def]
    intro t
    have hv : flockVectorField 0 (X t) = 0 := by
      ext i
      simp [flockVectorField_apply]
    rw [hv]
    exact hasDerivAt_const t X₀
  have hunit : ∀ i : Fin 2, ‖(X 0).ofLp i‖ = 1 := by
    rw [Fin.forall_fin_two]
    simp [X]
  have hnot_mem : X₀ ∉ equilibriumSet ℝ (Multiplicative (ZMod 3)) 2 := by
    rw [equilibriumSet_eq_commutatorEquilibriumSet, mem_commutatorEquilibriumSet_iff]
    intro hcomm
    have h0 := congrArg (fun z ↦ z.coeff g) (hcomm 0)
    have hX0 : X₀.ofLp 0 = single 1 1 := rfl
    have hX1 : X₀.ofLp 1 = single g 1 := rfl
    have hg_ne_one : g ≠ 1 := by decide
    have hg_ne_inv : g ≠ g⁻¹ := by decide
    have hcent : flockCentroid X₀ = (2 : ℝ)⁻¹ • (single 1 1 + single g 1) := by
      rw [flockCentroid_def, Fin.sum_univ_two, hX0, hX1]
      norm_num
    rw [hX0, star_single_of_group, inv_one, star_trivial, ← one_def, mul_one, one_mul, hcent,
      star_smul, star_trivial, star_add, star_single_of_group, inv_one, star_single_of_group,
      star_trivial] at h0
    simp only [coeff_sub, Finsupp.sub_apply, coeff_smul, Finsupp.smul_apply, coeff_add,
      Finsupp.add_apply, coeff_single, Finsupp.single_apply, coeff_zero, Finsupp.zero_apply,
      smul_eq_mul, hg_ne_one.symm, hg_ne_inv.symm, ↓reduceIte] at h0
    norm_num at h0
  have hnot_tendsto :
      ¬ Filter.Tendsto
        (fun t ↦ Metric.infDist (X t) (equilibriumSet ℝ (Multiplicative (ZMod 3)) 2))
        Filter.atTop (nhds 0) := by
    intro htend
    have hinf_zero : Metric.infDist X₀ (equilibriumSet ℝ (Multiplicative (ZMod 3)) 2) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds htend
    have hmem : X₀ ∈ equilibriumSet ℝ (Multiplicative (ZMod 3)) 2 :=
      ((isClosed_equilibriumSet ℝ (Multiplicative (ZMod 3)) 2).mem_iff_infDist_zero
        (equilibriumSet_nonempty ℝ (Multiplicative (ZMod 3)) 2)).mpr hinf_zero
    exact hnot_mem hmem
  exact ⟨hsol, hunit, hnot_tendsto⟩

/-- **Non-abelian intended-domain witness on `ℂ[S₃]`**: starting from two non-commuting swaps
`X₀ = (swap 0 1, swap 1 2)` in `FlockEnsemble ℂ (Equiv.Perm (Fin 3)) 2`, the global solution
`X = flockSolution 1 X₀` satisfies all hypotheses of `tendsto_infDist_equilibriumSet_zero`, starts
strictly outside `equilibriumSet ℂ (Equiv.Perm (Fin 3)) 2` solely due to non-commutativity, and
converges asymptotically to `equilibriumSet ℂ (Equiv.Perm (Fin 3)) 2`. -/
theorem permFin3_flock_convergence_witness :
    let X₀ : FlockEnsemble ℂ (Equiv.Perm (Fin 3)) 2 :=
      WithLp.toLp 2 ![single (Equiv.swap 0 1) 1, single (Equiv.swap 1 2) 1]
    let X : ℝ → FlockEnsemble ℂ (Equiv.Perm (Fin 3)) 2 := flockSolution 1 X₀
    IsFlockSolution 1 X ∧
      (∀ i : Fin 2, ‖(X 0).ofLp i‖ = 1) ∧
      X 0 ∉ equilibriumSet ℂ (Equiv.Perm (Fin 3)) 2 ∧
      Filter.Tendsto
        (fun t ↦ Metric.infDist (X t) (equilibriumSet ℂ (Equiv.Perm (Fin 3)) 2))
        Filter.atTop (nhds 0) := by
  intro X₀ X
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hsol : IsFlockSolution 1 X := isFlockSolution_flockSolution 1 X₀
  have hzero : X 0 = X₀ := flockSolution_zero 1 X₀
  have hunit : ∀ i : Fin 2, ‖(X 0).ofLp i‖ = 1 := by
    rw [hzero, Fin.forall_fin_two]
    simp [X₀]
  have hnot_eq : X 0 ∉ equilibriumSet ℂ (Equiv.Perm (Fin 3)) 2 := by
    rw [hzero, equilibriumSet_eq_commutatorEquilibriumSet, mem_commutatorEquilibriumSet_iff]
    intro hcomm
    have h0 := congrArg (fun z ↦ z.coeff (σ₂ * σ₁)) (hcomm 0)
    have hX0 : X₀.ofLp 0 = single σ₁ 1 := rfl
    have hX1 : X₀.ofLp 1 = single σ₂ 1 := rfl
    have hσ1_inv : σ₁⁻¹ = σ₁ := Equiv.swap_inv 0 1
    have hσ2_inv : σ₂⁻¹ = σ₂ := Equiv.swap_inv 1 2
    have hσ1_sq : σ₁ * σ₁ = 1 := Equiv.swap_mul_self 0 1
    have hne_one : σ₂ * σ₁ ≠ 1 := by decide
    have hne_comm : σ₂ * σ₁ ≠ σ₁ * σ₂ := by decide
    have hcent : flockCentroid X₀ = (2 : ℝ)⁻¹ • (single σ₁ 1 + single σ₂ 1) := by
      rw [flockCentroid_def, Fin.sum_univ_two, hX0, hX1]
      norm_num
    have hprod1 : flockCentroid X₀ * star (X₀.ofLp 0) =
        (2 : ℝ)⁻¹ • (single 1 1 + single (σ₂ * σ₁) 1) := by
      rw [hcent, hX0, star_single_of_group, hσ1_inv, star_one, ← algebraMap_smul ℂ (2 : ℝ)⁻¹,
        smul_mul_assoc, add_mul, single_mul_single, single_mul_single, hσ1_sq, one_mul,
        algebraMap_smul]
    have hprod2 : X₀.ofLp 0 * star (flockCentroid X₀) =
        (2 : ℝ)⁻¹ • (single 1 1 + single (σ₁ * σ₂) 1) := by
      rw [hcent, hX0, ← algebraMap_smul ℂ (2 : ℝ)⁻¹, star_smul, RCLike.star_def,
        RCLike.conj_ofReal, star_add, star_single_of_group, star_single_of_group, hσ1_inv, hσ2_inv,
        star_one, mul_smul_comm, mul_add, single_mul_single, single_mul_single, hσ1_sq, one_mul,
        algebraMap_smul]
    rw [hprod1, hprod2] at h0
    simp only [coeff_sub, Finsupp.sub_apply, coeff_smul, Finsupp.smul_apply, coeff_add,
      Finsupp.add_apply, coeff_single, Finsupp.single_apply, coeff_zero, Finsupp.zero_apply,
      hne_one.symm, hne_comm.symm, ↓reduceIte] at h0
    change (2 : ℝ)⁻¹ • (0 + (1 : ℂ)) - (2 : ℝ)⁻¹ • (0 + (0 : ℂ)) = 0 at h0
    rw [← algebraMap_smul ℂ (2 : ℝ)⁻¹, ← algebraMap_smul ℂ (2 : ℝ)⁻¹] at h0
    push_cast at h0
    norm_num at h0
  exact ⟨hsol, hunit, hnot_eq, tendsto_infDist_equilibriumSet_zero zero_lt_one hsol hunit⟩

end LaSalleConvergence

end Papers.arxiv_2011_07717
