module

/- Source paper attribution (adapted work):
   Adapted from: Changjie Fang, Ruirui Zhang, and Shenglan Chen, "An inertial Tseng's
   extragradient method for solving multi-valued variational inequalities with one
   projection", arXiv:2011.12825 (v1), https://arxiv.org/abs/2011.12825.
   Copyright (c) 2020 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied. See
   README.md.
-/

public import Papers.arxiv_2011_12825.Convergence

/-!
# Numerical Benchmark Examples for Multi-Valued Variational Inequalities

Concrete multi-valued variational inequality problem instances on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 4)` together with full verification of their structural, topological,
monotonicity, solution-set, inertial-parameter, and global convergence properties, adapting Section
4 of Fang, Zhang, and Chen, *An inertial Tseng's extragradient method for solving multi-valued
variational inequalities with one projection* (`arXiv:2011.12825v1`):

1. **Two-dimensional box benchmark (`example41Set`, `example41SublevelFun`, `example41Op`)**:
   $C = [0, 10]^2 \subseteq \mathbb{R}^2$ represented as the zero sublevel set of the globally
   convex function $g(x) = \max(\max(-x_0, x_0 - 10), \max(-x_1, x_1 - 10))$ satisfying Slater's
   strict feasibility condition $g(5, 5) = -5 < 0$, paired with the interval-valued correspondence
   $A(x) = \{(x_0^2 + t, x_1^2) \mid t \in [0, 1/5]\}$. We establish nonemptiness, closedness,
   compactness, and convexity of $C$ and each $A(x)$, global set-valued continuity (both upper and
   lower hemicontinuity) of $A$, exact solution-set characterization $S = \{0\}$, the Minty
   solution property over $S$, and explicit counterexamples showing that $A$ is neither monotone
   nor pseudomonotone on $C$.
2. **Four-dimensional affine-box benchmark (`example42Set`, `example42SublevelFun`,
   `example42Op`)**:
   $C = \{x \in \mathbb{R}^4 \mid \sum_{i=0}^3 x_i = 1 \text{ and } \forall i,\; -10 \le x_i \le
   10\}$ paired with $A(x) = \{(t + x_0, x_0, x_0, x_0) \mid t \in [1/10, 1/5]\}$. Exploiting the
   sum-constraint cancellation $\langle w, x - y \rangle = t (x_0 - y_0)$ on $C$, we prove
   nonemptiness, closedness, compactness, convexity, and global set-valued continuity, establish
   both pseudomonotonicity (`IsSetPseudomonotoneOn`) and strict non-monotonicity
   (`¬IsSetMonotoneOn`) on $C$ (hence `HasMintySolutionProperty`), and characterize the nonempty
   solution set as $S = \{x^\ast \in C \mid x^\ast_0 = -10\}$.
3. **Experimental inertial-parameter threshold analysis and end-to-end global convergence**:
   verification that the empirical tuning choices $(\mu, \gamma, \alpha) = (0.98, 0.91, 0.03)$ and
   $(\mu, \gamma, \alpha) = (0.14, 0.10, 0.72)$ satisfy $\mu, \gamma \in (0, 1)$ and
   $\alpha \in [0, 1)$ while exceeding `inertialThreshold μ`, paired with explicit positive
   admissible inertial parameters ($\alpha = 0.009$ at $\mu = 0.98$ and $\alpha = 0.29$ at
   $\mu = 0.14$) and end-to-end global strong convergence instantiations of both
   `inertialTsengProcedureASeq` and `inertialTsengProjSeq` from arbitrary initial points.

## Main declarations

- `example41Set`, `example41SublevelFun`, `convexOn_example41SublevelFun`,
  `example41Set_eq_sublevelSet`, `example41SublevelFun_five_eq`,
  `example41SublevelFun_slater`, `exists_example41SublevelFun_lt_zero`,
  `example41Set_nonempty`, `isClosed_example41Set`, `isCompact_example41Set`,
  `convex_example41Set`.
- `example41Op`, `example41Op_eq_image`, `example41Op_nonempty`, `isCompact_example41Op`,
  `isClosed_example41Op`, `convex_example41Op`, `upperHemicontinuous_example41Op`,
  `lowerHemicontinuous_example41Op`, `isSetValuedContinuous_example41Op`,
  `isSetValuedContinuousOn_example41Op`, `isMVISolution_example41Op_iff`,
  `mviSolutionSet_example41Op`, `mviSolutionSet_example41Op_nonempty`,
  `hasMintySolutionProperty_example41Op`, `not_isSetPseudomonotoneOn_example41Op`,
  `not_isSetMonotoneOn_example41Op`.
- `example42Set`, `example42SublevelFun`, `convexOn_example42SublevelFun`,
  `example42Set_eq_sublevelSet`, `example42Set_nonempty`, `isClosed_example42Set`,
  `isCompact_example42Set`, `convex_example42Set`.
- `example42Op`, `example42Op_eq_image`, `example42Op_nonempty`, `isCompact_example42Op`,
  `isClosed_example42Op`, `convex_example42Op`, `upperHemicontinuous_example42Op`,
  `lowerHemicontinuous_example42Op`, `isSetValuedContinuous_example42Op`,
  `isSetValuedContinuousOn_example42Op`, `inner_sub_eq_mul_of_mem_example42Set`,
  `isSetPseudomonotoneOn_example42Op`, `not_isSetMonotoneOn_example42Op`,
  `hasMintySolutionProperty_example42Op`, `isMVISolution_example42Op_iff`,
  `mem_mviSolutionSet_example42Op_iff`, `mviSolutionSet_example42Op`,
  `example42WitnessSol_mem_mviSolutionSet`, `mviSolutionSet_example42Op_nonempty`.
- `example41Params_in_openUnitInterval`, `not_example41Alpha_lt_inertialThreshold`,
  `example41AdmissibleAlpha_lt_inertialThreshold`, `example42Params_in_openUnitInterval`,
  `not_example42Alpha_lt_inertialThreshold`, `example42AdmissibleAlpha_lt_inertialThreshold`,
  `tendsto_inertialTsengProcedureASeq_example41`, `tendsto_inertialTsengProjSeq_example41`,
  `exists_tendsto_inertialTsengProjSeq_example42`.

## Source correspondence

Anchored to `An_inertial_Tseng_method.tex` (`arXiv:2011.12825v1`):

- Section 4, Example 4.1 (lines 588–597): `example41Set`, `example41Set_def`,
  `mem_example41Set_iff`, `mem_example41Set_iff_forall`, `example41SublevelFun`,
  `example41SublevelFun_def`, `example41SublevelFun_apply`, `convexOn_example41SublevelFun`,
  `continuous_example41SublevelFun`, `example41Set_eq_sublevelSet`,
  `example41SublevelFun_five_eq`, `example41SublevelFun_slater`,
  `exists_example41SublevelFun_lt_zero`, `zero_mem_example41Set`, `example41Set_nonempty`,
  `isClosed_example41Set`, `isCompact_example41Set`, `convex_example41Set`, `example41Op`,
  `example41Op_def`, `mem_example41Op_iff`, `example41Op_eq_image`, `example41Op_nonempty`,
  `isCompact_example41Op`, `isClosed_example41Op`, `convex_example41Op`,
  `upperHemicontinuous_example41Op`, `lowerHemicontinuous_example41Op`,
  `isSetValuedContinuous_example41Op`, `isSetValuedContinuousOn_example41Op`,
  `isMVISolutionPair_example41Op_zero`, `isMVISolution_example41Op_iff`,
  `mviSolutionSet_example41Op`, `mviSolutionSet_example41Op_nonempty`,
  `hasMintySolutionProperty_example41Op`, `not_isSetPseudomonotoneOn_example41Op`,
  `not_isSetMonotoneOn_example41Op`, `example41Params_in_openUnitInterval`,
  `not_example41Alpha_lt_inertialThreshold`, `example41AdmissibleAlpha_lt_inertialThreshold`,
  `tendsto_inertialTsengProcedureASeq_example41`, `tendsto_inertialTsengProjSeq_example41`.
- Section 4, Example 4.2 (lines 624–633): `example42Set`, `example42Set_def`,
  `mem_example42Set_iff`, `example42SublevelFun`, `example42SublevelFun_def`,
  `example42SublevelFun_apply`, `convexOn_example42SublevelFun`, `example42Set_eq_sublevelSet`,
  `single_zero_one_mem_example42Set`, `example42Set_nonempty`, `isClosed_example42Set`,
  `isCompact_example42Set`, `convex_example42Set`, `example42Op`, `example42Op_def`,
  `mem_example42Op_iff`, `example42Op_eq_image`, `example42Op_nonempty`,
  `isCompact_example42Op`, `isClosed_example42Op`, `convex_example42Op`,
  `upperHemicontinuous_example42Op`, `lowerHemicontinuous_example42Op`,
  `isSetValuedContinuous_example42Op`, `isSetValuedContinuousOn_example42Op`,
  `inner_sub_eq_mul_of_mem_example42Set`, `isSetPseudomonotoneOn_example42Op`,
  `not_isSetMonotoneOn_example42Op`, `hasMintySolutionProperty_example42Op`,
  `isMVISolution_example42Op_iff`, `mem_mviSolutionSet_example42Op_iff`,
  `mviSolutionSet_example42Op`, `example42WitnessSol_mem_mviSolutionSet`,
  `mviSolutionSet_example42Op_nonempty`, `example42Params_in_openUnitInterval`,
  `not_example42Alpha_lt_inertialThreshold`, `example42AdmissibleAlpha_lt_inertialThreshold`,
  `exists_tendsto_inertialTsengProjSeq_example42`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.«arxiv_2011_12825»

/-! ### Auxiliary Lemmas for Parameterized Correspondences and Euclidean Inner Products -/

section Helpers

private lemma isCompact_image_of_continuous {E : Type*} [TopologicalSpace E] {K : Set ℝ}
    (hK : IsCompact K) {φ : E → ℝ → E} (hφ : Continuous fun p : E × ℝ ↦ φ p.1 p.2) (x : E) :
    IsCompact (φ x '' K) :=
  hK.image (hφ.comp (continuous_const.prodMk continuous_id))

private lemma upperHemicontinuous_image_of_isCompact {E : Type*} [TopologicalSpace E] {K : Set ℝ}
    (hK : IsCompact K) {φ : E → ℝ → E} (hφ : Continuous fun p : E × ℝ ↦ φ p.1 p.2) :
    UpperHemicontinuous (fun x ↦ φ x '' K) := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x₀ U hU hsub
  have hprod : ({x₀} : Set E) ×ˢ K ⊆ (fun p : E × ℝ ↦ φ p.1 p.2) ⁻¹' U := by
    rintro ⟨x, t⟩ hxt
    obtain ⟨rfl, ht⟩ : x = x₀ ∧ t ∈ K := by simpa [mem_prod] using hxt
    exact hsub (mem_image_of_mem (φ x) ht)
  obtain ⟨V, W, hV_open, _, hx₀V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage hφ) hprod
  filter_upwards [hV_open.mem_nhds (hx₀V (mem_singleton x₀))] with x hx
  rintro _ ⟨t, ht, rfl⟩
  exact hVW (mk_mem_prod hx (hKW ht))

private lemma lowerHemicontinuous_image_of_continuous {E : Type*} [TopologicalSpace E] (K : Set ℝ)
    {φ : E → ℝ → E} (hφ : Continuous fun p : E × ℝ ↦ φ p.1 p.2) :
    LowerHemicontinuous (fun x ↦ φ x '' K) := by
  intro x₀
  change LowerHemicontinuousAt (fun x ↦ φ x '' K) x₀
  rw [lowerHemicontinuousAt_iff]
  rintro U hU ⟨_, ⟨t₀, ht₀, rfl⟩, hy₀U⟩
  have hcont : Continuous (fun x : E ↦ φ x t₀) := hφ.comp (continuous_id.prodMk continuous_const)
  filter_upwards [(hU.preimage hcont).mem_nhds hy₀U] with x hx
  exact ⟨φ x t₀, mem_image_of_mem (φ x) ht₀, hx⟩

private lemma euclidean2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma euclidean4_inner (u v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

end Helpers

/-! ### 1. Two-Dimensional Box Benchmark (`example41Set` and `example41Op`) -/

section Example41

/-- Two-dimensional box constraint set $C = [0, 10]^2 \subseteq \mathbb{R}^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def example41Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0 ≤ x 0 ∧ x 0 ≤ 10) ∧ (0 ≤ x 1 ∧ x 1 ≤ 10)}

theorem example41Set_def :
    example41Set =
      {x : EuclideanSpace ℝ (Fin 2) | (0 ≤ x 0 ∧ x 0 ≤ 10) ∧ (0 ≤ x 1 ∧ x 1 ≤ 10)} := rfl

@[simp, grind =] theorem mem_example41Set_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ example41Set ↔ (0 ≤ x 0 ∧ x 0 ≤ 10) ∧ (0 ≤ x 1 ∧ x 1 ≤ 10) := Iff.rfl

/-- Coordinatewise characterization of membership in `example41Set`. -/
theorem mem_example41Set_iff_forall {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ example41Set ↔ ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 10 := by
  rw [mem_example41Set_iff, Fin.forall_fin_two]

/-- Convex scalar constraint function
$g(x) = \max(\max(-x_0, x_0 - 10), \max(-x_1, x_1 - 10))$ whose zero sublevel set is
`example41Set`. -/
def example41SublevelFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (max (-x 0) (x 0 - 10)) (max (-x 1) (x 1 - 10))

theorem example41SublevelFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    example41SublevelFun x = max (max (-x 0) (x 0 - 10)) (max (-x 1) (x 1 - 10)) := rfl

@[simp, grind =] theorem example41SublevelFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example41SublevelFun x = max (max (-x 0) (x 0 - 10)) (max (-x 1) (x 1 - 10)) := rfl

/-- Global convexity of `example41SublevelFun` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_example41SublevelFun : ConvexOn ℝ Set.univ example41SublevelFun := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ max_le (max_le ?_ ?_) (max_le ?_ ?_)⟩
  · have hx : -x 0 ≤ example41SublevelFun x := (le_max_left _ _).trans (le_max_left _ _)
    have hy : -y 0 ≤ example41SublevelFun y := (le_max_left _ _).trans (le_max_left _ _)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · have hx : x 0 - 10 ≤ example41SublevelFun x := (le_max_right _ _).trans (le_max_left _ _)
    have hy : y 0 - 10 ≤ example41SublevelFun y := (le_max_right _ _).trans (le_max_left _ _)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · have hx : -x 1 ≤ example41SublevelFun x := (le_max_left _ _).trans (le_max_right _ _)
    have hy : -y 1 ≤ example41SublevelFun y := (le_max_left _ _).trans (le_max_right _ _)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · have hx : x 1 - 10 ≤ example41SublevelFun x := (le_max_right _ _).trans (le_max_right _ _)
    have hy : y 1 - 10 ≤ example41SublevelFun y := (le_max_right _ _).trans (le_max_right _ _)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith

/-- Continuity of `example41SublevelFun` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_example41SublevelFun : Continuous example41SublevelFun :=
  continuous_of_convexOn_univ convexOn_example41SublevelFun

/-- Exact representation of `example41Set` as the zero sublevel set
`sublevelSet example41SublevelFun`. -/
theorem example41Set_eq_sublevelSet : example41Set = sublevelSet example41SublevelFun := by
  ext x
  simp only [mem_example41Set_iff, mem_sublevelSet_iff, example41SublevelFun_apply, max_le_iff]
  exact ⟨fun ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- At the interior box center `(5, 5)`, `example41SublevelFun` evaluates to `-5`. -/
theorem example41SublevelFun_five_eq :
    example41SublevelFun (WithLp.toLp 2 ![5, 5]) = -5 := by
  simp only [example41SublevelFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- Slater strict feasibility for `example41SublevelFun` at `(5, 5)`:
`example41SublevelFun (WithLp.toLp 2 ![5, 5]) < 0`. -/
theorem example41SublevelFun_slater :
    example41SublevelFun (WithLp.toLp 2 ![5, 5]) < 0 := by
  rw [example41SublevelFun_five_eq]
  norm_num

/-- Existence of a strictly feasible Slater point in `example41Set` for `example41SublevelFun`. -/
theorem exists_example41SublevelFun_lt_zero :
    ∃ x₀ ∈ example41Set, example41SublevelFun x₀ < 0 := by
  refine ⟨WithLp.toLp 2 ![5, 5], ?_, example41SublevelFun_slater⟩
  rw [example41Set_eq_sublevelSet, mem_sublevelSet_iff]
  exact example41SublevelFun_slater.le

/-- The origin belongs to `example41Set`. -/
theorem zero_mem_example41Set : (0 : EuclideanSpace ℝ (Fin 2)) ∈ example41Set := by
  simp

/-- `example41Set` is nonempty. -/
theorem example41Set_nonempty : example41Set.Nonempty :=
  ⟨0, zero_mem_example41Set⟩

/-- `example41Set` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_example41Set : IsClosed example41Set := by
  rw [example41Set_eq_sublevelSet]
  exact isClosed_sublevelSet_of_convexOn_univ convexOn_example41SublevelFun

/-- `example41Set` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_example41Set : IsCompact example41Set := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 15).of_isClosed_subset
    isClosed_example41Set fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := mem_example41Set_iff.mp hx
  have hsq : ‖x‖ ^ 2 ≤ (15 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg x]

/-- `example41Set` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_example41Set : Convex ℝ example41Set := by
  rw [example41Set_eq_sublevelSet]
  exact convex_sublevelSet convexOn_example41SublevelFun

/-- Two-dimensional multi-valued operator
$A(x) = \{w \in \mathbb{R}^2 \mid \exists t \in [0, 1/5],\; w_0 = x_0^2 + t \wedge w_1 = x_1^2\}$
on `EuclideanSpace ℝ (Fin 2)`. -/
def example41Op (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | ∃ t ∈ Set.Icc (0 : ℝ) (1 / 5), w 0 = x 0 ^ 2 + t ∧ w 1 = x 1 ^ 2}

theorem example41Op_def (x : EuclideanSpace ℝ (Fin 2)) :
    example41Op x =
      {w | ∃ t ∈ Set.Icc (0 : ℝ) (1 / 5), w 0 = x 0 ^ 2 + t ∧ w 1 = x 1 ^ 2} := rfl

@[simp, grind =] theorem mem_example41Op_iff {x w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ example41Op x ↔
      ∃ t ∈ Set.Icc (0 : ℝ) (1 / 5), w 0 = x 0 ^ 2 + t ∧ w 1 = x 1 ^ 2 := Iff.rfl

/-- Parameterized image representation of `example41Op x` over `Set.Icc (0 : ℝ) (1 / 5)`. -/
theorem example41Op_eq_image (x : EuclideanSpace ℝ (Fin 2)) :
    example41Op x =
      (fun t : ℝ ↦ WithLp.toLp 2 ![x 0 ^ 2 + t, x 1 ^ 2]) '' Set.Icc (0 : ℝ) (1 / 5) := by
  ext w
  simp only [mem_example41Op_iff, mem_image]
  refine ⟨fun ⟨t, ht, hw0, hw1⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, htw⟩ ↦ ⟨t, ht, ?_⟩⟩
  · ext i
    fin_cases i
    · exact hw0.symm
    · exact hw1.symm
  · rw [← htw]
    exact ⟨rfl, rfl⟩

private lemma continuous_example41Param :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      WithLp.toLp 2 ![p.1 0 ^ 2 + p.2, p.1 1 ^ 2]) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (((EuclideanSpace.proj 0).continuous.comp continuous_fst).pow 2).add continuous_snd
  · exact ((EuclideanSpace.proj 1).continuous.comp continuous_fst).pow 2

/-- At every `x : EuclideanSpace ℝ (Fin 2)`, `example41Op x` is nonempty. -/
theorem example41Op_nonempty (x : EuclideanSpace ℝ (Fin 2)) : (example41Op x).Nonempty := by
  rw [example41Op_eq_image]
  exact (nonempty_Icc.mpr (by norm_num)).image _

/-- At every `x : EuclideanSpace ℝ (Fin 2)`, `example41Op x` is compact. -/
theorem isCompact_example41Op (x : EuclideanSpace ℝ (Fin 2)) : IsCompact (example41Op x) := by
  rw [example41Op_eq_image]
  exact isCompact_image_of_continuous isCompact_Icc
    (φ := fun (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦ WithLp.toLp 2 ![z 0 ^ 2 + t, z 1 ^ 2])
    continuous_example41Param x

/-- At every `x : EuclideanSpace ℝ (Fin 2)`, `example41Op x` is closed. -/
theorem isClosed_example41Op (x : EuclideanSpace ℝ (Fin 2)) : IsClosed (example41Op x) :=
  (isCompact_example41Op x).isClosed

/-- At every `x : EuclideanSpace ℝ (Fin 2)`, `example41Op x` is convex. -/
theorem convex_example41Op (x : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (example41Op x) := by
  rintro u ⟨s, hs, hu0, hu1⟩ v ⟨t, ht, hv0, hv1⟩ a b ha hb hab
  refine ⟨a * s + b * t, convex_Icc (0 : ℝ) (1 / 5) hs ht ha hb hab, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0, hv0]
    linear_combination x 0 ^ 2 * hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1, hv1]
    linear_combination x 1 ^ 2 * hab

/-- Global upper hemicontinuity of `example41Op` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem upperHemicontinuous_example41Op : UpperHemicontinuous example41Op := by
  have heq : example41Op = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (fun t : ℝ ↦ WithLp.toLp 2 ![x 0 ^ 2 + t, x 1 ^ 2]) '' Set.Icc (0 : ℝ) (1 / 5) :=
    funext example41Op_eq_image
  rw [heq]
  exact upperHemicontinuous_image_of_isCompact isCompact_Icc
    (φ := fun (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦ WithLp.toLp 2 ![z 0 ^ 2 + t, z 1 ^ 2])
    continuous_example41Param

/-- Global lower hemicontinuity of `example41Op` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lowerHemicontinuous_example41Op : LowerHemicontinuous example41Op := by
  have heq : example41Op = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (fun t : ℝ ↦ WithLp.toLp 2 ![x 0 ^ 2 + t, x 1 ^ 2]) '' Set.Icc (0 : ℝ) (1 / 5) :=
    funext example41Op_eq_image
  rw [heq]
  exact lowerHemicontinuous_image_of_continuous _
    (φ := fun (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦ WithLp.toLp 2 ![z 0 ^ 2 + t, z 1 ^ 2])
    continuous_example41Param

/-- Global set-valued continuity (both upper and lower hemicontinuity) of `example41Op`. -/
theorem isSetValuedContinuous_example41Op : IsSetValuedContinuous example41Op :=
  ⟨upperHemicontinuous_example41Op, lowerHemicontinuous_example41Op⟩

/-- Set-valued continuity of `example41Op` on `example41Set`. -/
theorem isSetValuedContinuousOn_example41Op :
    IsSetValuedContinuousOn example41Op example41Set :=
  isSetValuedContinuous_example41Op.isSetValuedContinuousOn example41Set

/-- Every vector `w ∈ example41Op 0` forms a solution pair `(0, w)` of
$\mathrm{MVI}(\mathrm{example41Op}, \mathrm{example41Set})$. -/
theorem isMVISolutionPair_example41Op_zero {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ example41Op 0) : IsMVISolutionPair example41Set example41Op 0 w := by
  obtain ⟨t, ht, hw0, hw1⟩ := mem_example41Op_iff.mp hw
  refine ⟨zero_mem_example41Set, hw, fun y hy ↦ ?_⟩
  obtain ⟨⟨hy0, _⟩, ⟨hy1, _⟩⟩ := mem_example41Set_iff.mp hy
  rw [sub_zero, euclidean2_inner, hw0, hw1]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    zero_mul, add_zero]
  exact mul_nonneg ht.1 hy0

/-- Exact characterization of solutions to
$\mathrm{MVI}(\mathrm{example41Op}, \mathrm{example41Set})$: `xStar` solves the variational
inequality if and only if `xStar = 0`. -/
theorem isMVISolution_example41Op_iff {xStar : EuclideanSpace ℝ (Fin 2)} :
    IsMVISolution example41Set example41Op xStar ↔ xStar = 0 := by
  refine ⟨fun ⟨wStar, hxC, hwStar, hsol⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨⟨hx0, _⟩, ⟨hx1, _⟩⟩ := mem_example41Set_iff.mp hxC
    obtain ⟨t, ht, hw0, hw1⟩ := mem_example41Op_iff.mp hwStar
    have htest := hsol 0 zero_mem_example41Set
    rw [zero_sub, inner_neg_right, euclidean2_inner, hw0, hw1] at htest
    have hc0 : 0 ≤ (xStar 0 ^ 2 + t) * xStar 0 :=
      mul_nonneg (add_nonneg (sq_nonneg _) ht.1) hx0
    have hc1 : 0 ≤ xStar 1 ^ 2 * xStar 1 := mul_nonneg (sq_nonneg _) hx1
    have hx0_zero : xStar 0 = 0 := by
      by_contra hx0_ne
      have hx0_pos : 0 < xStar 0 := lt_of_le_of_ne hx0 (Ne.symm hx0_ne)
      have hc0_pos : 0 < (xStar 0 ^ 2 + t) * xStar 0 :=
        mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx0_pos) ht.1) hx0_pos
      linarith
    have hx1_zero : xStar 1 = 0 := by
      by_contra hx1_ne
      have hx1_pos : 0 < xStar 1 := lt_of_le_of_ne hx1 (Ne.symm hx1_ne)
      have hc1_pos : 0 < xStar 1 ^ 2 * xStar 1 := mul_pos (sq_pos_of_pos hx1_pos) hx1_pos
      linarith
    ext i
    fin_cases i
    · exact hx0_zero
    · exact hx1_zero
  · rw [h0]
    obtain ⟨w, hw⟩ := example41Op_nonempty 0
    exact (isMVISolutionPair_example41Op_zero hw).isMVISolution

/-- The solution set of $\mathrm{MVI}(\mathrm{example41Op}, \mathrm{example41Set})$ is `{0}`. -/
@[simp] theorem mviSolutionSet_example41Op :
    mviSolutionSet example41Set example41Op = {0} := by
  ext xStar
  rw [mem_mviSolutionSet_iff, isMVISolution_example41Op_iff, mem_singleton_iff]

/-- The solution set of $\mathrm{MVI}(\mathrm{example41Op}, \mathrm{example41Set})$ is nonempty. -/
theorem mviSolutionSet_example41Op_nonempty :
    (mviSolutionSet example41Set example41Op).Nonempty := by
  rw [mviSolutionSet_example41Op]
  exact singleton_nonempty 0

/-- `example41Op` satisfies the Minty dual inequality property (`HasMintySolutionProperty`) over
`example41Set`. -/
theorem hasMintySolutionProperty_example41Op :
    HasMintySolutionProperty example41Set example41Op := by
  intro y hy w hw x hx
  rw [mviSolutionSet_example41Op, mem_singleton_iff] at hx
  subst hx
  obtain ⟨⟨hy0, _⟩, ⟨hy1, _⟩⟩ := mem_example41Set_iff.mp hy
  obtain ⟨t, ht, hw0, hw1⟩ := mem_example41Op_iff.mp hw
  rw [sub_zero, euclidean2_inner, hw0, hw1]
  nlinarith [ht.1, sq_nonneg (y 0), sq_nonneg (y 1)]

/-- `example41Op` is not pseudomonotone on `example41Set`: at `x = (0, 3/5)` and `y = (1/5, 1/2)`
in `example41Set`, choosing `v = (1/25, 1/4) ∈ example41Op y` (`t = 0`) gives
`inner ℝ v (x - y) = 17 / 1000 ≥ 0`, whereas `u = (1/5, 9/25) ∈ example41Op x` (`t = 1/5`) gives
`inner ℝ u (x - y) = -1 / 250 < 0`. -/
theorem not_isSetPseudomonotoneOn_example41Op :
    ¬IsSetPseudomonotoneOn example41Set example41Op := by
  intro hpseudo
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3 / 5]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 1 / 2]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 9 / 25]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 25, 1 / 4]
  have hx : x ∈ example41Set := by
    simp only [mem_example41Set_iff, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hy : y ∈ example41Set := by
    simp only [mem_example41Set_iff, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hv : v ∈ example41Op y := by
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · simp only [v, y, Matrix.cons_val_zero]; norm_num
    · simp only [v, y, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hu : u ∈ example41Op x := by
    refine ⟨1 / 5, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · simp only [u, x, Matrix.cons_val_zero]; norm_num
    · simp only [u, x, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hv_inner : 0 ≤ inner ℝ v (x - y) := by
    rw [euclidean2_inner]
    simp only [v, x, y, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hu_inner : 0 ≤ inner ℝ u (x - y) := hpseudo x hx y hy ⟨v, hv, hv_inner⟩ u hu
  rw [euclidean2_inner] at hu_inner
  simp only [u, x, y, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hu_inner
  norm_num at hu_inner

/-- `example41Op` is not monotone on `example41Set`. -/
theorem not_isSetMonotoneOn_example41Op :
    ¬IsSetMonotoneOn example41Set example41Op :=
  fun hmono ↦ not_isSetPseudomonotoneOn_example41Op hmono.isSetPseudomonotoneOn

end Example41

/-! ### 2. Four-Dimensional Affine-Box Benchmark (`example42Set` and `example42Op`) -/

section Example42

/-- Four-dimensional affine-box feasible set
$C = \{x \in \mathbb{R}^4 \mid \sum_{i=0}^3 x_i = 1 \wedge \forall i,\; -10 \le x_i \le 10\}$ on
`EuclideanSpace ℝ (Fin 4)`. -/
def example42Set : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | (∑ i : Fin 4, x i = 1) ∧ ∀ i : Fin 4, -10 ≤ x i ∧ x i ≤ 10}

theorem example42Set_def :
    example42Set =
      {x : EuclideanSpace ℝ (Fin 4) |
        (∑ i : Fin 4, x i = 1) ∧ ∀ i : Fin 4, -10 ≤ x i ∧ x i ≤ 10} := rfl

@[simp, grind =] theorem mem_example42Set_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ example42Set ↔ (∑ i : Fin 4, x i = 1) ∧ ∀ i : Fin 4, -10 ≤ x i ∧ x i ≤ 10 := Iff.rfl

/-- Convex scalar constraint function whose zero sublevel set coincides with `example42Set`. -/
def example42SublevelFun (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  max (|(∑ i : Fin 4, x i) - 1|)
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 4 ↦ max (-10 - x i) (x i - 10))

theorem example42SublevelFun_def (x : EuclideanSpace ℝ (Fin 4)) :
    example42SublevelFun x =
      max (|(∑ i : Fin 4, x i) - 1|)
        (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 4 ↦ max (-10 - x i) (x i - 10)) := rfl

@[simp, grind =] theorem example42SublevelFun_apply (x : EuclideanSpace ℝ (Fin 4)) :
    example42SublevelFun x =
      max (|(∑ i : Fin 4, x i) - 1|)
        (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 4 ↦ max (-10 - x i) (x i - 10)) := rfl

/-- Global convexity of `example42SublevelFun` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem convexOn_example42SublevelFun : ConvexOn ℝ Set.univ example42SublevelFun := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ max_le ?_ ?_⟩
  · have hx_abs : |(∑ i : Fin 4, x i) - 1| ≤ example42SublevelFun x := le_max_left _ _
    have hy_abs : |(∑ i : Fin 4, y i) - 1| ≤ example42SublevelFun y := le_max_left _ _
    have hsum : (∑ i : Fin 4, (a • x + b • y) i) - 1 =
        a * ((∑ i : Fin 4, x i) - 1) + b * ((∑ i : Fin 4, y i) - 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      linear_combination hab
    rw [hsum]
    calc |a * ((∑ i : Fin 4, x i) - 1) + b * ((∑ i : Fin 4, y i) - 1)|
        ≤ |a * ((∑ i : Fin 4, x i) - 1)| + |b * ((∑ i : Fin 4, y i) - 1)| := abs_add_le _ _
      _ = a * |(∑ i : Fin 4, x i) - 1| + b * |(∑ i : Fin 4, y i) - 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * example42SublevelFun x + b * example42SublevelFun y := by nlinarith
  · rw [Finset.sup'_le_iff]
    intro i hi
    have hxi : max (-10 - x i) (x i - 10) ≤ example42SublevelFun x :=
      (Finset.le_sup' (fun j : Fin 4 ↦ max (-10 - x j) (x j - 10)) hi).trans (le_max_right _ _)
    have hyi : max (-10 - y i) (y i - 10) ≤ example42SublevelFun y :=
      (Finset.le_sup' (fun j : Fin 4 ↦ max (-10 - y j) (y j - 10)) hi).trans (le_max_right _ _)
    refine max_le ?_ ?_
    · have hx1 : -10 - x i ≤ example42SublevelFun x := (le_max_left _ _).trans hxi
      have hy1 : -10 - y i ≤ example42SublevelFun y := (le_max_left _ _).trans hyi
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
    · have hx2 : x i - 10 ≤ example42SublevelFun x := (le_max_right _ _).trans hxi
      have hy2 : y i - 10 ≤ example42SublevelFun y := (le_max_right _ _).trans hyi
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith

/-- Exact representation of `example42Set` as `sublevelSet example42SublevelFun`. -/
theorem example42Set_eq_sublevelSet : example42Set = sublevelSet example42SublevelFun := by
  ext x
  simp only [mem_example42Set_iff, mem_sublevelSet_iff, example42SublevelFun_apply, max_le_iff,
    Finset.sup'_le_iff, Finset.mem_univ, forall_const]
  refine ⟨fun ⟨hsum, hbox⟩ ↦ ⟨by rw [hsum, sub_self, abs_zero], fun i ↦ ?_⟩,
    fun ⟨habs, hbox⟩ ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · exact ⟨by linarith [(hbox i).1], by linarith [(hbox i).2]⟩
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)
  · exact ⟨by linarith [(hbox i).1], by linarith [(hbox i).2]⟩

/-- Standard basis vector `(1, 0, 0, 0)` belongs to `example42Set`. -/
theorem single_zero_one_mem_example42Set :
    EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ example42Set := by
  rw [mem_example42Set_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Fin.sum_univ_four]
    simp
  · fin_cases i
    · simpa using (by norm_num : (-10 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 10)
    · simp
    · simp
    · simp

/-- `example42Set` is nonempty. -/
theorem example42Set_nonempty : example42Set.Nonempty :=
  ⟨EuclideanSpace.single 0 1, single_zero_one_mem_example42Set⟩

/-- `example42Set` is closed in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isClosed_example42Set : IsClosed example42Set := by
  rw [example42Set_eq_sublevelSet]
  exact isClosed_sublevelSet_of_convexOn_univ convexOn_example42SublevelFun

/-- `example42Set` is compact in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isCompact_example42Set : IsCompact example42Set := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 20).of_isClosed_subset
    isClosed_example42Set fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  obtain ⟨-, hbox⟩ := mem_example42Set_iff.mp hx
  have hsq : ‖x‖ ^ 2 ≤ (20 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 := hbox 0
    have h1 := hbox 1
    have h2 := hbox 2
    have h3 := hbox 3
    nlinarith
  nlinarith [norm_nonneg x]

/-- `example42Set` is convex in `EuclideanSpace ℝ (Fin 4)`. -/
theorem convex_example42Set : Convex ℝ example42Set := by
  rw [example42Set_eq_sublevelSet]
  exact convex_sublevelSet convexOn_example42SublevelFun

/-- Four-dimensional multi-valued operator
$A(x) = \{w \in \mathbb{R}^4 \mid \exists t \in [1/10, 1/5],\;
w_0 = t + x_0 \wedge w_1 = x_0 \wedge w_2 = x_0 \wedge w_3 = x_0\}$ on `EuclideanSpace ℝ (Fin 4)`.
-/
def example42Op (x : EuclideanSpace ℝ (Fin 4)) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {w | ∃ t ∈ Set.Icc (1 / 10 : ℝ) (1 / 5),
    w 0 = t + x 0 ∧ w 1 = x 0 ∧ w 2 = x 0 ∧ w 3 = x 0}

theorem example42Op_def (x : EuclideanSpace ℝ (Fin 4)) :
    example42Op x =
      {w | ∃ t ∈ Set.Icc (1 / 10 : ℝ) (1 / 5),
        w 0 = t + x 0 ∧ w 1 = x 0 ∧ w 2 = x 0 ∧ w 3 = x 0} := rfl

@[simp, grind =] theorem mem_example42Op_iff {x w : EuclideanSpace ℝ (Fin 4)} :
    w ∈ example42Op x ↔
      ∃ t ∈ Set.Icc (1 / 10 : ℝ) (1 / 5),
        w 0 = t + x 0 ∧ w 1 = x 0 ∧ w 2 = x 0 ∧ w 3 = x 0 := Iff.rfl

/-- Parameterized image representation of `example42Op x` over `Set.Icc (1 / 10 : ℝ) (1 / 5)`. -/
theorem example42Op_eq_image (x : EuclideanSpace ℝ (Fin 4)) :
    example42Op x =
      (fun t : ℝ ↦ WithLp.toLp 2 ![t + x 0, x 0, x 0, x 0]) '' Set.Icc (1 / 10 : ℝ) (1 / 5) := by
  ext w
  simp only [mem_example42Op_iff, mem_image]
  refine ⟨fun ⟨t, ht, hw0, hw1, hw2, hw3⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, htw⟩ ↦ ⟨t, ht, ?_⟩⟩
  · ext i
    fin_cases i
    · exact hw0.symm
    · exact hw1.symm
    · exact hw2.symm
    · exact hw3.symm
  · rw [← htw]
    exact ⟨rfl, rfl, rfl, rfl⟩

private lemma continuous_example42Param :
    Continuous (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
      WithLp.toLp 2 ![p.2 + p.1 0, p.1 0, p.1 0, p.1 0]) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hx0 : Continuous (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.1 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_fst
  fin_cases i
  · exact continuous_snd.add hx0
  · exact hx0
  · exact hx0
  · exact hx0

/-- At every `x : EuclideanSpace ℝ (Fin 4)`, `example42Op x` is nonempty. -/
theorem example42Op_nonempty (x : EuclideanSpace ℝ (Fin 4)) : (example42Op x).Nonempty := by
  rw [example42Op_eq_image]
  exact (nonempty_Icc.mpr (by norm_num)).image _

/-- At every `x : EuclideanSpace ℝ (Fin 4)`, `example42Op x` is compact. -/
theorem isCompact_example42Op (x : EuclideanSpace ℝ (Fin 4)) : IsCompact (example42Op x) := by
  rw [example42Op_eq_image]
  exact isCompact_image_of_continuous isCompact_Icc
    (φ := fun (z : EuclideanSpace ℝ (Fin 4)) (t : ℝ) ↦ WithLp.toLp 2 ![t + z 0, z 0, z 0, z 0])
    continuous_example42Param x

/-- At every `x : EuclideanSpace ℝ (Fin 4)`, `example42Op x` is closed. -/
theorem isClosed_example42Op (x : EuclideanSpace ℝ (Fin 4)) : IsClosed (example42Op x) :=
  (isCompact_example42Op x).isClosed

/-- At every `x : EuclideanSpace ℝ (Fin 4)`, `example42Op x` is convex. -/
theorem convex_example42Op (x : EuclideanSpace ℝ (Fin 4)) : Convex ℝ (example42Op x) := by
  rintro u ⟨s, hs, hu0, hu1, hu2, hu3⟩ v ⟨t, ht, hv0, hv1, hv2, hv3⟩ a b ha hb hab
  refine ⟨a * s + b * t, convex_Icc (1 / 10 : ℝ) (1 / 5) hs ht ha hb hab, ?_, ?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0, hv0]
    linear_combination x 0 * hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1, hv1]
    linear_combination x 0 * hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu2, hv2]
    linear_combination x 0 * hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu3, hv3]
    linear_combination x 0 * hab

/-- Global upper hemicontinuity of `example42Op` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem upperHemicontinuous_example42Op : UpperHemicontinuous example42Op := by
  have heq : example42Op = fun x : EuclideanSpace ℝ (Fin 4) ↦
      (fun t : ℝ ↦ WithLp.toLp 2 ![t + x 0, x 0, x 0, x 0]) '' Set.Icc (1 / 10 : ℝ) (1 / 5) :=
    funext example42Op_eq_image
  rw [heq]
  exact upperHemicontinuous_image_of_isCompact isCompact_Icc
    (φ := fun (z : EuclideanSpace ℝ (Fin 4)) (t : ℝ) ↦ WithLp.toLp 2 ![t + z 0, z 0, z 0, z 0])
    continuous_example42Param

/-- Global lower hemicontinuity of `example42Op` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem lowerHemicontinuous_example42Op : LowerHemicontinuous example42Op := by
  have heq : example42Op = fun x : EuclideanSpace ℝ (Fin 4) ↦
      (fun t : ℝ ↦ WithLp.toLp 2 ![t + x 0, x 0, x 0, x 0]) '' Set.Icc (1 / 10 : ℝ) (1 / 5) :=
    funext example42Op_eq_image
  rw [heq]
  exact lowerHemicontinuous_image_of_continuous _
    (φ := fun (z : EuclideanSpace ℝ (Fin 4)) (t : ℝ) ↦ WithLp.toLp 2 ![t + z 0, z 0, z 0, z 0])
    continuous_example42Param

/-- Global set-valued continuity (both upper and lower hemicontinuity) of `example42Op`. -/
theorem isSetValuedContinuous_example42Op : IsSetValuedContinuous example42Op :=
  ⟨upperHemicontinuous_example42Op, lowerHemicontinuous_example42Op⟩

/-- Set-valued continuity of `example42Op` on `example42Set`. -/
theorem isSetValuedContinuousOn_example42Op :
    IsSetValuedContinuousOn example42Op example42Set :=
  isSetValuedContinuous_example42Op.isSetValuedContinuousOn example42Set

/-- Sum-cancellation inner-product identity on `example42Set`: for any `x, y ∈ example42Set` and
any vector `w = (t + c, c, c, c)`, the affine constraint `∑ i, x i = 1 = ∑ i, y i` cancels `c` and
yields `inner ℝ w (x - y) = t * (x 0 - y 0)`. -/
theorem inner_sub_eq_mul_of_mem_example42Set {x y w : EuclideanSpace ℝ (Fin 4)} {t c : ℝ}
    (hx : x ∈ example42Set) (hy : y ∈ example42Set)
    (hw0 : w 0 = t + c) (hw1 : w 1 = c) (hw2 : w 2 = c) (hw3 : w 3 = c) :
    inner ℝ w (x - y) = t * (x 0 - y 0) := by
  have hxsum : x 0 + x 1 + x 2 + x 3 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using (mem_example42Set_iff.mp hx).1
  have hysum : y 0 + y 1 + y 2 + y 3 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using (mem_example42Set_iff.mp hy).1
  rw [euclidean4_inner, hw0, hw1, hw2, hw3]
  simp only [PiLp.sub_apply]
  linear_combination c * hxsum - c * hysum

/-- `example42Op` is pseudomonotone on `example42Set`. -/
theorem isSetPseudomonotoneOn_example42Op :
    IsSetPseudomonotoneOn example42Set example42Op := by
  intro x hx y hy ⟨v, hv, hv_in⟩ u hu
  obtain ⟨s, hs, hv0, hv1, hv2, hv3⟩ := mem_example42Op_iff.mp hv
  obtain ⟨t, ht, hu0, hu1, hu2, hu3⟩ := mem_example42Op_iff.mp hu
  rw [inner_sub_eq_mul_of_mem_example42Set hx hy hv0 hv1 hv2 hv3] at hv_in
  rw [inner_sub_eq_mul_of_mem_example42Set hx hy hu0 hu1 hu2 hu3]
  have hs_pos : 0 < s := by linarith [hs.1]
  have ht_nonneg : 0 ≤ t := by linarith [ht.1]
  have hdiff_nonneg : 0 ≤ x 0 - y 0 := nonneg_of_mul_nonneg_right hv_in hs_pos
  exact mul_nonneg ht_nonneg hdiff_nonneg

/-- `example42Op` is not monotone on `example42Set`: at `x = (1, 0, 0, 0)` and `y = (0, 1, 0, 0)`
in `example42Set`, choosing `u ∈ example42Op x` with `t = 1 / 10` and `v ∈ example42Op y` with
`t = 1 / 5` yields `inner ℝ (u - v) (x - y) = -1 / 10 < 0`. -/
theorem not_isSetMonotoneOn_example42Op :
    ¬IsSetMonotoneOn example42Set example42Op := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 0, 0]
  let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![11 / 10, 1, 1, 1]
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 5, 0, 0, 0]
  have hx : x ∈ example42Set := by
    rw [mem_example42Set_iff, Fin.sum_univ_four]
    refine ⟨by simp [x], fun i ↦ ?_⟩
    dsimp only [x]; fin_cases i <;> norm_num
  have hy : y ∈ example42Set := by
    rw [mem_example42Set_iff, Fin.sum_univ_four]
    refine ⟨by simp [y], fun i ↦ ?_⟩
    dsimp only [y]; fin_cases i <;> norm_num
  have hu : u ∈ example42Op x := by
    refine ⟨1 / 10, ⟨by norm_num, by norm_num⟩, ?_, rfl, rfl, rfl⟩
    simp only [u, x, Matrix.cons_val_zero]; norm_num
  have hv : v ∈ example42Op y := by
    refine ⟨1 / 5, ⟨by norm_num, by norm_num⟩, ?_, rfl, rfl, rfl⟩
    simp only [v, y, Matrix.cons_val_zero]; norm_num
  have hge := hmono x hx y hy u hu v hv
  rw [inner_sub_left,
    inner_sub_eq_mul_of_mem_example42Set hx hy (t := 1 / 10) (c := 1)
      (by simp only [u, Matrix.cons_val_zero]; norm_num) rfl rfl rfl,
    inner_sub_eq_mul_of_mem_example42Set hx hy (t := 1 / 5) (c := 0)
      (by simp [v]) rfl rfl rfl] at hge
  simp only [x, y, Matrix.cons_val_zero] at hge
  norm_num at hge

/-- `example42Op` satisfies `HasMintySolutionProperty` on `example42Set`. -/
theorem hasMintySolutionProperty_example42Op :
    HasMintySolutionProperty example42Set example42Op :=
  isSetPseudomonotoneOn_example42Op.hasMintySolutionProperty

/-- Feasible witness `(-10, 10, 1, 0)` attaining the lower bound `x 0 = -10` in `example42Set`. -/
private lemma witness_neg_ten_mem_example42Set :
    WithLp.toLp 2 ![-10, 10, 1, 0] ∈ example42Set := by
  rw [mem_example42Set_iff, Fin.sum_univ_four]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  fin_cases i <;> norm_num

/-- Exact characterization of solutions to
$\mathrm{MVI}(\mathrm{example42Op}, \mathrm{example42Set})$: `xStar` solves the variational
inequality if and only if `xStar ∈ example42Set` and `xStar 0 = -10`. -/
theorem isMVISolution_example42Op_iff {xStar : EuclideanSpace ℝ (Fin 4)} :
    IsMVISolution example42Set example42Op xStar ↔ xStar ∈ example42Set ∧ xStar 0 = -10 := by
  refine ⟨fun ⟨wStar, hxC, hwStar, hsol⟩ ↦ ⟨hxC, ?_⟩, fun ⟨hxC, hx0⟩ ↦ ?_⟩
  · obtain ⟨t, ht, hw0, hw1, hw2, hw3⟩ := mem_example42Op_iff.mp hwStar
    have hlow : -10 ≤ xStar 0 := ((mem_example42Set_iff.mp hxC).2 0).1
    have htest := hsol (WithLp.toLp 2 ![-10, 10, 1, 0]) witness_neg_ten_mem_example42Set
    rw [inner_sub_eq_mul_of_mem_example42Set witness_neg_ten_mem_example42Set hxC
      hw0 hw1 hw2 hw3] at htest
    simp only [Matrix.cons_val_zero] at htest
    have ht_pos : 0 < t := by linarith [ht.1]
    have hle : 0 ≤ -10 - xStar 0 := nonneg_of_mul_nonneg_right htest ht_pos
    linarith
  · obtain ⟨wStar, hwStar⟩ := example42Op_nonempty xStar
    obtain ⟨t, ht, hw0, hw1, hw2, hw3⟩ := mem_example42Op_iff.mp hwStar
    refine ⟨wStar, hxC, hwStar, fun y hy ↦ ?_⟩
    rw [inner_sub_eq_mul_of_mem_example42Set hy hxC hw0 hw1 hw2 hw3, hx0]
    have hy0 : -10 ≤ y 0 := ((mem_example42Set_iff.mp hy).2 0).1
    have ht_nonneg : 0 ≤ t := by linarith [ht.1]
    exact mul_nonneg ht_nonneg (by linarith)

/-- Membership in `mviSolutionSet example42Set example42Op` holds if and only if
`xStar ∈ example42Set` and `xStar 0 = -10`. -/
@[grind =] theorem mem_mviSolutionSet_example42Op_iff {xStar : EuclideanSpace ℝ (Fin 4)} :
    xStar ∈ mviSolutionSet example42Set example42Op ↔
      xStar ∈ example42Set ∧ xStar 0 = -10 :=
  isMVISolution_example42Op_iff

/-- Explicit set description of `mviSolutionSet example42Set example42Op`. -/
theorem mviSolutionSet_example42Op :
    mviSolutionSet example42Set example42Op = {xStar ∈ example42Set | xStar 0 = -10} := by
  ext xStar
  exact mem_mviSolutionSet_example42Op_iff

/-- The vector `(-10, 10, 1, 0)` belongs to `mviSolutionSet example42Set example42Op`. -/
theorem example42WitnessSol_mem_mviSolutionSet :
    WithLp.toLp 2 ![-10, 10, 1, 0] ∈ mviSolutionSet example42Set example42Op :=
  mem_mviSolutionSet_example42Op_iff.mpr ⟨witness_neg_ten_mem_example42Set, rfl⟩

/-- The solution set `mviSolutionSet example42Set example42Op` is nonempty. -/
theorem mviSolutionSet_example42Op_nonempty :
    (mviSolutionSet example42Set example42Op).Nonempty :=
  ⟨WithLp.toLp 2 ![-10, 10, 1, 0], example42WitnessSol_mem_mviSolutionSet⟩

end Example42

/-! ### 3. Experimental Inertial-Parameter Threshold Analysis and Benchmark Convergence -/

section ParameterAnalysis

/-- For the two-dimensional benchmark's empirical parameter choice
`(μ, γ, α) = (0.98, 0.91, 0.03)`, the step-size parameters `μ, γ` lie in `(0, 1)` and `α` lies in
`[0, 1)`. -/
theorem example41Params_in_openUnitInterval :
    (0 < (0.98 : ℝ) ∧ (0.98 : ℝ) < 1) ∧
      (0 < (0.91 : ℝ) ∧ (0.91 : ℝ) < 1) ∧
      (0 ≤ (0.03 : ℝ) ∧ (0.03 : ℝ) < 1) := by
  norm_num

/-- At `μ = 0.98` (where `τ = 2 / (μ + 1) - 1 = 1 / 99`), the empirical inertial parameter
`α = 0.03` exceeds the sufficient Lyapunov bound `inertialThreshold 0.98`. -/
theorem not_example41Alpha_lt_inertialThreshold :
    ¬((0.03 : ℝ) < inertialThreshold 0.98) := by
  rw [inertialThreshold_apply]
  have harg : 8 * (2 / ((0.98 : ℝ) + 1) - 1) + 1 = 107 / 99 := by norm_num
  have hsqrt_lt : Real.sqrt (107 / 99 : ℝ) < 11 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_nonneg : 0 ≤ Real.sqrt (107 / 99 : ℝ) := Real.sqrt_nonneg _
  rw [harg, not_lt]
  have hden_pos : 0 < Real.sqrt (107 / 99 : ℝ) + 3 := by linarith
  have hbound : 1 - 4 / (Real.sqrt (107 / 99 : ℝ) + 3) < 1 / 41 := by
    rw [sub_lt_comm, lt_div_iff₀ hden_pos]
    linarith
  linarith

/-- At `μ = 0.98`, the positive inertial bound `α = 0.009` strictly satisfies
`0 < α < inertialThreshold 0.98`. -/
theorem example41AdmissibleAlpha_lt_inertialThreshold :
    0 < (0.009 : ℝ) ∧ (0.009 : ℝ) < inertialThreshold 0.98 := by
  rw [inertialThreshold_apply]
  refine ⟨by norm_num, ?_⟩
  have harg : 8 * (2 / ((0.98 : ℝ) + 1) - 1) + 1 = 107 / 99 := by norm_num
  have hsqrt_gt : (1.039 : ℝ) < Real.sqrt (107 / 99 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [harg]
  have hden_pos : 0 < Real.sqrt (107 / 99 : ℝ) + 3 := by linarith
  rw [lt_sub_comm, div_lt_iff₀ hden_pos]
  linarith

/-- For the four-dimensional benchmark's empirical parameter choice
`(μ, γ, α) = (0.14, 0.10, 0.72)`, the step-size parameters `μ, γ` lie in `(0, 1)` and `α` lies in
`[0, 1)`. -/
theorem example42Params_in_openUnitInterval :
    (0 < (0.14 : ℝ) ∧ (0.14 : ℝ) < 1) ∧
      (0 < (0.10 : ℝ) ∧ (0.10 : ℝ) < 1) ∧
      (0 ≤ (0.72 : ℝ) ∧ (0.72 : ℝ) < 1) := by
  norm_num

/-- At `μ = 0.14` (where `τ = 43 / 57`), the empirical inertial parameter `α = 0.72` exceeds the
sufficient Lyapunov bound `inertialThreshold 0.14`. -/
theorem not_example42Alpha_lt_inertialThreshold :
    ¬((0.72 : ℝ) < inertialThreshold 0.14) := by
  rw [not_lt]
  have hlt := (inertialThreshold_pos_and_lt_one_third (μ := 0.14) (by norm_num) (by norm_num)).2
  linarith

/-- At `μ = 0.14`, the positive inertial bound `α = 0.29` strictly satisfies
`0 < α < inertialThreshold 0.14`. -/
theorem example42AdmissibleAlpha_lt_inertialThreshold :
    0 < (0.29 : ℝ) ∧ (0.29 : ℝ) < inertialThreshold 0.14 := by
  rw [inertialThreshold_apply]
  refine ⟨by norm_num, ?_⟩
  have harg : 8 * (2 / ((0.14 : ℝ) + 1) - 1) + 1 = 401 / 57 := by norm_num
  have hsqrt_gt : (2.65 : ℝ) < Real.sqrt (401 / 57 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [harg]
  have hden_pos : 0 < Real.sqrt (401 / 57 : ℝ) + 3 := by linarith
  rw [lt_sub_comm, div_lt_iff₀ hden_pos]
  linarith

/-- End-to-end global strong convergence of the Procedure A inertial Tseng extragradient sequence
`inertialTsengProcedureASeq` on the two-dimensional non-monotone multi-valued box benchmark
`(example41SublevelFun, example41Op)` at `(μ, γ, α) = (0.98, 0.91, 0.009)`: for every initial pair
`xTilde₀, xTilde₁ : EuclideanSpace ℝ (Fin 2)`, the generated sequence converges strongly to `0`. -/
theorem tendsto_inertialTsengProcedureASeq_example41
    (xTilde₀ xTilde₁ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (inertialTsengProcedureASeq example41SublevelFun example41Op 0.98 0.91
        (fun _ ↦ 0.009) xTilde₀ xTilde₁)
      atTop (𝓝 0) := by
  have hslater : ∃ z₀ : EuclideanSpace ℝ (Fin 2), example41SublevelFun z₀ < 0 :=
    ⟨WithLp.toLp 2 ![5, 5], example41SublevelFun_slater⟩
  have hMinty : HasMintySolutionProperty (sublevelSet example41SublevelFun) example41Op :=
    example41Set_eq_sublevelSet ▸ hasMintySolutionProperty_example41Op
  have hS : (mviSolutionSet (sublevelSet example41SublevelFun) example41Op).Nonempty :=
    example41Set_eq_sublevelSet ▸ mviSolutionSet_example41Op_nonempty
  obtain ⟨xBar, hxBar, hlim⟩ :=
    exists_mem_mviSolutionSet_and_tendsto_inertialTsengProcedureASeq (γ := 0.91)
      convexOn_example41SublevelFun hslater isSetValuedContinuous_example41Op example41Op_nonempty
      (fun z _ ↦ isCompact_example41Op z) hMinty hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      example41AdmissibleAlpha_lt_inertialThreshold.2 xTilde₀ xTilde₁
  rw [← example41Set_eq_sublevelSet, mviSolutionSet_example41Op, mem_singleton_iff] at hxBar
  exact hxBar ▸ hlim

/-- End-to-end global strong convergence of the metric-projection inertial Tseng extragradient
sequence `inertialTsengProjSeq` on `(example41Set, example41Op)` at
`(μ, γ, α) = (0.98, 0.91, 0.009)` from arbitrary initial points `xTilde₀, xTilde₁`. -/
theorem tendsto_inertialTsengProjSeq_example41
    (xTilde₀ xTilde₁ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (inertialTsengProjSeq example41Set example41Op 0.98 0.91
        (fun _ ↦ 0.009) xTilde₀ xTilde₁)
      atTop (𝓝 0) := by
  obtain ⟨xBar, hxBar, hlim⟩ :=
    exists_mem_mviSolutionSet_and_tendsto_inertialTsengProjSeq (γ := 0.91)
      isClosed_example41Set convex_example41Set isSetValuedContinuous_example41Op
      example41Op_nonempty (fun z _ ↦ isCompact_example41Op z)
      hasMintySolutionProperty_example41Op mviSolutionSet_example41Op_nonempty
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      example41AdmissibleAlpha_lt_inertialThreshold.2 xTilde₀ xTilde₁
  rw [mviSolutionSet_example41Op, mem_singleton_iff] at hxBar
  exact hxBar ▸ hlim

/-- End-to-end global strong convergence of the inertial Tseng extragradient sequence
`inertialTsengProjSeq` on the four-dimensional pseudomonotone non-monotone affine-box benchmark
`(example42Set, example42Op)` at `(μ, γ, α) = (0.14, 0.10, 0.29)`: for every initial pair
`xTilde₀, xTilde₁ : EuclideanSpace ℝ (Fin 4)`, the generated sequence converges strongly to a
point `xBar ∈ example42Set` with `xBar 0 = -10`. -/
theorem exists_tendsto_inertialTsengProjSeq_example42
    (xTilde₀ xTilde₁ : EuclideanSpace ℝ (Fin 4)) :
    ∃ xBar ∈ example42Set, xBar 0 = -10 ∧
      Tendsto
        (inertialTsengProjSeq example42Set example42Op 0.14 0.10
          (fun _ ↦ 0.29) xTilde₀ xTilde₁)
        atTop (𝓝 xBar) := by
  obtain ⟨xBar, hxBar, hlim⟩ :=
    exists_mem_mviSolutionSet_and_tendsto_inertialTsengProjSeq_of_pseudomonotone (γ := 0.10)
      isClosed_example42Set convex_example42Set isSetValuedContinuous_example42Op
      example42Op_nonempty (fun z _ ↦ isCompact_example42Op z)
      isSetPseudomonotoneOn_example42Op mviSolutionSet_example42Op_nonempty
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      example42AdmissibleAlpha_lt_inertialThreshold.2 xTilde₀ xTilde₁
  obtain ⟨hxC, hx0⟩ := mem_mviSolutionSet_example42Op_iff.mp hxBar
  exact ⟨xBar, hxC, hx0, hlim⟩

end ParameterAnalysis

end Papers.«arxiv_2011_12825»
