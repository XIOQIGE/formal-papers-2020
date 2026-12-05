module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Berger, Alexander Lindner, "A
   Cramér–Wold device for infinite divisibility of Zd-valued distributions", arXiv:2011.08530,
   https://arxiv.org/abs/2011.08530, DOI: https://doi.org/10.3150/21-bej1386. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WienerLogarithm
public import PaperLib.Probability.Distributions.InfinitelyDivisible.Basic
public import PaperLib.Probability.Distributions.InfinitelyDivisible.SignedLevy
public import PaperLib.Probability.Distributions.InfinitelyDivisible.WeakClosure
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Papers.arxiv_2011_08530.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Directional Projections, Sphere-Cone Zero-Freeness, and the Affine-Lattice Counterexample

This module develops (`namespace Papers.arxiv_2011_08530`) the one-dimensional directional
projection law $\mathcal{L}(a^T X)$ (`projLaw`), weak continuity and closedness of infinitely
divisible projection directions, the Section 4 `(v) → (iv)` sphere-cone zero-freeness and
$\mathbb{Q}$-linear independence theorem for coordinatewise $2\pi$-periodic characteristic
functions, and the explicit two-dimensional counterexample to a naive word-for-word reading of
Remark 4.2(b) in Berger and Lindner's paper *A Cramér–Wold device for infinite divisibility of
$\mathbb{Z}^d$-valued distributions* (`main.tex`,
`arXiv:2011.08530`).

## Main declarations

* `projLaw`, `projLaw_eq_map_inner`, `isProbabilityMeasure_projLaw`, `projLaw_smul`,
  `charFun_projLaw`, `charFun_projLaw_one`: one-dimensional inner-product projection law
  $\mathcal{L}(\langle a, X \rangle_{\mathbb{R}})$ and its characteristic function identity
  $\widehat{\mathcal{L}(\langle a, X \rangle)}(u) = \widehat{\mu}(u a)$.
* `projLaw_affine`, `isInfinitelyDivisible_projLaw_affine_iff`, `inner_toEuclideanCLM_add`,
  `projLaw_toEuclideanCLM_add`, `isInfinitelyDivisible_projLaw_toEuclideanCLM_add_iff`,
  `isInfinitelyDivisible_map_toEuclideanCLM_add_iff`: adjoint and matrix-transpose identities for
  directional projections and affine pushforwards $L X + v$ and $A Y + v$.
* `tendsto_projLaw`, `isClosed_setOf_isInfinitelyDivisible_projLaw`,
  `isInfinitelyDivisible_projLaw_smul`: weak continuity of $a \mapsto
  \mathcal{L}(\langle a, X \rangle_{\mathbb{R}})$ and closedness / cone-invariance of infinitely
  divisible projection directions.
* `isCoordTwoPiPeriodic_charFun_of_intLattice`,
  `charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq`,
  `charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq_intLattice`: coordinate
  $2\pi$-periodicity of $\mathbb{Z}^d$-supported characteristic functions and the complete
  `(v) → (iv)` sphere-cone deduction of global zero-freeness and existence of an infinitely
  divisible $\mathbb{Q}$-linearly independent direction.
* `remarkCounterexampleProb`, `remarkCounterexampleLatticeRV`, `remarkCounterexampleMatrix`,
  `remarkCounterexampleAffineRV`, `remarkCounterexampleDir`,
  `exists_affineLattice_counterexample_cond_iv`: explicit 2D counterexample showing that for an
  affine lattice $X = A Y + v$ ($\det A = 1$), testing $\mathbb{Q}$-linear independence on the
  coordinates of $a$ rather than $A^T a$ fails even when $\widehat{\mathcal{L}(X)}$ is everywhere
  nonzero.

## Source correspondence

* `main.tex`:
  * Section 4 (,  proof `(v) \Rightarrow (iv)`, line 294):
    `projLaw`, `tendsto_projLaw`, `isClosed_setOf_isInfinitelyDivisible_projLaw`,
    `isInfinitelyDivisible_projLaw_smul`, `isCoordTwoPiPeriodic_charFun_of_intLattice`,
    `charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq`,
    `charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq_intLattice`.
  * Section 4, Remark 4.2(b) (line 302):
    `inner_toEuclideanCLM_add`, `projLaw_toEuclideanCLM_add`,
    `isInfinitelyDivisible_projLaw_toEuclideanCLM_add_iff`,
    `isInfinitelyDivisible_map_toEuclideanCLM_add_iff`,
    `remarkCounterexampleProb`, `remarkCounterexampleLatticeRV`, `remarkCounterexampleMatrix`,
    `remarkCounterexampleAffineRV`, `remarkCounterexampleDir`,
    `exists_affineLattice_counterexample_cond_iv`.

## Formalization Notes

* In Remark 4.2(b) (`main.tex` line 302), the formula $a^T Y = (a^T A) X + a^T v$'' is a slip for
  $\langle a, X \rangle = \langle A^T a, Y \rangle + \langle a, v \rangle$ (proven in
  `inner_toEuclideanCLM_add`), and condition (iv) of `\ref{thm-CW}` does not carry over word for
  word if $\mathbb{Q}$-linear independence is imposed on the coordinates of $a$ instead of the
  coordinates of $A^T a$: `exists_affineLattice_counterexample_cond_iv` exhibits a $\mathbb{Z}^2$
  random vector $Y$, a matrix $A \in \mathrm{SL}_2(\mathbb{R})$ with $X = A Y$, and
  $a = (1, \sqrt{2})^T$ with $\mathbb{Q}$-linearly independent coordinates such that
  $\widehat{\mathcal{L}(X)}(z) \neq 0$ for all $z \in \mathbb{R}^2$ and
  $\mathcal{L}(\langle a, X \rangle) = \delta_0$ is infinitely divisible, while neither
  $\mathcal{L}(X)$ nor $\mathcal{L}(Y)$ is infinitely divisible.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MeasureTheory NNReal

namespace Papers.arxiv_2011_08530

/-! ### 1. Directional Projection Law (`projLaw`), Affine Adjoints, and Weak Continuity -/

section ProjLaw

variable {Ω : Type*} [MeasurableSpace Ω]

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The one-dimensional directional projection law $\mathcal{L}(\langle a, X \rangle_{\mathbb{R}})$
of an `E`-valued random variable `X : Ω → E` under `P : Measure Ω` along `a : E`. -/
def projLaw (P : Measure Ω) (X : Ω → E) (a : E) : Measure ℝ :=
  P.map (fun ω ↦ ⟪a, X ω⟫_ℝ)

/-- Definitional equation for `projLaw`. -/
theorem projLaw_def (P : Measure Ω) (X : Ω → E) (a : E) :
    projLaw P X a = P.map (fun ω ↦ ⟪a, X ω⟫_ℝ) := by
  rfl

@[simp]
theorem projLaw_zero (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) :
    projLaw P X (0 : E) = Measure.dirac 0 := by
  rw [projLaw_def]
  simp

section Borel

variable [MeasurableSpace E] [BorelSpace E]

/-- `projLaw P X a` equals the pushforward of `P.map X` under `x ↦ ⟪a, x⟫_ℝ`. -/
theorem projLaw_eq_map_inner {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P) (a : E) :
    projLaw P X a = (P.map X).map (fun x ↦ ⟪a, x⟫_ℝ) := by
  have hg : Measurable (fun x : E ↦ ⟪a, x⟫_ℝ) := Continuous.measurable (by fun_prop)
  rw [projLaw_def]
  exact (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX).symm

/-- For any probability measure `P` and `P`-a.e. measurable `X : Ω → E`, `projLaw P X a` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_projLaw (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → E} (hX : AEMeasurable X P) (a : E) :
    IsProbabilityMeasure (projLaw P X a) := by
  have hae : AEMeasurable (fun ω ↦ ⟪a, X ω⟫_ℝ) P :=
    (innerSL ℝ a).continuous.measurable.comp_aemeasurable hX
  exact (Measure.isProbabilityMeasure_map_iff hae).mpr inferInstance

/-- Scaling the projection direction `a` by `r : ℝ` pushes `projLaw P X a` forward under
`y ↦ r * y`. -/
theorem projLaw_smul {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P) (r : ℝ) (a : E) :
    projLaw P X (r • a) = (projLaw P X a).map (fun y ↦ r * y) := by
  have hae : AEMeasurable (fun ω ↦ ⟪a, X ω⟫_ℝ) P :=
    (innerSL ℝ a).continuous.measurable.comp_aemeasurable hX
  rw [projLaw_def, projLaw_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_const_mul r).aemeasurable hae]
  congr 1 with ω
  simp [real_inner_smul_left]

/-- Characteristic function of the directional projection law:
`charFun (projLaw P X a) u = charFun (P.map X) (u • a)`. -/
theorem charFun_projLaw {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P) (a : E) (u : ℝ) :
    charFun (projLaw P X a) u = charFun (P.map X) (u • a) := by
  have hg : Measurable (fun x : E ↦ ⟪a, x⟫_ℝ) := Continuous.measurable (by fun_prop)
  rw [projLaw_eq_map_inner hX, charFun_apply_real, charFun_apply,
    integral_map hg.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, real_inner_comm x a, Complex.ofReal_mul]

/-- Evaluating the characteristic function of `projLaw P X a` at `1` recovers `charFun (P.map X) a`.
-/
@[simp]
theorem charFun_projLaw_one {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P) (a : E) :
    charFun (projLaw P X a) 1 = charFun (P.map X) a := by
  simpa using charFun_projLaw hX a 1

/-- If `projLaw P X a` is infinitely divisible, then `projLaw P X (r • a)` is infinitely divisible
for every scalar `r : ℝ`. -/
theorem isInfinitelyDivisible_projLaw_smul {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P)
    {a : E} (ha : IsInfinitelyDivisible (projLaw P X a)) (r : ℝ) :
    IsInfinitelyDivisible (projLaw P X (r • a)) := by
  rw [projLaw_smul hX r a]
  exact ha.map_continuousLinearMap (ContinuousLinearMap.lsmul ℝ ℝ r)

/-- Weak continuity of directional projections: if `c n → c₀` in `E`, then `projLaw P X (c n)`
converges weakly to `projLaw P X c₀` in `ProbabilityMeasure ℝ`. -/
theorem tendsto_projLaw {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEMeasurable X P) {c : ℕ → E} {c₀ : E} (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto
      (fun n : ℕ ↦
        (⟨projLaw P X (c n), isProbabilityMeasure_projLaw P hX (c n)⟩ : ProbabilityMeasure ℝ))
      atTop
      (nhds (X := ProbabilityMeasure ℝ)
        ⟨projLaw P X c₀, isProbabilityMeasure_projLaw P hX c₀⟩) := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hcont_cf : Continuous (charFun (P.map X)) := by
    have heq : charFun (P.map X) =
        fun t ↦ VectorFourier.fourierIntegral Real.probChar (P.map X) (innerₗ E) 1 (-t) :=
      funext charFun_eq_fourierIntegral
    rw [heq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_probChar continuous_inner
      (integrable_const (1 : ℂ))).comp continuous_neg
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_projLaw hX]
  exact (hcont_cf.tendsto (u • c₀)).comp (hc.const_smul u)

/-- The set of directions `{a : E | IsInfinitelyDivisible (projLaw P X a)}` is closed in `E`. -/
theorem isClosed_setOf_isInfinitelyDivisible_projLaw {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hX : AEMeasurable X P) :
    IsClosed {a : E | IsInfinitelyDivisible (projLaw P X a)} := by
  refine IsSeqClosed.isClosed fun c c₀ hc_mem hc_lim ↦ ?_
  have hweak := tendsto_projLaw hX hc_lim
  exact isInfinitelyDivisible_of_tendsto
    (μseq := fun n ↦ ⟨projLaw P X (c n), isProbabilityMeasure_projLaw P hX (c n)⟩)
    (μ₀ := ⟨projLaw P X c₀, isProbabilityMeasure_projLaw P hX c₀⟩)
    (fun n ↦ hc_mem n) hweak

end Borel

end BasicAPI

section AffineAdjoint

/-- Directional projection of a continuous affine image `ω ↦ L (X ω) + v` between Hilbert spaces
shifts `projLaw P X (L.adjoint a)` by `⟪a, v⟫_ℝ`. -/
theorem projLaw_affine {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P)
    (L : E →L[ℝ] F) (v a : F) :
    projLaw P (fun ω ↦ L (X ω) + v) a =
      (projLaw P X (L.adjoint a)).map (fun y ↦ y + ⟪a, v⟫_ℝ) := by
  have hae : AEMeasurable (fun ω ↦ ⟪L.adjoint a, X ω⟫_ℝ) P :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable hX
  rw [projLaw_def, projLaw_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_add_const ⟪a, v⟫_ℝ).aemeasurable hae]
  congr 1 with ω
  dsimp only [Function.comp_apply]
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left]

/-- Infinite divisibility of `projLaw P (fun ω ↦ L (X ω) + v) a` is equivalent to infinite
divisibility of `projLaw P X (L.adjoint a)`. -/
theorem isInfinitelyDivisible_projLaw_affine_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P)
    (L : E →L[ℝ] F) (v a : F) :
    IsInfinitelyDivisible (projLaw P (fun ω ↦ L (X ω) + v) a) ↔
      IsInfinitelyDivisible (projLaw P X (L.adjoint a)) := by
  rw [projLaw_affine hX L v a]
  exact isInfinitelyDivisible_map_cle_add_iff (ContinuousLinearEquiv.refl ℝ ℝ) ⟪a, v⟫_ℝ

/-- Transpose identity for Euclidean inner products of affine matrix images:
`⟪a, A y + v⟫_ℝ = ⟪Aᵀ a, y⟫_ℝ + ⟪a, v⟫_ℝ`. -/
theorem inner_toEuclideanCLM_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v a y : EuclideanSpace ℝ ι) :
    ⟪a, Matrix.toEuclideanCLM (𝕜 := ℝ) A y + v⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ a, y⟫_ℝ + ⟪a, v⟫_ℝ := by
  rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Directional projection law of `ω ↦ A (Y ω) + v` on `EuclideanSpace ℝ ι`. -/
theorem projLaw_toEuclideanCLM_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ ι} (hY : AEMeasurable Y P)
    (A : Matrix ι ι ℝ) (v a : EuclideanSpace ℝ ι) :
    projLaw P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) a =
      (projLaw P Y (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ a)).map (fun t ↦ t + ⟪a, v⟫_ℝ) := by
  rw [projLaw_affine hY (Matrix.toEuclideanCLM (𝕜 := ℝ) A) v a, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Infinite divisibility of `projLaw P (fun ω ↦ A (Y ω) + v) a` is equivalent to infinite
divisibility of `projLaw P Y (Aᵀ a)`. -/
theorem isInfinitelyDivisible_projLaw_toEuclideanCLM_add_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ ι} (hY : AEMeasurable Y P)
    (A : Matrix ι ι ℝ) (v a : EuclideanSpace ℝ ι) :
    IsInfinitelyDivisible
        (projLaw P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) a) ↔
      IsInfinitelyDivisible (projLaw P Y (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ a)) := by
  rw [isInfinitelyDivisible_projLaw_affine_iff hY (Matrix.toEuclideanCLM (𝕜 := ℝ) A) v a,
    Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Pushforward along an invertible matrix affine map `y ↦ A y + v` preserves and reflects
`IsInfinitelyDivisible`. -/
theorem isInfinitelyDivisible_map_toEuclideanCLM_add_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ ι) :
    IsInfinitelyDivisible
        (μ.map (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + v)) ↔
      IsInfinitelyDivisible μ := by
  simpa only [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply] using
    isInfinitelyDivisible_map_cle_add_iff (μ := μ)
      (Matrix.toEuclideanCLE A ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero) v

end AffineAdjoint

end ProjLaw

/-! ### 2. Periodicity and the `(v) → (iv)` Sphere-Cone Theorem -/

section SphereConeZeroFree

variable {d : ℕ}

/-- The characteristic function of any finite measure concentrated on `intLattice d` is
$2\pi$-periodic in every coordinate. -/
theorem isCoordTwoPiPeriodic_charFun_of_intLattice
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : μ (intLattice d)ᶜ = 0) :
    DiscreteConvolution.IsCoordTwoPiPeriodic (charFun μ) := by
  have heq : charFun μ = DiscreteConvolution.torusFourierEval (intLatticeLpOne μ) :=
    funext (charFun_eq_torusFourierEval_intLatticeLpOne hμ)
  rw [heq]
  exact DiscreteConvolution.isCoordTwoPiPeriodic_torusFourierEval (intLatticeLpOne μ)

/-- **Sphere-cone zero-freeness and $\mathbb{Q}$-linear independence**: if
`X : Ω → EuclideanSpace ℝ (Fin d)` has coordinatewise $2\pi$-periodic characteristic function and
there exists a sequence of nonzero directions `a n` whose unit normalizations have closure with
nonempty interior in $S^{d-1}$ such that each `projLaw P X (a n)` is infinitely divisible, then
`charFun (P.map X)` vanishes nowhere on `EuclideanSpace ℝ (Fin d)` and there exists a direction `u`
with $\mathbb{Q}$-linearly independent coordinates such that `projLaw P X u` is infinitely
divisible. -/
theorem charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (hper : DiscreteConvolution.IsCoordTwoPiPeriodic (charFun (P.map X)))
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha_ne : ∀ n, a n ≠ 0)
    (hint : (interior (closure (Set.range fun n : ℕ ↦
      toUnitSphere (a n) (ha_ne n)))).Nonempty)
    (hid : ∀ n, IsInfinitelyDivisible (projLaw P X (a n))) :
    (∀ z : EuclideanSpace ℝ (Fin d), charFun (P.map X) z ≠ 0) ∧
      ∃ u : EuclideanSpace ℝ (Fin d),
        LinearIndependent ℚ (fun i : Fin d ↦ u i) ∧ IsInfinitelyDivisible (projLaw P X u) := by
  let b : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun n ↦ toUnitSphere (a n) (ha_ne n)
  let C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := closure (Set.range b)
  let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := interior C
  have hF_closed : IsClosed
      ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        EuclideanSpace ℝ (Fin d)) ⁻¹'
        {w : EuclideanSpace ℝ (Fin d) | IsInfinitelyDivisible (projLaw P X w)}) :=
    (isClosed_setOf_isInfinitelyDivisible_projLaw hX).preimage continuous_subtype_val
  have hC_id : ∀ c ∈ C,
      IsInfinitelyDivisible (projLaw P X (c : EuclideanSpace ℝ (Fin d))) := by
    refine closure_minimal ?_ hF_closed
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, b, coe_toUnitSphere]
    have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr (ha_ne n)
    have hsmul := isInfinitelyDivisible_projLaw_smul hX (hid n) ‖a n‖⁻¹
    have hnorm : ‖a n‖⁻¹ • a n = NormedSpace.normalize (a n) := by
      have hmul : ‖a n‖ • NormedSpace.normalize (a n) = a n :=
        NormedSpace.norm_smul_normalize (a n)
      rw [← inv_smul_smul₀ hpos.ne' (NormedSpace.normalize (a n)), hmul]
    rwa [hnorm] at hsmul
  constructor
  · obtain ⟨v, hv⟩ :=
      exists_cube_subset_radial_cone_of_isOpen_sphere isOpen_interior hint 0
    refine DiscreteConvolution.forall_of_isCoordTwoPiPeriodic_of_cube hper
      (P := fun w : ℂ ↦ w ≠ 0) (v := v) fun z hz ↦ ?_
    obtain ⟨r, c, hcU, -, -, rfl⟩ := hv z hz
    have hc_id : IsInfinitelyDivisible (projLaw P X (c : EuclideanSpace ℝ (Fin d))) :=
      hC_id c (interior_subset hcU)
    have hrc_id : IsInfinitelyDivisible (projLaw P X (r • (c : EuclideanSpace ℝ (Fin d)))) :=
      isInfinitelyDivisible_projLaw_smul hX hc_id r
    rw [← charFun_projLaw_one hX]
    exact hrc_id.charFun_ne_zero 1
  · obtain ⟨u, huU, hu_li⟩ :=
      exists_linearIndependent_rat_of_isOpen_sphere isOpen_interior hint
    exact ⟨(u : EuclideanSpace ℝ (Fin d)), hu_li, hC_id u (interior_subset huU)⟩

/-- Specialization of `charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq` to
$\mathbb{Z}^d$-supported random vectors `(P.map X) (intLattice d)ᶜ = 0`. -/
theorem charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq_intLattice
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (hlat : (P.map X) (intLattice d)ᶜ = 0)
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha_ne : ∀ n, a n ≠ 0)
    (hint : (interior (closure (Set.range fun n : ℕ ↦
      toUnitSphere (a n) (ha_ne n)))).Nonempty)
    (hid : ∀ n, IsInfinitelyDivisible (projLaw P X (a n))) :
    (∀ z : EuclideanSpace ℝ (Fin d), charFun (P.map X) z ≠ 0) ∧
      ∃ u : EuclideanSpace ℝ (Fin d),
        LinearIndependent ℚ (fun i : Fin d ↦ u i) ∧ IsInfinitelyDivisible (projLaw P X u) := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  exact charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq hX
    (isCoordTwoPiPeriodic_charFun_of_intLattice hlat) ha_ne hint hid

end SphereConeZeroFree

/-! ### 3. Compiling Counterexample to Naive Word-for-Word Condition (iv) in Remark 4.2(b) -/

section RemarkCounterexample

/-- Discrete two-point probability measure `(3 / 4) • δ_0 + (1 / 4) • δ_2` on `ℤ` with everywhere
nonzero characteristic function that fails to be infinitely divisible. -/
def remarkCounterexampleProb : Measure ℤ :=
  ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (0 : ℤ) +
    ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (2 : ℤ)

/-- Definitional equation for `remarkCounterexampleProb`. -/
theorem remarkCounterexampleProb_def :
    remarkCounterexampleProb =
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (0 : ℤ) +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (2 : ℤ) := by
  rfl

/-- `remarkCounterexampleProb` is a probability measure on `ℤ`. -/
instance isProbabilityMeasure_remarkCounterexampleProb :
    IsProbabilityMeasure remarkCounterexampleProb where
  measure_univ := by
    rw [remarkCounterexampleProb_def, add_apply, smul_apply, smul_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- $\mathbb{Z}^2$-valued random vector `k ↦ (0, k)` on `ℤ`. -/
def remarkCounterexampleLatticeRV (k : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  DiscreteConvolution.intVec (fun i : Fin 2 ↦ if i = 0 then 0 else k)

/-- Definitional equation for `remarkCounterexampleLatticeRV`. -/
theorem remarkCounterexampleLatticeRV_def (k : ℤ) :
    remarkCounterexampleLatticeRV k =
      DiscreteConvolution.intVec (fun i : Fin 2 ↦ if i = 0 then 0 else k) := by
  rfl

@[simp, grind =]
theorem remarkCounterexampleLatticeRV_apply (k : ℤ) (i : Fin 2) :
    remarkCounterexampleLatticeRV k i = if i = 0 then 0 else (k : ℝ) := by
  rw [remarkCounterexampleLatticeRV_def, DiscreteConvolution.intVec_apply]
  split_ifs <;> simp

/-- `remarkCounterexampleLatticeRV` is measurable and maps every `k : ℤ` into `intLattice 2`. -/
theorem measurable_remarkCounterexampleLatticeRV :
    Measurable remarkCounterexampleLatticeRV :=
  measurable_of_countable _

/-- Every value of `remarkCounterexampleLatticeRV` belongs to `intLattice 2`. -/
theorem remarkCounterexampleLatticeRV_mem_intLattice (k : ℤ) :
    remarkCounterexampleLatticeRV k ∈ intLattice 2 :=
  intVec_mem_intLattice _

/-- Invertible shear matrix $\begin{pmatrix} 1 & -\sqrt{2} \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{SL}_2(\mathbb{R})$. -/
def remarkCounterexampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else -Real.sqrt 2) else (if j = 0 then 0 else 1)

/-- Definitional equation for `remarkCounterexampleMatrix`. -/
theorem remarkCounterexampleMatrix_def :
    remarkCounterexampleMatrix =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else -Real.sqrt 2) else (if j = 0 then 0 else 1) := by
  rfl

@[simp, grind =]
theorem remarkCounterexampleMatrix_apply (i j : Fin 2) :
    remarkCounterexampleMatrix i j =
      if i = 0 then (if j = 0 then 1 else -Real.sqrt 2) else (if j = 0 then 0 else 1) := by
  rfl

/-- `remarkCounterexampleMatrix` has determinant `1`. -/
@[simp]
theorem det_remarkCounterexampleMatrix : remarkCounterexampleMatrix.det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- `remarkCounterexampleMatrix` is an invertible `2 × 2` real matrix. -/
theorem isUnit_remarkCounterexampleMatrix : IsUnit remarkCounterexampleMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, det_remarkCounterexampleMatrix]
  exact isUnit_one

/-- Affine-lattice random vector `X k = A (Y k) + 0` on `ℤ` taking values in
`A (ℤ²)` inside `EuclideanSpace ℝ (Fin 2)`. -/
def remarkCounterexampleAffineRV (k : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) remarkCounterexampleMatrix (remarkCounterexampleLatticeRV k) + 0

/-- Definitional equation for `remarkCounterexampleAffineRV`. -/
theorem remarkCounterexampleAffineRV_def (k : ℤ) :
    remarkCounterexampleAffineRV k =
      Matrix.toEuclideanCLM (𝕜 := ℝ) remarkCounterexampleMatrix
        (remarkCounterexampleLatticeRV k) + 0 := by
  rfl

@[simp, grind =]
theorem remarkCounterexampleAffineRV_apply (k : ℤ) (i : Fin 2) :
    remarkCounterexampleAffineRV k i =
      if i = 0 then -Real.sqrt 2 * (k : ℝ) else (k : ℝ) := by
  rw [remarkCounterexampleAffineRV_def, add_zero, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Direction vector `a = (1, √2)` in `EuclideanSpace ℝ (Fin 2)` with $\mathbb{Q}$-linearly
independent coordinates satisfying `Aᵀ a = (1, 0)`. -/
def remarkCounterexampleDir : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, Real.sqrt 2]

/-- Definitional equation for `remarkCounterexampleDir`. -/
theorem remarkCounterexampleDir_def :
    remarkCounterexampleDir = WithLp.toLp 2 ![1, Real.sqrt 2] := by
  rfl

@[simp, grind =]
theorem remarkCounterexampleDir_apply (i : Fin 2) :
    remarkCounterexampleDir i = (![1, Real.sqrt 2] : Fin 2 → ℝ) i := by
  rfl

/-- Projecting `remarkCounterexampleLatticeRV` along `(0, 1)` produces `twoPointQuasiID`. -/
theorem projLaw_remarkCounterexampleLatticeRV_single_one :
    projLaw remarkCounterexampleProb remarkCounterexampleLatticeRV
      (EuclideanSpace.single 1 (1 : ℝ)) = twoPointQuasiID := by
  have hinner : (fun k : ℤ ↦
      ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), remarkCounterexampleLatticeRV k⟫_ℝ) =
      fun k : ℤ ↦ (k : ℝ) := by
    ext k
    rw [remarkCounterexampleLatticeRV_def, real_inner_comm, DiscreteConvolution.inner_intVec,
      Fin.sum_univ_two]
    simp
  have hcast_meas : Measurable (fun k : ℤ ↦ (k : ℝ)) := measurable_of_countable _
  rw [projLaw_def, hinner, remarkCounterexampleProb_def,
    Measure.map_add _ _ hcast_meas, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hcast_meas, Measure.map_dirac' hcast_meas, twoPointQuasiID_def]
  · simp
  · exact hcast_meas.aemeasurable
  · exact hcast_meas.aemeasurable

/-- The characteristic function of `remarkCounterexampleProb.map remarkCounterexampleAffineRV`
vanishes nowhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem charFun_remarkCounterexampleAffineRV_ne_zero (z : EuclideanSpace ℝ (Fin 2)) :
    charFun (remarkCounterexampleProb.map remarkCounterexampleAffineRV) z ≠ 0 := by
  let w : EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) remarkCounterexampleMatrix (EuclideanSpace.single 1 (1 : ℝ))
  have hrv : ∀ k : ℤ, remarkCounterexampleAffineRV k = (k : ℝ) • w := fun k ↦ by
    have hlat : remarkCounterexampleLatticeRV k =
        (k : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [remarkCounterexampleLatticeRV_def]
    rw [remarkCounterexampleAffineRV_def, add_zero, hlat, map_smul]
  have hmeas_X : Measurable remarkCounterexampleAffineRV := measurable_of_countable _
  have hcf_eq : charFun (remarkCounterexampleProb.map remarkCounterexampleAffineRV) z =
      charFun twoPointQuasiID ⟪w, z⟫_ℝ := by
    rw [charFun_apply, integral_map hmeas_X.aemeasurable (by fun_prop),
      remarkCounterexampleProb_def]
    have h1 : Integrable
        (fun k : ℤ ↦ Complex.exp (⟪remarkCounterexampleAffineRV k, z⟫_ℝ * Complex.I))
        (ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (0 : ℤ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable
        (fun k : ℤ ↦ Complex.exp (⟪remarkCounterexampleAffineRV k, z⟫_ℝ * Complex.I))
        (ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (2 : ℤ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), Complex.real_smul, Complex.real_smul,
      hrv 0, hrv 2, charFun_twoPointQuasiID]
    simp only [Int.cast_zero, zero_smul, inner_zero_left, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, Int.cast_ofNat, real_inner_smul_left]
    push_cast
    ring_nf
  rw [hcf_eq]
  exact charFun_twoPointQuasiID_ne_zero ⟪w, z⟫_ℝ

/-- `remarkCounterexampleDir = (1, √2)` has $\mathbb{Q}$-linearly independent coordinates, yet
`projLaw remarkCounterexampleProb remarkCounterexampleAffineRV remarkCounterexampleDir` equals
`Measure.dirac 0` and is therefore infinitely divisible. -/
theorem isInfinitelyDivisible_projLaw_remarkCounterexampleDir :
    LinearIndependent ℚ (fun i : Fin 2 ↦ remarkCounterexampleDir i) ∧
      IsInfinitelyDivisible (projLaw remarkCounterexampleProb
        remarkCounterexampleAffineRV remarkCounterexampleDir) := by
  refine ⟨by rw [remarkCounterexampleDir_def]; exact linearIndependent_rat_one_sqrt_two, ?_⟩
  have horth : ∀ k : ℤ, ⟪remarkCounterexampleDir, remarkCounterexampleAffineRV k⟫_ℝ = 0 := by
    intro k
    rw [remarkCounterexampleAffineRV_def, add_zero, Matrix.inner_toEuclideanCLM,
      remarkCounterexampleDir_def, remarkCounterexampleMatrix_def,
      remarkCounterexampleLatticeRV_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hproj : projLaw remarkCounterexampleProb remarkCounterexampleAffineRV
      remarkCounterexampleDir = Measure.dirac 0 := by
    rw [projLaw_def, show (fun k : ℤ ↦
      ⟪remarkCounterexampleDir, remarkCounterexampleAffineRV k⟫_ℝ) = fun _ ↦ (0 : ℝ) from
      funext horth]
    simp
  rw [hproj]
  exact isInfinitelyDivisible_dirac (0 : ℝ)

/-- Neither `remarkCounterexampleProb.map remarkCounterexampleAffineRV` nor
`remarkCounterexampleProb.map remarkCounterexampleLatticeRV` is infinitely divisible. -/
theorem not_isInfinitelyDivisible_remarkCounterexample :
    ¬ IsInfinitelyDivisible (remarkCounterexampleProb.map remarkCounterexampleAffineRV) ∧
      ¬ IsInfinitelyDivisible (remarkCounterexampleProb.map remarkCounterexampleLatticeRV) := by
  have hnotY : ¬ IsInfinitelyDivisible
      (remarkCounterexampleProb.map remarkCounterexampleLatticeRV) := by
    intro hidY
    have hproj_id := hidY.map_inner (EuclideanSpace.single 1 (1 : ℝ))
    rw [← projLaw_eq_map_inner measurable_remarkCounterexampleLatticeRV.aemeasurable,
      projLaw_remarkCounterexampleLatticeRV_single_one] at hproj_id
    exact not_isInfinitelyDivisible_twoPointQuasiID hproj_id
  refine ⟨fun hidX ↦ hnotY ?_, hnotY⟩
  have hmap_eq : remarkCounterexampleProb.map remarkCounterexampleAffineRV =
      (remarkCounterexampleProb.map remarkCounterexampleLatticeRV).map
        (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) remarkCounterexampleMatrix y + 0) := by
    rw [Measure.map_map (by fun_prop) measurable_remarkCounterexampleLatticeRV]
    rfl
  rw [hmap_eq, isInfinitelyDivisible_map_toEuclideanCLM_add_iff isUnit_remarkCounterexampleMatrix 0]
    at hidX
  exact hidX

/-- **Counterexample to testing $\mathbb{Q}$-linear independence on `a` instead of `Aᵀ a` on affine
lattices**: there exist a probability space `(ℤ, P₀)`, a $\mathbb{Z}^2$-valued random vector `Y`, a
matrix `A ∈ SL₂(ℝ)` (`IsUnit A`, `A.det = 1`), a shift `v : ℝ²`, `X = fun k ↦ A (Y k) + v`, and a
vector `a : ℝ²` with $\mathbb{Q}$-linearly independent coordinates such that `charFun (P₀.map X)` is
zero-free on `ℝ²` and `projLaw P₀ X a` is infinitely divisible, yet neither `P₀.map X` nor
`P₀.map Y` is infinitely divisible. -/
theorem exists_affineLattice_counterexample_cond_iv :
    ∃ (P₀ : Measure ℤ) (Y X : ℤ → EuclideanSpace ℝ (Fin 2))
      (A : Matrix (Fin 2) (Fin 2) ℝ) (v a : EuclideanSpace ℝ (Fin 2)),
      (∀ k, X k = Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y k) + v) ∧
        (IsProbabilityMeasure P₀ ∧ Measurable Y ∧ ∀ k, Y k ∈ intLattice 2) ∧
        (IsUnit A ∧ A.det = 1) ∧
        (∀ z : EuclideanSpace ℝ (Fin 2), charFun (P₀.map X) z ≠ 0) ∧
        (LinearIndependent ℚ (fun i : Fin 2 ↦ a i) ∧ IsInfinitelyDivisible (projLaw P₀ X a)) ∧
        (¬ IsInfinitelyDivisible (P₀.map X) ∧ ¬ IsInfinitelyDivisible (P₀.map Y)) :=
  ⟨remarkCounterexampleProb, remarkCounterexampleLatticeRV, remarkCounterexampleAffineRV,
    remarkCounterexampleMatrix, 0, remarkCounterexampleDir,
    remarkCounterexampleAffineRV_def,
    ⟨inferInstance, measurable_remarkCounterexampleLatticeRV,
      remarkCounterexampleLatticeRV_mem_intLattice⟩,
    ⟨isUnit_remarkCounterexampleMatrix, det_remarkCounterexampleMatrix⟩,
    charFun_remarkCounterexampleAffineRV_ne_zero,
    isInfinitelyDivisible_projLaw_remarkCounterexampleDir,
    not_isInfinitelyDivisible_remarkCounterexample⟩

end RemarkCounterexample

end Papers.arxiv_2011_08530
