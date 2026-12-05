module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "An Accurate Numerical Method and Algorithm for Constructing Solutions
of Chaotic Systems", arXiv:2011.10664 (v1), https://arxiv.org/abs/2011.10664 (DOI:
10.5890/JAND.2020.06.004; Journal of Applied Nonlinear Dynamics 9(2) (2020) 207-221). Original
paper copyright (c) 2020 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2011_10664.BenettinGramSchmidt
public import Papers.arxiv_2011_10664.ExtendedVariational

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall

/-!
# 15-Step Modified Benettin Algorithm and Joint Experimental Non-Vacuity

Formalizes the 15-step Modified Benettin Algorithm of Section 5 (lines 748--980) of Pchelintsev
(`arXiv:2011.10664v1`), together with the finite-time Liouville Lyapunov trace theorem, the
Erratum 2 counterexample and repair on Step 5, exact origin equilibrium Lyapunov exponents, and the
joint intended-domain non-vacuity verification for both experimental regimes of Sections 4--5.

## Main declarations

- `Papers.«arxiv-2011.10664».benettinStep`, `Papers.«arxiv-2011.10664».benettinBase`,
  `Papers.«arxiv-2011.10664».benettinFrame`, `Papers.«arxiv-2011.10664».benettinExponentsGS`,
  `Papers.«arxiv-2011.10664».benettinExponentsPrintedRaw`,
  `Papers.«arxiv-2011.10664».fgbfiVariationalStep`:
  iterated Benettin orthonormalization loop, FGBFI variational step propagator, and repaired
  vs. printed Step 5 exponent estimators.
- `Papers.«arxiv-2011.10664».sum_benettinExponentsGS_le_printedRaw`,
  `Papers.«arxiv-2011.10664».sum_benettinExponentsGS_eq_mean_trace`,
  `Papers.«arxiv-2011.10664».fgbfiVariationalStep_sum_benettinExponentsGS_eq_mean_trace`: Hadamard
  ordering and exact finite-time Liouville trace sum identity.
- `Papers.«arxiv-2011.10664».originExtSol`, `Papers.«arxiv-2011.10664».stdFrame3`,
  `Papers.«arxiv-2011.10664».benettinExponentsGS_at_origin_eq`,
  `Papers.«arxiv-2011.10664».sum_benettinExponentsPrintedRaw_gt_trace_counterexample`: origin
  equilibrium
  spectrum `(2 * N, 4 - I, -I)` and Erratum 2 counterexample on `table4GroupI`.
- `Papers.«arxiv-2011.10664».joint_experimental_regimes_nonvacuous`: simultaneous non-vacuity check
  on
  `(5, 3, 0.7)` (`exp1Init`) and `(5, 3, 0.4)` (`exp2Init`) with Table 4 Groups I--IV.

## Source correspondence

- `Pchelintsev_article_2020.tex` (`arXiv:2011.10664v1`, Section 5):
  Steps 1--15 (Step 5, lines 748--966), Table 4 (lines 776--887), and
  experimental parameter regimes (`N = 5, H = 3, I = 0.7` and `I = 0.4`, lines 491--582, 889--976).

## Formalization notes

- **Section 5, Step 5 (lines 766--770)**: The printed loop accumulates
  `\ln \lvert Z^{(k)}_{(m)} \rvert` before Steps 7 and 9 orthogonalization rather than
  `\ln \lVert \mathrm{gsOrth}_m(Z^{(k)}) \rVert` afterward, causing a strict Hadamard
  overestimate relative to the Liouville trace integral whenever the evolved frame is
  non-orthogonal (`sum_benettinExponentsPrintedRaw_gt_trace_counterexample`), whereas
  `benettinExponentsGS` satisfies `sum_benettinExponentsGS_eq_mean_trace`. See
  `README.md ## Formalization Notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_10664

open Matrix

section ModifiedBenettinAndErratum2

/-- One Gram--Schmidt normalization and variational propagation step of Benettin's algorithm. -/
def benettinStep (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3))) :
    (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3))
  | (Y, Z) => propStep Y (gsUnitFrame Z)

theorem benettinStep_def (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3))) (Y : Fin 3 → ℝ)
    (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    benettinStep propStep (Y, Z) = propStep Y (gsUnitFrame Z) := rfl

/-- Base trajectory state $Y^{(k)}$ at iteration $k$ of the Modified Benettin Algorithm. -/
def benettinBase (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3)))
    (Y₀ : Fin 3 → ℝ) (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (k : ℕ) : Fin 3 → ℝ :=
  ((benettinStep propStep)^[k] (Y₀, Z₀)).1

/-- Perturbation vector frame $Z^{(k)}$ at iteration $k$ before Gram--Schmidt normalization. -/
def benettinFrame (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3)))
    (Y₀ : Fin 3 → ℝ) (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) := ((benettinStep propStep)^[k] (Y₀, Z₀)).2

theorem benettinBase_zero (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3))) (Y₀ : Fin 3 → ℝ)
    (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)) : benettinBase propStep Y₀ Z₀ 0 = Y₀ := rfl

theorem benettinFrame_zero (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3))) (Y₀ : Fin 3 → ℝ)
    (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)) : benettinFrame propStep Y₀ Z₀ 0 = Z₀ := rfl

theorem benettinStep_iterate_succ (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3))) (Y₀ : Fin 3 → ℝ)
    (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    (benettinStep propStep)^[k + 1] (Y₀, Z₀) =
      propStep (benettinBase propStep Y₀ Z₀ k)
        (gsUnitFrame (benettinFrame propStep Y₀ Z₀ k)) := by rw [Function.iterate_succ_apply']; rfl

/-- Repaired Benettin Lyapunov exponent estimator accumulating post-orthogonalization norms
$\ln \lVert \mathrm{gsOrth}_m(Z^{(k)}) \rVert$ for $k = 1 \dots M$ and dividing by $T$. -/
def benettinExponentsGS (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3)))
    (T : ℝ) (M : ℕ) (Y₀ : Fin 3 → ℝ) (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun m ↦ T⁻¹ * ∑ k ∈ Finset.range M, gsOrthLogStretch (benettinFrame propStep Y₀ Z₀ (k + 1)) m

theorem benettinExponentsGS_def (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3))) (T : ℝ) (M : ℕ) (Y₀ : Fin 3 → ℝ)
    (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (m : Fin 3) :
    benettinExponentsGS propStep T M Y₀ Z₀ m =
      T⁻¹ * ∑ k ∈ Finset.range M, gsOrthLogStretch (benettinFrame propStep Y₀ Z₀ (k + 1)) m := rfl

/-- Literal pre-projection Step 5 estimator accumulating $\ln \lvert Z^{(k)}_{(m)} \rvert$
before Steps 7 and 9 orthogonalization. -/
def benettinExponentsPrintedRaw (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3)))
    (T : ℝ) (M : ℕ) (Y₀ : Fin 3 → ℝ) (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun m ↦ T⁻¹ * ∑ k ∈ Finset.range M, rawLogStretch (benettinFrame propStep Y₀ Z₀ (k + 1)) m

theorem benettinExponentsPrintedRaw_def
    (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3))) (T : ℝ) (M : ℕ) (Y₀ : Fin 3 → ℝ)
    (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (m : Fin 3) :
    benettinExponentsPrintedRaw propStep T M Y₀ Z₀ m =
      T⁻¹ * ∑ k ∈ Finset.range M, rawLogStretch (benettinFrame propStep Y₀ Z₀ (k + 1)) m := rfl

/-- Step 11 FGBFI variational propagator integrating three stacked 6D extended initial states
`stack6 Y (U m).ofLp` over `[0, τ]`. -/
def fgbfiVariationalStep (N H I R δ τ : ℝ) (evalStep : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (hδ : 0 < δ) (Y : Fin 3 → ℝ) (U : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3)) :=
  let X := fun m : Fin 3 ↦
    fgbfiFinalState (extTumorODE N H I) R δ 1 τ evalStep hδ (stack6 Y (U m).ofLp)
  (projBase (X 0), fun m ↦ WithLp.toLp 2 (projVar (X m)))

theorem fgbfiVariationalStep_def (N H I R δ τ : ℝ) (evalStep : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (hδ : 0 < δ) (Y : Fin 3 → ℝ) (U : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    fgbfiVariationalStep N H I R δ τ evalStep hδ Y U =
      let X := fun m : Fin 3 ↦
        fgbfiFinalState (extTumorODE N H I) R δ 1 τ evalStep hδ (stack6 Y (U m).ofLp)
      (projBase (X 0), fun m ↦ WithLp.toLp 2 (projVar (X m))) := rfl

/-- Hadamard inequality comparing the repaired post-orthogonalization Lyapunov sum against the
printed pre-projection Step 5 sum. -/
theorem sum_benettinExponentsGS_le_printedRaw
    (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3)))
    {T : ℝ} (hT : 0 < T) (M : ℕ) (Y₀ : Fin 3 → ℝ) (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hli : ∀ k < M, LinearIndependent ℝ (benettinFrame propStep Y₀ Z₀ (k + 1))) :
    ∑ m : Fin 3, benettinExponentsGS propStep T M Y₀ Z₀ m ≤
      ∑ m : Fin 3, benettinExponentsPrintedRaw propStep T M Y₀ Z₀ m := by
  simp only [benettinExponentsGS_def, benettinExponentsPrintedRaw_def, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.range M)]
  exact Finset.sum_le_sum fun k hk ↦
    sum_gsOrthLogStretch_le_sum_rawLogStretch (hli k (Finset.mem_range.mp hk))

private lemma hasDerivWithinAt_projBase_tumorODE {N H I τ : ℝ} {X : ℝ → (Fin 6 → ℝ)}
    (hX : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt X ((extTumorODE N H I).rhs (X s)) (Set.Icc 0 τ) s) :
    ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt (fun u ↦ projBase (X u)) ((tumorODE N H I).rhs (projBase (X s)))
        (Set.Icc 0 τ) s := fun s hs ↦ by
  have hd := hasDerivWithinAt_projBase (hX s hs)
  rwa [projBase_extTumorODE_rhs, ← tumorODE_rhs_eq_tumorRHS] at hd

private lemma benettin_single_step_liouville (N H I T τ : ℝ) (k : ℕ) (hτ : 0 < τ)
    (hk1 : ((k + 1 : ℕ) : ℝ) * τ ≤ T)
    (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3))) {Y : ℝ → (Fin 3 → ℝ)}
    (hY : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt Y (tumorRHS N H I (Y s)) (Set.Icc 0 T) s)
    (Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hk_base : benettinBase propStep (Y 0) Z₀ k = Y ((k : ℝ) * τ))
    (hk_li : LinearIndependent ℝ (benettinFrame propStep (Y 0) Z₀ k))
    {X : Fin 3 → ℝ → (Fin 6 → ℝ)}
    (hX0 : ∀ m, X m 0 = stack6 (Y ((k : ℝ) * τ))
      (gsUnitFrame (benettinFrame propStep (Y 0) Z₀ k) m).ofLp)
    (hX_deriv : ∀ m, ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt (X m) ((extTumorODE N H I).rhs (X m s)) (Set.Icc 0 τ) s)
    (hprop_eq : propStep (Y ((k : ℝ) * τ)) (gsUnitFrame (benettinFrame propStep (Y 0) Z₀ k)) =
      (projBase (X 0 τ), fun m ↦ WithLp.toLp 2 (projVar (X m τ)))) :
    benettinBase propStep (Y 0) Z₀ (k + 1) = Y (((k + 1 : ℕ) : ℝ) * τ) ∧
    LinearIndependent ℝ (benettinFrame propStep (Y 0) Z₀ (k + 1)) ∧
    ∑ m : Fin 3, gsOrthLogStretch (benettinFrame propStep (Y 0) Z₀ (k + 1)) m =
      ∫ s in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), (tumorJacobian N H I (Y s)).trace := by
  have hY_cont : ContinuousOn Y (Set.Icc 0 T) := fun s hs ↦ (hY s hs).continuousWithinAt
  have hsub : ∀ s ∈ Set.Icc 0 τ, (k : ℝ) * τ + s ∈ Set.Icc 0 T := fun s hs ↦
    ⟨mul_nonneg (Nat.cast_nonneg k) hτ.le |>.trans (by linarith [hs.1]),
      (by push_cast; linarith [hs.2] : (k : ℝ) * τ + s ≤ ((k + 1 : ℕ) : ℝ) * τ).trans hk1⟩
  have hbase_eq : ∀ m, ∀ s ∈ Set.Icc 0 τ, projBase (X m s) = Y ((k : ℝ) * τ + s) := fun m ↦
    eqOn_Icc_of_hasDerivWithinAt_rhs (tumorODE N H I) (by rw [hX0 m, projBase_stack6, add_zero])
      (hasDerivWithinAt_projBase_tumorODE (hX_deriv m)) fun s hs ↦ by
        have hc := (hY ((k : ℝ) * τ + s) (hsub s hs)).scomp s
          (((hasDerivAt_id s).const_add ((k : ℝ) * τ)).hasDerivWithinAt) (fun _ hu ↦ hsub _ hu)
        simpa only [Function.comp_def, one_smul, tumorODE_rhs_eq_tumorRHS_fun] using hc
  let J : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ tumorJacobian N H I (Y ((k : ℝ) * τ + s))
  let Zc : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3) := fun s m ↦ WithLp.toLp 2 (projVar (X m s))
  let Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ frameMatrix (Zc s)
  have hΦ0_abs : |(Φ 0).det| = 1 := by
    have hZc0 : Zc 0 = gsUnitFrame (benettinFrame propStep (Y 0) Z₀ k) := by
      ext m i; change projVar (X m 0) i = _; rw [hX0 m, projVar_stack6]
    dsimp only [Φ]; rw [hZc0]; exact abs_det_frameMatrix_gsUnitFrame hk_li
  have hΦ_deriv : ∀ s ∈ Set.Icc 0 τ, ∀ i m : Fin 3,
      HasDerivWithinAt (fun u ↦ Φ u i m) ((J s * Φ s) i m) (Set.Icc 0 τ) s := fun s hs i m ↦ by
    have hd := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_projVar (hX_deriv m s hs))) i
    rw [projVar_extTumorODE_rhs, hbase_eq m s hs, tumorLinearizedRHS_def] at hd
    exact hd.congr_deriv (by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, J, Φ, frameMatrix_apply, Zc])
  have hJ_cont : ContinuousOn (fun s ↦ (J s).trace) (Set.Icc 0 τ) :=
    ((continuous_tumorJacobian_trace N H I).comp_continuousOn hY_cont).comp
      (continuous_const.add continuous_id).continuousOn (fun s hs ↦ hsub s hs)
  have hΦτ_ne : (Φ τ).det ≠ 0 :=
    det_ne_zero_of_linearODE hτ.le hJ_cont hΦ_deriv (fun h0 ↦ by simp [h0] at hΦ0_abs)
  have hnext_eq : (benettinStep propStep)^[k + 1] (Y 0, Z₀) = (projBase (X 0 τ), Zc τ) := by
    rw [benettinStep_iterate_succ, hk_base]; exact hprop_eq
  refine ⟨by rw [benettinBase, hnext_eq, hbase_eq 0 τ ⟨hτ.le, le_rfl⟩]; push_cast; ring_nf,
    by rw [benettinFrame, hnext_eq, ← det_frameMatrix_ne_zero_iff_linearIndependent]; exact hΦτ_ne,
    by rw [benettinFrame, hnext_eq, sum_gsOrthLogStretch_eq_log_abs_det hΦτ_ne,
        log_abs_det_eq_integral_trace_of_abs_det_one hτ.le hJ_cont hΦ_deriv hΦ0_abs]
       have hc := intervalIntegral.integral_comp_add_left
         (fun u ↦ (tumorJacobian N H I (Y u)).trace) ((k : ℝ) * τ) (a := (0 : ℝ)) (b := τ)
       rwa [add_zero, show (k : ℝ) * τ + τ = ((k + 1 : ℕ) : ℝ) * τ by push_cast; ring] at hc⟩

/-- **Headline Repaired Benettin Liouville Trace Theorem**: along any exact variational propagation
on `[0, T]` starting from a linearly independent initial frame `Z₀`, all intermediate frames remain
linearly independent and the repaired exponent sum equals `T⁻¹ * ∫₀ᵀ tr(DF(Y(s))) ds`. -/
theorem sum_benettinExponentsGS_eq_mean_trace (N H I T : ℝ) (hT : 0 < T) (M : ℕ) (hM : 1 ≤ M)
    (propStep : (Fin 3 → ℝ) → (Fin 3 → EuclideanSpace ℝ (Fin 3)) →
      (Fin 3 → ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 3))) {Y : ℝ → (Fin 3 → ℝ)}
    (hY : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt Y (tumorRHS N H I (Y s)) (Set.Icc 0 T) s)
    {Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hZ₀ : LinearIndependent ℝ Z₀)
    (hprop : ∀ k < M, ∀ U : Fin 3 → EuclideanSpace ℝ (Fin 3), Orthonormal ℝ U →
      ∃ X : Fin 3 → ℝ → (Fin 6 → ℝ),
        (∀ m, X m 0 = stack6 (Y ((k : ℝ) * (T / M))) (U m).ofLp) ∧
        (∀ m, ∀ s ∈ Set.Icc 0 (T / M),
          HasDerivWithinAt (X m) ((extTumorODE N H I).rhs (X m s)) (Set.Icc 0 (T / M)) s) ∧
        propStep (Y ((k : ℝ) * (T / M))) U =
          (projBase (X 0 (T / M)), fun m ↦ WithLp.toLp 2 (projVar (X m (T / M))))) :
    let τ := T / (M : ℝ); let Z := benettinFrame propStep (Y 0) Z₀
    (∀ k ≤ M, LinearIndependent ℝ (Z k) ∧ ∀ m : Fin 3, 0 < ‖gsOrthFrame (Z k) m‖) ∧
    (∀ k < M, ∑ m : Fin 3, gsOrthLogStretch (Z (k + 1)) m =
      ∫ s in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), (tumorJacobian N H I (Y s)).trace) ∧
    (∑ m : Fin 3, benettinExponentsGS propStep T M (Y 0) Z₀ m =
      T⁻¹ * ∫ s in (0 : ℝ)..T, (tumorJacobian N H I (Y s)).trace) := by
  let τ : ℝ := T / (M : ℝ); have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hM)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have hY_cont : ContinuousOn Y (Set.Icc 0 T) := fun s hs ↦ (hY s hs).continuousWithinAt
  have htrace_cont : ContinuousOn (fun s ↦ (tumorJacobian N H I (Y s)).trace) (Set.Icc 0 T) :=
    (continuous_tumorJacobian_trace N H I).comp_continuousOn hY_cont
  have hall : ∀ k ≤ M, benettinBase propStep (Y 0) Z₀ k = Y ((k : ℝ) * τ) ∧
      LinearIndependent ℝ (benettinFrame propStep (Y 0) Z₀ k) ∧
      ∀ j < k, ∑ m : Fin 3, gsOrthLogStretch (benettinFrame propStep (Y 0) Z₀ (j + 1)) m =
        ∫ s in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), (tumorJacobian N H I (Y s)).trace := by
    intro k; induction k with
    | zero =>
      exact fun _ ↦ ⟨by simp [benettinBase_zero], hZ₀, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      intro hk; have hkM : k < M := Nat.lt_of_succ_le hk
      obtain ⟨hk_base, hk_li, hk_int⟩ := ih hkM.le
      obtain ⟨X, hX0, hX_deriv, hprop_eq⟩ := hprop k hkM
        (gsUnitFrame (benettinFrame propStep (Y 0) Z₀ k)) (orthonormal_gsUnitFrame hk_li)
      have hk1 : ((k + 1 : ℕ) : ℝ) * τ ≤ T := by
        calc ((k + 1 : ℕ) : ℝ) * τ ≤ (M : ℝ) * τ := by gcongr
          _ = T := by simp only [τ]; field_simp
      obtain ⟨hb, hl, hint⟩ := benettin_single_step_liouville N H I T τ k hτ hk1 propStep hY Z₀
        hk_base hk_li hX0 hX_deriv hprop_eq
      refine ⟨hb, hl, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl; exacts [hk_int j hj', hint]
  obtain ⟨_, _, hintM⟩ := hall M le_rfl
  refine ⟨fun k hk ↦ ⟨(hall k hk).2.1, fun m ↦ norm_gsOrth_pos (hall k hk).2.1 m⟩, hintM, ?_⟩
  simp only [benettinExponentsGS_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k hk ↦ hintM k (Finset.mem_range.mp hk)]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (a := fun k : ℕ ↦ (k : ℝ) * τ) (f := fun s ↦ (tumorJacobian N H I (Y s)).trace)
    (n := M) fun k hk ↦ by
      refine (htrace_cont.mono ?_).intervalIntegrable_of_Icc
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hτ.le)
      intro s hs; refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg k) hτ.le) hs.1, hs.2.trans ?_⟩
      calc ((k + 1 : ℕ) : ℝ) * τ ≤ (M : ℝ) * τ := by gcongr; exact_mod_cast hk
        _ = T := by simp only [τ]; field_simp
  simp only [Nat.cast_zero, zero_mul] at hadj
  rw [show (M : ℝ) * τ = T by simp only [τ]; field_simp] at hadj; rw [hadj]

private lemma l2_norm_le_sqrt3_pi {v : Fin 3 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hv : ‖v‖ ≤ c) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt 3 * c := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hi : ∀ i : Fin 3, ‖(WithLp.toLp 2 v) i‖ ^ 2 ≤ c ^ 2 := fun i ↦
    pow_le_pow_left₀ (by simp) (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm v i).trans hv) 2
  have hsq : ∑ i : Fin 3, ‖(WithLp.toLp 2 v) i‖ ^ 2 ≤ 3 * c ^ 2 := by
    rw [Fin.sum_univ_three]; linarith [hi 0, hi 1, hi 2]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc] at hsqrt; simpa [Fin.sum_univ_three] using hsqrt

/-- **Concrete FGBFI instantiation of the Liouville Trace Theorem**: instantiates
`sum_benettinExponentsGS_eq_mean_trace` using `fgbfiVariationalStep` with `seriesSum` on a
sufficiently large enclosing ball `attractorBall 6 R`. -/
theorem fgbfiVariationalStep_sum_benettinExponentsGS_eq_mean_trace (N H I T δ : ℝ)
    (hT : 0 < T) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) {Y : ℝ → (Fin 3 → ℝ)}
    (hY : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt Y (tumorRHS N H I (Y s)) (Set.Icc 0 T) s)
    {Z₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hZ₀ : LinearIndependent ℝ Z₀) :
    ∃ R > 0,
      let τ := T / (M : ℝ)
      let prop := fgbfiVariationalStep N H I R δ τ (extTumorODE N H I).seriesSum hδ
      let Z := benettinFrame prop (Y 0) Z₀
      (∀ k ≤ M, LinearIndependent ℝ (Z k) ∧ ∀ m : Fin 3, 0 < ‖gsOrthFrame (Z k) m‖) ∧
      (∀ k < M, ∑ m : Fin 3, gsOrthLogStretch (Z (k + 1)) m =
        ∫ s in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), (tumorJacobian N H I (Y s)).trace) ∧
      (∑ m : Fin 3, benettinExponentsGS prop T M (Y 0) Z₀ m =
        T⁻¹ * ∫ s in (0 : ℝ)..T, (tumorJacobian N H I (Y s)).trace) := by
  let τ : ℝ := T / (M : ℝ); have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hM)
  have hY_cont : ContinuousOn Y (Set.Icc 0 T) := fun s hs ↦ (hY s hs).continuousWithinAt
  obtain ⟨BY₀, hBY₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp_continuousOn hY_cont)
  obtain ⟨BYs, hBYs⟩ := isCompact_Icc.exists_bound_of_continuousOn hY_cont
  let BY := max 0 BY₀; let BYsup := max 0 BYs
  let BJ := 3 * (2 * |N| + 4 + |I| + (2 + 2 * |H|) * BYsup)
  have hBYsup : 0 ≤ BYsup := le_max_left 0 BYs; have hBJ : 0 ≤ BJ := by positivity
  let R := BY + Real.sqrt 3 * Real.exp (BJ * τ) + 1
  refine ⟨R, by positivity, sum_benettinExponentsGS_eq_mean_trace N H I T hT M hM _ hY hZ₀ ?_⟩
  intro k hk U hU
  have hk1 : ((k + 1 : ℕ) : ℝ) * τ ≤ T := by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
    calc ((k + 1 : ℕ) : ℝ) * τ ≤ (M : ℝ) * τ := by gcongr; exact_mod_cast hk
      _ = T := by simp only [τ]; field_simp
  have hsub : Set.MapsTo (fun s : ℝ ↦ (k : ℝ) * τ + s) (Set.Icc 0 τ) (Set.Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg (Nat.cast_nonneg k) hτ.le |>.trans (by linarith [hs.1]),
      (by push_cast; linarith [hs.2] : (k : ℝ) * τ + s ≤ ((k + 1 : ℕ) : ℝ) * τ).trans hk1⟩
  let Yk : ℝ → (Fin 3 → ℝ) := fun s ↦ Y ((k : ℝ) * τ + s)
  have hYk_cont : ContinuousOn Yk (Set.Icc 0 τ) :=
    hY_cont.comp (continuous_const.add continuous_id).continuousOn hsub
  have hex_z : ∀ m : Fin 3, ∃ z : ℝ → (Fin 3 → ℝ), z 0 = (U m).ofLp ∧
      ∀ s ∈ Set.Icc 0 τ,
        HasDerivWithinAt z (tumorLinearizedRHS N H I (Yk s) (z s)) (Set.Icc 0 τ) s := fun m ↦ by
    obtain ⟨z, hz0, hz, _⟩ := existsUnique_variational_solution N H I hτ.le hYk_cont (U m).ofLp
    exact ⟨z, hz0, hz⟩
  choose z hz0 hz_deriv using hex_z
  let X : Fin 3 → ℝ → (Fin 6 → ℝ) := fun m s ↦ stack6 (Yk s) (z m s)
  have hYk_deriv : ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt Yk (tumorRHS N H I (Yk s)) (Set.Icc 0 τ) s := fun s hs ↦ by
    simpa only [Function.comp_def, one_smul, Yk] using (hY ((k : ℝ) * τ + s) (hsub hs)).scomp s
      (((hasDerivAt_id s).const_add ((k : ℝ) * τ)).hasDerivWithinAt) hsub
  have hX_deriv : ∀ m, ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt (X m) ((extTumorODE N H I).rhs (X m s)) (Set.Icc 0 τ) s := fun m ↦
    (stack6_hasDerivWithinAt_extTumorODE_iff N H I τ hYk_deriv).mpr (fun s hs ↦ by
      rw [fderiv_tumorRHS_apply]; exact hz_deriv m s hs)
  have hX_ball : ∀ m, ∀ s ∈ Set.Icc 0 τ, X m s ∈ attractorBall 6 R := fun m s hs ↦ by
    have hYm : ‖WithLp.toLp 2 (Yk s)‖ ≤ BY :=
      (hBY₀ ((k : ℝ) * τ + s) (hsub hs)).trans (le_max_right 0 BY₀)
    have hUm_norm : ‖(U m).ofLp‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; simpa only [Real.norm_eq_abs, hU.1 m] using PiLp.norm_apply_le (U m) i
    have hdist : ‖z m s‖ ≤ Real.exp (BJ * s) := by
      have h := dist_le_of_trajectories_ODE_of_mem (δ := 1) (K := ⟨BJ, hBJ⟩)
        (fun u hu ↦ (lipschitzWith_tumorLinearizedRHS N H I hBYsup ((hBYs _ (hsub
          (Set.Ico_subset_Icc_self hu))).trans (le_max_right 0 BYs))).lipschitzOnWith)
        (fun u hu ↦ (hz_deriv m u hu).continuousWithinAt)
        (fun u hu ↦ (hz_deriv m u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hu)) (fun _ _ ↦ Set.mem_univ _)
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : Fin 3 → ℝ)) (Set.Icc 0 τ))
        (fun u _ ↦ (hasDerivWithinAt_const u (Set.Ici u) (0 : Fin 3 → ℝ)).congr_deriv
          (tumorLinearizedRHS_zero_right N H I (Yk u)).symm)
        (fun _ _ ↦ Set.mem_univ _) (by rw [dist_zero_right, hz0 m]; exact hUm_norm) s hs
      rwa [dist_zero_right, sub_zero, one_mul] at h
    have hz_l2 := l2_norm_le_sqrt3_pi (Real.exp_pos _).le
      (hdist.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hBJ)))
    rw [mem_attractorBall_iff]; exact (euclidean_norm_stack6_le (Yk s) (z m s)).trans (by linarith)
  refine ⟨X, fun m ↦ by simp only [X, Yk, add_zero, hz0 m, τ], hX_deriv, ?_⟩
  rw [fgbfiVariationalStep_def]
  have hfg : ∀ m : Fin 3, fgbfiFinalState (extTumorODE N H I) R δ 1 (T / ↑M)
        (extTumorODE N H I).seriesSum hδ (stack6 (Y (↑k * (T / ↑M))) (U m).ofLp) =
      X m (T / ↑M) := fun m ↦ by
    have hm := fgbfi_exact_matches_ode_solution (extTumorODE N H I) hδ hτ.le (Or.inl rfl)
      (by simp only [X, Yk, add_zero, hz0 m, τ] : X m 0 = stack6 (Y ((k : ℝ) * (T / M))) (U m).ofLp)
      (by simpa [Set.uIcc_of_le hτ.le, τ] using hX_deriv m)
      (by simpa [Set.uIcc_of_le hτ.le, τ] using hX_ball m)
    simpa [one_mul, τ] using hm.2.2.2.2
  simp_rw [hfg]

/-- Exact 6D extended solution along the equilibrium `Y(t) = 0` with initial perturbation `z₀`. -/
def originExtSol (N I : ℝ) (z₀ : Fin 3 → ℝ) (t : ℝ) : Fin 6 → ℝ :=
  stack6 0 (fun i ↦ Real.exp (![2 * N, 4 - I, -I] i * t) * z₀ i)

theorem originExtSol_def (N I : ℝ) (z₀ : Fin 3 → ℝ) (t : ℝ) :
    originExtSol N I z₀ t = stack6 0 (fun i ↦ Real.exp (![2 * N, 4 - I, -I] i * t) * z₀ i) := rfl

@[simp] theorem originExtSol_at_zero (N I : ℝ) (z₀ : Fin 3 → ℝ) :
    originExtSol N I z₀ 0 = stack6 0 z₀ := by ext p; fin_cases p <;> simp [originExtSol_def]

/-- `originExtSol` satisfies the 6D extended ODE `(extTumorODE N H I).rhs` everywhere on `ℝ`. -/
theorem hasDerivAt_originExtSol (N H I : ℝ) (z₀ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (originExtSol N I z₀) ((extTumorODE N H I).rhs (originExtSol N I z₀ t)) t := by
  rw [extTumorODE_rhs_eq_stack6, hasDerivAt_pi]; intro p
  have hbase : HasDerivAt (fun _ : ℝ ↦ (0 : Fin 3 → ℝ))
      (tumorRHS N H I (projBase (originExtSol N I z₀ t))) t := by
    rw [originExtSol_def, projBase_stack6, tumorRHS_zero]; exact hasDerivAt_const t 0
  have hvar : HasDerivAt (fun u : ℝ ↦ fun i : Fin 3 ↦ Real.exp (![2 * N, 4 - I, -I] i * u) * z₀ i)
      (tumorLinearizedRHS N H I (projBase (originExtSol N I z₀ t))
        (projVar (originExtSol N I z₀ t))) t := by
    rw [hasDerivAt_pi]; intro i
    rw [originExtSol_def, projBase_stack6, projVar_stack6, tumorLinearizedRHS_zero_left,
      tumorLinMatrix_def, Matrix.mulVec_diagonal]
    exact ((((hasDerivAt_id t).const_mul (![2 * N, 4 - I, -I] i)).exp).mul_const
      (z₀ i)).congr_deriv (by simp [mul_left_comm, mul_comm])
  rw [hasDerivAt_pi] at hbase hvar
  fin_cases p <;>
    [exact hbase 0; exact hbase 1; exact hbase 2; exact hvar 0; exact hvar 1; exact hvar 2]

/-- Uniform Euclidean ball containment for `originExtSol N I z₀` on `[0, τ]`. -/
theorem originExtSol_mem_attractorBall (N I : ℝ) (z₀ : Fin 3 → ℝ) {t τ R : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ)
    (hR : Real.exp (max |2 * N| (max |4 - I| |I|) * τ) * ‖WithLp.toLp 2 z₀‖ ≤ R) :
    originExtSol N I z₀ t ∈ attractorBall 6 R := by
  let lam : ℝ := max |2 * N| (max |4 - I| |I|)
  have hcomp : ∀ i : Fin 3, ![2 * N, 4 - I, -I] i * t ≤ lam * τ := fun i ↦ by
    have hi : ![2 * N, 4 - I, -I] i ≤ lam := by
      fin_cases i
      · exact (le_abs_self _).trans (le_max_left |2 * N| _)
      · exact (le_abs_self _).trans (le_trans (le_max_left |4 - I| |I|) (le_max_right |2 * N| _))
      · change -I ≤ lam; exact (le_abs_self (-I)).trans
          (by rw [abs_neg]; exact (le_max_right |4 - I| |I|).trans (le_max_right |2 * N| _))
    exact mul_le_mul hi htτ ht0 (le_trans (abs_nonneg _) (le_max_left _ _))
  have hnorm_sq : ‖WithLp.toLp 2 (originExtSol N I z₀ t)‖ ^ 2 ≤
      (Real.exp (lam * τ) * ‖WithLp.toLp 2 z₀‖) ^ 2 := by
    rw [originExtSol_def, norm_sq_euclidean_stack6, show WithLp.toLp 2 (0 : Fin 3 → ℝ) = 0 from rfl]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [mul_add, mul_add]
    have hterm : ∀ i : Fin 3, Real.exp (![2 * N, 4 - I, -I] i * t) ^ 2 * z₀ i ^ 2 ≤
        Real.exp (lam * τ) ^ 2 * z₀ i ^ 2 := fun i ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by norm_num; linarith [hcomp i])) (sq_nonneg _)
    exact add_le_add (add_le_add (hterm 0) (hterm 1)) (hterm 2)
  rw [mem_attractorBall_iff]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq).trans hR

/-- Exact agreement between `fgbfiFinalState` and `originExtSol` over `[0, τ]`. -/
theorem originExtSol_eq_fgbfiFinalState (N H I R δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (z₀ : Fin 3 → ℝ)
    (hR : Real.exp (max |2 * N| (max |4 - I| |I|) * τ) * ‖WithLp.toLp 2 z₀‖ ≤ R) :
    fgbfiFinalState (extTumorODE N H I) R δ 1 τ
      (extTumorODE N H I).seriesSum hδ (stack6 0 z₀) = originExtSol N I z₀ τ := by
  have hfg := fgbfi_exact_matches_ode_solution (R := R) (extTumorODE N H I) hδ hτ (Or.inl rfl)
    (originExtSol_at_zero N I z₀) (fun s _ ↦ (hasDerivAt_originExtSol N H I z₀ s).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [one_mul, Set.uIcc_of_le hτ] at hs
      exact originExtSol_mem_attractorBall N I z₀ hs.1 hs.2 hR)
  rw [hfg.2.2.2.2, one_mul]

/-- The standard orthonormal basis frame in `EuclideanSpace ℝ (Fin 3)`. -/
def stdFrame3 : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![vec3 1 0 0, vec3 0 1 0, vec3 0 0 1]

theorem stdFrame3_def : stdFrame3 = ![vec3 1 0 0, vec3 0 1 0, vec3 0 0 1] := rfl

private lemma gs_diag_frame_props {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let Z : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![vec3 a 0 0, vec3 0 b 0, vec3 0 0 c]
    gsOrth1 Z = vec3 a 0 0 ∧ gsUnit1 Z = vec3 1 0 0 ∧ gsCoeffA Z = 0 ∧
    gsOrth2 Z = vec3 0 b 0 ∧ gsUnit2 Z = vec3 0 1 0 ∧ gsCoeffB Z = 0 ∧
    gsCoeffC Z = 0 ∧ gsOrth3 Z = vec3 0 0 c ∧ gsUnitFrame Z = stdFrame3 := by
  intro Z; have ho1 : gsOrth1 Z = vec3 a 0 0 := rfl
  have hu1 : gsUnit1 Z = vec3 1 0 0 := by
    rw [gsUnit1_def, ho1, show ‖vec3 a 0 0‖ = a by rw [norm_vec3]; simpa using Real.sqrt_sq ha.le]
    ext i; fin_cases i <;> simp [inv_mul_cancel₀ ha.ne']
  have hA : gsCoeffA Z = 0 := by
    rw [gsCoeffA_def, hu1, show Z 1 = vec3 0 b 0 from rfl, inner_vec3]; ring
  have ho2 : gsOrth2 Z = vec3 0 b 0 := by rw [gsOrth2_def, hA, zero_smul, sub_zero]; rfl
  have hu2 : gsUnit2 Z = vec3 0 1 0 := by
    rw [gsUnit2_def, ho2, show ‖vec3 0 b 0‖ = b by rw [norm_vec3]; simpa using Real.sqrt_sq hb.le]
    ext i; fin_cases i <;> simp [inv_mul_cancel₀ hb.ne']
  have hB : gsCoeffB Z = 0 := by
    rw [gsCoeffB_def, hu1, show Z 2 = vec3 0 0 c from rfl, inner_vec3]; ring
  have hC : gsCoeffC Z = 0 := by
    rw [gsCoeffC_def, hu2, show Z 2 = vec3 0 0 c from rfl, inner_vec3]; ring
  have ho3 : gsOrth3 Z = vec3 0 0 c := by rw [gsOrth3_def, hB, hC, zero_smul, zero_smul]; simp [Z]
  have hu3 : gsUnit3 Z = vec3 0 0 1 := by
    rw [gsUnit3_def, ho3, show ‖vec3 0 0 c‖ = c by rw [norm_vec3]; simpa using Real.sqrt_sq hc.le]
    ext i; fin_cases i <;> simp [inv_mul_cancel₀ hc.ne']
  refine ⟨ho1, hu1, hA, ho2, hu2, hB, hC, ho3, ?_⟩
  ext m i; fin_cases m <;> simp [gsUnitFrame_zero, gsUnitFrame_one, gsUnitFrame_two, hu1, hu2, hu3,
    stdFrame3_def]

private lemma orthonormal_stdFrame3 : Orthonormal ℝ stdFrame3 := by
  refine ⟨fun m ↦ ?_, fun {a b} hab ↦ ?_⟩
  · fin_cases m <;> simp [stdFrame3_def, norm_vec3]
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [stdFrame3_def, inner_vec3]

/-- Exact Lyapunov spectrum `(2 * N, 4 - I, -I)` at the origin `Y₀ = 0` on `stdFrame3`. -/
theorem benettinExponentsGS_at_origin_eq (N H I T δ : ℝ) (hT : 0 < T) (hδ : 0 < δ)
    (M : ℕ) (hM : 1 ≤ M) {R : ℝ}
    (hR : Real.exp (max |2 * N| (max |4 - I| |I|) * (T / M)) ≤ R) :
    let τ := T / (M : ℝ)
    let prop := fgbfiVariationalStep N H I R δ τ (extTumorODE N H I).seriesSum hδ
    benettinExponentsGS prop T M 0 stdFrame3 = ![2 * N, 4 - I, -I] ∧
    ∑ m : Fin 3, benettinExponentsGS prop T M 0 stdFrame3 m = 2 * N + 4 - 2 * I := by
  let τ := T / (M : ℝ)
  let prop := fgbfiVariationalStep N H I R δ τ (extTumorODE N H I).seriesSum hδ
  have hτ : 0 ≤ τ := (div_pos hT (Nat.cast_pos.mpr hM)).le
  let Z1 : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![vec3 (Real.exp (2 * N * τ)) 0 0,
    vec3 0 (Real.exp ((4 - I) * τ)) 0, vec3 0 0 (Real.exp (-I * τ))]
  have hprop_std : prop 0 stdFrame3 = (0, Z1) := by
    dsimp only [prop]; rw [fgbfiVariationalStep_def]
    have hfg : ∀ m : Fin 3, fgbfiFinalState (extTumorODE N H I) R δ 1 τ
          (extTumorODE N H I).seriesSum hδ (stack6 0 (stdFrame3 m).ofLp) =
        originExtSol N I (stdFrame3 m).ofLp τ := fun m ↦
      originExtSol_eq_fgbfiFinalState N H I R δ τ hδ hτ _ (by
        have hn : ‖WithLp.toLp 2 (stdFrame3 m).ofLp‖ = 1 := by
          simpa using orthonormal_stdFrame3.1 m
        rwa [hn, mul_one])
    simp_rw [hfg]; refine Prod.ext (by rw [originExtSol_def, projBase_stack6]) ?_
    ext m i; simp_rw [originExtSol_def, projVar_stack6]
    fin_cases m <;> fin_cases i <;> simp [stdFrame3_def, Z1]
  have hstd_unit : gsUnitFrame stdFrame3 = stdFrame3 :=
    (gs_diag_frame_props one_pos one_pos one_pos).2.2.2.2.2.2.2.2
  have hZ1_diag := gs_diag_frame_props (Real.exp_pos (2 * N * τ))
    (Real.exp_pos ((4 - I) * τ)) (Real.exp_pos (-I * τ))
  have hZ1_stretch : ∀ m : Fin 3, gsOrthLogStretch Z1 m = ![2 * N * τ, (4 - I) * τ, -I * τ] m := by
    intro m; match m with
    | 0 => rw [gsOrthLogStretch_apply, gsOrthFrame_zero, hZ1_diag.1, norm_vec3]
           simpa using congrArg Real.log (Real.sqrt_sq (Real.exp_pos (2 * N * τ)).le)
    | 1 => rw [gsOrthLogStretch_apply, gsOrthFrame_one, hZ1_diag.2.2.2.1, norm_vec3]
           simpa using congrArg Real.log (Real.sqrt_sq (Real.exp_pos ((4 - I) * τ)).le)
    | 2 => rw [gsOrthLogStretch_apply, gsOrthFrame_two, hZ1_diag.2.2.2.2.2.2.2.1, norm_vec3]
           simpa using congrArg Real.log (Real.sqrt_sq (Real.exp_pos (-I * τ)).le)
  have hiter : ∀ k : ℕ, (benettinStep prop)^[k + 1] (0, stdFrame3) = (0, Z1) := fun k ↦ by
    induction k with
    | zero => rw [Function.iterate_one, benettinStep_def, hstd_unit, hprop_std]
    | succ k ih => rw [Function.iterate_succ_apply', ih, benettinStep_def,
        hZ1_diag.2.2.2.2.2.2.2.2, hprop_std]
  have hvec : benettinExponentsGS prop T M 0 stdFrame3 = ![2 * N, 4 - I, -I] := by
    ext m; rw [benettinExponentsGS_def]
    have hterm : ∀ k ∈ Finset.range M,
        gsOrthLogStretch (benettinFrame prop 0 stdFrame3 (k + 1)) m =
          ![2 * N * τ, (4 - I) * τ, -I * τ] m := fun k _ ↦ by
      rw [benettinFrame, hiter k]; exact hZ1_stretch m
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
    fin_cases m <;> simp [τ] <;> field_simp
  exact ⟨hvec, by rw [hvec, Fin.sum_univ_three]; simp; ring⟩

/-- **Step 5 Counterexample (Section 5, Step 5, lines 766--770)**:
under `N = 5, H = 3, I = 0.7`, `Y₀ = 0`, `T = 1`, `M = 1`, and `table4GroupI`, the evolved
perturbation vectors lose orthogonality, so the printed pre-projection Step 5 sum strictly exceeds
`12.6`, whereas `benettinExponentsGS` equals `12.6`. -/
theorem sum_benettinExponentsPrintedRaw_gt_trace_counterexample :
    let N : ℝ := 5; let H : ℝ := 3; let I : ℝ := 0.7
    let T : ℝ := 1; let M : ℕ := 1; let R : ℝ := 60000; let δ : ℝ := 0.01
    let hδ : 0 < δ := by norm_num
    let prop := fgbfiVariationalStep N H I R δ (T / M) (extTumorODE N H I).seriesSum hδ
    let Z₁ := benettinFrame prop 0 table4GroupI 1
    (0 ≤ I ∧ 1 < H ∧ 0 < N) ∧ (0 : Fin 3 → ℝ) ∈ attractorBall 3 R ∧
    LinearIndependent ℝ table4GroupI ∧ LinearIndependent ℝ Z₁ ∧
    inner ℝ (Z₁ 0) (Z₁ 1) ≠ 0 ∧
    ∑ m : Fin 3, benettinExponentsGS prop T M 0 table4GroupI m = 2 * N + 4 - 2 * I ∧
    2 * N + 4 - 2 * I < ∑ m : Fin 3, benettinExponentsPrintedRaw prop T M 0 table4GroupI m := by
  intro N H I T M R δ hδ prop Z₁
  have hR_bound : Real.exp (max |2 * N| (max |4 - I| |I|) * (T / M)) ≤ R := by
    rw [show max |2 * N| (max |4 - I| |I|) * (T / M) = 10 by dsimp [N, I, T, M]; norm_num]
    calc Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_one_lt_d9.trans (by norm_num)).le 10
      _ ≤ R := by dsimp [R]; norm_num
  have hU_orth := orthonormal_gsUnitFrame linearIndependent_table4GroupI
  have hZ1_eq : Z₁ = fun m ↦ WithLp.toLp 2
      (projVar (originExtSol N I (gsUnitFrame table4GroupI m).ofLp 1)) := by
    change (benettinStep prop (0, table4GroupI)).2 = _
    dsimp only [prop]; rw [benettinStep_def, fgbfiVariationalStep_def]; ext m i
    have hfg := originExtSol_eq_fgbfiFinalState N H I R δ 1 hδ zero_le_one
      (gsUnitFrame table4GroupI m).ofLp (by
        have hn : ‖WithLp.toLp 2 (gsUnitFrame table4GroupI m).ofLp‖ = 1 := by
          simpa using hU_orth.1 m
        simpa [T, M, hn] using hR_bound)
    simp only [T, M, Nat.cast_one, div_one]; rw [hfg]
  have hben := sum_benettinExponentsGS_eq_mean_trace N H I T (by norm_num) M (le_refl 1) prop
    (fun s _ ↦ by rw [tumorRHS_zero]; exact hasDerivWithinAt_const s _ 0)
    linearIndependent_table4GroupI (fun k hk U hU ↦ by
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      refine ⟨fun m s ↦ originExtSol N I (U m).ofLp s, fun m ↦ by simp,
        fun m s _ ↦ (hasDerivAt_originExtSol N H I (U m).ofLp s).hasDerivWithinAt, ?_⟩
      dsimp only [prop]; rw [fgbfiVariationalStep_def]
      have hfg : ∀ m : Fin 3, fgbfiFinalState (extTumorODE N H I) R δ 1 (T / ↑M)
            (extTumorODE N H I).seriesSum hδ (stack6 0 (U m).ofLp) =
          originExtSol N I (U m).ofLp (T / ↑M) := fun m ↦
        originExtSol_eq_fgbfiFinalState N H I R δ (T / M) hδ (by norm_num [T, M]) (U m).ofLp (by
          have hn : ‖WithLp.toLp 2 (U m).ofLp‖ = 1 := by simpa using hU.1 m
          rwa [hn, mul_one])
      refine Prod.ext (by simp only [hfg 0]) (by ext m i; simp only [hfg m]))
  have htrace_gs :
      ∑ m : Fin 3, benettinExponentsGS prop T M 0 table4GroupI m = 2 * N + 4 - 2 * I := by
    have hsum := hben.2.2
    rw [show (∫ _s in (0 : ℝ)..T, (tumorJacobian N H I 0).trace) = 2 * N + 4 - 2 * I by
      rw [trace_tumorJacobian]; simp [T]] at hsum; simpa [T] using hsum
  have hZ1_li := (hben.1 1 (le_refl 1)).1
  have h1_val : ‖gsOrth1 table4GroupI‖ = Real.sqrt 243 := by
    rw [gsOrth1_def, table4GroupI_def]; simp [norm_vec3]; norm_num
  have hcoeffA : gsCoeffA table4GroupI = 186 / Real.sqrt 243 := by
    rw [gsCoeffA_def, gsUnit1_def, inner_smul_right, h1_val, gsOrth1_def, real_inner_comm,
      inner_table4GroupI_zero_one]; ring
  have h2_vec : gsOrth2 table4GroupI = vec3 (500 / 81) (-515 / 81) (85 / 81) := by
    ext i; rw [gsOrth2_def, gsUnit1_def, h1_val, gsOrth1_def, hcoeffA]
    have hsq : (Real.sqrt 243) ^ 2 = 243 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> simp [table4GroupI_def, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;> rw [hsq] <;> ring
  have h2_pos : 0 < ‖vec3 (500 / 81) (-515 / 81) (85 / 81)‖ := by
    rw [← h2_vec]; exact norm_gsOrth_pos linearIndependent_table4GroupI 1
  have hinner_pos : 0 < inner ℝ (Z₁ 0) (Z₁ 1) := by
    rw [hZ1_eq, PiLp.inner_apply, Fin.sum_univ_three]
    have hu1 : (gsUnitFrame table4GroupI 0).ofLp = fun i ↦
        (Real.sqrt 243)⁻¹ * (table4GroupI 0).ofLp i := by
      rw [gsUnitFrame_zero, gsUnit1_def, h1_val, gsOrth1_def]; rfl
    have hu2 : (gsUnitFrame table4GroupI 1).ofLp = fun i ↦
        ‖gsOrth2 table4GroupI‖⁻¹ * (gsOrth2 table4GroupI).ofLp i := by
      rw [gsUnitFrame_one, gsUnit2_def]; rfl
    have hc : ∀ m i, projVar (originExtSol N I (gsUnitFrame table4GroupI m).ofLp 1) i =
        Real.exp (![2 * N, 4 - I, -I] i) * (gsUnitFrame table4GroupI m).ofLp i := fun m i ↦ by
      rw [originExtSol_def, projVar_stack6]; simp
    dsimp only; rw [hc 0 0, hc 1 0, hc 0 1, hc 1 1, hc 0 2, hc 1 2, hu1, hu2, h2_vec]
    simp only [RCLike.inner_apply, conj_trivial, table4GroupI_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, vec3_apply_zero, vec3_apply_one, vec3_apply_two, N, I]
    let d := ‖vec3 (500 / 81) (-515 / 81) (85 / 81)‖⁻¹
    have hnum_pos : 0 < 2500 * (Real.exp (2 * 5) * Real.exp (2 * 5)) -
        3605 * (Real.exp 3.3 * Real.exp 3.3) + 1105 * (Real.exp (-0.7) * Real.exp (-0.7)) := by
      have h13 : (2 : ℝ) < Real.exp 13.4 := by
        linarith [Real.add_one_lt_exp (by norm_num : (13.4 : ℝ) ≠ 0)]
      have h20 : Real.exp (2 * 5) * Real.exp (2 * 5) =
          Real.exp 13.4 * (Real.exp 3.3 * Real.exp 3.3) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
      have he33 : 0 < Real.exp 3.3 * Real.exp 3.3 := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have h1 : 5000 * (Real.exp 3.3 * Real.exp 3.3) <
          2500 * (Real.exp (2 * 5) * Real.exp (2 * 5)) := by rw [h20]; nlinarith
      linarith [show 0 < 1105 * (Real.exp (-0.7) * Real.exp (-0.7)) by positivity]
    have hden_pos : 0 < (Real.sqrt 243)⁻¹ * d / 81 := by positivity
    exact lt_of_lt_of_eq (mul_pos hden_pos hnum_pos)
      (by dsimp only [d]; rw [show (4 : ℝ) - 0.7 = 3.3 by norm_num]; ring)
  have hstrict : ∑ m : Fin 3, gsOrthLogStretch Z₁ m < ∑ m : Fin 3, rawLogStretch Z₁ m :=
    (sum_gsOrthLogStretch_lt_sum_rawLogStretch_iff hZ1_li).mpr (Or.inl hinner_pos.ne')
  have hraw_gt : 2 * N + 4 - 2 * I <
      ∑ m : Fin 3, benettinExponentsPrintedRaw prop T M 0 table4GroupI m := by
    rw [← htrace_gs]
    simpa [benettinExponentsGS_def, benettinExponentsPrintedRaw_def, T, M, Z₁] using hstrict
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, zero_mem_attractorBall (by norm_num),
    linearIndependent_table4GroupI, hZ1_li, hinner_pos.ne', htrace_gs, hraw_gt⟩

end ModifiedBenettinAndErratum2

section JointNonVacuity

/-- Section 4 initial point `exp1Init` lies inside the Euclidean ball of radius `12`. -/
theorem exp1Init_mem_attractorBall_12 : exp1Init ∈ attractorBall 3 12 := by
  rw [mem_attractorBall_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_three, exp1Init_def]; norm_num

/-- Section 4 initial point `exp2Init` lies inside the Euclidean ball of radius `12`. -/
theorem exp2Init_mem_attractorBall_12 : exp2Init ∈ attractorBall 3 12 := by
  rw [mem_attractorBall_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_three, exp2Init_def]; norm_num

/-- **Joint intended-domain non-vacuity theorem**: simultaneously witnesses the paper's standing
parameter hypotheses, non-equilibrium experimental states, enclosing 3D/6D balls, strictly positive
uniform FGBFI ball steps, exact 3D/6D $\mu$ parameters, and linear independence of all four
Table 4 perturbation frames. -/
theorem joint_experimental_regimes_nonvacuous :
    ((0 : ℝ) ≤ 0.7 ∧ (1 : ℝ) < 3 ∧ (0 : ℝ) < 5) ∧
    ((0 : ℝ) ≤ 0.4 ∧ (1 : ℝ) < 3 ∧ (0 : ℝ) < 5) ∧
    exp1Init ∈ attractorBall 3 12 ∧ exp2Init ∈ attractorBall 3 12 ∧
    tumorRHS 5 3 0.7 exp1Init ≠ 0 ∧ tumorRHS 5 3 0.4 exp2Init ≠ 0 ∧
    (∀ m : Fin 3, stack6 exp1Init (gsUnitFrame table4GroupI m).ofLp ∈ attractorBall 6 15) ∧
    (∀ m : Fin 3, stack6 exp2Init (gsUnitFrame table4GroupI m).ofLp ∈ attractorBall 6 15) ∧
    0 < (tumorODE 5 3 0.7).minBallStep 12 0.01 ∧
    0 < (tumorODE 5 3 0.4).minBallStep 12 0.01 ∧
    0 < (extTumorODE 5 3 0.7).minBallStep 15 0.01 ∧
    0 < (extTumorODE 5 3 0.4).minBallStep 15 0.01 ∧
    (tumorODE 5 3 0.7).mu = 9 ∧ (tumorODE 5 3 0.4).mu = 9 ∧
    (extTumorODE 5 3 0.7).mu = 30 ∧ (extTumorODE 5 3 0.4).mu = 30 ∧
    LinearIndependent ℝ table4GroupI ∧ LinearIndependent ℝ table4GroupII ∧
    LinearIndependent ℝ table4GroupIII ∧ LinearIndependent ℝ table4GroupIV := by
  have hstack : ∀ y₀ : Fin 3 → ℝ, y₀ ∈ attractorBall 3 12 →
      ∀ m : Fin 3, stack6 y₀ (gsUnitFrame table4GroupI m).ofLp ∈ attractorBall 6 15 :=
    fun y₀ hy m ↦ by
      rw [mem_attractorBall_iff]
      have h1 : ‖WithLp.toLp 2 y₀‖ ≤ 12 := (mem_attractorBall_iff).mp hy
      have h2 : ‖WithLp.toLp 2 (gsUnitFrame table4GroupI m).ofLp‖ = 1 := by
        simpa using (orthonormal_gsUnitFrame linearIndependent_table4GroupI).1 m
      exact (euclidean_norm_stack6_le _ _).trans (by linarith)
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    exp1Init_mem_attractorBall_12, exp2Init_mem_attractorBall_12, tumorRHS_exp1Init_ne_zero,
    tumorRHS_exp2Init_ne_zero, hstack exp1Init exp1Init_mem_attractorBall_12,
    hstack exp2Init exp2Init_mem_attractorBall_12,
    (tumorODE 5 3 0.7).minBallStep_pos 12 (by norm_num),
    (tumorODE 5 3 0.4).minBallStep_pos 12 (by norm_num),
    (extTumorODE 5 3 0.7).minBallStep_pos 15 (by norm_num),
    (extTumorODE 5 3 0.4).minBallStep_pos 15 (by norm_num), tumorODE_exp1_mu, tumorODE_exp2_mu,
    by rw [extTumorODE_mu_eq 5 0.7 (by norm_num)]; norm_num,
    by rw [extTumorODE_mu_eq 5 0.4 (by norm_num)]; norm_num,
    linearIndependent_table4GroupI, linearIndependent_table4GroupII,
    linearIndependent_table4GroupIII, linearIndependent_table4GroupIV⟩

end JointNonVacuity

end Papers.arxiv_2011_10664
