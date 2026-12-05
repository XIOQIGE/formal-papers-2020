module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi G. Patel, Indu Manickam, Nathaniel A.
   Trask, Mitchell A. Wood, Myoungkyu Lee, Ignacio Tomas, Eric C. Cyr, "Thermodynamically
   consistent physics-informed neural networks for hyperbolic systems", arXiv:2012.05343,
   https://arxiv.org/abs/2012.05343. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
public import PaperLib.NumericalAnalysis.Quadrature.HolderTrapezoid

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Control Volume Physics-Informed Neural Networks (Section 3, Parts 1–2)

Formalization of Section 3.1–3.2 (Eqns. (6)–(8)) of Patel–Manickam–Trask–Wood–Lee–Tomas–Cyr
(*Thermodynamically consistent physics-informed neural networks for hyperbolic systems*,
arXiv:2012.05343) under standard Lean axioms:

1. **Scattered $\ell_2(\mathcal{D})$ RMS norm & classical PINNs**: `scatteredL2Sq`,
   `scatteredL2Norm`, bridges to `NeuralNetwork.{physics,boundary,dirichletBoundary,data}Loss`,
   `classicalPINNLoss`, zero-loss characterization, `IsMinOn`, and `annSpaceTimeField`.
2. **Control Volume PINNs & 1D Cartesian meshes**: `conditionalExtendedFlux`,
   `conditionalFacetFlux`, `cvPINNLoss`, `CartesianSpaceTimeMesh`, `cartesianCellResidual`,
   global conservation telescoping, composite midpoint/trapezoidal approximations, $O(M^{-2})$
   bounds, and convergence as `M → ∞`.

## Source correspondence

From `main.tex` (Section 3, lines 164–227):
- `\label{eq:oldpinn}`: `scatteredL2Sq`, `scatteredL2Norm`, `classicalPINNLoss`,
  `classicalPINNLoss_eq_zero_iff`, `isMinOn_classicalPINNLoss_of_exact`.
- `\label{sec:cvpinns}` & `\label{eq:cvPINNloss}` (Eqn. (7)): `conditionalExtendedFlux`,
  `conditionalFacetFlux`, `cvPINNLoss`, `CartesianSpaceTimeMesh`, `cartesianCellResidual`,
  `sum_cartesianCellResidual_eq_globalBalance`, `cartesianCellResidualMidpoint`,
  `cartesianCellResidualTrapezoidal`, `tendsto_cartesianCvPINNLoss_{midpoint,trapezoidal}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2012_05343

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped BigOperators Topology

/-! ### 1. Scattered $\ell_2(\mathcal{D})$ RMS Norm and Classical Point-Collocation PINNs -/

section ClassicalPINN

/-- Squared scattered RMS residual `(∑ i, ‖f (pts i)‖²) / |ι|` (`0` when `ι` is empty). -/
def scatteredL2Sq {ι X E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (pts : ι → X) (f : X → E) : ℝ := (∑ i : ι, ‖f (pts i)‖ ^ 2) / (Fintype.card ι : ℝ)

lemma scatteredL2Sq_def {ι X E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (pts : ι → X) (f : X → E) :
    scatteredL2Sq pts f = (∑ i : ι, ‖f (pts i)‖ ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- Scattered RMS $\ell_2(\mathcal{D})$ norm `√(scatteredL2Sq pts f)`. -/
def scatteredL2Norm {ι X E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (pts : ι → X) (f : X → E) : ℝ := Real.sqrt (scatteredL2Sq pts f)

lemma scatteredL2Norm_def {ι X E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (pts : ι → X) (f : X → E) :
    scatteredL2Norm pts f = Real.sqrt (scatteredL2Sq pts f) := rfl

theorem scatteredL2Sq_nonneg {ι X E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (pts : ι → X) (f : X → E) : 0 ≤ scatteredL2Sq pts f :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

theorem scatteredL2Norm_nonneg {ι X E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (pts : ι → X) (f : X → E) : 0 ≤ scatteredL2Norm pts f := Real.sqrt_nonneg _

@[simp, grind =] theorem scatteredL2Norm_sq {ι X E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] (pts : ι → X) (f : X → E) :
    scatteredL2Norm pts f ^ 2 = scatteredL2Sq pts f := Real.sq_sqrt (scatteredL2Sq_nonneg pts f)

theorem scatteredL2Sq_eq_zero_of_isEmpty {ι X E : Type*} [Fintype ι] [IsEmpty ι]
    [SeminormedAddCommGroup E] (pts : ι → X) (f : X → E) : scatteredL2Sq pts f = 0 := by
  simp [scatteredL2Sq]

theorem scatteredL2Sq_eq_zero_iff {ι X E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    (pts : ι → X) (f : X → E) : scatteredL2Sq pts f = 0 ↔ ∀ i, f (pts i) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [scatteredL2Sq, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero]

theorem scatteredL2Norm_eq_zero_iff {ι X E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] (pts : ι → X) (f : X → E) :
    scatteredL2Norm pts f = 0 ↔ ∀ i, f (pts i) = 0 := by
  rw [scatteredL2Norm, Real.sqrt_eq_zero (scatteredL2Sq_nonneg pts f), scatteredL2Sq_eq_zero_iff]

/-- Bridge between `NeuralNetwork.physicsLoss` and `scatteredL2Sq`. -/
theorem physicsLoss_eq_scatteredL2Sq {ι X Y W : Type*} [Fintype ι] [SeminormedAddCommGroup W]
    (D : (X → Y) → X → W) (f : X → W) (pts : ι → X) (u : X → Y) :
    NeuralNetwork.physicsLoss D f pts u =
      scatteredL2Sq pts (NeuralNetwork.physicsResidual D f u) := rfl

/-- Bridge between `NeuralNetwork.boundaryLoss` and `scatteredL2Sq`. -/
theorem boundaryLoss_eq_scatteredL2Sq {ι X Y B : Type*} [Fintype ι] [SeminormedAddCommGroup B]
    (B_op : (X → Y) → X → B) (φ : X → B) (pts : ι → X) (u : X → Y) :
    NeuralNetwork.boundaryLoss B_op φ pts u = scatteredL2Sq pts (fun x ↦ B_op u x - φ x) := rfl

/-- Bridge between `NeuralNetwork.dirichletBoundaryLoss` and `scatteredL2Sq`. -/
theorem dirichletBoundaryLoss_eq_scatteredL2Sq {ι X Y : Type*} [Fintype ι]
    [SeminormedAddCommGroup Y] (φ : X → Y) (pts : ι → X) (u : X → Y) :
    NeuralNetwork.dirichletBoundaryLoss φ pts u = scatteredL2Sq pts (fun x ↦ u x - φ x) := rfl

/-- Bridge between `NeuralNetwork.dataLoss` and `scatteredL2Sq`. -/
theorem dataLoss_eq_scatteredL2Sq {ι X Y : Type*} [Fintype ι] [SeminormedAddCommGroup Y]
    (obs_x : ι → X) (obs_u : ι → Y) (u : X → Y) :
    NeuralNetwork.dataLoss obs_x obs_u u = scatteredL2Sq id (fun i ↦ u (obs_x i) - obs_u i) := rfl

/-- For scalar fields, `scatteredL2Norm` of the difference equals `rootMeanSquareError`. -/
theorem scatteredL2Norm_sub_eq_rootMeanSquareError {ι X : Type*} [Fintype ι]
    (pts : ι → X) (f g : X → ℝ) :
    scatteredL2Norm pts (fun x ↦ f x - g x) =
      NumericalAnalysis.rootMeanSquareError (fun i ↦ f (pts i)) (fun i ↦ g (pts i)) := by
  simp only [scatteredL2Norm, scatteredL2Sq, NumericalAnalysis.rootMeanSquareError_def,
    Real.norm_eq_abs, sq_abs]

/-- Euclidean norm squared `∑ p, v p ^ 2` on `Fin P → ℝ`. -/
def euclidNormSq {P : ℕ} (v : Fin P → ℝ) : ℝ := ∑ p : Fin P, v p ^ 2

lemma euclidNormSq_def {P : ℕ} (v : Fin P → ℝ) :
    euclidNormSq v = ∑ p : Fin P, v p ^ 2 := rfl

theorem euclidNormSq_nonneg {P : ℕ} (v : Fin P → ℝ) : 0 ≤ euclidNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem euclidNormSq_eq_zero_iff {P : ℕ} (v : Fin P → ℝ) : euclidNormSq v = 0 ↔ v = 0 := by
  rw [euclidNormSq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

private lemma toLp_eq_zero_iff {P : ℕ} (v : Fin P → ℝ) : WithLp.toLp 2 v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i, fun h ↦ by subst h; rfl⟩

/-- Space-time divergence `∂_t u + ∑_j ∂_{x_j} (F_j(u))` on `ℝ × (Fin d → ℝ)`. -/
def pinnSpaceTimeDiv {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) (tx : ℝ × (Fin d → ℝ)) (p : Fin P) : ℝ :=
  deriv (fun τ ↦ u (τ, tx.2) p) tx.1 +
    ∑ j : Fin d, deriv (fun s ↦ F (u (tx.1, Function.update tx.2 j s)) j p) (tx.2 j)

lemma pinnSpaceTimeDiv_def {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) (tx : ℝ × (Fin d → ℝ)) (p : Fin P) :
    pinnSpaceTimeDiv F u tx p =
      deriv (fun τ ↦ u (τ, tx.2) p) tx.1 +
        ∑ j : Fin d, deriv (fun s ↦ F (u (tx.1, Function.update tx.2 j s)) j p) (tx.2 j) := rfl

/-- Boundary normal flux `F(u) · n` at space-time point `tx` with spatial normal `n`. -/
def boundaryNormalFlux {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) (tx : ℝ × (Fin d → ℝ)) (n : Fin d → ℝ) (p : Fin P) : ℝ :=
  ∑ j : Fin d, F (u tx) j p * n j

lemma boundaryNormalFlux_def {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) (tx : ℝ × (Fin d → ℝ)) (n : Fin d → ℝ) (p : Fin P) :
    boundaryNormalFlux F u tx n p = ∑ j : Fin d, F (u tx) j p * n j := rfl

section ClassicalLossOps
variable {d P : ℕ} {ι_int ι_ic ι_bc : Type*} [Fintype ι_int] [Fintype ι_ic] [Fintype ι_bc]
  (F : (Fin P → ℝ) → Fin d → Fin P → ℝ) (u₀ : (Fin d → ℝ) → Fin P → ℝ)
  (pts_int : ι_int → ℝ × (Fin d → ℝ)) (pts_ic : ι_ic → Fin d → ℝ)
  (pts_bc : ι_bc → ℝ × (Fin d → ℝ)) (n_bc : ι_bc → Fin d → ℝ) (g_bc : ι_bc → Fin P → ℝ)

/-- Classical point-collocation PINNs least-squares loss combining interior PDE residual,
initial-condition penalty (`ε₀`), and upwind flux boundary penalty (`ε_Γ`). -/
def classicalPINNLoss (ε₀ ε_Γ : ℝ) (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) : ℝ :=
  scatteredL2Sq pts_int (fun tx ↦ WithLp.toLp 2 (pinnSpaceTimeDiv F u tx)) +
    ε₀ * scatteredL2Sq pts_ic (fun x ↦ WithLp.toLp 2 (u (0, x) - u₀ x)) +
    ε_Γ * scatteredL2Sq id
      (fun i ↦ WithLp.toLp 2 (boundaryNormalFlux F u (pts_bc i) (n_bc i) - g_bc i))

lemma classicalPINNLoss_def (ε₀ ε_Γ : ℝ) (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) :
    classicalPINNLoss F u₀ pts_int pts_ic pts_bc n_bc g_bc ε₀ ε_Γ u =
      scatteredL2Sq pts_int (fun tx ↦ WithLp.toLp 2 (pinnSpaceTimeDiv F u tx)) +
        ε₀ * scatteredL2Sq pts_ic (fun x ↦ WithLp.toLp 2 (u (0, x) - u₀ x)) +
        ε_Γ * scatteredL2Sq id
          (fun i ↦ WithLp.toLp 2 (boundaryNormalFlux F u (pts_bc i) (n_bc i) - g_bc i)) := rfl

theorem classicalPINNLoss_nonneg {ε₀ ε_Γ : ℝ} (hε₀ : 0 ≤ ε₀) (hεΓ : 0 ≤ ε_Γ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) :
    0 ≤ classicalPINNLoss F u₀ pts_int pts_ic pts_bc n_bc g_bc ε₀ ε_Γ u :=
  add_nonneg (add_nonneg (scatteredL2Sq_nonneg _ _) (mul_nonneg hε₀ (scatteredL2Sq_nonneg _ _)))
    (mul_nonneg hεΓ (scatteredL2Sq_nonneg _ _))

/-- Zero-loss characterization of `classicalPINNLoss` on nonempty collocation grids. -/
theorem classicalPINNLoss_eq_zero_iff [Nonempty ι_int] [Nonempty ι_ic] [Nonempty ι_bc]
    {ε₀ ε_Γ : ℝ} (hε₀ : 0 < ε₀) (hεΓ : 0 < ε_Γ) (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) :
    classicalPINNLoss F u₀ pts_int pts_ic pts_bc n_bc g_bc ε₀ ε_Γ u = 0 ↔
      (∀ i, pinnSpaceTimeDiv F u (pts_int i) = 0) ∧ (∀ j, u (0, pts_ic j) = u₀ (pts_ic j)) ∧
      (∀ k, boundaryNormalFlux F u (pts_bc k) (n_bc k) = g_bc k) := by
  rw [classicalPINNLoss,
    add_eq_zero_iff_of_nonneg (add_nonneg (scatteredL2Sq_nonneg _ _)
        (mul_nonneg hε₀.le (scatteredL2Sq_nonneg _ _)))
      (mul_nonneg hεΓ.le (scatteredL2Sq_nonneg _ _)),
    add_eq_zero_iff_of_nonneg (scatteredL2Sq_nonneg _ _)
      (mul_nonneg hε₀.le (scatteredL2Sq_nonneg _ _)),
    mul_eq_zero, mul_eq_zero, or_iff_right hε₀.ne', or_iff_right hεΓ.ne',
    scatteredL2Sq_eq_zero_iff, scatteredL2Sq_eq_zero_iff, scatteredL2Sq_eq_zero_iff]
  simp only [id_eq, toLp_eq_zero_iff, sub_eq_zero, and_assoc]

/-- Global optimality (`IsMinOn`) of any classical solution matching all collocation points. -/
theorem isMinOn_classicalPINNLoss_of_exact {ε₀ ε_Γ : ℝ} (hε₀ : 0 ≤ ε₀) (hεΓ : 0 ≤ ε_Γ)
    {u : ℝ × (Fin d → ℝ) → Fin P → ℝ} (hint : ∀ i, pinnSpaceTimeDiv F u (pts_int i) = 0)
    (hic : ∀ j, u (0, pts_ic j) = u₀ (pts_ic j))
    (hbc : ∀ k, boundaryNormalFlux F u (pts_bc k) (n_bc k) = g_bc k) :
    IsMinOn (classicalPINNLoss F u₀ pts_int pts_ic pts_bc n_bc g_bc ε₀ ε_Γ) Set.univ u := by
  intro v _
  have hu : classicalPINNLoss F u₀ pts_int pts_ic pts_bc n_bc g_bc ε₀ ε_Γ u = 0 := by
    rw [classicalPINNLoss]; simp [scatteredL2Sq, hint, hic, hbc]
  change classicalPINNLoss F u₀ pts_int pts_ic pts_bc n_bc g_bc ε₀ ε_Γ u ≤
    classicalPINNLoss F u₀ pts_int pts_ic pts_bc n_bc g_bc ε₀ ε_Γ v
  rw [hu]; exact classicalPINNLoss_nonneg F u₀ pts_int pts_ic pts_bc n_bc g_bc hε₀ hεΓ v
end ClassicalLossOps

/-- Bridge expressing `classicalPINNLoss` via `NeuralNetwork.pinnLoss` and `boundaryLoss`. -/
theorem classicalPINNLoss_eq_pinnLoss_add {d P : ℕ} {ι_int ι_ic ι_bc : Type*}
    [Fintype ι_int] [Fintype ι_ic] [Fintype ι_bc]
    (F : (Fin P → ℝ) → Fin d → Fin P → ℝ) (u₀ : (Fin d → ℝ) → Fin P → ℝ)
    (pts_int : ι_int → ℝ × (Fin d → ℝ)) (pts_ic : ι_ic → Fin d → ℝ)
    (pts_bc : ι_bc → ℝ × (Fin d → ℝ)) (n_fn : ℝ × (Fin d → ℝ) → Fin d → ℝ)
    (g_fn : ℝ × (Fin d → ℝ) → Fin P → ℝ) (ε₀ ε_Γ : ℝ) (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) :
    classicalPINNLoss F u₀ pts_int pts_ic pts_bc (fun k ↦ n_fn (pts_bc k))
        (fun k ↦ g_fn (pts_bc k)) ε₀ ε_Γ u =
      NeuralNetwork.pinnLoss 1 ε₀ (fun v tx ↦ WithLp.toLp 2 (pinnSpaceTimeDiv F v tx)) 0
        (fun v tx ↦ WithLp.toLp 2 (v tx)) (fun tx ↦ WithLp.toLp 2 (u₀ tx.2))
        pts_int (fun j ↦ (0, pts_ic j)) u +
      ε_Γ * NeuralNetwork.boundaryLoss
        (fun v tx ↦ WithLp.toLp 2 (boundaryNormalFlux F v tx (n_fn tx)))
        (fun tx ↦ WithLp.toLp 2 (g_fn tx)) pts_bc u := by
  have hsub : ∀ a b : Fin P → ℝ, WithLp.toLp 2 (a - b) = WithLp.toLp 2 a - WithLp.toLp 2 b :=
    fun _ _ ↦ rfl
  simp only [classicalPINNLoss, NeuralNetwork.pinnLoss_def, one_mul, NeuralNetwork.physicsLoss_def,
    NeuralNetwork.boundaryLoss_def, NeuralNetwork.physicsResidual_apply, Pi.zero_apply, sub_zero,
    scatteredL2Sq, id_eq, hsub]

/-- Space-time neural network realization `NN(t, x)` via `NeuralNetwork.ANN.realizeAt`. -/
def annSpaceTimeField (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {d P : ℕ}
    (hin : Φ.inDim = d + 1) (hout : Φ.outDim = P) (tx : ℝ × (Fin d → ℝ)) : Fin P → ℝ :=
  Φ.realizeAt a hin hout (Fin.cons (α := fun _ ↦ ℝ) tx.1 tx.2)

lemma annSpaceTimeField_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {d P : ℕ}
    (hin : Φ.inDim = d + 1) (hout : Φ.outDim = P) (tx : ℝ × (Fin d → ℝ)) :
    annSpaceTimeField Φ a hin hout tx =
      Φ.realizeAt a hin hout (Fin.cons (α := fun _ ↦ ℝ) tx.1 tx.2) := rfl

private lemma contDiff_finCons_prod {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun tx : ℝ × (Fin d → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) tx.1 tx.2) :=
  contDiff_pi.mpr fun i ↦ Fin.cases contDiff_fst
    (fun j ↦ (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp contDiff_snd) i

/-- Smoothness (`ContDiff`) of `annSpaceTimeField` inherited from the activation `a`. -/
theorem contDiff_annSpaceTimeField (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) {d P : ℕ} (hin : Φ.inDim = d + 1) (hout : Φ.outDim = P) :
    ContDiff ℝ k (annSpaceTimeField Φ a hin hout) :=
  (Φ.contDiff_realizeAt ha hin hout).comp contDiff_finCons_prod

/-- Every `Real.tanh`-activated `annSpaceTimeField` is `C^∞` smooth on space-time. -/
theorem contDiff_annSpaceTimeField_tanh (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {d P : ℕ}
    (hin : Φ.inDim = d + 1) (hout : Φ.outDim = P) :
    ContDiff ℝ k (annSpaceTimeField Φ Real.tanh hin hout) :=
  contDiff_annSpaceTimeField Φ NeuralNetwork.contDiff_tanh hin hout

theorem annSpaceTimeField_differentiable_t (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) {d P : ℕ} (hin : Φ.inDim = d + 1) (hout : Φ.outDim = P)
    (x : Fin d → ℝ) (p : Fin P) :
    Differentiable ℝ (fun τ ↦ annSpaceTimeField Φ a hin hout (τ, x) p) := fun τ ↦
  differentiableAt_pi.mp (((contDiff_annSpaceTimeField Φ ha hin hout).differentiable one_ne_zero
    |>.comp (differentiable_id.prodMk (differentiable_const x))) τ) p

end ClassicalPINN

/-! ### 2. Control Volume PINNs and 1D Cartesian Space-Time Meshes -/

section ControlVolumePINN

/-- Extended space-time flux `F̂(u) = ⟨uᵀ, F(u)⟩`. -/
def extendedSpaceTimeFlux {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ) (u : Fin P → ℝ) :
    Fin (d + 1) → Fin P → ℝ := Fin.cons u (F u)

lemma extendedSpaceTimeFlux_def {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ) (u : Fin P → ℝ) :
    extendedSpaceTimeFlux F u = Fin.cons u (F u) := rfl

/-- Normal contraction `F̂ · n` of a space-time flux `F̂` with normal vector `n`. -/
def spaceTimeFluxDot {d P : ℕ} (Fhat : Fin (d + 1) → Fin P → ℝ) (n : Fin (d + 1) → ℝ) :
    Fin P → ℝ := fun p ↦ ∑ μ : Fin (d + 1), Fhat μ p * n μ

lemma spaceTimeFluxDot_def {d P : ℕ} (Fhat : Fin (d + 1) → Fin P → ℝ) (n : Fin (d + 1) → ℝ) :
    spaceTimeFluxDot Fhat n = fun p ↦ ∑ μ : Fin (d + 1), Fhat μ p * n μ := rfl

@[simp] theorem spaceTimeFluxDot_extended_south {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : Fin P → ℝ) : spaceTimeFluxDot (extendedSpaceTimeFlux F u) (Fin.cons (-1) 0) = -u := by
  ext p; simp [spaceTimeFluxDot, extendedSpaceTimeFlux, Fin.sum_univ_succ]

/-- Conditional space-time flux `F̃`: `F̂(u)` in `Ω` and `g n̂` on upwind boundary facets `Γ₋`. -/
def conditionalExtendedFlux {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) (isUpwind : Prop) [Decidable isUpwind]
    (g : Fin P → ℝ) (n : Fin (d + 1) → ℝ) (tx : ℝ × (Fin d → ℝ)) :
    Fin (d + 1) → Fin P → ℝ :=
  if isUpwind then (fun μ p ↦ g p * n μ) else extendedSpaceTimeFlux F (u tx)

lemma conditionalExtendedFlux_def {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) (isUpwind : Prop) [Decidable isUpwind]
    (g : Fin P → ℝ) (n : Fin (d + 1) → ℝ) (tx : ℝ × (Fin d → ℝ)) :
    conditionalExtendedFlux F u isUpwind g n tx =
      if isUpwind then (fun μ p ↦ g p * n μ) else extendedSpaceTimeFlux F (u tx) := rfl

/-- Conditional normal facet flux `F̃ · n`: `g` on unit-normal upwind facets and `F̂(u) · n` in
interior facets. -/
def conditionalFacetFlux {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) (isUpwind : Prop) [Decidable isUpwind]
    (g : Fin P → ℝ) (n : Fin (d + 1) → ℝ) (tx : ℝ × (Fin d → ℝ)) : Fin P → ℝ :=
  spaceTimeFluxDot (conditionalExtendedFlux F u isUpwind g n tx) n

lemma conditionalFacetFlux_def {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) (isUpwind : Prop) [Decidable isUpwind]
    (g : Fin P → ℝ) (n : Fin (d + 1) → ℝ) (tx : ℝ × (Fin d → ℝ)) :
    conditionalFacetFlux F u isUpwind g n tx =
      spaceTimeFluxDot (conditionalExtendedFlux F u isUpwind g n tx) n := rfl

theorem conditionalFacetFlux_interior {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) {isUpwind : Prop} [Decidable isUpwind] (h : ¬ isUpwind)
    (g : Fin P → ℝ) (n : Fin (d + 1) → ℝ) (tx : ℝ × (Fin d → ℝ)) :
    conditionalFacetFlux F u isUpwind g n tx =
      spaceTimeFluxDot (extendedSpaceTimeFlux F (u tx)) n := by
  simp [conditionalFacetFlux, conditionalExtendedFlux, h]

theorem conditionalFacetFlux_upwind {d P : ℕ} (F : (Fin P → ℝ) → Fin d → Fin P → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin P → ℝ) {isUpwind : Prop} [Decidable isUpwind] (h : isUpwind)
    (g : Fin P → ℝ) {n : Fin (d + 1) → ℝ} (hn : ∑ μ : Fin (d + 1), n μ ^ 2 = 1)
    (tx : ℝ × (Fin d → ℝ)) : conditionalFacetFlux F u isUpwind g n tx = g := by
  ext p; simp only [conditionalFacetFlux, conditionalExtendedFlux,
    ite_eq_left_iff.mpr (absurd h), spaceTimeFluxDot]
  calc ∑ μ : Fin (d + 1), g p * n μ * n μ
      = g p * ∑ μ : Fin (d + 1), n μ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
    _ = g p := by rw [hn, mul_one]

/-- General control-volume PINNs loss `L_cvPINN = ∑_c ‖∫_{∂c} F̃ · dA‖₂²`. -/
def cvPINNLoss {P : ℕ} {ι_c : Type*} [Fintype ι_c] (cellFlux : ι_c → Fin P → ℝ) : ℝ :=
  ∑ c : ι_c, euclidNormSq (cellFlux c)

lemma cvPINNLoss_def {P : ℕ} {ι_c : Type*} [Fintype ι_c] (cellFlux : ι_c → Fin P → ℝ) :
    cvPINNLoss cellFlux = ∑ c : ι_c, euclidNormSq (cellFlux c) := rfl

theorem cvPINNLoss_nonneg {P : ℕ} {ι_c : Type*} [Fintype ι_c] (cellFlux : ι_c → Fin P → ℝ) :
    0 ≤ cvPINNLoss cellFlux := Finset.sum_nonneg fun _ _ ↦ euclidNormSq_nonneg _

theorem cvPINNLoss_eq_zero_iff {P : ℕ} {ι_c : Type*} [Fintype ι_c]
    (cellFlux : ι_c → Fin P → ℝ) : cvPINNLoss cellFlux = 0 ↔ ∀ c p, cellFlux c p = 0 := by
  rw [cvPINNLoss, Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ euclidNormSq_nonneg (cellFlux c)]
  simp only [Finset.mem_univ, forall_const, euclidNormSq_eq_zero_iff, funext_iff, Pi.zero_apply]

theorem isMinOn_cvPINNLoss_of_exact {V : Type*} {P : ℕ} {ι_c : Type*} [Fintype ι_c]
    (cellFlux : V → ι_c → Fin P → ℝ) {u : V} (hu : ∀ c p, cellFlux u c p = 0) :
    IsMinOn (fun v ↦ cvPINNLoss (cellFlux v)) Set.univ u := by
  intro v _; change cvPINNLoss (cellFlux u) ≤ cvPINNLoss (cellFlux v)
  rw [(cvPINNLoss_eq_zero_iff (cellFlux u)).mpr hu]; exact cvPINNLoss_nonneg _

/-- Uniform 1D Cartesian space-time mesh on `[xa, xb] × [0, T]` with `Nx × Nt` cells. -/
@[ext]
structure CartesianSpaceTimeMesh where
  /-- Left endpoint `x_a` of the spatial interval `[xa, xb]`. -/
  xa : ℝ
  /-- Right endpoint `x_b` of the spatial interval `[xa, xb]`. -/
  xb : ℝ
  hab : xa < xb
  /-- Final time horizon `T > 0`. -/
  T : ℝ
  hT : 0 < T
  /-- Number of spatial grid cells `N_x > 0`. -/
  Nx : ℕ
  /-- Number of temporal grid cells `N_t > 0`. -/
  Nt : ℕ
  hNx : 0 < Nx
  hNt : 0 < Nt

namespace CartesianSpaceTimeMesh

/-- Uniform spatial cell width `Δx = (x_b - x_a) / N_x`. -/
def dx (m : CartesianSpaceTimeMesh) : ℝ := (m.xb - m.xa) / m.Nx
/-- Uniform temporal cell step `Δt = T / N_t`. -/
def dt (m : CartesianSpaceTimeMesh) : ℝ := m.T / m.Nt
lemma dx_def (m : CartesianSpaceTimeMesh) : m.dx = (m.xb - m.xa) / m.Nx := rfl
lemma dt_def (m : CartesianSpaceTimeMesh) : m.dt = m.T / m.Nt := rfl
theorem dx_pos (m : CartesianSpaceTimeMesh) : 0 < m.dx :=
  div_pos (sub_pos.mpr m.hab) (Nat.cast_pos.mpr m.hNx)
theorem dt_pos (m : CartesianSpaceTimeMesh) : 0 < m.dt :=
  div_pos m.hT (Nat.cast_pos.mpr m.hNt)
/-- Spatial face coordinate `x_{k - 1/2} = x_a + k Δx`. -/
def xFace (m : CartesianSpaceTimeMesh) (k : ℕ) : ℝ := m.xa + (k : ℝ) * m.dx
/-- Temporal face coordinate `t_{n - 1/2} = n Δt`. -/
def tFace (m : CartesianSpaceTimeMesh) (n : ℕ) : ℝ := (n : ℝ) * m.dt
lemma xFace_def (m : CartesianSpaceTimeMesh) (k : ℕ) :
    m.xFace k = m.xa + (k : ℝ) * m.dx := rfl
lemma tFace_def (m : CartesianSpaceTimeMesh) (n : ℕ) : m.tFace n = (n : ℝ) * m.dt := rfl

@[simp] theorem xFace_zero (m : CartesianSpaceTimeMesh) : m.xFace 0 = m.xa := by simp [xFace]
@[simp] theorem xFace_Nx (m : CartesianSpaceTimeMesh) : m.xFace m.Nx = m.xb := by
  have h : (m.Nx : ℝ) ≠ 0 := (Nat.cast_pos.mpr m.hNx).ne'
  simp only [xFace, dx, mul_div_cancel₀ _ h]; ring
@[simp] theorem tFace_zero (m : CartesianSpaceTimeMesh) : m.tFace 0 = 0 := by simp [tFace]
@[simp] theorem tFace_Nt (m : CartesianSpaceTimeMesh) : m.tFace m.Nt = m.T := by
  have h : (m.Nt : ℝ) ≠ 0 := (Nat.cast_pos.mpr m.hNt).ne'
  simp only [tFace, dt, mul_div_cancel₀ _ h]

theorem xFace_strictMono (m : CartesianSpaceTimeMesh) : StrictMono m.xFace := fun _ _ hjk ↦ by
  simp only [xFace]; have : (_ : ℝ) < (_ : ℝ) := Nat.cast_lt.mpr hjk; nlinarith [m.dx_pos]
theorem tFace_strictMono (m : CartesianSpaceTimeMesh) : StrictMono m.tFace := fun _ _ hjk ↦ by
  simp only [tFace]; have : (_ : ℝ) < (_ : ℝ) := Nat.cast_lt.mpr hjk; nlinarith [m.dt_pos]

theorem xFace_mem_Icc {m : CartesianSpaceTimeMesh} {k : ℕ} (hk : k ≤ m.Nx) :
    m.xFace k ∈ Icc m.xa m.xb := by
  rw [← m.xFace_zero, ← m.xFace_Nx]
  exact ⟨m.xFace_strictMono.monotone (Nat.zero_le k), m.xFace_strictMono.monotone hk⟩

theorem tFace_mem_Icc {m : CartesianSpaceTimeMesh} {n : ℕ} (hn : n ≤ m.Nt) :
    m.tFace n ∈ Icc 0 m.T := by
  rw [← m.tFace_zero, ← m.tFace_Nt]
  exact ⟨m.tFace_strictMono.monotone (Nat.zero_le n), m.tFace_strictMono.monotone hn⟩

/-- Spatial cell center coordinate `x_i = x_a + (i + 1/2) Δx`. -/
def xCenter (m : CartesianSpaceTimeMesh) (i : Fin m.Nx) : ℝ := m.xa + ((i : ℝ) + 1 / 2) * m.dx
/-- Temporal cell center coordinate `t_n = (n + 1/2) Δt`. -/
def tCenter (m : CartesianSpaceTimeMesh) (n : Fin m.Nt) : ℝ := ((n : ℝ) + 1 / 2) * m.dt
lemma xCenter_def (m : CartesianSpaceTimeMesh) (i : Fin m.Nx) :
    m.xCenter i = m.xa + ((i : ℝ) + 1 / 2) * m.dx := rfl
lemma tCenter_def (m : CartesianSpaceTimeMesh) (n : Fin m.Nt) :
    m.tCenter n = ((n : ℝ) + 1 / 2) * m.dt := rfl

theorem xCenter_strictMono (m : CartesianSpaceTimeMesh) : StrictMono m.xCenter := fun _ _ hij ↦ by
  simp only [xCenter]; have : (_ : ℝ) < (_ : ℝ) := Nat.cast_lt.mpr hij; nlinarith [m.dx_pos]

theorem xCenter_mem_Icc (m : CartesianSpaceTimeMesh) (i : Fin m.Nx) :
    m.xCenter i ∈ Icc m.xa m.xb := by
  have hi1 : (i : ℝ) + 1 ≤ m.Nx := by exact_mod_cast i.isLt
  have hdx := m.dx_pos.le
  refine ⟨by simp only [xCenter]; nlinarith [Nat.cast_nonneg (α := ℝ) i.val], ?_⟩
  rw [← m.xFace_Nx]; simp only [xCenter, xFace]; nlinarith

theorem tCenter_mem_Icc (m : CartesianSpaceTimeMesh) (n : Fin m.Nt) :
    m.tCenter n ∈ Icc 0 m.T := by
  have hn1 : (n : ℝ) + 1 ≤ m.Nt := by exact_mod_cast n.isLt
  have hdt := m.dt_pos.le
  refine ⟨by simp only [tCenter]; nlinarith [Nat.cast_nonneg (α := ℝ) n.val], ?_⟩
  rw [← m.tFace_Nt]; simp only [tCenter, tFace]; nlinarith

end CartesianSpaceTimeMesh

/-- Generic 4-facet space-time cell balance parameterized by an interval functional `Q`. -/
def cartesianCellQuad (m : CartesianSpaceTimeMesh) (Q : (ℝ → ℝ) → ℝ → ℝ → ℝ)
    (uVal : ℝ → ℝ → ℝ) (u0Val : ℝ → ℝ) (eastUpwind westUpwind : Bool)
    (fluxVal : ℝ → ℝ → ℝ) (gE gW : ℝ → ℝ) (i : Fin m.Nx) (n : Fin m.Nt) : ℝ :=
  Q (uVal (m.tFace (n + 1))) (m.xFace i) (m.xFace (i + 1)) -
    (if n.val = 0 then Q u0Val (m.xFace i) (m.xFace (i + 1))
     else Q (uVal (m.tFace n)) (m.xFace i) (m.xFace (i + 1))) +
    (if i.val + 1 = m.Nx ∧ eastUpwind then Q gE (m.tFace n) (m.tFace (n + 1))
     else Q (fun t ↦ fluxVal t (m.xFace (i + 1))) (m.tFace n) (m.tFace (n + 1))) +
    (if i.val = 0 ∧ westUpwind then Q gW (m.tFace n) (m.tFace (n + 1))
     else -Q (fun t ↦ fluxVal t (m.xFace i)) (m.tFace n) (m.tFace (n + 1)))

lemma cartesianCellQuad_def (m : CartesianSpaceTimeMesh) (Q : (ℝ → ℝ) → ℝ → ℝ → ℝ)
    (uVal : ℝ → ℝ → ℝ) (u0Val : ℝ → ℝ) (eastUpwind westUpwind : Bool)
    (fluxVal : ℝ → ℝ → ℝ) (gE gW : ℝ → ℝ) (i : Fin m.Nx) (n : Fin m.Nt) :
    cartesianCellQuad m Q uVal u0Val eastUpwind westUpwind fluxVal gE gW i n =
      Q (uVal (m.tFace (n + 1))) (m.xFace i) (m.xFace (i + 1)) -
        (if n.val = 0 then Q u0Val (m.xFace i) (m.xFace (i + 1))
         else Q (uVal (m.tFace n)) (m.xFace i) (m.xFace (i + 1))) +
        (if i.val + 1 = m.Nx ∧ eastUpwind then Q gE (m.tFace n) (m.tFace (n + 1))
         else Q (fun t ↦ fluxVal t (m.xFace (i + 1))) (m.tFace n) (m.tFace (n + 1))) +
        (if i.val = 0 ∧ westUpwind then Q gW (m.tFace n) (m.tFace (n + 1))
         else -Q (fun t ↦ fluxVal t (m.xFace i)) (m.tFace n) (m.tFace (n + 1))) := rfl

private lemma sum_fin_telescoping_time {N : ℕ} (hN : 0 < N) (a : ℕ → ℝ) (a0 : ℝ) :
    ∑ n : Fin N, (a (n.val + 1) - if n.val = 0 then a0 else a n.val) = a N - a0 := by
  have hc : ∀ n : Fin N, (a (n.val + 1) - if n.val = 0 then a0 else a n.val) =
      (if n.val + 1 = 0 then a0 else a (n.val + 1)) - (if n.val = 0 then a0 else a n.val) :=
    fun n ↦ by simp
  simp_rw [hc]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k + 1 = 0 then a0 else a (k + 1)) -
      (if k = 0 then a0 else a k)) N, Finset.sum_range_sub (fun k ↦ if k = 0 then a0 else a k) N]
  simp [hN.ne']

private lemma sum_fin_telescoping_space {N : ℕ} (hN : 0 < N) (a : ℕ → ℝ) (bE bW : ℝ)
    (hE hW : Bool) :
    ∑ i : Fin N, ((if i.val + 1 = N ∧ hE then bE else a (i.val + 1)) +
        (if i.val = 0 ∧ hW then bW else -a i.val)) =
      (if hE then bE else a N) + (if hW then bW else -a 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k + 1 = N ∧ hE then bE else a (k + 1)) +
      (if k = 0 ∧ hW then bW else -a k)) N]
  have hs : ∀ k ∈ Finset.range N, ((if k + 1 = N ∧ hE then bE else a (k + 1)) +
        (if k = 0 ∧ hW then bW else -a k)) =
      (a (k + 1) - a k) + (if k + 1 = N then (if hE then bE - a N else 0) else 0) +
        (if k = 0 then (if hW then bW + a 0 else 0) else 0) := fun k _ ↦ by
    cases hE <;> cases hW <;> simp only [Bool.false_eq_true, and_false, and_true, ↓reduceIte] <;>
      split_ifs <;> simp_all <;> ring
  have hsub : ∀ k, (k + 1 = N ↔ k = N - 1) := fun k ↦ by omega
  rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub a N]
  simp_rw [hsub]
  rw [Finset.sum_ite_eq' (Finset.range N) (N - 1) (fun _ ↦ if hE then bE - a N else 0),
    Finset.sum_ite_eq' (Finset.range N) 0 (fun _ ↦ if hW then bW + a 0 else 0)]
  simp only [Finset.mem_range, hN, Nat.sub_lt hN zero_lt_one, ↓reduceIte]
  cases hE <;> cases hW <;> simp <;> ring

private lemma sum_cartesianCellQuad_eq_globalQuadBalance (m : CartesianSpaceTimeMesh)
    (Q : (ℝ → ℝ) → ℝ → ℝ → ℝ) (uVal : ℝ → ℝ → ℝ) (u0Val : ℝ → ℝ)
    (eastUpwind westUpwind : Bool) (fluxVal : ℝ → ℝ → ℝ) (gE gW : ℝ → ℝ) :
    ∑ c : Fin m.Nx × Fin m.Nt,
        cartesianCellQuad m Q uVal u0Val eastUpwind westUpwind fluxVal gE gW c.1 c.2 =
      (∑ i : Fin m.Nx, (Q (uVal m.T) (m.xFace i) (m.xFace (i + 1)) -
         Q u0Val (m.xFace i) (m.xFace (i + 1)))) +
      ∑ n : Fin m.Nt,
        ((if eastUpwind then Q gE (m.tFace n) (m.tFace (n + 1))
          else Q (fun t ↦ fluxVal t m.xb) (m.tFace n) (m.tFace (n + 1))) +
         (if westUpwind then Q gW (m.tFace n) (m.tFace (n + 1))
          else -Q (fun t ↦ fluxVal t m.xa) (m.tFace n) (m.tFace (n + 1)))) := by
  let T := fun (i : Fin m.Nx) (n : Fin m.Nt) ↦ Q (uVal (m.tFace (n + 1))) (m.xFace i)
    (m.xFace (i + 1)) - (if n.val = 0 then Q u0Val (m.xFace i) (m.xFace (i + 1))
      else Q (uVal (m.tFace n)) (m.xFace i) (m.xFace (i + 1)))
  let S := fun (i : Fin m.Nx) (n : Fin m.Nt) ↦
    (if i.val + 1 = m.Nx ∧ eastUpwind then Q gE (m.tFace n) (m.tFace (n + 1))
     else Q (fun t ↦ fluxVal t (m.xFace (i + 1))) (m.tFace n) (m.tFace (n + 1))) +
    (if i.val = 0 ∧ westUpwind then Q gW (m.tFace n) (m.tFace (n + 1))
     else -Q (fun t ↦ fluxVal t (m.xFace i)) (m.tFace n) (m.tFace (n + 1)))
  have hcell : ∀ i : Fin m.Nx,
      ∑ n : Fin m.Nt, cartesianCellQuad m Q uVal u0Val eastUpwind westUpwind fluxVal gE gW i n =
        (∑ n : Fin m.Nt, T i n) + (∑ n : Fin m.Nt, S i n) := fun i ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [cartesianCellQuad, T, S]; ring
  rw [Fintype.sum_prod_type]; simp_rw [hcell]; rw [Finset.sum_add_distrib]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [T, m.tFace_Nt] using sum_fin_telescoping_time m.hNt
      (fun k ↦ Q (uVal (m.tFace k)) (m.xFace i) (m.xFace (i + 1)))
      (Q u0Val (m.xFace i) (m.xFace (i + 1)))
  · have hswap : (∑ i : Fin m.Nx, ∑ n : Fin m.Nt, S i n) =
        ∑ n : Fin m.Nt, ∑ i : Fin m.Nx, S i n := Finset.sum_comm
    rw [hswap]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simpa [S, m.xFace_zero, m.xFace_Nx] using sum_fin_telescoping_space m.hNx
      (fun k ↦ Q (fun t ↦ fluxVal t (m.xFace k)) (m.tFace n) (m.tFace (n + 1)))
      (Q gE (m.tFace n) (m.tFace (n + 1))) (Q gW (m.tFace n) (m.tFace (n + 1)))
      eastUpwind westUpwind

private lemma sum_intervalIntegral_split_x (m : CartesianSpaceTimeMesh) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume m.xa m.xb) :
    ∑ i : Fin m.Nx, ∫ x in (m.xFace i)..(m.xFace (i + 1)), f x = ∫ x in m.xa..m.xb, f x := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in (m.xFace k)..(m.xFace (k + 1)), f x) m.Nx]
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := m.xFace)
    (n := m.Nx) (f := f) fun k hk ↦ hf.mono_set <| by
      rw [uIcc_of_le (m.xFace_strictMono.monotone (Nat.le_succ k)), uIcc_of_le m.hab.le]
      exact Icc_subset_Icc (m.xFace_mem_Icc (Nat.le_of_lt hk)).1 (m.xFace_mem_Icc hk).2
  simpa [m.xFace_zero, m.xFace_Nx] using hs

private lemma sum_intervalIntegral_split_t (m : CartesianSpaceTimeMesh) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 m.T) :
    ∑ n : Fin m.Nt, ∫ t in (m.tFace n)..(m.tFace (n + 1)), f t = ∫ t in (0 : ℝ)..m.T, f t := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in (m.tFace k)..(m.tFace (k + 1)), f t) m.Nt]
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := m.tFace)
    (n := m.Nt) (f := f) fun k hk ↦ hf.mono_set <| by
      rw [uIcc_of_le (m.tFace_strictMono.monotone (Nat.le_succ k)), uIcc_of_le m.hT.le]
      exact Icc_subset_Icc (m.tFace_mem_Icc (Nat.le_of_lt hk)).1 (m.tFace_mem_Icc hk).2
  simpa [m.tFace_zero, m.tFace_Nt] using hs

lemma sum_cartesianCellQuad_integral_eq_globalBalance (m : CartesianSpaceTimeMesh)
    (uVal : ℝ → ℝ → ℝ) (u0Val : ℝ → ℝ) (eastUpwind westUpwind : Bool)
    (fluxVal : ℝ → ℝ → ℝ) (gE gW : ℝ → ℝ)
    (huT : IntervalIntegrable (uVal m.T) volume m.xa m.xb)
    (hu₀ : IntervalIntegrable u0Val volume m.xa m.xb)
    (hE : IntervalIntegrable (if eastUpwind then gE else fun t ↦ fluxVal t m.xb) volume 0 m.T)
    (hW : IntervalIntegrable (if westUpwind then gW else fun t ↦ fluxVal t m.xa) volume 0 m.T) :
    ∑ c : Fin m.Nx × Fin m.Nt,
        cartesianCellQuad m (fun f a b ↦ ∫ x in a..b, f x) uVal u0Val eastUpwind westUpwind
          fluxVal gE gW c.1 c.2 =
      (∫ x in m.xa..m.xb, uVal m.T x) - (∫ x in m.xa..m.xb, u0Val x) +
        (if eastUpwind then ∫ t in (0 : ℝ)..m.T, gE t else ∫ t in (0 : ℝ)..m.T, fluxVal t m.xb) +
        (if westUpwind then ∫ t in (0 : ℝ)..m.T, gW t
         else -(∫ t in (0 : ℝ)..m.T, fluxVal t m.xa)) := by
  rw [sum_cartesianCellQuad_eq_globalQuadBalance]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_intervalIntegral_split_x m _ huT, sum_intervalIntegral_split_x m _ hu₀]
  have hsumE : (∑ n : Fin m.Nt, if eastUpwind then ∫ t in (m.tFace n)..(m.tFace (n + 1)), gE t
      else ∫ t in (m.tFace n)..(m.tFace (n + 1)), fluxVal t m.xb) =
      if eastUpwind then ∫ t in (0 : ℝ)..m.T, gE t else ∫ t in (0 : ℝ)..m.T, fluxVal t m.xb := by
    cases eastUpwind <;> simp only [Bool.false_eq_true, ↓reduceIte] at hE ⊢ <;>
      exact sum_intervalIntegral_split_t m _ hE
  have hsumW : (∑ n : Fin m.Nt, if westUpwind then ∫ t in (m.tFace n)..(m.tFace (n + 1)), gW t
      else -(∫ t in (m.tFace n)..(m.tFace (n + 1)), fluxVal t m.xa)) =
      if westUpwind then ∫ t in (0 : ℝ)..m.T, gW t
      else -(∫ t in (0 : ℝ)..m.T, fluxVal t m.xa) := by
    cases westUpwind
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_neg_distrib] at hW ⊢
      rw [sum_intervalIntegral_split_t m _ hW]
    · simp only [↓reduceIte] at hW ⊢; exact sum_intervalIntegral_split_t m _ hW
  rw [hsumE, hsumW]; ring

section CartesianMeshOps

variable (m : CartesianSpaceTimeMesh) {P : ℕ} (F : (Fin P → ℝ) → Fin P → ℝ)
  (u₀ : ℝ → Fin P → ℝ) (eastUpwind westUpwind : Bool) (gEast gWest : ℝ → Fin P → ℝ)
  (u : ℝ → ℝ → Fin P → ℝ)

/-- Exact integral conservation residual on cell `(i, n)` of a 1D `CartesianSpaceTimeMesh`. -/
def cartesianCellResidual (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P) : ℝ :=
  cartesianCellQuad m (fun f a b ↦ ∫ x in a..b, f x) (fun t x ↦ u t x p) (fun x ↦ u₀ x p)
    eastUpwind westUpwind (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p) i n

lemma cartesianCellResidual_def (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P) :
    cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u i n p =
      (∫ x in (m.xFace i)..(m.xFace (i + 1)), u (m.tFace (n + 1)) x p) -
        (if n.val = 0 then ∫ x in (m.xFace i)..(m.xFace (i + 1)), u₀ x p
         else ∫ x in (m.xFace i)..(m.xFace (i + 1)), u (m.tFace n) x p) +
        (if i.val + 1 = m.Nx ∧ eastUpwind then
          ∫ t in (m.tFace n)..(m.tFace (n + 1)), gEast t p
         else ∫ t in (m.tFace n)..(m.tFace (n + 1)), F (u t (m.xFace (i + 1))) p) +
        (if i.val = 0 ∧ westUpwind then
          ∫ t in (m.tFace n)..(m.tFace (n + 1)), gWest t p
         else -(∫ t in (m.tFace n)..(m.tFace (n + 1)), F (u t (m.xFace i)) p)) := rfl

/-- Global space-time conservation balance on `[xa, xb] × [0, T]` for component `p`. -/
def globalSpaceTimeBalance (p : Fin P) : ℝ :=
  (∫ x in m.xa..m.xb, u m.T x p) - (∫ x in m.xa..m.xb, u₀ x p) +
    (if eastUpwind then ∫ t in (0 : ℝ)..m.T, gEast t p else ∫ t in (0 : ℝ)..m.T, F (u t m.xb) p) +
    (if westUpwind then ∫ t in (0 : ℝ)..m.T, gWest t p
     else -(∫ t in (0 : ℝ)..m.T, F (u t m.xa) p))

lemma globalSpaceTimeBalance_def (p : Fin P) :
    globalSpaceTimeBalance m F u₀ eastUpwind westUpwind gEast gWest u p =
      (∫ x in m.xa..m.xb, u m.T x p) - (∫ x in m.xa..m.xb, u₀ x p) +
        (if eastUpwind then ∫ t in (0 : ℝ)..m.T, gEast t p
         else ∫ t in (0 : ℝ)..m.T, F (u t m.xb) p) +
        (if westUpwind then ∫ t in (0 : ℝ)..m.T, gWest t p
         else -(∫ t in (0 : ℝ)..m.T, F (u t m.xa) p)) := rfl

/-- **Conservation telescoping theorem**: summing `cartesianCellResidual` over all cells cancels
all interior facet integrals identically, yielding `globalSpaceTimeBalance`. -/
theorem sum_cartesianCellResidual_eq_globalBalance (p : Fin P)
    (huT : IntervalIntegrable (fun x ↦ u m.T x p) volume m.xa m.xb)
    (hu₀ : IntervalIntegrable (fun x ↦ u₀ x p) volume m.xa m.xb)
    (hE : IntervalIntegrable
      (if eastUpwind then fun t ↦ gEast t p else fun t ↦ F (u t m.xb) p) volume 0 m.T)
    (hW : IntervalIntegrable
      (if westUpwind then fun t ↦ gWest t p else fun t ↦ F (u t m.xa) p) volume 0 m.T) :
    ∑ c : Fin m.Nx × Fin m.Nt,
        cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u c.1 c.2 p =
      globalSpaceTimeBalance m F u₀ eastUpwind westUpwind gEast gWest u p := by
  unfold cartesianCellResidual globalSpaceTimeBalance
  exact sum_cartesianCellQuad_integral_eq_globalBalance m (fun t x ↦ u t x p) (fun x ↦ u₀ x p)
    eastUpwind westUpwind (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p)
    huT hu₀ hE hW

/-- Vanishing `cvPINNLoss` on a Cartesian mesh implies exact global conservation balance. -/
theorem globalBalance_eq_zero_of_cartesianCvPINNLoss_eq_zero (p : Fin P)
    (hloss : cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
      cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u c.1 c.2) = 0)
    (huT : IntervalIntegrable (fun x ↦ u m.T x p) volume m.xa m.xb)
    (hu₀ : IntervalIntegrable (fun x ↦ u₀ x p) volume m.xa m.xb)
    (hE : IntervalIntegrable
      (if eastUpwind then fun t ↦ gEast t p else fun t ↦ F (u t m.xb) p) volume 0 m.T)
    (hW : IntervalIntegrable
      (if westUpwind then fun t ↦ gWest t p else fun t ↦ F (u t m.xa) p) volume 0 m.T) :
    globalSpaceTimeBalance m F u₀ eastUpwind westUpwind gEast gWest u p = 0 := by
  rw [← sum_cartesianCellResidual_eq_globalBalance m F u₀ eastUpwind westUpwind gEast gWest u p
    huT hu₀ hE hW]
  exact Finset.sum_eq_zero fun c _ ↦ (cvPINNLoss_eq_zero_iff _).mp hloss c p

/-- Composite midpoint quadrature approximation (`M` panels) of `cartesianCellResidual`. -/
def cartesianCellResidualMidpoint (M : ℕ) (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P) : ℝ :=
  cartesianCellQuad m (fun f a b ↦ Quadrature.compositeMidpointSum f a b M)
    (fun t x ↦ u t x p) (fun x ↦ u₀ x p) eastUpwind westUpwind
    (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p) i n

lemma cartesianCellResidualMidpoint_def (M : ℕ) (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P) :
    cartesianCellResidualMidpoint m F u₀ eastUpwind westUpwind gEast gWest u M i n p =
      cartesianCellQuad m (fun f a b ↦ Quadrature.compositeMidpointSum f a b M)
        (fun t x ↦ u t x p) (fun x ↦ u₀ x p) eastUpwind westUpwind
        (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p) i n := rfl

/-- Composite trapezoidal quadrature approximation (`M` panels) of `cartesianCellResidual`
using `intervalIntegral.compositeTrapezoidal`. -/
def cartesianCellResidualTrapezoidal (M : ℕ) (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P) : ℝ :=
  cartesianCellQuad m (fun f a b ↦ intervalIntegral.compositeTrapezoidal f a b M)
    (fun t x ↦ u t x p) (fun x ↦ u₀ x p) eastUpwind westUpwind
    (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p) i n

lemma cartesianCellResidualTrapezoidal_def (M : ℕ) (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P) :
    cartesianCellResidualTrapezoidal m F u₀ eastUpwind westUpwind gEast gWest u M i n p =
      cartesianCellQuad m (fun f a b ↦ intervalIntegral.compositeTrapezoidal f a b M)
        (fun t x ↦ u t x p) (fun x ↦ u₀ x p) eastUpwind westUpwind
        (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p) i n := rfl

theorem cartesianCellResidualTrapezoidal_one (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P) :
    cartesianCellResidualTrapezoidal m F u₀ eastUpwind westUpwind gEast gWest u 1 i n p =
      cartesianCellQuad m (fun f a b ↦ intervalIntegral.trapezoidalRule f a b)
        (fun t x ↦ u t x p) (fun x ↦ u₀ x p) eastUpwind westUpwind
        (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p) i n := by
  simp [cartesianCellResidualTrapezoidal, cartesianCellQuad,
    intervalIntegral.compositeTrapezoidal_one]

/-- Interior facets telescope identically under composite midpoint quadrature for every `M`. -/
theorem sum_cartesianCellResidualMidpoint_eq_globalQuadBalance (M : ℕ) (p : Fin P) :
    ∑ c : Fin m.Nx × Fin m.Nt,
        cartesianCellResidualMidpoint m F u₀ eastUpwind westUpwind gEast gWest u M c.1 c.2 p =
      (∑ i : Fin m.Nx,
        (Quadrature.compositeMidpointSum (fun x ↦ u m.T x p) (m.xFace i) (m.xFace (i + 1)) M -
         Quadrature.compositeMidpointSum (fun x ↦ u₀ x p) (m.xFace i) (m.xFace (i + 1)) M)) +
      ∑ n : Fin m.Nt,
        ((if eastUpwind then
            Quadrature.compositeMidpointSum (fun t ↦ gEast t p) (m.tFace n) (m.tFace (n + 1)) M
          else Quadrature.compositeMidpointSum (fun t ↦ F (u t m.xb) p)
            (m.tFace n) (m.tFace (n + 1)) M) +
         (if westUpwind then
            Quadrature.compositeMidpointSum (fun t ↦ gWest t p) (m.tFace n) (m.tFace (n + 1)) M
          else -Quadrature.compositeMidpointSum (fun t ↦ F (u t m.xa) p)
            (m.tFace n) (m.tFace (n + 1)) M)) :=
  sum_cartesianCellQuad_eq_globalQuadBalance m
    (fun f a b ↦ Quadrature.compositeMidpointSum f a b M)
    (fun t x ↦ u t x p) (fun x ↦ u₀ x p) eastUpwind westUpwind
    (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p)

/-- Interior facets telescope identically under composite trapezoidal quadrature for every `M`. -/
theorem sum_cartesianCellResidualTrapezoidal_eq_globalQuadBalance (M : ℕ) (p : Fin P) :
    ∑ c : Fin m.Nx × Fin m.Nt,
        cartesianCellResidualTrapezoidal m F u₀ eastUpwind westUpwind gEast gWest u M c.1 c.2 p =
      (∑ i : Fin m.Nx,
        (intervalIntegral.compositeTrapezoidal (fun x ↦ u m.T x p)
            (m.xFace i) (m.xFace (i + 1)) M -
         intervalIntegral.compositeTrapezoidal (fun x ↦ u₀ x p)
            (m.xFace i) (m.xFace (i + 1)) M)) +
      ∑ n : Fin m.Nt,
        ((if eastUpwind then
            intervalIntegral.compositeTrapezoidal (fun t ↦ gEast t p)
              (m.tFace n) (m.tFace (n + 1)) M
          else intervalIntegral.compositeTrapezoidal (fun t ↦ F (u t m.xb) p)
            (m.tFace n) (m.tFace (n + 1)) M) +
         (if westUpwind then
            intervalIntegral.compositeTrapezoidal (fun t ↦ gWest t p)
              (m.tFace n) (m.tFace (n + 1)) M
          else -intervalIntegral.compositeTrapezoidal (fun t ↦ F (u t m.xa) p)
            (m.tFace n) (m.tFace (n + 1)) M)) :=
  sum_cartesianCellQuad_eq_globalQuadBalance m
    (fun f a b ↦ intervalIntegral.compositeTrapezoidal f a b M)
    (fun t x ↦ u t x p) (fun x ↦ u₀ x p) eastUpwind westUpwind
    (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p)

end CartesianMeshOps

private lemma abs_four_sub_le {a1 b1 a2 b2 a3 b3 a4 b4 B1 B2 B3 B4 : ℝ}
    (h1 : |a1 - b1| ≤ B1) (h2 : |a2 - b2| ≤ B2) (h3 : |a3 - b3| ≤ B3) (h4 : |a4 - b4| ≤ B4) :
    |(a1 - a2 + a3 + a4) - (b1 - b2 + b3 + b4)| ≤ B1 + B2 + B3 + B4 := by
  rw [show (a1 - a2 + a3 + a4) - (b1 - b2 + b3 + b4) =
    ((a1 - b1) - (a2 - b2) + (a3 - b3)) + (a4 - b4) by ring]
  have t1 := abs_add_le ((a1 - b1) - (a2 - b2) + (a3 - b3)) (a4 - b4)
  have t2 := abs_add_le ((a1 - b1) - (a2 - b2)) (a3 - b3)
  have t3 := abs_sub_le (a1 - b1) 0 (a2 - b2)
  simp only [sub_zero, zero_sub, abs_neg] at t3; linarith

private lemma abs_cartesianCellResidual_sub_quad_le (m : CartesianSpaceTimeMesh)
    (Q : (ℝ → ℝ) → ℝ → ℝ → ℝ) (C : ℝ)
    (hQ : ∀ {f : ℝ → ℝ} {a b K : ℝ}, a ≤ b → ContDiff ℝ 2 f →
      (∀ x ∈ Icc a b, |iteratedDeriv 2 f x| ≤ K) →
      |(∫ x in a..b, f x) - Q f a b| ≤ K * (b - a) ^ 3 / C)
    {P : ℕ} (F : (Fin P → ℝ) → Fin P → ℝ) (u₀ : ℝ → Fin P → ℝ)
    (eastUpwind westUpwind : Bool) (gEast gWest : ℝ → Fin P → ℝ)
    (u : ℝ → ℝ → Fin P → ℝ) (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P)
    {K_N K_S K_E K_W : ℝ} (hu : ContDiff ℝ 2 (fun tx : ℝ × ℝ ↦ u tx.1 tx.2))
    (hF : ContDiff ℝ 2 (fun v : Fin P → ℝ ↦ F v p)) (hu₀ : ContDiff ℝ 2 (fun x ↦ u₀ x p))
    (hgE : ContDiff ℝ 2 (fun t ↦ gEast t p)) (hgW : ContDiff ℝ 2 (fun t ↦ gWest t p))
    (hN_bd : ∀ x ∈ Icc (m.xFace i) (m.xFace (i + 1)),
      |iteratedDeriv 2 (fun y ↦ u (m.tFace (n + 1)) y p) x| ≤ K_N)
    (hS_bd : ∀ x ∈ Icc (m.xFace i) (m.xFace (i + 1)), |iteratedDeriv 2
      (if n.val = 0 then (fun y ↦ u₀ y p) else (fun y ↦ u (m.tFace n) y p)) x| ≤ K_S)
    (hE_bd : ∀ t ∈ Icc (m.tFace n) (m.tFace (n + 1)), |iteratedDeriv 2
      (if i.val + 1 = m.Nx ∧ eastUpwind then (fun τ ↦ gEast τ p)
       else (fun τ ↦ F (u τ (m.xFace (i + 1))) p)) t| ≤ K_E)
    (hW_bd : ∀ t ∈ Icc (m.tFace n) (m.tFace (n + 1)), |iteratedDeriv 2
      (if i.val = 0 ∧ westUpwind then (fun τ ↦ gWest τ p)
       else (fun τ ↦ F (u τ (m.xFace i)) p)) t| ≤ K_W) :
    |cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u i n p -
        cartesianCellQuad m Q (fun t x ↦ u t x p) (fun x ↦ u₀ x p) eastUpwind westUpwind
          (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p) i n| ≤
      ((K_N + K_S) * (m.xFace (i + 1) - m.xFace i) ^ 3 +
       (K_E + K_W) * (m.tFace (n + 1) - m.tFace n) ^ 3) / C := by
  have hx : m.xFace i ≤ m.xFace (i + 1) := (m.xFace_strictMono (Nat.lt_succ_self _)).le
  have ht : m.tFace n ≤ m.tFace (n + 1) := (m.tFace_strictMono (Nat.lt_succ_self _)).le
  have hslice : ∀ τ : ℝ, ContDiff ℝ 2 (fun x ↦ u τ x p) := fun τ ↦
    (contDiff_apply ℝ (fun _ : Fin P ↦ ℝ) p).comp (hu.comp (contDiff_const.prodMk contDiff_id))
  have hflux : ∀ ξ : ℝ, ContDiff ℝ 2 (fun t ↦ F (u t ξ) p) := fun ξ ↦
    hF.comp (hu.comp (contDiff_id.prodMk contDiff_const))
  have eN := hQ hx (hslice _) hN_bd
  have eS : |(if n.val = 0 then ∫ x in (m.xFace i)..(m.xFace (i + 1)), u₀ x p
        else ∫ x in (m.xFace i)..(m.xFace (i + 1)), u (m.tFace n) x p) -
      (if n.val = 0 then Q (fun x ↦ u₀ x p) (m.xFace i) (m.xFace (i + 1))
       else Q (fun x ↦ u (m.tFace n) x p) (m.xFace i) (m.xFace (i + 1)))| ≤
      K_S * (m.xFace (i + 1) - m.xFace i) ^ 3 / C := by
    by_cases h : n.val = 0 <;> simp only [h, ↓reduceIte] at hS_bd ⊢
    exacts [hQ hx hu₀ hS_bd, hQ hx (hslice _) hS_bd]
  have eE : |(if i.val + 1 = m.Nx ∧ eastUpwind then
          ∫ t in (m.tFace n)..(m.tFace (n + 1)), gEast t p
         else ∫ t in (m.tFace n)..(m.tFace (n + 1)), F (u t (m.xFace (i + 1))) p) -
      (if i.val + 1 = m.Nx ∧ eastUpwind then Q (fun t ↦ gEast t p) (m.tFace n) (m.tFace (n + 1))
       else Q (fun t ↦ F (u t (m.xFace (i + 1))) p) (m.tFace n) (m.tFace (n + 1)))| ≤
      K_E * (m.tFace (n + 1) - m.tFace n) ^ 3 / C := by
    by_cases h : i.val + 1 = m.Nx ∧ eastUpwind <;> simp only [h, ↓reduceIte] at hE_bd ⊢
    exacts [hQ ht hgE hE_bd, hQ ht (hflux _) hE_bd]
  have eW : |(if i.val = 0 ∧ westUpwind then ∫ t in (m.tFace n)..(m.tFace (n + 1)), gWest t p
         else -(∫ t in (m.tFace n)..(m.tFace (n + 1)), F (u t (m.xFace i)) p)) -
      (if i.val = 0 ∧ westUpwind then Q (fun t ↦ gWest t p) (m.tFace n) (m.tFace (n + 1))
       else -Q (fun t ↦ F (u t (m.xFace i)) p) (m.tFace n) (m.tFace (n + 1)))| ≤
      K_W * (m.tFace (n + 1) - m.tFace n) ^ 3 / C := by
    by_cases h : i.val = 0 ∧ westUpwind <;> simp only [h, ↓reduceIte] at hW_bd ⊢
    · exact hQ ht hgW hW_bd
    · rw [show -(∫ t in (m.tFace n)..(m.tFace (n + 1)), F (u t (m.xFace i)) p) -
          (-Q (fun t ↦ F (u t (m.xFace i)) p) (m.tFace n) (m.tFace (n + 1))) =
          -((∫ t in (m.tFace n)..(m.tFace (n + 1)), F (u t (m.xFace i)) p) -
            Q (fun t ↦ F (u t (m.xFace i)) p) (m.tFace n) (m.tFace (n + 1))) by ring, abs_neg]
      exact hQ ht (hflux _) hW_bd
  rw [cartesianCellResidual_def, cartesianCellQuad]
  exact (abs_four_sub_le eN eS eE eW).trans_eq (by ring)

private lemma contDiff_two_deriv_facts {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∀ x, HasDerivAt f (deriv f x) x) ∧ (∀ x, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x) ∧
    Continuous (iteratedDeriv 2 f) := by
  have hd1 : ∀ x, HasDerivAt f (deriv f x) x := fun x ↦
    ((hf.differentiable (by norm_num)) x).hasDerivAt
  have hf' : ContDiff ℝ 1 (deriv f) := by
    have hderiv : deriv f = fun x ↦ fderiv ℝ f x 1 := funext fun x ↦ by
      rw [(hd1 x).hasFDerivAt.fderiv]; simp
    rw [hderiv]; exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact ⟨hd1, fun x ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      ((hf'.differentiable one_ne_zero) x).hasDerivAt,
    hf.continuous_iteratedDeriv (m := 2) (by norm_num)⟩

section CartesianErrorBounds

variable (m : CartesianSpaceTimeMesh) {P : ℕ} (F : (Fin P → ℝ) → Fin P → ℝ)
  (u₀ : ℝ → Fin P → ℝ) (eastUpwind westUpwind : Bool) (gEast gWest : ℝ → Fin P → ℝ)
  (u : ℝ → ℝ → Fin P → ℝ)

/-- Explicit $O(M^{-2})$ composite midpoint quadrature error bound for a single cell residual. -/
theorem abs_cartesianCellResidual_sub_midpoint_le (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P)
    {K_N K_S K_E K_W : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hu : ContDiff ℝ 2 (fun tx : ℝ × ℝ ↦ u tx.1 tx.2))
    (hF : ContDiff ℝ 2 (fun v : Fin P → ℝ ↦ F v p)) (hu₀ : ContDiff ℝ 2 (fun x ↦ u₀ x p))
    (hgE : ContDiff ℝ 2 (fun t ↦ gEast t p)) (hgW : ContDiff ℝ 2 (fun t ↦ gWest t p))
    (hN_bd : ∀ x ∈ Icc (m.xFace i) (m.xFace (i + 1)),
      |iteratedDeriv 2 (fun y ↦ u (m.tFace (n + 1)) y p) x| ≤ K_N)
    (hS_bd : ∀ x ∈ Icc (m.xFace i) (m.xFace (i + 1)), |iteratedDeriv 2
      (if n.val = 0 then (fun y ↦ u₀ y p) else (fun y ↦ u (m.tFace n) y p)) x| ≤ K_S)
    (hE_bd : ∀ t ∈ Icc (m.tFace n) (m.tFace (n + 1)), |iteratedDeriv 2
      (if i.val + 1 = m.Nx ∧ eastUpwind then (fun τ ↦ gEast τ p)
       else (fun τ ↦ F (u τ (m.xFace (i + 1))) p)) t| ≤ K_E)
    (hW_bd : ∀ t ∈ Icc (m.tFace n) (m.tFace (n + 1)), |iteratedDeriv 2
      (if i.val = 0 ∧ westUpwind then (fun τ ↦ gWest τ p)
       else (fun τ ↦ F (u τ (m.xFace i)) p)) t| ≤ K_W) :
    |cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u i n p -
        cartesianCellResidualMidpoint m F u₀ eastUpwind westUpwind gEast gWest u M i n p| ≤
      ((K_N + K_S) * (m.xFace (i + 1) - m.xFace i) ^ 3 +
       (K_E + K_W) * (m.tFace (n + 1) - m.tFace n) ^ 3) / (24 * (M : ℝ) ^ 2) :=
  abs_cartesianCellResidual_sub_quad_le m (fun f a b ↦ Quadrature.compositeMidpointSum f a b M)
    (24 * (M : ℝ) ^ 2)
    (fun hab hf hK ↦ Quadrature.abs_integral_sub_compositeMidpointSum_le_of_contDiffOn_two
      hab hM hf.contDiffOn fun x hx ↦ hK x (Ioo_subset_Icc_self hx))
    F u₀ eastUpwind westUpwind gEast gWest u i n p hu hF hu₀ hgE hgW hN_bd hS_bd hE_bd hW_bd

/-- Explicit $O(M^{-2})$ composite trapezoidal quadrature error bound for a cell residual. -/
theorem abs_cartesianCellResidual_sub_trapezoidal_le (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P)
    {K_N K_S K_E K_W : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hu : ContDiff ℝ 2 (fun tx : ℝ × ℝ ↦ u tx.1 tx.2))
    (hF : ContDiff ℝ 2 (fun v : Fin P → ℝ ↦ F v p)) (hu₀ : ContDiff ℝ 2 (fun x ↦ u₀ x p))
    (hgE : ContDiff ℝ 2 (fun t ↦ gEast t p)) (hgW : ContDiff ℝ 2 (fun t ↦ gWest t p))
    (hN_bd : ∀ x ∈ Icc (m.xFace i) (m.xFace (i + 1)),
      |iteratedDeriv 2 (fun y ↦ u (m.tFace (n + 1)) y p) x| ≤ K_N)
    (hS_bd : ∀ x ∈ Icc (m.xFace i) (m.xFace (i + 1)), |iteratedDeriv 2
      (if n.val = 0 then (fun y ↦ u₀ y p) else (fun y ↦ u (m.tFace n) y p)) x| ≤ K_S)
    (hE_bd : ∀ t ∈ Icc (m.tFace n) (m.tFace (n + 1)), |iteratedDeriv 2
      (if i.val + 1 = m.Nx ∧ eastUpwind then (fun τ ↦ gEast τ p)
       else (fun τ ↦ F (u τ (m.xFace (i + 1))) p)) t| ≤ K_E)
    (hW_bd : ∀ t ∈ Icc (m.tFace n) (m.tFace (n + 1)), |iteratedDeriv 2
      (if i.val = 0 ∧ westUpwind then (fun τ ↦ gWest τ p)
       else (fun τ ↦ F (u τ (m.xFace i)) p)) t| ≤ K_W) :
    |cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u i n p -
        cartesianCellResidualTrapezoidal m F u₀ eastUpwind westUpwind gEast gWest u M i n p| ≤
      ((K_N + K_S) * (m.xFace (i + 1) - m.xFace i) ^ 3 +
       (K_E + K_W) * (m.tFace (n + 1) - m.tFace n) ^ 3) / (12 * (M : ℝ) ^ 2) :=
  abs_cartesianCellResidual_sub_quad_le m
    (fun f a b ↦ intervalIntegral.compositeTrapezoidal f a b M) (12 * (M : ℝ) ^ 2)
    (fun {f a b K} hab hf hK ↦ by
      obtain ⟨hd1, hd2, hc2⟩ := contDiff_two_deriv_facts hf
      exact intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hab hM
        (fun x _ ↦ hd1 x) (fun x _ ↦ hd2 x) (hc2.intervalIntegrable a b) hK)
    F u₀ eastUpwind westUpwind gEast gWest u i n p hu hF hu₀ hgE hgW hN_bd hS_bd hE_bd hW_bd

end CartesianErrorBounds

private lemma tendsto_compositeMidpointSum_of_contDiff_two {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) :
    Tendsto (fun M ↦ Quadrature.compositeMidpointSum f a b M) atTop (nhds (∫ x in a..b, f x)) := by
  have hc2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv (m := 2) (by norm_num)
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc2.abs.continuousOn
  set K := |iteratedDeriv 2 f x₀|
  have h0 : Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ 2)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun M : ℕ ↦ K * (b - a) ^ 3 / (24 * (M : ℝ) ^ 2)) atTop (nhds 0) := by
    have hm := h0.const_mul (K * (b - a) ^ 3 / 24); rw [mul_zero] at hm
    exact hm.congr fun M ↦ by ring
  rw [Metric.tendsto_atTop] at hinv ⊢; intro ε hε; obtain ⟨N, hN⟩ := hinv ε hε
  refine ⟨max N 1, fun M hM ↦ ?_⟩
  have hle := Quadrature.abs_integral_sub_compositeMidpointSum_le_of_contDiffOn_two hab
    ((le_max_right N 1).trans hM) hf.contDiffOn fun x hx ↦ hx₀ (Ioo_subset_Icc_self hx)
  have hN_M := hN M ((le_max_left N 1).trans hM)
  rw [Real.dist_eq, sub_zero] at hN_M; rw [Real.dist_eq, abs_sub_comm]
  exact hle.trans_lt (lt_of_le_of_lt (le_abs_self _) hN_M)

private lemma tendsto_compositeTrapezoidal_of_contDiff_two {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) :
    Tendsto (fun M ↦ intervalIntegral.compositeTrapezoidal f a b M) atTop
      (nhds (∫ x in a..b, f x)) := by
  obtain ⟨hd1, hd2, hc2⟩ := contDiff_two_deriv_facts hf
  exact intervalIntegral.tendsto_compositeTrapezoidal hab (fun x _ ↦ hd1 x) (fun x _ ↦ hd2 x)
    hc2.continuousOn

private lemma tendsto_cartesianCellQuad (m : CartesianSpaceTimeMesh)
    (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hQ : ∀ {f : ℝ → ℝ} {a b : ℝ}, a ≤ b → ContDiff ℝ 2 f →
      Tendsto (fun M ↦ Q M f a b) atTop (nhds (∫ x in a..b, f x)))
    {P : ℕ} (F : (Fin P → ℝ) → Fin P → ℝ) (u₀ : ℝ → Fin P → ℝ)
    (eastUpwind westUpwind : Bool) (gEast gWest : ℝ → Fin P → ℝ)
    (u : ℝ → ℝ → Fin P → ℝ) (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P)
    (hu : ContDiff ℝ 2 (fun tx : ℝ × ℝ ↦ u tx.1 tx.2))
    (hF : ContDiff ℝ 2 (fun v : Fin P → ℝ ↦ F v p)) (hu₀ : ContDiff ℝ 2 (fun x ↦ u₀ x p))
    (hgE : ContDiff ℝ 2 (fun t ↦ gEast t p)) (hgW : ContDiff ℝ 2 (fun t ↦ gWest t p)) :
    Tendsto (fun M ↦ cartesianCellQuad m (Q M) (fun t x ↦ u t x p) (fun x ↦ u₀ x p)
        eastUpwind westUpwind (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p) (fun t ↦ gWest t p)
        i n)
      atTop (nhds (cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u i n p)) := by
  have hx : m.xFace i ≤ m.xFace (i + 1) := (m.xFace_strictMono (Nat.lt_succ_self _)).le
  have ht : m.tFace n ≤ m.tFace (n + 1) := (m.tFace_strictMono (Nat.lt_succ_self _)).le
  have hslice : ∀ τ : ℝ, ContDiff ℝ 2 (fun x ↦ u τ x p) := fun τ ↦
    (contDiff_apply ℝ (fun _ : Fin P ↦ ℝ) p).comp (hu.comp (contDiff_const.prodMk contDiff_id))
  have hflux : ∀ ξ : ℝ, ContDiff ℝ 2 (fun t ↦ F (u t ξ) p) := fun ξ ↦
    hF.comp (hu.comp (contDiff_id.prodMk contDiff_const))
  have hN := hQ hx (hslice (m.tFace (n + 1)))
  have hS : Tendsto (fun M ↦ if n.val = 0 then Q M (fun x ↦ u₀ x p) (m.xFace i) (m.xFace (i + 1))
      else Q M (fun x ↦ u (m.tFace n) x p) (m.xFace i) (m.xFace (i + 1))) atTop
      (nhds (if n.val = 0 then ∫ x in (m.xFace i)..(m.xFace (i + 1)), u₀ x p
      else ∫ x in (m.xFace i)..(m.xFace (i + 1)), u (m.tFace n) x p)) := by
    split_ifs; exacts [hQ hx hu₀, hQ hx (hslice (m.tFace n))]
  have hE : Tendsto (fun M ↦ if i.val + 1 = m.Nx ∧ eastUpwind then
        Q M (fun t ↦ gEast t p) (m.tFace n) (m.tFace (n + 1))
      else Q M (fun t ↦ F (u t (m.xFace (i + 1))) p) (m.tFace n) (m.tFace (n + 1))) atTop
      (nhds (if i.val + 1 = m.Nx ∧ eastUpwind then
        ∫ t in (m.tFace n)..(m.tFace (n + 1)), gEast t p
      else ∫ t in (m.tFace n)..(m.tFace (n + 1)), F (u t (m.xFace (i + 1))) p)) := by
    split_ifs; exacts [hQ ht hgE, hQ ht (hflux (m.xFace (i + 1)))]
  have hW : Tendsto (fun M ↦ if i.val = 0 ∧ westUpwind then
        Q M (fun t ↦ gWest t p) (m.tFace n) (m.tFace (n + 1))
      else -Q M (fun t ↦ F (u t (m.xFace i)) p) (m.tFace n) (m.tFace (n + 1))) atTop
      (nhds (if i.val = 0 ∧ westUpwind then
        ∫ t in (m.tFace n)..(m.tFace (n + 1)), gWest t p
      else -(∫ t in (m.tFace n)..(m.tFace (n + 1)), F (u t (m.xFace i)) p))) := by
    split_ifs; exacts [hQ ht hgW, (hQ ht (hflux (m.xFace i))).neg]
  exact ((hN.sub hS).add hE).add hW

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {L : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (fun M ↦ f M i) atTop (nhds (L i))) :
    Tendsto (fun M ↦ ∑ i ∈ s, f M i) atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_cartesianCvPINNLoss_quad (m : CartesianSpaceTimeMesh)
    (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hQ : ∀ {f : ℝ → ℝ} {a b : ℝ}, a ≤ b → ContDiff ℝ 2 f →
      Tendsto (fun M ↦ Q M f a b) atTop (nhds (∫ x in a..b, f x)))
    {P : ℕ} (F : (Fin P → ℝ) → Fin P → ℝ) (u₀ : ℝ → Fin P → ℝ)
    (eastUpwind westUpwind : Bool) (gEast gWest : ℝ → Fin P → ℝ)
    (u : ℝ → ℝ → Fin P → ℝ) (hu : ContDiff ℝ 2 (fun tx : ℝ × ℝ ↦ u tx.1 tx.2))
    (hF : ContDiff ℝ 2 F) (hu₀ : ContDiff ℝ 2 u₀)
    (hgE : ContDiff ℝ 2 gEast) (hgW : ContDiff ℝ 2 gWest) :
    Tendsto (fun M ↦ cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦ fun p ↦
        cartesianCellQuad m (Q M) (fun t x ↦ u t x p) (fun x ↦ u₀ x p)
          eastUpwind westUpwind (fun t x ↦ F (u t x) p) (fun t ↦ gEast t p)
          (fun t ↦ gWest t p) c.1 c.2))
      atTop (nhds (cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u c.1 c.2))) :=
  tendsto_sum_finset Finset.univ fun c _ ↦ tendsto_sum_finset Finset.univ fun p _ ↦
    (tendsto_cartesianCellQuad m Q hQ F u₀ eastUpwind westUpwind gEast gWest u c.1 c.2 p
      hu ((contDiff_apply ℝ (fun _ : Fin P ↦ ℝ) p).comp hF)
      ((contDiff_apply ℝ (fun _ : Fin P ↦ ℝ) p).comp hu₀)
      ((contDiff_apply ℝ (fun _ : Fin P ↦ ℝ) p).comp hgE)
      ((contDiff_apply ℝ (fun _ : Fin P ↦ ℝ) p).comp hgW)).pow 2

section CartesianConvergence

variable (m : CartesianSpaceTimeMesh) {P : ℕ} (F : (Fin P → ℝ) → Fin P → ℝ)
  (u₀ : ℝ → Fin P → ℝ) (eastUpwind westUpwind : Bool) (gEast gWest : ℝ → Fin P → ℝ)

/-- Convergence of `cartesianCellResidualMidpoint` to `cartesianCellResidual` as `M → ∞`. -/
theorem tendsto_cartesianCellResidualMidpoint (u : ℝ → ℝ → Fin P → ℝ)
    (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P)
    (hu : ContDiff ℝ 2 (fun tx : ℝ × ℝ ↦ u tx.1 tx.2))
    (hF : ContDiff ℝ 2 (fun v : Fin P → ℝ ↦ F v p)) (hu₀ : ContDiff ℝ 2 (fun x ↦ u₀ x p))
    (hgE : ContDiff ℝ 2 (fun t ↦ gEast t p)) (hgW : ContDiff ℝ 2 (fun t ↦ gWest t p)) :
    Tendsto
      (fun M ↦ cartesianCellResidualMidpoint m F u₀ eastUpwind westUpwind gEast gWest u M i n p)
      atTop (nhds (cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u i n p)) :=
  tendsto_cartesianCellQuad m (fun M f a b ↦ Quadrature.compositeMidpointSum f a b M)
    tendsto_compositeMidpointSum_of_contDiff_two F u₀ eastUpwind westUpwind gEast gWest u i n p
    hu hF hu₀ hgE hgW

/-- Convergence of `cartesianCellResidualTrapezoidal` to `cartesianCellResidual` as `M → ∞`. -/
theorem tendsto_cartesianCellResidualTrapezoidal (u : ℝ → ℝ → Fin P → ℝ)
    (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P)
    (hu : ContDiff ℝ 2 (fun tx : ℝ × ℝ ↦ u tx.1 tx.2))
    (hF : ContDiff ℝ 2 (fun v : Fin P → ℝ ↦ F v p)) (hu₀ : ContDiff ℝ 2 (fun x ↦ u₀ x p))
    (hgE : ContDiff ℝ 2 (fun t ↦ gEast t p)) (hgW : ContDiff ℝ 2 (fun t ↦ gWest t p)) :
    Tendsto (fun M ↦
        cartesianCellResidualTrapezoidal m F u₀ eastUpwind westUpwind gEast gWest u M i n p)
      atTop (nhds (cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u i n p)) :=
  tendsto_cartesianCellQuad m (fun M f a b ↦ intervalIntegral.compositeTrapezoidal f a b M)
    tendsto_compositeTrapezoidal_of_contDiff_two F u₀ eastUpwind westUpwind gEast gWest u i n p
    hu hF hu₀ hgE hgW

/-- Convergence of the composite midpoint `cvPINNLoss` to exact `cvPINNLoss` as `M → ∞`. -/
theorem tendsto_cartesianCvPINNLoss_midpoint (u : ℝ → ℝ → Fin P → ℝ)
    (hu : ContDiff ℝ 2 (fun tx : ℝ × ℝ ↦ u tx.1 tx.2)) (hF : ContDiff ℝ 2 F)
    (hu₀ : ContDiff ℝ 2 u₀) (hgE : ContDiff ℝ 2 gEast) (hgW : ContDiff ℝ 2 gWest) :
    Tendsto (fun M ↦ cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidualMidpoint m F u₀ eastUpwind westUpwind gEast gWest u M c.1 c.2))
      atTop (nhds (cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u c.1 c.2))) :=
  tendsto_cartesianCvPINNLoss_quad m (fun M f a b ↦ Quadrature.compositeMidpointSum f a b M)
    tendsto_compositeMidpointSum_of_contDiff_two F u₀ eastUpwind westUpwind gEast gWest u
    hu hF hu₀ hgE hgW

/-- Convergence of the composite trapezoidal `cvPINNLoss` to exact `cvPINNLoss` as `M → ∞`. -/
theorem tendsto_cartesianCvPINNLoss_trapezoidal (u : ℝ → ℝ → Fin P → ℝ)
    (hu : ContDiff ℝ 2 (fun tx : ℝ × ℝ ↦ u tx.1 tx.2)) (hF : ContDiff ℝ 2 F)
    (hu₀ : ContDiff ℝ 2 u₀) (hgE : ContDiff ℝ 2 gEast) (hgW : ContDiff ℝ 2 gWest) :
    Tendsto (fun M ↦ cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidualTrapezoidal m F u₀ eastUpwind westUpwind gEast gWest u M c.1 c.2))
      atTop (nhds (cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u c.1 c.2))) :=
  tendsto_cartesianCvPINNLoss_quad m (fun M f a b ↦ intervalIntegral.compositeTrapezoidal f a b M)
    tendsto_compositeTrapezoidal_of_contDiff_two F u₀ eastUpwind westUpwind gEast gWest u
    hu hF hu₀ hgE hgW

private lemma contDiff_ann_oneD {P : ℕ} (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hin : Φ.inDim = 2) (hout : Φ.outDim = P) :
    ContDiff ℝ 2 (fun tx : ℝ × ℝ ↦
      annSpaceTimeField Φ a (d := 1) hin hout (tx.1, fun _ ↦ tx.2)) :=
  (contDiff_annSpaceTimeField Φ ha hin hout).comp
    (contDiff_fst.prodMk (contDiff_pi.mpr fun _ ↦ contDiff_snd))

/-- Midpoint quadrature convergence of `cvPINNLoss` for `C²`-activated `ANN` realizations. -/
theorem tendsto_cartesianCvPINNLoss_midpoint_ann (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hin : Φ.inDim = 2) (hout : Φ.outDim = P)
    (hF : ContDiff ℝ 2 F) (hu₀ : ContDiff ℝ 2 u₀) (hgE : ContDiff ℝ 2 gEast)
    (hgW : ContDiff ℝ 2 gWest) :
    Tendsto (fun M ↦ cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidualMidpoint m F u₀ eastUpwind westUpwind gEast gWest
          (fun t x ↦ annSpaceTimeField Φ a (d := 1) hin hout (t, fun _ ↦ x)) M c.1 c.2))
      atTop (nhds (cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest
          (fun t x ↦ annSpaceTimeField Φ a (d := 1) hin hout (t, fun _ ↦ x)) c.1 c.2))) :=
  tendsto_cartesianCvPINNLoss_midpoint m F u₀ eastUpwind westUpwind gEast gWest _
    (contDiff_ann_oneD Φ ha hin hout) hF hu₀ hgE hgW

/-- Trapezoidal quadrature convergence of `cvPINNLoss` for `C²`-activated `ANN` realizations. -/
theorem tendsto_cartesianCvPINNLoss_trapezoidal_ann (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hin : Φ.inDim = 2) (hout : Φ.outDim = P)
    (hF : ContDiff ℝ 2 F) (hu₀ : ContDiff ℝ 2 u₀) (hgE : ContDiff ℝ 2 gEast)
    (hgW : ContDiff ℝ 2 gWest) :
    Tendsto (fun M ↦ cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidualTrapezoidal m F u₀ eastUpwind westUpwind gEast gWest
          (fun t x ↦ annSpaceTimeField Φ a (d := 1) hin hout (t, fun _ ↦ x)) M c.1 c.2))
      atTop (nhds (cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest
          (fun t x ↦ annSpaceTimeField Φ a (d := 1) hin hout (t, fun _ ↦ x)) c.1 c.2))) :=
  tendsto_cartesianCvPINNLoss_trapezoidal m F u₀ eastUpwind westUpwind gEast gWest _
    (contDiff_ann_oneD Φ ha hin hout) hF hu₀ hgE hgW

end CartesianConvergence

end ControlVolumePINN

end Papers.arxiv_2012_05343
