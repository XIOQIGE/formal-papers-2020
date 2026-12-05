module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: April Sagan, John E. Mitchell, "Low-Rank
   Factorization for Rank Minimization with Nonconvex Regularizers", arXiv:2006.07702,
   https://arxiv.org/abs/2006.07702. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BurerMonteiro.FactorizedSDP
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Problem Formulations and Core Definitions for Rank Minimization with Nonconvex Regularizers

Shared definitions, regularizer assumptions, spectral functionals, KKT optimality conditions,
and low-rank Burer--Monteiro objectives for `arXiv:2006.07702` (*Low-Rank Factorization for Rank
Minimization with Nonconvex Regularizers* by April Sagan and John E. Mitchell).

## Main declarations

* `Papers.arxiv_2006_07702.entryProj`, `Papers.arxiv_2006_07702.noisyCompletionLoss`,
  `Papers.arxiv_2006_07702.quadLoss`: matrix-completion sampling projection $P_\Omega$ and
  quadratic measurement penalties.
* `Papers.arxiv_2006_07702.concaveSubdiffIci`, `Papers.arxiv_2006_07702.IsConcaveRegularizer`,
  `Papers.arxiv_2006_07702.IsStrictConcaveRegularizer`,
  `Papers.arxiv_2006_07702.IsDiffConcaveRegularizer`: concave superdifferentials and
  Assumptions 1--3 (`\label{As:concave}`, `\label{As:strict}`, `\label{As:differentiable}`).
* `Papers.arxiv_2006_07702.regKappa`, `Papers.arxiv_2006_07702.regBeta`,
  `Papers.arxiv_2006_07702.regSubdiff`, `Papers.arxiv_2006_07702.regInvSlopeDom`,
  `Papers.arxiv_2006_07702.regInvSlopeBarDom`, `Papers.arxiv_2006_07702.regInvSlope`,
  `Papers.arxiv_2006_07702.dualPenaltyScalar`, `Papers.arxiv_2006_07702.convexSubdiffOn`:
  dual slope thresholds $\kappa$ and $\beta$, inverse-slope map $q(t)$, integral dual penalty
  $g(w) = \int_w^\kappa q(t)\,dt$, and domain-restricted convex subdifferential $\partial g(w)$.
* `Papers.arxiv_2006_07702.spectralSum`, `Papers.arxiv_2006_07702.IsBoxPSD`,
  `Papers.arxiv_2006_07702.HasEigenvaluesIn`, `Papers.arxiv_2006_07702.IsPSDComplement`,
  `Papers.arxiv_2006_07702.spectralSuperdiff`, `Papers.arxiv_2006_07702.spectralConvexSubdiff`:
  matrix spectral functionals $\sum_i f(\lambda_i(X))$, Loewner box constraint
  $0 \preceq W \preceq \kappa I$, PSD complementarity $0 \preceq A \perp B \succeq 0$, and
  spectral subdifferentials $\partial \rho(X)$ and $\partial G(W)$.
* `Papers.arxiv_2006_07702.genRelaxObj`, `Papers.arxiv_2006_07702.biconvexSDPObj`,
  `Papers.arxiv_2006_07702.IsGenRelaxKKT`, `Papers.arxiv_2006_07702.IsBiconvexSDPKKT`,
  `Papers.arxiv_2006_07702.bmFullObj`, `Papers.arxiv_2006_07702.bmReducedObj`,
  `Papers.arxiv_2006_07702.blockPSDMatrix`, `Papers.arxiv_2006_07702.stackedFactor`,
  `Papers.arxiv_2006_07702.rectFactorObj`, `Papers.arxiv_2006_07702.rectNoiseObj`:
  objectives and KKT predicates for the general relaxation, biconvex SDP, full/reduced
  Burer--Monteiro factorizations, and nonsymmetric block/rectangular formulations.

## Source correspondence

* Section 1 (`manuscript.tex:93-159`): `entryProj`, `noisyCompletionLoss`, `genRelaxObj`.
* Assumptions 1--3 (`manuscript.tex:160-180`, `\label{As:concave}`, `\label{As:strict}`,
  `\label{As:differentiable}`): `IsConcaveRegularizer`, `IsStrictConcaveRegularizer`,
  `IsDiffConcaveRegularizer`.
* Section 2 (`manuscript.tex:293-367`, `\label{eqn:generalizedRelaxation}`,
  `\label{eqn:linearizedinX}`, `\label{eqn:SDPCC}`, `\label{eqn:SDPCC_penalty}`):
  `regInvSlope`, `dualPenaltyScalar`, `biconvexSDPObj`, `IsGenRelaxKKT`, `IsBiconvexSDPKKT`,
  `sdpccObj`, `sdpccPenaltyObj`.
* Section 2.1--2.2 (`manuscript.tex:752-862`, `\label{eqn:BM_Wn}`, `\label{eqn:BM_Wr}`,
  `\label{eqn:genAltMin}`): `bmFullObj`, `bmReducedObj`, `blockPSDMatrix`, `stackedFactor`,
  `rectFactorObj`.
* Section 3 (`manuscript.tex:936-952`, `\label{eqn:rectnoise}`): `quadLoss`, `rectNoiseObj`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details and counterexamples; in particular,
Assumption 1(iv) requires nonemptiness of the half-line superdifferential at `0` (equivalently,
right-continuity of `ρ` at `0` together with finite right-hand slope `κ`), formalized directly in
`IsConcaveRegularizer`.
-/

public section

namespace Papers.arxiv_2006_07702

open Matrix MeasureTheory Optimization Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 1: Matrix Completion Projection and Measurement Losses -/

/-- Entrywise sampling projection $P_\Omega : \mathbb{R}^{m \times n} \to \mathbb{R}^{m \times n}$
preserving entries in $\Omega$ and zeroing entries outside $\Omega$ (`manuscript.tex:105-109`). -/
noncomputable def entryProj {m n : Type*} (Ω : Set (m × n)) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ Ω.indicator (fun p ↦ X p.1 p.2) (i, j)

/-- Definitional unfolding of `entryProj`. -/
theorem entryProj_def {m n : Type*} (Ω : Set (m × n)) (X : Matrix m n ℝ) :
    entryProj Ω X = Matrix.of fun i j ↦ Ω.indicator (fun p ↦ X p.1 p.2) (i, j) := by
  rfl

@[simp]
lemma entryProj_apply_of_mem {m n : Type*} {Ω : Set (m × n)} (X : Matrix m n ℝ) {i : m} {j : n}
    (h : (i, j) ∈ Ω) : entryProj Ω X i j = X i j := by
  simp [entryProj, Set.indicator_of_mem h]

@[simp]
lemma entryProj_apply_of_not_mem {m n : Type*} {Ω : Set (m × n)} (X : Matrix m n ℝ) {i : m}
    {j : n} (h : (i, j) ∉ Ω) : entryProj Ω X i j = 0 := by
  simp [entryProj, Set.indicator_of_notMem h]

@[simp]
lemma entryProj_zero {m n : Type*} (Ω : Set (m × n)) :
    entryProj Ω (0 : Matrix m n ℝ) = 0 := by
  ext i j
  by_cases h : (i, j) ∈ Ω <;> simp [h]

/-- Additivity of the matrix-completion sampling projection $P_\Omega$. -/
theorem entryProj_add {m n : Type*} (Ω : Set (m × n)) (X Y : Matrix m n ℝ) :
    entryProj Ω (X + Y) = entryProj Ω X + entryProj Ω Y := by
  classical
  ext i j
  by_cases h : (i, j) ∈ Ω <;> simp [h]

/-- Subtraction preservation of the matrix-completion sampling projection $P_\Omega$. -/
theorem entryProj_sub {m n : Type*} (Ω : Set (m × n)) (X Y : Matrix m n ℝ) :
    entryProj Ω (X - Y) = entryProj Ω X - entryProj Ω Y := by
  classical
  ext i j
  by_cases h : (i, j) ∈ Ω <;> simp [h]

/-- Scalar-multiplication homogeneity of the sampling projection $P_\Omega$. -/
theorem entryProj_smul {m n : Type*} (Ω : Set (m × n)) (c : ℝ) (X : Matrix m n ℝ) :
    entryProj Ω (c • X) = c • entryProj Ω X := by
  classical
  ext i j
  by_cases h : (i, j) ∈ Ω <;> simp [h]

@[simp]
lemma entryProj_idem {m n : Type*} (Ω : Set (m × n)) (X : Matrix m n ℝ) :
    entryProj Ω (entryProj Ω X) = entryProj Ω X := by
  classical
  ext i j
  by_cases h : (i, j) ∈ Ω <;> simp [h]

/-- Linear map packaging of the sampling projection $P_\Omega$. -/
noncomputable def entryProjLM {m n : Type*} (Ω : Set (m × n)) :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ where
  toFun := entryProj Ω
  map_add' := entryProj_add Ω
  map_smul' := entryProj_smul Ω

@[simp]
lemma entryProjLM_apply {m n : Type*} (Ω : Set (m × n)) (X : Matrix m n ℝ) :
    entryProjLM Ω X = entryProj Ω X := by
  rfl

/-- Frobenius quadratic matrix-completion penalty $\frac{\beta}{2} \|P_\Omega(X - M)\|_F^2$
(`manuscript.tex:110`). -/
noncomputable def noisyCompletionLoss {m n : Type*} [Fintype m] [Fintype n] (β : ℝ)
    (Ω : Set (m × n)) (M X : Matrix m n ℝ) : ℝ :=
  (β / 2) * ‖entryProj Ω (X - M)‖ ^ 2

/-- Definitional unfolding of `noisyCompletionLoss`. -/
theorem noisyCompletionLoss_def {m n : Type*} [Fintype m] [Fintype n] (β : ℝ) (Ω : Set (m × n))
    (M X : Matrix m n ℝ) :
    noisyCompletionLoss β Ω M X = (β / 2) * ‖entryProj Ω (X - M)‖ ^ 2 := by
  rfl

/-- General quadratic measurement loss $\phi(X) = \frac{\beta}{2} \|\mathcal{A}(X) - b\|^2$
(`manuscript.tex:936`). -/
noncomputable def quadLoss {X_type E : Type*} [SeminormedAddCommGroup E] (A : X_type → E) (b : E)
    (β : ℝ) (X : X_type) : ℝ :=
  (β / 2) * ‖A X - b‖ ^ 2

/-- Definitional unfolding of `quadLoss`. -/
theorem quadLoss_def {X_type E : Type*} [SeminormedAddCommGroup E] (A : X_type → E) (b : E)
    (β : ℝ) (X : X_type) : quadLoss A b β X = (β / 2) * ‖A X - b‖ ^ 2 := by
  rfl

/-! ### Section 1.1 & Section 2: Concave Regularizers and Scalar Dual Functions -/

/-- Concave superdifferential $\partial \rho(x)$ of a regularizer $\rho$ on $[0, \infty)$:
slopes $w \in \mathbb{R}$ satisfying $\rho(y) \le \rho(x) + w (y - x)$ for all $y \ge 0$
(`manuscript.tex:166-168, 353`). -/
def concaveSubdiffIci (ρ : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {w : ℝ | 0 ≤ x ∧ ∀ y : ℝ, 0 ≤ y → ρ y ≤ ρ x + w * (y - x)}

/-- Definitional unfolding of `concaveSubdiffIci`. -/
theorem concaveSubdiffIci_def (ρ : ℝ → ℝ) (x : ℝ) :
    concaveSubdiffIci ρ x = {w : ℝ | 0 ≤ x ∧ ∀ y : ℝ, 0 ≤ y → ρ y ≤ ρ x + w * (y - x)} := by
  rfl

@[simp]
lemma mem_concaveSubdiffIci_iff {ρ : ℝ → ℝ} {x w : ℝ} :
    w ∈ concaveSubdiffIci ρ x ↔ 0 ≤ x ∧ ∀ y : ℝ, 0 ≤ y → ρ y ≤ ρ x + w * (y - x) := by
  rfl

/-- Standing Assumption 1 (`\label{As:concave}`, `manuscript.tex:160-170`): $\rho$ maps
$[0, \infty)$ into $[0, \infty)$, is concave and monotonically increasing on $[0, \infty)$,
satisfies $\rho(0) = 0$, and admits a finite supergradient at $0$ (hence at every $x \ge 0$). -/
def IsConcaveRegularizer (ρ : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x) ∧
    ConcaveOn ℝ (Ici 0) ρ ∧
    MonotoneOn ρ (Ici 0) ∧
    ρ 0 = 0 ∧
    (concaveSubdiffIci ρ 0).Nonempty

/-- Definitional unfolding of `IsConcaveRegularizer`. -/
theorem isConcaveRegularizer_def (ρ : ℝ → ℝ) :
    IsConcaveRegularizer ρ =
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x) ∧
        ConcaveOn ℝ (Ici 0) ρ ∧
        MonotoneOn ρ (Ici 0) ∧
        ρ 0 = 0 ∧
        (concaveSubdiffIci ρ 0).Nonempty) := by
  rfl

@[simp]
lemma isConcaveRegularizer_iff {ρ : ℝ → ℝ} :
    IsConcaveRegularizer ρ ↔
      (∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x) ∧
        ConcaveOn ℝ (Ici 0) ρ ∧
        MonotoneOn ρ (Ici 0) ∧
        ρ 0 = 0 ∧
        (concaveSubdiffIci ρ 0).Nonempty := by
  rfl

/-- Assumption 2 (`\label{As:strict}`, `manuscript.tex:172-175`): strict concavity of $\rho$ on
$[0, \infty)$. -/
def IsStrictConcaveRegularizer (ρ : ℝ → ℝ) : Prop :=
  StrictConcaveOn ℝ (Ici 0) ρ

/-- Definitional unfolding of `IsStrictConcaveRegularizer`. -/
theorem isStrictConcaveRegularizer_def (ρ : ℝ → ℝ) :
    IsStrictConcaveRegularizer ρ = StrictConcaveOn ℝ (Ici 0) ρ := by
  rfl

@[simp]
lemma isStrictConcaveRegularizer_iff {ρ : ℝ → ℝ} :
    IsStrictConcaveRegularizer ρ ↔ StrictConcaveOn ℝ (Ici 0) ρ := by
  rfl

/-- Assumption 3 (`\label{As:differentiable}`, `manuscript.tex:177-180`): differentiability of
$\rho$ on $[0, \infty)$. -/
def IsDiffConcaveRegularizer (ρ : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ ρ (Ici 0)

/-- Definitional unfolding of `IsDiffConcaveRegularizer`. -/
theorem isDiffConcaveRegularizer_def (ρ : ℝ → ℝ) :
    IsDiffConcaveRegularizer ρ = DifferentiableOn ℝ ρ (Ici 0) := by
  rfl

@[simp]
lemma isDiffConcaveRegularizer_iff {ρ : ℝ → ℝ} :
    IsDiffConcaveRegularizer ρ ↔ DifferentiableOn ℝ ρ (Ici 0) := by
  rfl

/-- Right-hand slope threshold $\kappa = \inf \partial_{[0,\infty)} \rho(0) =
\lim_{x \to 0^+} \sup \partial \rho(x)$ (`manuscript.tex:167, 307`). -/
noncomputable def regKappa (ρ : ℝ → ℝ) : ℝ :=
  sInf (concaveSubdiffIci ρ 0)

/-- Definitional unfolding of `regKappa`. -/
theorem regKappa_def (ρ : ℝ → ℝ) : regKappa ρ = sInf (concaveSubdiffIci ρ 0) := by
  rfl

/-- Domain $J = \{t \in \mathbb{R} : \exists x \ge 0,\; t \in \partial \rho(x)\}$ of the inverse
slope function $q(t)$ (`manuscript.tex:358`). -/
def regInvSlopeDom (ρ : ℝ → ℝ) : Set ℝ :=
  {t : ℝ | ∃ x : ℝ, 0 ≤ x ∧ t ∈ concaveSubdiffIci ρ x}

/-- Definitional unfolding of `regInvSlopeDom`. -/
theorem regInvSlopeDom_def (ρ : ℝ → ℝ) :
    regInvSlopeDom ρ = {t : ℝ | ∃ x : ℝ, 0 ≤ x ∧ t ∈ concaveSubdiffIci ρ x} := by
  rfl

@[simp]
lemma mem_regInvSlopeDom_iff {ρ : ℝ → ℝ} {t : ℝ} :
    t ∈ regInvSlopeDom ρ ↔ ∃ x : ℝ, 0 ≤ x ∧ t ∈ concaveSubdiffIci ρ x := by
  rfl

/-- Truncated dual domain $\bar{J} = \{w \in J : w \le \kappa\}$ (`manuscript.tex:359`). -/
def regInvSlopeBarDom (ρ : ℝ → ℝ) : Set ℝ :=
  {w : ℝ | w ∈ regInvSlopeDom ρ ∧ w ≤ regKappa ρ}

/-- Definitional unfolding of `regInvSlopeBarDom`. -/
theorem regInvSlopeBarDom_def (ρ : ℝ → ℝ) :
    regInvSlopeBarDom ρ = {w : ℝ | w ∈ regInvSlopeDom ρ ∧ w ≤ regKappa ρ} := by
  rfl

@[simp]
lemma mem_regInvSlopeBarDom_iff {ρ : ℝ → ℝ} {w : ℝ} :
    w ∈ regInvSlopeBarDom ρ ↔ w ∈ regInvSlopeDom ρ ∧ w ≤ regKappa ρ := by
  rfl

/-- Asymptotic slope lower bound $\beta = \inf J$ (`manuscript.tex:356-357`). -/
noncomputable def regBeta (ρ : ℝ → ℝ) : ℝ :=
  sInf (regInvSlopeDom ρ)

/-- Definitional unfolding of `regBeta`. -/
theorem regBeta_def (ρ : ℝ → ℝ) : regBeta ρ = sInf (regInvSlopeDom ρ) := by
  rfl

/-- Canonical bounded superdifferential $\{w \in \partial_{[0,\infty)} \rho(x) : w \le \kappa\}$
matching the global concave superdifferential of the slope-$\kappa$ extension of $\rho$ to
$\mathbb{R}$, so that $\partial \rho(0) = \{\kappa\}$ (`manuscript.tex:304, 307, 676`). -/
def regSubdiff (ρ : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {w : ℝ | w ∈ concaveSubdiffIci ρ x ∧ w ≤ regKappa ρ}

/-- Definitional unfolding of `regSubdiff`. -/
theorem regSubdiff_def (ρ : ℝ → ℝ) (x : ℝ) :
    regSubdiff ρ x = {w : ℝ | w ∈ concaveSubdiffIci ρ x ∧ w ≤ regKappa ρ} := by
  rfl

@[simp]
lemma mem_regSubdiff_iff {ρ : ℝ → ℝ} {x w : ℝ} :
    w ∈ regSubdiff ρ x ↔ w ∈ concaveSubdiffIci ρ x ∧ w ≤ regKappa ρ := by
  rfl

/-- Generalized inverse derivative $q(t) = \inf \{x \in [0, \infty) : t \in \partial \rho(x)\}$
(`manuscript.tex:353`). -/
noncomputable def regInvSlope (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ t ∈ concaveSubdiffIci ρ x}

/-- Definitional unfolding of `regInvSlope`. -/
theorem regInvSlope_def (ρ : ℝ → ℝ) (t : ℝ) :
    regInvSlope ρ t = sInf {x : ℝ | 0 ≤ x ∧ t ∈ concaveSubdiffIci ρ x} := by
  rfl

/-- Scalar dual convex penalty $g(w) = \int_w^\kappa q(t)\,dt$ (`manuscript.tex:366`). -/
noncomputable def dualPenaltyScalar (ρ : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ t in w..(regKappa ρ), regInvSlope ρ t

/-- Definitional unfolding of `dualPenaltyScalar`. -/
theorem dualPenaltyScalar_def (ρ : ℝ → ℝ) (w : ℝ) :
    dualPenaltyScalar ρ w = ∫ t in w..(regKappa ρ), regInvSlope ρ t := by
  rfl

/-- Convex subdifferential $\partial_S g(w)$ of $g$ restricted to its domain
$S \subseteq \mathbb{R}$ (`manuscript.tex:532-533`). -/
def convexSubdiffOn (S : Set ℝ) (g : ℝ → ℝ) (w : ℝ) : Set ℝ :=
  {ξ : ℝ | w ∈ S ∧ ∀ u ∈ S, g w + ξ * (u - w) ≤ g u}

/-- Definitional unfolding of `convexSubdiffOn`. -/
theorem convexSubdiffOn_def (S : Set ℝ) (g : ℝ → ℝ) (w : ℝ) :
    convexSubdiffOn S g w = {ξ : ℝ | w ∈ S ∧ ∀ u ∈ S, g w + ξ * (u - w) ≤ g u} := by
  rfl

@[simp]
lemma mem_convexSubdiffOn_iff {S : Set ℝ} {g : ℝ → ℝ} {w ξ : ℝ} :
    ξ ∈ convexSubdiffOn S g w ↔ w ∈ S ∧ ∀ u ∈ S, g w + ξ * (u - w) ≤ g u := by
  rfl

/-! ### Section 2: Matrix Spectral Functionals, Loewner Box, and Spectral Subdifferentials -/

/-- Spectral trace functional $\sum_{i=1}^n f(\lambda_i(X))$ of a real symmetric matrix $X$,
evaluated on the descending eigenvalues `hX.eigenvalues₀` (`manuscript.tex:152, 211, 307`). -/
noncomputable def spectralSum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (X : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if hX : X.IsHermitian then ∑ i : Fin (Fintype.card ι), f (hX.eigenvalues₀ i) else 0

/-- Evaluation of `spectralSum` on a non-Hermitian matrix vanishes by convention. -/
theorem spectralSum_of_not_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    {X : Matrix ι ι ℝ} (hX : ¬ X.IsHermitian) :
    spectralSum f X = 0 := by
  classical
  simp only [spectralSum, hX, ↓reduceDIte]

/-- Evaluation of `spectralSum` on a real Hermitian matrix. -/
theorem spectralSum_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    spectralSum f X = ∑ i : Fin (Fintype.card ι), f (hX.eigenvalues₀ i) := by
  classical
  simp only [spectralSum, hX, ↓reduceDIte]

@[simp]
lemma spectralSum_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    spectralSum f X =
      ∑ i : Fin (Fintype.card ι),
        f ((Matrix.isHermitian_iff_isSymm.mpr hX).eigenvalues₀ i) :=
  spectralSum_of_isHermitian f (Matrix.isHermitian_iff_isSymm.mpr hX)

/-- Loewner interval constraint $0 \preceq W \preceq \kappa I$ (`manuscript.tex:304, 640`). -/
def IsBoxPSD {ι : Type*} [DecidableEq ι] (κ : ℝ) (W : Matrix ι ι ℝ) : Prop :=
  W.PosSemidef ∧ (κ • (1 : Matrix ι ι ℝ) - W).PosSemidef

/-- Definitional unfolding of `IsBoxPSD`. -/
theorem isBoxPSD_def {ι : Type*} [DecidableEq ι] (κ : ℝ) (W : Matrix ι ι ℝ) :
    IsBoxPSD κ W = (W.PosSemidef ∧ (κ • (1 : Matrix ι ι ℝ) - W).PosSemidef) := by
  rfl

@[simp]
lemma isBoxPSD_iff {ι : Type*} [DecidableEq ι] {κ : ℝ} {W : Matrix ι ι ℝ} :
    IsBoxPSD κ W ↔ W.PosSemidef ∧ (κ • (1 : Matrix ι ι ℝ) - W).PosSemidef := by
  rfl

/-- Predicate stating that $W$ is real symmetric and all of its eigenvalues lie in $S \subseteq
\mathbb{R}$. -/
def HasEigenvaluesIn {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set ℝ) (W : Matrix ι ι ℝ) :
    Prop :=
  ∃ hW : W.IsHermitian, ∀ i : Fin (Fintype.card ι), hW.eigenvalues₀ i ∈ S

/-- Definitional unfolding of `HasEigenvaluesIn`. -/
theorem hasEigenvaluesIn_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set ℝ)
    (W : Matrix ι ι ℝ) :
    HasEigenvaluesIn S W =
      ∃ hW : W.IsHermitian, ∀ i : Fin (Fintype.card ι), hW.eigenvalues₀ i ∈ S := by
  rfl

@[simp]
lemma hasEigenvaluesIn_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ℝ}
    {W : Matrix ι ι ℝ} :
    HasEigenvaluesIn S W ↔
      ∃ hW : W.IsHermitian, ∀ i : Fin (Fintype.card ι), hW.eigenvalues₀ i ∈ S := by
  rfl

/-- Positive semidefinite complementarity $0 \preceq A \perp B \succeq 0$
(`manuscript.tex:683-685, 723`). -/
def IsPSDComplement {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : Prop :=
  A.PosSemidef ∧ B.PosSemidef ∧ ⟪A, B⟫_ℝ = 0

/-- Definitional unfolding of `IsPSDComplement`. -/
theorem isPSDComplement_def {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    IsPSDComplement A B = (A.PosSemidef ∧ B.PosSemidef ∧ ⟪A, B⟫_ℝ = 0) := by
  rfl

@[simp]
lemma isPSDComplement_iff {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} :
    IsPSDComplement A B ↔ A.PosSemidef ∧ B.PosSemidef ∧ ⟪A, B⟫_ℝ = 0 := by
  rfl

/-- Spectral concave superdifferential $\partial \rho(X) = \{V \mathrm{diag}(y) V^\top :
y_i \in \partial \rho(\lambda_i)\}$ for $X = V \mathrm{diag}(\lambda) V^\top \succeq 0$
(`manuscript.tex:676`). -/
def spectralSuperdiff {n : ℕ} (ρ : ℝ → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {U | ∃ (V : Matrix (Fin n) (Fin n) ℝ) (lam y : Fin n → ℝ),
    Vᵀ * V = 1 ∧
    (∀ i, 0 ≤ lam i) ∧
    X = V * diagonal lam * Vᵀ ∧
    (∀ i, y i ∈ regSubdiff ρ (lam i)) ∧
    U = V * diagonal y * Vᵀ}

/-- Definitional unfolding of `spectralSuperdiff`. -/
theorem spectralSuperdiff_def {n : ℕ} (ρ : ℝ → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    spectralSuperdiff ρ X =
      {U | ∃ (V : Matrix (Fin n) (Fin n) ℝ) (lam y : Fin n → ℝ),
        Vᵀ * V = 1 ∧ (∀ i, 0 ≤ lam i) ∧ X = V * diagonal lam * Vᵀ ∧
        (∀ i, y i ∈ regSubdiff ρ (lam i)) ∧ U = V * diagonal y * Vᵀ} := by
  rfl

@[simp]
lemma mem_spectralSuperdiff_iff {n : ℕ} {ρ : ℝ → ℝ} {X U : Matrix (Fin n) (Fin n) ℝ} :
    U ∈ spectralSuperdiff ρ X ↔
      ∃ (V : Matrix (Fin n) (Fin n) ℝ) (lam y : Fin n → ℝ),
        Vᵀ * V = 1 ∧ (∀ i, 0 ≤ lam i) ∧ X = V * diagonal lam * Vᵀ ∧
        (∀ i, y i ∈ regSubdiff ρ (lam i)) ∧ U = V * diagonal y * Vᵀ := by
  rfl

/-- Spectral convex subdifferential $\partial G(W) = \{V \mathrm{diag}(z) V^\top :
z_i \in \partial_S g(w_i)\}$ for $W = V \mathrm{diag}(w) V^\top$ with $w_i \in S$
(`manuscript.tex:689`). -/
def spectralConvexSubdiff {n : ℕ} (S : Set ℝ) (g : ℝ → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Z | ∃ (V : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ),
    Vᵀ * V = 1 ∧
    (∀ i, w i ∈ S) ∧
    W = V * diagonal w * Vᵀ ∧
    (∀ i, z i ∈ convexSubdiffOn S g (w i)) ∧
    Z = V * diagonal z * Vᵀ}

/-- Definitional unfolding of `spectralConvexSubdiff`. -/
theorem spectralConvexSubdiff_def {n : ℕ} (S : Set ℝ) (g : ℝ → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    spectralConvexSubdiff S g W =
      {Z | ∃ (V : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ),
        Vᵀ * V = 1 ∧ (∀ i, w i ∈ S) ∧ W = V * diagonal w * Vᵀ ∧
        (∀ i, z i ∈ convexSubdiffOn S g (w i)) ∧ Z = V * diagonal z * Vᵀ} := by
  rfl

@[simp]
lemma mem_spectralConvexSubdiff_iff {n : ℕ} {S : Set ℝ} {g : ℝ → ℝ}
    {W Z : Matrix (Fin n) (Fin n) ℝ} :
    Z ∈ spectralConvexSubdiff S g W ↔
      ∃ (V : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ),
        Vᵀ * V = 1 ∧ (∀ i, w i ∈ S) ∧ W = V * diagonal w * Vᵀ ∧
        (∀ i, z i ∈ convexSubdiffOn S g (w i)) ∧ Z = V * diagonal z * Vᵀ := by
  rfl

/-! ### Section 2 & Section 3: Optimization Objectives and KKT Formulations -/

/-- Objective $\sum_{i=1}^n \rho(\lambda_i(X)) + \phi(X)$ of the general nonconvex rank relaxation
`\label{eqn:generalizedRelaxation}` (`manuscript.tex:152`). -/
noncomputable def genRelaxObj {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ → ℝ)
    (φ : Matrix ι ι ℝ → ℝ) (X : Matrix ι ι ℝ) : ℝ :=
  spectralSum ρ X + φ X

/-- Definitional unfolding of `genRelaxObj`. -/
theorem genRelaxObj_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ → ℝ)
    (φ : Matrix ι ι ℝ → ℝ) (X : Matrix ι ι ℝ) :
    genRelaxObj ρ φ X = spectralSum ρ X + φ X := by
  rfl

/-- Objective $\langle X, W \rangle + G(W) + \phi(X)$ of the biconvex semidefinite program
`\label{eqn:linearizedinX}` (`manuscript.tex:300`). -/
noncomputable def biconvexSDPObj {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ℝ → ℝ)
    (φ : Matrix ι ι ℝ → ℝ) (X W : Matrix ι ι ℝ) : ℝ :=
  ⟪X, W⟫_ℝ + spectralSum g W + φ X

/-- Definitional unfolding of `biconvexSDPObj`. -/
theorem biconvexSDPObj_def {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ℝ → ℝ)
    (φ : Matrix ι ι ℝ → ℝ) (X W : Matrix ι ι ℝ) :
    biconvexSDPObj g φ X W = ⟪X, W⟫_ℝ + spectralSum g W + φ X := by
  rfl

/-- KKT optimality predicate for the general nonconvex relaxation
`\label{eqn:generalizedRelaxation}` with linear constraints $\mathcal{A}(X) = b$
(`manuscript.tex:722-724`). -/
def IsGenRelaxKKT {n : ℕ} {κEq : Type*} [Fintype κEq] (ρ : ℝ → ℝ)
    (A : κEq → Matrix (Fin n) (Fin n) ℝ) (b : κEq → ℝ)
    (gradPhi : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X ∈ sdpFeasible A b ∧
    ∃ (μ : κEq → ℝ) (U : Matrix (Fin n) (Fin n) ℝ),
      U ∈ spectralSuperdiff ρ X ∧
      IsPSDComplement X (sdpAdjoint A μ + U + gradPhi X)

/-- Definitional unfolding of `IsGenRelaxKKT`. -/
theorem isGenRelaxKKT_def {n : ℕ} {κEq : Type*} [Fintype κEq] (ρ : ℝ → ℝ)
    (A : κEq → Matrix (Fin n) (Fin n) ℝ) (b : κEq → ℝ)
    (gradPhi : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsGenRelaxKKT ρ A b gradPhi X =
      (X ∈ sdpFeasible A b ∧
        ∃ (μ : κEq → ℝ) (U : Matrix (Fin n) (Fin n) ℝ),
          U ∈ spectralSuperdiff ρ X ∧
          IsPSDComplement X (sdpAdjoint A μ + U + gradPhi X)) := by
  rfl

@[simp]
lemma isGenRelaxKKT_iff {n : ℕ} {κEq : Type*} [Fintype κEq] {ρ : ℝ → ℝ}
    {A : κEq → Matrix (Fin n) (Fin n) ℝ} {b : κEq → ℝ}
    {gradPhi : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsGenRelaxKKT ρ A b gradPhi X ↔
      X ∈ sdpFeasible A b ∧
        ∃ (μ : κEq → ℝ) (U : Matrix (Fin n) (Fin n) ℝ),
          U ∈ spectralSuperdiff ρ X ∧
          IsPSDComplement X (sdpAdjoint A μ + U + gradPhi X) := by
  rfl

/-- KKT optimality predicate for the biconvex semidefinite program `\label{eqn:linearizedinX}`
(`manuscript.tex:680-687`). -/
def IsBiconvexSDPKKT {n : ℕ} {κEq : Type*} [Fintype κEq] (S : Set ℝ) (g : ℝ → ℝ) (κ : ℝ)
    (A : κEq → Matrix (Fin n) (Fin n) ℝ) (b : κEq → ℝ)
    (gradPhi : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X ∈ sdpFeasible A b ∧
    IsBoxPSD κ W ∧
    HasEigenvaluesIn S W ∧
    ∃ (μ : κEq → ℝ) (Y Z : Matrix (Fin n) (Fin n) ℝ),
      Z ∈ spectralConvexSubdiff S g W ∧
      IsPSDComplement W (X + Z + Y) ∧
      IsPSDComplement X (sdpAdjoint A μ + W + gradPhi X) ∧
      IsPSDComplement Y (κ • (1 : Matrix (Fin n) (Fin n) ℝ) - W)

/-- Definitional unfolding of `IsBiconvexSDPKKT`. -/
theorem isBiconvexSDPKKT_def {n : ℕ} {κEq : Type*} [Fintype κEq] (S : Set ℝ) (g : ℝ → ℝ) (κ : ℝ)
    (A : κEq → Matrix (Fin n) (Fin n) ℝ) (b : κEq → ℝ)
    (gradPhi : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X W : Matrix (Fin n) (Fin n) ℝ) :
    IsBiconvexSDPKKT S g κ A b gradPhi X W =
      (X ∈ sdpFeasible A b ∧ IsBoxPSD κ W ∧ HasEigenvaluesIn S W ∧
        ∃ (μ : κEq → ℝ) (Y Z : Matrix (Fin n) (Fin n) ℝ),
          Z ∈ spectralConvexSubdiff S g W ∧
          IsPSDComplement W (X + Z + Y) ∧
          IsPSDComplement X (sdpAdjoint A μ + W + gradPhi X) ∧
          IsPSDComplement Y (κ • (1 : Matrix (Fin n) (Fin n) ℝ) - W)) := by
  rfl

@[simp]
lemma isBiconvexSDPKKT_iff {n : ℕ} {κEq : Type*} [Fintype κEq] {S : Set ℝ} {g : ℝ → ℝ} {κ : ℝ}
    {A : κEq → Matrix (Fin n) (Fin n) ℝ} {b : κEq → ℝ}
    {gradPhi : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X W : Matrix (Fin n) (Fin n) ℝ} :
    IsBiconvexSDPKKT S g κ A b gradPhi X W ↔
      X ∈ sdpFeasible A b ∧ IsBoxPSD κ W ∧ HasEigenvaluesIn S W ∧
        ∃ (μ : κEq → ℝ) (Y Z : Matrix (Fin n) (Fin n) ℝ),
          Z ∈ spectralConvexSubdiff S g W ∧
          IsPSDComplement W (X + Z + Y) ∧
          IsPSDComplement X (sdpAdjoint A μ + W + gradPhi X) ∧
          IsPSDComplement Y (κ • (1 : Matrix (Fin n) (Fin n) ℝ) - W) := by
  rfl

/-- Objective $n - \mathrm{tr}(U) + \phi(X)$ of the SDP with complementarity constraints
`\label{eqn:SDPCC}` (`manuscript.tex:323`). -/
def sdpccObj {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ) (X U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ) - U.trace + φ X

/-- Definitional unfolding of `sdpccObj`. -/
theorem sdpccObj_def {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (X U : Matrix (Fin n) (Fin n) ℝ) : sdpccObj φ X U = (n : ℝ) - U.trace + φ X := by
  rfl

/-- Objective $n - \mathrm{tr}(U) + \gamma \langle X, U \rangle + \phi(X)$ of the penalized
SDPCC `\label{eqn:SDPCC_penalty}` (`manuscript.tex:337`). -/
noncomputable def sdpccPenaltyObj {n : ℕ} (γ : ℝ) (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (X U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ) - U.trace + γ * ⟪X, U⟫_ℝ + φ X

/-- Definitional unfolding of `sdpccPenaltyObj`. -/
theorem sdpccPenaltyObj_def {n : ℕ} (γ : ℝ) (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (X U : Matrix (Fin n) (Fin n) ℝ) :
    sdpccPenaltyObj γ φ X U = (n : ℝ) - U.trace + γ * ⟪X, U⟫_ℝ + φ X := by
  rfl

/-- Full-$W_n$ Burer--Monteiro objective $\langle P P^\top, W_n \rangle + G(W_n) + \phi(P P^\top)$
(`\label{eqn:BM_Wn}`, `manuscript.tex:760`). -/
noncomputable def bmFullObj {n r : ℕ} (g : ℝ → ℝ) (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (P : Matrix (Fin n) (Fin r) ℝ) (W_n : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⟪P * Pᵀ, W_n⟫_ℝ + spectralSum g W_n + φ (P * Pᵀ)

/-- Definitional unfolding of `bmFullObj`. -/
theorem bmFullObj_def {n r : ℕ} (g : ℝ → ℝ) (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (P : Matrix (Fin n) (Fin r) ℝ) (W_n : Matrix (Fin n) (Fin n) ℝ) :
    bmFullObj g φ P W_n = ⟪P * Pᵀ, W_n⟫_ℝ + spectralSum g W_n + φ (P * Pᵀ) := by
  rfl

/-- Reduced-$W_r$ Burer--Monteiro objective
$\langle P^\top P, W_r \rangle + G(W_r) + \phi(P P^\top)$
(`\label{eqn:BM_Wr}`, `manuscript.tex:772`). -/
noncomputable def bmReducedObj {n r : ℕ} (g : ℝ → ℝ) (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (P : Matrix (Fin n) (Fin r) ℝ) (W_r : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ⟪Pᵀ * P, W_r⟫_ℝ + spectralSum g W_r + φ (P * Pᵀ)

/-- Definitional unfolding of `bmReducedObj`. -/
theorem bmReducedObj_def {n r : ℕ} (g : ℝ → ℝ) (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (P : Matrix (Fin n) (Fin r) ℝ) (W_r : Matrix (Fin r) (Fin r) ℝ) :
    bmReducedObj g φ P W_r = ⟪Pᵀ * P, W_r⟫_ℝ + spectralSum g W_r + φ (P * Pᵀ) := by
  rfl

/-- Symmetric block dilation $Z = \begin{bmatrix} G & X^\top \\ X & B \end{bmatrix}$ of a
rectangular matrix $X \in \mathbb{R}^{m \times n}$ (`manuscript.tex:825-828`). -/
def blockPSDMatrix {m n : Type*} (G_mat : Matrix n n ℝ) (B_mat : Matrix m m ℝ)
    (X : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks G_mat Xᵀ X B_mat

/-- Definitional unfolding of `blockPSDMatrix`. -/
theorem blockPSDMatrix_def {m n : Type*} (G_mat : Matrix n n ℝ) (B_mat : Matrix m m ℝ)
    (X : Matrix m n ℝ) :
    blockPSDMatrix G_mat B_mat X = Matrix.fromBlocks G_mat Xᵀ X B_mat := by
  rfl

/-- Stacked factor $P = \begin{bmatrix} P_n \\ P_m \end{bmatrix} \in \mathbb{R}^{(n \oplus m)
\times r}$ with $P P^\top = \begin{bmatrix} P_n P_n^\top & (P_m P_n^\top)^\top \\ P_m P_n^\top &
P_m P_m^\top \end{bmatrix}$ (`manuscript.tex:844-846`). -/
def stackedFactor {m n r : Type*} (P_n : Matrix n r ℝ) (P_m : Matrix m r ℝ) :
    Matrix (n ⊕ m) r ℝ :=
  Matrix.of (Sum.elim P_n P_m)

/-- Definitional unfolding of `stackedFactor`. -/
theorem stackedFactor_def {m n r : Type*} (P_n : Matrix n r ℝ) (P_m : Matrix m r ℝ) :
    stackedFactor P_n P_m = Matrix.of (Sum.elim P_n P_m) := by
  rfl

@[simp]
lemma stackedFactor_inl {m n r : Type*} (P_n : Matrix n r ℝ) (P_m : Matrix m r ℝ) (i : n)
    (k : r) : stackedFactor P_n P_m (Sum.inl i) k = P_n i k := by
  rfl

@[simp]
lemma stackedFactor_inr {m n r : Type*} (P_n : Matrix n r ℝ) (P_m : Matrix m r ℝ) (j : m)
    (k : r) : stackedFactor P_n P_m (Sum.inr j) k = P_m j k := by
  rfl

/-- Rectangular Burer--Monteiro objective $\langle P_m^\top P_m + P_n^\top P_n, W \rangle + G(W) +
\phi(P_m P_n^\top)$ (`\label{eqn:genAltMin}`, `manuscript.tex:850`). -/
noncomputable def rectFactorObj {m n r : ℕ} (g : ℝ → ℝ) (φ : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ⟪P_mᵀ * P_m + P_nᵀ * P_n, W⟫_ℝ + spectralSum g W + φ (P_m * P_nᵀ)

/-- Definitional unfolding of `rectFactorObj`. -/
theorem rectFactorObj_def {m n r : ℕ} (g : ℝ → ℝ) (φ : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) :
    rectFactorObj g φ P_m P_n W =
      ⟪P_mᵀ * P_m + P_nᵀ * P_n, W⟫_ℝ + spectralSum g W + φ (P_m * P_nᵀ) := by
  rfl

/-- Unconstrained noisy rectangular low-rank objective $\langle P_m^\top P_m + P_n^\top P_n, W
\rangle + G(W) + \frac{\beta}{2} \|\mathcal{A}(P_m P_n^\top) - b\|^2$ (`\label{eqn:rectnoise}`,
`manuscript.tex:948`). -/
noncomputable def rectNoiseObj {m n r : ℕ} {E : Type*} [SeminormedAddCommGroup E] (g : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ → E) (b : E) (β : ℝ) (P_m : Matrix (Fin m) (Fin r) ℝ)
    (P_n : Matrix (Fin n) (Fin r) ℝ) (W : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  rectFactorObj g (quadLoss A b β) P_m P_n W

/-- Definitional unfolding of `rectNoiseObj`. -/
theorem rectNoiseObj_def {m n r : ℕ} {E : Type*} [SeminormedAddCommGroup E] (g : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ → E) (b : E) (β : ℝ) (P_m : Matrix (Fin m) (Fin r) ℝ)
    (P_n : Matrix (Fin n) (Fin r) ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    rectNoiseObj g A b β P_m P_n W =
      ⟪P_mᵀ * P_m + P_nᵀ * P_n, W⟫_ℝ + spectralSum g W + (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2 := by
  rfl

end Papers.arxiv_2006_07702
