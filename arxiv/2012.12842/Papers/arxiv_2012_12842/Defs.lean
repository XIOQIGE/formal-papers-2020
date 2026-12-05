module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hibbard, Kirsten Tuggle, Takashi
   Tanaka, "Point-Based Value Iteration and Approximately Optimal Dynamic Sensor Selection for
   Linear-Gaussian Processes", arXiv:2012.12842 (v1), https://arxiv.org/abs/2012.12842. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Optimization.Conic.SymmFrobenius

/-!
# Problem Formulation, Kalman Covariance Update, and Invariant Policy Space

Core definitions and order-theoretic foundations for infinite-horizon discounted dynamic sensor
selection on linear-Gaussian state-space processes (`arXiv:2012.12842v1`, Section II):

- Trace-bounded positive semidefinite state space $\mathbb{S}_+^n(\gamma)$ (`traceBoundedPSD`) and
  the Banach space $B(\mathbb{S}_+^n(\gamma))$ of bounded real-valued functions equipped with the
  supremum norm (`BoundedValFun`, realized as Mathlib's `lp (fun _ ↦ ℝ) ∞`).
- Sensor submatrix extraction $C_S$ (`sensorSubmatrix`), measurement noise submatrix $V_S$
  (`noiseSubmatrix`), information matrix $C_S^\top V_S^{-1} C_S$ (`sensorInfoMatrix`), and the
  recursive Kalman error covariance update
  $f(P, S) = ((A P A^\top + W)^{-1} + C_S^\top V_S^{-1} C_S)^{-1}$ (`covUpdate`), bridged to
  `ProbabilityTheory.kalmanMeasUpdateCov`, together with positive definiteness, Loewner
  monotonicity, and prior-covariance upper bounds.
- Stage cost $c(P, S) = \mathrm{Tr}(P) + g(S)$ (`stageCost`), cardinality sensor penalty
  (`cardSensorCost`), single-sensor indicator cost (`singleSensorAdmissible`,
  `exactlyOneSensorCost`), closed-loop covariance trajectories (`covTrajectory`), infinite-horizon
  discounted cost (`discountedCost`), stationary $\mathbb{S}_+^n(\gamma)$-invariant policies
  $\Pi(\gamma)$ (`IsInvariantPolicy`, `invariantPolicies`), and Assumption 1 (`HasInvariantPolicy`).

## Main declarations

- `Papers.«arxiv-2012.12842».traceBoundedPSD`, `Papers.«arxiv-2012.12842».BoundedValFun`,
  `Papers.«arxiv-2012.12842».mkBoundedValFun`, `Papers.«arxiv-2012.12842».constBoundedValFun`.
- `Papers.«arxiv-2012.12842».posSemidef_inv_sub_inv_of_posDef`,
  `Papers.«arxiv-2012.12842».sensorSubmatrix`, `Papers.«arxiv-2012.12842».noiseSubmatrix`,
  `Papers.«arxiv-2012.12842».sensorInfoMatrix`, `Papers.«arxiv-2012.12842».covUpdate`,
  `Papers.«arxiv-2012.12842».covUpdate_eq_kalmanMeasUpdateCov`,
  `Papers.«arxiv-2012.12842».posDef_covUpdate`, `Papers.«arxiv-2012.12842».posSemidef_covUpdate`,
  `Papers.«arxiv-2012.12842».posSemidef_prior_sub_covUpdate`,
  `Papers.«arxiv-2012.12842».posSemidef_covUpdate_mono`.
- `Papers.«arxiv-2012.12842».stageCost`, `Papers.«arxiv-2012.12842».cardSensorCost`,
  `Papers.«arxiv-2012.12842».singleSensorAdmissible`,
  `Papers.«arxiv-2012.12842».exactlyOneSensorCost`, `Papers.«arxiv-2012.12842».covTrajectory`,
  `Papers.«arxiv-2012.12842».discountedCost`, `Papers.«arxiv-2012.12842».IsInvariantPolicy`,
  `Papers.«arxiv-2012.12842».invariantPolicies`, `Papers.«arxiv-2012.12842».HasInvariantPolicy`,
  `Papers.«arxiv-2012.12842».hasInvariantPolicy_iff`,
  `Papers.«arxiv-2012.12842».exists_hasInvariantPolicy_of_contraction`.

## Source correspondence

- `ACC_extended_version.tex` (`arXiv:2012.12842v1`), Section II:
  - `\label{eq:state_p}` (L168): `sensorSubmatrix`, `noiseSubmatrix`, `sensorInfoMatrix`,
    `covUpdate`, `covUpdate_eq_kalmanMeasUpdateCov`, `posDef_covUpdate`, `posSemidef_covUpdate`,
    `posSemidef_covUpdate_mono`.
  - `\label{prob:1}` (L175), L186, `\label{eq:exactly_one}` (L194): `stageCost`, `cardSensorCost`,
    `singleSensorAdmissible`, `exactlyOneSensorCost`, `covTrajectory`, `discountedCost`.
  - `\label{asmp1}` (L204–206) and `\label{prob:2}` (L211): `traceBoundedPSD`, `IsInvariantPolicy`,
    `invariantPolicies`, `HasInvariantPolicy`, `hasInvariantPolicy_iff`,
    `summable_discountedStageCost`, `exists_hasInvariantPolicy_of_contraction`.
  - Section III (L224–227): `BoundedValFun`, `mkBoundedValFun`, `constBoundedValFun`.

## Formalization notes

None in this module (in Section II L149, the prose dimension note $C \in \mathbb{R}^{n \times m}$
for $y_t = C x_t + v_t$ with $m$ sensor rows is typed canonically as `Matrix κ ι ℝ` so `C *ᵥ x` has
one row per sensor, matching Eq. (3) and Section VI, L888).
-/

public section

open Filter Matrix
open scoped ENNReal MatrixOrder Topology

namespace Papers.arxiv_2012_12842

/-! ### Loewner inversion anti-monotonicity and trace helpers -/

section TraceHelpers

variable {ι : Type*} [Fintype ι]

/-- Monotonicity of matrix trace with respect to the Loewner order: if $(Q - P)$ is positive
semidefinite, then $\mathrm{Tr}(P) \le \mathrm{Tr}(Q)$. -/
theorem trace_le_of_posSemidef_sub {P Q : Matrix ι ι ℝ} (hPQ : (Q - P).PosSemidef) :
    P.trace ≤ Q.trace := by
  have htr : 0 ≤ (Q - P).trace := hPQ.trace_nonneg
  rw [Matrix.trace_sub] at htr
  linarith

/-- Strict monotonicity of matrix trace on a nonempty index type: if $(Q - P)$ is positive
definite, then $\mathrm{Tr}(P) < \mathrm{Tr}(Q)$. -/
theorem trace_lt_of_posDef_sub [Nonempty ι] {P Q : Matrix ι ι ℝ} (hPQ : (Q - P).PosDef) :
    P.trace < Q.trace := by
  have htr : 0 < (Q - P).trace := hPQ.trace_pos
  rw [Matrix.trace_sub] at htr
  linarith

end TraceHelpers

section LoewnerHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operator anti-monotonicity of matrix inversion in the Loewner order via Schur complements:
if $0 \prec M \preceq N$, then $0 \prec N^{-1} \preceq M^{-1}$, i.e., $(M^{-1} - N^{-1})$ is
positive semidefinite. -/
theorem posSemidef_inv_sub_inv_of_posDef {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hMN : (N - M).PosSemidef) :
    (M⁻¹ - N⁻¹).PosSemidef := by
  have hN : N.PosDef := Matrix.posDef_of_posDef_of_posSemidef_sub hM hMN
  have hMinv : M⁻¹.PosDef := hM.inv
  let _ : Invertible M⁻¹ := hMinv.isUnit.invertible
  let _ : Invertible N := hN.isUnit.invertible
  have hMii : (M⁻¹)⁻¹ = M :=
    Matrix.nonsing_inv_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)
  have hblk : (Matrix.fromBlocks M⁻¹ (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)ᴴ N).PosSemidef := by
    rw [hMinv.fromBlocks₁₁ (1 : Matrix ι ι ℝ) N]
    simpa [hMii] using hMN
  have h22 := (hN.fromBlocks₂₂ M⁻¹ (1 : Matrix ι ι ℝ)).mp hblk
  simpa using h22

/-- If $A^\top A \preceq \rho I$ and $X \succeq 0$, then
$\mathrm{Tr}(A X A^\top) \le \rho\,\mathrm{Tr}(X)$. -/
theorem trace_conj_le_of_transpose_mul_self_le {A X : Matrix ι ι ℝ} {ρ : ℝ}
    (hA : (ρ • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef) (hX : X.PosSemidef) :
    (A * X * Aᵀ).trace ≤ ρ * X.trace := by
  have hsymm : (ρ • (1 : Matrix ι ι ℝ) - Aᵀ * A).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hnn : 0 ≤ ((ρ • (1 : Matrix ι ι ℝ) - Aᵀ * A) * X).trace :=
    (hsymm.posSemidef_iff_forall_trace_mul_nonneg.mp hA) X hX
  have hcyc : (A * X * Aᵀ).trace = (Aᵀ * A * X).trace := by
    rw [Matrix.trace_mul_comm (A * X) Aᵀ, Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, ← hcyc] at hnn
  linarith

end LoewnerHelpers

/-! ### Trace-bounded PSD state space and Banach space of bounded value functions -/

section StateSpaceAndBoundedFunctions

variable (ι : Type*) [Fintype ι]

/-- The compact trace-bounded positive semidefinite cone
$\mathbb{S}_+^n(\gamma) = \{ P \in M_n(\mathbb{R}) : P \succeq 0,\ \mathrm{Tr}(P) \le \gamma \}$.
-/
def traceBoundedPSD (γ : ℝ) : Set (Matrix ι ι ℝ) :=
  {P | P.PosSemidef ∧ P.trace ≤ γ}

variable {ι}

lemma traceBoundedPSD_def (γ : ℝ) :
    traceBoundedPSD ι γ = {P : Matrix ι ι ℝ | P.PosSemidef ∧ P.trace ≤ γ} := by rfl

@[simp, grind =]
lemma mem_traceBoundedPSD_iff {γ : ℝ} {P : Matrix ι ι ℝ} :
    P ∈ traceBoundedPSD ι γ ↔ P.PosSemidef ∧ P.trace ≤ γ := by rfl

/-- Zero belongs to $\mathbb{S}_+^n(\gamma)$ whenever $\gamma \ge 0$. -/
theorem zero_mem_traceBoundedPSD {γ : ℝ} (hγ : 0 ≤ γ) :
    (0 : Matrix ι ι ℝ) ∈ traceBoundedPSD ι γ := by
  rw [mem_traceBoundedPSD_iff]
  exact ⟨Matrix.PosSemidef.zero, by simpa using hγ⟩

/-- For $\gamma \ge 0$, the subtype `traceBoundedPSD ι γ` is nonempty (witnessed by `0`). -/
theorem nonempty_traceBoundedPSD {γ : ℝ} (hγ : 0 ≤ γ) :
    Nonempty (traceBoundedPSD ι γ) :=
  ⟨⟨0, zero_mem_traceBoundedPSD hγ⟩⟩

/-- Downward closure of $\mathbb{S}_+^n(\gamma)$ in the Loewner order on $\mathbb{S}_+^n$: if
$0 \preceq P \preceq Q$ and $Q \in \mathbb{S}_+^n(\gamma)$, then $P \in \mathbb{S}_+^n(\gamma)$. -/
theorem mem_traceBoundedPSD_of_le {γ : ℝ} {P Q : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hPQ : (Q - P).PosSemidef) (hQ : Q ∈ traceBoundedPSD ι γ) :
    P ∈ traceBoundedPSD ι γ := by
  rw [mem_traceBoundedPSD_iff] at hQ ⊢
  exact ⟨hP, (trace_le_of_posSemidef_sub hPQ).trans hQ.2⟩

variable (ι) in
/-- The Banach space $B(\mathbb{S}_+^n(\gamma))$ of bounded real-valued functions on
$\mathbb{S}_+^n(\gamma)$ equipped with the supremum norm $\|J\|_\infty = \sup_P |J(P)|$,
represented canonically as `lp (fun _ : traceBoundedPSD ι γ ↦ ℝ) ∞`. -/
abbrev BoundedValFun (γ : ℝ) : Type _ :=
  lp (fun _ : traceBoundedPSD ι γ ↦ ℝ) ∞

/-- Construct an element of $B(\mathbb{S}_+^n(\gamma))$ from a function `f` bounded in absolute
value by `C`. -/
def mkBoundedValFun {γ : ℝ} (f : traceBoundedPSD ι γ → ℝ) {C : ℝ}
    (hf : ∀ P : traceBoundedPSD ι γ, |f P| ≤ C) : BoundedValFun ι γ :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨P, rfl⟩; simpa [Real.norm_eq_abs] using hf P⟩⟩

@[simp, grind =]
lemma mkBoundedValFun_apply {γ : ℝ} (f : traceBoundedPSD ι γ → ℝ) {C : ℝ}
    (hf : ∀ P : traceBoundedPSD ι γ, |f P| ≤ C) (P : traceBoundedPSD ι γ) :
    mkBoundedValFun f hf P = f P := by rfl

/-- Constant function $J_0(P) \equiv c$ in $B(\mathbb{S}_+^n(\gamma))$. -/
def constBoundedValFun {γ : ℝ} (c : ℝ) : BoundedValFun ι γ :=
  mkBoundedValFun (fun _ ↦ c) (C := |c|) (fun _ ↦ le_rfl)

lemma constBoundedValFun_def {γ : ℝ} (c : ℝ) :
    constBoundedValFun (ι := ι) (γ := γ) c =
      mkBoundedValFun (fun _ ↦ c) (C := |c|) (fun _ ↦ le_rfl) := by rfl

@[simp, grind =]
lemma constBoundedValFun_apply {γ : ℝ} (c : ℝ) (P : traceBoundedPSD ι γ) :
    constBoundedValFun (ι := ι) (γ := γ) c P = c := by rfl

/-- Pointwise bound $|J(P) - J'(P)| \le \|J - J'\|_\infty$ for
$J, J' \in B(\mathbb{S}_+^n(\gamma))$. -/
theorem abs_sub_apply_le_norm {γ : ℝ} (J J' : BoundedValFun ι γ) (P : traceBoundedPSD ι γ) :
    |J P - J' P| ≤ ‖J - J'‖ := by
  have : Nonempty (traceBoundedPSD ι γ) := ⟨P⟩
  simpa [Real.norm_eq_abs] using (lp.isLUB_norm (J - J')).1 ⟨P, rfl⟩

/-- Pointwise bound $|J(P)| \le \|J\|_\infty$ for $J \in B(\mathbb{S}_+^n(\gamma))$. -/
theorem abs_apply_le_norm {γ : ℝ} (J : BoundedValFun ι γ) (P : traceBoundedPSD ι γ) :
    |J P| ≤ ‖J‖ := by
  simpa using abs_sub_apply_le_norm J 0 P

/-- Upper bound $\|J - J'\|_\infty \le C$ from a uniform pointwise estimate $|J(P) - J'(P)| \le C$
with $C \ge 0$. -/
theorem norm_sub_le_of_forall_abs_le {γ C : ℝ} {J J' : BoundedValFun ι γ} (hC : 0 ≤ C)
    (h : ∀ P : traceBoundedPSD ι γ, |J P - J' P| ≤ C) :
    ‖J - J'‖ ≤ C :=
  lp.norm_le_of_forall_le hC fun P ↦ by simpa [Real.norm_eq_abs] using h P

end StateSpaceAndBoundedFunctions

/-! ### Sensor submatrices and Kalman error covariance update -/

section Submatrices

variable {ι κ : Type*}

/-- Row submatrix $C_S \in \mathbb{R}^{|S| \times n}$ selecting sensor rows $S \subseteq \kappa$. -/
def sensorSubmatrix (C : Matrix κ ι ℝ) (S : Finset κ) : Matrix S ι ℝ :=
  C.submatrix (↑) id

lemma sensorSubmatrix_def (C : Matrix κ ι ℝ) (S : Finset κ) :
    sensorSubmatrix C S = C.submatrix (↑) id := by rfl

@[simp, grind =]
lemma sensorSubmatrix_apply (C : Matrix κ ι ℝ) (S : Finset κ) (s : S) (i : ι) :
    sensorSubmatrix C S s i = C s.1 i := by rfl

/-- Principal submatrix $V_S \in \mathbb{R}^{|S| \times |S|}$ of the measurement noise covariance
matrix $V$ corresponding to active sensors $S \subseteq \kappa$. -/
def noiseSubmatrix (V : Matrix κ κ ℝ) (S : Finset κ) : Matrix S S ℝ :=
  V.submatrix (↑) (↑)

lemma noiseSubmatrix_def (V : Matrix κ κ ℝ) (S : Finset κ) :
    noiseSubmatrix V S = V.submatrix (↑) (↑) := by rfl

@[simp, grind =]
lemma noiseSubmatrix_apply (V : Matrix κ κ ℝ) (S : Finset κ) (s t : S) :
    noiseSubmatrix V S s t = V s.1 t.1 := by rfl

/-- If $V \succ 0$, then every principal submatrix $V_S$ is positive definite. -/
theorem posDef_noiseSubmatrix {V : Matrix κ κ ℝ} (hV : V.PosDef) (S : Finset κ) :
    (noiseSubmatrix V S).PosDef := by
  rw [noiseSubmatrix_def]
  exact hV.submatrix Subtype.val_injective

end Submatrices

section InfoMatrix

variable {ι κ : Type*} [DecidableEq κ]

/-- Sensor Fisher information matrix $C_S^\top V_S^{-1} C_S \in \mathbb{R}^{n \times n}$ contributed
by active sensor subset $S \subseteq \kappa$. -/
noncomputable def sensorInfoMatrix (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (S : Finset κ) :
    Matrix ι ι ℝ :=
  (sensorSubmatrix C S)ᵀ * (noiseSubmatrix V S)⁻¹ * sensorSubmatrix C S

lemma sensorInfoMatrix_def (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (S : Finset κ) :
    sensorInfoMatrix C V S =
      (sensorSubmatrix C S)ᵀ * (noiseSubmatrix V S)⁻¹ * sensorSubmatrix C S := by rfl

@[simp, grind =]
lemma sensorInfoMatrix_empty (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) :
    sensorInfoMatrix C V ∅ = 0 := by
  ext i j
  simp [sensorInfoMatrix_def, Matrix.mul_apply]

/-- When $V \succ 0$, the information matrix $C_S^\top V_S^{-1} C_S$ is positive semidefinite. -/
theorem posSemidef_sensorInfoMatrix [Finite ι] (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ}
    (hV : V.PosDef) (S : Finset κ) : (sensorInfoMatrix C V S).PosSemidef := by
  rw [sensorInfoMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_noiseSubmatrix hV S).inv.posSemidef.conjTranspose_mul_mul_same (sensorSubmatrix C S)

end InfoMatrix

section PriorCov

variable {ι : Type*} [Fintype ι]

/-- Prior predicted covariance $A P A^\top + W$ is strictly positive definite when $P \succeq 0$
and $W \succ 0$. -/
theorem posDef_priorCov (A : Matrix ι ι ℝ) {W P : Matrix ι ι ℝ} (hW : W.PosDef)
    (hP : P.PosSemidef) : (A * P * Aᵀ + W).PosDef := by
  have hAPA : (A * P * Aᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP.mul_mul_conjTranspose_same A
  exact hW.posSemidef_add hAPA

end PriorCov

section CovarianceUpdate

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Kalman error covariance update
$f(P, S) = ((A P A^\top + W)^{-1} + C_S^\top V_S^{-1} C_S)^{-1}$. -/
noncomputable def covUpdate (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) (S : Finset κ) : Matrix ι ι ℝ :=
  ((A * P * Aᵀ + W)⁻¹ + sensorInfoMatrix C V S)⁻¹

lemma covUpdate_def (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) (S : Finset κ) :
    covUpdate A W C V P S = ((A * P * Aᵀ + W)⁻¹ + sensorInfoMatrix C V S)⁻¹ := by rfl

@[simp, grind =]
lemma covUpdate_apply (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) (S : Finset κ) (i j : ι) :
    covUpdate A W C V P S i j = (((A * P * Aᵀ + W)⁻¹ + sensorInfoMatrix C V S)⁻¹) i j := by rfl

/-- Under the empty sensor selection $S = \emptyset$ and $W \succ 0, P \succeq 0$, the covariance
update reduces to pure open-loop Lyapunov propagation $f(P, \emptyset) = A P A^\top + W$. -/
theorem covUpdate_empty (A : Matrix ι ι ℝ) {W P : Matrix ι ι ℝ} (C : Matrix κ ι ℝ)
    (V : Matrix κ κ ℝ) (hW : W.PosDef) (hP : P.PosSemidef) :
    covUpdate A W C V P ∅ = A * P * Aᵀ + W := by
  have hM : IsUnit (A * P * Aᵀ + W) := (posDef_priorCov A hW hP).isUnit
  rw [covUpdate_def, sensorInfoMatrix_empty, add_zero,
    Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hM)]

/-- Equivalence between `covUpdate` in precision form and the canonical Kalman measurement update
`ProbabilityTheory.kalmanMeasUpdateCov` applied to the predicted covariance $A P A^\top + W$. -/
theorem covUpdate_eq_kalmanMeasUpdateCov (A : Matrix ι ι ℝ) {W : Matrix ι ι ℝ}
    (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hW : W.PosDef) (hV : V.PosDef) (hP : P.PosSemidef) (S : Finset κ) :
    covUpdate A W C V P S =
      ProbabilityTheory.kalmanMeasUpdateCov (sensorSubmatrix C S) (noiseSubmatrix V S)
        (A * P * Aᵀ + W) := by
  rw [ProbabilityTheory.kalmanMeasUpdateCov_eq_inv_precision (sensorSubmatrix C S)
    (posDef_priorCov A hW hP) (posDef_noiseSubmatrix hV S), covUpdate_def, sensorInfoMatrix_def]

/-- Positive definiteness of the updated covariance $f(P, S) \succ 0$ when $W \succ 0$,
$V \succ 0$, and $P \succeq 0$. -/
theorem posDef_covUpdate (A : Matrix ι ι ℝ) {W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ)
    {V : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hW : W.PosDef) (hV : V.PosDef) (hP : P.PosSemidef)
    (S : Finset κ) : (covUpdate A W C V P S).PosDef := by
  rw [covUpdate_def]
  exact ((posDef_priorCov A hW hP).inv.add_posSemidef (posSemidef_sensorInfoMatrix C hV S)).inv

/-- Positive semidefiniteness of the updated covariance $f(P, S) \succeq 0$ when $W \succ 0$,
$V \succ 0$, and $P \succeq 0$. -/
theorem posSemidef_covUpdate (A : Matrix ι ι ℝ) {W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ)
    {V : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hW : W.PosDef) (hV : V.PosDef) (hP : P.PosSemidef)
    (S : Finset κ) : (covUpdate A W C V P S).PosSemidef :=
  (posDef_covUpdate A C hW hV hP S).posSemidef

/-- Sensor measurements never increase error covariance above open-loop prediction:
$f(P, S) \preceq A P A^\top + W$, i.e., $(A P A^\top + W - f(P, S)) \succeq 0$. -/
theorem posSemidef_prior_sub_covUpdate (A : Matrix ι ι ℝ) {W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ)
    {V : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hW : W.PosDef) (hV : V.PosDef) (hP : P.PosSemidef)
    (S : Finset κ) : (A * P * Aᵀ + W - covUpdate A W C V P S).PosSemidef := by
  set M := A * P * Aᵀ + W
  have hM : M.PosDef := posDef_priorCov A hW hP
  have hMinv : M⁻¹.PosDef := hM.inv
  have hdiff : (M⁻¹ + sensorInfoMatrix C V S - M⁻¹).PosSemidef := by
    simpa using posSemidef_sensorInfoMatrix C hV S
  have hinv := posSemidef_inv_sub_inv_of_posDef hMinv hdiff
  have hMii : M⁻¹⁻¹ = M :=
    Matrix.nonsing_inv_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)
  rwa [hMii, ← covUpdate_def] at hinv

/-- **Loewner monotonicity of the Kalman covariance update**: if $0 \preceq P \preceq Q$,
$W \succ 0$, and $V \succ 0$, then $f(P, S) \preceq f(Q, S)$, i.e.,
$(f(Q, S) - f(P, S)) \succeq 0$. -/
theorem posSemidef_covUpdate_mono (A : Matrix ι ι ℝ) {W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ)
    {V : Matrix κ κ ℝ} {P Q : Matrix ι ι ℝ} (hW : W.PosDef) (hV : V.PosDef)
    (hP : P.PosSemidef) (hPQ : (Q - P).PosSemidef) (S : Finset κ) :
    (covUpdate A W C V Q S - covUpdate A W C V P S).PosSemidef := by
  have hQ : Q.PosSemidef := add_sub_cancel P Q ▸ hP.add hPQ
  set MP := A * P * Aᵀ + W
  set MQ := A * Q * Aᵀ + W
  have hMP : MP.PosDef := posDef_priorCov A hW hP
  have hMQ : MQ.PosDef := posDef_priorCov A hW hQ
  have hMPQ : (MQ - MP).PosSemidef := by
    have heq : MQ - MP = A * (Q - P) * Aᵀ := by
      dsimp only [MP, MQ]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [heq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hPQ.mul_mul_conjTranspose_same A
  have hInvPQ : (MP⁻¹ - MQ⁻¹).PosSemidef := posSemidef_inv_sub_inv_of_posDef hMP hMPQ
  set NS := sensorInfoMatrix C V S
  have hNS : NS.PosSemidef := posSemidef_sensorInfoMatrix C hV S
  have hPrecQ : (MQ⁻¹ + NS).PosDef := hMQ.inv.add_posSemidef hNS
  have hPrecSub : ((MP⁻¹ + NS) - (MQ⁻¹ + NS)).PosSemidef := by
    have heq : (MP⁻¹ + NS) - (MQ⁻¹ + NS) = MP⁻¹ - MQ⁻¹ := by abel
    rwa [heq]
  simpa [covUpdate_def, MP, MQ, NS] using posSemidef_inv_sub_inv_of_posDef hPrecQ hPrecSub

end CovarianceUpdate

/-! ### Stage costs, trajectories, discounted cost, and invariant policy space -/

section StageCosts

variable {ι κ : Type*}

/-- Instantaneous stage cost $c(P, S) = \mathrm{Tr}(P) + g(S)$. -/
def stageCost [Fintype ι] (g : Finset κ → ℝ) (P : Matrix ι ι ℝ) (S : Finset κ) : ℝ :=
  P.trace + g S

lemma stageCost_def [Fintype ι] (g : Finset κ → ℝ) (P : Matrix ι ι ℝ) (S : Finset κ) :
    stageCost g P S = P.trace + g S := by rfl

@[simp, grind =]
lemma stageCost_apply [Fintype ι] (g : Finset κ → ℝ) (P : Matrix ι ι ℝ) (S : Finset κ) :
    stageCost g P S = P.trace + g S := by rfl

/-- Additivity of `stageCost` under covariance perturbations:
$c(P + \Delta P, S) = c(P, S) + \mathrm{Tr}(\Delta P)$. -/
theorem stageCost_add [Fintype ι] (g : Finset κ → ℝ) (P ΔP : Matrix ι ι ℝ) (S : Finset κ) :
    stageCost g (P + ΔP) S = stageCost g P S + ΔP.trace := by
  simp only [stageCost_apply, Matrix.trace_add]
  ring

/-- Loewner monotonicity of `stageCost`: if $(Q - P) \succeq 0$, then $c(P, S) \le c(Q, S)$. -/
theorem stageCost_mono [Fintype ι] (g : Finset κ → ℝ) {P Q : Matrix ι ι ℝ}
    (hPQ : (Q - P).PosSemidef) (S : Finset κ) : stageCost g P S ≤ stageCost g Q S := by
  have htr := trace_le_of_posSemidef_sub hPQ
  simp only [stageCost_apply]
  linarith

/-- Cardinality sensor activation penalty $g(S) = |S|$. -/
def cardSensorCost (S : Finset κ) : ℝ :=
  (S.card : ℝ)

@[simp, grind =]
lemma cardSensorCost_apply (S : Finset κ) :
    cardSensorCost S = (S.card : ℝ) := by rfl

/-- Admissible family $\{ S \subseteq \kappa : |S| = 1 \}$ of single-sensor selections. -/
def singleSensorAdmissible (κ : Type*) [Fintype κ] : Finset (Finset κ) :=
  Finset.univ.filter fun S ↦ S.card = 1

@[simp, grind =]
lemma mem_singleSensorAdmissible_iff [Fintype κ] {S : Finset κ} :
    S ∈ singleSensorAdmissible κ ↔ S.card = 1 := by
  simp [singleSensorAdmissible]

/-- Extended-real sensor cost equal to $0$ when $|S| = 1$ and $+\infty$ otherwise. -/
def exactlyOneSensorCost (S : Finset κ) : ℝ≥0∞ :=
  if S.card = 1 then 0 else ∞

lemma exactlyOneSensorCost_def (S : Finset κ) :
    exactlyOneSensorCost S = if S.card = 1 then 0 else ∞ := by rfl

@[simp, grind =]
lemma exactlyOneSensorCost_lt_top_iff [Fintype κ] {S : Finset κ} :
    exactlyOneSensorCost S < ∞ ↔ S ∈ singleSensorAdmissible κ := by
  by_cases h : S.card = 1 <;> simp [exactlyOneSensorCost_def, h]

end StageCosts

section PoliciesAndDiscountedCost

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Closed-loop error covariance trajectory $P_0, P_1, \dots$ generated by a stationary policy
$\pi : M_n(\mathbb{R}) \to \mathrm{Finset}(\kappa)$ via $P_{t+1} = f(P_t, \pi(P_t))$. -/
noncomputable def covTrajectory (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ)
    (π : Matrix ι ι ℝ → Finset κ) (P₀ : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => P₀
  | t + 1 =>
    let Pt := covTrajectory A W C V π P₀ t
    covUpdate A W C V Pt (π Pt)

@[simp, grind =]
lemma covTrajectory_zero (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ)
    (π : Matrix ι ι ℝ → Finset κ) (P₀ : Matrix ι ι ℝ) :
    covTrajectory A W C V π P₀ 0 = P₀ := by rfl

@[simp, grind =]
lemma covTrajectory_succ (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ)
    (π : Matrix ι ι ℝ → Finset κ) (P₀ : Matrix ι ι ℝ) (t : ℕ) :
    covTrajectory A W C V π P₀ (t + 1) =
      covUpdate A W C V (covTrajectory A W C V π P₀ t) (π (covTrajectory A W C V π P₀ t)) := by rfl

/-- Infinite-horizon discounted cost $\sum_{t=0}^\infty \beta^t c(P_t, \pi(P_t))$ of a stationary
policy $\pi$ starting from initial covariance $P_0$. -/
noncomputable def discountedCost (g : Finset κ → ℝ) (β : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (π : Matrix ι ι ℝ → Finset κ)
    (P₀ : Matrix ι ι ℝ) : ℝ :=
  ∑' t : ℕ, β ^ t * stageCost g (covTrajectory A W C V π P₀ t) (π (covTrajectory A W C V π P₀ t))

lemma discountedCost_def (g : Finset κ → ℝ) (β : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (π : Matrix ι ι ℝ → Finset κ)
    (P₀ : Matrix ι ι ℝ) :
    discountedCost g β A W C V π P₀ =
      ∑' t : ℕ, β ^ t *
        stageCost g (covTrajectory A W C V π P₀ t) (π (covTrajectory A W C V π P₀ t)) := by rfl

/-- A stationary policy $\pi$ belongs to $\Pi(\gamma)$ (with admissible sensor family `admissible`)
if for every $P \in \mathbb{S}_+^n(\gamma)$, $\pi(P) \in \mathrm{admissible}$ and
$f(P, \pi(P)) \in \mathbb{S}_+^n(\gamma)$. -/
def IsInvariantPolicy (admissible : Finset (Finset κ)) (γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (π : Matrix ι ι ℝ → Finset κ) : Prop :=
  ∀ P ∈ traceBoundedPSD ι γ, π P ∈ admissible ∧ covUpdate A W C V P (π P) ∈ traceBoundedPSD ι γ

lemma isInvariantPolicy_def (admissible : Finset (Finset κ)) (γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (π : Matrix ι ι ℝ → Finset κ) :
    IsInvariantPolicy admissible γ A W C V π =
      ∀ P ∈ traceBoundedPSD ι γ,
        π P ∈ admissible ∧ covUpdate A W C V P (π P) ∈ traceBoundedPSD ι γ := by rfl

@[simp, grind =]
lemma isInvariantPolicy_iff {admissible : Finset (Finset κ)} {γ : ℝ} {A W : Matrix ι ι ℝ}
    {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} {π : Matrix ι ι ℝ → Finset κ} :
    IsInvariantPolicy admissible γ A W C V π ↔
      ∀ P ∈ traceBoundedPSD ι γ,
        π P ∈ admissible ∧ covUpdate A W C V P (π P) ∈ traceBoundedPSD ι γ := by rfl

/-- The set $\Pi(\gamma)$ of stationary policies rendering $\mathbb{S}_+^n(\gamma)$ forward
invariant using admissible sensor subsets. -/
def invariantPolicies (admissible : Finset (Finset κ)) (γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) : Set (Matrix ι ι ℝ → Finset κ) :=
  {π | IsInvariantPolicy admissible γ A W C V π}

@[simp, grind =]
lemma mem_invariantPolicies_iff {admissible : Finset (Finset κ)} {γ : ℝ} {A W : Matrix ι ι ℝ}
    {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} {π : Matrix ι ι ℝ → Finset κ} :
    π ∈ invariantPolicies admissible γ A W C V ↔ IsInvariantPolicy admissible γ A W C V π := by rfl

/-- Under an invariant policy $\pi \in \Pi(\gamma)$, any trajectory starting in
$\mathbb{S}_+^n(\gamma)$ stays in $\mathbb{S}_+^n(\gamma)$ for all $t \ge 0$. -/
theorem covTrajectory_mem_traceBoundedPSD {admissible : Finset (Finset κ)} {γ : ℝ}
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} {π : Matrix ι ι ℝ → Finset κ}
    {P₀ : Matrix ι ι ℝ} (hπ : IsInvariantPolicy admissible γ A W C V π)
    (hP₀ : P₀ ∈ traceBoundedPSD ι γ) (t : ℕ) :
    covTrajectory A W C V π P₀ t ∈ traceBoundedPSD ι γ := by
  induction t with
  | zero => exact hP₀
  | succ t ih => exact (isInvariantPolicy_iff.mp hπ _ ih).2

/-- Absolute summability of the discounted stage-cost series $\sum_{t=0}^\infty \beta^t c(P_t, S_t)$
for every $\pi \in \Pi(\gamma)$, $P_0 \in \mathbb{S}_+^n(\gamma)$, and $0 \le \beta < 1$. -/
theorem summable_discountedStageCost {admissible : Finset (Finset κ)} {γ β : ℝ}
    (g : Finset κ → ℝ) {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ}
    {π : Matrix ι ι ℝ → Finset κ} {P₀ : Matrix ι ι ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hπ : IsInvariantPolicy admissible γ A W C V π)
    (hP₀ : P₀ ∈ traceBoundedPSD ι γ) :
    Summable fun t : ℕ ↦
      β ^ t * stageCost g (covTrajectory A W C V π P₀ t) (π (covTrajectory A W C V π P₀ t)) := by
  have hadm_ne : admissible.Nonempty := ⟨π P₀, (isInvariantPolicy_iff.mp hπ P₀ hP₀).1⟩
  let gmax : ℝ := admissible.sup' hadm_ne fun S ↦ |g S|
  have hM_summable : Summable fun t : ℕ ↦ (|γ| + gmax) * β ^ t :=
    (summable_geometric_of_lt_one hβ₀ hβ₁).mul_left (|γ| + gmax)
  refine Summable.of_norm_bounded hM_summable fun t ↦ ?_
  have ht := mem_traceBoundedPSD_iff.mp (covTrajectory_mem_traceBoundedPSD hπ hP₀ t)
  have hπt : π (covTrajectory A W C V π P₀ t) ∈ admissible :=
    (isInvariantPolicy_iff.mp hπ _ (mem_traceBoundedPSD_iff.mpr ht)).1
  have htr_nonneg : 0 ≤ (covTrajectory A W C V π P₀ t).trace := ht.1.trace_nonneg
  have htr_abs : |(covTrajectory A W C V π P₀ t).trace| ≤ |γ| := by
    rw [abs_of_nonneg htr_nonneg]
    exact ht.2.trans (le_abs_self γ)
  have hg_abs : |g (π (covTrajectory A W C V π P₀ t))| ≤ gmax :=
    Finset.le_sup' (fun S ↦ |g S|) hπt
  have hst : |stageCost g (covTrajectory A W C V π P₀ t) (π (covTrajectory A W C V π P₀ t))| ≤
      |γ| + gmax := by
    rw [stageCost_apply]
    exact (abs_add_le _ _).trans (add_le_add htr_abs hg_abs)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
  exact mul_le_mul_of_nonneg_right hst (pow_nonneg hβ₀ t)

/-- Existence of a stationary policy rendering $\mathbb{S}_+^n(\gamma)$ forward invariant:
the invariant policy set $\Pi(\gamma)$ is nonempty. -/
def HasInvariantPolicy (admissible : Finset (Finset κ)) (γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) : Prop :=
  (invariantPolicies admissible γ A W C V).Nonempty

lemma hasInvariantPolicy_def (admissible : Finset (Finset κ)) (γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) :
    HasInvariantPolicy admissible γ A W C V =
      (invariantPolicies admissible γ A W C V).Nonempty := by rfl

/-- Pointwise characterization of Assumption 1: $\Pi(\gamma)$ is nonempty (given nonempty
`admissible`) if and only if every $P \in \mathbb{S}_+^n(\gamma)$ admits at least one admissible
sensor subset $S$ with $f(P, S) \in \mathbb{S}_+^n(\gamma)$. -/
theorem hasInvariantPolicy_iff {admissible : Finset (Finset κ)} (hadm : admissible.Nonempty)
    {γ : ℝ} {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} :
    HasInvariantPolicy admissible γ A W C V ↔
      ∀ P ∈ traceBoundedPSD ι γ,
        ∃ S ∈ admissible, covUpdate A W C V P S ∈ traceBoundedPSD ι γ := by
  classical
  rw [hasInvariantPolicy_def]
  constructor
  · rintro ⟨π, hπ⟩ P hP
    rw [mem_invariantPolicies_iff, isInvariantPolicy_iff] at hπ
    exact ⟨π P, (hπ P hP).1, (hπ P hP).2⟩
  · intro h
    obtain ⟨S₀, _⟩ := hadm
    refine ⟨fun P ↦ if hP : P ∈ traceBoundedPSD ι γ then (h P hP).choose else S₀, ?_⟩
    rw [mem_invariantPolicies_iff, isInvariantPolicy_iff]
    intro P hP
    simp only [hP, ↓reduceDIte]
    exact (h P hP).choose_spec

/-- Existence of a finite trace bound $\gamma \ge 0$ satisfying Assumption 1 whenever
$A^\top A \preceq \rho I$ with $0 \le \rho < 1$, $W \succ 0$, $V \succ 0$, and `admissible` is
nonempty (in fact every constant admissible policy keeps $\mathbb{S}_+^n(\gamma)$ invariant). -/
theorem exists_hasInvariantPolicy_of_contraction {admissible : Finset (Finset κ)}
    (hadm : admissible.Nonempty) {A W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ}
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hA : (ρ • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef) (hW : W.PosDef) (hV : V.PosDef) :
    ∃ γ : ℝ, 0 ≤ γ ∧ HasInvariantPolicy admissible γ A W C V := by
  obtain ⟨S₀, hS₀⟩ := hadm
  let γ : ℝ := W.trace / (1 - ρ)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hγ : 0 ≤ γ := div_nonneg hW.posSemidef.trace_nonneg h1ρ.le
  refine ⟨γ, hγ, ?_⟩
  rw [hasInvariantPolicy_def]
  refine ⟨fun _ ↦ S₀, ?_⟩
  rw [mem_invariantPolicies_iff, isInvariantPolicy_iff]
  intro P hP
  rw [mem_traceBoundedPSD_iff] at hP
  refine ⟨hS₀, mem_traceBoundedPSD_iff.mpr ⟨posSemidef_covUpdate A C hW hV hP.1 S₀, ?_⟩⟩
  have hle_prior : (covUpdate A W C V P S₀).trace ≤ (A * P * Aᵀ + W).trace :=
    trace_le_of_posSemidef_sub (posSemidef_prior_sub_covUpdate A C hW hV hP.1 S₀)
  have hconj : (A * P * Aᵀ).trace ≤ ρ * P.trace :=
    trace_conj_le_of_transpose_mul_self_le hA hP.1
  have hρP : ρ * P.trace ≤ ρ * γ := mul_le_mul_of_nonneg_left hP.2 hρ₀
  have hγ_eq : ρ * γ + W.trace = γ := by
    dsimp only [γ]
    field_simp [h1ρ.ne']
    ring
  rw [Matrix.trace_add] at hle_prior
  linarith

end PoliciesAndDiscountedCost

end Papers.arxiv_2012_12842
