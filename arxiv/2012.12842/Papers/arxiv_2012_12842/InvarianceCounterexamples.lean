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

public import Papers.arxiv_2012_12842.MatrixBounds
public import Papers.arxiv_2012_12842.SuboptimalityBounds
public import Papers.arxiv_2012_12842.ValueIteration

import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Invariance, Quantizer, and Upper-Bellman Counterexamples

Explicit real-matrix counterexamples on the canonical Kalman covariance update, mesh quantizer,
and Bellman value-iteration carriers isolating exact hypothesis boundaries in `arXiv:2012.12842v1`:

1. Schur stability of $A$ without $\|A\|_2 < 1$ fails forward invariance of $\mathbb{S}_+^2(\gamma)$
   under the empty sensor policy $S = \emptyset$ (`counterexample_schurStable_empty_invariance`).
2. The literal $\Theta(f(P, S))$ fixed-point equation contradicts the Banach fixed point
   $\hat{J}^*$ of $\hat{T}$ (`counterexample_literal_upper_bellman_eq`).
3. Mesh membership $\Omega(f(P, S)) \in \mathbb{M}(\gamma)$ can fail for observable Schur-stable
   systems satisfying `HasOmegaInvariantSensor` (`counterexample_literal_assumption2_mesh`).
4. Existential $\Omega$-invariance without uniform $\Omega$-invariance allows the Bellman defect
   and value-function gap to exceed the Theorem 1 bound
   (`counterexample_existential_invariance_prop5_and_theorem1`).
5. Trace-minimal mesh upper bounds $\Theta'(P)$ need not satisfy $\Theta'(P) \preceq \Theta(P)$
   (`counterexample_remark1_thetaPrime_le_theta`).
6. Strict slope inequality $L_k < 1 / (1 - \beta)$ fails at $\beta = 0$
   (`counterexample_prop4_strict_slope_beta_zero`).

## Source correspondence

- `ACC_extended_version.tex` (`arXiv:2012.12842v1`):
  - Section II (L218–219): `counterexample_schurStable_empty_invariance`.
  - Section IV.B, Remark 1 (L350–354): `counterexample_remark1_thetaPrime_le_theta`.
  - Section V, Eq. `\ref{eq:bellman_j_hat}` (L466) and Prop. 2(iii)–(iv) (`\label{prop2}`,
    L495–498): `counterexample_literal_upper_bellman_eq`.
  - Section V.A, Assumption 2 (`\label{asmp2}`, L474–477), Prop. 5 (`\label{prop:l_ub}`,
    L681–688), and Theorem 1 (`\label{theo:main}`, L767–775):
    `counterexample_literal_assumption2_mesh`,
    `counterexample_existential_invariance_prop5_and_theorem1`.
  - Section V.C, L626: `counterexample_prop4_strict_slope_beta_zero`.

## Formalization notes

- Genuine-carrier counterexamples accompanying `README.md#formalization-notes` for:
  1. Schur stability vs. $\|A\|_2 < 1$ for $S = \emptyset$ invariance of $\mathbb{S}_+^n(\gamma)$
     (Section II, L218–219);
  2. Literal $\Theta(f(P, S))$ in Eq. (20) (Section V, L466);
  3. Literal $\Omega(f(P, S)) \in \mathbb{M}(\gamma)$ in Assumption 2 (Section V.A, L476) and
     existential vs. uniform $\Omega$-invariance in Propositions 4–6 and Theorem 1;
  4. $\Theta'(P) \preceq \Theta(P)$ for non-unique trace minimizers at $n = 2$ (Remark 1, L354);
  5. Boundary case $\beta = 0$ for strict $L_k < 1 / (1 - \beta)$ (Section V.C, L626).
-/

public section

open Filter Matrix
open scoped MatrixOrder Topology

namespace Papers.arxiv_2012_12842

/-! ### Private matrix and value-iteration helpers -/

private lemma fin1_set_univ_of_ne_empty {S : Finset (Fin 1)} (hS : S ≠ ∅) : S = Finset.univ := by
  ext i; rw [Subsingleton.elim i 0]; refine ⟨fun _ ↦ Finset.mem_univ 0, fun _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS; rwa [Subsingleton.elim x 0] at hx

private lemma matrix_fin1_ext {M N : Matrix (Fin 1) (Fin 1) ℝ} (h : M 0 0 = N 0 0) : M = N := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]

private lemma inv_fin1_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = Matrix.of ![![a⁻¹]] :=
  Matrix.inv_eq_right_inv (matrix_fin1_ext (by simp [Matrix.mul_apply, mul_inv_cancel₀ ha]))

private lemma sensorInfoMatrix_univ {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ ι ℝ) {V Vinv : Matrix κ κ ℝ} (hV : V * Vinv = 1) :
    sensorInfoMatrix C V Finset.univ = Cᵀ * Vinv * C := by
  let e : (Finset.univ : Finset κ) ≃ κ := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hVinv : (noiseSubmatrix V (Finset.univ : Finset κ))⁻¹ = Vinv.submatrix e e := by
    refine Matrix.inv_eq_right_inv ?_; ext i j
    have hsum : (noiseSubmatrix V Finset.univ * Vinv.submatrix e e) i j =
        ∑ k : (Finset.univ : Finset κ), V (e i) (e k) * Vinv (e k) (e j) := by
      simp [noiseSubmatrix_def, Matrix.mul_apply, e]
    rw [hsum, Fintype.sum_equiv e _ (fun k ↦ V (e i) k * Vinv k (e j)) (fun _ ↦ rfl)]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq] using
      congrFun (congrFun hV (e i)) (e j)
  rw [sensorInfoMatrix_def, hVinv]; ext i j
  simp only [sensorSubmatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, e]
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Equiv.sum_comp e]; rfl

private lemma modifiedOptimalValFun_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] {admissible : Finset (Finset κ)} {ε γ : ℝ} (hε : 0 < ε)
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} (hW : W.PosDef) (hV : V.PosDef)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) {g : Finset κ → ℝ}
    (hg : ∀ S ∈ admissible, 0 ≤ g S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (Q : traceBoundedPSD ι γ) :
    0 ≤ modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ Q := by
  simpa using le_modifiedOptimalValFun_of_le hε hW hV hAsmp2 g hβ₀ hβ₁
    (L := constBoundedValFun 0) (fun P ↦ by
      refine le_modifiedBellmanOp hε hW hV hAsmp2 g β (constBoundedValFun 0) P fun S hS _ ↦ ?_
      simp only [constBoundedValFun_apply, mul_zero, add_zero, stageCost_apply]
      linarith [(mem_traceBoundedPSD_iff.mp P.2).1.trace_nonneg, hg S hS]) Q

private lemma roundNearest_eq_of_bounds {x : ℝ} {k : ℤ}
    (hlo : (k : ℝ) ≤ x + 1 / 2) (hhi : x + 1 / 2 < (k : ℝ) + 1) : roundNearest x = k := by
  rw [roundNearest_def, Int.floor_eq_iff]; exact ⟨hlo, hhi⟩

private lemma posSemidef_fin2_of_symm {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hdet : b ^ 2 ≤ a * d) :
    (Matrix.of ![![a, b], ![b, d]] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  (Matrix.posSemidef_fin_two_ofReal_iff a b d).mpr ⟨ha, hd, hdet⟩

private lemma isSchurStable_upperTri_fin2 (c : ℝ) :
    (Matrix.of ![![0, c], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable :=
  IsNilpotent.isSchurStable ⟨2, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-! ### 1. Schur stability vs. Euclidean contraction for empty-sensor invariance -/

/-- Nilpotent Schur-stable counterexample ($A^2 = 0$) on $2 \times 2$ real matrices showing that
Schur stability of $A$ does not ensure a finite trace bound $\gamma \ge 0$ for which
$\mathbb{S}_+^2(\gamma)$ is forward invariant under $S = \emptyset$ (`admissible = {∅}`): for
every $\gamma \ge 0$, either $f(0, \emptyset) = I_2 \notin \mathbb{S}_+^2(\gamma)$ ($\gamma < 2$)
or $P = \mathrm{diag}(0, \gamma) \in \mathbb{S}_+^2(\gamma)$ maps to
$\mathrm{Tr}(f(P, \emptyset)) = 4\gamma + 2 > \gamma$ ($\gamma \ge 2$). -/
theorem counterexample_schurStable_empty_invariance :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 0
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let admissible : Finset (Finset (Fin 2)) := {∅}
    A.IsSchurStable ∧ W.PosDef ∧ V.PosDef ∧
      ∀ γ : ℝ, 0 ≤ γ → ¬ HasInvariantPolicy admissible γ A W C V := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
  have hW : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨isSchurStable_upperTri_fin2 2, hW, hW, fun γ hγ hInv ↦ ?_⟩
  have hpt := (hasInvariantPolicy_iff (Finset.singleton_nonempty (∅ : Finset (Fin 2)))).mp hInv
  by_cases hγ2 : γ < 2
  · obtain ⟨S, hS, hmem⟩ := hpt 0 (zero_mem_traceBoundedPSD hγ)
    rw [Finset.mem_singleton.mp hS, covUpdate_empty A (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 hW
      Matrix.PosSemidef.zero] at hmem
    have htr := (mem_traceBoundedPSD_iff.mp hmem).2
    simp [Matrix.trace_one] at htr
    linarith
  · push Not at hγ2
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, γ]
    have hP_mem : P ∈ traceBoundedPSD (Fin 2) γ :=
      mem_traceBoundedPSD_iff.mpr ⟨Matrix.PosSemidef.diagonal fun i ↦ by
        fin_cases i
        · exact le_rfl
        · exact hγ, by simp [P]⟩
    obtain ⟨S, hS, hmem⟩ := hpt P hP_mem
    rw [Finset.mem_singleton.mp hS, covUpdate_empty A (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 hW
      (mem_traceBoundedPSD_iff.mp hP_mem).1] at hmem
    have hnext : A * P * Aᵀ + 1 = Matrix.diagonal ![4 * γ + 1, 1] := by
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]); ring
    have htr := (mem_traceBoundedPSD_iff.mp hmem).2
    rw [hnext, Matrix.trace_diagonal, Fin.sum_univ_two] at htr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htr
    linarith

/-! ### 2. Literal upper Bellman equation vs. Banach limit of $\hat{T}$ -/

/-- Counterexample on $1 \times 1$ real matrices showing that the unique fixed point $\hat{J}^*$
of the upper Bellman operator evaluates to $3$ at $P_0 = 0$, whereas substituting
$\Theta(f(P_0, S))$ in place of $\Omega(f(P_0, S))$ yields $5/2 \ne 3$, even when
$\Omega(f(P, S)) \in \mathbb{M}(\gamma)$ holds on all of $\mathbb{S}_+^1(\gamma)$. -/
theorem counterexample_literal_upper_bellman_eq :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let g : Finset (Fin 1) → ℝ := fun _ ↦ 0
    let admissible : Finset (Finset (Fin 1)) := {∅}
    let β : ℝ := 1 / 2
    let ε : ℝ := 1
    let γ : ℝ := 10
    A.IsSchurStable ∧ W.PosDef ∧ V.PosDef ∧ 0 < ε ∧ 0 ≤ β ∧ β < 1 ∧ 0 ≤ γ ∧
      (∀ P ∈ traceBoundedPSD (Fin 1) γ, ∃ S ∈ admissible,
        operatorOmega ε (covUpdate A W C V P S) ∈ traceBoundedMesh (Fin 1) ε γ) ∧
      ∃ (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
        (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P₀ : traceBoundedPSD (Fin 1) γ)
        (hΘ : quantizerTheta ε (covUpdate A W C V P₀.1 ∅) ∈ traceBoundedPSD (Fin 1) γ),
        upperOptimalValFun hAsmp2 g hβ₀ hβ₁ P₀ = 3 ∧
        stageCost g P₀.1 ∅ +
            β * upperOptimalValFun hAsmp2 g hβ₀ hβ₁
              ⟨quantizerTheta ε (covUpdate A W C V P₀.1 ∅), hΘ⟩ = 5 / 2 ∧
        upperOptimalValFun hAsmp2 g hβ₀ hβ₁ P₀ ≠
          stageCost g P₀.1 ∅ +
            β * upperOptimalValFun hAsmp2 g hβ₀ hβ₁
              ⟨quantizerTheta ε (covUpdate A W C V P₀.1 ∅), hΘ⟩ := by
  dsimp only
  have hW : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hcov_one : ∀ P : Matrix (Fin 1) (Fin 1) ℝ, P.PosSemidef →
      covUpdate 0 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 P ∅ = 1 := fun P hP ↦ by
    rw [covUpdate_empty 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 hW hP]; simp
  have hΩ_one : operatorOmega 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) = (3 : ℝ) • 1 :=
    matrix_fin1_ext (by simp [operatorOmega_apply]; norm_num)
  have hΘ_one : quantizerTheta 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) = (2 : ℝ) • 1 :=
    matrix_fin1_ext (by
      simp only [quantizerTheta_apply, ↓reduceIte, Fintype.card_fin, Nat.cast_one, inv_one,
        one_mul, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, roundNearest_intCast 1]; norm_num)
  have h3_mesh : (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ traceBoundedMesh (Fin 1) 1 10 := by
    rw [mem_traceBoundedMesh_iff, mem_covMesh_iff]
    have heq : (Matrix.of ![![(3 : ℤ)]] : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
        (3 : ℝ) • 1 := matrix_fin1_ext (by simp)
    exact ⟨⟨Matrix.of ![![(3 : ℤ)]], heq ▸ Matrix.PosSemidef.one.smul (by norm_num),
      matrix_fin1_ext (by simp)⟩, by simp [Matrix.trace]; norm_num⟩
  have hlit : ∀ P ∈ traceBoundedPSD (Fin 1) 10, ∃ S ∈ ({∅} : Finset (Finset (Fin 1))),
      operatorOmega 1 (covUpdate 0 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 P S) ∈
        traceBoundedMesh (Fin 1) 1 10 := fun P hP ↦
    ⟨∅, Finset.mem_singleton_self ∅,
      by rw [hcov_one P (mem_traceBoundedPSD_iff.mp hP).1, hΩ_one]; exact h3_mesh⟩
  have hAsmp2 : HasOmegaInvariantSensor ({∅} : Finset (Finset (Fin 1))) 1 10 0 1
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 := hasOmegaInvariantSensor_iff.mpr fun P hP ↦
    let ⟨S, hS, hm⟩ := hlit P hP; ⟨S, hS, traceBoundedMesh_subset_traceBoundedPSD zero_lt_one hm⟩
  let P₀ : traceBoundedPSD (Fin 1) 10 := ⟨0, zero_mem_traceBoundedPSD (by norm_num)⟩
  have hΘ : quantizerTheta 1 (covUpdate 0 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 P₀.1 ∅) ∈
      traceBoundedPSD (Fin 1) 10 := by
    rw [hcov_one P₀.1 Matrix.PosSemidef.zero, hΘ_one, mem_traceBoundedPSD_iff]
    exact ⟨Matrix.PosSemidef.one.smul (by norm_num), by simp [Matrix.trace]; norm_num⟩
  let Jcand : BoundedValFun (Fin 1) 10 :=
    mkBoundedValFun (fun P ↦ P.1.trace + 3) (C := 13) fun P ↦ by
      have hPm := mem_traceBoundedPSD_iff.mp P.2
      rw [abs_of_nonneg (by linarith [hPm.1.trace_nonneg])]; linarith [hPm.2]
  have hfix : upperBellmanOp hAsmp2 (fun _ ↦ 0) (1 / 2) Jcand = Jcand := by
    have h3tr : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace = 3 := by
      simp [Matrix.trace]
    ext P; apply le_antisymm
    · have hΩP : operatorOmega 1 (covUpdate 0 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 P.1 ∅) ∈
          traceBoundedPSD (Fin 1) 10 := by
        rw [hcov_one P.1 (mem_traceBoundedPSD_iff.mp P.2).1, hΩ_one]
        exact traceBoundedMesh_subset_traceBoundedPSD zero_lt_one h3_mesh
      refine (upperBellmanOp_le hAsmp2 (fun _ ↦ 0) (1 / 2) Jcand P
        (Finset.mem_singleton_self ∅) hΩP).trans ?_
      simp only [Jcand, mkBoundedValFun_apply, stageCost_apply, add_zero]
      rw [hcov_one P.1 (mem_traceBoundedPSD_iff.mp P.2).1, hΩ_one, h3tr]; linarith
    · refine le_upperBellmanOp hAsmp2 (fun _ ↦ 0) (1 / 2) Jcand P fun S hS _ ↦ ?_
      rcases Finset.mem_singleton.mp hS with rfl
      simp only [Jcand, mkBoundedValFun_apply, stageCost_apply, add_zero]
      rw [hcov_one P.1 (mem_traceBoundedPSD_iff.mp P.2).1, hΩ_one, h3tr]; linarith
  have hβ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hJeq := (eq_upperOptimalValFun_of_fixedPoint hAsmp2 (fun _ ↦ 0) hβ₀ hβ₁ hfix).symm
  have hval_P₀ : upperOptimalValFun hAsmp2 (fun _ ↦ 0) hβ₀ hβ₁ P₀ = 3 := by
    rw [hJeq]; simp [Jcand, P₀]
  have hval_rhs : stageCost (fun _ : Finset (Fin 1) ↦ (0 : ℝ)) P₀.1 ∅ + (1 / 2 : ℝ) *
      upperOptimalValFun hAsmp2 (fun _ ↦ 0) hβ₀ hβ₁
        ⟨quantizerTheta 1 (covUpdate 0 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 P₀.1 ∅), hΘ⟩ =
      5 / 2 := by
    rw [hJeq]; simp only [Jcand, mkBoundedValFun_apply, stageCost_apply, P₀, Matrix.trace_zero,
      add_zero, zero_add]
    rw [hcov_one 0 Matrix.PosSemidef.zero, hΘ_one]; simp [Matrix.trace]; norm_num
  exact ⟨Matrix.isSchurStable_zero, hW, hW, zero_lt_one, hβ₀, hβ₁, by norm_num,
    hlit, hAsmp2, hβ₀, hβ₁, P₀, hΘ, hval_P₀, hval_rhs, by linarith⟩

/-! ### 3. Literal mesh-valued $\Omega$-invariance and existential vs. uniform invariance -/

/-- Counterexample on $1 \times 1$ real matrices showing that an observable Schur-stable system
satisfying `HasOmegaInvariantSensor` need not satisfy the literal mesh membership
$\forall P \in \mathbb{S}_+^1(\gamma),\ \exists S,\ \Omega(f(P, S)) \in \mathbb{M}(\gamma)$,
because $\Omega(f(1, \emptyset)) = 13/4$ and $\Omega(f(1, \{0\})) = 23/9$ are non-integer for
$\epsilon = 1$. -/
theorem counterexample_literal_assumption2_mesh :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ε : ℝ := 1
    let γ : ℝ := 10
    A.IsSchurStable ∧ W.PosDef ∧ V.PosDef ∧ C ≠ 0 ∧
      HasOmegaInvariantSensor Finset.univ ε γ A W C V ∧
      ¬ (∀ P ∈ traceBoundedPSD (Fin 1) γ, ∃ S : Finset (Fin 1),
        operatorOmega ε (covUpdate A W C V P S) ∈ traceBoundedMesh (Fin 1) ε γ) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  have hW : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hC : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h; norm_num at h0
  have hAtA : ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Aᵀ * A).PosSemidef :=
    (matrix_fin1_ext (by simp [A]; norm_num) : (1 / 4 : ℝ) • 1 - Aᵀ * A = 0) ▸
      Matrix.PosSemidef.zero
  have hUnif : IsUniformOmegaInvariant (Finset.univ : Finset (Finset (Fin 1))) 1 10 A 1 1 1 :=
    isUniformOmegaInvariant_of_contraction (by norm_num) 1 (by norm_num) (by norm_num)
      hAtA hW hW (by simp [Matrix.trace]; norm_num)
  refine ⟨Matrix.isSchurStable_smul_one (by norm_num), hW, hW, hC,
    hUnif.hasOmegaInvariantSensor Finset.univ_nonempty, fun hlit ↦ ?_⟩
  obtain ⟨S, hmesh⟩ := hlit 1
    (mem_traceBoundedPSD_iff.mpr ⟨Matrix.PosSemidef.one, by simp [Matrix.trace]⟩)
  rw [mem_traceBoundedMesh_iff, mem_covMesh_iff] at hmesh
  rcases hmesh.1 with ⟨M, _, hM⟩
  have hentry := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X 0 0) hM
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, one_mul] at hentry
  by_cases hS : S = ∅
  · subst hS; rw [covUpdate_empty A 1 1 hW Matrix.PosSemidef.one] at hentry
    simp only [operatorOmega_apply, ↓reduceIte, Fintype.card_fin, Nat.cast_one, mul_one, A,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at hentry
    have : (3 : ℤ) < M 0 0 := by exact_mod_cast (by linarith : (3 : ℝ) < M 0 0)
    have : M 0 0 < (4 : ℤ) := by exact_mod_cast (by linarith : (M 0 0 : ℝ) < 4)
    omega
  · rw [fin1_set_univ_of_ne_empty hS] at hentry
    have hinfo : sensorInfoMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 Finset.univ = 1 := by
      rw [sensorInfoMatrix_univ (1 : Matrix (Fin 1) (Fin 1) ℝ) (mul_one 1)]; simp
    have hcov : covUpdate A 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 Finset.univ =
        Matrix.of ![![(5 / 9 : ℝ)]] := by
      rw [covUpdate_def, show A * 1 * Aᵀ + 1 = Matrix.of ![![(5 / 4 : ℝ)]] from
          matrix_fin1_ext (by simp [A]; norm_num), inv_fin1_of_ne_zero (by norm_num), hinfo,
        show (Matrix.of ![![(5 / 4 : ℝ)⁻¹]] : Matrix (Fin 1) (Fin 1) ℝ) + 1 =
          Matrix.of ![![(9 / 5 : ℝ)]] from matrix_fin1_ext (by simp; norm_num),
        inv_fin1_of_ne_zero (by norm_num)]
      exact matrix_fin1_ext (by simp)
    rw [hcov] at hentry
    simp only [operatorOmega_apply, ↓reduceIte, Fintype.card_fin, Nat.cast_one, mul_one,
      Matrix.of_apply, Matrix.cons_val_zero] at hentry
    have : (2 : ℤ) < M 0 0 := by exact_mod_cast (by linarith : (2 : ℝ) < M 0 0)
    have : M 0 0 < (3 : ℤ) := by exact_mod_cast (by linarith : (M 0 0 : ℝ) < 3)
    omega

/-- Counterexample on $1 \times 1$ real matrices showing that existential $\Omega$-invariance
(`HasOmegaInvariantSensor`) and unit-rate perturbation gain boundedness (`IsUniformGainBounded`
with $\alpha = 1$), without uniform $\Omega$-invariance across all admissible sensor subsets,
allow both $(\hat{T}J_0)(0) - (TJ_0)(0) > 2 \epsilon n^2 / (1 - \beta)$ and
$\|J^* - \bar{J}^*\|_\infty > 2 \epsilon n^2 / (1 - \beta)^2$. -/
theorem counterexample_existential_invariance_prop5_and_theorem1 :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let admissible : Finset (Finset (Fin 1)) := Finset.univ
    let g : Finset (Fin 1) → ℝ := fun S ↦ if S.Nonempty then 100 else 0
    let β : ℝ := 1 / 2
    let ε : ℝ := 1
    let γ : ℝ := 5 / 2
    A.IsSchurStable ∧ W.PosDef ∧ V.PosDef ∧ 0 < ε ∧ 0 ≤ β ∧ β < 1 ∧ 0 ≤ γ ∧
      IsUniformGainBounded admissible 1 A W C V ∧
      ∃ (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
        (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
        (P₀ : traceBoundedPSD (Fin 1) γ),
        upperBellmanOp hAsmp2 g β (constBoundedValFun 0) P₀ -
            bellmanOp hadm
              (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
              g β (constBoundedValFun 0) P₀ >
          2 * ε * (Fintype.card (Fin 1) : ℝ) ^ 2 * (1 / (1 - β)) ∧
        ‖optimalValFun hadm
            (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
            g hβ₀ hβ₁ - modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁‖ >
          2 * ε * (Fintype.card (Fin 1) : ℝ) ^ 2 / (1 - β) ^ 2 := by
  dsimp only
  set W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  set C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  set g : Finset (Fin 1) → ℝ := fun S ↦ if S.Nonempty then 100 else 0
  have hW : W.PosDef := (matrix_fin1_ext (by simp [W]) : W = (2 : ℝ) • 1) ▸
    Matrix.PosDef.one.smul (by norm_num)
  have hV : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hε : (0 : ℝ) < 1 := zero_lt_one
  have hβ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hadm : (Finset.univ : Finset (Finset (Fin 1))).Nonempty := Finset.univ_nonempty
  have hcov_empty : ∀ P : Matrix (Fin 1) (Fin 1) ℝ, P.PosSemidef →
      covUpdate 0 W C 1 P ∅ = W := fun P hP ↦ by
    rw [covUpdate_empty 0 C 1 hW hP]; simp
  have hcov_univ : ∀ P : Matrix (Fin 1) (Fin 1) ℝ,
      covUpdate 0 W C 1 P Finset.univ = Matrix.of ![![(2 / 9 : ℝ)]] := fun P ↦ by
    have hinfo : sensorInfoMatrix C (1 : Matrix (Fin 1) (Fin 1) ℝ) Finset.univ =
        Matrix.of ![![(4 : ℝ)]] := by
      rw [sensorInfoMatrix_univ C (mul_one 1)]
      exact matrix_fin1_ext (by simp [C, Matrix.mul_apply]; norm_num)
    rw [covUpdate_def, show (0 : Matrix (Fin 1) (Fin 1) ℝ) * P * 0ᵀ + W = Matrix.of ![![2]] by
        simp [W], inv_fin1_of_ne_zero (by norm_num), hinfo,
      show (Matrix.of ![![(2 : ℝ)⁻¹]] : Matrix (Fin 1) (Fin 1) ℝ) + Matrix.of ![![4]] =
        Matrix.of ![![9 / 2]] from matrix_fin1_ext (by simp; norm_num),
      inv_fin1_of_ne_zero (by norm_num)]
    exact matrix_fin1_ext (by simp)
  have hAsmp2 : HasOmegaInvariantSensor Finset.univ 1 (5 / 2) 0 W C 1 :=
    hasOmegaInvariantSensor_iff.mpr fun P _ ↦ ⟨Finset.univ, Finset.mem_univ _, by
      rw [hcov_univ P, mem_traceBoundedPSD_iff]
      have heq : operatorOmega 1 (Matrix.of ![![(2 / 9 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ) =
          (20 / 9 : ℝ) • 1 := matrix_fin1_ext (by simp [operatorOmega_apply]; norm_num)
      rw [heq]
      exact ⟨Matrix.PosSemidef.one.smul (by norm_num), by simp [Matrix.trace]; norm_num⟩⟩
  let hAsmp1 := hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2
  let P₀ : traceBoundedPSD (Fin 1) (5 / 2) := ⟨0, zero_mem_traceBoundedPSD (by norm_num)⟩
  have hW_mem : W ∈ traceBoundedPSD (Fin 1) (5 / 2) :=
    mem_traceBoundedPSD_iff.mpr ⟨hW.posSemidef, by simp [Matrix.trace, W]; norm_num⟩
  have hΩW_not_mem : operatorOmega 1 W ∉ traceBoundedPSD (Fin 1) (5 / 2) := fun h ↦ by
    have htr := (mem_traceBoundedPSD_iff.mp h).2
    rw [trace_operatorOmega] at htr; simp [Matrix.trace, W] at htr; linarith
  have hΘW_not_mem : quantizerTheta 1 W ∉ traceBoundedPSD (Fin 1) (5 / 2) := fun h ↦ by
    have htr := (mem_traceBoundedPSD_iff.mp h).2
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, quantizerTheta_apply,
      ↓reduceIte, Fintype.card_fin, Nat.cast_one, one_mul, inv_one, W, Matrix.of_apply,
      Matrix.cons_val_zero] at htr
    rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, roundNearest_intCast 2] at htr; norm_num at htr
  have hS_cases : ∀ S : Finset (Fin 1), S = ∅ ∨ S = Finset.univ := fun S ↦
    (em (S = ∅)).imp_right fin1_set_univ_of_ne_empty
  refine ⟨Matrix.isSchurStable_zero, hW, hV, hε, hβ₀, hβ₁, by norm_num,
    isUniformGainBounded_zero_matrix Finset.univ (by norm_num) W C 1,
    hadm, hW, hV, hε, hβ₀, hβ₁, hAsmp2, P₀, ?_, ?_⟩
  · have hT0 : bellmanOp hadm hAsmp1 g (1 / 2) (constBoundedValFun 0) P₀ ≤ 0 :=
      (bellmanOp_le hadm hAsmp1 g (1 / 2) (constBoundedValFun 0) P₀ (Finset.mem_univ ∅)
        ((hcov_empty P₀.1 Matrix.PosSemidef.zero).symm ▸ hW_mem)).trans (by simp [P₀, g])
    have hThat0 : 100 ≤ upperBellmanOp hAsmp2 g (1 / 2) (constBoundedValFun 0) P₀ := by
      refine le_upperBellmanOp hAsmp2 g (1 / 2) (constBoundedValFun 0) P₀ fun S _ hΩS ↦ ?_
      rcases hS_cases S with rfl | rfl
      · rw [hcov_empty P₀.1 Matrix.PosSemidef.zero] at hΩS; exact (hΩW_not_mem hΩS).elim
      · simp [P₀, g]
    have : 2 * (1 : ℝ) * (Fintype.card (Fin 1) : ℝ) ^ 2 * (1 / (1 - 1 / 2)) = 4 := by norm_num
    linarith
  · have hπ_inv : IsInvariantPolicy Finset.univ (5 / 2) 0 W C 1 (fun _ ↦ ∅) :=
      isInvariantPolicy_iff.mpr fun P hP ↦ ⟨Finset.mem_univ ∅, by
        rw [hcov_empty P (mem_traceBoundedPSD_iff.mp hP).1]; exact hW_mem⟩
    have hJπ_W : policyValFun hπ_inv g hβ₀ hβ₁ ⟨W, hW_mem⟩ = 4 := by
      have h := policyValFun_eq hπ_inv g hβ₀ hβ₁ ⟨W, hW_mem⟩
      rw [show (⟨covUpdate 0 W C 1 W ∅, (isInvariantPolicy_iff.mp hπ_inv W hW_mem).2⟩ :
        traceBoundedPSD (Fin 1) (5 / 2)) = ⟨W, hW_mem⟩ from
        Subtype.ext (hcov_empty W hW.posSemidef)] at h
      have hg0 : g ∅ = 0 := by simp [g]
      have hWtr : W.trace = 2 := by simp [Matrix.trace, W]
      rw [stageCost_apply, hg0, hWtr] at h; linarith
    have hJπ_P₀ : policyValFun hπ_inv g hβ₀ hβ₁ P₀ = 2 := by
      have h := policyValFun_eq hπ_inv g hβ₀ hβ₁ P₀
      rw [show (⟨covUpdate 0 W C 1 P₀.1 ∅, (isInvariantPolicy_iff.mp hπ_inv P₀.1 P₀.2).2⟩ :
        traceBoundedPSD (Fin 1) (5 / 2)) = ⟨W, hW_mem⟩ from
        Subtype.ext (hcov_empty P₀.1 Matrix.PosSemidef.zero), hJπ_W] at h
      have hg0 : g ∅ = 0 := by simp [g]
      simp only [P₀, stageCost_apply, Matrix.trace_zero, hg0, zero_add] at h; linarith
    have hJstar_le :=
      (optimalValFun_le_policyValFun hadm hAsmp1 g hβ₀ hβ₁ hπ_inv P₀).trans_eq hJπ_P₀
    have hg0 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 1))), 0 ≤ g S := fun S _ ↦ by
      dsimp [g]; split_ifs <;> norm_num
    have hJbar_P₀ : 100 ≤ modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ P₀ := by
      rw [← modifiedBellmanOp_modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁]
      refine le_modifiedBellmanOp hε hW hV hAsmp2 g (1 / 2) _ P₀ fun S _ hΘS ↦ ?_
      rcases hS_cases S with rfl | rfl
      · rw [hcov_empty P₀.1 Matrix.PosSemidef.zero] at hΘS; exact (hΘW_not_mem hΘS).elim
      · have hnext := modifiedOptimalValFun_nonneg hε hW hV hAsmp2 hg0 hβ₀ hβ₁
          ⟨quantizerTheta 1 (covUpdate 0 W C 1 P₀.1 Finset.univ), hΘS⟩
        simp only [P₀, stageCost_apply, Matrix.trace_zero, zero_add, g, Finset.univ_nonempty,
          ↓reduceIte]
        linarith
    have habs := abs_sub_apply_le_norm (optimalValFun hadm hAsmp1 g hβ₀ hβ₁)
      (modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁) P₀
    have : 2 * (1 : ℝ) * (Fintype.card (Fin 1) : ℝ) ^ 2 / (1 - 1 / 2) ^ 2 = 8 := by norm_num
    linarith [(abs_le.mp habs).1]

/-! ### 4. Remark 1 trace-minimal quantizer $\Theta'(P) \preceq \Theta(P)$ and $\beta = 0$ slope -/

/-- Counterexample at $n = 2$ showing that a trace-minimal mesh upper bound
$Q' \in \arg\min_{Q \in \mathbb{M}} \{\mathrm{Tr}(Q) : Q \succeq P\}$ need not satisfy
$Q' \preceq \Theta(P)$: for $P = \begin{pmatrix} 2/5 & 51/100 \\ 51/100 & 33/50 \end{pmatrix}$,
$Q' = \mathrm{diag}(2, 1)$ achieves the minimum trace $3$, while
$\Theta(P) - Q' = \begin{pmatrix} 0 & 1 \\ 1 & 2 \end{pmatrix}$ is indefinite. -/
theorem counterexample_remark1_thetaPrime_le_theta :
    let ε : ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 / 5, 51 / 100], ![51 / 100, 33 / 50]]
    let Q' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    0 < ε ∧ P.PosSemidef ∧ Q' ∈ covMesh (Fin 2) ε ∧ (Q' - P).PosSemidef ∧
      (∀ Q ∈ covMesh (Fin 2) ε, (Q - P).PosSemidef → Q'.trace ≤ Q.trace) ∧
      ¬ (quantizerTheta ε P - Q').PosSemidef := by
  dsimp only
  set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 / 5, 51 / 100], ![51 / 100, 33 / 50]]
  set Q' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
  have hP_psd : P.PosSemidef := posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num)
  have hQ'_mesh : Q' ∈ covMesh (Fin 2) 1 := by
    rw [mem_covMesh_iff]
    have hM_eq : (Matrix.of ![![(2 : ℤ), 0], ![0, 1]]).map (Int.cast : ℤ → ℝ) = Q' := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q']
    refine ⟨Matrix.of ![![2, 0], ![0, 1]], ?_, by simp [hM_eq]⟩
    rw [hM_eq]
    exact posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num)
  have hQ'P_psd : (Q' - P).PosSemidef := by
    have heq : Q' - P = Matrix.of ![![8 / 5, -(51 / 100)], ![-(51 / 100), 17 / 50]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q', P] <;> norm_num
    exact heq ▸ posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num)
  have hmin : ∀ Q ∈ covMesh (Fin 2) 1, (Q - P).PosSemidef → Q'.trace ≤ Q.trace := by
    intro Q hQ hQP
    rw [mem_covMesh_iff] at hQ
    rcases hQ with ⟨M, _, rfl⟩
    simp only [one_smul] at hQP ⊢
    have h00 : 0 ≤ (M.map (Int.cast : ℤ → ℝ) - P) 0 0 := hQP.diag_nonneg
    have h11 : 0 ≤ (M.map (Int.cast : ℤ → ℝ) - P) 1 1 := hQP.diag_nonneg
    simp only [Matrix.sub_apply, Matrix.map_apply, P, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00 h11
    have hM00 : 1 ≤ M 0 0 := by
      have : (0 : ℤ) < M 0 0 := by exact_mod_cast (by linarith : (0 : ℝ) < (M 0 0 : ℝ))
      omega
    have hM11 : 1 ≤ M 1 1 := by
      have : (0 : ℤ) < M 1 1 := by exact_mod_cast (by linarith : (0 : ℝ) < (M 1 1 : ℝ))
      omega
    have hQ'tr : Q'.trace = 3 := by simp [Q', Matrix.trace_fin_two]; norm_num
    have hQtr : (M.map (Int.cast : ℤ → ℝ)).trace = ((M 0 0 + M 1 1 : ℤ) : ℝ) := by
      simp [Matrix.trace_fin_two]
    rw [hQ'tr, hQtr]
    by_contra! hlt
    have hsum : M 0 0 + M 1 1 ≤ 2 := by
      have : M 0 0 + M 1 1 < 3 := by exact_mod_cast hlt
      omega
    have h00_eq : M 0 0 = 1 := by omega
    have h11_eq : M 1 1 = 1 := by omega
    have hsym : (M.map (Int.cast : ℤ → ℝ) - P) 1 0 = (M.map (Int.cast : ℤ → ℝ) - P) 0 1 :=
      ((Matrix.isHermitian_iff_isSymm.mp hQP.isHermitian).apply 1 0).symm
    have hsym_mat : (M 1 0 : ℝ) = (M 0 1 : ℝ) := by
      simpa [P] using hsym
    have heq : M.map (Int.cast : ℤ → ℝ) - P =
        Matrix.of ![![3 / 5, (M 0 1 : ℝ) - 51 / 100], ![(M 0 1 : ℝ) - 51 / 100, 17 / 50]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, h00_eq, h11_eq, hsym_mat] <;> norm_num
    rw [heq] at hQP
    have hdet := (Matrix.posSemidef_fin_two_ofReal_iff (3 / 5) ((M 0 1 : ℝ) - 51 / 100)
      (17 / 50)).mp hQP |>.2.2
    rcases le_or_gt (M 0 1) 0 with hk | hk
    · have hk' : (M 0 1 : ℝ) ≤ 0 := by exact_mod_cast hk
      nlinarith
    · have hk' : (1 : ℝ) ≤ (M 0 1 : ℝ) := by exact_mod_cast hk
      nlinarith
  have hΘP : quantizerTheta 1 P = Matrix.of ![![2, 1], ![1, 3]] := by
    have h00 : roundNearest (P 0 0) = 0 :=
      roundNearest_eq_of_bounds (by simp [P]; norm_num) (by simp [P]; norm_num)
    have h01 : roundNearest (P 0 1) = 1 :=
      roundNearest_eq_of_bounds (by simp [P]; norm_num) (by simp [P]; norm_num)
    have h10 : roundNearest (P 1 0) = 1 :=
      roundNearest_eq_of_bounds (by simp [P]; norm_num) (by simp [P]; norm_num)
    have h11 : roundNearest (P 1 1) = 1 :=
      roundNearest_eq_of_bounds (by simp [P]; norm_num) (by simp [P]; norm_num)
    ext i j; fin_cases i <;> fin_cases j <;> simp [quantizerTheta_apply, h00, h01, h10, h11]
    norm_num
  refine ⟨zero_lt_one, hP_psd, hQ'_mesh, hQ'P_psd, hmin, fun hpsd ↦ ?_⟩
  have hdiff : quantizerTheta 1 P - Q' = Matrix.of ![![0, 1], ![1, 2]] := by
    rw [hΘP]; ext i j; fin_cases i <;> fin_cases j <;> simp [Q']; norm_num
  rw [hdiff] at hpsd
  have hdet := (hpsd.isHermitian.posSemidef_iff_trace_nonneg_and_det_nonneg.mp hpsd).2
  simp [Matrix.det_fin_two] at hdet
  norm_num at hdet

/-- Boundary sharpness for the strict slope inequality $L_k < 1 / (1 - \beta)$ in Section V.C:
at $\beta = 0$, $0 \le \beta < 1$ holds, yet `unitSlopeSeq 0 k = 1 = 1 / (1 - 0)` for all
$k \ge 1$. -/
theorem counterexample_prop4_strict_slope_beta_zero :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
      ∀ k : ℕ, 1 ≤ k → ¬ unitSlopeSeq 0 k < 1 / (1 - 0) := by
  refine ⟨le_rfl, zero_lt_one, fun k hk ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  simp [unitSlopeSeq_def]

end Papers.arxiv_2012_12842
