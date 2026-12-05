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
public import Papers.arxiv_2012_12842.ValueIteration

import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Perturbation Gain-Bound Counterexamples under Schur Stability and Non-Commuting Noise

Explicit $2 \times 2$ real-matrix counterexamples on the Kalman covariance update demonstrating
why Lemma 3(ii), Lemma 4, Proposition 4, and Theorem 1 require the perturbation gain condition
`IsPerturbationGainBounded` / `IsUniformGainBoundedOn` rather than Schur stability or
$\|A\|_2 < 1$ with arbitrary non-commuting $M, N \succ 0$:

1. Nilpotent Schur-stable matrix $A$ ($A^2 = 0$) violating the unconditioned trace inequality in
   Lemma 3(ii) (`counterexample_lemma3_part2_schurStable`).
2. Nilpotent Schur-stable matrix $A$ violating the unconditioned covariance update perturbation
   bound in Lemma 4 (`counterexample_lemma4_schurStable`).
3. Nilpotent Schur-stable matrix $A$ satisfying `IsUniformOmegaInvariant` yet violating the
   Theorem 1 suboptimality bound (`counterexample_theorem1_schurStable`).
4. Scalar strict contraction $A = \frac{9}{10} I_2$ ($\|A\|_2 < 1$) with non-commuting
   $M, N \succ 0$ violating both Lemma 3(ii) and Lemma 4
   (`counterexample_lemma3_and_lemma4_noncommuting_contraction`).

## Source correspondence

- `ACC_extended_version.tex` (`arXiv:2012.12842v1`):
  - Appendix A, Lemma 3(ii) (`\label{lem:matrixinversion}`, L978–982), Lemma 4
    (`\label{lem:f_ub}`, L1036–1041), Proposition 4 (`\label{prop:ub}`, L628–631), and Theorem 1
    (`\label{theo:main}`, L767–775).

## Formalization notes

- Genuine-carrier counterexamples accompanying `README.md#formalization-notes` showing that
  the unconditioned trace perturbation bound in Lemma 3(ii) (L978–981), Lemma 4 (L1038–1040),
  and Theorem 1 (L767–775) fails under Schur stability alone and under $\|A\|_2 < 1$ when $M$ and
  $N$ do not commute.
-/

public section

open Filter Matrix
open scoped MatrixOrder Topology

namespace Papers.arxiv_2012_12842

/-! ### Private $2 \times 2$ real matrix helpers -/

private lemma roundNearest_eq_of_bounds {x : ℝ} {k : ℤ}
    (hlo : (k : ℝ) ≤ x + 1 / 2) (hhi : x + 1 / 2 < (k : ℝ) + 1) : roundNearest x = k := by
  rw [roundNearest_def, Int.floor_eq_iff]; exact ⟨hlo, hhi⟩

private lemma posSemidef_fin2_of_symm {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hdet : b ^ 2 ≤ a * d) :
    (Matrix.of ![![a, b], ![b, d]] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  (Matrix.posSemidef_fin_two_ofReal_iff a b d).mpr ⟨ha, hd, hdet⟩

private lemma posDef_fin2_of_symm {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (Matrix.of ![![a, b], ![b, d]] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  let δ : ℝ := min (a / 2) ((a * d - b ^ 2) / (2 * (a + d + 1)))
  have hd : 0 < d := by nlinarith [sq_nonneg b]
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hdet (by positivity))
  have hsub : (Matrix.of ![![a, b], ![b, d]] -
      δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    have heq : Matrix.of ![![a, b], ![b, d]] - δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![a - δ, b], ![b, d - δ]] := by ext i j; fin_cases i <;> fin_cases j <;> simp
    have hδ1 : δ ≤ a / 2 := min_le_left _ _
    have hδ2 : δ * (2 * (a + d + 1)) ≤ a * d - b ^ 2 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    exact heq ▸ posSemidef_fin2_of_symm (by linarith) (by nlinarith) (by nlinarith [sq_nonneg δ])
  exact Matrix.posDef_of_posDef_of_posSemidef_sub (Matrix.PosDef.one.smul hδ) hsub

private lemma inv_fin2_of_det_ne_zero {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (Matrix.of ![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      Matrix.of ![![d / (a * d - b * c), -b / (a * d - b * c)],
        ![-c / (a * d - b * c), a / (a * d - b * c)]] := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
  · rw [show a * (d / (a * d - b * c)) + b * (-c / (a * d - b * c)) =
      (a * d - b * c) / (a * d - b * c) by ring, div_self hdet]
  · ring
  · ring
  · rw [show c * (-b / (a * d - b * c)) + d * (a / (a * d - b * c)) =
      (a * d - b * c) / (a * d - b * c) by ring, div_self hdet]

private lemma inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, hd, Matrix.one_apply]

private lemma inv_smul_one_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
  Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ hc, one_smul])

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

private lemma quantizerTheta_one_fin2 (P : Matrix (Fin 2) (Fin 2) ℝ) {k₀₀ k₀₁ k₁₀ k₁₁ : ℤ}
    (h00 : roundNearest (P 0 0) = k₀₀) (h01 : roundNearest (P 0 1) = k₀₁)
    (h10 : roundNearest (P 1 0) = k₁₀) (h11 : roundNearest (P 1 1) = k₁₁) :
    quantizerTheta 1 P = Matrix.of ![![(k₀₀ : ℝ) + 2, (k₀₁ : ℝ)],
      ![(k₁₀ : ℝ), (k₁₁ : ℝ) + 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quantizerTheta_apply, h00, h01, h10, h11]

private lemma quantizerTheta_one_diag {a b c₀ c₁ : ℝ} (k₀ k₁ : ℤ)
    (ha1 : (k₀ : ℝ) ≤ a + 1 / 2) (ha2 : a + 1 / 2 < (k₀ : ℝ) + 1)
    (hb1 : (k₁ : ℝ) ≤ b + 1 / 2) (hb2 : b + 1 / 2 < (k₁ : ℝ) + 1)
    (hc0 : (k₀ : ℝ) + 2 = c₀) (hc1 : (k₁ : ℝ) + 2 = c₁) :
    quantizerTheta 1 (Matrix.diagonal ![a, b]) = Matrix.diagonal ![c₀, c₁] := by
  have hz : roundNearest ((Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ) 0 1) = 0 := by simp
  have hz' : roundNearest ((Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ) 1 0) = 0 := by simp
  rw [quantizerTheta_one_fin2 _ (roundNearest_eq_of_bounds ha1 ha2) hz hz'
    (roundNearest_eq_of_bounds hb1 hb2), hc0, hc1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isSchurStable_upperTri_fin2 (c : ℝ) :
    (Matrix.of ![![0, c], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable :=
  IsNilpotent.isSchurStable ⟨2, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma upperTri_fin2_mul_diag (c a d : ℝ) :
    (Matrix.of ![![0, c], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![a, d] *
      (Matrix.of ![![0, c], ![0, 0]])ᵀ = Matrix.diagonal ![c * c * d, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private lemma covUpdate_upperTri_diag (c : ℝ) {r : ℝ} (hr : 0 < r) (a d : ℝ) (hd : 0 ≤ d) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, c], ![0, 0]]
    covUpdate A 1 (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 (Matrix.diagonal ![a, d]) Finset.univ =
      Matrix.diagonal ![((c * c * d + 1)⁻¹ + r ^ 2)⁻¹, (1 + r ^ 2)⁻¹] := by
  dsimp only
  have hinfo : sensorInfoMatrix (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 Finset.univ =
      (r ^ 2 : ℝ) • 1 := by
    rw [sensorInfoMatrix_univ (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (mul_one 1)]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hprior : Matrix.of ![![0, c], ![0, 0]] * Matrix.diagonal ![a, d] *
      (Matrix.of ![![0, c], ![0, 0]])ᵀ + 1 = Matrix.diagonal ![c * c * d + 1, 1] := by
    rw [upperTri_fin2_mul_diag c a d]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have h1 : 0 < c * c * d + 1 := by nlinarith [sq_nonneg c]
  have hsum : (Matrix.diagonal fun i : Fin 2 ↦ (![c * c * d + 1, 1] i)⁻¹) + (r ^ 2 : ℝ) • 1 =
      Matrix.diagonal ![(c * c * d + 1)⁻¹ + r ^ 2, 1 + r ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [covUpdate_def, hprior, inv_diagonal_of_ne_zero (fun i ↦ by fin_cases i <;> simp [h1.ne']),
    hinfo, hsum, inv_diagonal_of_ne_zero (fun i ↦ by fin_cases i <;> dsimp <;> positivity)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-! ### Perturbation counterexamples -/

/-- Nilpotent Schur-stable counterexample ($A^2 = 0$) on $2 \times 2$ real matrices with scalar
commuting $M = N = I_2 \succ 0$ and $X = \mathrm{diag}(0, 1) \succeq 0$, where
$\mathrm{Tr}((M^{-1} + N)^{-1} M^{-1} A X A^\top M^{-1} (M^{-1} + N)^{-1}) = 100 > 1 =
\mathrm{Tr}(X)$. -/
theorem counterexample_lemma3_part2_schurStable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 20], ![0, 0]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    A.IsSchurStable ∧ M.PosDef ∧ N.PosDef ∧ X.PosSemidef ∧ M * N = N * M ∧
      ((M⁻¹ + N)⁻¹ * M⁻¹ * A * X * Aᵀ * M⁻¹ * (M⁻¹ + N)⁻¹).trace = 100 ∧
      X.trace = 1 ∧
      ((M⁻¹ + N)⁻¹ * M⁻¹ * A * X * Aᵀ * M⁻¹ * (M⁻¹ + N)⁻¹).trace > X.trace := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 20], ![0, 0]]
  set X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  have h2inv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1)⁻¹ = (1 / 2 : ℝ) • 1 :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
  have htr : (((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ + 1)⁻¹ * 1⁻¹ * A * X * Aᵀ * 1⁻¹ *
      (1⁻¹ + 1)⁻¹).trace = 100 := by
    rw [show ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ + 1)⁻¹ * 1⁻¹ * A * X * Aᵀ * 1⁻¹ * (1⁻¹ + 1)⁻¹ =
      ((1 / 2 : ℝ) • 1) * (A * X * Aᵀ) * ((1 / 2 : ℝ) • 1) by
        rw [h1inv, h2inv]; simp only [Matrix.mul_one, Matrix.mul_assoc],
      upperTri_fin2_mul_diag 20 0 1, Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hXtr : X.trace = 1 := by simp [X]
  refine ⟨isSchurStable_upperTri_fin2 20, Matrix.PosDef.one, Matrix.PosDef.one,
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    by simp, htr, hXtr, by linarith⟩

/-- Nilpotent Schur-stable counterexample ($A^2 = 0$) on $2 \times 2$ real matrices showing that
for $P = 0$ and $\Delta P = \mathrm{diag}(0, 1)$, no $\Delta f \succeq 0$ can satisfy both
$f(P + \Delta P, S) \preceq f(P, S) + \Delta f$ and $\mathrm{Tr}(\Delta f) \le
\mathrm{Tr}(\Delta P)$. -/
theorem counterexample_lemma4_schurStable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 20], ![0, 0]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Finset (Fin 2) := Finset.univ
    let P : Matrix (Fin 2) (Fin 2) ℝ := 0
    let ΔP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    A.IsSchurStable ∧ W.PosDef ∧ V.PosDef ∧ P.PosSemidef ∧ ΔP.PosSemidef ∧
      ¬ ∃ Δf : Matrix (Fin 2) (Fin 2) ℝ, Δf.PosSemidef ∧
        (covUpdate A W C V P S + Δf - covUpdate A W C V (P + ΔP) S).PosSemidef ∧
        Δf.trace ≤ ΔP.trace := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 20], ![0, 0]]
  set C : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1
  set ΔP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hf0 : covUpdate A 1 C 1 0 Finset.univ = Matrix.diagonal ![(100 / 101 : ℝ), 100 / 101] := by
    rw [show (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 0] from by
        ext i j; fin_cases i <;> fin_cases j <;> simp,
      covUpdate_upperTri_diag 20 (by norm_num) 0 0 le_rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hf1 : covUpdate A 1 C 1 (0 + ΔP) Finset.univ =
      Matrix.diagonal ![(40100 / 501 : ℝ), 100 / 101] := by
    rw [zero_add, covUpdate_upperTri_diag 20 (by norm_num) 0 1 zero_le_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨isSchurStable_upperTri_fin2 20, Matrix.PosDef.one, Matrix.PosDef.one,
    Matrix.PosSemidef.zero, Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num), ?_⟩
  rintro ⟨Δf, _, hle, htr⟩
  have htr_le := trace_le_of_posSemidef_sub hle
  rw [Matrix.trace_add, hf0, hf1] at htr_le
  simp only [Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ΔP] at htr_le htr
  linarith

/-- Nilpotent Schur-stable counterexample ($A^2 = 0$) on $2 \times 2$ real matrices satisfying
uniform $\Omega$-invariance across all admissible sensors (`IsUniformOmegaInvariant`), yet
violating $\|J^* - \bar{J}^*\|_\infty \le 2 \epsilon n^2 / (1 - \beta)^2$. -/
theorem counterexample_theorem1_schurStable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 20], ![0, 0]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := (1 / 20 : ℝ) • 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let admissible : Finset (Finset (Fin 2)) := {Finset.univ}
    let g : Finset (Fin 2) → ℝ := fun _ ↦ 0
    let β : ℝ := 1 / 2
    let ε : ℝ := 1
    let γ : ℝ := 1000
    A.IsSchurStable ∧ W.PosDef ∧ V.PosDef ∧ 0 < ε ∧ 0 ≤ β ∧ β < 1 ∧ 0 ≤ γ ∧
      IsUniformOmegaInvariant admissible ε γ A W C V ∧
      ∃ (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
        (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V),
        ‖optimalValFun hadm
            (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
            g hβ₀ hβ₁ - modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁‖ >
          2 * ε * (Fintype.card (Fin 2) : ℝ) ^ 2 / (1 - β) ^ 2 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 20], ![0, 0]]
  set C : Matrix (Fin 2) (Fin 2) ℝ := (1 / 20 : ℝ) • 1
  set admissible : Finset (Finset (Fin 2)) := {Finset.univ}
  set g : Finset (Fin 2) → ℝ := fun _ ↦ 0
  have hW : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hε : (0 : ℝ) < 1 := zero_lt_one
  have hβ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hadm : admissible.Nonempty := Finset.singleton_nonempty _
  have hinfo : sensorInfoMatrix C 1 (Finset.univ : Finset (Fin 2)) = (1 / 400 : ℝ) • 1 := by
    rw [sensorInfoMatrix_univ C (mul_one 1)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C] <;> norm_num
  have hcov_tr : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosSemidef →
      (covUpdate A 1 C 1 P Finset.univ).trace ≤ 800 := fun P hP ↦ by
    set M := A * P * Aᵀ + 1
    have hM : M.PosDef := posDef_priorCov A hW hP
    have hinv_le := posSemidef_inv_sub_inv_of_posDef
      (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 400))
      (M := (1 / 400 : ℝ) • 1) (N := M⁻¹ + (1 / 400 : ℝ) • 1) (by simpa using hM.inv.posSemidef)
    rw [inv_smul_one_fin (by norm_num : (1 / 400 : ℝ) ≠ 0)] at hinv_le
    have htr := trace_le_of_posSemidef_sub hinv_le
    rw [covUpdate_def, hinfo]
    simp only [M, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
      smul_eq_mul] at htr ⊢
    linarith
  have hUnif : IsUniformOmegaInvariant admissible 1 1000 A 1 C 1 := by
    rw [isUniformOmegaInvariant_iff]; intro P hP S hS
    rw [Finset.mem_singleton.mp hS, mem_traceBoundedPSD_iff]
    refine ⟨posSemidef_operatorOmega hε.le
      (posSemidef_covUpdate A C hW hW (mem_traceBoundedPSD_iff.mp hP).1 Finset.univ), ?_⟩
    rw [trace_operatorOmega]; have h1 := hcov_tr P (mem_traceBoundedPSD_iff.mp hP).1
    norm_num at h1 ⊢; linarith
  have hAsmp2 := hUnif.hasOmegaInvariantSensor hadm
  let hAsmp1 := hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hW hAsmp2
  have hcov_diag : ∀ a d : ℝ, 0 ≤ d →
      covUpdate A 1 C 1 (Matrix.diagonal ![a, d]) Finset.univ =
        Matrix.diagonal ![(400 * (400 * d + 1)) / (400 * d + 401), 400 / 401] := fun a d hd ↦ by
    rw [covUpdate_upperTri_diag 20 (by norm_num : (0 : ℝ) < 1 / 20) a d hd]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · field_simp; ring
    · norm_num
  let P₀ : traceBoundedPSD (Fin 2) 1000 := ⟨0, zero_mem_traceBoundedPSD (by norm_num)⟩
  have hπ_inv : IsInvariantPolicy admissible 1000 A 1 C 1 (fun _ ↦ Finset.univ) :=
    isInvariantPolicy_iff.mpr fun P hP ↦ ⟨Finset.mem_singleton_self _, mem_traceBoundedPSD_iff.mpr
      ⟨posSemidef_covUpdate A C hW hW (mem_traceBoundedPSD_iff.mp hP).1 _,
        (hcov_tr P (mem_traceBoundedPSD_iff.mp hP).1).trans (by norm_num)⟩⟩
  let P₁_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![400 / 401, 400 / 401]
  let P₂_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![64160400 / 320801, 400 / 401]
  have hdiag_mem : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1000 →
      Matrix.diagonal ![a, b] ∈ traceBoundedPSD (Fin 2) 1000 := fun a b ha hb hab ↦
    mem_traceBoundedPSD_iff.mpr ⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> assumption,
      by simp; linarith⟩
  have hP₁_mem := hdiag_mem (400 / 401) (400 / 401) (by norm_num) (by norm_num) (by norm_num)
  have hP₂_mem :=
    hdiag_mem (64160400 / 320801) (400 / 401) (by norm_num) (by norm_num) (by norm_num)
  have hstep1 : covUpdate A 1 C 1 0 Finset.univ = P₁_mat := by
    rw [show (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 0] from by
      ext i j; fin_cases i <;> fin_cases j <;> simp, hcov_diag 0 0 le_rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₁_mat]
  have hstep2 : covUpdate A 1 C 1 P₁_mat Finset.univ = P₂_mat := by
    rw [hcov_diag (400 / 401) (400 / 401) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₂_mat]; norm_num
  have hstep3 : covUpdate A 1 C 1 P₂_mat Finset.univ = P₂_mat := by
    rw [hcov_diag (64160400 / 320801) (400 / 401) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₂_mat]; norm_num
  have hJπ_step : ∀ (Q R : traceBoundedPSD (Fin 2) 1000),
      covUpdate A 1 C 1 Q.1 Finset.univ = R.1 → policyValFun hπ_inv g hβ₀ hβ₁ Q =
        Q.1.trace + (1 / 2 : ℝ) * policyValFun hπ_inv g hβ₀ hβ₁ R := fun Q R hQR ↦ by
    have h := policyValFun_eq hπ_inv g hβ₀ hβ₁ Q; simp only [stageCost_apply, g, add_zero] at h
    rwa [show (⟨covUpdate A 1 C 1 Q.1 Finset.univ, (isInvariantPolicy_iff.mp hπ_inv Q.1 Q.2).2⟩ :
      traceBoundedPSD (Fin 2) 1000) = R from Subtype.ext hQR] at h
  have hJπ_P₂ : policyValFun hπ_inv g hβ₀ hβ₁ ⟨P₂_mat, hP₂_mem⟩ = 2 * P₂_mat.trace := by
    have h := hJπ_step ⟨P₂_mat, hP₂_mem⟩ ⟨P₂_mat, hP₂_mem⟩ hstep3; linarith
  have hJπ_P₁ : policyValFun hπ_inv g hβ₀ hβ₁ ⟨P₁_mat, hP₁_mem⟩ =
      P₁_mat.trace + P₂_mat.trace := by
    have h := hJπ_step ⟨P₁_mat, hP₁_mem⟩ ⟨P₂_mat, hP₂_mem⟩ hstep2; rw [hJπ_P₂] at h; linarith
  have hJstar_lt : optimalValFun hadm hAsmp1 g hβ₀ hβ₁ P₀ < 102 := by
    have hle := optimalValFun_le_policyValFun hadm hAsmp1 g hβ₀ hβ₁ hπ_inv P₀
    have h := hJπ_step P₀ ⟨P₁_mat, hP₁_mem⟩ hstep1
    have : P₀.1.trace = 0 := by simp [P₀]
    have : P₁_mat.trace = 800 / 401 := by simp [P₁_mat]; norm_num
    have : P₂_mat.trace = 25856640800 / 128641201 := by simp [P₂_mat]; norm_num
    rw [hJπ_P₁] at h; linarith
  let Q₁_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 3]
  let Q₂_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![302, 3]
  have hΘ1 : quantizerTheta 1 (covUpdate A 1 C 1 0 Finset.univ) = Q₁_mat := by
    rw [hstep1]
    exact quantizerTheta_one_diag 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hΘ2 : quantizerTheta 1 (covUpdate A 1 C 1 Q₁_mat Finset.univ) = Q₂_mat := by
    rw [hcov_diag 3 3 (by norm_num)]
    exact quantizerTheta_one_diag 300 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hΘ3 : quantizerTheta 1 (covUpdate A 1 C 1 Q₂_mat Finset.univ) = Q₂_mat := by
    rw [hcov_diag 302 3 (by norm_num)]
    exact quantizerTheta_one_diag 300 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hQ₁_mem := hdiag_mem 3 3 (by norm_num) (by norm_num) (by norm_num)
  have hQ₂_mem := hdiag_mem 302 3 (by norm_num) (by norm_num) (by norm_num)
  have hJbar_step : ∀ (Q R : traceBoundedPSD (Fin 2) 1000),
      quantizerTheta 1 (covUpdate A 1 C 1 Q.1 Finset.univ) = R.1 →
      modifiedOptimalValFun hε hW hW hAsmp2 g hβ₀ hβ₁ Q =
        Q.1.trace + (1 / 2 : ℝ) * modifiedOptimalValFun hε hW hW hAsmp2 g hβ₀ hβ₁ R :=
    fun Q R hQR ↦ by
      have hΘQ : quantizerTheta 1 (covUpdate A 1 C 1 Q.1 Finset.univ) ∈
          traceBoundedPSD (Fin 2) 1000 := hQR ▸ R.2
      have hsub : (⟨quantizerTheta 1 (covUpdate A 1 C 1 Q.1 Finset.univ), hΘQ⟩ :
          traceBoundedPSD (Fin 2) 1000) = R := Subtype.ext hQR
      conv_lhs => rw [← modifiedBellmanOp_modifiedOptimalValFun hε hW hW hAsmp2 g hβ₀ hβ₁]
      refine le_antisymm ?_ (le_modifiedBellmanOp hε hW hW hAsmp2 g (1 / 2) _ Q fun S hS _ ↦ by
        rcases Finset.mem_singleton.mp hS with rfl; simp [stageCost_apply, g, hsub])
      simpa [stageCost_apply, g, hsub] using
        modifiedBellmanOp_le hε hW hW hAsmp2 g (1 / 2) _ Q (Finset.mem_singleton_self _) hΘQ
  have hJbar_Q₂ : modifiedOptimalValFun hε hW hW hAsmp2 g hβ₀ hβ₁ ⟨Q₂_mat, hQ₂_mem⟩ = 610 := by
    have h := hJbar_step ⟨Q₂_mat, hQ₂_mem⟩ ⟨Q₂_mat, hQ₂_mem⟩ hΘ3
    have : Q₂_mat.trace = 305 := by simp [Q₂_mat]; norm_num
    linarith
  have hJbar_Q₁ : modifiedOptimalValFun hε hW hW hAsmp2 g hβ₀ hβ₁ ⟨Q₁_mat, hQ₁_mem⟩ = 311 := by
    have h := hJbar_step ⟨Q₁_mat, hQ₁_mem⟩ ⟨Q₂_mat, hQ₂_mem⟩ hΘ2
    have : Q₁_mat.trace = 6 := by simp [Q₁_mat]; norm_num
    rw [hJbar_Q₂] at h; linarith
  have hJbar_P₀ : modifiedOptimalValFun hε hW hW hAsmp2 g hβ₀ hβ₁ P₀ = 311 / 2 := by
    have h := hJbar_step P₀ ⟨Q₁_mat, hQ₁_mem⟩ hΘ1
    have : P₀.1.trace = 0 := by simp [P₀]
    rw [hJbar_Q₁] at h; linarith
  refine ⟨isSchurStable_upperTri_fin2 20, hW, hW, hε, hβ₀, hβ₁, by norm_num, hUnif, hadm, hW, hW,
    hε, hβ₀, hβ₁, hAsmp2, ?_⟩
  have habs := abs_sub_apply_le_norm (optimalValFun hadm hAsmp1 g hβ₀ hβ₁)
    (modifiedOptimalValFun hε hW hW hAsmp2 g hβ₀ hβ₁) P₀
  have : 2 * (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) ^ 2 / (1 - 1 / 2) ^ 2 = 32 := by norm_num
  linarith [(abs_le.mp habs).1]

/-- Strict spectral-contraction counterexample ($A = (9/10) I_2$, so $\|A\|_2 = 9/10 < 1$) with
non-commuting positive definite $M, N \succ 0$ on $2 \times 2$ real matrices, violating both the
unconditioned trace perturbation inequality and the covariance update perturbation bound. -/
theorem counterexample_lemma3_and_lemma4_noncommuting_contraction :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (9 / 10 : ℝ) • 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![100, 1]
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![10, 99 / 10], ![99 / 10, 10]]
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := M
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := N⁻¹
    let P : Matrix (Fin 2) (Fin 2) ℝ := 0
    let ΔP : Matrix (Fin 2) (Fin 2) ℝ := (1 / 1000 : ℝ) • X
    A.IsSchurStable ∧ ((81 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Aᵀ * A).PosSemidef ∧
      M.PosDef ∧ N.PosDef ∧ X.PosSemidef ∧ W.PosDef ∧ V.PosDef ∧ P.PosSemidef ∧ ΔP.PosSemidef ∧
      ((M⁻¹ + N)⁻¹ * M⁻¹ * A * X * Aᵀ * M⁻¹ * (M⁻¹ + N)⁻¹).trace = 1326861 / 1210000 ∧
      ((M⁻¹ + N)⁻¹ * M⁻¹ * A * X * Aᵀ * M⁻¹ * (M⁻¹ + N)⁻¹).trace > X.trace ∧
      ¬ ∃ Δf : Matrix (Fin 2) (Fin 2) ℝ, Δf.PosSemidef ∧
        (covUpdate A W C V P Finset.univ + Δf -
          covUpdate A W C V (P + ΔP) Finset.univ).PosSemidef ∧
        Δf.trace ≤ ΔP.trace := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := (9 / 10 : ℝ) • 1
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![100, 1]
  set N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![10, 99 / 10], ![99 / 10, 10]]
  set X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  set ΔP : Matrix (Fin 2) (Fin 2) ℝ := (1 / 1000 : ℝ) • X
  have hAtA : ((81 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Aᵀ * A).PosSemidef :=
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num :
      (81 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Aᵀ * A = 0) ▸ Matrix.PosSemidef.zero
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hN : N.PosDef := posDef_fin2_of_symm (by norm_num) (by norm_num)
  have hX : X.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hMinv : M⁻¹ = Matrix.of ![![1 / 100, 0], ![0, 1]] := by
    rw [inv_diagonal_of_ne_zero (fun i ↦ by fin_cases i <;> norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP0inv : (M⁻¹ + N)⁻¹ = Matrix.of ![![10 / 11, -9 / 11], ![-9 / 11, 91 / 110]] := by
    rw [show M⁻¹ + N = Matrix.of ![![1001 / 100, 99 / 10], ![99 / 10, 11]] from by
        rw [hMinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [N] <;> norm_num,
      inv_fin2_of_det_ne_zero (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have htrL3 : ((M⁻¹ + N)⁻¹ * M⁻¹ * A * X * Aᵀ * M⁻¹ * (M⁻¹ + N)⁻¹).trace =
      1326861 / 1210000 := by
    have hKA : (M⁻¹ + N)⁻¹ * M⁻¹ * A =
        Matrix.of ![![9 / 1100, -81 / 110], ![-81 / 11000, 819 / 1100]] := by
      rw [hP0inv, hMinv]; ext i j; fin_cases i <;> fin_cases j <;>
        (simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    have hKAt : Aᵀ * M⁻¹ * (M⁻¹ + N)⁻¹ =
        Matrix.of ![![9 / 1100, -81 / 11000], ![-81 / 110, 819 / 1100]] := by
      rw [hP0inv, hMinv]; ext i j; fin_cases i <;> fin_cases j <;>
        (simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    rw [show (M⁻¹ + N)⁻¹ * M⁻¹ * A * X * Aᵀ * M⁻¹ * (M⁻¹ + N)⁻¹ =
      ((M⁻¹ + N)⁻¹ * M⁻¹ * A) * X * (Aᵀ * M⁻¹ * (M⁻¹ + N)⁻¹) by simp only [Matrix.mul_assoc],
      hKA, hKAt, Matrix.trace_fin_two]
    simp [X, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  have hXtr : X.trace = 1 := by simp [X]
  have hinfo : sensorInfoMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) N⁻¹ Finset.univ = N := by
    rw [sensorInfoMatrix_univ 1 (Matrix.nonsing_inv_mul N
      (Matrix.isUnit_iff_isUnit_det _ |>.mp hN.isUnit))]; simp
  have hf0 : covUpdate A M (1 : Matrix (Fin 2) (Fin 2) ℝ) N⁻¹ 0 Finset.univ =
      Matrix.of ![![10 / 11, -9 / 11], ![-9 / 11, 91 / 110]] := by
    rw [covUpdate_def, show A * 0 * Aᵀ + M = M by simp, hinfo, hP0inv]
  have hf1 : covUpdate A M (1 : Matrix (Fin 2) (Fin 2) ℝ) N⁻¹ (0 + ΔP) Finset.univ =
      Matrix.of ![![110081000 / 121016929, -9007290 / 11001539],
        ![-9007290 / 11001539, 9107371 / 11001539]] := by
    have hprior : A * (0 + ΔP) * Aᵀ + M = Matrix.diagonal ![100, 100081 / 100000] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, ΔP, X, M]; norm_num
    rw [covUpdate_def, hprior, inv_diagonal_of_ne_zero (fun i ↦ by fin_cases i <;> norm_num),
      hinfo, show (Matrix.diagonal fun i : Fin 2 ↦ (![100, 100081 / 100000] i)⁻¹) + N =
        Matrix.of ![![1001 / 100, 99 / 10], ![99 / 10, 1100810 / 100081]] from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [N] <;> norm_num,
      inv_fin2_of_det_ne_zero (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨Matrix.isSchurStable_smul_one (by norm_num), hAtA, hM, hN, hX, hM, hN.inv,
    Matrix.PosSemidef.zero, hX.smul (by norm_num), htrL3, by rw [htrL3, hXtr]; norm_num, ?_⟩
  rintro ⟨Δf, _, hle, htr⟩
  have htr_le := trace_le_of_posSemidef_sub hle
  rw [Matrix.trace_add, hf0, hf1, Matrix.trace_fin_two, Matrix.trace_fin_two] at htr_le
  have : ΔP.trace = 1 / 1000 := by simp [ΔP, X]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at htr_le; linarith

end Papers.arxiv_2012_12842
