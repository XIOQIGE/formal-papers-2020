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
public import Papers.arxiv_2012_12842.PolicyCounterexampleSystem
public import Papers.arxiv_2012_12842.ValueIteration

import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Quantizer Non-Monotonicity and Policy Suboptimality Counterexample

Explicit $2 \times 2$ and $8 \times 8$ real-matrix counterexamples demonstrating that the
covariance mesh quantizer $\Theta$ is not Loewner-monotone and that under strict contraction and
uniform $\Omega$-invariance, the greedy suboptimal policy $\pi'$ can violate the literal
Theorem 2 upper bound $J^{\pi'}(P) \le \bar{J}^*(P)$ (`arXiv:2012.12842v1`, Section IV.B and
Section V.D):

- `counterexample_quantizerTheta_not_mono`: $0 \preceq P \prec Q$ in $\mathbb{S}_+^2$ with
  $\Theta(Q) - \Theta(P)$ indefinite.
- `counterexample_theorem2_upper_bound`: $8$-dimensional nilpotent system ($A^4 = 0$,
  $A^\top A \preceq \frac{1}{4} I_8$, `IsUniformOmegaInvariant`) with
  $J^{\pi'}(P_0) > \bar{J}^*(P_0)$.

## Source correspondence

- `ACC_extended_version.tex` (`arXiv:2012.12842v1`):
  - Section IV.B, Eq. `\ref{eq:theta1}` (L340): `counterexample_quantizerTheta_not_mono`.
  - Section V.D, Theorem 2 (`\label{theo:policy}`, L794–838, specifically L831):
    `counterexample_theorem2_upper_bound`.

## Formalization notes

- Genuine-carrier counterexamples accompanying `README.md#formalization-notes` for Theorem 2
  (L795 and proof step L831): non-monotonicity of $\Theta$ prevents
  replacing $\bar{J}_k(\Theta(f(P, S)))$ by $\bar{J}_k(f(P, S))$, allowing $J^{\pi'}(P) >
  \bar{J}^*(P)$ in dimension $n \ge 2$.
-/

public section

open Filter Matrix
open scoped MatrixOrder Topology

namespace Papers.arxiv_2012_12842

/-! ### Private quantizer and $8$-dimensional trajectory helpers -/

private lemma roundNearest_eq_of_bounds {x : ℝ} {k : ℤ}
    (hlo : (k : ℝ) ≤ x + 1 / 2) (hhi : x + 1 / 2 < (k : ℝ) + 1) : roundNearest x = k := by
  rw [roundNearest_def, Int.floor_eq_iff]; exact ⟨hlo, hhi⟩

private lemma roundNearest_div_eq {num den : ℝ} {k : ℤ} (hden : 0 < den)
    (hlo : (2 * (k : ℝ) - 1) * den ≤ 2 * num) (hhi : 2 * num < (2 * (k : ℝ) + 1) * den) :
    roundNearest (num / den) = k :=
  roundNearest_eq_of_bounds ((sub_le_iff_le_add).mp ((le_div_iff₀ hden).mpr (by linarith)))
    ((lt_sub_iff_add_lt).mp ((div_lt_iff₀ hden).mpr (by linarith)))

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

private lemma inv_smul_one_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
  Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ hc, one_smul])

private lemma quantizerTheta_one_fin2 (P : Matrix (Fin 2) (Fin 2) ℝ) {k₀₀ k₀₁ k₁₀ k₁₁ : ℤ}
    (h00 : roundNearest (P 0 0) = k₀₀) (h01 : roundNearest (P 0 1) = k₀₁)
    (h10 : roundNearest (P 1 0) = k₁₀) (h11 : roundNearest (P 1 1) = k₁₁) :
    quantizerTheta 1 P = Matrix.of ![![(k₀₀ : ℝ) + 2, (k₀₁ : ℝ)],
      ![(k₁₀ : ℝ), (k₁₁ : ℝ) + 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quantizerTheta_apply, h00, h01, h10, h11]

private lemma quantizerTheta_one_fin2_add6 (B : Matrix (Fin 2) (Fin 2) ℝ) {k₀₀ k₀₁ k₁₀ k₁₁ : ℤ}
    {a00 a01 a10 a11 : ℝ}
    (h00 : roundNearest (B 0 0) = k₀₀) (h01 : roundNearest (B 0 1) = k₀₁)
    (h10 : roundNearest (B 1 0) = k₁₀) (h11 : roundNearest (B 1 1) = k₁₁)
    (ha00 : (k₀₀ : ℝ) + 8 = a00) (ha01 : (k₀₁ : ℝ) = a01)
    (ha10 : (k₁₀ : ℝ) = a10) (ha11 : (k₁₁ : ℝ) + 8 = a11) :
    quantizerTheta 1 B + (6 : ℝ) • 1 = Matrix.of ![![a00, a01], ![a10, a11]] := by
  rw [quantizerTheta_one_fin2 B h00 h01 h10 h11]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

private lemma round_policyExFree0 {m0 m1 a00 a01 a11 : ℝ} (k00 k01 k11 : ℤ)
    (hm0 : 0 < m0) (hm1 : 0 < m1)
    (h00a : (2 * (k00 : ℝ) - 1) * (1 + 1000000000 * m1 + 1000 * m0) ≤
      2 * (m0 * (1 + 1000000000 * m1)))
    (h00b : 2 * (m0 * (1 + 1000000000 * m1)) <
      (2 * (k00 : ℝ) + 1) * (1 + 1000000000 * m1 + 1000 * m0))
    (h01a : (2 * (k01 : ℝ) - 1) * (1 + 1000000000 * m1 + 1000 * m0) ≤
      2 * (1000000 * m0 * m1))
    (h01b : 2 * (1000000 * m0 * m1) <
      (2 * (k01 : ℝ) + 1) * (1 + 1000000000 * m1 + 1000 * m0))
    (h11a : (2 * (k11 : ℝ) - 1) * (1 + 1000000000 * m1 + 1000 * m0) ≤
      2 * (m1 * (1 + 1000 * m0)))
    (h11b : 2 * (m1 * (1 + 1000 * m0)) <
      (2 * (k11 : ℝ) + 1) * (1 + 1000000000 * m1 + 1000 * m0))
    (ha00 : (k00 : ℝ) + 8 = a00) (ha01 : (k01 : ℝ) = a01) (ha11 : (k11 : ℝ) + 8 = a11) :
    quantizerTheta 1 (policyExFree0 m0 m1) + (6 : ℝ) • 1 =
      Matrix.of ![![a00, a01], ![a01, a11]] := by
  have hden : 0 < 1 + 1000000000 * m1 + 1000 * m0 := by positivity
  refine quantizerTheta_one_fin2_add6 (policyExFree0 m0 m1) ?_ ?_ ?_ ?_ ha00 ha01 ha01 ha11
  · rw [policyExFree0_apply_zero_zero]; exact roundNearest_div_eq hden h00a h00b
  · rw [policyExFree0_apply_zero_one]; exact roundNearest_div_eq hden h01a h01b
  · rw [policyExFree0_apply_one_zero]; exact roundNearest_div_eq hden h01a h01b
  · rw [policyExFree0_apply_one_one]; exact roundNearest_div_eq hden h11a h11b

private lemma round8 {x a : ℝ} (k : ℤ) (hlo : (k : ℝ) ≤ x + 1 / 2)
    (hhi : x + 1 / 2 < (k : ℝ) + 1) (ha : (k : ℝ) + 8 = a) :
    (roundNearest x : ℝ) + 8 = a := by
  rw [roundNearest_eq_of_bounds hlo hhi, ha]

private lemma round4_eq {x0 x1 x2 x3 a0 a1 a2 a3 : ℝ}
    (h0 : (roundNearest x0 : ℝ) + 8 = a0) (h1 : (roundNearest x1 : ℝ) + 8 = a1)
    (h2 : (roundNearest x2 : ℝ) + 8 = a2) (h3 : (roundNearest x3 : ℝ) + 8 = a3) :
    ∀ k : Fin 4, (roundNearest (![x0, x1, x2, x3] k) : ℝ) + 8 = ![a0, a1, a2, a3] k := by
  intro k; fin_cases k <;> assumption

private lemma ex_theta_free_step {B0 B1 B0' B1' : Matrix (Fin 2) (Fin 2) ℝ} {d d' : Fin 4 → ℝ}
    (hB1 : B1.PosSemidef) (hd : ∀ k, 0 ≤ d k)
    (h0 : quantizerTheta 1 (policyExFree0 ((1 / 4 : ℝ) * d 1 + 1 / 100)
        ((1 / 16 : ℝ) * (B1 0 0 - B1 0 1 - B1 1 0 + B1 1 1) + 1 / 100)) + (6 : ℝ) • 1 = B0')
    (h1 : quantizerTheta 1 (Matrix.of ![![(1 / 100 : ℝ) * d 0 + 2 / 5,
        (1 / 100 : ℝ) * d 0 + 23 / 50], ![(1 / 100 : ℝ) * d 0 + 23 / 50,
        (1 / 100 : ℝ) * d 0 + 3 / 5]]) + (6 : ℝ) • 1 = B1')
    (hd' : ∀ k, (roundNearest (![1 / 100, (1 / 4 : ℝ) * d 2 + 1 / 100,
        (1 / 4 : ℝ) * d 3 + 1 / 100, 1 / 100] k) : ℝ) + 8 = d' k) :
    quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV
        (policyExBlockMatrix B0 B1 d) {Sum.inl 0}) =
      policyExBlockMatrix B0' B1' d' := by
  rw [covUpdate_policyEx_free_block B0 B1 d hB1 hd, quantizerTheta_policyExBlockMatrix, h0, h1]
  congr 1; exact funext hd'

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

/-! ### Non-monotonicity of $\Theta$ and policy suboptimality counterexample -/

/-- Explicit $2 \times 2$ counterexample showing that the covariance mesh quantizer $\Theta$ is
not monotone with respect to the Loewner positive semidefinite order: $0 \preceq P \prec Q$, yet
$\Theta(Q) - \Theta(P) = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \not\succeq 0$. -/
theorem counterexample_quantizerTheta_not_mono :
    let ε : ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 / 5, 12 / 25], ![12 / 25, 3 / 5]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![12 / 25, 13 / 25], ![13 / 25, 17 / 25]]
    0 < ε ∧ P.PosSemidef ∧ Q.PosSemidef ∧ (Q - P).PosDef ∧
      ¬ (quantizerTheta ε Q - quantizerTheta ε P).PosSemidef := by
  dsimp only
  set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 / 5, 12 / 25], ![12 / 25, 3 / 5]]
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![12 / 25, 13 / 25], ![13 / 25, 17 / 25]]
  have hQP : (Q - P).PosDef :=
    (by ext i j; fin_cases i <;> fin_cases j <;> (simp [P, Q]; norm_num) :
      Q - P = Matrix.of ![![2 / 25, 1 / 25], ![1 / 25, 2 / 25]]) ▸
      posDef_fin2_of_symm (by norm_num) (by norm_num)
  have hΘP : quantizerTheta 1 P = Matrix.of ![![2, 0], ![0, 3]] := by
    rw [quantizerTheta_one_fin2 P (roundNearest_eq_of_bounds (k := 0) (by simp [P]; norm_num)
        (by simp [P]; norm_num))
      (roundNearest_eq_of_bounds (k := 0) (by simp [P]; norm_num) (by simp [P]; norm_num))
      (roundNearest_eq_of_bounds (k := 0) (by simp [P]; norm_num) (by simp [P]; norm_num))
      (roundNearest_eq_of_bounds (k := 1) (by simp [P]; norm_num) (by simp [P]; norm_num))]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hΘQ : quantizerTheta 1 Q = Matrix.of ![![2, 1], ![1, 3]] := by
    rw [quantizerTheta_one_fin2 Q (roundNearest_eq_of_bounds (k := 0) (by simp [Q]; norm_num)
        (by simp [Q]; norm_num))
      (roundNearest_eq_of_bounds (k := 1) (by simp [Q]; norm_num) (by simp [Q]; norm_num))
      (roundNearest_eq_of_bounds (k := 1) (by simp [Q]; norm_num) (by simp [Q]; norm_num))
      (roundNearest_eq_of_bounds (k := 1) (by simp [Q]; norm_num) (by simp [Q]; norm_num))]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  refine ⟨zero_lt_one, posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num),
    posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num), hQP, fun hpsd ↦ ?_⟩
  have hdiff : quantizerTheta 1 Q - quantizerTheta 1 P = Matrix.of ![![0, 1], ![1, 0]] := by
    rw [hΘQ, hΘP]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiff] at hpsd
  have hdet := (hpsd.isHermitian.posSemidef_iff_trace_nonneg_and_det_nonneg.mp hpsd).2
  simp [Matrix.det_fin_two] at hdet; norm_num at hdet

/-- Counterexample on $8 \times 8$ real matrices (`Fin 2 ⊕ (Fin 2 ⊕ Fin 4)`) showing that under
strict $2$-norm contraction ($A^4 = 0$ and $A^\top A \preceq \frac{1}{4} I_8$) and uniform
$\Omega$-invariance (`IsUniformOmegaInvariant`), failure of Loewner monotonicity of $\Theta$
causes the greedy policy $\pi'$ to select an expensive sensor at $P_0$, yielding
$J^{\pi'}(P_0) > \bar{J}^*(P_0)$. -/
theorem counterexample_theorem2_upper_bound :
    let ι := Fin 2 ⊕ (Fin 2 ⊕ Fin 4)
    let κ := Fin 1 ⊕ ι
    let U0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1 / 4, -1 / 4]]
    let V0 : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 1 / 2, 0, 0], ![0, 0, 0, 0]]
    let A12 : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1 / 10, 0, 0, 0], ![1 / 10, 0, 0, 0]]
    let A22 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 0, 0, 0], ![0, 0, 1 / 2, 0], ![0, 0, 0, 1 / 2], ![0, 0, 0, 0]]
    let A : Matrix ι ι ℝ := Matrix.fromBlocks 0 (Matrix.of fun i ↦ Sum.elim (U0 i) (V0 i)) 0
      (Matrix.fromBlocks 0 A12 0 A22)
    let W : Matrix ι ι ℝ := Matrix.fromBlocks ((1 / 100 : ℝ) • 1) 0 0
      (Matrix.fromBlocks (Matrix.of ![![2 / 5, 23 / 50], ![23 / 50, 3 / 5]]) 0 0
        ((1 / 100 : ℝ) • 1))
    let r0 : ι → ℝ := Sum.elim ![1, -1000] 0
    let C : Matrix κ ι ℝ := Matrix.of (Sum.elim (fun _ : Fin 1 ↦ r0) (1 : Matrix ι ι ℝ))
    let V : Matrix κ κ ℝ := Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 / 1000 : ℝ))
      (fun _ : ι ↦ (1 / 100 : ℝ)))
    let S_free : Finset κ := {Sum.inl 0}
    let S_exp : Finset κ := Finset.univ
    let admissible : Finset (Finset κ) := {S_free, S_exp}
    let g : Finset κ → ℝ := fun S ↦ if S = S_free then 0 else 900125000
    let β : ℝ := 1 / 2
    let ε : ℝ := 1
    let γ : ℝ := 10 ^ 10
    let P₀ : Matrix ι ι ℝ :=
      Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 0 0 (Matrix.diagonal ![0, 0, 0, 64 * 10 ^ 8]))
    A.IsSchurStable ∧ ((1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef ∧
      W.PosDef ∧ V.PosDef ∧ 0 < ε ∧ 0 ≤ β ∧ β < 1 ∧ 0 ≤ γ ∧
      IsUniformOmegaInvariant admissible ε γ A W C V ∧
      ∃ (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
        (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
        (hP₀ : P₀ ∈ traceBoundedPSD ι γ),
        suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ ⟨P₀, hP₀⟩ >
          modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ ⟨P₀, hP₀⟩ := by
  dsimp only
  let P₀_mat : Matrix PolicyExIdx PolicyExIdx ℝ :=
    policyExBlockMatrix 0 0 ![0, 0, 0, 64 * 10 ^ 8]
  rw [policyExA_eq, policyExW_eq, policyExC_eq, policyExV_eq, policyExBlockMatrix_eq_fromBlocks]
  set S_free : Finset (Fin 1 ⊕ PolicyExIdx) := {Sum.inl 0}
  set S_exp : Finset (Fin 1 ⊕ PolicyExIdx) := Finset.univ
  set admissible : Finset (Finset (Fin 1 ⊕ PolicyExIdx)) := {S_free, S_exp}
  set g : Finset (Fin 1 ⊕ PolicyExIdx) → ℝ := fun S ↦ if S = S_free then 0 else 900125000
  obtain ⟨hA_schur, hAtA⟩ := policyExA_isSchurStable_and_contraction
  have hW : policyExW.PosDef := policyExW_posDef
  have hV : policyExV.PosDef := policyExV_posDef
  have hε : (0 : ℝ) < 1 := zero_lt_one
  have hβ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hadm : admissible.Nonempty := Finset.insert_nonempty _ _
  have hWtr : policyExW.trace = 53 / 50 := policyExW_trace
  have hUnif : IsUniformOmegaInvariant admissible 1 (10 ^ 10)
      policyExA policyExW policyExC policyExV :=
    isUniformOmegaInvariant_of_contraction hε.le policyExC (by norm_num) (by norm_num) hAtA hW hV
      (by rw [hWtr]; norm_num)
  have hAsmp2 := hUnif.hasOmegaInvariantSensor hadm
  have hS_ne : S_free ≠ S_exp := fun h ↦ by
    have hm : Sum.inr (Sum.inl 0 : PolicyExIdx) ∈ S_exp := Finset.mem_univ _
    rw [← h] at hm; simp [S_free] at hm
  have hg_free : g S_free = 0 := by simp [g]
  have hg_exp : g S_exp = 900125000 := by simp [g, hS_ne.symm]
  have hg0 : ∀ S ∈ admissible, 0 ≤ g S := fun S _ ↦ by dsimp [g]; split_ifs <;> norm_num
  have hinfo_exp_lb : (sensorInfoMatrix policyExC policyExV S_exp - (100 : ℝ) • 1).PosSemidef := by
    rw [policyEx_sensorInfo_univ, add_sub_cancel_right]
    exact (by simpa using Matrix.posSemidef_vecMulVec_self_star policyExR0 :
      (Matrix.vecMulVec policyExR0 policyExR0).PosSemidef).smul (by norm_num)
  have hcov_exp_tr : ∀ P : Matrix PolicyExIdx PolicyExIdx ℝ, P.PosSemidef →
      (covUpdate policyExA policyExW policyExC policyExV P S_exp).trace ≤ 8 / 100 := fun P hP ↦ by
    set M := policyExA * P * policyExAᵀ + policyExW
    have hM : M.PosDef := posDef_priorCov policyExA hW hP
    have hinv_le := posSemidef_inv_sub_inv_of_posDef
      (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 100))
      (M := (100 : ℝ) • 1) (N := M⁻¹ + sensorInfoMatrix policyExC policyExV S_exp)
      (by
        rw [show M⁻¹ + sensorInfoMatrix policyExC policyExV S_exp - (100 : ℝ) • 1 =
          M⁻¹ + (sensorInfoMatrix policyExC policyExV S_exp - (100 : ℝ) • 1) by abel]
        exact hM.inv.posSemidef.add hinfo_exp_lb)
    rw [inv_smul_one_fin (by norm_num : (100 : ℝ) ≠ 0)] at hinv_le
    have htr := trace_le_of_posSemidef_sub hinv_le
    rw [covUpdate_def]; simp only [M, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
    have : (Fintype.card PolicyExIdx : ℝ) = 8 := by norm_num
    linarith
  have hP₀_mem : P₀_mat ∈ traceBoundedPSD PolicyExIdx (10 ^ 10) := by
    have hmat : P₀_mat = policyExBlockMatrix (Matrix.of ![![0, 0], ![0, 0]])
        (Matrix.of ![![0, 0], ![0, 0]]) ![0, 0, 0, 64 * 10 ^ 8] := by
      dsimp only [P₀_mat]
      rw [show (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 0], ![0, 0]] from by
        ext i j; fin_cases i <;> fin_cases j <;> simp]
    rw [hmat]
    exact policyExBlockMatrix_mem_traceBoundedPSD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (fun k ↦ by fin_cases k <;> norm_num)
      (by norm_num)
  obtain ⟨hP₀_psd, _⟩ := mem_traceBoundedPSD_iff.mp hP₀_mem
  let Pss_mat : Matrix PolicyExIdx PolicyExIdx ℝ :=
    policyExBlockMatrix (Matrix.of ![![11, 0], ![0, 8]]) (Matrix.of ![![8, 1], ![1, 9]])
      ![8, 11, 10, 8]
  let U₁_mat : Matrix PolicyExIdx PolicyExIdx ℝ :=
    policyExBlockMatrix (Matrix.of ![![8, 0], ![0, 8]]) (Matrix.of ![![8, 0], ![0, 9]])
      ![8, 8, 1600000008, 8]
  let U₂_mat : Matrix PolicyExIdx PolicyExIdx ℝ :=
    policyExBlockMatrix (Matrix.of ![![10, 0], ![0, 8]]) (Matrix.of ![![8, 1], ![1, 9]])
      ![8, 400000010, 10, 8]
  let U₃_mat : Matrix PolicyExIdx PolicyExIdx ℝ :=
    policyExBlockMatrix (Matrix.of ![![938615, 939], ![939, 9]])
      (Matrix.of ![![8, 1], ![1, 9]]) ![8, 11, 10, 8]
  let Y₁_mat : Matrix PolicyExIdx PolicyExIdx ℝ :=
    policyExBlockMatrix (Matrix.of ![![8, 0], ![0, 8]]) (Matrix.of ![![8, 0], ![0, 9]])
      ![8, 400000008, 8, 8]
  let Y₂_mat : Matrix PolicyExIdx PolicyExIdx ℝ :=
    policyExBlockMatrix (Matrix.of ![![1061127, 1061], ![1061, 9]])
      (Matrix.of ![![8, 1], ![1, 9]]) ![8, 10, 10, 8]
  have hPss_mem : Pss_mat ∈ traceBoundedPSD PolicyExIdx (10 ^ 10) := by
    refine policyExBlockMatrix_mem_traceBoundedPSD ?_ ?_ ?_ ?_ ?_ ?_ (fun k ↦ by
      fin_cases k <;> norm_num) ?_ <;> norm_num
  have hU₁_mem : U₁_mat ∈ traceBoundedPSD PolicyExIdx (10 ^ 10) := by
    refine policyExBlockMatrix_mem_traceBoundedPSD ?_ ?_ ?_ ?_ ?_ ?_ (fun k ↦ by
      fin_cases k <;> norm_num) ?_ <;> norm_num
  have hU₂_mem : U₂_mat ∈ traceBoundedPSD PolicyExIdx (10 ^ 10) := by
    refine policyExBlockMatrix_mem_traceBoundedPSD ?_ ?_ ?_ ?_ ?_ ?_ (fun k ↦ by
      fin_cases k <;> norm_num) ?_ <;> norm_num
  have hU₃_mem : U₃_mat ∈ traceBoundedPSD PolicyExIdx (10 ^ 10) := by
    refine policyExBlockMatrix_mem_traceBoundedPSD ?_ ?_ ?_ ?_ ?_ ?_ (fun k ↦ by
      fin_cases k <;> norm_num) ?_ <;> norm_num
  have hY₁_mem : Y₁_mat ∈ traceBoundedPSD PolicyExIdx (10 ^ 10) := by
    refine policyExBlockMatrix_mem_traceBoundedPSD ?_ ?_ ?_ ?_ ?_ ?_ (fun k ↦ by
      fin_cases k <;> norm_num) ?_ <;> norm_num
  have hY₂_mem : Y₂_mat ∈ traceBoundedPSD PolicyExIdx (10 ^ 10) := by
    refine policyExBlockMatrix_mem_traceBoundedPSD ?_ ?_ ?_ ?_ ?_ ?_ (fun k ↦ by
      fin_cases k <;> norm_num) ?_ <;> norm_num
  let M80 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 / 100 : ℝ) * 0 + 2 / 5, (1 / 100 : ℝ) * 0 + 23 / 50],
      ![(1 / 100 : ℝ) * 0 + 23 / 50, (1 / 100 : ℝ) * 0 + 3 / 5]]
  let M88 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 / 100 : ℝ) * 8 + 2 / 5, (1 / 100 : ℝ) * 8 + 23 / 50],
      ![(1 / 100 : ℝ) * 8 + 23 / 50, (1 / 100 : ℝ) * 8 + 3 / 5]]
  have hΘ_809 : quantizerTheta 1 M80 + (6 : ℝ) • 1 = Matrix.of ![![8, 0], ![0, 9]] :=
    quantizerTheta_one_fin2_add6 M80
      (roundNearest_eq_of_bounds (k := 0) (by simp [M80]; norm_num) (by simp [M80]; norm_num))
      (roundNearest_eq_of_bounds (k := 0) (by simp [M80]; norm_num) (by simp [M80]; norm_num))
      (roundNearest_eq_of_bounds (k := 0) (by simp [M80]; norm_num) (by simp [M80]; norm_num))
      (roundNearest_eq_of_bounds (k := 1) (by simp [M80]; norm_num) (by simp [M80]; norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hΘ_819 : quantizerTheta 1 M88 + (6 : ℝ) • 1 = Matrix.of ![![8, 1], ![1, 9]] :=
    quantizerTheta_one_fin2_add6 M88
      (roundNearest_eq_of_bounds (k := 0) (by simp [M88]; norm_num) (by simp [M88]; norm_num))
      (roundNearest_eq_of_bounds (k := 1) (by simp [M88]; norm_num) (by simp [M88]; norm_num))
      (roundNearest_eq_of_bounds (k := 1) (by simp [M88]; norm_num) (by simp [M88]; norm_num))
      (roundNearest_eq_of_bounds (k := 1) (by simp [M88]; norm_num) (by simp [M88]; norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hΘ_P₀ : quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV P₀_mat S_free) =
      U₁_mat := by
    refine ex_theta_free_step Matrix.PosSemidef.zero (fun k ↦ by fin_cases k <;> norm_num)
      ?_ hΘ_809 ?_
    · refine round_policyExFree0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine round4_eq ?_ ?_ ?_ ?_
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
      · refine round8 1600000000 ?_ ?_ ?_ <;> norm_num
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
  have hΘ_U₁ : quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV U₁_mat S_free) =
      U₂_mat := by
    refine ex_theta_free_step (posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num))
      (fun k ↦ by fin_cases k <;> norm_num) ?_ hΘ_819 ?_
    · refine round_policyExFree0 2 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine round4_eq ?_ ?_ ?_ ?_
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
      · refine round8 400000002 ?_ ?_ ?_ <;> norm_num
      · refine round8 2 ?_ ?_ ?_ <;> norm_num
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
  have hΘ_U₂ : quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV U₂_mat S_free) =
      U₃_mat := by
    refine ex_theta_free_step (posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num))
      (fun k ↦ by fin_cases k <;> norm_num) ?_ hΘ_819 ?_
    · refine round_policyExFree0 938607 939 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine round4_eq ?_ ?_ ?_ ?_
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
      · refine round8 3 ?_ ?_ ?_ <;> norm_num
      · refine round8 2 ?_ ?_ ?_ <;> norm_num
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
  have hΘ_U₃ : quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV U₃_mat S_free) =
      Pss_mat := by
    refine ex_theta_free_step (posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num))
      (fun k ↦ by fin_cases k <;> norm_num) ?_ hΘ_819 ?_
    · refine round_policyExFree0 3 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine round4_eq ?_ ?_ ?_ ?_
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
      · refine round8 3 ?_ ?_ ?_ <;> norm_num
      · refine round8 2 ?_ ?_ ?_ <;> norm_num
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
  have hΘ_Pss :
      quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV Pss_mat S_free) =
        Pss_mat := by
    refine ex_theta_free_step (posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num))
      (fun k ↦ by fin_cases k <;> norm_num) ?_ hΘ_819 ?_
    · refine round_policyExFree0 3 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine round4_eq ?_ ?_ ?_ ?_
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
      · refine round8 3 ?_ ?_ ?_ <;> norm_num
      · refine round8 2 ?_ ?_ ?_ <;> norm_num
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
  let X_free : Matrix PolicyExIdx PolicyExIdx ℝ :=
    covUpdate policyExA policyExW policyExC policyExV P₀_mat S_free
  have hXf_eq : X_free =
      policyExBlockMatrix (policyExFree0 (1 / 100) (1 / 100))
        (Matrix.of ![![(2 / 5 : ℝ), 23 / 50], ![23 / 50, 3 / 5]])
        ![1 / 100, 1 / 100, 160000000001 / 100, 1 / 100] := by
    dsimp only [X_free, P₀_mat, S_free]
    rw [covUpdate_policyEx_free_block 0 0 ![0, 0, 0, 64 * 10 ^ 8] Matrix.PosSemidef.zero
      (fun k ↦ by fin_cases k <;> norm_num)]
    congr 1
    · congr 1 <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext k; fin_cases k <;> simp; norm_num
  have hXf_mem : X_free ∈ traceBoundedPSD PolicyExIdx (10 ^ 10) :=
    mem_traceBoundedPSD_iff.mpr ⟨posSemidef_covUpdate policyExA policyExC hW hV hP₀_psd S_free, by
      have htr : X_free.trace ≤ (policyExA * P₀_mat * policyExAᵀ + policyExW).trace :=
        trace_le_of_posSemidef_sub
          (posSemidef_prior_sub_covUpdate policyExA policyExC hW hV hP₀_psd S_free)
      have := trace_conj_le_of_transpose_mul_self_le hAtA hP₀_psd
      have hP₀_tr : P₀_mat.trace = 6400000000 := by
        rw [trace_policyExBlockMatrix]; simp [Fin.sum_univ_four]; norm_num
      rw [Matrix.trace_add, hWtr] at htr; linarith⟩
  have hXf_tr_gt : (1600000001 : ℝ) < X_free.trace := by
    rw [hXf_eq, trace_policyExBlockMatrix, Matrix.trace_fin_two, Matrix.trace_fin_two]
    obtain ⟨h00, h11⟩ := policyExFree0_diag_nonneg (m0 := 1 / 100) (m1 := 1 / 100)
      (by norm_num) (by norm_num)
    simp [Fin.sum_univ_four]; linarith
  have hΘ_Xf :
      quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV X_free S_free) =
        Y₁_mat := by
    rw [hXf_eq]
    refine ex_theta_free_step (posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num))
      (fun k ↦ by fin_cases k <;> norm_num) ?_ ?_ ?_
    · refine round_policyExFree0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine quantizerTheta_one_fin2_add6 _
        (roundNearest_eq_of_bounds (k := 0) (by simp; norm_num) (by simp; norm_num))
        (roundNearest_eq_of_bounds (k := 0) (by simp; norm_num) (by simp; norm_num))
        (roundNearest_eq_of_bounds (k := 0) (by simp; norm_num) (by simp; norm_num))
        (roundNearest_eq_of_bounds (k := 1) (by simp; norm_num) (by simp; norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine round4_eq ?_ ?_ ?_ ?_
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
      · refine round8 400000000 ?_ ?_ ?_ <;> norm_num
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
  have hΘ_Y₁ :
      quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV Y₁_mat S_free) =
        Y₂_mat := by
    refine ex_theta_free_step (posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num))
      (fun k ↦ by fin_cases k <;> norm_num) ?_ hΘ_819 ?_
    · refine round_policyExFree0 1061119 1061 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine round4_eq ?_ ?_ ?_ ?_
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
      · refine round8 2 ?_ ?_ ?_ <;> norm_num
      · refine round8 2 ?_ ?_ ?_ <;> norm_num
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
  have hΘ_Y₂ :
      quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV Y₂_mat S_free) =
        Pss_mat := by
    refine ex_theta_free_step (posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num))
      (fun k ↦ by fin_cases k <;> norm_num) ?_ hΘ_819 ?_
    · refine round_policyExFree0 3 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine round4_eq ?_ ?_ ?_ ?_
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
      · refine round8 3 ?_ ?_ ?_ <;> norm_num
      · refine round8 2 ?_ ?_ ?_ <;> norm_num
      · refine round8 0 ?_ ?_ ?_ <;> norm_num
  let Jbar := modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁
  have hJbar_step_ub : ∀ (Q R : traceBoundedPSD PolicyExIdx (10 ^ 10)),
      quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV Q.1 S_free) = R.1 →
      Jbar Q ≤ Q.1.trace + (1 / 2 : ℝ) * Jbar R := fun Q R hQR ↦ by
    have hΘQ : quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV Q.1 S_free) ∈
        traceBoundedPSD PolicyExIdx (10 ^ 10) := hQR ▸ R.2
    have hsub : (⟨quantizerTheta 1
          (covUpdate policyExA policyExW policyExC policyExV Q.1 S_free), hΘQ⟩ :
        traceBoundedPSD PolicyExIdx (10 ^ 10)) = R := Subtype.ext hQR
    dsimp only [Jbar]
    conv_lhs => rw [← modifiedBellmanOp_modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁]
    refine (modifiedBellmanOp_le hε hW hV hAsmp2 g (1 / 2)
      (modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁) Q
      (Finset.mem_insert_self _ _) hΘQ).trans_eq ?_
    rw [stageCost_apply, hg_free, add_zero, hsub]
  have hJbar_Pss_ub : Jbar ⟨Pss_mat, hPss_mem⟩ ≤ 146 := by
    have h := hJbar_step_ub ⟨Pss_mat, hPss_mem⟩ ⟨Pss_mat, hPss_mem⟩ hΘ_Pss
    have : Pss_mat.trace = 73 := by rw [trace_policyExBlockMatrix_of]; norm_num
    linarith
  have hJbar_P₀_ub : Jbar ⟨P₀_mat, hP₀_mem⟩ ≤ 58400939153 / 8 := by
    have h3 := hJbar_step_ub ⟨U₃_mat, hU₃_mem⟩ ⟨Pss_mat, hPss_mem⟩ hΘ_U₃
    have h2 := hJbar_step_ub ⟨U₂_mat, hU₂_mem⟩ ⟨U₃_mat, hU₃_mem⟩ hΘ_U₂
    have h1 := hJbar_step_ub ⟨U₁_mat, hU₁_mem⟩ ⟨U₂_mat, hU₂_mem⟩ hΘ_U₁
    have h0 := hJbar_step_ub ⟨P₀_mat, hP₀_mem⟩ ⟨U₁_mat, hU₁_mem⟩ hΘ_P₀
    have : U₃_mat.trace = 938678 := by rw [trace_policyExBlockMatrix_of]; norm_num
    have : U₂_mat.trace = 400000071 := by rw [trace_policyExBlockMatrix_of]; norm_num
    have : U₁_mat.trace = 1600000065 := by rw [trace_policyExBlockMatrix_of]; norm_num
    have : P₀_mat.trace = 6400000000 := by
      rw [trace_policyExBlockMatrix]; simp [Fin.sum_univ_four]; norm_num
    linarith
  let U_lin : BoundedValFun PolicyExIdx (10 ^ 10) :=
    mkBoundedValFun (fun Q ↦ 2 * Q.1.trace + 260) (C := 2 * 10 ^ 10 + 260) fun Q ↦ by
      have hQ := mem_traceBoundedPSD_iff.mp Q.2
      rw [abs_of_nonneg (by linarith [hQ.1.trace_nonneg])]; linarith [hQ.2]
  have hJbar_le_lin : ∀ Q, Jbar Q ≤ 2 * Q.1.trace + 260 := fun Q ↦ by
    have h := modifiedOptimalValFun_le_of_le hε hW hV hAsmp2 g hβ₀ hβ₁ (U := U_lin)
      (fun P ↦ by
        have hPm := mem_traceBoundedPSD_iff.mp P.2
        have hcov := posSemidef_covUpdate policyExA policyExC hW hV hPm.1 S_free
        have hΘmem :
            quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV P.1 S_free) ∈
              traceBoundedPSD PolicyExIdx (10 ^ 10) :=
          quantizerTheta_mem_traceBoundedPSD hε hcov
            (isUniformOmegaInvariant_iff.mp hUnif P.1 P.2 S_free (Finset.mem_insert_self _ _))
        refine (modifiedBellmanOp_le hε hW hV hAsmp2 g (1 / 2) U_lin P
          (Finset.mem_insert_self _ _) hΘmem).trans ?_
        have hq := trace_quantizerTheta_le hε hcov
        have hpr := trace_le_of_posSemidef_sub
          (posSemidef_prior_sub_covUpdate policyExA policyExC hW hV hPm.1 S_free)
        have hconj := trace_conj_le_of_transpose_mul_self_le hAtA hPm.1
        have : (Fintype.card PolicyExIdx : ℝ) = 8 := by norm_num
        rw [Matrix.trace_add, hWtr] at hpr; rw [this] at hq
        simp only [U_lin, mkBoundedValFun_apply, stageCost_apply, hg_free, add_zero]
        linarith [hPm.1.trace_nonneg]) Q
    dsimp only [Jbar]; exact h.trans_eq (mkBoundedValFun_apply _ _ Q)
  have hJbar_nonneg : ∀ Q, 0 ≤ Jbar Q := modifiedOptimalValFun_nonneg hε hW hV hAsmp2 hg0 hβ₀ hβ₁
  have hS_cases : ∀ S ∈ admissible, S = S_free ∨ S = S_exp := fun S hS ↦ by
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_singleton.mp hS')
  have hJbar_Pss_lb : 146 ≤ Jbar ⟨Pss_mat, hPss_mem⟩ := by
    have h := le_modifiedBellmanOp hε hW hV hAsmp2 g (1 / 2) Jbar ⟨Pss_mat, hPss_mem⟩
      (r := min (73 + (1 / 2 : ℝ) * Jbar ⟨Pss_mat, hPss_mem⟩) 900125073) fun S hS hΘS ↦ by
      have htr : Pss_mat.trace = 73 := by rw [trace_policyExBlockMatrix_of]; norm_num
      rcases hS_cases S hS with rfl | rfl
      · have hsub : (⟨quantizerTheta 1
            (covUpdate policyExA policyExW policyExC policyExV Pss_mat S_free), hΘS⟩ :
            traceBoundedPSD PolicyExIdx (10 ^ 10)) = ⟨Pss_mat, hPss_mem⟩ := Subtype.ext hΘ_Pss
        simp only [stageCost_apply, hg_free, add_zero, hsub, htr]; exact min_le_left _ _
      · have hnn := hJbar_nonneg ⟨quantizerTheta 1
          (covUpdate policyExA policyExW policyExC policyExV Pss_mat S_exp), hΘS⟩
        simp only [stageCost_apply, hg_exp, htr]; exact (min_le_right _ _).trans (by linarith)
    rw [modifiedBellmanOp_modifiedOptimalValFun] at h
    rcases min_le_iff.mp h with h1 | h2 <;> linarith
  have hJbar_lb_step : ∀ (Q R : traceBoundedPSD PolicyExIdx (10 ^ 10)) (r rnext : ℝ),
      quantizerTheta 1 (covUpdate policyExA policyExW policyExC policyExV Q.1 S_free) = R.1 →
      rnext ≤ Jbar R → r ≤ Q.1.trace + (1 / 2 : ℝ) * rnext → r ≤ Q.1.trace + 900125000 →
      r ≤ Jbar Q :=
    fun Q R r rnext hQR hrn hr1 hr2 ↦ by
      dsimp only [Jbar] at hrn ⊢
      rw [← modifiedBellmanOp_modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁]
      refine le_modifiedBellmanOp hε hW hV hAsmp2 g (1 / 2) _ Q fun S hS hΘS ↦ ?_
      rcases hS_cases S hS with rfl | rfl
      · have hsub : (⟨quantizerTheta 1
            (covUpdate policyExA policyExW policyExC policyExV Q.1 S_free), hΘS⟩ :
            traceBoundedPSD PolicyExIdx (10 ^ 10)) = R := Subtype.ext hQR
        simp only [stageCost_apply, hg_free, add_zero, hsub]; linarith
      · have hnn := hJbar_nonneg ⟨quantizerTheta 1
          (covUpdate policyExA policyExW policyExC policyExV Q.1 S_exp), hΘS⟩
        dsimp only [Jbar] at hnn
        simp only [stageCost_apply, hg_exp]; linarith
  have hJbar_Y₂_lb := hJbar_lb_step ⟨Y₂_mat, hY₂_mem⟩ ⟨Pss_mat, hPss_mem⟩ 1061262 146 hΘ_Y₂
    hJbar_Pss_lb (by rw [trace_policyExBlockMatrix_of]; norm_num)
    (by rw [trace_policyExBlockMatrix_of]; norm_num)
  have hJbar_Y₁_lb := hJbar_lb_step ⟨Y₁_mat, hY₁_mem⟩ ⟨Y₂_mat, hY₂_mem⟩ 400530696 1061262 hΘ_Y₁
    hJbar_Y₂_lb (by rw [trace_policyExBlockMatrix_of]; norm_num)
    (by rw [trace_policyExBlockMatrix_of]; norm_num)
  have hJbar_Xf_lb := hJbar_lb_step ⟨X_free, hXf_mem⟩ ⟨Y₁_mat, hY₁_mem⟩ 1800265349 400530696 hΘ_Xf
    hJbar_Y₁_lb (by linarith) (by linarith)
  let X_exp : Matrix PolicyExIdx PolicyExIdx ℝ :=
    covUpdate policyExA policyExW policyExC policyExV P₀_mat S_exp
  have hXe_mem : X_exp ∈ traceBoundedPSD PolicyExIdx (10 ^ 10) := mem_traceBoundedPSD_iff.mpr
    ⟨posSemidef_covUpdate policyExA policyExC hW hV hP₀_psd S_exp,
      (hcov_exp_tr P₀_mat hP₀_psd).trans (by norm_num)⟩
  have hJbar_Xe_ub : Jbar ⟨X_exp, hXe_mem⟩ ≤ 2 * (8 / 100) + 260 :=
    (hJbar_le_lin ⟨X_exp, hXe_mem⟩).trans (by linarith [hcov_exp_tr P₀_mat hP₀_psd])
  let π' := suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁
  have hπ'_mem : π' P₀_mat ∈ admissible :=
    (mem_feasibleSensors_iff.mp
      (suboptimalPolicy_mem_feasibleSensors hε hW hV hAsmp2 hadm g hβ₀ hβ₁ hP₀_mem)).1
  have hπ'_eq : π' P₀_mat = S_exp := by
    rcases hS_cases (π' P₀_mat) hπ'_mem with hfree | hexp
    · exfalso
      have hle := suboptimalPolicy_le hε hW hV hAsmp2 hadm g hβ₀ hβ₁ ⟨P₀_mat, hP₀_mem⟩
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self S_exp)) hXe_mem
      have hXf_sub : ∀ h,
          (⟨covUpdate policyExA policyExW policyExC policyExV P₀_mat S_free, h⟩ :
            traceBoundedPSD PolicyExIdx (10 ^ 10)) = ⟨X_free, hXf_mem⟩ :=
        fun _ ↦ Subtype.ext rfl
      have hXe_sub : ∀ h,
          (⟨covUpdate policyExA policyExW policyExC policyExV P₀_mat S_exp, h⟩ :
            traceBoundedPSD PolicyExIdx (10 ^ 10)) = ⟨X_exp, hXe_mem⟩ :=
        fun _ ↦ Subtype.ext rfl
      simp only [π', hfree, stageCost_apply, hg_free, hg_exp, add_zero] at hle
      rw [hXf_sub, hXe_sub] at hle
      dsimp only [Jbar] at hJbar_Xf_lb hJbar_Xe_ub
      linarith
    · exact hexp
  have hJpi_nonneg : ∀ Q : traceBoundedPSD PolicyExIdx (10 ^ 10),
      0 ≤ suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ Q := fun Q ↦ by
    rw [suboptimalPolicyValFun_apply_eq_discountedCost, discountedCost_def]
    refine tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hβ₀ t) ?_
    have hinv := isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁
    have htr := covTrajectory_mem_traceBoundedPSD hinv Q.2 t
    rw [stageCost_apply]
    linarith [(mem_traceBoundedPSD_iff.mp htr).1.trace_nonneg,
      hg0 _ (isInvariantPolicy_iff.mp hinv _ htr).1]
  have hJpi_P₀ : 7300125000 ≤
      suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ ⟨P₀_mat, hP₀_mem⟩ := by
    rw [suboptimalPolicyValFun_eq]
    have hnn := hJpi_nonneg
      ⟨covUpdate policyExA policyExW policyExC policyExV P₀_mat
          (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P₀_mat),
        (isInvariantPolicy_iff.mp
          (isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁) P₀_mat hP₀_mem).2⟩
    have ht0 : P₀_mat.trace = 6400000000 := by
      rw [trace_policyExBlockMatrix]; simp [Fin.sum_univ_four]; norm_num
    have hcost : stageCost g P₀_mat (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P₀_mat) =
        6400000000 + 900125000 := by
      rw [stageCost_apply]; change P₀_mat.trace + g (π' P₀_mat) = _
      rw [hπ'_eq, hg_exp, ht0]
    rw [hcost]; linarith
  dsimp only [Jbar] at hJbar_P₀_ub
  exact ⟨hA_schur, hAtA, hW, hV, hε, hβ₀, hβ₁, by norm_num, hUnif, hadm, hW, hV, hε, hβ₀, hβ₁,
    hAsmp2, hP₀_mem, by dsimp only [P₀_mat] at hJbar_P₀_ub hJpi_P₀; linarith⟩

end Papers.arxiv_2012_12842
