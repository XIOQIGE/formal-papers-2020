module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, and
   Amir G. Aghdam, "Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for
   Linear Quadratic Mean-Field Teams", arXiv:2012.00260 (v1), https://arxiv.org/abs/2012.00260.
   Original paper copyright (c) 2020 Mohammad M. Baharloo, Jalal Arabneydi, and Amir G. Aghdam,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2012_00260.Leaderless

/-!
# Numerical Examples and Non-Vacuity Verification (Section IV)

Formalization of the system models, positivity and leaderless verifications, and near-optimality
instantiations for Examples 1 and 2 of Section IV of Baharloo, Arabneydi,
and Aghdam, *Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for Linear
Quadratic Mean-Field Teams* (`arXiv:2012.00260v1`).

## Main declarations

- **Example 1 (coupled leader-follower network, $n = 1000$, $T = 40$)**:
  - `Papers.arxiv_2012_00260.example1Model`: scalar (`Unit`) model with $A^0_t = 1$,
    $B^0_t = 0.8$, $D^0_t = 0.1$, $A_t = 1$, $B_t = 0.9$, $D_t = 0.05$, $E_t = 0.15$,
    $Q^0_t = 1$, $R^0_t = 200$, $F_t = 20$, $Q_t = 2$, $P_t = 5$, $R_t = 100$, $H_t = 1$.
  - `Papers.arxiv_2012_00260.satisfiesPosAssump_example1Model`: verification that
    `example1Model.SatisfiesPosAssump 40` holds (establishing non-vacuity of the main hypotheses).
  - `Papers.arxiv_2012_00260.example1_nearOptimality`: instantiation of Theorem 2
    (`proposedStrategy_isEpsOptimalStrategyFamily`) for Example 1 with $\mu_x = 2$,
    $\Sigma_x = 4/3$ ($\mathrm{Uniform}[0, 4]$), and $\Sigma_w = 0.05$.
- **Example 2 (leaderless consensus network, $n = 100$, $T = 40$)**:
  - `Papers.arxiv_2012_00260.example2Model`: scalar (`Unit`) leaderless model parameterized by
    any $r_0 > 0$ (setting $R^0_t = r_0$ so $\bar{R}_t \succ 0$ holds uniformly while $B^0_t = 0$,
    $D^0_t = 0$, $Q^0_t = 0$, $A_t = 1$, $B_t = 0.5$, $D_t = 0.05$, $E_t = 0$, $Q_t = 0.1$,
    $P_t = 20$, $R_t = 100$, $H_t = 0.5$, $F_t = 60$).
  - `Papers.arxiv_2012_00260.isLeaderless_example2Model` and
    `Papers.arxiv_2012_00260.satisfiesPosAssump_example2Model`: joint verification of
    `IsLeaderless 40` and `SatisfiesPosAssump 40`.
  - `Papers.arxiv_2012_00260.example2_nearOptimality`: instantiation of Corollary 1
    (`leaderless_proposedStrategy_isEpsOptimal`) for Example 2 with $\mu_x = 3$ and
    $\Sigma_w = 0.02$.

## Source correspondence

- `Finalextended.tex` (`arXiv:2012.00260v1`), Section IV:
  - Example 1 (lines 668–682): `example1Model`, `satisfiesPosAssump_example1Model`,
    `example1_nearOptimality`.
  - Example 2 (lines 687–702): `example2Model`, `isLeaderless_example2Model`,
    `satisfiesPosAssump_example2Model`, `example2_nearOptimality`.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2012_00260
open ProbabilityTheory MeasureTheory

section ScalarMatrixHelpers

private lemma unit_matrix_isSymm (M : Matrix Unit Unit ℝ) : M.IsSymm := by
  ext ⟨⟩ ⟨⟩; rfl

private lemma unit_matrix_posSemidef {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of fun _ _ : Unit ↦ c).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (unit_matrix_isSymm _)) fun v ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Fintype.univ_punit, Finset.sum_singleton,
    Matrix.of_apply, star_trivial]
  have hv : 0 ≤ v () * v () := mul_self_nonneg (v ())
  nlinarith

private lemma unit_matrix_posDef {c : ℝ} (hc : 0 < c) :
    (Matrix.of fun _ _ : Unit ↦ c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (unit_matrix_isSymm _)) fun v hv ↦ ?_
  have hv0 : v () ≠ 0 := fun h ↦ hv (funext fun ⟨⟩ ↦ h)
  simp only [dotProduct, Matrix.mulVec, Fintype.univ_punit, Finset.sum_singleton,
    Matrix.of_apply, star_trivial]
  have hvpos : 0 < v () * v () := mul_self_pos.mpr hv0
  nlinarith

private lemma unit_block2x2_posSemidef {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hdet : b ^ 2 ≤ a * d) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ a) (Matrix.of fun _ _ : Unit ↦ b)
      (Matrix.of fun _ _ : Unit ↦ b) (Matrix.of fun _ _ : Unit ↦ d)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ?_) fun v ↦ ?_
  · ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;> rfl
  · simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, star_trivial]
    set x := v (Sum.inl ())
    set y := v (Sum.inr ())
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      subst hb0
      have hy : 0 ≤ y * y := mul_self_nonneg y
      nlinarith
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hsq : 0 ≤ (a * x + b * y) ^ 2 := sq_nonneg _
      have hy : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith

end ScalarMatrixHelpers

section Example1

/-- **Example 1 model**: $1 \times 1$ leader-follower network with
$A^0_t = 1$, $B^0_t = 0.8$, $D^0_t = 0.1$, $A_t = 1$, $B_t = 0.9$, $D_t = 0.05$, $E_t = 0.15$,
$Q^0_t = 1$, $R^0_t = 200$, $F_t = 20$, $Q_t = 2$, $P_t = 5$, $R_t = 100$, $H_t = 1$. -/
noncomputable def example1Model : LeaderFollowerModel Unit Unit where
  a0 _ := Matrix.of fun _ _ ↦ 1
  b0 _ := Matrix.of fun _ _ ↦ (4 : ℝ) / 5
  d0 _ := Matrix.of fun _ _ ↦ (1 : ℝ) / 10
  a _ := Matrix.of fun _ _ ↦ 1
  b _ := Matrix.of fun _ _ ↦ (9 : ℝ) / 10
  d _ := Matrix.of fun _ _ ↦ (1 : ℝ) / 20
  e _ := Matrix.of fun _ _ ↦ (3 : ℝ) / 20
  q0 _ := Matrix.of fun _ _ ↦ 1
  r0 _ := Matrix.of fun _ _ ↦ 200
  f _ := Matrix.of fun _ _ ↦ 20
  q _ := Matrix.of fun _ _ ↦ 2
  p _ := Matrix.of fun _ _ ↦ 5
  r _ := Matrix.of fun _ _ ↦ 100
  h _ := Matrix.of fun _ _ ↦ 1

/-- Joint verification of Assumption 1 (`SatisfiesPosAssump 40`) on `example1Model`:
$Q_t + P_t + H_t = 8 \ge 0$, $\bar{Q}_t = \begin{bmatrix} 26 & -25 \\ -25 & 27 \end{bmatrix}
\succeq 0$ ($\det \bar{Q}_t = 702 - 625 = 77 > 0$), $R_t = 100 > 0$, and $R^0_t = 200 > 0$. -/
theorem satisfiesPosAssump_example1Model : example1Model.SatisfiesPosAssump 40 := by
  refine ⟨fun t _ ↦ ⟨unit_matrix_isSymm _, unit_matrix_isSymm _, unit_matrix_isSymm _,
    unit_matrix_isSymm _, unit_matrix_isSymm _, unit_matrix_isSymm _, unit_matrix_isSymm _⟩,
    fun t _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have hEq : example1Model.q t + example1Model.p t + example1Model.h t =
        Matrix.of fun _ _ : Unit ↦ (8 : ℝ) := by
      ext ⟨⟩ ⟨⟩; simp [example1Model]; norm_num
    rw [hEq]
    exact unit_matrix_posSemidef (by norm_num)
  · have hEq : example1Model.barQ t =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (26 : ℝ))
          (Matrix.of fun _ _ : Unit ↦ (-25 : ℝ))
          (Matrix.of fun _ _ : Unit ↦ (-25 : ℝ))
          (Matrix.of fun _ _ : Unit ↦ (27 : ℝ)) := by
      ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
        simp [LeaderFollowerModel.barQ_def, example1Model] <;> norm_num
    rw [hEq]
    exact unit_block2x2_posSemidef (by norm_num) (by norm_num) (by norm_num)
  · exact unit_matrix_posDef (by norm_num)
  · exact unit_matrix_posDef (by norm_num)

/-- **Example 1 near-optimality instantiation ($T = 40$, $n = 1000$, $\mu_x = 2$,
$\Sigma_x = 4/3$, $\Sigma_w = 0.05$)**: instantiates Theorem 2 on `example1Model` and specializes
to population size $n = 1000$. -/
theorem example1_nearOptimality
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (prim : ∀ n, PrimitiveVars (Ω n) Unit n)
    (hIndep : ∀ n, 0 < n → IsPrimitiveIndep (P n) (prim n) 40)
    (hNoise : ∀ n, 0 < n → SatisfiesNoiseAssump (P n) (prim n) 40
      (fun _ ↦ 2) (Matrix.of fun _ _ ↦ (4 : ℝ) / 3) (Matrix.of fun _ _ ↦ (1 : ℝ) / 20)) :
    IsEpsOptimalStrategyFamily example1Model 40 Ω P prim
      (fun n ↦ proposedStrategy example1Model 40 n (fun _ ↦ 2))
      (fun n ↦ generalDiscrepancyCoeff example1Model 40
        (Matrix.of fun _ _ ↦ (4 : ℝ) / 3) (Matrix.of fun _ _ ↦ (1 : ℝ) / 20) / (n : ℝ)) :=
  proposedStrategy_isEpsOptimalStrategyFamily example1Model (by decide)
    satisfiesPosAssump_example1Model Ω P prim hIndep hNoise

end Example1

section Example2

/-- **Example 2 leaderless model**: $1 \times 1$ leaderless consensus
network with $A^0_t = 1$, $B^0_t = 0$, $D^0_t = 0$, $A_t = 1$, $B_t = 0.5$, $D_t = 0.05$,
$E_t = 0$, $Q^0_t = 0$, $R^0_t = r_0 > 0$, $Q_t = 0.1$, $P_t = 20$, $R_t = 100$, $H_t = 0.5$,
$F_t = 60$. Because $B^0_t = 0$, the Riccati gains and closed-loop trajectories are independent of
$r_0 > 0$. -/
noncomputable def example2Model (r0 : ℝ) : LeaderFollowerModel Unit Unit where
  a0 _ := Matrix.of fun _ _ ↦ 1
  b0 _ := 0
  d0 _ := 0
  a _ := Matrix.of fun _ _ ↦ 1
  b _ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
  d _ := Matrix.of fun _ _ ↦ (1 : ℝ) / 20
  e _ := 0
  q0 _ := 0
  r0 _ := Matrix.of fun _ _ ↦ r0
  f _ := Matrix.of fun _ _ ↦ 60
  q _ := Matrix.of fun _ _ ↦ (1 : ℝ) / 10
  p _ := Matrix.of fun _ _ ↦ 20
  r _ := Matrix.of fun _ _ ↦ 100
  h _ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2

/-- `example2Model r0` is leaderless on `Finset.Icc 1 40` for every $r_0$. -/
theorem isLeaderless_example2Model (r0 : ℝ) : (example2Model r0).IsLeaderless 40 :=
  fun _ _ ↦ ⟨rfl, rfl, rfl⟩

/-- Joint verification of Assumption 1 (`SatisfiesPosAssump 40`) on `example2Model r0` for any
$r_0 > 0$: $Q_t + P_t + H_t = 20.6 \ge 0$,
$\bar{Q}_t = \begin{bmatrix} 80 & -80 \\ -80 & 80.1 \end{bmatrix} \succeq 0$
($\det \bar{Q}_t = 6408 - 6400 = 8 > 0$), $R_t = 100 > 0$, and $R^0_t = r_0 > 0$. -/
theorem satisfiesPosAssump_example2Model {r0 : ℝ} (hr0 : 0 < r0) :
    (example2Model r0).SatisfiesPosAssump 40 := by
  refine ⟨fun t _ ↦ ⟨unit_matrix_isSymm _, unit_matrix_isSymm _, unit_matrix_isSymm _,
    unit_matrix_isSymm _, unit_matrix_isSymm _, unit_matrix_isSymm _, unit_matrix_isSymm _⟩,
    fun t _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have hEq : (example2Model r0).q t + (example2Model r0).p t + (example2Model r0).h t =
        Matrix.of fun _ _ : Unit ↦ (103 : ℝ) / 5 := by
      ext ⟨⟩ ⟨⟩; simp [example2Model]; norm_num
    rw [hEq]
    exact unit_matrix_posSemidef (by norm_num)
  · have hEq : (example2Model r0).barQ t =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (80 : ℝ))
          (Matrix.of fun _ _ : Unit ↦ (-80 : ℝ))
          (Matrix.of fun _ _ : Unit ↦ (-80 : ℝ))
          (Matrix.of fun _ _ : Unit ↦ (801 : ℝ) / 10) := by
      ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
        simp [LeaderFollowerModel.barQ_def, example2Model] <;> norm_num
    rw [hEq]
    exact unit_block2x2_posSemidef (by norm_num) (by norm_num) (by norm_num)
  · exact unit_matrix_posDef (by norm_num)
  · exact unit_matrix_posDef hr0

/-- **Example 2 leaderless near-optimality instantiation ($T = 40$, $n = 100$, reference
$\mu_x = 3$, $\Sigma_w = 0.02$)**: instantiates Corollary 1
(`leaderless_proposedStrategy_isEpsOptimal`) on `example2Model 1`. -/
theorem example2_nearOptimality
    {SigmaX : Matrix Unit Unit ℝ}
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (prim : ∀ n, PrimitiveVars (Ω n) Unit n)
    (hIndep : ∀ n, 0 < n → IsPrimitiveIndep (P n) (prim n) 40)
    (hNoise : ∀ n, 0 < n → SatisfiesNoiseAssump (P n) (prim n) 40
      (fun _ ↦ 3) SigmaX (Matrix.of fun _ _ ↦ (1 : ℝ) / 50)) :
    IsEpsOptimalStrategyFamily (example2Model 1) 40 Ω P prim
      (fun n ↦ proposedStrategy (example2Model 1) 40 n (fun _ ↦ 3))
      (fun n ↦ decoupledDiscrepancyCoeff (example2Model 1) 40
        SigmaX (Matrix.of fun _ _ ↦ (1 : ℝ) / 50) / (n : ℝ)) :=
  leaderless_proposedStrategy_isEpsOptimal (example2Model 1) (by decide)
    (satisfiesPosAssump_example2Model zero_lt_one) (isLeaderless_example2Model 1)
    Ω P prim hIndep hNoise

end Example2

end Papers.arxiv_2012_00260
