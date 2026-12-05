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

public import Papers.arxiv_2012_00260.ErrorDynamics
public import Papers.arxiv_2012_00260.StochasticLQR

import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Stage-Cost Decomposition and Causal $L^2$ Regularity

Formalization of the centered-deviation stage-cost decomposition (Section III, Eqs. (374)–(421))
and admissibility / causal factorization of trajectories
for Baharloo, Arabneydi, and Aghdam, *Near-Optimal Control Strategy in Leader-Follower Networks: A
Case Study for Linear Quadratic Mean-Field Teams* (`arXiv:2012.00260v1`).

## Main declarations

- **Centered-deviation stage-cost decomposition**:
  `Papers.arxiv_2012_00260.stageCost_eq_bar_add_breve`.
- **Admissibility of the proposed decentralized strategy**:
  `Papers.arxiv_2012_00260.isAdmissibleStrategy_proposedStrategy`.
- **$L^2$ regularity and causal factorization helpers**:
  `Papers.arxiv_2012_00260.memLp_proposed_all`,
  `Papers.arxiv_2012_00260.memLp_opt_all`,
  `Papers.arxiv_2012_00260.closedLoop_factors_pastIdx`,
  `Papers.arxiv_2012_00260.opt_factors_pastIdx`,
  `Papers.arxiv_2012_00260.stepNoise_factors_stepIdx`.

## Source correspondence

- `Finalextended.tex` (`arXiv:2012.00260v1`), Section III:
  - Eqs. (374)–(421): `stageCost_eq_bar_add_breve`.
  - Admissibility: `isAdmissibleStrategy_proposedStrategy`.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2012_00260
open ProbabilityTheory MeasureTheory

/-! ### Section 1: Centered-deviation decomposition of the per-step network cost -/
section StageCostDecomposition

private lemma sum_sub_ensembleMean_eq_zero {ι : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → ι → ℝ) :
    (∑ i : Fin n, (x i - ensembleMean x)) = 0 := by
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext k
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_sub_distrib,
    ensembleMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hnNe, one_mul, sub_self]

private lemma dotProduct_mulVec_sum_right {ι κ : Type*} [Fintype ι] (d : ι → ℝ)
    (S : Matrix ι ι ℝ) (s : Finset κ) (f : κ → ι → ℝ) :
    (∑ i ∈ s, d ⬝ᵥ (S *ᵥ f i)) = d ⬝ᵥ (S *ᵥ (∑ i ∈ s, f i)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]

private lemma inv_n_sum_quad_eq_mean_add_centered {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (x : Fin n → ι → ℝ) (c : ι → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - c) ⬝ᵥ (S *ᵥ (x i - c)) =
      (ensembleMean x - c) ⬝ᵥ (S *ᵥ (ensembleMean x - c)) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - ensembleMean x) ⬝ᵥ (S *ᵥ (x i - ensembleMean x)) := by
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let xb := ensembleMean x
  let d := xb - c
  have hsplit : ∀ i : Fin n, x i - c = (x i - xb) + d := fun i ↦ by
    ext k; simp only [Pi.sub_apply, Pi.add_apply, d]; ring
  have hterm : ∀ i : Fin n, (x i - c) ⬝ᵥ (S *ᵥ (x i - c)) =
      (x i - xb) ⬝ᵥ (S *ᵥ (x i - xb)) + d ⬝ᵥ (S *ᵥ d) + 2 * (d ⬝ᵥ (S *ᵥ (x i - xb))) := fun i ↦ by
    rw [hsplit i, Matrix.IsSymm.add_dotProduct_mulVec_add hS (x i - xb) d,
      Matrix.IsSymm.dotProduct_mulVec_comm (x := x i - xb) (y := d) hS]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [dotProduct_mulVec_sum_right, sum_sub_ensembleMean_eq_zero hn x, Matrix.mulVec_zero,
    dotProduct_zero, mul_zero, add_zero, mul_add, ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe,
    one_mul]
  ring

private lemma pairwise_quad_eq_centered {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (x : Fin n → ι → ℝ) :
    (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ⬝ᵥ (H *ᵥ (x i - x j)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - ensembleMean x) ⬝ᵥ (H *ᵥ (x i - ensembleMean x)) := by
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let b : Fin n → ι → ℝ := fun i ↦ x i - ensembleMean x
  have hsub : ∀ i j : Fin n, x i - x j = b i - b j := fun i j ↦ by
    ext k; simp only [Pi.sub_apply, b]; ring
  have hterm : ∀ i j : Fin n, (x i - x j) ⬝ᵥ (H *ᵥ (x i - x j)) =
      b i ⬝ᵥ (H *ᵥ b i) + b j ⬝ᵥ (H *ᵥ b j) - 2 * (b i ⬝ᵥ (H *ᵥ b j)) := fun i j ↦ by
    rw [hsub i j, sub_eq_add_neg, Matrix.IsSymm.add_dotProduct_mulVec_add hH (b i) (-b j)]
    simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hcross : ∑ i : Fin n, ∑ j : Fin n, b i ⬝ᵥ (H *ᵥ b j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [dotProduct_mulVec_sum_right, sum_sub_ensembleMean_eq_zero hn x, Matrix.mulVec_zero,
      dotProduct_zero]
  rw [hcross, mul_zero, sub_zero, ← two_mul,
    show (2 * (n : ℝ) ^ 2)⁻¹ * (2 * ((n : ℝ) * ∑ i : Fin n, b i ⬝ᵥ (H *ᵥ b i))) =
      ((2 * (n : ℝ) ^ 2)⁻¹ * (2 * (n : ℝ))) * ∑ i : Fin n, b i ⬝ᵥ (H *ᵥ b i) by ring,
    show (2 * (n : ℝ) ^ 2)⁻¹ * (2 * (n : ℝ)) = (n : ℝ)⁻¹ by field_simp]

/-- Exact decomposition of `stageCost` into the aggregate `(x^0_t, \bar{x}_t)` quadratic cost
plus the mean centered-deviation quadratic cost over followers `i : Fin n` (Eqs. (374)–(421)). -/
theorem stageCost_eq_bar_add_breve {dx du : Type*} [Fintype dx] [Fintype du]
    (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n) {t : ℕ}
    (hSymm : (M.q0 t).IsSymm ∧ (M.f t).IsSymm ∧ (M.r0 t).IsSymm ∧
      (M.q t).IsSymm ∧ (M.p t).IsSymm ∧ (M.r t).IsSymm ∧ (M.h t).IsSymm)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    stageCost M t x0 x u0 u =
      (Sum.elim x0 (ensembleMean x)) ⬝ᵥ (M.barQ t *ᵥ Sum.elim x0 (ensembleMean x)) +
        (Sum.elim u0 (ensembleMean u)) ⬝ᵥ (M.barR t *ᵥ Sum.elim u0 (ensembleMean u)) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((x i - ensembleMean x) ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ (x i - ensembleMean x)) +
            (u i - ensembleMean u) ⬝ᵥ (M.r t *ᵥ (u i - ensembleMean u))) := by
  rcases hSymm with ⟨_, hf, _, hq, hp, hr, hh⟩
  rw [stageCost_def, LeaderFollowerModel.barQ_def, LeaderFollowerModel.barR_def]
  simp_rw [Finset.sum_add_distrib]
  rw [mul_add, mul_add]
  have hQ0 := inv_n_sum_quad_eq_mean_add_centered hn hq x 0
  simp only [sub_zero] at hQ0
  have hP0 := inv_n_sum_quad_eq_mean_add_centered hn hp x x0
  have hR0 := inv_n_sum_quad_eq_mean_add_centered hn hr u 0
  simp only [sub_zero] at hR0
  have hH0 := pairwise_quad_eq_centered hn hh x
  rw [hQ0, hP0, hR0, hH0]
  have hp' : x0 ⬝ᵥ (M.p t *ᵥ ensembleMean x) = ensembleMean x ⬝ᵥ (M.p t *ᵥ x0) :=
    Matrix.IsSymm.dotProduct_mulVec_comm hp
  have hf' : x0 ⬝ᵥ (M.f t *ᵥ ensembleMean x) = ensembleMean x ⬝ᵥ (M.f t *ᵥ x0) :=
    Matrix.IsSymm.dotProduct_mulVec_comm hf
  have hbarQ : (Sum.elim x0 (ensembleMean x)) ⬝ᵥ
      (Matrix.fromBlocks (M.q0 t + M.p t + M.f t) (-M.p t - M.f t) (-M.p t - M.f t)
        (M.q t + M.p t + M.f t) *ᵥ Sum.elim x0 (ensembleMean x)) =
      x0 ⬝ᵥ (M.q0 t *ᵥ x0) + (ensembleMean x - x0) ⬝ᵥ (M.f t *ᵥ (ensembleMean x - x0)) +
        ensembleMean x ⬝ᵥ (M.q t *ᵥ ensembleMean x) +
        (ensembleMean x - x0) ⬝ᵥ (M.p t *ᵥ (ensembleMean x - x0)) := by
    rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    change x0 ⬝ᵥ ((M.q0 t + M.p t + M.f t) *ᵥ x0 + (-M.p t - M.f t) *ᵥ ensembleMean x) +
      ensembleMean x ⬝ᵥ ((-M.p t - M.f t) *ᵥ x0 + (M.q t + M.p t + M.f t) *ᵥ ensembleMean x) = _
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.mulVec_sub,
      dotProduct_add, dotProduct_sub, sub_dotProduct, dotProduct_neg, hp', hf']
    ring
  have hbarR : (Sum.elim u0 (ensembleMean u)) ⬝ᵥ
      (Matrix.fromBlocks (M.r0 t) 0 0 (M.r t) *ᵥ Sum.elim u0 (ensembleMean u)) =
      u0 ⬝ᵥ (M.r0 t *ᵥ u0) + ensembleMean u ⬝ᵥ (M.r t *ᵥ ensembleMean u) := by
    rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.dotProduct_block]
    rfl
  rw [hbarQ, hbarR]
  simp_rw [Matrix.add_mulVec, dotProduct_add]
  simp only [Finset.sum_add_distrib, mul_add]
  ring

end StageCostDecomposition

/-! ### Section 2: Trajectory $L^2$ regularity, admissibility, and causal independence -/
section TrajectoryRegularityAndCausality

variable {Ω dx du : Type*} [MeasurableSpace Ω]

/-- Componentwise $L^2$ regularity of `leaderRollout` and `followerRollout` under $L^2$ primitives
and controls. -/
theorem memLp_sysRollout [Fintype dx] [Fintype du] {P : Measure Ω}
    (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) {u0 : ℕ → Ω → du → ℝ} {u : ℕ → Fin n → Ω → du → ℝ} {T : ℕ}
    (hx0 : ∀ k, MemLp (fun ω ↦ prim.x0Init ω k) 2 P)
    (hx : ∀ i k, MemLp (fun ω ↦ prim.xInit i ω k) 2 P)
    (hw0 : ∀ s ∈ Finset.Icc 1 (T - 1), ∀ k, MemLp (fun ω ↦ prim.w0 s ω k) 2 P)
    (hw : ∀ s ∈ Finset.Icc 1 (T - 1), ∀ i k, MemLp (fun ω ↦ prim.w s i ω k) 2 P)
    (hu0 : ∀ s ∈ Finset.Icc 1 (T - 1), ∀ j, MemLp (fun ω ↦ u0 s ω j) 2 P)
    (hu : ∀ s ∈ Finset.Icc 1 (T - 1), ∀ i j, MemLp (fun ω ↦ u s i ω j) 2 P)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    (∀ k, MemLp (fun ω ↦ leaderRollout M prim u0 u t ω k) 2 P) ∧
      ∀ i k, MemLp (fun ω ↦ followerRollout M prim u0 u t i ω k) 2 P := by
  revert ht
  induction t with
  | zero => intro ht; exact absurd (Finset.mem_Icc.mp ht).1 (by omega)
  | succ s ih =>
    intro ht
    rcases eq_or_ne s 0 with rfl | hs0
    · exact ⟨hx0, hx⟩
    · have hsT : s + 1 ≤ T := (Finset.mem_Icc.mp ht).2
      have hsSub : s ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsIcc : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases ih hsIcc with ⟨ih0, ihF⟩
      have hBar : ∀ k,
          MemLp (fun ω ↦ ensembleMean (fun i ↦ followerRollout M prim u0 u s i ω) k) 2 P :=
        memLp_ensembleMean ihF
      refine ⟨fun k ↦ ?_, fun i k ↦ ?_⟩
      · have hEq : (fun ω ↦ leaderRollout M prim u0 u (s + 1) ω k) = fun ω ↦
            ((M.a0 s *ᵥ leaderRollout M prim u0 u s ω) k + (M.b0 s *ᵥ u0 s ω) k +
              (M.d0 s *ᵥ ensembleMean (fun i ↦ followerRollout M prim u0 u s i ω)) k) +
              prim.w0 s ω k :=
          funext fun ω ↦ congrFun (leaderRollout_succ M prim u0 u (by omega : 1 ≤ s) ω) k
        rw [hEq]
        exact (((memLp_mulVec (M.a0 s) ih0 k).add (memLp_mulVec (M.b0 s) (hu0 s hsSub) k)).add
          (memLp_mulVec (M.d0 s) hBar k)).add (hw0 s hsSub k)
      · have hEq : (fun ω ↦ followerRollout M prim u0 u (s + 1) i ω k) = fun ω ↦
            ((M.a s *ᵥ followerRollout M prim u0 u s i ω) k + (M.b s *ᵥ u s i ω) k +
              (M.d s *ᵥ ensembleMean (fun j ↦ followerRollout M prim u0 u s j ω)) k +
              (M.e s *ᵥ leaderRollout M prim u0 u s ω) k) + prim.w s i ω k :=
          funext fun ω ↦ congrFun (followerRollout_succ M prim u0 u (by omega : 1 ≤ s) i ω) k
        rw [hEq]
        exact ((((memLp_mulVec (M.a s) (ihF i) k).add (memLp_mulVec (M.b s) (hu s hsSub i) k)).add
          (memLp_mulVec (M.d s) hBar k)).add (memLp_mulVec (M.e s) ih0 k)).add
          (hw s hsSub i k)

private lemma measurable_approxZFromHist [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) : Measurable (approxZFromHist M T μx t) := by
  induction t with
  | zero => exact measurable_const
  | succ k ih =>
    cases k with
    | zero => exact measurable_const
    | succ m =>
      rw [funext (approxZFromHist_succ M T μx (t := m + 1) (by omega))]
      have hSub : Measurable (fun (hist : Fin (m + 2) → dx → ℝ) (s : Fin (m + 1)) ↦
          hist s.castSucc) :=
        measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.castSucc
      fun_prop

/-- Componentwise $L^2$ regularity of all proposed closed-loop states, mean-field approximations,
and controls. -/
theorem memLp_proposed_all [Fintype dx] [Fintype du] [DecidableEq du] {P : Measure Ω}
    [IsFiniteMeasure P] (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    {T : ℕ} {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    (∀ k, MemLp (fun ω ↦ propLeaderState M prim T μx t ω k) 2 P) ∧
      (∀ i k, MemLp (fun ω ↦ propFollowerState M prim T μx t i ω k) 2 P) ∧
      (∀ k, MemLp (fun ω ↦ approxZ M prim T μx t ω k) 2 P) ∧
      (∀ j, MemLp (fun ω ↦ propLeaderControl M prim T μx t ω j) 2 P) ∧
      ∀ i j, MemLp (fun ω ↦ propFollowerControl M prim T μx t i ω j) 2 P := by
  rcases hNoise with ⟨_, hx, _, hw, hx0, hw0⟩
  have hCtrl : ∀ s : ℕ, 1 ≤ s →
      (∀ k, MemLp (fun ω ↦ propLeaderState M prim T μx s ω k) 2 P) →
      (∀ i k, MemLp (fun ω ↦ propFollowerState M prim T μx s i ω k) 2 P) →
      (∀ k, MemLp (fun ω ↦ approxZ M prim T μx s ω k) 2 P) →
      (∀ j, MemLp (fun ω ↦ propLeaderControl M prim T μx s ω j) 2 P) ∧
        ∀ i j, MemLp (fun ω ↦ propFollowerControl M prim T μx s i ω j) 2 P :=
      fun s hs hL hF hZ ↦ ⟨fun j ↦ by
        simp_rw [propLeaderControl_apply M prim T μx hs]
        exact (memLp_mulVec (M.barL11 T s) hL j).add (memLp_mulVec (M.barL12 T s) hZ j),
      fun i j ↦ by
        simp_rw [propFollowerControl_apply M prim T μx hs]
        exact ((memLp_mulVec (M.breveL T s) (hF i) j).add
          (memLp_mulVec (M.barL21 T s) hL j)).add
          (memLp_mulVec (M.barL22 T s - M.breveL T s) hZ j)⟩
  revert ht
  induction t with
  | zero => intro ht; exact absurd (Finset.mem_Icc.mp ht).1 (by omega)
  | succ s ih =>
    intro ht
    rcases eq_or_ne s 0 with rfl | hs0
    · have hL : ∀ k, MemLp (fun ω ↦ propLeaderState M prim T μx 1 ω k) 2 P := fun k ↦ by
        simpa [propLeaderState_one] using hx0 k
      have hF : ∀ i k, MemLp (fun ω ↦ propFollowerState M prim T μx 1 i ω k) 2 P :=
          fun i k ↦ by
        simpa [propFollowerState_one] using (hx i).1 k
      have hZ : ∀ k, MemLp (fun ω ↦ approxZ M prim T μx 1 ω k) 2 P := fun k ↦ by
        simp only [approxZ_one]; exact memLp_const (μx k)
      rcases hCtrl 1 le_rfl hL hF hZ with ⟨hU0, hU⟩
      exact ⟨hL, hF, hZ, hU0, hU⟩
    · have hsT : s + 1 ≤ T := (Finset.mem_Icc.mp ht).2
      have hsIcc : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases ih hsIcc with ⟨ihL, ihF, ihZ, ihU0, ihU⟩
      have hBar : ∀ k,
          MemLp (fun ω ↦ ensembleMean (fun i ↦ propFollowerState M prim T μx s i ω) k) 2 P :=
        memLp_ensembleMean ihF
      have hL : ∀ k, MemLp (fun ω ↦ propLeaderState M prim T μx (s + 1) ω k) 2 P := fun k ↦ by
        have hEq : (fun ω ↦ propLeaderState M prim T μx (s + 1) ω k) = fun ω ↦
            ((M.a0 s *ᵥ propLeaderState M prim T μx s ω) k +
              (M.b0 s *ᵥ propLeaderControl M prim T μx s ω) k +
              (M.d0 s *ᵥ ensembleMean (fun i ↦ propFollowerState M prim T μx s i ω)) k) +
              prim.w0 s ω k :=
          funext fun ω ↦ congrFun (propLeaderState_succ M prim T μx (by omega : 1 ≤ s) ω) k
        rw [hEq]
        exact (((memLp_mulVec (M.a0 s) ihL k).add (memLp_mulVec (M.b0 s) ihU0 k)).add
          (memLp_mulVec (M.d0 s) hBar k)).add ((hw0 s hsIcc).1 k)
      have hF : ∀ i k, MemLp (fun ω ↦ propFollowerState M prim T μx (s + 1) i ω k) 2 P :=
          fun i k ↦ by
        have hEq : (fun ω ↦ propFollowerState M prim T μx (s + 1) i ω k) = fun ω ↦
            ((M.a s *ᵥ propFollowerState M prim T μx s i ω) k +
              (M.b s *ᵥ propFollowerControl M prim T μx s i ω) k +
              (M.d s *ᵥ ensembleMean (fun j ↦ propFollowerState M prim T μx s j ω)) k +
              (M.e s *ᵥ propLeaderState M prim T μx s ω) k) + prim.w s i ω k :=
          funext fun ω ↦ congrFun (propFollowerState_succ M prim T μx (by omega : 1 ≤ s) i ω) k
        rw [hEq]
        exact ((((memLp_mulVec (M.a s) (ihF i) k).add (memLp_mulVec (M.b s) (ihU i) k)).add
          (memLp_mulVec (M.d s) hBar k)).add (memLp_mulVec (M.e s) ihL k)).add
          ((hw s hsIcc i).1 k)
      have hZ : ∀ k, MemLp (fun ω ↦ approxZ M prim T μx (s + 1) ω k) 2 P := fun k ↦ by
        simp_rw [approxZ_succ M prim T μx (by omega : 1 ≤ s)]
        exact (memLp_mulVec (M.a s + M.b s * M.barL22 T s + M.d s) ihZ k).add
          (memLp_mulVec (M.b s * M.barL21 T s + M.e s) ihL k)
      rcases hCtrl (s + 1) (by omega) hL hF hZ with ⟨hU0, hU⟩
      exact ⟨hL, hF, hZ, hU0, hU⟩

/-- Under `SatisfiesNoiseAssump`, the proposed strategy `proposedStrategy M T n μx` is
admissible (`IsAdmissibleStrategy`). -/
theorem isAdmissibleStrategy_proposedStrategy [Fintype dx] [Fintype du] [DecidableEq du]
    {P : Measure Ω} [IsFiniteMeasure P] (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) {T : ℕ} {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW) :
    IsAdmissibleStrategy P M prim T (proposedStrategy M T n μx) := by
  rw [isAdmissibleStrategy_iff]
  intro t ht
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hg0 := funext (proposedStrategy_g0 M T n μx ht1)
  have hgi : ∀ i : Fin n, Function.uncurry ((proposedStrategy M T n μx).gi i t) = fun p ↦
      M.breveL T t *ᵥ p.1 + M.barL21 T t *ᵥ p.2 ⟨t - 1, Nat.sub_lt ht1 Nat.zero_lt_one⟩ +
        (M.barL22 T t - M.breveL T t) *ᵥ approxZFromHist M T μx t p.2 :=
    fun i ↦ funext fun ⟨xi, hist⟩ ↦ proposedStrategy_gi M T n μx i ht1 xi hist
  have hZ := measurable_approxZFromHist M T μx t
  rcases memLp_proposed_all M prim hNoise ht with ⟨_, _, _, hU0, hU⟩
  exact ⟨by rw [hg0]; fun_prop, fun i ↦ by rw [hgi i]; fun_prop, hU0, hU⟩

/-- Componentwise $L^2$ regularity of all centralized optimal states and controls. -/
theorem memLp_opt_all [Fintype dx] [Fintype du] [DecidableEq du] {P : Measure Ω}
    (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n) {T : ℕ}
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    (∀ k, MemLp (fun ω ↦ optLeaderState M prim T t ω k) 2 P) ∧
      (∀ i k, MemLp (fun ω ↦ optFollowerState M prim T t i ω k) 2 P) ∧
      (∀ j, MemLp (fun ω ↦ optLeaderControl M prim T t ω j) 2 P) ∧
      ∀ i j, MemLp (fun ω ↦ optFollowerControl M prim T t i ω j) 2 P := by
  rcases hNoise with ⟨_, hx, _, hw, hx0, hw0⟩
  have hCtrl : ∀ s : ℕ,
      (∀ k, MemLp (fun ω ↦ optLeaderState M prim T s ω k) 2 P) →
      (∀ i k, MemLp (fun ω ↦ optFollowerState M prim T s i ω k) 2 P) →
      (∀ j, MemLp (fun ω ↦ optLeaderControl M prim T s ω j) 2 P) ∧
        ∀ i j, MemLp (fun ω ↦ optFollowerControl M prim T s i ω j) 2 P := fun s hL hF ↦
    ⟨fun j ↦ (memLp_mulVec (M.barL11 T s) hL j).add
        (memLp_mulVec (M.barL12 T s) (memLp_ensembleMean hF) j),
      fun i j ↦ ((memLp_mulVec (M.breveL T s) (hF i) j).add
        (memLp_mulVec (M.barL21 T s) hL j)).add
        (memLp_mulVec (M.barL22 T s - M.breveL T s) (memLp_ensembleMean hF) j)⟩
  revert ht
  induction t with
  | zero => intro ht; exact absurd (Finset.mem_Icc.mp ht).1 (by omega)
  | succ s ih =>
    intro ht
    rcases eq_or_ne s 0 with rfl | hs0
    · have hL : ∀ k, MemLp (fun ω ↦ optLeaderState M prim T 1 ω k) 2 P := fun k ↦ hx0 k
      have hF : ∀ i k, MemLp (fun ω ↦ optFollowerState M prim T 1 i ω k) 2 P :=
        fun i k ↦ (hx i).1 k
      rcases hCtrl 1 hL hF with ⟨hV0, hV⟩
      exact ⟨hL, hF, hV0, hV⟩
    · have hsT : s + 1 ≤ T := (Finset.mem_Icc.mp ht).2
      have hsIcc : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases ih hsIcc with ⟨ihL, ihF, ihV0, ihV⟩
      have hBar : ∀ k,
          MemLp (fun ω ↦ ensembleMean (fun i ↦ optFollowerState M prim T s i ω) k) 2 P :=
        memLp_ensembleMean ihF
      have hL : ∀ k, MemLp (fun ω ↦ optLeaderState M prim T (s + 1) ω k) 2 P := fun k ↦ by
        have hEq : (fun ω ↦ optLeaderState M prim T (s + 1) ω k) = fun ω ↦
            ((M.a0 s *ᵥ optLeaderState M prim T s ω) k +
              (M.b0 s *ᵥ optLeaderControl M prim T s ω) k +
              (M.d0 s *ᵥ ensembleMean (fun i ↦ optFollowerState M prim T s i ω)) k) +
              prim.w0 s ω k :=
          funext fun ω ↦ congrFun (optLeaderState_succ M prim T (by omega : 1 ≤ s) ω) k
        rw [hEq]
        exact (((memLp_mulVec (M.a0 s) ihL k).add (memLp_mulVec (M.b0 s) ihV0 k)).add
          (memLp_mulVec (M.d0 s) hBar k)).add ((hw0 s hsIcc).1 k)
      have hF : ∀ i k, MemLp (fun ω ↦ optFollowerState M prim T (s + 1) i ω k) 2 P :=
          fun i k ↦ by
        have hEq : (fun ω ↦ optFollowerState M prim T (s + 1) i ω k) = fun ω ↦
            ((M.a s *ᵥ optFollowerState M prim T s i ω) k +
              (M.b s *ᵥ optFollowerControl M prim T s i ω) k +
              (M.d s *ᵥ ensembleMean (fun j ↦ optFollowerState M prim T s j ω)) k +
              (M.e s *ᵥ optLeaderState M prim T s ω) k) + prim.w s i ω k :=
          funext fun ω ↦ congrFun (optFollowerState_succ M prim T (by omega : 1 ≤ s) i ω) k
        rw [hEq]
        exact ((((memLp_mulVec (M.a s) (ihF i) k).add (memLp_mulVec (M.b s) (ihV i) k)).add
          (memLp_mulVec (M.d s) hBar k)).add (memLp_mulVec (M.e s) ihL k)).add
          ((hw s hsIcc i).1 k)
      rcases hCtrl (s + 1) hL hF with ⟨hV0, hV⟩
      exact ⟨hL, hF, hV0, hV⟩

/-- Primitive noise indices strictly prior to step `t`. -/
noncomputable def pastIdx (T n t : ℕ) : Finset (PrimIdx T n) := by
  classical
  exact Finset.univ.filter fun idx ↦
    match idx with | Sum.inl _ => True | Sum.inr (s, _) => s.1 + 1 < t

/-- Primitive noise indices occurring at step `t`. -/
noncomputable def stepIdx (T n t : ℕ) : Finset (PrimIdx T n) := by
  classical
  exact Finset.univ.filter fun idx ↦
    match idx with | Sum.inl _ => False | Sum.inr (s, _) => s.1 + 1 = t

/-- Primitive noise indices belonging to the leader. -/
noncomputable def leaderIdx (T n : ℕ) : Finset (PrimIdx T n) := by
  classical
  exact Finset.univ.filter fun idx ↦
    match idx with | Sum.inl none => True | Sum.inr (_, none) => True | _ => False

/-- Primitive noise indices belonging to followers. -/
noncomputable def followerIdx (T n : ℕ) : Finset (PrimIdx T n) := by
  classical
  exact Finset.univ.filter fun idx ↦
    match idx with | Sum.inl (some _) => True | Sum.inr (_, some _) => True | _ => False

/-- Restriction of primitive random variables to a finite index subset `S`. -/
@[expose] noncomputable def restrictPrim {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ)
    (S : Finset (PrimIdx T n)) (ω : Ω) : S → dx → ℝ := fun idx ↦ prim.family T idx.1 ω

@[simp]
lemma mem_pastIdx {T n t : ℕ} {idx : PrimIdx T n} :
    idx ∈ pastIdx T n t ↔ match idx with | Sum.inl _ => True | Sum.inr (s, _) => s.1 + 1 < t := by
  classical
  rw [pastIdx, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

@[simp]
lemma mem_stepIdx {T n t : ℕ} {idx : PrimIdx T n} :
    idx ∈ stepIdx T n t ↔ match idx with | Sum.inl _ => False | Sum.inr (s, _) => s.1 + 1 = t := by
  classical
  rw [stepIdx, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

@[simp]
lemma mem_leaderIdx {T n : ℕ} {idx : PrimIdx T n} :
    idx ∈ leaderIdx T n ↔
      match idx with | Sum.inl none => True | Sum.inr (_, none) => True | _ => False := by
  classical
  rw [leaderIdx, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

@[simp]
lemma mem_followerIdx {T n : ℕ} {idx : PrimIdx T n} :
    idx ∈ followerIdx T n ↔
      match idx with | Sum.inl (some _) => True | Sum.inr (_, some _) => True | _ => False := by
  classical
  rw [followerIdx, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

omit [MeasurableSpace Ω] in
@[simp]
lemma restrictPrim_apply {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ)
    (S : Finset (PrimIdx T n)) (ω : Ω) (idx : S) :
    restrictPrim prim T S ω idx = prim.family T idx.1 ω := rfl

/-- `pastIdx T n t` and `stepIdx T n t` are disjoint. -/
lemma disjoint_pastIdx_stepIdx (T n t : ℕ) : Disjoint (pastIdx T n t) (stepIdx T n t) := by
  rw [Finset.disjoint_left]
  intro idx h1 h2
  rw [mem_pastIdx] at h1
  rw [mem_stepIdx] at h2
  rcases idx with _ | ⟨s, _⟩
  · exact h2
  · dsimp only at h1 h2; omega

/-- `leaderIdx T n` and `followerIdx T n` are disjoint. -/
lemma disjoint_leaderIdx_followerIdx (T n : ℕ) :
    Disjoint (leaderIdx T n) (followerIdx T n) := by
  rw [Finset.disjoint_left]
  intro idx h1 h2
  rw [mem_leaderIdx] at h1
  rw [mem_followerIdx] at h2
  rcases idx with (⟨_ | _⟩ | ⟨_, ⟨_ | _⟩⟩) <;> simp at h1 h2

/-- Disjoint index subsets yield independent `restrictPrim` blocks. -/
lemma indepFun_restrictPrim [Finite dx] {P : Measure Ω} {n T : ℕ} {prim : PrimitiveVars Ω dx n}
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hIndep : IsPrimitiveIndep P prim T)
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW)
    {S T' : Finset (PrimIdx T n)} (hDisj : Disjoint S T') :
    IndepFun (restrictPrim prim T S) (restrictPrim prim T T') P := by
  rcases hNoise with ⟨_, hx, _, hw, hx0, hw0⟩
  have hae : ∀ idx : PrimIdx T n, AEMeasurable (prim.family T idx) P := by
    intro idx
    rcases idx with (none | i) | ⟨s, none | i⟩
    · exact aemeasurable_pi_iff.mpr fun k ↦ (hx0 k).aestronglyMeasurable.aemeasurable
    · exact aemeasurable_pi_iff.mpr fun k ↦ ((hx i).1 k).aestronglyMeasurable.aemeasurable
    · have hs : s.1 + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact aemeasurable_pi_iff.mpr fun k ↦
        ((hw0 (s.1 + 1) hs).1 k).aestronglyMeasurable.aemeasurable
    · have hs : s.1 + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact aemeasurable_pi_iff.mpr fun k ↦
        ((hw (s.1 + 1) hs i).1 k).aestronglyMeasurable.aemeasurable
  exact (isPrimitiveIndep_iff _ _ _).mp hIndep |>.indepFun_finset₀ S T' hDisj hae

/-- Measurability of matrix-vector multiplication `v ↦ A *ᵥ v`. -/
lemma measurable_mulVec {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) :
    Measurable fun v : ι → ℝ ↦ A *ᵥ v :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum Finset.univ fun c _ ↦
    measurable_const.mul (measurable_pi_apply c)

/-- Measurability of the empirical ensemble mean `x ↦ ensembleMean x`. -/
lemma measurable_ensembleMean {ι : Type*} {n : ℕ} :
    Measurable fun x : Fin n → ι → ℝ ↦ ensembleMean x :=
  measurable_pi_iff.mpr fun k ↦ measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply k).comp (measurable_pi_apply i))

omit [MeasurableSpace Ω] in
/-- Any measurable decentralized strategy's closed-loop states and controls at step `t` factor
measurably through `restrictPrim prim T (pastIdx T n t)`. -/
lemma closedLoop_factors_pastIdx [Fintype dx] [Fintype du] (M : LeaderFollowerModel dx du)
    {n T : ℕ} (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n)
    (hg0 : ∀ s ∈ Finset.Icc 1 T, Measurable (g.g0 s))
    (hgi : ∀ s ∈ Finset.Icc 1 T, ∀ i : Fin n, Measurable (Function.uncurry (g.gi i s)))
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T - 1)) :
    ∃ (f0 : (pastIdx T n t → dx → ℝ) → dx → ℝ)
      (fF : (pastIdx T n t → dx → ℝ) → Fin n → dx → ℝ)
      (fu0 : (pastIdx T n t → dx → ℝ) → du → ℝ)
      (fu : (pastIdx T n t → dx → ℝ) → Fin n → du → ℝ),
      Measurable f0 ∧ Measurable fF ∧ Measurable fu0 ∧ Measurable fu ∧
      closedLoopLeaderState M prim g t = f0 ∘ restrictPrim prim T (pastIdx T n t) ∧
      (fun ω i ↦ closedLoopFollowerState M prim g t i ω) =
        fF ∘ restrictPrim prim T (pastIdx T n t) ∧
      closedLoopLeaderControl M prim g t = fu0 ∘ restrictPrim prim T (pastIdx T n t) ∧
      (fun ω i ↦ closedLoopFollowerControl M prim g t i ω) =
        fu ∘ restrictPrim prim T (pastIdx T n t) := by
  have hPast : ∀ s : ℕ, 1 ≤ s → s ≤ t →
      ∃ (f0 : (pastIdx T n t → dx → ℝ) → dx → ℝ)
        (fF : (pastIdx T n t → dx → ℝ) → Fin n → dx → ℝ),
        Measurable f0 ∧ Measurable fF ∧
        closedLoopLeaderState M prim g s = f0 ∘ restrictPrim prim T (pastIdx T n t) ∧
        (fun ω i ↦ closedLoopFollowerState M prim g s i ω) =
          fF ∘ restrictPrim prim T (pastIdx T n t) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs1 hst
      rcases s with _ | k
      · omega
      · rcases eq_or_ne k 0 with rfl | hk0
        · have h0 : (Sum.inl none : PrimIdx T n) ∈ pastIdx T n t := by simp
          have hi : ∀ i : Fin n, (Sum.inl (some i) : PrimIdx T n) ∈ pastIdx T n t :=
            fun _ ↦ by simp
          refine ⟨fun v ↦ v ⟨Sum.inl none, h0⟩, fun v i ↦ v ⟨Sum.inl (some i), hi i⟩,
            measurable_pi_apply _, measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _,
            funext fun ω ↦ by simp, funext fun ω ↦ funext fun i ↦ by simp⟩
        · have hk1 : 1 ≤ k := by omega
          have hkt : k ≤ t := by omega
          have hkLt : k < t := by omega
          have hkT : k ∈ Finset.Icc 1 T :=
            Finset.mem_Icc.mpr ⟨hk1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
          have hPrev : ∀ r : Fin k, ∃ (fr : (pastIdx T n t → dx → ℝ) → dx → ℝ),
              Measurable fr ∧
              closedLoopLeaderState M prim g (r.1 + 1) =
                fr ∘ restrictPrim prim T (pastIdx T n t) :=
            fun r ↦
              let ⟨f0, _, hf0, _, hEq, _⟩ := ih (r.1 + 1) (by omega) (by omega) (by omega)
              ⟨f0, hf0, hEq⟩
          choose fHist hfHist hEqHist using hPrev
          rcases ih k (by omega) hk1 hkt with ⟨f0k, fFk, hf0k, hfFk, hEq0k, hEqFk⟩
          have hEqFk' : ∀ i ω, closedLoopFollowerState M prim g k i ω =
              fFk (restrictPrim prim T (pastIdx T n t) ω) i :=
            fun i ω ↦ congrFun (congrFun hEqFk ω) i
          let fh : (pastIdx T n t → dx → ℝ) → Fin k → dx → ℝ := fun v r ↦ fHist r v
          have hfh : Measurable fh := measurable_pi_iff.mpr hfHist
          let fu0k : (pastIdx T n t → dx → ℝ) → du → ℝ := fun v ↦ g.g0 k (fh v)
          have hfu0k : Measurable fu0k := (hg0 k hkT).comp hfh
          let fuk : (pastIdx T n t → dx → ℝ) → Fin n → du → ℝ :=
            fun v i ↦ g.gi i k (fFk v i) (fh v)
          have hfuk : Measurable fuk := measurable_pi_iff.mpr fun i ↦
            (hgi k hkT i).comp ((measurable_pi_apply i).comp hfFk |>.prodMk hfh)
          have hw0Mem :
              (Sum.inr (⟨k - 1, by have := (Finset.mem_Icc.mp ht).2; omega⟩, none) : PrimIdx T n) ∈
                pastIdx T n t := by simp [Nat.sub_add_cancel hk1, hkLt]
          have hwMem : ∀ i : Fin n,
              (Sum.inr (⟨k - 1, by have := (Finset.mem_Icc.mp ht).2; omega⟩, some i) :
                PrimIdx T n) ∈ pastIdx T n t := fun _ ↦ by simp [Nat.sub_add_cancel hk1, hkLt]
          refine ⟨fun v ↦ M.a0 k *ᵥ f0k v + M.b0 k *ᵥ fu0k v + M.d0 k *ᵥ ensembleMean (fFk v) +
              v ⟨_, hw0Mem⟩,
            fun v i ↦ M.a k *ᵥ fFk v i + M.b k *ᵥ fuk v i + M.d k *ᵥ ensembleMean (fFk v) +
              M.e k *ᵥ f0k v + v ⟨_, hwMem i⟩,
            (((measurable_mulVec (M.a0 k)).comp hf0k).add ((measurable_mulVec (M.b0 k)).comp hfu0k)
              |>.add ((measurable_mulVec (M.d0 k)).comp (measurable_ensembleMean.comp hfFk))).add
              (measurable_pi_apply _),
            measurable_pi_iff.mpr fun i ↦
              ((((measurable_mulVec (M.a k)).comp ((measurable_pi_apply i).comp hfFk)).add
                ((measurable_mulVec (M.b k)).comp ((measurable_pi_apply i).comp hfuk))).add
                ((measurable_mulVec (M.d k)).comp (measurable_ensembleMean.comp hfFk)) |>.add
                ((measurable_mulVec (M.e k)).comp hf0k)).add (measurable_pi_apply _),
            funext fun ω ↦ ?_, funext fun ω ↦ funext fun i ↦ ?_⟩
          · rw [closedLoopLeaderState_succ M prim g hk1 ω, closedLoopLeaderControl_def]
            have h1 : (fun s : Fin k ↦ closedLoopLeaderState M prim g (s.1 + 1) ω) =
                fh (restrictPrim prim T (pastIdx T n t) ω) :=
              funext fun r ↦ congrFun (hEqHist r) ω
            have hw0 : prim.w0 k ω = restrictPrim prim T (pastIdx T n t) ω ⟨_, hw0Mem⟩ := by
              simp [Nat.sub_add_cancel hk1]
            simp only [Function.comp_apply, hEq0k, hEqFk', h1, hw0]; rfl
          · rw [closedLoopFollowerState_succ M prim g hk1 i ω, closedLoopFollowerControl_def]
            have h1 : (fun s : Fin k ↦ closedLoopLeaderState M prim g (s.1 + 1) ω) =
                fh (restrictPrim prim T (pastIdx T n t) ω) :=
              funext fun r ↦ congrFun (hEqHist r) ω
            have hw : prim.w k i ω = restrictPrim prim T (pastIdx T n t) ω ⟨_, hwMem i⟩ := by
              simp [Nat.sub_add_cancel hk1]
            simp only [Function.comp_apply, hEq0k, hEqFk', h1, hw]; rfl
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ∈ Finset.Icc 1 T :=
    Finset.mem_Icc.mpr ⟨ht1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
  have hPrev : ∀ r : Fin t, ∃ (fr : (pastIdx T n t → dx → ℝ) → dx → ℝ),
      Measurable fr ∧
      closedLoopLeaderState M prim g (r.1 + 1) = fr ∘ restrictPrim prim T (pastIdx T n t) :=
    fun r ↦ let ⟨f0, _, hf0, _, hEq, _⟩ := hPast (r.1 + 1) (by omega) (by omega); ⟨f0, hf0, hEq⟩
  choose fHist hfHist hEqHist using hPrev
  rcases hPast t ht1 le_rfl with ⟨f0t, fFt, hf0t, hfFt, hEq0t, hEqFt⟩
  have hEqFt' : ∀ i ω, closedLoopFollowerState M prim g t i ω =
      fFt (restrictPrim prim T (pastIdx T n t) ω) i :=
    fun i ω ↦ congrFun (congrFun hEqFt ω) i
  let fh : (pastIdx T n t → dx → ℝ) → Fin t → dx → ℝ := fun v r ↦ fHist r v
  have hfh : Measurable fh := measurable_pi_iff.mpr hfHist
  refine ⟨f0t, fFt, fun v ↦ g.g0 t (fh v), fun v i ↦ g.gi i t (fFt v i) (fh v),
    hf0t, hfFt, (hg0 t htT).comp hfh,
    measurable_pi_iff.mpr fun i ↦
      (hgi t htT i).comp ((measurable_pi_apply i).comp hfFt |>.prodMk hfh),
    hEq0t, hEqFt, funext fun ω ↦ ?_, funext fun ω ↦ funext fun i ↦ ?_⟩
  · rw [closedLoopLeaderControl_def]
    have h1 : (fun s : Fin t ↦ closedLoopLeaderState M prim g (s.1 + 1) ω) =
        fh (restrictPrim prim T (pastIdx T n t) ω) :=
      funext fun r ↦ congrFun (hEqHist r) ω
    simp only [Function.comp_apply, h1]
  · rw [closedLoopFollowerControl_def]
    have h1 : (fun s : Fin t ↦ closedLoopLeaderState M prim g (s.1 + 1) ω) =
        fh (restrictPrim prim T (pastIdx T n t) ω) :=
      funext fun r ↦ congrFun (hEqHist r) ω
    simp only [Function.comp_apply, hEqFt', h1]

omit [MeasurableSpace Ω] in
/-- Centralized optimal states at step `t` factor measurably through `pastIdx T n t`. -/
lemma opt_factors_pastIdx [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {n T : ℕ}
    (prim : PrimitiveVars Ω dx n) {t : ℕ} (ht : t ∈ Finset.Icc 1 (T - 1)) :
    ∃ (f0 : (pastIdx T n t → dx → ℝ) → dx → ℝ)
      (fF : (pastIdx T n t → dx → ℝ) → Fin n → dx → ℝ),
      Measurable f0 ∧ Measurable fF ∧
      optLeaderState M prim T t = f0 ∘ restrictPrim prim T (pastIdx T n t) ∧
      (fun ω i ↦ optFollowerState M prim T t i ω) = fF ∘ restrictPrim prim T (pastIdx T n t) := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  suffices h : ∀ s : ℕ, 1 ≤ s → s ≤ t →
      ∃ (f0 : (pastIdx T n t → dx → ℝ) → dx → ℝ)
        (fF : (pastIdx T n t → dx → ℝ) → Fin n → dx → ℝ),
        Measurable f0 ∧ Measurable fF ∧
        optLeaderState M prim T s = f0 ∘ restrictPrim prim T (pastIdx T n t) ∧
        (fun ω i ↦ optFollowerState M prim T s i ω) =
          fF ∘ restrictPrim prim T (pastIdx T n t) from
    h t ht1 le_rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs1 hst
    rcases s with _ | k
    · omega
    · rcases eq_or_ne k 0 with rfl | hk0
      · have h0 : (Sum.inl none : PrimIdx T n) ∈ pastIdx T n t := by simp
        have hi : ∀ i : Fin n, (Sum.inl (some i) : PrimIdx T n) ∈ pastIdx T n t :=
          fun _ ↦ by simp
        refine ⟨fun v ↦ v ⟨Sum.inl none, h0⟩, fun v i ↦ v ⟨Sum.inl (some i), hi i⟩,
          measurable_pi_apply _, measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _,
          funext fun ω ↦ by simp, funext fun ω ↦ funext fun i ↦ by simp⟩
      · have hk1 : 1 ≤ k := by omega
        have hkt : k ≤ t := by omega
        have hkLt : k < t := by omega
        rcases ih k (by omega) hk1 hkt with ⟨f0k, fFk, hf0k, hfFk, hEq0k, hEqFk⟩
        have hEqFk' : ∀ i ω, optFollowerState M prim T k i ω =
            fFk (restrictPrim prim T (pastIdx T n t) ω) i :=
          fun i ω ↦ congrFun (congrFun hEqFk ω) i
        let fv0 : (pastIdx T n t → dx → ℝ) → du → ℝ := fun v ↦
          M.barL11 T k *ᵥ f0k v + M.barL12 T k *ᵥ ensembleMean (fFk v)
        have hfv0 : Measurable fv0 := ((measurable_mulVec (M.barL11 T k)).comp hf0k).add
          ((measurable_mulVec (M.barL12 T k)).comp (measurable_ensembleMean.comp hfFk))
        let fv : (pastIdx T n t → dx → ℝ) → Fin n → du → ℝ := fun v i ↦
          M.breveL T k *ᵥ fFk v i + M.barL21 T k *ᵥ f0k v +
            (M.barL22 T k - M.breveL T k) *ᵥ ensembleMean (fFk v)
        have hfv : Measurable fv := measurable_pi_iff.mpr fun i ↦
          (((measurable_mulVec (M.breveL T k)).comp ((measurable_pi_apply i).comp hfFk)).add
            ((measurable_mulVec (M.barL21 T k)).comp hf0k)).add
            ((measurable_mulVec (M.barL22 T k - M.breveL T k)).comp
              (measurable_ensembleMean.comp hfFk))
        have hw0Mem :
            (Sum.inr (⟨k - 1, by have := (Finset.mem_Icc.mp ht).2; omega⟩, none) : PrimIdx T n) ∈
              pastIdx T n t := by simp [Nat.sub_add_cancel hk1, hkLt]
        have hwMem : ∀ i : Fin n,
            (Sum.inr (⟨k - 1, by have := (Finset.mem_Icc.mp ht).2; omega⟩, some i) : PrimIdx T n) ∈
              pastIdx T n t := fun _ ↦ by simp [Nat.sub_add_cancel hk1, hkLt]
        refine ⟨fun v ↦ M.a0 k *ᵥ f0k v + M.b0 k *ᵥ fv0 v + M.d0 k *ᵥ ensembleMean (fFk v) +
            v ⟨_, hw0Mem⟩,
          fun v i ↦ M.a k *ᵥ fFk v i + M.b k *ᵥ fv v i + M.d k *ᵥ ensembleMean (fFk v) +
            M.e k *ᵥ f0k v + v ⟨_, hwMem i⟩,
          (((measurable_mulVec (M.a0 k)).comp hf0k).add ((measurable_mulVec (M.b0 k)).comp hfv0)
            |>.add ((measurable_mulVec (M.d0 k)).comp (measurable_ensembleMean.comp hfFk))).add
            (measurable_pi_apply _),
          measurable_pi_iff.mpr fun i ↦
            ((((measurable_mulVec (M.a k)).comp ((measurable_pi_apply i).comp hfFk)).add
              ((measurable_mulVec (M.b k)).comp ((measurable_pi_apply i).comp hfv))).add
              ((measurable_mulVec (M.d k)).comp (measurable_ensembleMean.comp hfFk)) |>.add
              ((measurable_mulVec (M.e k)).comp hf0k)).add (measurable_pi_apply _),
          funext fun ω ↦ ?_, funext fun ω ↦ funext fun i ↦ ?_⟩
        · rw [optLeaderState_succ M prim T hk1 ω, optLeaderControl_def]
          have hw0 : prim.w0 k ω = restrictPrim prim T (pastIdx T n t) ω ⟨_, hw0Mem⟩ := by
            simp [Nat.sub_add_cancel hk1]
          simp only [Function.comp_apply, hEq0k, hEqFk', hw0]; rfl
        · rw [optFollowerState_succ M prim T hk1 i ω, optFollowerControl_def]
          have hw : prim.w k i ω = restrictPrim prim T (pastIdx T n t) ω ⟨_, hwMem i⟩ := by
            simp [Nat.sub_add_cancel hk1]
          simp only [Function.comp_apply, hEq0k, hEqFk', hw]; rfl

omit [MeasurableSpace Ω] in
/-- Step-`t` primitive noises factor measurably through `stepIdx T n t`. -/
lemma stepNoise_factors_stepIdx {n T : ℕ} (prim : PrimitiveVars Ω dx n)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T - 1)) :
    ∃ (fw0 : (stepIdx T n t → dx → ℝ) → dx → ℝ)
      (fw : (stepIdx T n t → dx → ℝ) → Fin n → dx → ℝ),
      Measurable fw0 ∧ Measurable fw ∧
      prim.w0 t = fw0 ∘ restrictPrim prim T (stepIdx T n t) ∧
      (fun ω i ↦ prim.w t i ω) = fw ∘ restrictPrim prim T (stepIdx T n t) := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t - 1 < T := by have := (Finset.mem_Icc.mp ht).2; omega
  have hw0Mem : (Sum.inr (⟨t - 1, htT⟩, none) : PrimIdx T n) ∈ stepIdx T n t := by
    simp [Nat.sub_add_cancel ht1]
  have hwMem : ∀ i : Fin n, (Sum.inr (⟨t - 1, htT⟩, some i) : PrimIdx T n) ∈ stepIdx T n t :=
    fun _ ↦ by simp [Nat.sub_add_cancel ht1]
  refine ⟨fun v ↦ v ⟨_, hw0Mem⟩, fun v i ↦ v ⟨_, hwMem i⟩,
    measurable_pi_apply _, measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _,
    funext fun ω ↦ ?_, funext fun ω ↦ funext fun i ↦ ?_⟩
  · simp [Nat.sub_add_cancel ht1]
  · simp [Nat.sub_add_cancel ht1]

end TrajectoryRegularityAndCausality

end Papers.arxiv_2012_00260
