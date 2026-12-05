module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Ferdinando Fioretto,
   Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson, "Differentially Private Convex
   Optimization with Feasibility Guarantees", arXiv:2006.12338 (v1),
   https://arxiv.org/abs/2006.12338. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_12338.Privacy

import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
import PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism
import PaperLib.InformationTheory.DifferentialPrivacy.RenyiMoments
import PaperLib.InformationTheory.DifferentialPrivacy.TrajectoryGaussianMechanism
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian Mechanisms, Iterative Composition, and Unreleased-Coordinate Sharpness

Formalization of Theorems 4–5 and Algorithms 3–4 (Appendices C–D) of Vladimir Dvorkin, Ferdinando
Fioretto, Pascal Van Hentenryck, Jalal Kazempour, and Pierre Pinson, *Differentially Private Convex
Optimization with Feasibility Guarantees* (`arXiv:2006.12338v1`), under standard Lean axioms.

## Main declarations

- **Theorem 4 (Gaussian mechanisms)**: `isAlphaDPOn_piqGaussianMeasure`,
  `isAlphaDPOn_piqGaussianMeasure_of_solution_sensitivity`, `isAlphaDPOn_psqGaussianMeasure`,
  `isAlphaDPOn_psqGaussianMeasure_of_isDisjointSumMatrix`.
- **Theorem 5 (Iterative composition, Algorithms 3–4)**: `accept_sequentialAcceptSelect_iff`,
  `measurable_sequentialAcceptSelect`, `pos_iterStepBound`, `pow_iterStepBound_le`,
  `iterative_piq_pureAlphaDP_and_feasibility`, `iterative_psq_pureAlphaDP_and_feasibility`.
- **Unreleased-coordinate sharpness counterexamples**:
  `not_isPureAlphaDPOn_joint_unreleased_feasibility_bit`,
  `not_isPureAlphaDPOn_iterative_unreleased_test`.

## Formalization notes

See `Papers/arxiv-2006.12338/README.md` (`## Formalization Notes`) for notes on post-processing
feasibility testing of unreleased coordinates (`arxiv.tex:532, 1078, 1099`), Algorithm 4 noise
scale (`arxiv.tex:1091`), and the Appendix D geometric sum (`arxiv.tex:1127`).
-/

public section

namespace Papers.arxiv_2006_12338

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal

section CompositionAndGaussian

private lemma measurable_mulVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    Measurable fun x : Fin c → ℝ ↦ M *ᵥ x :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)

private lemma mul_self_of_isDiagSelector {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hI : IsDiagSelector I) : I * I = I := by
  rcases isDiagSelector_iff.mp hI with ⟨hOff, hDiag⟩
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hki ↦ by rw [hOff i k hki.symm, zero_mul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  by_cases hij : i = j
  · subst hij; rcases hDiag i with h | h <;> simp [h]
  · rw [hOff i j hij, mul_zero]

private lemma measureReal_Iio_laplaceMeasure_zero {b c : ℝ} (hb : 0 < b) (hc : c ≤ 0) :
    (TauCeti.Probability.laplaceMeasure 0 b).real (Set.Iio c) = Real.exp (c / b) / 2 := by
  have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have h0 : (TauCeti.Probability.laplaceMeasure 0 b).real {c} = 0 := by
    rw [measureReal_def, TauCeti.Probability.laplaceMeasure_eq_withDensity,
      withDensity_apply _ (MeasurableSet.singleton c)]; simp
  have hEq : Set.Iio c = Set.Iic c \ {c} := by
    ext x; simp only [Set.mem_Iio, Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff]
    exact lt_iff_le_and_ne
  rw [hEq, measureReal_sdiff_null h0,
    TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb hc, sub_zero]

private lemma measureReal_Ioo_laplaceMeasure_zero {b a c : ℝ}
    (hb : 0 < b) (hab : a < c) (hc : c ≤ 0) :
    (TauCeti.Probability.laplaceMeasure 0 b).real (Set.Ioo a c) =
      (Real.exp (c / b) - Real.exp (a / b)) / 2 := by
  have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hEq : Set.Ioo a c = Set.Iio c \ Set.Iic a := by
    ext x; simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Iio, Set.mem_Iic, not_le]; exact and_comm
  rw [hEq, measureReal_sdiff (fun x hx ↦ lt_of_le_of_lt hx hab) measurableSet_Iic,
    measureReal_Iio_laplaceMeasure_zero hb hc,
    TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (hab.le.trans hc)]
  simp only [sub_zero]; ring

private lemma measureReal_Ioo_laplaceMeasure_zero_pos {b a c : ℝ}
    (hb : 0 < b) (ha : 0 ≤ a) (hab : a < c) :
    (TauCeti.Probability.laplaceMeasure 0 b).real (Set.Ioo a c) =
      (Real.exp (-a / b) - Real.exp (-c / b)) / 2 := by
  have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have h0 : (TauCeti.Probability.laplaceMeasure 0 b).real {c} = 0 := by
    rw [measureReal_def, TauCeti.Probability.laplaceMeasure_eq_withDensity,
      withDensity_apply _ (MeasurableSet.singleton c)]; simp
  have hEq : Set.Ioo a c = (Set.Ioi a \ Set.Ioi c) \ {c} := by
    ext x; simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, lt_of_le_of_ne h2 h3⟩⟩
  rw [hEq, measureReal_sdiff_null h0,
    measureReal_sdiff (fun x hx ↦ hab.trans hx) measurableSet_Ioi,
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb ha,
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (ha.trans hab.le)]
  simp only [sub_zero]; ring

private lemma cex_matrix_props :
    let I : Matrix (Fin 2) (Fin 2) ℝ := selectorMatrix ![true, false]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![-1, 0]]
    let G : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
    IsDiagSelector I ∧ Z ∈ IdentityRecourseSet I ∧ G * Z = 0 := by
  intro I Z G
  have hI : IsDiagSelector I := isDiagSelector_selectorMatrix _
  refine ⟨hI, (mem_identityRecourseSet_iff_of_isDiagSelector hI).mpr fun i hi ↦ ?_,
    Matrix.ext fun i j ↦ ?_⟩
  · fin_cases i <;> simp [I, Z] at hi ⊢
  · rw [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]
    fin_cases i; fin_cases j <;> simp [G, Z]

/-- Strict convexity of $z \mapsto z_0^2 + z_1^2$ on $\mathbb{R}^2$. -/
theorem strictConvexOn_sum_sq_fin2 :
    StrictConvexOn ℝ Set.univ (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 + z 1 ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hpos : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
      by_contra h; push Not at h
      exact hxy (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr (sub_ne_zero.mpr h0)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr (sub_ne_zero.mpr h1))
  have hid : (a • x + b • y) 0 ^ 2 + (a • x + b • y) 1 ^ 2 -
      (a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)) =
      -(a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show a = 1 - b by linarith]; ring
  have hneg : 0 < a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
  simp only [smul_eq_mul] at hid ⊢; linarith

private lemma compl_Icc_eq (a b : ℝ) : (Set.Icc a b)ᶜ = Set.Iio a ∪ Set.Ioi b := by
  ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
    not_and_or, not_le]

private lemma box_baseProblem_props (U V : ℝ) (d : Fin 1 → ℝ)
    (h0 : 0 ≤ d 0 / 2) (hU : d 0 / 2 ≤ U) (hV : d 0 / 2 ≤ V) :
    let P : BaseProblem 4 1 2 :=
      { cost := fun z ↦ z 0 ^ 2 + z 1 ^ 2
        convex_cost := strictConvexOn_sum_sq_fin2.convexOn
        ineqMat := ![![-1, 0], ![1, 0], ![0, -1], ![0, 1]]
        ineqRhs := ![0, U, 0, V]
        eqMat := ![![1, 1]] }
    let zStar : Fin 2 → ℝ := ![d 0 / 2, d 0 / 2]
    (∀ z : Fin 2 → ℝ, P.ineqMat *ᵥ z ≤ P.ineqRhs ↔
        0 ≤ z 0 ∧ z 0 ≤ U ∧ 0 ≤ z 1 ∧ z 1 ≤ V) ∧
      (∀ z : Fin 2 → ℝ, P.IsAffineFeasible d z → z ∈ Set.Icc (0 : Fin 2 → ℝ) ![U, V]) ∧
      IsCompact {z : Fin 2 → ℝ | P.IsFeasible d z} ∧
      P.IsOptimal d zStar ∧ ∀ z : Fin 2 → ℝ, P.IsOptimal d z → z = zStar := by
  intro P zStar
  have hIneq : ∀ z : Fin 2 → ℝ, P.ineqMat *ᵥ z ≤ P.ineqRhs ↔
      0 ≤ z 0 ∧ z 0 ≤ U ∧ 0 ≤ z 1 ∧ z 1 ≤ V := fun z ↦ by
    rw [Pi.le_def]; constructor
    · intro h
      have h0' := h 0; have h1' := h 1; have h2' := h 2; have h3' := h 3
      simp [P, mulVec, dotProduct] at h0' h1' h2' h3'
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0', h1', h2', h3'⟩ i
      fin_cases i <;> simp [P, mulVec, dotProduct] <;> linarith
  have hBox : ∀ z : Fin 2 → ℝ, P.IsAffineFeasible d z → z ∈ Set.Icc (0 : Fin 2 → ℝ) ![U, V] := by
    intro z hz
    obtain ⟨h0, h1, h2, h3⟩ := (hIneq z).mp (P.isAffineFeasible_iff.mp hz).1
    exact ⟨fun i ↦ by fin_cases i <;> [exact h0; exact h2],
      fun i ↦ by fin_cases i <;> [simpa using h1; simpa using h3]⟩
  have hComp : IsCompact {z : Fin 2 → ℝ | P.IsFeasible d z} := by
    have hClosed : IsClosed {z : Fin 2 → ℝ | P.IsFeasible d z} := by
      have hEq : {z : Fin 2 → ℝ | P.IsFeasible d z} =
          (Set.Icc (0 : Fin 2 → ℝ) ![U, V]) ∩ {z : Fin 2 → ℝ | z 0 + z 1 = d 0} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, BaseProblem.isFeasible_iff,
          hIneq, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hSum : P.eqMat *ᵥ z = d ↔ z 0 + z 1 = d 0 := by
          rw [funext_iff, Fin.forall_fin_one]
          simp [P, mulVec, dotProduct, Fin.sum_univ_two]
        rw [hSum]; tauto
      rw [hEq]
      exact isClosed_Icc.inter
        (isClosed_eq ((continuous_apply 0).add (continuous_apply 1)) continuous_const)
    exact isCompact_Icc.of_isClosed_subset hClosed fun z hz ↦
      hBox z (P.isAffineFeasible_iff.mpr ⟨(P.isFeasible_iff.mp hz).2.1,
        (P.isFeasible_iff.mp hz).2.2⟩)
  have hFeas : P.IsFeasible d zStar := P.isFeasible_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simpa [zStar] using h0,
     (hIneq zStar).mpr ⟨h0, hU, h0, hV⟩,
     by ext i; fin_cases i; simp [P, zStar, mulVec, dotProduct]⟩
  have hOpt : P.IsOptimal d zStar := P.isOptimal_iff.mpr ⟨hFeas, fun z hz ↦ by
    have hEq : z 0 + z 1 = d 0 := by
      have h := congr_fun (P.isFeasible_iff.mp hz).2.2 0
      simpa [P, mulVec, dotProduct, Fin.sum_univ_two] using h
    have hz1 : z 1 = d 0 - z 0 := by linarith
    dsimp only [P, zStar]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hz1]; nlinarith [sq_nonneg (z 0 - d 0 / 2)]⟩
  have hUniq : ∀ z : Fin 2 → ℝ, P.IsOptimal d z → z = zStar := fun z hz ↦ by
    have hEq : z 0 + z 1 = d 0 := by
      have h := congr_fun (P.isFeasible_iff.mp (P.isOptimal_iff.mp hz).1).2.2 0
      simpa [P, mulVec, dotProduct, Fin.sum_univ_two] using h
    have hz1 : z 1 = d 0 - z 0 := by linarith
    have hLe := (P.isOptimal_iff.mp hz).2 zStar hFeas
    dsimp only [P, zStar] at hLe; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hLe
    rw [hz1] at hLe
    have hz0 : z 0 = d 0 / 2 := by nlinarith [sq_nonneg (z 0 - d 0 / 2)]
    ext i; fin_cases i <;> simp [zStar, hz0]; linarith
  exact ⟨hIneq, hBox, hComp, hOpt, hUniq⟩

/-- Sharpness counterexample (`arxiv.tex:532`) under ALL standing hypotheses of `(1)` and `(3)`:
on the compact nonnegative box $[0, 10]^2 \subseteq \mathbb{R}_+^2$ with strictly convex cost
$z_0^2 + z_1^2$, unique optimum $\tilde{z}(d) = (d_0 / 2, d_0 / 2)$ on $D = \{[4], [5]\}$,
releasing $(I \hat{z}, \mathbf{1}_{A \hat{z} \le b})$ fails `IsPureAlphaDPOn` for every
$\varepsilon \ge 0$ despite satisfying balance, $\mathcal{Q}(I)$, sensitivity, and
$(1 / 2)$-chance-constrained feasibility. -/
theorem not_isPureAlphaDPOn_joint_unreleased_feasibility_bit :
    let P : BaseProblem 4 1 2 :=
      { cost := fun z ↦ z 0 ^ 2 + z 1 ^ 2
        convex_cost := strictConvexOn_sum_sq_fin2.convexOn
        ineqMat := ![![-1, 0], ![1, 0], ![0, -1], ![0, 1]]
        ineqRhs := ![0, 10, 0, 10]
        eqMat := ![![1, 1]] }
    let I : Matrix (Fin 2) (Fin 2) ℝ := selectorMatrix ![true, false]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![-1, 0]]
    let zTilde : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun d ↦ ![d 0 / 2, d 0 / 2]
    let D : Set (Fin 1 → ℝ) := {![4], ![5]}
    StrictConvexOn ℝ Set.univ P.cost ∧
      IsDiagSelector I ∧ Z ∈ IdentityRecourseSet I ∧ HasL1Sensitivity 1 D zTilde 1 ∧
      (∀ d ∈ D,
        (∀ z, P.IsAffineFeasible d z → z ∈ Set.Icc (0 : Fin 2 → ℝ) ![10, 10]) ∧
        IsCompact {z | P.IsFeasible d z} ∧
        P.IsOptimal d (zTilde d) ∧ (∀ z, P.IsOptimal d z → z = zTilde d) ∧
        SatisfiesBalanceEquations P.eqMat d (zTilde d) Z ∧
        IsChanceConstrainedFeasible P d (IdentityRecourseSet I)
          (piqLaplaceNoise 2 1) (1 / 2) (zTilde d) Z) ∧
      ∀ ε : ℝ, 0 ≤ ε → ∀ [DecidablePred fun z : Fin 2 → ℝ ↦ P.ineqMat *ᵥ z ≤ P.ineqRhs],
        ¬ IsPureAlphaDPOn 1 D (fun d ↦ (piqLaplaceNoise 2 1).map fun ξ ↦
          let zHat := affineRecourse (zTilde d) Z ξ
          (I *ᵥ zHat, decide (P.ineqMat *ᵥ zHat ≤ P.ineqRhs))) ε := by
  intro P I Z zTilde D
  obtain ⟨hI, hZ, hGZ⟩ := cex_matrix_props
  have hSens : HasL1Sensitivity 1 D zTilde 1 := hasL1Sensitivity_iff.mpr fun d _ d' _ hAdj ↦ by
    have h1 := hAdj.l1VecNorm_sub_le
    rw [l1VecNorm_apply, Fin.sum_univ_one] at h1
    rw [l1VecNorm_apply, Fin.sum_univ_two]
    simp only [zTilde, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_div,
      abs_div, show |(2 : ℝ)| = 2 by norm_num] at h1 ⊢
    linarith
  have hBal : ∀ d : Fin 1 → ℝ, SatisfiesBalanceEquations P.eqMat d (zTilde d) Z := fun d ↦
    satisfiesBalanceEquations_iff.mpr
      ⟨by ext i; fin_cases i; simp [P, zTilde, mulVec, dotProduct], hGZ⟩
  have hEval0 : (piqLaplaceNoise 2 1).map (Function.eval (0 : Fin 2)) =
      TauCeti.Probability.laplaceMeasure 0 1 := by
    rw [piqLaplaceNoise_def]; exact InformationTheory.laplacePiMeasure_map_eval zero_lt_one 0 0
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hExp2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hp : Real.exp 2 * Real.exp (-2 : ℝ) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-2 : ℝ)]
  have hIneqD : ∀ d ∈ D, ∀ ξ : Fin 2 → ℝ,
      P.ineqMat *ᵥ affineRecourse (zTilde d) Z ξ ≤ P.ineqRhs ↔
        -(d 0 / 2) ≤ ξ 0 ∧ ξ 0 ≤ d 0 / 2 := fun d hd ξ ↦ by
    have hbd : d 0 = 4 ∨ d 0 = 5 := by rcases hd with rfl | rfl <;> simp
    have hP := (box_baseProblem_props 10 10 d (by rcases hbd with h | h <;> linarith)
      (by rcases hbd with h | h <;> linarith) (by rcases hbd with h | h <;> linarith)).1
    rw [hP, affineRecourse_apply]
    simp only [zTilde, Z, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h; rcases hbd with h' | h' <;> exact ⟨by linarith, by linarith⟩
    · intro h; rcases hbd with h' | h' <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hCC : ∀ d ∈ D,
      (∀ z, P.IsAffineFeasible d z → z ∈ Set.Icc (0 : Fin 2 → ℝ) ![10, 10]) ∧
      IsCompact {z | P.IsFeasible d z} ∧
      P.IsOptimal d (zTilde d) ∧ (∀ z, P.IsOptimal d z → z = zTilde d) ∧
      SatisfiesBalanceEquations P.eqMat d (zTilde d) Z ∧
      IsChanceConstrainedFeasible P d (IdentityRecourseSet I)
        (piqLaplaceNoise 2 1) (1 / 2) (zTilde d) Z := fun d hd ↦ by
    have hbd : d 0 = 4 ∨ d 0 = 5 := by rcases hd with rfl | rfl <;> simp
    obtain ⟨_, hBox, hComp, hOpt, hUniq⟩ := box_baseProblem_props 10 10 d
      (by rcases hbd with h | h <;> linarith) (by rcases hbd with h | h <;> linarith)
      (by rcases hbd with h | h <;> linarith)
    refine ⟨hBox, hComp, hOpt, hUniq, hBal d, isChanceConstrainedFeasible_iff.mpr ⟨hZ,
      ChanceConstrained.isMeasureJCCFeasible_iff.mpr ?_,
      (ae_eqMat_affineRecourse_of_satisfiesBalanceEquations (hBal d) _).2⟩⟩
    have hSet : ChanceConstrained.jointSatisfiedEvent
        (affineInequalityConstraint P.ineqMat P.ineqRhs) (zTilde d, Z) =
        (Function.eval (0 : Fin 2)) ⁻¹' Set.Icc (-(d 0 / 2)) (d 0 / 2) := Set.ext fun ξ ↦
      (ChanceConstrained.mem_jointSatisfiedEvent_iff.trans
        (jointSatisfied_affineInequalityConstraint_iff _ _ _ _ _)).trans (hIneqD d hd ξ)
    rw [hSet, ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Icc, hEval0]
    have hSub : Set.Icc (-2 : ℝ) 2 ⊆ Set.Icc (-(d 0 / 2)) (d 0 / 2) := fun x hx ↦ by
      rcases hbd with h | h <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine le_trans ?_ (measureReal_mono hSub)
    rw [← compl_compl (Set.Icc (-2 : ℝ) 2), measureReal_compl measurableSet_Icc.compl,
      probReal_univ, compl_Icc_eq,
      measureReal_union (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by linarith [h1.out, h2.out])
        measurableSet_Ioi,
      measureReal_Iio_laplaceMeasure_zero zero_lt_one (by norm_num),
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one (by norm_num)]
    norm_num at hExp2 ⊢; linarith
  refine ⟨strictConvexOn_sum_sq_fin2, hI, hZ, hSens, hCC, fun ε _ _ hDP ↦ ?_⟩
  classical
  let d₀ : Fin 1 → ℝ := ![4]; let d₁ : Fin 1 → ℝ := ![5]
  have hd₀ : d₀ ∈ D := by simp [D, d₀]
  have hd₁ : d₁ ∈ D := by simp [D, d₁]
  have hAdj : AlphaIndistinguishable 1 d₀ d₁ :=
    alphaIndistinguishable_iff.mpr ⟨0, by simp [d₀, d₁]; norm_num,
      fun j hj ↦ absurd (Fin.eq_zero j) hj⟩
  have hInd := ((isPureAlphaDPOn_iff.mp hDP |> isAlphaDPOn_iff.mp) d₀ hd₀ d₁ hd₁ hAdj)
  let E : Set ((Fin 2 → ℝ) × Bool) := {w | w.1 0 ∈ Set.Ioo 4 5 ∧ w.2 = true}
  have hEm : MeasurableSet E :=
    (measurableSet_Ioo.preimage ((measurable_pi_apply 0).comp measurable_fst)).inter
      ((MeasurableSet.singleton true).preimage measurable_snd)
  have hOut0 : ∀ (d : Fin 1 → ℝ) (ξ : Fin 2 → ℝ),
      (I *ᵥ affineRecourse (zTilde d) Z ξ) 0 = d 0 / 2 + ξ 0 := fun d ξ ↦ by
    rw [affineRecourse_apply]; simp [I, Z, zTilde, mulVec, dotProduct]
  have hMap : ∀ d ∈ D, Measurable (fun ξ : Fin 2 → ℝ ↦
      (I *ᵥ affineRecourse (zTilde d) Z ξ,
        decide (P.ineqMat *ᵥ affineRecourse (zTilde d) Z ξ ≤ P.ineqRhs))) := fun d hd ↦ by
    have h1 : Measurable fun ξ : Fin 2 → ℝ ↦ I *ᵥ affineRecourse (zTilde d) Z ξ := by
      simp only [affineRecourse_apply]
      exact (measurable_mulVec I).comp ((measurable_mulVec Z).const_add _)
    have h2 : (fun ξ : Fin 2 → ℝ ↦
        decide (P.ineqMat *ᵥ affineRecourse (zTilde d) Z ξ ≤ P.ineqRhs)) =
        fun ξ ↦ if ξ ∈ (Function.eval (0 : Fin 2)) ⁻¹' Set.Icc (-(d 0 / 2)) (d 0 / 2)
          then true else false := by
      ext ξ; simp only [Set.mem_preimage, Function.eval, Set.mem_Icc]
      by_cases h : -(d 0 / 2) ≤ ξ 0 ∧ ξ 0 ≤ d 0 / 2 <;> simp only [h, ↓reduceIte]
      · exact decide_eq_true ((hIneqD d hd ξ).mpr h)
      · exact decide_eq_false (mt (hIneqD d hd ξ).mp h)
    exact h1.prodMk (h2 ▸ Measurable.ite (measurableSet_Icc.preimage (measurable_pi_apply 0))
      measurable_const measurable_const)
  have hLe := (hInd.symm.approxIndistinguishableReal hEm).1
  dsimp only at hLe
  rw [map_measureReal_apply (hMap d₁ hd₁) hEm, map_measureReal_apply (hMap d₀ hd₀) hEm] at hLe
  have hPre₀ : ((fun ξ : Fin 2 → ℝ ↦ (I *ᵥ affineRecourse (zTilde d₀) Z ξ,
      decide (P.ineqMat *ᵥ affineRecourse (zTilde d₀) Z ξ ≤ P.ineqRhs))) ⁻¹' E) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦ ?_
    rcases hξ with ⟨hIn, hTrue⟩
    dsimp only at hIn hTrue
    rw [hOut0] at hIn
    have hbd := (hIneqD d₀ hd₀ ξ).mp (of_decide_eq_true hTrue)
    simp only [d₀, Matrix.cons_val_zero, Set.mem_Ioo] at hIn hbd
    linarith [hIn.1, hbd.2]
  have hPre₁ : ((fun ξ : Fin 2 → ℝ ↦ (I *ᵥ affineRecourse (zTilde d₁) Z ξ,
      decide (P.ineqMat *ᵥ affineRecourse (zTilde d₁) Z ξ ≤ P.ineqRhs))) ⁻¹' E) =
      (Function.eval (0 : Fin 2)) ⁻¹' Set.Ioo (3 / 2) (5 / 2) := by
    ext ξ; dsimp only [Set.mem_preimage, E]; constructor
    · rintro ⟨hIn, _⟩
      dsimp only at hIn; rw [hOut0] at hIn
      simp only [d₁, Matrix.cons_val_zero, Set.mem_Ioo] at hIn
      exact ⟨by linarith [hIn.1], by linarith [hIn.2]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, decide_eq_true ((hIneqD d₁ hd₁ ξ).mpr ?_)⟩
      · dsimp only; rw [hOut0]; simp only [d₁, Matrix.cons_val_zero, Set.mem_Ioo]
        exact ⟨by linarith, by linarith⟩
      · simp only [d₁, Matrix.cons_val_zero]; exact ⟨by linarith, by linarith⟩
  rw [hPre₀, measureReal_empty, mul_zero, add_zero, hPre₁,
    ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ioo, hEval0,
    measureReal_Ioo_laplaceMeasure_zero_pos zero_lt_one (by norm_num) (by norm_num)] at hLe
  linarith [Real.exp_lt_exp.mpr (show (-(5 / 2) : ℝ) / 1 < -(3 / 2) / 1 by norm_num)]

private lemma gaussianPiMeasure_eq_map_isotropicGaussianNoise {q : ℕ} (μ : Fin q → ℝ) (σ : ℝ) :
    (isotropicGaussianNoise q σ).map (fun ξ ↦ μ + ξ) =
      InformationTheory.gaussianPiMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hEq : isotropicGaussianNoise q σ = InformationTheory.gaussianPiMeasure 0 v := by
    rw [isotropicGaussianNoise_def, InformationTheory.gaussianPiMeasure_def]; rfl
  rw [hEq, show (fun ξ : Fin q → ℝ ↦ μ + ξ) = (· + μ) from funext fun ξ ↦ add_comm μ ξ,
    InformationTheory.gaussianPiMeasure_map_add_const, zero_add]

private lemma isApproxIndistinguishable_gaussianPiMeasure_sqrt {q : ℕ} {μ₁ μ₂ : Fin q → ℝ}
    {Δ ε δ σ : ℝ} (hμ : Real.sqrt (∑ i : Fin q, (μ₁ i - μ₂ i) ^ 2) ≤ Δ) (hΔ : 0 < Δ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1.25)
    (hσ : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε ≤ σ) :
    InformationTheory.IsApproxIndistinguishable ε δ
      (InformationTheory.gaussianPiMeasure μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (InformationTheory.gaussianPiMeasure μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hlog : 0 < 2 * Real.log (1.25 / δ) :=
    mul_pos zero_lt_two (Real.log_pos ((one_lt_div hδ).mpr hδ1))
  have hnorm : ‖WithLp.toLp 2 μ₁ - WithLp.toLp 2 μ₂‖ ≤ Δ := by
    rwa [EuclideanSpace.norm_eq, show ∑ i : Fin q, ‖(WithLp.toLp 2 μ₁ - WithLp.toLp 2 μ₂) i‖ ^ 2 =
      ∑ i : Fin q, (μ₁ i - μ₂ i) ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]]
  have hM := (InformationTheory.isApproxIndistinguishable_multivariateGaussian_smul_one (σ := σ)
    hnorm hΔ hε hε1 hδ (Real.sqrt_pos.mpr hlog) (Real.sq_sqrt hlog.le).ge
    (by rw [mul_comm]; exact hσ)).map (WithLp.measurable_ofLp 2 (Fin q → ℝ))
  have h1 := InformationTheory.multivariateGaussian_smul_one_map_ofLp (WithLp.toLp 2 μ₁) v
  have h2 := InformationTheory.multivariateGaussian_smul_one_map_ofLp (WithLp.toLp 2 μ₂) v
  simp only [v, NNReal.coe_mk] at h1 h2; rw [h1, h2] at hM
  simpa only [InformationTheory.gaussianPiMeasure_def] using hM

/-- Theorem 4 for PIQ (`\label{th:gaussian_mech}`, `arxiv.tex:535-537, 1056-1058`). -/
theorem isAlphaDPOn_piqGaussianMeasure {ell n : ℕ} {α Δ₂ ε δ σ : ℝ} {D : Set (Fin ell → ℝ)}
    {I : Matrix (Fin n) (Fin n) ℝ} (hI : IsDiagSelector I) {zTilde : (Fin ell → ℝ) → (Fin n → ℝ)}
    {Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hΔ₂ : 0 < Δ₂) (hσ : Δ₂ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε ≤ σ)
    (hZ : ∀ d ∈ D, Z d ∈ IdentityRecourseSet I)
    (hSens : HasL2Sensitivity α D (fun d ↦ I *ᵥ zTilde d) Δ₂) :
    IsAlphaDPOn α D (piqGaussianMeasure I zTilde Z σ) ε δ := by
  have hRep : ∀ d ∈ D, piqGaussianMeasure I zTilde Z σ d =
      (InformationTheory.gaussianPiMeasure (I *ᵥ zTilde d)
        (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun y ↦ I *ᵥ y) := fun d hd ↦ by
    rw [← gaussianPiMeasure_eq_map_isotropicGaussianNoise,
      Measure.map_map (measurable_mulVec I) (by fun_prop),
      piqGaussianMeasure_def, piqReleaseMeasure_def]
    congr 1; funext ξ; dsimp only [Function.comp_apply]
    rw [((mul_eq_self_of_mem_identityRecourseSet hI (hZ d hd)).2 (zTilde d) ξ).1,
      mulVec_add, mulVec_mulVec, mul_self_of_isDiagSelector hI]
  rw [isAlphaDPOn_iff]; intro d hd d' hd' hAdj; rw [hRep d hd, hRep d' hd']
  have hN := (hasL2Sensitivity_iff.mp hSens) d hd d' hd' hAdj
  rw [l2VecNorm_eq_sqrt_sum_sq] at hN
  exact (isApproxIndistinguishable_gaussianPiMeasure_sqrt
    hN hΔ₂ hε.1 hε.2.le hδ.1 (by linarith [hδ.2]) hσ).map (measurable_mulVec I)

/-- Corollary of `isAlphaDPOn_piqGaussianMeasure` under full-solution $\ell_2$-sensitivity. -/
theorem isAlphaDPOn_piqGaussianMeasure_of_solution_sensitivity {ell n : ℕ} {α Δ₂ ε δ σ : ℝ}
    {D : Set (Fin ell → ℝ)} {I : Matrix (Fin n) (Fin n) ℝ} (hI : IsDiagSelector I)
    {zTilde : (Fin ell → ℝ) → (Fin n → ℝ)} {Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1) (hΔ₂ : 0 < Δ₂)
    (hσ : Δ₂ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε ≤ σ)
    (hZ : ∀ d ∈ D, Z d ∈ IdentityRecourseSet I) (hSens : HasL2Sensitivity α D zTilde Δ₂) :
    IsAlphaDPOn α D (piqGaussianMeasure I zTilde Z σ) ε δ := by
  refine isAlphaDPOn_piqGaussianMeasure hI hε hδ hΔ₂ hσ hZ
    (hasL2Sensitivity_iff.mpr fun d hd d' hd' h ↦ ?_)
  rw [← mulVec_sub]; exact (l2VecNorm_mulVec_le_of_isDiagSelector hI _).trans
    ((hasL2Sensitivity_iff.mp hSens) d hd d' hd' h)

/-- Theorem 4 for PSQ (`\label{th:gaussian_mech}`, `arxiv.tex:535-537, 1056-1058`). -/
theorem isAlphaDPOn_psqGaussianMeasure {ell n p : ℕ} {α Δ₂ ε δ σ : ℝ} {D : Set (Fin ell → ℝ)}
    {S : Matrix (Fin p) (Fin n) ℝ} {zTilde : (Fin ell → ℝ) → (Fin n → ℝ)}
    {Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin p) ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hΔ₂ : 0 < Δ₂) (hσ : Δ₂ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε ≤ σ)
    (hZ : ∀ d ∈ D, Z d ∈ SumRecourseSet S)
    (hSens : HasL2Sensitivity α D (fun d ↦ S *ᵥ zTilde d) Δ₂) :
    IsAlphaDPOn α D (psqGaussianMeasure S zTilde Z σ) ε δ := by
  have hRep : ∀ d ∈ D, psqGaussianMeasure S zTilde Z σ d =
      InformationTheory.gaussianPiMeasure (S *ᵥ zTilde d)
        (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := fun d hd ↦ by
    rw [psqGaussianMeasure_def, psqReleaseMeasure_def]
    simp_rw [mulVec_affineRecourse_of_mem_sumRecourseSet (hZ d hd) (zTilde d)]
    exact gaussianPiMeasure_eq_map_isotropicGaussianNoise (S *ᵥ zTilde d) σ
  rw [isAlphaDPOn_iff]; intro d hd d' hd' hAdj; rw [hRep d hd, hRep d' hd']
  have hN := (hasL2Sensitivity_iff.mp hSens) d hd d' hd' hAdj
  rw [l2VecNorm_eq_sqrt_sum_sq] at hN
  exact isApproxIndistinguishable_gaussianPiMeasure_sqrt
    hN hΔ₂ hε.1 hε.2.le hδ.1 (by linarith [hδ.2]) hσ

/-- Corollary of `isAlphaDPOn_psqGaussianMeasure` under `IsDisjointSumMatrix S` and full-solution
$\ell_1$-sensitivity (since $\|S v\|_2 \le \|S v\|_1 \le \|v\|_1$). -/
theorem isAlphaDPOn_psqGaussianMeasure_of_isDisjointSumMatrix {ell n p : ℕ} {α Δ₂ ε δ σ : ℝ}
    {D : Set (Fin ell → ℝ)} {S : Matrix (Fin p) (Fin n) ℝ} (hS : IsDisjointSumMatrix S)
    {zTilde : (Fin ell → ℝ) → (Fin n → ℝ)} {Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1) (hΔ₂ : 0 < Δ₂)
    (hσ : Δ₂ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε ≤ σ)
    (hZ : ∀ d ∈ D, Z d ∈ SumRecourseSet S) (hSens : HasL1Sensitivity α D zTilde Δ₂) :
    IsAlphaDPOn α D (psqGaussianMeasure S zTilde Z σ) ε δ :=
  isAlphaDPOn_psqGaussianMeasure hε hδ hΔ₂ hσ hZ <| hasL2Sensitivity_iff.mpr fun d hd d' hd' h ↦
    (l2VecNorm_le_l1VecNorm _).trans
      ((hasL1Sensitivity_iff.mp (hasL1Sensitivity_mulVec_of_isDisjointSumMatrix hS hSens))
        d hd d' hd' h)

/-- `sequentialAcceptSelect` outputs an accepted candidate iff some draw in `Fin (k + 1)`
satisfies `accept`. -/
theorem accept_sequentialAcceptSelect_iff {Y : Type*} (accept : Y → Prop) :
    ∀ {k : ℕ} (ω : Fin (k + 1) → Y),
      accept (sequentialAcceptSelect accept ω) ↔ ∃ t : Fin (k + 1), accept (ω t)
  | 0, ω => by
      rw [sequentialAcceptSelect_zero]
      exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨t, ht⟩ ↦ Fin.fin_one_eq_zero t ▸ ht⟩
  | _ + 1, ω => by
      classical
      rw [sequentialAcceptSelect_succ, Fin.exists_fin_succ]
      by_cases h0 : accept (ω 0) <;>
        simp [h0, accept_sequentialAcceptSelect_iff accept (Fin.tail ω), Fin.tail]

/-- Measurability of `sequentialAcceptSelect` when `{y | accept y}` is measurable. -/
theorem measurable_sequentialAcceptSelect {Y : Type*} [MeasurableSpace Y] {accept : Y → Prop}
    (hAcc : MeasurableSet {y : Y | accept y}) :
    ∀ {k : ℕ}, Measurable (sequentialAcceptSelect accept : (Fin (k + 1) → Y) → Y)
  | 0 => funext (sequentialAcceptSelect_zero accept) ▸ measurable_pi_apply 0
  | k + 1 => by
      classical
      rw [show (sequentialAcceptSelect accept : (Fin (k + 2) → Y) → Y) =
        fun ω ↦ if ω ∈ (Function.eval (0 : Fin (k + 2))) ⁻¹' {y | accept y} then ω 0
          else sequentialAcceptSelect accept (Fin.tail ω)
        from funext (sequentialAcceptSelect_succ _)]
      exact Measurable.ite (hAcc.preimage (measurable_pi_apply 0)) (measurable_pi_apply 0)
        ((measurable_sequentialAcceptSelect hAcc).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ))

/-- Positivity of `iterStepBound η μ` for $\eta, \mu \in (0, 1)$. -/
theorem pos_iterStepBound {η μ : ℝ} (hη : η ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) :
    0 < iterStepBound η μ := by
  rw [iterStepBound_def]
  exact Nat.ceil_pos.mpr (div_pos_of_neg_of_neg (Real.log_neg hμ.1 hμ.2) (Real.log_neg hη.1 hη.2))

/-- Geometric failure bound $\eta^{\mathrm{iterStepBound}(\eta, \mu)} \le \mu$
(`arxiv.tex:1130-1133`), together with the geometric-tail identity
$1 - (1 - \eta) \sum_{i = 0}^{T - 1} \eta^i = \eta^T$ (`arxiv.tex:1127`). -/
theorem pow_iterStepBound_le {η μ : ℝ} (hη : η ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) :
    η ^ iterStepBound η μ ≤ μ ∧
      ∀ T : ℕ, 1 - (1 - η) * (∑ i ∈ Finset.range T, η ^ i) = η ^ T := by
  refine ⟨?_, fun T ↦ ?_⟩
  · set T := iterStepBound η μ
    have hlogη : Real.log η < 0 := Real.log_neg hη.1 hη.2
    have hceil : Real.log μ / Real.log η ≤ (T : ℝ) := by
      rw [show T = ⌈Real.log μ / Real.log η⌉₊ from iterStepBound_def η μ]
      exact Nat.le_ceil _
    have hmul : Real.log (η ^ T) ≤ Real.log μ := by
      rw [Real.log_pow]
      simpa [div_mul_cancel₀ _ hlogη.ne] using mul_le_mul_of_nonpos_right hceil hlogη.le
    exact (Real.log_le_log_iff (pow_pos hη.1 T) hμ.1).mp hmul
  · induction T with
    | zero => simp
    | succ T ih => rw [Finset.sum_range_succ, pow_succ]; linarith

private lemma iterative_core {ι Y : Type*} [MeasurableSpace Y]
    {α ε η : ℝ} {D : Set (ι → ℝ)} (k : ℕ) {stepRelease : (ι → ℝ) → Measure Y}
    (hStepDP : IsPureAlphaDPOn α D stepRelease (ε / ((k + 1 : ℕ) : ℝ)))
    {accept : Y → Prop} (hAcc : MeasurableSet {y : Y | accept y}) :
    IsPureAlphaDPOn α D (fun d ↦ (Measure.pi fun _ : Fin (k + 1) ↦ stepRelease d).map
      (sequentialAcceptSelect accept)) ε ∧
      ∀ d : ι → ℝ, IsProbabilityMeasure (stepRelease d) → 0 ≤ η →
        1 - η ≤ (stepRelease d).real {y : Y | accept y} →
        1 - η ^ (k + 1) ≤ ((Measure.pi fun _ : Fin (k + 1) ↦ stepRelease d).map
          (sequentialAcceptSelect accept)).real {y : Y | accept y} := by
  refine ⟨?_, fun d hProb _ hSingle ↦ ?_⟩
  · rw [isPureAlphaDPOn_iff, isAlphaDPOn_iff] at hStepDP ⊢
    intro d hd d' hd' hAdj
    have hPi := InformationTheory.IsApproxIndistinguishable.pi
      (fun _ : Fin (k + 1) ↦ hStepDP d hd d' hd' hAdj)
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk0] at hPi
    exact hPi.map (measurable_sequentialAcceptSelect hAcc)
  · have _ := hProb
    let Q := Measure.pi fun _ : Fin (k + 1) ↦ stepRelease d
    let R : Set (Fin (k + 1) → Y) := Set.univ.pi fun _ ↦ {y : Y | accept y}ᶜ
    rw [map_measureReal_apply (measurable_sequentialAcceptSelect hAcc) hAcc]
    have hSet : sequentialAcceptSelect accept ⁻¹' {y : Y | accept y} = Rᶜ := by
      ext ω; simp [R, accept_sequentialAcceptSelect_iff]
    rw [hSet, measureReal_compl (MeasurableSet.univ_pi fun _ ↦ hAcc.compl), probReal_univ]
    have hQR : Q.real R = ((stepRelease d).real {y : Y | accept y}ᶜ) ^ (k + 1) := by
      simp [Q, R, measureReal_def, Measure.pi_pi]
    have hCompl : (stepRelease d).real {y : Y | accept y}ᶜ ≤ η := by
      rw [measureReal_compl hAcc, probReal_univ]; linarith
    linarith [hQR, pow_le_pow_left₀ measureReal_nonneg hCompl (k + 1)]

/-- Theorem 5 for PIQ (`\label{th:composition}`, Algorithm 3, `arxiv.tex:541-544, 1059-1134`):
$T = \mathrm{iterStepBound}(\eta, \mu) = k + 1$ draws calibrated with
$\mathrm{Lap}(T \Delta / \varepsilon)^n$ achieve pure $\varepsilon$-DP and acceptance probability
at least $1 - \eta^T \ge 1 - \mu$. -/
theorem iterative_piq_pureAlphaDP_and_feasibility {ell n k : ℕ} {α Δ ε η μ : ℝ}
    {D : Set (Fin ell → ℝ)} {I : Matrix (Fin n) (Fin n) ℝ} (hI : IsDiagSelector I)
    {zTilde : (Fin ell → ℝ) → (Fin n → ℝ)} {Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hη : η ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hk : iterStepBound η μ = k + 1) (hZ : ∀ d ∈ D, Z d ∈ IdentityRecourseSet I)
    (hSens : HasL1Sensitivity α D (fun d ↦ I *ᵥ zTilde d) Δ)
    {accept : (Fin n → ℝ) → Prop} (hAcc : MeasurableSet {y : Fin n → ℝ | accept y}) :
    let stepRelease := piqReleaseMeasure I zTilde Z
      (piqLaplaceNoise n (((k + 1 : ℕ) : ℝ) * Δ / ε))
    let iterMech := fun d ↦
      (Measure.pi fun _ : Fin (k + 1) ↦ stepRelease d).map (sequentialAcceptSelect accept)
    IsPureAlphaDPOn α D iterMech ε ∧
      ∀ d ∈ D, 1 - η ≤ (stepRelease d).real {y | accept y} →
        1 - η ^ (k + 1) ≤ (iterMech d).real {y | accept y} ∧
          1 - μ ≤ (iterMech d).real {y | accept y} := by
  intro stepRelease iterMech
  have hkPos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hStepDP : IsPureAlphaDPOn α D stepRelease (ε / ((k + 1 : ℕ) : ℝ)) := by
    dsimp only [stepRelease]
    rw [show ((k + 1 : ℕ) : ℝ) * Δ / ε = Δ / (ε / ((k + 1 : ℕ) : ℝ)) by
      field_simp [hkPos.ne', hε.ne']]
    exact (isPureAlphaDPOn_piqReleaseMeasure hI hΔ (div_pos hε hkPos) hZ hSens).1
  obtain ⟨hDP, hBnd⟩ := iterative_core k hStepDP hAcc
  refine ⟨hDP, fun d _ hSingle ↦ ?_⟩
  have hProb : IsProbabilityMeasure (stepRelease d) := by
    dsimp only [stepRelease]; rw [piqReleaseMeasure_def, piqLaplaceNoise_def]
    have _ := InformationTheory.isProbabilityMeasure_laplacePiMeasure
      (div_pos (mul_pos hkPos hΔ) hε) (0 : Fin n → ℝ)
    have hm : Measurable fun ξ : Fin n → ℝ ↦ I *ᵥ affineRecourse (zTilde d) (Z d) ξ := by
      simp only [affineRecourse_apply]
      exact (measurable_mulVec I).comp ((measurable_mulVec (Z d)).const_add _)
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h1 := hBnd d hProb hη.1.le hSingle
  exact ⟨h1, (sub_le_sub_left (hk ▸ (pow_iterStepBound_le hη hμ).1) 1).trans h1⟩

/-- Theorem 5 for PSQ (`\label{th:composition}`, Algorithm 4, `arxiv.tex:541-544, 1059-1134`)
with the repaired noise scale $\mathrm{Lap}(T \Delta / \varepsilon)^p$. -/
theorem iterative_psq_pureAlphaDP_and_feasibility {ell n p k : ℕ} {α Δ ε η μ : ℝ}
    {D : Set (Fin ell → ℝ)} {S : Matrix (Fin p) (Fin n) ℝ}
    {zTilde : (Fin ell → ℝ) → (Fin n → ℝ)} {Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hη : η ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hk : iterStepBound η μ = k + 1) (hZ : ∀ d ∈ D, Z d ∈ SumRecourseSet S)
    (hSens : HasL1Sensitivity α D (fun d ↦ S *ᵥ zTilde d) Δ)
    {accept : (Fin p → ℝ) → Prop} (hAcc : MeasurableSet {y : Fin p → ℝ | accept y}) :
    let stepRelease := psqReleaseMeasure S zTilde Z
      (piqLaplaceNoise p (((k + 1 : ℕ) : ℝ) * Δ / ε))
    let iterMech := fun d ↦
      (Measure.pi fun _ : Fin (k + 1) ↦ stepRelease d).map (sequentialAcceptSelect accept)
    IsPureAlphaDPOn α D iterMech ε ∧
      ∀ d ∈ D, 1 - η ≤ (stepRelease d).real {y | accept y} →
        1 - η ^ (k + 1) ≤ (iterMech d).real {y | accept y} ∧
          1 - μ ≤ (iterMech d).real {y | accept y} := by
  intro stepRelease iterMech
  have hkPos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hStepDP : IsPureAlphaDPOn α D stepRelease (ε / ((k + 1 : ℕ) : ℝ)) := by
    dsimp only [stepRelease]
    rw [show ((k + 1 : ℕ) : ℝ) * Δ / ε = Δ / (ε / ((k + 1 : ℕ) : ℝ)) by
      field_simp [hkPos.ne', hε.ne']]
    exact isPureAlphaDPOn_psqReleaseMeasure hΔ (div_pos hε hkPos) hZ hSens
  obtain ⟨hDP, hBnd⟩ := iterative_core k hStepDP hAcc
  refine ⟨hDP, fun d _ hSingle ↦ ?_⟩
  have hProb : IsProbabilityMeasure (stepRelease d) := by
    dsimp only [stepRelease]; rw [psqReleaseMeasure_def, piqLaplaceNoise_def]
    have _ := InformationTheory.isProbabilityMeasure_laplacePiMeasure
      (div_pos (mul_pos hkPos hΔ) hε) (0 : Fin p → ℝ)
    have hm : Measurable fun ξ : Fin p → ℝ ↦ S *ᵥ affineRecourse (zTilde d) (Z d) ξ := by
      simp only [affineRecourse_apply]
      exact (measurable_mulVec S).comp ((measurable_mulVec (Z d)).const_add _)
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h1 := hBnd d hProb hη.1.le hSingle
  exact ⟨h1, (sub_le_sub_left (hk ▸ (pow_iterStepBound_le hη hμ).1) 1).trans h1⟩

/-- Two-step ($T = 2$) counterexample (`arxiv.tex:1078`) under ALL standing hypotheses of `(1)`
and `(3)`: on the compact nonnegative box $[0, 100] \times [0, 10] \subseteq \mathbb{R}_+^2$ with
strictly convex cost $z_0^2 + z_1^2$, unique optimum $\tilde{z}(d) = (d_0 / 2, d_0 / 2)$ on
$D = \{[10], [11]\}$, $\varepsilon = 1$, $\alpha = \Delta = 1$, $T = 2$, $b = 2$, testing the full
constraint $A \hat{z} \le b$ violates `IsPureAlphaDPOn` at $\varepsilon = 1$ even though both
$d = [10]$ and $d' = [11]$ satisfy $(1 - 1/5)$-chance-constrained feasibility. -/
theorem not_isPureAlphaDPOn_iterative_unreleased_test :
    let P : BaseProblem 4 1 2 :=
      { cost := fun z ↦ z 0 ^ 2 + z 1 ^ 2
        convex_cost := strictConvexOn_sum_sq_fin2.convexOn
        ineqMat := ![![-1, 0], ![1, 0], ![0, -1], ![0, 1]]
        ineqRhs := ![0, 100, 0, 10]
        eqMat := ![![1, 1]] }
    let I : Matrix (Fin 2) (Fin 2) ℝ := selectorMatrix ![true, false]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![-1, 0]]
    let zTilde : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun d ↦ ![d 0 / 2, d 0 / 2]
    let D : Set (Fin 1 → ℝ) := {![10], ![11]}
    let rawIter : (Fin 1 → ℝ) → Measure (Fin 2 → ℝ) := fun d ↦
      (Measure.pi fun _ : Fin 2 ↦ piqLaplaceNoise 2 2).map fun ω ↦ by
        classical exact
          if P.ineqMat *ᵥ affineRecourse (zTilde d) Z (ω 0) ≤ P.ineqRhs
            then I *ᵥ affineRecourse (zTilde d) Z (ω 0)
            else I *ᵥ affineRecourse (zTilde d) Z (ω 1)
    StrictConvexOn ℝ Set.univ P.cost ∧
      IsDiagSelector I ∧ Z ∈ IdentityRecourseSet I ∧ HasL1Sensitivity 1 D zTilde 1 ∧
      (∀ d ∈ D,
        (∀ z, P.IsAffineFeasible d z → z ∈ Set.Icc (0 : Fin 2 → ℝ) ![100, 10]) ∧
        IsCompact {z | P.IsFeasible d z} ∧
        P.IsOptimal d (zTilde d) ∧ (∀ z, P.IsOptimal d z → z = zTilde d) ∧
        SatisfiesBalanceEquations P.eqMat d (zTilde d) Z ∧
        IsChanceConstrainedFeasible P d (IdentityRecourseSet I)
          (piqLaplaceNoise 2 2) (1 / 5) (zTilde d) Z) ∧
      ¬ IsPureAlphaDPOn 1 D rawIter 1 := by
  intro P I Z zTilde D rawIter
  obtain ⟨hI, hZ, hGZ⟩ := cex_matrix_props
  have hSens : HasL1Sensitivity 1 D zTilde 1 := hasL1Sensitivity_iff.mpr fun d _ d' _ hAdj ↦ by
    have h1 := hAdj.l1VecNorm_sub_le
    rw [l1VecNorm_apply, Fin.sum_univ_one] at h1
    rw [l1VecNorm_apply, Fin.sum_univ_two]
    simp only [zTilde, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_div,
      abs_div, show |(2 : ℝ)| = 2 by norm_num] at h1 ⊢
    linarith
  have hBal : ∀ d : Fin 1 → ℝ, SatisfiesBalanceEquations P.eqMat d (zTilde d) Z := fun d ↦
    satisfiesBalanceEquations_iff.mpr
      ⟨by ext i; fin_cases i; simp [P, zTilde, mulVec, dotProduct], hGZ⟩
  have hb2 : (0 : ℝ) < 2 := by norm_num
  have _ : IsProbabilityMeasure (piqLaplaceNoise 2 2) := by
    rw [piqLaplaceNoise_def]; exact InformationTheory.isProbabilityMeasure_laplacePiMeasure hb2 0
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 2) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb2 0
  have hEval0 : (piqLaplaceNoise 2 2).map (Function.eval (0 : Fin 2)) =
      TauCeti.Probability.laplaceMeasure 0 2 := by
    rw [piqLaplaceNoise_def]; exact InformationTheory.laplacePiMeasure_map_eval hb2 0 0
  have hExp2 : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
    have h1 : (2.5 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hp : Real.exp 2 * Real.exp (-2 : ℝ) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-2 : ℝ)]
  have hIneqD : ∀ d ∈ D, ∀ ξ : Fin 2 → ℝ,
      P.ineqMat *ᵥ affineRecourse (zTilde d) Z ξ ≤ P.ineqRhs ↔
        d 0 / 2 - 10 ≤ ξ 0 ∧ ξ 0 ≤ d 0 / 2 := fun d hd ξ ↦ by
    have hbd : d 0 = 10 ∨ d 0 = 11 := by rcases hd with rfl | rfl <;> simp
    have hP := (box_baseProblem_props 100 10 d (by rcases hbd with h | h <;> linarith)
      (by rcases hbd with h | h <;> linarith) (by rcases hbd with h | h <;> linarith)).1
    rw [hP, affineRecourse_apply]
    simp only [zTilde, Z, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h; rcases hbd with h' | h' <;> exact ⟨by linarith, by linarith⟩
    · intro h; rcases hbd with h' | h' <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hCC : ∀ d ∈ D,
      (∀ z, P.IsAffineFeasible d z → z ∈ Set.Icc (0 : Fin 2 → ℝ) ![100, 10]) ∧
      IsCompact {z | P.IsFeasible d z} ∧
      P.IsOptimal d (zTilde d) ∧ (∀ z, P.IsOptimal d z → z = zTilde d) ∧
      SatisfiesBalanceEquations P.eqMat d (zTilde d) Z ∧
      IsChanceConstrainedFeasible P d (IdentityRecourseSet I)
        (piqLaplaceNoise 2 2) (1 / 5) (zTilde d) Z := fun d hd ↦ by
    have hbd : d 0 = 10 ∨ d 0 = 11 := by rcases hd with rfl | rfl <;> simp
    obtain ⟨_, hBox, hComp, hOpt, hUniq⟩ := box_baseProblem_props 100 10 d
      (by rcases hbd with h | h <;> linarith) (by rcases hbd with h | h <;> linarith)
      (by rcases hbd with h | h <;> linarith)
    refine ⟨hBox, hComp, hOpt, hUniq, hBal d, isChanceConstrainedFeasible_iff.mpr ⟨hZ,
      ChanceConstrained.isMeasureJCCFeasible_iff.mpr ?_,
      (ae_eqMat_affineRecourse_of_satisfiesBalanceEquations (hBal d) _).2⟩⟩
    have hSet : ChanceConstrained.jointSatisfiedEvent
        (affineInequalityConstraint P.ineqMat P.ineqRhs) (zTilde d, Z) =
        (Function.eval (0 : Fin 2)) ⁻¹' Set.Icc (d 0 / 2 - 10) (d 0 / 2) := Set.ext fun ξ ↦
      (ChanceConstrained.mem_jointSatisfiedEvent_iff.trans
        (jointSatisfied_affineInequalityConstraint_iff _ _ _ _ _)).trans (hIneqD d hd ξ)
    rw [hSet, ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Icc, hEval0]
    have hSub : Set.Icc (-4 : ℝ) 4 ⊆ Set.Icc (d 0 / 2 - 10) (d 0 / 2) := fun x hx ↦ by
      rcases hbd with h | h <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine le_trans ?_ (measureReal_mono hSub)
    rw [← compl_compl (Set.Icc (-4 : ℝ) 4), measureReal_compl measurableSet_Icc.compl,
      probReal_univ, compl_Icc_eq,
      measureReal_union (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by linarith [h1.out, h2.out])
        measurableSet_Ioi,
      measureReal_Iio_laplaceMeasure_zero hb2 (by norm_num),
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb2 (by norm_num)]
    norm_num at hExp2 ⊢; linarith
  refine ⟨strictConvexOn_sum_sq_fin2, hI, hZ, hSens, hCC, fun hDP ↦ ?_⟩
  classical
  have hOut0 : ∀ (d : Fin 1 → ℝ) (ξ : Fin 2 → ℝ),
      (I *ᵥ affineRecourse (zTilde d) Z ξ) 0 = d 0 / 2 + ξ 0 := fun d ξ ↦ by
    rw [affineRecourse_apply]; simp [I, Z, zTilde, mulVec, dotProduct]
  let d₀ : Fin 1 → ℝ := ![10]; let d₁ : Fin 1 → ℝ := ![11]
  have hd₀ : d₀ ∈ D := by simp [D, d₀]
  have hd₁ : d₁ ∈ D := by simp [D, d₁]
  have hAdj : AlphaIndistinguishable 1 d₀ d₁ :=
    alphaIndistinguishable_iff.mpr ⟨0, by simp [d₀, d₁]; norm_num,
      fun j hj ↦ absurd (Fin.eq_zero j) hj⟩
  have hInd := ((isPureAlphaDPOn_iff.mp hDP |> isAlphaDPOn_iff.mp) d₀ hd₀ d₁ hd₁ hAdj)
  let E : Set (Fin 2 → ℝ) := (Function.eval (0 : Fin 2)) ⁻¹' Set.Ioo 0 1
  have hEm : MeasurableSet E := measurableSet_Ioo.preimage (measurable_pi_apply 0)
  let sel (d : Fin 1 → ℝ) (ω : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ :=
    if P.ineqMat *ᵥ affineRecourse (zTilde d) Z (ω 0) ≤ P.ineqRhs
      then I *ᵥ affineRecourse (zTilde d) Z (ω 0) else I *ᵥ affineRecourse (zTilde d) Z (ω 1)
  have hSelMeas : ∀ d ∈ D, Measurable (sel d) := fun d hd ↦ by
    have hCond : MeasurableSet {ω : Fin 2 → Fin 2 → ℝ |
        P.ineqMat *ᵥ affineRecourse (zTilde d) Z (ω 0) ≤ P.ineqRhs} := by
      rw [show {ω : Fin 2 → Fin 2 → ℝ |
          P.ineqMat *ᵥ affineRecourse (zTilde d) Z (ω 0) ≤ P.ineqRhs} =
          ((Function.eval (0 : Fin 2)) ∘ (Function.eval (0 : Fin 2))) ⁻¹'
            Set.Icc (d 0 / 2 - 10) (d 0 / 2) from Set.ext fun ω ↦ hIneqD d hd (ω 0)]
      exact measurableSet_Icc.preimage ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
    have hBr : ∀ t : Fin 2, Measurable fun ω : Fin 2 → Fin 2 → ℝ ↦
        I *ᵥ affineRecourse (zTilde d) Z (ω t) := fun t ↦ by
      simp only [affineRecourse_apply]
      exact ((measurable_mulVec I).comp ((measurable_mulVec Z).const_add _)).comp
        (measurable_pi_apply t)
    exact Measurable.ite hCond (hBr 0) (hBr 1)
  have hLe := (hInd.approxIndistinguishableReal hEm).1
  change ((Measure.pi fun _ : Fin 2 ↦ piqLaplaceNoise 2 2).map (sel d₀)).real E ≤
    Real.exp 1 * ((Measure.pi fun _ : Fin 2 ↦ piqLaplaceNoise 2 2).map (sel d₁)).real E + 0 at hLe
  rw [map_measureReal_apply (hSelMeas d₀ hd₀) hEm,
    map_measureReal_apply (hSelMeas d₁ hd₁) hEm] at hLe
  let Q := Measure.pi fun _ : Fin 2 ↦ piqLaplaceNoise 2 2
  let p₀ : ℝ := (TauCeti.Probability.laplaceMeasure 0 2).real (Set.Ioo (-5) (-4))
  have hp₀_pos : 0 < p₀ := by
    dsimp only [p₀]; rw [measureReal_Ioo_laplaceMeasure_zero hb2 (by norm_num) (by norm_num)]
    linarith [Real.exp_lt_exp.mpr (show (-5 : ℝ) / 2 < (-4 : ℝ) / 2 by norm_num)]
  let E₀ : Set (Fin 2 → ℝ) := (Function.eval (0 : Fin 2)) ⁻¹' Set.Ioo (-5) (-4)
  have hpiE₀ : (piqLaplaceNoise 2 2).real E₀ = p₀ := by
    dsimp only [E₀, p₀]
    rw [← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ioo, hEval0]
  have hLower : p₀ ≤ Q.real (sel d₀ ⁻¹' E) := by
    let S₀ : Set (Fin 2 → Fin 2 → ℝ) := Set.univ.pi fun t : Fin 2 ↦ if t = 0 then E₀ else Set.univ
    have hQS₀ : Q.real S₀ = p₀ := by
      dsimp only [Q, S₀]; rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two]
      simp [← measureReal_def, hpiE₀]
    refine hQS₀ ▸ measureReal_mono fun ω hω ↦ ?_
    have h0 : ω 0 ∈ E₀ := by simpa [S₀] using hω 0 (Set.mem_univ 0)
    have h0' : -5 < ω 0 0 ∧ ω 0 0 < -4 := h0
    have hacc : P.ineqMat *ᵥ affineRecourse (zTilde d₀) Z (ω 0) ≤ P.ineqRhs :=
      (hIneqD d₀ hd₀ (ω 0)).mpr
        (by simp only [d₀, Matrix.cons_val_zero]; exact ⟨by linarith, by linarith⟩)
    change sel d₀ ω 0 ∈ Set.Ioo 0 1
    simp only [sel, hacc, ↓reduceIte, hOut0, d₀, Matrix.cons_val_zero, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hUpper : Q.real (sel d₁ ⁻¹' E) ≤ (1 / 5) * p₀ := by
    let F : Set (Fin 2 → ℝ) := (Function.eval (0 : Fin 2)) ⁻¹' (Set.Icc (-9 / 2) (11 / 2))ᶜ
    let E₁ : Set (Fin 2 → ℝ) := (Function.eval (0 : Fin 2)) ⁻¹' Set.Ioo (-11 / 2) (-9 / 2)
    let S₁ : Set (Fin 2 → Fin 2 → ℝ) := Set.univ.pi fun t : Fin 2 ↦ if t = 0 then F else E₁
    have hpiF : (piqLaplaceNoise 2 2).real F ≤ 1 / 5 := by
      dsimp only [F]
      rw [← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Icc.compl, hEval0,
        compl_Icc_eq,
        measureReal_union (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by linarith [h1.out, h2.out])
          measurableSet_Ioi,
        measureReal_Iio_laplaceMeasure_zero hb2 (by norm_num),
        TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb2 (by norm_num)]
      have h1 : Real.exp ((-9 / 2 : ℝ) / 2) ≤ Real.exp (-2 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp (-(11 / 2 - 0) / 2) ≤ Real.exp (-2 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hpiE₁ : (piqLaplaceNoise 2 2).real E₁ ≤ p₀ := by
      dsimp only [E₁, p₀]
      rw [← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ioo, hEval0,
        measureReal_Ioo_laplaceMeasure_zero hb2 (by norm_num) (by norm_num),
        measureReal_Ioo_laplaceMeasure_zero hb2 (by norm_num) (by norm_num)]
      have hFactor : (Real.exp ((-9 / 2 : ℝ) / 2) - Real.exp ((-11 / 2 : ℝ) / 2)) / 2 =
          Real.exp (-1 / 4 : ℝ) * ((Real.exp ((-4 : ℝ) / 2) - Real.exp ((-5 : ℝ) / 2)) / 2) := by
        rw [show Real.exp (-1 / 4 : ℝ) * ((Real.exp ((-4 : ℝ) / 2) - Real.exp ((-5 : ℝ) / 2)) / 2) =
          (Real.exp (-1 / 4 : ℝ) * Real.exp ((-4 : ℝ) / 2) -
            Real.exp (-1 / 4 : ℝ) * Real.exp ((-5 : ℝ) / 2)) / 2 by ring,
          ← Real.exp_add, ← Real.exp_add]; norm_num
      rw [hFactor]
      have hLe1 : Real.exp (-1 / 4 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hDiff : 0 ≤ (Real.exp ((-4 : ℝ) / 2) - Real.exp ((-5 : ℝ) / 2)) / 2 := by
        linarith [Real.exp_lt_exp.mpr (show (-5 : ℝ) / 2 < (-4 : ℝ) / 2 by norm_num)]
      nlinarith
    have hQS₁ : Q.real S₁ ≤ (1 / 5) * p₀ := by
      dsimp only [Q, S₁]; rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two]
      simp only [ENNReal.toReal_mul, ← measureReal_def, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      exact mul_le_mul hpiF hpiE₁ measureReal_nonneg (by norm_num)
    refine (measureReal_mono fun ω hω ↦ ?_).trans hQS₁
    change sel d₁ ω 0 ∈ Set.Ioo 0 1 at hω
    have hrej : ¬ (P.ineqMat *ᵥ affineRecourse (zTilde d₁) Z (ω 0) ≤ P.ineqRhs) := fun hacc ↦ by
      simp only [sel, hacc, ↓reduceIte, hOut0, d₁, Matrix.cons_val_zero, Set.mem_Ioo] at hω
      have hbd := (hIneqD d₁ hd₁ (ω 0)).mp hacc
      simp only [d₁, Matrix.cons_val_zero] at hbd; linarith [hω.2, hbd.1]
    simp only [sel, hrej, ↓reduceIte, hOut0, d₁, Matrix.cons_val_zero, Set.mem_Ioo] at hω
    have hω0 : ω 0 ∈ F := by
      intro hmem; apply hrej; refine (hIneqD d₁ hd₁ (ω 0)).mpr ?_
      simp only [d₁, Matrix.cons_val_zero]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hω1 : ω 1 ∈ E₁ := ⟨by linarith [hω.1], by linarith [hω.2]⟩
    intro t _; fin_cases t <;> simp [hω0, hω1]
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos 1]

end CompositionAndGaussian

end Papers.arxiv_2006_12338
