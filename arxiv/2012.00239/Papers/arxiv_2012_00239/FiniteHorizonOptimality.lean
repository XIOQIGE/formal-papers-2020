module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi, Mohammad M. Baharloo, Amir
   G. Aghdam, "Optimal Distributed Control for Leader-Follower Networks: A Scalable Design",
   arXiv:2012.00239 (v1), https://arxiv.org/abs/2012.00239. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import Papers.arxiv_2012_00239.Basic
public import Papers.arxiv_2012_00239.FiniteHorizon

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Finite-Horizon Optimality and Uniqueness for Leader-Follower Networks

Completion-of-squares cost decomposition, optimality of `finiteOptimalStrategy` across both
measurable centralized and decentralized strategies, and almost-everywhere uniqueness along
closed-loop trajectories, formalized under standard Lean axioms. Zero-indexed time
`t ∈ Finset.range T` represents stages $1, \dots, T$.

## Main declarations

- Cost decomposition & optimal evaluation: `centralizedFiniteCost_eq_completion_of_squares`,
  `decentralizedFiniteCost_finiteOptimalStrategy`,
  `decentralizedFiniteCostENNReal_finiteOptimalStrategy`.
- Optimality over centralized & decentralized strategies:
  `finiteOptimalStrategy_le_centralized_real`, `finiteOptimalStrategy_le_centralized`,
  `finiteOptimalStrategy_le_decentralized`, `finiteOptimalStrategy_le_decentralized_real`.
- Almost-everywhere uniqueness along closed-loop trajectories:
  `centralizedFiniteCostENNReal_eq_optimal_iff`, `decentralizedFiniteCostENNReal_eq_optimal_iff`,
  `optimal_state_ae_eq_of_cost_eq`.

## Source correspondence

From `final1.tex` (`arXiv:2012.00239v1`, Section III
`\ref{sec:main}`):
- Theorem 1 (`\ref{thm:finite}`), optimality and uniqueness:
  `centralizedFiniteCost_eq_completion_of_squares`, `decentralizedFiniteCost_finiteOptimalStrategy`,
  `decentralizedFiniteCostENNReal_finiteOptimalStrategy`, `finiteOptimalStrategy_le_centralized`,
  `finiteOptimalStrategy_le_decentralized`, `centralizedFiniteCostENNReal_eq_optimal_iff`,
  `decentralizedFiniteCostENNReal_eq_optimal_iff`, `optimal_state_ae_eq_of_cost_eq`.

## Formalization Notes

None in the finite-horizon optimality and uniqueness results covered by this module.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2012_00239

section PrivateDPHelpers
private lemma measurable_mulVec {d₁ d₂ : Type*} [Fintype d₂] (M : Matrix d₁ d₂ ℝ) :
    Measurable (fun v : d₂ → ℝ ↦ M *ᵥ v) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simpa [mulVec, dotProduct] using Finset.measurable_fun_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)

private lemma measurable_sumElim {d₁ d₂ : Type*} :
    Measurable (fun p : (d₁ → ℝ) × (d₂ → ℝ) ↦ Sum.elim p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  cases k with
  | inl k => exact (measurable_pi_apply k).comp measurable_fst
  | inr k => exact (measurable_pi_apply k).comp measurable_snd

private lemma memLp_sumElim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] {f : Ω → d₁ → ℝ} {g : Ω → d₂ → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun ω ↦ Sum.elim (f ω) (g ω)) p μ := by
  rw [memLp_pi_iff]; rintro (k | k)
  · exact hf.eval k
  · exact hg.eval k

private lemma centralizedLeaderAction_eq' {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : dx → ℝ) (x_init : Fin n → dx → ℝ) (w0 : ℕ → dx → ℝ) (w : ℕ → Fin n → dx → ℝ)
    (g : CentralizedStrategy n dx du) (t : ℕ) :
    centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w g t =
      g.leader t (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t)
        (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t) := rfl

private lemma centralizedFollowerAction_eq' {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : dx → ℝ) (x_init : Fin n → dx → ℝ) (w0 : ℕ → dx → ℝ) (w : ℕ → Fin n → dx → ℝ)
    (g : CentralizedStrategy n dx du) (t : ℕ) (i : Fin n) :
    centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g t i =
      g.follower t i (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t)
        (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t) := rfl

private noncomputable abbrev clX0 {Ω : Type*} {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ)
    (g : CentralizedStrategy n dx du) (s : ℕ) (ω : Ω) : dx → ℝ :=
  centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
    (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s

private noncomputable abbrev clXF {Ω : Type*} {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ)
    (g : CentralizedStrategy n dx du) (s : ℕ) (ω : Ω) : Fin n → dx → ℝ :=
  centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
    (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s

private noncomputable abbrev clU0 {Ω : Type*} {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ)
    (g : CentralizedStrategy n dx du) (s : ℕ) (ω : Ω) : du → ℝ :=
  centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
    (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s

private noncomputable abbrev clUF {Ω : Type*} {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ)
    (g : CentralizedStrategy n dx du) (s : ℕ) (ω : Ω) : Fin n → du → ℝ :=
  centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
    (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s

private noncomputable def stageQuadValue {n : ℕ} {dx : Type*} [Fintype dx]
    (Mbar : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) (Mbr : Matrix dx dx ℝ)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) : ℝ :=
  Sum.elim x0 (meanField x) ⬝ᵥ (Mbar *ᵥ Sum.elim x0 (meanField x)) +
    (n : ℝ)⁻¹ * ∑ i : Fin n, devField x i ⬝ᵥ (Mbr *ᵥ devField x i)

private noncomputable def stageGap {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (B0 B : Matrix dx du ℝ) (R0 R : Matrix du du ℝ)
    (Mbar : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) (Mbr : Matrix dx dx ℝ)
    (Lbar : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) (Lbr : Matrix du dx ℝ)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) : ℝ :=
  (Sum.elim u0 (meanField u) - Lbar *ᵥ Sum.elim x0 (meanField x)) ⬝ᵥ
    (Matrix.lqrControlHessian (augmentedB B0 B) (augmentedR R0 R) Mbar *ᵥ
      (Sum.elim u0 (meanField u) - Lbar *ᵥ Sum.elim x0 (meanField x))) +
  (n : ℝ)⁻¹ * ∑ i : Fin n, (devField u i - Lbr *ᵥ devField x i) ⬝ᵥ
    (Matrix.lqrControlHessian B R Mbr *ᵥ (devField u i - Lbr *ᵥ devField x i))

private lemma stageQuadValue_nonneg {n : ℕ} {dx : Type*} [Fintype dx]
    {Mbar : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ} {Mbr : Matrix dx dx ℝ}
    (h1 : Mbar.PosSemidef) (h2 : Mbr.PosSemidef) (x0 : dx → ℝ) (x : Fin n → dx → ℝ) :
    0 ≤ stageQuadValue Mbar Mbr x0 x :=
  add_nonneg (by simpa using h1.dotProduct_mulVec_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by
      simpa using h2.dotProduct_mulVec_nonneg _))

private lemma integrable_stageQuadValue {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx : Type*}
    [Fintype dx] {μ : Measure Ω} (Mbar : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) (Mbr : Matrix dx dx ℝ)
    {x0 : Ω → dx → ℝ} {x : Ω → Fin n → dx → ℝ}
    (hx0 : MemLp x0 2 μ) (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ) :
    Integrable (fun ω ↦ stageQuadValue Mbar Mbr (x0 ω) (x ω)) μ :=
  (integrable_dotProduct_mulVec_of_memLp Mbar
      (memLp_sumElim hx0 (memLp_meanField_fun hx))
      (memLp_sumElim hx0 (memLp_meanField_fun hx))).add
    ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_dotProduct_mulVec_of_memLp Mbr
        (memLp_devField hx i) (memLp_devField hx i)).const_mul _)

private lemma posSemidef_quad_nonneg {d : Type*} [Fintype d] {S : Matrix d d ℝ}
    (hS : S.PosSemidef) (v : d → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {d : Type*} [Fintype d] {S : Matrix d d ℝ}
    (hS : S.PosDef) (v : d → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv
  exact absurd h (ne_of_gt (by simpa using hS.dotProduct_mulVec_pos hv))

private lemma stageGap_nonneg {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (B0 B : Matrix dx du ℝ) {R0 R : Matrix du du ℝ}
    {Mbar : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ} {Mbr : Matrix dx dx ℝ}
    (Lbar : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) (Lbr : Matrix du dx ℝ)
    (hRbar : (augmentedR R0 R).PosDef) (hRbr : R.PosDef)
    (hMbar : Mbar.PosSemidef) (hMbr : Mbr.PosSemidef)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    0 ≤ stageGap B0 B R0 R Mbar Mbr Lbar Lbr x0 x u0 u :=
  add_nonneg
    (posSemidef_quad_nonneg
      (Matrix.posDef_lqrControlHessian (augmentedB B0 B) hRbar hMbar).posSemidef _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      posSemidef_quad_nonneg (Matrix.posDef_lqrControlHessian B hRbr hMbr).posSemidef _))

private lemma integrable_stageGap {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx du : Type*}
    [Fintype dx] [Fintype du] {μ : Measure Ω}
    (B0 B : Matrix dx du ℝ) (R0 R : Matrix du du ℝ)
    (Mbar : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) (Mbr : Matrix dx dx ℝ)
    (Lbar : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) (Lbr : Matrix du dx ℝ)
    {x0 : Ω → dx → ℝ} {x : Ω → Fin n → dx → ℝ} {u0 : Ω → du → ℝ} {u : Ω → Fin n → du → ℝ}
    (hx0 : MemLp x0 2 μ) (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ)
    (hu0 : MemLp u0 2 μ) (hu : ∀ i, MemLp (fun ω ↦ u ω i) 2 μ) :
    Integrable (fun ω ↦ stageGap B0 B R0 R Mbar Mbr Lbar Lbr (x0 ω) (x ω) (u0 ω) (u ω)) μ :=
  (integrable_dotProduct_mulVec_of_memLp _
      ((memLp_sumElim hu0 (memLp_meanField_fun hu)).sub
        (memLp_matrix_mulVec _ (memLp_sumElim hx0 (memLp_meanField_fun hx))))
      ((memLp_sumElim hu0 (memLp_meanField_fun hu)).sub
        (memLp_matrix_mulVec _ (memLp_sumElim hx0 (memLp_meanField_fun hx))))).add
    ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_dotProduct_mulVec_of_memLp _
        ((memLp_devField hu i).sub (memLp_matrix_mulVec _ (memLp_devField hx i)))
        ((memLp_devField hu i).sub (memLp_matrix_mulVec _ (memLp_devField hx i)))).const_mul _)

private lemma stageWeights_riccatiPos {dx du : Type*} [Finite du]
    {Q0 Q P H : ℕ → Matrix dx dx ℝ} {R0 R : ℕ → Matrix du du ℝ} {T : ℕ}
    (hw : ∀ s < T, IsPositiveStageWeights (Q0 s) (Q s) (P s) (H s) (R0 s) (R s)) :
    (∀ s < T, (augmentedQ (Q0 s) (Q s) (P s)).PosSemidef) ∧
      (∀ s < T, (augmentedR (R0 s) (R s)).PosDef) ∧
      (∀ s < T, (Q s + P s + H s).PosSemidef) ∧
      (∀ s < T, (R s).PosDef) :=
  ⟨fun s hs ↦ (hw s hs).2.2.2.2.2.2.2.1, fun s hs ↦ (hw s hs).posDef_augmentedR,
    fun s hs ↦ (hw s hs).2.2.2.2.2.2.1, fun s hs ↦ (hw s hs).2.2.2.2.2.2.2.2.2⟩

private lemma centralized_step_completion_of_squares {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ s < T, IsPositiveStageWeights (Q0 s) (Q s) (P s) (H s) (R0 s) (R s))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (hu : ∀ s < T,
      MemLp (fun ω ↦ centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s i) 2 μ)
    {t : ℕ} (ht : t < T) :
    let x0s (s : ℕ) (ω : Ω) := centralizedLeaderState A0 D0 B0 A D E B (x0_init ω)
      (fun i ↦ x_init i ω) (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    let xs (s : ℕ) (ω : Ω) := centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
      (fun i ↦ x_init i ω) (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    let u0s (s : ℕ) (ω : Ω) := centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω)
      (fun i ↦ x_init i ω) (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    let us (s : ℕ) (ω : Ω) := centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
      (fun i ↦ x_init i ω) (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    (∫ ω, stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
        (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) +
      (∫ ω, stageQuadValue (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1))
        (breveRiccati A B Q P H R T (t + 1)) (x0s (t + 1) ω) (xs (t + 1) ω) ∂μ) =
      (∫ ω, stageQuadValue (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t)
        (breveRiccati A B Q P H R T t) (x0s t ω) (xs t ω) ∂μ) +
      (∫ ω, stageQuadValue (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1))
        (breveRiccati A B Q P H R T (t + 1)) (w0 t ω) (fun i ↦ w t i ω) ∂μ) +
      (∫ ω, stageGap (B0 t) (B t) (R0 t) (R t)
        (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1))
        (breveRiccati A B Q P H R T (t + 1))
        (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t) (breveGain A B Q P H R T t)
        (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) := by
  intro x0s xs u0s us
  have hwt := hw t ht
  obtain ⟨hQbar, hRbar, hQbr, hRbr⟩ := stageWeights_riccatiPos hw
  have hMbar_psd := posSemidef_barRiccati A0 D0 E A D B0 B T hQbar hRbar (t + 1)
  have hMbr_psd := posSemidef_breveRiccati A B T hQbr hRbr (t + 1)
  have hx := memLp_centralizedStates_of_memLp_actions A0 D0 B0 A D E B hp g T hu
  obtain ⟨hx0t, hxt⟩ := hx t (Nat.le_of_lt ht)
  obtain ⟨hx0t1, hxt1⟩ := hx (t + 1) ht
  obtain ⟨hu0t, hut⟩ := hu t ht
  have hz_lp := memLp_sumElim hx0t (memLp_meanField_fun hxt)
  have hv_lp := memLp_sumElim hu0t (memLp_meanField_fun hut)
  have hz1_lp := memLp_sumElim hx0t1 (memLp_meanField_fun hxt1)
  have hdx_lp : ∀ i, MemLp (fun ω ↦ devField (xs t ω) i) 2 μ := fun i ↦ memLp_devField hxt i
  have hdu_lp : ∀ i, MemLp (fun ω ↦ devField (us t ω) i) 2 μ := fun i ↦ memLp_devField hut i
  have hdx1_lp : ∀ i, MemLp (fun ω ↦ devField (xs (t + 1) ω) i) 2 μ := fun i ↦
    memLp_devField hxt1 i
  have hw_bar_lp : MemLp (fun ω ↦ Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))) 2 μ :=
    memLp_sumElim (hp.2.2.2.2.2.2.2.1 t) (memLp_meanField (hp.2.2.2.2.2.2.2.2.1 t))
  have hw_dev_lp : ∀ i, MemLp (fun ω ↦ devField (fun j ↦ w t j ω) i) 2 μ := fun i ↦
    memLp_devField (x := fun ω j ↦ w t j ω) (hp.2.2.2.2.2.2.2.2.1 t) i
  have hXbar_lp : MemLp (fun ω ↦
      augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ Sum.elim (x0s t ω) (meanField (xs t ω)) +
      augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))) 2 μ :=
    (memLp_matrix_mulVec _ hz_lp).add (memLp_matrix_mulVec _ hv_lp)
  have hY_lp : ∀ i, MemLp (fun ω ↦
      A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) 2 μ := fun i ↦
    (memLp_matrix_mulVec _ (hdx_lp i)).add (memLp_matrix_mulVec _ (hdu_lp i))
  have hind := indepFun_centralizedTuple_noise A0 D0 B0 A D E B hp hg t
  have hbar_ind : IndepFun
      (fun ω ↦ augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ
        Sum.elim (x0s t ω) (meanField (xs t ω)) +
        augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω)))
      (fun ω ↦ Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))) μ := by
    let φ₁ : (dx → ℝ) × (Fin n → dx → ℝ) × (du → ℝ) × (Fin n → du → ℝ) → (dx ⊕ dx → ℝ) :=
      fun p ↦ augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ Sum.elim p.1 (meanField p.2.1) +
        augmentedB (B0 t) (B t) *ᵥ Sum.elim p.2.2.1 (meanField p.2.2.2)
    let φ₂ : (dx → ℝ) × (Fin n → dx → ℝ) → (dx ⊕ dx → ℝ) :=
      fun q ↦ Sum.elim q.1 (meanField q.2)
    have hφ₁ : Measurable φ₁ :=
      ((measurable_mulVec _).comp (measurable_sumElim.comp
        (measurable_fst.prodMk
          (measurable_meanField.comp (measurable_fst.comp measurable_snd))))).add
      ((measurable_mulVec _).comp (measurable_sumElim.comp
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_meanField.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    have hφ₂ : Measurable φ₂ :=
      measurable_sumElim.comp (measurable_fst.prodMk (measurable_meanField.comp measurable_snd))
    exact hind.comp hφ₁ hφ₂
  have hdev_ind : ∀ i, IndepFun
      (fun ω ↦ A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i)
      (fun ω ↦ devField (fun j ↦ w t j ω) i) μ := fun i ↦ by
    let φ₁ : (dx → ℝ) × (Fin n → dx → ℝ) × (du → ℝ) × (Fin n → du → ℝ) → (dx → ℝ) :=
      fun p ↦ A t *ᵥ (p.2.1 i - meanField p.2.1) + B t *ᵥ (p.2.2.2 i - meanField p.2.2.2)
    let φ₂ : (dx → ℝ) × (Fin n → dx → ℝ) → (dx → ℝ) := fun q ↦ q.2 i - meanField q.2
    have hφ₁ : Measurable φ₁ :=
      ((measurable_mulVec (A t)).comp
        (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).sub
          (measurable_meanField.comp (measurable_fst.comp measurable_snd)))).add
      ((measurable_mulVec (B t)).comp
        (((measurable_pi_apply i).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))).sub
          (measurable_meanField.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    have hφ₂ : Measurable φ₂ :=
      ((measurable_pi_apply i).comp measurable_snd).sub (measurable_meanField.comp measurable_snd)
    exact hind.comp hφ₁ hφ₂
  have hwbar_mean : ∀ k, ∫ ω, Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) k ∂μ = 0 := by
    rintro (k | k)
    · exact hp.2.2.2.2.2.2.2.2.2.1 t k
    · exact integral_meanField_zero (hp.2.2.2.2.2.2.2.2.1 t) (hp.2.2.2.2.2.2.2.2.2.2 t) k
  have hwdev_mean : ∀ i k, ∫ ω, devField (fun j ↦ w t j ω) i k ∂μ = 0 := fun i k ↦
    integral_devField_zero (hp.2.2.2.2.2.2.2.2.1 t) (hp.2.2.2.2.2.2.2.2.2.2 t) i k
  have hbar_orth := integral_add_dotProduct_mulVec_of_indepFun hMbar_psd.isHermitian.isSymm
    hbar_ind hXbar_lp hw_bar_lp hwbar_mean
  have hdev_orth : ∀ i,
      ∫ ω, (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i +
          devField (fun j ↦ w t j ω) i) ⬝ᵥ
        (breveRiccati A B Q P H R T (t + 1) *ᵥ
          (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i +
            devField (fun j ↦ w t j ω) i)) ∂μ =
      (∫ ω, (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) ⬝ᵥ
          (breveRiccati A B Q P H R T (t + 1) *ᵥ
            (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i)) ∂μ) +
        (∫ ω, devField (fun j ↦ w t j ω) i ⬝ᵥ
          (breveRiccati A B Q P H R T (t + 1) *ᵥ devField (fun j ↦ w t j ω) i) ∂μ) := fun i ↦
    integral_add_dotProduct_mulVec_of_indepFun hMbr_psd.isHermitian.isSymm (hdev_ind i) (hY_lp i)
      (hw_dev_lp i) (hwdev_mean i)
  have hz1_eq : ∀ ω, Sum.elim (x0s (t + 1) ω) (meanField (xs (t + 1) ω)) =
      (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ Sum.elim (x0s t ω) (meanField (xs t ω)) +
        augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))) +
      Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) := fun ω ↦ by
    dsimp only [x0s, xs, u0s, us]
    rw [centralizedLeaderState_succ, centralizedFollowerState_succ,
      sumElim_leaderStep_meanField_followerStep hn]
  have hdx1_eq : ∀ i ω, devField (xs (t + 1) ω) i =
      (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) +
        devField (fun j ↦ w t j ω) i := fun i ω ↦ by
    dsimp only [xs, us]
    rw [centralizedFollowerState_succ, devField_followerStep hn]
  have hY_int : ∀ i, Integrable (fun ω ↦
      (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) ⬝ᵥ
        (breveRiccati A B Q P H R T (t + 1) *ᵥ
          (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i))) μ := fun i ↦
    integrable_dotProduct_mulVec_of_memLp _ (hY_lp i) (hY_lp i)
  have hW_int : ∀ i, Integrable (fun ω ↦ devField (fun j ↦ w t j ω) i ⬝ᵥ
      (breveRiccati A B Q P H R T (t + 1) *ᵥ devField (fun j ↦ w t j ω) i)) μ := fun i ↦
    integrable_dotProduct_mulVec_of_memLp _ (hw_dev_lp i) (hw_dev_lp i)
  have hI_val1 : (∫ ω, stageQuadValue (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1))
        (breveRiccati A B Q P H R T (t + 1)) (x0s (t + 1) ω) (xs (t + 1) ω) ∂μ) =
      (∫ ω, (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ
          Sum.elim (x0s t ω) (meanField (xs t ω)) +
          augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))) ⬝ᵥ
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *ᵥ
            (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ
              Sum.elim (x0s t ω) (meanField (xs t ω)) +
              augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω)))) ∂μ) +
      (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n,
          (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) ⬝ᵥ
            (breveRiccati A B Q P H R T (t + 1) *ᵥ
              (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i)) ∂μ) +
      (∫ ω, stageQuadValue (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1))
        (breveRiccati A B Q P H R T (t + 1)) (w0 t ω) (fun i ↦ w t i ω) ∂μ) := by
    simp only [stageQuadValue]
    rw [integral_add (integrable_dotProduct_mulVec_of_memLp _ hz1_lp hz1_lp)
        ((integrable_finsetSum Finset.univ fun i _ ↦
          integrable_dotProduct_mulVec_of_memLp _ (hdx1_lp i) (hdx1_lp i)).const_mul _),
      integral_add (integrable_dotProduct_mulVec_of_memLp _ hw_bar_lp hw_bar_lp)
        ((integrable_finsetSum Finset.univ fun i _ ↦ hW_int i).const_mul _)]
    have hleft : (∫ ω, Sum.elim (x0s (t + 1) ω) (meanField (xs (t + 1) ω)) ⬝ᵥ
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *ᵥ
            Sum.elim (x0s (t + 1) ω) (meanField (xs (t + 1) ω))) ∂μ) =
        (∫ ω, (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ
            Sum.elim (x0s t ω) (meanField (xs t ω)) +
            augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))) ⬝ᵥ
            (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *ᵥ
              (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ
                Sum.elim (x0s t ω) (meanField (xs t ω)) +
                augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω)))) ∂μ) +
        ∫ ω, Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) ⬝ᵥ
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *ᵥ
            Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))) ∂μ := by
      simp_rw [hz1_eq]; exact hbar_orth
    have hright : (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, devField (xs (t + 1) ω) i ⬝ᵥ
            (breveRiccati A B Q P H R T (t + 1) *ᵥ devField (xs (t + 1) ω) i) ∂μ) =
        (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n,
          (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) ⬝ᵥ
            (breveRiccati A B Q P H R T (t + 1) *ᵥ
              (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i)) ∂μ) +
        (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, devField (fun j ↦ w t j ω) i ⬝ᵥ
            (breveRiccati A B Q P H R T (t + 1) *ᵥ devField (fun j ↦ w t j ω) i) ∂μ) := by
      have hYW_int : ∀ i, Integrable (fun ω ↦
          devField (xs (t + 1) ω) i ⬝ᵥ
            (breveRiccati A B Q P H R T (t + 1) *ᵥ devField (xs (t + 1) ω) i)) μ := fun i ↦
        integrable_dotProduct_mulVec_of_memLp _ (hdx1_lp i) (hdx1_lp i)
      simp_rw [integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦ hYW_int i,
        integral_finsetSum Finset.univ fun i _ ↦ hY_int i,
        integral_finsetSum Finset.univ fun i _ ↦ hW_int i]
      have hterm : ∀ i,
          (∫ ω, devField (xs (t + 1) ω) i ⬝ᵥ
              (breveRiccati A B Q P H R T (t + 1) *ᵥ devField (xs (t + 1) ω) i) ∂μ) =
            (∫ ω, (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) ⬝ᵥ
                (breveRiccati A B Q P H R T (t + 1) *ᵥ
                  (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i)) ∂μ) +
              ∫ ω, devField (fun j ↦ w t j ω) i ⬝ᵥ
                (breveRiccati A B Q P H R T (t + 1) *ᵥ devField (fun j ↦ w t j ω) i) ∂μ :=
        fun i ↦ by simp_rw [hdx1_eq i]; exact hdev_orth i
      simp_rw [hterm, Finset.sum_add_distrib, mul_add]
    rw [hleft, hright]; ring
  have hsc_int : Integrable (fun ω ↦
      stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t) (x0s t ω) (xs t ω) (u0s t ω) (us t ω)) μ :=
    integrable_stageCost_of_memLp_actions A0 D0 B0 A D E B Q0 Q P H R0 R hp g T hu t ht
  have hXbar_int := integrable_dotProduct_mulVec_of_memLp
    (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) hXbar_lp hXbar_lp
  have hYsum_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) ⬝ᵥ
        (breveRiccati A B Q P H R T (t + 1) *ᵥ
          (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i))) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hY_int i).const_mul _
  have hval_t_int := integrable_stageQuadValue
    (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t) (breveRiccati A B Q P H R T t) hx0t hxt
  have hgap_t_int := integrable_stageGap (B0 t) (B t) (R0 t) (R t)
    (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) (breveRiccati A B Q P H R T (t + 1))
    (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t) (breveGain A B Q P H R T t) hx0t hxt hu0t hut
  have hpt : ∀ ω,
      stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t) (x0s t ω) (xs t ω) (u0s t ω) (us t ω) +
        (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ Sum.elim (x0s t ω) (meanField (xs t ω)) +
          augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))) ⬝ᵥ
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *ᵥ
            (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ
              Sum.elim (x0s t ω) (meanField (xs t ω)) +
              augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω)))) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) ⬝ᵥ
            (breveRiccati A B Q P H R T (t + 1) *ᵥ
              (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i)) =
      stageQuadValue (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t)
        (breveRiccati A B Q P H R T t) (x0s t ω) (xs t ω) +
      stageGap (B0 t) (B t) (R0 t) (R t)
        (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1))
        (breveRiccati A B Q P H R T (t + 1))
        (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t) (breveGain A B Q P H R T t)
        (x0s t ω) (xs t ω) (u0s t ω) (us t ω) := by
    intro ω
    have hdec := stageCost_eq_decoupled (Q0 := Q0 t) (R0 := R0 t) hn
      hwt.2.2.1 hwt.2.2.2.1 hwt.2.2.2.2.1 hwt.2.2.2.2.2.1 (x0s t ω) (xs t ω) (u0s t ω) (us t ω)
    have hcomp_bar := Matrix.lqr_step_completion_of_squares
      (augmentedA (A0 t) (D0 t) (E t) (A t) (D t)) (augmentedB (B0 t) (B t))
      (augmentedQ (Q0 t) (Q t) (P t)) (hRbar t ht) hMbar_psd
      (Sum.elim (x0s t ω) (meanField (xs t ω))) (Sum.elim (u0s t ω) (meanField (us t ω)))
    rw [← barRiccati_of_lt A0 D0 E A D B0 B Q0 Q P R0 R ht] at hcomp_bar
    have hbar_sign : Sum.elim (u0s t ω) (meanField (us t ω)) +
        Matrix.lqrGain (augmentedA (A0 t) (D0 t) (E t) (A t) (D t)) (augmentedB (B0 t) (B t))
          (augmentedR (R0 t) (R t)) (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) *ᵥ
          Sum.elim (x0s t ω) (meanField (xs t ω)) =
        Sum.elim (u0s t ω) (meanField (us t ω)) -
          barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ Sum.elim (x0s t ω) (meanField (xs t ω)) := by
      rw [barGain_def, neg_mulVec, sub_neg_eq_add]
    rw [hbar_sign] at hcomp_bar
    have hcomp_br : ∀ i : Fin n,
        devField (xs t ω) i ⬝ᵥ ((Q t + P t + H t) *ᵥ devField (xs t ω) i) +
          devField (us t ω) i ⬝ᵥ (R t *ᵥ devField (us t ω) i) +
          (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) ⬝ᵥ
            (breveRiccati A B Q P H R T (t + 1) *ᵥ
              (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i)) =
        devField (xs t ω) i ⬝ᵥ (breveRiccati A B Q P H R T t *ᵥ devField (xs t ω) i) +
          (devField (us t ω) i - breveGain A B Q P H R T t *ᵥ devField (xs t ω) i) ⬝ᵥ
            (Matrix.lqrControlHessian (B t) (R t) (breveRiccati A B Q P H R T (t + 1)) *ᵥ
              (devField (us t ω) i - breveGain A B Q P H R T t *ᵥ devField (xs t ω) i)) := by
      intro i
      have hi := Matrix.lqr_step_completion_of_squares (A t) (B t) (Q t + P t + H t)
        (hRbr t ht) hMbr_psd (devField (xs t ω) i) (devField (us t ω) i)
      rw [← breveRiccati_of_lt A B Q P H R ht] at hi
      have hbr_sign : devField (us t ω) i +
          Matrix.lqrGain (A t) (B t) (R t) (breveRiccati A B Q P H R T (t + 1)) *ᵥ
            devField (xs t ω) i =
          devField (us t ω) i - breveGain A B Q P H R T t *ᵥ devField (xs t ω) i := by
        rw [breveGain_def, neg_mulVec, sub_neg_eq_add]
      rwa [hbr_sign] at hi
    rw [hdec]
    simp only [stageQuadValue, stageGap]
    have hsum_comb :
        ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (devField (xs t ω) i ⬝ᵥ ((Q t + P t + H t) *ᵥ devField (xs t ω) i) +
            devField (us t ω) i ⬝ᵥ (R t *ᵥ devField (us t ω) i))) +
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) ⬝ᵥ
              (breveRiccati A B Q P H R T (t + 1) *ᵥ
                (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          devField (xs t ω) i ⬝ᵥ (breveRiccati A B Q P H R T t *ᵥ devField (xs t ω) i) +
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            (devField (us t ω) i - breveGain A B Q P H R T t *ᵥ devField (xs t ω) i) ⬝ᵥ
              (Matrix.lqrControlHessian (B t) (R t) (breveRiccati A B Q P H R T (t + 1)) *ᵥ
                (devField (us t ω) i - breveGain A B Q P H R T t *ᵥ devField (xs t ω) i)) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      simp_rw [hcomp_br, Finset.sum_add_distrib, mul_add]
    linarith [hcomp_bar, hsum_comb]
  have hint_eq : (∫ ω, stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
        (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) +
      (∫ ω, (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ
          Sum.elim (x0s t ω) (meanField (xs t ω)) +
          augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))) ⬝ᵥ
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *ᵥ
            (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ
              Sum.elim (x0s t ω) (meanField (xs t ω)) +
              augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω)))) ∂μ) +
      (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n,
          (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i) ⬝ᵥ
            (breveRiccati A B Q P H R T (t + 1) *ᵥ
              (A t *ᵥ devField (xs t ω) i + B t *ᵥ devField (us t ω) i)) ∂μ) =
      (∫ ω, stageQuadValue (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t)
        (breveRiccati A B Q P H R T t) (x0s t ω) (xs t ω) ∂μ) +
      (∫ ω, stageGap (B0 t) (B t) (R0 t) (R t)
        (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1))
        (breveRiccati A B Q P H R T (t + 1))
        (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t) (breveGain A B Q P H R T t)
        (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) := by
    have h12_int : Integrable (fun ω ↦
        stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t) (x0s t ω) (xs t ω) (u0s t ω) (us t ω) +
          (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ
              Sum.elim (x0s t ω) (meanField (xs t ω)) +
            augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))) ⬝ᵥ
            (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *ᵥ
              (augmentedA (A0 t) (D0 t) (E t) (A t) (D t) *ᵥ
                  Sum.elim (x0s t ω) (meanField (xs t ω)) +
                augmentedB (B0 t) (B t) *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))))) μ :=
      hsc_int.add hXbar_int
    rw [← integral_add hsc_int hXbar_int, ← integral_add h12_int hYsum_int,
      ← integral_add hval_t_int hgap_t_int]
    exact integral_congr_ae (ae_of_all _ hpt)
  rw [hI_val1]; linarith

private lemma centralizedFiniteCost_eq_completion_of_squares_of_memLp {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (hu : ∀ t < T,
      MemLp (fun ω ↦ centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) :
    centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
      finiteOptimalCostReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T +
        ∑ t ∈ Finset.range T, ∫ ω, stageGap (B0 t) (B t) (R0 t) (R t)
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1))
          (breveRiccati A B Q P H R T (t + 1))
          (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t) (breveGain A B Q P H R T t)
          (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
          (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
          (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
          (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) ∂μ := by
  let x0s := clX0 A0 D0 B0 A D E B x0_init x_init w0 w g
  let xs := clXF A0 D0 B0 A D E B x0_init x_init w0 w g
  let u0s := clU0 A0 D0 B0 A D E B x0_init x_init w0 w g
  let us := clUF A0 D0 B0 A D E B x0_init x_init w0 w g
  let V (s : ℕ) : ℝ := ∫ ω, stageQuadValue (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T s)
    (breveRiccati A B Q P H R T s) (x0s s ω) (xs s ω) ∂μ
  let N (s : ℕ) : ℝ := ∫ ω, stageQuadValue (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (s + 1))
    (breveRiccati A B Q P H R T (s + 1)) (w0 s ω) (fun i ↦ w s i ω) ∂μ
  let G (s : ℕ) : ℝ := ∫ ω, stageGap (B0 s) (B s) (R0 s) (R s)
    (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (s + 1)) (breveRiccati A B Q P H R T (s + 1))
    (barGain A0 D0 E A D B0 B Q0 Q P R0 R T s) (breveGain A B Q P H R T s)
    (x0s s ω) (xs s ω) (u0s s ω) (us s ω) ∂μ
  have htele : ∀ k ≤ T,
      (∑ s ∈ Finset.range k, ∫ ω, stageCost (Q0 s) (Q s) (P s) (H s) (R0 s) (R s)
        (x0s s ω) (xs s ω) (u0s s ω) (us s ω) ∂μ) + V k =
      V 0 + ∑ s ∈ Finset.range k, (N s + G s) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_le hk
      have hstep := centralized_step_completion_of_squares hn A0 D0 B0 A D E B Q0 Q P H R0 R
        hp T hw hg hu hkT
      change _ + V (k + 1) = V k + N k + G k at hstep
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [ih (Nat.le_of_lt hkT), hstep]
  have hT := htele T le_rfl
  have hVT : V T = 0 := by
    simp only [V, stageQuadValue, barRiccati_self, breveRiccati_self, zero_mulVec, dotProduct_zero,
      Finset.sum_const_zero, mul_zero, add_zero, integral_zero]
  have hcost : centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
      ∑ s ∈ Finset.range T, ∫ ω, stageCost (Q0 s) (Q s) (P s) (H s) (R0 s) (R s)
        (x0s s ω) (xs s ω) (u0s s ω) (us s ω) ∂μ := by
    rw [centralizedFiniteCost_def]
    exact integral_finsetSum (Finset.range T) fun s hs ↦
      integrable_stageCost_of_memLp_actions A0 D0 B0 A D E B Q0 Q P H R0 R hp g T hu s
        (Finset.mem_range.mp hs)
  rw [hcost, finiteOptimalCostReal_def]
  rw [hVT, add_zero, Finset.sum_add_distrib] at hT
  dsimp only [V, N, G, stageQuadValue, x0s, xs, u0s, us, clX0, clXF, clU0, clUF] at hT
  simp only [centralizedLeaderState_zero, centralizedFollowerState_zero] at hT
  linarith [hT]
end PrivateDPHelpers

/-- **Completion-of-squares cost decomposition**: for every measurable centralized strategy `g`
with finite `ℝ≥0∞` cost, `centralizedFiniteCost` decomposes into `finiteOptimalCostReal` plus a
nonnegative sum of expected quadratic control deviations. -/
theorem centralizedFiniteCost_eq_completion_of_squares {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (hfin : centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w T g ≠ ⊤) :
    centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
      finiteOptimalCostReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T +
        ∑ t ∈ Finset.range T, ∫ ω,
          (Sum.elim (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
            (meanField (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
              (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)) -
            barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ
              Sum.elim (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
                  (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
                (meanField (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
                  (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t))) ⬝ᵥ
            (Matrix.lqrControlHessian (augmentedB (B0 t) (B t)) (augmentedR (R0 t) (R t))
                (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) *ᵥ
              (Sum.elim (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
                  (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
                (meanField (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
                  (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)) -
                barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ
                  Sum.elim (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω)
                      (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
                    (meanField (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
                      (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)))) +
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            (devField (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
                (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) i -
              breveGain A B Q P H R T t *ᵥ
                devField (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
                  (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) i) ⬝ᵥ
              (Matrix.lqrControlHessian (B t) (R t) (breveRiccati A B Q P H R T (t + 1)) *ᵥ
                (devField (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
                    (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) i -
                  breveGain A B Q P H R T t *ᵥ
                    devField (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
                      (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) i)) ∂μ :=
  centralizedFiniteCost_eq_completion_of_squares_of_memLp hn A0 D0 B0 A D E B Q0 Q P H R0 R
    hp T hw hg ((centralizedFiniteCostENNReal_ne_top_iff A0 D0 B0 A D E B Q0 Q P H R0 R
      hn hp T hw hg).mp hfin)

section PrivateOptHelpers
private lemma finiteOptimalStrategy_bar_gap_zero {n : ℕ} {dx du : Type*} [Fintype dx]
    [Fintype du] [DecidableEq du] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) :
    let g := finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T
    Sum.elim (g.leader t x0 (meanField x))
      (meanField (fun i ↦ g.follower t i (x i) (meanField x) x0)) -
      barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ Sum.elim x0 (meanField x) = 0 := by
  intro g
  have hmf : meanField (fun i ↦ g.follower t i (x i) (meanField x) x0) =
      barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
        barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ meanField x := by
    have hfun : (fun i ↦ g.follower t i (x i) (meanField x) x0) =
        (fun i ↦ breveGain A B Q P H R T t *ᵥ x i) +
          (fun _ ↦ barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
            (barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t -
              breveGain A B Q P H R T t) *ᵥ meanField x) := by
      ext i k; dsimp only [g]
      simp only [finiteOptimalStrategy_follower_apply, Pi.add_apply]; ring
    rw [hfun, meanField_add, meanField_mulVec, meanField_const hn, sub_mulVec]
    ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hmul : barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ Sum.elim x0 (meanField x) =
      Sum.elim (barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
          barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ meanField x)
        (barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
          barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ meanField x) := by
    rw [barGain_eq_fromBlocks, Matrix.fromBlocks_mulVec]; rfl
  rw [hmul, sub_eq_zero]
  ext (k | k)
  · dsimp only [g]; simp only [finiteOptimalStrategy_leader_apply]; rfl
  · simp only [hmf]; rfl

private lemma finiteOptimalStrategy_dev_gap_zero {n : ℕ} {dx du : Type*} [Fintype dx]
    [Fintype du] [DecidableEq du] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (i : Fin n) :
    let g := finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T
    devField (fun j ↦ g.follower t j (x j) (meanField x) x0) i -
      breveGain A B Q P H R T t *ᵥ devField x i = 0 := by
  intro g
  have hfun : (fun j ↦ g.follower t j (x j) (meanField x) x0) =
      (fun j ↦ breveGain A B Q P H R T t *ᵥ x j) +
        (fun _ ↦ barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
          (barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t -
            breveGain A B Q P H R T t) *ᵥ meanField x) := by
    ext j k; dsimp only [g]
    simp only [finiteOptimalStrategy_follower_apply, Pi.add_apply]; ring
  rw [hfun, devField_add, devField_mulVec,
    show devField (fun _ : Fin n ↦ barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
        (barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t - breveGain A B Q P H R T t) *ᵥ meanField x)
      i = 0 from by rw [devField_def, meanField_const hn, sub_self],
    add_zero, sub_self]

private lemma centralizedFiniteCostENNReal_finiteOptimalStrategy_ne_top {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} (hn : 1 ≤ n) (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)) :
    decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
      (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) ≠ ⊤ := by
  refine (decentralizedFiniteCostENNReal_ne_top_iff A0 D0 B0 A D E B Q0 Q P H R0 R hn hp T hw
    (isMeasurableDecentralized_finiteOptimalStrategy A0 D0 B0 A D E B Q0 Q P H R0 R T)).mpr
    fun t _ ↦ ?_
  have hmem := memLp_finiteOptimalStrategy A0 D0 B0 A D E B Q0 Q P H R0 R hp T t
  exact ⟨hmem.2.2.1, hmem.2.2.2⟩

private lemma centralizedFollowerAction_toCentralized_eq {n : ℕ} {dx du : Type*}
    [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : dx → ℝ) (x_init : Fin n → dx → ℝ) (w0 : ℕ → dx → ℝ) (w : ℕ → Fin n → dx → ℝ)
    (g : DecentralizedStrategy n dx du) (t : ℕ) :
    centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t =
      fun j ↦ g.follower t j
        (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t j)
        (meanField (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w
          g.toCentralized t))
        (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t) := by
  funext j
  rw [centralizedFollowerAction_eq', DecentralizedStrategy.toCentralized_follower]
end PrivateOptHelpers

/-- Exact $\mathbb{R}$-valued finite-horizon cost of `finiteOptimalStrategy`. -/
theorem decentralizedFiniteCost_finiteOptimalStrategy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)) :
    decentralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) =
      finiteOptimalCostReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T := by
  let g := finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T
  have hfin := centralizedFiniteCostENNReal_finiteOptimalStrategy_ne_top hn A0 D0 B0 A D E B
    Q0 Q P H R0 R hp T hw
  have hdec := centralizedFiniteCost_eq_completion_of_squares hn A0 D0 B0 A D E B Q0 Q P H R0 R
    hp T hw
    ((isMeasurableDecentralized_finiteOptimalStrategy
      A0 D0 B0 A D E B Q0 Q P H R0 R T).toCentralized) hfin
  rw [decentralizedFiniteCost_def]
  change centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
      g.toCentralized = _
  rw [hdec]
  have hzero : ∀ t ∈ Finset.range T, ∫ ω, stageGap (B0 t) (B t) (R0 t) (R t)
      (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1))
      (breveRiccati A B Q P H R T (t + 1))
      (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t) (breveGain A B Q P H R T t)
      (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g.toCentralized t)
      (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g.toCentralized t)
      (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g.toCentralized t)
      (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g.toCentralized t) ∂μ = 0 := fun t _ ↦ by
    have hpt1 : ∀ ω,
        Sum.elim (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g.toCentralized t)
          (meanField (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
            (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g.toCentralized t)) -
          barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ
            Sum.elim (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
                (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g.toCentralized t)
              (meanField (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
                (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
                g.toCentralized t)) = 0 := fun ω ↦ by
      dsimp only [g]
      rw [centralizedLeaderAction_eq', DecentralizedStrategy.toCentralized_leader,
        centralizedFollowerAction_toCentralized_eq]
      exact finiteOptimalStrategy_bar_gap_zero hn A0 D0 B0 A D E B Q0 Q P H R0 R T t _ _
    have hpt2 : ∀ ω i,
        devField (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g.toCentralized t) i -
          breveGain A B Q P H R T t *ᵥ
            devField (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
              (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
              g.toCentralized t) i = 0 := fun ω i ↦ by
      dsimp only [g]
      rw [centralizedFollowerAction_toCentralized_eq]
      exact finiteOptimalStrategy_dev_gap_zero hn A0 D0 B0 A D E B Q0 Q P H R0 R T t _ _ i
    simp only [stageGap, hpt1, hpt2, Matrix.mulVec_zero, dotProduct_zero,
      Finset.sum_const_zero, mul_zero, add_zero, integral_zero]
  dsimp only [stageGap, g] at hzero
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- Exact `ℝ≥0∞`-valued finite-horizon cost of `finiteOptimalStrategy`. -/
theorem decentralizedFiniteCostENNReal_finiteOptimalStrategy {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)) :
    decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) =
      ENNReal.ofReal
        (finiteOptimalCostReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T) := by
  rw [decentralizedFiniteCostENNReal_eq_ofReal A0 D0 B0 A D E B Q0 Q P H R0 R hn hp T hw
      (isMeasurableDecentralized_finiteOptimalStrategy A0 D0 B0 A D E B Q0 Q P H R0 R T)
      (centralizedFiniteCostENNReal_finiteOptimalStrategy_ne_top hn A0 D0 B0 A D E B Q0 Q P H R0 R
        hp T hw),
    decentralizedFiniteCost_finiteOptimalStrategy hn A0 D0 B0 A D E B Q0 Q P H R0 R hp T hw]

/-- Optimality of `finiteOptimalStrategy` over all finite-cost measurable centralized strategies
(in `ℝ`). -/
theorem finiteOptimalStrategy_le_centralized_real {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (hfin : centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w T g ≠ ⊤) :
    decentralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) ≤
      centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g := by
  obtain ⟨hQbar, hRbar, hQbr, hRbr⟩ := stageWeights_riccatiPos hw
  rw [decentralizedFiniteCost_finiteOptimalStrategy hn A0 D0 B0 A D E B Q0 Q P H R0 R hp T hw,
    centralizedFiniteCost_eq_completion_of_squares hn A0 D0 B0 A D E B Q0 Q P H R0 R hp T hw
      hg hfin]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun t ht ↦ ?_)
  have htT := Finset.mem_range.mp ht
  exact integral_nonneg fun ω ↦ stageGap_nonneg (B0 t) (B t) _ _ (hRbar t htT) (hRbr t htT)
    (posSemidef_barRiccati A0 D0 E A D B0 B T hQbar hRbar (t + 1))
    (posSemidef_breveRiccati A B T hQbr hRbr (t + 1)) _ _ _ _

/-- Optimality of `finiteOptimalStrategy` over all measurable centralized strategies (in `ℝ≥0∞`).
-/
theorem finiteOptimalStrategy_le_centralized {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) :
    decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) ≤
      centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g := by
  by_cases hfin : centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w T g = ⊤
  · rw [hfin]; exact le_top
  · rw [decentralizedFiniteCostENNReal_finiteOptimalStrategy hn A0 D0 B0 A D E B Q0 Q P H R0 R
        hp T hw,
      centralizedFiniteCostENNReal_eq_ofReal A0 D0 B0 A D E B Q0 Q P H R0 R hn hp T hw hg hfin,
      ← decentralizedFiniteCost_finiteOptimalStrategy hn A0 D0 B0 A D E B Q0 Q P H R0 R hp T hw]
    exact ENNReal.ofReal_le_ofReal (finiteOptimalStrategy_le_centralized_real hn A0 D0 B0 A D E B
      Q0 Q P H R0 R hp T hw hg hfin)

/-- Optimality of `finiteOptimalStrategy` over all measurable decentralized strategies (in `ℝ≥0∞`).
-/
theorem finiteOptimalStrategy_le_decentralized {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g) :
    decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) ≤
      decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g :=
  finiteOptimalStrategy_le_centralized hn A0 D0 B0 A D E B Q0 Q P H R0 R hp T hw hg.toCentralized

/-- Optimality of `finiteOptimalStrategy` over all finite-cost measurable decentralized strategies
(in `ℝ`). -/
theorem finiteOptimalStrategy_le_decentralized_real {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g)
    (hfin : decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w T g ≠ ⊤) :
    decentralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) ≤
      decentralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g :=
  finiteOptimalStrategy_le_centralized_real hn A0 D0 B0 A D E B Q0 Q P H R0 R hp T hw
    hg.toCentralized hfin

section PrivateUniqHelpers
private lemma state_ae_eq_of_action_ae_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] {μ : Measure Ω}
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ)
    (g₁ g₂ : CentralizedStrategy n dx du) (T : ℕ)
    (hact : ∀ t < T,
      (fun ω ↦ centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₁ t) =ᵐ[μ]
        (fun ω ↦ centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₂ t) ∧
      ∀ i,
        (fun ω ↦ centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₁ t i) =ᵐ[μ]
          (fun ω ↦ centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₂ t i)) :
    ∀ t ≤ T,
      (fun ω ↦ centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₁ t) =ᵐ[μ]
        (fun ω ↦ centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₂ t) ∧
      ∀ i,
        (fun ω ↦ centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₁ t i) =ᵐ[μ]
          (fun ω ↦ centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₂ t i) := by
  intro t ht
  induction t with
  | zero => exact ⟨ae_of_all _ fun _ ↦ rfl, fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hx0, hx⟩ := ih (Nat.le_of_lt htT)
    obtain ⟨hu0, hu⟩ := hact t htT
    refine ⟨?_, fun i ↦ ?_⟩
    · filter_upwards [hx0, ae_all_iff.mpr hx, hu0] with ω hωx0 hωx hωu0
      have hωxf : centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₁ t =
          centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₂ t := funext hωx
      simp only [centralizedLeaderState_succ, leaderStep_def, hωx0, hωxf, hωu0]
    · filter_upwards [hx0, ae_all_iff.mpr hx, ae_all_iff.mpr hu] with ω hωx0 hωx hωu
      have hωxf : centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₁ t =
          centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₂ t := funext hωx
      have hωuf : centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₁ t =
          centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₂ t := funext hωu
      simp only [centralizedFollowerState_succ, followerStep_def, hωx0, hωxf, hωuf]

private lemma stageGap_eq_zero_implies_feedback {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    [DecidableEq du] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ)
    (hRbar : (augmentedR (R0 t) (R t)).PosDef) (hRbr : (R t).PosDef)
    (hMbar : (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)).PosSemidef)
    (hMbr : (breveRiccati A B Q P H R T (t + 1)).PosSemidef)
    {x0 : dx → ℝ} {x : Fin n → dx → ℝ} {u0 : du → ℝ} {u : Fin n → du → ℝ}
    (hgap : stageGap (B0 t) (B t) (R0 t) (R t)
      (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) (breveRiccati A B Q P H R T (t + 1))
      (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t) (breveGain A B Q P H R T t) x0 x u0 u = 0) :
    let gopt := finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T
    u0 = gopt.leader t x0 (meanField x) ∧ ∀ i, u i = gopt.follower t i (x i) (meanField x) x0 := by
  intro gopt
  have hSbar_pd := Matrix.posDef_lqrControlHessian (augmentedB (B0 t) (B t)) hRbar hMbar
  have hSbr_pd := Matrix.posDef_lqrControlHessian (B t) hRbr hMbr
  have hSbar := hSbar_pd.posSemidef
  have hSbr := hSbr_pd.posSemidef
  dsimp only [stageGap] at hgap
  have h1nn : 0 ≤ (Sum.elim u0 (meanField u) -
        barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ Sum.elim x0 (meanField x)) ⬝ᵥ
      (Matrix.lqrControlHessian (augmentedB (B0 t) (B t)) (augmentedR (R0 t) (R t))
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) *ᵥ
        (Sum.elim u0 (meanField u) -
          barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ Sum.elim x0 (meanField x))) :=
    posSemidef_quad_nonneg hSbar _
  have h2nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (devField u i - breveGain A B Q P H R T t *ᵥ
      devField x i) ⬝ᵥ (Matrix.lqrControlHessian (B t) (R t)
        (breveRiccati A B Q P H R T (t + 1)) *ᵥ
        (devField u i - breveGain A B Q P H R T t *ᵥ devField x i)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ posSemidef_quad_nonneg hSbr _)
  have h1eq : (Sum.elim u0 (meanField u) -
        barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ Sum.elim x0 (meanField x)) ⬝ᵥ
      (Matrix.lqrControlHessian (augmentedB (B0 t) (B t)) (augmentedR (R0 t) (R t))
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) *ᵥ
        (Sum.elim u0 (meanField u) -
          barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ Sum.elim x0 (meanField x))) = 0 := by
    linarith
  have h2eq : (n : ℝ)⁻¹ * ∑ i : Fin n, (devField u i - breveGain A B Q P H R T t *ᵥ
        devField x i) ⬝ᵥ (Matrix.lqrControlHessian (B t) (R t)
          (breveRiccati A B Q P H R T (t + 1)) *ᵥ
          (devField u i - breveGain A B Q P H R T t *ᵥ devField x i)) = 0 := by
    linarith
  have hbar_zero : Sum.elim u0 (meanField u) =
      barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ Sum.elim x0 (meanField x) :=
    sub_eq_zero.mp ((posDef_quad_eq_zero_iff hSbar_pd _).mp h1eq)
  have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := by positivity
  have hsum_zero := (mul_eq_zero.mp h2eq).resolve_left hinv_ne
  have hdev_zero : ∀ i, devField u i = breveGain A B Q P H R T t *ᵥ devField x i := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      posSemidef_quad_nonneg hSbr _).mp hsum_zero i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((posDef_quad_eq_zero_iff hSbr_pd _).mp hi)
  have hmul : barGain A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ Sum.elim x0 (meanField x) =
      Sum.elim (barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
          barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ meanField x)
        (barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
          barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ meanField x) := by
    rw [barGain_eq_fromBlocks, Matrix.fromBlocks_mulVec]; rfl
  rw [hmul] at hbar_zero
  have hl : u0 = gopt.leader t x0 (meanField x) := by
    dsimp only [gopt]; rw [finiteOptimalStrategy_leader_apply]
    ext k; exact congrFun hbar_zero (Sum.inl k)
  have hm : meanField u = barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
      barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ meanField x := by
    ext k; exact congrFun hbar_zero (Sum.inr k)
  refine ⟨hl, fun i ↦ ?_⟩
  have hi_rec := (devField_add_meanField u i).symm
  rw [hdev_zero i, hm, devField_def, mulVec_sub] at hi_rec
  dsimp only [gopt]; simp only [finiteOptimalStrategy_follower_apply, sub_mulVec]
  ext k; have hk := congrFun hi_rec k; dsimp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; linarith
end PrivateUniqHelpers

/-- **Almost-everywhere uniqueness along trajectories over centralized strategies**: a measurable
centralized strategy `g` achieves the optimal finite-horizon cost if and only if its leader and
follower closed-loop control actions agree `=ᵐ[μ]` with those of `finiteOptimalStrategy` at every
stage `t < T`. -/
theorem centralizedFiniteCostENNReal_eq_optimal_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) :
    centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
        decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
          (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) ↔
      ∀ t < T,
        (fun ω ↦ centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
          (fun ω ↦ decentralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
            (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) t) ∧
        ∀ i,
          (fun ω ↦ centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
            (fun ω ↦ decentralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
              (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) t i) := by
  let gopt := finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T
  let x0s := clX0 A0 D0 B0 A D E B x0_init x_init w0 w g
  let xs := clXF A0 D0 B0 A D E B x0_init x_init w0 w g
  let u0s := clU0 A0 D0 B0 A D E B x0_init x_init w0 w g
  let us := clUF A0 D0 B0 A D E B x0_init x_init w0 w g
  constructor
  · intro heq
    have hfin_opt := centralizedFiniteCostENNReal_finiteOptimalStrategy_ne_top hn A0 D0 B0 A D E B
      Q0 Q P H R0 R hp T hw
    have hfin : centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w T g ≠ ⊤ := by rw [heq]; exact hfin_opt
    have hreal_eq : centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w T g =
        finiteOptimalCostReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T := by
      rw [centralizedFiniteCostENNReal_eq_ofReal A0 D0 B0 A D E B Q0 Q P H R0 R hn hp T hw hg hfin,
        decentralizedFiniteCostENNReal_finiteOptimalStrategy hn A0 D0 B0 A D E B Q0 Q P H R0 R
          hp T hw] at heq
      have hnn1 : 0 ≤ centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R
          x0_init x_init w0 w T g := by
        rw [centralizedFiniteCost_def]
        exact integral_nonneg fun ω ↦ Finset.sum_nonneg fun t ht ↦
          stageCost_nonneg hn (hw t (Finset.mem_range.mp ht)) _ _ _ _
      exact (ENNReal.ofReal_eq_ofReal_iff hnn1 (finiteOptimalCostReal_nonneg μ A0 D0 B0 A D E B
        Q0 Q P H R0 R x0_init x_init w0 w T hw)).mp heq
    have hdec := centralizedFiniteCost_eq_completion_of_squares hn A0 D0 B0 A D E B Q0 Q P H R0 R
      hp T hw hg hfin
    rw [hreal_eq] at hdec
    have hsum_zero : ∑ t ∈ Finset.range T, ∫ ω, stageGap (B0 t) (B t) (R0 t) (R t)
        (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) (breveRiccati A B Q P H R T (t + 1))
        (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t) (breveGain A B Q P H R T t)
        (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ = 0 := by
      dsimp only [x0s, xs, u0s, us, clX0, clXF, clU0, clUF]
      exact add_eq_left.mp hdec.symm
    have hu := (centralizedFiniteCostENNReal_ne_top_iff A0 D0 B0 A D E B Q0 Q P H R0 R
      hn hp T hw hg).mp hfin
    have hx := memLp_centralizedStates_of_memLp_actions A0 D0 B0 A D E B hp g T hu
    obtain ⟨hQbar, hRbar, hQbr, hRbr⟩ := stageWeights_riccatiPos hw
    have hgap_ae : ∀ t < T, ∀ᵐ ω ∂μ,
        u0s t ω = gopt.leader t (x0s t ω) (meanField (xs t ω)) ∧
          ∀ i, us t ω i = gopt.follower t i (xs t ω i) (meanField (xs t ω)) (x0s t ω) := by
      intro t htT
      have hterm_nn : ∀ s ∈ Finset.range T, 0 ≤ ∫ ω, stageGap (B0 s) (B s) (R0 s) (R s)
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (s + 1))
          (breveRiccati A B Q P H R T (s + 1))
          (barGain A0 D0 E A D B0 B Q0 Q P R0 R T s) (breveGain A B Q P H R T s)
          (x0s s ω) (xs s ω) (u0s s ω) (us s ω) ∂μ := fun s hs ↦ by
        have hsT := Finset.mem_range.mp hs
        exact integral_nonneg fun ω ↦ stageGap_nonneg (B0 s) (B s) _ _ (hRbar s hsT) (hRbr s hsT)
          (posSemidef_barRiccati A0 D0 E A D B0 B T hQbar hRbar (s + 1))
          (posSemidef_breveRiccati A B T hQbr hRbr (s + 1)) _ _ _ _
      have hint_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero t
        (Finset.mem_range.mpr htT)
      obtain ⟨hx0t, hxt⟩ := hx t (Nat.le_of_lt htT)
      obtain ⟨hu0t, hut⟩ := hu t htT
      have hgap_int := integrable_stageGap (B0 t) (B t) (R0 t) (R t)
        (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) (breveRiccati A B Q P H R T (t + 1))
        (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t) (breveGain A B Q P H R T t)
        hx0t hxt hu0t hut
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ stageGap_nonneg (B0 t) (B t) _ _
        (hRbar t htT) (hRbr t htT)
        (posSemidef_barRiccati A0 D0 E A D B0 B T hQbar hRbar (t + 1))
        (posSemidef_breveRiccati A B T hQbr hRbr (t + 1)) _ _ _ _) hgap_int).mp hint_zero
      filter_upwards [hae0] with ω hω
      exact stageGap_eq_zero_implies_feedback hn A0 D0 B0 A D E B Q0 Q P H R0 R T t
        (hRbar t htT) (hRbr t htT)
        (posSemidef_barRiccati A0 D0 E A D B0 B T hQbar hRbar (t + 1))
        (posSemidef_breveRiccati A B T hQbr hRbr (t + 1)) hω
    suffices hfull : ∀ t ≤ T,
        ((fun ω ↦ x0s t ω) =ᵐ[μ] (fun ω ↦ decentralizedLeaderState A0 D0 B0 A D E B (x0_init ω)
            (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t) ∧
          ∀ i, (fun ω ↦ xs t ω i) =ᵐ[μ] (fun ω ↦ decentralizedFollowerState A0 D0 B0 A D E B
            (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t i)) ∧
        (t < T →
          (fun ω ↦ u0s t ω) =ᵐ[μ] (fun ω ↦ decentralizedLeaderAction A0 D0 B0 A D E B (x0_init ω)
              (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t) ∧
          ∀ i, (fun ω ↦ us t ω i) =ᵐ[μ] (fun ω ↦ decentralizedFollowerAction A0 D0 B0 A D E B
              (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t i))
        from fun t ht ↦ (hfull t (Nat.le_of_lt ht)).2 ht
    have hstep_act : ∀ t < T,
        (fun ω ↦ x0s t ω) =ᵐ[μ] (fun ω ↦ decentralizedLeaderState A0 D0 B0 A D E B (x0_init ω)
            (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t) →
        (∀ i, (fun ω ↦ xs t ω i) =ᵐ[μ] (fun ω ↦ decentralizedFollowerState A0 D0 B0 A D E B
            (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t i)) →
        (fun ω ↦ u0s t ω) =ᵐ[μ] (fun ω ↦ decentralizedLeaderAction A0 D0 B0 A D E B (x0_init ω)
            (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t) ∧
        ∀ i, (fun ω ↦ us t ω i) =ᵐ[μ] (fun ω ↦ decentralizedFollowerAction A0 D0 B0 A D E B
            (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t i) := by
      intro t htT hx0t hxt
      have hgap := hgap_ae t htT
      have hxt_all := ae_all_iff.mpr hxt
      refine ⟨?_, fun i ↦ ?_⟩
      · filter_upwards [hgap, hx0t, hxt_all] with ω hω hωx0 hωx
        rw [hω.1, decentralizedLeaderAction_eq]
        have hωxf : xs t ω = decentralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
            (fun j ↦ x_init j ω) (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt t := funext hωx
        rw [hωx0, hωxf]
      · filter_upwards [hgap, hx0t, hxt_all] with ω hω hωx0 hωx
        rw [hω.2 i, decentralizedFollowerAction_eq]
        have hωxf : xs t ω = decentralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
            (fun j ↦ x_init j ω) (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt t := funext hωx
        rw [hωx i, hωx0, hωxf]
    intro t ht
    induction t with
    | zero =>
      have hx0 : (fun ω ↦ x0s 0 ω) =ᵐ[μ] (fun ω ↦ decentralizedLeaderState A0 D0 B0 A D E B
          (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt 0) :=
        ae_of_all _ fun _ ↦ by
          dsimp only [x0s, clX0]
          rw [decentralizedLeaderState_def, centralizedLeaderState_zero,
            centralizedLeaderState_zero]
      have hx : ∀ i, (fun ω ↦ xs 0 ω i) =ᵐ[μ] (fun ω ↦ decentralizedFollowerState A0 D0 B0 A D E B
          (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt 0 i) :=
        fun _ ↦ ae_of_all _ fun _ ↦ by
          dsimp only [xs, clXF]
          rw [decentralizedFollowerState_def, centralizedFollowerState_zero,
            centralizedFollowerState_zero]
      exact ⟨⟨hx0, hx⟩, fun ht0 ↦ hstep_act 0 ht0 hx0 hx⟩
    | succ t ih =>
      have htT : t < T := Nat.lt_of_succ_le ht
      obtain ⟨⟨hx0t, hxt⟩, hact_t⟩ := ih (Nat.le_of_lt htT)
      obtain ⟨hu0t, hut⟩ := hact_t htT
      have hx0 : (fun ω ↦ x0s (t + 1) ω) =ᵐ[μ]
          (fun ω ↦ decentralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt (t + 1)) := by
        filter_upwards [hx0t, ae_all_iff.mpr hxt, hu0t] with ω hωx0 hωx hωu0
        have hωxf : xs t ω = decentralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
            (fun j ↦ x_init j ω) (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt t := funext hωx
        dsimp only [x0s, xs, u0s, clX0, clXF, clU0] at hωx0 hωxf hωu0 ⊢
        simp only [decentralizedLeaderState_def, decentralizedFollowerState_def,
          decentralizedLeaderAction_def] at hωx0 hωxf hωu0 ⊢
        simp only [centralizedLeaderState_succ, leaderStep_def, hωx0, hωxf, hωu0]
      have hx : ∀ i, (fun ω ↦ xs (t + 1) ω i) =ᵐ[μ]
          (fun ω ↦ decentralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt (t + 1) i) := fun i ↦ by
        filter_upwards [hx0t, ae_all_iff.mpr hxt, ae_all_iff.mpr hut] with ω hωx0 hωx hωu
        have hωxf : xs t ω = decentralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
            (fun j ↦ x_init j ω) (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt t := funext hωx
        have hωuf : centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
            (fun j ↦ x_init j ω) (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g t =
            centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
              (fun j ↦ x_init j ω) (fun s ↦ w0 s ω) (fun s j ↦ w s j ω)
              gopt.toCentralized t := by
          dsimp only [us, clUF] at hωu
          funext j; rw [hωu j, decentralizedFollowerAction_def]
        dsimp only [x0s, xs, clX0, clXF] at hωx0 hωxf ⊢
        simp only [decentralizedFollowerState_def, decentralizedLeaderState_def] at hωx0 hωxf ⊢
        simp only [centralizedFollowerState_succ, followerStep_def, hωx0, hωxf, hωuf]
      exact ⟨⟨hx0, hx⟩, fun ht1 ↦ hstep_act (t + 1) ht1 hx0 hx⟩
  · intro hact
    have hst := state_ae_eq_of_action_ae_eq A0 D0 B0 A D E B x0_init x_init w0 w
      g gopt.toCentralized T hact
    have hstage_ae : ∀ t ∈ Finset.range T,
        (fun ω ↦ ENNReal.ofReal (stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
          (x0s t ω) (xs t ω) (u0s t ω) (us t ω))) =ᵐ[μ]
        (fun ω ↦ ENNReal.ofReal (stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
          (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t))) := fun t ht ↦ by
      have htT := Finset.mem_range.mp ht
      obtain ⟨hx0, hx⟩ := hst t (Nat.le_of_lt htT)
      obtain ⟨hu0, hu⟩ := hact t htT
      filter_upwards [hx0, ae_all_iff.mpr hx, hu0, ae_all_iff.mpr hu] with ω hωx0 hωx hωu0 hωu
      have hωxf : centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
          (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t =
          centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
            (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t :=
        funext hωx
      have hωuf : centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
          (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t =
          centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
            (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t := by
        funext i; rw [hωu i, decentralizedFollowerAction_def]
      dsimp only [x0s, xs, u0s, us, clX0, clXF, clU0, clUF]
      rw [hωx0, hωxf, hωu0, hωuf, decentralizedLeaderAction_def]
    rw [decentralizedFiniteCostENNReal_def, centralizedFiniteCostENNReal_def,
      centralizedFiniteCostENNReal_def]
    refine lintegral_congr_ae ?_
    filter_upwards [(ae_ball_iff (Finset.range T).countable_toSet).mpr hstage_ae] with ω hω
    exact Finset.sum_congr rfl hω

/-- **Almost-everywhere uniqueness along trajectories over decentralized strategies**: a measurable
decentralized strategy `g` achieves the optimal finite-horizon cost if and only if its closed-loop
control actions agree `=ᵐ[μ]` with those of `finiteOptimalStrategy` at every stage `t < T`. -/
theorem decentralizedFiniteCostENNReal_eq_optimal_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g) :
    decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
        decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
          (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) ↔
      ∀ t < T,
        (fun ω ↦ decentralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
          (fun ω ↦ decentralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
            (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) t) ∧
        ∀ i,
          (fun ω ↦ decentralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
            (fun ω ↦ decentralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
              (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) t i) :=
  centralizedFiniteCostENNReal_eq_optimal_iff hn A0 D0 B0 A D E B Q0 Q P H R0 R hp T hw
    hg.toCentralized

/-- If a measurable centralized strategy `g` achieves the optimal finite-horizon cost, then its
closed-loop leader and follower states agree `=ᵐ[μ]` with those of `finiteOptimalStrategy` for all
`t ≤ T`. -/
theorem optimal_state_ae_eq_of_cost_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (heq : centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
      decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T)) :
    ∀ t ≤ T,
      (fun ω ↦ centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
        (fun ω ↦ decentralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
          (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) t) ∧
      ∀ i,
        (fun ω ↦ centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
          (fun ω ↦ decentralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
            (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) t i) :=
  state_ae_eq_of_action_ae_eq A0 D0 B0 A D E B x0_init x_init w0 w g
    (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).toCentralized T
    ((centralizedFiniteCostENNReal_eq_optimal_iff hn A0 D0 B0 A D E B Q0 Q P H R0 R hp T hw
      hg).mp heq)

end Papers.arxiv_2012_00239
