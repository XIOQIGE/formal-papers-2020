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

/-!
# Finite-Horizon Riccati Recursions and Optimal Distributed Strategy

Backward time-varying Riccati recursions, decoupled feedback gains, finite-horizon optimal
distributed linear feedback strategy, and explicit optimal cost expression in $\mathbb{R}$ for
linear-quadratic leader-follower multi-agent networks, formalized under standard Lean axioms.
Zero-indexed time `t ∈ Finset.range T` represents stages $1, \dots, T$.

## Main declarations

- Backward Riccati recursions: `breveRiccati`, `barRiccati`, `isSymm_breveRiccati`,
  `posSemidef_breveRiccati`, `isSymm_barRiccati`, `posSemidef_barRiccati`,
  `breveRiccati_eq_paper_formula`, `barRiccati_eq_paper_formula`.
- Optimal gains & decentralized strategy: `breveGain`, `barGain`, `barGain11`, `barGain12`,
  `barGain21`, `barGain22`, `breveGain_last`, `barGain_last`, `finiteOptimalStrategy`,
  `isMeasurableDecentralized_finiteOptimalStrategy`, `memLp_finiteOptimalStrategy`.
- Optimal finite-horizon cost expression: `finiteOptimalCostReal`, `finiteOptimalCostReal_zero`,
  `finiteOptimalCostReal_nonneg`.

## Source correspondence

From `final1.tex` (`arXiv:2012.00239v1`, Section III
`\ref{sec:main}`):
- Riccati equations `\eqref{eq:R1}`–`\eqref{eq:R2}`: `breveRiccati`, `barRiccati`,
  `breveRiccati_eq_paper_formula`, `barRiccati_eq_paper_formula`.
- Optimal distributed strategy `\eqref{optimal_action_leader}` and gains (10): `breveGain`,
  `barGain`, `barGain11`–`barGain22`, `finiteOptimalStrategy`.

## Formalization Notes

None in the finite-horizon Riccati recursions, feedback gains, and optimal cost expression covered
by this module.
-/

@[expose] public section

open Matrix MeasureTheory

namespace Papers.arxiv_2012_00239

section PrivateHelpers
private lemma measurable_mulVec {d₁ d₂ : Type*} [Fintype d₂] (M : Matrix d₁ d₂ ℝ) :
    Measurable (fun v : d₂ → ℝ ↦ M *ᵥ v) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simpa [mulVec, dotProduct] using Finset.measurable_fun_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)

private lemma timeVaryingRiccati_of_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {T t : ℕ} (ht : T ≤ t) :
    @Nat.rec (fun _ ↦ Matrix n n ℝ) (0 : Matrix n n ℝ) (fun k M ↦
      Matrix.riccatiStep (A (T - (k + 1))) (B (T - (k + 1)))
        (Q (T - (k + 1))) (R (T - (k + 1))) M) (T - t) = 0 := by
  rw [Nat.sub_eq_zero_of_le ht]; rfl

private lemma timeVaryingRiccati_of_lt {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {T t : ℕ} (ht : t < T) :
    @Nat.rec (fun _ ↦ Matrix n n ℝ) (0 : Matrix n n ℝ) (fun k M ↦
      Matrix.riccatiStep (A (T - (k + 1))) (B (T - (k + 1)))
        (Q (T - (k + 1))) (R (T - (k + 1))) M) (T - t) =
      Matrix.riccatiStep (A t) (B t) (Q t) (R t)
        (@Nat.rec (fun _ ↦ Matrix n n ℝ) (0 : Matrix n n ℝ) (fun k M ↦
          Matrix.riccatiStep (A (T - (k + 1))) (B (T - (k + 1)))
            (Q (T - (k + 1))) (R (T - (k + 1))) M) (T - (t + 1))) := by
  have hk : T - t = (T - (t + 1)) + 1 := by omega
  have hsub : T - ((T - (t + 1)) + 1) = t := by omega
  conv_lhs => rw [hk]
  dsimp only
  rw [hsub]

private lemma isSymm_timeVaryingRiccati {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (T : ℕ)
    (hQ : ∀ s < T, (Q s).IsSymm) (hR : ∀ s < T, (R s).IsSymm) (t : ℕ) :
    (@Nat.rec (fun _ ↦ Matrix n n ℝ) (0 : Matrix n n ℝ) (fun k M ↦
      Matrix.riccatiStep (A (T - (k + 1))) (B (T - (k + 1)))
        (Q (T - (k + 1))) (R (T - (k + 1))) M) (T - t)).IsSymm := by
  suffices h : ∀ k ≤ T, (@Nat.rec (fun _ ↦ Matrix n n ℝ) (0 : Matrix n n ℝ) (fun j M ↦
      Matrix.riccatiStep (A (T - (j + 1))) (B (T - (j + 1)))
        (Q (T - (j + 1))) (R (T - (j + 1))) M) k).IsSymm from
    h (T - t) (Nat.sub_le T t)
  intro k hk
  induction k with
  | zero => exact Matrix.isSymm_zero
  | succ k ih =>
    have hs : T - (k + 1) < T := by omega
    exact Matrix.isSymm_riccatiStep (A (T - (k + 1))) (B (T - (k + 1)))
      (hQ _ hs) (hR _ hs) (ih (Nat.le_of_succ_le hk))

private lemma posSemidef_timeVaryingRiccati {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} (T : ℕ)
    (hQ : ∀ s < T, (Q s).PosSemidef) (hR : ∀ s < T, (R s).PosDef) (t : ℕ) :
    (@Nat.rec (fun _ ↦ Matrix n n ℝ) (0 : Matrix n n ℝ) (fun k M ↦
      Matrix.riccatiStep (A (T - (k + 1))) (B (T - (k + 1)))
        (Q (T - (k + 1))) (R (T - (k + 1))) M) (T - t)).PosSemidef := by
  suffices h : ∀ k ≤ T, (@Nat.rec (fun _ ↦ Matrix n n ℝ) (0 : Matrix n n ℝ) (fun j M ↦
      Matrix.riccatiStep (A (T - (j + 1))) (B (T - (j + 1)))
        (Q (T - (j + 1))) (R (T - (j + 1))) M) k).PosSemidef from
    h (T - t) (Nat.sub_le T t)
  intro k hk
  induction k with
  | zero => exact Matrix.PosSemidef.zero
  | succ k ih =>
    have hs : T - (k + 1) < T := by omega
    exact Matrix.posSemidef_riccatiStep (A (T - (k + 1))) (B (T - (k + 1)))
      (hQ _ hs) (hR _ hs) (ih (Nat.le_of_succ_le hk))
end PrivateHelpers

/-! ### 1. Time-varying backward Riccati recursions -/

section BackwardRiccati
variable {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]

/-- Backward time-varying **deviation Riccati recursion** $\breve M_t$, equal to `0` for
`t ≥ T` and satisfying $\breve M_t = \mathcal{T}_{A_t, B_t, Q_t + P_t + H_t, R_t}(\breve M_{t+1})$
for `t < T`. -/
noncomputable def breveRiccati (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q P H : ℕ → Matrix dx dx ℝ) (R : ℕ → Matrix du du ℝ) (T t : ℕ) : Matrix dx dx ℝ :=
  @Nat.rec (fun _ ↦ Matrix dx dx ℝ) (0 : Matrix dx dx ℝ) (fun k M ↦
    Matrix.riccatiStep (A (T - (k + 1))) (B (T - (k + 1)))
      (Q (T - (k + 1)) + P (T - (k + 1)) + H (T - (k + 1))) (R (T - (k + 1))) M) (T - t)

/-- Definitional recursion formula for `breveRiccati`. -/
theorem breveRiccati_def (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q P H : ℕ → Matrix dx dx ℝ) (R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    breveRiccati A B Q P H R T t =
      @Nat.rec (fun _ ↦ Matrix dx dx ℝ) (0 : Matrix dx dx ℝ) (fun k M ↦
        Matrix.riccatiStep (A (T - (k + 1))) (B (T - (k + 1)))
          (Q (T - (k + 1)) + P (T - (k + 1)) + H (T - (k + 1))) (R (T - (k + 1))) M) (T - t) :=
  rfl

/-- Terminal boundary condition `breveRiccati ... T t = 0` for `T ≤ t`. -/
theorem breveRiccati_of_le (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q P H : ℕ → Matrix dx dx ℝ) (R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : T ≤ t) :
    breveRiccati A B Q P H R T t = 0 :=
  timeVaryingRiccati_of_le A B (fun s ↦ Q s + P s + H s) R ht

/-- Terminal boundary condition `breveRiccati ... T T = 0`. -/
@[simp, grind =] lemma breveRiccati_self (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q P H : ℕ → Matrix dx dx ℝ) (R : ℕ → Matrix du du ℝ) (T : ℕ) :
    breveRiccati A B Q P H R T T = 0 :=
  breveRiccati_of_le A B Q P H R le_rfl

/-- One-step backward Riccati recursion for `breveRiccati` at `t < T`. -/
theorem breveRiccati_of_lt (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q P H : ℕ → Matrix dx dx ℝ) (R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : t < T) :
    breveRiccati A B Q P H R T t =
      Matrix.riccatiStep (A t) (B t) (Q t + P t + H t) (R t)
        (breveRiccati A B Q P H R T (t + 1)) :=
  timeVaryingRiccati_of_lt A B (fun s ↦ Q s + P s + H s) R ht

/-- Symmetry of `breveRiccati` for symmetric stage weights. -/
theorem isSymm_breveRiccati (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    {Q P H : ℕ → Matrix dx dx ℝ} {R : ℕ → Matrix du du ℝ} (T : ℕ)
    (hQ : ∀ s < T, (Q s + P s + H s).IsSymm) (hR : ∀ s < T, (R s).IsSymm) (t : ℕ) :
    (breveRiccati A B Q P H R T t).IsSymm :=
  isSymm_timeVaryingRiccati A B T hQ hR t

/-- Positive semidefiniteness of `breveRiccati` under positive stage weights. -/
theorem posSemidef_breveRiccati (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    {Q P H : ℕ → Matrix dx dx ℝ} {R : ℕ → Matrix du du ℝ} (T : ℕ)
    (hQ : ∀ s < T, (Q s + P s + H s).PosSemidef) (hR : ∀ s < T, (R s).PosDef) (t : ℕ) :
    (breveRiccati A B Q P H R T t).PosSemidef :=
  posSemidef_timeVaryingRiccati A B T hQ hR t

/-- Explicit backward Riccati formula for `breveRiccati` at `t < T`. -/
theorem breveRiccati_eq_paper_formula (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q P H : ℕ → Matrix dx dx ℝ) (R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : t < T) :
    breveRiccati A B Q P H R T t =
      -((A t)ᵀ * breveRiccati A B Q P H R T (t + 1) * B t *
          ((B t)ᵀ * breveRiccati A B Q P H R T (t + 1) * B t + R t)⁻¹ *
          ((B t)ᵀ * breveRiccati A B Q P H R T (t + 1) * A t)) +
        (A t)ᵀ * breveRiccati A B Q P H R T (t + 1) * A t + Q t + P t + H t := by
  rw [breveRiccati_of_lt A B Q P H R ht, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def,
    add_comm (R t)]
  abel

/-- Backward time-varying **augmented leader/mean-field Riccati recursion** $\bar M_t$, equal to
`0` for `t ≥ T` and satisfying
$\bar M_t = \mathcal{T}_{\bar A_t, \bar B_t, \bar Q_t, \bar R_t}(\bar M_{t+1})$ for `t < T`.
Note that `barRiccati` is independent of the consensus weight `H`. -/
noncomputable def barRiccati (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ :=
  @Nat.rec (fun _ ↦ Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) (0 : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ)
    (fun k M ↦
      Matrix.riccatiStep (augmentedA (A0 (T - (k + 1))) (D0 (T - (k + 1))) (E (T - (k + 1)))
          (A (T - (k + 1))) (D (T - (k + 1))))
        (augmentedB (B0 (T - (k + 1))) (B (T - (k + 1))))
        (augmentedQ (Q0 (T - (k + 1))) (Q (T - (k + 1))) (P (T - (k + 1))))
        (augmentedR (R0 (T - (k + 1))) (R (T - (k + 1)))) M) (T - t)

/-- Definitional recursion formula for `barRiccati`. -/
theorem barRiccati_def (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t =
      @Nat.rec (fun _ ↦ Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) (0 : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ)
        (fun k M ↦
          Matrix.riccatiStep (augmentedA (A0 (T - (k + 1))) (D0 (T - (k + 1))) (E (T - (k + 1)))
              (A (T - (k + 1))) (D (T - (k + 1))))
            (augmentedB (B0 (T - (k + 1))) (B (T - (k + 1))))
            (augmentedQ (Q0 (T - (k + 1))) (Q (T - (k + 1))) (P (T - (k + 1))))
            (augmentedR (R0 (T - (k + 1))) (R (T - (k + 1)))) M) (T - t) := rfl

/-- Terminal boundary condition `barRiccati ... T t = 0` for `T ≤ t`. -/
theorem barRiccati_of_le (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : T ≤ t) :
    barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t = 0 :=
  timeVaryingRiccati_of_le
    (fun s ↦ augmentedA (A0 s) (D0 s) (E s) (A s) (D s))
    (fun s ↦ augmentedB (B0 s) (B s))
    (fun s ↦ augmentedQ (Q0 s) (Q s) (P s))
    (fun s ↦ augmentedR (R0 s) (R s)) ht

/-- Terminal boundary condition `barRiccati ... T T = 0`. -/
@[simp, grind =] lemma barRiccati_self (A0 D0 E A D : ℕ → Matrix dx dx ℝ)
    (B0 B : ℕ → Matrix dx du ℝ) (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    (T : ℕ) : barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T T = 0 :=
  barRiccati_of_le A0 D0 E A D B0 B Q0 Q P R0 R le_rfl

/-- One-step backward Riccati recursion for `barRiccati` at `t < T`. -/
theorem barRiccati_of_lt (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : t < T) :
    barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t =
      Matrix.riccatiStep (augmentedA (A0 t) (D0 t) (E t) (A t) (D t))
        (augmentedB (B0 t) (B t)) (augmentedQ (Q0 t) (Q t) (P t)) (augmentedR (R0 t) (R t))
        (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) :=
  timeVaryingRiccati_of_lt
    (fun s ↦ augmentedA (A0 s) (D0 s) (E s) (A s) (D s))
    (fun s ↦ augmentedB (B0 s) (B s))
    (fun s ↦ augmentedQ (Q0 s) (Q s) (P s))
    (fun s ↦ augmentedR (R0 s) (R s)) ht

/-- Symmetry of `barRiccati` for symmetric augmented stage weights. -/
theorem isSymm_barRiccati (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    {Q0 Q P : ℕ → Matrix dx dx ℝ} {R0 R : ℕ → Matrix du du ℝ} (T : ℕ)
    (hQ : ∀ s < T, (augmentedQ (Q0 s) (Q s) (P s)).IsSymm)
    (hR : ∀ s < T, (augmentedR (R0 s) (R s)).IsSymm) (t : ℕ) :
    (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t).IsSymm :=
  isSymm_timeVaryingRiccati
    (fun s ↦ augmentedA (A0 s) (D0 s) (E s) (A s) (D s))
    (fun s ↦ augmentedB (B0 s) (B s)) T hQ hR t

/-- Positive semidefiniteness of `barRiccati` under positive augmented stage weights. -/
theorem posSemidef_barRiccati (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    {Q0 Q P : ℕ → Matrix dx dx ℝ} {R0 R : ℕ → Matrix du du ℝ} (T : ℕ)
    (hQ : ∀ s < T, (augmentedQ (Q0 s) (Q s) (P s)).PosSemidef)
    (hR : ∀ s < T, (augmentedR (R0 s) (R s)).PosDef) (t : ℕ) :
    (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t).PosSemidef :=
  posSemidef_timeVaryingRiccati
    (fun s ↦ augmentedA (A0 s) (D0 s) (E s) (A s) (D s))
    (fun s ↦ augmentedB (B0 s) (B s)) T hQ hR t

/-- Explicit backward Riccati formula for `barRiccati` at `t < T`. -/
theorem barRiccati_eq_paper_formula (A0 D0 E A D : ℕ → Matrix dx dx ℝ)
    (B0 B : ℕ → Matrix dx du ℝ) (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {T t : ℕ} (ht : t < T) :
    barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t =
      -((augmentedA (A0 t) (D0 t) (E t) (A t) (D t))ᵀ *
          barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) * augmentedB (B0 t) (B t) *
          ((augmentedB (B0 t) (B t))ᵀ * barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *
            augmentedB (B0 t) (B t) + augmentedR (R0 t) (R t))⁻¹ *
          ((augmentedB (B0 t) (B t))ᵀ * barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *
            augmentedA (A0 t) (D0 t) (E t) (A t) (D t))) +
        (augmentedA (A0 t) (D0 t) (E t) (A t) (D t))ᵀ *
          barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *
          augmentedA (A0 t) (D0 t) (E t) (A t) (D t) +
        augmentedQ (Q0 t) (Q t) (P t) := by
  rw [barRiccati_of_lt A0 D0 E A D B0 B Q0 Q P R0 R ht, Matrix.riccatiStep_def,
    Matrix.lqrControlHessian_def, add_comm (augmentedR (R0 t) (R t))]
  abel
end BackwardRiccati

/-! ### 2. Optimal feedback gains and decentralized strategy -/

section OptimalGainsAndStrategy
variable {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]

/-- Optimal deviation feedback gain $\breve L_t = -(B_t^\top \breve M_{t+1} B_t + R_t)^{-1}
B_t^\top \breve M_{t+1} A_t$. -/
noncomputable def breveGain (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q P H : ℕ → Matrix dx dx ℝ) (R : ℕ → Matrix du du ℝ) (T t : ℕ) : Matrix du dx ℝ :=
  -Matrix.lqrGain (A t) (B t) (R t) (breveRiccati A B Q P H R T (t + 1))

/-- Definitional formula for `breveGain`. -/
theorem breveGain_def (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q P H : ℕ → Matrix dx dx ℝ) (R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    breveGain A B Q P H R T t =
      -Matrix.lqrGain (A t) (B t) (R t) (breveRiccati A B Q P H R T (t + 1)) := rfl

/-- Explicit inverse-Hessian formula for `breveGain`. -/
theorem breveGain_eq_paper_formula (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q P H : ℕ → Matrix dx dx ℝ) (R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    breveGain A B Q P H R T t =
      -(((B t)ᵀ * breveRiccati A B Q P H R T (t + 1) * B t + R t)⁻¹ *
        ((B t)ᵀ * breveRiccati A B Q P H R T (t + 1) * A t)) := by
  rw [breveGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def, add_comm (R t)]

/-- Vanishing of `breveGain` at the final stage `T ≤ t + 1`. -/
theorem breveGain_last (A : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q P H : ℕ → Matrix dx dx ℝ) (R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : T ≤ t + 1) :
    breveGain A B Q P H R T t = 0 := by
  rw [breveGain_def, breveRiccati_of_le A B Q P H R ht, Matrix.lqrGain_def,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, neg_zero]

/-- Optimal augmented feedback gain $\bar L_t = -(\bar B_t^\top \bar M_{t+1} \bar B_t +
\bar R_t)^{-1} \bar B_t^\top \bar M_{t+1} \bar A_t$, independent of `H`. -/
noncomputable def barGain (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    Matrix (du ⊕ du) (dx ⊕ dx) ℝ :=
  -Matrix.lqrGain (augmentedA (A0 t) (D0 t) (E t) (A t) (D t)) (augmentedB (B0 t) (B t))
    (augmentedR (R0 t) (R t)) (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1))

/-- Definitional formula for `barGain`. -/
theorem barGain_def (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    barGain A0 D0 E A D B0 B Q0 Q P R0 R T t =
      -Matrix.lqrGain (augmentedA (A0 t) (D0 t) (E t) (A t) (D t)) (augmentedB (B0 t) (B t))
        (augmentedR (R0 t) (R t)) (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1)) := rfl

/-- Explicit inverse-Hessian formula for `barGain`. -/
theorem barGain_eq_paper_formula (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    barGain A0 D0 E A D B0 B Q0 Q P R0 R T t =
      -(((augmentedB (B0 t) (B t))ᵀ * barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *
          augmentedB (B0 t) (B t) + augmentedR (R0 t) (R t))⁻¹ *
        ((augmentedB (B0 t) (B t))ᵀ * barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *
          augmentedA (A0 t) (D0 t) (E t) (A t) (D t))) := by
  rw [barGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def,
    add_comm (augmentedR (R0 t) (R t))]

/-- Vanishing of `barGain` at the final stage `T ≤ t + 1`. -/
theorem barGain_last (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : T ≤ t + 1) :
    barGain A0 D0 E A D B0 B Q0 Q P R0 R T t = 0 := by
  rw [barGain_def, barRiccati_of_le A0 D0 E A D B0 B Q0 Q P R0 R ht, Matrix.lqrGain_def,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, neg_zero]

/-- Top-left block $\bar L^{1,1}_t$ of `barGain`. -/
noncomputable def barGain11 (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) : Matrix du dx ℝ :=
  (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t).toBlocks₁₁

/-- Top-right block $\bar L^{1,2}_t$ of `barGain`. -/
noncomputable def barGain12 (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) : Matrix du dx ℝ :=
  (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t).toBlocks₁₂

/-- Bottom-left block $\bar L^{2,1}_t$ of `barGain`. -/
noncomputable def barGain21 (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) : Matrix du dx ℝ :=
  (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t).toBlocks₂₁

/-- Bottom-right block $\bar L^{2,2}_t$ of `barGain`. -/
noncomputable def barGain22 (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) : Matrix du dx ℝ :=
  (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t).toBlocks₂₂

/-- Definitional block extraction for `barGain11`. -/
theorem barGain11_def (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t =
      (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t).toBlocks₁₁ := rfl

/-- Definitional block extraction for `barGain12`. -/
theorem barGain12_def (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t =
      (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t).toBlocks₁₂ := rfl

/-- Definitional block extraction for `barGain21`. -/
theorem barGain21_def (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t =
      (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t).toBlocks₂₁ := rfl

/-- Definitional block extraction for `barGain22`. -/
theorem barGain22_def (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t =
      (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t).toBlocks₂₂ := rfl

/-- Block matrix reconstruction of `barGain` from `barGain11`–`barGain22`. -/
theorem barGain_eq_fromBlocks (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ) :
    barGain A0 D0 E A D B0 B Q0 Q P R0 R T t =
      Matrix.fromBlocks (barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t)
        (barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t)
        (barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t)
        (barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t) :=
  (Matrix.fromBlocks_toBlocks (barGain A0 D0 E A D B0 B Q0 Q P R0 R T t)).symm

/-- Vanishing of `barGain11` at the final stage `T ≤ t + 1`. -/
theorem barGain11_last (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : T ≤ t + 1) :
    barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t = 0 := by
  rw [barGain11_def, barGain_last A0 D0 E A D B0 B Q0 Q P R0 R ht]; rfl

/-- Vanishing of `barGain12` at the final stage `T ≤ t + 1`. -/
theorem barGain12_last (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : T ≤ t + 1) :
    barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t = 0 := by
  rw [barGain12_def, barGain_last A0 D0 E A D B0 B Q0 Q P R0 R ht]; rfl

/-- Vanishing of `barGain21` at the final stage `T ≤ t + 1`. -/
theorem barGain21_last (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : T ≤ t + 1) :
    barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t = 0 := by
  rw [barGain21_def, barGain_last A0 D0 E A D B0 B Q0 Q P R0 R ht]; rfl

/-- Vanishing of `barGain22` at the final stage `T ≤ t + 1`. -/
theorem barGain22_last (A0 D0 E A D : ℕ → Matrix dx dx ℝ) (B0 B : ℕ → Matrix dx du ℝ)
    (Q0 Q P : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) {T t : ℕ} (ht : T ≤ t + 1) :
    barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t = 0 := by
  rw [barGain22_def, barGain_last A0 D0 E A D B0 B Q0 Q P R0 R ht]; rfl

/-- Optimal finite-horizon distributed linear feedback strategy:
$u^0_t = \bar L^{1,1}_t x^0_t + \bar L^{1,2}_t \bar x_t$ and
$u^i_t = \breve L_t x^i_t + \bar L^{2,1}_t x^0_t + (\bar L^{2,2}_t - \breve L_t)\bar x_t$. -/
noncomputable def finiteOptimalStrategy {n : ℕ} (A0 D0 : ℕ → Matrix dx dx ℝ)
    (B0 : ℕ → Matrix dx du ℝ) (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T : ℕ) :
    DecentralizedStrategy n dx du where
  leader t x0 xm :=
    barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
      barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ xm
  follower t _ xi xm x0 :=
    breveGain A B Q P H R T t *ᵥ xi +
      barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
      (barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t - breveGain A B Q P H R T t) *ᵥ xm

/-- Definitional record form of `finiteOptimalStrategy`. -/
theorem finiteOptimalStrategy_def {n : ℕ} (A0 D0 : ℕ → Matrix dx dx ℝ)
    (B0 : ℕ → Matrix dx du ℝ) (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T : ℕ) :
    finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T =
      { leader := fun t x0 xm ↦
          barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
            barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ xm
        follower := fun t _ xi xm x0 ↦
          breveGain A B Q P H R T t *ᵥ xi +
            barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
            (barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t -
              breveGain A B Q P H R T t) *ᵥ xm } := rfl

/-- Evaluation of the leader control law of `finiteOptimalStrategy`. -/
@[simp, grind =] lemma finiteOptimalStrategy_leader_apply {n : ℕ}
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ)
    (x0 xm : dx → ℝ) :
    (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).leader t x0 xm =
      barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
        barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ xm := rfl

/-- Evaluation of each follower control law of `finiteOptimalStrategy`. -/
@[simp, grind =] lemma finiteOptimalStrategy_follower_apply {n : ℕ}
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T t : ℕ)
    (i : Fin n) (xi xm x0 : dx → ℝ) :
    (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).follower t i xi xm x0 =
      breveGain A B Q P H R T t *ᵥ xi +
        barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x0 +
        (barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t - breveGain A B Q P H R T t) *ᵥ xm := rfl

/-- Measurability of `finiteOptimalStrategy`. -/
theorem isMeasurableDecentralized_finiteOptimalStrategy {n : ℕ}
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ) (T : ℕ) :
    IsMeasurableDecentralized
      (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) := by
  rw [isMeasurableDecentralized_iff]
  refine ⟨fun t ↦ ?_, fun t _ ↦ ?_⟩
  · rw [show (fun p : (dx → ℝ) × (dx → ℝ) ↦
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).leader t p.1 p.2) =
        fun p ↦ barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ p.1 +
          barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ p.2 from rfl]
    exact Measurable.add ((measurable_mulVec _).comp measurable_fst)
      ((measurable_mulVec _).comp measurable_snd)
  · rw [show (fun p : (dx → ℝ) × (dx → ℝ) × (dx → ℝ) ↦
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).follower
          t _ p.1 p.2.1 p.2.2) =
        fun p ↦ breveGain A B Q P H R T t *ᵥ p.1 +
          barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ p.2.2 +
          (barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t - breveGain A B Q P H R T t) *ᵥ p.2.1
        from rfl]
    exact Measurable.add
      (Measurable.add ((measurable_mulVec _).comp measurable_fst)
        ((measurable_mulVec _).comp (measurable_snd.comp measurable_snd)))
      ((measurable_mulVec _).comp (measurable_fst.comp measurable_snd))

/-- Under `IsPrimitiveNoise`, all closed-loop states and actions of `finiteOptimalStrategy` are in
`MemLp 2 μ` at every time step `t`. -/
theorem memLp_finiteOptimalStrategy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T t : ℕ) :
    let g := finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T
    MemLp (fun ω ↦ decentralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
    (∀ i, MemLp (fun ω ↦ decentralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
      (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) ∧
    MemLp (fun ω ↦ decentralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
    (∀ i, MemLp (fun ω ↦ decentralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
      (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) := by
  intro g
  suffices hstates : ∀ s,
      MemLp (fun ω ↦ decentralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ decentralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s i) 2 μ by
    obtain ⟨hx0, hx⟩ := hstates t
    have hmean := memLp_meanField_fun hx
    refine ⟨hx0, hx, ?_, fun i ↦ ?_⟩
    · simp_rw [decentralizedLeaderAction_eq]; dsimp only [g]
      simp_rw [finiteOptimalStrategy_leader_apply]
      refine MemLp.add (memLp_matrix_mulVec _ hx0) (memLp_matrix_mulVec _ hmean)
    · simp_rw [decentralizedFollowerAction_eq]; dsimp only [g]
      simp_rw [finiteOptimalStrategy_follower_apply]
      refine MemLp.add (MemLp.add (memLp_matrix_mulVec _ (hx i)) (memLp_matrix_mulVec _ hx0))
        (memLp_matrix_mulVec _ hmean)
  intro s
  induction s with
  | zero => exact ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
  | succ s ih =>
    obtain ⟨hx0, hx⟩ := ih
    have hmean := memLp_meanField_fun hx
    have hu0 : MemLp (fun ω ↦ decentralizedLeaderAction A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s) 2 μ := by
      simp_rw [decentralizedLeaderAction_eq]; dsimp only [g]
      simp_rw [finiteOptimalStrategy_leader_apply]
      refine MemLp.add (memLp_matrix_mulVec _ hx0) (memLp_matrix_mulVec _ hmean)
    have hu : ∀ i, MemLp (fun ω ↦ decentralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s i) 2 μ := fun i ↦ by
      simp_rw [decentralizedFollowerAction_eq]; dsimp only [g]
      simp_rw [finiteOptimalStrategy_follower_apply]
      refine MemLp.add (MemLp.add (memLp_matrix_mulVec _ (hx i)) (memLp_matrix_mulVec _ hx0))
        (memLp_matrix_mulVec _ hmean)
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [decentralizedLeaderState_def, centralizedLeaderState_succ, leaderStep_def]
      exact (((memLp_matrix_mulVec (A0 s) hx0).add (memLp_matrix_mulVec (B0 s) hu0)).add
        (memLp_matrix_mulVec (D0 s) hmean)).add (hp.2.2.2.2.2.2.2.1 s)
    · simp only [decentralizedFollowerState_def, centralizedFollowerState_succ, followerStep_def]
      exact ((((memLp_matrix_mulVec (A s) (hx i)).add (memLp_matrix_mulVec (B s) (hu i))).add
        (memLp_matrix_mulVec (D s) hmean)).add (memLp_matrix_mulVec (E s) hx0)).add
        (hp.2.2.2.2.2.2.2.2.1 s i)
end OptimalGainsAndStrategy

/-! ### 3. Exact finite-horizon optimal cost in `ℝ` -/

section FiniteHorizonOptimalCost

/-- Exact finite-horizon optimal cost in $\mathbb{R}$, expressed purely in terms of the initial
states, noise processes, and backward Riccati matrices `barRiccati` and `breveRiccati`. -/
noncomputable def finiteOptimalCostReal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du] (μ : Measure Ω)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) (T : ℕ) : ℝ :=
  (∫ ω,
    Sum.elim (x0_init ω) (meanField (fun i ↦ x_init i ω)) ⬝ᵥ
      (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T 0 *ᵥ
        Sum.elim (x0_init ω) (meanField (fun i ↦ x_init i ω))) +
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      devField (fun j ↦ x_init j ω) i ⬝ᵥ
        (breveRiccati A B Q P H R T 0 *ᵥ devField (fun j ↦ x_init j ω) i) ∂μ) +
  ∑ t ∈ Finset.range T, ∫ ω,
    Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) ⬝ᵥ
      (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *ᵥ
        Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))) +
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      devField (fun j ↦ w t j ω) i ⬝ᵥ
        (breveRiccati A B Q P H R T (t + 1) *ᵥ devField (fun j ↦ w t j ω) i) ∂μ

/-- Definitional integral-sum formula for `finiteOptimalCostReal`. -/
theorem finiteOptimalCostReal_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du] (μ : Measure Ω)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) (T : ℕ) :
    finiteOptimalCostReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T =
      (∫ ω,
        Sum.elim (x0_init ω) (meanField (fun i ↦ x_init i ω)) ⬝ᵥ
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T 0 *ᵥ
            Sum.elim (x0_init ω) (meanField (fun i ↦ x_init i ω))) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          devField (fun j ↦ x_init j ω) i ⬝ᵥ
            (breveRiccati A B Q P H R T 0 *ᵥ devField (fun j ↦ x_init j ω) i) ∂μ) +
      ∑ t ∈ Finset.range T, ∫ ω,
        Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) ⬝ᵥ
          (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T (t + 1) *ᵥ
            Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          devField (fun j ↦ w t j ω) i ⬝ᵥ
            (breveRiccati A B Q P H R T (t + 1) *ᵥ devField (fun j ↦ w t j ω) i) ∂μ := rfl

/-- Zero-horizon optimal cost vanishes. -/
@[simp, grind =] lemma finiteOptimalCostReal_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du] (μ : Measure Ω)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) :
    finiteOptimalCostReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w 0 = 0 := by
  simp [finiteOptimalCostReal_def]

/-- Nonnegativity of `finiteOptimalCostReal` under `IsPositiveStageWeights`. -/
theorem finiteOptimalCostReal_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du] (μ : Measure Ω)
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)) :
    0 ≤ finiteOptimalCostReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T := by
  have hQbar : ∀ s < T, (augmentedQ (Q0 s) (Q s) (P s)).PosSemidef := fun s hs ↦
    (hw s hs).2.2.2.2.2.2.2.1
  have hRbar : ∀ s < T, (augmentedR (R0 s) (R s)).PosDef := fun s hs ↦
    (hw s hs).posDef_augmentedR
  have hQbr : ∀ s < T, (Q s + P s + H s).PosSemidef := fun s hs ↦ (hw s hs).2.2.2.2.2.2.1
  have hRbr : ∀ s < T, (R s).PosDef := fun s hs ↦ (hw s hs).2.2.2.2.2.2.2.2.2
  have hbar_nn : ∀ t (v : dx ⊕ dx → ℝ),
      0 ≤ v ⬝ᵥ (barRiccati A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ v) := fun t v ↦ by
    simpa using (posSemidef_barRiccati A0 D0 E A D B0 B T hQbar hRbar t).dotProduct_mulVec_nonneg v
  have hbr_nn : ∀ t (v : dx → ℝ), 0 ≤ v ⬝ᵥ (breveRiccati A B Q P H R T t *ᵥ v) := fun t v ↦ by
    simpa using (posSemidef_breveRiccati A B T hQbr hRbr t).dotProduct_mulVec_nonneg v
  rw [finiteOptimalCostReal_def]
  refine add_nonneg (integral_nonneg fun ω ↦ add_nonneg (hbar_nn 0 _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hbr_nn 0 _)))
    (Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ add_nonneg (hbar_nn (t + 1) _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hbr_nn (t + 1) _)))

end FiniteHorizonOptimalCost

end Papers.arxiv_2012_00239
