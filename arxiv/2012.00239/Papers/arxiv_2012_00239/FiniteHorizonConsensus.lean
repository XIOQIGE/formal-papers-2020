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

public import Papers.arxiv_2012_00239.Basic
public import Papers.arxiv_2012_00239.FiniteHorizon
public import Papers.arxiv_2012_00239.FiniteHorizonOptimality

/-!
# Finite-Horizon Consensus Representation of the Optimal Strategy

Consensus-form reformulation of the finite-horizon optimal distributed linear feedback strategy
over square state/action dimensions when $\bar L^{1,1}_t$ and $\breve L_t$ are invertible,
together with measurability, cost equivalence, and optimality of the consensus strategy, formalized
under standard Lean axioms. Zero-indexed time `t ∈ Finset.range T` represents stages
$1, \dots, T$.

## Main declarations

- Consensus gain matrices: `consensusAlpha`, `consensusBeta`, `consensusGamma`, `consensusMu`,
  `consensusLambda`.
- Consensus strategy & measurability: `consensusStrategy`, `consensusStrategy_def`,
  `consensusStrategy_leader_apply`, `consensusStrategy_follower_apply`,
  `isMeasurableCentralized_consensusStrategy`.
- Equivalence with `finiteOptimalStrategy` & optimality:
  `finiteOptimalStrategy_leader_eq_consensus`, `consensusStrategy_leader_last`,
  `finiteOptimalStrategy_follower_eq_consensus`, `consensusStrategy_follower_last`,
  `consensusStrategy_costENNReal_eq`, `consensusStrategy_cost_eq_of_isUnit`,
  `consensusStrategy_le_centralized`.

## Source correspondence

From `final1.tex` (`arXiv:2012.00239v1`, Section III
`\ref{sec:main}`):
- Corollary 1 (`\ref{cor:finite}`, eq. (15)): `consensusAlpha`, `consensusBeta`,
  `consensusGamma`, `consensusMu`, `consensusLambda`, `consensusStrategy`,
  `finiteOptimalStrategy_leader_eq_consensus`, `finiteOptimalStrategy_follower_eq_consensus`,
  `consensusStrategy_costENNReal_eq`, `consensusStrategy_cost_eq_of_isUnit`,
  `consensusStrategy_le_centralized`.

## Formalization Notes

In Corollary 1 (`\ref{cor:finite}`), the second sum for $u^i_t$ reuses index $i$ as a dummy
summation variable; in Lean a fresh index `j` is used. No mathematical discrepancy.
-/

@[expose] public section

open Matrix MeasureTheory

namespace Papers.arxiv_2012_00239

section PrivateConsensusHelpers
private lemma measurable_mulVec {d₁ d₂ : Type*} [Fintype d₂] (M : Matrix d₁ d₂ ℝ) :
    Measurable (fun v : d₂ → ℝ ↦ M *ᵥ v) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simpa [mulVec, dotProduct] using Finset.measurable_fun_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)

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

private lemma smul_mulVec' {d : Type*} [Fintype d] (c : ℝ) (M : Matrix d d ℝ) (v : d → ℝ) :
    (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext k; simp only [mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

private lemma sum_inv_smul_mulVec {n : ℕ} {d : Type*} [Fintype d] (M : Matrix d d ℝ)
    (x : Fin n → d → ℝ) :
    ∑ i : Fin n, ((n : ℝ)⁻¹ • M) *ᵥ x i = M *ᵥ meanField x := by
  ext k
  simp only [Finset.sum_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
    meanField_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sum_inv_smul_const {n : ℕ} (hn : 1 ≤ n) {d : Type*} [Fintype d]
    (M : Matrix d d ℝ) (v : d → ℝ) :
    ∑ _i : Fin n, ((n : ℝ)⁻¹ • M) *ᵥ v = M *ᵥ v := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  ext k
  simp only [Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
end PrivateConsensusHelpers

/-! ### 1. Consensus gains and strategy representation -/

section ConsensusRepresentation
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Consensus leader gain $\alpha_t = \frac{1}{n} \bar L^{1,1}_t$. -/
noncomputable def consensusAlpha (n : ℕ)
    (A0 D0 E A D B0 B Q0 Q P R0 R : ℕ → Matrix d d ℝ) (T t : ℕ) : Matrix d d ℝ :=
  (n : ℝ)⁻¹ • barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t

/-- Definitional formula for `consensusAlpha`. -/
theorem consensusAlpha_def (n : ℕ)
    (A0 D0 E A D B0 B Q0 Q P R0 R : ℕ → Matrix d d ℝ) (T t : ℕ) :
    consensusAlpha n A0 D0 E A D B0 B Q0 Q P R0 R T t =
      (n : ℝ)⁻¹ • barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t := rfl

/-- Consensus leader mutual weight $\beta_t = -(\bar L^{1,1}_t)^{-1} \bar L^{1,2}_t$. -/
noncomputable def consensusBeta
    (A0 D0 E A D B0 B Q0 Q P R0 R : ℕ → Matrix d d ℝ) (T t : ℕ) : Matrix d d ℝ :=
  -(barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t)⁻¹ *
    barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t

/-- Definitional formula for `consensusBeta`. -/
theorem consensusBeta_def
    (A0 D0 E A D B0 B Q0 Q P R0 R : ℕ → Matrix d d ℝ) (T t : ℕ) :
    consensusBeta A0 D0 E A D B0 B Q0 Q P R0 R T t =
      -(barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t)⁻¹ *
        barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t := rfl

/-- Consensus follower gain $\gamma_t = \frac{1}{n} \breve L_t$. -/
noncomputable def consensusGamma (n : ℕ)
    (A B Q P H R : ℕ → Matrix d d ℝ) (T t : ℕ) : Matrix d d ℝ :=
  (n : ℝ)⁻¹ • breveGain A B Q P H R T t

/-- Definitional formula for `consensusGamma`. -/
theorem consensusGamma_def (n : ℕ)
    (A B Q P H R : ℕ → Matrix d d ℝ) (T t : ℕ) :
    consensusGamma n A B Q P H R T t =
      (n : ℝ)⁻¹ • breveGain A B Q P H R T t := rfl

/-- Consensus follower mutual weight
$\mu_t = -(\breve L_t)^{-1}(\bar L^{2,2}_t + \bar L^{2,1}_t - \breve L_t)$. -/
noncomputable def consensusMu
    (A0 D0 E A D B0 B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T t : ℕ) : Matrix d d ℝ :=
  -(breveGain A B Q P H R T t)⁻¹ *
    (barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t +
      barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t - breveGain A B Q P H R T t)

/-- Definitional formula for `consensusMu`. -/
theorem consensusMu_def
    (A0 D0 E A D B0 B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T t : ℕ) :
    consensusMu A0 D0 E A D B0 B Q0 Q P H R0 R T t =
      -(breveGain A B Q P H R T t)⁻¹ *
        (barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t +
          barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t - breveGain A B Q P H R T t) := rfl

/-- Consensus follower leader-tracking gain $\lambda_t = \frac{1}{n} \bar L^{2,1}_t$. -/
noncomputable def consensusLambda (n : ℕ)
    (A0 D0 E A D B0 B Q0 Q P R0 R : ℕ → Matrix d d ℝ) (T t : ℕ) : Matrix d d ℝ :=
  (n : ℝ)⁻¹ • barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t

/-- Definitional formula for `consensusLambda`. -/
theorem consensusLambda_def (n : ℕ)
    (A0 D0 E A D B0 B Q0 Q P R0 R : ℕ → Matrix d d ℝ) (T t : ℕ) :
    consensusLambda n A0 D0 E A D B0 B Q0 Q P R0 R T t =
      (n : ℝ)⁻¹ • barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t := rfl

/-- Standard consensus-form control strategy over common state/action index `d`:
$u^0_t = \sum_{i=1}^n \alpha_t (x^0_t - \beta_t x^i_t)$ and
$u^i_t = \sum_{j=1}^n \gamma_t (x^i_t - \mu_t x^j_t) +
\sum_{j=1}^n \lambda_t (x^0_t - x^j_t)$. -/
noncomputable def consensusStrategy {n : ℕ}
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T : ℕ) :
    CentralizedStrategy n d d where
  leader t x0 x := ∑ i : Fin n,
    consensusAlpha n A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ
      (x0 - consensusBeta A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x i)
  follower t i x0 x :=
    (∑ j : Fin n, consensusGamma n A B Q P H R T t *ᵥ
      (x i - consensusMu A0 D0 E A D B0 B Q0 Q P H R0 R T t *ᵥ x j)) +
    ∑ j : Fin n, consensusLambda n A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ (x0 - x j)

/-- Definitional record form of `consensusStrategy`. -/
theorem consensusStrategy_def {n : ℕ}
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T : ℕ) :
    consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T =
      { leader := fun t x0 x ↦ ∑ i : Fin n,
          consensusAlpha n A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ
            (x0 - consensusBeta A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x i)
        follower := fun t i x0 x ↦
          (∑ j : Fin n, consensusGamma n A B Q P H R T t *ᵥ
            (x i - consensusMu A0 D0 E A D B0 B Q0 Q P H R0 R T t *ᵥ x j)) +
          ∑ j : Fin n, consensusLambda n A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ (x0 - x j) } := rfl

/-- Evaluation of the leader control law of `consensusStrategy`. -/
@[simp, grind =] lemma consensusStrategy_leader_apply {n : ℕ}
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T t : ℕ)
    (x0 : d → ℝ) (x : Fin n → d → ℝ) :
    (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).leader t x0 x =
      ∑ i : Fin n, consensusAlpha n A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ
        (x0 - consensusBeta A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ x i) := rfl

/-- Evaluation of each follower control law of `consensusStrategy`. -/
@[simp, grind =] lemma consensusStrategy_follower_apply {n : ℕ}
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T t : ℕ)
    (i : Fin n) (x0 : d → ℝ) (x : Fin n → d → ℝ) :
    (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).follower t i x0 x =
      (∑ j : Fin n, consensusGamma n A B Q P H R T t *ᵥ
        (x i - consensusMu A0 D0 E A D B0 B Q0 Q P H R0 R T t *ᵥ x j)) +
      ∑ j : Fin n, consensusLambda n A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ (x0 - x j) := rfl

/-- Measurability of `consensusStrategy`. -/
theorem isMeasurableCentralized_consensusStrategy {n : ℕ}
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T : ℕ) :
    IsMeasurableCentralized
      (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) := by
  rw [isMeasurableCentralized_iff]
  refine ⟨fun t ↦ ?_, fun t i ↦ ?_⟩
  · rw [show (fun p : (d → ℝ) × (Fin n → d → ℝ) ↦
        (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).leader t p.1 p.2) =
        fun p ↦ ∑ i : Fin n, consensusAlpha n A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ
          (p.1 - consensusBeta A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ p.2 i) from
        funext fun p ↦ consensusStrategy_leader_apply A0 D0 B0 A D E B Q0 Q P H R0 R T t p.1 p.2]
    exact Finset.measurable_fun_sum Finset.univ fun i _ ↦ (measurable_mulVec _).comp
      (measurable_fst.sub ((measurable_mulVec _).comp
        ((measurable_pi_apply i).comp measurable_snd)))
  · rw [show (fun p : (d → ℝ) × (Fin n → d → ℝ) ↦
        (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).follower t i p.1 p.2) =
        fun p ↦ (∑ j : Fin n, consensusGamma n A B Q P H R T t *ᵥ
            (p.2 i - consensusMu A0 D0 E A D B0 B Q0 Q P H R0 R T t *ᵥ p.2 j)) +
          ∑ j : Fin n, consensusLambda n A0 D0 E A D B0 B Q0 Q P R0 R T t *ᵥ (p.1 - p.2 j) from
        funext fun p ↦
          consensusStrategy_follower_apply A0 D0 B0 A D E B Q0 Q P H R0 R T t i p.1 p.2]
    exact Measurable.add
      (Finset.measurable_fun_sum Finset.univ fun j _ ↦ (measurable_mulVec _).comp
        (((measurable_pi_apply i).comp measurable_snd).sub
          ((measurable_mulVec _).comp ((measurable_pi_apply j).comp measurable_snd))))
      (Finset.measurable_fun_sum Finset.univ fun j _ ↦ (measurable_mulVec _).comp
        (measurable_fst.sub ((measurable_pi_apply j).comp measurable_snd)))

/-- When `1 ≤ n` and $\bar L^{1,1}_t$ is invertible, the leader law of `finiteOptimalStrategy`
equals the leader law of `consensusStrategy`. -/
theorem finiteOptimalStrategy_leader_eq_consensus {n : ℕ} (hn : 1 ≤ n)
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T t : ℕ)
    (h11 : IsUnit (barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t))
    (x0 : d → ℝ) (x : Fin n → d → ℝ) :
    (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).leader t x0 (meanField x) =
      (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).leader t x0 x := by
  rw [finiteOptimalStrategy_leader_apply, consensusStrategy_leader_apply,
    consensusAlpha_def, consensusBeta_def]
  set L11 := barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t
  set L12 := barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t
  have hprod : L11 * (-L11⁻¹ * L12) = -L12 := by
    calc L11 * (-L11⁻¹ * L12) = -(L11 * L11⁻¹ * L12) := by
          rw [neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -L12 := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h11), Matrix.one_mul]
  have hterm : ∀ i : Fin n,
      ((n : ℝ)⁻¹ • L11) *ᵥ (x0 - (-L11⁻¹ * L12) *ᵥ x i) =
        ((n : ℝ)⁻¹ • L11) *ᵥ x0 - ((n : ℝ)⁻¹ • (-L12)) *ᵥ x i := fun i ↦ by
    rw [mulVec_sub]
    congr 1
    rw [smul_mulVec', mulVec_mulVec, ← smul_mulVec', hprod]
  simp_rw [hterm, Finset.sum_sub_distrib, sum_inv_smul_const hn, sum_inv_smul_mulVec,
    neg_mulVec, sub_neg_eq_add]

/-- At the terminal step `T ≤ t + 1`, the leader laws of both `consensusStrategy` and
`finiteOptimalStrategy` vanish. -/
theorem consensusStrategy_leader_last {n : ℕ}
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) {T t : ℕ} (ht : T ≤ t + 1)
    (x0 : d → ℝ) (x : Fin n → d → ℝ) :
    (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).leader t x0 x = 0 ∧
      (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).leader t x0
        (meanField x) = 0 := by
  have h11 : barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t = 0 :=
    barGain11_last A0 D0 E A D B0 B Q0 Q P R0 R ht
  have h12 : barGain12 A0 D0 E A D B0 B Q0 Q P R0 R T t = 0 :=
    barGain12_last A0 D0 E A D B0 B Q0 Q P R0 R ht
  refine ⟨?_, ?_⟩
  · simp only [consensusStrategy_leader_apply, consensusAlpha_def, h11, smul_zero, zero_mulVec,
      Finset.sum_const_zero]
  · simp only [finiteOptimalStrategy_leader_apply, h11, h12, zero_mulVec, add_zero]

/-- When `1 ≤ n` and $\breve L_t$ is invertible, each follower law of `finiteOptimalStrategy`
equals the corresponding follower law of `consensusStrategy`. -/
theorem finiteOptimalStrategy_follower_eq_consensus {n : ℕ} (hn : 1 ≤ n)
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T t : ℕ)
    (hbr : IsUnit (breveGain A B Q P H R T t))
    (i : Fin n) (x0 : d → ℝ) (x : Fin n → d → ℝ) :
    (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).follower t i
        (x i) (meanField x) x0 =
      (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).follower t i x0 x := by
  rw [finiteOptimalStrategy_follower_apply, consensusStrategy_follower_apply,
    consensusGamma_def, consensusMu_def, consensusLambda_def]
  set L := breveGain A B Q P H R T t
  set L21 := barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t
  set L22 := barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t
  have hprod : L * (-L⁻¹ * (L22 + L21 - L)) = -(L22 + L21 - L) := by
    calc L * (-L⁻¹ * (L22 + L21 - L)) = -(L * L⁻¹ * (L22 + L21 - L)) := by
          rw [neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(L22 + L21 - L) := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hbr), Matrix.one_mul]
  have hterm1 : ∀ j : Fin n,
      ((n : ℝ)⁻¹ • L) *ᵥ (x i - (-L⁻¹ * (L22 + L21 - L)) *ᵥ x j) =
        ((n : ℝ)⁻¹ • L) *ᵥ x i - ((n : ℝ)⁻¹ • (-(L22 + L21 - L))) *ᵥ x j := fun j ↦ by
    rw [mulVec_sub]
    congr 1
    rw [smul_mulVec', mulVec_mulVec, ← smul_mulVec', hprod]
  have hterm2 : ∀ j : Fin n,
      ((n : ℝ)⁻¹ • L21) *ᵥ (x0 - x j) =
        ((n : ℝ)⁻¹ • L21) *ᵥ x0 - ((n : ℝ)⁻¹ • L21) *ᵥ x j := fun j ↦
    mulVec_sub _ x0 (x j)
  simp_rw [hterm1, hterm2, Finset.sum_sub_distrib, sum_inv_smul_const hn, sum_inv_smul_mulVec,
    neg_mulVec, sub_neg_eq_add]
  simp only [sub_mulVec, add_mulVec]
  ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- At the terminal step `T ≤ t + 1`, the follower laws of both `consensusStrategy` and
`finiteOptimalStrategy` vanish. -/
theorem consensusStrategy_follower_last {n : ℕ}
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) {T t : ℕ} (ht : T ≤ t + 1)
    (i : Fin n) (x0 : d → ℝ) (x : Fin n → d → ℝ) :
    (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).follower t i x0 x = 0 ∧
      (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).follower t i
        (x i) (meanField x) x0 = 0 := by
  have hbr : breveGain A B Q P H R T t = 0 := breveGain_last A B Q P H R ht
  have h21 : barGain21 A0 D0 E A D B0 B Q0 Q P R0 R T t = 0 :=
    barGain21_last A0 D0 E A D B0 B Q0 Q P R0 R ht
  have h22 : barGain22 A0 D0 E A D B0 B Q0 Q P R0 R T t = 0 :=
    barGain22_last A0 D0 E A D B0 B Q0 Q P R0 R ht
  refine ⟨?_, ?_⟩
  · simp only [consensusStrategy_follower_apply, consensusGamma_def, consensusLambda_def,
      hbr, h21, smul_zero, zero_mulVec, Finset.sum_const_zero, add_zero]
  · simp only [finiteOptimalStrategy_follower_apply, hbr, h21, h22, sub_self, zero_mulVec,
      add_zero]

private lemma consensusStrategy_traj_eq {n : ℕ} (hn : 1 ≤ n)
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T : ℕ)
    (hunit : ∀ t, t + 1 < T →
      IsUnit (barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t) ∧
      IsUnit (breveGain A B Q P H R T t))
    (x0_init : d → ℝ) (x_init : Fin n → d → ℝ) (w0 : ℕ → d → ℝ) (w : ℕ → Fin n → d → ℝ) :
    let gcon := consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T
    let gopt := finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T
    (∀ t ≤ T,
      centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
        decentralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gopt t ∧
      centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
        decentralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gopt t) ∧
    (∀ t < T,
      centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
        decentralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w gopt t ∧
      centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
        decentralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w gopt t) := by
  intro gcon gopt
  have hlaw_l : ∀ t < T, ∀ x0 x, gcon.leader t x0 x = gopt.leader t x0 (meanField x) := by
    intro t _ x0 x
    by_cases ht1 : t + 1 < T
    · exact (finiteOptimalStrategy_leader_eq_consensus hn A0 D0 B0 A D E B Q0 Q P H R0 R T t
        (hunit t ht1).1 x0 x).symm
    · have hle : T ≤ t + 1 := by omega
      have hlast := consensusStrategy_leader_last A0 D0 B0 A D E B Q0 Q P H R0 R hle x0 x
      exact hlast.1.trans hlast.2.symm
  have hlaw_f : ∀ t < T, ∀ i x0 x,
      gcon.follower t i x0 x = gopt.follower t i (x i) (meanField x) x0 := by
    intro t _ i x0 x
    by_cases ht1 : t + 1 < T
    · exact (finiteOptimalStrategy_follower_eq_consensus hn A0 D0 B0 A D E B Q0 Q P H R0 R T t
        (hunit t ht1).2 i x0 x).symm
    · have hle : T ≤ t + 1 := by omega
      have hlast := consensusStrategy_follower_last A0 D0 B0 A D E B Q0 Q P H R0 R hle i x0 x
      exact hlast.1.trans hlast.2.symm
  suffices hfull : ∀ t ≤ T,
      (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
        decentralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gopt t ∧
       centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
        decentralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gopt t) ∧
      (t < T →
        centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
          decentralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w gopt t ∧
        centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
          decentralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w gopt t) from
    ⟨fun t ht ↦ (hfull t ht).1, fun t ht ↦ (hfull t (Nat.le_of_lt ht)).2 ht⟩
  have hstep_act : ∀ t < T,
      centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
        decentralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gopt t →
      centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
        decentralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gopt t →
      centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
        decentralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w gopt t ∧
      centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
        decentralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w gopt t := by
    intro t ht hx0 hx
    refine ⟨?_, funext fun i ↦ ?_⟩
    · rw [centralizedLeaderAction_eq', decentralizedLeaderAction_eq, hx0, hx]
      exact hlaw_l t ht _ _
    · rw [centralizedFollowerAction_eq', decentralizedFollowerAction_eq, hx0, hx]
      exact hlaw_f t ht i _ _
  intro t ht
  induction t with
  | zero =>
    have hx0 : centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gcon 0 =
        decentralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gopt 0 := by
      rw [decentralizedLeaderState_def, centralizedLeaderState_zero, centralizedLeaderState_zero]
    have hx : centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gcon 0 =
        decentralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gopt 0 := by
      rw [decentralizedFollowerState_def, centralizedFollowerState_zero,
        centralizedFollowerState_zero]
    exact ⟨⟨hx0, hx⟩, fun ht0 ↦ hstep_act 0 ht0 hx0 hx⟩
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_le ht
    obtain ⟨⟨hx0t, hxt⟩, hact_t⟩ := ih (Nat.le_of_lt htT)
    obtain ⟨hu0t, hut⟩ := hact_t htT
    have hx0 : centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gcon (t + 1) =
        decentralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gopt (t + 1) := by
      rw [decentralizedLeaderState_def, centralizedLeaderState_succ, centralizedLeaderState_succ,
        ← decentralizedLeaderState_def, ← decentralizedFollowerState_def,
        ← decentralizedLeaderAction_def, hx0t, hxt, hu0t]
    have hx : centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gcon (t + 1) =
        decentralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gopt (t + 1) := by
      have hut' : centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w gcon t =
          centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w
            gopt.toCentralized t := by
        funext i; exact (congrFun hut i).trans (by rw [decentralizedFollowerAction_def])
      rw [decentralizedFollowerState_def, centralizedFollowerState_succ,
        centralizedFollowerState_succ, ← decentralizedLeaderState_def,
        ← decentralizedFollowerState_def, hx0t, hxt, hut']
    exact ⟨⟨hx0, hx⟩, fun ht1 ↦ hstep_act (t + 1) ht1 hx0 hx⟩

private lemma consensusStrategy_stageCost_eq {n : ℕ} (hn : 1 ≤ n)
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ) (T : ℕ)
    (hunit : ∀ t, t + 1 < T →
      IsUnit (barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t) ∧
      IsUnit (breveGain A B Q P H R T t))
    (x0_init : d → ℝ) (x_init : Fin n → d → ℝ) (w0 : ℕ → d → ℝ) (w : ℕ → Fin n → d → ℝ)
    {t : ℕ} (ht : t < T) :
    let gcon := consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T
    let gopt := (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).toCentralized
    stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
      (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gcon t)
      (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gcon t)
      (centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w gcon t)
      (centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w gcon t) =
    stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
      (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w gopt t)
      (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w gopt t)
      (centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w gopt t)
      (centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w gopt t) := by
  have htr := consensusStrategy_traj_eq hn A0 D0 B0 A D E B Q0 Q P H R0 R T hunit
    x0_init x_init w0 w
  obtain ⟨hx0, hx⟩ := htr.1 t (Nat.le_of_lt ht)
  obtain ⟨hu0, hu⟩ := htr.2 t ht
  rw [decentralizedLeaderState_def] at hx0
  rw [decentralizedFollowerState_def] at hx
  rw [decentralizedLeaderAction_def] at hu0
  have hu' : centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w
      (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) t =
      centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T).toCentralized t := by
    funext i; exact (congrFun hu i).trans (by rw [decentralizedFollowerAction_def])
  dsimp only
  rw [hx0, hx, hu0, hu']

/-- Under `1 ≤ n` and invertibility of $\bar L^{1,1}_t$ and $\breve L_t$ for `t + 1 < T`,
the `ℝ≥0∞`-valued finite-horizon cost of `consensusStrategy` equals that of
`finiteOptimalStrategy`. -/
theorem consensusStrategy_costENNReal_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (hn : 1 ≤ n)
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ)
    (x0_init : Ω → d → ℝ) (x_init : Fin n → Ω → d → ℝ)
    (w0 : ℕ → Ω → d → ℝ) (w : ℕ → Fin n → Ω → d → ℝ) (T : ℕ)
    (hunit : ∀ t, t + 1 < T →
      IsUnit (barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t) ∧
      IsUnit (breveGain A B Q P H R T t)) :
    centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) =
      decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) := by
  rw [decentralizedFiniteCostENNReal_def, centralizedFiniteCostENNReal_def,
    centralizedFiniteCostENNReal_def]
  congr 1; funext ω; refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [consensusStrategy_stageCost_eq hn A0 D0 B0 A D E B Q0 Q P H R0 R T hunit _ _ _ _
    (Finset.mem_range.mp ht)]

/-- Under `1 ≤ n`, `IsPrimitiveNoise`, `IsPositiveStageWeights`, and invertibility of
$\bar L^{1,1}_t$ and $\breve L_t$ for `t + 1 < T`, the $\mathbb{R}$-valued finite-horizon cost of
`consensusStrategy` equals `finiteOptimalCostReal`. -/
theorem consensusStrategy_cost_eq_of_isUnit {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ)
    {x0_init : Ω → d → ℝ} {x_init : Fin n → Ω → d → ℝ}
    {w0 : ℕ → Ω → d → ℝ} {w : ℕ → Fin n → Ω → d → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    (hunit : ∀ t, t + 1 < T →
      IsUnit (barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t) ∧
      IsUnit (breveGain A B Q P H R T t)) :
    centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) =
      finiteOptimalCostReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T := by
  have hreal_eq : centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) =
      decentralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (finiteOptimalStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) := by
    rw [decentralizedFiniteCost_def, centralizedFiniteCost_def, centralizedFiniteCost_def]
    congr 1; funext ω; refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact consensusStrategy_stageCost_eq hn A0 D0 B0 A D E B Q0 Q P H R0 R T hunit _ _ _ _
      (Finset.mem_range.mp ht)
  rw [hreal_eq]
  exact decentralizedFiniteCost_finiteOptimalStrategy hn A0 D0 B0 A D E B Q0 Q P H R0 R hp T hw

/-- Under `1 ≤ n`, `IsPrimitiveNoise`, `IsPositiveStageWeights`, and invertibility of
$\bar L^{1,1}_t$ and $\breve L_t$ for `t + 1 < T`, `consensusStrategy` achieves the optimal
`ℝ≥0∞` finite-horizon cost over all measurable centralized strategies. -/
theorem consensusStrategy_le_centralized {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (A0 D0 B0 A D E B Q0 Q P H R0 R : ℕ → Matrix d d ℝ)
    {x0_init : Ω → d → ℝ} {x_init : Fin n → Ω → d → ℝ}
    {w0 : ℕ → Ω → d → ℝ} {w : ℕ → Fin n → Ω → d → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (T : ℕ)
    (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    (hunit : ∀ t, t + 1 < T →
      IsUnit (barGain11 A0 D0 E A D B0 B Q0 Q P R0 R T t) ∧
      IsUnit (breveGain A B Q P H R T t))
    {g : CentralizedStrategy n d d} (hg : IsMeasurableCentralized g) :
    centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
        (consensusStrategy (n := n) A0 D0 B0 A D E B Q0 Q P H R0 R T) ≤
      centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g := by
  rw [consensusStrategy_costENNReal_eq μ hn A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T
    hunit]
  exact finiteOptimalStrategy_le_centralized hn A0 D0 B0 A D E B Q0 Q P H R0 R hp T hw hg

end ConsensusRepresentation

end Papers.arxiv_2012_00239
