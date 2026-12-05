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

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2012_00239.Basic
public import Papers.arxiv_2012_00239.ErgodicOptimality
public import Papers.arxiv_2012_00239.FiniteHorizon
public import Papers.arxiv_2012_00239.FiniteHorizonConsensus
public import Papers.arxiv_2012_00239.FiniteHorizonOptimality
public import Papers.arxiv_2012_00239.InfiniteHorizon
public import Papers.arxiv_2012_00239.InfiniteHorizonDiscounted
public import Papers.arxiv_2012_00239.InfiniteHorizonOptimality

import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Worked Example, Coupled `Fin 2` Witness, and Section IV Counterexamples

Concrete instantiations and compiling counterexamples for Arabneydi, Baharloo, and Aghdam (2020),
formalized under standard Lean axioms:

1. **Section V Example 1 (`example1_*`)**: scalar leader-follower network with `n = 100` followers,
   initial states $x^0_1 = 30$ and $x^i_1 \sim \mathrm{Unif}[0, 20]$, Gaussian primitive noise
   $w^0_t \sim \mathcal{N}(0, 0.1)$ and $w^i_t \sim \mathcal{N}(0, 0.2)$ realized on an
   infinite-product probability space (`Measure.infinitePi`), verifying Theorem 1 (`T = 80`) and
   Theorem 2B ($\beta = 1$ ergodic average-cost optimality).
2. **Non-degenerate coupled `Fin 2` witness (`coupled_*`)**: $2$-dimensional off-diagonally coupled
   system with `D0, D, E, H ≠ 0` and `n = 3` followers verifying positive stage weights, gain
   invertibility, and Corollary 1 (`consensusStrategy_le_centralized`).
3. **Section IV compiling counterexamples (`erratum1_*`, `erratum2_*`)**:
   - `erratum1_*`: genuine system satisfying `IsPositiveStageWeights` and literal Assumption 3
     (`IsPaperInfiniteAssumptions`), yet failing `IsRepairedInfiniteAssumptions`, failing Schur
     stability of `infBreveM = 0`, and exhibiting a distinct stabilizing ARE solution.
   - `erratum2_*`: genuine system satisfying `IsPrimitiveNoise`, `IsPositiveStageWeights`,
     `IsPaperInfiniteAssumptions`, and `IsRepairedInfiniteAssumptions` at $\beta = 1$ whose
     unaveraged infinite sum eq. (16) diverges to `⊤` for every measurable centralized strategy.

## Main declarations

- Section V Example 1: `example1Measure`, `example1_isPrimitiveNoise`,
  `example1_noise_second_moment`, `example1_noiseStageTrace_stationary`,
  `example1_isPositiveStageWeights`, `example1_isRepairedInfiniteAssumptions`,
  `example1_finiteHorizon_optimal`, `example1_ergodic_optimal`, `example1_ergodic_optimal_value`.
- Coupled `Fin 2` witness: `coupledMeasure`, `coupled_isPrimitiveNoise`,
  `coupled_isPositiveStageWeights`, `coupled_consensus_isUnit`, `coupled_consensusStrategy_optimal`.
- Section IV counterexamples: `erratum1_posWeights`, `erratum1_paperAssumptions`,
  `erratum1_not_repaired`, `erratum1_infBreveM_eq_zero`, `erratum1_zero_isPaperBreveARE`,
  `erratum1_infBreveM_not_stabilizing`, `erratum1_three_isPaperBreveARE`,
  `erratum1_three_stabilizing`, `erratum2_isPrimitiveNoise`, `erratum2_isPositiveStageWeights`,
  `erratum2_paperAssumptions`, `erratum2_repairedAssumptions`, `erratum2_infiniteCost_eq_top`.

## Source correspondence

From `final1.tex` (`arXiv:2012.00239v1`):
- Section V (`\ref{sec:num}`), Example 1: `example1_*`.
- Section III (`\ref{sec:main}`), Corollary 1 (`\ref{cor:finite}`): `coupled_*`.
- Section IV (`\ref{sec:inf}`), Assumption 3 & undiscounted eq. (16): `erratum1_*`, `erratum2_*`.

## Formalization Notes

Constructs the verified Lean counterexamples cited in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_00239

/-! ### Private matrix and probability helpers -/

section PrivateExampleHelpers
private lemma isSymm_finOne (c : ℝ) : (Matrix.of fun _ _ : Fin 1 ↦ c).IsSymm := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

private lemma isSymm_finOne_any (M : Matrix (Fin 1) (Fin 1) ℝ) : M.IsSymm := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

private lemma posSemidef_finOne {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_finOne c)) fun x ↦ ?_
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply]
  exact (mul_nonneg hc (mul_self_nonneg (x 0))).trans_eq (by ring)

private lemma posSemidef_finOne_any {M : Matrix (Fin 1) (Fin 1) ℝ} (h0 : 0 ≤ M 0 0) :
    M.PosSemidef := by
  have heq : M = Matrix.of fun _ _ : Fin 1 ↦ M 0 0 := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [heq]; exact posSemidef_finOne h0

private lemma posDef_finOne {c : ℝ} (hc : 0 < c) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_finOne c)) fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply]
  have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
  nlinarith

private lemma posDef_finOne_any {M : Matrix (Fin 1) (Fin 1) ℝ} (h0 : 0 < M 0 0) : M.PosDef := by
  have heq : M = Matrix.of fun _ _ : Fin 1 ↦ M 0 0 := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [heq]; exact posDef_finOne h0

private lemma not_isSchurStable_finOne {c : ℝ} (hc : 1 ≤ c) :
    ¬ (!![c] : Matrix (Fin 1) (Fin 1) ℝ).IsSchurStable := by
  have hsmul : (!![c] : Matrix (Fin 1) (Fin 1) ℝ) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hsmul, isSchurStable_iff]
  intro h
  have h00 : Tendsto (fun k : ℕ ↦ ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ k) 0 0)
      atTop (𝓝 0) := by
    simpa using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h 0) 0
  have hpow : Tendsto (fun k : ℕ ↦ c ^ k) atTop (𝓝 0) :=
    h00.congr fun k ↦ by simp [smul_pow]
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hpow (Eventually.of_forall fun k ↦ one_le_pow₀ hc)
  norm_num at hle

open scoped MatrixOrder in
private lemma isDetectable_of_posDef {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) {Q : Matrix d d ℝ} (hQ : Q.PosDef) :
    IsDetectable A (CFC.sqrt Q) := by
  have hsq : CFC.sqrt Q * (CFC.sqrt Q)ᵀ = Q := hQ.posSemidef.sqrt_mul_transpose_sqrt
  have hdet_sq : (CFC.sqrt Q).det * (CFC.sqrt Q)ᵀ.det = Q.det := by
    rw [← Matrix.det_mul, hsq]
  have hdet_ne : (CFC.sqrt Q).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_sq
    exact hQ.det_pos.ne' hdet_sq.symm
  refine ⟨A * (CFC.sqrt Q)⁻¹, ?_⟩
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet_ne), Matrix.mul_one, sub_self]
  exact isSchurStable_zero

private lemma riccatiIter_zero_eq_zero {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₂]
    (A : Matrix d₁ d₁ ℝ) (B : Matrix d₁ d₂ ℝ) (R : Matrix d₂ d₂ ℝ) (k : ℕ) :
    riccatiIter A B 0 R 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [riccatiIter_succ, ih, riccatiStep_def]
    simp

private lemma factor_measurePreserving {ι κ : Type*} [Fintype κ] (factors : ι → κ → Measure ℝ)
    [∀ s k, IsProbabilityMeasure (factors s k)] (s : ι) (k : κ) :
    MeasurePreserving (fun ω : ι → κ → ℝ ↦ ω s k)
      (Measure.infinitePi fun i ↦ Measure.pi (factors i)) (factors s k) :=
  (MeasureTheory.measurePreserving_eval (factors s) k).comp
    (_root_.measurePreserving_eval_infinitePi (fun i ↦ Measure.pi (factors i)) s)

private lemma integral_sq_gaussianReal {v : ℝ≥0} :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa only [integral_id_gaussianReal, sub_zero] using hvar

private lemma isProbabilityMeasure_cond_Icc_zero_twenty :
    IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 20)) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc, sub_zero, ne_eq, ENNReal.ofReal_eq_zero]
    norm_num
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

private lemma memLp_id_cond_Icc_zero_twenty :
    MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 20)) := by
  have instProb : IsProbabilityMeasure
      (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 20)) :=
    isProbabilityMeasure_cond_Icc_zero_twenty
  exact MeasureTheory.memLp_of_bounded (ProbabilityTheory.ae_cond_mem measurableSet_Icc)
    aestronglyMeasurable_id 2

private lemma memLp_id_dirac_thirty :
    MemLp (id : ℝ → ℝ) 2 (Measure.dirac (30 : ℝ)) :=
  (memLp_const (30 : ℝ)).ae_eq (ae_eq_dirac id).symm

private lemma isPrimitiveNoise_infinitePi_stdNormal (n : ℕ) (dx : Type*) [Fintype dx] :
    IsPrimitiveNoise
      (Measure.infinitePi fun _ : Option ℕ ↦
        Measure.pi fun _ : (Unit ⊕ Fin n) × dx ↦ gaussianReal 0 1)
      (fun ω k ↦ ω none (Sum.inl (), k))
      (fun i ω k ↦ ω none (Sum.inr i, k))
      (fun t ω k ↦ ω (some t) (Sum.inl (), k))
      (fun t i ω k ↦ ω (some t) (Sum.inr i, k)) := by
  let factors : Option ℕ → ((Unit ⊕ Fin n) × dx) → Measure ℝ := fun _ _ ↦ gaussianReal 0 1
  let μ := Measure.infinitePi fun s ↦ Measure.pi (factors s)
  have hmp : ∀ s p, MeasurePreserving (fun ω : Option ℕ → ((Unit ⊕ Fin n) × dx) → ℝ ↦ ω s p)
      μ (gaussianReal 0 1) :=
    fun s p ↦ factor_measurePreserving factors s p
  have hm0 : Measurable (fun (ω : Option ℕ → ((Unit ⊕ Fin n) × dx) → ℝ) k ↦
      ω none (Sum.inl (), k)) :=
    measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hmi : ∀ i, Measurable (fun (ω : Option ℕ → ((Unit ⊕ Fin n) × dx) → ℝ) k ↦
      ω none (Sum.inr i, k)) := fun i ↦
    measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hmw0 : ∀ t, Measurable (fun (ω : Option ℕ → ((Unit ⊕ Fin n) × dx) → ℝ) k ↦
      ω (some t) (Sum.inl (), k)) := fun t ↦
    measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hmw : ∀ t i, Measurable (fun (ω : Option ℕ → ((Unit ⊕ Fin n) × dx) → ℝ) k ↦
      ω (some t) (Sum.inr i, k)) := fun t i ↦
    measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hind : ProbabilityTheory.iIndepFun
      (primitiveSlice
        (fun (ω : Option ℕ → ((Unit ⊕ Fin n) × dx) → ℝ) k ↦ ω none (Sum.inl (), k))
        (fun i ω k ↦ ω none (Sum.inr i, k))
        (fun t ω k ↦ ω (some t) (Sum.inl (), k))
        (fun t i ω k ↦ ω (some t) (Sum.inr i, k))) μ := by
    let ψ : Option ℕ → (((Unit ⊕ Fin n) × dx) → ℝ) → (dx → ℝ) × (Fin n → dx → ℝ) :=
      fun _ u ↦ (fun k ↦ u (Sum.inl (), k), fun i k ↦ u (Sum.inr i, k))
    have hψ : ∀ s, Measurable (ψ s) := fun _ ↦
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have heq : primitiveSlice
        (fun (ω : Option ℕ → ((Unit ⊕ Fin n) × dx) → ℝ) k ↦ ω none (Sum.inl (), k))
        (fun i ω k ↦ ω none (Sum.inr i, k))
        (fun t ω k ↦ ω (some t) (Sum.inl (), k))
        (fun t i ω k ↦ ω (some t) (Sum.inr i, k)) = fun s ω ↦ ψ s (ω s) := by
      funext s ω; cases s <;> rfl
    rw [heq]
    exact ProbabilityTheory.iIndepFun_infinitePi hψ
  refine ⟨hm0, hmi, hmw0, hmw, hind, ?_, fun i ↦ ?_, fun t ↦ ?_, fun t i ↦ ?_,
    fun t k ↦ ?_, fun t i k ↦ ?_⟩
  · exact memLp_pi_iff.mpr fun k ↦ (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (hmp none (Sum.inl (), k))
  · exact memLp_pi_iff.mpr fun k ↦ (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (hmp none (Sum.inr i, k))
  · exact memLp_pi_iff.mpr fun k ↦ (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (hmp (some t) (Sum.inl (), k))
  · exact memLp_pi_iff.mpr fun k ↦ (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (hmp (some t) (Sum.inr i, k))
  · change ∫ ω, id (ω (some t) (Sum.inl (), k)) ∂μ = 0
    rw [← integral_map ((hmp (some t) (Sum.inl (), k)).measurable).aemeasurable
        aestronglyMeasurable_id, (hmp (some t) (Sum.inl (), k)).map_eq]
    exact integral_id_gaussianReal
  · change ∫ ω, id (ω (some t) (Sum.inr i, k)) ∂μ = 0
    rw [← integral_map ((hmp (some t) (Sum.inr i, k)).measurable).aemeasurable
        aestronglyMeasurable_id, (hmp (some t) (Sum.inr i, k)).map_eq]
    exact integral_id_gaussianReal
end PrivateExampleHelpers

/-! ### 1. Section V Example 1 (`n = 100` followers) -/

section SectionVExample1
/-- Leader state matrix $A^0 = 1$ in Example 1. -/
def example1A0 : Matrix (Fin 1) (Fin 1) ℝ := !![1]
/-- Leader mean-field coupling matrix $D^0 = 0.05$ in Example 1. -/
noncomputable def example1D0 : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 20]
/-- Leader control matrix $B^0 = 0.3$ in Example 1. -/
noncomputable def example1B0 : Matrix (Fin 1) (Fin 1) ℝ := !![3 / 10]
/-- Follower state matrix $A = 1$ in Example 1. -/
def example1A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
/-- Follower mean-field coupling matrix $D = 0.01$ in Example 1. -/
noncomputable def example1D : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 100]
/-- Follower leader-coupling matrix $E = 0.01$ in Example 1. -/
noncomputable def example1E : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 100]
/-- Follower control matrix $B = 0.2$ in Example 1. -/
noncomputable def example1B : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 5]
/-- Leader state weight $Q^0 = 1$ in Example 1. -/
def example1Q0 : Matrix (Fin 1) (Fin 1) ℝ := !![1]
/-- Leader control weight $R^0 = 100$ in Example 1. -/
def example1R0 : Matrix (Fin 1) (Fin 1) ℝ := !![100]
/-- Follower state weight $Q = 0.1$ in Example 1. -/
noncomputable def example1Q : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 10]
/-- Leader-follower tracking weight $P = 50$ in Example 1. -/
def example1P : Matrix (Fin 1) (Fin 1) ℝ := !![50]
/-- Follower control weight $R = 50$ in Example 1. -/
def example1R : Matrix (Fin 1) (Fin 1) ℝ := !![50]
/-- Follower consensus weight $H = 1$ in Example 1. -/
def example1H : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Sample space for Section V Example 1, indexed by time slice `Option ℕ` (`none` for initial
states, `some t` for stage-`t` noises) and agent `Unit ⊕ Fin 100`. -/
abbrev Example1Sample : Type := Option ℕ → (Unit ⊕ Fin 100) → ℝ

/-- Per-agent 1D probability laws in Example 1: $x^0_1 = 30$, $x^i_1 \sim \mathrm{Unif}[0, 20]$,
$w^0_t \sim \mathcal{N}(0, 0.1)$, $w^i_t \sim \mathcal{N}(0, 0.2)$. -/
noncomputable def example1Factor (s : Option ℕ) (k : Unit ⊕ Fin 100) : Measure ℝ :=
  match s, k with
  | none, Sum.inl _ => Measure.dirac 30
  | none, Sum.inr _ => ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 20)
  | some _, Sum.inl _ => gaussianReal 0 (1 / 10 : ℝ≥0)
  | some _, Sum.inr _ => gaussianReal 0 (1 / 5 : ℝ≥0)

/-- Each per-agent factor measure in Example 1 is a probability measure. -/
lemma isProbabilityMeasure_example1Factor (s : Option ℕ) (k : Unit ⊕ Fin 100) :
    IsProbabilityMeasure (example1Factor s k) := by
  cases s <;> cases k
  · exact Measure.dirac.isProbabilityMeasure
  · exact isProbabilityMeasure_cond_Icc_zero_twenty
  · dsimp only [example1Factor]; infer_instance
  · dsimp only [example1Factor]; infer_instance

/-- Joint probability measure on `Example1Sample` realized via `Measure.infinitePi`. -/
noncomputable def example1Measure : Measure Example1Sample :=
  have _instProb : ∀ s k, IsProbabilityMeasure (example1Factor s k) :=
    isProbabilityMeasure_example1Factor
  Measure.infinitePi fun s ↦ Measure.pi (example1Factor s)

instance isProbabilityMeasure_example1Measure : IsProbabilityMeasure example1Measure := by
  have instProb : ∀ s k, IsProbabilityMeasure (example1Factor s k) :=
    isProbabilityMeasure_example1Factor
  unfold example1Measure
  infer_instance

/-- Initial leader state $x^0_1 = 30$. -/
def example1X0Init (ω : Example1Sample) (_ : Fin 1) : ℝ := ω none (Sum.inl ())
/-- Initial follower states $x^i_1 \sim \mathrm{Unif}[0, 20]$. -/
def example1XInit (i : Fin 100) (ω : Example1Sample) (_ : Fin 1) : ℝ := ω none (Sum.inr i)
/-- Leader stage noise $w^0_t \sim \mathcal{N}(0, 0.1)$. -/
def example1W0 (t : ℕ) (ω : Example1Sample) (_ : Fin 1) : ℝ := ω (some t) (Sum.inl ())
/-- Follower stage noise $w^i_t \sim \mathcal{N}(0, 0.2)$. -/
def example1W (t : ℕ) (i : Fin 100) (ω : Example1Sample) (_ : Fin 1) : ℝ :=
  ω (some t) (Sum.inr i)

/-- Verification of Assumption 1 (`IsPrimitiveNoise`) for Section V Example 1. -/
theorem example1_isPrimitiveNoise :
    IsPrimitiveNoise example1Measure example1X0Init example1XInit example1W0 example1W := by
  have instProb : ∀ s k, IsProbabilityMeasure (example1Factor s k) :=
    isProbabilityMeasure_example1Factor
  have hmp : ∀ s k, MeasurePreserving (fun ω : Example1Sample ↦ ω s k)
      example1Measure (example1Factor s k) :=
    fun s k ↦ factor_measurePreserving example1Factor s k
  have hm0 : Measurable example1X0Init :=
    measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hmi : ∀ i, Measurable (example1XInit i) := fun i ↦
    measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hmw0 : ∀ t, Measurable (example1W0 t) := fun t ↦
    measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hmw : ∀ t i, Measurable (example1W t i) := fun t i ↦
    measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hind : ProbabilityTheory.iIndepFun
      (primitiveSlice example1X0Init example1XInit example1W0 example1W) example1Measure := by
    let ψ : Option ℕ → ((Unit ⊕ Fin 100) → ℝ) → (Fin 1 → ℝ) × (Fin 100 → Fin 1 → ℝ) :=
      fun _ u ↦ (fun _ ↦ u (Sum.inl ()), fun i _ ↦ u (Sum.inr i))
    have hψ : ∀ s, Measurable (ψ s) := fun _ ↦
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have heq : primitiveSlice example1X0Init example1XInit example1W0 example1W =
        fun s ω ↦ ψ s (ω s) := by
      funext s ω; cases s <;> rfl
    rw [heq]
    exact ProbabilityTheory.iIndepFun_infinitePi hψ
  refine ⟨hm0, hmi, hmw0, hmw, hind, ?_, fun i ↦ ?_, fun t ↦ ?_, fun t i ↦ ?_,
    fun t k ↦ ?_, fun t i k ↦ ?_⟩
  · exact memLp_pi_iff.mpr fun _ ↦ memLp_id_dirac_thirty.comp_measurePreserving (hmp none _)
  · exact memLp_pi_iff.mpr fun _ ↦
      memLp_id_cond_Icc_zero_twenty.comp_measurePreserving (hmp none _)
  · exact memLp_pi_iff.mpr fun _ ↦
      (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (hmp (some t) _)
  · exact memLp_pi_iff.mpr fun _ ↦
      (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (hmp (some t) _)
  · fin_cases k
    change ∫ ω : Example1Sample, id (ω (some t) (Sum.inl ())) ∂example1Measure = 0
    rw [← integral_map ((hmp (some t) (Sum.inl ())).measurable).aemeasurable
        aestronglyMeasurable_id, (hmp (some t) (Sum.inl ())).map_eq]
    simp [example1Factor]
  · fin_cases k
    change ∫ ω : Example1Sample, id (ω (some t) (Sum.inr i)) ∂example1Measure = 0
    rw [← integral_map ((hmp (some t) (Sum.inr i)).measurable).aemeasurable
        aestronglyMeasurable_id, (hmp (some t) (Sum.inr i)).map_eq]
    simp [example1Factor]

/-- Uniform second-moment formula for Section V Example 1 noises:
$\mathbb{E}[\|w^0_t\|^2] + \frac{1}{100}\sum_{i=1}^{100} \mathbb{E}[\|w^i_t\|^2] = \frac{3}{10}$. -/
theorem example1_noise_second_moment (t : ℕ) :
    (∫ ω, example1W0 t ω ⬝ᵥ example1W0 t ω ∂example1Measure) +
      ((100 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 100,
        ∫ ω, example1W t i ω ⬝ᵥ example1W t i ω ∂example1Measure = 3 / 10 := by
  have instProb : ∀ s k, IsProbabilityMeasure (example1Factor s k) :=
    isProbabilityMeasure_example1Factor
  have hmp : ∀ s k, MeasurePreserving (fun ω : Example1Sample ↦ ω s k)
      example1Measure (example1Factor s k) :=
    fun s k ↦ factor_measurePreserving example1Factor s k
  have hw0 : ∫ ω, example1W0 t ω ⬝ᵥ example1W0 t ω ∂example1Measure = 1 / 10 := by
    have h1 : (fun ω : Example1Sample ↦ example1W0 t ω ⬝ᵥ example1W0 t ω) =
        fun ω ↦ (ω (some t) (Sum.inl ())) ^ 2 := by
      ext ω; simp [example1W0, dotProduct, sq]
    rw [h1, ← integral_map ((hmp (some t) (Sum.inl ())).measurable).aemeasurable
      (continuous_pow 2).aestronglyMeasurable, (hmp (some t) (Sum.inl ())).map_eq]
    simpa [example1Factor] using integral_sq_gaussianReal (v := (1 / 10 : ℝ≥0))
  have hwi : ∀ i : Fin 100, ∫ ω, example1W t i ω ⬝ᵥ example1W t i ω ∂example1Measure = 1 / 5 :=
    fun i ↦ by
      have h1 : (fun ω : Example1Sample ↦ example1W t i ω ⬝ᵥ example1W t i ω) =
          fun ω ↦ (ω (some t) (Sum.inr i)) ^ 2 := by
        ext ω; simp [example1W, dotProduct, sq]
      rw [h1, ← integral_map ((hmp (some t) (Sum.inr i)).measurable).aemeasurable
        (continuous_pow 2).aestronglyMeasurable, (hmp (some t) (Sum.inr i)).map_eq]
      simpa [example1Factor] using integral_sq_gaussianReal (v := (1 / 5 : ℝ≥0))
  simp_rw [hw0, hwi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Stationarity of `noiseStageTrace` in Section V Example 1. -/
theorem example1_noiseStageTrace_stationary (t : ℕ) :
    noiseStageTrace example1Measure 1 example1A0 example1D0 example1B0 example1A example1D
        example1E example1B example1Q0 example1Q example1P example1H example1R0 example1R
        example1W0 example1W t =
      noiseStageTrace example1Measure 1 example1A0 example1D0 example1B0 example1A example1D
        example1E example1B example1Q0 example1Q example1P example1H example1R0 example1R
        example1W0 example1W 0 := by
  have instProb : ∀ s k, IsProbabilityMeasure (example1Factor s k) :=
    isProbabilityMeasure_example1Factor
  have hfac : ∀ s : ℕ, example1Factor (some s) = example1Factor (some 0) := fun s ↦
    funext fun k ↦ by cases k <;> rfl
  have hslice : ∀ s : ℕ,
      MeasurePreserving (fun ω : Example1Sample ↦ ω (some s)) example1Measure
        (Measure.pi (example1Factor (some 0))) := fun s ↦ by
    have hs := _root_.measurePreserving_eval_infinitePi
      (fun a ↦ Measure.pi (example1Factor a)) (some s)
    rw [hfac s] at hs
    exact hs
  let Mbar := infBarM 1 example1A0 example1D0 example1B0 example1A example1D example1E example1B
    example1Q0 example1Q example1P example1R0 example1R
  let Mbr := infBreveM 1 example1A example1B example1Q example1P example1H example1R
  let wvec : ((Unit ⊕ Fin 100) → ℝ) → (Fin 1 ⊕ Fin 1 → ℝ) := fun u ↦
    Sum.elim (fun _ : Fin 1 ↦ u (Sum.inl ()))
      (meanField (fun j (_ : Fin 1) ↦ u (Sum.inr j)))
  let dvec : Fin 100 → ((Unit ⊕ Fin 100) → ℝ) → (Fin 1 → ℝ) := fun i u ↦
    devField (fun j (_ : Fin 1) ↦ u (Sum.inr j)) i
  let Fbar : ((Unit ⊕ Fin 100) → ℝ) → ℝ := fun u ↦ wvec u ⬝ᵥ (Mbar *ᵥ wvec u)
  let Fdev : Fin 100 → ((Unit ⊕ Fin 100) → ℝ) → ℝ := fun i u ↦ dvec i u ⬝ᵥ (Mbr *ᵥ dvec i u)
  have hwvec_cont : Continuous wvec := by
    refine continuous_pi fun k ↦ ?_
    rcases k with (k | k)
    · exact continuous_apply (Sum.inl ())
    · simp only [wvec, Sum.elim_inr, meanField_apply]
      exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_apply (Sum.inr j))
  have hdvec_cont : ∀ i, Continuous (dvec i) := fun i ↦ by
    refine continuous_pi fun _ ↦ ?_
    simp only [dvec, devField_apply]
    exact (continuous_apply (Sum.inr i)).sub
      (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_apply (Sum.inr j)))
  have hFbar_cont : Continuous Fbar := by
    simp only [Fbar, dotProduct, mulVec]
    refine continuous_finsetSum _ fun a _ ↦ ?_
    exact ((continuous_apply a).comp hwvec_cont).mul
      (continuous_finsetSum _ fun b _ ↦
        continuous_const.mul ((continuous_apply b).comp hwvec_cont))
  have hFdev_cont : ∀ i, Continuous (Fdev i) := fun i ↦ by
    simp only [Fdev, dotProduct, mulVec]
    refine continuous_finsetSum _ fun a _ ↦ ?_
    exact ((continuous_apply a).comp (hdvec_cont i)).mul
      (continuous_finsetSum _ fun b _ ↦
        continuous_const.mul ((continuous_apply b).comp (hdvec_cont i)))
  have hint_bar : ∀ s : ℕ, ∫ ω : Example1Sample, Fbar (ω (some s)) ∂example1Measure =
      ∫ u, Fbar u ∂Measure.pi (example1Factor (some 0)) := fun s ↦ by
    rw [← (hslice s).map_eq,
      integral_map (hslice s).measurable.aemeasurable hFbar_cont.aestronglyMeasurable]
  have hint_dev : ∀ s : ℕ, ∀ i : Fin 100,
      ∫ ω : Example1Sample, Fdev i (ω (some s)) ∂example1Measure =
        ∫ u, Fdev i u ∂Measure.pi (example1Factor (some 0)) := fun s i ↦ by
    rw [← (hslice s).map_eq,
      integral_map (hslice s).measurable.aemeasurable (hFdev_cont i).aestronglyMeasurable]
  have heq_bar : ∀ s : ℕ,
      (fun ω : Example1Sample ↦ Sum.elim (example1W0 s ω) (meanField (fun i ↦ example1W s i ω)) ⬝ᵥ
        (Mbar *ᵥ Sum.elim (example1W0 s ω) (meanField (fun i ↦ example1W s i ω)))) =
        fun ω ↦ Fbar (ω (some s)) := fun _ ↦ rfl
  have heq_dev : ∀ s : ℕ, ∀ i : Fin 100,
      (fun ω : Example1Sample ↦ devField (fun j ↦ example1W s j ω) i ⬝ᵥ
        (Mbr *ᵥ devField (fun j ↦ example1W s j ω) i)) =
        fun ω ↦ Fdev i (ω (some s)) := fun _ _ ↦ rfl
  rw [noiseStageTrace_def, noiseStageTrace_def]
  change (∫ ω, Sum.elim (example1W0 t ω) (meanField (fun i ↦ example1W t i ω)) ⬝ᵥ
        (Mbar *ᵥ Sum.elim (example1W0 t ω) (meanField (fun i ↦ example1W t i ω)))
        ∂example1Measure) +
      (100 : ℝ)⁻¹ * ∑ i : Fin 100, ∫ ω, devField (fun j ↦ example1W t j ω) i ⬝ᵥ
        (Mbr *ᵥ devField (fun j ↦ example1W t j ω) i) ∂example1Measure =
    (∫ ω, Sum.elim (example1W0 0 ω) (meanField (fun i ↦ example1W 0 i ω)) ⬝ᵥ
        (Mbar *ᵥ Sum.elim (example1W0 0 ω) (meanField (fun i ↦ example1W 0 i ω)))
        ∂example1Measure) +
      (100 : ℝ)⁻¹ * ∑ i : Fin 100, ∫ ω, devField (fun j ↦ example1W 0 j ω) i ⬝ᵥ
        (Mbr *ᵥ devField (fun j ↦ example1W 0 j ω) i) ∂example1Measure
  simp_rw [heq_bar, heq_dev, hint_bar, hint_dev]

private lemma example1_posDef_QPH : (example1Q + example1P + example1H).PosDef := by
  refine posDef_finOne_any ?_
  simp only [Matrix.add_apply, example1Q, example1P, example1H, Matrix.of_apply,
    Matrix.cons_val_fin_one]
  norm_num

private lemma example1_posDef_augmentedQ :
    (augmentedQ example1Q0 example1Q example1P).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr
      (isSymm_augmentedQ (isSymm_finOne_any _) (isSymm_finOne_any _) (isSymm_finOne_any _)))
    fun v hv ↦ ?_
  have hv_ne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext (i | i) <;> fin_cases i <;> [exact h.1; exact h.2]
  have hquad : v ⬝ᵥ (augmentedQ example1Q0 example1Q example1P *ᵥ v) =
      v (Sum.inl 0) ^ 2 + (1 / 10 : ℝ) * v (Sum.inr 0) ^ 2 +
        50 * (v (Sum.inl 0) - v (Sum.inr 0)) ^ 2 := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      augmentedQ_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.neg_apply, example1Q0, example1Q, example1P,
      Matrix.of_apply, Matrix.cons_val_fin_one]
    ring
  simp only [star_trivial, hquad]
  rcases hv_ne with ha | hb
  · have ha2 : 0 < v (Sum.inl 0) ^ 2 := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg (v (Sum.inr 0)), sq_nonneg (v (Sum.inl 0) - v (Sum.inr 0))]
  · have hb2 : 0 < v (Sum.inr 0) ^ 2 := sq_pos_of_ne_zero hb
    nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 0) - v (Sum.inr 0))]

/-- Verification of Assumption 2 (`IsPositiveStageWeights`) for Section V Example 1. -/
theorem example1_isPositiveStageWeights :
    IsPositiveStageWeights example1Q0 example1Q example1P example1H example1R0 example1R :=
  ⟨isSymm_finOne_any _, isSymm_finOne_any _, isSymm_finOne_any _, isSymm_finOne_any _,
    isSymm_finOne_any _, isSymm_finOne_any _, example1_posDef_QPH.posSemidef,
    example1_posDef_augmentedQ.posSemidef, posDef_finOne_any (by norm_num [example1R0]),
    posDef_finOne_any (by norm_num [example1R])⟩

/-- Verification of repaired Assumption 3 (`IsRepairedInfiniteAssumptions`) at $\beta = 1$ for
Section V Example 1. -/
theorem example1_isRepairedInfiniteAssumptions :
    IsRepairedInfiniteAssumptions 1 example1A0 example1D0 example1B0 example1A example1D
      example1E example1B example1Q0 example1Q example1P example1H := by
  rw [isRepairedInfiniteAssumptions_iff, Real.sqrt_one]
  simp only [one_smul]
  refine ⟨?_, ?_, isDetectable_of_posDef _ example1_posDef_QPH,
    isDetectable_of_posDef _ example1_posDef_augmentedQ⟩
  · refine ⟨!![(5 : ℝ)], ?_⟩
    have h0 : example1A - example1B * !![(5 : ℝ)] = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [example1A, example1B]
    rw [h0]
    exact isSchurStable_zero
  · let Binv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks !![(10 / 3 : ℝ)] 0 0 !![(5 : ℝ)]
    refine ⟨Binv * augmentedA example1A0 example1D0 example1E example1A example1D, ?_⟩
    have hmul : augmentedB example1B0 example1B * Binv = 1 := by
      rw [augmentedB_def]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [Binv, example1B0, example1B, Matrix.mul_apply]
    rw [← Matrix.mul_assoc, hmul, Matrix.one_mul, sub_self]
    exact isSchurStable_zero

/-- Verification of Theorem 1 for Section V Example 1 (`T = 80`). -/
theorem example1_finiteHorizon_optimal {g : CentralizedStrategy 100 (Fin 1) (Fin 1)}
    (hg : IsMeasurableCentralized g) :
    decentralizedFiniteCostENNReal example1Measure (fun _ ↦ example1A0) (fun _ ↦ example1D0)
        (fun _ ↦ example1B0) (fun _ ↦ example1A) (fun _ ↦ example1D) (fun _ ↦ example1E)
        (fun _ ↦ example1B) (fun _ ↦ example1Q0) (fun _ ↦ example1Q) (fun _ ↦ example1P)
        (fun _ ↦ example1H) (fun _ ↦ example1R0) (fun _ ↦ example1R) example1X0Init
        example1XInit example1W0 example1W 80
        (finiteOptimalStrategy (n := 100) (fun _ ↦ example1A0) (fun _ ↦ example1D0)
          (fun _ ↦ example1B0) (fun _ ↦ example1A) (fun _ ↦ example1D) (fun _ ↦ example1E)
          (fun _ ↦ example1B) (fun _ ↦ example1Q0) (fun _ ↦ example1Q) (fun _ ↦ example1P)
          (fun _ ↦ example1H) (fun _ ↦ example1R0) (fun _ ↦ example1R) 80) ≤
      centralizedFiniteCostENNReal example1Measure (fun _ ↦ example1A0) (fun _ ↦ example1D0)
        (fun _ ↦ example1B0) (fun _ ↦ example1A) (fun _ ↦ example1D) (fun _ ↦ example1E)
        (fun _ ↦ example1B) (fun _ ↦ example1Q0) (fun _ ↦ example1Q) (fun _ ↦ example1P)
        (fun _ ↦ example1H) (fun _ ↦ example1R0) (fun _ ↦ example1R) example1X0Init
        example1XInit example1W0 example1W 80 g :=
  finiteOptimalStrategy_le_centralized (by norm_num) (fun _ ↦ example1A0) (fun _ ↦ example1D0)
    (fun _ ↦ example1B0) (fun _ ↦ example1A) (fun _ ↦ example1D) (fun _ ↦ example1E)
    (fun _ ↦ example1B) (fun _ ↦ example1Q0) (fun _ ↦ example1Q) (fun _ ↦ example1P)
    (fun _ ↦ example1H) (fun _ ↦ example1R0) (fun _ ↦ example1R) example1_isPrimitiveNoise 80
    (fun _ _ ↦ example1_isPositiveStageWeights) hg

/-- Verification of Theorem 2 ($\beta = 1$ ergodic average-cost optimality) for Section V
Example 1. -/
theorem example1_ergodic_optimal {g : CentralizedStrategy 100 (Fin 1) (Fin 1)}
    (hg : IsMeasurableCentralized g) :
    decentralizedErgodicCostENNReal example1Measure example1A0 example1D0 example1B0 example1A
        example1D example1E example1B example1Q0 example1Q example1P example1H example1R0 example1R
        example1X0Init example1XInit example1W0 example1W
        (infOptimalStrategy (n := 100) 1 example1A0 example1D0 example1B0 example1A example1D
          example1E example1B example1Q0 example1Q example1P example1H example1R0 example1R) ≤
      centralizedErgodicCostENNReal example1Measure example1A0 example1D0 example1B0 example1A
        example1D example1E example1B example1Q0 example1Q example1P example1H example1R0 example1R
        example1X0Init example1XInit example1W0 example1W g :=
  infOptimalStrategy_ergodic_le_centralized (by norm_num) example1A0 example1D0 example1B0 example1A
    example1D example1E example1B example1Q0 example1Q example1P example1H example1R0 example1R
    example1_isPrimitiveNoise example1_isPositiveStageWeights example1_isRepairedInfiniteAssumptions
    ⟨3 / 10, fun t ↦ (example1_noise_second_moment t).le⟩ hg

/-- Exact ergodic optimal cost achieved by `infOptimalStrategy` in Section V Example 1. -/
theorem example1_ergodic_optimal_value :
    decentralizedErgodicCost example1Measure example1A0 example1D0 example1B0 example1A
        example1D example1E example1B example1Q0 example1Q example1P example1H example1R0 example1R
        example1X0Init example1XInit example1W0 example1W
        (infOptimalStrategy (n := 100) 1 example1A0 example1D0 example1B0 example1A example1D
          example1E example1B example1Q0 example1Q example1P example1H example1R0 example1R) =
      noiseStageTrace example1Measure 1 example1A0 example1D0 example1B0 example1A example1D
        example1E example1B example1Q0 example1Q example1P example1H example1R0 example1R
        example1W0 example1W 0 :=
  decentralizedErgodicCost_infOptimalStrategy_of_eq (by norm_num) example1A0 example1D0 example1B0
    example1A example1D example1E example1B example1Q0 example1Q example1P example1H example1R0
    example1R example1_isPrimitiveNoise example1_isPositiveStageWeights
    example1_isRepairedInfiniteAssumptions ⟨3 / 10, fun t ↦ (example1_noise_second_moment t).le⟩
    example1_noiseStageTrace_stationary

end SectionVExample1

/-! ### 2. Non-degenerate coupled `Fin 2` witness for Corollary 1 -/

section CoupledFin2Witness
/-- Leader state matrix in the coupled `Fin 2` witness. -/
noncomputable def coupledA0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 0, 1]
/-- Leader mean-field coupling matrix $D^0 \ne 0$ in the coupled `Fin 2` witness. -/
noncomputable def coupledD0 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 0; 1 / 8, 1 / 4]
/-- Leader control matrix $B^0 = I_2$ in the coupled `Fin 2` witness. -/
def coupledB0 : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Follower state matrix in the coupled `Fin 2` witness. -/
noncomputable def coupledA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / 3, 1]
/-- Follower mean-field coupling matrix $D \ne 0$ in the coupled `Fin 2` witness. -/
noncomputable def coupledD : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 5, 1 / 10; 0, 1 / 5]
/-- Follower leader-coupling matrix $E \ne 0$ in the coupled `Fin 2` witness. -/
noncomputable def coupledE : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / 4, 1]
/-- Follower control matrix $B = I_2$ in the coupled `Fin 2` witness. -/
def coupledB : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Leader state weight $Q^0 = I_2$ in the coupled `Fin 2` witness. -/
def coupledQ0 : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Leader control weight $R^0 = I_2$ in the coupled `Fin 2` witness. -/
def coupledR0 : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Follower state weight $Q = I_2$ in the coupled `Fin 2` witness. -/
def coupledQ : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Leader-follower tracking weight $P = I_2$ in the coupled `Fin 2` witness. -/
def coupledP : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Follower control weight $R = I_2$ in the coupled `Fin 2` witness. -/
def coupledR : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Follower consensus weight $H \ne 0$ in the coupled `Fin 2` witness. -/
def coupledH : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- Sample space for the coupled `Fin 2` witness with `n = 3` followers. -/
abbrev CoupledSample : Type := Option ℕ → ((Unit ⊕ Fin 3) × Fin 2) → ℝ

/-- Standard normal product probability measure for the coupled `Fin 2` witness. -/
noncomputable def coupledMeasure : Measure CoupledSample :=
  Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1

instance isProbabilityMeasure_coupledMeasure : IsProbabilityMeasure coupledMeasure := by
  unfold coupledMeasure
  infer_instance

/-- Initial leader state for the coupled `Fin 2` witness. -/
def coupledX0Init (ω : CoupledSample) (k : Fin 2) : ℝ := ω none (Sum.inl (), k)
/-- Initial follower states for the coupled `Fin 2` witness. -/
def coupledXInit (i : Fin 3) (ω : CoupledSample) (k : Fin 2) : ℝ := ω none (Sum.inr i, k)
/-- Leader stage noise for the coupled `Fin 2` witness. -/
def coupledW0 (t : ℕ) (ω : CoupledSample) (k : Fin 2) : ℝ := ω (some t) (Sum.inl (), k)
/-- Follower stage noise for the coupled `Fin 2` witness. -/
def coupledW (t : ℕ) (i : Fin 3) (ω : CoupledSample) (k : Fin 2) : ℝ := ω (some t) (Sum.inr i, k)

/-- Verification of Assumption 1 (`IsPrimitiveNoise`) for the coupled `Fin 2` witness. -/
theorem coupled_isPrimitiveNoise :
    IsPrimitiveNoise coupledMeasure coupledX0Init coupledXInit coupledW0 coupledW :=
  isPrimitiveNoise_infinitePi_stdNormal 3 (Fin 2)

/-- Verification of Assumption 2 (`IsPositiveStageWeights`) for the coupled `Fin 2` witness. -/
theorem coupled_isPositiveStageWeights :
    IsPositiveStageWeights coupledQ0 coupledQ coupledP coupledH coupledR0 coupledR := by
  have hH_symm : coupledH.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coupledH]
  have hQPH_symm : (coupledQ + coupledP + coupledH).IsSymm :=
    (Matrix.isSymm_one.add Matrix.isSymm_one).add hH_symm
  have hQPH_psd : (coupledQ + coupledP + coupledH).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hQPH_symm)
      fun v ↦ ?_
    have hq : v ⬝ᵥ ((coupledQ + coupledP + coupledH) *ᵥ v) =
        (v 0 + v 1) ^ 2 + 3 * v 0 ^ 2 + 3 * v 1 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, coupledQ, coupledP, coupledH]
      ring
    simp only [star_trivial, hq]
    positivity
  have haug_symm : (augmentedQ coupledQ0 coupledQ coupledP).IsSymm :=
    isSymm_augmentedQ Matrix.isSymm_one Matrix.isSymm_one Matrix.isSymm_one
  have haug_psd : (augmentedQ coupledQ0 coupledQ coupledP).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr haug_symm)
      fun v ↦ ?_
    have hq : v ⬝ᵥ (augmentedQ coupledQ0 coupledQ coupledP *ᵥ v) =
        ∑ k : Fin 2, ((v (Sum.inl k) - v (Sum.inr k)) ^ 2 +
          v (Sum.inl k) ^ 2 + v (Sum.inr k) ^ 2) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, augmentedQ_def,
        coupledQ0, coupledQ, coupledP]
      ring
    simp only [star_trivial, hq]
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  exact ⟨Matrix.isSymm_one, Matrix.isSymm_one, Matrix.isSymm_one, Matrix.isSymm_one,
    Matrix.isSymm_one, hH_symm, hQPH_psd, haug_psd, Matrix.PosDef.one, Matrix.PosDef.one⟩

/-- Verification of the gain-invertibility hypothesis of Corollary 1 at `T = 2` for the
coupled `Fin 2` witness. -/
theorem coupled_consensus_isUnit (t : ℕ) (ht : t + 1 < 2) :
    IsUnit (barGain11 (fun _ ↦ coupledA0) (fun _ ↦ coupledD0) (fun _ ↦ coupledE)
        (fun _ ↦ coupledA) (fun _ ↦ coupledD) (fun _ ↦ coupledB0) (fun _ ↦ coupledB)
        (fun _ ↦ coupledQ0) (fun _ ↦ coupledQ) (fun _ ↦ coupledP) (fun _ ↦ coupledR0)
        (fun _ ↦ coupledR) 2 t) ∧
      IsUnit (breveGain (fun _ ↦ coupledA) (fun _ ↦ coupledB) (fun _ ↦ coupledQ)
        (fun _ ↦ coupledP) (fun _ ↦ coupledH) (fun _ ↦ coupledR) 2 t) := by
  have ht0 : t = 0 := by omega
  subst ht0
  refine ⟨?_, ?_⟩
  · rw [barGain11_def, barGain_eq_paper_formula]
    have hMbar1 : barRiccati (fun _ ↦ coupledA0) (fun _ ↦ coupledD0) (fun _ ↦ coupledE)
          (fun _ ↦ coupledA) (fun _ ↦ coupledD) (fun _ ↦ coupledB0) (fun _ ↦ coupledB)
          (fun _ ↦ coupledQ0) (fun _ ↦ coupledQ) (fun _ ↦ coupledP) (fun _ ↦ coupledR0)
          (fun _ ↦ coupledR) 2 1 = augmentedQ coupledQ0 coupledQ coupledP := by
      rw [barRiccati_of_lt (ht := (by norm_num : 1 < 2)), barRiccati_self, riccatiStep_def]
      simp
    have hBb : augmentedB coupledB0 coupledB = 1 := by
      rw [augmentedB_def, coupledB0, coupledB, Matrix.fromBlocks_one]
    have hRb : augmentedR coupledR0 coupledR = 1 := by
      rw [augmentedR_def, coupledR0, coupledR, Matrix.fromBlocks_one]
    rw [hMbar1, hBb, hRb, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    let Sinv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks ((3 / 8 : ℝ) • 1) ((1 / 8 : ℝ) • 1) ((1 / 8 : ℝ) • 1) ((3 / 8 : ℝ) • 1)
    have hrinv : (augmentedQ coupledQ0 coupledQ coupledP + 1) * Sinv = 1 := by
      rw [augmentedQ_def, coupledQ0, coupledQ, coupledP]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [Sinv, Matrix.mul_apply, Fintype.sum_sum_type] <;> norm_num
    rw [Matrix.inv_eq_right_inv hrinv]
    have h11_eq : (-(Sinv * (augmentedQ coupledQ0 coupledQ coupledP *
          augmentedA coupledA0 coupledD0 coupledE coupledA coupledD))).toBlocks₁₁ =
        -((1 / 8 : ℝ) • (5 • coupledA0 - coupledE)) := by
      rw [augmentedQ_def, augmentedA_def, coupledQ0, coupledQ, coupledP]
      dsimp only [Sinv]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext i j
      simp only [Matrix.toBlocks₁₁, Matrix.neg_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_mul, Matrix.neg_mul,
        Matrix.one_mul, Matrix.smul_mul, smul_eq_mul]
      rw [nsmul_eq_mul]
      push_cast
      ring
    rw [h11_eq, Matrix.isUnit_iff_isUnit_det]
    have hdet : (-((1 / 8 : ℝ) • (5 • coupledA0 - coupledE))).det = 133 / 512 := by
      rw [Matrix.det_fin_two]
      simp [coupledA0, coupledE]
      norm_num
    rw [hdet]
    exact (by norm_num : (133 / 512 : ℝ) ≠ 0).isUnit
  · rw [breveGain_eq_paper_formula]
    have hMbr1 : breveRiccati (fun _ ↦ coupledA) (fun _ ↦ coupledB) (fun _ ↦ coupledQ)
          (fun _ ↦ coupledP) (fun _ ↦ coupledH) (fun _ ↦ coupledR) 2 1 =
        coupledQ + coupledP + coupledH := by
      rw [breveRiccati_of_lt (ht := (by norm_num : 1 < 2)), breveRiccati_self, riccatiStep_def]
      simp
    rw [hMbr1, coupledB, coupledR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hdetS : (coupledQ + coupledP + coupledH + 1).det = 24 := by
      rw [Matrix.det_fin_two]
      simp [coupledQ, coupledP, coupledH]
      norm_num
    have hdetM : (coupledQ + coupledP + coupledH).det = 15 := by
      rw [Matrix.det_fin_two]
      simp [coupledQ, coupledP, coupledH]
      norm_num
    have hdetA : coupledA.det = 1 := by
      rw [Matrix.det_fin_two]
      simp [coupledA]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_neg, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, hdetS, hdetM, hdetA]
    norm_num

/-- Verification of Corollary 1 (`consensusStrategy_le_centralized`) at `T = 2` and `n = 3`
for the coupled `Fin 2` witness. -/
theorem coupled_consensusStrategy_optimal {g : CentralizedStrategy 3 (Fin 2) (Fin 2)}
    (hg : IsMeasurableCentralized g) :
    centralizedFiniteCostENNReal coupledMeasure (fun _ ↦ coupledA0) (fun _ ↦ coupledD0)
        (fun _ ↦ coupledB0) (fun _ ↦ coupledA) (fun _ ↦ coupledD) (fun _ ↦ coupledE)
        (fun _ ↦ coupledB) (fun _ ↦ coupledQ0) (fun _ ↦ coupledQ) (fun _ ↦ coupledP)
        (fun _ ↦ coupledH) (fun _ ↦ coupledR0) (fun _ ↦ coupledR) coupledX0Init coupledXInit
        coupledW0 coupledW 2
        (consensusStrategy (n := 3) (fun _ ↦ coupledA0) (fun _ ↦ coupledD0) (fun _ ↦ coupledB0)
          (fun _ ↦ coupledA) (fun _ ↦ coupledD) (fun _ ↦ coupledE) (fun _ ↦ coupledB)
          (fun _ ↦ coupledQ0) (fun _ ↦ coupledQ) (fun _ ↦ coupledP) (fun _ ↦ coupledH)
          (fun _ ↦ coupledR0) (fun _ ↦ coupledR) 2) ≤
      centralizedFiniteCostENNReal coupledMeasure (fun _ ↦ coupledA0) (fun _ ↦ coupledD0)
        (fun _ ↦ coupledB0) (fun _ ↦ coupledA) (fun _ ↦ coupledD) (fun _ ↦ coupledE)
        (fun _ ↦ coupledB) (fun _ ↦ coupledQ0) (fun _ ↦ coupledQ) (fun _ ↦ coupledP)
        (fun _ ↦ coupledH) (fun _ ↦ coupledR0) (fun _ ↦ coupledR) coupledX0Init coupledXInit
        coupledW0 coupledW 2 g :=
  consensusStrategy_le_centralized (by norm_num) (fun _ ↦ coupledA0) (fun _ ↦ coupledD0)
    (fun _ ↦ coupledB0) (fun _ ↦ coupledA) (fun _ ↦ coupledD) (fun _ ↦ coupledE)
    (fun _ ↦ coupledB) (fun _ ↦ coupledQ0) (fun _ ↦ coupledQ) (fun _ ↦ coupledP)
    (fun _ ↦ coupledH) (fun _ ↦ coupledR0) (fun _ ↦ coupledR) coupled_isPrimitiveNoise 2
    (fun _ _ ↦ coupled_isPositiveStageWeights) coupled_consensus_isUnit hg

end CoupledFin2Witness

/-! ### 3. Section IV compiling counterexamples -/

section SectionIVCounterexamples

/-! #### Counterexample 1: literal Assumption 3 `(√β A, Q^{1/2})` vs `(√β A, (Q + P + H)^{1/2})` -/

/-- Counterexample 1 leader state matrix $A^0 = 0$. -/
def erratum1A0 : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 1 leader mean-field matrix $D^0 = 0$. -/
def erratum1D0 : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 1 leader control matrix $B^0 = 1$. -/
def erratum1B0 : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample 1 follower state matrix $A = 4$. -/
def erratum1A : Matrix (Fin 1) (Fin 1) ℝ := !![4]
/-- Counterexample 1 follower mean-field matrix $D = 0$. -/
def erratum1D : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 1 follower leader-coupling matrix $E = 0$. -/
def erratum1E : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 1 follower control matrix $B = 2$. -/
def erratum1B : Matrix (Fin 1) (Fin 1) ℝ := !![2]
/-- Counterexample 1 leader state weight $Q^0 = 1$. -/
def erratum1Q0 : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample 1 follower state weight $Q = 1$. -/
def erratum1Q : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample 1 tracking weight $P = 0$. -/
def erratum1P : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 1 consensus weight $H = -1$. -/
def erratum1H : Matrix (Fin 1) (Fin 1) ℝ := -(1 : Matrix (Fin 1) (Fin 1) ℝ)
/-- Counterexample 1 leader control weight $R^0 = 1$. -/
def erratum1R0 : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample 1 follower control weight $R = 1$. -/
def erratum1R : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Counterexample 1 satisfies Assumption 2 (`IsPositiveStageWeights`), with $Q + P + H = 0$. -/
theorem erratum1_posWeights :
    IsPositiveStageWeights erratum1Q0 erratum1Q erratum1P erratum1H erratum1R0 erratum1R := by
  have hQPH : erratum1Q + erratum1P + erratum1H = 0 := by
    simp [erratum1Q, erratum1P, erratum1H]
  have haug : augmentedQ erratum1Q0 erratum1Q erratum1P = 1 := by
    rw [augmentedQ_def, erratum1Q0, erratum1Q, erratum1P, add_zero, neg_zero, Matrix.fromBlocks_one]
  refine ⟨isSymm_finOne_any _, isSymm_finOne_any _, isSymm_finOne_any _, isSymm_finOne_any _,
    isSymm_finOne_any _, isSymm_finOne_any _, ?_, ?_, Matrix.PosDef.one, Matrix.PosDef.one⟩
  · rw [hQPH]; exact Matrix.PosSemidef.zero
  · rw [haug]; exact Matrix.PosDef.one.posSemidef

/-- Counterexample 1 satisfies literal Assumption 3 (`IsPaperInfiniteAssumptions`) at
$\beta = 1/4$. -/
theorem erratum1_paperAssumptions :
    IsPaperInfiniteAssumptions (1 / 4) erratum1A0 erratum1D0 erratum1B0 erratum1A erratum1D
      erratum1E erratum1B erratum1Q0 erratum1Q erratum1P := by
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have haug : augmentedQ erratum1Q0 erratum1Q erratum1P = 1 := by
    rw [augmentedQ_def, erratum1Q0, erratum1Q, erratum1P, add_zero, neg_zero, Matrix.fromBlocks_one]
  rw [isPaperInfiniteAssumptions_iff, hsqrt]
  refine ⟨?_, ?_, isDetectable_of_posDef _ (Matrix.PosDef.one (n := Fin 1)), ?_⟩
  · refine ⟨!![(2 : ℝ)], ?_⟩
    have h0 : (1 / 2 : ℝ) • erratum1A - ((1 / 2 : ℝ) • erratum1B) * !![(2 : ℝ)] = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [erratum1A, erratum1B]; norm_num
    rw [h0]
    exact isSchurStable_zero
  · refine ⟨Matrix.fromBlocks 0 0 0 !![(2 : ℝ)], ?_⟩
    have h0 : (1 / 2 : ℝ) • augmentedA erratum1A0 erratum1D0 erratum1E erratum1A erratum1D -
        ((1 / 2 : ℝ) • augmentedB erratum1B0 erratum1B) * Matrix.fromBlocks 0 0 0 !![(2 : ℝ)] =
        0 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [augmentedA_def, augmentedB_def, erratum1A0, erratum1D0, erratum1B0, erratum1A,
          erratum1D, erratum1E, erratum1B, Matrix.mul_apply]; norm_num
    rw [h0]
    exact isSchurStable_zero
  · rw [haug]
    exact isDetectable_of_posDef _ Matrix.PosDef.one

/-- Counterexample 1 fails repaired detectability (`IsRepairedInfiniteAssumptions`) at
$\beta = 1/4$ because $Q + P + H = 0$ renders $(\sqrt{\beta}A, (Q + P + H)^{1/2})$ undetectable. -/
theorem erratum1_not_repaired :
    ¬ IsRepairedInfiniteAssumptions (1 / 4) erratum1A0 erratum1D0 erratum1B0 erratum1A erratum1D
      erratum1E erratum1B erratum1Q0 erratum1Q erratum1P erratum1H := by
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hQPH : erratum1Q + erratum1P + erratum1H = 0 := by
    simp [erratum1Q, erratum1P, erratum1H]
  rw [isRepairedInfiniteAssumptions_iff, hsqrt, hQPH]
  intro ⟨_, _, hdet, _⟩
  open scoped MatrixOrder in
  rw [CFC.sqrt_zero, isDetectable_iff] at hdet
  obtain ⟨L, hL⟩ := hdet
  rw [Matrix.mul_zero, sub_zero] at hL
  have heq : (1 / 2 : ℝ) • erratum1A = !![(2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [erratum1A]; norm_num
  rw [heq] at hL
  exact not_isSchurStable_finOne (by norm_num) hL

/-- The zero-initialized Riccati iteration limit `infBreveM` equals `0` in Counterexample 1. -/
theorem erratum1_infBreveM_eq_zero :
    infBreveM (1 / 4) erratum1A erratum1B erratum1Q erratum1P erratum1H erratum1R = 0 := by
  have hQPH : erratum1Q + erratum1P + erratum1H = 0 := by
    simp [erratum1Q, erratum1P, erratum1H]
  rw [infBreveM_def, hQPH, show riccatiIter ((√(1 / 4 : ℝ)) • erratum1A)
    ((√(1 / 4 : ℝ)) • erratum1B) 0 erratum1R 0 = fun _ ↦ 0 from
      funext (riccatiIter_zero_eq_zero _ _ _)]
  exact Matrix.loewnerLim_eq_of_tendsto tendsto_const_nhds

/-- `0` solves the deviation ARE `IsPaperBreveARE` in Counterexample 1. -/
theorem erratum1_zero_isPaperBreveARE :
    IsPaperBreveARE (1 / 4) erratum1A erratum1B erratum1Q erratum1P erratum1H erratum1R 0 := by
  rw [isPaperBreveARE_iff]
  simp [erratum1Q, erratum1P, erratum1H]

/-- The minimal/iterated solution `infBreveM = 0` fails closed-loop Schur stability in
Counterexample 1 (closed-loop matrix equals `!![2]`). -/
theorem erratum1_infBreveM_not_stabilizing :
    ¬ (√(1 / 4 : ℝ) • (erratum1A + erratum1B * infBreveGain (1 / 4) erratum1A erratum1B
        erratum1R (infBreveM (1 / 4) erratum1A erratum1B erratum1Q erratum1P erratum1H
          erratum1R))).IsSchurStable := by
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [erratum1_infBreveM_eq_zero, infBreveGain_def, hsqrt]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have heq : (1 / 2 : ℝ) • erratum1A = !![(2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [erratum1A]; norm_num
  rw [heq]
  exact not_isSchurStable_finOne (by norm_num)

/-- `!![3]` is a second positive-semidefinite solution to `IsPaperBreveARE` in Counterexample 1. -/
theorem erratum1_three_isPaperBreveARE :
    IsPaperBreveARE (1 / 4) erratum1A erratum1B erratum1Q erratum1P erratum1H erratum1R !![3] := by
  rw [isPaperBreveARE_iff]
  have hinv : (erratum1Bᵀ * !![(3 : ℝ)] * erratum1B + (1 / 4 : ℝ)⁻¹ • erratum1R)⁻¹ =
      !![(1 / 16 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [erratum1B, erratum1R, Matrix.mul_apply]; norm_num
  rw [hinv]
  ext i j; fin_cases i; fin_cases j
  simp [erratum1A, erratum1B, erratum1Q, erratum1P, erratum1H, Matrix.mul_apply]; norm_num

/-- Unlike `infBreveM = 0`, the distinct PSD solution `!![3]` yields a Schur-stable closed-loop
matrix `!![1 / 2]` in Counterexample 1. -/
theorem erratum1_three_stabilizing :
    (!![(3 : ℝ)]).PosSemidef ∧
      (√(1 / 4 : ℝ) • (erratum1A + erratum1B * infBreveGain (1 / 4) erratum1A erratum1B
        erratum1R !![3])).IsSchurStable := by
  refine ⟨posSemidef_finOne_any (by norm_num [Matrix.of_apply, Matrix.cons_val_fin_one]), ?_⟩
  have hinv : (erratum1Bᵀ * !![(3 : ℝ)] * erratum1B + (1 / 4 : ℝ)⁻¹ • erratum1R)⁻¹ =
      !![(1 / 16 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [erratum1B, erratum1R, Matrix.mul_apply]; norm_num
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [infBreveGain_def, hinv, hsqrt]
  have hcl : (1 / 2 : ℝ) • (erratum1A + erratum1B *
        (-!![(1 / 16 : ℝ)] * erratum1Bᵀ * !![(3 : ℝ)] * erratum1A)) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp only [erratum1A, erratum1B, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.neg_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, smul_eq_mul]
    norm_num
  rw [hcl]
  exact Matrix.isSchurStable_smul_one (by norm_num)

/-! #### Counterexample 2: divergence of the unaveraged $\beta = 1$ infinite-sum objective -/

/-- Counterexample 2 leader state matrix $A^0 = 0$. -/
def erratum2A0 : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 2 leader mean-field matrix $D^0 = 0$. -/
def erratum2D0 : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 2 leader control matrix $B^0 = 1$. -/
def erratum2B0 : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample 2 follower state matrix $A = 0$. -/
def erratum2A : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 2 follower mean-field matrix $D = 0$. -/
def erratum2D : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 2 follower leader-coupling matrix $E = 0$. -/
def erratum2E : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 2 follower control matrix $B = 1$. -/
def erratum2B : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample 2 leader state weight $Q^0 = 1$. -/
def erratum2Q0 : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample 2 follower state weight $Q = 1$. -/
def erratum2Q : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample 2 tracking weight $P = 0$. -/
def erratum2P : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 2 consensus weight $H = 0$. -/
def erratum2H : Matrix (Fin 1) (Fin 1) ℝ := 0
/-- Counterexample 2 leader control weight $R^0 = 1$. -/
def erratum2R0 : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample 2 follower control weight $R = 1$. -/
def erratum2R : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Sample space for Counterexample 2 (`n = 2` followers, unit-variance Gaussian noises). -/
abbrev Erratum2Sample : Type := Option ℕ → ((Unit ⊕ Fin 2) × Fin 1) → ℝ

/-- Standard normal product probability measure for Counterexample 2. -/
noncomputable def erratum2Measure : Measure Erratum2Sample :=
  Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1

theorem erratum2Measure_def : erratum2Measure =
    Measure.infinitePi fun _ : Option ℕ ↦
      Measure.pi fun _ : (Unit ⊕ Fin 2) × Fin 1 ↦ gaussianReal 0 1 := rfl

instance isProbabilityMeasure_erratum2Measure : IsProbabilityMeasure erratum2Measure := by
  rw [erratum2Measure_def]
  infer_instance

/-- Initial leader state for Counterexample 2. -/
def erratum2X0Init (ω : Erratum2Sample) (k : Fin 1) : ℝ := ω none (Sum.inl (), k)
/-- Initial follower states for Counterexample 2. -/
def erratum2XInit (i : Fin 2) (ω : Erratum2Sample) (k : Fin 1) : ℝ := ω none (Sum.inr i, k)
/-- Leader stage noise $w^0_t \sim \mathcal{N}(0, 1)$ for Counterexample 2. -/
def erratum2W0 (t : ℕ) (ω : Erratum2Sample) (k : Fin 1) : ℝ := ω (some t) (Sum.inl (), k)
/-- Follower stage noise $w^i_t \sim \mathcal{N}(0, 1)$ for Counterexample 2. -/
def erratum2W (t : ℕ) (i : Fin 2) (ω : Erratum2Sample) (k : Fin 1) : ℝ :=
  ω (some t) (Sum.inr i, k)

/-- Verification of Assumption 1 (`IsPrimitiveNoise`) for Counterexample 2. -/
theorem erratum2_isPrimitiveNoise :
    IsPrimitiveNoise erratum2Measure erratum2X0Init erratum2XInit erratum2W0 erratum2W :=
  isPrimitiveNoise_infinitePi_stdNormal 2 (Fin 1)

/-- Verification of Assumption 2 (`IsPositiveStageWeights`) for Counterexample 2. -/
theorem erratum2_isPositiveStageWeights :
    IsPositiveStageWeights erratum2Q0 erratum2Q erratum2P erratum2H erratum2R0 erratum2R := by
  have hQPH : erratum2Q + erratum2P + erratum2H = 1 := by
    simp [erratum2Q, erratum2P, erratum2H]
  have haug : augmentedQ erratum2Q0 erratum2Q erratum2P = 1 := by
    rw [augmentedQ_def, erratum2Q0, erratum2Q, erratum2P, add_zero, neg_zero, Matrix.fromBlocks_one]
  refine ⟨Matrix.isSymm_one, Matrix.isSymm_one, Matrix.isSymm_one, Matrix.isSymm_zero,
    Matrix.isSymm_one, Matrix.isSymm_zero, ?_, ?_, Matrix.PosDef.one, Matrix.PosDef.one⟩
  · rw [hQPH]; exact Matrix.PosDef.one.posSemidef
  · rw [haug]; exact Matrix.PosDef.one.posSemidef

/-- Verification of literal Assumption 3 (`IsPaperInfiniteAssumptions`) at $\beta = 1$ for
Counterexample 2. -/
theorem erratum2_paperAssumptions :
    IsPaperInfiniteAssumptions 1 erratum2A0 erratum2D0 erratum2B0 erratum2A erratum2D
      erratum2E erratum2B erratum2Q0 erratum2Q erratum2P := by
  have hAb : augmentedA erratum2A0 erratum2D0 erratum2E erratum2A erratum2D = 0 := by
    rw [augmentedA_def, erratum2A0, erratum2D0, erratum2E, erratum2A, erratum2D, add_zero]
    exact Matrix.fromBlocks_zero
  rw [isPaperInfiniteAssumptions_iff, Real.sqrt_one, hAb, erratum2A]
  simp only [one_smul, smul_zero]
  refine ⟨isStabilizable_iff.mpr ⟨0, ?_⟩, isStabilizable_iff.mpr ⟨0, ?_⟩,
    isDetectable_iff.mpr ⟨0, ?_⟩, isDetectable_iff.mpr ⟨0, ?_⟩⟩
  · rw [Matrix.mul_zero, sub_zero]; exact isSchurStable_zero
  · rw [Matrix.mul_zero, sub_zero]; exact isSchurStable_zero
  · rw [Matrix.zero_mul, sub_zero]; exact isSchurStable_zero
  · rw [Matrix.zero_mul, sub_zero]; exact isSchurStable_zero

/-- Verification of repaired Assumption 3 (`IsRepairedInfiniteAssumptions`) at $\beta = 1$ for
Counterexample 2. -/
theorem erratum2_repairedAssumptions :
    IsRepairedInfiniteAssumptions 1 erratum2A0 erratum2D0 erratum2B0 erratum2A erratum2D
      erratum2E erratum2B erratum2Q0 erratum2Q erratum2P erratum2H := by
  have hAb : augmentedA erratum2A0 erratum2D0 erratum2E erratum2A erratum2D = 0 := by
    rw [augmentedA_def, erratum2A0, erratum2D0, erratum2E, erratum2A, erratum2D, add_zero]
    exact Matrix.fromBlocks_zero
  rw [isRepairedInfiniteAssumptions_iff, Real.sqrt_one, hAb, erratum2A]
  simp only [one_smul, smul_zero]
  refine ⟨isStabilizable_iff.mpr ⟨0, ?_⟩, isStabilizable_iff.mpr ⟨0, ?_⟩,
    isDetectable_iff.mpr ⟨0, ?_⟩, isDetectable_iff.mpr ⟨0, ?_⟩⟩
  · rw [Matrix.mul_zero, sub_zero]; exact isSchurStable_zero
  · rw [Matrix.mul_zero, sub_zero]; exact isSchurStable_zero
  · rw [Matrix.zero_mul, sub_zero]; exact isSchurStable_zero
  · rw [Matrix.zero_mul, sub_zero]; exact isSchurStable_zero

/-- For Counterexample 2 at $\beta = 1$, the unaveraged infinite-sum cost diverges to `⊤` for
every measurable centralized strategy `g`. -/
theorem erratum2_infiniteCost_eq_top (g : CentralizedStrategy 2 (Fin 1) (Fin 1))
    (hg : IsMeasurableCentralized g) :
    centralizedInfiniteCostENNReal erratum2Measure 1 erratum2A0 erratum2D0 erratum2B0 erratum2A
        erratum2D erratum2E erratum2B erratum2Q0 erratum2Q erratum2P erratum2H erratum2R0
        erratum2R erratum2X0Init erratum2XInit erratum2W0 erratum2W g = ⊤ := by
  by_contra hfin
  obtain ⟨hu, hx, hsum⟩ := memLp_and_summable_of_centralizedInfiniteCostENNReal_ne_top
    erratum2Measure 1 erratum2A0 erratum2D0 erratum2B0 erratum2A erratum2D erratum2E erratum2B
    erratum2Q0 erratum2Q erratum2P erratum2H erratum2R0 erratum2R erratum2X0Init erratum2XInit
    erratum2W0 erratum2W (hn := by norm_num) (hβ := zero_lt_one) erratum2_isPrimitiveNoise
    erratum2_isPositiveStageWeights hg hfin
  have hw0_var : ∀ t : ℕ,
      ∫ ω, erratum2W0 t ω ⬝ᵥ erratum2W0 t ω ∂erratum2Measure = 1 := fun t ↦ by
    have hmp : MeasurePreserving (fun ω : Erratum2Sample ↦ ω (some t) (Sum.inl (), 0))
        erratum2Measure (gaussianReal 0 1) :=
      factor_measurePreserving (fun _ _ ↦ gaussianReal 0 1) (some t) (Sum.inl (), 0)
    have h1 : (fun ω : Erratum2Sample ↦ erratum2W0 t ω ⬝ᵥ erratum2W0 t ω) =
        fun ω ↦ (ω (some t) (Sum.inl (), 0)) ^ 2 := by
      ext ω; simp [erratum2W0, dotProduct, sq]
    rw [h1, ← integral_map hmp.measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable, hmp.map_eq]
    simpa using integral_sq_gaussianReal (v := (1 : ℝ≥0))
  let x0s (t : ℕ) (ω : Erratum2Sample) :=
    centralizedLeaderState (fun _ ↦ erratum2A0) (fun _ ↦ erratum2D0) (fun _ ↦ erratum2B0)
      (fun _ ↦ erratum2A) (fun _ ↦ erratum2D) (fun _ ↦ erratum2E) (fun _ ↦ erratum2B)
      (erratum2X0Init ω) (fun i ↦ erratum2XInit i ω) (fun s ↦ erratum2W0 s ω)
      (fun s i ↦ erratum2W s i ω) g t
  let xs (t : ℕ) (ω : Erratum2Sample) :=
    centralizedFollowerState (fun _ ↦ erratum2A0) (fun _ ↦ erratum2D0) (fun _ ↦ erratum2B0)
      (fun _ ↦ erratum2A) (fun _ ↦ erratum2D) (fun _ ↦ erratum2E) (fun _ ↦ erratum2B)
      (erratum2X0Init ω) (fun i ↦ erratum2XInit i ω) (fun s ↦ erratum2W0 s ω)
      (fun s i ↦ erratum2W s i ω) g t
  let u0s (t : ℕ) (ω : Erratum2Sample) :=
    centralizedLeaderAction (fun _ ↦ erratum2A0) (fun _ ↦ erratum2D0) (fun _ ↦ erratum2B0)
      (fun _ ↦ erratum2A) (fun _ ↦ erratum2D) (fun _ ↦ erratum2E) (fun _ ↦ erratum2B)
      (erratum2X0Init ω) (fun i ↦ erratum2XInit i ω) (fun s ↦ erratum2W0 s ω)
      (fun s i ↦ erratum2W s i ω) g t
  let us (t : ℕ) (ω : Erratum2Sample) :=
    centralizedFollowerAction (fun _ ↦ erratum2A0) (fun _ ↦ erratum2D0) (fun _ ↦ erratum2B0)
      (fun _ ↦ erratum2A) (fun _ ↦ erratum2D) (fun _ ↦ erratum2E) (fun _ ↦ erratum2B)
      (erratum2X0Init ω) (fun i ↦ erratum2XInit i ω) (fun s ↦ erratum2W0 s ω)
      (fun s i ↦ erratum2W s i ω) g t
  have hge_one : ∀ t : ℕ, (1 : ℝ) ≤ (1 : ℝ) ^ (t + 1) * ∫ ω, stageCost erratum2Q0 erratum2Q
      erratum2P erratum2H erratum2R0 erratum2R
      (x0s (t + 1) ω) (xs (t + 1) ω) (u0s (t + 1) ω) (us (t + 1) ω) ∂erratum2Measure := by
    intro t
    have hind : ProbabilityTheory.IndepFun (u0s t) (erratum2W0 t) erratum2Measure := by
      have hind_full := indepFun_centralizedTuple_noise (fun _ ↦ erratum2A0)
        (fun _ ↦ erratum2D0) (fun _ ↦ erratum2B0) (fun _ ↦ erratum2A) (fun _ ↦ erratum2D)
        (fun _ ↦ erratum2E) (fun _ ↦ erratum2B) erratum2_isPrimitiveNoise hg t
      exact hind_full.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_fst
    have hstep : ∀ ω, x0s (t + 1) ω = u0s t ω + erratum2W0 t ω := fun ω ↦ by
      dsimp only [x0s, u0s]
      rw [centralizedLeaderState_succ, leaderStep_def, erratum2A0, erratum2D0, erratum2B0]
      simp [Matrix.zero_mulVec, Matrix.one_mulVec]
    have horth := integral_add_dotProduct_mulVec_of_indepFun (Matrix.isSymm_one (n := Fin 1))
      hind (hu t).1 (erratum2_isPrimitiveNoise.2.2.2.2.2.2.2.1 t)
      (erratum2_isPrimitiveNoise.2.2.2.2.2.2.2.2.2.1 t)
    have hx_eq : ∫ ω, x0s (t + 1) ω ⬝ᵥ x0s (t + 1) ω ∂erratum2Measure =
        (∫ ω, u0s t ω ⬝ᵥ u0s t ω ∂erratum2Measure) +
          (∫ ω, erratum2W0 t ω ⬝ᵥ erratum2W0 t ω ∂erratum2Measure) := by
      simpa only [hstep, Matrix.one_mulVec] using horth
    have hx_ge : (1 : ℝ) ≤ ∫ ω, x0s (t + 1) ω ⬝ᵥ x0s (t + 1) ω ∂erratum2Measure := by
      have hu_nn : 0 ≤ ∫ ω, u0s t ω ⬝ᵥ u0s t ω ∂erratum2Measure :=
        integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      linarith [hw0_var t]
    have hpt : ∀ ω, x0s (t + 1) ω ⬝ᵥ x0s (t + 1) ω ≤ stageCost erratum2Q0 erratum2Q erratum2P
        erratum2H erratum2R0 erratum2R (x0s (t + 1) ω) (xs (t + 1) ω) (u0s (t + 1) ω)
        (us (t + 1) ω) := fun ω ↦ by
      rw [stageCost_def, erratum2Q0, erratum2R0, erratum2Q, erratum2P, erratum2R, erratum2H,
        Matrix.one_mulVec, Matrix.one_mulVec]
      have h_u0 : 0 ≤ u0s (t + 1) ω ⬝ᵥ u0s (t + 1) ω :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have h_f : 0 ≤ ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2,
          (xs (t + 1) ω i ⬝ᵥ (1 *ᵥ xs (t + 1) ω i) +
            (xs (t + 1) ω i - x0s (t + 1) ω) ⬝ᵥ (0 *ᵥ (xs (t + 1) ω i - x0s (t + 1) ω)) +
            us (t + 1) ω i ⬝ᵥ (1 *ᵥ us (t + 1) ω i)) := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
        simp only [Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_zero, add_zero]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      have h_c : (2 * ((2 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2,
          (xs (t + 1) ω i - xs (t + 1) ω j) ⬝ᵥ (0 *ᵥ (xs (t + 1) ω i - xs (t + 1) ω j)) = 0 := by
        simp [Matrix.zero_mulVec]
      linarith
    have hint_x : Integrable (fun ω ↦ x0s (t + 1) ω ⬝ᵥ x0s (t + 1) ω) erratum2Measure := by
      dsimp only [x0s]
      simpa only [Matrix.one_mulVec] using
        integrable_dotProduct_mulVec_of_memLp (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (hx (t + 1)).1 (hx (t + 1)).1
    have hint_sc : Integrable (fun ω ↦ stageCost erratum2Q0 erratum2Q erratum2P erratum2H
        erratum2R0 erratum2R (x0s (t + 1) ω) (xs (t + 1) ω) (u0s (t + 1) ω)
        (us (t + 1) ω)) erratum2Measure :=
      integrable_stageCost_of_memLp_actions (fun _ ↦ erratum2A0) (fun _ ↦ erratum2D0)
        (fun _ ↦ erratum2B0) (fun _ ↦ erratum2A) (fun _ ↦ erratum2D) (fun _ ↦ erratum2E)
        (fun _ ↦ erratum2B) (fun _ ↦ erratum2Q0) (fun _ ↦ erratum2Q) (fun _ ↦ erratum2P)
        (fun _ ↦ erratum2H) (fun _ ↦ erratum2R0) (fun _ ↦ erratum2R) erratum2_isPrimitiveNoise
        g (t + 2) (fun s _ ↦ hu s) (t + 1) (Nat.lt_succ_self (t + 1))
    rw [one_pow, one_mul]
    exact hx_ge.trans (integral_mono hint_x hint_sc hpt)
  have hlim : Tendsto (fun t : ℕ ↦ (1 : ℝ) ^ (t + 1) * ∫ ω, stageCost erratum2Q0 erratum2Q
      erratum2P erratum2H erratum2R0 erratum2R
      (x0s (t + 1) ω) (xs (t + 1) ω) (u0s (t + 1) ω) (us (t + 1) ω) ∂erratum2Measure)
      atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hge_one)
  norm_num at hle0

/-- Corollary of `erratum2_infiniteCost_eq_top`: for Counterexample 2 at $\beta = 1$, every
measurable decentralized strategy (including `infOptimalStrategy`) has infinite unaveraged sum cost
`⊤`. -/
theorem erratum2_decentralizedInfiniteCost_eq_top (g : DecentralizedStrategy 2 (Fin 1) (Fin 1))
    (hg : IsMeasurableDecentralized g) :
    decentralizedInfiniteCostENNReal erratum2Measure 1 erratum2A0 erratum2D0 erratum2B0 erratum2A
        erratum2D erratum2E erratum2B erratum2Q0 erratum2Q erratum2P erratum2H erratum2R0
        erratum2R erratum2X0Init erratum2XInit erratum2W0 erratum2W g = ⊤ :=
  erratum2_infiniteCost_eq_top g.toCentralized hg.toCentralized

end SectionIVCounterexamples

end Papers.arxiv_2012_00239

