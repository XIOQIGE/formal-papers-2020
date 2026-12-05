module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10351.ProbHelpers
public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.Analysis.Approximation.LeshnoNetwork.UniversalApprox
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Dropout Neural Network Architectures, Concrete Classes, and Closure

Formalization of Section 2.2 (`\label{sec:dropout_neural_networks}`) and Example
`\label{example:dropout_on_input}` of `UADNNs.tex`:

* `FeedforwardArch`, `layerWeightSlice`, `layerBiasSlice`, `packNetParams`, `shallowParamEval`.
* Node-dropout (`nodeDropoutMeasure`, `nodeDropoutFilter`, `nodeDropoutNet`,
  `shallowNodeDropoutNetIn`, `shallowNodeDropoutNet`, `shallowNodeDropoutContinuousNet`,
  `IsWithoutInputDropout`, `IsWithInputDropout`).
* Dropconnect (`dropconnectMeasure`, `dropconnectFilter`, `dropconnectNet`,
  `shallowDropconnectNetIn`, `shallowDropconnectNet`, `shallowDropconnectContinuousNet`).
* `ddnnClosure`, `DropoutNet.indepFinSum` with `DropoutNet.indepFinSumProj`, wider shallow
  realizations, and `example_dropout_on_input`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2012_10351

/-! ### Auxiliary Bernoulli and Product-Measure Lemmas -/

section BernoulliAux

theorem bernoulliBoolMeasure_singleton_false (p : unitInterval) :
    bernoulliBoolMeasure p {false} = (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
  have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
  rw [hcompl, measure_compl (measurableSet_singleton true) (measure_ne_top _ _), measure_univ,
    bernoulliBoolMeasure_singleton_true, ← ENNReal.ofReal_one,
    show (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) from
      (ENNReal.ofReal_eq_coe_nnreal p.prop.1).symm,
    ← ENNReal.ofReal_sub 1 p.prop.1]
  exact ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm p).prop.1

theorem bernoulliPiMeasure_singleton {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (ω : ι → Bool) :
    bernoulliPiMeasure p {ω} = ∏ i : ι, bernoulliBoolMeasure (p i) {ω i} := by
  have hset : ({ω} : Set (ι → Bool)) = Set.univ.pi (fun i ↦ {ω i}) := by ext f; simp [funext_iff]
  rw [hset]; exact Measure.pi_pi _ _

theorem measurePreserving_bernoulliPiCongrLeft {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (p : ι' → unitInterval) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e)
      (bernoulliPiMeasure (p ∘ e)) (bernoulliPiMeasure p) :=
  measurePreserving_piCongrLeft (fun i ↦ bernoulliBoolMeasure (p i)) e

private lemma measure_filter_eq_one_pos {ι : Type*} [Fintype ι] {n : ℕ}
    (q : ι → unitInterval) (hq : ∀ i, 0 < (q i : ℝ)) (g : (ι → Bool) → Fin n → ℝ)
    (hg : ∀ ω, (∀ i, boolToReal (ω i) = 1) → g ω = 1) :
    0 < bernoulliPiMeasure q {ω | g ω = 1} :=
  lt_of_lt_of_le (bernoulliPiMeasure_all_true_pos q hq)
    (measure_mono fun ω hω ↦ hg ω fun i ↦ congrFun hω i)

end BernoulliAux

/-! ### Parameterized Feedforward Architectures and Shallow Bridge -/

section ParamFeedforward

/-- Parameter dimension of layer `j`: `d_{j+1} * d_j + d_{j+1}`. -/
abbrev layerBlockDim {L : ℕ} (dims : Fin (L + 1) → ℕ) (j : Fin L) : ℕ :=
  dims j.succ * dims j.castSucc + dims j.succ
/-- Total parameter dimension `∑ j, (d_{j+1} * d_j + d_{j+1})` of a feedforward network. -/
def netParamDim {L : ℕ} (dims : Fin (L + 1) → ℕ) : ℕ := ∑ j : Fin L, layerBlockDim dims j
theorem netParamDim_def {L : ℕ} (dims : Fin (L + 1) → ℕ) :
    netParamDim dims = ∑ j : Fin L, layerBlockDim dims j := rfl
/-- Index in `Fin (netParamDim dims)` for weight entry `(r, c)` of layer `j`. -/
def netWeightIdx {L : ℕ} (dims : Fin (L + 1) → ℕ) (j : Fin L)
    (r : Fin (dims j.succ)) (c : Fin (dims j.castSucc)) : Fin (netParamDim dims) :=
  finSigmaFinEquiv ⟨j, Fin.castAdd (dims j.succ) (finProdFinEquiv (r, c))⟩
theorem netWeightIdx_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (j : Fin L)
    (r : Fin (dims j.succ)) (c : Fin (dims j.castSucc)) :
    netWeightIdx dims j r c =
      finSigmaFinEquiv ⟨j, Fin.castAdd (dims j.succ) (finProdFinEquiv (r, c))⟩ := rfl
/-- Index in `Fin (netParamDim dims)` for bias entry `r` of layer `j`. -/
def netBiasIdx {L : ℕ} (dims : Fin (L + 1) → ℕ) (j : Fin L)
    (r : Fin (dims j.succ)) : Fin (netParamDim dims) :=
  finSigmaFinEquiv ⟨j, Fin.natAdd (dims j.succ * dims j.castSucc) r⟩
theorem netBiasIdx_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (j : Fin L)
    (r : Fin (dims j.succ)) :
    netBiasIdx dims j r =
      finSigmaFinEquiv ⟨j, Fin.natAdd (dims j.succ * dims j.castSucc) r⟩ := rfl
/-- Extract layer-`j` weight matrix `W^{(j+1)}` from flat parameter vector `w`. -/
def layerWeightSlice {L : ℕ} (dims : Fin (L + 1) → ℕ) (w : Fin (netParamDim dims) → ℝ)
    (j : Fin L) : Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ :=
  Matrix.of fun r c ↦ w (netWeightIdx dims j r c)
theorem layerWeightSlice_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (w : Fin (netParamDim dims) → ℝ)
    (j : Fin L) :
    layerWeightSlice dims w j = Matrix.of fun r c ↦ w (netWeightIdx dims j r c) := rfl
@[simp] theorem layerWeightSlice_apply {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (w : Fin (netParamDim dims) → ℝ) (j : Fin L) (r : Fin (dims j.succ))
    (c : Fin (dims j.castSucc)) :
    layerWeightSlice dims w j r c = w (netWeightIdx dims j r c) := rfl
/-- Extract layer-`j` bias vector `b^{(j+1)}` from flat parameter vector `w`. -/
noncomputable def layerBiasSlice {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (w : Fin (netParamDim dims) → ℝ) (j : Fin L) : EuclideanSpace ℝ (Fin (dims j.succ)) :=
  WithLp.toLp 2 fun r ↦ w (netBiasIdx dims j r)
theorem layerBiasSlice_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (w : Fin (netParamDim dims) → ℝ)
    (j : Fin L) :
    layerBiasSlice dims w j = WithLp.toLp 2 fun r ↦ w (netBiasIdx dims j r) := rfl
@[simp] theorem layerBiasSlice_apply {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (w : Fin (netParamDim dims) → ℝ) (j : Fin L) (r : Fin (dims j.succ)) :
    (layerBiasSlice dims w j).ofLp r = w (netBiasIdx dims j r) := rfl
/-- Helper indexing a single layer block `(j, idx)` for `packNetParams`. -/
def unpackBlockAt {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (b : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ))) :
    (p : (j : Fin L) × Fin (layerBlockDim dims j)) → ℝ
  | ⟨j, idx⟩ => Fin.addCases
      (fun rc ↦ W j (finProdFinEquiv.symm rc).1 (finProdFinEquiv.symm rc).2)
      (fun r ↦ (b j).ofLp r) idx
/-- Pack layerwise weights `W` and biases `b` into `Fin (netParamDim dims) → ℝ`. -/
def packNetParams {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (b : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ))) : Fin (netParamDim dims) → ℝ :=
  fun k ↦ unpackBlockAt dims W b (finSigmaFinEquiv.symm k)

@[simp] theorem packNetParams_weightIdx {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (b : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ)))
    (j : Fin L) (r : Fin (dims j.succ)) (c : Fin (dims j.castSucc)) :
    packNetParams dims W b (netWeightIdx dims j r c) = W j r c := by
  dsimp only [packNetParams, netWeightIdx]
  rw [Equiv.symm_apply_apply]; dsimp only [unpackBlockAt]
  rw [Fin.addCases_left, Equiv.symm_apply_apply]
@[simp] theorem packNetParams_biasIdx {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (b : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ)))
    (j : Fin L) (r : Fin (dims j.succ)) :
    packNetParams dims W b (netBiasIdx dims j r) = (b j).ofLp r := by
  dsimp only [packNetParams, netBiasIdx]
  rw [Equiv.symm_apply_apply]; dsimp only [unpackBlockAt]; rw [Fin.addCases_right]
@[simp] theorem layerWeightSlice_packNetParams {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (b : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ))) (j : Fin L) :
    layerWeightSlice dims (packNetParams dims W b) j = W j := by ext r c; simp
@[simp] theorem layerBiasSlice_packNetParams {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (b : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ))) (j : Fin L) :
    layerBiasSlice dims (packNetParams dims W b) j = b j := by ext r; simp
@[simp] theorem packNetParams_slices {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (w : Fin (netParamDim dims) → ℝ) :
    packNetParams dims (layerWeightSlice dims w) (layerBiasSlice dims w) = w := by
  ext k; dsimp only [packNetParams]; rcases h : finSigmaFinEquiv.symm k with ⟨j, idx⟩
  obtain rfl := (Equiv.symm_apply_eq finSigmaFinEquiv).mp h; dsimp only [unpackBlockAt]
  exact Fin.addCases (fun rc ↦ by
    rw [Fin.addCases_left, layerWeightSlice_apply, netWeightIdx,
      show ((finProdFinEquiv.symm rc).1, (finProdFinEquiv.symm rc).2) = finProdFinEquiv.symm rc
        from Prod.mk.eta, Equiv.apply_symm_apply])
    (fun r ↦ by rw [Fin.addCases_right, layerBiasSlice_apply, netBiasIdx]) idx
theorem layerWeightSlice_vecHadamard_packNetParams {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (w : Fin (netParamDim dims) → ℝ)
    (F : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (g : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ))) (j : Fin L) :
    layerWeightSlice dims (vecHadamard w (packNetParams dims F g)) j =
      layerWeightSlice dims w j ⊙ F j := by ext r c; simp [vecHadamard_apply]
theorem layerBiasSlice_vecHadamard_packNetParams {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (w : Fin (netParamDim dims) → ℝ)
    (F : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (g : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ))) (j : Fin L) :
    layerBiasSlice dims (vecHadamard w (packNetParams dims F g)) j =
      WithLp.toLp 2 fun r ↦ (layerBiasSlice dims w j).ofLp r * (g j).ofLp r := by
  ext r; simp [vecHadamard_apply]

private lemma packNetParams_forall {L : ℕ} {dims : Fin (L + 1) → ℕ}
    {W : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ}
    {b : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ))} (P : ℝ → Prop)
    (hW : ∀ j r c, P (W j r c)) (hb : ∀ j r, P ((b j).ofLp r)) (k : Fin (netParamDim dims)) :
    P (packNetParams dims W b k) := by
  dsimp only [packNetParams]; rcases finSigmaFinEquiv.symm k with ⟨j, idx⟩
  exact Fin.addCases (fun _ ↦ by
      dsimp only [unpackBlockAt]; rw [Fin.addCases_left]; exact hW j _ _)
    (fun r ↦ by dsimp only [unpackBlockAt]; rw [Fin.addCases_right]; exact hb j r) idx
theorem isBinaryVec_packNetParams {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (b : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ)))
    (hW : ∀ j r c, W j r c = 0 ∨ W j r c = 1) (hb : ∀ j r, (b j).ofLp r = 0 ∨ (b j).ofLp r = 1) :
    IsBinaryVec (packNetParams dims W b) :=
  fun k ↦ packNetParams_forall (fun t ↦ t = 0 ∨ t = 1) hW hb k
theorem packNetParams_eq_one_of_all_one {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (b : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ)))
    (hW : ∀ j r c, W j r c = 1) (hb : ∀ j r, (b j).ofLp r = 1) :
    packNetParams dims W b = 1 :=
  funext fun k ↦ packNetParams_forall (· = 1) hW hb k
theorem measurable_packNetParams {α : Type*} [MeasurableSpace α] {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : α → (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ)
    (b : α → (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ)))
    (hW : ∀ j r c, Measurable fun a ↦ W a j r c)
    (hb : ∀ j r, Measurable fun a ↦ (b a j).ofLp r) :
    Measurable fun a ↦ packNetParams dims (W a) (b a) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  dsimp only [packNetParams]; rcases finSigmaFinEquiv.symm k with ⟨j, idx⟩
  exact Fin.addCases
    (fun _ ↦ by dsimp only [unpackBlockAt]; simp_rw [Fin.addCases_left]; exact hW j _ _)
    (fun r ↦ by dsimp only [unpackBlockAt]; simp_rw [Fin.addCases_right]; exact hb j r) idx

/-- Feedforward neural network architecture `(L, dims, σ)` independent of weights/biases. -/
structure FeedforwardArch (d : ℕ) where
  /-- Number of layers `L ≥ 1`. -/
  L : ℕ
  /-- Positivity of the number of layers. -/
  hL : 0 < L
  /-- Width of each layer from `0` (input) to `L` (output). -/
  dims : Fin (L + 1) → ℕ
  /-- Input layer width equals `d`. -/
  h_in : dims 0 = d
  /-- Output layer width equals `1`. -/
  h_out : dims ⟨L, Nat.lt_succ_self L⟩ = 1
  /-- Activation function for each layer `j : Fin L`. -/
  σ : (j : Fin L) → ℝ → ℝ
  /-- Continuity of each layer activation function. -/
  hσ : ∀ j : Fin L, Continuous (σ j)

namespace FeedforwardArch
/-- Instantiate `arch` with explicit layerwise weight matrices `W` and bias vectors `b`. -/
noncomputable def toNetWith {d : ℕ} (arch : FeedforwardArch d)
    (W : (j : Fin arch.L) → Matrix (Fin (arch.dims j.succ)) (Fin (arch.dims j.castSucc)) ℝ)
    (b : (j : Fin arch.L) → EuclideanSpace ℝ (Fin (arch.dims j.succ))) : FeedforwardNet d where
  L := arch.L; hL := arch.hL; dims := arch.dims; h_in := arch.h_in; h_out := arch.h_out
  σ := arch.σ; hσ := arch.hσ; W := W; b := b
/-- Instantiate `arch` from a flat parameter vector `w : Fin (netParamDim arch.dims) → ℝ`. -/
noncomputable def toNet {d : ℕ} (arch : FeedforwardArch d)
    (w : Fin (netParamDim arch.dims) → ℝ) : FeedforwardNet d :=
  arch.toNetWith (layerWeightSlice arch.dims w) (layerBiasSlice arch.dims w)
theorem toNet_def {d : ℕ} (arch : FeedforwardArch d) (w : Fin (netParamDim arch.dims) → ℝ) :
    arch.toNet w = arch.toNetWith (layerWeightSlice arch.dims w) (layerBiasSlice arch.dims w) :=
  rfl
/-- Parameterized evaluation `Ψ(x, w)` of a feedforward architecture `arch`. -/
noncomputable def paramEval {d : ℕ} (arch : FeedforwardArch d)
    (x : EuclideanSpace ℝ (Fin d)) (w : Fin (netParamDim arch.dims) → ℝ) : ℝ :=
  (arch.toNet w).eval x
theorem paramEval_def {d : ℕ} (arch : FeedforwardArch d) (x : EuclideanSpace ℝ (Fin d))
    (w : Fin (netParamDim arch.dims) → ℝ) : arch.paramEval x w = (arch.toNet w).eval x := rfl
theorem continuous_paramEval {d : ℕ} (arch : FeedforwardArch d)
    (w : Fin (netParamDim arch.dims) → ℝ) : Continuous (fun x ↦ arch.paramEval x w) :=
  (arch.toNet w).continuous_eval
theorem evalLayer_toNet {d : ℕ} (arch : FeedforwardArch d) (w : Fin (netParamDim arch.dims) → ℝ)
    (j : Fin arch.L) (y : EuclideanSpace ℝ (Fin (arch.dims j.castSucc))) :
    (arch.toNet w).evalLayer j y = applyActivation (arch.σ j)
      (matVecMul (layerWeightSlice arch.dims w j) y + layerBiasSlice arch.dims w j) :=
  FeedforwardNet.evalLayer_def (arch.toNet w) j y
theorem eval_toNetWith_eq_of_eq {d : ℕ} (arch : FeedforwardArch d)
    {W₁ W₂ : (j : Fin arch.L) → Matrix (Fin (arch.dims j.succ)) (Fin (arch.dims j.castSucc)) ℝ}
    {b₁ b₂ : (j : Fin arch.L) → EuclideanSpace ℝ (Fin (arch.dims j.succ))}
    (hW : W₁ = W₂) (hb : b₁ = b₂) (x : EuclideanSpace ℝ (Fin d)) :
    (arch.toNetWith W₁ b₁).eval x = (arch.toNetWith W₂ b₂).eval x := by subst hW; subst hb; rfl
end FeedforwardArch

/-- Parameterized shallow-network evaluation via `ShallowNetwork.unflatten`. -/
noncomputable def shallowParamEval (σ : ℝ → ℝ) (d N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (w : Fin (N * d + (N + N)) → ℝ) : ℝ :=
  ShallowNetwork.eval σ (ShallowNetwork.unflatten w) x
theorem shallowParamEval_def (σ : ℝ → ℝ) (d N : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (w : Fin (N * d + (N + N)) → ℝ) :
    shallowParamEval σ d N x w = ShallowNetwork.eval σ (ShallowNetwork.unflatten w) x := rfl
@[simp] theorem shallowParamEval_flatten (σ : ℝ → ℝ) {d N : ℕ} (P : ShallowNetwork.Params d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    shallowParamEval σ d N x (ShallowNetwork.flatten P) = ShallowNetwork.eval σ P x := by
  rw [shallowParamEval_def, ShallowNetwork.unflatten_flatten]
theorem continuous_shallowParamEval {σ : ℝ → ℝ} (hσ : Continuous σ) (d N : ℕ)
    (w : Fin (N * d + (N + N)) → ℝ) : Continuous (fun x ↦ shallowParamEval σ d N x w) :=
  ShallowNetwork.continuous_eval hσ (ShallowNetwork.unflatten w)
theorem memLp_shallowParamEval {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    {d N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) {r : ℝ≥0∞} (w : Fin (N * d + (N + N)) → ℝ) :
    MemLp (fun x ↦ shallowParamEval σ d N x w) r μ :=
  ShallowNetwork.memLp_eval_of_isCompact_support
    hσ_meas hσ_loc hμ_supp (ShallowNetwork.unflatten w)

private lemma flatten_forall {d N : ℕ} {P : ShallowNetwork.Params d N} (Q : ℝ → Prop)
    (hd : ∀ i k, Q ((P.dirs i).ofLp k)) (hb : ∀ i, Q (P.biases i)) (hw : ∀ i, Q (P.weights i))
    (k : Fin (N * d + (N + N))) : Q (ShallowNetwork.flatten P k) :=
  Fin.addCases (fun _ ↦ by rw [ShallowNetwork.flatten_castAdd]; exact hd _ _)
    (Fin.addCases (fun i ↦ by rw [ShallowNetwork.flatten_natAdd_castAdd]; exact hb i)
      (fun i ↦ by rw [ShallowNetwork.flatten_natAdd_natAdd]; exact hw i)) k
private lemma isBinaryVec_flatten {d N : ℕ} {P : ShallowNetwork.Params d N}
    (hd : ∀ i k, (P.dirs i).ofLp k = 0 ∨ (P.dirs i).ofLp k = 1)
    (hb : ∀ i, P.biases i = 0 ∨ P.biases i = 1) (hw : ∀ i, P.weights i = 0 ∨ P.weights i = 1) :
    IsBinaryVec (ShallowNetwork.flatten P) :=
  fun k ↦ flatten_forall (fun t ↦ t = 0 ∨ t = 1) hd hb hw k
private lemma flatten_eq_one_of {d N : ℕ} {P : ShallowNetwork.Params d N}
    (hd : ∀ i k, (P.dirs i).ofLp k = 1) (hb : ∀ i, P.biases i = 1)
    (hw : ∀ i, P.weights i = 1) : ShallowNetwork.flatten P = 1 :=
  funext fun k ↦ flatten_forall (· = 1) hd hb hw k
private lemma measurable_flatten {α : Type*} [MeasurableSpace α] {d N : ℕ}
    (P : α → ShallowNetwork.Params d N)
    (hd : ∀ i k, Measurable fun a ↦ ((P a).dirs i).ofLp k)
    (hb : ∀ i, Measurable fun a ↦ (P a).biases i) (hw : ∀ i, Measurable fun a ↦ (P a).weights i) :
    Measurable fun a ↦ ShallowNetwork.flatten (P a) :=
  measurable_pi_iff.mpr fun k ↦ Fin.addCases
    (fun _ ↦ by simp_rw [ShallowNetwork.flatten_castAdd]; exact hd _ _)
    (Fin.addCases (fun i ↦ by simp_rw [ShallowNetwork.flatten_natAdd_castAdd]; exact hb i)
      (fun i ↦ by simp_rw [ShallowNetwork.flatten_natAdd_natAdd]; exact hw i)) k
private lemma unflatten_vecHadamard_flatten {d N : ℕ} (w : Fin (N * d + (N + N)) → ℝ)
    (Q : ShallowNetwork.Params d N) :
    ShallowNetwork.unflatten (vecHadamard w (ShallowNetwork.flatten Q)) =
      ⟨fun i ↦ (ShallowNetwork.unflatten w).weights i * Q.weights i,
       fun i ↦ WithLp.toLp 2 fun k ↦
         ((ShallowNetwork.unflatten w).dirs i).ofLp k * (Q.dirs i).ofLp k,
       fun i ↦ (ShallowNetwork.unflatten w).biases i * Q.biases i⟩ := by
  ext i k <;> simp [vecHadamard_apply]

end ParamFeedforward

/-! ### Node-Dropout Networks -/

section NodeDropout

/-- Product Bernoulli(`1 - p j`) measure on column masks `(j, c)` (`UADNNs.tex:433-443`). -/
noncomputable def nodeDropoutMeasure {d : ℕ} (arch : FeedforwardArch d)
    (p : Fin arch.L → unitInterval) :
    Measure (((j : Fin arch.L) × Fin (arch.dims j.castSucc)) → Bool) :=
  bernoulliPiMeasure fun jc ↦ unitInterval.symm (p jc.1)
instance instIsProbabilityMeasure_nodeDropoutMeasure {d : ℕ} (arch : FeedforwardArch d)
    (p : Fin arch.L → unitInterval) : IsProbabilityMeasure (nodeDropoutMeasure arch p) := by
  dsimp only [nodeDropoutMeasure]; infer_instance
/-- Diagonal matrix `D_j = diag(f_1^j, ..., f_{d_{j-1}}^j)` for layer `j`. -/
noncomputable def nodeDropoutDiag {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (ω : ((j : Fin L) × Fin (dims j.castSucc)) → Bool) (j : Fin L) :
    Matrix (Fin (dims j.castSucc)) (Fin (dims j.castSucc)) ℝ :=
  Matrix.diagonal fun c ↦ boolToReal (ω ⟨j, c⟩)
/-- Node-dropout filter vector: column masks replicated across rows, constant `1` on biases. -/
noncomputable def nodeDropoutFilter {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (ω : ((j : Fin L) × Fin (dims j.castSucc)) → Bool) : Fin (netParamDim dims) → ℝ :=
  packNetParams dims (fun j ↦ Matrix.of fun _ c ↦ boolToReal (ω ⟨j, c⟩))
    (fun _ ↦ WithLp.toLp 2 1)
theorem isBinaryVec_nodeDropoutFilter {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (ω : ((j : Fin L) × Fin (dims j.castSucc)) → Bool) :
    IsBinaryVec (nodeDropoutFilter dims ω) :=
  isBinaryVec_packNetParams dims _ _
    (fun _ _ c ↦ boolToReal_zero_or_one (ω ⟨_, c⟩)) (fun _ _ ↦ Or.inr rfl)
theorem measurable_nodeDropoutFilter {L : ℕ} (dims : Fin (L + 1) → ℕ) :
    Measurable (nodeDropoutFilter dims) :=
  measurable_packNetParams dims _ _
    (fun j _ c ↦ measurable_boolToReal.comp
      (measurable_pi_apply (⟨j, c⟩ : (j : Fin L) × Fin (dims j.castSucc))))
    (fun _ _ ↦ measurable_const)
theorem nodeDropoutMeasure_all_one_pos {d : ℕ} (arch : FeedforwardArch d)
    (p : Fin arch.L → unitInterval) (hp : ∀ j, (p j : ℝ) < 1) :
    0 < nodeDropoutMeasure arch p {ω | nodeDropoutFilter arch.dims ω = 1} := by
  dsimp only [nodeDropoutMeasure]
  refine measure_filter_eq_one_pos _ (fun jc ↦ ?_) (nodeDropoutFilter arch.dims) fun _ hω ↦
    packNetParams_eq_one_of_all_one arch.dims _ _ (fun j _ c ↦ hω ⟨j, c⟩) fun _ _ ↦ rfl
  change 0 < 1 - (p jc.1 : ℝ); linarith [hp jc.1]
theorem layerWeightSlice_nodeDropout {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (w : Fin (netParamDim dims) → ℝ)
    (ω : ((j : Fin L) × Fin (dims j.castSucc)) → Bool) (j : Fin L) :
    layerWeightSlice dims (vecHadamard w (nodeDropoutFilter dims ω)) j =
      layerWeightSlice dims w j * nodeDropoutDiag dims ω j := by
  dsimp only [nodeDropoutFilter]; rw [layerWeightSlice_vecHadamard_packNetParams]
  ext r c; rw [Matrix.hadamard_apply, Matrix.of_apply, nodeDropoutDiag, Matrix.mul_diagonal]
theorem layerBiasSlice_nodeDropout {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (w : Fin (netParamDim dims) → ℝ)
    (ω : ((j : Fin L) × Fin (dims j.castSucc)) → Bool) (j : Fin L) :
    layerBiasSlice dims (vecHadamard w (nodeDropoutFilter dims ω)) j =
      layerBiasSlice dims w j := by
  dsimp only [nodeDropoutFilter]; rw [layerBiasSlice_vecHadamard_packNetParams]; ext r; simp
/-- Layerwise equation (437–439) for node-dropout. -/
theorem nodeDropout_evalLayer_eq {d : ℕ} (arch : FeedforwardArch d)
    (w : Fin (netParamDim arch.dims) → ℝ)
    (ω : ((j : Fin arch.L) × Fin (arch.dims j.castSucc)) → Bool)
    (j : Fin arch.L) (y : EuclideanSpace ℝ (Fin (arch.dims j.castSucc))) :
    (arch.toNet (vecHadamard w (nodeDropoutFilter arch.dims ω))).evalLayer j y =
      applyActivation (arch.σ j)
        (matVecMul (layerWeightSlice arch.dims w j * nodeDropoutDiag arch.dims ω j) y +
          layerBiasSlice arch.dims w j) := by
  rw [FeedforwardArch.evalLayer_toNet, layerWeightSlice_nodeDropout, layerBiasSlice_nodeDropout]
/-- Full-network evaluation identity for node-dropout. -/
theorem nodeDropout_eval_eq {d : ℕ} (arch : FeedforwardArch d)
    (w : Fin (netParamDim arch.dims) → ℝ)
    (ω : ((j : Fin arch.L) × Fin (arch.dims j.castSucc)) → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    arch.paramEval x (vecHadamard w (nodeDropoutFilter arch.dims ω)) =
      (arch.toNetWith (fun j ↦ layerWeightSlice arch.dims w j * nodeDropoutDiag arch.dims ω j)
        (layerBiasSlice arch.dims w)).eval x :=
  arch.eval_toNetWith_eq_of_eq (funext fun j ↦ layerWeightSlice_nodeDropout arch.dims w ω j)
    (funext fun j ↦ layerBiasSlice_nodeDropout arch.dims w ω j) x
/-- Node-dropout `DropoutNet` over `continuousSubmodule d` for a deep architecture `arch`. -/
noncomputable def nodeDropoutNet {d : ℕ} (arch : FeedforwardArch d)
    (p : Fin arch.L → unitInterval) (hp : ∀ j, (p j : ℝ) < 1) :
    DropoutNet d (continuousSubmodule d) where
  n := netParamDim arch.dims; Ψ := arch.paramEval; mem_F w := arch.continuous_paramEval w
  Ω := ((j : Fin arch.L) × Fin (arch.dims j.castSucc)) → Bool; P := nodeDropoutMeasure arch p
  f := nodeDropoutFilter arch.dims; hf_meas := measurable_nodeDropoutFilter arch.dims
  hf_val := isBinaryVec_nodeDropoutFilter arch.dims
  hf_pos := nodeDropoutMeasure_all_one_pos arch p hp
/-- Node-dropout *without* dropout on the inputs (`p^1 = 0`). -/
def IsWithoutInputDropout {L : ℕ} (hL : 0 < L) (p : Fin L → unitInterval) : Prop := p ⟨0, hL⟩ = 0
/-- Node-dropout *with* dropout on the inputs (`p^1 > 0`). -/
def IsWithInputDropout {L : ℕ} (hL : 0 < L) (p : Fin L → unitInterval) : Prop :=
  0 < (p ⟨0, hL⟩ : ℝ)
/-- Shallow node-dropout filter (`p¹ = 0, p² = p`, output bias `0`). -/
noncomputable def shallowNodeDropoutFilter (d N : ℕ) (ω : Fin N → Bool) :
    Fin (N * d + (N + N)) → ℝ :=
  ShallowNetwork.flatten
    ⟨fun i ↦ boolToReal (ω i), fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ 1⟩
theorem isBinaryVec_shallowNodeDropoutFilter (d N : ℕ) (ω : Fin N → Bool) :
    IsBinaryVec (shallowNodeDropoutFilter d N ω) :=
  isBinaryVec_flatten (fun _ _ ↦ Or.inr rfl) (fun _ ↦ Or.inr rfl)
    (fun _ ↦ boolToReal_zero_or_one _)
theorem measurable_shallowNodeDropoutFilter (d N : ℕ) :
    Measurable (shallowNodeDropoutFilter d N) :=
  measurable_flatten _ (fun _ _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun i ↦ measurable_boolToReal.comp (measurable_pi_apply i))
theorem shallowNodeDropout_eval_eq (σ : ℝ → ℝ) (d N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (w : Fin (N * d + (N + N)) → ℝ) (ω : Fin N → Bool) :
    shallowParamEval σ d N x (vecHadamard w (shallowNodeDropoutFilter d N ω)) =
      ∑ i : Fin N, ((ShallowNetwork.unflatten w).weights i * boolToReal (ω i)) *
        ShallowNetwork.ridgeAtom σ ((ShallowNetwork.unflatten w).dirs i)
          ((ShallowNetwork.unflatten w).biases i) x := by
  rw [shallowParamEval_def, shallowNodeDropoutFilter, unflatten_vecHadamard_flatten,
    ShallowNetwork.eval_def]
  dsimp only; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (ShallowNetwork.unflatten w).biases i * 1 = (ShallowNetwork.unflatten w).biases i from
    mul_one _, show (WithLp.toLp 2 fun k ↦ ((ShallowNetwork.unflatten w).dirs i).ofLp k * 1) =
    (ShallowNetwork.unflatten w).dirs i from by ext k; exact mul_one _]
theorem shallowNodeDropout_all_one_pos (d N : ℕ) (p : unitInterval) (hp : (p : ℝ) < 1) :
    0 < bernoulliPiMeasure (fun _ : Fin N ↦ unitInterval.symm p)
      {ω | shallowNodeDropoutFilter d N ω = 1} :=
  measure_filter_eq_one_pos _ (fun _ ↦ by change 0 < 1 - (p : ℝ); linarith)
    (shallowNodeDropoutFilter d N) fun _ hω ↦ flatten_eq_one_of (fun _ _ ↦ rfl) (fun _ ↦ rfl) hω
/-- Shallow 1-hidden-layer node-dropout network (`p¹ = 0, p² = p`, output bias `0`) over `F`. -/
noncomputable def shallowNodeDropoutNetIn (σ : ℝ → ℝ) {d : ℕ}
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) (N : ℕ)
    (hmem : ∀ w : Fin (N * d + (N + N)) → ℝ, (fun x ↦ shallowParamEval σ d N x w) ∈ F)
    (p : unitInterval) (hp : (p : ℝ) < 1) : DropoutNet d F where
  n := N * d + (N + N); Ψ := shallowParamEval σ d N; mem_F := hmem; Ω := Fin N → Bool
  P := bernoulliPiMeasure fun _ : Fin N ↦ unitInterval.symm p; f := shallowNodeDropoutFilter d N
  hf_meas := measurable_shallowNodeDropoutFilter d N
  hf_val := isBinaryVec_shallowNodeDropoutFilter d N
  hf_pos := shallowNodeDropout_all_one_pos d N p hp
/-- Shallow node-dropout network in `memLpSubmodule r μ`. -/
noncomputable def shallowNodeDropoutNet (σ : ℝ → ℝ) (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) (r : ℝ≥0∞) (N : ℕ) (p : unitInterval) (hp : (p : ℝ) < 1) :
    DropoutNet d (memLpSubmodule r μ) :=
  shallowNodeDropoutNetIn σ (memLpSubmodule r μ) N
    (fun w ↦ memLp_shallowParamEval hσ_meas hσ_loc hμ_supp w) p hp
/-- Shallow node-dropout network in `continuousSubmodule d`. -/
noncomputable def shallowNodeDropoutContinuousNet (σ : ℝ → ℝ) (hσ : Continuous σ)
    (d N : ℕ) (p : unitInterval) (hp : (p : ℝ) < 1) : DropoutNet d (continuousSubmodule d) :=
  shallowNodeDropoutNetIn σ (continuousSubmodule d) N
    (fun w ↦ continuous_shallowParamEval hσ d N w) p hp

end NodeDropout

/-! ### Dropconnect Networks -/

section Dropconnect

/-- Product Bernoulli(`1 - p`) measure on weight-matrix entries `(j, r, c)`. -/
noncomputable def dropconnectMeasure {d : ℕ} (arch : FeedforwardArch d) (p : unitInterval) :
    Measure (((j : Fin arch.L) × Fin (arch.dims j.succ) × Fin (arch.dims j.castSucc)) → Bool) :=
  bernoulliPiMeasure fun _ ↦ unitInterval.symm p
theorem dropconnectMeasure_def {d : ℕ} (arch : FeedforwardArch d) (p : unitInterval) :
    dropconnectMeasure arch p = bernoulliPiMeasure fun _ ↦ unitInterval.symm p := rfl
instance instIsProbabilityMeasure_dropconnectMeasure {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) : IsProbabilityMeasure (dropconnectMeasure arch p) := by
  dsimp only [dropconnectMeasure]; infer_instance
/-- Random binary weight-filter matrices `F^{(j)}` for dropconnect. -/
noncomputable def dropconnectMat {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (ω : ((j : Fin L) × Fin (dims j.succ) × Fin (dims j.castSucc)) → Bool) (j : Fin L) :
    Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ :=
  Matrix.of fun r c ↦ boolToReal (ω ⟨j, r, c⟩)
theorem dropconnectMat_def {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (ω : ((j : Fin L) × Fin (dims j.succ) × Fin (dims j.castSucc)) → Bool) (j : Fin L) :
    dropconnectMat dims ω j = Matrix.of fun r c ↦ boolToReal (ω ⟨j, r, c⟩) := rfl
@[simp] theorem dropconnectMat_apply {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (ω : ((j : Fin L) × Fin (dims j.succ) × Fin (dims j.castSucc)) → Bool) (j : Fin L)
    (r : Fin (dims j.succ)) (c : Fin (dims j.castSucc)) :
    dropconnectMat dims ω j r c = boolToReal (ω ⟨j, r, c⟩) := rfl
/-- Dropconnect filter vector: independent binary filters on weights, constant `1` on biases. -/
noncomputable def dropconnectFilter {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (ω : ((j : Fin L) × Fin (dims j.succ) × Fin (dims j.castSucc)) → Bool) :
    Fin (netParamDim dims) → ℝ :=
  packNetParams dims (dropconnectMat dims ω) (fun _ ↦ WithLp.toLp 2 1)
theorem dropconnectFilter_def {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (ω : ((j : Fin L) × Fin (dims j.succ) × Fin (dims j.castSucc)) → Bool) :
    dropconnectFilter dims ω =
      packNetParams dims (dropconnectMat dims ω) (fun _ ↦ WithLp.toLp 2 1) := rfl
theorem isBinaryVec_dropconnectFilter {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (ω : ((j : Fin L) × Fin (dims j.succ) × Fin (dims j.castSucc)) → Bool) :
    IsBinaryVec (dropconnectFilter dims ω) :=
  isBinaryVec_packNetParams dims _ _
    (fun j r c ↦ boolToReal_zero_or_one (ω ⟨j, r, c⟩)) (fun _ _ ↦ Or.inr rfl)
theorem measurable_dropconnectFilter {L : ℕ} (dims : Fin (L + 1) → ℕ) :
    Measurable (dropconnectFilter dims) :=
  measurable_packNetParams dims _ _
    (fun j r c ↦ measurable_boolToReal.comp (measurable_pi_apply
      (⟨j, r, c⟩ : (j : Fin L) × Fin (dims j.succ) × Fin (dims j.castSucc))))
    (fun _ _ ↦ measurable_const)
theorem dropconnectMeasure_all_one_pos {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    0 < dropconnectMeasure arch p {ω | dropconnectFilter arch.dims ω = 1} := by
  dsimp only [dropconnectMeasure]
  refine measure_filter_eq_one_pos _ (fun _ ↦ by change 0 < 1 - (p : ℝ); linarith)
    (dropconnectFilter arch.dims) fun _ hω ↦
    packNetParams_eq_one_of_all_one arch.dims _ _ (fun j r c ↦ hω ⟨j, r, c⟩) fun _ _ ↦ rfl
theorem layerWeightSlice_dropconnect {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (w : Fin (netParamDim dims) → ℝ)
    (ω : ((j : Fin L) × Fin (dims j.succ) × Fin (dims j.castSucc)) → Bool) (j : Fin L) :
    layerWeightSlice dims (vecHadamard w (dropconnectFilter dims ω)) j =
      layerWeightSlice dims w j ⊙ dropconnectMat dims ω j :=
  layerWeightSlice_vecHadamard_packNetParams dims w (dropconnectMat dims ω) _ j
theorem layerBiasSlice_dropconnect {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (w : Fin (netParamDim dims) → ℝ)
    (ω : ((j : Fin L) × Fin (dims j.succ) × Fin (dims j.castSucc)) → Bool) (j : Fin L) :
    layerBiasSlice dims (vecHadamard w (dropconnectFilter dims ω)) j =
      layerBiasSlice dims w j := by
  dsimp only [dropconnectFilter]; rw [layerBiasSlice_vecHadamard_packNetParams]; ext r; simp
/-- Layerwise equation (452–454) for dropconnect. -/
theorem dropconnect_evalLayer_eq {d : ℕ} (arch : FeedforwardArch d)
    (w : Fin (netParamDim arch.dims) → ℝ)
    (ω : ((j : Fin arch.L) × Fin (arch.dims j.succ) × Fin (arch.dims j.castSucc)) → Bool)
    (j : Fin arch.L) (y : EuclideanSpace ℝ (Fin (arch.dims j.castSucc))) :
    (arch.toNet (vecHadamard w (dropconnectFilter arch.dims ω))).evalLayer j y =
      applyActivation (arch.σ j)
        (matVecMul (layerWeightSlice arch.dims w j ⊙ dropconnectMat arch.dims ω j) y +
          layerBiasSlice arch.dims w j) := by
  rw [FeedforwardArch.evalLayer_toNet, layerWeightSlice_dropconnect, layerBiasSlice_dropconnect]
/-- Full-network evaluation identity for dropconnect. -/
theorem dropconnect_eval_eq {d : ℕ} (arch : FeedforwardArch d)
    (w : Fin (netParamDim arch.dims) → ℝ)
    (ω : ((j : Fin arch.L) × Fin (arch.dims j.succ) × Fin (arch.dims j.castSucc)) → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    arch.paramEval x (vecHadamard w (dropconnectFilter arch.dims ω)) =
      (arch.toNetWith (fun j ↦ layerWeightSlice arch.dims w j ⊙ dropconnectMat arch.dims ω j)
        (layerBiasSlice arch.dims w)).eval x :=
  arch.eval_toNetWith_eq_of_eq (funext fun j ↦ layerWeightSlice_dropconnect arch.dims w ω j)
    (funext fun j ↦ layerBiasSlice_dropconnect arch.dims w ω j) x
/-- Dropconnect `DropoutNet` over `continuousSubmodule d` for a deep architecture `arch`. -/
noncomputable def dropconnectNet {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    DropoutNet d (continuousSubmodule d) where
  n := netParamDim arch.dims; Ψ := arch.paramEval; mem_F w := arch.continuous_paramEval w
  Ω := ((j : Fin arch.L) × Fin (arch.dims j.succ) × Fin (arch.dims j.castSucc)) → Bool
  P := dropconnectMeasure arch p; f := dropconnectFilter arch.dims
  hf_meas := measurable_dropconnectFilter arch.dims
  hf_val := isBinaryVec_dropconnectFilter arch.dims
  hf_pos := dropconnectMeasure_all_one_pos arch p hp
@[simp] theorem dropconnectNet_n {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    (dropconnectNet arch p hp).n = netParamDim arch.dims := rfl
@[simp] theorem dropconnectNet_Psi {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    (dropconnectNet arch p hp).Ψ = arch.paramEval := rfl
@[simp] theorem dropconnectNet_Omega {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    (dropconnectNet arch p hp).Ω =
      (((j : Fin arch.L) × Fin (arch.dims j.succ) × Fin (arch.dims j.castSucc)) → Bool) := rfl
@[simp] theorem dropconnectNet_P {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    (dropconnectNet arch p hp).P = dropconnectMeasure arch p := rfl
@[simp] theorem dropconnectNet_f {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    (dropconnectNet arch p hp).f = dropconnectFilter arch.dims := rfl
/-- Shallow dropconnect filter: i.i.d. Bernoulli(`1 - p`) on `dirs`/`weights`, `1` on biases. -/
noncomputable def shallowDropconnectFilter (d N : ℕ)
    (ω : ((Fin N × Fin d) ⊕ Fin N) → Bool) : Fin (N * d + (N + N)) → ℝ :=
  ShallowNetwork.flatten
    ⟨fun i ↦ boolToReal (ω (Sum.inr i)),
      fun i ↦ WithLp.toLp 2 (fun k ↦ boolToReal (ω (Sum.inl (i, k)))), fun _ ↦ 1⟩
theorem isBinaryVec_shallowDropconnectFilter (d N : ℕ)
    (ω : ((Fin N × Fin d) ⊕ Fin N) → Bool) : IsBinaryVec (shallowDropconnectFilter d N ω) :=
  isBinaryVec_flatten (fun _ _ ↦ boolToReal_zero_or_one _) (fun _ ↦ Or.inr rfl)
    (fun _ ↦ boolToReal_zero_or_one _)
theorem measurable_shallowDropconnectFilter (d N : ℕ) :
    Measurable (shallowDropconnectFilter d N) :=
  measurable_flatten _ (fun _ _ ↦ measurable_boolToReal.comp (measurable_pi_apply _))
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_boolToReal.comp (measurable_pi_apply _))
theorem shallowDropconnect_eval_eq (σ : ℝ → ℝ) (d N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (w : Fin (N * d + (N + N)) → ℝ)
    (ω : ((Fin N × Fin d) ⊕ Fin N) → Bool) :
    shallowParamEval σ d N x (vecHadamard w (shallowDropconnectFilter d N ω)) =
      ∑ i : Fin N, ((ShallowNetwork.unflatten w).weights i * boolToReal (ω (Sum.inr i))) *
        ShallowNetwork.ridgeAtom σ
          (WithLp.toLp 2 fun k ↦
            ((ShallowNetwork.unflatten w).dirs i).ofLp k * boolToReal (ω (Sum.inl (i, k))))
          ((ShallowNetwork.unflatten w).biases i) x := by
  rw [shallowParamEval_def, shallowDropconnectFilter, unflatten_vecHadamard_flatten,
    ShallowNetwork.eval_def]
  dsimp only; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_one]
theorem shallowDropconnect_all_one_pos (d N : ℕ) (p : unitInterval) (hp : (p : ℝ) < 1) :
    0 < bernoulliPiMeasure (fun _ : (Fin N × Fin d) ⊕ Fin N ↦ unitInterval.symm p)
      {ω | shallowDropconnectFilter d N ω = 1} :=
  measure_filter_eq_one_pos _ (fun _ ↦ by change 0 < 1 - (p : ℝ); linarith)
    (shallowDropconnectFilter d N) fun _ hω ↦
    flatten_eq_one_of (fun _ _ ↦ hω _) (fun _ ↦ rfl) fun _ ↦ hω _
/-- Shallow 1-hidden-layer dropconnect network over any function submodule `F`. -/
noncomputable def shallowDropconnectNetIn (σ : ℝ → ℝ) {d : ℕ}
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) (N : ℕ)
    (hmem : ∀ w : Fin (N * d + (N + N)) → ℝ, (fun x ↦ shallowParamEval σ d N x w) ∈ F)
    (p : unitInterval) (hp : (p : ℝ) < 1) : DropoutNet d F where
  n := N * d + (N + N); Ψ := shallowParamEval σ d N; mem_F := hmem
  Ω := ((Fin N × Fin d) ⊕ Fin N) → Bool; P := bernoulliPiMeasure fun _ ↦ unitInterval.symm p
  f := shallowDropconnectFilter d N; hf_meas := measurable_shallowDropconnectFilter d N
  hf_val := isBinaryVec_shallowDropconnectFilter d N
  hf_pos := shallowDropconnect_all_one_pos d N p hp
/-- Shallow dropconnect network in `memLpSubmodule r μ`. -/
noncomputable def shallowDropconnectNet (σ : ℝ → ℝ) (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) (r : ℝ≥0∞) (N : ℕ) (p : unitInterval) (hp : (p : ℝ) < 1) :
    DropoutNet d (memLpSubmodule r μ) :=
  shallowDropconnectNetIn σ (memLpSubmodule r μ) N
    (fun w ↦ memLp_shallowParamEval hσ_meas hσ_loc hμ_supp w) p hp
/-- Shallow dropconnect network in `continuousSubmodule d`. -/
noncomputable def shallowDropconnectContinuousNet (σ : ℝ → ℝ) (hσ : Continuous σ)
    (d N : ℕ) (p : unitInterval) (hp : (p : ℝ) < 1) : DropoutNet d (continuousSubmodule d) :=
  shallowDropconnectNetIn σ (continuousSubmodule d) N
    (fun w ↦ continuous_shallowParamEval hσ d N w) p hp

end Dropconnect

/-! ### `DDNNClass` Closure, Finite Independent Combinations, and Input-Dropout Counterexample -/

section DDNNClosure

/-- Inductive membership predicate generating the smallest `DDNNClass` containing `base`. -/
inductive DDNNClosureMem {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (base : DropoutNet d F → Prop) : DropoutNet d F → Prop
  | of_base {net : DropoutNet d F} : base net → DDNNClosureMem base net
  | indepLinearComb {a b : ℝ} {net₁ net₂ : DropoutNet d F} :
      DDNNClosureMem base net₁ → DDNNClosureMem base net₂ →
      DDNNClosureMem base (DropoutNet.indepLinearComb a b net₁ net₂)

/-- Smallest `DDNNClass` generated by a base predicate `base` of dropout neural networks. -/
def ddnnClosure {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (base : DropoutNet d F → Prop) : DDNNClass d F where
  mem := DDNNClosureMem base
  indepLinearComb_mem h₁ h₂ := DDNNClosureMem.indepLinearComb h₁ h₂

@[simp] theorem mem_ddnnClosure_iff {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (base : DropoutNet d F → Prop) (net : DropoutNet d F) :
    (ddnnClosure base).mem net ↔ DDNNClosureMem base net := Iff.rfl
theorem mem_ddnnClosure_of_base {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {base : DropoutNet d F → Prop} {net : DropoutNet d F} (h : base net) :
    (ddnnClosure base).mem net := DDNNClosureMem.of_base h

namespace DropoutNet

/-- Nonempty finite linear independent combination of `K + 1` dropout networks. -/
noncomputable def indepFinSum {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} :
    (K : ℕ) → (Fin (K + 1) → ℝ) → (Fin (K + 1) → DropoutNet d F) → DropoutNet d F
  | 0, a, nets => indepLinearComb (a 0) 0 (nets 0) (nets 0)
  | K + 1, a, nets =>
    indepLinearComb 1 (a (Fin.last (K + 1)))
      (indepFinSum K (fun i ↦ a i.castSucc) (fun i ↦ nets i.castSucc))
      (nets (Fin.last (K + 1)))

/-- Concatenated parameter vector for `indepFinSum`. -/
noncomputable def indepFinSumParams {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} :
    (K : ℕ) → (a : Fin (K + 1) → ℝ) → (nets : Fin (K + 1) → DropoutNet d F) →
    ((i : Fin (K + 1)) → Fin (nets i).n → ℝ) → Fin (indepFinSum K a nets).n → ℝ
  | 0, _, _, v => Fin.append (v 0) 0
  | K + 1, a, nets, v =>
    Fin.append (indepFinSumParams K (fun i ↦ a i.castSucc) (fun i ↦ nets i.castSucc)
      (fun i ↦ v i.castSucc)) (v (Fin.last (K + 1)))

/-- Projection from `(indepFinSum K a nets).Ω` to the product space `∀ i, (nets i).Ω`. -/
def indepFinSumProj {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} :
    (K : ℕ) → (a : Fin (K + 1) → ℝ) → (nets : Fin (K + 1) → DropoutNet d F) →
    (indepFinSum K a nets).Ω → (i : Fin (K + 1)) → (nets i).Ω
  | 0, _, _, ω => fun i ↦ (Fin.eq_zero i).symm ▸ ω.1
  | K + 1, a, nets, ω =>
    Fin.lastCases ω.2 (indepFinSumProj K (fun i ↦ a i.castSucc) (fun i ↦ nets i.castSucc) ω.1)

theorem mem_indepFinSum {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (C : DDNNClass d F) (K : ℕ) (a : Fin (K + 1) → ℝ) (nets : Fin (K + 1) → DropoutNet d F)
    (h : ∀ i, C.mem (nets i)) : C.mem (indepFinSum K a nets) := by
  induction K with
  | zero => exact C.indepLinearComb_mem (h 0) (h 0)
  | succ K ih =>
    exact C.indepLinearComb_mem (ih _ _ fun i ↦ h i.castSucc) (h (Fin.last (K + 1)))

theorem mem_ddnnClosure_indepFinSum {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (base : DropoutNet d F → Prop) (K : ℕ) (a : Fin (K + 1) → ℝ)
    (nets : Fin (K + 1) → DropoutNet d F) (h : ∀ i, base (nets i)) :
    (ddnnClosure base).mem (indepFinSum K a nets) :=
  mem_indepFinSum (ddnnClosure base) K a nets fun i ↦ mem_ddnnClosure_of_base (h i)

private lemma evalRandom_indepLinearComb {d : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (a b : ℝ)
    (net₁ net₂ : DropoutNet d F) (w₁ : Fin net₁.n → ℝ) (w₂ : Fin net₂.n → ℝ)
    (ω : net₁.Ω × net₂.Ω) :
    (indepLinearComb a b net₁ net₂).evalRandom (Fin.append w₁ w₂) ω =
      a • net₁.evalRandom w₁ ω.1 + b • net₂.evalRandom w₂ ω.2 := by
  ext x
  let wf : Fin (net₁.n + net₂.n) → ℝ :=
    vecHadamard (Fin.append w₁ w₂) ((indepLinearComb a b net₁ net₂).f ω)
  have h0 : ((indepLinearComb a b net₁ net₂).evalRandom (Fin.append w₁ w₂) ω :
      EuclideanSpace ℝ (Fin d) → ℝ) x = (indepLinearComb a b net₁ net₂).Ψ x wf := rfl
  have hΨ := indepLinearComb_eval a b net₁ net₂ x wf
  rw [h0, hΨ,
    show (fun i ↦ wf (Fin.castAdd net₂.n i)) = vecHadamard w₁ (net₁.f ω.1) from
      funext fun i ↦ by simp [wf, vecHadamard_apply],
    show (fun j ↦ wf (Fin.natAdd net₁.n j)) = vecHadamard w₂ (net₂.f ω.2) from
      funext fun j ↦ by simp [wf, vecHadamard_apply]]; rfl

theorem evalRandom_indepFinSum {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} :
    ∀ (K : ℕ) (a : Fin (K + 1) → ℝ) (nets : Fin (K + 1) → DropoutNet d F)
      (v : (i : Fin (K + 1)) → Fin (nets i).n → ℝ) (ω : (indepFinSum K a nets).Ω),
      (indepFinSum K a nets).evalRandom (indepFinSumParams K a nets v) ω =
        ∑ i : Fin (K + 1), a i • (nets i).evalRandom (v i) (indepFinSumProj K a nets ω i)
  | 0, a, nets, v, ω => by
    have h := evalRandom_indepLinearComb (a 0) 0 (nets 0) (nets 0) (v 0) 0 ω
    change (indepLinearComb (a 0) 0 (nets 0) (nets 0)).evalRandom (Fin.append (v 0) 0) ω = _
    rw [h, zero_smul, add_zero, Fin.sum_univ_one]; rfl
  | K + 1, a, nets, v, ω => by
    have ih := evalRandom_indepFinSum K (fun i ↦ a i.castSucc) (fun i ↦ nets i.castSucc)
      (fun i ↦ v i.castSucc) ω.1
    have h := evalRandom_indepLinearComb 1 (a (Fin.last (K + 1)))
      (indepFinSum K (fun i ↦ a i.castSucc) (fun i ↦ nets i.castSucc)) (nets (Fin.last (K + 1)))
      (indepFinSumParams K _ _ (fun i ↦ v i.castSucc)) (v (Fin.last (K + 1))) ω
    change (indepLinearComb 1 (a (Fin.last (K + 1))) _ (nets (Fin.last (K + 1)))).evalRandom
        (Fin.append _ (v (Fin.last (K + 1)))) ω = _
    rw [h, one_smul, ih]; symm; rw [Fin.sum_univ_castSucc]
    simp only [indepFinSumProj, Fin.lastCases_castSucc, Fin.lastCases_last]

theorem measurePreserving_indepFinSumProj {d : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} :
    ∀ (K : ℕ) (a : Fin (K + 1) → ℝ) (nets : Fin (K + 1) → DropoutNet d F),
      MeasurePreserving (indepFinSumProj K a nets)
        (indepFinSum K a nets).P (Measure.pi fun i ↦ (nets i).P)
  | 0, a, nets => by
    rw [show indepFinSumProj 0 a nets =
        (fun ω ↦ (MeasurableEquiv.piUnique (fun i : Fin 1 ↦ (nets i).Ω)).symm ω) ∘ Prod.fst from
        funext fun ω ↦ funext fun i ↦ by rw [Fin.eq_zero i]; rfl]
    exact (measurePreserving_piUnique _).symm.comp measurePreserving_fst
  | K + 1, a, nets => by
    have ih :=
      measurePreserving_indepFinSumProj K (fun i ↦ a i.castSucc) (fun i ↦ nets i.castSucc)
    let g : ((∀ i : Fin (K + 1), (nets i.castSucc).Ω) × (nets (Fin.last (K + 1))).Ω) →
        (∀ i : Fin (K + 2), (nets i).Ω) := fun p ↦ Fin.lastCases p.2 p.1
    have hg_meas : Measurable g := measurable_pi_iff.mpr fun k ↦ Fin.lastCases
      (by simp_rw [g, Fin.lastCases_last]; exact measurable_snd)
      (fun i ↦ by
        simp_rw [g, Fin.lastCases_castSucc]; exact (measurable_pi_apply i).comp measurable_fst) k
    refine MeasurePreserving.comp ⟨hg_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
      (ih.prod (MeasurePreserving.id _))
    have hpre : g ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun i : Fin (K + 1) ↦ s i.castSucc) ×ˢ s (Fin.last (K + 1)) := by
      ext ⟨f, x⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, g]
      exact ⟨fun h ↦ ⟨fun i ↦ by simpa [Fin.lastCases_castSucc] using h i.castSucc,
        by simpa [Fin.lastCases_last] using h (Fin.last (K + 1))⟩,
        fun ⟨hf, hx⟩ k ↦ Fin.lastCases (by simpa [Fin.lastCases_last] using hx)
          (fun i ↦ by simpa [Fin.lastCases_castSucc] using hf i) k⟩
    rw [Measure.map_apply hg_meas (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
      Measure.pi_pi]
    exact (Fin.prod_univ_castSucc (fun i : Fin (K + 2) ↦ (nets i).P (s i))).symm

end DropoutNet

/-! ### Concrete Realization for Shallow Dropconnect and Shallow Node-Dropout -/

section ConcreteRealization

private def shallowConcatParams {d K : ℕ} (a : Fin (K + 1) → ℝ) (N : Fin (K + 1) → ℕ)
    (v : (i : Fin (K + 1)) → Fin (N i * d + (N i + N i)) → ℝ) :
    ShallowNetwork.Params d (∑ i : Fin (K + 1), N i) where
  weights k :=
    let p := finSigmaFinEquiv.symm k; a p.1 * (ShallowNetwork.unflatten (v p.1)).weights p.2
  dirs k := let p := finSigmaFinEquiv.symm k; (ShallowNetwork.unflatten (v p.1)).dirs p.2
  biases k := let p := finSigmaFinEquiv.symm k; (ShallowNetwork.unflatten (v p.1)).biases p.2

private def shallowDropconnectIdxEquiv {d K : ℕ} (N : Fin (K + 1) → ℕ) :
    ((i : Fin (K + 1)) × ((Fin (N i) × Fin d) ⊕ Fin (N i))) ≃
      ((Fin (∑ i : Fin (K + 1), N i) × Fin d) ⊕ Fin (∑ i : Fin (K + 1), N i)) where
  toFun
    | ⟨i, Sum.inl (r, c)⟩ => Sum.inl (finSigmaFinEquiv ⟨i, r⟩, c)
    | ⟨i, Sum.inr r⟩ => Sum.inr (finSigmaFinEquiv ⟨i, r⟩)
  invFun
    | Sum.inl (k, c) =>
        ⟨(finSigmaFinEquiv.symm k).1, Sum.inl ((finSigmaFinEquiv.symm k).2, c)⟩
    | Sum.inr k => ⟨(finSigmaFinEquiv.symm k).1, Sum.inr (finSigmaFinEquiv.symm k).2⟩
  left_inv x := by
    rcases x with ⟨i, ⟨r, c⟩ | r⟩ <;>
    · dsimp only; generalize hp : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, r⟩) = p
      rw [Equiv.symm_apply_apply] at hp; subst hp; rfl
  right_inv y := by
    rcases y with ⟨k, c⟩ | k <;>
    · dsimp only; generalize hp : finSigmaFinEquiv.symm k = p
      obtain rfl := (Equiv.symm_apply_eq finSigmaFinEquiv).mp hp; rfl

private theorem measurePreserving_piSigmaEquiv_comp {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] {κ_tot : Type*} [Fintype κ_tot]
    (e : ((i : ι) × κ i) ≃ κ_tot) (q : unitInterval) :
    MeasurePreserving (fun ω : ∀ i : ι, κ i → Bool ↦
        MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e fun p ↦ ω p.1 p.2)
      (Measure.pi fun i : ι ↦ bernoulliPiMeasure fun _ : κ i ↦ q)
      (bernoulliPiMeasure fun _ : κ_tot ↦ q) := by
  let eSigma : (∀ i : ι, κ i → Bool) ≃ᵐ (((i : ι) × κ i) → Bool) :=
    { toFun := fun ω p ↦ ω p.1 p.2, invFun := fun f i k ↦ f ⟨i, k⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      measurable_invFun := measurable_pi_iff.mpr fun i ↦
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨i, k⟩ : (i : ι) × κ i) }
  refine (measurePreserving_bernoulliPiCongrLeft e _).comp
    ⟨eSigma.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : eSigma ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : ι ↦ Set.univ.pi fun k : κ i ↦ s ⟨i, k⟩) := by
    ext ω; exact ⟨fun h i _ k _ ↦ h ⟨i, k⟩ (Set.mem_univ _),
      fun h p _ ↦ h p.1 (Set.mem_univ _) p.2 (Set.mem_univ _)⟩
  change (Measure.map eSigma (Measure.pi _)) (Set.univ.pi s) = _
  rw [Measure.map_apply eSigma.measurable (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  simp_rw [bernoulliPiMeasure, Measure.pi_pi]
  exact (Fintype.prod_sigma (fun p : (i : ι) × κ i ↦ bernoulliBoolMeasure q (s p))).symm

private lemma evalRandom_shallowConcat_eq (σ : ℝ → ℝ) {d K : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {nets : Fin (K + 1) → DropoutNet d F} {net_tot : DropoutNet d F}
    (a : Fin (K + 1) → ℝ) (N : Fin (K + 1) → ℕ)
    (v : (i : Fin (K + 1)) → Fin (N i * d + (N i + N i)) → ℝ)
    {w_tot : Fin net_tot.n → ℝ} {ω : (DropoutNet.indepFinSum K a nets).Ω} {ω_tot : net_tot.Ω}
    (f_w : (i : Fin (K + 1)) → Fin (N i) → ℝ) (f_d : (i : Fin (K + 1)) → Fin (N i) → Fin d → ℝ)
    (g_w : Fin (∑ i : Fin (K + 1), N i) → ℝ) (g_d : Fin (∑ i : Fin (K + 1), N i) → Fin d → ℝ)
    (hv : ∀ i, Fin (nets i).n → ℝ)
    (hL : ∀ x i,
      ((nets i).evalRandom (hv i) (DropoutNet.indepFinSumProj K a nets ω i) :
        EuclideanSpace ℝ (Fin d) → ℝ) x = ∑ j : Fin (N i),
        ((ShallowNetwork.unflatten (v i)).weights j * f_w i j) * ShallowNetwork.ridgeAtom σ
          (WithLp.toLp 2 fun k ↦ ((ShallowNetwork.unflatten (v i)).dirs j).ofLp k * f_d i j k)
          ((ShallowNetwork.unflatten (v i)).biases j) x)
    (hR : ∀ x, (net_tot.evalRandom w_tot ω_tot : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∑ r : Fin (∑ i : Fin (K + 1), N i), ((shallowConcatParams a N v).weights r * g_w r) *
        ShallowNetwork.ridgeAtom σ (WithLp.toLp 2 fun k ↦
          ((shallowConcatParams a N v).dirs r).ofLp k * g_d r k)
          ((shallowConcatParams a N v).biases r) x)
    (hw : ∀ i j, g_w (finSigmaFinEquiv ⟨i, j⟩) = f_w i j)
    (hd : ∀ i j k, g_d (finSigmaFinEquiv ⟨i, j⟩) k = f_d i j k) :
    (DropoutNet.indepFinSum K a nets).evalRandom (DropoutNet.indepFinSumParams K a nets hv) ω =
      net_tot.evalRandom w_tot ω_tot := by
  ext x; rw [congrArg (fun (g : F) ↦ (g : EuclideanSpace ℝ (Fin d) → ℝ) x)
    (DropoutNet.evalRandom_indepFinSum K a nets hv ω)]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_congr rfl (fun i _ ↦ congrArg (a i * ·) (hL x i)), hR x]
  symm; rw [← Equiv.sum_comp (finSigmaFinEquiv (n := N)), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [shallowConcatParams]; rw [Equiv.symm_apply_apply, hw i j]
  rw [show (WithLp.toLp 2 fun k ↦ ((ShallowNetwork.unflatten (v i)).dirs j).ofLp k *
      g_d (finSigmaFinEquiv ⟨i, j⟩) k) =
      WithLp.toLp 2 fun k ↦ ((ShallowNetwork.unflatten (v i)).dirs j).ofLp k * f_d i j k from
      by ext k; exact congrArg _ (hd i j k)]; ring

/-- Any finite linear independent combination of shallow node-dropout networks (without input
dropout) over `F` matches a single wider shallow node-dropout network in law. -/
theorem exists_shallowNodeDropoutNetIn_of_indepFinSum (σ : ℝ → ℝ) {d : ℕ}
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (hmem : ∀ (N : ℕ) (w : Fin (N * d + (N + N)) → ℝ), (fun x ↦ shallowParamEval σ d N x w) ∈ F)
    (p : unitInterval) (hp : (p : ℝ) < 1) (K : ℕ) (a : Fin (K + 1) → ℝ) (N : Fin (K + 1) → ℕ)
    (v : (i : Fin (K + 1)) → Fin (N i * d + (N i + N i)) → ℝ) :
    let nets : Fin (K + 1) → DropoutNet d F :=
      fun i ↦ shallowNodeDropoutNetIn σ F (N i) (hmem (N i)) p hp
    let N_tot := ∑ i : Fin (K + 1), N i
    let net_tot := shallowNodeDropoutNetIn σ F N_tot (hmem N_tot) p hp
    ∃ (w_tot : Fin net_tot.n → ℝ) (φ : (DropoutNet.indepFinSum K a nets).Ω → net_tot.Ω),
      MeasurePreserving φ (DropoutNet.indepFinSum K a nets).P net_tot.P ∧
      ∀ ω, (DropoutNet.indepFinSum K a nets).evalRandom
          (DropoutNet.indepFinSumParams K a nets v) ω = net_tot.evalRandom w_tot (φ ω) := by
  intro nets N_tot net_tot
  let w_tot := ShallowNetwork.flatten (shallowConcatParams a N v)
  let e : ((i : Fin (K + 1)) × Fin (N i)) ≃ Fin N_tot := finSigmaFinEquiv
  let φ₁ := DropoutNet.indepFinSumProj K a nets
  let φ := fun ω ↦ MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e (fun q ↦ φ₁ ω q.1 q.2)
  refine ⟨w_tot, φ, (measurePreserving_piSigmaEquiv_comp e _).comp
    (DropoutNet.measurePreserving_indepFinSumProj K a nets), fun ω ↦ ?_⟩
  have hmul : ∀ u : EuclideanSpace ℝ (Fin d),
      u = WithLp.toLp 2 (fun k ↦ u.ofLp k * (1 : ℝ)) := fun u ↦ by ext k; exact (mul_one _).symm
  refine evalRandom_shallowConcat_eq σ (nets := nets) (net_tot := net_tot) a N v
    (fun i j ↦ boolToReal (φ₁ ω i j)) (fun _ _ _ ↦ 1) (fun r ↦ boolToReal (φ ω r)) (fun _ _ ↦ 1)
    v (fun x i ↦ (shallowNodeDropout_eval_eq σ d (N i) x (v i) (φ₁ ω i)).trans
      (Finset.sum_congr rfl fun j _ ↦ by rw [← hmul]))
    (fun x ↦ (shallowNodeDropout_eval_eq σ d N_tot x w_tot (φ ω)).trans (by
      dsimp only [w_tot]; simp_rw [ShallowNetwork.unflatten_flatten]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← hmul]))
    (fun i j ↦ by dsimp only [φ]; rw [show e ⟨i, j⟩ = e ⟨i, j⟩ from rfl,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]) (fun _ _ _ ↦ rfl)

/-- Any finite linear independent combination of shallow dropconnect networks over `F` matches a
single wider shallow dropconnect network pointwise and in distribution. -/
theorem exists_shallowDropconnectNetIn_of_indepFinSum (σ : ℝ → ℝ) {d : ℕ}
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (hmem : ∀ (N : ℕ) (w : Fin (N * d + (N + N)) → ℝ), (fun x ↦ shallowParamEval σ d N x w) ∈ F)
    (p : unitInterval) (hp : (p : ℝ) < 1) (K : ℕ) (a : Fin (K + 1) → ℝ) (N : Fin (K + 1) → ℕ)
    (v : (i : Fin (K + 1)) → Fin (N i * d + (N i + N i)) → ℝ) :
    let nets : Fin (K + 1) → DropoutNet d F :=
      fun i ↦ shallowDropconnectNetIn σ F (N i) (hmem (N i)) p hp
    let N_tot := ∑ i : Fin (K + 1), N i
    let net_tot := shallowDropconnectNetIn σ F N_tot (hmem N_tot) p hp
    ∃ (w_tot : Fin net_tot.n → ℝ) (φ : (DropoutNet.indepFinSum K a nets).Ω → net_tot.Ω),
      MeasurePreserving φ (DropoutNet.indepFinSum K a nets).P net_tot.P ∧
      ∀ ω, (DropoutNet.indepFinSum K a nets).evalRandom
          (DropoutNet.indepFinSumParams K a nets v) ω = net_tot.evalRandom w_tot (φ ω) := by
  intro nets N_tot net_tot
  let w_tot := ShallowNetwork.flatten (shallowConcatParams a N v)
  let e := shallowDropconnectIdxEquiv (d := d) N
  let φ₁ := DropoutNet.indepFinSumProj K a nets
  let φ := fun ω ↦ MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e (fun q ↦ φ₁ ω q.1 q.2)
  refine ⟨w_tot, φ, (measurePreserving_piSigmaEquiv_comp e _).comp
    (DropoutNet.measurePreserving_indepFinSumProj K a nets), fun ω ↦ ?_⟩
  refine evalRandom_shallowConcat_eq σ (nets := nets) (net_tot := net_tot) a N v
    (fun i j ↦ boolToReal (φ₁ ω i (Sum.inr j)))
    (fun i j k ↦ boolToReal (φ₁ ω i (Sum.inl (j, k))))
    (fun r ↦ boolToReal (φ ω (Sum.inr r))) (fun r k ↦ boolToReal (φ ω (Sum.inl (r, k))))
    v (fun x i ↦ shallowDropconnect_eval_eq σ d (N i) x (v i) (φ₁ ω i))
    (fun x ↦ (shallowDropconnect_eval_eq σ d N_tot x w_tot (φ ω)).trans (by
      dsimp only [w_tot]; simp_rw [ShallowNetwork.unflatten_flatten]; rfl))
    (fun i j ↦ by dsimp only [φ]; rw [show (Sum.inr (finSigmaFinEquiv ⟨i, j⟩) :
      (Fin N_tot × Fin d) ⊕ Fin N_tot) = e ⟨i, Sum.inr j⟩ from rfl,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply])
    (fun i j k ↦ by dsimp only [φ]; rw [show (Sum.inl (finSigmaFinEquiv ⟨i, j⟩, k) :
      (Fin N_tot × Fin d) ⊕ Fin N_tot) = e ⟨i, Sum.inl (j, k)⟩ from rfl,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply])

/-- Example `example:dropout_on_input` (`UADNNs.tex:568-579`): adding two independent input-masked
networks on `d = 1` attains `{0, 1, 2}` at `x = 1` with probabilities `(1/4, 1/2, 1/4)`, whereas
any single input-masked `Φ(x ⊙ h, w)` attains at most `2` values (`Φ 0 w` and `Φ x1 w`). -/
theorem example_dropout_on_input :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (Fin 2 → Bool) := bernoulliPiMeasure fun _ ↦ pHalf
    let x1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let Y : (Fin 2 → Bool) → ℝ := fun ω ↦
      (WithLp.toLp 2 (vecHadamard x1.ofLp (fun _ ↦ boolToReal (ω 0)))).ofLp 0 * (1 : ℝ) +
      (WithLp.toLp 2 (vecHadamard x1.ofLp (fun _ ↦ boolToReal (ω 1)))).ofLp 0 * (1 : ℝ)
    (P.real {ω | Y ω = 0} = 1 / 4 ∧ P.real {ω | Y ω = 1} = 1 / 2 ∧
      P.real {ω | Y ω = 2} = 1 / 4) ∧
    ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (h : Ω' → Fin 1 → ℝ)
      {W : Type*} (Φ : EuclideanSpace ℝ (Fin 1) → W → ℝ) (w : W),
      (∀ ω', IsBinaryVec (h ω')) → ∃ y ∈ ({0, 1, 2} : Finset ℝ),
        ∀ ω', Φ (WithLp.toLp 2 (vecHadamard x1.ofLp (h ω'))) w ≠ y := by
  intro pHalf P x1 Y
  have hY (ω : Fin 2 → Bool) : Y ω = boolToReal (ω 0) + boolToReal (ω 1) := by
    simp [Y, x1, vecHadamard_apply]
  have hP_sing (ω : Fin 2 → Bool) : P.real {ω} = 1 / 4 := by
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← one_div]
    have hb (b : Bool) : bernoulliBoolMeasure pHalf {b} = (1 / 2 : ℝ≥0∞) := by
      cases b
      · rw [bernoulliBoolMeasure_singleton_false, show (unitInterval.toNNReal (unitInterval.symm
          pHalf) : ℝ≥0∞) = ENNReal.ofReal (unitInterval.symm pHalf : ℝ) from
          (ENNReal.ofReal_eq_coe_nnreal _).symm,
          show (unitInterval.symm pHalf : ℝ) = 1 / 2 by simp [pHalf]; norm_num, hhalf]
      · rw [bernoulliBoolMeasure_singleton_true, show (unitInterval.toNNReal pHalf : ℝ≥0∞) =
          ENNReal.ofReal (pHalf : ℝ) from (ENNReal.ofReal_eq_coe_nnreal pHalf.prop.1).symm,
          show (pHalf : ℝ) = 1 / 2 from rfl, hhalf]
    rw [measureReal_def, show P = bernoulliPiMeasure (fun _ : Fin 2 ↦ pHalf) from rfl,
      bernoulliPiMeasure_singleton, Fin.prod_univ_two, hb _, hb _]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]
  have h0_eq : {ω : Fin 2 → Bool | Y ω = 0} = {![false, false]} := by
    ext ω; cases h0 : ω 0 <;> cases h1 : ω 1 <;>
      simp [hY, funext_iff, Fin.forall_fin_two, h0, h1]
  have h2_eq : {ω : Fin 2 → Bool | Y ω = 2} = {![true, true]} := by
    ext ω; cases h0 : ω 0 <;> cases h1 : ω 1 <;>
      simp [hY, funext_iff, Fin.forall_fin_two, h0, h1, (by norm_num : (1 : ℝ) + 1 = 2)]
  have h1_eq : {ω : Fin 2 → Bool | Y ω = 1} = {![true, false], ![false, true]} := by
    ext ω; cases h0 : ω 0 <;> cases h1 : ω 1 <;>
      simp [hY, funext_iff, Fin.forall_fin_two, h0, h1, (by norm_num : (1 : ℝ) + 1 ≠ 1)]
  have hdisj : Disjoint ({![true, false]} : Set (Fin 2 → Bool)) {![false, true]} := by
    rw [Set.disjoint_singleton]; intro h; have h0 := congrFun h 0; simp at h0
  refine ⟨⟨h0_eq ▸ hP_sing _, ?_, h2_eq ▸ hP_sing _⟩, fun {_} _ _ h {_} Φ w hh ↦ ?_⟩
  · rw [h1_eq, ← Set.singleton_union, measureReal_union hdisj (MeasurableSet.singleton _),
      hP_sing, hP_sing]; norm_num
  · have hval (ω') : Φ (WithLp.toLp 2 (vecHadamard x1.ofLp (h ω'))) w = Φ 0 w ∨
        Φ (WithLp.toLp 2 (vecHadamard x1.ofLp (h ω'))) w = Φ x1 w :=
      (hh ω' 0).elim
        (fun h0 ↦ Or.inl (by rw [show WithLp.toLp 2 (vecHadamard x1.ofLp (h ω')) = 0 by
          ext i; fin_cases i; simp [x1, vecHadamard_apply, h0]]))
        (fun h0 ↦ Or.inr (by rw [show WithLp.toLp 2 (vecHadamard x1.ofLp (h ω')) = x1 by
          ext i; fin_cases i; simp [x1, vecHadamard_apply, h0]]))
    by_contra hc; push Not at hc
    obtain ⟨ω0, hω0⟩ := hc 0 (by simp); obtain ⟨ω1, hω1⟩ := hc 1 (by simp)
    obtain ⟨ω2, hω2⟩ := hc 2 (by simp)
    rcases hval ω0 with a0 | a0 <;> rcases hval ω1 with a1 | a1 <;>
      rcases hval ω2 with a2 | a2 <;> linarith

end ConcreteRealization

end DDNNClosure

end Papers.arxiv_2012_10351
