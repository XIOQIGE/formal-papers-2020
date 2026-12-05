module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Shalev, Amichai Painsky, Irad
   Ben-Gal, "Neural Joint Entropy Estimation", arXiv:2012.11197 (v1),
   https://arxiv.org/abs/2012.11197v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import PaperLib.NumericalAnalysis.NeuralNetwork.Recurrent
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.Probability.StrongLaw

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Neural Joint Entropy Estimation: Definitions, Classifiers, and Information Measures

Core definitions, softmax feedforward and LSTM classifier parameterizations, uniform log-loss
bounds, plug-in and neural cross-entropy estimators (`NJEE`, `C-NJEE`, `MI`, `CMI`, `TE`),
strong-consistency predicates, and nontrivial finite-alphabet / neural-network witnesses for
"Neural Joint Entropy Estimation" (`arXiv:2012.11197v1`).

## Main declarations

- Coordinate projections: `prefixCoords`, `finVecToReal`, `prefixFinReal`, `prefixFinRealOfLe`,
  `condPrefixFinReal`, `condTwoPrefixFinReal`, `embedCondPrefix`, `embedCondTwoPrefix`, `lagWindow`,
  `flattenSeq`.
- Information-theoretic background: `jointEntropy_chainRule`, `jointEntropy_chainRule_succ`,
  `pmfCrossEntropyReal`, `crossEntropySimplex`, `shannonEntropy_le_crossEntropySimplex`,
  `shannonEntropy_eq_crossEntropySimplex_iff`, `mutualInfoReal`,
  `mutualInfoReal_eq_entropy_sub_condEntropy`, `condMutualInfoRVReal_eq_sub_right`,
  `condMutualInfoRVReal_eq_sub_left`, `condJointEntropy_chainRule`, `transferEntropyRVReal`,
  `uncondCE`, `uncondCEBound`, `empiricalUncondCE`, `empiricalUncondCEEst`,
  `shannonEntropyRVReal_le_uncondCE`, `shannonEntropyRVReal_le_uncondCEBound`.
- Softmax & classifiers: `continuous_univ_softmax`, `continuous_univ_softmax_apply`,
  `neg_log_univ_softmax_nonneg`, `univ_softmax_eq_of_pos_sum_one`,
  `abs_neg_log_univ_softmax_sub_neg_log_le`, `probOfANN`, `SoftmaxClassifierNet`,
  `SoftmaxClassifierNet.paramDim`, `SoftmaxClassifierNet.paramIndexEquiv`,
  `SoftmaxClassifierNet.toParam`, `SoftmaxClassifierNet.ofParam`, `SoftmaxClassifierNet.paramProb`,
  `SoftmaxClassifierNet.continuous_paramProb`, `paramBox`, `LstmSoftmaxClassifier`.
- Cross-entropy losses & estimators: `IsUniformLogLossBounded`,
  `exists_uniformLogLossBound_of_isCompact`, `classifierCE`, `empiricalClassifierCE`,
  `continuous_empiricalClassifierCE_param`, `classifierCE_sub_condEntropyRVReal_eq`,
  `condEntropyRVReal_le_classifierCE`, `plugInProb`, `plugInEntropyEst`, `njeeEstimator`,
  `njeeAlgoEst`, `cnjeeEstimator`, `cnjeeAlgoEst`, `njeeMIEst`, `cnjeeCMIEst`, `cnjeeTEEst`,
  `IsStronglyConsistentSeq`, `IsStronglyConsistentApprox`, `isStronglyConsistentApprox_of_seq`.

## Source correspondence (`main.tex`)

- , : `InformationTheory.shannonEntropyRVReal`,
  `jointEntropy_chainRule`.
- , , : `pmfCrossEntropyReal`,
  `crossEntropySimplex`, `shannonEntropy_le_crossEntropySimplex`, `InformationTheory.discreteKLDiv`.
- , , : `mutualInfoReal`,
  `condMutualInfoRVReal_eq_sub_right`, `lagWindow`, `transferEntropyRVReal`.
- , : `uncondCE`, `uncondCEBound`,
  `empiricalUncondCE`, `empiricalUncondCEEst`.
- , , : `Finset.softmax`,
  `probOfANN`, `SoftmaxClassifierNet`, `LstmSoftmaxClassifier`, `classifierCE`,
  `IsUniformLogLossBounded`, `exists_uniformLogLossBound_of_isCompact`.
- , , : `empiricalClassifierCE`,
  `njeeEstimator`, `njeeAlgoEst`.
- , , ,
  : `condJointEntropy_chainRule`, `cnjeeEstimator`, `cnjeeAlgoEst`,
  `njeeMIEst`, `cnjeeCMIEst`, `cnjeeTEEst`.

## Formalization Notes

None for the definitions in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Topology
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2012_11197

/-! ### Multivariate Coordinate Projections and Prefix Encodings -/

section CoordinateProjections

/-- Projection onto the first `m` coordinates of a `d`-dimensional vector `x`. -/
def prefixCoords {d : ℕ} {α : Fin d → Type*} (m : Fin d) (x : ∀ j : Fin d, α j) :
    ∀ j : Fin m.1, α ⟨j.1, j.2.trans m.2⟩ := fun j ↦ x ⟨j.1, j.2.trans m.2⟩
lemma prefixCoords_def {d : ℕ} {α : Fin d → Type*} (m : Fin d) (x : ∀ j : Fin d, α j) :
    prefixCoords m x = fun j : Fin m.1 ↦ x ⟨j.1, j.2.trans m.2⟩ := rfl
@[simp, grind =] lemma prefixCoords_apply {d : ℕ} {α : Fin d → Type*} (m : Fin d)
    (x : ∀ j : Fin d, α j) (j : Fin m.1) : prefixCoords m x j = x ⟨j.1, j.2.trans m.2⟩ := rfl

/-- Measurability of the prefix coordinate projection `prefixCoords m`. -/
theorem measurable_prefixCoords {d : ℕ} {α : Fin d → Type*}
    [∀ j, MeasurableSpace (α j)] (m : Fin d) : Measurable (prefixCoords (α := α) m) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨j.1, j.2.trans m.2⟩ : Fin d)

/-- Real-valued embedding of a dependent vector of finite-alphabet coordinates. -/
def finVecToReal {k : ℕ} {b : Fin k → ℕ} (u : ∀ j : Fin k, Fin (b j)) : Fin k → ℝ :=
  fun j ↦ (u j : ℝ)
lemma finVecToReal_def {k : ℕ} {b : Fin k → ℕ} (u : ∀ j : Fin k, Fin (b j)) :
    finVecToReal u = fun j ↦ (u j : ℝ) := rfl
@[simp, grind =] lemma finVecToReal_apply {k : ℕ} {b : Fin k → ℕ}
    (u : ∀ j : Fin k, Fin (b j)) (j : Fin k) : finVecToReal u j = (u j : ℝ) := rfl

/-- The real embedding `finVecToReal` is injective on dependent finite-alphabet vectors. -/
theorem finVecToReal_injective {k : ℕ} {b : Fin k → ℕ} :
    Function.Injective (finVecToReal (k := k) (b := b)) :=
  fun _ _ h ↦ funext fun j ↦ Fin.ext (Nat.cast_inj.mp (congrFun h j))

/-- Measurability of `finVecToReal`. -/
theorem measurable_finVecToReal {k : ℕ} {b : Fin k → ℕ} :
    Measurable (finVecToReal (k := k) (b := b)) := Measurable.of_discrete

/-- Real-valued vector encoding of the first `m` finite-alphabet coordinates of `x`. -/
def prefixFinReal {d : ℕ} {a : Fin d → ℕ} (m : Fin d) (x : ∀ j : Fin d, Fin (a j)) :
    Fin m.1 → ℝ := fun j ↦ (x ⟨j.1, j.2.trans m.2⟩ : ℝ)
lemma prefixFinReal_def {d : ℕ} {a : Fin d → ℕ} (m : Fin d) (x : ∀ j : Fin d, Fin (a j)) :
    prefixFinReal m x = fun j ↦ (x ⟨j.1, j.2.trans m.2⟩ : ℝ) := rfl
@[simp, grind =] lemma prefixFinReal_apply {d : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (x : ∀ j : Fin d, Fin (a j)) (j : Fin m.1) :
    prefixFinReal m x j = (x ⟨j.1, j.2.trans m.2⟩ : ℝ) := rfl
lemma prefixFinReal_eq_finVecToReal_prefixCoords {d : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (x : ∀ j : Fin d, Fin (a j)) : prefixFinReal m x = finVecToReal (prefixCoords m x) := rfl

/-- Two vectors have equal `prefixFinReal m` iff they have equal `prefixCoords m`. -/
theorem prefixFinReal_eq_iff_prefixCoords_eq {d : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (x x' : ∀ j : Fin d, Fin (a j)) :
    prefixFinReal m x = prefixFinReal m x' ↔ prefixCoords m x = prefixCoords m x' :=
  ⟨fun h ↦ finVecToReal_injective h, fun h ↦ congrArg finVecToReal h⟩

/-- Measurability of `prefixFinReal m`. -/
theorem measurable_prefixFinReal {d : ℕ} {a : Fin d → ℕ} (m : Fin d) :
    Measurable (prefixFinReal (a := a) m) := Measurable.of_discrete

/-- Real-valued encoding of the first `m ≤ d` finite-alphabet coordinates of `x`. -/
def prefixFinRealOfLe {d : ℕ} {a : Fin d → ℕ} {m : ℕ} (hm : m ≤ d)
    (x : ∀ j : Fin d, Fin (a j)) : Fin m → ℝ := fun j ↦ (x ⟨j.1, j.2.trans_le hm⟩ : ℝ)
lemma prefixFinRealOfLe_def {d : ℕ} {a : Fin d → ℕ} {m : ℕ} (hm : m ≤ d)
    (x : ∀ j : Fin d, Fin (a j)) :
    prefixFinRealOfLe hm x = fun j ↦ (x ⟨j.1, j.2.trans_le hm⟩ : ℝ) := rfl
@[simp, grind =] lemma prefixFinRealOfLe_apply {d : ℕ} {a : Fin d → ℕ} {m : ℕ} (hm : m ≤ d)
    (x : ∀ j : Fin d, Fin (a j)) (j : Fin m) :
    prefixFinRealOfLe hm x j = (x ⟨j.1, j.2.trans_le hm⟩ : ℝ) := rfl

/-- At the full dimension `m = d`, `prefixFinRealOfLe` is injective. -/
theorem prefixFinReal_injective_of_top {d m : ℕ} {a : Fin d → ℕ} (hm : m = d) :
    Function.Injective (prefixFinRealOfLe (a := a) hm.le) := by
  subst hm; exact fun _ _ h ↦ funext fun j ↦ Fin.ext (Nat.cast_inj.mp (congrFun h j))

/-- Combined real-valued conditioning input `(y, x^{m-1})` for conditional entropy estimation. -/
def condPrefixFinReal {d d_y : ℕ} {a : Fin d → ℕ} (m : Fin d) (y : Fin d_y → ℝ)
    (x : ∀ j : Fin d, Fin (a j)) : Fin (d_y + m.1) → ℝ := Fin.append y (prefixFinReal m x)
lemma condPrefixFinReal_def {d d_y : ℕ} {a : Fin d → ℕ} (m : Fin d) (y : Fin d_y → ℝ)
    (x : ∀ j : Fin d, Fin (a j)) :
    condPrefixFinReal m y x = Fin.append y (prefixFinReal m x) := rfl
@[simp, grind =] lemma condPrefixFinReal_apply_castAdd {d d_y : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (y : Fin d_y → ℝ) (x : ∀ j : Fin d, Fin (a j)) (i : Fin d_y) :
    condPrefixFinReal m y x (Fin.castAdd m.1 i) = y i := Fin.append_left y (prefixFinReal m x) i
@[simp, grind =] lemma condPrefixFinReal_apply_natAdd {d d_y : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (y : Fin d_y → ℝ) (x : ∀ j : Fin d, Fin (a j)) (j : Fin m.1) :
    condPrefixFinReal m y x (Fin.natAdd d_y j) = prefixFinReal m x j :=
  Fin.append_right y (prefixFinReal m x) j

/-- Factored embedding of `(y, prefixCoords m x)` into `Fin (d_y + m.1) → ℝ`. -/
def embedCondPrefix {d d_y : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (p : (Fin d_y → ℝ) × (∀ j : Fin m.1, Fin (a ⟨j.1, j.2.trans m.2⟩))) : Fin (d_y + m.1) → ℝ :=
  Fin.append p.1 (finVecToReal p.2)
lemma condPrefixFinReal_eq_embedCondPrefix {d d_y : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (y : Fin d_y → ℝ) (x : ∀ j : Fin d, Fin (a j)) :
    condPrefixFinReal m y x = embedCondPrefix m (y, prefixCoords m x) := rfl

/-- `embedCondPrefix m` is injective on pairs `(y, prefixCoords m x)`. -/
theorem embedCondPrefix_injective {d d_y : ℕ} {a : Fin d → ℕ} (m : Fin d) :
    Function.Injective (embedCondPrefix (d := d) (d_y := d_y) (a := a) m) := by
  rintro ⟨y₁, u₁⟩ ⟨y₂, u₂⟩ h
  refine Prod.ext (funext fun i ↦ by simpa [embedCondPrefix] using congrFun h (Fin.castAdd m.1 i))
    (finVecToReal_injective (funext fun j ↦ by
      simpa [embedCondPrefix] using congrFun h (Fin.natAdd d_y j)))

/-- Combined real-valued conditioning input `(z, y, x^{m-1})` for CMI estimation. -/
def condTwoPrefixFinReal {d d_y d_z : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (z : Fin d_z → ℝ) (y : Fin d_y → ℝ) (x : ∀ j : Fin d, Fin (a j)) :
    Fin (d_z + (d_y + m.1)) → ℝ := Fin.append z (condPrefixFinReal m y x)
lemma condTwoPrefixFinReal_def {d d_y d_z : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (z : Fin d_z → ℝ) (y : Fin d_y → ℝ) (x : ∀ j : Fin d, Fin (a j)) :
    condTwoPrefixFinReal m z y x = Fin.append z (condPrefixFinReal m y x) := rfl
@[simp, grind =] lemma condTwoPrefixFinReal_apply_castAdd {d d_y d_z : ℕ} {a : Fin d → ℕ}
    (m : Fin d) (z : Fin d_z → ℝ) (y : Fin d_y → ℝ) (x : ∀ j : Fin d, Fin (a j)) (i : Fin d_z) :
    condTwoPrefixFinReal m z y x (Fin.castAdd (d_y + m.1) i) = z i :=
  Fin.append_left z (condPrefixFinReal m y x) i
@[simp, grind =] lemma condTwoPrefixFinReal_apply_natAdd {d d_y d_z : ℕ} {a : Fin d → ℕ}
    (m : Fin d) (z : Fin d_z → ℝ) (y : Fin d_y → ℝ) (x : ∀ j : Fin d, Fin (a j))
    (j : Fin (d_y + m.1)) :
    condTwoPrefixFinReal m z y x (Fin.natAdd d_z j) = condPrefixFinReal m y x j :=
  Fin.append_right z (condPrefixFinReal m y x) j

/-- Factored embedding of `(z, y, prefixCoords m x)` into `Fin (d_z + (d_y + m.1)) → ℝ`. -/
def embedCondTwoPrefix {d d_y d_z : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (p : (Fin d_z → ℝ) × (Fin d_y → ℝ) ×
      (∀ j : Fin m.1, Fin (a ⟨j.1, j.2.trans m.2⟩))) : Fin (d_z + (d_y + m.1)) → ℝ :=
  Fin.append p.1 (embedCondPrefix m (p.2.1, p.2.2))
lemma condTwoPrefixFinReal_eq_embedCondTwoPrefix {d d_y d_z : ℕ} {a : Fin d → ℕ} (m : Fin d)
    (z : Fin d_z → ℝ) (y : Fin d_y → ℝ) (x : ∀ j : Fin d, Fin (a j)) :
    condTwoPrefixFinReal m z y x = embedCondTwoPrefix m (z, y, prefixCoords m x) := rfl

/-- `embedCondTwoPrefix m` is injective on triples `(z, y, prefixCoords m x)`. -/
theorem embedCondTwoPrefix_injective {d d_y d_z : ℕ} {a : Fin d → ℕ} (m : Fin d) :
    Function.Injective (embedCondTwoPrefix (d := d) (d_y := d_y) (d_z := d_z) (a := a) m) := by
  rintro ⟨z₁, y₁, u₁⟩ ⟨z₂, y₂, u₂⟩ h
  have hz : z₁ = z₂ := funext fun i ↦ by
    simpa [embedCondTwoPrefix] using congrFun h (Fin.castAdd (d_y + m.1) i)
  have htail : embedCondPrefix m (y₁, u₁) = embedCondPrefix m (y₂, u₂) := funext fun j ↦ by
    simpa [embedCondTwoPrefix] using congrFun h (Fin.natAdd d_z j)
  exact Prod.ext hz (embedCondPrefix_injective m htail)

/-- Time-lag window `[X_{(t - l)}, ..., X_{(t)}]` of length `l + 1` at discrete time `t : ℤ`. -/
def lagWindow {Ω α : Type*} (X : ℤ → Ω → α) (t : ℤ) (l : ℕ) (ω : Ω) : Fin (l + 1) → α :=
  fun i ↦ X (t - (l : ℤ) + (i.1 : ℤ)) ω
lemma lagWindow_def {Ω α : Type*} (X : ℤ → Ω → α) (t : ℤ) (l : ℕ) (ω : Ω) :
    lagWindow X t l ω = fun i ↦ X (t - (l : ℤ) + (i.1 : ℤ)) ω := rfl
@[simp, grind =] lemma lagWindow_apply {Ω α : Type*} (X : ℤ → Ω → α) (t : ℤ) (l : ℕ) (ω : Ω)
    (i : Fin (l + 1)) : lagWindow X t l ω i = X (t - (l : ℤ) + (i.1 : ℤ)) ω := rfl

/-- Measurability of `lagWindow X t l` when each time slice `X s` is measurable. -/
theorem measurable_lagWindow {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ℤ → Ω → α} (hX : ∀ s, Measurable (X s)) (t : ℤ) (l : ℕ) :
    Measurable (lagWindow X t l) :=
  measurable_pi_iff.mpr fun i ↦ hX (t - (l : ℤ) + (i.1 : ℤ))

/-- Flatten a time sequence `Fin T → Fin d → ℝ` into a feature vector `Fin (T * d) → ℝ`. -/
def flattenSeq {T d : ℕ} (s : Fin T → Fin d → ℝ) : Fin (T * d) → ℝ :=
  fun idx ↦ s (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
lemma flattenSeq_def {T d : ℕ} (s : Fin T → Fin d → ℝ) :
    flattenSeq s = fun idx ↦ s (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl
@[simp, grind =] lemma flattenSeq_apply {T d : ℕ} (s : Fin T → Fin d → ℝ) (t : Fin T)
    (j : Fin d) : flattenSeq s (finProdFinEquiv (t, j)) = s t j := by simp [flattenSeq]

/-- `flattenSeq` is injective on sequence tensors `Fin T → Fin d → ℝ`. -/
theorem flattenSeq_injective {T d : ℕ} : Function.Injective (flattenSeq (T := T) (d := d)) :=
  fun _ _ h ↦ funext fun t ↦ funext fun j ↦ by simpa using congrFun h (finProdFinEquiv (t, j))

/-- `flattenSeq` is continuous on `Fin T → Fin d → ℝ`. -/
theorem continuous_flattenSeq {T d : ℕ} : Continuous (flattenSeq (T := T) (d := d)) :=
  continuous_pi fun idx ↦ (continuous_apply (finProdFinEquiv.symm idx).2).comp
    (continuous_apply (finProdFinEquiv.symm idx).1)

end CoordinateProjections

/-! ### Background Information-Theoretic Identities -/

section BackgroundInfoTheory

/-- **Multivariate joint entropy chain rule**:
`H(X_1, ..., X_{d_x}) = ∑_{m=1}^{d_x} H(X_m | X^{m-1})`. -/
theorem jointEntropy_chainRule {Ω : Type*} [MeasurableSpace Ω] {d_x : ℕ}
    {α : Fin d_x → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    [∀ m, MeasurableSingletonClass (α m)] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ∀ m : Fin d_x, α m} (hX : ∀ m, AEMeasurable (fun ω ↦ X ω m) P) :
    InformationTheory.shannonEntropyRVReal X P = ∑ m : Fin d_x,
      InformationTheory.condEntropyRVReal (fun ω ↦ X ω m) (fun ω ↦ prefixCoords m (X ω)) P :=
  InformationTheory.shannonEntropyRVReal_pi_fin hX

/-- **Split multivariate joint entropy chain rule** isolating the first marginal `H(X_1)`:
`H(X) = H(X_1) + ∑_{m=2}^{d_x} H(X_m | X^{m-1})`. -/
theorem jointEntropy_chainRule_succ {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {α : Fin (k + 1) → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    [∀ m, MeasurableSingletonClass (α m)] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ∀ m : Fin (k + 1), α m} (hX : ∀ m, AEMeasurable (fun ω ↦ X ω m) P) :
    InformationTheory.shannonEntropyRVReal X P =
      InformationTheory.shannonEntropyRVReal (fun ω ↦ X ω 0) P +
        ∑ m : Fin k, InformationTheory.condEntropyRVReal (fun ω ↦ X ω m.succ)
          (fun ω ↦ prefixCoords m.succ (X ω)) P := by
  rw [jointEntropy_chainRule hX, Fin.sum_univ_succ]; congr 1
  let c₀ : ∀ j : Fin (0 : Fin (k + 1)).1, α ⟨j.1, j.2.trans (0 : Fin (k + 1)).2⟩ :=
    fun j ↦ False.elim (Nat.not_lt_zero j.1 j.2)
  have hconst : (fun ω ↦ prefixCoords 0 (X ω)) = fun _ ↦ c₀ :=
    funext fun _ ↦ funext fun j ↦ False.elim (Nat.not_lt_zero j.1 j.2)
  rw [hconst, InformationTheory.condEntropyRVReal_const_right c₀ (hX 0)]

/-- Real-valued cross-entropy `∑ x, -p(x) log q(x)` between probability mass functions on a finite
type `X`. -/
def pmfCrossEntropyReal {X : Type*} [Fintype X] (p q : PMF X) : ℝ :=
  ∑ x : X, -(p x).toReal * Real.log (q x).toReal
lemma pmfCrossEntropyReal_def {X : Type*} [Fintype X] (p q : PMF X) :
    pmfCrossEntropyReal p q = ∑ x : X, -(p x).toReal * Real.log (q x).toReal := rfl

/-- Real-valued cross-entropy `∑ x, -p(x) log q(x)` between real-valued distributions on a finite
type `X`. -/
def crossEntropySimplex {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x : X, -p x * Real.log (q x)
lemma crossEntropySimplex_def {X : Type*} [Fintype X] (p q : X → ℝ) :
    crossEntropySimplex p q = ∑ x : X, -p x * Real.log (q x) := rfl

/-- On a finite type `X`, when `p.support ⊆ q.support`, `pmfCrossEntropy p q` is
`ENNReal.ofReal (pmfCrossEntropyReal p q)`. -/
theorem pmfCrossEntropy_eq_ofReal_pmfCrossEntropyReal {X : Type*} [Fintype X] {p q : PMF X}
    (hsub : p.support ⊆ q.support) :
    InformationTheory.pmfCrossEntropy p q = ENNReal.ofReal (pmfCrossEntropyReal p q) :=
  InformationTheory.pmfCrossEntropy_fintype hsub

/-- Cross-entropy on the probability simplex decomposes as Shannon entropy plus KL divergence. -/
theorem crossEntropySimplex_eq_shannon_add_discreteKLDiv {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) (hsupp : ∀ x, q x = 0 → p x = 0) :
    crossEntropySimplex p q =
      (∑ x : X, Real.negMulLog (p x)) + InformationTheory.discreteKLDiv p q := by
  rw [crossEntropySimplex_def, InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp₀ x) (Ne.symm hpx)
    have hqx_pos : 0 < q x := lt_of_le_of_ne (hq₀ x) (Ne.symm (mt (hsupp x) hpx))
    rw [Real.negMulLog, Real.log_div hpx_pos.ne' hqx_pos.ne']; ring

/-- **Gibbs' cross-entropy inequality** on the probability simplex: `H(p) ≤ CE(p, q)` whenever
`supp(p) ⊆ supp(q)`. -/
theorem shannonEntropy_le_crossEntropySimplex {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) (hp₁ : ∑ x : X, p x = 1)
    (hq₁ : ∑ x : X, q x = 1) (hsupp : ∀ x, q x = 0 → p x = 0) :
    ∑ x : X, Real.negMulLog (p x) ≤ crossEntropySimplex p q := by
  rw [crossEntropySimplex_eq_shannon_add_discreteKLDiv hp₀ hq₀ hsupp]
  exact le_add_of_nonneg_right (InformationTheory.discreteKLDiv_nonneg hp₀ hq₀ hp₁ hq₁ hsupp)

/-- **Gibbs' cross-entropy equality characterization** on positive simplex vectors:
`H(p) = CE(p, q)` if and only if `p = q`. -/
theorem shannonEntropy_eq_crossEntropySimplex_iff {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 < q x) (hp₁ : ∑ x : X, p x = 1)
    (hq₁ : ∑ x : X, q x = 1) : ∑ x : X, Real.negMulLog (p x) = crossEntropySimplex p q ↔ p = q := by
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ (hq₀ x).le
  have hne : Nonempty X := by
    by_contra h; have := not_nonempty_iff.mp h; simp at hp₁
  let p_pmf : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hp₀ x, hp₁, ENNReal.ofReal_one])
  let q_pmf : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (q x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hq_nn x, hq₁, ENNReal.ofReal_one])
  have hp_val : ∀ x, (p_pmf x).toReal = p x := fun x ↦ by
    simp [p_pmf, ENNReal.toReal_ofReal (hp₀ x)]
  have hq_val : ∀ x, (q_pmf x).toReal = q x := fun x ↦ by
    simp [q_pmf, ENNReal.toReal_ofReal (hq_nn x)]
  have hsub : p_pmf.support ⊆ q_pmf.support := fun x _ ↦
    (q_pmf.mem_support_iff x).2 (by dsimp [q_pmf]; exact (ENNReal.ofReal_pos.mpr (hq₀ x)).ne')
  have hce_nn : 0 ≤ crossEntropySimplex p q := Finset.sum_nonneg fun x _ ↦ by
    have hq_le : q x ≤ 1 := by
      have h := Finset.single_le_sum (f := q) (fun y _ ↦ hq_nn y) (Finset.mem_univ x); linarith
    nlinarith [hp₀ x, Real.log_nonpos (hq_nn x) hq_le]
  have hsh_nn : 0 ≤ ∑ x : X, Real.negMulLog (p x) := by
    simpa [InformationTheory.pmfShannonEntropyReal_def, hp_val] using
      InformationTheory.pmfShannonEntropyReal_nonneg p_pmf
  have hpmf_sh : InformationTheory.pmfShannonEntropy p_pmf =
      ENNReal.ofReal (∑ x : X, Real.negMulLog (p x)) := by
    rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
      InformationTheory.pmfShannonEntropyReal_def]; simp_rw [hp_val]
  have hpmf_ce : InformationTheory.pmfCrossEntropy p_pmf q_pmf =
      ENNReal.ofReal (crossEntropySimplex p q) := by
    rw [InformationTheory.pmfCrossEntropy_fintype hsub, crossEntropySimplex_def]
    simp_rw [hp_val, hq_val]
  have hfin : InformationTheory.pmfShannonEntropy p_pmf ≠ ∞ := by
    rw [hpmf_sh]; exact ENNReal.ofReal_ne_top
  rw [eq_comm, ← ENNReal.ofReal_eq_ofReal_iff hce_nn hsh_nn, ← hpmf_ce, ← hpmf_sh,
    InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff hfin]
  exact ⟨fun hpq ↦ funext fun x ↦ by rw [← hp_val x, ← hq_val x, hpq],
    fun hpq ↦ by ext x; simp [p_pmf, q_pmf, hpq]⟩

/-- Real-valued mutual information `I(X; Y)` of two random variables under a measure `P`. -/
def mutualInfoReal {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ := (InformationTheory.mutualInfoRV X Y P).toReal
lemma mutualInfoReal_def {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoReal X Y P = (InformationTheory.mutualInfoRV X Y P).toReal := rfl

/-- **Entropy-reduction identity for mutual information**: `I(X; Y) = H(X) - H(X | Y)`. -/
theorem mutualInfoReal_eq_entropy_sub_condEntropy {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoReal X Y P =
      InformationTheory.shannonEntropyRVReal X P - InformationTheory.condEntropyRVReal X Y P :=
  InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY

/-- **Conditional mutual information entropy-drop identity** (conditioning on second argument):
`I(X; Y | Z) = H(Y | Z) - H(Y | X, Z)`. -/
theorem condMutualInfoRVReal_eq_sub_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) : InformationTheory.condMutualInfoRVReal X Y Z P =
      InformationTheory.condEntropyRVReal Y Z P -
        InformationTheory.condEntropyRVReal Y (fun ω ↦ (X ω, Z ω)) P := by
  rw [InformationTheory.condMutualInfoRVReal_comm hX hY hZ,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub hY hX hZ]

/-- **Conditional mutual information entropy-drop identity** (conditioning on first argument):
`I(X; Y | Z) = H(X | Z) - H(X | Z, Y)`. -/
theorem condMutualInfoRVReal_eq_sub_left {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) : InformationTheory.condMutualInfoRVReal X Y Z P =
      InformationTheory.condEntropyRVReal X Z P -
        InformationTheory.condEntropyRVReal X (fun ω ↦ (Z ω, Y ω)) P := by
  have hswap : InformationTheory.condEntropyRVReal X (fun ω ↦ (Z ω, Y ω)) P =
      InformationTheory.condEntropyRVReal X (fun ω ↦ (Y ω, Z ω)) P := by
    change InformationTheory.condEntropyRVReal X
      (MeasurableEquiv.prodComm ∘ fun ω ↦ (Y ω, Z ω)) P = _
    exact InformationTheory.condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hX
      (hY.prodMk hZ)
  rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub hX hY hZ, hswap]

/-- **Conditional multivariate chain rule**:
`H(X | Y) = ∑_{m=1}^{d_x} H(X_m | Y, X^{m-1})`. -/
theorem condJointEntropy_chainRule {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} (hY : AEMeasurable Y P) :
    ∀ {d_x : ℕ} {α : Fin d_x → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
      [∀ m, MeasurableSingletonClass (α m)] {X : Ω → ∀ m : Fin d_x, α m},
      (∀ m, AEMeasurable (fun ω ↦ X ω m) P) → InformationTheory.condEntropyRVReal X Y P =
        ∑ m : Fin d_x, InformationTheory.condEntropyRVReal (fun ω ↦ X ω m)
          (fun ω ↦ (Y ω, prefixCoords m (X ω))) P
  | 0, α, _, _, _, X, _ => by
    let c₀ : ∀ m : Fin 0, α m := fun m ↦ Fin.elim0 m
    have hconst : X = fun _ ↦ c₀ := funext fun _ ↦ funext fun m ↦ Fin.elim0 m
    rw [hconst, InformationTheory.condEntropyRVReal_const_left c₀ hY,
      Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, α, _, _, _, X, hX => by
    let e : (∀ k : Fin (n + 1), α k) ≃ᵐ α (Fin.last n) × (∀ j : Fin n, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hXpref : AEMeasurable (fun ω (j : Fin n) ↦ X ω j.castSucc) P :=
      AEMeasurable.of_eval fun j ↦ hX j.castSucc
    have heq : InformationTheory.condEntropyRVReal X Y P = InformationTheory.condEntropyRVReal
        (fun ω ↦ (X ω (Fin.last n), fun j : Fin n ↦ X ω j.castSucc)) Y P := by
      rw [show (fun ω ↦ (X ω (Fin.last n), fun j : Fin n ↦ X ω j.castSucc)) = e ∘ X by
        funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (InformationTheory.condEntropyRVReal_comp_equiv_left
        e (AEMeasurable.of_eval hX) hY).symm
    rw [heq, InformationTheory.condEntropyRVReal_prod_left (hX (Fin.last n)) hXpref hY,
      condJointEntropy_chainRule hY (fun j ↦ hX j.castSucc), Fin.sum_univ_castSucc]
    have hswap : InformationTheory.condEntropyRVReal (fun ω ↦ X ω (Fin.last n))
        (fun ω ↦ (fun j : Fin n ↦ X ω j.castSucc, Y ω)) P =
        InformationTheory.condEntropyRVReal (fun ω ↦ X ω (Fin.last n))
          (fun ω ↦ (Y ω, prefixCoords (Fin.last n) (X ω))) P := by
      change InformationTheory.condEntropyRVReal (fun ω ↦ X ω (Fin.last n))
        (MeasurableEquiv.prodComm ∘ fun ω ↦ (Y ω, prefixCoords (Fin.last n) (X ω))) P = _
      exact InformationTheory.condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
        (hX (Fin.last n)) (hY.prodMk hXpref)
    rw [hswap]
    refine congrArg (· + InformationTheory.condEntropyRVReal (fun ω ↦ X ω (Fin.last n))
      (fun ω ↦ (Y ω, prefixCoords (Fin.last n) (X ω))) P) (Finset.sum_congr rfl fun m _ ↦ ?_)
    let em : (β × (∀ j : Fin m.1, α (Fin.castSucc ⟨j.1, j.2.trans m.2⟩))) ≃ᵐ
        (β × (∀ j : Fin m.castSucc.1, α ⟨j.1, j.2.trans m.castSucc.2⟩)) :=
      ⟨⟨fun p ↦ ⟨p.1, fun j ↦ p.2 j⟩, fun q ↦ ⟨q.1, fun j ↦ q.2 j⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Measurable.of_discrete, Measurable.of_discrete⟩
    exact (InformationTheory.condEntropyRVReal_comp_equiv_right em (hX m.castSucc)
      (hY.prodMk (AEMeasurable.of_eval fun j ↦ hX (Fin.castSucc ⟨j.1, j.2.trans m.2⟩)))).symm

/-- **Transfer entropy** between two discrete-time processes:
`TE_{X → Y} = I(X_{(t)}^{(k)}; Y_{(t+1)} | Y_{(t)}^{(l)})`. -/
def transferEntropyRVReal {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (t : ℤ) (k l : ℕ) (P : Measure Ω) : ℝ :=
  InformationTheory.condMutualInfoRVReal (lagWindow X t k) (Y (t + 1)) (lagWindow Y t l) P
lemma transferEntropyRVReal_def {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (t : ℤ) (k l : ℕ) (P : Measure Ω) : transferEntropyRVReal X Y t k l P =
      InformationTheory.condMutualInfoRVReal (lagWindow X t k) (Y (t + 1)) (lagWindow Y t l) P :=
  rfl

/-- Nonnegativity of transfer entropy. -/
theorem transferEntropyRVReal_nonneg {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ s, AEMeasurable (X s) P)
    (hY : ∀ s, AEMeasurable (Y s) P) (t : ℤ) (k l : ℕ) :
    0 ≤ transferEntropyRVReal X Y t k l P :=
  InformationTheory.condMutualInfoRVReal_nonneg
    (AEMeasurable.of_eval fun i ↦ hX (t - (k : ℤ) + (i.1 : ℤ)))
    (hY (t + 1)) (AEMeasurable.of_eval fun i ↦ hY (t - (l : ℤ) + (i.1 : ℤ)))

/-- Unconditional cross-entropy `CE(q(X)) = -E_P[log q(X)]` of a model distribution `q`. -/
def uncondCE {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → α) (q : α → ℝ) : ℝ :=
  ∫ ω, -Real.log (q (X ω)) ∂P
lemma uncondCE_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → α) (q : α → ℝ) :
    uncondCE P X q = ∫ ω, -Real.log (q (X ω)) ∂P := rfl

/-- Variational cross-entropy upper bound `H_Θ(X) = inf_{θ ∈ Θ} CE(T_θ(X))`. -/
def uncondCEBound {Ω α P_param : Type*} [MeasurableSpace Ω] (Θ : Set P_param)
    (T : P_param → α → ℝ) (P : Measure Ω) (X : Ω → α) : ℝ :=
  sInf ((fun θ ↦ uncondCE P X (T θ)) '' Θ)
lemma uncondCEBound_def {Ω α P_param : Type*} [MeasurableSpace Ω] (Θ : Set P_param)
    (T : P_param → α → ℝ) (P : Measure Ω) (X : Ω → α) :
    uncondCEBound Θ T P X = sInf ((fun θ ↦ uncondCE P X (T θ)) '' Θ) := rfl

/-- Empirical cross-entropy estimator `-(1/n) ∑_{i=1}^n log q(x_i)`. -/
def empiricalUncondCE {α : Type*} (X : ℕ → α) (q : α → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, -Real.log (q (X i))
lemma empiricalUncondCE_def {α : Type*} (X : ℕ → α) (q : α → ℝ) (n : ℕ) :
    empiricalUncondCE X q n = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, -Real.log (q (X i)) := rfl

/-- Variational empirical cross-entropy estimator `inf_{θ ∈ Θ} CÊ_n(T_θ(X))`. -/
def empiricalUncondCEEst {α P_param : Type*} (Θ : Set P_param) (T : P_param → α → ℝ)
    (X : ℕ → α) (n : ℕ) : ℝ := sInf ((fun θ ↦ empiricalUncondCE X (T θ) n) '' Θ)
lemma empiricalUncondCEEst_def {α P_param : Type*} (Θ : Set P_param) (T : P_param → α → ℝ)
    (X : ℕ → α) (n : ℕ) :
    empiricalUncondCEEst Θ T X n = sInf ((fun θ ↦ empiricalUncondCE X (T θ) n) '' Θ) := rfl

/-- Unconditional cross-entropy upper bounds Shannon entropy whenever `q` is a positive
probability distribution on the finite alphabet `α`. -/
theorem shannonEntropyRVReal_le_uncondCE {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P) {q : α → ℝ} (hq_pos : ∀ a, 0 < q a)
    (hq_sum : ∑ a : α, q a = 1) :
    InformationTheory.shannonEntropyRVReal X P ≤ uncondCE P X q := by
  let f : α → ℝ := fun a ↦ -Real.log (q a)
  have hce : uncondCE P X q = ∑ a : α, (P.map X).real {a} * (-Real.log (q a)) := by
    rw [uncondCE_def]; change ∫ ω, f (X ω) ∂P = _
    rw [← integral_map hX Measurable.of_discrete.aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp only [f]; rw [smul_eq_mul]
  rw [hce, InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def]
  have hp_sum : ∑ a : α, (P.map X).real {a} = 1 := by
    rw [← probReal_univ (μ := P.map X), Measure.real, ← Finset.coe_univ, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  simpa [crossEntropySimplex_def] using shannonEntropy_le_crossEntropySimplex
    (fun _ ↦ measureReal_nonneg) (fun a ↦ (hq_pos a).le) hp_sum hq_sum
    (fun a ha ↦ False.elim ((hq_pos a).ne' ha))

/-- Variational infimum of cross-entropy over a nonempty parameter set `Θ` upper bounds Shannon
entropy. -/
theorem shannonEntropyRVReal_le_uncondCEBound {Ω α P_param : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {Θ : Set P_param}
    (hΘ : Θ.Nonempty) {T : P_param → α → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P)
    (hpos : ∀ θ ∈ Θ, ∀ a : α, 0 < T θ a) (hsum : ∀ θ ∈ Θ, ∑ a : α, T θ a = 1) :
    InformationTheory.shannonEntropyRVReal X P ≤ uncondCEBound Θ T P X := by
  refine le_csInf ?_ ?_
  · obtain ⟨θ, hθ⟩ := hΘ; exact ⟨uncondCE P X (T θ), θ, hθ, rfl⟩
  · rintro _ ⟨θ, hθ, rfl⟩; exact shannonEntropyRVReal_le_uncondCE hX (hpos θ hθ) (hsum θ hθ)

end BackgroundInfoTheory

/-! ### Softmax and Neural Network Classifiers -/

section SoftmaxAndClassifiers

/-- Continuity of the coordinatewise softmax map `(Finset.univ : Finset (Fin m)).softmax`. -/
theorem continuous_univ_softmax {m : ℕ} [NeZero m] :
    Continuous (fun z : Fin m → ℝ ↦ (Finset.univ : Finset (Fin m)).softmax z) :=
  continuous_pi fun _ ↦ Continuous.div (by fun_prop) (by fun_prop)
    (fun z ↦ (Finset.sum_exp_pos Finset.univ_nonempty z).ne')

/-- Continuity of a single coordinate `z ↦ (Finset.univ : Finset (Fin m)).softmax z y`. -/
theorem continuous_univ_softmax_apply {m : ℕ} [NeZero m] (y : Fin m) :
    Continuous (fun z : Fin m → ℝ ↦ (Finset.univ : Finset (Fin m)).softmax z y) :=
  (continuous_apply y).comp continuous_univ_softmax

/-- Negative log-softmax loss `-log ((Finset.univ : Finset (Fin m)).softmax z y)` is nonnegative. -/
theorem neg_log_univ_softmax_nonneg {m : ℕ} (z : Fin m → ℝ) (y : Fin m) :
    0 ≤ -Real.log ((Finset.univ : Finset (Fin m)).softmax z y) :=
  neg_nonneg.mpr (Real.log_nonpos
    (Finset.softmax_pos ⟨y, Finset.mem_univ y⟩ z y).le
    (Finset.softmax_le_one z (Finset.mem_univ y)))

/-- Softmax of componentwise logarithms of a positive simplex vector recovers the vector. -/
theorem univ_softmax_eq_of_pos_sum_one {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ y, 0 < p y) (hsum : ∑ y : Fin m, p y = 1) :
    (Finset.univ : Finset (Fin m)).softmax (fun y ↦ Real.log (p y)) = p := by
  ext y; rw [Finset.softmax_apply]
  have hexp : ∀ y', Real.exp (Real.log (p y')) = p y' := fun y' ↦ Real.exp_log (hp y')
  simp_rw [hexp, hsum, div_one]

/-- Stability of log-softmax under uniform logit perturbation: if `|z y - log (p y)| ≤ δ` for all
`y`, then `|-log ((Finset.univ : Finset (Fin m)).softmax z y) - (-log (p y))| ≤ 2 * δ`. -/
theorem abs_neg_log_univ_softmax_sub_neg_log_le {m : ℕ} [NeZero m] {z p : Fin m → ℝ}
    (hp : ∀ y, 0 < p y) (hsum : ∑ y : Fin m, p y = 1) {δ : ℝ}
    (hz : ∀ y, |z y - Real.log (p y)| ≤ δ) (y : Fin m) :
    |-Real.log ((Finset.univ : Finset (Fin m)).softmax z y) - (-Real.log (p y))| ≤ 2 * δ := by
  have hlo : ∀ y', Real.exp (-δ) * p y' ≤ Real.exp (z y') := fun y' ↦ by
    calc Real.exp (-δ) * p y' = Real.exp (-δ) * Real.exp (Real.log (p y')) := by
          rw [Real.exp_log (hp y')]
      _ = Real.exp (Real.log (p y') - δ) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z y') := Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hz y')).1])
  have hhi : ∀ y', Real.exp (z y') ≤ Real.exp δ * p y' := fun y' ↦ by
    calc Real.exp (z y') ≤ Real.exp (Real.log (p y') + δ) :=
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hz y')).2])
      _ = Real.exp δ * Real.exp (Real.log (p y')) := by rw [Real.exp_add]; ring_nf
      _ = Real.exp δ * p y' := by rw [Real.exp_log (hp y')]
  have hsum_lo : Real.exp (-δ) ≤ ∑ y' : Fin m, Real.exp (z y') := by
    calc Real.exp (-δ) = ∑ y' : Fin m, Real.exp (-δ) * p y' := by
          rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ ∑ y' : Fin m, Real.exp (z y') := Finset.sum_le_sum fun y' _ ↦ hlo y'
  have hsum_hi : ∑ y' : Fin m, Real.exp (z y') ≤ Real.exp δ := by
    calc ∑ y' : Fin m, Real.exp (z y') ≤ ∑ y' : Fin m, Real.exp δ * p y' :=
          Finset.sum_le_sum fun y' _ ↦ hhi y'
      _ = Real.exp δ := by rw [← Finset.mul_sum, hsum, mul_one]
  have hlog_abs : |Real.log (∑ y' : Fin m, Real.exp (z y'))| ≤ δ := abs_le.mpr
    ⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (-δ)) hsum_lo,
     by simpa [Real.log_exp] using
       Real.log_le_log (Finset.sum_exp_pos Finset.univ_nonempty z) hsum_hi⟩
  rw [show -Real.log ((Finset.univ : Finset (Fin m)).softmax z y) - (-Real.log (p y)) =
      Real.log (∑ y' : Fin m, Real.exp (z y')) - (z y - Real.log (p y)) by
    rw [Finset.log_softmax Finset.univ_nonempty, Finset.logSumExp_def]; ring]
  calc |Real.log (∑ y' : Fin m, Real.exp (z y')) - (z y - Real.log (p y))|
      ≤ |Real.log (∑ y' : Fin m, Real.exp (z y'))| + |z y - Real.log (p y)| := abs_sub _ _
    _ ≤ δ + δ := add_le_add hlog_abs (hz y)
    _ = 2 * δ := by ring

/-- Conditional class probability distribution induced by applying `Finset.softmax` to a feedforward
`NeuralNetwork.ANN` realization. -/
def probOfANN {d a_y : ℕ} (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = a_y) (x : Fin d → ℝ) (y : Fin a_y) : ℝ :=
  (Finset.univ : Finset (Fin a_y)).softmax (Φ.realizeAt act hin hout x) y
lemma probOfANN_def {d a_y : ℕ} (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = a_y) (x : Fin d → ℝ) (y : Fin a_y) :
    probOfANN Φ act hin hout x y =
      (Finset.univ : Finset (Fin a_y)).softmax (Φ.realizeAt act hin hout x) y := rfl

/-- `probOfANN` is strictly positive whenever `a_y ≠ 0`. -/
theorem probOfANN_pos {d a_y : ℕ} [NeZero a_y] (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = a_y) (x : Fin d → ℝ) (y : Fin a_y) :
    0 < probOfANN Φ act hin hout x y :=
  Finset.softmax_pos Finset.univ_nonempty _ y

/-- `probOfANN` is nonnegative. -/
theorem probOfANN_nonneg {d a_y : ℕ} (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = a_y) (x : Fin d → ℝ) (y : Fin a_y) :
    0 ≤ probOfANN Φ act hin hout x y :=
  Finset.softmax_nonneg _ _ y

/-- `probOfANN` is at most `1`. -/
theorem probOfANN_le_one {d a_y : ℕ} (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = a_y) (x : Fin d → ℝ) (y : Fin a_y) :
    probOfANN Φ act hin hout x y ≤ 1 :=
  Finset.softmax_le_one _ (Finset.mem_univ y)

/-- `probOfANN` sums to `1` across classes whenever `a_y ≠ 0`. -/
@[simp] theorem sum_probOfANN_eq_one {d a_y : ℕ} [NeZero a_y] (Φ : NeuralNetwork.ANN)
    (act : ℝ → ℝ) (hin : Φ.inDim = d) (hout : Φ.outDim = a_y) (x : Fin d → ℝ) :
    ∑ y : Fin a_y, probOfANN Φ act hin hout x y = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

/-- Continuity of `probOfANN Φ act hin hout` in `x` for continuous activations `act`. -/
theorem continuous_probOfANN {d a_y : ℕ} [NeZero a_y] (Φ : NeuralNetwork.ANN) {act : ℝ → ℝ}
    (ha : Continuous act) (hin : Φ.inDim = d) (hout : Φ.outDim = a_y) :
    Continuous (probOfANN Φ act hin hout) :=
  continuous_univ_softmax.comp (Φ.continuous_realizeAt ha hin hout)

/-- Single-hidden-layer softmax classifier neural network `ℝ^{inDim} → ℝ^{hidDim} → ℝ^{outDim}`
with hidden affine weights `(W₁, b₁)` and output logit weights `(W₂, b₂)`. -/
@[ext]
structure SoftmaxClassifierNet (inDim hidDim outDim : ℕ) where
  /-- Input-to-hidden weight matrix `W₁ ∈ ℝ^{hidDim × inDim}`. -/
  W₁ : Matrix (Fin hidDim) (Fin inDim) ℝ
  /-- Hidden bias vector `b₁ ∈ ℝ^{hidDim}`. -/
  b₁ : Fin hidDim → ℝ
  /-- Hidden-to-output weight matrix `W₂ ∈ ℝ^{outDim × hidDim}`. -/
  W₂ : Matrix (Fin outDim) (Fin hidDim) ℝ
  /-- Output logit bias vector `b₂ ∈ ℝ^{outDim}`. -/
  b₂ : Fin outDim → ℝ

namespace SoftmaxClassifierNet

/-- Underlying depth-2 `NeuralNetwork.ANN` of a `SoftmaxClassifierNet`. -/
def toANN {d N a : ℕ} (net : SoftmaxClassifierNet d N a) : NeuralNetwork.ANN :=
  ⟨d, a, NeuralNetwork.ANNChain.cons ⟨net.W₁, net.b₁⟩
    (NeuralNetwork.ANNChain.single ⟨net.W₂, net.b₂⟩)⟩
@[simp, grind =] lemma inDim_toANN {d N a : ℕ} (net : SoftmaxClassifierNet d N a) :
    net.toANN.inDim = d := rfl
@[simp, grind =] lemma outDim_toANN {d N a : ℕ} (net : SoftmaxClassifierNet d N a) :
    net.toANN.outDim = a := rfl
@[simp, grind =] lemma length_toANN {d N a : ℕ} (net : SoftmaxClassifierNet d N a) :
    net.toANN.length = 2 := rfl

/-- Raw output logits produced by a `SoftmaxClassifierNet` with activation `act`. -/
def logits {d N a : ℕ} (net : SoftmaxClassifierNet d N a) (act : ℝ → ℝ)
    (x : Fin d → ℝ) : Fin a → ℝ := net.toANN.realize act x
lemma logits_def {d N a : ℕ} (net : SoftmaxClassifierNet d N a) (act : ℝ → ℝ)
    (x : Fin d → ℝ) : net.logits act x = net.toANN.realize act x := rfl
@[simp, grind =] lemma logits_apply {d N a : ℕ} (net : SoftmaxClassifierNet d N a) (act : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin a) : net.logits act x y =
      (∑ k : Fin N, net.W₂ y k * act ((net.W₁.mulVec x) k + net.b₁ k)) + net.b₂ y := rfl

/-- Continuity of `net.logits act` in `x` when `act` is continuous. -/
theorem continuous_logits {d N a : ℕ} (net : SoftmaxClassifierNet d N a) {act : ℝ → ℝ}
    (ha : Continuous act) : Continuous (net.logits act) := net.toANN.continuous_realize ha

/-- Softmax class probability vector predicted by `net` at input `x`. -/
def prob {d N a : ℕ} (net : SoftmaxClassifierNet d N a) (act : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin a) : ℝ :=
  (Finset.univ : Finset (Fin a)).softmax (net.logits act x) y
lemma prob_def {d N a : ℕ} (net : SoftmaxClassifierNet d N a) (act : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin a) :
    net.prob act x y = (Finset.univ : Finset (Fin a)).softmax (net.logits act x) y := rfl

/-- `net.prob` coincides with `probOfANN net.toANN`. -/
theorem prob_eq_probOfANN {d N a : ℕ} (net : SoftmaxClassifierNet d N a) (act : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin a) : net.prob act x y = probOfANN net.toANN act rfl rfl x y := rfl

/-- Every predicted class probability of `SoftmaxClassifierNet` is strictly positive (`a ≠ 0`). -/
theorem prob_pos {d N a : ℕ} [NeZero a] (net : SoftmaxClassifierNet d N a) (act : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin a) : 0 < net.prob act x y :=
  Finset.softmax_pos Finset.univ_nonempty _ y

/-- Every predicted class probability of `SoftmaxClassifierNet` is nonnegative. -/
theorem prob_nonneg {d N a : ℕ} (net : SoftmaxClassifierNet d N a) (act : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin a) : 0 ≤ net.prob act x y :=
  Finset.softmax_nonneg _ _ y

/-- Every predicted class probability of `SoftmaxClassifierNet` is at most `1`. -/
theorem prob_le_one {d N a : ℕ} (net : SoftmaxClassifierNet d N a) (act : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin a) : net.prob act x y ≤ 1 :=
  Finset.softmax_le_one _ (Finset.mem_univ y)

/-- Predicted class probabilities of `SoftmaxClassifierNet` sum to `1` (`a ≠ 0`). -/
@[simp] theorem sum_prob_eq_one {d N a : ℕ} [NeZero a] (net : SoftmaxClassifierNet d N a)
    (act : ℝ → ℝ) (x : Fin d → ℝ) : ∑ y : Fin a, net.prob act x y = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

/-- Continuity of `net.prob act` in `x` when `act` is continuous (`a ≠ 0`). -/
theorem continuous_prob {d N a : ℕ} [NeZero a] (net : SoftmaxClassifierNet d N a) {act : ℝ → ℝ}
    (ha : Continuous act) : Continuous (net.prob act) :=
  continuous_univ_softmax.comp (net.continuous_logits ha)

/-- Total scalar parameter dimension `N * d + (N + (a * N + a))` of `SoftmaxClassifierNet`. -/
def paramDim (d N a : ℕ) : ℕ := N * d + (N + (a * N + a))
lemma paramDim_def (d N a : ℕ) : paramDim d N a = N * d + (N + (a * N + a)) := rfl

/-- Explicit equivalence indexing all parameters `(W₁, b₁, W₂, b₂)` by `Fin (paramDim d N a)`. -/
def paramIndexEquiv (d N a : ℕ) :
    ((Fin N × Fin d) ⊕ Fin N ⊕ (Fin a × Fin N) ⊕ Fin a) ≃ Fin (paramDim d N a) :=
  (Equiv.sumCongr finProdFinEquiv
    (Equiv.sumCongr (Equiv.refl (Fin N))
      (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin a))))).trans
    (Equiv.trans (Equiv.sumCongr (Equiv.refl (Fin (N * d)))
      (Equiv.sumCongr (Equiv.refl (Fin N)) finSumFinEquiv))
      (Equiv.trans (Equiv.sumCongr (Equiv.refl (Fin (N * d))) finSumFinEquiv) finSumFinEquiv))

/-- Flatten a `SoftmaxClassifierNet` into a parameter vector `θ : Fin (paramDim d N a) → ℝ`. -/
def toParam {d N a : ℕ} (net : SoftmaxClassifierNet d N a) : Fin (paramDim d N a) → ℝ :=
  fun idx ↦ match (paramIndexEquiv d N a).symm idx with
    | Sum.inl p => net.W₁ p.1 p.2
    | Sum.inr (Sum.inl i) => net.b₁ i
    | Sum.inr (Sum.inr (Sum.inl p)) => net.W₂ p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr y)) => net.b₂ y

/-- Reconstruct a `SoftmaxClassifierNet` from a parameter vector `θ : Fin (paramDim d N a) → ℝ`. -/
def ofParam (d N a : ℕ) (θ : Fin (paramDim d N a) → ℝ) : SoftmaxClassifierNet d N a where
  W₁ := Matrix.of fun i j ↦ θ (paramIndexEquiv d N a (Sum.inl (i, j)))
  b₁ := fun i ↦ θ (paramIndexEquiv d N a (Sum.inr (Sum.inl i)))
  W₂ := Matrix.of fun y k ↦ θ (paramIndexEquiv d N a (Sum.inr (Sum.inr (Sum.inl (y, k)))))
  b₂ := fun y ↦ θ (paramIndexEquiv d N a (Sum.inr (Sum.inr (Sum.inr y))))

/-- Reconstructing from `net.toParam` recovers `net`. -/
@[simp] theorem ofParam_toParam {d N a : ℕ} (net : SoftmaxClassifierNet d N a) :
    ofParam d N a net.toParam = net := by ext i j <;> simp [ofParam, toParam]

/-- Flattening `ofParam d N a θ` recovers `θ`. -/
@[simp] theorem toParam_ofParam {d N a : ℕ} (θ : Fin (paramDim d N a) → ℝ) :
    (ofParam d N a θ).toParam = θ := by
  ext idx
  have hinv : ∀ r, (paramIndexEquiv d N a).symm idx = r → paramIndexEquiv d N a r = idx :=
    fun r hr ↦ by rw [← hr, Equiv.apply_symm_apply]
  rcases h : (paramIndexEquiv d N a).symm idx with p | i | p | y <;>
    simp [toParam, ofParam, h, hinv _ h]

/-- Each entry `θ ↦ (ofParam d N a θ).W₁ i j` is continuous. -/
theorem continuous_ofParam_W₁ (d N a : ℕ) (i : Fin N) (j : Fin d) :
    Continuous (fun θ : Fin (paramDim d N a) → ℝ ↦ (ofParam d N a θ).W₁ i j) :=
  continuous_apply _

/-- Each entry `θ ↦ (ofParam d N a θ).b₁ i` is continuous. -/
theorem continuous_ofParam_b₁ (d N a : ℕ) (i : Fin N) :
    Continuous (fun θ : Fin (paramDim d N a) → ℝ ↦ (ofParam d N a θ).b₁ i) := continuous_apply _

/-- Each entry `θ ↦ (ofParam d N a θ).W₂ y k` is continuous. -/
theorem continuous_ofParam_W₂ (d N a : ℕ) (y : Fin a) (k : Fin N) :
    Continuous (fun θ : Fin (paramDim d N a) → ℝ ↦ (ofParam d N a θ).W₂ y k) :=
  continuous_apply _

/-- Each entry `θ ↦ (ofParam d N a θ).b₂ y` is continuous. -/
theorem continuous_ofParam_b₂ (d N a : ℕ) (y : Fin a) :
    Continuous (fun θ : Fin (paramDim d N a) → ℝ ↦ (ofParam d N a θ).b₂ y) := continuous_apply _

/-- Parameterized conditional class probability map `G_θ(y | x)` of `SoftmaxClassifierNet`. -/
def paramProb (d N a : ℕ) (act : ℝ → ℝ) (θ : Fin (paramDim d N a) → ℝ)
    (x : Fin d → ℝ) (y : Fin a) : ℝ := (ofParam d N a θ).prob act x y
lemma paramProb_def (d N a : ℕ) (act : ℝ → ℝ) (θ : Fin (paramDim d N a) → ℝ)
    (x : Fin d → ℝ) (y : Fin a) : paramProb d N a act θ x y = (ofParam d N a θ).prob act x y := rfl

/-- Joint continuity of `paramProb d N a act` in `(θ, x)` whenever `act` is continuous. -/
theorem continuous_paramProb (d N a : ℕ) [NeZero a] {act : ℝ → ℝ} (ha : Continuous act) :
    Continuous (fun p : (Fin (paramDim d N a) → ℝ) × (Fin d → ℝ) ↦
      paramProb d N a act p.1 p.2) := by
  have hlogits : Continuous (fun p : (Fin (paramDim d N a) → ℝ) × (Fin d → ℝ) ↦
      (ofParam d N a p.1).logits act p.2) := by
    refine continuous_pi fun y ↦ ?_
    simp only [logits_apply, ofParam, Matrix.mulVec, dotProduct, Matrix.of_apply]; fun_prop
  exact continuous_univ_softmax.comp hlogits

/-- Joint continuity of a fixed class probability `(θ, x) ↦ paramProb d N a act θ x y`. -/
theorem continuous_paramProb_apply (d N a : ℕ) [NeZero a] {act : ℝ → ℝ} (ha : Continuous act)
    (y : Fin a) : Continuous (fun p : (Fin (paramDim d N a) → ℝ) × (Fin d → ℝ) ↦
      paramProb d N a act p.1 p.2 y) := (continuous_apply y).comp (continuous_paramProb d N a ha)

end SoftmaxClassifierNet

/-- Compact hypercube parameter box `[-R, R]^k` in `Fin k → ℝ`. -/
def paramBox (k : ℕ) (R : ℝ) : Set (Fin k → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-R) R
lemma paramBox_def (k : ℕ) (R : ℝ) : paramBox k R = Set.univ.pi fun _ ↦ Set.Icc (-R) R := rfl

/-- Every coordinate parameter box `paramBox k R` is compact. -/
theorem isCompact_paramBox (k : ℕ) (R : ℝ) : IsCompact (paramBox k R) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- For `0 ≤ R`, `paramBox k R` is nonempty. -/
theorem nonempty_paramBox (k : ℕ) {R : ℝ} (hR : 0 ≤ R) : (paramBox k R).Nonempty :=
  ⟨0, fun _ _ ↦ ⟨neg_nonpos.mpr hR, hR⟩⟩

/-- Every vector with `|θ i| ≤ R` for all coordinates lies in `paramBox k R`. -/
theorem mem_paramBox_of_le {k : ℕ} {R : ℝ} {θ : Fin k → ℝ} (h : ∀ i, |θ i| ≤ R) :
    θ ∈ paramBox k R := fun i _ ↦ abs_le.mp (h i)

/-- LSTM + MLP + Softmax sequence classifier pairing an `LstmCell` with a ReLU hidden affine layer
and a linear softmax readout layer. -/
@[ext]
structure LstmSoftmaxClassifier (inDim hidDim mlpDim outDim : ℕ) where
  /-- Recurrent LSTM feature extractor cell. -/
  cell : NeuralNetwork.LstmCell inDim hidDim
  /-- Hidden MLP affine layer with ReLU nonlinearity. -/
  fc1 : NeuralNetwork.AffineLayer hidDim mlpDim
  /-- Linear output logit layer preceding softmax. -/
  fc2 : NeuralNetwork.AffineLayer mlpDim outDim

namespace LstmSoftmaxClassifier

/-- Output logits computed from the final forward LSTM hidden state via ReLU MLP readout. -/
def logits {inDim hidDim mlpDim outDim seqLen : ℕ}
    (net : LstmSoftmaxClassifier inDim hidDim mlpDim outDim)
    (seq : Fin seqLen → Fin inDim → ℝ) : Fin outDim → ℝ :=
  net.fc2.eval (NeuralNetwork.multidimAct NeuralNetwork.relu
    (net.fc1.eval (net.cell.evalForwardFinal seq)))
lemma logits_def {inDim hidDim mlpDim outDim seqLen : ℕ}
    (net : LstmSoftmaxClassifier inDim hidDim mlpDim outDim)
    (seq : Fin seqLen → Fin inDim → ℝ) : net.logits seq = net.fc2.eval
      (NeuralNetwork.multidimAct NeuralNetwork.relu
        (net.fc1.eval (net.cell.evalForwardFinal seq))) := rfl

/-- Continuity of `net.logits` in the input sequence `seq`. -/
theorem continuous_logits {inDim hidDim mlpDim outDim seqLen : ℕ}
    (net : LstmSoftmaxClassifier inDim hidDim mlpDim outDim) :
    Continuous (net.logits (seqLen := seqLen)) :=
  net.fc2.continuous_eval.comp ((NeuralNetwork.continuous_multidimAct
    NeuralNetwork.continuous_relu).comp
      (net.fc1.continuous_eval.comp net.cell.continuous_evalForwardFinal))

/-- Softmax class probability distribution predicted by `LstmSoftmaxClassifier` on `seq`. -/
def prob {inDim hidDim mlpDim outDim seqLen : ℕ}
    (net : LstmSoftmaxClassifier inDim hidDim mlpDim outDim)
    (seq : Fin seqLen → Fin inDim → ℝ) (y : Fin outDim) : ℝ :=
  (Finset.univ : Finset (Fin outDim)).softmax (net.logits seq) y
lemma prob_def {inDim hidDim mlpDim outDim seqLen : ℕ}
    (net : LstmSoftmaxClassifier inDim hidDim mlpDim outDim)
    (seq : Fin seqLen → Fin inDim → ℝ) (y : Fin outDim) :
    net.prob seq y = (Finset.univ : Finset (Fin outDim)).softmax (net.logits seq) y := rfl

/-- Predicted class probabilities of `LstmSoftmaxClassifier` are positive (`outDim ≠ 0`). -/
theorem prob_pos {inDim hidDim mlpDim outDim seqLen : ℕ} [NeZero outDim]
    (net : LstmSoftmaxClassifier inDim hidDim mlpDim outDim)
    (seq : Fin seqLen → Fin inDim → ℝ) (y : Fin outDim) : 0 < net.prob seq y :=
  Finset.softmax_pos Finset.univ_nonempty _ y

/-- Predicted class probabilities of `LstmSoftmaxClassifier` are nonnegative. -/
theorem prob_nonneg {inDim hidDim mlpDim outDim seqLen : ℕ}
    (net : LstmSoftmaxClassifier inDim hidDim mlpDim outDim)
    (seq : Fin seqLen → Fin inDim → ℝ) (y : Fin outDim) : 0 ≤ net.prob seq y :=
  Finset.softmax_nonneg _ _ y

/-- Predicted class probabilities of `LstmSoftmaxClassifier` are at most `1`. -/
theorem prob_le_one {inDim hidDim mlpDim outDim seqLen : ℕ}
    (net : LstmSoftmaxClassifier inDim hidDim mlpDim outDim)
    (seq : Fin seqLen → Fin inDim → ℝ) (y : Fin outDim) : net.prob seq y ≤ 1 :=
  Finset.softmax_le_one _ (Finset.mem_univ y)

/-- Predicted class probabilities of `LstmSoftmaxClassifier` sum to `1` (`outDim ≠ 0`). -/
@[simp] theorem sum_prob_eq_one {inDim hidDim mlpDim outDim seqLen : ℕ} [NeZero outDim]
    (net : LstmSoftmaxClassifier inDim hidDim mlpDim outDim)
    (seq : Fin seqLen → Fin inDim → ℝ) : ∑ y : Fin outDim, net.prob seq y = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

/-- Continuity of `net.prob` in the input sequence `seq` (`outDim ≠ 0`). -/
theorem continuous_prob {inDim hidDim mlpDim outDim seqLen : ℕ} [NeZero outDim]
    (net : LstmSoftmaxClassifier inDim hidDim mlpDim outDim) :
    Continuous (net.prob (seqLen := seqLen)) := continuous_univ_softmax.comp net.continuous_logits

end LstmSoftmaxClassifier

end SoftmaxAndClassifiers

/-! ### Classifier Cross-Entropy, Uniform Log-Loss Bounds, Estimators, and Strong Consistency -/

section EstimatorsAndConsistency

/-- Uniform log-loss upper bound `-log (G θ x y) ≤ η` across `θ ∈ Θ`, `x ∈ K`, and `y : Fin a_y`.
-/
def IsUniformLogLossBounded {P : Type*} {d a_y : ℕ} (Θ : Set P) (K : Set (Fin d → ℝ))
    (G : P → (Fin d → ℝ) → Fin a_y → ℝ) (η : ℝ) : Prop :=
  ∀ θ ∈ Θ, ∀ x ∈ K, ∀ y : Fin a_y, -Real.log (G θ x y) ≤ η
lemma isUniformLogLossBounded_def {P : Type*} {d a_y : ℕ} (Θ : Set P) (K : Set (Fin d → ℝ))
    (G : P → (Fin d → ℝ) → Fin a_y → ℝ) (η : ℝ) :
    IsUniformLogLossBounded Θ K G η ↔ ∀ θ ∈ Θ, ∀ x ∈ K, ∀ y : Fin a_y, -Real.log (G θ x y) ≤ η :=
  Iff.rfl
@[simp, grind =] lemma isUniformLogLossBounded_iff {P : Type*} {d a_y : ℕ} (Θ : Set P)
    (K : Set (Fin d → ℝ)) (G : P → (Fin d → ℝ) → Fin a_y → ℝ) (η : ℝ) :
    IsUniformLogLossBounded Θ K G η ↔ ∀ θ ∈ Θ, ∀ x ∈ K, ∀ y : Fin a_y, -Real.log (G θ x y) ≤ η :=
  Iff.rfl

/-- **Compactness implies uniform log-loss boundedness**: for a `SoftmaxClassifierNet` family
with continuous activation `act` and nonempty output alphabet (`a_y ≠ 0`), any compact parameter
set `Θ` and compact input set `K` admit a finite uniform upper bound `η` on `-log (G_θ(y | x))`. -/
theorem exists_uniformLogLossBound_of_isCompact (d N a_y : ℕ) [NeZero a_y] {act : ℝ → ℝ}
    (ha : Continuous act) {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)}
    {K : Set (Fin d → ℝ)} (hΘ : IsCompact Θ) (hK : IsCompact K) :
    ∃ η : ℝ, IsUniformLogLossBounded Θ K (SoftmaxClassifierNet.paramProb d N a_y act) η := by
  rcases (Θ ×ˢ K).eq_empty_or_nonempty with h_empty | h_ne
  · exact ⟨0, fun θ hθ x hx _ ↦ False.elim (by simpa [h_empty] using Set.mk_mem_prod hθ hx)⟩
  · have h_max : ∀ y : Fin a_y, ∃ p ∈ Θ ×ˢ K,
        IsMaxOn (fun q ↦ -Real.log (SoftmaxClassifierNet.paramProb d N a_y act q.1 q.2 y))
          (Θ ×ˢ K) p := fun y ↦
      (hΘ.prod hK).exists_isMaxOn h_ne (((SoftmaxClassifierNet.continuous_paramProb_apply
        d N a_y ha y).log fun q ↦
          ((SoftmaxClassifierNet.ofParam d N a_y q.1).prob_pos act q.2 y).ne').neg).continuousOn
    choose p_max hp_max using h_max
    refine ⟨Finset.univ.sup' Finset.univ_nonempty
      (fun y ↦ -Real.log (SoftmaxClassifierNet.paramProb d N a_y act (p_max y).1 (p_max y).2 y)),
      fun θ hθ x hx y ↦ ((hp_max y).2 (Set.mk_mem_prod hθ hx)).trans (Finset.le_sup' (fun y' ↦
        -Real.log (SoftmaxClassifierNet.paramProb d N a_y act (p_max y').1 (p_max y').2 y'))
        (Finset.mem_univ y))⟩

/-- Population classifier cross-entropy `CE(G(Y | X)) = -E_P[log G(Y | X)]`. -/
def classifierCE {Ω : Type*} [MeasurableSpace Ω] {d a_y : ℕ} (P : Measure Ω)
    (X : Ω → Fin d → ℝ) (Y : Ω → Fin a_y) (G : (Fin d → ℝ) → Fin a_y → ℝ) : ℝ :=
  ∫ ω, -Real.log (G (X ω) (Y ω)) ∂P
lemma classifierCE_def {Ω : Type*} [MeasurableSpace Ω] {d a_y : ℕ} (P : Measure Ω)
    (X : Ω → Fin d → ℝ) (Y : Ω → Fin a_y) (G : (Fin d → ℝ) → Fin a_y → ℝ) :
    classifierCE P X Y G = ∫ ω, -Real.log (G (X ω) (Y ω)) ∂P := rfl

/-- Empirical classifier cross-entropy `CÊ_n(G(Y | X)) = -(1/n) ∑_{i=0}^{n-1} log G(y_i | x_i)`. -/
def empiricalClassifierCE {d a_y : ℕ} (X : ℕ → Fin d → ℝ) (Y : ℕ → Fin a_y)
    (G : (Fin d → ℝ) → Fin a_y → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, -Real.log (G (X i) (Y i))
lemma empiricalClassifierCE_def {d a_y : ℕ} (X : ℕ → Fin d → ℝ) (Y : ℕ → Fin a_y)
    (G : (Fin d → ℝ) → Fin a_y → ℝ) (n : ℕ) : empiricalClassifierCE X Y G n =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, -Real.log (G (X i) (Y i)) := rfl
@[simp, grind =] lemma empiricalClassifierCE_zero {d a_y : ℕ} (X : ℕ → Fin d → ℝ) (Y : ℕ → Fin a_y)
    (G : (Fin d → ℝ) → Fin a_y → ℝ) : empiricalClassifierCE X Y G 0 = 0 := by
  simp [empiricalClassifierCE_def]
lemma empiricalClassifierCE_succ {d a_y : ℕ} (X : ℕ → Fin d → ℝ) (Y : ℕ → Fin a_y)
    (G : (Fin d → ℝ) → Fin a_y → ℝ) (n : ℕ) :
    empiricalClassifierCE X Y G (n + 1) = ((n + 1 : ℕ) : ℝ)⁻¹ *
      ((∑ i ∈ Finset.range n, -Real.log (G (X i) (Y i))) + -Real.log (G (X n) (Y n))) := by
  rw [empiricalClassifierCE_def, Finset.sum_range_succ]

/-- Nonnegativity of empirical classifier cross-entropy when `G` takes values in `(0, 1]`. -/
theorem empiricalClassifierCE_nonneg {d a_y : ℕ} (X : ℕ → Fin d → ℝ) (Y : ℕ → Fin a_y)
    {G : (Fin d → ℝ) → Fin a_y → ℝ} (hpos : ∀ i, 0 < G (X i) (Y i))
    (hle : ∀ i, G (X i) (Y i) ≤ 1) (n : ℕ) : 0 ≤ empiricalClassifierCE X Y G n := by
  rw [empiricalClassifierCE_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ neg_nonneg.mpr (Real.log_nonpos (hpos i).le (hle i)))

/-- Continuity of empirical classifier cross-entropy in the flattened network parameters `θ`. -/
theorem continuous_empiricalClassifierCE_param {d N a_y : ℕ} [NeZero a_y] {act : ℝ → ℝ}
    (ha : Continuous act) (X : ℕ → Fin d → ℝ) (Y : ℕ → Fin a_y) (n : ℕ) :
    Continuous (fun θ : Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ ↦
      empiricalClassifierCE X Y (SoftmaxClassifierNet.paramProb d N a_y act θ) n) := by
  simp only [empiricalClassifierCE_def]
  have hterm : ∀ i : ℕ, Continuous (fun θ : Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ ↦
      -Real.log (SoftmaxClassifierNet.paramProb d N a_y act θ (X i) (Y i))) := fun i ↦
    (((SoftmaxClassifierNet.continuous_paramProb_apply d N a_y ha (Y i)).comp
      (continuous_id.prodMk continuous_const)).log fun θ ↦
      ((SoftmaxClassifierNet.ofParam d N a_y θ).prob_pos act (X i) (Y i)).ne').neg
  fun_prop

private lemma snd_real_singleton_eq_sum_fin {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (y : Y) :
    ρ.snd.real {y} = ∑ x : X, ρ.real {(x, y)} := by
  have hsnd : ρ.snd {y} = ∑ x : X, ρ {(x, y)} := by
    rw [Measure.snd_apply (measurableSet_singleton y), show Prod.snd ⁻¹' ({y} : Set Y) =
        ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
      ext ⟨x', y'⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product_right,
      Finset.sum_singleton]
  rw [Measure.real, hsnd, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]; rfl

/-- **Classifier cross-entropy gap identity**: for a positive conditional model `G (φ u)`,
`CE(G(Y | φ ∘ U)) - H(Y | U) = ∑ u, P(U = u) D_{KL}(P(Y | U = u) ‖ G(· | φ u))`. -/
theorem classifierCE_sub_condEntropyRVReal_eq {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y} (hU : AEMeasurable U P)
    (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ) {G : (Fin d → ℝ) → Fin a_y → ℝ}
    (hG_pos : ∀ u : α, ∀ y : Fin a_y, 0 < G (φ u) y) :
    classifierCE P (φ ∘ U) Y G - InformationTheory.condEntropyRVReal Y U P =
      ∑ u : α, (P.map U).real {u} * InformationTheory.discreteKLDiv
        (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u}) (G (φ u)) := by
  set ρ : Measure (Fin a_y × α) := P.map fun ω ↦ (Y ω, U ω)
  have hsnd_eq : ρ.snd = P.map U := Measure.snd_map_prodMk₀ hY hU
  let f : Fin a_y × α → ℝ := fun z ↦ -Real.log (G (φ z.2) z.1)
  have hce : classifierCE P (φ ∘ U) Y G =
      ∑ u : α, ∑ y : Fin a_y, ρ.real {(y, u)} * (-Real.log (G (φ u) y)) := by
    rw [classifierCE_def]; change ∫ ω, f (Y ω, U ω) ∂P = _
    rw [← integral_map (hY.prodMk hU) Measurable.of_discrete.aestronglyMeasurable,
      integral_fintype Integrable.of_finite, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [f]; rw [smul_eq_mul]
  rw [hce, InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
    ← Finset.sum_sub_distrib]
  change (∑ u : α, (∑ y : Fin a_y, ρ.real {(y, u)} * (-Real.log (G (φ u) y)) -
      ∑ y : Fin a_y, ρ.real {(y, u)} * Real.log (ρ.snd.real {u} / ρ.real {(y, u)}))) = _
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hsnd_eq]
  have hmarg : (P.map U).real {u} = ∑ y : Fin a_y, ρ.real {(y, u)} := by
    rw [← hsnd_eq]; exact snd_real_singleton_eq_sum_fin ρ u
  by_cases hu0 : (P.map U).real {u} = 0
  · have hy0 : ∀ y : Fin a_y, ρ.real {(y, u)} = 0 := fun y ↦ by
      have hle : ρ.real {(y, u)} ≤ ∑ y' : Fin a_y, ρ.real {(y', u)} :=
        Finset.single_le_sum (f := fun y' ↦ ρ.real {(y', u)})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ y)
      exact le_antisymm (hle.trans_eq (hmarg.symm.trans hu0)) measureReal_nonneg
    simp [hu0, hy0]
  · have hu_pos : 0 < (P.map U).real {u} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hu0)
    rw [InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hyu0 : ρ.real {(y, u)} = 0
    · simp [hyu0]
    · have hyu_pos : 0 < ρ.real {(y, u)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hyu0)
      rw [Real.log_div (div_pos hyu_pos hu_pos).ne' (hG_pos u y).ne',
        Real.log_div hyu_pos.ne' hu_pos.ne', Real.log_div hu_pos.ne' hyu_pos.ne']
      field_simp [hu_pos.ne', hyu_pos.ne', (hG_pos u y).ne']; ring

/-- **Classifier Gibbs inequality**: for any positive simplex model `G (φ u)`,
`H(Y | U) ≤ CE(G(Y | φ ∘ U))`. -/
theorem condEntropyRVReal_le_classifierCE {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → α} {Y : Ω → Fin a_y} (hU : AEMeasurable U P)
    (hY : AEMeasurable Y P) (φ : α → Fin d → ℝ) {G : (Fin d → ℝ) → Fin a_y → ℝ}
    (hG_pos : ∀ u : α, ∀ y : Fin a_y, 0 < G (φ u) y)
    (hG_sum : ∀ u : α, ∑ y : Fin a_y, G (φ u) y = 1) :
    InformationTheory.condEntropyRVReal Y U P ≤ classifierCE P (φ ∘ U) Y G := by
  have hgap := classifierCE_sub_condEntropyRVReal_eq hU hY φ hG_pos
  have hnn : 0 ≤ ∑ u : α, (P.map U).real {u} * InformationTheory.discreteKLDiv
      (fun y ↦ (P.map fun ω ↦ (Y ω, U ω)).real {(y, u)} / (P.map U).real {u}) (G (φ u)) := by
    refine Finset.sum_nonneg fun u _ ↦ ?_
    by_cases hu0 : (P.map U).real {u} = 0
    · simp [hu0]
    · have hu_pos : 0 < (P.map U).real {u} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hu0)
      refine mul_nonneg hu_pos.le (InformationTheory.discreteKLDiv_nonneg
        (fun y ↦ div_nonneg measureReal_nonneg hu_pos.le) (fun y ↦ (hG_pos u y).le) ?_
        (hG_sum u) (fun y hy ↦ False.elim ((hG_pos u y).ne' hy)))
      rw [← Finset.sum_div, ← snd_real_singleton_eq_sum_fin (P.map fun ω ↦ (Y ω, U ω)) u,
        Measure.snd_map_prodMk₀ hY hU, div_self hu_pos.ne']
  linarith

/-- Empirical plug-in probability mass `N_n(a) / n` of symbol `a` in the first `n` samples. -/
def plugInProb {α : Type*} [DecidableEq α] (X : ℕ → α) (n : ℕ) (a : α) : ℝ :=
  ((Finset.range n).filter (fun i ↦ X i = a)).card / (n : ℝ)
lemma plugInProb_def {α : Type*} [DecidableEq α] (X : ℕ → α) (n : ℕ) (a : α) :
    plugInProb X n a = ((Finset.range n).filter (fun i ↦ X i = a)).card / (n : ℝ) := rfl
@[simp, grind =] lemma plugInProb_zero {α : Type*} [DecidableEq α] (X : ℕ → α) (a : α) :
    plugInProb X 0 a = 0 := by simp [plugInProb_def]

theorem plugInProb_nonneg {α : Type*} [DecidableEq α] (X : ℕ → α) (n : ℕ) (a : α) :
    0 ≤ plugInProb X n a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem plugInProb_le_one {α : Type*} [DecidableEq α] (X : ℕ → α) (n : ℕ) (a : α) :
    plugInProb X n a ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [plugInProb_def, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- Classical plug-in entropy estimator `∑ a, -p̂_n(a) log p̂_n(a)` on a finite alphabet. -/
def plugInEntropyEst {α : Type*} [Fintype α] [DecidableEq α] (X : ℕ → α) (n : ℕ) : ℝ :=
  ∑ a : α, Real.negMulLog (plugInProb X n a)
lemma plugInEntropyEst_def {α : Type*} [Fintype α] [DecidableEq α] (X : ℕ → α) (n : ℕ) :
    plugInEntropyEst X n = ∑ a : α, Real.negMulLog (plugInProb X n a) := rfl
@[simp, grind =] lemma plugInEntropyEst_zero {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) : plugInEntropyEst X 0 = 0 := by simp [plugInEntropyEst_def]

theorem plugInEntropyEst_nonneg {α : Type*} [Fintype α] [DecidableEq α] (X : ℕ → α) (n : ℕ) :
    0 ≤ plugInEntropyEst X n := Finset.sum_nonneg fun a _ ↦
  Real.negMulLog_nonneg (plugInProb_nonneg X n a) (plugInProb_le_one X n a)

/-- **Neural Joint Entropy Estimator (`NJEE`)**:
`Ĥ_n(X) = Ĥ_n(X_1) + ∑_{m=2}^{d_x} CÊ_n(G_m(X_m | X^{m-1}))`. -/
def njeeEstimator {d_x : ℕ} [NeZero d_x] {a : Fin d_x → ℕ}
    (h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ) (G : ∀ m : Fin d_x, (Fin m.1 → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (n : ℕ) : ℝ :=
  h1Est (fun i ↦ X i 0) n + ∑ m : Fin d_x, if 0 < m.1 then
    empiricalClassifierCE (fun i ↦ prefixFinReal m (X i)) (fun i ↦ X i m) (G m) n else 0
lemma njeeEstimator_def {d_x : ℕ} [NeZero d_x] {a : Fin d_x → ℕ}
    (h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ) (G : ∀ m : Fin d_x, (Fin m.1 → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (n : ℕ) : njeeEstimator h1Est G X n =
      h1Est (fun i ↦ X i 0) n + ∑ m : Fin d_x, if 0 < m.1 then
        empiricalClassifierCE (fun i ↦ prefixFinReal m (X i)) (fun i ↦ X i m) (G m) n else 0 := rfl

/-- Unfolding `njeeEstimator` in the successor-dimension case `d_x = k + 1`. -/
theorem njeeEstimator_succ {k : ℕ} {a : Fin (k + 1) → ℕ}
    (h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ) (G : ∀ m : Fin (k + 1), (Fin m.1 → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin (k + 1), Fin (a m)) (n : ℕ) : njeeEstimator h1Est G X n =
      h1Est (fun i ↦ X i 0) n + ∑ m : Fin k, empiricalClassifierCE
        (fun i ↦ prefixFinReal m.succ (X i)) (fun i ↦ X i m.succ) (G m.succ) n := by
  rw [njeeEstimator_def, Fin.sum_univ_succ]; simp

/-- Algorithmic `NJEE` estimator minimizing empirical classifier cross-entropy over `Θ m`. -/
def njeeAlgoEst {d_x : ℕ} [NeZero d_x] {a : Fin d_x → ℕ} {P_param : Fin d_x → Type*}
    (h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ) (Θ : ∀ m : Fin d_x, Set (P_param m))
    (G : ∀ m : Fin d_x, P_param m → (Fin m.1 → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (n : ℕ) : ℝ :=
  h1Est (fun i ↦ X i 0) n + ∑ m : Fin d_x, if 0 < m.1 then sInf ((fun θ ↦
    empiricalClassifierCE (fun i ↦ prefixFinReal m (X i)) (fun i ↦ X i m) (G m θ) n) '' Θ m)
    else 0
lemma njeeAlgoEst_def {d_x : ℕ} [NeZero d_x] {a : Fin d_x → ℕ} {P_param : Fin d_x → Type*}
    (h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ) (Θ : ∀ m : Fin d_x, Set (P_param m))
    (G : ∀ m : Fin d_x, P_param m → (Fin m.1 → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (n : ℕ) : njeeAlgoEst h1Est Θ G X n =
      h1Est (fun i ↦ X i 0) n + ∑ m : Fin d_x, if 0 < m.1 then sInf ((fun θ ↦
        empiricalClassifierCE (fun i ↦ prefixFinReal m (X i)) (fun i ↦ X i m) (G m θ) n) ''
          Θ m) else 0 := rfl

/-- **Conditional Neural Joint Entropy Estimator (`C-NJEE`)**:
`Ĥ_n(X | Y) = ∑_{m=1}^{d_x} CÊ_n(G_m(X_m | Y, X^{m-1}))`. -/
def cnjeeEstimator {d_x d_y : ℕ} {a : Fin d_x → ℕ}
    (G : ∀ m : Fin d_x, (Fin (d_y + m.1) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (n : ℕ) : ℝ :=
  ∑ m : Fin d_x, empiricalClassifierCE
    (fun i ↦ condPrefixFinReal m (Y i) (X i)) (fun i ↦ X i m) (G m) n
lemma cnjeeEstimator_def {d_x d_y : ℕ} {a : Fin d_x → ℕ}
    (G : ∀ m : Fin d_x, (Fin (d_y + m.1) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (n : ℕ) :
    cnjeeEstimator G X Y n = ∑ m : Fin d_x, empiricalClassifierCE
      (fun i ↦ condPrefixFinReal m (Y i) (X i)) (fun i ↦ X i m) (G m) n := rfl

/-- Algorithmic `C-NJEE` estimator minimizing empirical conditional cross-entropy over `Θ m`. -/
def cnjeeAlgoEst {d_x d_y : ℕ} {a : Fin d_x → ℕ} {P_param : Fin d_x → Type*}
    (Θ : ∀ m : Fin d_x, Set (P_param m))
    (G : ∀ m : Fin d_x, P_param m → (Fin (d_y + m.1) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (n : ℕ) : ℝ :=
  ∑ m : Fin d_x, sInf ((fun θ ↦ empiricalClassifierCE
    (fun i ↦ condPrefixFinReal m (Y i) (X i)) (fun i ↦ X i m) (G m θ) n) '' Θ m)
lemma cnjeeAlgoEst_def {d_x d_y : ℕ} {a : Fin d_x → ℕ} {P_param : Fin d_x → Type*}
    (Θ : ∀ m : Fin d_x, Set (P_param m))
    (G : ∀ m : Fin d_x, P_param m → (Fin (d_y + m.1) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (n : ℕ) :
    cnjeeAlgoEst Θ G X Y n = ∑ m : Fin d_x, sInf ((fun θ ↦ empiricalClassifierCE
      (fun i ↦ condPrefixFinReal m (Y i) (X i)) (fun i ↦ X i m) (G m θ) n) '' Θ m) := rfl

/-- Neural mutual information estimator `Î_n(X; Y) = Ĥ_n(X) - Ĥ_n(X | Y)`. -/
def njeeMIEst {d_x d_y : ℕ} [NeZero d_x] {a : Fin d_x → ℕ}
    (h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ)
    (G_marg : ∀ m : Fin d_x, (Fin m.1 → ℝ) → Fin (a m) → ℝ)
    (G_cond : ∀ m : Fin d_x, (Fin (d_y + m.1) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (n : ℕ) : ℝ :=
  njeeEstimator h1Est G_marg X n - cnjeeEstimator G_cond X Y n
lemma njeeMIEst_def {d_x d_y : ℕ} [NeZero d_x] {a : Fin d_x → ℕ}
    (h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ)
    (G_marg : ∀ m : Fin d_x, (Fin m.1 → ℝ) → Fin (a m) → ℝ)
    (G_cond : ∀ m : Fin d_x, (Fin (d_y + m.1) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (n : ℕ) :
    njeeMIEst h1Est G_marg G_cond X Y n =
      njeeEstimator h1Est G_marg X n - cnjeeEstimator G_cond X Y n := rfl

/-- Conditional mutual information estimator `Î_n(X; Y | Z) = Ĥ_n(X | Z) - Ĥ_n(X | Z, Y)`. -/
def cnjeeCMIEst {d_x d_y d_z : ℕ} {a : Fin d_x → ℕ}
    (G_Z : ∀ m : Fin d_x, (Fin (d_z + m.1) → ℝ) → Fin (a m) → ℝ)
    (G_ZY : ∀ m : Fin d_x, (Fin (d_z + (d_y + m.1)) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (Z : ℕ → Fin d_z → ℝ)
    (n : ℕ) : ℝ :=
  cnjeeEstimator G_Z X Z n - ∑ m : Fin d_x, empiricalClassifierCE
    (fun i ↦ condTwoPrefixFinReal m (Z i) (Y i) (X i)) (fun i ↦ X i m) (G_ZY m) n
lemma cnjeeCMIEst_def {d_x d_y d_z : ℕ} {a : Fin d_x → ℕ}
    (G_Z : ∀ m : Fin d_x, (Fin (d_z + m.1) → ℝ) → Fin (a m) → ℝ)
    (G_ZY : ∀ m : Fin d_x, (Fin (d_z + (d_y + m.1)) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (Z : ℕ → Fin d_z → ℝ)
    (n : ℕ) : cnjeeCMIEst G_Z G_ZY X Y Z n = cnjeeEstimator G_Z X Z n - ∑ m : Fin d_x,
      empiricalClassifierCE (fun i ↦ condTwoPrefixFinReal m (Z i) (Y i) (X i))
        (fun i ↦ X i m) (G_ZY m) n := rfl

/-- `C-NJEE` transfer entropy estimator
`TÊ_{X → Y} = Î_n(Y_{(t+1)}; X_{(t)}^{(k)} | Y_{(t)}^{(l)})`. -/
def cnjeeTEEst {d_y k l d_x d_y' : ℕ} {b : Fin d_y → ℕ}
    (G_Ypast : ∀ m : Fin d_y, (Fin ((l + 1) * d_y' + m.1) → ℝ) → Fin (b m) → ℝ)
    (G_both : ∀ m : Fin d_y,
      (Fin ((l + 1) * d_y' + ((k + 1) * d_x + m.1)) → ℝ) → Fin (b m) → ℝ)
    (Y_future : ℕ → ∀ m : Fin d_y, Fin (b m)) (X_past : ℕ → Fin (k + 1) → Fin d_x → ℝ)
    (Y_past : ℕ → Fin (l + 1) → Fin d_y' → ℝ) (n : ℕ) : ℝ :=
  cnjeeCMIEst G_Ypast G_both Y_future
    (fun i ↦ flattenSeq (X_past i)) (fun i ↦ flattenSeq (Y_past i)) n
lemma cnjeeTEEst_def {d_y k l d_x d_y' : ℕ} {b : Fin d_y → ℕ}
    (G_Ypast : ∀ m : Fin d_y, (Fin ((l + 1) * d_y' + m.1) → ℝ) → Fin (b m) → ℝ)
    (G_both : ∀ m : Fin d_y,
      (Fin ((l + 1) * d_y' + ((k + 1) * d_x + m.1)) → ℝ) → Fin (b m) → ℝ)
    (Y_future : ℕ → ∀ m : Fin d_y, Fin (b m)) (X_past : ℕ → Fin (k + 1) → Fin d_x → ℝ)
    (Y_past : ℕ → Fin (l + 1) → Fin d_y' → ℝ) (n : ℕ) :
    cnjeeTEEst G_Ypast G_both Y_future X_past Y_past n = cnjeeCMIEst G_Ypast G_both Y_future
      (fun i ↦ flattenSeq (X_past i)) (fun i ↦ flattenSeq (Y_past i)) n := rfl

/-- Classical almost-sure sequential strong consistency: `est n ω → H` almost surely. -/
def IsStronglyConsistentSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (est : ℕ → Ω → ℝ) (H : ℝ) : Prop := ∀ᵐ ω ∂P, Tendsto (fun n ↦ est n ω) atTop (nhds H)
lemma isStronglyConsistentSeq_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (est : ℕ → Ω → ℝ) (H : ℝ) :
    IsStronglyConsistentSeq P est H ↔ ∀ᵐ ω ∂P, Tendsto (fun n ↦ est n ω) atTop (nhds H) := Iff.rfl

/-- Parameterized approximation strong consistency: for every `ε, δ, C > 0`, there exists a model
choice `κ` whose sample estimate stays within `C * ε + δ` of `H` eventually almost surely. -/
def IsStronglyConsistentApprox {Ω K : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (est : K → ℕ → Ω → ℝ) (H : ℝ) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∀ C > 0, ∃ κ : K, ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, |H - est κ n ω| ≤ C * ε + δ
lemma isStronglyConsistentApprox_def {Ω K : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (est : K → ℕ → Ω → ℝ) (H : ℝ) : IsStronglyConsistentApprox P est H ↔ ∀ ε > 0, ∀ δ > 0,
      ∀ C > 0, ∃ κ : K, ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, |H - est κ n ω| ≤ C * ε + δ := Iff.rfl

/-- Almost-sure convergence of a fixed estimator implies `IsStronglyConsistentApprox`. -/
theorem isStronglyConsistentApprox_of_seq {Ω K : Type*} [MeasurableSpace Ω] [Nonempty K]
    {P : Measure Ω} {est : ℕ → Ω → ℝ} {H : ℝ} (hseq : IsStronglyConsistentSeq P est H) :
    IsStronglyConsistentApprox P (fun (_ : K) ↦ est) H := by
  intro ε hε δ hδ C hC
  refine ⟨Classical.arbitrary K, ?_⟩
  filter_upwards [hseq] with ω hω
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω (C * ε + δ) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [abs_sub_comm, ← Real.dist_eq]
  exact (hN n hn).le

end EstimatorsAndConsistency

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) two_pos)
    (Real.cosh_pos x)

/-- Positive and negative witnesses for `IsUniformLogLossBounded` on `SoftmaxClassifierNet 2 3 2`.
-/
theorem exists_uniformLogLossBounded_pos_and_neg :
    (∃ η : ℝ, IsUniformLogLossBounded (paramBox (SoftmaxClassifierNet.paramDim 2 3 2) 1)
      (paramBox 2 1) (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid) η) ∧
    (∀ η : ℝ, ¬ IsUniformLogLossBounded
      (Set.univ : Set (Fin (SoftmaxClassifierNet.paramDim 2 3 2) → ℝ))
      (paramBox 2 1) (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid) η) := by
  refine ⟨exists_uniformLogLossBound_of_isCompact 2 3 2
      (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous
      (isCompact_paramBox _ 1) (isCompact_paramBox 2 1), fun η hbd ↦ ?_⟩
  let net : SoftmaxClassifierNet 2 3 2 := ⟨0, 0, 0, fun y ↦ if y = 0 then 0 else max η 0 + 1⟩
  have hlog_le := hbd net.toParam (Set.mem_univ _) 0
    (mem_paramBox_of_le (R := 1) fun _ ↦ by norm_num) 0
  have hprob_eq : SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid net.toParam 0 0 =
      1 / (1 + Real.exp (max η 0 + 1)) := by
    rw [SoftmaxClassifierNet.paramProb_def, SoftmaxClassifierNet.ofParam_toParam,
      SoftmaxClassifierNet.prob_def, Finset.softmax_apply, Fin.sum_univ_two]; simp [net]
  have hlt : η < -Real.log (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid net.toParam 0 0) := by
    rw [hprob_eq, one_div, Real.log_inv, neg_neg]
    calc η ≤ max η 0 := le_max_left η 0
      _ < max η 0 + 1 := lt_add_one _
      _ = Real.log (Real.exp (max η 0 + 1)) := (Real.log_exp _).symm
      _ < Real.log (1 + Real.exp (max η 0 + 1)) := Real.log_lt_log (Real.exp_pos _) (by linarith)
  linarith

/-- Nontrivial witness for `SoftmaxClassifierNet 2 3 2` with nonzero weights, strictly positive
simplex outputs, and distinct predictions across distinct inputs. -/
theorem exists_softmaxClassifierNet_nontrivial :
    ∃ (net : SoftmaxClassifierNet 2 3 2) (x₀ x₁ : Fin 2 → ℝ),
      net.W₁ ≠ 0 ∧ net.W₂ ≠ 0 ∧ x₀ ≠ x₁ ∧ (∀ y : Fin 2, 0 < net.prob Real.sigmoid x₀ y) ∧
      (∑ y : Fin 2, net.prob Real.sigmoid x₀ y = 1) ∧
      net.prob Real.sigmoid x₀ ≠ net.prob Real.sigmoid x₁ := by
  let net : SoftmaxClassifierNet 2 3 2 :=
    ⟨Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, 0,
     Matrix.of fun y k ↦ if y.1 = 0 ∧ k.1 = 0 then 2 else 0, 0⟩
  let x₀ : Fin 2 → ℝ := fun _ ↦ 0
  let x₁ : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 0
  refine ⟨net, x₀, x₁,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp [net] at this,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp [net] at this,
    fun h ↦ by have := congrFun h 0; simp [x₀, x₁] at this,
    fun y ↦ net.prob_pos Real.sigmoid x₀ y, net.sum_prob_eq_one Real.sigmoid x₀, fun hprob ↦ ?_⟩
  have hratio : ∀ x : Fin 2 → ℝ, net.prob Real.sigmoid x 0 / net.prob Real.sigmoid x 1 =
      Real.exp (net.logits Real.sigmoid x 0 - net.logits Real.sigmoid x 1) := fun x ↦ by
    simp only [SoftmaxClassifierNet.prob_def, Finset.softmax_apply]
    rw [div_div_div_cancel_right₀ (Finset.sum_exp_pos Finset.univ_nonempty _).ne', Real.exp_sub]
  have hlog : net.logits Real.sigmoid x₀ 0 - net.logits Real.sigmoid x₀ 1 =
      net.logits Real.sigmoid x₁ 0 - net.logits Real.sigmoid x₁ 1 := Real.exp_injective (by
    rw [← hratio x₀, ← hratio x₁, congrFun hprob 0, congrFun hprob 1])
  have hl00 : net.logits Real.sigmoid x₀ 0 = 2 * Real.sigmoid 0 := by
    simp [net, Matrix.mulVec, dotProduct, x₀]
  have hl01 : net.logits Real.sigmoid x₀ 1 = 0 := by simp [net]
  have hl10 : net.logits Real.sigmoid x₁ 0 = 2 * Real.sigmoid 2 := by
    simp [net, Matrix.mulVec, dotProduct, x₁]
  have hl11 : net.logits Real.sigmoid x₁ 1 = 0 := by simp [net]
  have hsig : Real.sigmoid 0 < Real.sigmoid 2 := Real.sigmoid_lt (by norm_num)
  linarith

/-- Nontrivial witness for `LstmSoftmaxClassifier 2 3 2 2` with nonzero weights, strictly positive
simplex outputs, and distinct predictions across distinct length-1 sequences. -/
theorem exists_lstmSoftmaxClassifier_nontrivial :
    ∃ (net : LstmSoftmaxClassifier 2 3 2 2) (seq₀ seq₁ : Fin 1 → Fin 2 → ℝ),
      net.cell.inputGate.inWeight ≠ 0 ∧ seq₀ ≠ seq₁ ∧ (∀ y : Fin 2, 0 < net.prob seq₀ y) ∧
      (∑ y : Fin 2, net.prob seq₀ y = 1) ∧ net.prob seq₀ ≠ net.prob seq₁ := by
  let g : NeuralNetwork.LstmGate 2 3 :=
    ⟨Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0, 0, 0⟩
  let net : LstmSoftmaxClassifier 2 3 2 2 :=
    ⟨⟨g, g, g, g⟩, ⟨Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0, 0⟩,
      ⟨Matrix.of fun y k ↦ if y.1 = 0 ∧ k.1 = 0 then 1 else 0, 0⟩⟩
  let seq₀ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 0
  let seq₁ : Fin 1 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
  refine ⟨net, seq₀, seq₁,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp [net, g] at this,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp [seq₀, seq₁] at this,
    fun y ↦ net.prob_pos seq₀ y, net.sum_prob_eq_one seq₀, fun hprob ↦ ?_⟩
  have hratio : ∀ seq : Fin 1 → Fin 2 → ℝ, net.prob seq 0 / net.prob seq 1 =
      Real.exp (net.logits seq 0 - net.logits seq 1) := fun seq ↦ by
    simp only [LstmSoftmaxClassifier.prob_def, Finset.softmax_apply]
    rw [div_div_div_cancel_right₀ (Finset.sum_exp_pos Finset.univ_nonempty _).ne', Real.exp_sub]
  have hlog : net.logits seq₀ 0 - net.logits seq₀ 1 =
      net.logits seq₁ 0 - net.logits seq₁ 1 := Real.exp_injective (by
    rw [← hratio seq₀, ← hratio seq₁, congrFun hprob 0, congrFun hprob 1])
  have hlast1 : Fin.last 1 = (0 : Fin 1).succ := rfl
  have hcs0 : (0 : Fin 1).castSucc = 0 := rfl
  have hgate1 : g.preact (seq₁ 0) 0 0 = 1 := by
    simp [g, NeuralNetwork.LstmGate.preact_apply, Matrix.mulVec, dotProduct, seq₁]
  have hhid0 : net.cell.evalForwardFinal seq₀ 0 = 0 := by
    rw [NeuralNetwork.LstmCell.evalForwardFinal_def, hlast1,
      NeuralNetwork.LstmCell.evalForwardPairs_succ, hcs0,
      NeuralNetwork.LstmCell.evalForwardPairs_zero]
    simp [net, g, NeuralNetwork.LstmGate.preact_apply, Matrix.mulVec, dotProduct, seq₀,
      Real.tanh_zero]
  have hhid1_pos : 0 < net.cell.evalForwardFinal seq₁ 0 := by
    rw [NeuralNetwork.LstmCell.evalForwardFinal_def, hlast1,
      NeuralNetwork.LstmCell.evalForwardPairs_succ, hcs0,
      NeuralNetwork.LstmCell.evalForwardPairs_zero]
    simp only [NeuralNetwork.LstmCell.step_fst, NeuralNetwork.LstmCell.stepHidden_apply,
      NeuralNetwork.LstmCell.stepCell_apply, NeuralNetwork.LstmGate.eval_apply, net, hgate1,
      Pi.zero_apply, mul_zero, zero_add]
    exact mul_pos (Real.sigmoid_pos 1)
      (tanh_pos_of_pos (mul_pos (Real.sigmoid_pos 1) (tanh_pos_of_pos zero_lt_one)))
  have hl00 : net.logits seq₀ 0 = 0 := by
    rw [LstmSoftmaxClassifier.logits_def, NeuralNetwork.AffineLayer.eval_apply]
    simp only [net, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
      Pi.zero_apply, add_zero]
    have h0 : (NeuralNetwork.LstmCell.mk g g g g).evalForwardFinal seq₀ 0 = 0 := hhid0
    norm_num [NeuralNetwork.relu_def, h0]
  have hl01 : net.logits seq₀ 1 = 0 := by
    simp [LstmSoftmaxClassifier.logits_def, net, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct]
  have hl10 : 0 < net.logits seq₁ 0 := by
    rw [LstmSoftmaxClassifier.logits_def, NeuralNetwork.AffineLayer.eval_apply]
    simp only [net, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
      Pi.zero_apply, add_zero]
    norm_num
    have h1 : 0 < (NeuralNetwork.LstmCell.mk g g g g).evalForwardFinal seq₁ 0 := hhid1_pos
    rw [NeuralNetwork.relu_eq_self_of_nonneg h1.le]
    exact h1
  have hl11 : net.logits seq₁ 1 = 0 := by
    simp [LstmSoftmaxClassifier.logits_def, net, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct]
  linarith

end Witnesses

end Papers.arxiv_2012_11197

end
