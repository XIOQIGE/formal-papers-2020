module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hinz, Sara van de Geer, "Deep ReLU
   Programming", arXiv:2011.14895, https://arxiv.org/abs/2011.14895. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.KmtEmpiricalBridge
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2011_14895.LocalRegularity

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Almost-Sure Regularity of Random Deep ReLU Networks

This module formalizes the probabilistic regularity theory for feed-forward ReLU neural networks
from Peter Hinz and Sara van de Geer, *Deep ReLU Programming* (`arXiv:2011.14895`), proved under
standard Lean axioms.

## Main declarations

- `WeightParams`, `BiasParams`, `mkReLUNetwork`: canonical product parameter spaces for hidden
  weights `(W_1, …, W_L)` and hidden biases `(b_{l,j})_{(l,j) ∈ I}`, together with network assembly.
- `ReLUNetwork.subjHyperplane`, `paramNormalVec`, `lowerNormalBias`, `paramNormalBias`:
  subjective hyperplanes `H^s_{l,j} = {x ∈ ℝ^{n₀} | Ã_s(x)_{l,j} = 0}` and explicit separation
  of each subjective offset into lower-layer terms plus the neuron's own bias `b_{l,j}`.
- `nullSingletonClass_iff_forall_finite_zero`, `CondIndepAtomlessBiases`,
  `condIndepAtomlessBiases_of_map_eq_prod`, `condIndepAtomlessBiases_deterministic_weights`,
  `condIndepAtomlessBiases_prod_independent`: regular conditional independence with atomless bias
  marginals, together with deterministic-weight, independent-weight, and
  `ProbabilityTheory.uniformUnitMeasure` (`Uniform[0, 1]`) instantiations.
- `randomHyperplanes_counterexample`: explicit counterexample on `L = 1`, `n = ![1, 1]` showing
  that without pairwise distinctness of neuron indices, the unrepaired hyperplane-intersection
  statement fails with probability `1`.
- `ae_randomHyperplanes_of_injective`, `prob_randomHyperplanes_eq_one`: repaired almost-sure
  linear independence of intersecting subjective hyperplanes indexed by pairwise distinct neurons.
- `ReLUNetwork.isRegular_of_randomHyperplanes`, `ae_isRegular_of_condIndepAtomlessBiases`,
  `prob_isRegular_eq_one`, `prob_isRegular_eq_one_deterministic_weights`,
  `prob_isRegular_eq_one_prod_independent`, `exampleUniformNet_prob_isRegular_eq_one`: almost-sure
  regularity of random ReLU networks, its deterministic- and independent-weight corollaries, and a
  concrete two-hidden-layer `Uniform[0, 1]` witness.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §2.6 (`thm:regularNetwork`, distributional remarks): `CondIndepAtomlessBiases`,
  `ae_isRegular_of_condIndepAtomlessBiases`, `prob_isRegular_eq_one`,
  `prob_isRegular_eq_one_deterministic_weights`, `prob_isRegular_eq_one_prod_independent`.
- §A.3.2 (`eq:hyperplanes`, `lem:randomHyperplanes`, proof of `thm:regularNetwork`):
  `ReLUNetwork.subjHyperplane`, `ReLUNetwork.mem_subjHyperplane_iff`,
  `ReLUNetwork.mem_subjHyperplane_iff_subjHyperplanePattern`, `ae_randomHyperplanes_of_injective`,
  `prob_randomHyperplanes_eq_one`, `ReLUNetwork.isRegular_of_randomHyperplanes`.

## Formalization Notes

In §A.3.2 (`lem:randomHyperplanes` in `arXiv:2011.14895`), the statement omits the pairwise
distinctness hypothesis on the neuron indices `(l_1, j_1), …, (l_m, j_m)` (which is used implicitly
when conditioning on the bias of the highest-layer neuron in the proof). Without pairwise
distinctness, repeating a single first-layer neuron index yields two identical hyperplanes with
equal nonzero normal vectors, so the statement fails everywhere
(`randomHyperplanes_counterexample`).
Adding `Function.Injective c` repairs the lemma (`ae_randomHyperplanes_of_injective`,
`prob_randomHyperplanes_eq_one`) and suffices verbatim for `thm:regularNetwork`, where the
subjective critical indices form a set of distinct neurons.
-/

public section

namespace Papers.arxiv_2011_14895

open Matrix MeasureTheory ProbabilityTheory

/-! ### Weight and Bias Parameter Spaces and Subjective Hyperplanes -/

/-- The product space of hidden-layer weight matrices `(W_1, …, W_L)` for architecture `n`. -/
abbrev WeightParams {L : ℕ} (n : Fin (L + 1) → ℕ) :=
  (l : Fin L) → Matrix (Fin (n l.succ)) (Fin (n l.castSucc)) ℝ

/-- The product space of hidden-layer scalar biases `(b_{l,j})_{(l,j) ∈ I}` for architecture `n`.
-/
abbrev BiasParams {L : ℕ} (n : Fin (L + 1) → ℕ) :=
  NeuronIdx n → ℝ

/-- Assemble a `ReLUNetwork n` from hidden weights `w`, hidden biases `b` indexed by `NeuronIdx n`,
and output-layer parameters `(outW, outB)`. -/
def mkReLUNetwork {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n)
    (outW : Fin (n (Fin.last L)) → ℝ) (outB : ℝ) : ReLUNetwork n where
  weight := w
  bias l j := b ⟨l, j⟩
  outWeight := outW
  outBias := outB

/-- Definitional unfolding lemma for `mkReLUNetwork`. -/
theorem mkReLUNetwork_def {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n)
    (outW : Fin (n (Fin.last L)) → ℝ) (outB : ℝ) :
    mkReLUNetwork w b outW outB = ⟨w, fun l j ↦ b ⟨l, j⟩, outW, outB⟩ := by
  rfl

/-- Hidden weight projection of `mkReLUNetwork`. -/
@[simp] theorem mkReLUNetwork_weight {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n)
    (outW : Fin (n (Fin.last L)) → ℝ) (outB : ℝ) :
    (mkReLUNetwork w b outW outB).weight = w := by
  rfl

/-- Hidden bias projection of `mkReLUNetwork`. -/
@[simp] theorem mkReLUNetwork_bias {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n)
    (outW : Fin (n (Fin.last L)) → ℝ) (outB : ℝ) (l : Fin L) (j : Fin (n l.succ)) :
    (mkReLUNetwork w b outW outB).bias l j = b ⟨l, j⟩ := by
  rfl

/-- Output weight projection of `mkReLUNetwork`. -/
@[simp] theorem mkReLUNetwork_outWeight {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n)
    (outW : Fin (n (Fin.last L)) → ℝ) (outB : ℝ) :
    (mkReLUNetwork w b outW outB).outWeight = outW := by
  rfl

/-- Output bias projection of `mkReLUNetwork`. -/
@[simp] theorem mkReLUNetwork_outBias {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n)
    (outW : Fin (n (Fin.last L)) → ℝ) (outB : ℝ) :
    (mkReLUNetwork w b outW outB).outBias = outB := by
  rfl

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- The subjective hyperplane `H^s_{l,j} = {x ∈ ℝ^{n₀} | Ã_s(x)_{l,j} = 0}` associated with
activation pattern `s` and hidden neuron `c = (l, j)`. -/
def subjHyperplane (f : ReLUNetwork n) (s : ActivationPattern n) (c : NeuronIdx n) :
    Set (EuclideanSpace ℝ (Fin (n 0))) :=
  {x | f.subjReluArgs s x c.1 c.2 = 0}

/-- Definitional unfolding lemma for `ReLUNetwork.subjHyperplane`. -/
theorem subjHyperplane_def (f : ReLUNetwork n) (s : ActivationPattern n) (c : NeuronIdx n) :
    f.subjHyperplane s c = {x | f.subjReluArgs s x c.1 c.2 = 0} := by
  rfl

/-- Membership characterization of `subjHyperplane` in terms of `subjReluArgs`. -/
theorem mem_subjHyperplane_iff_subjReluArgs (f : ReLUNetwork n) (s : ActivationPattern n)
    (c : NeuronIdx n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    x ∈ f.subjHyperplane s c ↔ f.subjReluArgs s x c.1 c.2 = 0 :=
  Iff.rfl

/-- Affine-equation membership characterization of `subjHyperplane`:
`x ∈ H^s_{l,j} ↔ ⟨x, ṽ_{s,l,j}⟩ + w̃_{s,l,j} = 0`. -/
@[simp, grind =]
theorem mem_subjHyperplane_iff (f : ReLUNetwork n) (s : ActivationPattern n)
    (c : NeuronIdx n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    x ∈ f.subjHyperplane s c ↔
      inner ℝ x (f.normalVec s c.1 c.2) + f.normalBias s c.1 c.2 = 0 := by
  rw [mem_subjHyperplane_iff_subjReluArgs, f.subjReluArgs_eq_inner_add]

/-- Hyperplane-pattern characterization of `subjHyperplane`:
`x ∈ H^s_{l,j} ↔ H̃_s(x)_{l,j} = 0`. -/
theorem mem_subjHyperplane_iff_subjHyperplanePattern (f : ReLUNetwork n) (s : ActivationPattern n)
    (c : NeuronIdx n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    x ∈ f.subjHyperplane s c ↔ f.subjHyperplanePattern s x c.1 c.2 = 0 := by
  rw [mem_subjHyperplane_iff_subjReluArgs, f.subjHyperplanePattern_apply, sign_eq_zero_iff]

end ReLUNetwork

/-- Subjective normal vector `ṽ_{s,c}` viewed as a function of the hidden weight matrices `w`
alone. -/
def paramNormalVec {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (s : ActivationPattern n) (c : NeuronIdx n) :
    EuclideanSpace ℝ (Fin (n 0)) :=
  (mkReLUNetwork w 0 0 0).normalVec s c.1 c.2

/-- Definitional unfolding lemma for `paramNormalVec`. -/
theorem paramNormalVec_def {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (s : ActivationPattern n) (c : NeuronIdx n) :
    paramNormalVec w s c = (mkReLUNetwork w 0 0 0).normalVec s c.1 c.2 := by
  rfl

/-- For any network `f`, its subjective normal vector equals `paramNormalVec f.weight`. -/
theorem normalVec_eq_paramNormalVec {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (s : ActivationPattern n) (c : NeuronIdx n) :
    f.normalVec s c.1 c.2 = paramNormalVec f.weight s c :=
  ReLUNetwork.normalVec_congr_weight (f := f) (f' := mkReLUNetwork f.weight 0 0 0) rfl s c.1 c.2

/-- Lower-layer bias contribution `(W_l *ᵥ subjLayerBias s l.castSucc)_j`, depending only on `w`
and biases at layers strictly below `c.1`. -/
def lowerNormalBias {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n) (s : ActivationPattern n) (c : NeuronIdx n) : ℝ :=
  (w c.1 *ᵥ (mkReLUNetwork w b 0 0).subjLayerBias s c.1.castSucc) c.2

/-- Definitional unfolding lemma for `lowerNormalBias`. -/
theorem lowerNormalBias_def {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n) (s : ActivationPattern n) (c : NeuronIdx n) :
    lowerNormalBias w b s c =
      (w c.1 *ᵥ (mkReLUNetwork w b 0 0).subjLayerBias s c.1.castSucc) c.2 := by
  rfl

/-- `lowerNormalBias` depends only on biases at hidden layers strictly below `c.1`. -/
theorem lowerNormalBias_congr_bias_lt {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) {b₁ b₂ : BiasParams n} (s : ActivationPattern n) (c : NeuronIdx n)
    (hb : ∀ m : Fin L, m < c.1 → ∀ j : Fin (n m.succ), b₁ ⟨m, j⟩ = b₂ ⟨m, j⟩) :
    lowerNormalBias w b₁ s c = lowerNormalBias w b₂ s c := by
  have hsub : (mkReLUNetwork w b₁ 0 0).subjLayerBias s c.1.castSucc =
      (mkReLUNetwork w b₂ 0 0).subjLayerBias s c.1.castSucc :=
    ReLUNetwork.subjLayerBias_congr_bias_lt
      (f := mkReLUNetwork w b₁ 0 0) (f' := mkReLUNetwork w b₂ 0 0)
      rfl (fun m hm ↦ funext (hb m hm)) s
  rw [lowerNormalBias_def, lowerNormalBias_def, hsub]

/-- Subjective affine offset `w̃_{s,c}` viewed as a function of the hidden parameters `(w, b)`. -/
def paramNormalBias {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n) (s : ActivationPattern n) (c : NeuronIdx n) : ℝ :=
  (mkReLUNetwork w b 0 0).normalBias s c.1 c.2

/-- Definitional unfolding lemma for `paramNormalBias`. -/
theorem paramNormalBias_def {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n) (s : ActivationPattern n) (c : NeuronIdx n) :
    paramNormalBias w b s c = (mkReLUNetwork w b 0 0).normalBias s c.1 c.2 := by
  rfl

/-- Separation of `paramNormalBias` into lower-layer contributions plus the neuron's own bias. -/
theorem paramNormalBias_eq_lower_add_bias {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w : WeightParams n) (b : BiasParams n) (s : ActivationPattern n) (c : NeuronIdx n) :
    paramNormalBias w b s c = lowerNormalBias w b s c + b c := by
  rw [paramNormalBias_def, ReLUNetwork.normalBias_eq_lower_add_bias, mkReLUNetwork_weight,
    mkReLUNetwork_bias, lowerNormalBias_def]

/-- For any network `f`, its subjective normal bias equals `paramNormalBias` evaluated on its
hidden weights and hidden biases. -/
theorem normalBias_eq_paramNormalBias {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (s : ActivationPattern n) (c : NeuronIdx n) :
    f.normalBias s c.1 c.2 = paramNormalBias f.weight (fun c' ↦ f.bias c'.1 c'.2) s c := by
  rw [ReLUNetwork.normalBias_eq_lower_add_bias, paramNormalBias_eq_lower_add_bias,
    lowerNormalBias_def]
  have hsub : f.subjLayerBias s c.1.castSucc =
      (mkReLUNetwork f.weight (fun c' ↦ f.bias c'.1 c'.2) 0 0).subjLayerBias s c.1.castSucc :=
    ReLUNetwork.subjLayerBias_congr_bias_lt
      (f := f) (f' := mkReLUNetwork f.weight (fun c' ↦ f.bias c'.1 c'.2) 0 0)
      rfl (fun _ _ ↦ rfl) s
  rw [hsub]

/-! ### Conditional Independence with Atomless Bias Marginals -/

/-- A measure on `ℝ` assigns measure zero to every finite set if and only if it satisfies
`NullSingletonClass`. -/
theorem nullSingletonClass_iff_forall_finite_zero (μ : Measure ℝ) :
    NullSingletonClass μ ↔ ∀ S : Set ℝ, S.Finite → μ S = 0 := by
  constructor
  · intro _ S hS
    exact hS.measure_zero μ
  · intro h
    exact ⟨fun x ↦ h {x} (Set.finite_singleton x)⟩

/-- Distributional hypothesis of `thm:regularNetwork`: the hidden weights `W` and hidden biases `B`
are measurable random variables whose joint law disintegrates as `(P.map W) ⊗ₘ κ` for a Markov
kernel `κ` whose `(P.map W)`-a.e. fiber `κ w` is a product `Measure.pi μ` of atomless probability
measures on `ℝ` (i.e. each marginal assigns probability zero to every finite set). -/
def CondIndepAtomlessBiases {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} {n : Fin (L + 1) → ℕ}
    (P : Measure Ω) (W : Ω → WeightParams n) (B : Ω → BiasParams n) : Prop :=
  Measurable W ∧ Measurable B ∧
    ∃ κ : Kernel (WeightParams n) (BiasParams n),
      IsMarkovKernel κ ∧
      P.map (fun ω ↦ (W ω, B ω)) = (P.map W) ⊗ₘ κ ∧
      ∀ᵐ w ∂(P.map W),
        ∃ μ : NeuronIdx n → Measure ℝ,
          (∀ c, IsProbabilityMeasure (μ c)) ∧
          (∀ c, NullSingletonClass (μ c)) ∧
          κ w = Measure.pi μ

/-- Definitional unfolding lemma for `CondIndepAtomlessBiases`. -/
theorem condIndepAtomlessBiases_def {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} {n : Fin (L + 1) → ℕ}
    (P : Measure Ω) (W : Ω → WeightParams n) (B : Ω → BiasParams n) :
    CondIndepAtomlessBiases P W B ↔
      Measurable W ∧ Measurable B ∧
        ∃ κ : Kernel (WeightParams n) (BiasParams n),
          IsMarkovKernel κ ∧
          P.map (fun ω ↦ (W ω, B ω)) = (P.map W) ⊗ₘ κ ∧
          ∀ᵐ w ∂(P.map W),
            ∃ μ : NeuronIdx n → Measure ℝ,
              (∀ c, IsProbabilityMeasure (μ c)) ∧
              (∀ c, NullSingletonClass (μ c)) ∧
              κ w = Measure.pi μ :=
  Iff.rfl

/-- Whenever `(W, B)` has product joint law `(P.map W).prod (Measure.pi μ)` with atomless
probability marginals `μ`, the conditional independence hypothesis `CondIndepAtomlessBiases` holds.
-/
theorem condIndepAtomlessBiases_of_map_eq_prod {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {n : Fin (L + 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → WeightParams n} {B : Ω → BiasParams n}
    (hW : Measurable W) (hB : Measurable B)
    (μ : NeuronIdx n → Measure ℝ) [∀ c, IsProbabilityMeasure (μ c)]
    [∀ c, NullSingletonClass (μ c)]
    (hprod : P.map (fun ω ↦ (W ω, B ω)) = (P.map W).prod (Measure.pi μ)) :
    CondIndepAtomlessBiases P W B := by
  have hPW : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hW, hB, Kernel.const (WeightParams n) (Measure.pi μ), inferInstance, ?_, ?_⟩
  · rw [Measure.compProd_const, hprod]
  · exact Filter.Eventually.of_forall fun _ ↦ ⟨μ, inferInstance, inferInstance, rfl⟩

/-- Product of a Dirac mass at `w₀` with a probability measure `ν` equals the pushforward of `ν`
along `b ↦ (w₀, b)`. -/
private theorem dirac_prod_eq_map_mk {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (ν : Measure β) [IsProbabilityMeasure ν] :
    (Measure.dirac a).prod ν = ν.map (Prod.mk a) := by
  have hmk : Measurable (Prod.mk a : β → α × β) := measurable_const.prodMk measurable_id
  have hprob : IsProbabilityMeasure (ν.map (Prod.mk a)) :=
    ⟨by rw [Measure.map_apply hmk MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
  rw [Measure.prod_prod, Measure.map_apply hmk (hs.prod ht),
    Measure.dirac_apply' a hs]
  by_cases ha : a ∈ s
  · have hpre : Prod.mk a ⁻¹' (s ×ˢ t) = t := by
      ext b
      simp [ha]
    rw [hpre, Set.indicator_of_mem ha, Pi.one_apply, one_mul]
  · have hpre : Prod.mk a ⁻¹' (s ×ˢ t) = ∅ := by
      ext b
      simp [ha]
    rw [hpre, Set.indicator_of_notMem ha, zero_mul, measure_empty]

/-- Deterministic hidden weights paired with independent atomless biases satisfy
`CondIndepAtomlessBiases`. -/
theorem condIndepAtomlessBiases_deterministic_weights {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w₀ : WeightParams n) (μ : NeuronIdx n → Measure ℝ)
    [∀ c, IsProbabilityMeasure (μ c)] [∀ c, NullSingletonClass (μ c)] :
    CondIndepAtomlessBiases (Measure.pi μ) (fun _ : BiasParams n ↦ w₀) id := by
  refine condIndepAtomlessBiases_of_map_eq_prod measurable_const measurable_id μ ?_
  have hconst : (Measure.pi μ).map (fun _ : BiasParams n ↦ w₀) = Measure.dirac w₀ := by
    rw [Measure.map_const, measure_univ, one_smul]
  rw [hconst, dirac_prod_eq_map_mk]
  rfl

/-- Independent hidden weights with arbitrary probability law `μW` paired with independent atomless
biases satisfy `CondIndepAtomlessBiases`. -/
theorem condIndepAtomlessBiases_prod_independent {L : ℕ} {n : Fin (L + 1) → ℕ}
    (μW : Measure (WeightParams n)) [IsProbabilityMeasure μW]
    (μ : NeuronIdx n → Measure ℝ)
    [∀ c, IsProbabilityMeasure (μ c)] [∀ c, NullSingletonClass (μ c)] :
    CondIndepAtomlessBiases (μW.prod (Measure.pi μ)) Prod.fst Prod.snd := by
  refine condIndepAtomlessBiases_of_map_eq_prod measurable_fst measurable_snd μ ?_
  have hid : (fun p : WeightParams n × BiasParams n ↦ (p.1, p.2)) = id := rfl
  rw [hid, Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]

/-- `ProbabilityTheory.uniformUnitMeasure` is atomless (every singleton has measure zero). -/
private theorem nullSingletonClass_uniformUnitMeasure :
    NullSingletonClass ProbabilityTheory.uniformUnitMeasure := by
  rw [ProbabilityTheory.uniformUnitMeasure_def]
  infer_instance

/-! ### Measure-Zero Product-Fiber, Gram-Cramer, and Borel Measurability Helpers -/

/-- On a probability space, an almost-everywhere property holds on a set of probability `1`
(without requiring measurability of the event). -/
private theorem prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    P {ω | p ω} = 1 := by
  have h0 : P {ω | ¬ p ω} = 0 := ae_iff.mp h
  refine le_antisymm prob_le_one ?_
  calc
    (1 : ENNReal) = P Set.univ := measure_univ.symm
    _ = P ({ω | p ω} ∪ {ω | ¬ p ω}) := by
      congr 1
      ext ω
      simp [em]
    _ ≤ P {ω | p ω} + P {ω | ¬ p ω} := measure_union_le _ _
    _ = P {ω | p ω} := by rw [h0, add_zero]

/-- A measurable subset of a finite product `ι → ℝ` whose fibers in coordinate `i₀` are
subsingletons has `Measure.pi μ`-measure zero whenever `μ i₀` is atomless. -/
private theorem measure_pi_eq_zero_of_subsingleton_fiber {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {i₀ : ι} [NullSingletonClass (μ i₀)]
    {E : Set (ι → ℝ)} (hE : MeasurableSet E)
    (huniq : ∀ b₁ ∈ E, ∀ b₂ ∈ E, (∀ i, i ≠ i₀ → b₁ i = b₂ i) → b₁ i₀ = b₂ i₀) :
    Measure.pi μ E = 0 := by
  classical
  let p : ι → Prop := fun i ↦ i = i₀
  have he := measurePreserving_piEquivPiSubtypeProd μ p
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p
  let S : Set (({i : ι // p i} → ℝ) × ({i : ι // ¬ p i} → ℝ)) := e.symm ⁻¹' E
  have hS : MeasurableSet S := hE.preimage e.symm.measurable
  have hE_eq : E = e ⁻¹' S := by
    ext b
    simp [S]
  have hnull : NullSingletonClass
      (@Measure.pi (Subtype p) (fun _ ↦ ℝ) (Subtype.fintype p) _ fun i ↦ μ i.1) := by
    refine ⟨fun x ↦ ?_⟩
    have hsub_eval : ({x} : Set (Subtype p → ℝ)) ⊆
        (fun f : Subtype p → ℝ ↦ f ⟨i₀, rfl⟩) ⁻¹' {x ⟨i₀, rfl⟩} :=
      fun _ hf ↦ by simp [Set.mem_singleton_iff.mp hf]
    refine measure_mono_null hsub_eval ?_
    let : Fintype (Subtype p) := Subtype.fintype p
    have hmp : MeasurePreserving (fun f : Subtype p → ℝ ↦ f ⟨i₀, rfl⟩)
        (Measure.pi fun i : Subtype p ↦ μ i.1) (μ i₀) :=
      MeasureTheory.measurePreserving_eval (fun i : Subtype p ↦ μ i.1) ⟨i₀, rfl⟩
    rw [hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    exact measure_singleton _
  rw [hE_eq, he.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
  refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
  · exact (measurable_measure_prodMk_right hS).aemeasurable
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    have hsub : ((fun x ↦ (x, y)) ⁻¹' S).Subsingleton := by
      intro x₁ hx₁ x₂ hx₂
      have hb₁ : e.symm (x₁, y) ∈ E := hx₁
      have hb₂ : e.symm (x₂, y) ∈ E := hx₂
      have hne : ∀ i, i ≠ i₀ → e.symm (x₁, y) i = e.symm (x₂, y) i := by
        intro i hi
        change (Equiv.piEquivPiSubtypeProd p (fun _ : ι ↦ ℝ)).symm (x₁, y) i =
          (Equiv.piEquivPiSubtypeProd p (fun _ : ι ↦ ℝ)).symm (x₂, y) i
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, p, hi]
      have heq₀ : e.symm (x₁, y) i₀ = e.symm (x₂, y) i₀ := huniq _ hb₁ _ hb₂ hne
      funext u
      have hu : u = ⟨i₀, rfl⟩ := Subtype.ext u.2
      rw [hu]
      change (Equiv.piEquivPiSubtypeProd p (fun _ : ι ↦ ℝ)).symm (x₁, y) i₀ =
        (Equiv.piEquivPiSubtypeProd p (fun _ : ι ↦ ℝ)).symm (x₂, y) i₀ at heq₀
      simpa [Equiv.piEquivPiSubtypeProd_symm_apply, p] using heq₀
    exact @Set.Subsingleton.measure_zero _ _ _ hsub _ hnull

/-- Measurability of each entry of `subjLayerMatrix` as a function of the hidden weights `w`. -/
private theorem measurable_subjLayerMatrix_entry {L : ℕ} {n : Fin (L + 1) → ℕ}
    (s : ActivationPattern n) (k : Fin (L + 1)) (i : Fin (n k)) (r : Fin (n 0)) :
    Measurable (fun w : WeightParams n ↦ (mkReLUNetwork w 0 0 0).subjLayerMatrix s k i r) := by
  revert i
  induction k using Fin.induction with
  | zero =>
    intro i
    simp only [ReLUNetwork.subjLayerMatrix_zero]
    exact measurable_const
  | succ l ih =>
    intro i
    have heq : (fun w : WeightParams n ↦
        (mkReLUNetwork w 0 0 0).subjLayerMatrix s l.succ i r) =
        fun w ↦ ∑ q : Fin (n l.castSucc),
          (actVal (s l i) * w l i q) *
            (mkReLUNetwork w 0 0 0).subjLayerMatrix s l.castSucc q r := by
      funext w
      rw [ReLUNetwork.subjLayerMatrix_succ, mkReLUNetwork_weight, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [actDiag_mul_apply]
    rw [heq]
    refine Finset.measurable_sum _ fun q _ ↦ ?_
    have hw : Measurable (fun w : WeightParams n ↦ w l i q) :=
      (Matrix.measurable_apply (i := i) (j := q)).comp (measurable_pi_apply l)
    exact (measurable_const.mul hw).mul (ih q)

/-- Measurability of each coordinate of `paramNormalVec` as a function of `w`. -/
private theorem measurable_paramNormalVec_coord {L : ℕ} {n : Fin (L + 1) → ℕ}
    (s : ActivationPattern n) (c : NeuronIdx n) (r : Fin (n 0)) :
    Measurable (fun w : WeightParams n ↦ (paramNormalVec w s c).ofLp r) := by
  simp only [paramNormalVec_def, ReLUNetwork.normalVec_apply, Matrix.mul_apply,
    mkReLUNetwork_weight]
  refine Finset.measurable_sum _ fun q _ ↦ ?_
  exact (((Matrix.measurable_apply (i := c.2) (j := q)).comp (measurable_pi_apply c.1)).mul
    (measurable_subjLayerMatrix_entry s c.1.castSucc q r))

/-- Measurability of inner products of two weight-dependent normal vectors. -/
private theorem measurable_inner_paramNormalVec {L : ℕ} {n : Fin (L + 1) → ℕ}
    (s₁ s₂ : ActivationPattern n) (c₁ c₂ : NeuronIdx n) :
    Measurable (fun w : WeightParams n ↦
      inner ℝ (paramNormalVec w s₁ c₁) (paramNormalVec w s₂ c₂)) := by
  have heq : (fun w : WeightParams n ↦
      inner ℝ (paramNormalVec w s₁ c₁) (paramNormalVec w s₂ c₂)) =
      fun w ↦ ∑ r : Fin (n 0), (paramNormalVec w s₂ c₂).ofLp r *
        (paramNormalVec w s₁ c₁).ofLp r := by
    funext w
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ by simp
  rw [heq]
  exact Finset.measurable_sum _ fun r _ ↦
    (measurable_paramNormalVec_coord s₂ c₂ r).mul (measurable_paramNormalVec_coord s₁ c₁ r)

/-- Measurability of each entry of `subjLayerBias` as a function of `(w, b)`. -/
private theorem measurable_subjLayerBias_entry {L : ℕ} {n : Fin (L + 1) → ℕ}
    (s : ActivationPattern n) (k : Fin (L + 1)) (i : Fin (n k)) :
    Measurable (fun p : WeightParams n × BiasParams n ↦
      (mkReLUNetwork p.1 p.2 0 0).subjLayerBias s k i) := by
  revert i
  induction k using Fin.induction with
  | zero =>
    intro i
    simp only [ReLUNetwork.subjLayerBias_zero]
    exact measurable_const
  | succ l ih =>
    intro i
    have heq : (fun p : WeightParams n × BiasParams n ↦
        (mkReLUNetwork p.1 p.2 0 0).subjLayerBias s l.succ i) =
        fun p ↦ actVal (s l i) *
          ((∑ q : Fin (n l.castSucc),
              p.1 l i q * (mkReLUNetwork p.1 p.2 0 0).subjLayerBias s l.castSucc q) +
            p.2 ⟨l, i⟩) := by
      funext p
      rw [ReLUNetwork.subjLayerBias_succ, actDiag_mulVec]
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    have hsum : Measurable (fun p : WeightParams n × BiasParams n ↦
        ∑ q : Fin (n l.castSucc),
          p.1 l i q * (mkReLUNetwork p.1 p.2 0 0).subjLayerBias s l.castSucc q) := by
      refine Finset.measurable_sum _ fun q _ ↦ ?_
      have hw0 : Measurable (fun w : WeightParams n ↦ w l i q) :=
        (Matrix.measurable_apply (i := i) (j := q)).comp (measurable_pi_apply l)
      exact (hw0.comp measurable_fst).mul (ih q)
    have hb0 : Measurable (fun b : BiasParams n ↦ b ⟨l, i⟩) :=
      measurable_pi_apply (⟨l, i⟩ : NeuronIdx n)
    exact measurable_const.mul (hsum.add (hb0.comp measurable_snd))

/-- Measurability of `paramNormalBias` as a function of `(w, b)`. -/
private theorem measurable_paramNormalBias {L : ℕ} {n : Fin (L + 1) → ℕ}
    (s : ActivationPattern n) (c : NeuronIdx n) :
    Measurable (fun p : WeightParams n × BiasParams n ↦ paramNormalBias p.1 p.2 s c) := by
  simp only [paramNormalBias_eq_lower_add_bias, lowerNormalBias_def, Matrix.mulVec, dotProduct]
  have hsum : Measurable (fun p : WeightParams n × BiasParams n ↦
      ∑ q : Fin (n c.1.castSucc),
        p.1 c.1 c.2 q * (mkReLUNetwork p.1 p.2 0 0).subjLayerBias s c.1.castSucc q) := by
    refine Finset.measurable_sum _ fun q _ ↦ ?_
    have hw0 : Measurable (fun w : WeightParams n ↦ w c.1 c.2 q) :=
      (Matrix.measurable_apply (i := c.2) (j := q)).comp (measurable_pi_apply c.1)
    exact (hw0.comp measurable_fst).mul (measurable_subjLayerBias_entry s c.1.castSucc q)
  have hb0 : Measurable (fun b : BiasParams n ↦ b c) := measurable_pi_apply c
  exact hsum.add (hb0.comp measurable_snd)

/-- Gram matrix of the normal vectors indexed by `S` under pattern assignment `σ`. -/
private noncomputable def subjGram {L : ℕ} {n : Fin (L + 1) → ℕ}
    (S : Finset (NeuronIdx n)) (σ : NeuronIdx n → ActivationPattern n)
    (w : WeightParams n) : Matrix S S ℝ :=
  Matrix.gram ℝ (fun j : S ↦ paramNormalVec w (σ j.1) j.1)

/-- Cramer-scaled Gram coefficients `adj(G) *ᵥ (⟨v_i, v_*⟩)_i` for expressing `det(G) • v_*` as
a linear combination of `(v_j)_{j ∈ S}`. -/
private noncomputable def gramCramerCoeffs {L : ℕ} {n : Fin (L + 1) → ℕ}
    (cStar : NeuronIdx n) (sStar : ActivationPattern n)
    (S : Finset (NeuronIdx n)) (σ : NeuronIdx n → ActivationPattern n)
    (w : WeightParams n) : S → ℝ := by
  classical
  exact (subjGram S σ w).adjugate *ᵥ
    fun i : S ↦ inner ℝ (paramNormalVec w (σ i.1) i.1) (paramNormalVec w sStar cStar)

/-- Joint Borel bad set where the Gram determinant on `S` is nonzero and the Cramer-scaled bias
identity for `(cStar, sStar)` holds. -/
private def badHyperplaneSet {L : ℕ} {n : Fin (L + 1) → ℕ}
    (cStar : NeuronIdx n) (sStar : ActivationPattern n)
    (S : Finset (NeuronIdx n)) (σ : NeuronIdx n → ActivationPattern n) :
    Set (WeightParams n × BiasParams n) :=
  {p | (subjGram S σ p.1).det ≠ 0 ∧
    (subjGram S σ p.1).det * paramNormalBias p.1 p.2 sStar cStar =
      ∑ j : S, gramCramerCoeffs cStar sStar S σ p.1 j *
        paramNormalBias p.1 p.2 (σ j.1) j.1}

/-- Measurability of `badHyperplaneSet` in `WeightParams n × BiasParams n`. -/
private theorem measurableSet_badHyperplaneSet {L : ℕ} {n : Fin (L + 1) → ℕ}
    (cStar : NeuronIdx n) (sStar : ActivationPattern n)
    (S : Finset (NeuronIdx n)) (σ : NeuronIdx n → ActivationPattern n) :
    MeasurableSet (badHyperplaneSet cStar sStar S σ) := by
  classical
  have hG : Measurable (subjGram S σ) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [subjGram, Matrix.gram_apply]
    exact measurable_inner_paramNormalVec (σ i.1) (σ j.1) i.1 j.1
  have hdetW : Measurable (fun w : WeightParams n ↦ (subjGram S σ w).det) :=
    continuous_id.matrix_det.measurable.comp hG
  have hdet : Measurable (fun p : WeightParams n × BiasParams n ↦ (subjGram S σ p.1).det) :=
    hdetW.comp measurable_fst
  have hadjW : ∀ j i : S, Measurable (fun w : WeightParams n ↦ (subjGram S σ w).adjugate j i) :=
    fun j i ↦ ((Matrix.measurable_apply (i := j) (j := i)).comp
      continuous_id.matrix_adjugate.measurable).comp hG
  have hcoeff : ∀ j : S,
      Measurable (fun p : WeightParams n × BiasParams n ↦
        gramCramerCoeffs cStar sStar S σ p.1 j) := by
    intro j
    have heq : (fun p : WeightParams n × BiasParams n ↦
        gramCramerCoeffs cStar sStar S σ p.1 j) =
        fun p ↦ ∑ i : S, (subjGram S σ p.1).adjugate j i *
          inner ℝ (paramNormalVec p.1 (σ i.1) i.1) (paramNormalVec p.1 sStar cStar) := by
      funext p
      simp [gramCramerCoeffs, Matrix.mulVec, dotProduct]
    rw [heq]
    exact Finset.measurable_sum _ fun i _ ↦
      ((hadjW j i).comp measurable_fst).mul
        ((measurable_inner_paramNormalVec (σ i.1) sStar i.1 cStar).comp measurable_fst)
  have hne : MeasurableSet {p : WeightParams n × BiasParams n | (subjGram S σ p.1).det ≠ 0} :=
    (measurableSet_eq_fun hdet measurable_const).compl
  have hlhs : Measurable (fun p : WeightParams n × BiasParams n ↦
      (subjGram S σ p.1).det * paramNormalBias p.1 p.2 sStar cStar) :=
    hdet.mul (measurable_paramNormalBias sStar cStar)
  have hrhs : Measurable (fun p : WeightParams n × BiasParams n ↦
      ∑ j : S, gramCramerCoeffs cStar sStar S σ p.1 j *
        paramNormalBias p.1 p.2 (σ j.1) j.1) :=
    Finset.measurable_sum _ fun j _ ↦
      (hcoeff j).mul (measurable_paramNormalBias (σ j.1) j.1)
  exact hne.inter (measurableSet_eq_fun hlhs hrhs)

/-- For fixed hidden weights `w`, whenever every neuron in `S` is distinct from `cStar` and lies at
a layer `≤ cStar.1`, the `b`-slice of `badHyperplaneSet` has `Measure.pi μ`-measure zero for every
family of atomless probability measures `μ`. -/
private theorem measure_pi_badHyperplaneSet_slice {L : ℕ} {n : Fin (L + 1) → ℕ}
    (cStar : NeuronIdx n) (sStar : ActivationPattern n)
    (S : Finset (NeuronIdx n)) (hS : ∀ c' ∈ S, c' ≠ cStar ∧ c'.1 ≤ cStar.1)
    (σ : NeuronIdx n → ActivationPattern n) (w : WeightParams n)
    (μ : NeuronIdx n → Measure ℝ) [∀ c, IsProbabilityMeasure (μ c)]
    [∀ c, NullSingletonClass (μ c)] :
    Measure.pi μ (Prod.mk w ⁻¹' badHyperplaneSet cStar sStar S σ) = 0 := by
  have hmeas : MeasurableSet (Prod.mk w ⁻¹' badHyperplaneSet cStar sStar S σ) :=
    (measurableSet_badHyperplaneSet cStar sStar S σ).preimage
      (measurable_const.prodMk measurable_id)
  refine measure_pi_eq_zero_of_subsingleton_fiber (i₀ := cStar) μ hmeas
    fun b₁ hb₁ b₂ hb₂ hagree ↦ ?_
  have hlowStar : lowerNormalBias w b₁ sStar cStar = lowerNormalBias w b₂ sStar cStar := by
    refine lowerNormalBias_congr_bias_lt w sStar cStar fun m hm j ↦ ?_
    exact hagree ⟨m, j⟩ (fun hEq ↦ (ne_of_lt hm) (congrArg Sigma.fst hEq))
  have hbiasS : ∀ j : S, paramNormalBias w b₁ (σ j.1) j.1 = paramNormalBias w b₂ (σ j.1) j.1 := by
    intro j
    obtain ⟨hne, hle⟩ := hS j.1 j.2
    rw [paramNormalBias_eq_lower_add_bias, paramNormalBias_eq_lower_add_bias]
    have hlow : lowerNormalBias w b₁ (σ j.1) j.1 = lowerNormalBias w b₂ (σ j.1) j.1 := by
      refine lowerNormalBias_congr_bias_lt w (σ j.1) j.1 fun m hm q ↦ ?_
      exact hagree ⟨m, q⟩ (fun hEq ↦ (ne_of_lt (lt_of_lt_of_le hm hle)) (congrArg Sigma.fst hEq))
    rw [hlow, hagree j.1 hne]
  have heq₁ := hb₁.2
  have heq₂ := hb₂.2
  have hsum : ∑ j : S, gramCramerCoeffs cStar sStar S σ w j *
      paramNormalBias w b₁ (σ j.1) j.1 =
      ∑ j : S, gramCramerCoeffs cStar sStar S σ w j *
        paramNormalBias w b₂ (σ j.1) j.1 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hbiasS j]
  have hmul : (subjGram S σ w).det * paramNormalBias w b₁ sStar cStar =
      (subjGram S σ w).det * paramNormalBias w b₂ sStar cStar :=
    heq₁.trans (hsum.trans heq₂.symm)
  have hpb : paramNormalBias w b₁ sStar cStar = paramNormalBias w b₂ sStar cStar :=
    mul_left_cancel₀ hb₁.1 hmul
  rw [paramNormalBias_eq_lower_add_bias, paramNormalBias_eq_lower_add_bias, hlowStar] at hpb
  exact add_left_cancel hpb

/-- Gram-Cramer algebra: if `(v_j)_{j ∈ S}` is linearly independent, `v_* = ∑ j, α_j v_j`, and
`x` lies on the subjective hyperplanes of `(cStar, sStar)` and all `(j, σ j)` for `j ∈ S`, then
`(w, b) ∈ badHyperplaneSet cStar sStar S σ`. -/
private theorem mem_badHyperplaneSet_of_linearCombo {L : ℕ} {n : Fin (L + 1) → ℕ}
    {w : WeightParams n} {b : BiasParams n}
    {cStar : NeuronIdx n} {sStar : ActivationPattern n}
    {S : Finset (NeuronIdx n)} {σ : NeuronIdx n → ActivationPattern n}
    (hli : LinearIndependent ℝ (fun j : S ↦ paramNormalVec w (σ j.1) j.1))
    {α : S → ℝ}
    (hcombo : paramNormalVec w sStar cStar = ∑ j : S, α j • paramNormalVec w (σ j.1) j.1)
    {x : EuclideanSpace ℝ (Fin (n 0))}
    (hxStar : inner ℝ x (paramNormalVec w sStar cStar) + paramNormalBias w b sStar cStar = 0)
    (hxS : ∀ j : S, inner ℝ x (paramNormalVec w (σ j.1) j.1) +
      paramNormalBias w b (σ j.1) j.1 = 0) :
    (w, b) ∈ badHyperplaneSet cStar sStar S σ := by
  classical
  set G : Matrix S S ℝ := subjGram S σ w
  set v : S → EuclideanSpace ℝ (Fin (n 0)) := fun j ↦ paramNormalVec w (σ j.1) j.1
  set vStar : EuclideanSpace ℝ (Fin (n 0)) := paramNormalVec w sStar cStar
  set r : S → ℝ := fun i ↦ inner ℝ (v i) vStar
  have hdet : G.det ≠ 0 := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mpr hli
  have hGα : G *ᵥ α = r := by
    funext i
    simp only [Matrix.mulVec, dotProduct, G, subjGram, Matrix.gram_apply, r, hcombo, inner_sum,
      inner_smul_right]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hq_eq : gramCramerCoeffs cStar sStar S σ w = G.det • α := by
    change G.adjugate *ᵥ r = G.det • α
    rw [← hGα, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hv_scaled : G.det • vStar = ∑ j : S, gramCramerCoeffs cStar sStar S σ w j • v j := by
    rw [hcombo, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hq_eq, Pi.smul_apply, smul_eq_mul, smul_smul]
  have hinner : G.det * inner ℝ x vStar =
      ∑ j : S, gramCramerCoeffs cStar sStar S σ w j * inner ℝ x (v j) := by
    calc
      G.det * inner ℝ x vStar = inner ℝ x (G.det • vStar) := (inner_smul_right x vStar G.det).symm
      _ = inner ℝ x (∑ j : S, gramCramerCoeffs cStar sStar S σ w j • v j) := by rw [hv_scaled]
      _ = ∑ j : S, gramCramerCoeffs cStar sStar S σ w j * inner ℝ x (v j) := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ inner_smul_right _ _ _
  have hnegStar : inner ℝ x vStar = -paramNormalBias w b sStar cStar :=
    eq_neg_of_add_eq_zero_left hxStar
  have hnegS : ∀ j : S, inner ℝ x (v j) = -paramNormalBias w b (σ j.1) j.1 :=
    fun j ↦ eq_neg_of_add_eq_zero_left (hxS j)
  rw [hnegStar] at hinner
  simp_rw [hnegS] at hinner
  refine ⟨hdet, ?_⟩
  have hneg : -(G.det * paramNormalBias w b sStar cStar) =
      -(∑ j : S, gramCramerCoeffs cStar sStar S σ w j * paramNormalBias w b (σ j.1) j.1) := by
    calc
      -(G.det * paramNormalBias w b sStar cStar) = G.det * -paramNormalBias w b sStar cStar := by
        ring
      _ = ∑ j : S, gramCramerCoeffs cStar sStar S σ w j * -paramNormalBias w b (σ j.1) j.1 :=
        hinner
      _ = -(∑ j : S, gramCramerCoeffs cStar sStar S σ w j *
          paramNormalBias w b (σ j.1) j.1) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact neg_inj.mp hneg

/-- Minimal-circuit extraction on `Fin m`: if `(v_i)_{i ∈ I}` is linearly dependent while
`(v_j)_{j ∈ I \ {k}}` is linearly independent, then `v_k` is a linear combination of
`(v_j)_{j ∈ I \ {k}}`. -/
private theorem exists_linearCombo_of_dep_erase_indep {m : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {I : Finset (Fin m)} {k : Fin m} (hk : k ∈ I) {v : Fin m → E}
    (hI : ¬ LinearIndependent ℝ (fun i : I ↦ v i.1))
    (hJ : LinearIndependent ℝ (fun j : I.erase k ↦ v j.1)) :
    ∃ α : I.erase k → ℝ, v k = ∑ j : I.erase k, α j • v j.1 := by
  rw [Fintype.linearIndependent_iff] at hI hJ
  push Not at hI
  obtain ⟨g, hgsum, i₀, hi₀⟩ := hI
  let gExt : Fin m → ℝ := fun i ↦ if hi : i ∈ I then g ⟨i, hi⟩ else 0
  have hsum_I : ∑ i ∈ I, gExt i • v i = ∑ i : I, g i • v i.1 := by
    rw [← Finset.sum_attach I]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [gExt, i.2]
  have hsum_J : ∑ j ∈ I.erase k, gExt j • v j =
      ∑ j : I.erase k, g ⟨j.1, Finset.mem_of_mem_erase j.2⟩ • v j.1 := by
    rw [← Finset.sum_attach (I.erase k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [gExt, Finset.mem_of_mem_erase j.2]
  have hsplit : g ⟨k, hk⟩ • v k +
      ∑ j : I.erase k, g ⟨j.1, Finset.mem_of_mem_erase j.2⟩ • v j.1 = 0 := by
    have hadd := Finset.add_sum_erase I (fun i ↦ gExt i • v i) hk
    simp only [gExt, hk, dite_true] at hadd
    rw [hsum_J, hsum_I] at hadd
    exact hadd.trans hgsum
  have hgk : g ⟨k, hk⟩ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hsplit
    have hrest := hJ (fun j ↦ g ⟨j.1, Finset.mem_of_mem_erase j.2⟩) hsplit
    apply hi₀
    by_cases hi : i₀.1 = k
    · have : i₀ = ⟨k, hk⟩ := Subtype.ext hi
      rw [this, h0]
    · exact hrest ⟨i₀.1, Finset.mem_erase.mpr ⟨hi, i₀.2⟩⟩
  refine ⟨fun j ↦ -((g ⟨k, hk⟩)⁻¹ * g ⟨j.1, Finset.mem_of_mem_erase j.2⟩), ?_⟩
  have hvk : g ⟨k, hk⟩ • v k =
      -(∑ j : I.erase k, g ⟨j.1, Finset.mem_of_mem_erase j.2⟩ • v j.1) :=
    eq_neg_of_add_eq_zero_left hsplit
  calc
    v k = (g ⟨k, hk⟩)⁻¹ • (g ⟨k, hk⟩ • v k) := by rw [inv_smul_smul₀ hgk]
    _ = (g ⟨k, hk⟩)⁻¹ • (-(∑ j : I.erase k, g ⟨j.1, Finset.mem_of_mem_erase j.2⟩ • v j.1)) := by
      rw [hvk]
    _ = ∑ j : I.erase k,
        (-((g ⟨k, hk⟩)⁻¹ * g ⟨j.1, Finset.mem_of_mem_erase j.2⟩)) • v j.1 := by
      rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, neg_smul]

/-- Minimal linearly dependent subset extraction by strong induction on `Finset.card` (avoiding
powerset enumeration). -/
private theorem exists_minimal_dep_finset {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Fin m → E) {I₀ : Finset (Fin m)}
    (hdep : ¬ LinearIndependent ℝ (fun i : I₀ ↦ v i.1)) :
    ∃ I : Finset (Fin m), I ⊆ I₀ ∧
      ¬ LinearIndependent ℝ (fun i : I ↦ v i.1) ∧
      ∀ k ∈ I, LinearIndependent ℝ (fun j : I.erase k ↦ v j.1) := by
  have hmain : ∀ c : ℕ, ∀ I₀ : Finset (Fin m), I₀.card = c →
      ¬ LinearIndependent ℝ (fun i : I₀ ↦ v i.1) →
      ∃ I : Finset (Fin m), I ⊆ I₀ ∧
        ¬ LinearIndependent ℝ (fun i : I ↦ v i.1) ∧
        ∀ k ∈ I, LinearIndependent ℝ (fun j : I.erase k ↦ v j.1) := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro I hcard hI_dep
      by_cases hall : ∀ k ∈ I, LinearIndependent ℝ (fun j : I.erase k ↦ v j.1)
      · exact ⟨I, Finset.Subset.refl I, hI_dep, hall⟩
      · push Not at hall
        obtain ⟨k, hk, hk_dep⟩ := hall
        have hlt : (I.erase k).card < c := hcard ▸ Finset.card_erase_lt_of_mem hk
        obtain ⟨J, hJ_sub, hJ_dep, hJ_min⟩ := ih (I.erase k).card hlt (I.erase k) rfl hk_dep
        exact ⟨J, hJ_sub.trans (Finset.erase_subset k I), hJ_dep, hJ_min⟩
  exact hmain I₀.card I₀ rfl hdep

/-- Every nonempty subset of `Fin m` contains an element maximizing a `Fin L`-valued key. -/
private theorem exists_max_layer_fin {m L : ℕ} (key : Fin m → Fin L) {I : Finset (Fin m)}
    (hI : I.Nonempty) : ∃ k ∈ I, ∀ j ∈ I, key j ≤ key k := by
  induction I using Finset.cons_induction with
  | empty => exact absurd hI Finset.not_nonempty_empty
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_cons_self a _, fun j hj ↦ by
        rcases Finset.mem_singleton.mp hj with rfl
        exact le_rfl⟩
    · obtain ⟨k, hks, hkmax⟩ := ih hs
      by_cases hak : key k ≤ key a
      · refine ⟨a, Finset.mem_cons_self a s, fun j hj ↦ ?_⟩
        rcases Finset.mem_cons.mp hj with rfl | hjs
        · exact le_rfl
        · exact (hkmax j hjs).trans hak
      · refine ⟨k, Finset.mem_cons_of_mem hks, fun j hj ↦ ?_⟩
        rcases Finset.mem_cons.mp hj with rfl | hjs
        · exact le_of_not_ge hak
        · exact hkmax j hjs

/-- Union of all Borel bad hyperplane sets over all valid tuples `(cStar, sStar, S, σ)`. -/
private def allBadHyperplaneSets {L : ℕ} (n : Fin (L + 1) → ℕ) :
    Set (WeightParams n × BiasParams n) :=
  ⋃ (cStar : NeuronIdx n) (sStar : ActivationPattern n) (S : Finset (NeuronIdx n))
    (_ : ∀ c' ∈ S, c' ≠ cStar ∧ c'.1 ≤ cStar.1) (σ : NeuronIdx n → ActivationPattern n),
    badHyperplaneSet cStar sStar S σ

/-- `allBadHyperplaneSets n` is Borel measurable. -/
private theorem measurableSet_allBadHyperplaneSets {L : ℕ} (n : Fin (L + 1) → ℕ) :
    MeasurableSet (allBadHyperplaneSets n) := by
  refine MeasurableSet.iUnion fun cStar ↦ MeasurableSet.iUnion fun sStar ↦
    MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun σ ↦ measurableSet_badHyperplaneSet cStar sStar S σ

/-- Direct membership helper for `allBadHyperplaneSets n`. -/
private theorem mem_allBadHyperplaneSets_of_bad {L : ℕ} {n : Fin (L + 1) → ℕ}
    {w : WeightParams n} {b : BiasParams n} {cStar : NeuronIdx n} {sStar : ActivationPattern n}
    {S : Finset (NeuronIdx n)} (hS : ∀ c' ∈ S, c' ≠ cStar ∧ c'.1 ≤ cStar.1)
    {σ : NeuronIdx n → ActivationPattern n} (hmem : (w, b) ∈ badHyperplaneSet cStar sStar S σ) :
    (w, b) ∈ allBadHyperplaneSets n :=
  Set.mem_iUnion.mpr ⟨cStar, Set.mem_iUnion.mpr ⟨sStar, Set.mem_iUnion.mpr
    ⟨S, Set.mem_iUnion.mpr ⟨hS, Set.mem_iUnion.mpr ⟨σ, hmem⟩⟩⟩⟩⟩

/-- Transfer a minimal linearly dependent circuit indexed by `I : Finset (Fin m)` and a maximal
layer index `k ∈ I` to membership in `badHyperplaneSet (c k) (s k) S σ`. -/
private theorem mem_badHyperplaneSet_of_circuit {L : ℕ} {n : Fin (L + 1) → ℕ}
    {w : WeightParams n} {b : BiasParams n} {m : ℕ}
    {s : Fin m → ActivationPattern n} {c : Fin m → NeuronIdx n}
    (hc : Function.Injective c) {I : Finset (Fin m)} {k : Fin m}
    (hJ_li : LinearIndependent ℝ (fun j : I.erase k ↦ paramNormalVec w (s j.1) (c j.1)))
    {α : I.erase k → ℝ}
    (hα : paramNormalVec w (s k) (c k) = ∑ j : I.erase k, α j • paramNormalVec w (s j.1) (c j.1))
    {x : EuclideanSpace ℝ (Fin (n 0))}
    (hx_all : ∀ i : Fin m,
      inner ℝ x (paramNormalVec w (s i) (c i)) + paramNormalBias w b (s i) (c i) = 0)
    (σ : NeuronIdx n → ActivationPattern n) (hσ : ∀ i : Fin m, σ (c i) = s i) :
    (w, b) ∈ badHyperplaneSet (c k) (s k) ((I.erase k).image c) σ := by
  classical
  let S : Finset (NeuronIdx n) := (I.erase k).image c
  let inv : S → I.erase k := fun u ↦
    ⟨Classical.choose (Finset.mem_image.mp u.2),
      (Classical.choose_spec (Finset.mem_image.mp u.2)).1⟩
  have hce : ∀ u : S, c (inv u).1 = u.1 :=
    fun u ↦ (Classical.choose_spec (Finset.mem_image.mp u.2)).2
  let e : I.erase k ≃ S :=
    { toFun := fun j ↦ ⟨c j.1, Finset.mem_image_of_mem c j.2⟩
      invFun := inv
      left_inv := fun j ↦ Subtype.ext (hc (hce ⟨c j.1, Finset.mem_image_of_mem c j.2⟩))
      right_inv := fun u ↦ Subtype.ext (hce u) }
  have he_symm : ∀ u : S, e.symm u = inv u := fun _ ↦ rfl
  have hS_li : LinearIndependent ℝ (fun u : S ↦ paramNormalVec w (σ u.1) u.1) := by
    have heq : (fun u : S ↦ paramNormalVec w (σ u.1) u.1) =
        (fun j : I.erase k ↦ paramNormalVec w (s j.1) (c j.1)) ∘ e.symm := by
      funext u
      dsimp only [Function.comp_apply]
      rw [he_symm u, ← hce u, hσ]
    rw [heq]
    exact hJ_li.comp e.symm e.symm.injective
  have hS_combo : paramNormalVec w (s k) (c k) =
      ∑ u : S, α (e.symm u) • paramNormalVec w (σ u.1) u.1 := by
    rw [hα]
    have hsum : ∑ j : I.erase k, α j • paramNormalVec w (s j.1) (c j.1) =
        ∑ j : I.erase k, α (e.symm (e j)) • paramNormalVec w (σ (e j).1) (e j).1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : e.symm (e j) = j := e.symm_apply_apply j
      have hj2 : (e j).1 = c j.1 := rfl
      rw [hj1, hj2, hσ j.1]
    exact hsum.trans (Equiv.sum_comp e (fun u : S ↦ α (e.symm u) • paramNormalVec w (σ u.1) u.1))
  refine mem_badHyperplaneSet_of_linearCombo hS_li hS_combo (hx_all k) fun u ↦ ?_
  have hsu : σ u.1 = s (inv u).1 := (congrArg σ (hce u)).symm.trans (hσ (inv u).1)
  have hu := hx_all (inv u).1
  rwa [hce u, ← hsu] at hu

/-- Any network `(f.weight, f.bias)` violating the repaired `lem:randomHyperplanes` condition lies
in `allBadHyperplaneSets n`. -/
private theorem mem_allBadHyperplaneSets_of_violation {L : ℕ} {n : Fin (L + 1) → ℕ}
    {f : ReLUNetwork n} {m : ℕ} {s : Fin m → ActivationPattern n} {c : Fin m → NeuronIdx n}
    (hc : Function.Injective c)
    (hinter : (⋂ i, f.subjHyperplane (s i) (c i)).Nonempty)
    (hdep : ¬ LinearIndependent ℝ (fun i ↦ f.normalVec (s i) (c i).1 (c i).2)) :
    (f.weight, fun c' : NeuronIdx n ↦ f.bias c'.1 c'.2) ∈ allBadHyperplaneSets n := by
  let w : WeightParams n := f.weight
  let b : BiasParams n := fun c' : NeuronIdx n ↦ f.bias c'.1 c'.2
  let v : Fin m → EuclideanSpace ℝ (Fin (n 0)) := fun i ↦ paramNormalVec w (s i) (c i)
  have hv_eq : ∀ i : Fin m, f.normalVec (s i) (c i).1 (c i).2 = v i :=
    fun i ↦ normalVec_eq_paramNormalVec f (s i) (c i)
  have huniv_dep : ¬ LinearIndependent ℝ (fun i : (Finset.univ : Finset (Fin m)) ↦ v i.1) := by
    intro hli
    apply hdep
    have heq : (fun i : Fin m ↦ f.normalVec (s i) (c i).1 (c i).2) =
        (fun i : (Finset.univ : Finset (Fin m)) ↦ v i.1) ∘
          fun i : Fin m ↦ ⟨i, Finset.mem_univ i⟩ := by
      funext i
      exact hv_eq i
    rw [heq]
    exact hli.comp _ fun _ _ h ↦ congrArg Subtype.val h
  obtain ⟨I, _, hI_dep, hI_min⟩ := exists_minimal_dep_finset v huniv_dep
  have hI_ne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hI_dep linearIndependent_empty_type
  obtain ⟨k, hkI, hkmax⟩ := exists_max_layer_fin (fun i ↦ (c i).1) hI_ne
  obtain ⟨α, hα⟩ := exists_linearCombo_of_dep_erase_indep hkI hI_dep (hI_min k hkI)
  let σ : NeuronIdx n → ActivationPattern n := fun c' ↦
    if h : ∃ i : Fin m, c i = c' then s (Classical.choose h) else s k
  have hσ : ∀ i : Fin m, σ (c i) = s i := by
    intro i
    have hex : ∃ j : Fin m, c j = c i := ⟨i, rfl⟩
    simp only [σ, hex, dite_true]
    exact congrArg s (hc (Classical.choose_spec hex))
  have hS : ∀ c' ∈ (I.erase k).image c, c' ≠ c k ∧ c'.1 ≤ (c k).1 := by
    intro c' hc'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc'
    exact ⟨fun hEq ↦ (Finset.mem_erase.mp hj).1 (hc hEq), hkmax j (Finset.mem_of_mem_erase hj)⟩
  obtain ⟨x, hx⟩ := hinter
  have hx_all : ∀ i : Fin m,
      inner ℝ x (v i) + paramNormalBias w b (s i) (c i) = 0 := by
    intro i
    have hxi : x ∈ f.subjHyperplane (s i) (c i) := Set.mem_iInter.mp hx i
    rw [f.mem_subjHyperplane_iff, hv_eq i, normalBias_eq_paramNormalBias] at hxi
    exact hxi
  have hbad : (w, b) ∈ badHyperplaneSet (c k) (s k) ((I.erase k).image c) σ :=
    mem_badHyperplaneSet_of_circuit hc (hI_min k hkI) hα hx_all σ hσ
  exact mem_allBadHyperplaneSets_of_bad hS hbad

/-- Under `CondIndepAtomlessBiases`, the pullback of `allBadHyperplaneSets n` has probability `0`.
-/
private theorem prob_allBadHyperplaneSets_eq_zero {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {n : Fin (L + 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → WeightParams n} {B : Ω → BiasParams n}
    (hdist : CondIndepAtomlessBiases P W B) :
    P ((fun ω ↦ (W ω, B ω)) ⁻¹' allBadHyperplaneSets n) = 0 := by
  obtain ⟨hW, hB, κ, hκ, hlaw, hfib⟩ := hdist
  have hPW : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmeas_all : MeasurableSet (allBadHyperplaneSets n) := measurableSet_allBadHyperplaneSets n
  rw [← Measure.map_apply (hW.prodMk hB) hmeas_all, hlaw]
  refine measure_iUnion_null fun cStar ↦ measure_iUnion_null fun sStar ↦
    measure_iUnion_null fun S ↦ measure_iUnion_null fun hS ↦
      measure_iUnion_null fun σ ↦ ?_
  rw [Measure.compProd_apply (measurableSet_badHyperplaneSet cStar sStar S σ)]
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left
    (measurableSet_badHyperplaneSet cStar sStar S σ))).mpr ?_
  filter_upwards [hfib] with w hw
  obtain ⟨μ, hprob, hnull, hκw⟩ := hw
  rw [hκw]
  exact measure_pi_badHyperplaneSet_slice cStar sStar S hS σ w μ

/-! ### Counterexample to Unrepaired `lem:randomHyperplanes` and Repaired Version -/

/-- Counterexample to the unrepaired `lem:randomHyperplanes` when pairwise distinctness of neuron
indices is omitted: for `L = 1`, `n = ![1, 1]`, deterministic weight `W₁ = !![1]`, and
`b₁ ~ Uniform[0, 1]`, `CondIndepAtomlessBiases` holds, yet for every bias realization there exist
two distinct activation patterns `s 0 ≠ s 1` and repeated neuron index `c 0 = c 1 = ⟨0, 0⟩` whose
normal vectors are nonzero and linearly dependent while the two hyperplanes intersect nonemptily;
in particular, the unrepaired event has probability `0`. -/
theorem randomHyperplanes_counterexample :
    let w₀ : WeightParams ![1, 1] := fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)
    let P : Measure (BiasParams ![1, 1]) :=
      Measure.pi fun _ : NeuronIdx ![1, 1] ↦ ProbabilityTheory.uniformUnitMeasure
    let F : BiasParams ![1, 1] → ReLUNetwork ![1, 1] :=
      fun b ↦ mkReLUNetwork w₀ b ![1] 0
    IsProbabilityMeasure P ∧
    CondIndepAtomlessBiases P (fun _ ↦ w₀) id ∧
    (∀ b : BiasParams ![1, 1],
      ∃ (s : Fin 2 → ActivationPattern ![1, 1]) (c : Fin 2 → NeuronIdx ![1, 1]),
        Function.Injective s ∧
        (∀ i, (F b).normalVec (s i) (c i).1 (c i).2 ≠ 0) ∧
        (⋂ i, (F b).subjHyperplane (s i) (c i)).Nonempty ∧
        ¬ LinearIndependent ℝ (fun i ↦ (F b).normalVec (s i) (c i).1 (c i).2)) ∧
    P {b | ∀ (m : ℕ) (s : Fin m → ActivationPattern ![1, 1]) (c : Fin m → NeuronIdx ![1, 1]),
        (∀ i, (F b).normalVec (s i) (c i).1 (c i).2 ≠ 0) →
        (⋂ i, (F b).subjHyperplane (s i) (c i)).Nonempty →
        LinearIndependent ℝ (fun i ↦ (F b).normalVec (s i) (c i).1 (c i).2)} = 0 := by
  let w₀ : WeightParams ![1, 1] := fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)
  let P : Measure (BiasParams ![1, 1]) :=
    Measure.pi fun _ : NeuronIdx ![1, 1] ↦ ProbabilityTheory.uniformUnitMeasure
  let F : BiasParams ![1, 1] → ReLUNetwork ![1, 1] :=
    fun b ↦ mkReLUNetwork w₀ b ![1] 0
  have _ : IsProbabilityMeasure ProbabilityTheory.uniformUnitMeasure :=
    ProbabilityTheory.isProbabilityMeasure_uniformUnitMeasure
  have _ : NullSingletonClass ProbabilityTheory.uniformUnitMeasure :=
    nullSingletonClass_uniformUnitMeasure
  have hprobP : IsProbabilityMeasure P := inferInstance
  have hdist : CondIndepAtomlessBiases P (fun _ ↦ w₀) id :=
    condIndepAtomlessBiases_deterministic_weights w₀
      (fun _ ↦ ProbabilityTheory.uniformUnitMeasure)
  have hfail : ∀ b : BiasParams ![1, 1],
      ∃ (s : Fin 2 → ActivationPattern ![1, 1]) (c : Fin 2 → NeuronIdx ![1, 1]),
        Function.Injective s ∧
        (∀ i, (F b).normalVec (s i) (c i).1 (c i).2 ≠ 0) ∧
        (⋂ i, (F b).subjHyperplane (s i) (c i)).Nonempty ∧
        ¬ LinearIndependent ℝ (fun i ↦ (F b).normalVec (s i) (c i).1 (c i).2) := by
    intro b
    let l0 : Fin 1 := ⟨0, by decide⟩
    let j0 : Fin (![1, 1] l0.succ) := ⟨0, by decide⟩
    let r0 : Fin (![1, 1] 0) := ⟨0, by decide⟩
    let idx0 : NeuronIdx ![1, 1] := ⟨l0, j0⟩
    let s : Fin 2 → ActivationPattern ![1, 1] :=
      fun i _ _ ↦ decide (i = (1 : Fin 2))
    let c : Fin 2 → NeuronIdx ![1, 1] := fun _ ↦ idx0
    have hs_inj : Function.Injective s := by
      intro i j hEq
      have h00 : s i l0 j0 = s j l0 j0 := congrFun (congrFun hEq l0) j0
      fin_cases i <;> fin_cases j <;> simp [s] at h00 ⊢
    have hcoord_one : ∀ i : Fin 2, ((F b).normalVec (s i) l0 j0).ofLp r0 = 1 := by
      intro i
      rw [ReLUNetwork.normalVec_apply, Matrix.mul_apply]
      have hM : ∀ q : Fin (![1, 1] l0.castSucc),
          (F b).subjLayerMatrix (s i) l0.castSucc q r0 = if q = r0 then 1 else 0 := by
        intro q
        change (F b).subjLayerMatrix (s i) 0 q r0 = if q = r0 then 1 else 0
        rw [ReLUNetwork.subjLayerMatrix_zero]
        rfl
      have hW : ∀ q : Fin (![1, 1] l0.castSucc), (F b).weight l0 j0 q = 1 := fun _ ↦ rfl
      have hterm : ∀ q : Fin (![1, 1] l0.castSucc),
          (F b).weight l0 j0 q * (F b).subjLayerMatrix (s i) l0.castSucc q r0 =
            if q = r0 then (1 : ℝ) else 0 := by
        intro q
        rw [hW q, hM q, one_mul]
      simp_rw [hterm]
      change ∑ q : Fin 1, (if q = (0 : Fin 1) then (1 : ℝ) else 0) = 1
      simp
    have hvec : ∀ i : Fin 2, (F b).normalVec (s i) (c i).1 (c i).2 =
        WithLp.toLp 2 (fun _ : Fin (![1, 1] 0) ↦ (1 : ℝ)) := by
      intro i
      ext r
      have hr : r = r0 := Subsingleton.elim (α := Fin 1) r r0
      rw [hr]
      exact hcoord_one i
    have hnz : ∀ i : Fin 2, (F b).normalVec (s i) (c i).1 (c i).2 ≠ 0 := by
      intro i h0
      have h1 : ((F b).normalVec (s i) l0 j0).ofLp r0 = 1 := hcoord_one i
      have h0' : ((F b).normalVec (s i) l0 j0).ofLp r0 = 0 := by
        change ((F b).normalVec (s i) (c i).1 (c i).2).ofLp r0 = 0
        rw [h0]
        rfl
      exact zero_ne_one (h0'.symm.trans h1)
    have hinter : (⋂ i, (F b).subjHyperplane (s i) (c i)).Nonempty := by
      let x₀ : EuclideanSpace ℝ (Fin (![1, 1] 0)) :=
        WithLp.toLp 2 (fun _ : Fin (![1, 1] 0) ↦ -b idx0)
      refine ⟨x₀, Set.mem_iInter.mpr fun i ↦ ?_⟩
      rw [ReLUNetwork.mem_subjHyperplane_iff_subjReluArgs, ReLUNetwork.subjReluArgs_def]
      have hx_out : (F b).subjLayerOut (s i) x₀ l0.castSucc = x₀.ofLp :=
        (F b).subjLayerOut_zero (s i) x₀
      rw [hx_out]
      change (∑ q : Fin 1, (1 : ℝ) * (-b idx0)) + b idx0 = 0
      simp
    have hdep : ¬ LinearIndependent ℝ (fun i ↦ (F b).normalVec (s i) (c i).1 (c i).2) := by
      intro hli
      have h01 : (F b).normalVec (s 0) (c 0).1 (c 0).2 = (F b).normalVec (s 1) (c 1).1 (c 1).2 :=
        (hvec 0).trans (hvec 1).symm
      exact absurd (hli.injective h01) (by decide)
    exact ⟨s, c, hs_inj, hnz, hinter, hdep⟩
  have hzero :
      P {b | ∀ (m : ℕ) (s : Fin m → ActivationPattern ![1, 1]) (c : Fin m → NeuronIdx ![1, 1]),
          (∀ i, (F b).normalVec (s i) (c i).1 (c i).2 ≠ 0) →
          (⋂ i, (F b).subjHyperplane (s i) (c i)).Nonempty →
          LinearIndependent ℝ (fun i ↦ (F b).normalVec (s i) (c i).1 (c i).2)} = 0 := by
    have hemp :
        {b : BiasParams ![1, 1] |
          ∀ (m : ℕ) (s : Fin m → ActivationPattern ![1, 1]) (c : Fin m → NeuronIdx ![1, 1]),
            (∀ i, (F b).normalVec (s i) (c i).1 (c i).2 ≠ 0) →
            (⋂ i, (F b).subjHyperplane (s i) (c i)).Nonempty →
            LinearIndependent ℝ (fun i ↦ (F b).normalVec (s i) (c i).1 (c i).2)} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      obtain ⟨s, c, _, hnz, hinter, hdep⟩ := hfail b
      exact hdep (hall 2 s c hnz hinter)
    rw [hemp, measure_empty]
  exact ⟨hprobP, hdist, hfail, hzero⟩

/-- Repaired `lem:randomHyperplanes` (almost-sure form): under `CondIndepAtomlessBiases`, almost
surely every collection of subjective hyperplanes indexed by pairwise distinct neurons with nonzero
normal vectors and nonempty intersection has linearly independent normal vectors. -/
theorem ae_randomHyperplanes_of_injective {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {n : Fin (L + 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ReLUNetwork n}
    (hdist : CondIndepAtomlessBiases P (fun ω ↦ (F ω).weight)
      (fun ω c ↦ (F ω).bias c.1 c.2)) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ) (s : Fin m → ActivationPattern n) (c : Fin m → NeuronIdx n),
      Function.Injective c →
      (∀ i, (F ω).normalVec (s i) (c i).1 (c i).2 ≠ 0) →
      (⋂ i, (F ω).subjHyperplane (s i) (c i)).Nonempty →
      LinearIndependent ℝ (fun i ↦ (F ω).normalVec (s i) (c i).1 (c i).2) := by
  have hnull : P ((fun ω ↦ ((F ω).weight, fun c' ↦ (F ω).bias c'.1 c'.2)) ⁻¹'
      allBadHyperplaneSets n) = 0 :=
    prob_allBadHyperplaneSets_eq_zero hdist
  have hae : ∀ᵐ ω ∂P,
      ((F ω).weight, fun c' : NeuronIdx n ↦ (F ω).bias c'.1 c'.2) ∉ allBadHyperplaneSets n :=
    ae_iff.mpr (by simpa [Set.preimage] using hnull)
  filter_upwards [hae] with ω hω m s c hc _ hinter
  by_contra hdep
  exact hω (mem_allBadHyperplaneSets_of_violation hc hinter hdep)

/-- Repaired `lem:randomHyperplanes` (probability-`1` form). -/
theorem prob_randomHyperplanes_eq_one {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {n : Fin (L + 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ReLUNetwork n}
    (hdist : CondIndepAtomlessBiases P (fun ω ↦ (F ω).weight)
      (fun ω c ↦ (F ω).bias c.1 c.2)) :
    P {ω | ∀ (m : ℕ) (s : Fin m → ActivationPattern n) (c : Fin m → NeuronIdx n),
      Function.Injective c →
      (∀ i, (F ω).normalVec (s i) (c i).1 (c i).2 ≠ 0) →
      (⋂ i, (F ω).subjHyperplane (s i) (c i)).Nonempty →
      LinearIndependent ℝ (fun i ↦ (F ω).normalVec (s i) (c i).1 (c i).2)} = 1 :=
  prob_eq_one_of_ae (ae_randomHyperplanes_of_injective hdist)

/-! ### Almost-Sure Regularity (`thm:regularNetwork`) and Corollaries -/

/-- Deterministic deduction of network regularity from the repaired hyperplane-intersection
property: if every family of intersecting subjective hyperplanes at pairwise distinct neurons with
nonzero normal vectors has linearly independent normal vectors, then `f` is regular. -/
theorem ReLUNetwork.isRegular_of_randomHyperplanes {L : ℕ} {n : Fin (L + 1) → ℕ}
    {f : ReLUNetwork n}
    (h : ∀ (m : ℕ) (s : Fin m → ActivationPattern n) (c : Fin m → NeuronIdx n),
      Function.Injective c →
      (∀ i, f.normalVec (s i) (c i).1 (c i).2 ≠ 0) →
      (⋂ i, f.subjHyperplane (s i) (c i)).Nonempty →
      LinearIndependent ℝ (fun i ↦ f.normalVec (s i) (c i).1 (c i).2)) :
    f.IsRegular := by
  rw [ReLUNetwork.isRegular_def]
  intro x
  rw [ReLUNetwork.isRegularPoint_def]
  intro s _
  let S : Finset (NeuronIdx n) := f.subjCriticalIndices s x
  let e : S ≃ Fin S.card := S.equivFin
  have hli := h S.card (fun _ ↦ s) (fun i ↦ (e.symm i).1)
    (fun i j hEq ↦ e.symm.injective (Subtype.ext hEq))
    (fun i ↦ f.normalVec_ne_zero_of_mem_subjCriticalIndices (e.symm i).2)
    ⟨x, Set.mem_iInter.mpr fun i ↦
      (f.mem_subjHyperplane_iff_subjReluArgs s (e.symm i).1 x).mpr
        (f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices (e.symm i).2)⟩
  have heq : (fun c : S ↦ f.normalVec s c.1.1 c.1.2) =
      (fun i : Fin S.card ↦ f.normalVec s (e.symm i).1.1 (e.symm i).1.2) ∘ e := by
    funext c
    dsimp only [Function.comp_apply]
    have hc_eq : e.symm (e c) = c := e.symm_apply_apply c
    rw [hc_eq]
  rw [heq]
  exact hli.comp e e.injective

/-- Almost-sure regularity of a random ReLU network (`thm:regularNetwork`, a.e. form): under
`CondIndepAtomlessBiases`, almost surely every input `x ∈ ℝ^{n₀}` is a regular point of `F ω`. -/
theorem ae_isRegular_of_condIndepAtomlessBiases {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {n : Fin (L + 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ReLUNetwork n}
    (hdist : CondIndepAtomlessBiases P (fun ω ↦ (F ω).weight)
      (fun ω c ↦ (F ω).bias c.1 c.2)) :
    ∀ᵐ ω ∂P, (F ω).IsRegular :=
  (ae_randomHyperplanes_of_injective hdist).mono fun _ hω ↦
    ReLUNetwork.isRegular_of_randomHyperplanes hω

/-- Almost-sure regularity of a random ReLU network (`thm:regularNetwork`, probability-`1` form):
under `CondIndepAtomlessBiases`, `P {ω | (F ω).IsRegular} = 1`. -/
theorem prob_isRegular_eq_one {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {n : Fin (L + 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ReLUNetwork n}
    (hdist : CondIndepAtomlessBiases P (fun ω ↦ (F ω).weight)
      (fun ω c ↦ (F ω).bias c.1 c.2)) :
    P {ω | (F ω).IsRegular} = 1 :=
  prob_eq_one_of_ae (ae_isRegular_of_condIndepAtomlessBiases hdist)

/-- Specialization of `thm:regularNetwork` to deterministic hidden weights `w₀` and independent
atomless hidden biases `b ~ Measure.pi μ` (with arbitrary output-layer parameters). -/
theorem prob_isRegular_eq_one_deterministic_weights {L : ℕ} {n : Fin (L + 1) → ℕ}
    (w₀ : WeightParams n) (μ : NeuronIdx n → Measure ℝ)
    [∀ c, IsProbabilityMeasure (μ c)] [∀ c, NullSingletonClass (μ c)]
    (outW : BiasParams n → Fin (n (Fin.last L)) → ℝ) (outB : BiasParams n → ℝ) :
    Measure.pi μ {b | (mkReLUNetwork w₀ b (outW b) (outB b)).IsRegular} = 1 :=
  prob_isRegular_eq_one (F := fun b ↦ mkReLUNetwork w₀ b (outW b) (outB b))
    (condIndepAtomlessBiases_deterministic_weights w₀ μ)

/-- Specialization of `thm:regularNetwork` to independent hidden weights `w ~ μW` and independent
atomless hidden biases `b ~ Measure.pi μ` (with arbitrary output-layer parameters). -/
theorem prob_isRegular_eq_one_prod_independent {L : ℕ} {n : Fin (L + 1) → ℕ}
    (μW : Measure (WeightParams n)) [IsProbabilityMeasure μW]
    (μ : NeuronIdx n → Measure ℝ)
    [∀ c, IsProbabilityMeasure (μ c)] [∀ c, NullSingletonClass (μ c)]
    (outW : WeightParams n × BiasParams n → Fin (n (Fin.last L)) → ℝ)
    (outB : WeightParams n × BiasParams n → ℝ) :
    (μW.prod (Measure.pi μ))
      {p | (mkReLUNetwork p.1 p.2 (outW p) (outB p)).IsRegular} = 1 :=
  prob_isRegular_eq_one (F := fun p ↦ mkReLUNetwork p.1 p.2 (outW p) (outB p))
    (condIndepAtomlessBiases_prod_independent μW μ)

/-- Non-vacuous two-hidden-layer witness on architecture `![2, 2, 1]`: deterministic full-rank
hidden weights paired with i.i.d. `Uniform[0, 1]` hidden biases satisfy `CondIndepAtomlessBiases`
and produce a regular network with probability `1`. -/
theorem exampleUniformNet_prob_isRegular_eq_one :
    let w₀ : WeightParams ![2, 2, 1] := exampleActivationNet.weight
    let P : Measure (BiasParams ![2, 2, 1]) :=
      Measure.pi fun _ : NeuronIdx ![2, 2, 1] ↦ ProbabilityTheory.uniformUnitMeasure
    IsProbabilityMeasure P ∧
    CondIndepAtomlessBiases P (fun _ ↦ w₀) id ∧
    P {b | (mkReLUNetwork w₀ b ![1] 0).IsRegular} = 1 := by
  have _ : IsProbabilityMeasure ProbabilityTheory.uniformUnitMeasure :=
    ProbabilityTheory.isProbabilityMeasure_uniformUnitMeasure
  have _ : NullSingletonClass ProbabilityTheory.uniformUnitMeasure :=
    nullSingletonClass_uniformUnitMeasure
  refine ⟨inferInstance,
    condIndepAtomlessBiases_deterministic_weights exampleActivationNet.weight
      (fun _ ↦ ProbabilityTheory.uniformUnitMeasure),
    prob_isRegular_eq_one_deterministic_weights exampleActivationNet.weight
      (fun _ ↦ ProbabilityTheory.uniformUnitMeasure) (fun _ ↦ ![1]) (fun _ ↦ 0)⟩

end Papers.arxiv_2011_14895
