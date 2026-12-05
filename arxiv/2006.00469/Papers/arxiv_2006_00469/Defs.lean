/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiv Akshar Yadavalli, Ravi Kunjwal,
   "Contextuality in entanglement-assisted one-shot classical communication", arXiv:2006.00469
   (v4), https://arxiv.org/abs/2006.00469, DOI: https://doi.org/10.22331/q-2022-10-13-839.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Core Definitions for One-Shot Classical Communication and Contextuality

Core mathematical definitions and Section 2.1 basic lemmas for Yadavalli–Kunjwal,
*"Contextuality in entanglement-assisted one-shot classical communication"* (`arXiv:2006.00469v4`,
compiled source `ctxvsccarxivv6.tex`), sections 2–5 and 7:
- Discrete classical channels (`InformationTheory.IsDiscreteMarkovKernel`), input/output supports,
  channel hypergraph `channelHypergraph`, confusability graph `confusabilityGraph`, message
  encodings `IsEncoding`, zero-error codes `AdmitsZeroErrorCode`, and KS-uncolourability / KS sets;
- Operational prepare-and-measure models (`OperationalPM`, `SourceEquiv`, `MeasEquiv`) and
  ontological models (`OntologicalModel`, `IsPrepNoncontextual`, `IsMeasNoncontextual`);
- Entanglement/nonsignalling-assisted one-shot protocols (`ProtocolData`, `QuantumRealization`,
  `oneShotSuccess`, `classicalDetSuccess`, `classicalMaxSuccess`, `pncSuccess`, `pncMaxSuccess`),
  counterfactual Bell statistics (`BipartiteBehavior`, `IsNoSignalling`, `IsLocallyCausal`,
  `nonlocalGameWinProb`, `bellLocalMaxWinProb`).
-/

public section

namespace Papers.arxiv_2006_00469

open Matrix ProbabilityTheory InformationTheory Hypergraph
open scoped ComplexOrder

section ClassicalChannels

variable {X Y Msg H : Type*}

/-- Input support `Y_x = {y ∈ Y | N(y | x) > 0}` of a discrete classical channel `N` at `x`.
Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:92`. -/
@[expose]
def outputSupport (N : X → Y → ℝ) (x : X) : Set Y :=
  {y : Y | 0 < N x y}

lemma outputSupport_def (N : X → Y → ℝ) (x : X) :
    outputSupport N x = {y : Y | 0 < N x y} := rfl

@[simp]
lemma mem_outputSupport {N : X → Y → ℝ} {x : X} {y : Y} :
    y ∈ outputSupport N x ↔ 0 < N x y := Iff.rfl

/-- Output support `X_y = {x ∈ X | N(y | x) > 0}` of a discrete classical channel `N` at `y`.
Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:93`. -/
@[expose]
def inputSupport (N : X → Y → ℝ) (y : Y) : Set X :=
  {x : X | 0 < N x y}

lemma inputSupport_def (N : X → Y → ℝ) (y : Y) :
    inputSupport N y = {x : X | 0 < N x y} := rfl

@[simp]
lemma mem_inputSupport {N : X → Y → ℝ} {y : Y} {x : X} :
    x ∈ inputSupport N y ↔ 0 < N x y := Iff.rfl

/-- Channel hypergraph `H(N)` on vertices `X` whose hyperedges are the input supports `X_y`
indexed by `y ∈ Y`. Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:95`. -/
@[expose]
def channelHypergraph (N : X → Y → ℝ) : Hypergraph X where
  vertexSet := Set.univ
  edgeSet := Set.range (inputSupport N)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma channelHypergraph_def (N : X → Y → ℝ) :
    channelHypergraph N =
      ⟨Set.univ, Set.range (inputSupport N), fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
lemma channelHypergraph_vertexSet (N : X → Y → ℝ) :
    V(channelHypergraph N) = Set.univ := rfl

@[simp]
lemma channelHypergraph_edgeSet (N : X → Y → ℝ) :
    E(channelHypergraph N) = Set.range (inputSupport N) := rfl

/-- Two input symbols `x, x' ∈ X` are confusable if `Y_x ∩ Y_{x'} ≠ ∅`.
Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:95`. -/
@[expose]
def Confusable (N : X → Y → ℝ) (x x' : X) : Prop :=
  (outputSupport N x ∩ outputSupport N x').Nonempty

lemma confusable_def (N : X → Y → ℝ) (x x' : X) :
    Confusable N x x' = (outputSupport N x ∩ outputSupport N x').Nonempty := rfl

@[simp]
lemma confusable_iff {N : X → Y → ℝ} {x x' : X} :
    Confusable N x x' ↔ ∃ y : Y, 0 < N x y ∧ 0 < N x' y := Iff.rfl

lemma Confusable.symm {N : X → Y → ℝ} {x x' : X} (h : Confusable N x x') :
    Confusable N x' x :=
  let ⟨y, hyx, hyx'⟩ := h
  ⟨y, hyx', hyx⟩

lemma confusable_iff_hypergraph_adj {N : X → Y → ℝ} {x x' : X} :
    Confusable N x x' ↔ (channelHypergraph N).Adj x x' := by
  constructor
  · rintro ⟨y, hyx, hyx'⟩
    exact ⟨inputSupport N y, ⟨y, rfl⟩, hyx, hyx'⟩
  · rintro ⟨_, ⟨y, rfl⟩, hx, hx'⟩
    exact ⟨y, hx, hx'⟩

/-- Confusability graph `G(N)` of a channel `N` on vertex set `X`: distinct `x, x'` are adjacent
iff they are confusable (`Y_x ∩ Y_{x'} ≠ ∅`). Paper correspondence: Section 2.1,
`ctxvsccarxivv6.tex:95`. -/
@[expose]
def confusabilityGraph (N : X → Y → ℝ) : SimpleGraph X where
  Adj x x' := x ≠ x' ∧ Confusable N x x'
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Confusable.symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma confusabilityGraph_def (N : X → Y → ℝ) :
    confusabilityGraph N =
      ({ Adj := fun x x' ↦ x ≠ x' ∧ Confusable N x x'
         symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Confusable.symm h.2⟩⟩
         loopless := ⟨fun _ h ↦ h.1 rfl⟩ } : SimpleGraph X) := rfl

@[simp]
lemma confusabilityGraph_adj {N : X → Y → ℝ} {x x' : X} :
    (confusabilityGraph N).Adj x x' ↔ x ≠ x' ∧ Confusable N x x' := Iff.rfl

lemma confusable_refl_of_kernel [Fintype Y] {N : X → Y → ℝ}
    (hN : IsDiscreteMarkovKernel N) (x : X) : Confusable N x x := by
  obtain ⟨y, hy⟩ := (hN x).exists_pos
  exact ⟨y, hy, hy⟩

/-- An encoding `{X_m}_{m ∈ Msg}` of messages in `Msg` over `N`: mutually disjoint cliques in
`G(N)`. Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:97-99`. -/
@[expose]
def IsEncoding (N : X → Y → ℝ) (enc : Msg → Set X) : Prop :=
  (∀ m, (confusabilityGraph N).IsClique (enc m)) ∧
    ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (enc m₁) (enc m₂)

lemma isEncoding_def (N : X → Y → ℝ) (enc : Msg → Set X) :
    IsEncoding N enc =
      ((∀ m, (confusabilityGraph N).IsClique (enc m)) ∧
        ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (enc m₁) (enc m₂)) := rfl

@[simp]
lemma isEncoding_iff {N : X → Y → ℝ} {enc : Msg → Set X} :
    IsEncoding N enc ↔
      (∀ m, (confusabilityGraph N).IsClique (enc m)) ∧
        ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (enc m₁) (enc m₂) := Iff.rfl

/-- An encoding `{X_m}_{m ∈ Msg}` admits a zero-error code if there is a zero-error selector
`f : Msg → X` choosing one symbol `f m ∈ X_m` per message such that distinct messages map to
distinct, mutually non-confusable symbols (an independent set in `G(N)`).
Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:102-104`. -/
@[expose]
def AdmitsZeroErrorCode (N : X → Y → ℝ) (enc : Msg → Set X) : Prop :=
  ∃ f : Msg → X, (∀ m, f m ∈ enc m) ∧ Function.Injective f ∧
    (confusabilityGraph N).IsIndepSet (Set.range f)

lemma admitsZeroErrorCode_def (N : X → Y → ℝ) (enc : Msg → Set X) :
    AdmitsZeroErrorCode N enc =
      (∃ f : Msg → X, (∀ m, f m ∈ enc m) ∧ Function.Injective f ∧
        (confusabilityGraph N).IsIndepSet (Set.range f)) :=
  rfl

lemma admitsZeroErrorCode_iff {N : X → Y → ℝ} {enc : Msg → Set X} :
    AdmitsZeroErrorCode N enc ↔
      ∃ f : Msg → X, (∀ m, f m ∈ enc m) ∧ Function.Injective f ∧
        ∀ m₁ m₂, m₁ ≠ m₂ → ¬ Confusable N (f m₁) (f m₂) := by
  constructor
  · rintro ⟨f, hmem, hinj, hind⟩
    refine ⟨f, hmem, hinj, fun m₁ m₂ hne hconf ↦ ?_⟩
    exact hind ⟨m₁, rfl⟩ ⟨m₂, rfl⟩ (hinj.ne hne) ⟨hinj.ne hne, hconf⟩
  · rintro ⟨f, hmem, hinj, hnc⟩
    refine ⟨f, hmem, hinj, ?_⟩
    rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne hadj
    exact hnc m₁ m₂ (fun h ↦ hne (congrArg f h)) hadj.2

/-- A channel admits no nontrivial zero-error code (`q ≥ 2`) iff `G(N) = ⊤` (equivalently
`α(G(N)) = 1` when `X` is nonempty).
Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:102-104`. -/
lemma confusabilityGraph_eq_top_iff_indepNum_eq_one [Finite X] [Nonempty X] (N : X → Y → ℝ) :
    confusabilityGraph N = ⊤ ↔ (confusabilityGraph N).indepNum = 1 := by
  classical
  constructor
  · intro h
    rw [h]
    obtain ⟨t, ht⟩ := (⊤ : SimpleGraph X).exists_isNIndepSet_indepNum
    have hle1 : (⊤ : SimpleGraph X).indepNum ≤ 1 :=
      ht.card_eq ▸ Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hne
        exact ht.isIndepSet (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hne hne
    have h1le : 1 ≤ (⊤ : SimpleGraph X).indepNum := by
      let x₀ : X := Classical.arbitrary X
      simpa using SimpleGraph.IsIndepSet.card_le_indepNum (G := (⊤ : SimpleGraph X))
        (t := ({x₀} : Finset X)) fun a ha b hb hab _ ↦ by
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
          exact hab (ha.trans hb.symm)
    omega
  · intro hind
    ext x x'
    simp only [SimpleGraph.top_adj, confusabilityGraph_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    by_contra hnc
    have his : (confusabilityGraph N).IsIndepSet (({x, x'} : Finset X) : Set X) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hnc hadj.2
      · exact hnc hadj.2.symm
      · exact hab rfl
    have hle : ({x, x'} : Finset X).card ≤ (confusabilityGraph N).indepNum :=
      SimpleGraph.IsIndepSet.card_le_indepNum his
    rw [Finset.card_pair hne, hind] at hle
    omega

/-- If an encoding `{X_m}_{m ∈ Msg}` distinguishes all `q = |Msg|` messages using a zero-error
selector `f : Msg → X` with `f m ∈ X_m`, then `|Msg| ≤ α(G(N))`.
Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:102-104`. -/
lemma card_msg_le_indepNum_of_zeroErrorSelector [Finite X] [Finite Msg]
    (N : X → Y → ℝ) (enc : Msg → Set X) (f : Msg → X)
    (_hmem : ∀ m, f m ∈ enc m) (hinj : Function.Injective f)
    (hind : (confusabilityGraph N).IsIndepSet (Set.range f)) :
    Nat.card Msg ≤ (confusabilityGraph N).indepNum := by
  classical
  let _ : Fintype Msg := Fintype.ofFinite Msg
  have his : (confusabilityGraph N).IsIndepSet (Finset.image f Finset.univ : Set X) := by
    simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hind
  have hle := SimpleGraph.IsIndepSet.card_le_indepNum his
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at hle
  rwa [Nat.card_eq_fintype_card]

lemma AdmitsZeroErrorCode.card_le_indepNum [Finite X] [Finite Msg]
    {N : X → Y → ℝ} {enc : Msg → Set X} (h : AdmitsZeroErrorCode N enc) :
    Nat.card Msg ≤ (confusabilityGraph N).indepNum :=
  let ⟨f, hmem, hinj, hind⟩ := h
  card_msg_le_indepNum_of_zeroErrorSelector N enc f hmem hinj hind

/-- KS-colourability of a hypergraph `H`: existence of a `{0, 1}`-assignment (via `P : X → Prop`)
with `∃! v ∈ e, P v` for every hyperedge `e ∈ E(H)`. Note `KS-uncolourable` is `¬ IsKSColourable H`.
Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:112`. -/
@[expose]
def IsKSColourable (H : Hypergraph X) : Prop :=
  ∃ f : X → Bool, ∀ e ∈ E(H), ∃! x, x ∈ e ∧ f x = true

lemma isKSColourable_def (H : Hypergraph X) :
    IsKSColourable H = (∃ f : X → Bool, ∀ e ∈ E(H), ∃! x, x ∈ e ∧ f x = true) := rfl

lemma isKSColourable_iff {H : Hypergraph X} :
    IsKSColourable H ↔ ∃ S : Set X, ∀ e ∈ E(H), ∃! x, x ∈ e ∧ x ∈ S := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨{x | f x = true}, fun e he ↦ hf e he⟩
  · rintro ⟨S, hS⟩
    classical
    refine ⟨fun x ↦ decide (x ∈ S), fun e he ↦ ?_⟩
    simpa using hS e he

/-- A channel `N` is a Kochen–Specker (KS) channel if its channel hypergraph `H(N)` is
KS-uncolourable. Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:112`. -/
@[expose]
def IsKSChannel (N : X → Y → ℝ) : Prop :=
  ¬ IsKSColourable (channelHypergraph N)

lemma isKSChannel_def (N : X → Y → ℝ) :
    IsKSChannel N = ¬ IsKSColourable (channelHypergraph N) := rfl

/-- A KS set realizing a hypergraph `H` in dimension `d`: an assignment of projectors `P x`
(`PosSemidef` and idempotent) on `d` such that distinct adjacent vertices have orthogonal
projectors and every hyperedge `e ∈ E(H)` forms a PVM (`∑ x ∈ s, P x = 1`).
Paper correspondence: Section 2.1, `ctxvsccarxivv6.tex:112`. -/
@[expose]
def AdmitsKSSet (H : Hypergraph X) (d : Type*) [Fintype d] [DecidableEq d] : Prop :=
  ∃ P : X → Matrix d d ℂ,
    (∀ x, (P x).PosSemidef ∧ P x * P x = P x) ∧
    (∀ x x', x ≠ x' → H.Adj x x' → P x * P x' = 0) ∧
    (∀ e ∈ E(H), ∃ s : Finset X, (s : Set X) = e ∧ ∑ x ∈ s, P x = 1)

lemma admitsKSSet_def (H : Hypergraph X) (d : Type*) [Fintype d] [DecidableEq d] :
    AdmitsKSSet H d =
      (∃ P : X → Matrix d d ℂ,
        (∀ x, (P x).PosSemidef ∧ P x * P x = P x) ∧
        (∀ x x', x ≠ x' → H.Adj x x' → P x * P x' = 0) ∧
        (∀ e ∈ E(H), ∃ s : Finset X, (s : Set X) = e ∧ ∑ x ∈ s, P x = 1)) := rfl

/-- Regularity (`|Y_x| = k` for all `x`) and output-uniformity (`N(y | x) = 1 / k` on `Y_x`) of a
channel `N`. Paper correspondence: Section 5, `ctxvsccarxivv6.tex:282`. -/
@[expose]
def IsKRegularOutputUniform [Fintype Y] (N : X → Y → ℝ) (k : ℕ) : Prop :=
  0 < k ∧ ∀ x : X,
    (by classical exact (Finset.univ.filter fun y ↦ y ∈ outputSupport N x).card) = k ∧
    ∀ y : Y, N x y = by classical exact if y ∈ outputSupport N x then (k : ℝ)⁻¹ else 0

lemma isKRegularOutputUniform_def [Fintype Y] (N : X → Y → ℝ) (k : ℕ) :
    IsKRegularOutputUniform N k =
      (0 < k ∧ ∀ x : X,
        (by classical exact (Finset.univ.filter fun y ↦ y ∈ outputSupport N x).card) = k ∧
        ∀ y : Y, N x y = by classical exact if y ∈ outputSupport N x then (k : ℝ)⁻¹ else 0) :=
  rfl

lemma IsKRegularOutputUniform.isDiscreteMarkovKernel [Fintype Y] {N : X → Y → ℝ} {k : ℕ}
    (hN : IsKRegularOutputUniform N k) : IsDiscreteMarkovKernel N := by
  classical
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [(hN.2 x).2 y]
    split_ifs <;> positivity
  · simp_rw [(hN.2 x).2]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun y ↦ y ∈ outputSupport N x).card = k := by
      convert (hN.2 x).1
    rw [hcard]
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.1.ne'
    exact mul_inv_cancel₀ hk

end ClassicalChannels

section ContextualityAndProtocols

/-- Operational prepare-and-measure scenario (Section 2.2, `ctxvsccarxivv6.tex:116-123`):
source settings `S` preparing ensembles `{p(s|S), [s|S]}` and measurement settings `M` with outcomes
`m`, inducing joint distributions `p(m, s | M, S)`. -/
structure OperationalPM (Src SOut Meas MOut : Type*) [Fintype SOut] [Fintype MOut] where
  /-- Operational joint statistics `p(m, s | M, S)`. -/
  joint : Meas → Src → MOut → SOut → ℝ
  /-- Marginal source outcome distribution `p(s | S)`. -/
  sourceProb : Src → SOut → ℝ
  /-- Every marginal `p(⋅ | S)` is a probability distribution. -/
  sourceProb_dist : ∀ S : Src, IsProbDist (sourceProb S)
  /-- Nonnegativity of `p(m, s | M, S)`. -/
  joint_nonneg : ∀ M S m s, 0 ≤ joint M S m s
  /-- Marginalization over measurement outcomes `m` recovers `p(s | S)`. -/
  sum_joint_left : ∀ M S s, ∑ m : MOut, joint M S m s = sourceProb S s

/-- Operational equivalence of source settings `S ≃ S'`:
`∑_s p(m, s | M, S) = ∑_s' p(m, s' | M, S')` for all measurement events `[m | M]`.
Paper correspondence: Eq. (1), `ctxvsccarxivv6.tex:126-129`. -/
@[expose]
def SourceEquiv {Src SOut Meas MOut : Type*} [Fintype SOut] [Fintype MOut]
    (op : OperationalPM Src SOut Meas MOut) (S S' : Src) : Prop :=
  ∀ (M : Meas) (m : MOut), ∑ s : SOut, op.joint M S m s = ∑ s' : SOut, op.joint M S' m s'

lemma sourceEquiv_def {Src SOut Meas MOut : Type*} [Fintype SOut] [Fintype MOut]
    (op : OperationalPM Src SOut Meas MOut) (S S' : Src) :
    SourceEquiv op S S' =
      (∀ (M : Meas) (m : MOut),
        ∑ s : SOut, op.joint M S m s = ∑ s' : SOut, op.joint M S' m s') := rfl

/-- Operational equivalence of measurement events `[m | M] ≃ [m' | M']`:
`p(m, s | M, S) = p(m', s | M', S)` for all `[s | S]`. Paper correspondence: Eq. (2),
`ctxvsccarxivv6.tex:131-133`. -/
@[expose]
def MeasEquiv {Src SOut Meas MOut : Type*} [Fintype SOut] [Fintype MOut]
    (op : OperationalPM Src SOut Meas MOut) (M : Meas) (m : MOut) (M' : Meas) (m' : MOut) : Prop :=
  ∀ (S : Src) (s : SOut), op.joint M S m s = op.joint M' S m' s

lemma measEquiv_def {Src SOut Meas MOut : Type*} [Fintype SOut] [Fintype MOut]
    (op : OperationalPM Src SOut Meas MOut) (M : Meas) (m : MOut) (M' : Meas) (m' : MOut) :
    MeasEquiv op M m M' m' = (∀ (S : Src) (s : SOut), op.joint M S m s = op.joint M' S m' s) := rfl

/-- Ontological model of an operational prepare-and-measure scenario (Eq. (3),
`ctxvsccarxivv6.tex:138-141`). -/
structure OntologicalModel {Src SOut Meas MOut : Type*} [Fintype SOut] [Fintype MOut]
    (op : OperationalPM Src SOut Meas MOut) (Λ : Type*) [Fintype Λ] where
  /-- Source ontic sampling `μ(λ | S, s)`. -/
  muCond : Src → SOut → Λ → ℝ
  /-- Probability condition on `μ(⋅ | S, s)`. -/
  muCond_kernel : IsDiscreteMarkovKernel (fun Ss : Src × SOut ↦ muCond Ss.1 Ss.2)
  /-- Response function `ξ(m | M, λ)`. -/
  xi : Meas → Λ → MOut → ℝ
  /-- Probability condition on `ξ(⋅ | M, λ)`. -/
  xi_kernel : IsDiscreteMarkovKernel (fun Mlam : Meas × Λ ↦ xi Mlam.1 Mlam.2)
  /-- Reproduction of operational statistics `p(m, s | M, S)`. -/
  reproduces : ∀ M S m s,
    op.joint M S m s = ∑ lam : Λ, xi M lam m * (muCond S s lam * op.sourceProb S s)

/-- Joint ontic-outcome preparation distribution `μ(λ, s | S) = μ(λ | S, s) p(s | S)`.
Paper correspondence: Section 2.2, `ctxvsccarxivv6.tex:138`. -/
@[expose]
def OntologicalModel.muJoint {Src SOut Meas MOut Λ : Type*} [Fintype SOut] [Fintype MOut]
    [Fintype Λ] {op : OperationalPM Src SOut Meas MOut}
    (ont : OntologicalModel op Λ) (S : Src) (lam : Λ) (s : SOut) : ℝ :=
  ont.muCond S s lam * op.sourceProb S s

lemma OntologicalModel.muJoint_def {Src SOut Meas MOut Λ : Type*} [Fintype SOut] [Fintype MOut]
    [Fintype Λ] {op : OperationalPM Src SOut Meas MOut}
    (ont : OntologicalModel op Λ) (S : Src) (lam : Λ) (s : SOut) :
    ont.muJoint S lam s = ont.muCond S s lam * op.sourceProb S s := rfl

/-- Preparation noncontextuality (Eq. (4), `ctxvsccarxivv6.tex:144-149`):
`S ≃ S' ⇒ ∑ s, μ(λ, s | S) = ∑ s', μ(λ, s' | S')` for all `λ`. -/
@[expose]
def IsPrepNoncontextual {Src SOut Meas MOut Λ : Type*} [Fintype SOut] [Fintype MOut]
    [Fintype Λ] {op : OperationalPM Src SOut Meas MOut} (ont : OntologicalModel op Λ) : Prop :=
  ∀ S S' : Src, SourceEquiv op S S' →
    ∀ lam : Λ, ∑ s : SOut, ont.muJoint S lam s = ∑ s' : SOut, ont.muJoint S' lam s'

lemma isPrepNoncontextual_def {Src SOut Meas MOut Λ : Type*} [Fintype SOut] [Fintype MOut]
    [Fintype Λ] {op : OperationalPM Src SOut Meas MOut} (ont : OntologicalModel op Λ) :
    IsPrepNoncontextual ont =
      (∀ S S' : Src, SourceEquiv op S S' →
        ∀ lam : Λ, ∑ s : SOut, ont.muJoint S lam s = ∑ s' : SOut, ont.muJoint S' lam s') := rfl

/-- Measurement noncontextuality (Eq. (5), `ctxvsccarxivv6.tex:152-154`):
`[m | M] ≃ [m' | M'] ⇒ ξ(m | M, λ) = ξ(m' | M', λ)` for all `λ`. -/
@[expose]
def IsMeasNoncontextual {Src SOut Meas MOut Λ : Type*} [Fintype SOut] [Fintype MOut]
    [Fintype Λ] {op : OperationalPM Src SOut Meas MOut} (ont : OntologicalModel op Λ) : Prop :=
  ∀ M M' m m', MeasEquiv op M m M' m' → ∀ lam : Λ, ont.xi M lam m = ont.xi M' lam m'

lemma isMeasNoncontextual_def {Src SOut Meas MOut Λ : Type*} [Fintype SOut] [Fintype MOut]
    [Fintype Λ] {op : OperationalPM Src SOut Meas MOut} (ont : OntologicalModel op Λ) :
    IsMeasNoncontextual ont =
      (∀ M M' m m', MeasEquiv op M m M' m' → ∀ lam : Λ, ont.xi M lam m = ont.xi M' lam m') :=
  rfl

/-- Nonsignalling protocol data for one-shot classical communication over channel `N`
(Section 3.1, `ctxvsccarxivv6.tex:161-169`, Eq. (6)). Captures a bipartite behavior
`p(x, m' | m, y)` together with message prior `p(m)` and channel `N(y | x)`. -/
structure ProtocolData (Msg X Y : Type*) [Fintype Msg] [Fintype X] [Fintype Y] where
  /-- Message prior `p(m)`. -/
  msgPrior : Msg → ℝ
  /-- Message prior is a probability distribution. -/
  msgPrior_dist : IsProbDist msgPrior
  /-- Classical channel `N(y | x)`. -/
  channel : X → Y → ℝ
  /-- Channel is a Markov kernel. -/
  channel_kernel : IsDiscreteMarkovKernel channel
  /-- Alice's measurement outcome probabilities `p(x | m)`. -/
  aliceProb : Msg → X → ℝ
  /-- `p(⋅ | m)` is a probability distribution. -/
  aliceProb_kernel : IsDiscreteMarkovKernel aliceProb
  /-- Bob's guess distribution `p(m' | y, m, x)`. -/
  bobGuessProb : Y → Msg → X → Msg → ℝ
  /-- `p(⋅ | y, m, x)` is a probability distribution. -/
  bobGuessProb_kernel :
    IsDiscreteMarkovKernel (fun ymx : Y × Msg × X ↦ bobGuessProb ymx.1 ymx.2.1 ymx.2.2)
  /-- Induced counterfactual bipartite behavior `p(x, m' | m, y) = p(x | m) * p(m' | y, m, x)`. -/
  jointBehavior : Msg → Y → X → Msg → ℝ :=
    fun m y x m' ↦ aliceProb m x * bobGuessProb y m x m'
  /-- Joint behavior factorization `p(x, m' | m, y) = p(x | m) * p(m' | y, m, x)`. -/
  jointBehavior_eq :
    ∀ m y x m', jointBehavior m y x m' = aliceProb m x * bobGuessProb y m x m' := by
    intro _ _ _ _; rfl

/-- One-shot success probability `S` of a protocol (Eq. (6), `ctxvsccarxivv6.tex:166-169`). -/
@[expose]
def oneShotSuccess {Msg X Y : Type*} [Fintype Msg] [Fintype X] [Fintype Y]
    [DecidableEq Msg] (P : ProtocolData Msg X Y) : ℝ :=
  ∑ m : Msg, P.msgPrior m * ∑ x : X, P.aliceProb m x *
    ∑ y : Y, P.channel x y * ∑ m' : Msg, P.bobGuessProb y m x m' * (if m = m' then 1 else 0)

lemma oneShotSuccess_def {Msg X Y : Type*} [Fintype Msg] [Fintype X] [Fintype Y]
    [DecidableEq Msg] (P : ProtocolData Msg X Y) :
    oneShotSuccess P =
      ∑ m : Msg, P.msgPrior m * ∑ x : X, P.aliceProb m x *
        ∑ y : Y, P.channel x y * ∑ m' : Msg, P.bobGuessProb y m x m' * (if m = m' then 1 else 0) :=
  rfl

/-- Success probability of a deterministic (or Markov) classical strategy `(p_A, p_B)`
without entanglement (Section 4.1, `ctxvsccarxivv6.tex:191-196`). -/
@[expose]
def classicalStrategySuccess {Msg X Y : Type*} [Fintype Msg] [Fintype X] [Fintype Y]
    [DecidableEq Msg] (msgPrior : Msg → ℝ) (channel : X → Y → ℝ)
    (aliceStrat : Msg → X → ℝ) (bobStrat : Y → Msg → ℝ) : ℝ :=
  ∑ m : Msg, msgPrior m * ∑ x : X, aliceStrat m x *
    ∑ y : Y, channel x y * ∑ m' : Msg, bobStrat y m' * (if m = m' then 1 else 0)

lemma classicalStrategySuccess_def {Msg X Y : Type*} [Fintype Msg] [Fintype X] [Fintype Y]
    [DecidableEq Msg] (msgPrior : Msg → ℝ) (channel : X → Y → ℝ)
    (aliceStrat : Msg → X → ℝ) (bobStrat : Y → Msg → ℝ) :
    classicalStrategySuccess msgPrior channel aliceStrat bobStrat =
      ∑ m : Msg, msgPrior m * ∑ x : X, aliceStrat m x *
        ∑ y : Y, channel x y * ∑ m' : Msg, bobStrat y m' * (if m = m' then 1 else 0) := rfl

/-- Deterministic classical strategies indexed by `(fA : Msg → X, fB : Y → Msg)`
(Section 4.1, `ctxvsccarxivv6.tex:198-201`). -/
@[expose]
def classicalDetSuccess {Msg X Y : Type*} [Fintype Msg] [Fintype Y]
    [DecidableEq Msg] (msgPrior : Msg → ℝ) (channel : X → Y → ℝ)
    (fA : Msg → X) (fB : Y → Msg) : ℝ :=
  ∑ m : Msg, msgPrior m * ∑ y : Y, channel (fA m) y * (if m = fB y then 1 else 0)

lemma classicalDetSuccess_def {Msg X Y : Type*} [Fintype Msg] [Fintype Y]
    [DecidableEq Msg] (msgPrior : Msg → ℝ) (channel : X → Y → ℝ)
    (fA : Msg → X) (fB : Y → Msg) :
    classicalDetSuccess msgPrior channel fA fB =
      ∑ m : Msg, msgPrior m * ∑ y : Y, channel (fA m) y * (if m = fB y then 1 else 0) := rfl

/-- Optimal deterministic classical one-shot success probability `S_Cl^max`
(Eq. (9), `ctxvsccarxivv6.tex:198-201`). -/
@[expose]
noncomputable def classicalMaxSuccess {Msg X Y : Type*} [Fintype Msg] [Fintype Y]
    [DecidableEq Msg] (msgPrior : Msg → ℝ) (channel : X → Y → ℝ) : ℝ :=
  ⨆ c : (Msg → X) × (Y → Msg), classicalDetSuccess msgPrior channel c.1 c.2

lemma classicalMaxSuccess_def {Msg X Y : Type*} [Fintype Msg] [Fintype Y]
    [DecidableEq Msg] (msgPrior : Msg → ℝ) (channel : X → Y → ℝ) :
    classicalMaxSuccess msgPrior channel =
      ⨆ c : (Msg → X) × (Y → Msg), classicalDetSuccess msgPrior channel c.1 c.2 := rfl

/-- Explicit quantum realization of a protocol (Section 3.1, `ctxvsccarxivv6.tex:161-164`)
using a bipartite density matrix `ρ_AB` on `H_A × H_B`, Alice's POVMs `M_A m : X → Matrix`,
Bob's measurement setting selection `p(v | y)` and POVMs `M_v : O → Matrix`, and decoding
function `g : O → Y → Msg`. -/
structure QuantumRealization (Msg X Y V O H_A H_B : Type*)
    [Fintype Msg] [Fintype X] [Fintype Y] [Fintype V] [Fintype O]
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B] where
  /-- Shared bipartite quantum state `ρ_AB`. -/
  state : Matrix (H_A × H_B) (H_A × H_B) ℂ
  /-- Density matrix condition on `ρ_AB`. -/
  state_density : state.IsDensityMatrix
  /-- Alice's POVMs `{E^(m)_x}_{x ∈ X}` indexed by message `m`. -/
  alicePOVM : Msg → X → Matrix H_A H_A ℂ
  /-- Each `alicePOVM m` is a POVM. -/
  alicePOVM_isPOVM : ∀ m : Msg, IsPOVM (alicePOVM m)
  /-- Bob's conditional setting choice `p(v | y)`. -/
  bobSettingProb : Y → V → ℝ
  /-- `bobSettingProb` is a Markov kernel. -/
  bobSettingProb_kernel : IsDiscreteMarkovKernel bobSettingProb
  /-- Bob's POVMs `{E^(v)_z}_{z ∈ O}` indexed by setting `v`. -/
  bobPOVM : V → O → Matrix H_B H_B ℂ
  /-- Each `bobPOVM v` is a POVM. -/
  bobPOVM_isPOVM : ∀ v : V, IsPOVM (bobPOVM v)
  /-- Classical post-processing function `g(z, y) = m'`. -/
  decode : O → Y → Msg

/-- Bipartite Bell scenario behavior `p(a, b | s, t)` (Section 4.3, 5, Appendix A). -/
structure BipartiteBehavior (S T A B : Type*) [Fintype A] [Fintype B] where
  /-- Joint probability `p(a, b | s, t)`. -/
  prob : S → T → A → B → ℝ
  /-- Every setting pair yields a probability distribution over outcomes. -/
  prob_dist : ∀ s t, IsProbDist (fun ab : A × B ↦ prob s t ab.1 ab.2)

/-- Nonsignalling condition for a bipartite behavior (Section 4.3, Appendix A–B). -/
@[expose]
def IsNoSignalling {S T A B : Type*} [Fintype A] [Fintype B]
    (beh : BipartiteBehavior S T A B) : Prop :=
  (∀ s t t' a, ∑ b : B, beh.prob s t a b = ∑ b : B, beh.prob s t' a b) ∧
  (∀ s s' t b, ∑ a : A, beh.prob s t a b = ∑ a : A, beh.prob s' t a b)

lemma isNoSignalling_def {S T A B : Type*} [Fintype A] [Fintype B]
    (beh : BipartiteBehavior S T A B) :
    IsNoSignalling beh =
      ((∀ s t t' a, ∑ b : B, beh.prob s t a b = ∑ b : B, beh.prob s t' a b) ∧
        (∀ s s' t b, ∑ a : A, beh.prob s t a b = ∑ a : A, beh.prob s' t a b)) := rfl

/-- Local causality (`p(a, b | s, t) ∈ L`): existence of a finite ontic space `Ω` with shared
distribution `p(ω)` and local response kernels `p(a | s, ω)`, `p(b | t, ω)`.
Paper correspondence: Eq. (13), `ctxvsccarxivv6.tex:245-247`. -/
@[expose]
def IsLocallyCausal {S T A B : Type*} [Fintype A] [Fintype B]
    (beh : BipartiteBehavior S T A B) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (pΩ : Ω → ℝ) (pA : S → Ω → A → ℝ) (pB : T → Ω → B → ℝ),
    IsProbDist pΩ ∧
    IsDiscreteMarkovKernel (fun sw : S × Ω ↦ pA sw.1 sw.2) ∧
    IsDiscreteMarkovKernel (fun tw : T × Ω ↦ pB tw.1 tw.2) ∧
    ∀ s t a b, beh.prob s t a b = ∑ ω : Ω, pA s ω a * pB t ω b * pΩ ω

lemma isLocallyCausal_def {S T A B : Type*} [Fintype A] [Fintype B]
    (beh : BipartiteBehavior S T A B) :
    IsLocallyCausal beh =
      (∃ (Ω : Type) (_ : Fintype Ω) (pΩ : Ω → ℝ) (pA : S → Ω → A → ℝ) (pB : T → Ω → B → ℝ),
        IsProbDist pΩ ∧
        IsDiscreteMarkovKernel (fun sw : S × Ω ↦ pA sw.1 sw.2) ∧
        IsDiscreteMarkovKernel (fun tw : T × Ω ↦ pB tw.1 tw.2) ∧
        ∀ s t a b, beh.prob s t a b = ∑ ω : Ω, pA s ω a * pB t ω b * pΩ ω) := rfl

/-- Winning probability `S_Bell` of the nonlocal game constructed from channel `N`
(Eqs. (17)–(19), `ctxvsccarxivv6.tex:288-299`). -/
@[expose]
noncomputable def nonlocalGameWinProb {Msg X Y : Type*} [Fintype Msg] [Fintype X] [Fintype Y]
    [DecidableEq Msg] (N : X → Y → ℝ) (beh : BipartiteBehavior Msg Y X Msg) : ℝ :=
  ((Fintype.card Msg : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) *
    ∑ m : Msg, ∑ m' : Msg, ∑ x : X, ∑ y : Y,
      beh.prob m y x m' * (if 0 < N x y then (if m = m' then 1 else 0) else 1)

lemma nonlocalGameWinProb_def {Msg X Y : Type*} [Fintype Msg] [Fintype X] [Fintype Y]
    [DecidableEq Msg] (N : X → Y → ℝ) (beh : BipartiteBehavior Msg Y X Msg) :
    nonlocalGameWinProb N beh =
      ((Fintype.card Msg : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) *
        ∑ m : Msg, ∑ m' : Msg, ∑ x : X, ∑ y : Y,
          beh.prob m y x m' * (if 0 < N x y then (if m = m' then 1 else 0) else 1) := rfl

/-- Deterministic Bell-local bound `S_local^max` for the nonlocal game
(Eq. (20), `ctxvsccarxivv6.tex:314-316`). -/
@[expose]
noncomputable def bellLocalMaxWinProb (Msg : Type*) {X Y : Type*}
    [Fintype Msg] [Fintype Y] [DecidableEq Msg] (N : X → Y → ℝ) : ℝ :=
  ⨆ strat : (Msg → X) × (Y → Msg),
    ((Fintype.card Msg : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) *
      ∑ m : Msg, ∑ y : Y,
        if 0 < N (strat.1 m) y then (if m = strat.2 y then (1 : ℝ) else 0) else 1

lemma bellLocalMaxWinProb_def (Msg : Type*) {X Y : Type*}
    [Fintype Msg] [Fintype Y] [DecidableEq Msg] (N : X → Y → ℝ) :
    bellLocalMaxWinProb Msg N =
      ⨆ (strat : (Msg → X) × (Y → Msg)),
        ((Fintype.card Msg : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) *
          ∑ (m : Msg), ∑ (y : Y),
            if 0 < N (strat.1 m) y then (if m = strat.2 y then (1 : ℝ) else 0) else 1 :=
  rfl

/-- Finite two-player nonlocal game with referee question distribution `questionPrior` on `S × T`
and `[0, 1]`-valued acceptance probability `payoff a b s t`. -/
structure NonlocalGame (S T A B : Type*) [Fintype S] [Fintype T] where
  /-- Joint distribution of referee questions `(s, t) ∈ S × T`. -/
  questionPrior : S × T → ℝ
  /-- Question prior is a probability distribution. -/
  questionPrior_dist : IsProbDist questionPrior
  /-- Winning / acceptance payoff `V(a, b, s, t) ∈ [0, 1]`. -/
  payoff : A → B → S → T → ℝ
  /-- Payoffs are nonnegative. -/
  payoff_nonneg : ∀ a b s t, 0 ≤ payoff a b s t
  /-- Payoffs are at most `1`. -/
  payoff_le_one : ∀ a b s t, payoff a b s t ≤ 1

/-- Winning probability of a bipartite behavior `beh` in a nonlocal game `G`. -/
@[expose]
def NonlocalGame.winProb {S T A B : Type*} [Fintype S] [Fintype T] [Fintype A] [Fintype B]
    (G : NonlocalGame S T A B) (beh : BipartiteBehavior S T A B) : ℝ :=
  ∑ st : S × T, G.questionPrior st *
    ∑ ab : A × B, beh.prob st.1 st.2 ab.1 ab.2 * G.payoff ab.1 ab.2 st.1 st.2

lemma NonlocalGame.winProb_def {S T A B : Type*} [Fintype S] [Fintype T] [Fintype A] [Fintype B]
    (G : NonlocalGame S T A B) (beh : BipartiteBehavior S T A B) : G.winProb beh =
      ∑ st : S × T, G.questionPrior st *
        ∑ ab : A × B, beh.prob st.1 st.2 ab.1 ab.2 * G.payoff ab.1 ab.2 st.1 st.2 := rfl

/-- Deterministic classical strategy `(fA, fB)` winning probability in `G`. -/
@[expose]
def NonlocalGame.detWinProb {S T A B : Type*} [Fintype S] [Fintype T]
    (G : NonlocalGame S T A B) (fA : S → A) (fB : T → B) : ℝ :=
  ∑ st : S × T, G.questionPrior st * G.payoff (fA st.1) (fB st.2) st.1 st.2

lemma NonlocalGame.detWinProb_def {S T A B : Type*} [Fintype S] [Fintype T]
    (G : NonlocalGame S T A B) (fA : S → A) (fB : T → B) : G.detWinProb fA fB =
      ∑ st : S × T, G.questionPrior st * G.payoff (fA st.1) (fB st.2) st.1 st.2 := rfl

/-- Deterministic Bell-local bound `W_local^max` of a nonlocal game `G`. -/
@[expose]
noncomputable def NonlocalGame.localMaxWinProb {S T A B : Type*} [Fintype S] [Fintype T]
    (G : NonlocalGame S T A B) : ℝ :=
  ⨆ strat : (S → A) × (T → B), G.detWinProb strat.1 strat.2

lemma NonlocalGame.localMaxWinProb_def {S T A B : Type*} [Fintype S] [Fintype T]
    (G : NonlocalGame S T A B) :
    G.localMaxWinProb = ⨆ strat : (S → A) × (T → B), G.detWinProb strat.1 strat.2 := rfl

end ContextualityAndProtocols

end Papers.arxiv_2006_00469
