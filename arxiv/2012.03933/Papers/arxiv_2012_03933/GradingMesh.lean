module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.LinearAlgebra.RootSystem.Prod
public import PaperLib.LinearAlgebra.RootSystem.Subsystem
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Defs
public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import Papers.arxiv_2012_03933.BinaryDecompGraphs
public import Papers.arxiv_2012_03933.RootLineSystems
public import Papers.arxiv_2012_03933.StronglyRegularModels
public import Papers.arxiv_2012_03933.ThreeGradings
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.StdBasis
import Papers.arxiv_2012_03933.HighestRootMarks
import Papers.arxiv_2012_03933.RootBinaryDecompGraphs
import Papers.arxiv_2012_03933.ThreeGradingClassification
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# Grading Mesh of Simply-Laced Binary Decompositions (Figures 1–2)

Formalizes the nodes, valid transitions, and graph classification of the Section 3–4
grading mesh in Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard Model
Particles* (`arXiv:2012.03933`):

* `MeshNode`: canonical simply-laced root system nodes (`∅`, irreducible `DynkinType`, and
  unordered products `A_{p-1} × A_{q-1}` with `2 ≤ p ≤ q`);
* `ZeroSubsystemMatch` & `zeroSubsystemMatch_unique`: subsystem identification over `ℚ` and its
  uniqueness;
* `BinaryDecompStep`, `binaryDecompStep_classification`, `BinaryDecompStep.graph_classification`,
  and `not_exists_zero_E7`: every nontrivial `3`-grading of an irreducible simply-laced root
  system realizes one of the Figure 1–2 transitions (`Aₙ → Aₙ₋₁`, `Aₙ → A_{p-1} × A_{q-1}`,
  `Dₙ → Dₙ₋₁`, `Dₙ → Aₙ₋₁`, `E₆ → D₅`, `E₇ → E₆`; never `E₈`, never ending in `E₇`), with a
  vertex-transitive binary decomposition graph.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open SimpleGraph TauCeti.DynkinType

section MeshNodesAndUniqueness

/-- Canonical simply-laced nodes appearing in the Section 3–4 grading mesh (`Fig. 2`), where
`prodA p q` (`2 ≤ p ≤ q`) represents the unordered product `A_{p-1} × A_{q-1}`. -/
inductive MeshNode : Type
  | empty : MeshNode
  | irred : TauCeti.DynkinType → MeshNode
  | prodA : ℕ → ℕ → MeshNode
  deriving DecidableEq

/-- Well-formedness of a `MeshNode` as a valid simply-laced node of the grading mesh. -/
def MeshNode.Valid : MeshNode → Prop
  | .empty => True
  | .irred t => t.Valid ∧ t.IsSimplyLaced
  | .prodA p q => 2 ≤ p ∧ p ≤ q

private lemma dynkinType_numRoots_pos {t : TauCeti.DynkinType} (ht : t.Valid) :
    0 < t.numRoots := by
  cases t with
  | A n =>
    have hn : 1 ≤ n := TauCeti.DynkinType.valid_A.mp ht
    rw [TauCeti.DynkinType.numRoots_A]; positivity
  | B n =>
    have hn : 2 ≤ n := TauCeti.DynkinType.valid_B.mp ht
    rw [TauCeti.DynkinType.numRoots_B]; nlinarith
  | C n =>
    have hn : 3 ≤ n := TauCeti.DynkinType.valid_C.mp ht
    rw [TauCeti.DynkinType.numRoots_C]; nlinarith
  | D n =>
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp ht
    have h1 : 1 ≤ n - 1 := by omega
    rw [TauCeti.DynkinType.numRoots_D]; nlinarith
  | E6 => simp [TauCeti.DynkinType.numRoots_E6]
  | E7 => simp [TauCeti.DynkinType.numRoots_E7]
  | E8 => simp [TauCeti.DynkinType.numRoots_E8]
  | F4 => simp [TauCeti.DynkinType.numRoots_F4]
  | G2 => simp [TauCeti.DynkinType.numRoots_G2]

/-- Predicate asserting that the `0`-subsystem of a `3`-grading `(Φneg, Φzero, Φpos)` on
`t.simplyConnectedRootDatum ht` realizes `dst : MeshNode` over `ℚ`. -/
def ZeroSubsystemMatch (t : TauCeti.DynkinType) (ht : t.Valid)
    (Φneg Φzero Φpos : Set (Fin t.numRoots))
    (h3 : IsThreeGrading (t.simplyConnectedRootDatum ht) Φneg Φzero Φpos) :
    MeshNode → Prop
  | .empty => Φzero = ∅
  | .irred s => s.Valid ∧ s.IsSimplyLaced ∧
      let h3Q := (isThreeGrading_simplyConnected_iff_rational t ht Φneg Φzero Φpos).mp h3
      let hΨ := h3Q.zero_isAddClosed.isReflectionClosed h3Q.zero_isSymmetricSet
      let hCompl := (t.rationalRootSystem ht).isPerfectCompl_subrootSpan_subcorootSpan Φzero
      ∃ b₁ : ((t.rationalRootSystem ht).subsystem hΨ hCompl).Base,
        TauCeti.HasCartanType ((t.rationalRootSystem ht).subsystem hΨ hCompl) b₁ s
  | .prodA p q => ∃ _ : 2 ≤ p, ∃ _ : p ≤ q,
      let h3Q := (isThreeGrading_simplyConnected_iff_rational t ht Φneg Φzero Φpos).mp h3
      let hΨ := h3Q.zero_isAddClosed.isReflectionClosed h3Q.zero_isSymmetricSet
      let hCompl := (t.rationalRootSystem ht).isPerfectCompl_subrootSpan_subcorootSpan Φzero
      let P₁ := (TauCeti.DynkinType.A (p - 1)).rationalRootSystem
        (TauCeti.DynkinType.valid_A.mpr (by omega))
      let P₂ := (TauCeti.DynkinType.A (q - 1)).rationalRootSystem
        (TauCeti.DynkinType.valid_A.mpr (by omega))
      Nonempty (((t.rationalRootSystem ht).subsystem hΨ hCompl).Equiv (P₁.prod P₂))

private lemma hasCartanType_rootPairingBaseChange_equiv (t : TauCeti.DynkinType) (ht : t.Valid) :
    let P := t.rationalRootSystem ht
    let Q := TauCeti.rootPairingBaseChange ℚ P (t.toLinearMap_rationalRootSystem ht)
    Nonempty (P.Equiv Q) := by
  intro P Q
  let bP := t.rationalBase ht
  let bQ := TauCeti.rootPairingBaseChangeBase ℚ P (t.toLinearMap_rationalRootSystem ht) bP
  obtain ⟨e0, he0⟩ := (TauCeti.hasCartanType_iff bP t).mp (t.hasCartanType_rationalRootSystem ht)
  have hctQ : TauCeti.HasCartanType Q bQ t := (TauCeti.hasCartanType_iff bQ t).mpr
    ⟨(TauCeti.supportEquivRootPairingBaseChangeBase ℚ P _ bP).trans e0, fun i j ↦
      (TauCeti.cartanMatrix_rootPairingBaseChangeBase ℚ P _ bP i j).trans (he0 _ _)⟩
  exact TauCeti.nonempty_equiv_of_hasCartanType bP bQ t
    (t.hasCartanType_rationalRootSystem ht) hctQ

private lemma prod_baseChange_equiv {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    let P₁ := (TauCeti.DynkinType.A (p - 1)).rationalRootSystem
      (TauCeti.DynkinType.valid_A.mpr (by omega))
    let P₂ := (TauCeti.DynkinType.A (q - 1)).rationalRootSystem
      (TauCeti.DynkinType.valid_A.mpr (by omega))
    let Q₁ := TauCeti.rootPairingBaseChange ℚ P₁
      ((TauCeti.DynkinType.A (p - 1)).toLinearMap_rationalRootSystem
        (TauCeti.DynkinType.valid_A.mpr (by omega)))
    let Q₂ := TauCeti.rootPairingBaseChange ℚ P₂
      ((TauCeti.DynkinType.A (q - 1)).toLinearMap_rationalRootSystem
        (TauCeti.DynkinType.valid_A.mpr (by omega)))
    Nonempty ((Q₁.prod Q₂).Equiv (P₁.prod P₂)) := by
  intro P₁ P₂ Q₁ Q₂
  obtain ⟨e₁⟩ := hasCartanType_rootPairingBaseChange_equiv (.A (p - 1))
    (TauCeti.DynkinType.valid_A.mpr (by omega))
  obtain ⟨e₂⟩ := hasCartanType_rootPairingBaseChange_equiv (.A (q - 1))
    (TauCeti.DynkinType.valid_A.mpr (by omega))
  exact ⟨(RootPairing.Equiv.symm _ _ e₁).prod (RootPairing.Equiv.symm _ _ e₂)⟩

private lemma prod_comm_equiv {ι₁ ι₂ M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module ℚ M₁] [AddCommGroup M₂] [Module ℚ M₂]
    [AddCommGroup N₁] [Module ℚ N₁] [AddCommGroup N₂] [Module ℚ N₂]
    (P₁ : RootPairing ι₁ ℚ M₁ N₁) (P₂ : RootPairing ι₂ ℚ M₂ N₂) :
    Nonempty ((P₁.prod P₂).Equiv (P₂.prod P₁)) := by
  refine ⟨{ weightMap := (LinearEquiv.prodComm ℚ M₁ M₂).toLinearMap
            coweightMap := (LinearEquiv.prodComm ℚ N₂ N₁).toLinearMap
            indexEquiv := Equiv.sumComm ι₁ ι₂
            weight_coweight_transpose := ?_
            root_weightMap := funext fun x ↦ by rcases x with i₁ | i₂ <;> simp
            coroot_coweightMap := funext fun x ↦ by rcases x with i₂ | i₁ <;> simp
            bijective_weightMap := (LinearEquiv.prodComm ℚ M₁ M₂).bijective
            bijective_coweightMap := (LinearEquiv.prodComm ℚ N₂ N₁).bijective }⟩
  refine LinearMap.ext fun ⟨y₂, y₁⟩ ↦ LinearMap.ext fun ⟨x₁, x₂⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, LinearEquiv.coe_coe,
    LinearEquiv.prodComm_apply, Prod.swap_prod_mk, LinearMap.toPerfPair_apply,
    RootPairing.flip_toLinearMap, LinearMap.flip_apply, RootPairing.prod_toLinearMap,
    LinearMap.prodPairing_apply, add_comm]

private lemma finrank_fin_fun_prod (m n : ℕ) :
    Module.finrank ℚ ((Fin m → ℚ) × (Fin n → ℚ)) = m + n := by
  let b := (Pi.basisFun ℚ (Fin m)).prod (Pi.basisFun ℚ (Fin n))
  rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem zeroSubsystemMatch_unique {t : TauCeti.DynkinType} {ht : t.Valid}
    {Φneg Φzero Φpos : Set (Fin t.numRoots)}
    {h3 : IsThreeGrading (t.simplyConnectedRootDatum ht) Φneg Φzero Φpos}
    {d₁ d₂ : MeshNode}
    (hd₁ : ZeroSubsystemMatch t ht Φneg Φzero Φpos h3 d₁)
    (hd₂ : ZeroSubsystemMatch t ht Φneg Φzero Φpos h3 d₂) :
    d₁ = d₂ := by
  classical
  let h3Q := (isThreeGrading_simplyConnected_iff_rational t ht Φneg Φzero Φpos).mp h3
  let hΨ := h3Q.zero_isAddClosed.isReflectionClosed h3Q.zero_isSymmetricSet
  let hCompl := (t.rationalRootSystem ht).isPerfectCompl_subrootSpan_subcorootSpan Φzero
  let P₀ := (t.rationalRootSystem ht).subsystem hΨ hCompl
  have zero_irred : ∀ {s}, ZeroSubsystemMatch t ht Φneg Φzero Φpos h3 (.irred s) →
      P₀.IsIrreducible := fun {s} hs ↦
    let ⟨hsv, _, ⟨b₁, hct⟩⟩ := hs
    TauCeti.HasCartanType.isIrreducible hct hsv
  have zero_not_irred : ∀ {p q}, ZeroSubsystemMatch t ht Φneg Φzero Φpos h3 (.prodA p q) →
      ¬ P₀.IsIrreducible := by
    intro p q ⟨hp, hpq, ⟨e⟩⟩ hirr
    have hq : 2 ≤ q := le_trans hp hpq
    let : P₀.IsIrreducible := hirr
    have _ : Nontrivial (Fin (TauCeti.DynkinType.A (p - 1)).rank → ℚ) :=
      let _ : Nonempty (Fin (TauCeti.DynkinType.A (p - 1)).rank) :=
        ⟨⟨0, by simp [TauCeti.DynkinType.rank_A]; omega⟩⟩
      Function.nontrivial
    have _ : Nontrivial (Fin (TauCeti.DynkinType.A (q - 1)).rank → ℚ) :=
      let _ : Nonempty (Fin (TauCeti.DynkinType.A (q - 1)).rank) :=
        ⟨⟨0, by simp [TauCeti.DynkinType.rank_A]; omega⟩⟩
      Function.nontrivial
    exact RootPairing.not_isIrreducible_prod _ _ (e.isIrreducible)
  have zero_nonempty_irred : ∀ {s}, ZeroSubsystemMatch t ht Φneg Φzero Φpos h3 (.irred s) →
      Φzero ≠ ∅ := by
    intro s hs heq
    have hcard : Nat.card ↑Φzero = s.numRoots :=
      let ⟨hsv, _, ⟨b₁, hct⟩⟩ := hs
      natCard_eq_numRoots_of_hasCartanType b₁ hsv hct
    rw [heq] at hcard
    have h0 : s.numRoots = 0 := by simpa using hcard.symm
    have h2 : 0 < s.numRoots := dynkinType_numRoots_pos hs.1
    omega
  have zero_nonempty_prod : ∀ {p q}, ZeroSubsystemMatch t ht Φneg Φzero Φpos h3 (.prodA p q) →
      Φzero ≠ ∅ := by
    intro p q ⟨hp, hpq, ⟨e⟩⟩ heq
    have hq : 2 ≤ q := le_trans hp hpq
    have hc := Nat.card_congr e.indexEquiv
    rw [heq] at hc
    have hl : Nat.card ↑(∅ : Set (Fin t.numRoots)) = 0 := by simp
    rw [hl, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      TauCeti.DynkinType.numRoots_A, TauCeti.DynkinType.numRoots_A] at hc
    have hc' := hc.symm
    rw [Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.mul_eq_zero] at hc'
    omega
  cases d₁ with
  | empty =>
    cases d₂ with
    | empty => rfl
    | irred s₂ => exact absurd hd₁ (zero_nonempty_irred hd₂)
    | prodA p₂ q₂ => exact absurd hd₁ (zero_nonempty_prod hd₂)
  | irred s₁ =>
    cases d₂ with
    | empty => exact absurd hd₂ (zero_nonempty_irred hd₁)
    | irred s₂ =>
      let : P₀.IsIrreducible := zero_irred hd₁
      obtain ⟨hs₁v, _, b₁, hct₁⟩ := hd₁
      obtain ⟨hs₂v, _, b₂, hct₂⟩ := hd₂
      have h1 := hct₁.classifiedDynkinType_eq hs₁v
      have h2 := hct₂.classifiedDynkinType_eq hs₂v
      have hb := b₁.classifiedDynkinType_eq_classifiedDynkinType b₂
      rw [h1, h2] at hb; subst hb; rfl
    | prodA p₂ q₂ => exact absurd (zero_irred hd₁) (zero_not_irred hd₂)
  | prodA p₁ q₁ =>
    cases d₂ with
    | empty => exact absurd hd₂ (zero_nonempty_prod hd₁)
    | irred s₂ => exact absurd (zero_irred hd₂) (zero_not_irred hd₁)
    | prodA p₂ q₂ =>
      obtain ⟨hp₁, hpq₁, ⟨e₁⟩⟩ := hd₁
      obtain ⟨hp₂, hpq₂, ⟨e₂⟩⟩ := hd₂
      have hq₁ : 2 ≤ q₁ := le_trans hp₁ hpq₁
      have hq₂ : 2 ≤ q₂ := le_trans hp₂ hpq₂
      have hcard : (TauCeti.DynkinType.A (p₁ - 1)).numRoots +
            (TauCeti.DynkinType.A (q₁ - 1)).numRoots =
          (TauCeti.DynkinType.A (p₂ - 1)).numRoots +
            (TauCeti.DynkinType.A (q₂ - 1)).numRoots := by
        have hc := Nat.card_congr (e₁.indexEquiv.symm.trans e₂.indexEquiv)
        simpa [Nat.card_eq_fintype_card] using hc
      have hdim : Module.finrank ℚ ((Fin (TauCeti.DynkinType.A (p₁ - 1)).rank → ℚ) ×
            (Fin (TauCeti.DynkinType.A (q₁ - 1)).rank → ℚ)) =
          Module.finrank ℚ ((Fin (TauCeti.DynkinType.A (p₂ - 1)).rank → ℚ) ×
            (Fin (TauCeti.DynkinType.A (q₂ - 1)).rank → ℚ)) :=
        (e₂.comp (RootPairing.Equiv.symm _ _ e₁)).weightEquiv.finrank_eq
      rw [finrank_fin_fun_prod, finrank_fin_fun_prod, TauCeti.DynkinType.rank_A,
        TauCeti.DynkinType.rank_A, TauCeti.DynkinType.rank_A, TauCeti.DynkinType.rank_A] at hdim
      simp only [TauCeti.DynkinType.numRoots_A] at hcard
      have hsum : p₁ + q₁ = p₂ + q₂ := by omega
      have hprod : p₁ * q₁ = p₂ * q₂ := by
        zify [show 1 ≤ p₁ by omega, show 1 ≤ q₁ by omega,
              show 1 ≤ p₂ by omega, show 1 ≤ q₂ by omega] at hcard hsum
        nlinarith
      have hdiff : (p₁ : ℤ) - q₁ = (p₂ : ℤ) - q₂ ∨ (p₁ : ℤ) - q₁ = -((p₂ : ℤ) - q₂) := by
        have hsq : ((p₁ : ℤ) - q₁) ^ 2 = ((p₂ : ℤ) - q₂) ^ 2 := by
          have : (p₁ : ℤ) + q₁ = p₂ + q₂ := by exact_mod_cast hsum
          have : (p₁ : ℤ) * q₁ = p₂ * q₂ := by exact_mod_cast hprod
          nlinarith
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      rcases hdiff with h | h <;> have : p₁ = p₂ ∧ q₁ = q₂ := ⟨by omega, by omega⟩ <;>
        simp [this.1, this.2]

end MeshNodesAndUniqueness

section BinaryDecompSteps

/-- A genuine nontrivial `3`-grading `(Φneg, Φzero, Φpos)` of an irreducible valid simply-laced
root system `src` together with its classified target node `dst : MeshNode`. -/
structure BinaryDecompStep where
  /-- Source irreducible Dynkin type. -/
  src : TauCeti.DynkinType
  /-- Validity proof for `src`. -/
  hvalid : src.Valid
  /-- Simply-lacedness proof for `src`. -/
  hsl : src.IsSimplyLaced
  /-- Grade-`-1` root index set of the `3`-grading. -/
  Φneg : Set (Fin src.numRoots)
  /-- Grade-`0` root index set of the `3`-grading. -/
  Φzero : Set (Fin src.numRoots)
  /-- Grade-`1` root index set of the `3`-grading. -/
  Φpos : Set (Fin src.numRoots)
  /-- Proof that `(Φneg, Φzero, Φpos)` is a `3`-grading of `src`. -/
  h3 : IsThreeGrading (src.simplyConnectedRootDatum hvalid) Φneg Φzero Φpos
  /-- Nontriviality witness `Φpos.Nonempty`. -/
  hne : Φpos.Nonempty
  /-- Classified target node of the `0`-grade subsystem. -/
  dst : MeshNode
  /-- Isomorphism certificate matching `Φzero` to `dst`. -/
  hdst : ZeroSubsystemMatch src hvalid Φneg Φzero Φpos h3 dst

/-- Weight `|Φ₁|` of a binary decomposition step. -/
@[expose] noncomputable def BinaryDecompStep.weight (b : BinaryDecompStep) : ℕ :=
  b.Φpos.ncard

lemma BinaryDecompStep.weight_def (b : BinaryDecompStep) :
    b.weight = b.Φpos.ncard := rfl

/-- Binary decomposition non-orthogonality graph `nonOrthGraph (rootLineImage ...)` of `b`. -/
noncomputable abbrev BinaryDecompStep.graph (b : BinaryDecompStep) :
    SimpleGraph {l // l ∈ rootLineImage b.src b.hsl b.hvalid b.Φpos} :=
  nonOrthGraph (rootLineImage b.src b.hsl b.hvalid b.Φpos)

lemma BinaryDecompStep.isVertexTransitive (b : BinaryDecompStep) :
    b.graph.IsVertexTransitive :=
  (nonOrthGraph_threeGrading_classification b.src b.hsl b.hvalid b.h3 b.hne).1

private lemma classifiedDynkinType_rationalBase (t : TauCeti.DynkinType) (ht : t.Valid) :
    TauCeti.classifiedDynkinType (t.rationalBase ht) = t :=
  (t.hasCartanType_rationalRootSystem ht).classifiedDynkinType_eq ht

private lemma zeroSubsystemMatch_of_equiv_A_prod {t : TauCeti.DynkinType} {ht : t.Valid}
    {Φneg Φzero Φpos : Set (Fin t.numRoots)}
    {h3 : IsThreeGrading (t.simplyConnectedRootDatum ht) Φneg Φzero Φpos}
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (heqv :
      let h3Q := (isThreeGrading_simplyConnected_iff_rational t ht Φneg Φzero Φpos).mp h3
      let hΨ := h3Q.zero_isAddClosed.isReflectionClosed h3Q.zero_isSymmetricSet
      let hCompl := (t.rationalRootSystem ht).isPerfectCompl_subrootSpan_subcorootSpan Φzero
      let P₁ := TauCeti.rootPairingBaseChange ℚ
        ((TauCeti.DynkinType.A (p - 1)).rationalRootSystem
          (TauCeti.DynkinType.valid_A.mpr (Nat.le_sub_of_add_le hp2)))
        ((TauCeti.DynkinType.A (p - 1)).toLinearMap_rationalRootSystem
          (TauCeti.DynkinType.valid_A.mpr (Nat.le_sub_of_add_le hp2)))
      let P₂ := TauCeti.rootPairingBaseChange ℚ
        ((TauCeti.DynkinType.A (q - 1)).rationalRootSystem
          (TauCeti.DynkinType.valid_A.mpr (Nat.le_sub_of_add_le hq2)))
        ((TauCeti.DynkinType.A (q - 1)).toLinearMap_rationalRootSystem
          (TauCeti.DynkinType.valid_A.mpr (Nat.le_sub_of_add_le hq2)))
      Nonempty (((t.rationalRootSystem ht).subsystem hΨ hCompl).Equiv (P₁.prod P₂))) :
    ZeroSubsystemMatch t ht Φneg Φzero Φpos h3 (.prodA (min p q) (max p q)) := by
  obtain ⟨e⟩ := heqv
  obtain ⟨e_base⟩ := prod_baseChange_equiv hp2 hq2
  by_cases hpq : p ≤ q
  · rw [min_eq_left hpq, max_eq_right hpq]
    exact ⟨hp2, hpq, ⟨e_base.comp e⟩⟩
  · have hqp : q ≤ p := le_of_not_ge hpq
    rw [min_eq_right hqp, max_eq_left hqp]
    obtain ⟨e_comm⟩ := prod_comm_equiv
      ((TauCeti.DynkinType.A (p - 1)).rationalRootSystem _)
      ((TauCeti.DynkinType.A (q - 1)).rationalRootSystem _)
    exact ⟨hq2, hqp, ⟨e_comm.comp (e_base.comp e)⟩⟩

lemma exists_zeroSubsystemMatch_of_isThreeGrading {t : TauCeti.DynkinType}
    (ht : t.Valid) (hsl : t.IsSimplyLaced) {Φneg Φzero Φpos : Set (Fin t.numRoots)}
    (h3 : IsThreeGrading (t.simplyConnectedRootDatum ht) Φneg Φzero Φpos)
    (hne : Φpos.Nonempty) :
    ∃ dst : MeshNode, ZeroSubsystemMatch t ht Φneg Φzero Φpos h3 dst := by
  have h3Q := (isThreeGrading_simplyConnected_iff_rational t ht Φneg Φzero Φpos).mp h3
  have hcls := threeGrading_classification (t.rationalBase ht) h3Q hne
  rw [classifiedDynkinType_rationalBase t ht] at hcls
  cases t with
  | A n =>
    have hn : 1 ≤ n := TauCeti.DynkinType.valid_A.mp ht
    rcases hcls with ⟨p, q, _, _, hpq, _, hbr⟩
    rcases hbr with ⟨rfl, hz⟩ | ⟨hn2, _, b₁, hct⟩ | ⟨hp2, hq2, heqv⟩
    · exact ⟨.empty, hz⟩
    · exact ⟨.irred (.A (n - 1)), TauCeti.DynkinType.valid_A.mpr (by omega),
        TauCeti.DynkinType.isSimplyLaced_A _, b₁, hct⟩
    · exact ⟨.prodA (min p q) (max p q),
        zeroSubsystemMatch_of_equiv_A_prod (ht := ht) (h3 := h3) hp2 hq2 heqv⟩
  | D n =>
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp ht
    rcases hcls with ⟨_, ⟨rfl, b₁, hct⟩ | ⟨hn5, b₁, hct⟩⟩ | ⟨_, b₁, hct⟩
    · exact ⟨.irred (.A 3), TauCeti.DynkinType.valid_A.mpr (by decide),
        TauCeti.DynkinType.isSimplyLaced_A _, b₁, hct⟩
    · exact ⟨.irred (.D (n - 1)), TauCeti.DynkinType.valid_D.mpr (by omega),
        TauCeti.DynkinType.isSimplyLaced_D _, b₁, hct⟩
    · exact ⟨.irred (.A (n - 1)), TauCeti.DynkinType.valid_A.mpr (by omega),
        TauCeti.DynkinType.isSimplyLaced_A _, b₁, hct⟩
  | E6 =>
    rcases hcls with ⟨_, b₁, hct⟩
    exact ⟨.irred (.D 5), TauCeti.DynkinType.valid_D.mpr (by decide),
      TauCeti.DynkinType.isSimplyLaced_D _, b₁, hct⟩
  | E7 =>
    rcases hcls with ⟨_, b₁, hct⟩
    exact ⟨.irred .E6, TauCeti.DynkinType.valid_E6, TauCeti.DynkinType.isSimplyLaced_E6,
      b₁, hct⟩
  | E8 => exact False.elim hcls
  | B _ | C _ | F4 | G2 => simp at hsl

/-- **Exact Grading-Mesh Arrow Classification (Section 3–4, Figures 1–2):**
Every `BinaryDecompStep` realizes one of the exact simply-laced arrows:
* `Aₙ` (`n = 1`): `A₁ → ∅` (`weight = 1`);
* `Aₙ` (`2 ≤ n`): `Aₙ → Aₙ₋₁` (`weight = n`) or `Aₙ → A_{p-1} × A_{q-1}` (`weight = p * q`);
* `D₄`: `D₄ → A₃` (`weight = 6`);
* `Dₙ` (`5 ≤ n`): `Dₙ → Dₙ₋₁` (`weight = 2(n-1)`) or `Dₙ → Aₙ₋₁` (`weight = n(n-1)/2`);
* `E₆`: `E₆ → D₅` (`weight = 16`);
* `E₇`: `E₇ → E₆` (`weight = 27`). -/
theorem binaryDecompStep_classification (b : BinaryDecompStep) :
    match b.src with
    | .A n =>
        (n = 1 ∧ b.dst = .empty ∧ b.weight = 1) ∨
        (2 ≤ n ∧ b.dst = .irred (.A (n - 1)) ∧ b.weight = n) ∨
        (2 ≤ n ∧ ∃ p q : ℕ, 2 ≤ p ∧ p ≤ q ∧ p + q = n + 1 ∧
          b.dst = .prodA p q ∧ b.weight = p * q)
    | .D n =>
        (n = 4 ∧ b.dst = .irred (.A 3) ∧ b.weight = 6) ∨
        (5 ≤ n ∧ b.dst = .irred (.D (n - 1)) ∧ b.weight = 2 * (n - 1)) ∨
        (5 ≤ n ∧ b.dst = .irred (.A (n - 1)) ∧ b.weight = n * (n - 1) / 2)
    | .E6 => b.dst = .irred (.D 5) ∧ b.weight = 16
    | .E7 => b.dst = .irred .E6 ∧ b.weight = 27
    | .E8 | .B _ | .C _ | .F4 | .G2 => False := by
  rcases b with ⟨src, hval, hsl, Φneg, Φzero, Φpos, h3, hne, dst, hdst⟩
  have h3Q := (isThreeGrading_simplyConnected_iff_rational src hval Φneg Φzero Φpos).mp h3
  have hcls := threeGrading_classification (src.rationalBase hval) h3Q hne
  rw [classifiedDynkinType_rationalBase src hval] at hcls
  cases src with
  | A n =>
    have hn : 1 ≤ n := TauCeti.DynkinType.valid_A.mp hval
    rcases hcls with ⟨p, q, hp1, hq1, hpq_sum, hcard, hbr⟩
    rcases hbr with ⟨rfl, hz⟩ | ⟨hn2, hside, b₁, hct⟩ | ⟨hp2, hq2, heqv⟩
    · have hp_eq : p = 1 := by omega
      have hq_eq : q = 1 := by omega
      exact .inl ⟨rfl, zeroSubsystemMatch_unique hdst hz,
        by simpa [BinaryDecompStep.weight, hp_eq, hq_eq] using hcard⟩
    · have hmn : p * q = n := by
        rcases hside with rfl | rfl
        · rw [show q = n by omega, one_mul]
        · rw [show p = n by omega, mul_one]
      have hz' : ZeroSubsystemMatch (.A n) hval Φneg Φzero Φpos h3 (.irred (.A (n - 1))) :=
        ⟨TauCeti.DynkinType.valid_A.mpr (by omega), TauCeti.DynkinType.isSimplyLaced_A _,
          b₁, hct⟩
      exact .inr (.inl ⟨hn2, zeroSubsystemMatch_unique hdst hz', hcard.trans hmn⟩)
    · have hz' := zeroSubsystemMatch_of_equiv_A_prod (ht := hval) (h3 := h3) hp2 hq2 heqv
      exact .inr (.inr ⟨by omega, min p q, max p q, le_min hp2 hq2, min_le_max, by omega,
        zeroSubsystemMatch_unique hdst hz',
        by rw [BinaryDecompStep.weight, hcard]; rcases le_total p q with h | h <;>
          [rw [min_eq_left h, max_eq_right h]; rw [min_eq_right h, max_eq_left h, mul_comm]]⟩)
  | D n =>
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp hval
    rcases hcls with ⟨hcard, ⟨rfl, b₁, hct⟩ | ⟨hn5, b₁, hct⟩⟩ | ⟨hcard, b₁, hct⟩
    · have hz' : ZeroSubsystemMatch (.D 4) hval Φneg Φzero Φpos h3 (.irred (.A 3)) :=
        ⟨TauCeti.DynkinType.valid_A.mpr (by decide), TauCeti.DynkinType.isSimplyLaced_A _,
          b₁, hct⟩
      exact .inl ⟨rfl, zeroSubsystemMatch_unique hdst hz', hcard⟩
    · have hz' : ZeroSubsystemMatch (.D n) hval Φneg Φzero Φpos h3 (.irred (.D (n - 1))) :=
        ⟨TauCeti.DynkinType.valid_D.mpr (by omega), TauCeti.DynkinType.isSimplyLaced_D _,
          b₁, hct⟩
      exact .inr (.inl ⟨hn5, zeroSubsystemMatch_unique hdst hz', hcard⟩)
    · by_cases hn4 : n = 4
      · subst hn4
        have hz' : ZeroSubsystemMatch (.D 4) hval Φneg Φzero Φpos h3 (.irred (.A 3)) :=
          ⟨TauCeti.DynkinType.valid_A.mpr (by decide), TauCeti.DynkinType.isSimplyLaced_A _,
            b₁, hct⟩
        exact .inl ⟨rfl, zeroSubsystemMatch_unique hdst hz',
          by simpa [BinaryDecompStep.weight] using hcard⟩
      · have hz' : ZeroSubsystemMatch (.D n) hval Φneg Φzero Φpos h3 (.irred (.A (n - 1))) :=
          ⟨TauCeti.DynkinType.valid_A.mpr (by omega), TauCeti.DynkinType.isSimplyLaced_A _,
            b₁, hct⟩
        exact .inr (.inr ⟨by omega, zeroSubsystemMatch_unique hdst hz', hcard⟩)
  | E6 =>
    rcases hcls with ⟨hcard, b₁, hct⟩
    have hz' : ZeroSubsystemMatch .E6 hval Φneg Φzero Φpos h3 (.irred (.D 5)) :=
      ⟨TauCeti.DynkinType.valid_D.mpr (by decide), TauCeti.DynkinType.isSimplyLaced_D _, b₁, hct⟩
    exact ⟨zeroSubsystemMatch_unique hdst hz', hcard⟩
  | E7 =>
    rcases hcls with ⟨hcard, b₁, hct⟩
    have hz' : ZeroSubsystemMatch .E7 hval Φneg Φzero Φpos h3 (.irred .E6) :=
      ⟨TauCeti.DynkinType.valid_E6, TauCeti.DynkinType.isSimplyLaced_E6, b₁, hct⟩
    exact ⟨zeroSubsystemMatch_unique hdst hz', hcard⟩
  | E8 => exact hcls
  | B _ | C _ | F4 | G2 => simp at hsl

/-- No nontrivial `3`-grading of any valid irreducible simply-laced root system has a
zero-subsystem isomorphic to `E₇` (`main.tex` Sec. 4). -/
theorem not_exists_zero_E7 (b : BinaryDecompStep) : b.dst ≠ .irred .E7 := by
  have hcls := binaryDecompStep_classification b
  revert hcls
  cases b.src with
  | A n =>
    rintro (⟨_, hdst, _⟩ | ⟨_, hdst, _⟩ | ⟨_, _, _, _, _, _, hdst, _⟩) <;> simp [hdst]
  | D n =>
    rintro (⟨_, hdst, _⟩ | ⟨_, hdst, _⟩ | ⟨_, hdst, _⟩) <;> simp [hdst]
  | E6 => rintro ⟨hdst, _⟩; simp [hdst]
  | E7 => rintro ⟨hdst, _⟩; simp [hdst]
  | E8 | B _ | C _ | F4 | G2 => exact False.elim

/-- Every `BinaryDecompStep`'s graph matches its exact classification model (`rookGraph`,
`cocktailPartyGraph`, `triangularGraph`, `clebschComplGraph`, `schlafliGraphᶜ`). -/
theorem BinaryDecompStep.graph_classification (b : BinaryDecompStep) :
    match b.src with
    | .A n => (n = 1 ∧ b.dst = .empty ∧ Nonempty (b.graph ≃g rookGraph 1 1)) ∨
        (2 ≤ n ∧ b.dst = .irred (.A (n - 1)) ∧ Nonempty (b.graph ≃g rookGraph 1 n)) ∨
        (2 ≤ n ∧ ∃ p q : ℕ, 2 ≤ p ∧ p ≤ q ∧ p + q = n + 1 ∧ b.dst = .prodA p q ∧
          Nonempty (b.graph ≃g rookGraph p q))
    | .D n => (n = 4 ∧ b.dst = .irred (.A 3) ∧ Nonempty (b.graph ≃g triangularGraph 4)) ∨
        (5 ≤ n ∧ b.dst = .irred (.D (n - 1)) ∧
          Nonempty (b.graph ≃g cocktailPartyGraph (n - 1))) ∨
        (5 ≤ n ∧ b.dst = .irred (.A (n - 1)) ∧ Nonempty (b.graph ≃g triangularGraph n))
    | .E6 => b.dst = .irred (.D 5) ∧ Nonempty (b.graph ≃g clebschComplGraph)
    | .E7 => b.dst = .irred .E6 ∧ Nonempty (b.graph ≃g schlafliGraphᶜ)
    | .E8 | .B _ | .C _ | .F4 | .G2 => False := by
  have hwt := binaryDecompStep_classification b
  have hgr := (nonOrthGraph_threeGrading_classification b.src b.hsl b.hvalid b.h3 b.hne).2
  have hcard : Nat.card {l // l ∈ rootLineImage b.src b.hsl b.hvalid b.Φpos} = b.weight := by
    have hno : ∀ x ∈ b.Φpos, ∀ y ∈ b.Φpos,
        y ≠ (b.src.simplyConnectedRootDatum b.hvalid).reflectionPerm x x := fun x hx y hy h ↦
      Set.disjoint_left.mp b.h3.disjoint_neg_pos ((b.h3.pos_iff_neg x).mp hx) (h ▸ hy)
    obtain ⟨e⟩ := nonOrthGraph_rootLineImage_iso_rootSubGraph b.src b.hsl b.hvalid b.Φpos hno
    rw [BinaryDecompStep.weight, Nat.card_congr e.toEquiv]
    exact Set.ncard_def b.Φpos
  rcases b with ⟨src, hval, hsl, Φneg, Φzero, Φpos, h3, hne, dst, hdst⟩
  dsimp only [BinaryDecompStep.graph, BinaryDecompStep.weight] at hwt hgr hcard ⊢
  cases src with
  | A n =>
    rcases hgr with ⟨p, q, hp1, hq1, hpq, ⟨eR⟩⟩
    have hcR : Φpos.ncard = p * q := by
      rw [← hcard, Nat.card_congr eR.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have eSwap : Nonempty (rookGraph p q ≃g rookGraph q p) := by
      refine ⟨{ toEquiv := Equiv.prodComm (Fin p) (Fin q), map_rel_iff' := fun {a b} ↦ ?_ }⟩
      simp [rookGraph_adj, or_comm, and_comm]
    rcases hwt with ⟨rfl, hdst_eq, hw⟩ | ⟨hn2, hdst_eq, hw⟩ |
        ⟨hn2, p', q', hp', hpq', hsum', hdst_eq, hw⟩
    · have hp_eq : p = 1 := by omega
      have hq_eq : q = 1 := by omega
      subst hp_eq hq_eq
      exact .inl ⟨rfl, hdst_eq, ⟨eR⟩⟩
    · have hp_or_q : (p = 1 ∧ q = n) ∨ (p = n ∧ q = 1) := by
        zify [hp1, hq1] at hcR hw hpq
        have : (p : ℤ) + q = n + 1 := by omega
        have : ((p : ℤ) - 1) * ((q : ℤ) - 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with hp0 | hq0 <;> [left; right] <;> omega
      rcases hp_or_q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨hn2, hdst_eq, ⟨eR⟩⟩)
      · exact .inr (.inl ⟨hn2, hdst_eq, ⟨eR.trans eSwap.some⟩⟩)
    · have hpq_eq : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
        zify [hp1, hq1, show 1 ≤ p' by omega, show 1 ≤ q' by omega] at hcR hw hpq hsum'
        have hsq : ((p : ℤ) - q) ^ 2 = ((p' : ℤ) - q') ^ 2 := by nlinarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> [left; right] <;> omega
      rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr ⟨hn2, p, q, hp', hpq', hsum', hdst_eq, ⟨eR⟩⟩)
      · exact .inr (.inr ⟨hn2, q, p, hp', hpq', hsum', hdst_eq, ⟨eR.trans eSwap.some⟩⟩)
  | D n =>
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp hval
    rcases hgr with hC | hT
    · obtain ⟨eC⟩ := hC
      have hcC : Φpos.ncard = 2 * (n - 1) := by
        rw [← hcard, Nat.card_congr eC.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool]; omega
      rcases hwt with ⟨rfl, hdst_eq, hw⟩ | ⟨hn5, hdst_eq, hw⟩ | ⟨hn5, hdst_eq, hw⟩
      · exact .inl ⟨rfl, hdst_eq, ⟨eC.trans cocktailPartyGraph_three_iso_triangular.some⟩⟩
      · exact .inr (.inl ⟨hn5, hdst_eq, ⟨eC⟩⟩)
      · have h5 : 5 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ hn5
        have hEq : n * (n - 1) / 2 = 2 * (n - 1) := hw.symm.trans hcC
        omega
    · obtain ⟨eT⟩ := hT
      have hcT : Φpos.ncard = n * (n - 1) / 2 := by
        rw [← hcard, Nat.card_congr eT.toEquiv, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
        have heq : (Finset.univ.filter fun s : Finset (Fin n) ↦ s.card = 2) =
            Finset.powersetCard 2 Finset.univ := by ext s; simp
        rw [heq, Finset.card_powersetCard, Finset.card_fin, Nat.choose_two_right]
      rcases hwt with ⟨rfl, hdst_eq, hw⟩ | ⟨hn5, hdst_eq, hw⟩ | ⟨hn5, hdst_eq, hw⟩
      · exact .inl ⟨rfl, hdst_eq, ⟨eT⟩⟩
      · have h5 : 5 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ hn5
        have hEq : n * (n - 1) / 2 = 2 * (n - 1) := hcT.symm.trans hw
        omega
      · exact .inr (.inr ⟨hn5, hdst_eq, ⟨eT⟩⟩)
  | E6 => exact ⟨hwt.1, hgr⟩
  | E7 => exact ⟨hwt.1, hgr⟩
  | E8 => exact hwt
  | B _ | C _ | F4 | G2 => exact hwt

end BinaryDecompSteps

end Papers.arxiv_2012_03933
