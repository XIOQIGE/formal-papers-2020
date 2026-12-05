module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Negation and Implication
   in Partition Logic", arXiv:2007.05192 (v1), https://arxiv.org/abs/2007.05192. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_05192.ValidFormulas
public import PaperLib.Order.Partition.WhitmanEmbedding
import Papers.arxiv_2007_05192.ImplicationCharacterizations
import Mathlib.Tactic.FinCases

/-!
# Non-Distributivity of `Π(3)`, Distributivity Across `BooleanCore π`, and Equivalence Duals

Formalizes the second half of Section 6 (lines 691–747, Figure 3) and Section 7 (lines 749–791)
of David Ellerman, *Negation and Implication in Partition Logic* (`arXiv:2007.05192v1`,
`Negation-implicationInPartitionLogic2.tex`) under standard Lean
axioms: the complete enumeration and non-distributivity of the three-element partition lattice
`Π(3)`, two-way non-inclusion between partition tautologies and intuitionistic / open-set
validities, both distributive laws of upper-segment partitions `φ ∈ [π, ⊤]` across
`BooleanCore π`, modus ponens and its complementary equivalence-relation difference dual, and
Whitman equational completeness for negation/implication-free partition tautologies and bounded
lattice identities (`1 ⊓ π = π`, `0 ⊔ π = π`).

## Main declarations

- `piThreeAB`, `sigmaThreeBC`, `tauThreeAC`, `fin3_partition_cases`,
  `piThreeAB_sup_inf_ne_sup_inf_sup`, `distribFormula`, `isOpenSetValid_distribFormula`,
  `intProvable_distribFormula`, `not_isPartitionTautology_distribFormula`: `Π(3)` enumeration and
  non-distributivity.
- `not_isOpenSetValid_weakAbsLemFormula`, `not_isOpenSetValid_weakLemFormula`,
  `not_intProvable_weakLemFormula`, `exists_heytingAlgebra_not_heytingValid_weakAbsLemFormula`,
  `incomparable_partition_and_intuitionistic_tautologies`,
  `incomparable_partition_and_intuitionistic_tautologies_nat`: two-way non-inclusion between
  partition logic and intuitionistic logic.
- `sup_inf_booleanCore_distrib`, `inf_sup_booleanCore_distrib`, `sup_inf_relNeg_distrib`,
  `inf_sup_relNeg_distrib`: distributivity of `φ ≥ π` across `BooleanCore π`.
- `modusPonensFormula`, `inf_partImp_le`, `partImp_inf_partImp_eq_top`,
  `isPartitionTautology_modusPonensFormula`, `equivDiff`, `ofSetoid_equivDiff`,
  `equivDiff_eq_bot_iff`, `equivDiff_top_left`, `equivDiff_sup_equivDiff_eq_bot`,
  `boundedLatticeTermToFormula`, `evalPart_boundedLatticeTermToFormula`,
  `evalBounded_eq_top_of_isPartitionTautology`,
  `isPartitionTautology_boundedLatticeTermToFormula_iff`,
  `evalBounded_eq_of_isPartitionTautology_biimp`,
  `isPartitionTautology_biimp_boundedLatticeTermToFormula_iff`,
  `isPartitionTautology_top_inf_biimp`, `isPartitionTautology_bot_sup_biimp`: modus ponens,
  equivalence-relation difference dual, and Whitman bounded-lattice validity of lattice-only
  partition tautologies and identities.

## Source correspondence

- `Negation-implicationInPartitionLogic2.tex` (`arXiv:2007.05192v1`):
  - Section 6 (lines 691–747, Figure 3): two-way non-inclusion with intuitionistic logic, `Π(3)`
    non-distributivity (Peirce episode), and distributivity of `φ ∈ [π, 1]` across `B_π`.
  - Section 7 (lines 749–791): complementary equivalence-relation difference, modus ponens vs
    `π - (σ ∨ (π - σ))`, negation as difference from `U × U`, and bounded-lattice tautologies and
    identities via Whitman's theorem (`1 ∧ π = π`, `0 ∨ π = π`).
-/

public section

namespace Papers.arxiv_2007_05192

universe u v

section FinThreeNonDistributivityAndIncomparability

/-- Middle partition `π = {{a, b}, {c}} = {{0, 1}, {2}}` on `Fin 3` (`0 = a, 1 = b, 2 = c`). -/
def piThreeAB : (Setoid.Partitions (Fin 3))ᵒᵈ := ofSetoid (Setoid.ker fun x : Fin 3 ↦ x = 2)

/-- Middle partition `σ = {{a}, {b, c}} = {{0}, {1, 2}}` on `Fin 3` (`0 = a, 1 = b, 2 = c`). -/
def sigmaThreeBC : (Setoid.Partitions (Fin 3))ᵒᵈ := ofSetoid (Setoid.ker fun x : Fin 3 ↦ x = 0)

/-- Middle partition `τ = {{b}, {a, c}} = {{1}, {0, 2}}` on `Fin 3` (`0 = a, 1 = b, 2 = c`). -/
def tauThreeAC : (Setoid.Partitions (Fin 3))ᵒᵈ := ofSetoid (Setoid.ker fun x : Fin 3 ↦ x = 1)

private lemma toSetoid_piThreeAB_iff (u v : Fin 3) :
    toSetoid piThreeAB u v ↔ (u = 2 ↔ v = 2) := by
  rw [piThreeAB, toSetoid_ofSetoid]; exact eq_iff_iff

private lemma toSetoid_sigmaThreeBC_iff (u v : Fin 3) :
    toSetoid sigmaThreeBC u v ↔ (u = 0 ↔ v = 0) := by
  rw [sigmaThreeBC, toSetoid_ofSetoid]; exact eq_iff_iff

private lemma toSetoid_tauThreeAC_iff (u v : Fin 3) :
    toSetoid tauThreeAC u v ↔ (u = 1 ↔ v = 1) := by
  rw [tauThreeAC, toSetoid_ofSetoid]; exact eq_iff_iff

/-- Blocks of `piThreeAB` are `{{0, 1}, {2}}`. -/
theorem blocks_piThreeAB : blocks piThreeAB = {({0, 1} : Set (Fin 3)), ({2} : Set (Fin 3))} := by
  ext B; rw [mem_blocks_iff_exists_toSetoid]
  refine ⟨fun ⟨y, hy⟩ ↦ by subst hy; fin_cases y <;>
    [left; left; right] <;> (ext x; fin_cases x <;> simp [toSetoid_piThreeAB_iff]), ?_⟩
  rintro (rfl | rfl)
  · refine ⟨0, ?_⟩; ext x; fin_cases x <;> simp [toSetoid_piThreeAB_iff]
  · refine ⟨2, ?_⟩; ext x; fin_cases x <;> simp [toSetoid_piThreeAB_iff]

/-- Blocks of `sigmaThreeBC` are `{{0}, {1, 2}}`. -/
theorem blocks_sigmaThreeBC :
    blocks sigmaThreeBC = {({0} : Set (Fin 3)), ({1, 2} : Set (Fin 3))} := by
  ext B; rw [mem_blocks_iff_exists_toSetoid]
  refine ⟨fun ⟨y, hy⟩ ↦ by subst hy; fin_cases y <;>
    [left; right; right] <;> (ext x; fin_cases x <;> simp [toSetoid_sigmaThreeBC_iff]), ?_⟩
  rintro (rfl | rfl)
  · refine ⟨0, ?_⟩; ext x; fin_cases x <;> simp [toSetoid_sigmaThreeBC_iff]
  · refine ⟨1, ?_⟩; ext x; fin_cases x <;> simp [toSetoid_sigmaThreeBC_iff]

/-- Blocks of `tauThreeAC` are `{{1}, {0, 2}}`. -/
theorem blocks_tauThreeAC :
    blocks tauThreeAC = {({1} : Set (Fin 3)), ({0, 2} : Set (Fin 3))} := by
  ext B; rw [mem_blocks_iff_exists_toSetoid]
  refine ⟨fun ⟨y, hy⟩ ↦ by subst hy; fin_cases y <;>
    [right; left; right] <;> (ext x; fin_cases x <;> simp [toSetoid_tauThreeAC_iff]), ?_⟩
  rintro (rfl | rfl)
  · refine ⟨1, ?_⟩; ext x; fin_cases x <;> simp [toSetoid_tauThreeAC_iff]
  · refine ⟨0, ?_⟩; ext x; fin_cases x <;> simp [toSetoid_tauThreeAC_iff]

private lemma fin3_setoid_ext {r₁ r₂ : Setoid (Fin 3)}
    (h01 : r₁ 0 1 ↔ r₂ 0 1) (h12 : r₁ 1 2 ↔ r₂ 1 2) (h02 : r₁ 0 2 ↔ r₂ 0 2) : r₁ = r₂ := by
  ext u v; fin_cases u <;> fin_cases v
  exacts [iff_of_true (r₁.refl' 0) (r₂.refl' 0), h01, h02,
    ⟨fun h ↦ r₂.symm' (h01.mp (r₁.symm' h)), fun h ↦ r₁.symm' (h01.mpr (r₂.symm' h))⟩,
    iff_of_true (r₁.refl' 1) (r₂.refl' 1), h12,
    ⟨fun h ↦ r₂.symm' (h02.mp (r₁.symm' h)), fun h ↦ r₁.symm' (h02.mpr (r₂.symm' h))⟩,
    ⟨fun h ↦ r₂.symm' (h12.mp (r₁.symm' h)), fun h ↦ r₁.symm' (h12.mpr (r₂.symm' h))⟩,
    iff_of_true (r₁.refl' 2) (r₂.refl' 2)]

/-- Complete enumeration of `Π(3)`: every partition on `Fin 3` is `⊥`, `piThreeAB`,
`sigmaThreeBC`, `tauThreeAC`, or `⊤`. -/
theorem fin3_partition_cases (π : (Setoid.Partitions (Fin 3))ᵒᵈ) :
    π = ⊥ ∨ π = piThreeAB ∨ π = sigmaThreeBC ∨ π = tauThreeAC ∨ π = ⊤ := by
  by_cases h01 : toSetoid π 0 1 <;> by_cases h12 : toSetoid π 1 2 <;>
    by_cases h02 : toSetoid π 0 2
  · left; exact toSetoid_injective (fin3_setoid_ext (by simp [h01]) (by simp [h12]) (by simp [h02]))
  · exact False.elim (h02 ((toSetoid π).trans' h01 h12))
  · exact False.elim (h12 ((toSetoid π).trans' ((toSetoid π).symm' h01) h02))
  · right; left; exact toSetoid_injective (fin3_setoid_ext
      (by simp [h01, toSetoid_piThreeAB_iff]) (by simp [h12, toSetoid_piThreeAB_iff])
      (by simp [h02, toSetoid_piThreeAB_iff]))
  · exact False.elim (h01 ((toSetoid π).trans' h02 ((toSetoid π).symm' h12)))
  · right; right; left; exact toSetoid_injective (fin3_setoid_ext
      (by simp [h01, toSetoid_sigmaThreeBC_iff]) (by simp [h12, toSetoid_sigmaThreeBC_iff])
      (by simp [h02, toSetoid_sigmaThreeBC_iff]))
  · right; right; right; left; exact toSetoid_injective (fin3_setoid_ext
      (by simp [h01, toSetoid_tauThreeAC_iff]) (by simp [h12, toSetoid_tauThreeAC_iff])
      (by simp [h02, toSetoid_tauThreeAC_iff]))
  · right; right; right; right
    exact toSetoid_injective (fin3_setoid_ext (by simp [h01]) (by simp [h12]) (by simp [h02]))

/-- `piThreeAB ≠ ⊥`. -/
theorem piThreeAB_ne_bot : piThreeAB ≠ ⊥ := fun h ↦
  absurd ((toSetoid_piThreeAB_iff 0 2).mp (h ▸ (toSetoid_bot_r 0 2).mpr trivial)) (by decide)

/-- `piThreeAB ≠ ⊤`. -/
theorem piThreeAB_ne_top : piThreeAB ≠ ⊤ := fun h ↦
  absurd ((toSetoid_top_r 0 1).mp (h ▸ (toSetoid_piThreeAB_iff 0 1).mpr (by decide))) (by decide)

/-- On `Fin 3`, `sigmaThreeBC ⊓ tauThreeAC = ⊥` (`σ ∧ τ = 0`). -/
@[simp] theorem sigmaThreeBC_inf_tauThreeAC : sigmaThreeBC ⊓ tauThreeAC = ⊥ := by
  apply toSetoid_injective
  have h12 : toSetoid (sigmaThreeBC ⊓ tauThreeAC) 1 2 :=
    le_iff_toSetoid_le.mp inf_le_left ((toSetoid_sigmaThreeBC_iff 1 2).mpr (by decide))
  have h02 : toSetoid (sigmaThreeBC ⊓ tauThreeAC) 0 2 :=
    le_iff_toSetoid_le.mp inf_le_right ((toSetoid_tauThreeAC_iff 0 2).mpr (by decide))
  have h01 : toSetoid (sigmaThreeBC ⊓ tauThreeAC) 0 1 :=
    (toSetoid _).trans' h02 ((toSetoid _).symm' h12)
  exact fin3_setoid_ext (by simp [h01]) (by simp [h12]) (by simp [h02])

/-- On `Fin 3`, `piThreeAB ⊔ (sigmaThreeBC ⊓ tauThreeAC) = piThreeAB` (`π ∨ (σ ∧ τ) = π`). -/
theorem piThreeAB_sup_sigmaThreeBC_inf_tauThreeAC :
    piThreeAB ⊔ (sigmaThreeBC ⊓ tauThreeAC) = piThreeAB := by
  rw [sigmaThreeBC_inf_tauThreeAC, sup_bot_eq]

/-- On `Fin 3`, `piThreeAB ⊔ sigmaThreeBC = ⊤` (`π ∨ σ = 1`). -/
@[simp] theorem piThreeAB_sup_sigmaThreeBC : piThreeAB ⊔ sigmaThreeBC = ⊤ := by
  apply toSetoid_injective; ext u v
  rw [toSetoid_sup, Setoid.inf_iff_and, toSetoid_top_r, toSetoid_piThreeAB_iff,
    toSetoid_sigmaThreeBC_iff]; fin_cases u <;> fin_cases v <;> decide

/-- On `Fin 3`, `piThreeAB ⊔ tauThreeAC = ⊤` (`π ∨ τ = 1`). -/
@[simp] theorem piThreeAB_sup_tauThreeAC : piThreeAB ⊔ tauThreeAC = ⊤ := by
  apply toSetoid_injective; ext u v
  rw [toSetoid_sup, Setoid.inf_iff_and, toSetoid_top_r, toSetoid_piThreeAB_iff,
    toSetoid_tauThreeAC_iff]; fin_cases u <;> fin_cases v <;> decide

/-- On `Fin 3`, `(piThreeAB ⊔ sigmaThreeBC) ⊓ (piThreeAB ⊔ tauThreeAC) = ⊤`
(`(π ∨ σ) ∧ (π ∨ τ) = 1`). -/
theorem piThreeAB_sup_sigmaThreeBC_inf_piThreeAB_sup_tauThreeAC :
    (piThreeAB ⊔ sigmaThreeBC) ⊓ (piThreeAB ⊔ tauThreeAC) = ⊤ := by
  rw [piThreeAB_sup_sigmaThreeBC, piThreeAB_sup_tauThreeAC, top_inf_eq]

/-- **Non-distributivity of `Π(3)`**:
`piThreeAB ⊔ (sigmaThreeBC ⊓ tauThreeAC) ≠ (piThreeAB ⊔ sigmaThreeBC) ⊓ (piThreeAB ⊔ tauThreeAC)`.
-/
theorem piThreeAB_sup_inf_ne_sup_inf_sup :
    piThreeAB ⊔ (sigmaThreeBC ⊓ tauThreeAC) ≠
      (piThreeAB ⊔ sigmaThreeBC) ⊓ (piThreeAB ⊔ tauThreeAC) := by
  rw [piThreeAB_sup_sigmaThreeBC_inf_tauThreeAC,
    piThreeAB_sup_sigmaThreeBC_inf_piThreeAB_sup_tauThreeAC]
  exact piThreeAB_ne_top

/-- Propositional distributive law formula `(p ∨ (q ∧ r)) ↔ ((p ∨ q) ∧ (p ∨ r))`. -/
def distribFormula {P : Type*} (p q r : P) : IntFormula P :=
  ((IntFormula.var p).or ((IntFormula.var q).and (IntFormula.var r))).biimp
    (((IntFormula.var p).or (IntFormula.var q)).and ((IntFormula.var p).or (IntFormula.var r)))

/-- Definitional unfolding of `distribFormula`. -/
theorem distribFormula_def {P : Type*} (p q r : P) :
    distribFormula p q r =
      ((IntFormula.var p).or ((IntFormula.var q).and (IntFormula.var r))).biimp
        (((IntFormula.var p).or (IntFormula.var q)).and
          ((IntFormula.var p).or (IntFormula.var r))) := (rfl)

/-- `distribFormula p q r` is valid in every Heyting algebra. -/
theorem heytingValid_distribFormula (H : Type v) [HeytingAlgebra H] {P : Type*} (p q r : P) :
    HeytingValid H (distribFormula p q r) := fun v ↦
  (IntFormula.eval_biimp_eq_top_iff v _ _).mpr (sup_inf_left (v p) (v q) (v r))

/-- `distribFormula p q r` is open-set valid in every universe. -/
theorem isOpenSetValid_distribFormula {P : Type*} (p q r : P) :
    IsOpenSetValid.{u} (distribFormula p q r) :=
  isOpenSetValid_of_heytingValid fun H _ ↦ heytingValid_distribFormula H p q r

/-- `distribFormula p q r` is syntactically provable in intuitionistic propositional logic `IPC`.
-/
theorem intProvable_distribFormula {P : Type*} (p q r : P) :
    IntProvable (∅ : Set (IntFormula P)) (distribFormula p q r) :=
  IntProvable.iff_forall_eval_eq_top.mpr fun H _ v _ ↦ heytingValid_distribFormula H p q r v

/-- For pairwise distinct variables `p, q, r`, `distribFormula p q r` is not a partition
tautology. -/
theorem not_isPartitionTautology_distribFormula {P : Type*} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ IsPartitionTautology.{u} (distribFormula p q r) := by
  intro h
  let v : P → (Setoid.Partitions (Fin 3))ᵒᵈ := fun x ↦
    @ite _ (x = p) (Classical.propDecidable _) piThreeAB
      (@ite _ (x = q) (Classical.propDecidable _) sigmaThreeBC tauThreeAC)
  have hvp : v p = piThreeAB := by simp [v]
  have hvq : v q = sigmaThreeBC := by simp [v, hpq.symm]
  have hvr : v r = tauThreeAC := by simp [v, hpr.symm, hqr.symm]
  have hne : evalPart v (distribFormula p q r) ≠ ⊤ := by
    rw [distribFormula_def, ne_eq, evalPart_biimp_eq_top_iff]
    simp only [evalPart_or, evalPart_and, evalPart_var, hvp, hvq, hvr]
    exact piThreeAB_sup_inf_ne_sup_inf_sup
  let e : ULift.{u} (Fin 3) ≃ Fin 3 := Equiv.ulift
  have hnt : Nontrivial (ULift.{u} (Fin 3)) :=
    ⟨⟨ULift.up 0, ULift.up 1, mt ULift.up.inj (by decide)⟩⟩
  have htop := isPartitionTautology_iff.mp h (ULift.{u} (Fin 3)) (mapEquivPartitions e ∘ v)
  rw [← mapEquivPartitions_evalPart] at htop
  exact hne ((mapEquivPartitions e).injective (htop.trans (map_top (mapEquivPartitions e)).symm))

@[instance_reducible]
private def forkTopology : TopologicalSpace (ULift.{u} (Fin 3)) where
  IsOpen S := ULift.up 2 ∈ S → ULift.up 0 ∈ S ∧ ULift.up 1 ∈ S
  isOpen_univ _ := ⟨Set.mem_univ _, Set.mem_univ _⟩
  isOpen_inter _ _ hs ht h2 := ⟨⟨(hs h2.1).1, (ht h2.2).1⟩, ⟨(hs h2.1).2, (ht h2.2).2⟩⟩
  isOpen_sUnion _ hS := fun ⟨s, hs, h2s⟩ ↦ ⟨⟨s, hs, (hS s hs h2s).1⟩, ⟨s, hs, (hS s hs h2s).2⟩⟩

private lemma fork_open_compl_sup_compl_compl_ne_top :
    let _ : TopologicalSpace (ULift.{u} (Fin 3)) := forkTopology.{u}
    ∃ U₀ : TopologicalSpace.Opens (ULift.{u} (Fin 3)), U₀ᶜ ⊔ U₀ᶜᶜ ≠ ⊤ := by
  let _ : TopologicalSpace (ULift.{u} (Fin 3)) := forkTopology.{u}
  let U₀ : TopologicalSpace.Opens (ULift.{u} (Fin 3)) :=
    ⟨{ULift.up 0}, fun h ↦ absurd (ULift.up.inj (Set.mem_singleton_iff.mp h)) (by decide)⟩
  let U₁ : TopologicalSpace.Opens (ULift.{u} (Fin 3)) :=
    ⟨{ULift.up 1}, fun h ↦ absurd (ULift.up.inj (Set.mem_singleton_iff.mp h)) (by decide)⟩
  refine ⟨U₀, fun htop ↦ ?_⟩
  have hdisj : Disjoint U₁ U₀ := by
    rw [disjoint_iff]; ext ⟨x⟩
    change (ULift.up x ∈ ({ULift.up 1} : Set _) ∧ ULift.up x ∈ ({ULift.up 0} : Set _)) ↔ False
    simp only [Set.mem_singleton_iff, iff_false, not_and]
    intro h1 h0; exact absurd ((ULift.up.inj h1).symm.trans (ULift.up.inj h0)) (by decide)
  have hu₁ : ULift.up 1 ∈ U₀ᶜ := hdisj.le_compl_right (Set.mem_singleton (ULift.up 1))
  have h2top : ULift.up 2 ∈ (U₀ᶜ ⊔ U₀ᶜᶜ : TopologicalSpace.Opens (ULift.{u} (Fin 3))) := by
    rw [htop]; trivial
  rcases h2top with h2c | h2cc
  · have h0bot : ULift.up 0 ∈ (U₀ ⊓ U₀ᶜ : TopologicalSpace.Opens (ULift.{u} (Fin 3))) :=
      ⟨Set.mem_singleton (ULift.up 0), (U₀ᶜ.isOpen h2c).1⟩
    rw [inf_compl_eq_bot] at h0bot; exact h0bot
  · have h1bot : ULift.up 1 ∈ (U₀ᶜ ⊓ U₀ᶜᶜ : TopologicalSpace.Opens (ULift.{u} (Fin 3))) :=
      ⟨hu₁, (U₀ᶜᶜ.isOpen h2cc).2⟩
    rw [inf_compl_eq_bot] at h1bot; exact h1bot

/-- `weakAbsLemFormula p` (`¬ σ ∨ ¬¬ σ`) is not open-set valid in any universe. -/
theorem not_isOpenSetValid_weakAbsLemFormula {P : Type*} (p : P) :
    ¬ IsOpenSetValid.{u} (weakAbsLemFormula p) := by
  intro h; let _ : TopologicalSpace (ULift.{u} (Fin 3)) := forkTopology.{u}
  obtain ⟨U₀, hne⟩ := fork_open_compl_sup_compl_compl_ne_top.{u}
  have htop := isOpenSetValid_iff.mp h (ULift.{u} (Fin 3)) (fun _ ↦ U₀)
  simp only [weakAbsLemFormula_def, IntFormula.eval_or, IntFormula.eval_neg,
    IntFormula.eval_var] at htop
  exact hne htop

/-- For distinct variables `p ≠ q`, `weakLemFormula p q` is not open-set valid in any universe. -/
theorem not_isOpenSetValid_weakLemFormula {P : Type*} {p q : P} (hpq : p ≠ q) :
    ¬ IsOpenSetValid.{u} (weakLemFormula p q) := by
  intro h; let _ : TopologicalSpace (ULift.{u} (Fin 3)) := forkTopology.{u}
  obtain ⟨U₀, hne⟩ := fork_open_compl_sup_compl_compl_ne_top.{u}
  let v : P → TopologicalSpace.Opens (ULift.{u} (Fin 3)) :=
    fun x ↦ @ite _ (x = p) (Classical.propDecidable _) U₀ ⊥
  have hvp : v p = U₀ := by simp [v]
  have hvq : v q = ⊥ := by simp [v, hpq.symm]
  have htop := isOpenSetValid_iff.mp h (ULift.{u} (Fin 3)) v
  simp only [weakLemFormula_def, IntFormula.eval_or, IntFormula.eval_imp, IntFormula.eval_var,
    hvp, hvq, himp_bot] at htop
  exact hne htop

/-- For distinct variables `p ≠ q`, `weakLemFormula p q` is not provable in intuitionistic logic
`IPC`. -/
theorem not_intProvable_weakLemFormula {P : Type*} {p q : P} (hpq : p ≠ q) :
    ¬ IntProvable (∅ : Set (IntFormula P)) (weakLemFormula p q) :=
  fun hprov ↦ not_isOpenSetValid_weakLemFormula.{0} hpq (isOpenSetValid_of_intProvable hprov)

/-- `weakAbsLemFormula p` fails algebraic validity in some `HeytingAlgebra` in `Type u`, and is
not provable in intuitionistic logic `IPC`. -/
theorem exists_heytingAlgebra_not_heytingValid_weakAbsLemFormula {P : Type*} (p : P) :
    (∃ (H : Type u) (_ : HeytingAlgebra H), ¬ HeytingValid H (weakAbsLemFormula p)) ∧
      ¬ IntProvable (∅ : Set (IntFormula P)) (weakAbsLemFormula p) := by
  refine ⟨?_, fun hprov ↦ not_isOpenSetValid_weakAbsLemFormula.{0} p
    (isOpenSetValid_of_intProvable hprov)⟩
  let _ : TopologicalSpace (ULift.{u} (Fin 3)) := forkTopology.{u}
  refine ⟨TopologicalSpace.Opens (ULift.{u} (Fin 3)), inferInstance, fun hval ↦ ?_⟩
  obtain ⟨U₀, hne⟩ := fork_open_compl_sup_compl_compl_ne_top.{u}
  have htop := hval (fun _ ↦ U₀)
  simp only [weakAbsLemFormula_def, IntFormula.eval_or, IntFormula.eval_neg,
    IntFormula.eval_var] at htop
  exact hne htop

/-- **Two-Way Non-Inclusion Between Partition and Intuitionistic Tautologies**: there exists a
partition tautology (e.g. `weakLemFormula p q`) that is neither open-set valid nor provable in
`IPC`, and an intuitionistically provable / Heyting-valid formula (`distribFormula p q r`) that is
not a partition tautology. -/
theorem incomparable_partition_and_intuitionistic_tautologies {P : Type*} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (∃ φ : IntFormula P, IsPartitionTautology.{u} φ ∧ ¬ IsOpenSetValid.{v} φ ∧
      ¬ IntProvable (∅ : Set (IntFormula P)) φ) ∧
      (∃ ψ : IntFormula P, IsOpenSetValid.{v} ψ ∧
        (∀ (H : Type v) [HeytingAlgebra H], HeytingValid H ψ) ∧
        IntProvable (∅ : Set (IntFormula P)) ψ ∧
        ¬ IsPartitionTautology.{u} ψ) :=
  ⟨⟨weakLemFormula p q, isPartitionTautology_weakLemFormula p q,
      not_isOpenSetValid_weakLemFormula hpq, not_intProvable_weakLemFormula hpq⟩,
    ⟨distribFormula p q r, isOpenSetValid_distribFormula p q r,
      fun H _ ↦ heytingValid_distribFormula H p q r,
      intProvable_distribFormula p q r,
      not_isPartitionTautology_distribFormula hpq hpr hqr⟩⟩

/-- Concrete hypothesis-free specialization of two-way non-inclusion over `IntFormula ℕ`. -/
theorem incomparable_partition_and_intuitionistic_tautologies_nat :
    (∃ φ : IntFormula ℕ, IsPartitionTautology.{u} φ ∧ ¬ IsOpenSetValid.{v} φ ∧
      ¬ IntProvable (∅ : Set (IntFormula ℕ)) φ) ∧
      (∃ ψ : IntFormula ℕ, IsOpenSetValid.{v} ψ ∧
        (∀ (H : Type v) [HeytingAlgebra H], HeytingValid H ψ) ∧
        IntProvable (∅ : Set (IntFormula ℕ)) ψ ∧
        ¬ IsPartitionTautology.{u} ψ) :=
  incomparable_partition_and_intuitionistic_tautologies
    (p := 0) (q := 1) (r := 2) (by decide) (by decide) (by decide)

end FinThreeNonDistributivityAndIncomparability

section DistributivityAcrossBooleanCore

private lemma toSetoid_iff_of_isBlockwiseDiscreteRel {U : Type u}
    {π τ : (Setoid.Partitions U)ᵒᵈ} (hτ : IsBlockwiseDiscreteRel π τ) {B : Set U}
    (hB : B ∈ blocks π) {x y : U} (hx : x ∈ B) (hy : y ∈ B) :
    toSetoid τ x y ↔ (x = y ∨ ¬ IsDiscretizedIn τ B) := by
  have hτ_le : π ≤ τ := (isBlockwiseDiscreteRel_def π τ ▸ hτ).1
  have hτ_cases : IsDiscretizedIn τ B ∨ B ∈ blocks τ := (isBlockwiseDiscreteRel_def π τ ▸ hτ).2 B hB
  refine ⟨fun hxy ↦ ?_, fun h ↦ ?_⟩
  · by_cases hd : IsDiscretizedIn τ B
    · exact Or.inl ((isDiscretizedIn_iff_toSetoid_of_le hτ_le hB).mp hd x hx y hy hxy)
    · exact Or.inr hd
  · rcases h with rfl | hnd
    · exact (toSetoid τ).refl' x
    · exact (toSetoid_r_iff τ x y).mpr ⟨B, hτ_cases.resolve_left hnd, hx, hy⟩

private lemma toSetoid_inf_of_isDiscretizedIn {U : Type u}
    {π φ τ : (Setoid.Partitions U)ᵒᵈ} (hφ : π ≤ φ) (hτ : IsBlockwiseDiscreteRel π τ)
    {B : Set U} (hB : B ∈ blocks π) (hd : IsDiscretizedIn τ B) {x y : U} (hx : x ∈ B)
    (hrel : toSetoid (φ ⊓ τ) x y) : toSetoid φ x y := by
  have hτ_le : π ≤ τ := (isBlockwiseDiscreteRel_def π τ ▸ hτ).1
  rw [toSetoid_inf_eq_eqvGen] at hrel
  change Relation.EqvGen (fun a b ↦ toSetoid φ a b ∨ toSetoid τ a b) x y at hrel
  have hchain : ∀ u v, Relation.EqvGen (fun a b ↦ toSetoid φ a b ∨ toSetoid τ a b) u v →
      (u ∈ B ↔ v ∈ B) ∧ (u ∈ B → toSetoid φ u v) := by
    intro u v huv; induction huv with
    | rel a b hab =>
      have hπab : toSetoid π a b :=
        hab.elim (fun h ↦ le_iff_toSetoid_le.mp hφ h) (fun h ↦ le_iff_toSetoid_le.mp hτ_le h)
      have habB : a ∈ B ↔ b ∈ B :=
        ⟨fun haB ↦ (toSetoid_r_iff_forall π a b).mp hπab B hB haB,
          fun hbB ↦ (toSetoid_r_iff_forall π b a).mp ((toSetoid π).symm' hπab) B hB hbB⟩
      refine ⟨habB, fun haB ↦ ?_⟩
      rcases hab with hφab | hτab
      · exact hφab
      · exact ((isDiscretizedIn_iff_toSetoid_of_le hτ_le hB).mp hd a haB b
          (habB.mp haB) hτab) ▸ (toSetoid φ).refl' a
    | refl a => exact ⟨Iff.rfl, fun _ ↦ (toSetoid φ).refl' a⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun hbB ↦ (toSetoid φ).symm' (ih.2 (ih.1.mpr hbB))⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1, fun haB ↦ (toSetoid φ).trans' (ih₁.2 haB) (ih₂.2 (ih₁.1.mp haB))⟩
  exact (hchain x y hrel).2 hx

/-- **Join-over-Meet Distributivity Across `BooleanCore π`**: every `φ ≥ π` satisfies
`φ ⊔ (a ⊓ b) = (φ ⊔ a) ⊓ (φ ⊔ b)` for all `a, b : BooleanCore π`. -/
theorem sup_inf_booleanCore_distrib {U : Type u} {π φ : (Setoid.Partitions U)ᵒᵈ} (hφ : π ≤ φ)
    (a b : BooleanCore π) :
    φ ⊔ ((a : (Setoid.Partitions U)ᵒᵈ) ⊓ b) =
      (φ ⊔ (a : (Setoid.Partitions U)ᵒᵈ)) ⊓ (φ ⊔ (b : (Setoid.Partitions U)ᵒᵈ)) := by
  apply le_antisymm (le_inf (sup_le_sup_left inf_le_left φ) (sup_le_sup_left inf_le_right φ))
  rw [le_iff_toSetoid_le]; intro x y hxy
  rw [toSetoid_sup, Setoid.inf_iff_and] at hxy; obtain ⟨hφxy, habxy⟩ := hxy
  obtain ⟨B, hB, hxB, hyB⟩ := (toSetoid_r_iff π x y).mp (le_iff_toSetoid_le.mp hφ hφxy)
  have ha := isPiRegular_iff_isBlockwiseDiscreteRel.mp a.2
  have hb := isPiRegular_iff_isBlockwiseDiscreteRel.mp b.2
  have hab := isBlockwiseDiscreteRel_inf ha hb
  rcases (toSetoid_iff_of_isBlockwiseDiscreteRel hab.1 hB hxB hyB).mp habxy with rfl | hnd
  · exact (toSetoid _).refl' x
  · rw [hab.2 B hB, not_and_or] at hnd; rw [toSetoid_inf]
    rcases hnd with hnda | hndb
    · apply Setoid.le_def.mp le_sup_left; rw [toSetoid_sup, Setoid.inf_iff_and]
      exact ⟨hφxy, (toSetoid_iff_of_isBlockwiseDiscreteRel ha hB hxB hyB).mpr (Or.inr hnda)⟩
    · apply Setoid.le_def.mp le_sup_right; rw [toSetoid_sup, Setoid.inf_iff_and]
      exact ⟨hφxy, (toSetoid_iff_of_isBlockwiseDiscreteRel hb hB hxB hyB).mpr (Or.inr hndb)⟩

/-- **Meet-over-Join Distributivity Across `BooleanCore π`**: every `φ ≥ π` satisfies
`φ ⊓ (a ⊔ b) = (φ ⊓ a) ⊔ (φ ⊓ b)` for all `a, b : BooleanCore π`. -/
theorem inf_sup_booleanCore_distrib {U : Type u} {π φ : (Setoid.Partitions U)ᵒᵈ} (hφ : π ≤ φ)
    (a b : BooleanCore π) :
    φ ⊓ ((a : (Setoid.Partitions U)ᵒᵈ) ⊔ b) =
      (φ ⊓ (a : (Setoid.Partitions U)ᵒᵈ)) ⊔ (φ ⊓ (b : (Setoid.Partitions U)ᵒᵈ)) := by
  apply le_antisymm ?_ (sup_le (inf_le_inf_left φ le_sup_left) (inf_le_inf_left φ le_sup_right))
  rw [le_iff_toSetoid_le]; intro x y hxy
  rw [toSetoid_sup, Setoid.inf_iff_and] at hxy; obtain ⟨h₁, h₂⟩ := hxy
  have ha := isPiRegular_iff_isBlockwiseDiscreteRel.mp a.2
  have hb := isPiRegular_iff_isBlockwiseDiscreteRel.mp b.2
  have ha_le : π ≤ a.1 := (isBlockwiseDiscreteRel_def π a.1 ▸ ha).1
  obtain ⟨B, hB, hxB, hyB⟩ :=
    (toSetoid_r_iff π x y).mp (le_iff_toSetoid_le.mp (le_inf hφ ha_le) h₁)
  have hab := isBlockwiseDiscreteRel_sup ha hb
  by_cases hd : IsDiscretizedIn (a.1 ⊔ b.1) B
  · rcases (hab.2 B hB).mp hd with hda | hdb
    · exact le_iff_toSetoid_le.mp inf_le_left
        (toSetoid_inf_of_isDiscretizedIn hφ ha hB hda hxB h₁)
    · exact le_iff_toSetoid_le.mp inf_le_left
        (toSetoid_inf_of_isDiscretizedIn hφ hb hB hdb hxB h₂)
  · exact le_iff_toSetoid_le.mp inf_le_right
      ((toSetoid_iff_of_isBlockwiseDiscreteRel hab.1 hB hxB hyB).mpr (Or.inr hd))

/-- **Join-over-Meet Distributivity of `[π, ⊤]` Across `π`-Negations**: for every `φ ≥ π` and
all partitions `σ, τ`, `φ ⊔ (relNeg π σ ⊓ relNeg π τ) = (φ ⊔ relNeg π σ) ⊓ (φ ⊔ relNeg π τ)`. -/
theorem sup_inf_relNeg_distrib {U : Type u} {π φ : (Setoid.Partitions U)ᵒᵈ} (hφ : π ≤ φ)
    (σ τ : (Setoid.Partitions U)ᵒᵈ) :
    φ ⊔ (relNeg π σ ⊓ relNeg π τ) = (φ ⊔ relNeg π σ) ⊓ (φ ⊔ relNeg π τ) :=
  sup_inf_booleanCore_distrib hφ ⟨relNeg π σ, isPiRegular_relNeg π σ⟩
    ⟨relNeg π τ, isPiRegular_relNeg π τ⟩

/-- **Meet-over-Join Distributivity of `[π, ⊤]` Across `π`-Negations**: for every `φ ≥ π` and
all partitions `σ, τ`, `φ ⊓ (relNeg π σ ⊔ relNeg π τ) = (φ ⊓ relNeg π σ) ⊔ (φ ⊓ relNeg π τ)`. -/
theorem inf_sup_relNeg_distrib {U : Type u} {π φ : (Setoid.Partitions U)ᵒᵈ} (hφ : π ≤ φ)
    (σ τ : (Setoid.Partitions U)ᵒᵈ) :
    φ ⊓ (relNeg π σ ⊔ relNeg π τ) = (φ ⊓ relNeg π σ) ⊔ (φ ⊓ relNeg π τ) :=
  inf_sup_booleanCore_distrib hφ ⟨relNeg π σ, isPiRegular_relNeg π σ⟩
    ⟨relNeg π τ, isPiRegular_relNeg π τ⟩

end DistributivityAcrossBooleanCore

section ModusPonensAndEquivalenceRelationDual

/-- Syntactic modus ponens formula `(σ ∧ (σ ⇒ π)) ⇒ π`. -/
def modusPonensFormula {P : Type*} (p q : P) : IntFormula P :=
  ((IntFormula.var p).and ((IntFormula.var p).imp (IntFormula.var q))).imp (IntFormula.var q)

/-- Definitional unfolding of `modusPonensFormula`. -/
theorem modusPonensFormula_def {P : Type*} (p q : P) :
    modusPonensFormula p q =
      ((IntFormula.var p).and ((IntFormula.var p).imp (IntFormula.var q))).imp
        (IntFormula.var q) := (rfl)

/-- `σ ⊓ partImp σ π ≤ π` for all partitions `σ, π`. -/
theorem inf_partImp_le {U : Type u} (σ π : (Setoid.Partitions U)ᵒᵈ) : σ ⊓ partImp σ π ≤ π := by
  rw [le_iff_dit_subset]
  exact (Set.subset_inter (le_iff_dit_subset.mp inf_le_right)
    (le_iff_dit_subset.mp inf_le_left)).trans
    ((dit_inter_subset_dit_iff_le_partImp (partImp σ π) σ π).mpr le_rfl)

/-- Partition modus ponens identity: `partImp (σ ⊓ partImp σ π) π = ⊤`. -/
@[simp] theorem partImp_inf_partImp_eq_top {U : Type u} (σ π : (Setoid.Partitions U)ᵒᵈ) :
    partImp (σ ⊓ partImp σ π) π = ⊤ := partImp_eq_top_iff.mpr (inf_partImp_le σ π)

/-- `modusPonensFormula p q` (`(σ ∧ (σ ⇒ π)) ⇒ π`) is a partition tautology. -/
theorem isPartitionTautology_modusPonensFormula {P : Type*} (p q : P) :
    IsPartitionTautology.{u} (modusPonensFormula p q) :=
  isPartitionTautology_iff.mpr fun _ _ v ↦ by
    simp only [modusPonensFormula_def, evalPart_imp, evalPart_and, evalPart_var,
      partImp_inf_partImp_eq_top]

/-- Complementary equivalence-relation difference `equivDiff r₂ r₁` (`r₂ - r₁` on `Setoid U`),
dual to partition implication `partImp (ofSetoid r₁) (ofSetoid r₂)`. -/
@[instance_reducible]
def equivDiff {U : Type u} (r₂ r₁ : Setoid U) : Setoid U :=
  toSetoid (partImp (ofSetoid r₁) (ofSetoid r₂))

/-- Definitional unfolding of `equivDiff`. -/
theorem equivDiff_def {U : Type u} (r₂ r₁ : Setoid U) :
    equivDiff r₂ r₁ = toSetoid (partImp (ofSetoid r₁) (ofSetoid r₂)) := (rfl)

/-- Reconstructing a partition from `equivDiff r₂ r₁` recovers
`partImp (ofSetoid r₁) (ofSetoid r₂)`. -/
@[simp] theorem ofSetoid_equivDiff {U : Type u} (r₂ r₁ : Setoid U) :
    ofSetoid (equivDiff r₂ r₁) = partImp (ofSetoid r₁) (ofSetoid r₂) := by
  rw [equivDiff_def, ofSetoid_toSetoid]

/-- `equivDiff r₂ r₁ = ⊥` (`0_eq`) if and only if `r₂ ≤ r₁`. -/
@[simp] theorem equivDiff_eq_bot_iff {U : Type u} {r₂ r₁ : Setoid U} :
    equivDiff r₂ r₁ = ⊥ ↔ r₂ ≤ r₁ := by
  rw [equivDiff_def, ← toSetoid_top, toSetoid_inj, partImp_eq_top_iff, le_iff_toSetoid_le,
    toSetoid_ofSetoid, toSetoid_ofSetoid]

/-- Equivalence-relation negation as "difference from `U × U`" (`⊤ - r`) recovers `toSetoid` of
absolute partition negation `absNeg (ofSetoid r)`. -/
theorem equivDiff_top_left {U : Type u} (r : Setoid U) :
     equivDiff ⊤ r = toSetoid (absNeg (ofSetoid r)) := by
  have htop : ofSetoid (⊤ : Setoid U) = ⊥ :=
    toSetoid_injective (by rw [toSetoid_ofSetoid, toSetoid_bot])
  rw [equivDiff_def, htop, ← absNeg_def]

/-- **Dual Modus Ponens Identity on Equivalence Relations**:
`equivDiff r₂ (r₁ ⊔ equivDiff r₂ r₁) = ⊥` (`π - (σ ∨ (π - σ)) = 0_eq`). -/
theorem equivDiff_sup_equivDiff_eq_bot {U : Type u} (r₂ r₁ : Setoid U) :
    equivDiff r₂ (r₁ ⊔ equivDiff r₂ r₁) = ⊥ := by
  have hsup : ofSetoid (r₁ ⊔ equivDiff r₂ r₁) = ofSetoid r₁ ⊓ ofSetoid (equivDiff r₂ r₁) :=
    toSetoid_injective (by rw [toSetoid_ofSetoid, toSetoid_inf, toSetoid_ofSetoid,
      toSetoid_ofSetoid])
  rw [equivDiff_def, hsup, ofSetoid_equivDiff, partImp_inf_partImp_eq_top, toSetoid_top]

/-- Embeds a bounded-lattice term `t : LatticeTerm (P ⊕ Bool)` (where `Sum.inr false` denotes `⊥`
and `Sum.inr true` denotes `⊤`) into `IntFormula P`. -/
def boundedLatticeTermToFormula {P : Type*} : LatticeTerm (P ⊕ Bool) → IntFormula P
  | .var (Sum.inl p) => .var p
  | .var (Sum.inr false) => .bot
  | .var (Sum.inr true) => .top
  | .sup t₁ t₂ => .or (boundedLatticeTermToFormula t₁) (boundedLatticeTermToFormula t₂)
  | .inf t₁ t₂ => .and (boundedLatticeTermToFormula t₁) (boundedLatticeTermToFormula t₂)

/-- Partition evaluation of `boundedLatticeTermToFormula t` agrees with canonical bounded-lattice
term evaluation `LatticeTerm.evalBounded v t`. -/
@[simp] theorem evalPart_boundedLatticeTermToFormula {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) (t : LatticeTerm (P ⊕ Bool)) :
    evalPart v (boundedLatticeTermToFormula t) = LatticeTerm.evalBounded v t := by
  induction t with
  | var x =>
    rcases x with p | (_ | _) <;> simp [boundedLatticeTermToFormula]
  | sup _ _ ih₁ ih₂ =>
    simp [boundedLatticeTermToFormula, ih₁, ih₂]
  | inf _ _ ih₁ ih₂ =>
    simp [boundedLatticeTermToFormula, ih₁, ih₂]

/-- **Whitman Equational Completeness for Partition Identities (Section 7, lines 777–780)**:
any bi-implication partition tautology `s ⇔ t` built solely from variables, `⊥`, `⊤`, meet `⊓`,
and join `⊔` holds as an identity `s = t` in every bounded lattice `L`. -/
theorem evalBounded_eq_of_isPartitionTautology_biimp {P : Type*}
    {s t : LatticeTerm (P ⊕ Bool)}
    (h : IsPartitionTautology.{u}
      ((boundedLatticeTermToFormula s).biimp (boundedLatticeTermToFormula t)))
    (L : Type v) [Lattice L] [BoundedOrder L] (v : P → L) :
    LatticeTerm.evalBounded v s = LatticeTerm.evalBounded v t :=
  LatticeTerm.evalBounded_eq_of_forall_partitions.{u, v}
    (fun U _ w ↦ by
      have hw := (evalPart_biimp_eq_top_iff w _ _).mp (isPartitionTautology_iff.mp h U w)
      rwa [evalPart_boundedLatticeTermToFormula, evalPart_boundedLatticeTermToFormula] at hw)
    L v

/-- Exact characterization of negation/implication-free partition identities: a bounded-lattice
bi-implication `s ⇔ t` is a partition tautology in `Type u` if and only if `s = t` holds in every
bounded lattice `L : Type u`. -/
theorem isPartitionTautology_biimp_boundedLatticeTermToFormula_iff {P : Type*}
    {s t : LatticeTerm (P ⊕ Bool)} :
    IsPartitionTautology.{u}
      ((boundedLatticeTermToFormula s).biimp (boundedLatticeTermToFormula t)) ↔
      ∀ (L : Type u) [Lattice L] [BoundedOrder L] (v : P → L),
        LatticeTerm.evalBounded v s = LatticeTerm.evalBounded v t :=
  ⟨fun h L _ _ v ↦ evalBounded_eq_of_isPartitionTautology_biimp.{u, u} h L v,
    fun h ↦ isPartitionTautology_iff.mpr fun U _ v ↦ by
      rw [evalPart_biimp_eq_top_iff, evalPart_boundedLatticeTermToFormula,
        evalPart_boundedLatticeTermToFormula]
      exact h (Setoid.Partitions U)ᵒᵈ v⟩

/-- Any partition tautology built solely from variables, `⊥`, `⊤`, meet `⊓`, and join `⊔`
evaluates to `⊤` in every bounded lattice `L`. -/
theorem evalBounded_eq_top_of_isPartitionTautology {P : Type*}
    {t : LatticeTerm (P ⊕ Bool)}
    (h : IsPartitionTautology.{u} (boundedLatticeTermToFormula t))
    (L : Type v) [Lattice L] [BoundedOrder L] (v : P → L) :
    LatticeTerm.evalBounded v t = ⊤ := by
  have hbiimp : IsPartitionTautology.{u}
      ((boundedLatticeTermToFormula t).biimp
        (boundedLatticeTermToFormula (.var (Sum.inr true)))) :=
    isPartitionTautology_iff.mpr fun U _ w ↦ by
      rw [evalPart_biimp_eq_top_iff, isPartitionTautology_iff.mp h U w]
      simp [boundedLatticeTermToFormula]
  simpa using evalBounded_eq_of_isPartitionTautology_biimp.{u, v} hbiimp L v

/-- Exact characterization of negation/implication-free partition tautologies: a bounded-lattice
term `t` yields a partition tautology in `Type u` if and only if `t = ⊤` holds in every bounded
lattice `L : Type u`. -/
theorem isPartitionTautology_boundedLatticeTermToFormula_iff {P : Type*}
    {t : LatticeTerm (P ⊕ Bool)} :
    IsPartitionTautology.{u} (boundedLatticeTermToFormula t) ↔
      ∀ (L : Type u) [Lattice L] [BoundedOrder L] (v : P → L),
        LatticeTerm.evalBounded v t = ⊤ :=
  ⟨fun h L _ _ v ↦ evalBounded_eq_top_of_isPartitionTautology.{u, u} h L v,
    fun h ↦ isPartitionTautology_iff.mpr fun U _ v ↦ by
      rw [evalPart_boundedLatticeTermToFormula]
      exact h (Setoid.Partitions U)ᵒᵈ v⟩

/-- Section 7 worked bounded-lattice identity `1 ∧ π = π` (`⊤ ⊓ π = π`) as a partition
bi-implication tautology via `isPartitionTautology_biimp_boundedLatticeTermToFormula_iff`. -/
theorem isPartitionTautology_top_inf_biimp {P : Type*} (p : P) :
    IsPartitionTautology.{u}
      ((boundedLatticeTermToFormula
        ((LatticeTerm.var (Sum.inr true)).inf (LatticeTerm.var (Sum.inl p)))).biimp
        (boundedLatticeTermToFormula (LatticeTerm.var (Sum.inl p)))) :=
  isPartitionTautology_biimp_boundedLatticeTermToFormula_iff.mpr fun _ _ _ v ↦ by simp

/-- Section 7 worked bounded-lattice identity `0 ∨ π = π` (`⊥ ⊔ π = π`) as a partition
bi-implication tautology via `isPartitionTautology_biimp_boundedLatticeTermToFormula_iff`. -/
theorem isPartitionTautology_bot_sup_biimp {P : Type*} (p : P) :
    IsPartitionTautology.{u}
      ((boundedLatticeTermToFormula
        ((LatticeTerm.var (Sum.inr false)).sup (LatticeTerm.var (Sum.inl p)))).biimp
        (boundedLatticeTermToFormula (LatticeTerm.var (Sum.inl p)))) :=
  isPartitionTautology_biimp_boundedLatticeTermToFormula_iff.mpr fun _ _ _ v ↦ by simp

end ModusPonensAndEquivalenceRelationDual

end Papers.arxiv_2007_05192
