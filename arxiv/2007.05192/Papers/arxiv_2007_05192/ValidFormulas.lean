module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Negation and Implication
   in Partition Logic", arXiv:2007.05192 (v1), https://arxiv.org/abs/2007.05192. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_05192.BooleanCore
public import PaperLib.Logic.Intuitionistic.Intermediate
public import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.FinCases

/-!
# Valid Formulas, Subset Inclusion, and the Single `π`-Negation Transform

Formalizes the first two parts of Section 6 of David Ellerman, *Negation and Implication in
Partition Logic* (`arXiv:2007.05192v1`,
`Negation-implicationInPartitionLogic2.tex`, lines 599–690) under
standard Lean axioms: formula evaluation in partition logic, subset logic, and topological
open-set semantics; Boole's `U = 1` truth-table theorem; the isomorphism `Π(2) ≅ ℘(1) ≅ Bool`
implying that all partition tautologies are subset tautologies (strictly, via `σ ∨ ¬ σ`); and the
single `π`-negation syntactic transform mapping classical subset tautologies into partition
tautologies via `BooleanCore π`.

## Main declarations

- `evalPart`, `evalSubset`, `evalSubset_imp_eq_univ_iff`, `subset_evalSubset_imp_iff`,
  `evalSubset_imp_eq_sUnion`, `IsSubsetTautology`, `isSubsetTautology_iff_punit`,
  `isSubsetTautology_iff_bool`, `IsPartitionTautology`, `IsOpenSetValid`: formula evaluation on
  `(Setoid.Partitions U)ᵒᵈ`, `Set U`, and `TopologicalSpace.Opens X`, plus Boole's `U = 1` theorem.
- `piTwoOrderIsoBool`, `piFinTwoOrderIsoPowersetUnit`, `IsPartitionTautology.isSubsetTautology`,
  `lemFormula`, `isSubsetTautology_lemFormula`, `evalPart_lemFormula_of_ne_bot`,
  `not_isPartitionTautology_lemFormula`: `Π(2) ≅ ℘(1) ≅ Bool` and strict inclusion of partition
  tautologies in subset tautologies via `σ ∨ ¬ σ`.
- `piNegTransform`, `evalPart_piNegTransform_eq_coe_eval_booleanCore`,
  `isPartitionTautology_piNegTransform_iff_isSubsetTautology`,
  `IsSubsetTautology.isPartitionTautology_piNegTransform`, `weakLemFormula`, `weakAbsLemFormula`,
  `isPartitionTautology_weakLemFormula`, `isPartitionTautology_weakAbsLemFormula`: single
  `π`-negation transform via `BooleanCore π` and weak excluded middle.

## Source correspondence

- `Negation-implicationInPartitionLogic2.tex` (`arXiv:2007.05192v1`):
  - Section 3 (lines 235–237) & Section 4.1 (lines 334–346): subset-logic conditional `Sᶜ ∪ T = U`
    and adjunctive characterization `R ∩ S ⊆ T ↔ R ⊆ Sᶜ ∪ T`.
  - Section 6 (lines 599–690): subset tautologies, Boole's `U = 1` theorem, partition tautologies,
    `Π(2) ≅ ℘(1)`, strict inclusion via `σ ∨ ¬ σ`, single `π`-negation transform, and weak law of
    excluded middle.
-/

public section

namespace Papers.arxiv_2007_05192

universe u v

section FormulaEvaluationAndValidity

/-- Evaluates `φ : IntFormula P` in the partition algebra `(Setoid.Partitions U)ᵒᵈ`. -/
def evalPart {P : Type*} {U : Type u} (v : P → (Setoid.Partitions U)ᵒᵈ) :
    IntFormula P → (Setoid.Partitions U)ᵒᵈ
  | .var p => v p
  | .bot => ⊥
  | .and φ ψ => evalPart v φ ⊓ evalPart v ψ
  | .or φ ψ => evalPart v φ ⊔ evalPart v ψ
  | .imp φ ψ => partImp (evalPart v φ) (evalPart v ψ)

/-- Partition evaluation on an atomic variable returns `v p`. -/
@[simp, grind =] theorem evalPart_var {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) (p : P) : evalPart v (.var p) = v p := (rfl)

/-- Partition evaluation maps falsum `.bot` to the indiscrete partition `⊥`. -/
@[simp, grind =] theorem evalPart_bot {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) : evalPart v (.bot : IntFormula P) = ⊥ := (rfl)

/-- Partition evaluation maps `.and` to partition meet `⊓`. -/
@[simp, grind =] theorem evalPart_and {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) (φ ψ : IntFormula P) :
    evalPart v (φ.and ψ) = evalPart v φ ⊓ evalPart v ψ := (rfl)

/-- Partition evaluation maps `.or` to partition join `⊔`. -/
@[simp, grind =] theorem evalPart_or {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) (φ ψ : IntFormula P) :
    evalPart v (φ.or ψ) = evalPart v φ ⊔ evalPart v ψ := (rfl)

/-- Partition evaluation maps `.imp` to blockwise partition implication `partImp`. -/
@[simp, grind =] theorem evalPart_imp {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) (φ ψ : IntFormula P) :
    evalPart v (φ.imp ψ) = partImp (evalPart v φ) (evalPart v ψ) := (rfl)

/-- Derived syntactic verum `IntFormula.top` evaluates to the discrete partition `⊤`. -/
@[simp, grind =] theorem evalPart_top {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) : evalPart v (.top : IntFormula P) = ⊤ := by
  rw [IntFormula.top_def, evalPart_imp, evalPart_bot, bot_partImp]

/-- Derived syntactic negation `φ.neg` evaluates to absolute partition negation `absNeg`. -/
@[simp, grind =] theorem evalPart_neg {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) (φ : IntFormula P) :
    evalPart v φ.neg = absNeg (evalPart v φ) := by
  rw [IntFormula.neg_def, evalPart_imp, evalPart_bot, ← absNeg_def]

/-- Partition evaluation of bi-implication `φ.biimp ψ`. -/
theorem evalPart_biimp {P : Type*} {U : Type u} (v : P → (Setoid.Partitions U)ᵒᵈ)
    (φ ψ : IntFormula P) :
    evalPart v (φ.biimp ψ) =
      partImp (evalPart v φ) (evalPart v ψ) ⊓ partImp (evalPart v ψ) (evalPart v φ) := by
  rw [IntFormula.biimp_def, evalPart_and, evalPart_imp, evalPart_imp]

/-- `evalPart v (φ.biimp ψ) = ⊤` if and only if `evalPart v φ = evalPart v ψ`. -/
@[simp, grind =] theorem evalPart_biimp_eq_top_iff {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) (φ ψ : IntFormula P) :
    evalPart v (φ.biimp ψ) = ⊤ ↔ evalPart v φ = evalPart v ψ := by
  rw [evalPart_biimp, inf_eq_top_iff, partImp_eq_top_iff, partImp_eq_top_iff, le_antisymm_iff]

/-- Partition evaluation commutes with variable renaming `IntFormula.map`. -/
@[simp, grind =] theorem evalPart_map {P Q : Type*} {U : Type u} (f : P → Q)
    (w : Q → (Setoid.Partitions U)ᵒᵈ) (φ : IntFormula P) :
    evalPart w (φ.map f) = evalPart (w ∘ f) φ := by induction φ <;> simp [*]

/-- Partition evaluation commutes with simultaneous substitution `IntFormula.bind`. -/
@[simp, grind =] theorem evalPart_bind {P Q : Type*} {U : Type u} (σ : P → IntFormula Q)
    (w : Q → (Setoid.Partitions U)ᵒᵈ) (φ : IntFormula P) :
    evalPart w (φ.bind σ) = evalPart (fun p ↦ evalPart w (σ p)) φ := by induction φ <;> simp [*]

/-- Partition evaluation depends only on variables occurring in `φ.varSet`. -/
theorem evalPart_congr {P : Type*} {U : Type u} {v₁ v₂ : P → (Setoid.Partitions U)ᵒᵈ}
    {φ : IntFormula P} (h : ∀ p ∈ φ.varSet, v₁ p = v₂ p) : evalPart v₁ φ = evalPart v₂ φ := by
  induction φ with
  | var p => exact h p (Set.mem_singleton p)
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp)]

/-- Evaluates `φ : IntFormula P` in the powerset Boolean algebra `Set U` of subsets of `U`. -/
def evalSubset {P : Type*} {U : Type u} (v : P → Set U) (φ : IntFormula P) : Set U := φ.eval v

/-- Definitional unfolding of `evalSubset` as `IntFormula.eval` in `Set U`. -/
theorem evalSubset_def {P : Type*} {U : Type u} (v : P → Set U) (φ : IntFormula P) :
    evalSubset v φ = φ.eval v := (rfl)

/-- Subset evaluation on an atomic variable returns `v p`. -/
@[simp, grind =] theorem evalSubset_var {P : Type*} {U : Type u} (v : P → Set U) (p : P) :
    evalSubset v (.var p) = v p := (rfl)

/-- Subset evaluation maps `.bot` to `∅`. -/
@[simp, grind =] theorem evalSubset_bot {P : Type*} {U : Type u} (v : P → Set U) :
    evalSubset v (.bot : IntFormula P) = ∅ := (rfl)

/-- Subset evaluation maps `.top` to `Set.univ`. -/
@[simp, grind =] theorem evalSubset_top {P : Type*} {U : Type u} (v : P → Set U) :
    evalSubset v (.top : IntFormula P) = Set.univ := by
  rw [evalSubset_def, IntFormula.eval_top, Set.top_eq_univ]

/-- Subset evaluation maps `.and` to intersection `∩`. -/
@[simp, grind =] theorem evalSubset_and {P : Type*} {U : Type u} (v : P → Set U)
    (φ ψ : IntFormula P) : evalSubset v (φ.and ψ) = evalSubset v φ ∩ evalSubset v ψ := (rfl)

/-- Subset evaluation maps `.or` to union `∪`. -/
@[simp, grind =] theorem evalSubset_or {P : Type*} {U : Type u} (v : P → Set U)
    (φ ψ : IntFormula P) : evalSubset v (φ.or ψ) = evalSubset v φ ∪ evalSubset v ψ := (rfl)

/-- Subset evaluation maps `.imp` to Boolean subset implication `Sᶜ ∪ T`. -/
@[simp, grind =] theorem evalSubset_imp {P : Type*} {U : Type u} (v : P → Set U)
    (φ ψ : IntFormula P) : evalSubset v (φ.imp ψ) = (evalSubset v φ)ᶜ ∪ evalSubset v ψ := by
  rw [evalSubset_def, evalSubset_def, evalSubset_def, IntFormula.eval_imp, himp_eq, Set.union_comm]

/-- Subset evaluation maps `.neg` to set complement `Sᶜ`. -/
@[simp, grind =] theorem evalSubset_neg {P : Type*} {U : Type u} (v : P → Set U)
    (φ : IntFormula P) : evalSubset v φ.neg = (evalSubset v φ)ᶜ := by
  rw [evalSubset_def, evalSubset_def, IntFormula.eval_neg]

/-- In Boolean subset logic, `evalSubset v (φ.imp ψ) = Set.univ` holds if and only if
`evalSubset v φ ⊆ evalSubset v ψ` (`Sᶜ ∪ T = U ↔ S ⊆ T`). -/
theorem evalSubset_imp_eq_univ_iff {P : Type*} {U : Type u} (v : P → Set U)
    (φ ψ : IntFormula P) :
    evalSubset v (φ.imp ψ) = Set.univ ↔ evalSubset v φ ⊆ evalSubset v ψ := by
  rw [evalSubset_def, evalSubset_def, evalSubset_def, IntFormula.eval_imp, ← Set.top_eq_univ,
    himp_eq_top_iff]

/-- Adjunctive characterization of subset-logic implication: `R ⊆ evalSubset v (φ.imp ψ)` holds if
and only if `R ∩ evalSubset v φ ⊆ evalSubset v ψ`. -/
theorem subset_evalSubset_imp_iff {P : Type*} {U : Type u} (v : P → Set U)
    (φ ψ : IntFormula P) (R : Set U) :
    R ⊆ evalSubset v (φ.imp ψ) ↔ R ∩ evalSubset v φ ⊆ evalSubset v ψ := by
  rw [evalSubset_def, evalSubset_def, evalSubset_def, IntFormula.eval_imp]
  exact le_himp_iff

/-- Union characterization of subset-logic implication:
`evalSubset v (φ.imp ψ) = ⋃₀ {R | R ∩ evalSubset v φ ⊆ evalSubset v ψ}`. -/
theorem evalSubset_imp_eq_sUnion {P : Type*} {U : Type u} (v : P → Set U)
    (φ ψ : IntFormula P) :
    evalSubset v (φ.imp ψ) = ⋃₀ {R : Set U | R ∩ evalSubset v φ ⊆ evalSubset v ψ} := by
  ext x
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq, ← subset_evalSubset_imp_iff]
  exact ⟨fun hx ↦ ⟨evalSubset v (φ.imp ψ), Set.Subset.rfl, hx⟩, fun ⟨_, hR, hx⟩ ↦ hR hx⟩

private lemma mem_eval_set_iff_eval_bool {P : Type*} {U : Type u} (v : P → Set U)
    (φ : IntFormula P) (x : U) :
    x ∈ φ.eval v ↔
      φ.eval (fun p ↦ @decide (x ∈ v p) (Classical.propDecidable _)) = true := by
  induction φ with
  | var p => exact (@decide_eq_true_iff (x ∈ v p) (Classical.propDecidable _)).symm
  | bot => simp
  | and ψ χ ih₁ ih₂ =>
    rw [IntFormula.eval_and, IntFormula.eval_and, Set.mem_inter_iff, ih₁, ih₂]
    cases ψ.eval fun p ↦ @decide (x ∈ v p) (Classical.propDecidable _) <;>
      cases χ.eval fun p ↦ @decide (x ∈ v p) (Classical.propDecidable _) <;> decide
  | or ψ χ ih₁ ih₂ =>
    rw [IntFormula.eval_or, IntFormula.eval_or, Set.mem_union, ih₁, ih₂]
    cases ψ.eval fun p ↦ @decide (x ∈ v p) (Classical.propDecidable _) <;>
      cases χ.eval fun p ↦ @decide (x ∈ v p) (Classical.propDecidable _) <;> decide
  | imp ψ χ ih₁ ih₂ =>
    rw [IntFormula.eval_imp, IntFormula.eval_imp, himp_eq, Set.mem_union, Set.mem_compl_iff,
      ih₁, ih₂]
    cases ψ.eval fun p ↦ @decide (x ∈ v p) (Classical.propDecidable _) <;>
      cases χ.eval fun p ↦ @decide (x ∈ v p) (Classical.propDecidable _) <;> decide

/-- A formula `φ : IntFormula P` is a *subset tautology* at universe `u` when `φ.eval v = Set.univ`
for every nonempty `U : Type u` (`|U| ≥ 1`) and subset valuation `v : P → Set U`. -/
def IsSubsetTautology {P : Type*} (φ : IntFormula P) : Prop :=
  ∀ (U : Type u) [Nonempty U] (v : P → Set U), φ.eval v = Set.univ

/-- Definitional unfolding of `IsSubsetTautology`. -/
theorem isSubsetTautology_def {P : Type*} (φ : IntFormula P) :
    IsSubsetTautology.{u} φ =
      ∀ (U : Type u) [Nonempty U] (v : P → Set U), φ.eval v = Set.univ := (rfl)

/-- Characterization of `IsSubsetTautology`. -/
@[simp, grind =] theorem isSubsetTautology_iff {P : Type*} {φ : IntFormula P} :
    IsSubsetTautology.{u} φ ↔
      ∀ (U : Type u) [Nonempty U] (v : P → Set U), φ.eval v = Set.univ := Iff.rfl

/-- Reformulation of `IsSubsetTautology` in terms of `evalSubset`. -/
theorem isSubsetTautology_iff_evalSubset {P : Type*} {φ : IntFormula P} :
    IsSubsetTautology.{u} φ ↔
      ∀ (U : Type u) [Nonempty U] (v : P → Set U), evalSubset v φ = Set.univ := Iff.rfl

/-- Over any fixed nonempty `U`, subset validity on `Set U` coincides with `Bool` validity. -/
theorem forall_eval_set_eq_univ_iff_bool {P : Type*} (U : Type u) [Nonempty U]
    (φ : IntFormula P) :
    (∀ v : P → Set U, φ.eval v = Set.univ) ↔ ∀ b : P → Bool, φ.eval b = true := by
  refine ⟨fun h b ↦ ?_, fun hb v ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩
  · obtain ⟨u₀⟩ := ‹Nonempty U›
    let v : P → Set U := fun p ↦ if b p = true then Set.univ else ∅
    have hu₀ : u₀ ∈ φ.eval v := by rw [h v]; exact Set.mem_univ u₀
    rw [mem_eval_set_iff_eval_bool] at hu₀
    have hcongr : (fun p ↦ @decide (u₀ ∈ v p) (Classical.propDecidable _)) = b := by
      funext p; cases hbp : b p <;> simp [v, hbp]
    rwa [hcongr] at hu₀
  · rw [mem_eval_set_iff_eval_bool]; exact hb _

/-- **Boole's Truth-Table Theorem (`Bool` form)**: `φ` is a subset tautology across all nonempty
universes `U : Type u` iff `φ` is a two-valued truth-table tautology in `Bool`. -/
theorem isSubsetTautology_iff_bool {P : Type*} {φ : IntFormula P} :
    IsSubsetTautology.{u} φ ↔ ∀ b : P → Bool, φ.eval b = true :=
  ⟨fun h ↦ (forall_eval_set_eq_univ_iff_bool PUnit.{u + 1} φ).mp (h PUnit.{u + 1}),
    fun hb U _ v ↦ (forall_eval_set_eq_univ_iff_bool U φ).mpr hb v⟩

/-- **Boole's Theorem of Subset Logic (`U = 1` form)**: `φ` is a subset tautology across all
nonempty universes `U : Type u` iff `φ` evaluates to `Set.univ` on `PUnit.{u + 1}`. -/
theorem isSubsetTautology_iff_punit {P : Type*} {φ : IntFormula P} :
    IsSubsetTautology.{u} φ ↔ ∀ v : P → Set PUnit.{u + 1}, φ.eval v = Set.univ := by
  rw [isSubsetTautology_iff_bool, forall_eval_set_eq_univ_iff_bool PUnit.{u + 1}]

/-- Every subset tautology is algebraically valid in every `BooleanAlgebra`. -/
theorem IsSubsetTautology.heytingValid_booleanAlgebra {P : Type*} {φ : IntFormula P}
    (h : IsSubsetTautology.{u} φ) (B : Type v) [BooleanAlgebra B] : HeytingValid B φ := by
  have hb := isSubsetTautology_iff_bool.mp h
  intro v; by_contra hne
  obtain ⟨f, hf⟩ := BooleanAlgebra.exists_hom_bool_eq_false hne
  have heval : f (φ.eval v) = true := by rw [HeytingHomClass.map_intFormula_eval]; exact hb (f ∘ v)
  exact Bool.false_ne_true (hf.symm.trans heval)

/-- A formula `φ : IntFormula P` is a *partition tautology* at universe `u` when `evalPart v φ = ⊤`
for every `U : Type u` with `|U| ≥ 2` (`[Nontrivial U]`) and `v : P → (Setoid.Partitions U)ᵒᵈ`. -/
def IsPartitionTautology {P : Type*} (φ : IntFormula P) : Prop :=
  ∀ (U : Type u) [Nontrivial U] (v : P → (Setoid.Partitions U)ᵒᵈ), evalPart v φ = ⊤

/-- Definitional unfolding of `IsPartitionTautology`. -/
theorem isPartitionTautology_def {P : Type*} (φ : IntFormula P) :
    IsPartitionTautology.{u} φ =
      ∀ (U : Type u) [Nontrivial U] (v : P → (Setoid.Partitions U)ᵒᵈ), evalPart v φ = ⊤ := (rfl)

/-- Characterization of `IsPartitionTautology`. -/
@[simp, grind =] theorem isPartitionTautology_iff {P : Type*} {φ : IntFormula P} :
    IsPartitionTautology.{u} φ ↔
      ∀ (U : Type u) [Nontrivial U] (v : P → (Setoid.Partitions U)ᵒᵈ), evalPart v φ = ⊤ := Iff.rfl

/-- A formula `φ : IntFormula P` is *open-set valid* at universe `u` when `φ.eval v = ⊤` for every
topological space `X : Type u` and open-subset valuation `v : P → TopologicalSpace.Opens X`. -/
def IsOpenSetValid {P : Type*} (φ : IntFormula P) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (v : P → TopologicalSpace.Opens X), φ.eval v = ⊤

/-- Definitional unfolding of `IsOpenSetValid`. -/
theorem isOpenSetValid_def {P : Type*} (φ : IntFormula P) :
    IsOpenSetValid.{u} φ =
      ∀ (X : Type u) [TopologicalSpace X] (v : P → TopologicalSpace.Opens X), φ.eval v = ⊤ := (rfl)

/-- Characterization of `IsOpenSetValid`. -/
@[simp, grind =] theorem isOpenSetValid_iff {P : Type*} {φ : IntFormula P} :
    IsOpenSetValid.{u} φ ↔
      ∀ (X : Type u) [TopologicalSpace X] (v : P → TopologicalSpace.Opens X), φ.eval v = ⊤ :=
  Iff.rfl

/-- Every formula valid across all Heyting algebras in `Type u` is open-set valid in `Type u`. -/
theorem isOpenSetValid_of_heytingValid {P : Type*} {φ : IntFormula P}
    (h : ∀ (H : Type u) [HeytingAlgebra H], HeytingValid H φ) : IsOpenSetValid.{u} φ :=
  fun X _ v ↦ h (TopologicalSpace.Opens X) v

/-- Every intuitionistically provable formula is open-set valid in every universe. -/
theorem isOpenSetValid_of_intProvable {P : Type*} {φ : IntFormula P}
    (h : IntProvable (∅ : Set (IntFormula P)) φ) : IsOpenSetValid.{u} φ :=
  fun _ _ v ↦ HeytingValid.of_intProvable h v

/-- Order isomorphism `(Setoid.Partitions V)ᵒᵈ ≃o (Setoid.Partitions U)ᵒᵈ` induced by `e : U ≃ V`.
-/
def mapEquivPartitions {U : Type u} {V : Type v} (e : U ≃ V) :
    (Setoid.Partitions V)ᵒᵈ ≃o (Setoid.Partitions U)ᵒᵈ where
  toFun π := ofSetoid ((toSetoid π).comap e)
  invFun σ := ofSetoid ((toSetoid σ).comap e.symm)
  left_inv π := by
    apply toSetoid_injective; ext u v; rw [toSetoid_ofSetoid]
    change toSetoid (ofSetoid ((toSetoid π).comap e)) (e.symm u) (e.symm v) ↔ _
    rw [toSetoid_ofSetoid]; change toSetoid π (e (e.symm u)) (e (e.symm v)) ↔ _; simp
  right_inv σ := by
    apply toSetoid_injective; ext x y; rw [toSetoid_ofSetoid]
    change toSetoid (ofSetoid ((toSetoid σ).comap e.symm)) (e x) (e y) ↔ _
    rw [toSetoid_ofSetoid]; change toSetoid σ (e.symm (e x)) (e.symm (e y)) ↔ _; simp
  map_rel_iff' {π₁ π₂} := by
    rw [le_iff_toSetoid_le, le_iff_toSetoid_le]
    change toSetoid (ofSetoid ((toSetoid π₂).comap e)) ≤
      toSetoid (ofSetoid ((toSetoid π₁).comap e)) ↔ toSetoid π₂ ≤ toSetoid π₁
    rw [toSetoid_ofSetoid, toSetoid_ofSetoid]
    refine ⟨fun h u v huv ↦ ?_, fun h _ _ hxy ↦ h hxy⟩
    have h' : ((toSetoid π₂).comap e) (e.symm u) (e.symm v) := by
      change toSetoid π₂ (e (e.symm u)) (e (e.symm v)); simpa using huv
    have h'' := h h'
    change toSetoid π₁ (e (e.symm u)) (e (e.symm v)) at h''; simpa using h''

private lemma toSetoid_mapEquivPartitions_iff {U : Type u} {V : Type v} (e : U ≃ V)
    (τ : (Setoid.Partitions V)ᵒᵈ) (a b : U) :
    toSetoid (mapEquivPartitions e τ) a b ↔ toSetoid τ (e a) (e b) := by
  change toSetoid (ofSetoid ((toSetoid τ).comap e)) a b ↔ _; rw [toSetoid_ofSetoid]; rfl

/-- `mapEquivPartitions e` preserves `partImp`. -/
theorem mapEquivPartitions_partImp {U : Type u} {V : Type v} (e : U ≃ V)
    (σ π : (Setoid.Partitions V)ᵒᵈ) :
    mapEquivPartitions e (partImp σ π) =
      partImp (mapEquivPartitions e σ) (mapEquivPartitions e π) := by
  apply toSetoid_injective; ext x y
  rw [toSetoid_mapEquivPartitions_iff, toSetoid_partImp_iff, toSetoid_partImp_iff,
    toSetoid_mapEquivPartitions_iff, e.injective.eq_iff]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨fun ⟨w, hw₁, hw₂⟩ ↦ ?_, fun ⟨z, hz₁, hz₂⟩ ↦ ?_⟩)
  · refine ⟨e.symm w, ?_, ?_⟩ <;> rw [toSetoid_mapEquivPartitions_iff, e.apply_symm_apply]
    exacts [hw₁, hw₂]
  · rw [toSetoid_mapEquivPartitions_iff] at hz₁ hz₂; exact ⟨e z, hz₁, hz₂⟩

/-- `mapEquivPartitions e` commutes with `evalPart`. -/
theorem mapEquivPartitions_evalPart {P : Type*} {U : Type u} {V : Type v} (e : U ≃ V)
    (v : P → (Setoid.Partitions V)ᵒᵈ) (φ : IntFormula P) :
    mapEquivPartitions e (evalPart v φ) = evalPart (mapEquivPartitions e ∘ v) φ := by
  induction φ with
  | var _ => rfl
  | bot => exact map_bot (mapEquivPartitions e)
  | and _ _ ih₁ ih₂ => rw [evalPart_and, map_inf, ih₁, ih₂, evalPart_and]
  | or _ _ ih₁ ih₂ => rw [evalPart_or, map_sup, ih₁, ih₂, evalPart_or]
  | imp _ _ ih₁ ih₂ => rw [evalPart_imp, mapEquivPartitions_partImp, ih₁, ih₂, evalPart_imp]

end FormulaEvaluationAndValidity

section PartitionAlgebraOnTwoAndSubsetInclusion

private lemma bot_ne_top_of_two_elem {U : Type u} {u₀ u₁ : U} (hne : u₀ ≠ u₁) :
    (⊥ : (Setoid.Partitions U)ᵒᵈ) ≠ ⊤ := fun hEq ↦
  hne ((toSetoid_top_r u₀ u₁).mp (hEq ▸ (toSetoid_bot_r u₀ u₁).mpr trivial))

/-- On any two-element universe `{u₀, u₁}`, every partition is either `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top_of_two_elem {U : Type u} {u₀ u₁ : U}
    (hc : ∀ x : U, x = u₀ ∨ x = u₁) (π : (Setoid.Partitions U)ᵒᵈ) : π = ⊥ ∨ π = ⊤ := by
  by_cases hrel : toSetoid π u₀ u₁
  · left; apply toSetoid_injective; ext x y; rw [toSetoid_bot_r, iff_true]
    rcases hc x with rfl | rfl <;> rcases hc y with rfl | rfl
    exacts [(toSetoid π).refl' _, hrel, (toSetoid π).symm' hrel, (toSetoid π).refl' _]
  · right; apply toSetoid_injective; ext x y; rw [toSetoid_top_r]
    rcases hc x with rfl | rfl <;> rcases hc y with rfl | rfl
    · exact iff_of_true ((toSetoid π).refl' _) rfl
    · exact ⟨fun h ↦ False.elim (hrel h), fun h ↦ h ▸ (toSetoid π).refl' _⟩
    · exact ⟨fun h ↦ False.elim (hrel ((toSetoid π).symm' h)), fun h ↦ h ▸ (toSetoid π).refl' _⟩
    · exact iff_of_true ((toSetoid π).refl' _) rfl

/-- Blocks of the discrete partition `⊤` on `Fin 2` are `{{0}, {1}}`. -/
theorem blocks_top_fin2 :
    blocks (⊤ : (Setoid.Partitions (Fin 2))ᵒᵈ) = {({0} : Set (Fin 2)), ({1} : Set (Fin 2))} := by
  ext B; rw [mem_blocks_top_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ by fin_cases u <;> simp [hu], ?_⟩
  rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- Blocks of the indiscrete partition `⊥` on `Fin 2` are `{{0, 1}}`. -/
theorem blocks_bot_fin2 :
    blocks (⊥ : (Setoid.Partitions (Fin 2))ᵒᵈ) = {({0, 1} : Set (Fin 2))} := by
  rw [blocks_bot_of_nonempty]; congr 1; ext x; fin_cases x <;> simp

/-- Order isomorphism `(Setoid.Partitions U)ᵒᵈ ≃o Bool` for any two-element universe `{u₀, u₁}`
(`u₀ ≠ u₁`), sending `⊥ ↦ false` and `⊤ ↦ true`. -/
noncomputable def piTwoOrderIsoBool {U : Type u} (u₀ u₁ : U) (hne : u₀ ≠ u₁)
    (hc : ∀ x : U, x = u₀ ∨ x = u₁) : (Setoid.Partitions U)ᵒᵈ ≃o Bool where
  toFun π := @decide ((u₀, u₁) ∈ dit π) (Classical.propDecidable _)
  invFun b := if b then ⊤ else ⊥
  left_inv π := by
    rcases eq_bot_or_eq_top_of_two_elem hc π with rfl | rfl <;> simp [dit_top, hne]
  right_inv b := by cases b <;> simp [dit_top, hne]
  map_rel_iff' {σ π} := by
    rcases eq_bot_or_eq_top_of_two_elem hc σ with rfl | rfl <;>
      rcases eq_bot_or_eq_top_of_two_elem hc π with rfl | rfl
    · simp
    · simp [dit_top, hne]
    · simp [dit_top, hne, (bot_ne_top_of_two_elem hne).symm]
    · simp [dit_top, hne]

/-- `piTwoOrderIsoBool` maps `partImp` to Boolean Heyting implication `⇨` (`!a || b`). -/
theorem piTwoOrderIsoBool_partImp {U : Type u} (u₀ u₁ : U) (hne : u₀ ≠ u₁)
    (hc : ∀ x : U, x = u₀ ∨ x = u₁) (σ π : (Setoid.Partitions U)ᵒᵈ) :
    piTwoOrderIsoBool u₀ u₁ hne hc (partImp σ π) =
      (piTwoOrderIsoBool u₀ u₁ hne hc σ ⇨ piTwoOrderIsoBool u₀ u₁ hne hc π) := by
  rcases eq_bot_or_eq_top_of_two_elem hc σ with rfl | rfl <;>
    rcases eq_bot_or_eq_top_of_two_elem hc π with rfl | rfl
  · rw [bot_partImp, map_top, map_bot]; rfl
  · rw [bot_partImp, map_top, map_bot]; rfl
  · rw [top_partImp, map_top, map_bot]; rfl
  · rw [partImp_self, map_top]; rfl

/-- `piTwoOrderIsoBool` intertwines `evalPart` with `IntFormula.eval` on `Bool`. -/
theorem piTwoOrderIsoBool_evalPart {P : Type*} {U : Type u} (u₀ u₁ : U) (hne : u₀ ≠ u₁)
    (hc : ∀ x : U, x = u₀ ∨ x = u₁) (v : P → (Setoid.Partitions U)ᵒᵈ) (φ : IntFormula P) :
    piTwoOrderIsoBool u₀ u₁ hne hc (evalPart v φ) =
      φ.eval (piTwoOrderIsoBool u₀ u₁ hne hc ∘ v) := by
  induction φ with
  | var _ => rfl
  | bot => exact map_bot (piTwoOrderIsoBool u₀ u₁ hne hc)
  | and _ _ ih₁ ih₂ => rw [evalPart_and, map_inf, ih₁, ih₂, IntFormula.eval_and]
  | or _ _ ih₁ ih₂ => rw [evalPart_or, map_sup, ih₁, ih₂, IntFormula.eval_or]
  | imp _ _ ih₁ ih₂ => rw [evalPart_imp, piTwoOrderIsoBool_partImp, ih₁, ih₂, IntFormula.eval_imp]

/-- Order isomorphism `Set Unit ≃o Bool` between the powerset `℘(1)` and `Bool`. -/
noncomputable def powersetUnitOrderIsoBool : Set Unit ≃o Bool where
  toFun S := @decide (() ∈ S) (Classical.propDecidable _)
  invFun b := if b then Set.univ else ∅
  left_inv S := by ext ⟨⟩; by_cases h : () ∈ S <;> simp [h]
  right_inv b := by cases b <;> simp
  map_rel_iff' {S T} := by
    change (@decide (() ∈ S) (Classical.propDecidable _) ≤
      @decide (() ∈ T) (Classical.propDecidable _)) ↔ ∀ u : Unit, u ∈ S → u ∈ T
    rw [Unique.forall_iff]
    by_cases hS : () ∈ S <;> by_cases hT : () ∈ T <;> simp [hS, hT]

/-- **Isomorphism `Π(2) ≅ ℘(1)`**: order isomorphism between `(Setoid.Partitions (Fin 2))ᵒᵈ` and
the powerset Boolean algebra `Set Unit` on the one-element set `1`. -/
noncomputable def piFinTwoOrderIsoPowersetUnit : (Setoid.Partitions (Fin 2))ᵒᵈ ≃o Set Unit :=
  (piTwoOrderIsoBool (0 : Fin 2) 1 (by decide)
    (fun x ↦ by fin_cases x <;> simp)).trans powersetUnitOrderIsoBool.symm

/-- `piFinTwoOrderIsoPowersetUnit` maps `⊥` to `∅`. -/
theorem piFinTwoOrderIsoPowersetUnit_bot :
    piFinTwoOrderIsoPowersetUnit ⊥ = ∅ := map_bot piFinTwoOrderIsoPowersetUnit

/-- `piFinTwoOrderIsoPowersetUnit` maps `⊤` to `Set.univ`. -/
theorem piFinTwoOrderIsoPowersetUnit_top :
    piFinTwoOrderIsoPowersetUnit ⊤ = Set.univ := map_top piFinTwoOrderIsoPowersetUnit

/-- `piFinTwoOrderIsoPowersetUnit` maps partition join `⊔` to set union `∪`. -/
theorem piFinTwoOrderIsoPowersetUnit_sup (σ π : (Setoid.Partitions (Fin 2))ᵒᵈ) :
    piFinTwoOrderIsoPowersetUnit (σ ⊔ π) =
      piFinTwoOrderIsoPowersetUnit σ ∪ piFinTwoOrderIsoPowersetUnit π :=
  map_sup piFinTwoOrderIsoPowersetUnit σ π

/-- `piFinTwoOrderIsoPowersetUnit` maps partition meet `⊓` to set intersection `∩`. -/
theorem piFinTwoOrderIsoPowersetUnit_inf (σ π : (Setoid.Partitions (Fin 2))ᵒᵈ) :
    piFinTwoOrderIsoPowersetUnit (σ ⊓ π) =
      piFinTwoOrderIsoPowersetUnit σ ∩ piFinTwoOrderIsoPowersetUnit π :=
  map_inf piFinTwoOrderIsoPowersetUnit σ π

/-- `piFinTwoOrderIsoPowersetUnit` maps `partImp σ π` to subset implication `Sᶜ ∪ T`. -/
theorem piFinTwoOrderIsoPowersetUnit_partImp (σ π : (Setoid.Partitions (Fin 2))ᵒᵈ) :
    piFinTwoOrderIsoPowersetUnit (partImp σ π) =
      (piFinTwoOrderIsoPowersetUnit σ)ᶜ ∪ piFinTwoOrderIsoPowersetUnit π := by
  have hmap : piFinTwoOrderIsoPowersetUnit (partImp σ π) =
      (piFinTwoOrderIsoPowersetUnit σ ⇨ piFinTwoOrderIsoPowersetUnit π) := by
    rw [piFinTwoOrderIsoPowersetUnit, OrderIso.trans_apply, piTwoOrderIsoBool_partImp]
    exact HeytingHomClass.map_himp (powersetUnitOrderIsoBool.symm : HeytingHom Bool (Set Unit)) _ _
  rw [hmap, himp_eq, Set.union_comm]

/-- `piFinTwoOrderIsoPowersetUnit` intertwines `evalPart` with `IntFormula.eval` in `Set Unit`. -/
theorem piFinTwoOrderIsoPowersetUnit_evalPart {P : Type*}
    (v : P → (Setoid.Partitions (Fin 2))ᵒᵈ) (φ : IntFormula P) :
    piFinTwoOrderIsoPowersetUnit (evalPart v φ) =
      φ.eval (piFinTwoOrderIsoPowersetUnit ∘ v) := by
  rw [piFinTwoOrderIsoPowersetUnit, OrderIso.trans_apply, piTwoOrderIsoBool_evalPart]
  exact HeytingHomClass.map_intFormula_eval
    (powersetUnitOrderIsoBool.symm : HeytingHom Bool (Set Unit)) _ φ

/-- **All partition tautologies are subset tautologies**: if `φ` is valid on all partition
algebras `Π(U)` (`|U| ≥ 2`) in `Type u`, then `φ` is a subset tautology in `Type v`. -/
theorem IsPartitionTautology.isSubsetTautology {P : Type*} {φ : IntFormula P}
    (h : IsPartitionTautology.{u} φ) : IsSubsetTautology.{v} φ := by
  rw [isSubsetTautology_iff_bool]; intro b
  let U := ULift.{u} (Fin 2)
  have hne : (ULift.up (0 : Fin 2) : U) ≠ ULift.up 1 := mt ULift.up.inj (by decide)
  have hc : ∀ x : U, x = ULift.up 0 ∨ x = ULift.up 1 := fun ⟨x⟩ ↦ by fin_cases x <;> simp
  have hnt : Nontrivial U := ⟨⟨ULift.up 0, ULift.up 1, hne⟩⟩
  let e := piTwoOrderIsoBool (ULift.up (0 : Fin 2)) (ULift.up 1) hne hc
  have htop : evalPart (e.symm ∘ b) φ = ⊤ := h U (e.symm ∘ b)
  have heval := piTwoOrderIsoBool_evalPart (ULift.up (0 : Fin 2)) (ULift.up 1) hne hc (e.symm ∘ b) φ
  change e (evalPart (e.symm ∘ b) φ) = φ.eval (e ∘ e.symm ∘ b) at heval
  have hcomp : (e ∘ e.symm ∘ b) = b := funext fun p ↦ e.right_inv (b p)
  rw [htop, map_top, hcomp] at heval; exact heval.symm

/-- Syntactic law of excluded middle `σ ∨ ¬ σ = σ ∨ (σ ⇒ 0)`. -/
def lemFormula {P : Type*} (p : P) : IntFormula P :=
  (IntFormula.var p).or (IntFormula.var p).neg

/-- Definitional unfolding of `lemFormula`. -/
theorem lemFormula_def {P : Type*} (p : P) :
    lemFormula p = (IntFormula.var p).or (IntFormula.var p).neg := (rfl)

/-- `lemFormula p` is a subset tautology in every universe. -/
theorem isSubsetTautology_lemFormula {P : Type*} (p : P) :
    IsSubsetTautology.{u} (lemFormula p) := by
  rw [isSubsetTautology_iff_bool]; intro b
  rw [lemFormula_def, IntFormula.eval_or, IntFormula.eval_var, IntFormula.eval_neg]
  exact sup_compl_eq_top

/-- Partition evaluation of `lemFormula p` is `v p ⊔ absNeg (v p)`. -/
theorem evalPart_lemFormula {P : Type*} {U : Type u} (v : P → (Setoid.Partitions U)ᵒᵈ) (p : P) :
    evalPart v (lemFormula p) = v p ⊔ absNeg (v p) := by
  simp only [lemFormula_def, evalPart_or, evalPart_neg, evalPart_var]

/-- Whenever `v p ≠ ⊥`, `evalPart v (lemFormula p)` collapses to `v p` (`σ ∨ ¬ σ = σ`). -/
theorem evalPart_lemFormula_of_ne_bot {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) (p : P) (h : v p ≠ ⊥) :
    evalPart v (lemFormula p) = v p := by
  rw [evalPart_lemFormula, absNeg_of_ne_bot h, sup_bot_eq]

/-- Whenever `v p ≠ ⊥` and `v p ≠ ⊤`, `evalPart v (lemFormula p) ≠ ⊤`. -/
theorem evalPart_lemFormula_ne_top {P : Type*} {U : Type u}
    (v : P → (Setoid.Partitions U)ᵒᵈ) (p : P) (hbot : v p ≠ ⊥) (htop : v p ≠ ⊤) :
    evalPart v (lemFormula p) ≠ ⊤ := by
  rw [evalPart_lemFormula_of_ne_bot v p hbot]; exact htop

/-- **Strict inclusion of partition tautologies in subset tautologies**: `lemFormula p` is not a
partition tautology in any universe. -/
theorem not_isPartitionTautology_lemFormula {P : Type*} (p : P) :
    ¬ IsPartitionTautology.{u} (lemFormula p) := by
  intro h
  let e : ULift.{u} (Fin 3) ≃ Fin 3 := Equiv.ulift
  have hnt : Nontrivial (ULift.{u} (Fin 3)) :=
    ⟨⟨ULift.up 0, ULift.up 1, mt ULift.up.inj (by decide)⟩⟩
  let σ : (Setoid.Partitions (Fin 3))ᵒᵈ := ofSetoid (Setoid.ker fun x : Fin 3 ↦ x = 2)
  have hσ_bot : σ ≠ ⊥ := fun hbot ↦ by
    have h02 : toSetoid σ 0 2 := hbot ▸ (toSetoid_bot_r 0 2).mpr trivial
    rw [toSetoid_ofSetoid] at h02
    change (0 = (2 : Fin 3)) = (2 = (2 : Fin 3)) at h02
    exact absurd h02 (by decide)
  have hσ_top : σ ≠ ⊤ := fun htop ↦ by
    have h01 : toSetoid σ 0 1 := by
      rw [toSetoid_ofSetoid]
      change (0 = (2 : Fin 3)) = (1 = (2 : Fin 3))
      decide
    exact absurd ((toSetoid_top_r 0 1).mp (htop ▸ h01)) (by decide)
  let v : P → (Setoid.Partitions (Fin 3))ᵒᵈ := fun _ ↦ σ
  have hne : evalPart v (lemFormula p) ≠ ⊤ :=
    evalPart_lemFormula_ne_top v p hσ_bot hσ_top
  have htop := h (ULift.{u} (Fin 3)) (mapEquivPartitions e ∘ v)
  rw [← mapEquivPartitions_evalPart] at htop
  exact hne ((mapEquivPartitions e).injective (htop.trans (map_top (mapEquivPartitions e)).symm))

end PartitionAlgebraOnTwoAndSubsetInclusion

section SinglePiNegationTransform

/-- **Single `π`-negation syntactic transform** (`piNegTransform φ`): replaces every atomic
variable `p : P` with `Sum.inl p ⇒ Sum.inr ()` (`σ ⇒ π`) and `.bot` (`0`) with `Sum.inr ()` (`π`).
-/
def piNegTransform {P : Type*} : IntFormula P → IntFormula (P ⊕ Unit)
  | .var p => .imp (.var (Sum.inl p)) (.var (Sum.inr ()))
  | .bot => .var (Sum.inr ())
  | .and φ ψ => .and (piNegTransform φ) (piNegTransform ψ)
  | .or φ ψ => .or (piNegTransform φ) (piNegTransform ψ)
  | .imp φ ψ => .imp (piNegTransform φ) (piNegTransform ψ)

/-- `piNegTransform` on an atomic variable `p` yields `Sum.inl p ⇒ Sum.inr ()`. -/
@[simp, grind =] theorem piNegTransform_var {P : Type*} (p : P) :
    piNegTransform (.var p : IntFormula P) = .imp (.var (Sum.inl p)) (.var (Sum.inr ())) := (rfl)

/-- `piNegTransform` maps `.bot` to `.var (Sum.inr ())`. -/
@[simp, grind =] theorem piNegTransform_bot {P : Type*} :
    piNegTransform (.bot : IntFormula P) = .var (Sum.inr ()) := (rfl)

/-- `piNegTransform` commutes with `.and`. -/
@[simp, grind =] theorem piNegTransform_and {P : Type*} (φ ψ : IntFormula P) :
    piNegTransform (φ.and ψ) = (piNegTransform φ).and (piNegTransform ψ) := (rfl)

/-- `piNegTransform` commutes with `.or`. -/
@[simp, grind =] theorem piNegTransform_or {P : Type*} (φ ψ : IntFormula P) :
    piNegTransform (φ.or ψ) = (piNegTransform φ).or (piNegTransform ψ) := (rfl)

/-- `piNegTransform` commutes with `.imp`. -/
@[simp, grind =] theorem piNegTransform_imp {P : Type*} (φ ψ : IntFormula P) :
    piNegTransform (φ.imp ψ) = (piNegTransform φ).imp (piNegTransform ψ) := (rfl)

/-- On syntactic verum `IntFormula.top`, `piNegTransform` yields `π ⇒ π`. -/
theorem piNegTransform_top {P : Type*} :
    piNegTransform (.top : IntFormula P) = .imp (.var (Sum.inr ())) (.var (Sum.inr ())) := (rfl)

/-- On `φ.neg`, `piNegTransform` yields `(piNegTransform φ) ⇒ π`. -/
theorem piNegTransform_neg {P : Type*} (φ : IntFormula P) :
    piNegTransform φ.neg = .imp (piNegTransform φ) (.var (Sum.inr ())) := (rfl)

/-- Partition evaluation of `piNegTransform .top` is always `⊤` (`1` remains `1`). -/
theorem evalPart_piNegTransform_top {P : Type*} {U : Type u}
    (w : P ⊕ Unit → (Setoid.Partitions U)ᵒᵈ) :
    evalPart w (piNegTransform (.top : IntFormula P)) = ⊤ := by
  rw [piNegTransform_top, evalPart_imp, evalPart_var, partImp_self]

/-- Weak law of excluded middle for relative `π`-negation: `(σ ⇒ π) ∨ ((σ ⇒ π) ⇒ π)`. -/
def weakLemFormula {P : Type*} (p q : P) : IntFormula P :=
  ((IntFormula.var p).imp (IntFormula.var q)).or
    (((IntFormula.var p).imp (IntFormula.var q)).imp (IntFormula.var q))

/-- Definitional unfolding of `weakLemFormula`. -/
theorem weakLemFormula_def {P : Type*} (p q : P) :
    weakLemFormula p q =
      ((IntFormula.var p).imp (IntFormula.var q)).or
        (((IntFormula.var p).imp (IntFormula.var q)).imp (IntFormula.var q)) := (rfl)

/-- Weak law of excluded middle for absolute negation: `¬ σ ∨ ¬¬ σ = (σ ⇒ 0) ∨ ((σ ⇒ 0) ⇒ 0)`. -/
def weakAbsLemFormula {P : Type*} (p : P) : IntFormula P :=
  (IntFormula.var p).neg.or (IntFormula.var p).neg.neg

/-- Definitional unfolding of `weakAbsLemFormula`. -/
theorem weakAbsLemFormula_def {P : Type*} (p : P) :
    weakAbsLemFormula p = (IntFormula.var p).neg.or (IntFormula.var p).neg.neg := (rfl)

/-- The single `π`-negation transform of `lemFormula p` is verbatim `weakLemFormula`. -/
theorem piNegTransform_lemFormula {P : Type*} (p : P) :
    piNegTransform (lemFormula p) = weakLemFormula (Sum.inl p) (Sum.inr ()) := (rfl)

/-- **Boolean Core Evaluation Theorem**: evaluating `piNegTransform φ` in `(Setoid.Partitions U)ᵒᵈ`
with `Sum.inr () ↦ π` coincides with evaluating `φ` in `BooleanCore π` on `p ↦ relNeg π (v p)`. -/
theorem evalPart_piNegTransform_eq_coe_eval_booleanCore {P : Type*} {U : Type u}
    (π : (Setoid.Partitions U)ᵒᵈ) (v : P → (Setoid.Partitions U)ᵒᵈ) (φ : IntFormula P) :
    evalPart (Sum.elim v (fun _ ↦ π)) (piNegTransform φ) =
      ((φ.eval (fun p ↦ (⟨relNeg π (v p), isPiRegular_relNeg π (v p)⟩ : BooleanCore π)) :
        BooleanCore π) : (Setoid.Partitions U)ᵒᵈ) := by
  induction φ with
  | var p =>
    rw [piNegTransform_var, evalPart_imp, evalPart_var, evalPart_var, IntFormula.eval_var]
    exact (relNeg_def π (v p)).symm
  | bot => rw [piNegTransform_bot, evalPart_var, IntFormula.eval_bot, BooleanCore.coe_bot]; rfl
  | and _ _ ih₁ ih₂ =>
    rw [piNegTransform_and, evalPart_and, ih₁, ih₂, IntFormula.eval_and, BooleanCore.coe_inf]
  | or _ _ ih₁ ih₂ =>
    rw [piNegTransform_or, evalPart_or, ih₁, ih₂, IntFormula.eval_or, BooleanCore.coe_sup]
  | imp _ _ ih₁ ih₂ =>
    rw [piNegTransform_imp, evalPart_imp, ih₁, ih₂, IntFormula.eval_imp, BooleanCore.coe_himp]

private lemma eval_piNegTransform_bool {P : Type*} (b : P → Bool) (φ : IntFormula P) :
    (piNegTransform φ).eval (Sum.elim (fun p ↦ !(b p)) (fun _ ↦ false)) = φ.eval b := by
  induction φ with
  | var p =>
    rw [piNegTransform_var, IntFormula.eval_imp, IntFormula.eval_var, IntFormula.eval_var,
      IntFormula.eval_var]
    change (!(b p) ⇨ false) = b p; cases b p <;> decide
  | bot => rfl
  | and _ _ ih₁ ih₂ => rw [piNegTransform_and, IntFormula.eval_and, ih₁, ih₂]; rfl
  | or _ _ ih₁ ih₂ => rw [piNegTransform_or, IntFormula.eval_or, ih₁, ih₂]; rfl
  | imp _ _ ih₁ ih₂ => rw [piNegTransform_imp, IntFormula.eval_imp, ih₁, ih₂]; rfl

/-- **Single `π`-Negation Transform Theorem**: `piNegTransform φ` is a partition tautology if and
only if `φ` is a classical subset tautology. -/
theorem isPartitionTautology_piNegTransform_iff_isSubsetTautology {P : Type*}
    {φ : IntFormula P} :
    IsPartitionTautology.{v} (piNegTransform φ) ↔ IsSubsetTautology.{u} φ := by
  refine ⟨fun h ↦ ?_, fun h U _ w ↦ ?_⟩
  · have hsub : IsSubsetTautology.{u} (piNegTransform φ) := h.isSubsetTautology
    rw [isSubsetTautology_iff_bool] at hsub ⊢
    exact fun b ↦ eval_piNegTransform_bool b φ ▸ hsub _
  · let π := w (Sum.inr ())
    let v : P → (Setoid.Partitions U)ᵒᵈ := fun p ↦ w (Sum.inl p)
    have hw : w = Sum.elim v (fun _ ↦ π) := by funext x; rcases x with p | ⟨⟩ <;> rfl
    rw [hw, evalPart_piNegTransform_eq_coe_eval_booleanCore]
    have htop : φ.eval (fun p ↦ (⟨relNeg π (v p), isPiRegular_relNeg π (v p)⟩ : BooleanCore π)) =
        ⊤ := h.heytingValid_booleanAlgebra (BooleanCore π) _
    rw [htop, BooleanCore.coe_top]

/-- Every classical subset tautology transforms into a partition tautology via `piNegTransform`. -/
theorem IsSubsetTautology.isPartitionTautology_piNegTransform {P : Type*} {φ : IntFormula P}
    (h : IsSubsetTautology.{u} φ) : IsPartitionTautology.{v} (piNegTransform φ) :=
  isPartitionTautology_piNegTransform_iff_isSubsetTautology.mpr h

/-- `weakLemFormula p q` (`(σ ⇒ π) ∨ ((σ ⇒ π) ⇒ π)`) is a partition tautology. -/
theorem isPartitionTautology_weakLemFormula {P : Type*} (p q : P) :
    IsPartitionTautology.{u} (weakLemFormula p q) := by
  intro U _ v; let π := v q
  let a : BooleanCore π := ⟨relNeg π (v p), isPiRegular_relNeg π (v p)⟩
  have htop : ((a ⊔ aᶜ : BooleanCore π) : (Setoid.Partitions U)ᵒᵈ) = ⊤ := by
    rw [sup_compl_eq_top, BooleanCore.coe_top]
  rw [BooleanCore.coe_sup, BooleanCore.coe_compl] at htop
  change relNeg π (v p) ⊔ relNeg π (relNeg π (v p)) = ⊤ at htop
  rw [relNeg_def, relNeg_def] at htop; simpa [weakLemFormula_def] using htop

/-- `weakAbsLemFormula p` (`¬ σ ∨ ¬¬ σ`) is a partition tautology. -/
theorem isPartitionTautology_weakAbsLemFormula {P : Type*} (p : P) :
    IsPartitionTautology.{u} (weakAbsLemFormula p) := by
  intro U _ v
  let a : BooleanCore (⊥ : (Setoid.Partitions U)ᵒᵈ) :=
    ⟨relNeg ⊥ (v p), isPiRegular_relNeg ⊥ (v p)⟩
  have htop : ((a ⊔ aᶜ : BooleanCore (⊥ : (Setoid.Partitions U)ᵒᵈ)) :
      (Setoid.Partitions U)ᵒᵈ) = ⊤ := by rw [sup_compl_eq_top, BooleanCore.coe_top]
  rw [BooleanCore.coe_sup, BooleanCore.coe_compl] at htop
  change relNeg ⊥ (v p) ⊔ relNeg ⊥ (relNeg ⊥ (v p)) = ⊤ at htop
  rw [relNeg_def, relNeg_def, ← absNeg_def, ← absNeg_def] at htop
  simpa [weakAbsLemFormula_def] using htop

end SinglePiNegationTransform

end Papers.arxiv_2007_05192
