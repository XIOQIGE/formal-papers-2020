module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Belardinelli, Rasmus K. Rendsvig,
   "Awareness Logic: A Kripke-based Rendition of the Heifetz-Meier-Schipper Model",
   arXiv:2012.12982 (v1), https://arxiv.org/abs/2012.12982v1, DOI:
   https://doi.org/10.1007/978-3-030-65840-3_3. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.UnawarenessCompleteness
public import Papers.arxiv_2012_12982.Transforms

/-!
# Three-Valued Awareness Semantics, Model Equivalence, and $\Lambda_{\mathrm{HMS}}$ Completeness

Formalization of Sections 5 and 6 of Gaia Belardinelli and Rasmus K. Rendsvig, *Awareness Logic: A
Kripke-based Rendition of the Heifetz-Meier-Schipper Model* (`arXiv:2012.12982v1`), proved under
standard Lean axioms.

We define three-valued multimodal satisfaction $\mathsf{K}, w_X \Vdash \varphi$, truth-value
definedness, validity, and semantic consequence over Kripke lattice structures; prove vocabulary
invariance under serial accessibility and the Modica-Rustichini awareness characterization under
equivalence accessibility; establish satisfaction preservation across the $L$-transform
(`hms_satisfies_iff_lTransform_satisfies`), the alternating unravelling (`unravelKLM`), and the
$H$-transform (`klm_satisfies_iff_hTransform_satisfies`), together with a raw $H$-transform
analysis and non-serial counterexample; formalize the general three-valued completeness criterion
(`ThreeValuedSemantics`, `hmsLogic_stronglyComplete_iff_consistent_satisfiable`); and prove that
the Heifetz-Meier-Schipper logic $\Lambda_{\mathrm{HMS}}$ is sound and strongly complete with
respect to the class $\boldsymbol{KLM}_{EQ}$ of Kripke lattice structures with equivalence
accessibility relations.

## Main declarations

- `Papers.arxiv_2012_12982.KripkeLattice.Satisfies`,
  `Papers.arxiv_2012_12982.KripkeLattice.DefinedAt`,
  `Papers.arxiv_2012_12982.KripkeLattice.ValidInLattice`,
  `Papers.arxiv_2012_12982.ValidOnKLMEq`, `Papers.arxiv_2012_12982.KLMEqEntails`:
  three-valued formula satisfaction, definedness, validity, and semantic consequence over Kripke
  lattice structures and $\boldsymbol{KLM}_{EQ}$.
- `Papers.arxiv_2012_12982.KripkeLattice.satisfies_vocab_congr`,
  `Papers.arxiv_2012_12982.KripkeLattice.satisfies_aware_iff_of_hasEquivRel`: vocabulary
  invariance under serial relations and awareness characterization on $\boldsymbol{KLM}_{EQ}$.
- `Papers.arxiv_2012_12982.hms_satisfies_iff_lTransform_satisfies`,
  `Papers.arxiv_2012_12982.hms_satisfies_iff_unravelKLM_satisfies`,
  `Papers.arxiv_2012_12982.hms_satisfies_iff_unravelKLM_rootWorld`: satisfaction equivalence
  between HMS unawareness structures and their $L$-transform and alternating unravelling.
- `Papers.arxiv_2012_12982.klm_satisfies_iff_hTransform_satisfies`,
  `Papers.arxiv_2012_12982.hTransformRawSatisfies`,
  `Papers.arxiv_2012_12982.klm_satisfies_iff_hTransformRawSatisfies_of_hasSerialRel`,
  `Papers.arxiv_2012_12982.exists_klm_empty_rel_hTransform_counterexample`: satisfaction
  equivalence for the $H$-transform on $\boldsymbol{KLM}_{EQ}$, serial raw equivalence, and empty
  accessibility counterexample.
- `Papers.arxiv_2012_12982.ThreeValuedSemantics`,
  `Papers.arxiv_2012_12982.ThreeValuedDefinedAt`,
  `Papers.arxiv_2012_12982.ThreeValuedValid`,
  `Papers.arxiv_2012_12982.ThreeValuedEntails`,
  `Papers.arxiv_2012_12982.ThreeValuedStronglyComplete`,
  `Papers.arxiv_2012_12982.hmsLogic_stronglyComplete_iff_consistent_satisfiable`: abstract
  three-valued semantics and the consistency-satisfiability criterion for strong completeness of
  $\Lambda_{\mathrm{HMS}}$.
- `Papers.arxiv_2012_12982.hmsLogic_sound_and_stronglyComplete_hms`,
  `Papers.arxiv_2012_12982.hmsLogic_sound_klmEq`,
  `Papers.arxiv_2012_12982.hmsDerives_sound_klmEq`,
  `Papers.arxiv_2012_12982.exists_klmEq_satisfies_of_hmsConsistent`,
  `Papers.arxiv_2012_12982.hmsLogic_stronglyComplete_klmEq`,
  `Papers.arxiv_2012_12982.hmsLogic_sound_and_stronglyComplete_klmEq`,
  `Papers.arxiv_2012_12982.mem_hmsLogic_iff_validOnKLMEq`: soundness and strong completeness of
  $\Lambda_{\mathrm{HMS}}$ over HMS unawareness structures and over $\boldsymbol{KLM}_{EQ}$.
- `Papers.arxiv_2012_12982.axiomFive_notMem_hmsLogic`,
  `Papers.arxiv_2012_12982.buyerOwnerKLM_epistemic_profile`,
  `Papers.arxiv_2012_12982.buyerOwner_stateCorr_satisfies_iff`: failure of unrestricted negative
  introspection in $\Lambda_{\mathrm{HMS}}$ and concrete epistemic/awareness verification on the
  Buyer-Owner Kripke lattice and HMS structures.

## Source correspondence

-  (`main.tex`, lines 1105-1199): `KripkeLattice.Satisfies`,
  `KripkeLattice.atoms_subset_of_satisfies`, `KripkeLattice.DefinedAt`,
  `KripkeLattice.definedAt_iff_atoms_subset`, `KripkeLattice.definedAt_iff_satisfies_or_neg`,
  `KripkeLattice.not_satisfies_and_not_satisfies_neg_iff`,
  `KripkeLattice.satisfies_vocab_congr`, `KripkeLattice.satisfies_aware_iff_of_hasEquivRel`,
  `KripkeLattice.ValidInLattice`, `ValidOnKLMEq`, `KLMEqEntails`, `ThreeValuedValid`.
-  (`main.tex`, lines 1206-1264):
  `hms_satisfies_iff_lTransform_satisfies`, `hms_satisfies_iff_unravelKLM_satisfies`,
  `hms_satisfies_iff_unravelKLM_rootWorld`.
-  (`main.tex`, lines 1266-1308):
  `klm_satisfies_iff_hTransform_satisfies`, `hTransformRawSatisfies`, `hTransformRawDefinedAt`,
  `klm_satisfies_iff_hTransformRawSatisfies_of_hasSerialRel`,
  `exists_klm_empty_rel_hTransform_counterexample`.
- ,  (`main.tex`, lines 1311-1377):
  `axiomFive_notMem_hmsLogic` (together with `Unawareness.hmsLogic` and syntactic awareness
  theorems from `PaperLib.Logic.Modal.UnawarenessCompleteness`).
-  (`main.tex`, lines 1381-1385): `ThreeValuedSemantics`,
  `hmsLogic_stronglyComplete_iff_consistent_satisfiable`,
  `hmsLogic_stronglyComplete_hms_iff_consistent_satisfiable`,
  `hmsLogic_stronglyComplete_klmEq_iff_consistent_satisfiable`.
-  (`main.tex`, lines 1389-1392):
  `hmsLogic_sound_and_stronglyComplete_hms`.
- Section 6 Main Theorem (`main.tex`, lines 1398-1421): `hmsLogic_sound_klmEq`,
  `hmsDerives_sound_klmEq`, `exists_lTransform_satisfies_of_hms_lTransform_hasEquivRel`,
  `exists_klmEq_satisfies_of_hmsConsistent`, `hmsLogic_stronglyComplete_klmEq`,
  `hmsLogic_sound_and_stronglyComplete_klmEq`, `mem_hmsLogic_iff_validOnKLMEq`,
  `buyerOwnerKLM_epistemic_profile`, `buyerOwner_stateCorr_satisfies_iff`.

## Formalization Notes

1. In the semantic clause for $K_a \varphi$ (`main.tex`, line 1196), $At(\varphi) \in X$ is a
   typographical slip for $At(\varphi) \subseteq X$ (matching lines 1190-1191).
2. In  (`main.tex`, lines 1266-1308), $H(\mathsf{K})$ requires
   equivalence accessibility relations (`KL.HasEquivRel`) to form an HMS unawareness structure,
   and even raw HMS-style evaluation over
   $\Pi_a(w_X) = I_a(\pi_a(w_X))$ fails to preserve $K_a \varphi$ when $R_a$ is not serial
   (`exists_klm_empty_rel_hTransform_counterexample`); equivalence holds under `KL.HasEquivRel`
   (`klm_satisfies_iff_hTransform_satisfies`) and at the raw level under `KL.HasSerialRel`
   (`klm_satisfies_iff_hTransformRawSatisfies_of_hasSerialRel`).
3. In the completeness proof of the Section 6 main theorem (`main.tex`, lines 1413-1420),
   inferring $L(\mathfrak{M}) \in \boldsymbol{KLM}_{EQ}$ invokes
    (which requires possibility-space invariance along $R_a$,
   cf. `exists_hms_lTransform_not_symm`); `unravelKLM` provides an unconditional
   $\boldsymbol{KLM}_{EQ}$ witness for every $\Lambda_{\mathrm{HMS}}$-consistent set
   (`exists_klmEq_satisfies_of_hmsConsistent`), while
   `exists_lTransform_satisfies_of_hms_lTransform_hasEquivRel` establishes the direct
   $L$-transform transfer whenever `(lTransform M).HasEquivRel` holds.
-/

public section

namespace Papers.arxiv_2012_12982

open MultiModal Unawareness

universe s u v w

/-! ### Section 5.2: Kripke Lattice Structures as a Three-Valued Semantics -/

namespace KripkeLattice

variable {Ag : Type u} {At : Type v}

/-- Three-valued formula satisfaction $\mathsf{K}, w_X \Vdash \varphi$ over a Kripke lattice
structure `KL` at a vocabulary-tagged world `u = (w, X)`. -/
def Satisfies (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base) :
    MultiModal.Formula Ag At → Prop
  | .bot => False
  | .var p => u.1 ∈ KL.base.valAt p ∧ p ∈ u.2
  | .neg φ => ¬ KL.Satisfies u φ ∧ φ.atoms ⊆ u.2
  | .and φ ψ => KL.Satisfies u φ ∧ KL.Satisfies u ψ ∧ (φ.and ψ).atoms ⊆ u.2
  | .box a φ =>
      (∀ v ∈ latticeInfoCell KL.base a (KL.awareMap a u), KL.Satisfies v φ) ∧ φ.atoms ⊆ u.2

theorem satisfies_def (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base)
    (φ : MultiModal.Formula Ag At) :
    KL.Satisfies u φ = match φ with
      | .bot => False
      | .var p => u.1 ∈ KL.base.valAt p ∧ p ∈ u.2
      | .neg ψ => ¬ KL.Satisfies u ψ ∧ ψ.atoms ⊆ u.2
      | .and ψ χ => KL.Satisfies u ψ ∧ KL.Satisfies u χ ∧ (ψ.and χ).atoms ⊆ u.2
      | .box a ψ =>
          (∀ v ∈ latticeInfoCell KL.base a (KL.awareMap a u), KL.Satisfies v ψ) ∧
            ψ.atoms ⊆ u.2 := by
  cases φ <;> rfl

/-- Falsum $\bot$ is never satisfied at any tagged world of a Kripke lattice structure. -/
@[simp] theorem satisfies_bot (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base) :
    ¬ KL.Satisfies u .bot :=
  id

/-- Atomic satisfaction $\mathsf{K}, w_X \Vdash p$ holds iff $w \in V(p)$ and $p \in X$. -/
@[simp, grind =] theorem satisfies_var (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (p : At) :
    KL.Satisfies u (.var p) ↔ u.1 ∈ KL.base.valAt p ∧ p ∈ u.2 :=
  Iff.rfl

/-- Bridge between `KL.Satisfies u (.var p)` and membership in the ambient restricted valuation
`(mkRestrictedKripke KL.base u.2).val p`. -/
theorem satisfies_var_iff_mem_mkRestrictedKripke_val (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (p : At) :
    KL.Satisfies u (.var p) ↔ u ∈ (mkRestrictedKripke KL.base u.2).val p ∧ p ∈ u.2 := by
  rw [satisfies_var, mem_mkRestrictedKripke_val_iff]
  exact ⟨fun ⟨hval, hp⟩ ↦ ⟨⟨hp, rfl, hval⟩, hp⟩, fun ⟨⟨_, _, hval⟩, hp⟩ ↦ ⟨hval, hp⟩⟩

/-- Negation satisfaction $\mathsf{K}, w_X \Vdash \neg \varphi$ holds iff
$\mathsf{K}, w_X \not\Vdash \varphi$ and $At(\varphi) \subseteq X$. -/
@[simp, grind =] theorem satisfies_neg (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (φ : MultiModal.Formula Ag At) :
    KL.Satisfies u (.neg φ) ↔ ¬ KL.Satisfies u φ ∧ φ.atoms ⊆ u.2 :=
  Iff.rfl

/-- Verum $\top := \neg \bot$ holds at every tagged world $w_X \in \Omega_{\mathsf{K}}$. -/
@[simp] theorem satisfies_top (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base) :
    KL.Satisfies u .top := by
  rw [MultiModal.Formula.top_def, satisfies_neg, MultiModal.Formula.atoms_bot]
  exact ⟨satisfies_bot KL u, Set.empty_subset _⟩

/-- Literal conjunction clause $\mathsf{K}, w_X \Vdash \varphi \land \psi$ with explicit atom
containment $At(\varphi \land \psi) \subseteq X$. -/
theorem satisfies_and_raw (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base)
    (φ ψ : MultiModal.Formula Ag At) :
    KL.Satisfies u (.and φ ψ) ↔
      KL.Satisfies u φ ∧ KL.Satisfies u ψ ∧ (φ.and ψ).atoms ⊆ u.2 :=
  Iff.rfl

/-- Knowledge satisfaction $\mathsf{K}, w_X \Vdash K_a \varphi$ holds iff every world in the
awareness-restricted cell $I_a(\pi_a(w_X))$ satisfies $\varphi$ and $At(\varphi) \subseteq X$. -/
@[simp, grind =] theorem satisfies_box (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (a : Ag) (φ : MultiModal.Formula Ag At) :
    KL.Satisfies u (.box a φ) ↔
      (∀ v ∈ latticeInfoCell KL.base a (KL.awareMap a u), KL.Satisfies v φ) ∧ φ.atoms ⊆ u.2 :=
  Iff.rfl

/-- Bridge expressing `KL.Satisfies u (.box a φ)` directly via the restricted accessibility
relation $R_{Ya}$ of $\mathtt{K}_Y$ where $\pi_a(u) \in W_Y$. -/
theorem satisfies_box_iff_mkRestrictedKripke_rel (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (a : Ag) (φ : MultiModal.Formula Ag At) {Y : Set At}
    (hY : KL.awareMap a u ∈ restrictedWorldSet KL.base Y) :
    KL.Satisfies u (.box a φ) ↔
      (∀ v : LatticeWorld KL.base,
        (KL.awareMap a u, v) ∈ (mkRestrictedKripke KL.base Y).rel a → KL.Satisfies v φ) ∧
        φ.atoms ⊆ u.2 := by
  have hY_eq : (KL.awareMap a u).2 = Y := mem_restrictedWorldSet_iff.mp hY
  rw [satisfies_box, latticeInfoCell_eq_succ_mkRestrictedKripke, hY_eq]
  simp [SetRel.mem_succ_iff]

/-- Satisfaction of $\varphi$ at $u = (w, X)$ entails $At(\varphi) \subseteq X$. -/
theorem atoms_subset_of_satisfies {KL : KripkeLattice.{u, v, w} Ag At}
    {u : LatticeWorld KL.base} {φ : MultiModal.Formula Ag At} (h : KL.Satisfies u φ) :
    φ.atoms ⊆ u.2 := by
  cases φ with
  | bot => exact False.elim h
  | var _ =>
    rw [MultiModal.Formula.atoms_var, Set.singleton_subset_iff]
    exact h.2
  | neg _ =>
    rw [MultiModal.Formula.atoms_neg]
    exact h.2
  | and _ _ => exact h.2.2
  | box _ _ =>
    rw [MultiModal.Formula.atoms_box]
    exact h.2

/-- Conjunction satisfaction $\mathsf{K}, w_X \Vdash \varphi \land \psi$ simplifies to
$\mathsf{K}, w_X \Vdash \varphi \land \mathsf{K}, w_X \Vdash \psi$. -/
@[simp, grind =] theorem satisfies_and (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (φ ψ : MultiModal.Formula Ag At) :
    KL.Satisfies u (.and φ ψ) ↔ KL.Satisfies u φ ∧ KL.Satisfies u ψ := by
  rw [satisfies_and_raw, MultiModal.Formula.atoms_and]
  exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨h₁, h₂, Set.union_subset (atoms_subset_of_satisfies h₁) (atoms_subset_of_satisfies h₂)⟩⟩

/-- Disjunction satisfaction $\mathsf{K}, w_X \Vdash \varphi \lor \psi$ holds iff at least one
disjunct holds and $At(\varphi) \cup At(\psi) \subseteq X$. -/
@[simp, grind =] theorem satisfies_or (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (φ ψ : MultiModal.Formula Ag At) :
    KL.Satisfies u (φ.or ψ) ↔
      (KL.Satisfies u φ ∨ KL.Satisfies u ψ) ∧ φ.atoms ∪ ψ.atoms ⊆ u.2 := by
  rw [MultiModal.Formula.or_def, satisfies_neg, satisfies_and, satisfies_neg, satisfies_neg,
    MultiModal.Formula.atoms_and, MultiModal.Formula.atoms_neg, MultiModal.Formula.atoms_neg]
  refine ⟨fun ⟨hnot, hsub⟩ ↦ ⟨?_, hsub⟩, fun ⟨hor, hsub⟩ ↦ ⟨?_, hsub⟩⟩
  · by_contra hnor
    push Not at hnor
    exact hnot ⟨⟨hnor.1, Set.subset_union_left.trans hsub⟩,
      ⟨hnor.2, Set.subset_union_right.trans hsub⟩⟩
  · rcases hor with hφ | hψ <;> intro h
    · exact h.1.1 hφ
    · exact h.2.1 hψ

/-- Implication satisfaction $\mathsf{K}, w_X \Vdash \varphi \to \psi$ holds iff
($\mathsf{K}, w_X \Vdash \varphi \implies \mathsf{K}, w_X \Vdash \psi$) and
$At(\varphi) \cup At(\psi) \subseteq X$. -/
@[simp, grind =] theorem satisfies_imp (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (φ ψ : MultiModal.Formula Ag At) :
    KL.Satisfies u (φ.imp ψ) ↔
      (KL.Satisfies u φ → KL.Satisfies u ψ) ∧ φ.atoms ∪ ψ.atoms ⊆ u.2 := by
  rw [MultiModal.Formula.imp_def, satisfies_neg, satisfies_and, satisfies_neg,
    MultiModal.Formula.atoms_and, MultiModal.Formula.atoms_neg]
  refine ⟨fun ⟨hnot, hsub⟩ ↦ ⟨fun hφ ↦ ?_, hsub⟩, fun ⟨himp, hsub⟩ ↦ ⟨?_, hsub⟩⟩
  · by_contra hnψ
    exact hnot ⟨hφ, hnψ, Set.subset_union_right.trans hsub⟩
  · rintro ⟨hφ, hnψ, _⟩
    exact hnψ (himp hφ)

/-- Biconditional satisfaction $\mathsf{K}, w_X \Vdash \varphi \leftrightarrow \psi$ holds iff
($\mathsf{K}, w_X \Vdash \varphi \iff \mathsf{K}, w_X \Vdash \psi$) and
$At(\varphi) \cup At(\psi) \subseteq X$. -/
@[simp, grind =] theorem satisfies_iff (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (φ ψ : MultiModal.Formula Ag At) :
    KL.Satisfies u (φ.iff ψ) ↔
      (KL.Satisfies u φ ↔ KL.Satisfies u ψ) ∧ φ.atoms ∪ ψ.atoms ⊆ u.2 := by
  rw [MultiModal.Formula.iff_def, satisfies_and, satisfies_imp, satisfies_imp]
  refine ⟨fun ⟨⟨h₁, hsub⟩, ⟨h₂, _⟩⟩ ↦ ⟨⟨h₁, h₂⟩, hsub⟩,
    fun ⟨hiff, hsub⟩ ↦ ⟨⟨hiff.mp, hsub⟩, ⟨hiff.mpr, Set.union_comm _ _ ▸ hsub⟩⟩⟩

/-- Dual diamond satisfaction $\mathsf{K}, w_X \Vdash \Diamond_a \varphi$. -/
@[simp, grind =] theorem satisfies_dia (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (a : Ag) (φ : MultiModal.Formula Ag At) :
    KL.Satisfies u (.dia a φ) ↔
      ¬ (∀ v ∈ latticeInfoCell KL.base a (KL.awareMap a u), KL.Satisfies v (.neg φ)) ∧
        φ.atoms ⊆ u.2 := by
  rw [MultiModal.Formula.dia_def, satisfies_neg, satisfies_box, MultiModal.Formula.atoms_box,
    MultiModal.Formula.atoms_neg]
  exact ⟨fun ⟨hnot, hsub⟩ ↦ ⟨fun hall ↦ hnot ⟨hall, hsub⟩, hsub⟩,
    fun ⟨hnot, hsub⟩ ↦ ⟨fun ⟨hall, _⟩ ↦ hnot hall, hsub⟩⟩

/-- Truth-value definedness of $\varphi$ at $u = (w, X)$ in `KL`: every atom in $At(\varphi)$ is
either satisfied or has satisfied negation at $u$. -/
def DefinedAt (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base)
    (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ p ∈ φ.atoms, KL.Satisfies u (.var p) ∨ KL.Satisfies u (.neg (.var p))

theorem definedAt_def (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base)
    (φ : MultiModal.Formula Ag At) :
    KL.DefinedAt u φ =
      ∀ p ∈ φ.atoms, KL.Satisfies u (.var p) ∨ KL.Satisfies u (.neg (.var p)) := by
  rfl

/-- A formula $\varphi$ has a defined truth value at $u = (w, X)$ iff
$At(\varphi) \subseteq X$. -/
@[simp, grind =] theorem definedAt_iff_atoms_subset {KL : KripkeLattice.{u, v, w} Ag At}
    {u : LatticeWorld KL.base} {φ : MultiModal.Formula Ag At} :
    KL.DefinedAt u φ ↔ φ.atoms ⊆ u.2 := by
  rw [definedAt_def, Set.subset_def]
  refine forall₂_congr fun p _ ↦ ?_
  rw [satisfies_var, satisfies_neg, satisfies_var, MultiModal.Formula.atoms_var,
    Set.singleton_subset_iff]
  exact ⟨fun h ↦ h.elim And.right And.right, fun hp ↦
    (Classical.em (u.1 ∈ KL.base.valAt p)).elim (fun hv ↦ Or.inl ⟨hv, hp⟩)
      (fun hnv ↦ Or.inr ⟨fun ⟨hv, _⟩ ↦ hnv hv, hp⟩)⟩

/-- A formula $\varphi$ is defined at $u$ iff either $\mathsf{K}, u \Vdash \varphi$ or
$\mathsf{K}, u \Vdash \neg \varphi$. -/
theorem definedAt_iff_satisfies_or_neg {KL : KripkeLattice.{u, v, w} Ag At}
    {u : LatticeWorld KL.base} {φ : MultiModal.Formula Ag At} :
    KL.DefinedAt u φ ↔ KL.Satisfies u φ ∨ KL.Satisfies u (.neg φ) := by
  rw [definedAt_iff_atoms_subset, satisfies_neg]
  exact ⟨fun h ↦ (Classical.em (KL.Satisfies u φ)).elim Or.inl (fun hn ↦ Or.inr ⟨hn, h⟩),
    fun h ↦ h.elim atoms_subset_of_satisfies And.right⟩

/-- A pointed Kripke lattice structure $(KL, w_X)$ satisfies neither $\varphi$ nor $\neg \varphi$
if and only if $\varphi$ contains atoms outside $X$. -/
theorem not_satisfies_and_not_satisfies_neg_iff {KL : KripkeLattice.{u, v, w} Ag At}
    {u : LatticeWorld KL.base} {φ : MultiModal.Formula Ag At} :
    (¬ KL.Satisfies u φ ∧ ¬ KL.Satisfies u (.neg φ)) ↔ ¬ φ.atoms ⊆ u.2 := by
  rw [← not_or, ← definedAt_iff_satisfies_or_neg, definedAt_iff_atoms_subset]

/-- Under serial accessibility relations, satisfaction of $\varphi$ at $(w, X)$ depends only on
the base world $w$ across all vocabularies $X, Y \subseteq At$ containing $At(\varphi)$. -/
theorem satisfies_vocab_congr {KL : KripkeLattice.{u, v, w} Ag At} (hser : KL.HasSerialRel)
    (w : KL.base.World) {X Y : Set At} {φ : MultiModal.Formula Ag At}
    (hX : φ.atoms ⊆ X) (hY : φ.atoms ⊆ Y) :
    KL.Satisfies (w, X) φ ↔ KL.Satisfies (w, Y) φ := by
  induction φ generalizing w X Y with
  | bot => simp
  | var p =>
    rw [MultiModal.Formula.atoms_var, Set.singleton_subset_iff] at hX hY
    simp [hX, hY]
  | neg ψ ih =>
    rw [MultiModal.Formula.atoms_neg] at hX hY
    rw [satisfies_neg, satisfies_neg, ih w hX hY]
    exact ⟨fun ⟨hn, _⟩ ↦ ⟨hn, hY⟩, fun ⟨hn, _⟩ ↦ ⟨hn, hX⟩⟩
  | and ψ χ ih₁ ih₂ =>
    rw [MultiModal.Formula.atoms_and, Set.union_subset_iff] at hX hY
    rw [satisfies_and, satisfies_and, ih₁ w hX.1 hY.1, ih₂ w hX.2 hY.2]
  | box a ψ ih =>
    rw [MultiModal.Formula.atoms_box] at hX hY
    rw [satisfies_box, satisfies_box]
    let Z : Set At := (KL.awareMap a (w, Set.univ)).2
    have hawX : KL.awareMap a (w, X) = (w, X ∩ Z) :=
      (KL.isAwarenessMap a).apply_eq_inter_univ w X
    have hawY : KL.awareMap a (w, Y) = (w, Y ∩ Z) :=
      (KL.isAwarenessMap a).apply_eq_inter_univ w Y
    rw [hawX, hawY]
    by_cases hZ : ψ.atoms ⊆ Z
    · have hXZ : ψ.atoms ⊆ X ∩ Z := Set.subset_inter hX hZ
      have hYZ : ψ.atoms ⊆ Y ∩ Z := Set.subset_inter hY hZ
      refine ⟨fun ⟨hall, _⟩ ↦ ⟨fun v hv ↦ ?_, hY⟩, fun ⟨hall, _⟩ ↦ ⟨fun v hv ↦ ?_, hX⟩⟩
      · rcases mem_latticeInfoCell_iff.mp hv with ⟨hv₂, hrel⟩
        have hv_eq : v = (v.1, Y ∩ Z) := Prod.ext rfl hv₂
        rw [hv_eq, ← ih v.1 hXZ hYZ]
        exact hall (v.1, X ∩ Z) (mem_latticeInfoCell_iff.mpr ⟨rfl, hrel⟩)
      · rcases mem_latticeInfoCell_iff.mp hv with ⟨hv₂, hrel⟩
        have hv_eq : v = (v.1, X ∩ Z) := Prod.ext rfl hv₂
        rw [hv_eq, ih v.1 hXZ hYZ]
        exact hall (v.1, Y ∩ Z) (mem_latticeInfoCell_iff.mpr ⟨rfl, hrel⟩)
    · obtain ⟨v₀, hv₀⟩ := KripkeFor.hasSerialRel_iff.mp (hasSerialRel_iff.mp hser) a w
      have hrel₀ : (w, v₀) ∈ KL.base.rel a := KripkeFor.mem_infoCell_iff.mp hv₀
      refine ⟨fun ⟨hall, _⟩ ↦ False.elim (hZ ?_), fun ⟨hall, _⟩ ↦ False.elim (hZ ?_)⟩
      · have hsat := hall (v₀, X ∩ Z) (mem_latticeInfoCell_iff.mpr ⟨rfl, hrel₀⟩)
        exact (atoms_subset_of_satisfies hsat).trans Set.inter_subset_right
      · have hsat := hall (v₀, Y ∩ Z) (mem_latticeInfoCell_iff.mpr ⟨rfl, hrel₀⟩)
        exact (atoms_subset_of_satisfies hsat).trans Set.inter_subset_right

/-- Under equivalence accessibility relations, Modica-Rustichini awareness $A_a \varphi$ holds at
$u$ iff $At(\varphi) \subseteq (\pi_a(u)).2$. -/
theorem satisfies_aware_iff_of_hasEquivRel {KL : KripkeLattice.{u, v, w} Ag At}
    (hEq : KL.HasEquivRel) (u : LatticeWorld KL.base) (a : Ag)
    (φ : MultiModal.Formula Ag At) :
    KL.Satisfies u (φ.aware a) ↔ φ.atoms ⊆ (KL.awareMap a u).2 := by
  have hBaseEq : KL.base.HasEquivRel := hasEquivRel_iff.mp hEq
  have hself : KL.awareMap a u ∈ latticeInfoCell KL.base a (KL.awareMap a u) :=
    hBaseEq.hasReflRel.self_mem_latticeInfoCell a (KL.awareMap a u)
  rw [MultiModal.Formula.aware_def, satisfies_or]
  simp only [MultiModal.Formula.atoms_box, MultiModal.Formula.atoms_neg, Set.union_self]
  constructor
  · rintro ⟨h | h, _⟩
    · exact atoms_subset_of_satisfies ((satisfies_box KL u a φ).mp h |>.1 _ hself)
    · have hsat := (satisfies_box KL u a (.neg (.box a φ))).mp h |>.1 _ hself
      simpa using atoms_subset_of_satisfies hsat
  · intro hsub
    have hu_sub : φ.atoms ⊆ u.2 := hsub.trans (KL.awareMap_snd_subset a u)
    refine ⟨?_, hu_sub⟩
    by_cases hbox : KL.Satisfies u (.box a φ)
    · exact Or.inl hbox
    · right
      rw [satisfies_box] at hbox ⊢
      have hex : ∃ v₀ ∈ latticeInfoCell KL.base a (KL.awareMap a u), ¬ KL.Satisfies v₀ φ := by
        by_contra hall
        push Not at hall
        exact hbox ⟨hall, hu_sub⟩
      obtain ⟨v₀, hv₀, hnv₀⟩ := hex
      refine ⟨fun v hv ↦ ?_, by simpa using hu_sub⟩
      rw [satisfies_neg, satisfies_box, MultiModal.Formula.atoms_box]
      have hv_snd : v.2 = (KL.awareMap a u).2 := (mem_latticeInfoCell_iff.mp hv).1
      have hv_fix : KL.awareMap a v = v := KL.awareMap_eq_self_of_mem_infoCell hv
      have hv_cell : latticeInfoCell KL.base a v = latticeInfoCell KL.base a (KL.awareMap a u) :=
        hBaseEq.latticeInfoCell_eq_of_mem hv
      exact ⟨fun ⟨hall, _⟩ ↦ hnv₀ (hall v₀ (hv_fix.symm ▸ hv_cell ▸ hv₀)), hv_snd ▸ hsub⟩

/-- Under equivalence accessibility relations, unawareness $U_a \varphi := \neg A_a \varphi$ holds
at $u$ iff $At(\varphi) \subseteq u.2$ and $At(\varphi) \not\subseteq (\pi_a(u)).2$. -/
theorem satisfies_unaware_iff_of_hasEquivRel {KL : KripkeLattice.{u, v, w} Ag At}
    (hEq : KL.HasEquivRel) (u : LatticeWorld KL.base) (a : Ag)
    (φ : MultiModal.Formula Ag At) :
    KL.Satisfies u (φ.unaware a) ↔ φ.atoms ⊆ u.2 ∧ ¬ φ.atoms ⊆ (KL.awareMap a u).2 := by
  rw [MultiModal.Formula.unaware_def, satisfies_neg, MultiModal.Formula.atoms_aware,
    satisfies_aware_iff_of_hasEquivRel hEq, and_comm]

/-- Three-valued validity of $\varphi$ in a single Kripke lattice structure `KL`: $\varphi$ holds
at every tagged world where it has a defined truth value. -/
def ValidInLattice (KL : KripkeLattice.{u, v, w} Ag At) (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ u : LatticeWorld KL.base, KL.DefinedAt u φ → KL.Satisfies u φ

theorem validInLattice_def (KL : KripkeLattice.{u, v, w} Ag At) (φ : MultiModal.Formula Ag At) :
    KL.ValidInLattice φ = ∀ u : LatticeWorld KL.base, KL.DefinedAt u φ → KL.Satisfies u φ := by
  rfl

@[simp, grind =] theorem validInLattice_iff {KL : KripkeLattice.{u, v, w} Ag At}
    {φ : MultiModal.Formula Ag At} :
    KL.ValidInLattice φ ↔ ∀ u : LatticeWorld KL.base, KL.DefinedAt u φ → KL.Satisfies u φ :=
  Iff.rfl

end KripkeLattice

/-- Three-valued validity of $\varphi$ over the class $\boldsymbol{KLM}_{EQ}$ of Kripke lattice
structures with equivalence accessibility relations in universe `w`. -/
def ValidOnKLMEq {Ag : Type u} {At : Type v} (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ (KL : KripkeLattice.{u, v, w} Ag At), KL.HasEquivRel → KL.ValidInLattice φ

theorem validOnKLMEq_def {Ag : Type u} {At : Type v} (φ : MultiModal.Formula Ag At) :
    ValidOnKLMEq.{u, v, w} φ =
      ∀ (KL : KripkeLattice.{u, v, w} Ag At), KL.HasEquivRel → KL.ValidInLattice φ := by
  rfl

@[simp, grind =] theorem validOnKLMEq_iff {Ag : Type u} {At : Type v}
    {φ : MultiModal.Formula Ag At} :
    ValidOnKLMEq.{u, v, w} φ ↔
      ∀ (KL : KripkeLattice.{u, v, w} Ag At), KL.HasEquivRel → KL.ValidInLattice φ :=
  Iff.rfl

/-- Three-valued semantic consequence $\Gamma \Vdash_{\boldsymbol{KLM}_{EQ}} \varphi$ across all
Kripke lattice structures with equivalence accessibility relations in universe `w`. -/
def KLMEqEntails {Ag : Type u} {At : Type v} (Γ : Set (MultiModal.Formula Ag At))
    (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ (KL : KripkeLattice.{u, v, w} Ag At), KL.HasEquivRel →
    ∀ u : LatticeWorld KL.base, (∀ ψ ∈ Γ, KL.Satisfies u ψ) →
      KL.DefinedAt u φ → KL.Satisfies u φ

theorem klmEqEntails_def {Ag : Type u} {At : Type v} (Γ : Set (MultiModal.Formula Ag At))
    (φ : MultiModal.Formula Ag At) :
    KLMEqEntails.{u, v, w} Γ φ =
      ∀ (KL : KripkeLattice.{u, v, w} Ag At), KL.HasEquivRel →
        ∀ u : LatticeWorld KL.base, (∀ ψ ∈ Γ, KL.Satisfies u ψ) →
          KL.DefinedAt u φ → KL.Satisfies u φ := by
  rfl

@[simp, grind =] theorem klmEqEntails_iff {Ag : Type u} {At : Type v}
    {Γ : Set (MultiModal.Formula Ag At)} {φ : MultiModal.Formula Ag At} :
    KLMEqEntails.{u, v, w} Γ φ ↔
      ∀ (KL : KripkeLattice.{u, v, w} Ag At), KL.HasEquivRel →
        ∀ u : LatticeWorld KL.base, (∀ ψ ∈ Γ, KL.Satisfies u ψ) →
          KL.DefinedAt u φ → KL.Satisfies u φ :=
  Iff.rfl

/-! ### Section 5.3: Equivalence of HMS Structures and Kripke Lattice Structures -/

section ModelEquivalence

variable {Ag : Type u} {At : Type v}

private lemma lTransform_hasSerialRel (M : Unawareness.Structure.{u, v, w} Ag At) :
    (lTransform M).HasSerialRel :=
  KripkeLattice.hasSerialRel_iff.mpr (lTransformBase_hasReflRel M).hasSerialRel

private lemma hms_satisfies_top_iff_lTransform_univ (M : Unawareness.Structure.{u, v, w} Ag At)
    (φ : MultiModal.Formula Ag At) (u : (⊤ : M.Space)) :
    M.Satisfies (u : M.World) φ ↔ (lTransform M).Satisfies (u, Set.univ) φ := by
  have hser : (lTransform M).HasSerialRel := lTransform_hasSerialRel M
  induction φ generalizing u with
  | bot => simp
  | var p =>
    rw [M.satisfies_var, KripkeLattice.satisfies_var, lTransformBase_valAt,
      mem_lTransformVal_iff]
    simp
  | neg ψ ih =>
    have hsp : M.spaceOf (u : M.World) = ⊤ := M.spaceOf_coe u
    rw [M.satisfies_neg, KripkeLattice.satisfies_neg, hsp, M.definedAtoms_top]
    exact ⟨fun ⟨_, hn⟩ ↦ ⟨hn ∘ (ih u).mpr, Set.subset_univ _⟩,
      fun ⟨hn, _⟩ ↦ ⟨Set.subset_univ _, hn ∘ (ih u).mp⟩⟩
  | and ψ χ ih₁ ih₂ =>
    rw [M.satisfies_and, KripkeLattice.satisfies_and]
    exact and_congr (ih₁ u) (ih₂ u)
  | box a ψ ih =>
    rw [M.satisfies_box, KripkeLattice.satisfies_box]
    let Y : Set At := M.definedAtoms (M.possSpace a (u : M.World) : Set M.World)
    have haw : (lTransform M).awareMap a (u, Set.univ) = (u, Y) := by
      rw [lTransform_awareMap, lTransformAwareMap_apply_eq, Set.univ_inter]
    rw [haw]
    constructor
    · intro hposs
      obtain ⟨z₀, hz₀⟩ := M.poss_nonempty a (u : M.World)
      have hz₀_sp : M.spaceOf z₀ = M.possSpace a (u : M.World) :=
        M.spaceOf_eq_iff.mpr (M.poss_subset_possSpace a (u : M.World) hz₀)
      have hψY : ψ.atoms ⊆ Y := by
        dsimp only [Y]
        rw [← hz₀_sp]
        exact M.atoms_subset_of_satisfies (hposs z₀ hz₀)
      refine ⟨fun v hv ↦ ?_, Set.subset_univ _⟩
      rcases mem_latticeInfoCell_iff.mp hv with ⟨hv₂, hrel⟩
      have hv_eq : v = (v.1, Y) := Prod.ext rfl hv₂
      have hproj_mem :
          (M.proj (le_top : M.possSpace a (u : M.World) ≤ ⊤) v.1 : M.World) ∈
            M.poss a (u : M.World) :=
        mem_lTransformRel_iff.mp hrel
      have hsat_v1 : M.Satisfies (v.1 : M.World) ψ :=
        (M.satisfies_proj_iff (le_top : M.possSpace a (u : M.World) ≤ ⊤) v.1 hψY).mp
          (hposs _ hproj_mem)
      rw [hv_eq, ← KripkeLattice.satisfies_vocab_congr hser v.1 (Set.subset_univ _) hψY]
      exact (ih v.1).mp hsat_v1
    · rintro ⟨hall, _⟩ z hz
      have hu_self : (u, Y) ∈ latticeInfoCell (lTransformBase M) a (u, Y) :=
        (lTransformBase_hasReflRel M).self_mem_latticeInfoCell a (u, Y)
      have hψY : ψ.atoms ⊆ Y :=
        KripkeLattice.atoms_subset_of_satisfies (hall (u, Y) hu_self)
      let t : (⊤ : M.Space) := liftTop M z
      have hrel : (u, t) ∈ lTransformRel M a := liftTop_mem_lTransformRel hz
      have hsat_tY : (lTransform M).Satisfies (t, Y) ψ :=
        hall (t, Y) (mem_latticeInfoCell_iff.mpr ⟨rfl, hrel⟩)
      have hsat_t : M.Satisfies (t : M.World) ψ :=
        (ih t).mpr ((KripkeLattice.satisfies_vocab_congr hser t hψY (Set.subset_univ _)).mp
          hsat_tY)
      have hz_sp : M.spaceOf z = M.possSpace a (u : M.World) :=
        M.spaceOf_eq_iff.mpr (M.poss_subset_possSpace a (u : M.World) hz)
      have hψz : ψ.atoms ⊆ M.definedAtoms (M.spaceOf z : Set M.World) := by
        rw [hz_sp]
        exact hψY
      have hsat_proj : M.Satisfies (M.proj (le_top : M.spaceOf z ≤ ⊤) t : M.World) ψ :=
        (M.satisfies_proj_iff (le_top : M.spaceOf z ≤ ⊤) t hψz).mpr hsat_t
      rwa [proj_liftTop M z] at hsat_proj

/-- Satisfaction equivalence between any HMS unawareness structure `M` and its $L$-transform
`lTransform M`: for every formula $\varphi$, every state $w \in \Omega_{\mathsf{M}}$, and every
corresponding tagged world $v \in \ell(w)$, $\mathsf{M}, w \models \varphi$ iff
$L(\mathsf{M}), v \Vdash \varphi$. -/
theorem hms_satisfies_iff_lTransform_satisfies (M : Unawareness.Structure.{u, v, w} Ag At)
    (φ : MultiModal.Formula Ag At) (w : M.World) {v : LatticeWorld (lTransformBase M)}
    (hv : v ∈ stateCorr M w) :
    M.Satisfies w φ ↔ (lTransform M).Satisfies v φ := by
  rcases mem_stateCorr_iff.mp hv with ⟨hv₂, hproj⟩
  by_cases hφ : φ.atoms ⊆ v.2
  · have hφw : φ.atoms ⊆ M.definedAtoms (M.spaceOf w : Set M.World) := hv₂ ▸ hφ
    have h₁ : M.Satisfies w φ ↔ M.Satisfies (v.1 : M.World) φ := by
      rw [← hproj]
      exact M.satisfies_proj_iff (le_top : M.spaceOf w ≤ ⊤) v.1 hφw
    have h₂ : (lTransform M).Satisfies (v.1, Set.univ) φ ↔ (lTransform M).Satisfies v φ := by
      conv_rhs => rw [← Prod.mk.eta (p := v)]
      exact KripkeLattice.satisfies_vocab_congr (lTransform_hasSerialRel M) v.1
        (Set.subset_univ _) hφ
    exact h₁.trans ((hms_satisfies_top_iff_lTransform_univ M φ v.1).trans h₂)
  · exact iff_of_false
      (fun hsat ↦ hφ (hv₂.symm ▸ M.atoms_subset_of_satisfies hsat))
      (fun hsat ↦ hφ (KripkeLattice.atoms_subset_of_satisfies hsat))

/-- Satisfaction characterization for the alternating unravelling Kripke lattice `unravelKLM M`
over any vocabulary $X \subseteq At(S(\gamma.\mathrm{curr}))$. -/
theorem hms_satisfies_iff_unravelKLM_satisfies (M : Unawareness.Structure.{u, v, w} Ag At)
    (φ : MultiModal.Formula Ag At) (γ : UnravelWorld M) {X : Set At}
    (hX : X ⊆ M.definedAtoms (M.spaceOf γ.curr : Set M.World)) :
    (unravelKLM M).Satisfies (γ, X) φ ↔ φ.atoms ⊆ X ∧ M.Satisfies γ.curr φ := by
  induction φ generalizing γ X with
  | bot => simp
  | var p =>
    rw [KripkeLattice.satisfies_var, unravelBase_valAt, MultiModal.Formula.atoms_var,
      Set.singleton_subset_iff, M.satisfies_var]
    exact ⟨fun ⟨hval, hpX⟩ ↦ ⟨hpX, (mem_unravelVal_iff_of_mem_definedAtoms (hX hpX)).mp hval⟩,
      fun ⟨hpX, hval⟩ ↦ ⟨(mem_unravelVal_iff_of_mem_definedAtoms (hX hpX)).mpr hval, hpX⟩⟩
  | neg ψ ih =>
    rw [KripkeLattice.satisfies_neg, MultiModal.Formula.atoms_neg, ih γ hX, M.satisfies_neg]
    exact ⟨fun ⟨hn, hsub⟩ ↦ ⟨hsub, hsub.trans hX, fun hs ↦ hn ⟨hsub, hs⟩⟩,
      fun ⟨hsub, _, hns⟩ ↦ ⟨fun ⟨_, hs⟩ ↦ hns hs, hsub⟩⟩
  | and ψ χ ih₁ ih₂ =>
    rw [KripkeLattice.satisfies_and, MultiModal.Formula.atoms_and, Set.union_subset_iff,
      M.satisfies_and, ih₁ γ hX, ih₂ γ hX]
    exact ⟨fun ⟨⟨h₁, s₁⟩, ⟨h₂, s₂⟩⟩ ↦ ⟨⟨h₁, h₂⟩, s₁, s₂⟩,
      fun ⟨⟨h₁, h₂⟩, s₁, s₂⟩ ↦ ⟨⟨h₁, s₁⟩, ⟨h₂, s₂⟩⟩⟩
  | box a ψ ih =>
    rw [KripkeLattice.satisfies_box, MultiModal.Formula.atoms_box, M.satisfies_box]
    let Y : Set At := X ∩ M.definedAtoms (M.possSpace a γ.curr : Set M.World)
    have haw : (unravelKLM M).awareMap a (γ, X) = (γ, Y) := unravelAwareMap_apply M a γ X
    rw [haw]
    have hY_sub : ∀ {δ : UnravelWorld M},
        UnravelWorld.anchor a γ = UnravelWorld.anchor a δ →
          Y ⊆ M.definedAtoms (M.spaceOf δ.curr : Set M.World) := by
      intro δ hanch
      have hps : M.possSpace a γ.curr = M.possSpace a δ.curr := by
        rw [UnravelWorld.possSpace_curr_eq_possSpace_anchor a γ,
          UnravelWorld.possSpace_curr_eq_possSpace_anchor a δ, hanch]
      exact Set.inter_subset_right.trans
        (hps ▸ M.definedAtoms_mono_space (M.possSpace_le_spaceOf a δ.curr))
    constructor
    · rintro ⟨hall, hψX⟩
      refine ⟨hψX, fun z hz ↦ ?_⟩
      have hz_anch : z ∈ M.poss a (UnravelWorld.anchor a γ).curr :=
        UnravelWorld.poss_curr_eq_poss_anchor a γ ▸ hz
      let δ := UnravelWorld.stepChild (UnravelWorld.anchor a γ) a
        (UnravelWorld.anchor_headAgent_ne a γ) z hz_anch
      have hmem : (δ, Y) ∈ latticeInfoCell (unravelBase M) a (γ, Y) :=
        stepChild_mem_latticeInfoCell M a γ Y z hz_anch
      have hanch : UnravelWorld.anchor a γ = UnravelWorld.anchor a δ :=
        (UnravelWorld.anchor_stepChild _ _ _ _ _).symm
      have hsat := ((ih δ (hY_sub hanch)).mp (hall (δ, Y) hmem)).2
      rwa [UnravelWorld.curr_stepChild] at hsat
    · rintro ⟨hψX, hposs⟩
      obtain ⟨z₀, hz₀⟩ := M.poss_nonempty a γ.curr
      have hz₀_sp : M.spaceOf z₀ = M.possSpace a γ.curr :=
        M.spaceOf_eq_iff.mpr (M.poss_subset_possSpace a γ.curr hz₀)
      have hψ_poss : ψ.atoms ⊆ M.definedAtoms (M.possSpace a γ.curr : Set M.World) :=
        hz₀_sp ▸ M.atoms_subset_of_satisfies (hposs z₀ hz₀)
      have hψY : ψ.atoms ⊆ Y := Set.subset_inter hψX hψ_poss
      refine ⟨fun v hv ↦ ?_, hψX⟩
      rcases mem_latticeInfoCell_iff.mp hv with ⟨hv₂, hrel⟩
      have hanch : UnravelWorld.anchor a γ = UnravelWorld.anchor a v.1 :=
        mem_unravelRel_iff.mp hrel
      have hv_eq : v = (v.1, Y) := Prod.ext rfl hv₂
      rw [hv_eq, ih v.1 (hY_sub hanch)]
      refine ⟨hψY, ?_⟩
      rcases UnravelWorld.eq_anchor_or_curr_mem_poss a v.1 with hv_anch | hv_mem
      · let γ₀ := UnravelWorld.anchor a γ
        have hv_curr : v.1.curr = γ₀.curr := congrArg UnravelWorld.curr (hv_anch.trans hanch.symm)
        let w' := M.proj (M.possSpace_le_spaceOf a γ₀.curr) ⟨γ₀.curr, M.mem_spaceOf γ₀.curr⟩
        have hw'_mem : (w' : M.World) ∈ M.poss a γ.curr := by
          rw [UnravelWorld.poss_curr_eq_poss_anchor a γ]
          exact M.mem_poss_proj_self a γ₀.curr
        have hψ_γ₀ : ψ.atoms ⊆ M.definedAtoms (M.possSpace a γ₀.curr : Set M.World) := by
          rwa [← UnravelWorld.possSpace_curr_eq_possSpace_anchor a γ]
        rw [hv_curr]
        exact (M.satisfies_proj_iff (M.possSpace_le_spaceOf a γ₀.curr)
          ⟨γ₀.curr, M.mem_spaceOf γ₀.curr⟩ hψ_γ₀).mp (hposs w' hw'_mem)
      · exact hposs v.1.curr (UnravelWorld.poss_curr_eq_poss_anchor a γ ▸ hanch.symm ▸ hv_mem)

/-- At the root world `(UnravelWorld.rootWorld M w, At(S(w)))`, satisfaction in `unravelKLM M`
coincides with satisfaction in `M` at `w`. -/
theorem hms_satisfies_iff_unravelKLM_rootWorld (M : Unawareness.Structure.{u, v, w} Ag At)
    (φ : MultiModal.Formula Ag At) (w : M.World) :
    M.Satisfies w φ ↔
      (unravelKLM M).Satisfies
        (UnravelWorld.rootWorld M w, M.definedAtoms (M.spaceOf w : Set M.World)) φ := by
  have hiff := hms_satisfies_iff_unravelKLM_satisfies M φ (UnravelWorld.rootWorld M w)
    (X := M.definedAtoms (M.spaceOf w : Set M.World)) (by simp)
  rw [UnravelWorld.curr_rootWorld] at hiff
  rw [hiff]
  exact ⟨fun h ↦ ⟨M.atoms_subset_of_satisfies h, h⟩, And.right⟩

/-- Satisfaction equivalence between any Kripke lattice structure `KL` with equivalence
accessibility relations and its $H$-transform `hTransform KL hEq`: for all formulas $\varphi$ and
tagged worlds $u \in \Omega_{\mathsf{K}}$, $\mathsf{K}, u \Vdash \varphi$ iff
$H(\mathsf{K}), u \models \varphi$. -/
theorem klm_satisfies_iff_hTransform_satisfies (KL : KripkeLattice.{u, v, w} Ag At)
    (hEq : KL.HasEquivRel) (φ : MultiModal.Formula Ag At) (u : LatticeWorld KL.base) :
    KL.Satisfies u φ ↔ (hTransform KL hEq).Satisfies u φ := by
  have hBaseEq : KL.base.HasEquivRel := KripkeLattice.hasEquivRel_iff.mp hEq
  induction φ generalizing u with
  | bot => simp
  | var p =>
    rw [KripkeLattice.satisfies_var, (hTransform KL hEq).satisfies_var, mem_hTransform_val_iff,
      and_comm]
  | neg ψ ih =>
    rw [KripkeLattice.satisfies_neg, (hTransform KL hEq).satisfies_neg,
      hTransform_definedAtoms_spaceOf]
    exact (and_congr_left fun _ ↦ not_congr (ih u)).trans and_comm
  | and ψ χ ih₁ ih₂ =>
    rw [KripkeLattice.satisfies_and, (hTransform KL hEq).satisfies_and]
    exact and_congr (ih₁ u) (ih₂ u)
  | box a ψ ih =>
    rw [KripkeLattice.satisfies_box, (hTransform KL hEq).satisfies_box, hTransform_poss,
      hTransformPoss_def]
    constructor
    · exact fun ⟨hall, _⟩ v hv ↦ (ih v).mp (hall v hv)
    · intro hall
      have hhall' : ∀ v ∈ latticeInfoCell KL.base a (KL.awareMap a u), KL.Satisfies v ψ :=
        fun v hv ↦ (ih v).mpr (hall v hv)
      have hself : KL.awareMap a u ∈ latticeInfoCell KL.base a (KL.awareMap a u) :=
        hBaseEq.hasReflRel.self_mem_latticeInfoCell a (KL.awareMap a u)
      exact ⟨hhall', (KripkeLattice.atoms_subset_of_satisfies (hhall' _ hself)).trans
        (KL.awareMap_snd_subset a u)⟩

/-- Raw HMS-style satisfaction on an arbitrary Kripke lattice structure `KL` defined directly from
`hTransformPoss KL` and `hTransformValCarrier KL`, without assuming `KL.HasEquivRel`. -/
def hTransformRawSatisfies (KL : KripkeLattice.{u, v, w} Ag At) :
    LatticeWorld KL.base → MultiModal.Formula Ag At → Prop
  | _, .bot => False
  | u, .var p => u ∈ hTransformValCarrier KL p
  | u, .neg φ => φ.atoms ⊆ u.2 ∧ ¬ hTransformRawSatisfies KL u φ
  | u, .and φ ψ => hTransformRawSatisfies KL u φ ∧ hTransformRawSatisfies KL u ψ
  | u, .box a φ => ∀ v ∈ hTransformPoss KL a u, hTransformRawSatisfies KL v φ

theorem hTransformRawSatisfies_def (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base)
    (φ : MultiModal.Formula Ag At) :
    hTransformRawSatisfies KL u φ = match φ with
      | .bot => False
      | .var p => u ∈ hTransformValCarrier KL p
      | .neg ψ => ψ.atoms ⊆ u.2 ∧ ¬ hTransformRawSatisfies KL u ψ
      | .and ψ χ => hTransformRawSatisfies KL u ψ ∧ hTransformRawSatisfies KL u χ
      | .box a ψ => ∀ v ∈ hTransformPoss KL a u, hTransformRawSatisfies KL v ψ := by
  cases φ <;> rfl

@[simp] theorem hTransformRawSatisfies_bot (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) : ¬ hTransformRawSatisfies KL u .bot :=
  id

@[simp, grind =] theorem hTransformRawSatisfies_var (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (p : At) :
    hTransformRawSatisfies KL u (.var p) ↔ u ∈ hTransformValCarrier KL p :=
  Iff.rfl

@[simp, grind =] theorem hTransformRawSatisfies_neg (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (φ : MultiModal.Formula Ag At) :
    hTransformRawSatisfies KL u (.neg φ) ↔ φ.atoms ⊆ u.2 ∧ ¬ hTransformRawSatisfies KL u φ :=
  Iff.rfl

@[simp, grind =] theorem hTransformRawSatisfies_and (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (φ ψ : MultiModal.Formula Ag At) :
    hTransformRawSatisfies KL u (.and φ ψ) ↔
      hTransformRawSatisfies KL u φ ∧ hTransformRawSatisfies KL u ψ :=
  Iff.rfl

@[simp, grind =] theorem hTransformRawSatisfies_box (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (a : Ag) (φ : MultiModal.Formula Ag At) :
    hTransformRawSatisfies KL u (.box a φ) ↔
      ∀ v ∈ hTransformPoss KL a u, hTransformRawSatisfies KL v φ :=
  Iff.rfl

/-- Raw three-valued definedness predicate associated to `hTransformRawSatisfies`. -/
def hTransformRawDefinedAt (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base)
    (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ p ∈ φ.atoms, hTransformRawSatisfies KL u (.var p) ∨
    hTransformRawSatisfies KL u (.neg (.var p))

theorem hTransformRawDefinedAt_def (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base)
    (φ : MultiModal.Formula Ag At) :
    hTransformRawDefinedAt KL u φ =
      ∀ p ∈ φ.atoms, hTransformRawSatisfies KL u (.var p) ∨
        hTransformRawSatisfies KL u (.neg (.var p)) := by
  rfl

@[simp, grind =] theorem hTransformRawDefinedAt_iff_atoms_subset
    {KL : KripkeLattice.{u, v, w} Ag At} {u : LatticeWorld KL.base}
    {φ : MultiModal.Formula Ag At} :
    hTransformRawDefinedAt KL u φ ↔ φ.atoms ⊆ u.2 := by
  rw [hTransformRawDefinedAt_def, Set.subset_def]
  refine forall₂_congr fun p _ ↦ ?_
  rw [hTransformRawSatisfies_var, hTransformRawSatisfies_neg, hTransformRawSatisfies_var,
    mem_hTransformValCarrier_iff, MultiModal.Formula.atoms_var, Set.singleton_subset_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦
    (Classical.em (u.1 ∈ KL.base.valAt p)).elim (fun hv ↦ Or.inl ⟨hp, hv⟩)
      (fun hnv ↦ Or.inr ⟨hp, fun ⟨_, hv⟩ ↦ hnv hv⟩)⟩

/-- Whenever `KL.HasEquivRel` holds, `hTransformRawSatisfies` agrees identically with HMS
satisfaction `(hTransform KL hEq).Satisfies`. -/
theorem hTransformRawSatisfies_iff_hTransform_satisfies (KL : KripkeLattice.{u, v, w} Ag At)
    (hEq : KL.HasEquivRel) (u : LatticeWorld KL.base) (φ : MultiModal.Formula Ag At) :
    hTransformRawSatisfies KL u φ ↔ (hTransform KL hEq).Satisfies u φ := by
  induction φ generalizing u with
  | bot => simp
  | var p =>
    rw [hTransformRawSatisfies_var, mem_hTransformValCarrier_iff,
      (hTransform KL hEq).satisfies_var, mem_hTransform_val_iff]
  | neg ψ ih =>
    rw [hTransformRawSatisfies_neg, (hTransform KL hEq).satisfies_neg,
      hTransform_definedAtoms_spaceOf, ih u]
  | and ψ χ ih₁ ih₂ =>
    rw [hTransformRawSatisfies_and, (hTransform KL hEq).satisfies_and, ih₁ u, ih₂ u]
  | box a ψ ih =>
    rw [hTransformRawSatisfies_box, (hTransform KL hEq).satisfies_box, hTransform_poss]
    exact forall₂_congr fun v _ ↦ ih v

/-- Under serial accessibility relations (`KL.HasSerialRel`), Kripke lattice satisfaction
`KL.Satisfies` agrees with `hTransformRawSatisfies` for all formulas and tagged worlds. -/
theorem klm_satisfies_iff_hTransformRawSatisfies_of_hasSerialRel
    {KL : KripkeLattice.{u, v, w} Ag At} (hser : KL.HasSerialRel)
    (φ : MultiModal.Formula Ag At) (u : LatticeWorld KL.base) :
    KL.Satisfies u φ ↔ hTransformRawSatisfies KL u φ := by
  induction φ generalizing u with
  | bot => simp
  | var p =>
    rw [KripkeLattice.satisfies_var, hTransformRawSatisfies_var, mem_hTransformValCarrier_iff,
      and_comm]
  | neg ψ ih =>
    rw [KripkeLattice.satisfies_neg, hTransformRawSatisfies_neg, ih u, and_comm]
  | and ψ χ ih₁ ih₂ =>
    rw [KripkeLattice.satisfies_and, hTransformRawSatisfies_and, ih₁ u, ih₂ u]
  | box a ψ ih =>
    rw [KripkeLattice.satisfies_box, hTransformRawSatisfies_box, hTransformPoss_def]
    constructor
    · exact fun ⟨hall, _⟩ v hv ↦ (ih v).mp (hall v hv)
    · intro hall
      have hhall' : ∀ v ∈ latticeInfoCell KL.base a (KL.awareMap a u), KL.Satisfies v ψ :=
        fun v hv ↦ (ih v).mpr (hall v hv)
      obtain ⟨z₀, hz₀⟩ :=
        KripkeFor.hasSerialRel_iff.mp (KripkeLattice.hasSerialRel_iff.mp hser) a
          (KL.awareMap a u).1
      have hv₀ : (z₀, (KL.awareMap a u).2) ∈ latticeInfoCell KL.base a (KL.awareMap a u) :=
        mem_latticeInfoCell_iff.mpr ⟨rfl, KripkeFor.mem_infoCell_iff.mp hz₀⟩
      exact ⟨hhall', (KripkeLattice.atoms_subset_of_satisfies (hhall' _ hv₀)).trans
        (KL.awareMap_snd_subset a u)⟩

/-- On finite-agent, countable-atom carriers (`Ag = Fin 1`, `At = ℕ`), a Kripke lattice structure
with empty accessibility relation violates generalized reflexivity on `hTransformPoss` and
separates `hTransformRawSatisfies` from `KripkeLattice.Satisfies` on `K_0 p_0` at `(w, ∅)`. -/
theorem exists_klm_empty_rel_hTransform_counterexample :
    ∃ (KL : KripkeLattice.{0, 0, 0} (Fin 1) ℕ) (w : KL.base.World),
      KL.base.rel 0 = ∅ ∧
        hTransformPoss KL 0 (w, ∅) = ∅ ∧
        (w, (∅ : Set ℕ)) ∉
          spaceUpClosure (hTransformSpaces KL) hTransformProj (hTransformPoss KL 0 (w, ∅)) ∧
        hTransformRawSatisfies KL (w, ∅) (.box 0 (.var 0)) ∧
        ¬ KL.Satisfies (w, ∅) (.box 0 (.var 0)) := by
  let K : FullKripke.{0, 0, 0} (Fin 1) ℕ :=
    FullKripke.ofVal (W := Unit) (fun _ ↦ ∅) (fun _ ↦ ∅)
  let KL : KripkeLattice.{0, 0, 0} (Fin 1) ℕ :=
    ⟨K, fun _ ↦ id, fun a ↦ isAwarenessMap_id K a⟩
  let w : KL.base.World := ()
  have hposs : hTransformPoss KL 0 (w, ∅) = ∅ := by
    ext v
    rw [hTransformPoss_def, mem_latticeInfoCell_iff]
    exact ⟨fun ⟨_, hrel⟩ ↦ hrel, False.elim⟩
  refine ⟨KL, w, rfl, hposs, ?_, ?_, ?_⟩
  · rw [hposs, @mem_spaceUpClosure_iff _ _ (instCompleteLatticeHTransformSpaces KL)]
    rintro ⟨_, _, _, _, _, hmem⟩
    exact hmem
  · rw [hTransformRawSatisfies_box, hposs]
    intro _ hv
    exact False.elim hv
  · rw [KripkeLattice.satisfies_box, MultiModal.Formula.atoms_var, Set.singleton_subset_iff]
    exact fun ⟨_, hmem⟩ ↦ hmem

end ModelEquivalence

/-! ### Section 6: Abstract Three-Valued Semantics and Completeness of $\Lambda_{\mathrm{HMS}}$ -/

/-- Abstract three-valued semantics over `MultiModal.Formula Ag At` on a type `S` of semantic
structures, requiring falsity of `⊥` and the three-valued negation law characterizing definedness
of `φ` via atomic satisfaction of `p` or `¬ p` across `φ.atoms`. -/
class ThreeValuedSemantics (S : Type s) (Ag : outParam (Type u)) (At : outParam (Type v)) where
  /-- Carrier of evaluation worlds in a structure `M : S`. -/
  World : S → Type w
  /-- Three-valued formula satisfaction `M, x ⊨ φ`. -/
  Satisfies : ∀ M : S, World M → Set (MultiModal.Formula Ag At)
  /-- Falsum `⊥` is never satisfied at any world. -/
  not_satisfies_bot : ∀ (M : S) (x : World M),
    (MultiModal.Formula.bot : MultiModal.Formula Ag At) ∉ Satisfies M x
  /-- Three-valued negation law: `¬ φ` holds at `x` iff every atom in `φ.atoms` has a defined
  truth value at `x` and `φ` does not hold at `x`. -/
  satisfies_neg_iff : ∀ (M : S) (x : World M) (φ : MultiModal.Formula Ag At),
    .neg φ ∈ Satisfies M x ↔
      (∀ p ∈ φ.atoms, .var p ∈ Satisfies M x ∨ .neg (.var p) ∈ Satisfies M x) ∧
        φ ∉ Satisfies M x

/-- Three-valued semantics instance on HMS unawareness structures `Unawareness.Structure`. -/
instance instThreeValuedSemanticsHMSStructure {Ag : Type u} {At : Type v} :
    ThreeValuedSemantics.{max u v (w + 1), u, v, w}
      (Unawareness.Structure.{u, v, w} Ag At) Ag At where
  World M := M.World
  Satisfies M x := { φ | M.Satisfies x φ }
  not_satisfies_bot M x := M.satisfies_bot x
  satisfies_neg_iff M x φ := by
    change M.Satisfies x (.neg φ) ↔
      (∀ p ∈ φ.atoms, M.Satisfies x (.var p) ∨ M.Satisfies x (.neg (.var p))) ∧
        ¬ M.Satisfies x φ
    rw [M.satisfies_neg, ← M.definedAt_iff_atoms_subset, M.definedAt_def]

/-- Three-valued semantics instance on Kripke lattice structures `KripkeLattice`. -/
instance instThreeValuedSemanticsKripkeLattice {Ag : Type u} {At : Type v} :
    ThreeValuedSemantics.{max u v (w + 1), u, v, max v w}
      (KripkeLattice.{u, v, w} Ag At) Ag At where
  World KL := LatticeWorld KL.base
  Satisfies KL u := { φ | KL.Satisfies u φ }
  not_satisfies_bot KL u := KL.satisfies_bot u
  satisfies_neg_iff KL u φ := by
    change KL.Satisfies u (.neg φ) ↔
      (∀ p ∈ φ.atoms, KL.Satisfies u (.var p) ∨ KL.Satisfies u (.neg (.var p))) ∧
        ¬ KL.Satisfies u φ
    rw [KL.satisfies_neg, and_comm, ← KL.definedAt_iff_atoms_subset, KL.definedAt_def]

section ThreeValuedCompleteness

variable {Ag : Type u} {At : Type v}

@[simp] theorem threeValuedWorld_hms (M : Unawareness.Structure.{u, v, w} Ag At) :
    ThreeValuedSemantics.World M = M.World :=
  rfl

@[simp, grind =] theorem threeValuedSatisfies_hms_iff
    (M : Unawareness.Structure.{u, v, w} Ag At) (x : M.World)
    (φ : MultiModal.Formula Ag At) :
    φ ∈ ThreeValuedSemantics.Satisfies M x ↔ M.Satisfies x φ :=
  Iff.rfl

@[simp] theorem threeValuedWorld_klm (KL : KripkeLattice.{u, v, w} Ag At) :
    ThreeValuedSemantics.World KL = LatticeWorld KL.base :=
  rfl

@[simp, grind =] theorem threeValuedSatisfies_klm_iff
    (KL : KripkeLattice.{u, v, w} Ag At) (u : LatticeWorld KL.base)
    (φ : MultiModal.Formula Ag At) :
    φ ∈ ThreeValuedSemantics.Satisfies KL u ↔ KL.Satisfies u φ :=
  Iff.rfl

/-- Three-valued truth-value definedness of `φ` at world `x` of `M : S`: every atom in `φ.atoms`
satisfies either `p` or `¬ p` at `x`. -/
def ThreeValuedDefinedAt {S : Type s} [ThreeValuedSemantics.{s, u, v, w} S Ag At]
    (M : S) (x : ThreeValuedSemantics.World M) (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ p ∈ φ.atoms, .var p ∈ ThreeValuedSemantics.Satisfies M x ∨
    .neg (.var p) ∈ ThreeValuedSemantics.Satisfies M x

theorem threeValuedDefinedAt_def {S : Type s} [ThreeValuedSemantics.{s, u, v, w} S Ag At]
    (M : S) (x : ThreeValuedSemantics.World M) (φ : MultiModal.Formula Ag At) :
    ThreeValuedDefinedAt M x φ =
      ∀ p ∈ φ.atoms, .var p ∈ ThreeValuedSemantics.Satisfies M x ∨
        .neg (.var p) ∈ ThreeValuedSemantics.Satisfies M x := by
  rfl

@[simp, grind =] theorem threeValuedDefinedAt_iff {S : Type s}
    [ThreeValuedSemantics.{s, u, v, w} S Ag At] {M : S} {x : ThreeValuedSemantics.World M}
    {φ : MultiModal.Formula Ag At} :
    ThreeValuedDefinedAt M x φ ↔
      ∀ p ∈ φ.atoms, .var p ∈ ThreeValuedSemantics.Satisfies M x ∨
        .neg (.var p) ∈ ThreeValuedSemantics.Satisfies M x :=
  Iff.rfl

theorem threeValuedDefinedAt_bot {S : Type s}
    [ThreeValuedSemantics.{s, u, v, w} S Ag At] (M : S) (x : ThreeValuedSemantics.World M) :
    ThreeValuedDefinedAt M x .bot := by
  simp

theorem threeValuedDefinedAt_hms_iff (M : Unawareness.Structure.{u, v, w} Ag At) (x : M.World)
    (φ : MultiModal.Formula Ag At) :
    ThreeValuedDefinedAt M x φ ↔ M.DefinedAt x φ := by
  rw [threeValuedDefinedAt_iff, M.definedAt_def]
  rfl

theorem threeValuedDefinedAt_klm_iff (KL : KripkeLattice.{u, v, w} Ag At)
    (u : LatticeWorld KL.base) (φ : MultiModal.Formula Ag At) :
    ThreeValuedDefinedAt KL u φ ↔ KL.DefinedAt u φ := by
  rw [threeValuedDefinedAt_iff, KL.definedAt_def]
  rfl

/-- Three-valued validity of `φ` over an arbitrary class `C : Set S` of structures: for every
`M ∈ C` and every world `x` of `M` where `φ` has a defined truth value, `x` satisfies `φ`. -/
def ThreeValuedValid {S : Type s} [ThreeValuedSemantics.{s, u, v, w} S Ag At]
    (C : Set S) (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ M ∈ C, ∀ x : ThreeValuedSemantics.World M,
    ThreeValuedDefinedAt M x φ → φ ∈ ThreeValuedSemantics.Satisfies M x

theorem threeValuedValid_def {S : Type s} [ThreeValuedSemantics.{s, u, v, w} S Ag At]
    (C : Set S) (φ : MultiModal.Formula Ag At) :
    ThreeValuedValid C φ =
      ∀ M ∈ C, ∀ x : ThreeValuedSemantics.World M,
        ThreeValuedDefinedAt M x φ → φ ∈ ThreeValuedSemantics.Satisfies M x := by
  rfl

@[simp, grind =] theorem threeValuedValid_iff {S : Type s}
    [ThreeValuedSemantics.{s, u, v, w} S Ag At] {C : Set S} {φ : MultiModal.Formula Ag At} :
    ThreeValuedValid C φ ↔
      ∀ M ∈ C, ∀ x : ThreeValuedSemantics.World M,
        ThreeValuedDefinedAt M x φ → φ ∈ ThreeValuedSemantics.Satisfies M x :=
  Iff.rfl

/-- `ThreeValuedValid` on all HMS structures coincides with `Unawareness.ValidOnAll`. -/
theorem threeValuedValid_univ_hms_iff (φ : MultiModal.Formula Ag At) :
    ThreeValuedValid (Set.univ : Set (Unawareness.Structure.{u, v, w} Ag At)) φ ↔
      Unawareness.ValidOnAll.{u, v, w} φ := by
  rw [threeValuedValid_def, Unawareness.validOnAll_iff]
  exact ⟨fun h M ↦ M.validInStructure_iff.mpr fun x hx ↦
      h M trivial x ((threeValuedDefinedAt_hms_iff M x φ).mpr hx),
    fun h M _ x hx ↦
      (M.validInStructure_iff.mp (h M)) x ((threeValuedDefinedAt_hms_iff M x φ).mp hx)⟩

/-- `ThreeValuedValid` on `{KL | KL.HasEquivRel}` coincides with `ValidOnKLMEq`. -/
theorem threeValuedValid_klmEq_iff (φ : MultiModal.Formula Ag At) :
    ThreeValuedValid { KL : KripkeLattice.{u, v, w} Ag At | KL.HasEquivRel } φ ↔
      ValidOnKLMEq.{u, v, w} φ := by
  rw [threeValuedValid_def, validOnKLMEq_iff]
  exact ⟨fun h KL hEq ↦ KL.validInLattice_iff.mpr fun u hu ↦
      h KL hEq u ((threeValuedDefinedAt_klm_iff KL u φ).mpr hu),
    fun h KL hEq u hu ↦
      (KL.validInLattice_iff.mp (h KL hEq)) u ((threeValuedDefinedAt_klm_iff KL u φ).mp hu)⟩

/-- Three-valued semantic consequence `Γ ⊨_C φ` over a class `C : Set S` of structures. -/
def ThreeValuedEntails {S : Type s} [ThreeValuedSemantics.{s, u, v, w} S Ag At]
    (C : Set S) (Γ : Set (MultiModal.Formula Ag At)) (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ M ∈ C, ∀ x : ThreeValuedSemantics.World M,
    (∀ ψ ∈ Γ, ψ ∈ ThreeValuedSemantics.Satisfies M x) →
      ThreeValuedDefinedAt M x φ → φ ∈ ThreeValuedSemantics.Satisfies M x

theorem threeValuedEntails_def {S : Type s} [ThreeValuedSemantics.{s, u, v, w} S Ag At]
    (C : Set S) (Γ : Set (MultiModal.Formula Ag At)) (φ : MultiModal.Formula Ag At) :
    ThreeValuedEntails C Γ φ =
      ∀ M ∈ C, ∀ x : ThreeValuedSemantics.World M,
        (∀ ψ ∈ Γ, ψ ∈ ThreeValuedSemantics.Satisfies M x) →
          ThreeValuedDefinedAt M x φ → φ ∈ ThreeValuedSemantics.Satisfies M x := by
  rfl

@[simp, grind =] theorem threeValuedEntails_iff {S : Type s}
    [ThreeValuedSemantics.{s, u, v, w} S Ag At] {C : Set S}
    {Γ : Set (MultiModal.Formula Ag At)} {φ : MultiModal.Formula Ag At} :
    ThreeValuedEntails C Γ φ ↔
      ∀ M ∈ C, ∀ x : ThreeValuedSemantics.World M,
        (∀ ψ ∈ Γ, ψ ∈ ThreeValuedSemantics.Satisfies M x) →
          ThreeValuedDefinedAt M x φ → φ ∈ ThreeValuedSemantics.Satisfies M x :=
  Iff.rfl

/-- `ThreeValuedEntails` on all HMS structures coincides with `Unawareness.HmsEntails`. -/
theorem threeValuedEntails_univ_hms_iff (Γ : Set (MultiModal.Formula Ag At))
    (φ : MultiModal.Formula Ag At) :
    ThreeValuedEntails (Set.univ : Set (Unawareness.Structure.{u, v, w} Ag At)) Γ φ ↔
      Unawareness.HmsEntails.{u, v, w} Γ φ := by
  rw [threeValuedEntails_def, Unawareness.hmsEntails_iff]
  exact ⟨fun h M x hΓ hx ↦ h M trivial x hΓ ((threeValuedDefinedAt_hms_iff M x φ).mpr hx),
    fun h M _ x hΓ hx ↦ h M x hΓ ((threeValuedDefinedAt_hms_iff M x φ).mp hx)⟩

/-- `ThreeValuedEntails` on `{KL | KL.HasEquivRel}` coincides with `KLMEqEntails`. -/
theorem threeValuedEntails_klmEq_iff (Γ : Set (MultiModal.Formula Ag At))
    (φ : MultiModal.Formula Ag At) :
    ThreeValuedEntails { KL : KripkeLattice.{u, v, w} Ag At | KL.HasEquivRel } Γ φ ↔
      KLMEqEntails.{u, v, w} Γ φ := by
  rw [threeValuedEntails_def, klmEqEntails_iff]
  exact ⟨fun h KL hEq u hΓ hu ↦ h KL hEq u hΓ ((threeValuedDefinedAt_klm_iff KL u φ).mpr hu),
    fun h KL hEq u hΓ hu ↦ h KL hEq u hΓ ((threeValuedDefinedAt_klm_iff KL u φ).mp hu)⟩

/-- Characterization of refutability of `⊥` from `Φ` in a class `C` of three-valued structures:
`Φ` fails to entail `⊥` over `C` iff `Φ` is jointly satisfiable at a world of some `M ∈ C`. -/
theorem not_threeValuedEntails_bot_iff {S : Type s}
    [ThreeValuedSemantics.{s, u, v, w} S Ag At] (C : Set S)
    (Φ : Set (MultiModal.Formula Ag At)) :
    ¬ ThreeValuedEntails C Φ .bot ↔
      ∃ M ∈ C, ∃ x : ThreeValuedSemantics.World M,
        ∀ φ ∈ Φ, φ ∈ ThreeValuedSemantics.Satisfies M x := by
  rw [threeValuedEntails_iff]
  push Not
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ exists_congr fun x ↦ ?_
  exact ⟨fun ⟨hΦ, _, _⟩ ↦ hΦ, fun hΦ ↦
    ⟨hΦ, threeValuedDefinedAt_bot M x, ThreeValuedSemantics.not_satisfies_bot M x⟩⟩

/-- Strong completeness of $\Lambda_{\mathrm{HMS}}$ with respect to a class `C : Set S` of
three-valued structures. -/
def ThreeValuedStronglyComplete {S : Type s} [ThreeValuedSemantics.{s, u, v, w} S Ag At]
    (C : Set S) : Prop :=
  ∀ (Γ : Set (MultiModal.Formula Ag At)) (φ : MultiModal.Formula Ag At),
    ThreeValuedEntails C Γ φ → Unawareness.HmsDerives Γ φ

theorem threeValuedStronglyComplete_def {S : Type s}
    [ThreeValuedSemantics.{s, u, v, w} S Ag At] (C : Set S) :
    ThreeValuedStronglyComplete C =
      ∀ (Γ : Set (MultiModal.Formula Ag At)) (φ : MultiModal.Formula Ag At),
        ThreeValuedEntails C Γ φ → Unawareness.HmsDerives Γ φ := by
  rfl

@[simp, grind =] theorem threeValuedStronglyComplete_iff {S : Type s}
    [ThreeValuedSemantics.{s, u, v, w} S Ag At] {C : Set S} :
    ThreeValuedStronglyComplete C ↔
      ∀ (Γ : Set (MultiModal.Formula Ag At)) (φ : MultiModal.Formula Ag At),
        ThreeValuedEntails C Γ φ → Unawareness.HmsDerives Γ φ :=
  Iff.rfl

private lemma propEval_conjList_iff (v : MultiModal.Formula Ag At → Prop)
    (l : List (MultiModal.Formula Ag At)) :
    (MultiModal.Formula.conjList l).propEval v ↔ ∀ ψ ∈ l, ψ.propEval v := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

private lemma hmsConsistent_insert_neg_of_not_hmsDerives
    {Γ : Set (MultiModal.Formula Ag At)} {φ : MultiModal.Formula Ag At}
    (hnd : ¬ Unawareness.HmsDerives Γ φ) :
    Unawareness.HmsConsistent (insert (.neg φ) Γ) := by
  classical
  rw [Unawareness.hmsConsistent_iff, Unawareness.hmsDerives_iff]
  rintro ⟨l, hl, hbot⟩
  let l' : List (MultiModal.Formula Ag At) := l.filter fun ψ ↦ decide (ψ ≠ .neg φ)
  have hl' : ∀ ψ ∈ l', ψ ∈ Γ := fun ψ hψ ↦ by
    rcases List.mem_filter.mp hψ with ⟨hmem, hne⟩
    exact (Set.mem_insert_iff.mp (hl ψ hmem)).resolve_left (of_decide_eq_true hne)
  have htaut : (((MultiModal.Formula.conjList l).imp .bot).imp
      ((MultiModal.Formula.conjList l').imp φ)).IsPropositionalTautology := fun v ↦ by
    simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_bot,
      propEval_conjList_iff]
    intro hnb hγ
    by_contra hnφ
    refine hnb fun ψ hψ ↦ ?_
    by_cases hEq : ψ = .neg φ
    · subst hEq
      rwa [MultiModal.Formula.propEval_neg]
    · exact hγ ψ (List.mem_filter.mpr ⟨hψ, decide_eq_true hEq⟩)
  exact hnd (Unawareness.hmsDerives_iff.mpr ⟨l', hl',
    Unawareness.mem_hmsLogic_iff.mpr
      (Unawareness.HmsProof.mp (Unawareness.HmsProof.tautology htaut)
        (Unawareness.mem_hmsLogic_iff.mp hbot))⟩)

/-- The logic $\Lambda_{\mathrm{HMS}}$ is strongly complete with respect to a class `C` of
three-valued semantic structures if and only if every $\Lambda_{\mathrm{HMS}}$-consistent set of
formulas is jointly satisfiable at a world of some structure in `C`. -/
theorem hmsLogic_stronglyComplete_iff_consistent_satisfiable {S : Type s}
    [ThreeValuedSemantics.{s, u, v, w} S Ag At] (C : Set S) :
    ThreeValuedStronglyComplete C ↔
      ∀ Φ : Set (MultiModal.Formula Ag At), Unawareness.HmsConsistent Φ →
        ∃ M ∈ C, ∃ x : ThreeValuedSemantics.World M,
          ∀ φ ∈ Φ, φ ∈ ThreeValuedSemantics.Satisfies M x := by
  constructor
  · intro hcomp Φ hcon
    refine (not_threeValuedEntails_bot_iff C Φ).mp fun hent ↦ ?_
    exact (Unawareness.hmsConsistent_iff.mp hcon) (hcomp Φ .bot hent)
  · intro hsat Γ φ hent
    by_contra hnd
    obtain ⟨M, hM, x, hx⟩ := hsat (insert (.neg φ) Γ)
      (hmsConsistent_insert_neg_of_not_hmsDerives hnd)
    have hneg : .neg φ ∈ ThreeValuedSemantics.Satisfies M x := hx (.neg φ) (Set.mem_insert _ _)
    rcases (ThreeValuedSemantics.satisfies_neg_iff M x φ).mp hneg with ⟨hdef, hnot⟩
    exact hnot (hent M hM x (fun ψ hψ ↦ hx ψ (Set.mem_insert_of_mem _ hψ)) hdef)

/-- Specialization of the consistency-satisfiability criterion to the class $\boldsymbol{M}$ of
all HMS unawareness structures. -/
theorem hmsLogic_stronglyComplete_hms_iff_consistent_satisfiable :
    (∀ (Γ : Set (MultiModal.Formula Ag At)) (φ : MultiModal.Formula Ag At),
      Unawareness.HmsEntails.{u, v, w} Γ φ → Unawareness.HmsDerives Γ φ) ↔
      ∀ Φ : Set (MultiModal.Formula Ag At), Unawareness.HmsConsistent Φ →
        ∃ (M : Unawareness.Structure.{u, v, w} Ag At) (x : M.World),
          ∀ φ ∈ Φ, M.Satisfies x φ := by
  have hiff := hmsLogic_stronglyComplete_iff_consistent_satisfiable
    (Set.univ : Set (Unawareness.Structure.{u, v, w} Ag At))
  rw [threeValuedStronglyComplete_iff] at hiff
  refine ⟨fun h Φ hΦ ↦ ?_, fun h Γ φ hent ↦
    hiff.mpr (fun Φ hΦ ↦ let ⟨M, x, hx⟩ := h Φ hΦ; ⟨M, trivial, x, hx⟩) Γ φ
      ((threeValuedEntails_univ_hms_iff Γ φ).mpr hent)⟩
  obtain ⟨M, _, x, hx⟩ := hiff.mp
    (fun Γ φ hent ↦ h Γ φ ((threeValuedEntails_univ_hms_iff Γ φ).mp hent)) Φ hΦ
  exact ⟨M, x, hx⟩

/-- Specialization of the consistency-satisfiability criterion to the class
$\boldsymbol{KLM}_{EQ}$ of Kripke lattice structures with equivalence accessibility relations. -/
theorem hmsLogic_stronglyComplete_klmEq_iff_consistent_satisfiable :
    (∀ (Γ : Set (MultiModal.Formula Ag At)) (φ : MultiModal.Formula Ag At),
      KLMEqEntails.{u, v, w} Γ φ → Unawareness.HmsDerives Γ φ) ↔
      ∀ Φ : Set (MultiModal.Formula Ag At), Unawareness.HmsConsistent Φ →
        ∃ (KL : KripkeLattice.{u, v, w} Ag At), KL.HasEquivRel ∧
          ∃ u : LatticeWorld KL.base, ∀ φ ∈ Φ, KL.Satisfies u φ := by
  have hiff := hmsLogic_stronglyComplete_iff_consistent_satisfiable
    { KL : KripkeLattice.{u, v, w} Ag At | KL.HasEquivRel }
  rw [threeValuedStronglyComplete_iff] at hiff
  refine ⟨fun h Φ hΦ ↦ ?_, fun h Γ φ hent ↦
    hiff.mpr (fun Φ hΦ ↦ h Φ hΦ) Γ φ ((threeValuedEntails_klmEq_iff Γ φ).mpr hent)⟩
  exact hiff.mp (fun Γ φ hent ↦ h Γ φ ((threeValuedEntails_klmEq_iff Γ φ).mp hent)) Φ hΦ

/-! ### Soundness and Strong Completeness of $\Lambda_{\mathrm{HMS}}$ over $\boldsymbol{M}$
and $\boldsymbol{KLM}_{EQ}$ -/

/-- Soundness and strong completeness of $\Lambda_{\mathrm{HMS}}$ with respect to the class
$\boldsymbol{M}$ of HMS unawareness structures. -/
theorem hmsLogic_sound_and_stronglyComplete_hms :
    (∀ {Γ : Set (MultiModal.Formula Ag At)} {φ : MultiModal.Formula Ag At},
      Unawareness.HmsDerives Γ φ → Unawareness.HmsEntails.{u, v, max u v} Γ φ) ∧
    (∀ {Γ : Set (MultiModal.Formula Ag At)} {φ : MultiModal.Formula Ag At},
      Unawareness.HmsEntails.{u, v, max u v} Γ φ → Unawareness.HmsDerives Γ φ) :=
  ⟨fun h ↦ Unawareness.hmsDerives_sound h, fun h ↦ Unawareness.hmsLogic_stronglyComplete h⟩

/-- Failure of standard negative introspection ($5 : \neg K_a p \to K_a \neg K_a p$) in
$\Lambda_{\mathrm{HMS}}$. -/
theorem axiomFive_notMem_hmsLogic (a : Ag) (p : At) :
    ((MultiModal.Formula.neg (.box a (.var p))).imp
      (.box a (.neg (.box a (.var p))))) ∉ Unawareness.hmsLogic Ag At := by
  intro hmem
  obtain ⟨M, _, w₁, _, _, _, _, _, _, _, _, hunw, _, _, _⟩ :=
    Unawareness.exists_twoSpace_unaware_structure.{u, v, 0} a p
  rcases (M.satisfies_unaware w₁ a (.var p)).mp hunw with ⟨hp_sp, hp_not_poss⟩
  rw [MultiModal.Formula.atoms_var, Set.singleton_subset_iff] at hp_sp hp_not_poss
  let θ : MultiModal.Formula Ag At :=
    (MultiModal.Formula.neg (.box a (.var p))).imp (.box a (.neg (.box a (.var p))))
  have hdef : M.DefinedAt w₁ θ := M.definedAt_iff_atoms_subset.mpr (by simp [θ, hp_sp])
  have hsat : M.Satisfies w₁ θ :=
    (M.validInStructure_iff.mp
      (Unawareness.validOnAll_iff.mp (Unawareness.hmsLogic_sound.{u, v, 0} hmem) M)) w₁ hdef
  have hnbox : M.Satisfies w₁ (.neg (.box a (.var p))) := by
    rw [M.satisfies_neg, MultiModal.Formula.atoms_box, MultiModal.Formula.atoms_var,
      Set.singleton_subset_iff]
    refine ⟨hp_sp, fun hbox ↦ hp_not_poss ?_⟩
    obtain ⟨z, hz⟩ := M.poss_nonempty a w₁
    have hsat_z := (M.satisfies_box w₁ a (.var p)).mp hbox z hz
    have hz_sp : M.spaceOf z = M.possSpace a w₁ :=
      M.spaceOf_eq_iff.mpr (M.poss_subset_possSpace a w₁ hz)
    simpa [hz_sp] using M.atoms_subset_of_satisfies hsat_z
  have hnbox2 : ¬ M.Satisfies w₁ (.box a (.neg (.box a (.var p)))) := by
    intro hbox2
    obtain ⟨z, hz⟩ := M.poss_nonempty a w₁
    have hsat_z := (M.satisfies_box w₁ a _).mp hbox2 z hz
    have hz_sp : M.spaceOf z = M.possSpace a w₁ :=
      M.spaceOf_eq_iff.mpr (M.poss_subset_possSpace a w₁ hz)
    exact hp_not_poss (by simpa [hz_sp] using M.atoms_subset_of_satisfies hsat_z)
  dsimp only [θ] at hsat
  rw [MultiModal.Formula.imp_def, M.satisfies_neg, M.satisfies_and] at hsat
  exact hsat.2 ⟨hnbox, (M.satisfies_neg _ _).mpr ⟨by simp [hp_sp], hnbox2⟩⟩

/-- Soundness of $\Lambda_{\mathrm{HMS}}$ over $\boldsymbol{KLM}_{EQ}$: every theorem of
$\Lambda_{\mathrm{HMS}}$ is valid in every Kripke lattice structure with equivalence accessibility
relations, proved by contrapositive via the $H$-transform. -/
theorem hmsLogic_sound_klmEq {φ : MultiModal.Formula Ag At}
    (hφ : φ ∈ Unawareness.hmsLogic Ag At) : ValidOnKLMEq.{u, v, w} φ := by
  rw [validOnKLMEq_iff]
  intro KL hEq
  rw [KL.validInLattice_iff]
  intro u hdef
  by_contra hnot
  have hneg_klm : KL.Satisfies u (.neg φ) :=
    (KL.satisfies_neg u φ).mpr ⟨hnot, KL.definedAt_iff_atoms_subset.mp hdef⟩
  have hneg_hms : (hTransform KL hEq).Satisfies u (.neg φ) :=
    (klm_satisfies_iff_hTransform_satisfies KL hEq (.neg φ) u).mp hneg_klm
  rcases ((hTransform KL hEq).satisfies_neg u φ).mp hneg_hms with ⟨hsub, hnot_hms⟩
  have hdef_hms : (hTransform KL hEq).DefinedAt u φ :=
    (hTransform KL hEq).definedAt_iff_atoms_subset.mpr hsub
  exact hnot_hms (((hTransform KL hEq).validInStructure_iff.mp
    (Unawareness.validOnAll_iff.mp
      (Unawareness.hmsLogic_sound.{u, v, max v w} hφ) (hTransform KL hEq))) u hdef_hms)

/-- Soundness of finitary syntactic derivability $\Gamma \vdash_{\mathrm{HMS}} \varphi$ with
respect to $\boldsymbol{KLM}_{EQ}$-entailment. -/
theorem hmsDerives_sound_klmEq {Γ : Set (MultiModal.Formula Ag At)}
    {φ : MultiModal.Formula Ag At} (h : Unawareness.HmsDerives Γ φ) :
    KLMEqEntails.{u, v, w} Γ φ := by
  rw [klmEqEntails_iff]
  intro KL hEq u hΓ hdef
  have hΓ_hms : ∀ ψ ∈ Γ, (hTransform KL hEq).Satisfies u ψ := fun ψ hψ ↦
    (klm_satisfies_iff_hTransform_satisfies KL hEq ψ u).mp (hΓ ψ hψ)
  have hdef_hms : (hTransform KL hEq).DefinedAt u φ :=
    (hTransform KL hEq).definedAt_iff_atoms_subset.mpr
      ((hTransform_definedAtoms_spaceOf KL hEq u).symm ▸ KL.definedAt_iff_atoms_subset.mp hdef)
  exact (klm_satisfies_iff_hTransform_satisfies KL hEq φ u).mpr
    ((Unawareness.hmsEntails_iff.mp (Unawareness.hmsDerives_sound.{u, v, max v w} h))
      (hTransform KL hEq) u hΓ_hms hdef_hms)

/-- Direct $L$-transform satisfiability transfer: whenever an HMS witness `M` satisfies
`(lTransform M).HasEquivRel` and `w : M.World` satisfies `Γ`, every tagged world
`v ∈ stateCorr M w` satisfies `Γ` in `lTransform M ∈ KLM_EQ` (and `stateCorr M w` is nonempty). -/
theorem exists_lTransform_satisfies_of_hms_lTransform_hasEquivRel
    {Γ : Set (MultiModal.Formula Ag At)} (M : Unawareness.Structure.{u, v, w} Ag At)
    (hEq : (lTransform M).HasEquivRel) (w : M.World) (hw : ∀ φ ∈ Γ, M.Satisfies w φ) :
    (lTransform M).HasEquivRel ∧
      (∀ v ∈ stateCorr M w, ∀ φ ∈ Γ, (lTransform M).Satisfies v φ) ∧
      ∃ v : LatticeWorld (lTransform M).base, ∀ φ ∈ Γ, (lTransform M).Satisfies v φ := by
  have hall : ∀ v ∈ stateCorr M w, ∀ φ ∈ Γ, (lTransform M).Satisfies v φ := fun v hv φ hφ ↦
    (hms_satisfies_iff_lTransform_satisfies M φ w hv).mp (hw φ hφ)
  obtain ⟨v₀, hv₀⟩ := stateCorr_nonempty M w
  exact ⟨hEq, hall, v₀, hall v₀ hv₀⟩

/-- Every $\Lambda_{\mathrm{HMS}}$-consistent set of formulas is jointly satisfiable at a tagged
world of some Kripke lattice structure with equivalence accessibility relations. -/
theorem exists_klmEq_satisfies_of_hmsConsistent {Γ : Set (MultiModal.Formula Ag At)}
    (hΓ : Unawareness.HmsConsistent Γ) :
    ∃ (KL : KripkeLattice.{u, v, max u v} Ag At), KL.HasEquivRel ∧
      ∃ u : LatticeWorld KL.base, ∀ φ ∈ Γ, KL.Satisfies u φ := by
  obtain ⟨M, w, hw⟩ := Unawareness.exists_structure_satisfies_of_hmsConsistent hΓ
  refine ⟨unravelKLM M, unravelKLM_hasEquivRel M,
    (UnravelWorld.rootWorld M w, M.definedAtoms (M.spaceOf w : Set M.World)), fun φ hφ ↦ ?_⟩
  exact (hms_satisfies_iff_unravelKLM_rootWorld M φ w).mp (hw φ hφ)

/-- Strong completeness of $\Lambda_{\mathrm{HMS}}$ with respect to $\boldsymbol{KLM}_{EQ}$. -/
theorem hmsLogic_stronglyComplete_klmEq {Γ : Set (MultiModal.Formula Ag At)}
    {φ : MultiModal.Formula Ag At} (h : KLMEqEntails.{u, v, max u v} Γ φ) :
    Unawareness.HmsDerives Γ φ :=
  hmsLogic_stronglyComplete_klmEq_iff_consistent_satisfiable.mpr
    (fun _ hcon ↦ exists_klmEq_satisfies_of_hmsConsistent hcon) Γ φ h

/-- Soundness and strong completeness of $\Lambda_{\mathrm{HMS}}$ with respect to the class
$\boldsymbol{KLM}_{EQ}$ of Kripke lattice structures with equivalence accessibility relations. -/
theorem hmsLogic_sound_and_stronglyComplete_klmEq :
    (∀ {Γ : Set (MultiModal.Formula Ag At)} {φ : MultiModal.Formula Ag At},
      Unawareness.HmsDerives Γ φ → KLMEqEntails.{u, v, max u v} Γ φ) ∧
    (∀ {Γ : Set (MultiModal.Formula Ag At)} {φ : MultiModal.Formula Ag At},
      KLMEqEntails.{u, v, max u v} Γ φ → Unawareness.HmsDerives Γ φ) :=
  ⟨fun h ↦ hmsDerives_sound_klmEq h, fun h ↦ hmsLogic_stronglyComplete_klmEq h⟩

/-- Equivalence of syntactic derivability in $\Lambda_{\mathrm{HMS}}$ and semantic consequence
over $\boldsymbol{KLM}_{EQ}$. -/
theorem hmsDerives_iff_klmEqEntails {Γ : Set (MultiModal.Formula Ag At)}
    {φ : MultiModal.Formula Ag At} :
    Unawareness.HmsDerives Γ φ ↔ KLMEqEntails.{u, v, max u v} Γ φ :=
  ⟨hmsDerives_sound_klmEq, hmsLogic_stronglyComplete_klmEq⟩

/-- Provability from the empty premise set in $\Lambda_{\mathrm{HMS}}$ coincides with membership
in `Unawareness.hmsLogic Ag At`. -/
theorem hmsDerives_empty_iff (φ : MultiModal.Formula Ag At) :
    Unawareness.HmsDerives (∅ : Set (MultiModal.Formula Ag At)) φ ↔
      φ ∈ Unawareness.hmsLogic Ag At := by
  rw [Unawareness.hmsDerives_iff]
  constructor
  · rintro ⟨l, hl, himp⟩
    cases l with
    | nil =>
      exact Unawareness.mem_hmsLogic_iff.mpr
        (Unawareness.HmsProof.mp (Unawareness.mem_hmsLogic_iff.mp himp)
          (Unawareness.mem_hmsLogic_iff.mp Unawareness.top_mem_hmsLogic))
    | cons ψ _ => exact False.elim (hl ψ List.mem_cons_self)
  · intro hφ
    refine ⟨[], by simp, Unawareness.mem_hmsLogic_iff.mpr
      (Unawareness.HmsProof.mp (Unawareness.HmsProof.tautology fun v ↦ ?_)
        (Unawareness.mem_hmsLogic_iff.mp hφ))⟩
    simp only [MultiModal.Formula.conjList_nil, MultiModal.Formula.propEval_imp]
    exact fun h _ ↦ h

/-- Soundness and completeness of $\Lambda_{\mathrm{HMS}}$ for theoremhood over
$\boldsymbol{KLM}_{EQ}$: $\varphi \in \Lambda_{\mathrm{HMS}}$ iff $\varphi$ is valid in every
Kripke lattice structure with equivalence accessibility relations. -/
theorem mem_hmsLogic_iff_validOnKLMEq (φ : MultiModal.Formula Ag At) :
    φ ∈ Unawareness.hmsLogic Ag At ↔ ValidOnKLMEq.{u, v, max u v} φ := by
  refine ⟨hmsLogic_sound_klmEq, fun hval ↦ (hmsDerives_empty_iff φ).mp ?_⟩
  refine hmsLogic_stronglyComplete_klmEq (klmEqEntails_iff.mpr fun KL hEq u _ hdef ↦ ?_)
  exact (KL.validInLattice_iff.mp (validOnKLMEq_iff.mp hval KL hEq)) u hdef

/-- Semantic validity equivalence across HMS unawareness structures and
$\boldsymbol{KLM}_{EQ}$. -/
theorem validOnAll_iff_validOnKLMEq (φ : MultiModal.Formula Ag At) :
    Unawareness.ValidOnAll.{u, v, max u v} φ ↔ ValidOnKLMEq.{u, v, max u v} φ :=
  (Unawareness.mem_hmsLogic_iff_validOnAll φ).symm.trans (mem_hmsLogic_iff_validOnKLMEq φ)

end ThreeValuedCompleteness

/-! ### Concrete Intended-Domain Verification on Buyer-Owner Structures -/

section BuyerOwnerVerification

/-- Concrete epistemic, awareness, three-valued undefinedness, and negative-introspection failure
profile on `buyerOwnerKLM ∈ KLM_EQ` at `(.ni_l, Set.univ)` and `(.ni_l, {.innovation})`. -/
theorem buyerOwnerKLM_epistemic_profile :
    buyerOwnerKLM.HasEquivRel ∧
      buyerOwnerKLM.Satisfies (.ni_l, Set.univ) (.var .lawsuit) ∧
      buyerOwnerKLM.Satisfies (.ni_l, Set.univ)
        ((Formula.var .innovation).aware .buyer) ∧
      buyerOwnerKLM.Satisfies (.ni_l, Set.univ)
        ((Formula.var .lawsuit).unaware .buyer) ∧
      buyerOwnerKLM.Satisfies (.ni_l, Set.univ)
        (.neg (.box .buyer (.var .lawsuit))) ∧
      ¬ buyerOwnerKLM.Satisfies (.ni_l, Set.univ)
        (.box .buyer (.neg (.box .buyer (.var .lawsuit)))) ∧
      ¬ buyerOwnerKLM.Satisfies (.ni_l, {.innovation}) (.var .lawsuit) ∧
      ¬ buyerOwnerKLM.Satisfies (.ni_l, {.innovation}) (.neg (.var .lawsuit)) := by
  rcases buyerOwnerKLM_buyer_unaware_lawsuit_at_ni_l with ⟨haw, hval_l, _, _⟩
  have hBaseEq : buyerOwnerBase.HasEquivRel :=
    KripkeLattice.hasEquivRel_iff.mp buyerOwnerKLM_hasEquivRel
  have hself : (.ni_l, ({.innovation} : Set FirmAtom)) ∈
      latticeInfoCell buyerOwnerBase .buyer
        (buyerOwnerKLM.awareMap .buyer (.ni_l, Set.univ)) := by
    rw [haw]
    exact hBaseEq.hasReflRel.self_mem_latticeInfoCell .buyer (.ni_l, {.innovation})
  refine ⟨buyerOwnerKLM_hasEquivRel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [KripkeLattice.satisfies_var]
    exact ⟨hval_l, trivial⟩
  · rw [KripkeLattice.satisfies_aware_iff_of_hasEquivRel buyerOwnerKLM_hasEquivRel, haw]
    simp
  · rw [KripkeLattice.satisfies_unaware_iff_of_hasEquivRel buyerOwnerKLM_hasEquivRel, haw]
    simp
  · rw [KripkeLattice.satisfies_neg, KripkeLattice.satisfies_box]
    refine ⟨fun ⟨hall, _⟩ ↦ ?_, Set.subset_univ _⟩
    have hsat := hall (.ni_l, {.innovation}) hself
    simp [KripkeLattice.satisfies_var] at hsat
  · rw [KripkeLattice.satisfies_box]
    rintro ⟨hall, _⟩
    have hsat := hall (.ni_l, {.innovation}) hself
    simp [KripkeLattice.satisfies_neg] at hsat
  · simp [KripkeLattice.satisfies_var]
  · simp [KripkeLattice.satisfies_neg]

/-- Epistemic and awareness profile transferred from `buyerOwnerHMS` to the equivalence Kripke
lattice `lTransform buyerOwnerHMS`, together with multi-valued state correspondence at
`.neg_i`. -/
theorem buyerOwner_stateCorr_satisfies_iff :
    (lTransform buyerOwnerHMS).HasEquivRel ∧
      (∃ v_il ∈ stateCorr buyerOwnerHMS (buyerOwnerHMSWorld (.top .il)),
        (lTransform buyerOwnerHMS).Satisfies v_il
          (.box .buyer ((Formula.var .innovation).and (.var .lawsuit))) ∧
        (lTransform buyerOwnerHMS).Satisfies v_il ((Formula.var .innovation).aware .owner) ∧
        (lTransform buyerOwnerHMS).Satisfies v_il ((Formula.var .lawsuit).aware .owner)) ∧
      (∃ v_nil ∈ stateCorr buyerOwnerHMS (buyerOwnerHMSWorld (.top .ni_l)),
        (lTransform buyerOwnerHMS).Satisfies v_nil
          (.box .buyer (.neg (.var .innovation))) ∧
        (lTransform buyerOwnerHMS).Satisfies v_nil
          ((Formula.var .lawsuit).unaware .buyer)) ∧
      ∃ u₁ u₂ : LatticeWorld (lTransformBase buyerOwnerHMS),
        u₁ ≠ u₂ ∧ u₁ ∈ stateCorr buyerOwnerHMS (buyerOwnerHMSWorld .neg_i) ∧
          u₂ ∈ stateCorr buyerOwnerHMS (buyerOwnerHMSWorld .neg_i) ∧
          ∀ φ : MultiModal.Formula FirmAgent FirmAtom,
            ((lTransform buyerOwnerHMS).Satisfies u₁ φ ↔
              buyerOwnerHMS.Satisfies (buyerOwnerHMSWorld .neg_i) φ) ∧
            ((lTransform buyerOwnerHMS).Satisfies u₂ φ ↔
              buyerOwnerHMS.Satisfies (buyerOwnerHMSWorld .neg_i) φ) := by
  rcases buyerOwnerHMS_epistemic_profile with ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨v_il, hv_il⟩ := stateCorr_nonempty buyerOwnerHMS (buyerOwnerHMSWorld (.top .il))
  obtain ⟨v_nil, hv_nil⟩ := stateCorr_nonempty buyerOwnerHMS (buyerOwnerHMSWorld (.top .ni_l))
  obtain ⟨u₁, u₂, hne, _, _, hu₁, hu₂⟩ := stateCorr_buyerOwnerHMS_neg_i_pair
  refine ⟨buyerOwnerHMS_lTransform_hasEquivRel, ?_, ?_,
    u₁, u₂, hne, hu₁, hu₂, fun φ ↦
      ⟨(hms_satisfies_iff_lTransform_satisfies buyerOwnerHMS φ _ hu₁).symm,
        (hms_satisfies_iff_lTransform_satisfies buyerOwnerHMS φ _ hu₂).symm⟩⟩
  · exact ⟨v_il, hv_il,
      (hms_satisfies_iff_lTransform_satisfies buyerOwnerHMS _ _ hv_il).mp h₁,
      (hms_satisfies_iff_lTransform_satisfies buyerOwnerHMS _ _ hv_il).mp h₂,
      (hms_satisfies_iff_lTransform_satisfies buyerOwnerHMS _ _ hv_il).mp h₃⟩
  · exact ⟨v_nil, hv_nil,
      (hms_satisfies_iff_lTransform_satisfies buyerOwnerHMS _ _ hv_nil).mp h₄,
      (hms_satisfies_iff_lTransform_satisfies buyerOwnerHMS _ _ hv_nil).mp h₅⟩

end BuyerOwnerVerification

end Papers.arxiv_2012_12982

end
