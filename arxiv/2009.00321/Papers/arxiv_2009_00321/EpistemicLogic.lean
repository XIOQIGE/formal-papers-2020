module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Patrick Fraser, Nuriya Nurgalieva, Lídia del Rio, "Quantum epistemology and constructivism",
   arXiv:2009.00321v2, https://arxiv.org/abs/2009.00321,
   DOI: https://doi.org/10.1007/s10992-023-09717-4. Original paper copyright (c) 2020-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Heyting.Basic

import Mathlib.Order.Heyting.Regular

/-!
# Multi-Modal Epistemic Language, Minimal Proof System Σ, and Fitch's Paradox

Formalization of the multi-modal propositional language
$\mathcal{L} = \{\{K_\alpha\}_{\alpha \in A}, \Box, \Diamond, \neg, \to, \land, \lor\}$, the
constructivist axiom schemas (`CONST`, `KCONT`, `DIST`, `NCK`), the minimal syntactic proof system
$\Sigma$, Fitch's knowability paradox (Theorem 3), and Appendix A Lemmas 1–3 from
`arXiv:2009.00321v2`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Language and constructivist theories (`Formula`, `constAxiom`, `kcontAxiom`, `distAxiom`,
  `nckAxiom`, `gammaConst`, `gammaConstPlus`)**: multi-modal epistemic syntax over arbitrary agent
  and atom types, exact schema sets for $\Gamma_{\mathrm{Const}}$ and $\Gamma_{\mathrm{Const}}^+$,
  and disjointness identity $\Gamma_{\mathrm{Const}}^+ \setminus \Gamma_{\mathrm{Const}} =
  \mathrm{DIST} \cup \mathrm{NCK}$ (`gammaConstPlus_sdiff_gammaConst`).
- **Minimal proof system $\Sigma$ (`SigmaDerives`, `SigmaInconsistent`)**: Hilbert-style deduction
  with only `DNI`, `TNE`, `CND`, `CI`, `CE`, Contraposition, Propositional Identity, and Modus
  Ponens—without modal axioms, necessitation, double negation elimination, or ex falso quodlibet.
- **Theorem 3 (`thm_fitch_intuitionistic`, `thm_fitch_classical`,
  `not_sigmaDerives_classical_fitch`)**: intuitionistic derivation $\Gamma_{\mathrm{Const}}
  \vdash_\Sigma \phi \to \neg\neg K_\alpha \phi$, classical derivation in `SigmaClassDerives`, and
  a 3-element Heyting-algebra separation showing $\phi \to K_\alpha \phi$ is not derivable in
  $\Sigma$ even from $\Gamma_{\mathrm{Const}}^+$.
- **Soundness and consistency (`HeytingValuation`, `sigmaDerives_heyting_sound`,
  `sigma_gammaConstPlus_consistent`)**: Heyting-algebra soundness of $\Sigma$ and syntactic
  consistency of $\Gamma_{\mathrm{Const}}^+$.
- **Appendix A Lemmas 1–3 (`lem_neg_phi`, `lem_K_KK`, `lem_negneg_dist_of_dist`,
  `lem_negneg_dist`, `note_lem_negneg_dist_requires_dist`)**: syntactic derivations of Lemmas 1–3 in
  $\Sigma$, including a countermodel verifying that Lemma 3 requires `DIST`
  ($\Gamma_{\mathrm{Const}}^+$ rather than $\Gamma_{\mathrm{Const}}$).

## Main declarations

- `Papers.arxiv_2009_00321.Formula`: multi-modal epistemic language $\mathcal{L}$.
- `Papers.arxiv_2009_00321.constAxiom`, `Papers.arxiv_2009_00321.kcontAxiom`,
  `Papers.arxiv_2009_00321.distAxiom`, `Papers.arxiv_2009_00321.nckAxiom`,
  `Papers.arxiv_2009_00321.gammaConst`, `Papers.arxiv_2009_00321.gammaConstPlus`:
  constructivist axiom schemas and theories.
- `Papers.arxiv_2009_00321.SigmaDerives`, `Papers.arxiv_2009_00321.SigmaInconsistent`,
  `Papers.arxiv_2009_00321.SigmaClassDerives`: minimal proof system $\Sigma$, syntactic
  inconsistency, and classical extension.
- `Papers.arxiv_2009_00321.thm_fitch_intuitionistic`,
  `Papers.arxiv_2009_00321.thm_fitch_classical`,
  `Papers.arxiv_2009_00321.not_sigmaDerives_classical_fitch`: Theorem 3 and its intuitionistic
  separation.
- `Papers.arxiv_2009_00321.lem_neg_phi`, `Papers.arxiv_2009_00321.lem_K_KK`,
  `Papers.arxiv_2009_00321.lem_negneg_dist`,
  `Papers.arxiv_2009_00321.note_lem_negneg_dist_requires_dist`: Appendix A Lemmas 1–3 and the
  countermodel for Lemma 3 without `DIST`.
-/

public section

namespace Papers.arxiv_2009_00321

universe u v w

/-! ### Multi-Modal Epistemic Language $\mathcal{L}$ -/

/-- Formulas of the multi-modal epistemic propositional language
$\mathcal{L} = \{\{K_\alpha\}_{\alpha \in A}, \Box, \Diamond, \neg, \to, \land, \lor\}$ over agent
type `Agent` and atomic proposition type `Atom`. -/
inductive Formula (Agent : Type u) (Atom : Type v) : Type (max u v)
  /-- Atomic proposition `p`. -/
  | atom (p : Atom) : Formula Agent Atom
  /-- Negation `¬ φ`. -/
  | neg (φ : Formula Agent Atom) : Formula Agent Atom
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : Formula Agent Atom) : Formula Agent Atom
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula Agent Atom) : Formula Agent Atom
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : Formula Agent Atom) : Formula Agent Atom
  /-- Alethic necessity `□ φ`. -/
  | box (φ : Formula Agent Atom) : Formula Agent Atom
  /-- Alethic possibility `◇ φ`. -/
  | dia (φ : Formula Agent Atom) : Formula Agent Atom
  /-- Epistemic modality `K_α φ` ("agent `α` knows that `φ`"). -/
  | knows (α : Agent) (φ : Formula Agent Atom) : Formula Agent Atom
  deriving DecidableEq

namespace Formula

instance instInhabited {Agent : Type u} {Atom : Type v} [Inhabited Atom] :
    Inhabited (Formula Agent Atom) :=
  ⟨.atom default⟩

instance instNontrivial {Agent : Type u} {Atom : Type v} [Nonempty Atom] :
    Nontrivial (Formula Agent Atom) := by
  obtain ⟨p⟩ := ‹Nonempty Atom›
  exact ⟨⟨Formula.atom p, (Formula.atom p).neg, by rintro ⟨⟩⟩⟩

end Formula

/-! ### Constructivist Axiom Schemas and Theory Sets -/

section AxiomSchemas

variable {Agent : Type u} {Atom : Type v}

/-- Constructivist knowability schema **CONST**: `φ → ◇ K_α φ`. -/
@[expose] def constAxiom (α : Agent) (φ : Formula Agent Atom) : Formula Agent Atom :=
  φ.imp (φ.knows α).dia

/-- Epistemic continuity schema **KCONT**: `¬ ◇ K_α (φ ∧ ¬ K_α φ)`. -/
@[expose] def kcontAxiom (α : Agent) (φ : Formula Agent Atom) : Formula Agent Atom :=
  ((φ.and (φ.knows α).neg).knows α).dia.neg

/-- Conjunctive distribution schema **DIST**: `(K_α φ ∧ K_α ψ) → K_α (φ ∧ ψ)`. -/
@[expose] def distAxiom (α : Agent) (φ ψ : Formula Agent Atom) : Formula Agent Atom :=
  ((φ.knows α).and (ψ.knows α)).imp ((φ.and ψ).knows α)

/-- No contradictory knowledge schema **NCK**: `¬ K_α (φ ∧ ¬ φ)`. -/
@[expose] def nckAxiom (α : Agent) (φ : Formula Agent Atom) : Formula Agent Atom :=
  ((φ.and φ.neg).knows α).neg

/-- Intuitionistic Fitch knowability schema **FITCH**: `φ → ¬¬ K_α φ`. -/
@[expose] def fitchAxiom (α : Agent) (φ : Formula Agent Atom) : Formula Agent Atom :=
  φ.imp (φ.knows α).neg.neg

/-- Set of all instances of **CONST**. -/
@[expose] def constSet (Agent : Type u) (Atom : Type v) : Set (Formula Agent Atom) :=
  {θ | ∃ (α : Agent) (φ : Formula Agent Atom), θ = constAxiom α φ}

/-- Set of all instances of **KCONT**. -/
@[expose] def kcontSet (Agent : Type u) (Atom : Type v) : Set (Formula Agent Atom) :=
  {θ | ∃ (α : Agent) (φ : Formula Agent Atom), θ = kcontAxiom α φ}

/-- Set of all instances of **DIST**. -/
@[expose] def distSet (Agent : Type u) (Atom : Type v) : Set (Formula Agent Atom) :=
  {θ | ∃ (α : Agent) (φ ψ : Formula Agent Atom), θ = distAxiom α φ ψ}

/-- Set of all instances of **NCK**. -/
@[expose] def nckSet (Agent : Type u) (Atom : Type v) : Set (Formula Agent Atom) :=
  {θ | ∃ (α : Agent) (φ : Formula Agent Atom), θ = nckAxiom α φ}

/-- Set of all instances of **FITCH**. -/
@[expose] def fitchSet (Agent : Type u) (Atom : Type v) : Set (Formula Agent Atom) :=
  {θ | ∃ (α : Agent) (φ : Formula Agent Atom), θ = fitchAxiom α φ}

/-- Constructivism $\Gamma_{\mathrm{Const}}$: all instances of **CONST** and **KCONT**. -/
@[expose] def gammaConst (Agent : Type u) (Atom : Type v) : Set (Formula Agent Atom) :=
  constSet Agent Atom ∪ kcontSet Agent Atom

/-- Enriched constructivism $\Gamma_{\mathrm{Const}}^+$: $\Gamma_{\mathrm{Const}}$ together with
all instances of **DIST** and **NCK**. -/
@[expose] def gammaConstPlus (Agent : Type u) (Atom : Type v) : Set (Formula Agent Atom) :=
  gammaConst Agent Atom ∪ (distSet Agent Atom ∪ nckSet Agent Atom)

/-- Every `constAxiom` instance belongs to `constSet`. -/
theorem constAxiom_mem_constSet (α : Agent) (φ : Formula Agent Atom) :
    constAxiom α φ ∈ constSet Agent Atom :=
  ⟨α, φ, rfl⟩

/-- Every `constAxiom` instance belongs to `gammaConst`. -/
theorem constAxiom_mem_gammaConst (α : Agent) (φ : Formula Agent Atom) :
    constAxiom α φ ∈ gammaConst Agent Atom :=
  Or.inl ⟨α, φ, rfl⟩

/-- Every `kcontAxiom` instance belongs to `gammaConst`. -/
theorem kcontAxiom_mem_gammaConst (α : Agent) (φ : Formula Agent Atom) :
    kcontAxiom α φ ∈ gammaConst Agent Atom :=
  Or.inr ⟨α, φ, rfl⟩

/-- Every `distAxiom` instance belongs to `distSet`. -/
theorem distAxiom_mem_distSet (α : Agent) (φ ψ : Formula Agent Atom) :
    distAxiom α φ ψ ∈ distSet Agent Atom :=
  ⟨α, φ, ψ, rfl⟩

/-- Every `nckAxiom` instance belongs to `nckSet`. -/
theorem nckAxiom_mem_nckSet (α : Agent) (φ : Formula Agent Atom) :
    nckAxiom α φ ∈ nckSet Agent Atom :=
  ⟨α, φ, rfl⟩

/-- Inclusion $\Gamma_{\mathrm{Const}} \subseteq \Gamma_{\mathrm{Const}}^+$. -/
theorem gammaConst_subset_gammaConstPlus :
    gammaConst Agent Atom ⊆ gammaConstPlus Agent Atom :=
  Set.subset_union_left

/-- Inclusion $\mathrm{CONST} \subseteq \Gamma_{\mathrm{Const}}^+$. -/
theorem constSet_subset_gammaConstPlus :
    constSet Agent Atom ⊆ gammaConstPlus Agent Atom :=
  Set.subset_union_left.trans Set.subset_union_left

/-- Inclusion $\mathrm{DIST} \subseteq \Gamma_{\mathrm{Const}}^+$. -/
theorem distSet_subset_gammaConstPlus :
    distSet Agent Atom ⊆ gammaConstPlus Agent Atom :=
  Set.subset_union_left.trans Set.subset_union_right

/-- Inclusion $\mathrm{NCK} \subseteq \Gamma_{\mathrm{Const}}^+$. -/
theorem nckSet_subset_gammaConstPlus :
    nckSet Agent Atom ⊆ gammaConstPlus Agent Atom :=
  Set.subset_union_right.trans Set.subset_union_right

/-- Exact set-difference identity
$\Gamma_{\mathrm{Const}}^+ \setminus \Gamma_{\mathrm{Const}} = \mathrm{DIST} \cup \mathrm{NCK}$.
The schemas are syntactically disjoint because `DIST` has outer connective `imp _ (knows _ _)` while
`CONST` has `imp _ (dia _)`, and `NCK` has `neg (knows _ _)` while `KCONT` has `neg (dia _)`. -/
theorem gammaConstPlus_sdiff_gammaConst :
    gammaConstPlus Agent Atom \ gammaConst Agent Atom =
      distSet Agent Atom ∪ nckSet Agent Atom := by
  ext θ
  constructor
  · rintro ⟨hplus, hnot⟩
    rcases hplus with hc | hdn
    · exact False.elim (hnot hc)
    · exact hdn
  · intro hdn
    refine ⟨Or.inr hdn, ?_⟩
    rintro (⟨α', φ', h1⟩ | ⟨α', φ', h1⟩)
    · rcases hdn with ⟨α, φ, ψ, h2⟩ | ⟨α, φ, h2⟩
      · rw [h2] at h1
        cases h1
      · rw [h2] at h1
        cases h1
    · rcases hdn with ⟨α, φ, ψ, h2⟩ | ⟨α, φ, h2⟩
      · rw [h2] at h1
        cases h1
      · rw [h2] at h1
        cases h1

end AxiomSchemas

/-! ### Minimal Syntactic Proof System $\Sigma$ -/

section MinimalSystemSigma

variable {Agent : Type u} {Atom : Type v}

/-- Minimal intuitionistic and quantum-logic-compatible syntactic provability $\Gamma \vdash_\Sigma
\varphi$ defined in Appendix A of `arXiv:2009.00321v2`. Contains only `DNI`, `TNE`, `CND`, `CI`,
`CE`, Contraposition, Propositional Identity, and Modus Ponens, with no modal axioms and no
necessitation rule. -/
inductive SigmaDerives (Γ : Set (Formula Agent Atom)) : Formula Agent Atom → Prop
  /-- Premise rule: `φ ∈ Γ ⟹ Γ ⊢_Σ φ`. -/
  | hyp {φ : Formula Agent Atom} (h : φ ∈ Γ) : SigmaDerives Γ φ
  /-- Double Negation Introduction (**DNI**): `⊢_Σ φ → ¬¬ φ`. -/
  | dni (φ : Formula Agent Atom) : SigmaDerives Γ (φ.imp φ.neg.neg)
  /-- Triple Negation Elimination (**TNE**): `⊢_Σ ¬¬¬ φ → ¬ φ`. -/
  | tne (φ : Formula Agent Atom) : SigmaDerives Γ (φ.neg.neg.neg.imp φ.neg)
  /-- Conjunction Negation Distribution (**CND**):
  `⊢_Σ (¬¬ φ ∧ ¬¬ ψ) → ¬¬ (φ ∧ ψ)`. -/
  | cnd (φ ψ : Formula Agent Atom) :
      SigmaDerives Γ ((φ.neg.neg.and ψ.neg.neg).imp (φ.and ψ).neg.neg)
  /-- Conjunction Introduction (**CI**): `{φ, ψ} ⊢_Σ φ ∧ ψ`. -/
  | ci {φ ψ : Formula Agent Atom} (hφ : SigmaDerives Γ φ) (hψ : SigmaDerives Γ ψ) :
      SigmaDerives Γ (φ.and ψ)
  /-- Left Conjunction Elimination (**CE**): `⊢_Σ (φ ∧ ψ) → φ`. -/
  | ceLeft (φ ψ : Formula Agent Atom) : SigmaDerives Γ ((φ.and ψ).imp φ)
  /-- Right Conjunction Elimination (**CE**): `⊢_Σ (φ ∧ ψ) → ψ`. -/
  | ceRight (φ ψ : Formula Agent Atom) : SigmaDerives Γ ((φ.and ψ).imp ψ)
  /-- Contraposition: `⊢_Σ (φ → ψ) → (¬ ψ → ¬ φ)`. -/
  | contrapos (φ ψ : Formula Agent Atom) :
      SigmaDerives Γ ((φ.imp ψ).imp (ψ.neg.imp φ.neg))
  /-- Propositional Identity: `⊢_Σ ¬(φ ∧ ¬ ψ) → (φ → ¬¬ ψ)`. -/
  | propId (φ ψ : Formula Agent Atom) :
      SigmaDerives Γ ((φ.and ψ.neg).neg.imp (φ.imp ψ.neg.neg))
  /-- Modus Ponens: from `φ → ψ` and `φ`, infer `ψ`. -/
  | mp {φ ψ : Formula Agent Atom}
      (himp : SigmaDerives Γ (φ.imp ψ)) (hφ : SigmaDerives Γ φ) : SigmaDerives Γ ψ

/-- Syntactic inconsistency in $\Sigma$ ($\Gamma \vdash_\Sigma \perp$): $\Gamma$ derives an
explicit contradiction $\chi \land \neg \chi$ for some formula $\chi$. -/
@[expose] def SigmaInconsistent (Γ : Set (Formula Agent Atom)) : Prop :=
  ∃ χ : Formula Agent Atom, SigmaDerives Γ (χ.and χ.neg)

/-- Monotonicity (weakening) of `SigmaDerives` under premise inclusion. -/
theorem SigmaDerives.mono {Γ Δ : Set (Formula Agent Atom)} {φ : Formula Agent Atom}
    (hsub : Γ ⊆ Δ) (h : SigmaDerives Γ φ) : SigmaDerives Δ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | dni φ => exact .dni φ
  | tne φ => exact .tne φ
  | cnd φ ψ => exact .cnd φ ψ
  | ci _ _ ih1 ih2 => exact .ci ih1 ih2
  | ceLeft φ ψ => exact .ceLeft φ ψ
  | ceRight φ ψ => exact .ceRight φ ψ
  | contrapos φ ψ => exact .contrapos φ ψ
  | propId φ ψ => exact .propId φ ψ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Monotonicity of syntactic inconsistency in $\Sigma$. -/
theorem SigmaInconsistent.mono {Γ Δ : Set (Formula Agent Atom)}
    (hsub : Γ ⊆ Δ) (h : SigmaInconsistent Γ) : SigmaInconsistent Δ :=
  let ⟨χ, hχ⟩ := h
  ⟨χ, hχ.mono hsub⟩

/-- Admissible cut rule for `SigmaDerives`: if every premise of `Γ` is derivable from `Δ`, then
every $\Sigma$-consequence of `Γ` is derivable from `Δ`. -/
theorem SigmaDerives.cut {Γ Δ : Set (Formula Agent Atom)} {φ : Formula Agent Atom}
    (hΓ : ∀ θ ∈ Γ, SigmaDerives Δ θ) (h : SigmaDerives Γ φ) : SigmaDerives Δ φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | dni φ => exact .dni φ
  | tne φ => exact .tne φ
  | cnd φ ψ => exact .cnd φ ψ
  | ci _ _ ih1 ih2 => exact .ci ih1 ih2
  | ceLeft φ ψ => exact .ceLeft φ ψ
  | ceRight φ ψ => exact .ceRight φ ψ
  | contrapos φ ψ => exact .contrapos φ ψ
  | propId φ ψ => exact .propId φ ψ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Admissible cut rule for `SigmaInconsistent`. -/
theorem SigmaInconsistent.cut {Γ Δ : Set (Formula Agent Atom)}
    (hΓ : ∀ θ ∈ Γ, SigmaDerives Δ θ) (h : SigmaInconsistent Γ) : SigmaInconsistent Δ :=
  let ⟨χ, hχ⟩ := h
  ⟨χ, hχ.cut hΓ⟩

/-- Double contraposition in $\Sigma$: from `Γ ⊢_Σ φ → ψ`, derive `Γ ⊢_Σ ¬¬ φ → ¬¬ ψ`. -/
theorem sigmaDerives_double_neg_imp_double_neg {Γ : Set (Formula Agent Atom)}
    {φ ψ : Formula Agent Atom} (h : SigmaDerives Γ (φ.imp ψ)) :
    SigmaDerives Γ (φ.neg.neg.imp ψ.neg.neg) :=
  .mp (.contrapos ψ.neg φ.neg) (.mp (.contrapos φ ψ) h)

/-- Left double-negated conjunction elimination in $\Sigma$: from `Γ ⊢_Σ ¬¬ (φ ∧ ψ)`, derive
`Γ ⊢_Σ ¬¬ φ` via `CE`, double Contraposition, and Modus Ponens. -/
theorem sigmaDerives_double_neg_and_left {Γ : Set (Formula Agent Atom)}
    {φ ψ : Formula Agent Atom} (h : SigmaDerives Γ (φ.and ψ).neg.neg) :
    SigmaDerives Γ φ.neg.neg :=
  .mp (sigmaDerives_double_neg_imp_double_neg (.ceLeft φ ψ)) h

/-- Right double-negated conjunction elimination in $\Sigma$: from `Γ ⊢_Σ ¬¬ (φ ∧ ψ)`, derive
`Γ ⊢_Σ ¬¬ ψ` via `CE`, double Contraposition, and Modus Ponens. -/
theorem sigmaDerives_double_neg_and_right {Γ : Set (Formula Agent Atom)}
    {φ ψ : Formula Agent Atom} (h : SigmaDerives Γ (φ.and ψ).neg.neg) :
    SigmaDerives Γ ψ.neg.neg :=
  .mp (sigmaDerives_double_neg_imp_double_neg (.ceRight φ ψ)) h

/-- Combined double-negated conjunction elimination in $\Sigma$: from `Γ ⊢_Σ ¬¬ (φ ∧ ψ)`, derive
`Γ ⊢_Σ ¬¬ φ ∧ ¬¬ ψ`. -/
theorem sigmaDerives_double_neg_and_elim {Γ : Set (Formula Agent Atom)}
    {φ ψ : Formula Agent Atom} (h : SigmaDerives Γ (φ.and ψ).neg.neg) :
    SigmaDerives Γ (φ.neg.neg.and ψ.neg.neg) :=
  .ci (sigmaDerives_double_neg_and_left h) (sigmaDerives_double_neg_and_right h)

/-- Classical extension of $\Sigma$ adding Double Negation Elimination (`¬¬ φ → φ`) and implication
transitivity (`(φ → ψ) → ((ψ → χ) → (φ → χ))`), used to state the classical form of Fitch's
knowability paradox (Theorem 3, Section 3). -/
inductive SigmaClassDerives (Γ : Set (Formula Agent Atom)) : Formula Agent Atom → Prop
  /-- Embedding of minimal $\Sigma$-derivations. -/
  | ofSigma {φ : Formula Agent Atom} (h : SigmaDerives Γ φ) : SigmaClassDerives Γ φ
  /-- Classical Double Negation Elimination: `⊢ ¬¬ φ → φ`. -/
  | dne (φ : Formula Agent Atom) : SigmaClassDerives Γ (φ.neg.neg.imp φ)
  /-- Hypothetical syllogism / implication transitivity. -/
  | impTrans (φ ψ χ : Formula Agent Atom) :
      SigmaClassDerives Γ ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ)))
  /-- Modus Ponens. -/
  | mp {φ ψ : Formula Agent Atom}
      (himp : SigmaClassDerives Γ (φ.imp ψ)) (hφ : SigmaClassDerives Γ φ) :
      SigmaClassDerives Γ ψ

end MinimalSystemSigma

/-! ### Theorem 3 (Fitch's Paradox) and Appendix A Lemmas 1–3 -/

section FitchAndAppendixLemmas

variable {Agent : Type u} {Atom : Type v}

/-- **Theorem 3 (intuitionistic form in $\Sigma$):** For any formula `φ` and agent `α`,
$\Gamma_{\mathrm{Const}} \vdash_\Sigma \phi \to \neg\neg K_\alpha \phi$. -/
theorem thm_fitch_intuitionistic (α : Agent) (φ : Formula Agent Atom) :
    SigmaDerives (gammaConst Agent Atom) (fitchAxiom α φ) := by
  let ψ : Formula Agent Atom := φ.and (φ.knows α).neg
  -- Step 1: (φ ∧ ¬ K_α φ) → ◇ K_α (φ ∧ ¬ K_α φ) by CONST
  have h1 : SigmaDerives (gammaConst Agent Atom) (ψ.imp (ψ.knows α).dia) :=
    .hyp (constAxiom_mem_gammaConst α ψ)
  -- Step 2: ¬ ◇ K_α (φ ∧ ¬ K_α φ) → ¬(φ ∧ ¬ K_α φ) by Contraposition
  have h2 : SigmaDerives (gammaConst Agent Atom) ((ψ.knows α).dia.neg.imp ψ.neg) :=
    .mp (.contrapos ψ (ψ.knows α).dia) h1
  -- Step 3: ¬ ◇ K_α (φ ∧ ¬ K_α φ) by KCONT
  have h3 : SigmaDerives (gammaConst Agent Atom) (ψ.knows α).dia.neg :=
    .hyp (kcontAxiom_mem_gammaConst α φ)
  -- Step 4: ¬(φ ∧ ¬ K_α φ) by 2, 3, MP
  have h4 : SigmaDerives (gammaConst Agent Atom) ψ.neg := .mp h2 h3
  -- Steps 5–6: φ → ¬¬ K_α φ by Propositional Identity and MP
  exact .mp (.propId φ (φ.knows α)) h4

/-- **Theorem 3 (classical form):** Extending $\Sigma$ with classical double negation elimination
and implication transitivity, $\Gamma_{\mathrm{Const}} \vdash \phi \to K_\alpha \phi$. -/
theorem thm_fitch_classical (α : Agent) (φ : Formula Agent Atom) :
    SigmaClassDerives (gammaConst Agent Atom) (φ.imp (φ.knows α)) :=
  .mp (.mp (.impTrans φ (φ.knows α).neg.neg (φ.knows α))
    (.ofSigma (thm_fitch_intuitionistic α φ))) (.dne (φ.knows α))

/-- **Lemma 1 (`lem:neg-phi`):** $\Gamma_{\mathrm{Const}} \cup \{\neg K_\alpha \phi\}
\vdash_\Sigma \neg \phi$. -/
theorem lem_neg_phi (α : Agent) (φ : Formula Agent Atom) :
    SigmaDerives (gammaConst Agent Atom ∪ {(φ.knows α).neg}) φ.neg := by
  -- Step 1: ¬ K_α φ (assumption)
  have h1 : SigmaDerives (gammaConst Agent Atom ∪ {(φ.knows α).neg}) (φ.knows α).neg :=
    .hyp (Or.inr rfl)
  -- Step 2: φ → ¬¬ K_α φ (FITCH for α)
  have h2 : SigmaDerives (gammaConst Agent Atom ∪ {(φ.knows α).neg}) (fitchAxiom α φ) :=
    (thm_fitch_intuitionistic α φ).mono Set.subset_union_left
  -- Step 3: ¬¬¬ K_α φ → ¬ φ (2, Contraposition, MP)
  have h3 : SigmaDerives (gammaConst Agent Atom ∪ {(φ.knows α).neg})
      ((φ.knows α).neg.neg.neg.imp φ.neg) :=
    .mp (.contrapos φ (φ.knows α).neg.neg) h2
  -- Steps 4–5: ¬¬¬ K_α φ (1, DNI, MP)
  have h5 : SigmaDerives (gammaConst Agent Atom ∪ {(φ.knows α).neg}) (φ.knows α).neg.neg.neg :=
    .mp (.dni (φ.knows α).neg) h1
  -- Step 6: ¬ φ (3, 5, MP)
  exact .mp h3 h5

/-- **Lemma 2 (`lem:K-KK`):** $\Gamma_{\mathrm{Const}} \cup \{\neg\neg K_\beta \phi\}
\vdash_\Sigma \neg\neg K_\alpha K_\beta \phi$. -/
theorem lem_K_KK (α β : Agent) (φ : Formula Agent Atom) :
    SigmaDerives (gammaConst Agent Atom ∪ {(φ.knows β).neg.neg})
      (((φ.knows β).knows α).neg.neg) := by
  -- Step 1: ¬¬ K_β φ (assumption)
  have h1 : SigmaDerives (gammaConst Agent Atom ∪ {(φ.knows β).neg.neg}) (φ.knows β).neg.neg :=
    .hyp (Or.inr rfl)
  -- Step 2: K_β φ → ¬¬ K_α K_β φ (FITCH for α)
  have h2 : SigmaDerives (gammaConst Agent Atom ∪ {(φ.knows β).neg.neg})
      (fitchAxiom α (φ.knows β)) :=
    (thm_fitch_intuitionistic α (φ.knows β)).mono Set.subset_union_left
  -- Steps 3–6: ¬¬ K_β φ → ¬¬¬¬ K_α K_β φ (double Contraposition, MP)
  have h6 : SigmaDerives (gammaConst Agent Atom ∪ {(φ.knows β).neg.neg})
      ((φ.knows β).neg.neg.imp (((φ.knows β).knows α).neg.neg).neg.neg) :=
    sigmaDerives_double_neg_imp_double_neg h2
  -- Step 7: ¬¬¬¬ K_α K_β φ (1, 6, MP)
  have h7 : SigmaDerives (gammaConst Agent Atom ∪ {(φ.knows β).neg.neg})
      (((φ.knows β).knows α).neg.neg).neg.neg :=
    .mp h6 h1
  -- Steps 8–9: ¬¬ K_α K_β φ (7, TNE, MP)
  exact .mp (.tne ((φ.knows β).knows α).neg) h7

/-- Sharp minimal-premise form of **Lemma 3 (`lem:negneg-dist`)**: only **DIST** is needed to
derive $\neg\neg K_\alpha (\phi \land \psi)$ from $(\neg\neg K_\alpha \phi) \land
(\neg\neg K_\alpha \psi)$ in $\Sigma$. -/
theorem lem_negneg_dist_of_dist (α : Agent) (φ ψ : Formula Agent Atom) :
    SigmaDerives (distSet Agent Atom ∪ {((φ.knows α).neg.neg).and ((ψ.knows α).neg.neg)})
      (((φ.and ψ).knows α).neg.neg) := by
  -- Step 1: (¬¬ K_α φ) ∧ (¬¬ K_α ψ) (assumption)
  have h1 : SigmaDerives
      (distSet Agent Atom ∪ {((φ.knows α).neg.neg).and ((ψ.knows α).neg.neg)})
      (((φ.knows α).neg.neg).and ((ψ.knows α).neg.neg)) :=
    .hyp (Or.inr rfl)
  -- Steps 2–3: ¬¬ (K_α φ ∧ K_α ψ) (1, CND, MP)
  have h3 : SigmaDerives
      (distSet Agent Atom ∪ {((φ.knows α).neg.neg).and ((ψ.knows α).neg.neg)})
      ((φ.knows α).and (ψ.knows α)).neg.neg :=
    .mp (.cnd (φ.knows α) (ψ.knows α)) h1
  -- Step 4: (K_α φ ∧ K_α ψ) → K_α (φ ∧ ψ) (DIST)
  have h4 : SigmaDerives
      (distSet Agent Atom ∪ {((φ.knows α).neg.neg).and ((ψ.knows α).neg.neg)})
      (distAxiom α φ ψ) :=
    .hyp (Or.inl (distAxiom_mem_distSet α φ ψ))
  -- Steps 5–9: ¬¬ K_α (φ ∧ ψ) (double Contraposition and MP)
  exact .mp (sigmaDerives_double_neg_imp_double_neg h4) h3

/-- **Lemma 3 (`lem:negneg-dist`):** $\Gamma_{\mathrm{Const}}^+ \cup \{(\neg\neg K_\alpha \phi)
\land (\neg\neg K_\alpha \psi)\} \vdash_\Sigma \neg\neg K_\alpha (\phi \land \psi)$.
Uses $\Gamma_{\mathrm{Const}}^+$ (which includes **DIST**, invoked at Step 4 of the proof); see
`note_lem_negneg_dist_requires_dist` for a countermodel showing the claim fails over
$\Gamma_{\mathrm{Const}}$ alone. -/
theorem lem_negneg_dist (α : Agent) (φ ψ : Formula Agent Atom) :
    SigmaDerives (gammaConstPlus Agent Atom ∪ {((φ.knows α).neg.neg).and ((ψ.knows α).neg.neg)})
      (((φ.and ψ).knows α).neg.neg) :=
  (lem_negneg_dist_of_dist α φ ψ).mono
    (Set.union_subset_union_left _ distSet_subset_gammaConstPlus)

end FitchAndAppendixLemmas

/-! ### Heyting-Algebra Soundness, Consistency, and Separation Witnesses -/

section HeytingSoundness

/-- A Heyting-algebra valuation of $\mathcal{L}$ interpreting propositional connectives in a
`HeytingAlgebra H` while leaving modal operators unconstrained (matching the absence of modal
axioms and necessitation in $\Sigma$). -/
structure HeytingValuation (Agent : Type u) (Atom : Type v) (H : Type w)
    [HeytingAlgebra H] where
  /-- Valuation map on all $\mathcal{L}$-formulas. -/
  eval : Formula Agent Atom → H
  /-- Compatibility with negation. -/
  eval_neg : ∀ φ, eval φ.neg = (eval φ)ᶜ
  /-- Compatibility with implication. -/
  eval_imp : ∀ φ ψ, eval (φ.imp ψ) = eval φ ⇨ eval ψ
  /-- Compatibility with conjunction. -/
  eval_and : ∀ φ ψ, eval (φ.and ψ) = eval φ ⊓ eval ψ
  /-- Compatibility with disjunction. -/
  eval_or : ∀ φ ψ, eval (φ.or ψ) = eval φ ⊔ eval ψ

/-- Intuitionistic (Heyting-algebra) soundness of $\Sigma$: every $\Sigma$-derivable formula from
premises evaluating to `⊤` also evaluates to `⊤`. -/
theorem sigmaDerives_heyting_sound {Agent : Type u} {Atom : Type v} {H : Type w}
    [HeytingAlgebra H] (V : HeytingValuation Agent Atom H)
    {Γ : Set (Formula Agent Atom)} {φ : Formula Agent Atom}
    (hΓ : ∀ θ ∈ Γ, V.eval θ = ⊤) (h : SigmaDerives Γ φ) : V.eval φ = ⊤ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | dni φ =>
      rw [V.eval_imp, V.eval_neg, V.eval_neg, himp_eq_top_iff]
      exact le_compl_compl
  | tne φ =>
      rw [V.eval_imp, V.eval_neg, V.eval_neg, V.eval_neg, himp_eq_top_iff]
      exact (compl_compl_compl (V.eval φ)).le
  | cnd φ ψ =>
      rw [V.eval_imp, V.eval_and, V.eval_neg, V.eval_neg, V.eval_neg, V.eval_neg,
        V.eval_neg, V.eval_neg, V.eval_and, himp_eq_top_iff, compl_compl_inf_distrib]
  | ci _ _ ih1 ih2 =>
      rw [V.eval_and, ih1, ih2, top_inf_eq]
  | ceLeft φ ψ =>
      rw [V.eval_imp, V.eval_and, himp_eq_top_iff]
      exact inf_le_left
  | ceRight φ ψ =>
      rw [V.eval_imp, V.eval_and, himp_eq_top_iff]
      exact inf_le_right
  | contrapos φ ψ =>
      rw [V.eval_imp, V.eval_imp, V.eval_imp, V.eval_neg, V.eval_neg, himp_eq_top_iff,
        le_himp_iff, le_compl_iff_disjoint_right, disjoint_iff]
      apply le_bot_iff.mp
      calc
        ((V.eval φ ⇨ V.eval ψ) ⊓ (V.eval ψ)ᶜ) ⊓ V.eval φ
          = ((V.eval φ ⇨ V.eval ψ) ⊓ V.eval φ) ⊓ (V.eval ψ)ᶜ := by ac_rfl
        _ ≤ V.eval ψ ⊓ (V.eval ψ)ᶜ := inf_le_inf_right _ himp_inf_le
        _ = ⊥ := inf_compl_eq_bot
  | propId φ ψ =>
      rw [V.eval_imp, V.eval_neg, V.eval_and, V.eval_neg, V.eval_imp, V.eval_neg, V.eval_neg,
        himp_eq_top_iff, le_himp_iff, le_compl_iff_disjoint_right, disjoint_iff]
      calc
        ((V.eval φ ⊓ (V.eval ψ)ᶜ)ᶜ ⊓ V.eval φ) ⊓ (V.eval ψ)ᶜ
          = (V.eval φ ⊓ (V.eval ψ)ᶜ)ᶜ ⊓ (V.eval φ ⊓ (V.eval ψ)ᶜ) := by ac_rfl
        _ = ⊥ := compl_inf_eq_bot
  | mp _ _ ih1 ih2 =>
      rw [V.eval_imp, ih2, top_himp] at ih1
      exact ih1

/-- Consistency criterion via Heyting-algebra valuations: if a nontrivial Heyting valuation maps
every formula in `Γ` to `⊤`, then `Γ` is syntactically consistent in $\Sigma$. -/
theorem not_sigmaInconsistent_of_heyting {Agent : Type u} {Atom : Type v} {H : Type w}
    [HeytingAlgebra H] [Nontrivial H] (V : HeytingValuation Agent Atom H)
    {Γ : Set (Formula Agent Atom)} (hΓ : ∀ θ ∈ Γ, V.eval θ = ⊤) :
    ¬ SigmaInconsistent Γ := by
  rintro ⟨χ, hχ⟩
  have htop := sigmaDerives_heyting_sound V hΓ hχ
  rw [V.eval_and, V.eval_neg, inf_compl_eq_bot] at htop
  exact bot_ne_top htop

private def trivialBoolEval {Agent : Type u} {Atom : Type v} : Formula Agent Atom → Bool
  | .atom _ => true
  | .neg φ => (trivialBoolEval φ)ᶜ
  | .imp φ ψ => trivialBoolEval φ ⇨ trivialBoolEval ψ
  | .and φ ψ => trivialBoolEval φ ⊓ trivialBoolEval ψ
  | .or φ ψ => trivialBoolEval φ ⊔ trivialBoolEval ψ
  | .box φ => trivialBoolEval φ
  | .dia φ => trivialBoolEval φ
  | .knows _ φ => trivialBoolEval φ

private def trivialBoolValuation (Agent : Type u) (Atom : Type v) :
    HeytingValuation Agent Atom Bool where
  eval := trivialBoolEval
  eval_neg _ := rfl
  eval_imp _ _ := rfl
  eval_and _ _ := rfl
  eval_or _ _ := rfl

/-- Syntactic consistency of enriched constructivism $\Gamma_{\mathrm{Const}}^+$ in $\Sigma$:
$\Gamma_{\mathrm{Const}}^+$ does not derive any contradiction $\chi \land \neg \chi$. -/
theorem sigma_gammaConstPlus_consistent (Agent : Type u) (Atom : Type v) :
    ¬ SigmaInconsistent (gammaConstPlus Agent Atom) := by
  apply not_sigmaInconsistent_of_heyting (trivialBoolValuation Agent Atom)
  intro θ hθ
  rcases hθ with (⟨α, φ, rfl⟩ | ⟨α, φ, rfl⟩) | (⟨α, φ, ψ, rfl⟩ | ⟨α, φ, rfl⟩)
  · dsimp only [trivialBoolValuation, constAxiom, trivialBoolEval]
    cases trivialBoolEval φ <;> decide
  · dsimp only [trivialBoolValuation, kcontAxiom, trivialBoolEval]
    cases trivialBoolEval φ <;> decide
  · dsimp only [trivialBoolValuation, distAxiom, trivialBoolEval]
    cases trivialBoolEval φ <;> cases trivialBoolEval ψ <;> decide
  · dsimp only [trivialBoolValuation, nckAxiom, trivialBoolEval]
    cases trivialBoolEval φ <;> decide

/-- Three-element Gödel Heyting algebra `{bot < mid < top}` used to witness the intuitionistic
unprovability of classical Fitch's paradox in $\Sigma$. -/
private inductive Godel3 : Type
  | bot | mid | top
  deriving DecidableEq

private def Godel3.le : Godel3 → Godel3 → Prop
  | .bot, _ => True
  | .mid, .bot => False
  | .mid, _ => True
  | .top, .top => True
  | .top, _ => False

private def Godel3.inf : Godel3 → Godel3 → Godel3
  | .bot, _ | _, .bot => .bot
  | .mid, _ | _, .mid => .mid
  | .top, .top => .top

private def Godel3.sup : Godel3 → Godel3 → Godel3
  | .top, _ | _, .top => .top
  | .mid, _ | _, .mid => .mid
  | .bot, .bot => .bot

private def Godel3.himp : Godel3 → Godel3 → Godel3
  | .bot, _ => .top
  | .mid, .bot => .bot
  | .mid, _ => .top
  | .top, y => y

private def Godel3.compl : Godel3 → Godel3
  | .bot => .top
  | .mid => .bot
  | .top => .bot

private local instance instGodel3Heyting : HeytingAlgebra Godel3 where
  le := Godel3.le
  le_refl a := by cases a <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp [Godel3.le]
  le_antisymm a b := by cases a <;> cases b <;> simp [Godel3.le]
  inf := Godel3.inf
  inf_le_left a b := by cases a <;> cases b <;> trivial
  inf_le_right a b := by cases a <;> cases b <;> trivial
  le_inf a b c := by cases a <;> cases b <;> cases c <;> simp [Godel3.le, Godel3.inf]
  sup := Godel3.sup
  le_sup_left a b := by cases a <;> cases b <;> trivial
  le_sup_right a b := by cases a <;> cases b <;> trivial
  sup_le a b c := by cases a <;> cases b <;> cases c <;> simp [Godel3.le, Godel3.sup]
  top := .top
  le_top a := by cases a <;> trivial
  bot := .bot
  bot_le a := by cases a <;> trivial
  himp := Godel3.himp
  le_himp_iff a b c := by
    change Godel3.le a (Godel3.himp b c) ↔ Godel3.le (Godel3.inf a b) c
    cases a <;> cases b <;> cases c <;> simp [Godel3.le, Godel3.inf, Godel3.himp]
  compl := Godel3.compl
  himp_bot a := by cases a <;> rfl

private def godelEval {Agent : Type u} {Atom : Type v} : Formula Agent Atom → Godel3
  | .atom _ => .top
  | .neg φ => (godelEval φ)ᶜ
  | .imp φ ψ => godelEval φ ⇨ godelEval ψ
  | .and φ ψ => godelEval φ ⊓ godelEval ψ
  | .or φ ψ => godelEval φ ⊔ godelEval ψ
  | .box φ => godelEval φ
  | .dia φ => (godelEval φ)ᶜᶜ
  | .knows _ φ => godelEval φ ⊓ .mid

private def godelValuation (Agent : Type u) (Atom : Type v) :
    HeytingValuation Agent Atom Godel3 where
  eval := godelEval
  eval_neg _ := rfl
  eval_imp _ _ := rfl
  eval_and _ _ := rfl
  eval_or _ _ := rfl

private lemma godel3_const_eval (x : Godel3) : x ⇨ (x ⊓ .mid)ᶜᶜ = ⊤ := by
  cases x <;> rfl

private lemma godel3_kcont_eval (x : Godel3) : (((x ⊓ (x ⊓ .mid)ᶜ) ⊓ .mid)ᶜᶜ)ᶜ = ⊤ := by
  cases x <;> rfl

private lemma godel3_dist_eval (x y : Godel3) :
    ((x ⊓ .mid) ⊓ (y ⊓ .mid)) ⇨ ((x ⊓ y) ⊓ .mid) = ⊤ := by
  cases x <;> cases y <;> rfl

private lemma godel3_nck_eval (x : Godel3) : ((x ⊓ xᶜ) ⊓ .mid)ᶜ = ⊤ := by
  cases x <;> rfl

/-- **Intuitionistic separation for Theorem 3:** Classical Fitch's paradox $\phi \to K_\alpha \phi$
is not derivable in $\Sigma$, even from enriched constructivism $\Gamma_{\mathrm{Const}}^+$.
Witnessed by the three-element Gödel Heyting algebra `{bot < mid < top}` with
$\Diamond x = \neg\neg x$ and $K_\alpha x = x \sqcap \mathrm{mid}$. -/
theorem not_sigmaDerives_classical_fitch {Agent : Type u} {Atom : Type v}
    (α : Agent) (p : Atom) :
    ¬ SigmaDerives (gammaConstPlus Agent Atom)
        ((Formula.atom p).imp ((Formula.atom p).knows α)) := by
  intro hderiv
  have htop : (godelValuation Agent Atom).eval
      ((Formula.atom p).imp ((Formula.atom p).knows α)) = ⊤ := by
    apply sigmaDerives_heyting_sound (godelValuation Agent Atom) _ hderiv
    intro θ hθ
    rcases hθ with (⟨β, φ, rfl⟩ | ⟨β, φ, rfl⟩) | (⟨β, φ, ψ, rfl⟩ | ⟨β, φ, rfl⟩)
    · exact godel3_const_eval (godelEval φ)
    · exact godel3_kcont_eval (godelEval φ)
    · exact godel3_dist_eval (godelEval φ) (godelEval ψ)
    · exact godel3_nck_eval (godelEval φ)
  change (Godel3.mid : Godel3) = Godel3.top at htop
  cases htop

private def noDistBoolEval {Agent : Type u} {Atom : Type v} : Formula Agent Atom → Bool
  | .atom _ => false
  | .neg φ => (noDistBoolEval φ)ᶜ
  | .imp φ ψ => noDistBoolEval φ ⇨ noDistBoolEval ψ
  | .and φ ψ => noDistBoolEval φ ⊓ noDistBoolEval ψ
  | .or φ ψ => noDistBoolEval φ ⊔ noDistBoolEval ψ
  | .box φ => noDistBoolEval φ
  | .dia φ => noDistBoolEval φ
  | .knows _ (.atom _) => true
  | .knows _ φ => noDistBoolEval φ

private def noDistBoolValuation (Agent : Type u) (Atom : Type v) :
    HeytingValuation Agent Atom Bool where
  eval := noDistBoolEval
  eval_neg _ := rfl
  eval_imp _ _ := rfl
  eval_and _ _ := rfl
  eval_or _ _ := rfl

private lemma bool_himp_self_eq_top (b : Bool) : (b ⇨ b) = ⊤ := by
  cases b <;> decide

private lemma bool_compl_inf_compl_eq_top (b : Bool) : (b ⊓ bᶜ)ᶜ = ⊤ := by
  cases b <;> decide

private lemma noDistBoolEval_const {Agent : Type u} {Atom : Type v}
    (α : Agent) (φ : Formula Agent Atom) :
    noDistBoolEval (constAxiom α φ) = ⊤ := by
  cases φ with
  | atom _ => rfl
  | neg _ | imp _ _ | and _ _ | or _ _ | box _ | dia _ | knows _ _ =>
      exact bool_himp_self_eq_top _

private lemma noDistBoolEval_kcont {Agent : Type u} {Atom : Type v}
    (α : Agent) (φ : Formula Agent Atom) :
    noDistBoolEval (kcontAxiom α φ) = ⊤ := by
  cases φ with
  | atom _ => rfl
  | neg _ | imp _ _ | and _ _ | or _ _ | box _ | dia _ | knows _ _ =>
      exact bool_compl_inf_compl_eq_top _

private lemma noDistBoolEval_nck {Agent : Type u} {Atom : Type v}
    (α : Agent) (φ : Formula Agent Atom) :
    noDistBoolEval (nckAxiom α φ) = ⊤ :=
  bool_compl_inf_compl_eq_top (noDistBoolEval φ)

/-- **Countermodel for Lemma 3 (`lem:negneg-dist`) without `DIST`:** Over $\Gamma_{\mathrm{Const}}$
(even together with **NCK**), $(\neg\neg K_\alpha p) \land (\neg\neg K_\alpha q)$ does not derive
$\neg\neg K_\alpha (p \land q)$ in $\Sigma$. This verifies that the printed statement of Lemma 3
requires $\Gamma_{\mathrm{Const}}^+$ (specifically **DIST**, used in Step 4 of its proof). -/
theorem note_lem_negneg_dist_requires_dist {Agent : Type u} {Atom : Type v}
    (α : Agent) (p q : Atom) :
    ¬ SigmaDerives
      (gammaConst Agent Atom ∪ nckSet Agent Atom ∪
        {(((Formula.atom p).knows α).neg.neg).and (((Formula.atom q).knows α).neg.neg)})
      (((((Formula.atom p).and (Formula.atom q)).knows α).neg.neg)) := by
  intro hderiv
  have htop : (noDistBoolValuation Agent Atom).eval
      (((((Formula.atom p).and (Formula.atom q)).knows α).neg.neg)) = ⊤ := by
    apply sigmaDerives_heyting_sound (noDistBoolValuation Agent Atom) _ hderiv
    intro θ hθ
    rcases hθ with ((⟨β, φ, rfl⟩ | ⟨β, φ, rfl⟩) | ⟨β, φ, rfl⟩) | rfl
    · exact noDistBoolEval_const β φ
    · exact noDistBoolEval_kcont β φ
    · exact noDistBoolEval_nck β φ
    · rfl
  change (false : Bool) = true at htop
  cases htop

end HeytingSoundness

end Papers.arxiv_2009_00321
