module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiatu Li, "Formalization of PAL$\cdot$S5 in
   Proof Assistant", arXiv:2012.09388, https://arxiv.org/abs/2012.09388. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09388.Defs

/-!
# Hilbert-Style Proof System for S5 and Soundness

This module formalizes the Hilbert-style proof system for multi-agent modal logic S5 from
Section 3.3 and Appendix A (Table 1) of Jiatu Li,
*Formalization of PAL·S5 in Proof Assistant* (`arXiv:2012.09388`), proves soundness over all S5
Kripke models in arbitrary universes, and proves that the three redundant axioms (`S2'`, `S3'`,
`Conjmp`) and five redundant rules (`Conj`, `Conjl`, `Conjr`, `Uncurry`, `Curry`) are derivable
from the seven necessary axioms and two necessary rules (`ProvableNecessary`).

Note that Table 1 prints `Trans` as `□_i □_i φ → □_i φ` (sound as an instance of `Ref`), while
positive introspection `□_i φ → □_i □_i φ` (`provable_ax4`) is derivable from `S1`–`S3`, `Distr`,
`Ref`, `Sym`, `MP`, and `Truth`.

## Main definitions

* `Papers.arxiv_2012_09388.Proof` — explicit proof terms for all 10 axioms and 7 rules of
  Table 1 (Section 3.3 and Appendix A).
* `Papers.arxiv_2012_09388.ProofOf` — typing judgment verifying that a proof term proves a
  given sentence (Section 3.3).
* `Papers.arxiv_2012_09388.Provable` — provability `⊢ φ := ∃ pf, ProofOf pf φ` (Section 3.3).
* `Papers.arxiv_2012_09388.ProvableNecessary` — provability using only the 7 necessary axioms
  and 2 necessary rules of Table 1.

## Main results

* `Papers.arxiv_2012_09388.id_provable` — formal derivation of `⊢ φ → φ` using the explicit
  proof term from Section 3.3.
* `Papers.arxiv_2012_09388.provable_ax4` — derivability of positive introspection
  `⊢ □_i φ → □_i □_i φ` from the necessary axioms.
* `Papers.arxiv_2012_09388.provable_iff_necessary` — equivalence between the full 10-axiom,
  7-rule proof system and the 7-axiom, 2-rule necessary subsystem (Appendix A).
* `Papers.arxiv_2012_09388.soundness_model` and `Papers.arxiv_2012_09388.soundness` —
  soundness of the full Hilbert S5 proof system over all S5 models (Section 5 and Appendix A).
-/

public section

namespace Papers.arxiv_2012_09388

universe u v w

/-- Proof terms for the Hilbert-style S5 proof system (`arXiv:2012.09388`, Section 3.3 and
Appendix A, Table 1), separating proof syntax from the correctness predicate `ProofOf`. -/
inductive Proof (α : Type u) (agent : Type v) : Type (max u v)
  /-- Necessary axiom `S1`: `φ → ψ → φ`. -/
  | ax1 (φ ψ : Sentence α agent) : Proof α agent
  /-- Necessary axiom `S2`: `(φ → ψ → γ) → (φ → ψ) → φ → γ`. -/
  | ax2 (φ ψ γ : Sentence α agent) : Proof α agent
  /-- Necessary axiom `S3`: `¬¬φ → φ`. -/
  | ax3 (φ : Sentence α agent) : Proof α agent
  /-- Necessary axiom `Distr`: `□_i(φ → ψ) → □_i φ → □_i ψ`. -/
  | distr (i : agent) (φ ψ : Sentence α agent) : Proof α agent
  /-- Necessary axiom `Ref`: `□_i φ → φ`. -/
  | ref (i : agent) (φ : Sentence α agent) : Proof α agent
  /-- Necessary axiom `Trans` (Table 1): `□_i □_i φ → □_i φ`. -/
  | trans (i : agent) (φ : Sentence α agent) : Proof α agent
  /-- Necessary axiom `Sym`: `¬□_i φ → □_i (¬□_i φ)`. -/
  | sym (i : agent) (φ : Sentence α agent) : Proof α agent
  /-- Necessary rule `MP` (modus ponens). -/
  | mp : Proof α agent → Proof α agent → Proof α agent
  /-- Necessary rule `Truth` (necessitation). -/
  | truth (i : agent) : Proof α agent → Proof α agent
  /-- Redundant axiom `S2'`: `φ → ¬¬φ`. -/
  | ax2' (φ : Sentence α agent) : Proof α agent
  /-- Redundant axiom `S3'`: `(φ → ψ) → (¬φ → ψ) → ψ`. -/
  | ax3' (φ ψ : Sentence α agent) : Proof α agent
  /-- Redundant axiom `Conjmp`: `(φ → ψ) ∧ φ → ψ`. -/
  | conjmp (φ ψ : Sentence α agent) : Proof α agent
  /-- Redundant rule `Conj`: weakening of finite conjunction antecedents. -/
  | conj (Γ₁ Γ₂ : List (Sentence α agent)) : Proof α agent → Proof α agent
  /-- Redundant rule `Conjl`: left weakening of conjunction antecedents. -/
  | conjl (ψ : Sentence α agent) : Proof α agent → Proof α agent
  /-- Redundant rule `Conjr`: right weakening of conjunction antecedents. -/
  | conjr (φ : Sentence α agent) : Proof α agent → Proof α agent
  /-- Redundant rule `Uncurry`: `φ → ψ → γ` implies `φ ∧ ψ → γ`. -/
  | uncurry : Proof α agent → Proof α agent
  /-- Redundant rule `Curry`: `φ ∧ ψ → γ` implies `φ → ψ → γ`. -/
  | curry : Proof α agent → Proof α agent

variable {α : Type u} {agent : Type v}

/-- Typing judgment `ProofOf pf φ` asserting that proof term `pf` is a valid derivation of `φ`
in the Table 1 Hilbert-style S5 proof system (`arXiv:2012.09388`, Section 3.3 and Appendix A). -/
inductive ProofOf : Proof α agent → Sentence α agent → Prop
  /-- Axiom `S1`: `φ → ψ → φ`. -/
  | ax1 (φ ψ : Sentence α agent) :
      ProofOf (.ax1 φ ψ) (.imply φ (.imply ψ φ))
  /-- Axiom `S2`: `(φ → ψ → γ) → (φ → ψ) → φ → γ`. -/
  | ax2 (φ ψ γ : Sentence α agent) :
      ProofOf (.ax2 φ ψ γ)
        (.imply (.imply φ (.imply ψ γ)) (.imply (.imply φ ψ) (.imply φ γ)))
  /-- Axiom `S3`: `¬¬φ → φ`. -/
  | ax3 (φ : Sentence α agent) :
      ProofOf (.ax3 φ) (.imply φ.neg.neg φ)
  /-- Axiom `Distr`: `□_i(φ → ψ) → □_i φ → □_i ψ`. -/
  | distr (i : agent) (φ ψ : Sentence α agent) :
      ProofOf (.distr i φ ψ) (.imply (.box i (.imply φ ψ)) (.imply (.box i φ) (.box i ψ)))
  /-- Axiom `Ref`: `□_i φ → φ`. -/
  | ref (i : agent) (φ : Sentence α agent) :
      ProofOf (.ref i φ) (.imply (.box i φ) φ)
  /-- Axiom `Trans` (Table 1): `□_i □_i φ → □_i φ`. -/
  | trans (i : agent) (φ : Sentence α agent) :
      ProofOf (.trans i φ) (.imply (.box i (.box i φ)) (.box i φ))
  /-- Axiom `Sym`: `¬□_i φ → □_i (¬□_i φ)`. -/
  | sym (i : agent) (φ : Sentence α agent) :
      ProofOf (.sym i φ) (.imply (Sentence.box i φ).neg (.box i (Sentence.box i φ).neg))
  /-- Rule `MP`: if `⊢ φ → ψ` and `⊢ φ`, then `⊢ ψ`. -/
  | mp {pf₁ pf₂ : Proof α agent} {φ ψ : Sentence α agent} :
      ProofOf pf₁ (.imply φ ψ) → ProofOf pf₂ φ → ProofOf (.mp pf₁ pf₂) ψ
  /-- Rule `Truth`: if `⊢ φ`, then `⊢ □_i φ`. -/
  | truth (i : agent) {pf : Proof α agent} {φ : Sentence α agent} :
      ProofOf pf φ → ProofOf (.truth i pf) (.box i φ)
  /-- Redundant axiom `S2'`: `φ → ¬¬φ`. -/
  | ax2' (φ : Sentence α agent) :
      ProofOf (.ax2' φ) (.imply φ φ.neg.neg)
  /-- Redundant axiom `S3'`: `(φ → ψ) → (¬φ → ψ) → ψ`. -/
  | ax3' (φ ψ : Sentence α agent) :
      ProofOf (.ax3' φ ψ) (.imply (.imply φ ψ) (.imply (.imply φ.neg ψ) ψ))
  /-- Redundant axiom `Conjmp`: `(φ → ψ) ∧ φ → ψ`. -/
  | conjmp (φ ψ : Sentence α agent) :
      ProofOf (.conjmp φ ψ) (.imply ((Sentence.imply φ ψ).and φ) ψ)
  /-- Redundant rule `Conj`: if `⊢ ⋀ Γ₁ → ψ` and `Γ₁ ⊆ Γ₂`, then `⊢ ⋀ Γ₂ → ψ`. -/
  | conj {Γ₁ Γ₂ : List (Sentence α agent)} {pf : Proof α agent} {ψ : Sentence α agent} :
      (∀ x ∈ Γ₁, x ∈ Γ₂) →
      ProofOf pf (.imply (.bigAnd Γ₁) ψ) →
      ProofOf (.conj Γ₁ Γ₂ pf) (.imply (.bigAnd Γ₂) ψ)
  /-- Redundant rule `Conjl`: if `⊢ φ → γ`, then `⊢ φ ∧ ψ → γ`. -/
  | conjl (ψ : Sentence α agent) {pf : Proof α agent} {φ γ : Sentence α agent} :
      ProofOf pf (.imply φ γ) → ProofOf (.conjl ψ pf) (.imply (φ.and ψ) γ)
  /-- Redundant rule `Conjr`: if `⊢ ψ → γ`, then `⊢ φ ∧ ψ → γ`. -/
  | conjr (φ : Sentence α agent) {pf : Proof α agent} {ψ γ : Sentence α agent} :
      ProofOf pf (.imply ψ γ) → ProofOf (.conjr φ pf) (.imply (φ.and ψ) γ)
  /-- Redundant rule `Uncurry`: if `⊢ φ → ψ → γ`, then `⊢ φ ∧ ψ → γ`. -/
  | uncurry {pf : Proof α agent} {φ ψ γ : Sentence α agent} :
      ProofOf pf (.imply φ (.imply ψ γ)) → ProofOf (.uncurry pf) (.imply (φ.and ψ) γ)
  /-- Redundant rule `Curry`: if `⊢ φ ∧ ψ → γ`, then `⊢ φ → ψ → γ`. -/
  | curry {pf : Proof α agent} {φ ψ γ : Sentence α agent} :
      ProofOf pf (.imply (φ.and ψ) γ) → ProofOf (.curry pf) (.imply φ (.imply ψ γ))

/-- Provability `⊢ φ` in the Hilbert-style S5 proof system (`arXiv:2012.09388`, Section 3.3). -/
def Provable (φ : Sentence α agent) : Prop :=
  ∃ pf : Proof α agent, ProofOf pf φ

/-- Characterization of `Provable`. -/
theorem provable_iff (φ : Sentence α agent) :
    Provable φ ↔ ∃ pf : Proof α agent, ProofOf pf φ := by
  exact Iff.rfl

/-- Explicit proof of `⊢ φ → φ` matching Section 3.3 (`id_provable`) of `arXiv:2012.09388`. -/
theorem id_provable (φ : Sentence α agent) : Provable (.imply φ φ) :=
  ⟨.mp (.mp (.ax2 φ (.imply φ φ) φ) (.ax1 φ (.imply φ φ))) (.ax1 φ φ),
    .mp (.mp (.ax2 φ (.imply φ φ) φ) (.ax1 φ (.imply φ φ))) (.ax1 φ φ)⟩

/-- Provability using strictly the 7 necessary axioms (`S1`, `S2`, `S3`, `Distr`, `Ref`, `Trans`,
`Sym`) and 2 necessary rules (`MP`, `Truth`) of Table 1 (`arXiv:2012.09388`, Appendix A). -/
inductive ProvableNecessary : Sentence α agent → Prop
  /-- Necessary axiom `S1`. -/
  | ax1 (φ ψ : Sentence α agent) :
      ProvableNecessary (.imply φ (.imply ψ φ))
  /-- Necessary axiom `S2`. -/
  | ax2 (φ ψ γ : Sentence α agent) :
      ProvableNecessary (.imply (.imply φ (.imply ψ γ)) (.imply (.imply φ ψ) (.imply φ γ)))
  /-- Necessary axiom `S3`. -/
  | ax3 (φ : Sentence α agent) :
      ProvableNecessary (.imply φ.neg.neg φ)
  /-- Necessary axiom `Distr`. -/
  | distr (i : agent) (φ ψ : Sentence α agent) :
      ProvableNecessary (.imply (.box i (.imply φ ψ)) (.imply (.box i φ) (.box i ψ)))
  /-- Necessary axiom `Ref`. -/
  | ref (i : agent) (φ : Sentence α agent) :
      ProvableNecessary (.imply (.box i φ) φ)
  /-- Necessary axiom `Trans` (Table 1). -/
  | trans (i : agent) (φ : Sentence α agent) :
      ProvableNecessary (.imply (.box i (.box i φ)) (.box i φ))
  /-- Necessary axiom `Sym`. -/
  | sym (i : agent) (φ : Sentence α agent) :
      ProvableNecessary (.imply (Sentence.box i φ).neg (.box i (Sentence.box i φ).neg))
  /-- Necessary rule `MP`. -/
  | mp {φ ψ : Sentence α agent} :
      ProvableNecessary (.imply φ ψ) → ProvableNecessary φ → ProvableNecessary ψ
  /-- Necessary rule `Truth`. -/
  | truth (i : agent) {φ : Sentence α agent} :
      ProvableNecessary φ → ProvableNecessary (.box i φ)

/-- Every formula provable in the necessary subsystem is provable in the full system. -/
theorem ProvableNecessary.toProvable {φ : Sentence α agent} (h : ProvableNecessary φ) :
    Provable φ := by
  induction h with
  | ax1 φ ψ => exact ⟨.ax1 φ ψ, .ax1 φ ψ⟩
  | ax2 φ ψ γ => exact ⟨.ax2 φ ψ γ, .ax2 φ ψ γ⟩
  | ax3 φ => exact ⟨.ax3 φ, .ax3 φ⟩
  | distr i φ ψ => exact ⟨.distr i φ ψ, .distr i φ ψ⟩
  | ref i φ => exact ⟨.ref i φ, .ref i φ⟩
  | trans i φ => exact ⟨.trans i φ, .trans i φ⟩
  | sym i φ => exact ⟨.sym i φ, .sym i φ⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨pf₁, h₁⟩
    rcases ih₂ with ⟨pf₂, h₂⟩
    exact ⟨.mp pf₁ pf₂, .mp h₁ h₂⟩
  | truth i _ ih =>
    rcases ih with ⟨pf, h⟩
    exact ⟨.truth i pf, .truth i h⟩

section DeductionHelpers

/-- Auxiliary Hilbert derivability from a list of hypotheses over `ProvableNecessary`, used to
apply the Deduction Theorem cleanly. -/
private inductive Derives (Γ : List (Sentence α agent)) : Sentence α agent → Prop
  | of_nec {φ : Sentence α agent} : ProvableNecessary φ → Derives Γ φ
  | hyp {φ : Sentence α agent} : φ ∈ Γ → Derives Γ φ
  | mp {φ ψ : Sentence α agent} : Derives Γ (.imply φ ψ) → Derives Γ φ → Derives Γ ψ

private theorem derives_id (Γ : List (Sentence α agent)) (φ : Sentence α agent) :
    Derives Γ (.imply φ φ) :=
  .mp (.mp (.of_nec (.ax2 φ (.imply φ φ) φ)) (.of_nec (.ax1 φ (.imply φ φ))))
    (.of_nec (.ax1 φ φ))

private theorem deduction {Γ : List (Sentence α agent)} {φ ψ : Sentence α agent}
    (h : Derives (φ :: Γ) ψ) : Derives Γ (.imply φ ψ) := by
  induction h with
  | of_nec hψ => exact .mp (.of_nec (.ax1 _ φ)) (.of_nec hψ)
  | hyp hmem =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact derives_id Γ _
    · exact .mp (.of_nec (.ax1 _ φ)) (.hyp hmem')
  | mp _ _ ih₁ ih₂ =>
    exact .mp (.mp (.of_nec (.ax2 φ _ _)) ih₁) ih₂

private theorem derives_nil_to_nec {φ : Sentence α agent} (h : Derives [] φ) :
    ProvableNecessary φ := by
  induction h with
  | of_nec hφ => exact hφ
  | hyp hmem => cases hmem
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private theorem derives_ax3 (Γ : List (Sentence α agent)) {φ : Sentence α agent}
    (h : Derives (φ.neg :: Γ) .perp) : Derives Γ φ := by
  have hnn : Derives Γ φ.neg.neg := by
    rw [Sentence.neg_eq]
    exact deduction h
  exact .mp (.of_nec (.ax3 φ)) hnn

private theorem derives_weaken {Γ Δ : List (Sentence α agent)} {φ : Sentence α agent}
    (hsub : ∀ x ∈ Γ, x ∈ Δ) (h : Derives Γ φ) : Derives Δ φ := by
  induction h with
  | of_nec hφ => exact .of_nec hφ
  | hyp hmem => exact .hyp (hsub _ hmem)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private theorem derives_efq {Γ : List (Sentence α agent)} {φ : Sentence α agent}
    (h : Derives Γ .perp) : Derives Γ φ :=
  derives_ax3 Γ (derives_weaken (fun _ hx ↦ List.mem_cons_of_mem _ hx) h)

private theorem derives_and_left {Γ : List (Sentence α agent)} {φ ψ : Sentence α agent}
    (h : Derives Γ (φ.and ψ)) : Derives Γ φ := by
  apply derives_ax3 Γ
  have h1 : Derives (φ.neg :: Γ) (φ.imply ψ.neg) := by
    apply deduction
    have hbot : Derives (φ :: φ.neg :: Γ) .perp := by
      have hn : Derives (φ :: φ.neg :: Γ) (.imply φ .perp) := by
        rw [← Sentence.neg_eq]
        exact .hyp (List.mem_cons_of_mem _ List.mem_cons_self)
      exact .mp hn (.hyp List.mem_cons_self)
    exact derives_efq hbot
  have h2 : Derives (φ.neg :: Γ) (.imply (φ.imply ψ.neg) .perp) := by
    rw [← Sentence.neg_eq, ← Sentence.and_eq]
    exact derives_weaken (fun _ hx ↦ List.mem_cons_of_mem _ hx) h
  exact .mp h2 h1

private theorem derives_and_right {Γ : List (Sentence α agent)} {φ ψ : Sentence α agent}
    (h : Derives Γ (φ.and ψ)) : Derives Γ ψ := by
  apply derives_ax3 Γ
  have h1 : Derives (ψ.neg :: Γ) (φ.imply ψ.neg) :=
    deduction (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
  have h2 : Derives (ψ.neg :: Γ) (.imply (φ.imply ψ.neg) .perp) := by
    rw [← Sentence.neg_eq, ← Sentence.and_eq]
    exact derives_weaken (fun _ hx ↦ List.mem_cons_of_mem _ hx) h
  exact .mp h2 h1

private theorem derives_neg_intro {Γ : List (Sentence α agent)} {φ : Sentence α agent}
    (h : Derives (φ :: Γ) .perp) : Derives Γ φ.neg := by
  have h' := deduction h
  rwa [← Sentence.neg_eq] at h'

private theorem derives_neg_elim {Γ : List (Sentence α agent)} {φ : Sentence α agent}
    (hneg : Derives Γ φ.neg) (hφ : Derives Γ φ) : Derives Γ .perp := by
  rw [Sentence.neg_eq] at hneg
  exact .mp hneg hφ

private theorem derives_and_intro {Γ : List (Sentence α agent)} {φ ψ : Sentence α agent}
    (hφ : Derives Γ φ) (hψ : Derives Γ ψ) : Derives Γ (φ.and ψ) := by
  rw [Sentence.and_eq]
  apply derives_neg_intro
  have h1 : Derives ((φ.imply ψ.neg) :: Γ) ψ.neg :=
    .mp (.hyp List.mem_cons_self)
      (derives_weaken (fun _ hx ↦ List.mem_cons_of_mem _ hx) hφ)
  exact derives_neg_elim h1 (derives_weaken (fun _ hx ↦ List.mem_cons_of_mem _ hx) hψ)

private theorem derives_bigAnd_mem {Γ : List (Sentence α agent)}
    {l : List (Sentence α agent)} {φ : Sentence α agent}
    (hmem : φ ∈ l) (h : Derives Γ (.bigAnd l)) : Derives Γ φ := by
  induction l with
  | nil => cases hmem
  | cons ψ l ih =>
    rw [Sentence.bigAnd_cons] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact derives_and_left h
    · exact ih hmem' (derives_and_right h)

private theorem derives_bigAnd_intro {Γ : List (Sentence α agent)}
    (l : List (Sentence α agent)) (h : ∀ φ ∈ l, Derives Γ φ) : Derives Γ (.bigAnd l) := by
  induction l with
  | nil =>
    rw [Sentence.bigAnd_nil, Sentence.verum_eq]
    exact derives_id Γ .perp
  | cons φ l ih =>
    rw [Sentence.bigAnd_cons]
    exact derives_and_intro (h φ List.mem_cons_self)
      (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

end DeductionHelpers

section DerivedRules

/-- Derivation of `S2'` (`φ → ¬¬φ`) in the necessary subsystem. -/
theorem provableNecessary_ax2' (φ : Sentence α agent) :
    ProvableNecessary (.imply φ φ.neg.neg) := by
  apply derives_nil_to_nec
  apply deduction
  rw [Sentence.neg_eq]
  apply deduction
  have hn : Derives (φ.neg :: φ :: []) (.imply φ .perp) := by
    rw [← Sentence.neg_eq]
    exact .hyp List.mem_cons_self
  exact .mp hn (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Derivation of `S3'` (`(φ → ψ) → (¬φ → ψ) → ψ`) in the necessary subsystem. -/
theorem provableNecessary_ax3' (φ ψ : Sentence α agent) :
    ProvableNecessary (.imply (.imply φ ψ) (.imply (.imply φ.neg ψ) ψ)) := by
  apply derives_nil_to_nec
  apply deduction
  apply deduction
  apply derives_ax3
  have hnφ : Derives [ψ.neg, φ.neg.imply ψ, φ.imply ψ] φ.neg := by
    apply derives_neg_intro
    have hψ : Derives [φ, ψ.neg, φ.neg.imply ψ, φ.imply ψ] ψ :=
      .mp (φ := φ) (.hyp (by simp)) (.hyp (by simp))
    exact derives_neg_elim (.hyp (by simp)) hψ
  have hψ : Derives [ψ.neg, φ.neg.imply ψ, φ.imply ψ] ψ :=
    .mp (φ := φ.neg) (.hyp (by simp)) hnφ
  exact derives_neg_elim (.hyp (by simp)) hψ

/-- Derivation of `Conjmp` (`(φ → ψ) ∧ φ → ψ`) in the necessary subsystem. -/
theorem provableNecessary_conjmp (φ ψ : Sentence α agent) :
    ProvableNecessary (.imply ((Sentence.imply φ ψ).and φ) ψ) := by
  apply derives_nil_to_nec
  apply deduction
  have h : Derives [((Sentence.imply φ ψ).and φ)] ((Sentence.imply φ ψ).and φ) :=
    .hyp List.mem_cons_self
  exact .mp (derives_and_left h) (derives_and_right h)

/-- Derivation of rule `Conj` in the necessary subsystem. -/
theorem provableNecessary_conj {Γ₁ Γ₂ : List (Sentence α agent)} {ψ : Sentence α agent}
    (hsub : ∀ x ∈ Γ₁, x ∈ Γ₂) (h : ProvableNecessary (.imply (.bigAnd Γ₁) ψ)) :
    ProvableNecessary (.imply (.bigAnd Γ₂) ψ) := by
  apply derives_nil_to_nec
  apply deduction
  have h₁ : Derives [.bigAnd Γ₂] (.bigAnd Γ₁) :=
    derives_bigAnd_intro Γ₁ fun x hx ↦ derives_bigAnd_mem (hsub x hx) (.hyp List.mem_cons_self)
  exact .mp (.of_nec h) h₁

/-- Derivation of rule `Conjl` in the necessary subsystem. -/
theorem provableNecessary_conjl (ψ : Sentence α agent) {φ γ : Sentence α agent}
    (h : ProvableNecessary (.imply φ γ)) :
    ProvableNecessary (.imply (φ.and ψ) γ) := by
  apply derives_nil_to_nec
  apply deduction
  exact .mp (.of_nec h) (derives_and_left (.hyp List.mem_cons_self))

/-- Derivation of rule `Conjr` in the necessary subsystem. -/
theorem provableNecessary_conjr (φ : Sentence α agent) {ψ γ : Sentence α agent}
    (h : ProvableNecessary (.imply ψ γ)) :
    ProvableNecessary (.imply (φ.and ψ) γ) := by
  apply derives_nil_to_nec
  apply deduction
  exact .mp (.of_nec h) (derives_and_right (.hyp List.mem_cons_self))

/-- Derivation of rule `Uncurry` in the necessary subsystem. -/
theorem provableNecessary_uncurry {φ ψ γ : Sentence α agent}
    (h : ProvableNecessary (.imply φ (.imply ψ γ))) :
    ProvableNecessary (.imply (φ.and ψ) γ) := by
  apply derives_nil_to_nec
  apply deduction
  have hp : Derives [φ.and ψ] (φ.and ψ) := .hyp List.mem_cons_self
  exact .mp (.mp (.of_nec h) (derives_and_left hp)) (derives_and_right hp)

/-- Derivation of rule `Curry` in the necessary subsystem. -/
theorem provableNecessary_curry {φ ψ γ : Sentence α agent}
    (h : ProvableNecessary (.imply (φ.and ψ) γ)) :
    ProvableNecessary (.imply φ (.imply ψ γ)) := by
  apply derives_nil_to_nec
  apply deduction
  apply deduction
  exact .mp (.of_nec h)
    (derives_and_intro (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.hyp List.mem_cons_self))

/-- **Equivalence with the necessary subsystem** (`arXiv:2012.09388`, Appendix A): the three
redundant axioms and five redundant rules of Table 1 are derivable from the seven necessary
axioms and two necessary rules. -/
theorem provable_iff_necessary (φ : Sentence α agent) :
    Provable φ ↔ ProvableNecessary φ := by
  constructor
  · rintro ⟨pf, hpf⟩
    induction hpf with
    | ax1 φ ψ => exact .ax1 φ ψ
    | ax2 φ ψ γ => exact .ax2 φ ψ γ
    | ax3 φ => exact .ax3 φ
    | distr i φ ψ => exact .distr i φ ψ
    | ref i φ => exact .ref i φ
    | trans i φ => exact .trans i φ
    | sym i φ => exact .sym i φ
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | truth i _ ih => exact .truth i ih
    | ax2' φ => exact provableNecessary_ax2' φ
    | ax3' φ ψ => exact provableNecessary_ax3' φ ψ
    | conjmp φ ψ => exact provableNecessary_conjmp φ ψ
    | conj hsub _ ih => exact provableNecessary_conj hsub ih
    | conjl ψ _ ih => exact provableNecessary_conjl ψ ih
    | conjr φ _ ih => exact provableNecessary_conjr φ ih
    | uncurry _ ih => exact provableNecessary_uncurry ih
    | curry _ ih => exact provableNecessary_curry ih
  · exact ProvableNecessary.toProvable

/-- Axiom `S1` (`φ → ψ → φ`) is provable. -/
theorem provable_ax1 (φ ψ : Sentence α agent) : Provable (.imply φ (.imply ψ φ)) :=
  ⟨.ax1 φ ψ, .ax1 φ ψ⟩

/-- Axiom `S2` (`(φ → ψ → γ) → (φ → ψ) → φ → γ`) is provable. -/
theorem provable_ax2 (φ ψ γ : Sentence α agent) :
    Provable (.imply (.imply φ (.imply ψ γ)) (.imply (.imply φ ψ) (.imply φ γ))) :=
  ⟨.ax2 φ ψ γ, .ax2 φ ψ γ⟩

/-- Axiom `Ref` (`□_i φ → φ`) is provable. -/
theorem provable_ref (i : agent) (φ : Sentence α agent) :
    Provable (.imply (.box i φ) φ) :=
  ⟨.ref i φ, .ref i φ⟩

/-- Axiom `Sym` (`¬□_i φ → □_i (¬□_i φ)`) is provable. -/
theorem provable_sym (i : agent) (φ : Sentence α agent) :
    Provable (.imply (Sentence.box i φ).neg (.box i (Sentence.box i φ).neg)) :=
  ⟨.sym i φ, .sym i φ⟩

/-- Modus ponens for `Provable`. -/
theorem Provable.mp {φ ψ : Sentence α agent} (h₁ : Provable (.imply φ ψ)) (h₂ : Provable φ) :
    Provable ψ := by
  rcases h₁ with ⟨pf₁, hpf₁⟩
  rcases h₂ with ⟨pf₂, hpf₂⟩
  exact ⟨.mp pf₁ pf₂, .mp hpf₁ hpf₂⟩

/-- Necessitation (`Truth`) for `Provable`. -/
theorem Provable.truth (i : agent) {φ : Sentence α agent} (h : Provable φ) :
    Provable (.box i φ) := by
  rcases h with ⟨pf, hpf⟩
  exact ⟨.truth i pf, .truth i hpf⟩

/-- Modal distribution (`Distr`) applied to a provable implication. -/
theorem Provable.box_imply (i : agent) {φ ψ : Sentence α agent} (h : Provable (.imply φ ψ)) :
    Provable (.imply (.box i φ) (.box i ψ)) :=
  Provable.mp ⟨.distr i φ ψ, .distr i φ ψ⟩ (Provable.truth i h)

/-- Composition (syllogism) of provable implications. -/
theorem Provable.comp {φ ψ γ : Sentence α agent}
    (h₁ : Provable (.imply φ ψ)) (h₂ : Provable (.imply ψ γ)) :
    Provable (.imply φ γ) := by
  rw [provable_iff_necessary] at h₁ h₂ ⊢
  apply derives_nil_to_nec
  apply deduction
  exact .mp (.of_nec h₂) (.mp (.of_nec h₁) (.hyp List.mem_cons_self))

/-- Contraposition `(φ → ψ) → (¬ψ → ¬φ)` is provable. -/
theorem provable_contrapos (φ ψ : Sentence α agent) :
    Provable (.imply (.imply φ ψ) (.imply ψ.neg φ.neg)) := by
  rw [provable_iff_necessary]
  apply derives_nil_to_nec
  apply deduction
  apply deduction
  apply derives_neg_intro
  have hψ : Derives [φ, ψ.neg, φ.imply ψ] ψ :=
    .mp (φ := φ) (.hyp (by simp)) (.hyp (by simp))
  exact derives_neg_elim (.hyp (by simp)) hψ

/-- Double-negation elimination applied to a provable negated-negated formula. -/
theorem Provable.of_neg_neg {φ : Sentence α agent} (h : Provable φ.neg.neg) : Provable φ :=
  Provable.mp ⟨.ax3 φ, .ax3 φ⟩ h

/-- Ex falso quodlibet `⊢ ⊥ → φ`. -/
theorem provable_efq (φ : Sentence α agent) : Provable (.imply .perp φ) := by
  rw [provable_iff_necessary]
  apply derives_nil_to_nec
  apply deduction
  exact derives_efq (.hyp List.mem_cons_self)

/-- `⊢ ⊤` (truth constant is provable). -/
theorem provable_verum : Provable (Sentence.verum : Sentence α agent) := by
  rw [Sentence.verum_eq]
  exact id_provable .perp

/-- Conjunction introduction `⊢ φ → ψ → φ ∧ ψ`. -/
theorem provable_and_intro (φ ψ : Sentence α agent) :
    Provable (.imply φ (.imply ψ (φ.and ψ))) := by
  rw [provable_iff_necessary]
  apply derives_nil_to_nec
  apply deduction
  apply deduction
  exact derives_and_intro (.hyp (by simp)) (.hyp (by simp))

/-- `⊢ (φ ∧ ψ) → γ` from `⊢ φ → ψ → γ` (`Uncurry` at `Provable` level). -/
theorem Provable.uncurry {φ ψ γ : Sentence α agent} (h : Provable (.imply φ (.imply ψ γ))) :
    Provable (.imply (φ.and ψ) γ) := by
  rcases h with ⟨pf, hpf⟩
  exact ⟨.uncurry pf, .uncurry hpf⟩

/-- `⊢ φ → ψ → γ` from `⊢ (φ ∧ ψ) → γ` (`Curry` at `Provable` level). -/
theorem Provable.curry {φ ψ γ : Sentence α agent} (h : Provable (.imply (φ.and ψ) γ)) :
    Provable (.imply φ (.imply ψ γ)) := by
  rcases h with ⟨pf, hpf⟩
  exact ⟨.curry pf, .curry hpf⟩

/-- `Conj` rule at `Provable` level. -/
theorem Provable.conj {Γ₁ Γ₂ : List (Sentence α agent)} {ψ : Sentence α agent}
    (hsub : ∀ x ∈ Γ₁, x ∈ Γ₂) (h : Provable (.imply (.bigAnd Γ₁) ψ)) :
    Provable (.imply (.bigAnd Γ₂) ψ) := by
  rcases h with ⟨pf, hpf⟩
  exact ⟨.conj Γ₁ Γ₂ pf, .conj hsub hpf⟩

/-- `⊢ (φ → ψ) → (¬φ → ψ) → ψ` (`S3'`). -/
theorem provable_cases (φ ψ : Sentence α agent) :
    Provable (.imply (.imply φ ψ) (.imply (.imply φ.neg ψ) ψ)) :=
  ⟨.ax3' φ ψ, .ax3' φ ψ⟩

/-- Axiom B (`φ → □_i ◇_i φ`) is derivable from the necessary axioms (`Ref`, `Sym`, and
propositional axioms). -/
theorem provable_axB (i : agent) (φ : Sentence α agent) :
    Provable (.imply φ (.box i (.diamond i φ))) := by
  have h1 : Provable (.imply (.box i φ.neg) φ.neg) := ⟨.ref i φ.neg, .ref i φ.neg⟩
  have h2 : Provable (.imply φ.neg.neg (Sentence.box i φ.neg).neg) :=
    Provable.mp (provable_contrapos (.box i φ.neg) φ.neg) h1
  have h3 : Provable (.imply φ (Sentence.box i φ.neg).neg) :=
    Provable.comp ⟨.ax2' φ, .ax2' φ⟩ h2
  have h4 : Provable (.imply (Sentence.box i φ.neg).neg (.box i (Sentence.box i φ.neg).neg)) :=
    ⟨.sym i φ.neg, .sym i φ.neg⟩
  rw [Sentence.diamond_eq]
  exact Provable.comp h3 h4

/-- Positive introspection (Axiom 4: `□_i φ → □_i □_i φ`) is derivable from the necessary
axioms `S1`–`S3`, `Distr`, `Ref`, `Sym`, `MP`, and `Truth`. -/
theorem provable_ax4 (i : agent) (φ : Sentence α agent) :
    Provable (.imply (.box i φ) (.box i (.box i φ))) := by
  have hB : Provable (.imply (.box i φ) (.box i (Sentence.box i (Sentence.box i φ).neg).neg)) := by
    have := provable_axB i (.box i φ)
    rwa [Sentence.diamond_eq] at this
  have hSym : Provable (.imply (Sentence.box i φ).neg (.box i (Sentence.box i φ).neg)) :=
    ⟨.sym i φ, .sym i φ⟩
  have hContra : Provable
      (.imply (Sentence.box i (Sentence.box i φ).neg).neg (Sentence.box i φ).neg.neg) :=
    Provable.mp (provable_contrapos _ _) hSym
  have hInner : Provable (.imply (Sentence.box i (Sentence.box i φ).neg).neg (.box i φ)) :=
    Provable.comp hContra ⟨.ax3 (.box i φ), .ax3 (.box i φ)⟩
  exact Provable.comp hB (Provable.box_imply i hInner)

/-- `□_i` distributes over binary conjunction: `⊢ (□_i φ ∧ □_i ψ) → □_i (φ ∧ ψ)`. -/
theorem provable_box_and_intro (i : agent) (φ ψ : Sentence α agent) :
    Provable (.imply ((Sentence.box i φ).and (.box i ψ)) (.box i (φ.and ψ))) := by
  have h1 : Provable (.imply (.box i φ) (.box i (.imply ψ (φ.and ψ)))) :=
    Provable.box_imply i (provable_and_intro φ ψ)
  have h2 : Provable (.imply (.box i φ) (.imply (.box i ψ) (.box i (φ.and ψ)))) :=
    Provable.comp h1 ⟨.distr i ψ (φ.and ψ), .distr i ψ (φ.and ψ)⟩
  exact Provable.uncurry h2

/-- `□_i` distributes over finite conjunctions:
`⊢ (⋀_{γ ∈ Δ} □_i γ) → □_i (⋀_{γ ∈ Δ} γ)`. -/
theorem provable_bigAnd_box (i : agent) (Δ : List (Sentence α agent)) :
    Provable (.imply (.bigAnd (Δ.map (.box i))) (.box i (.bigAnd Δ))) := by
  induction Δ with
  | nil =>
    rw [List.map_nil, Sentence.bigAnd_nil]
    exact Provable.mp ⟨.ax1 (.box i .verum) .verum, .ax1 (.box i .verum) .verum⟩
      (Provable.truth i provable_verum)
  | cons γ Δ ih =>
    rw [List.map_cons, Sentence.bigAnd_cons, Sentence.bigAnd_cons]
    have hstep : Provable (.imply ((Sentence.box i γ).and (.bigAnd (Δ.map (.box i))))
        ((Sentence.box i γ).and (.box i (.bigAnd Δ)))) := by
      rw [provable_iff_necessary] at ih ⊢
      apply derives_nil_to_nec
      apply deduction
      have hp : Derives [(Sentence.box i γ).and (.bigAnd (Δ.map (.box i)))]
          ((Sentence.box i γ).and (.bigAnd (Δ.map (.box i)))) := .hyp List.mem_cons_self
      exact derives_and_intro (derives_and_left hp) (.mp (.of_nec ih) (derives_and_right hp))
    exact Provable.comp hstep (provable_box_and_intro i γ (.bigAnd Δ))

/-- Modal generalization of finite conjunction implication: if `⊢ (⋀ Δ) → ψ`, then
`⊢ (⋀_{γ ∈ Δ} □_i γ) → □_i ψ`. -/
theorem provable_bigAnd_box_imply (i : agent) {Δ : List (Sentence α agent)}
    {ψ : Sentence α agent} (h : Provable (.imply (.bigAnd Δ) ψ)) :
    Provable (.imply (.bigAnd (Δ.map (.box i))) (.box i ψ)) :=
  Provable.comp (provable_bigAnd_box i Δ) (Provable.box_imply i h)

/-- Singleton conjunction elimination: `⊢ (⋀ [φ]) → φ`. -/
theorem provable_bigAnd_singleton_elim (φ : Sentence α agent) :
    Provable (.imply (.bigAnd [φ]) φ) := by
  rw [Sentence.bigAnd_cons, Sentence.bigAnd_nil]
  rcases id_provable φ with ⟨pf, hpf⟩
  exact ⟨.conjl .verum pf, .conjl .verum hpf⟩

/-- Pair modus ponens under `bigAnd`: `⊢ (⋀ [φ → ψ, φ]) → ψ`. -/
theorem provable_bigAnd_pair_mp (φ ψ : Sentence α agent) :
    Provable (.imply (.bigAnd [.imply φ ψ, φ]) ψ) := by
  rw [provable_iff_necessary]
  apply derives_nil_to_nec
  apply deduction
  have h : Derives [.bigAnd [.imply φ ψ, φ]] (.bigAnd [.imply φ ψ, φ]) := .hyp List.mem_cons_self
  exact .mp (derives_bigAnd_mem List.mem_cons_self h)
    (derives_bigAnd_mem (List.mem_cons_of_mem _ List.mem_cons_self) h)

/-- If `⊢ (⋀ [¬φ]) → ⊥`, then `⊢ φ`. -/
theorem provable_of_bigAnd_singleton_neg_perp {φ : Sentence α agent}
    (h : Provable (.imply (.bigAnd [φ.neg]) .perp)) : Provable φ := by
  rw [Sentence.bigAnd_cons, Sentence.bigAnd_nil] at h
  have hcur : Provable (.imply φ.neg (.imply .verum .perp)) := Provable.curry h
  have htop : Provable (.imply φ.neg .verum) :=
    Provable.mp ⟨.ax1 .verum φ.neg, .ax1 .verum φ.neg⟩ provable_verum
  have hnn : Provable φ.neg.neg := by
    rw [Sentence.neg_eq]
    exact Provable.mp (Provable.mp ⟨.ax2 φ.neg .verum .perp, .ax2 φ.neg .verum .perp⟩ hcur) htop
  exact Provable.of_neg_neg hnn

/-- From `⊢ (⋀ (¬ψ :: Δ)) → ⊥`, derive `⊢ (⋀ Δ) → ψ`. -/
theorem provable_bigAnd_imp_of_cons_neg_perp {Δ : List (Sentence α agent)}
    {ψ : Sentence α agent} (h : Provable (.imply (.bigAnd (ψ.neg :: Δ)) .perp)) :
    Provable (.imply (.bigAnd Δ) ψ) := by
  rw [provable_iff_necessary] at h ⊢
  apply derives_nil_to_nec
  apply deduction
  apply derives_ax3
  have hpair : Derives [ψ.neg, .bigAnd Δ] (.bigAnd (ψ.neg :: Δ)) := by
    rw [Sentence.bigAnd_cons]
    exact derives_and_intro (.hyp List.mem_cons_self)
      (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
  exact .mp (.of_nec h) hpair

end DerivedRules

section Soundness

/-- Every typed proof term `ProofOf pf φ` is valid at every world of every S5 model in any
universe (`arXiv:2012.09388`, Section 5 and Appendix A). -/
theorem proofOf_sound {pf : Proof α agent} {φ : Sentence α agent} (h : ProofOf pf φ) :
    ∀ {W : Type w} (M : Worlds α agent W) (s : W), evaluate M s φ := by
  induction h with
  | ax1 φ ψ =>
    intro _ M s
    simp only [evaluate_imply]
    exact fun hφ _ ↦ hφ
  | ax2 φ ψ γ =>
    intro _ M s
    simp only [evaluate_imply]
    exact fun h1 h2 hφ ↦ h1 hφ (h2 hφ)
  | ax3 φ =>
    intro _ M s
    simp only [evaluate_imply, evaluate_neg]
    intro hnn
    classical
    exact Classical.byContradiction hnn
  | distr i φ ψ =>
    intro _ M s
    simp only [evaluate_imply, evaluate_box]
    exact fun h1 h2 t hview ↦ h1 t hview (h2 t hview)
  | ref i φ =>
    intro _ M s
    simp only [evaluate_imply, evaluate_box]
    exact fun hbox ↦ hbox s (M.refl i s)
  | trans i φ =>
    intro _ M s
    simp only [evaluate_imply, evaluate_box]
    exact fun hbox ↦ hbox s (M.refl i s)
  | sym i φ =>
    intro _ M s
    simp only [evaluate_imply, evaluate_neg, evaluate_box]
    intro hnbox t hview hboxt
    apply hnbox
    intro r hsr
    exact hboxt r (M.trans (M.symm hview) hsr)
  | mp _ _ ih₁ ih₂ =>
    intro _ M s
    exact (evaluate_imply M s _ _).mp (ih₁ M s) (ih₂ M s)
  | truth i _ ih =>
    intro _ M s
    rw [evaluate_box]
    exact fun t _ ↦ ih M t
  | ax2' φ =>
    intro _ M s
    simp only [evaluate_imply, evaluate_neg]
    exact fun hφ hnφ ↦ hnφ hφ
  | ax3' φ ψ =>
    intro _ M s
    simp only [evaluate_imply, evaluate_neg]
    intro h1 h2
    classical
    by_cases hφ : evaluate M s φ
    · exact h1 hφ
    · exact h2 hφ
  | conjmp φ ψ =>
    intro _ M s
    simp only [evaluate_imply, evaluate_and]
    exact fun h ↦ h.1 h.2
  | conj hsub _ ih =>
    intro _ M s
    rw [evaluate_imply, evaluate_bigAnd]
    intro hΓ₂
    exact (evaluate_imply M s _ _).mp (ih M s)
      ((evaluate_bigAnd M s _).mpr fun x hx ↦ hΓ₂ x (hsub x hx))
  | conjl ψ _ ih =>
    intro _ M s
    rw [evaluate_imply, evaluate_and]
    exact fun h ↦ (evaluate_imply M s _ _).mp (ih M s) h.1
  | conjr φ _ ih =>
    intro _ M s
    rw [evaluate_imply, evaluate_and]
    exact fun h ↦ (evaluate_imply M s _ _).mp (ih M s) h.2
  | uncurry _ ih =>
    intro _ M s
    rw [evaluate_imply, evaluate_and]
    exact fun h ↦ (evaluate_imply M s _ _).mp ((evaluate_imply M s _ _).mp (ih M s) h.1) h.2
  | curry _ ih =>
    intro _ M s
    simp only [evaluate_imply]
    intro hφ hψ
    exact (evaluate_imply M s _ _).mp (ih M s) ((evaluate_and M s _ _).mpr ⟨hφ, hψ⟩)

/-- Model-level soundness: every provable sentence holds at every world of every S5 model in any
universe `Type w`. -/
theorem soundness_model {W : Type w} (M : Worlds α agent W) (s : W)
    {φ : Sentence α agent} (h : Provable φ) :
    evaluate M s φ := by
  rcases h with ⟨_, hpf⟩
  exact proofOf_sound hpf M s

/-- **Soundness Theorem** (`arXiv:2012.09388`, Section 5 and Appendix A): every provable sentence
is a tautology. -/
theorem soundness {φ : Sentence α agent} (h : Provable φ) : Tautology φ :=
  (tautology_iff φ).mpr fun _ M s ↦ soundness_model M s h

/-- The S5 proof system is consistent: `⊥` is not provable. -/
theorem not_provable_perp : ¬ Provable (Sentence.perp : Sentence α agent) := by
  intro h
  let M : Worlds α agent Unit :=
    { f := fun _ _ ↦ False
      view := fun _ _ _ ↦ True
      equiv := fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩ }
  exact (evaluate_perp M ()).mp (soundness_model M () h)

end Soundness

end Papers.arxiv_2012_09388

end
