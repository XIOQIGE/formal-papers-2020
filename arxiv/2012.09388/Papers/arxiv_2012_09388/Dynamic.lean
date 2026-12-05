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
# Reduction Axioms and the PAL Recursion Theorem

This module formalizes the four PAL reduction axioms (Equation (1)) and the Recursion Theorem
(Theorem 1 / `thm:recursion`) from Section 4 of Jiatu Li,
*Formalization of PAL·S5 in Proof Assistant* (`arXiv:2012.09388`).

## Main definitions

* `Papers.arxiv_2012_09388.reduceAnnounce` — pushes a single public announcement past a static
  sentence using the four reduction axioms.
* `Papers.arxiv_2012_09388.reduce` — recursively eliminates all public announcement modalities
  from an arbitrary PAL sentence, producing a static sentence.

## Main results

* `Papers.arxiv_2012_09388.recursion_atomProp`, `Papers.arxiv_2012_09388.recursion_perp`,
  `Papers.arxiv_2012_09388.recursion_imply`, `Papers.arxiv_2012_09388.recursion_box` —
  soundness of the four reduction axioms (Section 4, Equation (1)).
* `Papers.arxiv_2012_09388.reduction_lemma` — announcement elimination on static arguments
  (Section 4.2).
* `Papers.arxiv_2012_09388.reduction_dynamics` — **Theorem 1 (Recursion Theorem)**: every PAL
  sentence is logically equivalent to a static (announcement-free) sentence (Sections 1 and 4).
-/

public section

namespace Papers.arxiv_2012_09388

universe u v w

variable {α : Type u} {agent : Type v} {W : Type w}

section ReductionAxioms

/-- Model-level reduction axiom for atomic propositions:
`(M, s) ⊨ [!φ] p ↔ (M, s) ⊨ (φ → p)` (`arXiv:2012.09388`, Equation (1)). -/
theorem evaluate_announce_atomProp (M : Worlds α agent W) (s : W) (φ : Sentence α agent) (p : α) :
    evaluate M s (.announce φ (.atomProp p)) ↔ evaluate M s (.imply φ (.atomProp p)) := by
  rw [evaluate_announce, evaluate_imply, evaluate_atomProp, evaluate_atomProp, Worlds.restrict_f]

/-- Model-level reduction axiom for contradiction:
`(M, s) ⊨ [!φ] ⊥ ↔ (M, s) ⊨ (φ → ⊥)` (`arXiv:2012.09388`, Equation (1)). -/
theorem evaluate_announce_perp (M : Worlds α agent W) (s : W) (φ : Sentence α agent) :
    evaluate M s (.announce φ .perp) ↔ evaluate M s (.imply φ .perp) := by
  rw [evaluate_announce, evaluate_imply, evaluate_perp, evaluate_perp]

/-- Model-level reduction axiom for implication:
`(M, s) ⊨ [!φ](ψ → γ) ↔ (M, s) ⊨ ([!φ]ψ → [!φ]γ)` (`arXiv:2012.09388`, Equation (1)). -/
theorem evaluate_announce_imply (M : Worlds α agent W) (s : W) (φ ψ γ : Sentence α agent) :
    evaluate M s (.announce φ (.imply ψ γ)) ↔
      evaluate M s (.imply (.announce φ ψ) (.announce φ γ)) := by
  rw [evaluate_announce, evaluate_imply, evaluate_imply, evaluate_announce, evaluate_announce]
  constructor
  · intro h hψ hφ
    exact h hφ (hψ hφ)
  · intro h hφ hψ
    exact h (fun _ ↦ hψ) hφ

/-- Model-level reduction axiom for knowledge:
`(M, s) ⊨ [!φ] □_i ψ ↔ (M, s) ⊨ (φ → □_i [!φ] ψ)` (`arXiv:2012.09388`, Equation (1)). -/
theorem evaluate_announce_box (M : Worlds α agent W) (s : W) (φ : Sentence α agent) (i : agent)
    (ψ : Sentence α agent) :
    evaluate M s (.announce φ (.box i ψ)) ↔
      evaluate M s (.imply φ (.box i (.announce φ ψ))) := by
  rw [evaluate_announce, evaluate_box, evaluate_imply, evaluate_box]
  constructor
  · intro h hφ t hview
    rw [evaluate_announce]
    intro hφt
    exact h hφ t ((M.restrict_view_of_pred hφ i t).mpr ⟨hview, hφt⟩)
  · intro h hφ t hview
    obtain ⟨hM, hφt⟩ := (M.restrict_view_of_pred hφ i t).mp hview
    exact (evaluate_announce M t φ ψ).mp (h hφ t hM) hφt

/-- Reduction axiom for atomic propositions: `[!φ] p ≡ φ → p`
(`arXiv:2012.09388`, Section 4, Equation (1)). -/
theorem recursion_atomProp (φ : Sentence α agent) (p : α) :
    LogEquiv (.announce φ (.atomProp p)) (.imply φ (.atomProp p)) :=
  (logEquiv_iff _ _).mpr fun _ M s ↦ evaluate_announce_atomProp M s φ p

/-- Reduction axiom for contradiction: `[!φ] ⊥ ≡ φ → ⊥`
(`arXiv:2012.09388`, Section 4, Equation (1)). -/
theorem recursion_perp (φ : Sentence α agent) :
    LogEquiv (.announce φ .perp) (.imply φ .perp) :=
  (logEquiv_iff _ _).mpr fun _ M s ↦ evaluate_announce_perp M s φ

/-- Reduction axiom for implication: `[!φ](ψ → γ) ≡ ([!φ]ψ) → ([!φ]γ)`
(`arXiv:2012.09388`, Section 4.1, `recursion_imply`). -/
theorem recursion_imply (φ ψ γ : Sentence α agent) :
    LogEquiv (.announce φ (.imply ψ γ)) (.imply (.announce φ ψ) (.announce φ γ)) :=
  (logEquiv_iff _ _).mpr fun _ M s ↦ evaluate_announce_imply M s φ ψ γ

/-- Reduction axiom for knowledge: `[!φ] □_i ψ ≡ φ → □_i [!φ] ψ`
(`arXiv:2012.09388`, Section 4, Equation (1)). -/
theorem recursion_box (φ : Sentence α agent) (i : agent) (ψ : Sentence α agent) :
    LogEquiv (.announce φ (.box i ψ)) (.imply φ (.box i (.announce φ ψ))) :=
  (logEquiv_iff _ _).mpr fun _ M s ↦ evaluate_announce_box M s φ i ψ

/-- Alternative textbook form of the knowledge reduction axiom noted in Footnote 4 of
`arXiv:2012.09388`: `[!φ] □_i ψ ≡ φ → □_i (φ → [!φ] ψ)`. -/
theorem recursion_box_alt (φ : Sentence α agent) (i : agent) (ψ : Sentence α agent) :
    LogEquiv (.announce φ (.box i ψ)) (.imply φ (.box i (.imply φ (.announce φ ψ)))) := by
  refine (recursion_box φ i ψ).trans ?_
  rw [logEquiv_iff]
  intro W M s
  rw [evaluate_imply, evaluate_imply, evaluate_box, evaluate_box]
  refine imp_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [evaluate_imply, evaluate_announce]
  exact ⟨fun h _ ↦ h, fun h hφ ↦ h hφ hφ⟩

end ReductionAxioms

section RecursionTheorem

/-- Eliminates an outer public announcement `[!φ] ψ` when `ψ` is static, following the four
reduction axioms of Equation (1) (`arXiv:2012.09388`, Section 4.2). -/
def reduceAnnounce (φ : Sentence α agent) : Sentence α agent → Sentence α agent
  | .atomProp p => .imply φ (.atomProp p)
  | .perp => .imply φ .perp
  | .imply ψ γ => .imply (reduceAnnounce φ ψ) (reduceAnnounce φ γ)
  | .box i ψ => .imply φ (.box i (reduceAnnounce φ ψ))
  | .announce ψ γ => .announce φ (.announce ψ γ)

/-- Reduction of an announcement over an atomic proposition. -/
@[simp]
theorem reduceAnnounce_atomProp (φ : Sentence α agent) (p : α) :
    reduceAnnounce φ (.atomProp p) = .imply φ (.atomProp p) := by rfl

/-- Reduction of an announcement over `⊥`. -/
@[simp]
theorem reduceAnnounce_perp (φ : Sentence α agent) :
    reduceAnnounce φ .perp = .imply φ .perp := by rfl

/-- Reduction of an announcement over an implication. -/
@[simp]
theorem reduceAnnounce_imply (φ ψ γ : Sentence α agent) :
    reduceAnnounce φ (.imply ψ γ) = .imply (reduceAnnounce φ ψ) (reduceAnnounce φ γ) := by rfl

/-- Reduction of an announcement over a knowledge modality. -/
@[simp]
theorem reduceAnnounce_box (φ : Sentence α agent) (i : agent) (ψ : Sentence α agent) :
    reduceAnnounce φ (.box i ψ) = .imply φ (.box i (reduceAnnounce φ ψ)) := by rfl

/-- `reduceAnnounce φ ψ` is static whenever both `φ` and `ψ` are static. -/
theorem static_reduceAnnounce {φ ψ : Sentence α agent}
    (hφ : Sentence.Static φ) (hψ : Sentence.Static ψ) :
    Sentence.Static (reduceAnnounce φ ψ) := by
  induction hψ with
  | atomProp p => exact .imply hφ (.atomProp p)
  | perp => exact .imply hφ .perp
  | imply _ _ ih₁ ih₂ => exact .imply ih₁ ih₂
  | box i _ ih => exact .imply hφ (.box i ih)

/-- Model-level soundness of `reduceAnnounce` for static bodies across all universes. -/
theorem evaluate_reduceAnnounce {φ ψ : Sentence α agent} (hψ : Sentence.Static ψ) :
    ∀ {W : Type w} (M : Worlds α agent W) (s : W),
      evaluate M s (.announce φ ψ) ↔ evaluate M s (reduceAnnounce φ ψ) := by
  induction hψ with
  | atomProp p =>
    intro _ M s
    exact evaluate_announce_atomProp M s φ p
  | perp =>
    intro _ M s
    exact evaluate_announce_perp M s φ
  | imply _ _ ih₁ ih₂ =>
    intro _ M s
    rw [evaluate_announce_imply, reduceAnnounce_imply, evaluate_imply, evaluate_imply,
      ih₁ M s, ih₂ M s]
  | box i _ ih =>
    intro _ M s
    rw [evaluate_announce_box, reduceAnnounce_box, evaluate_imply, evaluate_imply,
      evaluate_box, evaluate_box]
    exact imp_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ih M t

/-- **Reduction Lemma** (`arXiv:2012.09388`, Section 4.2, `reduction_lemma`): if `φ` and `ψ` are
both static, then `[!φ] ψ` is logically equivalent to a static sentence `γ`. -/
theorem reduction_lemma (φ ψ : Sentence α agent)
    (hφ : Sentence.Static φ) (hψ : Sentence.Static ψ) :
    ∃ γ : Sentence α agent, LogEquiv (.announce φ ψ) γ ∧ Sentence.Static γ :=
  ⟨reduceAnnounce φ ψ, (logEquiv_iff _ _).mpr fun _ M s ↦ evaluate_reduceAnnounce hψ M s,
    static_reduceAnnounce hφ hψ⟩

/-- Recursively eliminates all public announcement modalities from a PAL sentence
(`arXiv:2012.09388`, Section 4.2). -/
def reduce : Sentence α agent → Sentence α agent
  | .atomProp p => .atomProp p
  | .perp => .perp
  | .imply φ ψ => .imply (reduce φ) (reduce ψ)
  | .box i φ => .box i (reduce φ)
  | .announce φ ψ => reduceAnnounce (reduce φ) (reduce ψ)

/-- `reduce` fixes atomic propositions. -/
@[simp]
theorem reduce_atomProp (p : α) :
    reduce (.atomProp p : Sentence α agent) = .atomProp p := by rfl

/-- `reduce` fixes `⊥`. -/
@[simp]
theorem reduce_perp :
    reduce (.perp : Sentence α agent) = .perp := by rfl

/-- `reduce` distributes over implication. -/
@[simp]
theorem reduce_imply (φ ψ : Sentence α agent) :
    reduce (.imply φ ψ) = .imply (reduce φ) (reduce ψ) := by rfl

/-- `reduce` distributes over `□_i`. -/
@[simp]
theorem reduce_box (i : agent) (φ : Sentence α agent) :
    reduce (.box i φ) = .box i (reduce φ) := by rfl

/-- `reduce` eliminates public announcements via `reduceAnnounce`. -/
@[simp]
theorem reduce_announce (φ ψ : Sentence α agent) :
    reduce (.announce φ ψ) = reduceAnnounce (reduce φ) (reduce ψ) := by rfl

/-- Every reduced sentence is static. -/
theorem static_reduce (φ : Sentence α agent) : Sentence.Static (reduce φ) := by
  induction φ with
  | atomProp p => exact .atomProp p
  | perp => exact .perp
  | imply _ _ ihφ ihψ => exact .imply ihφ ihψ
  | box i _ ih => exact .box i ih
  | announce _ _ ihφ ihψ => exact static_reduceAnnounce ihφ ihψ

/-- `reduce` is the identity on already-static sentences. -/
theorem reduce_eq_self_of_static {φ : Sentence α agent} (h : Sentence.Static φ) :
    reduce φ = φ := by
  induction h with
  | atomProp _ => rfl
  | perp => rfl
  | imply _ _ ih₁ ih₂ => rw [reduce_imply, ih₁, ih₂]
  | box i _ ih => rw [reduce_box, ih]

/-- Model-level equivalence between any PAL sentence `φ` and its static reduction `reduce φ`,
holding over S5 models in every universe `Type w`. -/
theorem evaluate_reduce (φ : Sentence α agent) :
    ∀ {W : Type w} (M : Worlds α agent W) (s : W),
      evaluate M s φ ↔ evaluate M s (reduce φ) := by
  induction φ with
  | atomProp _ =>
    intro _ _ _
    exact Iff.rfl
  | perp =>
    intro _ _ _
    exact Iff.rfl
  | imply φ ψ ihφ ihψ =>
    intro _ M s
    rw [reduce_imply, evaluate_imply, evaluate_imply, ihφ M s, ihψ M s]
  | box i φ ih =>
    intro _ M s
    rw [reduce_box, evaluate_box, evaluate_box]
    exact forall₂_congr fun t _ ↦ ih M t
  | announce φ ψ ihφ ihψ =>
    intro _ M s
    rw [reduce_announce]
    have hPred : (fun t ↦ evaluate M t φ) = (fun t ↦ evaluate M t (reduce φ)) := by
      funext t
      exact propext (ihφ M t)
    have hAnn : evaluate M s (.announce φ ψ) ↔ evaluate M s (.announce (reduce φ) (reduce ψ)) := by
      rw [evaluate_announce, evaluate_announce, hPred]
      exact imp_congr (ihφ M s) (ihψ (M.restrict (fun t ↦ evaluate M t (reduce φ))) s)
    exact hAnn.trans (evaluate_reduceAnnounce (static_reduce ψ) M s)

/-- Logical equivalence `φ ≡ reduce φ`. -/
theorem logEquiv_reduce (φ : Sentence α agent) : LogEquiv φ (reduce φ) :=
  (logEquiv_iff _ _).mpr fun _ M s ↦ evaluate_reduce φ M s

/-- **Theorem 1 (Recursion Theorem)** (`arXiv:2012.09388`, `thm:recursion`, Sections 1 and 4,
`reduction_dynamics`): for any PAL sentence `φ`, there exists a static (announcement-free)
sentence `ψ` that is logically equivalent to `φ`. -/
theorem reduction_dynamics (φ : Sentence α agent) :
    ∃ ψ : Sentence α agent, LogEquiv φ ψ ∧ Sentence.Static ψ :=
  ⟨reduce φ, logEquiv_reduce φ, static_reduce φ⟩

/-- Arbitrary-universe strengthening of Theorem 1 (Recursion Theorem): for any PAL sentence `φ`,
there exists a static sentence `ψ` sharing the same truth value as `φ` in all S5 models of any
universe `Type w`. -/
theorem reduction_dynamics_univ (φ : Sentence α agent) :
    ∃ ψ : Sentence α agent,
      (∀ (W : Type w) (M : Worlds α agent W) (s : W), evaluate M s φ ↔ evaluate M s ψ) ∧
      Sentence.Static ψ :=
  ⟨reduce φ, fun _ M s ↦ evaluate_reduce φ M s, static_reduce φ⟩

end RecursionTheorem

end Papers.arxiv_2012_09388

end
