module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gidon Ernst, "A Complete Approach to Loop
   Verification with Invariants and Summaries", arXiv:2010.05812,
   https://arxiv.org/abs/2010.05812. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05812.InvariantsAndSummaries

/-!
# Bridging Between Loop Invariants and Loop Summaries

This module formalizes Section 4 (`sec:bridge`, `main.tex:900-1080`) of Gidon Ernst,
"A Complete Approach to Loop Verification with Invariants and Summaries" (`arXiv:2010.05812`),
including semantic/syntactic equivalence corollaries, constructive lifting and lowering
translations, and the combined approach (together with compiling counterexamples to two
statement discrepancies in `main.tex:1062` and `main.tex:1070-1074`, plus the sharp repair).

## Main definitions

- `Papers.arxiv_2010_05812.liftInvariant`: lifted invariant
  `I(s) := ∃ s₀, P(s₀) ∧ J(s) ∧ ∀ s_n, R(s, s_n) → R(s₀, s_n)` (Equation `eq:lift`,
  `main.tex:948`).
- `Papers.arxiv_2010_05812.canonicalSummary`: canonical postcondition summary
  `R(s, s_n) := I(s) → Q(s_n)` (Equation `eq:lower`, `main.tex:1025`).
- `Papers.arxiv_2010_05812.qualifiedSummary`: invariant-qualified summary
  `R'(s, s_n) := I(s) → R(s, s_n)`.
- `Papers.arxiv_2010_05812.IsCombinedVCLiteral`: literal 7 verification conditions printed at
  `main.tex:1053-1068` (with `I(s_n)` in the `break` clause at `main.tex:1062`).
- `Papers.arxiv_2010_05812.IsCombinedVC`: repaired 7 verification conditions of the combined
  approach (with `I(s)` in the `break` clause).

## Main results

- `Papers.arxiv_2010_05812.safe_invariant_iff_summary`: Safe Invariants are Necessary and
  Sufficient (Corollary `cor:semantic`, `main.tex:909-917`).
- `Papers.arxiv_2010_05812.exists_correct_invariant_iff_safe_and_summary`: Coincidence of
  Invariants and Summaries (Corollary `cor:syntactic`, `main.tex:923-932`).
- `Papers.arxiv_2010_05812.lift_summary_to_invariant`: Lifting of Summaries to Invariants
  (Proposition `prop:lift`, `main.tex:942-976`).
- `Papers.arxiv_2010_05812.liftInvariant_functional_collapse`: collapse of the universal
  quantifier in `liftInvariant` when `R(s, s_n) ↔ s_n = f(s)` (`main.tex:997-999`).
- `Papers.arxiv_2010_05812.lower_invariant_to_summary`: Lifting of Postconditions to Summaries
  (Proposition `prop:lower`, `main.tex:1018-1034`).
- `Papers.arxiv_2010_05812.combined_vc_literal_unsound`: counterexample showing the literal
  `I(s_n)` break clause (`main.tex:1062`) makes the combined VCs unsound.
- `Papers.arxiv_2010_05812.combined_vc_literal_prop_counterexample_fwd`,
  `Papers.arxiv_2010_05812.combined_vc_literal_prop_counterexample_bwd`, and
  `Papers.arxiv_2010_05812.combined_vc_literal_prop_exists_counterexample`: counterexamples
  showing that the literal Proposition at `main.tex:1070-1074` (writing `I(s) → Q(s_n)` instead
  of `I(s) → R(s, s_n)`) fails in both directions and even existentially over `R`.
- `Papers.arxiv_2010_05812.coincidence_combined_approach`: sharp repaired Proposition
  "Coincidence of the Combined Approach" (`IsCombinedVC ↔ IsSafeInvariant ∧ IsCorrectSummary`
  for `qualifiedSummary I R`), together with soundness and completeness of the combined approach.
-/

public section

namespace Papers.arxiv_2010_05812

universe u

section Corollaries

variable {S : Type u}

/-- Safe Invariants are Necessary and Sufficient (Corollary `cor:semantic`, `main.tex:909-917`):
given a semantically valid loop `⊨ {P} W(t, B) {Q}`, there exists a correct summary `R` if and
only if there exists a safe invariant `I`. -/
theorem safe_invariant_iff_summary {t : S → Prop} {B : S → Outcome S → Prop} {P Q : S → Prop}
    (hvalid : HoareValid P (LoopSem t B) Q) :
    (∃ R, IsCorrectSummary t B P Q R) ↔ (∃ I, IsSafeInvariant t B P I) := by
  constructor
  · intro _
    rcases completeness_invariants hvalid with ⟨I, hI⟩
    exact ⟨I, hI.toIsSafeInvariant⟩
  · intro _
    exact completeness_summaries hvalid

/-- Coincidence of Invariants and Summaries (Corollary `cor:syntactic`, `main.tex:923-932`):
there exists a correct invariant `I` for `W(t, B)` wrt. `P` and `Q` if and only if there exist a
safe invariant `J` and a correct summary `R`. -/
theorem exists_correct_invariant_iff_safe_and_summary {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q : S → Prop} :
    (∃ I, IsCorrectInvariant t B P Q I) ↔
      (∃ J, IsSafeInvariant t B P J) ∧ (∃ R, IsCorrectSummary t B P Q R) := by
  constructor
  · rintro ⟨I, hI⟩
    have hvalid := soundness_invariants hI
    exact ⟨⟨I, hI.toIsSafeInvariant⟩,
      (safe_invariant_iff_summary hvalid).mpr ⟨I, hI.toIsSafeInvariant⟩⟩
  · rintro ⟨⟨J, hJ⟩, ⟨R, hR⟩⟩
    exact completeness_invariants (soundness_summaries hJ hR)

end Corollaries

section LiftingAndLowering

variable {S : Type u}

/-- Lifted invariant constructed from precondition `P`, safe invariant `J`, and summary `R`
(Equation `eq:lift`, `main.tex:948`):
`I(s) := ∃ s₀, P(s₀) ∧ J(s) ∧ ∀ s_n, R(s, s_n) → R(s₀, s_n)`. -/
def liftInvariant (P J : S → Prop) (R : S → S → Prop) : S → Prop :=
  fun s ↦ ∃ s₀, P s₀ ∧ J s ∧ ∀ s_n, R s s_n → R s₀ s_n

/-- Unpacked characterization of `liftInvariant`. -/
theorem liftInvariant_iff {P J : S → Prop} {R : S → S → Prop} {s : S} :
    liftInvariant P J R s ↔ ∃ s₀, P s₀ ∧ J s ∧ ∀ s_n, R s s_n → R s₀ s_n :=
  Iff.rfl

/-- Lifting of Summaries to Invariants (Proposition `prop:lift`, `main.tex:942-976`):
given a safe invariant `J` and a correct summary `R`, `liftInvariant P J R` is a correct
invariant for `W(t, B)` wrt. `P` and `Q`. -/
theorem lift_summary_to_invariant {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q J : S → Prop} {R : S → S → Prop}
    (hJ : IsSafeInvariant t B P J) (hR : IsCorrectSummary t B P Q R) :
    IsCorrectInvariant t B P Q (liftInvariant P J R) where
  init s₀ hP := ⟨s₀, hP, hJ.init s₀ hP, fun _ h ↦ h⟩
  step s s' hI ht hB := by
    rcases hI with ⟨s₀, hP, hJs, hlift⟩
    refine ⟨s₀, hP, hJ.step s s' hJs ht hB, fun s_n hRs' ↦ ?_⟩
    exact hlift s_n (hR.step s s' s_n ht hB hRs')
  safe s hI ht hB := by
    rcases hI with ⟨_, _, hJs, _⟩
    exact hJ.safe s hJs ht hB
  brk_post s s_n hI ht hB := by
    rcases hI with ⟨s₀, hP, _, hlift⟩
    exact hR.post s₀ s_n hP (hlift s_n (hR.brk s s_n ht hB))
  exit_post s_n hI hnt := by
    rcases hI with ⟨s₀, hP, _, hlift⟩
    exact hR.post s₀ s_n hP (hlift s_n (hR.exit s_n hnt))

/-- Quantifier collapse for functional summaries (`main.tex:997-999`):
when `R(s, s_n) ↔ s_n = f(s)`, the lifted universally quantified implication
`∀ s_n, R(s, s_n) → R(s₀, s_n)` collapses to `f(s) = f(s₀)`. -/
theorem liftInvariant_functional_collapse {f : S → S} {R : S → S → Prop}
    (hR : ∀ s s_n, R s s_n ↔ s_n = f s) (s s₀ : S) :
    (∀ s_n, R s s_n → R s₀ s_n) ↔ f s = f s₀ := by
  constructor
  · intro h
    exact (hR s₀ (f s)).mp (h (f s) ((hR s (f s)).mpr rfl))
  · intro hEq s_n hRs
    have hsn : s_n = f s := (hR s s_n).mp hRs
    exact (hR s₀ s_n).mpr (hsn.trans hEq)

/-- Canonical summary constructed from an invariant `I` and postcondition `Q`
(Equation `eq:lower`, `main.tex:1025`): `R(s, s_n) := I(s) → Q(s_n)`. -/
def canonicalSummary (I Q : S → Prop) : S → S → Prop :=
  fun s s_n ↦ I s → Q s_n

/-- Unpacked characterization of `canonicalSummary`. -/
theorem canonicalSummary_iff {I Q : S → Prop} {s s_n : S} :
    canonicalSummary I Q s s_n ↔ (I s → Q s_n) :=
  Iff.rfl

/-- Lifting of Postconditions to Summaries (Proposition `prop:lower`, `main.tex:1018-1034`):
`I` is a correct invariant if and only if `I` is a safe invariant and `canonicalSummary I Q` is
a correct summary. -/
theorem lower_invariant_to_summary {t : S → Prop} {B : S → Outcome S → Prop} {P Q I : S → Prop} :
    IsCorrectInvariant t B P Q I ↔
      IsSafeInvariant t B P I ∧ IsCorrectSummary t B P Q (canonicalSummary I Q) := by
  constructor
  · intro hI
    refine ⟨hI.toIsSafeInvariant, ?_⟩
    exact
      { exit := fun s_n hnt hIs ↦ hI.exit_post s_n hIs hnt
        brk := fun s s_n ht hB hIs ↦ hI.brk_post s s_n hIs ht hB
        step := fun s s' s_n ht hB hRs' hIs ↦ hRs' (hI.step s s' hIs ht hB)
        post := fun s₀ s_n hP hRs₀ ↦ hRs₀ (hI.init s₀ hP) }
  · rintro ⟨hSafe, hSum⟩
    exact
      { toIsSafeInvariant := hSafe
        brk_post := fun s s_n hIs ht hB ↦ hSum.brk s s_n ht hB hIs
        exit_post := fun s_n hIs hnt ↦ hSum.exit s_n hnt hIs }

/-- Direct constructive proof of Corollary `cor:syntactic` (`main.tex:939-940`) using only
`lift_summary_to_invariant` and `lower_invariant_to_summary`, avoiding `strongestInvariant` and
`strongestSummary`. -/
theorem exists_correct_invariant_iff_safe_and_summary_constructive
    {t : S → Prop} {B : S → Outcome S → Prop} {P Q : S → Prop} :
    (∃ I, IsCorrectInvariant t B P Q I) ↔
      (∃ J, IsSafeInvariant t B P J) ∧ (∃ R, IsCorrectSummary t B P Q R) := by
  constructor
  · rintro ⟨I, hI⟩
    have hlow := lower_invariant_to_summary.mp hI
    exact ⟨⟨I, hlow.1⟩, ⟨canonicalSummary I Q, hlow.2⟩⟩
  · rintro ⟨⟨J, hJ⟩, ⟨R, hR⟩⟩
    exact ⟨liftInvariant P J R, lift_summary_to_invariant hJ hR⟩

end LiftingAndLowering

section CombinedApproach

variable {S : Type u}

/-- Literal 7 verification conditions of the Combined Approach as printed in `main.tex:1053-1068`,
where the fifth clause (`main.tex:1062`) assumes `I(s_n)` rather than `I(s)`. -/
structure IsCombinedVCLiteral (t : S → Prop) (B : S → Outcome S → Prop)
    (P Q I : S → Prop) (R : S → S → Prop) : Prop extends IsSafeInvariant t B P I where
  /-- Regular exit with invariant: `I(s_n) ∧ ¬ t(s_n) → R(s_n, s_n)` (`main.tex:1060`). -/
  exit : ∀ s_n, I s_n → ¬ t s_n → R s_n s_n
  /-- Literal break clause (`main.tex:1062`): `I(s_n) ∧ t(s) ∧ B(s, brk s_n) → R(s, s_n)`. -/
  brk_literal : ∀ s s_n, I s_n → t s → B s (.brk s_n) → R s s_n
  /-- Backward propagation with invariant:
  `I(s) ∧ t(s) ∧ B(s, ok s') ∧ R(s', s_n) → R(s, s_n)` (`main.tex:1064`). -/
  step_sum : ∀ s s' s_n, I s → t s → B s (.ok s') → R s' s_n → R s s_n
  /-- Overall postcondition: `P(s₀) ∧ R(s₀, s_n) → Q(s_n)` (`main.tex:1066`). -/
  post : ∀ s₀ s_n, P s₀ → R s₀ s_n → Q s_n

/-- Counterexample demonstrating that the literal break clause `I(s_n) ∧ t(s) ∧ B(s, brk s_n) →
R(s, s_n)` in `main.tex:1062` makes the combined verification conditions unsound: a loop that
breaks from `false` into `true` satisfies all 7 literal VCs with `I = (· = false)` and
`R = ⊥` while violating `Q = ⊥`. -/
theorem combined_vc_literal_unsound :
    let t : Bool → Prop := fun s ↦ s = false
    let B : Bool → Outcome Bool → Prop := fun s o ↦ s = false ∧ o = .brk true
    let P : Bool → Prop := fun s ↦ s = false
    let Q : Bool → Prop := fun _ ↦ False
    let I : Bool → Prop := fun s ↦ s = false
    let R : Bool → Bool → Prop := fun _ _ ↦ False
    IsCombinedVCLiteral t B P Q I R ∧ ¬ HoareValid P (LoopSem t B) Q := by
  intro t B P Q I R
  constructor
  · refine
      { init := fun _ hP ↦ hP
        step := fun _ _ _ _ hB ↦ by cases hB.2
        safe := fun _ _ _ hB ↦ by cases hB.2
        exit := fun _ hI hnt ↦ False.elim (hnt hI)
        brk_literal := fun _ _ hIsn _ hB ↦ by
          have : true = false := by
            have h := hB.2
            cases h
            exact hIsn
          cases this
        step_sum := fun _ _ _ _ _ hB _ ↦ by cases hB.2
        post := fun _ _ _ hR ↦ hR }
  · intro hvalid
    have hW : LoopSem t B false (.ok true) := LoopSem.brk rfl ⟨rfl, rfl⟩
    exact hoareValid_ok hvalid rfl hW

/-- Repaired 7 verification conditions of the Combined Approach (`main.tex:1053-1068`), replacing
`I(s_n)` with `I(s)` in the `break` clause (`main.tex:1062`) to match Definition `def:inv`
(`main.tex:752`). -/
structure IsCombinedVC (t : S → Prop) (B : S → Outcome S → Prop)
    (P Q I : S → Prop) (R : S → S → Prop) : Prop extends IsSafeInvariant t B P I where
  /-- Regular exit with invariant: `I(s_n) ∧ ¬ t(s_n) → R(s_n, s_n)`. -/
  exit : ∀ s_n, I s_n → ¬ t s_n → R s_n s_n
  /-- Repaired break clause: `I(s) ∧ t(s) ∧ B(s, brk s_n) → R(s, s_n)`. -/
  brk : ∀ s s_n, I s → t s → B s (.brk s_n) → R s s_n
  /-- Backward propagation with invariant:
  `I(s) ∧ t(s) ∧ B(s, ok s') ∧ R(s', s_n) → R(s, s_n)`. -/
  step_sum : ∀ s s' s_n, I s → t s → B s (.ok s') → R s' s_n → R s s_n
  /-- Overall postcondition: `P(s₀) ∧ R(s₀, s_n) → Q(s_n)`. -/
  post : ∀ s₀ s_n, P s₀ → R s₀ s_n → Q s_n

/-- Invariant-qualified summary `λ s s_n. I(s) → R(s, s_n)`, correcting the typo
`λ s s_n. I(s) → Q(s_n)` in the Proposition "Coincidence of the Combined Approach"
(`main.tex:1070-1074`). -/
def qualifiedSummary (I : S → Prop) (R : S → S → Prop) : S → S → Prop :=
  fun s s_n ↦ I s → R s s_n

/-- Unpacked characterization of `qualifiedSummary`. -/
theorem qualifiedSummary_iff {I : S → Prop} {R : S → S → Prop} {s s_n : S} :
    qualifiedSummary I R s s_n ↔ (I s → R s s_n) :=
  Iff.rfl

/-- Forward counterexample to the literal Proposition "Coincidence of the Combined Approach"
(`main.tex:1070-1074`): even with the repaired `IsCombinedVC`, a safe-only invariant `I = ⊤`
paired with an exact summary `R` satisfies `IsCombinedVC`, whereas `canonicalSummary I Q` fails
to be a correct summary (because `I` is not a correct invariant). -/
theorem combined_vc_literal_prop_counterexample_fwd :
    let t : ℕ → Prop := fun s ↦ s = 0
    let B : ℕ → Outcome ℕ → Prop := fun s o ↦ s = 0 ∧ o = .ok 1
    let P : ℕ → Prop := fun s ↦ s = 0
    let Q : ℕ → Prop := fun s ↦ s = 1
    let I : ℕ → Prop := fun _ ↦ True
    let R : ℕ → ℕ → Prop := fun s s_n ↦ (s = 0 ∧ s_n = 1) ∨ (s ≠ 0 ∧ s = s_n)
    IsCombinedVC t B P Q I R ∧
      ¬ (IsSafeInvariant t B P I ∧ IsCorrectSummary t B P Q (canonicalSummary I Q)) := by
  intro t B P Q I R
  constructor
  · exact
      { init := fun _ _ ↦ trivial
        step := fun _ _ _ _ _ ↦ trivial
        safe := fun _ _ _ hB ↦ by cases hB.2
        exit := fun s_n _ hnt ↦ Or.inr ⟨hnt, rfl⟩
        brk := fun _ _ _ _ hB ↦ by cases hB.2
        step_sum := fun _ _ _ _ _ hB hRs' ↦ by
          rcases hB with ⟨hs0, hok⟩
          cases hok
          rcases hRs' with ⟨h10, _⟩ | ⟨_, hsn⟩
          · exact False.elim (Nat.one_ne_zero h10)
          · exact Or.inl ⟨hs0, hsn.symm⟩
        post := fun s₀ s_n hP hR ↦ by
          rcases hR with ⟨_, hsn⟩ | ⟨hne, _⟩
          · exact hsn
          · exact False.elim (hne hP) }
  · rintro ⟨_, hSum⟩
    have h2 : canonicalSummary I Q 2 2 := hSum.exit 2 (by decide)
    have hEq : (2 : ℕ) = 1 := h2 trivial
    exact absurd hEq (by decide)

/-- Backward counterexample to the literal Proposition "Coincidence of the Combined Approach"
(`main.tex:1070-1074`): for a trivially valid 0-iteration loop, `canonicalSummary I Q` is a
correct summary and `I` is safe, yet `IsCombinedVC` fails for `R = ⊥`. -/
theorem combined_vc_literal_prop_counterexample_bwd :
    let t : ℕ → Prop := fun _ ↦ False
    let B : ℕ → Outcome ℕ → Prop := fun _ _ ↦ False
    let P : ℕ → Prop := fun _ ↦ True
    let Q : ℕ → Prop := fun _ ↦ True
    let I : ℕ → Prop := fun _ ↦ True
    let R : ℕ → ℕ → Prop := fun _ _ ↦ False
    (IsSafeInvariant t B P I ∧ IsCorrectSummary t B P Q (canonicalSummary I Q)) ∧
      ¬ IsCombinedVC t B P Q I R := by
  intro t B P Q I R
  constructor
  · refine ⟨?_, ?_⟩
    · exact
        { init := fun _ _ ↦ trivial
          step := fun _ _ _ ht _ ↦ False.elim ht
          safe := fun _ _ ht _ ↦ False.elim ht }
    · exact
        { exit := fun _ _ _ ↦ trivial
          brk := fun _ _ ht _ _ ↦ False.elim ht
          step := fun _ _ _ ht _ _ _ ↦ False.elim ht
          post := fun _ _ _ _ ↦ trivial }
  · intro hComb
    exact hComb.exit 0 trivial id

/-- Even quantifying existentially over `R`, the literal Proposition at `main.tex:1070-1074`
fails: `∃ R, IsCombinedVC t B P Q I R` holds for a safe-only invariant `I = ⊤` whose canonical
summary `I(s) → Q(s_n)` is not a correct summary. -/
theorem combined_vc_literal_prop_exists_counterexample :
    let t : ℕ → Prop := fun s ↦ s = 0
    let B : ℕ → Outcome ℕ → Prop := fun s o ↦ s = 0 ∧ o = .ok 1
    let P : ℕ → Prop := fun s ↦ s = 0
    let Q : ℕ → Prop := fun s ↦ s = 1
    let I : ℕ → Prop := fun _ ↦ True
    (∃ R, IsCombinedVC t B P Q I R) ∧
      ¬ (IsSafeInvariant t B P I ∧ IsCorrectSummary t B P Q (canonicalSummary I Q)) := by
  intro t B P Q I
  have h := combined_vc_literal_prop_counterexample_fwd
  exact ⟨⟨_, h.1⟩, h.2⟩

/-- Sharp repaired Proposition "Coincidence of the Combined Approach" (`main.tex:1070-1074`):
the repaired combined verification conditions `IsCombinedVC t B P Q I R` are exactly equivalent
to `I` being a safe invariant and `qualifiedSummary I R` (`λ s s_n. I(s) → R(s, s_n)`) being a
correct summary. -/
theorem coincidence_combined_approach {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q I : S → Prop} {R : S → S → Prop} :
    IsCombinedVC t B P Q I R ↔
      IsSafeInvariant t B P I ∧ IsCorrectSummary t B P Q (qualifiedSummary I R) := by
  constructor
  · intro hC
    refine ⟨hC.toIsSafeInvariant, ?_⟩
    exact
      { exit := fun s_n hnt hIs ↦ hC.exit s_n hIs hnt
        brk := fun s s_n ht hB hIs ↦ hC.brk s s_n hIs ht hB
        step := fun s s' s_n ht hB hRs' hIs ↦
          hC.step_sum s s' s_n hIs ht hB (hRs' (hC.step s s' hIs ht hB))
        post := fun s₀ s_n hP hRs₀ ↦ hC.post s₀ s_n hP (hRs₀ (hC.init s₀ hP)) }
  · rintro ⟨hSafe, hSum⟩
    exact
      { toIsSafeInvariant := hSafe
        exit := fun s_n hIs hnt ↦ hSum.exit s_n hnt hIs
        brk := fun s s_n hIs ht hB ↦ hSum.brk s s_n ht hB hIs
        step_sum := fun s s' s_n hIs ht hB hRs' ↦
          hSum.step s s' s_n ht hB (fun _ ↦ hRs') hIs
        post := fun s₀ s_n hP hRs₀ ↦ hSum.post s₀ s_n hP (fun _ ↦ hRs₀) }

/-- Soundness of the repaired combined approach: `IsCombinedVC` implies `⊨ {P} W(t, B) {Q}`. -/
theorem soundness_combined_approach {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q I : S → Prop} {R : S → S → Prop} (hC : IsCombinedVC t B P Q I R) :
    HoareValid P (LoopSem t B) Q := by
  rcases coincidence_combined_approach.mp hC with ⟨hSafe, hSum⟩
  exact soundness_summaries hSafe hSum

/-- Completeness of the repaired combined approach: every valid loop triple admits `(I, R)`
satisfying `IsCombinedVC`. -/
theorem completeness_combined_approach {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q : S → Prop} (hvalid : HoareValid P (LoopSem t B) Q) :
    ∃ I R, IsCombinedVC t B P Q I R := by
  rcases completeness_invariants hvalid with ⟨I, hI⟩
  refine ⟨I, fun _ s_n ↦ Q s_n, coincidence_combined_approach.mpr ?_⟩
  exact lower_invariant_to_summary.mp hI

/-- Specializing `R(s, s_n) := Q(s_n)` in the combined approach recovers `IsCorrectInvariant`
(connecting Proposition `prop:lower` and the combined approach). -/
theorem combined_vc_of_postcondition {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q I : S → Prop} :
    IsCombinedVC t B P Q I (fun _ s_n ↦ Q s_n) ↔ IsCorrectInvariant t B P Q I := by
  rw [coincidence_combined_approach, lower_invariant_to_summary]
  rfl

end CombinedApproach

end Papers.arxiv_2010_05812
