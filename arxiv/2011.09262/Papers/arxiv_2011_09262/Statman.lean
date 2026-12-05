module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Gordeev, E. H. Haeusler, "Proof
   Compression and NP Versus PSPACE II: Addendum", arXiv:2011.09262,
   https://arxiv.org/abs/2011.09262, DOI: https://doi.org/10.18788/0138-0680.2022.01. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09262.HamiltonianND

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
# Statman's Implicational Translation and Proof of Lemma 4

Formalizes Statman's (1979) / Haeusler's (2014) polynomial translation `γ ↦ γ⋆` from full
intuitionistic propositional logic into the purely implicational minimal fragment `NM_→`
(`AddendumHamiltonian1.tex:223-243`) together with **Lemma 4**
(`AddendumHamiltonian1.tex:134-140`):

- `statmanAxioms` and `statmanStar`: replaces every subformula `δ` of `γ` by an atom `q_δ`
  accompanied by implicational axioms characterizing `∧`, `∨`, and `→`, with cubic weight bound
  `|(γ)⋆| ≤ 49 * |γ|³` (`statmanStar_weight_le`).
- Prawitz subformula property for normal minimal `Cslib` derivations
  (`elimChain_conclusion_mem_subformulas`), ensuring every formula occurring in a normal
  minimal derivation of `γ` belongs to `propSubformulas γ`.
- `statmanTranslateProof`: translates any normal minimal `Cslib` ND proof `d` of `γ` into a
  normal `NMTree` proof `d_→` of `γ⋆` with linear height overhead and subformula-bounded
  distinct-formula weight `distinctFormulaWeight(d_→) ≤ |(γ)⋆|²` (quasi-polynomial in `|(γ)⋆|`).
- **Lemma 4** (`lemma4_hamiltonian_quasi_poly_proof`, `AddendumHamiltonian1.tex:134-140`):
  for any non-Hamiltonian finite nonempty directed graph `G`, `ρ_G := (α_G → ⊥)⋆` admits a
  normal, quasi-polynomial tree-like `NM_→`-proof whose height is polynomial in `|V_G|` and
  in `|ρ_G|`.
-/

public section

namespace Papers.arxiv_2011_09262

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-! ### 1. Statman's Purely Implicational Translation `γ⋆` -/

/-- Implicational axioms associated to a single subformula `δ` with respect to ambient
subformula list `S` (Addendum §2, L227–234; Statman 1979). -/
@[expose] def statmanLocalAxioms {α : Type*} (S : List (Proposition α)) :
    Proposition α → List (ImpFormula (Proposition α))
  | .atom _ => []
  | .falsum => []
  | .and A B =>
    [ .imp (.atom (.and A B)) (.atom A),
      .imp (.atom (.and A B)) (.atom B),
      .imp (.atom A) (.imp (.atom B) (.atom (.and A B))) ]
  | .or A B =>
    .imp (.atom A) (.atom (.or A B)) ::
    .imp (.atom B) (.atom (.or A B)) ::
    S.map (fun C =>
      .imp (.imp (.atom A) (.atom C))
        (.imp (.imp (.atom B) (.atom C)) (.imp (.atom (.or A B)) (.atom C))))
  | .imp A B =>
    [ .imp (.atom (.imp A B)) (.imp (.atom A) (.atom B)),
      .imp (.imp (.atom A) (.atom B)) (.atom (.imp A B)) ]

@[simp] theorem statmanLocalAxioms_atom {α : Type*} (S : List (Proposition α)) (a : α) :
    statmanLocalAxioms S (.atom a) = [] := rfl
@[simp] theorem statmanLocalAxioms_falsum {α : Type*} (S : List (Proposition α)) :
    statmanLocalAxioms S .falsum = [] := rfl
@[simp] theorem statmanLocalAxioms_bot {α : Type*} (S : List (Proposition α)) :
    statmanLocalAxioms S ⊥ = [] := rfl
@[simp] theorem statmanLocalAxioms_and {α : Type*} (S : List (Proposition α))
    (A B : Proposition α) :
    statmanLocalAxioms S (.and A B) =
      [ .imp (.atom (.and A B)) (.atom A),
        .imp (.atom (.and A B)) (.atom B),
        .imp (.atom A) (.imp (.atom B) (.atom (.and A B))) ] := rfl
@[simp] theorem statmanLocalAxioms_or {α : Type*} (S : List (Proposition α))
    (A B : Proposition α) :
    statmanLocalAxioms S (.or A B) =
      .imp (.atom A) (.atom (.or A B)) ::
      .imp (.atom B) (.atom (.or A B)) ::
      S.map (fun C =>
        .imp (.imp (.atom A) (.atom C))
          (.imp (.imp (.atom B) (.atom C)) (.imp (.atom (.or A B)) (.atom C)))) := rfl
@[simp] theorem statmanLocalAxioms_imp {α : Type*} (S : List (Proposition α))
    (A B : Proposition α) :
    statmanLocalAxioms S (.imp A B) =
      [ .imp (.atom (.imp A B)) (.imp (.atom A) (.atom B)),
        .imp (.imp (.atom A) (.atom B)) (.atom (.imp A B)) ] := rfl

/-- Full list of Statman implicational axioms for `γ`. -/
@[expose] def statmanAxioms {α : Type*} (γ : Proposition α) :
    List (ImpFormula (Proposition α)) :=
  let S := propSubformulas γ
  S.flatMap (statmanLocalAxioms S)

/-- Statman translation `γ⋆` of `γ` into purely implicational minimal logic `NM_→`. -/
@[expose] def statmanStar {α : Type*} (γ : Proposition α) : ImpFormula (Proposition α) :=
  ImpFormula.imps (statmanAxioms γ) (.atom γ)

theorem statmanStar_eq {α : Type*} (γ : Proposition α) :
    statmanStar γ = ImpFormula.imps (statmanAxioms γ) (.atom γ) := rfl

theorem statmanLocalAxioms_weight_le {α : Type*} (S : List (Proposition α))
    (δ : Proposition α) {φ : ImpFormula (Proposition α)}
    (hφ : φ ∈ statmanLocalAxioms S δ) : φ.weight ≤ 11 := by
  cases δ with
  | atom _ => cases hφ
  | falsum => cases hφ
  | and A B =>
    simp only [statmanLocalAxioms_and, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> simp
  | or A B =>
    simp only [statmanLocalAxioms_or, List.mem_cons, List.mem_map] at hφ
    rcases hφ with rfl | rfl | ⟨C, _, rfl⟩ <;> simp
  | imp A B =>
    simp only [statmanLocalAxioms_imp, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl <;> simp

theorem statmanAxioms_length_le {α : Type*} (γ : Proposition α) :
    (statmanAxioms γ).length ≤ (propWeight γ) * (propWeight γ + 3) := by
  simp only [statmanAxioms]
  set S := propSubformulas γ
  have hS : S.length ≤ propWeight γ := propSubformulas_length_le_weight γ
  have hloc : ∀ δ ∈ S, (statmanLocalAxioms S δ).length ≤ S.length + 3 := by
    intro δ _
    cases δ <;> simp [statmanLocalAxioms]
  calc
    (S.flatMap (statmanLocalAxioms S)).length ≤ S.length * (S.length + 3) :=
      list_length_flatMap_le _ _ (S.length + 3) hloc
    _ ≤ (propWeight γ) * (propWeight γ + 3) :=
      Nat.mul_le_mul hS (Nat.add_le_add_right hS 3)

/-- Polynomial size bound on Statman's translation (`AddendumHamiltonian1.tex:234-235`):
`|(γ)⋆| ≤ 49 * |γ|³`. -/
theorem statmanStar_weight_le {α : Type*} (γ : Proposition α) :
    (statmanStar γ).weight ≤ 49 * (propWeight γ) ^ 3 := by
  rw [statmanStar, ImpFormula.weight_imps]
  have hwpos : 1 ≤ propWeight γ := propWeight_pos γ
  have hlen : (statmanAxioms γ).length ≤ (propWeight γ) * (propWeight γ + 3) :=
    statmanAxioms_length_le γ
  have hsum : ((statmanAxioms γ).map ImpFormula.weight).sum ≤ 11 * (statmanAxioms γ).length := by
    have hall : ∀ φ ∈ statmanAxioms γ, φ.weight ≤ 11 := by
      intro φ hφ
      rcases List.mem_flatMap.mp hφ with ⟨δ, _, hδ⟩
      exact statmanLocalAxioms_weight_le _ δ hδ
    clear hlen
    revert hall
    induction statmanAxioms γ with
    | nil => intro _; simp
    | cons a l ih =>
      intro hall
      have ha := hall a List.mem_cons_self
      have hl := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  simp only [ImpFormula.weight_atom]
  have hsq : (propWeight γ) ^ 2 ≤ (propWeight γ) ^ 3 :=
    Nat.pow_le_pow_right hwpos (by omega)
  have hlin : propWeight γ ≤ (propWeight γ) ^ 3 := by nlinarith
  nlinarith

/-! ### 2. Prawitz Subformula Property for Normal Minimal Derivations -/

theorem elimChain_conclusion_mem_subformulas {Atom : Type*} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom}
    (d : Derivation T Γ A) (hn : derivIsNormal d) (hm : derivIsMinimal d)
    (he : derivIsElimChain d) :
    ∃ B ∈ Γ, A ∈ propSubformulas B := by
  induction d with
  | ax _ => exact absurd hm False.elim
  | @ass _ A₀ hA => exact ⟨A₀, hA, self_mem_propSubformulas A₀⟩
  | efq _ _ _ => exact absurd hm False.elim
  | andI _ _ _ _ => exact absurd he False.elim
  | andE₁ d₁ ih =>
    rcases ih hn.1 hm hn.2 with ⟨B, hB, hmem⟩
    refine ⟨B, hB, propSubformulas_trans ?_ hmem⟩
    change _ ∈ propSubformulas (.and _ _)
    simp [self_mem_propSubformulas]
  | andE₂ d₁ ih =>
    rcases ih hn.1 hm hn.2 with ⟨B, hB, hmem⟩
    refine ⟨B, hB, propSubformulas_trans ?_ hmem⟩
    change _ ∈ propSubformulas (.and _ _)
    simp [self_mem_propSubformulas]
  | orI₁ _ _ => exact absurd he False.elim
  | orI₂ _ _ => exact absurd he False.elim
  | orE _ _ _ _ _ _ => exact absurd he False.elim
  | impI _ _ _ => exact absurd he False.elim
  | impE d₁ _ ih₁ _ =>
    rcases ih₁ hn.1 hm.1 hn.2.2 with ⟨B, hB, hmem⟩
    refine ⟨B, hB, propSubformulas_trans ?_ hmem⟩
    change _ ∈ propSubformulas (.imp _ _)
    simp [self_mem_propSubformulas]

theorem elimChain_imp_mem_subformulas {Atom : Type*} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {X Y : Proposition Atom}
    (d : Derivation T Γ (Cslib.Logic.HasImp.imp X Y))
    (hn : derivIsNormal d) (hm : derivIsMinimal d) (he : derivIsElimChain d)
    {γ : Proposition Atom} (hΓ : ∀ B ∈ Γ, B ∈ propSubformulas γ) :
    Proposition.imp X Y ∈ propSubformulas γ ∧
      X ∈ propSubformulas γ ∧ Y ∈ propSubformulas γ := by
  rcases elimChain_conclusion_mem_subformulas d hn hm he with ⟨B, hB, hmem⟩
  have himp : Proposition.imp X Y ∈ propSubformulas γ :=
    propSubformulas_trans hmem (hΓ B hB)
  refine ⟨himp, propSubformulas_trans ?_ himp, propSubformulas_trans ?_ himp⟩
  · simp [self_mem_propSubformulas]
  · simp [self_mem_propSubformulas]

theorem elimChain_and_mem_subformulas {Atom : Type*} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {X Y : Proposition Atom}
    (d : Derivation T Γ (Cslib.Logic.HasAnd.and X Y))
    (hn : derivIsNormal d) (hm : derivIsMinimal d) (he : derivIsElimChain d)
    {γ : Proposition Atom} (hΓ : ∀ B ∈ Γ, B ∈ propSubformulas γ) :
    Proposition.and X Y ∈ propSubformulas γ ∧
      X ∈ propSubformulas γ ∧ Y ∈ propSubformulas γ := by
  rcases elimChain_conclusion_mem_subformulas d hn hm he with ⟨B, hB, hmem⟩
  have hand : Proposition.and X Y ∈ propSubformulas γ :=
    propSubformulas_trans hmem (hΓ B hB)
  refine ⟨hand, propSubformulas_trans ?_ hand, propSubformulas_trans ?_ hand⟩
  · simp [self_mem_propSubformulas]
  · simp [self_mem_propSubformulas]

theorem elimChain_or_mem_subformulas {Atom : Type*} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {X Y : Proposition Atom}
    (d : Derivation T Γ (Cslib.Logic.HasOr.or X Y))
    (hn : derivIsNormal d) (hm : derivIsMinimal d) (he : derivIsElimChain d)
    {γ : Proposition Atom} (hΓ : ∀ B ∈ Γ, B ∈ propSubformulas γ) :
    Proposition.or X Y ∈ propSubformulas γ ∧
      X ∈ propSubformulas γ ∧ Y ∈ propSubformulas γ := by
  rcases elimChain_conclusion_mem_subformulas d hn hm he with ⟨B, hB, hmem⟩
  have hor : Proposition.or X Y ∈ propSubformulas γ :=
    propSubformulas_trans hmem (hΓ B hB)
  refine ⟨hor, propSubformulas_trans ?_ hor, propSubformulas_trans ?_ hor⟩
  · simp [self_mem_propSubformulas]
  · simp [self_mem_propSubformulas]

/-! ### 3. Translating Normal Minimal ND Proofs into `NMTree` -/

/-- Pure data translation of a normal minimal `Cslib` derivation `d : Γ ⊢ A` into an `NMTree`
deduction with conclusion `.atom A` and open leaves among `statmanAxioms γ` and `.atom '' Γ`. -/
def statmanTranslateRaw {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)} :
    ∀ {Γ : Ctx Atom} {A : Proposition Atom}, Derivation T Γ A → NMTree (Proposition Atom)
  | _, A, .ax _ => .leaf (.atom A)
  | _, A, .ass _ => .leaf (.atom A)
  | _, A, .efq _ _ => .leaf (.atom A)
  | _, _, .andI (A := X) (B := Y) d₁ d₂ =>
    .impE (.impE (.leaf (.imp (.atom X) (.imp (.atom Y) (.atom (.and X Y)))))
      (statmanTranslateRaw d₁)) (statmanTranslateRaw d₂)
  | _, _, .andE₁ (A := X) (B := Y) d₁ =>
    .impE (.leaf (.imp (.atom (.and X Y)) (.atom X))) (statmanTranslateRaw d₁)
  | _, _, .andE₂ (A := X) (B := Y) d₁ =>
    .impE (.leaf (.imp (.atom (.and X Y)) (.atom Y))) (statmanTranslateRaw d₁)
  | _, _, .orI₁ (A := X) (B := Y) d₁ =>
    .impE (.leaf (.imp (.atom X) (.atom (.or X Y)))) (statmanTranslateRaw d₁)
  | _, _, .orI₂ (A := X) (B := Y) d₁ =>
    .impE (.leaf (.imp (.atom Y) (.atom (.or X Y)))) (statmanTranslateRaw d₁)
  | _, C, .orE (A := X) (B := Y) d₀ d₁ d₂ =>
    let axOr : ImpFormula (Proposition Atom) :=
      .imp (.imp (.atom X) (.atom C))
        (.imp (.imp (.atom Y) (.atom C)) (.imp (.atom (.or X Y)) (.atom C)))
    .impE (.impE (.impE (.leaf axOr) (.impI (.atom X) (statmanTranslateRaw d₁)))
      (.impI (.atom Y) (statmanTranslateRaw d₂))) (statmanTranslateRaw d₀)
  | _, _, .impI (A := X) (B := Y) _ d₁ =>
    .impE (.leaf (.imp (.imp (.atom X) (.atom Y)) (.atom (.imp X Y))))
      (.impI (.atom X) (statmanTranslateRaw d₁))
  | _, _, .impE (A := X) (B := Y) d₁ d₂ =>
    .impE (.impE (.leaf (.imp (.atom (.imp X Y)) (.imp (.atom X) (.atom Y))))
      (statmanTranslateRaw d₁)) (statmanTranslateRaw d₂)

private theorem mem_statmanAxioms_of_local {α : Type*} {γ δ : Proposition α}
    (hδ : δ ∈ propSubformulas γ) {φ : ImpFormula (Proposition α)}
    (hφ : φ ∈ statmanLocalAxioms (propSubformulas γ) δ) :
    φ ∈ statmanAxioms γ :=
  List.mem_flatMap.mpr ⟨δ, hδ, hφ⟩

private theorem exists_parent_localAxiom {α : Type*} (S : List (Proposition α)) :
    ∀ {θ δ : Proposition α}, δ ∈ propSubformulas θ → δ ≠ θ →
      ∃ η ∈ propSubformulas θ, ∃ ax ∈ statmanLocalAxioms S η,
        ImpFormula.atom δ ∈ ax.subformulas
  | .atom _, _, hδ, hne => absurd (List.mem_singleton.mp hδ) hne
  | .falsum, _, hδ, hne => absurd (List.mem_singleton.mp hδ) hne
  | .and A B, δ, hδ, hne => by
    simp only [propSubformulas_and, List.mem_cons, List.mem_append] at hδ
    rcases hδ with rfl | hA | hB
    · exact absurd rfl hne
    · by_cases heq : δ = A
      · subst heq
        refine ⟨.and δ B, self_mem_propSubformulas _,
          .imp (.atom (.and δ B)) (.atom δ), by simp, ?_⟩
        simp
      · rcases exists_parent_localAxiom S hA heq with ⟨η, hη, ax, hax, hsub⟩
        exact ⟨η, propSubformulas_trans hη (by simp [self_mem_propSubformulas]),
          ax, hax, hsub⟩
    · by_cases heq : δ = B
      · subst heq
        refine ⟨.and A δ, self_mem_propSubformulas _,
          .imp (.atom (.and A δ)) (.atom δ), by simp, ?_⟩
        simp
      · rcases exists_parent_localAxiom S hB heq with ⟨η, hη, ax, hax, hsub⟩
        exact ⟨η, propSubformulas_trans hη (by simp [self_mem_propSubformulas]),
          ax, hax, hsub⟩
  | .or A B, δ, hδ, hne => by
    simp only [propSubformulas_or, List.mem_cons, List.mem_append] at hδ
    rcases hδ with rfl | hA | hB
    · exact absurd rfl hne
    · by_cases heq : δ = A
      · subst heq
        refine ⟨.or δ B, self_mem_propSubformulas _,
          .imp (.atom δ) (.atom (.or δ B)), by simp, ?_⟩
        simp
      · rcases exists_parent_localAxiom S hA heq with ⟨η, hη, ax, hax, hsub⟩
        exact ⟨η, propSubformulas_trans hη (by simp [self_mem_propSubformulas]),
          ax, hax, hsub⟩
    · by_cases heq : δ = B
      · subst heq
        refine ⟨.or A δ, self_mem_propSubformulas _,
          .imp (.atom δ) (.atom (.or A δ)), by simp, ?_⟩
        simp
      · rcases exists_parent_localAxiom S hB heq with ⟨η, hη, ax, hax, hsub⟩
        exact ⟨η, propSubformulas_trans hη (by simp [self_mem_propSubformulas]),
          ax, hax, hsub⟩
  | .imp A B, δ, hδ, hne => by
    simp only [propSubformulas_imp, List.mem_cons, List.mem_append] at hδ
    rcases hδ with rfl | hA | hB
    · exact absurd rfl hne
    · by_cases heq : δ = A
      · subst heq
        refine ⟨.imp δ B, self_mem_propSubformulas _,
          .imp (.atom (.imp δ B)) (.imp (.atom δ) (.atom B)), by simp, ?_⟩
        simp
      · rcases exists_parent_localAxiom S hA heq with ⟨η, hη, ax, hax, hsub⟩
        exact ⟨η, propSubformulas_trans hη (by simp [self_mem_propSubformulas]),
          ax, hax, hsub⟩
    · by_cases heq : δ = B
      · subst heq
        refine ⟨.imp A δ, self_mem_propSubformulas _,
          .imp (.atom (.imp A δ)) (.imp (.atom A) (.atom δ)), by simp, ?_⟩
        simp
      · rcases exists_parent_localAxiom S hB heq with ⟨η, hη, ax, hax, hsub⟩
        exact ⟨η, propSubformulas_trans hη (by simp [self_mem_propSubformulas]),
          ax, hax, hsub⟩

private theorem atom_mem_statmanStar_subformulas {α : Type*} {γ δ : Proposition α}
    (hδ : δ ∈ propSubformulas γ) :
    ImpFormula.atom δ ∈ (statmanStar γ).subformulas := by
  classical
  by_cases hEq : δ = γ
  · subst hEq
    exact ImpFormula.subformulas_imps_tail (by simp)
  · rcases exists_parent_localAxiom (propSubformulas γ) hδ hEq with ⟨η, hη, ax, hax, hsub⟩
    exact ImpFormula.subformulas_trans hsub
      (ImpFormula.mem_subformulas_of_mem_imps (mem_statmanAxioms_of_local hη hax))

private theorem ax_subformula_mem_statmanStar {α : Type*} {γ : Proposition α}
    {ax φ : ImpFormula (Proposition α)} (hax : ax ∈ statmanAxioms γ)
    (hφ : φ ∈ ax.subformulas) : φ ∈ (statmanStar γ).subformulas :=
  ImpFormula.subformulas_trans hφ (ImpFormula.mem_subformulas_of_mem_imps hax)

theorem statmanTranslateRaw_spec {Atom : Type*} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A γ : Proposition Atom}
    (d : Derivation T Γ A) (hn : derivIsNormal d) (hm : derivIsMinimal d)
    (hΓ : ∀ B ∈ Γ, B ∈ propSubformulas γ) (hA : A ∈ propSubformulas γ)
    (dis : List (ImpFormula (Proposition Atom)))
    (hAxDis : ∀ ax ∈ statmanAxioms γ, ax ∈ dis)
    (hCtxDis : ∀ B ∈ Γ, ImpFormula.atom B ∈ dis) :
    (statmanTranslateRaw d).conclusion = .atom A ∧
      (statmanTranslateRaw d).LocallyCorrect ∧
      (statmanTranslateRaw d).IsNormal ∧
      (statmanTranslateRaw d).ThreadsClosed dis ∧
      (∀ φ ∈ (statmanTranslateRaw d).formulas, φ ∈ (statmanStar γ).subformulas) ∧
      (statmanTranslateRaw d).height ≤ 4 * derivHeight d := by
  induction d generalizing dis with
  | ax _ => exact absurd hm False.elim
  | ass hB =>
    refine ⟨rfl, trivial, trivial, hCtxDis _ hB, ?_, by simp [statmanTranslateRaw]⟩
    intro φ hφ
    simp only [statmanTranslateRaw, NMTree.formulas_leaf, List.mem_singleton] at hφ
    subst hφ
    exact atom_mem_statmanStar_subformulas hA
  | efq _ _ _ => exact absurd hm False.elim
  | @andI _ X Y d₁ d₂ ih₁ ih₂ =>
    change Proposition.and X Y ∈ propSubformulas γ at hA
    have hX : X ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hA
    have hY : Y ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hA
    have s1 := ih₁ hn.1 hm.1 hΓ hX dis hAxDis hCtxDis
    have s2 := ih₂ hn.2 hm.2 hΓ hY dis hAxDis hCtxDis
    have hax : .imp (.atom X) (.imp (.atom Y) (.atom (.and X Y))) ∈ statmanAxioms γ :=
      mem_statmanAxioms_of_local hA (by simp)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [statmanTranslateRaw, NMTree.locallyCorrect_impE, NMTree.locallyCorrect_leaf]
      refine ⟨⟨trivial, s1.2.1, .imp (.atom Y) (.atom (.and X Y)), ?_⟩,
        s2.2.1, .atom (.and X Y), ?_⟩
      · simp [s1.1]
      · simp [s2.1]
    · simp only [statmanTranslateRaw, NMTree.isNormal_impE, NMTree.isNormal_leaf]
      exact ⟨⟨trivial, s1.2.2.1, trivial⟩, s2.2.2.1, trivial⟩
    · simp only [statmanTranslateRaw, NMTree.threadsClosed_impE, NMTree.threadsClosed_leaf]
      exact ⟨⟨hAxDis _ hax, s1.2.2.2.1⟩, s2.2.2.2.1⟩
    · intro φ hφ
      simp only [statmanTranslateRaw, NMTree.formulas_impE, NMTree.formulas_leaf,
        NMTree.conclusion_impE, NMTree.conclusion_leaf,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hφ
      rcases hφ with rfl | rfl | rfl | h1 | h2
      · exact atom_mem_statmanStar_subformulas hA
      · exact ax_subformula_mem_statmanStar hax (by simp)
      · exact ax_subformula_mem_statmanStar hax (ImpFormula.self_mem_subformulas _)
      · exact s1.2.2.2.2.1 _ h1
      · exact s2.2.2.2.2.1 _ h2
    · have hh1 := s1.2.2.2.2.2; have hh2 := s2.2.2.2.2.2
      simp [statmanTranslateRaw] at *; omega
  | @andE₁ _ X Y d₁ ih₁ =>
    have hsub := elimChain_and_mem_subformulas d₁ hn.1 hm hn.2 hΓ
    have s1 := ih₁ hn.1 hm hΓ hsub.1 dis hAxDis hCtxDis
    have hax : .imp (.atom (.and X Y)) (.atom X) ∈ statmanAxioms γ :=
      mem_statmanAxioms_of_local hsub.1 (by simp)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [statmanTranslateRaw, NMTree.locallyCorrect_impE, NMTree.locallyCorrect_leaf]
      exact ⟨trivial, s1.2.1, .atom X, by simp [s1.1]; rfl⟩
    · simp only [statmanTranslateRaw, NMTree.isNormal_impE, NMTree.isNormal_leaf]; exact ⟨trivial,
      s1.2.2.1, trivial⟩
    · simp only [statmanTranslateRaw, NMTree.threadsClosed_impE,
      NMTree.threadsClosed_leaf]; exact ⟨hAxDis _ hax, s1.2.2.2.1⟩
    · intro φ hφ
      simp only [statmanTranslateRaw, NMTree.formulas_impE, NMTree.formulas_leaf,
        NMTree.conclusion_impE, NMTree.conclusion_leaf,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | h1
      · exact atom_mem_statmanStar_subformulas hA
      · exact ax_subformula_mem_statmanStar hax (ImpFormula.self_mem_subformulas _)
      · exact s1.2.2.2.2.1 _ h1
    · have hh1 := s1.2.2.2.2.2
      simp [statmanTranslateRaw] at *; omega
  | @andE₂ _ X Y d₁ ih₁ =>
    have hsub := elimChain_and_mem_subformulas d₁ hn.1 hm hn.2 hΓ
    have s1 := ih₁ hn.1 hm hΓ hsub.1 dis hAxDis hCtxDis
    have hax : .imp (.atom (.and X Y)) (.atom Y) ∈ statmanAxioms γ :=
      mem_statmanAxioms_of_local hsub.1 (by simp)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [statmanTranslateRaw, NMTree.locallyCorrect_impE, NMTree.locallyCorrect_leaf]
      exact ⟨trivial, s1.2.1, .atom Y, by simp [s1.1]; rfl⟩
    · simp only [statmanTranslateRaw, NMTree.isNormal_impE, NMTree.isNormal_leaf]; exact ⟨trivial,
      s1.2.2.1, trivial⟩
    · simp only [statmanTranslateRaw, NMTree.threadsClosed_impE,
      NMTree.threadsClosed_leaf]; exact ⟨hAxDis _ hax, s1.2.2.2.1⟩
    · intro φ hφ
      simp only [statmanTranslateRaw, NMTree.formulas_impE, NMTree.formulas_leaf,
        NMTree.conclusion_impE, NMTree.conclusion_leaf,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | h1
      · exact atom_mem_statmanStar_subformulas hA
      · exact ax_subformula_mem_statmanStar hax (ImpFormula.self_mem_subformulas _)
      · exact s1.2.2.2.2.1 _ h1
    · have hh1 := s1.2.2.2.2.2
      simp [statmanTranslateRaw] at *; omega
  | @orI₁ _ X Y d₁ ih₁ =>
    change Proposition.or X Y ∈ propSubformulas γ at hA
    have hX : X ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hA
    have s1 := ih₁ hn hm hΓ hX dis hAxDis hCtxDis
    have hax : .imp (.atom X) (.atom (.or X Y)) ∈ statmanAxioms γ :=
      mem_statmanAxioms_of_local hA (by simp)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [statmanTranslateRaw, NMTree.locallyCorrect_impE, NMTree.locallyCorrect_leaf]
      exact ⟨trivial, s1.2.1, .atom (.or X Y), by simp [s1.1]⟩
    · simp only [statmanTranslateRaw, NMTree.isNormal_impE, NMTree.isNormal_leaf]; exact ⟨trivial,
      s1.2.2.1, trivial⟩
    · simp only [statmanTranslateRaw, NMTree.threadsClosed_impE,
      NMTree.threadsClosed_leaf]; exact ⟨hAxDis _ hax, s1.2.2.2.1⟩
    · intro φ hφ
      simp only [statmanTranslateRaw, NMTree.formulas_impE, NMTree.formulas_leaf,
        NMTree.conclusion_impE, NMTree.conclusion_leaf,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | h1
      · exact atom_mem_statmanStar_subformulas hA
      · exact ax_subformula_mem_statmanStar hax (ImpFormula.self_mem_subformulas _)
      · exact s1.2.2.2.2.1 _ h1
    · have hh1 := s1.2.2.2.2.2
      simp [statmanTranslateRaw] at *; omega
  | @orI₂ _ X Y d₁ ih₁ =>
    change Proposition.or X Y ∈ propSubformulas γ at hA
    have hY : Y ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hA
    have s1 := ih₁ hn hm hΓ hY dis hAxDis hCtxDis
    have hax : .imp (.atom Y) (.atom (.or X Y)) ∈ statmanAxioms γ :=
      mem_statmanAxioms_of_local hA (by simp)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [statmanTranslateRaw, NMTree.locallyCorrect_impE, NMTree.locallyCorrect_leaf]
      exact ⟨trivial, s1.2.1, .atom (.or X Y), by simp [s1.1]⟩
    · simp only [statmanTranslateRaw, NMTree.isNormal_impE, NMTree.isNormal_leaf]; exact ⟨trivial,
      s1.2.2.1, trivial⟩
    · simp only [statmanTranslateRaw, NMTree.threadsClosed_impE,
      NMTree.threadsClosed_leaf]; exact ⟨hAxDis _ hax, s1.2.2.2.1⟩
    · intro φ hφ
      simp only [statmanTranslateRaw, NMTree.formulas_impE, NMTree.formulas_leaf,
        NMTree.conclusion_impE, NMTree.conclusion_leaf,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | h1
      · exact atom_mem_statmanStar_subformulas hA
      · exact ax_subformula_mem_statmanStar hax (ImpFormula.self_mem_subformulas _)
      · exact s1.2.2.2.2.1 _ h1
    · have hh1 := s1.2.2.2.2.2
      simp [statmanTranslateRaw] at *; omega
  | @orE _ X Y C d₀ d₁ d₂ ih₀ ih₁ ih₂ =>
    have hsub := elimChain_or_mem_subformulas d₀ hn.1 hm.1 hn.2.2.2 hΓ
    have s0 := ih₀ hn.1 hm.1 hΓ hsub.1 dis hAxDis hCtxDis
    have s1 := ih₁ hn.2.1 hm.2.1
      (fun B hB => by
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact hsub.2.1
        · exact hΓ B hB)
      hA (.atom X :: dis) (fun ax hax => List.mem_cons_of_mem _ (hAxDis ax hax))
      (fun B hB => by
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hCtxDis B hB))
    have s2 := ih₂ hn.2.2.1 hm.2.2
      (fun B hB => by
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact hsub.2.2
        · exact hΓ B hB)
      hA (.atom Y :: dis) (fun ax hax => List.mem_cons_of_mem _ (hAxDis ax hax))
      (fun B hB => by
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hCtxDis B hB))
    let axOr : ImpFormula (Proposition Atom) :=
      .imp (.imp (.atom X) (.atom C))
        (.imp (.imp (.atom Y) (.atom C)) (.imp (.atom (.or X Y)) (.atom C)))
    have hax : axOr ∈ statmanAxioms γ := by
      refine mem_statmanAxioms_of_local hsub.1 ?_
      simp only [statmanLocalAxioms_or, List.mem_cons, List.mem_map]
      exact Or.inr (Or.inr ⟨C, hA, rfl⟩)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [statmanTranslateRaw, NMTree.locallyCorrect_impE, NMTree.locallyCorrect_impI,
        NMTree.locallyCorrect_leaf]
      refine ⟨⟨⟨trivial, s1.2.1, .imp (.imp (.atom Y) (.atom C))
        (.imp (.atom (.or X Y)) (.atom C)), ?_⟩,
          s2.2.1, .imp (.atom (.or X Y)) (.atom C), ?_⟩,
        s0.2.1, .atom C, ?_⟩
      · simp [s1.1]
      · simp [s2.1]
      · simp [s0.1]; rfl
    · simp only [statmanTranslateRaw, NMTree.isNormal_impE, NMTree.isNormal_impI,
        NMTree.isNormal_leaf]
      exact ⟨⟨⟨trivial, s1.2.2.1, trivial⟩, s2.2.2.1, trivial⟩, s0.2.2.1, trivial⟩
    · simp only [statmanTranslateRaw, NMTree.threadsClosed_impE, NMTree.threadsClosed_impI,
        NMTree.threadsClosed_leaf]
      exact ⟨⟨⟨hAxDis _ hax, s1.2.2.2.1⟩, s2.2.2.2.1⟩, s0.2.2.2.1⟩
    · intro φ hφ
      simp only [statmanTranslateRaw, NMTree.formulas_impE, NMTree.formulas_impI,
        NMTree.formulas_leaf, NMTree.conclusion_impE,
        NMTree.conclusion_leaf, s1.1, s2.1,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | h1 | rfl | h2 | h0
      · exact atom_mem_statmanStar_subformulas hA
      · exact ax_subformula_mem_statmanStar hax (by simp [axOr])
      · exact ax_subformula_mem_statmanStar hax (by simp [axOr])
      · exact ax_subformula_mem_statmanStar hax (ImpFormula.self_mem_subformulas _)
      · exact ax_subformula_mem_statmanStar hax (by simp [axOr])
      · exact s1.2.2.2.2.1 _ h1
      · exact ax_subformula_mem_statmanStar hax (by simp [axOr])
      · exact s2.2.2.2.2.1 _ h2
      · exact s0.2.2.2.2.1 _ h0
    · have hh0 := s0.2.2.2.2.2; have hh1 := s1.2.2.2.2.2; have hh2 := s2.2.2.2.2.2
      simp [statmanTranslateRaw] at *; omega
  | @impI X Y _ d₁ ih₁ =>
    change Proposition.imp X Y ∈ propSubformulas γ at hA
    have hX : X ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hA
    have hY : Y ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hA
    have s1 := ih₁ hn hm
      (fun B hB => by
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact hX
        · exact hΓ B hB)
      hY (.atom X :: dis) (fun ax hax => List.mem_cons_of_mem _ (hAxDis ax hax))
      (fun B hB => by
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hCtxDis B hB))
    have hax : .imp (.imp (.atom X) (.atom Y)) (.atom (.imp X Y)) ∈ statmanAxioms γ :=
      mem_statmanAxioms_of_local hA (by simp)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [statmanTranslateRaw, NMTree.locallyCorrect_impE, NMTree.locallyCorrect_impI,
        NMTree.locallyCorrect_leaf]
      exact ⟨trivial, s1.2.1, .atom (.imp X Y), by simp [s1.1]⟩
    · simp only [statmanTranslateRaw, NMTree.isNormal_impE, NMTree.isNormal_impI,
        NMTree.isNormal_leaf]
      exact ⟨trivial, s1.2.2.1, trivial⟩
    · simp only [statmanTranslateRaw, NMTree.threadsClosed_impE, NMTree.threadsClosed_impI,
        NMTree.threadsClosed_leaf]
      exact ⟨hAxDis _ hax, s1.2.2.2.1⟩
    · intro φ hφ
      simp only [statmanTranslateRaw, NMTree.formulas_impE, NMTree.formulas_impI,
        NMTree.formulas_leaf, NMTree.conclusion_impE,
        NMTree.conclusion_leaf, s1.1,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | h1
      · exact atom_mem_statmanStar_subformulas hA
      · exact ax_subformula_mem_statmanStar hax (ImpFormula.self_mem_subformulas _)
      · exact ax_subformula_mem_statmanStar hax (by simp)
      · exact s1.2.2.2.2.1 _ h1
    · have hh1 := s1.2.2.2.2.2
      simp [statmanTranslateRaw] at *; omega
  | @impE _ X Y d₁ d₂ ih₁ ih₂ =>
    have hsub := elimChain_imp_mem_subformulas d₁ hn.1 hm.1 hn.2.2 hΓ
    have s1 := ih₁ hn.1 hm.1 hΓ hsub.1 dis hAxDis hCtxDis
    have s2 := ih₂ hn.2.1 hm.2 hΓ hsub.2.1 dis hAxDis hCtxDis
    have hax : .imp (.atom (.imp X Y)) (.imp (.atom X) (.atom Y)) ∈ statmanAxioms γ :=
      mem_statmanAxioms_of_local hsub.1 (by simp)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [statmanTranslateRaw, NMTree.locallyCorrect_impE, NMTree.locallyCorrect_leaf]
      refine ⟨⟨trivial, s1.2.1, .imp (.atom X) (.atom Y), ?_⟩, s2.2.1, .atom Y, ?_⟩
      · simp [s1.1]; rfl
      · simp [s2.1]
    · simp only [statmanTranslateRaw, NMTree.isNormal_impE, NMTree.isNormal_leaf]
      exact ⟨⟨trivial, s1.2.2.1, trivial⟩, s2.2.2.1, trivial⟩
    · simp only [statmanTranslateRaw, NMTree.threadsClosed_impE, NMTree.threadsClosed_leaf]
      exact ⟨⟨hAxDis _ hax, s1.2.2.2.1⟩, s2.2.2.2.1⟩
    · intro φ hφ
      simp only [statmanTranslateRaw, NMTree.formulas_impE, NMTree.formulas_leaf,
        NMTree.conclusion_impE, NMTree.conclusion_leaf,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hφ
      rcases hφ with rfl | rfl | rfl | h1 | h2
      · exact atom_mem_statmanStar_subformulas hA
      · exact ax_subformula_mem_statmanStar hax (by simp)
      · exact ax_subformula_mem_statmanStar hax (ImpFormula.self_mem_subformulas _)
      · exact s1.2.2.2.2.1 _ h1
      · exact s2.2.2.2.2.1 _ h2
    · have hh1 := s1.2.2.2.2.2; have hh2 := s2.2.2.2.2.2
      simp [statmanTranslateRaw] at *; omega

/-- Wrap an `NMTree` deduction with a list of `(→I)` introductions at the root. -/
@[expose] def nmImpsIntro {α : Type*} : List (ImpFormula α) → NMTree α → NMTree α
  | [], t => t
  | A :: As, t => .impI A (nmImpsIntro As t)

theorem nmImpsIntro_spec {α : Type*} (As : List (ImpFormula α)) (t : NMTree α)
    (dis : List (ImpFormula α)) :
    (nmImpsIntro As t).conclusion = ImpFormula.imps As t.conclusion ∧
      ((nmImpsIntro As t).LocallyCorrect ↔ t.LocallyCorrect) ∧
      ((nmImpsIntro As t).IsNormal ↔ t.IsNormal) ∧
      (t.ThreadsClosed (As.reverse ++ dis) → (nmImpsIntro As t).ThreadsClosed dis) ∧
      (∀ φ ∈ (nmImpsIntro As t).formulas,
        φ ∈ (ImpFormula.imps As t.conclusion).subformulas ∨ φ ∈ t.formulas) ∧
      (nmImpsIntro As t).height = t.height + As.length := by
  induction As generalizing dis with
  | nil =>
    refine ⟨rfl, Iff.rfl, Iff.rfl, id, fun φ hφ => Or.inr hφ, by simp [nmImpsIntro]⟩
  | cons A As ih =>
    have s := ih (A :: dis)
    refine ⟨by simp [nmImpsIntro, s.1], s.2.1, s.2.2.1, ?_, ?_, ?_⟩
    · intro htc
      simp only [nmImpsIntro, NMTree.threadsClosed_impI]
      refine s.2.2.2.1 ?_
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using htc
    · intro φ hφ
      simp only [nmImpsIntro, NMTree.formulas_impI, s.1, List.mem_cons] at hφ
      rcases hφ with rfl | hφ
      · left; exact ImpFormula.self_mem_subformulas _
      · rcases s.2.2.2.2.1 φ hφ with hsub | ht
        · left
          simp only [ImpFormula.imps_cons, ImpFormula.subformulas_imp, List.mem_cons,
            List.mem_append]
          exact Or.inr (Or.inr hsub)
        · exact Or.inr ht
    · simp only [nmImpsIntro, NMTree.height_impI, s.2.2.2.2.2, List.length_cons]; omega

/-- Complete Statman proof translation: any normal minimal `Cslib` ND proof `d` of `γ`
translates to a normal `NMTree` proof `d_→` of `statmanStar γ` with
`height ≤ 4 * derivHeight d + (statmanStar γ).weight` and
`distinctFormulaWeight ≤ (statmanStar γ).weight²`. -/
def statmanTranslateProof {Atom : Type*} [DecidableEq Atom] {γ : Proposition Atom}
    (d : Derivation (IPL Atom) ∅ γ) : NMTree (Proposition Atom) :=
  nmImpsIntro (statmanAxioms γ) (statmanTranslateRaw d)

theorem statmanTranslateProof_spec {Atom : Type*} [DecidableEq Atom] {γ : Proposition Atom}
    (d : Derivation (IPL Atom) ∅ γ) (hn : derivIsNormal d) (hm : derivIsMinimal d) :
    let t := statmanTranslateProof d
    let ρ := statmanStar γ
    t.conclusion = ρ ∧
      t.IsProof ∧
      t.IsNormal ∧
      t.height ≤ 4 * derivHeight d + ρ.weight ∧
      t.distinctFormulaWeight ≤ ρ.weight * ρ.weight ∧
      t.quasiWeight ≤ 4 * derivHeight d + ρ.weight * ρ.weight + ρ.weight := by
  let raw := statmanTranslateRaw d
  have hraw := statmanTranslateRaw_spec d hn hm
    (fun _ h => absurd h (Finset.notMem_empty _))
    (self_mem_propSubformulas γ)
    ((statmanAxioms γ).reverse)
    (fun ax hax => List.mem_reverse.mpr hax)
    (fun _ h => absurd h (Finset.notMem_empty _))
  have himps := nmImpsIntro_spec (statmanAxioms γ) raw []
  have hconc : (statmanTranslateProof d).conclusion = statmanStar γ := by
    rw [statmanTranslateProof, himps.1, hraw.1]; rfl
  have hlc : (statmanTranslateProof d).LocallyCorrect := himps.2.1.mpr hraw.2.1
  have hnorm : (statmanTranslateProof d).IsNormal := himps.2.2.1.mpr hraw.2.2.1
  have htc : (statmanTranslateProof d).ThreadsClosed [] :=
    himps.2.2.2.1 (by simpa using hraw.2.2.2.1)
  have hforms : ∀ φ ∈ (statmanTranslateProof d).formulas,
      φ ∈ (statmanStar γ).subformulas := by
    intro φ hφ
    rcases himps.2.2.2.2.1 φ hφ with hsub | hrf
    · rw [hraw.1] at hsub; exact hsub
    · exact hraw.2.2.2.2.1 φ hrf
  have hdfw : (statmanTranslateProof d).distinctFormulaWeight ≤
      (statmanStar γ).weight * (statmanStar γ).weight :=
    NMTree.distinctFormulaWeight_le_of_subformulas hforms
  have hlen : (statmanAxioms γ).length ≤ (statmanStar γ).weight := by
    rw [statmanStar, ImpFormula.weight_imps]; omega
  have hht : (statmanTranslateProof d).height ≤
      4 * derivHeight d + (statmanStar γ).weight := by
    rw [statmanTranslateProof, himps.2.2.2.2.2]
    have hrh := hraw.2.2.2.2.2
    dsimp only [raw] at *
    omega
  refine ⟨hconc, ⟨hlc, htc⟩, hnorm, hht, hdfw, ?_⟩
  rw [NMTree.quasiWeight_eq]
  omega

/-! ### 4. Proof of Lemma 4 (`AddendumHamiltonian1.tex:134-140`) -/

private theorem mem_propSubformulas_of_mem_balAnd {Atom : Type*}
    {l : List (Proposition Atom)} {A : Proposition Atom} (hA : A ∈ l) :
    A ∈ propSubformulas (balAnd l) := by
  classical
  let d0 : Derivation (IPL Atom) {balAnd l} (balAnd l) :=
    Derivation.ass (Finset.mem_singleton_self _)
  let d := derivBalAndElim l d0 hA trivial trivial trivial
  rcases elimChain_conclusion_mem_subformulas d.1 d.2.1 d.2.2.1 d.2.2.2.1 with ⟨B, hB, hmem⟩
  rcases Finset.mem_singleton.mp hB with rfl
  exact hmem

/-- Purely implicational `NM_→` formula `ρ_G := (α_G → ⊥)⋆` expressing in standard Statman
form that `G` has no directed Hamiltonian path. -/
@[expose] noncomputable def rhoG {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] : ImpFormula (Proposition (HamAtom V)) :=
  statmanStar (Cslib.Logic.HasImp.imp (alphaG G) ⊥)

theorem card_le_rhoG_weight {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ (rhoG G).weight := by
  classical
  set n := Fintype.card V
  by_cases hn : n ≤ 1
  · have hpos : 1 ≤ (rhoG G).weight := ImpFormula.weight_pos (rhoG G)
    omega
  · have hn2 : 2 ≤ n := by omega
    let v₀ : V := Classical.arbitrary V
    let jOf : Fin n → Fin n := fun i =>
      if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let φ : Fin n → Proposition (HamAtom V) := fun i =>
      Proposition.imp (.atom (i, v₀)) (.imp (.atom (jOf i, v₀)) ⊥)
    let ψ : Fin n → ImpFormula (Proposition (HamAtom V)) := fun i =>
      .imp (.atom (φ i)) (.imp (.atom (.atom (i, v₀))) (.atom (.imp (.atom (jOf i, v₀)) ⊥)))
    have hψ_inj : Function.Injective ψ := by
      intro i₁ i₂ hEq
      have h1 : φ i₁ = φ i₂ := by
        injection hEq with hA _
        injection hA
      injection h1 with hA _
      injection hA with hp
      exact (Prod.mk.inj hp).1
    have hψ_mem : ∀ i : Fin n,
        ψ i ∈ (statmanAxioms (Cslib.Logic.HasImp.imp (alphaG G) ⊥)).toFinset := by
      intro i
      rw [List.mem_toFinset]
      have hφB : φ i ∈ propSubformulas hamB := by
        refine mem_propSubformulas_of_mem_balAnd ?_
        rw [List.mem_flatMap]
        refine ⟨v₀, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
        rw [List.mem_flatMap]
        refine ⟨i, List.mem_finRange i, ?_⟩
        rw [List.mem_map]
        refine ⟨jOf i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩, rfl⟩
        intro heq
        have hv : (jOf i).val = i.val := congrArg Fin.val heq
        dsimp only [jOf] at hv
        split_ifs at hv with hz
        · simp only at hv; omega
        · simp only at hv; exact hz hv.symm
      have hφS : φ i ∈ propSubformulas (Cslib.Logic.HasImp.imp (alphaG G) ⊥) := by
        refine propSubformulas_trans hφB ?_
        change hamB ∈ propSubformulas
          (.imp (.and (.and (.and (.and hamA hamB) hamC) hamD) (hamE G)) ⊥)
        simp only [propSubformulas_and, propSubformulas_imp, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl
          (Or.inr (Or.inl (Or.inr (Or.inr (self_mem_propSubformulas hamB))))))))))
      exact mem_statmanAxioms_of_local hφS (by simp [φ, ψ])
    have hcard : n ≤ (statmanAxioms (Cslib.Logic.HasImp.imp (alphaG G) ⊥)).toFinset.card := by
      calc
        n = (Finset.univ : Finset (Fin n)).card := by simp [n]
        _ = (Finset.univ.image ψ).card := (Finset.card_image_of_injective _ hψ_inj).symm
        _ ≤ (statmanAxioms (Cslib.Logic.HasImp.imp (alphaG G) ⊥)).toFinset.card :=
          Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact hψ_mem i)
    calc
      n ≤ (statmanAxioms (Cslib.Logic.HasImp.imp (alphaG G) ⊥)).toFinset.card := hcard
      _ ≤ (statmanAxioms (Cslib.Logic.HasImp.imp (alphaG G) ⊥)).length :=
        List.toFinset_card_le _
      _ ≤ (rhoG G).weight := by
        rw [rhoG, statmanStar, ImpFormula.weight_imps]; omega

/-- **Lemma 4** (`AddendumHamiltonian1.tex:134-140`): For any finite nonempty non-Hamiltonian
directed graph `G`, the purely implicational formula `ρ_G` expressing that `G` has no
Hamiltonian paths admits a normal, quasi-polynomial tree-like `NM_→`-proof whose height is
polynomial in `|V_G|` and hence polynomial in `|ρ_G|`. -/
theorem lemma4_hamiltonian_quasi_poly_proof {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : ¬ HasHamiltonianPath G) :
    ∃ d : NMTree (Proposition (HamAtom V)),
      d.conclusion = rhoG G ∧
      d.IsProof ∧
      d.IsNormal ∧
      d.height ≤ 40 * (Fintype.card V) ^ 3 + (rhoG G).weight + 44 ∧
      d.height ≤ 41 * (rhoG G).weight ^ 3 + 44 ∧
      d.quasiWeight ≤ 42 * (rhoG G).weight ^ 3 + 44 := by
  let cor10 := corollary10_partial G hG
  let d := statmanTranslateProof cor10.1
  have hs := statmanTranslateProof_spec cor10.1 cor10.2.1 cor10.2.2.1
  have h10 := cor10.2.2.2
  have hcard : Fintype.card V ≤ (rhoG G).weight := card_le_rhoG_weight G
  have hwpos : 1 ≤ (rhoG G).weight := ImpFormula.weight_pos (rhoG G)
  have hcube : (Fintype.card V) ^ 3 ≤ (rhoG G).weight ^ 3 := Nat.pow_le_pow_left hcard 3
  have hsq : (rhoG G).weight ^ 2 ≤ (rhoG G).weight ^ 3 := Nat.pow_le_pow_right hwpos (by omega)
  have hlin : (rhoG G).weight ≤ (rhoG G).weight ^ 3 := by nlinarith
  refine ⟨d, hs.1, hs.2.1, hs.2.2.1, ?_, ?_, ?_⟩
  · have hh := hs.2.2.2.1
    change d.height ≤ 4 * derivHeight cor10.1 + (rhoG G).weight at hh
    omega
  · have hh := hs.2.2.2.1
    change d.height ≤ 4 * derivHeight cor10.1 + (rhoG G).weight at hh
    nlinarith
  · have hq := hs.2.2.2.2.2
    change d.quasiWeight ≤
      4 * derivHeight cor10.1 + (rhoG G).weight * (rhoG G).weight + (rhoG G).weight at hq
    nlinarith

end Papers.arxiv_2011_09262
