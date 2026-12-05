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

public import Papers.arxiv_2011_09262.Statman

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intuitionistic Frege Simulation of DAG-Like `NM_→` Proofs and Statman Back-Translation

Establishes the polynomial simulation chain needed for the Hrubeš (2007) lower bound against
DAG-like `NM_→` proofs:

1. Standard intuitionistic Frege (Hilbert) axiom schemas `IFregeAxiom`, line-based derivations
   `IFregeProof`, and subformula-bounded Frege pools `IFregePool F φ`.
2. Polynomial simulation `nmdag_to_ifregeProof`: every valid DAG-like `NM_→` proof `G` of `ρ`
   of weight `W` translates into an `IFregeProof` of `ρ.toProp` with `O(W³)` lines of formula
   weight `O(W²)`.
3. Statman back-translation `statman_back_translate`: substituting `q_δ ↦ δ` (truncated to
   `propSubformulas γ` so unused atoms in `G` cannot inflate formula size) and detaching all
   substituted Statman axioms yields a subformula-closed formula pool `F` of size polynomial in
   `G.weight` and `propWeight γ` such that `IFregePool F γ`.
-/

public section

namespace Papers.arxiv_2011_09262

open Cslib.Logic.PL

/-! ### 1. Intuitionistic Frege Axioms, Line Proofs, and Subformula Pools -/

/-- Standard intuitionistic Frege (Hilbert-style) axiom schemas over `Proposition Atom`. -/
inductive IFregeAxiom {Atom : Type*} : Proposition Atom → Prop where
  | axK (A B : Proposition Atom) : IFregeAxiom (.imp A (.imp B A))
  | axS (A B C : Proposition Atom) :
      IFregeAxiom (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | andE₁ (A B : Proposition Atom) : IFregeAxiom (.imp (.and A B) A)
  | andE₂ (A B : Proposition Atom) : IFregeAxiom (.imp (.and A B) B)
  | andI (A B : Proposition Atom) : IFregeAxiom (.imp A (.imp B (.and A B)))
  | orI₁ (A B : Proposition Atom) : IFregeAxiom (.imp A (.or A B))
  | orI₂ (A B : Proposition Atom) : IFregeAxiom (.imp B (.or A B))
  | orE (A B C : Proposition Atom) :
      IFregeAxiom (.imp (.imp A C) (.imp (.imp B C) (.imp (.or A B) C)))
  | efq (A : Proposition Atom) : IFregeAxiom (.imp .falsum A)

theorem IFregeAxiom.eval_true {Atom : Type*} (σ : Atom → Bool)
    {φ : Proposition Atom} (h : IFregeAxiom φ) : propEval σ φ = true := by
  cases h with
  | axK A B => simp only [propEval_imp]; cases propEval σ A <;> cases propEval σ B <;> rfl
  | axS A B C =>
    simp only [propEval_imp]
    cases propEval σ A <;> cases propEval σ B <;> cases propEval σ C <;> rfl
  | andE₁ A B =>
    simp only [propEval_imp, propEval_and]; cases propEval σ A <;> cases propEval σ B <;> rfl
  | andE₂ A B =>
    simp only [propEval_imp, propEval_and]; cases propEval σ A <;> cases propEval σ B <;> rfl
  | andI A B =>
    simp only [propEval_imp, propEval_and]; cases propEval σ A <;> cases propEval σ B <;> rfl
  | orI₁ A B =>
    simp only [propEval_imp, propEval_or]; cases propEval σ A <;> cases propEval σ B <;> rfl
  | orI₂ A B =>
    simp only [propEval_imp, propEval_or]; cases propEval σ A <;> cases propEval σ B <;> rfl
  | orE A B C =>
    simp only [propEval_imp, propEval_or]
    cases propEval σ A <;> cases propEval σ B <;> cases propEval σ C <;> rfl
  | efq _ => rfl

theorem IFregeAxiom.subst {Atom₁ Atom₂ : Type*} (f : Atom₁ → Proposition Atom₂)
    {φ : Proposition Atom₁} (h : IFregeAxiom φ) : IFregeAxiom (φ.subst f) := by
  cases h with
  | axK A B => exact .axK (A.subst f) (B.subst f)
  | axS A B C => exact .axS (A.subst f) (B.subst f) (C.subst f)
  | andE₁ A B => exact .andE₁ (A.subst f) (B.subst f)
  | andE₂ A B => exact .andE₂ (A.subst f) (B.subst f)
  | andI A B => exact .andI (A.subst f) (B.subst f)
  | orI₁ A B => exact .orI₁ (A.subst f) (B.subst f)
  | orI₂ A B => exact .orI₂ (A.subst f) (B.subst f)
  | orE A B C => exact .orE (A.subst f) (B.subst f) (C.subst f)
  | efq A => exact .efq (A.subst f)

/-- A valid intuitionistic Frege proof sequence (newest derived line at the head of the list). -/
inductive IFregeProof {Atom : Type*} : List (Proposition Atom) → Prop where
  | nil : IFregeProof []
  | ax {L : List (Proposition Atom)} (φ : Proposition Atom)
      (hL : IFregeProof L) (hax : IFregeAxiom φ) : IFregeProof (φ :: L)
  | mp {L : List (Proposition Atom)} {α β : Proposition Atom}
      (hL : IFregeProof L) (himp : Proposition.imp α β ∈ L) (harg : α ∈ L) :
      IFregeProof (β :: L)

theorem IFregeProof.subst {Atom₁ Atom₂ : Type*} (f : Atom₁ → Proposition Atom₂)
    {L : List (Proposition Atom₁)} (h : IFregeProof L) :
    IFregeProof (L.map (Proposition.subst f)) := by
  induction h with
  | nil => exact .nil
  | ax φ _ hax ih => exact .ax (φ.subst f) ih (hax.subst f)
  | @mp L' α β _ himp harg ih =>
    exact .mp ih (List.mem_map_of_mem (f := Proposition.subst f) himp)
      (List.mem_map_of_mem (f := Proposition.subst f) harg)

/-- Provability within a fixed ambient formula pool `F : List (Proposition Atom)` using only
axiom instances in `F` and modus ponens steps inside `F`. -/
inductive IFregePool {Atom : Type*} (F : List (Proposition Atom)) :
    Proposition Atom → Prop where
  | ax {φ : Proposition Atom} (hmem : φ ∈ F) (hax : IFregeAxiom φ) : IFregePool F φ
  | mp {α β : Proposition Atom} (hmem : β ∈ F)
      (himp : IFregePool F (.imp α β)) (harg : IFregePool F α) : IFregePool F β

theorem IFregePool.mem {Atom : Type*} {F : List (Proposition Atom)} {φ : Proposition Atom}
    (h : IFregePool F φ) : φ ∈ F := by
  cases h with
  | ax hmem _ => exact hmem
  | mp hmem _ _ => exact hmem

theorem IFregePool.mono {Atom : Type*} {F₁ F₂ : List (Proposition Atom)}
    (hsub : ∀ ψ ∈ F₁, ψ ∈ F₂) {φ : Proposition Atom} (h : IFregePool F₁ φ) :
    IFregePool F₂ φ := by
  induction h with
  | ax hmem hax => exact .ax (hsub _ hmem) hax
  | mp hmem _ _ ih₁ ih₂ => exact .mp (hsub _ hmem) ih₁ ih₂

theorem ifregePool_of_ifregeProof {Atom : Type*} {L : List (Proposition Atom)}
    (hL : IFregeProof L) :
    ∀ φ ∈ L, IFregePool (L.flatMap propSubformulas) φ := by
  induction hL with
  | nil => intro _ h; cases h
  | @ax L' ψ _ hax ih =>
    intro φ hφ
    have hsub : ∀ θ ∈ L'.flatMap propSubformulas, θ ∈ (ψ :: L').flatMap propSubformulas := by
      intro θ hθ; simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hθ
    have hhead : ψ ∈ (ψ :: L').flatMap propSubformulas := by
      simp only [List.flatMap_cons, List.mem_append]
      exact Or.inl (self_mem_propSubformulas ψ)
    rcases List.mem_cons.mp hφ with rfl | hmem
    · exact .ax hhead hax
    · exact (ih φ hmem).mono hsub
  | @mp L' α β _ himp harg ih =>
    intro φ hφ
    have hsub : ∀ θ ∈ L'.flatMap propSubformulas, θ ∈ (β :: L').flatMap propSubformulas := by
      intro θ hθ; simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hθ
    have hhead : β ∈ (β :: L').flatMap propSubformulas := by
      simp only [List.flatMap_cons, List.mem_append]
      exact Or.inl (self_mem_propSubformulas β)
    rcases List.mem_cons.mp hφ with rfl | hmem
    · exact .mp hhead ((ih _ himp).mono hsub) ((ih _ harg).mono hsub)
    · exact (ih φ hmem).mono hsub

/-! ### 2. Relative Frege Derivability and Combinators -/

/-- `IFregeDerivable k w Γ φ` means any valid Frege proof `L` containing `Γ` can be extended by
at most `k` lines, each of symbol weight `≤ w`, so that `φ` appears in the extended proof. -/
def IFregeDerivable {Atom : Type*} (k w : ℕ) (Γ : List (Proposition Atom))
    (φ : Proposition Atom) : Prop :=
  ∀ L : List (Proposition Atom), IFregeProof L → (∀ ψ ∈ Γ, ψ ∈ L) →
    ∃ L' : List (Proposition Atom),
      IFregeProof (L' ++ L) ∧ φ ∈ L' ++ L ∧ L'.length ≤ k ∧
        ∀ θ ∈ L', propWeight θ ≤ w

theorem derivable_hyp {Atom : Type*} {w : ℕ} {Γ : List (Proposition Atom)}
    {φ : Proposition Atom} (hφ : φ ∈ Γ) : IFregeDerivable 0 w Γ φ := by
  intro L hL hΓ
  exact ⟨[], hL, hΓ φ hφ, le_rfl, fun _ h => by cases h⟩

theorem derivable_ax {Atom : Type*} {w : ℕ} {Γ : List (Proposition Atom)}
    {φ : Proposition Atom} (hax : IFregeAxiom φ) (hw : propWeight φ ≤ w) :
    IFregeDerivable 1 w Γ φ := by
  intro L hL _
  refine ⟨[φ], .ax φ hL hax, List.mem_cons_self, le_rfl, ?_⟩
  intro θ hθ
  rcases List.mem_singleton.mp hθ with rfl
  exact hw

theorem derivable_mono {Atom : Type*} {k₁ k₂ w₁ w₂ : ℕ} {Γ₁ Γ₂ : List (Proposition Atom)}
    {φ : Proposition Atom} (hk : k₁ ≤ k₂) (hw : w₁ ≤ w₂) (hΓ : ∀ ψ ∈ Γ₁, ψ ∈ Γ₂)
    (hd : IFregeDerivable k₁ w₁ Γ₁ φ) : IFregeDerivable k₂ w₂ Γ₂ φ := by
  intro L hL hLΓ
  rcases hd L hL (fun ψ hψ => hLΓ ψ (hΓ ψ hψ)) with ⟨L', hP, hmem, hlen, hwt⟩
  exact ⟨L', hP, hmem, hlen.trans hk, fun θ hθ => (hwt θ hθ).trans hw⟩

theorem derivable_cut {Atom : Type*} {k₁ k₂ w : ℕ} {Γ : List (Proposition Atom)}
    {α β : Proposition Atom}
    (h₁ : IFregeDerivable k₁ w Γ α) (h₂ : IFregeDerivable k₂ w (α :: Γ) β) :
    IFregeDerivable (k₁ + k₂) w Γ β := by
  intro L hL hΓ
  rcases h₁ L hL hΓ with ⟨L₁, hP₁, hα, hlen₁, hwt₁⟩
  rcases h₂ (L₁ ++ L) hP₁ (fun ψ hψ => by
    rcases List.mem_cons.mp hψ with rfl | hψ'
    · exact hα
    · exact List.mem_append_right _ (hΓ ψ hψ')) with ⟨L₂, hP₂, hβ, hlen₂, hwt₂⟩
  refine ⟨L₂ ++ L₁, by simpa only [List.append_assoc] using hP₂,
    by simpa only [List.append_assoc] using hβ, ?_, ?_⟩
  · rw [List.length_append]; omega
  · intro θ hθ
    rcases List.mem_append.mp hθ with hθ₂ | hθ₁
    · exact hwt₂ θ hθ₂
    · exact hwt₁ θ hθ₁

theorem derivable_mp {Atom : Type*} {k₁ k₂ w : ℕ} {Γ : List (Proposition Atom)}
    {α β : Proposition Atom}
    (h₁ : IFregeDerivable k₁ w Γ (.imp α β))
    (h₂ : IFregeDerivable k₂ w Γ α)
    (hwβ : propWeight β ≤ w) :
    IFregeDerivable (k₁ + k₂ + 1) w Γ β := by
  intro L hL hΓ
  rcases h₁ L hL hΓ with ⟨L₁, hP₁, himp, hlen₁, hwt₁⟩
  rcases h₂ (L₁ ++ L) hP₁ (fun ψ hψ => List.mem_append_right _ (hΓ ψ hψ)) with
    ⟨L₂, hP₂, harg, hlen₂, hwt₂⟩
  have himp' : Proposition.imp α β ∈ L₂ ++ (L₁ ++ L) := List.mem_append_right _ himp
  have hP₃ : IFregeProof (β :: (L₂ ++ (L₁ ++ L))) := .mp hP₂ himp' harg
  refine ⟨β :: (L₂ ++ L₁), by simpa only [List.cons_append, List.append_assoc] using hP₃,
    List.mem_cons_self, ?_, ?_⟩
  · simp only [List.length_cons, List.length_append]; omega
  · intro θ hθ
    rcases List.mem_cons.mp hθ with rfl | hθ'
    · exact hwβ
    · rcases List.mem_append.mp hθ' with hθ₂ | hθ₁
      · exact hwt₂ θ hθ₂
      · exact hwt₁ θ hθ₁

theorem derivable_id {Atom : Type*} {M : ℕ} (A : Proposition Atom) (hA : propWeight A ≤ M) :
    IFregeDerivable 5 (13 * M + 13) [] (.imp A A) := by
  have hS : IFregeDerivable 1 (13 * M + 13) []
      (.imp (.imp A (.imp (.imp A A) A)) (.imp (.imp A (.imp A A)) (.imp A A))) :=
    derivable_ax (.axS A (.imp A A) A) (by simp; omega)
  have hK₁ : IFregeDerivable 1 (13 * M + 13) [] (.imp A (.imp (.imp A A) A)) :=
    derivable_ax (.axK A (.imp A A)) (by simp; omega)
  have hm₁ : IFregeDerivable 3 (13 * M + 13) [] (.imp (.imp A (.imp A A)) (.imp A A)) :=
    derivable_mp hS hK₁ (by simp; omega)
  have hK₂ : IFregeDerivable 1 (13 * M + 13) [] (.imp A (.imp A A)) :=
    derivable_ax (.axK A A) (by simp; omega)
  exact derivable_mp hm₁ hK₂ (by simp; omega)

theorem derivable_liftImp {Atom : Type*} {M : ℕ} (X A B : Proposition Atom)
    (hX : propWeight X ≤ M) (hA : propWeight A ≤ M) (hB : propWeight B ≤ M) :
    IFregeDerivable 4 (13 * M + 13) [.imp A B] (.imp (.imp X A) (.imp X B)) := by
  have hK : IFregeDerivable 1 (13 * M + 13) [.imp A B] (.imp (.imp A B) (.imp X (.imp A B))) :=
    derivable_ax (.axK (.imp A B) X) (by simp; omega)
  have h1 : IFregeDerivable 2 (13 * M + 13) [.imp A B] (.imp X (.imp A B)) :=
    derivable_mp hK (derivable_hyp List.mem_cons_self) (by simp; omega)
  have hS : IFregeDerivable 1 (13 * M + 13) [.imp A B]
      (.imp (.imp X (.imp A B)) (.imp (.imp X A) (.imp X B))) :=
    derivable_ax (.axS X A B) (by simp; omega)
  exact derivable_mp hS h1 (by simp; omega)

theorem derivable_trans {Atom : Type*} {M : ℕ} (A B C : Proposition Atom)
    (hA : propWeight A ≤ M) (hB : propWeight B ≤ M) (hC : propWeight C ≤ M) :
    IFregeDerivable 5 (13 * M + 13) [.imp A B, .imp B C] (.imp A C) := by
  have h1 : IFregeDerivable 4 (13 * M + 13) [.imp A B, .imp B C] (.imp (.imp A B) (.imp A C)) :=
    derivable_mono le_rfl le_rfl
      (fun ψ hψ => List.mem_cons_of_mem _ hψ)
      (derivable_liftImp A B C hA hB hC)
  exact derivable_mp h1 (derivable_hyp List.mem_cons_self) (by simp; omega)

theorem derivable_swap {Atom : Type*} {M : ℕ} (A B C : Proposition Atom)
    (hA : propWeight A ≤ M) (hB : propWeight B ≤ M) (hC : propWeight C ≤ M) :
    IFregeDerivable 8 (45 * M + 45) [.imp A (.imp B C)] (.imp B (.imp A C)) := by
  have hS : IFregeDerivable 1 (45 * M + 45) [.imp A (.imp B C)]
      (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) :=
    derivable_ax (.axS A B C) (by simp; omega)
  have h1 : IFregeDerivable 2 (45 * M + 45) [.imp A (.imp B C)] (.imp (.imp A B) (.imp A C)) :=
    derivable_mp hS (derivable_hyp List.mem_cons_self) (by simp; omega)
  have h2 : IFregeDerivable 4 (45 * M + 45)
      [.imp (.imp A B) (.imp A C), .imp A (.imp B C)]
      (.imp (.imp B (.imp A B)) (.imp B (.imp A C))) :=
    derivable_mono le_rfl (by omega)
      (fun ψ hψ => by
        rcases List.mem_singleton.mp hψ with rfl
        exact List.mem_cons_self)
      (derivable_liftImp (M := 2 * M + 1) B (.imp A B) (.imp A C)
        (by omega) (by simp; omega) (by simp; omega))
  have hK : IFregeDerivable 1 (45 * M + 45)
      [.imp (.imp A B) (.imp A C), .imp A (.imp B C)] (.imp B (.imp A B)) :=
    derivable_ax (.axK B A) (by simp; omega)
  have h3 : IFregeDerivable 6 (45 * M + 45)
      [.imp (.imp A B) (.imp A C), .imp A (.imp B C)] (.imp B (.imp A C)) :=
    derivable_mp h2 hK (by simp; omega)
  exact derivable_cut h1 h3

theorem derivable_swap_imp {Atom : Type*} {M : ℕ} (A Y Z : Proposition Atom)
    (hA : propWeight A ≤ M) (hY : propWeight Y ≤ M) (hZ : propWeight Z ≤ M) :
    IFregeDerivable 23 (400 * M + 400) [] (.imp (.imp A (.imp Y Z)) (.imp Y (.imp A Z))) := by
  let U := Proposition.imp A Y
  let V := Proposition.imp A Z
  have hU : propWeight U ≤ 2 * M + 1 := by
    simp [U]; omega
  have hV : propWeight V ≤ 2 * M + 1 := by
    simp [V]; omega
  have p₁ : IFregeDerivable 1 (400 * M + 400) [] (.imp (.imp U V) (.imp Y (.imp U V))) :=
    derivable_ax (.axK (.imp U V) Y) (by simp; omega)
  have p₂ : IFregeDerivable 1 (400 * M + 400) [.imp (.imp U V) (.imp Y (.imp U V))]
      (.imp (.imp Y (.imp U V)) (.imp (.imp Y U) (.imp Y V))) :=
    derivable_ax (.axS Y U V) (by simp; omega)
  have p₃ : IFregeDerivable 5 (400 * M + 400)
      [.imp (.imp Y (.imp U V)) (.imp (.imp Y U) (.imp Y V)),
       .imp (.imp U V) (.imp Y (.imp U V))]
      (.imp (.imp U V) (.imp (.imp Y U) (.imp Y V))) :=
    derivable_mono le_rfl (by omega)
      (fun ψ hψ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      (derivable_trans (M := 7 * M + 5) (.imp U V) (.imp Y (.imp U V)) (.imp (.imp Y U) (.imp Y V))
        (by simp; omega)
        (by simp; omega)
        (by simp; omega))
  have p₃' : IFregeDerivable 7 (400 * M + 400) []
      (.imp (.imp U V) (.imp (.imp Y U) (.imp Y V))) :=
    derivable_cut p₁ (derivable_cut p₂ p₃)
  have p₄ : IFregeDerivable 15 (400 * M + 400) []
      (.imp (.imp Y U) (.imp (.imp U V) (.imp Y V))) :=
    derivable_cut p₃'
      (derivable_mono le_rfl (by omega)
        (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact List.mem_cons_self)
        (derivable_swap (M := 5 * M + 4) (.imp U V) (.imp Y U) (.imp Y V)
          (by simp; omega)
          (by simp; omega)
          (by simp; omega)))
  have pK : IFregeDerivable 1 (400 * M + 400) [] (.imp Y U) :=
    derivable_ax (.axK Y A) (by simp [U]; omega)
  have p₅ : IFregeDerivable 17 (400 * M + 400) [] (.imp (.imp U V) (.imp Y V)) :=
    derivable_mp p₄ pK (by simp; omega)
  have p₆ : IFregeDerivable 1 (400 * M + 400) [.imp (.imp U V) (.imp Y V)]
      (.imp (.imp A (.imp Y Z)) (.imp U V)) :=
    derivable_ax (.axS A Y Z) (by simp [U, V]; omega)
  have p₇ : IFregeDerivable 5 (400 * M + 400)
      [.imp (.imp A (.imp Y Z)) (.imp U V), .imp (.imp U V) (.imp Y V)]
      (.imp (.imp A (.imp Y Z)) (.imp Y V)) :=
    derivable_mono le_rfl (by omega) (fun _ h => h)
      (derivable_trans (M := 5 * M + 4) (.imp A (.imp Y Z)) (.imp U V) (.imp Y V)
        (by simp; omega)
        (by simp; omega)
        (by simp; omega))
  exact derivable_cut p₅ (derivable_cut p₆ p₇)

/-! ### 3. List-Implication Combinators for `NMDag` Thread Contexts -/

/-- Right-nested implication `A₁ → A₂ → ... → Aₖ → B` on `Proposition Atom`. -/
@[expose] def propImps {Atom : Type*} :
    List (Proposition Atom) → Proposition Atom → Proposition Atom
  | [], B => B
  | A :: l, B => .imp A (propImps l B)

@[simp] theorem toProp_imps {α : Type*} (l : List (ImpFormula α)) (B : ImpFormula α) :
    (ImpFormula.imps l B).toProp = propImps (l.map ImpFormula.toProp) B.toProp := by
  induction l with
  | nil => rfl
  | cons A l ih => simp only [ImpFormula.imps_cons, ImpFormula.toProp_imp, List.map_cons, propImps,
    ih]

theorem propWeight_propImps_le_general {Atom : Type*} {M B₀ : ℕ}
    (l : List (Proposition Atom)) (B : Proposition Atom)
    (hl : ∀ X ∈ l, propWeight X ≤ M) (hB : propWeight B ≤ B₀) :
    propWeight (propImps l B) ≤ l.length * (M + 1) + B₀ := by
  induction l with
  | nil => simp only [propImps, List.length_nil, zero_mul, zero_add]; exact hB
  | cons A l ih =>
    have hA : propWeight A ≤ M := hl A List.mem_cons_self
    have hrec := ih (fun X hX => hl X (List.mem_cons_of_mem _ hX))
    simp only [propImps, propWeight_imp, List.length_cons]
    nlinarith

theorem propWeight_propImps_le {Atom : Type*} {M : ℕ} (l : List (Proposition Atom))
    (B : Proposition Atom) (hl : ∀ X ∈ l, propWeight X ≤ M) (hB : propWeight B ≤ M) :
    propWeight (propImps l B) ≤ (l.length + 1) * (M + 1) := by
  have h := propWeight_propImps_le_general l B hl hB
  nlinarith

theorem derivable_contract_imp {Atom : Type*} {M : ℕ} (l : List (Proposition Atom))
    (A B : Proposition Atom)
    (hl : ∀ X ∈ l, propWeight X ≤ M) (hA : propWeight A ≤ M) (hB : propWeight B ≤ M) :
    IFregeDerivable (32 * l.length + 16) (500 * (l.length + 3) * (M + 1)) []
      (.imp (.imp A (propImps l (.imp A B))) (propImps l (.imp A B))) := by
  induction l with
  | nil =>
    simp only [propImps, List.length_nil, mul_zero, zero_add]
    let W := 500 * 3 * (M + 1)
    have hS : IFregeDerivable 1 W []
        (.imp (.imp A (.imp A B)) (.imp (.imp A A) (.imp A B))) :=
      derivable_ax (.axS A A B) (by simp [W]; omega)
    have hSw : IFregeDerivable 9 W []
        (.imp (.imp A A) (.imp (.imp A (.imp A B)) (.imp A B))) :=
      derivable_cut hS
        (derivable_mono le_rfl (by simp only [W]; omega)
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact List.mem_cons_self)
          (derivable_swap (M := 3 * M + 2) (.imp A (.imp A B)) (.imp A A) (.imp A B)
            (by simp; omega)
            (by simp; omega)
            (by simp; omega)))
    have hId : IFregeDerivable 5 W [] (.imp A A) :=
      derivable_mono le_rfl (by simp only [W]; omega) (fun _ h => h) (derivable_id A hA)
    exact derivable_mono (by omega) le_rfl (fun _ h => h)
      (derivable_mp hSw hId (by simp only [propWeight_imp]; omega))
  | cons Y ms ih =>
    have hY : propWeight Y ≤ M := hl Y List.mem_cons_self
    have hms : ∀ X ∈ ms, propWeight X ≤ M := fun X hX => hl X (List.mem_cons_of_mem _ hX)
    let Z := propImps ms (.imp A B)
    have hZ : propWeight Z ≤ (ms.length + 3) * (M + 1) := by
      have h0 := propWeight_propImps_le_general (M := M) (B₀ := 2 * (M + 1)) ms (.imp A B)
        hms (by simp; omega)
      change propWeight Z ≤ _ at h0
      nlinarith
    let M' := (ms.length + 3) * (M + 1)
    let W := 500 * ((Y :: ms).length + 3) * (M + 1)
    have hA' : propWeight A ≤ M' := by simp only [M']; nlinarith
    have hY' : propWeight Y ≤ M' := by simp only [M']; nlinarith
    have h0 : IFregeDerivable (32 * ms.length + 16) W [] (.imp (.imp A Z) Z) :=
      derivable_mono le_rfl (by simp only [W, List.length_cons]; nlinarith) (fun _ h => h) (ih hms)
    have h1 : IFregeDerivable 4 W [.imp (.imp A Z) Z] (.imp (.imp Y (.imp A Z)) (.imp Y Z)) :=
      derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith) (fun _ h => h)
        (derivable_liftImp (M := 2 * M' + 1) Y (.imp A Z) Z
          (by omega) (by simp; omega) (by omega))
    have h1' := derivable_cut h0 h1
    have h2 : IFregeDerivable 23 W [.imp (.imp Y (.imp A Z)) (.imp Y Z)]
        (.imp (.imp A (.imp Y Z)) (.imp Y (.imp A Z))) :=
      derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith)
        (fun _ h => by cases h)
        (derivable_swap_imp (M := M') A Y Z hA' hY' hZ)
    have h3 : IFregeDerivable 5 W
        [.imp (.imp A (.imp Y Z)) (.imp Y (.imp A Z)),
         .imp (.imp Y (.imp A Z)) (.imp Y Z)]
        (.imp (.imp A (.imp Y Z)) (.imp Y Z)) :=
      derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith) (fun _ h => h)
        (derivable_trans (M := 3 * M' + 3) (.imp A (.imp Y Z)) (.imp Y (.imp A Z)) (.imp Y Z)
          (by simp; omega)
          (by simp; omega)
          (by simp; omega))
    have hfin := derivable_cut h1' (derivable_cut h2 h3)
    exact derivable_mono (by simp only [List.length_cons]; omega) le_rfl (fun _ h => h) hfin

theorem derivable_imps_sublist_imp {Atom : Type*} {M : ℕ}
    {l₁ l₂ : List (Proposition Atom)} (hsub : l₁.Sublist l₂) (B : Proposition Atom)
    (hl₂ : ∀ X ∈ l₂, propWeight X ≤ M) (hB : propWeight B ≤ M) :
    IFregeDerivable (6 * l₂.length + 5) (50 * (l₂.length + 2) * (M + 1)) []
      (.imp (propImps l₁ B) (propImps l₂ B)) := by
  induction hsub with
  | slnil =>
    simp only [propImps, List.length_nil, mul_zero, zero_add]
    exact derivable_mono le_rfl (by nlinarith) (fun _ h => h) (derivable_id B hB)
  | @cons l₁ l₂ X hsub ih =>
    have hX : propWeight X ≤ M := hl₂ X List.mem_cons_self
    have hl₂' : ∀ Y ∈ l₂, propWeight Y ≤ M := fun Y hY => hl₂ Y (List.mem_cons_of_mem _ hY)
    have hsub_len : l₁.length ≤ l₂.length := hsub.length_le
    have hw1 : propWeight (propImps l₁ B) ≤ (l₂.length + 1) * (M + 1) := by
      have := propWeight_propImps_le l₁ B (fun Y hY => hl₂' Y (hsub.subset hY)) hB
      nlinarith
    have hw2 : propWeight (propImps l₂ B) ≤ (l₂.length + 1) * (M + 1) :=
      propWeight_propImps_le l₂ B hl₂' hB
    let W := 50 * ((X :: l₂).length + 2) * (M + 1)
    let M' := 2 * (l₂.length + 2) * (M + 1)
    have h0 : IFregeDerivable (6 * l₂.length + 5) W [] (.imp (propImps l₁ B) (propImps l₂ B)) :=
      derivable_mono le_rfl (by simp only [W, List.length_cons]; nlinarith) (fun _ h => h) (ih hl₂')
    have hK : IFregeDerivable 1 W [.imp (propImps l₁ B) (propImps l₂ B)]
        (.imp (propImps l₂ B) (.imp X (propImps l₂ B))) :=
      derivable_ax (.axK (propImps l₂ B) X) (by
        simp [W, List.length_cons]; nlinarith)
    have hT : IFregeDerivable 5 W
        [.imp (propImps l₂ B) (.imp X (propImps l₂ B)),
         .imp (propImps l₁ B) (propImps l₂ B)]
        (.imp (propImps l₁ B) (.imp X (propImps l₂ B))) :=
      derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith)
        (fun ψ hψ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        (derivable_trans (M := M') (propImps l₁ B) (propImps l₂ B) (.imp X (propImps l₂ B))
          (by simp only [M']; nlinarith)
          (by simp only [M']; nlinarith)
          (by simp [M']; nlinarith))
    have hfin := derivable_cut h0 (derivable_cut hK hT)
    exact derivable_mono (by simp only [List.length_cons]; omega) le_rfl (fun _ h => h) hfin
  | @cons_cons l₁ l₂ X hsub ih =>
    have hX : propWeight X ≤ M := hl₂ X List.mem_cons_self
    have hl₂' : ∀ Y ∈ l₂, propWeight Y ≤ M := fun Y hY => hl₂ Y (List.mem_cons_of_mem _ hY)
    have hsub_len : l₁.length ≤ l₂.length := hsub.length_le
    have hw1 : propWeight (propImps l₁ B) ≤ (l₂.length + 1) * (M + 1) := by
      have := propWeight_propImps_le l₁ B (fun Y hY => hl₂' Y (hsub.subset hY)) hB
      nlinarith
    have hw2 : propWeight (propImps l₂ B) ≤ (l₂.length + 1) * (M + 1) :=
      propWeight_propImps_le l₂ B hl₂' hB
    let W := 50 * ((X :: l₂).length + 2) * (M + 1)
    let M' := (l₂.length + 1) * (M + 1)
    have h0 : IFregeDerivable (6 * l₂.length + 5) W [] (.imp (propImps l₁ B) (propImps l₂ B)) :=
      derivable_mono le_rfl (by simp only [W, List.length_cons]; nlinarith) (fun _ h => h) (ih hl₂')
    have hL : IFregeDerivable 4 W [.imp (propImps l₁ B) (propImps l₂ B)]
        (.imp (.imp X (propImps l₁ B)) (.imp X (propImps l₂ B))) :=
      derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith) (fun _ h => h)
        (derivable_liftImp (M := M') X (propImps l₁ B) (propImps l₂ B)
          (by simp only [M']; nlinarith) hw1 hw2)
    exact derivable_mono (by simp only [List.length_cons]; omega) le_rfl (fun _ h => h)
      (derivable_cut h0 hL)

theorem derivable_imps_dist {Atom : Type*} {M : ℕ}
    (l : List (Proposition Atom)) (A B : Proposition Atom)
    (hl : ∀ X ∈ l, propWeight X ≤ M) (hA : propWeight A ≤ M) (hB : propWeight B ≤ M) :
    IFregeDerivable (10 * l.length + 5) (80 * (l.length + 3) * (M + 1)) []
      (.imp (propImps l (.imp A B)) (.imp (propImps l A) (propImps l B))) := by
  induction l with
  | nil =>
    simp only [propImps, List.length_nil, mul_zero, zero_add]
    exact derivable_mono le_rfl (by nlinarith) (fun _ h => h)
      (derivable_id (M :=
        2 * M + 1) (.imp A B) (by simp; omega))
  | cons X xs ih =>
    have hX : propWeight X ≤ M := hl X List.mem_cons_self
    have hxs : ∀ Y ∈ xs, propWeight Y ≤ M := fun Y hY => hl Y (List.mem_cons_of_mem _ hY)
    let P := propImps xs (.imp A B)
    let Q := propImps xs A
    let R := propImps xs B
    have hP : propWeight P ≤ (xs.length + 2) * (M + 1) := by
      have h0 := propWeight_propImps_le_general (M := M) (B₀ := 2 * (M + 1)) xs (.imp A B)
        hxs (by simp; omega)
      change propWeight P ≤ _ at h0
      nlinarith
    have hQ : propWeight Q ≤ (xs.length + 1) * (M + 1) := propWeight_propImps_le xs A hxs hA
    have hR : propWeight R ≤ (xs.length + 1) * (M + 1) := propWeight_propImps_le xs B hxs hB
    let W := 80 * ((X :: xs).length + 3) * (M + 1)
    let M' := 3 * (xs.length + 2) * (M + 1)
    have h0 : IFregeDerivable (10 * xs.length + 5) W [] (.imp P (.imp Q R)) :=
      derivable_mono le_rfl (by simp only [W, List.length_cons]; nlinarith) (fun _ h => h) (ih hxs)
    have h1 : IFregeDerivable 4 W [.imp P (.imp Q R)] (.imp (.imp X P) (.imp X (.imp Q R))) :=
      derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith) (fun _ h => h)
        (derivable_liftImp (M := M') X P (.imp Q R)
          (by simp only [M']; nlinarith)
          (by simp only [M']; nlinarith)
          (by simp [M']; nlinarith))
    have h1' := derivable_cut h0 h1
    have h2 : IFregeDerivable 1 W [.imp (.imp X P) (.imp X (.imp Q R))]
        (.imp (.imp X (.imp Q R)) (.imp (.imp X Q) (.imp X R))) :=
      derivable_ax (.axS X Q R) (by simp [W, List.length_cons]; nlinarith)
    have h3 : IFregeDerivable 5 W
        [.imp (.imp X (.imp Q R)) (.imp (.imp X Q) (.imp X R)),
         .imp (.imp X P) (.imp X (.imp Q R))]
        (.imp (.imp X P) (.imp (.imp X Q) (.imp X R))) :=
      derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith)
        (fun ψ hψ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        (derivable_trans (M := M' + M + 2) (.imp X P) (.imp X (.imp Q R))
          (.imp (.imp X Q) (.imp X R))
          (by simp [M']; nlinarith)
          (by simp [M']; nlinarith)
          (by simp [M']; nlinarith))
    have hfin := derivable_cut h1' (derivable_cut h2 h3)
    exact derivable_mono (by simp only [List.length_cons]; omega) le_rfl (fun _ h => h) hfin

theorem propWeight_toProp {α : Type*} (φ : ImpFormula α) :
    propWeight φ.toProp = φ.weight := by
  induction φ with
  | atom _ => rfl
  | imp A B ihA ihB => simp only [ImpFormula.toProp_imp, propWeight_imp, ImpFormula.weight_imp, ihA,
    ihB]

theorem derivable_filter_discharge {α : Type*} {M : ℕ}
    (L : List (ImpFormula α)) (P₁ P₂ : ImpFormula α → Bool) (A B : ImpFormula α)
    (hL : ∀ X ∈ L, X.weight ≤ M) (hA : A.weight ≤ M) (hB : B.weight ≤ M)
    (himp : ∀ C ∈ L, P₁ C = true → C = A ∨ P₂ C = true) :
    IFregeDerivable ((32 * L.length + 30) * L.length + 1) (600 * (L.length + 4) * (M + 1)) []
      (.imp (propImps ((L.filter P₁).map ImpFormula.toProp) B.toProp)
            (propImps ((L.filter P₂).map ImpFormula.toProp) (.imp A.toProp B.toProp))) := by
  induction L with
  | nil =>
    simp only [List.filter_nil, List.map_nil, propImps, List.length_nil, mul_zero, zero_add]
    exact derivable_ax (.axK B.toProp A.toProp)
      (by simp [propWeight_toProp]; nlinarith)
  | cons C rest ih =>
    have hC : C.weight ≤ M := hL C List.mem_cons_self
    have hrest : ∀ X ∈ rest, X.weight ≤ M := fun X hX => hL X (List.mem_cons_of_mem _ hX)
    have himp_rest : ∀ X ∈ rest, P₁ X = true → X = A ∨ P₂ X = true :=
      fun X hX => himp X (List.mem_cons_of_mem _ hX)
    let R₁ := propImps ((rest.filter P₁).map ImpFormula.toProp) B.toProp
    let R₂ := propImps ((rest.filter P₂).map ImpFormula.toProp) (.imp A.toProp B.toProp)
    have hR₁ : propWeight R₁ ≤ (rest.length + 1) * (M + 1) := by
      have h1 := propWeight_propImps_le (M := M) ((rest.filter P₁).map ImpFormula.toProp) B.toProp
        (fun Y hY => by
          rcases List.mem_map.mp hY with ⟨X, hX, rfl⟩
          rw [propWeight_toProp]
          exact hrest X (List.mem_filter.mp hX).1)
        (by rw [propWeight_toProp]; exact hB)
      have hlen : ((rest.filter P₁).map ImpFormula.toProp).length ≤ rest.length := by
        rw [List.length_map]; exact List.length_filter_le _ _
      nlinarith
    have hR₂ : propWeight R₂ ≤ (rest.length + 3) * (M + 1) := by
      have hsub : ∀ Y ∈ (rest.filter P₂).map ImpFormula.toProp, propWeight Y ≤ M := by
        intro Y hY
        rcases List.mem_map.mp hY with ⟨X, hX, rfl⟩
        rw [propWeight_toProp]; exact hrest X (List.mem_filter.mp hX).1
      have hlen : ((rest.filter P₂).map ImpFormula.toProp).length ≤ rest.length := by
        rw [List.length_map]; exact List.length_filter_le _ _
      have h0 := propWeight_propImps_le_general (M := M) (B₀ := 2 * (M + 1))
        ((rest.filter P₂).map ImpFormula.toProp) (.imp A.toProp B.toProp)
        hsub (by simp [propWeight_toProp]; omega)
      change propWeight R₂ ≤ _ at h0
      nlinarith
    let W := 600 * ((C :: rest).length + 4) * (M + 1)
    let k₀ := (32 * rest.length + 30) * rest.length + 1
    have hrec : IFregeDerivable k₀ W [] (.imp R₁ R₂) :=
      derivable_mono le_rfl (by simp only [W, List.length_cons]; nlinarith) (fun _ h => h)
        (ih hrest himp_rest)
    cases hP₁ : P₁ C with
    | false =>
      cases hP₂ : P₂ C with
      | false =>
        simp only [List.filter_cons, hP₁, hP₂, Bool.false_eq_true, ↓reduceIte]
        exact derivable_mono (by simp only [k₀, List.length_cons]; nlinarith) le_rfl
          (fun _ h => h) hrec
      | true =>
        simp only [List.filter_cons, hP₁, hP₂, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, propImps]
        let M' := 2 * (rest.length + 4) * (M + 1)
        have hK : IFregeDerivable 1 W [.imp R₁ R₂] (.imp R₂ (.imp C.toProp R₂)) :=
          derivable_ax (.axK R₂ C.toProp)
            (by simp [W, List.length_cons, propWeight_toProp]; nlinarith)
        have hT : IFregeDerivable 5 W [.imp R₂ (.imp C.toProp R₂), .imp R₁ R₂]
            (.imp R₁ (.imp C.toProp R₂)) :=
          derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith)
            (fun ψ hψ => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
              rcases hψ with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self)
            (derivable_trans (M := M') R₁ R₂ (.imp C.toProp R₂)
              (by simp only [M']; nlinarith)
              (by simp only [M']; nlinarith)
              (by simp [M', propWeight_toProp]; nlinarith))
        exact derivable_mono (by simp only [k₀, List.length_cons]; nlinarith) le_rfl
          (fun _ h => h) (derivable_cut hrec (derivable_cut hK hT))
    | true =>
      cases hP₂ : P₂ C with
      | true =>
        simp only [List.filter_cons, hP₁, hP₂, ↓reduceIte, List.map_cons, propImps]
        let M' := (rest.length + 3) * (M + 1)
        have hL' : IFregeDerivable 4 W [.imp R₁ R₂]
            (.imp (.imp C.toProp R₁) (.imp C.toProp R₂)) :=
          derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith) (fun _ h => h)
            (derivable_liftImp (M := M') C.toProp R₁ R₂
              (by simp only [M', propWeight_toProp]; nlinarith)
              (by simp only [M']; nlinarith) hR₂)
        exact derivable_mono (by simp only [k₀, List.length_cons]; nlinarith) le_rfl
          (fun _ h => h) (derivable_cut hrec hL')
      | false =>
        have hCA : C = A := by
          rcases himp C List.mem_cons_self hP₁ with hEq | hP₂'
          · exact hEq
          · rw [hP₂] at hP₂'; cases hP₂'
        subst hCA
        simp only [List.filter_cons, hP₁, hP₂, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, propImps]
        let ms := (rest.filter P₂).map ImpFormula.toProp
        have hms_len : ms.length ≤ rest.length := by
          simp only [ms, List.length_map]; exact List.length_filter_le _ _
        let M' := (rest.length + 4) * (M + 1)
        have h1 : IFregeDerivable 4 W [.imp R₁ R₂]
            (.imp (.imp C.toProp R₁) (.imp C.toProp R₂)) :=
          derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith) (fun _ h => h)
            (derivable_liftImp (M := M') C.toProp R₁ R₂
              (by simp only [M', propWeight_toProp]; nlinarith)
              (by simp only [M']; nlinarith)
              (by simp only [M']; nlinarith))
        have h1' : IFregeDerivable (k₀ + 4) W [] (.imp (.imp C.toProp R₁) (.imp C.toProp R₂)) :=
          derivable_cut hrec h1
        have h2 : IFregeDerivable (32 * rest.length + 16) W
            [.imp (.imp C.toProp R₁) (.imp C.toProp R₂)]
            (.imp (.imp C.toProp R₂) R₂) :=
          derivable_mono (by omega)
            (by
              have : 500 * (ms.length + 3) * (M + 1) ≤ W := by
                simp only [W, List.length_cons]; nlinarith
              exact this)
            (fun _ h => by cases h)
            (derivable_contract_imp (M := M) ms C.toProp B.toProp
              (fun Y hY => by
                rcases List.mem_map.mp hY with ⟨X, hX, rfl⟩
                rw [propWeight_toProp]; exact hrest X (List.mem_filter.mp hX).1)
              (by rw [propWeight_toProp]; exact hC)
              (by rw [propWeight_toProp]; exact hB))
        have h3 : IFregeDerivable 5 W
            [.imp (.imp C.toProp R₂) R₂, .imp (.imp C.toProp R₁) (.imp C.toProp R₂)]
            (.imp (.imp C.toProp R₁) R₂) :=
          derivable_mono le_rfl (by simp only [W, M', List.length_cons]; nlinarith)
            (fun ψ hψ => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
              rcases hψ with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self)
            (derivable_trans (M := 2 * M') (.imp C.toProp R₁) (.imp C.toProp R₂) R₂
              (by simp [M', propWeight_toProp]; nlinarith)
              (by simp [M', propWeight_toProp]; nlinarith)
              (by simp only [M']; nlinarith))
        exact derivable_mono (by simp only [k₀, List.length_cons]; nlinarith) le_rfl
          (fun _ h => h) (derivable_cut h1' (derivable_cut h2 h3))

/-! ### 4. Polynomial Simulation of `NMDag` by `IFregeProof` -/

private noncomputable def dagNodePred {α : Type*} (G : NMDag α)
    (u : Fin G.numNodes) (C : ImpFormula α) : Bool :=
  Classical.propDecidable (G.UndischargedPath C u) |>.decide

private noncomputable def dagNodeHyps {α : Type*} (G : NMDag α)
    (u : Fin G.numNodes) : List (Proposition α) :=
  (((List.finRange G.numNodes).map G.formula).filter (dagNodePred G u)).map ImpFormula.toProp

private noncomputable def dagNodeGoal {α : Type*} (G : NMDag α)
    (u : Fin G.numNodes) : Proposition α :=
  propImps (dagNodeHyps G u) (G.formula u).toProp

private theorem dagNodePred_eq_true {α : Type*} (G : NMDag α)
    (u : Fin G.numNodes) (C : ImpFormula α) :
    dagNodePred G u C = true ↔ G.UndischargedPath C u := by
  simp only [dagNodePred]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem sublist_filter_of_imp {β : Type*} (l : List β) (P₁ P₂ : β → Bool)
    (h : ∀ x ∈ l, P₁ x = true → P₂ x = true) :
    (l.filter P₁).Sublist (l.filter P₂) := by
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases h1 : P₁ a with
    | false =>
      rw [List.filter_cons_of_neg (by simp [h1])]
      cases h2 : P₂ a with
      | false => rw [List.filter_cons_of_neg (by simp [h2])]; exact ih'
      | true => rw [List.filter_cons_of_pos h2]; exact .cons a ih'
    | true =>
      have h2 : P₂ a = true := h a List.mem_cons_self h1
      rw [List.filter_cons_of_pos h1, List.filter_cons_of_pos h2]
      exact .cons_cons a ih'

private theorem nmdag_numNodes_le_weight {α : Type*} (G : NMDag α) :
    G.numNodes ≤ G.weight := by
  calc
    G.numNodes = ∑ _u : Fin G.numNodes, 1 := by simp
    _ ≤ ∑ u : Fin G.numNodes, (G.formula u).weight :=
      Finset.sum_le_sum fun u _ => ImpFormula.weight_pos (G.formula u)
    _ = G.weight := rfl

private theorem nmdag_formula_weight_le {α : Type*} (G : NMDag α) (u : Fin G.numNodes) :
    (G.formula u).weight ≤ G.weight :=
  Finset.single_le_sum (f := fun v => (G.formula v).weight)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)

private theorem nmdag_node_step {α : Type*} (G : NMDag α) (u : Fin G.numNodes) :
    let W := G.weight
    let Γu :=
      ((Finset.univ.filter (fun v => Classical.propDecidable (G.Edge u v) |>.decide)).toList).map
        (dagNodeGoal G)
    IFregeDerivable (40 * (W + 1) ^ 2) (600 * (W + 5) * (W + 1)) Γu (dagNodeGoal G u) := by
  classical
  intro W Γu
  let L₀ := (List.finRange G.numNodes).map G.formula
  have hL₀_len : L₀.length ≤ W := by
    simp only [L₀, List.length_map, List.length_finRange]
    exact nmdag_numNodes_le_weight G
  have hL₀_wt : ∀ X ∈ L₀, X.weight ≤ W := by
    intro X hX
    rcases List.mem_map.mp hX with ⟨v, _, rfl⟩
    exact nmdag_formula_weight_le G v
  have hhyps_len : ∀ v : Fin G.numNodes, (dagNodeHyps G v).length ≤ W := by
    intro v
    simp only [dagNodeHyps, List.length_map]
    exact (List.length_filter_le _ _).trans hL₀_len
  have hhyps_wt : ∀ v : Fin G.numNodes, ∀ Y ∈ dagNodeHyps G v, propWeight Y ≤ W := by
    intro v Y hY
    rcases List.mem_map.mp hY with ⟨X, hX, rfl⟩
    rw [propWeight_toProp]
    exact hL₀_wt X (List.mem_filter.mp hX).1
  have hgoal_wt : ∀ v : Fin G.numNodes,
      propWeight (dagNodeGoal G v) ≤ 600 * (W + 5) * (W + 1) := by
    intro v
    have h1 := propWeight_propImps_le (M := W) (dagNodeHyps G v) (G.formula v).toProp
      (hhyps_wt v) (by rw [propWeight_toProp]; exact nmdag_formula_weight_le G v)
    have h2 := hhyps_len v
    change propWeight (dagNodeGoal G v) ≤ ((dagNodeHyps G v).length + 1) * (W + 1) at h1
    nlinarith
  have hv := G.valid u
  cases hr : G.rule u with
  | leaf =>
    let A := G.formula u
    have hAu : A.toProp ∈ dagNodeHyps G u := by
      simp only [dagNodeHyps, List.mem_map]
      refine ⟨A, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩, ?_⟩, rfl⟩
      exact (dagNodePred_eq_true G u A).mpr (NMDag.UndischargedPath.leaf u hr rfl)
    have hsub : [A.toProp].Sublist (dagNodeHyps G u) := List.singleton_sublist.mpr hAu
    let Wmax := 600 * (W + 5) * (W + 1)
    have hId : IFregeDerivable 5 Wmax Γu (propImps [A.toProp] A.toProp) :=
      derivable_mono le_rfl (by simp only [Wmax]; nlinarith) (fun _ h => by cases h)
        (derivable_id (M :=
          W) A.toProp (by rw [propWeight_toProp]; exact nmdag_formula_weight_le G u))
    have hSub : IFregeDerivable (6 * (dagNodeHyps G u).length + 5) Wmax Γu
        (.imp (propImps [A.toProp] A.toProp) (dagNodeGoal G u)) :=
      derivable_mono le_rfl
        (by have := hhyps_len u; simp only [Wmax]; nlinarith)
        (fun _ h => by cases h)
        (derivable_imps_sublist_imp (M := W) hsub A.toProp (hhyps_wt u)
          (by rw [propWeight_toProp]; exact nmdag_formula_weight_le G u))
    exact derivable_mono (by have := hhyps_len u; nlinarith) le_rfl (fun _ h => h)
      (derivable_mp hSub hId (hgoal_wt u))
  | impI p A B =>
    rw [hr] at hv
    rcases hv with ⟨hfu, hfp⟩
    have hp_mem : dagNodeGoal G p ∈ Γu := by
      simp only [Γu, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨p, ?_, rfl⟩
      have hedge : G.Edge u p := NMDag.edge_of_impI hr
      exact @decide_eq_true _ (Classical.propDecidable _) hedge
    have hAB_wt : (ImpFormula.imp A B).weight ≤ W := hfu ▸ nmdag_formula_weight_le G u
    have hA_wt : A.weight ≤ W := by simp only [ImpFormula.weight_imp] at hAB_wt; omega
    have hB_wt : B.weight ≤ W := hfp ▸ nmdag_formula_weight_le G p
    have himp_pred : ∀ C ∈ L₀, dagNodePred G p C = true → C = A ∨ dagNodePred G u C = true := by
      intro C _ hCp
      by_cases hCA : C = A
      · exact Or.inl hCA
      · right
        exact (dagNodePred_eq_true G u C).mpr
          (NMDag.UndischargedPath.impI hr (Ne.symm hCA) ((dagNodePred_eq_true G p C).mp hCp))
    let Wmax := 600 * (W + 5) * (W + 1)
    have hDis : IFregeDerivable ((32 * L₀.length + 30) * L₀.length + 1) Wmax Γu
        (.imp (dagNodeGoal G p) (dagNodeGoal G u)) := by
      have h0 := derivable_filter_discharge (M := W) L₀ (dagNodePred G p) (dagNodePred G u) A B
        hL₀_wt hA_wt hB_wt himp_pred
      have hgoal_eq :
          Proposition.imp
            (propImps ((L₀.filter (dagNodePred G p)).map ImpFormula.toProp) B.toProp)
            (propImps ((L₀.filter (dagNodePred G u)).map ImpFormula.toProp)
              (.imp A.toProp B.toProp)) =
          Proposition.imp (dagNodeGoal G p) (dagNodeGoal G u) := by
        simp only [dagNodeGoal, dagNodeHyps, L₀, hfp, hfu, ImpFormula.toProp_imp]
      rw [hgoal_eq] at h0
      exact derivable_mono le_rfl (by simp only [Wmax]; nlinarith) (fun _ h => by cases h) h0
    exact derivable_mono (by nlinarith) le_rfl (fun _ h => h)
      (derivable_mp hDis (derivable_hyp hp_mem) (hgoal_wt u))
  | impE maj min A B =>
    rw [hr] at hv
    rcases hv with ⟨hfu, hfmaj, hfmin⟩
    have hmaj_mem : dagNodeGoal G maj ∈ Γu := by
      simp only [Γu, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨maj, ?_, rfl⟩
      have hedge : G.Edge u maj := NMDag.edge_of_impE_left hr
      exact @decide_eq_true _ (Classical.propDecidable _) hedge
    have hmin_mem : dagNodeGoal G min ∈ Γu := by
      simp only [Γu, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨min, ?_, rfl⟩
      have hedge : G.Edge u min := NMDag.edge_of_impE_right hr
      exact @decide_eq_true _ (Classical.propDecidable _) hedge
    have hAB_wt : (ImpFormula.imp A B).weight ≤ W := hfmaj ▸ nmdag_formula_weight_le G maj
    have hA_wt : A.weight ≤ W := hfmin ▸ nmdag_formula_weight_le G min
    have hB_wt : B.weight ≤ W := hfu ▸ nmdag_formula_weight_le G u
    have hsub_maj : (dagNodeHyps G maj).Sublist (dagNodeHyps G u) := by
      refine List.Sublist.map ImpFormula.toProp (sublist_filter_of_imp L₀ _ _ ?_)
      intro C _ hC
      exact (dagNodePred_eq_true G u C).mpr
        (NMDag.UndischargedPath.impE_left hr ((dagNodePred_eq_true G maj C).mp hC))
    have hsub_min : (dagNodeHyps G min).Sublist (dagNodeHyps G u) := by
      refine List.Sublist.map ImpFormula.toProp (sublist_filter_of_imp L₀ _ _ ?_)
      intro C _ hC
      exact (dagNodePred_eq_true G u C).mpr
        (NMDag.UndischargedPath.impE_right hr ((dagNodePred_eq_true G min C).mp hC))
    let Wmax := 600 * (W + 5) * (W + 1)
    have hLiftMaj0 : IFregeDerivable (6 * (dagNodeHyps G u).length + 5) Wmax Γu
        (.imp (dagNodeGoal G maj) (propImps (dagNodeHyps G u) (.imp A.toProp B.toProp))) := by
      have h0 := derivable_imps_sublist_imp (M := 2 * W + 1) hsub_maj (.imp A.toProp B.toProp)
        (fun Y hY => by have := hhyps_wt u Y hY; omega)
        (by simp [propWeight_toProp]; omega)
      have heq : propImps (dagNodeHyps G maj) (.imp A.toProp B.toProp) = dagNodeGoal G maj := by
        simp only [dagNodeGoal, hfmaj, ImpFormula.toProp_imp]
      rw [heq] at h0
      exact derivable_mono le_rfl
        (by have := hhyps_len u; simp only [Wmax]; nlinarith)
        (fun _ h => by cases h) h0
    have hMajU := derivable_mp hLiftMaj0 (derivable_hyp hmaj_mem) (by
        have h1 := propWeight_propImps_le (M := 2 * W + 1) (dagNodeHyps G u)
          (.imp A.toProp B.toProp)
          (fun Y hY => by have := hhyps_wt u Y hY; omega)
          (by simp [propWeight_toProp]; omega)
        have h2 := hhyps_len u
        simp only [Wmax]; nlinarith)
    have hLiftMin0 : IFregeDerivable (6 * (dagNodeHyps G u).length + 5) Wmax Γu
        (.imp (dagNodeGoal G min) (propImps (dagNodeHyps G u) A.toProp)) := by
      have h0 := derivable_imps_sublist_imp (M := W) hsub_min A.toProp
        (hhyps_wt u) (by rw [propWeight_toProp]; exact hA_wt)
      have heq : propImps (dagNodeHyps G min) A.toProp = dagNodeGoal G min := by
        simp only [dagNodeGoal, hfmin]
      rw [heq] at h0
      exact derivable_mono le_rfl
        (by have := hhyps_len u; simp only [Wmax]; nlinarith)
        (fun _ h => by cases h) h0
    have hMinU := derivable_mp hLiftMin0 (derivable_hyp hmin_mem) (by
        have h1 := propWeight_propImps_le (M := W) (dagNodeHyps G u) A.toProp
          (hhyps_wt u) (by rw [propWeight_toProp]; exact hA_wt)
        have h2 := hhyps_len u
        simp only [Wmax]; nlinarith)
    have hDist : IFregeDerivable (10 * (dagNodeHyps G u).length + 5) Wmax Γu
        (.imp (propImps (dagNodeHyps G u) (.imp A.toProp B.toProp))
              (.imp (propImps (dagNodeHyps G u) A.toProp) (dagNodeGoal G u))) := by
      have h0 := derivable_imps_dist (M := W) (dagNodeHyps G u) A.toProp B.toProp
        (hhyps_wt u) (by rw [propWeight_toProp]; exact hA_wt)
        (by rw [propWeight_toProp]; exact hB_wt)
      have heq : propImps (dagNodeHyps G u) B.toProp = dagNodeGoal G u := by
        simp only [dagNodeGoal, hfu]
      rw [heq] at h0
      exact derivable_mono le_rfl
        (by have := hhyps_len u; simp only [Wmax]; nlinarith)
        (fun _ h => by cases h) h0
    have hAp1 := derivable_mp hDist hMajU (by
      have h1 := propWeight_propImps_le (M := W) (dagNodeHyps G u) A.toProp
        (hhyps_wt u) (by rw [propWeight_toProp]; exact hA_wt)
      have h2 := propWeight_propImps_le (M := W) (dagNodeHyps G u) (G.formula u).toProp
        (hhyps_wt u) (by rw [propWeight_toProp]; exact nmdag_formula_weight_le G u)
      change propWeight (dagNodeGoal G u) ≤ _ at h2
      have h3 := hhyps_len u
      simp [Wmax]
      nlinarith)
    have hAp2 := derivable_mp hAp1 hMinU (hgoal_wt u)
    exact derivable_mono (by have := hhyps_len u; nlinarith) le_rfl (fun _ h => h) hAp2

/-- Polynomial simulation of any DAG-like `NM_→` proof `G` by an `IFregeProof` of
`G.conclusion.toProp`. -/
theorem nmdag_to_ifregeProof {α : Type*} (G : NMDag α) (hG : G.IsProof) :
    ∃ L : List (Proposition α),
      IFregeProof L ∧
      G.conclusion.toProp ∈ L ∧
      L.length ≤ 40 * (G.weight + 1) ^ 3 ∧
      ∀ θ ∈ L, propWeight θ ≤ 600 * (G.weight + 5) * (G.weight + 1) := by
  classical
  rcases G.exists_rank_lt_of_edge with ⟨rank, hedge_rank⟩
  let W := G.weight
  let stepK := 40 * (W + 1) ^ 2
  let maxW := 600 * (W + 5) * (W + 1)
  have hloop : ∀ k : ℕ, k ≤ G.numNodes →
      ∃ (S : Finset (Fin G.numNodes)) (L : List (Proposition α)),
        S.card = k ∧
        (∀ u ∈ S, ∀ v : Fin G.numNodes, G.Edge u v → v ∈ S) ∧
        IFregeProof L ∧
        (∀ u ∈ S, dagNodeGoal G u ∈ L) ∧
        L.length ≤ k * stepK ∧
        ∀ θ ∈ L, propWeight θ ≤ maxW := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, [], rfl, fun _ h => absurd h (Finset.notMem_empty _), .nil,
        fun _ h => absurd h (Finset.notMem_empty _), by simp, fun _ h => by cases h⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨S, L, hcard, hclosed, hPL, hmemL, hlenL, hwtL⟩
      have hne : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin G.numNodes)) ⊆ S :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hc := Finset.card_le_card hsub
        simp only [Finset.card_univ, Fintype.card_fin] at hc
        omega
      rcases Finset.exists_min_image (Finset.univ \ S) rank hne with ⟨u, hu, hmin⟩
      have hu_notS : u ∉ S := (Finset.mem_sdiff.mp hu).2
      have hprem_in_S : ∀ v : Fin G.numNodes, G.Edge u v → v ∈ S := by
        intro v he
        by_contra hv_notS
        have hv_sdiff : v ∈ Finset.univ \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_notS⟩
        have hle := hmin v hv_sdiff
        have hlt := hedge_rank u v he
        omega
      have hstep := nmdag_node_step G u
      rcases hstep L hPL (fun ψ hψ => by
        rcases List.mem_map.mp hψ with ⟨v, hv, rfl⟩
        have hv' := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
        have hedge : G.Edge u v := @of_decide_eq_true _ (Classical.propDecidable _) hv'
        exact hmemL v (hprem_in_S v hedge)) with ⟨L', hPL', hu_in, hlen', hwt'⟩
      refine ⟨insert u S, L' ++ L, Finset.card_insert_of_notMem hu_notS ▸ congrArg (· + 1) hcard,
        ?_, hPL', ?_, ?_, ?_⟩
      · intro x hx v he
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Finset.mem_insert_of_mem (hprem_in_S v he)
        · exact Finset.mem_insert_of_mem (hclosed x hxS v he)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hu_in
        · exact List.mem_append_right _ (hmemL x hxS)
      · rw [List.length_append, Nat.succ_mul]
        dsimp only [stepK, W] at hlen' hlenL ⊢
        omega
      · intro θ hθ
        rcases List.mem_append.mp hθ with hθ' | hθ₀
        · exact hwt' θ hθ'
        · exact hwtL θ hθ₀
  rcases hloop G.numNodes le_rfl with ⟨S, L, hcard, _, hPL, hmemL, hlenL, hwtL⟩
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
  have hroot_mem : dagNodeGoal G G.root ∈ L :=
    hmemL G.root (hSuniv.symm ▸ Finset.mem_univ G.root)
  have hroot_hyps : dagNodeHyps G G.root = [] := by
    simp only [dagNodeHyps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro C _ hpred
    exact hG C ((dagNodePred_eq_true G G.root C).mp hpred)
  have hroot_eq : dagNodeGoal G G.root = G.conclusion.toProp := by
    simp only [dagNodeGoal, hroot_hyps, propImps, NMDag.conclusion_eq]
  rw [hroot_eq] at hroot_mem
  refine ⟨L, hPL, hroot_mem, ?_, hwtL⟩
  have hnW : G.numNodes ≤ W := nmdag_numNodes_le_weight G
  calc
    L.length ≤ G.numNodes * stepK := hlenL
    _ ≤ (W + 1) * (40 * (W + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
    _ = 40 * (W + 1) ^ 3 := by ring

/-! ### 5. Statman Back-Translation into Subformula-Closed `IFregePool` -/

private theorem propWeight_le_of_mem_propSubformulas {Atom : Type*} :
    ∀ {γ δ : Proposition Atom}, δ ∈ propSubformulas γ → propWeight δ ≤ propWeight γ
  | .atom _, _, h => by rcases List.mem_singleton.mp h with rfl; exact le_rfl
  | .falsum, _, h => by rcases List.mem_singleton.mp h with rfl; exact le_rfl
  | .and A B, _, h => by
    simp only [propSubformulas_and, List.mem_cons, List.mem_append] at h
    rcases h with rfl | hA | hB
    · exact le_rfl
    · have := propWeight_le_of_mem_propSubformulas hA; simp; omega
    · have := propWeight_le_of_mem_propSubformulas hB; simp; omega
  | .or A B, _, h => by
    simp only [propSubformulas_or, List.mem_cons, List.mem_append] at h
    rcases h with rfl | hA | hB
    · exact le_rfl
    · have := propWeight_le_of_mem_propSubformulas hA; simp; omega
    · have := propWeight_le_of_mem_propSubformulas hB; simp; omega
  | .imp A B, _, h => by
    simp only [propSubformulas_imp, List.mem_cons, List.mem_append] at h
    rcases h with rfl | hA | hB
    · exact le_rfl
    · have := propWeight_le_of_mem_propSubformulas hA; simp; omega
    · have := propWeight_le_of_mem_propSubformulas hB; simp; omega

/-- Bounded substitution mapping `δ ∈ propSubformulas γ` to `δ` and all other propositions to `⊥`,
so unused junk atoms inside an `NMDag` cannot inflate formula weight above `propWeight γ`. -/
def statmanSubst {Atom : Type*} [DecidableEq Atom] (γ : Proposition Atom)
    (δ : Proposition Atom) : Proposition Atom :=
  if δ ∈ propSubformulas γ then δ else .falsum

theorem propWeight_statmanSubst_le {Atom : Type*} [DecidableEq Atom]
    (γ δ : Proposition Atom) :
    propWeight (statmanSubst γ δ) ≤ propWeight γ := by
  simp only [statmanSubst]
  split_ifs with h
  · exact propWeight_le_of_mem_propSubformulas h
  · have := propWeight_pos γ
    simp; omega

theorem propWeight_subst_le {Atom₁ Atom₂ : Type*} (f : Atom₁ → Proposition Atom₂)
    {M : ℕ} (hM : 1 ≤ M) (hf : ∀ a : Atom₁, propWeight (f a) ≤ M) :
    ∀ φ : Proposition Atom₁, propWeight (φ.subst f) ≤ propWeight φ * M
  | .atom a => by simpa only [Proposition.subst, propWeight_atom, one_mul] using hf a
  | .falsum => by simp [Proposition.subst]; omega
  | .and A B => by
    have hA := propWeight_subst_le f hM hf A
    have hB := propWeight_subst_le f hM hf B
    change propWeight (.and (A.subst f) (B.subst f)) ≤ _
    simp; nlinarith
  | .or A B => by
    have hA := propWeight_subst_le f hM hf A
    have hB := propWeight_subst_le f hM hf B
    change propWeight (.or (A.subst f) (B.subst f)) ≤ _
    simp; nlinarith
  | .imp A B => by
    have hA := propWeight_subst_le f hM hf A
    have hB := propWeight_subst_le f hM hf B
    change propWeight (.imp (A.subst f) (B.subst f)) ≤ _
    simp; nlinarith

theorem subst_propImps {Atom₁ Atom₂ : Type*} (f : Atom₁ → Proposition Atom₂)
    (l : List (Proposition Atom₁)) (B : Proposition Atom₁) :
    (propImps l B).subst f = propImps (l.map (Proposition.subst f)) (B.subst f) := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    change Proposition.imp (A.subst f) ((propImps l B).subst f) = _
    simp only [List.map_cons, propImps, ih]

private theorem derivable_statman_axiom {Atom : Type*} [DecidableEq Atom]
    (γ : Proposition Atom) {ax : ImpFormula (Proposition Atom)}
    (hax : ax ∈ statmanAxioms γ) :
    IFregeDerivable 5 (13 * propWeight γ + 13) []
      (ax.toProp.subst (statmanSubst γ)) := by
  have hwγ : 1 ≤ propWeight γ := propWeight_pos γ
  rcases List.mem_flatMap.mp hax with ⟨δ, hδ, hloc⟩
  cases δ with
  | atom _ => cases hloc
  | falsum => cases hloc
  | and A B =>
    have hA : A ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hδ
    have hB : B ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hδ
    have hAw := propWeight_le_of_mem_propSubformulas hA
    have hBw := propWeight_le_of_mem_propSubformulas hB
    simp only [statmanLocalAxioms_and, List.mem_cons, List.not_mem_nil, or_false] at hloc
    rcases hloc with rfl | rfl | rfl
    · change IFregeDerivable 5 _ [] (.imp (statmanSubst γ (.and A B)) (statmanSubst γ A))
      simp only [statmanSubst, hδ, hA, ↓reduceIte]
      exact derivable_mono (by omega) le_rfl (fun _ h => h)
        (derivable_ax (.andE₁ A B) (by simp; omega))
    · change IFregeDerivable 5 _ [] (.imp (statmanSubst γ (.and A B)) (statmanSubst γ B))
      simp only [statmanSubst, hδ, hB, ↓reduceIte]
      exact derivable_mono (by omega) le_rfl (fun _ h => h)
        (derivable_ax (.andE₂ A B) (by simp; omega))
    · change IFregeDerivable 5 _ []
        (.imp (statmanSubst γ A) (.imp (statmanSubst γ B) (statmanSubst γ (.and A B))))
      simp only [statmanSubst, hA, hB, hδ, ↓reduceIte]
      exact derivable_mono (by omega) le_rfl (fun _ h => h)
        (derivable_ax (.andI A B) (by simp; omega))
  | or A B =>
    have hA : A ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hδ
    have hB : B ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hδ
    have hAw := propWeight_le_of_mem_propSubformulas hA
    have hBw := propWeight_le_of_mem_propSubformulas hB
    simp only [statmanLocalAxioms_or, List.mem_cons, List.mem_map] at hloc
    rcases hloc with rfl | rfl | ⟨C, hC, rfl⟩
    · change IFregeDerivable 5 _ [] (.imp (statmanSubst γ A) (statmanSubst γ (.or A B)))
      simp only [statmanSubst, hA, hδ, ↓reduceIte]
      exact derivable_mono (by omega) le_rfl (fun _ h => h)
        (derivable_ax (.orI₁ A B) (by simp; omega))
    · change IFregeDerivable 5 _ [] (.imp (statmanSubst γ B) (statmanSubst γ (.or A B)))
      simp only [statmanSubst, hB, hδ, ↓reduceIte]
      exact derivable_mono (by omega) le_rfl (fun _ h => h)
        (derivable_ax (.orI₂ A B) (by simp; omega))
    · have hCw := propWeight_le_of_mem_propSubformulas hC
      change IFregeDerivable 5 _ []
        (.imp (.imp (statmanSubst γ A) (statmanSubst γ C))
          (.imp (.imp (statmanSubst γ B) (statmanSubst γ C))
            (.imp (statmanSubst γ (.or A B)) (statmanSubst γ C))))
      simp only [statmanSubst, hA, hB, hC, hδ, ↓reduceIte]
      exact derivable_mono (by omega) le_rfl (fun _ h => h)
        (derivable_ax (.orE A B C) (by simp; omega))
  | imp A B =>
    have hA : A ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hδ
    have hB : B ∈ propSubformulas γ :=
      propSubformulas_trans (by simp [self_mem_propSubformulas]) hδ
    have hδw := propWeight_le_of_mem_propSubformulas hδ
    simp only [statmanLocalAxioms_imp, List.mem_cons, List.not_mem_nil, or_false] at hloc
    rcases hloc with rfl | rfl
    · change IFregeDerivable 5 _ []
        (.imp (statmanSubst γ (.imp A B)) (.imp (statmanSubst γ A) (statmanSubst γ B)))
      simp only [statmanSubst, hδ, hA, hB, ↓reduceIte]
      exact derivable_id (M := propWeight γ) (.imp A B) hδw
    · change IFregeDerivable 5 _ []
        (.imp (.imp (statmanSubst γ A) (statmanSubst γ B)) (statmanSubst γ (.imp A B)))
      simp only [statmanSubst, hA, hB, hδ, ↓reduceIte]
      exact derivable_id (M := propWeight γ) (.imp A B) hδw

private theorem detach_propImps {Atom : Type*} {k₀ w : ℕ}
    (axs : List (Proposition Atom)) (B : Proposition Atom)
    (haxs : ∀ A ∈ axs, IFregeDerivable k₀ w [] A)
    (hw : ∀ sub : List (Proposition Atom), sub.Sublist axs → propWeight (propImps sub B) ≤ w) :
    IFregeDerivable ((k₀ + 1) * axs.length) w [propImps axs B] B := by
  induction axs with
  | nil =>
    simp only [propImps, List.length_nil, mul_zero]
    exact derivable_hyp List.mem_cons_self
  | cons A rest ih =>
    have hA : IFregeDerivable k₀ w [propImps (A :: rest) B] A :=
      derivable_mono le_rfl le_rfl (fun _ h => by cases h) (haxs A List.mem_cons_self)
    have hrest_wt : propWeight (propImps rest B) ≤ w :=
      hw rest (.cons A (List.Sublist.refl rest))
    have hstep1 : IFregeDerivable (k₀ + 1) w [propImps (A :: rest) B] (propImps rest B) :=
      derivable_mono (by omega) le_rfl (fun _ h => h)
        (derivable_mp (derivable_hyp (φ := propImps (A :: rest) B) List.mem_cons_self) hA hrest_wt)
    have hstep2 : IFregeDerivable ((k₀ + 1) * rest.length) w
        [propImps rest B, propImps (A :: rest) B] B :=
      derivable_mono le_rfl le_rfl
        (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact List.mem_cons_self)
        (ih (fun X hX => haxs X (List.mem_cons_of_mem _ hX))
            (fun sub hsub => hw sub (.cons A hsub)))
    have hfin := derivable_cut hstep1 hstep2
    simpa only [List.length_cons,
      show (k₀ + 1) + (k₀ + 1) * rest.length = (k₀ + 1) * (rest.length + 1) by ring] using hfin

/-- **Statman Back-Translation**: any DAG-like `NM_→` proof `G` of `statmanStar γ` induces a
subformula-closed formula pool `F : List (Proposition Atom)` of polynomial size
(`F.length ≤ 300000 * (G.weight + propWeight γ + 5) ^ 6`) such that `IFregePool F γ`. -/
theorem statman_back_translate {Atom : Type*}
    (γ : Proposition Atom) (G : NMDag (Proposition Atom))
    (hG : G.IsProof) (hconc : G.conclusion = statmanStar γ) :
    ∃ F : List (Proposition Atom),
      (∀ ψ ∈ F, ∀ δ ∈ propSubformulas ψ, δ ∈ F) ∧
      IFregePool F γ ∧
      F.length ≤ 300000 * (G.weight + propWeight γ + 5) ^ 6 := by
  classical
  rcases nmdag_to_ifregeProof G hG with ⟨L₀, hPL₀, hmem₀, hlen₀, hwt₀⟩
  rw [hconc] at hmem₀
  let f := statmanSubst γ
  let L₁ := L₀.map (Proposition.subst f)
  have hPL₁ : IFregeProof L₁ := hPL₀.subst f
  have hwγ : 1 ≤ propWeight γ := propWeight_pos γ
  let M := G.weight + propWeight γ + 5
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hM_sq : M ^ 2 = M * M := by ring
  have hM_cu : M ^ 3 = M ^ 2 * M := by ring
  have hGW_M : G.weight + 5 ≤ M := by dsimp only [M]; omega
  have hγ_M : propWeight γ + 3 ≤ M := by dsimp only [M]; omega
  let maxW := 700 * M ^ 3
  have hwt₁ : ∀ θ ∈ L₁, propWeight θ ≤ maxW := by
    intro θ hθ
    rcases List.mem_map.mp hθ with ⟨ψ, hψ, rfl⟩
    have h1 := propWeight_subst_le f hwγ (propWeight_statmanSubst_le γ) ψ
    have h2 := hwt₀ ψ hψ
    have hq : (G.weight + 5) * (G.weight + 1) ≤ M ^ 2 := by
      rw [hM_sq]; nlinarith
    calc
      propWeight (ψ.subst f) ≤ propWeight ψ * propWeight γ := h1
      _ ≤ (600 * (G.weight + 5) * (G.weight + 1)) * propWeight γ :=
        Nat.mul_le_mul_right _ h2
      _ = 600 * ((G.weight + 5) * (G.weight + 1) * propWeight γ) := by ring
      _ ≤ 600 * (M ^ 2 * M) :=
        Nat.mul_le_mul_left 600 (Nat.mul_le_mul hq (by omega))
      _ ≤ maxW := by dsimp only [maxW]; rw [hM_cu]; omega
  let axs := ((statmanAxioms γ).map ImpFormula.toProp).map (Proposition.subst f)
  have hstar_mem : propImps axs γ ∈ L₁ := by
    have hmem₁ : ((statmanStar γ).toProp).subst f ∈ L₁ :=
      List.mem_map_of_mem (f := Proposition.subst f) hmem₀
    have heq : ((statmanStar γ).toProp).subst f = propImps axs γ := by
      rw [statmanStar_eq, toProp_imps, subst_propImps]
      change propImps axs (statmanSubst γ γ) = propImps axs γ
      simp only [statmanSubst, self_mem_propSubformulas, ↓reduceIte]
    rwa [heq] at hmem₁
  have haxs_len : axs.length ≤ propWeight γ * (propWeight γ + 3) := by
    simp only [axs, List.length_map]
    exact statmanAxioms_length_le γ
  have haxs_M2 : axs.length ≤ M ^ 2 := by
    rw [hM_sq]; nlinarith
  have haxs_wt : ∀ A ∈ axs, propWeight A ≤ 11 * propWeight γ := by
    intro A hA
    rcases List.mem_map.mp hA with ⟨B, hB, rfl⟩
    rcases List.mem_map.mp hB with ⟨ax, hax, rfl⟩
    rcases List.mem_flatMap.mp hax with ⟨δ, _, hloc⟩
    have h1 := propWeight_subst_le f hwγ (propWeight_statmanSubst_le γ) ax.toProp
    have h2 : propWeight ax.toProp ≤ 11 := by
      rw [propWeight_toProp]; exact statmanLocalAxioms_weight_le _ δ hloc
    nlinarith
  have hdetach : IFregeDerivable (6 * axs.length) maxW [propImps axs γ] γ := by
    refine detach_propImps axs γ ?_ ?_
    · intro A hA
      rcases List.mem_map.mp hA with ⟨B, hB, rfl⟩
      rcases List.mem_map.mp hB with ⟨ax, hax, rfl⟩
      have hbound : 13 * propWeight γ + 13 ≤ maxW := by
        have hM_le_cu : M ≤ M ^ 3 := Nat.le_self_pow (by omega) M
        dsimp only [maxW]; omega
      exact derivable_mono le_rfl hbound (fun _ h => h)
        (derivable_statman_axiom γ hax)
    · intro sub hsub
      have hsub_len : sub.length ≤ axs.length := hsub.length_le
      have h1 := propWeight_propImps_le (M := 11 * propWeight γ) sub γ
        (fun X hX => haxs_wt X (hsub.subset hX)) (by omega)
      have h2 : sub.length + 1 ≤ 2 * M ^ 2 := by nlinarith
      have h3 : 11 * propWeight γ + 1 ≤ 12 * M := by omega
      calc
        propWeight (propImps sub γ) ≤ (sub.length + 1) * (11 * propWeight γ + 1) := h1
        _ ≤ (2 * M ^ 2) * (12 * M) := Nat.mul_le_mul h2 h3
        _ = 24 * (M ^ 2 * M) := by ring
        _ ≤ maxW := by dsimp only [maxW]; rw [hM_cu]; omega
  rcases hdetach L₁ hPL₁ (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hstar_mem)
    with ⟨L₂, hPL₂, hγ_mem, hlen₂, hwt₂⟩
  let L := L₂ ++ L₁
  let F := L.flatMap propSubformulas
  refine ⟨F, ?_, ifregePool_of_ifregeProof hPL₂ γ hγ_mem, ?_⟩
  · intro ψ hψ δ hδ
    rcases List.mem_flatMap.mp hψ with ⟨θ, hθ, hψθ⟩
    exact List.mem_flatMap.mpr ⟨θ, hθ, propSubformulas_trans hδ hψθ⟩
  · have hL_wt : ∀ θ ∈ L, (propSubformulas θ).length ≤ maxW := by
      intro θ hθ
      refine (propSubformulas_length_le_weight θ).trans ?_
      rcases List.mem_append.mp hθ with hθ₂ | hθ₁
      · exact hwt₂ θ hθ₂
      · exact hwt₁ θ hθ₁
    have hL_len : L.length ≤ 46 * M ^ 3 := by
      simp only [L, L₁, List.length_append, List.length_map]
      have hcu1 : (G.weight + 1) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hsq_cu : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by omega)
      omega
    calc
      F.length ≤ L.length * maxW := list_length_flatMap_le _ _ maxW hL_wt
      _ ≤ (46 * M ^ 3) * (700 * M ^ 3) :=
        Nat.mul_le_mul hL_len le_rfl
      _ = 32200 * M ^ 6 := by ring
      _ ≤ 300000 * M ^ 6 := Nat.mul_le_mul_right _ (by omega)

end Papers.arxiv_2011_09262
