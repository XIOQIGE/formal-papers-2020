module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Prelims

/-!
# MLL- Structural Theory and Deep-Inference Equivalence

Formalizes the structural properties of unit-free multiplicative linear logic with mix (`MLL-`)
and its equivalence with the deep-inference system `{ai↓, sw}` on cograph representations
(the core of Corollary `cor:MLL`), using only standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### 1. `MLL-` Structural Properties -/

/-- Number of occurrences of an atom `a` inside a unit-free `MLL-` formula. -/
@[expose] public def MLLFormula.atomOcc (a : Atom) : MLLFormula → ℕ
  | .atom b => if b = a then 1 else 0
  | .par φ ψ => φ.atomOcc a + ψ.atomOcc a
  | .tens φ ψ => φ.atomOcc a + ψ.atomOcc a

public theorem MLLFormula.atomOcc_def (a : Atom) :
    MLLFormula.atomOcc a = fun
      | .atom b => if b = a then 1 else 0
      | .par φ ψ => φ.atomOcc a + ψ.atomOcc a
      | .tens φ ψ => φ.atomOcc a + ψ.atomOcc a := by
  funext x; cases x <;> rfl

@[simp] public theorem MLLFormula.atomOcc_atom (a b : Atom) :
    MLLFormula.atomOcc a (.atom b) = if b = a then 1 else 0 := rfl

@[simp] public theorem MLLFormula.atomOcc_par (a : Atom) (φ ψ : MLLFormula) :
    MLLFormula.atomOcc a (.par φ ψ) = φ.atomOcc a + ψ.atomOcc a := rfl

@[simp] public theorem MLLFormula.atomOcc_tens (a : Atom) (φ ψ : MLLFormula) :
    MLLFormula.atomOcc a (.tens φ ψ) = φ.atomOcc a + ψ.atomOcc a := rfl

/-- Total number of occurrences of an atom `a` across all formulas in an `MLL-` sequent `Γ`. -/
@[expose] public def MLLSequent.atomOcc (a : Atom) (Γ : MLLSequent) : ℕ :=
  (Γ.map (MLLFormula.atomOcc a)).sum

public theorem MLLSequent.atomOcc_def (a : Atom) (Γ : MLLSequent) :
    MLLSequent.atomOcc a Γ = (Γ.map (MLLFormula.atomOcc a)).sum := rfl

@[simp] public theorem MLLSequent.atomOcc_zero (a : Atom) : MLLSequent.atomOcc a 0 = 0 := rfl

@[simp] public theorem MLLSequent.atomOcc_cons (a : Atom) (φ : MLLFormula) (Γ : MLLSequent) :
    MLLSequent.atomOcc a (φ ::ₘ Γ) = φ.atomOcc a + MLLSequent.atomOcc a Γ := by
  simp [MLLSequent.atomOcc_def]

@[simp] public theorem MLLSequent.atomOcc_add (a : Atom) (Γ Δ : MLLSequent) :
    MLLSequent.atomOcc a (Γ + Δ) = MLLSequent.atomOcc a Γ + MLLSequent.atomOcc a Δ := by
  simp [MLLSequent.atomOcc_def]

@[simp] public theorem MLLSequent.atomOcc_singleton (a : Atom) (φ : MLLFormula) :
    MLLSequent.atomOcc a {φ} = φ.atomOcc a := by
  simp [MLLSequent.atomOcc_def]

/-- Every `MLL-`-provable sequent is nonempty. -/
public theorem MLLProves.nonempty {Γ : MLLSequent} (h : MLLProves Γ) : Γ ≠ 0 := by
  induction h with
  | ax _ => simp
  | tens _ _ _ _ => exact Multiset.cons_ne_zero
  | par _ _ => exact Multiset.cons_ne_zero
  | mix _ _ ih₁ _ => exact fun h0 ↦ ih₁ (add_eq_zero.mp h0).1

/-- Atom duality balance in `MLL-`: every provable sequent contains equally many occurrences of
`a` and `ā`. -/
public theorem MLLProves.atomOcc_dual_eq {Γ : MLLSequent} (h : MLLProves Γ) (a : Atom) :
    MLLSequent.atomOcc a Γ = MLLSequent.atomOcc (atomDual a) Γ := by
  induction h with
  | ax b =>
    have h1 : (b = atomDual a) ↔ (atomDual b = a) :=
      ⟨fun h ↦ by rw [h, atomDual_dual], fun h ↦ by rw [← h, atomDual_dual]⟩
    have h2 : (atomDual b = atomDual a) ↔ (b = a) :=
      ⟨fun h ↦ by simpa using congrArg atomDual h, fun h ↦ by rw [h]⟩
    change MLLSequent.atomOcc a (.atom b ::ₘ .atom (atomDual b) ::ₘ 0) =
      MLLSequent.atomOcc (atomDual a) (.atom b ::ₘ .atom (atomDual b) ::ₘ 0)
    rw [MLLSequent.atomOcc_cons, MLLSequent.atomOcc_cons, MLLSequent.atomOcc_zero,
      MLLSequent.atomOcc_cons, MLLSequent.atomOcc_cons, MLLSequent.atomOcc_zero]
    simp only [MLLFormula.atomOcc_atom, add_zero]
    by_cases hba : b = a <;> by_cases hdba : atomDual b = a <;> simp_all [add_comm]
  | tens _ _ ih₁ ih₂ =>
    simp only [MLLSequent.atomOcc_cons, MLLSequent.atomOcc_add, MLLFormula.atomOcc_tens] at *
    omega
  | par _ ih =>
    simp only [MLLSequent.atomOcc_cons, MLLFormula.atomOcc_par] at *
    omega
  | mix _ _ ih₁ ih₂ =>
    simp only [MLLSequent.atomOcc_add] at *
    omega

private lemma multiset_cons_eq_cons_of_ne {α : Type*} {a b : α} {s t : Multiset α}
    (hne : a ≠ b) (h : a ::ₘ s = b ::ₘ t) :
    ∃ u : Multiset α, s = b ::ₘ u ∧ t = a ::ₘ u := by
  have hbs : b ∈ s :=
    (Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self b t)).resolve_left hne.symm
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hbs
  rw [Multiset.cons_swap] at h
  exact ⟨u, rfl, (Multiset.cons_inj_right b).mp h.symm⟩

private lemma multiset_add_eq_cons {α : Type*} {a : α} {s₁ s₂ t : Multiset α}
    (h : s₁ + s₂ = a ::ₘ t) :
    (∃ u : Multiset α, s₁ = a ::ₘ u ∧ u + s₂ = t) ∨
    (∃ u : Multiset α, s₂ = a ::ₘ u ∧ s₁ + u = t) := by
  rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self a t) with h1 | h2
  · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem h1
    rw [Multiset.cons_add] at h
    exact Or.inl ⟨u, rfl, (Multiset.cons_inj_right a).mp h⟩
  · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem h2
    rw [Multiset.add_cons] at h
    exact Or.inr ⟨u, rfl, (Multiset.cons_inj_right a).mp h⟩

private theorem mllProves_par_inv_aux {S : MLLSequent} (h : MLLProves S) :
    ∀ {Γ : MLLSequent} {φ ψ : MLLFormula},
      S = .par φ ψ ::ₘ Γ → MLLProves (φ ::ₘ ψ ::ₘ Γ) := by
  induction h with
  | ax a =>
    intro Γ φ ψ heq
    have hm : MLLFormula.par φ ψ ∈ ({.atom a, .atom (atomDual a)} : MLLSequent) :=
      heq ▸ Multiset.mem_cons_self _ _
    simp at hm
  | @tens Δ₁ Δ₂ α β h₁ h₂ ih₁ ih₂ =>
    intro Γ φ ψ heq
    obtain ⟨u, hu, hΓ⟩ := multiset_cons_eq_cons_of_ne (by simp) heq
    rcases multiset_add_eq_cons hu with ⟨u₁, rfl, rfl⟩ | ⟨u₂, rfl, rfl⟩
    · have h₁' : MLLProves (α ::ₘ φ ::ₘ ψ ::ₘ u₁) := by
        have hstep : MLLProves (φ ::ₘ ψ ::ₘ α ::ₘ u₁) :=
          ih₁ (Γ := α ::ₘ u₁) (φ := φ) (ψ := ψ) (Multiset.cons_swap _ _ _)
        simpa [Multiset.cons_swap] using hstep
      simpa [hΓ, Multiset.cons_add, Multiset.cons_swap] using MLLProves.tens h₁' h₂
    · have h₂' : MLLProves (β ::ₘ φ ::ₘ ψ ::ₘ u₂) := by
        have hstep : MLLProves (φ ::ₘ ψ ::ₘ β ::ₘ u₂) :=
          ih₂ (Γ := β ::ₘ u₂) (φ := φ) (ψ := ψ) (Multiset.cons_swap _ _ _)
        simpa [Multiset.cons_swap] using hstep
      simpa [hΓ, Multiset.add_cons, Multiset.cons_swap] using MLLProves.tens h₁ h₂'
  | @par Δ α β h' ih =>
    intro Γ φ ψ heq
    by_cases hfg : MLLFormula.par α β = MLLFormula.par φ ψ
    · rcases MLLFormula.par.inj hfg with ⟨rfl, rfl⟩
      exact ((Multiset.cons_inj_right _).mp heq) ▸ h'
    · obtain ⟨u, rfl, hΓ⟩ := multiset_cons_eq_cons_of_ne hfg heq
      have h1 : MLLProves (α ::ₘ β ::ₘ φ ::ₘ ψ ::ₘ u) := by
        have hstep : MLLProves (φ ::ₘ ψ ::ₘ α ::ₘ β ::ₘ u) :=
          ih (Γ := α ::ₘ β ::ₘ u) (φ := φ) (ψ := ψ)
            (by rw [Multiset.cons_swap β, Multiset.cons_swap α])
        simpa [Multiset.cons_swap] using hstep
      simpa [hΓ, Multiset.cons_swap] using MLLProves.par h1
  | @mix Δ₁ Δ₂ h₁ h₂ ih₁ ih₂ =>
    intro Γ φ ψ heq
    rcases multiset_add_eq_cons heq with ⟨u₁, rfl, rfl⟩ | ⟨u₂, rfl, rfl⟩
    · simpa [Multiset.cons_add] using MLLProves.mix (ih₁ rfl) h₂
    · simpa [Multiset.add_cons] using MLLProves.mix h₁ (ih₂ rfl)

/-- Invertibility of the `⅋` rule in `MLL-`. -/
public theorem mllProves_par_inv {Γ : MLLSequent} {φ ψ : MLLFormula} :
    MLLProves (.par φ ψ ::ₘ Γ) ↔ MLLProves (φ ::ₘ ψ ::ₘ Γ) :=
  ⟨fun h ↦ mllProves_par_inv_aux h rfl, MLLProves.par⟩

/-! ### 2. Deep-Inference Equivalence for `MLL-` (`cor:MLL` Core) -/

private def mllListToGraph : List MLLFormula → Graph
  | [] => unitGraph
  | φ :: Γ => parGraph φ.toGraph (mllListToGraph Γ)

private theorem mllListToGraph_append_equiv (L₁ L₂ : List MLLFormula) :
    GraphEquiv (mllListToGraph (L₁ ++ L₂)) (parGraph (mllListToGraph L₁) (mllListToGraph L₂)) := by
  induction L₁ with
  | nil => exact ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar _).symm⟩
  | cons φ L₁ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl φ.toGraph) e).trans
      SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm⟩

private theorem mllListToGraph_perm_equiv {L₁ L₂ : List MLLFormula} (h : L₁.Perm L₂) :
    GraphEquiv (mllListToGraph L₁) (mllListToGraph L₂) := by
  induction h with
  | nil => exact def_equiv_refl _
  | cons φ _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl φ.toGraph) e⟩
  | swap _ _ _ =>
    exact ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm.trans
      ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
        SimpleGraph.FinVertexLabeledGraph.Iso.parComm
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)).trans
        SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc)⟩
  | trans _ _ ih₁ ih₂ => exact def_equiv_trans ih₁ ih₂

private theorem openProves_of_equiv {S : System} {G H : Graph}
    (hGH : GraphEquiv G H) (hG : Proves S G) : Proves S H := by
  obtain ⟨e⟩ := hGH
  exact LinearLogic.OpenProves.of_iso e hG

private theorem mllProves_to_aidr_swir_aux {Γ : MLLSequent} (h : MLLProves Γ) :
    ∀ L : List MLLFormula, (L : Multiset MLLFormula) = Γ →
      Proves {aidr, swir} (mllListToGraph L) := by
  induction h with
  | ax a =>
    intro L hL
    have hperm : L.Perm [.atom a, .atom (atomDual a)] :=
      Multiset.coe_eq_coe.mp (by rw [hL]; rfl)
    have hstep : Proves {aidr, swir} (parGraph (atomGraph (atomDual a)) (atomGraph a)) :=
      LinearLogic.OpenDerives.of_step (r := aidr) (by simp) ⟨a, rfl, rfl⟩
    have heq1 : GraphEquiv (parGraph (atomGraph (atomDual a)) (atomGraph a))
        (mllListToGraph [.atom a, .atom (atomDual a)]) :=
      ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parComm.trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
          (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _).symm)⟩
    exact openProves_of_equiv
      (def_equiv_trans heq1 (mllListToGraph_perm_equiv hperm.symm)) hstep
  | @tens Δ₁ Δ₂ φ ψ _ _ ih₁ ih₂ =>
    intro L hL
    obtain ⟨L₁, rfl⟩ := Quotient.exists_rep Δ₁
    obtain ⟨L₂, rfl⟩ := Quotient.exists_rep Δ₂
    have hperm : L.Perm (.tens φ ψ :: (L₁ ++ L₂)) :=
      Multiset.coe_eq_coe.mp (by simpa using hL)
    set G₁ := mllListToGraph L₁
    set G₂ := mllListToGraph L₂
    have hd0 : Proves {aidr, swir}
        (tensGraph (parGraph φ.toGraph G₁) (parGraph ψ.toGraph G₂)) :=
      (LinearLogic.OpenDerives.of_iso
          (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty unitGraph).symm).trans
        (LinearLogic.OpenDerives.tens (ih₁ (φ :: L₁) rfl) (ih₂ (ψ :: L₂) rfl))
    have hd1 : Proves {aidr, swir} (parGraph G₁ (tensGraph φ.toGraph (parGraph ψ.toGraph G₂))) :=
      (openProves_of_equiv
        ⟨SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
          SimpleGraph.FinVertexLabeledGraph.Iso.parComm
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)⟩ hd0).trans
        (LinearLogic.OpenDerives.of_step (r := swir) (by simp)
          ⟨G₁, φ.toGraph, parGraph ψ.toGraph G₂, rfl, rfl⟩)
    have hright : Derives {aidr, swir}
        (tensGraph φ.toGraph (parGraph ψ.toGraph G₂))
        (parGraph G₂ (tensGraph φ.toGraph ψ.toGraph)) :=
      ((LinearLogic.OpenDerives.of_iso
          (SimpleGraph.FinVertexLabeledGraph.Iso.tensComm.trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
              SimpleGraph.FinVertexLabeledGraph.Iso.parComm
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)))).trans
        (LinearLogic.OpenDerives.of_step (r := swir) (by simp)
          ⟨G₂, ψ.toGraph, φ.toGraph, rfl, rfl⟩)).trans
        (LinearLogic.OpenDerives.of_iso
          (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
            SimpleGraph.FinVertexLabeledGraph.Iso.tensComm))
    have hd2 := hd1.trans (LinearLogic.OpenDerives.par (LinearLogic.OpenDerives.refl _ G₁) hright)
    obtain ⟨eapp⟩ := mllListToGraph_append_equiv L₁ L₂
    have heq : GraphEquiv
        (parGraph G₁ (parGraph G₂ (tensGraph φ.toGraph ψ.toGraph)))
        (mllListToGraph (.tens φ ψ :: (L₁ ++ L₂))) :=
      ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm.trans
        SimpleGraph.FinVertexLabeledGraph.Iso.parComm).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) eapp.symm)⟩
    exact openProves_of_equiv
      (def_equiv_trans heq (mllListToGraph_perm_equiv hperm.symm)) hd2
  | @par Δ φ ψ _ ih =>
    intro L hL
    obtain ⟨L', rfl⟩ := Quotient.exists_rep Δ
    have hperm : L.Perm (.par φ ψ :: L') := Multiset.coe_eq_coe.mp (by simpa using hL)
    exact openProves_of_equiv
      (def_equiv_trans ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm⟩
        (mllListToGraph_perm_equiv hperm.symm))
      (ih (φ :: ψ :: L') rfl)
  | @mix Δ₁ Δ₂ _ _ ih₁ ih₂ =>
    intro L hL
    obtain ⟨L₁, rfl⟩ := Quotient.exists_rep Δ₁
    obtain ⟨L₂, rfl⟩ := Quotient.exists_rep Δ₂
    have hperm : L.Perm (L₁ ++ L₂) := Multiset.coe_eq_coe.mp (by simpa using hL)
    have hp : Proves {aidr, swir} (parGraph (mllListToGraph L₁) (mllListToGraph L₂)) :=
      (LinearLogic.OpenDerives.of_iso
          (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty unitGraph).symm).trans
        (LinearLogic.OpenDerives.par (ih₁ L₁ rfl) (ih₂ L₂ rfl))
    exact openProves_of_equiv
      (def_equiv_trans (def_equiv_symm (mllListToGraph_append_equiv L₁ L₂))
        (mllListToGraph_perm_equiv hperm.symm)) hp

/-! #### Converse direction: deep-inference soundness via `Option MLLFormula` -/

private def optPar : Option MLLFormula → Option MLLFormula → Option MLLFormula
  | none, y => y
  | x, none => x
  | some φ, some ψ => some (.par φ ψ)

private def optTens : Option MLLFormula → Option MLLFormula → Option MLLFormula
  | none, y => y
  | x, none => x
  | some φ, some ψ => some (.tens φ ψ)

private def toMLLOpt : Formula → Option MLLFormula
  | .unit => none
  | .atom a => some (.atom a)
  | .par φ ψ => optPar (toMLLOpt φ) (toMLLOpt ψ)
  | .tens φ ψ => optTens (toMLLOpt φ) (toMLLOpt ψ)

private theorem mllFormula_toFormula_toMLLOpt (φ : MLLFormula) :
    toMLLOpt φ.toFormula = some φ := by
  induction φ with
  | atom _ => rfl
  | par _ _ ih₁ ih₂ => simp [toMLLOpt, optPar, ih₁, ih₂]
  | tens _ _ ih₁ ih₂ => simp [toMLLOpt, optTens, ih₁, ih₂]

private def OptMLLImplies : Option MLLFormula → Option MLLFormula → Prop
  | none, none => True
  | none, some ψ => MLLProves {ψ}
  | some _, none => False
  | some φ, some ψ => ∀ Γ : MLLSequent, MLLProves (φ ::ₘ Γ) → MLLProves (ψ ::ₘ Γ)

private theorem optMLLImplies_refl (x : Option MLLFormula) : OptMLLImplies x x := by
  cases x with
  | none => trivial
  | some _ => exact fun _ h ↦ h

private theorem optMLLImplies_trans {x y z : Option MLLFormula}
    (h₁ : OptMLLImplies x y) (h₂ : OptMLLImplies y z) : OptMLLImplies x z := by
  cases x <;> cases y <;> cases z
  · trivial
  · exact h₂
  · exact False.elim h₂
  · exact h₂ 0 h₁
  · exact False.elim h₁
  · exact False.elim h₁
  · exact False.elim h₂
  · exact fun Γ h ↦ h₂ Γ (h₁ Γ h)

private theorem mllProves_elim_tens {α β : MLLFormula} {P : MLLSequent → Prop}
    (hpar : ∀ {u v Δ}, P (u ::ₘ v ::ₘ Δ) → P (.par u v ::ₘ Δ))
    (hmixL : ∀ {Δ₁ Δ₂}, P Δ₁ → MLLProves Δ₂ → P (Δ₁ + Δ₂))
    (hmixR : ∀ {Δ₁ Δ₂}, MLLProves Δ₁ → P Δ₂ → P (Δ₁ + Δ₂))
    (htensL : ∀ {u v Δ₁ Δ₂}, P (u ::ₘ Δ₁) → MLLProves (v ::ₘ Δ₂) → P (.tens u v ::ₘ (Δ₁ + Δ₂)))
    (htensR : ∀ {u v Δ₁ Δ₂}, MLLProves (u ::ₘ Δ₁) → P (v ::ₘ Δ₂) → P (.tens u v ::ₘ (Δ₁ + Δ₂)))
    (hmain : ∀ {Δ₁ Δ₂}, MLLProves (α ::ₘ Δ₁) → MLLProves (β ::ₘ Δ₂) → P (Δ₁ + Δ₂))
    {S : MLLSequent} (h : MLLProves S) :
    ∀ {Γ : MLLSequent}, S = .tens α β ::ₘ Γ → P Γ := by
  induction h with
  | ax a =>
    intro Γ heq
    have hm : MLLFormula.tens α β ∈ ({.atom a, .atom (atomDual a)} : MLLSequent) :=
      heq ▸ Multiset.mem_cons_self _ _
    simp at hm
  | @tens Δ₁ Δ₂ u v h₁ h₂ ih₁ ih₂ =>
    intro Γ heq
    by_cases huv : MLLFormula.tens u v = MLLFormula.tens α β
    · rcases MLLFormula.tens.inj huv with ⟨rfl, rfl⟩
      exact ((Multiset.cons_inj_right _).mp heq) ▸ hmain h₁ h₂
    · obtain ⟨w, hw, hΓ⟩ := multiset_cons_eq_cons_of_ne huv heq
      rcases multiset_add_eq_cons hw with ⟨w₁, rfl, rfl⟩ | ⟨w₂, rfl, rfl⟩
      · exact hΓ ▸ htensL (ih₁ (by rw [Multiset.cons_swap])) h₂
      · exact hΓ ▸ htensR h₁ (ih₂ (by rw [Multiset.cons_swap]))
  | @par Δ u v _ ih =>
    intro Γ heq
    obtain ⟨w, rfl, hΓ⟩ := multiset_cons_eq_cons_of_ne (by simp) heq
    exact hΓ ▸ hpar (ih (by rw [Multiset.cons_swap v, Multiset.cons_swap u]))
  | @mix Δ₁ Δ₂ h₁ h₂ ih₁ ih₂ =>
    intro Γ heq
    rcases multiset_add_eq_cons heq with ⟨w₁, rfl, rfl⟩ | ⟨w₂, rfl, rfl⟩
    · exact hmixL (ih₁ rfl) h₂
    · exact hmixR h₁ (ih₂ rfl)

private theorem mllProves_replace_tens {α β ψ : MLLFormula}
    (hmain : ∀ {Δ₁ Δ₂}, MLLProves (α ::ₘ Δ₁) → MLLProves (β ::ₘ Δ₂) →
      MLLProves (ψ ::ₘ (Δ₁ + Δ₂)))
    {Γ : MLLSequent} (h : MLLProves (.tens α β ::ₘ Γ)) : MLLProves (ψ ::ₘ Γ) :=
  mllProves_elim_tens (P := fun Δ ↦ MLLProves (ψ ::ₘ Δ))
    (fun {u v Δ} h' ↦ by
      have h1 : MLLProves (u ::ₘ v ::ₘ ψ ::ₘ Δ) := by simpa [Multiset.cons_swap] using h'
      simpa [Multiset.cons_swap] using MLLProves.par h1)
    (fun h₁ h₂ ↦ by simpa [Multiset.cons_add] using MLLProves.mix h₁ h₂)
    (fun h₁ h₂ ↦ by simpa [Multiset.add_cons] using MLLProves.mix h₁ h₂)
    (fun {u v Δ₁ Δ₂} h₁ h₂ ↦ by
      have h1 : MLLProves (u ::ₘ ψ ::ₘ Δ₁) := by simpa [Multiset.cons_swap] using h₁
      simpa [Multiset.cons_add, Multiset.cons_swap] using MLLProves.tens h1 h₂)
    (fun {u v Δ₁ Δ₂} h₁ h₂ ↦ by
      have h2 : MLLProves (v ::ₘ ψ ::ₘ Δ₂) := by simpa [Multiset.cons_swap] using h₂
      simpa [Multiset.add_cons, Multiset.cons_swap] using MLLProves.tens h₁ h2)
    hmain h rfl

private theorem mllProves_tensL_mono {α β χ : MLLFormula}
    (hαβ : ∀ Δ, MLLProves (α ::ₘ Δ) → MLLProves (β ::ₘ Δ)) {Γ : MLLSequent}
    (h : MLLProves (.tens α χ ::ₘ Γ)) : MLLProves (.tens β χ ::ₘ Γ) :=
  mllProves_replace_tens (fun h₁ h₂ ↦ MLLProves.tens (hαβ _ h₁) h₂) h

private theorem mllProves_tens_comm {α β : MLLFormula} {Γ : MLLSequent}
    (h : MLLProves (.tens α β ::ₘ Γ)) : MLLProves (.tens β α ::ₘ Γ) :=
  mllProves_replace_tens (fun h₁ h₂ ↦ by rw [add_comm]; exact MLLProves.tens h₂ h₁) h

private theorem mllProves_tensR_mono {α β χ : MLLFormula}
    (hαβ : ∀ Δ, MLLProves (α ::ₘ Δ) → MLLProves (β ::ₘ Δ)) {Γ : MLLSequent}
    (h : MLLProves (.tens χ α ::ₘ Γ)) : MLLProves (.tens χ β ::ₘ Γ) :=
  mllProves_tens_comm (mllProves_tensL_mono hαβ (mllProves_tens_comm h))

private theorem mllProves_tens_assoc_lr {α β γ : MLLFormula} {Γ : MLLSequent}
    (h : MLLProves (.tens (.tens α β) γ ::ₘ Γ)) : MLLProves (.tens α (.tens β γ) ::ₘ Γ) :=
  mllProves_replace_tens (fun {Δ₁ Δ₂} h₁ h₂ ↦
    mllProves_elim_tens (P := fun Δ ↦ MLLProves (.tens α (.tens β γ) ::ₘ (Δ + Δ₂)))
      (fun {u v Δ} h' ↦ by
        have h'1 : MLLProves (u ::ₘ v ::ₘ .tens α (.tens β γ) ::ₘ (Δ + Δ₂)) := by
          simpa [Multiset.cons_swap, Multiset.cons_add] using h'
        simpa [Multiset.cons_add, Multiset.cons_swap] using MLLProves.par h'1)
      (fun ha hb ↦ by
        have hm := MLLProves.mix ha hb
        simpa [Multiset.cons_add, add_assoc, add_comm, add_left_comm] using hm)
      (fun ha hb ↦ by
        have hm := MLLProves.mix ha hb
        simpa [Multiset.add_cons, add_assoc, add_comm, add_left_comm] using hm)
      (fun {u v Δ₁' Δ₂'} ha hb ↦ by
        have ha' : MLLProves (u ::ₘ .tens α (.tens β γ) ::ₘ (Δ₁' + Δ₂)) := by
          simpa [Multiset.cons_swap, Multiset.cons_add] using ha
        have ht := MLLProves.tens ha' hb
        simpa [Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap, add_assoc,
          add_comm, add_left_comm] using ht)
      (fun {u v Δ₁' Δ₂'} ha hb ↦ by
        have hb' : MLLProves (v ::ₘ .tens α (.tens β γ) ::ₘ (Δ₂' + Δ₂)) := by
          simpa [Multiset.cons_swap, Multiset.cons_add] using hb
        have ht := MLLProves.tens ha hb'
        simpa [Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap, add_assoc,
          add_comm, add_left_comm] using ht)
      (fun ha hb ↦ by
        rw [add_assoc]; exact MLLProves.tens ha (MLLProves.tens hb h₂))
      h₁ rfl) h

private theorem mllProves_tens_assoc_rl {α β γ : MLLFormula} {Γ : MLLSequent}
    (h : MLLProves (.tens α (.tens β γ) ::ₘ Γ)) : MLLProves (.tens (.tens α β) γ ::ₘ Γ) :=
  mllProves_tensL_mono (fun _ ↦ mllProves_tens_comm)
    (mllProves_tens_comm (mllProves_tens_assoc_lr
      (mllProves_tensL_mono (fun _ ↦ mllProves_tens_comm) (mllProves_tens_comm h))))

private theorem optPar_mono {x₁ y₁ x₂ y₂ : Option MLLFormula}
    (h₁ : OptMLLImplies x₁ y₁) (h₂ : OptMLLImplies x₂ y₂) :
    OptMLLImplies (optPar x₁ x₂) (optPar y₁ y₂) := by
  match x₁, y₁, x₂, y₂ with
  | none, none, none, none => trivial
  | none, none, none, some _ => exact h₂
  | none, none, some _, some _ => exact h₂
  | none, some _, none, none => exact h₁
  | none, some _, none, some _ =>
    exact MLLProves.par (by simpa using MLLProves.mix h₁ h₂)
  | none, some _, some _, some _ =>
    exact fun Γ h ↦ MLLProves.par (by simpa [Multiset.cons_swap] using MLLProves.mix h₁ (h₂ Γ h))
  | some _, some _, none, none => exact h₁
  | some _, some _, none, some _ =>
    exact fun Γ h ↦ MLLProves.par (by simpa [Multiset.cons_swap] using MLLProves.mix h₂ (h₁ Γ h))
  | some _, some _, some _, some _ =>
    intro Γ h
    have h1 := h₁ _ (mllProves_par_inv.mp h)
    rw [Multiset.cons_swap] at h1
    have h2 := h₂ _ h1
    rw [Multiset.cons_swap] at h2
    exact MLLProves.par h2
  | some _, none, _, _ => exact False.elim h₁
  | _, _, some _, none => exact False.elim h₂

private theorem optTens_mono {x₁ y₁ x₂ y₂ : Option MLLFormula}
    (h₁ : OptMLLImplies x₁ y₁) (h₂ : OptMLLImplies x₂ y₂) :
    OptMLLImplies (optTens x₁ x₂) (optTens y₁ y₂) := by
  match x₁, y₁, x₂, y₂ with
  | none, none, none, none => trivial
  | none, none, none, some _ => exact h₂
  | none, none, some _, some _ => exact h₂
  | none, some _, none, none => exact h₁
  | none, some _, none, some _ =>
    change MLLProves {_}; simpa using MLLProves.tens h₁ h₂
  | none, some _, some _, some _ => exact fun Γ h ↦ by simpa using MLLProves.tens h₁ (h₂ Γ h)
  | some _, some _, none, none => exact h₁
  | some _, some _, none, some _ => exact fun Γ h ↦ by simpa using MLLProves.tens (h₁ Γ h) h₂
  | some _, some _, some _, some _ =>
    exact fun Γ h ↦ mllProves_tensR_mono h₂ (mllProves_tensL_mono h₁ h)
  | some _, none, _, _ => exact False.elim h₁
  | _, _, some _, none => exact False.elim h₂

private theorem optMLLImplies_of_formula_equiv {φ ψ : Formula} (h : φ.Equiv ψ) :
    OptMLLImplies (toMLLOpt φ) (toMLLOpt ψ) ∧ OptMLLImplies (toMLLOpt ψ) (toMLLOpt φ) := by
  induction h with
  | refl _ => exact ⟨optMLLImplies_refl _, optMLLImplies_refl _⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨optMLLImplies_trans ih₁.1 ih₂.1, optMLLImplies_trans ih₂.2 ih₁.2⟩
  | par_congr _ _ ih₁ ih₂ => exact ⟨optPar_mono ih₁.1 ih₂.1, optPar_mono ih₁.2 ih₂.2⟩
  | tens_congr _ _ ih₁ ih₂ => exact ⟨optTens_mono ih₁.1 ih₂.1, optTens_mono ih₁.2 ih₂.2⟩
  | par_comm φ ψ =>
    cases hφ : toMLLOpt φ <;> cases hψ : toMLLOpt ψ <;>
      simp only [toMLLOpt, optPar, hφ, hψ, OptMLLImplies]
    all_goals try exact ⟨trivial, trivial⟩
    all_goals try exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
    exact ⟨fun _ h ↦ MLLProves.par (by simpa [Multiset.cons_swap] using mllProves_par_inv.mp h),
      fun _ h ↦ MLLProves.par (by simpa [Multiset.cons_swap] using mllProves_par_inv.mp h)⟩
  | par_assoc φ ψ χ =>
    cases hφ : toMLLOpt φ <;> cases hψ : toMLLOpt ψ <;> cases hχ : toMLLOpt χ <;>
      simp only [toMLLOpt, optPar, hφ, hψ, hχ, OptMLLImplies]
    all_goals try exact ⟨trivial, trivial⟩
    all_goals try exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
    constructor
    · intro Γ h
      have h1 := mllProves_par_inv.mp h
      rw [Multiset.cons_swap] at h1
      exact MLLProves.par (MLLProves.par (by
        simpa [Multiset.cons_swap] using mllProves_par_inv.mp h1))
    · intro Γ h
      have h2 := mllProves_par_inv.mp (mllProves_par_inv.mp h)
      exact MLLProves.par (by
        rw [Multiset.cons_swap]
        exact MLLProves.par (by simpa [Multiset.cons_swap] using h2))
  | par_unit φ =>
    cases hφ : toMLLOpt φ <;> simp [toMLLOpt, optPar, hφ, OptMLLImplies]
  | tens_comm φ ψ =>
    cases hφ : toMLLOpt φ <;> cases hψ : toMLLOpt ψ <;>
      simp only [toMLLOpt, optTens, hφ, hψ, OptMLLImplies]
    all_goals try exact ⟨trivial, trivial⟩
    all_goals try exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
    exact ⟨fun _ ↦ mllProves_tens_comm, fun _ ↦ mllProves_tens_comm⟩
  | tens_assoc φ ψ χ =>
    cases hφ : toMLLOpt φ <;> cases hψ : toMLLOpt ψ <;> cases hχ : toMLLOpt χ <;>
      simp only [toMLLOpt, optTens, hφ, hψ, hχ, OptMLLImplies]
    all_goals try exact ⟨trivial, trivial⟩
    all_goals try exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
    exact ⟨fun _ ↦ mllProves_tens_assoc_rl, fun _ ↦ mllProves_tens_assoc_lr⟩
  | tens_unit φ =>
    cases hφ : toMLLOpt φ <;> simp [toMLLOpt, optTens, hφ, OptMLLImplies]

private theorem optMLLImplies_swir (a b c : Option MLLFormula) :
    OptMLLImplies (optTens (optPar a b) c) (optPar a (optTens b c)) := by
  match a, b, c with
  | none, none, none => trivial
  | none, none, some _ => exact fun _ h ↦ h
  | none, some _, none => exact fun _ h ↦ h
  | none, some _, some _ => exact fun _ h ↦ h
  | some _, none, none => exact fun _ h ↦ h
  | some _, none, some _ =>
    exact fun _ h ↦ mllProves_replace_tens (fun h₁ h₂ ↦
      MLLProves.par (by
        simpa [Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap] using
          MLLProves.mix h₁ h₂)) h
  | some _, some _, none => exact fun _ h ↦ h
  | some _, some _, some _ =>
    exact fun _ h ↦ mllProves_replace_tens (fun {Δ₁ Δ₂} h₁ h₂ ↦ by
      have h₁' := mllProves_par_inv.mp h₁
      rw [Multiset.cons_swap] at h₁'
      have ht := MLLProves.tens h₁' h₂
      rw [Multiset.cons_add, Multiset.cons_swap] at ht
      exact MLLProves.par ht) h

private theorem isCograph_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) (hH : H.IsCograph) : G.IsCograph :=
  ⟨fun p ↦ hH.elim (e.comp p)⟩

private theorem isCograph_par_left {A B : Graph} (h : IsCograph (parGraph A B)) : IsCograph A :=
  isCograph_of_embedding
    { toFun := fun x ↦ (SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm (.inl x)
      inj' := fun _ _ hxy ↦
        Sum.inl.inj
          ((SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm.injective hxy)
      map_rel_iff' := fun {a b} ↦ by
        change (parGraph A B).toLabeledGraph.graph.Adj
          ((SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm (.inl a))
          ((SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm (.inl b)) ↔
          A.toLabeledGraph.graph.Adj a b
        rw [(SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm.map_adj_iff]
        rfl } h

private theorem isCograph_par_right {A B : Graph} (h : IsCograph (parGraph A B)) : IsCograph B :=
  isCograph_of_embedding
    { toFun := fun x ↦ (SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm (.inr x)
      inj' := fun _ _ hxy ↦
        Sum.inr.inj
          ((SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm.injective hxy)
      map_rel_iff' := fun {a b} ↦ by
        change (parGraph A B).toLabeledGraph.graph.Adj
          ((SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm (.inr a))
          ((SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm (.inr b)) ↔
          B.toLabeledGraph.graph.Adj a b
        rw [(SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm.map_adj_iff]
        rfl } h

private theorem isCograph_tens_left {A B : Graph} (h : IsCograph (tensGraph A B)) : IsCograph A :=
  isCograph_of_embedding
    { toFun := fun x ↦
        (SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm (.inl x)
      inj' := fun _ _ hxy ↦
        Sum.inl.inj
          ((SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm.injective hxy)
      map_rel_iff' := fun {a b} ↦ by
        change (tensGraph A B).toLabeledGraph.graph.Adj
          ((SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm (.inl a))
          ((SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm (.inl b)) ↔
          A.toLabeledGraph.graph.Adj a b
        rw [(SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm.map_adj_iff]
        simp [SimpleGraph.LabeledGraph.tens_graph, SimpleGraph.join_adj] } h

private theorem isCograph_tens_right {A B : Graph} (h : IsCograph (tensGraph A B)) :
    IsCograph B :=
  isCograph_of_embedding
    { toFun := fun x ↦
        (SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm (.inr x)
      inj' := fun _ _ hxy ↦
        Sum.inr.inj
          ((SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm.injective hxy)
      map_rel_iff' := fun {a b} ↦ by
        change (tensGraph A B).toLabeledGraph.graph.Adj
          ((SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm (.inr a))
          ((SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm (.inr b)) ↔
          B.toLabeledGraph.graph.Adj a b
        rw [(SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm.map_adj_iff]
        simp [SimpleGraph.LabeledGraph.tens_graph, SimpleGraph.join_adj] } h

private theorem isCograph_compose_fiber {n : ℕ} (Q : SimpleGraph (Fin n)) (H : Fin n → Graph)
    (hH : IsCograph (skeletonCompose Q H)) (i : Fin n) : IsCograph (H i) :=
  isCograph_of_embedding
    { toFun := fun x ↦
        (SimpleGraph.FinVertexLabeledGraph.composeIso Q H).toSimpleGraphIso.symm ⟨i, x⟩
      inj' := fun _ _ hxy ↦
        eq_of_heq (Sigma.mk.inj_iff.mp
          ((SimpleGraph.FinVertexLabeledGraph.composeIso Q H).toSimpleGraphIso.symm.injective
            hxy)).2
      map_rel_iff' := fun {a b} ↦ by
        change (skeletonCompose Q H).toLabeledGraph.graph.Adj
          ((SimpleGraph.FinVertexLabeledGraph.composeIso Q H).toSimpleGraphIso.symm ⟨i, a⟩)
          ((SimpleGraph.FinVertexLabeledGraph.composeIso Q H).toSimpleGraphIso.symm ⟨i, b⟩) ↔
          (H i).toLabeledGraph.graph.Adj a b
        rw [(SimpleGraph.FinVertexLabeledGraph.composeIso Q H).toSimpleGraphIso.symm.map_adj_iff,
          SimpleGraph.LabeledGraph.compose_graph, SimpleGraph.subst_adj_mk_same] } hH

private def sigmaSumEquiv {n₁ n₂ : ℕ} (F : Fin (n₁ + n₂) → Graph) :
    ((k : Fin (n₁ + n₂)) × Fin (F k).card) ≃
      ((i : Fin n₁) × Fin (F (finSumFinEquiv (.inl i))).card) ⊕
      ((j : Fin n₂) × Fin (F (finSumFinEquiv (.inr j))).card) :=
  ((Equiv.sigmaCongrLeft (β := fun k ↦ Fin (F k).card) finSumFinEquiv).symm).trans
    (Equiv.sumSigmaDistrib (fun s ↦ Fin (F (finSumFinEquiv s)).card))

private lemma sigmaSumEquiv_symm_inl {n₁ n₂ : ℕ} (F : Fin (n₁ + n₂) → Graph)
    (i : Fin n₁) (v : Fin (F (finSumFinEquiv (.inl i))).card) :
    (sigmaSumEquiv F).symm (.inl ⟨i, v⟩) = ⟨finSumFinEquiv (.inl i), v⟩ := rfl

private lemma sigmaSumEquiv_symm_inr {n₁ n₂ : ℕ} (F : Fin (n₁ + n₂) → Graph)
    (j : Fin n₂) (v : Fin (F (finSumFinEquiv (.inr j))).card) :
    (sigmaSumEquiv F).symm (.inr ⟨j, v⟩) = ⟨finSumFinEquiv (.inr j), v⟩ := rfl

private theorem compose_iso_par_split (G₁ G₂ : Graph) (F : Fin (G₁.card + G₂.card) → Graph) :
    GraphEquiv (skeletonCompose (parGraph G₁ G₂).graph F)
      (parGraph (skeletonCompose G₁.graph (fun i ↦ F (finSumFinEquiv (.inl i))))
        (skeletonCompose G₂.graph (fun j ↦ F (finSumFinEquiv (.inr j))))) := by
  let Q : SimpleGraph (Fin (G₁.card + G₂.card)) := (parGraph G₁ G₂).graph
  let L₁ := SimpleGraph.LabeledGraph.compose G₁.graph
    (fun i ↦ (F (finSumFinEquiv (.inl i))).toLabeledGraph)
  let L₂ := SimpleGraph.LabeledGraph.compose G₂.graph
    (fun j ↦ (F (finSumFinEquiv (.inr j))).toLabeledGraph)
  have hlbl : ∀ x,
      (SimpleGraph.LabeledGraph.compose Q (fun k ↦ (F k).toLabeledGraph)).label
          ((sigmaSumEquiv F).symm x) =
        (L₁.par L₂).label x := by
    rintro (⟨i, v⟩ | ⟨j, v⟩) <;> rfl
  have hadj : ∀ {x y},
      (SimpleGraph.LabeledGraph.compose Q (fun k ↦ (F k).toLabeledGraph)).graph.Adj
          ((sigmaSumEquiv F).symm x) ((sigmaSumEquiv F).symm y) ↔
        (L₁.par L₂).graph.Adj x y := by
    rintro (⟨i₁, v₁⟩ | ⟨j₁, v₁⟩) (⟨i₂, v₂⟩ | ⟨j₂, v₂⟩)
    · simp only [sigmaSumEquiv_symm_inl, SimpleGraph.LabeledGraph.compose_graph,
        SimpleGraph.LabeledGraph.par_graph, SimpleGraph.sum_adj, L₁]
      by_cases hi : i₁ = i₂
      · subst hi
        rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
      · have hne : finSumFinEquiv (Sum.inl i₁ : Fin G₁.card ⊕ Fin G₂.card) ≠
            finSumFinEquiv (.inl i₂) := fun h ↦ hi (Sum.inl.inj (finSumFinEquiv.injective h))
        rw [SimpleGraph.subst_adj_mk_of_ne hne, SimpleGraph.subst_adj_mk_of_ne hi]
        have hp := (SimpleGraph.FinVertexLabeledGraph.parIso G₁ G₂).toSimpleGraphIso.map_adj_iff
          (v := finSumFinEquiv (.inl i₁)) (w := finSumFinEquiv (.inl i₂))
        rw [SimpleGraph.FinVertexLabeledGraph.parIso_apply,
          SimpleGraph.FinVertexLabeledGraph.parIso_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hp
        simp only [SimpleGraph.LabeledGraph.par_graph, SimpleGraph.sum_adj] at hp
        exact hp.symm
    · simp only [sigmaSumEquiv_symm_inl, sigmaSumEquiv_symm_inr,
        SimpleGraph.LabeledGraph.compose_graph, SimpleGraph.LabeledGraph.par_graph,
        SimpleGraph.sum_adj]
      have hne : finSumFinEquiv (Sum.inl i₁ : Fin G₁.card ⊕ Fin G₂.card) ≠
          finSumFinEquiv (.inr j₂) := fun h ↦ by cases finSumFinEquiv.injective h
      rw [SimpleGraph.subst_adj_mk_of_ne hne]
      have hp := (SimpleGraph.FinVertexLabeledGraph.parIso G₁ G₂).toSimpleGraphIso.map_adj_iff
        (v := finSumFinEquiv (.inl i₁)) (w := finSumFinEquiv (.inr j₂))
      rw [SimpleGraph.FinVertexLabeledGraph.parIso_apply,
        SimpleGraph.FinVertexLabeledGraph.parIso_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hp
      simp only [SimpleGraph.LabeledGraph.par_graph, SimpleGraph.sum_adj] at hp
      exact hp.symm
    · simp only [sigmaSumEquiv_symm_inl, sigmaSumEquiv_symm_inr,
        SimpleGraph.LabeledGraph.compose_graph, SimpleGraph.LabeledGraph.par_graph,
        SimpleGraph.sum_adj]
      have hne : finSumFinEquiv (Sum.inr j₁ : Fin G₁.card ⊕ Fin G₂.card) ≠
          finSumFinEquiv (.inl i₂) := fun h ↦ by cases finSumFinEquiv.injective h
      rw [SimpleGraph.subst_adj_mk_of_ne hne]
      have hp := (SimpleGraph.FinVertexLabeledGraph.parIso G₁ G₂).toSimpleGraphIso.map_adj_iff
        (v := finSumFinEquiv (.inr j₁)) (w := finSumFinEquiv (.inl i₂))
      rw [SimpleGraph.FinVertexLabeledGraph.parIso_apply,
        SimpleGraph.FinVertexLabeledGraph.parIso_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hp
      simp only [SimpleGraph.LabeledGraph.par_graph, SimpleGraph.sum_adj] at hp
      exact hp.symm
    · simp only [sigmaSumEquiv_symm_inr, SimpleGraph.LabeledGraph.compose_graph,
        SimpleGraph.LabeledGraph.par_graph, SimpleGraph.sum_adj, L₂]
      by_cases hj : j₁ = j₂
      · subst hj
        rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
      · have hne : finSumFinEquiv (Sum.inr j₁ : Fin G₁.card ⊕ Fin G₂.card) ≠
            finSumFinEquiv (.inr j₂) := fun h ↦ hj (Sum.inr.inj (finSumFinEquiv.injective h))
        rw [SimpleGraph.subst_adj_mk_of_ne hne, SimpleGraph.subst_adj_mk_of_ne hj]
        have hp := (SimpleGraph.FinVertexLabeledGraph.parIso G₁ G₂).toSimpleGraphIso.map_adj_iff
          (v := finSumFinEquiv (.inr j₁)) (w := finSumFinEquiv (.inr j₂))
        rw [SimpleGraph.FinVertexLabeledGraph.parIso_apply,
          SimpleGraph.FinVertexLabeledGraph.parIso_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hp
        simp only [SimpleGraph.LabeledGraph.par_graph, SimpleGraph.sum_adj] at hp
        exact hp.symm
  have hIso := (SimpleGraph.LabeledGraph.Iso.ofEquiv (sigmaSumEquiv F).symm hadj hlbl).symm
  exact ⟨(SimpleGraph.FinVertexLabeledGraph.composeIso Q F).trans
    (hIso.trans ((SimpleGraph.LabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.composeIso _ _).symm
      (SimpleGraph.FinVertexLabeledGraph.composeIso _ _).symm).trans
      (SimpleGraph.FinVertexLabeledGraph.parIso _ _).symm))⟩

private theorem compose_iso_tens_split (G₁ G₂ : Graph) (F : Fin (G₁.card + G₂.card) → Graph) :
    GraphEquiv (skeletonCompose (tensGraph G₁ G₂).graph F)
      (tensGraph (skeletonCompose G₁.graph (fun i ↦ F (finSumFinEquiv (.inl i))))
        (skeletonCompose G₂.graph (fun j ↦ F (finSumFinEquiv (.inr j))))) := by
  let Q : SimpleGraph (Fin (G₁.card + G₂.card)) := (tensGraph G₁ G₂).graph
  let L₁ := SimpleGraph.LabeledGraph.compose G₁.graph
    (fun i ↦ (F (finSumFinEquiv (.inl i))).toLabeledGraph)
  let L₂ := SimpleGraph.LabeledGraph.compose G₂.graph
    (fun j ↦ (F (finSumFinEquiv (.inr j))).toLabeledGraph)
  have hlbl : ∀ x,
      (SimpleGraph.LabeledGraph.compose Q (fun k ↦ (F k).toLabeledGraph)).label
          ((sigmaSumEquiv F).symm x) =
        (L₁.tens L₂).label x := by
    rintro (⟨i, v⟩ | ⟨j, v⟩) <;> rfl
  have hadj : ∀ {x y},
      (SimpleGraph.LabeledGraph.compose Q (fun k ↦ (F k).toLabeledGraph)).graph.Adj
          ((sigmaSumEquiv F).symm x) ((sigmaSumEquiv F).symm y) ↔
        (L₁.tens L₂).graph.Adj x y := by
    rintro (⟨i₁, v₁⟩ | ⟨j₁, v₁⟩) (⟨i₂, v₂⟩ | ⟨j₂, v₂⟩)
    · simp only [sigmaSumEquiv_symm_inl, SimpleGraph.LabeledGraph.compose_graph,
        SimpleGraph.LabeledGraph.tens_graph, SimpleGraph.join_adj, L₁]
      simp only [Sum.inl.injEq, reduceCtorEq, false_and, exists_false, or_false, and_false,
        exists_and_left, exists_eq_left']
      by_cases hi : i₁ = i₂
      · subst hi
        rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
      · have hne : finSumFinEquiv (Sum.inl i₁ : Fin G₁.card ⊕ Fin G₂.card) ≠
            finSumFinEquiv (.inl i₂) := fun h ↦ hi (Sum.inl.inj (finSumFinEquiv.injective h))
        rw [SimpleGraph.subst_adj_mk_of_ne hne, SimpleGraph.subst_adj_mk_of_ne hi]
        have ht := (SimpleGraph.FinVertexLabeledGraph.tensIso G₁ G₂).toSimpleGraphIso.map_adj_iff
          (v := finSumFinEquiv (.inl i₁)) (w := finSumFinEquiv (.inl i₂))
        rw [SimpleGraph.FinVertexLabeledGraph.tensIso_apply,
          SimpleGraph.FinVertexLabeledGraph.tensIso_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply] at ht
        simp only [SimpleGraph.LabeledGraph.tens_graph, SimpleGraph.join_adj, Sum.inl.injEq,
          reduceCtorEq, false_and, exists_false, or_false, and_false, exists_and_left,
          exists_eq_left'] at ht
        exact ht.symm
    · simp only [sigmaSumEquiv_symm_inl, sigmaSumEquiv_symm_inr,
        SimpleGraph.LabeledGraph.compose_graph, SimpleGraph.LabeledGraph.tens_graph,
        SimpleGraph.join_adj]
      have hne : finSumFinEquiv (Sum.inl i₁ : Fin G₁.card ⊕ Fin G₂.card) ≠
          finSumFinEquiv (.inr j₂) := fun h ↦ by cases finSumFinEquiv.injective h
      rw [SimpleGraph.subst_adj_mk_of_ne hne]
      have ht := (SimpleGraph.FinVertexLabeledGraph.tensIso G₁ G₂).toSimpleGraphIso.map_adj_iff
        (v := finSumFinEquiv (.inl i₁)) (w := finSumFinEquiv (.inr j₂))
      rw [SimpleGraph.FinVertexLabeledGraph.tensIso_apply,
        SimpleGraph.FinVertexLabeledGraph.tensIso_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply] at ht
      simpa [SimpleGraph.LabeledGraph.tens_graph, SimpleGraph.join_adj] using ht
    · simp only [sigmaSumEquiv_symm_inl, sigmaSumEquiv_symm_inr,
        SimpleGraph.LabeledGraph.compose_graph, SimpleGraph.LabeledGraph.tens_graph,
        SimpleGraph.join_adj]
      have hne : finSumFinEquiv (Sum.inr j₁ : Fin G₁.card ⊕ Fin G₂.card) ≠
          finSumFinEquiv (.inl i₂) := fun h ↦ by cases finSumFinEquiv.injective h
      rw [SimpleGraph.subst_adj_mk_of_ne hne]
      have ht := (SimpleGraph.FinVertexLabeledGraph.tensIso G₁ G₂).toSimpleGraphIso.map_adj_iff
        (v := finSumFinEquiv (.inr j₁)) (w := finSumFinEquiv (.inl i₂))
      rw [SimpleGraph.FinVertexLabeledGraph.tensIso_apply,
        SimpleGraph.FinVertexLabeledGraph.tensIso_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply] at ht
      simpa [SimpleGraph.LabeledGraph.tens_graph, SimpleGraph.join_adj] using ht
    · simp only [sigmaSumEquiv_symm_inr, SimpleGraph.LabeledGraph.compose_graph,
        SimpleGraph.LabeledGraph.tens_graph, SimpleGraph.join_adj, L₂]
      simp only [Sum.inr.injEq, reduceCtorEq, false_and, exists_false, or_false, false_or,
        and_false, exists_and_left, exists_eq_left']
      by_cases hj : j₁ = j₂
      · subst hj
        rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
      · have hne : finSumFinEquiv (Sum.inr j₁ : Fin G₁.card ⊕ Fin G₂.card) ≠
            finSumFinEquiv (.inr j₂) := fun h ↦ hj (Sum.inr.inj (finSumFinEquiv.injective h))
        rw [SimpleGraph.subst_adj_mk_of_ne hne, SimpleGraph.subst_adj_mk_of_ne hj]
        have ht := (SimpleGraph.FinVertexLabeledGraph.tensIso G₁ G₂).toSimpleGraphIso.map_adj_iff
          (v := finSumFinEquiv (.inr j₁)) (w := finSumFinEquiv (.inr j₂))
        rw [SimpleGraph.FinVertexLabeledGraph.tensIso_apply,
          SimpleGraph.FinVertexLabeledGraph.tensIso_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply] at ht
        simp only [SimpleGraph.LabeledGraph.tens_graph, SimpleGraph.join_adj, Sum.inr.injEq,
          reduceCtorEq, false_and, exists_false, or_false, false_or, and_false,
          exists_and_left, exists_eq_left'] at ht
        exact ht.symm
  have hIso := (SimpleGraph.LabeledGraph.Iso.ofEquiv (sigmaSumEquiv F).symm hadj hlbl).symm
  exact ⟨(SimpleGraph.FinVertexLabeledGraph.composeIso Q F).trans
    (hIso.trans ((SimpleGraph.LabeledGraph.Iso.tensCongr
      (SimpleGraph.FinVertexLabeledGraph.composeIso _ _).symm
      (SimpleGraph.FinVertexLabeledGraph.composeIso _ _).symm).trans
      (SimpleGraph.FinVertexLabeledGraph.tensIso _ _).symm))⟩

private theorem cograph_compose_formula_scheme :
    ∀ (k : ℕ) (P : SimpleGraph (Fin k)), P.IsCograph →
      ∀ (A B : Fin k → Formula),
        (∀ i, OptMLLImplies (toMLLOpt (A i)) (toMLLOpt (B i))) →
        ∃ Φ Ψ : Formula,
          GraphEquiv Φ.toGraph (skeletonCompose P (fun i ↦ (A i).toGraph)) ∧
          GraphEquiv Ψ.toGraph (skeletonCompose P (fun i ↦ (B i).toGraph)) ∧
          OptMLLImplies (toMLLOpt Φ) (toMLLOpt Ψ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P hP A B hAB
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨.unit, .unit,
        ⟨(SimpleGraph.FinVertexLabeledGraph.composeZeroIso P (fun i ↦ (A i).toGraph)).symm⟩,
        ⟨(SimpleGraph.FinVertexLabeledGraph.composeZeroIso P (fun i ↦ (B i).toGraph)).symm⟩,
        trivial⟩
    · rcases eq_or_ne k 1 with rfl | hk1
      · exact ⟨A 0, B 0,
          ⟨(SimpleGraph.FinVertexLabeledGraph.composeOneIso P (fun i ↦ (A i).toGraph)).symm⟩,
          ⟨(SimpleGraph.FinVertexLabeledGraph.composeOneIso P (fun i ↦ (B i).toGraph)).symm⟩,
          hAB 0⟩
      · let GP : Graph := ⟨k, ⟨P, fun _ ↦ litA⟩⟩
        rcases lem_newhope_exists GP (Nat.pos_of_ne_zero hk0) with h1 | h2 | h3 | h4
        · exact absurd h1 hk1
        · rcases h2 with ⟨G₁, G₂, _, _, hlt₁, hlt₂, ⟨e⟩⟩
          have eG : P ≃g (parGraph G₁ G₂).graph := e.toSimpleGraphIso
          have hcpar : IsCograph (parGraph G₁ G₂) := eG.isCograph_iff.mp hP
          let A' := fun v : Fin (G₁.card + G₂.card) ↦ A (eG.symm v)
          let B' := fun v : Fin (G₁.card + G₂.card) ↦ B (eG.symm v)
          obtain ⟨Φ₁, Ψ₁, ⟨eA₁⟩, ⟨eB₁⟩, h₁⟩ := ih G₁.card hlt₁ G₁.graph (isCograph_par_left hcpar)
            (fun i ↦ A' (finSumFinEquiv (.inl i))) (fun i ↦ B' (finSumFinEquiv (.inl i)))
            (fun _ ↦ hAB _)
          obtain ⟨Φ₂, Ψ₂, ⟨eA₂⟩, ⟨eB₂⟩, h₂⟩ := ih G₂.card hlt₂ G₂.graph (isCograph_par_right hcpar)
            (fun j ↦ A' (finSumFinEquiv (.inr j))) (fun j ↦ B' (finSumFinEquiv (.inr j)))
            (fun _ ↦ hAB _)
          have hsA := compose_iso_par_split G₁ G₂ (fun v ↦ (A' v).toGraph)
          have hsB := compose_iso_par_split G₁ G₂ (fun v ↦ (B' v).toGraph)
          refine ⟨.par Φ₁ Φ₂, .par Ψ₁ Ψ₂, ?_, ?_, optPar_mono h₁ h₂⟩
          · exact def_equiv_trans ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eA₁ eA₂⟩
              (def_equiv_symm (def_equiv_trans
                ⟨SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr eG (fun i ↦
                  SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
                    change (A i).toGraph = (A (eG.symm (eG i))).toGraph
                    rw [eG.symm_apply_apply]))⟩ hsA))
          · exact def_equiv_trans ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eB₁ eB₂⟩
              (def_equiv_symm (def_equiv_trans
                ⟨SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr eG (fun i ↦
                  SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
                    change (B i).toGraph = (B (eG.symm (eG i))).toGraph
                    rw [eG.symm_apply_apply]))⟩ hsB))
        · rcases h3 with ⟨G₁, G₂, _, _, hlt₁, hlt₂, ⟨e⟩⟩
          have eG : P ≃g (tensGraph G₁ G₂).graph := e.toSimpleGraphIso
          have hctens : IsCograph (tensGraph G₁ G₂) := eG.isCograph_iff.mp hP
          let A' := fun v : Fin (G₁.card + G₂.card) ↦ A (eG.symm v)
          let B' := fun v : Fin (G₁.card + G₂.card) ↦ B (eG.symm v)
          obtain ⟨Φ₁, Ψ₁, ⟨eA₁⟩, ⟨eB₁⟩, h₁⟩ := ih G₁.card hlt₁ G₁.graph (isCograph_tens_left hctens)
            (fun i ↦ A' (finSumFinEquiv (.inl i))) (fun i ↦ B' (finSumFinEquiv (.inl i)))
            (fun _ ↦ hAB _)
          obtain ⟨Φ₂, Ψ₂, ⟨eA₂⟩, ⟨eB₂⟩, h₂⟩ :=
            ih G₂.card hlt₂ G₂.graph (isCograph_tens_right hctens)
            (fun j ↦ A' (finSumFinEquiv (.inr j))) (fun j ↦ B' (finSumFinEquiv (.inr j)))
            (fun _ ↦ hAB _)
          have hsA := compose_iso_tens_split G₁ G₂ (fun v ↦ (A' v).toGraph)
          have hsB := compose_iso_tens_split G₁ G₂ (fun v ↦ (B' v).toGraph)
          refine ⟨.tens Φ₁ Φ₂, .tens Ψ₁ Ψ₂, ?_, ?_, optTens_mono h₁ h₂⟩
          · exact def_equiv_trans ⟨SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr eA₁ eA₂⟩
              (def_equiv_symm (def_equiv_trans
                ⟨SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr eG (fun i ↦
                  SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
                    change (A i).toGraph = (A (eG.symm (eG i))).toGraph
                    rw [eG.symm_apply_apply]))⟩ hsA))
          · exact def_equiv_trans ⟨SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr eB₁ eB₂⟩
              (def_equiv_symm (def_equiv_trans
                ⟨SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr eG (fun i ↦
                  SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
                    change (B i).toGraph = (B (eG.symm (eG i))).toGraph
                    rw [eG.symm_apply_apply]))⟩ hsB))
        · rcases h4 with ⟨m, R, M, hm, hR, hM, ⟨e⟩⟩
          obtain ⟨ep4⟩ := SimpleGraph.IsPrimeGraph.nonempty_pathGraph_four_embedding
            (by rw [Nat.card_fin]; omega) hR
          let embR : R ↪g (skeletonCompose R M).graph :=
            { toFun := fun i ↦
                (SimpleGraph.FinVertexLabeledGraph.composeIso R M).toSimpleGraphIso.symm
                  ⟨i, ⟨0, (hM i).1⟩⟩
              inj' := fun _ _ hij ↦
                (Sigma.mk.inj_iff.mp
                  ((SimpleGraph.FinVertexLabeledGraph.composeIso R
                    M).toSimpleGraphIso.symm.injective hij)).1
              map_rel_iff' := fun {i j} ↦ by
                change (skeletonCompose R M).toLabeledGraph.graph.Adj
                  ((SimpleGraph.FinVertexLabeledGraph.composeIso R M).toSimpleGraphIso.symm
                    ⟨i, ⟨0, (hM i).1⟩⟩)
                  ((SimpleGraph.FinVertexLabeledGraph.composeIso R M).toSimpleGraphIso.symm
                    ⟨j, ⟨0, (hM j).1⟩⟩) ↔ R.Adj i j
                rw [(SimpleGraph.FinVertexLabeledGraph.composeIso R
                    M).toSimpleGraphIso.symm.map_adj_iff,
                  SimpleGraph.LabeledGraph.compose_graph]
                rcases eq_or_ne i j with rfl | hij
                · rw [SimpleGraph.subst_adj_mk_same]; simp
                · rw [SimpleGraph.subst_adj_mk_of_ne hij] }
          exact False.elim (hP.elim ((e.toSimpleGraphIso.symm.toEmbedding.comp embR).comp ep4))

private theorem compose_drop_empty_equiv {n : ℕ} (Q : SimpleGraph (Fin n)) (F : Fin n → Graph)
    (P : Fin n → Prop) [DecidablePred P] (hzero : ∀ i, ¬ P i → (F i).card = 0) :
    let eAct := (Fintype.equivFin {i : Fin n // P i}).symm
    let Q' : SimpleGraph (Fin (Fintype.card {i : Fin n // P i})) := Q.comap (fun j ↦ (eAct j).1)
    GraphEquiv (skeletonCompose Q F) (skeletonCompose Q' (fun j ↦ F (eAct j).1)) := by
  intro eAct Q'
  have hpi : ∀ (i : Fin n), Fin (F i).card → P i := fun i v ↦ by
    by_contra hni
    have h0 := hzero i hni
    have hlt := v.isLt
    omega
  let eqv : ((i : Fin n) × Fin (F i).card) ≃
      ((j : Fin (Fintype.card {i : Fin n // P i})) × Fin (F (eAct j).1).card) :=
    { toFun := fun ⟨i, v⟩ ↦ ⟨eAct.symm ⟨i, hpi i v⟩, cast (by simp [eAct]) v⟩
      invFun := fun ⟨j, v⟩ ↦ ⟨(eAct j).1, v⟩
      left_inv := fun ⟨i, v⟩ ↦ Sigma.ext (by simp [eAct]) (cast_heq _ _)
      right_inv := fun ⟨j, v⟩ ↦ Sigma.ext (by simp [eAct]) (cast_heq _ _) }
  have hIso : (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)).Iso
      (SimpleGraph.LabeledGraph.compose Q' (fun j ↦ (F (eAct j).1).toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with ⟨i₁, v₁⟩; rcases y with ⟨i₂, v₂⟩
        simp only [eqv, Equiv.coe_fn_mk, SimpleGraph.LabeledGraph.compose_graph]
        by_cases h12 : i₁ = i₂
        · subst h12
          rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
          generalize_proofs pf₁ pf₂
          have hst : (eAct (eAct.symm ⟨i₁, pf₁⟩)).1 = i₁ := by simp
          revert pf₂; rw [hst]; intro _; rfl
        · have hne : eAct.symm ⟨i₁, hpi i₁ v₁⟩ ≠ eAct.symm ⟨i₂, hpi i₂ v₂⟩ := fun h ↦
            h12 (by simpa using congrArg (fun z ↦ (eAct z).1) h)
          rw [SimpleGraph.subst_adj_mk_of_ne h12, SimpleGraph.subst_adj_mk_of_ne hne]
          simp [Q'])
      (fun ⟨i, v⟩ ↦ by
        simp only [eqv, Equiv.coe_fn_mk, SimpleGraph.LabeledGraph.compose_label]
        generalize_proofs pf₁ pf₂
        have hst : (eAct (eAct.symm ⟨i, pf₁⟩)).1 = i := by simp
        revert pf₂; rw [hst]; intro _; rfl)
  exact ⟨(SimpleGraph.FinVertexLabeledGraph.composeIso Q F).trans
    (hIso.trans (SimpleGraph.FinVertexLabeledGraph.composeIso Q' _).symm)⟩

private theorem openDeriv_aidr_swir_sound {G H : Graph} (d : Derivation {aidr, swir} G H) :
    (G.card ≤ H.card) ∧
    (IsCograph H →
      IsCograph G ∧
      ∀ (φ ψ : Formula), GraphEquiv φ.toGraph G → GraphEquiv ψ.toGraph H →
        OptMLLImplies (toMLLOpt φ) (toMLLOpt ψ)) := by
  induction d with
  | id G =>
    refine ⟨le_refl _, fun hG ↦ ⟨hG, fun φ ψ hφ hψ ↦ ?_⟩⟩
    exact (optMLLImplies_of_formula_equiv
      ((thm_cograph_AC φ ψ).mpr (def_equiv_trans hφ (def_equiv_symm hψ)))).1
  | iso e =>
    refine ⟨le_of_eq e.card_eq, fun hH ↦ ⟨e.toSimpleGraphIso.isCograph_iff.mpr hH,
      fun φ ψ hφ hψ ↦ ?_⟩⟩
    exact (optMLLImplies_of_formula_equiv
      ((thm_cograph_AC φ ψ).mpr (def_equiv_trans hφ (def_equiv_trans ⟨e⟩ (def_equiv_symm hψ))))).1
  | step r hr h =>
    rcases hr with rfl | rfl
    · rcases h with ⟨a, rfl, rfl⟩
      refine ⟨by simp, fun _ ↦ ⟨LinearLogic.CographFormula.toGraph_isCograph .unit,
        fun φ ψ hφ hψ ↦ ?_⟩⟩
      have haid : OptMLLImplies (toMLLOpt (.unit : Formula))
          (toMLLOpt (.par (.atom (atomDual a)) (.atom a) : Formula)) :=
        MLLProves.par (by rw [Multiset.cons_swap]; exact MLLProves.ax a)
      exact optMLLImplies_trans (optMLLImplies_of_formula_equiv ((thm_cograph_AC _ _).mpr hφ)).1
        (optMLLImplies_trans haid
          (optMLLImplies_of_formula_equiv ((thm_cograph_AC _ _).mpr (def_equiv_symm hψ))).1)
    · rcases h with ⟨A, B, C, rfl, rfl⟩
      refine ⟨by simp [add_assoc], fun hH ↦ ?_⟩
      obtain ⟨φA, ⟨eA⟩⟩ := (thm_cograph A).mpr (isCograph_par_left hH)
      obtain ⟨φB, ⟨eB⟩⟩ := (thm_cograph B).mpr (isCograph_tens_left (isCograph_par_right hH))
      obtain ⟨φC, ⟨eC⟩⟩ := (thm_cograph C).mpr (isCograph_tens_right (isCograph_par_right hH))
      have hΦ : GraphEquiv (LinearLogic.CographFormula.tens (.par φA φB) φC).toGraph
          (tensGraph (parGraph A B) C) :=
        ⟨SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eA eB) eC⟩
      have hΨ : GraphEquiv (LinearLogic.CographFormula.par φA (.tens φB φC)).toGraph
          (parGraph A (tensGraph B C)) :=
        ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eA
          (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr eB eC)⟩
      refine ⟨(thm_cograph _).mp ⟨_, hΦ⟩, fun φ ψ hφ hψ ↦ ?_⟩
      exact optMLLImplies_trans
        (optMLLImplies_of_formula_equiv
          ((thm_cograph_AC _ _).mpr (def_equiv_trans hφ (def_equiv_symm hΦ)))).1
        (optMLLImplies_trans (optMLLImplies_swir (toMLLOpt φA) (toMLLOpt φB) (toMLLOpt φC))
          (optMLLImplies_of_formula_equiv
            ((thm_cograph_AC _ _).mpr (def_equiv_trans hΨ (def_equiv_symm hψ)))).1)
  | comp _ _ ih₁ ih₂ =>
    refine ⟨le_trans ih₁.1 ih₂.1, fun hK ↦ ?_⟩
    obtain ⟨hH, himp₂⟩ := ih₂.2 hK
    obtain ⟨hG, himp₁⟩ := ih₁.2 hH
    obtain ⟨χ, hχ⟩ := (thm_cograph _).mpr hH
    exact ⟨hG, fun φ ψ hφ hψ ↦ optMLLImplies_trans (himp₁ φ χ hφ hχ) (himp₂ χ ψ hχ hψ)⟩
  | @compose n Q Gᵢ Hᵢ _ ih =>
    refine ⟨by
        simp only [SimpleGraph.FinVertexLabeledGraph.compose_card]
        exact Finset.sum_le_sum fun i _ ↦ (ih i).1,
      fun hH ↦ ?_⟩
    classical
    let P : Fin n → Prop := fun i ↦ 0 < (Hᵢ i).card
    have hzeroH : ∀ i, ¬ P i → (Hᵢ i).card = 0 := fun i hi ↦ by simp only [P] at hi; omega
    have hzeroG : ∀ i, ¬ P i → (Gᵢ i).card = 0 := fun i hi ↦ by
      have hle : (Gᵢ i).card ≤ (Hᵢ i).card := (ih i).1
      have h0 := hzeroH i hi
      omega
    let eAct := (Fintype.equivFin {i : Fin n // P i}).symm
    let Q' : SimpleGraph (Fin (Fintype.card {i : Fin n // P i})) := Q.comap (fun j ↦ (eAct j).1)
    have hQ' : Q'.IsCograph := isCograph_of_embedding
      { toFun := fun j ↦
          (SimpleGraph.FinVertexLabeledGraph.composeIso Q Hᵢ).toSimpleGraphIso.symm
            ⟨(eAct j).1, ⟨0, (eAct j).2⟩⟩
        inj' := fun _ _ hjj ↦ eAct.injective (Subtype.ext (Sigma.mk.inj_iff.mp
          ((SimpleGraph.FinVertexLabeledGraph.composeIso Q Hᵢ).toSimpleGraphIso.symm.injective
            hjj)).1)
        map_rel_iff' := fun {j₁ j₂} ↦ by
          change (skeletonCompose Q Hᵢ).toLabeledGraph.graph.Adj
            ((SimpleGraph.FinVertexLabeledGraph.composeIso Q Hᵢ).toSimpleGraphIso.symm
              ⟨(eAct j₁).1, ⟨0, (eAct j₁).2⟩⟩)
            ((SimpleGraph.FinVertexLabeledGraph.composeIso Q Hᵢ).toSimpleGraphIso.symm
              ⟨(eAct j₂).1, ⟨0, (eAct j₂).2⟩⟩) ↔ Q'.Adj j₁ j₂
          rw [(SimpleGraph.FinVertexLabeledGraph.composeIso Q Hᵢ).toSimpleGraphIso.symm.map_adj_iff,
            SimpleGraph.LabeledGraph.compose_graph]
          rcases eq_or_ne j₁ j₂ with rfl | hne
          · rw [SimpleGraph.subst_adj_mk_same]; simp
          · rw [SimpleGraph.subst_adj_mk_of_ne
              (fun h ↦ hne (eAct.injective (Subtype.ext h)))]; rfl }
      hH
    have hfib : ∀ i : Fin n, ∃ φ ψ : Formula,
        GraphEquiv φ.toGraph (Gᵢ i) ∧ GraphEquiv ψ.toGraph (Hᵢ i) ∧
        OptMLLImplies (toMLLOpt φ) (toMLLOpt ψ) := fun i ↦ by
      have hcH := isCograph_compose_fiber Q Hᵢ hH i
      obtain ⟨hcG, himp⟩ := (ih i).2 hcH
      obtain ⟨φ, hφ⟩ := (thm_cograph _).mpr hcG
      obtain ⟨ψ, hψ⟩ := (thm_cograph _).mpr hcH
      exact ⟨φ, ψ, hφ, hψ, himp φ ψ hφ hψ⟩
    choose A B hA hB hAB using hfib
    obtain ⟨Φ, Ψ, hΦ, hΨ, hΦΨ⟩ := cograph_compose_formula_scheme
      (Fintype.card {i : Fin n // P i}) Q' hQ'
      (fun j ↦ A (eAct j).1) (fun j ↦ B (eAct j).1) (fun j ↦ hAB (eAct j).1)
    have hΦG : GraphEquiv Φ.toGraph (skeletonCompose Q Gᵢ) :=
      def_equiv_trans hΦ (def_equiv_trans
        ⟨SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr (H' := fun j ↦ Gᵢ (eAct j).1)
          (SimpleGraph.Iso.refl (G := Q')) (fun j ↦ Classical.choice (hA (eAct j).1))⟩
        (def_equiv_symm (compose_drop_empty_equiv Q Gᵢ P hzeroG)))
    have hΨH : GraphEquiv Ψ.toGraph (skeletonCompose Q Hᵢ) :=
      def_equiv_trans hΨ (def_equiv_trans
        ⟨SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr (H' := fun j ↦ Hᵢ (eAct j).1)
          (SimpleGraph.Iso.refl (G := Q')) (fun j ↦ Classical.choice (hB (eAct j).1))⟩
        (def_equiv_symm (compose_drop_empty_equiv Q Hᵢ P hzeroH)))
    refine ⟨(thm_cograph _).mp ⟨Φ, hΦG⟩, fun φ ψ hφ hψ ↦ ?_⟩
    exact optMLLImplies_trans
      (optMLLImplies_of_formula_equiv
        ((thm_cograph_AC _ _).mpr (def_equiv_trans hφ (def_equiv_symm hΦG)))).1
      (optMLLImplies_trans hΦΨ
        (optMLLImplies_of_formula_equiv
          ((thm_cograph_AC _ _).mpr (def_equiv_trans hΨH (def_equiv_symm hψ)))).1)

/-- Core of Corollary `cor:MLL`: a unit-free `MLL-` formula `φ` is provable in the sequent
calculus `MLL-` iff its cograph `⟦φ⟧` is provable in the deep-inference system `{ai↓, sw}`. -/
public theorem mllProves_iff_aidr_swir (φ : MLLFormula) :
    MLLProves {φ} ↔ Proves {aidr, swir} φ.toGraph := by
  constructor
  · intro h
    exact openProves_of_equiv ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty φ.toGraph⟩
      (mllProves_to_aidr_swir_aux h [φ] rfl)
  · intro ⟨d⟩
    have himp := ((openDeriv_aidr_swir_sound d).2
      (LinearLogic.CographFormula.toGraph_isCograph φ.toFormula)).2 .unit φ.toFormula
      (def_equiv_refl _) (def_equiv_refl _)
    simpa [toMLLOpt, mllFormula_toFormula_toMLLOpt, OptMLLImplies] using himp


end

end Papers.arxiv_2012_01102
