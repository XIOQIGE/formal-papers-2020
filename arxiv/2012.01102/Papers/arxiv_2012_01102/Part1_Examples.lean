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

public import Papers.arxiv_2012_01102.Part1_Size

/-!
# Positive Section 1 and Section 4 Proof Examples

Formalization of the concrete positive examples in Sections 1 and 4 of Acclavio, Horne, and
Straßburger (2022), *An Analytic Propositional Proof System on Graphs*:
- `eq_introex_valid` (`eq:introex`): `⊢_{GS} P₄(a, b, c, d) ⊸ (a ⅋ P₃(b, c, d))`;
- `exa_A1_proves` (`eq:exa1`): `⊢_{GS} (ā ⅋ a) ⊗ (b ⅋ b̄)`;
- `exa_A4_self_dual` (`eq:exa4`): self-duality `Ā₄ ≃ A₄` for `A₄ = P₄(a, ā, ā, a)`;
- `eg_proofN` (`eg:proofN`): explicit length-5 `GS` proof of `P₄(a, b, c, d) ⊸ P₄(a, b, c, d)`;
- `ex_ssw` (`ex:ssw`, `eq:exup2`): explicit length-2 `{i↓, ss↑}` proof;
- `eg_proofA` (`eg:proofA`, `eq:exup2`): explicit length-3 `{i↓, ss↓}` proof.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

private theorem dual_atomGraph (a : Atom) :
    dualGraph (atomGraph a) = atomGraph (atomDual a) := by
  change SimpleGraph.FinVertexLabeledGraph.mk 1
      ((SimpleGraph.FinVertexLabeledGraph.single a).toLabeledGraph.dual atomDual) =
    SimpleGraph.FinVertexLabeledGraph.mk 1
      (SimpleGraph.FinVertexLabeledGraph.single (atomDual a)).toLabeledGraph
  congr 1
  change SimpleGraph.LabeledGraph.mk
      ((SimpleGraph.FinVertexLabeledGraph.single a).graphᶜ) (fun _ ↦ atomDual a) =
    SimpleGraph.LabeledGraph.mk
      (SimpleGraph.FinVertexLabeledGraph.single (atomDual a)).graph (fun _ ↦ atomDual a)
  congr 1
  ext u v
  have hcard : (SimpleGraph.FinVertexLabeledGraph.single a).card = 1 :=
    SimpleGraph.FinVertexLabeledGraph.single_card a
  have huv : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
  subst huv
  exact ⟨fun h ↦ False.elim
      ((SimpleGraph.FinVertexLabeledGraph.single a).graphᶜ.loopless.irrefl u h),
    fun h ↦ False.elim
      ((SimpleGraph.FinVertexLabeledGraph.single (atomDual a)).graph.loopless.irrefl u h)⟩

private theorem atomGraph_card_pos (a : Atom) : 0 < (atomGraph a).card := by
  have hc : (atomGraph a).card = 1 := SimpleGraph.FinVertexLabeledGraph.single_card a
  omega

private theorem atomGraph_not_adj (a : Atom) (u v : Fin (atomGraph a).card) :
    ¬ (atomGraph a).toLabeledGraph.graph.Adj u v := fun h ↦ by
  have hcard : (atomGraph a).card = 1 := SimpleGraph.FinVertexLabeledGraph.single_card a
  have huv : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
  exact (atomGraph a).toLabeledGraph.graph.loopless.irrefl u (huv ▸ h)

private def p4AsPlugP3Iso :
    GraphIso P4Intro
      (contextPlug P3Intro {v : Fin P3Intro.card | v.1 = 0} (atomGraph litA)) := by
  let F4 : Fin 4 → Graph := ![atomGraph litA, atomGraph litB, atomGraph litC, atomGraph litD]
  let F3 : Fin 3 → Graph := ![atomGraph litB, atomGraph litC, atomGraph litD]
  let e4 := SimpleGraph.FinVertexLabeledGraph.composeIso (SimpleGraph.pathGraph 4) F4
  let e3 := SimpleGraph.FinVertexLabeledGraph.composeIso (SimpleGraph.pathGraph 3) F3
  let R3 : Set (Fin P3Intro.card) := {v | v.1 = 0}
  let eP := SimpleGraph.FinVertexLabeledGraph.plugIso P3Intro R3 (atomGraph litA)
  let eqv : ((i : Fin 4) × Fin (F4 i).card) ≃
      (((j : Fin 3) × Fin (F3 j).card) ⊕ Fin (atomGraph litA).card) :=
    { toFun := fun ⟨i, u⟩ ↦
        match i with
        | ⟨0, _⟩ => .inr u
        | ⟨1, _⟩ => .inl ⟨0, u⟩
        | ⟨2, _⟩ => .inl ⟨1, u⟩
        | ⟨3, _⟩ => .inl ⟨2, u⟩
      invFun := fun
        | .inr u => ⟨0, u⟩
        | .inl ⟨⟨0, _⟩, u⟩ => ⟨1, u⟩
        | .inl ⟨⟨1, _⟩, u⟩ => ⟨2, u⟩
        | .inl ⟨⟨2, _⟩, u⟩ => ⟨3, u⟩
      left_inv := fun ⟨i, u⟩ ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨j, u⟩ | u
        · fin_cases j <;> rfl
        · rfl }
  let R3' : Set ((j : Fin 3) × Fin (F3 j).card) := {p | p.1 = 0}
  have hR3 : ∀ p : (j : Fin 3) × Fin (F3 j).card, p ∈ R3' ↔ e3.symm p ∈ R3 := by
    intro ⟨j, u⟩
    change j = 0 ↔ (e3.symm ⟨j, u⟩).1 = 0
    rw [SimpleGraph.FinVertexLabeledGraph.composeIso_symm_apply]
    fin_cases j <;> fin_cases u <;> decide
  have hF4_adj : ∀ (x y : (i : Fin 4) × Fin (F4 i).card),
      (SimpleGraph.LabeledGraph.compose (SimpleGraph.pathGraph 4)
        (fun i ↦ (F4 i).toLabeledGraph)).graph.Adj x y ↔
      (SimpleGraph.pathGraph 4).Adj x.1 y.1 := by
    intro ⟨i, a⟩ ⟨j, b⟩
    rcases eq_or_ne i j with rfl | hne
    · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same]
      refine ⟨fun h ↦ ?_, fun h ↦ False.elim ((SimpleGraph.pathGraph 4).loopless.irrefl i h)⟩
      fin_cases i
      · exact False.elim (atomGraph_not_adj litA a b h)
      · exact False.elim (atomGraph_not_adj litB a b h)
      · exact False.elim (atomGraph_not_adj litC a b h)
      · exact False.elim (atomGraph_not_adj litD a b h)
    · exact SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne
  have hF3_adj : ∀ (x y : (j : Fin 3) × Fin (F3 j).card),
      (SimpleGraph.LabeledGraph.compose (SimpleGraph.pathGraph 3)
        (fun j ↦ (F3 j).toLabeledGraph)).graph.Adj x y ↔
      (SimpleGraph.pathGraph 3).Adj x.1 y.1 := by
    intro ⟨i, a⟩ ⟨j, b⟩
    rcases eq_or_ne i j with rfl | hne
    · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same]
      refine ⟨fun h ↦ ?_, fun h ↦ False.elim ((SimpleGraph.pathGraph 3).loopless.irrefl i h)⟩
      fin_cases i
      · exact False.elim (atomGraph_not_adj litB a b h)
      · exact False.elim (atomGraph_not_adj litC a b h)
      · exact False.elim (atomGraph_not_adj litD a b h)
    · exact SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne
  have hPlug_adj : ∀ (a b : ((j : Fin 3) × Fin (F3 j).card) ⊕ Fin (atomGraph litA).card),
      ((SimpleGraph.LabeledGraph.compose (SimpleGraph.pathGraph 3)
        (fun j ↦ (F3 j).toLabeledGraph)).plug R3' (atomGraph litA).toLabeledGraph).graph.Adj a b ↔
      match a, b with
      | .inl x, .inl y => (SimpleGraph.pathGraph 3).Adj x.1 y.1
      | .inl x, .inr _ => x.1 = 0
      | .inr _, .inl y => y.1 = 0
      | .inr _, .inr _ => False := by
    rintro (x | u) (y | v)
    · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, hF3_adj]
    · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]; rfl
    · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]; rfl
    · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      exact ⟨fun h ↦ False.elim (atomGraph_not_adj litA u v h), False.elim⟩
  let eMid : (SimpleGraph.LabeledGraph.compose (SimpleGraph.pathGraph 4)
      (fun i ↦ (F4 i).toLabeledGraph)).Iso
      ((SimpleGraph.LabeledGraph.compose (SimpleGraph.pathGraph 3)
        (fun j ↦ (F3 j).toLabeledGraph)).plug R3' (atomGraph litA).toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
        change ((SimpleGraph.LabeledGraph.compose (SimpleGraph.pathGraph 3)
            (fun j ↦ (F3 j).toLabeledGraph)).plug R3' (atomGraph litA).toLabeledGraph).graph.Adj
            (eqv.toFun ⟨i, u⟩) (eqv.toFun ⟨j, v⟩) ↔ _
        rw [hPlug_adj, hF4_adj]
        fin_cases i <;> fin_cases j <;> simp [eqv, SimpleGraph.pathGraph_adj])
      (fun ⟨i, u⟩ ↦ by fin_cases i <;> fin_cases u <;> rfl)
  let eBack := SimpleGraph.LabeledGraph.Iso.plugCongr e3.symm
    (SimpleGraph.LabeledGraph.Iso.refl (atomGraph litA).toLabeledGraph) hR3
  exact e4.trans (eMid.trans (eBack.trans eP.symm))

/-- Introduction example `eq:introex` (valid implication):
`⊢_{GS} P₄(a, b, c, d) ⊸ (a ⅋ P₃(b, c, d))`. -/
public theorem eq_introex_valid : Proves GS (impGraph P4Intro introRightValid) := by
  have hId : Proves GS (parGraph (dualGraph P4Intro) P4Intro) :=
    cor_identity_down unitGraph _ (idr_iff.mpr ⟨P4Intro, rfl, rfl⟩)
  let R3 : Set (Fin P3Intro.card) := {v | v.1 = 0}
  have hc3 : P3Intro.card = 3 := by simp [P3Intro_def, Fin.sum_univ_three]
  have hR3ne : R3.Nonempty := ⟨⟨0, by omega⟩, rfl⟩
  have hSsdr : Derives GS (contextPlug P3Intro R3 (atomGraph litA))
      (parGraph P3Intro (atomGraph litA)) :=
    OpenDerives.of_step (by simp [GS_eq])
      (ssdr_iff.mpr ⟨P3Intro, R3, atomGraph litA, hR3ne, atomGraph_card_pos litA, rfl, rfl⟩)
  have hStep : Derives GS P4Intro introRightValid :=
    (OpenDerives.of_iso p4AsPlugP3Iso).trans
      (hSsdr.trans (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm))
  exact hId.trans (OpenDerives.par (OpenDerives.refl GS (dualGraph P4Intro)) hStep)

/-- Section 4 example `eq:exa1`: `A₁ = (ā ⅋ a) ⊗ (b ⅋ b̄)` is provable in `GS`. -/
public theorem exa_A1_proves : Proves GS graphExA1 := by
  have hA : Proves GS (parGraph (atomGraph (atomDual litA)) (atomGraph litA)) :=
    OpenDerives.of_step (by simp [GS_eq]) (aidr_iff.mpr ⟨litA, rfl, rfl⟩)
  have hB : Proves GS (parGraph (atomGraph litB) (atomGraph (atomDual litB))) :=
    OpenProves.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm
      (OpenDerives.of_step (by simp [GS_eq]) (aidr_iff.mpr ⟨litB, rfl, rfl⟩))
  exact (OpenDerives.of_iso
    (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty unitGraph).symm).trans
      (OpenDerives.tens hA hB)

/-- Section 4 example `eq:exa4`: `A₄ = P₄(a, ā, ā, a)` is self-dual (`Ā₄ ≃ A₄`). -/
public theorem exa_A4_self_dual : GraphEquiv (dualGraph graphExA4) graphExA4 := by
  let F : Fin 4 → Graph := ![atomGraph litA, atomGraph (atomDual litA),
    atomGraph (atomDual litA), atomGraph litA]
  have hdual : dualGraph graphExA4 =
      skeletonCompose (SimpleGraph.pathGraph 4)ᶜ (fun i ↦ dualGraph (F i)) :=
    SimpleGraph.FinVertexLabeledGraph.dual_compose atomDual (SimpleGraph.pathGraph 4) F
  have hFeq : ∀ i : Fin 4, dualGraph (F i) = F (SimpleGraph.pathGraphFourComplIso.symm i) :=
    fun i ↦ by
    fin_cases i <;>
      simp [F, dual_atomGraph, SimpleGraph.pathGraphFourComplIso_symm_apply_zero,
        SimpleGraph.pathGraphFourComplIso_symm_apply_one,
        SimpleGraph.pathGraphFourComplIso_symm_apply_two,
        SimpleGraph.pathGraphFourComplIso_symm_apply_three]
  have eIso : GraphIso (skeletonCompose (SimpleGraph.pathGraph 4)ᶜ (fun i ↦ dualGraph (F i)))
      (skeletonCompose (SimpleGraph.pathGraph 4) F) :=
    SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr SimpleGraph.pathGraphFourComplIso.symm
      (fun i ↦ SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (hFeq i))
  exact ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hdual).trans eIso⟩

/-- Section 4 example `eg:proofN`: explicit length-5 `GS`-proof of
`P₄(a, b, c, d) ⊸ P₄(a, b, c, d)`. -/
public theorem eg_proofN :
    ∃ d : Derivation GS unitGraph (impGraph P4Intro P4Intro), d.length = 5 := by
  let L : Fin 4 → Atom := ![litA, litB, litC, litD]
  let M : Fin 4 → Graph := fun i ↦ atomGraph (atomDual (L i))
  let N : Fin 4 → Graph := fun i ↦ atomGraph (L i)
  let eUnit : GraphIso unitGraph (bigTensGraph (fun _ : Fin 4 ↦ unitGraph)) :=
    (isoEmptyOfCardZero (by simp [LinearLogic.graphBigTens_card])).symm
  have haid : aidr ∈ GS := by rw [GS_eq]; simp
  have hpdr_mem : pdr ∈ GS := by rw [GS_eq]; simp
  let d1 : Derivation GS (bigTensGraph (fun _ : Fin 4 ↦ unitGraph))
      (bigTensGraph (fun i : Fin 4 ↦ parGraph (M i) (N i))) :=
    OpenDeriv.compose (⊤ : SimpleGraph (Fin 4)) fun i ↦
      OpenDeriv.step aidr haid (aidr_iff.mpr ⟨L i, rfl, rfl⟩)
  have hpdr : pdr (bigTensGraph (fun i : Fin 4 ↦ parGraph (M i) (N i)))
      (parGraph (skeletonCompose (SimpleGraph.pathGraph 4)ᶜ M)
        (skeletonCompose (SimpleGraph.pathGraph 4) N)) := by
    rw [pdr_iff]
    exact ⟨4, SimpleGraph.pathGraph 4, M, N, le_rfl, SimpleGraph.isPrimeGraph_pathGraph_four,
      fun i ↦ atomGraph_card_pos (atomDual (L i)), rfl, rfl⟩
  let d2 : Derivation GS (bigTensGraph (fun i : Fin 4 ↦ parGraph (M i) (N i)))
      (parGraph (skeletonCompose (SimpleGraph.pathGraph 4)ᶜ M)
        (skeletonCompose (SimpleGraph.pathGraph 4) N)) :=
    OpenDeriv.step pdr hpdr_mem hpdr
  have hM : skeletonCompose (SimpleGraph.pathGraph 4)ᶜ M = dualGraph P4Intro := by
    change SimpleGraph.FinVertexLabeledGraph.compose (SimpleGraph.pathGraph 4)ᶜ M =
      SimpleGraph.FinVertexLabeledGraph.dual atomDual
        (SimpleGraph.FinVertexLabeledGraph.compose (SimpleGraph.pathGraph 4)
          ![atomGraph litA, atomGraph litB, atomGraph litC, atomGraph litD])
    rw [SimpleGraph.FinVertexLabeledGraph.dual_compose]
    congr 1; funext i
    fin_cases i <;> simp [M, L, ← dual_atomGraph]
  have hN : skeletonCompose (SimpleGraph.pathGraph 4) N = P4Intro := by
    rw [P4Intro_def, P4Graph_def, skeletonCompose_def]
    congr 1; funext i; fin_cases i <;> rfl
  let eOut : GraphIso (parGraph (skeletonCompose (SimpleGraph.pathGraph 4)ᶜ M)
      (skeletonCompose (SimpleGraph.pathGraph 4) N)) (impGraph P4Intro P4Intro) :=
    SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hM, hN]; rfl)
  let d : Derivation GS unitGraph (impGraph P4Intro P4Intro) :=
    ((d1.isoLeft eUnit).comp d2).isoRight eOut
  refine ⟨d, ?_⟩
  have hd1 : d1.length = 4 := by
    change (OpenDeriv.compose (⊤ : SimpleGraph (Fin 4))
      (fun i ↦ OpenDeriv.step aidr haid (aidr_iff.mpr ⟨L i, rfl, rfl⟩))).length = 4
    rw [LinearLogic.OpenDeriv.length_compose]
    simp only [LinearLogic.OpenDeriv.length_step, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hd2 : d2.length = 1 := LinearLogic.OpenDeriv.length_step pdr hpdr_mem hpdr
  change (((d1.isoLeft eUnit).comp d2).isoRight eOut).length = 5
  rw [LinearLogic.OpenDeriv.length_isoRight, LinearLogic.OpenDeriv.length_comp,
    LinearLogic.OpenDeriv.length_isoLeft]
  change d1.length + d2.length = 5
  omega

/-- Base 3-vertex graph `b ⅋ (a ⊗ c)` used in Examples `ex:ssw` (`eq:exup2`) and `eg:proofA`. -/
@[expose] public def exUp2Base : Graph :=
  parGraph (atomGraph litB) (tensGraph (atomGraph litA) (atomGraph litC))

public theorem exUp2Base_def :
    exUp2Base = parGraph (atomGraph litB) (tensGraph (atomGraph litA) (atomGraph litC)) := rfl

@[simp] public theorem exUp2Base_card : exUp2Base.card = 3 := by
  change (SimpleGraph.FinVertexLabeledGraph.par (SimpleGraph.FinVertexLabeledGraph.single litB)
    (SimpleGraph.FinVertexLabeledGraph.tens (SimpleGraph.FinVertexLabeledGraph.single litA)
      (SimpleGraph.FinVertexLabeledGraph.single litC))).card = 3
  rw [SimpleGraph.FinVertexLabeledGraph.par_card, SimpleGraph.FinVertexLabeledGraph.tens_card,
    SimpleGraph.FinVertexLabeledGraph.single_card, SimpleGraph.FinVertexLabeledGraph.single_card,
    SimpleGraph.FinVertexLabeledGraph.single_card]

/-- Attachment set `{b, a}` (vertices `0, 1`) in `exUp2Base` for `eq:exup2`. -/
@[expose] public def exUp2Set : Set (Fin exUp2Base.card) :=
  {v | v.1 = 0 ∨ v.1 = 1}

public theorem exUp2Set_def : exUp2Set = {v : Fin exUp2Base.card | v.1 = 0 ∨ v.1 = 1} := rfl

/-- Left-hand graph of `eq:exup2`: `(b ⅋ (a ⊗ c)) ⊗ d` with edges `a-c, b-d, a-d, c-d`. -/
@[expose] public def exUp2Premise : Graph :=
  tensGraph exUp2Base (atomGraph litD)

public theorem exUp2Premise_def :
    exUp2Premise = tensGraph exUp2Base (atomGraph litD) := rfl

/-- Right-hand graph of `eq:exup2`: `(b ⅋ (a ⊗ c))[d]_{b, a}` with edges `a-c, b-d, a-d`. -/
@[expose] public def exUp2Concl : Graph :=
  contextPlug exUp2Base exUp2Set (atomGraph litD)

public theorem exUp2Concl_def :
    exUp2Concl = contextPlug exUp2Base exUp2Set (atomGraph litD) := rfl

/-- Example `ex:ssw` (`eq:exup`, `eq:exup2`): length-2 proof in `{i↓, ss↑}` of `eq:exup2`. -/
public theorem ex_ssw :
    ∃ d : Derivation {idr, ssur} unitGraph (impGraph exUp2Premise exUp2Concl), d.length = 2 := by
  have hS : exUp2Set ≠ Set.univ := by
    intro huniv
    have hmem : (⟨2, by simp [exUp2Base_card]⟩ : Fin exUp2Base.card) ∈ exUp2Set :=
      huniv ▸ Set.mem_univ _
    simp [exUp2Set_def] at hmem
  let d1 : Derivation {idr, ssur} unitGraph (parGraph (dualGraph exUp2Premise) exUp2Premise) :=
    OpenDeriv.step idr (by simp) (idr_iff.mpr ⟨exUp2Premise, rfl, rfl⟩)
  let d2 : Derivation {idr, ssur} exUp2Premise exUp2Concl :=
    OpenDeriv.step ssur (by simp)
      (ssur_iff.mpr ⟨exUp2Base, exUp2Set, atomGraph litD, hS, atomGraph_card_pos litD, rfl, rfl⟩)
  let d : Derivation {idr, ssur} unitGraph (impGraph exUp2Premise exUp2Concl) :=
    d1.comp ((OpenDeriv.id (dualGraph exUp2Premise)).par d2)
  refine ⟨d, ?_⟩
  change (d1.comp ((OpenDeriv.id (dualGraph exUp2Premise)).par d2)).length = 2
  rw [LinearLogic.OpenDeriv.length_comp, LinearLogic.OpenDeriv.length_par,
    LinearLogic.OpenDeriv.length_id]
  change (OpenDeriv.step idr _ _).length + (0 + (OpenDeriv.step ssur _ _).length) = 2
  rw [LinearLogic.OpenDeriv.length_step, LinearLogic.OpenDeriv.length_step]

private def plugParToPlugPlugIso (B X Y : Graph) (S : Set (Fin B.card)) :
    GraphIso (contextPlug B S (parGraph X Y))
      (contextPlug (contextPlug B S Y)
        {v | ∃ b ∈ S, finSumFinEquiv.symm v = .inl b} X) := by
  let S' : Set (Fin (contextPlug B S Y).card) := {v | ∃ b ∈ S, finSumFinEquiv.symm v = .inl b}
  let e1 := SimpleGraph.FinVertexLabeledGraph.plugIso B S (parGraph X Y)
  let eXY := SimpleGraph.FinVertexLabeledGraph.parIso X Y
  let eBY := SimpleGraph.FinVertexLabeledGraph.plugIso B S Y
  let eOut := SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug B S Y) S' X
  let R' : Set (Fin B.card ⊕ Fin Y.card) := {u | ∃ b ∈ S, u = .inl b}
  let eqv : (Fin B.card ⊕ (Fin X.card ⊕ Fin Y.card)) ≃ ((Fin B.card ⊕ Fin Y.card) ⊕ Fin X.card) :=
    { toFun := fun
        | .inl b => .inl (.inl b)
        | .inr (.inl x) => .inr x
        | .inr (.inr y) => .inl (.inr y)
      invFun := fun
        | .inl (.inl b) => .inl b
        | .inl (.inr y) => .inr (.inr y)
        | .inr x => .inr (.inl x)
      left_inv := fun u ↦ by rcases u with b | (x | y) <;> rfl
      right_inv := fun u ↦ by rcases u with (b | y) | x <;> rfl }
  let eMid : (B.toLabeledGraph.plug S (X.toLabeledGraph.par Y.toLabeledGraph)).Iso
      ((B.toLabeledGraph.plug S Y.toLabeledGraph).plug R' X.toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {u v} ↦ by
        rcases u with b₁ | (x₁ | y₁) <;> rcases v with b₂ | (x₂ | y₂) <;>
          simp [eqv, R', SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr, SimpleGraph.LabeledGraph.plug_adj_inr_inl,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr])
      (fun u ↦ by
        rcases u with b | (x | y) <;>
          simp [eqv, SimpleGraph.LabeledGraph.plug_label_inl,
            SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.par_label_inl,
            SimpleGraph.LabeledGraph.par_label_inr])
  have hR : ∀ u : Fin B.card ⊕ Fin Y.card, u ∈ R' ↔ eBY.symm u ∈ S' := fun u ↦ by
    change (∃ b ∈ S, u = .inl b) ↔ ∃ b ∈ S, finSumFinEquiv.symm (eBY.symm u) = .inl b
    rw [SimpleGraph.FinVertexLabeledGraph.plugIso_symm_apply, Equiv.symm_apply_apply]
  let eStep1 := SimpleGraph.LabeledGraph.Iso.plugCongr
    (SimpleGraph.LabeledGraph.Iso.refl B.toLabeledGraph) eXY (R := S) (R' := S) (fun _ ↦ Iff.rfl)
  let eStep3 := SimpleGraph.LabeledGraph.Iso.plugCongr eBY.symm
    (SimpleGraph.LabeledGraph.Iso.refl X.toLabeledGraph) hR
  exact e1.trans (eStep1.trans (eMid.trans (eStep3.trans eOut.symm)))

/-- Example `eg:proofA` (`eq:exup2`): length-3 proof in `{i↓, ss↓}` of `eq:exup2`. -/
public theorem eg_proofA :
    ∃ d : Derivation {idr, ssdr} unitGraph (impGraph exUp2Premise exUp2Concl), d.length = 3 := by
  let S' : Set (Fin exUp2Concl.card) :=
    {v | ∃ b ∈ exUp2Set, finSumFinEquiv.symm v = .inl b}
  have hS'ne : S'.Nonempty := by
    let b0 : Fin exUp2Base.card := ⟨0, by simp [exUp2Base_card]⟩
    exact ⟨finSumFinEquiv (.inl b0), b0, Or.inl rfl, Equiv.symm_apply_apply _ _⟩
  let d1 : Derivation {idr, ssdr} unitGraph (parGraph (dualGraph exUp2Base) exUp2Base) :=
    OpenDeriv.step idr (by simp) (idr_iff.mpr ⟨exUp2Base, rfl, rfl⟩)
  let d2 : Derivation {idr, ssdr} unitGraph
      (parGraph (atomGraph (atomDual litD)) (atomGraph litD)) :=
    OpenDeriv.step idr (by simp) (idr_iff.mpr ⟨atomGraph litD, rfl, by rw [dual_atomGraph]⟩)
  let d2plug : Derivation {idr, ssdr} exUp2Base
      (contextPlug exUp2Base exUp2Set
        (parGraph (atomGraph (atomDual litD)) (atomGraph litD))) :=
    (d2.plug exUp2Base exUp2Set).isoLeft
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty exUp2Base exUp2Set).symm
  let d3 : Derivation {idr, ssdr}
      (contextPlug exUp2Concl S' (atomGraph (atomDual litD)))
      (parGraph exUp2Concl (atomGraph (atomDual litD))) :=
    OpenDeriv.step ssdr (by simp)
      (ssdr_iff.mpr ⟨exUp2Concl, S', atomGraph (atomDual litD), hS'ne,
        atomGraph_card_pos (atomDual litD), rfl, rfl⟩)
  let ePlug : GraphIso
      (contextPlug exUp2Base exUp2Set (parGraph (atomGraph (atomDual litD)) (atomGraph litD)))
      (contextPlug exUp2Concl S' (atomGraph (atomDual litD))) :=
    plugParToPlugPlugIso exUp2Base (atomGraph (atomDual litD)) (atomGraph litD) exUp2Set
  let dRight : Derivation {idr, ssdr} exUp2Base
      (parGraph exUp2Concl (atomGraph (atomDual litD))) :=
    (d2plug.isoRight ePlug).comp d3
  have hOutEq : parGraph (parGraph (dualGraph exUp2Base) (atomGraph (atomDual litD))) exUp2Concl =
      impGraph exUp2Premise exUp2Concl := by
    change parGraph (parGraph (dualGraph exUp2Base) (atomGraph (atomDual litD))) exUp2Concl =
      parGraph ((exUp2Base.tens (atomGraph litD)).dual atomDual) exUp2Concl
    rw [SimpleGraph.FinVertexLabeledGraph.dual_tens, ← dual_atomGraph]
  let eOut : GraphIso (parGraph (dualGraph exUp2Base)
      (parGraph exUp2Concl (atomGraph (atomDual litD))))
      (impGraph exUp2Premise exUp2Concl) :=
    ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
      SimpleGraph.FinVertexLabeledGraph.Iso.parComm).trans
      SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hOutEq)
  let d : Derivation {idr, ssdr} unitGraph (impGraph exUp2Premise exUp2Concl) :=
    (d1.comp ((OpenDeriv.id (dualGraph exUp2Base)).par dRight)).isoRight eOut
  refine ⟨d, ?_⟩
  have hd1 : d1.length = 1 := LinearLogic.OpenDeriv.length_step _ _ _
  have hd2 : d2.length = 1 := LinearLogic.OpenDeriv.length_step _ _ _
  have hd3 : d3.length = 1 := LinearLogic.OpenDeriv.length_step _ _ _
  have hd2p : d2plug.length = 1 := by
    change ((d2.plug exUp2Base exUp2Set).isoLeft _).length = 1
    rw [LinearLogic.OpenDeriv.length_isoLeft, LinearLogic.OpenDeriv.length_plug]
    exact hd2
  have hdR : dRight.length = 2 := by
    change ((d2plug.isoRight ePlug).comp d3).length = 2
    rw [LinearLogic.OpenDeriv.length_comp, LinearLogic.OpenDeriv.length_isoRight]
    change d2plug.length + d3.length = 2
    omega
  change ((d1.comp ((OpenDeriv.id (dualGraph exUp2Base)).par dRight)).isoRight eOut).length = 3
  rw [LinearLogic.OpenDeriv.length_isoRight, LinearLogic.OpenDeriv.length_comp,
    LinearLogic.OpenDeriv.length_par, LinearLogic.OpenDeriv.length_id]
  change d1.length + (0 + dRight.length) = 3
  omega

end

end Papers.arxiv_2012_01102
