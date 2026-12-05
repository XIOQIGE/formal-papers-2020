module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Miquel, "Implicative algebras II:
   completeness w.r.t. Set-based triposes", arXiv:2011.09085v1, https://arxiv.org/abs/2011.09085v1.
   Original paper copyright (c) 2020 Alexandre Miquel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.ImplicativeAlgebra.ImplicativeTripos
public import Papers.arxiv_2011_09085.AtomsAndStructure
public import Papers.arxiv_2011_09085.QuantifierProps

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Extracted Implicative Algebra: Universal Quantification, Implication, and Separator

Formalizes Sections 3.4–3.6 of Alexandre Miquel, *Implicative algebras II: completeness w.r.t.
Set-based triposes* (`arXiv:2011.09085v1`, `impalg.tex` lines 257–545), under standard Lean axioms.

## Main declarations

- **Universal quantification in `ImpCarrier` (`impalg.tex`, §3.4, lines 257–311)**:
  `quantA0`, `quantA`, `cdecode_unitCode_iInf`.
- **Implication in `ImpCarrier` (`impalg.tex`, §3.5, lines 313–461)**:
  `impTech`, `impA0`, `impA`.
- **Extracted separator `S ⊆ A`, entailment characterization, and classicality
  (`impalg.tex`, §3.6, lines 463–545)**:
  `extractedSeparator`, `extractedSeparator_def`, `mem_extractedSeparator_iff`,
  `mem_extractedSeparator_iff_phi_mem_pseudoFilter`, `extractedSeparator_eq_preimage_pseudoFilter`,
  `isSeparator_extractedSeparator`, `instIsSeparatorExtractedSeparator`, `characSeparA`,
  `isClassicalSeparator_extractedSeparator`,
  `instIsClassicalSeparatorExtractedSeparator`.
-/

public section

namespace Papers.arxiv_2011_09085

universe u

open CategoryTheory Opposite ImplicativeAlgebra

/-! ### Universal Quantification in `ImpCarrier` -/

section QuantA

variable {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P] {Sigma : Type u}
  {tr : P.obj (op Sigma)}

/-- Universal quantification code property for `sInf` over `Set (ImpCarrier htr)`:
`⟪⋀ A⟫_{A ∈ P(A)} = ∀_{e'₂}(⟪e'₁⟫_{E'})`. -/
theorem quantA0 (htr : SetTripos.IsGenericPredicate P tr) :
    cdecode htr (fun A : Set (ImpCarrier htr) ↦ sInf A) =
      SetTripos.forallMap P (memSnd (Sigma := ImpCarrier htr)) (cdecode htr memFst) := by
  have hfib : (fun A : Set (ImpCarrier htr) ↦ dbigwedge htr (phi htr '' A)) =
      fun A : Set (ImpCarrier htr) ↦
        dbigwedge htr ((phi htr ∘ memFst (Sigma := ImpCarrier htr)) '' (memSnd ⁻¹' {A})) := by
    ext A
    congr 1
    ext ξ
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨(a, A), ha⟩, by simp, congrArg (phi htr) (memFst_mk a A ha)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨memFst z, (hz : memSnd z = A) ▸ memFst_mem_memSnd z, rfl⟩
  calc cdecode htr (fun A : Set (ImpCarrier htr) ↦ sInf A)
    _ = decode P tr (fun A : Set (ImpCarrier htr) ↦ phi htr (sInf A)) :=
          (decode_phi_fun htr _).symm
    _ = decode P tr (fun A : Set (ImpCarrier htr) ↦ dbigwedge htr (tphi0 htr (sInf A))) := by
          simp_rw [phi_apply]
    _ = decode P tr (fun A : Set (ImpCarrier htr) ↦ dbigwedge htr (⋃₀ (tphi0 htr '' A))) := by
          simp_rw [tphi0_sInf_sUnion]
    _ = decode P tr
          ((fun S : Set (Set Sigma) ↦ dbigwedge htr (⋃₀ S)) ∘ Set.image (tphi0 htr)) := rfl
    _ = SetTripos.reindex P (Set.image (tphi0 htr))
          (decode P tr (fun S : Set (Set Sigma) ↦ dbigwedge htr (⋃₀ S))) :=
          decode_comp P tr (Set.image (tphi0 htr)) _
    _ = SetTripos.reindex P (Set.image (tphi0 htr))
          (decode P tr (fun S : Set (Set Sigma) ↦ dbigwedge htr (dbigwedge htr '' S))) := by
          rw [mergeQuantSigma_dbigwedge htr]
    _ = decode P tr
          ((fun S : Set (Set Sigma) ↦ dbigwedge htr (dbigwedge htr '' S)) ∘
            Set.image (tphi0 htr)) :=
          (decode_comp P tr (Set.image (tphi0 htr)) _).symm
    _ = decode P tr (fun A : Set (ImpCarrier htr) ↦ dbigwedge htr (phi htr '' A)) := by
          congr 1
          ext A
          change dbigwedge htr (dbigwedge htr '' (tphi0 htr '' A)) = dbigwedge htr (phi htr '' A)
          rw [Set.image_image]
          simp_rw [← phi_apply]
    _ = decode P tr (fun A : Set (ImpCarrier htr) ↦
          dbigwedge htr ((phi htr ∘ memFst (Sigma := ImpCarrier htr)) '' (memSnd ⁻¹' {A}))) := by
          rw [hfib]
    _ = SetTripos.forallMap P (memSnd (Sigma := ImpCarrier htr))
          (decode P tr (phi htr ∘ memFst (Sigma := ImpCarrier htr))) :=
          decode_dbigwedge_fiber htr (phi htr ∘ memFst) memSnd
    _ = SetTripos.forallMap P (memSnd (Sigma := ImpCarrier htr)) (cdecode htr memFst) := by
          rw [decode_phi_comp]

/-- Infinitary meet `sInf` on `ImpCarrier htr` codes universal quantification along any map
`f : X → Y`: `⟪⋀ {a_x : x ∈ f⁻¹(y)}⟫_{y ∈ Y} = ∀_f(⟪a⟫_X)`. -/
theorem quantA {X Y : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (a : X → ImpCarrier htr) (f : X → Y) :
    cdecode htr (fun y ↦ sInf (a '' (f ⁻¹' {y}))) = SetTripos.forallMap P f (cdecode htr a) := by
  let h : Y → Set (ImpCarrier htr) := fun y ↦ a '' (f ⁻¹' {y})
  let G : Type u := {p : ImpCarrier htr × Y // ∃ x : X, a x = p.1 ∧ f x = p.2}
  let g : G → Y := fun z ↦ z.1.2
  let g' : G → MemRel (ImpCarrier htr) := fun z ↦
    ⟨(z.1.1, h z.1.2), by obtain ⟨x, hxa, hxf⟩ := z.2; exact ⟨x, hxf, hxa⟩⟩
  have hpb : IsPullback (TypeCat.ofHom g) (TypeCat.ofHom g')
      (TypeCat.ofHom h) (TypeCat.ofHom (memSnd (Sigma := ImpCarrier htr))) := by
    rw [Limits.Types.isPullback_iff]
    refine ⟨by ext z; simp [g, g'], fun z₁ z₂ ⟨hg, hg'⟩ ↦ ?_, fun y e hye ↦ ?_⟩
    · have hf : memFst (g' z₁) = memFst (g' z₂) := congrArg memFst hg'
      simp only [g', memFst_mk] at hf
      exact Subtype.ext (Prod.ext hf hg)
    · change h y = memSnd e at hye
      have hmem : memFst e ∈ h y := hye ▸ memFst_mem_memSnd e
      obtain ⟨x, hxf, hxa⟩ := hmem
      refine ⟨⟨(memFst e, y), ⟨x, hxa, hxf⟩⟩, rfl, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (memFst e, h y).1 = e.1.1
        rw [memFst_def]
      · change (memFst e, h y).2 = e.1.2
        rw [hye, memSnd_def]
  let q : X → G := fun x ↦ ⟨(a x, f x), ⟨x, rfl, rfl⟩⟩
  have hq : Function.Surjective q := by
    rintro ⟨⟨α, y⟩, ⟨x, hxa, hxf⟩⟩
    exact ⟨x, Subtype.ext (Prod.ext hxa hxf)⟩
  have hgq : g ∘ q = f := rfl
  have heq : memFst ∘ (g' ∘ q) = a := by ext x; simp [g', q]
  calc cdecode htr (fun y ↦ sInf (a '' (f ⁻¹' {y})))
    _ = cdecode htr ((fun A : Set (ImpCarrier htr) ↦ sInf A) ∘ h) := rfl
    _ = SetTripos.reindex P h (cdecode htr (fun A : Set (ImpCarrier htr) ↦ sInf A)) :=
          cdecode_comp htr h _
    _ = SetTripos.reindex P h
          (SetTripos.forallMap P (memSnd (Sigma := ImpCarrier htr)) (cdecode htr memFst)) := by
          rw [quantA0 htr]
    _ = SetTripos.forallMap P g (SetTripos.reindex P g' (cdecode htr memFst)) :=
          (SetTripos.forallMap_reindex_of_isPullback P g g' h memSnd hpb
            (cdecode htr memFst)).symm
    _ = SetTripos.forallMap P g (SetTripos.forallMap P q
          (SetTripos.reindex P q (SetTripos.reindex P g' (cdecode htr memFst)))) := by
          rw [(simplAdj_surjective P hq).2]
    _ = SetTripos.forallMap P (g ∘ q) (SetTripos.reindex P (g' ∘ q) (cdecode htr memFst)) := by
          rw [SetTripos.forallMap_comp, SetTripos.reindex_comp]
    _ = SetTripos.forallMap P f (cdecode htr (memFst ∘ (g' ∘ q))) := by
          rw [hgq, cdecode_comp]
    _ = SetTripos.forallMap P f (cdecode htr a) := by rw [heq]

/-- Specializing `quantA` to `termMap X : X → 1` identifies `⟪⨅ x : X, a x⟫_{_ ∈ 1}` with
`∀_{1_X}(⟪a⟫_X)`. -/
theorem cdecode_unitCode_iInf {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (a : X → ImpCarrier htr) :
    cdecode htr (unitCode (⨅ x : X, a x)) = SetTripos.forallMap P (termMap X) (cdecode htr a) := by
  have hfib : (fun y : PUnit.{u + 1} ↦ sInf (a '' (termMap X ⁻¹' {y}))) =
      unitCode (⨅ x : X, a x) := by
    funext ⟨⟩
    rw [unitCode_apply, iInf]
    exact congrArg sInf (by ext α; simp)
  rw [← hfib, quantA htr a (termMap X)]

end QuantA

/-! ### Implication in `ImpCarrier` -/

section ImpA

variable {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P] {Sigma : Type u}
  {tr : P.obj (op Sigma)}

/-- Technical lemma absorbing upward closure in the antecedent set for implication codes:
`⟦ḋ⋀ {(ḋ⋀ s') ḋ→ ξ : s' ∈ s^⊆, ξ ∈ t}⟧ = ⟦ḋ⋀ {(ḋ⋀ s) ḋ→ ξ : ξ ∈ t}⟧` on `Set Sigma × Set Sigma`. -/
theorem impTech (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (fun p : Set Sigma × Set Sigma ↦
        dbigwedge htr {ζ : Sigma | ∃ s' ∈ supsetSet p.1, ∃ ξ ∈ p.2,
          dimp htr (dbigwedge htr s') ξ = ζ}) =
      decode P tr (fun p : Set Sigma × Set Sigma ↦
        dbigwedge htr (dimp htr (dbigwedge htr p.1) '' p.2)) := by
  let G : Type u :=
    {q : Set Sigma × Set Sigma × Set Sigma × Sigma // q.1 ⊆ q.2.2.1 ∧ q.2.2.2 ∈ q.2.1}
  let g₁ : G → Set Sigma := fun z ↦ z.1.1
  let g₂ : G → Set Sigma := fun z ↦ z.1.2.1
  let g₃ : G → Set Sigma := fun z ↦ z.1.2.2.1
  let g₄ : G → Sigma := fun z ↦ z.1.2.2.2
  let g : G → G := fun z ↦ ⟨(z.1.1, z.1.2.1, z.1.1, z.1.2.2.2), ⟨Set.Subset.rfl, z.2.2⟩⟩
  have hfib₁ :
      (fun p : Set Sigma × Set Sigma ↦
        dbigwedge htr {ζ : Sigma | ∃ s' ∈ supsetSet p.1, ∃ ξ ∈ p.2,
          dimp htr (dbigwedge htr s') ξ = ζ}) =
      fun p ↦ dbigwedge htr
        ((fun z : G ↦ dimp htr (dbigwedge htr (g₃ z)) (g₄ z)) '' (prodPair g₁ g₂ ⁻¹' {p})) := by
    ext ⟨s, t⟩
    congr 1
    ext ζ
    refine ⟨?_, ?_⟩
    · rintro ⟨s', hs', ξ, hξ, rfl⟩
      rw [mem_supsetSet_iff] at hs'
      exact ⟨⟨(s, t, s', ξ), ⟨hs', hξ⟩⟩, by simp [g₁, g₂], rfl⟩
    · rintro ⟨z, hz, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, prodPair_apply, Prod.mk.injEq] at hz
      exact ⟨g₃ z, mem_supsetSet_iff.mpr (hz.1 ▸ z.2.1), g₄ z, hz.2 ▸ z.2.2, rfl⟩
  have hfib₂ :
      (fun p : Set Sigma × Set Sigma ↦
        dbigwedge htr (dimp htr (dbigwedge htr p.1) '' p.2)) =
      fun p ↦ dbigwedge htr
        ((fun z : G ↦ dimp htr (dbigwedge htr (g₁ z)) (g₄ z)) '' (prodPair g₁ g₂ ⁻¹' {p})) := by
    ext ⟨s, t⟩
    congr 1
    ext ζ
    refine ⟨?_, ?_⟩
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨⟨(s, t, s, ξ), ⟨Set.Subset.rfl, hξ⟩⟩, by simp [g₁, g₂], rfl⟩
    · rintro ⟨z, hz, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, prodPair_apply, Prod.mk.injEq] at hz
      exact ⟨g₄ z, hz.2 ▸ z.2.2, congrArg (fun u ↦ dimp htr (dbigwedge htr u) (g₄ z)) hz.1.symm⟩
  have hlhs :
      decode P tr (fun p : Set Sigma × Set Sigma ↦
        dbigwedge htr {ζ : Sigma | ∃ s' ∈ supsetSet p.1, ∃ ξ ∈ p.2,
          dimp htr (dbigwedge htr s') ξ = ζ}) =
      SetTripos.forallMap P (prodPair g₁ g₂)
        (decode P tr (dbigwedge htr ∘ g₃) ⇨ decode P tr g₄) := by
    rw [hfib₁, decode_dbigwedge_fiber, decode_dimp]; rfl
  have hrhs :
      decode P tr (fun p : Set Sigma × Set Sigma ↦
        dbigwedge htr (dimp htr (dbigwedge htr p.1) '' p.2)) =
      SetTripos.forallMap P (prodPair g₁ g₂)
        (decode P tr (dbigwedge htr ∘ g₁) ⇨ decode P tr g₄) := by
    rw [hfib₂, decode_dbigwedge_fiber, decode_dimp]; rfl
  rw [hlhs, hrhs]
  refine le_antisymm ?_ ?_
  · have hre : SetTripos.reindex P g (decode P tr (dbigwedge htr ∘ g₃) ⇨ decode P tr g₄) =
        decode P tr (dbigwedge htr ∘ g₁) ⇨ decode P tr g₄ := by
      have hg₃ : (dbigwedge htr ∘ g₃) ∘ g = dbigwedge htr ∘ g₁ := rfl
      have hg₄ : g₄ ∘ g = g₄ := rfl
      rw [map_himp, ← decode_comp, ← decode_comp, hg₃, hg₄]
    have hadj : decode P tr (dbigwedge htr ∘ g₃) ⇨ decode P tr g₄ ≤
        SetTripos.forallMap P g (decode P tr (dbigwedge htr ∘ g₁) ⇨ decode P tr g₄) :=
      (SetTripos.le_forallMap_iff P g).mpr (le_of_eq hre)
    have hcomp : prodPair g₁ g₂ ∘ g = prodPair g₁ g₂ :=
      funext fun z ↦ by simp only [Function.comp_apply, prodPair_apply]; rfl
    calc SetTripos.forallMap P (prodPair g₁ g₂)
          (decode P tr (dbigwedge htr ∘ g₃) ⇨ decode P tr g₄)
      _ ≤ SetTripos.forallMap P (prodPair g₁ g₂)
            (SetTripos.forallMap P g (decode P tr (dbigwedge htr ∘ g₁) ⇨ decode P tr g₄)) :=
            (SetTripos.forallMap P (prodPair g₁ g₂)).monotone hadj
      _ = SetTripos.forallMap P (prodPair g₁ g₂ ∘ g)
            (decode P tr (dbigwedge htr ∘ g₁) ⇨ decode P tr g₄) :=
            (SetTripos.forallMap_comp P g (prodPair g₁ g₂) _).symm
      _ = SetTripos.forallMap P (prodPair g₁ g₂)
            (decode P tr (dbigwedge htr ∘ g₁) ⇨ decode P tr g₄) := by rw [hcomp]
  · have hanti : decode P tr (dbigwedge htr ∘ g₃) ≤ decode P tr (dbigwedge htr ∘ g₁) :=
      subQuantSigma_family_dbigwedge htr g₁ g₃ fun z ↦ z.2.1
    exact (SetTripos.forallMap P (prodPair g₁ g₂)).monotone (himp_le_himp_right hanti)

/-- Implication in `ImpCarrier` decodes to Heyting implication on `ImpCarrier × ImpCarrier`:
`⟪a → b⟫_{(a, b) ∈ A²} = ⟪π⟫_{A²} ⇨ ⟪π'⟫_{A²}`. -/
theorem impA0 (htr : SetTripos.IsGenericPredicate P tr) :
    cdecode htr (fun p : ImpCarrier htr × ImpCarrier htr ↦ ImplicativeStructure.imp p.1 p.2) =
      cdecode htr Prod.fst ⇨ cdecode htr Prod.snd := by
  let tphiPair : ImpCarrier htr × ImpCarrier htr → Set Sigma × Set Sigma :=
    Prod.map (tphi0 htr) (tphi0 htr)
  have hc₁ : (fun p : ImpCarrier htr × ImpCarrier htr ↦
      dbigwedge htr {ζ : Sigma | ∃ s' ∈ supsetSet (tphi0 htr p.1), ∃ ξ ∈ tphi0 htr p.2,
        dimp htr (dbigwedge htr s') ξ = ζ}) =
      (fun q : Set Sigma × Set Sigma ↦
        dbigwedge htr {ζ : Sigma | ∃ s' ∈ supsetSet q.1, ∃ ξ ∈ q.2,
          dimp htr (dbigwedge htr s') ξ = ζ}) ∘ tphiPair := rfl
  have hc₂ : (fun q : Set Sigma × Set Sigma ↦
      dimp htr (dbigwedge htr q.1) (dbigwedge htr q.2)) ∘ tphiPair =
      fun p : ImpCarrier htr × ImpCarrier htr ↦ dimp htr (phi htr p.1) (phi htr p.2) := by
    ext p; simp [tphiPair]
  calc cdecode htr (fun p : ImpCarrier htr × ImpCarrier htr ↦ ImplicativeStructure.imp p.1 p.2)
    _ = decode P tr (fun p : ImpCarrier htr × ImpCarrier htr ↦
          phi htr (ImplicativeStructure.imp p.1 p.2)) :=
          (decode_phi_fun htr _).symm
    _ = decode P tr (fun p : ImpCarrier htr × ImpCarrier htr ↦
          dbigwedge htr {ζ : Sigma | ∃ s' ∈ supsetSet (tphi0 htr p.1), ∃ ξ ∈ tphi0 htr p.2,
            dimp htr (dbigwedge htr s') ξ = ζ}) := by
          congr 1; ext p; exact phi_imp htr p.1 p.2
    _ = SetTripos.reindex P tphiPair (decode P tr (fun q : Set Sigma × Set Sigma ↦
          dbigwedge htr {ζ : Sigma | ∃ s' ∈ supsetSet q.1, ∃ ξ ∈ q.2,
            dimp htr (dbigwedge htr s') ξ = ζ})) := by
          rw [hc₁, decode_comp]
    _ = SetTripos.reindex P tphiPair (decode P tr (fun q : Set Sigma × Set Sigma ↦
          dbigwedge htr (dimp htr (dbigwedge htr q.1) '' q.2))) := by
          rw [impTech htr]
    _ = SetTripos.reindex P tphiPair (decode P tr (fun q : Set Sigma × Set Sigma ↦
          dimp htr (dbigwedge htr q.1) (dbigwedge htr q.2))) := by
          congr 1
          exact distrForallImp_family htr (fun q : Set Sigma × Set Sigma ↦ dbigwedge htr q.1)
            Prod.snd
    _ = decode P tr (fun p : ImpCarrier htr × ImpCarrier htr ↦
          dimp htr (phi htr p.1) (phi htr p.2)) := by
          rw [← decode_comp, hc₂]
    _ = decode P tr (phi htr ∘ Prod.fst) ⇨ decode P tr (phi htr ∘ Prod.snd) :=
          decode_dimp htr (phi htr ∘ Prod.fst) (phi htr ∘ Prod.snd)
    _ = cdecode htr Prod.fst ⇨ cdecode htr Prod.snd := by
          rw [decode_phi_comp, decode_phi_comp]

/-- Pointwise implication in `ImpCarrier` codes Heyting implication on every fiber `X`:
`⟪a_x → b_x⟫_{x ∈ X} = ⟪a⟫_X ⇨ ⟪b⟫_X`. -/
@[simp]
theorem impA {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (a b : X → ImpCarrier htr) :
    cdecode htr (fun x ↦ ImplicativeStructure.imp (a x) (b x)) =
      cdecode htr a ⇨ cdecode htr b := by
  have hpair : (fun x ↦ ImplicativeStructure.imp (a x) (b x)) =
      (fun p : ImpCarrier htr × ImpCarrier htr ↦ ImplicativeStructure.imp p.1 p.2) ∘
        prodPair a b := by ext x; simp
  calc cdecode htr (fun x ↦ ImplicativeStructure.imp (a x) (b x))
    _ = cdecode htr ((fun p : ImpCarrier htr × ImpCarrier htr ↦
          ImplicativeStructure.imp p.1 p.2) ∘ prodPair a b) := by rw [hpair]
    _ = SetTripos.reindex P (prodPair a b) (cdecode htr
          (fun p : ImpCarrier htr × ImpCarrier htr ↦ ImplicativeStructure.imp p.1 p.2)) :=
          cdecode_comp htr (prodPair a b) _
    _ = SetTripos.reindex P (prodPair a b) (cdecode htr Prod.fst ⇨ cdecode htr Prod.snd) := by
          rw [impA0 htr]
    _ = SetTripos.reindex P (prodPair a b) (cdecode htr Prod.fst) ⇨
          SetTripos.reindex P (prodPair a b) (cdecode htr Prod.snd) :=
          map_himp (SetTripos.reindex P (prodPair a b)) _ _
    _ = cdecode htr (Prod.fst ∘ prodPair a b) ⇨ cdecode htr (Prod.snd ∘ prodPair a b) := by
          rw [← cdecode_comp, ← cdecode_comp]
    _ = cdecode htr a ⇨ cdecode htr b := by rw [fst_comp_prodPair, snd_comp_prodPair]

end ImpA

/-! ### Extracted Separator, Entailment Characterization, and Classicality -/

section Separator

variable {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P] {Sigma : Type u}
  {tr : P.obj (op Sigma)}

/-- The extracted separator `S := {a ∈ A : ⟪a⟫_{_ ∈ 1} = ⊤_1} ⊆ ImpCarrier htr`. -/
def extractedSeparator (htr : SetTripos.IsGenericPredicate P tr) : Set (ImpCarrier htr) :=
  {a : ImpCarrier htr | cdecode htr (unitCode a) = ⊤}

/-- Definitional unfolding of `extractedSeparator`. -/
theorem extractedSeparator_def (htr : SetTripos.IsGenericPredicate P tr) :
    extractedSeparator htr = {a : ImpCarrier htr | cdecode htr (unitCode a) = ⊤} := by rfl

/-- Membership in `extractedSeparator htr`. -/
@[simp, grind =]
theorem mem_extractedSeparator_iff {htr : SetTripos.IsGenericPredicate P tr}
    {a : ImpCarrier htr} : a ∈ extractedSeparator htr ↔ cdecode htr (unitCode a) = ⊤ := by rfl

/-- `a ∈ extractedSeparator htr` holds if and only if `phi htr a ∈ pseudoFilter P tr`. -/
theorem mem_extractedSeparator_iff_phi_mem_pseudoFilter
    {htr : SetTripos.IsGenericPredicate P tr} {a : ImpCarrier htr} :
    a ∈ extractedSeparator htr ↔ phi htr a ∈ pseudoFilter P tr := by
  rw [mem_extractedSeparator_iff, mem_pseudoFilter_iff, decode_unitCode_phi]

/-- `extractedSeparator htr` is the preimage `phi htr ⁻¹' pseudoFilter P tr`. -/
theorem extractedSeparator_eq_preimage_pseudoFilter (htr : SetTripos.IsGenericPredicate P tr) :
    extractedSeparator htr = phi htr ⁻¹' pseudoFilter P tr := by
  ext a
  exact mem_extractedSeparator_iff_phi_mem_pseudoFilter

private theorem cdecode_iInf_fiber {Y : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (g : Y → ImpCarrier htr → ImpCarrier htr) :
    cdecode htr (fun y ↦ ⨅ a : ImpCarrier htr, g y a) =
      SetTripos.forallMap P (Prod.fst : Y × ImpCarrier htr → Y)
        (cdecode htr (fun p : Y × ImpCarrier htr ↦ g p.1 p.2)) := by
  have hfib : (fun y ↦ ⨅ a : ImpCarrier htr, g y a) =
      fun y ↦ sInf ((fun p : Y × ImpCarrier htr ↦ g p.1 p.2) '' (Prod.fst ⁻¹' {y})) := by
    funext y
    rw [iInf]
    exact congrArg sInf (by ext x; simp)
  rw [hfib, quantA htr (fun p : Y × ImpCarrier htr ↦ g p.1 p.2) Prod.fst]

/-- Upward closure of `extractedSeparator htr`. -/
theorem extractedSeparator_upper (htr : SetTripos.IsGenericPredicate P tr) :
    IsUpperSet (extractedSeparator htr) := by
  intro a b hab ha
  rw [mem_extractedSeparator_iff] at ha ⊢
  have hsub : ∀ _ : PUnit.{u + 1}, tphi0 htr b ⊆ tphi0 htr a := fun _ ↦ tphi0_anti hab
  have hle : cdecode htr (unitCode a) ≤ cdecode htr (unitCode b) := by
    have hcomp_a : dbigwedge htr ∘ (fun _ : PUnit.{u + 1} ↦ tphi0 htr a) =
        unitCode (phi htr a) := by
      ext ⟨⟩; simp
    have hcomp_b : dbigwedge htr ∘ (fun _ : PUnit.{u + 1} ↦ tphi0 htr b) =
        unitCode (phi htr b) := by
      ext ⟨⟩; simp
    rw [← decode_unitCode_phi, ← decode_unitCode_phi, ← hcomp_a, ← hcomp_b]
    exact subQuantSigma_family_dbigwedge htr (fun _ ↦ tphi0 htr b) (fun _ ↦ tphi0 htr a) hsub
  exact top_unique (ha ▸ hle)

/-- Membership of `ImplicativeStructure.kComb (ImpCarrier htr)` in `extractedSeparator htr`. -/
theorem kComb_mem_extractedSeparator (htr : SetTripos.IsGenericPredicate P tr) :
    ImplicativeStructure.kComb (ImpCarrier htr) ∈ extractedSeparator htr := by
  rw [mem_extractedSeparator_iff, ImplicativeStructure.kComb_def]
  have h1 : cdecode htr (unitCode (⨅ (a : ImpCarrier htr) (b : ImpCarrier htr),
      ImplicativeStructure.imp a (ImplicativeStructure.imp b a))) =
      SetTripos.forallMap P (Prod.fst : PUnit.{u + 1} × ImpCarrier htr → PUnit.{u + 1})
        (SetTripos.forallMap P
          (Prod.fst : (PUnit.{u + 1} × ImpCarrier htr) × ImpCarrier htr →
            PUnit.{u + 1} × ImpCarrier htr)
          (cdecode htr (fun p : (PUnit.{u + 1} × ImpCarrier htr) × ImpCarrier htr ↦
            ImplicativeStructure.imp p.1.2 (ImplicativeStructure.imp p.2 p.1.2)))) := by
    rw [unitCode_def, cdecode_iInf_fiber (Y := PUnit.{u + 1}) htr
      (fun _ a ↦ ⨅ b : ImpCarrier htr,
        ImplicativeStructure.imp a (ImplicativeStructure.imp b a))]
    rw [cdecode_iInf_fiber (Y := PUnit.{u + 1} × ImpCarrier htr) htr
      (fun p b ↦ ImplicativeStructure.imp p.2 (ImplicativeStructure.imp b p.2))]
  have h2 : cdecode htr (fun p : (PUnit.{u + 1} × ImpCarrier htr) × ImpCarrier htr ↦
      ImplicativeStructure.imp p.1.2 (ImplicativeStructure.imp p.2 p.1.2)) = ⊤ := by
    rw [impA htr, impA htr, eq_top_iff, le_himp_iff, top_inf_eq, le_himp_iff]
    exact inf_le_left
  rw [h1, h2, SetTripos.forallMap_top, SetTripos.forallMap_top]

/-- Membership of `ImplicativeStructure.sComb (ImpCarrier htr)` in `extractedSeparator htr`. -/
theorem sComb_mem_extractedSeparator (htr : SetTripos.IsGenericPredicate P tr) :
    ImplicativeStructure.sComb (ImpCarrier htr) ∈ extractedSeparator htr := by
  rw [mem_extractedSeparator_iff, ImplicativeStructure.sComb_def]
  let Y₁ := PUnit.{u + 1} × ImpCarrier htr
  let Y₂ := Y₁ × ImpCarrier htr
  let Y₃ := Y₂ × ImpCarrier htr
  have h1 : cdecode htr (unitCode (⨅ (a : ImpCarrier htr) (b : ImpCarrier htr)
      (c : ImpCarrier htr),
      ImplicativeStructure.imp (ImplicativeStructure.imp a (ImplicativeStructure.imp b c))
        (ImplicativeStructure.imp (ImplicativeStructure.imp a b)
          (ImplicativeStructure.imp a c)))) =
      SetTripos.forallMap P (Prod.fst : Y₁ → PUnit.{u + 1})
        (SetTripos.forallMap P (Prod.fst : Y₂ → Y₁)
          (SetTripos.forallMap P (Prod.fst : Y₃ → Y₂)
            (cdecode htr (fun p : Y₃ ↦
              ImplicativeStructure.imp
                (ImplicativeStructure.imp p.1.1.2 (ImplicativeStructure.imp p.1.2 p.2))
                (ImplicativeStructure.imp (ImplicativeStructure.imp p.1.1.2 p.1.2)
                  (ImplicativeStructure.imp p.1.1.2 p.2)))))) := by
    rw [unitCode_def, cdecode_iInf_fiber (Y := PUnit.{u + 1}) htr
      (fun _ a ↦ ⨅ (b : ImpCarrier htr) (c : ImpCarrier htr),
        ImplicativeStructure.imp (ImplicativeStructure.imp a (ImplicativeStructure.imp b c))
          (ImplicativeStructure.imp (ImplicativeStructure.imp a b)
            (ImplicativeStructure.imp a c)))]
    rw [cdecode_iInf_fiber (Y := Y₁) htr
      (fun p b ↦ ⨅ c : ImpCarrier htr,
        ImplicativeStructure.imp (ImplicativeStructure.imp p.2 (ImplicativeStructure.imp b c))
          (ImplicativeStructure.imp (ImplicativeStructure.imp p.2 b)
            (ImplicativeStructure.imp p.2 c)))]
    rw [cdecode_iInf_fiber (Y := Y₂) htr
      (fun p c ↦ ImplicativeStructure.imp
        (ImplicativeStructure.imp p.1.2 (ImplicativeStructure.imp p.2 c))
        (ImplicativeStructure.imp (ImplicativeStructure.imp p.1.2 p.2)
          (ImplicativeStructure.imp p.1.2 c)))]
  have h2 : cdecode htr (fun p : Y₃ ↦
      ImplicativeStructure.imp
        (ImplicativeStructure.imp p.1.1.2 (ImplicativeStructure.imp p.1.2 p.2))
        (ImplicativeStructure.imp (ImplicativeStructure.imp p.1.1.2 p.1.2)
          (ImplicativeStructure.imp p.1.1.2 p.2))) = ⊤ := by
    simp only [impA htr]
    rw [eq_top_iff, le_himp_iff, top_inf_eq, le_himp_iff, le_himp_iff]
    let x := cdecode htr (fun p : Y₃ ↦ p.1.1.2)
    let y := cdecode htr (fun p : Y₃ ↦ p.1.2)
    let z := cdecode htr (fun p : Y₃ ↦ p.2)
    change ((x ⇨ y ⇨ z) ⊓ (x ⇨ y)) ⊓ x ≤ z
    calc ((x ⇨ y ⇨ z) ⊓ (x ⇨ y)) ⊓ x
      _ = ((x ⇨ y ⇨ z) ⊓ x) ⊓ ((x ⇨ y) ⊓ x) := by ac_rfl
      _ ≤ (y ⇨ z) ⊓ y := inf_le_inf himp_inf_le himp_inf_le
      _ ≤ z := himp_inf_le
  rw [h1, h2, SetTripos.forallMap_top, SetTripos.forallMap_top, SetTripos.forallMap_top]

/-- Closure of `extractedSeparator htr` under modus ponens. -/
theorem extractedSeparator_modus_ponens (htr : SetTripos.IsGenericPredicate P tr)
    {a b : ImpCarrier htr} (hab : ImplicativeStructure.imp a b ∈ extractedSeparator htr)
    (ha : a ∈ extractedSeparator htr) : b ∈ extractedSeparator htr := by
  rw [mem_extractedSeparator_iff] at hab ha ⊢
  have hunit : unitCode (ImplicativeStructure.imp a b) =
      fun x ↦ ImplicativeStructure.imp (unitCode a x) (unitCode b x) := by
    funext ⟨⟩; simp [unitCode_apply]
  have himp : cdecode htr (unitCode (ImplicativeStructure.imp a b)) =
      cdecode htr (unitCode a) ⇨ cdecode htr (unitCode b) := by
    rw [hunit, impA htr (unitCode a) (unitCode b)]
  rw [himp, ha, top_himp] at hab
  exact hab

/-- The subset `extractedSeparator htr ⊆ ImpCarrier htr` is a separator of the extracted
implicative structure. -/
theorem isSeparator_extractedSeparator (htr : SetTripos.IsGenericPredicate P tr) :
    ImplicativeAlgebra.IsSeparator (ImpCarrier htr) (extractedSeparator htr) where
  upper := extractedSeparator_upper htr
  kComb_mem := kComb_mem_extractedSeparator htr
  sComb_mem := sComb_mem_extractedSeparator htr
  modus_ponens := extractedSeparator_modus_ponens htr

/-- Typeclass instance witnessing that `extractedSeparator htr` is a separator. -/
instance instIsSeparatorExtractedSeparator (htr : SetTripos.IsGenericPredicate P tr) :
    ImplicativeAlgebra.IsSeparator (ImpCarrier htr) (extractedSeparator htr) :=
  isSeparator_extractedSeparator htr

/-- Order characterization of `P(X)` via the extracted separator:
`⟪a⟫_X ≤ ⟪b⟫_X ↔ ⨅ x : X, imp (a x) (b x) ∈ S` (i.e., `Entails (extractedSeparator htr) a b`). -/
theorem characSeparA {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (a b : X → ImpCarrier htr) :
    cdecode htr a ≤ cdecode htr b ↔ ImplicativeAlgebra.Entails (extractedSeparator htr) a b := by
  calc cdecode htr a ≤ cdecode htr b
    _ ↔ (⊤ : P.obj (op X)) ≤ cdecode htr a ⇨ cdecode htr b := by rw [le_himp_iff, top_inf_eq]
    _ ↔ SetTripos.reindex P (termMap X) ⊤ ≤
          cdecode htr (fun x ↦ ImplicativeStructure.imp (a x) (b x)) := by
          rw [map_top (SetTripos.reindex P (termMap X)), impA htr]
    _ ↔ (⊤ : P.obj (op PUnit.{u + 1})) ≤
          SetTripos.forallMap P (termMap X)
            (cdecode htr (fun x ↦ ImplicativeStructure.imp (a x) (b x))) :=
          (SetTripos.le_forallMap_iff P (termMap X)).symm
    _ ↔ (⊤ : P.obj (op PUnit.{u + 1})) ≤
          cdecode htr (unitCode (⨅ x : X, ImplicativeStructure.imp (a x) (b x))) := by
          rw [cdecode_unitCode_iInf]
    _ ↔ ⨅ x : X, ImplicativeStructure.imp (a x) (b x) ∈ extractedSeparator htr := by
          rw [mem_extractedSeparator_iff, top_le_iff]
    _ ↔ ImplicativeAlgebra.Entails (extractedSeparator htr) a b :=
          (ImplicativeAlgebra.entails_def (extractedSeparator htr) a b).symm

/-- When `P` is a classical `Set`-based tripos, Peirce's combinator `ccComb` belongs to
`extractedSeparator htr`. -/
theorem ccComb_mem_extractedSeparator [IsClassicalSetTripos P]
    (htr : SetTripos.IsGenericPredicate P tr) :
    ImplicativeStructure.ccComb (ImpCarrier htr) ∈ extractedSeparator htr := by
  rw [mem_extractedSeparator_iff, ImplicativeStructure.ccComb_def]
  let Y₁ := PUnit.{u + 1} × ImpCarrier htr
  let Y₂ := Y₁ × ImpCarrier htr
  have h1 : cdecode htr (unitCode (⨅ (a : ImpCarrier htr) (b : ImpCarrier htr),
      ImplicativeStructure.imp
        (ImplicativeStructure.imp (ImplicativeStructure.imp a b) a) a)) =
      SetTripos.forallMap P (Prod.fst : Y₁ → PUnit.{u + 1})
        (SetTripos.forallMap P (Prod.fst : Y₂ → Y₁)
          (cdecode htr (fun p : Y₂ ↦
            ImplicativeStructure.imp
              (ImplicativeStructure.imp (ImplicativeStructure.imp p.1.2 p.2) p.1.2) p.1.2))) := by
    rw [unitCode_def, cdecode_iInf_fiber (Y := PUnit.{u + 1}) htr
      (fun _ a ↦ ⨅ b : ImpCarrier htr,
        ImplicativeStructure.imp
          (ImplicativeStructure.imp (ImplicativeStructure.imp a b) a) a)]
    rw [cdecode_iInf_fiber (Y := Y₁) htr
      (fun p b ↦ ImplicativeStructure.imp
        (ImplicativeStructure.imp (ImplicativeStructure.imp p.2 b) p.2) p.2)]
  have h2 : cdecode htr (fun p : Y₂ ↦
      ImplicativeStructure.imp
        (ImplicativeStructure.imp (ImplicativeStructure.imp p.1.2 p.2) p.1.2) p.1.2) = ⊤ := by
    simp only [impA htr]
    exact IsClassicalSetTripos.peirce P Y₂ _ _
  rw [h1, h2, SetTripos.forallMap_top, SetTripos.forallMap_top]

/-- When `P` is a classical `Set`-based tripos, `extractedSeparator htr` is a classical
separator. -/
theorem isClassicalSeparator_extractedSeparator [IsClassicalSetTripos P]
    (htr : SetTripos.IsGenericPredicate P tr) :
    ImplicativeAlgebra.IsClassicalSeparator (ImpCarrier htr) (extractedSeparator htr) where
  __ := isSeparator_extractedSeparator htr
  ccComb_mem := ccComb_mem_extractedSeparator htr

/-- Typeclass instance witnessing that `extractedSeparator htr` is classical whenever `P` is a
classical `Set`-based tripos. -/
instance instIsClassicalSeparatorExtractedSeparator [IsClassicalSetTripos P]
    (htr : SetTripos.IsGenericPredicate P tr) :
    ImplicativeAlgebra.IsClassicalSeparator (ImpCarrier htr) (extractedSeparator htr) :=
  isClassicalSeparator_extractedSeparator htr

end Separator

end Papers.arxiv_2011_09085
