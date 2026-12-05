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

public import Papers.arxiv_2011_09085.Anatomy
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Miscellaneous Quantifier Properties on `Σ`

Formalizes Section 2.5 of Alexandre Miquel, *Implicative algebras II: completeness w.r.t.
Set-based triposes* (`arXiv:2011.09085v1`, `anatomy.tex`, lines 362–600), under standard Lean
axioms.

## Main declarations

- **Merging quantifications (`anatomy.tex`, lines 365–426, )**:
  `mergeQuantSigma_dbigvee`, `mergeQuantSigma_dbigwedge`, `mergeQuantSigma`.
- **Right-distributivity of `ḋ⋀` over `ḋ→` (`anatomy.tex`, lines 431–506,
  , )**:
  `distrForallImp`, `distrForallImp_family`.
- **Inclusion relation and domain monotonicity/antitonicity of `ḋ⋁` and `ḋ⋀`
  (`anatomy.tex`, lines 508–599, , )**:
  `InclRel`, `inclFst`, `inclSnd`, `subQuantSigma_dbigvee`, `subQuantSigma_dbigwedge`,
  `subQuantSigma`, `subQuantSigma_family_dbigvee`, `subQuantSigma_family_dbigwedge`,
  `subQuantSigma_family`.
-/

public section

namespace Papers.arxiv_2011_09085

universe u

open CategoryTheory Opposite

/-! ### Merging Quantifications -/

/-- Composed membership relation `G = {(ξ, s, S) : ξ ∈ s ∈ S} ⊆ Σ × P(Σ) × P(P(Σ))`. -/
private abbrev CompMemRel (Sigma : Type u) : Type u :=
  {q : Sigma × Set Sigma × Set (Set Sigma) // q.1 ∈ q.2.1 ∧ q.2.1 ∈ q.2.2}

/-- First projection `g₁ : G → E` sending `(ξ, s, S)` to `(ξ, s) ∈ MemRel Sigma`. -/
private def compMemFst {Sigma : Type u} (q : CompMemRel Sigma) : MemRel Sigma :=
  ⟨(q.1.1, q.1.2.1), q.2.1⟩

/-- Second projection `g₂ : G → F` sending `(ξ, s, S)` to `(s, S) ∈ MemRel (Set Sigma)`. -/
private def compMemSnd {Sigma : Type u} (q : CompMemRel Sigma) : MemRel (Set Sigma) :=
  ⟨(q.1.2.1, q.1.2.2), q.2.2⟩

private theorem isPullback_compMemRel (Sigma : Type u) :
    IsPullback
      (TypeCat.ofHom (compMemSnd (Sigma := Sigma)))
      (TypeCat.ofHom (compMemFst (Sigma := Sigma)))
      (TypeCat.ofHom (memFst (Sigma := Set Sigma)))
      (TypeCat.ofHom (memSnd (Sigma := Sigma))) := by
  rw [Limits.Types.isPullback_iff]
  refine ⟨by ext q ξ; simp [compMemSnd, compMemFst, memFst_def], fun q₁ q₂ ⟨h₂, h₁⟩ ↦ ?_, ?_⟩
  · have hξ : q₁.1.1 = q₂.1.1 := by simpa [compMemFst, memFst_def] using congrArg memFst h₁
    have hs : q₁.1.2.1 = q₂.1.2.1 := by simpa [compMemFst, memSnd_def] using congrArg memSnd h₁
    have hS : q₁.1.2.2 = q₂.1.2.2 := by simpa [compMemSnd, memSnd_def] using congrArg memSnd h₂
    exact Subtype.ext (Prod.ext hξ (Prod.ext hs hS))
  · rintro ⟨⟨s, S⟩, hsS⟩ ⟨⟨ξ, s'⟩, hξs'⟩ hFE
    have hss' : s = s' := by simpa using hFE
    subst hss'
    exact ⟨⟨(ξ, s, S), ⟨hξs', hsS⟩⟩, rfl, rfl⟩

private theorem image_eq_comp_memFst_image_preimage {Sigma : Type u}
    (k : Set Sigma → Sigma) (S : Set (Set Sigma)) :
    k '' S = (k ∘ memFst (Sigma := Set Sigma)) '' (memSnd ⁻¹' {S}) := by
  ext η
  refine ⟨fun ⟨s, hsS, hks⟩ ↦ ⟨⟨(s, S), hsS⟩, by simp, by simp [hks]⟩, ?_⟩
  rintro ⟨⟨⟨s, S'⟩, hs⟩, hzS, hkz⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, memSnd_mk] at hzS
  subst hzS
  exact ⟨s, hs, by simpa using hkz⟩

private theorem compMem_fiber_eq_sUnion {Sigma : Type u} (S : Set (Set Sigma)) :
    (memFst (Sigma := Sigma) ∘ compMemFst) ''
        ((memSnd (Sigma := Set Sigma) ∘ compMemSnd) ⁻¹' {S}) = ⋃₀ S := by
  ext ξ
  refine ⟨?_, fun ⟨s, hsS, hξs⟩ ↦
    ⟨⟨(ξ, s, S), ⟨hξs, hsS⟩⟩, by simp [compMemSnd], by simp [compMemFst]⟩⟩
  rintro ⟨q, hqS, hqξ⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, compMemSnd,
    memSnd_mk] at hqS
  simp only [Function.comp_apply, compMemFst, memFst_mk] at hqξ
  subst hqS hqξ
  exact ⟨q.1.2.1, q.2.2, q.2.1⟩

section MergeAndDistribute

variable {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P] {Sigma : Type u}
  {tr : P.obj (op Sigma)}

/-- Merging existential quantifications: `⟦ḋ⋁{ḋ⋁ s : s ∈ S}⟧ = ⟦ḋ⋁(⋃₀ S)⟧` in `P(P(P(Σ)))`. -/
theorem mergeQuantSigma_dbigvee (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (fun S : Set (Set Sigma) ↦ dbigvee htr (dbigvee htr '' S)) =
      decode P tr (fun S : Set (Set Sigma) ↦ dbigvee htr (⋃₀ S)) := by
  let f₁ : MemRel (Set Sigma) → Set Sigma := memFst
  let f₂ : MemRel (Set Sigma) → Set (Set Sigma) := memSnd
  let e₁ : MemRel Sigma → Sigma := memFst
  let e₂ : MemRel Sigma → Set Sigma := memSnd
  let g₁ : CompMemRel Sigma → MemRel Sigma := compMemFst
  let g₂ : CompMemRel Sigma → MemRel (Set Sigma) := compMemSnd
  calc decode P tr (fun S : Set (Set Sigma) ↦ dbigvee htr (dbigvee htr '' S))
    _ = decode P tr
          (fun S : Set (Set Sigma) ↦ dbigvee htr ((dbigvee htr ∘ f₁) '' (f₂ ⁻¹' {S}))) := by
          congr 1; ext S; rw [image_eq_comp_memFst_image_preimage (dbigvee htr) S]
    _ = SetTripos.existsMap P f₂ (decode P tr (dbigvee htr ∘ f₁)) :=
          decode_dbigvee_fiber htr (dbigvee htr ∘ f₁) f₂
    _ = SetTripos.existsMap P f₂ (SetTripos.reindex P f₁ (decode P tr (dbigvee htr))) := by
          rw [decode_comp]
    _ = SetTripos.existsMap P f₂
          (SetTripos.reindex P f₁ (SetTripos.existsMap P e₂ (decode P tr e₁))) := by
          rw [decode_dbigvee]
    _ = SetTripos.existsMap P f₂
          (SetTripos.existsMap P g₂ (SetTripos.reindex P g₁ (decode P tr e₁))) := by
          rw [← SetTripos.existsMap_reindex_of_isPullback P g₂ g₁ f₁ e₂
            (isPullback_compMemRel Sigma) (decode P tr e₁)]
    _ = SetTripos.existsMap P (f₂ ∘ g₂) (decode P tr (e₁ ∘ g₁)) := by
          rw [← SetTripos.existsMap_comp, ← decode_comp]
    _ = decode P tr
          (fun S : Set (Set Sigma) ↦ dbigvee htr ((e₁ ∘ g₁) '' ((f₂ ∘ g₂) ⁻¹' {S}))) :=
          (decode_dbigvee_fiber htr (e₁ ∘ g₁) (f₂ ∘ g₂)).symm
    _ = decode P tr (fun S : Set (Set Sigma) ↦ dbigvee htr (⋃₀ S)) := by
          congr 1; ext S; rw [compMem_fiber_eq_sUnion S]

/-- Merging universal quantifications: `⟦ḋ⋀{ḋ⋀ s : s ∈ S}⟧ = ⟦ḋ⋀(⋃₀ S)⟧` in `P(P(P(Σ)))`. -/
theorem mergeQuantSigma_dbigwedge (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (fun S : Set (Set Sigma) ↦ dbigwedge htr (dbigwedge htr '' S)) =
      decode P tr (fun S : Set (Set Sigma) ↦ dbigwedge htr (⋃₀ S)) := by
  let f₁ : MemRel (Set Sigma) → Set Sigma := memFst
  let f₂ : MemRel (Set Sigma) → Set (Set Sigma) := memSnd
  let e₁ : MemRel Sigma → Sigma := memFst
  let e₂ : MemRel Sigma → Set Sigma := memSnd
  let g₁ : CompMemRel Sigma → MemRel Sigma := compMemFst
  let g₂ : CompMemRel Sigma → MemRel (Set Sigma) := compMemSnd
  calc decode P tr (fun S : Set (Set Sigma) ↦ dbigwedge htr (dbigwedge htr '' S))
    _ = decode P tr
          (fun S : Set (Set Sigma) ↦ dbigwedge htr ((dbigwedge htr ∘ f₁) '' (f₂ ⁻¹' {S}))) := by
          congr 1; ext S; rw [image_eq_comp_memFst_image_preimage (dbigwedge htr) S]
    _ = SetTripos.forallMap P f₂ (decode P tr (dbigwedge htr ∘ f₁)) :=
          decode_dbigwedge_fiber htr (dbigwedge htr ∘ f₁) f₂
    _ = SetTripos.forallMap P f₂ (SetTripos.reindex P f₁ (decode P tr (dbigwedge htr))) := by
          rw [decode_comp]
    _ = SetTripos.forallMap P f₂
          (SetTripos.reindex P f₁ (SetTripos.forallMap P e₂ (decode P tr e₁))) := by
          rw [decode_dbigwedge]
    _ = SetTripos.forallMap P f₂
          (SetTripos.forallMap P g₂ (SetTripos.reindex P g₁ (decode P tr e₁))) := by
          rw [← SetTripos.forallMap_reindex_of_isPullback P g₂ g₁ f₁ e₂
            (isPullback_compMemRel Sigma) (decode P tr e₁)]
    _ = SetTripos.forallMap P (f₂ ∘ g₂) (decode P tr (e₁ ∘ g₁)) := by
          rw [← SetTripos.forallMap_comp, ← decode_comp]
    _ = decode P tr
          (fun S : Set (Set Sigma) ↦ dbigwedge htr ((e₁ ∘ g₁) '' ((f₂ ∘ g₂) ⁻¹' {S}))) :=
          (decode_dbigwedge_fiber htr (e₁ ∘ g₁) (f₂ ∘ g₂)).symm
    _ = decode P tr (fun S : Set (Set Sigma) ↦ dbigwedge htr (⋃₀ S)) := by
          congr 1; ext S; rw [compMem_fiber_eq_sUnion S]

/-- Iterated existential and universal quantification codes `ḋ⋁` and `ḋ⋀` over `S ⊆ P(Σ)` merge
into quantification over the union `⋃₀ S`. -/
theorem mergeQuantSigma (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (fun S : Set (Set Sigma) ↦ dbigvee htr (dbigvee htr '' S)) =
        decode P tr (fun S : Set (Set Sigma) ↦ dbigvee htr (⋃₀ S)) ∧
      decode P tr (fun S : Set (Set Sigma) ↦ dbigwedge htr (dbigwedge htr '' S)) =
        decode P tr (fun S : Set (Set Sigma) ↦ dbigwedge htr (⋃₀ S)) :=
  ⟨mergeQuantSigma_dbigvee htr, mergeQuantSigma_dbigwedge htr⟩

/-! ### Right-Distributivity of Universal Quantification over Implication -/

/-- Right-distributivity of `ḋ⋀` over `ḋ→` on `Σ × P(Σ)`:
`⟦ḋ⋀{θ ḋ→ ξ : ξ ∈ s}⟧_{(θ, s)} = ⟦θ ḋ→ ḋ⋀ s⟧_{(θ, s)}`. -/
theorem distrForallImp (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (fun x : Sigma × Set Sigma ↦ dbigwedge htr (dimp htr x.1 '' x.2)) =
      decode P tr (fun x : Sigma × Set Sigma ↦ dimp htr x.1 (dbigwedge htr x.2)) := by
  let G : Type u := {q : Sigma × Sigma × Set Sigma // q.2.1 ∈ q.2.2}
  let g₁ : G → Sigma := fun z ↦ z.1.1
  let g₂ : G → Sigma := fun z ↦ z.1.2.1
  let g₃ : G → Set Sigma := fun z ↦ z.1.2.2
  let π : Sigma × Set Sigma → Sigma := Prod.fst
  have hfib₁ : (fun x : Sigma × Set Sigma ↦ dbigwedge htr (dimp htr x.1 '' x.2)) =
      fun x ↦ dbigwedge htr
        ((fun z : G ↦ dimp htr (g₁ z) (g₂ z)) '' (prodPair g₁ g₃ ⁻¹' {x})) := by
    ext ⟨θ, s⟩; congr 1; ext η
    refine ⟨fun ⟨ξ, hξs, hη⟩ ↦ ⟨⟨(θ, ξ, s), hξs⟩, by simp [g₁, g₃], hη⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, prodPair_apply, Prod.mk.injEq] at hz
    exact ⟨g₂ z, hz.2 ▸ z.2, congrArg (fun a ↦ dimp htr a (g₂ z)) hz.1.symm⟩
  have hfib₂ : (fun x : Sigma × Set Sigma ↦ dbigwedge htr (g₂ '' (prodPair g₁ g₃ ⁻¹' {x}))) =
      fun x : Sigma × Set Sigma ↦ dbigwedge htr x.2 := by
    ext ⟨θ, s⟩; congr 1; ext ξ
    refine ⟨?_, fun hξs ↦ ⟨⟨(θ, ξ, s), hξs⟩, by simp [g₁, g₃], rfl⟩⟩
    rintro ⟨z, hz, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, prodPair_apply, Prod.mk.injEq] at hz
    exact hz.2 ▸ z.2
  refine eq_of_forall_le_iff fun p ↦ ?_
  calc p ≤ decode P tr (fun x : Sigma × Set Sigma ↦ dbigwedge htr (dimp htr x.1 '' x.2))
    _ ↔ p ≤ decode P tr (fun x ↦ dbigwedge htr
          ((fun z : G ↦ dimp htr (g₁ z) (g₂ z)) '' (prodPair g₁ g₃ ⁻¹' {x}))) := by
          rw [hfib₁]
    _ ↔ p ≤ SetTripos.forallMap P (prodPair g₁ g₃) (decode P tr g₁ ⇨ decode P tr g₂) := by
          rw [decode_dbigwedge_fiber, decode_dimp]
    _ ↔ SetTripos.reindex P (prodPair g₁ g₃) p ≤ decode P tr g₁ ⇨ decode P tr g₂ :=
          SetTripos.le_forallMap_iff P (prodPair g₁ g₃)
    _ ↔ SetTripos.reindex P (prodPair g₁ g₃) p ⊓ decode P tr g₁ ≤ decode P tr g₂ := le_himp_iff
    _ ↔ SetTripos.reindex P (prodPair g₁ g₃) p ⊓ decode P tr (π ∘ prodPair g₁ g₃) ≤
          decode P tr g₂ := by
          rw [fst_comp_prodPair]
    _ ↔ SetTripos.reindex P (prodPair g₁ g₃) (p ⊓ decode P tr π) ≤ decode P tr g₂ := by
          rw [decode_comp, ← map_inf (SetTripos.reindex P (prodPair g₁ g₃))]
    _ ↔ p ⊓ decode P tr π ≤ SetTripos.forallMap P (prodPair g₁ g₃) (decode P tr g₂) :=
          (SetTripos.le_forallMap_iff P (prodPair g₁ g₃)).symm
    _ ↔ p ≤ decode P tr π ⇨ SetTripos.forallMap P (prodPair g₁ g₃) (decode P tr g₂) :=
          le_himp_iff.symm
    _ ↔ p ≤ decode P tr π ⇨
          decode P tr (fun x ↦ dbigwedge htr (g₂ '' (prodPair g₁ g₃ ⁻¹' {x}))) := by
          rw [decode_dbigwedge_fiber]
    _ ↔ p ≤ decode P tr π ⇨ decode P tr (fun x : Sigma × Set Sigma ↦ dbigwedge htr x.2) := by
          rw [hfib₂]
    _ ↔ p ≤ decode P tr (fun x : Sigma × Set Sigma ↦ dimp htr x.1 (dbigwedge htr x.2)) := by
          rw [← decode_dimp]

/-- Family form of right-distributivity of `ḋ⋀` over `ḋ→` along `σ : X → Sigma` and
`t : X → Set Sigma`: `⟦ḋ⋀{σ_x ḋ→ ξ : ξ ∈ t_x}⟧_{x ∈ X} = ⟦σ_x ḋ→ ḋ⋀ t_x⟧_{x ∈ X}`. -/
theorem distrForallImp_family {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (σ : X → Sigma) (t : X → Set Sigma) :
    decode P tr (fun x : X ↦ dbigwedge htr (dimp htr (σ x) '' t x)) =
      decode P tr (fun x : X ↦ dimp htr (σ x) (dbigwedge htr (t x))) := by
  have h₁ : (fun x : X ↦ dbigwedge htr (dimp htr (σ x) '' t x)) =
      (fun p : Sigma × Set Sigma ↦ dbigwedge htr (dimp htr p.1 '' p.2)) ∘ prodPair σ t := by
    ext x; simp
  have h₂ : (fun p : Sigma × Set Sigma ↦ dimp htr p.1 (dbigwedge htr p.2)) ∘ prodPair σ t =
      fun x : X ↦ dimp htr (σ x) (dbigwedge htr (t x)) := by
    ext x; simp
  calc decode P tr (fun x : X ↦ dbigwedge htr (dimp htr (σ x) '' t x))
    _ = decode P tr
          ((fun p : Sigma × Set Sigma ↦ dbigwedge htr (dimp htr p.1 '' p.2)) ∘ prodPair σ t) := by
          rw [h₁]
    _ = SetTripos.reindex P (prodPair σ t)
          (decode P tr (fun p : Sigma × Set Sigma ↦ dbigwedge htr (dimp htr p.1 '' p.2))) :=
          decode_comp P tr (prodPair σ t) _
    _ = SetTripos.reindex P (prodPair σ t)
          (decode P tr (fun p : Sigma × Set Sigma ↦ dimp htr p.1 (dbigwedge htr p.2))) := by
          rw [distrForallImp htr]
    _ = decode P tr
          ((fun p : Sigma × Set Sigma ↦ dimp htr p.1 (dbigwedge htr p.2)) ∘ prodPair σ t) :=
          (decode_comp P tr (prodPair σ t) _).symm
    _ = decode P tr (fun x : X ↦ dimp htr (σ x) (dbigwedge htr (t x))) := by
          rw [h₂]

end MergeAndDistribute

/-! ### Inclusion Relation and Monotonicity/Antitonicity of Quantifier Domains -/

/-- Inclusion relation `F = {(s, s') : s ⊆ s'} ⊆ P(Σ) × P(Σ)`. -/
abbrev InclRel (Sigma : Type u) : Type u :=
  {p : Set Sigma × Set Sigma // p.1 ⊆ p.2}

/-- Definitional unfolding of `InclRel`. -/
theorem InclRel_def (Sigma : Type u) :
    InclRel Sigma = {p : Set Sigma × Set Sigma // p.1 ⊆ p.2} := by rfl

/-- First projection `f₁ : F → Set Σ` of the inclusion relation `InclRel Sigma`. -/
def inclFst {Sigma : Type u} (p : InclRel Sigma) : Set Sigma := p.1.1

/-- Second projection `f₂ : F → Set Σ` of the inclusion relation `InclRel Sigma`. -/
def inclSnd {Sigma : Type u} (p : InclRel Sigma) : Set Sigma := p.1.2

/-- Definitional unfolding of `inclFst`. -/
theorem inclFst_def {Sigma : Type u} :
    (inclFst : InclRel Sigma → Set Sigma) = fun p ↦ p.1.1 := by rfl

/-- Definitional unfolding of `inclSnd`. -/
theorem inclSnd_def {Sigma : Type u} :
    (inclSnd : InclRel Sigma → Set Sigma) = fun p ↦ p.1.2 := by rfl

@[simp, grind =]
theorem inclFst_apply {Sigma : Type u} (p : InclRel Sigma) : inclFst p = p.1.1 := by rfl

@[simp, grind =]
theorem inclSnd_apply {Sigma : Type u} (p : InclRel Sigma) : inclSnd p = p.1.2 := by rfl

/-- First projection `f₁` evaluated on an explicit inclusion pair `⟨(s, s'), h⟩`. -/
theorem inclFst_mk {Sigma : Type u} (s s' : Set Sigma) (h : s ⊆ s') :
    inclFst (⟨(s, s'), h⟩ : InclRel Sigma) = s := by rfl

/-- Second projection `f₂` evaluated on an explicit inclusion pair `⟨(s, s'), h⟩`. -/
theorem inclSnd_mk {Sigma : Type u} (s s' : Set Sigma) (h : s ⊆ s') :
    inclSnd (⟨(s, s'), h⟩ : InclRel Sigma) = s' := by rfl

/-- Inclusion witness `f₁(p) ⊆ f₂(p)` for `p ∈ F`. -/
theorem inclFst_subset_inclSnd {Sigma : Type u} (p : InclRel Sigma) :
    inclFst p ⊆ inclSnd p := p.2

section SubQuant

variable {P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P] {Sigma : Type u}
  {tr : P.obj (op Sigma)}

/-- Monotonicity of `ḋ⋁` with respect to the domain of quantification on `InclRel Sigma`:
`⟦ḋ⋁ ∘ f₁⟧_F ≤ ⟦ḋ⋁ ∘ f₂⟧_F`. -/
theorem subQuantSigma_dbigvee (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (dbigvee htr ∘ inclFst) ≤ decode P tr (dbigvee htr ∘ inclSnd) := by
  let G₁ : Type u := {q : Sigma × InclRel Sigma // q.1 ∈ inclFst q.2}
  let G₂ : Type u := {q : Sigma × InclRel Sigma // q.1 ∈ inclSnd q.2}
  let π₁ : G₁ → Sigma := fun z ↦ z.1.1
  let q₁ : G₁ → InclRel Sigma := fun z ↦ z.1.2
  let π₂ : G₂ → Sigma := fun z ↦ z.1.1
  let q₂ : G₂ → InclRel Sigma := fun z ↦ z.1.2
  let ι : G₁ → G₂ := fun z ↦ ⟨z.1, inclFst_subset_inclSnd z.1.2 z.2⟩
  have hfib₁ : (fun p : InclRel Sigma ↦ dbigvee htr (π₁ '' (q₁ ⁻¹' {p}))) =
      dbigvee htr ∘ inclFst := by
    ext p; congr 1; ext ξ
    refine ⟨?_, fun hξ ↦ ⟨⟨(ξ, p), hξ⟩, rfl, rfl⟩⟩
    rintro ⟨z, hzp, rfl⟩
    exact (hzp : q₁ z = p) ▸ z.2
  have hfib₂ : (fun p : InclRel Sigma ↦ dbigvee htr (π₂ '' (q₂ ⁻¹' {p}))) =
      dbigvee htr ∘ inclSnd := by
    ext p; congr 1; ext ξ
    refine ⟨?_, fun hξ ↦ ⟨⟨(ξ, p), hξ⟩, rfl, rfl⟩⟩
    rintro ⟨z, hzp, rfl⟩
    exact (hzp : q₂ z = p) ▸ z.2
  have hπ : SetTripos.reindex P ι (decode P tr π₂) = decode P tr π₁ :=
    (decode_comp P tr ι π₂).symm
  have hadj : SetTripos.existsMap P ι (decode P tr π₁) ≤ decode P tr π₂ :=
    (SetTripos.existsMap_le_iff P ι).mpr (le_of_eq hπ.symm)
  have hq : q₂ ∘ ι = q₁ := rfl
  calc decode P tr (dbigvee htr ∘ inclFst)
    _ = decode P tr (fun p : InclRel Sigma ↦ dbigvee htr (π₁ '' (q₁ ⁻¹' {p}))) := by rw [hfib₁]
    _ = SetTripos.existsMap P q₁ (decode P tr π₁) := decode_dbigvee_fiber htr π₁ q₁
    _ = SetTripos.existsMap P (q₂ ∘ ι) (decode P tr π₁) := by rw [hq]
    _ = SetTripos.existsMap P q₂ (SetTripos.existsMap P ι (decode P tr π₁)) :=
          SetTripos.existsMap_comp P ι q₂ (decode P tr π₁)
    _ ≤ SetTripos.existsMap P q₂ (decode P tr π₂) := (SetTripos.existsMap P q₂).monotone hadj
    _ = decode P tr (fun p : InclRel Sigma ↦ dbigvee htr (π₂ '' (q₂ ⁻¹' {p}))) :=
          (decode_dbigvee_fiber htr π₂ q₂).symm
    _ = decode P tr (dbigvee htr ∘ inclSnd) := by rw [hfib₂]

/-- Antitonicity of `ḋ⋀` with respect to the domain of quantification on `InclRel Sigma`:
`⟦ḋ⋀ ∘ f₂⟧_F ≤ ⟦ḋ⋀ ∘ f₁⟧_F`. -/
theorem subQuantSigma_dbigwedge (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (dbigwedge htr ∘ inclSnd) ≤ decode P tr (dbigwedge htr ∘ inclFst) := by
  let G₁ : Type u := {q : Sigma × InclRel Sigma // q.1 ∈ inclFst q.2}
  let G₂ : Type u := {q : Sigma × InclRel Sigma // q.1 ∈ inclSnd q.2}
  let π₁ : G₁ → Sigma := fun z ↦ z.1.1
  let q₁ : G₁ → InclRel Sigma := fun z ↦ z.1.2
  let π₂ : G₂ → Sigma := fun z ↦ z.1.1
  let q₂ : G₂ → InclRel Sigma := fun z ↦ z.1.2
  let ι : G₁ → G₂ := fun z ↦ ⟨z.1, inclFst_subset_inclSnd z.1.2 z.2⟩
  have hfib₁ : (fun p : InclRel Sigma ↦ dbigwedge htr (π₁ '' (q₁ ⁻¹' {p}))) =
      dbigwedge htr ∘ inclFst := by
    ext p; congr 1; ext ξ
    refine ⟨?_, fun hξ ↦ ⟨⟨(ξ, p), hξ⟩, rfl, rfl⟩⟩
    rintro ⟨z, hzp, rfl⟩
    exact (hzp : q₁ z = p) ▸ z.2
  have hfib₂ : (fun p : InclRel Sigma ↦ dbigwedge htr (π₂ '' (q₂ ⁻¹' {p}))) =
      dbigwedge htr ∘ inclSnd := by
    ext p; congr 1; ext ξ
    refine ⟨?_, fun hξ ↦ ⟨⟨(ξ, p), hξ⟩, rfl, rfl⟩⟩
    rintro ⟨z, hzp, rfl⟩
    exact (hzp : q₂ z = p) ▸ z.2
  have hπ : SetTripos.reindex P ι (decode P tr π₂) = decode P tr π₁ :=
    (decode_comp P tr ι π₂).symm
  have hadj : decode P tr π₂ ≤ SetTripos.forallMap P ι (decode P tr π₁) :=
    (SetTripos.le_forallMap_iff P ι).mpr (le_of_eq hπ)
  have hq : q₂ ∘ ι = q₁ := rfl
  calc decode P tr (dbigwedge htr ∘ inclSnd)
    _ = decode P tr (fun p : InclRel Sigma ↦ dbigwedge htr (π₂ '' (q₂ ⁻¹' {p}))) := by rw [hfib₂]
    _ = SetTripos.forallMap P q₂ (decode P tr π₂) := decode_dbigwedge_fiber htr π₂ q₂
    _ ≤ SetTripos.forallMap P q₂ (SetTripos.forallMap P ι (decode P tr π₁)) :=
          (SetTripos.forallMap P q₂).monotone hadj
    _ = SetTripos.forallMap P (q₂ ∘ ι) (decode P tr π₁) :=
          (SetTripos.forallMap_comp P ι q₂ (decode P tr π₁)).symm
    _ = SetTripos.forallMap P q₁ (decode P tr π₁) := by rw [hq]
    _ = decode P tr (fun p : InclRel Sigma ↦ dbigwedge htr (π₁ '' (q₁ ⁻¹' {p}))) :=
          (decode_dbigwedge_fiber htr π₁ q₁).symm
    _ = decode P tr (dbigwedge htr ∘ inclFst) := by rw [hfib₁]

/-- Domain monotonicity of `ḋ⋁` and antitonicity of `ḋ⋀` on the inclusion relation
`InclRel Sigma`. -/
theorem subQuantSigma (htr : SetTripos.IsGenericPredicate P tr) :
    decode P tr (dbigvee htr ∘ inclFst) ≤ decode P tr (dbigvee htr ∘ inclSnd) ∧
      decode P tr (dbigwedge htr ∘ inclSnd) ≤ decode P tr (dbigwedge htr ∘ inclFst) :=
  ⟨subQuantSigma_dbigvee htr, subQuantSigma_dbigwedge htr⟩

/-- Family form of domain monotonicity of `ḋ⋁`: if `a x ⊆ b x` for all `x : X`, then
`⟦ḋ⋁ ∘ a⟧_X ≤ ⟦ḋ⋁ ∘ b⟧_X`. -/
theorem subQuantSigma_family_dbigvee {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (a b : X → Set Sigma) (hab : ∀ x : X, a x ⊆ b x) :
    decode P tr (dbigvee htr ∘ a) ≤ decode P tr (dbigvee htr ∘ b) := by
  let c : X → InclRel Sigma := fun x ↦ ⟨(a x, b x), hab x⟩
  calc decode P tr (dbigvee htr ∘ a)
    _ = decode P tr ((dbigvee htr ∘ inclFst) ∘ c) := rfl
    _ = SetTripos.reindex P c (decode P tr (dbigvee htr ∘ inclFst)) :=
          decode_comp P tr c (dbigvee htr ∘ inclFst)
    _ ≤ SetTripos.reindex P c (decode P tr (dbigvee htr ∘ inclSnd)) :=
          OrderHomClass.monotone (SetTripos.reindex P c) (subQuantSigma_dbigvee htr)
    _ = decode P tr ((dbigvee htr ∘ inclSnd) ∘ c) :=
          (decode_comp P tr c (dbigvee htr ∘ inclSnd)).symm
    _ = decode P tr (dbigvee htr ∘ b) := rfl

/-- Family form of domain antitonicity of `ḋ⋀`: if `a x ⊆ b x` for all `x : X`, then
`⟦ḋ⋀ ∘ b⟧_X ≤ ⟦ḋ⋀ ∘ a⟧_X`. -/
theorem subQuantSigma_family_dbigwedge {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (a b : X → Set Sigma) (hab : ∀ x : X, a x ⊆ b x) :
    decode P tr (dbigwedge htr ∘ b) ≤ decode P tr (dbigwedge htr ∘ a) := by
  let c : X → InclRel Sigma := fun x ↦ ⟨(a x, b x), hab x⟩
  calc decode P tr (dbigwedge htr ∘ b)
    _ = decode P tr ((dbigwedge htr ∘ inclSnd) ∘ c) := rfl
    _ = SetTripos.reindex P c (decode P tr (dbigwedge htr ∘ inclSnd)) :=
          decode_comp P tr c (dbigwedge htr ∘ inclSnd)
    _ ≤ SetTripos.reindex P c (decode P tr (dbigwedge htr ∘ inclFst)) :=
          OrderHomClass.monotone (SetTripos.reindex P c) (subQuantSigma_dbigwedge htr)
    _ = decode P tr ((dbigwedge htr ∘ inclFst) ∘ c) :=
          (decode_comp P tr c (dbigwedge htr ∘ inclFst)).symm
    _ = decode P tr (dbigwedge htr ∘ a) := rfl

/-- Family form of domain monotonicity of `ḋ⋁` and antitonicity of `ḋ⋀` for pointwise comparable
families `a, b : X → Set Sigma`. -/
theorem subQuantSigma_family {X : Type u} (htr : SetTripos.IsGenericPredicate P tr)
    (a b : X → Set Sigma) (hab : ∀ x : X, a x ⊆ b x) :
    decode P tr (dbigvee htr ∘ a) ≤ decode P tr (dbigvee htr ∘ b) ∧
      decode P tr (dbigwedge htr ∘ b) ≤ decode P tr (dbigwedge htr ∘ a) :=
  ⟨subQuantSigma_family_dbigvee htr a b hab, subQuantSigma_family_dbigwedge htr a b hab⟩

end SubQuant

end Papers.arxiv_2011_09085
