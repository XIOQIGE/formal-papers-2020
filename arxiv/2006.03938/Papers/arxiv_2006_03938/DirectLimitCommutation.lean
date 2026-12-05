module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Covariant functors
   commuting with direct limits", arXiv:2006.03938 (v5), https://arxiv.org/abs/2006.03938v5.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_03938.Defs
public import Papers.arxiv_2006_03938.DirectLimits
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective

/-!
# Covariant Right Exact Functors Commuting with Direct Limits

Formalization of Section 2 and the Appendix of `arXiv:2006.03938v5` (`main.tex:267-497`) on
canonical `Mathlib` carriers (`ModuleCat`, `CategoryTheory.Limits`, `ShortComplex.ShortExact`,
`Module.Free`), proved under standard Lean axioms.

- **Claim 1 & Claim 2** (`claim_1`, `claim_2`, `main.tex:288-297, 325-333`): free presentations.
- **Appendix Propositions A1–A2** (`freePresColimitMap`, `freePresFunctor_preservesColimit`,
  `proposition_A1_tau_isIso`, `freePresColimitIso`, `freePresKerColimitMap`,
  `freePresKerFunctor_preservesColimit`, `proposition_A2_theta_isIso`, `freePresKerColimitIso`,
  `main.tex:459-497`).
- **Claim 3, Diagram & Theorem 2.1** (`tauHat`, `thetaHat`, `claim_3_i`, `claim_3_ii`,
  `diagram_satelite_comm_left`, `diagram_satelite_comm_right`, `theorem_2_1`,
  `theorem_2_1_colimitComparison`, `theorem_2_1_nonvacuous`, `main.tex:158, 169, 377-453`).
-/

universe u v

public section

noncomputable section

namespace Papers.arxiv_2006_03938

open CategoryTheory CategoryTheory.Limits

/-! ### Universe-polymorphic characterization of directed colimit cocones in `ModuleCat` -/

section DirectedColimitAPI

private lemma isFiltered_of_directed {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω]
    [Nonempty Ω] : IsFiltered Ω where
  cocone_objs x y := by
    obtain ⟨z, hx, hy⟩ := directed_of (· ≤ ·) x y
    exact ⟨z, homOfLE hx, homOfLE hy, trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := inferInstance

private lemma exists_upper_bound_finset {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω]
    [Nonempty Ω] {ι : Type*} (s : Finset ι) (f : ι → Ω) :
    ∃ γ : Ω, ∀ i ∈ s, f i ≤ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary Ω, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s _ ih =>
    obtain ⟨γ₀, hγ₀⟩ := ih
    obtain ⟨γ, h₁, h₂⟩ := directed_of (· ≤ ·) (f a) γ₀
    refine ⟨γ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact h₁
    · exact (hγ₀ i hi').trans h₂

private lemma isColimit_exists_rep_directed {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω]
    [Nonempty Ω] {Λ₁ : Type v} [Ring Λ₁] {G : Ω ⥤ ModuleCat.{v} Λ₁}
    {d : Cocone G} (hd : IsColimit d) (x : d.pt) :
    ∃ (α : Ω) (y : G.obj α), d.ι.app α y = x := by
  let S : Submodule Λ₁ d.pt :=
    { carrier := { z : d.pt | ∃ (α : Ω) (y : G.obj α), d.ι.app α y = z }
      add_mem' := by
        rintro _ _ ⟨α₁, y₁, rfl⟩ ⟨α₂, y₂, rfl⟩
        obtain ⟨γ, h₁, h₂⟩ := directed_of (· ≤ ·) α₁ α₂
        refine ⟨γ, G.map (homOfLE h₁) y₁ + G.map (homOfLE h₂) y₂, ?_⟩
        rw [map_add, show d.ι.app γ (G.map (homOfLE h₁) y₁) = d.ι.app α₁ y₁ from
          ConcreteCategory.congr_hom (d.w (homOfLE h₁)) y₁,
          show d.ι.app γ (G.map (homOfLE h₂) y₂) = d.ι.app α₂ y₂ from
          ConcreteCategory.congr_hom (d.w (homOfLE h₂)) y₂]
      zero_mem' := ⟨Classical.arbitrary Ω, 0, map_zero _⟩
      smul_mem' := fun r _ ⟨α, y, h⟩ ↦ ⟨α, r • y, by rw [map_smul, h]⟩ }
  let dS : Cocone G :=
    { pt := ModuleCat.of Λ₁ S
      ι :=
        { app := fun α ↦ ModuleCat.ofHom <|
            LinearMap.codRestrict S (d.ι.app α).hom fun y ↦ ⟨α, y, rfl⟩
          naturality := fun {_ _} f ↦ by
            ext y; exact Subtype.ext (ConcreteCategory.congr_hom (d.w f) y) } }
  let incl : ModuleCat.of Λ₁ S ⟶ d.pt := ModuleCat.ofHom S.subtype
  have hcomp : hd.desc dS ≫ incl = 𝟙 d.pt := by
    apply hd.hom_ext; intro α; rw [← Category.assoc, hd.fac, Category.comp_id]; ext y; rfl
  have hx : incl (hd.desc dS x) = x := by simpa using ConcreteCategory.congr_hom hcomp x
  rcases (hd.desc dS x).2 with ⟨α, y, hy⟩
  exact ⟨α, y, hy.trans hx⟩

private def uliftModuleFunctor {Λ₁ : Type v} [Ring Λ₁] :
    ModuleCat.{v} Λ₁ ⥤ ModuleCat.{max u v} Λ₁ where
  obj M := ModuleCat.of Λ₁ (ULift.{u} M)
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ ULift.up (f.hom x.down)
      map_add' := fun x y ↦ congrArg ULift.up (map_add f.hom x.down y.down)
      map_smul' := fun r x ↦ congrArg ULift.up (map_smul f.hom r x.down) }

private lemma isColimit_ι_eq_zero_iff_directed {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω]
    [Nonempty Ω] {Λ₁ : Type v} [Ring Λ₁] {G : Ω ⥤ ModuleCat.{v} Λ₁}
    {d : Cocone G} (hd : IsColimit d) (α : Ω) (y : G.obj α) :
    d.ι.app α y = 0 ↔ ∃ (β : Ω) (h : α ≤ β), G.map (homOfLE h) y = 0 := by
  constructor
  · intro hzero
    by_contra hne
    push Not at hne
    have : IsFiltered Ω := isFiltered_of_directed
    let G' : Ω ⥤ ModuleCat.{max u v} Λ₁ := G ⋙ uliftModuleFunctor.{u, v}
    let cQ : Cocone G' := ModuleCat.FilteredColimits.colimitCocone G'
    let q : cQ.pt := cQ.ι.app α (ULift.up y)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hq' := hq0.trans (ModuleCat.FilteredColimits.colimit_zero_eq G' α)
      obtain ⟨β, f, g, hfg⟩ :=
        (Types.FilteredColimit.isColimit_eq_iff (G' ⋙ forget (ModuleCat.{max u v} Λ₁))
          (Types.TypeMax.colimitCoconeIsColimit (G' ⋙ forget (ModuleCat.{max u v} Λ₁)))).mp hq'
      have hle : α ≤ β := leOfHom f
      rw [show f = homOfLE hle from Subsingleton.elim _ _] at hfg
      have h0 : (G'.map g).hom (0 : G'.obj α) = 0 := map_zero _
      change (G'.map (homOfLE hle)).hom (ULift.up y) = (G'.map g).hom (0 : G'.obj α) at hfg
      rw [h0] at hfg
      exact hne β hle (congrArg ULift.down hfg)
    let I : Ideal Λ₁ := LinearMap.ker (LinearMap.toSpanSingleton Λ₁ cQ.pt q)
    let Q₀ : ModuleCat.{v} Λ₁ := ModuleCat.of Λ₁ (Λ₁ ⧸ I)
    let f₀ : Q₀ →ₗ[Λ₁] cQ.pt := Submodule.liftQ I (LinearMap.toSpanSingleton Λ₁ cQ.pt q) le_rfl
    have hf₀_inj : Function.Injective f₀ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ]; simp [I]
    obtain ⟨E, hE_inj, j, hj_mono⟩ := EnoughInjectives.presentation Q₀
    have : CategoryTheory.Injective E := hE_inj
    have hE_mod : Module.Injective Λ₁ E :=
      Module.injective_module_of_injective_object (R := Λ₁) (M := (E : Type v))
    obtain ⟨φ, hφ⟩ := (Module.Baer.of_injective hE_mod).extension_property f₀ hf₀_inj j.hom
    have hφq : φ q ≠ 0 := by
      have h1 : f₀ (Submodule.Quotient.mk (1 : Λ₁)) = q := by
        change LinearMap.toSpanSingleton Λ₁ cQ.pt q 1 = q; simp
      have hφ1 : φ q = j.hom (Submodule.Quotient.mk (1 : Λ₁)) := by
        rw [← h1]; exact LinearMap.congr_fun hφ (Submodule.Quotient.mk (1 : Λ₁))
      rw [hφ1]; intro hj0
      have hj_inj : Function.Injective j.hom := (ModuleCat.mono_iff_injective j).mp hj_mono
      have hmk0 : (Submodule.Quotient.mk (1 : Λ₁) : Λ₁ ⧸ I) = 0 := hj_inj (by simpa using hj0)
      exact hq_ne (by simpa using LinearMap.mem_ker.mp ((Submodule.Quotient.mk_eq_zero I).mp hmk0))
    let liftHom (β : Ω) : G.obj β →ₗ[Λ₁] G'.obj β :=
      { toFun := ULift.up, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let e : Cocone G :=
      { pt := E
        ι :=
          { app := fun β ↦ ModuleCat.ofHom (φ.comp ((cQ.ι.app β).hom.comp (liftHom β)))
            naturality := fun {_ _} f ↦ by
              ext z; exact congrArg φ (ConcreteCategory.congr_hom (cQ.w f) (ULift.up z)) } }
    have hfac := ConcreteCategory.congr_hom (hd.fac e α) y
    have hlhs : hd.desc e (d.ι.app α y) = 0 := by rw [hzero, map_zero]
    exact hφq ((rfl : e.ι.app α y = φ q).symm.trans (hfac.symm.trans hlhs))
  · rintro ⟨β, h, hy⟩
    have w : d.ι.app β (G.map (homOfLE h) y) = d.ι.app α y :=
      ConcreteCategory.congr_hom (d.w (homOfLE h)) y
    rw [hy, map_zero] at w
    exact w.symm

private def isColimit_of_directed_criteria {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω]
    {Λ₁ : Type v} [Ring Λ₁] {G : Ω ⥤ ModuleCat.{v} Λ₁} (d : Cocone G)
    (hsurj : ∀ x : d.pt, ∃ (α : Ω) (y : G.obj α), d.ι.app α y = x)
    (hker : ∀ (α : Ω) (y : G.obj α), d.ι.app α y = 0 →
      ∃ (β : Ω) (h : α ≤ β), G.map (homOfLE h) y = 0) :
    IsColimit d := by
  have hcompat : ∀ (s : Cocone G) {α₁ α₂ : Ω} (y₁ : G.obj α₁) (y₂ : G.obj α₂),
      d.ι.app α₁ y₁ = d.ι.app α₂ y₂ → s.ι.app α₁ y₁ = s.ι.app α₂ y₂ := by
    intro s α₁ α₂ y₁ y₂ hEq
    obtain ⟨γ, h₁, h₂⟩ := directed_of (· ≤ ·) α₁ α₂
    have hdiff : d.ι.app γ (G.map (homOfLE h₁) y₁ - G.map (homOfLE h₂) y₂) = 0 := by
      rw [map_sub, show d.ι.app γ (G.map (homOfLE h₁) y₁) = d.ι.app α₁ y₁ from
          ConcreteCategory.congr_hom (d.w (homOfLE h₁)) y₁,
        show d.ι.app γ (G.map (homOfLE h₂) y₂) = d.ι.app α₂ y₂ from
          ConcreteCategory.congr_hom (d.w (homOfLE h₂)) y₂, hEq, sub_self]
    obtain ⟨δ, hγ, hδ⟩ := hker γ _ hdiff
    have h1 : G.map (homOfLE hγ) (G.map (homOfLE h₁) y₁) = G.map (homOfLE (h₁.trans hγ)) y₁ := by
      simpa using (ConcreteCategory.congr_hom (G.map_comp (homOfLE h₁) (homOfLE hγ)) y₁).symm
    have h2 : G.map (homOfLE hγ) (G.map (homOfLE h₂) y₂) = G.map (homOfLE (h₂.trans hγ)) y₂ := by
      simpa using (ConcreteCategory.congr_hom (G.map_comp (homOfLE h₂) (homOfLE hγ)) y₂).symm
    rw [map_sub, h1, h2] at hδ
    rw [← show s.ι.app δ (G.map (homOfLE (h₁.trans hγ)) y₁) = s.ι.app α₁ y₁ from
        ConcreteCategory.congr_hom (s.w (homOfLE (h₁.trans hγ))) y₁,
      ← show s.ι.app δ (G.map (homOfLE (h₂.trans hγ)) y₂) = s.ι.app α₂ y₂ from
        ConcreteCategory.congr_hom (s.w (homOfLE (h₂.trans hγ))) y₂, sub_eq_zero.mp hδ]
  refine
    { desc := fun s ↦ ModuleCat.ofHom
        { toFun := fun x ↦ s.ι.app (hsurj x).choose (hsurj x).choose_spec.choose
          map_add' := fun x₁ x₂ ↦ by
            set α₁ := (hsurj x₁).choose; set y₁ := (hsurj x₁).choose_spec.choose
            set α₂ := (hsurj x₂).choose; set y₂ := (hsurj x₂).choose_spec.choose
            obtain ⟨γ, h₁, h₂⟩ := directed_of (· ≤ ·) α₁ α₂
            have hsum : d.ι.app γ (G.map (homOfLE h₁) y₁ + G.map (homOfLE h₂) y₂) = x₁ + x₂ := by
              rw [map_add, show d.ι.app γ (G.map (homOfLE h₁) y₁) = d.ι.app α₁ y₁ from
                  ConcreteCategory.congr_hom (d.w (homOfLE h₁)) y₁,
                show d.ι.app γ (G.map (homOfLE h₂) y₂) = d.ι.app α₂ y₂ from
                  ConcreteCategory.congr_hom (d.w (homOfLE h₂)) y₂,
                (hsurj x₁).choose_spec.choose_spec, (hsurj x₂).choose_spec.choose_spec]
            have hEq := hcompat s (hsurj (x₁ + x₂)).choose_spec.choose
              (G.map (homOfLE h₁) y₁ + G.map (homOfLE h₂) y₂)
              ((hsurj (x₁ + x₂)).choose_spec.choose_spec.trans hsum.symm)
            rw [hEq, map_add, show s.ι.app γ (G.map (homOfLE h₁) y₁) = s.ι.app α₁ y₁ from
                ConcreteCategory.congr_hom (s.w (homOfLE h₁)) y₁,
              show s.ι.app γ (G.map (homOfLE h₂) y₂) = s.ι.app α₂ y₂ from
                ConcreteCategory.congr_hom (s.w (homOfLE h₂)) y₂]
          map_smul' := fun r x ↦ by
            set α := (hsurj x).choose; set y := (hsurj x).choose_spec.choose
            have hsmul : d.ι.app α (r • y) = r • x := by
              rw [map_smul, (hsurj x).choose_spec.choose_spec]
            simpa [map_smul] using hcompat s (hsurj (r • x)).choose_spec.choose (r • y)
              ((hsurj (r • x)).choose_spec.choose_spec.trans hsmul.symm) }
      fac := fun s α ↦ by ext y; exact hcompat s _ y (hsurj (d.ι.app α y)).choose_spec.choose_spec
      uniq := fun s m hm ↦ by
        ext x; obtain ⟨α, y, rfl⟩ := hsurj x
        exact (ConcreteCategory.congr_hom (hm α) y).trans
          (hcompat s _ y (hsurj (d.ι.app α y)).choose_spec.choose_spec).symm }

end DirectedColimitAPI

/-! ### Claim 1 and Appendix Propositions A1–A2 -/

section FreePresentationsAndDirectLimits

variable {Λ : Type u} [Ring Λ]

/-- Pointwise freeness and short exactness of the canonical free-presentation direct system
`0 → F ⋙ M(-) → F ⋙ P(-) → F → 0`. -/
theorem claim_1 {Ω : Type u} [PartialOrder Ω] (F : Ω ⥤ ModuleCat.{u} Λ) :
    (∀ γ : Ω, Module.Free Λ ((freePresDirectSystemShortComplex F).X₂.obj γ)) ∧
      (∀ γ : Ω,
        ((freePresDirectSystemShortComplex F).map
          ((evaluation Ω (ModuleCat.{u} Λ)).obj γ)).ShortExact) :=
  ⟨fun γ ↦ freePresObj_free (F.obj γ), fun γ ↦ freePresShortComplex_shortExact (F.obj γ)⟩

/-- The canonical homomorphism `τ : colimit (F ⋙ P(-)) ⟶ P(colimit F)`. -/
def freePresColimitMap {Ω : Type u} [PartialOrder Ω] (F : Ω ⥤ ModuleCat.{u} Λ) :
    colimit (F ⋙ freePresFunctor) ⟶ freePresObj (colimit F) :=
  colimit.desc (F ⋙ freePresFunctor) (freePresFunctor.mapCocone (colimit.cocone F))

@[simp]
lemma ι_freePresColimitMap {Ω : Type u} [PartialOrder Ω] (F : Ω ⥤ ModuleCat.{u} Λ) (γ : Ω) :
    colimit.ι (F ⋙ freePresFunctor) γ ≫ freePresColimitMap F = freePresMap (colimit.ι F γ) :=
  colimit.ι_desc _ γ

/-- The canonical free presentation functor `A ↦ P(A)` preserves directed colimits. -/
theorem freePresFunctor_preservesColimit
    (Ω : Type u) [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ) :
    PreservesColimit F (freePresFunctor (Λ := Λ)) := by
  classical
  refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F) ?_
  let c := colimit.cocone F
  have hc : IsColimit c := colimit.isColimit F
  refine isColimit_of_directed_criteria (freePresFunctor.mapCocone c) ?_ ?_
  · intro f
    let f₀ : c.pt →₀ Λ := f
    choose α_of a_of ha_of using fun y : c.pt ↦ isColimit_exists_rep_directed hc y
    obtain ⟨α, hα⟩ := exists_upper_bound_finset f₀.support α_of
    let term (y : { y // y ∈ f₀.support }) : freePresObj (F.obj α) :=
      Finsupp.single (F.map (homOfLE (hα y.1 y.2)) (a_of y.1)) (f₀ y.1)
    refine ⟨α, ∑ y ∈ f₀.support.attach, term y, ?_⟩
    have hsum : freePresMap (c.ι.app α) (∑ y ∈ f₀.support.attach, term y) = f₀ := by
      rw [map_sum]
      have hterm : ∀ y : { y // y ∈ f₀.support },
          freePresMap (c.ι.app α) (term y) = Finsupp.single y.1 (f₀ y.1) := by
        intro y; dsimp only [term]; rw [freePresMap_single]
        have w : c.ι.app α (F.map (homOfLE (hα y.1 y.2)) (a_of y.1)) =
            c.ι.app (α_of y.1) (a_of y.1) :=
          ConcreteCategory.congr_hom (c.w (homOfLE (hα y.1 y.2))) (a_of y.1)
        rw [w, ha_of y.1]
      simp_rw [hterm]
      change (∑ x ∈ f₀.support.attach, Finsupp.single x.1 (f₀ x.1)) = f₀
      rw [Finset.sum_attach (f := fun y ↦ Finsupp.single y (f₀ y))]
      exact Finsupp.sum_single f₀
    exact hsum
  · intro α f hf
    let f₀ : F.obj α →₀ Λ := f
    have hf₀ : Finsupp.mapDomain (c.ι.app α).hom f₀ = 0 := by rw [← freePresMap_apply]; exact hf
    let pairs := (f₀.support ×ˢ f₀.support).filter fun p ↦ c.ι.app α p.1 = c.ι.app α p.2
    have hpair : ∀ p : F.obj α × F.obj α, ∃ β : Ω, c.ι.app α p.1 = c.ι.app α p.2 →
        ∃ h : α ≤ β, F.map (homOfLE h) p.1 = F.map (homOfLE h) p.2 := by
      intro p
      by_cases hp : c.ι.app α p.1 = c.ι.app α p.2
      · obtain ⟨β, h, hβ⟩ := (isColimit_ι_eq_zero_iff_directed hc α (p.1 - p.2)).mp
          (by rw [map_sub, hp, sub_self])
        rw [map_sub, sub_eq_zero] at hβ; exact ⟨β, fun _ ↦ ⟨h, hβ⟩⟩
      · exact ⟨α, fun h ↦ (hp h).elim⟩
    choose β_of hβ_of using hpair
    obtain ⟨γ₀, hγ₀⟩ := exists_upper_bound_finset pairs β_of
    obtain ⟨β, hαβ, hγβ⟩ := directed_of (· ≤ ·) α γ₀
    refine ⟨β, hαβ, ?_⟩
    have hzero : Finsupp.mapDomain (F.map (homOfLE hαβ)).hom f₀ = 0 := by
      apply Finsupp.ext; intro z
      rw [Finsupp.mapDomain_apply, Finsupp.zero_apply]
      simp only [Finsupp.sum, Finsupp.single_apply]
      by_cases hz : ∃ a₀ ∈ f₀.support, F.map (homOfLE hαβ) a₀ = z
      · obtain ⟨a₀, ha₀, rfl⟩ := hz
        have h0 : (Finsupp.mapDomain (c.ι.app α).hom f₀) (c.ι.app α a₀) = 0 := by
          rw [hf₀, Finsupp.zero_apply]
        rw [Finsupp.mapDomain_apply] at h0; simp only [Finsupp.sum, Finsupp.single_apply] at h0
        refine Eq.trans ?_ h0
        apply Finset.sum_congr rfl; intro a ha
        have hiff : F.map (homOfLE hαβ) a = F.map (homOfLE hαβ) a₀ ↔
            c.ι.app α a = c.ι.app α a₀ := by
          constructor
          · intro heq
            rw [← show c.ι.app β (F.map (homOfLE hαβ) a) = c.ι.app α a from
                ConcreteCategory.congr_hom (c.w (homOfLE hαβ)) a,
              ← show c.ι.app β (F.map (homOfLE hαβ) a₀) = c.ι.app α a₀ from
                ConcreteCategory.congr_hom (c.w (homOfLE hαβ)) a₀, heq]
          · intro heq
            obtain ⟨h₁, hEq₁⟩ := hβ_of (a, a₀) heq
            have h₂ : β_of (a, a₀) ≤ β :=
              (hγ₀ (a, a₀) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha₀⟩, heq⟩)).trans
                hγβ
            rw [show F.map (homOfLE hαβ) a = F.map (homOfLE h₂) (F.map (homOfLE h₁) a) by
                simpa using ConcreteCategory.congr_hom (F.map_comp (homOfLE h₁) (homOfLE h₂)) a,
              show F.map (homOfLE hαβ) a₀ = F.map (homOfLE h₂) (F.map (homOfLE h₁) a₀) by
                simpa using ConcreteCategory.congr_hom (F.map_comp (homOfLE h₁) (homOfLE h₂)) a₀,
              hEq₁]
        by_cases hcond : (c.ι.app α).hom a = (c.ι.app α).hom a₀
        · simp [hcond, hiff.mpr hcond]
        · simp [hcond, show (F.map (homOfLE hαβ)).hom a ≠ (F.map (homOfLE hαβ)).hom a₀ from
            fun h ↦ hcond (hiff.mp h)]
      · push Not at hz; exact Finset.sum_eq_zero fun a ha ↦ by simp [hz a ha]
    have hzero' : freePresMap (F.map (homOfLE hαβ)) f₀ = 0 := by rw [freePresMap_apply]; exact hzero
    exact hzero'

private def isColimit_freePres_mapCocone
    {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω] (F : Ω ⥤ ModuleCat.{u} Λ) :
    IsColimit (freePresFunctor.mapCocone (colimit.cocone F)) := by
  have : PreservesColimit F (freePresFunctor (Λ := Λ)) := freePresFunctor_preservesColimit Ω F
  exact isColimitOfPreserves freePresFunctor (colimit.isColimit F)

/-- For every directed diagram `F`, the canonical map `τ : colimit (F ⋙ P(-)) ⟶ P(colimit F)`
is an isomorphism. -/
theorem proposition_A1_tau_isIso {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ) :
    IsIso (freePresColimitMap F) := by
  let e : colimit (F ⋙ freePresFunctor) ≅ freePresObj (colimit F) :=
    (colimit.isColimit (F ⋙ freePresFunctor)).coconePointUniqueUpToIso
      (isColimit_freePres_mapCocone F)
  have he : e.hom = freePresColimitMap F := by
    apply colimit.hom_ext; intro γ
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit (F ⋙ freePresFunctor))
      (isColimit_freePres_mapCocone F) γ).trans (ι_freePresColimitMap F γ).symm
  rw [← he]; infer_instance

/-- Canonical isomorphism `colimit (F ⋙ P(-)) ≅ P(colimit F)` for a directed diagram `F`. -/
def freePresColimitIso {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ) :
    colimit (F ⋙ freePresFunctor) ≅ freePresObj (colimit F) :=
  let _ := proposition_A1_tau_isIso F; asIso (freePresColimitMap F)

/-- The canonical homomorphism `θ : colimit (F ⋙ M(-)) ⟶ M(colimit F)`. -/
def freePresKerColimitMap {Ω : Type u} [PartialOrder Ω] (F : Ω ⥤ ModuleCat.{u} Λ) :
    colimit (F ⋙ freePresKerFunctor) ⟶ freePresKer (colimit F) :=
  colimit.desc (F ⋙ freePresKerFunctor) (freePresKerFunctor.mapCocone (colimit.cocone F))

@[simp]
lemma ι_freePresKerColimitMap {Ω : Type u} [PartialOrder Ω] (F : Ω ⥤ ModuleCat.{u} Λ) (γ : Ω) :
    colimit.ι (F ⋙ freePresKerFunctor) γ ≫ freePresKerColimitMap F =
      freePresKerMap (colimit.ι F γ) :=
  colimit.ι_desc _ γ

/-- The canonical syzygy functor `A ↦ M(A) = ker(P(A) → A)` preserves directed colimits. -/
theorem freePresKerFunctor_preservesColimit
    (Ω : Type u) [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ) :
    PreservesColimit F (freePresKerFunctor (Λ := Λ)) := by
  let c := colimit.cocone F
  have hc : IsColimit c := colimit.isColimit F
  have hcP : IsColimit (freePresFunctor.mapCocone c) := isColimit_freePres_mapCocone F
  refine preservesColimit_of_preserves_colimit_cocone hc
    (isColimit_of_directed_criteria (freePresKerFunctor.mapCocone c) ?_ ?_)
  · rintro ⟨x, hx⟩
    obtain ⟨α, p, hp⟩ := isColimit_exists_rep_directed hcP x
    let p₀ : freePresObj (F.obj α) := p
    have hp₀ : freePresMap (c.ι.app α) p₀ = x := hp
    have hq0 : c.ι.app α (freePresSurj (F.obj α) p₀) = 0 := by
      have hnat := ConcreteCategory.congr_hom (freePresMap_surj (c.ι.app α)) p₀
      change freePresSurj c.pt (freePresMap (c.ι.app α) p₀) =
        c.ι.app α (freePresSurj (F.obj α) p₀) at hnat
      rw [← hnat, hp₀]; exact hx
    obtain ⟨β, h, hβ⟩ := (isColimit_ι_eq_zero_iff_directed hc α _).mp hq0
    let p' : freePresObj (F.obj β) := freePresMap (F.map (homOfLE h)) p₀
    have hp'_mem : p' ∈ LinearMap.ker (freePresSurj (F.obj β)).hom := by
      rw [LinearMap.mem_ker]
      have hnat := ConcreteCategory.congr_hom (freePresMap_surj (F.map (homOfLE h))) p₀
      change freePresSurj (F.obj β) p' = F.map (homOfLE h) (freePresSurj (F.obj α) p₀) at hnat
      rw [hnat, hβ]
    let q : freePresKer (F.obj β) := ⟨p', hp'_mem⟩
    have hval : (freePresKerMap (c.ι.app β) q).1 = x := by
      rw [freePresKerMap_val]
      exact (ConcreteCategory.congr_hom ((freePresFunctor.mapCocone c).w (homOfLE h)) p₀).trans hp₀
    exact ⟨β, q, Subtype.ext hval⟩
  · intro α x hx
    let x₀ : freePresKer (F.obj α) := x
    have hxP : (freePresFunctor.mapCocone c).ι.app α x₀.1 = 0 := by
      change freePresMap (c.ι.app α) x₀.1 = 0
      rw [← freePresKerMap_val (c.ι.app α) x₀]; exact congrArg Subtype.val hx
    obtain ⟨β, h, hβ⟩ := (isColimit_ι_eq_zero_iff_directed hcP α x₀.1).mp hxP
    have hval : (freePresKerMap (F.map (homOfLE h)) x₀).1 = 0 := by
      rw [freePresKerMap_val]; exact hβ
    exact ⟨β, h, Subtype.ext hval⟩

private def isColimit_freePresKer_mapCocone
    {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω] (F : Ω ⥤ ModuleCat.{u} Λ) :
    IsColimit (freePresKerFunctor.mapCocone (colimit.cocone F)) := by
  have : PreservesColimit F (freePresKerFunctor (Λ := Λ)) :=
    freePresKerFunctor_preservesColimit Ω F
  exact isColimitOfPreserves freePresKerFunctor (colimit.isColimit F)

/-- For every directed diagram `F`, the canonical map `θ : colimit (F ⋙ M(-)) ⟶ M(colimit F)`
is an isomorphism. -/
theorem proposition_A2_theta_isIso {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ) :
    IsIso (freePresKerColimitMap F) := by
  let e : colimit (F ⋙ freePresKerFunctor) ≅ freePresKer (colimit F) :=
    (colimit.isColimit (F ⋙ freePresKerFunctor)).coconePointUniqueUpToIso
      (isColimit_freePresKer_mapCocone F)
  have he : e.hom = freePresKerColimitMap F := by
    apply colimit.hom_ext; intro γ
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit (F ⋙ freePresKerFunctor)) (isColimit_freePresKer_mapCocone F) γ).trans
        (ι_freePresKerColimitMap F γ).symm
  rw [← he]; infer_instance

/-- Canonical isomorphism `colimit (F ⋙ M(-)) ≅ M(colimit F)` for a directed diagram `F`. -/
def freePresKerColimitIso {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ) :
    colimit (F ⋙ freePresKerFunctor) ≅ freePresKer (colimit F) :=
  let _ := proposition_A2_theta_isIso F; asIso (freePresKerColimitMap F)

/-- Direct limits over nonempty directed posets preserve the canonical free-presentation short
exact sequence, and the colimit of the free systems is free. -/
theorem claim_2 {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ) :
    ((freePresDirectSystemShortComplex F).map colim).ShortExact ∧
      Module.Free Λ ↥(colimit (F ⋙ freePresFunctor)) := by
  refine ⟨directLimit_shortExact (freePresDirectSystemShortComplex F) (claim_1 F).2, ?_⟩
  have : Module.Free Λ (freePresObj (colimit F)) := freePresObj_free (colimit F)
  exact Module.Free.of_equiv (freePresColimitIso F).toLinearEquiv.symm

end FreePresentationsAndDirectLimits

/-! ### Claim 3, Comparison Diagram, and Theorem 2.1 -/

section Claim3AndTheorem21

section Claim3AndDiagram

variable {Λ : Type u} [Ring Λ] {Λ₁ : Type v} [Ring Λ₁] [UnivLE.{u, v}]
variable {Ω : Type u} [PartialOrder Ω]

/-- The induced homomorphism `τ̂ : colimit ((F ⋙ P(-)) ⋙ T) ⟶ T(P(colimit F))` sending
`c^γ(x) + N ↦ T(τ^γ)(x)`. -/
def tauHat (F : Ω ⥤ ModuleCat.{u} Λ) (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) :
    colimit ((F ⋙ freePresFunctor) ⋙ T) ⟶ T.obj (freePresObj (colimit F)) :=
  colimit.desc ((F ⋙ freePresFunctor) ⋙ T)
    (T.mapCocone (freePresFunctor.mapCocone (colimit.cocone F)))

/-- The induced homomorphism `θ̂ : colimit ((F ⋙ M(-)) ⋙ T) ⟶ T(M(colimit F))` sending
`c^γ(x) + N ↦ T(θ^γ)(x)`. -/
def thetaHat (F : Ω ⥤ ModuleCat.{u} Λ) (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) :
    colimit ((F ⋙ freePresKerFunctor) ⋙ T) ⟶ T.obj (freePresKer (colimit F)) :=
  colimit.desc ((F ⋙ freePresKerFunctor) ⋙ T)
    (T.mapCocone (freePresKerFunctor.mapCocone (colimit.cocone F)))

@[simp]
lemma ι_tauHat (F : Ω ⥤ ModuleCat.{u} Λ) (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) (γ : Ω) :
    colimit.ι ((F ⋙ freePresFunctor) ⋙ T) γ ≫ tauHat F T =
      T.map (freePresMap (colimit.ι F γ)) :=
  colimit.ι_desc _ γ

@[simp]
lemma ι_thetaHat (F : Ω ⥤ ModuleCat.{u} Λ) (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) (γ : Ω) :
    colimit.ι ((F ⋙ freePresKerFunctor) ⋙ T) γ ≫ thetaHat F T =
      T.map (freePresKerMap (colimit.ι F γ)) :=
  colimit.ι_desc _ γ

/-- Factorization `T(τ) ∘ σ^T_P = τ̂`. -/
theorem claim_3_i (F : Ω ⥤ ModuleCat.{u} Λ) (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) :
    colimitComparison (F ⋙ freePresFunctor) T ≫ T.map (freePresColimitMap F) = tauHat F T := by
  apply colimit.hom_ext; intro γ
  rw [← Category.assoc, ι_colimitComparison, ← T.map_comp, ι_freePresColimitMap, ι_tauHat]; rfl

/-- Factorization `T(θ) ∘ σ^T_M = θ̂`. -/
theorem claim_3_ii (F : Ω ⥤ ModuleCat.{u} Λ) (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) :
    colimitComparison (F ⋙ freePresKerFunctor) T ≫ T.map (freePresKerColimitMap F) =
      thetaHat F T := by
  apply colimit.hom_ext; intro γ
  rw [← Category.assoc, ι_colimitComparison, ← T.map_comp, ι_freePresKerColimitMap, ι_thetaHat]; rfl

/-- Commutativity of the left square of the comparison diagram for `T` applied to the canonical
free-presentation direct system. -/
lemma diagram_satelite_comm_left (F : Ω ⥤ ModuleCat.{u} Λ)
    (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) :
    colim.map (Functor.whiskerRight (freePresDirectSystemShortComplex F).f T) ≫ tauHat F T =
      thetaHat F T ≫ T.map (freePresIncl (colimit F)) := by
  apply colimit.hom_ext; intro γ
  have h1 := congrArg (· ≫ tauHat F T)
    (colimit.ι_map (Functor.whiskerRight (freePresDirectSystemShortComplex F).f T) γ)
  have h2 : T.map (freePresIncl (F.obj γ)) ≫
      (colimit.ι ((F ⋙ freePresFunctor) ⋙ T) γ ≫ tauHat F T) =
      T.map (freePresIncl (F.obj γ) ≫ freePresMap (colimit.ι F γ)) :=
    (congrArg (T.map (freePresIncl (F.obj γ)) ≫ ·) (ι_tauHat F T γ)).trans (T.map_comp _ _).symm
  have h3 : (colimit.ι ((F ⋙ freePresKerFunctor) ⋙ T) γ ≫ thetaHat F T) ≫
      T.map (freePresIncl (colimit F)) =
      T.map (freePresKerMap (colimit.ι F γ) ≫ freePresIncl (colimit F)) :=
    (congrArg (· ≫ T.map (freePresIncl (colimit F))) (ι_thetaHat F T γ)).trans (T.map_comp _ _).symm
  have hmid : T.map (freePresIncl (F.obj γ) ≫ freePresMap (colimit.ι F γ)) =
      T.map (freePresKerMap (colimit.ι F γ) ≫ freePresIncl (colimit F)) :=
    congrArg T.map (freePresKerMap_incl (colimit.ι F γ)).symm
  exact (Category.assoc _ _ _).symm.trans
    (h1.trans ((Category.assoc _ _ _).trans (h2.trans (hmid.trans (h3.symm.trans
      (Category.assoc _ _ _))))))

/-- Commutativity of the right square of the comparison diagram for `T` applied to the canonical
free-presentation direct system. -/
lemma diagram_satelite_comm_right (F : Ω ⥤ ModuleCat.{u} Λ)
    (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) :
    colim.map (Functor.whiskerRight (freePresDirectSystemShortComplex F).g T) ≫
        colimitComparison F T =
      tauHat F T ≫ T.map (freePresSurj (colimit F)) := by
  apply colimit.hom_ext; intro γ
  have h1 := congrArg (· ≫ colimitComparison F T)
    (colimit.ι_map (Functor.whiskerRight (freePresDirectSystemShortComplex F).g T) γ)
  have h2 : T.map (freePresSurj (F.obj γ)) ≫
      (colimit.ι (F ⋙ T) γ ≫ colimitComparison F T) =
      T.map (freePresSurj (F.obj γ) ≫ colimit.ι F γ) :=
    (congrArg (T.map (freePresSurj (F.obj γ)) ≫ ·) (ι_colimitComparison F T γ)).trans
      (T.map_comp _ _).symm
  have h3 : (colimit.ι ((F ⋙ freePresFunctor) ⋙ T) γ ≫ tauHat F T) ≫
      T.map (freePresSurj (colimit F)) =
      T.map (freePresMap (colimit.ι F γ) ≫ freePresSurj (colimit F)) :=
    (congrArg (· ≫ T.map (freePresSurj (colimit F))) (ι_tauHat F T γ)).trans (T.map_comp _ _).symm
  have hmid : T.map (freePresSurj (F.obj γ) ≫ colimit.ι F γ) =
      T.map (freePresMap (colimit.ι F γ) ≫ freePresSurj (colimit F)) :=
    congrArg T.map (freePresMap_surj (colimit.ι F γ)).symm
  exact (Category.assoc _ _ _).symm.trans
    (h1.trans ((Category.assoc _ _ _).trans (h2.trans (hmid.trans (h3.symm.trans
      (Category.assoc _ _ _))))))

end Claim3AndDiagram

variable {Λ : Type u} [Ring Λ] {Λ₁ : Type v} [Ring Λ₁]

private lemma directed_jointly_surjective_of_rightExact_proj
    (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) [T.Additive]
    (hRight : IsRightExact T) (hProj : IsTypeLSigmaStarOnProjectives T)
    {Ω : Type u} [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    {F : Ω ⥤ ModuleCat.{u} Λ} {c : Cocone F} (hc : IsColimit c) (x : T.obj c.pt) :
    ∃ (α : Ω) (y : T.obj (F.obj α)), T.map (c.ι.app α) y = x := by
  have hsurj : Function.Surjective (T.map (freePresSurj c.pt)).hom :=
    (ModuleCat.epi_iff_surjective _).mp
      ((isRightExact_iff T).mp hRight (freePresShortComplex c.pt)
        (freePresShortComplex_shortExact c.pt)).2
  obtain ⟨p, hp⟩ := hsurj x
  have : PreservesColimit F (freePresFunctor (Λ := Λ)) := freePresFunctor_preservesColimit Ω F
  have hcP : IsColimit (freePresFunctor.mapCocone c) := isColimitOfPreserves freePresFunctor hc
  have : PreservesColimit (F ⋙ freePresFunctor) T :=
    (isTypeLSigmaStarOnProjectives_iff T).mp hProj Ω (F ⋙ freePresFunctor) fun α ↦
      freePresObj_projective (F.obj α)
  have hTP : IsColimit (T.mapCocone (freePresFunctor.mapCocone c)) := isColimitOfPreserves T hcP
  obtain ⟨α, p₀, hp₀⟩ := isColimit_exists_rep_directed hTP p
  let p₀' : T.obj (freePresObj (F.obj α)) := p₀
  have hp₀' : T.map (freePresMap (c.ι.app α)) p₀' = p := hp₀
  refine ⟨α, T.map (freePresSurj (F.obj α)) p₀', ?_⟩
  have h := ConcreteCategory.congr_hom (show T.map (freePresSurj (F.obj α)) ≫ T.map (c.ι.app α) =
      T.map (freePresMap (c.ι.app α)) ≫ T.map (freePresSurj c.pt) by
    rw [← T.map_comp, ← T.map_comp, freePresMap_surj]) p₀'
  change T.map (c.ι.app α) (T.map (freePresSurj (F.obj α)) p₀') =
    T.map (freePresSurj c.pt) (T.map (freePresMap (c.ι.app α)) p₀') at h
  rw [h, hp₀', hp]

/-- If a covariant right exact additive functor `T` commutes with direct limits of projective
modules, then `T` is of type `L\Sigma^*` (commutes with all directed direct limits). -/
theorem theorem_2_1 (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) [T.Additive]
    (hRight : IsRightExact T) (hProj : IsTypeLSigmaStarOnProjectives T) :
    IsTypeLSigmaStar T := by
  rw [isTypeLSigmaStar_iff]
  intro Ω _ _ _ F
  let c := colimit.cocone F
  have hc : IsColimit c := colimit.isColimit F
  have hcP : IsColimit (freePresFunctor.mapCocone c) := isColimit_freePres_mapCocone F
  have hcM : IsColimit (freePresKerFunctor.mapCocone c) := isColimit_freePresKer_mapCocone F
  have : PreservesColimit (F ⋙ freePresFunctor) T :=
    (isTypeLSigmaStarOnProjectives_iff T).mp hProj Ω (F ⋙ freePresFunctor) fun α ↦
      freePresObj_projective (F.obj α)
  have hTP : IsColimit (T.mapCocone (freePresFunctor.mapCocone c)) := isColimitOfPreserves T hcP
  refine preservesColimit_of_preserves_colimit_cocone hc
    (isColimit_of_directed_criteria (T.mapCocone c) ?_ ?_)
  · exact directed_jointly_surjective_of_rightExact_proj T hRight hProj hc
  · intro α x hx
    have hsurjα : Function.Surjective (T.map (freePresSurj (F.obj α))).hom :=
      (ModuleCat.epi_iff_surjective _).mp
        ((isRightExact_iff T).mp hRight (freePresShortComplex (F.obj α))
          (freePresShortComplex_shortExact (F.obj α))).2
    obtain ⟨p₀, hp₀⟩ := hsurjα x
    let p : T.obj (freePresObj c.pt) := T.map (freePresMap (c.ι.app α)) p₀
    have hq0 : (T.map (freePresSurj c.pt)).hom p = 0 := by
      have h := ConcreteCategory.congr_hom
        (show T.map (freePresMap (c.ι.app α)) ≫ T.map (freePresSurj c.pt) =
            T.map (freePresSurj (F.obj α)) ≫ T.map (c.ι.app α) by
          rw [← T.map_comp, ← T.map_comp, freePresMap_surj]) p₀
      change (T.map (freePresSurj c.pt)).hom p =
        T.map (c.ι.app α) (T.map (freePresSurj (F.obj α)) p₀) at h
      rw [h, hp₀]; exact hx
    have hTex := ((isRightExact_iff T).mp hRight
      (freePresShortComplex c.pt) (freePresShortComplex_shortExact c.pt)).1
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hTex p hq0
    let w' : T.obj (freePresKer c.pt) := w
    have hw' : T.map (freePresIncl c.pt) w' = p := hw
    obtain ⟨γ, u, hu⟩ := directed_jointly_surjective_of_rightExact_proj T hRight hProj hcM w'
    obtain ⟨δ, hαδ, hγδ⟩ := directed_of (· ≤ ·) α γ
    let p₁ : T.obj (freePresObj (F.obj δ)) := T.map (freePresMap (F.map (homOfLE hαδ))) p₀
    let u₁ : T.obj (freePresKer (F.obj δ)) := T.map (freePresKerMap (F.map (homOfLE hγδ))) u
    have hdiff0 : (T.mapCocone (freePresFunctor.mapCocone c)).ι.app δ
        (T.map (freePresIncl (F.obj δ)) u₁ - p₁) = 0 := by
      have wp : T.map (freePresMap (c.ι.app δ)) p₁ = p :=
        ConcreteCategory.congr_hom ((T.mapCocone (freePresFunctor.mapCocone c)).w (homOfLE hαδ)) p₀
      have hnat : T.map (freePresIncl (F.obj δ)) ≫ T.map (freePresMap (c.ι.app δ)) =
          T.map (freePresKerMap (c.ι.app δ)) ≫ T.map (freePresIncl c.pt) := by
        rw [← T.map_comp, ← T.map_comp, ← freePresKerMap_incl]; rfl
      have wu₁ := ConcreteCategory.congr_hom hnat u₁
      have wu₂ : T.map (freePresKerMap (c.ι.app δ)) u₁ = w' :=
        (ConcreteCategory.congr_hom
          ((T.mapCocone (freePresKerFunctor.mapCocone c)).w (homOfLE hγδ)) u).trans hu
      change T.map (freePresMap (c.ι.app δ)) (T.map (freePresIncl (F.obj δ)) u₁) =
        T.map (freePresIncl c.pt) (T.map (freePresKerMap (c.ι.app δ)) u₁) at wu₁
      change T.map (freePresMap (c.ι.app δ)) (T.map (freePresIncl (F.obj δ)) u₁ - p₁) = 0
      rw [map_sub, wp, wu₁, wu₂, hw', sub_self]
    obtain ⟨β, hδβ, hβ⟩ := (isColimit_ι_eq_zero_iff_directed hTP δ _).mp hdiff0
    have hβ' : T.map (freePresMap (F.map (homOfLE hδβ)))
        (T.map (freePresIncl (F.obj δ)) u₁ - p₁) = 0 := hβ
    refine ⟨β, hαδ.trans hδβ, ?_⟩
    have hqβ := congrArg (T.map (freePresSurj (F.obj β))).hom hβ'
    rw [map_zero, map_sub, map_sub] at hqβ
    have hterm1 : (T.map (freePresSurj (F.obj β))).hom
        (T.map (freePresMap (F.map (homOfLE hδβ))) (T.map (freePresIncl (F.obj δ)) u₁)) = 0 := by
      have h0 : freePresIncl (F.obj δ) ≫ freePresSurj (F.obj δ) = 0 :=
        (freePresShortComplex (F.obj δ)).zero
      have hcomp : T.map (freePresIncl (F.obj δ)) ≫
          T.map (freePresMap (F.map (homOfLE hδβ))) ≫ T.map (freePresSurj (F.obj β)) = 0 := by
        rw [← T.map_comp, ← T.map_comp, freePresMap_surj, ← Category.assoc, h0,
          Limits.zero_comp, T.map_zero]
      simpa using ConcreteCategory.congr_hom hcomp u₁
    have hterm2 : (T.map (freePresSurj (F.obj β))).hom
        (T.map (freePresMap (F.map (homOfLE hδβ))) p₁) =
        T.map (F.map (homOfLE (hαδ.trans hδβ))) x := by
      have hp_comp : T.map (freePresMap (F.map (homOfLE hδβ))) p₁ =
          T.map (freePresMap (F.map (homOfLE (hαδ.trans hδβ)))) p₀ :=
        (ConcreteCategory.congr_hom
          ((F ⋙ freePresFunctor ⋙ T).map_comp (homOfLE hαδ) (homOfLE hδβ)) p₀).symm
      have h := ConcreteCategory.congr_hom
        (show T.map (freePresMap (F.map (homOfLE (hαδ.trans hδβ)))) ≫
            T.map (freePresSurj (F.obj β)) =
            T.map (freePresSurj (F.obj α)) ≫ T.map (F.map (homOfLE (hαδ.trans hδβ))) by
          rw [← T.map_comp, ← T.map_comp, freePresMap_surj]) p₀
      change (T.map (freePresSurj (F.obj β))).hom
          (T.map (freePresMap (F.map (homOfLE (hαδ.trans hδβ)))) p₀) =
        T.map (F.map (homOfLE (hαδ.trans hδβ))) (T.map (freePresSurj (F.obj α)) p₀) at h
      rw [hp_comp, h, hp₀]
    rw [hterm1, hterm2, zero_sub, neg_eq_zero] at hqβ
    exact hqβ

/-- Comparison-morphism form of the main theorem: the canonical comparison morphism `σ^T_A` is an
isomorphism for every covariant right exact additive functor `T` commuting with direct limits of
projective modules. -/
theorem theorem_2_1_colimitComparison [UnivLE.{u, v}]
    (T : ModuleCat.{u} Λ ⥤ ModuleCat.{v} Λ₁) [T.Additive]
    (hRight : IsRightExact T) (hProj : IsTypeLSigmaStarOnProjectives T)
    (Ω : Type u) [PartialOrder Ω] [IsDirectedOrder Ω] [Nonempty Ω]
    (F : Ω ⥤ ModuleCat.{u} Λ) :
    IsIso (colimitComparison F T) :=
  (isTypeLSigmaStar_iff_isIso_colimitComparison T).mp (theorem_2_1 T hRight hProj) Ω F

/-- Non-vacuity witness for the main theorem, witnessed by the identity functor
`𝟭 (ModuleCat.{0} ℤ)`. -/
theorem theorem_2_1_nonvacuous :
    ∃ (T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) (_ : T.Additive),
      Nontrivial (T.obj (ModuleCat.of ℤ ℤ)) ∧ IsRightExact T ∧
        IsTypeLSigmaStarOnProjectives T ∧ IsTypeLSigmaStar T :=
  let T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := 𝟭 (ModuleCat.{0} ℤ)
  have hL : IsTypeLSigmaStar T := (isTypeLSigmaStar_iff T).mpr fun _ _ _ _ _ ↦ inferInstance
  ⟨T, inferInstance, inferInstance, (isRightExact_iff T).mpr fun _ hS ↦ ⟨hS.exact, hS.epi_g⟩,
    isTypeLSigmaStarOnProjectives_of_isTypeLSigmaStar T hL, hL⟩

end Claim3AndTheorem21

end Papers.arxiv_2006_03938
