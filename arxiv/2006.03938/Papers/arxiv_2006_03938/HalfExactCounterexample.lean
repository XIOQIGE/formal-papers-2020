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

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2006_03938.Defs

/-!
# Counterexample to the Literal Half-Exact Wording of Theorem 2.1

This module constructs a Case-1 counterexample and formal disproof to the literal wording of
Theorem 2.1 (, `main.tex:282-284`, `arXiv:2006.03938v5`), which states that
every covariant half exact functor commuting with direct limits of projective modules is of type
`L\Sigma^*` (whereas the Abstract, Introduction, and proof of `arXiv:2006.03938v5` use right
exactness).

Over `Λ = Λ₁ = ℤ`, the covariant Hom functor `homModTwoSumFunctor := Hom_ℤ(⨁_ℕ ZMod 2, -)` is
additive, nontrivial, half exact (in fact left exact), and commutes with direct limits of
projective `ℤ`-modules (since every directed colimit of projective `ℤ`-modules is 2-torsion-free,
so `homModTwoSumFunctor` vanishes on them), yet fails to commute with the direct limit
`⨁_ℕ ZMod 2 = colim_n ⨁_{k < n} ZMod 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `modTwoSum`: the countably infinite direct sum `ModuleCat.of ℤ (ℕ →₀ ZMod 2)`.
- `homModTwoSumFunctor`: the covariant functor `Hom_ℤ(modTwoSum, -)` on `ModuleCat.{0} ℤ`.
- `homModTwoSumFunctor_nontrivial`: `homModTwoSumFunctor.obj modTwoSum` is nontrivial.
- `homModTwoSumFunctor_isHalfExact`: `homModTwoSumFunctor` is half exact.
- `homModTwoSumFunctor_isTypeLSigmaStarOnProjectives`: `homModTwoSumFunctor` commutes with direct
  limits of projective `ℤ`-modules.
- `homModTwoSumFunctor_not_isTypeLSigmaStar`: `homModTwoSumFunctor` is not of type `L\Sigma^*`.
- `theorem_2_1_halfExact_counterexample`, `disproof_theorem_2_1_halfExact`,
  `theorem_2_1_standing_hypotheses_inhabited`: counterexample, refutation of the literal
  half-exact statement, and joint non-vacuity witness for the standing hypotheses.
-/

public section

noncomputable section

namespace Papers.arxiv_2006_03938

open CategoryTheory CategoryTheory.Limits

/-- The countably infinite direct sum `⨁_ℕ (ℤ / 2ℤ)` as a `ℤ`-module. -/
@[expose]
def modTwoSum : ModuleCat.{0} ℤ :=
  ModuleCat.of ℤ (ℕ →₀ ZMod 2)

/-- The covariant Hom functor `Hom_ℤ(⨁_ℕ ZMod 2, -)` on `ModuleCat.{0} ℤ`. -/
@[expose]
def homModTwoSumFunctor : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ where
  obj A := ModuleCat.of ℤ (modTwoSum →ₗ[ℤ] A)
  map f := ModuleCat.ofHom
    { toFun := fun g ↦ f.hom.comp g
      map_add' := fun g₁ g₂ ↦ by
        apply LinearMap.ext
        intro x
        exact f.hom.map_add (g₁ x) (g₂ x)
      map_smul' := fun r g ↦ by
        apply LinearMap.ext
        intro x
        change f.hom (r • g x) = r • f.hom (g x)
        exact map_zsmul f.hom r (g x) }
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro x
    rfl
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro x
    rfl

@[simp]
lemma homModTwoSumFunctor_map_apply {A B : ModuleCat.{0} ℤ} (f : A ⟶ B)
    (g : modTwoSum →ₗ[ℤ] A) :
    (homModTwoSumFunctor.map f) (g : homModTwoSumFunctor.obj A) = f.hom.comp g :=
  rfl

/-- Additivity of `homModTwoSumFunctor`. -/
scoped instance instAdditiveHomModTwoSumFunctor : homModTwoSumFunctor.Additive where
  map_add := by
    intro _ _ _ _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    dsimp only [homModTwoSumFunctor]
    apply LinearMap.ext
    intro x
    rfl

/-- The module `Hom_ℤ(modTwoSum, modTwoSum)` is nontrivial (witnessed by `LinearMap.id ≠ 0`). -/
theorem homModTwoSumFunctor_nontrivial : Nontrivial (homModTwoSumFunctor.obj modTwoSum) := by
  let idMap : modTwoSum →ₗ[ℤ] modTwoSum := LinearMap.id
  refine nontrivial_of_ne (idMap : homModTwoSumFunctor.obj modTwoSum) 0 ?_
  intro h
  let e0 : ℕ →₀ ZMod 2 := Finsupp.single 0 (1 : ZMod 2)
  let eval0 (φ : homModTwoSumFunctor.obj modTwoSum) : ZMod 2 :=
    let φ' : modTwoSum →ₗ[ℤ] modTwoSum := φ
    let y : ℕ →₀ ZMod 2 := φ' e0
    y 0
  have h0 : eval0 idMap = eval0 0 := congrArg eval0 h
  have h1 : (1 : ZMod 2) = 0 := by
    have hL : eval0 idMap = (1 : ZMod 2) := by
      change ((Finsupp.single (0 : ℕ) (1 : ZMod 2)) : ℕ →₀ ZMod 2) 0 = 1
      exact Finsupp.single_eq_same
    have hR : eval0 0 = (0 : ZMod 2) := rfl
    exact hL.symm.trans (h0.trans hR)
  exact absurd h1 (by decide)

/-- Because `Hom_ℤ(modTwoSum, -)` is left exact, it is in particular half exact. -/
theorem homModTwoSumFunctor_isHalfExact : IsHalfExact homModTwoSumFunctor := by
  rw [isHalfExact_iff]
  intro S hS
  rw [ShortComplex.moduleCat_exact_iff]
  intro g hg
  let g' : modTwoSum →ₗ[ℤ] S.X₂ := g
  have hinj : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  have hex : ∀ m : modTwoSum, ∃ a : S.X₁, S.f.hom a = g' m := by
    intro m
    refine (ShortComplex.moduleCat_exact_iff S).mp hS.exact (g' m) ?_
    have hg' : S.g.hom.comp g' = 0 := hg
    exact LinearMap.congr_fun hg' m
  choose φ hφ using hex
  let lift : modTwoSum →ₗ[ℤ] S.X₁ :=
    { toFun := φ
      map_add' := fun x y ↦ hinj <| by
        rw [S.f.hom.map_add, hφ (x + y), g'.map_add, hφ x, hφ y]
      map_smul' := fun r x ↦ hinj <| by
        rw [RingHom.id_apply, hφ _, S.f.hom.map_smul, g'.map_smul, hφ x] }
  refine ⟨lift, ?_⟩
  apply LinearMap.ext
  intro m
  exact hφ m

private lemma isFiltered_of_directed {Ω : Type*} [PartialOrder Ω] [IsDirectedOrder Ω]
    [Nonempty Ω] : IsFiltered Ω where
  cocone_objs x y := by
    obtain ⟨z, hx, hy⟩ := directed_of (· ≤ ·) x y
    exact ⟨z, homOfLE hx, homOfLE hy, trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := inferInstance

private lemma projective_two_torsion_free (P : ModuleCat.{0} ℤ) [Projective P] (x : P)
    (hx : (2 : ℤ) • x = 0) : x = 0 := by
  have hepi : Epi (freePresSurj P) :=
    (ModuleCat.epi_iff_surjective (freePresSurj P)).mpr (freePresSurj_surjective P)
  let s : P ⟶ freePresObj P := Projective.factorThru (𝟙 P) (freePresSurj P)
  have hs : s ≫ freePresSurj P = 𝟙 P := Projective.factorThru_comp (𝟙 P) (freePresSurj P)
  let sx : P →₀ ℤ := s x
  have hs2 : (2 : ℤ) • sx = 0 := by
    change (2 : ℤ) • s x = 0
    rw [← map_zsmul, hx, map_zero]
  have hs0 : sx = 0 := by
    apply Finsupp.ext
    intro a
    have ha : (2 : ℤ) * sx a = 0 := by
      have h2 := congrArg (fun f : P →₀ ℤ ↦ f a) hs2
      simpa using h2
    exact (Int.mul_eq_zero.mp ha).resolve_left (by decide)
  have hcomp := ConcreteCategory.congr_hom hs x
  change (freePresSurj P) (s x) = x at hcomp
  have hsx0 : s x = 0 := hs0
  rw [← hcomp, hsx0, map_zero]

private lemma modTwoSum_two_smul_eq_zero (m : modTwoSum) : (2 : ℤ) • m = 0 := by
  dsimp only [modTwoSum] at m ⊢
  apply Finsupp.ext
  intro k
  change (2 : ℤ) • m k = 0
  have hz : ∀ z : ZMod 2, (2 : ℤ) • z = 0 := by decide
  exact hz (m k)

private lemma homModTwoSum_subsingleton_of_two_torsion_free (M : ModuleCat.{0} ℤ)
    (htf : ∀ x : M, (2 : ℤ) • x = 0 → x = 0) :
    Subsingleton (homModTwoSumFunctor.obj M) := by
  refine ⟨fun g₁ g₂ ↦ ?_⟩
  have hzero : ∀ g : modTwoSum →ₗ[ℤ] M, g = 0 := by
    intro g
    ext m
    apply htf (g m)
    rw [← map_zsmul, modTwoSum_two_smul_eq_zero m, map_zero]
  exact (hzero g₁).trans (hzero g₂).symm

private def isColimitOfSubsingleton {J : Type*} [Category J] {G : J ⥤ ModuleCat.{0} ℤ}
    (c : Cocone G) (hobj : ∀ j : J, Subsingleton (G.obj j)) (hpt : Subsingleton c.pt) :
    IsColimit c where
  desc _ := 0
  fac _ j := by
    ext x
    rw [@Subsingleton.elim _ (hobj j) x 0, map_zero, map_zero]
  uniq _ _ _ := by
    ext x
    rw [@Subsingleton.elim _ hpt x 0, map_zero, map_zero]

/-- `homModTwoSumFunctor` commutes with direct limits of projective `ℤ`-modules, because every
such direct limit is 2-torsion-free and `homModTwoSumFunctor` vanishes on 2-torsion-free modules. -/
theorem homModTwoSumFunctor_isTypeLSigmaStarOnProjectives :
    IsTypeLSigmaStarOnProjectives homModTwoSumFunctor := by
  rw [isTypeLSigmaStarOnProjectives_iff]
  intro Ω _ _ _ F hProj
  have : IsFiltered Ω := isFiltered_of_directed
  let c : Cocone F := colimit.cocone F
  have hc : IsColimit c := colimit.isColimit F
  have ht : IsColimit ((forget (ModuleCat.{0} ℤ)).mapCocone c) :=
    isColimitOfPreserves (forget (ModuleCat.{0} ℤ)) hc
  have hcolim_tf : ∀ x : c.pt, (2 : ℤ) • x = 0 → x = 0 := by
    intro x hx
    obtain ⟨α, y, hy⟩ := Types.jointly_surjective_of_isColimit ht x
    have hy' : c.ι.app α y = x := hy
    have heq : ((forget (ModuleCat.{0} ℤ)).mapCocone c).ι.app α ((2 : ℤ) • y) =
        ((forget (ModuleCat.{0} ℤ)).mapCocone c).ι.app α (0 : F.obj α) := by
      change c.ι.app α ((2 : ℤ) • y) = c.ι.app α 0
      rw [map_zsmul, hy', hx, map_zero]
    obtain ⟨β, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht ((2 : ℤ) • y) 0).mp heq
    have h2 : (2 : ℤ) • (F.map f) y = 0 := by
      change (F.map f) ((2 : ℤ) • y) = (F.map f) 0 at hf
      rwa [map_zsmul, map_zero] at hf
    have hprojβ : Projective (F.obj β) := hProj β
    have hFy : (F.map f) y = 0 := projective_two_torsion_free (F.obj β) ((F.map f) y) h2
    have hw := ConcreteCategory.congr_hom (c.w f) y
    change c.ι.app β ((F.map f) y) = c.ι.app α y at hw
    rw [← hy', ← hw, hFy, map_zero]
  refine preservesColimit_of_preserves_colimit_cocone hc ?_
  refine isColimitOfSubsingleton (homModTwoSumFunctor.mapCocone c) (fun α ↦ ?_) ?_
  · have hprojα : Projective (F.obj α) := hProj α
    exact homModTwoSum_subsingleton_of_two_torsion_free (F.obj α)
      (projective_two_torsion_free (F.obj α))
  · exact homModTwoSum_subsingleton_of_two_torsion_free c.pt hcolim_tf

private def truncSubmodule (n : ℕ) : Submodule ℤ (ℕ →₀ ZMod 2) where
  carrier := { f : ℕ →₀ ZMod 2 | ∀ k : ℕ, n ≤ k → f k = 0 }
  add_mem' hf hg k hk := by simp [hf k hk, hg k hk]
  zero_mem' _ _ := by simp
  smul_mem' _ f hf k hk := by simp [hf k hk]

private def truncDiagram : ℕ ⥤ ModuleCat.{0} ℤ where
  obj n := ModuleCat.of ℤ (truncSubmodule n)
  map {m n} h := ModuleCat.ofHom
    (Submodule.inclusion fun _ hf k hk ↦ hf k ((leOfHom h).trans hk))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private def truncCocone : Cocone truncDiagram where
  pt := modTwoSum
  ι :=
    { app := fun n ↦ ModuleCat.ofHom (truncSubmodule n).subtype
      naturality := fun _ _ _ ↦ by ext x; rfl }

private lemma mem_truncSubmodule_sup (f : ℕ →₀ ZMod 2) :
    f ∈ truncSubmodule (f.support.sup id + 1) := by
  intro k hk
  by_contra hne
  have hmem : k ∈ f.support := Finsupp.mem_support_iff.mpr hne
  have hle : k ≤ f.support.sup id := Finset.le_sup (f := id) hmem
  omega

private def truncCocone_isColimit : IsColimit truncCocone := by
  have hcompat : ∀ (s : Cocone truncDiagram) {m n : ℕ} (f : ℕ →₀ ZMod 2)
      (hm : f ∈ truncSubmodule m) (hn : f ∈ truncSubmodule n),
      s.ι.app m (⟨f, hm⟩ : truncSubmodule m) = s.ι.app n (⟨f, hn⟩ : truncSubmodule n) := by
    intro s m n f hm hn
    have wm := ConcreteCategory.congr_hom (s.w (homOfLE (le_max_left m n)))
      (⟨f, hm⟩ : truncSubmodule m)
    have wn := ConcreteCategory.congr_hom (s.w (homOfLE (le_max_right m n)))
      (⟨f, hn⟩ : truncSubmodule n)
    exact wm.symm.trans wn
  refine
    { desc := fun s ↦ ModuleCat.ofHom
        { toFun := fun f ↦
            s.ι.app (f.support.sup id + 1) (⟨f, mem_truncSubmodule_sup f⟩ : truncSubmodule _)
          map_add' := fun f g ↦ by
            let N := max (max (f.support.sup id + 1) (g.support.sup id + 1))
              ((f + g).support.sup id + 1)
            have hf : f ∈ truncSubmodule N := fun k hk ↦
              mem_truncSubmodule_sup f k ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hk)
            have hg : g ∈ truncSubmodule N := fun k hk ↦
              mem_truncSubmodule_sup g k ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hk)
            have hfg : f + g ∈ truncSubmodule N := (truncSubmodule N).add_mem hf hg
            let xN : truncDiagram.obj N := (⟨f, hf⟩ : truncSubmodule N)
            let yN : truncDiagram.obj N := (⟨g, hg⟩ : truncSubmodule N)
            let xyN : truncDiagram.obj N := (⟨f + g, hfg⟩ : truncSubmodule N)
            have hxy : xyN = xN + yN := rfl
            rw [hcompat s (f + g) (mem_truncSubmodule_sup (f + g)) hfg,
              hcompat s f (mem_truncSubmodule_sup f) hf,
              hcompat s g (mem_truncSubmodule_sup g) hg]
            exact (congrArg (s.ι.app N).hom hxy).trans ((s.ι.app N).hom.map_add xN yN)
          map_smul' := fun r f ↦ by
            let N := max (f.support.sup id + 1) ((r • f).support.sup id + 1)
            have hf : f ∈ truncSubmodule N := fun k hk ↦
              mem_truncSubmodule_sup f k ((le_max_left _ _).trans hk)
            have hrf : r • f ∈ truncSubmodule N := (truncSubmodule N).smul_mem r hf
            let xN : truncDiagram.obj N := (⟨f, hf⟩ : truncSubmodule N)
            let rxN : truncDiagram.obj N := (⟨r • f, hrf⟩ : truncSubmodule N)
            have hrx : rxN = r • xN := rfl
            rw [hcompat s (r • f) (mem_truncSubmodule_sup (r • f)) hrf,
              hcompat s f (mem_truncSubmodule_sup f) hf]
            exact (congrArg (s.ι.app N).hom hrx).trans ((s.ι.app N).hom.map_smul r xN) }
      fac := fun s n ↦ by
        ext x
        exact hcompat s x.1 (mem_truncSubmodule_sup x.1) x.2
      uniq := fun s m hm ↦ by
        ext f
        have hfac := ConcreteCategory.congr_hom (hm (f.support.sup id + 1))
          (⟨f, mem_truncSubmodule_sup f⟩ : truncSubmodule _)
        exact hfac }

/-- `homModTwoSumFunctor` does not commute with all directed colimits: it fails to preserve
`modTwoSum = colim_n (truncSubmodule n)`. -/
theorem homModTwoSumFunctor_not_isTypeLSigmaStar :
    ¬ IsTypeLSigmaStar homModTwoSumFunctor := by
  intro hL
  have : PreservesColimit truncDiagram homModTwoSumFunctor :=
    (isTypeLSigmaStar_iff homModTwoSumFunctor).mp hL ℕ truncDiagram
  have hcT : IsColimit (homModTwoSumFunctor.mapCocone truncCocone) :=
    isColimitOfPreserves homModTwoSumFunctor truncCocone_isColimit
  have ht : IsColimit ((forget (ModuleCat.{0} ℤ)).mapCocone
      (homModTwoSumFunctor.mapCocone truncCocone)) :=
    isColimitOfPreserves (forget (ModuleCat.{0} ℤ)) hcT
  let idHom : homModTwoSumFunctor.obj modTwoSum := (LinearMap.id : modTwoSum →ₗ[ℤ] modTwoSum)
  obtain ⟨n, g, hg⟩ := Types.jointly_surjective_of_isColimit ht idHom
  let g' : modTwoSum →ₗ[ℤ] truncSubmodule n := g
  have hcomp : (truncSubmodule n).subtype.comp g' = LinearMap.id := hg
  let m₀ : ℕ →₀ ZMod 2 := Finsupp.single n (1 : ZMod 2)
  have hval : (g' m₀).1 = m₀ :=
    LinearMap.congr_fun hcomp m₀
  have hzero : (g' m₀).1 n = 0 := (g' m₀).2 n le_rfl
  have hone : m₀ n = 1 := Finsupp.single_eq_same
  have h01 : (0 : ZMod 2) = 1 := by rw [← hzero, hval, hone]
  exact absurd h01 (by decide)

/-- Concrete counterexample over `Λ = Λ₁ = ℤ` to the literal half-exact wording of Theorem 2.1
(`main.tex:282-284`, `arXiv:2006.03938v5`). -/
theorem theorem_2_1_halfExact_counterexample :
    ∃ (T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) (_ : T.Additive),
      IsHalfExact T ∧ IsTypeLSigmaStarOnProjectives T ∧ ¬ IsTypeLSigmaStar T :=
  ⟨homModTwoSumFunctor, instAdditiveHomModTwoSumFunctor,
    homModTwoSumFunctor_isHalfExact, homModTwoSumFunctor_isTypeLSigmaStarOnProjectives,
    homModTwoSumFunctor_not_isTypeLSigmaStar⟩

/-- Disproof of the literal half-exact statement of Theorem 2.1 (,
`main.tex:282-284`, `arXiv:2006.03938v5`): a covariant additive half exact functor commuting with
direct limits of projective modules need not be of type `L\Sigma^*`. -/
theorem disproof_theorem_2_1_halfExact :
    ¬ (∀ (Λ : Type 0) [Ring Λ] (Λ₁ : Type 0) [Ring Λ₁]
      (T : ModuleCat.{0} Λ ⥤ ModuleCat.{0} Λ₁) [T.Additive],
      IsHalfExact T → IsTypeLSigmaStarOnProjectives T → IsTypeLSigmaStar T) := by
  intro h
  exact homModTwoSumFunctor_not_isTypeLSigmaStar
    (h ℤ ℤ homModTwoSumFunctor homModTwoSumFunctor_isHalfExact
      homModTwoSumFunctor_isTypeLSigmaStarOnProjectives)

/-- Joint non-vacuity witness for the standing hypotheses of the literal half-exact statement of
Theorem 2.1: `ℤ` is nontrivial and `homModTwoSumFunctor` is a nontrivial covariant additive half
exact functor commuting with direct limits of projective modules. -/
theorem theorem_2_1_standing_hypotheses_inhabited :
    Nontrivial ℤ ∧
      ∃ (T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) (_ : T.Additive),
        IsHalfExact T ∧ IsTypeLSigmaStarOnProjectives T ∧
          ∃ A : ModuleCat.{0} ℤ, Nontrivial (T.obj A) :=
  ⟨inferInstance, homModTwoSumFunctor, instAdditiveHomModTwoSumFunctor,
    homModTwoSumFunctor_isHalfExact, homModTwoSumFunctor_isTypeLSigmaStarOnProjectives,
    modTwoSum, homModTwoSumFunctor_nontrivial⟩

end Papers.arxiv_2006_03938
