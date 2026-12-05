module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Pardo G. and Gabriel A. Silva,
   "A category theory approach using preradicals to model information flows in networks",
   arXiv:2012.02886 (v1), https://arxiv.org/abs/2012.02886. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.CategoryTheory.PathCategory.Basic
public import Papers.arxiv_2012_02886.Preradicals
public import Papers.arxiv_2012_02886.DiagramPreradicals

import Mathlib.Data.Fintype.Lattice

/-!
# Preradicals and Their Interpretation as Network Information Flows

Formalization of Section 5 (lines 428–560) of Sebastian Pardo G. and
Gabriel A. Silva, *A category theory approach using preradicals to model information flows in
networks* (`main.tex`, `arXiv:2012.02886v1`), over any associative
unital ring `R` under standard Lean axioms:
1. **Multi-arrow quiver path diagrams** (lines 432–434): preservation of path composition and
   parallel channels under `preradicalDiagram σ F` and `preradicalDiagramι σ F`.
2. **Single-preradical direct-sum aggregation** (lines 435–473): `binaryInputMap`,
   `binarySinglePreradicalMap`, `directSumInputMap`, `directSumSinglePreradicalMap`, exact image
   formulas, `preradicalDirectSumIso` compatibility, and `Fin n` bounds.
3. **Multi-preradical join aggregation** (lines 474–513): individual squares,
   `binaryJoinPreradicalMap`, `multiPreradicalDirectSumInclusion`, `multiPreradicalDirectSumMap`,
   and exact image joins bounded by `σ ⊔ τ` and `⨆ i, σ i` (plus `Fin n` specialization).
4. **Multi-connection network flow and source subsets** (Figure 1, lines 514–559):
   source projections on `∀ i, A i`, two-stage and single-channel flow, `sourceSubsetSubmodule`,
   `sourceSubsetSubmoduleEquiv`, and `networkExtendedDiagram` on `NetworkNode V S_src S_sink`.
5. **Concrete benchmarks over `ℤ`**: strict join and parallel-arrow aggregation witnesses.

## Main declarations
- `quiverPathPreradical_comm`, `quiverArrowPreradical_comm`, `quiverPathPreradical_comp`,
  `quiverParallelArrows_preradical_iSup_le`, `quiverParallelArrows_preradical_map_eq_iff`
- `binaryInputMap`, `binarySinglePreradicalMap`, `binarySinglePreradicalMap_comm`,
  `binaryInputMap_preradical_map_eq`, `binaryInputMap_preradical_sup_le`, `directSumInputMap`,
  `directSumSinglePreradicalMap`, `directSumSinglePreradicalMap_comm`,
  `directSumSinglePreradicalMap_comp_preradicalDirectSumIso`, `directSumInputMap_preradical_map_eq`,
  `directSumInputMap_preradical_iSup_le`, `finDirectSumInputMap_preradical_map_eq`
- `binaryMultiPreradical_individual_comm`, `binaryJoinPreradicalMap`,
  `binaryJoinPreradicalMap_comm`, `binaryJoinPreradical_apply_eq_sup`,
  `binaryJoinPreradical_map_eq`, `binaryJoinPreradical_map_le`, `multiPreradical_individual_comm`,
  `multiPreradicalDirectSumInclusion`, `multiPreradicalDirectSumInclusion_injective`,
  `multiPreradicalDirectSumMap`, `multiPreradicalDirectSumMap_comm`,
  `multiPreradical_iSup_apply_eq`, `multiPreradicalDirectSum_range_eq`,
  `multiPreradicalDirectSum_range_le`, `finMultiPreradicalDirectSum_range_eq_and_le`
- `sourceProductProj_surjective`, `sourceProductFlow_single_map_top`,
  `sourceProductFlow_iSup_eq_range`, `sourceProductTwoStageFlow_eq`,
  `sourceProductSingleChannelFlow_eq`, `sourceProductSingleChannelFlow_le`,
  `sourceProductChannelRestrictionMap`, `sourceProductChannelRestrictionMap_comm`,
  `sourceProductChannelRestrictionMap_range_eq`, `sourceSubsetSubmodule`,
  `sourceSubsetSubmoduleEquiv`, `sourceSubsetSubmodule_map_proj_of_mem`,
  `sourceSubsetSubmodule_map_proj_of_notMem`, `sourceSubsetFlow_factorized_eq`,
  `sourceSubsetFlow_all_eq`, `NetworkNode`, `instQuiverNetworkNode`, `networkEmbedPath`,
  `networkExtendedDiagram`, `networkFactorizedPaths`, `networkExtendedDiagram_diagramAlpha_node`,
  `networkExtendedDiagram_diagramAlpha_comm`, `networkExtendedDiagram_diagramAlpha_subset_node`,
  `networkExtendedDiagram_diagramAlphaRestricted_subset_node`,
  `networkExtendedDiagram_diagramAlpha_subset_colimSink`,
  `networkExtendedDiagram_diagramAlpha_colimSink`
- `binaryJoinPreradical_int_strict_benchmark`, `ParallelChannelVertex`,
  `networkExtendedDiagram_parallel_int_strict_benchmark`

## Source correspondence
- `main.tex` (`arXiv:2012.02886v1`), Section 5 (lines 428–560): lines 432–434
  (`quiverPathPreradical_*`), lines 435–473 (`binaryInputMap`, `binarySinglePreradicalMap`,
  `directSumInputMap`, `directSumSinglePreradicalMap`, `finDirectSumInputMap_preradical_map_eq`),
  lines 474–513 (`binaryJoinPreradicalMap`, `multiPreradicalDirectSumInclusion`,
  `multiPreradicalDirectSumMap`, `finMultiPreradicalDirectSum_range_eq_and_le`), and lines 514–559
  (Figure 1, `sourceProduct*`, `sourceSubset*`, `NetworkNode`, `networkExtendedDiagram*`).

## Formalization notes
- **Formalization note on projection subscript (`arXiv:2012.02886v1`, Section 5, line 535)**:
  Line 535 writes $\sum_{r=1}^2 (h_r \circ \rho_1)(\lim(A))$ with subscript $1$ in place of
  $\rho_n$, whereas Figure 1 (line 522), line 536 ($\sum_{r=1}^2 h_r(A_n)$), and lines 541–542 use
  $h_r : A_n \to B_1$ composed with $\rho_n : \lim(A) \to A_n$. `sourceProductFlow_iSup_eq_range`
  formalizes the indexed family uniformly via `(f i e).comp (LinearMap.proj i)`.
-/

@[expose] public section
universe v u w v' u'
namespace Papers.arxiv_2012_02886
open CategoryTheory DirectSum

/-! ### Section 5.1: Multi-Arrow Quiver Path-Category Diagrams -/
section QuiverPathDiagrams
variable {V : Type u'} [Quiver.{v'} V] {R : Type u} [Ring R]
/-- Along any path `p` in `V`, `preradicalDiagram` and `preradicalDiagramι` form a commuting square.
-/
theorem quiverPathPreradical_comm (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : Paths V ⥤ ModuleCat.{v} R) {a b : V} (p : Quiver.Path a b) :
    (preradicalDiagram σ F).map p ≫ (preradicalDiagramι σ F).app b =
      (preradicalDiagramι σ F).app a ≫ F.map p := preradicalDiagram_comm σ F p
/-- Each quiver arrow `e : a ⟶ b` induces a commuting preradical square via `e.toPath`. -/
theorem quiverArrowPreradical_comm (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : Paths V ⥤ ModuleCat.{v} R) {a b : V} (e : a ⟶ b) :
    (preradicalDiagram σ F).map e.toPath ≫ (preradicalDiagramι σ F).app b =
      (preradicalDiagramι σ F).app a ≫ F.map e.toPath := preradicalDiagram_comm σ F e.toPath
/-- `preradicalDiagram σ F` preserves concatenation `p.comp q` of directed paths in `V`. -/
theorem quiverPathPreradical_comp (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : Paths V ⥤ ModuleCat.{v} R) {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (preradicalDiagram σ F).map (p.comp q) =
      (preradicalDiagram σ F).map p ≫ (preradicalDiagram σ F).map q :=
  (preradicalDiagram σ F).map_comp p q
/-- Across parallel arrows `e : a ⟶ b`, the join of transmitted `σ`-submodules lies in `σ(F b)`. -/
theorem quiverParallelArrows_preradical_iSup_le (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : Paths V ⥤ ModuleCat.{v} R) (a b : V) :
    (⨆ e : a ⟶ b, (σ (F.obj a)).map (F.map e.toPath).hom) ≤ σ (F.obj b) :=
  iSup_le fun e ↦ preradicalDiagram_map_le σ F e.toPath
/-- Parallel arrows `e₁, e₂ : a ⟶ b` induce equal restricted maps iff `F` agrees on `σ (F.obj a)`.
-/
theorem quiverParallelArrows_preradical_map_eq_iff (σ : ModuleCat.ModulePreradical.{v, u} R)
    (F : Paths V ⥤ ModuleCat.{v} R) {a b : V} (e₁ e₂ : a ⟶ b) :
    (preradicalDiagram σ F).map e₁.toPath = (preradicalDiagram σ F).map e₂.toPath ↔
      ∀ x ∈ σ (F.obj a), (F.map e₁.toPath).hom x = (F.map e₂.toPath).hom x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · let z : (preradicalDiagram σ F).obj a := ⟨x, hx⟩
    exact (preradicalDiagram_map_apply_coe σ F e₁.toPath z).symm.trans
      ((congrArg (fun g ↦ (g.hom z).1) h).trans (preradicalDiagram_map_apply_coe σ F e₂.toPath z))
  · apply ModuleCat.hom_ext; ext z : 1
    exact Subtype.ext ((preradicalDiagram_map_apply_coe σ F e₁.toPath z).trans
      ((h z.1 z.2).trans (preradicalDiagram_map_apply_coe σ F e₂.toPath z).symm))
end QuiverPathDiagrams

/-! ### Section 5.2: Binary and Indexed Direct-Sum Aggregation Under a Single Preradical -/
section BinarySinglePreradical
variable {R : Type u} [Ring R] {A₁ A₂ B : Type v} [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup B] [Module R B]
/-- Combined `R`-linear input-output map `A₁ × A₂ →ₗ[R] B` defined by `f₁.coprod f₂`. -/
def binaryInputMap (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) : A₁ × A₂ →ₗ[R] B := f₁.coprod f₂
lemma binaryInputMap_def (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    binaryInputMap f₁ f₂ = f₁.coprod f₂ := rfl
@[simp, grind =] theorem binaryInputMap_apply (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) (x : A₁ × A₂) :
    binaryInputMap f₁ f₂ x = f₁ x.1 + f₂ x.2 := rfl
@[simp, grind =] theorem binaryInputMap_comp_inl (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    (binaryInputMap f₁ f₂).comp (LinearMap.inl R A₁ A₂) = f₁ := LinearMap.coprod_inl f₁ f₂
@[simp, grind =] theorem binaryInputMap_comp_inr (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    (binaryInputMap f₁ f₂).comp (LinearMap.inr R A₁ A₂) = f₂ := LinearMap.coprod_inr f₁ f₂
private lemma map_prod_binaryInputMap (S₁ : Submodule R A₁) (S₂ : Submodule R A₂)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    (S₁.prod S₂).map (binaryInputMap f₁ f₂) = S₁.map f₁ ⊔ S₂.map f₂ := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx₁) (Submodule.mem_map_of_mem hx₂)
  · rintro _ ⟨x₁, hx₁, rfl⟩; exact ⟨(x₁, 0), ⟨hx₁, zero_mem S₂⟩, by simp⟩
  · rintro _ ⟨x₂, hx₂, rfl⟩; exact ⟨(0, x₂), ⟨zero_mem S₁, hx₂⟩, by simp⟩
/-- Restricted `R`-linear morphism `↥(σ A₁) × ↥(σ A₂) →ₗ[R] ↥(σ B)` induced by `binaryInputMap`. -/
def binarySinglePreradicalMap (σ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    ↥(σ (ModuleCat.of R A₁)) × ↥(σ (ModuleCat.of R A₂)) →ₗ[R] ↥(σ (ModuleCat.of R B)) :=
  (modulePreradicalRestrictionMap σ (ModuleCat.ofHom (binaryInputMap f₁ f₂))).comp
    (σ.prodEquiv A₁ A₂).toLinearMap
lemma binarySinglePreradicalMap_def (σ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    binarySinglePreradicalMap σ f₁ f₂ =
      (modulePreradicalRestrictionMap σ (ModuleCat.ofHom (binaryInputMap f₁ f₂))).comp
        (σ.prodEquiv A₁ A₂).toLinearMap := rfl
@[simp, grind =] theorem binarySinglePreradicalMap_apply_coe
    (σ : ModuleCat.ModulePreradical.{v, u} R) (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B)
    (y : ↥(σ (ModuleCat.of R A₁)) × ↥(σ (ModuleCat.of R A₂))) :
    (binarySinglePreradicalMap σ f₁ f₂ y : B) = f₁ y.1.1 + f₂ y.2.1 := by
  rw [binarySinglePreradicalMap_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    modulePreradicalRestrictionMap_apply_coe, σ.prodEquiv_apply_coe]; rfl
/-- Commutative inclusion square for binary aggregation under a single preradical `σ`. -/
theorem binarySinglePreradicalMap_comm (σ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    (σ (ModuleCat.of R B)).subtype.comp (binarySinglePreradicalMap σ f₁ f₂) =
      (binaryInputMap f₁ f₂).comp
        ((σ (ModuleCat.of R A₁)).subtype.prodMap (σ (ModuleCat.of R A₂)).subtype) :=
  LinearMap.ext fun y ↦ binarySinglePreradicalMap_apply_coe σ f₁ f₂ y
/-- Exact transmitted-information submodule equality `f(σ(A₁ ⊕ A₂)) = f₁(σ(A₁)) + f₂(σ(A₂))`. -/
theorem binaryInputMap_preradical_map_eq (σ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    (σ (ModuleCat.of R (A₁ × A₂))).map (binaryInputMap f₁ f₂) =
      (σ (ModuleCat.of R A₁)).map f₁ ⊔ (σ (ModuleCat.of R A₂)).map f₂ := by
  rw [σ.prod_eq A₁ A₂, map_prod_binaryInputMap]
/-- Upper bound `f₁(σ(A₁)) + f₂(σ(A₂)) ≤ σ(B)` for binary aggregation under `σ`. -/
theorem binaryInputMap_preradical_sup_le (σ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    (σ (ModuleCat.of R A₁)).map f₁ ⊔ (σ (ModuleCat.of R A₂)).map f₂ ≤ σ (ModuleCat.of R B) :=
  sup_le (σ.map_linearMap_le f₁) (σ.map_linearMap_le f₂)
end BinarySinglePreradical

section IndexedSinglePreradical
variable {R : Type u} [Ring R]
section GeneralIndex
variable {I : Type w} {A : I → Type v} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  {B : Type v} [AddCommGroup B] [Module R B]
/-- Upper bound `(⨆ i, f_i(σ(A i))) ≤ σ(B)` for indexed direct-sum aggregation under `σ`. -/
theorem directSumInputMap_preradical_iSup_le (σ : ModuleCat.ModulePreradical.{v, u} R)
    (f : ∀ i, A i →ₗ[R] B) :
    (⨆ i : I, (σ (ModuleCat.of R (A i))).map (f i)) ≤ σ (ModuleCat.of R B) :=
  iSup_le fun i ↦ σ.map_linearMap_le (f i)
section DecidableGeneralIndex
variable [DecidableEq I]
/-- Indexed direct-sum input-output map `(⨁ i, A i) →ₗ[R] B` defined via `DirectSum.toModule`. -/
def directSumInputMap (f : ∀ i, A i →ₗ[R] B) : (⨁ i, A i) →ₗ[R] B := DirectSum.toModule R I B f
lemma directSumInputMap_def (f : ∀ i, A i →ₗ[R] B) :
    directSumInputMap f = DirectSum.toModule R I B f := rfl
@[simp, grind =] theorem directSumInputMap_lof (f : ∀ i, A i →ₗ[R] B) (i : I) (x : A i) :
    directSumInputMap f (DirectSum.lof R I A i x) = f i x := DirectSum.toModule_lof R i x
@[simp, grind =] theorem directSumInputMap_comp_lof (f : ∀ i, A i →ₗ[R] B) (i : I) :
    (directSumInputMap f).comp (DirectSum.lof R I A i) = f i := by ext x; simp
end DecidableGeneralIndex
end GeneralIndex

private lemma subtype_comp_preradicalDirectSumIso_symm {I : Type w}
    {A : I → Type (max v w)} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (σ : ModuleCat.ModulePreradical.{max v w, u} R) :
    (σ (ModuleCat.of R (⨁ i, A i))).subtype.comp
        (preradicalDirectSumIso.{v, u, w} σ A).symm.toLinearMap =
      DirectSum.lmap (fun i ↦ (σ (ModuleCat.of R (A i))).subtype) :=
  LinearMap.ext fun y ↦ DFinsupp.ext fun i ↦
    preradicalDirectSumIso_symm_apply_coe.{v, u, w} σ A y i

section MaxUniverseIndex
variable {I : Type w} [DecidableEq I] {A : I → Type (max v w)} [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)] {B : Type (max v w)} [AddCommGroup B] [Module R B]
/-- Restricted `R`-linear morphism `(⨁ i, ↥(σ (A i))) →ₗ[R] ↥(σ B)` induced by `directSumInputMap`
for any `{I : Type w}` and `A : I → Type (max v w)` (including `Fin n` or `{I : Type v}`). -/
def directSumSinglePreradicalMap (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    (f : ∀ i, A i →ₗ[R] B) :
    (⨁ i, ↥(σ (ModuleCat.of R (A i)))) →ₗ[R] ↥(σ (ModuleCat.of R B)) :=
  (modulePreradicalRestrictionMap σ (ModuleCat.ofHom (directSumInputMap f))).comp
    (preradicalDirectSumIso.{v, u, w} σ A).symm.toLinearMap
lemma directSumSinglePreradicalMap_def (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    (f : ∀ i, A i →ₗ[R] B) :
    directSumSinglePreradicalMap.{v, u, w} σ f =
      (modulePreradicalRestrictionMap σ (ModuleCat.ofHom (directSumInputMap f))).comp
        (preradicalDirectSumIso.{v, u, w} σ A).symm.toLinearMap := rfl
@[simp, grind =] theorem directSumSinglePreradicalMap_apply_coe
    (σ : ModuleCat.ModulePreradical.{max v w, u} R) (f : ∀ i, A i →ₗ[R] B)
    (y : ⨁ i, ↥(σ (ModuleCat.of R (A i)))) :
    (directSumSinglePreradicalMap.{v, u, w} σ f y : B) =
      directSumInputMap f (DirectSum.lmap (fun i ↦ (σ (ModuleCat.of R (A i))).subtype) y) :=
  congrArg (directSumInputMap f)
    (LinearMap.congr_fun (subtype_comp_preradicalDirectSumIso_symm.{v, u, w} (A := A) σ) y)
@[simp, grind =] theorem directSumSinglePreradicalMap_lof_coe
    (σ : ModuleCat.ModulePreradical.{max v w, u} R) (f : ∀ i, A i →ₗ[R] B) (i : I)
    (z : ↥(σ (ModuleCat.of R (A i)))) :
    (directSumSinglePreradicalMap.{v, u, w} σ f
      (DirectSum.lof R I (fun j ↦ ↥(σ (ModuleCat.of R (A j)))) i z) : B) = f i z.1 := by
  rw [directSumSinglePreradicalMap_apply_coe, DirectSum.lmap_lof, directSumInputMap_lof]; rfl
/-- Commutative inclusion square for indexed direct-sum aggregation under `σ`. -/
theorem directSumSinglePreradicalMap_comm (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    (f : ∀ i, A i →ₗ[R] B) :
    (σ (ModuleCat.of R B)).subtype.comp (directSumSinglePreradicalMap.{v, u, w} σ f) =
      (directSumInputMap f).comp (DirectSum.lmap (fun i ↦ (σ (ModuleCat.of R (A i))).subtype)) :=
  LinearMap.ext fun y ↦ directSumSinglePreradicalMap_apply_coe.{v, u, w} σ f y
/-- Compatibility of `directSumSinglePreradicalMap σ f` with `preradicalDirectSumIso σ A`. -/
theorem directSumSinglePreradicalMap_comp_preradicalDirectSumIso
    (σ : ModuleCat.ModulePreradical.{max v w, u} R) (f : ∀ i, A i →ₗ[R] B) :
    (directSumSinglePreradicalMap.{v, u, w} σ f).comp
        (preradicalDirectSumIso.{v, u, w} σ A).toLinearMap =
      modulePreradicalRestrictionMap σ (ModuleCat.ofHom (directSumInputMap f)) := by
  ext x; rw [LinearMap.comp_apply, LinearEquiv.coe_coe, directSumSinglePreradicalMap_def,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
/-- Exact transmitted-information submodule equality `f(σ(⨁ i, A i)) = ⨆ i, f_i(σ(A i))`. -/
theorem directSumInputMap_preradical_map_eq (σ : ModuleCat.ModulePreradical.{max v w, u} R)
    (f : ∀ i, A i →ₗ[R] B) :
    (σ (ModuleCat.of R (⨁ i, A i))).map (directSumInputMap f) =
      ⨆ i : I, (σ (ModuleCat.of R (A i))).map (f i) := by
  rw [preradical_directSum_eq_iSup.{v, u, w} σ A, Submodule.map_iSup]
  exact iSup_congr fun i ↦ by rw [← Submodule.map_comp, directSumInputMap_comp_lof]
end MaxUniverseIndex

/-- Finite `Fin n`-indexed direct-sum aggregation formula and upper bound via `Finset.univ.sup`,
instantiating `directSumInputMap_preradical_map_eq` directly. -/
theorem finDirectSumInputMap_preradical_map_eq {n : ℕ} {A : Fin n → Type v}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] {B : Type v} [AddCommGroup B] [Module R B]
    (σ : ModuleCat.ModulePreradical.{v, u} R) (f : ∀ i, A i →ₗ[R] B) :
    (σ (ModuleCat.of R (⨁ i, A i))).map (directSumInputMap f) =
        (Finset.univ : Finset (Fin n)).sup (fun i ↦ (σ (ModuleCat.of R (A i))).map (f i)) ∧
      (Finset.univ : Finset (Fin n)).sup (fun i ↦ (σ (ModuleCat.of R (A i))).map (f i)) ≤
        σ (ModuleCat.of R B) := by
  rw [Finset.sup_univ_eq_iSup]
  exact ⟨directSumInputMap_preradical_map_eq.{v, u, 0} σ f,
    directSumInputMap_preradical_iSup_le σ f⟩
end IndexedSinglePreradical

/-! ### Section 5.3: Multi-Preradical Direct-Sum Aggregation and Join Bounds -/
section BinaryMultiPreradical
variable {R : Type u} [Ring R] {A₁ A₂ B : Type v} [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup B] [Module R B]
/-- Individual restriction-corestriction squares for `f₁, f₂` and `σ, τ`. -/
theorem binaryMultiPreradical_individual_comm (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    (σ (ModuleCat.of R B)).subtype.comp (modulePreradicalRestrictionMap σ (ModuleCat.ofHom f₁)) =
        f₁.comp (σ (ModuleCat.of R A₁)).subtype ∧
      (τ (ModuleCat.of R B)).subtype.comp (modulePreradicalRestrictionMap τ (ModuleCat.ofHom f₂)) =
        f₂.comp (τ (ModuleCat.of R A₂)).subtype :=
  ⟨subtype_comp_modulePreradicalRestrictionMap σ (ModuleCat.ofHom f₁),
    subtype_comp_modulePreradicalRestrictionMap τ (ModuleCat.ofHom f₂)⟩
/-- Combined `R`-linear restriction `↥(σ A₁) × ↥(τ A₂) →ₗ[R] ↥(σ B ⊔ τ B)` of `binaryInputMap`. -/
def binaryJoinPreradicalMap (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    ↥(σ (ModuleCat.of R A₁)) × ↥(τ (ModuleCat.of R A₂)) →ₗ[R]
      ↥(σ (ModuleCat.of R B) ⊔ τ (ModuleCat.of R B)) :=
  ((binaryInputMap f₁ f₂).comp
      ((σ (ModuleCat.of R A₁)).subtype.prodMap (τ (ModuleCat.of R A₂)).subtype)).codRestrict _
    fun y ↦ Submodule.add_mem_sup (σ.linearMap_mem f₁ y.1.2) (τ.linearMap_mem f₂ y.2.2)
lemma binaryJoinPreradicalMap_def (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    binaryJoinPreradicalMap σ τ f₁ f₂ =
      ((binaryInputMap f₁ f₂).comp
          ((σ (ModuleCat.of R A₁)).subtype.prodMap (τ (ModuleCat.of R A₂)).subtype)).codRestrict _
        fun y ↦ Submodule.add_mem_sup (σ.linearMap_mem f₁ y.1.2) (τ.linearMap_mem f₂ y.2.2) := rfl
@[simp, grind =] theorem binaryJoinPreradicalMap_apply_coe
    (σ τ : ModuleCat.ModulePreradical.{v, u} R) (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B)
    (y : ↥(σ (ModuleCat.of R A₁)) × ↥(τ (ModuleCat.of R A₂))) :
    (binaryJoinPreradicalMap σ τ f₁ f₂ y : B) = f₁ y.1.1 + f₂ y.2.1 := rfl
/-- Commutative inclusion square for `binaryJoinPreradicalMap` into `σ(B) ⊔ τ(B)`. -/
theorem binaryJoinPreradicalMap_comm (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    (σ (ModuleCat.of R B) ⊔ τ (ModuleCat.of R B)).subtype.comp (binaryJoinPreradicalMap σ τ f₁ f₂) =
      (binaryInputMap f₁ f₂).comp
        ((σ (ModuleCat.of R A₁)).subtype.prodMap (τ (ModuleCat.of R A₂)).subtype) :=
  LinearMap.ext fun _ ↦ rfl
/-- Objectwise evaluation of the preradical join `σ ⊔ τ` on `B` equals `σ(B) ⊔ τ(B)`. -/
theorem binaryJoinPreradical_apply_eq_sup (σ τ : ModuleCat.ModulePreradical.{v, u} R) :
    (σ ⊔ τ) (ModuleCat.of R B) = σ (ModuleCat.of R B) ⊔ τ (ModuleCat.of R B) :=
  ModuleCat.ModulePreradical.sup_apply σ τ (ModuleCat.of R B)
/-- Exact submodule image equality `f(σ(A₁) ⊕ τ(A₂)) = f₁(σ(A₁)) + f₂(τ(A₂))`. -/
theorem binaryJoinPreradical_map_eq (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    ((σ (ModuleCat.of R A₁)).prod (τ (ModuleCat.of R A₂))).map (binaryInputMap f₁ f₂) =
      (σ (ModuleCat.of R A₁)).map f₁ ⊔ (τ (ModuleCat.of R A₂)).map f₂ :=
  map_prod_binaryInputMap (σ (ModuleCat.of R A₁)) (τ (ModuleCat.of R A₂)) f₁ f₂
/-- Join upper bound `f(σ(A₁) ⊕ τ(A₂)) ≤ (σ ⊔ τ)(B)` for binary multi-preradical aggregation. -/
theorem binaryJoinPreradical_map_le (σ τ : ModuleCat.ModulePreradical.{v, u} R)
    (f₁ : A₁ →ₗ[R] B) (f₂ : A₂ →ₗ[R] B) :
    ((σ (ModuleCat.of R A₁)).prod (τ (ModuleCat.of R A₂))).map (binaryInputMap f₁ f₂) ≤
      (σ ⊔ τ) (ModuleCat.of R B) := by
  rw [binaryJoinPreradical_map_eq, binaryJoinPreradical_apply_eq_sup]
  exact sup_le ((σ.map_linearMap_le f₁).trans le_sup_left)
    ((τ.map_linearMap_le f₂).trans le_sup_right)
end BinaryMultiPreradical

section IndexedMultiPreradical
variable {R : Type u} [Ring R]
section Inclusion
variable {I : Type w}
/-- Coordinatewise `R`-linear direct-sum inclusion `(⨁ i, ↥(σ i (A i))) →ₗ[R] ⨁ i, A i`. -/
def multiPreradicalDirectSumInclusion (σ : I → ModuleCat.ModulePreradical.{v, u} R)
    (A : I → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] :
    (⨁ i, ↥(σ i (ModuleCat.of R (A i)))) →ₗ[R] ⨁ i, A i :=
  DirectSum.lmap (fun i ↦ (σ i (ModuleCat.of R (A i))).subtype)
lemma multiPreradicalDirectSumInclusion_def (σ : I → ModuleCat.ModulePreradical.{v, u} R)
    (A : I → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] :
    multiPreradicalDirectSumInclusion σ A =
      DirectSum.lmap (fun i ↦ (σ i (ModuleCat.of R (A i))).subtype) := rfl
/-- `multiPreradicalDirectSumInclusion σ A` is injective. -/
theorem multiPreradicalDirectSumInclusion_injective (σ : I → ModuleCat.ModulePreradical.{v, u} R)
    (A : I → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] :
    Function.Injective (multiPreradicalDirectSumInclusion σ A) :=
  (DirectSum.lmap_injective _).mpr fun _ ↦ Subtype.val_injective

section GeneralIndexedMulti
variable {A : I → Type v} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  {B : Type v} [AddCommGroup B] [Module R B]
@[simp, grind =] theorem multiPreradicalDirectSumInclusion_apply
    (σ : I → ModuleCat.ModulePreradical.{v, u} R)
    (y : ⨁ i, ↥(σ i (ModuleCat.of R (A i)))) (i : I) :
    multiPreradicalDirectSumInclusion σ A y i = (y i).1 := rfl
/-- Individual restriction-corestriction squares for `f : ∀ i, A i →ₗ[R] B` and `σ : I → ...`. -/
theorem multiPreradical_individual_comm (σ : I → ModuleCat.ModulePreradical.{v, u} R)
    (f : ∀ i, A i →ₗ[R] B) (i : I) :
    (σ i (ModuleCat.of R B)).subtype.comp
        (modulePreradicalRestrictionMap (σ i) (ModuleCat.ofHom (f i))) =
      (f i).comp (σ i (ModuleCat.of R (A i))).subtype :=
  subtype_comp_modulePreradicalRestrictionMap (σ i) (ModuleCat.ofHom (f i))
/-- Objectwise evaluation of the indexed preradical join `⨆ i, σ i` on `B` equals `⨆ i, σ i (B)`.
-/
theorem multiPreradical_iSup_apply_eq (σ : I → ModuleCat.ModulePreradical.{v, u} R) :
    (⨆ i : I, σ i) (ModuleCat.of R B) = ⨆ i : I, σ i (ModuleCat.of R B) :=
  ModuleCat.ModulePreradical.iSup_apply σ (ModuleCat.of R B)

section DecidableIndex
variable [DecidableEq I]
@[simp, grind =] theorem multiPreradicalDirectSumInclusion_lof
    (σ : I → ModuleCat.ModulePreradical.{v, u} R) (i : I) (z : ↥(σ i (ModuleCat.of R (A i)))) :
    multiPreradicalDirectSumInclusion σ A
      (DirectSum.lof R I (fun j ↦ ↥(σ j (ModuleCat.of R (A j)))) i z) =
      DirectSum.lof R I A i z.1 :=
  DirectSum.lmap_lof (fun j ↦ (σ j (ModuleCat.of R (A j))).subtype) i z
/-- Exact transmitted-information submodule equality `f(⨁ i, σ_i(A_i)) = ⨆ i, f_i(σ_i(A_i))`. -/
theorem multiPreradicalDirectSum_range_eq (σ : I → ModuleCat.ModulePreradical.{v, u} R)
    (f : ∀ i, A i →ₗ[R] B) :
    LinearMap.range ((directSumInputMap f).comp (multiPreradicalDirectSumInclusion σ A)) =
      ⨆ i : I, (σ i (ModuleCat.of R (A i))).map (f i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rintro _ ⟨y, rfl⟩; induction y using DirectSum.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | of i z =>
      rw [LinearMap.comp_apply, ← DirectSum.lof_eq_of R,
        multiPreradicalDirectSumInclusion_lof, directSumInputMap_lof]
      exact le_iSup (fun j : I ↦ (σ j (ModuleCat.of R (A j))).map (f j)) i
        (Submodule.mem_map_of_mem z.2)
    | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨DirectSum.lof R I (fun j ↦ ↥(σ j (ModuleCat.of R (A j)))) i ⟨x, hx⟩, ?_⟩
    rw [LinearMap.comp_apply, multiPreradicalDirectSumInclusion_lof, directSumInputMap_lof]
/-- Join upper bound `f(⨁ i, σ_i(A_i)) ≤ (⨆ i, σ i)(B)` for indexed multi-preradical aggregation.
-/
theorem multiPreradicalDirectSum_range_le (σ : I → ModuleCat.ModulePreradical.{v, u} R)
    (f : ∀ i, A i →ₗ[R] B) :
    LinearMap.range ((directSumInputMap f).comp (multiPreradicalDirectSumInclusion σ A)) ≤
      (⨆ i : I, σ i) (ModuleCat.of R B) := by
  rw [multiPreradicalDirectSum_range_eq, multiPreradical_iSup_apply_eq]
  exact iSup_le fun i ↦ ((σ i).map_linearMap_le (f i)).trans
    (le_iSup (fun j : I ↦ σ j (ModuleCat.of R B)) i)
/-- Combined `R`-linear restriction `(⨁ i, ↥(σ i (A i))) →ₗ[R] ↥(⨆ i, σ i B)` of
`directSumInputMap f` along `multiPreradicalDirectSumInclusion σ A`. -/
def multiPreradicalDirectSumMap (σ : I → ModuleCat.ModulePreradical.{v, u} R)
    (f : ∀ i, A i →ₗ[R] B) :
    (⨁ i, ↥(σ i (ModuleCat.of R (A i)))) →ₗ[R] ↥(⨆ i : I, σ i (ModuleCat.of R B)) :=
  ((directSumInputMap f).comp (multiPreradicalDirectSumInclusion σ A)).codRestrict _ fun y ↦
    multiPreradical_iSup_apply_eq (B := B) σ ▸ multiPreradicalDirectSum_range_le σ f ⟨y, rfl⟩
lemma multiPreradicalDirectSumMap_def (σ : I → ModuleCat.ModulePreradical.{v, u} R)
    (f : ∀ i, A i →ₗ[R] B) :
    multiPreradicalDirectSumMap σ f =
      ((directSumInputMap f).comp (multiPreradicalDirectSumInclusion σ A)).codRestrict _ fun y ↦
        multiPreradical_iSup_apply_eq (B := B) σ ▸
          multiPreradicalDirectSum_range_le σ f ⟨y, rfl⟩ := rfl
@[simp, grind =] theorem multiPreradicalDirectSumMap_apply_coe
    (σ : I → ModuleCat.ModulePreradical.{v, u} R) (f : ∀ i, A i →ₗ[R] B)
    (y : ⨁ i, ↥(σ i (ModuleCat.of R (A i)))) :
    (multiPreradicalDirectSumMap σ f y : B) =
      directSumInputMap f (multiPreradicalDirectSumInclusion σ A y) := rfl
@[simp, grind =] theorem multiPreradicalDirectSumMap_lof_coe
    (σ : I → ModuleCat.ModulePreradical.{v, u} R) (f : ∀ i, A i →ₗ[R] B) (i : I)
    (z : ↥(σ i (ModuleCat.of R (A i)))) :
    (multiPreradicalDirectSumMap σ f
      (DirectSum.lof R I (fun j ↦ ↥(σ j (ModuleCat.of R (A j)))) i z) : B) = f i z.1 := by
  rw [multiPreradicalDirectSumMap_apply_coe, multiPreradicalDirectSumInclusion_lof,
    directSumInputMap_lof]
/-- Commutative inclusion square for `multiPreradicalDirectSumMap` into `⨆ i, σ i (B)`. -/
theorem multiPreradicalDirectSumMap_comm (σ : I → ModuleCat.ModulePreradical.{v, u} R)
    (f : ∀ i, A i →ₗ[R] B) :
    (⨆ i : I, σ i (ModuleCat.of R B)).subtype.comp (multiPreradicalDirectSumMap σ f) =
      (directSumInputMap f).comp (multiPreradicalDirectSumInclusion σ A) :=
  LinearMap.ext fun _ ↦ rfl
end DecidableIndex
end GeneralIndexedMulti
end Inclusion

/-- Finite `Fin n` specialization of multi-preradical direct-sum aggregation via `Finset.univ.sup`.
-/
theorem finMultiPreradicalDirectSum_range_eq_and_le {n : ℕ} {A : Fin n → Type v}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] {B : Type v} [AddCommGroup B] [Module R B]
    (σ : Fin n → ModuleCat.ModulePreradical.{v, u} R) (f : ∀ i, A i →ₗ[R] B) :
    ((Finset.univ : Finset (Fin n)).sup σ) (ModuleCat.of R B) =
        (Finset.univ : Finset (Fin n)).sup (fun i ↦ σ i (ModuleCat.of R B)) ∧
      LinearMap.range ((directSumInputMap f).comp (multiPreradicalDirectSumInclusion σ A)) =
        (Finset.univ : Finset (Fin n)).sup (fun i ↦ (σ i (ModuleCat.of R (A i))).map (f i)) ∧
      LinearMap.range ((directSumInputMap f).comp (multiPreradicalDirectSumInclusion σ A)) ≤
        ((Finset.univ : Finset (Fin n)).sup σ) (ModuleCat.of R B) := by
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup]
  exact ⟨multiPreradical_iSup_apply_eq (B := B) σ, multiPreradicalDirectSum_range_eq σ f,
    multiPreradicalDirectSum_range_le σ f⟩
end IndexedMultiPreradical

/-! ### Section 5.4: Multi-Connection Network Flow, Source Subsets, and Extended Quivers -/
section SourceProductAndTwoStageFlow
variable {R : Type u} [Ring R] {I : Type w} {A : I → Type v} [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)] {B₁ C₁ : Type v} [AddCommGroup B₁] [Module R B₁]
  [AddCommGroup C₁] [Module R C₁]
/-- Every coordinate projection `LinearMap.proj i : (∀ j, A j) →ₗ[R] A i` is surjective. -/
theorem sourceProductProj_surjective (i : I) :
    Function.Surjective (LinearMap.proj i : (∀ j : I, A j) →ₗ[R] A i) := fun y ↦ by
  classical exact ⟨Pi.single i y, Pi.single_eq_same i y⟩
/-- Pushing `⊤` forward along `g.comp (LinearMap.proj i)` equals `LinearMap.range g`. -/
theorem sourceProductFlow_single_map_top (i : I) (g : A i →ₗ[R] B₁) :
    (⊤ : Submodule R (∀ j : I, A j)).map (g.comp (LinearMap.proj i)) = LinearMap.range g := by
  rw [Submodule.map_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr (sourceProductProj_surjective i), Submodule.map_top]
/-- The range of `g.comp (LinearMap.proj i)` equals `LinearMap.range g`. -/
private lemma sourceProductFlow_range_comp_proj (i : I) (g : A i →ₗ[R] B₁) :
    LinearMap.range (g.comp (LinearMap.proj i)) = LinearMap.range g := by
  rw [← Submodule.map_top]; exact sourceProductFlow_single_map_top i g
/-- Multi-arrow source-product flow formula at `B₁`. -/
theorem sourceProductFlow_iSup_eq_range {E : I → Type*} (f : ∀ i : I, E i → (A i →ₗ[R] B₁)) :
    (⨆ (i : I) (e : E i), (⊤ : Submodule R (∀ j : I, A j)).map ((f i e).comp (LinearMap.proj i))) =
      ⨆ (i : I) (e : E i), LinearMap.range (f i e) :=
  iSup_congr fun i ↦ iSup_congr fun e ↦ sourceProductFlow_single_map_top i (f i e)
/-- Single-channel propagation formula at `C₁` through a selected outgoing morphism `k β₀`. -/
theorem sourceProductSingleChannelFlow_eq {E : I → Type*} {K_idx : Type*}
    (f : ∀ i : I, E i → (A i →ₗ[R] B₁)) (k : K_idx → (B₁ →ₗ[R] C₁)) (β₀ : K_idx) :
    (⨆ (i : I) (e : E i), LinearMap.range ((k β₀).comp ((f i e).comp (LinearMap.proj i)))) =
      (⨆ (i : I) (e : E i), LinearMap.range (f i e)).map (k β₀) := by
  rw [Submodule.map_iSup]; refine iSup_congr fun i ↦ ?_
  rw [Submodule.map_iSup]; refine iSup_congr fun e ↦ ?_
  rw [← Submodule.map_top ((k β₀).comp ((f i e).comp (LinearMap.proj i))),
    Submodule.map_comp, sourceProductFlow_single_map_top]
/-- Full two-stage propagation formula at `C₁` across `f` and outgoing channels `k`. -/
theorem sourceProductTwoStageFlow_eq {E : I → Type*} {K_idx : Type*}
    (f : ∀ i : I, E i → (A i →ₗ[R] B₁)) (k : K_idx → (B₁ →ₗ[R] C₁)) :
    (⨆ (β : K_idx) (i : I) (e : E i),
        LinearMap.range ((k β).comp ((f i e).comp (LinearMap.proj i)))) =
      ⨆ β : K_idx, (⨆ (i : I) (e : E i), LinearMap.range (f i e)).map (k β) :=
  iSup_congr fun β ↦ sourceProductSingleChannelFlow_eq f k β
/-- Single-channel propagated submodule along `k β₀` is contained in the full `C₁` submodule. -/
theorem sourceProductSingleChannelFlow_le {E : I → Type*} {K_idx : Type*}
    (f : ∀ i : I, E i → (A i →ₗ[R] B₁)) (k : K_idx → (B₁ →ₗ[R] C₁)) (β₀ : K_idx) :
    (⨆ (i : I) (e : E i), LinearMap.range (f i e)).map (k β₀) ≤
      ⨆ (β : K_idx) (i : I) (e : E i),
        LinearMap.range ((k β).comp ((f i e).comp (LinearMap.proj i))) := by
  rw [sourceProductTwoStageFlow_eq]
  exact le_iSup (fun β : K_idx ↦ (⨆ (i : I) (e : E i), LinearMap.range (f i e)).map (k β)) β₀
/-- Restricted `R`-linear map along `k β₀` from the `B₁` submodule into the full `C₁` submodule. -/
def sourceProductChannelRestrictionMap {E : I → Type*} {K_idx : Type*}
    (f : ∀ i : I, E i → (A i →ₗ[R] B₁)) (k : K_idx → (B₁ →ₗ[R] C₁)) (β₀ : K_idx) :
    ↥(⨆ (i : I) (e : E i), LinearMap.range (f i e)) →ₗ[R]
      ↥(⨆ (β : K_idx) (i : I) (e : E i),
          LinearMap.range ((k β).comp ((f i e).comp (LinearMap.proj i)))) :=
  ((k β₀).comp (⨆ (i : I) (e : E i), LinearMap.range (f i e)).subtype).codRestrict _
    fun x ↦ sourceProductSingleChannelFlow_le f k β₀ (Submodule.mem_map_of_mem x.2)
lemma sourceProductChannelRestrictionMap_def {E : I → Type*} {K_idx : Type*}
    (f : ∀ i : I, E i → (A i →ₗ[R] B₁)) (k : K_idx → (B₁ →ₗ[R] C₁)) (β₀ : K_idx) :
    sourceProductChannelRestrictionMap f k β₀ =
      ((k β₀).comp (⨆ (i : I) (e : E i), LinearMap.range (f i e)).subtype).codRestrict _
        fun x ↦ sourceProductSingleChannelFlow_le f k β₀ (Submodule.mem_map_of_mem x.2) := rfl
@[simp, grind =] theorem sourceProductChannelRestrictionMap_apply_coe
    {E : I → Type*} {K_idx : Type*} (f : ∀ i : I, E i → (A i →ₗ[R] B₁))
    (k : K_idx → (B₁ →ₗ[R] C₁)) (β₀ : K_idx)
    (x : ↥(⨆ (i : I) (e : E i), LinearMap.range (f i e))) :
    (sourceProductChannelRestrictionMap f k β₀ x : C₁) = k β₀ x.1 := rfl
/-- Commutative inclusion square for `sourceProductChannelRestrictionMap f k β₀`. -/
theorem sourceProductChannelRestrictionMap_comm {E : I → Type*} {K_idx : Type*}
    (f : ∀ i : I, E i → (A i →ₗ[R] B₁)) (k : K_idx → (B₁ →ₗ[R] C₁)) (β₀ : K_idx) :
    (⨆ (β : K_idx) (i : I) (e : E i),
        LinearMap.range ((k β).comp ((f i e).comp (LinearMap.proj i)))).subtype.comp
        (sourceProductChannelRestrictionMap f k β₀) =
      (k β₀).comp (⨆ (i : I) (e : E i), LinearMap.range (f i e)).subtype :=
  LinearMap.ext fun _ ↦ rfl
/-- Image in `C₁` of `sourceProductChannelRestrictionMap` equals the `k β₀` single-channel flow. -/
theorem sourceProductChannelRestrictionMap_range_eq {E : I → Type*} {K_idx : Type*}
    (f : ∀ i : I, E i → (A i →ₗ[R] B₁)) (k : K_idx → (B₁ →ₗ[R] C₁)) (β₀ : K_idx) :
    LinearMap.range ((⨆ (β : K_idx) (i : I) (e : E i),
        LinearMap.range ((k β).comp ((f i e).comp (LinearMap.proj i)))).subtype.comp
      (sourceProductChannelRestrictionMap f k β₀)) =
      (⨆ (i : I) (e : E i), LinearMap.range (f i e)).map (k β₀) := by
  rw [sourceProductChannelRestrictionMap_comm, LinearMap.range_comp, Submodule.range_subtype]
end SourceProductAndTwoStageFlow

section SourceSubsetFlow
variable {R : Type u} [Ring R] {I : Type w}
/-- Submodule `{x : ∀ i, A i | ∀ i ∉ S, x i = 0}` of `∀ i, A i` supported on `S : Set I`. -/
def sourceSubsetSubmodule (A : I → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (S : Set I) : Submodule R (∀ i : I, A i) where
  carrier := {x | ∀ i, i ∉ S → x i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' r x hx i hi := by simp [hx i hi]
lemma sourceSubsetSubmodule_def (A : I → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (S : Set I) :
    (sourceSubsetSubmodule (R := R) A S : Set (∀ i : I, A i)) = {x | ∀ i, i ∉ S → x i = 0} := rfl
/-- Canonical `R`-linear equivalence `(∀ s : S, A s.1) ≃ₗ[R] ↥(sourceSubsetSubmodule A S)`. -/
noncomputable def sourceSubsetSubmoduleEquiv (A : I → Type v) [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] (S : Set I) :
    (∀ s : S, A s.1) ≃ₗ[R] ↥(sourceSubsetSubmodule (R := R) A S) where
  toFun y :=
    ⟨fun i ↦ @dite (A i) (i ∈ S) (Classical.propDecidable (i ∈ S)) (fun hi ↦ y ⟨i, hi⟩) fun _ ↦ 0,
      fun i hi ↦ by classical simp [hi]⟩
  invFun x s := x.1 s.1
  map_add' y₁ y₂ := Subtype.ext <| funext fun i ↦ by classical by_cases hi : i ∈ S <;> simp [hi]
  map_smul' r y := Subtype.ext <| funext fun i ↦ by classical by_cases hi : i ∈ S <;> simp [hi]
  left_inv y := funext fun ⟨i, hi⟩ ↦ by classical simp [hi]
  right_inv x := Subtype.ext <| funext fun i ↦ by
    classical change (if hi : i ∈ S then x.1 i else (0 : A i)) = x.1 i
    by_cases hi : i ∈ S <;> simp [hi, x.2 i]

section WithFamily
variable {A : I → Type v} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
@[simp, grind =] theorem mem_sourceSubsetSubmodule_iff {S : Set I} {x : ∀ i : I, A i} :
    x ∈ sourceSubsetSubmodule (R := R) A S ↔ ∀ i, i ∉ S → x i = 0 := .rfl
@[simp, grind =] theorem sourceSubsetSubmodule_univ :
    sourceSubsetSubmodule (R := R) A Set.univ = ⊤ := by ext x; simp
@[simp, grind =] theorem sourceSubsetSubmoduleEquiv_apply_mem (S : Set I) (y : ∀ s : S, A s.1)
    {i : I} (hi : i ∈ S) :
    (sourceSubsetSubmoduleEquiv (R := R) A S y : ∀ j : I, A j) i = y ⟨i, hi⟩ := by
  classical change (if h : i ∈ S then y ⟨i, h⟩ else (0 : A i)) = y ⟨i, hi⟩; simp [hi]
@[simp, grind =] theorem sourceSubsetSubmoduleEquiv_apply_notMem (S : Set I) (y : ∀ s : S, A s.1)
    {i : I} (hi : i ∉ S) :
    (sourceSubsetSubmoduleEquiv (R := R) A S y : ∀ j : I, A j) i = 0 := by
  classical change (if h : i ∈ S then y ⟨i, h⟩ else (0 : A i)) = (0 : A i); simp [hi]
@[simp, grind =] theorem sourceSubsetSubmoduleEquiv_symm_apply (S : Set I)
    (x : ↥(sourceSubsetSubmodule (R := R) A S)) (s : S) :
    (sourceSubsetSubmoduleEquiv (R := R) A S).symm x s = x.1 s.1 := rfl
/-- Projecting `sourceSubsetSubmodule A S` onto a selected source coordinate `i ∈ S` yields `⊤`. -/
theorem sourceSubsetSubmodule_map_proj_of_mem (S : Set I) {i : I} (hi : i ∈ S) :
    (sourceSubsetSubmodule (R := R) A S).map (LinearMap.proj i) = ⊤ := by
  classical
  rw [eq_top_iff]; intro a _
  refine ⟨Pi.single i a, fun j hj ↦ ?_, Pi.single_eq_same i a⟩
  exact Pi.single_eq_of_ne (fun hji ↦ hj (by rw [hji]; exact hi)) a
/-- Projecting `sourceSubsetSubmodule A S` onto a non-selected coordinate `i ∉ S` yields `⊥`. -/
theorem sourceSubsetSubmodule_map_proj_of_notMem (S : Set I) {i : I} (hi : i ∉ S) :
    (sourceSubsetSubmodule (R := R) A S).map (LinearMap.proj i) = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩; exact (Submodule.mem_bot R).mpr (hx i hi)
/-- Evaluating morphisms factorized through `s ∈ S` on `sourceSubsetSubmodule A S`. -/
theorem sourceSubsetFlow_factorized_eq {B₁ : Type v} [AddCommGroup B₁] [Module R B₁]
    {E : I → Type*} (f : ∀ i : I, E i → (A i →ₗ[R] B₁)) (S : Set I) :
    (⨆ (s : S) (e : E s.1),
        (sourceSubsetSubmodule (R := R) A S).map ((f s.1 e).comp (LinearMap.proj s.1))) =
      ⨆ (s : S) (e : E s.1), LinearMap.range (f s.1 e) := by
  refine iSup_congr fun s ↦ iSup_congr fun e ↦ ?_
  rw [Submodule.map_comp, sourceSubsetSubmodule_map_proj_of_mem S s.2, Submodule.map_top]
/-- Evaluating all source-projected morphisms `(f i e) ∘ ρ_i` on `sourceSubsetSubmodule A S`. -/
theorem sourceSubsetFlow_all_eq {B₁ : Type v} [AddCommGroup B₁] [Module R B₁]
    {E : I → Type*} (f : ∀ i : I, E i → (A i →ₗ[R] B₁)) (S : Set I) :
    (⨆ (i : I) (e : E i),
        (sourceSubsetSubmodule (R := R) A S).map ((f i e).comp (LinearMap.proj i))) =
      ⨆ (s : S) (e : E s.1), LinearMap.range (f s.1 e) := by
  refine le_antisymm (iSup_le fun i ↦ iSup_le fun e ↦ ?_) ?_
  · by_cases hi : i ∈ S
    · rw [Submodule.map_comp, sourceSubsetSubmodule_map_proj_of_mem S hi, Submodule.map_top]
      exact le_iSup₂ (f := fun (s : S) (e' : E s.1) ↦ LinearMap.range (f s.1 e')) ⟨i, hi⟩ e
    · rw [Submodule.map_comp, sourceSubsetSubmodule_map_proj_of_notMem S hi, Submodule.map_bot]
      exact bot_le
  · rw [← sourceSubsetFlow_factorized_eq (R := R) f S]
    exact iSup_le fun s ↦ iSup_le fun e ↦ le_iSup₂ (f := fun (i : I) (e' : E i) ↦
      (sourceSubsetSubmodule (R := R) A S).map ((f i e').comp (LinearMap.proj i))) s.1 e
end WithFamily
end SourceSubsetFlow

section ExtendedNetworkQuiver
/-- Vertex type of `V` extended by `limSource` (arrows to `S_src`) and `colimSink` (from `S_sink`).
-/
inductive NetworkNode (V : Type v) (S_src S_sink : Set V) : Type v
  | /-- Formal limit node representing $\prod_{s \in S_{\mathrm{src}}} F(s)$. -/
    limSource : NetworkNode V S_src S_sink
  | /-- Internal vertex `v : V` of the underlying quiver. -/
    node (v : V) : NetworkNode V S_src S_sink
  | /-- Formal colimit node representing $\bigoplus_{t \in S_{\mathrm{sink}}} F(t)$. -/
    colimSink : NetworkNode V S_src S_sink

/-- Multi-arrow quiver structure on `NetworkNode V S_src S_sink`. -/
instance instQuiverNetworkNode {V : Type v} [Quiver.{w} V] (S_src S_sink : Set V) :
    Quiver.{w} (NetworkNode V S_src S_sink) where
  Hom
    | .limSource, .node v => ULift.{w} (PLift (v ∈ S_src))
    | .node u, .node v => u ⟶ v
    | .node v, .colimSink => ULift.{w} (PLift (v ∈ S_sink))
    | _, _ => PEmpty.{w + 1}

variable {R : Type u} [Ring R] {V : Type v} [Quiver.{w} V]
/-- Embed a directed path `p : Quiver.Path u v` in `V` into `NetworkNode V S_src S_sink`. -/
def networkEmbedPath {S_src S_sink : Set V} {u : V} :
    ∀ {v : V}, Quiver.Path u v →
      Quiver.Path (NetworkNode.node u : NetworkNode V S_src S_sink) (.node v)
  | _, .nil => .nil
  | _, .cons p e => (networkEmbedPath p).cons e
lemma networkEmbedPath_def {S_src S_sink : Set V} {u v : V} (p : Quiver.Path u v) :
    networkEmbedPath (S_src := S_src) (S_sink := S_sink) p =
      match p with | .nil => .nil | .cons q e => (networkEmbedPath q).cons e := by cases p <;> rfl
@[simp, grind =] theorem networkEmbedPath_nil {S_src S_sink : Set V} (u : V) :
    networkEmbedPath (S_src := S_src) (S_sink := S_sink) (.nil : Quiver.Path u u) = .nil := rfl
@[simp, grind =] theorem networkEmbedPath_cons {S_src S_sink : Set V} {u b c : V}
    (p : Quiver.Path u b) (e : b ⟶ c) :
    networkEmbedPath (S_src := S_src) (S_sink := S_sink) (p.cons e) =
      (networkEmbedPath p).cons e := rfl

/-- Prefunctor extending `F : Paths V ⥤ ModuleCat.{v} R` to `NetworkNode V S_src S_sink`. -/
noncomputable def networkExtendedPrefunctor (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) : NetworkNode V S_src S_sink ⥤q ModuleCat.{v} R where
  obj
    | .limSource => ModuleCat.of R (∀ s : S_src, F.obj s.1)
    | .node v => F.obj v
    | .colimSink => ModuleCat.of R (⨁ t : S_sink, F.obj t.1)
  map {x y} e := match x, y, e with
    | .limSource, .node v, ⟨⟨hv⟩⟩ =>
      ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun s : S_src ↦ ↥(F.obj s.1)) ⟨v, hv⟩)
    | .node u, .node v, e => F.map (@Quiver.Hom.toPath V _ u v e)
    | .node v, .colimSink, ⟨⟨hv⟩⟩ =>
      ModuleCat.ofHom (@DirectSum.lof R _ S_sink (fun r : S_sink ↦ ↥(F.obj r.1)) _ _
        (Classical.typeDecidableEq S_sink) ⟨v, hv⟩)
    | .limSource, .limSource, e | .limSource, .colimSink, e | .node _, .limSource, e
    | .colimSink, .limSource, e | .colimSink, .node _, e | .colimSink, .colimSink, e =>
      PEmpty.elim e

/-- Extended path-category diagram `Paths (NetworkNode V S_src S_sink) ⥤ ModuleCat.{v} R`. -/
noncomputable def networkExtendedDiagram (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) : Paths (NetworkNode V S_src S_sink) ⥤ ModuleCat.{v} R :=
  Paths.lift (networkExtendedPrefunctor F S_src S_sink)
lemma networkExtendedDiagram_def (F : Paths V ⥤ ModuleCat.{v} R) (S_src S_sink : Set V) :
    networkExtendedDiagram F S_src S_sink = Paths.lift (networkExtendedPrefunctor F S_src S_sink) :=
  rfl
@[simp, grind =] theorem networkExtendedDiagram_obj_limSource (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) : (networkExtendedDiagram F S_src S_sink).obj .limSource =
      ModuleCat.of R (∀ s : S_src, F.obj s.1) := rfl
@[simp, grind =] theorem networkExtendedDiagram_obj_node (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) (v : V) :
    (networkExtendedDiagram F S_src S_sink).obj (.node v) = F.obj v := rfl
@[simp, grind =] theorem networkExtendedDiagram_obj_colimSink (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) : (networkExtendedDiagram F S_src S_sink).obj .colimSink =
      ModuleCat.of R (⨁ t : S_sink, F.obj t.1) := rfl
@[simp, grind =] theorem networkExtendedDiagram_map_embedPath (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) {u v : V} (p : Quiver.Path u v) :
    (networkExtendedDiagram F S_src S_sink).map
      (networkEmbedPath (S_src := S_src) (S_sink := S_sink) p) = F.map p := by
  induction p with
  | nil => exact (F.map_id ((Paths.of V).obj u)).symm
  | @cons b c q e ih =>
    exact (congrArg (· ≫ F.map (@Quiver.Hom.toPath V _ b c e)) ih).trans
      ((F.map_comp q (@Quiver.Hom.toPath V _ b c e)).symm)

private lemma lof_eq_classical {ι : Type v} (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (inst₁ inst₂ : DecidableEq ι) (t : ι) :
    @DirectSum.lof R _ ι M _ _ inst₁ t = @DirectSum.lof R _ ι M _ _ inst₂ t := by
  ext m r; by_cases hrt : r = t
  · subst hrt; change (@DFinsupp.single ι M _ inst₁ r m) r = (@DFinsupp.single ι M _ inst₂ r m) r
    rw [@DFinsupp.single_eq_same ι M _ inst₁ r m, @DFinsupp.single_eq_same ι M _ inst₂ r m]
  · change (@DFinsupp.single ι M _ inst₁ t m) r = (@DFinsupp.single ι M _ inst₂ t m) r
    rw [@DFinsupp.single_eq_of_ne ι M _ inst₁ t r m hrt,
      @DFinsupp.single_eq_of_ne ι M _ inst₂ t r m hrt]

/-- Source projection path `limSource ⟶ node s.1` in `NetworkNode V S_src S_sink`. -/
def networkSourcePath {S_src S_sink : Set V} (s : S_src) :
    Quiver.Path (NetworkNode.limSource : NetworkNode V S_src S_sink) (.node s.1) :=
  @Quiver.Hom.toPath (NetworkNode V S_src S_sink) inferInstance .limSource (.node s.1)
    (ULift.up (PLift.up s.2))
lemma networkSourcePath_def {S_src S_sink : Set V} (s : S_src) :
    networkSourcePath (S_sink := S_sink) s =
      @Quiver.Hom.toPath (NetworkNode V S_src S_sink) inferInstance .limSource (.node s.1)
        (ULift.up (PLift.up s.2)) := rfl
private def networkSinkPath {S_src S_sink : Set V} (t : S_sink) :
    Quiver.Path (NetworkNode.node t.1 : NetworkNode V S_src S_sink) .colimSink :=
  @Quiver.Hom.toPath (NetworkNode V S_src S_sink) inferInstance (.node t.1) .colimSink
    (ULift.up (PLift.up t.2))
private def networkPathToNode {S_src S_sink : Set V} (s : S_src) {v : V} (p : Quiver.Path s.1 v) :
    Quiver.Path (NetworkNode.limSource : NetworkNode V S_src S_sink) (.node v) :=
  (networkSourcePath s).comp (networkEmbedPath p)
private def networkPathToSink {S_src S_sink : Set V} (s : S_src) (t : S_sink)
    (p : Quiver.Path s.1 t.1) :
    Quiver.Path (NetworkNode.limSource : NetworkNode V S_src S_sink) .colimSink :=
  (networkPathToNode s p).comp (networkSinkPath t)

private lemma networkExtendedDiagram_map_pathToNode (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) (s : S_src) {v : V} (p : Quiver.Path s.1 v) :
    ((networkExtendedDiagram F S_src S_sink).map (networkPathToNode s p)).hom =
      (F.map p).hom.comp (LinearMap.proj (R := R) (φ := fun r : S_src ↦ ↥(F.obj r.1)) s) :=
  (congrArg ModuleCat.Hom.hom ((networkExtendedDiagram F S_src S_sink).map_comp
    (X := (Paths.of _).obj .limSource) (Y := (Paths.of _).obj (.node s.1))
    (Z := (Paths.of _).obj (.node v)) (networkSourcePath s) (networkEmbedPath p))).trans
    (congrArg₂ LinearMap.comp
      (congrArg ModuleCat.Hom.hom (networkExtendedDiagram_map_embedPath F S_src S_sink p)) rfl)

private lemma networkExtendedDiagram_map_pathToSink (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) (s : S_src) (t : S_sink) (p : Quiver.Path s.1 t.1) :
    ((networkExtendedDiagram F S_src S_sink).map (networkPathToSink s t p)).hom =
      ((@DirectSum.lof R _ S_sink (fun r : S_sink ↦ ↥(F.obj r.1)) _ _
          (Classical.typeDecidableEq S_sink) t).comp (F.map p).hom).comp
        (LinearMap.proj (R := R) (φ := fun r : S_src ↦ ↥(F.obj r.1)) s) :=
  (congrArg ModuleCat.Hom.hom ((networkExtendedDiagram F S_src S_sink).map_comp
    (X := (Paths.of _).obj .limSource) (Y := (Paths.of _).obj (.node t.1))
    (Z := (Paths.of _).obj .colimSink) (networkPathToNode s p) (networkSinkPath t))).trans
    ((congrArg₂ LinearMap.comp rfl (networkExtendedDiagram_map_pathToNode F S_src S_sink s p)).trans
      (LinearMap.comp_assoc _ _ _).symm)

private lemma path_from_limSource_structure {S_src S_sink : Set V} {y : NetworkNode V S_src S_sink}
    (q : Quiver.Path (NetworkNode.limSource : NetworkNode V S_src S_sink) y) :
    match y with
    | .limSource => q = .nil
    | .node v => ∃ (s : S_src) (p : Quiver.Path s.1 v), q = networkPathToNode s p
    | .colimSink =>
        ∃ (s : S_src) (t : S_sink) (p : Quiver.Path s.1 t.1), q = networkPathToSink s t p := by
  induction q with
  | nil => rfl
  | @cons x y q e ih => match x, y, e with
    | .limSource, .limSource, e | .limSource, .colimSink, e | .node _, .limSource, e
    | .colimSink, .limSource, e | .colimSink, .node _, e | .colimSink, .colimSink, e =>
      exact PEmpty.elim e
    | .limSource, .node v, ⟨⟨hv⟩⟩ => have hq : q = .nil := ih; rw [hq]; exact ⟨⟨v, hv⟩, .nil, rfl⟩
    | .node _, .node _, e =>
      rcases ih with ⟨s, p, rfl⟩; exact ⟨s, p.cons e, (Quiver.Path.comp_cons _ _ _).symm⟩
    | .node u, .colimSink, ⟨⟨hu⟩⟩ =>
      rcases ih with ⟨s, p, rfl⟩; exact ⟨s, ⟨u, hu⟩, p, (Quiver.Path.comp_cons _ .nil _).symm⟩

/-- Paths out of `.limSource` factorized through a selected subset `T_src : Set S_src`. -/
def networkFactorizedPaths (S_src S_sink : Set V) (T_src : Set S_src) :
    ∀ y : Paths (NetworkNode V S_src S_sink),
      Set (((Paths.of (NetworkNode V S_src S_sink)).obj .limSource) ⟶ y) :=
  fun y ↦ {q | ∃ (s : T_src) (r : Quiver.Path (NetworkNode.node s.1.1) y),
    q = (networkSourcePath s.1).comp r}
lemma networkFactorizedPaths_def (S_src S_sink : Set V) (T_src : Set S_src)
    (y : Paths (NetworkNode V S_src S_sink)) :
    networkFactorizedPaths S_src S_sink T_src y =
      {q | ∃ (s : T_src) (r : Quiver.Path (NetworkNode.node s.1.1) y),
        q = (networkSourcePath s.1).comp r} := rfl

/-- Commutative restriction square of `diagramAlphaFunctor` and `diagramAlphaι` along `p`. -/
theorem networkExtendedDiagram_diagramAlpha_comm (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V)
    (N : Submodule R ((networkExtendedDiagram F S_src S_sink).obj .limSource))
    {b c : V} (p : Quiver.Path b c) :
    let G := networkExtendedDiagram F S_src S_sink
    (diagramAlphaFunctor G .limSource N).map
        (networkEmbedPath (S_src := S_src) (S_sink := S_sink) p) ≫
        (diagramAlphaι G .limSource N).app (.node c) =
      (diagramAlphaι G .limSource N).app (.node b) ≫ F.map p := by
  intro G
  exact ((diagramAlphaι G ((Paths.of _).obj .limSource) N).naturality
    (X := (Paths.of _).obj (.node b)) (Y := (Paths.of _).obj (.node c)) (networkEmbedPath p)).trans
    (congrArg ((diagramAlphaι G ((Paths.of _).obj .limSource) N).app
      ((Paths.of _).obj (.node b)) ≫ ·) (networkExtendedDiagram_map_embedPath F S_src S_sink p))

private lemma subset_map_pathToNode (F : Paths V ⥤ ModuleCat.{v} R) (S_src S_sink : Set V)
    (T_src : Set S_src) (s : S_src) {v : V} (p : Quiver.Path s.1 v) :
    (sourceSubsetSubmodule (R := R) (fun r : S_src ↦ ↥(F.obj r.1)) T_src).map
      ((networkExtendedDiagram F S_src S_sink).map (networkPathToNode s p)).hom =
      ((sourceSubsetSubmodule (R := R) (fun r : S_src ↦ ↥(F.obj r.1)) T_src).map
        (LinearMap.proj s)).map (F.map p).hom :=
  (congrArg (Submodule.map · _) (networkExtendedDiagram_map_pathToNode F S_src S_sink s p)).trans
    (Submodule.map_comp _ _ _)

private lemma subset_map_pathToSink [DecidableEq V] (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) (T_src : Set S_src) (s : S_src) (t : S_sink) (p : Quiver.Path s.1 t.1) :
    (sourceSubsetSubmodule (R := R) (fun r : S_src ↦ ↥(F.obj r.1)) T_src).map
      ((networkExtendedDiagram F S_src S_sink).map (networkPathToSink s t p)).hom =
      ((sourceSubsetSubmodule (R := R) (fun r : S_src ↦ ↥(F.obj r.1)) T_src).map
        (LinearMap.proj s)).map
        ((DirectSum.lof R S_sink (fun r : S_sink ↦ ↥(F.obj r.1)) t).comp (F.map p).hom) := by
  have hhom : ((networkExtendedDiagram F S_src S_sink).map (networkPathToSink s t p)).hom =
      ((DirectSum.lof R S_sink (fun r : S_sink ↦ ↥(F.obj r.1)) t).comp (F.map p).hom).comp
        (LinearMap.proj (R := R) (φ := fun r : S_src ↦ ↥(F.obj r.1)) s) :=
    (networkExtendedDiagram_map_pathToSink F S_src S_sink s t p).trans (by
      rw [lof_eq_classical (fun r : S_sink ↦ ↥(F.obj r.1)) (Classical.typeDecidableEq S_sink)
        inferInstance t])
  exact (congrArg (Submodule.map · _) hhom).trans (Submodule.map_comp _ _ _)

/-- Source-subset evaluation at `.node v` on `sourceSubsetSubmodule` for `T_src`. -/
theorem networkExtendedDiagram_diagramAlpha_subset_node (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) (T_src : Set S_src) (v : V) :
    diagramAlpha (networkExtendedDiagram F S_src S_sink) .limSource
        (sourceSubsetSubmodule (R := R) (fun s : S_src ↦ ↥(F.obj s.1)) T_src) (.node v) =
      ⨆ (s : T_src) (p : Quiver.Path s.1.1 v), LinearMap.range (F.map p).hom := by
  let G := networkExtendedDiagram F S_src S_sink
  let N := sourceSubsetSubmodule (R := R) (fun s : S_src ↦ ↥(F.obj s.1)) T_src
  refine (diagramAlpha_def G ((Paths.of _).obj .limSource) N
    ((Paths.of _).obj (.node v))).trans (le_antisymm (iSup_le fun q ↦ ?_) (iSup_le fun s ↦ ?_))
  · rcases path_from_limSource_structure (y := .node v) q with ⟨s, p, rfl⟩
    refine (subset_map_pathToNode F S_src S_sink T_src s p).le.trans ?_
    by_cases hs : s ∈ T_src
    · rw [sourceSubsetSubmodule_map_proj_of_mem T_src hs, Submodule.map_top]
      exact le_iSup₂ (f := fun (s' : T_src) (p' : Quiver.Path s'.1.1 v) ↦
        LinearMap.range (F.map p').hom) ⟨s, hs⟩ p
    · rw [sourceSubsetSubmodule_map_proj_of_notMem T_src hs, Submodule.map_bot]; exact bot_le
  · refine iSup_le fun p ↦ ?_
    have hmap : N.map (G.map (networkPathToNode s.1 p)).hom = LinearMap.range (F.map p).hom :=
      (subset_map_pathToNode F S_src S_sink T_src s.1 p).trans
        (by rw [sourceSubsetSubmodule_map_proj_of_mem T_src s.2, Submodule.map_top])
    exact hmap.symm.le.trans (le_iSup
      (fun q : ((Paths.of (NetworkNode V S_src S_sink)).obj .limSource) ⟶
        (Paths.of (NetworkNode V S_src S_sink)).obj (.node v) ↦ N.map (G.map q).hom)
      (networkPathToNode s.1 p))

/-- Diagram `α` evaluation at `.node v` from `limSource` on `⊤`. -/
theorem networkExtendedDiagram_diagramAlpha_node (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) (v : V) :
    diagramAlpha (networkExtendedDiagram F S_src S_sink) .limSource ⊤ (.node v) =
      ⨆ (s : S_src) (p : Quiver.Path s.1 v), LinearMap.range (F.map p).hom :=
  (congrArg (fun N ↦ diagramAlpha (networkExtendedDiagram F S_src S_sink)
    ((Paths.of _).obj .limSource) N ((Paths.of _).obj (.node v)))
    sourceSubsetSubmodule_univ.symm).trans
    ((networkExtendedDiagram_diagramAlpha_subset_node F S_src S_sink Set.univ v).trans
      ((Equiv.Set.univ S_src).iSup_congr fun _ ↦ rfl))

/-- Restricting to `networkFactorizedPaths` on `sourceSubsetSubmodule` at `.node v` agrees with
`diagramAlpha` and the `T_src`-indexed range join. -/
theorem networkExtendedDiagram_diagramAlphaRestricted_subset_node (F : Paths V ⥤ ModuleCat.{v} R)
    (S_src S_sink : Set V) (T_src : Set S_src) (v : V) :
    diagramAlphaRestricted (networkExtendedDiagram F S_src S_sink) .limSource
        (sourceSubsetSubmodule (R := R) (fun s : S_src ↦ ↥(F.obj s.1)) T_src)
        (networkFactorizedPaths S_src S_sink T_src) (.node v) =
      ⨆ (s : T_src) (p : Quiver.Path s.1.1 v), LinearMap.range (F.map p).hom := by
  let G := networkExtendedDiagram F S_src S_sink
  let N := sourceSubsetSubmodule (R := R) (fun s : S_src ↦ ↥(F.obj s.1)) T_src
  refine le_antisymm ((diagramAlphaRestricted_le_diagramAlpha G ((Paths.of _).obj .limSource) N
    (networkFactorizedPaths S_src S_sink T_src) ((Paths.of _).obj (.node v))).trans_eq
    (networkExtendedDiagram_diagramAlpha_subset_node F S_src S_sink T_src v)) ?_
  refine (iSup_le fun s ↦ iSup_le fun p ↦ ?_).trans_eq
    (diagramAlphaRestricted_def G ((Paths.of _).obj .limSource) N
      (networkFactorizedPaths S_src S_sink T_src) ((Paths.of _).obj (.node v))).symm
  have hmem : networkPathToNode s.1 p ∈
      networkFactorizedPaths S_src S_sink T_src ((Paths.of _).obj (.node v)) :=
    ⟨s, networkEmbedPath p, rfl⟩
  have hmap : N.map (G.map (networkPathToNode s.1 p)).hom = LinearMap.range (F.map p).hom :=
    (subset_map_pathToNode F S_src S_sink T_src s.1 p).trans
      (by rw [sourceSubsetSubmodule_map_proj_of_mem T_src s.2, Submodule.map_top])
  exact hmap.symm.le.trans (le_biSup
    (fun q : ((Paths.of (NetworkNode V S_src S_sink)).obj .limSource) ⟶
      (Paths.of (NetworkNode V S_src S_sink)).obj (.node v) ↦ N.map (G.map q).hom) hmem)

/-- Source-subset evaluation at `.colimSink` on `sourceSubsetSubmodule` for `T_src`. -/
theorem networkExtendedDiagram_diagramAlpha_subset_colimSink [DecidableEq V]
    (F : Paths V ⥤ ModuleCat.{v} R) (S_src S_sink : Set V) (T_src : Set S_src) :
    diagramAlpha (networkExtendedDiagram F S_src S_sink) .limSource
        (sourceSubsetSubmodule (R := R) (fun s : S_src ↦ ↥(F.obj s.1)) T_src) .colimSink =
      ⨆ (s : T_src) (t : S_sink) (p : Quiver.Path s.1.1 t.1),
        LinearMap.range
          ((DirectSum.lof R S_sink (fun r : S_sink ↦ ↥(F.obj r.1)) t).comp (F.map p).hom) := by
  let G := networkExtendedDiagram F S_src S_sink
  let N := sourceSubsetSubmodule (R := R) (fun s : S_src ↦ ↥(F.obj s.1)) T_src
  refine (diagramAlpha_def G ((Paths.of _).obj .limSource) N
    ((Paths.of _).obj .colimSink)).trans (le_antisymm (iSup_le fun q ↦ ?_) (iSup_le fun s ↦ ?_))
  · rcases path_from_limSource_structure (y := .colimSink) q with ⟨s, t, p, rfl⟩
    refine (subset_map_pathToSink F S_src S_sink T_src s t p).le.trans ?_
    by_cases hs : s ∈ T_src
    · rw [sourceSubsetSubmodule_map_proj_of_mem T_src hs, Submodule.map_top]
      exact (le_iSup _ p).trans (le_iSup₂ (f := fun (s' : T_src) (t' : S_sink) ↦
        ⨆ p' : Quiver.Path s'.1.1 t'.1,
          LinearMap.range ((DirectSum.lof R S_sink (fun r : S_sink ↦ ↥(F.obj r.1)) t').comp
            (F.map p').hom)) ⟨s, hs⟩ t)
    · rw [sourceSubsetSubmodule_map_proj_of_notMem T_src hs, Submodule.map_bot]; exact bot_le
  · refine iSup_le fun t ↦ iSup_le fun p ↦ ?_
    have hmap : N.map (G.map (networkPathToSink s.1 t p)).hom = LinearMap.range
        ((DirectSum.lof R S_sink (fun r : S_sink ↦ ↥(F.obj r.1)) t).comp (F.map p).hom) :=
      (subset_map_pathToSink F S_src S_sink T_src s.1 t p).trans
        (by rw [sourceSubsetSubmodule_map_proj_of_mem T_src s.2, Submodule.map_top])
    exact hmap.symm.le.trans (le_iSup
      (fun q : ((Paths.of (NetworkNode V S_src S_sink)).obj .limSource) ⟶
        (Paths.of (NetworkNode V S_src S_sink)).obj .colimSink ↦ N.map (G.map q).hom)
      (networkPathToSink s.1 t p))

/-- Full network persistence at `.colimSink` from `limSource` on `⊤`. -/
theorem networkExtendedDiagram_diagramAlpha_colimSink [DecidableEq V]
    (F : Paths V ⥤ ModuleCat.{v} R) (S_src S_sink : Set V) :
    diagramAlpha (networkExtendedDiagram F S_src S_sink) .limSource ⊤ .colimSink =
      ⨆ (s : S_src) (t : S_sink) (p : Quiver.Path s.1 t.1),
        LinearMap.range
          ((DirectSum.lof R S_sink (fun r : S_sink ↦ ↥(F.obj r.1)) t).comp (F.map p).hom) :=
  (congrArg (fun N ↦ diagramAlpha (networkExtendedDiagram F S_src S_sink)
    ((Paths.of _).obj .limSource) N ((Paths.of _).obj .colimSink))
    sourceSubsetSubmodule_univ.symm).trans
    ((networkExtendedDiagram_diagramAlpha_subset_colimSink F S_src S_sink Set.univ).trans
      ((Equiv.Set.univ S_src).iSup_congr fun _ ↦ rfl))
end ExtendedNetworkQuiver

/-! ### Section 5.5: Concrete Non-Vacuity Benchmarks Over `ℤ` -/
section ConcreteBenchmarks
/-- Concrete `ℤ`-module witness for strict multi-preradical join aggregation on `ℤ × ZMod 4` with
`σ = α_{2ℤ}^ℤ` and `τ = 𝔱₂`. -/
theorem binaryJoinPreradical_int_strict_benchmark :
    let σ : ModuleCat.ModulePreradical.{0, 0} ℤ :=
      ModuleCat.alphaPreradical (ModuleCat.of ℤ ℤ) twoIntSubmodule
    let τ : ModuleCat.ModulePreradical.{0, 0} ℤ := twoTorsionPreradical.{0}
    let f₁ : ℤ →ₗ[ℤ] ℤ × ZMod 4 := LinearMap.inl ℤ ℤ (ZMod 4)
    let f₂ : ZMod 4 →ₗ[ℤ] ℤ × ZMod 4 := LinearMap.inr ℤ ℤ (ZMod 4)
    (σ (ModuleCat.of ℤ ℤ)).map f₁ <
        ((σ (ModuleCat.of ℤ ℤ)).prod (τ (ModuleCat.of ℤ (ZMod 4)))).map (binaryInputMap f₁ f₂) ∧
      (τ (ModuleCat.of ℤ (ZMod 4))).map f₂ <
        ((σ (ModuleCat.of ℤ ℤ)).prod (τ (ModuleCat.of ℤ (ZMod 4)))).map (binaryInputMap f₁ f₂) ∧
      ((σ (ModuleCat.of ℤ ℤ)).prod (τ (ModuleCat.of ℤ (ZMod 4)))).map (binaryInputMap f₁ f₂) ≤
        (σ ⊔ τ) (ModuleCat.of ℤ (ℤ × ZMod 4)) ∧
      (σ ⊔ τ) (ModuleCat.of ℤ (ℤ × ZMod 4)) < ⊤ := by
  intro σ τ f₁ f₂; rw [binaryJoinPreradical_map_eq]
  refine ⟨lt_of_le_of_ne le_sup_left fun h ↦ ?_, lt_of_le_of_ne le_sup_right fun h ↦ ?_,
    by rw [← binaryJoinPreradical_map_eq]; exact binaryJoinPreradical_map_le σ τ f₁ f₂,
    lt_of_le_of_ne le_top fun h ↦ ?_⟩
  · have h2 : (2 : ZMod 4) ∈ τ (ModuleCat.of ℤ (ZMod 4)) := by
      rw [mem_twoTorsionPreradical_iff]; change (2 : ℤ) • (2 : ZMod 4) = 0; decide
    have hmem : ((0 : ℤ), (2 : ZMod 4)) ∈
        (σ (ModuleCat.of ℤ ℤ)).map f₁ ⊔ (τ (ModuleCat.of ℤ (ZMod 4))).map f₂ :=
      Submodule.mem_sup_right ⟨(2 : ZMod 4), h2, rfl⟩
    rw [← h] at hmem; rcases hmem with ⟨n, _, hn⟩
    have hsnd : (0 : ZMod 4) = 2 := congrArg Prod.snd hn; exact absurd hsnd (by decide)
  · have h2 : ((2 : ℤ) : ModuleCat.of ℤ ℤ) ∈ σ (ModuleCat.of ℤ ℤ) := by
      rw [alphaPreradical_twoIntSubmodule_int, mem_twoIntSubmodule_iff]
      exact ⟨1, one_mul 2⟩
    have hmem : ((2 : ℤ), (0 : ZMod 4)) ∈
        (σ (ModuleCat.of ℤ ℤ)).map f₁ ⊔ (τ (ModuleCat.of ℤ (ZMod 4))).map f₂ :=
      Submodule.mem_sup_left ⟨(2 : ℤ), h2, rfl⟩
    rw [← h] at hmem; rcases hmem with ⟨z, _, hz⟩
    have hfst : (0 : ℤ) = 2 := congrArg Prod.fst hz; omega
  · have h10 : (((1 : ℤ), (0 : ZMod 4)) : ModuleCat.of ℤ (ℤ × ZMod 4)) ∈
        (⊤ : Submodule ℤ (ModuleCat.of ℤ (ℤ × ZMod 4))) := trivial
    rw [← h, ModuleCat.ModulePreradical.sup_apply, Submodule.mem_sup] at h10
    rcases h10 with ⟨u, hu, v, hv, huv⟩
    rcases mem_alphaPreradical_twoIntSubmodule_iff.mp hu with ⟨w, rfl⟩
    have hv1 : v.1 = 0 := by
      have hvfst : (2 : ℤ) * v.1 = 0 :=
        congrArg Prod.fst (mem_twoTorsionPreradical_iff.mp hv)
      omega
    have hfst : (2 : ℤ) * w.1 + v.1 = 1 := congrArg Prod.fst huv; omega

/-- Three-node quiver vertex type (`srcA ⇉ midB → sinkC`) for parallel-arrow aggregation over `ℤ`.
-/
inductive ParallelChannelVertex : Type
  | /-- Source node carrying `ℤ`. -/ srcA : ParallelChannelVertex
  | /-- Intermediate node carrying `ℤ × ℤ`. -/ midB : ParallelChannelVertex
  | /-- Sink node carrying `ℤ × ℤ`. -/ sinkC : ParallelChannelVertex
  deriving DecidableEq

/-- Multi-arrow quiver structure on `ParallelChannelVertex` (`Bool` parallel arrows `srcA ⟶ midB`).
-/
instance instQuiverParallelChannelVertex : Quiver.{0} ParallelChannelVertex where
  Hom | .srcA, .midB => Bool | .midB, .sinkC => Unit | _, _ => Empty

/-- Concrete Figure-1-style multi-arrow benchmark over `ℤ` with `range f₁ ≠ range f₂` and
`diagramAlpha = ⊤`. -/
theorem networkExtendedDiagram_parallel_int_strict_benchmark :
    let f₁ : ℤ →ₗ[ℤ] ℤ × ℤ := LinearMap.inl ℤ ℤ ℤ
    let f₂ : ℤ →ₗ[ℤ] ℤ × ℤ := LinearMap.inr ℤ ℤ ℤ
    let F : Paths ParallelChannelVertex ⥤ ModuleCat.{0} ℤ :=
      Paths.lift
        ({ obj := fun
             | .srcA => ModuleCat.of ℤ ℤ
             | .midB | .sinkC => ModuleCat.of ℤ (ℤ × ℤ)
           map := fun {u v} e ↦ match u, v, e with
             | .srcA, .midB, false => ModuleCat.ofHom f₁
             | .srcA, .midB, true => ModuleCat.ofHom f₂
             | .midB, .sinkC, () => 𝟙 (ModuleCat.of ℤ (ℤ × ℤ))
             | .srcA, .srcA, e | .srcA, .sinkC, e | .midB, .srcA, e | .midB, .midB, e
             | .sinkC, .srcA, e | .sinkC, .midB, e | .sinkC, .sinkC, e => Empty.elim e } :
          ParallelChannelVertex ⥤q ModuleCat.{0} ℤ)
    let S_src : Set ParallelChannelVertex := {.srcA}
    let S_sink : Set ParallelChannelVertex := {.sinkC}
    LinearMap.range f₁ ≠ LinearMap.range f₂ ∧
      LinearMap.range f₁ <
        diagramAlpha (networkExtendedDiagram F S_src S_sink) .limSource ⊤ (.node .midB) ∧
      LinearMap.range f₂ <
        diagramAlpha (networkExtendedDiagram F S_src S_sink) .limSource ⊤ (.node .midB) ∧
      diagramAlpha (networkExtendedDiagram F S_src S_sink) .limSource ⊤ (.node .midB) = ⊤ := by
  intro f₁ f₂ F S_src S_sink
  have htop :
      diagramAlpha (networkExtendedDiagram F S_src S_sink) .limSource ⊤ (.node .midB) = ⊤ := by
    refine (networkExtendedDiagram_diagramAlpha_node F S_src S_sink .midB).trans (eq_top_iff.mpr ?_)
    intro (x : ℤ × ℤ) _; let s₀ : S_src := ⟨.srcA, rfl⟩
    let p₁ := @Quiver.Hom.toPath ParallelChannelVertex _ .srcA .midB false
    let p₂ := @Quiver.Hom.toPath ParallelChannelVertex _ .srcA .midB true
    have h₁ := le_iSup₂ (f := fun (s : S_src) (p : Quiver.Path s.1 .midB) ↦
      LinearMap.range (F.map p).hom) s₀ p₁ ⟨x.1, by change f₁ x.1 = (x.1, 0); rfl⟩
    have h₂ := le_iSup₂ (f := fun (s : S_src) (p : Quiver.Path s.1 .midB) ↦
      LinearMap.range (F.map p).hom) s₀ p₂ ⟨x.2, by change f₂ x.2 = (0, x.2); rfl⟩
    have hsum : (((x.1, (0 : ℤ)) : ℤ × ℤ) + ((0 : ℤ), x.2)) = x := by ext <;> simp
    exact hsum ▸ add_mem h₁ h₂
  have hne₁ : LinearMap.range f₁ ≠ ⊤ := fun h ↦ by
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ LinearMap.range f₁ := by rw [h]; trivial
    rcases h01 with ⟨n, hn⟩; have hsnd : (0 : ℤ) = 1 := congrArg Prod.snd hn; omega
  have hne₂ : LinearMap.range f₂ ≠ ⊤ := fun h ↦ by
    have h10 : ((1 : ℤ), (0 : ℤ)) ∈ LinearMap.range f₂ := by rw [h]; trivial
    rcases h10 with ⟨n, hn⟩; have hfst : (0 : ℤ) = 1 := congrArg Prod.fst hn; omega
  have hne₁₂ : LinearMap.range f₁ ≠ LinearMap.range f₂ := fun h ↦ by
    have h10 : ((1 : ℤ), (0 : ℤ)) ∈ LinearMap.range f₂ := by rw [← h]; exact ⟨1, rfl⟩
    rcases h10 with ⟨n, hn⟩; have hfst : (0 : ℤ) = 1 := congrArg Prod.fst hn; omega
  exact ⟨hne₁₂, htop ▸ lt_of_le_of_ne le_top hne₁, htop ▸ lt_of_le_of_ne le_top hne₂, htop⟩
end ConcreteBenchmarks
end Papers.arxiv_2012_02886
