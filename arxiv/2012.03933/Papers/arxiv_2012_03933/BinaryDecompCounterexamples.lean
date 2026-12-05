module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03933.LineSystems
public import Papers.arxiv_2012_03933.ProjectiveLines
public import Papers.arxiv_2012_03933.RootLineSystems
public import Papers.arxiv_2012_03933.StarDecompositions
public import Papers.arxiv_2012_03933.ThreeGradings
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2012_03933.ThreeGradingClassification
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.D8Plus.Isometry
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Basic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.CosetMinimum
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus
import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

/-!
# Source-Errata Binary Decomposition Counterexamples (`E₈` and `D₄`)

Formalizes the two explicit counterexamples from Sections 2–3 of Benjamin Nasmith's *An Exceptional
Combinatorial Sequence and Standard Model Particles* (`arXiv:2012.03933`) showing that a binary
decomposition `L = L₀ ⊔ L₁` of a simply-laced root line system does not by itself force `L₁` to
satisfy `RepresentsGraph L₁ (nonOrthGraph L₁)` or arise from a `3`-grading:

* `e8_binary_decomp_counterexample`: on `E₈`, partitioning the `120` root lines into the `56`
  `D₈`-type lines and `64` spinor lines yields a genuine binary decomposition, even though `E₈`
  admits no nontrivial `3`-grading;
* `d4_binary_decomp_no_nonneg_counterexample`: on `D₄`, taking `L₀ = {±e₀ ± e₃, ±e₁ ± e₂}`
  (`4` lines) and `L₁ = L \ L₀` (`8` lines) yields a valid binary decomposition whose `L₁` fails
  `RepresentsGraph L₁ (nonOrthGraph L₁)` via a negative `4`-cycle.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace Matrix TauCeti
open Projectivization (mk submodule_mk)
open Finset

section IsometricTransport

private noncomputable def mapLine {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E ≃ₗᵢ[ℝ] F) : ℙ ℝ E ≃ ℙ ℝ F where
  toFun := Projectivization.map φ.toLinearEquiv.toLinearMap φ.injective
  invFun := Projectivization.map φ.symm.toLinearEquiv.toLinearMap φ.symm.injective
  left_inv := Projectivization.ind fun u _ ↦ by
    rw [Projectivization.map_mk, Projectivization.map_mk]; exact mk_congr_vec (φ.symm_apply_apply u)
  right_inv := Projectivization.ind fun u _ ↦ by
    rw [Projectivization.map_mk, Projectivization.map_mk]; exact mk_congr_vec (φ.apply_symm_apply u)

private lemma mapLine_mk {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E ≃ₗᵢ[ℝ] F) {u : E} (hu : u ≠ 0) :
    mapLine φ (mk ℝ u hu) = mk ℝ (φ u) (by simpa using φ.injective.ne hu) := rfl

private lemma mapLine_symm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E ≃ₗᵢ[ℝ] F) :
    (mapLine φ).symm = mapLine φ.symm := rfl

private lemma lineCosine_mapLine {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E ≃ₗᵢ[ℝ] F) (l₁ l₂ : ℙ ℝ E) :
    lineCosine (mapLine φ l₁) (mapLine φ l₂) = lineCosine l₁ l₂ :=
  Projectivization.ind (fun u _ ↦ Projectivization.ind (fun v _ ↦ by
    rw [mapLine_mk, mapLine_mk, lineCosine_mk, lineCosine_mk, φ.inner_map_map,
      φ.norm_map, φ.norm_map]) l₂) l₁

private lemma image_mapLine_symm_cancel {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [DecidableEq (ℙ ℝ E)] [DecidableEq (ℙ ℝ F)] (φ : E ≃ₗᵢ[ℝ] F) (A : Finset (ℙ ℝ E)) :
    (A.image (mapLine φ)).image (mapLine φ.symm) = A := by
  ext x; simp only [mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by
      rw [← mapLine_symm, (mapLine φ).symm_apply_apply] at h; exact h ▸ ha,
    fun hx ↦ ⟨mapLine φ x, ⟨x, hx, rfl⟩, by rw [← mapLine_symm, (mapLine φ).symm_apply_apply]⟩⟩

private lemma isStar_image_mapLine {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [DecidableEq (ℙ ℝ F)]
    (φ : E ≃ₗᵢ[ℝ] F) {S : Finset (ℙ ℝ E)} (hS : IsStar S) : IsStar (S.image (mapLine φ)) := by
  classical
  obtain ⟨hc, u₁, u₂, u₃, h1, h2, h3, n1, n2, n3, rfl, hs⟩ := (isStar_iff S).mp hS
  refine (isStar_iff _).mpr ⟨by rw [card_image_of_injective _ (mapLine φ).injective, hc],
    φ u₁, φ u₂, φ u₃, by simpa using φ.injective.ne h1, by simpa using φ.injective.ne h2,
    by simpa using φ.injective.ne h3, by simpa [φ.norm_map] using n1,
    by simpa [φ.norm_map] using n2, by simpa [φ.norm_map] using n3,
    by simp only [image_insert, image_singleton, mapLine_mk],
    by rw [← map_add, ← map_add, hs, map_zero]⟩

private lemma isLineSystem_image_mapLine {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [DecidableEq (ℙ ℝ F)]
    (φ : E ≃ₗᵢ[ℝ] F) {A : Finset (ℙ ℝ E)} (hA : IsLineSystem A) :
    IsLineSystem (A.image (mapLine φ)) := (isLineSystem_iff _).mpr fun _ hx _ hy hne ↦ by
  rw [mem_image] at hx hy; obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  rw [lineCosine_mapLine]; exact (isLineSystem_iff _).mp hA a ha b hb (fun hab ↦ hne (hab ▸ rfl))

private lemma isStarClosed_image_mapLine {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [DecidableEq (ℙ ℝ F)] (φ : E ≃ₗᵢ[ℝ] F) {A : Finset (ℙ ℝ E)}
    (hA : IsStarClosed A) : IsStarClosed (A.image (mapLine φ)) := by
  classical
  refine (isStarClosed_iff _).mpr ⟨isLineSystem_image_mapLine φ hA.isLineSystem,
    fun _ hx _ hy z hne hcos hS ↦ ?_⟩
  rw [mem_image] at hx hy; obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  rw [lineCosine_mapLine] at hcos
  have hpre : IsStar {a, b, (mapLine φ).symm z} := by
    have hinv (l : ℙ ℝ E) : mapLine φ.symm (mapLine φ l) = l := (mapLine φ).symm_apply_apply l
    rw [mapLine_symm]
    simpa [image_insert, image_singleton, hinv] using isStar_image_mapLine φ.symm hS
  exact mem_image.mpr ⟨_, ((isStarClosed_iff _).mp hA).2 a ha b hb _ (fun hab ↦ hne (hab ▸ rfl))
    hcos hpre, (mapLine φ).apply_symm_apply z⟩

private lemma isBinaryDecomp_image_mapLine {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [DecidableEq (ℙ ℝ F)] (φ : E ≃ₗᵢ[ℝ] F)
    {L L₀ L₁ : Finset (ℙ ℝ E)} (h : IsBinaryDecomp L L₀ L₁) :
    IsBinaryDecomp (L.image (mapLine φ)) (L₀.image (mapLine φ)) (L₁.image (mapLine φ)) := by
  classical
  have hsf : IsStarFree (L₁.image (mapLine φ)) := (isStarFree_iff _).mpr
    ⟨isLineSystem_image_mapLine φ h.isStarFree.isLineSystem, fun S hSsub hS ↦ by
      have hsub' : S.image (mapLine φ.symm) ⊆ L₁ := fun a ha ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨b, _, rfl⟩ := mem_image.mp (hSsub hx)
        rwa [← mapLine_symm, (mapLine φ).symm_apply_apply]
      exact (isStarFree_iff _).mp h.isStarFree |>.2 _ hsub' (isStar_image_mapLine φ.symm hS)⟩
  have hsc_eq : starClosure (L₁.image (mapLine φ)) = L.image (mapLine φ) := by
    refine Subset.antisymm (starClosure_minimal (Finset.image_subset_image
      (h.union_eq ▸ subset_union_right)) (isStarClosed_image_mapLine φ
        (h.starClosure_eq ▸ isStarClosed_starClosure h.isStarFree.isLineSystem))) fun x hx ↦ ?_
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
    have hpre : L₁ ⊆ (starClosure (L₁.image (mapLine φ))).image (mapLine φ.symm) := fun a ha ↦
      mem_image.mpr ⟨mapLine φ a, subset_starClosure _ (mem_image_of_mem _ ha),
        (mapLine φ).symm_apply_apply a⟩
    obtain ⟨y, hy, hyx⟩ := mem_image.mp (starClosure_minimal hpre (isStarClosed_image_mapLine φ.symm
      (isStarClosed_starClosure hsf.isLineSystem)) (h.starClosure_eq.symm ▸ hl))
    have hyl : y = mapLine φ l := (mapLine φ).symm.injective <| by
      rw [mapLine_symm]; exact hyx.trans ((mapLine φ).symm_apply_apply l).symm
    rw [← hyl]; exact hy
  refine (isBinaryDecomp_iff _ _ _).mpr ⟨Finset.disjoint_left.mpr (fun _ ha hb ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, heq⟩ := mem_image.mp hb
    exact Finset.disjoint_left.mp h.disjoint hx (((mapLine φ).injective heq) ▸ hy)),
    by rw [← image_union, h.union_eq], isStarClosed_image_mapLine φ h.isStarClosed, hsf, hsc_eq⟩

private lemma representsGraph_image_mapLine {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [DecidableEq (ℙ ℝ F)] (φ : E ≃ₗᵢ[ℝ] F) {A : Finset (ℙ ℝ E)}
    (hrep : RepresentsGraph A (nonOrthGraph A)) :
    RepresentsGraph (A.image (mapLine φ)) (nonOrthGraph (A.image (mapLine φ))) := by
  classical
  obtain ⟨f, v, hv, hadj⟩ := (representsGraph_def A (nonOrthGraph A)).mp hrep
  let e : A ≃ (A.image (mapLine φ)) :=
    { toFun x := ⟨mapLine φ x.1, mem_image_of_mem _ x.2⟩
      invFun y := ⟨(mapLine φ).symm y.1, by
        obtain ⟨a, ha, hax⟩ := mem_image.mp y.2; rw [← hax, (mapLine φ).symm_apply_apply]; exact ha⟩
      left_inv x := Subtype.ext ((mapLine φ).symm_apply_apply x.1)
      right_inv y := Subtype.ext ((mapLine φ).apply_symm_apply y.1) }
  refine (representsGraph_def _ _).mpr ⟨(e.symm.trans f).trans e, fun y ↦ φ (v (e.symm y)),
    fun y ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨h2, hx0, hmk⟩ := hv (e.symm y)
    exact ⟨by simpa [φ.norm_map] using h2, by simpa using φ.injective.ne hx0,
      (mapLine_mk φ hx0).symm.trans (congrArg (mapLine φ) hmk)⟩
  · have hne' : e.symm x ≠ e.symm y := fun h ↦ hxy (e.symm.injective h)
    have hadj_iff : (nonOrthGraph (A.image (mapLine φ))).Adj x y ↔
        (nonOrthGraph A).Adj (e.symm x) (e.symm y) := by
      simp only [nonOrthGraph_adj, ne_eq, e.symm.injective.ne_iff]
      refine and_congr Iff.rfl (not_congr ?_)
      simp only [lineOrthogonal_iff, e, Equiv.coe_fn_symm_mk, mapLine_symm, lineCosine_mapLine]
    rw [φ.inner_map_map, hadj_iff]; exact hadj (e.symm x) (e.symm y) hne'

private noncomputable def isomOfGramMatrix (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (s : Fin t.rank → EuclideanSpace ℝ (Fin t.rank))
    (hs : ∀ i j, ⟪s i, s j⟫_ℝ = (t.cartanMatrix i j : ℝ)) :
    EuclideanSpace ℝ (Fin t.rank) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin t.rank) := by
  let S : (Fin t.rank → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin t.rank) :=
    { toFun x := ∑ i, x i • s i
      map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' c x := by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
  have hS_in (x y : Fin t.rank → ℝ) :
      ⟪S x, S y⟫_ℝ = ⟪rootEuclideanMap t ht x, rootEuclideanMap t ht y⟫_ℝ := by
    rw [rootEuclideanMap_inner]
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hs, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let e₀ := LinearEquiv.ofBijective (rootEuclideanMap t ht) (rootEuclideanMap_bijective t ht)
  let L : EuclideanSpace ℝ (Fin t.rank) →ₗ[ℝ] EuclideanSpace ℝ (Fin t.rank) :=
    S.comp e₀.symm.toLinearMap
  have hL_in (u v : EuclideanSpace ℝ (Fin t.rank)) : ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ := by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, hS_in]
    congr 1 <;> exact e₀.apply_symm_apply _
  have hL_norm (u : EuclideanSpace ℝ (Fin t.rank)) : ‖L u‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq, ← real_inner_self_eq_norm_mul_norm,
      ← real_inner_self_eq_norm_mul_norm, hL_in]
  have hL_inj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun u hu ↦
    norm_eq_zero.mp ((hL_norm u).symm.trans (hu ▸ norm_zero))
  exact { toLinearEquiv := LinearEquiv.ofBijective L
            ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
          norm_map' := hL_norm }

private lemma isomOfGramMatrix_rootVec (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (s : Fin t.rank → EuclideanSpace ℝ (Fin t.rank))
    (hs : ∀ i j, ⟪s i, s j⟫_ℝ = (t.cartanMatrix i j : ℝ)) (k : Fin t.numRoots) :
    isomOfGramMatrix t ht s hs (rootVec t ht hv k) =
      ∑ i, ((t.simplyConnectedRootDatum hv).coroot k i : ℝ) • s i := by
  dsimp [isomOfGramMatrix]
  let e₀ := LinearEquiv.ofBijective (rootEuclideanMap t ht) (rootEuclideanMap_bijective t ht)
  have hrv : rootVec t ht hv k = e₀ (fun j ↦ ((t.simplyConnectedRootDatum hv).coroot k j : ℝ)) :=
    by rw [rootVec_apply]; rfl
  change (∑ i, (e₀.symm (rootVec t ht hv k) i) • s i) = _
  rw [hrv, e₀.symm_apply_apply]

private lemma euclidean_sum_apply {ι : Type*} [Fintype ι] {n : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ i : ι, f i) j = ∑ i : ι, f i j := by
  classical
  have hs (s : Finset ι) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  exact hs Finset.univ

private def eb (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i 1)

private def dVec (n : ℕ) (p : Fin n × Fin n × Bool) : EuclideanSpace ℝ (Fin n) :=
  if p.2.2 then eb n p.1 + eb n p.2.1 else eb n p.1 - eb n p.2.1

private lemma inner_eb_eb {n : ℕ} (i j : Fin n) :
    ⟪eb n i, eb n j⟫_ℝ = if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  dsimp [eb]; simp [Pi.single_apply, eq_comm]

private lemma dVec_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b) (sg : Bool) (k : Fin n) :
    dVec n (a, b, sg) k = if k = a then 1 else if k = b then (if sg then 1 else -1) else 0 := by
  by_cases hka : k = a
  · cases sg <;> simp [dVec, eb, hka, hab]
  · by_cases hkb : k = b
    · cases sg <;> simp [dVec, eb, hkb, hab.symm]
    · cases sg <;> simp [dVec, eb, hka, hkb]

private lemma dVec_sq_coord {n : ℕ} {a b : Fin n} (hab : a ≠ b) (sg : Bool) (j : Fin n) :
    (dVec n (a, b, sg) j) ^ 2 = if j = a ∨ j = b then 1 else 0 := by
  rw [dVec_apply hab]; split_ifs <;> norm_num at * <;> tauto

private lemma dVec_sq (n : ℕ) {a b : Fin n} (hab : a ≠ b) (sg : Bool) :
    ‖dVec n (a, b, sg)‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [dVec_sq_coord hab, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have hf : Finset.univ.filter (fun j : Fin n ↦ j = a ∨ j = b) = {a, b} := by ext j; simp
  rw [hf, Finset.card_pair hab]; norm_num

private lemma dVec_inner_zero {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n} {s₁ s₂ : Bool}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (h : (a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂) ∨ (a₁ = a₂ ∧ b₁ = b₂ ∧ s₁ ≠ s₂)) :
    ⟪dVec n (a₁, b₁, s₁), dVec n (a₂, b₂, s₂)⟫_ℝ = 0 := by
  rcases h with ⟨h11, h12, h21, h22⟩ | ⟨rfl, rfl, hne⟩
  · cases s₁ <;> cases s₂ <;> dsimp [dVec] <;>
      simp [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_eb_eb, h11, h12, h21, h22]
  · cases s₁ <;> cases s₂
    · exact absurd rfl hne
    · dsimp [dVec]
      rw [inner_sub_left, inner_add_right, inner_add_right, inner_eb_eb, inner_eb_eb,
        inner_eb_eb, inner_eb_eb]
      simp only [h1, h1.symm, ↓reduceIte]; ring
    · dsimp [dVec]
      rw [inner_add_left, inner_sub_right, inner_sub_right, inner_eb_eb, inner_eb_eb,
        inner_eb_eb, inner_eb_eb]
      simp only [h1, h1.symm, ↓reduceIte]; ring
    · exact absurd rfl hne

private lemma dVec_mk_inj (n : ℕ) {a₁ b₁ a₂ b₂ : Fin n} {s₁ s₂ : Bool}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hmk : mk ℝ (dVec n (a₁, b₁, s₁)) (nz_sq2 (dVec_sq n h1.ne s₁)) =
      mk ℝ (dVec n (a₂, b₂, s₂)) (nz_sq2 (dVec_sq n h2.ne s₂))) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ s₁ = s₂ := by
  have get_ab {u : EuclideanSpace ℝ (Fin n)} (hu : ∀ j, (u j) ^ 2 = (dVec n (a₂, b₂, s₂) j) ^ 2)
      (he : ∀ j, (dVec n (a₁, b₁, s₁) j) ^ 2 = (u j) ^ 2) : a₁ = a₂ ∧ b₁ = b₂ := by
    have hsq (j : Fin n) : (j = a₁ ∨ j = b₁) ↔ (j = a₂ ∨ j = b₂) := by
      have hj := (he j).trans (hu j); rw [dVec_sq_coord h1.ne, dVec_sq_coord h2.ne] at hj
      by_cases hL : j = a₁ ∨ j = b₁ <;> by_cases hR : j = a₂ ∨ j = b₂
      · exact iff_of_true hL hR
      · simp [hL, hR] at hj
      · simp [hL, hR] at hj
      · exact iff_of_false hL hR
    have ha12 := (hsq a₁).mp (.inl rfl); have hb12 := (hsq b₁).mp (.inr rfl)
    have ha21 := (hsq a₂).mpr (.inl rfl); have hb21 := (hsq b₂).mpr (.inr rfl)
    have h1' : a₁.1 < b₁.1 := h1; have h2' : a₂.1 < b₂.1 := h2
    simp only [Fin.ext_iff] at ha12 hb12 ha21 hb21
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  rcases eq_or_eq_neg_of_sq2_mk_eq (dVec_sq n h1.ne s₁) (dVec_sq n h2.ne s₂) hmk with h | h
  · obtain ⟨ha, hb⟩ := get_ab (fun _ ↦ rfl) fun j ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ (v j) ^ 2) h
    subst ha; subst hb
    have hb0 := congrArg (· b₁) (congrArg WithLp.ofLp h)
    change dVec n (a₁, b₁, s₁) b₁ = dVec n (a₁, b₁, s₂) b₁ at hb0
    rw [dVec_apply h1.ne, dVec_apply h1.ne] at hb0; simp only [h1.ne', ↓reduceIte] at hb0
    exact ⟨rfl, rfl, by cases s₁ <;> cases s₂ <;> simp_all <;> norm_num at hb0⟩
  · obtain ⟨ha, hb⟩ := get_ab (fun j ↦ by simp) fun j ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ (v j) ^ 2) h
    subst ha; subst hb
    have ha0 := congrArg (· a₁) (congrArg WithLp.ofLp h)
    change dVec n (a₁, b₁, s₁) a₁ = -dVec n (a₁, b₁, s₂) a₁ at ha0
    rw [dVec_apply h1.ne, dVec_apply h1.ne] at ha0; simp at ha0; norm_num at ha0

private noncomputable def dLine (n : ℕ) (a b : Fin n) (hab : a ≠ b) (sg : Bool) :
    ℙ ℝ (EuclideanSpace ℝ (Fin n)) := mk ℝ (dVec n (a, b, sg)) (nz_sq2 (dVec_sq n hab sg))

private noncomputable def dLines (n : ℕ) : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin n))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin n)))
  Finset.univ.image fun p : {p : Fin n × Fin n × Bool // p.1 < p.2.1} ↦
    dLine n p.1.1 p.1.2.1 p.2.ne p.1.2.2

private lemma dLines_card (n : ℕ) :
    (dLines n).card = Fintype.card {p : Fin n × Fin n × Bool // p.1 < p.2.1} := by
  classical
  dsimp [dLines]
  rw [Finset.card_image_of_injective _ (fun p q h ↦ by
    have ⟨ha, hb, hs⟩ := dVec_mk_inj n p.2 q.2 h; exact Subtype.ext (Prod.ext ha (Prod.ext hb hs))),
    Finset.card_univ]

private lemma mem_dLines {n : ℕ} {l : ℙ ℝ (EuclideanSpace ℝ (Fin n))} :
    l ∈ dLines n ↔ ∃ (a b : Fin n) (hab : a < b) (sg : Bool), dLine n a b hab.ne sg = l := by
  classical
  dsimp [dLines]; simp only [mem_image, mem_univ, true_and, Subtype.exists, Prod.exists]
  exact ⟨fun ⟨a, b, sg, h, e⟩ ↦ ⟨a, b, h, sg, e⟩, fun ⟨a, b, h, sg, e⟩ ↦ ⟨a, b, sg, h, e⟩⟩

private lemma int_sq_sum_two_mem_dLines (n : ℕ) {v : EuclideanSpace ℝ (Fin n)} (hv2 : ‖v‖ ^ 2 = 2)
    (z : Fin n → ℤ) (hz : ∀ j, v j = (z j : ℝ)) : mk ℝ v (nz_sq2 hv2) ∈ dLines n := by
  have hz_sq : ∑ j : Fin n, (z j) ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq] at hv2; simp_rw [hz] at hv2; exact_mod_cast hv2
  have hz_bd (j : Fin n) : z j = 0 ∨ z j = 1 ∨ z j = -1 := by
    have hle : (z j) ^ 2 ≤ 2 :=
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ j)).trans_eq hz_sq
    have h1 : z j ≤ 1 := by nlinarith
    have h2 : -1 ≤ z j := by nlinarith
    omega
  let supp := Finset.univ.filter fun j : Fin n ↦ z j ≠ 0
  have hsq_1 (j : Fin n) : (z j) ^ 2 = if j ∈ supp then 1 else 0 := by
    rcases hz_bd j with h | h | h <;> simp [supp, h]
  have hcard2 : supp.card = 2 := by
    simp_rw [hsq_1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter] at hz_sq
    exact_mod_cast hz_sq
  obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp hcard2
  wlog hab_lt : a < b generalizing a b
  · exact this b a hab.symm (by rw [hsupp, Finset.pair_comm])
      (lt_of_le_of_ne (not_lt.mp hab_lt) hab.symm)
  have hnz {x} (hx : x ∈ supp) : z x = 1 ∨ z x = -1 := by
    rcases hz_bd x with h | h | h
    · exact absurd h (mem_filter.mp hx).2
    · exact .inl h
    · exact .inr h
  have ha_nz := hnz (hsupp ▸ mem_insert_self a {b})
  have hb_nz := hnz (hsupp ▸ mem_insert_of_mem (mem_singleton_self b))
  have hother {j : Fin n} (hja : j ≠ a) (hjb : j ≠ b) : z j = 0 := by
    by_contra hnz'; have : j ∈ supp := mem_filter.mpr ⟨mem_univ _, hnz'⟩
    rw [hsupp, mem_insert, mem_singleton] at this; tauto
  let sg : Bool := decide (z a = z b)
  have hvec : v = if z a = 1 then dVec n (a, b, sg) else -dVec n (a, b, sg) := by
    ext j; have hj := hz j
    by_cases hja : j = a
    · subst hja; rcases ha_nz with ha1 | ha1 <;> rcases hb_nz with hb1 | hb1 <;>
        simp [sg, dVec_apply hab_lt.ne, hj, ha1, hb1]
    · by_cases hjb : j = b
      · subst hjb; rcases ha_nz with ha1 | ha1 <;> rcases hb_nz with hb1 | hb1 <;>
          simp [sg, dVec_apply hab_lt.ne, hj, ha1, hb1, hab_lt.ne']
      · have hz0 := hother hja hjb
        rcases ha_nz with ha1 | ha1 <;>
          simp [sg, dVec_apply hab_lt.ne, hj, ha1, hz0, hja, hjb]
  refine mem_dLines.mpr ⟨a, b, hab_lt, sg, ?_⟩
  split_ifs at hvec
  · exact mk_congr_vec hvec.symm
  · exact (mk_neg_eq _).symm.trans (mk_congr_vec hvec.symm)

private lemma star_sum_rep {n : ℕ} [DecidableEq (ℙ ℝ (EuclideanSpace ℝ (Fin n)))]
    {u₁ u₂ : EuclideanSpace ℝ (Fin n)} (h1 : ‖u₁‖ ^ 2 = 2) (h2 : ‖u₂‖ ^ 2 = 2)
    {l₃ : ℙ ℝ (EuclideanSpace ℝ (Fin n))} (hne : mk ℝ u₁ (nz_sq2 h1) ≠ mk ℝ u₂ (nz_sq2 h2))
    (hcos : lineCosine (mk ℝ u₁ (nz_sq2 h1)) (mk ℝ u₂ (nz_sq2 h2)) = 1 / 2)
    (hS : IsStar {mk ℝ u₁ (nz_sq2 h1), mk ℝ u₂ (nz_sq2 h2), l₃}) :
    ∃ (sgn2 : ℝ) (h3 : ‖u₁ + sgn2 • u₂‖ ^ 2 = 2),
      (sgn2 = 1 ∨ sgn2 = -1) ∧ l₃ = mk ℝ (u₁ + sgn2 • u₂) (nz_sq2 h3) := by
  have step (s : ℝ) (hs : s ≠ 0) (hin : ⟪u₁, s • u₂⟫_ℝ = -1) (h2s : ‖s • u₂‖ ^ 2 = 2) :
      ∃ h3 : ‖u₁ + s • u₂‖ ^ 2 = 2, l₃ = mk ℝ (u₁ + s • u₂) (nz_sq2 h3) := by
    have h3 : ‖u₁ + s • u₂‖ ^ 2 = 2 := by rw [norm_add_sq_real, h1, h2s, hin]; norm_num
    have hst := isStar_of_sq2_sum_zero h1 h2s (by rw [norm_neg]; exact h3 :
      ‖-(u₁ + s • u₂)‖ ^ 2 = 2) (by abel)
    rw [mk_smul_eq hs (nz_sq2 h2), mk_neg_eq (nz_sq2 h3)] at hst
    exact ⟨h3, (existsUnique_starThird hne hcos).unique hS hst⟩
  have habs : |⟪u₁, u₂⟫_ℝ| = 1 := by rw [lineCosine_sq2 h1 h2] at hcos; linarith
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with hin | hin
  · obtain ⟨h3, hl3⟩ := step (-1) (by norm_num)
      (by rw [real_inner_smul_right, hin]; norm_num) (by simpa using h2)
    exact ⟨-1, h3, .inr rfl, hl3⟩
  · obtain ⟨h3, hl3⟩ := step 1 one_ne_zero (by simpa using hin) (by simpa using h2)
    exact ⟨1, h3, .inl rfl, hl3⟩

end IsometricTransport

section E8Counterexample

/-- Source erratum (Section 3, lines 151–152, 242, 384–386): on `E₈`, partitioning the `120`
root lines into the `56` `D₈`-type lines and `64` spinor lines yields a genuine binary
decomposition `L₀ ⊔ L₁ = L`, even though `L₁` fails `RepresentsGraph L₁ (nonOrthGraph L₁)` and
`E₈` admits no nontrivial `3`-grading. -/
theorem e8_binary_decomp_counterexample :
    ∃ L₀ L₁ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E8.rank))),
      IsBinaryDecomp (rootLineSystem .E8 TauCeti.DynkinType.isSimplyLaced_E8
        TauCeti.DynkinType.valid_E8) L₀ L₁ ∧ L₀.card = 56 ∧ L₁.card = 64 ∧
      ¬ RepresentsGraph L₁ (nonOrthGraph L₁) ∧
      ¬ ∃ Φneg Φzero Φpos,
        IsThreeGrading (TauCeti.DynkinType.E8.simplyConnectedRootDatum
          TauCeti.DynkinType.valid_E8) Φneg Φzero Φpos ∧ Φpos.Nonempty := by
  classical
  let sE8 (i : Fin TauCeti.DynkinType.E8.rank) :
      EuclideanSpace ℝ (Fin TauCeti.DynkinType.E8.rank) :=
    WithLp.toLp 2 fun j ↦ (TauCeti.DynkinType.e8DoubledSimpleRoot i j : ℝ) / 2
  have hsE8 : ∀ i j, ⟪sE8 i, sE8 j⟫_ℝ = (TauCeti.DynkinType.E8.cartanMatrix i j : ℝ) := fun i j ↦ by
    have hc : ∑ k : Fin 8, (TauCeti.DynkinType.e8DoubledSimpleRoot i k : ℝ) *
        (TauCeti.DynkinType.e8DoubledSimpleRoot j k : ℝ) = 4 * (CartanMatrix.E 8 i j : ℝ) := by
      exact_mod_cast TauCeti.DynkinType.sum_e8DoubledSimpleRoot_mul_e8DoubledSimpleRoot i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, TauCeti.DynkinType.cartanMatrix_E8]
    change ∑ k : Fin 8, ((TauCeti.DynkinType.e8DoubledSimpleRoot j k : ℝ) / 2) *
      ((TauCeti.DynkinType.e8DoubledSimpleRoot i k : ℝ) / 2) = _
    have hsplit : (∑ k : Fin 8, ((TauCeti.DynkinType.e8DoubledSimpleRoot j k : ℝ) / 2) *
        ((TauCeti.DynkinType.e8DoubledSimpleRoot i k : ℝ) / 2)) =
        (∑ k : Fin 8, (TauCeti.DynkinType.e8DoubledSimpleRoot i k : ℝ) *
          (TauCeti.DynkinType.e8DoubledSimpleRoot j k : ℝ)) / 4 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, hc]; ring
  let φ : EuclideanSpace ℝ (Fin TauCeti.DynkinType.E8.rank) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) :=
    isomOfGramMatrix .E8 TauCeti.DynkinType.isSimplyLaced_E8 sE8 hsE8
  let L_std : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 8))) :=
    (rootLineSystem .E8 TauCeti.DynkinType.isSimplyLaced_E8 TauCeti.DynkinType.valid_E8).image
      (mapLine φ)
  let sgnZ (b : Bool) : ℤ := if b then -1 else 1
  let spinorVec (sg : Fin 8 → Bool) : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 fun j ↦ (sgnZ (sg j) : ℝ) / 2
  have sp_sq (sg : Fin 8 → Bool) : ‖spinorVec sg‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hj (j : Fin 8) : (spinorVec sg j) ^ 2 = 1 / 4 := by
      cases h : sg j <;> simp [spinorVec, sgnZ, h] <;> norm_num
    simp_rw [hj, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  let spinorLines : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 8))) := Finset.univ.image
    fun sg : {sg : Fin 8 → Bool // sg 0 = false ∧ (∏ j : Fin 8, sgnZ (sg j)) = 1} ↦
      mk ℝ (spinorVec sg.1) (nz_sq2 (sp_sq sg.1))
  have hd8_card_eq : (dLines 8).card = 56 := by rw [dLines_card 8]; decide
  have hsp_card_eq : spinorLines.card = 64 := by
    dsimp [spinorLines]
    rw [Finset.card_image_of_injective _ (fun f g hmk ↦ by
      rcases eq_or_eq_neg_of_sq2_mk_eq (sp_sq f.1) (sp_sq g.1) hmk with h | h
      · exact Subtype.ext (funext fun j ↦ by
          have hv := congrArg (· j) (congrArg WithLp.ofLp h)
          change (sgnZ (f.1 j) : ℝ) / 2 = (sgnZ (g.1 j) : ℝ) / 2 at hv
          cases hfj : f.1 j <;> cases hgj : g.1 j <;> simp_all [sgnZ] <;> norm_num at hv)
      · exfalso; have hv := congrArg (· 0) (congrArg WithLp.ofLp h)
        change (sgnZ (f.1 0) : ℝ) / 2 = -((sgnZ (g.1 0) : ℝ) / 2) at hv
        simp [f.2.1, g.2.1, sgnZ] at hv; norm_num at hv), Finset.card_univ]
    decide
  have hdisj_std : Disjoint (dLines 8) spinorLines := Finset.disjoint_left.mpr fun l hd hs ↦ by
    obtain ⟨a, b, hab, sg, rfl⟩ := mem_dLines.mp hd
    obtain ⟨f, _, hf⟩ := mem_image.mp hs
    rcases eq_or_eq_neg_of_sq2_mk_eq (sp_sq f.1) (dVec_sq 8 hab.ne sg) hf with h | h
    · have h0 := congrArg (· a) (congrArg WithLp.ofLp h)
      change (sgnZ (f.1 a) : ℝ) / 2 = dVec 8 (a, b, sg) a at h0
      rw [dVec_apply hab.ne] at h0
      cases hfa : f.1 a <;> (rw [hfa] at h0; dsimp [sgnZ] at h0; norm_num at h0)
    · have h0 := congrArg (· a) (congrArg WithLp.ofLp h)
      change (sgnZ (f.1 a) : ℝ) / 2 = -dVec 8 (a, b, sg) a at h0
      rw [dVec_apply hab.ne] at h0
      cases hfa : f.1 a <;> (rw [hfa] at h0; dsimp [sgnZ] at h0; norm_num at h0)
  have mk_spinor_mem (sg : Fin 8 → Bool) (hprod : (∏ j : Fin 8, sgnZ (sg j)) = 1) :
      mk ℝ (spinorVec sg) (nz_sq2 (sp_sq sg)) ∈ spinorLines := by
    let sg' : Fin 8 → Bool := fun j ↦ xor (sg j) (sg 0)
    have hsp' : sg' 0 = false ∧ (∏ j : Fin 8, sgnZ (sg' j)) = 1 :=
      ⟨by simp [sg'], by
        have hx (b : Bool) : sgnZ (xor b (sg 0)) = sgnZ (sg 0) * sgnZ b := by
          cases b <;> cases sg 0 <;> rfl
        simp_rw [sg', hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hprod,
          mul_one]; cases sg 0 <;> rfl⟩
    refine mem_image.mpr ⟨⟨sg', hsp'⟩, mem_univ _, ?_⟩
    cases h0 : sg 0
    · exact mk_congr_vec (WithLp.equiv 2 _ |>.injective (funext fun j ↦ by simp [sg', h0]))
    · exact (mk_congr_vec (WithLp.equiv 2 _ |>.injective (funext fun j ↦ by
        cases hsg : sg j <;> simp [spinorVec, sg', h0, hsg, sgnZ] <;> ring))).trans (mk_neg_eq _)
  have hsub_std : L_std ⊆ dLines 8 ∪ spinorLines := fun l hl ↦ by
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
    obtain ⟨k, rfl⟩ := (mem_rootLineSystem .E8 _ _ l').mp hl'
    let w : EuclideanSpace ℝ (Fin 8) := φ (rootVec .E8 TauCeti.DynkinType.isSimplyLaced_E8
      TauCeti.DynkinType.valid_E8 k)
    have hw2 : ‖w‖ ^ 2 = 2 := by
      change ‖φ (rootVec .E8 TauCeti.DynkinType.isSimplyLaced_E8
        TauCeti.DynkinType.valid_E8 k)‖ ^ 2 = 2
      rw [φ.norm_map, norm_sq_rootVec]
    rw [rootLine_apply, mapLine_mk]
    change mk ℝ w (nz_sq2 hw2) ∈ dLines 8 ∪ spinorLines
    let c := (TauCeti.DynkinType.E8.simplyConnectedRootDatum TauCeti.DynkinType.valid_E8).coroot k
    let q : Fin 8 → ℚ := ∑ i : Fin 8, c (finCongr TauCeti.DynkinType.rank_E8.symm i) •
      TauCeti.IntegralLattice.e8GlueRoot i
    have hq_mem : q ∈ (TauCeti.IntegralLattice.checkerboardPlusCarrier 8).1 :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (TauCeti.IntegralLattice.e8GlueRoot_mem_d8PlusCarrier i)
    have hq_eq (j : Fin 8) : w j = (q j : ℝ) := by
      have hrv : w = ∑ i : Fin TauCeti.DynkinType.E8.rank, (c i : ℝ) • sE8 i :=
        isomOfGramMatrix_rootVec .E8 TauCeti.DynkinType.isSimplyLaced_E8
          TauCeti.DynkinType.valid_E8 sE8 hsE8 k
      have hrv' : w j = ∑ i : Fin TauCeti.DynkinType.E8.rank, ((c i : ℝ) • sE8 i) j := by
        rw [hrv]; exact euclidean_sum_apply (fun i ↦ (c i : ℝ) • sE8 i) j
      rw [hrv', Fintype.sum_equiv (finCongr TauCeti.DynkinType.rank_E8) _
        (fun i : Fin 8 ↦ ((c (finCongr TauCeti.DynkinType.rank_E8.symm i) : ℝ) •
          sE8 (finCongr TauCeti.DynkinType.rank_E8.symm i)) j)
        fun x ↦ congrArg (fun idx ↦ ((c idx : ℝ) • sE8 idx) j)
          (Equiv.symm_apply_apply (finCongr TauCeti.DynkinType.rank_E8) x).symm]
      simp only [q, Finset.sum_apply, zsmul_eq_mul, Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (finCongr TauCeti.DynkinType.rank_E8.symm i : Fin 8) = i := Fin.ext rfl
      change (c (finCongr TauCeti.DynkinType.rank_E8.symm i) : ℝ) *
        ((TauCeti.DynkinType.e8DoubledSimpleRoot
          (finCongr TauCeti.DynkinType.rank_E8.symm i) j : ℝ) / 2) =
        (((c (finCongr TauCeti.DynkinType.rank_E8.symm i) : ℚ) *
          TauCeti.IntegralLattice.e8GlueRoot i j : ℚ) : ℝ)
      rw [TauCeti.IntegralLattice.e8GlueRoot_apply, hi]
      push_cast; rfl
    have hq_sq : ∑ j : Fin 8, (q j) ^ 2 = 2 := by
      have hn := hw2; rw [EuclideanSpace.real_norm_sq_eq] at hn
      simp_rw [hq_eq] at hn; exact_mod_cast hn
    rw [TauCeti.IntegralLattice.mem_checkerboardPlusCarrier_iff 8 (by decide)] at hq_mem
    rcases hq_mem with hd8 | hsp
    · rw [TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_iff] at hd8
      choose z hz_eq using hd8.1
      exact mem_union_left _
        (int_sq_sum_two_mem_dLines 8 hw2 z fun j ↦ by rw [hq_eq, hz_eq, Rat.cast_intCast])
    · have hfm : (TauCeti.IntegralLattice.checkerboardLattice 8).form q q = (8 : ℕ) / 4 := by
        rw [TauCeti.IntegralLattice.checkerboardLattice_form_apply]
        norm_num; simpa [sq] using hq_sq
      have hsp' : q - TauCeti.IntegralLattice.checkerboardSpinor 8 ∈
          TauCeti.IntegralLattice.checkerboardCarrier 8 := by
        rwa [← TauCeti.IntegralLattice.checkerboardLattice_carrier]
      obtain ⟨hq_half, hq_even⟩ :=
        (TauCeti.IntegralLattice.sub_checkerboardSpinor_mem_and_form_self_eq_iff (n := 8) q).mp
          ⟨hsp', hfm⟩
      let sg : Fin 8 → Bool := fun j ↦ decide (q j = -(1 / 2))
      have hfilt : (Finset.univ.filter fun j : Fin 8 ↦ q j = -(1 / 2)) =
          Finset.univ.filter fun j : Fin 8 ↦ sg j = true := by ext j; simp [sg]
      have hprod : (∏ j : Fin 8, sgnZ (sg j)) = 1 := by
        have hpow (j : Fin 8) : sgnZ (sg j) = if sg j then -1 else 1 := rfl
        simp_rw [hpow, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        obtain ⟨r, hr⟩ := hq_even; rw [← hfilt, hr, ← two_mul, pow_mul]; norm_num
      have hvec : w = spinorVec sg := (WithLp.equiv 2 (Fin 8 → ℝ)).injective (funext fun j ↦ by
        change w j = spinorVec sg j
        rw [hq_eq]; rcases hq_half j with hj | hj <;> simp [spinorVec, sg, sgnZ, hj] <;> norm_num)
      exact mem_union_right _ (by rw [mk_congr_vec hvec]; exact mk_spinor_mem sg hprod)
  have hL_std_card : L_std.card = 120 := by
    rw [Finset.card_image_of_injective _ (mapLine φ).injective, card_rootLineSystem,
      TauCeti.DynkinType.numRoots_E8]
  have hL_std_eq : L_std = dLines 8 ∪ spinorLines := Finset.eq_of_subset_of_card_le hsub_std
    (by rw [Finset.card_union_of_disjoint hdisj_std, hd8_card_eq, hsp_card_eq, hL_std_card])
  have not_sp_of_int {v : EuclideanSpace ℝ (Fin 8)} (hv2 : ‖v‖ ^ 2 = 2)
      (hint : ∀ j, ∃ z : ℤ, v j = z) : mk ℝ v (nz_sq2 hv2) ∉ spinorLines := fun hmem ↦ by
    obtain ⟨f, _, hf⟩ := mem_image.mp hmem; obtain ⟨z, hz⟩ := hint 0
    rcases eq_or_eq_neg_of_sq2_mk_eq hv2 (sp_sq f.1) hf.symm with h | h
    · have h0 := congrArg (· 0) (congrArg WithLp.ofLp h)
      rw [hz] at h0
      change (z : ℝ) = (sgnZ (f.1 0) : ℝ) / 2 at h0
      rw [f.2.1] at h0; dsimp [sgnZ] at h0
      have h2 : (2 * z : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (z : ℝ)) = 1)
      omega
    · have h0 := congrArg (· 0) (congrArg WithLp.ofLp h)
      rw [hz] at h0
      change (z : ℝ) = -((sgnZ (f.1 0) : ℝ) / 2) at h0
      rw [f.2.1] at h0; dsimp [sgnZ] at h0
      have h2 : (2 * z : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (z : ℝ)) = -1)
      omega
  have hL_std_ls : IsLineSystem L_std :=
    isLineSystem_image_mapLine φ (isLineSystem_rootLineSystem .E8 _ _)
  have hd8_sc : IsStarClosed (dLines 8) := (isStarClosed_iff _).mpr
    ⟨hL_std_ls.subset (by rw [hL_std_eq]; exact subset_union_left),
      fun l₁ hl1 l₂ hl2 l₃ hne hcos hS ↦ by
      have hl3L : l₃ ∈ L_std := ((isStarClosed_iff _).mp
        (isStarClosed_image_mapLine φ (isStarClosed_rootLineSystem .E8 _ _))).2
          l₁ (show l₁ ∈ L_std by rw [hL_std_eq]; exact mem_union_left _ hl1)
          l₂ (show l₂ ∈ L_std by rw [hL_std_eq]; exact mem_union_left _ hl2) l₃ hne hcos hS
      obtain ⟨a₁, b₁, hab₁, sg₁, rfl⟩ := mem_dLines.mp hl1
      obtain ⟨a₂, b₂, hab₂, sg₂, rfl⟩ := mem_dLines.mp hl2
      obtain ⟨s, hs3, hsg, rfl⟩ := star_sum_rep (dVec_sq 8 hab₁.ne sg₁) (dVec_sq 8 hab₂.ne sg₂)
        hne hcos hS
      rw [hL_std_eq] at hl3L
      rcases mem_union.mp hl3L with hd | hsp
      · exact hd
      · exfalso; refine not_sp_of_int hs3 (fun j ↦ ?_) hsp
        have hint (a b : Fin 8) (hab : a ≠ b) (sg : Bool) (k : Fin 8) :
            ∃ z : ℤ, dVec 8 (a, b, sg) k = z := by
          rw [dVec_apply hab]; split_ifs <;>
            [exact ⟨1, by norm_num⟩; exact ⟨1, by norm_num⟩;
             exact ⟨-1, by norm_num⟩; exact ⟨0, by norm_num⟩]
        obtain ⟨z1, hz1⟩ := hint a₁ b₁ hab₁.ne sg₁ j; obtain ⟨z2, hz2⟩ := hint a₂ b₂ hab₂.ne sg₂ j
        rcases hsg with rfl | rfl
        · exact ⟨z1 + z2, by simp [hz1, hz2]⟩
        · exact ⟨z1 - z2, by simp [hz1, hz2, sub_eq_add_neg]⟩⟩
  have hsp_sf : IsStarFree spinorLines := (isStarFree_iff _).mpr
    ⟨hL_std_ls.subset (by rw [hL_std_eq]; exact subset_union_right), fun S hSsub hS ↦ by
      obtain ⟨hc_S, u₁, u₂, u₃, hw₁, hw₂, hw₃, _, _, _, rfl, _⟩ := (isStar_iff S).mp hS
      have hne12 : mk ℝ u₁ hw₁ ≠ mk ℝ u₂ hw₂ := fun h ↦ by
        rw [h, Finset.insert_idem] at hc_S
        have hcle := Finset.card_le_two (a := mk ℝ u₂ hw₂) (b := mk ℝ u₃ hw₃); omega
      have hm1 := hSsub (mem_insert_self _ _)
      have hm2 := hSsub (mem_insert_of_mem (mem_insert_self _ _))
      have hm3 := hSsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      obtain ⟨f1, _, hf1⟩ := mem_image.mp hm1; obtain ⟨f2, _, hf2⟩ := mem_image.mp hm2
      rw [← hf1] at hne12 hS hm1
      rw [← hf2] at hne12 hS hm2
      have hcos : lineCosine (mk ℝ (spinorVec f1.1) (nz_sq2 (sp_sq f1.1)))
          (mk ℝ (spinorVec f2.1) (nz_sq2 (sp_sq f2.1))) = 1 / 2 :=
        ((hL_std_ls.subset (by rw [hL_std_eq]; exact subset_union_right)).cosine_eq_zero_or_half
          hm1 hm2 hne12).resolve_left fun ho ↦ by
            have hi := (IsStar.isEquiangularWith hS).lineCosine_eq (mem_insert_self _ _)
              (mem_insert_of_mem (mem_insert_self _ _)) hne12
            rw [lineOrthogonal_iff] at ho; rw [ho] at hi; norm_num at hi
      obtain ⟨s, hs3, hsg, h3eq⟩ := star_sum_rep (sp_sq f1.1) (sp_sq f2.1) hne12 hcos hS
      refine not_sp_of_int hs3 (fun j ↦ ?_) (h3eq ▸ hm3)
      have hz (sg : Bool) (c : ℝ) (hc : c = 1 ∨ c = -1) :
          ∃ z : ℤ, (sgnZ sg : ℝ) / 2 + c * ((sgnZ (f2.1 j) : ℝ) / 2) = z := by
        rcases hc with rfl | rfl <;> cases sg <;> cases f2.1 j
        · exact ⟨1, by dsimp [sgnZ]; norm_num⟩
        · exact ⟨0, by dsimp [sgnZ]; norm_num⟩
        · exact ⟨0, by dsimp [sgnZ]; norm_num⟩
        · exact ⟨-1, by dsimp [sgnZ]; norm_num⟩
        · exact ⟨0, by dsimp [sgnZ]; norm_num⟩
        · exact ⟨1, by dsimp [sgnZ]; norm_num⟩
        · exact ⟨-1, by dsimp [sgnZ]; norm_num⟩
        · exact ⟨0, by dsimp [sgnZ]; norm_num⟩
      simpa [spinorVec] using hz (f1.1 j) s hsg⟩
  have hsp_sc : starClosure spinorLines = L_std := by
    refine Subset.antisymm (starClosure_minimal (by rw [hL_std_eq]; exact subset_union_right)
      (isStarClosed_image_mapLine φ (isStarClosed_rootLineSystem .E8 _ _))) fun l hl ↦ ?_
    rw [hL_std_eq] at hl
    rcases mem_union.mp hl with hd | hsp
    · obtain ⟨a, b, hab, sg, rfl⟩ := mem_dLines.mp hd
      have hex : ∃ j₀ : Fin 8, j₀ ≠ a ∧ j₀ ≠ b := by
        have h6 : ({a, b}ᶜ : Finset (Fin 8)).Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl, Finset.card_pair hab.ne, Fintype.card_fin]
          omega
        obtain ⟨j₀, hj₀⟩ := h6; exact ⟨j₀, by simpa using hj₀⟩
      obtain ⟨j₀, hja, hjb⟩ := hex
      let s1 : Fin 8 → Bool := fun j ↦ if j = b then !sg else if j = j₀ then !sg else false
      let s2 : Fin 8 → Bool := fun j ↦ if j = a then false else if j = b then !sg else !s1 j
      have hp1 : (∏ j : Fin 8, sgnZ (s1 j)) = 1 := by
        have h2 : sgnZ (!sg) * sgnZ (!sg) = 1 := by cases sg <;> rfl
        have hprod1 : (∏ j ∈ Finset.univ, sgnZ (s1 j)) = sgnZ (s1 b) * sgnZ (s1 j₀) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ b),
            ← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨hjb, mem_univ j₀⟩)]
          have h1 : ∏ j ∈ (Finset.univ.erase b).erase j₀, sgnZ (s1 j) = 1 := Finset.prod_eq_one
            fun j hj ↦ by
              have h1 := (mem_erase.mp (mem_erase.mp hj).2).1
              have h2' := (mem_erase.mp hj).1; simp [s1, h1, h2', sgnZ]
          rw [h1, mul_one]
        rw [hprod1, show s1 b = !sg by simp [s1], show s1 j₀ = !sg by simp [s1, hjb], h2]
      have hp2 : (∏ j : Fin 8, sgnZ (s2 j)) = 1 := by
        have hflip (j : Fin 8) : sgnZ (s2 j) = (if j = a ∨ j = b then 1 else -1) * sgnZ (s1 j) := by
          by_cases ha' : j = a <;> by_cases hb' : j = b
          · exact absurd (ha'.symm.trans hb') hab.ne
          · subst ha'; simp [s2, s1, hab.ne, hja.symm, sgnZ]
          · subst hb'; cases sg <;> simp [s2, s1, hab.ne', sgnZ]
          · simp [s2, ha', hb']; cases s1 j <;> simp [sgnZ]
        simp_rw [hflip, Finset.prod_mul_distrib, hp1, mul_one]
        have hsub : Finset.univ.filter (fun j : Fin 8 ↦ ¬(j = a ∨ j = b)) =
            ({a, b} : Finset (Fin 8))ᶜ := by ext j; simp
        have hpow : (∏ j : Fin 8, if j = a ∨ j = b then (1 : ℤ) else -1) =
            (-1) ^ (Finset.univ.filter fun j : Fin 8 ↦ ¬(j = a ∨ j = b)).card := by
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        rw [hpow, hsub, Finset.card_compl, Finset.card_pair hab.ne, Fintype.card_fin]; norm_num
      have hadd : spinorVec s1 + spinorVec s2 + (-dVec 8 (a, b, sg)) = 0 :=
        WithLp.equiv 2 _ |>.injective (funext fun j ↦ by
          by_cases ha' : j = a <;> by_cases hb' : j = b
          · exact absurd (ha'.symm.trans hb') hab.ne
          · subst ha'; simp [spinorVec, s1, s2, dVec_apply hab.ne, sgnZ, hab.ne, hja.symm]
            norm_num
          · subst hb'; cases sg
            · simp [spinorVec, s1, s2, dVec_apply hab.ne, sgnZ, hab.ne']
            · simp [spinorVec, s1, s2, dVec_apply hab.ne, sgnZ, hab.ne']; norm_num
          · simp [spinorVec, s2, dVec_apply hab.ne, ha', hb']
            cases s1 j <;> simp [sgnZ] <;> norm_num)
      have hst := isStar_of_sq2_sum_zero (sp_sq s1) (sp_sq s2)
        (norm_neg (dVec 8 (a, b, sg)) ▸ dVec_sq 8 hab.ne sg) hadd
      rw [mk_neg_eq (nz_sq2 (dVec_sq 8 hab.ne sg))] at hst
      have hne12 : mk ℝ (spinorVec s1) (nz_sq2 (sp_sq s1)) ≠
          mk ℝ (spinorVec s2) (nz_sq2 (sp_sq s2)) := fun heq ↦ by
        have h3c := hst.card_eq_three
        rw [heq, Finset.insert_idem] at h3c
        have hle' := Finset.card_le_two (a := mk ℝ (spinorVec s2) (nz_sq2 (sp_sq s2)))
          (b := mk ℝ (dVec 8 (a, b, sg)) (nz_sq2 (dVec_sq 8 hab.ne sg))); omega
      have hcos12 : lineCosine (mk ℝ (spinorVec s1) (nz_sq2 (sp_sq s1)))
          (mk ℝ (spinorVec s2) (nz_sq2 (sp_sq s2))) = 1 / 2 :=
        (IsStar.isEquiangularWith hst).lineCosine_eq (mem_insert_self _ _)
          (mem_insert_of_mem (mem_insert_self _ _)) hne12
      exact ((isStarClosed_iff _).mp (isStarClosed_starClosure hsp_sf.isLineSystem)).2 _
        (subset_starClosure _ (mk_spinor_mem s1 hp1)) _
        (subset_starClosure _ (mk_spinor_mem s2 hp2)) _ hne12 hcos12 hst
    · exact subset_starClosure _ hsp
  have hbin_std : IsBinaryDecomp L_std (dLines 8) spinorLines :=
    (isBinaryDecomp_iff _ _ _).mpr ⟨hdisj_std, hL_std_eq.symm, hd8_sc, hsp_sf, hsp_sc⟩
  let L₀ := (dLines 8).image (mapLine φ.symm)
  let L₁ := spinorLines.image (mapLine φ.symm)
  have hbin := image_mapLine_symm_cancel φ _ ▸ isBinaryDecomp_image_mapLine φ.symm hbin_std
  have hc0 : L₀.card = 56 := by
    rw [Finset.card_image_of_injective _ (mapLine φ.symm).injective, hd8_card_eq]
  have hc1 : L₁.card = 64 := by
    rw [Finset.card_image_of_injective _ (mapLine φ.symm).injective, hsp_card_eq]
  have hno3 : ¬ ∃ Φneg Φzero Φpos,
      IsThreeGrading (TauCeti.DynkinType.E8.simplyConnectedRootDatum TauCeti.DynkinType.valid_E8)
        Φneg Φzero Φpos ∧ Φpos.Nonempty := by
    rintro ⟨Φneg, Φzero, Φpos, h3, hne⟩
    let PR := TauCeti.DynkinType.E8.rationalRootSystem TauCeti.DynkinType.valid_E8
    let bR := TauCeti.DynkinType.E8.rationalBase TauCeti.DynkinType.valid_E8
    have h3R : IsThreeGrading PR Φneg Φzero Φpos :=
      ⟨h3.union_eq, h3.disjoint_neg_zero, h3.disjoint_neg_pos, h3.disjoint_zero_pos,
        fun i ↦ by rw [TauCeti.DynkinType.reflectionPerm_rationalRootSystem]; exact h3.symm i,
        fun a ha b hb i hi j hj k hk ↦ by
          refine h3.sum_closed a ha b hb i hi j hj k ?_
          have hmp := (TauCeti.DynkinType.root_rationalRootSystem_eq_add_zsmul_iff
            TauCeti.DynkinType.E8 TauCeti.DynkinType.valid_E8 j i k 1).mp
          simp only [Int.cast_one, one_smul] at hmp
          exact hmp hk,
        fun k ↦ by
          rw [h3.zero_iff]; refine exists_congr fun i ↦ and_congr Iff.rfl <|
            exists_congr fun j ↦ and_congr Iff.rfl ?_
          have hiff := TauCeti.DynkinType.root_rationalRootSystem_eq_add_zsmul_iff
            TauCeti.DynkinType.E8 TauCeti.DynkinType.valid_E8 j i k (-1)
          simp only [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg] at hiff
          exact hiff.symm⟩
    have htype : TauCeti.classifiedDynkinType bR = .E8 :=
      (TauCeti.DynkinType.hasCartanType_rationalRootSystem TauCeti.DynkinType.E8
        TauCeti.DynkinType.valid_E8).classifiedDynkinType_eq TauCeti.DynkinType.valid_E8
    exact not_exists_threeGrading_of_E8_F4_G2 bR (.inl htype) h3R hne
  have hnorep : ¬ RepresentsGraph L₁ (nonOrthGraph L₁) := fun hrep ↦ by
    obtain ⟨Φneg, Φzero, Φpos, h3, hne, _, _⟩ :=
      isThreeGrading_of_isBinaryDecomp_of_representsGraph .E8 TauCeti.DynkinType.isSimplyLaced_E8
        TauCeti.DynkinType.valid_E8 hbin hrep
    exact hno3 ⟨Φneg, Φzero, Φpos, h3, hne⟩
  exact ⟨L₀, L₁, hbin, hc0, hc1, hnorep, hno3⟩

end E8Counterexample

section D4Counterexample

private noncomputable def d4l (a b : Fin 4) (sg : Bool) : ℙ ℝ (EuclideanSpace ℝ (Fin 4)) :=
  if h : a ≠ b then dLine 4 a b h sg else dLine 4 0 1 (by decide) true

private lemma d4l_eq {a b : Fin 4} (hab : a ≠ b) (sg : Bool) :
    d4l a b sg = dLine 4 a b hab sg := by simp [d4l, hab]

private lemma hne_d4l {a₁ b₁ a₂ b₂ : Fin 4} {s₁ s₂ : Bool} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hne : (a₁, b₁, s₁) ≠ (a₂, b₂, s₂)) : d4l a₁ b₁ s₁ ≠ d4l a₂ b₂ s₂ := fun heq ↦ by
  rw [d4l_eq h1.ne, d4l_eq h2.ne] at heq
  have ⟨ha, hb, hs⟩ := dVec_mk_inj 4 h1 h2 heq
  exact hne (Prod.ext ha (Prod.ext hb hs))

private lemma d4_orth {a₁ b₁ a₂ b₂ : Fin 4} (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) {s₁ s₂ : Bool}
    (h : (a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂) ∨ (a₁ = a₂ ∧ b₁ = b₂ ∧ s₁ ≠ s₂)) :
    lineCosine (d4l a₁ b₁ s₁) (d4l a₂ b₂ s₂) = 0 := by
  rw [d4l_eq h1, d4l_eq h2]
  dsimp only [dLine]
  rw [lineCosine_sq2 (dVec_sq 4 h1 s₁) (dVec_sq 4 h2 s₂), dVec_inner_zero h1 h2 h]; norm_num

private lemma fin4_pairs {a b : Fin 4} (hab : a < b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
    (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
  have ha : a.1 < 4 := a.isLt; have hb : b.1 < 4 := b.isLt; have hab' : a.1 < b.1 := hab
  simp only [Fin.ext_iff]; omega

private lemma d4_std_lineSystem_eq [DecidableEq (ℙ ℝ (EuclideanSpace ℝ (Fin 4)))] :
    let hvD4 : (TauCeti.DynkinType.D 4).Valid := TauCeti.DynkinType.valid_D.mpr (by decide)
    ∃ φ : EuclideanSpace ℝ (Fin (TauCeti.DynkinType.D 4).rank) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      (rootLineSystem (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4) hvD4).image (mapLine φ) =
        dLines 4 := by
  classical
  let hvD4 : (TauCeti.DynkinType.D 4).Valid := TauCeti.DynkinType.valid_D.mpr (by decide)
  let sD4 (i : Fin (TauCeti.DynkinType.D 4).rank) :
      EuclideanSpace ℝ (Fin (TauCeti.DynkinType.D 4).rank) :=
    WithLp.toLp 2 fun j ↦ (TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) i j : ℝ)
  have hsD4 : ∀ i j, ⟪sD4 i, sD4 j⟫_ℝ = ((TauCeti.DynkinType.D 4).cartanMatrix i j : ℝ) := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, TauCeti.DynkinType.cartanMatrix_D]
    let i' : Fin 4 := finCongr (TauCeti.DynkinType.rank_D 4) i
    let j' : Fin 4 := finCongr (TauCeti.DynkinType.rank_D 4) j
    have hd : TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) j' ⬝ᵥ
        TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) i' = CartanMatrix.D 4 i' j' := by
      rw [dotProduct_comm, TauCeti.DynkinType.typeDSimpleRoot_dotProduct_typeDSimpleRoot]
    change (∑ k : Fin 4, (TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) j' k : ℝ) *
      (TauCeti.DynkinType.typeDSimpleRoot 4 (by decide) i' k : ℝ)) =
      (CartanMatrix.D 4 i' j' : ℝ)
    exact_mod_cast hd
  let φ : EuclideanSpace ℝ (Fin (TauCeti.DynkinType.D 4).rank) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 4) :=
    isomOfGramMatrix (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4) sD4 hsD4
  let L_std : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 4))) :=
    (rootLineSystem (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4) hvD4).image (mapLine φ)
  have hd4_card : (dLines 4).card = 12 := by rw [dLines_card 4]; decide
  have hsub_std : L_std ⊆ dLines 4 := fun l hl ↦ by
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
    obtain ⟨k, rfl⟩ := (mem_rootLineSystem (.D 4) _ _ l').mp hl'
    let w : EuclideanSpace ℝ (Fin 4) :=
      φ (rootVec (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4) hvD4 k)
    have hw2 : ‖w‖ ^ 2 = 2 := by
      change ‖φ (rootVec (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4) hvD4 k)‖ ^ 2 = 2
      rw [φ.norm_map, norm_sq_rootVec]
    rw [rootLine_apply, mapLine_mk]
    change mk ℝ w (nz_sq2 hw2) ∈ dLines 4
    let k' : Fin (2 * 4 * (4 - 1)) := k
    let x := TauCeti.DynkinType.typeDRootEquiv 4 (by decide) k'
    have hcor (j : Fin 4) : w j = (x.1 j : ℝ) := by
      have hrv : w = ∑ i : Fin (TauCeti.DynkinType.D 4).rank,
          (((TauCeti.DynkinType.D 4).simplyConnectedRootDatum hvD4).coroot k i : ℝ) • sD4 i :=
        isomOfGramMatrix_rootVec (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4) hvD4 sD4 hsD4 k
      have hrv' : w j = ∑ i : Fin (TauCeti.DynkinType.D 4).rank,
          ((((TauCeti.DynkinType.D 4).simplyConnectedRootDatum hvD4).coroot k i : ℝ) •
            sD4 i) j := by
        rw [hrv]
        exact euclidean_sum_apply
          (fun i ↦ (((TauCeti.DynkinType.D 4).simplyConnectedRootDatum hvD4).coroot k i : ℝ) •
            sD4 i) j
      have hc_eq : ((TauCeti.DynkinType.D 4).simplyConnectedRootDatum hvD4).coroot k =
          TauCeti.DynkinType.typeDSimpleRootCoordinates 4 (by decide) x :=
        (congrArg (fun P ↦ P.coroot k)
          (TauCeti.DynkinType.simplyConnectedRootDatum_D 4 hvD4)).trans
          (TauCeti.DynkinType.coroot_typeDSimplyConnectedRootDatum (n := 4) (by decide) k')
      have hsum := TauCeti.DynkinType.sum_smul_typeDSimpleRootCoordinates (n := 4) (by decide)
        (TauCeti.DynkinType.even_sum_typeDRoot x)
      rw [hrv', Fintype.sum_equiv (finCongr (TauCeti.DynkinType.rank_D 4)) _
        (fun i : Fin 4 ↦
          ((((TauCeti.DynkinType.D 4).simplyConnectedRootDatum hvD4).coroot k
            (finCongr (TauCeti.DynkinType.rank_D 4).symm i) : ℝ) •
            sD4 (finCongr (TauCeti.DynkinType.rank_D 4).symm i)) j)
        fun x ↦ congrArg
          (fun idx ↦ ((((TauCeti.DynkinType.D 4).simplyConnectedRootDatum hvD4).coroot k idx : ℝ) •
            sD4 idx) j)
          (Equiv.symm_apply_apply (finCongr (TauCeti.DynkinType.rank_D 4)) x).symm]
      change (∑ i : Fin 4,
        ((((TauCeti.DynkinType.D 4).simplyConnectedRootDatum hvD4).coroot k
          (finCongr (TauCeti.DynkinType.rank_D 4).symm i) : ℝ) *
        (TauCeti.DynkinType.typeDSimpleRoot 4 (by decide)
          (finCongr (TauCeti.DynkinType.rank_D 4).symm i) j : ℝ))) = (x.1 j : ℝ)
      rw [hc_eq]
      have hfin (i : Fin 4) : (finCongr (TauCeti.DynkinType.rank_D 4).symm i : Fin 4) = i :=
        Fin.ext rfl
      simp_rw [hfin]
      exact_mod_cast (by
        simpa [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul] using congrFun hsum j)
    exact int_sq_sum_two_mem_dLines 4 hw2 x.1 hcor
  have hL_std_card : L_std.card = 12 := by
    rw [Finset.card_image_of_injective _ (mapLine φ).injective, card_rootLineSystem,
      TauCeti.DynkinType.numRoots_D]
  exact ⟨φ, Finset.eq_of_subset_of_card_le hsub_std (by rw [hd4_card, hL_std_card])⟩

private noncomputable def d4StdL0 : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 4))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin 4)))
  {d4l 0 3 true, d4l 0 3 false, d4l 1 2 true, d4l 1 2 false}

private noncomputable def d4StdL1 : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 4))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin 4)))
  dLines 4 \ d4StdL0

private lemma d4StdL0_sub : d4StdL0 ⊆ dLines 4 := fun l hl ↦ by
  classical
  dsimp [d4StdL0] at hl; simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact mem_dLines.mpr ⟨0, 3, by decide, true, (d4l_eq (by decide) true).symm⟩
  · exact mem_dLines.mpr ⟨0, 3, by decide, false, (d4l_eq (by decide) false).symm⟩
  · exact mem_dLines.mpr ⟨1, 2, by decide, true, (d4l_eq (by decide) true).symm⟩
  · exact mem_dLines.mpr ⟨1, 2, by decide, false, (d4l_eq (by decide) false).symm⟩

private lemma d4StdL0_card : d4StdL0.card = 4 := by
  classical
  dsimp [d4StdL0]
  rw [card_insert_of_notMem, card_insert_of_notMem,
    card_pair (hne_d4l (by decide) (by decide) (by decide))]
  · simp only [mem_insert, mem_singleton]; rintro (h | h) <;>
      exact hne_d4l (by decide) (by decide) (by decide) h
  · simp only [mem_insert, mem_singleton]; rintro (h | h | h) <;>
      exact hne_d4l (by decide) (by decide) (by decide) h

private lemma d4StdL1_card : d4StdL1.card = 8 := by
  classical
  have hd4 : (dLines 4).card = 12 := by rw [dLines_card 4]; decide
  dsimp [d4StdL1]
  rw [Finset.card_sdiff_of_subset d4StdL0_sub, hd4, d4StdL0_card]

private lemma d4StdL1_isStarFree (hls : IsLineSystem (dLines 4)) : IsStarFree d4StdL1 := by
  classical
  refine (isStarFree_iff _).mpr ⟨hls.subset (by dsimp [d4StdL1]; exact sdiff_subset),
    fun S hSsub hS ↦ ?_⟩
  let A : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 4))) :=
    {d4l 0 1 true, d4l 0 1 false, d4l 2 3 true, d4l 2 3 false}
  let B : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 4))) :=
    {d4l 0 2 true, d4l 0 2 false, d4l 1 3 true, d4l 1 3 false}
  have hL1_AB : d4StdL1 ⊆ A ∪ B := fun l hl ↦ by
    dsimp [d4StdL1, d4StdL0] at hl
    obtain ⟨hl_d4, hl_n0⟩ := mem_sdiff.mp hl
    obtain ⟨a, b, hab, sg, rfl⟩ := mem_dLines.mp hl_d4
    rw [← d4l_eq hab.ne sg] at hl_n0 ⊢
    rcases fin4_pairs hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases sg <;>
      simp [A, B] at hl_n0 ⊢
  have h_orth {G : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 4)))}
      (hG : G = A ∨ G = B) {x y} (hx : x ∈ G) (hy : y ∈ G) (hne : x ≠ y) :
      lineCosine x y = 0 := by
    rcases hG with rfl | rfl <;> simp only [A, B, mem_insert, mem_singleton] at hx hy <;>
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact d4_orth (by decide) (by decide) (by decide)
  obtain ⟨hc, u₁, u₂, u₃, hw₁, hw₂, hw₃, _, _, _, rfl, _⟩ := (isStar_iff S).mp hS
  have hAB (x) (hx : x ∈ ({mk ℝ u₁ hw₁, mk ℝ u₂ hw₂, mk ℝ u₃ hw₃} : Finset _)) :
      x ∈ A ∨ x ∈ B := mem_union.mp (hL1_AB (hSsub hx))
  have no_same {G} (hG : G = A ∨ G = B) {x y}
      (hxS : x ∈ ({mk ℝ u₁ hw₁, mk ℝ u₂ hw₂, mk ℝ u₃ hw₃} : Finset _))
      (hyS : y ∈ ({mk ℝ u₁ hw₁, mk ℝ u₂ hw₂, mk ℝ u₃ hw₃} : Finset _))
      (hxG : x ∈ G) (hyG : y ∈ G) (hne : x ≠ y) : False := by
    have h0 := h_orth hG hxG hyG hne
    rw [(IsStar.isEquiangularWith hS).lineCosine_eq hxS hyS hne] at h0; norm_num at h0
  have h12 : mk ℝ u₁ hw₁ ≠ mk ℝ u₂ hw₂ := fun h ↦ by
    rw [h, Finset.insert_idem] at hc
    have hle := Finset.card_le_two (a := mk ℝ u₂ hw₂) (b := mk ℝ u₃ hw₃); omega
  have h13 : mk ℝ u₁ hw₁ ≠ mk ℝ u₃ hw₃ := fun h ↦ by
    rw [h] at hc
    have he : ({mk ℝ u₃ hw₃, mk ℝ u₂ hw₂, mk ℝ u₃ hw₃} : Finset _) =
        {mk ℝ u₂ hw₂, mk ℝ u₃ hw₃} := by ext z; simp [or_comm]
    rw [he] at hc; have hle := Finset.card_le_two (a := mk ℝ u₂ hw₂) (b := mk ℝ u₃ hw₃); omega
  have h23 : mk ℝ u₂ hw₂ ≠ mk ℝ u₃ hw₃ := fun h ↦ by
    rw [h] at hc
    have he : ({mk ℝ u₁ hw₁, mk ℝ u₃ hw₃, mk ℝ u₃ hw₃} : Finset _) =
        {mk ℝ u₁ hw₁, mk ℝ u₃ hw₃} := by ext z; simp
    rw [he] at hc; have hle := Finset.card_le_two (a := mk ℝ u₁ hw₁) (b := mk ℝ u₃ hw₃); omega
  have m1 : mk ℝ u₁ hw₁ ∈ ({mk ℝ u₁ hw₁, mk ℝ u₂ hw₂, mk ℝ u₃ hw₃} : Finset _) :=
    mem_insert_self _ _
  have m2 : mk ℝ u₂ hw₂ ∈ ({mk ℝ u₁ hw₁, mk ℝ u₂ hw₂, mk ℝ u₃ hw₃} : Finset _) :=
    mem_insert_of_mem (mem_insert_self _ _)
  have m3 : mk ℝ u₃ hw₃ ∈ ({mk ℝ u₁ hw₁, mk ℝ u₂ hw₂, mk ℝ u₃ hw₃} : Finset _) :=
    mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  rcases hAB _ m1 with h1 | h1 <;> rcases hAB _ m2 with h2 | h2 <;>
    rcases hAB _ m3 with h3 | h3
  · exact no_same (.inl rfl) m1 m2 h1 h2 h12
  · exact no_same (.inl rfl) m1 m2 h1 h2 h12
  · exact no_same (.inl rfl) m1 m3 h1 h3 h13
  · exact no_same (.inr rfl) m2 m3 h2 h3 h23
  · exact no_same (.inl rfl) m2 m3 h2 h3 h23
  · exact no_same (.inr rfl) m1 m3 h1 h3 h13
  · exact no_same (.inr rfl) m1 m2 h1 h2 h12
  · exact no_same (.inr rfl) m1 m2 h1 h2 h12

private lemma d4Std_binaryDecomp_and_no_rep (hsc : IsStarClosed (dLines 4)) :
    IsBinaryDecomp (dLines 4) d4StdL0 d4StdL1 ∧
      ¬ RepresentsGraph d4StdL1 (nonOrthGraph d4StdL1) := by
  classical
  have hls : IsLineSystem (dLines 4) := hsc.isLineSystem
  have hL0_sc : IsStarClosed d4StdL0 := (isStarClosed_iff _).mpr
    ⟨hls.subset d4StdL0_sub, fun l₁ hl1 l₂ hl2 l₃ hne hcos _ ↦ by
      exfalso
      have horth : lineCosine l₁ l₂ = 0 := by
        dsimp [d4StdL0] at hl1 hl2; simp only [mem_insert, mem_singleton] at hl1 hl2
        rcases hl1 with rfl | rfl | rfl | rfl <;> rcases hl2 with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hne | exact d4_orth (by decide) (by decide) (by decide)
      rw [horth] at hcos; norm_num at hcos⟩
  have hL1_sf : IsStarFree d4StdL1 := d4StdL1_isStarFree hls
  have hnot_L0 {a b : Fin 4} (hab : a < b) (sg : Bool)
      (h1 : (a, b, sg) ≠ (0, 3, true)) (h2 : (a, b, sg) ≠ (0, 3, false))
      (h3 : (a, b, sg) ≠ (1, 2, true)) (h4 : (a, b, sg) ≠ (1, 2, false)) :
      d4l a b sg ∉ d4StdL0 := by
    dsimp [d4StdL0]; simp only [mem_insert, mem_singleton]; rintro (h | h | h | h)
    · exact h1 (by_contra fun hne ↦ hne_d4l hab (by decide : (0 : Fin 4) < 3) hne h)
    · exact h2 (by_contra fun hne ↦ hne_d4l hab (by decide : (0 : Fin 4) < 3) hne h)
    · exact h3 (by_contra fun hne ↦ hne_d4l hab (by decide : (1 : Fin 4) < 2) hne h)
    · exact h4 (by_contra fun hne ↦ hne_d4l hab (by decide : (1 : Fin 4) < 2) hne h)
  have hmem_L1 {a b : Fin 4} (hab : a < b) (sg : Bool) (hnot : d4l a b sg ∉ d4StdL0) :
      d4l a b sg ∈ d4StdL1 :=
    mem_sdiff.mpr ⟨mem_dLines.mpr ⟨a, b, hab, sg, (d4l_eq hab.ne sg).symm⟩, hnot⟩
  have hL1_sc : starClosure d4StdL1 = dLines 4 := by
    refine Subset.antisymm (starClosure_minimal (by dsimp [d4StdL1]; exact sdiff_subset) hsc)
      fun l hl ↦ ?_
    by_cases hl0 : l ∈ d4StdL0
    · have in_sc (a₂ b₂ : Fin 4) (h2 : a₂ < b₂) (s₂ : Bool) (a₃ b₃ : Fin 4) (h3 : a₃ < b₃)
          (s₃ : Bool) (hm1 : d4l 0 1 true ∈ d4StdL1) (hm2 : d4l a₂ b₂ s₂ ∈ d4StdL1)
          (hsum : dVec 4 (0, 1, true) + (-dVec 4 (a₂, b₂, s₂)) + (-dVec 4 (a₃, b₃, s₃)) = 0) :
          d4l a₃ b₃ s₃ ∈ starClosure d4StdL1 := by
        have hst := isStar_of_sq2_sum_zero (dVec_sq 4 (by decide) true)
          (by rw [norm_neg]; exact dVec_sq 4 h2.ne s₂)
          (by rw [norm_neg]; exact dVec_sq 4 h3.ne s₃) hsum
        rw [mk_neg_eq (nz_sq2 (dVec_sq 4 h2.ne s₂)), mk_neg_eq (nz_sq2 (dVec_sq 4 h3.ne s₃))] at hst
        have hst' : IsStar {d4l 0 1 true, d4l a₂ b₂ s₂, d4l a₃ b₃ s₃} := by
          rw [d4l_eq (by decide) true, d4l_eq h2.ne s₂, d4l_eq h3.ne s₃]; exact hst
        have hne12 : d4l 0 1 true ≠ d4l a₂ b₂ s₂ := fun heq ↦ by
          have h3c := hst'.card_eq_three
          rw [heq, Finset.insert_idem] at h3c
          have hcle := Finset.card_le_two (a := d4l a₂ b₂ s₂) (b := d4l a₃ b₃ s₃)
          omega
        exact ((isStarClosed_iff _).mp (isStarClosed_starClosure hL1_sf.isLineSystem)).2 _
          (subset_starClosure _ hm1) _ (subset_starClosure _ hm2) _ hne12
          ((IsStar.isEquiangularWith hst').lineCosine_eq (mem_insert_self _ _)
            (mem_insert_of_mem (mem_insert_self _ _)) hne12) hst'
      have h01 : d4l 0 1 true ∈ d4StdL1 :=
        hmem_L1 (by decide) true (hnot_L0 (by decide) true (by decide) (by decide) (by decide)
          (by decide))
      dsimp [d4StdL0] at hl0; simp only [mem_insert, mem_singleton] at hl0
      rcases hl0 with rfl | rfl | rfl | rfl
      · exact in_sc 1 3 (by decide) false 0 3 (by decide) true h01
          (hmem_L1 (by decide) false
            (hnot_L0 (by decide) false (by decide) (by decide) (by decide) (by decide)))
          (by simp only [dVec, ↓reduceIte, Bool.false_eq_true]; abel)
      · exact in_sc 1 3 (by decide) true 0 3 (by decide) false h01
          (hmem_L1 (by decide) true
            (hnot_L0 (by decide) true (by decide) (by decide) (by decide) (by decide)))
          (by simp only [dVec, ↓reduceIte, Bool.false_eq_true]; abel)
      · exact in_sc 0 2 (by decide) false 1 2 (by decide) true h01
          (hmem_L1 (by decide) false
            (hnot_L0 (by decide) false (by decide) (by decide) (by decide) (by decide)))
          (by simp only [dVec, ↓reduceIte, Bool.false_eq_true]; abel)
      · exact in_sc 0 2 (by decide) true 1 2 (by decide) false h01
          (hmem_L1 (by decide) true
            (hnot_L0 (by decide) true (by decide) (by decide) (by decide) (by decide)))
          (by simp only [dVec, ↓reduceIte, Bool.false_eq_true]; abel)
    · exact subset_starClosure _ (mem_sdiff.mpr ⟨hl, hl0⟩)
  have hbin : IsBinaryDecomp (dLines 4) d4StdL0 d4StdL1 :=
    (isBinaryDecomp_iff _ _ _).mpr ⟨by dsimp [d4StdL1]; exact disjoint_sdiff_self_right,
      by dsimp [d4StdL1]; exact Finset.union_sdiff_of_subset d4StdL0_sub,
      hL0_sc, hL1_sf, hL1_sc⟩
  have hnorep : ¬ RepresentsGraph d4StdL1 (nonOrthGraph d4StdL1) := fun hrep ↦ by
    obtain ⟨f, v₀, hv₀, hadj⟩ := (representsGraph_def d4StdL1 (nonOrthGraph d4StdL1)).mp hrep
    let v (l : d4StdL1) := v₀ (f.symm l)
    have hv_nonneg {x y : d4StdL1} (hxy : x ≠ y) : 0 ≤ ⟪v x, v y⟫_ℝ := by
      have hne' : f.symm x ≠ f.symm y := fun h ↦ hxy (f.symm.injective h)
      by_cases ha : (nonOrthGraph d4StdL1).Adj (f.symm x) (f.symm y)
      · rw [(hadj _ _ hne').1 ha]; norm_num
      · rw [(hadj _ _ hne').2 ha]
    let l1 : d4StdL1 := ⟨d4l 0 1 true,
      hmem_L1 (by decide) true (hnot_L0 (by decide) true (by decide) (by decide) (by decide)
        (by decide))⟩
    let l2 : d4StdL1 := ⟨d4l 0 2 true,
      hmem_L1 (by decide) true (hnot_L0 (by decide) true (by decide) (by decide) (by decide)
        (by decide))⟩
    let l3 : d4StdL1 := ⟨d4l 0 1 false,
      hmem_L1 (by decide) false (hnot_L0 (by decide) false (by decide) (by decide) (by decide)
        (by decide))⟩
    let l4 : d4StdL1 := ⟨d4l 1 3 true,
      hmem_L1 (by decide) true (hnot_L0 (by decide) true (by decide) (by decide) (by decide)
        (by decide))⟩
    have scale (x : d4StdL1) {w : EuclideanSpace ℝ (Fin 4)} {hw : w ≠ 0} (hx : x.1 = mk ℝ w hw) :
        ∃ s : ℝ, s ≠ 0 ∧ v x = s • w := by
      obtain ⟨hn, hx0, hmk⟩ := hv₀ (f.symm x)
      have hsub : v x ∈ (mk ℝ w hw).submodule := by
        rw [← hx, ← congrArg Subtype.val (f.apply_symm_apply x), ← hmk]; exact mem_mk_sub hx0
      rw [submodule_mk, Submodule.mem_span_singleton] at hsub; obtain ⟨s, hs⟩ := hsub
      refine ⟨s, fun hs0 ↦ ?_, hs.symm⟩
      rw [hs0, zero_smul] at hs; change ‖v x‖ ^ 2 = 2 at hn; rw [← hs, norm_zero] at hn
      norm_num at hn
    obtain ⟨s1, hs1, e1⟩ := scale l1 (d4l_eq (a := 0) (b := 1) (by decide) true)
    obtain ⟨s2, hs2, e2⟩ := scale l2 (d4l_eq (a := 0) (b := 2) (by decide) true)
    obtain ⟨s3, hs3, e3⟩ := scale l3 (d4l_eq (a := 0) (b := 1) (by decide) false)
    obtain ⟨s4, hs4, e4⟩ := scale l4 (d4l_eq (a := 1) (b := 3) (by decide) true)
    have h12 : 0 ≤ s1 * s2 := by
      have hn := hv_nonneg (x := l1) (y := l2) fun h ↦
        @hne_d4l 0 1 0 2 true true (by decide) (by decide) (by decide) (congrArg Subtype.val h)
      have hin : ⟪dVec 4 (0, 1, true), dVec 4 (0, 2, true)⟫_ℝ = 1 := by
        dsimp [dVec]
        rw [inner_add_left, inner_add_right, inner_add_right, inner_eb_eb, inner_eb_eb,
          inner_eb_eb, inner_eb_eb]
        norm_num
      rw [e1, e2, real_inner_smul_left, real_inner_smul_right, hin] at hn; linarith
    have h23 : 0 ≤ s2 * s3 := by
      have hn := hv_nonneg (x := l2) (y := l3) fun h ↦
        @hne_d4l 0 2 0 1 true false (by decide) (by decide) (by decide) (congrArg Subtype.val h)
      have hin : ⟪dVec 4 (0, 2, true), dVec 4 (0, 1, false)⟫_ℝ = 1 := by
        dsimp [dVec]
        rw [inner_add_left, inner_sub_right, inner_sub_right, inner_eb_eb, inner_eb_eb,
          inner_eb_eb, inner_eb_eb]
        norm_num
      rw [e2, e3, real_inner_smul_left, real_inner_smul_right, hin] at hn; linarith
    have h34 : s3 * s4 ≤ 0 := by
      have hn := hv_nonneg (x := l3) (y := l4) fun h ↦
        @hne_d4l 0 1 1 3 false true (by decide) (by decide) (by decide) (congrArg Subtype.val h)
      have hin : ⟪dVec 4 (0, 1, false), dVec 4 (1, 3, true)⟫_ℝ = -1 := by
        dsimp [dVec]
        rw [inner_sub_left, inner_add_right, inner_add_right, inner_eb_eb, inner_eb_eb,
          inner_eb_eb, inner_eb_eb]
        norm_num
      rw [e3, e4, real_inner_smul_left, real_inner_smul_right, hin] at hn; linarith
    have h41 : 0 ≤ s4 * s1 := by
      have hn := hv_nonneg (x := l4) (y := l1) fun h ↦
        @hne_d4l 1 3 0 1 true true (by decide) (by decide) (by decide) (congrArg Subtype.val h)
      have hin : ⟪dVec 4 (1, 3, true), dVec 4 (0, 1, true)⟫_ℝ = 1 := by
        dsimp [dVec]
        rw [inner_add_left, inner_add_right, inner_add_right, inner_eb_eb, inner_eb_eb,
          inner_eb_eb, inner_eb_eb]
        norm_num
      rw [e4, e1, real_inner_smul_left, real_inner_smul_right, hin] at hn; linarith
    have hpos : 0 < (s1 * s2 * s3 * s4) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hs2) hs3) hs4)
    have hle : (s1 * s2) * (s2 * s3) * (s3 * s4) * (s4 * s1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h12 h23) h34) h41
    linarith [show (s1 * s2 * s3 * s4) ^ 2 = (s1 * s2) * (s2 * s3) * (s3 * s4) * (s4 * s1) by ring]
  exact ⟨hbin, hnorep⟩

/-- Source erratum (Section 2, lines 151–152, 242): on `D₄` (`12` lines), taking
`L₀ = {±e₀ ± e₃, ±e₁ ± e₂}` (`4` mutually orthogonal lines) and `L₁ = L \ L₀` (`8` lines) yields a
valid binary decomposition `L₀ ⊔ L₁ = L`, yet `L₁` fails `RepresentsGraph L₁ (nonOrthGraph L₁)` (via
a negative `4`-cycle) and arises from no `3`-grading. -/
theorem d4_binary_decomp_no_nonneg_counterexample :
    ∃ L₀ L₁ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin (TauCeti.DynkinType.D 4).rank))),
      IsBinaryDecomp (rootLineSystem (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4)
        (TauCeti.DynkinType.valid_D.mpr (by decide))) L₀ L₁ ∧
      L₀.card = 4 ∧ L₁.card = 8 ∧
      ¬ RepresentsGraph L₁ (nonOrthGraph L₁) ∧
      ¬ ∃ Φneg Φzero Φpos,
        IsThreeGrading ((TauCeti.DynkinType.D 4).simplyConnectedRootDatum
          (TauCeti.DynkinType.valid_D.mpr (by decide))) Φneg Φzero Φpos ∧
        Φpos.Nonempty ∧ rootLineImage (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4)
          (TauCeti.DynkinType.valid_D.mpr (by decide)) Φzero = L₀ ∧
        rootLineImage (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4)
          (TauCeti.DynkinType.valid_D.mpr (by decide)) Φpos = L₁ := by
  classical
  let hvD4 : (TauCeti.DynkinType.D 4).Valid := TauCeti.DynkinType.valid_D.mpr (by decide)
  obtain ⟨φ, hL_std_eq⟩ := d4_std_lineSystem_eq
  have hsc : IsStarClosed (dLines 4) :=
    hL_std_eq ▸ isStarClosed_image_mapLine φ (isStarClosed_rootLineSystem (.D 4) _ hvD4)
  obtain ⟨hbin_std, hnorep'⟩ := d4Std_binaryDecomp_and_no_rep hsc
  let L₀ := d4StdL0.image (mapLine φ.symm)
  let L₁ := d4StdL1.image (mapLine φ.symm)
  have hbin : IsBinaryDecomp
      (rootLineSystem (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4) hvD4) L₀ L₁ := by
    have h1 := isBinaryDecomp_image_mapLine φ.symm (hL_std_eq ▸ hbin_std)
    rwa [image_mapLine_symm_cancel φ] at h1
  have hc0 : L₀.card = 4 := by
    rw [Finset.card_image_of_injective _ (mapLine φ.symm).injective, d4StdL0_card]
  have hc1 : L₁.card = 8 := by
    rw [Finset.card_image_of_injective _ (mapLine φ.symm).injective, d4StdL1_card]
  have hnorep : ¬ RepresentsGraph L₁ (nonOrthGraph L₁) := fun hrep ↦
    hnorep' (image_mapLine_symm_cancel φ.symm d4StdL1 ▸ representsGraph_image_mapLine φ hrep)
  have hno3 : ¬ ∃ Φneg Φzero Φpos,
      IsThreeGrading ((TauCeti.DynkinType.D 4).simplyConnectedRootDatum hvD4)
        Φneg Φzero Φpos ∧
      Φpos.Nonempty ∧ rootLineImage (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4) hvD4 Φzero = L₀ ∧
      rootLineImage (.D 4) (TauCeti.DynkinType.isSimplyLaced_D 4) hvD4 Φpos = L₁ := by
    rintro ⟨Φneg, Φzero, Φpos, h3, hne, _, h1⟩
    exact hnorep (h1 ▸ (isBinaryDecomp_of_isThreeGrading (.D 4)
      (TauCeti.DynkinType.isSimplyLaced_D 4) hvD4 h3 hne).2.2.2.2)
  exact ⟨L₀, L₁, hbin, hc0, hc1, hnorep, hno3⟩

end D4Counterexample

end Papers.arxiv_2012_03933
