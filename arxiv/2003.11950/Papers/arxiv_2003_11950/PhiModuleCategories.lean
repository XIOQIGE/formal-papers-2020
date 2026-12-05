module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Papers.arxiv_2003_11950.PhiModules
public import TauCeti.CategoryTheory.Exact.ExtensionClosed

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Categories of Weak `φ`-Modules and `φ`-Modules

Formalization of Section 8, items `(8.4b)`–`(8.4c)` of Jonathan Pottharst, *Harder–Narasimhan
theory* (`arXiv:2003.11950v1`).

## Main declarations

- `Papers.arxiv_2003_11950.PrePhiModule`, `Papers.arxiv_2003_11950.PrePhiModuleHom`:
  the ambient abelian category of `R`-modules equipped with an `R`-linear map `φ^* M →ₗ[R] M`.
- `Papers.arxiv_2003_11950.WeakPhiModule`,
  `Papers.arxiv_2003_11950.exactStructureWeakPhiModule`:
  the exact category of weak `φ`-modules over `R` `(8.4)`.
- `Papers.arxiv_2003_11950.PhiModule`, `Papers.arxiv_2003_11950.exactStructurePhiModule`:
  the exact category of `φ`-modules over `R` `(8.4)`.
- `Papers.arxiv_2003_11950.PhiModuleK`, `Papers.arxiv_2003_11950.instAbelianPhiModuleK`:
  the abelian category of `φ`-modules over `K` `(8.4)`.

## Source correspondence

Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Section 8 `(8.4)`.
-/

universe u v

@[expose] public section

namespace Papers.arxiv_2003_11950

open CategoryTheory CategoryTheory.Limits TauCeti TensorProduct

noncomputable section

/-! ### Section 8.4b: Categories of Weak `φ`-Modules and `φ`-Modules -/

section Categories

/-- Ambient category of `R`-modules equipped with an `R`-linear map `φ^* M →ₗ[R] M`. -/
structure PrePhiModule (R : Type u) [CommRing R] (φ : R →+* R) where
  /-- Underlying `R`-module. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  /-- Structural linear map `φ^* M →ₗ[R] M`. -/
  phiMap : PhiPullback φ carrier →ₗ[R] carrier

@[reducible]
instance {R : Type u} [CommRing R] {φ : R →+* R} (M : PrePhiModule R φ) :
    AddCommGroup M.carrier := M.addCommGroup

@[reducible]
instance {R : Type u} [CommRing R] {φ : R →+* R} (M : PrePhiModule R φ) :
    Module R M.carrier := M.module

instance {R : Type u} [CommRing R] {φ : R →+* R} : CoeSort (PrePhiModule R φ) (Type u) :=
  ⟨PrePhiModule.carrier⟩

/-- Morphism of `PrePhiModule R φ`: an `R`-linear map commuting with the `φ`-structure maps. -/
@[ext]
structure PrePhiModuleHom {R : Type u} [CommRing R] {φ : R →+* R}
    (M N : PrePhiModule R φ) where
  /-- Underlying `R`-linear map. -/
  toLinearMap : M →ₗ[R] N
  /-- Compatibility `f ∘ φ_M = φ_N ∘ φ^* f`. -/
  comm : toLinearMap.comp M.phiMap = N.phiMap.comp (phiPullbackMap φ toLinearMap)

instance {R : Type u} [CommRing R] {φ : R →+* R} : Category (PrePhiModule R φ) where
  Hom M N := PrePhiModuleHom M N
  id M := ⟨LinearMap.id, by simp⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap, by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc,
      phiPullbackMap_comp]⟩

@[simp]
theorem PrePhiModuleHom.comm_apply {R : Type u} [CommRing R] {φ : R →+* R}
    {M N : PrePhiModule R φ} (f : M ⟶ N) (x : PhiBase φ) (m : M) :
    f.toLinearMap (M.phiMap (phiTmul φ x m)) =
      N.phiMap (phiTmul φ x (f.toLinearMap m)) := by
  have h := LinearMap.congr_fun f.comm (phiTmul φ x m)
  simpa [LinearMap.comp_apply, phiPullbackMap_tmul] using h

instance {R : Type u} [CommRing R] {φ : R →+* R} {M N : PrePhiModule R φ} :
    AddCommGroup (M ⟶ N) where
  add f g := ⟨f.toLinearMap + g.toLinearMap, by
    apply phiPullback_hom_ext; intro x m; simp [phiPullbackMap_tmul]⟩
  zero := ⟨0, by apply phiPullback_hom_ext; intro x m; simp [phiPullbackMap_tmul]⟩
  neg f := ⟨-f.toLinearMap, by apply phiPullback_hom_ext; intro x m; simp [phiPullbackMap_tmul]⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap, by
    apply phiPullback_hom_ext; intro x m; simp [phiPullbackMap_tmul]⟩
  nsmul n f := ⟨n • f.toLinearMap, by
    apply phiPullback_hom_ext; intro x m; simp [phiPullbackMap_tmul]⟩
  zsmul n f := ⟨n • f.toLinearMap, by
    apply phiPullback_hom_ext; intro x m; simp [phiPullbackMap_tmul]⟩
  add_assoc _ _ _ := PrePhiModuleHom.ext (add_assoc _ _ _)
  zero_add _ := PrePhiModuleHom.ext (zero_add _)
  add_zero _ := PrePhiModuleHom.ext (add_zero _)
  nsmul_zero _ := PrePhiModuleHom.ext (zero_nsmul _)
  nsmul_succ _ _ := PrePhiModuleHom.ext (succ_nsmul _ _)
  neg_add_cancel _ := PrePhiModuleHom.ext (neg_add_cancel _)
  zsmul_zero' _ := PrePhiModuleHom.ext (zero_zsmul _)
  zsmul_succ' n a := PrePhiModuleHom.ext (SubNegMonoid.zsmul_succ' n a.toLinearMap)
  zsmul_neg' n a := PrePhiModuleHom.ext (SubNegMonoid.zsmul_neg' n a.toLinearMap)
  sub_eq_add_neg _ _ := PrePhiModuleHom.ext (sub_eq_add_neg _ _)
  add_comm _ _ := PrePhiModuleHom.ext (add_comm _ _)

@[simp]
theorem PrePhiModuleHom.comp_toLinearMap {R : Type u} [CommRing R] {φ : R →+* R}
    {M N P : PrePhiModule R φ} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

@[simp]
theorem PrePhiModuleHom.add_toLinearMap {R : Type u} [CommRing R] {φ : R →+* R}
    {M N : PrePhiModule R φ} (f g : M ⟶ N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp]
theorem PrePhiModuleHom.zero_toLinearMap {R : Type u} [CommRing R] {φ : R →+* R}
    (M N : PrePhiModule R φ) :
    (0 : M ⟶ N).toLinearMap = 0 := rfl

instance {R : Type u} [CommRing R] {φ : R →+* R} : Preadditive (PrePhiModule R φ) where
  add_comp _ _ _ _ _ _ := PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ by simp)
  comp_add _ _ _ _ _ _ := PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ by simp)

/-- Zero object in `PrePhiModule R φ`. -/
def prePhiZero (R : Type u) [CommRing R] (φ : R →+* R) : PrePhiModule R φ where
  carrier := PUnit
  phiMap := 0

instance {R : Type u} [CommRing R] {φ : R →+* R} : Subsingleton (prePhiZero R φ) :=
  inferInstanceAs (Subsingleton PUnit)

instance {R : Type u} [CommRing R] {φ : R →+* R} : Module.Finite R (prePhiZero R φ) :=
  inferInstanceAs (Module.Finite R PUnit)

private lemma prePhiZero_isZero (R : Type u) [CommRing R] (φ : R →+* R) :
    IsZero (prePhiZero R φ) :=
  ⟨fun _ ↦ ⟨⟨0, by apply phiPullback_hom_ext; intro x m; simp⟩,
    fun f ↦ PrePhiModuleHom.ext (LinearMap.ext fun (x : prePhiZero R φ) ↦ by
      rw [Subsingleton.elim x (0 : prePhiZero R φ)]; exact map_zero f.toLinearMap)⟩,
   fun _ ↦ ⟨⟨0, by apply phiPullback_hom_ext; intro x m; simp⟩,
    fun _ ↦ PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩⟩

instance {R : Type u} [CommRing R] {φ : R →+* R} : HasZeroObject (PrePhiModule R φ) where
  zero := ⟨prePhiZero R φ, prePhiZero_isZero R φ⟩

/-- Binary biproduct of two objects in `PrePhiModule R φ`. -/
def prePhiBiprod {R : Type u} [CommRing R] {φ : R →+* R} (M N : PrePhiModule R φ) :
    PrePhiModule R φ where
  carrier := M × N
  phiMap := (M.phiMap.prodMap N.phiMap).comp (phiPullbackProdEquiv φ M N).toLinearMap

private lemma phiPullbackProdEquiv_tmul {R : Type u} [CommRing R] (φ : R →+* R)
    (M N : PrePhiModule R φ) (x : PhiBase φ) (m : M) (n : N) :
    phiPullbackProdEquiv φ M N (phiTmul φ x (m, n)) = (phiTmul φ x m, phiTmul φ x n) := by
  ext
  · exact congrArg PhiPullback.toTensor (phiPullbackMap_tmul φ (LinearMap.fst R M N) x (m, n))
  · exact congrArg PhiPullback.toTensor (phiPullbackMap_tmul φ (LinearMap.snd R M N) x (m, n))

instance {R : Type u} [CommRing R] {φ : R →+* R} : HasBinaryBiproducts (PrePhiModule R φ) where
  has_binary_biproduct M N :=
    ⟨⟨{ pt := prePhiBiprod M N
        fst := ⟨LinearMap.fst R M N, by
          apply phiPullback_hom_ext; intro x ⟨m, n⟩
          change M.phiMap (phiPullbackMap φ (LinearMap.fst R M N) (phiTmul φ x (m, n))) =
            (M.phiMap.prodMap N.phiMap (phiPullbackProdEquiv φ M N (phiTmul φ x (m, n)))).1
          rw [phiPullbackMap_tmul, phiPullbackProdEquiv_tmul]; rfl⟩
        snd := ⟨LinearMap.snd R M N, by
          apply phiPullback_hom_ext; intro x ⟨m, n⟩
          change N.phiMap (phiPullbackMap φ (LinearMap.snd R M N) (phiTmul φ x (m, n))) =
            (M.phiMap.prodMap N.phiMap (phiPullbackProdEquiv φ M N (phiTmul φ x (m, n)))).2
          rw [phiPullbackMap_tmul, phiPullbackProdEquiv_tmul]; rfl⟩
        inl := ⟨LinearMap.inl R M N, by
          apply phiPullback_hom_ext; intro x m
          change (M.phiMap (phiTmul φ x m), (0 : N)) = M.phiMap.prodMap N.phiMap
            (phiPullbackProdEquiv φ M N (phiPullbackMap φ (LinearMap.inl R M N) (phiTmul φ x m)))
          rw [phiPullbackMap_tmul, phiPullbackProdEquiv_tmul]; simp [phiTmul_zero]⟩
        inr := ⟨LinearMap.inr R M N, by
          apply phiPullback_hom_ext; intro x n
          change ((0 : M), N.phiMap (phiTmul φ x n)) = M.phiMap.prodMap N.phiMap
            (phiPullbackProdEquiv φ M N (phiPullbackMap φ (LinearMap.inr R M N) (phiTmul φ x n)))
          rw [phiPullbackMap_tmul, phiPullbackProdEquiv_tmul]; simp [phiTmul_zero]⟩
        inl_fst := PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl)
        inl_snd := PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl)
        inr_fst := PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl)
        inr_snd := PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl) },
      { isLimit := BinaryFan.IsLimit.mk _
          (fun {T} f g ↦ ⟨LinearMap.prod f.toLinearMap g.toLinearMap, by
            dsimp [prePhiBiprod]; apply phiPullback_hom_ext; intro x y
            exact Prod.ext (PrePhiModuleHom.comm_apply f x y) (PrePhiModuleHom.comm_apply g x y)⟩)
          (fun _ _ ↦ PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl))
          (fun _ _ ↦ PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl))
          (fun {T} f g m h₁ h₂ ↦ PrePhiModuleHom.ext (LinearMap.ext fun x ↦ Prod.ext
            (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h₁) x)
            (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h₂) x)))
        isColimit := BinaryCofan.IsColimit.mk _
          (fun {T} f g ↦ ⟨f.toLinearMap.coprod g.toLinearMap, by
            apply phiPullback_hom_ext; intro x ⟨m, n⟩
            change f.toLinearMap (M.phiMap (phiTmul φ x m)) +
              g.toLinearMap (N.phiMap (phiTmul φ x n)) =
              T.phiMap (phiPullbackMap φ (f.toLinearMap.coprod g.toLinearMap) (phiTmul φ x (m, n)))
            rw [phiPullbackMap_tmul]
            change f.toLinearMap (M.phiMap (phiTmul φ x m)) +
              g.toLinearMap (N.phiMap (phiTmul φ x n)) =
              T.phiMap (phiTmul φ x (f.toLinearMap m + g.toLinearMap n))
            rw [PrePhiModuleHom.comm_apply, PrePhiModuleHom.comm_apply, phiTmul_add, map_add]⟩)
          (fun {T} f g ↦ PrePhiModuleHom.ext (LinearMap.ext fun m ↦ by
            change f.toLinearMap m + g.toLinearMap 0 = f.toLinearMap m; simp))
          (fun {T} f g ↦ PrePhiModuleHom.ext (LinearMap.ext fun n ↦ by
            change f.toLinearMap 0 + g.toLinearMap n = g.toLinearMap n; simp))
          (fun {T} f g m h₁ h₂ ↦ PrePhiModuleHom.ext (LinearMap.ext fun (p : M × N) ↦ by
            have hx := LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h₁) p.1
            have hy := LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h₂) p.2
            change m.toLinearMap ((p.1, p.2) : (prePhiBiprod M N).carrier) =
              f.toLinearMap p.1 + g.toLinearMap p.2
            have hp : ((p.1, p.2) : (prePhiBiprod M N).carrier) =
                ((p.1, (0 : N)) : (prePhiBiprod M N).carrier) +
                (((0 : M), p.2) : (prePhiBiprod M N).carrier) :=
              Prod.ext (add_zero _).symm (zero_add _).symm
            exact (congrArg m.toLinearMap hp).trans
              ((map_add m.toLinearMap _ _).trans (congrArg₂ (· + ·) hx hy)))) }⟩⟩

/-- A morphism in `PrePhiModule R φ` is an isomorphism iff its `R`-linear map is bijective. -/
theorem prePhiModule_isIso_iff_bijective {R : Type u} [CommRing R] {φ : R →+* R}
    {M N : PrePhiModule R φ} (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective f.toLinearMap := by
  refine ⟨fun hf ↦ ?_, fun hbij ↦ ?_⟩
  · have h1 := congrArg PrePhiModuleHom.toLinearMap (IsIso.hom_inv_id f)
    have h2 := congrArg PrePhiModuleHom.toLinearMap (IsIso.inv_hom_id f)
    exact ⟨fun x y hxy ↦
      (LinearMap.congr_fun h1 x).symm.trans ((congrArg _ hxy).trans (LinearMap.congr_fun h1 y)),
      fun y ↦ ⟨(inv f).toLinearMap y, LinearMap.congr_fun h2 y⟩⟩
  · let e : M ≃ₗ[R] N := LinearEquiv.ofBijective f.toLinearMap hbij
    have hcomm : e.symm.toLinearMap.comp N.phiMap =
        M.phiMap.comp (phiPullbackMap φ e.symm.toLinearMap) := by
      apply phiPullback_hom_ext; intro x n; apply e.injective
      change e (e.symm (N.phiMap (phiTmul φ x n))) =
        e (M.phiMap (phiPullbackMap φ e.symm.toLinearMap (phiTmul φ x n)))
      rw [e.apply_symm_apply, phiPullbackMap_tmul]
      have hf := PrePhiModuleHom.comm_apply f x (e.symm n)
      have he1 : f.toLinearMap = e.toLinearMap := rfl
      rw [he1] at hf; simp only [LinearEquiv.coe_coe, e.apply_symm_apply] at hf
      exact hf.symm
    exact ⟨⟨⟨e.symm.toLinearMap, hcomm⟩,
      PrePhiModuleHom.ext (LinearMap.ext fun x ↦ e.symm_apply_apply x),
      PrePhiModuleHom.ext (LinearMap.ext fun y ↦ e.apply_symm_apply y)⟩⟩

/-- Structural `φ`-map on the kernel submodule `LinearMap.ker f.toLinearMap`. -/
def prePhiKernelPhiMap {R : Type u} [CommRing R] {φ : R →+* R}
    {M N : PrePhiModule R φ} (f : M ⟶ N) :
    PhiPullback φ (LinearMap.ker f.toLinearMap) →ₗ[R] LinearMap.ker f.toLinearMap :=
  (M.phiMap.comp (phiPullbackMap φ (LinearMap.ker f.toLinearMap).subtype)).codRestrict
    (LinearMap.ker f.toLinearMap) (fun ⟨t⟩ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
        change f.toLinearMap (M.phiMap (phiPullbackMap φ (LinearMap.ker f.toLinearMap).subtype
          (phiTmul φ x y))) = 0
        rw [phiPullbackMap_tmul, Submodule.coe_subtype, PrePhiModuleHom.comm_apply,
          LinearMap.mem_ker.mp y.2, phiTmul_zero, map_zero]
      | add a b iha ihb =>
        have h1 : (⟨a + b⟩ : PhiPullback φ _) = ⟨a⟩ + ⟨b⟩ := rfl
        change f.toLinearMap (M.phiMap ((phiPullbackMap φ (LinearMap.ker f.toLinearMap).subtype)
          (⟨a + b⟩ : PhiPullback φ _))) = 0
        rw [h1, map_add, map_add, map_add, iha, ihb, add_zero])

/-- Kernel object of a morphism in `PrePhiModule R φ`. -/
@[reducible]
def prePhiKernel {R : Type u} [CommRing R] {φ : R →+* R} {M N : PrePhiModule R φ}
    (f : M ⟶ N) : PrePhiModule R φ where
  carrier := LinearMap.ker f.toLinearMap
  phiMap := prePhiKernelPhiMap f

/-- Canonical kernel inclusion `prePhiKernel f ⟶ M`. -/
def prePhiKernelι {R : Type u} [CommRing R] {φ : R →+* R} {M N : PrePhiModule R φ}
    (f : M ⟶ N) : prePhiKernel f ⟶ M :=
  ⟨(LinearMap.ker f.toLinearMap).subtype, by apply phiPullback_hom_ext; intro _ _; rfl⟩

/-- Structural `φ`-map on the image submodule `LinearMap.range f.toLinearMap`. -/
def prePhiImagePhiMap {R : Type u} [CommRing R] {φ : R →+* R}
    {M N : PrePhiModule R φ} (f : M ⟶ N) :
    PhiPullback φ (LinearMap.range f.toLinearMap) →ₗ[R] LinearMap.range f.toLinearMap :=
  (N.phiMap.comp (phiPullbackMap φ (LinearMap.range f.toLinearMap).subtype)).codRestrict
    (LinearMap.range f.toLinearMap) (fun ⟨t⟩ ↦ by
      rw [LinearMap.comp_apply]
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
        obtain ⟨m, hm⟩ := y.2
        refine ⟨M.phiMap (phiTmul φ x m), ?_⟩
        change f.toLinearMap (M.phiMap (phiTmul φ x m)) =
          N.phiMap (phiPullbackMap φ (LinearMap.range f.toLinearMap).subtype (phiTmul φ x y))
        rw [phiPullbackMap_tmul, Submodule.coe_subtype, ← hm, PrePhiModuleHom.comm_apply]
      | add a b iha ihb =>
        have h1 : (⟨a + b⟩ : PhiPullback φ _) = ⟨a⟩ + ⟨b⟩ := rfl
        change N.phiMap ((phiPullbackMap φ (LinearMap.range f.toLinearMap).subtype)
          (⟨a + b⟩ : PhiPullback φ _)) ∈ LinearMap.range f.toLinearMap
        rw [h1, map_add, map_add]; exact Submodule.add_mem _ iha ihb)

/-- Image object of a morphism in `PrePhiModule R φ`. -/
@[reducible]
def prePhiImage {R : Type u} [CommRing R] {φ : R →+* R} {M N : PrePhiModule R φ}
    (f : M ⟶ N) : PrePhiModule R φ where
  carrier := LinearMap.range f.toLinearMap
  phiMap := prePhiImagePhiMap f

/-- Canonical image projection `M ⟶ prePhiImage f`. -/
def prePhiImageπ {R : Type u} [CommRing R] {φ : R →+* R} {M N : PrePhiModule R φ}
    (f : M ⟶ N) : M ⟶ prePhiImage f :=
  ⟨f.toLinearMap.rangeRestrict, by
    apply phiPullback_hom_ext; intro x m; exact Subtype.ext (PrePhiModuleHom.comm_apply f x m)⟩

/-- Canonical image inclusion `prePhiImage f ⟶ N`. -/
def prePhiImageι {R : Type u} [CommRing R] {φ : R →+* R} {M N : PrePhiModule R φ}
    (f : M ⟶ N) : prePhiImage f ⟶ N :=
  ⟨(LinearMap.range f.toLinearMap).subtype, by apply phiPullback_hom_ext; intro _ _; rfl⟩

/-- Structural `φ`-map on the cokernel quotient `N ⧸ LinearMap.range f.toLinearMap`. -/
def prePhiCokernelPhiMap {R : Type u} [CommRing R] {φ : R →+* R}
    {M N : PrePhiModule R φ} (f : M ⟶ N) :
    PhiPullback φ (N ⧸ LinearMap.range f.toLinearMap) →ₗ[R]
      (N ⧸ LinearMap.range f.toLinearMap) :=
  phiSemilinearLift φ
    ((LinearMap.range f.toLinearMap).liftQ
      { toFun := fun n ↦ (LinearMap.range f.toLinearMap).mkQ (N.phiMap (phiTmul φ 1 n))
        map_add' := fun n₁ n₂ ↦ by rw [phiTmul_add, map_add, map_add]
        map_smul' := fun r n ↦ by
          rw [phiPullback_tmul_smul, map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
          rfl }
      (by
        rintro _ ⟨m, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f.toLinearMap)).mpr
          ⟨M.phiMap (phiTmul φ 1 m), PrePhiModuleHom.comm_apply f 1 m⟩))

/-- Cokernel object of a morphism in `PrePhiModule R φ`. -/
@[reducible]
def prePhiCokernel {R : Type u} [CommRing R] {φ : R →+* R} {M N : PrePhiModule R φ}
    (f : M ⟶ N) : PrePhiModule R φ where
  carrier := N ⧸ LinearMap.range f.toLinearMap
  phiMap := prePhiCokernelPhiMap f

/-- Canonical cokernel quotient map `N ⟶ prePhiCokernel f`. -/
def prePhiCokernelπ {R : Type u} [CommRing R] {φ : R →+* R} {M N : PrePhiModule R φ}
    (f : M ⟶ N) : N ⟶ prePhiCokernel f :=
  ⟨(LinearMap.range f.toLinearMap).mkQ, by
    apply phiPullback_hom_ext; intro x n
    change (LinearMap.range f.toLinearMap).mkQ (N.phiMap (phiTmul φ x n)) =
      (PhiBase.ringEquiv φ).symm x •
        (LinearMap.range f.toLinearMap).mkQ (N.phiMap (phiTmul φ 1 n))
    have hx : phiTmul φ x n = (PhiBase.ringEquiv φ).symm x • phiTmul φ 1 n :=
      PhiPullback.ext (by simp [toTensor_phiTmul])
    rw [hx, map_smul, map_smul]⟩

/-- Universal limit witness for `prePhiKernelι f` in `PrePhiModule R φ`. -/
def prePhiKernelIsLimit {R : Type u} [CommRing R] {φ : R →+* R}
    {M N : PrePhiModule R φ} (f : M ⟶ N) :
    IsLimit (KernelFork.ofι (f := f) (prePhiKernelι f)
      (PrePhiModuleHom.ext (LinearMap.ext fun ⟨m, hm⟩ ↦ by simpa [prePhiKernelι] using hm))) :=
  KernelFork.IsLimit.ofι (prePhiKernelι f)
    (PrePhiModuleHom.ext (LinearMap.ext fun ⟨m, hm⟩ ↦ by simpa [prePhiKernelι] using hm))
    (fun {W} s h ↦
      ⟨s.toLinearMap.codRestrict (LinearMap.ker f.toLinearMap) (fun x ↦
          LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h) x),
        by apply phiPullback_hom_ext; intro x y
           exact Subtype.ext (PrePhiModuleHom.comm_apply s x y)⟩)
    (fun _ _ ↦ PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl))
    (fun _ _ _ hm ↦ PrePhiModuleHom.ext (LinearMap.ext fun x ↦
      Subtype.ext (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hm) x)))

/-- Universal colimit witness for `prePhiCokernelπ f` in `PrePhiModule R φ`. -/
def prePhiCokernelIsColimit {R : Type u} [CommRing R] {φ : R →+* R}
    {M N : PrePhiModule R φ} (f : M ⟶ N) :
    IsColimit (CokernelCofork.ofπ (f := f) (prePhiCokernelπ f)
      (PrePhiModuleHom.ext (LinearMap.ext fun m ↦
        (Submodule.Quotient.mk_eq_zero (LinearMap.range f.toLinearMap)).mpr ⟨m, rfl⟩))) :=
  CokernelCofork.IsColimit.ofπ (prePhiCokernelπ f)
    (PrePhiModuleHom.ext (LinearMap.ext fun m ↦
      (Submodule.Quotient.mk_eq_zero (LinearMap.range f.toLinearMap)).mpr ⟨m, rfl⟩))
    (fun {Z} s h ↦
      let g : (N ⧸ LinearMap.range f.toLinearMap) →ₗ[R] Z :=
        (LinearMap.range f.toLinearMap).liftQ s.toLinearMap (by
          rintro _ ⟨m, rfl⟩
          exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h) m)
      ⟨g, by
        apply phiPullback_hom_ext; intro x q
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hq : (prePhiCokernel f).phiMap
            (phiTmul φ x ((LinearMap.range f.toLinearMap).mkQ n)) =
            (LinearMap.range f.toLinearMap).mkQ (N.phiMap (phiTmul φ x n)) :=
          (LinearMap.congr_fun (prePhiCokernelπ f).comm (phiTmul φ x n)).symm
        change g ((prePhiCokernel f).phiMap
          (phiTmul φ x ((LinearMap.range f.toLinearMap).mkQ n))) =
          Z.phiMap (phiPullbackMap φ g (phiTmul φ x ((LinearMap.range f.toLinearMap).mkQ n)))
        rw [hq, phiPullbackMap_tmul]; exact PrePhiModuleHom.comm_apply s x n⟩)
    (fun _ _ ↦ PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl))
    (fun _ _ _ hm ↦ PrePhiModuleHom.ext (LinearMap.ext fun q ↦ by
      obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hm) n))

/-- Auxiliary abelian category structure on `PrePhiModule R φ`. -/
@[instance_reducible]
noncomputable def prePhiAbelianAux (R : Type u) [CommRing R] (φ : R →+* R) :
    Abelian (PrePhiModule R φ) :=
  @Abelian.mk' (PrePhiModule R φ) _ _
    (@hasFiniteProducts_of_has_binary_and_terminal (PrePhiModule R φ) _
      hasBinaryProducts_of_hasBinaryBiproducts inferInstance)
    (fun M N f ↦ ⟨{
      kernelFork := KernelFork.ofι (f := f) (prePhiKernelι f)
        (PrePhiModuleHom.ext (LinearMap.ext fun ⟨m, hm⟩ ↦ by simpa [prePhiKernelι] using hm))
      isLimitKernelFork := prePhiKernelIsLimit f
      cokernelCofork := CokernelCofork.ofπ (f := f) (prePhiCokernelπ f)
        (PrePhiModuleHom.ext (LinearMap.ext fun m ↦
          (Submodule.Quotient.mk_eq_zero (LinearMap.range f.toLinearMap)).mpr ⟨m, rfl⟩))
      isColimitCokernelCofork := prePhiCokernelIsColimit f
      image := prePhiImage f
      imageπ := prePhiImageπ f
      ι_imageπ := PrePhiModuleHom.ext (LinearMap.ext fun ⟨m, hm⟩ ↦ Subtype.ext hm)
      imageIsCokernel := CokernelCofork.IsColimit.ofπ (f := prePhiKernelι f) (prePhiImageπ f)
        (PrePhiModuleHom.ext (LinearMap.ext fun ⟨m, hm⟩ ↦ Subtype.ext hm))
        (fun {Z} s h ↦
          let e := LinearMap.quotKerEquivRange f.toLinearMap
          let g : (M ⧸ LinearMap.ker f.toLinearMap) →ₗ[R] Z :=
            (LinearMap.ker f.toLinearMap).liftQ s.toLinearMap (fun k hk ↦
              LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h) ⟨k, hk⟩)
          have hsymm : ∀ m : M, e.symm (f.toLinearMap.rangeRestrict m) =
              Submodule.Quotient.mk m := fun m ↦
            e.injective (by rw [e.apply_symm_apply]; rfl)
          ⟨g.comp e.symm.toLinearMap, by
            apply phiPullback_hom_ext; intro x ⟨_, m, rfl⟩
            change g (e.symm ((prePhiImage f).phiMap
              (phiTmul φ x (f.toLinearMap.rangeRestrict m)))) =
              Z.phiMap (phiPullbackMap φ (g.comp e.symm.toLinearMap)
                (phiTmul φ x (f.toLinearMap.rangeRestrict m)))
            have h1 : (prePhiImage f).phiMap (phiTmul φ x (f.toLinearMap.rangeRestrict m)) =
                f.toLinearMap.rangeRestrict (M.phiMap (phiTmul φ x m)) :=
              (LinearMap.congr_fun (prePhiImageπ f).comm (phiTmul φ x m)).symm
            rw [h1, hsymm, phiPullbackMap_tmul]
            simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm]
            exact PrePhiModuleHom.comm_apply s x m⟩)
        (fun _ _ ↦ PrePhiModuleHom.ext (LinearMap.ext fun m ↦ by
          have hsymm : (LinearMap.quotKerEquivRange f.toLinearMap).symm
              (f.toLinearMap.rangeRestrict m) = Submodule.Quotient.mk m :=
            (LinearMap.quotKerEquivRange f.toLinearMap).injective
              (by rw [LinearEquiv.apply_symm_apply]; rfl)
          simp [prePhiImageπ, LinearMap.comp_apply, hsymm]; rfl))
        (fun {Z} s h u hu ↦ PrePhiModuleHom.ext (LinearMap.ext fun (p : prePhiImage f) ↦ by
          rcases p with ⟨_, m, rfl⟩
          have hsymm : (LinearMap.quotKerEquivRange f.toLinearMap).symm
              (f.toLinearMap.rangeRestrict m) = Submodule.Quotient.mk m :=
            (LinearMap.quotKerEquivRange f.toLinearMap).injective
              (by rw [LinearEquiv.apply_symm_apply]; rfl)
          have hmx : u.toLinearMap (f.toLinearMap.rangeRestrict m) = s.toLinearMap m :=
            LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hu) m
          exact hmx.trans (by
            change s.toLinearMap m =
              ((LinearMap.ker f.toLinearMap).liftQ s.toLinearMap (fun k hk ↦
                LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h) ⟨k, hk⟩))
                ((LinearMap.quotKerEquivRange f.toLinearMap).symm (f.toLinearMap.rangeRestrict m))
            rw [hsymm]; rfl)))
      imageι := prePhiImageι f
      imageι_π := PrePhiModuleHom.ext (LinearMap.ext fun ⟨_, m, rfl⟩ ↦
        (Submodule.Quotient.mk_eq_zero (LinearMap.range f.toLinearMap)).mpr ⟨m, rfl⟩)
      imageIsKernel := KernelFork.IsLimit.ofι (f := prePhiCokernelπ f) (prePhiImageι f)
        (PrePhiModuleHom.ext (LinearMap.ext fun ⟨_, m, rfl⟩ ↦
          (Submodule.Quotient.mk_eq_zero (LinearMap.range f.toLinearMap)).mpr ⟨m, rfl⟩))
        (fun {W} s h ↦
          ⟨s.toLinearMap.codRestrict (LinearMap.range f.toLinearMap) (fun x ↦
              (Submodule.Quotient.mk_eq_zero (LinearMap.range f.toLinearMap)).mp
                (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h) x)),
            by apply phiPullback_hom_ext; intro x y
               exact Subtype.ext (PrePhiModuleHom.comm_apply s x y)⟩)
        (fun _ _ ↦ PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl))
        (fun _ _ _ hm ↦ PrePhiModuleHom.ext (LinearMap.ext fun x ↦
          Subtype.ext (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hm) x)))
      fac := PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl) }⟩)

noncomputable instance instAbelianPrePhiModule {R : Type u} [CommRing R] {φ : R →+* R} :
    Abelian (PrePhiModule R φ) where
  toPreadditive := inferInstance
  has_finite_products := (prePhiAbelianAux R φ).has_finite_products
  has_kernels := (prePhiAbelianAux R φ).has_kernels
  has_cokernels := (prePhiAbelianAux R φ).has_cokernels
  normalMonoOfMono := (prePhiAbelianAux R φ).normalMonoOfMono
  normalEpiOfEpi := (prePhiAbelianAux R φ).normalEpiOfEpi

/-- Object property distinguishing weak `φ`-modules inside `PrePhiModule R φ`. -/
def isWeakPhiModuleProp {R : Type u} [CommRing R]
    (K : Type v) [Field K] [Algebra R K] (φ : R →+* R) :
    ObjectProperty (PrePhiModule R φ) :=
  fun M ↦ Module.Finite R M ∧ Module.Free R M ∧ IsIsogeny K M.phiMap

/-- A *weak `φ`-module* over `R`: a finite free `R`-module `M` equipped with an isogeny
`φ^* M →ₗ[R] M`. -/
abbrev WeakPhiModule (R : Type u) [CommRing R]
    (K : Type v) [Field K] [Algebra R K] (φ : R →+* R) : Type _ :=
  (isWeakPhiModuleProp K φ).FullSubcategory

/-- Object property distinguishing `φ`-modules inside `WeakPhiModule R K φ`. -/
def isPhiModuleProp {R : Type u} [CommRing R]
    (K : Type v) [Field K] [Algebra R K] (φ : R →+* R) :
    ObjectProperty (WeakPhiModule R K φ) :=
  fun M ↦ Function.Bijective M.obj.phiMap

/-- A *`φ`-module* over `R`: a weak `φ`-module `(M, φ_M)` for which `φ_M` is an isomorphism. -/
abbrev PhiModule (R : Type u) [CommRing R]
    (K : Type v) [Field K] [Algebra R K] (φ : R →+* R) : Type _ :=
  (isPhiModuleProp K φ).FullSubcategory

/-- Object property distinguishing `φ`-modules over `K` inside `PrePhiModule K φ_K`. -/
def isPhiModuleKProp (K : Type v) [Field K] (φ_K : K →+* K) :
    ObjectProperty (PrePhiModule K φ_K) :=
  fun M ↦ FiniteDimensional K M ∧ Function.Bijective M.phiMap

/-- A *`φ`-module over `K`*: a finite-dimensional `K`-vector space `M'` equipped with an
isomorphism `φ_K^* M' →ₗ[K] M'`. -/
abbrev PhiModuleK (K : Type v) [Field K] (φ_K : K →+* K) : Type _ :=
  (isPhiModuleKProp K φ_K).FullSubcategory

end Categories

/-! ### Section 8.4c: Exact Structures and Abelian Category -/

section ExactStructures

/-- Underlying `R`-linear equivalence of an isomorphism in `PrePhiModule R φ`. -/
def prePhiIsoToLinearEquiv {R : Type u} [CommRing R] {φ : R →+* R}
    {M N : PrePhiModule R φ} (e : M ≅ N) : M ≃ₗ[R] N :=
  LinearEquiv.ofBijective e.hom.toLinearMap
    ((prePhiModule_isIso_iff_bijective e.hom).mp inferInstance)

private lemma prePhiIso_phiMap_eq {R : Type u} [CommRing R] {φ : R →+* R}
    {M N : PrePhiModule R φ} (e : M ≅ N) :
    N.phiMap = (prePhiIsoToLinearEquiv e).toLinearMap.comp
      (M.phiMap.comp (phiPullbackMap φ (prePhiIsoToLinearEquiv e).symm.toLinearMap)) := by
  let eR := prePhiIsoToLinearEquiv e
  apply phiPullback_hom_ext; intro x n
  have hcomm := PrePhiModuleHom.comm_apply e.hom x (eR.symm n)
  have he1 : e.hom.toLinearMap = eR.toLinearMap := rfl
  rw [he1] at hcomm; simp only [LinearEquiv.coe_coe, eR.apply_symm_apply] at hcomm
  simp only [LinearMap.comp_apply, phiPullbackMap_tmul, LinearEquiv.coe_coe]
  exact hcomm.symm

/-- Pullback along `φ` preserves bijectivity of `R`-linear equivalences. -/
theorem phiPullbackMap_linearEquiv_bijective {R : Type u} [CommRing R] (φ : R →+* R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    Function.Bijective (phiPullbackMap φ e.toLinearMap) := by
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨phiPullbackMap φ e.symm.toLinearMap y, ?_⟩⟩
  · have h1 := congrArg (phiPullbackMap φ e.symm.toLinearMap) hab
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← phiPullbackMap_comp,
      show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
        LinearMap.ext fun z ↦ e.symm_apply_apply z, phiPullbackMap_id] at h1
    exact h1
  · rw [← LinearMap.comp_apply, ← phiPullbackMap_comp,
      show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
        LinearMap.ext fun z ↦ e.apply_symm_apply z, phiPullbackMap_id]
    rfl

private lemma subsingleton_phiPullback_punit {R : Type u} [CommRing R] (φ : R →+* R) :
    Subsingleton (PhiPullback φ (prePhiZero R φ)) :=
  ⟨fun a b ↦ by
    have h0 : ∀ z : PhiPullback φ (prePhiZero R φ), z = 0 := fun ⟨z⟩ ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x m => rw [Subsingleton.elim m (0 : (prePhiZero R φ).carrier)]; exact phiTmul_zero φ x
      | add z₁ z₂ ih₁ ih₂ =>
        change PhiPullback.mk z₁ + PhiPullback.mk z₂ = 0; rw [ih₁, ih₂, add_zero]
    rw [h0 a, h0 b]⟩

private lemma isWeakPhiModuleProp_prePhiZero {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) :
    isWeakPhiModuleProp K φ (prePhiZero R φ) := by
  have : Subsingleton (PhiPullback φ (prePhiZero R φ)) := subsingleton_phiPullback_punit φ
  refine ⟨inferInstance, Module.Free.of_subsingleton R _, ?_⟩
  rw [isIsogeny_iff_injective_and_exists_smul_le_range]
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, ⟨1, one_ne_zero, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩

instance isWeakPhiModuleProp_isClosedUnderIsomorphisms {R : Type u} [CommRing R]
    (K : Type v) [Field K] [Algebra R K] (φ : R →+* R) :
    (isWeakPhiModuleProp K φ).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    let eR : M ≃ₗ[R] N := prePhiIsoToLinearEquiv e
    have : Module.Finite R M := hM.1; have : Module.Free R M := hM.2.1
    refine ⟨Module.Finite.equiv eR, Module.Free.of_equiv eR, ?_⟩
    rw [prePhiIso_phiMap_eq e]
    exact IsIsogeny.comp K (IsIsogeny.of_linearEquiv K eR) (IsIsogeny.comp K hM.2.2
      (IsIsogeny.of_linearEquiv K
        (LinearEquiv.ofBijective _ (phiPullbackMap_linearEquiv_bijective φ eR.symm))))

instance isWeakPhiModuleProp_containsZero {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) :
    (isWeakPhiModuleProp K φ).ContainsZero :=
  ⟨⟨prePhiZero R φ, prePhiZero_isZero R φ, isWeakPhiModuleProp_prePhiZero K φ⟩⟩

/-- A short exact sequence in `PrePhiModule R φ` is underlying-module short exact. -/
theorem shortExact_prePhi_linear {R : Type u} [CommRing R] {φ : R →+* R}
    {S : ShortComplex (PrePhiModule R φ)} (hS : S.ShortExact) :
    Function.Injective S.f.toLinearMap ∧
      Function.Exact S.f.toLinearMap S.g.toLinearMap ∧
      Function.Surjective S.g.toLinearMap := by
  refine ⟨?_, ?_, ?_⟩
  · have hmono : Mono S.f := hS.mono_f
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h0 := (cancel_mono S.f).mp (PrePhiModuleHom.ext (LinearMap.ext fun ⟨m, hm⟩ ↦ by
      simpa [prePhiKernelι] using hm) : prePhiKernelι S.f ≫ S.f = 0 ≫ S.f)
    exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h0) ⟨x, hx⟩
  · rw [LinearMap.exact_iff]
    refine le_antisymm ?_ ?_
    · intro x hx
      let fk : KernelFork S.g := KernelFork.ofι (prePhiKernelι S.g)
        (PrePhiModuleHom.ext (LinearMap.ext fun ⟨m, hm⟩ ↦ hm))
      let u := hS.fIsKernel.lift fk
      exact ⟨u.toLinearMap ⟨x, hx⟩, LinearMap.congr_fun
        (congrArg PrePhiModuleHom.toLinearMap (hS.fIsKernel.fac fk WalkingParallelPair.zero))
        ⟨x, hx⟩⟩
    · rintro y ⟨x, hxy⟩
      rw [← hxy, LinearMap.mem_ker]
      exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap S.zero) x
  · have hepi : Epi S.g := hS.epi_g
    intro z; by_contra hz
    have hq0 : (Submodule.Quotient.mk z : S.X₃ ⧸ LinearMap.range S.g.toLinearMap) ≠ 0 :=
      fun h ↦ hz ((Submodule.Quotient.mk_eq_zero (LinearMap.range S.g.toLinearMap)).mp h)
    have h0 := (cancel_epi S.g).mp (PrePhiModuleHom.ext (LinearMap.ext fun y ↦
      (Submodule.Quotient.mk_eq_zero (LinearMap.range S.g.toLinearMap)).mpr ⟨y, rfl⟩) :
        S.g ≫ prePhiCokernelπ S.g = S.g ≫ 0)
    exact hq0 (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h0) z)

/-- A short exact sequence of `R`-modules with free quotient `M₃` splits linearly. -/
theorem split_shortExact_of_free {R M₁ M₂ M₃ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Free R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hf : Function.Injective f) (he : Function.Exact f g) (hg : Function.Surjective g) :
    ∃ (p : M₂ →ₗ[R] M₁) (s : M₃ →ₗ[R] M₂),
      p.comp f = LinearMap.id ∧ g.comp s = LinearMap.id ∧
      g.comp f = 0 ∧ p.comp s = 0 ∧
      f.comp p + s.comp g = LinearMap.id ∧
      Nonempty (M₂ ≃ₗ[R] M₁ × M₃) := by
  have : Module.Projective R M₃ := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hmem : ∀ x : M₂, x - s (g x) ∈ LinearMap.range f := fun x ↦ by
    rw [← LinearMap.exact_iff.mp he, LinearMap.mem_ker, map_sub,
      ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  let p : M₂ →ₗ[R] M₁ :=
    (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
      ((LinearMap.id - s.comp g).codRestrict (LinearMap.range f) hmem)
  have hfp_x : ∀ x : M₂, f (p x) + s (g x) = x := fun x ↦ by
    have h1 : f (p x) = x - s (g x) :=
      congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply ⟨x - s (g x), hmem x⟩)
    rw [h1, sub_add_cancel]
  have hpf : p.comp f = LinearMap.id := LinearMap.ext fun m₁ ↦ hf (by
    have h1 := hfp_x (f m₁)
    rw [he.apply_apply_eq_zero m₁, map_zero, add_zero] at h1; exact h1)
  have hps : p.comp s = 0 := LinearMap.ext fun m₃ ↦ hf (by
    have h1 := hfp_x (s m₃)
    have hgs_m : g (s m₃) = m₃ := LinearMap.congr_fun hs m₃
    rw [hgs_m] at h1
    exact (add_right_cancel (h1.trans (zero_add (s m₃)).symm)).trans (map_zero f).symm)
  have hgf : g.comp f = 0 := LinearMap.ext fun m₁ ↦ he.apply_apply_eq_zero m₁
  have htot : f.comp p + s.comp g = LinearMap.id := LinearMap.ext hfp_x
  refine ⟨p, s, hpf, hs, hgf, hps, htot, ⟨LinearEquiv.ofLinearMap (LinearMap.prod p g) (f.coprod s)
    (LinearMap.ext fun ⟨m₁, m₃⟩ ↦ Prod.ext
      ((map_add p _ _).trans ((congrArg₂ (· + ·) (LinearMap.congr_fun hpf m₁)
        (LinearMap.congr_fun hps m₃)).trans (add_zero m₁)))
      ((map_add g _ _).trans ((congrArg₂ (· + ·) (LinearMap.congr_fun hgf m₁)
        (LinearMap.congr_fun hs m₃)).trans (zero_add m₃)))) htot⟩⟩

private lemma phiPullback_split_helpers {R M₁ M₂ M₃ : Type*} [CommRing R] (φ : R →+* R)
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (p : M₂ →ₗ[R] M₁) (s : M₃ →ₗ[R] M₂)
    (hgs : g.comp s = LinearMap.id) (htot : f.comp p + s.comp g = LinearMap.id) :
    (∀ z : PhiPullback φ M₃, phiPullbackMap φ g (phiPullbackMap φ s z) = z) ∧
      (∀ z : PhiPullback φ M₂,
        phiPullbackMap φ f (phiPullbackMap φ p z) +
          phiPullbackMap φ s (phiPullbackMap φ g z) = z) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [← LinearMap.comp_apply, ← phiPullbackMap_comp, hgs, phiPullbackMap_id, LinearMap.id_apply]
  · obtain ⟨t⟩ := z
    induction t using TensorProduct.inductionOn with
    | tmul x m =>
      change phiPullbackMap φ f (phiPullbackMap φ p (phiTmul φ x m)) +
        phiPullbackMap φ s (phiPullbackMap φ g (phiTmul φ x m)) = phiTmul φ x m
      rw [phiPullbackMap_tmul, phiPullbackMap_tmul, phiPullbackMap_tmul, phiPullbackMap_tmul,
        ← phiTmul_add]
      have hm := LinearMap.congr_fun htot m
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hm
      rw [hm]
    | add a b iha ihb =>
      have h1 : (⟨a + b⟩ : PhiPullback φ M₂) = ⟨a⟩ + ⟨b⟩ := rfl
      rw [h1, map_add, map_add, map_add, map_add, add_add_add_comm, iha, ihb]

private lemma fiveLemma_inj_of_split {R : Type u} [CommRing R] {φ : R →+* R}
    {M₁ M₂ M₃ : PrePhiModule R φ} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (p : M₂ →ₗ[R] M₁) (s : M₃ →ₗ[R] M₂)
    (hpf : p.comp f.toLinearMap = LinearMap.id) (hgs : g.toLinearMap.comp s = LinearMap.id)
    (htot : f.toLinearMap.comp p + s.comp g.toLinearMap = LinearMap.id)
    (h₁ : Function.Injective M₁.phiMap) (h₃ : Function.Injective M₃.phiMap) :
    Function.Injective M₂.phiMap := by
  intro x y hxy
  obtain ⟨hgs', htot'⟩ := phiPullback_split_helpers φ f.toLinearMap g.toLinearMap p s hgs htot
  have hx := (htot' x).symm; have hy := (htot' y).symm
  have hgxy : phiPullbackMap φ g.toLinearMap x = phiPullbackMap φ g.toLinearMap y := h₃ (by
    have c1 := LinearMap.congr_fun g.comm x; have c2 := LinearMap.congr_fun g.comm y
    simp only [LinearMap.comp_apply] at c1 c2; rw [← c1, ← c2, hxy])
  have hpxy : phiPullbackMap φ p x = phiPullbackMap φ p y := h₁ (by
    have hf1 : f.toLinearMap (M₁.phiMap (phiPullbackMap φ p x)) =
        M₂.phiMap (phiPullbackMap φ f.toLinearMap (phiPullbackMap φ p x)) :=
      LinearMap.congr_fun f.comm (phiPullbackMap φ p x)
    have hf2 : f.toLinearMap (M₁.phiMap (phiPullbackMap φ p y)) =
        M₂.phiMap (phiPullbackMap φ f.toLinearMap (phiPullbackMap φ p y)) :=
      LinearMap.congr_fun f.comm (phiPullbackMap φ p y)
    apply Function.HasLeftInverse.injective ⟨p, LinearMap.congr_fun hpf⟩
    rw [hf1, hf2]
    have hsum := hxy
    rw [hx, hy, hgxy, map_add, map_add] at hsum; exact add_right_cancel hsum)
  rw [hx, hy, hpxy, hgxy]

private lemma fiveLemma_bijective_of_split {R : Type u} [CommRing R] {φ : R →+* R}
    {M₁ M₂ M₃ : PrePhiModule R φ} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (p : M₂ →ₗ[R] M₁) (s : M₃ →ₗ[R] M₂)
    (hpf : p.comp f.toLinearMap = LinearMap.id) (hgs : g.toLinearMap.comp s = LinearMap.id)
    (htot : f.toLinearMap.comp p + s.comp g.toLinearMap = LinearMap.id)
    (h₁ : Function.Bijective M₁.phiMap) (h₃ : Function.Bijective M₃.phiMap) :
    Function.Bijective M₂.phiMap := by
  refine ⟨fiveLemma_inj_of_split f g p s hpf hgs htot h₁.1 h₃.1, fun y ↦ ?_⟩
  obtain ⟨hgs', _⟩ := phiPullback_split_helpers φ f.toLinearMap g.toLinearMap p s hgs htot
  obtain ⟨z₃, hz₃⟩ := h₃.2 (g.toLinearMap y)
  have hy₁ : g.toLinearMap (y - M₂.phiMap (phiPullbackMap φ s z₃)) = 0 := by
    have c := LinearMap.congr_fun g.comm (phiPullbackMap φ s z₃)
    simp only [LinearMap.comp_apply] at c; rw [map_sub, c, hgs' z₃, hz₃, sub_self]
  have hy₁_eq : f.toLinearMap (p (y - M₂.phiMap (phiPullbackMap φ s z₃))) =
      y - M₂.phiMap (phiPullbackMap φ s z₃) := by
    have h1 := LinearMap.congr_fun htot (y - M₂.phiMap (phiPullbackMap φ s z₃))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hy₁,
      map_zero, add_zero] at h1; exact h1
  obtain ⟨z₁, hz₁⟩ := h₁.2 (p (y - M₂.phiMap (phiPullbackMap φ s z₃)))
  refine ⟨phiPullbackMap φ f.toLinearMap z₁ + phiPullbackMap φ s z₃, ?_⟩
  have cf := LinearMap.congr_fun f.comm z₁; simp only [LinearMap.comp_apply] at cf
  rw [map_add, ← cf, hz₁, hy₁_eq, sub_add_cancel]

private lemma fiveLemma_isIsogeny_of_split {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] {φ : R →+* R}
    {M₁ M₂ M₃ : PrePhiModule R φ}
    [Module.Finite R M₁] [Module.Free R M₁]
    [Module.Finite R M₂] [Module.Free R M₂]
    [Module.Finite R M₃] [Module.Free R M₃]
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (p : M₂ →ₗ[R] M₁) (s : M₃ →ₗ[R] M₂)
    (hpf : p.comp f.toLinearMap = LinearMap.id) (hgs : g.toLinearMap.comp s = LinearMap.id)
    (htot : f.toLinearMap.comp p + s.comp g.toLinearMap = LinearMap.id)
    (h₁ : IsIsogeny K M₁.phiMap) (h₃ : IsIsogeny K M₃.phiMap) :
    IsIsogeny K M₂.phiMap := by
  rw [isIsogeny_iff_injective_and_exists_smul_le_range] at h₁ h₃ ⊢
  refine ⟨fiveLemma_inj_of_split f g p s hpf hgs htot h₁.1 h₃.1, ?_⟩
  obtain ⟨hgs', _⟩ := phiPullback_split_helpers φ f.toLinearMap g.toLinearMap p s hgs htot
  obtain ⟨c₁, hc₁, hsub₁⟩ := h₁.2; obtain ⟨c₃, hc₃, hsub₃⟩ := h₃.2
  refine ⟨c₁ * c₃, mul_ne_zero hc₁ hc₃, fun y ↦ ?_⟩
  obtain ⟨z₃, hz₃⟩ := hsub₃ (g.toLinearMap y)
  have hy₁ : g.toLinearMap (c₃ • y - M₂.phiMap (phiPullbackMap φ s z₃)) = 0 := by
    have c := LinearMap.congr_fun g.comm (phiPullbackMap φ s z₃)
    simp only [LinearMap.comp_apply] at c; rw [map_sub, map_smul, c, hgs' z₃, hz₃, sub_self]
  have hy₁_eq : f.toLinearMap (p (c₃ • y - M₂.phiMap (phiPullbackMap φ s z₃))) =
      c₃ • y - M₂.phiMap (phiPullbackMap φ s z₃) := by
    have h1 := LinearMap.congr_fun htot (c₃ • y - M₂.phiMap (phiPullbackMap φ s z₃))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hy₁,
      map_zero, add_zero] at h1; exact h1
  obtain ⟨z₁, hz₁⟩ := hsub₁ (p (c₃ • y - M₂.phiMap (phiPullbackMap φ s z₃)))
  refine ⟨phiPullbackMap φ f.toLinearMap z₁ + c₁ • phiPullbackMap φ s z₃, ?_⟩
  have cf := LinearMap.congr_fun f.comm z₁; simp only [LinearMap.comp_apply] at cf
  rw [map_add, ← cf, hz₁, map_smul f.toLinearMap, map_smul M₂.phiMap c₁ _,
    hy₁_eq, ← smul_add, sub_add_cancel, mul_smul]

/-- `isWeakPhiModuleProp K φ` is extension-closed in `Abelian (PrePhiModule R φ)`. -/
theorem isExtensionClosed_isWeakPhiModuleProp {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) :
    (ExactStructure.abelian (PrePhiModule R φ)).IsExtensionClosed (isWeakPhiModuleProp K φ) := by
  rw [TauCeti.ExactStructure.isExtensionClosed_abelian_iff]
  refine ⟨fun {S} hS h₁ h₃ ↦ ?_⟩
  have : Module.Finite R S.X₁ := h₁.1; have : Module.Free R S.X₁ := h₁.2.1
  have : Module.Finite R S.X₃ := h₃.1; have : Module.Free R S.X₃ := h₃.2.1
  obtain ⟨hf, he, hg⟩ := shortExact_prePhi_linear hS
  obtain ⟨p, s, hpf, hgs, _, _, htot, ⟨e⟩⟩ := split_shortExact_of_free hf he hg
  have : Module.Finite R S.X₂ := Module.Finite.equiv e.symm
  have : Module.Free R S.X₂ := Module.Free.of_equiv e.symm
  exact ⟨inferInstance, inferInstance,
    fiveLemma_isIsogeny_of_split K S.f S.g p s hpf hgs htot h₁.2.2 h₃.2.2⟩

instance isWeakPhiModuleProp_isClosedUnderBinaryProducts {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) :
    (isWeakPhiModuleProp K φ).IsClosedUnderBinaryProducts :=
  (isExtensionClosed_isWeakPhiModuleProp K φ).isClosedUnderBinaryProducts

/-- The Quillen exact structure `(8.4)` on `WeakPhiModule R K φ`. -/
noncomputable def exactStructureWeakPhiModule {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) :
    ExactStructure (WeakPhiModule R K φ) :=
  (ExactStructure.abelian (PrePhiModule R φ)).fullSubcategory
    (isWeakPhiModuleProp K φ) (isExtensionClosed_isWeakPhiModuleProp K φ)

instance isPhiModuleProp_isClosedUnderIsomorphisms {R : Type u} [CommRing R]
    (K : Type v) [Field K] [Algebra R K] (φ : R →+* R) :
    (isPhiModuleProp K φ).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    let eR := prePhiIsoToLinearEquiv ((isWeakPhiModuleProp K φ).ι.mapIso e)
    change Function.Bijective ((isWeakPhiModuleProp K φ).ι.obj N).phiMap
    rw [prePhiIso_phiMap_eq ((isWeakPhiModuleProp K φ).ι.mapIso e)]
    exact eR.bijective.comp (hM.comp (phiPullbackMap_linearEquiv_bijective φ eR.symm))

instance isPhiModuleProp_containsZero {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) :
    (isPhiModuleProp K φ).ContainsZero := by
  have : Subsingleton (PhiPullback φ (prePhiZero R φ)) := subsingleton_phiPullback_punit φ
  let z0 : WeakPhiModule R K φ := ⟨prePhiZero R φ, isWeakPhiModuleProp_prePhiZero K φ⟩
  refine ⟨⟨z0, ⟨fun _ ↦ ⟨⟨0, by apply phiPullback_hom_ext; intro x m; simp⟩,
      fun f ↦ (isWeakPhiModuleProp K φ).ι.map_injective (PrePhiModuleHom.ext (LinearMap.ext
        fun (x : prePhiZero R φ) ↦ by
          rw [Subsingleton.elim x (0 : prePhiZero R φ)]; exact map_zero f.hom.toLinearMap))⟩,
    fun _ ↦ ⟨⟨0, by apply phiPullback_hom_ext; intro x m; simp⟩,
      fun _ ↦ (isWeakPhiModuleProp K φ).ι.map_injective (PrePhiModuleHom.ext (LinearMap.ext
        fun _ ↦ @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _))⟩⟩,
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩⟩

/-- `isPhiModuleProp K φ` is extension-closed in `exactStructureWeakPhiModule K φ`. -/
theorem isExtensionClosed_isPhiModuleProp {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) :
    (exactStructureWeakPhiModule K φ).IsExtensionClosed (isPhiModuleProp K φ) where
  prop_X₂ {S} hS h₁ h₃ := by
    have hS' : (S.map (isWeakPhiModuleProp K φ).ι).ShortExact :=
      (TauCeti.ExactStructure.abelian_conflation _).mp
        ((TauCeti.ExactStructure.fullSubcategory_conflation_iff
          (isExtensionClosed_isWeakPhiModuleProp K φ) S).mp hS)
    have : Module.Free R (S.map (isWeakPhiModuleProp K φ).ι).X₃ := S.X₃.property.2.1
    obtain ⟨hf, he, hg⟩ := shortExact_prePhi_linear hS'
    obtain ⟨p, s, hpf, hgs, _, _, htot, _⟩ := split_shortExact_of_free hf he hg
    exact fiveLemma_bijective_of_split
      (S.map (isWeakPhiModuleProp K φ).ι).f (S.map (isWeakPhiModuleProp K φ).ι).g
      p s hpf hgs htot h₁ h₃

instance isPhiModuleProp_isClosedUnderBinaryProducts {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) :
    (isPhiModuleProp K φ).IsClosedUnderBinaryProducts :=
  (isExtensionClosed_isPhiModuleProp K φ).isClosedUnderBinaryProducts

/-- The Quillen exact structure `(8.4)` on `PhiModule R K φ`. -/
noncomputable def exactStructurePhiModule {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) :
    ExactStructure (PhiModule R K φ) :=
  (exactStructureWeakPhiModule K φ).fullSubcategory
    (isPhiModuleProp K φ) (isExtensionClosed_isPhiModuleProp K φ)

instance isPhiModuleKProp_isClosedUnderIsomorphisms (K : Type v) [Field K] (φ_K : K →+* K) :
    (isPhiModuleKProp K φ_K).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    let eK : M ≃ₗ[K] N := prePhiIsoToLinearEquiv e
    have : FiniteDimensional K M := hM.1
    refine ⟨Module.Finite.equiv eK, ?_⟩
    rw [prePhiIso_phiMap_eq e]
    exact eK.bijective.comp (hM.2.comp (phiPullbackMap_linearEquiv_bijective φ_K eK.symm))

instance isPhiModuleKProp_containsZero (K : Type v) [Field K] (φ_K : K →+* K) :
    (isPhiModuleKProp K φ_K).ContainsZero := by
  have : Subsingleton (PhiPullback φ_K (prePhiZero K φ_K)) := subsingleton_phiPullback_punit φ_K
  exact ⟨⟨prePhiZero K φ_K, prePhiZero_isZero K φ_K,
    ⟨inferInstance, ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩⟩⟩

instance isPhiModuleKProp_isClosedUnderKernels (K : Type v) [Field K] (φ_K : K →+* K) :
    (isPhiModuleKProp K φ_K).IsClosedUnderKernels where
  kernels_le P hP := by
    cases hP with
    | @of_isLimit M N f c hc hf =>
      have hkern : isPhiModuleKProp K φ_K (prePhiKernel f) := by
        have : FiniteDimensional K M := hf.1.1
        have hinj : Function.Injective (prePhiKernelPhiMap f) := fun a b hab ↦ by
          have h1 : (prePhiKernelι f).toLinearMap (prePhiKernelPhiMap f a) =
              (prePhiKernelι f).toLinearMap (prePhiKernelPhiMap f b) := congrArg Subtype.val hab
          have c1 := LinearMap.congr_fun (prePhiKernelι f).comm a
          have c2 := LinearMap.congr_fun (prePhiKernelι f).comm b
          simp only [LinearMap.comp_apply] at c1 c2; rw [c1, c2] at h1
          have ha := hf.1.2.1 h1
          have : Module.Free K (LinearMap.ker f.toLinearMap) := Module.Free.of_divisionRing K _
          have : Module.Free K M := Module.Free.of_divisionRing K _
          obtain ⟨r, _, hr, _, _, _, _, _⟩ := split_shortExact_of_free
            (Submodule.subtype_injective (LinearMap.ker f.toLinearMap))
            (LinearMap.exact_subtype_mkQ (LinearMap.ker f.toLinearMap))
            (Submodule.mkQ_surjective (LinearMap.ker f.toLinearMap))
          have h2 := congrArg (phiPullbackMap φ_K r) ha
          change (phiPullbackMap φ_K r).comp
              (phiPullbackMap φ_K (LinearMap.ker f.toLinearMap).subtype) a =
            (phiPullbackMap φ_K r).comp
              (phiPullbackMap φ_K (LinearMap.ker f.toLinearMap).subtype) b at h2
          rw [← phiPullbackMap_comp, hr, phiPullbackMap_id, LinearMap.id_apply,
            LinearMap.id_apply] at h2; exact h2
        exact ⟨inferInstance, ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (finrank_phiPullback φ_K)).mp hinj⟩⟩
      exact (isPhiModuleKProp_isClosedUnderIsomorphisms K φ_K).of_iso
        (Limits.IsLimit.conePointUniqueUpToIso (prePhiKernelIsLimit f) hc) hkern

instance isPhiModuleKProp_isClosedUnderCokernels (K : Type v) [Field K] (φ_K : K →+* K) :
    (isPhiModuleKProp K φ_K).IsClosedUnderCokernels where
  cokernels_le P hP := by
    cases hP with
    | @of_isColimit M N f c hc hf =>
      have hcok : isPhiModuleKProp K φ_K (prePhiCokernel f) := by
        have : FiniteDimensional K N := hf.2.1
        have hsurj : Function.Surjective (prePhiCokernelPhiMap f) := fun q ↦ by
          obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          obtain ⟨z, hz⟩ := hf.2.2.2 n
          refine ⟨phiPullbackMap φ_K (prePhiCokernelπ f).toLinearMap z, ?_⟩
          have c1 := LinearMap.congr_fun (prePhiCokernelπ f).comm z
          simp only [LinearMap.comp_apply] at c1; rw [← c1, hz]; rfl
        exact ⟨inferInstance, ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (finrank_phiPullback φ_K)).mpr hsurj, hsurj⟩⟩
      exact (isPhiModuleKProp_isClosedUnderIsomorphisms K φ_K).of_iso
        (Limits.IsColimit.coconePointUniqueUpToIso (prePhiCokernelIsColimit f) hc) hcok

instance isPhiModuleKProp_isClosedUnderBinaryProducts (K : Type v) [Field K] (φ_K : K →+* K) :
    (isPhiModuleKProp K φ_K).IsClosedUnderBinaryProducts := by
  have hext : (ExactStructure.abelian (PrePhiModule K φ_K)).IsExtensionClosed
      (isPhiModuleKProp K φ_K) := by
    rw [TauCeti.ExactStructure.isExtensionClosed_abelian_iff]
    refine ⟨fun {S} hS h₁ h₃ ↦ ?_⟩
    have : FiniteDimensional K S.X₁ := h₁.1; have : FiniteDimensional K S.X₃ := h₃.1
    have : Module.Free K S.X₃ := Module.Free.of_divisionRing K _
    obtain ⟨hf, he, hg⟩ := shortExact_prePhi_linear hS
    obtain ⟨p, s, hpf, hgs, _, _, htot, ⟨e⟩⟩ := split_shortExact_of_free hf he hg
    exact ⟨Module.Finite.equiv e.symm,
      fiveLemma_bijective_of_split S.f S.g p s hpf hgs htot h₁.2 h₃.2⟩
  exact hext.isClosedUnderBinaryProducts

/-- `PhiModuleK K φ_K` is an abelian category `(8.4)`. -/
@[instance_reducible]
noncomputable instance instAbelianPhiModuleK (K : Type v) [Field K] (φ_K : K →+* K) :
    Abelian (PhiModuleK K φ_K) := by
  have : (isPhiModuleKProp K φ_K).IsClosedUnderFiniteProducts :=
    ObjectProperty.IsClosedUnderFiniteProducts.mk'
  infer_instance

end ExactStructures

end

end Papers.arxiv_2003_11950
