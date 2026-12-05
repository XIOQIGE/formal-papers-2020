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
public import Papers.arxiv_2012_03933.StarDecompositions
public import Papers.arxiv_2012_03933.ThreeGradingClassification
public import Papers.arxiv_2012_03933.ThreeGradings
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

/-!
# Simply-Laced Root Line Systems and Binary Decompositions

Formalizes the correspondence between simply-laced root systems, star-closed line systems, binary
decompositions, and `3`-gradings from Sections 2–3 of Benjamin Nasmith's *An Exceptional
Combinatorial Sequence and Standard Model Particles* (`arXiv:2012.03933`):

* Cholesky Euclidean realization (`rootEuclideanMap`, `rootVec`), projective line helpers
  (`norm_s2`, `mk_neg_eq`), and line system `rootLineSystem`;
* Binary decompositions `IsBinaryDecomp` and `binaryDecomp_iff_exists_isThreeGrading`
  (via `isBinaryDecomp_of_isThreeGrading`, `nonOrthGraph_connected_of_starClosure_eq`,
  `isThreeGrading_of_isBinaryDecomp_of_representsGraph`, and
  `existsUnique_isThreeGrading_of_isBinaryDecomp_of_representsGraph`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace Matrix TauCeti
open Projectivization (mk submodule_mk)
open Finset

theorem nz_sq2 {E : Type*} [NormedAddCommGroup E] {v : E} (h : ‖v‖ ^ 2 = 2) : v ≠ 0 :=
  fun h0 ↦ by simp [h0] at h
theorem norm_s2 {E : Type*} [NormedAddCommGroup E] {v : E} (h : ‖v‖ ^ 2 = 2) :
    ‖v‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg v), h]
theorem unit_of_sq2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (h : ‖v‖ ^ 2 = 2) : ‖(Real.sqrt 2)⁻¹ • v‖ = 1 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), norm_s2 h,
    inv_mul_cancel₀ hs.ne']
theorem mem_mk_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : u ≠ 0) : u ∈ (mk ℝ u hu).submodule := (mk_eq_iff_mem_submodule hu _).mp rfl
theorem mk_congr_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} {hu : u ≠ 0} {hv : v ≠ 0} (h : u = v) : mk ℝ u hu = mk ℝ v hv := by subst h; rfl
theorem mk_neg_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : u ≠ 0) : mk ℝ (-u) (neg_ne_zero.mpr hu) = mk ℝ u hu := by
  rw [mk_eq_iff_mem_submodule, neg_mem_iff]; exact mem_mk_sub hu
theorem mk_smul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : r ≠ 0) {u : E} (hu : u ≠ 0) :
    mk ℝ (r • u) (smul_ne_zero hr hu) = mk ℝ u hu :=
  (mk_eq_iff_mem_submodule _ _).mpr (Submodule.smul_mem _ _ (mem_mk_sub hu))
theorem lineCosine_sq2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ ^ 2 = 2) (hv : ‖v‖ ^ 2 = 2) :
    lineCosine (mk ℝ u (nz_sq2 hu)) (mk ℝ v (nz_sq2 hv)) = |⟪u, v⟫_ℝ| / 2 := by
  rw [lineCosine_mk, norm_s2 hu, norm_s2 hv, Real.mul_self_sqrt (by norm_num)]

theorem eq_or_eq_neg_of_sq2_mk_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ ^ 2 = 2) (hv : ‖v‖ ^ 2 = 2)
    (hmk : mk ℝ u (nz_sq2 hu) = mk ℝ v (nz_sq2 hv)) : u = v ∨ u = -v := by
  have hinv : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases eq_or_eq_neg_of_unit_mem_submodule (unit_of_sq2 hv) (unit_of_sq2 hu)
      (Submodule.smul_mem _ _ (mem_mk_sub _))
      (hmk ▸ Submodule.smul_mem _ _ (mem_mk_sub _)) with h | h
  · left; simpa [hinv] using congrArg (Real.sqrt 2 • ·) h
  · right; simpa [hinv, smul_neg] using congrArg (Real.sqrt 2 • ·) h

theorem isStar_of_sq2_sum_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (ℙ ℝ E)] {v₁ v₂ v₃ : E} (h₁ : ‖v₁‖ ^ 2 = 2) (h₂ : ‖v₂‖ ^ 2 = 2)
    (h₃ : ‖v₃‖ ^ 2 = 2) (hs : v₁ + v₂ + v₃ = 0) :
    IsStar {mk ℝ v₁ (nz_sq2 h₁), mk ℝ v₂ (nz_sq2 h₂), mk ℝ v₃ (nz_sq2 h₃)} := by
  have hinv : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  have mne {a b c : E} (ha : ‖a‖ ^ 2 = 2) (hb : ‖b‖ ^ 2 = 2) (hc : ‖c‖ ^ 2 = 2)
      (heq : a + b = -c) : mk ℝ a (nz_sq2 ha) ≠ mk ℝ b (nz_sq2 hb) := fun hmk ↦ by
    have hn : ‖a + b‖ ^ 2 = 2 := by rw [heq, norm_neg, hc]
    rw [norm_add_sq_real, ha, hb] at hn
    have hlc := (lineCosine_eq_one_iff _ _).mpr hmk
    rw [lineCosine_sq2 ha hb, show ⟪a, b⟫_ℝ = -1 by linarith] at hlc; norm_num at hlc
  refine (isStar_iff _).mpr ⟨card_eq_three.mpr ⟨_, _, _,
    mne h₁ h₂ h₃ (eq_neg_of_add_eq_zero_left hs),
    mne h₁ h₃ h₂ (eq_neg_of_add_eq_zero_left (by rw [← hs]; abel)),
    mne h₂ h₃ h₁ (eq_neg_of_add_eq_zero_right (by rw [← hs]; abel)), rfl⟩,
    _, _, _, smul_ne_zero hinv (nz_sq2 h₁), smul_ne_zero hinv (nz_sq2 h₂),
    smul_ne_zero hinv (nz_sq2 h₃), unit_of_sq2 h₁, unit_of_sq2 h₂, unit_of_sq2 h₃, ?_,
    by rw [← smul_add, ← smul_add, hs, smul_zero]⟩
  simp only [mk_smul_eq hinv (nz_sq2 h₁), mk_smul_eq hinv (nz_sq2 h₂), mk_smul_eq hinv (nz_sq2 h₃)]

/-! ### 1. Cholesky Euclidean Realization of Simply-Laced Root Lattices -/

section EuclideanRealization

theorem cartanMatrix_real_mem_selfAdjoint (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) :
    (t.cartanMatrix.map (Int.cast : ℤ → ℝ)) ∈
      selfAdjoint.submodule ℝ (Matrix (Fin t.rank) (Fin t.rank) ℝ) := by
  change IsSelfAdjoint (t.cartanMatrix.map (Int.cast : ℤ → ℝ))
  rw [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ht.isSymm_cartanMatrix.map _

theorem cartanMatrix_real_posDef (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) :
    (t.cartanMatrix.map (Int.cast : ℤ → ℝ)).PosDef := by
  have hr := (TauCeti.Matrix.posDef_map_ratCast_iff (K := ℝ)
    (A := t.cartanMatrix.map (Int.cast : ℤ → ℚ))).mpr ht.posDef_map_intCast_cartanMatrix
  have hmap : (t.cartanMatrix.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) =
      t.cartanMatrix.map (Int.cast : ℤ → ℝ) := by ext i j; simp
  rwa [hmap] at hr

private noncomputable def cartanPosDefMatrix (t : TauCeti.DynkinType)
    (ht : t.IsSimplyLaced) : TauCeti.PosDefMatrix t.rank :=
  ⟨⟨t.cartanMatrix.map (Int.cast : ℤ → ℝ), cartanMatrix_real_mem_selfAdjoint t ht⟩,
    cartanMatrix_real_posDef t ht⟩

/-- The Cholesky Euclidean embedding of a simply-laced Cartan form into `EuclideanSpace`. -/
noncomputable def rootEuclideanMap (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) :
    (Fin t.rank → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin t.rank) where
  toFun x := WithLp.toLp 2 ((TauCeti.cholesky (cartanPosDefMatrix t ht)).1ᵀ *ᵥ x)
  map_add' x y := by rw [Matrix.mulVec_add, WithLp.toLp_add]
  map_smul' c x := by rw [Matrix.mulVec_smul, WithLp.toLp_smul]; rfl

theorem rootEuclideanMap_def (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) :
    ⇑(rootEuclideanMap t ht) = fun x : Fin t.rank → ℝ ↦ WithLp.toLp 2
      ((TauCeti.cholesky ⟨⟨t.cartanMatrix.map (Int.cast : ℤ → ℝ),
        cartanMatrix_real_mem_selfAdjoint t ht⟩,
        cartanMatrix_real_posDef t ht⟩).1ᵀ *ᵥ x) := by rfl

theorem rootEuclideanMap_apply (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (x : Fin t.rank → ℝ) :
    rootEuclideanMap t ht x = WithLp.toLp 2 ((TauCeti.cholesky ⟨⟨t.cartanMatrix.map
      (Int.cast : ℤ → ℝ), cartanMatrix_real_mem_selfAdjoint t ht⟩,
      cartanMatrix_real_posDef t ht⟩).1ᵀ *ᵥ x) := by rfl

theorem rootEuclideanMap_inner (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (x y : Fin t.rank → ℝ) : ⟪rootEuclideanMap t ht x, rootEuclideanMap t ht y⟫_ℝ =
      x ⬝ᵥ ((t.cartanMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ y) := by
  let C := (TauCeti.cholesky (cartanPosDefMatrix t ht)).1
  change ⟪WithLp.toLp 2 (Cᵀ *ᵥ x), WithLp.toLp 2 (Cᵀ *ᵥ y)⟫_ℝ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ y) = _
  conv_lhs => rw [← Matrix.vecMul_transpose Cᵀ x, Matrix.transpose_transpose]
  rw [← Matrix.dotProduct_mulVec x C (Cᵀ *ᵥ y), Matrix.mulVec_mulVec,
    TauCeti.cholesky_mul_transpose (cartanPosDefMatrix t ht)]; rfl

theorem rootEuclideanMap_injective (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) :
    Function.Injective (rootEuclideanMap t ht) := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
  by_contra hne
  have h0 : ⟪rootEuclideanMap t ht x, rootEuclideanMap t ht x⟫_ℝ = 0 := by rw [hx, inner_zero_left]
  rw [rootEuclideanMap_inner] at h0
  have hpos := (cartanMatrix_real_posDef t ht).dotProduct_mulVec_pos hne
  rw [star_trivial] at hpos; linarith

theorem rootEuclideanMap_bijective (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) :
    Function.Bijective (rootEuclideanMap t ht) :=
  ⟨rootEuclideanMap_injective t ht, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin])).mp
    (rootEuclideanMap_injective t ht)⟩

/-- The `k`-th root of `t.simplyConnectedRootDatum hv` realized in `EuclideanSpace`. -/
noncomputable def rootVec (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k : Fin t.numRoots) : EuclideanSpace ℝ (Fin t.rank) :=
  rootEuclideanMap t ht fun j ↦ ((t.simplyConnectedRootDatum hv).coroot k j : ℝ)

theorem rootVec_def (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    rootVec t ht hv = fun k ↦
      rootEuclideanMap t ht fun j ↦ ((t.simplyConnectedRootDatum hv).coroot k j : ℝ) := by rfl

theorem rootVec_apply (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k : Fin t.numRoots) : rootVec t ht hv k =
      rootEuclideanMap t ht fun j ↦ ((t.simplyConnectedRootDatum hv).coroot k j : ℝ) := by rfl

@[simp] theorem inner_rootVec_rootVec (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (k l : Fin t.numRoots) : ⟪rootVec t ht hv k, rootVec t ht hv l⟫_ℝ =
      ((t.simplyConnectedRootDatum hv).pairing k l : ℝ) := by
  rw [rootVec_apply, rootVec_apply, rootEuclideanMap_inner,
    t.pairing_eq_coroot_vecMul_dotProduct hv ht, Matrix.dotProduct_mulVec]
  simp only [dotProduct, Matrix.vecMul, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

theorem norm_sq_rootVec (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k : Fin t.numRoots) : ‖rootVec t ht hv k‖ ^ 2 = 2 := by
  rw [sq, ← real_inner_self_eq_norm_mul_norm, inner_rootVec_rootVec, RootPairing.pairing_same]
  norm_num

@[simp] theorem norm_rootVec (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k : Fin t.numRoots) : ‖rootVec t ht hv k‖ = Real.sqrt 2 := norm_s2 (norm_sq_rootVec t ht hv k)
theorem rootVec_ne_zero (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k : Fin t.numRoots) : rootVec t ht hv k ≠ 0 := nz_sq2 (norm_sq_rootVec t ht hv k)
theorem rootVec_injective (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    Function.Injective (rootVec t ht hv) := fun _ _ h ↦
  (t.simplyConnectedRootDatum hv).coroot.injective <| funext fun j ↦
    Int.cast_injective (congrFun (rootEuclideanMap_injective t ht h) j)

theorem rootVec_reflectionPerm (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k l : Fin t.numRoots) : rootVec t ht hv ((t.simplyConnectedRootDatum hv).reflectionPerm k l) =
      rootVec t ht hv l - ((t.simplyConnectedRootDatum hv).pairing k l : ℝ) •
        rootVec t ht hv k := by
  simp only [rootVec_apply, ← map_smul, ← map_sub]; congr 1; ext j
  rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot]
  simp [sub_eq_add_neg]

@[simp] theorem rootVec_reflectionPerm_self (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (k : Fin t.numRoots) :
    rootVec t ht hv ((t.simplyConnectedRootDatum hv).reflectionPerm k k) = -rootVec t ht hv k := by
  rw [rootVec_reflectionPerm, RootPairing.pairing_same]; simp [two_smul]

private lemma refl_self_refl (t : TauCeti.DynkinType) (hv : t.Valid) (k : Fin t.numRoots) :
    (t.simplyConnectedRootDatum hv).reflectionPerm
      ((t.simplyConnectedRootDatum hv).reflectionPerm k k)
      ((t.simplyConnectedRootDatum hv).reflectionPerm k k) = k :=
  (t.simplyConnectedRootDatum hv).root.injective (by simp)

private lemma pairing_refl_self_right (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (i j : Fin t.numRoots) :
    (t.simplyConnectedRootDatum hv).pairing i
      ((t.simplyConnectedRootDatum hv).reflectionPerm j j) =
      -(t.simplyConnectedRootDatum hv).pairing i j := by
  have hin := inner_rootVec_rootVec t ht hv i
    ((t.simplyConnectedRootDatum hv).reflectionPerm j j)
  rw [rootVec_reflectionPerm_self, inner_neg_right, inner_rootVec_rootVec] at hin
  exact_mod_cast hin.symm

/-! ### 2. Associated Line System `rootLineSystem` -/

/-- The projective line spanned by the `k`-th root of a valid simply-laced Dynkin type. -/
noncomputable def rootLine (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k : Fin t.numRoots) : ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)) :=
  mk ℝ (rootVec t ht hv k) (rootVec_ne_zero t ht hv k)

theorem rootLine_def (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    rootLine t ht hv = fun k ↦ mk ℝ (rootVec t ht hv k) (rootVec_ne_zero t ht hv k) := by rfl
theorem rootLine_apply (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k : Fin t.numRoots) :
    rootLine t ht hv k = mk ℝ (rootVec t ht hv k) (rootVec_ne_zero t ht hv k) := by rfl
@[simp] theorem rootLine_reflectionPerm_self (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (k : Fin t.numRoots) :
    rootLine t ht hv ((t.simplyConnectedRootDatum hv).reflectionPerm k k) =
      rootLine t ht hv k :=
  (mk_congr_vec (rootVec_reflectionPerm_self t ht hv k)).trans (mk_neg_eq _)

private lemma abs_pairing_le_two (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k l : Fin t.numRoots) : |(t.simplyConnectedRootDatum hv).pairing k l| ≤ 2 := by
  have hcs := abs_real_inner_le_norm (rootVec t ht hv k) (rootVec t ht hv l)
  rw [inner_rootVec_rootVec, norm_rootVec, norm_rootVec, Real.mul_self_sqrt (by norm_num)] at hcs
  exact_mod_cast hcs

private lemma pairing_eq_two_iff (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k l : Fin t.numRoots) : (t.simplyConnectedRootDatum hv).pairing k l = 2 ↔ k = l := by
  refine ⟨fun h ↦ rootVec_injective t ht hv ?_, fun h ↦ by subst h; simp⟩
  have hsq : ‖rootVec t ht hv k - rootVec t ht hv l‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_sq_rootVec, norm_sq_rootVec, inner_rootVec_rootVec, h]; norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma pairing_eq_neg_two_iff (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (k l : Fin t.numRoots) :
    (t.simplyConnectedRootDatum hv).pairing k l = -2 ↔
      k = (t.simplyConnectedRootDatum hv).reflectionPerm l l := by
  refine ⟨fun h ↦ rootVec_injective t ht hv ?_, fun h ↦ by
    subst h
    have hin := inner_rootVec_rootVec t ht hv ((t.simplyConnectedRootDatum hv).reflectionPerm l l) l
    rw [rootVec_reflectionPerm_self, inner_neg_left, inner_rootVec_rootVec,
      RootPairing.pairing_same] at hin
    exact_mod_cast hin.symm⟩
  have hsq : ‖rootVec t ht hv k + rootVec t ht hv l‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_sq_rootVec, norm_sq_rootVec, inner_rootVec_rootVec, h]; norm_num
  rw [rootVec_reflectionPerm_self]
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

theorem rootLineSystem_mk_eq_iff (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k l : Fin t.numRoots) :
    mk ℝ (rootVec t ht hv k) (rootVec_ne_zero t ht hv k) =
      mk ℝ (rootVec t ht hv l) (rootVec_ne_zero t ht hv l) ↔
      k = l ∨ k = (t.simplyConnectedRootDatum hv).reflectionPerm l l := by
  constructor
  · intro heq; have hc := (lineCosine_eq_one_iff _ _).mpr heq
    rw [lineCosine_sq2 (norm_sq_rootVec t ht hv k) (norm_sq_rootVec t ht hv l),
      inner_rootVec_rootVec] at hc
    have habs : |(t.simplyConnectedRootDatum hv).pairing k l| = 2 :=
      by exact_mod_cast (by linarith : |((t.simplyConnectedRootDatum hv).pairing k l : ℝ)| = 2)
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp habs with h2 | hn2
    · exact .inl ((pairing_eq_two_iff t ht hv k l).mp h2)
    · exact .inr ((pairing_eq_neg_two_iff t ht hv k l).mp hn2)
  · rintro (rfl | rfl)
    · rfl
    · exact (mk_congr_vec (rootVec_reflectionPerm_self t ht hv _)).trans (mk_neg_eq _)

/-- The projective line system spanned by the roots of a valid simply-laced Dynkin type `t`. -/
noncomputable def rootLineSystem (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))
  Finset.univ.image (rootLine t ht hv)

theorem rootLineSystem_def (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))
    rootLineSystem t ht hv = Finset.univ.image (rootLine t ht hv) := by rfl

@[simp] theorem mem_rootLineSystem (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (l : ℙ ℝ (EuclideanSpace ℝ (Fin t.rank))) :
    l ∈ rootLineSystem t ht hv ↔ ∃ k : Fin t.numRoots, rootLine t ht hv k = l := by
  dsimp [rootLineSystem]; simp only [mem_image, mem_univ, true_and]

private lemma reflectionPerm_self_ne (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (l : Fin t.numRoots) :
    (t.simplyConnectedRootDatum hv).reflectionPerm l l ≠ l := fun h ↦ by
  have := (pairing_eq_neg_two_iff t ht hv l l).mpr h.symm
  have := (pairing_eq_two_iff t ht hv l l).mpr rfl; omega

theorem card_rootLineSystem (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    (rootLineSystem t ht hv).card = t.numRoots / 2 := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise (f := rootLine t ht hv) (s := Finset.univ)
    (t := rootLineSystem t ht hv) (fun k _ ↦ (mem_rootLineSystem t ht hv _).mpr ⟨k, rfl⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hfib : ∀ l ∈ rootLineSystem t ht hv,
      (Finset.univ.filter fun k ↦ rootLine t ht hv k = l).card = 2 := fun l hl ↦ by
    obtain ⟨k, rfl⟩ := (mem_rootLineSystem t ht hv l).mp hl
    have heq : (Finset.univ.filter fun j ↦ rootLine t ht hv j = rootLine t ht hv k) =
        {k, (t.simplyConnectedRootDatum hv).reflectionPerm k k} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, rootLine_apply]
      exact rootLineSystem_mk_eq_iff t ht hv j k
    rw [heq, Finset.card_pair (reflectionPerm_self_ne t ht hv k).symm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hcard; omega

theorem lineCosine_rootLine (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (k l : Fin t.numRoots) : lineCosine (rootLine t ht hv k) (rootLine t ht hv l) =
      |((t.simplyConnectedRootDatum hv).pairing k l : ℝ)| / 2 := by
  rw [rootLine_apply, rootLine_apply, lineCosine_sq2 (norm_sq_rootVec t ht hv k)
    (norm_sq_rootVec t ht hv l), inner_rootVec_rootVec]

theorem isLineSystem_rootLineSystem (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) : IsLineSystem (rootLineSystem t ht hv) := by
  refine (isLineSystem_iff _).mpr fun l₁ hl₁ l₂ hl₂ hne ↦ ?_
  obtain ⟨k₁, rfl⟩ := (mem_rootLineSystem t ht hv l₁).mp hl₁
  obtain ⟨k₂, rfl⟩ := (mem_rootLineSystem t ht hv l₂).mp hl₂
  have hlt := lineCosine_lt_one_of_ne hne; rw [lineCosine_rootLine] at hlt ⊢
  have habs := abs_pairing_le_two t ht hv k₁ k₂
  have h0 := abs_nonneg ((t.simplyConnectedRootDatum hv).pairing k₁ k₂)
  have hne2 : |(t.simplyConnectedRootDatum hv).pairing k₁ k₂| ≠ 2 := fun h ↦ by
    rw [← Int.cast_abs, h] at hlt; norm_num at hlt
  rcases (by omega : |(t.simplyConnectedRootDatum hv).pairing k₁ k₂| = 0 ∨
      |(t.simplyConnectedRootDatum hv).pairing k₁ k₂| = 1) with h | h <;>
    [left; right] <;> (rw [← Int.cast_abs, h]; norm_num)

private lemma neg_pairing_rep (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    {k₁ k₂ : Fin t.numRoots}
    (hcos : lineCosine (rootLine t ht hv k₁) (rootLine t ht hv k₂) = 1 / 2) :
    ∃ k₂', rootLine t ht hv k₂' = rootLine t ht hv k₂ ∧
      (t.simplyConnectedRootDatum hv).pairing k₁ k₂' = -1 := by
  rw [lineCosine_rootLine] at hcos
  have habs : |(t.simplyConnectedRootDatum hv).pairing k₁ k₂| = 1 :=
    by exact_mod_cast (by linarith : |((t.simplyConnectedRootDatum hv).pairing k₁ k₂ : ℝ)| = 1)
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with hp | hn
  · exact ⟨(t.simplyConnectedRootDatum hv).reflectionPerm k₂ k₂,
      rootLine_reflectionPerm_self t ht hv k₂,
      by rw [pairing_refl_self_right t ht hv, hp]⟩
  · exact ⟨k₂, rfl, hn⟩

theorem isStarClosed_rootLineSystem (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) : IsStarClosed (rootLineSystem t ht hv) := by
  classical
  refine (isStarClosed_iff _).mpr ⟨isLineSystem_rootLineSystem t ht hv,
    fun l₁ hl₁ l₂ hl₂ l₃ hne hcos hS ↦ ?_⟩
  obtain ⟨k₁, rfl⟩ := (mem_rootLineSystem t ht hv l₁).mp hl₁
  obtain ⟨k₂, rfl⟩ := (mem_rootLineSystem t ht hv l₂).mp hl₂
  obtain ⟨k₂', hmk2, hp⟩ := neg_pairing_rep t ht hv hcos
  let k₃ := (t.simplyConnectedRootDatum hv).reflectionPerm k₁ k₂'
  have hsum : rootVec t ht hv k₁ + rootVec t ht hv k₂' + (-rootVec t ht hv k₃) = 0 := by
    simp only [k₃, rootVec_reflectionPerm, hp, Int.cast_neg, Int.cast_one, neg_one_smul,
      sub_neg_eq_add]; abel
  have hst := isStar_of_sq2_sum_zero (norm_sq_rootVec t ht hv k₁) (norm_sq_rootVec t ht hv k₂')
    (norm_neg (rootVec t ht hv k₃) ▸ norm_sq_rootVec t ht hv k₃) hsum
  rw [mk_neg_eq (rootVec_ne_zero t ht hv k₃)] at hst; simp only [← rootLine_apply, hmk2] at hst
  rw [(existsUnique_starThird hne hcos).unique hS hst]
  exact (mem_rootLineSystem t ht hv _).mpr ⟨k₃, rfl⟩

theorem isIndecomposable_rootLineSystem (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) : IsIndecomposable (rootLineSystem t ht hv) := by
  classical
  refine (isIndecomposable_iff _).mpr fun ⟨L₁, L₂, ⟨l₁, hl1⟩, ⟨l₂, hl2⟩, _, hunion, horth⟩ ↦ ?_
  let P := t.rationalRootSystem hv
  let U : Submodule ℚ (Fin t.rank → ℚ) :=
    Submodule.span ℚ {x | ∃ k, rootLine t ht hv k ∈ L₁ ∧ x = P.root k}
  obtain ⟨k₁, rfl⟩ := (mem_rootLineSystem t ht hv l₁).mp (hunion ▸ mem_union_left L₂ hl1)
  have hU_ne : U ≠ ⊥ := fun hbot ↦ P.ne_zero k₁ <| by
    have hm : P.root k₁ ∈ U := Submodule.subset_span ⟨k₁, hl1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hm; exact hm
  have hU_inv : ∀ r : Fin t.numRoots, U ∈ Module.End.invtSubmodule (P.reflection r) := fun r ↦ by
    rw [Module.End.mem_invtSubmodule]; intro x hx; change P.reflection r x ∈ U
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨k, hkL1, rfl⟩ := hy; rw [← P.root_reflectionPerm]
      refine Submodule.subset_span ⟨P.reflectionPerm r k, ?_, rfl⟩
      rcases mem_union.mp (hunion ▸ (mem_rootLineSystem t ht hv _).mpr
          ⟨P.reflectionPerm r k, rfl⟩) with h1 | h2
      · exact h1
      · have hp0 : (t.simplyConnectedRootDatum hv).pairing r k = 0 := by
          rcases mem_union.mp (hunion ▸ (mem_rootLineSystem t ht hv _).mpr ⟨r, rfl⟩) with
              hr1 | hr2
          · have ho := horth _ hr1 _ h2
            rw [rootLine_apply, rootLine_apply, lineOrthogonal_mk,
              TauCeti.DynkinType.reflectionPerm_rationalRootSystem, rootVec_reflectionPerm,
              inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← sq,
              norm_sq_rootVec, inner_rootVec_rootVec] at ho
            exact_mod_cast (by linarith :
              ((t.simplyConnectedRootDatum hv).pairing r k : ℝ) = 0)
          · have ho := horth _ hkL1 _ hr2
            rw [rootLine_apply, rootLine_apply, lineOrthogonal_mk, inner_rootVec_rootVec] at ho
            rw [t.pairing_simplyConnectedRootDatum_comm hv ht]; exact_mod_cast ho
        have hrv : rootVec t ht hv (P.reflectionPerm r k) = rootVec t ht hv k := by
          rw [TauCeti.DynkinType.reflectionPerm_rationalRootSystem,
            rootVec_reflectionPerm, hp0, Int.cast_zero, zero_smul, sub_zero]
        rwa [rootLine_apply, mk_congr_vec hrv]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
    | smul c _ _ ha => rw [map_smul]; exact U.smul_mem c ha
  have hU_top :=
    RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection (P := P) U hU_inv hU_ne
  obtain ⟨m, rfl⟩ := (mem_rootLineSystem t ht hv l₂).mp (hunion ▸ mem_union_right L₁ hl2)
  have hle : U ≤ LinearMap.ker (P.coroot' m) := Submodule.span_le.mpr <| by
    rintro _ ⟨k, hkL1, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, P.root_coroot'_eq_pairing,
      TauCeti.DynkinType.pairing_rationalRootSystem]
    have ho := horth _ hkL1 _ hl2
    rw [rootLine_apply, rootLine_apply, lineOrthogonal_mk, inner_rootVec_rootVec] at ho
    have hp0 : (t.simplyConnectedRootDatum hv).pairing k m = 0 := by exact_mod_cast ho
    simp [hp0]
  have hker : P.root m ∈ LinearMap.ker (P.coroot' m) := (hU_top ▸ hle) Submodule.mem_top
  simp only [LinearMap.mem_ker, P.root_coroot'_eq_pairing, P.pairing_same] at hker; norm_num at hker

theorem rootLineSystem_A1_card :
    (rootLineSystem (.A 1) (TauCeti.DynkinType.isSimplyLaced_A 1)
      (TauCeti.DynkinType.valid_A.mpr le_rfl)).card = 1 := by
  rw [card_rootLineSystem, TauCeti.DynkinType.numRoots_A]

theorem rootLineSystem_A1_eq_a1LineSystem :
    rootLineSystem (.A 1) (TauCeti.DynkinType.isSimplyLaced_A 1)
      (TauCeti.DynkinType.valid_A.mpr le_rfl) = a1LineSystem := by
  let a1' : EuclideanSpace ℝ (Fin (TauCeti.DynkinType.A 1).rank) := a1Vec
  have ha1' : a1' ≠ 0 := a1Vec_ne_zero
  have hrank1 : (TauCeti.DynkinType.A 1).rank = 1 := TauCeti.DynkinType.rank_A 1
  have fin1_mk (v : EuclideanSpace ℝ (Fin (TauCeti.DynkinType.A 1).rank)) (hv : v ≠ 0) :
      mk ℝ v hv = mk ℝ a1' ha1' := by
    let j0 : Fin (TauCeti.DynkinType.A 1).rank := ⟨0, by rw [hrank1]; omega⟩
    have huniq (i : Fin (TauCeti.DynkinType.A 1).rank) : i = j0 := Fin.ext <| by
      have hi : i.1 < 1 := by simpa [hrank1] using i.isLt
      omega
    have hv0 : v j0 ≠ 0 := fun h0 ↦
      hv (WithLp.equiv 2 _ |>.injective (funext fun i ↦ by rw [huniq i]; exact h0))
    have hsm : v = v j0 • a1' := WithLp.equiv 2 _ |>.injective (funext fun i ↦ by
      rw [huniq i]; change v j0 = v j0 * a1Vec 0; simp [a1Vec_def])
    exact (mk_congr_vec hsm).trans (mk_smul_eq hv0 ha1')
  ext l
  refine ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (mem_rootLineSystem (.A 1) _ _ l).mp hl
    exact (mem_a1LineSystem _).mpr (fin1_mk _ _)
  · exact (mem_rootLineSystem (.A 1) _ _ l).mpr
      ⟨⟨0, by rw [TauCeti.DynkinType.numRoots_A]; decide⟩,
        (fin1_mk _ _).trans ((mem_a1LineSystem _).mp hl).symm⟩

end EuclideanRealization

/-! ### 3. Binary Decompositions and 3-Gradings -/

section BinaryDecompositions

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A binary decomposition of `L` is `L = L₀ ⊔ L₁` with `L₀` star-closed, `L₁` star-free, and
`starClosure L₁ = L`. -/
def IsBinaryDecomp (L L₀ L₁ : Finset (ℙ ℝ E)) : Prop :=
  (∀ x, ¬ (x ∈ L₀ ∧ x ∈ L₁)) ∧ (∀ x, x ∈ L ↔ x ∈ L₀ ∨ x ∈ L₁) ∧
    IsStarClosed L₀ ∧ IsStarFree L₁ ∧ starClosure L₁ = L

theorem isBinaryDecomp_def :
    (IsBinaryDecomp : Finset (ℙ ℝ E) → Finset (ℙ ℝ E) → Finset (ℙ ℝ E) → Prop) = fun L L₀ L₁ ↦
      (∀ x, ¬ (x ∈ L₀ ∧ x ∈ L₁)) ∧ (∀ x, x ∈ L ↔ x ∈ L₀ ∨ x ∈ L₁) ∧
        IsStarClosed L₀ ∧ IsStarFree L₁ ∧ starClosure L₁ = L := by rfl

theorem isBinaryDecomp_iff [DecidableEq (ℙ ℝ E)] (L L₀ L₁ : Finset (ℙ ℝ E)) :
    IsBinaryDecomp L L₀ L₁ ↔
      Disjoint L₀ L₁ ∧ L₀ ∪ L₁ = L ∧ IsStarClosed L₀ ∧ IsStarFree L₁ ∧ starClosure L₁ = L :=
  ⟨fun ⟨hd, hu, h0, h1, hs⟩ ↦ ⟨Finset.disjoint_left.mpr fun _ hx0 hx1 ↦ hd _ ⟨hx0, hx1⟩,
      Finset.ext fun x ↦ by rw [mem_union, hu], h0, h1, hs⟩,
   fun ⟨hd, hu, h0, h1, hs⟩ ↦ ⟨fun _ ⟨hx0, hx1⟩ ↦ Finset.disjoint_left.mp hd hx0 hx1,
      fun x ↦ by rw [← hu, mem_union], h0, h1, hs⟩⟩

theorem IsBinaryDecomp.disjoint {L L₀ L₁ : Finset (ℙ ℝ E)} (h : IsBinaryDecomp L L₀ L₁) :
    Disjoint L₀ L₁ := Finset.disjoint_left.mpr fun _ hx0 hx1 ↦ h.1 _ ⟨hx0, hx1⟩
theorem IsBinaryDecomp.union_eq [DecidableEq (ℙ ℝ E)] {L L₀ L₁ : Finset (ℙ ℝ E)}
    (h : IsBinaryDecomp L L₀ L₁) : L₀ ∪ L₁ = L := ((isBinaryDecomp_iff L L₀ L₁).mp h).2.1
theorem IsBinaryDecomp.disjoint_mem {L L₀ L₁ : Finset (ℙ ℝ E)} (h : IsBinaryDecomp L L₀ L₁) :
    ∀ x, ¬ (x ∈ L₀ ∧ x ∈ L₁) := h.1
theorem IsBinaryDecomp.mem_iff {L L₀ L₁ : Finset (ℙ ℝ E)} (h : IsBinaryDecomp L L₀ L₁) :
    ∀ x, x ∈ L ↔ x ∈ L₀ ∨ x ∈ L₁ := h.2.1
theorem IsBinaryDecomp.isStarClosed {L L₀ L₁ : Finset (ℙ ℝ E)} (h : IsBinaryDecomp L L₀ L₁) :
    IsStarClosed L₀ := h.2.2.1
theorem IsBinaryDecomp.isStarFree {L L₀ L₁ : Finset (ℙ ℝ E)} (h : IsBinaryDecomp L L₀ L₁) :
    IsStarFree L₁ := h.2.2.2.1
theorem IsBinaryDecomp.starClosure_eq {L L₀ L₁ : Finset (ℙ ℝ E)} (h : IsBinaryDecomp L L₀ L₁) :
    starClosure L₁ = L := h.2.2.2.2
theorem IsBinaryDecomp.isLineSystem {L L₀ L₁ : Finset (ℙ ℝ E)} (h : IsBinaryDecomp L L₀ L₁) :
    IsLineSystem L := h.starClosure_eq ▸ isLineSystem_starClosure h.isStarFree.isLineSystem

end Defs

/-- The projective-line image of a root-index subset `S` in `rootLineSystem t ht hv`. -/
noncomputable def rootLineImage (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (S : Set (Fin t.numRoots)) : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))
  let _ := Classical.propDecidable
  (Finset.univ.filter (· ∈ S)).image (rootLine t ht hv)

theorem rootLineImage_def (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    rootLineImage t ht hv = fun S ↦
      let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))
      let _ := Classical.propDecidable
      (Finset.univ.filter (· ∈ S)).image (rootLine t ht hv) := by rfl

@[simp] theorem mem_rootLineImage (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    (S : Set (Fin t.numRoots)) (l : ℙ ℝ (EuclideanSpace ℝ (Fin t.rank))) :
    l ∈ rootLineImage t ht hv S ↔ ∃ k ∈ S, rootLine t ht hv k = l := by
  classical
  dsimp [rootLineImage]; simp only [mem_image, mem_filter, mem_univ, true_and]

private lemma card_rootLineImage_of_injOn (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (S : Set (Fin t.numRoots)) (hinj : S.InjOn (rootLine t ht hv)) :
    (rootLineImage t ht hv S).card = S.ncard := by
  classical
  have hnc : S.ncard = (Finset.univ.filter (· ∈ S)).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]; congr 1; ext; simp
  rw [hnc]; dsimp [rootLineImage]
  exact Finset.card_image_of_injOn fun a ha b hb h ↦
    hinj (mem_filter.mp ha).2 (mem_filter.mp hb).2 h

private lemma card_rootLineImage_symm (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (S : Set (Fin t.numRoots))
    (hsym : ∀ k ∈ S, (t.simplyConnectedRootDatum hv).reflectionPerm k k ∈ S) :
    (rootLineImage t ht hv S).card = S.ncard / 2 := by
  classical
  have hnc : S.ncard = (Finset.univ.filter (· ∈ S)).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]; congr 1; ext; simp
  have hc := Finset.card_eq_sum_card_fiberwise (f := rootLine t ht hv)
    (s := Finset.univ.filter (· ∈ S)) (t := rootLineImage t ht hv S) fun k hk ↦
      (mem_rootLineImage t ht hv S _).mpr ⟨k, (mem_filter.mp hk).2, rfl⟩
  have hfib : ∀ l ∈ rootLineImage t ht hv S,
      ((Finset.univ.filter (· ∈ S)).filter fun k ↦ rootLine t ht hv k = l).card = 2 := by
    intro l hl; obtain ⟨k, hk, rfl⟩ := (mem_rootLineImage t ht hv S l).mp hl
    have heq : ((Finset.univ.filter (· ∈ S)).filter
        fun j ↦ rootLine t ht hv j = rootLine t ht hv k) =
        {k, (t.simplyConnectedRootDatum hv).reflectionPerm k k} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, rootLine_apply]
      exact ⟨fun ⟨_, hj⟩ ↦ (rootLineSystem_mk_eq_iff t ht hv j k).mp hj, by
        rintro (rfl | rfl)
        · exact ⟨hk, rfl⟩
        · exact ⟨hsym k hk, rootLine_reflectionPerm_self _ _ _ _⟩⟩
    rw [heq, Finset.card_pair (reflectionPerm_self_ne t ht hv k).symm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ← hnc] at hc; omega

private lemma root_eq_add_of_pairing_neg_one (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) {i j : Fin t.numRoots}
    (hp : (t.simplyConnectedRootDatum hv).pairing i j = -1) :
    (t.simplyConnectedRootDatum hv).root ((t.simplyConnectedRootDatum hv).reflectionPerm i j) =
      (t.simplyConnectedRootDatum hv).root i + (t.simplyConnectedRootDatum hv).root j := by
  have hp' : (t.simplyConnectedRootDatum hv).pairing j i = -1 := by
    rw [t.pairing_simplyConnectedRootDatum_comm hv ht, hp]
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, hp', neg_one_smul,
    sub_neg_eq_add, add_comm]

private lemma root_add_iff_rootVec_add (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (i j k : Fin t.numRoots) :
    (t.simplyConnectedRootDatum hv).root k =
        (t.simplyConnectedRootDatum hv).root i + (t.simplyConnectedRootDatum hv).root j ↔
      rootVec t ht hv k = rootVec t ht hv i + rootVec t ht hv j := by
  have hc_iff : (t.simplyConnectedRootDatum hv).root k =
      (t.simplyConnectedRootDatum hv).root i + (t.simplyConnectedRootDatum hv).root j ↔
      (t.simplyConnectedRootDatum hv).coroot k =
        (t.simplyConnectedRootDatum hv).coroot i + (t.simplyConnectedRootDatum hv).coroot j := by
    refine ⟨fun h ↦ ?_, fun h ↦ by
      rw [t.root_eq_coroot_vecMul_cartanMatrix hv ht, t.root_eq_coroot_vecMul_cartanMatrix hv ht,
        t.root_eq_coroot_vecMul_cartanMatrix hv ht, h, Matrix.add_vecMul]⟩
    rw [t.root_eq_coroot_vecMul_cartanMatrix hv ht, t.root_eq_coroot_vecMul_cartanMatrix hv ht,
      t.root_eq_coroot_vecMul_cartanMatrix hv ht, ← Matrix.add_vecMul] at h
    let d : Fin t.rank → ℝ := fun r ↦ ((t.simplyConnectedRootDatum hv).coroot k r : ℝ) -
      (((t.simplyConnectedRootDatum hv).coroot i r : ℝ) +
        ((t.simplyConnectedRootDatum hv).coroot j r : ℝ))
    have hd : (t.cartanMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ d = 0 := by
      rw [← Matrix.vecMul_transpose, (ht.isSymm_cartanMatrix.map (Int.cast : ℤ → ℝ)).eq]
      ext r
      have hc' : ((∑ x, (t.simplyConnectedRootDatum hv).coroot k x * t.cartanMatrix x r : ℤ) : ℝ) =
          ((∑ x, ((t.simplyConnectedRootDatum hv).coroot i x +
            (t.simplyConnectedRootDatum hv).coroot j x) * t.cartanMatrix x r : ℤ) : ℝ) :=
        congrArg Int.cast (congrFun h r)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_add] at hc'
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply, d, sub_mul,
        Finset.sum_sub_distrib, hc', sub_self]
    have hd0 := (cartanMatrix_real_posDef t ht).mulVec_injective
      (hd.trans (Matrix.mulVec_zero _).symm)
    ext r; have hdr := congrFun hd0 r; dsimp only [d] at hdr; rw [Pi.zero_apply, sub_eq_zero] at hdr
    exact Int.cast_injective (by simpa [Pi.add_apply] using hdr)
  rw [hc_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [rootVec_apply, rootVec_apply, rootVec_apply, ← map_add]
    congr 1; ext r; simp only [Pi.add_apply, h, Int.cast_add]
  · rw [rootVec_apply, rootVec_apply, rootVec_apply, ← map_add] at h
    have hinj := rootEuclideanMap_injective t ht h
    ext r
    have hcast : ((t.simplyConnectedRootDatum hv).coroot k r : ℝ) =
        (((t.simplyConnectedRootDatum hv).coroot i r +
          (t.simplyConnectedRootDatum hv).coroot j r : ℤ) : ℝ) := by
      simpa [Pi.add_apply] using congrFun hinj r
    exact Int.cast_injective hcast

private lemma root_sub_iff_rootVec_sub (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (i j k : Fin t.numRoots) :
    (t.simplyConnectedRootDatum hv).root k =
        (t.simplyConnectedRootDatum hv).root i - (t.simplyConnectedRootDatum hv).root j ↔
      rootVec t ht hv k = rootVec t ht hv i - rootVec t ht hv j := by
  have h1 := root_add_iff_rootVec_add t ht hv k j i
  rwa [eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_comm, eq_comm (b := rootVec t ht hv i)]

private lemma star_of_rootVec_sum (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    [DecidableEq (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))] (i j k : Fin t.numRoots)
    (hr : rootVec t ht hv k = rootVec t ht hv i + rootVec t ht hv j) :
    ⟪rootVec t ht hv i, rootVec t ht hv j⟫_ℝ = -1 ∧
      rootLine t ht hv i ≠ rootLine t ht hv j ∧
      lineCosine (rootLine t ht hv i) (rootLine t ht hv j) = 1 / 2 ∧
      IsStar {rootLine t ht hv i, rootLine t ht hv j, rootLine t ht hv k} := by
  have hin : ⟪rootVec t ht hv i, rootVec t ht hv j⟫_ℝ = -1 := by
    have h2 := norm_sq_rootVec t ht hv k
    rw [hr, norm_add_sq_real, norm_sq_rootVec, norm_sq_rootVec] at h2; linarith
  have hcos : lineCosine (rootLine t ht hv i) (rootLine t ht hv j) = 1 / 2 := by
    rw [lineCosine_rootLine, ← inner_rootVec_rootVec t ht hv i j, hin]; norm_num
  have hne : rootLine t ht hv i ≠ rootLine t ht hv j := fun h ↦ by
    have hc := (lineCosine_eq_one_iff _ _).mpr h; rw [hcos] at hc; norm_num at hc
  have hst := isStar_of_sq2_sum_zero (norm_sq_rootVec t ht hv i) (norm_sq_rootVec t ht hv j)
    (norm_neg (rootVec t ht hv k) ▸ norm_sq_rootVec t ht hv k) (by rw [hr]; abel)
  rw [mk_neg_eq (rootVec_ne_zero t ht hv k)] at hst; simp only [← rootLine_apply] at hst
  exact ⟨hin, hne, hcos, hst⟩

private lemma starThird_mem_of_rootVec_sum (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) {S : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))} (hS : IsStarClosed S)
    {i j k : Fin t.numRoots} (hi : rootLine t ht hv i ∈ S) (hj : rootLine t ht hv j ∈ S)
    (hr : rootVec t ht hv k = rootVec t ht hv i + rootVec t ht hv j) :
    rootLine t ht hv k ∈ S := by
  classical
  obtain ⟨_, hne, hcos, hst⟩ := star_of_rootVec_sum t ht hv i j k hr
  exact ((isStarClosed_iff _).mp hS).2 _ hi _ hj _ hne hcos hst

/-- Forward correspondence: every nontrivial `3`-grading of a simply-laced root system induces a
binary decomposition `L = L₀ ⊔ L₁` with `RepresentsGraph L₁ (nonOrthGraph L₁)`. -/
theorem isBinaryDecomp_of_isThreeGrading (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) {Φneg Φzero Φpos : Set (Fin t.numRoots)}
    (h3 : IsThreeGrading (t.simplyConnectedRootDatum hv) Φneg Φzero Φpos)
    (_hne : Φpos.Nonempty) :
    let L₀ := rootLineImage t ht hv Φzero
    let L₁ := rootLineImage t ht hv Φpos
    IsBinaryDecomp (rootLineSystem t ht hv) L₀ L₁ ∧ L₀.card = Φzero.ncard / 2 ∧
      L₁.card = Φpos.ncard ∧
      (∀ i ∈ Φpos, ∀ j ∈ Φpos, i ≠ j → 0 ≤ (t.simplyConnectedRootDatum hv).pairing i j) ∧
      RepresentsGraph L₁ (nonOrthGraph L₁) := by
  classical
  intro L₀ L₁; let P := t.simplyConnectedRootDatum hv
  have hnonneg : ∀ i ∈ Φpos, ∀ j ∈ Φpos, i ≠ j →
      0 ≤ (t.simplyConnectedRootDatum hv).pairing i j := fun i hi j hj hne_ij ↦ by
    have habs := abs_le.mp (abs_pairing_le_two t ht hv i j)
    have h2 : (t.simplyConnectedRootDatum hv).pairing i j ≠ 2 := fun h ↦
      hne_ij ((pairing_eq_two_iff t ht hv i j).mp h)
    have hn2 : (t.simplyConnectedRootDatum hv).pairing i j ≠ -2 := fun h ↦
      Set.disjoint_left.mp h3.disjoint_neg_pos
        ((pairing_eq_neg_two_iff t ht hv i j).mp h ▸ (h3.pos_iff_neg j).mp hj) hi
    have hn1 : (t.simplyConnectedRootDatum hv).pairing i j ≠ -1 := fun h ↦ by
      have hk := h3.sum_closed 1 (by simp) 1 (by simp) i (by simpa using hi)
        j (by simpa using hj) (P.reflectionPerm i j) (root_eq_add_of_pairing_neg_one t ht hv h)
      simp at hk
    omega
  have hdisj : Disjoint L₀ L₁ := Finset.disjoint_left.mpr fun l hl0 hl1 ↦ by
    obtain ⟨k0, hk0, rfl⟩ := (mem_rootLineImage t ht hv Φzero l).mp hl0
    obtain ⟨k1, hk1, hk_eq⟩ := (mem_rootLineImage t ht hv Φpos (rootLine t ht hv k0)).mp hl1
    rcases (rootLineSystem_mk_eq_iff t ht hv k1 k0).mp hk_eq with rfl | heq
    · exact Set.disjoint_left.mp h3.disjoint_zero_pos hk0 hk1
    · have hk0_neg : k0 ∈ Φneg := by
        have := (h3.pos_iff_neg k1).mp hk1; rwa [heq, refl_self_refl t hv k0] at this
      exact Set.disjoint_left.mp h3.disjoint_neg_zero hk0_neg hk0
  have hunion : L₀ ∪ L₁ = rootLineSystem t ht hv := by
    ext l; dsimp only [L₀, L₁]; simp only [mem_union, mem_rootLineImage, mem_rootLineSystem]
    refine ⟨by rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩) <;> exact ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    rcases (h3.union_eq.symm ▸ Set.mem_univ k) with (h | h) | h
    · exact .inr ⟨P.reflectionPerm k k, (h3.symm k).mp h,
        (rootLine_reflectionPerm_self _ _ _ _).trans hk⟩
    · exact .inl ⟨k, h, hk⟩
    · exact .inr ⟨k, h, hk⟩
  have hL0_sub : L₀ ⊆ rootLineSystem t ht hv := fun _ hl ↦ hunion ▸ mem_union_left L₁ hl
  have hL1_sub : L₁ ⊆ rootLineSystem t ht hv := fun _ hl ↦ hunion ▸ mem_union_right L₀ hl
  have hL0_sc : IsStarClosed L₀ := (isStarClosed_iff _).mpr
    ⟨(isLineSystem_rootLineSystem t ht hv).subset hL0_sub, fun l₁ hl1 l₂ hl2 l₃ hne hcos hS ↦ by
      obtain ⟨k1, hk1, rfl⟩ := (mem_rootLineImage t ht hv Φzero l₁).mp hl1
      obtain ⟨k2, hk2, rfl⟩ := (mem_rootLineImage t ht hv Φzero l₂).mp hl2
      obtain ⟨k2', hmk2, hp⟩ := neg_pairing_rep t ht hv hcos
      have hk2' : k2' ∈ Φzero := by
        rcases (rootLineSystem_mk_eq_iff t ht hv k2' k2).mp hmk2 with rfl | heq
        · exact hk2
        · rw [heq]; exact P.isSymmetricSet_iff.mp h3.zero_isSymmetricSet hk2
      let k₃ := (t.simplyConnectedRootDatum hv).reflectionPerm k1 k2'
      have hk3 : k₃ ∈ Φzero := by
        simpa using h3.sum_closed 0 (by simp) 0 (by simp) k1 (by simpa using hk1)
          k2' (by simpa using hk2') k₃ (root_eq_add_of_pairing_neg_one t ht hv hp)
      obtain ⟨_, _, _, hst⟩ := star_of_rootVec_sum t ht hv k1 k2' k₃ (by
        rw [rootVec_reflectionPerm, hp]; simp [sub_neg_eq_add, add_comm])
      rw [hmk2] at hst; rw [(existsUnique_starThird hne hcos).unique hS hst]
      exact (mem_rootLineImage t ht hv Φzero _).mpr ⟨k₃, hk3, rfl⟩⟩
  have hrep_map : ∀ l ∈ L₁, ∃! k ∈ Φpos, rootLine t ht hv k = l := fun l hl ↦ by
    obtain ⟨k, hk, rfl⟩ := (mem_rootLineImage t ht hv Φpos l).mp hl
    refine ⟨k, ⟨hk, rfl⟩, fun k' ⟨hk', hmk'⟩ ↦ ?_⟩
    rcases (rootLineSystem_mk_eq_iff t ht hv k' k).mp hmk' with rfl | heq
    · rfl
    · exact absurd (heq ▸ (h3.pos_iff_neg k).mp hk)
        (Set.disjoint_left.mp h3.disjoint_neg_pos.symm hk')
  have hrep : RepresentsGraph L₁ (nonOrthGraph L₁) := by
    refine representsGraph_nonOrthGraph_of_nonneg
      ((isLineSystem_rootLineSystem t ht hv).subset hL1_sub) ?_
    let u : L₁ → EuclideanSpace ℝ (Fin t.rank) := fun l ↦
      (Real.sqrt 2)⁻¹ • rootVec t ht hv (hrep_map l.1 l.2).choose
    have hinv : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine ⟨u, fun l ↦ ?_, fun x y ↦ ?_⟩
    · have hk_spec := (hrep_map l.1 l.2).choose_spec.1
      exact ⟨unit_of_sq2 (norm_sq_rootVec _ _ _ _), smul_ne_zero hinv (rootVec_ne_zero _ _ _ _),
        by dsimp [u]; rw [mk_smul_eq hinv (rootVec_ne_zero _ _ _ _), ← rootLine_apply, hk_spec.2]⟩
    · dsimp [u]; rw [real_inner_smul_left, real_inner_smul_right, inner_rootVec_rootVec]
      by_cases hxy : x = y
      · subst hxy; rw [RootPairing.pairing_same]; positivity
      · have hkx := (hrep_map x.1 x.2).choose_spec.1; have hky := (hrep_map y.1 y.2).choose_spec.1
        have hp : (0 : ℝ) ≤ (P.pairing (hrep_map x.1 x.2).choose
            (hrep_map y.1 y.2).choose : ℝ) :=
          by exact_mod_cast hnonneg _ hkx.1 _ hky.1 fun h ↦
            hxy (Subtype.ext (by rw [← hkx.2, ← hky.2, h]))
        positivity
  have hL1_sf : IsStarFree L₁ := isStarFree_of_representsGraph hrep
  have hsc1 : starClosure L₁ = rootLineSystem t ht hv := by
    refine Subset.antisymm (starClosure_minimal hL1_sub (isStarClosed_rootLineSystem t ht hv))
      fun l hl ↦ ?_
    rcases mem_union.mp (hunion.symm ▸ hl) with hl0 | hl1
    · obtain ⟨k, hk, rfl⟩ := (mem_rootLineImage t ht hv Φzero l).mp hl0
      obtain ⟨i, hi, j, hj, hijk⟩ := (h3.zero_iff k).mp hk
      have hrv : rootVec t ht hv k =
          rootVec t ht hv i + rootVec t ht hv (P.reflectionPerm j j) := by
        rw [rootVec_reflectionPerm_self, ← sub_eq_add_neg]
        exact (root_sub_iff_rootVec_sub t ht hv i j k).mp hijk
      exact starThird_mem_of_rootVec_sum t ht hv (isStarClosed_starClosure hL1_sf.isLineSystem)
        (subset_starClosure L₁ ((mem_rootLineImage t ht hv Φpos _).mpr ⟨i, hi, rfl⟩))
        (by rw [rootLine_reflectionPerm_self]
            exact subset_starClosure L₁ ((mem_rootLineImage t ht hv Φpos _).mpr ⟨j, hj, rfl⟩)) hrv
    · exact subset_starClosure L₁ hl1
  have hcard0 : L₀.card = Φzero.ncard / 2 :=
    card_rootLineImage_symm t ht hv Φzero fun _ hk ↦
      P.isSymmetricSet_iff.mp h3.zero_isSymmetricSet hk
  have hcard1 : L₁.card = Φpos.ncard :=
    card_rootLineImage_of_injOn t ht hv Φpos fun a ha b hb h ↦ by
      rcases (rootLineSystem_mk_eq_iff t ht hv a b).mp h with rfl | heq
      · rfl
      · exact absurd (heq ▸ (h3.pos_iff_neg b).mp hb)
          (Set.disjoint_left.mp h3.disjoint_neg_pos.symm ha)
  exact ⟨(isBinaryDecomp_iff _ _ _).mpr ⟨hdisj, hunion, hL0_sc, hL1_sf, hsc1⟩,
    hcard0, hcard1, hnonneg, hrep⟩

/-- If `starClosure L₁ = rootLineSystem t ht hv`, then `nonOrthGraph L₁` is connected. -/
theorem nonOrthGraph_connected_of_starClosure_eq (t : TauCeti.DynkinType)
    (ht : t.IsSimplyLaced) (hv : t.Valid)
    {L₁ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))}
    (hsc : starClosure L₁ = rootLineSystem t ht hv) :
    (nonOrthGraph L₁).Connected := by
  classical
  have hL_ne : (rootLineSystem t ht hv).Nonempty :=
    ⟨rootLine t ht hv ⟨0, TauCeti.DynkinType.numRoots_pos hv⟩,
      (mem_rootLineSystem t ht hv _).mpr ⟨_, rfl⟩⟩
  have hne1 : L₁.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; subst h0
    have hsc0 : IsStarClosed (∅ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))) :=
      (isStarClosed_iff _).mpr ⟨(isLineSystem_iff _).mpr (by simp), by simp⟩
    exact (Finset.nonempty_iff_ne_empty.mp hL_ne) (hsc.symm.trans
      (Subset.antisymm (starClosure_minimal Subset.rfl hsc0) (subset_starClosure _)))
  refine (isIndecomposable_iff_connected hne1).mp ((isIndecomposable_iff _).mpr ?_)
  rintro ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, _, hunion, horth⟩
  let sp (S : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))) :=
    Submodule.span ℝ (⋃ m ∈ S, (m.submodule : Set (EuclideanSpace ℝ (Fin t.rank))))
  have hsp_orth : ∀ x ∈ sp A, ∀ y ∈ sp B, ⟪x, y⟫_ℝ = 0 := fun x hx y hy ↦ by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rw [Set.mem_iUnion₂] at hu; obtain ⟨a, ha, hua⟩ := hu
      induction hy using Submodule.span_induction with
      | mem v hv' =>
        rw [Set.mem_iUnion₂] at hv'; obtain ⟨b, hb, hvb⟩ := hv'
        exact (lineOrthogonal_iff_forall_mem_submodule a b).mp (horth a ha b hb) u hua v hvb
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [real_inner_smul_right, ih, mul_zero]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [real_inner_smul_left, ih, mul_zero]
  let MA := (rootLineSystem t ht hv).filter fun l ↦ l.submodule ≤ sp A
  let MB := (rootLineSystem t ht hv).filter fun l ↦ l.submodule ≤ sp B
  have hsub_mem (S : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))) {l : _} (hl : l ∈ S) :
      l.submodule ≤ sp S := fun _ hx ↦ Submodule.subset_span (Set.mem_biUnion hl hx)
  have hL1_sub : L₁ ⊆ MA ∪ MB := fun l hl ↦ by
    have hlL : l ∈ rootLineSystem t ht hv := hsc ▸ subset_starClosure L₁ hl
    rcases mem_union.mp (hunion ▸ hl) with hA | hB
    · exact mem_union_left _ (mem_filter.mpr ⟨hlL, hsub_mem A hA⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hlL, hsub_mem B hB⟩)
  have hmL {l} (hl : l ∈ MA ∪ MB) : l ∈ rootLineSystem t ht hv := by
    rcases mem_union.mp hl with h | h <;> exact (mem_filter.mp h).1
  have hM_sc : IsStarClosed (MA ∪ MB) := (isStarClosed_iff _).mpr
    ⟨(isLineSystem_rootLineSystem t ht hv).subset fun _ hl ↦ hmL hl,
      fun l₁ hl₁ l₂ hl₂ l₃ hne hcos hS ↦ by
        rw [(existsUnique_starThird hne hcos).unique hS (starThird_isStar hne hcos)]
        have hl3L := ((isStarClosed_iff _).mp (isStarClosed_rootLineSystem t ht hv)).2
          _ (hmL hl₁) _ (hmL hl₂) _ hne hcos (starThird_isStar hne hcos)
        have hle3 := starThird_submodule_le_sup hne hcos
        have no_cross {a b} (ha : a ∈ MA) (hb : b ∈ MB) : lineCosine a b ≠ 1 / 2 := by
          have ho : LineOrthogonal a b := (lineOrthogonal_iff_forall_mem_submodule a b).mpr
            fun x hx y hy ↦ hsp_orth x ((mem_filter.mp ha).2 hx) y ((mem_filter.mp hb).2 hy)
          rw [lineOrthogonal_iff] at ho; rw [ho]; norm_num
        rcases mem_union.mp hl₁ with h1 | h1 <;> rcases mem_union.mp hl₂ with h2 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨hl3L, hle3.trans (sup_le (mem_filter.mp h1).2
            (mem_filter.mp h2).2)⟩)
        · exact absurd hcos (no_cross h1 h2)
        · exact absurd (lineCosine_comm l₁ l₂ ▸ hcos) (no_cross h2 h1)
        · exact mem_union_right _ (mem_filter.mpr ⟨hl3L, hle3.trans (sup_le (mem_filter.mp h1).2
            (mem_filter.mp h2).2)⟩)⟩
  have hM_union : MA ∪ MB = rootLineSystem t ht hv :=
    Subset.antisymm (fun _ hl ↦ hmL hl) (hsc ▸ starClosure_minimal hL1_sub hM_sc)
  have hM_disj : Disjoint MA MB := Finset.disjoint_left.mpr fun l hA hB ↦ by
    obtain ⟨u, _, nu, rfl⟩ := exists_unitRep l
    have h0 := hsp_orth u ((mem_filter.mp hA).2 (mem_mk_sub _)) u
      ((mem_filter.mp hB).2 (mem_mk_sub _))
    rw [real_inner_self_eq_norm_mul_norm, nu, mul_one] at h0; exact one_ne_zero h0
  exact (isIndecomposable_iff _).mp (isIndecomposable_rootLineSystem t ht hv)
    ⟨MA, MB, ⟨a₀, mem_filter.mpr ⟨hsc ▸ subset_starClosure L₁ (hunion ▸ mem_union_left B ha₀),
      hsub_mem A ha₀⟩⟩, ⟨b₀, mem_filter.mpr ⟨hsc ▸ subset_starClosure L₁
      (hunion ▸ mem_union_right A hb₀), hsub_mem B hb₀⟩⟩, hM_disj, hM_union,
      fun l₁ h1 l₂ h2 ↦ (lineOrthogonal_iff_forall_mem_submodule l₁ l₂).mpr fun x hx y hy ↦
        hsp_orth x ((mem_filter.mp h1).2 hx) y ((mem_filter.mp h2).2 hy)⟩

private lemma IsThreeGrading.swap {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {Φneg Φzero Φpos : Set ι}
    (h : IsThreeGrading P Φneg Φzero Φpos) : IsThreeGrading P Φpos Φzero Φneg where
  union_eq := by rw [← h.union_eq]; ext x; simp only [Set.mem_union]; tauto
  disjoint_neg_zero := h.disjoint_zero_pos.symm
  disjoint_neg_pos := h.disjoint_neg_pos.symm
  disjoint_zero_pos := h.disjoint_neg_zero.symm
  symm := h.pos_iff_neg
  sum_closed a ha b hb i hi j hj k hk := by
    have hpt (c : ℤ) :
        threeGradingPart Φpos Φzero Φneg c = threeGradingPart Φneg Φzero Φpos (-c) := by
      ext x; simp only [threeGradingPart_def]; split_ifs <;> first | rfl | omega
    rw [hpt (a + b), neg_add]
    exact h.sum_closed (-a) (by rcases ha with rfl | rfl | rfl <;> simp)
      (-b) (by rcases hb with rfl | rfl | rfl <;> simp)
      i (by simpa [← hpt a] using hi) j (by simpa [← hpt b] using hj) k hk
  zero_iff k := by
    rw [h.zero_iff]
    refine ⟨fun ⟨i, hi, j, hj, hk⟩ ↦ ⟨P.reflectionPerm j j, (h.pos_iff_neg j).mp hj,
      P.reflectionPerm i i, (h.pos_iff_neg i).mp hi, by
        rw [P.root_reflectionPerm, P.reflection_apply_self, P.root_reflectionPerm,
          P.reflection_apply_self, hk]; abel⟩,
      fun ⟨i, hi, j, hj, hk⟩ ↦ ⟨P.reflectionPerm j j, (h.symm j).mp hj,
      P.reflectionPerm i i, (h.symm i).mp hi, by
        rw [P.root_reflectionPerm, P.reflection_apply_self, P.root_reflectionPerm,
          P.reflection_apply_self, hk]; abel⟩⟩

/-- Converse correspondence: a binary decomposition `L = L₀ ⊔ L₁` together with
`RepresentsGraph L₁ (nonOrthGraph L₁)` arises from a nontrivial `3`-grading of the root system. -/
theorem isThreeGrading_of_isBinaryDecomp_of_representsGraph (t : TauCeti.DynkinType)
    (ht : t.IsSimplyLaced) (hv : t.Valid)
    {L₀ L₁ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))}
    (hbin : IsBinaryDecomp (rootLineSystem t ht hv) L₀ L₁)
    (hrep : RepresentsGraph L₁ (nonOrthGraph L₁)) :
    ∃ Φneg Φzero Φpos,
      IsThreeGrading (t.simplyConnectedRootDatum hv) Φneg Φzero Φpos ∧
      Φpos.Nonempty ∧ rootLineImage t ht hv Φzero = L₀ ∧ rootLineImage t ht hv Φpos = L₁ := by
  classical
  let P := t.simplyConnectedRootDatum hv
  obtain ⟨f, v₀, hv₀, hadj⟩ := (representsGraph_def L₁ (nonOrthGraph L₁)).mp hrep
  let v (l : L₁) : EuclideanSpace ℝ (Fin t.rank) := v₀ (f.symm l)
  have hv_sq (l : L₁) : ‖v l‖ ^ 2 = 2 := (hv₀ (f.symm l)).1
  have hv_mk (l : L₁) : mk ℝ (v l) (nz_sq2 (hv_sq l)) = l.1 := by
    obtain ⟨_, _, hmk⟩ := hv₀ (f.symm l)
    exact (mk_congr_vec rfl).trans (hmk.trans (congrArg Subtype.val (f.apply_symm_apply l)))
  have hv_ext (l₁ l₂ : L₁) (h : l₁.1 = l₂.1) : v l₁ = v l₂ := congrArg v (Subtype.ext h)
  have hv_nonneg {x y : L₁} (hxy : x.1 ≠ y.1) : 0 ≤ ⟪v x, v y⟫_ℝ := by
    have hne' : f.symm x ≠ f.symm y := fun h ↦ hxy (congrArg Subtype.val (f.symm.injective h))
    by_cases ha : (nonOrthGraph L₁).Adj (f.symm x) (f.symm y)
    · rw [(hadj _ _ hne').1 ha]; norm_num
    · rw [(hadj _ _ hne').2 ha]
  let Φpos : Set (Fin t.numRoots) :=
    {k | ∃ h : rootLine t ht hv k ∈ L₁, rootVec t ht hv k = v ⟨_, h⟩}
  let Φneg : Set (Fin t.numRoots) := {k | (t.simplyConnectedRootDatum hv).reflectionPerm k k ∈ Φpos}
  let Φzero : Set (Fin t.numRoots) := {k | rootLine t ht hv k ∈ L₀}
  have hpos_neg_iff (k : Fin t.numRoots) : k ∈ Φpos ∨ k ∈ Φneg ↔ rootLine t ht hv k ∈ L₁ := by
    refine ⟨fun hk ↦ ?_, fun h ↦ ?_⟩
    · rcases hk with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · rwa [← rootLine_reflectionPerm_self t ht hv k]
    · rcases eq_or_eq_neg_of_sq2_mk_eq (norm_sq_rootVec t ht hv k) (hv_sq ⟨_, h⟩)
        (by rw [← rootLine_apply, hv_mk]) with heq | heq
      · exact .inl ⟨h, heq⟩
      · have h' : rootLine t ht hv ((t.simplyConnectedRootDatum hv).reflectionPerm k k) ∈ L₁ := by
          rwa [rootLine_reflectionPerm_self]
        refine .inr ⟨h', ?_⟩
        rw [rootVec_reflectionPerm_self, heq, neg_neg]
        exact hv_ext ⟨_, h⟩ ⟨_, h'⟩ (rootLine_reflectionPerm_self t ht hv k).symm
  have hdisj_np : Disjoint Φneg Φpos := Set.disjoint_left.mpr fun k hn hp ↦ by
    obtain ⟨h1, e1⟩ := hn; obtain ⟨h2, e2⟩ := hp
    rw [rootVec_reflectionPerm_self, e2, hv_ext ⟨_, h1⟩ ⟨_, h2⟩
      (rootLine_reflectionPerm_self t ht hv k)] at e1
    have h0 := congrArg (⟪·, rootVec t ht hv k⟫_ℝ) e1
    rw [← e2, inner_neg_left, real_inner_self_eq_norm_mul_norm, ← sq, norm_sq_rootVec] at h0
    norm_num at h0
  have hdisj_nz : Disjoint Φneg Φzero := Set.disjoint_left.mpr fun k hn hz ↦
    hbin.disjoint_mem _ ⟨hz, (hpos_neg_iff k).mp (.inr hn)⟩
  have hdisj_zp : Disjoint Φzero Φpos := Set.disjoint_left.mpr fun k hz hp ↦
    hbin.disjoint_mem _ ⟨hz, (hpos_neg_iff k).mp (.inl hp)⟩
  have hunion : Φneg ∪ Φzero ∪ Φpos = Set.univ := Set.eq_univ_iff_forall.mpr fun k ↦ by
    rcases (hbin.mem_iff _).mp ((mem_rootLineSystem t ht hv _).mpr ⟨k, rfl⟩) with h0 | h1
    · exact .inl (.inr h0)
    · rcases (hpos_neg_iff k).mpr h1 with hp | hn
      · exact .inr hp
      · exact .inl (.inl hn)
  have no_pos_pos {i j : Fin t.numRoots} (hi : i ∈ Φpos) (hj : j ∈ Φpos)
      (hr : ∃ k, rootVec t ht hv k = rootVec t ht hv i + rootVec t ht hv j) : False := by
    obtain ⟨k, hk⟩ := hr; obtain ⟨hin, hne, _, _⟩ := star_of_rootVec_sum t ht hv i j k hk
    have hnn := hv_nonneg (x := ⟨_, hi.1⟩) (y := ⟨_, hj.1⟩) hne
    rw [← hi.2, ← hj.2, hin] at hnn; norm_num at hnn
  have sum_pos_zero {i j k : Fin t.numRoots} (hi : i ∈ Φpos) (hj : j ∈ Φzero)
      (hr : rootVec t ht hv k = rootVec t ht hv i + rootVec t ht hv j) : k ∈ Φpos := by
    obtain ⟨hin, _, _, _⟩ := star_of_rootVec_sum t ht hv i j k hr
    have hk_nL0 : rootLine t ht hv k ∉ L₀ := fun hk0 ↦ by
      have hi_rev : rootVec t ht hv i = rootVec t ht hv k +
          rootVec t ht hv ((t.simplyConnectedRootDatum hv).reflectionPerm j j) := by
        rw [rootVec_reflectionPerm_self, hr]; abel
      exact hbin.disjoint_mem _ ⟨starThird_mem_of_rootVec_sum t ht hv hbin.isStarClosed hk0
        (by rwa [rootLine_reflectionPerm_self]) hi_rev, hi.1⟩
    have hk_L1 := ((hbin.mem_iff _).mp
      ((mem_rootLineSystem t ht hv _).mpr ⟨k, rfl⟩)).resolve_left hk_nL0
    rcases (hpos_neg_iff k).mpr hk_L1 with hkp | hkn
    · exact hkp
    · exfalso
      have hik_in : ⟪rootVec t ht hv i, rootVec t ht hv k⟫_ℝ = 1 := by
        rw [hr, inner_add_right, real_inner_self_eq_norm_mul_norm, ← sq, norm_sq_rootVec, hin]
        norm_num
      have hne_ik : rootLine t ht hv i ≠ rootLine t ht hv k := fun h ↦ by
        have hc := (lineCosine_eq_one_iff _ _).mpr h
        rw [lineCosine_rootLine, ← inner_rootVec_rootVec t ht hv i k, hik_in] at hc; norm_num at hc
      obtain ⟨hk1, ehk⟩ := hkn; rw [rootVec_reflectionPerm_self] at ehk
      have hne_ik' : rootLine t ht hv i ≠
          rootLine t ht hv ((t.simplyConnectedRootDatum hv).reflectionPerm k k) := by
        rw [rootLine_reflectionPerm_self]; exact hne_ik
      have hnn := hv_nonneg (x := ⟨_, hi.1⟩) (y := ⟨_, hk1⟩) hne_ik'
      rw [← hi.2, ← ehk, inner_neg_right, hik_in] at hnn; norm_num at hnn
  have hsum : ∀ a ∈ ({-1, 0, 1} : Set ℤ), ∀ b ∈ ({-1, 0, 1} : Set ℤ),
      ∀ i ∈ threeGradingPart Φneg Φzero Φpos a, ∀ j ∈ threeGradingPart Φneg Φzero Φpos b,
      ∀ k, P.root k = P.root i + P.root j → k ∈ threeGradingPart Φneg Φzero Φpos (a + b) := by
    intro a ha b hb i hi j hj k hk
    have hr := (root_add_iff_rootVec_add t ht hv i j k).mp hk
    have h1m1 {x y z : Fin t.numRoots} (hx : rootLine t ht hv x ∈ L₁)
        (hy : rootLine t ht hv y ∈ L₁)
        (hxy : rootVec t ht hv z = rootVec t ht hv x + rootVec t ht hv y) :
        rootLine t ht hv z ∈ L₀ := by
      obtain ⟨_, _, _, hst⟩ := star_of_rootVec_sum t ht hv x y z hxy
      exact ((hbin.mem_iff _).mp ((mem_rootLineSystem t ht hv _).mpr ⟨z, rfl⟩)).resolve_right
        fun hz1 ↦ (isStarFree_iff _).mp hbin.isStarFree |>.2 _ (fun w hw ↦ by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption) hst
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [threeGradingPart_neg_one, threeGradingPart_zero, threeGradingPart_one] at hi hj
    · exact (no_pos_pos hi hj ⟨(t.simplyConnectedRootDatum hv).reflectionPerm k k, by
        rw [rootVec_reflectionPerm_self, hr, rootVec_reflectionPerm_self,
          rootVec_reflectionPerm_self, neg_add]⟩).elim
    · simp only [Int.reduceAdd, threeGradingPart_neg_one, Φneg, Set.mem_ofPred_eq]
      exact sum_pos_zero (j := (t.simplyConnectedRootDatum hv).reflectionPerm j j) hi
        (by change rootLine t ht hv _ ∈ L₀; rw [rootLine_reflectionPerm_self]; exact hj)
        (by rw [rootVec_reflectionPerm_self, rootVec_reflectionPerm_self,
          rootVec_reflectionPerm_self, hr]; abel)
    · simp only [Int.reduceAdd, threeGradingPart_zero]
      exact h1m1 ((hpos_neg_iff _).mp (.inr hi)) hj.1 hr
    · simp only [zero_add, threeGradingPart_neg_one, Φneg, Set.mem_ofPred_eq]
      exact sum_pos_zero (j := (t.simplyConnectedRootDatum hv).reflectionPerm i i) hj
        (by change rootLine t ht hv _ ∈ L₀; rw [rootLine_reflectionPerm_self]; exact hi)
        (by rw [rootVec_reflectionPerm_self, rootVec_reflectionPerm_self,
          rootVec_reflectionPerm_self, hr]; abel)
    · simp only [add_zero, threeGradingPart_zero]
      exact starThird_mem_of_rootVec_sum t ht hv hbin.isStarClosed hi hj hr
    · simp only [zero_add, threeGradingPart_one]; exact sum_pos_zero hj hi (by rw [hr, add_comm])
    · simp only [Int.reduceAdd, threeGradingPart_zero]
      exact h1m1 hi.1 ((hpos_neg_iff _).mp (.inr hj)) hr
    · simp only [add_zero, threeGradingPart_one]; exact sum_pos_zero hi hj hr
    · exact (no_pos_pos hi hj ⟨k, hr⟩).elim
  have hzero : ∀ k, k ∈ Φzero ↔ ∃ i ∈ Φpos, ∃ j ∈ Φpos, P.root k = P.root i - P.root j := by
    let D_set : Set (Fin t.numRoots) :=
      {k | ∃ i ∈ Φpos, ∃ j ∈ Φpos, P.root k = P.root i - P.root j}
    have hD_sub : ∀ k ∈ D_set, k ∈ Φzero := fun k ⟨i, hi, j, hj, hk⟩ ↦ by
      have hj_neg : (t.simplyConnectedRootDatum hv).reflectionPerm j j ∈ Φneg := by
        simpa [Φneg, refl_self_refl] using hj
      simpa using hsum 1 (by simp) (-1) (by simp) i (by simpa using hi)
        ((t.simplyConnectedRootDatum hv).reflectionPerm j j) (by simpa using hj_neg)
        k (by rw [hk, P.root_reflectionPerm, P.reflection_apply_self, sub_eq_add_neg])
    let D := rootLineImage t ht hv D_set
    let S := L₁ ∪ D
    have hS_sub : S ⊆ rootLineSystem t ht hv := fun l hl ↦ by
      rw [← hbin.union_eq, mem_union]
      rcases mem_union.mp hl with h1 | hD
      · exact .inr h1
      · obtain ⟨k, hk, rfl⟩ := (mem_rootLineImage t ht hv D_set l).mp hD; exact .inl (hD_sub k hk)
    have hD_symm {k} (hk : rootLine t ht hv k ∈ D) : k ∈ D_set := by
      obtain ⟨k', ⟨i, hi, j, hj, hijk⟩, hmk⟩ := (mem_rootLineImage t ht hv D_set _).mp hk
      rcases (rootLineSystem_mk_eq_iff t ht hv k' k).mp hmk with rfl | heq
      · exact ⟨i, hi, j, hj, hijk⟩
      · refine ⟨j, hj, i, hi, ?_⟩
        have hkk' := congrArg P.root (show k = P.reflectionPerm k' k' from
          heq ▸ (refl_self_refl t hv k).symm)
        rw [P.root_reflectionPerm, P.reflection_apply_self, hijk, neg_sub] at hkk'; exact hkk'
    have hS_sc : IsStarClosed S := (isStarClosed_iff _).mpr
      ⟨(isLineSystem_rootLineSystem t ht hv).subset hS_sub, fun l₁ hl1 l₂ hl2 l₃ hne hcos hS' ↦ by
        obtain ⟨k₁, rfl⟩ := (mem_rootLineSystem t ht hv l₁).mp (hS_sub hl1)
        obtain ⟨k₂, rfl⟩ := (mem_rootLineSystem t ht hv l₂).mp (hS_sub hl2)
        obtain ⟨k₂', hmk2, hp⟩ := neg_pairing_rep t ht hv hcos
        let k₃ := (t.simplyConnectedRootDatum hv).reflectionPerm k₁ k₂'
        obtain ⟨_, _, _, hst3⟩ := star_of_rootVec_sum t ht hv k₁ k₂' k₃ (by
          dsimp only [k₃]; rw [rootVec_reflectionPerm, hp]; simp [sub_neg_eq_add, add_comm])
        rw [hmk2] at hst3; rw [(existsUnique_starThird hne hcos).unique hS' hst3]
        have hk₃_root : P.root k₃ = P.root k₁ + P.root k₂' :=
          root_eq_add_of_pairing_neg_one t ht hv hp
        have h10 {x y z} (hx : rootLine t ht hv x ∈ L₁) (hy : rootLine t ht hv y ∈ D)
            (hz : P.root z = P.root x + P.root y) : rootLine t ht hv z ∈ S := by
          have hyz : y ∈ Φzero := hD_sub y (hD_symm hy)
          refine mem_union_left _ ((hpos_neg_iff z).mp ?_)
          rcases (hpos_neg_iff x).mpr hx with h | h
          · exact .inl (by
              simpa using hsum 1 (by simp) 0 (by simp) x (by simpa using h)
                y (by simpa using hyz) z hz)
          · exact .inr (by
              simpa using hsum (-1) (by simp) 0 (by simp) x (by simpa using h)
                y (by simpa using hyz) z hz)
        have hl2' : rootLine t ht hv k₂' ∈ S := hmk2 ▸ hl2
        rcases mem_union.mp hl1 with h1L | h1D <;> rcases mem_union.mp hl2' with h2L | h2D
        · refine mem_union_right _ ((mem_rootLineImage t ht hv D_set _).mpr ⟨k₃, ?_, rfl⟩)
          have hvec := (root_add_iff_rootVec_add t ht hv k₁ k₂' k₃).mp hk₃_root
          rcases (hpos_neg_iff k₁).mpr h1L with ha1 | ha1 <;>
            rcases (hpos_neg_iff k₂').mpr h2L with hb1 | hb1
          · exact (no_pos_pos ha1 hb1 ⟨k₃, hvec⟩).elim
          · exact ⟨k₁, ha1, P.reflectionPerm k₂' k₂', hb1,
              by rw [hk₃_root, P.root_reflectionPerm, P.reflection_apply_self, sub_neg_eq_add]⟩
          · exact ⟨k₂', hb1, P.reflectionPerm k₁ k₁, ha1, by
              rw [hk₃_root, P.root_reflectionPerm, P.reflection_apply_self,
                sub_neg_eq_add, add_comm]⟩
          · exact (no_pos_pos ha1 hb1 ⟨(t.simplyConnectedRootDatum hv).reflectionPerm k₃ k₃, by
              rw [rootVec_reflectionPerm_self, hvec, rootVec_reflectionPerm_self,
                rootVec_reflectionPerm_self, neg_add]⟩).elim
        · exact h10 h1L h2D hk₃_root
        · exact h10 h2L h1D (hk₃_root.trans (add_comm _ _))
        · obtain ⟨α, hα, β, hβ, hk1_sub⟩ := hD_symm h1D
          have hk2z : k₂' ∈ Φzero := hD_sub k₂' (hD_symm h2D)
          have hbd (x : Fin t.numRoots) (hx : x ∈ Φpos) :
              |(t.simplyConnectedRootDatum hv).pairing x k₂'| ≤ 1 := by
            have hne_xk : rootLine t ht hv x ≠ rootLine t ht hv k₂' := fun h ↦
              hbin.disjoint_mem (rootLine t ht hv k₂') ⟨hk2z, h ▸ hx.1⟩
            have hlt := lineCosine_lt_one_of_ne hne_xk
            rw [lineCosine_rootLine] at hlt
            have ha2 := abs_pairing_le_two t ht hv x k₂'
            have hne2 : |(t.simplyConnectedRootDatum hv).pairing x k₂'| ≠ 2 := fun h ↦ by
              rw [← Int.cast_abs, h] at hlt; norm_num at hlt
            omega
          have hp_rel : (t.simplyConnectedRootDatum hv).pairing α k₂' -
              (t.simplyConnectedRootDatum hv).pairing β k₂' = -1 := by
            have h1 : ((t.simplyConnectedRootDatum hv).pairing α k₂' -
                (t.simplyConnectedRootDatum hv).pairing β k₂' : ℝ) = -1 := by
              rw [← inner_rootVec_rootVec t ht hv α k₂', ← inner_rootVec_rootVec t ht hv β k₂',
                ← inner_sub_left, ← (root_sub_iff_rootVec_sub t ht hv α β k₁).mp hk1_sub,
                inner_rootVec_rootVec, hp]; norm_num
            exact_mod_cast h1
          have hαb := abs_le.mp (hbd α hα); have hβb := abs_le.mp (hbd β hβ)
          refine mem_union_right _ ((mem_rootLineImage t ht hv D_set _).mpr ⟨k₃, ?_, rfl⟩)
          rcases (by omega : ((t.simplyConnectedRootDatum hv).pairing α k₂' = -1 ∧
              (t.simplyConnectedRootDatum hv).pairing β k₂' = 0) ∨
              ((t.simplyConnectedRootDatum hv).pairing α k₂' = 0 ∧
              (t.simplyConnectedRootDatum hv).pairing β k₂' = 1)) with ⟨ha, _⟩ | ⟨_, hb⟩
          · let α' := P.reflectionPerm α k₂'
            have hα' : α' ∈ Φpos := by
              simpa using hsum 1 (by simp) 0 (by simp) α (by simpa using hα)
                k₂' (by simpa using hk2z) α' (root_eq_add_of_pairing_neg_one t ht hv ha)
            exact ⟨α', hα', β, hβ, by
              rw [hk₃_root, hk1_sub, root_eq_add_of_pairing_neg_one t ht hv ha]; abel⟩
          · have hb' : (t.simplyConnectedRootDatum hv).pairing β
                ((t.simplyConnectedRootDatum hv).reflectionPerm k₂' k₂') = -1 := by
              rw [pairing_refl_self_right t ht hv, hb]
            let β' := P.reflectionPerm β (P.reflectionPerm k₂' k₂')
            have hk2'z : P.reflectionPerm k₂' k₂' ∈ Φzero := by
              change rootLine t ht hv (P.reflectionPerm k₂' k₂') ∈ L₀
              rw [rootLine_reflectionPerm_self]; exact hk2z
            have hβ' : β' ∈ Φpos := by
              simpa using hsum 1 (by simp) 0 (by simp) β (by simpa using hβ)
                (P.reflectionPerm k₂' k₂') (by simpa using hk2'z) β'
                (root_eq_add_of_pairing_neg_one t ht hv hb')
            exact ⟨α, hα, β', hβ', by
              rw [hk₃_root, hk1_sub, root_eq_add_of_pairing_neg_one t ht hv hb',
                P.root_reflectionPerm, P.reflection_apply_self]; abel⟩⟩
    intro k
    exact ⟨fun hk ↦ hD_symm ((mem_union.mp ((hbin.starClosure_eq ▸ starClosure_minimal
      Finset.subset_union_left hS_sc) ((mem_rootLineSystem t ht hv _).mpr ⟨k, rfl⟩))).resolve_left
      fun hk1 ↦ hbin.disjoint_mem _ ⟨hk, hk1⟩), hD_sub k⟩
  have hL0_eq : rootLineImage t ht hv Φzero = L₀ := by
    ext l; rw [mem_rootLineImage]
    refine ⟨fun ⟨_, hk, hmk⟩ ↦ hmk ▸ hk, fun hl ↦ ?_⟩
    obtain ⟨k, hk⟩ := (mem_rootLineSystem t ht hv l).mp ((hbin.mem_iff _).mpr (.inl hl))
    exact ⟨k, by change rootLine t ht hv k ∈ L₀; rw [hk]; exact hl, hk⟩
  have hL1_eq : rootLineImage t ht hv Φpos = L₁ := by
    ext l; rw [mem_rootLineImage]
    refine ⟨fun ⟨k, hk, hmk⟩ ↦ by rw [← hmk]; exact hk.1, fun hl ↦ ?_⟩
    obtain ⟨k, hk⟩ := (mem_rootLineSystem t ht hv l).mp ((hbin.mem_iff _).mpr (.inr hl))
    rcases (hpos_neg_iff k).mpr (by rw [hk]; exact hl) with hp | hn
    · exact ⟨k, hp, hk⟩
    · exact ⟨P.reflectionPerm k k, hn, (rootLine_reflectionPerm_self _ _ _ _).trans hk⟩
  have hne1 : L₁.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hL_ne : (rootLineSystem t ht hv).Nonempty :=
      ⟨rootLine t ht hv ⟨0, TauCeti.DynkinType.numRoots_pos hv⟩,
        (mem_rootLineSystem t ht hv _).mpr ⟨_, rfl⟩⟩
    have hsc0 : IsStarClosed (∅ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))) :=
      (isStarClosed_iff _).mpr ⟨(isLineSystem_iff _).mpr (by simp), by simp⟩
    exact (Finset.nonempty_iff_ne_empty.mp hL_ne) (hbin.starClosure_eq.symm.trans <| by
      rw [h0]; exact Subset.antisymm (starClosure_minimal Subset.rfl hsc0) (subset_starClosure _))
  obtain ⟨l₀, hl₀⟩ := hne1; rw [← hL1_eq, mem_rootLineImage] at hl₀; obtain ⟨k₀, hk₀, _⟩ := hl₀
  exact ⟨Φneg, Φzero, Φpos,
    ⟨hunion, hdisj_nz, hdisj_np, hdisj_zp, fun _ ↦ Iff.rfl, hsum, hzero⟩, ⟨k₀, hk₀⟩, hL0_eq, hL1_eq⟩

/-- Given a binary decomposition `L = L₀ ⊔ L₁` with `RepresentsGraph L₁ (nonOrthGraph L₁)` and a
chosen positive root index `k₀` over `L₁`, there is a unique `3`-grading `(Φneg, Φzero, Φpos)`
inducing `(L₀, L₁)` with `k₀ ∈ Φpos`. -/
theorem existsUnique_isThreeGrading_of_isBinaryDecomp_of_representsGraph
    (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    {L₀ L₁ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))}
    (hbin : IsBinaryDecomp (rootLineSystem t ht hv) L₀ L₁)
    (hrep : RepresentsGraph L₁ (nonOrthGraph L₁))
    {k₀ : Fin t.numRoots} (hk₀ : rootLine t ht hv k₀ ∈ L₁) :
    ∃! g : Set (Fin t.numRoots) × Set (Fin t.numRoots) × Set (Fin t.numRoots),
      IsThreeGrading (t.simplyConnectedRootDatum hv) g.1 g.2.1 g.2.2 ∧
      k₀ ∈ g.2.2 ∧ rootLineImage t ht hv g.2.1 = L₀ ∧ rootLineImage t ht hv g.2.2 = L₁ := by
  classical
  let P := t.simplyConnectedRootDatum hv
  obtain ⟨Φneg, Φzero, Φpos, h3, _, hL0, hL1⟩ :=
    isThreeGrading_of_isBinaryDecomp_of_representsGraph t ht hv hbin hrep
  have hk₀_mem : k₀ ∈ Φpos ∨ k₀ ∈ Φneg := by
    have := hk₀; rw [← hL1, mem_rootLineImage] at this; obtain ⟨k, hk, hmk⟩ := this
    rcases (rootLineSystem_mk_eq_iff t ht hv k₀ k).mp hmk.symm with rfl | heq
    · exact .inl hk
    · exact .inr (by rwa [h3.symm, heq, refl_self_refl t hv k])
  obtain ⟨g₀, hg0, hk0_g0, hg0_L0, hg0_L1⟩ : ∃ g : Set (Fin t.numRoots) ×
      Set (Fin t.numRoots) × Set (Fin t.numRoots), IsThreeGrading P g.1 g.2.1 g.2.2 ∧
      k₀ ∈ g.2.2 ∧ rootLineImage t ht hv g.2.1 = L₀ ∧ rootLineImage t ht hv g.2.2 = L₁ := by
    rcases hk₀_mem with h | h
    · exact ⟨(Φneg, Φzero, Φpos), h3, h, hL0, hL1⟩
    · refine ⟨(Φpos, Φzero, Φneg), h3.swap, h, hL0, ?_⟩
      ext l; simp only [mem_rootLineImage]
      refine ⟨fun ⟨k, hk, hkl⟩ ↦ hkl ▸ hL1 ▸ (mem_rootLineImage t ht hv Φpos _).mpr
        ⟨P.reflectionPerm k k, (h3.symm k).mp hk, rootLine_reflectionPerm_self _ _ _ _⟩,
        fun hl ↦ ?_⟩
      rw [← hL1, mem_rootLineImage] at hl; obtain ⟨k, hk, rfl⟩ := hl
      exact ⟨P.reflectionPerm k k, (h3.pos_iff_neg k).mp hk, rootLine_reflectionPerm_self _ _ _ _⟩
  refine ⟨g₀, ⟨hg0, hk0_g0, hg0_L0, hg0_L1⟩, fun g' ⟨hg', hk0', hg'0, hg'1⟩ ↦ ?_⟩
  have hzero_eq {g : Set (Fin t.numRoots) × Set (Fin t.numRoots) × Set (Fin t.numRoots)}
      (hg : IsThreeGrading P g.1 g.2.1 g.2.2) (h0 : rootLineImage t ht hv g.2.1 = L₀) :
      g.2.1 = {k | rootLine t ht hv k ∈ L₀} := by
    ext k; refine ⟨fun hk ↦ h0 ▸ (mem_rootLineImage t ht hv _ _).mpr ⟨k, hk, rfl⟩, fun hk ↦ ?_⟩
    rw [Set.mem_ofPred_eq, ← h0, mem_rootLineImage] at hk; obtain ⟨k', hk', hmk⟩ := hk
    rcases (rootLineSystem_mk_eq_iff t ht hv k k').mp hmk.symm with rfl | heq
    · exact hk'
    · rw [heq]; exact P.isSymmetricSet_iff.mp hg.zero_isSymmetricSet hk'
  have hconn := nonOrthGraph_connected_of_starClosure_eq t ht hv hbin.starClosure_eq
  have hpos_nonneg {g : Set (Fin t.numRoots) × Set (Fin t.numRoots) × Set (Fin t.numRoots)}
      (hg : IsThreeGrading P g.1 g.2.1 g.2.2) {i j} (hi : i ∈ g.2.2) (hj : j ∈ g.2.2)
      (hne : i ≠ j) : 0 ≤ P.pairing i j :=
    (isBinaryDecomp_of_isThreeGrading t ht hv hg ⟨i, hi⟩).2.2.2.1 i hi j hj hne
  let Agree (x : L₁) : Prop := ∀ k, rootLine t ht hv k = x.1 → (k ∈ g'.2.2 ↔ k ∈ g₀.2.2)
  have hstep : ∀ {x y : L₁}, (nonOrthGraph L₁).Adj x y → Agree x → Agree y := by
    intro x y hadj hx k hky
    obtain ⟨hne_sub, hno⟩ := (nonOrthGraph_adj L₁ x y).mp hadj
    obtain ⟨kx, hkx_mem, hkx_mk⟩ := (mem_rootLineImage t ht hv g₀.2.2 x.1).mp (hg0_L1 ▸ x.2)
    have hkx' : kx ∈ g'.2.2 := (hx kx hkx_mk).mpr hkx_mem
    have hne_xy : x.1 ≠ y.1 := fun h ↦ hne_sub (Subtype.ext h)
    have hcos : lineCosine x.1 y.1 = 1 / 2 :=
      ((isLineSystem_rootLineSystem t ht hv).subset
        (hbin.union_eq ▸ Finset.subset_union_right)).cosine_eq_zero_or_half x.2 y.2
        hne_xy |>.resolve_left hno
    have hmatch {g : Set (Fin t.numRoots) × Set (Fin t.numRoots) × Set (Fin t.numRoots)}
        (hg : IsThreeGrading P g.1 g.2.1 g.2.2) (hg1 : rootLineImage t ht hv g.2.2 = L₁)
        (hkxg : kx ∈ g.2.2) {m} (hm : rootLine t ht hv m = y.1) :
        m ∈ g.2.2 ↔ 0 ≤ P.pairing kx m := by
      have hm_mem : m ∈ g.2.2 ∨ P.reflectionPerm m m ∈ g.2.2 := by
        have hy1 : y.1 ∈ rootLineImage t ht hv g.2.2 := hg1 ▸ y.2
        rw [mem_rootLineImage] at hy1; obtain ⟨m', hm', hmm'⟩ := hy1
        rcases (rootLineSystem_mk_eq_iff t ht hv m m').mp (hm.trans hmm'.symm) with rfl | heq
        · exact .inl hm'
        · exact .inr (by rwa [heq, refl_self_refl t hv m'])
      have hne_km : kx ≠ m := fun h ↦ hne_xy (by rw [← hkx_mk, ← hm, h])
      have hne_km' : kx ≠ P.reflectionPerm m m := fun h ↦ hne_xy (by
        rw [← hkx_mk, h, rootLine_reflectionPerm_self, hm])
      have habs : |P.pairing kx m| = 1 := by
        have hlc := hcos; rw [← hkx_mk, ← hm, lineCosine_rootLine] at hlc
        exact_mod_cast (by linarith : |((P.pairing kx m : ℤ) : ℝ)| = 1)
      have hneg_p : P.pairing kx (P.reflectionPerm m m) = -P.pairing kx m :=
        pairing_refl_self_right t ht hv kx m
      rcases hm_mem with h | h
      · exact ⟨fun _ ↦ hpos_nonneg hg hkxg h hne_km, fun _ ↦ h⟩
      · have hp1 : 0 ≤ P.pairing kx (P.reflectionPerm m m) := hpos_nonneg hg hkxg h hne_km'
        exact ⟨fun h' ↦ absurd h
            (Set.disjoint_left.mp hg.disjoint_neg_pos (hg.pos_iff_neg m |>.mp h')),
          fun hp0 ↦ by rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with h1 | h1 <;>
            [rw [hneg_p, h1] at hp1; rw [h1] at hp0] <;> norm_num at *⟩
    rw [hmatch hg' hg'1 hkx' hky, hmatch hg0 hg0_L1 hkx_mem hky]
  have hag0 : Agree ⟨rootLine t ht hv k₀, hk₀⟩ := fun k hk ↦ by
    rcases (rootLineSystem_mk_eq_iff t ht hv k k₀).mp hk with rfl | heq
    · exact iff_of_true hk0' hk0_g0
    · have h1 : k ∉ g'.2.2 := fun h ↦ Set.disjoint_left.mp hg'.disjoint_neg_pos
        ((hg'.symm k).mpr (by rwa [heq, refl_self_refl t hv k₀])) h
      have h2 : k ∉ g₀.2.2 := fun h ↦ Set.disjoint_left.mp hg0.disjoint_neg_pos
        ((hg0.symm k).mpr (by rwa [heq, refl_self_refl t hv k₀])) h
      exact iff_of_false h1 h2
  have hwalk : ∀ {a b : L₁}, (nonOrthGraph L₁).Walk a b → Agree a → Agree b := by
    intro a b w ha; induction w with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hstep hadj ha)
  have hagree : ∀ y : L₁, Agree y := fun y ↦ by
    obtain ⟨w⟩ := hconn ⟨rootLine t ht hv k₀, hk₀⟩ y; exact hwalk w hag0
  have hpos_eq : g'.2.2 = g₀.2.2 := by
    ext k; refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · exact (hagree ⟨_, hg'1 ▸ (mem_rootLineImage t ht hv _ _).mpr ⟨k, hk, rfl⟩⟩ k rfl).mp hk
    · exact (hagree ⟨_, hg0_L1 ▸ (mem_rootLineImage t ht hv _ _).mpr ⟨k, hk, rfl⟩⟩ k rfl).mpr hk
  have hneg_eq : g'.1 = g₀.1 := by ext k; rw [hg'.symm k, hg0.symm k, hpos_eq]
  exact Prod.ext hneg_eq (Prod.ext (by rw [hzero_eq hg' hg'0, hzero_eq hg0 hg0_L0]) hpos_eq)

/-- Equivalence between `3`-gradings of a valid simply-laced root system and binary
decompositions whose star-free part satisfies `RepresentsGraph L₁ (nonOrthGraph L₁)`. -/
theorem binaryDecomp_iff_exists_isThreeGrading (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (L₀ L₁ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))) :
    (IsBinaryDecomp (rootLineSystem t ht hv) L₀ L₁ ∧ RepresentsGraph L₁ (nonOrthGraph L₁)) ↔
      ∃ Φneg Φzero Φpos,
        IsThreeGrading (t.simplyConnectedRootDatum hv) Φneg Φzero Φpos ∧
        Φpos.Nonempty ∧ rootLineImage t ht hv Φzero = L₀ ∧ rootLineImage t ht hv Φpos = L₁ := by
  refine ⟨fun ⟨hbin, hrep⟩ ↦ isThreeGrading_of_isBinaryDecomp_of_representsGraph t ht hv hbin hrep,
    fun ⟨Φneg, Φzero, Φpos, h3, hne, h0, h1⟩ ↦ ?_⟩
  subst h0; subst h1
  have hfw := isBinaryDecomp_of_isThreeGrading t ht hv h3 hne; exact ⟨hfw.1, hfw.2.2.2.2⟩

end BinaryDecompositions

end Papers.arxiv_2012_03933
