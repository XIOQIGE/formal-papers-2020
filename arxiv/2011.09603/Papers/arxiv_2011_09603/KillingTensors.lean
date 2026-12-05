module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Sharafutdinov, "Killing tensor
   fields of third rank on a two-dimensional Riemannian torus", arXiv:2011.09603v1,
   https://arxiv.org/abs/2011.09603. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Symmetric Covariant Tensor Fields and Killing Tensors

This module formalizes smooth symmetric covariant tensor fields, their symmetrized tensor product,
the Levi-Civita inner derivative, Killing tensor fields, and irreducibility on smooth Riemannian
manifolds (`arXiv:2011.09603v1`, Section 1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_09603.SymmetricTensorField`: smooth symmetric covariant tensor fields of
  arbitrary rank `m` on a smooth manifold, with polarization extensionality `ext_diag`.
* `Papers.arxiv_2011_09603.symmMul`: the symmetrized tensor product `σ(f ⊗ h)` and its algebra
  properties, together with `symmCubeOneForm`.
* `Papers.arxiv_2011_09603.oneFormOfVectorField`,
  `Papers.arxiv_2011_09603.metricSymmetricTensor`: the metrically dual `1`-form of a smooth
  vector field and the Riemannian metric tensor packaged as a rank-`2` symmetric tensor field.
* `Papers.arxiv_2011_09603.innerDeriv`: the inner derivative `d = σ ∇` induced by the
  Levi-Civita connection, together with its diagonal formula `innerDeriv_diag` and graded Leibniz
  rule `innerDeriv_symmMul`.
* `Papers.arxiv_2011_09603.IsKillingTensor`,
  `Papers.arxiv_2011_09603.IsDecomposableKillingSum`,
  `Papers.arxiv_2011_09603.IsIrreducibleKillingTensor`: Killing tensor fields (`d f = 0`),
  musical equivalence with Killing vector fields (`isKillingTensor_oneFormOfVectorField_iff`),
  the Killing property of the metric tensor (`isKillingTensor_metricSymmetricTensor`), product
  closure, and irreducibility.

## Source correspondence

* Section 1 and Eq. (1.1): `SymmetricTensorField`, `symmMul`, `innerDeriv`,
  `innerDeriv_symmMul`, `IsKillingTensor`, `isKillingTensor_oneFormOfVectorField_iff`,
  `isKillingTensor_metricSymmetricTensor`, `IsDecomposableKillingSum`,
  `IsIrreducibleKillingTensor`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Manifold Module Set TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2011_09603

/-! ### Part 1: Symmetric covariant tensor fields and polarization -/

section GeneralManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Polarization of a continuous `m`-multilinear map into `ℝ`: if `L` is symmetric under all
permutations of `Fin m` and vanishes on the diagonal `fun _ ↦ v` for every `v`, then `L = 0`. -/
private theorem continuousMultilinearMap_eq_zero_of_symm_of_diag_eq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ V) ℝ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → V), L (v ∘ σ) = L v)
    (hdiag : ∀ w : V, L (fun _ ↦ w) = 0) :
    L = 0 := by
  ext v
  let diagL : V →L[ℝ] (Fin m → V) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ V
  let Q : V → ℝ := fun w ↦ L (diagL w)
  have hQ0 : Q = 0 := funext hdiag
  have hQ_iter : iteratedFDeriv ℝ m Q 0 v = (Nat.factorial m : ℝ) • L v := by
    have hL_iter : iteratedFDeriv ℝ m (L : (Fin m → V) → ℝ) 0 = L.iteratedFDeriv m 0 :=
      congrFun (L.iteratedFDeriv_eq m) 0
    have hQ_comp : Q = (L : (Fin m → V) → ℝ) ∘ diagL := rfl
    rw [hQ_comp, diagL.iteratedFDeriv_comp_right L.contDiff 0 le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, hL_iter]
    simp only [ContinuousMultilinearMap.iteratedFDeriv, _root_.sum_apply,
      ContinuousMultilinearMap.iteratedFDerivComponent_apply]
    trans ∑ _e : Fin m ↪ Fin m, L v
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective e e.injective.bijective_of_finite
      have hrange : ∀ i : Fin m, i ∈ Set.range e := fun i ↦ σ.surjective i
      trans L (v ∘ σ.symm)
      · congr 1
        ext i
        split_ifs with hi
        · simp only [diagL, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply,
            Function.comp_apply]
          congr 1
          apply σ.injective
          rw [σ.apply_symm_apply]
          simp only [σ, Equiv.ofBijective_apply]
          have h1 := congrArg Subtype.val
            ((@Function.Embedding.toEquivRange _ _ _
              (fun _ _ ↦ Classical.propDecidable _) e).apply_symm_apply ⟨i, hi⟩)
          simpa only [Function.Embedding.toEquivRange_apply] using h1
        · exact (hi (hrange i)).elim
      · exact hsymm σ.symm v
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        Nat.descFactorial_self, Nat.cast_smul_eq_nsmul ℝ]
  have hQ_zero : iteratedFDeriv ℝ m Q 0 v = 0 := by rw [hQ0]; simp
  rw [hQ_zero] at hQ_iter
  exact (smul_eq_zero.mp hQ_iter.symm).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- A smooth symmetric covariant tensor field of rank `m` on a smooth manifold `M`: a family of
symmetric continuous `m`-multilinear forms on `T_x M` whose evaluations on smooth vector fields
are smooth scalar functions on `M`. -/
structure SymmetricTensorField (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (m : ℕ) where
  /-- Pointwise continuous `m`-multilinear form on the tangent space `T_x M`. -/
  toFun : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) ℝ
  /-- Symmetry under arbitrary permutations of the `m` tangent-vector arguments. -/
  isSymm : ∀ (x : M) (σ : Equiv.Perm (Fin m)) (v : Fin m → TangentSpace I x),
    toFun x (v ∘ σ) = toFun x v
  /-- Smoothness when evaluated on any tuple of smooth vector fields on `M`. -/
  contMDiff_eval : ∀ Y : Fin m → Π x : M, TangentSpace I x,
    (∀ i, CMDiff ∞ (T% (Y i))) → ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ toFun x (fun i ↦ Y i x))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

instance {m : ℕ} : DFunLike (SymmetricTensorField I M m) M
    (fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) ℝ) where
  coe := SymmetricTensorField.toFun
  coe_injective := fun f g h ↦ by cases f; cases g; congr

@[simp]
theorem SymmetricTensorField.toFun_eq_coe {m : ℕ} (f : SymmetricTensorField I M m) :
    f.toFun = f := by rfl

@[ext]
theorem SymmetricTensorField.ext {m : ℕ} {f g : SymmetricTensorField I M m}
    (h : ∀ (x : M) (v : Fin m → TangentSpace I x), f x v = g x v) : f = g :=
  DFunLike.ext f g fun x ↦ ContinuousMultilinearMap.ext (h x)

/-- Symmetry of a `SymmetricTensorField` applied through `DFunLike` coercion. -/
theorem SymmetricTensorField.map_comp_perm {m : ℕ} (f : SymmetricTensorField I M m)
    (x : M) (σ : Equiv.Perm (Fin m)) (v : Fin m → TangentSpace I x) :
    f x (v ∘ σ) = f x v :=
  f.isSymm x σ v

instance {m : ℕ} : Zero (SymmetricTensorField I M m) where
  zero :=
    { toFun := fun _ ↦ 0
      isSymm := fun _ _ _ ↦ rfl
      contMDiff_eval := fun _ _ ↦ contMDiff_const }

instance {m : ℕ} : Add (SymmetricTensorField I M m) where
  add f g :=
    { toFun := fun x ↦ f x + g x
      isSymm := fun x σ v ↦ by
        simp only [_root_.add_apply, f.map_comp_perm, g.map_comp_perm]
      contMDiff_eval := fun Y hY ↦ (f.contMDiff_eval Y hY).add (g.contMDiff_eval Y hY) }

instance {m : ℕ} : Neg (SymmetricTensorField I M m) where
  neg f :=
    { toFun := fun x ↦ -f x
      isSymm := fun x σ v ↦ by
        simp only [_root_.neg_apply, f.map_comp_perm]
      contMDiff_eval := fun Y hY ↦ (f.contMDiff_eval Y hY).neg }

instance {m : ℕ} : Sub (SymmetricTensorField I M m) where
  sub f g :=
    { toFun := fun x ↦ f x - g x
      isSymm := fun x σ v ↦ by
        simp only [_root_.sub_apply, f.map_comp_perm, g.map_comp_perm]
      contMDiff_eval := fun Y hY ↦ (f.contMDiff_eval Y hY).sub (g.contMDiff_eval Y hY) }

instance {m : ℕ} : SMul ℝ (SymmetricTensorField I M m) where
  smul c f :=
    { toFun := fun x ↦ c • f x
      isSymm := fun x σ v ↦ by
        simp only [_root_.smul_apply, f.map_comp_perm]
      contMDiff_eval := fun Y hY ↦ contMDiff_const.mul (f.contMDiff_eval Y hY) }

instance {m : ℕ} : SMul ℕ (SymmetricTensorField I M m) where
  smul n f := (n : ℝ) • f

instance {m : ℕ} : SMul ℤ (SymmetricTensorField I M m) where
  smul n f := (n : ℝ) • f

@[simp]
theorem SymmetricTensorField.zero_apply {m : ℕ} (x : M) :
    (0 : SymmetricTensorField I M m) x = 0 := by rfl

@[simp]
theorem SymmetricTensorField.add_apply {m : ℕ} (f g : SymmetricTensorField I M m) (x : M) :
    (f + g) x = f x + g x := by rfl

@[simp]
theorem SymmetricTensorField.neg_apply {m : ℕ} (f : SymmetricTensorField I M m) (x : M) :
    (-f) x = -f x := by rfl

@[simp]
theorem SymmetricTensorField.sub_apply {m : ℕ} (f g : SymmetricTensorField I M m) (x : M) :
    (f - g) x = f x - g x := by rfl

@[simp]
theorem SymmetricTensorField.smul_apply {m : ℕ} (c : ℝ) (f : SymmetricTensorField I M m) (x : M) :
    (c • f) x = c • f x := by rfl

instance {m : ℕ} : AddCommGroup (SymmetricTensorField I M m) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ funext fun x ↦ Nat.cast_smul_eq_nsmul ℝ n (f x))
    (fun f n ↦ funext fun x ↦ Int.cast_smul_eq_zsmul ℝ n (f x))

instance {m : ℕ} : Module ℝ (SymmetricTensorField I M m) where
  one_smul f := DFunLike.ext _ _ fun x ↦ one_smul ℝ (f x)
  mul_smul a b f := DFunLike.ext _ _ fun x ↦ mul_smul a b (f x)
  smul_zero a := DFunLike.ext _ _ fun _ ↦ smul_zero a
  smul_add a f g := DFunLike.ext _ _ fun x ↦ smul_add a (f x) (g x)
  add_smul a b f := DFunLike.ext _ _ fun x ↦ add_smul a b (f x)
  zero_smul f := DFunLike.ext _ _ fun x ↦ zero_smul ℝ (f x)

/-- **Polarization extensionality**: two symmetric covariant tensor fields of rank `m` are equal
if and only if they agree on repeated tangent vectors `(v, ..., v)` at every point `x : M`. -/
theorem SymmetricTensorField.ext_diag {m : ℕ} {f h : SymmetricTensorField I M m} :
    f = h ↔ ∀ (x : M) (v : TangentSpace I x), f x (fun _ ↦ v) = h x (fun _ ↦ v) := by
  refine ⟨fun hfh x v ↦ by rw [hfh], fun hdiag ↦ ?_⟩
  apply sub_eq_zero.mp
  ext x v
  set e := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
    ((f - h) x).compContinuousLinearMap fun _ ↦ e.symm.toContinuousLinearMap
  have hL : L = 0 := continuousMultilinearMap_eq_zero_of_symm_of_diag_eq_zero L
    (fun σ w ↦ by
      simp only [L, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      exact (f - h).map_comp_perm x σ (fun i ↦ e.symm (w i)))
    (fun w ↦ by
      simp only [L, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        SymmetricTensorField.sub_apply, _root_.sub_apply, sub_eq_zero]
      exact hdiag x (e.symm w))
  have hv : ((f - h) x) v = L (fun i ↦ e (v i)) := by
    simp [L]
  rw [hv, hL, _root_.zero_apply, SymmetricTensorField.zero_apply, _root_.zero_apply]

/-! ### Symmetrized tensor product `symmMul` -/

section SymmMul

private theorem fin_natAdd_ne_castAdd {m k : ℕ} (j : Fin k) (i : Fin m) :
    Fin.natAdd m j ≠ Fin.castAdd k i := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

private theorem fin_castAdd_ne_natAdd {m k : ℕ} (i : Fin m) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd m j :=
  (fin_natAdd_ne_castAdd j i).symm

/-- Unsymmetrized pointwise tensor product of continuous multilinear maps on `T_x M`. -/
private def tensorProdMultilinear {m k : ℕ} {x : M}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) ℝ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace I x) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (m + k) ↦ TangentSpace I x) ℝ :=
  let Mlin : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + k) ↦ TangentSpace I x) ℝ :=
    { toFun := fun v ↦ A (fun i ↦ v (Fin.castAdd k i)) * B (fun j ↦ v (Fin.natAdd m j))
      map_update_add' := fun v idx u w ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · have hA (t : TangentSpace I x) :
              (fun i' ↦ Function.update v (Fin.castAdd k i) t (Fin.castAdd k i')) =
                Function.update (fun i' ↦ v (Fin.castAdd k i')) i t := by
            ext i'
            by_cases h : i' = i
            · subst h; simp
            · rw [Function.update_of_ne ((Fin.castAdd_injective m k).ne h),
                Function.update_of_ne h]
          have hB (t : TangentSpace I x) :
              (fun j' ↦ Function.update v (Fin.castAdd k i) t (Fin.natAdd m j')) =
                fun j' ↦ v (Fin.natAdd m j') := by
            ext j'; exact Function.update_of_ne (fin_natAdd_ne_castAdd j' i) _ _
          rw [hA (u + w), hA u, hA w, hB (u + w), hB u, hB w, A.map_update_add, add_mul]
        · have hB (t : TangentSpace I x) :
              (fun j' ↦ Function.update v (Fin.natAdd m j) t (Fin.natAdd m j')) =
                Function.update (fun j' ↦ v (Fin.natAdd m j')) j t := by
            ext j'
            by_cases h : j' = j
            · subst h; simp
            · rw [Function.update_of_ne ((Fin.natAdd_injective k m).ne h),
                Function.update_of_ne h]
          have hA (t : TangentSpace I x) :
              (fun i' ↦ Function.update v (Fin.natAdd m j) t (Fin.castAdd k i')) =
                fun i' ↦ v (Fin.castAdd k i') := by
            ext i'; exact Function.update_of_ne (fin_castAdd_ne_natAdd i' j) _ _
          rw [hA (u + w), hA u, hA w, hB (u + w), hB u, hB w, B.map_update_add, mul_add]
      map_update_smul' := fun v idx c u ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · have hA (t : TangentSpace I x) :
              (fun i' ↦ Function.update v (Fin.castAdd k i) t (Fin.castAdd k i')) =
                Function.update (fun i' ↦ v (Fin.castAdd k i')) i t := by
            ext i'
            by_cases h : i' = i
            · subst h; simp
            · rw [Function.update_of_ne ((Fin.castAdd_injective m k).ne h),
                Function.update_of_ne h]
          have hB (t : TangentSpace I x) :
              (fun j' ↦ Function.update v (Fin.castAdd k i) t (Fin.natAdd m j')) =
                fun j' ↦ v (Fin.natAdd m j') := by
            ext j'; exact Function.update_of_ne (fin_natAdd_ne_castAdd j' i) _ _
          rw [hA (c • u), hA u, hB (c • u), hB u, A.map_update_smul, RingHom.id_apply,
            smul_eq_mul, smul_eq_mul, mul_assoc]
        · have hB (t : TangentSpace I x) :
              (fun j' ↦ Function.update v (Fin.natAdd m j) t (Fin.natAdd m j')) =
                Function.update (fun j' ↦ v (Fin.natAdd m j')) j t := by
            ext j'
            by_cases h : j' = j
            · subst h; simp
            · rw [Function.update_of_ne ((Fin.natAdd_injective k m).ne h),
                Function.update_of_ne h]
          have hA (t : TangentSpace I x) :
              (fun i' ↦ Function.update v (Fin.natAdd m j) t (Fin.castAdd k i')) =
                fun i' ↦ v (Fin.castAdd k i') := by
            ext i'; exact Function.update_of_ne (fin_castAdd_ne_natAdd i' j) _ _
          rw [hA (c • u), hA u, hB (c • u), hB u, B.map_update_smul, RingHom.id_apply,
            smul_eq_mul, smul_eq_mul, mul_left_comm] }
  { Mlin with
    cont := (A.cont.comp (continuous_pi fun i ↦ continuous_apply (Fin.castAdd k i))).mul
      (B.cont.comp (continuous_pi fun j ↦ continuous_apply (Fin.natAdd m j))) }

omit [IsManifold I ∞ M] in
@[simp]
private theorem tensorProdMultilinear_apply {m k : ℕ} {x : M}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) ℝ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace I x) ℝ)
    (v : Fin (m + k) → TangentSpace I x) :
    tensorProdMultilinear A B v =
      A (fun i ↦ v (Fin.castAdd k i)) * B (fun j ↦ v (Fin.natAdd m j)) := rfl

/-- Symmetrization of a continuous `n`-multilinear form over all permutations in
`Equiv.Perm (Fin n)`, normalized by `(n!)⁻¹`. -/
private def symmetrizeMultilinear {n : ℕ} {x : M}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ TangentSpace I x) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ TangentSpace I x) ℝ :=
  (Nat.factorial n : ℝ)⁻¹ • ∑ τ : Equiv.Perm (Fin n), A.domDomCongr τ

omit [IsManifold I ∞ M] in
@[simp]
private theorem symmetrizeMultilinear_apply {n : ℕ} {x : M}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ TangentSpace I x) ℝ)
    (v : Fin n → TangentSpace I x) :
    symmetrizeMultilinear A v =
      (Nat.factorial n : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin n), A (v ∘ τ) := by
  simp [symmetrizeMultilinear, ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def]

omit [IsManifold I ∞ M] in
private theorem symmetrizeMultilinear_isSymm {n : ℕ} {x : M}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ TangentSpace I x) ℝ)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → TangentSpace I x) :
    symmetrizeMultilinear A (v ∘ σ) = symmetrizeMultilinear A v := by
  simp only [symmetrizeMultilinear_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin n) ↦ A (v ∘ τ))

/-- The symmetrized tensor product `f h = σ(f ⊗ h)` of smooth symmetric covariant tensor fields
of ranks `m` and `k`, producing a smooth symmetric covariant tensor field of rank `m + k`. -/
def symmMul {m k : ℕ} (f : SymmetricTensorField I M m) (h : SymmetricTensorField I M k) :
    SymmetricTensorField I M (m + k) where
  toFun x := symmetrizeMultilinear (tensorProdMultilinear (f x) (h x))
  isSymm x σ v := symmetrizeMultilinear_isSymm _ σ v
  contMDiff_eval Y hY := by
    have hfun : (fun x ↦ symmetrizeMultilinear (tensorProdMultilinear (f x) (h x))
        (fun i ↦ Y i x)) =
        fun x ↦ (Nat.factorial (m + k) : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin (m + k)),
          f x (fun i ↦ Y (τ (Fin.castAdd k i)) x) *
            h x (fun j ↦ Y (τ (Fin.natAdd m j)) x) := by
      ext x
      simp [symmetrizeMultilinear_apply, tensorProdMultilinear_apply, Function.comp_def]
    rw [hfun]
    refine contMDiff_const.mul (ContMDiff.sum fun τ _ ↦ ?_)
    exact (f.contMDiff_eval (fun i ↦ Y (τ (Fin.castAdd k i))) (fun i ↦ hY _)).mul
      (h.contMDiff_eval (fun j ↦ Y (τ (Fin.natAdd m j))) (fun j ↦ hY _))

/-- Pointwise evaluation of `symmMul` as an average over `Equiv.Perm (Fin (m + k))`. -/
theorem symmMul_apply {m k : ℕ} (f : SymmetricTensorField I M m) (h : SymmetricTensorField I M k)
    (x : M) (v : Fin (m + k) → TangentSpace I x) :
    symmMul f h x v = (Nat.factorial (m + k) : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin (m + k)),
      f x (fun i ↦ v (τ (Fin.castAdd k i))) * h x (fun j ↦ v (τ (Fin.natAdd m j))) := by
  change symmetrizeMultilinear (tensorProdMultilinear (f x) (h x)) v = _
  simp [symmetrizeMultilinear_apply, tensorProdMultilinear_apply, Function.comp_def]

/-- Diagonal evaluation of the symmetrized tensor product:
`(f h)_x(v, ..., v) = f_x(v) * h_x(v)`. -/
@[simp]
theorem symmMul_diag {m k : ℕ} (f : SymmetricTensorField I M m) (h : SymmetricTensorField I M k)
    (x : M) (v : TangentSpace I x) :
    symmMul f h x (fun _ ↦ v) = f x (fun _ ↦ v) * h x (fun _ ↦ v) := by
  rw [symmMul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k)))]

@[simp]
theorem zero_symmMul {m k : ℕ} (h : SymmetricTensorField I M k) :
    symmMul (0 : SymmetricTensorField I M m) h = 0 :=
  SymmetricTensorField.ext_diag.mpr fun x v ↦ by simp

@[simp]
theorem symmMul_zero {m k : ℕ} (f : SymmetricTensorField I M m) :
    symmMul f (0 : SymmetricTensorField I M k) = 0 :=
  SymmetricTensorField.ext_diag.mpr fun x v ↦ by simp

theorem add_symmMul {m k : ℕ} (f₁ f₂ : SymmetricTensorField I M m)
    (h : SymmetricTensorField I M k) :
    symmMul (f₁ + f₂) h = symmMul f₁ h + symmMul f₂ h :=
  SymmetricTensorField.ext_diag.mpr fun x v ↦ by simp [add_mul]

theorem symmMul_add {m k : ℕ} (f : SymmetricTensorField I M m)
    (h₁ h₂ : SymmetricTensorField I M k) :
    symmMul f (h₁ + h₂) = symmMul f h₁ + symmMul f h₂ :=
  SymmetricTensorField.ext_diag.mpr fun x v ↦ by simp [mul_add]

theorem smul_symmMul {m k : ℕ} (c : ℝ) (f : SymmetricTensorField I M m)
    (h : SymmetricTensorField I M k) :
    symmMul (c • f) h = c • symmMul f h :=
  SymmetricTensorField.ext_diag.mpr fun x v ↦ by simp [mul_assoc]

theorem symmMul_smul {m k : ℕ} (c : ℝ) (f : SymmetricTensorField I M m)
    (h : SymmetricTensorField I M k) :
    symmMul f (c • h) = c • symmMul f h :=
  SymmetricTensorField.ext_diag.mpr fun x v ↦ by simp [mul_left_comm]

/-- Reindexing of `SymmetricTensorField` along an equality of ranks. -/
def SymmetricTensorField.castRank {m n : ℕ} (hmn : m = n) (f : SymmetricTensorField I M m) :
    SymmetricTensorField I M n where
  toFun x := (f x).domDomCongr (finCongr hmn)
  isSymm x σ v := by
    subst hmn
    exact f.map_comp_perm x σ v
  contMDiff_eval Y hY := by
    subst hmn
    exact f.contMDiff_eval Y hY

@[simp]
theorem SymmetricTensorField.castRank_diag {m n : ℕ} (hmn : m = n)
    (f : SymmetricTensorField I M m) (x : M) (v : TangentSpace I x) :
    (f.castRank hmn) x (fun _ ↦ v) = f x (fun _ ↦ v) := by
  subst hmn; rfl

/-- Graded commutativity of `symmMul` up to `Nat.add_comm`. -/
theorem symmMul_comm {m k : ℕ} (f : SymmetricTensorField I M m) (h : SymmetricTensorField I M k) :
    symmMul f h = (symmMul h f).castRank (Nat.add_comm k m) :=
  SymmetricTensorField.ext_diag.mpr fun x v ↦ by simp [mul_comm]

/-- Associativity of `symmMul` up to `Nat.add_assoc`. -/
theorem symmMul_assoc {m k l : ℕ} (f : SymmetricTensorField I M m)
    (g : SymmetricTensorField I M k) (h : SymmetricTensorField I M l) :
    symmMul (symmMul f g) h = (symmMul f (symmMul g h)).castRank (Nat.add_assoc m k l).symm :=
  SymmetricTensorField.ext_diag.mpr fun x v ↦ by simp [mul_assoc]

/-- Symmetrized cube `α³ = α ⊙ α ⊙ α` of a rank-`1` symmetric tensor field, producing a reducible
rank-`3` symmetric tensor field. -/
def symmCubeOneForm (α : SymmetricTensorField I M 1) : SymmetricTensorField I M 3 :=
  symmMul (symmMul α α) α

@[simp]
theorem symmCubeOneForm_diag (α : SymmetricTensorField I M 1) (x : M) (v : TangentSpace I x) :
    symmCubeOneForm α x (fun _ ↦ v) = (α x (fun _ ↦ v)) ^ 3 := by
  change symmMul (symmMul α α) α x (fun _ ↦ v) = _
  rw [symmMul_diag, symmMul_diag]
  ring

theorem symmCubeOneForm_ne_zero {α : SymmetricTensorField I M 1} (hα : α ≠ 0) :
    symmCubeOneForm α ≠ 0 := by
  intro h0
  apply hα
  refine SymmetricTensorField.ext_diag.mpr fun x v ↦ ?_
  have hx := congrArg (fun T : SymmetricTensorField I M 3 ↦ T x (fun _ ↦ v)) h0
  simp only [symmCubeOneForm_diag, SymmetricTensorField.zero_apply, _root_.zero_apply,
    pow_three] at hx
  rcases mul_eq_zero.mp hx with h | h
  · exact h
  · exact (mul_eq_zero.mp h).elim id id

end SymmMul

/-! ### Metric `1`-forms and the Riemannian metric tensor -/

section MetricTensors

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The covariant `1`-form `v ↦ ⟪X x, v⟫` metrically dual to a smooth vector field `X`, packaged
as a `SymmetricTensorField` of rank `1`. -/
def oneFormOfVectorField (X : Π x : M, TangentSpace I x) (hX : CMDiff ∞ (T% X)) :
    SymmetricTensorField I M 1 where
  toFun x := (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 1) ℝ).compContinuousLinearMap
    fun _ ↦ innerSL ℝ (X x)
  isSymm x σ v := by
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ; rfl
  contMDiff_eval Y hY := by
    have hfun : (fun x ↦ ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 1) ℝ).compContinuousLinearMap
        fun _ ↦ innerSL ℝ (X x)) (fun i ↦ Y i x)) =
        fun x ↦ inner ℝ (X x) (Y 0 x) := by
      ext x
      simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [hfun]
    exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      hX (hY 0)

@[simp]
theorem oneFormOfVectorField_apply (X : Π x : M, TangentSpace I x) (hX : CMDiff ∞ (T% X))
    (x : M) (v : Fin 1 → TangentSpace I x) :
    oneFormOfVectorField X hX x v = inner ℝ (X x) (v 0) := by
  change ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 1) ℝ).compContinuousLinearMap
    fun _ ↦ innerSL ℝ (X x)) v = _
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- A smooth vector field `X` is non-zero if and only if its metrically dual rank-`1` symmetric
tensor field is non-zero. -/
theorem oneFormOfVectorField_ne_zero_iff {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    oneFormOfVectorField X hX ≠ 0 ↔ X ≠ 0 := by
  refine not_iff_not.mpr ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · ext x
    have hx := congrArg (fun T : SymmetricTensorField I M 1 ↦ T x (fun _ ↦ X x)) h0
    simpa [inner_self_eq_zero] using hx
  · subst h0
    ext x v
    simp

/-- The Riemannian metric tensor `g` packaged as a smooth symmetric covariant tensor field of
rank `2`. -/
def metricSymmetricTensor : SymmetricTensorField I M 2 where
  toFun x :=
    let Mlin : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ TangentSpace I x) ℝ :=
      { toFun := fun v ↦ inner ℝ (v 0) (v 1)
        map_update_add' := fun v idx u w ↦ by
          fin_cases idx
          · simp [inner_add_left]
          · simp [inner_add_right]
        map_update_smul' := fun v idx c u ↦ by
          fin_cases idx
          · simp [real_inner_smul_left]
          · simp [real_inner_smul_right] }
    { Mlin with cont := (continuous_apply 0).inner (continuous_apply 1) }
  isSymm x σ v := by
    change inner ℝ (v (σ 0)) (v (σ 1)) = inner ℝ (v 0) (v 1)
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    generalize h0 : σ 0 = a
    generalize h1 : σ 1 = b
    rw [h0, h1] at h01
    fin_cases a <;> fin_cases b
    · exact (h01 rfl).elim
    · rfl
    · exact real_inner_comm (v 0) (v 1)
    · exact (h01 rfl).elim
  contMDiff_eval Y hY :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      (hY 0) (hY 1)

@[simp]
theorem metricSymmetricTensor_apply (x : M) (v : Fin 2 → TangentSpace I x) :
    (metricSymmetricTensor : SymmetricTensorField I M 2) x v = inner ℝ (v 0) (v 1) := by rfl

end MetricTensors

/-! ### Inner derivative `innerDeriv` (`d = σ ∇`) and Killing tensor fields -/

section RiemannianTheory

variable [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Directional covariant derivative `(∇_X f)(Y₁, ..., Y_m)` of a symmetric tensor field `f` along
smooth vector fields `X` and `Y_i` with respect to the Levi-Civita connection. -/
private def covDerivEval {m : ℕ} (f : SymmetricTensorField I M m)
    (X : Π x : M, TangentSpace I x) (Y : Fin m → Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ f y (fun i ↦ Y i y)) x (X x) -
    ∑ i : Fin m, f x (Function.update (fun j ↦ Y j x) i
      (leviCivitaConnection I M (Y i) x (X x)))

omit [T2Space M] in
/-- Tensoriality (`C^∞(M)`-linearity) of `covDerivEval` in each slot `Y_k` at `x`. -/
private theorem covDerivEval_smul_slot {m : ℕ} (f : SymmetricTensorField I M m)
    (X : Π x : M, TangentSpace I x) (Y : Fin m → Π x : M, TangentSpace I x)
    (hY : ∀ i, CMDiff ∞ (T% (Y i))) (k : Fin m) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (x : M) :
    covDerivEval f X (Function.update Y k (φ • Y k)) x =
      φ x * covDerivEval f X Y x := by
  unfold covDerivEval
  have hfeq : (fun y ↦ f y (fun i ↦ Function.update Y k (φ • Y k) i y)) =
      fun y ↦ φ y * f y (fun i ↦ Y i y) := by
    ext y
    have hupd : (fun i ↦ Function.update Y k (φ • Y k) i y) =
        Function.update (fun i ↦ Y i y) k (φ y • Y k y) := by
      ext i
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    rw [hupd, (f y).map_update_smul, smul_eq_mul]
    congr 2
    exact Function.update_eq_self k (fun i ↦ Y i y)
  have hdiff_f : MDiffAt (fun y ↦ f y (fun i ↦ Y i y)) x :=
    (f.contMDiff_eval Y hY).mdifferentiableAt (by simp)
  have hdiff_φ : MDiffAt φ x := hφ.mdifferentiableAt (by simp)
  rw [hfeq, mvfderiv_fun_mul hdiff_φ hdiff_f]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hk_term : f x (Function.update (fun j ↦ Function.update Y k (φ • Y k) j x) k
      (leviCivitaConnection I M (Function.update Y k (φ • Y k) k) x (X x))) =
      mvfderiv I φ x (X x) * f x (fun j ↦ Y j x) +
        φ x * f x (Function.update (fun j ↦ Y j x) k (leviCivitaConnection I M (Y k) x (X x))) := by
    rw [Function.update_self]
    have hbase : Function.update (fun j ↦ Function.update Y k (φ • Y k) j x) k =
        Function.update (fun j ↦ Y j x) k := by
      ext w j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    rw [hbase]
    have hleib := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz
      ((hY k).mdifferentiableAt (by simp)) hdiff_φ
    have hleib_x : leviCivitaConnection I M (φ • Y k) x (X x) =
        φ x • leviCivitaConnection I M (Y k) x (X x) + mvfderiv I φ x (X x) • Y k x := by
      simpa [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply] using
        congrArg (· (X x)) hleib
    rw [hleib_x, (f x).map_update_add, (f x).map_update_smul, (f x).map_update_smul,
      Function.update_eq_self k (fun j ↦ Y j x), smul_eq_mul, smul_eq_mul, add_comm]
  have hrest : ∑ i ∈ Finset.univ.erase k,
      f x (Function.update (fun j ↦ Function.update Y k (φ • Y k) j x) i
        (leviCivitaConnection I M (Function.update Y k (φ • Y k) i) x (X x))) =
      φ x * ∑ i ∈ Finset.univ.erase k,
        f x (Function.update (fun j ↦ Y j x) i (leviCivitaConnection I M (Y i) x (X x))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    rw [Function.update_of_ne hik]
    have hvec : Function.update (fun j ↦ Function.update Y k (φ • Y k) j x) i
        (leviCivitaConnection I M (Y i) x (X x)) =
        Function.update (Function.update (fun j ↦ Y j x) i
          (leviCivitaConnection I M (Y i) x (X x))) k (φ x • Y k x) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hik]
      · by_cases hjk : j = k
        · subst hjk; simp [hji]
        · simp [hji, hjk]
    rw [hvec, (f x).map_update_smul, smul_eq_mul]
    congr 2
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [hik.symm]
    · simp [hjk]
  rw [hk_term, hrest]
  ring

omit [T2Space M] in
private theorem covDerivEval_add_slot {m : ℕ} (f : SymmetricTensorField I M m)
    (X : Π x : M, TangentSpace I x) (Y : Fin m → Π x : M, TangentSpace I x)
    (hY : ∀ i, CMDiff ∞ (T% (Y i))) (k : Fin m) {Z : Π x : M, TangentSpace I x}
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    covDerivEval f X (Function.update Y k (Y k + Z)) x =
      covDerivEval f X Y x + covDerivEval f X (Function.update Y k Z) x := by
  unfold covDerivEval
  have hYZ : ∀ i, CMDiff ∞ (T% (Function.update Y k Z i)) := fun i ↦ by
    by_cases hik : i = k
    · subst hik; rw [Function.update_self]; exact hZ
    · rw [Function.update_of_ne hik]; exact hY i
  have hfeq : (fun y ↦ f y (fun i ↦ Function.update Y k (Y k + Z) i y)) =
      (fun y ↦ f y (fun i ↦ Y i y) + f y (fun i ↦ Function.update Y k Z i y)) := by
    ext y
    have h1 : (fun i ↦ Function.update Y k (Y k + Z) i y) =
        Function.update (fun i ↦ Y i y) k (Y k y + Z y) := by
      ext i; by_cases hik : i = k <;> simp [hik]
    have h2 : (fun i ↦ Function.update Y k Z i y) =
        Function.update (fun i ↦ Y i y) k (Z y) := by
      ext i; by_cases hik : i = k <;> simp [hik]
    rw [h1, h2, (f y).map_update_add, Function.update_eq_self k (fun i ↦ Y i y)]
  have hdiff_f : MDiffAt (fun y ↦ f y (fun i ↦ Y i y)) x :=
    (f.contMDiff_eval Y hY).mdifferentiableAt (by simp)
  have hdiff_YZ : MDiffAt (fun y ↦ f y (fun i ↦ Function.update Y k Z i y)) x :=
    (f.contMDiff_eval _ hYZ).mdifferentiableAt (by simp)
  rw [hfeq, mvfderiv_fun_add hdiff_f hdiff_YZ]
  simp only [_root_.add_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hk_term : f x (Function.update (fun j ↦ Function.update Y k (Y k + Z) j x) k
      (leviCivitaConnection I M (Function.update Y k (Y k + Z) k) x (X x))) =
      f x (Function.update (fun j ↦ Y j x) k (leviCivitaConnection I M (Y k) x (X x))) +
      f x (Function.update (fun j ↦ Function.update Y k Z j x) k
        (leviCivitaConnection I M (Function.update Y k Z k) x (X x))) := by
    simp only [Function.update_self]
    have hb1 : Function.update (fun j ↦ Function.update Y k (Y k + Z) j x) k =
        Function.update (fun j ↦ Y j x) k := by
      ext w j; by_cases hjk : j = k <;> simp [hjk]
    have hb2 : Function.update (fun j ↦ Function.update Y k Z j x) k =
        Function.update (fun j ↦ Y j x) k := by
      ext w j; by_cases hjk : j = k <;> simp [hjk]
    rw [hb1, hb2]
    have hadd := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add (x := x)
      ((hY k).mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))
    have hadd_x : leviCivitaConnection I M (Y k + Z) x (X x) =
        leviCivitaConnection I M (Y k) x (X x) + leviCivitaConnection I M Z x (X x) :=
      congrArg (· (X x)) hadd
    rw [hadd_x, (f x).map_update_add]
  have hrest : ∑ i ∈ Finset.univ.erase k,
      f x (Function.update (fun j ↦ Function.update Y k (Y k + Z) j x) i
        (leviCivitaConnection I M (Function.update Y k (Y k + Z) i) x (X x))) =
      (∑ i ∈ Finset.univ.erase k,
        f x (Function.update (fun j ↦ Y j x) i (leviCivitaConnection I M (Y i) x (X x)))) +
      (∑ i ∈ Finset.univ.erase k,
        f x (Function.update (fun j ↦ Function.update Y k Z j x) i
          (leviCivitaConnection I M (Function.update Y k Z i) x (X x)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    simp only [Function.update_of_ne hik]
    have hv1 : Function.update (fun j ↦ Function.update Y k (Y k + Z) j x) i
        (leviCivitaConnection I M (Y i) x (X x)) =
        Function.update (Function.update (fun j ↦ Y j x) i
          (leviCivitaConnection I M (Y i) x (X x))) k (Y k x + Z x) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hik]
      · by_cases hjk : j = k
        · subst hjk; simp [hik.symm]
        · simp [hji, hjk]
    have hv2 : Function.update (fun j ↦ Function.update Y k Z j x) i
        (leviCivitaConnection I M (Y i) x (X x)) =
        Function.update (Function.update (fun j ↦ Y j x) i
          (leviCivitaConnection I M (Y i) x (X x))) k (Z x) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hik]
      · by_cases hjk : j = k
        · subst hjk; simp [hik.symm]
        · simp [hji, hjk]
    rw [hv1, hv2, (f x).map_update_add]
    congr 2
    ext j; by_cases hjk : j = k <;> simp [hjk, hik.symm]
  rw [hk_term, hrest]
  ring

/-- Pointwise well-definedness of `covDerivEval`: its value at `x` depends only on `X x` and
`Y_0 x, ..., Y_{m-1} x` for smooth sections `Y_i`. -/
private theorem covDerivEval_congr_eval {m : ℕ} (f : SymmetricTensorField I M m)
    {X X' : Π x : M, TangentSpace I x} {Y Y' : Fin m → Π x : M, TangentSpace I x}
    (hY : ∀ i, CMDiff ∞ (T% (Y i))) (hY' : ∀ i, CMDiff ∞ (T% (Y' i)))
    {x : M} (hXx : X x = X' x) (hYx : ∀ i, Y i x = Y' i x) :
    covDerivEval f X Y x = covDerivEval f X' Y' x := by
  have hXeq : covDerivEval f X Y x = covDerivEval f X' Y x := by
    simp only [covDerivEval, hXx]
  rw [hXeq]
  have hslot_eq : ∀ (W : Fin m → Π y : M, TangentSpace I y) (hW : ∀ i, CMDiff ∞ (T% (W i)))
      (k : Fin m) (Z : Π y : M, TangentSpace I y) (hZ : CMDiff ∞ (T% Z)),
      W k x = Z x → covDerivEval f X' (Function.update W k Z) x = covDerivEval f X' W x := by
    intro W hW k Z hZ hWZx
    let Φ : (Π y : M, TangentSpace I y) → ℝ := fun S ↦ covDerivEval f X' (Function.update W k S) x
    have hupd_sm (S : Π y : M, TangentSpace I y) (hS : CMDiff ∞ (T% S)) :
        ∀ i, CMDiff ∞ (T% (Function.update W k S i)) := fun i ↦ by
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]; exact hS
      · rw [Function.update_of_ne hik]; exact hW i
    have hadd : ∀ {s s' : Π y : M, TangentSpace I y},
        CMDiff ∞ (T% s) → CMDiff ∞ (T% s') → Φ (s + s') = Φ s + Φ s' := fun {s s'} hs hs' ↦ by
      have h := covDerivEval_add_slot f X' (Function.update W k s) (hupd_sm s hs) k hs' x
      simpa only [Φ, Function.update_self, Function.update_idem] using h
    have hsmul : ∀ {φ : M → ℝ} {s : Π y : M, TangentSpace I y},
        ContMDiff I 𝓘(ℝ) ∞ φ → CMDiff ∞ (T% s) → Φ (φ • s) = φ x • Φ s := fun {φ s} hφ hs ↦ by
      have h := covDerivEval_smul_slot f X' (Function.update W k s) (hupd_sm s hs) k hφ x
      simpa only [Φ, Function.update_self, Function.update_idem, smul_eq_mul] using h
    have hΦ := eq_of_contMDiff_tensorial (I := I) Φ x hadd hsmul hZ (hW k) hWZx.symm
    simpa only [Φ, Function.update_eq_self] using hΦ
  -- Replace slots `0, ..., m - 1` one by one from `Y` to `Y'`.
  suffices hstep : ∀ n ≤ m,
      covDerivEval f X' (fun i : Fin m ↦ if (i : ℕ) < n then Y' i else Y i) x =
        covDerivEval f X' Y x by
    have hm := hstep m le_rfl
    have hfun_m : (fun i : Fin m ↦ if (i : ℕ) < m then Y' i else Y i) = Y' := by
      ext i y; simp [i.isLt]
    rw [hfun_m] at hm
    exact hm.symm
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_lt : n < m := hn
    let W : Fin m → Π y : M, TangentSpace I y :=
      fun i ↦ if (i : ℕ) < n then Y' i else Y i
    have hW_sm : ∀ i, CMDiff ∞ (T% (W i)) := fun i ↦ by
      dsimp only [W]; split_ifs <;> [exact hY' i; exact hY i]
    have hupd : (fun i : Fin m ↦ if (i : ℕ) < n + 1 then Y' i else Y i) =
        Function.update W ⟨n, hn_lt⟩ (Y' ⟨n, hn_lt⟩) := by
      ext i y
      by_cases hi : i = ⟨n, hn_lt⟩
      · subst hi; simp [W]
      · have hval : (i : ℕ) ≠ n := fun h ↦ hi (Fin.ext h)
        rw [Function.update_of_ne hi]
        dsimp only [W]
        have hiff : ((i : ℕ) < n + 1) ↔ ((i : ℕ) < n) := by omega
        by_cases hlt : (i : ℕ) < n
        · simp [hlt, hiff.mpr hlt]
        · simp [hlt, mt hiff.mp hlt]
    rw [hupd, hslot_eq W hW_sm ⟨n, hn_lt⟩ (Y' ⟨n, hn_lt⟩) (hY' ⟨n, hn_lt⟩) ?_]
    · exact ih (Nat.le_of_succ_le hn)
    · simp [W, hYx ⟨n, hn_lt⟩]

/-- Pointwise covariant derivative `(∇ f)_x(v_0, v_1, ..., v_m) = (∇_{v_0} f)(v_1, ..., v_m)` as a
continuous `(m + 1)`-multilinear form on `T_x M`. -/
private def covDerivMultilinear {m : ℕ} (f : SymmetricTensorField I M m) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ TangentSpace I x) ℝ :=
  let extSec (v : TangentSpace I x) : Π y : M, TangentSpace I y :=
    (FiberBundle.exists_contMDiff_section_eq I E ∞ v).choose
  have hext_sm (v : TangentSpace I x) : CMDiff ∞ (T% (extSec v)) :=
    (FiberBundle.exists_contMDiff_section_eq I E ∞ v).choose_spec.1
  have hext_eq (v : TangentSpace I x) : extSec v x = v :=
    (FiberBundle.exists_contMDiff_section_eq I E ∞ v).choose_spec.2
  let Mlin : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 1) ↦ TangentSpace I x) ℝ :=
    { toFun := fun v ↦ covDerivEval f (extSec (v 0)) (fun i ↦ extSec (v i.succ)) x
      map_update_add' := fun v idx u w ↦ by
        refine Fin.cases ?_ (fun k ↦ ?_) idx
        · simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
          have h1 := covDerivEval_congr_eval f (fun i ↦ hext_sm _) (fun i ↦ hext_sm _)
            (show extSec (u + w) x = (extSec u + extSec w) x by
              simp [Pi.add_apply, hext_eq])
            (fun _ ↦ rfl) (Y := fun i ↦ extSec (v i.succ))
          rw [h1]
          simp only [covDerivEval, Pi.add_apply, map_add, Finset.sum_add_distrib,
            (f x).map_update_add]
          ring
        · simp only [Function.update_of_ne (Fin.succ_ne_zero k).symm]
          have hupd (t : TangentSpace I x) :
              (fun i : Fin m ↦ extSec (Function.update v k.succ t i.succ)) =
                Function.update (fun i : Fin m ↦ extSec (v i.succ)) k (extSec t) := by
            ext i y
            by_cases hik : i = k
            · subst hik; simp
            · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hik), Function.update_of_ne hik]
          rw [hupd (u + w), hupd u, hupd w]
          let Y₀ : Fin m → Π y : M, TangentSpace I y :=
            Function.update (fun i : Fin m ↦ extSec (v i.succ)) k (extSec u)
          have hY₀ : ∀ i, CMDiff ∞ (T% (Y₀ i)) := fun i ↦ by
            dsimp only [Y₀]
            by_cases hik : i = k
            · subst hik; rw [Function.update_self]; exact hext_sm u
            · rw [Function.update_of_ne hik]; exact hext_sm (v i.succ)
          have hcongr := covDerivEval_congr_eval f (x := x)
            (Y := Function.update (fun i : Fin m ↦ extSec (v i.succ)) k (extSec (u + w)))
            (Y' := Function.update Y₀ k (Y₀ k + extSec w))
            (fun i ↦ by
              by_cases hik : i = k
              · subst hik; rw [Function.update_self]; exact hext_sm (u + w)
              · rw [Function.update_of_ne hik]; exact hext_sm (v i.succ))
            (fun i ↦ by
              by_cases hik : i = k
              · subst hik; rw [Function.update_self]; exact (hY₀ i).add_section (hext_sm w)
              · rw [Function.update_of_ne hik]; exact hY₀ i)
            (X := extSec (v 0)) (X' := extSec (v 0)) rfl
            (fun i ↦ by
              by_cases hik : i = k
              · subst hik; simp [Y₀, Pi.add_apply, hext_eq]
              · simp [Y₀, hik])
          rw [hcongr, covDerivEval_add_slot f (extSec (v 0)) Y₀ hY₀ k (hext_sm w) x]
          simp [Y₀, Function.update_idem]
      map_update_smul' := fun v idx c u ↦ by
        refine Fin.cases ?_ (fun k ↦ ?_) idx
        · simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
          have h1 := covDerivEval_congr_eval f (fun i ↦ hext_sm _) (fun i ↦ hext_sm _)
            (show extSec (c • u) x = (c • extSec u) x by
              simp [Pi.smul_apply, hext_eq])
            (fun _ ↦ rfl) (Y := fun i ↦ extSec (v i.succ))
          rw [h1]
          simp only [RingHom.id_apply, covDerivEval, Pi.smul_apply, map_smul, smul_eq_mul,
            (f x).map_update_smul, ← Finset.mul_sum]
          ring
        · simp only [Function.update_of_ne (Fin.succ_ne_zero k).symm]
          have hupd (t : TangentSpace I x) :
              (fun i : Fin m ↦ extSec (Function.update v k.succ t i.succ)) =
                Function.update (fun i : Fin m ↦ extSec (v i.succ)) k (extSec t) := by
            ext i y
            by_cases hik : i = k
            · subst hik; simp
            · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hik), Function.update_of_ne hik]
          rw [hupd (c • u), hupd u]
          let Y₀ : Fin m → Π y : M, TangentSpace I y :=
            Function.update (fun i : Fin m ↦ extSec (v i.succ)) k (extSec u)
          have hY₀ : ∀ i, CMDiff ∞ (T% (Y₀ i)) := fun i ↦ by
            dsimp only [Y₀]
            by_cases hik : i = k
            · subst hik; rw [Function.update_self]; exact hext_sm u
            · rw [Function.update_of_ne hik]; exact hext_sm (v i.succ)
          have hcongr := covDerivEval_congr_eval f (x := x)
            (Y := Function.update (fun i : Fin m ↦ extSec (v i.succ)) k (extSec (c • u)))
            (Y' := Function.update Y₀ k ((fun _ : M ↦ c) • Y₀ k))
            (fun i ↦ by
              by_cases hik : i = k
              · subst hik; rw [Function.update_self]; exact hext_sm (c • u)
              · rw [Function.update_of_ne hik]; exact hext_sm (v i.succ))
            (fun i ↦ by
              by_cases hik : i = k
              · subst hik; rw [Function.update_self]; exact contMDiff_const.smul_section (hY₀ i)
              · rw [Function.update_of_ne hik]; exact hY₀ i)
            (X := extSec (v 0)) (X' := extSec (v 0)) rfl
            (fun i ↦ by
              by_cases hik : i = k
              · subst hik; simp [Y₀, hext_eq]
              · simp [Y₀, hik])
          rw [hcongr, covDerivEval_smul_slot f (extSec (v 0)) Y₀ hY₀ k contMDiff_const x]
          simp [Y₀, smul_eq_mul] }
  have hT2 : T2Space (TangentSpace I x) :=
    (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)
      |>.toHomeomorph.symm.t2Space
  have hFD : FiniteDimensional ℝ (TangentSpace I x) :=
    Module.Finite.equiv ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)).symm.toLinearEquiv
  { Mlin with cont := Mlin.continuous_of_finiteDimensional }

/-- Evaluating `covDerivMultilinear f x` on smooth vector fields `Z_0, ..., Z_m` gives
`(∇_{Z_0} f)(Z_1, ..., Z_m)` at `x`. -/
private theorem covDerivMultilinear_apply_sections {m : ℕ} (f : SymmetricTensorField I M m)
    (Z : Fin (m + 1) → Π y : M, TangentSpace I y) (hZ : ∀ j, CMDiff ∞ (T% (Z j))) (x : M) :
    covDerivMultilinear f x (fun j ↦ Z j x) =
      mvfderiv I (fun y ↦ f y (fun i ↦ Z i.succ y)) x (Z 0 x) -
        ∑ i : Fin m, f x (Function.update (fun j ↦ Z j.succ x) i
          (leviCivitaConnection I M (Z i.succ) x (Z 0 x))) := by
  change covDerivEval f _ _ x = covDerivEval f (Z 0) (fun i ↦ Z i.succ) x
  exact covDerivEval_congr_eval f
    (fun i ↦ (FiberBundle.exists_contMDiff_section_eq I E ∞ (Z i.succ x)).choose_spec.1)
    (fun i ↦ hZ i.succ)
    (FiberBundle.exists_contMDiff_section_eq I E ∞ (Z 0 x)).choose_spec.2
    (fun i ↦ (FiberBundle.exists_contMDiff_section_eq I E ∞ (Z i.succ x)).choose_spec.2)

/-- The inner derivative `d = σ ∇ : C^∞(S^m) → C^∞(S^{m+1})` of a smooth symmetric covariant
tensor field `f` of rank `m` with respect to the Levi-Civita connection, defined as the
symmetrization of `(∇_{v_0} f)(v_1, ..., v_m)` over `Equiv.Perm (Fin (m + 1))`. -/
def innerDeriv {m : ℕ} (f : SymmetricTensorField I M m) : SymmetricTensorField I M (m + 1) where
  toFun x := symmetrizeMultilinear (covDerivMultilinear f x)
  isSymm x σ v := symmetrizeMultilinear_isSymm _ σ v
  contMDiff_eval Z hZ := by
    have hfun : (fun x ↦ symmetrizeMultilinear (covDerivMultilinear f x) (fun j ↦ Z j x)) =
        fun x ↦ (Nat.factorial (m + 1) : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin (m + 1)),
          (mvfderiv I (fun y ↦ f y (fun i ↦ Z (τ i.succ) y)) x (Z (τ 0) x) -
            ∑ i : Fin m, f x (Function.update (fun j ↦ Z (τ j.succ) x) i
              (leviCivitaConnection I M (Z (τ i.succ)) x (Z (τ 0) x)))) := by
      ext x
      rw [symmetrizeMultilinear_apply]
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      exact covDerivMultilinear_apply_sections f (fun j ↦ Z (τ j)) (fun j ↦ hZ (τ j)) x
    rw [hfun]
    refine contMDiff_const.mul (ContMDiff.sum fun τ _ ↦ ?_)
    have h1 : ContMDiff I 𝓘(ℝ) ∞
        (fun x ↦ mvfderiv I (fun y ↦ f y (fun i ↦ Z (τ i.succ) y)) x (Z (τ 0) x)) := by
      rw [← contMDiffOn_univ]
      exact (f.contMDiff_eval (fun i ↦ Z (τ i.succ)) (fun i ↦ hZ _)).contMDiffOn
        |>.contMDiffOn_mvfderiv_apply isOpen_univ (hZ (τ 0)).contMDiffOn (by simp)
    refine h1.sub (ContMDiff.sum fun i _ ↦ ?_)
    let W : Fin m → Π y : M, TangentSpace I y :=
      Function.update (fun j ↦ Z (τ j.succ)) i
        (fun y ↦ leviCivitaConnection I M (Z (τ i.succ)) y (Z (τ 0) y))
    have hW : ∀ j, CMDiff ∞ (T% (W j)) := fun j ↦ by
      dsimp only [W]
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]
        exact (leviCivitaConnection I M).contMDiff_apply (hZ (τ 0))
          ((hZ (τ j.succ)).of_le (by simp))
      · rw [Function.update_of_ne hji]; exact hZ _
    refine (f.contMDiff_eval W hW).congr fun x ↦ ?_
    congr 1; ext j; dsimp only [W]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

/-- Evaluation of `innerDeriv` on smooth vector fields `Z_0, ..., Z_m`. -/
theorem innerDeriv_apply_sections {m : ℕ} (f : SymmetricTensorField I M m)
    (Z : Fin (m + 1) → Π y : M, TangentSpace I y) (hZ : ∀ j, CMDiff ∞ (T% (Z j))) (x : M) :
    innerDeriv f x (fun j ↦ Z j x) =
      (Nat.factorial (m + 1) : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin (m + 1)),
        (mvfderiv I (fun y ↦ f y (fun i ↦ Z (τ i.succ) y)) x (Z (τ 0) x) -
          ∑ i : Fin m, f x (Function.update (fun j ↦ Z (τ j.succ) x) i
            (leviCivitaConnection I M (Z (τ i.succ)) x (Z (τ 0) x)))) := by
  change symmetrizeMultilinear (covDerivMultilinear f x) (fun j ↦ Z j x) = _
  rw [symmetrizeMultilinear_apply]
  congr 1
  exact Finset.sum_congr rfl fun τ _ ↦
    covDerivMultilinear_apply_sections f (fun j ↦ Z (τ j)) (fun j ↦ hZ (τ j)) x

/-- **Diagonal formula for `innerDeriv`**: on any smooth vector field `Y`, evaluating `d f` on
`(Y x, ..., Y x)` gives `Y_x (f(Y, ..., Y)) - ∑_i f_x(Y x, ..., ∇_{Y x} Y, ..., Y x)`. -/
theorem innerDeriv_diag {m : ℕ} (f : SymmetricTensorField I M m)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (x : M) :
    innerDeriv f x (fun _ ↦ Y x) =
      mvfderiv I (fun y ↦ f y (fun _ ↦ Y y)) x (Y x) -
        ∑ i : Fin m, f x (Function.update (fun _ ↦ Y x) i
          (leviCivitaConnection I M Y x (Y x))) := by
  rw [innerDeriv_apply_sections f (fun _ ↦ Y) (fun _ ↦ hY) x, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))]

/-- Simplified diagonal formula for `innerDeriv` using symmetry of `f`: all `m` terms in the
connection sum equal `f_x(∇_{Y x} Y, Y x, ..., Y x)`. -/
theorem innerDeriv_diag_update_zero {m : ℕ} (f : SymmetricTensorField I M (m + 1))
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (x : M) :
    innerDeriv f x (fun _ ↦ Y x) =
      mvfderiv I (fun y ↦ f y (fun _ ↦ Y y)) x (Y x) -
        (m + 1 : ℝ) * f x (Function.update (fun _ ↦ Y x) 0
          (leviCivitaConnection I M Y x (Y x))) := by
  rw [innerDeriv_diag f hY x]
  congr 1
  have hterm : ∀ i : Fin (m + 1),
      f x (Function.update (fun _ ↦ Y x) i (leviCivitaConnection I M Y x (Y x))) =
        f x (Function.update (fun _ ↦ Y x) 0 (leviCivitaConnection I M Y x (Y x))) := fun i ↦ by
    rw [← f.map_comp_perm x (Equiv.swap 0 i)]
    congr 1; ext j
    simp only [Function.comp_apply]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hji : j = i
      · subst hji; simp [hj0, Ne.symm hj0]
      · simp [Equiv.swap_apply_of_ne_of_ne hj0 hji, hj0, hji]
  simp [hterm, Finset.sum_const, nsmul_eq_mul]

@[simp]
theorem innerDeriv_zero (m : ℕ) : innerDeriv (0 : SymmetricTensorField I M m) = 0 := by
  refine SymmetricTensorField.ext_diag.mpr fun x v ↦ ?_
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  simp [innerDeriv_diag _ hY x, mvfderiv_const]

theorem innerDeriv_add {m : ℕ} (f g : SymmetricTensorField I M m) :
    innerDeriv (f + g) = innerDeriv f + innerDeriv g := by
  refine SymmetricTensorField.ext_diag.mpr fun x v ↦ ?_
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hf : MDiffAt (fun y ↦ f y (fun _ ↦ Y y)) x :=
    (f.contMDiff_eval (fun _ ↦ Y) (fun _ ↦ hY)).mdifferentiableAt (by simp)
  have hg : MDiffAt (fun y ↦ g y (fun _ ↦ Y y)) x :=
    (g.contMDiff_eval (fun _ ↦ Y) (fun _ ↦ hY)).mdifferentiableAt (by simp)
  simp only [SymmetricTensorField.add_apply, _root_.add_apply, innerDeriv_diag _ hY x]
  rw [mvfderiv_fun_add hf hg, _root_.add_apply, Finset.sum_add_distrib]
  ring

theorem innerDeriv_smul {m : ℕ} (c : ℝ) (f : SymmetricTensorField I M m) :
    innerDeriv (c • f) = c • innerDeriv f := by
  refine SymmetricTensorField.ext_diag.mpr fun x v ↦ ?_
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hf : MDiffAt (fun y ↦ f y (fun _ ↦ Y y)) x :=
    (f.contMDiff_eval (fun _ ↦ Y) (fun _ ↦ hY)).mdifferentiableAt (by simp)
  simp only [SymmetricTensorField.smul_apply, _root_.smul_apply, smul_eq_mul,
    innerDeriv_diag _ hY x]
  rw [mvfderiv_fun_mul mdifferentiableAt_const hf, mvfderiv_const]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul,
    mul_zero, add_zero, ← Finset.mul_sum]
  ring

/-- **Diagonal Leibniz rule for `innerDeriv`**:
`d(f h)_x(v, ..., v) = (d f)_x(v, ..., v) * h_x(v, ..., v) + f_x(v, ..., v) * (d h)_x(v, ..., v)`.
-/
theorem innerDeriv_symmMul_diag {m k : ℕ} (f : SymmetricTensorField I M m)
    (h : SymmetricTensorField I M k) (x : M) (v : TangentSpace I x) :
    innerDeriv (symmMul f h) x (fun _ ↦ v) =
      innerDeriv f x (fun _ ↦ v) * h x (fun _ ↦ v) +
        f x (fun _ ↦ v) * innerDeriv h x (fun _ ↦ v) := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  rw [innerDeriv_diag (symmMul f h) hY x, innerDeriv_diag f hY x, innerDeriv_diag h hY x]
  have hprod : (fun y ↦ symmMul f h y (fun _ ↦ Y y)) =
      fun y ↦ f y (fun _ ↦ Y y) * h y (fun _ ↦ Y y) :=
    funext fun y ↦ symmMul_diag f h y (Y y)
  have hf : MDiffAt (fun y ↦ f y (fun _ ↦ Y y)) x :=
    (f.contMDiff_eval (fun _ ↦ Y) (fun _ ↦ hY)).mdifferentiableAt (by simp)
  have hh : MDiffAt (fun y ↦ h y (fun _ ↦ Y y)) x :=
    (h.contMDiff_eval (fun _ ↦ Y) (fun _ ↦ hY)).mdifferentiableAt (by simp)
  rw [hprod, mvfderiv_fun_mul hf hh]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  set w := leviCivitaConnection I M Y x (Y x)
  have hsum_split : ∑ idx : Fin (m + k), symmMul f h x (Function.update (fun _ ↦ Y x) idx w) =
      (∑ i : Fin m, f x (Function.update (fun _ ↦ Y x) i w)) * h x (fun _ ↦ Y x) +
        f x (fun _ ↦ Y x) * (∑ j : Fin k, h x (Function.update (fun _ ↦ Y x) j w)) := by
    simp only [symmMul_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hperm (τ : Equiv.Perm (Fin (m + k))) :
        ∑ idx : Fin (m + k),
          f x (fun i ↦ Function.update (fun _ : Fin (m + k) ↦ Y x) idx w (τ (Fin.castAdd k i))) *
            h x (fun j ↦ Function.update (fun _ : Fin (m + k) ↦ Y x) idx w (τ (Fin.natAdd m j))) =
          (∑ i : Fin m, f x (Function.update (fun _ ↦ Y x) i w)) * h x (fun _ ↦ Y x) +
            f x (fun _ ↦ Y x) * (∑ j : Fin k, h x (Function.update (fun _ ↦ Y x) j w)) := by
      rw [← Equiv.sum_comp τ]
      rw [Fintype.sum_equiv (finSumFinEquiv (m := m) (n := k)).symm _
        (fun s ↦ Sum.elim
          (fun i : Fin m ↦ f x (Function.update (fun _ ↦ Y x) i w) * h x (fun _ ↦ Y x))
          (fun j : Fin k ↦ f x (fun _ ↦ Y x) * h x (Function.update (fun _ ↦ Y x) j w)) s) ?_]
      · rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.sum_mul, ← Finset.mul_sum]
      · intro idx
        rcases hidx : (finSumFinEquiv (m := m) (n := k)).symm idx with i | j
        · have hi : idx = Fin.castAdd k i := by
            simpa [finSumFinEquiv_apply_left] using congrArg (finSumFinEquiv (m := m) (n := k)) hidx
          subst hi
          simp only [Sum.elim_inl]
          congr 1
          · congr 1; ext i'
            by_cases hii' : i' = i
            · subst hii'; simp
            · have hne : τ (Fin.castAdd k i') ≠ τ (Fin.castAdd k i) :=
                τ.injective.ne ((Fin.castAdd_injective m k).ne hii')
              simp [hne, hii']
          · congr 1; ext j'
            have hne : τ (Fin.natAdd m j') ≠ τ (Fin.castAdd k i) :=
              τ.injective.ne (fin_natAdd_ne_castAdd j' i)
            simp [hne]
        · have hj : idx = Fin.natAdd m j := by
            simpa [finSumFinEquiv_apply_right] using
              congrArg (finSumFinEquiv (m := m) (n := k)) hidx
          subst hj
          simp only [Sum.elim_inr]
          congr 1
          · congr 1; ext i'
            have hne : τ (Fin.castAdd k i') ≠ τ (Fin.natAdd m j) :=
              τ.injective.ne (fin_castAdd_ne_natAdd i' j)
            simp [hne]
          · congr 1; ext j'
            by_cases hjj' : j' = j
            · subst hjj'; simp
            · have hne : τ (Fin.natAdd m j') ≠ τ (Fin.natAdd m j) :=
                τ.injective.ne ((Fin.natAdd_injective k m).ne hjj')
              simp [hne, hjj']
    have hfac : ((Nat.factorial (m + k) : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
    simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ hfac]
  rw [hsum_split]
  ring

/-- **Leibniz rule for `innerDeriv`**: `d(f h) = (d f) h + f (d h)` up to the canonical rank
equality `m + k + 1 = (m + 1) + k = m + (k + 1)`. -/
theorem innerDeriv_symmMul {m k : ℕ} (f : SymmetricTensorField I M m)
    (h : SymmetricTensorField I M k) :
    innerDeriv (symmMul f h) =
      (symmMul (innerDeriv f) h).castRank (by omega) +
        symmMul f (innerDeriv h) :=
  SymmetricTensorField.ext_diag.mpr fun x v ↦ by
    rw [innerDeriv_symmMul_diag, SymmetricTensorField.add_apply, _root_.add_apply]
    have h1 : ((symmMul (innerDeriv f) h).castRank (by omega : m + 1 + k = m + k + 1)) x
        (fun _ ↦ v) = innerDeriv f x (fun _ ↦ v) * h x (fun _ ↦ v) := by
      rw [SymmetricTensorField.castRank_diag, symmMul_diag]
    have h2 : (symmMul f (innerDeriv h)) x (fun _ ↦ v) =
        f x (fun _ ↦ v) * innerDeriv h x (fun _ ↦ v) := symmMul_diag f (innerDeriv h) x v
    exact congrArg₂ (· + ·) h1.symm h2.symm

/-! ### Killing tensor fields (`IsKillingTensor`) and irreducibility -/

/-- A smooth symmetric covariant tensor field `f` of rank `m` on `(M, g)` is a *Killing tensor
field* if its inner derivative vanishes: `d f = 0`. -/
def IsKillingTensor {m : ℕ} (f : SymmetricTensorField I M m) : Prop :=
  innerDeriv f = 0

/-- Unfolding lemma for `IsKillingTensor`. -/
theorem isKillingTensor_def {m : ℕ} (f : SymmetricTensorField I M m) :
    IsKillingTensor f = (innerDeriv f = 0) := by rfl

/-- Characterization of `IsKillingTensor` by vanishing of `innerDeriv` on repeated tangent
vectors. -/
@[simp]
theorem isKillingTensor_iff {m : ℕ} {f : SymmetricTensorField I M m} :
    IsKillingTensor f ↔ ∀ (x : M) (v : TangentSpace I x), innerDeriv f x (fun _ ↦ v) = 0 := by
  rw [IsKillingTensor, SymmetricTensorField.ext_diag]
  simp

theorem isKillingTensor_zero (m : ℕ) : IsKillingTensor (0 : SymmetricTensorField I M m) := by
  rw [IsKillingTensor, innerDeriv_zero]

theorem IsKillingTensor.add {m : ℕ} {f g : SymmetricTensorField I M m}
    (hf : IsKillingTensor f) (hg : IsKillingTensor g) : IsKillingTensor (f + g) := by
  rw [IsKillingTensor, innerDeriv_add, hf, hg, add_zero]

theorem IsKillingTensor.smul {m : ℕ} {f : SymmetricTensorField I M m}
    (hf : IsKillingTensor f) (c : ℝ) : IsKillingTensor (c • f) := by
  rw [IsKillingTensor, innerDeriv_smul, hf, smul_zero]

theorem IsKillingTensor.castRank {m n : ℕ} (hmn : m = n) {f : SymmetricTensorField I M m}
    (hf : IsKillingTensor f) : IsKillingTensor (f.castRank hmn) := by
  subst hmn; exact hf

/-- **Product closure of Killing tensor fields**: if `f` and `h` are Killing tensor fields, then
their symmetrized product `f h = σ(f ⊗ h)` is also a Killing tensor field. -/
theorem IsKillingTensor.symmMul {m k : ℕ} {f : SymmetricTensorField I M m}
    {h : SymmetricTensorField I M k} (hf : IsKillingTensor f) (hh : IsKillingTensor h) :
    IsKillingTensor (symmMul f h) := by
  rw [isKillingTensor_iff] at hf hh ⊢
  intro x v
  rw [innerDeriv_symmMul_diag, hf x v, hh x v, zero_mul, mul_zero, add_zero]

theorem IsKillingTensor.symmCubeOneForm {α : SymmetricTensorField I M 1}
    (hα : IsKillingTensor α) : IsKillingTensor (symmCubeOneForm α) :=
  (hα.symmMul hα).symmMul hα

/-- **Musical equivalence for `m = 1`**: a smooth vector field `X` is a Killing vector field
(`TauCeti.Manifold.IsKillingField I X`) if and only if its dual covariant `1`-form is a rank-`1`
Killing tensor field. -/
theorem isKillingTensor_oneFormOfVectorField_iff {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) :
    IsKillingTensor (oneFormOfVectorField X hX) ↔ IsKillingField I X := by
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have htor := torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [hcov.isKillingField_iff_inner_self htor, isKillingTensor_iff]
  refine ⟨fun h ↦ ⟨hX, fun x u ↦ ?_⟩, fun ⟨_, h⟩ x u ↦ ?_⟩
  · obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    have hd := h x (Y x)
    rw [innerDeriv_diag _ hY x] at hd
    simp only [oneFormOfVectorField_apply, Fin.sum_univ_one, Fin.isValue,
      Function.update_self] at hd
    have hm := hcov.mvfderiv_inner_eq Y (hX.mdifferentiable (by simp) x)
      (hY.mdifferentiable (by simp) x)
    linarith
  · obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    rw [innerDeriv_diag _ hY x]
    simp only [oneFormOfVectorField_apply, Fin.sum_univ_one, Fin.isValue, Function.update_self]
    have hm := hcov.mvfderiv_inner_eq Y (hX.mdifferentiable (by simp) x)
      (hY.mdifferentiable (by simp) x)
    have hk := h x (Y x)
    linarith

/-- The Riemannian metric tensor `g` is a rank-`2` Killing tensor field (`d g = 0`), by metric
compatibility of the Levi-Civita connection. -/
theorem isKillingTensor_metricSymmetricTensor :
    IsKillingTensor (metricSymmetricTensor : SymmetricTensorField I M 2) := by
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  rw [isKillingTensor_iff]
  intro x v
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  rw [innerDeriv_diag _ hY x]
  have hm := hcov.mvfderiv_inner_eq Y (hY.mdifferentiable (by simp) x)
    (hY.mdifferentiable (by simp) x)
  simp only [metricSymmetricTensor_apply, Fin.sum_univ_two, Fin.isValue, Function.update_self]
  have h01 : Function.update (fun _ : Fin 2 ↦ Y x) 0 (leviCivitaConnection I M Y x (Y x)) 1 =
      Y x := Function.update_of_ne (by decide) _ _
  have h10 : Function.update (fun _ : Fin 2 ↦ Y x) 1 (leviCivitaConnection I M Y x (Y x)) 0 =
      Y x := Function.update_of_ne (by decide) _ _
  rw [h01, h10, hm]
  ring

/-- A Killing tensor field `f` of rank `m` is *reducible* via positive-rank Killing products if
`f` can be written as a finite sum `∑_i u_i v_i` where `u_i, v_i` are Killing tensor fields of
positive ranks `p_i + q_i = m`. -/
def IsDecomposableKillingSum {m : ℕ} (f : SymmetricTensorField I M m) : Prop :=
  ∃ (N : ℕ) (p q : Fin N → ℕ) (hpq : ∀ i, p i + q i = m)
    (u : ∀ i, SymmetricTensorField I M (p i))
    (v : ∀ i, SymmetricTensorField I M (q i)),
    (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧
    (∀ i, IsKillingTensor (u i)) ∧ (∀ i, IsKillingTensor (v i)) ∧
      f = ∑ i : Fin N, (symmMul (u i) (v i)).castRank (hpq i)

/-- A Killing tensor field `f ∈ C^∞(S^m)` of positive rank is *irreducible* if it is a non-zero
Killing tensor field that cannot be represented as a finite sum of symmetrized products of
positive-rank Killing tensor fields, and in the case `m = 2` is additionally not a constant
multiple `c g` of the Riemannian metric tensor. -/
def IsIrreducibleKillingTensor {m : ℕ} (f : SymmetricTensorField I M m) : Prop :=
  IsKillingTensor f ∧ 0 < m ∧ f ≠ 0 ∧
    (∀ (h2 : m = 2) (c : ℝ), f ≠ c • (metricSymmetricTensor (I := I) (M := M)).castRank h2.symm) ∧
    ¬ IsDecomposableKillingSum f

theorem isIrreducibleKillingTensor_def {m : ℕ} (f : SymmetricTensorField I M m) :
    IsIrreducibleKillingTensor f =
      (IsKillingTensor f ∧ 0 < m ∧ f ≠ 0 ∧
        (∀ (h2 : m = 2) (c : ℝ),
          f ≠ c • (metricSymmetricTensor (I := I) (M := M)).castRank h2.symm) ∧
        ¬ IsDecomposableKillingSum f) := by rfl

/-- The cube `α³` of any rank-`1` Killing tensor field `α` is decomposable, hence never an
irreducible rank-`3` Killing tensor field. -/
theorem not_isIrreducibleKillingTensor_symmCubeOneForm (α : SymmetricTensorField I M 1)
    (hα : IsKillingTensor α) :
    ¬ IsIrreducibleKillingTensor (symmCubeOneForm α) := by
  intro hirr
  apply hirr.2.2.2.2
  refine ⟨1, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ rfl,
    fun _ ↦ symmMul α α, fun _ ↦ α, fun _ ↦ Nat.zero_lt_two, fun _ ↦ Nat.zero_lt_one,
    fun _ ↦ hα.symmMul hα, fun _ ↦ hα, ?_⟩
  refine SymmetricTensorField.ext_diag.mpr fun x v ↦ ?_
  simp [symmCubeOneForm]

end RiemannianTheory

end GeneralManifold

end Papers.arxiv_2011_09603
end
