module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Conlon, Cosmin Pohoata, and Dmitriy Zakharov, "Random multilinear maps and the Erdős box
problem", arXiv:2011.09024 (v3), https://arxiv.org/abs/2011.09024. Original paper copyright (c)
2020 D. Conlon, C. Pohoata, and D. Zakharov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.LinearAlgebra.Multilinear.Basic

import PaperLib.LinearAlgebra.Multilinear.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear Algebra Preliminaries for Random Multilinear Maps (`arXiv:2011.09024v3`)

Formalization of Section 2.1 ("Linear algebra preliminaries", Claim 1) of David
Conlon, Cosmin Pohoata, and Dmitriy Zakharov, *Random multilinear maps and the Erdős box problem*
(`pohoata2021_v3.tex`, `arXiv:2011.09024v3`), together with the
evaluation-fiber and linearly-independent-pair counting lemmas used in Section 2.2:

1. **Subspace restriction and uniform distribution preservation (Claim 1)**:
   - `Papers.arxiv_2011_09024.restrictSubmodule`, `restrictSubmodule_def`,
     `restrictSubmodule_apply`, `restrictSubmodule_surjective`,
     `card_preimage_restrictSubmodule`, `map_uniformOfFintype_restrictSubmodule`, and the
     `r`-tuple analogues `restrictSubmoduleTuple`, `restrictSubmoduleTuple_def`,
     `restrictSubmoduleTuple_apply`, `restrictSubmoduleTuple_surjective`,
     `card_preimage_restrictSubmoduleTuple`, `map_uniformOfFintype_restrictSubmoduleTuple`.
2. **Evaluation on nonzero tuples and linearly independent pairs (Claims 2 and 3)**:
   - `Papers.arxiv_2011_09024.evalTuple`, `evalTuple_def`, `evalTuple_apply`,
     `evalTuple_surjective`, `card_filter_evalTuple_eq`, `card_filter_tuple_eval_eq_one`.
   - `Papers.arxiv_2011_09024.evalBox`, `evalBox_def`, `evalBox_apply`, `evalBox_surjective`,
     `card_filter_evalBox_eq`, `card_filter_tuple_evalBox_eq_one`.
   - `Papers.arxiv_2011_09024.linearIndependent_of_evalBox_eq_one` and
     `Papers.arxiv_2011_09024.card_linearIndependent_pairs`.

## Main declarations

- `Papers.arxiv_2011_09024.restrictSubmodule`
- `Papers.arxiv_2011_09024.restrictSubmodule_surjective`
- `Papers.arxiv_2011_09024.card_preimage_restrictSubmodule`
- `Papers.arxiv_2011_09024.map_uniformOfFintype_restrictSubmodule`
- `Papers.arxiv_2011_09024.restrictSubmoduleTuple`
- `Papers.arxiv_2011_09024.restrictSubmoduleTuple_surjective`
- `Papers.arxiv_2011_09024.card_preimage_restrictSubmoduleTuple`
- `Papers.arxiv_2011_09024.map_uniformOfFintype_restrictSubmoduleTuple`
- `Papers.arxiv_2011_09024.evalTuple`
- `Papers.arxiv_2011_09024.evalTuple_surjective`
- `Papers.arxiv_2011_09024.card_filter_evalTuple_eq`
- `Papers.arxiv_2011_09024.card_filter_tuple_eval_eq_one`
- `Papers.arxiv_2011_09024.evalBox`
- `Papers.arxiv_2011_09024.evalBox_surjective`
- `Papers.arxiv_2011_09024.card_filter_evalBox_eq`
- `Papers.arxiv_2011_09024.card_filter_tuple_evalBox_eq_one`
- `Papers.arxiv_2011_09024.linearIndependent_of_evalBox_eq_one`
- `Papers.arxiv_2011_09024.card_linearIndependent_pairs`

## Source correspondence

- `pohoata2021_v3.tex` (`arXiv:2011.09024v3`):
  - Section 2.1 (`lines 209–228`, Claim 1): `restrictSubmodule`,
    `restrictSubmodule_surjective`, `card_preimage_restrictSubmodule`,
    `map_uniformOfFintype_restrictSubmodule`, and `r`-tuple variants `restrictSubmoduleTuple*`.
  - Section 2.2 helpers (`lines 253–284`, Claims 2 and 3): `evalTuple*`,
    `card_filter_tuple_eval_eq_one`, `evalBox*`, `card_filter_tuple_evalBox_eq_one`,
    `linearIndependent_of_evalBox_eq_one`, `card_linearIndependent_pairs`.
-/

public section

open scoped Affine BigOperators

namespace Papers.arxiv_2011_09024

/-! ### Private Fiber-Counting Helpers for Surjective Linear Maps -/

section FiberCounting

private lemma card_filter_eq_of_surjective_linearMap
    {F M N : Type*} [Ring F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [Fintype M] [DecidableEq N]
    (L : M →ₗ[F] N) (hL : Function.Surjective L) (y : N) :
    (Finset.univ.filter fun x : M ↦ L x = y).card =
      (Finset.univ.filter fun x : M ↦ L x = 0).card := by
  obtain ⟨x₀, rfl⟩ := hL y
  refine Finset.card_bij (fun x _ ↦ x - x₀) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_sub, hx, sub_self]
  · intro x₁ _ x₂ _ h
    exact sub_left_injective h
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z + x₀, ?_, add_sub_cancel_right z x₀⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hz, zero_add]

private lemma card_filter_mul_card_eq_card_of_surjective_linearMap
    {F M N : Type*} [Ring F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [Fintype M] [Fintype N] [DecidableEq N]
    (L : M →ₗ[F] N) (hL : Function.Surjective L) (y : N) :
    (Finset.univ.filter fun x : M ↦ L x = y).card * Fintype.card N = Fintype.card M := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := L) (s := (Finset.univ : Finset M)) (t := (Finset.univ : Finset N))
    (fun _ _ ↦ Finset.mem_univ _)
  have hcongr :
      ∑ z : N, (Finset.univ.filter fun x : M ↦ L x = z).card =
        ∑ _z : N, (Finset.univ.filter fun x : M ↦ L x = y).card :=
    Finset.sum_congr rfl fun z _ ↦
      (card_filter_eq_of_surjective_linearMap L hL z).trans
        (card_filter_eq_of_surjective_linearMap L hL y).symm
  rw [Finset.card_univ] at hpart
  rw [hpart, hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma map_uniformFintype_of_surjective_linearMap
    {F M N : Type*} [Ring F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [Fintype M] [Fintype N] [Nonempty N]
    (L : M →ₗ[F] N) (hL : Function.Surjective L) :
    (PMF.uniformFintype M).map L = PMF.uniformFintype N := by
  classical
  have hM_pos : 0 < Fintype.card M := Fintype.card_pos
  have hN_pos : 0 < Fintype.card N := Fintype.card_pos
  have hM_ne : (Fintype.card M : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hN_ne : (Fintype.card N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hM_top : (Fintype.card M : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hN_top : (Fintype.card N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [PMF.uniformFintype_def, PMF.map_ofFintype]
  ext y
  rw [PMF.ofFintype_apply, PMF.uniformFintype_apply]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hfib :
      ((Finset.univ.filter fun x : M ↦ L x = y).card : ENNReal) * (Fintype.card N : ENNReal) =
        (Fintype.card M : ENNReal) := by
    exact_mod_cast card_filter_mul_card_eq_card_of_surjective_linearMap L hL y
  calc
    ((Finset.univ.filter fun x : M ↦ L x = y).card : ENNReal) * (Fintype.card M : ENNReal)⁻¹
      = (((Finset.univ.filter fun x : M ↦ L x = y).card : ENNReal) * (Fintype.card N : ENNReal)) *
          ((Fintype.card N : ENNReal)⁻¹ * (Fintype.card M : ENNReal)⁻¹) := by
          rw [mul_assoc, ← mul_assoc (Fintype.card N : ENNReal),
            ENNReal.mul_inv_cancel hN_ne hN_top, one_mul]
    _ = (Fintype.card M : ENNReal) * ((Fintype.card N : ENNReal)⁻¹ *
          (Fintype.card M : ENNReal)⁻¹) := by rw [hfib]
    _ = (Fintype.card N : ENNReal)⁻¹ := by
          rw [← mul_assoc, mul_comm (Fintype.card M : ENNReal), mul_assoc,
            ENNReal.mul_inv_cancel hM_ne hM_top, mul_one]

end FiberCounting

/-! ### 1. Restriction Map `restrictSubmodule` and Claim 1 -/

section Restriction

variable {F : Type*} [Field F] {d : ℕ} {V : Fin d → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

/-- Restriction of an `F`-multilinear form on `∀ i, V i` to a family of subspaces
`U i ≤ V i`, defined by precomposing with the subspace inclusion maps `(U i).subtype`. -/
def restrictSubmodule (U : ∀ i : Fin d, Submodule F (V i)) :
    MultilinearMap (RingHom.id F) V F →ₗ[F] MultilinearMap (RingHom.id F) (fun i ↦ U i) F :=
  MultilinearMap.compLinearMapₗ fun i ↦ (U i).subtype

/-- Definitional characterization of `restrictSubmodule`. -/
theorem restrictSubmodule_def (U : ∀ i : Fin d, Submodule F (V i))
    (T : MultilinearMap (RingHom.id F) V F) :
    restrictSubmodule U T = T.compLinearMap fun i ↦ (U i).subtype := by
  rfl

/-- Evaluating `restrictSubmodule U T` on a tuple `u : ∀ i, U i` returns `T` evaluated on the
coerced vectors `fun i ↦ (u i : V i)`. -/
@[simp, grind =]
theorem restrictSubmodule_apply (U : ∀ i : Fin d, Submodule F (V i))
    (T : MultilinearMap (RingHom.id F) V F) (u : ∀ i : Fin d, U i) :
    restrictSubmodule U T u = T fun i ↦ (u i : V i) := by
  rfl

/-- Over a field `F`, restricting multilinear forms to any family of subspaces `U i ≤ V i` is
surjective. -/
theorem restrictSubmodule_surjective (U : ∀ i : Fin d, Submodule F (V i)) :
    Function.Surjective (restrictSubmodule U) := by
  intro T'
  choose p hp using fun i : Fin d ↦
    LinearMap.exists_leftInverse_of_injective (U i).subtype (Submodule.ker_subtype (U i))
  refine ⟨T'.compLinearMap p, ?_⟩
  ext u
  have hpi : (fun i ↦ p i (u i : V i)) = u := by
    ext i
    exact congrArg Subtype.val (LinearMap.congr_fun (hp i) (u i))
  change T' (fun i ↦ p i (u i : V i)) = T' u
  rw [hpi]

/-- Over a finite field `F` and finite ambient spaces `V i`, every restricted multilinear form
`T'` has the same number of preimages under `restrictSubmodule U`. -/
theorem card_preimage_restrictSubmodule
    (U : ∀ i : Fin d, Submodule F (V i))
    [Fintype (MultilinearMap (RingHom.id F) V F)]
    [Fintype (MultilinearMap (RingHom.id F) (fun i ↦ U i) F)]
    [DecidableEq (MultilinearMap (RingHom.id F) (fun i ↦ U i) F)]
    (T' : MultilinearMap (RingHom.id F) (fun i ↦ U i) F) :
    (Finset.univ.filter fun T : MultilinearMap (RingHom.id F) V F ↦
        restrictSubmodule U T = T').card *
        Fintype.card (MultilinearMap (RingHom.id F) (fun i ↦ U i) F) =
      Fintype.card (MultilinearMap (RingHom.id F) V F) := by
  simpa using card_filter_mul_card_eq_card_of_surjective_linearMap
    (restrictSubmodule U) (restrictSubmodule_surjective U) T'

/-- **Claim 1**: Pushing forward the uniform distribution on
`MultilinearMap (RingHom.id F) V F` along `restrictSubmodule U` yields the uniform distribution on
`MultilinearMap (RingHom.id F) (fun i ↦ U i) F`. -/
theorem map_uniformOfFintype_restrictSubmodule
    (U : ∀ i : Fin d, Submodule F (V i))
    [Fintype (MultilinearMap (RingHom.id F) V F)]
    [Fintype (MultilinearMap (RingHom.id F) (fun i ↦ U i) F)] :
    (PMF.uniformFintype (MultilinearMap (RingHom.id F) V F)).map (restrictSubmodule U) =
      PMF.uniformFintype (MultilinearMap (RingHom.id F) (fun i ↦ U i) F) :=
  map_uniformFintype_of_surjective_linearMap
    (restrictSubmodule U) (restrictSubmodule_surjective U)

/-- Coordinatewise restriction of an `r`-tuple of multilinear forms to subspaces `U i ≤ V i`. -/
def restrictSubmoduleTuple (r : ℕ) (U : ∀ i : Fin d, Submodule F (V i)) :
    (Fin r → MultilinearMap (RingHom.id F) V F) →ₗ[F]
      (Fin r → MultilinearMap (RingHom.id F) (fun i ↦ U i) F) :=
  (restrictSubmodule U).compLeft (Fin r)

/-- Definitional characterization of `restrictSubmoduleTuple`. -/
theorem restrictSubmoduleTuple_def (r : ℕ) (U : ∀ i : Fin d, Submodule F (V i))
    (T : Fin r → MultilinearMap (RingHom.id F) V F) :
    restrictSubmoduleTuple r U T = fun k ↦ restrictSubmodule U (T k) := by
  rfl

/-- Evaluating `restrictSubmoduleTuple r U T` at index `k` gives `restrictSubmodule U (T k)`. -/
@[simp, grind =]
theorem restrictSubmoduleTuple_apply (r : ℕ) (U : ∀ i : Fin d, Submodule F (V i))
    (T : Fin r → MultilinearMap (RingHom.id F) V F) (k : Fin r) :
    restrictSubmoduleTuple r U T k = restrictSubmodule U (T k) := by
  rfl

/-- Coordinatewise restriction of an `r`-tuple of multilinear forms to `U i ≤ V i` is
surjective. -/
theorem restrictSubmoduleTuple_surjective (r : ℕ) (U : ∀ i : Fin d, Submodule F (V i)) :
    Function.Surjective (restrictSubmoduleTuple r U) := by
  intro T'
  choose T hT using fun k : Fin r ↦ restrictSubmodule_surjective U (T' k)
  exact ⟨T, funext hT⟩

/-- Every `r`-tuple `T'` of restricted multilinear forms has the same number of preimages under
`restrictSubmoduleTuple r U`. -/
theorem card_preimage_restrictSubmoduleTuple (r : ℕ)
    (U : ∀ i : Fin d, Submodule F (V i))
    [Fintype (Fin r → MultilinearMap (RingHom.id F) V F)]
    [Fintype (Fin r → MultilinearMap (RingHom.id F) (fun i ↦ U i) F)]
    [DecidableEq (MultilinearMap (RingHom.id F) (fun i ↦ U i) F)]
    (T' : Fin r → MultilinearMap (RingHom.id F) (fun i ↦ U i) F) :
    (Finset.univ.filter fun T : Fin r → MultilinearMap (RingHom.id F) V F ↦
        restrictSubmoduleTuple r U T = T').card *
        Fintype.card (Fin r → MultilinearMap (RingHom.id F) (fun i ↦ U i) F) =
      Fintype.card (Fin r → MultilinearMap (RingHom.id F) V F) := by
  simpa using card_filter_mul_card_eq_card_of_surjective_linearMap
    (restrictSubmoduleTuple r U) (restrictSubmoduleTuple_surjective r U) T'

/-- The `r`-tuple restriction of an independent uniformly random `r`-tuple of multilinear forms is
uniformly distributed on `Fin r → MultilinearMap F (fun i ↦ U i) F`. -/
theorem map_uniformOfFintype_restrictSubmoduleTuple (r : ℕ)
    (U : ∀ i : Fin d, Submodule F (V i))
    [Fintype (Fin r → MultilinearMap (RingHom.id F) V F)]
    [Fintype (Fin r → MultilinearMap (RingHom.id F) (fun i ↦ U i) F)] :
    (PMF.uniformFintype (Fin r → MultilinearMap (RingHom.id F) V F)).map
        (restrictSubmoduleTuple r U) =
      PMF.uniformFintype (Fin r → MultilinearMap (RingHom.id F) (fun i ↦ U i) F) :=
  map_uniformFintype_of_surjective_linearMap
    (restrictSubmoduleTuple r U) (restrictSubmoduleTuple_surjective r U)

end Restriction

/-! ### 2. Evaluation on Nonzero Tuples and Linearly Independent Pairs -/

section Evaluation

variable {F : Type*} [Field F] {d : ℕ} {V : Fin d → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

/-- Evaluation of an `F`-multilinear form `T : MultilinearMap F V F` at a fixed tuple
`v : ∀ i, V i`, as an `F`-linear functional `MultilinearMap F V F →ₗ[F] F`. -/
def evalTuple (v : ∀ i : Fin d, V i) : MultilinearMap (RingHom.id F) V F →ₗ[F] F where
  toFun T := T v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional characterization of `evalTuple`. -/
theorem evalTuple_def (v : ∀ i : Fin d, V i) (T : MultilinearMap (RingHom.id F) V F) :
    evalTuple v T = T v := by
  rfl

/-- Applying `evalTuple v` to a multilinear map `T` yields `T v`. -/
@[simp, grind =]
theorem evalTuple_apply (v : ∀ i : Fin d, V i) (T : MultilinearMap (RingHom.id F) V F) :
    evalTuple v T = T v := by
  rfl

/-- Evaluation at a tuple `v` whose coordinates are all nonzero is a surjective `F`-linear map
onto `F`. -/
theorem evalTuple_surjective (v : ∀ i : Fin d, V i) (hv : ∀ i, v i ≠ 0) :
    Function.Surjective (evalTuple (F := F) v) := by
  let U : ∀ i : Fin d, Submodule F (V i) := fun i ↦ F ∙ v i
  have hli : ∀ i : Fin d, LinearIndependent F (fun _ : Unit ↦ v i) := fun i ↦
    LinearIndependent.of_subsingleton () (hv i)
  let b : ∀ i : Fin d, Module.Basis Unit F (U i) := fun i ↦
    (Module.Basis.span (hli i)).map
      (LinearEquiv.ofEq _ _ (by simp [U, Set.range_const]))
  intro c
  let T' : MultilinearMap (RingHom.id F) (fun i ↦ U i) F :=
    (Module.Basis.multilinearMapCoordEquiv F b).symm (fun _ ↦ c)
  obtain ⟨T, hT⟩ := restrictSubmodule_surjective U T'
  refine ⟨T, ?_⟩
  have hu : (fun i ↦ ((b i () : U i) : V i)) = v := by
    ext i
    simp [b]
  calc
    evalTuple (F := F) v T = T v := rfl
    _ = T (fun i ↦ ((b i () : U i) : V i)) := by rw [hu]
    _ = restrictSubmodule U T (fun i ↦ b i ()) := rfl
    _ = T' (fun i ↦ b i ()) := by rw [hT]
    _ = (Module.Basis.multilinearMapCoordEquiv F b) T' (fun _ ↦ ()) := rfl
    _ = c := by simp [T']

/-- Over a finite field `F` and finite spaces `V i`, when every `v i ≠ 0`, the number of
multilinear forms taking value `c` at `v` satisfies
`#{T | T v = c} * |F| = |MultilinearMap F V F|`. -/
theorem card_filter_evalTuple_eq (v : ∀ i : Fin d, V i) [Fintype F] [DecidableEq F]
    [Fintype (MultilinearMap (RingHom.id F) V F)] (hv : ∀ i, v i ≠ 0) (c : F) :
    (Finset.univ.filter fun T : MultilinearMap (RingHom.id F) V F ↦ T v = c).card * Fintype.card F =
      Fintype.card (MultilinearMap (RingHom.id F) V F) := by
  exact card_filter_mul_card_eq_card_of_surjective_linearMap
    (evalTuple (F := F) v) (evalTuple_surjective v hv) c

/-- For an `r`-tuple of multilinear forms over `F` (`∀ i, v i ≠ 0`), the number of tuples
evaluating to `1` in every coordinate satisfies
`#{T | ∀ k, T k v = 1} * |F| ^ r = |Fin r → MultilinearMap F V F|`. -/
theorem card_filter_tuple_eval_eq_one (r : ℕ) [Fintype F] [DecidableEq F]
    [Fintype (Fin r → MultilinearMap (RingHom.id F) V F)]
    (v : ∀ i : Fin d, V i) (hv : ∀ i, v i ≠ 0) :
    (Finset.univ.filter fun T : Fin r → MultilinearMap (RingHom.id F) V F ↦ ∀ k, T k v = 1).card *
        Fintype.card F ^ r =
      Fintype.card (Fin r → MultilinearMap (RingHom.id F) V F) := by
  let L : (Fin r → MultilinearMap (RingHom.id F) V F) →ₗ[F] (Fin r → F) :=
    (evalTuple (F := F) v).compLeft (Fin r)
  have hL : Function.Surjective L := by
    intro y
    choose T hT using fun k : Fin r ↦ evalTuple_surjective v hv (y k)
    exact ⟨T, funext hT⟩
  have hfilt :
      (Finset.univ.filter fun T : Fin r → MultilinearMap (RingHom.id F) V F ↦ ∀ k, T k v = 1) =
        Finset.univ.filter fun T : Fin r → MultilinearMap (RingHom.id F) V F ↦ L T = fun _ ↦ 1 := by
    ext T
    simp [L, funext_iff]
  rw [hfilt]
  have hcard := card_filter_mul_card_eq_card_of_surjective_linearMap L hL (fun _ ↦ 1)
  simpa [Fintype.card_fun, Fintype.card_fin] using hcard

/-- Evaluation of an `F`-multilinear form `T` on all `2 ^ d` box vertices
`fun i ↦ if ε i then v₁ i else v₀ i` indexed by `ε : Fin d → Bool`. -/
def evalBox (v₀ v₁ : ∀ i : Fin d, V i) :
    MultilinearMap (RingHom.id F) V F →ₗ[F] ((Fin d → Bool) → F) where
  toFun T ε := T fun i ↦ if ε i then v₁ i else v₀ i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional characterization of `evalBox`. -/
theorem evalBox_def (v₀ v₁ : ∀ i : Fin d, V i) (T : MultilinearMap (RingHom.id F) V F) :
    evalBox v₀ v₁ T = fun ε ↦ T fun i ↦ if ε i then v₁ i else v₀ i := by
  rfl

/-- Evaluating `evalBox v₀ v₁ T` at `ε : Fin d → Bool`. -/
@[simp, grind =]
theorem evalBox_apply (v₀ v₁ : ∀ i : Fin d, V i) (T : MultilinearMap (RingHom.id F) V F)
    (ε : Fin d → Bool) :
    evalBox v₀ v₁ T ε = T fun i ↦ if ε i then v₁ i else v₀ i := by
  rfl

/-- When `v₀ i` and `v₁ i` are linearly independent for every coordinate `i : Fin d`, evaluating
multilinear forms on the `2 ^ d` box vertices `(v₀, v₁)` is surjective onto `(Fin d → Bool) → F`. -/
theorem evalBox_surjective (v₀ v₁ : ∀ i : Fin d, V i)
    (hli : ∀ i, LinearIndependent F ![v₀ i, v₁ i]) :
    Function.Surjective (evalBox (F := F) v₀ v₁) := by
  let U : ∀ i : Fin d, Submodule F (V i) := fun i ↦ Submodule.span F {v₀ i, v₁ i}
  have hspan : ∀ i : Fin d, Submodule.span F (Set.range ![v₀ i, v₁ i]) = U i := fun i ↦ by
    simp [U, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
  let b : ∀ i : Fin d, Module.Basis (Fin 2) F (U i) := fun i ↦
    (Module.Basis.span (hli i)).map (LinearEquiv.ofEq _ _ (hspan i))
  let eBool : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun j ↦ decide (j = 1)
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro j; fin_cases j <;> rfl }
  intro g
  let c : (∀ i : Fin d, Fin 2) → F := fun p ↦ g (fun i ↦ eBool.symm (p i))
  let T' : MultilinearMap (RingHom.id F) (fun i ↦ U i) F :=
    (Module.Basis.multilinearMapCoordEquiv F b).symm c
  obtain ⟨T, hT⟩ := restrictSubmodule_surjective U T'
  refine ⟨T, ?_⟩
  ext ε
  have hvec : (fun i : Fin d ↦ ((b i (eBool (ε i)) : U i) : V i)) =
      fun i : Fin d ↦ if ε i then v₁ i else v₀ i := by
    ext i
    cases ε i <;> simp [b, eBool]
  have hcoord :
      (Module.Basis.multilinearMapCoordEquiv F b) T' (fun i ↦ eBool (ε i)) =
        c (fun i ↦ eBool (ε i)) := by
    rw [LinearEquiv.apply_symm_apply]
  calc
    evalBox (F := F) v₀ v₁ T ε = T (fun i ↦ if ε i then v₁ i else v₀ i) := rfl
    _ = T (fun i ↦ ((b i (eBool (ε i)) : U i) : V i)) := by rw [hvec]
    _ = restrictSubmodule U T (fun i ↦ b i (eBool (ε i))) := rfl
    _ = T' (fun i ↦ b i (eBool (ε i))) := by rw [hT]
    _ = (Module.Basis.multilinearMapCoordEquiv F b) T' (fun i ↦ eBool (ε i)) := rfl
    _ = c (fun i ↦ eBool (ε i)) := hcoord
    _ = g ε := by simp [c]

/-- When `v₀ i` and `v₁ i` are linearly independent for every `i`, the number of multilinear
forms taking prescribed values `g : (Fin d → Bool) → F` on the `2 ^ d` box vertices satisfies
`#{T | evalBox v₀ v₁ T = g} * |F| ^ (2 ^ d) = |MultilinearMap F V F|`. -/
theorem card_filter_evalBox_eq (v₀ v₁ : ∀ i : Fin d, V i) [Fintype F] [DecidableEq F]
    [Fintype (MultilinearMap (RingHom.id F) V F)] (hli : ∀ i, LinearIndependent F ![v₀ i, v₁ i])
    (g : (Fin d → Bool) → F) :
    (Finset.univ.filter fun T : MultilinearMap (RingHom.id F) V F ↦ evalBox v₀ v₁ T = g).card *
        Fintype.card F ^ (2 ^ d) =
      Fintype.card (MultilinearMap (RingHom.id F) V F) := by
  have hcard := card_filter_mul_card_eq_card_of_surjective_linearMap
    (evalBox (F := F) v₀ v₁) (evalBox_surjective v₀ v₁ hli) g
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard

/-- For an `r`-tuple of multilinear forms and coordinatewise linearly independent pairs
`(v₀ i, v₁ i)`, the number of `r`-tuples taking value `1` on all `2 ^ d` box vertices satisfies
`#{T | ∀ k ε, T k (fun i ↦ if ε i then v₁ i else v₀ i) = 1} * |F| ^ (2 ^ d * r) =
|Fin r → MultilinearMap F V F|`. -/
theorem card_filter_tuple_evalBox_eq_one (r : ℕ) [Fintype F] [DecidableEq F]
    [Fintype (Fin r → MultilinearMap (RingHom.id F) V F)]
    (v₀ v₁ : ∀ i : Fin d, V i) (hli : ∀ i, LinearIndependent F ![v₀ i, v₁ i]) :
    (Finset.univ.filter fun T : Fin r → MultilinearMap (RingHom.id F) V F ↦
        ∀ (k : Fin r) (ε : Fin d → Bool),
          T k (fun i ↦ if ε i then v₁ i else v₀ i) = 1).card *
        Fintype.card F ^ (2 ^ d * r) =
      Fintype.card (Fin r → MultilinearMap (RingHom.id F) V F) := by
  let L : (Fin r → MultilinearMap (RingHom.id F) V F) →ₗ[F] (Fin r → (Fin d → Bool) → F) :=
    (evalBox (F := F) v₀ v₁).compLeft (Fin r)
  have hL : Function.Surjective L := by
    intro y
    choose T hT using fun k : Fin r ↦ evalBox_surjective v₀ v₁ hli (y k)
    exact ⟨T, funext hT⟩
  have hfilt :
      (Finset.univ.filter fun T : Fin r → MultilinearMap (RingHom.id F) V F ↦
          ∀ (k : Fin r) (ε : Fin d → Bool),
            T k (fun i ↦ if ε i then v₁ i else v₀ i) = 1) =
        Finset.univ.filter fun T : Fin r → MultilinearMap (RingHom.id F) V F ↦
          L T = fun _ _ ↦ 1 := by
    ext T
    simp [L, funext_iff]
  rw [hfilt]
  have hcard := card_filter_mul_card_eq_card_of_surjective_linearMap L hL (fun _ _ ↦ 1)
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul] using hcard

/-- **Collinearity exclusion**: if a multilinear map `T` evaluates to `1` on all `2 ^ d` box
vertices of `(v₀, v₁)` and `v₀ i ≠ v₁ i` for every `i`, then `v₀ i` and `v₁ i` are linearly
independent for every `i`. -/
theorem linearIndependent_of_evalBox_eq_one (T : MultilinearMap (RingHom.id F) V F)
    (v₀ v₁ : ∀ i : Fin d, V i)
    (hT : ∀ ε : Fin d → Bool, T (fun i ↦ if ε i then v₁ i else v₀ i) = 1)
    (hne : ∀ i : Fin d, v₀ i ≠ v₁ i) :
    ∀ i : Fin d, LinearIndependent F ![v₀ i, v₁ i] := by
  classical
  intro i
  have hv₀ : v₀ i ≠ 0 := by
    intro hz
    have h0 := hT (fun _ ↦ false)
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    have hzero : T v₀ = 0 := T.map_coord_zero i hz
    rw [hzero] at h0
    exact zero_ne_one h0
  rw [LinearIndependent.pair_iff' hv₀]
  intro a ha
  have h0 := hT (fun _ ↦ false)
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  have h1 := hT (fun j ↦ decide (j = i))
  have hupd : (fun j : Fin d ↦ if decide (j = i) = true then v₁ j else v₀ j) =
      Function.update v₀ i (a • v₀ i) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [ha]
    · simp [hj]
  rw [hupd] at h1
  have hmul : T (Function.update v₀ i (a • v₀ i)) = a * T (Function.update v₀ i (v₀ i)) := by
    simp [smul_eq_mul]
  rw [h1, Function.update_eq_self, h0, mul_one] at hmul
  have ha1 : a = 1 := hmul.symm
  rw [ha1, one_smul] at ha
  exact hne i ha

end Evaluation

section PairCounting

/-- Counting linearly independent ordered pairs in a finite vector space `W` over a finite field
`F`: there are `(|W| - 1) * (|W| - |F|)` linearly independent pairs `(x, y) : W × W`. -/
theorem card_linearIndependent_pairs (F W : Type*) [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W]
    [DecidablePred fun p : W × W ↦ LinearIndependent F ![p.1, p.2]] :
    (Finset.univ.filter fun p : W × W ↦ LinearIndependent F ![p.1, p.2]).card =
      (Fintype.card W - 1) * (Fintype.card W - Fintype.card F) := by
  classical
  let L : Finset W := Finset.univ.filter (· ≠ (0 : W))
  have hL_card : L.card = Fintype.card W - 1 := by
    have hcomp : L = (Finset.univ : Finset W) \ {0} := by
      ext x
      simp [L]
    rw [hcomp, Finset.card_sdiff]
    simp
  let fiber : W → Finset W := fun x ↦
    Finset.univ.filter fun y : W ↦ y ∉ Submodule.span F {x}
  have hfib_card : ∀ x ∈ L, (fiber x).card = Fintype.card W - Fintype.card F := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
    let S : Submodule F W := F ∙ x
    have hS_fin : Module.finrank F S = 1 := finrank_span_singleton hx0
    have hS_card : Fintype.card S = Fintype.card F := by
      have hnat : Nat.card S = Nat.card F ^ Module.finrank F S :=
        Module.natCard_eq_pow_finrank (K := F) (V := S)
      rw [hS_fin, pow_one, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hnat
      exact hnat
    have hcompl : Fintype.card (↥((S : Set W)ᶜ : Set W)) = Fintype.card W - Fintype.card S :=
      Fintype.card_compl_set (S : Set W)
    have hfib_eq : (fiber x).card = Fintype.card (↥((S : Set W)ᶜ : Set W)) := by
      rw [Fintype.card_subtype]
      congr 1
    rw [hfib_eq, hcompl, hS_card]
  have hbij :
      (Finset.univ.filter fun p : W × W ↦ LinearIndependent F ![p.1, p.2]).card =
        ∑ x ∈ L, (fiber x).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      have hli : LinearIndependent F ![x, y] := (Finset.mem_filter.mp hp).2
      have hx0 : x ≠ 0 := by
        simpa using hli.ne_zero 0
      have hy : y ∉ Submodule.span F {x} := by
        intro hmem
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨a, ha⟩ := hmem
        exact (LinearIndependent.pair_iff' hx0).mp hli a ha
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      cases h
      rfl
    · rintro ⟨x, y⟩ hxy
      rw [Finset.mem_sigma] at hxy
      have hx0 : x ≠ 0 := (Finset.mem_filter.mp hxy.1).2
      have hy : y ∉ Submodule.span F {x} := (Finset.mem_filter.mp hxy.2).2
      refine ⟨(x, y), ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [LinearIndependent.pair_iff' hx0]
      intro a ha
      exact hy (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
  rw [hbij, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, hL_card]

end PairCounting

end Papers.arxiv_2011_09024
