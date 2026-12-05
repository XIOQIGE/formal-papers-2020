module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Alvarez-Picallo, Jean-Simon Pacaud
   Lemay, "Cartesian Difference Categories", arXiv:2011.12600, https://arxiv.org/abs/2011.12600,
   DOI: https://doi.org/10.46298/lmcs-17(3:23)2021. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12600.Defs
public import Papers.arxiv_2011_12600.LinearMaps
public import Papers.arxiv_2011_12600.DifferentialAndChangeAction
public import Papers.arxiv_2011_12600.ExamplesSmoothModule
public import Papers.arxiv_2011_12600.ExamplesDiscreteStream
public import Papers.arxiv_2011_12600.TangentMonad
public import Papers.arxiv_2011_12600.Kleisli
import Mathlib.Tactic.Abel

/-!
# Section 6 Examples for the Tangent Bundle Monad, Linear Algebras, and Kleisli Category

This module formalizes the concrete examples in Section 6 of Mario Alvarez-Picallo and Jean-Simon
Pacaud Lemay, *Cartesian Difference Categories* (arXiv:2011.12600, LMCS 17(3):23, 2021), on
`EuclideanCat` (`SMOOTH`) and `AbBar` (`\overline{\mathsf{Ab}}`), together with counterexamples
and sharp repairs for three statement discrepancies in Section 6, under standard Lean axioms.

## Main declarations

* **Tangent bundle monad on `SMOOTH` (`EuclideanCat`)** (Example 6.1):
  `Papers.arxiv_2011_12600.euclidean_tangentMonad_obj`,
  `Papers.arxiv_2011_12600.euclidean_tangentMonad_map_apply`,
  `Papers.arxiv_2011_12600.euclidean_tangentMonad_η_apply`,
  `Papers.arxiv_2011_12600.euclidean_tangentMonad_μ_apply`.
* **Tangent bundle monad on `AbBar`** (Example 6.2):
  `Papers.arxiv_2011_12600.abBar_tangentMonad_obj`,
  `Papers.arxiv_2011_12600.abBar_tangentMonad_map_apply`,
  `Papers.arxiv_2011_12600.abBar_tangentMonad_η_apply`,
  `Papers.arxiv_2011_12600.abBar_tangentMonad_μ_apply`.
* **Linear `T`-algebras on `SMOOTH` (`EuclideanCat`)** (Example 6.5 and Erratum 3):
  `Papers.arxiv_2011_12600.euclideanScalarAct`,
  `Papers.arxiv_2011_12600.isCdCLinear_euclideanScalarAct`,
  `Papers.arxiv_2011_12600.euclideanScalarAct_unit`,
  `Papers.arxiv_2011_12600.erratum2_scalar_algebra_fails`,
  `Papers.arxiv_2011_12600.euclideanScalarAct_assoc_iff`,
  `Papers.arxiv_2011_12600.euclidean_linearTangentAlg_iff_exists_sq_zero`,
  `Papers.arxiv_2011_12600.euclideanLinearTangentAlgOfSqZero`,
  `Papers.arxiv_2011_12600.euclideanLinearTangentAlg_hom_iff`,
  `Papers.arxiv_2011_12600.euclideanShearCLM`,
  `Papers.arxiv_2011_12600.euclideanShearAlg`.
* **Linear `T`-algebras on `AbBar`** (Example 6.6 and Erratum 4):
  `Papers.arxiv_2011_12600.abBarEndoAct`,
  `Papers.arxiv_2011_12600.isCdCLinear_abBarEndoAct`,
  `Papers.arxiv_2011_12600.abBarEndoAct_unit`,
  `Papers.arxiv_2011_12600.abBarDoubleHom`,
  `Papers.arxiv_2011_12600.erratum3_nonidempotent_endomorphism_fails`,
  `Papers.arxiv_2011_12600.abBar_linearTangentAlg_iff_exists_idempotent`,
  `Papers.arxiv_2011_12600.abBarLinearTangentAlgOfIdem`,
  `Papers.arxiv_2011_12600.abBarLinearTangentAlg_hom_iff`,
  `Papers.arxiv_2011_12600.abBarProjFstHom`,
  `Papers.arxiv_2011_12600.abBarProjFstAlg`.
* **Kleisli category of `T` on `SMOOTH` (`EuclideanCat`)** (Example 6.9):
  `Papers.arxiv_2011_12600.euclidean_tangentKleisli_comp_apply`,
  `Papers.arxiv_2011_12600.euclidean_vectorField_comp`,
  `Papers.arxiv_2011_12600.euclidean_vectorField_comp_apply`.
* **Kleisli category of `T` on `AbBar`** (Example 6.10 and Erratum 5):
  `Papers.arxiv_2011_12600.abBar_tangentKleisli_comp_apply`,
  `Papers.arxiv_2011_12600.erratum4_kleisli_comp_counterexample`.
-/

public section

universe u

namespace Papers.arxiv_2011_12600

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open PaperLib.CategoryTheory (EuclideanCat)

/-! ### 1. Tangent bundle monad on `SMOOTH` (`EuclideanCat`) -/

section SmoothTangentMonad

/-- On `EuclideanCat`, the tangent bundle monad sends an object `E` to `E ⊗ E`. -/
theorem euclidean_tangentMonad_obj (E : EuclideanCat) :
    (tangentMonad EuclideanCat).obj E = E ⊗ E := by
  rfl

/-- On `EuclideanCat`, the tangent bundle monad acts on a smooth map `F : E ⟶ F'` by
`T(F)(x, y) = (F(x), D[F](x, y))`. -/
theorem euclidean_tangentMonad_map_apply {E E' : EuclideanCat} (F : E ⟶ E') (x y : E) :
    ((tangentMonad EuclideanCat).map F) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (F x, cartDeriv F (WithLp.toLp 2 (x, y))) := by
  change (lift (fst E E ≫ F) (diff F)) (WithLp.toLp 2 (x, y)) = _
  rw [EuclideanCat.lift_apply, EuclideanCat.comp_apply, EuclideanCat.fst_apply,
    euclidean_diff_eq_cartDeriv]

/-- On `EuclideanCat`, the unit of the tangent bundle monad sends `x` to `(x, 0)`. -/
theorem euclidean_tangentMonad_η_apply (E : EuclideanCat) (x : E) :
    ((tangentMonad EuclideanCat).η.app E) x = WithLp.toLp 2 (x, 0) := by
  change (tangentEta E) x = WithLp.toLp 2 (x, 0)
  rw [tangentEta_def, EuclideanCat.inlCart_apply]

/-- On `EuclideanCat`, since `ε = 0`, the multiplication of the tangent bundle monad sends
`((x, y), (z, w))` to `(x, y + z)`. -/
theorem euclidean_tangentMonad_μ_apply (E : EuclideanCat) (x y z w : E) :
    ((tangentMonad EuclideanCat).μ.app E)
        (WithLp.toLp 2 (WithLp.toLp 2 (x, y), WithLp.toLp 2 (z, w))) =
      WithLp.toLp 2 (x, y + z) := by
  change (tangentMu E) (WithLp.toLp 2 (WithLp.toLp 2 (x, y), WithLp.toLp 2 (z, w))) = _
  rw [tangentMu_def, euclidean_eps_eq_zero, EuclideanCat.lift_apply, EuclideanCat.comp_apply,
    EuclideanCat.fst_apply, EuclideanCat.fst_apply, EuclideanCat.add_apply, EuclideanCat.add_apply,
    EuclideanCat.comp_apply, EuclideanCat.fst_apply, EuclideanCat.snd_apply,
    EuclideanCat.comp_apply, EuclideanCat.snd_apply, EuclideanCat.fst_apply,
    EuclideanCat.zero_apply, add_zero]

end SmoothTangentMonad

/-! ### 2. Tangent bundle monad on `AbBar` -/

section AbBarTangentMonad

/-- On `AbBar`, the tangent bundle monad sends an abelian group `G` to `G ⊗ G`. -/
theorem abBar_tangentMonad_obj (G : AbBar.{u}) :
    (tangentMonad AbBar.{u}).obj G = G ⊗ G := by
  rfl

/-- On `AbBar`, the tangent bundle monad acts on a function `f : G ⟶ H` by
`T(f)(x, y) = (f x, f (x + y) - f x)`. -/
theorem abBar_tangentMonad_map_apply {G H : AbBar.{u}} (f : G ⟶ H) (x y : G) :
    ((tangentMonad AbBar.{u}).map f) (x, y) = (f x, f (x + y) - f x) := by
  change (lift (fst G G ≫ f) (diff f)) (x, y) = (f x, f (x + y) - f x)
  rw [AbBar.lift_apply, AbBar.comp_apply, AbBar.fst_apply, AbBar.diff_apply]

/-- On `AbBar`, the unit of the tangent bundle monad sends `x` to `(x, 0)`. -/
theorem abBar_tangentMonad_η_apply (G : AbBar.{u}) (x : G) :
    ((tangentMonad AbBar.{u}).η.app G) x = (x, 0) := by
  change (tangentEta G) x = (x, 0)
  rw [tangentEta_def, inlCart_def, AbBar.lift_apply, AbBar.id_apply, AbBar.zero_apply]

/-- On `AbBar`, since `ε = id`, the multiplication of the tangent bundle monad sends
`((x, y), (z, w))` to `(x, y + z + w)`. -/
theorem abBar_tangentMonad_μ_apply (G : AbBar.{u}) (x y z w : G) :
    ((tangentMonad AbBar.{u}).μ.app G) ((x, y), (z, w)) = (x, y + z + w) := by
  change (tangentMu G) ((x, y), (z, w)) = (x, y + z + w)
  rw [tangentMu_def, AbBar.eps_eq, AbBar.lift_apply, AbBar.comp_apply, AbBar.fst_apply,
    AbBar.fst_apply, AbBar.add_apply, AbBar.add_apply, AbBar.comp_apply, AbBar.fst_apply,
    AbBar.snd_apply, AbBar.comp_apply, AbBar.snd_apply, AbBar.fst_apply, AbBar.comp_apply,
    AbBar.snd_apply, AbBar.snd_apply]

end AbBarTangentMonad

/-! ### 3. Linear `T`-algebras on `SMOOTH` (`EuclideanCat`) -/

section SmoothLinearAlgebras

/-- The smooth linear map `ν_t : E ⊗ E ⟶ E` sending `(x, y) ↦ x + t • y`, testing the scalar
action formula claimed in the smooth linear `T`-algebra example. -/
noncomputable def euclideanScalarAct (E : EuclideanCat) (t : ℝ) : E ⊗ E ⟶ E :=
  fst E E + snd E E ≫ EuclideanCat.ofCLM (t • ContinuousLinearMap.id ℝ E)

/-- Definitional unfolding of `euclideanScalarAct`. -/
theorem euclideanScalarAct_def (E : EuclideanCat) (t : ℝ) :
    euclideanScalarAct E t =
      fst E E + snd E E ≫ EuclideanCat.ofCLM (t • ContinuousLinearMap.id ℝ E) := by
  rfl

/-- Pointwise evaluation of `euclideanScalarAct`: `ν_t(x, y) = x + t • y`. -/
@[simp]
theorem euclideanScalarAct_apply (E : EuclideanCat) (t : ℝ) (x y : E) :
    euclideanScalarAct E t (WithLp.toLp 2 (x, y)) = x + t • y := by
  rw [euclideanScalarAct_def, EuclideanCat.add_apply, EuclideanCat.fst_apply,
    EuclideanCat.comp_apply, EuclideanCat.snd_apply, EuclideanCat.ofCLM_apply]
  rfl

/-- For every scalar `t : ℝ`, `euclideanScalarAct E t` is linear in the Cartesian difference
category sense. -/
theorem isCdCLinear_euclideanScalarAct (E : EuclideanCat) (t : ℝ) :
    IsCdCLinear (euclideanScalarAct E t) := by
  rw [euclideanScalarAct_def]
  have hsmul : IsCdCLinear (EuclideanCat.ofCLM (t • ContinuousLinearMap.id ℝ E)) :=
    (euclidean_isCdCLinear_iff_exists_clm _).mpr ⟨t • ContinuousLinearMap.id ℝ E, rfl⟩
  exact (IsCdCLinear.fst E E).add ((IsCdCLinear.snd E E).comp hsmul)

/-- For every scalar `t : ℝ`, `euclideanScalarAct E t` satisfies the monad algebra unit law
`η_E ≫ ν_t = 𝟙 E`. -/
theorem euclideanScalarAct_unit (E : EuclideanCat) (t : ℝ) :
    (tangentMonad EuclideanCat).η.app E ≫ euclideanScalarAct E t = 𝟙 E := by
  change tangentEta E ≫ euclideanScalarAct E t = 𝟙 E
  apply EuclideanCat.hom_ext
  intro x
  rw [EuclideanCat.comp_apply]
  change euclideanScalarAct E t (((tangentMonad EuclideanCat).η.app E) x) = (𝟙 E : E ⟶ E) x
  rw [euclidean_tangentMonad_η_apply, euclideanScalarAct_apply, smul_zero, add_zero,
    EuclideanCat.id_apply]

/-- Pointwise evaluation of the left-hand side of the algebra associativity law for
`euclideanScalarAct E t`. -/
private theorem euclideanScalarAct_assoc_lhs (E : EuclideanCat) (t : ℝ) (x y z w : E) :
    ((tangentFunctor EuclideanCat).map (euclideanScalarAct E t) ≫ euclideanScalarAct E t)
        (WithLp.toLp 2 (WithLp.toLp 2 (x, y), WithLp.toLp 2 (z, w))) =
      x + t • y + t • z + (t * t) • w := by
  have hmap :
      (tangentFunctor EuclideanCat).map (euclideanScalarAct E t) =
        euclideanScalarAct E t ⊗ₘ euclideanScalarAct E t :=
    (isCdCLinear_euclideanScalarAct E t).tangentFunctor_map_eq
  change euclideanScalarAct E t
      (((tangentFunctor EuclideanCat).map (euclideanScalarAct E t))
        (WithLp.toLp 2 (WithLp.toLp 2 (x, y), WithLp.toLp 2 (z, w)))) = _
  rw [hmap, EuclideanCat.tensorHom_apply]
  change euclideanScalarAct E t
      (WithLp.toLp 2 (euclideanScalarAct E t (WithLp.toLp 2 (x, y)),
        euclideanScalarAct E t (WithLp.toLp 2 (z, w)))) = _
  rw [euclideanScalarAct_apply, euclideanScalarAct_apply, euclideanScalarAct_apply, smul_add,
    smul_smul, ← add_assoc]

/-- Pointwise evaluation of the right-hand side of the algebra associativity law for
`euclideanScalarAct E t`. -/
private theorem euclideanScalarAct_assoc_rhs (E : EuclideanCat) (t : ℝ) (x y z w : E) :
    (tangentMu E ≫ euclideanScalarAct E t)
        (WithLp.toLp 2 (WithLp.toLp 2 (x, y), WithLp.toLp 2 (z, w))) =
      x + t • y + t • z := by
  rw [EuclideanCat.comp_apply]
  change euclideanScalarAct E t
      (((tangentMonad EuclideanCat).μ.app E)
        (WithLp.toLp 2 (WithLp.toLp 2 (x, y), WithLp.toLp 2 (z, w)))) = _
  rw [euclidean_tangentMonad_μ_apply, euclideanScalarAct_apply, smul_add, add_assoc]

/-- Counterexample refuting the scalar linear `T`-algebra characterization on `EuclideanCat`:
on `ℝ^1` (`EuclideanCat.space 1`), the linear map `ν_1(x, y) = x + y` satisfies the monad unit law
but fails the monad algebra associativity law `T(ν_1) ≫ ν_1 = μ ≫ ν_1` (witnessed at
`((0, 0), (0, e_0))`, giving `e_0 ≠ 0`). -/
theorem erratum2_scalar_algebra_fails :
    (tangentMonad EuclideanCat).map (euclideanScalarAct (EuclideanCat.space 1) 1) ≫
        euclideanScalarAct (EuclideanCat.space 1) 1 ≠
      (tangentMonad EuclideanCat).μ.app (EuclideanCat.space 1) ≫
        euclideanScalarAct (EuclideanCat.space 1) 1 := by
  intro h
  have h' :
      (tangentFunctor EuclideanCat).map (euclideanScalarAct (EuclideanCat.space 1) 1) ≫
          euclideanScalarAct (EuclideanCat.space 1) 1 =
        tangentMu (EuclideanCat.space 1) ≫ euclideanScalarAct (EuclideanCat.space 1) 1 := h
  let e0 : EuclideanCat.space 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hev := congrArg
    (fun k : ((EuclideanCat.space 1 ⊗ EuclideanCat.space 1) ⊗
        (EuclideanCat.space 1 ⊗ EuclideanCat.space 1)) ⟶ EuclideanCat.space 1 ↦
      k (WithLp.toLp 2 (WithLp.toLp 2 ((0 : EuclideanCat.space 1), 0),
        WithLp.toLp 2 (0, e0)))) h'
  rw [euclideanScalarAct_assoc_lhs, euclideanScalarAct_assoc_rhs, smul_zero, add_zero, add_zero,
    mul_one, one_smul, zero_add] at hev
  have h0 : (e0 : EuclideanSpace ℝ (Fin 1)) 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hev
  simp [e0] at h0

/-- Sharp criterion for `euclideanScalarAct` on positive-dimensional Euclidean spaces:
`ν_t(x, y) = x + t • y` on `ℝ^{n + 1}` satisfies the monad algebra associativity law if and only if
`t = 0`. -/
theorem euclideanScalarAct_assoc_iff (n : ℕ) (t : ℝ) :
    ((tangentMonad EuclideanCat).map (euclideanScalarAct (EuclideanCat.space (n + 1)) t) ≫
        euclideanScalarAct (EuclideanCat.space (n + 1)) t =
      (tangentMonad EuclideanCat).μ.app (EuclideanCat.space (n + 1)) ≫
        euclideanScalarAct (EuclideanCat.space (n + 1)) t) ↔ t = 0 := by
  constructor
  · intro h
    have h' :
        (tangentFunctor EuclideanCat).map (euclideanScalarAct (EuclideanCat.space (n + 1)) t) ≫
            euclideanScalarAct (EuclideanCat.space (n + 1)) t =
          tangentMu (EuclideanCat.space (n + 1)) ≫
            euclideanScalarAct (EuclideanCat.space (n + 1)) t := h
    let e0 : EuclideanCat.space (n + 1) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    have hev := congrArg
      (fun k : ((EuclideanCat.space (n + 1) ⊗ EuclideanCat.space (n + 1)) ⊗
          (EuclideanCat.space (n + 1) ⊗ EuclideanCat.space (n + 1))) ⟶
            EuclideanCat.space (n + 1) ↦
        k (WithLp.toLp 2 (WithLp.toLp 2 ((0 : EuclideanCat.space (n + 1)), 0),
          WithLp.toLp 2 (0, e0)))) h'
    rw [euclideanScalarAct_assoc_lhs, euclideanScalarAct_assoc_rhs, smul_zero, add_zero, add_zero,
      zero_add] at hev
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) hev
    have hsq : t * t = 0 := by
      simpa [e0] using h0
    exact mul_self_eq_zero.mp hsq
  · rintro rfl
    change (tangentFunctor EuclideanCat).map (euclideanScalarAct (EuclideanCat.space (n + 1)) 0) ≫
        euclideanScalarAct (EuclideanCat.space (n + 1)) 0 =
      tangentMu (EuclideanCat.space (n + 1)) ≫
        euclideanScalarAct (EuclideanCat.space (n + 1)) 0
    apply EuclideanCat.hom_ext
    intro p
    let x : EuclideanCat.space (n + 1) := (WithLp.ofLp (WithLp.ofLp p).1).1
    let y : EuclideanCat.space (n + 1) := (WithLp.ofLp (WithLp.ofLp p).1).2
    let z : EuclideanCat.space (n + 1) := (WithLp.ofLp (WithLp.ofLp p).2).1
    let w : EuclideanCat.space (n + 1) := (WithLp.ofLp (WithLp.ofLp p).2).2
    have hp : p = WithLp.toLp 2 (WithLp.toLp 2 (x, y), WithLp.toLp 2 (z, w)) := rfl
    rw [hp, euclideanScalarAct_assoc_lhs, euclideanScalarAct_assoc_rhs]
    simp only [mul_zero, zero_smul, add_zero]

/-- Classification of linear `T`-algebras on `EuclideanCat`:
a smooth map `ν : E ⊗ E ⟶ E` is a linear `T`-algebra structure on `E` if and only if there exists
a square-zero continuous linear endomorphism `B : E →L[ℝ] E` (`B ∘ B = 0`) such that
`ν(x, y) = x + B(y)` for all `x, y : E`. -/
theorem euclidean_linearTangentAlg_iff_exists_sq_zero (E : EuclideanCat) (ν : E ⊗ E ⟶ E) :
    (IsCdCLinear ν ∧
      (tangentMonad EuclideanCat).η.app E ≫ ν = 𝟙 E ∧
      (tangentMonad EuclideanCat).map ν ≫ ν = (tangentMonad EuclideanCat).μ.app E ≫ ν) ↔
      ∃ B : E →L[ℝ] E, B.comp B = 0 ∧ ∀ x y : E, ν (WithLp.toLp 2 (x, y)) = x + B y := by
  constructor
  · rintro ⟨hlin, hunit, hassoc⟩
    obtain ⟨L, hL⟩ := (euclidean_isCdCLinear_iff_exists_clm ν).mp hlin
    have hinr_lin : IsCdCLinear (inrCart E E ≫ ν) := (IsCdCLinear.inrCart E E).comp hlin
    obtain ⟨B, hB⟩ := (euclidean_isCdCLinear_iff_exists_clm (inrCart E E ≫ ν)).mp hinr_lin
    have hformula : ∀ x y : E, ν (WithLp.toLp 2 (x, y)) = x + B y := by
      intro x y
      have hdecomp :
          (WithLp.toLp 2 (x, y) : ↥(E ⊗ E)) =
            WithLp.toLp 2 (x, (0 : E)) + WithLp.toLp 2 ((0 : E), y) := by
        apply WithLp.ofLp_injective (p := 2)
        ext <;> simp
      have hν_add :
          ν (WithLp.toLp 2 (x, y)) =
            ν (WithLp.toLp 2 (x, 0)) + ν (WithLp.toLp 2 (0, y)) := by
        rw [hL, EuclideanCat.ofCLM_apply, EuclideanCat.ofCLM_apply, EuclideanCat.ofCLM_apply,
          hdecomp, map_add]
      have hx : ν (WithLp.toLp 2 (x, 0)) = x := by
        have hunit' : tangentEta E ≫ ν = 𝟙 E := hunit
        have hx' := congrArg (fun k : E ⟶ E ↦ k x) hunit'
        rw [EuclideanCat.comp_apply, EuclideanCat.id_apply] at hx'
        change ν (((tangentMonad EuclideanCat).η.app E) x) = x at hx'
        rwa [euclidean_tangentMonad_η_apply] at hx'
      have hy : ν (WithLp.toLp 2 (0, y)) = B y := by
        have hy' := congrArg (fun k : E ⟶ E ↦ k y) hB
        simpa [EuclideanCat.comp_apply, EuclideanCat.inrCart_apply,
          EuclideanCat.ofCLM_apply] using hy'
      rw [hν_add, hx, hy]
    refine ⟨B, ?_, hformula⟩
    ext w
    have hmap : (tangentFunctor EuclideanCat).map ν = ν ⊗ₘ ν := hlin.tangentFunctor_map_eq
    have hassoc' : (tangentFunctor EuclideanCat).map ν ≫ ν = tangentMu E ≫ ν := hassoc
    have hev := congrArg
      (fun k : (E ⊗ E) ⊗ (E ⊗ E) ⟶ E ↦
        k (WithLp.toLp 2 (WithLp.toLp 2 ((0 : E), 0), WithLp.toLp 2 (0, w)))) hassoc'
    change ν (((tangentFunctor EuclideanCat).map ν)
        (WithLp.toLp 2 (WithLp.toLp 2 ((0 : E), 0), WithLp.toLp 2 (0, w)))) =
      ν (((tangentMonad EuclideanCat).μ.app E)
        (WithLp.toLp 2 (WithLp.toLp 2 ((0 : E), 0), WithLp.toLp 2 (0, w)))) at hev
    rw [hmap, EuclideanCat.tensorHom_apply, euclidean_tangentMonad_μ_apply] at hev
    change ν (WithLp.toLp 2 (ν (WithLp.toLp 2 (0, 0)), ν (WithLp.toLp 2 (0, w)))) =
      ν (WithLp.toLp 2 (0, 0 + 0)) at hev
    simp only [hformula, map_zero, add_zero, zero_add] at hev
    simpa [ContinuousLinearMap.comp_apply] using hev
  · rintro ⟨B, hBsq, hformula⟩
    have hν_eq : ν = fst E E + snd E E ≫ EuclideanCat.ofCLM B := by
      apply EuclideanCat.hom_ext
      intro p
      let x : E := (WithLp.ofLp p).1
      let y : E := (WithLp.ofLp p).2
      have hp : p = WithLp.toLp 2 (x, y) := rfl
      rw [hp, hformula, EuclideanCat.add_apply, EuclideanCat.fst_apply, EuclideanCat.comp_apply,
        EuclideanCat.snd_apply, EuclideanCat.ofCLM_apply]
    have hlin : IsCdCLinear ν := by
      rw [hν_eq]
      have hBlin : IsCdCLinear (EuclideanCat.ofCLM B) :=
        (euclidean_isCdCLinear_iff_exists_clm _).mpr ⟨B, rfl⟩
      exact (IsCdCLinear.fst E E).add ((IsCdCLinear.snd E E).comp hBlin)
    have hunit : (tangentMonad EuclideanCat).η.app E ≫ ν = 𝟙 E := by
      change tangentEta E ≫ ν = 𝟙 E
      apply EuclideanCat.hom_ext
      intro x
      rw [EuclideanCat.comp_apply, EuclideanCat.id_apply]
      change ν (((tangentMonad EuclideanCat).η.app E) x) = x
      rw [euclidean_tangentMonad_η_apply, hformula, map_zero, add_zero]
    have hassoc :
        (tangentMonad EuclideanCat).map ν ≫ ν = (tangentMonad EuclideanCat).μ.app E ≫ ν := by
      change (tangentFunctor EuclideanCat).map ν ≫ ν = tangentMu E ≫ ν
      have hmap : (tangentFunctor EuclideanCat).map ν = ν ⊗ₘ ν := hlin.tangentFunctor_map_eq
      apply EuclideanCat.hom_ext
      intro p
      let x : E := (WithLp.ofLp (WithLp.ofLp p).1).1
      let y : E := (WithLp.ofLp (WithLp.ofLp p).1).2
      let z : E := (WithLp.ofLp (WithLp.ofLp p).2).1
      let w : E := (WithLp.ofLp (WithLp.ofLp p).2).2
      have hp : p = WithLp.toLp 2 (WithLp.toLp 2 (x, y), WithLp.toLp 2 (z, w)) := rfl
      rw [hp]
      change ν (((tangentFunctor EuclideanCat).map ν)
          (WithLp.toLp 2 (WithLp.toLp 2 (x, y), WithLp.toLp 2 (z, w)))) =
        ν (((tangentMonad EuclideanCat).μ.app E)
          (WithLp.toLp 2 (WithLp.toLp 2 (x, y), WithLp.toLp 2 (z, w))))
      rw [hmap, EuclideanCat.tensorHom_apply, euclidean_tangentMonad_μ_apply]
      change ν (WithLp.toLp 2 (ν (WithLp.toLp 2 (x, y)), ν (WithLp.toLp 2 (z, w)))) =
        ν (WithLp.toLp 2 (x, y + z))
      have hBBw : B (B w) = 0 := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun k : E →L[ℝ] E ↦ k w) hBsq
      rw [hformula, hformula, hformula, hformula, map_add, hBBw, add_zero, map_add, add_assoc]
    exact ⟨hlin, hunit, hassoc⟩

/-- Construct a linear `T`-algebra in `LinearTangentAlg EuclideanCat` from any square-zero
continuous linear endomorphism `B : E →L[ℝ] E` (`B ∘ B = 0`), via `ν(x, y) = x + B(y)`. -/
@[expose]
noncomputable def euclideanLinearTangentAlgOfSqZero (E : EuclideanCat) (B : E →L[ℝ] E)
    (hB : B.comp B = 0) : LinearTangentAlg EuclideanCat :=
  let ν : E ⊗ E ⟶ E := fst E E + snd E E ≫ EuclideanCat.ofCLM B
  have hformula : ∀ x y : E, ν (WithLp.toLp 2 (x, y)) = x + B y := fun x y ↦ by
    simp [ν, EuclideanCat.add_apply, EuclideanCat.fst_apply, EuclideanCat.comp_apply,
      EuclideanCat.snd_apply, EuclideanCat.ofCLM_apply]
  have hprops := (euclidean_linearTangentAlg_iff_exists_sq_zero E ν).mpr ⟨B, hB, hformula⟩
  { alg :=
      { A := E
        a := ν
        unit := hprops.2.1
        assoc := hprops.2.2.symm }
    isLinear := hprops.1 }

/-- Pointwise evaluation of the structure morphism of `euclideanLinearTangentAlgOfSqZero`. -/
@[simp]
theorem euclideanLinearTangentAlgOfSqZero_a_apply (E : EuclideanCat) (B : E →L[ℝ] E)
    (hB : B.comp B = 0) (x y : E) :
    (euclideanLinearTangentAlgOfSqZero E B hB).alg.a (WithLp.toLp 2 (x, y)) = x + B y := by
  change (fst E E + snd E E ≫ EuclideanCat.ofCLM B) (WithLp.toLp 2 (x, y)) = x + B y
  rw [EuclideanCat.add_apply, EuclideanCat.fst_apply, EuclideanCat.comp_apply,
    EuclideanCat.snd_apply, EuclideanCat.ofCLM_apply]

/-- Explicit morphism characterization for linear `T`-algebras on `EuclideanCat`:
a smooth map `f : E ⟶ F` is a `T`-algebra morphism from `(E, B)` to `(F, B')` (`B² = 0`, `B'² = 0`)
if and only if `f (x + B y) = f x + B' (D[f](x, y))` for all `x, y : E`. -/
theorem euclideanLinearTangentAlg_hom_iff {E F : EuclideanCat}
    (B : E →L[ℝ] E) (hB : B.comp B = 0) (B' : F →L[ℝ] F) (hB' : B'.comp B' = 0) (f : E ⟶ F) :
    ((tangentMonad EuclideanCat).map f ≫ (euclideanLinearTangentAlgOfSqZero F B' hB').alg.a =
      (euclideanLinearTangentAlgOfSqZero E B hB).alg.a ≫ f) ↔
      ∀ x y : E, f (x + B y) = f x + B' (cartDeriv f (WithLp.toLp 2 (x, y))) := by
  constructor
  · intro h x y
    have hev := congrArg (fun k : E ⊗ E ⟶ F ↦ k (WithLp.toLp 2 (x, y))) h
    change (euclideanLinearTangentAlgOfSqZero F B' hB').alg.a
        (((tangentMonad EuclideanCat).map f) (WithLp.toLp 2 (x, y))) =
      f ((euclideanLinearTangentAlgOfSqZero E B hB).alg.a (WithLp.toLp 2 (x, y))) at hev
    rw [euclidean_tangentMonad_map_apply, euclideanLinearTangentAlgOfSqZero_a_apply] at hev
    change (fst F F + snd F F ≫ EuclideanCat.ofCLM B')
        (WithLp.toLp 2 (f x, cartDeriv f (WithLp.toLp 2 (x, y)))) = f (x + B y) at hev
    rw [EuclideanCat.add_apply, EuclideanCat.fst_apply, EuclideanCat.comp_apply,
      EuclideanCat.snd_apply, EuclideanCat.ofCLM_apply] at hev
    exact hev.symm
  · intro h
    apply EuclideanCat.hom_ext
    intro p
    let x : E := (WithLp.ofLp p).1
    let y : E := (WithLp.ofLp p).2
    have hp : p = WithLp.toLp 2 (x, y) := rfl
    rw [hp]
    change (euclideanLinearTangentAlgOfSqZero F B' hB').alg.a
        (((tangentMonad EuclideanCat).map f) (WithLp.toLp 2 (x, y))) =
      f ((euclideanLinearTangentAlgOfSqZero E B hB).alg.a (WithLp.toLp 2 (x, y)))
    rw [euclidean_tangentMonad_map_apply, euclideanLinearTangentAlgOfSqZero_a_apply]
    change (fst F F + snd F F ≫ EuclideanCat.ofCLM B')
        (WithLp.toLp 2 (f x, cartDeriv f (WithLp.toLp 2 (x, y)))) = f (x + B y)
    rw [EuclideanCat.add_apply, EuclideanCat.fst_apply, EuclideanCat.comp_apply,
      EuclideanCat.snd_apply, EuclideanCat.ofCLM_apply]
    exact (h x y).symm

/-- The 2×2 shear continuous linear map `B(x₀, x₁) = (x₁, 0)` on `EuclideanCat.space 2`. -/
noncomputable def euclideanShearCLM : EuclideanCat.space 2 →L[ℝ] EuclideanCat.space 2 :=
  ({ toFun := fun x ↦ WithLp.toLp 2 ![x 1, 0]
     map_add' := fun x y ↦ by
       ext i
       fin_cases i <;> simp
     map_smul' := fun r x ↦ by
       ext i
       fin_cases i <;> simp } :
    EuclideanCat.space 2 →ₗ[ℝ] EuclideanCat.space 2).toContinuousLinearMap

/-- First coordinate evaluation of `euclideanShearCLM`: `(B x)₀ = x₁`. -/
@[simp]
theorem euclideanShearCLM_apply_zero (x : EuclideanCat.space 2) :
    (euclideanShearCLM x : EuclideanSpace ℝ (Fin 2)) 0 = x 1 := by
  rfl

/-- Second coordinate evaluation of `euclideanShearCLM`: `(B x)₁ = 0`. -/
@[simp]
theorem euclideanShearCLM_apply_one (x : EuclideanCat.space 2) :
    (euclideanShearCLM x : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
  rfl

/-- The shear operator `euclideanShearCLM` satisfies `B ∘ B = 0`. -/
theorem euclideanShearCLM_comp_self :
    euclideanShearCLM.comp euclideanShearCLM = 0 := by
  ext x i
  fin_cases i
  · change (euclideanShearCLM (euclideanShearCLM x) : EuclideanSpace ℝ (Fin 2)) 0 = 0
    rw [euclideanShearCLM_apply_zero, euclideanShearCLM_apply_one]
  · change (euclideanShearCLM (euclideanShearCLM x) : EuclideanSpace ℝ (Fin 2)) 1 = 0
    rw [euclideanShearCLM_apply_one]

/-- The shear operator `euclideanShearCLM` is nonzero. -/
theorem euclideanShearCLM_ne_zero : euclideanShearCLM ≠ 0 := by
  intro h
  let e1 : EuclideanCat.space 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hev := congrArg (fun k : EuclideanCat.space 2 →L[ℝ] EuclideanCat.space 2 ↦
    (k e1 : EuclideanSpace ℝ (Fin 2)) 0) h
  rw [euclideanShearCLM_apply_zero] at hev
  simp [e1] at hev

/-- A nontrivial, non-zero linear `T`-algebra on `EuclideanCat.space 2` induced by the square-zero
shear operator `B(x₀, x₁) = (x₁, 0)`. -/
@[expose]
noncomputable def euclideanShearAlg : LinearTangentAlg EuclideanCat :=
  euclideanLinearTangentAlgOfSqZero (EuclideanCat.space 2) euclideanShearCLM
    euclideanShearCLM_comp_self

/-- The structure map of `euclideanShearAlg` differs from the trivial first projection `fst`. -/
theorem euclideanShearAlg_a_ne_fst :
    euclideanShearAlg.alg.a ≠ fst (EuclideanCat.space 2) (EuclideanCat.space 2) := by
  intro h
  let e1 : EuclideanCat.space 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hev := congrArg
    (fun k : EuclideanCat.space 2 ⊗ EuclideanCat.space 2 ⟶ EuclideanCat.space 2 ↦
      k (WithLp.toLp 2 ((0 : EuclideanCat.space 2), e1))) h
  have hev0 :
      (euclideanShearAlg.alg.a (WithLp.toLp 2 ((0 : EuclideanCat.space 2), e1)) :
        EuclideanCat.space 2) = (0 : EuclideanCat.space 2) + euclideanShearCLM e1 :=
    euclideanLinearTangentAlgOfSqZero_a_apply (EuclideanCat.space 2) euclideanShearCLM
      euclideanShearCLM_comp_self 0 e1
  have heq :
      (0 : EuclideanCat.space 2) + euclideanShearCLM e1 =
        (fst (EuclideanCat.space 2) (EuclideanCat.space 2))
          (WithLp.toLp 2 ((0 : EuclideanCat.space 2), e1)) :=
    hev0.symm.trans hev
  rw [EuclideanCat.fst_apply, zero_add] at heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  rw [euclideanShearCLM_apply_zero] at h0
  simp [e1] at h0

end SmoothLinearAlgebras

/-! ### 4. Linear `T`-algebras on `AbBar` -/

section AbBarLinearAlgebras

/-- The map `ν_e : G ⊗ G ⟶ G` in `AbBar` sending `(x, y) ↦ x + e y` for a group endomorphism
`e : G →+ G`. -/
def abBarEndoAct (G : AbBar.{u}) (e : G →+ G) : G ⊗ G ⟶ G :=
  fun p ↦ p.1 + e p.2

/-- Definitional unfolding of `abBarEndoAct`. -/
theorem abBarEndoAct_def (G : AbBar.{u}) (e : G →+ G) :
    abBarEndoAct G e = fun p ↦ p.1 + e p.2 := by
  rfl

/-- Pointwise evaluation of `abBarEndoAct`: `ν_e(x, y) = x + e(y)`. -/
@[simp]
theorem abBarEndoAct_apply (G : AbBar.{u}) (e : G →+ G) (x y : G) :
    abBarEndoAct G e (x, y) = x + e y := by
  rfl

/-- For every group endomorphism `e : G →+ G`, `abBarEndoAct G e` is linear in `AbBar`. -/
theorem isCdCLinear_abBarEndoAct (G : AbBar.{u}) (e : G →+ G) :
    IsCdCLinear (abBarEndoAct G e) := by
  rw [AbBar.isCdCLinear_iff_isAddMonoidHom]
  refine ⟨fun p q ↦ ?_, ?_⟩
  · change (p.1 + q.1) + e (p.2 + q.2) = (p.1 + e p.2) + (q.1 + e q.2)
    rw [map_add]
    abel
  · change (0 : G) + e 0 = 0
    rw [map_zero, add_zero]

/-- For every group endomorphism `e : G →+ G`, `abBarEndoAct G e` satisfies the monad algebra unit
law `η_G ≫ ν_e = 𝟙 G`. -/
theorem abBarEndoAct_unit (G : AbBar.{u}) (e : G →+ G) :
    (tangentMonad AbBar.{u}).η.app G ≫ abBarEndoAct G e = 𝟙 G := by
  change tangentEta G ≫ abBarEndoAct G e = 𝟙 G
  funext x
  rw [AbBar.comp_apply, AbBar.id_apply]
  change abBarEndoAct G e (((tangentMonad AbBar.{u}).η.app G) x) = x
  rw [abBar_tangentMonad_η_apply, abBarEndoAct_apply, map_zero, add_zero]

/-- Pointwise evaluation of the left-hand side of the algebra associativity law for
`abBarEndoAct G e`. -/
private theorem abBarEndoAct_assoc_lhs (G : AbBar.{u}) (e : G →+ G) (x y z w : G) :
    ((tangentFunctor AbBar.{u}).map (abBarEndoAct G e) ≫ abBarEndoAct G e) ((x, y), (z, w)) =
      x + e y + e z + e (e w) := by
  have hmap :
      (tangentFunctor AbBar.{u}).map (abBarEndoAct G e) =
        abBarEndoAct G e ⊗ₘ abBarEndoAct G e :=
    (isCdCLinear_abBarEndoAct G e).tangentFunctor_map_eq
  change abBarEndoAct G e
      (((tangentFunctor AbBar.{u}).map (abBarEndoAct G e)) ((x, y), (z, w))) = _
  rw [hmap, AbBar.tensorHom_apply, abBarEndoAct_apply, abBarEndoAct_apply, abBarEndoAct_apply,
    map_add]
  abel

/-- Pointwise evaluation of the right-hand side of the algebra associativity law for
`abBarEndoAct G e`. -/
private theorem abBarEndoAct_assoc_rhs (G : AbBar.{u}) (e : G →+ G) (x y z w : G) :
    (tangentMu G ≫ abBarEndoAct G e) ((x, y), (z, w)) =
      x + e y + e z + e w := by
  rw [AbBar.comp_apply]
  change abBarEndoAct G e (((tangentMonad AbBar.{u}).μ.app G) ((x, y), (z, w))) = _
  rw [abBar_tangentMonad_μ_apply, abBarEndoAct_apply, map_add, map_add]
  abel

/-- The group endomorphism `y ↦ 2 * y` on `AbBar.of ℤ`. -/
def abBarDoubleHom : AbBar.of ℤ →+ AbBar.of ℤ where
  toFun y := (2 : ℤ) * y
  map_zero' := mul_zero 2
  map_add' x y := mul_add 2 x y

/-- Pointwise evaluation of `abBarDoubleHom`. -/
@[simp]
theorem abBarDoubleHom_apply (y : ℤ) : abBarDoubleHom y = 2 * y := by
  rfl

/-- Counterexample refuting the arbitrary-endomorphism linear `T`-algebra characterization on
`AbBar`: on `ℤ` with `e(y) = 2 * y`, the linear map `ν_e(x, y) = x + 2 * y` satisfies the monad
unit law but fails associativity `T(ν_e) ≫ ν_e = μ_ℤ ≫ ν_e` (at `((0, 0), (0, 1))`, giving
`4 ≠ 2`). -/
theorem erratum3_nonidempotent_endomorphism_fails :
    (tangentMonad AbBar.{0}).map (abBarEndoAct (AbBar.of ℤ) abBarDoubleHom) ≫
        abBarEndoAct (AbBar.of ℤ) abBarDoubleHom ≠
      (tangentMonad AbBar.{0}).μ.app (AbBar.of ℤ) ≫
        abBarEndoAct (AbBar.of ℤ) abBarDoubleHom := by
  intro h
  have h' :
      (tangentFunctor AbBar.{0}).map (abBarEndoAct (AbBar.of ℤ) abBarDoubleHom) ≫
          abBarEndoAct (AbBar.of ℤ) abBarDoubleHom =
        tangentMu (AbBar.of ℤ) ≫ abBarEndoAct (AbBar.of ℤ) abBarDoubleHom := h
  have hev := congrFun h' (((0 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ)))
  rw [abBarEndoAct_assoc_lhs, abBarEndoAct_assoc_rhs] at hev
  change (0 : ℤ) + 2 * 0 + 2 * 0 + 2 * (2 * 1) = 0 + 2 * 0 + 2 * 0 + 2 * 1 at hev
  omega

/-- Classification of linear `T`-algebras on `AbBar`:
a map `ν : G ⊗ G ⟶ G` is a linear `T`-algebra structure on `G` if and only if there exists an
idempotent group endomorphism `e : G →+ G` (`e ∘ e = e`) such that `ν(x, y) = x + e(y)` for all
`x, y : G`. -/
theorem abBar_linearTangentAlg_iff_exists_idempotent (G : AbBar.{u}) (ν : G ⊗ G ⟶ G) :
    (IsCdCLinear ν ∧
      (tangentMonad AbBar.{u}).η.app G ≫ ν = 𝟙 G ∧
      (tangentMonad AbBar.{u}).map ν ≫ ν = (tangentMonad AbBar.{u}).μ.app G ≫ ν) ↔
      ∃ e : G →+ G, e.comp e = e ∧ ∀ x y : G, ν (x, y) = x + e y := by
  constructor
  · rintro ⟨hlin, hunit, hassoc⟩
    obtain ⟨hadd, hzero⟩ := (AbBar.isCdCLinear_iff_isAddMonoidHom ν).mp hlin
    let e : G →+ G :=
      { toFun := fun y ↦ ν (0, y)
        map_zero' := hzero
        map_add' := fun y₁ y₂ ↦ by
          have h := hadd ((0 : G), y₁) ((0 : G), y₂)
          change ν ((0 : G) + 0, y₁ + y₂) = ν (0, y₁) + ν (0, y₂) at h
          rwa [zero_add] at h }
    have hformula : ∀ x y : G, ν (x, y) = x + e y := by
      intro x y
      have hdecomp : ν (x, y) = ν (x, 0) + ν (0, y) := by
        have h := hadd (x, (0 : G)) ((0 : G), y)
        change ν (x + 0, 0 + y) = ν (x, 0) + ν (0, y) at h
        rwa [add_zero, zero_add] at h
      have hx : ν (x, 0) = x := by
        have hunit' : tangentEta G ≫ ν = 𝟙 G := hunit
        have hx' := congrFun hunit' x
        rw [AbBar.comp_apply, AbBar.id_apply] at hx'
        change ν (((tangentMonad AbBar.{u}).η.app G) x) = x at hx'
        rwa [abBar_tangentMonad_η_apply] at hx'
      rw [hdecomp, hx]
      rfl
    refine ⟨e, ?_, hformula⟩
    ext w
    have hmap : (tangentFunctor AbBar.{u}).map ν = ν ⊗ₘ ν := hlin.tangentFunctor_map_eq
    have hassoc' : (tangentFunctor AbBar.{u}).map ν ≫ ν = tangentMu G ≫ ν := hassoc
    have hev := congrFun hassoc' ((0, 0), (0, w))
    change ν (((tangentFunctor AbBar.{u}).map ν) ((0, 0), (0, w))) =
      ν (((tangentMonad AbBar.{u}).μ.app G) ((0, 0), (0, w))) at hev
    rw [hmap, AbBar.tensorHom_apply, abBar_tangentMonad_μ_apply] at hev
    change ν (ν (0, 0), ν (0, w)) = ν (0, 0 + 0 + w) at hev
    rw [hformula, hformula, hformula, hformula, map_zero, add_zero, zero_add, zero_add,
      zero_add, zero_add] at hev
    exact hev
  · rintro ⟨e, he, hformula⟩
    have hν_eq : ν = abBarEndoAct G e := funext fun p ↦ hformula p.1 p.2
    rw [hν_eq]
    refine ⟨isCdCLinear_abBarEndoAct G e, abBarEndoAct_unit G e, ?_⟩
    change (tangentFunctor AbBar.{u}).map (abBarEndoAct G e) ≫ abBarEndoAct G e =
      tangentMu G ≫ abBarEndoAct G e
    funext p
    obtain ⟨⟨x, y⟩, ⟨z, w⟩⟩ := p
    rw [abBarEndoAct_assoc_lhs, abBarEndoAct_assoc_rhs]
    have hew : e (e w) = e w := congrArg (fun k : G →+ G ↦ k w) he
    rw [hew]

/-- Construct a linear `T`-algebra in `LinearTangentAlg AbBar.{u}` from an idempotent group
endomorphism `e : G →+ G` (`e ∘ e = e`), via `ν(x, y) = x + e(y)`. -/
@[expose]
def abBarLinearTangentAlgOfIdem (G : AbBar.{u}) (e : G →+ G) (he : e.comp e = e) :
    LinearTangentAlg AbBar.{u} :=
  have hprops :=
    (abBar_linearTangentAlg_iff_exists_idempotent G (abBarEndoAct G e)).mpr
      ⟨e, he, abBarEndoAct_apply G e⟩
  { alg :=
      { A := G
        a := abBarEndoAct G e
        unit := hprops.2.1
        assoc := hprops.2.2.symm }
    isLinear := hprops.1 }

/-- Pointwise evaluation of the structure morphism of `abBarLinearTangentAlgOfIdem`. -/
@[simp]
theorem abBarLinearTangentAlgOfIdem_a_apply (G : AbBar.{u}) (e : G →+ G) (he : e.comp e = e)
    (x y : G) :
    (abBarLinearTangentAlgOfIdem G e he).alg.a (x, y) = x + e y := by
  exact abBarEndoAct_apply G e x y

/-- Explicit morphism characterization for linear `T`-algebras on `AbBar`:
a function `f : G ⟶ H` is a `T`-algebra morphism from `(G, e)` to `(H, e')` (`e² = e`, `e'² = e'`)
if and only if `f (x + e y) = f x + e' (f (x + y)) - e' (f x)` for all `x, y : G`. -/
theorem abBarLinearTangentAlg_hom_iff {G H : AbBar.{u}}
    (e : G →+ G) (he : e.comp e = e) (e' : H →+ H) (he' : e'.comp e' = e') (f : G ⟶ H) :
    ((tangentMonad AbBar.{u}).map f ≫ (abBarLinearTangentAlgOfIdem H e' he').alg.a =
      (abBarLinearTangentAlgOfIdem G e he).alg.a ≫ f) ↔
      ∀ x y : G, f (x + e y) = f x + e' (f (x + y)) - e' (f x) := by
  constructor
  · intro h x y
    have hev := congrFun h (x, y)
    change (abBarLinearTangentAlgOfIdem H e' he').alg.a
        (((tangentMonad AbBar.{u}).map f) (x, y)) =
      f ((abBarLinearTangentAlgOfIdem G e he).alg.a (x, y)) at hev
    rw [abBar_tangentMonad_map_apply, abBarLinearTangentAlgOfIdem_a_apply] at hev
    change abBarEndoAct H e' (f x, f (x + y) - f x) = f (x + e y) at hev
    rw [abBarEndoAct_apply, map_sub, ← add_sub_assoc] at hev
    exact hev.symm
  · intro h
    funext p
    change (abBarLinearTangentAlgOfIdem H e' he').alg.a
        (((tangentMonad AbBar.{u}).map f) (p.1, p.2)) =
      f ((abBarLinearTangentAlgOfIdem G e he).alg.a (p.1, p.2))
    rw [abBar_tangentMonad_map_apply, abBarLinearTangentAlgOfIdem_a_apply]
    change abBarEndoAct H e' (f p.1, f (p.1 + p.2) - f p.1) = f (p.1 + e p.2)
    rw [abBarEndoAct_apply, map_sub, ← add_sub_assoc]
    exact (h p.1 p.2).symm

/-- The projection endomorphism `e(a, b) = (a, 0)` on `AbBar.of (ℤ × ℤ)`. -/
def abBarProjFstHom : AbBar.of (ℤ × ℤ) →+ AbBar.of (ℤ × ℤ) :=
  (AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ)

/-- Pointwise evaluation of `abBarProjFstHom`. -/
@[simp]
theorem abBarProjFstHom_apply (a b : ℤ) : abBarProjFstHom (a, b) = (a, 0) := by
  rfl

/-- `abBarProjFstHom` is idempotent: `e ∘ e = e`. -/
theorem abBarProjFstHom_comp_self :
    abBarProjFstHom.comp abBarProjFstHom = abBarProjFstHom := by
  ext p <;> rfl

/-- `abBarProjFstHom` is nonzero. -/
theorem abBarProjFstHom_ne_zero : abBarProjFstHom ≠ 0 := by
  intro h
  have h1 := congrArg (fun k : AbBar.of (ℤ × ℤ) →+ AbBar.of (ℤ × ℤ) ↦ (k (1, 0)).1) h
  change (1 : ℤ) = 0 at h1
  omega

/-- `abBarProjFstHom` is not the identity endomorphism. -/
theorem abBarProjFstHom_ne_id : abBarProjFstHom ≠ AddMonoidHom.id (AbBar.of (ℤ × ℤ)) := by
  intro h
  have h1 := congrArg (fun k : AbBar.of (ℤ × ℤ) →+ AbBar.of (ℤ × ℤ) ↦ (k (0, 1)).2) h
  change (0 : ℤ) = 1 at h1
  omega

/-- A nontrivial linear `T`-algebra on `AbBar.of (ℤ × ℤ)` induced by the non-zero, non-identity
idempotent endomorphism `e(a, b) = (a, 0)`. -/
@[expose]
def abBarProjFstAlg : LinearTangentAlg AbBar.{0} :=
  abBarLinearTangentAlgOfIdem (AbBar.of (ℤ × ℤ)) abBarProjFstHom abBarProjFstHom_comp_self

end AbBarLinearAlgebras

/-! ### 5. Kleisli category of `T` on `SMOOTH` (`EuclideanCat`) -/

section SmoothKleisli

/-- Explicit pointwise Kleisli composition formula on `EuclideanCat` (`SMOOTH`):
for paired Kleisli maps `F = ⟨F₀, F₁⟩ : A ⟶ B` and `G = ⟨G₀, G₁⟩ : B ⟶ D`,
`(F ≫^T G)(x) = (G₀(F₀(x)), D[G₀](F₀(x), F₁(x)) + G₁(F₀(x)))`. -/
theorem euclidean_tangentKleisli_comp_apply {A B D : EuclideanCat}
    (F₀ F₁ : A ⟶ B) (G₀ G₁ : B ⟶ D) (x : A) :
    TangentKleisli.toBase (A := TangentKleisli.mk A) (B := TangentKleisli.mk D)
        ((lift F₀ F₁ : TangentKleisli.mk A ⟶ TangentKleisli.mk B) ≫
          (lift G₀ G₁ : TangentKleisli.mk B ⟶ TangentKleisli.mk D)) x =
      WithLp.toLp 2 (G₀ (F₀ x), cartDeriv G₀ (WithLp.toLp 2 (F₀ x, F₁ x)) + G₁ (F₀ x)) := by
  rw [TangentKleisli.comp_lift_eq, euclidean_eps_eq_zero, add_zero, euclidean_diff_eq_cartDeriv]
  change (lift (F₀ ≫ G₀) (lift F₀ F₁ ≫ cartDeriv G₀ + F₀ ≫ G₁)) x = _
  rw [EuclideanCat.lift_apply, EuclideanCat.comp_apply, EuclideanCat.add_apply,
    EuclideanCat.comp_apply, EuclideanCat.lift_apply, EuclideanCat.comp_apply]

/-- Composition of vector fields `⟨𝟙 E, v⟩` and `⟨𝟙 E, w⟩` in `TangentKleisli EuclideanCat`
adds their vector-field components: `⟨𝟙 E, v⟩ ≫^T ⟨𝟙 E, w⟩ = ⟨𝟙 E, v + w⟩`. -/
theorem euclidean_vectorField_comp {E : EuclideanCat} (v w : E ⟶ E) :
    ((lift (𝟙 E) v : TangentKleisli.mk E ⟶ TangentKleisli.mk E) ≫
      (lift (𝟙 E) w : TangentKleisli.mk E ⟶ TangentKleisli.mk E) :
        TangentKleisli.mk E ⟶ TangentKleisli.mk E) =
      lift (𝟙 E) (v + w) := by
  rw [TangentKleisli.comp_lift_eq, euclidean_eps_eq_zero, add_zero, diff_id, lift_snd,
    Category.id_comp, Category.id_comp]

/-- Pointwise evaluation of the Kleisli composite of two vector fields `⟨𝟙 E, v⟩` and `⟨𝟙 E, w⟩`
on `EuclideanCat`: `(⟨𝟙 E, v⟩ ≫^T ⟨𝟙 E, w⟩)(x) = (x, v(x) + w(x))`. -/
theorem euclidean_vectorField_comp_apply {E : EuclideanCat} (v w : E ⟶ E) (x : E) :
    TangentKleisli.toBase (A := TangentKleisli.mk E) (B := TangentKleisli.mk E)
        ((lift (𝟙 E) v : TangentKleisli.mk E ⟶ TangentKleisli.mk E) ≫
          (lift (𝟙 E) w : TangentKleisli.mk E ⟶ TangentKleisli.mk E)) x =
      WithLp.toLp 2 (x, v x + w x) := by
  rw [euclidean_vectorField_comp]
  change (lift (𝟙 E) (v + w)) x = WithLp.toLp 2 (x, v x + w x)
  rw [EuclideanCat.lift_apply, EuclideanCat.id_apply, EuclideanCat.add_apply]

end SmoothKleisli

/-! ### 6. Kleisli category of `T` on `AbBar` -/

section AbBarKleisli

/-- Explicit pointwise Kleisli composition formula on `AbBar`:
for paired Kleisli maps `f = ⟨f₀, f₁⟩ : G ⟶ H` and `g = ⟨g₀, g₁⟩ : H ⟶ K`,
`(f ≫^T g)(x) = (g₀(f₀(x)), g₀(f₀(x) + f₁(x)) - g₀(f₀(x)) + g₁(f₀(x) + f₁(x)))`. -/
theorem abBar_tangentKleisli_comp_apply {G H K : AbBar.{u}}
    (f₀ f₁ : G ⟶ H) (g₀ g₁ : H ⟶ K) (x : G) :
    TangentKleisli.toBase (A := TangentKleisli.mk G) (B := TangentKleisli.mk K)
        ((lift f₀ f₁ : TangentKleisli.mk G ⟶ TangentKleisli.mk H) ≫
          (lift g₀ g₁ : TangentKleisli.mk H ⟶ TangentKleisli.mk K)) x =
      (g₀ (f₀ x), g₀ (f₀ x + f₁ x) - g₀ (f₀ x) + g₁ (f₀ x + f₁ x)) := by
  rw [TangentKleisli.comp_lift_eq, AbBar.eps_eq]
  change (lift (f₀ ≫ g₀) (lift f₀ f₁ ≫ diff g₀ + (f₀ + f₁) ≫ g₁)) x = _
  rw [AbBar.lift_apply, AbBar.comp_apply, AbBar.add_apply, AbBar.comp_apply, AbBar.lift_apply,
    AbBar.diff_apply, AbBar.comp_apply, AbBar.add_apply]

/-- Counterexample showing that the unperturbed second-slot Kleisli composition formula fails on
`AbBar`: for `f = ⟨0, 1⟩` and `g = ⟨0, id⟩` on `AbBar.of ℤ`, the true Kleisli composite evaluates
at `0` to `(0, 1)`, whereas `(g₀(f₀(0)), g₀(f₀(0) + f₁(0)) - g₀(f₀(0)) + g₁(f₀(0)))` evaluates to
`(0, 0) ≠ (0, 1)`. -/
theorem erratum4_kleisli_comp_counterexample :
    let f₀ : AbBar.of ℤ ⟶ AbBar.of ℤ := fun _ ↦ 0
    let f₁ : AbBar.of ℤ ⟶ AbBar.of ℤ := fun _ ↦ 1
    let g₀ : AbBar.of ℤ ⟶ AbBar.of ℤ := fun _ ↦ 0
    let g₁ : AbBar.of ℤ ⟶ AbBar.of ℤ := fun x ↦ x
    TangentKleisli.toBase
        (A := TangentKleisli.mk (AbBar.of ℤ)) (B := TangentKleisli.mk (AbBar.of ℤ))
        ((lift f₀ f₁ : TangentKleisli.mk (AbBar.of ℤ) ⟶ TangentKleisli.mk (AbBar.of ℤ)) ≫
          (lift g₀ g₁ : TangentKleisli.mk (AbBar.of ℤ) ⟶ TangentKleisli.mk (AbBar.of ℤ)))
        (0 : ℤ) = ((0 : ℤ), (1 : ℤ)) ∧
      (g₀ (f₀ (0 : ℤ)), g₀ (f₀ (0 : ℤ) + f₁ (0 : ℤ)) - g₀ (f₀ (0 : ℤ)) + g₁ (f₀ (0 : ℤ))) =
        ((0 : ℤ), (0 : ℤ)) ∧
      TangentKleisli.toBase
          (A := TangentKleisli.mk (AbBar.of ℤ)) (B := TangentKleisli.mk (AbBar.of ℤ))
          ((lift f₀ f₁ : TangentKleisli.mk (AbBar.of ℤ) ⟶ TangentKleisli.mk (AbBar.of ℤ)) ≫
            (lift g₀ g₁ : TangentKleisli.mk (AbBar.of ℤ) ⟶ TangentKleisli.mk (AbBar.of ℤ)))
          (0 : ℤ) ≠
        (g₀ (f₀ (0 : ℤ)), g₀ (f₀ (0 : ℤ) + f₁ (0 : ℤ)) - g₀ (f₀ (0 : ℤ)) + g₁ (f₀ (0 : ℤ))) := by
  dsimp only
  rw [abBar_tangentKleisli_comp_apply]
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro h
  have h2 : (1 : ℤ) = 0 := by
    simpa using congrArg Prod.snd h
  omega

end AbBarKleisli

end Papers.arxiv_2011_12600
