module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, "Extended
   cyclic codes, maximal arcs and ovoids", arXiv:2012.09399, https://arxiv.org/abs/2012.09399.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.ProjectiveMultiset
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.RingTheory.Norm.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.ParityExtension
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Shared Definitions for Extended Cyclic Codes, Maximal Arcs, and Ovoids

Core canonical-carrier definitions and `@[simp]`/`_def` APIs for formalizing `arXiv:2012.09399v2`
(`main.tex`) under standard Lean axioms:

1. **Polar coordinates on quadratic extensions**: `unitCircle`, `unitCircleSubgroup`, basis-induced
   isomorphism `kfLinearEquiv : (K × F) ≃ₗ[F] (Fin 3 → F)`, projective isomorphism
   `kfProjEquiv : ℙ F (K × F) ≃ ℙ F (Fin 3 → F)`, and affine/infinity points `affineFieldPoint`,
   `inftyFieldPoint`, `affineToProj3`.
2. **Projective plane arcs, ovals, and hyperovals in `ℙ F (Fin 3 → F)`**: `IsOval`, `IsHyperoval`,
   `IsRegularHyperoval`, `IsArc`, `IsMaximalArc`.
3. **Projective three-space caps, ovoids, and quadrics in `ℙ F (Fin 4 → F)`**: `IsKCap`,
   `IsOvoid`, `hyperbolicQuadForm`, `ellipticQuadForm`, `IsHyperbolicQuadric`, `IsEllipticQuadric`.
4. **Linear and extended cyclic codes**: `pointSetMultiset`, `pointSetCode`, `IsPointSetCode`,
   `IsExtendedCyclicCode`, `IsOvoidCode`, and equivalence bridges to `TauCeti.PointMultiset`.

## Main declarations

* `Papers.«arxiv-2012.09399».unitCircle`, `Papers.«arxiv-2012.09399».unitCircleSubgroup`
* `Papers.«arxiv-2012.09399».polarBasis`, `Papers.«arxiv-2012.09399».kfLinearEquiv`,
  `Papers.«arxiv-2012.09399».kfProjEquiv`, `Papers.«arxiv-2012.09399».affineFieldPoint`,
  `Papers.«arxiv-2012.09399».inftyFieldPoint`, `Papers.«arxiv-2012.09399».affineToProj3`
* `Papers.«arxiv-2012.09399».IsOval`, `Papers.«arxiv-2012.09399».IsHyperoval`,
  `Papers.«arxiv-2012.09399».IsRegularHyperoval`, `Papers.«arxiv-2012.09399».IsArc`,
  `Papers.«arxiv-2012.09399».IsMaximalArc`
* `Papers.«arxiv-2012.09399».IsKCap`, `Papers.«arxiv-2012.09399».IsOvoid`,
  `Papers.«arxiv-2012.09399».hyperbolicQuadForm`, `Papers.«arxiv-2012.09399».ellipticQuadForm`,
  `Papers.«arxiv-2012.09399».IsHyperbolicQuadric`, `Papers.«arxiv-2012.09399».IsEllipticQuadric`
* `Papers.«arxiv-2012.09399».pointSetMultiset`, `Papers.«arxiv-2012.09399».pointSetCodeEquiv`,
  `Papers.«arxiv-2012.09399».pointSetCode`, `Papers.«arxiv-2012.09399».IsPointSetCode`,
  `Papers.«arxiv-2012.09399».IsExtendedCyclicCode`, `Papers.«arxiv-2012.09399».IsOvoidCode`

## Source correspondence

* `main.tex` (`arXiv:2012.09399v2`): Sections 2–5 (`sec-prelim`, `sec-hyperovals`, `sec-arcs`,
  `sec-ovoids`).
-/

public section

namespace Papers.arxiv_2012_09399

open Matrix Polynomial Set TauCeti
open scoped LinearAlgebra.Projectivization

/-! ### 1. Polar Coordinates and Quadratic-Extension Plane Representation -/

section PolarSetup

section Explicit

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

/-- The unit circle `S = {u ∈ K | N_{K/F}(u) = 1}` of elements of relative norm `1`. -/
noncomputable def unitCircle : Set K := {u : K | Algebra.norm F u = 1}

/-- Definitional unfolding of `unitCircle`. -/
theorem unitCircle_def : unitCircle F K = {u : K | Algebra.norm F u = 1} := (rfl)

/-- The unit circle as a multiplicative subgroup of `Kˣ`. -/
noncomputable def unitCircleSubgroup : Subgroup Kˣ :=
  (Units.map (Algebra.norm F (S := K) : K →* F)).ker

/-- Definitional unfolding of `unitCircleSubgroup`. -/
theorem unitCircleSubgroup_def :
    unitCircleSubgroup F K = (Units.map (Algebra.norm F (S := K) : K →* F)).ker := (rfl)

end Explicit

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

@[simp, grind =]
theorem mem_unitCircle {u : K} : u ∈ unitCircle F K ↔ Algebra.norm F u = 1 := Iff.rfl

@[simp, grind =]
theorem mem_unitCircleSubgroup {u : Kˣ} :
    u ∈ unitCircleSubgroup F K ↔ Algebra.norm F (u : K) = 1 := by
  simp [unitCircleSubgroup_def, MonoidHom.mem_ker, Units.ext_iff]

/-- Membership in `unitCircleSubgroup F K` is equivalent to underlying unit membership in
`unitCircle F K`. -/
theorem mem_unitCircleSubgroup_iff_mem_unitCircle {u : Kˣ} :
    u ∈ unitCircleSubgroup F K ↔ (u : K) ∈ unitCircle F K := by
  rw [mem_unitCircleSubgroup, mem_unitCircle]

/-- Every element of `unitCircle F K` is nonzero when `K / F` is finite. -/
theorem ne_zero_of_mem_unitCircle [FiniteDimensional F K] {u : K}
    (hu : u ∈ unitCircle F K) : u ≠ 0 := by
  intro h0
  rw [mem_unitCircle, h0, Algebra.norm_zero] at hu
  exact zero_ne_one hu

end PolarSetup

section BasisBridge

section ImplicitBK

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma linearIndependent_one_xi {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K)) :
    LinearIndependent F ![ (1 : K), ξ ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : c 0 • (1 : K) + c 1 • ξ = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have hc1 : c 1 = 0 := by
    by_contra hne
    have hxi : ξ = algebraMap F K (- (c 1)⁻¹ * c 0) := by
      rw [Algebra.algebraMap_eq_smul_one]
      have hsub : c 1 • ξ = - (c 0 • (1 : K)) := eq_neg_of_add_eq_zero_right h1
      calc ξ = (c 1)⁻¹ • (c 1 • ξ) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (c 1)⁻¹ • (- (c 0 • (1 : K))) := by rw [hsub]
        _ = (- (c 1)⁻¹ * c 0) • (1 : K) := by
          rw [smul_neg, smul_smul, neg_mul, neg_smul]
    exact hξ ⟨-(c 1)⁻¹ * c 0, hxi.symm⟩
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero, Algebra.smul_def, mul_one] at h1
    exact (algebraMap F K).injective (by simpa using h1)
  intro i
  fin_cases i <;> assumption

private lemma span_one_xi_eq_top {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) :
    ⊤ ≤ Submodule.span F (Set.range ![ (1 : K), ξ ]) := by
  have hfin : FiniteDimensional F K :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F K)
  have hcard : Module.finrank F (Submodule.span F (Set.range ![ (1 : K), ξ ])) =
      Module.finrank F K := by
    rw [finrank_span_eq_card (linearIndependent_one_xi hξ), Fintype.card_fin, hKF]
  exact (Submodule.eq_top_of_finrank_eq hcard).ge

/-- Ordered `F`-basis `{1, ξ}` of a quadratic field extension `K / F` for `ξ ∉ F`. -/
noncomputable def polarBasis {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) : Module.Basis (Fin 2) F K :=
  Module.Basis.mk (linearIndependent_one_xi hξ) (span_one_xi_eq_top hξ hKF)

/-- Evaluating `polarBasis hξ hKF` at `0` gives `1`. -/
@[simp, grind =]
theorem polarBasis_zero {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) : polarBasis hξ hKF 0 = 1 := by
  simp [polarBasis]

/-- Evaluating `polarBasis hξ hKF` at `1` gives `ξ`. -/
@[simp, grind =]
theorem polarBasis_one {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) : polarBasis hξ hKF 1 = ξ := by
  simp [polarBasis]

/-- Expansion of any element `w : K` in `polarBasis hξ hKF`. -/
theorem eq_polarBasis_repr {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (w : K) :
    w = algebraMap F K ((polarBasis hξ hKF).repr w 0) +
      (polarBasis hξ hKF).repr w 1 • ξ := by
  conv_lhs => rw [← (polarBasis hξ hKF).sum_repr w]
  rw [Fin.sum_univ_two, polarBasis_zero, polarBasis_one, Algebra.algebraMap_eq_smul_one]

/-- Coordinate extraction for `x • 1 + y • ξ` in `polarBasis hξ hKF`. -/
theorem polarBasis_repr_add_smul {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (x y : F) :
    (polarBasis hξ hKF).repr (algebraMap F K x + y • ξ) 0 = x ∧
      (polarBasis hξ hKF).repr (algebraMap F K x + y • ξ) 1 = y := by
  have hrepr : algebraMap F K x + y • ξ =
      x • polarBasis hξ hKF 0 + y • polarBasis hξ hKF 1 := by
    rw [polarBasis_zero, polarBasis_one, Algebra.algebraMap_eq_smul_one]
  have heq : (polarBasis hξ hKF).repr (algebraMap F K x + y • ξ) =
      x • Finsupp.single 0 1 + y • Finsupp.single 1 1 := by
    rw [hrepr, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
  constructor
  · have := congrArg (fun f ↦ f 0) heq
    simpa using this
  · have := congrArg (fun f ↦ f 1) heq
    simpa using this

/-- `F`-linear equivalence `(K × F) ≃ₗ[F] (Fin 3 → F)` induced by the basis `{1, ξ}` of `K`:
`(x + y ξ, z) ↦ ![x, y, z]`. -/
noncomputable def kfLinearEquiv {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) : (K × F) ≃ₗ[F] (Fin 3 → F) :=
  ((polarBasis hξ hKF).equivFun.prodCongr (LinearEquiv.refl F F)).trans
    { toFun := fun p ↦ ![p.1 0, p.1 1, p.2]
      invFun := fun v ↦ (![v 0, v 1], v 2)
      left_inv := fun ⟨a, b⟩ ↦ by
        ext i
        · fin_cases i <;> simp
        · rfl
      right_inv := fun v ↦ by
        ext i
        fin_cases i <;> rfl
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c ⟨a, b⟩ ↦ by
        ext i
        fin_cases i <;> simp }

/-- Coordinate representation of `kfLinearEquiv hξ hKF (w, z)`. -/
@[simp, grind =]
theorem kfLinearEquiv_apply {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (w : K) (z : F) :
    kfLinearEquiv hξ hKF (w, z) =
      ![(polarBasis hξ hKF).repr w 0, (polarBasis hξ hKF).repr w 1, z] := (rfl)

/-- Applying `(kfLinearEquiv hξ hKF).symm` to `![x, y, z]` yields `(x • 1 + y • ξ, z)`. -/
@[simp, grind =]
theorem kfLinearEquiv_symm_apply {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (v : Fin 3 → F) :
    (kfLinearEquiv hξ hKF).symm v =
      (algebraMap F K (v 0) + v 1 • ξ, v 2) := by
  have hb : (polarBasis hξ hKF).equivFun.symm ![v 0, v 1] =
      algebraMap F K (v 0) + v 1 • ξ := by
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
    simp [Algebra.algebraMap_eq_smul_one]
  exact Prod.ext hb rfl

/-- Induced bijection `ℙ F (K × F) ≃ ℙ F (Fin 3 → F)` identifying the field-coordinate and
homogeneous-coordinate models of `PG(2, q)`. -/
noncomputable def kfProjEquiv {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) : ℙ F (K × F) ≃ ℙ F (Fin 3 → F) where
  toFun := Projectivization.map (kfLinearEquiv hξ hKF).toLinearMap
    (kfLinearEquiv hξ hKF).injective
  invFun := Projectivization.map (kfLinearEquiv hξ hKF).symm.toLinearMap
    (kfLinearEquiv hξ hKF).symm.injective
  left_inv p := by
    induction p with | h v hv =>
    change Projectivization.map _ _ (Projectivization.map _ _ _) = _
    rw [Projectivization.map_mk, Projectivization.map_mk]
    congr 1
    exact (kfLinearEquiv hξ hKF).symm_apply_apply v
  right_inv p := by
    induction p with | h v hv =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    congr 1
    exact (kfLinearEquiv hξ hKF).apply_symm_apply v

/-- Evaluation of `kfProjEquiv` on a nonzero vector `(w, z)`. -/
@[simp, grind =]
theorem kfProjEquiv_mk {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) {v : K × F} (hv : v ≠ 0) :
    kfProjEquiv hξ hKF (Projectivization.mk F v hv) =
      Projectivization.mk F (kfLinearEquiv hξ hKF v)
        ((kfLinearEquiv hξ hKF).map_ne_zero_iff.mpr hv) := (rfl)

/-- Evaluation of `(kfProjEquiv hξ hKF).symm` on a nonzero vector `v : Fin 3 → F`. -/
@[simp, grind =]
theorem kfProjEquiv_symm_mk {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) {v : Fin 3 → F} (hv : v ≠ 0) :
    (kfProjEquiv hξ hKF).symm (Projectivization.mk F v hv) =
      Projectivization.mk F ((kfLinearEquiv hξ hKF).symm v)
        ((kfLinearEquiv hξ hKF).symm.map_ne_zero_iff.mpr hv) := (rfl)

end ImplicitBK

section ExplicitF

variable (F : Type*) {K : Type*} [Field F] [Field K]

private lemma pair_one_ne_zero (w : K) : ((w, (1 : F)) : K × F) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Prod.snd h)

/-- Affine point `[(w, 1)]` in `ℙ F (K × F)` corresponding to `w ∈ K`. -/
def affineFieldPoint [Algebra F K] (w : K) : ℙ F (K × F) :=
  Projectivization.mk F (w, 1) (by exact pair_one_ne_zero F w)

/-- Definitional unfolding of `affineFieldPoint`. -/
theorem affineFieldPoint_def [Algebra F K] (w : K) :
    affineFieldPoint F w = Projectivization.mk F (w, 1) (by exact pair_one_ne_zero F w) := (rfl)

/-- Point at infinity `[(u, 0)]` in `ℙ F (K × F)` for nonzero `u : K`. -/
def inftyFieldPoint [Algebra F K] (u : K) (hu : u ≠ 0) : ℙ F (K × F) :=
  Projectivization.mk F (u, 0) (fun h ↦ hu (congrArg Prod.fst h))

/-- Definitional unfolding of `inftyFieldPoint`. -/
theorem inftyFieldPoint_def [Algebra F K] (u : K) (hu : u ≠ 0) :
    inftyFieldPoint F u hu =
      Projectivization.mk F (u, 0) (fun h ↦ hu (congrArg Prod.fst h)) := (rfl)

end ExplicitF

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- `affineFieldPoint F` is injective. -/
theorem affineFieldPoint_injective :
    Function.Injective (affineFieldPoint F (K := K)) := by
  intro w₁ w₂ h
  rw [affineFieldPoint_def, affineFieldPoint_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hc1 : (1 : F) = c • 1 := (congrArg Prod.snd hc).symm
  have hc_eq : c = 1 := by simpa using hc1.symm
  have hw := congrArg Prod.fst hc
  simpa [hc_eq] using hw.symm

/-- Embedding `w ↦ [(x, y, 1)]` of the affine plane `K` into `ℙ F (Fin 3 → F)` via `{1, ξ}`. -/
noncomputable def affineToProj3 {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (w : K) : ℙ F (Fin 3 → F) :=
  kfProjEquiv hξ hKF (affineFieldPoint F w)

/-- Definitional unfolding of `affineToProj3`. -/
theorem affineToProj3_def {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (w : K) :
    affineToProj3 hξ hKF w = kfProjEquiv hξ hKF (affineFieldPoint F w) := (rfl)

/-- Homogeneous coordinate formula for `affineToProj3`. -/
theorem affineToProj3_eq_mk {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (w : K) :
    affineToProj3 hξ hKF w =
      Projectivization.mk F ![(polarBasis hξ hKF).repr w 0, (polarBasis hξ hKF).repr w 1, 1]
        (fun h ↦ one_ne_zero (congrFun h 2)) := by
  rw [affineToProj3_def, affineFieldPoint_def, kfProjEquiv_mk]
  congr 1

/-- `affineToProj3 hξ hKF` is injective. -/
theorem affineToProj3_injective {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) : Function.Injective (affineToProj3 hξ hKF) :=
  (kfProjEquiv hξ hKF).injective.comp affineFieldPoint_injective

end BasisBridge

/-! ### 2. Projective Plane Incidence, Ovals, Hyperovals, and Arcs -/

section ProjectivePlaneGeometry

section ExplicitF

variable (F : Type*) [Field F]

/-- Every nonzero projective point in `ℙ F V` satisfies `Q P.rep = 0` independently of the choice
of representative, up to nonzero scalar square. -/
theorem quadraticForm_rep_eq_zero_iff {V : Type*} [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) {v : V} (hv : v ≠ 0) :
    Q (Projectivization.mk F v hv).rep = 0 ↔ Q v = 0 := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  have hq : Q (u • v) = (u : F) ^ 2 * Q v := by
    rw [Units.smul_def, QuadraticMap.map_smul, smul_eq_mul, sq]
  rw [← hu, hq, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (pow_ne_zero 2 u.ne_zero), fun h ↦ Or.inr h⟩

/-- A `k`-arc with line parameter `t` in `PG(2, q)`: a set `S` of `k` points such that every
projective line meets `S` in at most `t` points and some line meets `S` in `t` points. -/
def IsArc (k t : ℕ) (S : Set (ℙ F (Fin 3 → F))) : Prop :=
  S.ncard = k ∧
    (∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
      {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L}.ncard ≤ t) ∧
    (∃ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 ∧
      {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L}.ncard = t)

/-- Definitional unfolding of `IsArc`. -/
theorem isArc_def (k t : ℕ) (S : Set (ℙ F (Fin 3 → F))) :
    IsArc F k t S =
      (S.ncard = k ∧
        (∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
          {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L}.ncard ≤ t) ∧
        (∃ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 ∧
          {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L}.ncard = t)) := (rfl)

/-- A *regular hyperoval* (hyperconic) in `PG(2, q)` (`char F = 2`): the singular point set of a
nondegenerate ternary quadratic form together with the unique projective nucleus `Q.polarBilin.ker`.
-/
def IsRegularHyperoval (H : Set (ℙ F (Fin 3 → F))) : Prop :=
  ∃ Q : QuadraticForm F (Fin 3 → F), Q.Nondegenerate ∧
    ∃ N : ℙ F (Fin 3 → F), N.submodule = Q.polarBilin.ker ∧
      H = {P : ℙ F (Fin 3 → F) | Q P.rep = 0} ∪ {N}

/-- Definitional unfolding of `IsRegularHyperoval`. -/
theorem isRegularHyperoval_def (H : Set (ℙ F (Fin 3 → F))) :
    IsRegularHyperoval F H =
      (∃ Q : QuadraticForm F (Fin 3 → F), Q.Nondegenerate ∧
        ∃ N : ℙ F (Fin 3 → F), N.submodule = Q.polarBilin.ker ∧
          H = {P : ℙ F (Fin 3 → F) | Q P.rep = 0} ∪ {N}) := (rfl)

section FinF

variable [Fintype F]

/-- A `{k; t}`-arc `S` in `PG(2, q)` is a *maximal arc* if `k = (q + 1)(t - 1) + 1`. -/
def IsMaximalArc (k t : ℕ) (S : Set (ℙ F (Fin 3 → F))) : Prop :=
  IsArc F k t S ∧ k = (Fintype.card F + 1) * (t - 1) + 1

/-- Definitional unfolding of `IsMaximalArc`. -/
theorem isMaximalArc_def (k t : ℕ) (S : Set (ℙ F (Fin 3 → F))) :
    IsMaximalArc F k t S = (IsArc F k t S ∧ k = (Fintype.card F + 1) * (t - 1) + 1) := (rfl)

/-- An *oval* in `PG(2, q)` is a set of `q + 1` points with no three collinear. -/
def IsOval (O : Set (ℙ F (Fin 3 → F))) : Prop :=
  O.ncard = Fintype.card F + 1 ∧
    ∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
      {P : ℙ F (Fin 3 → F) | P ∈ O ∧ P.submodule ≤ L}.ncard ≤ 2

/-- Definitional unfolding of `IsOval`. -/
theorem isOval_def (O : Set (ℙ F (Fin 3 → F))) :
    IsOval F O =
      (O.ncard = Fintype.card F + 1 ∧
        ∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
          {P : ℙ F (Fin 3 → F) | P ∈ O ∧ P.submodule ≤ L}.ncard ≤ 2) := (rfl)

/-- A *hyperoval* in `PG(2, q)` is a set of `q + 2` points with no three collinear. -/
def IsHyperoval (H : Set (ℙ F (Fin 3 → F))) : Prop :=
  H.ncard = Fintype.card F + 2 ∧
    ∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
      {P : ℙ F (Fin 3 → F) | P ∈ H ∧ P.submodule ≤ L}.ncard ≤ 2

/-- Definitional unfolding of `IsHyperoval`. -/
theorem isHyperoval_def (H : Set (ℙ F (Fin 3 → F))) :
    IsHyperoval F H =
      (H.ncard = Fintype.card F + 2 ∧
        ∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
          {P : ℙ F (Fin 3 → F) | P ∈ H ∧ P.submodule ≤ L}.ncard ≤ 2) := (rfl)

end FinF

end ExplicitF

section ImplicitF

variable {F : Type*} [Field F]

@[simp, grind =]
theorem isArc_iff {k t : ℕ} {S : Set (ℙ F (Fin 3 → F))} :
    IsArc F k t S ↔
      S.ncard = k ∧
        (∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
          {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L}.ncard ≤ t) ∧
        (∃ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 ∧
          {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L}.ncard = t) := Iff.rfl

@[simp, grind =]
theorem isRegularHyperoval_iff {H : Set (ℙ F (Fin 3 → F))} :
    IsRegularHyperoval F H ↔
      ∃ Q : QuadraticForm F (Fin 3 → F), Q.Nondegenerate ∧
        ∃ N : ℙ F (Fin 3 → F), N.submodule = Q.polarBilin.ker ∧
          H = {P : ℙ F (Fin 3 → F) | Q P.rep = 0} ∪ {N} := Iff.rfl

variable [Fintype F]

@[grind =]
theorem isMaximalArc_iff {k t : ℕ} {S : Set (ℙ F (Fin 3 → F))} :
    IsMaximalArc F k t S ↔
      IsArc F k t S ∧ k = (Fintype.card F + 1) * (t - 1) + 1 := Iff.rfl

@[simp, grind =]
theorem isOval_iff {O : Set (ℙ F (Fin 3 → F))} :
    IsOval F O ↔
      O.ncard = Fintype.card F + 1 ∧
        ∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
          {P : ℙ F (Fin 3 → F) | P ∈ O ∧ P.submodule ≤ L}.ncard ≤ 2 := Iff.rfl

@[simp, grind =]
theorem isHyperoval_iff {H : Set (ℙ F (Fin 3 → F))} :
    IsHyperoval F H ↔
      H.ncard = Fintype.card F + 2 ∧
        ∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
          {P : ℙ F (Fin 3 → F) | P ∈ H ∧ P.submodule ≤ L}.ncard ≤ 2 := Iff.rfl

end ImplicitF

end ProjectivePlaneGeometry

/-! ### 3. Caps, Ovoids, and Quadrics in `PG(3, q)` -/

section ProjectiveThreeSpaceGeometry

section ExplicitF

variable (F : Type*) [Field F]

/-- A `k`-cap in `PG(n, q)` is a set of `k` points, no three of which are collinear. -/
def IsKCap {n : ℕ} (k : ℕ) (S : Set (ℙ F (Fin (n + 1) → F))) : Prop :=
  S.ncard = k ∧
    ∀ L : Submodule F (Fin (n + 1) → F), Module.finrank F L = 2 →
      {P : ℙ F (Fin (n + 1) → F) | P ∈ S ∧ P.submodule ≤ L}.ncard ≤ 2

/-- Definitional unfolding of `IsKCap`. -/
theorem isKCap_def {n : ℕ} (k : ℕ) (S : Set (ℙ F (Fin (n + 1) → F))) :
    IsKCap F k S =
      (S.ncard = k ∧
        ∀ L : Submodule F (Fin (n + 1) → F), Module.finrank F L = 2 →
          {P : ℙ F (Fin (n + 1) → F) | P ∈ S ∧ P.submodule ≤ L}.ncard ≤ 2) := (rfl)

/-- An *ovoid* in `PG(3, q)` (`q ≠ 2`) is a `(q ^ 2 + 1)`-cap in `PG(3, q)`. -/
def IsOvoid [Fintype F] (O : Set (ℙ F (Fin 4 → F))) : Prop :=
  Fintype.card F ≠ 2 ∧ IsKCap F (Fintype.card F ^ 2 + 1) O

/-- Definitional unfolding of `IsOvoid`. -/
theorem isOvoid_def [Fintype F] (O : Set (ℙ F (Fin 4 → F))) :
    IsOvoid F O = (Fintype.card F ≠ 2 ∧ IsKCap F (Fintype.card F ^ 2 + 1) O) := (rfl)

/-- Canonical hyperbolic quadratic form `x₀ x₁ + x₂ x₃` on `F ^ 4`. -/
def hyperbolicQuadForm : QuadraticForm F (Fin 4 → F) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul F F).compl₁₂ (LinearMap.proj (0 : Fin 4)) (LinearMap.proj 1) +
      (LinearMap.mul F F).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 3))

/-- Evaluation formula for `hyperbolicQuadForm F`. -/
@[simp, grind =]
theorem hyperbolicQuadForm_apply (x : Fin 4 → F) :
    hyperbolicQuadForm F x = x 0 * x 1 + x 2 * x 3 := by
  change x 0 * x 1 + x 2 * x 3 = x 0 * x 1 + x 2 * x 3
  rfl

/-- A projective set `QSet ⊆ PG(3, q)` is a *hyperbolic quadric* if it is projectively
equivalent to the zero locus of `x₀ x₁ + x₂ x₃`. -/
def IsHyperbolicQuadric (QSet : Set (ℙ F (Fin 4 → F))) : Prop :=
  ∃ e : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F),
    QSet = {P : ℙ F (Fin 4 → F) | hyperbolicQuadForm F (e P.rep) = 0}

/-- Definitional unfolding of `IsHyperbolicQuadric`. -/
theorem isHyperbolicQuadric_def (QSet : Set (ℙ F (Fin 4 → F))) :
    IsHyperbolicQuadric F QSet =
      (∃ e : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F),
        QSet = {P : ℙ F (Fin 4 → F) | hyperbolicQuadForm F (e P.rep) = 0}) := (rfl)

/-- Canonical elliptic quadratic form `x₀ ^ 2 + a x₀ x₁ + x₁ ^ 2 + x₂ x₃` on `F ^ 4`. -/
def ellipticQuadForm (a : F) : QuadraticForm F (Fin 4 → F) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul F F).compl₁₂ (LinearMap.proj (0 : Fin 4)) (LinearMap.proj 0) +
      a • (LinearMap.mul F F).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1) +
      (LinearMap.mul F F).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1) +
      (LinearMap.mul F F).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 3))

/-- A projective set `QSet ⊆ PG(3, q)` is an *elliptic quadric* if it is projectively
equivalent to the zero locus of `x₀ ^ 2 + a x₀ x₁ + x₁ ^ 2 + x₂ x₃` for some `a : F` with
`X ^ 2 + a X + 1` irreducible over `F`. -/
def IsEllipticQuadric (QSet : Set (ℙ F (Fin 4 → F))) : Prop :=
  ∃ a : F, Irreducible (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + 1 : Polynomial F) ∧
    ∃ e : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F),
      QSet = {P : ℙ F (Fin 4 → F) | ellipticQuadForm F a (e P.rep) = 0}

/-- Definitional unfolding of `IsEllipticQuadric`. -/
theorem isEllipticQuadric_def (QSet : Set (ℙ F (Fin 4 → F))) :
    IsEllipticQuadric F QSet =
      (∃ a : F, Irreducible (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + 1 : Polynomial F) ∧
        ∃ e : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F),
          QSet = {P : ℙ F (Fin 4 → F) | ellipticQuadForm F a (e P.rep) = 0}) := (rfl)

end ExplicitF

section ImplicitF

variable {F : Type*} [Field F]

@[simp, grind =]
theorem isKCap_iff {n k : ℕ} {S : Set (ℙ F (Fin (n + 1) → F))} :
    IsKCap F k S ↔
      S.ncard = k ∧
        ∀ L : Submodule F (Fin (n + 1) → F), Module.finrank F L = 2 →
          {P : ℙ F (Fin (n + 1) → F) | P ∈ S ∧ P.submodule ≤ L}.ncard ≤ 2 := Iff.rfl

@[grind =]
theorem isOvoid_iff [Fintype F] {O : Set (ℙ F (Fin 4 → F))} :
    IsOvoid F O ↔ Fintype.card F ≠ 2 ∧ IsKCap F (Fintype.card F ^ 2 + 1) O := Iff.rfl

/-- Evaluation formula for `ellipticQuadForm F a`. -/
@[simp, grind =]
theorem ellipticQuadForm_apply (a : F) (x : Fin 4 → F) :
    ellipticQuadForm F a x = x 0 ^ 2 + a * x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 := by
  change x 0 * x 0 + a * (x 0 * x 1) + x 1 * x 1 + x 2 * x 3 =
    x 0 ^ 2 + a * x 0 * x 1 + x 1 ^ 2 + x 2 * x 3
  ring

end ImplicitF

end ProjectiveThreeSpaceGeometry

/-! ### 4. Point-Set Codes, Extended Cyclic Codes, and Ovoid Codes -/

section CodingDefs

variable {F ι : Type*} [Field F]

/-- The indicator `PointMultiset` of a subset `P ⊆ ℙ F (Fin k → F)`. -/
noncomputable def pointSetMultiset {k : ℕ} (P : Set (ℙ F (Fin k → F))) :
    PointMultiset F (Fin k → F) := by
  classical exact fun x ↦ if x ∈ P then 1 else 0

/-- Definitional unfolding of `pointSetMultiset`. -/
theorem pointSetMultiset_def {k : ℕ} (P : Set (ℙ F (Fin k → F)))
    (x : ℙ F (Fin k → F)) :
    pointSetMultiset P x = @ite ℕ (x ∈ P) (Classical.propDecidable _) 1 0 := (rfl)

/-- Formula for `pointSetMultiset P x` with any decidability instance. -/
theorem pointSetMultiset_apply {k : ℕ} (P : Set (ℙ F (Fin k → F)))
    (x : ℙ F (Fin k → F)) [Decidable (x ∈ P)] :
    pointSetMultiset P x = if x ∈ P then 1 else 0 := by
  classical
  rw [pointSetMultiset_def]
  split_ifs <;> rfl

/-- Value of `pointSetMultiset P` on a point in `P`. -/
@[simp]
theorem pointSetMultiset_of_mem {k : ℕ} {P : Set (ℙ F (Fin k → F))}
    {x : ℙ F (Fin k → F)} (hx : x ∈ P) : pointSetMultiset P x = 1 := by
  classical
  rw [pointSetMultiset_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Value of `pointSetMultiset P` on a point not in `P`. -/
@[simp]
theorem pointSetMultiset_of_notMem {k : ℕ} {P : Set (ℙ F (Fin k → F))}
    {x : ℙ F (Fin k → F)} (hx : x ∉ P) : pointSetMultiset P x = 0 := by
  classical
  rw [pointSetMultiset_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private noncomputable def pointSetCoordEquiv {k : ℕ} (P : Set (ℙ F (Fin k → F))) :
    P ≃ (pointSetMultiset P).Coord where
  toFun x := ⟨x.1, ⟨0, by rw [pointSetMultiset_of_mem x.2]; exact Nat.zero_lt_one⟩⟩
  invFun y := ⟨y.1, by_contra fun h ↦ Fin.elim0 ((pointSetMultiset_of_notMem h) ▸ y.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv y := by
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    have hmem : y.1 ∈ P := by_contra fun h ↦ Fin.elim0 ((pointSetMultiset_of_notMem h) ▸ y.2)
    have : y.2.1 < 1 := (pointSetMultiset_of_mem hmem) ▸ y.2.2
    dsimp only; omega

/-- Canonical bijection `Fin P.ncard ≃ (pointSetMultiset P).Coord` when `F` is finite. -/
noncomputable def pointSetCodeEquiv {k : ℕ} [Finite F] (P : Set (ℙ F (Fin k → F))) :
    Fin P.ncard ≃ (pointSetMultiset P).Coord :=
  let _ : Fintype P := Fintype.ofFinite P
  (Fintype.equivFinOfCardEq
    ((Nat.card_eq_fintype_card (α := P)).symm.trans (Set.ncard_def P).symm)).symm.trans
    (pointSetCoordEquiv P)

/-- Every coordinate under `pointSetCodeEquiv P` projects into `P`. -/
@[simp]
theorem pointSetCodeEquiv_mem {k : ℕ} [Finite F] (P : Set (ℙ F (Fin k → F)))
    (i : Fin P.ncard) : (pointSetCodeEquiv P i).1 ∈ P :=
  ((pointSetCoordEquiv P).symm (pointSetCodeEquiv P i)).2

/-- The canonical linear code `pointSetCode P : LinearCode F (Fin P.ncard)` associated to
`P ⊆ ℙ F (Fin k → F)` via `TauCeti.PointMultiset.toLinearCode`. -/
noncomputable def pointSetCode {k : ℕ} [Finite F]
    (P : Set (ℙ F (Fin k → F))) : LinearCode F (Fin P.ncard) :=
  reindex (pointSetMultiset P).toLinearCode (pointSetCodeEquiv P)

/-- Definitional unfolding of `pointSetCode`. -/
theorem pointSetCode_def {k : ℕ} [Finite F] (P : Set (ℙ F (Fin k → F))) :
    pointSetCode P = reindex (pointSetMultiset P).toLinearCode (pointSetCodeEquiv P) := (rfl)

/-- A linear code `C : LinearCode F ι` is *obtained from* a projective point set
`P ⊆ ℙ F (Fin k → F)` if it has a `k × ι` full-row-rank generator matrix whose columns are
nonzero and projectively biject onto `P`. -/
def IsPointSetCode {k : ℕ} (C : LinearCode F ι)
    (P : Set (ℙ F (Fin k → F))) : Prop :=
  ∃ (G : Matrix (Fin k) ι F), C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
    ∃ (hcol : ∀ j : ι, G.col j ≠ 0),
      Set.BijOn (fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j)) Set.univ P

/-- Definitional unfolding of `IsPointSetCode`. -/
theorem isPointSetCode_def {k : ℕ} (C : LinearCode F ι)
    (P : Set (ℙ F (Fin k → F))) :
    IsPointSetCode C P =
      (∃ (G : Matrix (Fin k) ι F), C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
        ∃ (hcol : ∀ j : ι, G.col j ≠ 0),
          Set.BijOn (fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j)) Set.univ P) := (rfl)

@[grind =]
theorem isPointSetCode_iff {k : ℕ} {C : LinearCode F ι}
    {P : Set (ℙ F (Fin k → F))} :
    IsPointSetCode C P ↔
      ∃ (G : Matrix (Fin k) ι F), C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
        ∃ (hcol : ∀ j : ι, G.col j ≠ 0),
          Set.BijOn (fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j)) Set.univ P :=
  Iff.rfl

/-- A linear code `C : LinearCode F ι` of length `n + 1` is an *extended cyclic code* if it is
permutation-equivalent to the parity extension `TauCeti.parityExtension C'` of a cyclic code
`C' : LinearCode F (Fin n)`. -/
def IsExtendedCyclicCode [Fintype ι] (C : LinearCode F ι) : Prop :=
  ∃ (n : ℕ) (C' : LinearCode F (Fin n)),
    Fintype.card ι = n + 1 ∧ IsCyclicCode C' ∧
      IsPermutationEquivalent C (parityExtension C')

/-- Definitional unfolding of `IsExtendedCyclicCode`. -/
theorem isExtendedCyclicCode_def [Fintype ι] (C : LinearCode F ι) :
    IsExtendedCyclicCode C =
      (∃ (n : ℕ) (C' : LinearCode F (Fin n)),
        Fintype.card ι = n + 1 ∧ IsCyclicCode C' ∧
          IsPermutationEquivalent C (parityExtension C')) := (rfl)

@[simp, grind =]
theorem isExtendedCyclicCode_iff [Fintype ι] {C : LinearCode F ι} :
    IsExtendedCyclicCode C ↔
      ∃ (n : ℕ) (C' : LinearCode F (Fin n)),
        Fintype.card ι = n + 1 ∧ IsCyclicCode C' ∧
          IsPermutationEquivalent C (parityExtension C') := Iff.rfl

/-- An `[q ^ 2 + 1, 4]`-code over `F` is an *ovoid code* if it is obtained from an ovoid in
`PG(3, q)`. -/
def IsOvoidCode [Fintype F] (C : LinearCode F ι) : Prop :=
  ∃ O : Set (ℙ F (Fin 4 → F)), IsOvoid F O ∧ IsPointSetCode C O

/-- Definitional unfolding of `IsOvoidCode`. -/
theorem isOvoidCode_def [Fintype F] (C : LinearCode F ι) :
    IsOvoidCode C = (∃ O : Set (ℙ F (Fin 4 → F)), IsOvoid F O ∧ IsPointSetCode C O) := (rfl)

@[simp, grind =]
theorem isOvoidCode_iff [Fintype F] {C : LinearCode F ι} :
    IsOvoidCode C ↔ ∃ O : Set (ℙ F (Fin 4 → F)), IsOvoid F O ∧ IsPointSetCode C O := Iff.rfl

end CodingDefs

end Papers.arxiv_2012_09399

end
