module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Conlon, Cosmin Pohoata, and Dmitriy Zakharov, "Random multilinear maps and the Erdős box
problem", arXiv:2011.09024 (v3), https://arxiv.org/abs/2011.09024. Original paper copyright (c)
2020 D. Conlon, C. Pohoata, and D. Zakharov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Affine Hull Invariance and Affine Line Counting (`arXiv:2011.09024v3`)

This module formalizes the multilinearity invariance across affine hulls of box corners and the
uniqueness and cardinality properties of affine lines over vector spaces used in David Conlon,
Cosmin Pohoata, and Dmitriy Zakharov, *Random multilinear maps and the Erdős box problem*
(`pohoata2021_v3.tex`, `arXiv:2011.09024v3`), proved under
standard Lean axioms:

1. **Affine hull invariance of multilinear forms**:
   - `Papers.arxiv_2011_09024.multilinearMap_apply_eq_of_mem_affineSpan_pair` and
     `Papers.arxiv_2011_09024.multilinearMap_apply_eq_one_of_mem_affineSpan_pair`: if a scalar
     multilinear map evaluates to a constant (in particular `1`) on all `2 ^ d` corner choices
     `ε : Fin d → Bool` of `(v₀, v₁)`, then it takes the same value at every tuple `u` with
     `u i ∈ affineSpan F {v₀ i, v₁ i}` for all `i`.
2. **Affine lines over vector spaces, uniqueness, and finite-field cardinalities**:
   - `Papers.arxiv_2011_09024.affineLine`, `affineLine_def`, `mem_affineLine_iff`,
     `left_mem_affineLine`, `right_mem_affineLine`, `affineLine_comm`,
     `affineLine_eq_of_mem_of_ne`, `direction_affineLine`, `finrank_direction_affineLine`,
     `multilinearMap_apply_eq_one_of_mem_affineLine`, `finite_affineLine`, `card_affineLine`,
     `card_affineLine_finset`, `card_distinct_pairs_on_affineLine`, and
     `card_distinct_pairs_on_affineLine_finset`.
3. **Concrete `[Nontrivial]` witnesses over `ZMod 3`**:
   - `Papers.arxiv_2011_09024.zmodThreeBilinearWitness`, `zmodThreeBilinearWitness_def`,
     `zmodThreeBilinearWitness_apply`, `zmodThreeBilinearWitness_evalBox`,
     `zmodThreeBilinearWitness_apply_eq_one_of_mem_affineSpan`,
     `zmodThree_midpoint_mem_affineLine`, `zmodThreeBilinearWitness_midpoint`,
     `card_zmodThree_affineLine`, and `card_zmodThree_distinct_pairs_on_affineLine`.

## Main declarations

- `Papers.arxiv_2011_09024.multilinearMap_apply_eq_one_of_mem_affineSpan_pair`
- `Papers.arxiv_2011_09024.affineLine`
- `Papers.arxiv_2011_09024.affineLine_eq_of_mem_of_ne`
- `Papers.arxiv_2011_09024.card_affineLine`, `card_affineLine_finset`
- `Papers.arxiv_2011_09024.card_distinct_pairs_on_affineLine`,
  `card_distinct_pairs_on_affineLine_finset`
- `Papers.arxiv_2011_09024.zmodThreeBilinearWitness`

## Source correspondence

- `pohoata2021_v3.tex`:
  - Section 2.1 ("Linear algebra preliminaries"), Proposition 1 (lines 232–249):
    `multilinearMap_apply_eq_of_mem_affineSpan_pair`,
    `multilinearMap_apply_eq_one_of_mem_affineSpan_pair`,
    `multilinearMap_apply_eq_one_of_mem_affineLine`.
  - Section 2.2 ("Proof of Theorem 2"), proof of Lemma 1 (lines 295–306): `affineLine`,
    `affineLine_def`, `mem_affineLine_iff`, `left_mem_affineLine`, `right_mem_affineLine`,
    `affineLine_eq_of_mem_of_ne`, `card_affineLine`, `card_affineLine_finset`,
    `card_distinct_pairs_on_affineLine`, `card_distinct_pairs_on_affineLine_finset`.
-/

public section

namespace Papers.arxiv_2011_09024

/-! ### 1. Affine Hull Invariance of Multilinear Forms -/

section AffineHullInvariance

/-- If a scalar multilinear map `T` evaluates to the same scalar `c` on all `2 ^ d` corner
selections `(fun i ↦ if ε i then v₁ i else v₀ i)` indexed by `ε : Fin d → Bool`, then `T u = c`
whenever every coordinate `u i` lies in `affineSpan F {v₀ i, v₁ i}`. -/
theorem multilinearMap_apply_eq_of_mem_affineSpan_pair
    {d : ℕ} {F : Type*} [CommRing F] {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (T : MultilinearMap (RingHom.id F) V F)
    (v₀ v₁ : ∀ i : Fin d, V i) (c : F)
    (hT : ∀ ε : Fin d → Bool, T (fun i ↦ if ε i then v₁ i else v₀ i) = c)
    (u : ∀ i : Fin d, V i)
    (hu : ∀ i : Fin d, u i ∈ affineSpan F ({v₀ i, v₁ i} : Set (V i))) :
    T u = c := by
  classical
  have hrep : ∀ i : Fin d, ∃ α : Bool → F,
      α false + α true = 1 ∧ u i = ∑ b : Bool, α b • (if b then v₁ i else v₀ i) := by
    intro i
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hu i)
    refine ⟨fun b ↦ if b then r else 1 - r, ?_, ?_⟩
    · simp [sub_add_cancel]
    · rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      module
  choose α hα_sum hu_eq using hrep
  have hu_fun : u = fun i ↦ ∑ b ∈ (Finset.univ : Finset Bool), α i b •
      (if b then v₁ i else v₀ i) := funext hu_eq
  rw [hu_fun, T.map_sum_finset]
  have hpi : Fintype.piFinset (fun _ : Fin d ↦ (Finset.univ : Finset Bool)) = Finset.univ := by
    ext ε
    simp
  rw [hpi]
  have hterm :
      (∑ ε : Fin d → Bool, T fun i ↦ α i (ε i) • (if ε i then v₁ i else v₀ i)) =
        ∑ ε : Fin d → Bool, (∏ i : Fin d, α i (ε i)) * c := by
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [T.map_smul_univ (fun i ↦ α i (ε i)) (fun i ↦ if ε i then v₁ i else v₀ i)]
    simp only [RingHom.id_apply, hT ε, smul_eq_mul]
  rw [hterm, ← Finset.sum_mul]
  have hprod :
      ∏ i : Fin d, ∑ b ∈ (Finset.univ : Finset Bool), α i b =
        ∑ ε : Fin d → Bool, ∏ i : Fin d, α i (ε i) := by
    rw [Finset.prod_univ_sum (fun _ : Fin d ↦ (Finset.univ : Finset Bool)) α, hpi]
  rw [← hprod]
  have hone : (∏ i : Fin d, ∑ b ∈ (Finset.univ : Finset Bool), α i b) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
    exact hα_sum i
  rw [hone, one_mul]

/-- If a scalar multilinear map `T` evaluates to `1` on all `2 ^ d` corner selections
`(fun i ↦ if ε i then v₁ i else v₀ i)` indexed by `ε : Fin d → Bool`, then `T u = 1` whenever
every coordinate `u i` lies in `affineSpan F {v₀ i, v₁ i}`. -/
theorem multilinearMap_apply_eq_one_of_mem_affineSpan_pair
    {d : ℕ} {F : Type*} [CommRing F] {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (T : MultilinearMap (RingHom.id F) V F)
    (v₀ v₁ : ∀ i : Fin d, V i)
    (hT : ∀ ε : Fin d → Bool, T (fun i ↦ if ε i then v₁ i else v₀ i) = 1)
    (u : ∀ i : Fin d, V i)
    (hu : ∀ i : Fin d, u i ∈ affineSpan F ({v₀ i, v₁ i} : Set (V i))) :
    T u = 1 :=
  multilinearMap_apply_eq_of_mem_affineSpan_pair T v₀ v₁ 1 hT u hu

end AffineHullInvariance

/-! ### 2. Affine Lines over Vector Spaces -/

section AffineLines

section BasicLine

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- The affine subspace spanned over `F` by two vectors `x, y : W`, equal to
`affineSpan F ({x, y} : Set W)`. -/
def affineLine (x y : W) : AffineSubspace F W :=
  affineSpan F ({x, y} : Set W)

/-- Definitional unfolding of `affineLine` as `affineSpan F ({x, y} : Set W)`. -/
theorem affineLine_def (x y : W) :
    affineLine (F := F) x y = affineSpan F ({x, y} : Set W) := by
  rfl

/-- Membership in `affineLine (F := F) x y` is equivalent to membership in
`affineSpan F ({x, y} : Set W)`. -/
@[simp, grind =]
theorem mem_affineLine_iff {x y z : W} :
    z ∈ affineLine (F := F) x y ↔ z ∈ affineSpan F ({x, y} : Set W) := by
  rfl

/-- The first spanning point `x` belongs to `affineLine (F := F) x y`. -/
theorem left_mem_affineLine (x y : W) : x ∈ affineLine (F := F) x y :=
  left_mem_affineSpan_pair F x y

/-- The second spanning point `y` belongs to `affineLine (F := F) x y`. -/
theorem right_mem_affineLine (x y : W) : y ∈ affineLine (F := F) x y :=
  right_mem_affineSpan_pair F x y

/-- Swapping the two spanning points preserves `affineLine`. -/
theorem affineLine_comm (x y : W) :
    affineLine (F := F) x y = affineLine (F := F) y x := by
  rw [affineLine_def, affineLine_def, Set.pair_comm]

/-- Every `affineLine` is nonempty as a subset of `W`. -/
theorem nonempty_affineLine (x y : W) :
    (affineLine (F := F) x y : Set W).Nonempty :=
  ⟨x, left_mem_affineLine (F := F) x y⟩

/-- Any two distinct points `a ≠ b` lying on `affineLine (F := F) x y` span the same affine
subspace `affineLine (F := F) a b = affineLine (F := F) x y`. -/
theorem affineLine_eq_of_mem_of_ne {x y a b : W}
    (ha : a ∈ affineLine (F := F) x y) (hb : b ∈ affineLine (F := F) x y) (hab : a ≠ b) :
    affineLine (F := F) a b = affineLine (F := F) x y :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

/-- The direction submodule of `affineLine (F := F) x y` is the one-generator `F`-span
`F ∙ (x - y)`. -/
theorem direction_affineLine (x y : W) :
    (affineLine (F := F) x y).direction = F ∙ (x - y) := by
  rw [affineLine_def, direction_affineSpan, vectorSpan_pair, vsub_eq_sub]

/-- When `x ≠ y`, the direction submodule of `affineLine (F := F) x y` has `F`-dimension `1`. -/
theorem finrank_direction_affineLine {x y : W} (hxy : x ≠ y) :
    Module.finrank F (affineLine (F := F) x y).direction = 1 := by
  rw [direction_affineLine]
  exact finrank_span_singleton (sub_ne_zero.mpr hxy)

/-- The direction submodule of `affineLine (F := F) x y` is finitely generated over `F`. -/
scoped instance instModuleFiniteDirectionAffineLine (x y : W) :
    Module.Finite F (affineLine (F := F) x y).direction := by
  rw [direction_affineLine]
  infer_instance

end BasicLine

/-- Coordinatewise `affineLine` specialization of
`multilinearMap_apply_eq_one_of_mem_affineSpan_pair` over a field `F`. -/
theorem multilinearMap_apply_eq_one_of_mem_affineLine
    {d : ℕ} {F : Type*} [Field F] {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (T : MultilinearMap (RingHom.id F) V F)
    (v₀ v₁ : ∀ i : Fin d, V i)
    (hT : ∀ ε : Fin d → Bool, T (fun i ↦ if ε i then v₁ i else v₀ i) = 1)
    (u : ∀ i : Fin d, V i)
    (hu : ∀ i : Fin d, u i ∈ affineLine (F := F) (v₀ i) (v₁ i)) :
    T u = 1 :=
  multilinearMap_apply_eq_one_of_mem_affineSpan_pair T v₀ v₁ hT u hu

/-- Over a finite field `F`, every `affineLine (F := F) x y` is a finite type. -/
theorem finite_affineLine {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W]
    (x y : W) : Finite (affineLine (F := F) x y) :=
  AffineSubspace.finite_of_moduleFinite (affineLine (F := F) x y)

section FiniteLine

variable {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]

/-- When `x ≠ y`, the affine line `affineLine (F := F) x y` over a finite field `F` has
cardinality `Fintype.card F`. -/
theorem card_affineLine {x y : W} (hxy : x ≠ y) :
    Nat.card (affineLine (F := F) x y) = Fintype.card F := by
  rw [AffineSubspace.card_eq_pow_finrank_direction (nonempty_affineLine (F := F) x y),
    finrank_direction_affineLine (F := F) hxy, pow_one]

/-- When `x ≠ y`, the subtype of ordered pairs `(a, b) : W × W` of distinct points on
`affineLine (F := F) x y` has cardinality `Fintype.card F * (Fintype.card F - 1)`. -/
theorem card_distinct_pairs_on_affineLine {x y : W} (hxy : x ≠ y) :
    Nat.card {p : W × W // p.1 ∈ affineLine (F := F) x y ∧
      p.2 ∈ affineLine (F := F) x y ∧ p.1 ≠ p.2} =
      Fintype.card F * (Fintype.card F - 1) := by
  classical
  let l : AffineSubspace F W := affineLine (F := F) x y
  have : Finite l := finite_affineLine (F := F) x y
  let : Fintype l := Fintype.ofFinite l
  let e : {p : W × W // p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 ≠ p.2} ≃
      (Finset.univ : Finset l).offDiag :=
    { toFun := fun p ↦
        ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩),
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            fun h ↦ p.2.2.2 (congrArg Subtype.val h)⟩⟩
      invFun := fun q ↦
        ⟨(q.1.1.1, q.1.2.1), q.1.1.2, q.1.2.2,
          fun h ↦ (Finset.mem_offDiag.mp q.2).2.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hl : Fintype.card l = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card]
    exact card_affineLine (F := F) hxy
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.offDiag_card,
    Finset.card_univ, hl, Nat.mul_sub_left_distrib, mul_one]

/-- Finset-filter form of `card_affineLine`: when `W` is finite and `x ≠ y`, the filter of
points in `affineLine (F := F) x y` has cardinality `Fintype.card F`. -/
theorem card_affineLine_finset [Fintype W] {x y : W} (hxy : x ≠ y)
    [DecidablePred (· ∈ affineLine (F := F) x y)] :
    (Finset.univ.filter (· ∈ affineLine (F := F) x y)).card = Fintype.card F := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact card_affineLine (F := F) hxy

/-- Finset-filter form of `card_distinct_pairs_on_affineLine`: when `W` is finite and `x ≠ y`,
the filter of ordered pairs of distinct points on `affineLine (F := F) x y` has cardinality
`Fintype.card F * (Fintype.card F - 1)`. -/
theorem card_distinct_pairs_on_affineLine_finset [Fintype W] {x y : W} (hxy : x ≠ y)
    [DecidablePred fun p : W × W ↦
      p.1 ∈ affineLine (F := F) x y ∧ p.2 ∈ affineLine (F := F) x y ∧ p.1 ≠ p.2] :
    (Finset.univ.filter fun p : W × W ↦
        p.1 ∈ affineLine (F := F) x y ∧ p.2 ∈ affineLine (F := F) x y ∧ p.1 ≠ p.2).card =
      Fintype.card F * (Fintype.card F - 1) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact card_distinct_pairs_on_affineLine (F := F) hxy

end FiniteLine

end AffineLines

/-! ### 3. Concrete `[Nontrivial]` Witness over `ZMod 3` -/

section ConcreteWitness

/-- Explicit `ZMod 3`-bilinear form on `(Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)` defined by
`v ↦ (v 0 0 + v 0 1) * (v 1 0 + v 1 1)` expanded into four coordinate products. -/
noncomputable def zmodThreeBilinearWitness :
    MultilinearMap (RingHom.id (ZMod 3)) (fun _ : Fin 2 ↦ Fin 2 → ZMod 3) (ZMod 3) where
  toFun v := v 0 0 * v 1 0 + v 0 0 * v 1 1 + v 0 1 * v 1 0 + v 0 1 * v 1 1
  map_update_add' _ i x y := by
    fin_cases i
    · have hne : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
      simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne hne, Pi.add_apply]
      ring
    · have hne : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
      simp only [Fin.mk_one, Function.update_self, Function.update_of_ne hne, Pi.add_apply]
      ring
  map_update_smul' _ i c x := by
    fin_cases i
    · have hne : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
      simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne hne, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]
      ring
    · have hne : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
      simp only [Fin.mk_one, Function.update_self, Function.update_of_ne hne, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]
      ring

/-- Unapplied function-level formula for `zmodThreeBilinearWitness`. -/
theorem zmodThreeBilinearWitness_def :
    (zmodThreeBilinearWitness : (Fin 2 → Fin 2 → ZMod 3) → ZMod 3) =
      fun v ↦ v 0 0 * v 1 0 + v 0 0 * v 1 1 + v 0 1 * v 1 0 + v 0 1 * v 1 1 := by
  rfl

/-- Coordinate evaluation formula for `zmodThreeBilinearWitness`. -/
@[simp, grind =]
theorem zmodThreeBilinearWitness_apply (v : Fin 2 → Fin 2 → ZMod 3) :
    zmodThreeBilinearWitness v =
      v 0 0 * v 1 0 + v 0 0 * v 1 1 + v 0 1 * v 1 0 + v 0 1 * v 1 1 := by
  rfl

/-- The bilinear form `zmodThreeBilinearWitness` evaluates to `1` on all four box corners
generated by `(![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]])`. -/
theorem zmodThreeBilinearWitness_evalBox (ε : Fin 2 → Bool) :
    zmodThreeBilinearWitness
      (fun i ↦ if ε i then (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ZMod 3) i
        else (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ZMod 3) i) = 1 := by
  have hε0 : ε 0 = false ∨ ε 0 = true := Bool.dichotomy (ε 0)
  have hε1 : ε 1 = false ∨ ε 1 = true := Bool.dichotomy (ε 1)
  have hfun :
      (fun i : Fin 2 ↦
        if ε i then (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ZMod 3) i
        else (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ZMod 3) i) =
      ![if ε 0 then ![0, 1] else ![1, 0], if ε 1 then ![1, 0] else ![0, 1]] := by
    ext i j
    fin_cases i <;> simp
  rw [hfun]
  rcases hε0 with h0 | h0 <;> rcases hε1 with h1 | h1 <;> simp [h0, h1]

/-- Every pair `u : Fin 2 → Fin 2 → ZMod 3` with `u 0 ∈ affineSpan (ZMod 3) {![1, 0], ![0, 1]}`
and `u 1 ∈ affineSpan (ZMod 3) {![0, 1], ![1, 0]}` satisfies `zmodThreeBilinearWitness u = 1`. -/
theorem zmodThreeBilinearWitness_apply_eq_one_of_mem_affineSpan
    (u : Fin 2 → Fin 2 → ZMod 3)
    (hu : ∀ i : Fin 2,
      u i ∈ affineSpan (ZMod 3)
        ({(![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ZMod 3) i,
          (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ZMod 3) i} : Set (Fin 2 → ZMod 3))) :
    zmodThreeBilinearWitness u = 1 :=
  multilinearMap_apply_eq_one_of_mem_affineSpan_pair zmodThreeBilinearWitness
    ![![1, 0], ![0, 1]] ![![0, 1], ![1, 0]] zmodThreeBilinearWitness_evalBox u hu

/-- Concrete non-corner point `![2, 2]` lying on the affine line through `![1, 0]` and `![0, 1]`
over `ZMod 3` (since `2 + 2 = 1` in `ZMod 3`). -/
theorem zmodThree_midpoint_mem_affineLine :
    (![2, 2] : Fin 2 → ZMod 3) ∈
      affineLine (F := ZMod 3) (![1, 0] : Fin 2 → ZMod 3) ![0, 1] := by
  rw [mem_affineLine_iff, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨2, ?_⟩
  ext j
  fin_cases j <;> simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;> decide

/-- Concrete cardinality witness: the affine line through `![1, 0]` and `![0, 1]` in
`Fin 2 → ZMod 3` contains `3` points. -/
theorem card_zmodThree_affineLine :
    Nat.card (affineLine (F := ZMod 3) (![1, 0] : Fin 2 → ZMod 3) ![0, 1]) = 3 := by
  have hne : (![1, 0] : Fin 2 → ZMod 3) ≠ ![0, 1] := by
    intro h
    have h0 := congrFun h 0
    revert h0
    decide
  rw [card_affineLine (F := ZMod 3) hne, ZMod.card]

/-- Concrete cardinality witness: the affine line through `![1, 0]` and `![0, 1]` in
`Fin 2 → ZMod 3` supports `6` ordered pairs of distinct points. -/
theorem card_zmodThree_distinct_pairs_on_affineLine :
    Nat.card {p : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3) //
      p.1 ∈ affineLine (F := ZMod 3) ![1, 0] ![0, 1] ∧
      p.2 ∈ affineLine (F := ZMod 3) ![1, 0] ![0, 1] ∧ p.1 ≠ p.2} = 6 := by
  have hne : (![1, 0] : Fin 2 → ZMod 3) ≠ ![0, 1] := by
    intro h
    have h0 := congrFun h 0
    revert h0
    decide
  rw [card_distinct_pairs_on_affineLine (F := ZMod 3) hne, ZMod.card]

end ConcreteWitness

end Papers.arxiv_2011_09024
