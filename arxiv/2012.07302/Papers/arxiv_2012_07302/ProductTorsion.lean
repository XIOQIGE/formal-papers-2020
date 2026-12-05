module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Grigor'yan, Yong Lin, Shing-Tung
   Yau, "Torsion of digraphs and path complexes", arXiv:2012.07302 (v1),
   https://arxiv.org/abs/2012.07302. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07302.PathTorsion
public import PaperLib.Combinatorics.Digraph.PathBoxKunneth

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic

/-!
# Torsion of Cartesian Box Products of Path Complexes and Digraphs

This module formalizes Sections 4.3–4.4 of Grigor'yan, Lin, and Yau (`arXiv:2012.07302v1`),
establishing the normalized adjoint and Hodge Laplacian Leibniz rules on Cartesian box products of
GLMY path complexes, the homology Künneth rank formula, the normalized analytic and Reidemeister
torsion product formulas, the iterated box-power formula, and the standard analytic torsion product
formula with binomial correction terms, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_07302.boxChainMul`,
  `Papers.arxiv_2012_07302.boundaryMap_boxChainMul`,
  `Papers.arxiv_2012_07302.normInnerStructure_boxChainMul_eq`,
  `Papers.arxiv_2012_07302.normInnerStructure_boxChainMul_of_ne`,
  `Papers.arxiv_2012_07302.exists_sum_boxChainMul`
* `Papers.arxiv_2012_07302.coboundaryMap_boxChainMul`,
  `Papers.arxiv_2012_07302.coboundaryMap_boxChainMul_ofNat`,
  `Papers.arxiv_2012_07302.hodgeLaplacian_boxChainMul`
* `Papers.arxiv_2012_07302.finrank_homology_boxProd`,
  `Papers.arxiv_2012_07302.finrank_pathHomology_boxProd`,
  `Papers.arxiv_2012_07302.finrank_homology_boxProd_int`
* `Papers.arxiv_2012_07302.logPathNormAnalyticTorsion_boxProd`,
  `Papers.arxiv_2012_07302.pathNormAnalyticTorsion_boxProd`,
  `Papers.arxiv_2012_07302.log_pathNormReidemeisterTorsion_boxProd`,
  `Papers.arxiv_2012_07302.pathNormReidemeisterTorsion_boxProd`,
  `Papers.arxiv_2012_07302.logPathNormAnalyticTorsion_digraph_boxProd`,
  `Papers.arxiv_2012_07302.pathNormAnalyticTorsion_digraph_boxProd`
* `Papers.arxiv_2012_07302.hasBoundedInvariant_boxPow`,
  `Papers.arxiv_2012_07302.eulerChar_boxPow`,
  `Papers.arxiv_2012_07302.logPathNormAnalyticTorsion_boxPow`,
  `Papers.arxiv_2012_07302.pathNormAnalyticTorsion_boxPow`,
  `Papers.arxiv_2012_07302.logPathNormAnalyticTorsion_digraphBoxPow`,
  `Papers.arxiv_2012_07302.pathNormAnalyticTorsion_digraphBoxPow`
* `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_boxProd`,
  `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_boxProd_finsum`,
  `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_digraph_boxProd`

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 4.3: Lemma 4.5, Lemma 4.6.
* `arXiv:2012.07302v1` (`Torsione.tex`), Section 4.4: Theorem 4.8, Corollary 4.12, Corollary 4.15.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_07302

open CategoryTheory Module PathHomology
open scoped InnerProductSpace

universe u v

section BoxChainMul

private theorem chainCast_eq_pathChainCast {V : Type*} (P : PathComplex V) {i j : ℤ} (h : i = j)
    (x : (P.chainComplex ℝ).X i) :
    chainCast (P.chainComplex ℝ) h x = P.chainCast ℝ h x := by
  subst h; simp

private theorem chainCast_ofNat_eq_invariantCast {V : Type*} (P : PathComplex V) {p q : ℕ}
    (h : p = q) (x : P.invariantSubmodule ℝ p) :
    chainCast (P.chainComplex ℝ) (congrArg Int.ofNat h) x = P.invariantCast ℝ h x := by
  subst h
  exact (chainCast_rfl (P.chainComplex ℝ) (Int.ofNat p) x).trans (by simp; rfl)

private theorem d_succ_eq_chainCast_boundaryMap (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) (i : ℤ)
    (w : C.X (i + 1)) :
    (C.d (i + 1) i).hom w = chainCast C (add_sub_cancel_right i 1) (boundaryMap C (i + 1) w) := by
  rw [boundaryMap_apply]
  have hgen : ∀ (j : ℤ) (hj : j = i) (z : C.X (i + 1)),
      (C.d (i + 1) i).hom z = chainCast C hj ((C.d (i + 1) j).hom z) := by
    intro j hj z; subst hj; simp
  exact hgen (i + 1 - 1) (add_sub_cancel_right i 1) w

private theorem boundaryMap_chainCast (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {a b : ℤ}
    (hab : a = b) (z : C.X a) :
    boundaryMap C b (chainCast C hab z) =
      chainCast C (by omega : a - 1 = b - 1) (boundaryMap C a z) := by
  subst hab; simp

private theorem incoming_chainCast (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {r i : ℤ}
    (h : r = i + 1) (z : C.X r) :
    (C.d (i + 1) i).hom (chainCast C h z) =
      chainCast C (by omega : r - 1 = i) (boundaryMap C r z) := by
  subst h
  rw [chainCast_rfl, d_succ_eq_chainCast_boundaryMap]

private theorem boundaryMap_ofNat_succ {V : Type*} (P : PathComplex V) (m : ℕ)
    (u : P.invariantSubmodule ℝ (m + 1)) :
    boundaryMap (P.chainComplex ℝ) ((m + 1 : ℕ) : ℤ) u =
      chainCast (P.chainComplex ℝ) (by omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1)
        (P.invariantBoundary ℝ m u) := by
  have h1 := d_succ_eq_chainCast_boundaryMap (P.chainComplex ℝ) (m : ℤ) u
  have hd : ((P.chainComplex ℝ).d ((m : ℤ) + 1) (m : ℤ)).hom u = P.invariantBoundary ℝ m u := by
    rw [P.chainComplex_d_succ ℝ m]; rfl
  have h2 := congrArg
    (chainCast (P.chainComplex ℝ) (by omega : (m : ℤ) = (m : ℤ) + 1 - 1)) (hd.symm.trans h1)
  rw [chainCast_chainCast, chainCast_rfl] at h2
  exact h2.symm

private theorem boundaryAdjoint_eq_chainCast_coboundaryMap
    (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) [∀ i : ℤ, FiniteDimensional ℝ (C.X i)]
    (ι : InnerStructure C) (i : ℤ) (w : C.X (i - 1)) :
    boundaryAdjoint C ι i w =
      chainCast C (sub_add_cancel i 1) (coboundaryMap C ι (i - 1) w) := by
  rw [boundaryAdjoint_def, coboundaryMap_def]
  have hgen : ∀ (q : ℤ) (hq : q = i),
      dAdjoint C ι i (i - 1) w = chainCast C hq (dAdjoint C ι q (i - 1) w) := by
    intro q hq; subst hq; simp
  exact hgen (i - 1 + 1) (sub_add_cancel i 1)

private theorem boundaryAdjoint_chainCast (C : ChainComplex (ModuleCat.{u} ℝ) ℤ)
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) {r i : ℤ} (h : r = i - 1)
    (z : C.X r) :
    boundaryAdjoint C ι i (chainCast C h z) =
      chainCast C (by omega : r + 1 = i) (coboundaryMap C ι r z) := by
  subst h
  rw [chainCast_rfl, boundaryAdjoint_eq_chainCast_coboundaryMap]

private theorem inner_sum_right_core {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (ι : InnerStructure C) (i : ℤ) {α : Type*} (s : Finset α) (x : C.X i) (f : α → C.X i) :
    (ι i).inner x (∑ k ∈ s, f k) = ∑ k ∈ s, (ι i).inner x (f k) := by
  rw [← inner_ofChain ι i]
  have hsum := map_sum (toEquippedLinearEquiv ι i) f s
  simp only [toEquippedLinearEquiv_apply] at hsum
  rw [hsum, inner_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ inner_ofChain ι i _ _

private theorem inner_add_right_core {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (ι : InnerStructure C) (i : ℤ) (x y z : C.X i) :
    (ι i).inner x (y + z) = (ι i).inner x y + (ι i).inner x z := by
  rw [← inner_ofChain ι i, ofChain_add, inner_add_right, inner_ofChain, inner_ofChain]

private theorem inner_add_left_core {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (ι : InnerStructure C) (i : ℤ) (x y z : C.X i) :
    (ι i).inner (x + y) z = (ι i).inner x z + (ι i).inner y z := by
  rw [← inner_ofChain ι i, ofChain_add, inner_add_left, inner_ofChain, inner_ofChain]

private theorem inner_sub_left_core {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (ι : InnerStructure C) (i : ℤ) (x y z : C.X i) :
    (ι i).inner (x - y) z = (ι i).inner x z - (ι i).inner y z := by
  rw [← inner_ofChain ι i, ofChain_sub, inner_sub_left, inner_ofChain, inner_ofChain]

private theorem eq_of_inner_eq_forall {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (ι : InnerStructure C) (i : ℤ) {x y : C.X i}
    (h : ∀ w : C.X i, (ι i).inner x w = (ι i).inner y w) : x = y := by
  rw [← sub_eq_zero, ← inner_self_eq_zero_core ι i, inner_sub_left_core, h, sub_self]

/-- `ℤ`-graded bilinear cross product on real GLMY path chain complexes, coinciding with
`chainCrossProduct PX PY ℝ p q`. -/
def boxChainMul {X : Type u} {Y : Type v} (PX : PathComplex X) (PY : PathComplex Y) (p q : ℤ) :
    (PX.chainComplex ℝ).X p →ₗ[ℝ] (PY.chainComplex ℝ).X q →ₗ[ℝ]
      ((PX.boxProd PY).chainComplex ℝ).X (p + q) :=
  chainCrossProduct PX PY ℝ p q

theorem boxChainMul_def {X : Type u} {Y : Type v} (PX : PathComplex X) (PY : PathComplex Y)
    (p q : ℤ) :
    boxChainMul PX PY p q = chainCrossProduct PX PY ℝ p q := by rfl

@[simp]
theorem boxChainMul_apply {X : Type u} {Y : Type v} (PX : PathComplex X) (PY : PathComplex Y)
    (p q : ℤ) (u : (PX.chainComplex ℝ).X p) (v : (PY.chainComplex ℝ).X q) :
    boxChainMul PX PY p q u v = chainCrossProduct PX PY ℝ p q u v := by rfl

@[simp]
theorem boxChainMul_ofNat {X : Type u} {Y : Type v} (PX : PathComplex X) (PY : PathComplex Y)
    (p q : ℕ) (u : PX.invariantSubmodule ℝ p) (v : PY.invariantSubmodule ℝ q) :
    boxChainMul PX PY (p : ℤ) (q : ℤ) u v = invariantCrossProduct PX PY ℝ p q u v :=
  chainCrossProduct_ofNat PX PY ℝ p q u v

@[simp]
theorem boxChainMul_neg_left {X : Type u} {Y : Type v} (PX : PathComplex X) (PY : PathComplex Y)
    {p : ℤ} (hp : p < 0) (q : ℤ) :
    boxChainMul PX PY p q = 0 :=
  chainCrossProduct_neg_left PX PY ℝ hp q

@[simp]
theorem boxChainMul_neg_right {X : Type u} {Y : Type v} (PX : PathComplex X) (PY : PathComplex Y)
    (p : ℤ) {q : ℤ} (hq : q < 0) :
    boxChainMul PX PY p q = 0 :=
  chainCrossProduct_neg_right PX PY ℝ p hq

private theorem boxChainMul_chainCast_left {X : Type u} {Y : Type v}
    (PX : PathComplex X) (PY : PathComplex Y) {p₁ p₂ : ℤ} (hp : p₁ = p₂) (q : ℤ)
    (u : (PX.chainComplex ℝ).X p₁) (v : (PY.chainComplex ℝ).X q) :
    boxChainMul PX PY p₂ q (chainCast (PX.chainComplex ℝ) hp u) v =
      chainCast ((PX.boxProd PY).chainComplex ℝ) (congrArg (· + q) hp)
        (boxChainMul PX PY p₁ q u v) := by
  subst hp; simp

private theorem boxChainMul_chainCast_right {X : Type u} {Y : Type v}
    (PX : PathComplex X) (PY : PathComplex Y) (p : ℤ) {q₁ q₂ : ℤ} (hq : q₁ = q₂)
    (u : (PX.chainComplex ℝ).X p) (v : (PY.chainComplex ℝ).X q₁) :
    boxChainMul PX PY p q₂ u (chainCast (PY.chainComplex ℝ) hq v) =
      chainCast ((PX.boxProd PY).chainComplex ℝ) (congrArg (p + ·) hq)
        (boxChainMul PX PY p q₁ u v) := by
  subst hq; simp

private theorem boundaryMap_ofNat_cast_invariant {V : Type*} (P : PathComplex V) {m n : ℕ}
    (h : m = n + 1) (z : P.invariantSubmodule ℝ m) :
    boundaryMap (P.chainComplex ℝ) (m : ℤ) z =
      chainCast (P.chainComplex ℝ) (by omega : (n : ℤ) = (m : ℤ) - 1)
        (P.invariantBoundary ℝ n (P.invariantCast ℝ h z)) := by
  subst h
  exact (boundaryMap_ofNat_succ P n z).trans (by simp)

private theorem boundaryMap_boxChainMul_nat {X : Type u} {Y : Type v}
    (PX : PathComplex X) (PY : PathComplex Y) (p q : ℕ)
    (u : PX.invariantSubmodule ℝ p) (v : PY.invariantSubmodule ℝ q) :
    boundaryMap ((PX.boxProd PY).chainComplex ℝ) ((p : ℤ) + (q : ℤ))
        (boxChainMul PX PY (p : ℤ) (q : ℤ) u v) =
      chainCast ((PX.boxProd PY).chainComplex ℝ)
        (by omega : (p : ℤ) - 1 + (q : ℤ) = (p : ℤ) + (q : ℤ) - 1)
        (boxChainMul PX PY ((p : ℤ) - 1) (q : ℤ)
          (boundaryMap (PX.chainComplex ℝ) (p : ℤ) u) v) +
      (-1 : ℝ) ^ (p : ℤ) •
        chainCast ((PX.boxProd PY).chainComplex ℝ)
          (by omega : (p : ℤ) + ((q : ℤ) - 1) = (p : ℤ) + (q : ℤ) - 1)
          (boxChainMul PX PY (p : ℤ) ((q : ℤ) - 1) u
            (boundaryMap (PY.chainComplex ℝ) (q : ℤ) v)) := by
  let CZ := (PX.boxProd PY).chainComplex ℝ
  let uX : (PX.chainComplex ℝ).X (p : ℤ) := u
  let vY : (PY.chainComplex ℝ).X (q : ℤ) := v
  have hmul : boxChainMul PX PY (p : ℤ) (q : ℤ) uX vY =
      invariantCrossProduct PX PY ℝ p q u v :=
    boxChainMul_ofNat PX PY p q u v
  cases p with
  | zero =>
    cases q with
    | zero =>
      have : Subsingleton (CZ.X ((0 : ℤ) + (0 : ℤ) - 1)) :=
        (PX.boxProd PY).subsingleton_chainComplex_X_of_lt_zero ℝ (by decide)
      exact Subsingleton.elim _ _
    | succ q' =>
      have h0 : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
      have hzero : boxChainMul PX PY (((0 : ℕ) : ℤ) - 1) ((q' + 1 : ℕ) : ℤ)
          (boundaryMap (PX.chainComplex ℝ) ((0 : ℕ) : ℤ) uX) vY = 0 := by
        rw [boxChainMul_neg_left PX PY h0]; rfl
      rw [show boxChainMul PX PY (((0 : ℕ) : ℤ) - 1) ((q' + 1 : ℕ) : ℤ)
          (boundaryMap (PX.chainComplex ℝ) ((0 : ℕ) : ℤ) u) v = 0 from hzero,
        map_zero, zero_add, show (-1 : ℝ) ^ ((0 : ℕ) : ℤ) = 1 by simp, one_smul]
      let dv : (PY.chainComplex ℝ).X (q' : ℤ) := PY.invariantBoundary ℝ q' v
      have hv : boundaryMap (PY.chainComplex ℝ) ((q' + 1 : ℕ) : ℤ) vY =
          chainCast (PY.chainComplex ℝ) (by omega : (q' : ℤ) = ((q' + 1 : ℕ) : ℤ) - 1) dv :=
        boundaryMap_ofNat_succ PY q' v
      have hL : boundaryMap CZ (((0 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ))
          (boxChainMul PX PY ((0 : ℕ) : ℤ) ((q' + 1 : ℕ) : ℤ) uX vY) =
          chainCast CZ (by omega : (q' : ℤ) = ((0 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1)
            ((PX.boxProd PY).invariantBoundary ℝ q'
              ((PX.boxProd PY).invariantCast ℝ (Nat.zero_add (q' + 1))
                (invariantCrossProduct PX PY ℝ 0 (q' + 1) u v))) :=
        (congrArg (boundaryMap CZ _) hmul).trans
          (boundaryMap_ofNat_cast_invariant (PX.boxProd PY) (Nat.zero_add (q' + 1))
            (invariantCrossProduct PX PY ℝ 0 (q' + 1) u v))
      let z0 : CZ.X ((0 + q' : ℕ) : ℤ) :=
        invariantCrossProduct PX PY ℝ 0 q' u (PY.invariantBoundary ℝ q' v)
      have hz0 : ((PX.boxProd PY).invariantBoundary ℝ q'
            ((PX.boxProd PY).invariantCast ℝ (Nat.zero_add (q' + 1))
              (invariantCrossProduct PX PY ℝ 0 (q' + 1) u v)) : CZ.X (q' : ℤ)) =
          chainCast CZ (congrArg Int.ofNat (Nat.zero_add q')) z0 := by
        rw [invariantBoundary_invariantCrossProduct_zero_succ]
        exact (chainCast_ofNat_eq_invariantCast (PX.boxProd PY) (Nat.zero_add q') _).symm
      have hL' : boundaryMap CZ (((0 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ))
            (boxChainMul PX PY ((0 : ℕ) : ℤ) ((q' + 1 : ℕ) : ℤ) uX vY) =
          chainCast CZ (by omega : ((0 + q' : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1)
            z0 := by
        refine hL.trans ?_
        rw [hz0, chainCast_chainCast]
      have hR : chainCast CZ
            (by omega : (0 : ℤ) + (((q' + 1 : ℕ) : ℤ) - 1) = (0 : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1)
            (boxChainMul PX PY (0 : ℤ) (((q' + 1 : ℕ) : ℤ) - 1) uX
              (boundaryMap (PY.chainComplex ℝ) ((q' + 1 : ℕ) : ℤ) vY)) =
          chainCast CZ (by omega : ((0 + q' : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1)
            z0 := by
        rw [hv, boxChainMul_chainCast_right, chainCast_chainCast]
        exact congrArg (chainCast CZ _)
          (boxChainMul_ofNat PX PY 0 q' u (PY.invariantBoundary ℝ q' v))
      exact hL'.trans hR.symm
  | succ p' =>
    cases q with
    | zero =>
      have h0 : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
      have hzero : boxChainMul PX PY ((p' + 1 : ℕ) : ℤ) (((0 : ℕ) : ℤ) - 1) uX
          (boundaryMap (PY.chainComplex ℝ) ((0 : ℕ) : ℤ) vY) = 0 := by
        rw [boxChainMul_neg_right PX PY _ h0]; rfl
      rw [show boxChainMul PX PY ((p' + 1 : ℕ) : ℤ) (((0 : ℕ) : ℤ) - 1) u
          (boundaryMap (PY.chainComplex ℝ) ((0 : ℕ) : ℤ) v) = 0 from hzero,
        map_zero, smul_zero, add_zero]
      let du : (PX.chainComplex ℝ).X (p' : ℤ) := PX.invariantBoundary ℝ p' u
      have hu : boundaryMap (PX.chainComplex ℝ) ((p' + 1 : ℕ) : ℤ) uX =
          chainCast (PX.chainComplex ℝ) (by omega : (p' : ℤ) = ((p' + 1 : ℕ) : ℤ) - 1) du :=
        boundaryMap_ofNat_succ PX p' u
      let z0 : CZ.X ((p' + 0 : ℕ) : ℤ) :=
        invariantCrossProduct PX PY ℝ p' 0 (PX.invariantBoundary ℝ p' u) v
      have hL : boundaryMap CZ (((p' + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))
            (boxChainMul PX PY ((p' + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) uX vY) =
          chainCast CZ (by omega : ((p' + 0 : ℕ) : ℤ) = ((p' + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1)
            z0 := by
        refine (congrArg (boundaryMap CZ _) hmul).trans ?_
        refine (boundaryMap_ofNat_succ (PX.boxProd PY) p'
          (invariantCrossProduct PX PY ℝ (p' + 1) 0 u v)).trans ?_
        rw [invariantBoundary_invariantCrossProduct_succ_zero]
      have hR : chainCast CZ
            (by omega : (((p' + 1 : ℕ) : ℤ) - 1) + ((0 : ℕ) : ℤ) =
              ((p' + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1)
            (boxChainMul PX PY (((p' + 1 : ℕ) : ℤ) - 1) ((0 : ℕ) : ℤ)
              (boundaryMap (PX.chainComplex ℝ) ((p' + 1 : ℕ) : ℤ) uX) vY) =
          chainCast CZ (by omega : ((p' + 0 : ℕ) : ℤ) = ((p' + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1)
            z0 := by
        rw [hu, boxChainMul_chainCast_left, chainCast_chainCast]
        exact congrArg (chainCast CZ _)
          (boxChainMul_ofNat PX PY p' 0 (PX.invariantBoundary ℝ p' u) v)
      exact hL.trans hR.symm
    | succ q' =>
      let du : (PX.chainComplex ℝ).X (p' : ℤ) := PX.invariantBoundary ℝ p' u
      let dv : (PY.chainComplex ℝ).X (q' : ℤ) := PY.invariantBoundary ℝ q' v
      have hu : boundaryMap (PX.chainComplex ℝ) ((p' + 1 : ℕ) : ℤ) uX =
          chainCast (PX.chainComplex ℝ) (by omega : (p' : ℤ) = ((p' + 1 : ℕ) : ℤ) - 1) du :=
        boundaryMap_ofNat_succ PX p' u
      have hv : boundaryMap (PY.chainComplex ℝ) ((q' + 1 : ℕ) : ℤ) vY =
          chainCast (PY.chainComplex ℝ) (by omega : (q' : ℤ) = ((q' + 1 : ℕ) : ℤ) - 1) dv :=
        boundaryMap_ofNat_succ PY q' v
      let z1 : CZ.X ((p' + (q' + 1) : ℕ) : ℤ) :=
        invariantCrossProduct PX PY ℝ p' (q' + 1) (PX.invariantBoundary ℝ p' u) v
      let z2 : CZ.X ((p' + 1 + q' : ℕ) : ℤ) :=
        invariantCrossProduct PX PY ℝ (p' + 1) q' u (PY.invariantBoundary ℝ q' v)
      let t1 : CZ.X ((p' + 1 + q' : ℕ) : ℤ) :=
        (PX.boxProd PY).invariantCast ℝ (Nat.succ_add p' q').symm
          (invariantCrossProduct PX PY ℝ p' (q' + 1) (PX.invariantBoundary ℝ p' u) v)
      have ht1 : t1 = chainCast CZ (congrArg Int.ofNat (Nat.succ_add p' q').symm) z1 :=
        (chainCast_ofNat_eq_invariantCast (PX.boxProd PY) (Nat.succ_add p' q').symm _).symm
      have hL : boundaryMap CZ (((p' + 1 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ))
            (boxChainMul PX PY ((p' + 1 : ℕ) : ℤ) ((q' + 1 : ℕ) : ℤ) uX vY) =
          chainCast CZ (by omega : ((p' + (q' + 1) : ℕ) : ℤ) =
            ((p' + 1 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1) z1 +
          (-1 : ℝ) ^ ((p' + 1 : ℕ) : ℤ) •
            chainCast CZ (by omega : ((p' + 1 + q' : ℕ) : ℤ) =
              ((p' + 1 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1) z2 := by
        refine (congrArg (boundaryMap CZ _) hmul).trans ?_
        refine (boundaryMap_ofNat_succ (PX.boxProd PY) (p' + 1 + q')
          (invariantCrossProduct PX PY ℝ (p' + 1) (q' + 1) u v)).trans ?_
        rw [invariantBoundary_invariantCrossProduct_succ_succ]
        refine (map_add (chainCast CZ _) t1 ((-1 : ℝ) ^ (p' + 1) • z2)).trans ?_
        rw [map_smul, ht1, chainCast_chainCast, zpow_natCast]
      have hR1 : chainCast CZ
            (by omega : (((p' + 1 : ℕ) : ℤ) - 1) + ((q' + 1 : ℕ) : ℤ) =
              ((p' + 1 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1)
            (boxChainMul PX PY (((p' + 1 : ℕ) : ℤ) - 1) ((q' + 1 : ℕ) : ℤ)
              (boundaryMap (PX.chainComplex ℝ) ((p' + 1 : ℕ) : ℤ) uX) vY) =
          chainCast CZ (by omega : ((p' + (q' + 1) : ℕ) : ℤ) =
            ((p' + 1 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1) z1 := by
        rw [hu, boxChainMul_chainCast_left, chainCast_chainCast]
        exact congrArg (chainCast CZ _)
          (boxChainMul_ofNat PX PY p' (q' + 1) (PX.invariantBoundary ℝ p' u) v)
      have hR2 : chainCast CZ
            (by omega : ((p' + 1 : ℕ) : ℤ) + (((q' + 1 : ℕ) : ℤ) - 1) =
              ((p' + 1 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1)
            (boxChainMul PX PY ((p' + 1 : ℕ) : ℤ) (((q' + 1 : ℕ) : ℤ) - 1) uX
              (boundaryMap (PY.chainComplex ℝ) ((q' + 1 : ℕ) : ℤ) vY)) =
          chainCast CZ (by omega : ((p' + 1 + q' : ℕ) : ℤ) =
            ((p' + 1 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1) z2 := by
        rw [hv, boxChainMul_chainCast_right, chainCast_chainCast]
        exact congrArg (chainCast CZ _)
          (boxChainMul_ofNat PX PY (p' + 1) q' u (PY.invariantBoundary ℝ q' v))
      rw [hL, hR1, hR2]

/-- Graded boundary Leibniz rule for `boxChainMul` in all integer bidegrees `(p, q)`. -/
theorem boundaryMap_boxChainMul {X : Type u} {Y : Type v}
    (PX : PathComplex X) (PY : PathComplex Y) (p q : ℤ)
    (u : (PX.chainComplex ℝ).X p) (v : (PY.chainComplex ℝ).X q) :
    boundaryMap ((PX.boxProd PY).chainComplex ℝ) (p + q) (boxChainMul PX PY p q u v) =
      chainCast ((PX.boxProd PY).chainComplex ℝ) (by omega : p - 1 + q = p + q - 1)
        (boxChainMul PX PY (p - 1) q (boundaryMap (PX.chainComplex ℝ) p u) v) +
      (-1 : ℝ) ^ p •
        chainCast ((PX.boxProd PY).chainComplex ℝ) (by omega : p + (q - 1) = p + q - 1)
          (boxChainMul PX PY p (q - 1) u (boundaryMap (PY.chainComplex ℝ) q v)) := by
  cases p with
  | negSucc a =>
    have hp : Int.negSucc a < 0 := Int.negSucc_lt_zero a
    simp [hp]
  | ofNat p =>
    cases q with
    | negSucc b =>
      have hq : Int.negSucc b < 0 := Int.negSucc_lt_zero b
      simp [hq]
    | ofNat q =>
      exact boundaryMap_boxChainMul_nat PX PY p q u v

/-- Multiplicativity of the normalized chain inner product under `boxChainMul`. -/
theorem normInnerStructure_boxChainMul_eq {X : Type u} {Y : Type v}
    (PX : PathComplex X) (PY : PathComplex Y) (p q : ℤ)
    (u₁ v₁ : (PX.chainComplex ℝ).X p) (u₂ v₂ : (PY.chainComplex ℝ).X q) :
    ((PX.boxProd PY).normInnerStructure (p + q)).inner
        (boxChainMul PX PY p q u₁ u₂) (boxChainMul PX PY p q v₁ v₂) =
      (PX.normInnerStructure p).inner u₁ v₁ * (PY.normInnerStructure q).inner u₂ v₂ :=
  normInnerStructure_chainCrossProduct_eq PX PY p q u₁ v₁ u₂ v₂

/-- Bidegree orthogonality of the normalized chain inner product under `boxChainMul`. -/
theorem normInnerStructure_boxChainMul_of_ne {X : Type u} {Y : Type v}
    (PX : PathComplex X) (PY : PathComplex Y) {p₁ q₁ p₂ q₂ : ℤ}
    (h : p₁ + q₁ = p₂ + q₂) (hp : p₁ ≠ p₂)
    (u₁ : (PX.chainComplex ℝ).X p₁) (u₂ : (PY.chainComplex ℝ).X q₁)
    (v₁ : (PX.chainComplex ℝ).X p₂) (v₂ : (PY.chainComplex ℝ).X q₂) :
    ((PX.boxProd PY).normInnerStructure (p₂ + q₂)).inner
        (chainCast ((PX.boxProd PY).chainComplex ℝ) h (boxChainMul PX PY p₁ q₁ u₁ u₂))
        (boxChainMul PX PY p₂ q₂ v₁ v₂) = 0 := by
  rw [chainCast_eq_pathChainCast]
  exact normInnerStructure_chainCrossProduct_of_ne PX PY h hp u₁ u₂ v₁ v₂

/-- Every chain in `((PX.boxProd PY).chainComplex ℝ).X r` is a finite sum of `boxChainMul`
tensors of total degree `r`. -/
theorem exists_sum_boxChainMul {X : Type u} {Y : Type v}
    (PX : PathComplex X) (PY : PathComplex Y) {r : ℤ}
    (w : ((PX.boxProd PY).chainComplex ℝ).X r) :
    ∃ (n : ℕ) (p q : Fin n → ℤ) (hpq : ∀ i, p i + q i = r)
      (u : ∀ i, (PX.chainComplex ℝ).X (p i)) (v : ∀ i, (PY.chainComplex ℝ).X (q i)),
      w = ∑ i : Fin n, chainCast ((PX.boxProd PY).chainComplex ℝ) (hpq i)
        (boxChainMul PX PY (p i) (q i) (u i) (v i)) := by
  cases r with
  | negSucc k =>
    have : Subsingleton (((PX.boxProd PY).chainComplex ℝ).X (Int.negSucc k)) :=
      (PX.boxProd PY).subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k)
    exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      Subsingleton.elim _ _⟩
  | ofNat m =>
    let w' : (PX.boxProd PY).invariantSubmodule ℝ m := w
    obtain ⟨n, p', q', hpq', u', v', hw'⟩ := exists_sum_invariantCrossProduct w'
    have hpqZ : ∀ i : Fin n, (p' i : ℤ) + (q' i : ℤ) = Int.ofNat m := fun i ↦ by
      rw [Int.ofNat_eq_natCast]; exact_mod_cast hpq' i
    refine ⟨n, fun i ↦ (p' i : ℤ), fun i ↦ (q' i : ℤ), hpqZ, fun i ↦ u' i, fun i ↦ v' i, ?_⟩
    change w' = ∑ i : Fin n, chainCast ((PX.boxProd PY).chainComplex ℝ) (hpqZ i)
      (boxChainMul PX PY (p' i : ℤ) (q' i : ℤ) (u' i) (v' i))
    rw [hw']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [boxChainMul_ofNat]
    exact (chainCast_ofNat_eq_invariantCast (PX.boxProd PY) (hpq' i)
      (invariantCrossProduct PX PY ℝ (p' i) (q' i) (u' i) (v' i))).symm

end BoxChainMul

section AdjointAndLaplacianLeibniz

/-- Normalized adjoint Leibniz rule for the box-product chain multiplication:
`∂^*(u × v) = (∂^* u) × v + (-1)^p u × (∂^* v)` for all integer degrees `p, q : ℤ`. -/
theorem coboundaryMap_boxChainMul {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y) (p q : ℤ)
    (u : (PX.chainComplex ℝ).X p) (v : (PY.chainComplex ℝ).X q) :
    coboundaryMap ((PX.boxProd PY).chainComplex ℝ) (PX.boxProd PY).normInnerStructure (p + q)
        (boxChainMul PX PY p q u v) =
      chainCast ((PX.boxProd PY).chainComplex ℝ) (by omega : p + 1 + q = p + q + 1)
        (boxChainMul PX PY (p + 1) q
          (coboundaryMap (PX.chainComplex ℝ) PX.normInnerStructure p u) v) +
      (-1 : ℝ) ^ p •
        chainCast ((PX.boxProd PY).chainComplex ℝ) (by omega : p + (q + 1) = p + q + 1)
          (boxChainMul PX PY p (q + 1) u
            (coboundaryMap (PY.chainComplex ℝ) PY.normInnerStructure q v)) := by
  let C := (PX.boxProd PY).chainComplex ℝ
  let ι := (PX.boxProd PY).normInnerStructure
  refine eq_of_inner_eq_forall ι (p + q + 1) fun w ↦ ?_
  obtain ⟨n, p', q', hpq', φ, ψ, rfl⟩ := exists_sum_boxChainMul PX PY w
  rw [inner_sum_right_core, inner_sum_right_core]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_coboundaryMap_left, incoming_chainCast C (hpq' k), boundaryMap_boxChainMul,
    map_add, map_smul, chainCast_chainCast, chainCast_chainCast, inner_add_right_core,
    inner_smul_right_core, inner_add_left_core, inner_smul_left_core]
  congr 1
  · have hterm1 : ∀ (a b : ℤ) (hab : a + b = p + q + 1)
        (φ₀ : (PX.chainComplex ℝ).X a) (ψ₀ : (PY.chainComplex ℝ).X b),
        (ι (p + q)).inner (boxChainMul PX PY p q u v)
          (chainCast C (by omega : a - 1 + b = p + q)
            (boxChainMul PX PY (a - 1) b (boundaryMap (PX.chainComplex ℝ) a φ₀) ψ₀)) =
        (ι (p + q + 1)).inner
          (chainCast C (by omega : p + 1 + q = p + q + 1)
            (boxChainMul PX PY (p + 1) q
              (coboundaryMap (PX.chainComplex ℝ) PX.normInnerStructure p u) v))
          (chainCast C hab (boxChainMul PX PY a b φ₀ ψ₀)) := fun a b hab φ₀ ψ₀ ↦ by
      by_cases ha : a = p + 1
      · have hb : b = q := by omega
        subst a; subst b
        have hL : (ι (p + q)).inner (boxChainMul PX PY p q u v)
            (chainCast C (by omega : p + 1 - 1 + q = p + q)
              (boxChainMul PX PY (p + 1 - 1) q
                (boundaryMap (PX.chainComplex ℝ) (p + 1) φ₀) ψ₀)) =
            (PX.normInnerStructure p).inner u (((PX.chainComplex ℝ).d (p + 1) p).hom φ₀) *
              (PY.normInnerStructure q).inner v ψ₀ := by
          rw [d_succ_eq_chainCast_boundaryMap, ← normInnerStructure_boxChainMul_eq,
            boxChainMul_chainCast_left]
        have hR : (ι (p + q + 1)).inner
            (chainCast C (by omega : p + 1 + q = p + q + 1)
              (boxChainMul PX PY (p + 1) q
                (coboundaryMap (PX.chainComplex ℝ) PX.normInnerStructure p u) v))
            (chainCast C hab (boxChainMul PX PY (p + 1) q φ₀ ψ₀)) =
            (PX.normInnerStructure (p + 1)).inner
              (coboundaryMap (PX.chainComplex ℝ) PX.normInnerStructure p u) φ₀ *
              (PY.normInnerStructure q).inner v ψ₀ := by
          rw [inner_chainCast, normInnerStructure_boxChainMul_eq]
        rw [hL, hR, inner_coboundaryMap_left]
      · have hL0 : (ι (p + q)).inner (boxChainMul PX PY p q u v)
            (chainCast C (by omega : a - 1 + b = p + q)
              (boxChainMul PX PY (a - 1) b (boundaryMap (PX.chainComplex ℝ) a φ₀) ψ₀)) = 0 := by
          rw [inner_comm_core]
          exact normInnerStructure_boxChainMul_of_ne PX PY
            (by omega : a - 1 + b = p + q) (by omega) _ _ _ _
        have hR0 : (ι (p + q + 1)).inner
            (chainCast C (by omega : p + 1 + q = p + q + 1)
              (boxChainMul PX PY (p + 1) q
                (coboundaryMap (PX.chainComplex ℝ) PX.normInnerStructure p u) v))
            (chainCast C hab (boxChainMul PX PY a b φ₀ ψ₀)) = 0 := by
          have hcast : p + 1 + q = a + b := by omega
          rw [← chainCast_chainCast C hcast hab, inner_chainCast]
          exact normInnerStructure_boxChainMul_of_ne PX PY hcast (by omega) _ _ _ _
        rw [hL0, hR0]
    exact hterm1 (p' k) (q' k) (hpq' k) (φ k) (ψ k)
  · have hterm2 : ∀ (a b : ℤ) (hab : a + b = p + q + 1)
        (φ₀ : (PX.chainComplex ℝ).X a) (ψ₀ : (PY.chainComplex ℝ).X b),
        (-1 : ℝ) ^ a *
          (ι (p + q)).inner (boxChainMul PX PY p q u v)
            (chainCast C (by omega : a + (b - 1) = p + q)
              (boxChainMul PX PY a (b - 1) φ₀ (boundaryMap (PY.chainComplex ℝ) b ψ₀))) =
        (-1 : ℝ) ^ p *
          (ι (p + q + 1)).inner
            (chainCast C (by omega : p + (q + 1) = p + q + 1)
              (boxChainMul PX PY p (q + 1) u
                (coboundaryMap (PY.chainComplex ℝ) PY.normInnerStructure q v)))
            (chainCast C hab (boxChainMul PX PY a b φ₀ ψ₀)) := fun a b hab φ₀ ψ₀ ↦ by
      by_cases ha : a = p
      · have hb : b = q + 1 := by omega
        subst a; subst b
        have hL : (ι (p + q)).inner (boxChainMul PX PY p q u v)
            (chainCast C (by omega : p + (q + 1 - 1) = p + q)
              (boxChainMul PX PY p (q + 1 - 1) φ₀
                (boundaryMap (PY.chainComplex ℝ) (q + 1) ψ₀))) =
            (PX.normInnerStructure p).inner u φ₀ *
              (PY.normInnerStructure q).inner v (((PY.chainComplex ℝ).d (q + 1) q).hom ψ₀) := by
          rw [d_succ_eq_chainCast_boundaryMap, ← normInnerStructure_boxChainMul_eq,
            boxChainMul_chainCast_right]
        have hR : (ι (p + q + 1)).inner
            (chainCast C (by omega : p + (q + 1) = p + q + 1)
              (boxChainMul PX PY p (q + 1) u
                (coboundaryMap (PY.chainComplex ℝ) PY.normInnerStructure q v)))
            (chainCast C hab (boxChainMul PX PY p (q + 1) φ₀ ψ₀)) =
            (PX.normInnerStructure p).inner u φ₀ *
              (PY.normInnerStructure (q + 1)).inner
                (coboundaryMap (PY.chainComplex ℝ) PY.normInnerStructure q v) ψ₀ := by
          rw [inner_chainCast, normInnerStructure_boxChainMul_eq]
        rw [hL, hR, inner_coboundaryMap_left]
      · have hL0 : (ι (p + q)).inner (boxChainMul PX PY p q u v)
            (chainCast C (by omega : a + (b - 1) = p + q)
              (boxChainMul PX PY a (b - 1) φ₀ (boundaryMap (PY.chainComplex ℝ) b ψ₀))) = 0 := by
          rw [inner_comm_core]
          exact normInnerStructure_boxChainMul_of_ne PX PY
            (by omega : a + (b - 1) = p + q) ha _ _ _ _
        have hR0 : (ι (p + q + 1)).inner
            (chainCast C (by omega : p + (q + 1) = p + q + 1)
              (boxChainMul PX PY p (q + 1) u
                (coboundaryMap (PY.chainComplex ℝ) PY.normInnerStructure q v)))
            (chainCast C hab (boxChainMul PX PY a b φ₀ ψ₀)) = 0 := by
          have hcast : p + (q + 1) = a + b := by omega
          rw [← chainCast_chainCast C hcast hab, inner_chainCast]
          exact normInnerStructure_boxChainMul_of_ne PX PY hcast (Ne.symm ha) _ _ _ _
        rw [hL0, hR0, mul_zero, mul_zero]
    exact hterm2 (p' k) (q' k) (hpq' k) (φ k) (ψ k)

/-- Normalized adjoint Leibniz rule specialized to nonnegative degrees `p, q : ℕ`. -/
theorem coboundaryMap_boxChainMul_ofNat {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y) (p q : ℕ)
    (u : (PX.chainComplex ℝ).X (p : ℤ)) (v : (PY.chainComplex ℝ).X (q : ℤ)) :
    coboundaryMap ((PX.boxProd PY).chainComplex ℝ) (PX.boxProd PY).normInnerStructure
        ((p : ℤ) + (q : ℤ)) (boxChainMul PX PY (p : ℤ) (q : ℤ) u v) =
      chainCast ((PX.boxProd PY).chainComplex ℝ)
        (by omega : (p : ℤ) + 1 + (q : ℤ) = (p : ℤ) + (q : ℤ) + 1)
        (boxChainMul PX PY ((p : ℤ) + 1) (q : ℤ)
          (coboundaryMap (PX.chainComplex ℝ) PX.normInnerStructure (p : ℤ) u) v) +
      (-1 : ℝ) ^ p •
        chainCast ((PX.boxProd PY).chainComplex ℝ)
          (by omega : (p : ℤ) + ((q : ℤ) + 1) = (p : ℤ) + (q : ℤ) + 1)
          (boxChainMul PX PY (p : ℤ) ((q : ℤ) + 1) u
            (coboundaryMap (PY.chainComplex ℝ) PY.normInnerStructure (q : ℤ) v)) := by
  simpa only [zpow_natCast] using coboundaryMap_boxChainMul PX PY (p : ℤ) (q : ℤ) u v

private theorem negOnePow_zpow_mul_self (p : ℤ) : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show p + p = 2 * p by ring, zpow_mul]
  norm_num

private theorem negOnePow_zpow_add_one (p : ℤ) : (-1 : ℝ) ^ (p + 1) = -((-1 : ℝ) ^ p) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring

private theorem negOnePow_zpow_sub_one (p : ℤ) : (-1 : ℝ) ^ (p - 1) = -((-1 : ℝ) ^ p) := by
  rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring

/-- Normalized Hodge Laplacian Leibniz rule on box products of path complexes:
`Δ(u × v) = (Δu) × v + u × (Δv)` for all integer degrees `p, q : ℤ`. -/
theorem hodgeLaplacian_boxChainMul {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y) (p q : ℤ)
    (u : (PX.chainComplex ℝ).X p) (v : (PY.chainComplex ℝ).X q) :
    hodgeLaplacian ((PX.boxProd PY).chainComplex ℝ) (PX.boxProd PY).normInnerStructure (p + q)
        (boxChainMul PX PY p q u v) =
      boxChainMul PX PY p q
        (hodgeLaplacian (PX.chainComplex ℝ) PX.normInnerStructure p u) v +
      boxChainMul PX PY p q u
        (hodgeLaplacian (PY.chainComplex ℝ) PY.normInnerStructure q v) := by
  let C := (PX.boxProd PY).chainComplex ℝ
  let ι := (PX.boxProd PY).normInnerStructure
  let du := boundaryMap (PX.chainComplex ℝ) p u
  let dv := boundaryMap (PY.chainComplex ℝ) q v
  let dsu := coboundaryMap (PX.chainComplex ℝ) PX.normInnerStructure p u
  let dsv := coboundaryMap (PY.chainComplex ℝ) PY.normInnerStructure q v
  let A : C.X (p + q) := chainCast C (by omega : p + 1 + (q - 1) = p + q)
    (boxChainMul PX PY (p + 1) (q - 1) dsu dv)
  let B : C.X (p + q) := chainCast C (by omega : p - 1 + (q + 1) = p + q)
    (boxChainMul PX PY (p - 1) (q + 1) du dsv)
  have hddstar : (C.d (p + q + 1) (p + q)).hom (coboundaryMap C ι (p + q)
      (boxChainMul PX PY p q u v)) =
      boxChainMul PX PY p q (((PX.chainComplex ℝ).d (p + 1) p).hom dsu) v +
      (-1 : ℝ) ^ (p + 1) • A + (-1 : ℝ) ^ p • B +
      boxChainMul PX PY p q u (((PY.chainComplex ℝ).d (q + 1) q).hom dsv) := by
    rw [coboundaryMap_boxChainMul, map_add, map_smul,
      incoming_chainCast C (by omega : p + 1 + q = p + q + 1),
      incoming_chainCast C (by omega : p + (q + 1) = p + q + 1),
      boundaryMap_boxChainMul, boundaryMap_boxChainMul, map_add, map_add, map_smul, map_smul,
      chainCast_chainCast, chainCast_chainCast, chainCast_chainCast, chainCast_chainCast,
      smul_add, smul_smul, negOnePow_zpow_mul_self, one_smul]
    rw [d_succ_eq_chainCast_boundaryMap (PX.chainComplex ℝ) p dsu,
      d_succ_eq_chainCast_boundaryMap (PY.chainComplex ℝ) q dsv,
      boxChainMul_chainCast_left, boxChainMul_chainCast_right]
    dsimp only [A, B, du, dv, dsu, dsv]
    abel
  have hdstard : boundaryAdjoint C ι (p + q)
      (boundaryMap C (p + q) (boxChainMul PX PY p q u v)) =
      boxChainMul PX PY p q
        (boundaryAdjoint (PX.chainComplex ℝ) PX.normInnerStructure p du) v +
      (-1 : ℝ) ^ (p - 1) • B + (-1 : ℝ) ^ p • A +
      boxChainMul PX PY p q u
        (boundaryAdjoint (PY.chainComplex ℝ) PY.normInnerStructure q dv) := by
    rw [boundaryMap_boxChainMul, map_add, map_smul,
      boundaryAdjoint_chainCast C ι (by omega : p - 1 + q = p + q - 1),
      boundaryAdjoint_chainCast C ι (by omega : p + (q - 1) = p + q - 1),
      coboundaryMap_boxChainMul, coboundaryMap_boxChainMul, map_add, map_add, map_smul, map_smul,
      chainCast_chainCast, chainCast_chainCast, chainCast_chainCast, chainCast_chainCast,
      smul_add, smul_smul, negOnePow_zpow_mul_self, one_smul]
    rw [boundaryAdjoint_eq_chainCast_coboundaryMap (PX.chainComplex ℝ) PX.normInnerStructure p du,
      boundaryAdjoint_eq_chainCast_coboundaryMap (PY.chainComplex ℝ) PY.normInnerStructure q dv,
      boxChainMul_chainCast_left, boxChainMul_chainCast_right]
    dsimp only [A, B, du, dv, dsu, dsv]
    abel
  rw [hodgeLaplacian_apply, hodgeLaplacian_apply, hodgeLaplacian_apply, map_add,
    LinearMap.add_apply, map_add, hddstar, hdstard, negOnePow_zpow_add_one,
    negOnePow_zpow_sub_one, neg_smul, neg_smul]
  dsimp only [du, dv, dsu, dsv]
  abel

end AdjointAndLaplacianLeibniz

section HomologyKunneth

private theorem sum_laplacianEigenvalues_eq_zero_finrank_homology {W : Type*} [Finite W]
    (P : PathComplex W) (m : ℕ) :
    (∑ k : Fin (Module.finrank ℝ ((P.chainComplex ℝ).X (m : ℤ))),
      if laplacianEigenvalues (P.chainComplex ℝ) P.normInnerStructure (m : ℤ) k = 0
      then (1 : ℝ) else 0) =
    (Module.finrank ℝ ((P.chainComplex ℝ).homology (m : ℤ)) : ℝ) := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_laplacianEigenvalues_eq_finrank_eigenspace, laplacianEigenspace_zero,
    finrank_harmonicSubspace]

private theorem finrank_homology_eq_zero_of_lt_zero {W : Type*} (P : PathComplex W) {i : ℤ}
    (hi : i < 0) :
    Module.finrank ℝ ((P.chainComplex ℝ).homology i) = 0 := by
  have : Subsingleton ((P.chainComplex ℝ).X i) := P.subsingleton_chainComplex_X_of_lt_zero ℝ hi
  have h0 : Module.finrank ℝ ((P.chainComplex ℝ).X i) = 0 := Module.finrank_zero_of_subsingleton
  exact Nat.eq_zero_of_le_zero (h0 ▸ (P.chainComplex ℝ).finrank_homology_le_finrank_X i)

/-- Homology Künneth rank formula in nonnegative degree `r : ℕ`:
`dim H_r(P_X □ P_Y) = ∑_{p=0}^r dim H_p(P_X) * dim H_{r-p}(P_Y)`. -/
theorem finrank_homology_boxProd {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y) (r : ℕ) :
    Module.finrank ℝ (((PX.boxProd PY).chainComplex ℝ).homology (r : ℤ)) =
      ∑ p ∈ Finset.range (r + 1),
        Module.finrank ℝ ((PX.chainComplex ℝ).homology (p : ℤ)) *
          Module.finrank ℝ ((PY.chainComplex ℝ).homology ((r - p : ℕ) : ℤ)) := by
  classical
  let CX := PX.chainComplex ℝ
  let CY := PY.chainComplex ℝ
  let CZ := (PX.boxProd PY).chainComplex ℝ
  let ιX := PX.normInnerStructure
  let ιY := PY.normInnerStructure
  let ιZ := (PX.boxProd PY).normInnerStructure
  let bX := fun p : ℕ ↦ (isSymmetric_equippedHodgeLaplacian CX ιX (p : ℤ)).eigenvectorBasis
    (toEquippedLinearEquiv ιX (p : ℤ)).finrank_eq.symm
  let bY := fun q : ℕ ↦ (isSymmetric_equippedHodgeLaplacian CY ιY (q : ℤ)).eigenvectorBasis
    (toEquippedLinearEquiv ιY (q : ℤ)).finrank_eq.symm
  let uX : ∀ p : ℕ, Fin (Module.finrank ℝ (CX.X (p : ℤ))) → CX.X (p : ℤ) :=
    fun p i ↦ (bX p i).toChain
  let uY : ∀ q : ℕ, Fin (Module.finrank ℝ (CY.X (q : ℤ))) → CY.X (q : ℤ) :=
    fun q j ↦ (bY q j).toChain
  have huX_eig : ∀ (p : ℕ) (i : Fin (Module.finrank ℝ (CX.X (p : ℤ)))),
      hodgeLaplacian CX ιX (p : ℤ) (uX p i) = laplacianEigenvalues CX ιX (p : ℤ) i • uX p i :=
    fun p i ↦ by
      apply (toEquippedLinearEquiv ιX (p : ℤ)).injective
      rw [toEquippedLinearEquiv_apply, toEquippedLinearEquiv_apply, ofChain_hodgeLaplacian,
        ofChain_smul, laplacianEigenvalues_def]
      exact (isSymmetric_equippedHodgeLaplacian CX ιX (p : ℤ)).apply_eigenvectorBasis _ i
  have huY_eig : ∀ (q : ℕ) (j : Fin (Module.finrank ℝ (CY.X (q : ℤ)))),
      hodgeLaplacian CY ιY (q : ℤ) (uY q j) = laplacianEigenvalues CY ιY (q : ℤ) j • uY q j :=
    fun q j ↦ by
      apply (toEquippedLinearEquiv ιY (q : ℤ)).injective
      rw [toEquippedLinearEquiv_apply, toEquippedLinearEquiv_apply, ofChain_hodgeLaplacian,
        ofChain_smul, laplacianEigenvalues_def]
      exact (isSymmetric_equippedHodgeLaplacian CY ιY (q : ℤ)).apply_eigenvectorBasis _ j
  let κ := Σ p : Fin (r + 1),
    Fin (Module.finrank ℝ (CX.X (p.1 : ℤ))) × Fin (Module.finrank ℝ (CY.X ((r - p.1 : ℕ) : ℤ)))
  have hcard : Fintype.card κ = Module.finrank ℝ (CZ.X (r : ℤ)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin, CX, CY, CZ, finrank_chainComplex_X_ofNat,
      finrank_invariantSubmodule_boxProd]
    exact Fin.sum_univ_eq_sum_range (fun p ↦
      Module.finrank ℝ (PX.invariantSubmodule ℝ p) *
        Module.finrank ℝ (PY.invariantSubmodule ℝ (r - p))) (r + 1)
  have hdeg : ∀ p : Fin (r + 1), (p.1 : ℤ) + ((r - p.1 : ℕ) : ℤ) = (r : ℤ) := fun p ↦ by
    have hp : p.1 ≤ r := Nat.lt_succ_iff.mp p.isLt; omega
  let v : κ → CZ.X (r : ℤ) := fun x ↦
    chainCast CZ (hdeg x.1)
      (boxChainMul PX PY (x.1.1 : ℤ) ((r - x.1.1 : ℕ) : ℤ)
        (uX x.1.1 x.2.1) (uY (r - x.1.1) x.2.2))
  let lam : κ → ℝ := fun x ↦
    laplacianEigenvalues CX ιX (x.1.1 : ℤ) x.2.1 +
      laplacianEigenvalues CY ιY ((r - x.1.1 : ℕ) : ℤ) x.2.2
  have hv_on : Orthonormal ℝ
      (fun x : κ ↦ (EquippedTerm.ofChain (v x) : EquippedTerm ιZ (r : ℤ))) := by
    rw [orthonormal_iff_ite]
    rintro ⟨p₁, i₁, j₁⟩ ⟨p₂, i₂, j₂⟩
    rw [inner_ofChain]
    by_cases hp : p₁ = p₂
    · subst hp; dsimp only [v]; rw [inner_chainCast, normInnerStructure_boxChainMul_eq]
      have hi := orthonormal_iff_ite.mp (bX p₁.1).orthonormal i₁ i₂
      have hj := orthonormal_iff_ite.mp (bY (r - p₁.1)).orthonormal j₁ j₂
      rw [← ofChain_toChain (bX p₁.1 _), ← ofChain_toChain (bX p₁.1 _), inner_ofChain] at hi
      rw [← ofChain_toChain (bY _ _), ← ofChain_toChain (bY _ _), inner_ofChain] at hj
      change (ιX (p₁.1 : ℤ)).inner (uX p₁.1 i₁) (uX p₁.1 i₂) = _ at hi
      change (ιY ((r - p₁.1 : ℕ) : ℤ)).inner (uY (r - p₁.1) j₁) (uY (r - p₁.1) j₂) = _ at hj
      rw [hi, hj]
      by_cases hi' : i₁ = i₂
      · subst hi'; by_cases hj' : j₁ = j₂
        · subst hj'; simp
        · simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hj', mul_zero]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd (by cases h; rfl) hj').symm
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hi', zero_mul]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd (by cases h; rfl) hi').symm
    · dsimp only [v]
      have hp12 : (p₁.1 : ℤ) + ((r - p₁.1 : ℕ) : ℤ) = (p₂.1 : ℤ) + ((r - p₂.1 : ℕ) : ℤ) :=
        (hdeg p₁).trans (hdeg p₂).symm
      have hpne : (p₁.1 : ℤ) ≠ (p₂.1 : ℤ) := fun h ↦ hp (Fin.ext (Int.ofNat.inj h))
      rw [← chainCast_chainCast CZ hp12 (hdeg p₂), inner_chainCast,
        normInnerStructure_boxChainMul_of_ne PX PY hp12 hpne]
      symm; rw [ite_eq_right_iff]; intro heq; cases heq; exact (hp rfl).elim
  have hv_eig : ∀ x : κ, hodgeLaplacian CZ ιZ (r : ℤ) (v x) = lam x • v x := by
    rintro ⟨p, i, j⟩; dsimp only [v, lam]
    rw [hodgeLaplacian_chainCast, hodgeLaplacian_boxChainMul, huX_eig, huY_eig, map_smul,
      LinearMap.smul_apply, map_smul, map_add, map_smul, map_smul, add_smul]
  have hreal := sum_eq_finsum_laplacianEigenspace_of_orthonormal CZ ιZ hcard v lam hv_on hv_eig
    (fun μ : ℝ ↦ if μ = 0 then (1 : ℝ) else 0)
  have hrhs : (∑ᶠ μ : ℝ, (Module.finrank ℝ (laplacianEigenspace CZ ιZ (r : ℤ) μ) : ℝ) *
      (if μ = 0 then (1 : ℝ) else 0)) =
      (Module.finrank ℝ (CZ.homology (r : ℤ)) : ℝ) := by
    rw [finsum_eq_single _ 0 (fun μ hμ ↦ by simp [hμ])]
    simp only [↓reduceIte, mul_one]
    rw [laplacianEigenspace_zero CZ ιZ (r : ℤ), finrank_harmonicSubspace CZ ιZ (r : ℤ)]
  have hlhs : (∑ x : κ, if lam x = 0 then (1 : ℝ) else 0) =
      ∑ p ∈ Finset.range (r + 1),
        (Module.finrank ℝ (CX.homology (p : ℤ)) : ℝ) *
          (Module.finrank ℝ (CY.homology ((r - p : ℕ) : ℤ)) : ℝ) := by
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun p ↦
      ∑ i : Fin (Module.finrank ℝ (CX.X (p : ℤ))),
        ∑ j : Fin (Module.finrank ℝ (CY.X ((r - p : ℕ) : ℤ))),
          if laplacianEigenvalues CX ιX (p : ℤ) i +
            laplacianEigenvalues CY ιY ((r - p : ℕ) : ℤ) j = 0 then (1 : ℝ) else 0) (r + 1)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsplit : ∀ (i : Fin (Module.finrank ℝ (CX.X (p : ℤ))))
        (j : Fin (Module.finrank ℝ (CY.X ((r - p : ℕ) : ℤ)))),
        (if laplacianEigenvalues CX ιX (p : ℤ) i +
            laplacianEigenvalues CY ιY ((r - p : ℕ) : ℤ) j = 0 then (1 : ℝ) else 0) =
        (if laplacianEigenvalues CX ιX (p : ℤ) i = 0 then (1 : ℝ) else 0) *
          (if laplacianEigenvalues CY ιY ((r - p : ℕ) : ℤ) j = 0 then (1 : ℝ) else 0) :=
      fun i j ↦ by
        have h1 := laplacianEigenvalues_nonneg CX ιX (p : ℤ) i
        have h2 := laplacianEigenvalues_nonneg CY ιY ((r - p : ℕ) : ℤ) j
        have hiff : laplacianEigenvalues CX ιX (p : ℤ) i +
            laplacianEigenvalues CY ιY ((r - p : ℕ) : ℤ) j = 0 ↔
            laplacianEigenvalues CX ιX (p : ℤ) i = 0 ∧
              laplacianEigenvalues CY ιY ((r - p : ℕ) : ℤ) j = 0 :=
          ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ by linarith⟩
        simp only [hiff]; split_ifs <;> simp_all
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp only [CX, CY, ιX, ιY]
    rw [sum_laplacianEigenvalues_eq_zero_finrank_homology PX p,
      sum_laplacianEigenvalues_eq_zero_finrank_homology PY (r - p)]
  rw [hlhs, hrhs] at hreal
  dsimp only [CX, CY, CZ] at hreal
  exact Nat.cast_injective (R := ℝ)
    (by rw [Nat.cast_sum]; simp_rw [Nat.cast_mul]; exact hreal.symm)

/-- Path-homology Künneth rank formula in nonnegative degree `r : ℕ`:
`dim H_r(P_X □ P_Y; ℝ) = ∑_{p=0}^r dim H_p(P_X; ℝ) * dim H_{r-p}(P_Y; ℝ)`. -/
theorem finrank_pathHomology_boxProd {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y) (r : ℕ) :
    Module.finrank ℝ ((PX.boxProd PY).pathHomology ℝ r) =
      ∑ p ∈ Finset.range (r + 1),
        Module.finrank ℝ (PX.pathHomology ℝ p) *
          Module.finrank ℝ (PY.pathHomology ℝ (r - p)) := by
  simpa only [← finrank_chainComplex_homology_ofNat] using finrank_homology_boxProd PX PY r

/-- `ℤ`-graded homology Künneth rank convolution formula for `PX.boxProd PY`. -/
theorem finrank_homology_boxProd_int {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y) (r : ℤ) :
    Module.finrank ℝ (((PX.boxProd PY).chainComplex ℝ).homology r) =
      ∑ᶠ p : ℤ,
        Module.finrank ℝ ((PX.chainComplex ℝ).homology p) *
          Module.finrank ℝ ((PY.chainComplex ℝ).homology (r - p)) := by
  cases r with
  | negSucc k =>
    rw [finrank_homology_eq_zero_of_lt_zero (PX.boxProd PY) (Int.negSucc_lt_zero k)]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
    cases p with
    | negSucc j => rw [finrank_homology_eq_zero_of_lt_zero PX (Int.negSucc_lt_zero j), zero_mul]
    | ofNat m =>
      rw [Int.ofNat_eq_natCast,
        finrank_homology_eq_zero_of_lt_zero PY (by omega : Int.negSucc k - (m : ℤ) < 0), mul_zero]
  | ofNat n =>
    let g : ℤ → ℕ := fun p ↦
      Module.finrank ℝ ((PX.chainComplex ℝ).homology p) *
        Module.finrank ℝ ((PY.chainComplex ℝ).homology ((n : ℤ) - p))
    have hsupp : Function.support g ⊆ (Finset.range (n + 1)).image (Int.ofNat : ℕ → ℤ) := by
      intro p hp; rw [Function.mem_support] at hp
      cases p with
      | negSucc j =>
        exact False.elim (hp (by
          simp [g, finrank_homology_eq_zero_of_lt_zero PX (Int.negSucc_lt_zero j)]))
      | ofNat m =>
        rw [Finset.coe_image, Finset.coe_range, Set.mem_image]
        refine ⟨m, ?_, rfl⟩
        rw [Set.mem_Iio]; by_contra hm
        exact hp (by
          simp [g, finrank_homology_eq_zero_of_lt_zero PY (by omega : (n : ℤ) - (m : ℤ) < 0)])
    change Module.finrank ℝ (((PX.boxProd PY).chainComplex ℝ).homology (n : ℤ)) = ∑ᶠ p : ℤ, g p
    rw [finsum_eq_sum_of_support_subset g hsupp,
      Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h), finrank_homology_boxProd]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) := by omega
    simp only [g, Int.ofNat_eq_natCast]
    rw [hsub]

end HomologyKunneth

section NormalizedProductTorsion

private theorem exp_int_mul (m : ℤ) (x : ℝ) : Real.exp ((m : ℝ) * x) = (Real.exp x) ^ m := by
  cases m with
  | ofNat n => simp [Real.exp_nat_mul]
  | negSucc n =>
    rw [zpow_negSucc, Int.cast_negSucc, neg_mul, Real.exp_neg, Real.exp_nat_mul]

/-- Normalized logarithmic analytic torsion product formula for Cartesian box products:
`log T'(P_X □ P_Y) = χ(P_Y) * log T'(P_X) + χ(P_X) * log T'(P_Y)`. -/
theorem logPathNormAnalyticTorsion_boxProd {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y)
    (hX : PX.HasBoundedInvariant ℝ) (hY : PY.HasBoundedInvariant ℝ) :
    logPathNormAnalyticTorsion (PX.boxProd PY) =
      ((PY.chainComplex ℝ).eulerChar : ℝ) * logPathNormAnalyticTorsion PX +
        ((PX.chainComplex ℝ).eulerChar : ℝ) * logPathNormAnalyticTorsion PY := by
  let CZ := (PX.boxProd PY).chainComplex ℝ
  let mul : ∀ p q : ℤ, (PX.chainComplex ℝ).X p →ₗ[ℝ] (PY.chainComplex ℝ).X q →ₗ[ℝ]
      CZ.X (p + q + 0) :=
    fun p q ↦ (boxChainMul PX PY p q).compr₂ (chainCast CZ (add_zero (p + q)).symm)
  have hmul_apply : ∀ (p q : ℤ) (u : (PX.chainComplex ℝ).X p) (v : (PY.chainComplex ℝ).X q),
      mul p q u v = chainCast CZ (add_zero (p + q)).symm (boxChainMul PX PY p q u v) :=
    fun _ _ _ _ ↦ rfl
  have hmain := logAnalyticTorsion_of_bilinear_eigenpair
    (PX.chainComplex ℝ) (hasBoundedSupport_chainComplex hX) PX.normInnerStructure
    (PY.chainComplex ℝ) (hasBoundedSupport_chainComplex hY) PY.normInnerStructure
    CZ (PX.boxProd PY).normInnerStructure 0 mul
    (fun {p q} u₁ v₁ u₂ v₂ ↦ by
      rw [hmul_apply, hmul_apply, inner_chainCast, normInnerStructure_boxChainMul_eq])
    (fun {p₁ q₁ p₂ q₂} h hp u₁ u₂ v₁ v₂ ↦ by
      have h' : p₁ + q₁ = p₂ + q₂ := by omega
      rw [hmul_apply, hmul_apply, chainCast_chainCast,
        ← chainCast_chainCast CZ h' (add_zero (p₂ + q₂)).symm, inner_chainCast]
      exact normInnerStructure_boxChainMul_of_ne PX PY h' hp u₁ u₂ v₁ v₂)
    (fun p q u v ↦ by
      rw [hmul_apply, hmul_apply, hmul_apply, hodgeLaplacian_chainCast,
        hodgeLaplacian_boxChainMul, map_add])
    (fun r ↦ by
      dsimp only [CZ]
      refine (finsum_finrank_chainComplex_boxProd PX PY ℝ r).trans (finsum_congr fun p ↦ ?_)
      rw [sub_zero])
  simp only [zpow_zero, one_mul] at hmain
  rw [logPathNormAnalyticTorsion_def, logPathNormAnalyticTorsion_def,
    logPathNormAnalyticTorsion_def]
  exact hmain

/-- Multiplicative normalized analytic torsion product formula for Cartesian box products:
`T'(P_X □ P_Y) = T'(P_X)^{χ(P_Y)} * T'(P_Y)^{χ(P_X)}`. -/
theorem pathNormAnalyticTorsion_boxProd {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y)
    (hX : PX.HasBoundedInvariant ℝ) (hY : PY.HasBoundedInvariant ℝ) :
    pathNormAnalyticTorsion (PX.boxProd PY) =
      (pathNormAnalyticTorsion PX) ^ ((PY.chainComplex ℝ).eulerChar) *
        (pathNormAnalyticTorsion PY) ^ ((PX.chainComplex ℝ).eulerChar) := by
  rw [pathNormAnalyticTorsion_def, pathNormAnalyticTorsion_def, pathNormAnalyticTorsion_def,
    analyticTorsion_def, analyticTorsion_def, analyticTorsion_def,
    ← logPathNormAnalyticTorsion_def, ← logPathNormAnalyticTorsion_def,
    ← logPathNormAnalyticTorsion_def, logPathNormAnalyticTorsion_boxProd PX PY hX hY,
    Real.exp_add, exp_int_mul, exp_int_mul]

/-- Logarithmic normalized Reidemeister torsion product formula for Cartesian box products:
`log τ'(P_X □ P_Y) = χ(P_Y) * log τ'(P_X) + χ(P_X) * log τ'(P_Y)`. -/
theorem log_pathNormReidemeisterTorsion_boxProd {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y)
    (hX : PX.HasBoundedInvariant ℝ) (hY : PY.HasBoundedInvariant ℝ) :
    Real.log (pathNormReidemeisterTorsion (PX.boxProd PY)) =
      ((PY.chainComplex ℝ).eulerChar : ℝ) * Real.log (pathNormReidemeisterTorsion PX) +
        ((PX.chainComplex ℝ).eulerChar : ℝ) * Real.log (pathNormReidemeisterTorsion PY) := by
  rw [log_pathNormReidemeisterTorsion_eq_analytic (hX.boxProd hY),
    log_pathNormReidemeisterTorsion_eq_analytic hX,
    log_pathNormReidemeisterTorsion_eq_analytic hY]
  exact logPathNormAnalyticTorsion_boxProd PX PY hX hY

/-- Multiplicative normalized Reidemeister torsion product formula for Cartesian box products:
`τ'(P_X □ P_Y) = τ'(P_X)^{χ(P_Y)} * τ'(P_Y)^{χ(P_X)}`. -/
theorem pathNormReidemeisterTorsion_boxProd {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y)
    (hX : PX.HasBoundedInvariant ℝ) (hY : PY.HasBoundedInvariant ℝ) :
    pathNormReidemeisterTorsion (PX.boxProd PY) =
      (pathNormReidemeisterTorsion PX) ^ ((PY.chainComplex ℝ).eulerChar) *
        (pathNormReidemeisterTorsion PY) ^ ((PX.chainComplex ℝ).eulerChar) := by
  rw [pathNormReidemeisterTorsion_eq_analytic (hX.boxProd hY),
    pathNormReidemeisterTorsion_eq_analytic hX, pathNormReidemeisterTorsion_eq_analytic hY]
  exact pathNormAnalyticTorsion_boxProd PX PY hX hY

/-- Logarithmic normalized analytic torsion product formula for loopless digraphs. -/
theorem logPathNormAnalyticTorsion_digraph_boxProd {X : Type u} {Y : Type v}
    [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (GX : Digraph X) (GY : Digraph Y) (hGX : GX.IsLoopless) (hGY : GY.IsLoopless)
    (hX : (GX.pathComplex hGX).HasBoundedInvariant ℝ)
    (hY : (GY.pathComplex hGY).HasBoundedInvariant ℝ) :
    logPathNormAnalyticTorsion ((GX.boxProd GY).pathComplex (hGX.boxProd hGY)) =
      (((GY.pathComplex hGY).chainComplex ℝ).eulerChar : ℝ) *
          logPathNormAnalyticTorsion (GX.pathComplex hGX) +
        (((GX.pathComplex hGX).chainComplex ℝ).eulerChar : ℝ) *
          logPathNormAnalyticTorsion (GY.pathComplex hGY) := by
  rw [Digraph.pathComplex_boxProd GX GY hGX hGY]
  exact logPathNormAnalyticTorsion_boxProd (GX.pathComplex hGX) (GY.pathComplex hGY) hX hY

/-- Multiplicative normalized analytic torsion product formula for loopless digraphs. -/
theorem pathNormAnalyticTorsion_digraph_boxProd {X : Type u} {Y : Type v}
    [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (GX : Digraph X) (GY : Digraph Y) (hGX : GX.IsLoopless) (hGY : GY.IsLoopless)
    (hX : (GX.pathComplex hGX).HasBoundedInvariant ℝ)
    (hY : (GY.pathComplex hGY).HasBoundedInvariant ℝ) :
    pathNormAnalyticTorsion ((GX.boxProd GY).pathComplex (hGX.boxProd hGY)) =
      (pathNormAnalyticTorsion (GX.pathComplex hGX)) ^
          (((GY.pathComplex hGY).chainComplex ℝ).eulerChar) *
        (pathNormAnalyticTorsion (GY.pathComplex hGY)) ^
          (((GX.pathComplex hGX).chainComplex ℝ).eulerChar) := by
  rw [Digraph.pathComplex_boxProd GX GY hGX hGY]
  exact pathNormAnalyticTorsion_boxProd (GX.pathComplex hGX) (GY.pathComplex hGY) hX hY

end NormalizedProductTorsion

section BoxPowTorsion

/-- Boundedness of `∂`-invariant chains is preserved under iterated box powers `boxPow P n`. -/
theorem hasBoundedInvariant_boxPow {X : Type u} {P : PathComplex X}
    (hP : P.HasBoundedInvariant ℝ) : ∀ n : ℕ, (boxPow P n).HasBoundedInvariant ℝ
  | 0 => by rw [boxPow_zero]; exact hasBoundedInvariant_pointPathComplex ℝ
  | 1 => by rw [boxPow_one]; exact hP
  | n + 2 => by
    rw [boxPow_succ_succ]
    exact (hasBoundedInvariant_boxPow hP (n + 1)).boxProd hP

private theorem eulerChar_pointPathComplex :
    ((pointPathComplex.{u}).chainComplex ℝ).eulerChar = 1 := by
  have hsupp : GradedObject.finrankSupport ((pointPathComplex.{u}).chainComplex ℝ).X ⊆
      ({0} : Finset ℤ) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    have hne : i ≠ 0 := by simpa using hi
    cases i with
    | negSucc k =>
      have : Subsingleton (((pointPathComplex.{u}).chainComplex ℝ).X (Int.negSucc k)) :=
        (pointPathComplex.{u}).subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k)
      exact Module.finrank_zero_of_subsingleton
    | ofNat p =>
      cases p with
      | zero => exact absurd rfl hne
      | succ k =>
        have hsub : Subsingleton ((pointPathComplex.{u}).invariantSubmodule ℝ (k + 1)) := by
          refine ⟨fun a b ↦ Subtype.ext ?_⟩
          have hmem : ∀ z : (pointPathComplex.{u}).invariantSubmodule ℝ (k + 1), z.1 = 0 :=
            fun z ↦ by
              ext γ
              have hA := (pointPathComplex.{u}).invariantSubmodule_le_allowedSubmodule ℝ (k + 1) z.2
              have hnot : γ ∉ (pointPathComplex.{u}).allowed (k + 1) := by
                simp [pointPathComplex_allowed_succ]
              exact (pointPathComplex.{u}).mem_allowedSubmodule_iff.mp hA γ hnot
          rw [hmem a, hmem b]
        have : Subsingleton (((pointPathComplex.{u}).chainComplex ℝ).X ((k + 1 : ℕ) : ℤ)) :=
          ((pointPathComplex.{u}).chainComplexXEquiv ℝ (k + 1)).toEquiv.subsingleton_congr.mpr hsub
        exact Module.finrank_zero_of_subsingleton
  rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ hsupp,
    Finset.sum_singleton]
  have h0 : Module.finrank ℝ (((pointPathComplex.{u}).chainComplex ℝ).X 0) = 1 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, finrank_chainComplex_X_ofNat,
      PathComplex.invariantSubmodule_zero]
    have htop : (pointPathComplex.{u}).allowedSubmodule ℝ 0 = ⊤ := by
      rw [eq_top_iff]; intro v _
      rw [PathComplex.mem_allowedSubmodule_iff]; intro γ hγ
      exact absurd (by simp [pointPathComplex_allowed_zero]) hγ
    rw [htop, finrank_top]
    let e0 : RegularPath PUnit.{u + 1} 0 ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ RegularPath.singleton PUnit.unit,
        fun γ ↦ RegularPath.ext fun i ↦ by rfl, fun _ ↦ rfl⟩
    let e : RegularPathSpace ℝ PUnit.{u + 1} 0 ≃ₗ[ℝ] ℝ :=
      (Finsupp.domLCongr e0).trans
        ((Finsupp.linearEquivFunOnFinite ℝ ℝ Unit).trans (LinearEquiv.funUnique Unit ℝ ℝ))
    rw [e.finrank_eq, Module.finrank_self]
  change (((0 : ℤ).negOnePow : ℤˣ) : ℤ) *
    (Module.finrank ℝ (((pointPathComplex.{u}).chainComplex ℝ).X 0) : ℤ) = 1
  rw [h0]; norm_num

/-- Euler characteristic of iterated box powers: `χ(P^{□ n}) = χ(P)^n` for all `n : ℕ`. -/
theorem eulerChar_boxPow {X : Type u} [Finite X] (P : PathComplex X)
    (hP : P.HasBoundedInvariant ℝ) :
    ∀ n : ℕ, ((boxPow P n).chainComplex ℝ).eulerChar = (P.chainComplex ℝ).eulerChar ^ n
  | 0 => by rw [boxPow_zero, pow_zero]; exact eulerChar_pointPathComplex.{u}
  | 1 => by rw [boxPow_one, pow_one]; rfl
  | n + 2 => by
    rw [boxPow_succ_succ]
    refine (PathComplex.eulerChar_boxProd (boxPow P (n + 1)) P ℝ
      (hasBoundedInvariant_boxPow hP (n + 1)) hP).trans ?_
    rw [eulerChar_boxPow P hP (n + 1), ← pow_succ]

/-- Logarithmic normalized analytic torsion of iterated box powers:
`log T'(P^{□ n}) = n * χ(P)^{n-1} * log T'(P)` for all `1 ≤ n`. -/
theorem logPathNormAnalyticTorsion_boxPow {X : Type u} [Finite X] (P : PathComplex X)
    (hP : P.HasBoundedInvariant ℝ) :
    ∀ {n : ℕ}, 1 ≤ n →
      logPathNormAnalyticTorsion (boxPow P n) =
        (n : ℝ) * ((P.chainComplex ℝ).eulerChar : ℝ) ^ (n - 1) *
          logPathNormAnalyticTorsion P
  | 0, hn => absurd hn (by decide)
  | 1, _ => by
    rw [boxPow_one]
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
    rfl
  | n + 2, _ => by
    rw [boxPow_succ_succ]
    refine (logPathNormAnalyticTorsion_boxProd (boxPow P (n + 1)) P
      (hasBoundedInvariant_boxPow hP (n + 1)) hP).trans ?_
    rw [logPathNormAnalyticTorsion_boxPow P hP (by omega : 1 ≤ n + 1),
      eulerChar_boxPow P hP (n + 1), show n + 2 - 1 = n + 1 by omega]
    simp only [Nat.add_sub_cancel, Int.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [pow_succ]
    ring

/-- Multiplicative normalized analytic torsion of iterated box powers:
`T'(P^{□ n}) = T'(P)^{n * χ(P)^{n-1}}` for all `1 ≤ n`. -/
theorem pathNormAnalyticTorsion_boxPow {X : Type u} [Finite X] (P : PathComplex X)
    (hP : P.HasBoundedInvariant ℝ) {n : ℕ} (hn : 1 ≤ n) :
    pathNormAnalyticTorsion (boxPow P n) =
      (pathNormAnalyticTorsion P) ^ ((n : ℤ) * (P.chainComplex ℝ).eulerChar ^ (n - 1)) := by
  rw [pathNormAnalyticTorsion_def, pathNormAnalyticTorsion_def, analyticTorsion_def,
    analyticTorsion_def, ← logPathNormAnalyticTorsion_def, ← logPathNormAnalyticTorsion_def,
    logPathNormAnalyticTorsion_boxPow P hP hn, ← exp_int_mul]
  congr 1
  push_cast
  ring

/-- Logarithmic normalized analytic torsion of iterated digraph box powers `G^{□ n}`. -/
theorem logPathNormAnalyticTorsion_digraphBoxPow {X : Type u} [Finite X] [Nonempty X]
    (G : Digraph X) (hG : G.IsLoopless) (hBG : (G.pathComplex hG).HasBoundedInvariant ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    logPathNormAnalyticTorsion ((digraphBoxPow G n).pathComplex (digraphBoxPow_isLoopless hG n)) =
      (n : ℝ) * (((G.pathComplex hG).chainComplex ℝ).eulerChar : ℝ) ^ (n - 1) *
        logPathNormAnalyticTorsion (G.pathComplex hG) := by
  rw [digraphBoxPow_pathComplex hG hn]
  exact logPathNormAnalyticTorsion_boxPow (G.pathComplex hG) hBG hn

/-- Multiplicative normalized analytic torsion of iterated digraph box powers `G^{□ n}`. -/
theorem pathNormAnalyticTorsion_digraphBoxPow {X : Type u} [Finite X] [Nonempty X]
    (G : Digraph X) (hG : G.IsLoopless) (hBG : (G.pathComplex hG).HasBoundedInvariant ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    pathNormAnalyticTorsion ((digraphBoxPow G n).pathComplex (digraphBoxPow_isLoopless hG n)) =
      (pathNormAnalyticTorsion (G.pathComplex hG)) ^
        ((n : ℤ) * ((G.pathComplex hG).chainComplex ℝ).eulerChar ^ (n - 1)) := by
  rw [digraphBoxPow_pathComplex hG hn]
  exact pathNormAnalyticTorsion_boxPow (G.pathComplex hG) hBG hn

end BoxPowTorsion

section StandardProductTorsion

private theorem log_factorial_sub_eq_log_choose (p q : ℕ) :
    Real.log (Nat.factorial (p + q) : ℝ) - Real.log (Nat.factorial p : ℝ) -
      Real.log (Nat.factorial q : ℝ) = Real.log (Nat.choose (p + q) p : ℝ) := by
  have hnat : (p + q).choose p * p.factorial * q.factorial = (p + q).factorial := by
    rw [Nat.choose_symm_add]; exact Nat.add_choose_mul_factorial_mul_factorial p q
  have hreal : ((p + q).factorial : ℝ) =
      ((p + q).choose p : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ) := by
    exact_mod_cast hnat.symm
  have hc : ((p + q).choose p : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right p q)).ne'
  have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hq : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [hreal, Real.log_mul (mul_ne_zero hc hp) hq, Real.log_mul hc hp]
  ring

private theorem sum_convolution_log_factorial {NX NY : ℕ} (a b c : ℕ → ℝ)
    (ha : ∀ p > NX, a p = 0) (hb : ∀ q > NY, b q = 0)
    (hc : ∀ r : ℕ, c r = ∑ p ∈ Finset.range (r + 1), a p * b (r - p)) :
    (∑ r ∈ Finset.range (NX + NY + 1), (-1 : ℝ) ^ r * c r * Real.log (Nat.factorial r)) -
      (∑ q ∈ Finset.range (NY + 1), (-1 : ℝ) ^ q * b q) *
        (∑ p ∈ Finset.range (NX + 1), (-1 : ℝ) ^ p * a p * Real.log (Nat.factorial p)) -
      (∑ p ∈ Finset.range (NX + 1), (-1 : ℝ) ^ p * a p) *
        (∑ q ∈ Finset.range (NY + 1), (-1 : ℝ) ^ q * b q * Real.log (Nat.factorial q)) =
    ∑ p ∈ Finset.Icc 1 NX, ∑ q ∈ Finset.Icc 1 NY,
      (-1 : ℝ) ^ (p + q) * Real.log (Nat.choose (p + q) p : ℝ) * (a p * b q) := by
  have h1 : (∑ r ∈ Finset.range (NX + NY + 1), (-1 : ℝ) ^ r * c r * Real.log (Nat.factorial r)) =
      ∑ p ∈ Finset.range (NX + 1), ∑ q ∈ Finset.range (NY + 1),
        (-1 : ℝ) ^ (p + q) * (a p * b q) * Real.log (Nat.factorial (p + q)) := by
    have hstep1 :
        (∑ r ∈ Finset.range (NX + NY + 1), (-1 : ℝ) ^ r * c r * Real.log (Nat.factorial r)) =
        ∑ p ∈ Finset.range (NX + NY + 1), ∑ q ∈ Finset.range (NX + NY + 1 - p),
          (-1 : ℝ) ^ (p + q) * (a p * b q) * Real.log (Nat.factorial (p + q)) := by
      simp_rw [hc, Finset.mul_sum, Finset.sum_mul]
      have hterm : ∀ r ∈ Finset.range (NX + NY + 1), ∀ p ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ r * (a p * b (r - p)) * Real.log (Nat.factorial r) =
            (-1 : ℝ) ^ (p + (r - p)) * (a p * b (r - p)) *
              Real.log (Nat.factorial (p + (r - p))) := by
        intro r _ p hp
        rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]
      rw [Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun p hp ↦ hterm r hr p hp,
        Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
      · rintro ⟨r, p⟩ hrp; simp only [Finset.mem_sigma, Finset.mem_range] at hrp ⊢; omega
      · rintro ⟨r₁, p₁⟩ h₁ ⟨r₂, p₂⟩ h₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
        obtain ⟨hp, hsub⟩ := Sigma.ext_iff.mp heq
        dsimp only at hp; subst hp
        have hsub' : r₁ - p₁ = r₂ - p₁ := eq_of_heq hsub
        have hr : r₁ = r₂ := by omega
        subst hr; rfl
      · rintro ⟨p, q⟩ hpq
        simp only [Finset.mem_sigma, Finset.mem_range] at hpq
        refine ⟨⟨p + q, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
          Finset.mem_range.mpr ?_⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
        all_goals dsimp only; omega
    rw [hstep1]
    calc (∑ p ∈ Finset.range (NX + NY + 1), ∑ q ∈ Finset.range (NX + NY + 1 - p),
            (-1 : ℝ) ^ (p + q) * (a p * b q) * Real.log (Nat.factorial (p + q)))
        = ∑ p ∈ Finset.range (NX + 1), ∑ q ∈ Finset.range (NX + NY + 1 - p),
            (-1 : ℝ) ^ (p + q) * (a p * b q) * Real.log (Nat.factorial (p + q)) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega : NX + 1 ≤ NX + NY + 1)) ?_
          intro p _ hp_not
          rw [ha p (by rw [Finset.mem_range] at hp_not; omega)]
          simp
      _ = ∑ p ∈ Finset.range (NX + 1), ∑ q ∈ Finset.range (NY + 1),
            (-1 : ℝ) ^ (p + q) * (a p * b q) * Real.log (Nat.factorial (p + q)) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_le : p ≤ NX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega : NY + 1 ≤ NX + NY + 1 - p)) ?_
          intro q _ hq_not
          rw [hb q (by rw [Finset.mem_range] at hq_not; omega)]
          simp
  have h2 : (∑ q ∈ Finset.range (NY + 1), (-1 : ℝ) ^ q * b q) *
      (∑ p ∈ Finset.range (NX + 1), (-1 : ℝ) ^ p * a p * Real.log (Nat.factorial p)) =
      ∑ p ∈ Finset.range (NX + 1), ∑ q ∈ Finset.range (NY + 1),
        (-1 : ℝ) ^ (p + q) * (a p * b q) * Real.log (Nat.factorial p) := by
    rw [mul_comm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pow_add]; ring
  have h3 : (∑ p ∈ Finset.range (NX + 1), (-1 : ℝ) ^ p * a p) *
      (∑ q ∈ Finset.range (NY + 1), (-1 : ℝ) ^ q * b q * Real.log (Nat.factorial q)) =
      ∑ p ∈ Finset.range (NX + 1), ∑ q ∈ Finset.range (NY + 1),
        (-1 : ℝ) ^ (p + q) * (a p * b q) * Real.log (Nat.factorial q) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pow_add]; ring
  rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hcombine :
      (∑ p ∈ Finset.range (NX + 1),
        ((∑ q ∈ Finset.range (NY + 1),
            (-1 : ℝ) ^ (p + q) * (a p * b q) * Real.log (Nat.factorial (p + q))) -
          (∑ q ∈ Finset.range (NY + 1),
            (-1 : ℝ) ^ (p + q) * (a p * b q) * Real.log (Nat.factorial p)) -
          (∑ q ∈ Finset.range (NY + 1),
            (-1 : ℝ) ^ (p + q) * (a p * b q) * Real.log (Nat.factorial q)))) =
      ∑ p ∈ Finset.range (NX + 1), ∑ q ∈ Finset.range (NY + 1),
        (-1 : ℝ) ^ (p + q) * Real.log (Nat.choose (p + q) p : ℝ) * (a p * b q) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← log_factorial_sub_eq_log_choose]; ring
  rw [hcombine]
  have hIcc : ∀ N : ℕ, Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun N k hk ↦ by
    rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
  symm
  refine (Finset.sum_subset (hIcc NX) fun p hp hpn ↦ ?_).trans ?_
  · have hp0 : p = 0 := by
      rw [Finset.mem_range] at hp; rw [Finset.mem_Icc] at hpn; omega
    subst hp0
    exact Finset.sum_eq_zero fun q _ ↦ by simp
  · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_subset (hIcc NY) fun q hq hqn ↦ ?_
    have hq0 : q = 0 := by
      rw [Finset.mem_range] at hq; rw [Finset.mem_Icc] at hqn; omega
    subst hq0
    simp

private theorem finrankSupport_chainComplex_subset {V : Type*} (P : PathComplex V)
    (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    GradedObject.finrankSupport (P.chainComplex ℝ).X ⊆
      ((Finset.range (N + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ : Finset ℤ) := by
  intro i hi
  rw [Finset.mem_coe, Finset.mem_map]
  cases i with
  | negSucc k =>
    have : Subsingleton ((P.chainComplex ℝ).X (Int.negSucc k)) :=
      P.subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k)
    exact absurd Module.finrank_zero_of_subsingleton hi
  | ofNat p =>
    refine ⟨p, Finset.mem_range.mpr ?_, rfl⟩
    by_contra hgt
    have : Subsingleton (P.invariantSubmodule ℝ p) := hN p (by omega)
    have : Subsingleton ((P.chainComplex ℝ).X (Int.ofNat p)) :=
      (P.chainComplexXEquiv ℝ p).toEquiv.subsingleton_congr.mpr this
    exact hi Module.finrank_zero_of_subsingleton

private theorem finrank_homology_eq_zero_of_subsingleton_inv {V : Type*} [Finite V]
    (P : PathComplex V) (p : ℕ) (hsub : Subsingleton (P.invariantSubmodule ℝ p)) :
    Module.finrank ℝ ((P.chainComplex ℝ).homology (p : ℤ)) = 0 := by
  have h0 : Module.finrank ℝ ((P.chainComplex ℝ).X (p : ℤ)) = 0 := by
    rw [finrank_chainComplex_X_ofNat]; exact Module.finrank_zero_of_subsingleton
  exact Nat.eq_zero_of_le_zero (h0 ▸ (P.chainComplex ℝ).finrank_homology_le_finrank_X (p : ℤ))

private theorem eulerChar_eq_sum_range_invariant {V : Type*} (P : PathComplex V)
    (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    ((P.chainComplex ℝ).eulerChar : ℝ) =
      ∑ p ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ p * (Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) := by
  let S : Finset ℤ := (Finset.range (N + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  rw [(P.chainComplex ℝ).eulerChar_eq_sum_finSet_of_finrankSupport_subset S
    (finrankSupport_chainComplex_subset P N hN)]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ComplexShape.eulerCharSignsDownInt_χ, negOnePow_coe_real, S, Finset.sum_map,
    Function.Embedding.coeFn_mk, zpow_natCast, finrank_chainComplex_X_ofNat]

private theorem eulerChar_eq_sum_range_homology {V : Type*} [Finite V] (P : PathComplex V)
    (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    ((P.chainComplex ℝ).eulerChar : ℝ) =
      ∑ p ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ p * (Module.finrank ℝ ((P.chainComplex ℝ).homology (p : ℤ)) : ℝ) := by
  have hP : P.HasBoundedInvariant ℝ := (P.hasBoundedInvariant_iff ℝ).mpr ⟨N, hN⟩
  let S : Finset ℤ := (Finset.range (N + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hS := finrankSupport_chainComplex_subset P N hN
  have hSH : GradedObject.finrankSupport (fun i ↦ (P.chainComplex ℝ).homology i) ⊆ S :=
    fun i hi ↦ by
      by_contra hni
      exact hi (Nat.eq_zero_of_le_zero ((GradedObject.finrankSupport_subset_iff
        (P.chainComplex ℝ).X S).mp hS i hni ▸
        (P.chainComplex ℝ).finrank_homology_le_finrank_X i))
  rw [eulerChar_eq_homologyEulerChar (P.chainComplex ℝ) (hasBoundedSupport_chainComplex hP),
    (P.chainComplex ℝ).homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset S hSH]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ComplexShape.eulerCharSignsDownInt_χ, negOnePow_coe_real, S, Finset.sum_map,
    Function.Embedding.coeFn_mk, zpow_natCast]

private theorem sum_negOnePow_succ_diff_log_factorial {W : Type*} (P : PathComplex W) (N : ℕ) :
    (∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ (p + 1) *
      ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
        (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ)) * Real.log (Nat.factorial p)) =
    (∑ p ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ p * (Module.finrank ℝ ((P.chainComplex ℝ).homology (p : ℤ)) : ℝ) *
        Real.log (Nat.factorial p)) -
    (∑ p ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ p * (Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) *
        Real.log (Nat.factorial p)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [finrank_chainComplex_homology_ofNat, pow_succ]; ring

/-- Standard logarithmic analytic torsion product formula with binomial correction terms:
`log T(P_X □ P_Y) = χ(P_Y) log T(P_X) + χ(P_X) log T(P_Y) + (1/2) ∑_{p,q≥1} (-1)^{p+q}`
`log C(p+q, p) (dim Ω_p(P_X) dim Ω_q(P_Y) - dim H_p(P_X) dim H_q(P_Y))`. -/
theorem logPathStdAnalyticTorsion_boxProd {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y) (NX NY : ℕ)
    (hNX : ∀ p > NX, Subsingleton (PX.invariantSubmodule ℝ p))
    (hNY : ∀ q > NY, Subsingleton (PY.invariantSubmodule ℝ q)) :
    logPathStdAnalyticTorsion (PX.boxProd PY) =
      ((PY.chainComplex ℝ).eulerChar : ℝ) * logPathStdAnalyticTorsion PX +
        ((PX.chainComplex ℝ).eulerChar : ℝ) * logPathStdAnalyticTorsion PY +
        (1 / 2 : ℝ) * ∑ p ∈ Finset.Icc 1 NX, ∑ q ∈ Finset.Icc 1 NY,
          (-1 : ℝ) ^ (p + q) * Real.log (Nat.choose (p + q) p : ℝ) *
            ((Module.finrank ℝ (PX.invariantSubmodule ℝ p) : ℝ) *
                (Module.finrank ℝ (PY.invariantSubmodule ℝ q) : ℝ) -
              (Module.finrank ℝ ((PX.chainComplex ℝ).homology (p : ℤ)) : ℝ) *
                (Module.finrank ℝ ((PY.chainComplex ℝ).homology (q : ℤ)) : ℝ)) := by
  have hX : PX.HasBoundedInvariant ℝ := (PX.hasBoundedInvariant_iff ℝ).mpr ⟨NX, hNX⟩
  have hY : PY.HasBoundedInvariant ℝ := (PY.hasBoundedInvariant_iff ℝ).mpr ⟨NY, hNY⟩
  have hNXY : ∀ r > NX + NY, Subsingleton ((PX.boxProd PY).invariantSubmodule ℝ r) :=
    fun r hr ↦ by
      rw [← Module.finrank_zero_iff (R := ℝ), finrank_invariantSubmodule_boxProd]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_le : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      by_cases hpg : NX < p
      · have := hNX p hpg; simp [Module.finrank_zero_of_subsingleton]
      · have := hNY (r - p) (by omega); simp [Module.finrank_zero_of_subsingleton]
  have hnorm := logPathNormAnalyticTorsion_boxProd PX PY hX hY
  have hrelZ := logPathNormAnalyticTorsion_eq_std_add_sum (PX.boxProd PY) (NX + NY) hNXY
  have hrelX := logPathNormAnalyticTorsion_eq_std_add_sum PX NX hNX
  have hrelY := logPathNormAnalyticTorsion_eq_std_add_sum PY NY hNY
  rw [sum_negOnePow_succ_diff_log_factorial (PX.boxProd PY) (NX + NY)] at hrelZ
  rw [sum_negOnePow_succ_diff_log_factorial PX NX] at hrelX
  rw [sum_negOnePow_succ_diff_log_factorial PY NY] at hrelY
  have hΩ := sum_convolution_log_factorial (NX := NX) (NY := NY)
    (fun p ↦ (Module.finrank ℝ (PX.invariantSubmodule ℝ p) : ℝ))
    (fun q ↦ (Module.finrank ℝ (PY.invariantSubmodule ℝ q) : ℝ))
    (fun r ↦ (Module.finrank ℝ ((PX.boxProd PY).invariantSubmodule ℝ r) : ℝ))
    (fun p hp ↦ by have := hNX p hp; simp [Module.finrank_zero_of_subsingleton])
    (fun q hq ↦ by have := hNY q hq; simp [Module.finrank_zero_of_subsingleton])
    (fun r ↦ by rw [finrank_invariantSubmodule_boxProd]; simp)
  have hH := sum_convolution_log_factorial (NX := NX) (NY := NY)
    (fun p ↦ (Module.finrank ℝ ((PX.chainComplex ℝ).homology (p : ℤ)) : ℝ))
    (fun q ↦ (Module.finrank ℝ ((PY.chainComplex ℝ).homology (q : ℤ)) : ℝ))
    (fun r ↦ (Module.finrank ℝ (((PX.boxProd PY).chainComplex ℝ).homology (r : ℤ)) : ℝ))
    (fun p hp ↦ by simp [finrank_homology_eq_zero_of_subsingleton_inv PX p (hNX p hp)])
    (fun q hq ↦ by simp [finrank_homology_eq_zero_of_subsingleton_inv PY q (hNY q hq)])
    (fun r ↦ by rw [finrank_homology_boxProd]; simp)
  rw [← eulerChar_eq_sum_range_invariant PX NX hNX,
    ← eulerChar_eq_sum_range_invariant PY NY hNY] at hΩ
  rw [← eulerChar_eq_sum_range_homology PX NX hNX,
    ← eulerChar_eq_sum_range_homology PY NY hNY] at hH
  have hdiff : (∑ p ∈ Finset.Icc 1 NX, ∑ q ∈ Finset.Icc 1 NY,
        (-1 : ℝ) ^ (p + q) * Real.log (Nat.choose (p + q) p : ℝ) *
          ((Module.finrank ℝ (PX.invariantSubmodule ℝ p) : ℝ) *
              (Module.finrank ℝ (PY.invariantSubmodule ℝ q) : ℝ) -
            (Module.finrank ℝ ((PX.chainComplex ℝ).homology (p : ℤ)) : ℝ) *
              (Module.finrank ℝ ((PY.chainComplex ℝ).homology (q : ℤ)) : ℝ))) =
      (∑ p ∈ Finset.Icc 1 NX, ∑ q ∈ Finset.Icc 1 NY,
        (-1 : ℝ) ^ (p + q) * Real.log (Nat.choose (p + q) p : ℝ) *
          ((Module.finrank ℝ (PX.invariantSubmodule ℝ p) : ℝ) *
            (Module.finrank ℝ (PY.invariantSubmodule ℝ q) : ℝ))) -
      (∑ p ∈ Finset.Icc 1 NX, ∑ q ∈ Finset.Icc 1 NY,
        (-1 : ℝ) ^ (p + q) * Real.log (Nat.choose (p + q) p : ℝ) *
          ((Module.finrank ℝ ((PX.chainComplex ℝ).homology (p : ℤ)) : ℝ) *
            (Module.finrank ℝ ((PY.chainComplex ℝ).homology (q : ℤ)) : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hrelZ, hrelX, hrelY] at hnorm
  rw [hdiff, ← hΩ, ← hH]
  linarith

/-- Bound-free `finsum` form of the standard logarithmic analytic torsion product formula. -/
theorem logPathStdAnalyticTorsion_boxProd_finsum {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y)
    (hX : PX.HasBoundedInvariant ℝ) (hY : PY.HasBoundedInvariant ℝ) :
    logPathStdAnalyticTorsion (PX.boxProd PY) =
      ((PY.chainComplex ℝ).eulerChar : ℝ) * logPathStdAnalyticTorsion PX +
        ((PX.chainComplex ℝ).eulerChar : ℝ) * logPathStdAnalyticTorsion PY +
        (1 / 2 : ℝ) * ∑ᶠ p : ℕ, ∑ᶠ q : ℕ,
          (-1 : ℝ) ^ (p + q) * Real.log (Nat.choose (p + q) p : ℝ) *
            ((Module.finrank ℝ (PX.invariantSubmodule ℝ p) : ℝ) *
                (Module.finrank ℝ (PY.invariantSubmodule ℝ q) : ℝ) -
              (Module.finrank ℝ ((PX.chainComplex ℝ).homology (p : ℤ)) : ℝ) *
                (Module.finrank ℝ ((PY.chainComplex ℝ).homology (q : ℤ)) : ℝ)) := by
  obtain ⟨NX, hNX⟩ := (PX.hasBoundedInvariant_iff ℝ).mp hX
  obtain ⟨NY, hNY⟩ := (PY.hasBoundedInvariant_iff ℝ).mp hY
  rw [logPathStdAnalyticTorsion_boxProd PX PY NX NY hNX hNY]
  congr 2
  let f : ℕ → ℕ → ℝ := fun p q ↦
    (-1 : ℝ) ^ (p + q) * Real.log (Nat.choose (p + q) p : ℝ) *
      ((Module.finrank ℝ (PX.invariantSubmodule ℝ p) : ℝ) *
          (Module.finrank ℝ (PY.invariantSubmodule ℝ q) : ℝ) -
        (Module.finrank ℝ ((PX.chainComplex ℝ).homology (p : ℤ)) : ℝ) *
          (Module.finrank ℝ ((PY.chainComplex ℝ).homology (q : ℤ)) : ℝ))
  change (∑ p ∈ Finset.Icc 1 NX, ∑ q ∈ Finset.Icc 1 NY, f p q) = ∑ᶠ p : ℕ, ∑ᶠ q : ℕ, f p q
  have hf_p : ∀ p : ℕ, p ∉ Finset.Icc 1 NX → ∀ q : ℕ, f p q = 0 := fun p hp q ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hp
    rcases hp with hp0 | hpN
    · have hpz : p = 0 := by omega
      subst hpz; simp [f]
    · have := hNX p hpN
      simp [f, Module.finrank_zero_of_subsingleton,
        finrank_homology_eq_zero_of_subsingleton_inv PX p (hNX p hpN)]
  have hf_q : ∀ p q : ℕ, q ∉ Finset.Icc 1 NY → f p q = 0 := fun p q hq ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hq
    rcases hq with hq0 | hqN
    · have hqz : q = 0 := by omega
      subst hqz; simp [f]
    · have := hNY q hqN
      simp [f, Module.finrank_zero_of_subsingleton,
        finrank_homology_eq_zero_of_subsingleton_inv PY q (hNY q hqN)]
  symm
  rw [finsum_eq_sum_of_support_subset _ fun p hp ↦ by
    rw [Function.mem_support] at hp; by_contra hpn
    exact hp (finsum_eq_zero_of_forall_eq_zero (hf_p p hpn))]
  refine Finset.sum_congr rfl fun p _ ↦ finsum_eq_sum_of_support_subset _ fun q hq ↦ by
    rw [Function.mem_support] at hq; by_contra hqn
    exact hq (hf_q p q hqn)

/-- Standard logarithmic analytic torsion product formula for loopless digraphs. -/
theorem logPathStdAnalyticTorsion_digraph_boxProd {X : Type u} {Y : Type v}
    [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (GX : Digraph X) (GY : Digraph Y) (hGX : GX.IsLoopless) (hGY : GY.IsLoopless)
    (hX : (GX.pathComplex hGX).HasBoundedInvariant ℝ)
    (hY : (GY.pathComplex hGY).HasBoundedInvariant ℝ) :
    logPathStdAnalyticTorsion ((GX.boxProd GY).pathComplex (hGX.boxProd hGY)) =
      (((GY.pathComplex hGY).chainComplex ℝ).eulerChar : ℝ) *
          logPathStdAnalyticTorsion (GX.pathComplex hGX) +
        (((GX.pathComplex hGX).chainComplex ℝ).eulerChar : ℝ) *
          logPathStdAnalyticTorsion (GY.pathComplex hGY) +
        (1 / 2 : ℝ) * ∑ᶠ p : ℕ, ∑ᶠ q : ℕ,
          (-1 : ℝ) ^ (p + q) * Real.log (Nat.choose (p + q) p : ℝ) *
            ((Module.finrank ℝ ((GX.pathComplex hGX).invariantSubmodule ℝ p) : ℝ) *
                (Module.finrank ℝ ((GY.pathComplex hGY).invariantSubmodule ℝ q) : ℝ) -
              (Module.finrank ℝ (((GX.pathComplex hGX).chainComplex ℝ).homology (p : ℤ)) : ℝ) *
                (Module.finrank ℝ (((GY.pathComplex hGY).chainComplex ℝ).homology (q : ℤ)) : ℝ)) :=
  by
    rw [Digraph.pathComplex_boxProd GX GY hGX hGY]
    exact logPathStdAnalyticTorsion_boxProd_finsum (GX.pathComplex hGX) (GY.pathComplex hGY) hX hY

end StandardProductTorsion

end Papers.arxiv_2012_07302

end
end
