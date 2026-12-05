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
public import PaperLib.Combinatorics.Digraph.PathJoinKunneth

/-!
# Join Formulas for Adjoint Boundaries, Hodge Laplacians, and Analytic Torsion

This module formalizes the join formulas for the adjoint boundary operator `∂*`, the Hodge
Laplacian `Δ`, reduced analytic torsion `\widetilde{T}`, and standard analytic torsion `T` on
GLMY path complexes and digraphs, together with iterated join-power formulas, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2012_07302.boundaryMap_augChainJoin`,
  `Papers.arxiv_2012_07302.coboundaryMap_augChainJoin`,
  `Papers.arxiv_2012_07302.hodgeLaplacian_augChainJoin`
* `Papers.arxiv_2012_07302.spectralZeta_augmentedChainComplex_eq_of_one_le`,
  `Papers.arxiv_2012_07302.hodgeLaplacian_augmentedChainComplex_negOne`,
  `Papers.arxiv_2012_07302.spectralZeta_augmentedChainComplex_negOne`,
  `Papers.arxiv_2012_07302.deriv_spectralZeta_augmentedChainComplex_negOne_zero`,
  `Papers.arxiv_2012_07302.logPathReducedAnalyticTorsion_eq_std_sub`,
  `Papers.arxiv_2012_07302.pathStdAnalyticTorsion_eq_sqrt_card_mul_reduced`,
  `Papers.arxiv_2012_07302.logPathReducedAnalyticTorsion_digraph_eq_std_sub`,
  `Papers.arxiv_2012_07302.pathStdAnalyticTorsion_digraph_eq_sqrt_card_mul_reduced`
* `Papers.arxiv_2012_07302.logPathReducedAnalyticTorsion_join`,
  `Papers.arxiv_2012_07302.logPathReducedAnalyticTorsion_digraph_join`
* `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_join`,
  `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_digraph_join`
* `Papers.arxiv_2012_07302.hasBoundedInvariant_joinPow`,
  `Papers.arxiv_2012_07302.reducedEulerChar_joinPow`,
  `Papers.arxiv_2012_07302.logPathReducedAnalyticTorsion_joinPow`,
  `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_joinPow`,
  `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_joinPow_of_eulerChar_eq_zero`,
  `Papers.arxiv_2012_07302.pathStdAnalyticTorsion_joinPow_of_eulerChar_eq_one`,
  `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_joinPow_of_eulerChar_eq_two`,
  `Papers.arxiv_2012_07302.logPathReducedAnalyticTorsion_digraphJoinPow`,
  `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_digraphJoinPow`,
  `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_zero`,
  `Papers.arxiv_2012_07302.pathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_one`,
  `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_two`

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 5.3: Lemma 5.4,
  Lemma 5.5.
* `arXiv:2012.07302v1` (`Torsione.tex`), Section 5.4: Lemma 5.6, Theorem 5.7, Corollary 5.8,
  Corollary 5.9, and the
  specializations `\label{TX0}`, `\label{TX2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_07302

open CategoryTheory Module PathHomology
open scoped InnerProductSpace

universe u v w

noncomputable section

section CastAndInnerHelpers

private theorem negOnePow_coe_real' (k : ℤ) : ((k.negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ k := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    rw [Int.negOnePow_even _ hev, Units.val_one, Int.cast_one, ← two_mul, zpow_mul]
    norm_num
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [Int.negOnePow_odd _ hodd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
    norm_num

private theorem negOnePow_smul_eq {M : Type*} [AddCommGroup M] [Module ℝ M] (k : ℤ) (x : M) :
    k.negOnePow • x = (-1 : ℝ) ^ k • x := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, negOnePow_coe_real']

private theorem negOne_zpow_mul_self (k : ℤ) :
    (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

private theorem negOne_zpow_succ_add (k : ℤ) :
    (-1 : ℝ) ^ (k + 1) + (-1 : ℝ) ^ k = 0 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

private theorem inner_add_right_core {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (ι : InnerStructure C) (i : ℤ) (x y z : C.X i) :
    (ι i).inner x (y + z) = (ι i).inner x y + (ι i).inner x z := by
  rw [inner_comm_core ι i x (y + z), (ι i).add_left,
    inner_comm_core ι i y x, inner_comm_core ι i z x]

private theorem inner_sum_right_core {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (ι : InnerStructure C) (i : ℤ) {α : Type*} (s : Finset α) (x : C.X i) (f : α → C.X i) :
    (ι i).inner x (∑ a ∈ s, f a) = ∑ a ∈ s, (ι i).inner x (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner_zero_right_core]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, inner_add_right_core, ih]

private theorem eq_of_inner_eq_core {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (ι : InnerStructure C) (i : ℤ) {x y : C.X i}
    (h : ∀ w : C.X i, (ι i).inner x w = (ι i).inner y w) : x = y := by
  rw [← sub_eq_zero]
  apply (inner_self_eq_zero_core ι i (x - y)).mp
  rw [← inner_ofChain ι i, ofChain_sub, inner_sub_left, ← ofChain_sub, inner_ofChain,
    inner_ofChain, h (x - y), sub_self]

private theorem chainCast_self (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {m : ℤ} (h : m = m)
    (x : C.X m) : chainCast C h x = x :=
  chainCast_rfl C m x

private def chainCastEquiv (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {m r : ℤ} (h : m = r) :
    C.X m ≃ₗ[ℝ] C.X r where
  toLinearMap := chainCast C h
  invFun := chainCast C h.symm
  left_inv x := by subst h; simp
  right_inv x := by subst h; simp

private theorem augChainComplex_d_apply {V : Type u} (P : PathComplex V) (i : ℤ)
    (u : (P.augmentedChainComplex ℝ).X i) :
    P.augChainComplexXEquiv ℝ (i - 1) (((P.augmentedChainComplex ℝ).d i (i - 1)).hom u) =
      P.augInvariantBoundary ℝ i (P.augChainComplexXEquiv ℝ i u) := by
  rw [P.augmentedChainComplex_d ℝ i]
  rfl

private theorem augChainComplexXEquiv_augChainJoin {X : Type u} {Y : Type v}
    (PX : PathComplex X) (PY : PathComplex Y) (i j : ℤ)
    (u : (PX.augmentedChainComplex ℝ).X i) (v : (PY.augmentedChainComplex ℝ).X j) :
    (PX.join PY).augChainComplexXEquiv ℝ (i + j + 1) (augChainJoin PX PY ℝ i j u v) =
      augInvariantJoin PX PY ℝ i j (PX.augChainComplexXEquiv ℝ i u)
        (PY.augChainComplexXEquiv ℝ j v) := by
  have hu : u = (PX.augChainComplexXEquiv ℝ i).symm (PX.augChainComplexXEquiv ℝ i u) :=
    ((PX.augChainComplexXEquiv ℝ i).symm_apply_apply u).symm
  have hv : v = (PY.augChainComplexXEquiv ℝ j).symm (PY.augChainComplexXEquiv ℝ j v) :=
    ((PY.augChainComplexXEquiv ℝ j).symm_apply_apply v).symm
  conv_lhs => rw [hu, hv, augChainJoin_apply]
  exact ((PX.join PY).augChainComplexXEquiv ℝ (i + j + 1)).apply_symm_apply _

private theorem chainCast_augmentedChainComplex_eq_augChainCast {V : Type u} (P : PathComplex V)
    {i j : ℤ} (h : i = j) (x : (P.augmentedChainComplex ℝ).X i) :
    chainCast (P.augmentedChainComplex ℝ) h x = P.augChainCast ℝ h x := by
  subst h
  rw [chainCast_self, PathComplex.augChainCast_rfl, LinearEquiv.refl_apply]

private theorem augChainJoin_chainCast_left {X : Type u} {Y : Type v} (PX : PathComplex X)
    (PY : PathComplex Y) {i₁ i₂ : ℤ} (h : i₁ = i₂) (j : ℤ)
    (u : (PX.augmentedChainComplex ℝ).X i₁) (v : (PY.augmentedChainComplex ℝ).X j) :
    augChainJoin PX PY ℝ i₂ j (chainCast (PX.augmentedChainComplex ℝ) h u) v =
      chainCast ((PX.join PY).augmentedChainComplex ℝ) (by omega : i₁ + j + 1 = i₂ + j + 1)
        (augChainJoin PX PY ℝ i₁ j u v) := by
  subst h
  rw [chainCast_self, chainCast_self]

private theorem augChainJoin_chainCast_right {X : Type u} {Y : Type v} (PX : PathComplex X)
    (PY : PathComplex Y) (i : ℤ) {j₁ j₂ : ℤ} (h : j₁ = j₂)
    (u : (PX.augmentedChainComplex ℝ).X i) (v : (PY.augmentedChainComplex ℝ).X j₁) :
    augChainJoin PX PY ℝ i j₂ u (chainCast (PY.augmentedChainComplex ℝ) h v) =
      chainCast ((PX.join PY).augmentedChainComplex ℝ) (by omega : i + j₁ + 1 = i + j₂ + 1)
        (augChainJoin PX PY ℝ i j₁ u v) := by
  subst h
  rw [chainCast_self, chainCast_self]

private theorem d_chainCast_eq_boundaryMap {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    {m k n : ℤ} (h1 : m = k) (h2 : m - 1 = n) (z : C.X m) :
    (C.d k n).hom (chainCast C h1 z) = chainCast C h2 (boundaryMap C m z) := by
  subst h1 h2
  rw [chainCast_self, chainCast_self, boundaryMap_apply]

private theorem dAdjoint_chainCast {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C)
    {m n p q : ℤ} (hp : p = m) (hq : q = n) (z : C.X q) :
    dAdjoint C ι m n (chainCast C hq z) = chainCast C hp (dAdjoint C ι p q z) := by
  subst hp hq
  rw [chainCast_self, chainCast_self]

private theorem boundaryAdjoint_chainCast {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C.X i)] (ι : InnerStructure C) {m n : ℤ} (h : m = n - 1)
    (z : C.X m) :
    boundaryAdjoint C ι n (chainCast C h z) =
      chainCast C (by omega : m + 1 = n) (coboundaryMap C ι m z) := by
  rw [boundaryAdjoint_def, coboundaryMap_def]
  exact dAdjoint_chainCast ι (by omega) h z

private theorem inner_chainCast_right {C : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    (ι : InnerStructure C) {m r : ℤ} (h : m = r) (x : C.X r) (y : C.X m) :
    (ι r).inner x (chainCast C h y) = (ι m).inner (chainCast C h.symm x) y := by
  subst h
  rw [chainCast_self, chainCast_self]

private theorem inner_augChainJoin_ne {X : Type u} {Y : Type v} (PX : PathComplex X)
    (PY : PathComplex Y) {i₁ j₁ i₂ j₂ k : ℤ}
    (h₁ : i₁ + j₁ + 1 = k) (h₂ : i₂ + j₂ + 1 = k) (hi : i₁ ≠ i₂)
    (u₁ : (PX.augmentedChainComplex ℝ).X i₁) (u₂ : (PY.augmentedChainComplex ℝ).X j₁)
    (v₁ : (PX.augmentedChainComplex ℝ).X i₂) (v₂ : (PY.augmentedChainComplex ℝ).X j₂) :
    ((PX.join PY).augStdInnerStructure k).inner
      (chainCast ((PX.join PY).augmentedChainComplex ℝ) h₁ (augChainJoin PX PY ℝ i₁ j₁ u₁ u₂))
      (chainCast ((PX.join PY).augmentedChainComplex ℝ) h₂ (augChainJoin PX PY ℝ i₂ j₂ v₁ v₂)) =
      0 := by
  rw [inner_chainCast_right, chainCast_chainCast,
    chainCast_augmentedChainComplex_eq_augChainCast]
  exact augStdInnerStructure_augChainJoin_of_ne PX PY (h₁.trans h₂.symm) hi u₁ u₂ v₁ v₂

end CastAndInnerHelpers

section JoinOperators

/-- Graded Leibniz boundary rule on the augmented join chain complex:
`∂(u · v) = (∂ u) · v + (-1)^(i + 1) u · (∂ v)`. -/
theorem boundaryMap_augChainJoin {X : Type u} {Y : Type v} (PX : PathComplex X)
    (PY : PathComplex Y) (i j : ℤ)
    (u : (PX.augmentedChainComplex ℝ).X i) (v : (PY.augmentedChainComplex ℝ).X j) :
    boundaryMap ((PX.join PY).augmentedChainComplex ℝ) (i + j + 1)
        (augChainJoin PX PY ℝ i j u v) =
      chainCast ((PX.join PY).augmentedChainComplex ℝ)
          (by omega : (i - 1) + j + 1 = (i + j + 1) - 1)
        (augChainJoin PX PY ℝ (i - 1) j (boundaryMap (PX.augmentedChainComplex ℝ) i u) v) +
      (-1 : ℝ) ^ (i + 1) •
        chainCast ((PX.join PY).augmentedChainComplex ℝ)
            (by omega : i + (j - 1) + 1 = (i + j + 1) - 1)
          (augChainJoin PX PY ℝ i (j - 1) u (boundaryMap (PY.augmentedChainComplex ℝ) j v)) := by
  apply ((PX.join PY).augChainComplexXEquiv ℝ ((i + j + 1) - 1)).injective
  rw [boundaryMap_apply, augChainComplex_d_apply, augChainComplexXEquiv_augChainJoin,
    map_add, map_smul, chainCast_augmentedChainComplex_eq_augChainCast,
    chainCast_augmentedChainComplex_eq_augChainCast,
    PathComplex.augChainComplexXEquiv_augChainCast,
    PathComplex.augChainComplexXEquiv_augChainCast,
    augChainComplexXEquiv_augChainJoin, augChainComplexXEquiv_augChainJoin,
    boundaryMap_apply, augChainComplex_d_apply, boundaryMap_apply, augChainComplex_d_apply]
  have hbd := augInvariantBoundary_augInvariantJoin PX PY ℝ i j
    (PX.augChainComplexXEquiv ℝ i u) (PY.augChainComplexXEquiv ℝ j v)
  have hsmul : (i + 1).negOnePow • (PX.join PY).augInvariantCast ℝ
        (by omega : i + (j - 1) + 1 = (i + j + 1) - 1)
        (augInvariantJoin PX PY ℝ i (j - 1) (PX.augChainComplexXEquiv ℝ i u)
          (PY.augInvariantBoundary ℝ j (PY.augChainComplexXEquiv ℝ j v))) =
      (-1 : ℝ) ^ (i + 1) • (PX.join PY).augInvariantCast ℝ
        (by omega : i + (j - 1) + 1 = (i + j + 1) - 1)
        (augInvariantJoin PX PY ℝ i (j - 1) (PX.augChainComplexXEquiv ℝ i u)
          (PY.augInvariantBoundary ℝ j (PY.augChainComplexXEquiv ℝ j v))) :=
    Subtype.ext (negOnePow_smul_eq (i + 1) _)
  rw [hsmul] at hbd
  exact hbd

/-- Graded Leibniz rule for the standard adjoint coboundary operator on the augmented join
complex: `∂*(u · v) = (∂* u) · v + (-1)^(i + 1) u · (∂* v)`. -/
theorem coboundaryMap_augChainJoin {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y) (i j : ℤ)
    (u : (PX.augmentedChainComplex ℝ).X i) (v : (PY.augmentedChainComplex ℝ).X j) :
    coboundaryMap ((PX.join PY).augmentedChainComplex ℝ) (PX.join PY).augStdInnerStructure
        (i + j + 1) (augChainJoin PX PY ℝ i j u v) =
      chainCast ((PX.join PY).augmentedChainComplex ℝ)
          (by omega : (i + 1) + j + 1 = (i + j + 1) + 1)
        (augChainJoin PX PY ℝ (i + 1) j
          (coboundaryMap (PX.augmentedChainComplex ℝ) PX.augStdInnerStructure i u) v) +
      (-1 : ℝ) ^ (i + 1) •
        chainCast ((PX.join PY).augmentedChainComplex ℝ)
            (by omega : i + (j + 1) + 1 = (i + j + 1) + 1)
          (augChainJoin PX PY ℝ i (j + 1)
            u (coboundaryMap (PY.augmentedChainComplex ℝ) PY.augStdInnerStructure j v)) := by
  let C := (PX.join PY).augmentedChainComplex ℝ
  let ι := (PX.join PY).augStdInnerStructure
  let CX := PX.augmentedChainComplex ℝ
  let ιX := PX.augStdInnerStructure
  let CY := PY.augmentedChainComplex ℝ
  let ιY := PY.augStdInnerStructure
  let k : ℤ := i + j + 1
  let lhs : C.X (k + 1) := coboundaryMap C ι k (augChainJoin PX PY ℝ i j u v)
  let rhs1 : C.X (k + 1) :=
    chainCast C (by omega : (i + 1) + j + 1 = k + 1)
      (augChainJoin PX PY ℝ (i + 1) j (coboundaryMap CX ιX i u) v)
  let rhs2 : C.X (k + 1) :=
    chainCast C (by omega : i + (j + 1) + 1 = k + 1)
      (augChainJoin PX PY ℝ i (j + 1) u (coboundaryMap CY ιY j v))
  let rhs : C.X (k + 1) := rhs1 + (-1 : ℝ) ^ (i + 1) • rhs2
  change lhs = rhs
  have hpure : ∀ (i' j' : ℤ) (h' : i' + j' + 1 = k + 1)
      (φ : CX.X i') (ψ : CY.X j'),
      (ι (k + 1)).inner lhs (chainCast C h' (augChainJoin PX PY ℝ i' j' φ ψ)) =
        (ι (k + 1)).inner rhs (chainCast C h' (augChainJoin PX PY ℝ i' j' φ ψ)) := by
    intro i' j' h' φ ψ
    let w : C.X (k + 1) := chainCast C h' (augChainJoin PX PY ℝ i' j' φ ψ)
    have hL : (ι (k + 1)).inner lhs w =
        (ι k).inner (augChainJoin PX PY ℝ i j u v)
          (chainCast C (by omega : (i' - 1) + j' + 1 = k)
            (augChainJoin PX PY ℝ (i' - 1) j' (boundaryMap CX i' φ) ψ)) +
        (-1 : ℝ) ^ (i' + 1) *
          (ι k).inner (augChainJoin PX PY ℝ i j u v)
            (chainCast C (by omega : i' + (j' - 1) + 1 = k)
              (augChainJoin PX PY ℝ i' (j' - 1) φ (boundaryMap CY j' ψ))) := by
      dsimp only [lhs, w]
      rw [inner_coboundaryMap_left C ι k,
        d_chainCast_eq_boundaryMap h' (by omega : (i' + j' + 1) - 1 = k),
        boundaryMap_augChainJoin PX PY i' j' φ ψ, map_add, map_smul,
        chainCast_chainCast, chainCast_chainCast, inner_add_right_core, inner_smul_right_core]
    have hR : (ι (k + 1)).inner rhs w =
        (ι (k + 1)).inner rhs1 w + (-1 : ℝ) ^ (i + 1) * (ι (k + 1)).inner rhs2 w := by
      dsimp only [rhs]
      rw [(ι (k + 1)).add_left, inner_smul_left_core]
    have hterm1 : (ι k).inner (augChainJoin PX PY ℝ i j u v)
          (chainCast C (by omega : (i' - 1) + j' + 1 = k)
            (augChainJoin PX PY ℝ (i' - 1) j' (boundaryMap CX i' φ) ψ)) =
        (ι (k + 1)).inner rhs1 w := by
      by_cases hi : i' = i + 1
      · have hj : j' = j := by omega
        subst i' j'
        dsimp only [rhs1, w]
        rw [inner_chainCast C ι (by omega : (i + 1) + j + 1 = k + 1),
          augStdInnerStructure_augChainJoin_eq, inner_coboundaryMap_left CX ιX i u φ]
        have hbd : chainCast C (by omega : (i + 1 - 1) + j + 1 = k)
              (augChainJoin PX PY ℝ (i + 1 - 1) j (boundaryMap CX (i + 1) φ) ψ) =
            augChainJoin PX PY ℝ i j ((CX.d (i + 1) i).hom φ) ψ := by
          have hd : (CX.d (i + 1) i).hom φ =
              chainCast CX (by omega : i + 1 - 1 = i) (boundaryMap CX (i + 1) φ) := by
            have h0 := d_chainCast_eq_boundaryMap (C := CX) (rfl : i + 1 = i + 1)
              (by omega : i + 1 - 1 = i) φ
            rwa [chainCast_self] at h0
          rw [hd, augChainJoin_chainCast_left]
        rw [hbd, augStdInnerStructure_augChainJoin_eq]
      · have h1 : (ι k).inner (augChainJoin PX PY ℝ i j u v)
              (chainCast C (by omega : (i' - 1) + j' + 1 = k)
                (augChainJoin PX PY ℝ (i' - 1) j' (boundaryMap CX i' φ) ψ)) = 0 := by
          have h0 := inner_augChainJoin_ne PX PY (rfl : i + j + 1 = k)
            (by omega : (i' - 1) + j' + 1 = k) (by omega : i ≠ i' - 1) u v
            (boundaryMap CX i' φ) ψ
          rwa [chainCast_self] at h0
        have h2 : (ι (k + 1)).inner rhs1 w = 0 :=
          inner_augChainJoin_ne PX PY (by omega : (i + 1) + j + 1 = k + 1) h'
            (by omega : i + 1 ≠ i') (coboundaryMap CX ιX i u) v φ ψ
        rw [h1, h2]
    have hterm2 : (-1 : ℝ) ^ (i' + 1) *
          (ι k).inner (augChainJoin PX PY ℝ i j u v)
            (chainCast C (by omega : i' + (j' - 1) + 1 = k)
              (augChainJoin PX PY ℝ i' (j' - 1) φ (boundaryMap CY j' ψ))) =
        (-1 : ℝ) ^ (i + 1) * (ι (k + 1)).inner rhs2 w := by
      by_cases hi : i' = i
      · have hj : j' = j + 1 := by omega
        subst i' j'
        congr 1
        dsimp only [rhs2, w]
        rw [inner_chainCast C ι (by omega : i + (j + 1) + 1 = k + 1),
          augStdInnerStructure_augChainJoin_eq, inner_coboundaryMap_left CY ιY j v ψ]
        have hbd : chainCast C (by omega : i + (j + 1 - 1) + 1 = k)
              (augChainJoin PX PY ℝ i (j + 1 - 1) φ (boundaryMap CY (j + 1) ψ)) =
            augChainJoin PX PY ℝ i j φ ((CY.d (j + 1) j).hom ψ) := by
          have hd : (CY.d (j + 1) j).hom ψ =
              chainCast CY (by omega : j + 1 - 1 = j) (boundaryMap CY (j + 1) ψ) := by
            have h0 := d_chainCast_eq_boundaryMap (C := CY) (rfl : j + 1 = j + 1)
              (by omega : j + 1 - 1 = j) ψ
            rwa [chainCast_self] at h0
          rw [hd, augChainJoin_chainCast_right]
        rw [hbd, augStdInnerStructure_augChainJoin_eq]
      · have h1 : (ι k).inner (augChainJoin PX PY ℝ i j u v)
              (chainCast C (by omega : i' + (j' - 1) + 1 = k)
                (augChainJoin PX PY ℝ i' (j' - 1) φ (boundaryMap CY j' ψ))) = 0 := by
          have h0 := inner_augChainJoin_ne PX PY (rfl : i + j + 1 = k)
            (by omega : i' + (j' - 1) + 1 = k) (by omega : i ≠ i') u v φ
            (boundaryMap CY j' ψ)
          rwa [chainCast_self] at h0
        have h2 : (ι (k + 1)).inner rhs2 w = 0 :=
          inner_augChainJoin_ne PX PY (by omega : i + (j + 1) + 1 = k + 1) h'
            (by omega : i ≠ i') u (coboundaryMap CY ιY j v) φ ψ
        rw [h1, h2, mul_zero, mul_zero]
    rw [hL, hR, hterm1, hterm2]
  refine eq_of_inner_eq_core ι (k + 1) fun w ↦ ?_
  obtain ⟨n, φ, ψ, hw⟩ := exists_sum_augInvariantJoin_int PX PY ℝ (k + 1)
    ((PX.join PY).augChainComplexXEquiv ℝ (k + 1) w)
  have hw' : w = ∑ m : Fin (Int.toNat (k + 1 + 2)), ∑ t : Fin (n m),
      chainCast C (by omega : ((m.1 : ℤ) - 1) + ((k + 1) - (m.1 : ℤ)) + 1 = k + 1)
        (augChainJoin PX PY ℝ ((m.1 : ℤ) - 1) ((k + 1) - (m.1 : ℤ))
          ((PX.augChainComplexXEquiv ℝ _).symm (φ m t))
          ((PY.augChainComplexXEquiv ℝ _).symm (ψ m t))) := by
    apply ((PX.join PY).augChainComplexXEquiv ℝ (k + 1)).injective
    rw [hw, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [chainCast_augmentedChainComplex_eq_augChainCast,
      PathComplex.augChainComplexXEquiv_augChainCast, augChainJoin_apply,
      LinearEquiv.apply_symm_apply]
  rw [hw', inner_sum_right_core, inner_sum_right_core]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_sum_right_core, inner_sum_right_core]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact hpure ((m.1 : ℤ) - 1) ((k + 1) - (m.1 : ℤ)) (by omega) _ _

/-- Hodge Laplacian Leibniz rule on the augmented join complex:
`Δ(u · v) = (Δ u) · v + u · (Δ v)`. -/
theorem hodgeLaplacian_augChainJoin {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y) (i j : ℤ)
    (u : (PX.augmentedChainComplex ℝ).X i) (v : (PY.augmentedChainComplex ℝ).X j) :
    hodgeLaplacian ((PX.join PY).augmentedChainComplex ℝ) (PX.join PY).augStdInnerStructure
        (i + j + 1) (augChainJoin PX PY ℝ i j u v) =
      augChainJoin PX PY ℝ i j
        (hodgeLaplacian (PX.augmentedChainComplex ℝ) PX.augStdInnerStructure i u) v +
      augChainJoin PX PY ℝ i j
        u (hodgeLaplacian (PY.augmentedChainComplex ℝ) PY.augStdInnerStructure j v) := by
  let C := (PX.join PY).augmentedChainComplex ℝ
  let ι := (PX.join PY).augStdInnerStructure
  let CX := PX.augmentedChainComplex ℝ
  let ιX := PX.augStdInnerStructure
  let CY := PY.augmentedChainComplex ℝ
  let ιY := PY.augStdInnerStructure
  let c1 : C.X (i + j + 1) :=
    chainCast C (by omega : (i - 1) + (j + 1) + 1 = i + j + 1)
      (augChainJoin PX PY ℝ (i - 1) (j + 1) (boundaryMap CX i u) (coboundaryMap CY ιY j v))
  let c2 : C.X (i + j + 1) :=
    chainCast C (by omega : (i + 1) + (j - 1) + 1 = i + j + 1)
      (augChainJoin PX PY ℝ (i + 1) (j - 1) (coboundaryMap CX ιX i u) (boundaryMap CY j v))
  have h1 : boundaryAdjoint C ι (i + j + 1)
        (boundaryMap C (i + j + 1) (augChainJoin PX PY ℝ i j u v)) =
      augChainJoin PX PY ℝ i j (boundaryAdjoint CX ιX i (boundaryMap CX i u)) v +
      (-1 : ℝ) ^ i • c1 +
      (-1 : ℝ) ^ (i + 1) • c2 +
      augChainJoin PX PY ℝ i j u (boundaryAdjoint CY ιY j (boundaryMap CY j v)) := by
    rw [boundaryMap_augChainJoin PX PY i j u v, map_add, map_smul,
      boundaryAdjoint_chainCast ι (by omega : (i - 1) + j + 1 = (i + j + 1) - 1),
      boundaryAdjoint_chainCast ι (by omega : i + (j - 1) + 1 = (i + j + 1) - 1),
      coboundaryMap_augChainJoin PX PY (i - 1) j,
      coboundaryMap_augChainJoin PX PY i (j - 1),
      map_add, map_smul, map_add, map_smul,
      chainCast_chainCast, chainCast_chainCast, chainCast_chainCast, chainCast_chainCast,
      smul_add, smul_smul, negOne_zpow_mul_self, one_smul]
    have hA : chainCast C (by omega : (i - 1 + 1) + j + 1 = i + j + 1)
          (augChainJoin PX PY ℝ (i - 1 + 1) j
            (coboundaryMap CX ιX (i - 1) (boundaryMap CX i u)) v) =
        augChainJoin PX PY ℝ i j (boundaryAdjoint CX ιX i (boundaryMap CX i u)) v := by
      have hx : boundaryAdjoint CX ιX i (boundaryMap CX i u) =
          chainCast CX (by omega : i - 1 + 1 = i)
            (coboundaryMap CX ιX (i - 1) (boundaryMap CX i u)) := by
        have h0 := boundaryAdjoint_chainCast ιX (rfl : i - 1 = i - 1) (boundaryMap CX i u)
        rwa [chainCast_self] at h0
      rw [hx, augChainJoin_chainCast_left]
    have hB : chainCast C (by omega : i + (j - 1 + 1) + 1 = i + j + 1)
          (augChainJoin PX PY ℝ i (j - 1 + 1) u
            (coboundaryMap CY ιY (j - 1) (boundaryMap CY j v))) =
        augChainJoin PX PY ℝ i j u (boundaryAdjoint CY ιY j (boundaryMap CY j v)) := by
      have hy : boundaryAdjoint CY ιY j (boundaryMap CY j v) =
          chainCast CY (by omega : j - 1 + 1 = j)
            (coboundaryMap CY ιY (j - 1) (boundaryMap CY j v)) := by
        have h0 := boundaryAdjoint_chainCast ιY (rfl : j - 1 = j - 1) (boundaryMap CY j v)
        rwa [chainCast_self] at h0
      rw [hy, augChainJoin_chainCast_right]
    rw [hA, hB, show (i - 1 : ℤ) + 1 = i by omega]
    change _ + (-1 : ℝ) ^ i • c1 + ((-1 : ℝ) ^ (i + 1) • c2 + _) = _
    abel
  have h2 : (C.d ((i + j + 1) + 1) (i + j + 1)).hom
        (coboundaryMap C ι (i + j + 1) (augChainJoin PX PY ℝ i j u v)) =
      augChainJoin PX PY ℝ i j ((CX.d (i + 1) i).hom (coboundaryMap CX ιX i u)) v +
      (-1 : ℝ) ^ (i + 2) • c2 +
      (-1 : ℝ) ^ (i + 1) • c1 +
      augChainJoin PX PY ℝ i j u ((CY.d (j + 1) j).hom (coboundaryMap CY ιY j v)) := by
    rw [coboundaryMap_augChainJoin PX PY i j u v, map_add, map_smul,
      d_chainCast_eq_boundaryMap (by omega : (i + 1) + j + 1 = (i + j + 1) + 1)
        (by omega : ((i + 1) + j + 1) - 1 = i + j + 1),
      d_chainCast_eq_boundaryMap (by omega : i + (j + 1) + 1 = (i + j + 1) + 1)
        (by omega : (i + (j + 1) + 1) - 1 = i + j + 1),
      boundaryMap_augChainJoin PX PY (i + 1) j,
      boundaryMap_augChainJoin PX PY i (j + 1),
      map_add, map_smul, map_add, map_smul,
      chainCast_chainCast, chainCast_chainCast, chainCast_chainCast, chainCast_chainCast,
      smul_add, smul_smul, negOne_zpow_mul_self, one_smul]
    have hA : chainCast C (by omega : (i + 1 - 1) + j + 1 = i + j + 1)
          (augChainJoin PX PY ℝ (i + 1 - 1) j
            (boundaryMap CX (i + 1) (coboundaryMap CX ιX i u)) v) =
        augChainJoin PX PY ℝ i j ((CX.d (i + 1) i).hom (coboundaryMap CX ιX i u)) v := by
      have hx : (CX.d (i + 1) i).hom (coboundaryMap CX ιX i u) =
          chainCast CX (by omega : i + 1 - 1 = i)
            (boundaryMap CX (i + 1) (coboundaryMap CX ιX i u)) := by
        have h0 := d_chainCast_eq_boundaryMap (C := CX) (rfl : i + 1 = i + 1)
          (by omega : i + 1 - 1 = i) (coboundaryMap CX ιX i u)
        rwa [chainCast_self] at h0
      rw [hx, augChainJoin_chainCast_left]
    have hB : chainCast C (by omega : i + (j + 1 - 1) + 1 = i + j + 1)
          (augChainJoin PX PY ℝ i (j + 1 - 1) u
            (boundaryMap CY (j + 1) (coboundaryMap CY ιY j v))) =
        augChainJoin PX PY ℝ i j u ((CY.d (j + 1) j).hom (coboundaryMap CY ιY j v)) := by
      have hy : (CY.d (j + 1) j).hom (coboundaryMap CY ιY j v) =
          chainCast CY (by omega : j + 1 - 1 = j)
            (boundaryMap CY (j + 1) (coboundaryMap CY ιY j v)) := by
        have h0 := d_chainCast_eq_boundaryMap (C := CY) (rfl : j + 1 = j + 1)
          (by omega : j + 1 - 1 = j) (coboundaryMap CY ιY j v)
        rwa [chainCast_self] at h0
      rw [hy, augChainJoin_chainCast_right]
    rw [hA, hB, show (i + 1 : ℤ) + 1 = i + 2 by omega]
    change _ + (-1 : ℝ) ^ (i + 2) • c2 + ((-1 : ℝ) ^ (i + 1) • c1 + _) = _
    abel
  have hcancel1 : (-1 : ℝ) ^ (i + 1) • c1 + (-1 : ℝ) ^ i • c1 = 0 := by
    rw [← add_smul, negOne_zpow_succ_add, zero_smul]
  have hcancel2 : (-1 : ℝ) ^ (i + 2) • c2 + (-1 : ℝ) ^ (i + 1) • c2 = 0 := by
    rw [show i + 2 = (i + 1) + 1 by omega, ← add_smul, negOne_zpow_succ_add, zero_smul]
  change hodgeLaplacian C ι (i + j + 1) (augChainJoin PX PY ℝ i j u v) =
    augChainJoin PX PY ℝ i j (hodgeLaplacian CX ιX i u) v +
    augChainJoin PX PY ℝ i j u (hodgeLaplacian CY ιY j v)
  rw [hodgeLaplacian_apply C ι (i + j + 1), h1, h2,
    hodgeLaplacian_apply CX ιX i, hodgeLaplacian_apply CY ιY j,
    map_add, LinearMap.add_apply, map_add]
  calc
    (augChainJoin PX PY ℝ i j (boundaryAdjoint CX ιX i (boundaryMap CX i u)) v +
        (-1 : ℝ) ^ i • c1 + (-1 : ℝ) ^ (i + 1) • c2 +
        augChainJoin PX PY ℝ i j u (boundaryAdjoint CY ιY j (boundaryMap CY j v))) +
      (augChainJoin PX PY ℝ i j ((CX.d (i + 1) i).hom (coboundaryMap CX ιX i u)) v +
        (-1 : ℝ) ^ (i + 2) • c2 + (-1 : ℝ) ^ (i + 1) • c1 +
        augChainJoin PX PY ℝ i j u ((CY.d (j + 1) j).hom (coboundaryMap CY ιY j v)))
      = (augChainJoin PX PY ℝ i j (boundaryAdjoint CX ιX i (boundaryMap CX i u)) v +
          augChainJoin PX PY ℝ i j ((CX.d (i + 1) i).hom (coboundaryMap CX ιX i u)) v) +
        (augChainJoin PX PY ℝ i j u (boundaryAdjoint CY ιY j (boundaryMap CY j v)) +
          augChainJoin PX PY ℝ i j u ((CY.d (j + 1) j).hom (coboundaryMap CY ιY j v))) +
        ((-1 : ℝ) ^ (i + 1) • c1 + (-1 : ℝ) ^ i • c1) +
        ((-1 : ℝ) ^ (i + 2) • c2 + (-1 : ℝ) ^ (i + 1) • c2) := by abel
    _ = (augChainJoin PX PY ℝ i j (boundaryAdjoint CX ιX i (boundaryMap CX i u)) v +
          augChainJoin PX PY ℝ i j ((CX.d (i + 1) i).hom (coboundaryMap CX ιX i u)) v) +
        (augChainJoin PX PY ℝ i j u (boundaryAdjoint CY ιY j (boundaryMap CY j v)) +
          augChainJoin PX PY ℝ i j u ((CY.d (j + 1) j).hom (coboundaryMap CY ιY j v))) := by
        rw [hcancel1, hcancel2, add_zero, add_zero]

end JoinOperators

section ReducedVsStandardTorsion

private theorem dAdjoint_eq_of_local_isometry {C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] {ι₁ : InnerStructure C₁}
    {C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ} [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₂ : InnerStructure C₂} {p q : ℤ}
    (ep : C₁.X p ≃ₗ[ℝ] C₂.X p) (eq : C₁.X q ≃ₗ[ℝ] C₂.X q)
    (hd : ∀ u : C₁.X p, (C₂.d p q).hom (ep u) = eq ((C₁.d p q).hom u))
    (hp : ∀ u v : C₁.X p, (ι₂ p).inner (ep u) (ep v) = (ι₁ p).inner u v)
    (hq : ∀ u v : C₁.X q, (ι₂ q).inner (eq u) (eq v) = (ι₁ q).inner u v)
    (v : C₁.X q) :
    dAdjoint C₂ ι₂ p q (eq v) = ep (dAdjoint C₁ ι₁ p q v) := by
  refine eq_of_inner_eq_core ι₂ p fun w ↦ ?_
  have hw : w = ep (ep.symm w) := (ep.apply_symm_apply w).symm
  rw [hw, inner_dAdjoint_left, hd, hq, ← inner_dAdjoint_left, ← hp]

private theorem spectralZeta_eq_of_local_isometry {C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] {ι₁ : InnerStructure C₁}
    {C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ} [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₂ : InnerStructure C₂} {p : ℤ}
    (ePrev : C₁.X (p - 1) ≃ₗ[ℝ] C₂.X (p - 1))
    (eCur : C₁.X p ≃ₗ[ℝ] C₂.X p)
    (eNext : C₁.X (p + 1) ≃ₗ[ℝ] C₂.X (p + 1))
    (hdPrev : ∀ u : C₁.X p, (C₂.d p (p - 1)).hom (eCur u) = ePrev ((C₁.d p (p - 1)).hom u))
    (hdNext : ∀ u : C₁.X (p + 1), (C₂.d (p + 1) p).hom (eNext u) = eCur ((C₁.d (p + 1) p).hom u))
    (hPrev : ∀ u v : C₁.X (p - 1), (ι₂ (p - 1)).inner (ePrev u) (ePrev v) = (ι₁ (p - 1)).inner u v)
    (hCur : ∀ u v : C₁.X p, (ι₂ p).inner (eCur u) (eCur v) = (ι₁ p).inner u v)
    (hNext : ∀ u v : C₁.X (p + 1), (ι₂ (p + 1)).inner (eNext u) (eNext v) = (ι₁ (p + 1)).inner u v)
    (s : ℝ) :
    spectralZeta C₁ ι₁ p s = spectralZeta C₂ ι₂ p s := by
  have hlap : ∀ u : C₁.X p, hodgeLaplacian C₂ ι₂ p (eCur u) = eCur (hodgeLaplacian C₁ ι₁ p u) :=
    fun u ↦ by
      rw [hodgeLaplacian_apply, hodgeLaplacian_apply, map_add, boundaryAdjoint_def,
        boundaryAdjoint_def, coboundaryMap_def, coboundaryMap_def, boundaryMap_apply,
        boundaryMap_apply, hdPrev u,
        dAdjoint_eq_of_local_isometry eCur ePrev hdPrev hCur hPrev,
        dAdjoint_eq_of_local_isometry eNext eCur hdNext hNext hCur, hdNext]
  rw [spectralZeta_eq_finsum_eigenspace, spectralZeta_eq_finsum_eigenspace]
  refine finsum_congr fun μ ↦ ?_
  split_ifs with hμ
  · have hmap : (laplacianEigenspace C₁ ι₁ p μ).map eCur.toLinearMap =
        laplacianEigenspace C₂ ι₂ p μ := by
      ext w
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_laplacianEigenspace_iff]
      refine ⟨?_, fun hw ↦ ⟨eCur.symm w, eCur.injective ?_, eCur.apply_symm_apply w⟩⟩
      · rintro ⟨u, hu, rfl⟩
        rw [hlap u, hu, map_smul]
      · rw [← hlap (eCur.symm w), eCur.apply_symm_apply w, hw, map_smul, eCur.apply_symm_apply w]
    have hfin : Module.finrank ℝ (laplacianEigenspace C₁ ι₁ p μ) =
        Module.finrank ℝ (laplacianEigenspace C₂ ι₂ p μ) := by
      rw [← hmap]
      exact (eCur.submoduleMap (laplacianEigenspace C₁ ι₁ p μ)).finrank_eq
    rw [hfin]
  · rfl

private def chainToAugEquiv {V : Type u} (P : PathComplex V) (n : ℕ) :
    ((P.chainComplex ℝ).X (n : ℤ)) ≃ₗ[ℝ] ((P.augmentedChainComplex ℝ).X (n : ℤ)) :=
  LinearEquiv.refl ℝ (P.invariantSubmodule ℝ n)

private theorem chainToAugEquiv_inner {V : Type u} (P : PathComplex V) (n : ℕ)
    (u v : (P.chainComplex ℝ).X (n : ℤ)) :
    (P.augStdInnerStructure (n : ℤ)).inner (chainToAugEquiv P n u) (chainToAugEquiv P n v) =
      (P.stdInnerStructure (n : ℤ)).inner u v := by
  let u' : P.invariantSubmodule ℝ n := u
  let v' : P.invariantSubmodule ℝ n := v
  let x : AugmentedRegularSpace ℝ V (n : ℤ) := augOfRegular ℝ V n u'.1
  let y : AugmentedRegularSpace ℝ V (n : ℤ) := augOfRegular ℝ V n v'.1
  have hL : (P.augStdInnerStructure (n : ℤ)).inner (chainToAugEquiv P n u) (chainToAugEquiv P n v) =
      augStdPairing ℝ V (n : ℤ) x y := by
    rw [PathComplex.augStdInnerStructure_inner]
    have hx : (P.augChainComplexXEquiv ℝ (n : ℤ) (chainToAugEquiv P n u)).1 = x :=
      (augOfRegular_eq u'.1).symm
    have hy : (P.augChainComplexXEquiv ℝ (n : ℤ) (chainToAugEquiv P n v)).1 = y :=
      (augOfRegular_eq v'.1).symm
    rw [hx, hy]
  have hR : (P.stdInnerStructure (n : ℤ)).inner u v = regStdPairing ℝ V n u'.1 v'.1 :=
    P.stdInnerStructure_ofNat_inner n u' v'
  rw [hL, hR, augStdPairing_apply, regStdPairing_apply]
  have hx' : x = (u'.1 : AugmentedRegularSpace ℝ V (n : ℤ)) := augOfRegular_eq u'.1
  have hy' : y = (v'.1 : AugmentedRegularSpace ℝ V (n : ℤ)) := augOfRegular_eq v'.1
  rw [hx', hy']
  rfl

private theorem chainToAugEquiv_d_succ {V : Type u} (P : PathComplex V) (n : ℕ)
    (u : (P.chainComplex ℝ).X ((n + 1 : ℕ) : ℤ)) :
    ((P.augmentedChainComplex ℝ).d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom (chainToAugEquiv P (n + 1) u) =
      chainToAugEquiv P n (((P.chainComplex ℝ).d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom u) := by
  have hp : (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1 := by omega
  have hL : ((P.augmentedChainComplex ℝ).d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom
        (chainToAugEquiv P (n + 1) u) =
      chainCast (P.augmentedChainComplex ℝ) hp.symm
        (boundaryMap (P.augmentedChainComplex ℝ) ((n + 1 : ℕ) : ℤ)
          (chainToAugEquiv P (n + 1) u)) := by
    have h0 := d_chainCast_eq_boundaryMap (C := P.augmentedChainComplex ℝ)
      (rfl : ((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ)) hp.symm (chainToAugEquiv P (n + 1) u)
    rwa [chainCast_self] at h0
  rw [hL, chainCast_augmentedChainComplex_eq_augChainCast, boundaryMap_apply]
  apply (P.augChainComplexXEquiv ℝ (n : ℤ)).injective
  rw [PathComplex.augChainComplexXEquiv_augChainCast, augChainComplex_d_apply]
  apply Subtype.ext
  rw [PathComplex.augInvariantCast_coe, PathComplex.augInvariantBoundary_coe]
  let u' : P.invariantSubmodule ℝ (n + 1) := u
  have hR1 : ((P.chainComplex ℝ).d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom u =
      P.invariantBoundary ℝ n u' := by
    have hd := P.chainComplex_d_succ ℝ n
    change ((P.chainComplex ℝ).d ((n : ℤ) + 1) (n : ℤ)).hom u = _
    rw [hd]
    rfl
  rw [hR1]
  let w : AugmentedRegularSpace ℝ V (n : ℤ) := augOfRegular ℝ V n (regularBoundary ℝ V n u'.1)
  have hbd : augBoundary ℝ V ((n + 1 : ℕ) : ℤ)
      (P.augChainComplexXEquiv ℝ ((n + 1 : ℕ) : ℤ) (chainToAugEquiv P (n + 1) u)).1 =
      augCast ℝ V hp w := by
    have h1 := augBoundary_succ_apply (R := ℝ) (V := V) n u'.1
    have hw : w = (regularBoundary ℝ V n u'.1 : AugmentedRegularSpace ℝ V (n : ℤ)) :=
      augOfRegular_eq _
    rw [hw]
    exact h1
  rw [hbd, augCast_cast, augCast_rfl, LinearEquiv.refl_apply]
  dsimp only [w]
  rw [augOfRegular_eq]
  exact (PathComplex.invariantBoundary_coe P ℝ u').symm

/-- In every positive degree `p ≥ 1`, the spectral zeta function of the augmented chain complex
coincides with that of the unreduced chain complex. -/
theorem spectralZeta_augmentedChainComplex_eq_of_one_le {V : Type u} [Finite V]
    (P : PathComplex V) {p : ℤ} (hp : 1 ≤ p) :
    spectralZeta (P.augmentedChainComplex ℝ) P.augStdInnerStructure p =
      spectralZeta (P.chainComplex ℝ) P.stdInnerStructure p := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p = (m + 1 : ℕ) := ⟨(p - 1).toNat, by omega⟩
  subst hm
  ext s
  symm
  have h0 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
  have h2 : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by omega
  let ePrev : ((P.chainComplex ℝ).X (((m + 1 : ℕ) : ℤ) - 1)) ≃ₗ[ℝ]
      ((P.augmentedChainComplex ℝ).X (((m + 1 : ℕ) : ℤ) - 1)) :=
    (chainCastEquiv (P.chainComplex ℝ) h0).trans
      ((chainToAugEquiv P m).trans (chainCastEquiv (P.augmentedChainComplex ℝ) h0.symm))
  let eCur : ((P.chainComplex ℝ).X ((m + 1 : ℕ) : ℤ)) ≃ₗ[ℝ]
      ((P.augmentedChainComplex ℝ).X ((m + 1 : ℕ) : ℤ)) :=
    chainToAugEquiv P (m + 1)
  let eNext : ((P.chainComplex ℝ).X (((m + 1 : ℕ) : ℤ) + 1)) ≃ₗ[ℝ]
      ((P.augmentedChainComplex ℝ).X (((m + 1 : ℕ) : ℤ) + 1)) :=
    (chainCastEquiv (P.chainComplex ℝ) h2).trans
      ((chainToAugEquiv P (m + 2)).trans (chainCastEquiv (P.augmentedChainComplex ℝ) h2.symm))
  have hdPrev : ∀ u : (P.chainComplex ℝ).X ((m + 1 : ℕ) : ℤ),
      ((P.augmentedChainComplex ℝ).d ((m + 1 : ℕ) : ℤ) (((m + 1 : ℕ) : ℤ) - 1)).hom (eCur u) =
        ePrev (((P.chainComplex ℝ).d ((m + 1 : ℕ) : ℤ) (((m + 1 : ℕ) : ℤ) - 1)).hom u) := by
    intro u
    have haux : ∀ (k : ℤ) (hk : k = (m : ℤ)),
        ((P.augmentedChainComplex ℝ).d ((m + 1 : ℕ) : ℤ) k).hom (chainToAugEquiv P (m + 1) u) =
          chainCast (P.augmentedChainComplex ℝ) hk.symm
            (chainToAugEquiv P m
              (chainCast (P.chainComplex ℝ) hk
                (((P.chainComplex ℝ).d ((m + 1 : ℕ) : ℤ) k).hom u))) := by
      rintro _ rfl
      rw [chainCast_self, chainCast_self]
      exact chainToAugEquiv_d_succ P m u
    exact haux _ h0
  have hdNext : ∀ u : (P.chainComplex ℝ).X (((m + 1 : ℕ) : ℤ) + 1),
      ((P.augmentedChainComplex ℝ).d (((m + 1 : ℕ) : ℤ) + 1) ((m + 1 : ℕ) : ℤ)).hom (eNext u) =
        eCur (((P.chainComplex ℝ).d (((m + 1 : ℕ) : ℤ) + 1) ((m + 1 : ℕ) : ℤ)).hom u) := by
    intro u
    have haux : ∀ (k : ℤ) (hk : k = ((m + 2 : ℕ) : ℤ)) (v : (P.chainComplex ℝ).X k),
        ((P.augmentedChainComplex ℝ).d k ((m + 1 : ℕ) : ℤ)).hom
            (chainCast (P.augmentedChainComplex ℝ) hk.symm
              (chainToAugEquiv P (m + 2) (chainCast (P.chainComplex ℝ) hk v))) =
          chainToAugEquiv P (m + 1)
            (((P.chainComplex ℝ).d k ((m + 1 : ℕ) : ℤ)).hom v) := by
      rintro _ rfl v
      rw [chainCast_self, chainCast_self]
      exact chainToAugEquiv_d_succ P (m + 1) v
    exact haux _ h2 u
  have hPrev : ∀ u v : (P.chainComplex ℝ).X (((m + 1 : ℕ) : ℤ) - 1),
      (P.augStdInnerStructure (((m + 1 : ℕ) : ℤ) - 1)).inner (ePrev u) (ePrev v) =
        (P.stdInnerStructure (((m + 1 : ℕ) : ℤ) - 1)).inner u v := fun u v ↦ by
    change (P.augStdInnerStructure _).inner
        (chainCast (P.augmentedChainComplex ℝ) h0.symm
          (chainToAugEquiv P m (chainCast (P.chainComplex ℝ) h0 u)))
        (chainCast (P.augmentedChainComplex ℝ) h0.symm
          (chainToAugEquiv P m (chainCast (P.chainComplex ℝ) h0 v))) = _
    rw [inner_chainCast, chainToAugEquiv_inner, inner_chainCast]
  have hNext : ∀ u v : (P.chainComplex ℝ).X (((m + 1 : ℕ) : ℤ) + 1),
      (P.augStdInnerStructure (((m + 1 : ℕ) : ℤ) + 1)).inner (eNext u) (eNext v) =
        (P.stdInnerStructure (((m + 1 : ℕ) : ℤ) + 1)).inner u v := fun u v ↦ by
    change (P.augStdInnerStructure _).inner
        (chainCast (P.augmentedChainComplex ℝ) h2.symm
          (chainToAugEquiv P (m + 2) (chainCast (P.chainComplex ℝ) h2 u)))
        (chainCast (P.augmentedChainComplex ℝ) h2.symm
          (chainToAugEquiv P (m + 2) (chainCast (P.chainComplex ℝ) h2 v))) = _
    rw [inner_chainCast, chainToAugEquiv_inner, inner_chainCast]
  exact spectralZeta_eq_of_local_isometry ePrev eCur eNext hdPrev hdNext hPrev
    (chainToAugEquiv_inner P (m + 1)) hNext s

private def augNegOneUnit {V : Type u} (P : PathComplex V) :
    (P.augmentedChainComplex ℝ).X (-1) :=
  (P.augChainComplexXEquiv ℝ (-1)).symm ⟨augEmptyElem ℝ V, Submodule.mem_top⟩

private theorem inner_augNegOneUnit {V : Type u} (P : PathComplex V) :
    (P.augStdInnerStructure (-1)).inner (augNegOneUnit P) (augNegOneUnit P) = 1 := by
  rw [PathComplex.augStdInnerStructure_inner]
  change augStdPairing ℝ V (-1) (augEmptyElem ℝ V) (augEmptyElem ℝ V) = 1
  rw [augEmptyElem_def, augStdPairing_augBasisElem_self]

/-- On the 1-dimensional degree-`-1` chain space of `P.augmentedChainComplex ℝ`, assuming
`P.allowed 0 = Set.univ`, the Hodge Laplacian acts as scalar multiplication by `|V|`. -/
theorem hodgeLaplacian_augmentedChainComplex_negOne {V : Type u} [Fintype V]
    (P : PathComplex V) (hP0 : P.allowed 0 = Set.univ)
    (x : (P.augmentedChainComplex ℝ).X (-1)) :
    hodgeLaplacian (P.augmentedChainComplex ℝ) P.augStdInnerStructure (-1) x =
      (Fintype.card V : ℝ) • x := by
  let e : (P.augmentedChainComplex ℝ).X (-1) := augNegOneUnit P
  have he_span : x = ((P.augChainComplexXEquiv ℝ (-1) x).1 (augEmpty V)) • e := by
    apply (P.augChainComplexXEquiv ℝ (-1)).injective
    apply Subtype.ext
    ext γ
    rw [eq_augEmpty γ]
    change (P.augChainComplexXEquiv ℝ (-1) x).1 (augEmpty V) =
      ((P.augChainComplexXEquiv ℝ (-1) x).1 (augEmpty V) • augEmptyElem ℝ V) (augEmpty V)
    rw [Finsupp.smul_apply, augEmptyElem_apply, smul_eq_mul, mul_one]
  suffices he : hodgeLaplacian (P.augmentedChainComplex ℝ) P.augStdInnerStructure (-1) e =
      (Fintype.card V : ℝ) • e by
    rw [he_span, map_smul, he, smul_comm]
  have hsum_mem : (∑ v : V, regBasisElem ℝ (RegularPath.singleton v)) ∈
      P.augInvariantSubmodule ℝ (0 : ℤ) := by
    change (∑ v : V, regBasisElem ℝ (RegularPath.singleton v)) ∈ P.invariantSubmodule ℝ 0
    rw [PathComplex.invariantSubmodule_zero]
    exact sum_mem fun v _ ↦ P.regBasisElem_mem_allowedSubmodule (hP0 ▸ Set.mem_univ _)
  let sVert : (P.augmentedChainComplex ℝ).X (0 : ℤ) :=
    (P.augChainComplexXEquiv ℝ (0 : ℤ)).symm ⟨∑ v : V, regBasisElem ℝ (RegularPath.singleton v),
      hsum_mem⟩
  have hzero : (-1 : ℤ) + 1 = 0 := by decide
  have h01 : (0 : ℤ) - 1 = -1 := by decide
  have hcob : coboundaryMap (P.augmentedChainComplex ℝ) P.augStdInnerStructure (-1) e =
      chainCast (P.augmentedChainComplex ℝ) hzero.symm sVert := by
    refine eq_of_inner_eq_core P.augStdInnerStructure ((-1 : ℤ) + 1) fun w ↦ ?_
    rw [inner_coboundaryMap_left, inner_comm_core]
    let w0 : (P.augmentedChainComplex ℝ).X (0 : ℤ) :=
      chainCast (P.augmentedChainComplex ℝ) hzero w
    have hw : w = chainCast (P.augmentedChainComplex ℝ) hzero.symm w0 := by
      dsimp only [w0]
      rw [chainCast_chainCast, chainCast_self]
    rw [hw, inner_chainCast,
      d_chainCast_eq_boundaryMap (C := P.augmentedChainComplex ℝ) hzero.symm h01,
      boundaryMap_apply, inner_comm_core P.augStdInnerStructure (-1),
      inner_chainCast_right, chainCast_augmentedChainComplex_eq_augChainCast,
      PathComplex.augStdInnerStructure_inner, PathComplex.augStdInnerStructure_inner,
      PathComplex.augChainComplexXEquiv_augChainCast, PathComplex.augInvariantCast_coe,
      augStdPairing_comm]
    have hdw0 : P.augChainComplexXEquiv ℝ ((0 : ℤ) - 1)
          (((P.augmentedChainComplex ℝ).d (0 : ℤ) ((0 : ℤ) - 1)).hom w0) =
        P.augInvariantBoundary ℝ (0 : ℤ) (P.augChainComplexXEquiv ℝ (0 : ℤ) w0) :=
      augChainComplex_d_apply P 0 w0
    rw [hdw0]
    have hL : augStdPairing ℝ V ((0 : ℤ) - 1)
          (P.augInvariantBoundary ℝ 0 (P.augChainComplexXEquiv ℝ 0 w0)).1
          (augCast ℝ V h01.symm (P.augChainComplexXEquiv ℝ (-1) e).1) =
        augStdPairing ℝ V (-1) (P.augInvariantBoundary ℝ 0 (P.augChainComplexXEquiv ℝ 0 w0)).1
          (augEmptyElem ℝ V) := by
      have hcast := augStdPairing_augCast (R := ℝ) (V := V) h01
        (P.augInvariantBoundary ℝ 0 (P.augChainComplexXEquiv ℝ 0 w0)).1
        (augCast ℝ V h01.symm (P.augChainComplexXEquiv ℝ (-1) e).1)
      rw [← hcast, augCast_cast, augCast_rfl, LinearEquiv.refl_apply]
      rfl
    rw [hL, P.augStdPairing_augInvariantBoundary_zero (P.augChainComplexXEquiv ℝ 0 w0)
      ⟨augEmptyElem ℝ V, Submodule.mem_top⟩, augStdPairing_comm]
    congr 2
    change (∑ v : V, (augEmptyElem ℝ V) (augEmpty V) •
        augCast ℝ V (rfl : Int.ofNat 0 = (0 : ℤ)) (regBasisElem ℝ (RegularPath.singleton v))) =
      ∑ v : V, (regBasisElem ℝ (RegularPath.singleton v) : RegularPathSpace ℝ V 0)
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [augEmptyElem_apply, one_smul]
    rfl
  rw [hodgeLaplacian_apply]
  have hbd_neg : boundaryMap (P.augmentedChainComplex ℝ) (-1) e = 0 := by
    have : Subsingleton ((P.augmentedChainComplex ℝ).X ((-1 : ℤ) - 1)) :=
      P.subsingleton_augmentedChainComplex_X_of_lt_negOne ℝ (by decide)
    exact Subsingleton.elim _ _
  rw [hbd_neg, map_zero, zero_add, hcob,
    d_chainCast_eq_boundaryMap (C := P.augmentedChainComplex ℝ) hzero.symm h01,
    boundaryMap_apply, chainCast_augmentedChainComplex_eq_augChainCast]
  apply (P.augChainComplexXEquiv ℝ (-1)).injective
  rw [PathComplex.augChainComplexXEquiv_augChainCast]
  have hds : P.augChainComplexXEquiv ℝ ((0 : ℤ) - 1)
        (((P.augmentedChainComplex ℝ).d (0 : ℤ) ((0 : ℤ) - 1)).hom sVert) =
      P.augInvariantBoundary ℝ (0 : ℤ) (P.augChainComplexXEquiv ℝ (0 : ℤ) sVert) :=
    augChainComplex_d_apply P 0 sVert
  rw [hds]
  apply Subtype.ext
  rw [PathComplex.augInvariantCast_coe, PathComplex.augInvariantBoundary_coe]
  have hbd0 : augBoundary ℝ V 0 (P.augChainComplexXEquiv ℝ 0 sVert).1 =
      augmentation ℝ V (∑ v : V, regBasisElem ℝ (RegularPath.singleton v)) :=
    augBoundary_zero_apply _
  rw [hbd0, map_sum]
  simp_rw [augmentation_regBasisElem]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, map_smul]
  change (Fintype.card V : ℝ) • augCast ℝ V h01 (augEmptyElem ℝ V) =
    (Fintype.card V : ℝ) • augEmptyElem ℝ V
  congr 1

/-- Spectral zeta function in degree `-1` of `P.augmentedChainComplex ℝ`:
`ζ_{-1}(s) = |V|^{-s}`. -/
theorem spectralZeta_augmentedChainComplex_negOne {V : Type u} [Fintype V] [Nonempty V]
    (P : PathComplex V) (hP0 : P.allowed 0 = Set.univ) (s : ℝ) :
    spectralZeta (P.augmentedChainComplex ℝ) P.augStdInnerStructure (-1) s =
      (Fintype.card V : ℝ) ^ (-s) := by
  have hcard : Fintype.card (Fin 1) =
      Module.finrank ℝ ((P.augmentedChainComplex ℝ).X (-1)) := by
    rw [Fintype.card_fin, finrank_augmentedChainComplex_X_negOne]
  have hon : Orthonormal ℝ (fun _ : Fin 1 ↦
      (EquippedTerm.ofChain (augNegOneUnit P) :
        EquippedTerm P.augStdInnerStructure (-1))) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Subsingleton.elim i j, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inner_ofChain,
      inner_augNegOneUnit]
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [spectralZeta_eq_finsum_eigenspace,
    show (∑ᶠ μ : ℝ, if 0 < μ then
        (Module.finrank ℝ (laplacianEigenspace (P.augmentedChainComplex ℝ)
          P.augStdInnerStructure (-1) μ) : ℝ) * μ ^ (-s) else 0) =
      ∑ᶠ μ : ℝ, (Module.finrank ℝ (laplacianEigenspace (P.augmentedChainComplex ℝ)
        P.augStdInnerStructure (-1) μ) : ℝ) * (if 0 < μ then μ ^ (-s) else 0) from
      finsum_congr fun μ ↦ by split_ifs <;> ring,
    ← sum_eq_finsum_laplacianEigenspace_of_orthonormal (P.augmentedChainComplex ℝ)
      P.augStdInnerStructure hcard (fun _ : Fin 1 ↦ augNegOneUnit P)
      (fun _ ↦ (Fintype.card V : ℝ)) hon
      (fun _ ↦ hodgeLaplacian_augmentedChainComplex_negOne P hP0 (augNegOneUnit P))]
  simp [hpos]

/-- Derivative at zero of the degree-`-1` spectral zeta function: `ζ_{-1}'(0) = -log |V|`. -/
theorem deriv_spectralZeta_augmentedChainComplex_negOne_zero {V : Type u} [Fintype V] [Nonempty V]
    (P : PathComplex V) (hP0 : P.allowed 0 = Set.univ) :
    deriv (spectralZeta (P.augmentedChainComplex ℝ) P.augStdInnerStructure (-1)) 0 =
      -Real.log (Fintype.card V : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfun : spectralZeta (P.augmentedChainComplex ℝ) P.augStdInnerStructure (-1) =
      fun s : ℝ ↦ (Fintype.card V : ℝ) ^ (-s) :=
    funext (spectralZeta_augmentedChainComplex_negOne P hP0)
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ (Fintype.card V : ℝ) ^ (-s))
      (-Real.log (Fintype.card V : ℝ)) 0 := by
    have h1 := ((Real.hasStrictDerivAt_const_rpow hpos (-(0 : ℝ))).hasDerivAt.comp (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ)))
    refine h1.congr_deriv ?_
    simp
  exact hd.deriv

/-- Comparison of logarithmic reduced and standard path-complex analytic torsion:
`log \widetilde{T}(P) = log T(P) - (1 / 2) * log |V|`. -/
theorem logPathReducedAnalyticTorsion_eq_std_sub {V : Type u} [Fintype V] [Nonempty V]
    (P : PathComplex V) (hP : P.HasBoundedInvariant ℝ) (hP0 : P.allowed 0 = Set.univ) :
    logPathReducedAnalyticTorsion P =
      logPathStdAnalyticTorsion P - (1 / 2 : ℝ) * Real.log (Fintype.card V : ℝ) := by
  obtain ⟨N, hN⟩ := (P.hasBoundedInvariant_iff ℝ).mp hP
  have haug_out : ∀ p : ℤ, p < -1 ∨ (N : ℤ) < p →
      Module.finrank ℝ ((P.augmentedChainComplex ℝ).X p) = 0 := fun p hp ↦ by
    cases p with
    | negSucc k =>
      cases k with
      | zero => exact absurd hp (by omega)
      | succ k' =>
        have := P.subsingleton_augmentedChainComplex_X_of_lt_negOne ℝ (by omega :
          Int.negSucc (k' + 1) < -1)
        exact Module.finrank_zero_of_subsingleton
    | ofNat m =>
      have hm : m > N := by rw [Int.ofNat_eq_natCast] at hp; omega
      have hsub := hN m hm
      have : Subsingleton ((P.augmentedChainComplex ℝ).X (Int.ofNat m)) :=
        (P.augChainComplexXEquiv ℝ (Int.ofNat m)).toEquiv.subsingleton_congr.mpr hsub
      exact Module.finrank_zero_of_subsingleton
  have hstd_out : ∀ p : ℤ, p < -1 ∨ (N : ℤ) < p →
      Module.finrank ℝ ((P.chainComplex ℝ).X p) = 0 := fun p hp ↦ by
    cases p with
    | negSucc k =>
      have := P.subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k)
      exact Module.finrank_zero_of_subsingleton
    | ofNat m =>
      have hm : m > N := by rw [Int.ofNat_eq_natCast] at hp; omega
      have hsub := hN m hm
      have : Subsingleton ((P.chainComplex ℝ).X (Int.ofNat m)) :=
        (P.chainComplexXEquiv ℝ m).toEquiv.subsingleton_congr.mpr hsub
      exact Module.finrank_zero_of_subsingleton
  rw [logPathReducedAnalyticTorsion_def, logPathStdAnalyticTorsion_def,
    logAnalyticTorsion_eq_sum_Icc (P.augmentedChainComplex ℝ) P.augStdInnerStructure
      (-1) N haug_out,
    logAnalyticTorsion_eq_sum_Icc (P.chainComplex ℝ) P.stdInnerStructure (-1) N hstd_out]
  have hsplit1 : Finset.Icc (-1 : ℤ) (N : ℤ) = insert (-1 : ℤ) (Finset.Icc (0 : ℤ) (N : ℤ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : (-1 : ℤ) ∉ Finset.Icc (0 : ℤ) (N : ℤ) := by simp
  have hsplit2 : Finset.Icc (0 : ℤ) (N : ℤ) = insert (0 : ℤ) (Finset.Icc (1 : ℤ) (N : ℤ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot2 : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (N : ℤ) := by simp
  rw [hsplit1, Finset.sum_insert hnot1, Finset.sum_insert hnot1,
    hsplit2, Finset.sum_insert hnot2, Finset.sum_insert hnot2]
  have htail :
      (∑ p ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (-1 : ℝ) ^ p * (p : ℝ) *
          deriv (spectralZeta (P.augmentedChainComplex ℝ) P.augStdInnerStructure p) 0) =
      ∑ p ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (-1 : ℝ) ^ p * (p : ℝ) *
          deriv (spectralZeta (P.chainComplex ℝ) P.stdInnerStructure p) 0 :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [spectralZeta_augmentedChainComplex_eq_of_one_le P (Finset.mem_Icc.mp hp).1]
  have hstd_neg : deriv (spectralZeta (P.chainComplex ℝ) P.stdInnerStructure (-1)) 0 = 0 := by
    refine deriv_spectralZeta_zero_of_finrank_eq_zero (P.chainComplex ℝ) P.stdInnerStructure ?_
    have := P.subsingleton_chainComplex_X_of_lt_zero ℝ (by decide : (-1 : ℤ) < 0)
    exact Module.finrank_zero_of_subsingleton
  rw [htail, deriv_spectralZeta_augmentedChainComplex_negOne_zero P hP0, hstd_neg]
  norm_num
  ring

/-- Multiplicative comparison of standard and reduced path-complex analytic torsion:
`T(P) = √|V| * \widetilde{T}(P)`. -/
theorem pathStdAnalyticTorsion_eq_sqrt_card_mul_reduced {V : Type u} [Fintype V] [Nonempty V]
    (P : PathComplex V) (hP : P.HasBoundedInvariant ℝ) (hP0 : P.allowed 0 = Set.univ) :
    pathStdAnalyticTorsion P =
      Real.sqrt (Fintype.card V : ℝ) * pathReducedAnalyticTorsion P := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : Real.sqrt (Fintype.card V : ℝ) =
      Real.exp ((1 / 2 : ℝ) * Real.log (Fintype.card V : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]
  rw [pathStdAnalyticTorsion_def, pathReducedAnalyticTorsion_def, analyticTorsion_def,
    analyticTorsion_def, ← logPathStdAnalyticTorsion_def, ← logPathReducedAnalyticTorsion_def,
    logPathReducedAnalyticTorsion_eq_std_sub P hP hP0, hsqrt, ← Real.exp_add]
  congr 1
  ring

/-- Digraph specialization of `log \widetilde{T}(G) = log T(G) - (1 / 2) * log |V|`. -/
theorem logPathReducedAnalyticTorsion_digraph_eq_std_sub {V : Type u} [Fintype V] [Nonempty V]
    (G : Digraph V) (hG : G.IsLoopless) (hBdd : (G.pathComplex hG).HasBoundedInvariant ℝ) :
    logPathReducedAnalyticTorsion (G.pathComplex hG) =
      logPathStdAnalyticTorsion (G.pathComplex hG) -
        (1 / 2 : ℝ) * Real.log (Fintype.card V : ℝ) :=
  logPathReducedAnalyticTorsion_eq_std_sub (G.pathComplex hG) hBdd (G.pathComplex_allowed_zero hG)

/-- Digraph specialization of `T(G) = √|V| * \widetilde{T}(G)`. -/
theorem pathStdAnalyticTorsion_digraph_eq_sqrt_card_mul_reduced {V : Type u} [Fintype V]
    [Nonempty V] (G : Digraph V) (hG : G.IsLoopless)
    (hBdd : (G.pathComplex hG).HasBoundedInvariant ℝ) :
    pathStdAnalyticTorsion (G.pathComplex hG) =
      Real.sqrt (Fintype.card V : ℝ) * pathReducedAnalyticTorsion (G.pathComplex hG) :=
  pathStdAnalyticTorsion_eq_sqrt_card_mul_reduced (G.pathComplex hG) hBdd
    (G.pathComplex_allowed_zero hG)

end ReducedVsStandardTorsion

section JoinTorsionTheorems

/-- Reduced logarithmic analytic torsion formula for the join of two bounded path complexes:
`log \widetilde{T}(P_X * P_Y) = -\widetilde{χ}(P_Y) log \widetilde{T}(P_X) -
\widetilde{χ}(P_X) log \widetilde{T}(P_Y)`. -/
theorem logPathReducedAnalyticTorsion_join {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (PX : PathComplex X) (PY : PathComplex Y)
    (hX : PX.HasBoundedInvariant ℝ) (hY : PY.HasBoundedInvariant ℝ) :
    logPathReducedAnalyticTorsion (PX.join PY) =
      -(PY.reducedEulerChar ℝ : ℝ) * logPathReducedAnalyticTorsion PX -
        (PX.reducedEulerChar ℝ : ℝ) * logPathReducedAnalyticTorsion PY := by
  have hmain := logAnalyticTorsion_of_bilinear_eigenpair
    (PX.augmentedChainComplex ℝ) (hasBoundedSupport_augmentedChainComplex hX)
      PX.augStdInnerStructure
    (PY.augmentedChainComplex ℝ) (hasBoundedSupport_augmentedChainComplex hY)
      PY.augStdInnerStructure
    ((PX.join PY).augmentedChainComplex ℝ) (PX.join PY).augStdInnerStructure 1
    (augChainJoin PX PY ℝ)
    (fun {_ _} u₁ v₁ u₂ v₂ ↦ augStdInnerStructure_augChainJoin_eq PX PY _ _ u₁ v₁ u₂ v₂)
    (fun {_ _ _ _} h hi u₁ u₂ v₁ v₂ ↦ by
      rw [chainCast_augmentedChainComplex_eq_augChainCast]
      exact augStdInnerStructure_augChainJoin_of_ne PX PY h hi u₁ u₂ v₁ v₂)
    (hodgeLaplacian_augChainJoin PX PY)
    (finsum_finrank_augmentedChainComplex_join PX PY ℝ)
  rw [logPathReducedAnalyticTorsion_def, logPathReducedAnalyticTorsion_def,
    logPathReducedAnalyticTorsion_def, PathComplex.reducedEulerChar_def,
    PathComplex.reducedEulerChar_def, hmain]
  norm_num
  ring

/-- Digraph specialization of the reduced logarithmic analytic torsion join formula. -/
theorem logPathReducedAnalyticTorsion_digraph_join {X : Type u} {Y : Type v}
    [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (GX : Digraph X) (GY : Digraph Y) (hGX : GX.IsLoopless) (hGY : GY.IsLoopless)
    (hX : (GX.pathComplex hGX).HasBoundedInvariant ℝ)
    (hY : (GY.pathComplex hGY).HasBoundedInvariant ℝ) :
    logPathReducedAnalyticTorsion ((GX.join GY).pathComplex (hGX.join hGY)) =
      -((GY.pathComplex hGY).reducedEulerChar ℝ : ℝ) *
          logPathReducedAnalyticTorsion (GX.pathComplex hGX) -
        ((GX.pathComplex hGX).reducedEulerChar ℝ : ℝ) *
          logPathReducedAnalyticTorsion (GY.pathComplex hGY) := by
  rw [Digraph.pathComplex_join GX GY hGX hGY]
  exact logPathReducedAnalyticTorsion_join (GX.pathComplex hGX) (GY.pathComplex hGY) hX hY

private theorem join_allowed_zero_univ' {X : Type u} {Y : Type v} {PX : PathComplex X}
    {PY : PathComplex Y} (hX0 : PX.allowed 0 = Set.univ) (hY0 : PY.allowed 0 = Set.univ) :
    (PX.join PY).allowed 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun γ ↦ ?_
  rw [PathComplex.mem_join_allowed_iff, RegularPath.eq_singleton γ]
  cases γ.1 0 with
  | inl x =>
    refine Or.inl ⟨RegularPath.singleton x, hX0 ▸ Set.mem_univ _, RegularPath.ext fun _ ↦ ?_⟩
    simp
  | inr y =>
    refine Or.inr (Or.inl ⟨RegularPath.singleton y, hY0 ▸ Set.mem_univ _,
      RegularPath.ext fun _ ↦ ?_⟩)
    simp

/-- Standard logarithmic analytic torsion formula for the join of two bounded path complexes. -/
theorem logPathStdAnalyticTorsion_join {X : Type u} {Y : Type v}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (PX : PathComplex X) (PY : PathComplex Y)
    (hX0 : PX.allowed 0 = Set.univ) (hY0 : PY.allowed 0 = Set.univ)
    (hX : PX.HasBoundedInvariant ℝ) (hY : PY.HasBoundedInvariant ℝ) :
    logPathStdAnalyticTorsion (PX.join PY) =
      -(PY.reducedEulerChar ℝ : ℝ) * logPathStdAnalyticTorsion PX -
        (PX.reducedEulerChar ℝ : ℝ) * logPathStdAnalyticTorsion PY +
        (1 / 2 : ℝ) * Real.log (Fintype.card (X ⊕ Y) : ℝ) +
        ((PY.reducedEulerChar ℝ : ℝ) / 2) * Real.log (Fintype.card X : ℝ) +
        ((PX.reducedEulerChar ℝ : ℝ) / 2) * Real.log (Fintype.card Y : ℝ) := by
  have hXY0 : (PX.join PY).allowed 0 = Set.univ := join_allowed_zero_univ' hX0 hY0
  have hXY : (PX.join PY).HasBoundedInvariant ℝ := hX.join hY
  have h1 := logPathReducedAnalyticTorsion_eq_std_sub (PX.join PY) hXY hXY0
  have h2 := logPathReducedAnalyticTorsion_eq_std_sub PX hX hX0
  have h3 := logPathReducedAnalyticTorsion_eq_std_sub PY hY hY0
  have hjoin := logPathReducedAnalyticTorsion_join PX PY hX hY
  rw [h1, h2, h3] at hjoin
  linarith

/-- Digraph specialization of the standard logarithmic analytic torsion join formula. -/
theorem logPathStdAnalyticTorsion_digraph_join {X : Type u} {Y : Type v}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (GX : Digraph X) (GY : Digraph Y) (hGX : GX.IsLoopless) (hGY : GY.IsLoopless)
    (hX : (GX.pathComplex hGX).HasBoundedInvariant ℝ)
    (hY : (GY.pathComplex hGY).HasBoundedInvariant ℝ) :
    logPathStdAnalyticTorsion ((GX.join GY).pathComplex (hGX.join hGY)) =
      -((GY.pathComplex hGY).reducedEulerChar ℝ : ℝ) *
          logPathStdAnalyticTorsion (GX.pathComplex hGX) -
        ((GX.pathComplex hGX).reducedEulerChar ℝ : ℝ) *
          logPathStdAnalyticTorsion (GY.pathComplex hGY) +
        (1 / 2 : ℝ) * Real.log (Fintype.card (X ⊕ Y) : ℝ) +
        (((GY.pathComplex hGY).reducedEulerChar ℝ : ℝ) / 2) *
          Real.log (Fintype.card X : ℝ) +
        (((GX.pathComplex hGX).reducedEulerChar ℝ : ℝ) / 2) *
          Real.log (Fintype.card Y : ℝ) := by
  rw [Digraph.pathComplex_join GX GY hGX hGY]
  exact logPathStdAnalyticTorsion_join (GX.pathComplex hGX) (GY.pathComplex hGY)
    (GX.pathComplex_allowed_zero hGX) (GY.pathComplex_allowed_zero hGY) hX hY

end JoinTorsionTheorems

section IteratedJoinTorsion

/-- Every iterated join power `joinPow P n` preserves bounded `∂`-invariant chains over `ℝ`. -/
theorem hasBoundedInvariant_joinPow {X : Type u} {P : PathComplex X}
    (hP : P.HasBoundedInvariant ℝ) : ∀ n : ℕ, (joinPow P n).HasBoundedInvariant ℝ
  | 0 => by rw [joinPow_zero]; exact hasBoundedInvariant_pointPathComplex ℝ
  | 1 => by rw [joinPow_one]; exact hP
  | n + 2 => by
    rw [joinPow_succ_succ]
    exact (hasBoundedInvariant_joinPow hP (n + 1)).join hP

/-- Reduced Euler characteristic of an iterated join power:
`-\widetilde{χ}(P^{* n}) = (-\widetilde{χ}(P))^n` for all `n ≥ 1`. -/
theorem reducedEulerChar_joinPow {X : Type u} [Finite X] (P : PathComplex X)
    (hP : P.HasBoundedInvariant ℝ) {n : ℕ} (hn : 1 ≤ n) :
    -(joinPow P n).reducedEulerChar ℝ = (-(P.reducedEulerChar ℝ)) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => exact absurd hn (by decide)
  | one =>
    rw [joinPow_one, pow_one]
    rfl
  | more k _ ih =>
    rw [joinPow_succ_succ]
    let Q : PathComplex (iterJoinVertex X (k + 1) ⊕ X) := (joinPow P (k + 1)).join P
    change -Q.reducedEulerChar ℝ = (-(P.reducedEulerChar ℝ)) ^ (k + 2)
    have hstep := PathComplex.reducedEulerChar_join (joinPow P (k + 1)) P ℝ
      (hasBoundedInvariant_joinPow hP (k + 1)) hP
    rw [show Q.reducedEulerChar ℝ = -(joinPow P (k + 1)).reducedEulerChar ℝ *
        P.reducedEulerChar ℝ by simpa [Q] using hstep,
      pow_succ, ← ih (by omega)]
    ring

/-- Reduced logarithmic analytic torsion of an iterated join power:
`log \widetilde{T}(P^{* n}) = n (-\widetilde{χ}(P))^{n - 1} log \widetilde{T}(P)` for `n ≥ 1`. -/
theorem logPathReducedAnalyticTorsion_joinPow {X : Type u} [Finite X] (P : PathComplex X)
    (hP : P.HasBoundedInvariant ℝ) {n : ℕ} (hn : 1 ≤ n) :
    logPathReducedAnalyticTorsion (joinPow P n) =
      (n : ℝ) * (-(P.reducedEulerChar ℝ : ℝ)) ^ (n - 1) * logPathReducedAnalyticTorsion P := by
  induction n using Nat.twoStepInduction with
  | zero => exact absurd hn (by decide)
  | one =>
    rw [joinPow_one]
    simp only [Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul]
    rfl
  | more k _ ih =>
    rw [joinPow_succ_succ]
    let Q : PathComplex (iterJoinVertex X (k + 1) ⊕ X) := (joinPow P (k + 1)).join P
    change logPathReducedAnalyticTorsion Q = _
    have hstep := logPathReducedAnalyticTorsion_join (joinPow P (k + 1)) P
      (hasBoundedInvariant_joinPow hP (k + 1)) hP
    have hchi : -((joinPow P (k + 1)).reducedEulerChar ℝ : ℝ) =
        (-(P.reducedEulerChar ℝ : ℝ)) ^ (k + 1) := by
      have hc := congrArg (Int.cast : ℤ → ℝ) (reducedEulerChar_joinPow P hP (n := k + 1) (by omega))
      simpa using hc
    have hsub : k + 2 - 1 = k + 1 := by omega
    have hsub' : k + 1 - 1 = k := by omega
    rw [show logPathReducedAnalyticTorsion Q =
        -(P.reducedEulerChar ℝ : ℝ) * logPathReducedAnalyticTorsion (joinPow P (k + 1)) -
          ((joinPow P (k + 1)).reducedEulerChar ℝ : ℝ) * logPathReducedAnalyticTorsion P from hstep,
      ih (by omega), hsub, hsub', sub_eq_add_neg, ← neg_mul, hchi, pow_succ]
    push_cast
    ring

/-- Standard logarithmic analytic torsion of an iterated join power for `n ≥ 1`. -/
theorem logPathStdAnalyticTorsion_joinPow {X : Type u} [Fintype X] [Nonempty X]
    (P : PathComplex X) (hP0 : P.allowed 0 = Set.univ) (hP : P.HasBoundedInvariant ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    logPathStdAnalyticTorsion (joinPow P n) =
      (n : ℝ) * (1 - ((P.chainComplex ℝ).eulerChar : ℝ)) ^ (n - 1) *
          logPathStdAnalyticTorsion P -
        (1 / 2 : ℝ) * (n : ℝ) * (1 - ((P.chainComplex ℝ).eulerChar : ℝ)) ^ (n - 1) *
          Real.log (Fintype.card X : ℝ) +
        (1 / 2 : ℝ) * Real.log ((n : ℝ) * (Fintype.card X : ℝ)) := by
  have h1 := logPathReducedAnalyticTorsion_eq_std_sub (joinPow P n)
    (hasBoundedInvariant_joinPow hP n) (joinPow_allowed_zero_univ hP0 hn)
  have h2 := logPathReducedAnalyticTorsion_eq_std_sub P hP hP0
  have h3 := logPathReducedAnalyticTorsion_joinPow P hP hn
  have hcard : (Fintype.card (iterJoinVertex X n) : ℝ) = (n : ℝ) * (Fintype.card X : ℝ) := by
    rw [card_iterJoinVertex n hn, Nat.cast_mul]
  have hchi : -(P.reducedEulerChar ℝ : ℝ) = 1 - ((P.chainComplex ℝ).eulerChar : ℝ) := by
    have hc := congrArg (Int.cast : ℤ → ℝ) (P.reducedEulerChar_eq_eulerChar_sub_one ℝ hP)
    push_cast at hc
    linarith
  rw [hcard] at h1
  rw [hchi, h2] at h3
  linarith

/-- Specialization of the iterated join-power torsion formula when `χ(P) = 0`. -/
theorem logPathStdAnalyticTorsion_joinPow_of_eulerChar_eq_zero {X : Type u} [Fintype X]
    [Nonempty X] (P : PathComplex X) (hP0 : P.allowed 0 = Set.univ)
    (hP : P.HasBoundedInvariant ℝ) (hχ : (P.chainComplex ℝ).eulerChar = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    logPathStdAnalyticTorsion (joinPow P n) =
      (n : ℝ) * logPathStdAnalyticTorsion P -
        (((n : ℝ) - 1) / 2) * Real.log (Fintype.card X : ℝ) +
        (1 / 2 : ℝ) * Real.log (n : ℝ) := by
  rw [logPathStdAnalyticTorsion_joinPow P hP0 hP hn, hχ]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX0 : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Real.log_mul hn0 hX0]
  norm_num
  ring

/-- Specialization of the iterated join-power torsion formula when `χ(P) = 1` and `n ≥ 2`:
`T(P^{* n}) = √(n |X|)`. -/
theorem pathStdAnalyticTorsion_joinPow_of_eulerChar_eq_one {X : Type u} [Fintype X]
    [Nonempty X] (P : PathComplex X) (hP0 : P.allowed 0 = Set.univ)
    (hP : P.HasBoundedInvariant ℝ) (hχ : (P.chainComplex ℝ).eulerChar = 1)
    {n : ℕ} (hn : 2 ≤ n) :
    pathStdAnalyticTorsion (joinPow P n) =
      Real.sqrt ((n : ℝ) * (Fintype.card X : ℝ)) := by
  have hlog := logPathStdAnalyticTorsion_joinPow P hP0 hP (by omega : 1 ≤ n)
  rw [hχ, Int.cast_one, sub_self, zero_pow (by omega : n - 1 ≠ 0)] at hlog
  simp only [mul_zero, zero_mul, sub_zero, zero_add] at hlog
  have hpos : 0 < (n : ℝ) * (Fintype.card X : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [pathStdAnalyticTorsion_def, analyticTorsion_def, ← logPathStdAnalyticTorsion_def, hlog,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]

/-- Specialization of the iterated join-power torsion formula when `χ(P) = 2`. -/
theorem logPathStdAnalyticTorsion_joinPow_of_eulerChar_eq_two {X : Type u} [Fintype X]
    [Nonempty X] (P : PathComplex X) (hP0 : P.allowed 0 = Set.univ)
    (hP : P.HasBoundedInvariant ℝ) (hχ : (P.chainComplex ℝ).eulerChar = 2)
    {n : ℕ} (hn : 1 ≤ n) :
    logPathStdAnalyticTorsion (joinPow P n) =
      (n : ℝ) * (-1 : ℝ) ^ (n - 1) * logPathStdAnalyticTorsion P +
        ((1 + (n : ℝ) * (-1 : ℝ) ^ n) / 2) * Real.log (Fintype.card X : ℝ) +
        (1 / 2 : ℝ) * Real.log (n : ℝ) := by
  rw [logPathStdAnalyticTorsion_joinPow P hP0 hP hn, hχ]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX0 : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
    have hsplit : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  rw [Real.log_mul hn0 hX0, hpow]
  norm_num
  ring

/-- Digraph specialization of the reduced logarithmic analytic torsion formula for `G^{* n}`. -/
theorem logPathReducedAnalyticTorsion_digraphJoinPow {X : Type u} [Finite X] [Nonempty X]
    (G : Digraph X) (hG : G.IsLoopless) (hBdd : (G.pathComplex hG).HasBoundedInvariant ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    logPathReducedAnalyticTorsion ((digraphJoinPow G n).pathComplex
        (digraphJoinPow_isLoopless hG n)) =
      (n : ℝ) * (-((G.pathComplex hG).reducedEulerChar ℝ : ℝ)) ^ (n - 1) *
        logPathReducedAnalyticTorsion (G.pathComplex hG) := by
  rw [digraphJoinPow_pathComplex hG hn]
  exact logPathReducedAnalyticTorsion_joinPow (G.pathComplex hG) hBdd hn

/-- Digraph specialization of the standard logarithmic analytic torsion formula for `G^{* n}`. -/
theorem logPathStdAnalyticTorsion_digraphJoinPow {X : Type u} [Fintype X] [Nonempty X]
    (G : Digraph X) (hG : G.IsLoopless) (hBdd : (G.pathComplex hG).HasBoundedInvariant ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    logPathStdAnalyticTorsion ((digraphJoinPow G n).pathComplex
        (digraphJoinPow_isLoopless hG n)) =
      (n : ℝ) * (1 - (((G.pathComplex hG).chainComplex ℝ).eulerChar : ℝ)) ^ (n - 1) *
          logPathStdAnalyticTorsion (G.pathComplex hG) -
        (1 / 2 : ℝ) * (n : ℝ) *
          (1 - (((G.pathComplex hG).chainComplex ℝ).eulerChar : ℝ)) ^ (n - 1) *
          Real.log (Fintype.card X : ℝ) +
        (1 / 2 : ℝ) * Real.log ((n : ℝ) * (Fintype.card X : ℝ)) := by
  rw [digraphJoinPow_pathComplex hG hn]
  exact logPathStdAnalyticTorsion_joinPow (G.pathComplex hG) (G.pathComplex_allowed_zero hG)
    hBdd hn

/-- Digraph specialization of the iterated join-power formula when `χ(G) = 0`. -/
theorem logPathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_zero {X : Type u} [Fintype X]
    [Nonempty X] (G : Digraph X) (hG : G.IsLoopless)
    (hBdd : (G.pathComplex hG).HasBoundedInvariant ℝ)
    (hχ : ((G.pathComplex hG).chainComplex ℝ).eulerChar = 0) {n : ℕ} (hn : 1 ≤ n) :
    logPathStdAnalyticTorsion ((digraphJoinPow G n).pathComplex
        (digraphJoinPow_isLoopless hG n)) =
      (n : ℝ) * logPathStdAnalyticTorsion (G.pathComplex hG) -
        (((n : ℝ) - 1) / 2) * Real.log (Fintype.card X : ℝ) +
        (1 / 2 : ℝ) * Real.log (n : ℝ) := by
  rw [digraphJoinPow_pathComplex hG hn]
  exact logPathStdAnalyticTorsion_joinPow_of_eulerChar_eq_zero (G.pathComplex hG)
    (G.pathComplex_allowed_zero hG) hBdd hχ hn

/-- Digraph specialization of the iterated join-power formula when `χ(G) = 1` and `n ≥ 2`. -/
theorem pathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_one {X : Type u} [Fintype X]
    [Nonempty X] (G : Digraph X) (hG : G.IsLoopless)
    (hBdd : (G.pathComplex hG).HasBoundedInvariant ℝ)
    (hχ : ((G.pathComplex hG).chainComplex ℝ).eulerChar = 1) {n : ℕ} (hn : 2 ≤ n) :
    pathStdAnalyticTorsion ((digraphJoinPow G n).pathComplex
        (digraphJoinPow_isLoopless hG n)) =
      Real.sqrt ((n : ℝ) * (Fintype.card X : ℝ)) := by
  rw [digraphJoinPow_pathComplex hG (by omega)]
  exact pathStdAnalyticTorsion_joinPow_of_eulerChar_eq_one (G.pathComplex hG)
    (G.pathComplex_allowed_zero hG) hBdd hχ hn

/-- Digraph specialization of the iterated join-power formula when `χ(G) = 2`. -/
theorem logPathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_two {X : Type u} [Fintype X]
    [Nonempty X] (G : Digraph X) (hG : G.IsLoopless)
    (hBdd : (G.pathComplex hG).HasBoundedInvariant ℝ)
    (hχ : ((G.pathComplex hG).chainComplex ℝ).eulerChar = 2) {n : ℕ} (hn : 1 ≤ n) :
    logPathStdAnalyticTorsion ((digraphJoinPow G n).pathComplex
        (digraphJoinPow_isLoopless hG n)) =
      (n : ℝ) * (-1 : ℝ) ^ (n - 1) * logPathStdAnalyticTorsion (G.pathComplex hG) +
        ((1 + (n : ℝ) * (-1 : ℝ) ^ n) / 2) * Real.log (Fintype.card X : ℝ) +
        (1 / 2 : ℝ) * Real.log (n : ℝ) := by
  rw [digraphJoinPow_pathComplex hG hn]
  exact logPathStdAnalyticTorsion_joinPow_of_eulerChar_eq_two (G.pathComplex hG)
    (G.pathComplex_allowed_zero hG) hBdd hχ hn

end IteratedJoinTorsion

end

end Papers.arxiv_2012_07302

end
