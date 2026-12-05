module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó, "Domain
   Theory in Constructive and Predicative Univalent Foundations", arXiv:2008.01422 (v4),
   https://arxiv.org/abs/2008.01422. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_01422.Foundations
public import Papers.arxiv_2008_01422.Basic
public import Papers.arxiv_2008_01422.Lifting
public import Papers.arxiv_2008_01422.Bilimit
public import Papers.arxiv_2008_01422.WayBelow
public import Papers.arxiv_2008_01422.ScottDInfty
public import Papers.arxiv_2008_01422.Algebraic

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Algebraicity of Scott's `D_∞` Model

This module formalizes Example 60 and its complete proof
from Sections 6.3 and 6.4 of Tom de Jong and Martín Hötzel
Escardó, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2008.01422v4`):

- Finite joins (`binJoin`, `finJoin`) of compact elements in any `U_0`-sup-lattice are compact
  (`binJoin_isCompact`, `finJoin_isCompact`), and every `U_0`-indexed join equals the directed
  supremum of its finite subjoins (`FinJoinIdx`, `finJoinClosure`, `isDirected_finJoinClosure`,
  `isSup_finJoinClosure`, `finJoinClosure_isCompact`).
- Continuous step functions `a ⇒ b` on `expDCPO D D` (`stepFunVal`, `stepFun_isContinuous`,
  `stepFun`), the adjunction characterization `(a ⇒ b) ≤ f ≃ β b ≤ f (β a)` (`stepFun_le_iff`),
  compactness of step functions (`stepFun_isCompact`), decomposition of every continuous endomap
  as the join of step functions below it (`StepBelowIdx`, `exp_eq_join_stepFun`), and the induced
  compact basis of finite joins of step functions on `expDCPO D D` (`expCompactBasis`).
- Induction along the general Scott self-exponentiation tower `scottTowerObj D₀` for any locally
  small `U_0`-sup-lattice `D₀ : DCPO.{0, 1, 1}` with a compact basis, without assuming
  `TypePropExt` (`scottTowerSupLattice`, `scottTowerLocallySmallAndBasis`,
  `scottTowerLocallySmall`, `scottTowerCompactBasis`).
- Preservation of compact elements under embeddings of embedding-projection pairs
  (`epPair_emb_preserves_compact`), local smallness (`scottDInfty_isLocallySmall`), explicit
  compact basis (`scottDInfty_compactBasis`), and algebraicity (`scottDInfty_isAlgebraic`) of the
  bilimit `scottDInfty D₀ h₀`, again without assuming `TypePropExt`.
- Specialization to Scott's model `scottModel hpe` built from $\mathcal{L}_{\mathcal{U}_0}(1)$
  under `TypePropExt.{0}` (`scottModel_isLocallySmall`, `scottModel_compactBasis`,
  `scottModel_isAlgebraic`), together with unconditional local smallness
  (`propScottModel_isLocallySmall`, without `TypePropExt`) and algebraicity under
  `TypePropExt.{0}` (`propScottModel_compactBasis`, `propScottModel_isAlgebraic`) for
  `propScottModel`.

All declarations in this module are proved constructively under standard Lean axioms (`propext`
and `Quot.sound`, without `Classical.choice`), verified via `@[constructive_zf]`.

## Main declarations

* `binJoin`, `le_binJoin_left`, `le_binJoin_right`, `binJoin_le`, `binJoin_isCompact`,
  `finJoin`, `le_finJoin`, `finJoin_le`, `finJoin_zero`, `finJoin_succ`, `finJoin_isCompact`.
* `FinJoinIdx`, `finJoinClosure`, `isDirected_finJoinClosure`, `isSup_finJoinClosure`,
  `finJoinClosure_isCompact`.
* `stepFunVal`, `stepFunVal_isMonotone`, `stepFun_isContinuous`, `stepFun`, `stepFun_le_iff`,
  `stepFun_isCompact`, `StepBelowIdx`, `exp_eq_join_stepFun`, `expGeneratingFamily`,
  `expCompactBasis`.
* `scottTowerSupLattice`, `scottTowerLocallySmallAndBasis`, `scottTowerLocallySmall`,
  `scottTowerCompactBasis`.
* `epPair_emb_preserves_compact`, `scottDInftyBasisCarrier`, `scottDInftyBasisMap`,
  `scottDInftyBasisMap_isCompact`, `scottDInfty_isLocallySmall`, `scottDInftyGeneratingFamily`,
  `scottDInfty_compactBasis`, `scottDInfty_isAlgebraic`.
* `scottModel_isLocallySmall`, `scottModel_compactBasis`, `scottModel_isAlgebraic`.
* `propScottModel_isLocallySmall`, `propScottModel_compactBasis`, `propScottModel_isAlgebraic`.

## Source correspondence

`arxiv.tex` (`arXiv:2008.01422v4`):
- Section 6.3 (Example 60, lines 1588–1597): `scottModel_isAlgebraic`.
- Section 6.4 (proof of Example 60, lines 1980–2115):
  - Lines 1983–2001: `binJoin`, `binJoin_isCompact`, `finJoin`, `finJoin_isCompact`, `FinJoinIdx`,
    `finJoinClosure`, `isDirected_finJoinClosure`, `isSup_finJoinClosure`,
    `finJoinClosure_isCompact`.
  - Lines 2002–2071: `stepFunVal`, `stepFun`, `stepFun_le_iff` (Eq. `(†)`),
    `stepFun_isCompact`, `exp_eq_join_stepFun`, `expCompactBasis`, `scottTowerSupLattice`,
    `scottTowerLocallySmallAndBasis`.
  - Lines 2075–2115: `epPair_emb_preserves_compact`, `scottDInfty_isLocallySmall`,
    `scottDInfty_compactBasis`, `scottDInfty_isAlgebraic`.

## Formalization notes

Minor typographical slips in the proof prose of Example 60 at `arxiv.tex` lines 1990 and 2067 write
`Fin k → D_n` and `Fin k → D_m × D_m` where the `U_0`-small index types `Fin k → I` and
`Fin k → B_m × B_m` are required; similarly line 2011 writes `B_{m+1} ≡ B_m^{B_m}` for
`D_{m+1} ≡ D_m^{D_m}` and line 2063 writes `b_m(b')` for `β_m(b')`; the surrounding definitions
uniquely determine the well-typed small constructions formalized here.
-/

public section

namespace Papers.arxiv_2008_01422

universe u u' v t t'

/-! ### Finite joins of compact elements and directed closure of a `U_0`-sup-lattice -/

/-- Binary join `a ∨ b` in a `U_0`-sup-lattice, computed as a `Bool`-indexed join. -/
@[constructive_zf]
def binJoin {D : DCPO.{0, u, t}} (hL : IsSupLattice D) (a b : D.carrier) : D.carrier :=
  hL.join (fun x : Bool ↦ if x then b else a)

/-- The left argument lies below the binary join. -/
@[constructive_zf]
def le_binJoin_left {D : DCPO.{0, u, t}} (hL : IsSupLattice D) (a b : D.carrier) :
    D.le a (binJoin hL a b) :=
  (hL.isSup_join (fun x : Bool ↦ if x then b else a)).isUB.ub false

/-- The right argument lies below the binary join. -/
@[constructive_zf]
def le_binJoin_right {D : DCPO.{0, u, t}} (hL : IsSupLattice D) (a b : D.carrier) :
    D.le b (binJoin hL a b) :=
  (hL.isSup_join (fun x : Bool ↦ if x then b else a)).isUB.ub true

/-- Least upper bound property for binary joins. -/
@[constructive_zf]
def binJoin_le {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {a b c : D.carrier}
    (ha : D.le a c) (hb : D.le b c) : D.le (binJoin hL a b) c :=
  (hL.isSup_join (fun x : Bool ↦ if x then b else a)).least c
    ⟨fun x ↦ match x with | false => ha | true => hb⟩

/-- The binary join of two compact elements in a `U_0`-sup-lattice is compact. -/
@[constructive_zf]
def binJoin_isCompact {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {a b : D.carrier}
    (ha : IsCompact a) (hb : IsCompact b) : IsCompact (binJoin hL a b) where
  below_dir γ hγ hle :=
    have ha_le : D.le a (D.sup γ hγ) := D.le_trans (le_binJoin_left hL a b) hle
    have hb_le : D.le b (D.sup γ hγ) := D.le_trans (le_binJoin_right hL a b) hle
    truncRecSubsingleton (ha.below_dir γ hγ ha_le) fun ⟨ja, hja⟩ ↦
      truncRecSubsingleton (hb.below_dir γ hγ hb_le) fun ⟨jb, hjb⟩ ↦
        truncMap (fun ⟨k, hjak, hjbk⟩ ↦
          ⟨k, binJoin_le hL (D.le_trans hja hjak) (D.le_trans hjb hjbk)⟩)
          (hγ.dir ja jb)

/-- Finite join of a `Fin k`-indexed family in a `U_0`-sup-lattice. -/
@[constructive_zf]
def finJoin {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {k : ℕ} (f : Fin k → D.carrier) :
    D.carrier :=
  hL.join f

/-- Every entry of a `Fin k`-indexed family lies below its finite join. -/
@[constructive_zf]
def le_finJoin {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {k : ℕ} (f : Fin k → D.carrier)
    (i : Fin k) : D.le (f i) (finJoin hL f) :=
  (hL.isSup_join f).isUB.ub i

/-- Least upper bound property for finite joins. -/
@[constructive_zf]
def finJoin_le {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {k : ℕ} (f : Fin k → D.carrier)
    {c : D.carrier} (hc : ∀ i : Fin k, D.le (f i) c) : D.le (finJoin hL f) c :=
  (hL.isSup_join f).least c ⟨hc⟩

/-- The empty finite join equals the least element of the sup-lattice. -/
@[constructive_zf]
theorem finJoin_zero {D : DCPO.{0, u, t}} (hL : IsSupLattice D) (f : Fin 0 → D.carrier) :
    finJoin hL f = hL.toIsPointed.bot :=
  D.le_antisymm (finJoin_le hL f fun i ↦ Fin.elim0 i) (hL.toIsPointed.bot_le _)

/-- Step decomposition of a `(k + 1)`-ary finite join into a `k`-ary join and the last entry. -/
@[constructive_zf]
theorem finJoin_succ {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {k : ℕ}
    (f : Fin (k + 1) → D.carrier) :
    finJoin hL f =
      binJoin hL (finJoin hL (fun i : Fin k ↦ f i.castSucc)) (f (Fin.last k)) :=
  D.le_antisymm
    (finJoin_le hL f (Fin.lastCases
      (le_binJoin_right hL _ _)
      (fun i ↦ D.le_trans (le_finJoin hL (fun j : Fin k ↦ f j.castSucc) i)
        (le_binJoin_left hL _ _))))
    (binJoin_le hL
      (finJoin_le hL (fun i : Fin k ↦ f i.castSucc) fun i ↦ le_finJoin hL f i.castSucc)
      (le_finJoin hL f (Fin.last k)))

/-- Every finite join of compact elements in a `U_0`-sup-lattice is compact. -/
@[constructive_zf]
def finJoin_isCompact {D : DCPO.{0, u, t}} (hL : IsSupLattice D) :
    ∀ {k : ℕ} (f : Fin k → D.carrier), (∀ i : Fin k, IsCompact (f i)) → IsCompact (finJoin hL f)
  | 0, f, _ =>
    (finJoin_zero hL f).symm ▸ bot_isCompact hL.toIsPointed
  | k + 1, f, hf =>
    (finJoin_succ hL f).symm ▸
      binJoin_isCompact hL
        (finJoin_isCompact hL (fun i : Fin k ↦ f i.castSucc) fun i ↦ hf i.castSucc)
        (hf (Fin.last k))

/-- Small index type `Σ k : ℕ, Fin k → I` of finite tuples from `I : Type 0`. -/
@[expose, constructive_zf] def FinJoinIdx (I : Type 0) : Type 0 :=
  Σ k : ℕ, Fin k → I

/-- Concatenation of two finite tuples `f₁ : Fin k₁ → I` and `f₂ : Fin k₂ → I`. -/
@[constructive_zf]
private def finAppend {I : Type 0} {k₁ k₂ : ℕ} (f₁ : Fin k₁ → I) (f₂ : Fin k₂ → I) :
    Fin (k₁ + k₂) → I :=
  fun i ↦
    if h : i.val < k₁ then f₁ ⟨i.val, h⟩
    else f₂ ⟨i.val - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩

/-- Left indexing identity for `finAppend`. -/
@[constructive_zf]
private theorem finAppend_left {I : Type 0} {k₁ k₂ : ℕ} (f₁ : Fin k₁ → I) (f₂ : Fin k₂ → I)
    (i : Fin k₁) :
    finAppend f₁ f₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k₁ k₂)⟩ = f₁ i := by
  unfold finAppend
  split_ifs with h
  · rfl
  · exact False.elim (h i.isLt)

/-- Right indexing identity for `finAppend`. -/
@[constructive_zf]
private theorem finAppend_right {I : Type 0} {k₁ k₂ : ℕ} (f₁ : Fin k₁ → I) (f₂ : Fin k₂ → I)
    (i : Fin k₂) :
    finAppend f₁ f₂ ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩ = f₂ i := by
  unfold finAppend
  split_ifs with h
  · exact False.elim (Nat.not_lt_of_le (Nat.le_add_right k₁ i.val) h)
  · congr 1
    exact Fin.ext (Nat.add_sub_cancel_left k₁ i.val)

/-- Directed finite-join closure of a `Type 0`-indexed family `α : I → D.carrier`. -/
@[constructive_zf]
def finJoinClosure {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {I : Type 0}
    (α : I → D.carrier) : FinJoinIdx I → D.carrier :=
  fun ⟨_, f⟩ ↦ finJoin hL (α ∘ f)

/-- Evaluation formula for `finJoinClosure`. -/
@[simp, constructive_zf]
theorem finJoinClosure_apply {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {I : Type 0}
    (α : I → D.carrier) (k : ℕ) (f : Fin k → I) :
    finJoinClosure hL α ⟨k, f⟩ = finJoin hL (α ∘ f) := by
  rfl

/-- The finite-join closure of any `Type 0`-indexed family in a `U_0`-sup-lattice is directed. -/
@[constructive_zf]
def isDirected_finJoinClosure {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {I : Type 0}
    (α : I → D.carrier) : IsDirected (P := D.toPoset) (finJoinClosure hL α) where
  inhabited := Trunc.mk ⟨0, Fin.elim0⟩
  dir := fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ ↦
    Trunc.mk ⟨⟨k₁ + k₂, finAppend f₁ f₂⟩,
      finJoin_le hL (α ∘ f₁) fun i ↦ by
        let j : Fin (k₁ + k₂) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k₁ k₂)⟩
        have hj : (α ∘ finAppend f₁ f₂) j = (α ∘ f₁) i := congrArg α (finAppend_left f₁ f₂ i)
        exact hj ▸ le_finJoin hL (α ∘ finAppend f₁ f₂) j,
      finJoin_le hL (α ∘ f₂) fun i ↦ by
        let j : Fin (k₁ + k₂) := ⟨k₁ + i.val, Nat.add_lt_add_left i.isLt k₁⟩
        have hj : (α ∘ finAppend f₁ f₂) j = (α ∘ f₂) i := congrArg α (finAppend_right f₁ f₂ i)
        exact hj ▸ le_finJoin hL (α ∘ finAppend f₁ f₂) j⟩

/-- Every `Type 0`-indexed join in a `U_0`-sup-lattice is the supremum of its finite-join
closure. -/
@[constructive_zf]
def isSup_finJoinClosure {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {I : Type 0}
    (α : I → D.carrier) : IsSup (P := D.toPoset) (finJoinClosure hL α) (hL.join α) where
  isUB := ⟨fun ⟨_, f⟩ ↦
    finJoin_le hL (α ∘ f) fun i ↦ (hL.isSup_join α).isUB.ub (f i)⟩
  least u hu :=
    (hL.isSup_join α).least u ⟨fun i ↦
      D.le_trans
        (le_finJoin hL (α ∘ fun _ : Fin 1 ↦ i) ⟨0, Nat.zero_lt_one⟩)
        (hu.ub ⟨1, fun _ ↦ i⟩)⟩

/-- Equality between an arbitrary `Type 0`-indexed join and the directed supremum of its finite
subjoins. -/
@[constructive_zf]
theorem join_eq_sup_finJoinClosure {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {I : Type 0}
    (α : I → D.carrier) :
    hL.join α = D.sup (finJoinClosure hL α) (isDirected_finJoinClosure hL α) :=
  (D.sup_eq_of_isSup (isDirected_finJoinClosure hL α) (isSup_finJoinClosure hL α)).symm

/-- If every term of `α` is compact, then every term of `finJoinClosure hL α` is compact. -/
@[constructive_zf]
def finJoinClosure_isCompact {D : DCPO.{0, u, t}} (hL : IsSupLattice D) {I : Type 0}
    (α : I → D.carrier) (hα : ∀ i : I, IsCompact (α i)) (p : FinJoinIdx I) :
    IsCompact (finJoinClosure hL α p) :=
  finJoin_isCompact hL (α ∘ p.2) fun i ↦ hα (p.2 i)

/-! ### Step functions and compact bases on exponential dcpos `expDCPO D D` -/

/-- Underlying value of the step function `a ⇒ b` at `x : D.carrier`, defined as the join of
`β b` over the small order type `hls.leSmall (β a) x`. -/
@[constructive_zf]
def stepFunVal {D : DCPO.{v, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) (a b : β.toBasis.carrier) (x : D.carrier) : D.carrier :=
  hL.join (fun (_ : hls.leSmall (β.toBasis.fn a) x) ↦ β.toBasis.fn b)

/-- Lower bound for `stepFunVal` when `β a ≤ x`. -/
@[constructive_zf]
def le_stepFunVal_of_le {D : DCPO.{v, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) (a b : β.toBasis.carrier) {x : D.carrier}
    (hax : D.le (β.toBasis.fn a) x) : D.le (β.toBasis.fn b) (stepFunVal hL hls β a b x) :=
  (hL.isSup_join (fun (_ : hls.leSmall (β.toBasis.fn a) x) ↦ β.toBasis.fn b)).isUB.ub
    ((hls.leSmall_equiv (β.toBasis.fn a) x).symm hax)

/-- Upper bound criterion for `stepFunVal`. -/
@[constructive_zf]
def stepFunVal_le_of_imp {D : DCPO.{v, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) (a b : β.toBasis.carrier) {x y : D.carrier}
    (h : D.le (β.toBasis.fn a) x → D.le (β.toBasis.fn b) y) :
    D.le (stepFunVal hL hls β a b x) y :=
  (hL.isSup_join (fun (_ : hls.leSmall (β.toBasis.fn a) x) ↦ β.toBasis.fn b)).least y
    ⟨fun hax ↦ h (hls.leSmall_equiv (β.toBasis.fn a) x hax)⟩

/-- Monotonicity of `stepFunVal`. -/
@[constructive_zf]
def stepFunVal_isMonotone {D : DCPO.{v, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) (a b : β.toBasis.carrier) :
    IsMonotone (P := D.toPoset) (Q := D.toPoset) (stepFunVal hL hls β a b) where
  mono {_ _} hxy :=
    stepFunVal_le_of_imp hL hls β a b fun hax ↦
      le_stepFunVal_of_le hL hls β a b (D.le_trans hax hxy)

/-- Scott continuity of `stepFunVal`, using compactness of `β a`. -/
@[constructive_zf]
def stepFun_isContinuous {D : DCPO.{v, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) (a b : β.toBasis.carrier) :
    IsContinuous (D := D) (E := D) (stepFunVal hL hls β a b) :=
  isContinuous_of_monotone (stepFunVal_isMonotone hL hls β a b) fun γ hγ ↦
    stepFunVal_le_of_imp hL hls β a b fun hsup ↦
      truncRecSubsingleton ((β.compact a).below_dir γ hγ hsup) fun ⟨i, hai⟩ ↦
        D.le_trans
          (le_stepFunVal_of_le hL hls β a b hai)
          (D.le_sup (stepFunVal hL hls β a b ∘ γ)
            ((stepFunVal_isMonotone hL hls β a b).preservesDirected hγ) i)

/-- The continuous step function `a ⇒ b` as an element of `expDCPO D D`. -/
@[constructive_zf]
def stepFun {D : DCPO.{v, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) (a b : β.toBasis.carrier) : (expDCPO D D).carrier where
  toFun := stepFunVal hL hls β a b
  continuous := stepFun_isContinuous hL hls β a b

/-- Evaluation formula for `stepFun`. -/
@[simp, constructive_zf]
theorem stepFun_apply {D : DCPO.{v, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) (a b : β.toBasis.carrier) (x : D.carrier) :
    (stepFun hL hls β a b).toFun x = stepFunVal hL hls β a b x := by
  rfl

/-- Characterization of when a step function lies below a continuous map:
`(a ⇒ b) ≤ f` if and only if `β b ≤ f (β a)`. -/
@[constructive_zf]
def stepFun_le_iff {D : DCPO.{v, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) (a b : β.toBasis.carrier) (f : (expDCPO D D).carrier) :
    (expDCPO D D).le (stepFun hL hls β a b) f ≃
      D.le (β.toBasis.fn b) (f.toFun (β.toBasis.fn a)) :=
  equivOfSubsingleton
    (fun h ↦
      D.le_trans
        (le_stepFunVal_of_le hL hls β a b (D.le_refl (β.toBasis.fn a)))
        (h.le_at (β.toBasis.fn a)))
    (fun h ↦ ⟨fun _ ↦
      stepFunVal_le_of_imp hL hls β a b fun hax ↦ D.le_trans h (f.mono.mono hax)⟩)

/-- Every step function `a ⇒ b` is compact in `expDCPO D D`. -/
@[constructive_zf]
def stepFun_isCompact {D : DCPO.{v, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) (a b : β.toBasis.carrier) :
    IsCompact (D := expDCPO D D) (stepFun hL hls β a b) where
  below_dir α hα hle := by
    have h1 : D.le (β.toBasis.fn b) (((expDCPO D D).sup α hα).toFun (β.toBasis.fn a)) :=
      stepFun_le_iff hL hls β a b ((expDCPO D D).sup α hα) hle
    rw [expDCPO_sup_apply] at h1
    exact truncMap
      (fun ⟨i, hi⟩ ↦ ⟨i, (stepFun_le_iff hL hls β a b (α i)).symm hi⟩)
      ((β.compact b).below_dir (fun i ↦ (α i).toFun (β.toBasis.fn a))
        (isDirected_expEval α hα (β.toBasis.fn a)) h1)

/-- Small index type of all step functions `a ⇒ b` below a given continuous map `f`. -/
@[expose, constructive_zf] def StepBelowIdx {D : DCPO.{v, u, t}} (hL : IsSupLattice D)
    (hls : IsLocallySmall D) (β : CompactBasis D) (hlsExp : IsLocallySmall (expDCPO D D))
    (f : (expDCPO D D).carrier) : Type v :=
  Σ p : β.toBasis.carrier × β.toBasis.carrier,
    hlsExp.leSmall (stepFun hL hls β p.1 p.2) f

/-- Every continuous map `f : D → D` equals the sup-lattice join of all step functions below `f`.
-/
@[constructive_zf]
theorem exp_eq_join_stepFun {D : DCPO.{v, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) (hlsExp : IsLocallySmall (expDCPO D D))
    (f : (expDCPO D D).carrier) :
    f = (expDCPO_isSupLattice D hL).join
      (fun p : StepBelowIdx hL hls β hlsExp f ↦ stepFun hL hls β p.1.1 p.1.2) := by
  let hLExp := expDCPO_isSupLattice D hL
  let fam : StepBelowIdx hL hls β hlsExp f → (expDCPO D D).carrier :=
    fun p ↦ stepFun hL hls β p.1.1 p.1.2
  let J : (expDCPO D D).carrier := hLExp.join fam
  refine (expDCPO D D).le_antisymm ⟨fun x ↦ ?_⟩
    ((hLExp.isSup_join fam).least f ⟨fun p ↦ hlsExp.leSmall_equiv (fam p) f p.2⟩)
  let afx := canonical_approximating_family β.toBasis hls x
  let affx := canonical_approximating_family β.toBasis hls (f.toFun x)
  refine affx.isSup.least (J.toFun x) ⟨fun q ↦ ?_⟩
  let b' : β.toBasis.carrier := affx.fam q
  have hb' : WayBelow (β.toBasis.fn b') (f.toFun x) := affx.wayBelow q
  have hxSup : D.sup (β.toBasis.fn ∘ afx.fam) afx.directed = x :=
    D.sup_eq_of_isSup afx.directed afx.isSup
  have hfxSup :
      f.toFun x =
        D.sup (f.toFun ∘ β.toBasis.fn ∘ afx.fam)
          (continuous_preserves_directed f.continuous afx.directed) := by
    rw [← f.continuous.map_sup (β.toBasis.fn ∘ afx.fam) afx.directed, hxSup]
  refine truncRecSubsingleton
    (hb'.below_dir (f.toFun ∘ β.toBasis.fn ∘ afx.fam)
      (continuous_preserves_directed f.continuous afx.directed)
      (hfxSup.symm ▸ D.le_refl (f.toFun x)))
    fun ⟨r, hle⟩ ↦ ?_
  let a' : β.toBasis.carrier := afx.fam r
  have ha'x : D.le (β.toBasis.fn a') x := (afx.wayBelow r).le
  have hstep : (expDCPO D D).le (stepFun hL hls β a' b') f :=
    (stepFun_le_iff hL hls β a' b' f).symm hle
  let idx : StepBelowIdx hL hls β hlsExp f :=
    ⟨(a', b'), (hlsExp.leSmall_equiv (stepFun hL hls β a' b') f).symm hstep⟩
  exact D.le_trans
    (le_stepFunVal_of_le hL hls β a' b' ha'x)
    (((hLExp.isSup_join fam).isUB.ub idx).le_at x)

/-- Compact generating family for `expDCPO D D` consisting of finite joins of step functions. -/
@[expose, constructive_zf]
def expGeneratingFamily {D : DCPO.{0, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) : CompactGeneratingFamily (expDCPO D D) where
  carrier := FinJoinIdx (β.toBasis.carrier × β.toBasis.carrier)
  fn := fun ⟨_, g⟩ ↦
    finJoin (expDCPO_isSupLattice D hL) (fun i ↦ stepFun hL hls β (g i).1 (g i).2)
  compact := fun ⟨_, g⟩ ↦
    finJoin_isCompact (expDCPO_isSupLattice D hL)
      (fun i ↦ stepFun hL hls β (g i).1 (g i).2)
      (fun i ↦ stepFun_isCompact hL hls β (g i).1 (g i).2)
  directed_sup f :=
    let hLExp := expDCPO_isSupLattice D hL
    let hlsExp := exponential_locallySmall_of_basis β.toBasis hls
    let α : StepBelowIdx hL hls β hlsExp f → (expDCPO D D).carrier :=
      fun p ↦ stepFun hL hls β p.1.1 p.1.2
    let sel : FinJoinIdx (StepBelowIdx hL hls β hlsExp f) →
        FinJoinIdx (β.toBasis.carrier × β.toBasis.carrier) :=
      fun ⟨k, g⟩ ↦ ⟨k, fun i ↦ (g i).1⟩
    have hfam :
        finJoinClosure hLExp α =
          (fun ⟨_, g⟩ ↦
            finJoin hLExp (fun i ↦ stepFun hL hls β (g i).1 (g i).2)) ∘ sel :=
      funext fun ⟨k, g⟩ ↦ finJoinClosure_apply hLExp α k g
    Trunc.mk
      ⟨FinJoinIdx (StepBelowIdx hL hls β hlsExp f),
        sel,
        hfam ▸ isDirected_finJoinClosure hLExp α,
        hfam ▸ (isSup_finJoinClosure hLExp α).of_eq (exp_eq_join_stepFun hL hls β hlsExp f).symm⟩

/-- Compact basis for `expDCPO D D` consisting of finite joins of step functions. -/
@[expose, constructive_zf]
def expCompactBasis {D : DCPO.{0, u, t}} (hL : IsSupLattice D) (hls : IsLocallySmall D)
    (β : CompactBasis D) : CompactBasis (expDCPO D D) :=
  compactBasis_of_generating_of_locallySmall
    (expGeneratingFamily hL hls β)
    (exponential_locallySmall_of_basis β.toBasis hls)

/-- Carrier of `expCompactBasis`. -/
@[simp, constructive_zf]
theorem expCompactBasis_carrier {D : DCPO.{0, u, t}} (hL : IsSupLattice D)
    (hls : IsLocallySmall D) (β : CompactBasis D) :
    (expCompactBasis hL hls β).toBasis.carrier =
      FinJoinIdx (β.toBasis.carrier × β.toBasis.carrier) := by
  rfl

/-- Evaluation of the basis map of `expCompactBasis`. -/
@[simp, constructive_zf]
theorem expCompactBasis_fn_apply {D : DCPO.{0, u, t}} (hL : IsSupLattice D)
    (hls : IsLocallySmall D) (β : CompactBasis D) (k : ℕ)
    (g : Fin k → β.toBasis.carrier × β.toBasis.carrier) :
    (expCompactBasis hL hls β).toBasis.fn ⟨k, g⟩ =
      finJoin (expDCPO_isSupLattice D hL) (fun i ↦ stepFun hL hls β (g i).1 (g i).2) := by
  rfl

/-! ### Induction along the general Scott tower `scottTowerObj D₀` -/

/-- Every stage of Scott's self-exponentiation tower is a `U_0`-sup-lattice whenever `D₀` is. -/
@[constructive_zf]
def scottTowerSupLattice (D₀ : DCPO.{0, 1, 1}) (hL₀ : IsSupLattice D₀) :
    ∀ n : ℕ, IsSupLattice (scottTowerObj D₀ n)
  | 0 => hL₀
  | n + 1 => expDCPO_isSupLattice (scottTowerObj D₀ n) (scottTowerSupLattice D₀ hL₀ n)

/-- Mutual induction establishing that every stage of Scott's tower is locally small and has a
compact basis whenever `D₀` is a locally small `U_0`-sup-lattice with a compact basis. -/
@[constructive_zf]
def scottTowerLocallySmallAndBasis (D₀ : DCPO.{0, 1, 1}) (hL₀ : IsSupLattice D₀)
    (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) :
    ∀ n : ℕ, IsLocallySmall (scottTowerObj D₀ n) × CompactBasis (scottTowerObj D₀ n)
  | 0 => (hls₀, β₀)
  | n + 1 =>
    let ih := scottTowerLocallySmallAndBasis D₀ hL₀ hls₀ β₀ n
    (exponential_locallySmall_of_basis ih.2.toBasis ih.1,
      expCompactBasis (scottTowerSupLattice D₀ hL₀ n) ih.1 ih.2)

/-- Local smallness of every stage `scottTowerObj D₀ n`. -/
@[constructive_zf]
def scottTowerLocallySmall (D₀ : DCPO.{0, 1, 1}) (hL₀ : IsSupLattice D₀)
    (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) (n : ℕ) :
    IsLocallySmall (scottTowerObj D₀ n) :=
  (scottTowerLocallySmallAndBasis D₀ hL₀ hls₀ β₀ n).1

/-- Compact basis of every stage `scottTowerObj D₀ n`. -/
@[constructive_zf]
def scottTowerCompactBasis (D₀ : DCPO.{0, 1, 1}) (hL₀ : IsSupLattice D₀)
    (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) (n : ℕ) :
    CompactBasis (scottTowerObj D₀ n) :=
  (scottTowerLocallySmallAndBasis D₀ hL₀ hls₀ β₀ n).2

/-! ### Compact basis and algebraicity of the bilimit `scottDInfty` -/

/-- The embedding component of an embedding-projection pair preserves compact elements. -/
@[constructive_zf]
def epPair_emb_preserves_compact {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (p : EPPair D E) {x : D.carrier} (hx : IsCompact x) : IsCompact (p.emb.toFun x) where
  below_dir α hα hle := by
    have h1 : D.le (p.proj.toFun (p.emb.toFun x)) (p.proj.toFun (E.sup α hα)) :=
      p.proj.mono.mono hle
    rw [p.section_eq x, p.proj.continuous.map_sup α hα] at h1
    exact truncMap
      (fun ⟨i, hi⟩ ↦ ⟨i, E.le_trans (p.emb.mono.mono hi) (p.defl.defl (α i))⟩)
      (hx.below_dir (p.proj.toFun ∘ α) (continuous_preserves_directed p.proj.continuous hα) h1)

/-- Small carrier `B_∞ = Σ n : ℕ, B_n` of the compact basis for `scottDInfty`. -/
@[expose, constructive_zf] def scottDInftyBasisCarrier (D₀ : DCPO.{0, 1, 1})
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) : Type 0 :=
  Σ n : ℕ, (scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n).toBasis.carrier

/-- Basis map `β_∞ : B_∞ → D_∞` sending `(n, b)` to `ε_{n, ∞} (β_n b)`. -/
@[constructive_zf]
def scottDInftyBasisMap (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (hL₀ : IsSupLattice D₀)
    (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) :
    scottDInftyBasisCarrier D₀ hL₀ hls₀ β₀ → (scottDInfty D₀ h₀).carrier :=
  fun ⟨n, b⟩ ↦
    (epsInfty (scottSystem D₀ h₀) n).toFun
      ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n).toBasis.fn b)

/-- Evaluation formula for `scottDInftyBasisMap`. -/
@[simp, constructive_zf]
theorem scottDInftyBasisMap_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) (n : ℕ)
    (b : (scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n).toBasis.carrier) :
    scottDInftyBasisMap D₀ h₀ hL₀ hls₀ β₀ ⟨n, b⟩ =
      (epsInfty (scottSystem D₀ h₀) n).toFun
        ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n).toBasis.fn b) := by
  rfl

/-- Every element in the image of `scottDInftyBasisMap` is compact in `scottDInfty`. -/
@[constructive_zf]
def scottDInftyBasisMap_isCompact (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀)
    (p : scottDInftyBasisCarrier D₀ hL₀ hls₀ β₀) :
    IsCompact (D := scottDInfty D₀ h₀) (scottDInftyBasisMap D₀ h₀ hL₀ hls₀ β₀ p) :=
  let hcomp := epPair_emb_preserves_compact (epInfty (scottSystem D₀ h₀) p.1)
    ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ p.1).compact p.2)
  have heq :
      (epInfty (scottSystem D₀ h₀) p.1).emb.toFun
        ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ p.1).toBasis.fn p.2) =
        scottDInftyBasisMap D₀ h₀ hL₀ hls₀ β₀ p :=
    (congrFun (congrArg ContinuousHom.toFun (epInfty_emb (scottSystem D₀ h₀) p.1))
      ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ p.1).toBasis.fn p.2)).trans
      (scottDInftyBasisMap_apply D₀ h₀ hL₀ hls₀ β₀ p.1 p.2).symm
  heq ▸ hcomp

/-- Small index type of basis elements approximating a thread `σ` across all finite stages. -/
@[expose, constructive_zf] def scottDInftyApproxIdx (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀)
    (σ : (scottDInfty D₀ h₀).carrier) : Type 0 :=
  Σ n : ℕ, canonicalApproxIdx
    (scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n).toBasis
    (scottTowerLocallySmall D₀ hL₀ hls₀ β₀ n)
    (σ.coord n)

/-- Selection map from `scottDInftyApproxIdx` into `scottDInftyBasisCarrier`. -/
@[expose, constructive_zf] def scottDInftyApproxFam (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀)
    (σ : (scottDInfty D₀ h₀).carrier) :
    scottDInftyApproxIdx D₀ h₀ hL₀ hls₀ β₀ σ → scottDInftyBasisCarrier D₀ hL₀ hls₀ β₀ :=
  fun ⟨n, p⟩ ↦ ⟨n, p.1⟩

/-- Transition embeddings carry canonical stage-`n` approximations to compact elements way below
`σ.coord m` for every `n ≤ m`. -/
@[constructive_zf]
private def scottDInftyApprox_lift_wayBelow (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀)
    (σ : (scottDInfty D₀ h₀).carrier) {n m : ℕ} (h : natDirectedPreorder.le n m)
    (p : canonicalApproxIdx
      (scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n).toBasis
      (scottTowerLocallySmall D₀ hL₀ hls₀ β₀ n)
      (σ.coord n)) :
    WayBelow (D := scottTowerObj D₀ m)
      (((scottSystem D₀ h₀).ep h).emb.toFun
        ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n).toBasis.fn p.1))
      (σ.coord m) := by
  let S := scottSystem D₀ h₀
  let βn := scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n
  let hlsn := scottTowerLocallySmall D₀ hL₀ hls₀ β₀ n
  have hx_le : (S.obj n).le (βn.toBasis.fn p.1) (σ.coord n) :=
    ((canonical_approximating_family βn.toBasis hlsn (σ.coord n)).wayBelow p).le
  have hy_comp : IsCompact (D := S.obj m) ((S.ep h).emb.toFun (βn.toBasis.fn p.1)) :=
    epPair_emb_preserves_compact (S.ep h) (βn.compact p.1)
  have hdefl : (S.obj m).le ((S.ep h).emb.toFun (σ.coord n)) (σ.coord m) := by
    have hd := (S.ep h).defl.defl (σ.coord m)
    rwa [σ.compat h] at hd
  have hy_le : (S.obj m).le ((S.ep h).emb.toFun (βn.toBasis.fn p.1)) (σ.coord m) :=
    (S.obj m).le_trans ((S.ep h).emb.mono.mono hx_le) hdefl
  exact (wayBelow_iff_le_of_isCompact hy_comp).symm hy_le

/-- The approximating family of basis elements below `σ` across all stages is directed in
`scottDInfty`. -/
@[constructive_zf]
def isDirected_scottDInftyApprox (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀)
    (σ : (scottDInfty D₀ h₀).carrier) :
    IsDirected (P := (scottDInfty D₀ h₀).toPoset)
      (scottDInftyBasisMap D₀ h₀ hL₀ hls₀ β₀ ∘ scottDInftyApproxFam D₀ h₀ hL₀ hls₀ β₀ σ) where
  inhabited :=
    truncMap (fun p ↦ ⟨0, p⟩)
      (canonical_approximating_family
        (scottTowerCompactBasis D₀ hL₀ hls₀ β₀ 0).toBasis
        (scottTowerLocallySmall D₀ hL₀ hls₀ β₀ 0)
        (σ.coord (0 : ℕ))).directed.inhabited
  dir := fun ⟨n₁, p₁⟩ ⟨n₂, p₂⟩ ↦
    let S := scottSystem D₀ h₀
    let m : ℕ := max n₁ n₂
    let h₁ : natDirectedPreorder.le n₁ m := ⟨Nat.le_max_left n₁ n₂⟩
    let h₂ : natDirectedPreorder.le n₂ m := ⟨Nat.le_max_right n₁ n₂⟩
    let βm := scottTowerCompactBasis D₀ hL₀ hls₀ β₀ m
    let hlsm := scottTowerLocallySmall D₀ hL₀ hls₀ β₀ m
    let hy₁ := scottDInftyApprox_lift_wayBelow D₀ h₀ hL₀ hls₀ β₀ σ h₁ p₁
    let hy₂ := scottDInftyApprox_lift_wayBelow D₀ h₀ hL₀ hls₀ β₀ σ h₂ p₂
    truncMap (fun ⟨b, hy₁b, hy₂b, hbm⟩ ↦
      let q : canonicalApproxIdx βm.toBasis hlsm (σ.coord m) :=
        ⟨b, (wayBelow_small_of_locallySmall βm.toBasis hlsm (σ.coord m) b).equiv.symm hbm⟩
      let hle₁ : (scottDInfty D₀ h₀).le
          ((epsInfty S n₁).toFun
            ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n₁).toBasis.fn p₁.1))
          ((epsInfty S m).toFun (βm.toBasis.fn b)) :=
        (eps_comm_infty S h₁
          ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n₁).toBasis.fn p₁.1)) ▸
          (epsInfty S m).mono.mono hy₁b.le
      let hle₂ : (scottDInfty D₀ h₀).le
          ((epsInfty S n₂).toFun
            ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n₂).toBasis.fn p₂.1))
          ((epsInfty S m).toFun (βm.toBasis.fn b)) :=
        (eps_comm_infty S h₂
          ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n₂).toBasis.fn p₂.1)) ▸
          (epsInfty S m).mono.mono hy₂b.le
      ⟨⟨m, q⟩, hle₁, hle₂⟩)
      (binary_interpolation βm.toBasis hy₁ hy₂)

/-- Every thread `σ : scottDInfty` is the supremum of its approximating family of compact basis
elements across all stages. -/
@[constructive_zf]
def isSup_scottDInftyApprox (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀)
    (σ : (scottDInfty D₀ h₀).carrier) :
    IsSup (P := (scottDInfty D₀ h₀).toPoset)
      (scottDInftyBasisMap D₀ h₀ hL₀ hls₀ β₀ ∘ scottDInftyApproxFam D₀ h₀ hL₀ hls₀ β₀ σ) σ where
  isUB := ⟨fun ⟨n, p⟩ ↦
    let S := scottSystem D₀ h₀
    let βn := scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n
    let hlsn := scottTowerLocallySmall D₀ hL₀ hls₀ β₀ n
    (scottDInfty D₀ h₀).le_trans
      ((epsInfty S n).mono.mono
        ((canonical_approximating_family βn.toBasis hlsn (σ.coord n)).wayBelow p).le)
      ((dInfty_isSup_epsInfty S σ).isUB.ub n)⟩
  least τ hτ :=
    let S := scottSystem D₀ h₀
    (dInfty_isSup_epsInfty S σ).least τ ⟨fun n ↦
      let βn := scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n
      let hlsn := scottTowerLocallySmall D₀ hL₀ hls₀ β₀ n
      let af := canonical_approximating_family βn.toBasis hlsn (σ.coord n)
      have hsup : (S.obj n).sup (βn.toBasis.fn ∘ af.fam) af.directed = σ.coord n :=
        (S.obj n).sup_eq_of_isSup af.directed af.isSup
      let hEpsSup :=
        ((epsInfty S n).continuous.preservesSup (βn.toBasis.fn ∘ af.fam) af.directed).of_eq
          (congrArg (epsInfty S n).toFun hsup)
      hEpsSup.least τ ⟨fun p ↦ hτ.ub ⟨n, p⟩⟩⟩

/-- Local smallness of `scottDInfty D₀ h₀` whenever `D₀` is a locally small `U_0`-sup-lattice
with a compact basis. -/
@[constructive_zf]
def scottDInfty_isLocallySmall (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) :
    IsLocallySmall (scottDInfty D₀ h₀) :=
  dInfty_isLocallySmall (scottSystem D₀ h₀) (scottTowerLocallySmall D₀ hL₀ hls₀ β₀)

/-- Compact generating family for `scottDInfty D₀ h₀` indexed by `Σ n : ℕ, B_n`. -/
@[expose, constructive_zf]
def scottDInftyGeneratingFamily (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) :
    CompactGeneratingFamily (scottDInfty D₀ h₀) where
  carrier := scottDInftyBasisCarrier D₀ hL₀ hls₀ β₀
  fn := scottDInftyBasisMap D₀ h₀ hL₀ hls₀ β₀
  compact := scottDInftyBasisMap_isCompact D₀ h₀ hL₀ hls₀ β₀
  directed_sup σ :=
    Trunc.mk
      ⟨scottDInftyApproxIdx D₀ h₀ hL₀ hls₀ β₀ σ,
        scottDInftyApproxFam D₀ h₀ hL₀ hls₀ β₀ σ,
        isDirected_scottDInftyApprox D₀ h₀ hL₀ hls₀ β₀ σ,
        isSup_scottDInftyApprox D₀ h₀ hL₀ hls₀ β₀ σ⟩

/-- Explicit compact basis for `scottDInfty D₀ h₀` whenever `D₀` is a locally small
`U_0`-sup-lattice with a compact basis. -/
@[expose, constructive_zf]
def scottDInfty_compactBasis (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) :
    CompactBasis (scottDInfty D₀ h₀) :=
  compactBasis_of_generating_of_locallySmall
    (scottDInftyGeneratingFamily D₀ h₀ hL₀ hls₀ β₀)
    (scottDInfty_isLocallySmall D₀ h₀ hL₀ hls₀ β₀)

/-- Carrier of `scottDInfty_compactBasis`. -/
@[simp, constructive_zf]
theorem scottDInfty_compactBasis_carrier (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) :
    (scottDInfty_compactBasis D₀ h₀ hL₀ hls₀ β₀).toBasis.carrier =
      scottDInftyBasisCarrier D₀ hL₀ hls₀ β₀ := by
  rfl

/-- Evaluation of the basis map of `scottDInfty_compactBasis`. -/
@[simp, constructive_zf]
theorem scottDInfty_compactBasis_fn_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) (n : ℕ)
    (b : (scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n).toBasis.carrier) :
    (scottDInfty_compactBasis D₀ h₀ hL₀ hls₀ β₀).toBasis.fn ⟨n, b⟩ =
      (epsInfty (scottSystem D₀ h₀) n).toFun
        ((scottTowerCompactBasis D₀ hL₀ hls₀ β₀ n).toBasis.fn b) := by
  rfl

/-- `scottDInfty D₀ h₀` is an algebraic dcpo whenever `D₀` is a locally small `U_0`-sup-lattice
with a compact basis. -/
@[constructive_zf]
def scottDInfty_isAlgebraic (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) :
    IsAlgebraicDcpo (scottDInfty D₀ h₀) :=
  ⟨Trunc.mk (scottDInfty_compactBasis D₀ h₀ hL₀ hls₀ β₀)⟩

/-- `scottDInfty D₀ h₀` is a continuous dcpo whenever `D₀` is a locally small `U_0`-sup-lattice
with a compact basis. -/
@[constructive_zf]
def scottDInfty_isContinuous (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (hL₀ : IsSupLattice D₀) (hls₀ : IsLocallySmall D₀) (β₀ : CompactBasis D₀) :
    IsContinuousDcpo (scottDInfty D₀ h₀) :=
  (scottDInfty_isAlgebraic D₀ h₀ hL₀ hls₀ β₀).isContinuousDcpo

/-! ### Specialization to Scott's `D_∞` model and `propScottModel` -/

/-- Scott's model `scottModel hpe` built from `ℒ_{U_0}(1_{U_0})` is locally small. -/
@[constructive_zf]
def scottModel_isLocallySmall (hpe : TypePropExt.{0}) : IsLocallySmall (scottModel hpe) :=
  scottDInfty_isLocallySmall
    (liftingDCPO hpe PUnit.{1})
    (liftingDCPO_isPointed hpe PUnit.{1})
    (lifting_punit_isSupLattice hpe)
    (liftingDCPO_isLocallySmall hpe PUnit.{1})
    (liftingCompactBasis hpe PUnit.{1})

/-- Explicit compact basis for Scott's model `scottModel hpe`. -/
@[expose, constructive_zf]
def scottModel_compactBasis (hpe : TypePropExt.{0}) : CompactBasis (scottModel hpe) :=
  scottDInfty_compactBasis
    (liftingDCPO hpe PUnit.{1})
    (liftingDCPO_isPointed hpe PUnit.{1})
    (lifting_punit_isSupLattice hpe)
    (liftingDCPO_isLocallySmall hpe PUnit.{1})
    (liftingCompactBasis hpe PUnit.{1})

/-- Scott's model `scottModel hpe` with `D_∞ ≃ D_∞^{D_∞}` is an algebraic `U_0`-dcpo. -/
@[constructive_zf]
def scottModel_isAlgebraic (hpe : TypePropExt.{0}) : IsAlgebraicDcpo (scottModel hpe) :=
  scottDInfty_isAlgebraic
    (liftingDCPO hpe PUnit.{1})
    (liftingDCPO_isPointed hpe PUnit.{1})
    (lifting_punit_isSupLattice hpe)
    (liftingDCPO_isLocallySmall hpe PUnit.{1})
    (liftingCompactBasis hpe PUnit.{1})

/-- Scott's model `scottModel hpe` is a continuous `U_0`-dcpo. -/
@[constructive_zf]
def scottModel_isContinuous (hpe : TypePropExt.{0}) : IsContinuousDcpo (scottModel hpe) :=
  (scottModel_isAlgebraic hpe).isContinuousDcpo

/-- `Prop`-valued order relation on each stage `scottTowerObj propDCPO n`, used to witness
unconditional local smallness of `propScottModel` without `TypePropExt`. -/
@[constructive_zf]
private def propScottTowerOrder :
    ∀ n : ℕ, (scottTowerObj propDCPO n).carrier → (scottTowerObj propDCPO n).carrier → Prop
  | 0, p, q => p.down → q.down
  | n + 1, f, g => ∀ x : (scottTowerObj propDCPO n).carrier,
      propScottTowerOrder n (f.toFun x) (g.toFun x)

/-- Equivalence between `PLift (propScottTowerOrder n x y)` and
`(scottTowerObj propDCPO n).le x y` without `TypePropExt`. -/
@[constructive_zf]
private def propScottTowerOrder_equiv :
    ∀ (n : ℕ) (x y : (scottTowerObj propDCPO n).carrier),
      PLift (propScottTowerOrder n x y) ≃ (scottTowerObj propDCPO n).le x y
  | 0, _, _ => Equiv.ulift.symm
  | n + 1, f, g =>
    equivOfSubsingleton
      (fun h ↦ ⟨fun x ↦
        propScottTowerOrder_equiv n (f.toFun x) (g.toFun x) (PLift.up (h.down x))⟩)
      (fun h ↦ PLift.up fun x ↦
        ((propScottTowerOrder_equiv n (f.toFun x) (g.toFun x)).symm (h.le_at x)).down)

/-- Every stage `scottTowerObj propDCPO n` is unconditionally locally small without `TypePropExt`.
-/
@[constructive_zf]
def propScottTower_isLocallySmall (n : ℕ) : IsLocallySmall (scottTowerObj propDCPO n) where
  leSmall x y := PLift (propScottTowerOrder n x y)
  leSmall_equiv x y := propScottTowerOrder_equiv n x y

/-- The unconditional Scott model `propScottModel` is locally small without `TypePropExt`. -/
@[constructive_zf]
def propScottModel_isLocallySmall : IsLocallySmall propScottModel :=
  dInfty_isLocallySmall (scottSystem propDCPO propDCPO_isPointed) propScottTower_isLocallySmall

/-- Explicit compact basis for `propScottModel` under `TypePropExt.{0}`. -/
@[expose, constructive_zf]
def propScottModel_compactBasis (hpe : TypePropExt.{0}) : CompactBasis propScottModel :=
  scottDInfty_compactBasis
    propDCPO
    propDCPO_isPointed
    propDCPO_isSupLattice
    propDCPO_isLocallySmall
    (propDCPO_compactBasis hpe)

/-- `propScottModel` is an algebraic `U_0`-dcpo under `TypePropExt.{0}`. -/
@[constructive_zf]
def propScottModel_isAlgebraic (hpe : TypePropExt.{0}) : IsAlgebraicDcpo propScottModel :=
  scottDInfty_isAlgebraic
    propDCPO
    propDCPO_isPointed
    propDCPO_isSupLattice
    propDCPO_isLocallySmall
    (propDCPO_compactBasis hpe)

/-- `propScottModel` is a continuous `U_0`-dcpo under `TypePropExt.{0}`. -/
@[constructive_zf]
def propScottModel_isContinuous (hpe : TypePropExt.{0}) : IsContinuousDcpo propScottModel :=
  (propScottModel_isAlgebraic hpe).isContinuousDcpo

end Papers.arxiv_2008_01422

end
