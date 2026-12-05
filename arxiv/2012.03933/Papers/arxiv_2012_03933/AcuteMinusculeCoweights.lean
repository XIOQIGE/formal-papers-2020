module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2012_03933.Equiangular28Uniqueness
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Minuscule.E7
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Basic

import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.MinusculeWeight

/-!
# Acute `E₇` Minuscule Coweights and Orthogonal Root Chains (Remark 4.2)

Formalizes Remark 4.2 of Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard
Model Particles* (`arXiv:2012.03933`):

* `IsAcuteCoweightSet`, `form_typeE₇MinusculeDual_eq`, `e7DualVec_inner_eq_twiceInverse`: exact
  Euclidean inner-product formula for the `28` equiangular lines spanned by the `56` minuscule
  coweights of `E₇`;
* `acuteCoweightChain`, `acuteCoweightChain_inner`, `isAcuteCoweightSet_acuteCoweightChain`:
  explicit `4`-element acute minuscule coweight set `(ω₇, s₆ω₇, s₅s₆ω₇, s₄s₅s₆ω₇)` with
  pairwise inner product `1/2 > 0`;
* `e7AcuteOrthPosRoots`, `e7AcuteOrthPosRoots_card`: orthogonal positive-root chains along
  `E₇ → E₆ → D₅ → A₄ → A₁ × A₂` of cardinalities `63 → 36 → 20 → 10 → 4`, cutting out
  `(27, 16, 10, 6)` positive roots at each step;
* `remark4_2_equiangular_28_summary`: link to `e7EquiangularLines` and `28`-line uniqueness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped InnerProductSpace Projectivization
open TauCeti.DynkinType TauCeti.IntegralLattice

section Remark42AcuteMinusculeCoweights

private def e7TwiceInvConcrete : Matrix (Fin 7) (Fin 7) ℤ := !![
  4, 4, 6, 8, 6, 4, 2;
  4, 7, 8, 12, 9, 6, 3;
  6, 8, 12, 16, 12, 8, 4;
  8, 12, 16, 24, 18, 12, 6;
  6, 9, 12, 18, 15, 10, 5;
  4, 6, 8, 12, 10, 8, 4;
  2, 3, 4, 6, 5, 4, 3]

private lemma e7TwiceInverse_eq : e7TwiceInverse = e7TwiceInvConcrete := by
  have hleft : e7TwiceInvConcrete * CartanMatrix.E 7 = (2 : Matrix (Fin 7) (Fin 7) ℤ) := by
    rw [CartanMatrix.E_seven_eq]; decide
  have h2eq : (2 : Matrix (Fin 7) (Fin 7) ℤ) = (2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
    ext a b; simp [Matrix.ofNat_apply, Matrix.one_apply]
  have hmul : (2 : Matrix (Fin 7) (Fin 7) ℤ) * e7TwiceInverse =
      e7TwiceInvConcrete * (2 : Matrix (Fin 7) (Fin 7) ℤ) := by
    calc (2 : Matrix (Fin 7) (Fin 7) ℤ) * e7TwiceInverse
        = (e7TwiceInvConcrete * CartanMatrix.E 7) * e7TwiceInverse := by rw [hleft]
      _ = e7TwiceInvConcrete * (CartanMatrix.E 7 * e7TwiceInverse) := Matrix.mul_assoc _ _ _
      _ = e7TwiceInvConcrete * 2 := by rw [cartanMatrix_E7_mul_e7TwiceInverse]
  rw [h2eq, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at hmul
  ext i j
  have hij := congrFun (congrFun hmul i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- A nonempty subset of `E₇` minuscule coweights (`e7DualVec`) is **acute** (Remark 4.2) when
every pair of members has strictly positive Euclidean inner product. -/
def IsAcuteCoweightSet (S : Finset (Fin 56)) : Prop :=
  S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, 0 < ⟪e7DualVec a, e7DualVec b⟫_ℝ

theorem form_typeE₇MinusculeDual_eq (a b : Fin 56) :
    typeE₇RootLattice.form (typeE₇MinusculeDual a) (typeE₇MinusculeDual b) =
      ((∑ i : Fin 7, (∑ j : Fin 7, e7TwiceInverse i j * e7MinusculeWeight a j) *
        e7MinusculeWeight b i : ℤ) : ℚ) / 2 := by
  have hspan (v : Fin 7 → ℚ) : v = ∑ i : Fin 7, v i • typeE₇SimpleRoot i := by
    ext j; simp [typeE₇SimpleRoot_apply]
  have hconv : (typeE₇MinusculeDual a : Fin 7 → ℚ) =
      ∑ i : Fin 7, ((typeE₇MinusculeDual a : Fin 7 → ℚ) i) • typeE₇SimpleRoot i :=
    hspan (typeE₇MinusculeDual a : Fin 7 → ℚ)
  have hlin : typeE₇RootLattice.form (typeE₇MinusculeDual a) (typeE₇MinusculeDual b) =
      ∑ i : Fin 7, ((typeE₇MinusculeDual a : Fin 7 → ℚ) i) *
        typeE₇RootLattice.form (typeE₇SimpleRoot i) (typeE₇MinusculeDual b) := by
    conv_lhs => rw [hconv]
    simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.smul_left]
  rw [hlin]
  have heach (i : Fin 7) :
      ((typeE₇MinusculeDual a : Fin 7 → ℚ) i) *
          typeE₇RootLattice.form (typeE₇SimpleRoot i) (typeE₇MinusculeDual b) =
        (((∑ j : Fin 7, e7TwiceInverse i j * e7MinusculeWeight a j) *
          e7MinusculeWeight b i : ℤ) : ℚ) / 2 := by
    rw [typeE₇RootLattice.isSymm.eq (typeE₇SimpleRoot i) (typeE₇MinusculeDual b),
      form_typeE₇MinusculeDual_typeE₇SimpleRoot b i]
    have hdual : typeE₇MinusculeDual a = typeE₇DualWeightEquiv.symm (e7MinusculeWeight a) :=
      typeE₇DualWeightEquiv.injective (by simp [typeE₇DualWeightEquiv_typeE₇MinusculeDual])
    have hcoe := coe_typeE₇DualWeightEquiv_symm_apply (e7MinusculeWeight a) i
    rw [hdual, hcoe]; push_cast; ring
  simp_rw [heach, ← Finset.sum_div, Int.cast_sum]

theorem e7DualVec_inner_eq_twiceInverse (a b : Fin 56) :
    ⟪e7DualVec a, e7DualVec b⟫_ℝ =
      ((∑ i : Fin 7, (∑ j : Fin 7, e7TwiceInverse i j * e7MinusculeWeight a j) *
        e7MinusculeWeight b i : ℤ) : ℝ) / 2 := by
  rw [e7DualVec_inner_eq_form, form_typeE₇MinusculeDual_eq]
  push_cast; rfl

/-- Explicit `7`-coordinate weight table for the `4` acute minuscule coweights of `E₇`. -/
def acuteVec : Fin 4 → Fin 7 → ℤ := ![
  ![0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 1, -1],
  ![0, 0, 0, 0, 1, -1, 0],
  ![0, 0, 0, 1, -1, 0, 0]]

/-- Explicit `4`-element acute minuscule coweight chain (`ω₇`, `s₆ω₇`, `s₅s₆ω₇`, `s₄s₅s₆ω₇`)
cutting out the exceptional sequence `E₇ → E₆ → D₅ → A₄ → A₁ × A₂` (Remark 4.2). -/
def acuteCoweightChain : Fin 4 → Fin 56 := ![
  0,
  e7MinusculeReflection 6 0,
  e7MinusculeReflection 5 (e7MinusculeReflection 6 0),
  e7MinusculeReflection 4 (e7MinusculeReflection 5 (e7MinusculeReflection 6 0))]

lemma e7MinusculeWeight_acuteCoweightChain (i : Fin 4) :
    e7MinusculeWeight (acuteCoweightChain i) = acuteVec i := by
  have h0 : e7MinusculeWeight 0 = acuteVec 0 := by
    rw [e7MinusculeWeight_zero]; decide
  have h1 : e7MinusculeWeight (e7MinusculeReflection 6 0) = acuteVec 1 := by
    rw [e7MinusculeWeight_reflection, h0, root_e7SimpleIndex, CartanMatrix.E_seven_eq]; decide
  have h2 : e7MinusculeWeight (e7MinusculeReflection 5 (e7MinusculeReflection 6 0)) =
      acuteVec 2 := by
    rw [e7MinusculeWeight_reflection, h1, root_e7SimpleIndex, CartanMatrix.E_seven_eq]; decide
  have h3 : e7MinusculeWeight (e7MinusculeReflection 4
      (e7MinusculeReflection 5 (e7MinusculeReflection 6 0))) = acuteVec 3 := by
    rw [e7MinusculeWeight_reflection, h2, root_e7SimpleIndex, CartanMatrix.E_seven_eq]; decide
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma acuteVec_dot_table (i j : Fin 4) :
    (∑ a : Fin 7, (∑ b : Fin 7, e7TwiceInvConcrete a b * acuteVec i b) * acuteVec j a) =
      if i = j then 3 else 1 := by
  fin_cases i <;> fin_cases j <;> decide

theorem acuteCoweightChain_inner (i j : Fin 4) :
    ⟪e7DualVec (acuteCoweightChain i), e7DualVec (acuteCoweightChain j)⟫_ℝ =
      if i = j then (3 / 2 : ℝ) else (1 / 2 : ℝ) := by
  rw [e7DualVec_inner_eq_twiceInverse, e7TwiceInverse_eq,
    e7MinusculeWeight_acuteCoweightChain, e7MinusculeWeight_acuteCoweightChain,
    acuteVec_dot_table]
  split_ifs <;> norm_num

/-- The `4`-element `Finset` of acute `E₇` minuscule coweights `{ω₇, s₆ω₇, s₅s₆ω₇, s₄s₅s₆ω₇}`. -/
def acuteCoweightFinset : Finset (Fin 56) :=
  Finset.univ.image acuteCoweightChain

theorem acuteCoweightFinset_card : acuteCoweightFinset.card = 4 := by
  have hinj : Function.Injective acuteCoweightChain := fun i j h ↦ by
    have hw := congrArg e7MinusculeWeight h
    rw [e7MinusculeWeight_acuteCoweightChain, e7MinusculeWeight_acuteCoweightChain] at hw
    clear h; revert i j hw; decide
  rw [acuteCoweightFinset, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

theorem isAcuteCoweightSet_acuteCoweightChain :
    IsAcuteCoweightSet acuteCoweightFinset := by
  refine ⟨⟨acuteCoweightChain 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩,
    fun a ha b hb ↦ ?_⟩
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
  rw [acuteCoweightChain_inner]; split_ifs <;> norm_num

/-- Positive `E₇` roots (`Fin 63`) orthogonal to the first `k` coweights of
`acuteCoweightChain`. -/
noncomputable def e7AcuteOrthPosRoots (k : Fin 5) : Finset (Fin 63) :=
  let _ := Classical.decPred fun r : Fin 63 ↦
    ∀ j : Fin 4, j.1 < k.1 →
      ∑ m : Fin 7, e7MinusculeWeight (acuteCoweightChain j) m * e7PositiveCoroot r m = 0
  Finset.univ.filter fun r ↦
    ∀ j : Fin 4, j.1 < k.1 →
      ∑ m : Fin 7, e7MinusculeWeight (acuteCoweightChain j) m * e7PositiveCoroot r m = 0

private def e7AcuteOrthPosRootsConcrete (k : Fin 5) : Finset (Fin 63) :=
  Finset.univ.filter fun r ↦
    ∀ j : Fin 4, j.1 < k.1 →
      ∑ m : Fin 7, acuteVec j m * e7PositiveCoroot r m = 0

private lemma e7AcuteOrthPosRoots_eq (k : Fin 5) :
    e7AcuteOrthPosRoots k = e7AcuteOrthPosRootsConcrete k := by
  ext r; simp [e7AcuteOrthPosRoots, e7AcuteOrthPosRootsConcrete,
    e7MinusculeWeight_acuteCoweightChain]

/-- Remark 4.2 orthogonal positive-root counts along `E₇ → E₆ → D₅ → A₄ → A₁ × A₂`:
`63 → 36 → 20 → 10 → 4`, with complements `(27, 16, 10, 6)` inside each preceding system. -/
theorem e7AcuteOrthPosRoots_card :
    (e7AcuteOrthPosRoots 0).card = 63 ∧
      (e7AcuteOrthPosRoots 1).card = 36 ∧
      (e7AcuteOrthPosRoots 2).card = 20 ∧
      (e7AcuteOrthPosRoots 3).card = 10 ∧
      (e7AcuteOrthPosRoots 4).card = 4 ∧
      (e7AcuteOrthPosRoots 0 \ e7AcuteOrthPosRoots 1).card = 27 ∧
      (e7AcuteOrthPosRoots 1 \ e7AcuteOrthPosRoots 2).card = 16 ∧
      (e7AcuteOrthPosRoots 2 \ e7AcuteOrthPosRoots 3).card = 10 ∧
      (e7AcuteOrthPosRoots 3 \ e7AcuteOrthPosRoots 4).card = 6 := by
  simp only [e7AcuteOrthPosRoots_eq]
  decide

/-- Remark 4.2 support characterization of the orthogonal positive roots:
* `k = 1` (`E₆`): `c₆ = 0` (`36` positive roots);
* `k = 2` (`D₅`): `c₅ = c₆ = 0` (`20` positive roots);
* `k = 3` (`A₄`): `c₄ = c₅ = c₆ = 0` (`10` positive roots);
* `k = 4` (`A₁ × A₂`): `c₃ = c₄ = c₅ = c₆ = 0` (`4` positive roots: `A₁` on `α₁`, `A₂` on
  `α₀, α₂`). -/
theorem e7AcuteOrthPosRoots_mem_iff :
    (∀ r, r ∈ e7AcuteOrthPosRoots 1 ↔ e7PositiveCoroot r 6 = 0) ∧
    (∀ r, r ∈ e7AcuteOrthPosRoots 2 ↔
      e7PositiveCoroot r 6 = 0 ∧ e7PositiveCoroot r 5 = 0) ∧
    (∀ r, r ∈ e7AcuteOrthPosRoots 3 ↔
      e7PositiveCoroot r 6 = 0 ∧ e7PositiveCoroot r 5 = 0 ∧ e7PositiveCoroot r 4 = 0) ∧
    (∀ r, r ∈ e7AcuteOrthPosRoots 4 ↔
      e7PositiveCoroot r 6 = 0 ∧ e7PositiveCoroot r 5 = 0 ∧
        e7PositiveCoroot r 4 = 0 ∧ e7PositiveCoroot r 3 = 0) := by
  simp only [e7AcuteOrthPosRoots_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Projective line in `e7EquiangularLines` spanned by the `j`-th acute minuscule coweight. -/
noncomputable def acuteCoweightLine (j : Fin 4) :
    Projectivization ℝ (EuclideanSpace ℝ (Fin 7)) :=
  Projectivization.mk ℝ (e7DualVec (acuteCoweightChain j))
    (e7DualVec_ne_zero (acuteCoweightChain j))

theorem acuteCoweightLine_mem_e7EquiangularLines (j : Fin 4) :
    acuteCoweightLine j ∈ e7EquiangularLines :=
  (mem_e7EquiangularLines_iff _).mpr ⟨acuteCoweightChain j, rfl⟩

theorem acuteCoweightLine_injective : Function.Injective acuteCoweightLine := fun i j h ↦ by
  by_contra hij
  have hcos := (lineCosine_eq_one_iff _ _).mpr h
  have hni : ‖e7DualVec (acuteCoweightChain i)‖ = √(3 / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), e7DualVec_norm_sq]
  have hnj : ‖e7DualVec (acuteCoweightChain j)‖ = √(3 / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), e7DualVec_norm_sq]
  rw [acuteCoweightLine, acuteCoweightLine, lineCosine_mk, acuteCoweightChain_inner,
    hni, hnj, Real.mul_self_sqrt (by norm_num)] at hcos
  simp only [hij, ↓reduceIte] at hcos
  norm_num at hcos

private lemma inner_posRootVec_e7DualVec (r : Fin 63) (a : Fin 56) :
    ⟪rootVec .E7 TauCeti.DynkinType.isSimplyLaced_E7 TauCeti.DynkinType.valid_E7
        (Fin.cast TauCeti.DynkinType.numRoots_E7.symm (Fin.castAdd 63 r)),
      e7DualVec a⟫_ℝ =
      ∑ m : Fin 7, (e7MinusculeWeight a m : ℝ) * (e7PositiveCoroot r m : ℝ) := by
  have hcor : (TauCeti.DynkinType.E7.simplyConnectedRootDatum
      TauCeti.DynkinType.valid_E7).coroot
      (Fin.cast TauCeti.DynkinType.numRoots_E7.symm (Fin.castAdd 63 r)) =
      e7PositiveCoroot r := by
    simp only [TauCeti.DynkinType.simplyConnectedRootDatum_E7]
    change e7SimplyConnectedRootDatum.coroot (Fin.castAdd 63 r) = e7PositiveCoroot r
    rw [e7SimplyConnectedRootDatum_coroot, e7Coroot_apply,
      dite_eq_left (show (Fin.castAdd 63 r : ℕ) < 63 from r.isLt)]
    rfl
  rw [rootVec_apply, e7DualVec_def, rootEuclideanMap_inner, hcor]
  simp only [dotProduct, Matrix.mulVec, TauCeti.DynkinType.cartanMatrix_E7]
  have hrow (i : Fin 7) :
      ∑ j : Fin 7, (CartanMatrix.E 7 i j : ℝ) *
        ((typeE₇MinusculeDual a : Fin 7 → ℚ) j : ℝ) = (e7MinusculeWeight a i : ℝ) := by
    have hq : typeE₇RootLattice.form (typeE₇SimpleRoot i) (typeE₇MinusculeDual a) =
        ∑ j : Fin 7, ((CartanMatrix.E 7 i j : ℤ) : ℚ) * (typeE₇MinusculeDual a : Fin 7 → ℚ) j := by
      have hsp : (typeE₇MinusculeDual a : Fin 7 → ℚ) =
          ∑ j : Fin 7, ((typeE₇MinusculeDual a : Fin 7 → ℚ) j) • typeE₇SimpleRoot j := by
        ext m; simp [typeE₇SimpleRoot_apply]
      conv_lhs => rw [hsp]
      simp only [LinearMap.BilinForm.sum_right, LinearMap.BilinForm.smul_right,
        form_typeE₇SimpleRoot_typeE₇SimpleRoot]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsymm := congrFun (congrFun (CartanMatrix.E_isSymm 7) j) i
      simp only [Matrix.transpose_apply] at hsymm
      rw [hsymm]; ring
    rw [typeE₇RootLattice.isSymm.eq, form_typeE₇MinusculeDual_typeE₇SimpleRoot] at hq
    exact_mod_cast hq.symm
  change ∑ i : Fin 7, (e7PositiveCoroot r i : ℝ) *
    (∑ j : Fin 7, (CartanMatrix.E 7 i j : ℝ) *
      ((typeE₇MinusculeDual a : Fin 7 → ℚ) j : ℝ)) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hrow i, mul_comm]

/-- For each `k : Fin 5` and each root `r ∈ e7AcuteOrthPosRoots k`, the projective root line of `r`
in `rootLineSystem .E7` is orthogonal to the first `k` acute coweight lines and to every line of
`e7EquiangularLines` contained in their linear span. -/
theorem e7AcuteOrthPosRoots_lineOrthogonal_span (k : Fin 5) {r : Fin 63}
    (hr : r ∈ e7AcuteOrthPosRoots k) :
    let rl : Projectivization ℝ (EuclideanSpace ℝ (Fin 7)) :=
      rootLine .E7 TauCeti.DynkinType.isSimplyLaced_E7 TauCeti.DynkinType.valid_E7
        (Fin.cast TauCeti.DynkinType.numRoots_E7.symm (Fin.castAdd 63 r))
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 7)) :=
      Submodule.span ℝ {v | ∃ j : Fin 4, j.1 < k.1 ∧ v = e7DualVec (acuteCoweightChain j)}
    (∀ j : Fin 4, j.1 < k.1 → LineOrthogonal rl (acuteCoweightLine j)) ∧
      (∀ l ∈ e7EquiangularLines, l.submodule ≤ W → LineOrthogonal rl l) := by
  intro rl W
  let rv : EuclideanSpace ℝ (Fin 7) :=
    rootVec .E7 TauCeti.DynkinType.isSimplyLaced_E7 TauCeti.DynkinType.valid_E7
      (Fin.cast TauCeti.DynkinType.numRoots_E7.symm (Fin.castAdd 63 r))
  have hrv0 : rv ≠ 0 := rootVec_ne_zero .E7 _ _ _
  have horth_j : ∀ j : Fin 4, j.1 < k.1 → ⟪rv, e7DualVec (acuteCoweightChain j)⟫_ℝ = 0 :=
    fun j hj ↦ by
      have hr' : r ∈ e7AcuteOrthPosRootsConcrete k := e7AcuteOrthPosRoots_eq k ▸ hr
      have hm := (Finset.mem_filter.mp hr').2 j hj
      refine (inner_posRootVec_e7DualVec r (acuteCoweightChain j)).trans ?_
      rw [e7MinusculeWeight_acuteCoweightChain]
      exact_mod_cast hm
  have horth_W : ∀ w ∈ W, ⟪rv, w⟫_ℝ = 0 := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨j, hj, rfl⟩; exact horth_j j hj
    | zero => exact inner_zero_right rv
    | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c _ _ ha => rw [real_inner_smul_right, ha, mul_zero]
  refine ⟨fun j hj ↦ ?_, fun l _ hlW ↦ ?_⟩
  · dsimp only [rl, acuteCoweightLine]
    rw [rootLine_apply]
    exact (lineOrthogonal_mk _ _ _ _).mpr (horth_j j hj)
  · obtain ⟨u, hu0, _, rfl⟩ := exists_unitRep l
    dsimp only [rl]
    rw [rootLine_apply]
    have huW : u ∈ W := hlW (mem_mk_sub hu0)
    exact (lineOrthogonal_mk _ _ _ _).mpr (horth_W u huW)

/-- Link to the `28` equiangular lines of `E₇`:
`e7EquiangularLines` achieves Gerzon's bound `28 = C(7 + 1, 2)` with common cosine `1 / 3` and
is the unique `28`-line equiangular system in dimension `7`. -/
theorem remark4_2_equiangular_28_summary :
    e7EquiangularLines.card = 28 ∧
      IsEquiangularWith e7EquiangularLines (1 / 3) ∧
      e7EquiangularLines.card =
        Nat.choose (Module.finrank ℝ (EuclideanSpace ℝ (Fin 7)) + 1) 2 :=
  ⟨e7EquiangularLines_card, e7EquiangularLines_isEquiangularWith, e7EquiangularLines_hits_gerzon⟩

end Remark42AcuteMinusculeCoweights

end Papers.arxiv_2012_03933
