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

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Papers.arxiv_2012_09399.CyclicStructure
public import Papers.arxiv_2012_09399.DennistonArcs
public import Papers.arxiv_2012_09399.ProjectiveCodes

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.AdjoinRoot

/-!
# Cyclic Denniston Maximal Arcs and Forward `[N + 1, 3, N + 1 - t]` Codes

Formalizes the cyclic Denniston construction and forward code in Section 4 (`sec-arcs`) of
`arXiv:2012.09399v2` under standard Lean axioms.

## Main declarations

* Subfield divisibility & quadratics:
  `Papers.«arxiv-2012.09399».subfield_card_dvd_and_sub_one_dvd`,
  `Papers.«arxiv-2012.09399».exists_subfield_of_card_dvd_of_sub_one_dvd`,
  `Papers.«arxiv-2012.09399».exists_irreducible_quad_trace`.
* Cyclic matrix group `G = G₁ × G₂`: `Papers.«arxiv-2012.09399».dennistonG1Subgroup`,
  `Papers.«arxiv-2012.09399».dennistonG2Subgroup`, `Papers.«arxiv-2012.09399».dennistonGroup`,
  `Papers.«arxiv-2012.09399».dennistonG1_mulEquiv_dennistonG2`,
  `Papers.«arxiv-2012.09399».isCyclic_dennistonGroup`,
  `Papers.«arxiv-2012.09399».natCard_dennistonGroup`,
  `Papers.«arxiv-2012.09399».dennistonGroup_action_regular`.
* Cyclic Denniston maximal arcs & polar form:
  `Papers.«arxiv-2012.09399».IsCyclicDennistonMaximalArc`,
  `Papers.«arxiv-2012.09399».isMaximalArc_of_isCyclicDennistonMaximalArc`,
  `Papers.«arxiv-2012.09399».polarDennistonSet_subfield_eq_insert_zero`,
  `Papers.«arxiv-2012.09399».isCyclicDennistonMaximalArc_polar`.
* Forward code construction: `Papers.«arxiv-2012.09399».cyclic_denniston_forward_code`.

## Source correspondence

* `main.tex` (`arXiv:2012.09399v2`): Section 4 (`sec-arcs`), citing De Winter et al. and the
  polar representation of cyclic Denniston maximal arcs.
-/

public section

namespace Papers.arxiv_2012_09399

open Matrix Polynomial Set TauCeti
open scoped LinearAlgebra.Projectivization

/-! ### 1. Subfield-Order Divisibility and Irreducible Quadratic Existence -/

section SubfieldAndQuadratic

private lemma finite_subfield {F : Type*} [Field F] [Finite F] (F₀ : Subfield F) : Finite F₀ :=
  Finite.of_injective F₀.subtype F₀.subtype_injective

private lemma one_lt_natCard_subfield {F : Type*} [Field F] [Finite F] (F₀ : Subfield F) :
    1 < Nat.card F₀ := by
  have : Finite F₀ := finite_subfield F₀; let _ := Fintype.ofFinite F₀
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private lemma odd_card_add_one {F : Type*} [Field F] [Fintype F] [CharP F 2] :
    Odd (Fintype.card F + 1) := by
  obtain ⟨n, -, hcard⟩ := FiniteField.card F 2
  rw [hcard]; exact (even_two.pow_of_ne_zero n.ne_zero).add_one

private lemma two_pow_of_dvd_card {F : Type*} [Field F] [Fintype F] [CharP F 2] {t : ℕ}
    (ht : 1 < t) (hdvd : t ∣ Fintype.card F) : ∃ a : ℕ, 1 ≤ a ∧ t = 2 ^ a := by
  obtain ⟨n, -, hcard⟩ := FiniteField.card F 2
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hcard ▸ hdvd)
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; norm_num at ht
  exact ⟨a, ha, rfl⟩

private lemma odd_sub_one_of_dvd_card {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (F₀ : Subfield F) (hdvd : Nat.card F₀ ∣ Fintype.card F) : Odd (Nat.card F₀ - 1) := by
  obtain ⟨a, ha, hpow⟩ := two_pow_of_dvd_card (one_lt_natCard_subfield F₀) hdvd
  rw [hpow]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [pow_add, pow_one, mul_comm _ 2]; exact ⟨2 ^ k - 1, by omega⟩

private lemma X_pow_sub_one_dvd_of_dvd {F : Type*} [CommRing F] {a b : ℕ} (h : a ∣ b) :
    (X ^ a - 1 : F[X]) ∣ (X ^ b - 1 : F[X]) := by
  obtain ⟨k, rfl⟩ := h; refine ⟨∑ i ∈ Finset.range k, (X ^ a) ^ i, ?_⟩
  rw [pow_mul, ← geom_sum_mul (X ^ a) k, mul_comm]

/-- For any subfield `F₀ ≤ F` of a finite field `F` of characteristic `2`, `|F₀|` divides `|F|`,
`|F₀| - 1` divides `|F| - 1`, and `|F| + 1` is coprime to `|F₀| - 1`. -/
theorem subfield_card_dvd_and_sub_one_dvd {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (F₀ : Subfield F) :
    Nat.card F₀ ∣ Fintype.card F ∧
      (Nat.card F₀ - 1) ∣ (Fintype.card F - 1) ∧
      Nat.Coprime (Fintype.card F + 1) (Nat.card F₀ - 1) := by
  have : Finite F₀ := finite_subfield F₀; let _ := Fintype.ofFinite F₀
  have hpow : Fintype.card F = (Nat.card F₀) ^ Module.finrank F₀ F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F₀) (V := F)]
  have hdvd : Nat.card F₀ ∣ Fintype.card F := by
    rw [hpow]; exact dvd_pow_self _ (Module.finrank_pos (R := F₀) (M := F)).ne'
  have hdvd1 : (Nat.card F₀ - 1) ∣ (Fintype.card F - 1) := by
    classical
    let φ : F₀ˣ →* Fˣ := Units.map F₀.subtype.toMonoidHom
    have hcard_range : Nat.card φ.range = Nat.card F₀ - 1 := by
      change Nat.card (Set.range φ) = Nat.card F₀ - 1
      rw [Nat.card_range_of_injective (Units.map_injective F₀.subtype_injective),
        Nat.card_eq_fintype_card (α := F₀ˣ), Fintype.card_units, Nat.card_eq_fintype_card]
    have hsub := Subgroup.card_subgroup_dvd_card φ.range
    rwa [hcard_range, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at hsub
  have hcop_q : Nat.Coprime (Fintype.card F + 1) (Fintype.card F - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (Fintype.card F + 1) (Fintype.card F - 1)
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hd1 := Nat.gcd_dvd_left (Fintype.card F + 1) (Fintype.card F - 1)
    have hd2 : (d : ℤ) ∣ 2 := by
      have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by zify [hq1]
      rw [show (2 : ℤ) = ((Fintype.card F : ℤ) + 1) - ((Fintype.card F : ℤ) - 1) by ring]
      exact dvd_sub (Int.natCast_dvd.mpr hd1) (hcast ▸ Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
    have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp hd2)
    obtain ⟨m, hm⟩ := odd_card_add_one.of_dvd_nat hd1
    omega
  exact ⟨hdvd, hdvd1, hcop_q.coprime_dvd_right hdvd1⟩

/-- If `1 < t` divides `|F|` and `t - 1` divides `|F| - 1` (`char F = 2`), then `F` contains a
subfield `F₀` of order `t` (namely `{x : F | x ^ t = x}`). -/
theorem exists_subfield_of_card_dvd_of_sub_one_dvd {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {t : ℕ} (ht : 1 < t) (hdvd : t ∣ Fintype.card F) (hdvd1 : (t - 1) ∣ (Fintype.card F - 1)) :
    ∃ F₀ : Subfield F, Nat.card F₀ = t := by
  classical
  have hpow_add (k : ℕ) (x y : F) : (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul, ← pow_succ]
  obtain ⟨a, ha, rfl⟩ := two_pow_of_dvd_card ht hdvd
  have htwo_dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  let F₀ : Subfield F :=
    { carrier := {x : F | x ^ (2 ^ a) = x}
      zero_mem' := zero_pow (by positivity)
      one_mem' := one_pow _
      add_mem' := fun hx hy ↦ by change (_ + _) ^ _ = _; rw [hpow_add, hx, hy]
      neg_mem' := fun {x} hx ↦ by change (-x) ^ _ = _; rw [CharTwo.neg_eq]; exact hx
      mul_mem' := fun hx hy ↦ by change (_ * _) ^ _ = _; rw [mul_pow, hx, hy]
      inv_mem' := fun {x} hx ↦ by change x⁻¹ ^ (2 ^ a) = x⁻¹; rw [inv_pow, hx] }
  refine ⟨F₀, ?_⟩
  let P : F[X] := X ^ (2 ^ a) - X
  have hP_ne : P ≠ 0 := X_pow_sub_X_ne_zero ht
  have hP_deg : P.natDegree = 2 ^ a := by
    dsimp [P]; rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt] <;> simp [ht]
  have hP_deriv : P.derivative = -1 := by
    have hcast : ((2 ^ a : ℕ) : F) = 0 := by
      obtain ⟨k, hk⟩ := htwo_dvd
      rw [hk, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero (R := F), zero_mul]
    simp [P, derivative_X_pow, hcast]
  have hP_sep : P.Separable := ⟨0, -1, by rw [hP_deriv]; ring⟩
  have hP_dvd : P ∣ X ^ Fintype.card F - X := by
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos; have ht1 : 1 ≤ 2 ^ a := ht.le
    rw [show P = X * (X ^ (2 ^ a - 1) - 1) by
        dsimp [P]; rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel ht1],
      show (X ^ Fintype.card F - X : F[X]) = X * (X ^ (Fintype.card F - 1) - 1) by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hq]]
    exact mul_dvd_mul_left X (X_pow_sub_one_dvd_of_dvd hdvd1)
  have hF_split : (X ^ Fintype.card F - X : F[X]).Splits := by
    simpa [Algebra.algebraMap_self] using (FiniteField.isSplittingField_sub F F).splits
  have hP_split : P.Splits := hF_split.of_dvd (X_pow_sub_X_ne_zero Fintype.one_lt_card) hP_dvd
  have hroots_card : P.roots.card = 2 ^ a := by
    rw [← hP_deg, Polynomial.Splits.natDegree_eq_card_roots hP_split]
  have hbij : (F₀ : Set F) = (P.roots.toFinset : Set F) := by
    ext x
    simp only [SetLike.mem_coe, Multiset.mem_toFinset, mem_roots hP_ne,
      Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero, P]
    rfl
  change Nat.card (F₀ : Set F) = 2 ^ a
  rw [Nat.card_coe_set_eq (F₀ : Set F), hbij, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hP_sep), hroots_card]

/-- Over every finite field `F`, there exists `δ : F` such that `X ^ 2 + δ X + 1` is irreducible
over `F`. -/
theorem exists_irreducible_quad_trace (F : Type*) [Field F] [Finite F] :
    ∃ δ : F, Irreducible (Polynomial.X ^ 2 + Polynomial.C δ * Polynomial.X + 1 : Polynomial F) := by
  classical
  let _ := Fintype.ofFinite F
  let f : Fˣ → F := fun t ↦ (t : F) + ((t⁻¹ : Fˣ) : F)
  have hnsurj : ¬ Function.Surjective f := fun hsurj ↦ by
    have hle := Fintype.card_le_of_surjective f hsurj
    rw [Fintype.card_units] at hle; have := Fintype.card_pos (α := F); omega
  rw [Function.Surjective] at hnsurj; push Not at hnsurj
  obtain ⟨δ, hδ⟩ := hnsurj
  refine ⟨δ, Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ ?_⟩
  · have hdeg : (X ^ 2 + C δ * X + 1 : F[X]).natDegree = 2 := by compute_degree!
    rw [hdeg]; decide
  · have hr_eq : r ^ 2 + δ * r + 1 = 0 := by simpa [Polynomial.IsRoot.def] using hr
    have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hr_eq
    refine hδ (-(Units.mk0 r hr0)) ?_
    have hinv : r⁻¹ = -(r + δ) := by field_simp [hr0]; linear_combination hr_eq
    simp only [f, Units.val_neg, inv_neg, Units.val_inv_eq_inv_val, Units.val_mk0, hinv]; ring

end SubfieldAndQuadratic

/-! ### 2. Denniston Cyclic Matrix Group `G = G₁ × G₂` (Section 4) -/

section DennistonGroupSection

private lemma mul_g1_matrix {F : Type*} [Field F] {δ a₁ b₁ a₂ b₂ : F} :
    !![a₁ + δ * b₁, b₁; b₁, a₁] * !![a₂ + δ * b₂, b₂; b₂, a₂] =
      !![(a₁ * a₂ + b₁ * b₂) + δ * (a₁ * b₂ + b₁ * a₂ + δ * b₁ * b₂),
          a₁ * b₂ + b₁ * a₂ + δ * b₁ * b₂;
        a₁ * b₂ + b₁ * a₂ + δ * b₁ * b₂, a₁ * a₂ + b₁ * b₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma g1_norm_mul {F : Type*} [Field F] [CharP F 2] {δ a₁ b₁ a₂ b₂ : F}
    (h₁ : a₁ ^ 2 + δ * a₁ * b₁ + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + δ * a₂ * b₂ + b₂ ^ 2 = 1) :
    (a₁ * a₂ + b₁ * b₂) ^ 2 + δ * (a₁ * a₂ + b₁ * b₂) * (a₁ * b₂ + b₁ * a₂ + δ * b₁ * b₂) +
      (a₁ * b₂ + b₁ * a₂ + δ * b₁ * b₂) ^ 2 = 1 := by
  linear_combination (a₂ ^ 2 + δ * a₂ * b₂ + b₂ ^ 2) * h₁ + h₂ +
    (2 * a₁ * a₂ * b₁ * b₂ + δ ^ 2 * b₁ ^ 2 * b₂ ^ 2 + δ * a₁ * b₁ * b₂ ^ 2 +
      δ * b₁ ^ 2 * a₂ * b₂) * CharTwo.two_eq_zero (R := F)

private lemma g1_matrix_mul_inv {F : Type*} [Field F] [CharP F 2] {δ a b : F}
    (h : a ^ 2 + δ * a * b + b ^ 2 = 1) :
    !![a + δ * b, b; b, a] * !![(a + δ * b) + δ * b, b; b, a + δ * b] = 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h + (δ * a * b + δ ^ 2 * b ^ 2) * h2
  · linear_combination (a * b + δ * b ^ 2) * h2
  · linear_combination (a * b + δ * b ^ 2) * h2
  · linear_combination h

private lemma g1_norm_inv {F : Type*} [Field F] [CharP F 2] {δ a b : F}
    (h : a ^ 2 + δ * a * b + b ^ 2 = 1) :
    (a + δ * b) ^ 2 + δ * (a + δ * b) * b + b ^ 2 = 1 := by
  linear_combination h + (δ * a * b + δ ^ 2 * b ^ 2) * CharTwo.two_eq_zero (R := F)

private lemma add_delta_self {F : Type*} [Field F] [CharP F 2] (a δ b : F) :
    a + δ * b + δ * b = a := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Subgroup `G₁` of `GL (Fin 2) F` consisting of matrices `!![a + δ * b, b; b, a]` with
`a ^ 2 + δ * a * b + b ^ 2 = 1` (Section 4). -/
def dennistonG1Subgroup (F : Type*) [Field F] [CharP F 2] {δ : F}
    (_ : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) : Subgroup (GL (Fin 2) F) where
  carrier := {g : GL (Fin 2) F | ∃ a b : F, a ^ 2 + δ * a * b + b ^ 2 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) F) = !![a + δ * b, b; b, a]}
  one_mem' := ⟨1, 0, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨a₁, b₁, h₁, hg₁⟩ ⟨a₂, b₂, h₂, hg₂⟩
    refine ⟨a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂ + δ * b₁ * b₂, g1_norm_mul h₁ h₂, ?_⟩
    change (g₁ : Matrix (Fin 2) (Fin 2) F) * (g₂ : Matrix (Fin 2) (Fin 2) F) = _
    rw [hg₁, hg₂, mul_g1_matrix]
  inv_mem' := by
    rintro g ⟨a, b, h, hg⟩; refine ⟨a + δ * b, b, g1_norm_inv h, ?_⟩
    have hinv : (g : Matrix (Fin 2) (Fin 2) F) * !![(a + δ * b) + δ * b, b; b, a + δ * b] = 1 :=
      hg ▸ g1_matrix_mul_inv h
    rw [Matrix.GeneralLinearGroup.coe_inv]; exact Matrix.inv_eq_right_inv hinv

theorem dennistonG1Subgroup_def (F : Type*) [Field F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) :
    (dennistonG1Subgroup F hirr : Set (GL (Fin 2) F)) =
      {g : GL (Fin 2) F | ∃ a b : F, a ^ 2 + δ * a * b + b ^ 2 = 1 ∧
        (g : Matrix (Fin 2) (Fin 2) F) = !![a + δ * b, b; b, a]} := (rfl)

@[simp, grind =]
theorem mem_dennistonG1Subgroup {F : Type*} [Field F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) {g : GL (Fin 2) F} :
    g ∈ dennistonG1Subgroup F hirr ↔ ∃ a b : F, a ^ 2 + δ * a * b + b ^ 2 = 1 ∧
      (g : Matrix (Fin 2) (Fin 2) F) = !![a + δ * b, b; b, a] := Iff.rfl

/-- Subgroup `G₂` of `GL (Fin 2) F` consisting of scalar matrices `!![c, 0; 0, c]` with
`c ∈ F₀`, `c ≠ 0` (Section 4). -/
def dennistonG2Subgroup (F : Type*) [Field F] (F₀ : Subfield F) : Subgroup (GL (Fin 2) F) where
  carrier := {g : GL (Fin 2) F | ∃ c ∈ F₀, c ≠ 0 ∧
    (g : Matrix (Fin 2) (Fin 2) F) = !![c, 0; 0, c]}
  one_mem' := ⟨1, F₀.one_mem, one_ne_zero, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨c₁, hc₁, h₁0, hg₁⟩ ⟨c₂, hc₂, h₂0, hg₂⟩
    refine ⟨c₁ * c₂, F₀.mul_mem hc₁ hc₂, mul_ne_zero h₁0 h₂0, ?_⟩
    change (g₁ : Matrix (Fin 2) (Fin 2) F) * (g₂ : Matrix (Fin 2) (Fin 2) F) = _
    rw [hg₁, hg₂]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_mem' := by
    rintro g ⟨c, hc, hc0, hg⟩; refine ⟨c⁻¹, F₀.inv_mem hc, inv_ne_zero hc0, ?_⟩
    have hmul : (g : Matrix (Fin 2) (Fin 2) F) * !![c⁻¹, 0; 0, c⁻¹] = 1 := by
      rw [hg]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hc0]
    rw [Matrix.GeneralLinearGroup.coe_inv]; exact Matrix.inv_eq_right_inv hmul

theorem dennistonG2Subgroup_def (F : Type*) [Field F] (F₀ : Subfield F) :
    (dennistonG2Subgroup F F₀ : Set (GL (Fin 2) F)) =
      {g : GL (Fin 2) F | ∃ c ∈ F₀, c ≠ 0 ∧
        (g : Matrix (Fin 2) (Fin 2) F) = !![c, 0; 0, c]} := (rfl)

@[simp, grind =]
theorem mem_dennistonG2Subgroup {F : Type*} [Field F] {F₀ : Subfield F} {g : GL (Fin 2) F} :
    g ∈ dennistonG2Subgroup F F₀ ↔ ∃ c ∈ F₀, c ≠ 0 ∧
      (g : Matrix (Fin 2) (Fin 2) F) = !![c, 0; 0, c] := Iff.rfl

/-- Denniston cyclic matrix group `G = G₁ ⊔ G₂ ≤ GL (Fin 2) F` (Section 4). -/
def dennistonGroup (F : Type*) [Field F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (F₀ : Subfield F) : Subgroup (GL (Fin 2) F) :=
  dennistonG1Subgroup F hirr ⊔ dennistonG2Subgroup F F₀

theorem dennistonGroup_def (F : Type*) [Field F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (F₀ : Subfield F) :
    dennistonGroup F hirr F₀ = dennistonG1Subgroup F hirr ⊔ dennistonG2Subgroup F F₀ := (rfl)

private noncomputable def g1MatrixOfPair {F : Type*} [Field F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (a b : F)
    (h : a ^ 2 + δ * a * b + b ^ 2 = 1) : dennistonG1Subgroup F hirr :=
  ⟨⟨!![a + δ * b, b; b, a], !![(a + δ * b) + δ * b, b; b, a + δ * b], g1_matrix_mul_inv h, by
      have hi := g1_matrix_mul_inv (g1_norm_inv h); simp only [add_delta_self] at hi ⊢; exact hi⟩,
    ⟨a, b, h, rfl⟩⟩

section AdjoinRootHelpers

variable {F : Type*} [Field F] [CharP F 2] {δ : F}
  [Fact (Irreducible (X ^ 2 + C δ * X + 1 : F[X]))]

omit [CharP F 2] in
private lemma adjoinRoot_quad_finrank :
    Module.finrank F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) = 2 := by
  have hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X]) := Fact.out
  have hdeg : (X ^ 2 + C δ * X + 1 : F[X]).natDegree = 2 := by compute_degree!
  have hdim := (AdjoinRoot.powerBasis hirr.ne_zero).finrank
  rwa [AdjoinRoot.powerBasis_dim, hdeg] at hdim

private lemma adjoinRoot_quad_unitCircle :
    let K := AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])
    let u : K := AdjoinRoot.root _
    u ∉ Set.range (algebraMap F K) ∧ u ^ 2 = algebraMap F K δ * u + 1 ∧
      ∀ a b x y : F,
        (algebraMap F K (a + δ * b) + b • u) * (algebraMap F K x + y • u) =
          algebraMap F K ((a + δ * b) * x + b * y) + (b * x + a * y) • u := by
  have hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X]) := Fact.out
  let K := AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])
  let u : K := AdjoinRoot.root _
  have hu_root : aeval u (X ^ 2 + C δ * X + 1 : F[X]) = 0 := AdjoinRoot.eval₂_root _
  have hu_eq : u ^ 2 + algebraMap F K δ * u + 1 = 0 := by
    simpa [aeval_add, aeval_mul, aeval_C, aeval_X] using hu_root
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have hu_sq : u ^ 2 = algebraMap F K δ * u + 1 := by rw [← CharTwo.add_eq_zero, ← hu_eq]; ring
  have hu_notF : u ∉ Set.range (algebraMap F K) := by
    rintro ⟨t, ht⟩
    have hroot : (X ^ 2 + C δ * X + 1 : F[X]).IsRoot t := by
      rw [Polynomial.IsRoot.def]; apply (algebraMap F K).injective
      rw [map_zero, ← Polynomial.eval₂_at_apply, ← aeval_def, ht]; exact hu_root
    have hdeg : (X ^ 2 + C δ * X + 1 : F[X]).natDegree = 2 := by compute_degree!
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hirr.isUnit_or_isUnit hq with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1; rw [natDegree_X_sub_C] at this; omega
    · have := natDegree_mul (X_sub_C_ne_zero t) h2.ne_zero
      rw [← hq, hdeg, natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit h2] at this; omega
  refine ⟨hu_notF, hu_sq, fun a b x y ↦ ?_⟩
  simp only [Algebra.smul_def, map_add, map_mul]
  linear_combination (algebraMap F K b * algebraMap F K y) * hu_sq +
    (algebraMap F K δ * algebraMap F K b * algebraMap F K y * u) * CharTwo.two_eq_zero (R := K)

private lemma norm_adjoinRoot_quad (x y : F) :
    let K := AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])
    let u : K := AdjoinRoot.root _
    Algebra.norm F (algebraMap F K x + y • u) = x ^ 2 + δ * x * y + y ^ 2 := by
  let K := AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])
  let u : K := AdjoinRoot.root _
  have hKF : Module.finrank F K = 2 := adjoinRoot_quad_finrank (F := F) (δ := δ)
  obtain ⟨hu_notF, _, hmul⟩ := adjoinRoot_quad_unitCircle (F := F) (δ := δ)
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  let B := polarBasis hu_notF hKF
  have hnorm_eq : Algebra.norm F (algebraMap F K x + y • u) =
      (Algebra.lmul F K (algebraMap F K x + y • u)).det := rfl
  dsimp only; rw [hnorm_eq, ← LinearMap.det_toMatrix B]
  let a := x + δ * y
  have hx_eq : x = a + δ * y := (add_delta_self x δ y).symm
  have hmat : LinearMap.toMatrix B B (Algebra.lmul F K (algebraMap F K x + y • u)) =
      !![a + δ * y, y; y, a] := by
    ext i j; rw [LinearMap.toMatrix_apply]
    change B.repr ((algebraMap F K x + y • u) * B j) i = _
    fin_cases j
    · change ((polarBasis hu_notF hKF).repr
          ((algebraMap F K x + y • u) * polarBasis hu_notF hKF 0)) i = _
      rw [polarBasis_zero, mul_one, hx_eq]
      have hr := polarBasis_repr_add_smul hu_notF hKF (a + δ * y) y
      fin_cases i <;> [exact hr.1; exact hr.2]
    · change ((polarBasis hu_notF hKF).repr
          ((algebraMap F K x + y • u) * polarBasis hu_notF hKF 1)) i = _
      rw [polarBasis_one]
      have heq : (algebraMap F K x + y • u) * u = algebraMap F K y + a • u := by
        simpa only [K, u, hx_eq, map_zero, zero_add, one_smul, mul_zero, mul_one, add_zero] using
          hmul a y 0 1
      rw [heq]; have hr := polarBasis_repr_add_smul hu_notF hKF y a
      fin_cases i <;> [exact hr.1; exact hr.2]
  rw [hmat, Matrix.det_fin_two_of, hx_eq]
  linear_combination -(y ^ 2 + δ * a * y + δ ^ 2 * y ^ 2) * CharTwo.two_eq_zero (R := F)

private noncomputable def g1ToUC
    (g : dennistonG1Subgroup F (Fact.out : Irreducible (X ^ 2 + C δ * X + 1 : F[X]))) :
    unitCircleSubgroup F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) :=
  let M : Matrix (Fin 2) (Fin 2) F := (g.1 : Matrix (Fin 2) (Fin 2) F)
  let b : F := M 1 0; let a : F := M 1 1
  have hmem : a ^ 2 + δ * a * b + b ^ 2 = 1 := by
    obtain ⟨a', b', h', hg'⟩ := g.2
    have hb : b = b' := by dsimp [b, M]; rw [hg']; rfl
    have ha : a = a' := by dsimp [a, M]; rw [hg']; rfl
    rw [ha, hb]; exact h'
  have hnorm : Algebra.norm F (algebraMap F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X]))
      (a + δ * b) + b • AdjoinRoot.root (X ^ 2 + C δ * X + 1 : F[X])) = 1 := by
    rw [norm_adjoinRoot_quad]; exact g1_norm_inv hmem
  have : Module.Finite F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) :=
    Module.finite_of_finrank_pos (by rw [adjoinRoot_quad_finrank (F := F) (δ := δ)]; decide)
  have hne0 : algebraMap F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) (a + δ * b) +
      b • AdjoinRoot.root (X ^ 2 + C δ * X + 1 : F[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, Algebra.norm_zero] at hnorm; exact zero_ne_one hnorm
  ⟨Units.mk0 _ hne0, mem_unitCircleSubgroup.mpr (by simpa using hnorm)⟩

private lemma g1ToUC_val
    {g : dennistonG1Subgroup F (Fact.out : Irreducible (X ^ 2 + C δ * X + 1 : F[X]))}
    {a b : F} (hg : (g.1 : Matrix (Fin 2) (Fin 2) F) = !![a + δ * b, b; b, a]) :
    ((g1ToUC (F := F) (δ := δ) g :
        (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X]))ˣ) :
      AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) =
      algebraMap F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) (a + δ * b) +
        b • AdjoinRoot.root (X ^ 2 + C δ * X + 1 : F[X]) := by
  have ha : (g.1 : Matrix (Fin 2) (Fin 2) F) 1 1 = a := by rw [hg]; rfl
  have hb : (g.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = b := by rw [hg]; rfl
  change algebraMap F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X]))
      ((g.1 : Matrix (Fin 2) (Fin 2) F) 1 1 + δ * (g.1 : Matrix (Fin 2) (Fin 2) F) 1 0) +
    ((g.1 : Matrix (Fin 2) (Fin 2) F) 1 0) •
      AdjoinRoot.root (X ^ 2 + C δ * X + 1 : F[X]) = _
  rw [ha, hb]

private noncomputable def ucToG1Pair
    (v : unitCircleSubgroup F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X]))) : F × F :=
  let K := AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])
  let hKF : Module.finrank F K = 2 := adjoinRoot_quad_finrank (F := F) (δ := δ)
  let hu := (adjoinRoot_quad_unitCircle (F := F) (δ := δ)).1
  let _ : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  let b : F := (polarBasis hu hKF).repr ((v : Kˣ) : K) 1
  ((polarBasis hu hKF).repr ((v : Kˣ) : K) 0 + δ * b, b)

private lemma ucToG1Pair_eq
    (v : unitCircleSubgroup F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X]))) :
    ((v : (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X]))ˣ) :
        AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) =
      algebraMap F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X]))
          ((ucToG1Pair (F := F) (δ := δ) v).1 + δ * (ucToG1Pair (F := F) (δ := δ) v).2) +
        (ucToG1Pair (F := F) (δ := δ) v).2 •
          AdjoinRoot.root (X ^ 2 + C δ * X + 1 : F[X]) := by
  let K := AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])
  have hKF : Module.finrank F K = 2 := adjoinRoot_quad_finrank (F := F) (δ := δ)
  have hu := (adjoinRoot_quad_unitCircle (F := F) (δ := δ)).1
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  dsimp only [ucToG1Pair]; rw [add_delta_self]; exact eq_polarBasis_repr hu hKF _

private noncomputable def ucToG1
    (v : unitCircleSubgroup F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X]))) :
    dennistonG1Subgroup F (Fact.out : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) :=
  let p := ucToG1Pair (F := F) (δ := δ) v
  have hnorm : p.1 ^ 2 + δ * p.1 * p.2 + p.2 ^ 2 = 1 := by
    have hv1 := mem_unitCircleSubgroup.mp v.2
    rw [ucToG1Pair_eq v, norm_adjoinRoot_quad] at hv1
    have h2 := g1_norm_inv hv1; rwa [add_delta_self] at h2
  g1MatrixOfPair Fact.out p.1 p.2 hnorm

private lemma ucToG1_mat
    (v : unitCircleSubgroup F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X]))) :
    ((ucToG1 (F := F) (δ := δ) v).1 : Matrix (Fin 2) (Fin 2) F) =
      !![(ucToG1Pair (F := F) (δ := δ) v).1 + δ * (ucToG1Pair (F := F) (δ := δ) v).2,
          (ucToG1Pair (F := F) (δ := δ) v).2;
        (ucToG1Pair (F := F) (δ := δ) v).2, (ucToG1Pair (F := F) (δ := δ) v).1] := rfl

private noncomputable def dennistonG1MulEquiv :
    dennistonG1Subgroup F (Fact.out : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) ≃*
      unitCircleSubgroup F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) where
  toFun := g1ToUC
  invFun := ucToG1
  left_inv g := by
    obtain ⟨a, b, _, hg⟩ := g.2; apply Subtype.ext; apply Units.ext; rw [ucToG1_mat, hg]
    have hKF := adjoinRoot_quad_finrank (F := F) (δ := δ)
    have hu := (adjoinRoot_quad_unitCircle (F := F) (δ := δ)).1
    have : Module.Finite F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) :=
      Module.finite_of_finrank_pos (by omega)
    have hr := polarBasis_repr_add_smul hu hKF (a + δ * b) b
    have hp2 : (ucToG1Pair (F := F) (δ := δ) (g1ToUC g)).2 = b := by
      dsimp only [ucToG1Pair]; rw [g1ToUC_val hg, hr.2]
    have hp1 : (ucToG1Pair (F := F) (δ := δ) (g1ToUC g)).1 = a := by
      dsimp only [ucToG1Pair]; rw [g1ToUC_val hg, hr.1, hr.2, add_delta_self]
    rw [hp1, hp2]
  right_inv v := by
    apply Subtype.ext; apply Units.ext
    rw [g1ToUC_val (ucToG1_mat (F := F) (δ := δ) v), ← ucToG1Pair_eq v]
  map_mul' g₁ g₂ := by
    obtain ⟨a₁, b₁, _, hg₁⟩ := g₁.2; obtain ⟨a₂, b₂, _, hg₂⟩ := g₂.2
    have hprod : (((g₁ * g₂).1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        !![(a₁ * a₂ + b₁ * b₂) + δ * (a₁ * b₂ + b₁ * a₂ + δ * b₁ * b₂),
            a₁ * b₂ + b₁ * a₂ + δ * b₁ * b₂;
          a₁ * b₂ + b₁ * a₂ + δ * b₁ * b₂, a₁ * a₂ + b₁ * b₂] := by
      change (g₁.1 : Matrix (Fin 2) (Fin 2) F) * (g₂.1 : Matrix (Fin 2) (Fin 2) F) = _
      rw [hg₁, hg₂, mul_g1_matrix]
    apply Subtype.ext; apply Units.ext
    let K := AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])
    change ((g1ToUC (g₁ * g₂) : Kˣ) : K) = ((g1ToUC g₁ : Kˣ) : K) * ((g1ToUC g₂ : Kˣ) : K)
    rw [g1ToUC_val hprod, g1ToUC_val hg₁, g1ToUC_val hg₂,
      (adjoinRoot_quad_unitCircle (F := F) (δ := δ)).2.2 a₁ b₁ (a₂ + δ * b₂) b₂]
    congr 2 <;> ring

end AdjoinRootHelpers

/-- `G₁` is a cyclic group when `F` is finite. -/
theorem isCyclic_dennistonG1Subgroup {F : Type*} [Field F] [Finite F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) : IsCyclic (dennistonG1Subgroup F hirr) := by
  let _ : Fact (Irreducible (X ^ 2 + C δ * X + 1 : F[X])) := ⟨hirr⟩
  have hKF : Module.finrank F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) = 2 :=
    adjoinRoot_quad_finrank (F := F) (δ := δ)
  have : Module.Finite F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) :=
    Module.finite_of_finrank_pos (by omega)
  have : Finite (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])) := Module.finite_of_finite F
  have : IsCyclic (unitCircleSubgroup F (AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X]))) :=
    isCyclic_unitCircleSubgroup
  exact isCyclic_of_surjective _ (dennistonG1MulEquiv (F := F) (δ := δ)).symm.surjective

/-- `G₁` has order `|F| + 1`. -/
theorem natCard_dennistonG1Subgroup {F : Type*} [Field F] [Fintype F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) :
    Nat.card (dennistonG1Subgroup F hirr) = Fintype.card F + 1 := by
  let _ : Fact (Irreducible (X ^ 2 + C δ * X + 1 : F[X])) := ⟨hirr⟩
  rw [Nat.card_congr (dennistonG1MulEquiv (F := F) (δ := δ)).toEquiv,
    natCard_unitCircleSubgroup (adjoinRoot_quad_finrank (F := F) (δ := δ))]

private def dennistonG2MulEquiv (F : Type*) [Field F] (F₀ : Subfield F) :
    F₀ˣ ≃* dennistonG2Subgroup F F₀ where
  toFun u :=
    let c : F := ((u : F₀) : F)
    have hc0 : c ≠ 0 := Subtype.coe_injective.ne u.ne_zero
    ⟨⟨!![c, 0; 0, c], !![c⁻¹, 0; 0, c⁻¹],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc0],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc0]⟩,
      ⟨c, (u : F₀).2, hc0, rfl⟩⟩
  invFun g :=
    let c : F := (g.1 : Matrix (Fin 2) (Fin 2) F) 0 0
    have hc : c ∈ F₀ ∧ c ≠ 0 := by
      obtain ⟨c', hc', hc'0, hg'⟩ := g.2
      have hcc : c = c' := by dsimp [c]; rw [hg']; rfl
      exact ⟨hcc ▸ hc', hcc ▸ hc'0⟩
    Units.mk0 ⟨c, hc.1⟩ (fun h ↦ hc.2 (congrArg Subtype.val h))
  left_inv u := by apply Units.ext; apply Subtype.ext; rfl
  right_inv g := by
    obtain ⟨c, _, _, hg⟩ := g.2
    apply Subtype.ext; apply Units.ext
    change !![(g.1 : Matrix (Fin 2) (Fin 2) F) 0 0, 0;
      0, (g.1 : Matrix (Fin 2) (Fin 2) F) 0 0] = (g.1 : Matrix (Fin 2) (Fin 2) F)
    rw [hg]; rfl
  map_mul' u₁ u₂ := by
    apply Subtype.ext; apply Units.ext
    change !![((u₁ : F₀) : F) * ((u₂ : F₀) : F), 0;
        0, ((u₁ : F₀) : F) * ((u₂ : F₀) : F)] =
      !![((u₁ : F₀) : F), 0; 0, ((u₁ : F₀) : F)] * !![((u₂ : F₀) : F), 0; 0, ((u₂ : F₀) : F)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `G₂` is a cyclic group when `F` is finite. -/
theorem isCyclic_dennistonG2Subgroup {F : Type*} [Field F] [Finite F] (F₀ : Subfield F) :
    IsCyclic (dennistonG2Subgroup F F₀) := by
  have : Finite F₀ := finite_subfield F₀
  let _ := Fintype.ofFinite F₀
  exact isCyclic_of_surjective _ (dennistonG2MulEquiv F F₀).surjective

/-- `G₂` has order `|F₀| - 1`. -/
theorem natCard_dennistonG2Subgroup {F : Type*} [Field F] [Finite F] (F₀ : Subfield F) :
    Nat.card (dennistonG2Subgroup F F₀) = Nat.card F₀ - 1 := by
  have : Finite F₀ := finite_subfield F₀
  classical
  let _ := Fintype.ofFinite F₀
  rw [← Nat.card_congr (dennistonG2MulEquiv F F₀).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_units, Nat.card_eq_fintype_card]

private lemma dennistonG1_comm_dennistonG2 {F : Type*} [Field F] {F₀ : Subfield F}
    {g₁ g₂ : GL (Fin 2) F} (hg₂ : g₂ ∈ dennistonG2Subgroup F F₀) : g₁ * g₂ = g₂ * g₁ := by
  obtain ⟨c, _, _, hg₂_eq⟩ := hg₂
  apply Units.ext
  change (g₁ : Matrix (Fin 2) (Fin 2) F) * (g₂ : Matrix (Fin 2) (Fin 2) F) =
    (g₂ : Matrix (Fin 2) (Fin 2) F) * (g₁ : Matrix (Fin 2) (Fin 2) F)
  rw [hg₂_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma dennistonG1_disjoint_dennistonG2 {F : Type*} [Field F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (F₀ : Subfield F) :
    Disjoint (dennistonG1Subgroup F hirr) (dennistonG2Subgroup F F₀) := by
  rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
  rintro g ⟨⟨a, b, hnorm, hg₁⟩, ⟨c, _, hc0, hg₂⟩⟩
  have hmat := hg₁.symm.trans hg₂
  have hb0 : b = 0 := by simpa using congrFun (congrFun hmat 0) 1
  have ha_eq : a = c := by simpa using congrFun (congrFun hmat 1) 1
  rw [hb0, ha_eq] at hnorm
  simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at hnorm
  have hc1 : c = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
    rw [CharTwo.sub_eq_add, CharTwo.add_sq, hnorm, one_pow, CharTwo.add_self_eq_zero]))
  apply Units.ext; change (g : Matrix (Fin 2) (Fin 2) F) = 1; rw [hg₂, hc1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Internal direct product isomorphism `(G₁ × G₂) ≃* G` (Section 4). -/
noncomputable def dennistonG1_mulEquiv_dennistonG2 (F : Type*) [Field F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (F₀ : Subfield F) :
    (dennistonG1Subgroup F hirr × dennistonG2Subgroup F F₀) ≃* dennistonGroup F hirr F₀ :=
  let G₁ := dennistonG1Subgroup F hirr
  let G₂ := dennistonG2Subgroup F F₀
  let φ : (G₁ × G₂) →* dennistonGroup F hirr F₀ :=
    { toFun := fun p ↦ ⟨(p.1 : GL (Fin 2) F) * (p.2 : GL (Fin 2) F),
        Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun p₁ p₂ ↦ by
        apply Subtype.ext
        change ((p₁.1 * p₂.1 : G₁) : GL (Fin 2) F) * ((p₁.2 * p₂.2 : G₂) : GL (Fin 2) F) =
          ((p₁.1 : GL (Fin 2) F) * (p₁.2 : GL (Fin 2) F)) *
            ((p₂.1 : GL (Fin 2) F) * (p₂.2 : GL (Fin 2) F))
        simp only [Subgroup.coe_mul, mul_assoc]
        rw [← mul_assoc (p₂.1 : GL (Fin 2) F), dennistonG1_comm_dennistonG2 p₁.2.2, mul_assoc] }
  have hinj : Function.Injective φ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have heq : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val h
    have hcross : (a₂.1)⁻¹ * a₁.1 = b₂.1 * (b₁.1)⁻¹ := by
      rw [← inv_mul_cancel_left a₂.1 (b₂.1 * (b₁.1)⁻¹), ← mul_assoc a₂.1, ← heq,
        mul_assoc a₁.1, mul_inv_cancel, mul_one]
    have hmem1 : (a₂.1)⁻¹ * a₁.1 ∈ G₁ := G₁.mul_mem (G₁.inv_mem a₂.2) a₁.2
    have hmem2 : (a₂.1)⁻¹ * a₁.1 ∈ G₂ := hcross ▸ G₂.mul_mem b₂.2 (G₂.inv_mem b₁.2)
    have hbot : (a₂.1)⁻¹ * a₁.1 = 1 :=
      Subgroup.mem_bot.mp <| (dennistonG1_disjoint_dennistonG2 hirr F₀).le_bot ⟨hmem1, hmem2⟩
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp hbot).symm)
      (Subtype.ext (mul_inv_eq_one.mp (hcross ▸ hbot)).symm)
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    rw [dennistonGroup_def, Subgroup.sup_eq_closure] at hg
    refine Subgroup.closure_induction
      (k := (G₁ : Set (GL (Fin 2) F)) ∪ (G₂ : Set (GL (Fin 2) F)))
      (p := fun x _ ↦ ∃ p : G₁ × G₂, (p.1 : GL (Fin 2) F) * p.2 = x)
      (fun x hx ↦ hx.elim (fun h1 ↦ ⟨(⟨x, h1⟩, 1), by simp⟩) (fun h2 ↦ ⟨(1, ⟨x, h2⟩), by simp⟩))
      ⟨(1, 1), by simp⟩
      (fun x y _ _ ⟨⟨x₁, x₂⟩, hx⟩ ⟨⟨y₁, y₂⟩, hy⟩ ↦ ⟨(x₁ * y₁, x₂ * y₂), by
        change (x₁.1 * y₁.1) * (x₂.1 * y₂.1) = x * y
        rw [← hx, ← hy, mul_assoc x₁.1, ← mul_assoc y₁.1,
          dennistonG1_comm_dennistonG2 x₂.2, mul_assoc, mul_assoc]⟩)
      (fun x _ ⟨⟨x₁, x₂⟩, hx⟩ ↦ ⟨(x₁⁻¹, x₂⁻¹), by
        dsimp only at hx; change (x₁.1)⁻¹ * (x₂.1)⁻¹ = x⁻¹
        rw [← hx, _root_.mul_inv_rev, (dennistonG1_comm_dennistonG2 (G₂.inv_mem x₂.2)).symm]⟩) hg
      |>.elim fun p hp ↦ ⟨p, Subtype.ext hp⟩
  MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

@[simp, grind =]
theorem dennistonG1_mulEquiv_dennistonG2_apply {F : Type*} [Field F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (F₀ : Subfield F)
    (p : dennistonG1Subgroup F hirr × dennistonG2Subgroup F F₀) :
    ((dennistonG1_mulEquiv_dennistonG2 F hirr F₀ p : dennistonGroup F hirr F₀) : GL (Fin 2) F) =
      (p.1 : GL (Fin 2) F) * (p.2 : GL (Fin 2) F) := (rfl)

/-- `G = G₁ × G₂` is cyclic when `F` is finite (Section 4). -/
theorem isCyclic_dennistonGroup {F : Type*} [Field F] [Finite F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (F₀ : Subfield F) :
    IsCyclic (dennistonGroup F hirr F₀) := by
  let _ := Fintype.ofFinite F
  have : IsCyclic (dennistonG1Subgroup F hirr) := isCyclic_dennistonG1Subgroup hirr
  have : IsCyclic (dennistonG2Subgroup F F₀) := isCyclic_dennistonG2Subgroup F₀
  obtain ⟨g₁, hg₁⟩ := IsCyclic.exists_generator (α := dennistonG1Subgroup F hirr)
  obtain ⟨g₂, hg₂⟩ := IsCyclic.exists_generator (α := dennistonG2Subgroup F F₀)
  have hord₁ : orderOf g₁ = Fintype.card F + 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₁, natCard_dennistonG1Subgroup]
  have hord₂ : orderOf g₂ = Nat.card F₀ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₂, natCard_dennistonG2Subgroup]
  have hcop : Nat.Coprime (orderOf g₁) (orderOf g₂) := by
    rw [hord₁, hord₂]; exact (subfield_card_dvd_and_sub_one_dvd F₀).2.2
  have hord_prod : orderOf (g₁, g₂) =
      Nat.card (dennistonG1Subgroup F hirr × dennistonG2Subgroup F F₀) := by
    rw [Prod.orderOf_mk, hcop.lcm_eq_mul, hord₁, hord₂, Nat.card_prod,
      natCard_dennistonG1Subgroup, natCard_dennistonG2Subgroup]
  have : IsCyclic (dennistonG1Subgroup F hirr × dennistonG2Subgroup F F₀) :=
    isCyclic_of_orderOf_eq_card (g₁, g₂) hord_prod
  exact isCyclic_of_surjective _ (dennistonG1_mulEquiv_dennistonG2 F hirr F₀).surjective

/-- `G = G₁ × G₂` has order `(|F| + 1)(|F₀| - 1)` (Section 4). -/
theorem natCard_dennistonGroup {F : Type*} [Field F] [Fintype F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (F₀ : Subfield F) :
    Nat.card (dennistonGroup F hirr F₀) = (Fintype.card F + 1) * (Nat.card F₀ - 1) := by
  rw [← Nat.card_congr (dennistonG1_mulEquiv_dennistonG2 F hirr F₀).toEquiv, Nat.card_prod,
    natCard_dennistonG1Subgroup, natCard_dennistonG2Subgroup]

private lemma g_act_embed_eq {F : Type*} [Field F] [CharP F 2] {δ : F}
    [Fact (Irreducible (X ^ 2 + C δ * X + 1 : F[X]))] (F₀ : Subfield F)
    (g₁ : dennistonG1Subgroup F (Fact.out : Irreducible (X ^ 2 + C δ * X + 1 : F[X])))
    (g₂ : dennistonG2Subgroup F F₀) (x y : F) :
    let K := AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])
    let u : K := AdjoinRoot.root _
    let M : Matrix (Fin 2) (Fin 2) F :=
      (g₁.1 : Matrix (Fin 2) (Fin 2) F) * (g₂.1 : Matrix (Fin 2) (Fin 2) F)
    algebraMap F K ((M *ᵥ ![x, y]) 0) + ((M *ᵥ ![x, y]) 1) • u =
      ((dennistonG1MulEquiv (F := F) (δ := δ) g₁ : Kˣ) : K) *
        algebraMap F K (((dennistonG2MulEquiv F F₀).symm g₂ : F₀) : F) *
        (algebraMap F K x + y • u) := by
  let K := AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])
  let u : K := AdjoinRoot.root _
  obtain ⟨a, b, _, hg₁⟩ := g₁.2; obtain ⟨c, _, _, hg₂⟩ := g₂.2
  have hc_eq : (((dennistonG2MulEquiv F F₀).symm g₂ : F₀) : F) = c := by
    dsimp [dennistonG2MulEquiv]; rw [hg₂]; rfl
  have hM : (g₁.1 : Matrix (Fin 2) (Fin 2) F) * (g₂.1 : Matrix (Fin 2) (Fin 2) F) =
      !![(a + δ * b) * c, b * c; b * c, a * c] := by
    rw [hg₁, hg₂]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hM0 : (((g₁.1 : Matrix (Fin 2) (Fin 2) F) * (g₂.1 : Matrix (Fin 2) (Fin 2) F)) *ᵥ
      ![x, y]) 0 = (a + δ * b) * (c * x) + b * (c * y) := by
    rw [hM, Matrix.mulVec_apply]; simp [dotProduct, Fin.sum_univ_two]; ring
  have hM1 : (((g₁.1 : Matrix (Fin 2) (Fin 2) F) * (g₂.1 : Matrix (Fin 2) (Fin 2) F)) *ᵥ
      ![x, y]) 1 = b * (c * x) + a * (c * y) := by
    rw [hM, Matrix.mulVec_apply]; simp [dotProduct, Fin.sum_univ_two]; ring
  change algebraMap F K _ + _ • u = ((g1ToUC g₁ : Kˣ) : K) * _ * _
  rw [hM0, hM1, g1ToUC_val hg₁, hc_eq, mul_assoc,
    show algebraMap F K c * (algebraMap F K x + y • u) =
      algebraMap F K (c * x) + (c * y) • u by simp only [Algebra.smul_def, mul_add, map_mul]; ring]
  exact ((adjoinRoot_quad_unitCircle (F := F) (δ := δ)).2.2 a b (c * x) (c * y)).symm

private lemma quad_form_eq_zero_iff' {F : Type*} [Field F] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (x y : F) :
    x ^ 2 + δ * x * y + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩
  by_cases hy : y = 0
  · subst hy; simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
    exact ⟨sq_eq_zero_iff.mp h, rfl⟩
  · exfalso
    have hroot : (X ^ 2 + C δ * X + 1 : F[X]).IsRoot (x * y⁻¹) := by
      rw [Polynomial.IsRoot.def]; simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
      calc (x * y⁻¹) ^ 2 + δ * (x * y⁻¹) + 1 = (x ^ 2 + δ * x * y + y ^ 2) * (y⁻¹) ^ 2 := by
            field_simp
        _ = 0 := by rw [h, zero_mul]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hdeg : (X ^ 2 + C δ * X + 1 : F[X]).natDegree = 2 := by compute_degree!
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at this; omega
    · have := natDegree_mul (X_sub_C_ne_zero (x * y⁻¹)) hu.ne_zero
      rw [← hq, hdeg, natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu] at this; omega

private lemma sq_bijective' {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Function.Bijective (fun x : F ↦ x ^ 2) :=
  ⟨fun x y h ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
    rw [CharTwo.sub_eq_add, CharTwo.add_sq, show x ^ 2 + y ^ 2 = 0 from by
      dsimp at h; rw [h, CharTwo.add_self_eq_zero]])),
    fun y ↦ let ⟨x, hx⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) y
      ⟨x, by dsimp only; rw [sq, ← hx]⟩⟩

/-- `G = G₁ × G₂` fixes `(0, 0)`, preserves `dennistonSet F δ (F₀ : Set F)`, and acts sharply
transitively (regularly) on `dennistonSet F δ (F₀ : Set F) \ {(0, 0)}` (Section 4). -/
theorem dennistonGroup_action_regular {F : Type*} [Field F] [Finite F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (F₀ : Subfield F) :
    let act : dennistonGroup F hirr F₀ → F × F → F × F := fun g p ↦
      (((g.1 : Matrix (Fin 2) (Fin 2) F) *ᵥ ![p.1, p.2]) 0,
        ((g.1 : Matrix (Fin 2) (Fin 2) F) *ᵥ ![p.1, p.2]) 1)
    (∀ g : dennistonGroup F hirr F₀, act g (0, 0) = (0, 0)) ∧
      (∀ g : dennistonGroup F hirr F₀, ∀ p ∈ dennistonSet F δ (F₀ : Set F),
        act g p ∈ dennistonSet F δ (F₀ : Set F)) ∧
      (∀ p ∈ dennistonSet F δ (F₀ : Set F) \ {(0, 0)},
        ∀ q ∈ dennistonSet F δ (F₀ : Set F) \ {(0, 0)},
          ∃! g : dennistonGroup F hirr F₀, act g p = q) := by
  intro act
  let _ : Fact (Irreducible (X ^ 2 + C δ * X + 1 : F[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ 2 + C δ * X + 1 : F[X])
  let u : K := AdjoinRoot.root _
  have hKF : Module.finrank F K = 2 := adjoinRoot_quad_finrank (F := F) (δ := δ)
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have hu_notF := (adjoinRoot_quad_unitCircle (F := F) (δ := δ)).1
  let e : F × F ≃ K :=
    { toFun := fun p ↦ algebraMap F K p.1 + p.2 • u
      invFun := fun w ↦ ((polarBasis hu_notF hKF).repr w 0, (polarBasis hu_notF hKF).repr w 1)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (polarBasis_repr_add_smul hu_notF hKF x y).1
        (polarBasis_repr_add_smul hu_notF hKF x y).2
      right_inv := fun w ↦ (eq_polarBasis_repr hu_notF hKF w).symm }
  have hact_eq (g₁ : dennistonG1Subgroup F hirr) (g₂ : dennistonG2Subgroup F F₀) (p : F × F) :
      e (act (dennistonG1_mulEquiv_dennistonG2 F hirr F₀ (g₁, g₂)) p) =
        ((dennistonG1MulEquiv (F := F) (δ := δ) g₁ : Kˣ) : K) *
          algebraMap F K (((dennistonG2MulEquiv F F₀).symm g₂ : F₀) : F) * e p :=
    g_act_embed_eq F₀ g₁ g₂ p.1 p.2
  have hnorm_e (p : F × F) : Algebra.norm F (e p) = p.1 ^ 2 + δ * p.1 * p.2 + p.2 ^ 2 :=
    norm_adjoinRoot_quad p.1 p.2
  have hmem_iff (p : F × F) : p ∈ dennistonSet F δ (F₀ : Set F) ↔ Algebra.norm F (e p) ∈ F₀ := by
    rw [mem_dennistonSet, hnorm_e]; rfl
  have hfix : ∀ g : dennistonGroup F hirr F₀, act g (0, 0) = (0, 0) := fun g ↦ by
    have h0 : (![(0 : F), 0] : Fin 2 → F) = 0 := by ext i; fin_cases i <;> rfl
    simp [act, h0]
  refine ⟨hfix, fun g p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · obtain ⟨⟨g₁, g₂⟩, rfl⟩ := (dennistonG1_mulEquiv_dennistonG2 F hirr F₀).surjective g
    rw [hmem_iff, hact_eq, map_mul, map_mul,
      mem_unitCircleSubgroup.mp (dennistonG1MulEquiv (F := F) (δ := δ) g₁).2, one_mul,
      Algebra.norm_algebraMap, hKF]
    exact F₀.mul_mem (F₀.pow_mem (((dennistonG2MulEquiv F F₀).symm g₂ : F₀ˣ) : F₀).2 2)
      ((hmem_iff p).mp hp)
  · have hep_norm0 : Algebra.norm F (e p) ≠ 0 := fun h0 ↦ by
      rw [hnorm_e, quad_form_eq_zero_iff' hirr] at h0; exact hp.2 (Prod.ext h0.1 h0.2)
    have heq_norm0 : Algebra.norm F (e q) ≠ 0 := fun h0 ↦ by
      rw [hnorm_e, quad_form_eq_zero_iff' hirr] at h0; exact hq.2 (Prod.ext h0.1 h0.2)
    have hep0 : e p ≠ 0 := Algebra.norm_ne_zero_iff.mp hep_norm0
    have hlam_mem : Algebra.norm F (e q) * (Algebra.norm F (e p))⁻¹ ∈ F₀ :=
      F₀.mul_mem ((hmem_iff q).mp hq.1) (F₀.inv_mem ((hmem_iff p).mp hp.1))
    have hlam_ne0 : Algebra.norm F (e q) * (Algebra.norm F (e p))⁻¹ ≠ 0 :=
      mul_ne_zero heq_norm0 (inv_ne_zero hep_norm0)
    have : Finite F₀ := finite_subfield F₀
    obtain ⟨c₀, hc₀⟩ := (sq_bijective' (F := F₀)).surjective
      ⟨Algebra.norm F (e q) * (Algebra.norm F (e p))⁻¹, hlam_mem⟩
    have hc_sq : (c₀ : F) ^ 2 = Algebra.norm F (e q) * (Algebra.norm F (e p))⁻¹ :=
      congrArg Subtype.val hc₀
    have hc0 : (c₀ : F) ≠ 0 := fun h0 ↦ hlam_ne0 (hc_sq ▸ by rw [h0]; norm_num)
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hc0 (congrArg Subtype.val h0)
    let w₁ : K := e q * (e p)⁻¹ * (algebraMap F K (c₀ : F))⁻¹
    have hw₁_norm : Algebra.norm F w₁ = 1 := by
      dsimp [w₁]; rw [map_mul, map_mul, Algebra.norm_inv, Algebra.norm_inv,
        Algebra.norm_algebraMap, hKF, hc_sq, mul_inv_cancel₀ hlam_ne0]
    have hw₁_ne0 : w₁ ≠ 0 := Algebra.norm_ne_zero_iff.mp (hw₁_norm ▸ one_ne_zero)
    let v₁ : unitCircleSubgroup F K :=
      ⟨Units.mk0 w₁ hw₁_ne0, mem_unitCircleSubgroup.mpr (by simpa using hw₁_norm)⟩
    let g₁ : dennistonG1Subgroup F hirr := (dennistonG1MulEquiv (F := F) (δ := δ)).symm v₁
    let g₂ : dennistonG2Subgroup F F₀ := dennistonG2MulEquiv F F₀ (Units.mk0 c₀ hc₀_ne)
    let g : dennistonGroup F hirr F₀ := dennistonG1_mulEquiv_dennistonG2 F hirr F₀ (g₁, g₂)
    have hact_g : act g p = q := e.injective <| by
      dsimp [g]; rw [hact_eq, (dennistonG1MulEquiv (F := F) (δ := δ)).apply_symm_apply,
        (dennistonG2MulEquiv F F₀).symm_apply_apply]
      change w₁ * algebraMap F K (c₀ : F) * e p = e q; dsimp [w₁]
      rw [mul_assoc (e q * (e p)⁻¹), inv_mul_cancel₀ ((map_ne_zero (algebraMap F K)).mpr hc0),
        mul_one, mul_assoc, inv_mul_cancel₀ hep0, mul_one]
    refine ⟨g, hact_g, fun g' hg' ↦ ?_⟩
    obtain ⟨⟨g₁', g₂'⟩, rfl⟩ := (dennistonG1_mulEquiv_dennistonG2 F hirr F₀).surjective g'
    have heq_act : ((dennistonG1MulEquiv (F := F) (δ := δ) g₁' : Kˣ) : K) *
        algebraMap F K (((dennistonG2MulEquiv F F₀).symm g₂' : F₀) : F) * e p =
        ((dennistonG1MulEquiv (F := F) (δ := δ) g₁ : Kˣ) : K) *
          algebraMap F K (((dennistonG2MulEquiv F F₀).symm g₂ : F₀) : F) * e p := by
      rw [← hact_eq, hg', ← hact_g, hact_eq]
    have hprod_eq := mul_right_cancel₀ hep0 heq_act
    have hnorm_eq := congrArg (Algebra.norm F) hprod_eq
    rw [map_mul, map_mul, mem_unitCircleSubgroup.mp (dennistonG1MulEquiv g₁').2,
      mem_unitCircleSubgroup.mp (dennistonG1MulEquiv g₁).2, one_mul, one_mul,
      Algebra.norm_algebraMap, Algebra.norm_algebraMap, hKF] at hnorm_eq
    have hc'_eq : (((dennistonG2MulEquiv F F₀).symm g₂' : F₀) : F₀) =
        (((dennistonG2MulEquiv F F₀).symm g₂ : F₀) : F₀) :=
      (sq_bijective' (F := F₀)).injective (Subtype.ext (by simpa using hnorm_eq))
    have hg₂_eq : g₂' = g₂ := (dennistonG2MulEquiv F F₀).symm.injective (Units.ext hc'_eq)
    rw [hg₂_eq] at hprod_eq
    have hc20 : algebraMap F K (((dennistonG2MulEquiv F F₀).symm g₂ : F₀) : F) ≠ 0 := by
      rw [(dennistonG2MulEquiv F F₀).symm_apply_apply]; exact (map_ne_zero (algebraMap F K)).mpr hc0
    have hg₁_eq : g₁' = g₁ := (dennistonG1MulEquiv (F := F) (δ := δ)).injective <|
      Subtype.ext (Units.ext (mul_right_cancel₀ hc20 hprod_eq))
    rw [hg₁_eq, hg₂_eq]

end DennistonGroupSection

/-! ### 3. Cyclic Denniston Maximal Arcs and Polar Presentation (Section 4) -/

section CyclicDennistonArcs

/-- A projective point set `H ⊆ PG(2, q)` is a *cyclic Denniston maximal arc* of line parameter `t`
if it is projectively equivalent to `dennistonProjSet F δ (F₀ : Set F)` for a subfield `F₀ ≤ F` of
order `t` and an irreducible quadratic `X^2 + δ X + 1` over `F` (Section 4). -/
def IsCyclicDennistonMaximalArc (F : Type*) [Field F] (t : ℕ)
    (H : Set (ℙ F (Fin 3 → F))) : Prop :=
  ∃ (F₀ : Subfield F) (δ : F)
    (_ : Irreducible (Polynomial.X ^ 2 + Polynomial.C δ * Polynomial.X + 1 : Polynomial F))
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)),
    Nat.card F₀ = t ∧
      H = Projectivization.map e.toLinearMap e.injective '' dennistonProjSet F δ (F₀ : Set F)

theorem isCyclicDennistonMaximalArc_def (F : Type*) [Field F] (t : ℕ)
    (H : Set (ℙ F (Fin 3 → F))) :
    IsCyclicDennistonMaximalArc F t H =
      (∃ (F₀ : Subfield F) (δ : F)
        (_ : Irreducible (Polynomial.X ^ 2 + Polynomial.C δ * Polynomial.X + 1 : Polynomial F))
        (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)),
        Nat.card F₀ = t ∧
          H = Projectivization.map e.toLinearMap e.injective ''
            dennistonProjSet F δ (F₀ : Set F)) := (rfl)

@[simp, grind =]
theorem isCyclicDennistonMaximalArc_iff {F : Type*} [Field F] {t : ℕ}
    {H : Set (ℙ F (Fin 3 → F))} :
    IsCyclicDennistonMaximalArc F t H ↔
      ∃ (F₀ : Subfield F) (δ : F)
        (_ : Irreducible (Polynomial.X ^ 2 + Polynomial.C δ * Polynomial.X + 1 : Polynomial F))
        (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)),
        Nat.card F₀ = t ∧
          H = Projectivization.map e.toLinearMap e.injective ''
            dennistonProjSet F δ (F₀ : Set F) := Iff.rfl

private lemma isMaximalArc_image_projEquiv {F : Type*} [Field F] [Fintype F]
    {k t : ℕ} {S : Set (ℙ F (Fin 3 → F))} (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (hS : IsMaximalArc F k t S) :
    IsMaximalArc F k t (Projectivization.map e.toLinearMap e.injective '' S) := by
  let f : ℙ F (Fin 3 → F) ≃ ℙ F (Fin 3 → F) :=
    { toFun := Projectivization.map e.toLinearMap e.injective
      invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
      left_inv := fun P ↦ by
        induction P using Projectivization.ind with | h v hv =>
        simp only [Projectivization.map_mk]; congr 1; exact e.symm_apply_apply v
      right_inv := fun P ↦ by
        induction P using Projectivization.ind with | h v hv =>
        simp only [Projectivization.map_mk]; congr 1; exact e.apply_symm_apply v }
  obtain ⟨hArc, hk_eq⟩ := isMaximalArc_iff.mp hS
  obtain ⟨hS_card, hle, L₀, hL₀2, hL₀_eq⟩ := isArc_iff.mp hArc
  have himg_inter (L : Submodule F (Fin 3 → F)) :
      {Q : ℙ F (Fin 3 → F) | Q ∈ f '' S ∧ Q.submodule ≤ L}.ncard =
        {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L.comap e.toLinearMap}.ncard := by
    have hbij : Set.BijOn f {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L.comap e.toLinearMap}
        {Q : ℙ F (Fin 3 → F) | Q ∈ f '' S ∧ Q.submodule ≤ L} := by
      refine ⟨fun P ⟨hPS, hPL⟩ ↦ ⟨⟨P, hPS, rfl⟩, ?_⟩,
        fun _ _ _ _ h ↦ f.injective h, fun Q hQ ↦ ?_⟩
      · induction P using Projectivization.ind with | h v hv =>
        change (Projectivization.map e.toLinearMap e.injective
          (Projectivization.mk F v hv)).submodule ≤ L
        rw [Projectivization.map_mk, Projectivization.submodule_mk,
          Submodule.span_singleton_le_iff_mem]
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hPL
        exact Submodule.mem_comap.mp hPL
      · rcases hQ with ⟨⟨P, hPS, rfl⟩, hQL⟩
        refine ⟨P, ⟨hPS, ?_⟩, rfl⟩
        induction P using Projectivization.ind with | h v hv =>
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
        change (Projectivization.map e.toLinearMap e.injective
          (Projectivization.mk F v hv)).submodule ≤ L at hQL
        rwa [Projectivization.map_mk, Projectivization.submodule_mk,
          Submodule.span_singleton_le_iff_mem] at hQL
    exact hbij.ncard_eq.symm
  refine isMaximalArc_iff.mpr
    ⟨isArc_iff.mpr ⟨?_, fun L hL ↦ ?_, ⟨L₀.map e.toLinearMap, ?_, ?_⟩⟩, hk_eq⟩
  · change (f '' S).ncard = k; rw [Set.ncard_image_of_injective _ f.injective, hS_card]
  · change {Q : ℙ F (Fin 3 → F) | Q ∈ f '' S ∧ Q.submodule ≤ L}.ncard ≤ t
    rw [himg_inter]; refine hle (L.comap e.toLinearMap) ?_
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, hL]
  · exact (Submodule.equivMapOfInjective e.toLinearMap e.injective L₀).finrank_eq.symm.trans hL₀2
  · change {Q : ℙ F (Fin 3 → F) | Q ∈ f '' S ∧ Q.submodule ≤ L₀.map e.toLinearMap}.ncard = t
    rw [himg_inter, Submodule.comap_map_eq_of_injective e.injective]; exact hL₀_eq

/-- Every cyclic Denniston maximal arc of parameter `t` in `PG(2, q)` (`char F = 2`) is a maximal
`{(q + 1)(t - 1) + 1; t}`-arc with `t ∣ q` and `(t - 1) ∣ (q - 1)`. -/
theorem isMaximalArc_of_isCyclicDennistonMaximalArc {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {t : ℕ} {H : Set (ℙ F (Fin 3 → F))} (hH : IsCyclicDennistonMaximalArc F t H) :
    IsMaximalArc F ((Fintype.card F + 1) * (t - 1) + 1) t H ∧
      t ∣ Fintype.card F ∧ (t - 1) ∣ (Fintype.card F - 1) := by
  obtain ⟨F₀, δ, hirr, e, rfl, rfl⟩ := isCyclicDennistonMaximalArc_iff.mp hH
  have hmax := denniston_addSubgroup_maximalArc hirr F₀.toAddSubgroup
  have ht1 : 1 ≤ Nat.card F₀ := (one_lt_natCard_subfield F₀).le
  have hqt : Fintype.card F ≤ Fintype.card F * Nat.card F₀ := Nat.le_mul_of_pos_right _ ht1
  have hk_eq : Fintype.card F * Nat.card F₀ - Fintype.card F + Nat.card F₀ =
      (Fintype.card F + 1) * (Nat.card F₀ - 1) + 1 := by zify [ht1, hqt]; ring
  change IsMaximalArc F (Fintype.card F * Nat.card F₀ - Fintype.card F + Nat.card F₀)
    (Nat.card F₀) (dennistonProjSet F δ (F₀ : Set F)) at hmax
  rw [hk_eq] at hmax
  exact ⟨isMaximalArc_image_projEquiv e hmax,
    (subfield_card_dvd_and_sub_one_dvd F₀).1, (subfield_card_dvd_and_sub_one_dvd F₀).2.1⟩

private lemma subfield_eq_roots_sub_one {F : Type*} [Field F] [Finite F]
    (F₀ : Subfield F) {x : F} (hx0 : x ≠ 0) : x ^ (Nat.card F₀ - 1) = 1 ↔ x ∈ F₀ := by
  classical
  have : Finite F₀ := finite_subfield F₀
  let _ := Fintype.ofFinite F₀; let _ := Fintype.ofFinite (rootsOfUnity (Nat.card F₀ - 1) F)
  have ht1 : 1 < Nat.card F₀ := one_lt_natCard_subfield F₀
  have : NeZero (Nat.card F₀ - 1) := ⟨by omega⟩
  have hpow_unit (u : F₀ˣ) : ((u : F₀) : F) ^ (Nat.card F₀ - 1) = 1 := by
    have hu := pow_card_eq_one (x := u)
    rw [Fintype.card_units (α := F₀), ← Nat.card_eq_fintype_card] at hu
    exact congrArg (fun z : F₀ˣ ↦ ((z : F₀) : F)) hu
  refine ⟨fun hpow ↦ ?_,
    fun hx ↦ hpow_unit (Units.mk0 ⟨x, hx⟩ fun h ↦ hx0 (congrArg Subtype.val h))⟩
  let f₀ : F₀ˣ → rootsOfUnity (Nat.card F₀ - 1) F := fun u ↦
    ⟨Units.mk0 ((u : F₀) : F) (Subtype.coe_injective.ne u.ne_zero), by
      rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      exact hpow_unit u⟩
  have hf₀_inj : Function.Injective f₀ := fun u₁ u₂ h ↦ Units.ext (Subtype.ext (by
    simpa [f₀] using congrArg (fun z : rootsOfUnity _ F ↦ ((z : Fˣ) : F)) h))
  have hcard_le : Fintype.card (rootsOfUnity (Nat.card F₀ - 1) F) ≤ Fintype.card F₀ˣ := by
    rw [← Nat.card_eq_fintype_card (α := rootsOfUnity (Nat.card F₀ - 1) F),
      Fintype.card_units (α := F₀), ← Nat.card_eq_fintype_card (α := F₀)]
    exact card_rootsOfUnity F (Nat.card F₀ - 1)
  have hf₀_surj : Function.Surjective f₀ := ((Fintype.bijective_iff_injective_and_card f₀).mpr
    ⟨hf₀_inj, le_antisymm (Fintype.card_le_of_injective f₀ hf₀_inj) hcard_le⟩).2
  obtain ⟨u, hu⟩ := hf₀_surj ⟨Units.mk0 x hx0, by rw [mem_rootsOfUnity]; exact Units.ext hpow⟩
  have hux : ((u : F₀) : F) = x := by
    simpa [f₀] using congrArg (fun z : rootsOfUnity _ F ↦ ((z : Fˣ) : F)) hu
  exact hux ▸ (u : F₀).2

private lemma finite_ext_of_finrank' {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (hKF : Module.finrank F K = 2) : Finite K :=
  let _ : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  Module.finite_of_finite F

/-- **Polar presentation of cyclic Denniston maximal arcs (Section 4)**:
`polarDennistonSet F (F₀ : Set F) = insert 0 {w : K | w ^ N = 1}` where `N = (q + 1)(|F₀| - 1)`,
the `N`-th roots of unity subgroup `rootsOfUnity N K` is cyclic of order `N`, and any generator
`α` (in particular `α₀ := θ ^ ((q - 1) / (|F₀| - 1))` for primitive `θ : Kˣ`) presents
`polarDennistonSet F (F₀ : Set F) = insert 0 {α^0, α^1, ..., α^(N-1)}`. -/
theorem polarDennistonSet_subfield_eq_insert_zero {F K : Type*} [Field F] [Fintype F] [CharP F 2]
    [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) (F₀ : Subfield F) :
    let q := Fintype.card F
    let t := Nat.card F₀
    let N := (q + 1) * (t - 1)
    polarDennistonSet F (F₀ : Set F) = insert (0 : K) {w : K | w ^ N = 1} ∧
      (IsCyclic (rootsOfUnity N K) ∧ Nat.card (rootsOfUnity N K) = N) ∧
      (∀ θ : Kˣ, (∀ x : Kˣ, x ∈ Subgroup.zpowers θ) →
        let α₀ : Kˣ := θ ^ ((q - 1) / (t - 1))
        let β : Kˣ := θ ^ (q - 1)
        (∀ u : Kˣ, u ^ N = 1 ↔ u ∈ Subgroup.zpowers α₀) ∧
          (β ∈ unitCircleSubgroup F K ∧
            ∀ v : Kˣ, v ∈ unitCircleSubgroup F K ↔ v ∈ Subgroup.zpowers β) ∧
          α₀ ^ (t - 1) = β) ∧
      (∀ α : Kˣ, (∀ u : Kˣ, u ^ N = 1 ↔ u ∈ Subgroup.zpowers α) →
        polarDennistonSet F (F₀ : Set F) =
          insert (0 : K) (Set.range fun i : Fin N ↦ (α : K) ^ (i : ℕ))) := by
  classical
  intro q t N
  have : Finite K := finite_ext_of_finrank' hKF; let _ := Fintype.ofFinite K
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have ht1 : 1 < t := one_lt_natCard_subfield F₀
  have hN_pos : 0 < N := mul_pos (Nat.succ_pos q) (Nat.sub_pos_of_lt ht1)
  have : NeZero N := ⟨hN_pos.ne'⟩; have hq1 : 1 < q := Fintype.one_lt_card
  obtain ⟨hdvd, hdvd1, _⟩ := subfield_card_dvd_and_sub_one_dvd F₀
  have hset : polarDennistonSet F (F₀ : Set F) = insert (0 : K) {w : K | w ^ N = 1} := by
    ext w; simp only [mem_polarDennistonSet, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨lam, hlam, u, huS, rfl⟩
      by_cases h0 : lam = 0
      · left; simp [h0]
      · right; have hlam_pow : lam ^ (t - 1) = 1 := (subfield_eq_roots_sub_one F₀ h0).mpr hlam
        have hu_pow : u ^ (q + 1) = 1 := (mem_unitCircle_iff_pow hKF).mp huS
        rw [mul_pow]; dsimp only [N]
        rw [mul_comm (q + 1) (t - 1), pow_mul, ← map_pow, hlam_pow, map_one, one_pow, one_mul,
          mul_comm (t - 1) (q + 1), pow_mul u, hu_pow, one_pow]
    · rintro (rfl | hwN)
      · exact ⟨0, F₀.zero_mem, 1, by rw [mem_unitCircle, map_one], by simp⟩
      · have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hN_pos.ne'] at hwN; exact zero_ne_one hwN
        obtain ⟨⟨lam, u⟩, ⟨hlam0, huS, hw_eq⟩, _⟩ := existsUnique_polarRep hKF hw0
        have hnorm_w : Algebra.norm F w = lam ^ 2 := by
          rw [hw_eq, map_mul, Algebra.norm_algebraMap, hKF, mem_unitCircle.mp huS, mul_one]
        have hlam_sq_pow : (lam ^ (t - 1)) ^ 2 = 1 := (algebraMap F K).injective <| by
          rw [map_pow, map_pow, ← pow_mul, mul_comm (t - 1) 2, pow_mul, ← map_pow, ← hnorm_w,
            norm_kf_eq_pow hKF]; dsimp only [N] at hwN; rw [← pow_mul, hwN, map_one]
        have hlam_pow : lam ^ (t - 1) = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
          rw [CharTwo.sub_eq_add, CharTwo.add_sq, hlam_sq_pow, one_pow, CharTwo.add_self_eq_zero]))
        exact ⟨lam, (subfield_eq_roots_sub_one F₀ hlam0).mp hlam_pow, u, huS, hw_eq⟩
  have hk_mul : (q - 1) / (t - 1) * (t - 1) = q - 1 := Nat.div_mul_cancel hdvd1
  have hk_pos : 0 < (q - 1) / (t - 1) :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hq1) hdvd1) (Nat.sub_pos_of_lt ht1)
  have hK_card : Nat.card Kˣ = (q - 1) / (t - 1) * N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, card_eq_sq_of_finrank_two hKF,
      show q ^ 2 - 1 = (q + 1) * (q - 1) by zify [hq1.le, Nat.one_le_pow 2 q hq1.le]; ring]
    conv_lhs => rw [← hk_mul]
    dsimp [N]; ring
  have hθ_prop : ∀ θ : Kˣ, (∀ x : Kˣ, x ∈ Subgroup.zpowers θ) →
      let α₀ : Kˣ := θ ^ ((q - 1) / (t - 1))
      let β : Kˣ := θ ^ (q - 1)
      (∀ u : Kˣ, u ^ N = 1 ↔ u ∈ Subgroup.zpowers α₀) ∧
        (β ∈ unitCircleSubgroup F K ∧
          ∀ v : Kˣ, v ∈ unitCircleSubgroup F K ↔ v ∈ Subgroup.zpowers β) ∧
        α₀ ^ (t - 1) = β := by
    intro θ hθ α₀ β
    have hord_θ : orderOf θ = (q - 1) / (t - 1) * N := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hθ, hK_card]
    have hord_α₀ : orderOf α₀ = N := by
      dsimp [α₀]; rw [orderOf_pow_of_dvd hk_pos.ne' (hord_θ ▸ dvd_mul_right _ N), hord_θ,
        Nat.mul_div_cancel_left _ hk_pos]
    have hα₀_pow : α₀ ^ N = 1 := by dsimp [α₀]; rw [← pow_mul, ← hord_θ, pow_orderOf_eq_one]
    have hz_eq_roots : Subgroup.zpowers α₀ = rootsOfUnity N K :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ((mem_rootsOfUnity N α₀).mpr hα₀_pow))
        ((card_rootsOfUnity K N).trans (by rw [Nat.card_zpowers, hord_α₀]))
    have hα₀_iff : ∀ u : Kˣ, u ^ N = 1 ↔ u ∈ Subgroup.zpowers α₀ := fun u ↦ by
      rw [hz_eq_roots, mem_rootsOfUnity]
    have hθ_card : orderOf θ = (q + 1) * (q - 1) := by
      rw [hord_θ]; dsimp [N]; rw [mul_left_comm, hk_mul]
    have hord_β : orderOf β = q + 1 := by
      dsimp [β]; rw [orderOf_pow_of_dvd (by omega : q - 1 ≠ 0) (hθ_card ▸ dvd_mul_left _ _),
        hθ_card, Nat.mul_div_cancel _ (by omega : 0 < q - 1)]
    have hβ_pow : β ^ (q + 1) = 1 := by rw [← hord_β, pow_orderOf_eq_one]
    have hβ_mem : β ∈ unitCircleSubgroup F K := by
      rw [mem_unitCircleSubgroup_iff_mem_unitCircle, mem_unitCircle_iff_pow hKF]
      simpa using congrArg Units.val hβ_pow
    have hz_eq_uc : Subgroup.zpowers β = unitCircleSubgroup F K :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hβ_mem)
        (by rw [Nat.card_zpowers, hord_β, natCard_unitCircleSubgroup hKF])
    exact ⟨hα₀_iff, ⟨hβ_mem, fun v ↦ by rw [hz_eq_uc]⟩, by dsimp [α₀, β]; rw [← pow_mul, hk_mul]⟩
  obtain ⟨θ, hθ⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
  obtain ⟨hα₀_iff, -, -⟩ := hθ_prop θ hθ
  have hroots_eq : rootsOfUnity N K = Subgroup.zpowers (θ ^ ((q - 1) / (t - 1))) :=
    SetLike.ext fun u ↦ (mem_rootsOfUnity N u).trans (hα₀_iff u)
  have hroots_cyc : IsCyclic (rootsOfUnity N K) :=
    Subgroup.isCyclic_of_le (le_top : rootsOfUnity N K ≤ ⊤)
  have hroots_card : Nat.card (rootsOfUnity N K) = N := by
    have hord_θ : orderOf θ = (q - 1) / (t - 1) * N := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hθ, hK_card]
    rw [hroots_eq, Nat.card_zpowers, orderOf_pow_of_dvd hk_pos.ne' (hord_θ ▸ dvd_mul_right _ N),
      hord_θ, Nat.mul_div_cancel_left _ hk_pos]
  refine ⟨hset, ⟨hroots_cyc, hroots_card⟩, hθ_prop, fun α hα ↦ ?_⟩
  have hα_eq : Subgroup.zpowers α = rootsOfUnity N K :=
    SetLike.ext fun u ↦ (hα u).symm.trans (mem_rootsOfUnity N u).symm
  have hord_α : orderOf α = N := by rw [← Nat.card_zpowers, hα_eq, hroots_card]
  have hα_pow : α ^ N = 1 := by rw [← hord_α, pow_orderOf_eq_one]
  rw [hset]; congr 1; ext w; simp only [Set.mem_ofPred_eq, Set.mem_range]; constructor
  · intro hwN
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hN_pos.ne'] at hwN; exact zero_ne_one hwN
    obtain ⟨k, hk⟩ := (hα (Units.mk0 w hw0)).mp (Units.ext (by simp [hwN]))
    let r : ℕ := (k % (N : ℤ)).toNat
    have hr_lt : r < N := by
      have hNp : (0 : ℤ) < N := Int.natCast_pos.mpr hN_pos
      have := Int.emod_lt_of_pos k hNp; have := Int.emod_nonneg k hNp.ne'; omega
    have hrem : (r : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
    have hpow_r : α ^ r = Units.mk0 w hw0 := by
      rw [← hk, ← zpow_natCast, hrem]
      conv_rhs => dsimp only; rw [← Int.emod_add_mul_ediv k N, zpow_add, zpow_mul, zpow_natCast,
        hα_pow, one_zpow, mul_one]
    exact ⟨⟨r, hr_lt⟩, by simpa using congrArg Units.val hpow_r⟩
  · rintro ⟨i, rfl⟩
    rw [← pow_mul, mul_comm (i : ℕ) N, pow_mul,
      show (α : K) ^ N = 1 from congrArg Units.val hα_pow, one_pow]

/-- For any quadratic extension `K / F` (`char F = 2`), `ξ ∉ F`, and subfield `F₀ ≤ F`, the polar
point set `affineToProj3 hξ hKF '' insert 0 {w | w ^ N = 1}` (`N = (q + 1)(|F₀| - 1)`) is a
cyclic Denniston maximal arc of line parameter `|F₀|` (Section 4). -/
theorem isCyclicDennistonMaximalArc_polar {F K : Type*} [Field F] [Fintype F] [CharP F 2]
    [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) (F₀ : Subfield F) :
    IsCyclicDennistonMaximalArc F (Nat.card F₀)
      (affineToProj3 hξ hKF ''
        insert (0 : K) {w : K | w ^ ((Fintype.card F + 1) * (Nat.card F₀ - 1)) = 1}) := by
  have : Finite F₀ := finite_subfield F₀
  obtain ⟨δ, hirr⟩ := exists_irreducible_quad_trace F
  have hdeg : (X ^ 2 + C δ * X + 1 : F[X]).natDegree = 2 := by compute_degree!
  obtain ⟨u, hu_root⟩ := exists_root_of_irreducible_natDegree_two hKF hirr hdeg
  obtain ⟨hu_notF, _, _, _⟩ := unitCircle_of_root_quadratic hKF hirr hu_root
  have hsq_img : ((fun lam : F ↦ lam ^ 2) '' (F₀ : Set F)) = (F₀ : Set F) := by
    ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ F₀.pow_mem hx 2, fun hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := (sq_bijective' (F := F₀)).surjective ⟨y, hy⟩
    exact ⟨(x : F), x.2, congrArg Subtype.val hx⟩
  have hpolar_eq := dennistonProjSet_eq_polarDennistonArc hKF hirr hu_root hu_notF (F₀ : Set F)
  rw [hsq_img] at hpolar_eq
  let e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
    (kfLinearEquiv hu_notF hKF).symm.trans (kfLinearEquiv hξ hKF)
  have he_map (w : K) :
      Projectivization.map e.toLinearMap e.injective (affineToProj3 hu_notF hKF w) =
        affineToProj3 hξ hKF w := by
    rw [affineToProj3_def, affineFieldPoint_def, kfProjEquiv_mk, Projectivization.map_mk,
      affineToProj3_def, affineFieldPoint_def, kfProjEquiv_mk]
    congr 1; dsimp [e]; rw [LinearEquiv.symm_apply_apply]
  have himg_eq :
      Projectivization.map e.toLinearMap e.injective '' dennistonProjSet F δ (F₀ : Set F) =
        affineToProj3 hξ hKF ''
          insert (0 : K) {w : K | w ^ ((Fintype.card F + 1) * (Nat.card F₀ - 1)) = 1} := by
    rw [hpolar_eq, polarDennistonArc_def, ← (polarDennistonSet_subfield_eq_insert_zero hKF F₀).1]
    ext P; simp only [Set.mem_image]
    exact ⟨fun ⟨Q, ⟨w, hw, hQ⟩, hP⟩ ↦ ⟨w, hw, hP ▸ hQ ▸ (he_map w).symm⟩,
      fun ⟨w, hw, hP⟩ ↦ ⟨affineToProj3 hu_notF hKF w, ⟨w, hw, rfl⟩, hP ▸ he_map w⟩⟩
  exact isCyclicDennistonMaximalArc_iff.mpr ⟨F₀, δ, hirr, e, rfl, himg_eq.symm⟩

end CyclicDennistonArcs

/-! ### 4. De Winter et al. `[N + 1, 3, N + 1 - t]` Forward Code (Section 4) -/

section ForwardCode

private lemma injective_pow_of_orderOf {G : Type*} [Group G] {g : G} {N : ℕ}
    (hord : orderOf g = N) : Function.Injective fun i : Fin N ↦ g ^ (i : ℕ) := by
  intro i₁ i₂ h; wlog hle : (i₁ : ℕ) ≤ i₂
  · exact (this hord h.symm (le_of_not_ge hle)).symm
  have hmul : g ^ (i₁ : ℕ) * g ^ ((i₂ : ℕ) - (i₁ : ℕ)) = g ^ (i₁ : ℕ) * 1 := by
    rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact h.symm
  have hdvd := hord ▸ orderOf_dvd_of_pow_eq_one (mul_left_cancel hmul)
  have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega : (i₂ : ℕ) - (i₁ : ℕ) < N)
  exact Fin.ext (by omega)

/-- **Forward code construction (Section 4)**: for a quadratic extension `K / F`
(`char F = 2`), `ξ ∉ F`, subfield `F₀ ≤ F` of order `t = |F₀|`, `N = (q + 1)(t - 1)`, and a
generator `α` of the `N`-th roots of unity `{u : Kˣ | u ^ N = 1}`, `extPolarEvalMatrix hξ hKF N α`
generates an extended cyclic `[N + 1, 3, N + 1 - t]` two-weight code with nonzero weights
`{N + 1 - t, N + 1}`, obtained from the cyclic Denniston maximal arc `S' ∪ {0}`, with dual
minimum distance `4` when `t = 2` and `3` when `2 < t`. -/
theorem cyclic_denniston_forward_code {F K : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) (F₀ : Subfield F) {α : Kˣ}
    (hα : ∀ u : Kˣ,
      u ^ ((Fintype.card F + 1) * (Nat.card F₀ - 1)) = 1 ↔ u ∈ Subgroup.zpowers α) :
    let t := Nat.card F₀
    let N := (Fintype.card F + 1) * (t - 1)
    let C : LinearCode F (Option (Fin N)) := (extPolarEvalMatrix hξ hKF N (α : K)).generatedBy
    let H : Set (ℙ F (Fin 3 → F)) :=
      affineToProj3 hξ hKF '' insert (0 : K) {w : K | w ^ N = 1}
    IsExtendedCyclicCode C ∧
      Module.finrank F C = 3 ∧
      (C : Set (Option (Fin N) → F)).hammingMinDist = N + 1 - t ∧
      {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w} = {N + 1 - t, N + 1} ∧
      IsCyclicDennistonMaximalArc F t H ∧
      IsPointSetCode C H ∧
      (t = 2 → (C.euclideanDual : Set (Option (Fin N) → F)).hammingMinDist = 4) ∧
      (2 < t → (C.euclideanDual : Set (Option (Fin N) → F)).hammingMinDist = 3) := by
  classical
  intro t N C H
  have : Finite K := finite_ext_of_finrank' hKF
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have ht1 : 1 < t := one_lt_natCard_subfield F₀
  have hN_pos : 0 < N := mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt ht1)
  have hN_ne : N ≠ 0 := hN_pos.ne'; have : NeZero N := ⟨hN_ne⟩
  have hodd_N : Odd N :=
    odd_card_add_one.mul (odd_sub_one_of_dvd_card F₀ (subfield_card_dvd_and_sub_one_dvd F₀).1)
  have hpolar := polarDennistonSet_subfield_eq_insert_zero hKF F₀
  have hα_zpow : Subgroup.zpowers α = rootsOfUnity N K :=
    SetLike.ext fun u ↦ (hα u).symm.trans (mem_rootsOfUnity N u).symm
  have hord_α : orderOf α = N := by rw [← Nat.card_zpowers, hα_zpow, hpolar.2.1.2]
  have hα_pow : (α : K) ^ N = 1 := by
    simpa using congrArg Units.val (by rw [← hord_α, pow_orderOf_eq_one] : α ^ N = 1)
  have hα_notF : (α : K) ∉ Set.range (algebraMap F K) := by
    rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h0 ↦ α.ne_zero (by rw [← ha, h0, map_zero])
    have ha_pow : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha0
    have hα_q1 : α ^ (Fintype.card F - 1) = 1 := Units.ext <| by
      rw [Units.val_pow_eq_pow_val, ← ha, ← map_pow, ha_pow, map_one, Units.val_one]
    have hdvd : N ∣ Fintype.card F - 1 := hord_α ▸ orderOf_dvd_of_pow_eq_one hα_q1
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card)
      (dvd_trans (dvd_mul_right _ _) hdvd)
    omega
  have hα_ne1 : (α : K) ≠ 1 := fun h1 ↦ hα_notF ⟨1, by rw [map_one, h1]⟩
  let γ : K := (α : K)⁻¹
  have hγ_inv : γ⁻¹ = (α : K) := inv_inv _
  have hγ_pow : γ ^ N = 1 := by rw [inv_pow, hα_pow, inv_one]
  have hγ_notF : γ ∉ Set.range (algebraMap F K) := fun ⟨a, ha⟩ ↦
    hα_notF ⟨a⁻¹, by rw [map_inv₀, ha, hγ_inv]⟩
  have hint : IsIntegral F γ := ⟨X ^ N - 1, monic_X_pow_sub_C 1 hN_ne, by simp [hγ_pow]⟩
  obtain ⟨hpol_rec, _, hpol_li⟩ :=
    generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_one_mul_irred hξ hKF hN_ne hγ_pow hγ_notF
      (minpoly.monic hint) (minpoly.irreducible hint) (minpoly.aeval F γ)
  rw [hγ_inv] at hpol_rec hpol_li
  have hExt_eq : C = parityExtension (polarEvalMatrix hξ hKF N (α : K)).generatedBy :=
    (parityExtension_generatedBy_polarEvalMatrix hξ hKF hodd_N hα_ne1 hα_pow).symm
  have hC_ext : IsExtendedCyclicCode C := isExtendedCyclicCode_iff.mpr
    ⟨N, (polarEvalMatrix hξ hKF N (α : K)).generatedBy,
      by rw [Fintype.card_option, Fintype.card_fin],
      by rw [hpol_rec]; exact isCyclicCode_recursiveCode _, by rw [hExt_eq]⟩
  let G : Matrix (Fin 3) (Option (Fin N)) F := extPolarEvalMatrix hξ hKF N (α : K)
  have hG_gen : C.IsGeneratorMatrix G := (LinearCode.isGeneratorMatrix_def C G).mpr rfl
  have hG_li : LinearIndependent F G.row :=
    linearIndependent_extPolarEvalMatrix_row hξ hKF hodd_N hα_ne1 hα_pow hpol_li
  have hcol : ∀ j : Option (Fin N), G.col j ≠ 0 := extPolarEvalMatrix_col_ne_zero hξ hKF N (α : K)
  let φ : Option (Fin N) → ℙ F (Fin 3 → F) := fun j ↦ Projectivization.mk F (G.col j) (hcol j)
  have hinj_pow := injective_pow_of_orderOf (N := N) hord_α
  have hset_pow : {w : K | w ^ N = 1} = Set.range fun i : Fin N ↦ (α : K) ^ (i : ℕ) := by
    have h2 := hpolar.2.2.2 α hα
    rw [hpolar.1] at h2; ext w; have hmem := congrArg (w ∈ ·) h2
    simp only [Set.mem_insert_iff] at hmem
    by_cases hw : w = 0
    · subst hw; refine iff_of_false (fun h0 ↦ ?_) (fun ⟨i, hi⟩ ↦ pow_ne_zero _ α.ne_zero hi)
      change (0 : K) ^ N = 1 at h0; rw [zero_pow hN_ne] at h0; exact zero_ne_one h0
    · rw [or_iff_right hw, or_iff_right hw] at hmem; exact iff_of_eq hmem
  have hbij : Set.BijOn φ Set.univ H := by
    have hnone : φ none = affineToProj3 hξ hKF 0 := mk_extPolarEvalMatrix_col_none hξ hKF N (α : K)
    have hsome (i : Fin N) : φ (some i) = affineToProj3 hξ hKF ((α : K) ^ (i : ℕ)) :=
      mk_extPolarEvalMatrix_col_some hξ hKF N (α : K) i
    have h0_not : (0 : K) ∉ Set.range fun i : Fin N ↦ (α : K) ^ (i : ℕ) :=
      fun ⟨i, hi⟩ ↦ pow_ne_zero (i : ℕ) α.ne_zero hi
    refine ⟨fun j _ ↦ ?_, fun j₁ _ j₂ _ h ↦ ?_, fun P hP ↦ ?_⟩
    · cases j with
      | none => exact ⟨0, Or.inl rfl, hnone.symm⟩
      | some i => exact ⟨(α : K) ^ (i : ℕ), Or.inr (hset_pow ▸ ⟨i, rfl⟩), (hsome i).symm⟩
    · rcases j₁ with _ | i₁ <;> rcases j₂ with _ | i₂
      · rfl
      · rw [hnone, hsome] at h; exact absurd (affineToProj3_injective hξ hKF h ▸ ⟨i₂, rfl⟩) h0_not
      · rw [hsome, hnone] at h
        exact absurd (affineToProj3_injective hξ hKF h.symm ▸ ⟨i₁, rfl⟩) h0_not
      · rw [hsome, hsome] at h
        exact congrArg some (hinj_pow (Units.ext (affineToProj3_injective hξ hKF h)))
    · obtain ⟨w, hw, rfl⟩ := hP
      rcases hw with rfl | hwN
      · exact ⟨none, Set.mem_univ _, hnone⟩
      · rw [hset_pow] at hwN; obtain ⟨i, rfl⟩ := hwN; exact ⟨some i, Set.mem_univ _, hsome i⟩
  have hPtC : IsPointSetCode C H := isPointSetCode_iff.mpr ⟨G, hG_gen, hG_li, hcol, hbij⟩
  have hCycArc : IsCyclicDennistonMaximalArc F t H := isCyclicDennistonMaximalArc_polar hKF hξ F₀
  have hMaxArc : IsMaximalArc F (N + 1) t H :=
    (isMaximalArc_of_isCyclicDennistonMaximalArc hCycArc).1
  have hArc : IsArc F (N + 1) t H := (isMaximalArc_iff.mp hMaxArc).1
  obtain ⟨_, hC_dim, hC_dist⟩ := hammingMinDist_pointSetCode_of_isArc hPtC hArc
  have hweights : {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w} = {N + 1 - t, N + 1} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, hc0, rfl⟩
      obtain ⟨L, hL, hL_wt⟩ :=
        (forall_hammingNorm_of_isPointSetCode hPtC (hammingNorm c)).mp ⟨c, hc, hc0, rfl⟩
      have hH_card := (isArc_iff.mp hArc).1
      rcases maximalArc_line_inter_eq_zero_or hMaxArc ht1.le
          (by omega : Module.finrank F L = 2) with h0 | ht_eq <;> [right; left] <;> omega
    · rintro (rfl | rfl)
      · obtain ⟨L, hL2, hL_eq⟩ := (isArc_iff.mp hArc).2.2
        exact (forall_hammingNorm_of_isPointSetCode hPtC (N + 1 - t)).mpr
          ⟨L, by omega, by rw [(isArc_iff.mp hArc).1, hL_eq]⟩
      · let L_inf : Submodule F (Fin 3 → F) := orthHyperplane ![0, 0, 1]
        have hL_ne : (![(0 : F), 0, 1] : Fin 3 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
        have hL_empty : {Q : ℙ F (Fin 3 → F) | Q ∈ H ∧ Q.submodule ≤ L_inf} = ∅ := by
          ext Q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨w, _, rfl⟩ hle
          rw [affineToProj3_eq_mk, Projectivization.submodule_mk,
            Submodule.span_singleton_le_iff_mem, mem_orthHyperplane] at hle
          simp [dotProduct, Fin.sum_univ_three] at hle
        exact (forall_hammingNorm_of_isPointSetCode hPtC (N + 1)).mpr
          ⟨L_inf, finrank_orthHyperplane_add_one hL_ne,
            by rw [(isArc_iff.mp hArc).1, hL_empty, Set.ncard_empty]; simp⟩
  have hN3 : 3 ≤ N := Nat.le_trans (by have := Fintype.one_lt_card (α := F); omega)
    (Nat.le_mul_of_pos_right _ (by omega : 0 < t - 1))
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ by
    have hfr := congrArg (fun S : LinearCode F (Option (Fin N)) ↦ Module.finrank F S) htop
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin,
      hC_dim] at hfr; omega
  have hdual_ne : C.euclideanDual ≠ ⊥ := fun hbot ↦ by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    rw [hC_dim, hbot, finrank_bot, add_zero, Fintype.card_option, Fintype.card_fin] at hsum; omega
  have h3_le : 3 ≤ (C.euclideanDual : Set (Option (Fin N) → F)).hammingMinDist :=
    (isProjective_iff_three_le_hammingMinDist_euclideanDual hC_ne_top hG_gen).mp
      ⟨hcol, fun j₁ j₂ h ↦ hbij.injOn (Set.mem_univ j₁) (Set.mem_univ j₂) h⟩
  have hPCM : LinearCode.IsParityCheckMatrix C.euclideanDual G :=
    LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual.mp hG_gen
  refine ⟨hC_ext, hC_dim, hC_dist, hweights, hCycArc, hPtC, fun ht2 ↦ ?_, fun ht2 ↦ ?_⟩
  · have hge4 : 4 ≤ (C.euclideanDual : Set (Option (Fin N) → F)).hammingMinDist := by
      rw [LinearCode.le_hammingMinDist_iff_linearIndepOn_col hdual_ne hPCM (by decide : 1 ≤ 4)]
      intro s hs_card
      by_cases hs3 : s.ncard < 3
      · exact (LinearCode.le_hammingMinDist_iff_linearIndepOn_col hdual_ne hPCM
          (by decide : 1 ≤ 3)).mp h3_le s hs3
      · have hs_eq3 : s.ncard = 3 := by omega
        by_contra hdep
        obtain ⟨s₂, hs₂s, hs₂_card⟩ := Set.exists_subset_card_eq (by omega : 2 ≤ s.ncard)
        have hs₂_indep : LinearIndepOn F G.col s₂ :=
          (LinearCode.le_hammingMinDist_iff_linearIndepOn_col hdual_ne hPCM
            (by decide : 1 ≤ 3)).mp h3_le s₂ (by omega)
        let L : Submodule F (Fin 3 → F) := Submodule.span F (G.col '' s₂)
        have : Fintype s₂ := Fintype.ofFinite s₂; have : Fintype s := Fintype.ofFinite s
        have hL_dim : Module.finrank F L = 2 := by
          rw [show L = Submodule.span F (Set.range fun j : s₂ ↦ G.col j) from
              congrArg (Submodule.span F) (Set.image_eq_range G.col s₂),
            finrank_span_eq_card hs₂_indep.linearIndependent, Fintype.card_eq_nat_card,
            Nat.card_coe_set_eq, hs₂_card]
        have hs_span_le : Module.finrank F (Submodule.span F (G.col '' s)) ≤ 2 := by
          have hne : Module.finrank F (Submodule.span F (G.col '' s)) ≠ 3 := fun h3 ↦ hdep <| by
            change LinearIndependent F (fun j : s ↦ G.col j)
            refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
            change Fintype.card s =
              Module.finrank F (Submodule.span F (Set.range fun j : s ↦ G.col j))
            rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hs_eq3,
              ← Set.image_eq_range G.col s, h3]
          have hle3 := LinearMap.finrank_range_le
            (Fintype.linearCombination F (fun j : s ↦ G.col j))
          rw [Fintype.range_linearCombination, ← Set.image_eq_range G.col s,
            Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card,
            Nat.card_coe_set_eq, hs_eq3] at hle3
          omega
        have hL_eq : L = Submodule.span F (G.col '' s) :=
          Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono hs₂s)) (by omega)
        have hsub_pt : φ '' s ⊆ {P : ℙ F (Fin 3 → F) | P ∈ H ∧ P.submodule ≤ L} := by
          rintro P ⟨j, hj, rfl⟩; refine ⟨hbij.mapsTo (Set.mem_univ j), ?_⟩
          rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, hL_eq]
          exact Submodule.subset_span ⟨j, hj, rfl⟩
        have h3_le_inter : 3 ≤ {P : ℙ F (Fin 3 → F) | P ∈ H ∧ P.submodule ≤ L}.ncard :=
          calc 3 = s.ncard := hs_eq3.symm
            _ = (φ '' s).ncard := (hbij.injOn.mono (fun _ _ ↦ Set.mem_univ _)).ncard_image.symm
            _ ≤ _ := Set.ncard_le_ncard hsub_pt (Set.toFinite _)
        have hle2 := (isArc_iff.mp hArc).2.1 L hL_dim; omega
    have hle4 : (C.euclideanDual : Set (Option (Fin N) → F)).hammingMinDist ≤ 4 := by
      have huniv : (4 : ℕ) ≤ (Set.univ : Set (Option (Fin N))).ncard := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]; omega
      obtain ⟨s, -, hs4⟩ := Set.exists_subset_card_eq huniv
      have hdep : ¬ LinearIndepOn F G.col s := fun hind ↦ by
        have : Fintype s := Fintype.ofFinite s
        have hfr : Module.finrank F (Submodule.span F (G.col '' s)) = 4 := by
          rw [Set.image_eq_range, finrank_span_eq_card hind.linearIndependent,
            Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hs4]
        have := Submodule.finrank_le (Submodule.span F (G.col '' s))
        rw [Module.finrank_fin_fun, hfr] at this; omega
      obtain ⟨c', hc', hc'0, hc'wt⟩ :=
        (LinearCode.exists_ne_zero_mem_and_hammingNorm_le_iff hPCM 4).mpr ⟨s, hs4.le, hdep⟩
      exact (Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hc' hc'0).trans hc'wt
    exact le_antisymm hle4 hge4
  · have hle3 : (C.euclideanDual : Set (Option (Fin N) → F)).hammingMinDist ≤ 3 := by
      have hsub_ne : (F₀ : Set F) \ {0, 1} ≠ ∅ := fun h0 ↦ by
        have hsub : (F₀ : Set F) ⊆ ({0, 1} : Set F) := fun x hx ↦ by
          by_contra hnot; exact Set.eq_empty_iff_forall_notMem.mp h0 x ⟨hx, hnot⟩
        have hle2 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_pair zero_ne_one).le
        rw [Set.ncard_def] at hle2; change t ≤ 2 at hle2; omega
      obtain ⟨x, hxF₀, hx01⟩ := Set.nonempty_iff_ne_empty.mpr hsub_ne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx01
      have hmem_polar (r : F) (hr : r ∈ F₀) :
          algebraMap F K r ∈ insert (0 : K) {w : K | w ^ N = 1} := by
        rw [← hpolar.1, mem_polarDennistonSet]
        exact ⟨r, hr, 1, by rw [mem_unitCircle, map_one], by simp⟩
      obtain ⟨j₀, -, hj₀⟩ := hbij.surjOn ⟨0, Or.inl rfl, rfl⟩
      obtain ⟨j₁, -, hj₁⟩ :=
        hbij.surjOn ⟨1, map_one (algebraMap F K) ▸ hmem_polar 1 F₀.one_mem, rfl⟩
      obtain ⟨j₂, -, hj₂⟩ := hbij.surjOn ⟨algebraMap F K x, hmem_polar x hxF₀, rfl⟩
      have h0x_ne : (0 : K) ≠ algebraMap F K x := fun h ↦
        hx01.1 ((algebraMap F K).injective (by simpa using h.symm))
      have h1x_ne : (1 : K) ≠ algebraMap F K x := fun h ↦
        hx01.2 ((algebraMap F K).injective (by simpa using h.symm))
      have hj01 : j₀ ≠ j₁ := fun h ↦
        zero_ne_one (affineToProj3_injective hξ hKF ((h ▸ hj₀).symm.trans hj₁))
      have hj02 : j₀ ≠ j₂ := fun h ↦
        h0x_ne (affineToProj3_injective hξ hKF ((h ▸ hj₀).symm.trans hj₂))
      have hj12 : j₁ ≠ j₂ := fun h ↦
        h1x_ne (affineToProj3_injective hξ hKF ((h ▸ hj₁).symm.trans hj₂))
      let L : Submodule F (Fin 3 → F) := orthHyperplane ![0, 1, 0]
      have hL_dim : Module.finrank F L = 2 := Nat.succ_injective (finrank_orthHyperplane_add_one
        (fun h ↦ one_ne_zero (congrFun h 1) : (![(0 : F), 1, 0] : Fin 3 → F) ≠ 0))
      have hcol_L {j : Option (Fin N)} {r : F}
          (hj : φ j = affineToProj3 hξ hKF (algebraMap F K r)) : G.col j ∈ L := by
        rw [affineToProj3_eq_mk, Projectivization.mk_eq_mk_iff'] at hj; obtain ⟨c, hc⟩ := hj
        have hr1 : (polarBasis hξ hKF).repr (algebraMap F K r) 1 = 0 := by
          simpa using (polarBasis_repr_add_smul hξ hKF r 0).2
        have h1 : G 1 j = 0 := by
          change G.col j 1 = 0; rw [← congrFun hc 1, Pi.smul_apply]; simp [hr1]
        rw [mem_orthHyperplane]; simp [dotProduct, Fin.sum_univ_three, h1]
      let s : Set (Option (Fin N)) := {j₀, j₁, j₂}
      have hs_card : s.ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hj01, hj02]), Set.ncard_pair hj12]
      have hdep : ¬ LinearIndepOn F G.col s := fun hind ↦ by
        have : Fintype s := Fintype.ofFinite s
        have hspan_le : Submodule.span F (G.col '' s) ≤ L := by
          rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
          rcases hj with rfl | rfl | rfl
          · exact hcol_L (r := 0) (by simpa using hj₀)
          · exact hcol_L (r := 1) (by simpa using hj₁)
          · exact hcol_L hj₂
        have hfr : Module.finrank F (Submodule.span F (G.col '' s)) = 3 := by
          rw [Set.image_eq_range, finrank_span_eq_card hind.linearIndependent,
            Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hs_card]
        have := Submodule.finrank_mono hspan_le; rw [hfr, hL_dim] at this; omega
      obtain ⟨c', hc', hc'0, hc'wt⟩ :=
        (LinearCode.exists_ne_zero_mem_and_hammingNorm_le_iff hPCM 3).mpr ⟨s, hs_card.le, hdep⟩
      exact (Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hc' hc'0).trans hc'wt
    exact le_antisymm hle3 h3_le

end ForwardCode

end Papers.arxiv_2012_09399

end
