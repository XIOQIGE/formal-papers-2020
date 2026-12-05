module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Virginia Vassilevska Williams,
   "A Refined Laser Method and Faster Matrix Multiplication", arXiv:2010.05846,
   https://arxiv.org/abs/2010.05846, DOI: https://doi.org/10.46298/theoretics.24.21. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.MatrixMultiplication

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetrized Tensors and Tensor Value `V_τ(T)` (Sections 2.5–2.7)

This module formalizes Sections 2.5–2.7 of Alman and Vassilevska Williams (arXiv:2010.05846),
including the cyclic symmetrization `symTensor` (`T ⊗ T^r ⊗ T^{rr}`), the `τ`-value `tauValue`
(`V_τ(T)`), monotonicity under Strassen restriction, invariance under isomorphism and cyclic
rotation, exact evaluation `V_τ(⟨a, b, c⟩) = (a * b * c) ^ τ` for `τ ≥ 2 / 3`, Kronecker
supermultiplicativity, power homogeneity, symmetrization cube identity `V_τ(T ⊗ T^r ⊗ T^{rr}) =
V_τ(T) ^ 3`, and direct-sum and copy-sum superadditivity. All results are proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2010_05846

open Filter Topology PaperLib PaperLib.PiTensorProduct
open scoped BigOperators

/-! ## Section 1: Symmetrized Tensor and Tensor Value -/

/-- The cyclic symmetrization `T ⊗ T^r ⊗ T^{rr}` of a coordinate 3-tensor `T`. -/
def symTensor {R X Y Z : Type*} [Mul R] (T : X × Y × Z → R) :
    (X × Y × Z) × (Y × Z × X) × (Z × X × Y) → R :=
  triKron T (triKron (triRotate T) (triRotate (triRotate T)))

/-- Pointwise evaluation of `symTensor`. -/
@[simp]
theorem symTensor_apply {R X Y Z : Type*} [Mul R] (T : X × Y × Z → R)
    (x₁ : X) (y₁ : Y) (z₁ : Z) (y₂ : Y) (z₂ : Z) (x₂ : X) (z₃ : Z) (x₃ : X) (y₃ : Y) :
    symTensor T ((x₁, y₁, z₁), (y₂, z₂, x₂), (z₃, x₃, y₃)) =
      T (x₁, y₂, z₃) * (T (x₃, y₁, z₂) * T (x₂, y₃, z₁)) := by
  simp [symTensor, triKron_apply, triRotate_apply]

/-- Coordinate tensor isomorphism is preserved by `symTensor`. -/
theorem TriIso.symTensor {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [Mul R]
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R} (h : TriIso T₁ T₂) :
    TriIso (symTensor T₁) (symTensor T₂) :=
  h.triKron (h.triRotate.triKron h.triRotate.triRotate)

/-- Restriction is preserved by `symTensor`. -/
theorem TriRestrictsTo.symTensor {R X Y Z X' Y' Z' : Type*} [CommSemiring R]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T' : X' × Y' × Z' → R} {T : X × Y × Z → R} (h : TriRestrictsTo R T' T) :
    TriRestrictsTo R (symTensor T') (symTensor T) :=
  h.triKron (h.triRotate.triKron h.triRotate.triRotate)

private def rot3Equiv (A B C : Type*) : (B × C × A) ≃ (A × B × C) :=
  ⟨fun p ↦ (p.2.2, p.1, p.2.1), fun p ↦ (p.2.1, p.2.2, p.1), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def shuf3Equiv (A₁ B₁ C₁ A₂ B₂ C₂ : Type*) :
    ((A₁ × A₂) × (B₁ × B₂) × (C₁ × C₂)) ≃ ((A₁ × B₁ × C₁) × (A₂ × B₂ × C₂)) :=
  ⟨fun p ↦ ((p.1.1, p.2.1.1, p.2.2.1), (p.1.2, p.2.1.2, p.2.2.2)),
    fun p ↦ ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Cyclic rotation inside `symTensor` preserves `symTensor` up to `TriIso`. -/
theorem triIso_symTensor_triRotate {R X Y Z : Type*} [CommSemigroup R] (T : X × Y × Z → R) :
    TriIso (symTensor (triRotate T)) (symTensor T) :=
  triIso_iff.mpr ⟨rot3Equiv X Y Z, rot3Equiv Y Z X, rot3Equiv Z X Y,
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by
      simp only [rot3Equiv, Equiv.coe_fn_mk, symTensor_apply, triRotate_apply]; ac_rfl⟩

/-- Rotating `symTensor T` externally is isomorphic to `symTensor T`. -/
theorem triIso_triRotate_symTensor {R X Y Z : Type*} [CommSemigroup R] (T : X × Y × Z → R) :
    TriIso (triRotate (symTensor T)) (symTensor T) :=
  triIso_iff.mpr ⟨rot3Equiv X Y Z, rot3Equiv Y Z X, rot3Equiv Z X Y,
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by
      simp only [rot3Equiv, Equiv.coe_fn_mk, triRotate_apply, symTensor_apply]; ac_rfl⟩

/-- `symTensor` commutes with `triKron` up to `TriIso`. -/
theorem triIso_symTensor_triKron {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [CommSemigroup R]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    TriIso (symTensor (triKron T₁ T₂)) (triKron (symTensor T₁) (symTensor T₂)) :=
  triIso_iff.mpr ⟨shuf3Equiv X₁ Y₁ Z₁ X₂ Y₂ Z₂, shuf3Equiv Y₁ Z₁ X₁ Y₂ Z₂ X₂,
    shuf3Equiv Z₁ X₁ Y₁ Z₂ X₂ Y₂,
    fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
      simp only [shuf3Equiv, Equiv.coe_fn_mk, symTensor_apply, triKron_apply]; ac_rfl⟩

/-- The set of normalized values achieved by matrix multiplication direct sums restricting from
powers of `symTensor T`. -/
noncomputable def tauValueSet (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) (τ : ℝ) : Set ℝ :=
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite Z
  { v : ℝ | ∃ (n m : ℕ) (_ : 1 ≤ n) (a b c : Fin m → ℕ)
      (_ : ∀ i, 0 < a i) (_ : ∀ i, 0 < b i) (_ : ∀ i, 0 < c i),
      TriRestrictsTo F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i))
        (triTensorPow (symTensor T) n) ∧
      v = (∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n : ℝ))) }

/-- Membership characterization of `tauValueSet` for any `[Fintype]` instances on `X, Y, Z`. -/
theorem mem_tauValueSet_iff (F : Type*) [Field F] {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : X × Y × Z → F) (τ v : ℝ) :
    v ∈ tauValueSet F T τ ↔
      ∃ (n m : ℕ) (_ : 1 ≤ n) (a b c : Fin m → ℕ)
        (_ : ∀ i, 0 < a i) (_ : ∀ i, 0 < b i) (_ : ∀ i, 0 < c i),
        TriRestrictsTo F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i))
          (triTensorPow (symTensor T) n) ∧
        v = (∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n : ℝ))) := by
  dsimp only [tauValueSet]
  rw [Subsingleton.elim (Fintype.ofFinite X) ‹_›, Subsingleton.elim (Fintype.ofFinite Y) ‹_›,
    Subsingleton.elim (Fintype.ofFinite Z) ‹_›]; rfl

/-- The `τ`-value `V_τ(T)` of a finite coordinate 3-tensor `T` over a field `F`. -/
noncomputable def tauValue (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) (τ : ℝ) : ℝ := sSup (tauValueSet F T τ)

/-- Definitional supremum characterization of `tauValue`. -/
theorem tauValue_eq_sSup (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) (τ : ℝ) :
    tauValue F T τ = sSup (tauValueSet F T τ) := by rfl

/-- Zero is always achieved in `tauValueSet` via the empty direct sum (`m = 0, n = 1`). -/
theorem zero_mem_tauValueSet (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) (τ : ℝ) :
    (0 : ℝ) ∈ tauValueSet F T τ := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite Z
  rw [mem_tauValueSet_iff]
  refine ⟨1, 0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, by simp⟩
  rw [triRestrictsTo_iff]
  exact ⟨fun _ x ↦ x.1.elim0, fun _ y ↦ y.1.elim0, fun _ z ↦ z.1.elim0, fun x _ _ ↦ x.1.elim0⟩

/-- `tauValueSet F T τ` is always nonempty. -/
theorem nonempty_tauValueSet (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) (τ : ℝ) :
    (tauValueSet F T τ).Nonempty :=
  ⟨0, zero_mem_tauValueSet F T τ⟩

private lemma card_diag_le_card_first_of_triRestrictsTo {F : Type*} [Field F]
    {X Y Z X' Y' Z' : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {S : X' × Y' × Z' → F} {T : X × Y × Z → F} (h : TriRestrictsTo F S T)
    {k : ℕ} (f : Fin k → X') (g : Fin k → Y' × Z')
    (hg : ∀ a b : Fin k, S (f a, (g b).1, (g b).2) = if a = b then 1 else 0) :
    k ≤ Fintype.card X := by
  classical
  rw [triRestrictsTo_iff] at h; rcases h with ⟨A, B, C, hS⟩
  let P : Matrix (Fin k) X F := Matrix.of fun a x ↦ A x (f a)
  let Q : Matrix X (Fin k) F := Matrix.of fun x b ↦
    ∑ y : Y, ∑ z : Z, T (x, y, z) * B y (g b).1 * C z (g b).2
  have hPQ : P * Q = (1 : Matrix (Fin k) (Fin k) F) := by
    ext a b; simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, Matrix.one_apply]
    rw [← hg a b, hS (f a) (g b).1 (g b).2]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrank : k = (P * Q).rank := by rw [hPQ, Matrix.rank_one, Fintype.card_fin]
  exact hrank ▸ (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)

private lemma sum_mul_ab_diag_submatrix {F : Type*} [Field F] {m : ℕ} (a b c : Fin m → ℕ)
    (hc : ∀ i, 0 < c i) :
    ∃ (f : Fin (∑ i : Fin m, a i * b i) → Σ i : Fin m, Fin (a i) × Fin (b i))
      (g : Fin (∑ i : Fin m, a i * b i) →
        (Σ i : Fin m, Fin (b i) × Fin (c i)) × (Σ i : Fin m, Fin (c i) × Fin (a i))),
      ∀ s t, (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i))
          (f s, (g t).1, (g t).2) = if s = t then 1 else 0 := by
  let e : Fin (∑ i : Fin m, a i * b i) ≃ Σ i : Fin m, Fin (a i) × Fin (b i) :=
    (Equiv.cast (by simp [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin])).trans
      (Fintype.equivFin (Σ i : Fin m, Fin (a i) × Fin (b i))).symm
  refine ⟨fun s ↦ e s,
    fun t ↦ (⟨(e t).1, ((e t).2.2, ⟨0, hc (e t).1⟩)⟩, ⟨(e t).1, (⟨0, hc (e t).1⟩, (e t).2.1)⟩),
    fun s t ↦ ?_⟩
  dsimp only
  by_cases hi : (e s).1 = (e t).1
  · rcases hes : e s with ⟨i, p, q⟩; rcases het : e t with ⟨j, p', q'⟩
    have hij : i = j := by simpa [hes, het] using hi
    subst hij; rw [triSigmaDirectSum_same, matMulTensor_apply]
    by_cases hst : s = t
    · subst hst
      have hpq : (p, q) = (p', q') := eq_of_heq (Sigma.mk.inj (hes.symm.trans het)).2
      rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩; simp
    · have hne : (p, q) ≠ (p', q') := fun hpq ↦ hst (e.injective (by rw [hes, het, hpq]))
      have hcond : ¬ (q = q' ∧ (⟨0, hc i⟩ : Fin (c i)) = ⟨0, hc i⟩ ∧ p' = p) := by
        rintro ⟨rfl, -, rfl⟩; exact hne rfl
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
        ite_eq_right_iff.mpr fun h ↦ absurd h hst]
  · have hst : s ≠ t := fun h ↦ hi (congrArg (fun u ↦ (e u).1) h)
    rw [triSigmaDirectSum_of_ne _ _ _ _ (fun h ↦ hi h.1), ite_eq_right hst]

theorem sum_mul_ab_le_triRank {F : Type*} [Field F] {m : ℕ} (a b c : Fin m → ℕ)
    (hc : ∀ i, 0 < c i) :
    ∑ i : Fin m, a i * b i ≤
      triRank F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) := by
  obtain ⟨f, g, hfg⟩ := sum_mul_ab_diag_submatrix (F := F) a b c hc
  exact le_triRank_of_diag_submatrix f g hfg

private lemma triIso_triRotate_triSigmaDirectSum_matMul (F : Type*) [Field F] {m : ℕ}
    (a b c : Fin m → ℕ) :
    TriIso (triSigmaDirectSum fun i ↦ matMulTensor F (b i) (c i) (a i))
       (triRotate (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i))) := by
  rw [triIso_iff]
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ↦ ?_⟩
  simp only [Equiv.refl_apply, triRotate_apply]
  by_cases h : i = j ∧ i = k
  · rcases h with ⟨rfl, rfl⟩; rw [triSigmaDirectSum_same, triSigmaDirectSum_same]
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    simp only [matMulTensor_apply]
    by_cases hc : x2 = y1 ∧ y2 = z1 ∧ z2 = x1
    · rcases hc with ⟨rfl, rfl, rfl⟩; simp
    · have hc' : ¬ (z2 = x1 ∧ x2 = y1 ∧ y2 = z1) := fun h' ↦ hc ⟨h'.2.1, h'.2.2, h'.1⟩
      simp [hc, hc']
  · have h' : ¬ (k = i ∧ k = j) := fun h' ↦ h ⟨h'.1.symm.trans h'.2, h'.1.symm⟩
    rw [triSigmaDirectSum_of_ne _ _ _ _ h, triSigmaDirectSum_of_ne _ _ _ _ h']

private lemma sum_mul_three_bounds {F : Type*} [Field F] {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] {T : X × Y × Z → F} {m : ℕ}
    (a b c : Fin m → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (h : TriRestrictsTo F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) T) :
    (∑ i : Fin m, a i * b i ≤ Fintype.card X) ∧
    (∑ i : Fin m, b i * c i ≤ Fintype.card Y) ∧
    (∑ i : Fin m, c i * a i ≤ Fintype.card Z) := by
  obtain ⟨f₁, g₁, h₁⟩ := sum_mul_ab_diag_submatrix (F := F) a b c hc
  have hrot := (triIso_triRotate_triSigmaDirectSum_matMul F a b c).triRestrictsTo.trans h.triRotate
  obtain ⟨f₂, g₂, h₂⟩ := sum_mul_ab_diag_submatrix (F := F) b c a ha
  have hrot2 := (triIso_triRotate_triSigmaDirectSum_matMul F b c a).triRestrictsTo.trans
    hrot.triRotate
  obtain ⟨f₃, g₃, h₃⟩ := sum_mul_ab_diag_submatrix (F := F) c a b hb
  exact ⟨card_diag_le_card_first_of_triRestrictsTo h f₁ g₁ h₁,
    card_diag_le_card_first_of_triRestrictsTo hrot f₂ g₂ h₂,
    card_diag_le_card_first_of_triRestrictsTo hrot2 f₃ g₃ h₃⟩

/-- `tauValueSet F T τ` is bounded above for every finite coordinate 3-tensor `T` and every
`τ : ℝ`. -/
theorem bddAbove_tauValueSet (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) (τ : ℝ) :
    BddAbove (tauValueSet F T τ) := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite Z
  let M : ℕ := max 1 (Fintype.card X * Fintype.card Y * Fintype.card Z)
  let K : ℝ := (M : ℝ)
  have hK1 : (1 : ℝ) ≤ K := by dsimp only [K, M]; exact_mod_cast le_max_left 1 _
  have hK0 : (0 : ℝ) ≤ K := by linarith
  refine ⟨K ^ ((1 + 3 * max 0 τ / 2) / 3), fun v hv ↦ ?_⟩
  rw [mem_tauValueSet_iff] at hv
  rcases hv with ⟨n, m, hn, a, b, c, ha, hb, hc, hres, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨h1, h2, h3⟩ := sum_mul_three_bounds a b c ha hb hc hres
  have hMle : Fintype.card X * Fintype.card Y * Fintype.card Z ≤ M := le_max_right 1 _
  have hSab : (∑ i : Fin m, ((a i * b i : ℕ) : ℝ)) ≤ K ^ n := by
    have hnat : ∑ i : Fin m, a i * b i ≤ M ^ n :=
      h1.trans ((by simp [Fintype.card_pi, Fintype.card_prod, mul_assoc] :
        Fintype.card (Fin n → X × Y × Z) =
          (Fintype.card X * Fintype.card Y * Fintype.card Z) ^ n) ▸ Nat.pow_le_pow_left hMle n)
    have hcast : ((∑ i : Fin m, a i * b i : ℕ) : ℝ) ≤ ((M ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [K, Nat.cast_sum, Nat.cast_pow] using hcast
  have hSbc : (∑ i : Fin m, ((b i * c i : ℕ) : ℝ)) ≤ K ^ n := by
    have hnat : ∑ i : Fin m, b i * c i ≤ M ^ n :=
      h2.trans ((by simp [Fintype.card_pi, Fintype.card_prod]; ring :
        Fintype.card (Fin n → Y × Z × X) =
          (Fintype.card X * Fintype.card Y * Fintype.card Z) ^ n) ▸ Nat.pow_le_pow_left hMle n)
    have hcast : ((∑ i : Fin m, b i * c i : ℕ) : ℝ) ≤ ((M ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [K, Nat.cast_sum, Nat.cast_pow] using hcast
  have hSca : (∑ i : Fin m, ((c i * a i : ℕ) : ℝ)) ≤ K ^ n := by
    have hnat : ∑ i : Fin m, c i * a i ≤ M ^ n :=
      h3.trans ((by simp [Fintype.card_pi, Fintype.card_prod]; ring :
        Fintype.card (Fin n → Z × X × Y) =
          (Fintype.card X * Fintype.card Y * Fintype.card Z) ^ n) ▸ Nat.pow_le_pow_left hMle n)
    have hcast : ((∑ i : Fin m, c i * a i : ℕ) : ℝ) ≤ ((M ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [K, Nat.cast_sum, Nat.cast_pow] using hcast
  have hm_le : (m : ℝ) ≤ K ^ n := by
    calc (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin m, ((a i * b i : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by exact_mod_cast Left.one_le_mul (ha i) (hb i)
      _ ≤ K ^ n := hSab
  have hterm : ∀ i : Fin m,
      ((a i * b i * c i : ℕ) : ℝ) ^ τ ≤ K ^ (3 * (n : ℝ) * max 0 τ / 2) := fun i ↦ by
    have habc1 : (1 : ℝ) ≤ ((a i * b i * c i : ℕ) : ℝ) := by
      exact_mod_cast Left.one_le_mul (Left.one_le_mul (ha i) (hb i)) (hc i)
    have hle_i : ∀ {f : Fin m → ℕ}, ∑ j : Fin m, (f j : ℝ) ≤ K ^ n → (f i : ℝ) ≤ K ^ n :=
      fun hS ↦ (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans hS
    have hsq : ((a i * b i * c i : ℕ) : ℝ) ^ (2 : ℕ) ≤ (K ^ (3 * (n : ℝ) / 2)) ^ (2 : ℕ) := by
      rw [show ((a i * b i * c i : ℕ) : ℝ) ^ (2 : ℕ) =
            ((a i * b i : ℕ) : ℝ) * ((b i * c i : ℕ) : ℝ) * ((c i * a i : ℕ) : ℝ) by
              push_cast; ring,
        show (K ^ (3 * (n : ℝ) / 2)) ^ (2 : ℕ) = K ^ n * K ^ n * K ^ n by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hK0,
            show 3 * (n : ℝ) / 2 * (2 : ℕ) = ((3 * n : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]; ring]
      exact mul_le_mul (mul_le_mul (hle_i hSab) (hle_i hSbc) (by positivity) (by positivity))
        (hle_i hSca) (by positivity) (by positivity)
    calc ((a i * b i * c i : ℕ) : ℝ) ^ τ
        ≤ ((a i * b i * c i : ℕ) : ℝ) ^ (max 0 τ) :=
          Real.rpow_le_rpow_of_exponent_le habc1 (le_max_right 0 τ)
      _ ≤ (K ^ (3 * (n : ℝ) / 2)) ^ (max 0 τ) :=
          Real.rpow_le_rpow (by positivity)
            (le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hK0 _) hsq) (le_max_left 0 τ)
      _ = K ^ (3 * (n : ℝ) * max 0 τ / 2) := by rw [← Real.rpow_mul hK0]; congr 1; ring
  have hsum_le : ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ ≤
      K ^ ((n : ℝ) * (1 + 3 * max 0 τ / 2)) := by
    calc ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ
        ≤ ∑ _i : Fin m, K ^ (3 * (n : ℝ) * max 0 τ / 2) :=
          Finset.sum_le_sum fun i _ ↦ by simpa [Nat.cast_mul, mul_assoc] using hterm i
      _ = (m : ℝ) * K ^ (3 * (n : ℝ) * max 0 τ / 2) := by simp
      _ ≤ K ^ n * K ^ (3 * (n : ℝ) * max 0 τ / 2) :=
          mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg hK0 _)
      _ = K ^ ((n : ℝ) * (1 + 3 * max 0 τ / 2)) := by
          rw [← Real.rpow_natCast K n, ← Real.rpow_add (by linarith)]; congr 1; ring
  calc (∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n : ℝ)))
      ≤ (K ^ ((n : ℝ) * (1 + 3 * max 0 τ / 2))) ^ (1 / (3 * (n : ℝ))) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le (by positivity)
    _ = K ^ ((1 + 3 * max 0 τ / 2) / 3) := by rw [← Real.rpow_mul hK0]; congr 1; field_simp

/-- The tensor value `tauValue F T τ` is always nonnegative. -/
theorem tauValue_nonneg (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) (τ : ℝ) :
    0 ≤ tauValue F T τ :=
  le_csSup (bddAbove_tauValueSet F T τ) (zero_mem_tauValueSet F T τ)

/-- Any restriction from `(symTensor T)^{\otimes n}` gives a lower bound on `tauValue`. -/
theorem tauValue_ge_of_witness (F : Type*) [Field F] {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : X × Y × Z → F) (τ : ℝ)
    {n m : ℕ} (hn : 1 ≤ n) (a b c : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (hres : TriRestrictsTo F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i))
      (triTensorPow (symTensor T) n)) :
    (∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n : ℝ))) ≤
      tauValue F T τ :=
  le_csSup (bddAbove_tauValueSet F T τ)
    ((mem_tauValueSet_iff F T τ _).mpr ⟨n, m, hn, a, b, c, ha, hb, hc, hres, rfl⟩)

/-- Tensor restriction is monotone for `tauValue`. -/
theorem tauValue_le_of_triRestrictsTo (F : Type*) [Field F] {X Y Z X' Y' Z' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Finite X'] [Finite Y'] [Finite Z']
    {T' : X' × Y' × Z' → F} {T : X × Y × Z → F} (h : TriRestrictsTo F T' T) (τ : ℝ) :
    tauValue F T' τ ≤ tauValue F T τ := by
  let _ := Fintype.ofFinite X'; let _ := Fintype.ofFinite Y'; let _ := Fintype.ofFinite Z'
  refine csSup_le_csSup (bddAbove_tauValueSet F T τ) (nonempty_tauValueSet F T' τ) fun v hv ↦ ?_
  rw [mem_tauValueSet_iff] at hv ⊢
  rcases hv with ⟨n, m, hn, a, b, c, ha, hb, hc, hres, rfl⟩
  exact ⟨n, m, hn, a, b, c, ha, hb, hc,
    hres.trans ((TriRestrictsTo.symTensor h).triTensorPow n), rfl⟩

/-- Coordinate tensor isomorphism preserves `tauValue`. -/
theorem TriIso.tauValue_eq {F : Type*} [Field F] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite Z₁] [Finite X₂] [Finite Y₂] [Finite Z₂]
    {T₁ : X₁ × Y₁ × Z₁ → F} {T₂ : X₂ × Y₂ × Z₂ → F} (h : TriIso T₁ T₂) (τ : ℝ) :
    tauValue F T₁ τ = tauValue F T₂ τ := by
  let _ := Fintype.ofFinite X₁; let _ := Fintype.ofFinite Y₁; let _ := Fintype.ofFinite Z₁
  let _ := Fintype.ofFinite X₂; let _ := Fintype.ofFinite Y₂; let _ := Fintype.ofFinite Z₂
  exact le_antisymm
    (tauValue_le_of_triRestrictsTo F h.triRestrictsTo τ)
    (tauValue_le_of_triRestrictsTo F h.symm.triRestrictsTo τ)

/-- Cyclic rotation preserves `tauValue`. -/
@[simp]
theorem tauValue_triRotate (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) (τ : ℝ) :
    tauValue F (triRotate T) τ = tauValue F T τ := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite Z
  have hset : tauValueSet F (triRotate T) τ = tauValueSet F T τ := by
    ext v; simp only [mem_tauValueSet_iff]; constructor
    · rintro ⟨n, m, hn, a, b, c, ha, hb, hc, hres, rfl⟩
      exact ⟨n, m, hn, a, b, c, ha, hb, hc,
        hres.trans ((triIso_symTensor_triRotate T).triTensorPow n).triRestrictsTo, rfl⟩
    · rintro ⟨n, m, hn, a, b, c, ha, hb, hc, hres, rfl⟩
      exact ⟨n, m, hn, a, b, c, ha, hb, hc,
        hres.trans ((triIso_symTensor_triRotate T).symm.triTensorPow n).triRestrictsTo, rfl⟩
  simp only [tauValue, hset]

private lemma triIso_symTensor_matMulTensor (F : Type*) [Field F] (a b c : ℕ) :
    TriIso (symTensor (matMulTensor F a b c))
      (matMulTensor F (a * b * c) (a * b * c) (a * b * c)) := by
  have h1 := triIso_matMulTensor_triRotate F a b c
  have h2 := h1.triRotate.trans (triIso_matMulTensor_triRotate F b c a)
  have h3 := (h1.triKron h2).trans (triIso_matMulTensor_triKron F b c a c a b)
  have h4 := ((TriIso.refl _).triKron h3).trans
    (triIso_matMulTensor_triKron F a b c (b * c) (c * a) (a * b))
  have ha : a * (b * c) = a * b * c := by ring
  have hb : b * (c * a) = a * b * c := by ring
  have hc : c * (a * b) = a * b * c := by ring
  rwa [ha, hb, hc] at h4

private lemma amgm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  have hid : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by ring
  have hnn : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by positivity
  linarith

/-- For any positive integers `a, b, c` and `τ ≥ 2 / 3`, the `τ`-value of the matrix
multiplication tensor `⟨a, b, c⟩` equals `(a * b * c) ^ τ`. -/
theorem tauValue_matMulTensor (F : Type*) [Field F] {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {τ : ℝ} (hτ : (2 / 3 : ℝ) ≤ τ) :
    tauValue F (matMulTensor F a b c) τ = ((a * b * c : ℕ) : ℝ) ^ τ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_tauValueSet F _ τ) fun v hv ↦ ?_
    rw [mem_tauValueSet_iff] at hv
    rcases hv with ⟨n, m, hn, a', b', c', ha', hb', hc', hres, rfl⟩
    set N : ℝ := ((a * b * c : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Left.mul_pos (Left.mul_pos ha hb) hc
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hm0 : m = 0
    · subst hm0
      rw [Finset.univ_eq_empty, Finset.sum_empty, Real.zero_rpow (by positivity)]
      positivity
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      obtain ⟨h1, h2, h3⟩ := sum_mul_three_bounds a' b' c' ha' hb' hc' hres
      set S₁ : ℝ := ∑ i : Fin m, ((a' i * b' i : ℕ) : ℝ)
      set S₂ : ℝ := ∑ i : Fin m, ((b' i * c' i : ℕ) : ℝ)
      set S₃ : ℝ := ∑ i : Fin m, ((c' i * a' i : ℕ) : ℝ)
      have hS₁ : S₁ ≤ N ^ (2 * n) := by
        have hcast : ((∑ i : Fin m, a' i * b' i : ℕ) : ℝ) ≤ (((a * b * c) ^ (2 * n) : ℕ) : ℝ) :=
          by exact_mod_cast h1.trans_eq (by simp [Fintype.card_pi, Fintype.card_prod]; ring)
        simpa [S₁, N, Nat.cast_sum, Nat.cast_pow] using hcast
      have hS₂ : S₂ ≤ N ^ (2 * n) := by
        have hcast : ((∑ i : Fin m, b' i * c' i : ℕ) : ℝ) ≤ (((a * b * c) ^ (2 * n) : ℕ) : ℝ) :=
          by exact_mod_cast h2.trans_eq (by simp [Fintype.card_pi, Fintype.card_prod]; ring)
        simpa [S₂, N, Nat.cast_sum, Nat.cast_pow] using hcast
      have hS₃ : S₃ ≤ N ^ (2 * n) := by
        have hcast : ((∑ i : Fin m, c' i * a' i : ℕ) : ℝ) ≤ (((a * b * c) ^ (2 * n) : ℕ) : ℝ) :=
          by exact_mod_cast h3.trans_eq (by simp [Fintype.card_pi, Fintype.card_prod]; ring)
        simpa [S₃, N, Nat.cast_sum, Nat.cast_pow] using hcast
      have hSpos : ∀ (g : Fin m → ℕ), (∀ i, 0 < g i) → 0 < ∑ i : Fin m, (g i : ℝ) := fun g hg ↦
        lt_of_lt_of_le (Nat.cast_pos.mpr (hg ⟨0, hm_pos⟩))
          (Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (g i))
            (Finset.mem_univ (⟨0, hm_pos⟩ : Fin m)))
      have hS₁_pos : 0 < S₁ := hSpos _ fun i ↦ Nat.mul_pos (ha' i) (hb' i)
      have hS₂_pos : 0 < S₂ := hSpos _ fun i ↦ Nat.mul_pos (hb' i) (hc' i)
      have hS₃_pos : 0 < S₃ := hSpos _ fun i ↦ Nat.mul_pos (hc' i) (ha' i)
      have hsum23 : ∑ i : Fin m, ((a' i * b' i * c' i : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤
          (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) := by
        rw [← div_le_one (by positivity : 0 < (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ)), Finset.sum_div]
        have hle_amgm : ∀ i : Fin m,
            ((a' i * b' i * c' i : ℕ) : ℝ) ^ (2 / 3 : ℝ) / (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) ≤
              (((a' i * b' i : ℕ) : ℝ) / S₁ + ((b' i * c' i : ℕ) : ℝ) / S₂ +
                ((c' i * a' i : ℕ) : ℝ) / S₃) / 3 := fun i ↦ by
          let x : ℝ := (((a' i * b' i : ℕ) : ℝ) / S₁) ^ (1 / 3 : ℝ)
          let y : ℝ := (((b' i * c' i : ℕ) : ℝ) / S₂) ^ (1 / 3 : ℝ)
          let z : ℝ := (((c' i * a' i : ℕ) : ℝ) / S₃) ^ (1 / 3 : ℝ)
          have hxyz : x * y * z =
              ((a' i * b' i * c' i : ℕ) : ℝ) ^ (2 / 3 : ℝ) / (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ) := by
            dsimp only [x, y, z]
            rw [← Real.mul_rpow (by positivity) (by positivity),
              ← Real.mul_rpow (by positivity) (by positivity),
              show (((a' i * b' i : ℕ) : ℝ) / S₁) * (((b' i * c' i : ℕ) : ℝ) / S₂) *
                (((c' i * a' i : ℕ) : ℝ) / S₃) =
                ((a' i * b' i * c' i : ℕ) ^ (2 : ℕ) : ℝ) / (S₁ * S₂ * S₃) by push_cast; field_simp,
              Real.div_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          have hx3 : x ^ 3 = ((a' i * b' i : ℕ) : ℝ) / S₁ := by
            dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have hy3 : y ^ 3 = ((b' i * c' i : ℕ) : ℝ) / S₂ := by
            dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have hz3 : z ^ 3 = ((c' i * a' i : ℕ) : ℝ) / S₃ := by
            dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          rw [← hxyz, ← hx3, ← hy3, ← hz3]
          exact amgm_three (by positivity) (by positivity) (by positivity)
        calc ∑ i : Fin m,
              ((a' i * b' i * c' i : ℕ) : ℝ) ^ (2 / 3 : ℝ) / (S₁ * S₂ * S₃) ^ (1 / 3 : ℝ)
            ≤ ∑ i : Fin m, (((a' i * b' i : ℕ) : ℝ) / S₁ + ((b' i * c' i : ℕ) : ℝ) / S₂ +
                ((c' i * a' i : ℕ) : ℝ) / S₃) / 3 := Finset.sum_le_sum fun i _ ↦ hle_amgm i
          _ = (S₁ / S₁ + S₂ / S₂ + S₃ / S₃) / 3 := by
              simp only [← Finset.sum_div, Finset.sum_add_distrib, S₁, S₂, S₃]
          _ = 1 := by
              rw [div_self hS₁_pos.ne', div_self hS₂_pos.ne', div_self hS₃_pos.ne']; norm_num
      have hsum23_le : ∑ i : Fin m, ((a' i * b' i * c' i : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ N ^ (2 * n) :=
        hsum23.trans ((Real.rpow_le_rpow (by positivity)
          (mul_le_mul (mul_le_mul hS₁ hS₂ (by positivity) (by positivity))
            hS₃ (by positivity) (by positivity)) (by positivity)).trans_eq (by
          rw [show N ^ (2 * n) * N ^ (2 * n) * N ^ (2 * n) = (N ^ (2 * n)) ^ (3 : ℕ) by ring,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num))
      have hterm_le : ∀ i : Fin m, ((a' i * b' i * c' i : ℕ) : ℝ) ≤ N ^ (3 * n) := fun i ↦ by
        have h1i : ((a' i * b' i : ℕ) : ℝ) ≤ N ^ (2 * n) :=
          (Finset.single_le_sum (f := fun j : Fin m ↦ ((a' j * b' j : ℕ) : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans hS₁
        have h2i : ((b' i * c' i : ℕ) : ℝ) ≤ N ^ (2 * n) :=
          (Finset.single_le_sum (f := fun j : Fin m ↦ ((b' j * c' j : ℕ) : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans hS₂
        have h3i : ((c' i * a' i : ℕ) : ℝ) ≤ N ^ (2 * n) :=
          (Finset.single_le_sum (f := fun j : Fin m ↦ ((c' j * a' j : ℕ) : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans hS₃
        refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
        rw [show ((a' i * b' i * c' i : ℕ) : ℝ) ^ (2 : ℕ) =
            ((a' i * b' i : ℕ) : ℝ) * ((b' i * c' i : ℕ) : ℝ) * ((c' i * a' i : ℕ) : ℝ) by
              push_cast; ring,
          show (N ^ (3 * n)) ^ (2 : ℕ) = N ^ (2 * n) * N ^ (2 * n) * N ^ (2 * n) by ring]
        exact mul_le_mul (mul_le_mul h1i h2i (by positivity) (by positivity))
          h3i (by positivity) (by positivity)
      have hsum_tau : ∑ i : Fin m, ((a' i * b' i * c' i : ℕ) : ℝ) ^ τ ≤
          N ^ (3 * (n : ℝ) * τ) := by
        calc ∑ i : Fin m, ((a' i * b' i * c' i : ℕ) : ℝ) ^ τ
            ≤ ∑ i : Fin m, ((a' i * b' i * c' i : ℕ) : ℝ) ^ (2 / 3 : ℝ) *
                (N ^ (3 * n)) ^ (τ - 2 / 3) := Finset.sum_le_sum fun i _ ↦ by
              have hpos_i : (0 : ℝ) < ((a' i * b' i * c' i : ℕ) : ℝ) := by
                exact_mod_cast Left.mul_pos (Left.mul_pos (ha' i) (hb' i)) (hc' i)
              have hadd : ((a' i * b' i * c' i : ℕ) : ℝ) ^ τ =
                  ((a' i * b' i * c' i : ℕ) : ℝ) ^ (2 / 3 : ℝ) *
                    ((a' i * b' i * c' i : ℕ) : ℝ) ^ (τ - 2 / 3) := by
                rw [← Real.rpow_add hpos_i]; congr 1; ring
              rw [hadd]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hpos_i.le (hterm_le i) (sub_nonneg.mpr hτ)) (by positivity)
          _ = (∑ i : Fin m, ((a' i * b' i * c' i : ℕ) : ℝ) ^ (2 / 3 : ℝ)) *
                (N ^ (3 * n)) ^ (τ - 2 / 3) := (Finset.sum_mul ..).symm
          _ ≤ N ^ (2 * n) * (N ^ (3 * n)) ^ (τ - 2 / 3) :=
              mul_le_mul_of_nonneg_right hsum23_le (by positivity)
          _ = N ^ (3 * (n : ℝ) * τ) := by
              rw [← Real.rpow_natCast N (2 * n), ← Real.rpow_natCast N (3 * n),
                ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
              congr 1; push_cast; ring
      calc (∑ i : Fin m, ((a' i * b' i * c' i : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n : ℝ)))
          ≤ (N ^ (3 * (n : ℝ) * τ)) ^ (1 / (3 * (n : ℝ))) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_tau (by positivity)
        _ = N ^ τ := by rw [← Real.rpow_mul hN_pos.le]; congr 1; field_simp
  · have hpos : 0 < a * b * c := Left.mul_pos (Left.mul_pos ha hb) hc
    have hiso1 : TriIso
        (triSigmaDirectSum fun _ : Fin 1 ↦ matMulTensor F (a * b * c) (a * b * c) (a * b * c))
        (matMulTensor F (a * b * c) (a * b * c) (a * b * c)) := by
      rw [triIso_iff]
      refine ⟨⟨fun p ↦ p.2, fun x ↦ ⟨0, x⟩, fun ⟨i, _⟩ ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩,
        ⟨fun p ↦ p.2, fun y ↦ ⟨0, y⟩, fun ⟨i, _⟩ ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩,
        ⟨fun p ↦ p.2, fun z ↦ ⟨0, z⟩, fun ⟨i, _⟩ ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩,
        fun ⟨i, _⟩ ⟨j, _⟩ ⟨k, _⟩ ↦ by fin_cases i; fin_cases j; fin_cases k; simp⟩
    have hge := tauValue_ge_of_witness F (matMulTensor F a b c) τ (n := 1) (m := 1) le_rfl
      (fun _ ↦ a * b * c) (fun _ ↦ a * b * c) (fun _ ↦ a * b * c)
      (fun _ ↦ hpos) (fun _ ↦ hpos) (fun _ ↦ hpos)
      (((hiso1.trans (triIso_symTensor_matMulTensor F a b c).symm).trans
        (triIso_triTensorPow_one _).symm).triRestrictsTo)
    have heq : (∑ _i : Fin 1, (((a * b * c) * (a * b * c) * (a * b * c) : ℕ) : ℝ) ^ τ) ^
        (1 / (3 * ((1 : ℕ) : ℝ))) = ((a * b * c : ℕ) : ℝ) ^ τ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, Nat.cast_one]
      rw [show (((a * b * c) * (a * b * c) * (a * b * c) : ℕ) : ℝ) =
            ((a * b * c : ℕ) : ℝ) ^ (3 : ℕ) by push_cast; ring,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rwa [heq] at hge

/-! ### Multiplicativity, Symmetrization Cube Identity, and Superadditivity -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma triIso_triCopySum_of_triIso {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [Zero R]
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R} (h : TriIso T₁ T₂) (M : ℕ) :
    TriIso (triCopySum T₁ M) (triCopySum T₂ M) := by
  rw [triIso_iff] at h ⊢; rcases h with ⟨eX, eY, eZ, heq⟩
  exact ⟨Equiv.prodCongr (Equiv.refl _) eX, Equiv.prodCongr (Equiv.refl _) eY,
    Equiv.prodCongr (Equiv.refl _) eZ, fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ↦ by
      simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, triCopySum_apply, heq]⟩

private lemma triRestrictsTo_triCopySum_of_triRestrictsTo {R X Y Z X' Y' Z' : Type*}
    [CommSemiring R] [Fintype X] [Fintype Y] [Fintype Z] [Finite X'] [Finite Y'] [Finite Z']
    {T' : X' × Y' × Z' → R} {T : X × Y × Z → R} (h : TriRestrictsTo R T' T) (M : ℕ) :
    TriRestrictsTo R (triCopySum T' M) (triCopySum T M) := by
  let _ := Fintype.ofFinite X'; let _ := Fintype.ofFinite Y'; let _ := Fintype.ofFinite Z'
  have hL : TriIso (triCopySum T' M) (triSigmaDirectSum fun _ : Fin M ↦ T') := by
    rw [triIso_iff]
    refine ⟨(Equiv.sigmaEquivProd _ _).symm, (Equiv.sigmaEquivProd _ _).symm,
      (Equiv.sigmaEquivProd _ _).symm, fun ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ ↦ ?_⟩
    simp only [Equiv.sigmaEquivProd_symm_apply, triCopySum_apply]
    by_cases h1 : a = b ∧ b = c
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : ¬ (a = b ∧ a = c) := fun h2 ↦ h1 ⟨h2.1, h2.1.symm.trans h2.2⟩
      rw [ite_eq_right h1, triSigmaDirectSum_of_ne _ _ _ _ h2]
  have hR : TriIso (triSigmaDirectSum fun _ : Fin M ↦ T) (triCopySum T M) := by
    rw [triIso_iff]
    refine ⟨Equiv.sigmaEquivProd _ _, Equiv.sigmaEquivProd _ _, Equiv.sigmaEquivProd _ _,
      fun ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ ↦ ?_⟩
    simp only [Equiv.sigmaEquivProd_apply, triCopySum_apply]
    by_cases h1 : a = b ∧ a = c
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : ¬ (a = b ∧ b = c) := fun h2 ↦ h1 ⟨h2.1, h2.1.trans h2.2⟩
      rw [triSigmaDirectSum_of_ne _ _ _ _ h1, ite_eq_right h2]
  exact (hL.triRestrictsTo.trans
    (TriRestrictsTo.triSigmaDirectSum fun _ : Fin M ↦ h)).trans hR.triRestrictsTo

/-- Reindexing an indexed direct sum `triSigmaDirectSum` by an equivalence preserves `TriIso`. -/
theorem triIso_triSigmaDirectSum_reindex {R ι ι' : Type*} [Zero R]
    [DecidableEq ι] [DecidableEq ι'] {X Y Z : ι → Type*}
    (T : ∀ i, X i × Y i × Z i → R) (e : ι' ≃ ι) :
    TriIso (triSigmaDirectSum fun i' ↦ T (e i')) (triSigmaDirectSum T) := by
  rw [triIso_iff]
  refine ⟨Equiv.sigmaCongrLeft e, Equiv.sigmaCongrLeft e, Equiv.sigmaCongrLeft e,
    fun ⟨i, _⟩ ⟨j, _⟩ ⟨k, _⟩ ↦ ?_⟩
  simp only [Equiv.sigmaCongrLeft_apply]
  by_cases h : i = j ∧ i = k
  · rcases h with ⟨rfl, rfl⟩; simp [triSigmaDirectSum_same]
  · have h' : ¬ (e i = e j ∧ e i = e k) := fun h' ↦ h ⟨e.injective h'.1, e.injective h'.2⟩
    rw [triSigmaDirectSum_of_ne _ _ _ _ h, triSigmaDirectSum_of_ne _ _ _ _ h']

private lemma triIso_triCopySum_triSigmaDirectSum {R ι : Type*} [Zero R] [DecidableEq ι]
    {X Y Z : ι → Type*} (T : ∀ i, X i × Y i × Z i → R) (M : ℕ) :
    TriIso (triSigmaDirectSum fun p : Fin M × ι ↦ T p.2)
      (triCopySum (triSigmaDirectSum T) M) := by
  rw [triIso_iff]
  refine ⟨⟨fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩), fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩), fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩), fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun ⟨⟨a, i⟩, _⟩ ⟨⟨b, j⟩, _⟩ ⟨⟨c, k⟩, _⟩ ↦ ?_⟩
  simp only [Equiv.coe_fn_mk, triCopySum_apply]
  by_cases h : (a, i) = (b, j) ∧ (a, i) = (c, k)
  · rcases h with ⟨h1, h2⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp [triSigmaDirectSum_same]
  · rw [triSigmaDirectSum_of_ne _ _ _ _ h]
    by_cases habc : a = b ∧ b = c
    · rcases habc with ⟨rfl, rfl⟩
      have hijk : ¬ (i = j ∧ i = k) := fun ⟨hij, hik⟩ ↦ h ⟨by simp [hij], by simp [hik]⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, triSigmaDirectSum_of_ne _ _ _ _ hijk]
    · rw [ite_eq_right habc]

private lemma triIso_triKron_triSigmaDirectSum_matMul (F : Type*) [Field F] {m₁ m₂ : ℕ}
    (a₁ b₁ c₁ : Fin m₁ → ℕ) (a₂ b₂ c₂ : Fin m₂ → ℕ) :
    TriIso (triSigmaDirectSum fun p : Fin m₁ × Fin m₂ ↦
        matMulTensor F (a₁ p.1 * a₂ p.2) (b₁ p.1 * b₂ p.2) (c₁ p.1 * c₂ p.2))
      (triKron (triSigmaDirectSum fun i ↦ matMulTensor F (a₁ i) (b₁ i) (c₁ i))
        (triSigmaDirectSum fun j ↦ matMulTensor F (a₂ j) (b₂ j) (c₂ j))) := by
  rw [triIso_iff]
  let mkE (u₁ v₁ : Fin m₁ → ℕ) (u₂ v₂ : Fin m₂ → ℕ) :
      (Σ p : Fin m₁ × Fin m₂, Fin (u₁ p.1 * u₂ p.2) × Fin (v₁ p.1 * v₂ p.2)) ≃
      (Σ i : Fin m₁, Fin (u₁ i) × Fin (v₁ i)) × (Σ j : Fin m₂, Fin (u₂ j) × Fin (v₂ j)) :=
    ⟨fun ⟨⟨i, j⟩, (x, y)⟩ ↦
        (⟨i, ((finProdFinEquiv.symm x).1, (finProdFinEquiv.symm y).1)⟩,
         ⟨j, ((finProdFinEquiv.symm x).2, (finProdFinEquiv.symm y).2)⟩),
     fun ⟨⟨i, (x₁, y₁)⟩, ⟨j, (x₂, y₂)⟩⟩ ↦
        ⟨(i, j), (finProdFinEquiv (x₁, x₂), finProdFinEquiv (y₁, y₂))⟩,
     fun ⟨⟨_, _⟩, (_, _)⟩ ↦ by simp only [Prod.mk.eta, Equiv.apply_symm_apply],
     fun ⟨⟨_, (_, _)⟩, ⟨_, (_, _)⟩⟩ ↦ by simp only [Equiv.symm_apply_apply]⟩
  refine ⟨mkE a₁ b₁ a₂ b₂, mkE b₁ c₁ b₂ c₂, mkE c₁ a₁ c₂ a₂,
    fun ⟨⟨i₁, j₁⟩, (p₁, q₁)⟩ ⟨⟨i₂, j₂⟩, (q₂, r₂)⟩ ⟨⟨i₃, j₃⟩, (r₃, p₃)⟩ ↦ ?_⟩
  simp only [mkE, Equiv.coe_fn_mk, triKron_apply]
  by_cases h : (i₁, j₁) = (i₂, j₂) ∧ (i₁, j₁) = (i₃, j₃)
  · rcases h with ⟨h12, h13⟩; rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h13 with ⟨rfl, rfl⟩; simp only [triSigmaDirectSum_same, matMulTensor_apply]
    have hq : q₁ = q₂ ↔ (finProdFinEquiv.symm q₁).1 = (finProdFinEquiv.symm q₂).1 ∧
        (finProdFinEquiv.symm q₁).2 = (finProdFinEquiv.symm q₂).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    have hr : r₂ = r₃ ↔ (finProdFinEquiv.symm r₂).1 = (finProdFinEquiv.symm r₃).1 ∧
        (finProdFinEquiv.symm r₂).2 = (finProdFinEquiv.symm r₃).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    have hp : p₃ = p₁ ↔ (finProdFinEquiv.symm p₃).1 = (finProdFinEquiv.symm p₁).1 ∧
        (finProdFinEquiv.symm p₃).2 = (finProdFinEquiv.symm p₁).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    simp only [hq, hr, hp]; split_ifs <;> simp_all
  · rw [triSigmaDirectSum_of_ne _ _ _ _ h]
    by_cases hi : i₁ = i₂ ∧ i₁ = i₃
    · have hj : ¬ (j₁ = j₂ ∧ j₁ = j₃) := fun hj ↦ h ⟨Prod.ext hi.1 hj.1, Prod.ext hi.2 hj.2⟩
      rw [triSigmaDirectSum_of_ne _ _ _ _ hj, mul_zero]
    · rw [triSigmaDirectSum_of_ne _ _ _ _ hi, zero_mul]

/-- Expanding the `k`-th Kronecker power of a direct sum of matrix multiplication tensors. -/
theorem triIso_triTensorPow_triSigmaDirectSum_matMul (F : Type*) [Field F] {m k : ℕ}
    (a b c : Fin m → ℕ) :
    TriIso (triSigmaDirectSum fun f : Fin k → Fin m ↦
        matMulTensor F (∏ l : Fin k, a (f l)) (∏ l : Fin k, b (f l)) (∏ l : Fin k, c (f l)))
      (triTensorPow (triSigmaDirectSum fun i : Fin m ↦ matMulTensor F (a i) (b i) (c i)) k) := by
  classical
  let eFin (u : Fin m → ℕ) (f : Fin k → Fin m) :
      Fin (∏ l : Fin k, u (f l)) ≃ ∀ l : Fin k, Fin (u (f l)) :=
    (Equiv.cast (by simp [Fintype.card_pi, Fintype.card_fin])).trans
      (Fintype.equivFin (∀ l : Fin k, Fin (u (f l)))).symm
  let mkE (u v : Fin m → ℕ) :
      (Σ f : Fin k → Fin m, Fin (∏ l, u (f l)) × Fin (∏ l, v (f l))) ≃
      (Fin k → Σ i : Fin m, Fin (u i) × Fin (v i)) :=
    ⟨fun ⟨f, (x, y)⟩ l ↦ ⟨f l, (eFin u f x l, eFin v f y l)⟩,
     fun w ↦ ⟨fun l ↦ (w l).1, ((eFin u _).symm fun l ↦ (w l).2.1,
       (eFin v _).symm fun l ↦ (w l).2.2)⟩,
     fun ⟨_, (_, _)⟩ ↦ by simp only [Equiv.symm_apply_apply],
     fun _ ↦ by funext l; simp only [Equiv.apply_symm_apply]⟩
  rw [triIso_iff]
  refine ⟨mkE a b, mkE b c, mkE c a,
    fun ⟨f₁, (p₁, q₁)⟩ ⟨f₂, (q₂, r₂)⟩ ⟨f₃, (r₃, p₃)⟩ ↦ ?_⟩
  simp only [mkE, Equiv.coe_fn_mk, triTensorPow_apply]
  by_cases hf : f₁ = f₂ ∧ f₁ = f₃
  · rcases hf with ⟨rfl, rfl⟩; simp only [triSigmaDirectSum_same, matMulTensor_apply]
    have hq : q₁ = q₂ ↔ ∀ l, eFin b f₁ q₁ l = eFin b f₁ q₂ l := by
      rw [← funext_iff, Equiv.apply_eq_iff_eq]
    have hr : r₂ = r₃ ↔ ∀ l, eFin c f₁ r₂ l = eFin c f₁ r₃ l := by
      rw [← funext_iff, Equiv.apply_eq_iff_eq]
    have hp : p₃ = p₁ ↔ ∀ l, eFin a f₁ p₃ l = eFin a f₁ p₁ l := by
      rw [← funext_iff, Equiv.apply_eq_iff_eq]
    by_cases hall : q₁ = q₂ ∧ r₂ = r₃ ∧ p₃ = p₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
      have hall' : ∀ l, eFin b f₁ q₁ l = eFin b f₁ q₂ l ∧
          eFin c f₁ r₂ l = eFin c f₁ r₃ l ∧ eFin a f₁ p₃ l = eFin a f₁ p₁ l :=
        fun l ↦ ⟨(hq.mp hall.1) l, (hr.mp hall.2.1) l, (hp.mp hall.2.2) l⟩
      exact (Finset.prod_eq_one fun l _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall' l) h).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
      have hex : ∃ l : Fin k, ¬ (eFin b f₁ q₁ l = eFin b f₁ q₂ l ∧
          eFin c f₁ r₂ l = eFin c f₁ r₃ l ∧ eFin a f₁ p₃ l = eFin a f₁ p₁ l) := by
        by_contra hnot; push Not at hnot
        exact hall ⟨hq.mpr fun l ↦ (hnot l).1, hr.mpr fun l ↦ (hnot l).2.1,
          hp.mpr fun l ↦ (hnot l).2.2⟩
      rcases hex with ⟨l₀, hl₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ l₀)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hl₀)).symm
  · rw [triSigmaDirectSum_of_ne _ _ _ _ hf]
    have hex : ∃ l : Fin k, ¬ (f₁ l = f₂ l ∧ f₁ l = f₃ l) := by
      by_contra hnot; push Not at hnot
      exact hf ⟨funext fun l ↦ (hnot l).1, funext fun l ↦ (hnot l).2⟩
    rcases hex with ⟨l₀, hl₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ l₀)
      (triSigmaDirectSum_of_ne _ _ _ _ hl₀)).symm

/-- Multinomial power identity for matrix-dimension sums. -/
theorem sum_prod_rpow_eq_pow {m k : ℕ} (a b c : Fin m → ℕ) (τ : ℝ) :
    (∑ f : Fin k → Fin m,
        (((∏ l : Fin k, a (f l)) * (∏ l : Fin k, b (f l)) * (∏ l : Fin k, c (f l)) : ℕ) : ℝ) ^ τ) =
      (∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ) ^ k := by
  have hterm : ∀ f : Fin k → Fin m,
      (((∏ l : Fin k, a (f l)) * (∏ l : Fin k, b (f l)) * (∏ l : Fin k, c (f l)) : ℕ) : ℝ) ^ τ =
        ∏ l : Fin k, ((a (f l) * b (f l) * c (f l) : ℕ) : ℝ) ^ τ := fun f ↦ by
    have hprod : ((∏ l : Fin k, a (f l)) * (∏ l : Fin k, b (f l)) * (∏ l : Fin k, c (f l)) : ℕ) =
        ∏ l : Fin k, (a (f l) * b (f l) * c (f l)) := by simp only [Finset.prod_mul_distrib]
    rw [hprod, Nat.cast_prod, finset_prod_rpow _ _ _ (fun _ _ ↦ by positivity)]
  simp_rw [hterm]; rw [Finset.sum_pow']
  have hpi : (Fintype.piFinset fun _ : Fin k ↦ (Finset.univ : Finset (Fin m))) = Finset.univ := by
    ext f; simp
  rw [hpi]

private lemma mem_tauValueSet_pow {F : Type*} [Field F] {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] {T : X × Y × Z → F} {τ : ℝ}
    {n m : ℕ} (a b c : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (hres : TriRestrictsTo F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i))
      (triTensorPow (symTensor T) n)) (k : ℕ) :
    ∃ (a' b' c' : Fin (m ^ k) → ℕ),
      (∀ i, 0 < a' i) ∧ (∀ i, 0 < b' i) ∧ (∀ i, 0 < c' i) ∧
      TriRestrictsTo F (triSigmaDirectSum fun i ↦ matMulTensor F (a' i) (b' i) (c' i))
        (triTensorPow (symTensor T) (n * k)) ∧
      (∑ i : Fin (m ^ k), ((a' i * b' i * c' i : ℕ) : ℝ) ^ τ) =
        (∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ) ^ k := by
  let e : Fin (m ^ k) ≃ (Fin k → Fin m) :=
    (Equiv.cast (by simp [Fintype.card_pi, Fintype.card_fin])).trans
      (Fintype.equivFin (Fin k → Fin m)).symm
  refine ⟨fun t ↦ ∏ l, a (e t l), fun t ↦ ∏ l, b (e t l), fun t ↦ ∏ l, c (e t l),
    fun _ ↦ Finset.prod_pos fun _ _ ↦ ha _, fun _ ↦ Finset.prod_pos fun _ _ ↦ hb _,
    fun _ ↦ Finset.prod_pos fun _ _ ↦ hc _, ?_, ?_⟩
  · exact ((((triIso_triSigmaDirectSum_reindex
      (fun f : Fin k → Fin m ↦
        matMulTensor F (∏ l, a (f l)) (∏ l, b (f l)) (∏ l, c (f l))) e).trans
      (triIso_triTensorPow_triSigmaDirectSum_matMul F a b c)).triRestrictsTo).trans
      (hres.triTensorPow k)).trans (triIso_triTensorPow_mul (symTensor T) n k).symm.triRestrictsTo
  · rw [Fintype.sum_equiv e _ (fun f : Fin k → Fin m ↦
        (((∏ l, a (f l)) * (∏ l, b (f l)) * (∏ l, c (f l)) : ℕ) : ℝ) ^ τ) (fun _ ↦ rfl)]
    exact sum_prod_rpow_eq_pow a b c τ

/-- Supermultiplicativity of `tauValue` under Kronecker products. -/
theorem tauValue_triKron_ge (F : Type*) [Field F] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite Z₁] [Finite X₂] [Finite Y₂] [Finite Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → F) (T₂ : X₂ × Y₂ × Z₂ → F) (τ : ℝ) :
    tauValue F T₁ τ * tauValue F T₂ τ ≤ tauValue F (triKron T₁ T₂) τ := by
  let _ := Fintype.ofFinite X₁; let _ := Fintype.ofFinite Y₁; let _ := Fintype.ofFinite Z₁
  let _ := Fintype.ofFinite X₂; let _ := Fintype.ofFinite Y₂; let _ := Fintype.ofFinite Z₂
  have hprod : ∀ v₁ ∈ tauValueSet F T₁ τ, ∀ v₂ ∈ tauValueSet F T₂ τ,
      v₁ * v₂ ≤ tauValue F (triKron T₁ T₂) τ := by
    intro v₁ hv₁ v₂ hv₂
    rw [mem_tauValueSet_iff] at hv₁ hv₂
    rcases hv₁ with ⟨n₁, m₁, hn₁, a₁, b₁, c₁, ha₁, hb₁, hc₁, hres₁, rfl⟩
    rcases hv₂ with ⟨n₂, m₂, hn₂, a₂, b₂, c₂, ha₂, hb₂, hc₂, hres₂, rfl⟩
    obtain ⟨a₁', b₁', c₁', ha₁', hb₁', hc₁', hres₁', hsum₁'⟩ :=
      mem_tauValueSet_pow a₁ b₁ c₁ ha₁ hb₁ hc₁ hres₁ n₂ (τ := τ)
    obtain ⟨a₂', b₂', c₂', ha₂', hb₂', hc₂', hres₂', hsum₂'⟩ :=
      mem_tauValueSet_pow a₂ b₂ c₂ ha₂ hb₂ hc₂ hres₂ n₁ (τ := τ)
    have hres₂'' : TriRestrictsTo F
        (triSigmaDirectSum fun i ↦ matMulTensor F (a₂' i) (b₂' i) (c₂' i))
        (triTensorPow (symTensor T₂) (n₁ * n₂)) := by rwa [mul_comm n₂ n₁] at hres₂'
    let e : Fin (m₁ ^ n₂ * m₂ ^ n₁) ≃ Fin (m₁ ^ n₂) × Fin (m₂ ^ n₁) := finProdFinEquiv.symm
    have hres_kron : TriRestrictsTo F
        (triSigmaDirectSum fun t : Fin (m₁ ^ n₂ * m₂ ^ n₁) ↦
          matMulTensor F (a₁' (e t).1 * a₂' (e t).2) (b₁' (e t).1 * b₂' (e t).2)
            (c₁' (e t).1 * c₂' (e t).2))
        (triTensorPow (symTensor (triKron T₁ T₂)) (n₁ * n₂)) :=
      (((triIso_triSigmaDirectSum_reindex _ e).trans
        (triIso_triKron_triSigmaDirectSum_matMul F a₁' b₁' c₁' a₂' b₂' c₂')).triRestrictsTo.trans
        (hres₁'.triKron hres₂'')).trans
        ((triIso_triTensorPow_triKron (symTensor T₁) (symTensor T₂) (n₁ * n₂)).symm.trans
          ((triIso_symTensor_triKron T₁ T₂).symm.triTensorPow (n₁ * n₂))).triRestrictsTo
    have hge := tauValue_ge_of_witness F (triKron T₁ T₂) τ (Nat.mul_pos hn₁ hn₂)
      (fun t ↦ a₁' (e t).1 * a₂' (e t).2) (fun t ↦ b₁' (e t).1 * b₂' (e t).2)
      (fun t ↦ c₁' (e t).1 * c₂' (e t).2)
      (fun _ ↦ Nat.mul_pos (ha₁' _) (ha₂' _)) (fun _ ↦ Nat.mul_pos (hb₁' _) (hb₂' _))
      (fun _ ↦ Nat.mul_pos (hc₁' _) (hc₂' _)) hres_kron
    have hsum_kron :
        (∑ t : Fin (m₁ ^ n₂ * m₂ ^ n₁),
          (((a₁' (e t).1 * a₂' (e t).2) * (b₁' (e t).1 * b₂' (e t).2) *
            (c₁' (e t).1 * c₂' (e t).2) : ℕ) : ℝ) ^ τ) =
          (∑ i : Fin m₁, ((a₁ i * b₁ i * c₁ i : ℕ) : ℝ) ^ τ) ^ n₂ *
          (∑ j : Fin m₂, ((a₂ j * b₂ j * c₂ j : ℕ) : ℝ) ^ τ) ^ n₁ := by
      rw [Fintype.sum_equiv e _ (fun p : Fin (m₁ ^ n₂) × Fin (m₂ ^ n₁) ↦
          (((a₁' p.1 * a₂' p.2) * (b₁' p.1 * b₂' p.2) * (c₁' p.1 * c₂' p.2) : ℕ) : ℝ) ^ τ)
          (fun _ ↦ rfl), Fintype.sum_prod_type]
      have hfac : ∀ i j,
          (((a₁' i * a₂' j) * (b₁' i * b₂' j) * (c₁' i * c₂' j) : ℕ) : ℝ) ^ τ =
            ((a₁' i * b₁' i * c₁' i : ℕ) : ℝ) ^ τ * ((a₂' j * b₂' j * c₂' j : ℕ) : ℝ) ^ τ :=
        fun i j ↦ by
          rw [show (a₁' i * a₂' j) * (b₁' i * b₂' j) * (c₁' i * c₂' j) =
              (a₁' i * b₁' i * c₁' i) * (a₂' j * b₂' j * c₂' j) by ring,
            Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]; rw [hsum₁', hsum₂']
    rw [hsum_kron] at hge
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
    have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
    have hS₁ : 0 ≤ ∑ i : Fin m₁, ((a₁ i * b₁ i * c₁ i : ℕ) : ℝ) ^ τ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hS₂ : 0 ≤ ∑ j : Fin m₂, ((a₂ j * b₂ j * c₂ j : ℕ) : ℝ) ^ τ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have heq : ((∑ i : Fin m₁, ((a₁ i * b₁ i * c₁ i : ℕ) : ℝ) ^ τ) ^ n₂ *
          (∑ j : Fin m₂, ((a₂ j * b₂ j * c₂ j : ℕ) : ℝ) ^ τ) ^ n₁) ^
        (1 / (3 * ((n₁ * n₂ : ℕ) : ℝ))) =
        (∑ i : Fin m₁, ((a₁ i * b₁ i * c₁ i : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n₁ : ℝ))) *
        (∑ j : Fin m₂, ((a₂ j * b₂ j * c₂ j : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n₂ : ℝ))) := by
      rw [Real.mul_rpow (pow_nonneg hS₁ n₂) (pow_nonneg hS₂ n₁),
        ← Real.rpow_natCast _ n₂, ← Real.rpow_natCast _ n₁,
        ← Real.rpow_mul hS₁, ← Real.rpow_mul hS₂]
      congr 1 <;> (congr 1; push_cast; field_simp)
    rwa [heq] at hge
  have hstep1 : ∀ v₂ ∈ tauValueSet F T₂ τ,
      tauValue F T₁ τ * v₂ ≤ tauValue F (triKron T₁ T₂) τ := fun v₂ hv₂ ↦ by
    have hv₂_nn : 0 ≤ v₂ := by
      rw [mem_tauValueSet_iff] at hv₂; rcases hv₂ with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
    rcases hv₂_nn.eq_or_lt with rfl | hv₂_pos
    · simpa using tauValue_nonneg F (triKron T₁ T₂) τ
    · rw [← le_div_iff₀ hv₂_pos]
      exact csSup_le (nonempty_tauValueSet F T₁ τ) fun v₁ hv₁ ↦
        (le_div_iff₀ hv₂_pos).mpr (hprod v₁ hv₁ v₂ hv₂)
  rcases (tauValue_nonneg F T₁ τ).eq_or_lt with hT₁0 | hT₁_pos
  · rw [← hT₁0, zero_mul]; exact tauValue_nonneg F (triKron T₁ T₂) τ
  · rw [mul_comm, ← le_div_iff₀ hT₁_pos]
    exact csSup_le (nonempty_tauValueSet F T₂ τ) fun v₂ hv₂ ↦
      (le_div_iff₀ hT₁_pos).mpr (by rw [mul_comm]; exact hstep1 v₂ hv₂)

/-- `symTensor` commutes with `triTensorPow` up to `TriIso`. -/
theorem triIso_symTensor_triTensorPow {R X Y Z : Type*} [CommMonoid R]
    (T : X × Y × Z → R) (k : ℕ) :
    TriIso (symTensor (triTensorPow T k)) (triTensorPow (symTensor T) k) := by
  have h1 := (triIso_triTensorPow_triRotate T k).symm
  have h2 := h1.triRotate.trans (triIso_triTensorPow_triRotate (triRotate T) k).symm
  have h3 := (h1.triKron h2).trans (triIso_triTensorPow_triKron _ _ k).symm
  exact ((TriIso.refl _).triKron h3).trans (triIso_triTensorPow_triKron _ _ k).symm

/-- For every `k ≥ 1`, `tauValue F (triTensorPow T k) τ = (tauValue F T τ) ^ k`. -/
theorem tauValue_triTensorPow (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) {k : ℕ} (hk : 1 ≤ k) (τ : ℝ) :
    tauValue F (triTensorPow T k) τ = (tauValue F T τ) ^ k := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite Z
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_tauValueSet F _ τ) fun v hv ↦ ?_
    rw [mem_tauValueSet_iff] at hv
    rcases hv with ⟨n, m, hn, a, b, c, ha, hb, hc, hres, rfl⟩
    have hres' :=
      (hres.trans ((triIso_symTensor_triTensorPow T k).triTensorPow n).triRestrictsTo).trans
        (triIso_triTensorPow_mul (symTensor T) k n).symm.triRestrictsTo
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
      (tauValue_ge_of_witness F T τ (Nat.mul_pos hk hn) a b c ha hb hc hres') k
    have hlhs : ((∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ) ^
          (1 / (3 * ((k * n : ℕ) : ℝ)))) ^ k =
        (∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n : ℝ))) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      congr 1; push_cast; field_simp
    rwa [hlhs] at hpow
  · induction k, hk using Nat.le_induction with
    | base => rw [pow_one, TriIso.tauValue_eq (triIso_triTensorPow_one T) τ]
    | succ k _ ih =>
      rw [pow_succ, TriIso.tauValue_eq (triIso_triTensorPow_add T k 1) τ,
        TriIso.tauValue_eq ((TriIso.refl _).triKron (triIso_triTensorPow_one T)) τ]
      exact (mul_le_mul_of_nonneg_right ih (tauValue_nonneg F T τ)).trans
        (tauValue_triKron_ge F (triTensorPow T k) T τ)

/-- Symmetrizing `symTensor T` is isomorphic to the cube `(symTensor T)^{\otimes 3}`. -/
theorem triIso_symTensor_symTensor {R X Y Z : Type*} [CommMonoid R] (T : X × Y × Z → R) :
    TriIso (symTensor (symTensor T)) (triTensorPow (symTensor T) 3) := by
  let S := symTensor T
  have hrot1 : TriIso (triRotate S) S := triIso_triRotate_symTensor T
  have hrot2 : TriIso (triRotate (triRotate S)) S := hrot1.triRotate.trans hrot1
  have hkron : TriIso (symTensor S) (triKron S (triKron S S)) :=
    (TriIso.refl S).triKron (hrot1.triKron hrot2)
  have hpow2 : TriIso (triTensorPow S 2) (triKron S S) :=
    (triIso_triTensorPow_add S 1 1).trans
      ((triIso_triTensorPow_one S).triKron (triIso_triTensorPow_one S))
  have hpow3 : TriIso (triTensorPow S 3) (triKron S (triKron S S)) :=
    (show 3 = 1 + 2 from rfl) ▸ ((triIso_triTensorPow_add S 1 2).trans
      ((triIso_triTensorPow_one S).triKron hpow2))
  exact hkron.trans hpow3.symm

/-- Exact cube identity `tauValue F (symTensor T) τ = (tauValue F T τ) ^ 3`. -/
theorem tauValue_symTensor_eq (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) (τ : ℝ) :
    tauValue F (symTensor T) τ = (tauValue F T τ) ^ 3 := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite Z
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_tauValueSet F _ τ) fun v hv ↦ ?_
    rw [mem_tauValueSet_iff] at hv
    rcases hv with ⟨n, m, hn, a, b, c, ha, hb, hc, hres, rfl⟩
    have hres' : TriRestrictsTo F
        (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i))
        (triTensorPow (symTensor T) (3 * n)) :=
      (hres.trans ((triIso_symTensor_symTensor T).triTensorPow n).triRestrictsTo).trans
        (triIso_triTensorPow_mul (symTensor T) 3 n).symm.triRestrictsTo
    have hge := tauValue_ge_of_witness F T τ (by omega : 1 ≤ 3 * n) a b c ha hb hc hres'
    have hpow := pow_le_pow_left₀
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hge 3
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlhs : ((∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ) ^
          (1 / (3 * ((3 * n : ℕ) : ℝ)))) ^ (3 : ℕ) =
        (∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n : ℝ))) := by
      rw [← Real.rpow_natCast _ 3,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      congr 1; push_cast; field_simp
    rwa [hlhs] at hpow
  · have h1 := tauValue_triKron_ge F (triRotate T) (triRotate (triRotate T)) τ
    simp only [tauValue_triRotate] at h1
    have h2 := (mul_le_mul_of_nonneg_left h1 (tauValue_nonneg F T τ)).trans
      (tauValue_triKron_ge F T (triKron (triRotate T) (triRotate (triRotate T))) τ)
    simpa [symTensor, pow_three, mul_assoc] using h2

/-- Limit `((n + 1) : ℝ) ^ (n⁻¹) → 1` as `n → ∞`. -/
theorem tendsto_add_one_rpow_inv :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ ↦ (2 * Real.sqrt 2 : ℝ) * (Real.sqrt (n : ℝ))⁻¹)
        atTop (𝓝 0) := by
      have hsqrt := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1)))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlog_sq : Real.log ((n : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) := by
        rw [← Real.log_rpow (Real.sqrt_pos.mpr (by positivity)),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.sq_sqrt (by positivity)]
      have hlog_le : Real.log (Real.sqrt ((n : ℝ) + 1)) ≤ Real.sqrt ((n : ℝ) + 1) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))).trans (by linarith)
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsq_le : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) :=
        (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_mul (by norm_num) _)
      have hdiv : (n : ℝ)⁻¹ * (2 * (Real.sqrt 2 * Real.sqrt (n : ℝ))) =
          2 * Real.sqrt 2 * (Real.sqrt (n : ℝ))⁻¹ := by
        have hsr0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hnsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          (Real.mul_self_sqrt hn_pos.le).symm
        calc (n : ℝ)⁻¹ * (2 * (Real.sqrt 2 * Real.sqrt (n : ℝ)))
            = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ *
                (2 * (Real.sqrt 2 * Real.sqrt (n : ℝ))) := by rw [← hnsq]
          _ = 2 * Real.sqrt 2 * (Real.sqrt (n : ℝ))⁻¹ := by field_simp
      calc (n : ℝ)⁻¹ * Real.log ((n : ℝ) + 1)
          ≤ (n : ℝ)⁻¹ * (2 * (Real.sqrt 2 * Real.sqrt (n : ℝ))) := by
            rw [hlog_sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Real.sqrt 2 * (Real.sqrt (n : ℝ))⁻¹ := hdiv
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  rw [Real.exp_zero] at hexp
  exact hexp.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ by
    dsimp only [Function.comp_def]; rw [Real.rpow_def_of_pos (by positivity), mul_comm]⟩)

private lemma triRestrictsTo_triCopySum_triTensorPow_triDirectSum {R : Type*} [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) (K r : ℕ) :
    TriRestrictsTo R (triCopySum (triKron (triTensorPow T₁ r) (triTensorPow T₂ (K - r)))
      (Nat.choose K r)) (triTensorPow (triDirectSum T₁ T₂) K) := by
  classical
  let S : Finset (Finset (Fin K)) := Finset.powersetCard r (Finset.univ : Finset (Fin K))
  have hScard : Fintype.card S = Nat.choose K r := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let eS : Fin (Nat.choose K r) ≃ S :=
    (Equiv.cast (congrArg Fin hScard.symm)).trans (Fintype.equivFin S).symm
  let eSplit : ∀ s : S, Fin r ⊕ Fin (K - r) ≃ Fin K := fun s ↦
    have hs : s.1.card = r := (Finset.mem_powersetCard.mp s.2).2
    have hcard1 : Fintype.card {l : Fin K // l ∈ s.1} = r := by rw [Fintype.card_coe, hs]
    have hsc : Fintype.card {l : Fin K // ¬ l ∈ s.1} = K - r := by
      have : Fintype.card {l : Fin K // ¬ l ∈ s.1} = s.1ᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr
          ⟨fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩, fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [this, Finset.card_compl, Fintype.card_fin, hs]
    let e₁ : Fin r ≃ {l : Fin K // l ∈ s.1} :=
      (Equiv.cast (congrArg Fin hcard1.symm)).trans (Fintype.equivFin _).symm
    let e₂ : Fin (K - r) ≃ {l : Fin K // ¬ l ∈ s.1} :=
      (Equiv.cast (congrArg Fin hsc.symm)).trans (Fintype.equivFin _).symm
    (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s.1))
  let embedX : Fin (Nat.choose K r) × ((Fin r → X₁) × (Fin (K - r) → X₂)) → (Fin K → X₁ ⊕ X₂) :=
    fun ⟨idx, (u₁, u₂)⟩ l ↦ match (eSplit (eS idx)).symm l with
      | Sum.inl a => Sum.inl (u₁ a) | Sum.inr b => Sum.inr (u₂ b)
  let embedY : Fin (Nat.choose K r) × ((Fin r → Y₁) × (Fin (K - r) → Y₂)) → (Fin K → Y₁ ⊕ Y₂) :=
    fun ⟨idx, (u₁, u₂)⟩ l ↦ match (eSplit (eS idx)).symm l with
      | Sum.inl a => Sum.inl (u₁ a) | Sum.inr b => Sum.inr (u₂ b)
  let embedZ : Fin (Nat.choose K r) × ((Fin r → Z₁) × (Fin (K - r) → Z₂)) → (Fin K → Z₁ ⊕ Z₂) :=
    fun ⟨idx, (u₁, u₂)⟩ l ↦ match (eSplit (eS idx)).symm l with
      | Sum.inl a => Sum.inl (u₁ a) | Sum.inr b => Sum.inr (u₂ b)
  rw [triRestrictsTo_iff]
  refine ⟨fun x x' ↦ if x = embedX x' then 1 else 0,
    fun y y' ↦ if y = embedY y' then 1 else 0,
    fun z z' ↦ if z = embedZ z' then 1 else 0,
    fun ⟨i, (x₁, x₂)⟩ ⟨j, (y₁, y₂)⟩ ⟨k, (z₁, z₂)⟩ ↦ ?_⟩
  have hsum : (∑ x : Fin K → X₁ ⊕ X₂, ∑ y : Fin K → Y₁ ⊕ Y₂, ∑ z : Fin K → Z₁ ⊕ Z₂,
      triTensorPow (triDirectSum T₁ T₂) K (x, y, z) *
        (if x = embedX (i, (x₁, x₂)) then (1 : R) else 0) *
        (if y = embedY (j, (y₁, y₂)) then 1 else 0) *
        (if z = embedZ (k, (z₁, z₂)) then 1 else 0)) =
      triTensorPow (triDirectSum T₁ T₂) K
        (embedX (i, (x₁, x₂)), embedY (j, (y₁, y₂)), embedZ (k, (z₁, z₂))) := by
    rw [Finset.sum_eq_single (embedX (i, (x₁, x₂)))]
    · rw [Finset.sum_eq_single (embedY (j, (y₁, y₂)))]
      · rw [Finset.sum_eq_single (embedZ (k, (z₁, z₂)))]
        · simp
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, triCopySum_apply, triTensorPow_apply]
  have hisLeft : ∀ (idx : Fin (Nat.choose K r)) (l : Fin K),
      ((eSplit (eS idx)).symm l).isLeft = true ↔ l ∈ (eS idx).1 := fun idx l ↦ by
    cases hcase : (eSplit (eS idx)).symm l with
    | inl a =>
      have hl : l = eSplit (eS idx) (Sum.inl a) := (Equiv.symm_apply_eq _).mp hcase
      rw [hl]
      have hmem : eSplit (eS idx) (Sum.inl a) ∈ (eS idx).1 :=
        ((Equiv.cast _).trans (Fintype.equivFin {l : Fin K // l ∈ (eS idx).1}).symm a).2
      simp [hmem]
    | inr b =>
      have hl : l = eSplit (eS idx) (Sum.inr b) := (Equiv.symm_apply_eq _).mp hcase
      rw [hl]
      have hmem : ¬ eSplit (eS idx) (Sum.inr b) ∈ (eS idx).1 :=
        ((Equiv.cast _).trans (Fintype.equivFin {l : Fin K // ¬ l ∈ (eS idx).1}).symm b).2
      simp [hmem]
  by_cases hijk : i = j ∧ j = k
  · rcases hijk with ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h, triKron_apply, triTensorPow_apply,
      triTensorPow_apply, ← (eSplit (eS i)).prod_comp, Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun _ _ ↦ by simp [embedX, embedY, embedZ, triDirectSum_inl]
    · exact Finset.prod_congr rfl fun _ _ ↦ by simp [embedX, embedY, embedZ, triDirectSum_inr]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hijk]
    have hdiff : ∃ l : Fin K,
        ((l ∈ (eS i).1) ≠ (l ∈ (eS j).1)) ∨ ((l ∈ (eS j).1) ≠ (l ∈ (eS k).1)) := by
      by_contra hnot; push Not at hnot
      exact hijk ⟨eS.injective (Subtype.ext (Finset.ext fun l ↦ eq_iff_iff.mp (hnot l).1)),
        eS.injective (Subtype.ext (Finset.ext fun l ↦ eq_iff_iff.mp (hnot l).2))⟩
    rcases hdiff with ⟨l₀, hl₀⟩
    symm; refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
    dsimp only [embedX, embedY, embedZ]
    cases hi_c : (eSplit (eS i)).symm l₀ <;> cases hj_c : (eSplit (eS j)).symm l₀ <;>
      cases hk_c : (eSplit (eS k)).symm l₀
    · exfalso
      have hi := (hisLeft i l₀).mp (by simp [hi_c])
      have hj := (hisLeft j l₀).mp (by simp [hj_c])
      have hk := (hisLeft k l₀).mp (by simp [hk_c])
      rcases hl₀ with hne | hne
      · exact hne (propext ⟨fun _ ↦ hj, fun _ ↦ hi⟩)
      · exact hne (propext ⟨fun _ ↦ hk, fun _ ↦ hj⟩)
    · exact triDirectSum_of_not_same T₁ T₂ _ _ _ (by simp)
    · exact triDirectSum_of_not_same T₁ T₂ _ _ _ (by simp)
    · exact triDirectSum_of_not_same T₁ T₂ _ _ _ (by simp)
    · exact triDirectSum_of_not_same T₁ T₂ _ _ _ (by simp)
    · exact triDirectSum_of_not_same T₁ T₂ _ _ _ (by simp)
    · exact triDirectSum_of_not_same T₁ T₂ _ _ _ (by simp)
    · exfalso
      have hi : l₀ ∉ (eS i).1 := fun h ↦ by have := (hisLeft i l₀).mpr h; simp [hi_c] at this
      have hj : l₀ ∉ (eS j).1 := fun h ↦ by have := (hisLeft j l₀).mpr h; simp [hj_c] at this
      have hk : l₀ ∉ (eS k).1 := fun h ↦ by have := (hisLeft k l₀).mpr h; simp [hk_c] at this
      rcases hl₀ with hne | hne
      · exact hne (propext ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hj⟩)
      · exact hne (propext ⟨fun h ↦ absurd h hj, fun h ↦ absurd h hk⟩)

private lemma triRestrictsTo_triDirectSum_left {R : Type*} [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    TriRestrictsTo R T₁ (triDirectSum T₁ T₂) := by
  classical
  rw [triRestrictsTo_iff]
  refine ⟨fun x x' ↦ if x = Sum.inl x' then 1 else 0, fun y y' ↦ if y = Sum.inl y' then 1 else 0,
    fun z z' ↦ if z = Sum.inl z' then 1 else 0, fun x' y' z' ↦ ?_⟩
  rw [Finset.sum_eq_single (Sum.inl x')]
  · rw [Finset.sum_eq_single (Sum.inl y')]
    · rw [Finset.sum_eq_single (Sum.inl z')]
      · simp [triDirectSum_inl]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma triRestrictsTo_triDirectSum_right {R : Type*} [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    TriRestrictsTo R T₂ (triDirectSum T₁ T₂) := by
  classical
  rw [triRestrictsTo_iff]
  refine ⟨fun x x' ↦ if x = Sum.inr x' then 1 else 0, fun y y' ↦ if y = Sum.inr y' then 1 else 0,
    fun z z' ↦ if z = Sum.inr z' then 1 else 0, fun x' y' z' ↦ ?_⟩
  rw [Finset.sum_eq_single (Sum.inr x')]
  · rw [Finset.sum_eq_single (Sum.inr y')]
    · rw [Finset.sum_eq_single (Sum.inr z')]
      · simp [triDirectSum_inr]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma triIso_triRotate_triDirectSum {R : Type*} [Zero R] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    TriIso (triRotate (triDirectSum T₁ T₂)) (triDirectSum (triRotate T₁) (triRotate T₂)) := by
  rw [triIso_iff]
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun y z x ↦ ?_⟩
  cases x <;> cases y <;> cases z <;>
    try (simp [triRotate_apply, triDirectSum_inl, triDirectSum_inr]; done)
  all_goals rw [triRotate_apply, triDirectSum_of_not_same _ _ _ _ _ (by simp),
    triDirectSum_of_not_same _ _ _ _ _ (by simp)]

private lemma triIso_triKron_swap4 {R A B C D A' B' C' D' A'' B'' C'' D'' : Type*} [CommSemigroup R]
    (P₁ : A × A' × A'' → R) (P₂ : B × B' × B'' → R)
    (P₃ : C × C' × C'' → R) (P₄ : D × D' × D'' → R) :
    TriIso (triKron (triKron P₁ P₂) (triKron P₃ P₄))
      (triKron (triKron P₁ P₃) (triKron P₂ P₄)) := by
  rw [triIso_iff]
  refine ⟨⟨fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)),
      fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)),
      fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)),
      fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
      simp only [Equiv.coe_fn_mk, triKron_apply]; ac_rfl⟩

private lemma triRestrictsTo_triCopySum_triTensorPow_triDirectSum_mul {R : Type*} [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (A₁ : X₁ × Y₁ × Z₁ → R) (A₂ : X₂ × Y₂ × Z₂ → R) (K r n : ℕ) :
    TriRestrictsTo R (triCopySum (triKron (triTensorPow A₁ (r * n))
        (triTensorPow A₂ ((K - r) * n))) ((Nat.choose K r) ^ n))
      (triTensorPow (triDirectSum A₁ A₂) (K * n)) := by
  classical
  have hL : TriIso (triCopySum (triKron (triTensorPow A₁ (r * n))
        (triTensorPow A₂ ((K - r) * n))) ((Nat.choose K r) ^ n))
      (triTensorPow (triCopySum (triKron (triTensorPow A₁ r)
        (triTensorPow A₂ (K - r))) (Nat.choose K r)) n) :=
    (triIso_triCopySum_of_triIso (((triIso_triTensorPow_mul A₁ r n).triKron
      (triIso_triTensorPow_mul A₂ (K - r) n)).trans
      (triIso_triTensorPow_triKron _ _ n).symm) _).trans
      (triIso_triCopySum_triTensorPow _ _ n).symm
  exact (hL.triRestrictsTo.trans
    ((triRestrictsTo_triCopySum_triTensorPow_triDirectSum A₁ A₂ K r).triTensorPow n)).trans
    (triIso_triTensorPow_mul (triDirectSum A₁ A₂) K n).symm.triRestrictsTo

private lemma triRestrictsTo_symTensor_triDirectSum_pow {F : Type*} [Field F]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → F) (T₂ : X₂ × Y₂ × Z₂ → F) (K r n : ℕ) :
    TriRestrictsTo F
      (triCopySum (triKron (triTensorPow (symTensor T₁) (r * n))
        (triTensorPow (symTensor T₂) ((K - r) * n))) ((Nat.choose K r) ^ (3 * n)))
      (triTensorPow (symTensor (triDirectSum T₁ T₂)) (K * n)) := by
  classical
  have hA := triRestrictsTo_triCopySum_triTensorPow_triDirectSum_mul T₁ T₂ K r n
  have hB := (triRestrictsTo_triCopySum_triTensorPow_triDirectSum_mul
      (triRotate T₁) (triRotate T₂) K r n).trans
    ((triIso_triRotate_triDirectSum T₁ T₂).symm.triTensorPow (K * n)).triRestrictsTo
  have hC := (triRestrictsTo_triCopySum_triTensorPow_triDirectSum_mul
      (triRotate (triRotate T₁)) (triRotate (triRotate T₂)) K r n).trans
    (((triIso_triRotate_triDirectSum (triRotate T₁) (triRotate T₂)).symm.trans
      (triIso_triRotate_triDirectSum T₁ T₂).symm.triRotate).triTensorPow (K * n)).triRestrictsTo
  have h_inner : TriIso
      (triKron (triKron (triTensorPow T₁ (r * n)) (triTensorPow T₂ ((K - r) * n)))
        (triKron (triKron (triTensorPow (triRotate T₁) (r * n))
            (triTensorPow (triRotate T₂) ((K - r) * n)))
          (triKron (triTensorPow (triRotate (triRotate T₁)) (r * n))
            (triTensorPow (triRotate (triRotate T₂)) ((K - r) * n)))))
      (triKron (triTensorPow (symTensor T₁) (r * n))
        (triTensorPow (symTensor T₂) ((K - r) * n))) :=
    (((TriIso.refl _).triKron (triIso_triKron_swap4 _ _ _ _)).trans
      (triIso_triKron_swap4 _ _ _ _)).trans
      ((((TriIso.refl _).triKron (triIso_triTensorPow_triKron _ _ _).symm).trans
        (triIso_triTensorPow_triKron _ _ _).symm).triKron
        (((TriIso.refl _).triKron (triIso_triTensorPow_triKron _ _ _).symm).trans
          (triIso_triTensorPow_triKron _ _ _).symm))
  have h_cp : TriIso
      (triCopySum (triKron (triTensorPow (symTensor T₁) (r * n))
        (triTensorPow (symTensor T₂) ((K - r) * n))) ((Nat.choose K r) ^ (3 * n)))
      (triKron (triCopySum (triKron (triTensorPow T₁ (r * n))
          (triTensorPow T₂ ((K - r) * n))) ((Nat.choose K r) ^ n))
        (triKron (triCopySum (triKron (triTensorPow (triRotate T₁) (r * n))
            (triTensorPow (triRotate T₂) ((K - r) * n))) ((Nat.choose K r) ^ n))
          (triCopySum (triKron (triTensorPow (triRotate (triRotate T₁)) (r * n))
            (triTensorPow (triRotate (triRotate T₂)) ((K - r) * n)))
            ((Nat.choose K r) ^ n)))) := by
    have h1 := (((TriIso.refl _).triKron (triIso_triCopySum_triCopySum_triKron _ _
        ((Nat.choose K r) ^ n) ((Nat.choose K r) ^ n))).trans
      (triIso_triCopySum_triCopySum_triKron _ _ ((Nat.choose K r) ^ n)
        ((Nat.choose K r) ^ n * (Nat.choose K r) ^ n))).trans
      (triIso_triCopySum_of_triIso h_inner _)
    have heq : (Nat.choose K r) ^ n * ((Nat.choose K r) ^ n * (Nat.choose K r) ^ n) =
        (Nat.choose K r) ^ (3 * n) := by ring
    rw [heq] at h1; exact h1.symm
  have hR : TriIso
      (triKron (triTensorPow (triDirectSum T₁ T₂) (K * n))
        (triKron (triTensorPow (triRotate (triDirectSum T₁ T₂)) (K * n))
          (triTensorPow (triRotate (triRotate (triDirectSum T₁ T₂))) (K * n))))
      (triTensorPow (symTensor (triDirectSum T₁ T₂)) (K * n)) :=
    ((TriIso.refl _).triKron
      (triIso_triTensorPow_triKron (triRotate (triDirectSum T₁ T₂))
        (triRotate (triRotate (triDirectSum T₁ T₂))) (K * n)).symm).trans
      (triIso_triTensorPow_triKron (triDirectSum T₁ T₂)
        (triKron (triRotate (triDirectSum T₁ T₂))
          (triRotate (triRotate (triDirectSum T₁ T₂)))) (K * n)).symm
  exact (h_cp.triRestrictsTo.trans (hA.triKron (hB.triKron hC))).trans hR.triRestrictsTo

/-- Superadditivity of `tauValue` under binary direct sums. -/
theorem tauValue_triDirectSum_ge (F : Type*) [Field F] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite Z₁] [Finite X₂] [Finite Y₂] [Finite Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → F) (T₂ : X₂ × Y₂ × Z₂ → F) (τ : ℝ) :
    tauValue F T₁ τ + tauValue F T₂ τ ≤ tauValue F (triDirectSum T₁ T₂) τ := by
  classical
  let _ := Fintype.ofFinite X₁; let _ := Fintype.ofFinite Y₁; let _ := Fintype.ofFinite Z₁
  let _ := Fintype.ofFinite X₂; let _ := Fintype.ofFinite Y₂; let _ := Fintype.ofFinite Z₂
  have hsum : ∀ v₁ ∈ tauValueSet F T₁ τ, ∀ v₂ ∈ tauValueSet F T₂ τ,
      v₁ + v₂ ≤ tauValue F (triDirectSum T₁ T₂) τ := by
    intro v₁ hv₁ v₂ hv₂
    have hv₁_nn : 0 ≤ v₁ := by
      rw [mem_tauValueSet_iff] at hv₁; rcases hv₁ with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
    have hv₂_nn : 0 ≤ v₂ := by
      rw [mem_tauValueSet_iff] at hv₂; rcases hv₂ with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
    rcases hv₁_nn.eq_or_lt with rfl | _
    · rw [zero_add]
      exact (le_csSup (bddAbove_tauValueSet F T₂ τ) hv₂).trans
        (tauValue_le_of_triRestrictsTo F (triRestrictsTo_triDirectSum_right T₁ T₂) τ)
    rcases hv₂_nn.eq_or_lt with rfl | _
    · rw [add_zero]
      exact (le_csSup (bddAbove_tauValueSet F T₁ τ) hv₁).trans
        (tauValue_le_of_triRestrictsTo F (triRestrictsTo_triDirectSum_left T₁ T₂) τ)
    rw [mem_tauValueSet_iff] at hv₁ hv₂
    rcases hv₁ with ⟨n₁, m₁, hn₁, a₁, b₁, c₁, ha₁, hb₁, hc₁, hres₁, rfl⟩
    rcases hv₂ with ⟨n₂, m₂, hn₂, a₂, b₂, c₂, ha₂, hb₂, hc₂, hres₂, rfl⟩
    obtain ⟨a₁', b₁', c₁', ha₁', hb₁', hc₁', hres₁', hsum₁'⟩ :=
      mem_tauValueSet_pow a₁ b₁ c₁ ha₁ hb₁ hc₁ hres₁ n₂ (τ := τ)
    obtain ⟨a₂', b₂', c₂', ha₂', hb₂', hc₂', hres₂', hsum₂'⟩ :=
      mem_tauValueSet_pow a₂ b₂ c₂ ha₂ hb₂ hc₂ hres₂ n₁ (τ := τ)
    set n := n₁ * n₂
    have hn : 1 ≤ n := Nat.mul_pos hn₁ hn₂
    have hres₂'' : TriRestrictsTo F
        (triSigmaDirectSum fun i ↦ matMulTensor F (a₂' i) (b₂' i) (c₂' i))
        (triTensorPow (symTensor T₂) n) := by rwa [mul_comm n₂ n₁] at hres₂'
    set u₁ := (∑ i : Fin m₁, ((a₁ i * b₁ i * c₁ i : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n₁ : ℝ)))
    set u₂ := (∑ j : Fin m₂, ((a₂ j * b₂ j * c₂ j : ℕ) : ℝ) ^ τ) ^ (1 / (3 * (n₂ : ℝ)))
    have hS₁_eq : ∑ i : Fin (m₁ ^ n₂), ((a₁' i * b₁' i * c₁' i : ℕ) : ℝ) ^ τ = u₁ ^ (3 * n) := by
      have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
      rw [hsum₁']; dsimp only [u₁]
      rw [← Real.rpow_natCast _ (3 * n),
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        show 1 / (3 * (n₁ : ℝ)) * ((3 * n : ℕ) : ℝ) = (n₂ : ℝ) by
          dsimp only [n]; push_cast; field_simp,
        Real.rpow_natCast]
    have hS₂_eq : ∑ j : Fin (m₂ ^ n₁), ((a₂' j * b₂' j * c₂' j : ℕ) : ℝ) ^ τ = u₂ ^ (3 * n) := by
      have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
      rw [hsum₂']; dsimp only [u₂]
      rw [← Real.rpow_natCast _ (3 * n),
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        show 1 / (3 * (n₂ : ℝ)) * ((3 * n : ℕ) : ℝ) = (n₁ : ℝ) by
          dsimp only [n]; push_cast; field_simp,
        Real.rpow_natCast]
    have hK_bound : ∀ K : ℕ, 1 ≤ K →
        (u₁ + u₂) / ((K : ℝ) + 1) ^ (K : ℝ)⁻¹ ≤ tauValue F (triDirectSum T₁ T₂) τ := by
      intro K hK
      have hbinom : (u₁ + u₂) ^ K =
          ∑ r ∈ Finset.range (K + 1), (Nat.choose K r : ℝ) * u₁ ^ r * u₂ ^ (K - r) := by
        rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      obtain ⟨r, _, hr_max⟩ := Finset.exists_max_image (Finset.range (K + 1))
        (fun r ↦ (Nat.choose K r : ℝ) * u₁ ^ r * u₂ ^ (K - r))
        ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hmax_ge : (u₁ + u₂) ^ K / ((K : ℝ) + 1) ≤
          (Nat.choose K r : ℝ) * u₁ ^ r * u₂ ^ (K - r) := by
        rw [div_le_iff₀ (by positivity), hbinom]
        calc _ ≤ ∑ _j ∈ Finset.range (K + 1), (Nat.choose K r : ℝ) * u₁ ^ r * u₂ ^ (K - r) :=
              Finset.sum_le_sum fun j hj ↦ hr_max j hj
          _ = (Nat.choose K r : ℝ) * u₁ ^ r * u₂ ^ (K - r) * ((K : ℝ) + 1) := by
              simp [Finset.sum_const, Finset.card_range, Nat.cast_add, Nat.cast_one]; ring
      obtain ⟨aA, bA, cA, haA, hbA, hcA, hresA', hsumA⟩ :=
        mem_tauValueSet_pow a₁' b₁' c₁' ha₁' hb₁' hc₁' hres₁' r (τ := τ)
      obtain ⟨aB, bB, cB, haB, hbB, hcB, hresB', hsumB⟩ :=
        mem_tauValueSet_pow a₂' b₂' c₂' ha₂' hb₂' hc₂' hres₂'' (K - r) (τ := τ)
      have hresA : TriRestrictsTo F (triSigmaDirectSum fun t ↦ matMulTensor F (aA t) (bA t) (cA t))
          (triTensorPow (symTensor T₁) (r * n)) := by rwa [mul_comm n r] at hresA'
      have hresB : TriRestrictsTo F (triSigmaDirectSum fun t ↦ matMulTensor F (aB t) (bB t) (cB t))
          (triTensorPow (symTensor T₂) ((K - r) * n)) := by rwa [mul_comm n (K - r)] at hresB'
      let mA := (m₁ ^ n₂) ^ r; let mB := (m₂ ^ n₁) ^ (K - r); let M := (Nat.choose K r) ^ (3 * n)
      let eAB : Fin (mA * mB) ≃ Fin mA × Fin mB := finProdFinEquiv.symm
      let eAll : Fin (M * (mA * mB)) ≃ Fin M × Fin (mA * mB) := finProdFinEquiv.symm
      let aAll : Fin (M * (mA * mB)) → ℕ := fun t ↦ aA (eAB (eAll t).2).1 * aB (eAB (eAll t).2).2
      let bAll : Fin (M * (mA * mB)) → ℕ := fun t ↦ bA (eAB (eAll t).2).1 * bB (eAB (eAll t).2).2
      let cAll : Fin (M * (mA * mB)) → ℕ := fun t ↦ cA (eAB (eAll t).2).1 * cB (eAB (eAll t).2).2
      have hresAB := ((triIso_triSigmaDirectSum_reindex _ eAB).trans
        (triIso_triKron_triSigmaDirectSum_matMul F aA bA cA aB bB cB)).triRestrictsTo.trans
        (hresA.triKron hresB)
      have hresAll := (((triIso_triSigmaDirectSum_reindex _ eAll).trans
        (triIso_triCopySum_triSigmaDirectSum _ M)).triRestrictsTo.trans
        (triRestrictsTo_triCopySum_of_triRestrictsTo hresAB M)).trans
        (triRestrictsTo_symTensor_triDirectSum_pow T₁ T₂ K r n)
      have hge := tauValue_ge_of_witness F (triDirectSum T₁ T₂) τ (Nat.mul_pos hK hn)
        aAll bAll cAll (fun _ ↦ Nat.mul_pos (haA _) (haB _)) (fun _ ↦ Nat.mul_pos (hbA _) (hbB _))
        (fun _ ↦ Nat.mul_pos (hcA _) (hcB _)) hresAll
      have hsumAll : ∑ t : Fin (M * (mA * mB)), ((aAll t * bAll t * cAll t : ℕ) : ℝ) ^ τ =
          ((Nat.choose K r : ℝ) * u₁ ^ r * u₂ ^ (K - r)) ^ (3 * n) := by
        rw [Fintype.sum_equiv eAll _ (fun p : Fin M × Fin (mA * mB) ↦
            (((aA (eAB p.2).1 * aB (eAB p.2).2) * (bA (eAB p.2).1 * bB (eAB p.2).2) *
              (cA (eAB p.2).1 * cB (eAB p.2).2) : ℕ) : ℝ) ^ τ) (fun _ ↦ rfl),
          Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Fintype.sum_equiv eAB _ (fun p : Fin mA × Fin mB ↦
            (((aA p.1 * aB p.2) * (bA p.1 * bB p.2) * (cA p.1 * cB p.2) : ℕ) : ℝ) ^ τ)
            (fun _ ↦ rfl), Fintype.sum_prod_type]
        have hfac : ∀ i j,
            (((aA i * aB j) * (bA i * bB j) * (cA i * cB j) : ℕ) : ℝ) ^ τ =
              ((aA i * bA i * cA i : ℕ) : ℝ) ^ τ * ((aB j * bB j * cB j : ℕ) : ℝ) ^ τ :=
          fun i j ↦ by
            rw [show (aA i * aB j) * (bA i * bB j) * (cA i * cB j) =
                (aA i * bA i * cA i) * (aB j * bB j * cB j) by ring,
              Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hsumA, hsumB, hS₁_eq, hS₂_eq]; dsimp only [M]; push_cast; ring
      rw [hsumAll] at hge
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hroot_le := (Real.rpow_le_rpow (by positivity)
        (pow_le_pow_left₀ (by positivity) hmax_ge (3 * n)) (by positivity)).trans hge
      have hlhs_eq : (((u₁ + u₂) ^ K / ((K : ℝ) + 1)) ^ (3 * n)) ^
            (1 / (3 * ((K * n : ℕ) : ℝ))) = (u₁ + u₂) / ((K : ℝ) + 1) ^ (K : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast _ (3 * n), ← Real.rpow_mul (by positivity),
          show ((3 * n : ℕ) : ℝ) * (1 / (3 * ((K * n : ℕ) : ℝ))) = (K : ℝ)⁻¹ by
            push_cast; field_simp,
          Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (u₁ + u₂) K,
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hK_pos.ne', Real.rpow_one]
      rwa [hlhs_eq] at hroot_le
    have htend : Tendsto (fun K : ℕ ↦ (u₁ + u₂) / ((K : ℝ) + 1) ^ (K : ℝ)⁻¹)
        atTop (𝓝 ((u₁ + u₂) / 1)) :=
      tendsto_const_nhds.div tendsto_add_one_rpow_inv one_ne_zero
    rw [div_one] at htend
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨1, hK_bound⟩)
  have hstep1 : ∀ v₂ ∈ tauValueSet F T₂ τ,
      tauValue F T₁ τ + v₂ ≤ tauValue F (triDirectSum T₁ T₂) τ := fun v₂ hv₂ ↦
    le_sub_iff_add_le.mp (csSup_le (nonempty_tauValueSet F T₁ τ) fun v₁ hv₁ ↦
      le_sub_iff_add_le.mpr (hsum v₁ hv₁ v₂ hv₂))
  rw [add_comm, ← le_sub_iff_add_le]
  exact csSup_le (nonempty_tauValueSet F T₂ τ) fun v₂ hv₂ ↦
    le_sub_iff_add_le.mpr (by rw [add_comm]; exact hstep1 v₂ hv₂)

private def copySumSuccEquiv (U : Type*) (k : ℕ) : (Fin k × U) ⊕ U ≃ Fin (k + 1) × U where
  toFun s := match s with | Sum.inl (i, u) => (i.castSucc, u) | Sum.inr u => (Fin.last k, u)
  invFun p := if h : p.1.1 < k then Sum.inl (⟨p.1.1, h⟩, p.2) else Sum.inr p.2
  left_inv s := by cases s <;> simp
  right_inv p := by
    rcases p with ⟨i, u⟩
    by_cases h : i.1 < k
    · simp [h]
    · have hi : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
      simp [hi]

/-- Superadditivity of `tauValue` under uniform direct sums `M ⊙ T`. -/
theorem tauValue_triCopySum_ge (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) (M : ℕ) (τ : ℝ) :
    (M : ℝ) * tauValue F T τ ≤ tauValue F (triCopySum T M) τ := by
  induction M with
  | zero => simpa using tauValue_nonneg F (triCopySum T 0) τ
  | succ M ih =>
    have hiso : TriIso (triDirectSum (triCopySum T M) T) (triCopySum T (M + 1)) := by
      rw [triIso_iff]
      refine ⟨copySumSuccEquiv X M, copySumSuccEquiv Y M, copySumSuccEquiv Z M, fun x y z ↦ ?_⟩
      cases x <;> cases y <;> cases z
      · rename_i a b c; rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; rcases c with ⟨k, z⟩
        simp [copySumSuccEquiv, triDirectSum_inl, triCopySum_apply]
      · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        simp [copySumSuccEquiv, triCopySum_apply, Fin.castSucc_ne_last]
      · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        simp [copySumSuccEquiv, triCopySum_apply, Fin.castSucc_ne_last]
      · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        simp [copySumSuccEquiv, triCopySum_apply, Fin.castSucc_ne_last]
      · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        simp [copySumSuccEquiv, triCopySum_apply, (Fin.castSucc_ne_last _).symm]
      · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        simp [copySumSuccEquiv, triCopySum_apply, (Fin.castSucc_ne_last _).symm]
      · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        simp [copySumSuccEquiv, triCopySum_apply, (Fin.castSucc_ne_last _).symm]
      · simp [copySumSuccEquiv, triDirectSum_inr, triCopySum_apply]
    rw [Nat.cast_succ, add_mul, one_mul, ← TriIso.tauValue_eq hiso τ]
    exact (add_le_add_left ih _).trans (tauValue_triDirectSum_ge F (triCopySum T M) T τ)

private def sigmaFinSuccEquiv {n : ℕ} (W : Fin (n + 1) → Type*) :
    (Σ i : Fin n, W i.castSucc) ⊕ W (Fin.last n) ≃ Σ i : Fin (n + 1), W i where
  toFun s := match s with
    | Sum.inl ⟨i, w⟩ => ⟨i.castSucc, w⟩
    | Sum.inr w => ⟨Fin.last n, w⟩
  invFun x := Fin.lastCases
    (motive := fun i ↦ W i → (Σ j : Fin n, W j.castSucc) ⊕ W (Fin.last n))
    (fun w ↦ Sum.inr w) (fun j w ↦ Sum.inl ⟨j, w⟩) x.1 x.2
  left_inv s := by
    rcases s with ⟨i, w⟩ | w <;> simp
  right_inv := fun ⟨i, w⟩ ↦
    Fin.lastCases (motive := fun i ↦ ∀ w : W i,
      (match Fin.lastCases (motive := fun k ↦ W k → (Σ j : Fin n, W j.castSucc) ⊕ W (Fin.last n))
        (fun w' ↦ Sum.inr w') (fun j w' ↦ Sum.inl ⟨j, w'⟩) i w with
       | Sum.inl ⟨j, w'⟩ => (⟨j.castSucc, w'⟩ : Σ k : Fin (n + 1), W k)
       | Sum.inr w' => ⟨Fin.last n, w'⟩) = ⟨i, w⟩)
      (fun _ ↦ by simp) (fun _ _ ↦ by simp) i w

private lemma tauValue_triSigmaDirectSum_fin_ge (F : Type*) [Field F] :
    ∀ (n : ℕ) (X' : Fin n → Type*) (Y' : Fin n → Type*) (Z' : Fin n → Type*)
      [∀ i, Finite (X' i)] [∀ i, Finite (Y' i)] [∀ i, Finite (Z' i)]
      (S : ∀ i, X' i × Y' i × Z' i → F) (τ : ℝ),
      ∑ i : Fin n, tauValue F (S i) τ ≤ tauValue F (triSigmaDirectSum S) τ
  | 0, _, _, _, _, _, _, S, τ => by simpa using tauValue_nonneg F (triSigmaDirectSum S) τ
  | n + 1, X', Y', Z', _, _, _, S, τ => by
    have hiso : TriIso
        (triDirectSum (triSigmaDirectSum fun i : Fin n ↦ S i.castSucc) (S (Fin.last n)))
        (triSigmaDirectSum S) := by
      refine triIso_iff.mpr ⟨sigmaFinSuccEquiv X', sigmaFinSuccEquiv Y', sigmaFinSuccEquiv Z',
        fun x y z ↦ ?_⟩
      cases x <;> cases y <;> cases z
      · rename_i a b c; rcases a with ⟨i, wx⟩; rcases b with ⟨j, wy⟩; rcases c with ⟨k, wz⟩
        rw [triDirectSum_inl]
        change triSigmaDirectSum (fun i : Fin n ↦ S i.castSucc) (⟨i, wx⟩, ⟨j, wy⟩, ⟨k, wz⟩) =
          triSigmaDirectSum S (⟨i.castSucc, wx⟩, ⟨j.castSucc, wy⟩, ⟨k.castSucc, wz⟩)
        by_cases h : i = j ∧ i = k
        · rcases h with ⟨rfl, rfl⟩; simp
        · have h' : ¬ (i.castSucc = j.castSucc ∧ i.castSucc = k.castSucc) := fun h' ↦
            h ⟨Fin.castSucc_inj.mp h'.1, Fin.castSucc_inj.mp h'.2⟩
          rw [triSigmaDirectSum_of_ne _ _ _ _ h, triSigmaDirectSum_of_ne _ _ _ _ h']
      · rename_i a b wz; rcases a with ⟨i, wx⟩; rcases b with ⟨j, wy⟩
        rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        exact (triSigmaDirectSum_of_ne S wx wy wz fun h ↦ Fin.castSucc_ne_last i h.2).symm
      · rename_i a wy c; rcases a with ⟨i, wx⟩; rcases c with ⟨k, wz⟩
        rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        exact (triSigmaDirectSum_of_ne S wx wy wz fun h ↦ Fin.castSucc_ne_last i h.1).symm
      · rename_i a wy wz; rcases a with ⟨i, wx⟩
        rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        exact (triSigmaDirectSum_of_ne S wx wy wz fun h ↦ Fin.castSucc_ne_last i h.1).symm
      · rename_i wx b c; rcases b with ⟨j, wy⟩; rcases c with ⟨k, wz⟩
        rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        exact (triSigmaDirectSum_of_ne S wx wy wz fun h ↦ (Fin.castSucc_ne_last j).symm h.1).symm
      · rename_i wx b wz; rcases b with ⟨j, wy⟩
        rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        exact (triSigmaDirectSum_of_ne S wx wy wz fun h ↦ (Fin.castSucc_ne_last j).symm h.1).symm
      · rename_i wx wy c; rcases c with ⟨k, wz⟩
        rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]
        exact (triSigmaDirectSum_of_ne S wx wy wz fun h ↦ (Fin.castSucc_ne_last k).symm h.2).symm
      · rename_i wx wy wz; rw [triDirectSum_inr]
        exact (triSigmaDirectSum_same S (Fin.last n) wx wy wz).symm
    let _ := fun i : Fin n ↦ Fintype.ofFinite (X' i.castSucc)
    let _ := fun i : Fin n ↦ Fintype.ofFinite (Y' i.castSucc)
    let _ := fun i : Fin n ↦ Fintype.ofFinite (Z' i.castSucc)
    rw [Fin.sum_univ_castSucc, ← TriIso.tauValue_eq hiso τ]
    exact (add_le_add_left
      (tauValue_triSigmaDirectSum_fin_ge F n (fun i ↦ X' i.castSucc) (fun i ↦ Y' i.castSucc)
        (fun i ↦ Z' i.castSucc) (fun i ↦ S i.castSucc) τ) _).trans
      (tauValue_triDirectSum_ge F (triSigmaDirectSum fun i : Fin n ↦ S i.castSucc)
        (S (Fin.last n)) τ)

/-- Superadditivity of `tauValue` over indexed sigma direct sums `⨁ i : ι, T i`. -/
theorem tauValue_triSigmaDirectSum_ge (F : Type*) [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : ι → Type*} [∀ i, Finite (X i)] [∀ i, Finite (Y i)] [∀ i, Finite (Z i)]
    (T : ∀ i, X i × Y i × Z i → F) (τ : ℝ) :
    ∑ i : ι, tauValue F (T i) τ ≤ tauValue F (triSigmaDirectSum T) τ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← e.sum_comp, ← TriIso.tauValue_eq (triIso_triSigmaDirectSum_reindex T e) τ]
  exact tauValue_triSigmaDirectSum_fin_ge F (Fintype.card ι) (fun i ↦ X (e i)) (fun i ↦ Y (e i))
    (fun i ↦ Z (e i)) (fun i ↦ T (e i)) τ

end Papers.arxiv_2010_05846
