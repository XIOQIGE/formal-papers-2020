module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Bryc, Jacek Wesołowski,
   Agnieszka Zięba, "Flows in near algebras with applications to harnesses", arXiv:2007.03082,
   https://arxiv.org/abs/2007.03082, DOI: https://doi.org/10.4064/cm8549-1-2022. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03082.FlowGenerators

/-!
# Double Near Algebra Structure and Two-Way Flows in Endomorphism Pairs

Formalization of Section 3.1 (Proposition 3.10, Eq. (3.23), `main.tex` lines 790--892) of
Bryc--Wesołowski--Zięba (*Flows in near algebras with applications to harnesses*,
`arXiv:2007.03082v3`):

1. **Double near algebra structure on `LeftNearAlgebra.Pair L` (Section 3.1)**:
   `instDoubleMonoidPair`, `instDoubleNearAlgebraPair`, affine evaluation `pairEval`
   (`pairEval_rmul`, `pairEval_lmul`), and unit characterizations `isLUnit_pair_iff_isUnit_snd`
   and `isRUnit_pair_iff_isUnit_fst`.
2. **Classification of two-way flows (Proposition 3.10, Eq. (3.23))**:
   `endPairB`, `exists_of_pair_isTwoWayFlow`, `isTwoWayFlow_pair_of_exists_b`,
   `isTwoWayFlow_pair_iff_exists_b`, and `isTwoWayFlow_endPair_iff_exists_b` for
   `L = Module.End ℝ V`.
3. **Boundary sharpness at `β = 0` (`main.tex` lines 827--832)**:
   `endPair_H_zero_not_isUnit_of_neg_one`.

## Main declarations

- `instDoubleMonoidPair`, `instDoubleNearAlgebraPair`, `pairEval`, `pairEval_def`,
  `pairEval_apply`, `pairEval_rmul`, `pairEval_lmul`, `pairLUnit`, `pairRUnit`,
  `isLUnit_pair_iff_isUnit_snd`, `isRUnit_pair_iff_isUnit_fst`
- `endPairB`, `endPairB_def`, `endPairB_zero`, `endPairB_ne_zero`, `pair_quadCurve_eq`,
  `pair_wru_eq`, `pair_xsru_eq`, `exists_of_pair_isTwoWayFlow`, `isTwoWayFlow_pair_of_exists_b`,
  `isTwoWayFlow_pair_iff_exists_b`, `isTwoWayFlow_endPair_iff_exists_b`,
  `endPair_H_zero_not_isUnit_of_neg_one`

## Source correspondence

- `main.tex` (Section 3.1, lines 790--892):
  - Section 3.1 carrier: `instDoubleMonoidPair`, `instDoubleNearAlgebraPair`, `pairEval`,
    `pairEval_rmul`, `pairEval_lmul`, `pairLUnit`, `pairRUnit`, `isLUnit_pair_iff_isUnit_snd`,
    `isRUnit_pair_iff_isUnit_fst`
  - Proposition 3.10, Eqs. (3.23)--(3.24), `main.tex:827-832`: `endPairB`,
    `exists_of_pair_isTwoWayFlow`, `isTwoWayFlow_pair_of_exists_b`,
    `isTwoWayFlow_pair_iff_exists_b`, `isTwoWayFlow_endPair_iff_exists_b`,
    `endPair_H_zero_not_isUnit_of_neg_one`
-/

@[expose] public section

namespace Papers.arxiv_2007_03082

open DoubleNearAlgebra
open LeftNearAlgebra (Pair)
open scoped DoubleNearAlgebra

/-! ### 1. Double near algebra structure on `LeftNearAlgebra.Pair L` -/

section DoubleStructure

/-- Double monoid structure on `LeftNearAlgebra.Pair L` for any semiring `L`. -/
instance instDoubleMonoidPair {L : Type*} [Semiring L] : DoubleMonoid (Pair L) where
  lmul a b := ⟨b.fst + a.fst * b.snd, a.snd * b.snd⟩
  lone := ⟨0, 1⟩
  rmul a b := a * b
  rone := 1
  lmul_assoc a b c := Pair.ext (by simp only [mul_assoc, _root_.add_mul, add_assoc])
    (mul_assoc a.snd b.snd c.snd)
  lone_lmul a := Pair.ext (by simp only [MulZeroClass.zero_mul, add_zero]) (one_mul a.snd)
  lmul_lone a := Pair.ext (by simp only [mul_one, zero_add]) (mul_one a.snd)
  rmul_assoc := mul_assoc
  rone_rmul := one_mul
  rmul_rone := mul_one

@[simp, grind =] theorem pair_lmul_fst {L : Type*} [Semiring L] (a b : Pair L) :
    (a ⋉ b).fst = b.fst + a.fst * b.snd := rfl
@[simp, grind =] theorem pair_lmul_snd {L : Type*} [Semiring L] (a b : Pair L) :
    (a ⋉ b).snd = a.snd * b.snd := rfl
@[simp, grind =] theorem pair_lone_fst {L : Type*} [Semiring L] :
    (DoubleMonoid.lone : Pair L).fst = 0 := rfl
@[simp, grind =] theorem pair_lone_snd {L : Type*} [Semiring L] :
    (DoubleMonoid.lone : Pair L).snd = 1 := rfl
@[simp, grind =] theorem pair_rmul_eq_mul {L : Type*} [Semiring L] (a b : Pair L) :
    a ⋊ b = a * b := rfl
@[simp, grind =] theorem pair_rone_eq_one {L : Type*} [Semiring L] :
    (DoubleMonoid.rone : Pair L) = 1 := rfl

/-- Double near algebra structure on `LeftNearAlgebra.Pair L` over an `R`-algebra ring `L`. -/
instance instDoubleNearAlgebraPair {R L : Type*} [CommSemiring R] [Ring L] [Algebra R L] :
    DoubleNearAlgebra R (Pair L) where
  lmul_add a b c := Pair.ext
    (by simp only [pair_lmul_fst, Pair.add_fst, Pair.add_snd, _root_.mul_add]; abel)
    (_root_.mul_add a.snd b.snd c.snd)
  lmul_smul r a b := Pair.ext
    (by simp only [pair_lmul_fst, Pair.smul_fst, Pair.smul_snd, Algebra.mul_smul_comm, smul_add])
    (Algebra.mul_smul_comm r a.snd b.snd)
  rmul_add := _root_.mul_add
  rmul_smul r a b := Pair.ext (Algebra.mul_smul_comm r a.fst b.fst) (by
    simp only [pair_rmul_eq_mul, Pair.mul_snd, Pair.smul_fst, Pair.smul_snd,
      Algebra.mul_smul_comm, smul_add])
  rmul_lone a := Pair.ext (MulZeroClass.mul_zero a.fst) (by
    simp only [pair_rmul_eq_mul, Pair.mul_snd, pair_lone_fst, MulZeroClass.mul_zero,
      pair_lone_snd, zero_add])
  lmul_rone a := Pair.ext (by
    simp only [pair_lmul_fst, pair_rone_eq_one, Pair.one_fst, Pair.one_snd,
      MulZeroClass.mul_zero, add_zero]) (MulZeroClass.mul_zero a.snd)

/-- Two-variable linear evaluation `pairEval a (X, Y) = X * a.fst + Y * a.snd`. -/
def pairEval {L : Type*} [Semiring L] (a : Pair L) (x : L × L) : L := x.1 * a.fst + x.2 * a.snd
/-- Definitional formula for `pairEval`. -/
theorem pairEval_def {L : Type*} [Semiring L] (a : Pair L) (x : L × L) :
    pairEval a x = x.1 * a.fst + x.2 * a.snd := rfl
@[simp, grind =] theorem pairEval_apply {L : Type*} [Semiring L] (a : Pair L) (x : L × L) :
    pairEval a x = x.1 * a.fst + x.2 * a.snd := rfl

/-- First-slot composition `pairEval b (pairEval a x, x.2) = pairEval (a ⋊ b) x`. -/
theorem pairEval_rmul {L : Type*} [Semiring L] (a b : Pair L) (x : L × L) :
    pairEval b (pairEval a x, x.2) = pairEval (a ⋊ b) x := by
  simp only [pairEval_apply, pair_rmul_eq_mul, Pair.mul_fst, Pair.mul_snd, _root_.add_mul,
    _root_.mul_add, mul_assoc, add_assoc]

/-- Second-slot composition `pairEval b (x.1, pairEval a x) = pairEval (a ⋉ b) x`. -/
theorem pairEval_lmul {L : Type*} [Semiring L] (a b : Pair L) (x : L × L) :
    pairEval b (x.1, pairEval a x) = pairEval (a ⋉ b) x := by
  simp only [pairEval_apply, pair_lmul_fst, pair_lmul_snd, _root_.add_mul, _root_.mul_add,
    mul_assoc, add_assoc]

/-- Bundled `⋉`-unit constructor on `Pair L` from `u : Lˣ` and `a₁ : L`. -/
def pairLUnit {L : Type*} [Ring L] (u : Lˣ) (a₁ : L) : LUnit (Pair L) where
  val := ⟨a₁, u⟩; inv := ⟨-(a₁ * ↑u⁻¹), ↑u⁻¹⟩
  val_lmul_inv := Pair.ext (by simp only [pair_lmul_fst, pair_lone_fst, neg_add_cancel])
    (Units.mul_inv u)
  inv_lmul_val := Pair.ext (by
    simp only [pair_lmul_fst, neg_mul, mul_assoc, Units.inv_mul, mul_one, add_neg_cancel,
      pair_lone_fst]) (Units.inv_mul u)

@[simp, grind =] theorem pairLUnit_val {L : Type*} [Ring L] (u : Lˣ) (a₁ : L) :
    (pairLUnit u a₁).val = ⟨a₁, u⟩ := rfl
@[simp, grind =] theorem pairLUnit_inv {L : Type*} [Ring L] (u : Lˣ) (a₁ : L) :
    (pairLUnit u a₁).inv = ⟨-(a₁ * ↑u⁻¹), ↑u⁻¹⟩ := rfl

/-- Bundled `⋊`-unit constructor on `Pair L` from `u : Lˣ` and `a₂ : L`. -/
def pairRUnit {L : Type*} [Ring L] (u : Lˣ) (a₂ : L) : RUnit (Pair L) where
  val := ⟨u, a₂⟩; inv := ⟨↑u⁻¹, -(a₂ * ↑u⁻¹)⟩
  val_rmul_inv := Pair.ext (Units.mul_inv u)
    (by simp only [pair_rmul_eq_mul, Pair.mul_snd, add_neg_cancel, pair_rone_eq_one, Pair.one_snd])
  inv_rmul_val := Pair.ext (Units.inv_mul u) (by
    simp only [pair_rmul_eq_mul, Pair.mul_snd, neg_mul, mul_assoc, Units.inv_mul, mul_one,
      neg_add_cancel, pair_rone_eq_one, Pair.one_snd])

@[simp, grind =] theorem pairRUnit_val {L : Type*} [Ring L] (u : Lˣ) (a₂ : L) :
    (pairRUnit u a₂).val = ⟨u, a₂⟩ := rfl
@[simp, grind =] theorem pairRUnit_inv {L : Type*} [Ring L] (u : Lˣ) (a₂ : L) :
    (pairRUnit u a₂).inv = ⟨↑u⁻¹, -(a₂ * ↑u⁻¹)⟩ := rfl

/-- An element of `Pair L` over a ring `L` is `⋉`-invertible iff its second coordinate is
invertible in `L`. -/
theorem isLUnit_pair_iff_isUnit_snd {L : Type*} [Ring L] {a : Pair L} :
    IsLUnit a ↔ IsUnit a.snd := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ha ↦ ⟨pairLUnit ha.unit a.fst, rfl⟩⟩
  have h1 : a.snd * u.inv.snd = 1 := by
    simpa only [hu, pair_lmul_snd, pair_lone_snd] using congrArg Pair.snd u.val_lmul_inv
  have h2 : u.inv.snd * a.snd = 1 := by
    simpa only [hu, pair_lmul_snd, pair_lone_snd] using congrArg Pair.snd u.inv_lmul_val
  exact ⟨⟨a.snd, u.inv.snd, h1, h2⟩, rfl⟩

/-- An element of `Pair L` over a ring `L` is `⋊`-invertible iff its first coordinate is
invertible in `L`. -/
theorem isRUnit_pair_iff_isUnit_fst {L : Type*} [Ring L] {a : Pair L} :
    IsRUnit a ↔ IsUnit a.fst := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ha ↦ ⟨pairRUnit ha.unit a.snd, rfl⟩⟩
  have h1 : a.fst * u.inv.fst = 1 := by
    simpa only [hu, pair_rmul_eq_mul, Pair.mul_fst, pair_rone_eq_one, Pair.one_fst] using
      congrArg Pair.fst u.val_rmul_inv
  have h2 : u.inv.fst * a.fst = 1 := by
    simpa only [hu, pair_rmul_eq_mul, Pair.mul_fst, pair_rone_eq_one, Pair.one_fst] using
      congrArg Pair.fst u.inv_rmul_val
  exact ⟨⟨a.fst, u.inv.fst, h1, h2⟩, rfl⟩

end DoubleStructure

/-! ### 2. Two-way flows in `LeftNearAlgebra.Pair L` over `ℝ` -/

section PairTwoWayFlow

/-- The conjugated operator family `B_{α, β}` appearing in the factorization of two-way flows in
`Pair L`: at `β = 0` it reduces piecewise to `(1 - α) • H + 1` (avoiding inversion of `H + 1`
when `H + 1` is singular), and for `β ≠ 0` it equals
`((1 - α) * (1 - β)) • H + (α * β) • (H_β * G * H_β⁻¹ʳ) + 1`, where `H_β = (1 - β) • H + 1`. -/
noncomputable def endPairB {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) (α β : ℝ) : L :=
  if β = 0 then (1 - α) • H + 1
  else ((1 - α) * (1 - β)) • H +
    (α * β) • (((1 - β) • H + 1) * G * Ring.inverse ((1 - β) • H + 1)) + 1

/-- Definitional formula for `endPairB`. -/
theorem endPairB_def {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) (α β : ℝ) :
    endPairB G H α β =
      if β = 0 then (1 - α) • H + 1
      else ((1 - α) * (1 - β)) • H +
        (α * β) • (((1 - β) • H + 1) * G * Ring.inverse ((1 - β) • H + 1)) + 1 := rfl

@[simp, grind =] theorem endPairB_zero {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) (α : ℝ) :
    endPairB G H α 0 = (1 - α) • H + 1 := by simp [endPairB]

theorem endPairB_ne_zero {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) (α : ℝ) {β : ℝ}
    (hβ : β ≠ 0) :
    endPairB G H α β =
      ((1 - α) * (1 - β)) • H +
        (α * β) • (((1 - β) • H + 1) * G * Ring.inverse ((1 - β) • H + 1)) + 1 := by
  simp [endPairB, hβ]

private lemma linShift_comm {L : Type*} [Ring L] [Algebra ℝ L] (H : L) (α β : ℝ) :
    ((1 - α) • H + 1) * ((1 - β) • H + 1) = ((1 - β) • H + 1) * ((1 - α) • H + 1) := by
  simp only [_root_.mul_add, _root_.add_mul, mul_one, one_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, smul_add, _root_.smul_smul]
  rw [mul_comm (1 - β) (1 - α)]; abel

private lemma linShift_comm_inv_left {L : Type*} [Ring L] [Algebra ℝ L] (H : L) (α β : ℝ)
    (hβ : IsUnit ((1 - β) • H + 1)) :
    Ring.inverse ((1 - β) • H + 1) * ((1 - α) • H + 1) =
      ((1 - α) • H + 1) * Ring.inverse ((1 - β) • H + 1) := by
  let v := hβ.unit; have hv : (v : L) = (1 - β) • H + 1 := rfl; rw [← hv, Ring.inverse_unit]
  calc (↑v⁻¹ : L) * ((1 - α) • H + 1)
      = (↑v⁻¹ : L) * (((1 - α) • H + 1) * ((v : L) * (↑v⁻¹ : L))) := by rw [Units.mul_inv, mul_one]
    _ = (↑v⁻¹ : L) * (((v : L) * ((1 - α) • H + 1)) * (↑v⁻¹ : L)) := by
        rw [← mul_assoc ((1 - α) • H + 1) (v : L), hv, linShift_comm H α β]
    _ = ((1 - α) • H + 1) * (↑v⁻¹ : L) := by simp only [← mul_assoc, Units.inv_mul, one_mul]

private lemma ring_inverse_mul_cancel_left {L : Type*} [Ring L] {x y : L} (hx : IsUnit x) :
    Ring.inverse x * (x * y) = y := by
  let u := hx.unit; rw [show x = (u : L) from rfl, Ring.inverse_unit, ← mul_assoc, Units.inv_mul,
    one_mul]

private lemma ring_inverse_mul_self {L : Type*} [Ring L] {x : L} (hx : IsUnit x) :
    Ring.inverse x * x = 1 := by
  simpa only [mul_one] using ring_inverse_mul_cancel_left (y := (1 : L)) hx

private lemma isUnit_ring_inverse {L : Type*} [Ring L] {x : L} (hx : IsUnit x) :
    IsUnit (Ring.inverse x) := by
  let u := hx.unit; rw [show x = (u : L) from rfl, Ring.inverse_unit]; exact (u⁻¹).isUnit

private lemma endPairB_eq_conj {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) (α : ℝ) {β : ℝ}
    (hβ0 : β ≠ 0) (hHβ : IsUnit ((1 - β) • H + 1)) :
    endPairB G H α β =
      ((1 - β) • H + 1) * (((1 - α) * (1 - β)) • H + (α * β) • G + 1) *
        Ring.inverse ((1 - β) • H + 1) := by
  let Hβ : L := (1 - β) • H + 1
  have hH_comm : Hβ * H = H * Hβ := by
    dsimp [Hβ]; simp only [_root_.mul_add, _root_.add_mul, mul_one, one_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [endPairB_ne_zero G H α hβ0]
  have h1 : Hβ * (((1 - α) * (1 - β)) • H + (α * β) • G + 1) * Ring.inverse Hβ =
      (((1 - α) * (1 - β)) • H + 1) * (Hβ * Ring.inverse Hβ) +
        (α * β) • (Hβ * G * Ring.inverse Hβ) := by
    simp only [_root_.mul_add, _root_.add_mul, mul_one, one_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, hH_comm, mul_assoc]; abel
  rw [h1, Ring.mul_inverse_cancel Hβ hHβ, mul_one]; abel

private lemma isUnit_endPairB_of_conj {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) (α : ℝ)
    {β : ℝ} (hβ0 : β ≠ 0) (hHβ : IsUnit ((1 - β) • H + 1))
    (hb : IsUnit (((1 - α) * (1 - β)) • H + (α * β) • G + 1)) :
    IsUnit (endPairB G H α β) ∧
      Ring.inverse (endPairB G H α β) =
        ((1 - β) • H + 1) * Ring.inverse (((1 - α) * (1 - β)) • H + (α * β) • G + 1) *
          Ring.inverse ((1 - β) • H + 1) := by
  let Hβ := hHβ.unit; let b := hb.unit
  have hB : endPairB G H α β = (Hβ : L) * (b : L) * (↑Hβ⁻¹ : L) := by
    rw [endPairB_eq_conj G H α hβ0 hHβ, ← Ring.inverse_unit Hβ]; rfl
  let Bunit : Lˣ := Hβ * b * Hβ⁻¹
  have hBunit : (Bunit : L) = endPairB G H α β := by simp only [Bunit, Units.val_mul, hB]
  refine ⟨⟨Bunit, hBunit⟩, ?_⟩
  have hinv_eq : (↑Bunit⁻¹ : L) = (Hβ : L) * (↑b⁻¹ : L) * (↑Hβ⁻¹ : L) := by
    simp only [Bunit, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  rw [← hBunit, Ring.inverse_unit, hinv_eq, ← Ring.inverse_unit b, ← Ring.inverse_unit Hβ]; rfl

private lemma isUnit_smul_of_ne_zero {L : Type*} [Ring L] [Algebra ℝ L] {c : ℝ} (hc : c ≠ 0)
    {x : L} (hx : IsUnit x) : IsUnit (c • x) := by
  let u := hx.unit
  refine ⟨⟨c • (u : L), c⁻¹ • (↑u⁻¹ : L), ?_, ?_⟩, rfl⟩ <;>
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.smul_smul,
      mul_inv_cancel₀ hc, inv_mul_cancel₀ hc, one_smul, Units.mul_inv, Units.inv_mul]

private lemma linQuadExpand {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) (a b c : ℝ) :
    (a • H + b • G + 1) * (c • H + 1) =
      (a * c) • (H * H) + (b * c) • (G * H) + (a + c) • H + b • G + 1 := by
  simp only [_root_.add_mul, _root_.mul_add, mul_one, one_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, smul_add, _root_.smul_smul, add_smul]
  rw [mul_comm c a, mul_comm c b]; abel

private lemma quad5_eq {V : Type*} [Add V] [SMul ℝ V] {v₁ v₂ v₃ v₄ v₅ : V}
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (hd : d₁ = d₂) (he : e₁ = e₂) :
    a₁ • v₁ + b₁ • v₂ + c₁ • v₃ + d₁ • v₄ + e₁ • v₅ =
      a₂ • v₁ + b₂ • v₂ + c₂ • v₃ + d₂ • v₄ + e₂ • v₅ := by rw [ha, hb, hc, hd, he]

private lemma quad3_eq {V : Type*} [Add V] [SMul ℝ V] {v₁ v₂ v₃ : V}
    {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    a₁ • v₁ + b₁ • v₂ + c₁ • v₃ = a₂ • v₁ + b₂ • v₂ + c₂ • v₃ := by rw [ha, hb, hc]

private lemma lin_quad_b_id1 {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) (r s u : ℝ) :
    (s * (u - r)) • ((((1 - r) * (1 - u)) • H + (r * u) • G + 1) * ((1 - s) • H + 1)) =
      (u * (s - r)) • ((((1 - r) * (1 - s)) • H + (r * s) • G + 1) * ((1 - u) • H + 1)) +
        (r * (u - s)) • ((((1 - s) * (1 - u)) • H + (s * u) • G + 1) * ((1 - r) • H + 1)) := by
  rw [linQuadExpand, linQuadExpand, linQuadExpand]; simp only [smul_add, _root_.smul_smul]
  have hsum : ∀ a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : ℝ,
      (a₁ • (H * H) + b₁ • (G * H) + c₁ • H + d₁ • G + e₁ • (1 : L)) +
        (a₂ • (H * H) + b₂ • (G * H) + c₂ • H + d₂ • G + e₂ • (1 : L)) =
        (a₁ + a₂) • (H * H) + (b₁ + b₂) • (G * H) + (c₁ + c₂) • H +
          (d₁ + d₂) • G + (e₁ + e₂) • (1 : L) := fun _ _ _ _ _ _ _ _ _ _ ↦ by
    simp only [add_smul]; abel
  rw [hsum]; exact quad5_eq (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma lin_quad_b_id2 {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) {r u : ℝ} (hu : u ≠ 0) :
    (1 - r) • ((r • G + 1) * ((1 - u) • H + 1)) -
        ((1 - u) * r / u) • ((u • G + 1) * ((1 - r) • H + 1)) =
      ((u - r) / u) • (((1 - r) * (1 - u)) • H + (r * u) • G + 1) := by
  have hrG : r • G + 1 = (0 : ℝ) • H + r • G + 1 := by simp
  have huG : u • G + 1 = (0 : ℝ) • H + u • G + 1 := by simp
  rw [hrG, huG, linQuadExpand, linQuadExpand]
  simp only [zero_mul, zero_smul, zero_add, smul_add, _root_.smul_smul]
  have hsub : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ,
      (a₁ • (G * H) + b₁ • H + c₁ • G + d₁ • (1 : L)) -
        (a₂ • (G * H) + b₂ • H + c₂ • G + d₂ • (1 : L)) =
        (a₁ - a₂) • (G * H) + (b₁ - b₂) • H + (c₁ - c₂) • G + (d₁ - d₂) • (1 : L) :=
    fun _ _ _ _ _ _ _ _ ↦ by simp only [sub_smul]; abel
  rw [hsub, show (1 - r) * (r * (1 - u)) - (1 - u) * r / u * (u * (1 - r)) = 0 by
    field_simp [hu]; ring, zero_smul, zero_add]
  exact quad3_eq (by field_simp [hu]) (by field_simp [hu]; ring) (by field_simp [hu]; ring)

/-- Explicit coordinate formula for `quadCurve (⟨G, H⟩ : Pair L) r`. -/
theorem pair_quadCurve_eq {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) (r : ℝ) :
    quadCurve (⟨G, H⟩ : Pair L) r = ⟨(1 - r) • (r • G + 1), r • ((1 - r) • H + 1)⟩ := by
  refine Pair.ext ?_ ?_
  · simp only [quadCurve_def, Pair.add_fst, Pair.smul_fst, pair_rone_eq_one, Pair.one_fst,
      pair_lone_fst, smul_zero, add_zero, smul_add, _root_.smul_smul]
    rw [mul_comm r (1 - r), add_comm]
  · simp only [quadCurve_def, Pair.add_snd, Pair.smul_snd, pair_rone_eq_one, Pair.one_snd,
      smul_zero, pair_lone_snd, smul_add, _root_.smul_smul]; abel

/-- Explicit coordinate formula for `huL.inv ⋉ quadCurve (⟨G, H⟩ : Pair L) r`. -/
theorem pair_wru_eq {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) {r u : ℝ} (hu0 : u ≠ 0)
    (hHu : IsUnit ((1 - u) • H + 1)) (huL : LUnit (Pair L))
    (hhuL : huL.val = quadCurve (⟨G, H⟩ : Pair L) u) :
    huL.inv ⋉ quadCurve (⟨G, H⟩ : Pair L) r =
      ⟨((u - r) / u) • ((((1 - r) * (1 - u)) • H + (r * u) • G + 1) *
          Ring.inverse ((1 - u) • H + 1)),
       (r / u) • (((1 - r) • H + 1) * Ring.inverse ((1 - u) • H + 1))⟩ := by
  let Hu : L := (1 - u) • H + 1; let Hr : L := (1 - r) • H + 1
  let uHu : Lˣ := ⟨u • Hu, u⁻¹ • Ring.inverse Hu,
    by simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.smul_smul]
       rw [inv_mul_cancel₀ hu0, one_smul, Ring.mul_inverse_cancel Hu hHu],
    by simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.smul_smul]
       rw [mul_inv_cancel₀ hu0, one_smul, ring_inverse_mul_self hHu]⟩
  have hhuL_eq : huL = pairLUnit uHu ((1 - u) • (u • G + 1)) := LUnit.ext <| by
    rw [hhuL, pair_quadCurve_eq, pairLUnit_val]
  subst hhuL_eq; have hinv_uHu : (↑uHu⁻¹ : L) = u⁻¹ • Ring.inverse Hu := rfl
  refine Pair.ext ?_ ?_
  · simp only [pairLUnit_inv, hinv_uHu, pair_quadCurve_eq, pair_lmul_fst]
    have h1 : (1 - r) • (r • G + 1) = ((1 - r) • ((r • G + 1) * Hu)) * Ring.inverse Hu := by
      rw [Algebra.smul_mul_assoc, mul_assoc, Ring.mul_inverse_cancel Hu hHu, mul_one]
    have h2 : -(r • (u⁻¹ • ((1 - u) • (u • G + 1) * (Ring.inverse Hu * Hr)))) =
        -((((1 - u) * r / u) • ((u • G + 1) * Hr)) * Ring.inverse Hu) := by
      rw [linShift_comm_inv_left H r u hHu, Algebra.smul_mul_assoc, _root_.smul_smul,
        _root_.smul_smul, ← mul_assoc (u • G + 1) Hr (Ring.inverse Hu), ← Algebra.smul_mul_assoc,
        show r * u⁻¹ * (1 - u) = (1 - u) * r / u by ring]
    have hfst : -((1 - u) • (u • G + 1) * (u⁻¹ • Ring.inverse Hu)) * (r • Hr) =
        -(r • (u⁻¹ • ((1 - u) • (u • G + 1) * (Ring.inverse Hu * Hr)))) := by
      rw [neg_mul, Algebra.mul_smul_comm, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
    rw [hfst, h1, h2, ← sub_eq_add_neg, ← _root_.sub_mul, lin_quad_b_id2 G H hu0,
      Algebra.smul_mul_assoc]
  · simp only [pairLUnit_inv, hinv_uHu, pair_quadCurve_eq, pair_lmul_snd, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, _root_.smul_smul]
    rw [linShift_comm_inv_left H r u hHu, ← div_eq_mul_inv]

private noncomputable def pairQruUnit {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) {r u : ℝ}
    (hu0 : u ≠ 0) (hur : u - r ≠ 0) (hHu : IsUnit ((1 - u) • H + 1))
    (hbru : IsUnit (((1 - r) * (1 - u)) • H + (r * u) • G + 1)) : Lˣ :=
  let Hu : L := (1 - u) • H + 1; let bru : L := ((1 - r) * (1 - u)) • H + (r * u) • G + 1
  ⟨((u - r) / u) • (bru * Ring.inverse Hu), (u / (u - r)) • (Hu * Ring.inverse bru),
    by simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.smul_smul]
       rw [show (u / (u - r)) * ((u - r) / u) = 1 by field_simp [hur, hu0], one_smul, mul_assoc,
         ← mul_assoc (Ring.inverse Hu), ring_inverse_mul_self hHu, one_mul,
         Ring.mul_inverse_cancel bru hbru],
    by simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.smul_smul]
       rw [show ((u - r) / u) * (u / (u - r)) = 1 by field_simp [hur, hu0], one_smul, mul_assoc,
         ← mul_assoc (Ring.inverse bru), ring_inverse_mul_self hbru, one_mul,
         Ring.mul_inverse_cancel Hu hHu]⟩

private lemma pairWru_eq_pairRUnit {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) {r u : ℝ}
    (hu0 : u ≠ 0) (hur : u - r ≠ 0) (hHu : IsUnit ((1 - u) • H + 1))
    (hbru : IsUnit (((1 - r) * (1 - u)) • H + (r * u) • G + 1))
    (huL : LUnit (Pair L)) (hhuL : huL.val = quadCurve (⟨G, H⟩ : Pair L) u)
    (wru : RUnit (Pair L)) (hwru : wru.val = huL.inv ⋉ quadCurve (⟨G, H⟩ : Pair L) r) :
    wru = pairRUnit (pairQruUnit G H hu0 hur hHu hbru)
      ((r / u) • (((1 - r) • H + 1) * Ring.inverse ((1 - u) • H + 1))) :=
  RUnit.ext <| by rw [hwru, pair_wru_eq G H hu0 hHu huL hhuL, pairRUnit_val]; rfl

private lemma pairQruUnit_snd_inv {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) {r u : ℝ}
    (hu0 : u ≠ 0) (hur : u - r ≠ 0) (hHu : IsUnit ((1 - u) • H + 1))
    (hbru : IsUnit (((1 - r) * (1 - u)) • H + (r * u) • G + 1)) :
    -(((r / u) • (((1 - r) • H + 1) * Ring.inverse ((1 - u) • H + 1))) *
        (↑(pairQruUnit G H hu0 hur hHu hbru)⁻¹ : L)) =
      -(r / (u - r)) • (((1 - r) • H + 1) *
        Ring.inverse (((1 - r) * (1 - u)) • H + (r * u) • G + 1)) := by
  have hinv_qru : (↑(pairQruUnit G H hu0 hur hHu hbru)⁻¹ : L) =
      (u / (u - r)) • (((1 - u) • H + 1) *
        Ring.inverse (((1 - r) * (1 - u)) • H + (r * u) • G + 1)) := rfl
  rw [hinv_qru, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.smul_smul, mul_assoc,
    ← mul_assoc (Ring.inverse ((1 - u) • H + 1)), ring_inverse_mul_self hHu, one_mul, neg_smul]
  congr 2; field_simp [hu0, hur]

private lemma pair_xsru_snd_eq {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) {r s u : ℝ}
    (hr : 0 < r) (hrs : r < s) (hsu : s < u)
    (hHu : IsUnit ((1 - u) • H + 1)) (hHr : IsUnit ((1 - r) • H + 1))
    (hbru : IsUnit (((1 - r) * (1 - u)) • H + (r * u) • G + 1)) :
    -((r / (u - r)) • (((1 - r) • H + 1) *
        Ring.inverse (((1 - r) * (1 - u)) • H + (r * u) • G + 1))) *
        (((u - s) / u) • ((((1 - s) * (1 - u)) • H + (s * u) • G + 1) *
          Ring.inverse ((1 - u) • H + 1))) +
        (s / u) • (((1 - s) • H + 1) * Ring.inverse ((1 - u) • H + 1)) =
      ((s - r) / (u - r)) • (Ring.inverse (endPairB G H u r) * endPairB G H s r) := by
  have hu0 : u ≠ 0 := (hr.trans (hrs.trans hsu)).ne'
  have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hsu).ne'
  let Hu : L := (1 - u) • H + 1; let Hr : L := (1 - r) • H + 1; let Hs : L := (1 - s) • H + 1
  let bru : L := ((1 - r) * (1 - u)) • H + (r * u) • G + 1
  let bsu : L := ((1 - s) * (1 - u)) • H + (s * u) • G + 1
  let brs : L := ((1 - r) * (1 - s)) • H + (r * s) • G + 1
  have hbur_eq : ((1 - u) * (1 - r)) • H + (u * r) • G + 1 = bru := by
    dsimp [bru]; rw [mul_comm (1 - u) (1 - r), mul_comm u r]
  have hbsr_eq : ((1 - s) * (1 - r)) • H + (s * r) • G + 1 = brs := by
    dsimp [brs]; rw [mul_comm (1 - s) (1 - r), mul_comm s r]
  have hinv_Bur := (isUnit_endPairB_of_conj G H u hr.ne' hHr (by rw [hbur_eq]; exact hbru)).2
  have hBsr := endPairB_eq_conj G H s hr.ne' hHr
  rw [hbur_eq] at hinv_Bur; rw [hbsr_eq] at hBsr
  rw [hinv_Bur, hBsr, mul_assoc (Hr * Ring.inverse bru) (Ring.inverse Hr) (Hr * brs * _),
    ← mul_assoc (Ring.inverse Hr) (Hr * brs) (Ring.inverse Hr), ring_inverse_mul_cancel_left hHr]
  have hL_term : (Hr * Ring.inverse bru) * ((s * (u - r)) • (bru * Hs)) *
      (Ring.inverse Hr * Ring.inverse Hu) = (s * (u - r)) • (Hs * Ring.inverse Hu) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
    rw [mul_assoc Hr (Ring.inverse bru) (bru * Hs), ring_inverse_mul_cancel_left hbru,
      ← mul_assoc (Hr * Hs) (Ring.inverse Hr) (Ring.inverse Hu), linShift_comm H r s,
      mul_assoc Hs Hr (Ring.inverse Hr), Ring.mul_inverse_cancel Hr hHr, mul_one]
  have hR1_term : (Hr * Ring.inverse bru) * ((u * (s - r)) • (brs * Hu)) *
      (Ring.inverse Hr * Ring.inverse Hu) =
      (u * (s - r)) • (Hr * Ring.inverse bru * brs * Ring.inverse Hr) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
    rw [mul_assoc (Hr * Ring.inverse bru) (brs * Hu) (Ring.inverse Hr * Ring.inverse Hu),
      mul_assoc brs Hu (Ring.inverse Hr * Ring.inverse Hu),
      ← mul_assoc Hu (Ring.inverse Hr) (Ring.inverse Hu), (linShift_comm_inv_left H u r hHr).symm,
      mul_assoc (Ring.inverse Hr) Hu (Ring.inverse Hu), Ring.mul_inverse_cancel Hu hHu, mul_one,
      ← mul_assoc (Hr * Ring.inverse bru) brs]
  have hR2_term : (Hr * Ring.inverse bru) * ((r * (u - s)) • (bsu * Hr)) *
      (Ring.inverse Hr * Ring.inverse Hu) =
      (r * (u - s)) • (Hr * Ring.inverse bru * bsu * Ring.inverse Hu) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
    rw [mul_assoc (Hr * Ring.inverse bru) (bsu * Hr) (Ring.inverse Hr * Ring.inverse Hu),
      mul_assoc bsu Hr (Ring.inverse Hr * Ring.inverse Hu),
      ← mul_assoc Hr (Ring.inverse Hr) (Ring.inverse Hu), Ring.mul_inverse_cancel Hr hHr, one_mul,
      ← mul_assoc (Hr * Ring.inverse bru) bsu]
  have hid_dist :
      (Hr * Ring.inverse bru) * ((s * (u - r)) • (bru * Hs)) *
          (Ring.inverse Hr * Ring.inverse Hu) =
        (Hr * Ring.inverse bru) * ((u * (s - r)) • (brs * Hu)) *
            (Ring.inverse Hr * Ring.inverse Hu) +
          (Hr * Ring.inverse bru) * ((r * (u - s)) • (bsu * Hr)) *
            (Ring.inverse Hr * Ring.inverse Hu) := by
    rw [← _root_.add_mul _ _ (Ring.inverse Hr * Ring.inverse Hu),
      ← _root_.mul_add (Hr * Ring.inverse bru), lin_quad_b_id1 G H r s u]
  rw [hL_term, hR1_term, hR2_term] at hid_dist
  have hsol : (u * (s - r)) • (Hr * Ring.inverse bru * brs * Ring.inverse Hr) =
      -((r * (u - s)) • (Hr * Ring.inverse bru * bsu * Ring.inverse Hu)) +
        (s * (u - r)) • (Hs * Ring.inverse Hu) := by rw [hid_dist]; abel
  have hdiv := congrArg (fun z : L ↦ (u * (u - r))⁻¹ • z) hsol
  simp only [smul_add, smul_neg, _root_.smul_smul,
    show (u * (u - r))⁻¹ * (u * (s - r)) = (s - r) / (u - r) by field_simp [hu0, hur],
    show (u * (u - r))⁻¹ * (r * (u - s)) = (r / (u - r)) * ((u - s) / u) by field_simp [hu0, hur],
    show (u * (u - r))⁻¹ * (s * (u - r)) = s / u by field_simp [hu0, hur]] at hdiv
  have hterm1 : -((r / (u - r)) • (Hr * Ring.inverse bru)) *
      (((u - s) / u) • (bsu * Ring.inverse Hu)) =
      -(((r / (u - r)) * ((u - s) / u)) • (Hr * Ring.inverse bru * bsu * Ring.inverse Hu)) := by
    rw [neg_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, _root_.smul_smul,
      mul_assoc (Hr * Ring.inverse bru) bsu]
  rw [hterm1, ← hdiv]
  simp only [mul_assoc]

/-- Explicit `endPairB` factorization of `wru.inv ⋊ (huL.inv ⋉ quadCurve (⟨G, H⟩ : Pair L) s)`. -/
theorem pair_xsru_eq {L : Type*} [Ring L] [Algebra ℝ L] (G H : L) {r s u : ℝ}
    (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u)
    (hHu : IsUnit ((1 - u) • H + 1)) (hHr : 0 < r → IsUnit ((1 - r) • H + 1))
    (hbru : IsUnit (((1 - r) * (1 - u)) • H + (r * u) • G + 1))
    (huL : LUnit (Pair L)) (hhuL : huL.val = quadCurve (⟨G, H⟩ : Pair L) u)
    (wru : RUnit (Pair L)) (hwru : wru.val = huL.inv ⋉ quadCurve (⟨G, H⟩ : Pair L) r) :
    wru.inv ⋊ (huL.inv ⋉ quadCurve (⟨G, H⟩ : Pair L) s) =
      ⟨((u - s) / (u - r)) • (Ring.inverse (endPairB G H r u) * endPairB G H s u),
       ((s - r) / (u - r)) • (Ring.inverse (endPairB G H u r) * endPairB G H s r)⟩ := by
  have hu0 : u ≠ 0 := (lt_of_le_of_lt hr (hrs.trans hsu)).ne'
  have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hsu).ne'
  let Hu : L := (1 - u) • H + 1; let Hr : L := (1 - r) • H + 1
  let bru : L := ((1 - r) * (1 - u)) • H + (r * u) • G + 1
  let bsu : L := ((1 - s) * (1 - u)) • H + (s * u) • G + 1
  let qru := pairQruUnit G H hu0 hur hHu hbru
  have hwru_eq : wru = pairRUnit qru ((r / u) • (Hr * Ring.inverse Hu)) :=
    pairWru_eq_pairRUnit G H hu0 hur hHu hbru huL hhuL wru hwru
  subst hwru_eq
  have hinv_qru : (↑qru⁻¹ : L) = (u / (u - r)) • (Hu * Ring.inverse bru) := rfl
  have hinv_snd : -(((r / u) • (Hr * Ring.inverse Hu)) * (↑qru⁻¹ : L)) =
      -((r / (u - r)) • (Hr * Ring.inverse bru)) := by
    simpa only [neg_smul] using pairQruUnit_snd_inv G H hu0 hur hHu hbru
  rw [pair_wru_eq G H hu0 hHu huL hhuL (r := s)]
  refine Pair.ext ?_ ?_
  · simp only [pair_rmul_eq_mul, pairRUnit_inv, hinv_qru, Pair.mul_fst, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, _root_.smul_smul]
    rw [(isUnit_endPairB_of_conj G H r hu0 hHu hbru).2, endPairB_eq_conj G H s hu0 hHu,
      mul_assoc (Hu * Ring.inverse bru) (Ring.inverse Hu) (Hu * bsu * _),
      ← mul_assoc (Ring.inverse Hu) (Hu * bsu) (Ring.inverse Hu), ring_inverse_mul_cancel_left hHu]
    simp only [mul_assoc]; congr 1; field_simp [hu0, hur]
  · rw [pair_rmul_eq_mul, pairRUnit_inv, Pair.mul_snd, hinv_snd]
    dsimp only
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp only [zero_div, zero_smul, neg_zero, MulZeroClass.zero_mul, zero_add, endPairB_zero,
        sub_zero]
      rw [linShift_comm_inv_left H s u hHu]
    · exact pair_xsru_snd_eq G H hr_pos hrs hsu hHu (hHr hr_pos) hbru

/-- Necessity direction of the endomorphism-pair two-way flow characterization: every two-way
flow `x` in `Pair L` arises from elements `G, H : L` with
`((1 - r) * (1 - s)) • H + (r * s) • G + 1` invertible for all `0 ≤ r < s`. -/
theorem exists_of_pair_isTwoWayFlow {L : Type*} [Ring L] [Algebra ℝ L]
    {x : ℝ → ℝ → ℝ → Pair L} (hx : IsTwoWayFlow x) :
    ∃ G H : L,
      (∀ r s : ℝ, 0 ≤ r → r < s → IsUnit (((1 - r) * (1 - s)) • H + (r * s) • G + 1)) ∧
      ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        x s r u =
          ⟨((u - s) / (u - r)) • (Ring.inverse (endPairB G H r u) * endPairB G H s u),
           ((s - r) / (u - r)) • (Ring.inverse (endPairB G H u r) * endPairB G H s r)⟩ := by
  obtain ⟨h, ⟨hL_h, hR_h, hrepr⟩, -⟩ := existsUnique_generator_of_isTwoWayFlow hx
  let G : L := h.fst; let H : L := h.snd; have hh : h = ⟨G, H⟩ := rfl
  have hH_unit : ∀ t : ℝ, 0 < t → IsUnit ((1 - t) • H + 1) := fun t ht ↦ by
    have hL : IsLUnit (quadCurve h t) := hL_h t ht
    rw [hh, pair_quadCurve_eq, isLUnit_pair_iff_isUnit_snd] at hL
    rw [show (1 - t) • H + 1 = t⁻¹ • (t • ((1 - t) • H + 1)) by
      simp only [_root_.smul_smul, inv_mul_cancel₀ ht.ne', one_smul]]
    exact isUnit_smul_of_ne_zero (inv_ne_zero ht.ne') hL
  have hb_unit : ∀ r s : ℝ, 0 ≤ r → r < s →
      IsUnit (((1 - r) * (1 - s)) • H + (r * s) • G + 1) := by
    intro r s hr hrs; have hs : 0 < s := lt_of_le_of_lt hr hrs; have hHs := hH_unit s hs
    let hsL := (hL_h s hs).unit
    have hhsL : hsL.val = quadCurve (⟨G, H⟩ : Pair L) s := IsLUnit.unit_val _
    have hw := hR_h r s hr hrs hsL hhsL
    rw [pair_wru_eq G H hs.ne' hHs hsL hhsL, isRUnit_pair_iff_isUnit_fst] at hw
    have hmul := isUnit_smul_of_ne_zero (div_ne_zero hs.ne' (sub_ne_zero.mpr hrs.ne')) (hw.mul hHs)
    rwa [show (s / (s - r)) • ((((s - r) / s) • ((((1 - r) * (1 - s)) • H + (r * s) • G + 1) *
        Ring.inverse ((1 - s) • H + 1))) * ((1 - s) • H + 1)) =
        ((1 - r) * (1 - s)) • H + (r * s) • G + 1 by
      rw [Algebra.smul_mul_assoc, _root_.smul_smul,
        show (s / (s - r)) * ((s - r) / s) = 1 by field_simp [hs.ne', (sub_pos.mpr hrs).ne'],
        one_smul, mul_assoc, ring_inverse_mul_self hHs, mul_one]] at hmul
  refine ⟨G, H, hb_unit, fun r s u hr hrs hsu ↦ ?_⟩
  have hu : 0 < u := lt_of_le_of_lt hr (hrs.trans hsu); let huL := (hL_h u hu).unit
  have hhuL : huL.val = quadCurve (⟨G, H⟩ : Pair L) u := IsLUnit.unit_val _
  let wru := (hR_h r u hr (hrs.trans hsu) huL hhuL).unit
  rw [hrepr r s u hr hrs hsu huL hhuL wru (IsRUnit.unit_val _)]
  exact pair_xsru_eq G H hr hrs hsu (hH_unit u hu) (hH_unit r) (hb_unit r u hr (hrs.trans hsu))
    huL hhuL wru (IsRUnit.unit_val _)

private lemma pair_exists_b_lunit_winv {L : Type*} [Ring L] [Algebra ℝ L] {G H : L}
    (hH_unit : ∀ t : ℝ, 0 < t → IsUnit ((1 - t) • H + 1))
    (hb : ∀ r s : ℝ, 0 ≤ r → r < s → IsUnit (((1 - r) * (1 - s)) • H + (r * s) • G + 1))
    {r u : ℝ} (hr : 0 < r) (hru : r < u)
    (huL : LUnit (Pair L)) (hhuL : huL.val = quadCurve (⟨G, H⟩ : Pair L) u)
    (wru : RUnit (Pair L)) (hwru : wru.val = huL.inv ⋉ quadCurve (⟨G, H⟩ : Pair L) r) :
    IsLUnit wru.inv := by
  have hu : 0 < u := hr.trans hru; have hur : u - r ≠ 0 := (sub_pos.mpr hru).ne'
  rw [pairWru_eq_pairRUnit G H hu.ne' hur (hH_unit u hu) (hb r u hr.le hru) huL hhuL wru hwru,
    pairRUnit_inv, isLUnit_pair_iff_isUnit_snd,
    pairQruUnit_snd_inv G H hu.ne' hur (hH_unit u hu) (hb r u hr.le hru)]
  exact isUnit_smul_of_ne_zero (neg_ne_zero.mpr (div_ne_zero hr.ne' hur))
    ((hH_unit r hr).mul (isUnit_ring_inverse (hb r u hr.le hru)))

private lemma pair_exists_b_suff_val {L : Type*} [Ring L] [Algebra ℝ L] {G H : L}
    (hH_unit : ∀ t : ℝ, 0 < t → IsUnit ((1 - t) • H + 1))
    (hb : ∀ r s : ℝ, 0 ≤ r → r < s → IsUnit (((1 - r) * (1 - s)) • H + (r * s) • G + 1))
    {r u : ℝ} (hr : 0 < r) (hru : r < u)
    (huL : LUnit (Pair L)) (hhuL : huL.val = quadCurve (⟨G, H⟩ : Pair L) u)
    (wru : RUnit (Pair L)) (hwru : wru.val = huL.inv ⋉ quadCurve (⟨G, H⟩ : Pair L) r)
    (zru : LUnit (Pair L)) (hzru : zru.val = wru.inv) :
    (u * (u - r))⁻¹ • zru.inv + (r * u)⁻¹ • (DoubleMonoid.lone : Pair L) -
        (r * (u - r))⁻¹ • (DoubleMonoid.rone : Pair L) =
      ⟨-(r⁻¹ • (H * Ring.inverse ((1 - r) • H + 1))),
        r⁻¹ • (((1 - r) • H + 1 - 1 - r • G) * Ring.inverse ((1 - r) • H + 1))⟩ := by
  have hu : 0 < u := hr.trans hru; have hHu := hH_unit u hu; have hHr := hH_unit r hr
  have hbru := hb r u hr.le hru; have hur : u - r ≠ 0 := (sub_pos.mpr hru).ne'
  let bru : L := ((1 - r) * (1 - u)) • H + (r * u) • G + 1
  let Hu : L := (1 - u) • H + 1; let Hr : L := (1 - r) • H + 1
  have hwru_eq := pairWru_eq_pairRUnit G H hu.ne' hur hHu hbru huL hhuL wru hwru
  have hinv_snd : -(((r / u) • (Hr * Ring.inverse Hu)) *
      (↑(pairQruUnit G H hu.ne' hur hHu hbru)⁻¹ : L)) =
      (-(r / (u - r))) • (Hr * Ring.inverse bru) := by
    simpa only [neg_smul] using pairQruUnit_snd_inv G H hu.ne' hur hHu hbru
  let sHr : Lˣ := ⟨(-(r / (u - r))) • (Hr * Ring.inverse bru),
    (-((u - r) / r)) • (bru * Ring.inverse Hr),
    by simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.smul_smul]
       rw [show (-((u - r) / r)) * (-(r / (u - r))) = 1 by field_simp [hr.ne', hur], one_smul,
         mul_assoc, ← mul_assoc (Ring.inverse bru), ring_inverse_mul_self hbru, one_mul,
         Ring.mul_inverse_cancel Hr hHr],
    by simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.smul_smul]
       rw [show (-(r / (u - r))) * (-((u - r) / r)) = 1 by field_simp [hr.ne', hur], one_smul,
         mul_assoc, ← mul_assoc (Ring.inverse Hr), ring_inverse_mul_self hHr, one_mul,
         Ring.mul_inverse_cancel bru hbru]⟩
  have hzru_eq : zru = pairLUnit sHr ((u / (u - r)) • (Hu * Ring.inverse bru)) := LUnit.ext <| by
    rw [hzru, hwru_eq, pairRUnit_inv, pairLUnit_val, hinv_snd]; rfl
  subst hzru_eq
  have hvinv_snd : (↑sHr⁻¹ : L) = (-((u - r) / r)) • (bru * Ring.inverse Hr) := rfl
  have hvinv_fst : -(((u / (u - r)) • (Hu * Ring.inverse bru)) * (↑sHr⁻¹ : L)) =
      (u / r) • (Hu * Ring.inverse Hr) := by
    rw [hvinv_snd, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.smul_smul, mul_assoc,
      ← mul_assoc (Ring.inverse bru), ring_inverse_mul_self hbru, one_mul, ← neg_smul]
    congr 2; field_simp [hr.ne', hur]
  refine Pair.ext ?_ ?_
  · simp only [Pair.sub_fst, Pair.add_fst, Pair.smul_fst, pairLUnit_inv, hvinv_fst, pair_lone_fst,
      pair_rone_eq_one, Pair.one_fst, smul_zero, add_zero, _root_.smul_smul]
    have h1 : ((u * (u - r))⁻¹ * (u / r)) • (Hu * Ring.inverse Hr) -
        ((r * (u - r))⁻¹ : ℝ) • (1 : L) = (r * (u - r))⁻¹ • ((Hu - Hr) * Ring.inverse Hr) := by
      rw [show (u * (u - r))⁻¹ * (u / r) = (r * (u - r))⁻¹ by field_simp [hu.ne', hur]]
      conv_lhs => rhs; rw [(Ring.mul_inverse_cancel Hr hHr).symm]
      rw [← smul_sub, ← _root_.sub_mul]
    have hHu_sub_Hr : Hu - Hr = (-(u - r)) • H := by
      calc Hu - Hr = (1 - u) • H - (1 - r) • H := by dsimp [Hu, Hr]; abel
        _ = (-(u - r)) • H := by rw [← sub_smul]; congr 1; ring
    rw [h1, hHu_sub_Hr, Algebra.smul_mul_assoc, _root_.smul_smul, ← neg_smul]
    congr 1; field_simp [hr.ne', hur]
  · simp only [Pair.sub_snd, Pair.add_snd, Pair.smul_snd, pairLUnit_inv, hvinv_snd, pair_lone_snd,
      pair_rone_eq_one, Pair.one_snd, smul_zero, sub_zero, _root_.smul_smul]
    have h1 : ((u * (u - r))⁻¹ * -((u - r) / r)) • (bru * Ring.inverse Hr) +
        ((r * u)⁻¹ : ℝ) • (1 : L) = (r * u)⁻¹ • ((Hr - bru) * Ring.inverse Hr) := by
      rw [show (u * (u - r))⁻¹ * -((u - r) / r) = -((r * u)⁻¹) by field_simp [hu.ne', hur, hr.ne'],
        neg_smul]
      conv_lhs => rhs; rw [(Ring.mul_inverse_cancel Hr hHr).symm]
      rw [← sub_eq_neg_add, ← smul_sub, ← _root_.sub_mul]
    have hHr_sub_bru : Hr - bru = u • (Hr - 1 - r • G) := by
      calc Hr - bru = ((1 - r) • H - ((1 - r) * (1 - u)) • H) - (r * u) • G := by
            dsimp [Hr, bru]; abel
        _ = (u * (1 - r)) • H - (u * r) • G := by
            rw [← sub_smul, show (1 - r) - (1 - r) * (1 - u) = u * (1 - r) by ring,
              show r * u = u * r by ring]
        _ = u • (Hr - 1 - r • G) := by
            simp only [smul_sub, _root_.smul_smul, Hr, add_sub_cancel_right]
    rw [h1, hHr_sub_bru, Algebra.smul_mul_assoc, _root_.smul_smul,
      show (r * u)⁻¹ * u = r⁻¹ by field_simp [hr.ne', hu.ne']]

/-- Sufficiency direction of the endomorphism-pair two-way flow characterization. -/
theorem isTwoWayFlow_pair_of_exists_b {L : Type*} [Ring L] [Algebra ℝ L] {G H : L}
    (hb : ∀ r s : ℝ, 0 ≤ r → r < s → IsUnit (((1 - r) * (1 - s)) • H + (r * s) • G + 1)) :
    IsTwoWayFlow (fun s r u ↦
      (⟨((u - s) / (u - r)) • (Ring.inverse (endPairB G H r u) * endPairB G H s u),
        ((s - r) / (u - r)) • (Ring.inverse (endPairB G H u r) * endPairB G H s r)⟩ : Pair L)) := by
  let h : Pair L := ⟨G, H⟩
  have hH_unit : ∀ t : ℝ, 0 < t → IsUnit ((1 - t) • H + 1) := fun t ht ↦ by
    simpa only [sub_zero, one_mul, zero_mul, zero_smul, add_zero] using hb 0 t le_rfl ht
  have hL : ∀ u : ℝ, 0 < u → IsLUnit (quadCurve h u) := fun u hu ↦ by
    rw [pair_quadCurve_eq, isLUnit_pair_iff_isUnit_snd]
    exact isUnit_smul_of_ne_zero hu.ne' (hH_unit u hu)
  have hR : ∀ r u : ℝ, 0 < r → r < u → ∀ hu : LUnit (Pair L), hu.val = quadCurve h u →
      IsRUnit (hu.inv ⋉ quadCurve h r) := fun r u hr hru huL hhuL ↦ by
    have hu : 0 < u := hr.trans hru
    rw [pair_wru_eq G H hu.ne' (hH_unit u hu) huL hhuL, isRUnit_pair_iff_isUnit_fst]
    exact isUnit_smul_of_ne_zero (div_ne_zero (sub_pos.mpr hru).ne' hu.ne')
      ((hb r u hr.le hru).mul (isUnit_ring_inverse (hH_unit u hu)))
  have hg : IsFlowGenerator h := isFlowGenerator_of_suff hL hR
    (fun _ _ hr hru huL hhuL wru hwru ↦
      pair_exists_b_lunit_winv hH_unit hb hr hru huL hhuL wru hwru)
    (fun r s u hr hrs hru hs hu hhs hhu wrs wru hwrs hwru zrs zru hzrs hzru ↦
      (pair_exists_b_suff_val hH_unit hb hr hrs hs hhs wrs hwrs zrs hzrs).trans
        (pair_exists_b_suff_val hH_unit hb hr hru hu hhu wru hwru zru hzru).symm)
  refine isTwoWayFlow_of_isFlowGenerator hg fun r s u hr hrs hsu huL hhuL wru hwru ↦ ?_
  exact (pair_xsru_eq G H hr hrs hsu (hH_unit u (lt_of_le_of_lt hr (hrs.trans hsu))) (hH_unit r)
    (hb r u hr (hrs.trans hsu)) huL hhuL wru hwru).symm

/-- Equivalence characterizing two-way flows in `Pair L` over `ℝ`: a family `x` in `Pair L` is a
two-way flow iff it has the conjugated-factor representation from elements `G, H : L` with
`((1 - r) * (1 - s)) • H + (r * s) • G + 1` invertible for all `0 ≤ r < s`. -/
theorem isTwoWayFlow_pair_iff_exists_b {L : Type*} [Ring L] [Algebra ℝ L]
    (x : ℝ → ℝ → ℝ → Pair L) :
    IsTwoWayFlow x ↔
      ∃ G H : L,
        (∀ r s : ℝ, 0 ≤ r → r < s → IsUnit (((1 - r) * (1 - s)) • H + (r * s) • G + 1)) ∧
        ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
          x s r u =
            ⟨((u - s) / (u - r)) • (Ring.inverse (endPairB G H r u) * endPairB G H s u),
             ((s - r) / (u - r)) • (Ring.inverse (endPairB G H u r) * endPairB G H s r)⟩ := by
  refine ⟨exists_of_pair_isTwoWayFlow, ?_⟩
  rintro ⟨G, H, hb, hx⟩; have hflow := isTwoWayFlow_pair_of_exists_b hb
  refine ⟨fun r s u hr hrs hsu ↦ ?_, fun r s t u hr hrs hst htu ↦ ?_,
      fun r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u ↦ ?_⟩
  · rw [hx r s u hr hrs hsu]; exact hflow.1 r s u hr hrs hsu
  · rw [hx r s u hr hrs (hst.trans htu), hx s t u (hr.trans hrs.le) hst htu,
      hx r t u hr (hrs.trans hst) htu, hx r s t hr hrs hst]
    exact hflow.2.1 r s t u hr hrs hst htu
  · rw [hx r s₁ u hr hrs₁ hs₁u, hx r s₂ u hr hrs₂ hs₂u]
    exact hflow.2.2 r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u

/-- Specialization of `isTwoWayFlow_pair_iff_exists_b` to the endomorphism algebra
`Module.End ℝ V` of any real vector space `V`. -/
theorem isTwoWayFlow_endPair_iff_exists_b {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : ℝ → ℝ → ℝ → Pair (Module.End ℝ V)) :
    IsTwoWayFlow x ↔
      ∃ G H : Module.End ℝ V,
        (∀ r s : ℝ, 0 ≤ r → r < s → IsUnit (((1 - r) * (1 - s)) • H + (r * s) • G + 1)) ∧
        ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
          x s r u =
            ⟨((u - s) / (u - r)) • (Ring.inverse (endPairB G H r u) * endPairB G H s u),
             ((s - r) / (u - r)) • (Ring.inverse (endPairB G H u r) * endPairB G H s r)⟩ :=
  isTwoWayFlow_pair_iff_exists_b x

/-- Boundary sharpness at `β = 0`: for `G = (1 : ℝ)` and `H = (-1 : ℝ)`,
`((1 - r) * (1 - s)) • H + (r * s) • G + 1 = r + s` is invertible for all `0 ≤ r < s`, yet
`(1 - 0) • H + 1 = 0` is not invertible at `β = 0`, justifying the piecewise `β = 0` branch
in `endPairB`. -/
theorem endPair_H_zero_not_isUnit_of_neg_one :
    let G : ℝ := 1
    let H : ℝ := -1
    (∀ r s : ℝ, 0 ≤ r → r < s → IsUnit (((1 - r) * (1 - s)) • H + (r * s) • G + 1)) ∧
      (1 - (0 : ℝ)) • H + 1 = 0 ∧ ¬ IsUnit ((1 - (0 : ℝ)) • H + 1) ∧
      ∀ α : ℝ, endPairB G H α 0 = (1 - α) • H + 1 := by
  refine ⟨fun r s hr hrs ↦ ?_, by norm_num, by norm_num, fun α ↦ endPairB_zero (1 : ℝ) (-1 : ℝ) α⟩
  rw [smul_eq_mul, smul_eq_mul, isUnit_iff_ne_zero]
  have hrs_sum : ((1 - r) * (1 - s)) * (-1 : ℝ) + (r * s) * 1 + 1 = r + s := by ring
  rw [hrs_sum]; linarith

end PairTwoWayFlow

end Papers.arxiv_2007_03082
