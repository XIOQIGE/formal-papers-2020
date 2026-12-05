module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aninda Chakraborty, "Abundance of Matrices
   In Gaussian Integers", arXiv:2010.10305 (v1), https://arxiv.org/abs/2010.10305v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2010_10305.Defs

import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2010_10305.StoneCechKernel

/-!
# Matrix Preimage Preservation of `IP*`, `Δ*`, `central*`, and `PS*` Sets in Gaussian Integers

This module formalizes matrix preimage largeness, dilation invariance, source counterexamples, and
sharp repairs under standard Lean axioms for Aninda Chakraborty's *"Abundance of Matrices In
Gaussian Integers"* (`arXiv:2010.10305v1`).

## Main declarations
1. **Preimage carriers**: `nonzeroPreimageSet`, `fullPreimageSet`, and denominator-clearing lemmas.
2. **Dilation invariance in `ℤ[i]`**: `isIPStar_image_mul`, `isSemigroupDeltaStar_image_mul`, and
   `isCentralStar_image_mul` for `d ≠ 0`.
3. **Counterexamples and sharp repairs**: `errata_theorem_1_7_no_positive_matrix_exists`,
   `errata_theorem_1_7_nonzeroPreimage_not_ipStar_deltaStar`, `nonzeroPreimageSet_isCentralStar`,
   `not_nonzeroPreimageSet_isCentralStar_zero`, `fullPreimageSet_isIPStar`,
   `fullPreimageSet_isSemigroupDeltaStar`, `PositiveGaussianInt`, `positiveQuadrant_matrix_iff`,
   `PositiveGaussianInt.norm_lt_add`, `positivePreimage_isIPStar`,
   `positivePreimage_isSemigroupDeltaStar`, `positivePreimage_isCentralStar`, and
   `positivePreimage_two_by_two_witness`.
4. **`PS*` preimages**: `nonzeroPreimageSet_isPSStar_of_exists_nonzero`,
   `nonzeroPreimageSet_isPSStar_of_maps_nonzero`, and `nonzeroPreimageSet_isPSStar_witness`.

## Source correspondence
- `main.tex` (`arXiv:2010.10305v1`):
  - Theorem 2.8 (, `main.tex:422-510`): `nonzeroPreimageSet`,
    `fullPreimageSet`, `isIPStar_image_mul`, `isSemigroupDeltaStar_image_mul`,
    `isCentralStar_image_mul`, `nonzeroPreimageSet_isCentralStar`, `fullPreimageSet_isIPStar`,
    `fullPreimageSet_isSemigroupDeltaStar`, `PositiveGaussianInt`, `positiveQuadrant_matrix_iff`,
    `positivePreimage_isIPStar`, `positivePreimage_isSemigroupDeltaStar`,
    `positivePreimage_isCentralStar`
  - Theorem 2.9 (`main.tex:514-529`): `nonzeroPreimageSet_isPSStar_of_exists_nonzero`,
    `nonzeroPreimageSet_isPSStar_of_maps_nonzero`, `nonzeroPreimageSet_isPSStar_witness`

## Formalization Notes
- In Theorem 2.8 (, `main.tex:422-430`), adapting Hindman, Leader, and
  Strauss (2002) Theorem 3.5 from $\mathbb{N}$ to $\mathbb{Z}[i]$ introduces two discrepancies:
  (1) for $u \ge 1$, no matrix over $\mathbb{Q}[i]$ maps $\mathbb{Z}[i]^v$ (or
  $(\mathbb{Z}[i] \setminus \{0\})^v$ when $v \ge 1$) into $\{z : \mathrm{Re}(z) > 0,
  \mathrm{Im}(z) > 0\}^u$ (`errata_theorem_1_7_no_positive_matrix_exists`); and (2) for $v \ge 1$,
  $0 \notin W$ prevents $W$ from being $\mathrm{IP}^*$ or $\Delta^*$ in $\mathbb{Z}[i]^v$
  (`errata_theorem_1_7_nonzeroPreimage_not_ipStar_deltaStar`). Repaired on $\mathbb{Z}[i]^v$ and
  `PositiveGaussianInt`.
-/

public section

namespace Papers.arxiv_2010_10305

open Filter Set Topology Matrix
open scoped PaperLib.UltrafilterSemigroup

/-! ### 1. Matrix Preimage Carriers and Denominator Clearing -/

/-- Preimage in `(ℤ[i] \ {0})^v` of `C^u` under multiplication by `A` over `ℚ[i]`. -/
def nonzeroPreimageSet {u v : ℕ} (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt))
    (C : Set GaussianInt) : Set (Fin v → GaussianInt) :=
  {z | (∀ j, z j ≠ 0) ∧
    ∀ i, ∃ y ∈ C, mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) y}
/-- Definitional formula for `nonzeroPreimageSet`. -/
theorem nonzeroPreimageSet_def {u v : ℕ} (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt))
    (C : Set GaussianInt) : nonzeroPreimageSet A C = {z | (∀ j, z j ≠ 0) ∧ ∀ i, ∃ y ∈ C,
      mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) y} := by rfl
/-- Membership characterization for `nonzeroPreimageSet`. -/
@[simp, grind =] theorem mem_nonzeroPreimageSet_iff {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} {C : Set GaussianInt}
    {z : Fin v → GaussianInt} : z ∈ nonzeroPreimageSet A C ↔ (∀ j, z j ≠ 0) ∧ ∀ i, ∃ y ∈ C,
      mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) y := by rfl

/-- Full preimage in `ℤ[i]^v` of `C^u` under multiplication by `A` over `ℚ[i]`. -/
def fullPreimageSet {u v : ℕ} (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt))
    (C : Set GaussianInt) : Set (Fin v → GaussianInt) :=
  {z | ∀ i, ∃ y ∈ C, mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) y}
/-- Definitional formula for `fullPreimageSet`. -/
theorem fullPreimageSet_def {u v : ℕ} (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt))
    (C : Set GaussianInt) : fullPreimageSet A C = {z | ∀ i, ∃ y ∈ C,
      mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) y} := by rfl
/-- Membership characterization for `fullPreimageSet`. -/
@[simp, grind =] theorem mem_fullPreimageSet_iff {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} {C : Set GaussianInt}
    {z : Fin v → GaussianInt} : z ∈ fullPreimageSet A C ↔ ∀ i, ∃ y ∈ C,
      mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) y := by rfl

private lemma natCast_fractionRing_ne_zero {d : ℕ} (hd : 0 < d) :
    (d : FractionRing GaussianInt) ≠ 0 := by
  rw [show (d : FractionRing GaussianInt) =
    algebraMap GaussianInt (FractionRing GaussianInt) (d : GaussianInt) by simp]
  exact (map_ne_zero_iff _ (IsFractionRing.injective GaussianInt (FractionRing GaussianInt))).mpr
    (Nat.cast_ne_zero.mpr hd.ne')

private lemma exists_mem_eq_mulVecGaussian_iff_smul {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    {B : Matrix (Fin u) (Fin v) GaussianInt} {d : ℕ} (hd : 0 < d)
    (hB : ∀ i j, (d : FractionRing GaussianInt) * A i j =
      algebraMap GaussianInt (FractionRing GaussianInt) (B i j))
    (C : Set GaussianInt) (z : Fin v → GaussianInt) (i : Fin u) :
    (∃ y ∈ C, mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) y) ↔
      (B.mulVec z) i ∈ ((d : GaussianInt) * ·) '' C := by
  have hmul : (d : FractionRing GaussianInt) * mulVecGaussian A z i =
      algebraMap GaussianInt (FractionRing GaussianInt) ((B.mulVec z) i) := by
    rw [mulVecGaussian_apply, Finset.mul_sum, Matrix.mulVec, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hB i j, map_mul]
  refine ⟨fun ⟨y, hyC, hy⟩ ↦ ⟨y, hyC, IsFractionRing.injective GaussianInt
      (FractionRing GaussianInt) (by rw [map_mul, map_natCast, ← hy, hmul])⟩,
    fun ⟨y, hyC, hy⟩ ↦ ⟨y, hyC, mul_left_cancel₀ (natCast_fractionRing_ne_zero hd)
      (by rw [hmul, ← hy, map_mul, map_natCast])⟩⟩

/-- Clearing denominators rewrites `nonzeroPreimageSet A C` via `((d : GaussianInt) * ·) '' C`. -/
theorem nonzeroPreimageSet_eq_of_smul_entries {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    {B : Matrix (Fin u) (Fin v) GaussianInt} {d : ℕ} (hd : 0 < d)
    (hB : ∀ i j, (d : FractionRing GaussianInt) * A i j =
      algebraMap GaussianInt (FractionRing GaussianInt) (B i j)) (C : Set GaussianInt) :
    nonzeroPreimageSet A C = {z | (∀ j, z j ≠ 0) ∧
      ∀ i, (B.mulVec z) i ∈ ((d : GaussianInt) * ·) '' C} := by
  ext z; simp only [mem_nonzeroPreimageSet_iff, Set.mem_ofPred_eq,
    exists_mem_eq_mulVecGaussian_iff_smul hd hB C z]

/-- Clearing denominators rewrites `fullPreimageSet A C` via `((d : GaussianInt) * ·) '' C`. -/
theorem fullPreimageSet_eq_of_smul_entries {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    {B : Matrix (Fin u) (Fin v) GaussianInt} {d : ℕ} (hd : 0 < d)
    (hB : ∀ i j, (d : FractionRing GaussianInt) * A i j =
      algebraMap GaussianInt (FractionRing GaussianInt) (B i j)) (C : Set GaussianInt) :
    fullPreimageSet A C = {z | ∀ i, (B.mulVec z) i ∈ ((d : GaussianInt) * ·) '' C} := by
  ext z; simp only [mem_fullPreimageSet_iff, Set.mem_ofPred_eq,
    exists_mem_eq_mulVecGaussian_iff_smul hd hB C z]

/-! ### 2. Dilation Invariance of `IP*`, `Δ*`, and `central*` in `GaussianInt` -/

local instance instT2SpaceMultiplicativePreimage {X : Type*} [TopologicalSpace X] [T2Space X] :
    T2Space (Multiplicative X) := (Homeomorph.ofAdd (X := X)).symm.isEmbedding.t2Space

private lemma mem_addMinimalIdeal_iff_ofAdd_local {S : Type*} [Add S] {x : S} :
    x ∈ AddSemigroup.minimalIdeal S ↔
      Multiplicative.ofAdd x ∈ Semigroup.minimalIdeal (Multiplicative S) := by
  rw [← AddSemigroup.preimage_minimalIdeal_multiplicative]; rfl

private lemma ultrafilter_map_add_fn {S T : Type*} [Add S] [Add T] (f : S → T)
    (hf : ∀ a b : S, f (a + b) = f a + f b) (p q : Ultrafilter S) :
    (p + q).map f = p.map f + q.map f := by
  refine Ultrafilter.ext fun A ↦ ?_
  change (∀ᶠ x in ↑(p + q), f x ∈ A) ↔ (∀ᶠ y in ↑(p.map f + q.map f), y ∈ A)
  simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map, hf]

private lemma ultrafilter_map_injective_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (Ultrafilter.map f) := fun p q hpq ↦ by
  ext A; simpa only [Ultrafilter.mem_map, Set.preimage_image_eq A hf] using
    Iff.of_eq (congrArg (f '' A ∈ ·) hpq)

/-- Left multiplication by a nonzero Gaussian integer preserves `IP*` sets in `GaussianInt`. -/
theorem isIPStar_image_mul {d : GaussianInt} (hd : d ≠ 0) {C : Set GaussianInt}
    (hC : C.IsIPStar) : ((d * ·) '' C).IsIPStar := by
  rw [isIPStar_iff_forall_idempotent]; intro p hp
  have hinj : Function.Injective (d * ·) := mul_right_injective₀ hd
  have hrange : Set.range (d * ·) ∈ p := Filter.mem_of_superset
    (dvd_mem_of_isIdempotentElem hd hp) (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)
  let q : Ultrafilter GaussianInt := p.comap hinj hrange
  have hqp : q.map (d * ·) = p := by
    ext A; rw [Ultrafilter.mem_map, Ultrafilter.mem_comap, Set.image_preimage_eq_inter_range]
    exact ⟨fun h ↦ Filter.mem_of_superset h Set.inter_subset_left,
      fun h ↦ Filter.inter_mem h hrange⟩
  have hq_idem : q + q = q := ultrafilter_map_injective_of_injective hinj <| by
    rw [ultrafilter_map_add_fn (d * ·) (mul_add d) q q, hqp, hp]
  rw [← hqp, Ultrafilter.mem_map, Set.preimage_image_eq C hinj]
  exact isIPStar_iff_forall_idempotent.mp hC q hq_idem

/-- Left multiplication by a nonzero Gaussian integer preserves `Δ*` sets in `GaussianInt`. -/
theorem isSemigroupDeltaStar_image_mul {d : GaussianInt} (hd : d ≠ 0) {C : Set GaussianInt}
    (hC : IsSemigroupDeltaStar C) : IsSemigroupDeltaStar ((d * ·) '' C) := by
  classical
  rw [isSemigroupDeltaStar_iff] at hC ⊢; intro B hB
  obtain ⟨z, hz⟩ := isSemigroupDeltaSet_iff_sub_mem.mp hB
  let Q := GaussianInt ⧸ Ideal.span {d}
  let _ : Finite Q := finite_quotient_span_singleton d hd
  let quotMap : ℕ → Q := fun n ↦ Ideal.Quotient.mk (Ideal.span {d}) (z n)
  obtain ⟨q₀, hq₀_inf⟩ := Finite.exists_infinite_fiber quotMap
  have hF_inf : (quotMap ⁻¹' {q₀}).Infinite := Set.infinite_coe_iff.mp hq₀_inf
  let g : ℕ → ℕ := Nat.nth (· ∈ quotMap ⁻¹' {q₀})
  have hg_mem : ∀ k : ℕ, quotMap (g k) = q₀ := Nat.nth_mem_of_infinite hF_inf
  choose w hw using fun k : ℕ ↦ Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp ((hg_mem k).trans (hg_mem 0).symm))
  have hDelta : IsSemigroupDeltaSet {x : GaussianInt | ∃ a b : ℕ, a < b ∧ x = w b - w a} :=
    isSemigroupDeltaSet_iff_sub_mem.mpr ⟨w, fun a b hab ↦ ⟨a, b, hab, rfl⟩⟩
  obtain ⟨x, hxC, a, b, hab, rfl⟩ := hC hDelta
  refine ⟨z (g b) - z (g a), ⟨w b - w a, hxC, ?_⟩, hz (g a) (g b) (Nat.nth_strictMono hF_inf hab)⟩
  dsimp only; rw [mul_sub, ← hw b, ← hw a]; ring

/-- Left multiplication by a nonzero Gaussian integer preserves `central*` sets in
`GaussianInt`. -/
theorem isCentralStar_image_mul {d : GaussianInt} (hd : d ≠ 0) {C : Set GaussianInt}
    (hC : IsCentralStar C) : IsCentralStar ((d * ·) '' C) := by
  rw [isCentralStar_iff_forall_minimalIdempotent]; intro q hq
  obtain ⟨p, ⟨hp, rfl⟩, -⟩ := exists_minimalIdempotent_map_mul hd hq
  exact Ultrafilter.mem_map.mpr (Filter.mem_of_superset
    (isCentralStar_iff_forall_minimalIdempotent.mp hC p hp) fun c hc ↦ ⟨c, hc, rfl⟩)

/-! ### 3. Genuine Source Counterexamples for the Group Statement on `ℤ[i]^v` -/

/-- No matrix `A` over `ℚ[i]` with `0 < u` gives every `A z` positive real and imaginary parts on
`ℤ[i]^v`, or even on `(ℤ[i] \ {0})^v` when `0 < v`. -/
theorem errata_theorem_1_7_no_positive_matrix_exists {u v : ℕ} (hu : 0 < u) :
    (¬ ∃ A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt),
      ∀ (z : Fin v → GaussianInt) (i : Fin u), ∃ y : GaussianInt, 0 < y.re ∧ 0 < y.im ∧
        mulVecGaussian A z i = algebraMap GaussianInt (FractionRing GaussianInt) y) ∧
    (0 < v → ¬ ∃ A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt),
      ∀ z : Fin v → GaussianInt, (∀ j : Fin v, z j ≠ 0) → ∀ i : Fin u,
        ∃ (y : GaussianInt) (n : ℕ), 0 < n ∧ 0 < y.re ∧ 0 < y.im ∧
          (n : FractionRing GaussianInt) * mulVecGaussian A z i =
            algebraMap GaussianInt (FractionRing GaussianInt) y) := by
  let i₀ : Fin u := ⟨0, hu⟩; refine ⟨fun ⟨A, hA⟩ ↦ ?_, fun _ ⟨A, hA⟩ ↦ ?_⟩
  · obtain ⟨y, hy_re, -, hy_eq⟩ := hA 0 i₀
    rw [mulVecGaussian_zero, Pi.zero_apply,
      ← map_zero (algebraMap GaussianInt (FractionRing GaussianInt))] at hy_eq
    rcases (IsFractionRing.injective GaussianInt (FractionRing GaussianInt) hy_eq).symm with rfl
    exact lt_irrefl 0 hy_re
  · let z₁ : Fin v → GaussianInt := fun _ ↦ 1
    obtain ⟨y₁, n₁, hn₁, hy₁_re, -, h₁⟩ := hA z₁ (fun _ ↦ one_ne_zero) i₀
    obtain ⟨y₂, n₂, hn₂, hy₂_re, -, h₂⟩ := hA (-z₁) (fun _ ↦ neg_ne_zero.mpr one_ne_zero) i₀
    have hsum_zero : algebraMap GaussianInt (FractionRing GaussianInt)
        ((n₂ : GaussianInt) * y₁ + (n₁ : GaussianInt) * y₂) = 0 := by
      rw [map_add, map_mul, map_mul, map_natCast, map_natCast, ← h₁, ← h₂, mulVecGaussian_neg,
        Pi.neg_apply]; ring
    rw [← map_zero (algebraMap GaussianInt (FractionRing GaussianInt))] at hsum_zero
    have hre := congrArg Zsqrtd.re
      (IsFractionRing.injective GaussianInt (FractionRing GaussianInt) hsum_zero)
    simp at hre
    have := Nat.cast_pos (α := ℤ).mpr hn₁; have := Nat.cast_pos (α := ℤ).mpr hn₂; nlinarith

/-- Whenever `0 < v`, `{0}` is both an `IP`-set and a `Δ`-set in `Fin v → GaussianInt`, so
`nonzeroPreimageSet A C` is never `IP*` and never `Δ*`. -/
theorem errata_theorem_1_7_nonzeroPreimage_not_ipStar_deltaStar {u v : ℕ} (hv : 0 < v)
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) (C : Set GaussianInt) :
    (Set.univ : Set GaussianInt).IsIPStar ∧ IsSemigroupDeltaStar (Set.univ : Set GaussianInt) ∧
    ¬ (nonzeroPreimageSet A C).IsIPStar ∧ ¬ IsSemigroupDeltaStar (nonzeroPreimageSet A C) := by
  have h0_not : (0 : Fin v → GaussianInt) ∉ nonzeroPreimageSet A C := fun h0 ↦
    (mem_nonzeroPreimageSet_iff.mp h0).1 ⟨0, hv⟩ rfl
  have h0_ip : ({(0 : Fin v → GaussianInt)} : Set (Fin v → GaussianInt)).IsIPSet :=
    isIPSet_iff_exists_idempotent.mpr
      ⟨pure 0, by rw [Ultrafilter.pure_add_pure, add_zero], Ultrafilter.mem_pure.mpr rfl⟩
  have h0_delta : IsSemigroupDeltaSet ({(0 : Fin v → GaussianInt)} : Set (Fin v → GaussianInt)) :=
    isSemigroupDeltaSet_iff.mpr ⟨fun _ ↦ 0, fun _ _ _ ↦ ⟨0, rfl, zero_add 0⟩⟩
  refine ⟨Set.isIPStar_univ, isSemigroupDeltaStar_iff.mpr fun B hB ↦ ?_,
      fun hip ↦ ?_, fun hdel ↦ ?_⟩
  · obtain ⟨x, hx⟩ := isSemigroupDeltaSet_iff.mp hB
    obtain ⟨b, hbB, -⟩ := hx 0 1 Nat.zero_lt_one; exact ⟨b, trivial, hbB⟩
  · obtain ⟨z, hzW, hz0⟩ := Set.isIPStar_iff.mp hip h0_ip
    exact h0_not (Set.mem_singleton_iff.mp hz0 ▸ hzW)
  · obtain ⟨z, hzW, hz0⟩ := isSemigroupDeltaStar_iff.mp hdel h0_delta
    exact h0_not (Set.mem_singleton_iff.mp hz0 ▸ hzW)

/-! ### 4. Sharp Repairs on `ℤ[i]^v` (`central*`, `IP*`, and `Δ*`) -/

private lemma exists_vec_mulVec_ne_zero_of_no_zero_row {u v : ℕ}
    {B : Matrix (Fin u) (Fin v) GaussianInt} (hB : ∀ i : Fin u, ∃ j : Fin v, B i j ≠ 0) :
    ∃ z : Fin v → GaussianInt, ∀ i : Fin u, (B.mulVec z) i ≠ 0 := by
  classical
  induction u with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | succ u ih =>
    obtain ⟨z₀, hz₀⟩ := ih (B := fun i j ↦ B i.castSucc j) (fun i ↦ hB i.castSucc)
    by_cases hlast : (B.mulVec z₀) (Fin.last u) ≠ 0
    · exact ⟨z₀, Fin.lastCases hlast fun i ↦ hz₀ i⟩
    · push Not at hlast; obtain ⟨j₀, hj₀⟩ := hB (Fin.last u)
      let e : Fin v → GaussianInt := fun j ↦ if j = j₀ then 1 else 0
      let M : ℕ := 1 + ∑ i : Fin u, (B i.castSucc j₀).norm.natAbs
      let z₁ : Fin v → GaussianInt := fun j ↦ (M : GaussianInt) * z₀ j + e j
      have hBz₁ : ∀ k : Fin (u + 1),
          (B.mulVec z₁) k = (M : GaussianInt) * (B.mulVec z₀) k + B k j₀ := fun k ↦ by
        have hlin : B.mulVec z₁ = (M : GaussianInt) • B.mulVec z₀ + B.mulVec e := by
          funext r; simp only [Matrix.mulVec, dotProduct, z₁, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [congrFun hlin k, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp [Matrix.mulVec, dotProduct, e]
      refine ⟨z₁, Fin.lastCases (by rw [hBz₁ (Fin.last u), hlast, mul_zero, zero_add]; exact hj₀)
        fun i hzero ↦ ?_⟩
      rw [hBz₁ i.castSucc] at hzero
      have hy_pos : 1 ≤ ((B.mulVec z₀) i.castSucc).norm := GaussianInt.norm_pos.mpr (hz₀ i)
      have hnorm_eq := congrArg Zsqrtd.norm (eq_neg_of_add_eq_zero_left hzero)
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_neg,
        show (M : GaussianInt).norm = (M : ℤ) * (M : ℤ) by simp [Zsqrtd.norm]] at hnorm_eq
      have hle_sum := Finset.single_le_sum (f := fun k : Fin u ↦ (B k.castSucc j₀).norm.natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have habs := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg (B i.castSucc j₀))
      have hM_gt : ((B i.castSucc j₀).norm.natAbs : ℤ) < (M : ℤ) := by
        exact_mod_cast Nat.lt_of_le_of_lt hle_sum (Nat.lt_add_of_pos_left Nat.one_pos)
      have hM_pos : 1 ≤ (M : ℤ) := by dsimp [M]; omega
      nlinarith

/-- Sharp `central*` preimage theorem on `(ℤ[i] \ {0})^v` for matrices over `ℚ[i]` with no zero
row. -/
theorem nonzeroPreimageSet_isCentralStar {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hA : ∀ i : Fin u, ∃ j : Fin v, A i j ≠ 0) {C : Set GaussianInt} (hC : IsCentralStar C) :
    IsCentralStar (nonzeroPreimageSet A C) := by
  obtain ⟨d, B, hd, hB_eq⟩ := exists_pos_nat_smul_entries_gaussianInt A
  have hB_no_zero : ∀ i : Fin u, ∃ j : Fin v, B i j ≠ 0 := fun i ↦ by
    obtain ⟨j, hij⟩ := hA i; refine ⟨j, fun hBij ↦ hij ?_⟩
    have hmul := hB_eq i j; rw [hBij, map_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (natCast_fractionRing_ne_zero hd)
  obtain ⟨z₀, hz₀⟩ := exists_vec_mulVec_ne_zero_of_no_zero_row hB_no_zero
  have hDC : IsCentralStar (((d : GaussianInt) * ·) '' C) :=
    isCentralStar_image_mul (Nat.cast_ne_zero.mpr hd.ne') hC
  rw [nonzeroPreimageSet_eq_of_smul_entries hd hB_eq, isCentralStar_iff_forall_minimalIdempotent]
  intro p hp
  have hpK : p ∈ AddSemigroup.minimalIdeal (Ultrafilter (Fin v → GaussianInt)) :=
    mem_addMinimalIdeal_iff_ofAdd_local.mpr
      (Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp
        (AddSemigroup.isMinimalIdempotentElem_multiplicative_iff.mpr hp)).1
  have hcoord : ∀ i : Fin u,
      {z : Fin v → GaussianInt | (B.mulVec z) i ∈ ((d : GaussianInt) * ·) '' C} ∈ p := fun i ↦ by
    have hmem := isCentralStar_iff_forall_minimalIdempotent.mp hDC _
      (isMinimalIdempotentElem_tildePhi_apply ⟨z₀, hz₀⟩ hp i)
    rw [tildePhi_apply] at hmem; exact Ultrafilter.mem_map.mp hmem
  exact Filter.mem_of_superset (Filter.inter_mem (nonzero_vec_mem_of_mem_minimalIdeal hpK)
    ((Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦ hcoord i))
    fun _ ⟨hz_ne, hz_mem⟩ ↦ ⟨hz_ne, fun i ↦ Set.mem_iInter₂.mp hz_mem i (Finset.mem_univ i)⟩

/-- Sharpness of the no-zero-row hypothesis in `nonzeroPreimageSet_isCentralStar`. -/
theorem not_nonzeroPreimageSet_isCentralStar_zero :
    IsCentralStar {z : GaussianInt | z ≠ 0} ∧ ¬ IsCentralStar
      (nonzeroPreimageSet (0 : Matrix (Fin 1) (Fin 1) (FractionRing GaussianInt))
        {z : GaussianInt | z ≠ 0}) := by
  refine ⟨compl_singleton_zero_isCentralStar, fun h ↦ ?_⟩
  obtain ⟨z, hz, -⟩ :=
    isCentralStar_iff.mp h (Set.isAddCentralSet_univ (S := Fin 1 → GaussianInt))
  obtain ⟨y, hy_ne, hy_eq⟩ := (mem_nonzeroPreimageSet_iff.mp hz).2 0
  have h0 : mulVecGaussian (0 : Matrix (Fin 1) (Fin 1) (FractionRing GaussianInt)) z 0 = 0 := by
    simp [mulVecGaussian_apply]
  rw [h0, eq_comm, ← map_zero (algebraMap GaussianInt (FractionRing GaussianInt))] at hy_eq
  exact hy_ne (IsFractionRing.injective GaussianInt (FractionRing GaussianInt) hy_eq)

/-- Sharp `IP*` preimage theorem on `ℤ[i]^v` for every matrix `A` over `ℚ[i]`. -/
theorem fullPreimageSet_isIPStar {u v : ℕ} (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt))
    {C : Set GaussianInt} (hC : C.IsIPStar) : (fullPreimageSet A C).IsIPStar := by
  obtain ⟨d, B, hd, hB_eq⟩ := exists_pos_nat_smul_entries_gaussianInt A
  have hDC : (((d : GaussianInt) * ·) '' C).IsIPStar :=
    isIPStar_image_mul (Nat.cast_ne_zero.mpr hd.ne') hC
  rw [fullPreimageSet_eq_of_smul_entries hd hB_eq, isIPStar_iff_forall_idempotent]; intro p hp
  have hcoord : ∀ i : Fin u,
      {z : Fin v → GaussianInt | (B.mulVec z) i ∈ ((d : GaussianInt) * ·) '' C} ∈ p := fun i ↦ by
    have h_idem : tildePhi B p i + tildePhi B p i = tildePhi B p i := by
      change (tildePhi B p + tildePhi B p) i = tildePhi B p i; rw [← tildePhi_add, hp]
    have hmem := isIPStar_iff_forall_idempotent.mp hDC _ h_idem
    rw [tildePhi_apply] at hmem; exact Ultrafilter.mem_map.mp hmem
  exact Filter.mem_of_superset ((Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦ hcoord i)
    fun _ hz i ↦ Set.mem_iInter₂.mp hz i (Finset.mem_univ i)

private lemma exists_infinite_subset_deltaStar_step {S : Type*} [AddSemigroup S]
    {C : Set S} (hC : IsSemigroupDeltaStar C) (y : ℕ → S)
    (hstep : ∀ n m : ℕ, n < m → ∃ d : S, y n + d = y m) {X : Set ℕ} (hX : X.Infinite) :
    ∃ Y : Set ℕ, Y ⊆ X ∧ Y.Infinite ∧ ∀ n ∈ Y, ∀ m ∈ Y, n < m → ∃ c ∈ C, y n + c = y m := by
  classical
  let cov : Bool → Set (Finset ℕ)
    | true => {e | ∀ n ∈ e, ∀ m ∈ e, n < m → ∃ c ∈ C, y n + c = y m}
    | false => {e | ∀ n ∈ e, ∀ m ∈ e, n < m → ¬ ∃ c ∈ C, y n + c = y m}
  have hcov : Finset.kSubsets X 2 ⊆ ⋃ b : Bool, cov b := fun e he ↦ by
    obtain ⟨x, w, hxw, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_kSubsets.mp he).2
    obtain ⟨a, b, hab, heq⟩ : ∃ a b : ℕ, a < b ∧ ({x, w} : Finset ℕ) = {a, b} :=
      (lt_or_gt_of_ne hxw).elim (fun h ↦ ⟨x, w, h, rfl⟩) (fun h ↦ ⟨w, x, h, Finset.pair_comm x w⟩)
    have hpair_eq : ∀ n ∈ ({a, b} : Finset ℕ), ∀ m ∈ ({a, b} : Finset ℕ), n < m → n = a ∧ m = b :=
      fun n hn m hm _ ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hn hm; omega
    rw [heq, Set.mem_iUnion]; by_cases hmem : ∃ c ∈ C, y a + c = y b
    · exact ⟨true, fun n hn m hm hnm ↦ let ⟨h1, h2⟩ := hpair_eq n hn m hm hnm; h1 ▸ h2 ▸ hmem⟩
    · exact ⟨false, fun n hn m hm hnm ↦ let ⟨h1, h2⟩ := hpair_eq n hn m hm hnm; h1 ▸ h2 ▸ hmem⟩
  obtain ⟨Y, hYX, hYinf, b_col, hYsub⟩ := Finset.exists_infinite_kSubsets_subset hX cov hcov
  have hpair_mem : ∀ {n m : ℕ}, n ∈ Y → m ∈ Y → n < m →
      ({n, m} : Finset ℕ) ∈ Finset.kSubsets Y 2 := fun hn hm hnm ↦ Finset.mem_kSubsets.mpr
    ⟨fun t ht ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption, Finset.card_pair hnm.ne⟩
  cases b_col with
  | true => exact ⟨Y, hYX, hYinf, fun n hn m hm hnm ↦
      hYsub (hpair_mem hn hm hnm) n (by simp) m (by simp) hnm⟩
  | false =>
    exfalso; let g : ℕ → ℕ := Nat.nth (· ∈ Y)
    have hg_mono : StrictMono g := Nat.nth_strictMono hYinf
    have hg_mem : ∀ k : ℕ, g k ∈ Y := Nat.nth_mem_of_infinite hYinf
    have hDelta : IsSemigroupDeltaSet {d : S | ∃ k l : ℕ, k < l ∧ y (g k) + d = y (g l)} :=
      isSemigroupDeltaSet_iff.mpr ⟨fun k ↦ y (g k), fun k l hkl ↦
        let ⟨d, hd⟩ := hstep (g k) (g l) (hg_mono hkl); ⟨d, ⟨k, l, hkl, hd⟩, hd⟩⟩
    obtain ⟨c, hcC, k, l, hkl, hcd⟩ := isSemigroupDeltaStar_iff.mp hC hDelta
    exact hYsub (hpair_mem (hg_mem k) (hg_mem l) (hg_mono hkl))
      (g k) (by simp) (g l) (by simp) (hg_mono hkl) ⟨c, hcC, hcd⟩

private lemma exists_pair_deltaStar_pi {S : Type*} [AddSemigroup S] {u : ℕ} {C : Set S}
    (hC : IsSemigroupDeltaStar C) (y : ℕ → Fin u → S)
    (hstep : ∀ (i : Fin u) (n m : ℕ), n < m → ∃ d : S, y n i + d = y m i) :
    ∃ n m : ℕ, n < m ∧ ∀ i : Fin u, ∃ c ∈ C, y n i + c = y m i := by
  classical
  have hind : ∀ r : ℕ, r ≤ u → ∃ Y : Set ℕ, Y.Infinite ∧
      ∀ (i : Fin u), i.1 < r → ∀ n ∈ Y, ∀ m ∈ Y, n < m → ∃ c ∈ C, y n i + c = y m i := by
    intro r; induction r with
    | zero =>
      exact fun _ ↦ ⟨Set.univ, Set.infinite_univ, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr; obtain ⟨X, hXinf, hX⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨Y, hYX, hYinf, hYr⟩ :=
        exists_infinite_subset_deltaStar_step hC (fun n ↦ y n ⟨r, hr⟩) (hstep ⟨r, hr⟩) hXinf
      refine ⟨Y, hYinf, fun i hi n hn m hm hnm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hX i hlt n (hYX hn) m (hYX hm) hnm
      · exact (show i = ⟨r, hr⟩ from Fin.ext heq) ▸ hYr n hn m hm hnm
  obtain ⟨Y, hYinf, hY⟩ := hind u le_rfl; let g : ℕ → ℕ := Nat.nth (· ∈ Y)
  have hg_lt : g 0 < g 1 := Nat.nth_strictMono hYinf Nat.zero_lt_one
  exact ⟨g 0, g 1, hg_lt, fun i ↦ hY i i.2 (g 0) (Nat.nth_mem_of_infinite hYinf 0)
    (g 1) (Nat.nth_mem_of_infinite hYinf 1) hg_lt⟩

/-- Sharp `Δ*` preimage theorem on `ℤ[i]^v` for every matrix `A` over `ℚ[i]`. -/
theorem fullPreimageSet_isSemigroupDeltaStar {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt))
    {C : Set GaussianInt} (hC : IsSemigroupDeltaStar C) :
    IsSemigroupDeltaStar (fullPreimageSet A C) := by
  obtain ⟨d, B, hd, hB_eq⟩ := exists_pos_nat_smul_entries_gaussianInt A
  have hDC : IsSemigroupDeltaStar (((d : GaussianInt) * ·) '' C) :=
    isSemigroupDeltaStar_image_mul (Nat.cast_ne_zero.mpr hd.ne') hC
  rw [fullPreimageSet_eq_of_smul_entries hd hB_eq, isSemigroupDeltaStar_iff]; intro S hS
  obtain ⟨z, hz⟩ := isSemigroupDeltaSet_iff_sub_mem.mp hS
  obtain ⟨n, m, hnm, hmem⟩ := exists_pair_deltaStar_pi hDC (fun k i ↦ (B.mulVec (z k)) i)
    (fun i a b _ ↦ ⟨(B.mulVec (z b)) i - (B.mulVec (z a)) i, add_sub_cancel _ _⟩)
  refine ⟨z m - z n, fun i ↦ ?_, hz n m hnm⟩; obtain ⟨c, hcD, hceq⟩ := hmem i
  rwa [Matrix.mulVec_sub, Pi.sub_apply, show (B.mulVec (z m)) i - (B.mulVec (z n)) i = c by
    rw [← hceq, add_sub_cancel_left]]

/-! ### 5. Positive Gaussian Quadrant Semigroup (`PositiveGaussianInt`) Repair -/

/-- Additive commutative semigroup of Gaussian integers with strictly positive real and imaginary
parts. -/
@[expose] def PositiveGaussianInt : Type := {z : GaussianInt // 0 < z.re ∧ 0 < z.im}
/-- Coercion from `PositiveGaussianInt` to `GaussianInt`. -/
instance instCoeOutPositiveGaussianInt : CoeOut PositiveGaussianInt GaussianInt := ⟨Subtype.val⟩
/-- Coordinatewise addition on `PositiveGaussianInt`. -/
instance instAddCommSemigroupPositiveGaussianInt : AddCommSemigroup PositiveGaussianInt where
  add a b := ⟨a.1 + b.1, by simp [add_pos a.2.1 b.2.1, add_pos a.2.2 b.2.2]⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
/-- `PositiveGaussianInt` is nonempty, witnessed by `1 + i`. -/
instance instNonemptyPositiveGaussianInt : Nonempty PositiveGaussianInt :=
  ⟨⟨⟨1, 1⟩, zero_lt_one, zero_lt_one⟩⟩
/-- Addition on `PositiveGaussianInt` is cancellative. -/
instance instIsCancelAddPositiveGaussianInt : IsCancelAdd PositiveGaussianInt where
  add_left_cancel _ _ _ h := Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  add_right_cancel _ _ _ h := Subtype.ext (add_right_cancel (congrArg Subtype.val h))
/-- Underlying `GaussianInt` value of a sum in `PositiveGaussianInt`. -/
@[simp] theorem PositiveGaussianInt.val_add (a b : PositiveGaussianInt) :
    (a + b).1 = a.1 + b.1 := by rfl
/-- Strictly positive real part of any `a : PositiveGaussianInt`. -/
@[simp] theorem PositiveGaussianInt.re_pos (a : PositiveGaussianInt) : 0 < a.1.re := a.2.1
/-- Strictly positive imaginary part of any `a : PositiveGaussianInt`. -/
@[simp] theorem PositiveGaussianInt.im_pos (a : PositiveGaussianInt) : 0 < a.1.im := a.2.2
/-- Strict Gaussian norm growth in `PositiveGaussianInt`. -/
theorem PositiveGaussianInt.norm_lt_add (a b : PositiveGaussianInt) :
    a.1.norm < (a + b).1.norm := by
  have := a.2.1; have := a.2.2; have := b.2.1; have := b.2.2
  simp only [PositiveGaussianInt.val_add, Zsqrtd.norm, Zsqrtd.re_add, Zsqrtd.im_add]; nlinarith

private lemma finset_sum_re_im {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ x ∈ s, f x).re = (∑ x ∈ s, (f x).re) ∧ (∑ x ∈ s, f x).im = ∑ x ∈ s, (f x).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih.1, ih.2]

private lemma nonneg_of_forall_add_mul_pos {a b : ℤ}
    (h : ∀ k : ℕ, 0 < a + b * (k : ℤ)) : 0 ≤ b := by
  by_contra hlt; push Not at hlt; have hk := h (a.natAbs + 1)
  have := le_abs_self a; have := abs_nonneg a; push_cast at hk; nlinarith

/-- Characterization of integer matrices mapping `PositiveGaussianInt^v` into
`PositiveGaussianInt^u`: nonnegative rational-integer entries with no zero row. -/
theorem positiveQuadrant_matrix_iff {u v : ℕ} {A : Matrix (Fin u) (Fin v) GaussianInt} :
    (∀ (z : Fin v → PositiveGaussianInt) (i : Fin u),
      0 < (A.mulVec (fun j ↦ (z j).1) i).re ∧ 0 < (A.mulVec (fun j ↦ (z j).1) i).im) ↔
    (∀ (i : Fin u) (j : Fin v), 0 ≤ (A i j).re ∧ (A i j).im = 0) ∧
      ∀ i : Fin u, ∃ j : Fin v, 0 < (A i j).re := by
  classical
  let oneI : PositiveGaussianInt := ⟨⟨1, 1⟩, zero_lt_one, zero_lt_one⟩
  constructor
  · intro hpos
    have hentry : ∀ (i : Fin u) (j₀ : Fin v), 0 ≤ (A i j₀).re ∧ (A i j₀).im = 0 := fun i j₀ ↦ by
      let w₀ : GaussianInt := A.mulVec (fun _ ↦ oneI.1) i
      have hshift : ∀ dx dy : ℕ, 0 < (w₀ + A i j₀ * ⟨(dx : ℤ), (dy : ℤ)⟩).re ∧
          0 < (w₀ + A i j₀ * ⟨(dx : ℤ), (dy : ℤ)⟩).im := fun dx dy ↦ by
        let z : Fin v → PositiveGaussianInt := fun j ↦
          if j = j₀ then ⟨⟨1 + dx, 1 + dy⟩, by dsimp; omega, by dsimp; omega⟩ else oneI
        have hlin : A.mulVec (fun j ↦ (z j).1) i = w₀ + A i j₀ * ⟨(dx : ℤ), (dy : ℤ)⟩ := by
          have hz_eq : (fun j ↦ (z j).1) =
              (fun _ ↦ oneI.1) + fun j ↦ if j = j₀ then (⟨dx, dy⟩ : GaussianInt) else 0 := by
            funext j; by_cases hj : j = j₀ <;> simp [z, oneI, hj]
          rw [hz_eq, Matrix.mulVec_add, Pi.add_apply]; congr 1; simp [Matrix.mulVec, dotProduct]
        simpa [hlin] using hpos z i
      have him_neg : 0 ≤ -(A i j₀).im := nonneg_of_forall_add_mul_pos fun k ↦ by
        simpa [Zsqrtd.re_add, Zsqrtd.re_mul] using (hshift 0 k).1
      have him_ge : 0 ≤ (A i j₀).im := nonneg_of_forall_add_mul_pos fun k ↦ by
        simpa [Zsqrtd.im_add, Zsqrtd.im_mul] using (hshift k 0).2
      exact ⟨nonneg_of_forall_add_mul_pos fun k ↦ by
        simpa [Zsqrtd.re_add, Zsqrtd.re_mul] using (hshift k 0).1, by omega⟩
    refine ⟨hentry, fun i ↦ ?_⟩; have hi := (hpos (fun _ ↦ oneI) i).1
    by_contra hall; push Not at hall
    have hzero : (A.mulVec (fun _ ↦ oneI.1) i).re = 0 := by
      simp only [Matrix.mulVec, dotProduct, (finset_sum_re_im _ _).1, Zsqrtd.re_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [le_antisymm (hall j) (hentry i j).1, (hentry i j).2]; ring
    linarith
  · rintro ⟨hentry, hrow⟩ z i; obtain ⟨j₀, hj₀_pos⟩ := hrow i
    have hre : (A.mulVec (fun j ↦ (z j).1) i).re = ∑ j : Fin v, (A i j).re * (z j).1.re := by
      simp only [Matrix.mulVec, dotProduct, (finset_sum_re_im _ _).1, Zsqrtd.re_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(hentry i j).2]; ring
    have him : (A.mulVec (fun j ↦ (z j).1) i).im = ∑ j : Fin v, (A i j).re * (z j).1.im := by
      simp only [Matrix.mulVec, dotProduct, (finset_sum_re_im _ _).2, Zsqrtd.im_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(hentry i j).2]; ring
    rw [hre, him]; exact ⟨lt_of_lt_of_le (mul_pos hj₀_pos (z j₀).2.1)
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hentry i j).1 (z j).2.1.le)
          (Finset.mem_univ j₀)),
      lt_of_lt_of_le (mul_pos hj₀_pos (z j₀).2.2)
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hentry i j).1 (z j).2.2.le)
          (Finset.mem_univ j₀))⟩

/-- Additive homomorphism `(Fin v → PositiveGaussianInt) →ₙ+ (Fin u → PositiveGaussianInt)`
induced by a positive-quadrant matrix `A`. -/
def mulVecPosAddHom {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt)
    (hpos : ∀ (z : Fin v → PositiveGaussianInt) (i : Fin u),
      0 < (A.mulVec (fun j ↦ (z j).1) i).re ∧ 0 < (A.mulVec (fun j ↦ (z j).1) i).im) :
    (Fin v → PositiveGaussianInt) →ₙ+ (Fin u → PositiveGaussianInt) where
  toFun z i := ⟨A.mulVec (fun j ↦ (z j).1) i, hpos z i⟩
  map_add' z w := funext fun i ↦ Subtype.ext <| by
    change A.mulVec ((fun j ↦ (z j).1) + fun j ↦ (w j).1) i = _
    rw [Matrix.mulVec_add, Pi.add_apply]; rfl
/-- Definitional formula for `mulVecPosAddHom`. -/
theorem mulVecPosAddHom_def {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt)
    (hpos : ∀ (z : Fin v → PositiveGaussianInt) (i : Fin u),
      0 < (A.mulVec (fun j ↦ (z j).1) i).re ∧ 0 < (A.mulVec (fun j ↦ (z j).1) i).im) :
    (mulVecPosAddHom A hpos : (Fin v → PositiveGaussianInt) → Fin u → PositiveGaussianInt) =
      fun z i ↦ ⟨A.mulVec (fun j ↦ (z j).1) i, hpos z i⟩ := by rfl
/-- Coordinate evaluation of `mulVecPosAddHom`. -/
@[simp, grind =] theorem mulVecPosAddHom_apply_val {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) GaussianInt)
    (hpos : ∀ (z : Fin v → PositiveGaussianInt) (i : Fin u),
      0 < (A.mulVec (fun j ↦ (z j).1) i).re ∧ 0 < (A.mulVec (fun j ↦ (z j).1) i).im)
    (z : Fin v → PositiveGaussianInt) (i : Fin u) :
    (mulVecPosAddHom A hpos z i).1 = A.mulVec (fun j ↦ (z j).1) i := by rfl

/-- On `PositiveGaussianInt^v`, preimages under any positive-quadrant matrix preserve `IP*`. -/
theorem positivePreimage_isIPStar {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt)
    (hpos : ∀ (z : Fin v → PositiveGaussianInt) (i : Fin u),
      0 < (A.mulVec (fun j ↦ (z j).1) i).re ∧ 0 < (A.mulVec (fun j ↦ (z j).1) i).im)
    {C : Set PositiveGaussianInt} (hC : C.IsIPStar) :
    ({z : Fin v → PositiveGaussianInt |
      ∀ i : Fin u, mulVecPosAddHom A hpos z i ∈ C}).IsIPStar := by
  rw [isIPStar_iff_forall_idempotent]; intro p hp
  have hcoord : ∀ i : Fin u,
      {z : Fin v → PositiveGaussianInt | mulVecPosAddHom A hpos z i ∈ C} ∈ p := fun i ↦ by
    let π_i : (Fin v → PositiveGaussianInt) → PositiveGaussianInt :=
      fun z ↦ mulVecPosAddHom A hpos z i
    have hidem : p.map π_i + p.map π_i = p.map π_i := by
      rw [← ultrafilter_map_add_fn π_i
        (fun a b ↦ congrFun (map_add (mulVecPosAddHom A hpos) a b) i) p p, hp]
    exact Ultrafilter.mem_map.mp (isIPStar_iff_forall_idempotent.mp hC (p.map π_i) hidem)
  exact Filter.mem_of_superset ((Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦ hcoord i)
    fun _ hz i ↦ Set.mem_iInter₂.mp hz i (Finset.mem_univ i)

/-- On `PositiveGaussianInt^v`, preimages under any positive-quadrant matrix preserve `Δ*`, with
strict coordinatewise Gaussian norm growth for `n < m`. -/
theorem positivePreimage_isSemigroupDeltaStar {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt)
    (hpos : ∀ (z : Fin v → PositiveGaussianInt) (i : Fin u),
      0 < (A.mulVec (fun j ↦ (z j).1) i).re ∧ 0 < (A.mulVec (fun j ↦ (z j).1) i).im)
    {C : Set PositiveGaussianInt} (hC : IsSemigroupDeltaStar C) :
    IsSemigroupDeltaStar
      {z : Fin v → PositiveGaussianInt | ∀ i : Fin u, mulVecPosAddHom A hpos z i ∈ C} := by
  classical
  let φ := mulVecPosAddHom A hpos; rw [isSemigroupDeltaStar_iff]; intro B hB
  obtain ⟨z, hz⟩ := isSemigroupDeltaSet_iff.mp hB
  let y : ℕ → Fin u → PositiveGaussianInt := fun n ↦ φ (z n)
  obtain ⟨n, m, hnm, hmem⟩ := exists_pair_deltaStar_pi hC y fun i a b hab ↦ by
    obtain ⟨b', -, hzb⟩ := hz a b hab; exact ⟨φ b' i, by simp [y, ← hzb, map_add]⟩
  obtain ⟨b, hbB, hzb⟩ := hz n m hnm; refine ⟨b, fun i ↦ ?_, hbB⟩
  obtain ⟨c, hcC, hcy⟩ := hmem i
  exact add_left_cancel ((by simp [y, ← hzb, map_add] : y n i + φ b i = y m i).trans hcy.symm) ▸ hcC

private def scalePosNat {c : ℕ} (hc : 0 < c) : PositiveGaussianInt →ₙ+ PositiveGaussianInt where
  toFun a := ⟨(c : GaussianInt) * a.1, by
    have hcZ : (0 : ℤ) < c := Nat.cast_pos.mpr hc; simp [mul_pos hcZ a.2.1, mul_pos hcZ a.2.2]⟩
  map_add' a b := Subtype.ext (mul_add (c : GaussianInt) a.1 b.1)
private lemma scalePosNat_injective {c : ℕ} (hc : 0 < c) : Function.Injective (scalePosNat hc) :=
  fun _ _ h ↦ Subtype.ext (mul_right_injective₀ (Nat.cast_ne_zero.mpr hc.ne')
    (congrArg Subtype.val h))
private def ultrafilterMapMulHom {S T : Type*} [Add S] [Add T] (f : S → T)
    (hf : ∀ a b : S, f (a + b) = f a + f b) :
    Multiplicative (Ultrafilter S) →ₙ* Multiplicative (Ultrafilter T) :=
  ⟨fun r ↦ Multiplicative.ofAdd (r.toAdd.map f),
    fun r₁ r₂ ↦ congrArg Multiplicative.ofAdd (ultrafilter_map_add_fn f hf r₁.toAdd r₂.toAdd)⟩
private lemma continuous_ultrafilterMapMulHom {S T : Type*} [Add S] [Add T] (f : S → T)
    (hf : ∀ a b : S, f (a + b) = f a + f b) : Continuous (ultrafilterMapMulHom f hf) := by
  have hmap : Continuous (Ultrafilter.map f) :=
    ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦ by
      simpa [Set.preimage] using ultrafilter_isOpen_basic (f ⁻¹' s)
  exact Homeomorph.ofAdd.continuous.comp (hmap.comp Homeomorph.ofAdd.symm.continuous)
private lemma map_scalePosNat_mem_minimalIdeal {c : ℕ} (hc : 0 < c)
    {p : Ultrafilter PositiveGaussianInt}
    (hp : p ∈ AddSemigroup.minimalIdeal (Ultrafilter PositiveGaussianInt)) :
    p.map (scalePosNat hc) ∈ AddSemigroup.minimalIdeal (Ultrafilter PositiveGaussianInt) := by
  let ψ := ultrafilterMapMulHom (scalePosNat hc) (map_add (scalePosNat hc))
  have hinj : Function.Injective ψ := fun _ _ h ↦ Multiplicative.toAdd.injective
    (ultrafilter_map_injective_of_injective (scalePosNat_injective hc)
      (Multiplicative.ofAdd.injective h))
  have hT_cl : IsClosed (ψ.srange : Set (Multiplicative (Ultrafilter PositiveGaussianInt))) :=
    (isCompact_range (continuous_ultrafilterMapMulHom _ _)).isClosed
  obtain ⟨e, he⟩ := AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative
    (S := Ultrafilter PositiveGaussianInt)
  let valFn : PositiveGaussianInt → GaussianInt := Subtype.val
  have hdvd_val : {z : GaussianInt | (c : GaussianInt) ∣ z} ∈ e.map valFn :=
    dvd_mem_of_isIdempotentElem (Nat.cast_ne_zero.mpr hc.ne')
      (by rw [← ultrafilter_map_add_fn valFn (fun _ _ ↦ rfl) e e, he.add_self])
  have hrange_e : Set.range (scalePosNat hc) ∈ e := by
    refine Filter.mem_of_superset (Ultrafilter.mem_map.mp hdvd_val) fun a ⟨w, hw⟩ ↦ ?_
    have hcZ : (0 : ℤ) < c := Nat.cast_pos.mpr hc
    have hre : a.1.re = (c : ℤ) * w.re := by simpa using congrArg Zsqrtd.re hw
    have him : a.1.im = (c : ℤ) * w.im := by simpa using congrArg Zsqrtd.im hw
    exact ⟨⟨w, by have := a.2.1; nlinarith, by have := a.2.2; nlinarith⟩, Subtype.ext hw.symm⟩
  let e₀ : Ultrafilter PositiveGaussianInt := e.comap (scalePosNat_injective hc) hrange_e
  have he₀_map : e₀.map (scalePosNat hc) = e := by
    ext A; rw [Ultrafilter.mem_map, Ultrafilter.mem_comap, Set.image_preimage_eq_inter_range]
    exact ⟨fun h ↦ Filter.mem_of_superset h Set.inter_subset_left,
      fun h ↦ Filter.inter_mem h hrange_e⟩
  have heM_K : Multiplicative.ofAdd e ∈
      Semigroup.minimalIdeal (Multiplicative (Ultrafilter PositiveGaussianInt)) :=
    (Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp
      (AddSemigroup.isMinimalIdempotentElem_multiplicative_iff.mpr he)).1
  let iso : Multiplicative (Ultrafilter PositiveGaussianInt) ≃* ψ.srange :=
    MulEquiv.ofBijective ψ.srangeRestrict
      ⟨fun _ _ hab ↦ hinj (congrArg Subtype.val hab), ψ.srangeRestrict_surjective⟩
  rw [mem_addMinimalIdeal_iff_ofAdd_local]; change ψ (Multiplicative.ofAdd p) ∈ _
  rw [← mem_minimalIdeal_subsemigroup_iff hT_cl
    ⟨Multiplicative.ofAdd e, ⟨Multiplicative.ofAdd e₀, congrArg Multiplicative.ofAdd he₀_map⟩,
      heM_K⟩ ⟨Multiplicative.ofAdd p, rfl⟩]
  exact (mem_minimalIdeal_mulEquiv_iff iso (x := Multiplicative.ofAdd p)).mpr
    (mem_addMinimalIdeal_iff_ofAdd_local.mp hp)

/-- On `PositiveGaussianInt^v`, preimages under any positive-quadrant matrix preserve
`central*`. -/
theorem positivePreimage_isCentralStar {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt)
    (hpos : ∀ (z : Fin v → PositiveGaussianInt) (i : Fin u),
      0 < (A.mulVec (fun j ↦ (z j).1) i).re ∧ 0 < (A.mulVec (fun j ↦ (z j).1) i).im)
    {C : Set PositiveGaussianInt} (hC : IsCentralStar C) : IsCentralStar
      {z : Fin v → PositiveGaussianInt | ∀ i : Fin u, mulVecPosAddHom A hpos z i ∈ C} := by
  obtain ⟨hentry, hrow⟩ := positiveQuadrant_matrix_iff.mp hpos; let φ := mulVecPosAddHom A hpos
  obtain ⟨p₀, hp₀⟩ := AddSemigroup.minimalIdeal_nonempty (S := Ultrafilter PositiveGaussianInt)
  let r₀ : Ultrafilter (Fin v → PositiveGaussianInt) := p₀.map fun a _ ↦ a
  rw [isCentralStar_iff_forall_minimalIdempotent]; intro p hp
  have hpM_K : Multiplicative.ofAdd p ∈
      Semigroup.minimalIdeal (Multiplicative (Ultrafilter (Fin v → PositiveGaussianInt))) :=
    (Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp
      (AddSemigroup.isMinimalIdempotentElem_multiplicative_iff.mpr hp)).1
  have hcoord : ∀ i : Fin u, {z : Fin v → PositiveGaussianInt | φ z i ∈ C} ∈ p := fun i ↦ by
    let π_i : (Fin v → PositiveGaussianInt) → PositiveGaussianInt := fun z ↦ φ z i
    let ψ := ultrafilterMapMulHom π_i (fun a b ↦ congrFun (map_add φ a b) i)
    have hT_cl : IsClosed (ψ.srange : Set (Multiplicative (Ultrafilter PositiveGaussianInt))) :=
      (isCompact_range (continuous_ultrafilterMapMulHom _ _)).isClosed
    let _ : CompactSpace ψ.srange := isCompact_iff_compactSpace.mp hT_cl.isCompact
    let c_i : ℕ := ∑ j : Fin v, (A i j).re.toNat
    have hc_pos : 0 < c_i :=
      let ⟨j₀, hj₀⟩ := hrow i
      lt_of_lt_of_le (Int.pos_iff_toNat_pos.mp hj₀)
        (Finset.single_le_sum (f := fun j : Fin v ↦ (A i j).re.toNat)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
    have hcomp : r₀.map π_i = p₀.map (scalePosNat hc_pos) := by
      dsimp [r₀, π_i]; rw [Ultrafilter.map_map]; congr 1; funext a; apply Subtype.ext
      simp only [Function.comp_apply, φ, mulVecPosAddHom_apply_val, Matrix.mulVec, dotProduct]
      change (∑ j : Fin v, A i j * a.1) = (c_i : GaussianInt) * a.1
      rw [← Finset.sum_mul]; congr 1; simp only [c_i, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        ext <;> simp [Int.toNat_of_nonneg (hentry i j).1, (hentry i j).2]
    have hr₀K : ψ (Multiplicative.ofAdd r₀) ∈
        Semigroup.minimalIdeal (Multiplicative (Ultrafilter PositiveGaussianInt)) := by
      change Multiplicative.ofAdd (r₀.map π_i) ∈ _
      rw [hcomp, ← mem_addMinimalIdeal_iff_ofAdd_local]
      exact map_scalePosNat_mem_minimalIdeal hc_pos hp₀
    have himg := image_minimalIdeal_eq_of_surjective ψ.srangeRestrict ψ.srangeRestrict_surjective
    have hψp_K := (mem_minimalIdeal_subsemigroup_iff hT_cl
      ⟨ψ (Multiplicative.ofAdd r₀), ⟨Multiplicative.ofAdd r₀, rfl⟩, hr₀K⟩
      ⟨Multiplicative.ofAdd p, rfl⟩).mp (himg ▸ ⟨Multiplicative.ofAdd p, hpM_K, rfl⟩)
    have hidem : p.map π_i + p.map π_i = p.map π_i := by
      rw [← ultrafilter_map_add_fn π_i (fun a b ↦ congrFun (map_add φ a b) i) p p, hp.add_self]
    exact Ultrafilter.mem_map.mp (isCentralStar_iff_forall_minimalIdempotent.mp hC _
      (AddSemigroup.isMinimalIdempotentElem_multiplicative_iff.mp
        (Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mpr
          ⟨hψp_K, by rw [IsIdempotentElem, ← ofAdd_add, hidem]⟩)))
  exact Filter.mem_of_superset ((Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦ hcoord i)
    fun _ hz i ↦ Set.mem_iInter₂.mp hz i (Finset.mem_univ i)

/-- Non-degenerate `2 × 2` intended-domain witness on `PositiveGaussianInt`. -/
theorem positivePreimage_two_by_two_witness :
    ∃ hpos : ∀ (z : Fin 2 → PositiveGaussianInt) (i : Fin 2),
      0 < ((Matrix.of ![![(1 : GaussianInt), 2], ![2, 1]]).mulVec (fun j ↦ (z j).1) i).re ∧
        0 < ((Matrix.of ![![(1 : GaussianInt), 2], ![2, 1]]).mulVec (fun j ↦ (z j).1) i).im,
      {z : PositiveGaussianInt | (2 : GaussianInt) ∣ z.1} ≠ Set.univ ∧
      ({z : Fin 2 → PositiveGaussianInt | ∀ i : Fin 2,
        mulVecPosAddHom (Matrix.of ![![(1 : GaussianInt), 2], ![2, 1]]) hpos z i ∈
          {z : PositiveGaussianInt | (2 : GaussianInt) ∣ z.1}}).IsIPStar ∧
      IsSemigroupDeltaStar {z : Fin 2 → PositiveGaussianInt | ∀ i : Fin 2,
        mulVecPosAddHom (Matrix.of ![![(1 : GaussianInt), 2], ![2, 1]]) hpos z i ∈
          {z : PositiveGaussianInt | (2 : GaussianInt) ∣ z.1}} ∧
      IsCentralStar {z : Fin 2 → PositiveGaussianInt | ∀ i : Fin 2,
        mulVecPosAddHom (Matrix.of ![![(1 : GaussianInt), 2], ![2, 1]]) hpos z i ∈
          {z : PositiveGaussianInt | (2 : GaussianInt) ∣ z.1}} := by
  let E₂ : Set PositiveGaussianInt := {z | (2 : GaussianInt) ∣ z.1}
  have hpos : ∀ (z : Fin 2 → PositiveGaussianInt) (i : Fin 2),
      0 < ((Matrix.of ![![(1 : GaussianInt), 2], ![2, 1]]).mulVec (fun j ↦ (z j).1) i).re ∧
        0 < ((Matrix.of ![![(1 : GaussianInt), 2], ![2, 1]]).mulVec (fun j ↦ (z j).1) i).im :=
    positiveQuadrant_matrix_iff.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      fun i ↦ ⟨0, by fin_cases i <;> decide⟩⟩
  have hne_univ : E₂ ≠ Set.univ := fun heq ↦ by
    obtain ⟨w, hw⟩ : (⟨⟨1, 1⟩, zero_lt_one, zero_lt_one⟩ : PositiveGaussianInt) ∈ E₂ :=
      heq ▸ Set.mem_univ _
    have hre : (1 : ℤ) = 2 * w.re := by simpa using congrArg Zsqrtd.re hw
    omega
  have hE₂_ip : E₂.IsIPStar := isIPStar_iff_forall_idempotent.mpr fun p hp ↦ by
    let valFn : PositiveGaussianInt → GaussianInt := Subtype.val
    exact Ultrafilter.mem_map.mp (dvd_mem_of_isIdempotentElem (by decide : (2 : GaussianInt) ≠ 0)
      (by rw [← ultrafilter_map_add_fn valFn (fun _ _ ↦ rfl) p p, hp]))
  have hE₂_del : IsSemigroupDeltaStar E₂ := isSemigroupDeltaStar_iff.mpr fun B hB ↦ by
    obtain ⟨x, hx⟩ := isSemigroupDeltaSet_iff.mp hB
    have hDG : IsSemigroupDeltaStar (((2 : GaussianInt) * ·) '' Set.univ) :=
      isSemigroupDeltaStar_image_mul (by decide) (isSemigroupDeltaStar_iff.mpr fun D hD ↦
        let ⟨w, hw⟩ := isSemigroupDeltaSet_iff.mp hD; let ⟨b, hb, _⟩ := hw 0 1 zero_lt_one
        ⟨b, trivial, hb⟩)
    have hDeltaG : IsSemigroupDeltaSet {w : GaussianInt | ∃ a b, a < b ∧ w = (x b).1 - (x a).1} :=
      isSemigroupDeltaSet_iff_sub_mem.mpr ⟨fun k ↦ (x k).1, fun a b hab ↦ ⟨a, b, hab, rfl⟩⟩
    obtain ⟨_, ⟨c, -, rfl⟩, n, m, hnm, hdiff⟩ := isSemigroupDeltaStar_iff.mp hDG hDeltaG
    obtain ⟨b, hbB, hxb⟩ := hx n m hnm
    exact ⟨b, ⟨c, (by rw [← hxb, PositiveGaussianInt.val_add, add_sub_cancel_left] :
      b.1 = (x m).1 - (x n).1).trans hdiff.symm⟩, hbB⟩
  exact ⟨hpos, hne_univ, positivePreimage_isIPStar _ hpos hE₂_ip,
    positivePreimage_isSemigroupDeltaStar _ hpos hE₂_del, positivePreimage_isCentralStar _ hpos
      (isCentralStar_iff_forall_minimalIdempotent.mpr fun p hp ↦
        isIPStar_iff_forall_idempotent.mp hE₂_ip p hp.add_self)⟩

/-! ### 6. Preimage Preservation of `PS*` Sets under Integer Matrices -/
/-- Preimage of a `PS*` set in `(ℤ[i] \ {0})^v` under `A` having a coordinatewise nonzero image. -/
theorem nonzeroPreimageSet_isPSStar_of_exists_nonzero {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) GaussianInt}
    (hz : ∃ z : Fin v → GaussianInt, ∀ i : Fin u, (A.mulVec z) i ≠ 0) {C : Set GaussianInt}
    (hC : IsPSStar C) : IsPSStar {z : Fin v → GaussianInt |
      (∀ j : Fin v, z j ≠ 0) ∧ ∀ i : Fin u, (A.mulVec z) i ∈ C} := by
  rw [isPSStar_iff_forall_mem_minimalIdeal]; intro p hp
  have himg := image_minimalIdeal_tildePhi_subset hz ⟨p, hp, rfl⟩
  have hcoord : ∀ i : Fin u, {z : Fin v → GaussianInt | (A.mulVec z) i ∈ C} ∈ p := fun i ↦ by
    have hCi := isPSStar_iff_forall_mem_minimalIdeal.mp hC (tildePhi A p i) (himg i)
    rw [tildePhi_apply] at hCi; exact Ultrafilter.mem_map.mp hCi
  exact Filter.mem_of_superset (Filter.inter_mem (nonzero_vec_mem_of_mem_minimalIdeal hp)
    ((Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦ hcoord i))
    fun _ ⟨hz_ne, hz_mem⟩ ↦ ⟨hz_ne, fun i ↦ Set.mem_iInter₂.mp hz_mem i (Finset.mem_univ i)⟩

/-- Preimage of a `PS*` set in `(ℤ[i] \ {0})^v` under `A` mapping `(ℤ[i] \ {0})^v` to
`(ℤ[i] \ {0})^u`. -/
theorem nonzeroPreimageSet_isPSStar_of_maps_nonzero {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) GaussianInt}
    (hA : ∀ z : Fin v → GaussianInt, (∀ j : Fin v, z j ≠ 0) → ∀ i : Fin u, (A.mulVec z) i ≠ 0)
    {C : Set GaussianInt} (hC : IsPSStar C) : IsPSStar {z : Fin v → GaussianInt |
      (∀ j : Fin v, z j ≠ 0) ∧ ∀ i : Fin u, (A.mulVec z) i ∈ C} :=
  nonzeroPreimageSet_isPSStar_of_exists_nonzero ⟨fun _ ↦ 1, hA (fun _ ↦ 1) fun _ ↦ one_ne_zero⟩ hC

/-- Non-degenerate `2 × 2` witness for `nonzeroPreimageSet_isPSStar_of_maps_nonzero`. -/
theorem nonzeroPreimageSet_isPSStar_witness :
    (∀ z : Fin 2 → GaussianInt, (∀ j : Fin 2, z j ≠ 0) →
      ∀ i : Fin 2, ((Matrix.of ![![(2 : GaussianInt), 0], ![0, ⟨1, 1⟩]]).mulVec z) i ≠ 0) ∧
    IsPSStar {w : GaussianInt | w ≠ 0} ∧ IsPSStar {z : Fin 2 → GaussianInt |
      (∀ j : Fin 2, z j ≠ 0) ∧ ∀ i : Fin 2,
        ((Matrix.of ![![(2 : GaussianInt), 0], ![0, ⟨1, 1⟩]]).mulVec z) i ∈ {w | w ≠ 0}} := by
  have hmaps : ∀ z : Fin 2 → GaussianInt, (∀ j : Fin 2, z j ≠ 0) →
      ∀ i : Fin 2, ((Matrix.of ![![(2 : GaussianInt), 0], ![0, ⟨1, 1⟩]]).mulVec z) i ≠ 0 := by
    intro z hz i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz 0]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply]
      change 0 * z 0 + ⟨1, 1⟩ * z 1 ≠ 0; rw [zero_mul, zero_add]
      exact mul_ne_zero (by decide : (⟨1, 1⟩ : GaussianInt) ≠ 0) (hz 1)
  exact ⟨hmaps, compl_singleton_zero_isPSStar,
    nonzeroPreimageSet_isPSStar_of_maps_nonzero hmaps compl_singleton_zero_isPSStar⟩
end Papers.arxiv_2010_10305
