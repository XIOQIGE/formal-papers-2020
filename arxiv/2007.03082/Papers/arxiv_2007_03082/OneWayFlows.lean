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

public import PaperLib.Algebra.Nearring.LeftNearAlgebra

/-!
# Null-Shifted Reciprocal Identities and One-Way Flows in Left Near Algebras

Formalization of Section 2 (`main.tex` lines 252--434) of Bryc--Wesołowski--Zięba
(*Flows in near algebras with applications to harnesses*, `arXiv:2007.03082v3`), stated on the
canonical shared carriers `LeftNearAlgebra`, `LeftNearAlgebra.AffineProd`, and
`LeftNearAlgebra.Pair`:

1. **Null-shifted inversion and reciprocal identity (Proposition 2.2, Eqs. (2.2)--(2.3))**:
   building on `LeftNearAlgebra.unitAddOfIsNull` (`(x + f)⁻¹ = (1 - f) * x⁻¹`), if either
   `α • x + β • 1` or `β • x⁻¹ + α • 1` is invertible for a unit `x` and null element `f` in a
   left near algebra over a ring `R`, then both `u₁ = α • x + β • 1 + γ • f` and
   `u₂ = β • x⁻¹ + α • 1 + γ • f` are invertible and satisfy `β • u₁⁻¹ + α • u₂⁻¹ + γ • f = 1`.
2. **Parametric generator theorem for one-way flows (Theorem 2.3, Eqs. (2.4)--(2.6))**:
   `IsOneWayFlow`, sharper `s = 0` rate extraction `existsUnique_generator_of_oneWayFlow_at_zero`,
   and full equivalence `isOneWayFlow_iff_existsUnique_generator`.
3. **One-way flows in affine-product and endomorphism-pair near algebras (Section 2.1,
   Proposition 2.4, Eq. (2.9), `main.tex` lines 412--430)**:
   `existsUnique_of_affineProd_oneWayFlow`, `existsUnique_of_affine_flow`,
   `existsUnique_of_pair_oneWayFlow`, `isOneWayFlow_pair_iff_existsUnique`,
   `isOneWayFlow_endPair_iff_existsUnique` (specialized to `L = Module.End ℝ V`), and the
   non-constant rank-1 projection flow witness `isOneWayFlow_projFstEnd`.

## Main declarations

- `isUnit_smul_add_smul_add_smul_left`, `isUnit_smul_add_smul_add_smul_right`,
  `smul_inv_add_smul_inv_add_smul_eq_one`, `exists_units_smul_inv_add_smul_inv_add_smul_eq_one`
- `IsOneWayFlow`, `isOneWayFlow_def`, `isOneWayFlow_iff`,
  `existsUnique_generator_of_oneWayFlow_at_zero`, `existsUnique_generator_of_isOneWayFlow`,
  `isOneWayFlow_of_generator`, `isOneWayFlow_iff_existsUnique_generator`
- `existsUnique_of_affineProd_oneWayFlow`, `existsUnique_of_affine_flow`,
  `existsUnique_of_pair_oneWayFlow`, `isOneWayFlow_pair_iff_existsUnique`,
  `isOneWayFlow_endPair_iff_existsUnique`, `isOneWayFlow_projFstEnd`

## Source correspondence

- `main.tex` (Section 2, lines 252--434):
  - Definition 2.1, Eq. (2.2): `LeftNearAlgebra.IsNull`, `LeftNearAlgebra.unitAddOfIsNull`
    (from `PaperLib.Algebra.Nearring.LeftNearAlgebra`)
  - Proposition 2.2, Eq. (2.3): `isUnit_smul_add_smul_add_smul_left`,
    `isUnit_smul_add_smul_add_smul_right`, `smul_inv_add_smul_inv_add_smul_eq_one`,
    `exists_units_smul_inv_add_smul_inv_add_smul_eq_one`
  - Eqs. (2.4)--(2.5), Theorem 2.3, Eq. (2.6): `IsOneWayFlow`,
    `existsUnique_generator_of_oneWayFlow_at_zero`, `existsUnique_generator_of_isOneWayFlow`,
    `isOneWayFlow_of_generator`, `isOneWayFlow_iff_existsUnique_generator`
  - Section 2.1, Proposition 2.4, Eq. (2.9): `existsUnique_of_affineProd_oneWayFlow`,
    `existsUnique_of_affine_flow`
  - `main.tex` lines 412--430 (endomorphism-pair one-way flows): `existsUnique_of_pair_oneWayFlow`,
    `isOneWayFlow_pair_iff_existsUnique`, `isOneWayFlow_endPair_iff_existsUnique`,
    `isOneWayFlow_projFstEnd`
-/

@[expose] public section

namespace Papers.arxiv_2007_03082

open LeftNearAlgebra (IsNull AffineProd Pair isUnit_add_of_isUnit_of_isNull projFstEnd)

/-! ### 1. Null-shifted linear-combination invertibility and reciprocal identity -/

section LinearComboInv

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [Monoid V] [LeftDistribClass V] [LeftNearAlgebra R V]

private theorem inv_mul_linear_combo (x : Vˣ) {f : V} (hf : IsNull f) (α β γ : R) :
    (↑x⁻¹ : V) * (α • (x : V) + β • 1 + γ • f) = β • (↑x⁻¹ : V) + α • 1 + γ • f := by
  rw [_root_.mul_add, _root_.mul_add, LeftNearAlgebra.mul_smul, LeftNearAlgebra.mul_smul,
    (hf.smul γ).mul_eq, Units.inv_mul, mul_one, add_comm (α • (1 : V))]

/-- If either `α • (x : V) + β • 1` or `β • (↑x⁻¹ : V) + α • 1` is invertible for a unit `x`
and null element `f`, then `α • (x : V) + β • 1 + γ • f` is invertible. -/
theorem isUnit_smul_add_smul_add_smul_left (x : Vˣ) {f : V} (hf : IsNull f) (α β γ : R)
    (h : IsUnit (α • (x : V) + β • 1) ∨ IsUnit (β • (↑x⁻¹ : V) + α • 1)) :
    IsUnit (α • (x : V) + β • 1 + γ • f) := by
  rcases h with h₁ | h₂
  · exact isUnit_add_of_isUnit_of_isNull h₁ (hf.smul γ)
  · have hright := isUnit_add_of_isUnit_of_isNull h₂ (hf.smul γ)
    have hmul : α • (x : V) + β • 1 + γ • f = (x : V) * (β • (↑x⁻¹ : V) + α • 1 + γ • f) := by
      rw [← inv_mul_linear_combo x hf α β γ, ← mul_assoc, Units.mul_inv, one_mul]
    rw [hmul]
    exact x.isUnit.mul hright

/-- If either `α • (x : V) + β • 1` or `β • (↑x⁻¹ : V) + α • 1` is invertible for a unit `x`
and null element `f`, then `β • (↑x⁻¹ : V) + α • 1 + γ • f` is invertible. -/
theorem isUnit_smul_add_smul_add_smul_right (x : Vˣ) {f : V} (hf : IsNull f) (α β γ : R)
    (h : IsUnit (α • (x : V) + β • 1) ∨ IsUnit (β • (↑x⁻¹ : V) + α • 1)) :
    IsUnit (β • (↑x⁻¹ : V) + α • 1 + γ • f) := by
  have hleft := isUnit_smul_add_smul_add_smul_left x hf α β γ h
  rw [← inv_mul_linear_combo x hf α β γ]
  exact x⁻¹.isUnit.mul hleft

/-- For any units `u₁, u₂ : Vˣ` satisfying `u₁ = α • x + β • 1 + γ • f` and
`u₂ = β • x⁻¹ + α • 1 + γ • f` with `f` null, the reciprocal identity
`β • u₁⁻¹ + α • u₂⁻¹ + γ • f = 1` holds. -/
theorem smul_inv_add_smul_inv_add_smul_eq_one (x : Vˣ) {f : V} (hf : IsNull f) (α β γ : R)
    {u₁ u₂ : Vˣ} (hu₁ : (u₁ : V) = α • (x : V) + β • 1 + γ • f)
    (hu₂ : (u₂ : V) = β • (↑x⁻¹ : V) + α • 1 + γ • f) :
    β • (↑u₁⁻¹ : V) + α • (↑u₂⁻¹ : V) + γ • f = 1 := by
  have hu₂_eq : u₂ = x⁻¹ * u₁ := by
    apply Units.ext
    rw [Units.val_mul, hu₁, hu₂, inv_mul_linear_combo x hf α β γ]
  have hinv₂ : (↑u₂⁻¹ : V) = (↑u₁⁻¹ : V) * (x : V) := by
    rw [hu₂_eq, mul_inv_rev, inv_inv, Units.val_mul]
  calc β • (↑u₁⁻¹ : V) + α • (↑u₂⁻¹ : V) + γ • f
      = α • ((↑u₁⁻¹ : V) * (x : V)) + β • ((↑u₁⁻¹ : V) * 1) + (↑u₁⁻¹ : V) * (γ • f) := by
        rw [hinv₂, mul_one, (hf.smul γ).mul_eq (↑u₁⁻¹ : V), add_comm (β • (↑u₁⁻¹ : V))]
    _ = (↑u₁⁻¹ : V) * (α • (x : V) + β • 1 + γ • f) := by
        rw [_root_.mul_add, _root_.mul_add, ← LeftNearAlgebra.mul_smul, ← LeftNearAlgebra.mul_smul]
    _ = (↑u₁⁻¹ : V) * (u₁ : V) := by rw [← hu₁]
    _ = 1 := Units.inv_mul u₁

/-- Bundled unit-existence formulation of null-shifted linear-combination invertibility: if either
`α • x + β • 1` or `β • x⁻¹ + α • 1` is invertible for a unit `x` and null element `f`, then
there exist units `u₁, u₂ : Vˣ` representing `α • x + β • 1 + γ • f` and
`β • x⁻¹ + α • 1 + γ • f` satisfying `β • u₁⁻¹ + α • u₂⁻¹ + γ • f = 1`. -/
theorem exists_units_smul_inv_add_smul_inv_add_smul_eq_one (x : Vˣ) {f : V} (hf : IsNull f)
    (α β γ : R) (h : IsUnit (α • (x : V) + β • 1) ∨ IsUnit (β • (↑x⁻¹ : V) + α • 1)) :
    ∃ u₁ u₂ : Vˣ, (u₁ : V) = α • (x : V) + β • 1 + γ • f ∧
      (u₂ : V) = β • (↑x⁻¹ : V) + α • 1 + γ • f ∧
      β • (↑u₁⁻¹ : V) + α • (↑u₂⁻¹ : V) + γ • f = 1 := by
  have h₁ := isUnit_smul_add_smul_add_smul_left x hf α β γ h
  have h₂ := isUnit_smul_add_smul_add_smul_right x hf α β γ h
  exact ⟨h₁.unit, h₂.unit, rfl, rfl,
    smul_inv_add_smul_inv_add_smul_eq_one x hf α β γ rfl rfl⟩

end LinearComboInv

/-! ### 2. One-way flows over `ℝ` -/

section OneWayFlows

/-- A two-parameter family `x : ℝ → ℝ → V` is a *one-way flow* on `[0, ∞)` if for all
`0 ≤ s < t < u`, each `x s t` is invertible, `x s t * x t u = x s u`, and the difference quotient
`(t - s)⁻¹ • (x s t - 1)` is independent of `t > s`. -/
def IsOneWayFlow {V : Type*} [AddCommGroup V] [Module ℝ V] [Monoid V]
    (x : ℝ → ℝ → V) : Prop :=
  (∀ s t : ℝ, 0 ≤ s → s < t → IsUnit (x s t)) ∧
  (∀ s t u : ℝ, 0 ≤ s → s < t → t < u → x s t * x t u = x s u) ∧
  (∀ s t₁ t₂ : ℝ, 0 ≤ s → s < t₁ → s < t₂ →
    (t₁ - s)⁻¹ • (x s t₁ - 1) = (t₂ - s)⁻¹ • (x s t₂ - 1))

/-- Definitional expansion of `IsOneWayFlow`. -/
theorem isOneWayFlow_def {V : Type*} [AddCommGroup V] [Module ℝ V] [Monoid V]
    (x : ℝ → ℝ → V) :
    IsOneWayFlow x =
      ((∀ s t : ℝ, 0 ≤ s → s < t → IsUnit (x s t)) ∧
        (∀ s t u : ℝ, 0 ≤ s → s < t → t < u → x s t * x t u = x s u) ∧
        (∀ s t₁ t₂ : ℝ, 0 ≤ s → s < t₁ → s < t₂ →
          (t₁ - s)⁻¹ • (x s t₁ - 1) = (t₂ - s)⁻¹ • (x s t₂ - 1))) :=
  rfl

@[simp, grind =]
theorem isOneWayFlow_iff {V : Type*} [AddCommGroup V] [Module ℝ V] [Monoid V]
    (x : ℝ → ℝ → V) :
    IsOneWayFlow x ↔
      (∀ s t : ℝ, 0 ≤ s → s < t → IsUnit (x s t)) ∧
      (∀ s t u : ℝ, 0 ≤ s → s < t → t < u → x s t * x t u = x s u) ∧
      (∀ s t₁ t₂ : ℝ, 0 ≤ s → s < t₁ → s < t₂ →
        (t₁ - s)⁻¹ • (x s t₁ - 1) = (t₂ - s)⁻¹ • (x s t₂ - 1)) :=
  Iff.rfl

/-- Sharper generator extraction requiring difference-quotient invariance only at `s = 0`:
if `x` satisfies invertibility, the cocycle law, and `t₁⁻¹ • (x 0 t₁ - 1) = t₂⁻¹ • (x 0 t₂ - 1)`
for all `0 < t₁, t₂`, then there exists a unique `h : V` with `1 + s • h` invertible for all
`s ≥ 0` and `x s t = u⁻¹ * (1 + t • h)` for all `0 ≤ s < t` and `u : Vˣ` with `u = 1 + s • h`. -/
theorem existsUnique_generator_of_oneWayFlow_at_zero {V : Type*}
    [AddCommGroup V] [Module ℝ V] [Monoid V] {x : ℝ → ℝ → V}
    (hinv : ∀ s t : ℝ, 0 ≤ s → s < t → IsUnit (x s t))
    (hcocycle : ∀ s t u : ℝ, 0 ≤ s → s < t → t < u → x s t * x t u = x s u)
    (hrate : ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
      t₁⁻¹ • (x 0 t₁ - 1) = t₂⁻¹ • (x 0 t₂ - 1)) :
    ∃! h : V, (∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • h)) ∧
      ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (u : Vˣ), (u : V) = 1 + s • h →
        x s t = (↑u⁻¹ : V) * (1 + t • h) := by
  let h : V := x 0 1 - 1
  have hzero : ∀ t : ℝ, 0 < t → x 0 t = 1 + t • h := by
    intro t ht
    have h1 : t⁻¹ • (x 0 t - 1) = h := by
      simpa [h, inv_one, one_smul] using hrate t 1 ht zero_lt_one
    have h2 : x 0 t - 1 = t • h := by
      calc x 0 t - 1 = (t * t⁻¹) • (x 0 t - 1) := by rw [mul_inv_cancel₀ ht.ne', one_smul]
        _ = t • (t⁻¹ • (x 0 t - 1)) := (smul_smul t t⁻¹ (x 0 t - 1)).symm
        _ = t • h := by rw [h1]
    exact eq_add_of_sub_eq' h2
  have hinv_h : ∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • h) := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [zero_smul, add_zero]; exact isUnit_one
    · rw [← hzero s hs_pos]; exact hinv 0 s le_rfl hs_pos
  have hx_eq : ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (u : Vˣ), (u : V) = 1 + s • h →
      x s t = (↑u⁻¹ : V) * (1 + t • h) := by
    intro s t hs hst u hu
    have ht_pos : 0 < t := lt_of_le_of_lt hs hst
    have hxt : x 0 t = 1 + t • h := hzero t ht_pos
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have hu1 : (u : V) = 1 := by simpa only [zero_smul, add_zero] using hu
      have hu_eq : u = 1 := Units.ext hu1
      rw [hu_eq, inv_one, Units.val_one, one_mul, hxt]
    · have hxs : x 0 s = (u : V) := by rw [hzero s hs_pos, hu]
      have hcoc := hcocycle 0 s t le_rfl hs_pos hst
      rw [hxs, hxt] at hcoc
      calc x s t = ((↑u⁻¹ : V) * (u : V)) * x s t := by rw [Units.inv_mul, one_mul]
        _ = (↑u⁻¹ : V) * ((u : V) * x s t) := mul_assoc _ _ _
        _ = (↑u⁻¹ : V) * (1 + t • h) := by rw [hcoc]
  refine ⟨h, ⟨hinv_h, hx_eq⟩, ?_⟩
  rintro h' ⟨_, hx'⟩
  have h1 : x 0 1 = (↑(1 : Vˣ)⁻¹ : V) * (1 + (1 : ℝ) • h') :=
    hx' 0 1 le_rfl zero_lt_one 1 (by simp only [Units.val_one, zero_smul, add_zero])
  have h01 : x 0 1 = 1 + h' := by
    simpa only [inv_one, Units.val_one, one_mul, one_smul] using h1
  exact eq_sub_of_add_eq' h01.symm

/-- Every one-way flow `x` is uniquely generated by a single element `h : V` with `1 + s • h`
invertible for all `s ≥ 0` via `x s t = (1 + s • h)⁻¹ * (1 + t • h)`. -/
theorem existsUnique_generator_of_isOneWayFlow {V : Type*}
    [AddCommGroup V] [Module ℝ V] [Monoid V] {x : ℝ → ℝ → V} (hx : IsOneWayFlow x) :
    ∃! h : V, (∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • h)) ∧
      ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (u : Vˣ), (u : V) = 1 + s • h →
        x s t = (↑u⁻¹ : V) * (1 + t • h) :=
  existsUnique_generator_of_oneWayFlow_at_zero hx.1 hx.2.1 fun t₁ t₂ ht₁ ht₂ ↦ by
    simpa only [sub_zero] using hx.2.2 0 t₁ t₂ le_rfl ht₁ ht₂

/-- Conversely, any generator `h : V` with `1 + s • h` invertible for all `s ≥ 0` induces a
one-way flow `x s t = (1 + s • h)⁻¹ * (1 + t • h)` in any left near algebra over `ℝ`. -/
theorem isOneWayFlow_of_generator {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Monoid V] [LeftDistribClass V] [LeftNearAlgebra ℝ V] {h : V}
    (hinv : ∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • h)) {x : ℝ → ℝ → V}
    (hx : ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (u : Vˣ), (u : V) = 1 + s • h →
      x s t = (↑u⁻¹ : V) * (1 + t • h)) :
    IsOneWayFlow x := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hs hst
    let us : Vˣ := (hinv s hs).unit
    let ut : Vˣ := (hinv t (hs.trans hst.le)).unit
    have hval : x s t = (↑(us⁻¹ * ut) : V) := by
      rw [Units.val_mul, hx s t hs hst us rfl]; rfl
    rw [hval]; exact (us⁻¹ * ut).isUnit
  · intro s t u hs hst htu
    let us : Vˣ := (hinv s hs).unit
    let ut : Vˣ := (hinv t (hs.trans hst.le)).unit
    let uu : Vˣ := (hinv u (hs.trans (hst.trans htu).le)).unit
    have h1 : x s t = (↑us⁻¹ : V) * (ut : V) := hx s t hs hst us rfl
    have h2 : x t u = (↑ut⁻¹ : V) * (uu : V) := hx t u (hs.trans hst.le) htu ut rfl
    have h3 : x s u = (↑us⁻¹ : V) * (uu : V) := hx s u hs (hst.trans htu) us rfl
    rw [h1, h2, h3, mul_assoc, ← mul_assoc (ut : V), Units.mul_inv, one_mul]
  · intro s t₁ t₂ hs ht₁ ht₂
    let us : Vˣ := (hinv s hs).unit
    have hquot : ∀ t : ℝ, s < t → (t - s)⁻¹ • (x s t - 1) = (↑us⁻¹ : V) * h := by
      intro t hst
      have hts_ne : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
      have hxst : x s t = (↑us⁻¹ : V) * (1 + t • h) := hx s t hs hst us rfl
      have hus_spec : (us : V) = 1 + s • h := rfl
      have hus_eq : (1 : V) = (↑us⁻¹ : V) * (1 + s • h) := by
        calc (1 : V) = (↑us⁻¹ : V) * (us : V) := (Units.inv_mul us).symm
          _ = (↑us⁻¹ : V) * (1 + s • h) := by rw [hus_spec]
      have hdiff : x s t - 1 = (t - s) • ((↑us⁻¹ : V) * h) := by
        calc x s t - 1
            = (↑us⁻¹ : V) * (1 + t • h) - (↑us⁻¹ : V) * (1 + s • h) := by rw [hxst, ← hus_eq]
          _ = (↑us⁻¹ : V) * ((1 + t • h) - (1 + s • h)) := (LeftNearAlgebra.mul_sub _ _ _).symm
          _ = (↑us⁻¹ : V) * ((t - s) • h) := by rw [add_sub_add_left_eq_sub, sub_smul]
          _ = (t - s) • ((↑us⁻¹ : V) * h) := LeftNearAlgebra.mul_smul _ _ _
      rw [hdiff, smul_smul (t - s)⁻¹ (t - s), inv_mul_cancel₀ hts_ne, one_smul]
    rw [hquot t₁ ht₁, hquot t₂ ht₂]

/-- Equivalence between one-way flows and families uniquely generated by `h : V` with `1 + s • h`
invertible for all `s ≥ 0`. -/
theorem isOneWayFlow_iff_existsUnique_generator {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Monoid V] [LeftDistribClass V] [LeftNearAlgebra ℝ V] (x : ℝ → ℝ → V) :
    IsOneWayFlow x ↔
      ∃! h : V, (∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • h)) ∧
        ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (u : Vˣ), (u : V) = 1 + s • h →
          x s t = (↑u⁻¹ : V) * (1 + t • h) := by
  refine ⟨existsUnique_generator_of_isOneWayFlow, ?_⟩
  rintro ⟨h, ⟨hinv, hx⟩, _⟩
  exact isOneWayFlow_of_generator hinv hx

end OneWayFlows

/-! ### 3. One-way flows in affine-product and endomorphism-pair near algebras -/

section ModelFlows

/-- Classification of one-way flows in `AffineProd ℝ V`: every one-way flow `x` is uniquely
parameterized by `α ≥ 0` and `a : V` via
`x s t = ⟨(1 + α * t) / (1 + α * s), ((t - s) / (1 + α * s)) • a⟩`. -/
theorem existsUnique_of_affineProd_oneWayFlow {V : Type*} [AddCommGroup V] [Module ℝ V]
    {x : ℝ → ℝ → AffineProd ℝ V} (hx : IsOneWayFlow x) :
    ∃! p : ℝ × V, 0 ≤ p.1 ∧
      ∀ s t : ℝ, 0 ≤ s → s < t →
        x s t = ⟨(1 + p.1 * t) / (1 + p.1 * s), ((t - s) / (1 + p.1 * s)) • p.2⟩ := by
  obtain ⟨h, ⟨hinv, hrepr⟩, -⟩ := existsUnique_generator_of_isOneWayFlow hx
  have hα : 0 ≤ h.fst := by
    by_contra hlt
    have hlt' : h.fst < 0 := lt_of_not_ge hlt
    have hs : 0 ≤ -h.fst⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hlt'.le)
    have hunit : IsUnit (1 + (-h.fst⁻¹) • h) := hinv (-h.fst⁻¹) hs
    have hne : (1 + (-h.fst⁻¹) • h).fst ≠ 0 := by
      simpa only [AffineProd.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero] using hunit
    apply hne
    simp only [AffineProd.add_fst, AffineProd.one_fst, AffineProd.smul_fst]
    field_simp [hlt'.ne]
    ring
  have hformula : ∀ s t : ℝ, 0 ≤ s → s < t →
      x s t = ⟨(1 + h.fst * t) / (1 + h.fst * s), ((t - s) / (1 + h.fst * s)) • h.snd⟩ := by
    intro s t hs hst
    have hden_pos : 0 < 1 + s * h.fst := by nlinarith
    let ur : ℝˣ := ⟨1 + s * h.fst, (1 + s * h.fst)⁻¹,
      mul_inv_cancel₀ hden_pos.ne', inv_mul_cancel₀ hden_pos.ne'⟩
    have hur : (↑ur⁻¹ : ℝ) = (1 + s * h.fst)⁻¹ := rfl
    let u : (AffineProd ℝ V)ˣ := AffineProd.unit ur (s • h.snd)
    have hu : (u : AffineProd ℝ V) = 1 + s • h :=
      AffineProd.ext rfl
        (by simp only [AffineProd.add_snd, AffineProd.one_snd, zero_add, AffineProd.smul_snd]; rfl)
    rw [hrepr s t hs hst u hu]
    refine AffineProd.ext ?_ ?_
    · simp only [u, AffineProd.coe_inv_unit, hur, AffineProd.mul_fst, AffineProd.add_fst,
        AffineProd.one_fst, AffineProd.smul_fst]
      field_simp [hden_pos.ne']
    · simp only [u, AffineProd.coe_inv_unit, hur, AffineProd.mul_snd, AffineProd.add_fst,
        AffineProd.one_fst, AffineProd.smul_fst, AffineProd.add_snd, AffineProd.one_snd, zero_add,
        AffineProd.smul_snd, smul_smul, ← neg_smul, ← add_smul]
      congr 1
      field_simp [hden_pos.ne']
      ring
  refine ⟨(h.fst, h.snd), ⟨hα, hformula⟩, ?_⟩
  rintro ⟨α', a'⟩ ⟨_, hformula'⟩
  have h01 := (hformula' 0 1 le_rfl zero_lt_one).symm.trans (hformula 0 1 le_rfl zero_lt_one)
  have h1 : α' = h.fst := by
    have := congrArg AffineProd.fst h01
    simpa only [mul_zero, add_zero, div_one, mul_one, add_right_inj] using this
  have h2 : a' = h.snd := by
    have := congrArg AffineProd.snd h01
    simpa only [mul_zero, add_zero, sub_zero, div_one, one_smul] using this
  exact Prod.ext h1 h2

/-- Parametric classification of affine cocycle flows `(ξ, u)` over `ℝ`: if `ξ s t ≠ 0`, the
affine cocycle equations hold, and `(t - s)⁻¹ * (ξ s t - 1)` and `(t - s)⁻¹ • u s t` are
independent of `t > s`, then there exist unique `α ≥ 0` and `a : V` such that
`ξ s t = (1 + α * t) / (1 + α * s)` and `u s t = ((t - s) / (1 + α * s)) • a`. -/
theorem existsUnique_of_affine_flow {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ξ : ℝ → ℝ → ℝ} {u : ℝ → ℝ → V}
    (hξ : ∀ s t : ℝ, 0 ≤ s → s < t → ξ s t ≠ 0)
    (hcocycle : ∀ s t r : ℝ, 0 ≤ s → s < t → t < r →
      ξ t r * ξ s t = ξ s r ∧ ξ t r • u s t + u t r = u s r)
    (hrate : ∀ s t₁ t₂ : ℝ, 0 ≤ s → s < t₁ → s < t₂ →
      (t₁ - s)⁻¹ * (ξ s t₁ - 1) = (t₂ - s)⁻¹ * (ξ s t₂ - 1) ∧
      (t₁ - s)⁻¹ • u s t₁ = (t₂ - s)⁻¹ • u s t₂) :
    ∃! p : ℝ × V, 0 ≤ p.1 ∧
      ∀ s t : ℝ, 0 ≤ s → s < t →
        ξ s t = (1 + p.1 * t) / (1 + p.1 * s) ∧ u s t = ((t - s) / (1 + p.1 * s)) • p.2 := by
  have hflow : IsOneWayFlow (fun s t ↦ (⟨ξ s t, u s t⟩ : AffineProd ℝ V)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro s t hs hst
      rw [AffineProd.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
      exact hξ s t hs hst
    · intro s t r hs hst htr
      obtain ⟨h1, h2⟩ := hcocycle s t r hs hst htr
      exact AffineProd.ext h1 h2
    · intro s t₁ t₂ hs ht₁ ht₂
      obtain ⟨h1, h2⟩ := hrate s t₁ t₂ hs ht₁ ht₂
      exact AffineProd.ext
        (by simpa only [AffineProd.smul_fst, AffineProd.sub_fst, AffineProd.one_fst] using h1)
        (by simpa only [AffineProd.smul_snd, AffineProd.sub_snd, AffineProd.one_snd, sub_zero]
          using h2)
  obtain ⟨p, ⟨hp0, hp⟩, huniq⟩ := existsUnique_of_affineProd_oneWayFlow hflow
  refine ⟨p, ⟨hp0, fun s t hs hst ↦
    ⟨congrArg AffineProd.fst (hp s t hs hst), congrArg AffineProd.snd (hp s t hs hst)⟩⟩, ?_⟩
  rintro q ⟨hq0, hq⟩
  exact huniq q ⟨hq0, fun s t hs hst ↦ AffineProd.ext (hq s t hs hst).1 (hq s t hs hst).2⟩

private theorem pair_generator_formula {L : Type*} [Ring L] [Algebra ℝ L]
    (G H : L) {s t : ℝ} (u : Lˣ) (hu : (u : L) = 1 + s • H) :
    (↑(Pair.unit u (s • G))⁻¹ : Pair L) * (1 + t • (⟨H, G⟩ : Pair L)) =
      ⟨(1 + t • H) * (↑u⁻¹ : L), ((t - s) • G) * (↑u⁻¹ : L)⟩ := by
  have hcomm_H : H * (u : L) = (u : L) * H := by
    rw [hu, _root_.mul_add, _root_.add_mul, mul_one, one_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc]
  have hcomm_inv_H : (↑u⁻¹ : L) * H = H * (↑u⁻¹ : L) := by
    calc (↑u⁻¹ : L) * H = (↑u⁻¹ : L) * (H * ((u : L) * (↑u⁻¹ : L))) := by
          rw [Units.mul_inv, mul_one]
      _ = (↑u⁻¹ : L) * (((u : L) * H) * (↑u⁻¹ : L)) := by rw [← mul_assoc H, hcomm_H]
      _ = ((↑u⁻¹ : L) * (u : L)) * (H * (↑u⁻¹ : L)) := by simp only [mul_assoc]
      _ = H * (↑u⁻¹ : L) := by rw [Units.inv_mul, one_mul]
  have hcomm_inv_t : (↑u⁻¹ : L) * (1 + t • H) = (1 + t • H) * (↑u⁻¹ : L) := by
    rw [_root_.mul_add, _root_.add_mul, mul_one, one_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, hcomm_inv_H]
  refine Pair.ext ?_ ?_
  · simp only [Pair.coe_inv_unit, Pair.mul_fst, Pair.add_fst, Pair.one_fst, Pair.smul_fst,
      hcomm_inv_t]
  · simp only [Pair.coe_inv_unit, Pair.mul_snd, Pair.add_fst, Pair.one_fst, Pair.smul_fst,
      Pair.add_snd, Pair.one_snd, zero_add, Pair.smul_snd, neg_mul, mul_assoc, hcomm_inv_t]
    have htG : t • G = (t • G) * ((1 + s • H) * (↑u⁻¹ : L)) := by
      rw [← hu, Units.mul_inv, mul_one]
    conv_lhs =>
      rhs
      rw [htG]
    rw [← mul_assoc (s • G), ← mul_assoc (t • G),
      add_comm (-(s • G * (1 + t • H) * (↑u⁻¹ : L))), ← sub_eq_add_neg, ← _root_.sub_mul]
    congr 1
    simp only [_root_.mul_add, mul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      _root_.smul_smul, mul_comm s t, sub_smul]
    abel

/-- Classification of one-way flows in `Pair L` over `ℝ`: every one-way flow `x` is uniquely
parameterized by `(G, H) : L × L` such that `1 + s • H` is invertible for all `s ≥ 0` and
`x s t = ⟨(1 + t • H) * (1 + s • H)⁻¹, ((t - s) • G) * (1 + s • H)⁻¹⟩`. -/
theorem existsUnique_of_pair_oneWayFlow {L : Type*} [Ring L] [Algebra ℝ L]
    {x : ℝ → ℝ → Pair L} (hx : IsOneWayFlow x) :
    ∃! p : L × L, (∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • p.2)) ∧
      ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (u : Lˣ), (u : L) = 1 + s • p.2 →
        x s t = ⟨(1 + t • p.2) * (↑u⁻¹ : L), ((t - s) • p.1) * (↑u⁻¹ : L)⟩ := by
  obtain ⟨h, ⟨hinv, hrepr⟩, huniq⟩ := existsUnique_generator_of_isOneWayFlow hx
  refine ⟨(h.snd, h.fst), ⟨fun s hs ↦ ?_, fun s t hs hst u hu ↦ ?_⟩, ?_⟩
  · simpa only [Pair.isUnit_iff_isUnit_fst, Pair.add_fst, Pair.one_fst, Pair.smul_fst]
      using hinv s hs
  · let pu : (Pair L)ˣ := Pair.unit u (s • h.snd)
    have hpu : (pu : Pair L) = 1 + s • h :=
      Pair.ext hu (by simp only [Pair.add_snd, Pair.one_snd, zero_add, Pair.smul_snd]; rfl)
    rw [hrepr s t hs hst pu hpu, pair_generator_formula h.snd h.fst u hu]
  · rintro ⟨G', H'⟩ ⟨hinv', hrepr'⟩
    let h' : Pair L := ⟨H', G'⟩
    have hinv_h' : ∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • h') := fun s hs ↦ by
      rw [Pair.isUnit_iff_isUnit_fst]; exact hinv' s hs
    have hrepr_h' : ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (pu : (Pair L)ˣ), (pu : Pair L) = 1 + s • h' →
        x s t = (↑pu⁻¹ : Pair L) * (1 + t • h') := by
      intro s t hs hst pu hpu
      let u : Lˣ := (hinv' s hs).unit
      have hu : (u : L) = 1 + s • H' := rfl
      have hpu_eq : pu = Pair.unit u (s • G') := Units.ext (by
        rw [hpu]
        exact Pair.ext hu.symm
          (by simp only [Pair.add_snd, Pair.one_snd, zero_add, Pair.smul_snd, h']; rfl))
      rw [hpu_eq, pair_generator_formula G' H' u hu]
      exact hrepr' s t hs hst u hu
    have hh' : h' = h := huniq h' ⟨hinv_h', hrepr_h'⟩
    exact Prod.ext (congrArg Pair.snd hh') (congrArg Pair.fst hh')

/-- Equivalence between one-way flows in `Pair L` over `ℝ` and pairs `(G, H) : L × L` with
`1 + s • H` invertible for all `s ≥ 0`. -/
theorem isOneWayFlow_pair_iff_existsUnique {L : Type*} [Ring L] [Algebra ℝ L]
    (x : ℝ → ℝ → Pair L) :
    IsOneWayFlow x ↔
      ∃! p : L × L, (∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • p.2)) ∧
        ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (u : Lˣ), (u : L) = 1 + s • p.2 →
          x s t = ⟨(1 + t • p.2) * (↑u⁻¹ : L), ((t - s) • p.1) * (↑u⁻¹ : L)⟩ := by
  refine ⟨existsUnique_of_pair_oneWayFlow, ?_⟩
  rintro ⟨⟨G, H⟩, ⟨hinv, hrepr⟩, -⟩
  refine isOneWayFlow_of_generator (h := (⟨H, G⟩ : Pair L)) (fun s hs ↦ ?_)
    (fun s t hs hst pu hpu ↦ ?_)
  · rw [Pair.isUnit_iff_isUnit_fst]; exact hinv s hs
  · let u : Lˣ := (hinv s hs).unit
    have hu : (u : L) = 1 + s • H := rfl
    have hpu_eq : pu = Pair.unit u (s • G) := Units.ext (by
      rw [hpu]
      exact Pair.ext hu.symm
        (by simp only [Pair.add_snd, Pair.one_snd, zero_add, Pair.smul_snd]; rfl))
    rw [hpu_eq, pair_generator_formula G H u hu]
    exact hrepr s t hs hst u hu

/-- Specialization of `isOneWayFlow_pair_iff_existsUnique` to the endomorphism algebra
`Module.End ℝ V` of any real vector space `V`. -/
theorem isOneWayFlow_endPair_iff_existsUnique {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : ℝ → ℝ → Pair (Module.End ℝ V)) :
    IsOneWayFlow x ↔
      ∃! p : Module.End ℝ V × Module.End ℝ V,
        (∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • p.2)) ∧
        ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (u : (Module.End ℝ V)ˣ), (u : Module.End ℝ V) = 1 + s • p.2 →
          x s t = ⟨(1 + t • p.2) * (↑u⁻¹ : Module.End ℝ V),
            ((t - s) • p.1) * (↑u⁻¹ : Module.End ℝ V)⟩ :=
  isOneWayFlow_pair_iff_existsUnique x

/-- The rank-1 projection `projFstEnd` satisfies `1 + s • projFstEnd` invertible for every `s ≥ 0`
and induces a non-constant one-way flow in `Pair (Module.End ℝ (Fin 2 → ℝ))` whose generator
pair is `(1, projFstEnd)`. -/
theorem isOneWayFlow_projFstEnd :
    ∃ x : ℝ → ℝ → Pair (Module.End ℝ (Fin 2 → ℝ)),
      IsOneWayFlow x ∧ x 0 1 ≠ 1 ∧
      ∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • projFstEnd) := by
  have hunit : ∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • projFstEnd) := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith
    refine ⟨⟨1 + s • projFstEnd, 1 - (s / (1 + s)) • projFstEnd, ?_, ?_⟩, rfl⟩ <;>
      · ext v i
        by_cases hi : i = 0 <;> simp [hi, mul_apply_eq_comp]
        field_simp [hs1]
        ring
  let h : Pair (Module.End ℝ (Fin 2 → ℝ)) := ⟨projFstEnd, 1⟩
  have hh_unit : ∀ s : ℝ, 0 ≤ s → IsUnit (1 + s • h) := fun s hs ↦ by
    rw [Pair.isUnit_iff_isUnit_fst]; exact hunit s hs
  let x : ℝ → ℝ → Pair (Module.End ℝ (Fin 2 → ℝ)) := fun s t ↦
    if hs : 0 ≤ s then (↑(hh_unit s hs).unit⁻¹ : Pair (Module.End ℝ (Fin 2 → ℝ))) * (1 + t • h)
    else 1
  have hx : IsOneWayFlow x := by
    refine isOneWayFlow_of_generator (h := h) hh_unit ?_
    intro s t hs _ u hu
    have hu_eq : u = (hh_unit s hs).unit := Units.ext hu
    simp only [x, hs, dite_true, hu_eq]
  refine ⟨x, hx, ?_, hunit⟩
  intro h01
  have h01' : x 0 1 = 1 + (1 : ℝ) • h := by
    have hu_eq : (hh_unit 0 le_rfl).unit = 1 :=
      Units.ext (by simp only [IsUnit.unit_spec, zero_smul, add_zero, Units.val_one])
    simp only [x, le_rfl, dite_true, hu_eq, inv_one, Units.val_one, one_mul]
  have hsnd := congrArg (fun p : Pair (Module.End ℝ (Fin 2 → ℝ)) ↦ p.snd (fun _ ↦ 1) 0)
    (h01'.symm.trans h01)
  simp only [Pair.add_snd, Pair.one_snd, zero_add, one_smul] at hsnd
  norm_num at hsnd

end ModelFlows

end Papers.arxiv_2007_03082
