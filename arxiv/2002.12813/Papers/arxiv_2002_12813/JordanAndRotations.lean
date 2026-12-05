module

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import Mathlib.Algebra.Symmetrized
public import Papers.arxiv_2002_12813.QuaternionsAndOrders
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.Topology.Algebra.Star.Unitary
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Jordan Product, Noncommutative Jordan Ratio, and the Rotation Double Cover

This module formalizes the commutative non-associative Jordan product `{u, v}` on `ℍ[ℝ]`, the
noncommutative Jordan ratio `{u : v} = {u, v^*}` on `ℍ[ℝ]` and `Quaternion.lipschitzSubring ℝ`,
and the rotation group identifications `S³ ≅ SU(2) ≤ SL₂(ℂ)`, maximal compactness of
`unitarySubgroup ℍ[ℝ]ˣ` inside `ℍ[ℝ]ˣ`, and `SU(2) / {±1} ≅ SO(3)`.

## Main declarations

* `Papers.arxiv_2002_12813.jordanProd`, `Papers.arxiv_2002_12813.symAlg_mul_eq_jordanProd`,
  `Papers.arxiv_2002_12813.jordanProd_jordan_identity`: commutative, non-associative Jordan
  product `{u, v} = (1 / 2) • (u * v + v * u)` on `ℍ[ℝ]`, closed on `Quaternion.lipschitzSubring ℝ`
  and identified with `ℍ[ℝ]ˢʸᵐ`.
* `Papers.arxiv_2002_12813.jordanRatio`: noncommutative Jordan ratio `{u : v} = {u, star v}`
  satisfying `{u : v} = normSq v • {u, v⁻¹}` for `v ≠ 0`, bilinearity/distributivity, and
  `star (jordanRatio u v) = jordanRatio (star u) (star v)`.
* `Papers.arxiv_2002_12813.toComplexMatrix_embedding_and_compact`,
  `Papers.arxiv_2002_12813.specialUnitaryToSL2C`, `Papers.arxiv_2002_12813.unitaryToSL2C`:
  injective embedding `ℍ[ℝ] ↪ M₂(ℂ)` with determinant `normSq`, compactness of `unitary ℍ[ℝ]` and
  `SU(2)`, and injective embeddings `SU(2) →* SL₂(ℂ)` and `unitary ℍ[ℝ] →* SL₂(ℂ)`.
* `Papers.arxiv_2002_12813.isCompact_unitary_quat`, `isCompact_unitarySubgroup_quat`,
  `isCompact_subgroup_le_unitarySubgroup`, `maximal_isCompact_unitarySubgroup`:
  `unitarySubgroup ℍ[ℝ]ˣ` (isomorphic to `SU(2)`) is the maximal compact subgroup of `ℍ[ℝ]ˣ`.
* `Papers.arxiv_2002_12813.toSO3Hom_surjective`, `ker_toSO3Hom_eq_center`,
  `unitaryQuotientCenterEquivSO3`, `su2QuotientCenterEquivSO3`: surjectivity of the double cover
  `unitary ℍ[ℝ] →* SO(3)` and canonical isomorphisms `unitary ℍ[ℝ] ⧸ center ≃* SO(3)` and
  `SU(2) ⧸ center ≃* SO(3)` (via `TauCeti.SU2.quotientKerToSO3`).

## Source correspondence

Formalizes `main.tex` (`arXiv:2002.12813v1`):
* §3.2.2 (lines 320–341): `jordanProd`, `jordanProd_comm`, `jordanProd_basis_table`,
  `not_assoc_jordanProd`, `jordanProd_mem_lipschitzSubring`, `jordanRatio`,
  `jordanProd_inv_eq_normSq_inv_smul_jordanRatio`, `jordanRatio_add_left`,
  `jordanRatio_add_right`, `star_jordanRatio`.
* §3.2 Remark (lines 343–356): `toComplexMatrix_embedding_and_compact`, `specialUnitaryToSL2C`,
  `unitaryToSL2C`, `maximal_isCompact_unitarySubgroup`, `toSO3Hom_surjective`,
  `unitaryQuotientCenterEquivSO3`, `su2QuotientCenterEquivSO3`.

## Formalization Notes

* §3.2.2 (line 332): the display `{u, v^*} = |v|^{-2} {u, v^{-1}}` carries a sign typo in the
  exponent on `|v|`; since `v^{-1} = |v|^{-2} v^*`, the exact identity is
  `{u, v^{-1}} = |v|^{-2} {u : v}` (or `{u : v} = |v|^2 {u, v^{-1}}` for `v ≠ 0`).
* §3.2.2 (line 336): the display `{u + u' : v} = {u : v} + {u : v'}` has a typographical prime on
  the second `v` instead of `u`; left distributivity `{u + u' : v} = {u : v} + {u' : v}` is
  formalized as `jordanRatio_add_left`.
-/

public section

namespace Papers.arxiv_2002_12813

open scoped Matrix Quaternion

/-! ### 1. Commutative Jordan product and noncommutative Jordan ratio -/

/-- The Jordan algebra product `{u, v} = (1 / 2) • (u * v + v * u)` on `ℍ[ℝ]`. -/
noncomputable def jordanProd (u v : ℍ[ℝ]) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • (u * v + v * u)

theorem jordanProd_def (u v : ℍ[ℝ]) :
    jordanProd u v = (1 / 2 : ℝ) • (u * v + v * u) :=
  (rfl)

/-- Coordinate expansion of the Jordan product `{u, v}`: the `i, j, k` cross-product terms cancel,
leaving integer bilinear combinations of the coordinates of `u` and `v`. -/
theorem jordanProd_mk (u v : ℍ[ℝ]) :
    jordanProd u v =
      ⟨u.re * v.re - u.imI * v.imI - u.imJ * v.imJ - u.imK * v.imK,
        u.re * v.imI + v.re * u.imI,
        u.re * v.imJ + v.re * u.imJ,
        u.re * v.imK + v.re * u.imK⟩ := by
  ext <;> simp [jordanProd] <;> ring

/-- The Jordan product is commutative: `{u, v} = {v, u}`. -/
theorem jordanProd_comm (u v : ℍ[ℝ]) : jordanProd u v = jordanProd v u := by
  rw [jordanProd_def, jordanProd_def, add_comm]

@[simp]
theorem jordanProd_zero_left (v : ℍ[ℝ]) : jordanProd 0 v = 0 := by
  simp [jordanProd]

@[simp]
theorem jordanProd_zero_right (u : ℍ[ℝ]) : jordanProd u 0 = 0 := by
  simp [jordanProd]

@[simp]
theorem jordanProd_add_left (u₁ u₂ v : ℍ[ℝ]) :
    jordanProd (u₁ + u₂) v = jordanProd u₁ v + jordanProd u₂ v := by
  ext <;> simp [jordanProd_mk] <;> ring

@[simp]
theorem jordanProd_add_right (u v₁ v₂ : ℍ[ℝ]) :
    jordanProd u (v₁ + v₂) = jordanProd u v₁ + jordanProd u v₂ := by
  ext <;> simp [jordanProd_mk] <;> ring

@[simp]
theorem jordanProd_neg_left (u v : ℍ[ℝ]) : jordanProd (-u) v = -jordanProd u v := by
  ext <;> simp [jordanProd_mk] <;> ring

@[simp]
theorem jordanProd_neg_right (u v : ℍ[ℝ]) : jordanProd u (-v) = -jordanProd u v := by
  ext <;> simp [jordanProd_mk] <;> ring

@[simp]
theorem jordanProd_sub_left (u₁ u₂ v : ℍ[ℝ]) :
    jordanProd (u₁ - u₂) v = jordanProd u₁ v - jordanProd u₂ v := by
  rw [sub_eq_add_neg, jordanProd_add_left, jordanProd_neg_left, ← sub_eq_add_neg]

@[simp]
theorem jordanProd_sub_right (u v₁ v₂ : ℍ[ℝ]) :
    jordanProd u (v₁ - v₂) = jordanProd u v₁ - jordanProd u v₂ := by
  rw [sub_eq_add_neg, jordanProd_add_right, jordanProd_neg_right, ← sub_eq_add_neg]

@[simp]
theorem jordanProd_smul_left (r : ℝ) (u v : ℍ[ℝ]) :
    jordanProd (r • u) v = r • jordanProd u v := by
  ext <;> simp [jordanProd_mk] <;> ring

@[simp]
theorem jordanProd_smul_right (r : ℝ) (u v : ℍ[ℝ]) :
    jordanProd u (r • v) = r • jordanProd u v := by
  ext <;> simp [jordanProd_mk] <;> ring

@[simp]
theorem star_jordanProd (u v : ℍ[ℝ]) :
    star (jordanProd u v) = jordanProd (star u) (star v) := by
  ext <;> simp [jordanProd_mk] <;> ring

@[simp]
theorem jordanProd_one_left (v : ℍ[ℝ]) : jordanProd 1 v = v := by
  ext <;> simp [jordanProd_mk]

@[simp]
theorem jordanProd_one_right (u : ℍ[ℝ]) : jordanProd u 1 = u := by
  ext <;> simp [jordanProd_mk]

/-- Basis evaluations of the Jordan product:
`{1, 1} = 1`, `{i, i} = {j, j} = {k, k} = -1`, and `{i, j} = {j, k} = {k, i} = 0`. -/
theorem jordanProd_basis_table :
    jordanProd 1 1 = 1 ∧
      jordanProd (Quaternion.basisI ℝ) (Quaternion.basisI ℝ) = -1 ∧
      jordanProd (Quaternion.basisJ ℝ) (Quaternion.basisJ ℝ) = -1 ∧
      jordanProd (Quaternion.basisK ℝ) (Quaternion.basisK ℝ) = -1 ∧
      jordanProd (Quaternion.basisI ℝ) (Quaternion.basisJ ℝ) = 0 ∧
      jordanProd (Quaternion.basisJ ℝ) (Quaternion.basisK ℝ) = 0 ∧
      jordanProd (Quaternion.basisK ℝ) (Quaternion.basisI ℝ) = 0 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [jordanProd_mk])

/-- The Jordan product is non-associative on Lipschitz quaternions:
`{{i, i}, j} = -j ≠ 0 = {i, {i, j}}`. -/
theorem not_assoc_jordanProd :
    jordanProd (jordanProd (Quaternion.basisI ℝ) (Quaternion.basisI ℝ)) (Quaternion.basisJ ℝ) ≠
      jordanProd (Quaternion.basisI ℝ)
        (jordanProd (Quaternion.basisI ℝ) (Quaternion.basisJ ℝ)) := by
  obtain ⟨_, hii, _, _, hij, _, _⟩ := jordanProd_basis_table
  rw [hii, hij, jordanProd_neg_left, jordanProd_one_left, jordanProd_zero_right]
  intro h
  have hJ := congrArg QuaternionAlgebra.imJ h
  simp only [QuaternionAlgebra.imJ_neg, Quaternion.imJ_basisJ, Quaternion.imJ_zero] at hJ
  linarith

/-- The Lipschitz quaternion subring `Quaternion.lipschitzSubring ℝ` is closed under `jordanProd`.
-/
theorem jordanProd_mem_lipschitzSubring {u v : ℍ[ℝ]}
    (hu : u ∈ Quaternion.lipschitzSubring ℝ) (hv : v ∈ Quaternion.lipschitzSubring ℝ) :
    jordanProd u v ∈ Quaternion.lipschitzSubring ℝ := by
  obtain ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩⟩ :=
    (mem_lipschitzSubring_real_iff_coords u).mp hu
  obtain ⟨⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩⟩ :=
    (mem_lipschitzSubring_real_iff_coords v).mp hv
  rw [mem_lipschitzSubring_real_iff_coords, jordanProd_mk]
  refine ⟨⟨u₀ * v₀ - u₁ * v₁ - u₂ * v₂ - u₃ * v₃, ?_⟩,
    ⟨u₀ * v₁ + v₀ * u₁, ?_⟩, ⟨u₀ * v₂ + v₀ * u₂, ?_⟩, ⟨u₀ * v₃ + v₀ * u₃, ?_⟩⟩ <;>
    simp [hu₀, hu₁, hu₂, hu₃, hv₀, hv₁, hv₂, hv₃]

/-- Local `Invertible (2 : ℍ[ℝ])` instance for `SymAlg ℍ[ℝ]` multiplication. -/
noncomputable local instance instInvertibleTwoQuat : Invertible (2 : ℍ[ℝ]) :=
  ⟨((1 / 2 : ℝ) : ℍ[ℝ]),
    by change algebraMap ℝ ℍ[ℝ] (1 / 2) * algebraMap ℝ ℍ[ℝ] 2 = algebraMap ℝ ℍ[ℝ] 1
       rw [← map_mul, one_div_mul_cancel (by norm_num), map_one],
    by change algebraMap ℝ ℍ[ℝ] 2 * algebraMap ℝ ℍ[ℝ] (1 / 2) = algebraMap ℝ ℍ[ℝ] 1
       rw [← map_mul, mul_one_div_cancel (by norm_num), map_one]⟩

/-- Under Mathlib's symmetrized Jordan algebra `ℍ[ℝ]ˢʸᵐ` (`SymAlg ℍ[ℝ]`), `jordanProd` agrees
with multiplication on `ℍ[ℝ]ˢʸᵐ`. -/
theorem symAlg_mul_eq_jordanProd (u v : ℍ[ℝ]) :
    SymAlg.unsym (SymAlg.sym u * SymAlg.sym v) = jordanProd u v := by
  rw [SymAlg.unsym_mul, SymAlg.unsym_sym, SymAlg.unsym_sym, jordanProd_def]
  exact (Algebra.smul_def (1 / 2 : ℝ) (u * v + v * u)).symm

/-- Jordan identity `{{u, v}, {u, u}} = {u, {v, {u, u}}}` for `jordanProd`, inherited from
`IsCommJordan ℍ[ℝ]ˢʸᵐ`. -/
theorem jordanProd_jordan_identity (u v : ℍ[ℝ]) :
    jordanProd (jordanProd u v) (jordanProd u u) =
      jordanProd u (jordanProd v (jordanProd u u)) := by
  have hmul : ∀ a b : ℍ[ℝ]ˢʸᵐ,
      SymAlg.unsym (a * b) = jordanProd (SymAlg.unsym a) (SymAlg.unsym b) := fun a b ↦ by
    rw [SymAlg.unsym_mul, jordanProd_def]
    exact (Algebra.smul_def (1 / 2 : ℝ)
      (SymAlg.unsym a * SymAlg.unsym b + SymAlg.unsym b * SymAlg.unsym a)).symm
  have h := congrArg SymAlg.unsym (IsCommJordan.lmul_comm_rmul_rmul (SymAlg.sym u) (SymAlg.sym v))
  rwa [hmul, hmul, hmul, hmul, hmul, hmul, SymAlg.unsym_sym, SymAlg.unsym_sym] at h

/-- The noncommutative Jordan ratio `{u : v} = {u, v^*}` on `ℍ[ℝ]`. -/
noncomputable def jordanRatio (u v : ℍ[ℝ]) : ℍ[ℝ] :=
  jordanProd u (star v)

theorem jordanRatio_def (u v : ℍ[ℝ]) : jordanRatio u v = jordanProd u (star v) :=
  (rfl)

/-- For every `v : ℍ[ℝ]`, `{u, v⁻¹} = (normSq v)⁻¹ • {u : v}`. -/
theorem jordanProd_inv_eq_normSq_inv_smul_jordanRatio (u v : ℍ[ℝ]) :
    jordanProd u v⁻¹ = (Quaternion.normSq v)⁻¹ • jordanRatio u v := by
  rw [inv_eq_normSq_inv_smul_star, jordanProd_smul_right, ← jordanRatio_def]

/-- Exact scalar relation between `jordanRatio u v` and `jordanProd u v⁻¹` for `v ≠ 0`:
`{u : v} = normSq v • {u, v⁻¹}`. -/
theorem jordanRatio_eq_normSq_smul_jordanProd_inv (u : ℍ[ℝ]) {v : ℍ[ℝ]} (hv : v ≠ 0) :
    jordanRatio u v = Quaternion.normSq v • jordanProd u v⁻¹ := by
  have hpos : Quaternion.normSq v ≠ 0 :=
    ((normSq_pos_iff_ne_zero v).2.2.mpr hv).ne'
  rw [jordanProd_inv_eq_normSq_inv_smul_jordanRatio, smul_smul, mul_inv_cancel₀ hpos, one_smul]

/-- Left distributivity of the Jordan ratio: `{u + u' : v} = {u : v} + {u' : v}`. -/
@[simp]
theorem jordanRatio_add_left (u u' v : ℍ[ℝ]) :
    jordanRatio (u + u') v = jordanRatio u v + jordanRatio u' v :=
  jordanProd_add_left u u' (star v)

/-- Right distributivity of the Jordan ratio: `{u : v + v'} = {u : v} + {u : v'}`. -/
@[simp]
theorem jordanRatio_add_right (u v v' : ℍ[ℝ]) :
    jordanRatio u (v + v') = jordanRatio u v + jordanRatio u v' := by
  rw [jordanRatio_def, star_add, jordanProd_add_right]
  rfl

@[simp]
theorem jordanRatio_zero_left (v : ℍ[ℝ]) : jordanRatio 0 v = 0 :=
  jordanProd_zero_left (star v)

@[simp]
theorem jordanRatio_zero_right (u : ℍ[ℝ]) : jordanRatio u 0 = 0 := by
  rw [jordanRatio_def, star_zero, jordanProd_zero_right]

@[simp]
theorem jordanRatio_neg_left (u v : ℍ[ℝ]) : jordanRatio (-u) v = -jordanRatio u v :=
  jordanProd_neg_left u (star v)

@[simp]
theorem jordanRatio_neg_right (u v : ℍ[ℝ]) : jordanRatio u (-v) = -jordanRatio u v := by
  rw [jordanRatio_def, star_neg, jordanProd_neg_right]
  rfl

@[simp]
theorem jordanRatio_sub_left (u u' v : ℍ[ℝ]) :
    jordanRatio (u - u') v = jordanRatio u v - jordanRatio u' v :=
  jordanProd_sub_left u u' (star v)

@[simp]
theorem jordanRatio_sub_right (u v v' : ℍ[ℝ]) :
    jordanRatio u (v - v') = jordanRatio u v - jordanRatio u v' := by
  rw [jordanRatio_def, star_sub, jordanProd_sub_right]
  rfl

@[simp]
theorem jordanRatio_smul_left (r : ℝ) (u v : ℍ[ℝ]) :
    jordanRatio (r • u) v = r • jordanRatio u v :=
  jordanProd_smul_left r u (star v)

@[simp]
theorem jordanRatio_smul_right (r : ℝ) (u v : ℍ[ℝ]) :
    jordanRatio u (r • v) = r • jordanRatio u v := by
  ext <;> simp [jordanRatio, jordanProd_mk] <;> ring

/-- Conjugation compatibility of the Jordan ratio: `{u : v}^* = {u^* : v^*}`. -/
@[simp]
theorem star_jordanRatio (u v : ℍ[ℝ]) :
    star (jordanRatio u v) = jordanRatio (star u) (star v) := by
  rw [jordanRatio_def, jordanRatio_def, star_jordanProd, star_star]

/-- The Jordan ratio is non-commutative: `{1 : i} = -i ≠ i = {i : 1}`. -/
theorem not_comm_jordanRatio :
    jordanRatio 1 (Quaternion.basisI ℝ) ≠ jordanRatio (Quaternion.basisI ℝ) 1 := by
  rw [jordanRatio_def, jordanRatio_def, Quaternion.star_basisI, star_one, jordanProd_neg_right,
    jordanProd_one_left, jordanProd_one_right]
  intro h
  have hI := congrArg QuaternionAlgebra.imI h
  simp only [QuaternionAlgebra.imI_neg, Quaternion.imI_basisI] at hI
  linarith

/-- The Lipschitz quaternion subring `Quaternion.lipschitzSubring ℝ` is closed under `jordanRatio`.
-/
theorem jordanRatio_mem_lipschitzSubring {u v : ℍ[ℝ]}
    (hu : u ∈ Quaternion.lipschitzSubring ℝ) (hv : v ∈ Quaternion.lipschitzSubring ℝ) :
    jordanRatio u v ∈ Quaternion.lipschitzSubring ℝ :=
  jordanProd_mem_lipschitzSubring hu (Quaternion.star_mem_lipschitzSubring hv)

/-! ### 2. `S³ ≅ SU(2) ≤ SL₂(ℂ)`, maximal compactness in `ℍˣ`, and `SU(2) / {±1} ≅ SO(3)` -/

/-- The unit quaternion sphere `unitary ℍ[ℝ]` (`S³`) is a compact subset of `ℍ[ℝ]`. -/
theorem isCompact_unitary_quat : IsCompact (unitary ℍ[ℝ] : Set ℍ[ℝ]) := by
  have hset : (unitary ℍ[ℝ] : Set ℍ[ℝ]) = Metric.sphere (0 : ℍ[ℝ]) 1 :=
    Set.ext Quaternion.mem_unitary_iff_mem_sphere_zero_one
  rw [hset]
  exact isCompact_sphere (0 : ℍ[ℝ]) 1

/-- The unitary subgroup `unitarySubgroup ℍ[ℝ]ˣ` (`≅ unitary ℍ[ℝ] ≅ SU(2)`) is compact in `ℍ[ℝ]ˣ`.
-/
theorem isCompact_unitarySubgroup_quat :
    IsCompact ((unitarySubgroup ℍ[ℝ]ˣ : Subgroup ℍ[ℝ]ˣ) : Set ℍ[ℝ]ˣ) :=
  (TauCeti.isCompact_unitarySubgroup_units_iff (M := ℍ[ℝ])).mpr isCompact_unitary_quat

/-- Every compact subgroup `K ≤ ℍ[ℝ]ˣ` is contained in `unitarySubgroup ℍ[ℝ]ˣ`. -/
theorem isCompact_subgroup_le_unitarySubgroup (K : Subgroup ℍ[ℝ]ˣ)
    (hK : IsCompact (K : Set ℍ[ℝ]ˣ)) : K ≤ unitarySubgroup ℍ[ℝ]ˣ := by
  intro u hu
  have hcont : Continuous fun x : ℍ[ℝ]ˣ ↦ Quaternion.normSq (x : ℍ[ℝ]) :=
    Quaternion.continuous_normSq.comp Units.continuous_val
  obtain ⟨B, hB⟩ := (hK.image hcont).bddAbove
  have hpow_le : ∀ (x : ℍ[ℝ]ˣ), x ∈ K → ∀ n : ℕ,
      (Quaternion.normSq (x : ℍ[ℝ])) ^ n ≤ B := fun x hx n ↦ by
    have hmem : x ^ n ∈ K := pow_mem hx n
    have hxn := hB ⟨x ^ n, hmem, rfl⟩
    simpa [Units.val_pow_eq_pow_val, map_pow] using hxn
  have hle1 : ∀ x ∈ K, Quaternion.normSq (x : ℍ[ℝ]) ≤ 1 := fun x hx ↦ by
    by_contra! hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hgt
    exact absurd (hpow_le x hx n) (not_le.mpr hn)
  have hns_pos : 0 < Quaternion.normSq (u : ℍ[ℝ]) :=
    (normSq_pos_iff_ne_zero (u : ℍ[ℝ])).2.2.mpr u.ne_zero
  have hinv_le1 : (Quaternion.normSq (u : ℍ[ℝ]))⁻¹ ≤ 1 := by
    have h := hle1 u⁻¹ (inv_mem hu)
    simpa [Units.val_inv_eq_inv_val, map_inv₀] using h
  have hns_eq : Quaternion.normSq (u : ℍ[ℝ]) = 1 :=
    le_antisymm (hle1 u hu) ((inv_le_one_iff₀.mp hinv_le1).resolve_left hns_pos.not_ge)
  exact TauCeti.mem_unitary_units_iff.mpr ((Quaternion.mem_unitary_iff_normSq_eq_one _).mpr hns_eq)

/-- The unit quaternion subgroup `unitarySubgroup ℍ[ℝ]ˣ` (`≃* unitary ℍ[ℝ] ≃* SU(2)`) is the
unique maximal compact subgroup of `ℍ[ℝ]ˣ`. -/
theorem maximal_isCompact_unitarySubgroup :
    Maximal (fun K : Subgroup ℍ[ℝ]ˣ ↦ IsCompact (K : Set ℍ[ℝ]ˣ)) (unitarySubgroup ℍ[ℝ]ˣ) :=
  ⟨isCompact_unitarySubgroup_quat, fun K hK _ ↦ isCompact_subgroup_le_unitarySubgroup K hK⟩

/-- Canonical group isomorphism `unitarySubgroup ℍ[ℝ]ˣ ≃* SU(2)`. -/
noncomputable def unitarySubgroupQuatEquivSU2 :
    unitarySubgroup ℍ[ℝ]ˣ ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  unitarySubgroupUnitsEquiv.trans Quaternion.unitaryEquivSpecialUnitaryGroup

/-- `Quaternion.toComplexMatrix` embeds `ℍ[ℝ]` injectively into `M₂(ℂ)` with determinant equal
to `Quaternion.normSq`, identifying `unitary ℍ[ℝ]` with the compact group `SU(2)`. -/
theorem toComplexMatrix_embedding_and_compact :
    Function.Injective Quaternion.toComplexMatrix ∧
      (∀ q : ℍ[ℝ], (Quaternion.toComplexMatrix q).det = ((Quaternion.normSq q : ℝ) : ℂ)) ∧
      (∀ q : unitary ℍ[ℝ],
        (Quaternion.unitaryEquivSpecialUnitaryGroup q : Matrix (Fin 2) (Fin 2) ℂ) =
          Quaternion.toComplexMatrix (q : ℍ[ℝ])) ∧
      IsCompact (unitary ℍ[ℝ] : Set ℍ[ℝ]) ∧
      CompactSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  ⟨Quaternion.toComplexMatrix_injective, Quaternion.det_toComplexMatrix,
    Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, isCompact_unitary_quat,
    isCompact_iff_compactSpace.mp TauCeti.Matrix.isCompact_specialUnitaryGroup⟩

/-- Canonical injective group embedding `SU(2) →* SL₂(ℂ)`. -/
def specialUnitaryToSL2C :
    Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun U := ⟨U.1, (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem specialUnitaryToSL2C_injective : Function.Injective specialUnitaryToSL2C :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ M.1) h)

/-- Canonical injective group embedding `unitary ℍ[ℝ] →* SL₂(ℂ)` identifying `S³ ≅ SU(2)` with a
subgroup of `SL₂(ℂ)`. -/
noncomputable def unitaryToSL2C :
    unitary ℍ[ℝ] →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  specialUnitaryToSL2C.comp Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom

theorem unitaryToSL2C_injective : Function.Injective unitaryToSL2C :=
  specialUnitaryToSL2C_injective.comp Quaternion.unitaryEquivSpecialUnitaryGroup.injective

@[simp]
theorem coe_unitaryToSL2C (q : unitary ℍ[ℝ]) :
    (unitaryToSL2C q : Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toComplexMatrix (q : ℍ[ℝ]) :=
  Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply q

private def pauliFrameMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, -1; 0, -1, 0; -1, 0, 0]

private theorem pauliFrameMat_mem_specialOrthogonalGroup :
    pauliFrameMat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliFrameMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [pauliFrameMat, Matrix.det_fin_three]

private def pauliFrameSO3 : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨pauliFrameMat, pauliFrameMat_mem_specialOrthogonalGroup⟩

private theorem pauli_eq_I_smul_toComplexMatrix (x : Fin 3 → ℝ) :
    TauCeti.pauli x = Complex.I • Quaternion.toComplexMatrix
      (Quaternion.pureOfVec (pauliFrameMat *ᵥ x)) := by
  rw [Quaternion.pureOfVec_def, Quaternion.toComplexMatrix_apply, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliFrameMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem pauliFrameMat_mul_self : pauliFrameMat * pauliFrameMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliFrameMat, Matrix.mul_apply, Fin.sum_univ_three]

private theorem pauliFrameSO3_inv : pauliFrameSO3⁻¹ = pauliFrameSO3 :=
  inv_eq_of_mul_eq_one_left (Subtype.ext pauliFrameMat_mul_self)

private theorem toSO3Hom_eq_conj_pauliFrame (q : unitary ℍ[ℝ]) :
    Quaternion.toSO3Hom q =
      pauliFrameSO3 * TauCeti.SU2.toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup q) *
        pauliFrameSO3⁻¹ := by
  have hconj : pauliFrameSO3⁻¹ * Quaternion.toSO3Hom q * pauliFrameSO3 =
      TauCeti.SU2.toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup q) := by
    apply Subtype.ext
    refine Matrix.ext_iff_mulVec.mpr fun x ↦ TauCeti.pauli_injective ?_
    have hmul : ((pauliFrameSO3⁻¹ * Quaternion.toSO3Hom q * pauliFrameSO3 :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x =
        pauliFrameMat *ᵥ (Quaternion.rotMatrix (q : ℍ[ℝ]) *ᵥ (pauliFrameMat *ᵥ x)) := by
      rw [pauliFrameSO3_inv, Submonoid.coe_mul, Submonoid.coe_mul, Quaternion.toSO3Hom_val]
      simp only [pauliFrameSO3, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [hmul, pauli_eq_I_smul_toComplexMatrix, Matrix.mulVec_mulVec, pauliFrameMat_mul_self,
      Matrix.one_mulVec, Quaternion.pureOfVec_rotMatrix_mulVec, map_mul, map_mul, map_star,
      ← Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply q]
    let U := Quaternion.unitaryEquivSpecialUnitaryGroup q
    let V : Matrix.unitaryGroup (Fin 2) ℂ :=
      Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup U
    have hpauli := TauCeti.pauli_pauliRotation_mulVec V x
    rw [← TauCeti.SU2.coe_toSO3 U] at hpauli
    rw [hpauli, pauli_eq_I_smul_toComplexMatrix]
    change _ = (U : Matrix (Fin 2) (Fin 2) ℂ) *
      (Complex.I • Quaternion.toComplexMatrix (Quaternion.pureOfVec (pauliFrameMat *ᵥ x))) *
      star (U : Matrix (Fin 2) (Fin 2) ℂ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [← hconj]
  group

/-- Euler's rotation theorem / surjectivity of the quaternionic double cover:
`Quaternion.toSO3Hom : unitary ℍ[ℝ] →* SO(3)` is surjective (derived from
`TauCeti.SU2.toSO3_surjective`). -/
theorem toSO3Hom_surjective : Function.Surjective Quaternion.toSO3Hom := by
  intro R
  obtain ⟨U, hU⟩ := TauCeti.SU2.toSO3_surjective (pauliFrameSO3⁻¹ * R * pauliFrameSO3)
  refine ⟨Quaternion.unitaryEquivSpecialUnitaryGroup.symm U, ?_⟩
  rw [toSO3Hom_eq_conj_pauliFrame, MulEquiv.apply_symm_apply, hU]
  group

/-- The kernel `{±1}` of `Quaternion.toSO3Hom : unitary ℍ[ℝ] →* SO(3)` equals the center of
`unitary ℍ[ℝ]`. -/
theorem ker_toSO3Hom_eq_center :
    Quaternion.toSO3Hom.ker = Subgroup.center (unitary ℍ[ℝ]) := by
  let uI : unitary ℍ[ℝ] :=
    ⟨Quaternion.basisI ℝ,
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr Quaternion.normSq_basisI⟩
  ext q
  rw [Quaternion.mem_ker_toSO3Hom_iff, Subgroup.mem_center_iff]
  constructor
  · rintro (rfl | rfl) u
    · simp
    · apply Subtype.ext; simp
  · intro hcenter
    have hi := congrArg Subtype.val (hcenter uI)
    have hj := congrArg Subtype.val (hcenter Quaternion.jUnitary)
    change Quaternion.basisI ℝ * q.1 = q.1 * Quaternion.basisI ℝ at hi
    change (Quaternion.jUnitary : ℍ[ℝ]) * q.1 = q.1 * (Quaternion.jUnitary : ℍ[ℝ]) at hj
    have hK := congrArg QuaternionAlgebra.imK hi
    have hI := congrArg QuaternionAlgebra.imI hj
    have hJ := congrArg QuaternionAlgebra.imJ hi
    have hK2 := congrArg QuaternionAlgebra.imK hj
    simp only [Quaternion.imK_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.re_basisI,
      Quaternion.imI_basisI, Quaternion.imJ_basisI, Quaternion.imK_basisI,
      Quaternion.re_jUnitary, Quaternion.imI_jUnitary, Quaternion.imJ_jUnitary,
      Quaternion.imK_jUnitary] at hK hI hJ hK2
    have himJ : q.1.imJ = 0 := by linarith
    have himK : q.1.imK = 0 := by linarith
    have himI : q.1.imI = 0 := by linarith
    have hre2 : q.1.re ^ 2 = 1 := by
      have hn := (Quaternion.mem_unitary_iff_normSq_eq_one q.1).mp q.2
      rw [Quaternion.normSq_def', himI, himJ, himK] at hn
      linarith
    rcases sq_eq_one_iff.mp hre2 with h1 | hm1
    · left; exact Subtype.ext (by ext <;> simp [h1, himI, himJ, himK])
    · right; exact Subtype.ext (by ext <;> simp [Unitary.coe_neg, hm1, himI, himJ, himK])

/-- Canonical group isomorphism `unitary ℍ[ℝ] ⧸ center (unitary ℍ[ℝ]) ≃* SO(3)`. -/
noncomputable def unitaryQuotientCenterEquivSO3 :
    unitary ℍ[ℝ] ⧸ Subgroup.center (unitary ℍ[ℝ]) ≃* Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (QuotientGroup.quotientMulEquivOfEq ker_toSO3Hom_eq_center.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective Quaternion.toSO3Hom toSO3Hom_surjective)

@[simp]
theorem unitaryQuotientCenterEquivSO3_mk (q : unitary ℍ[ℝ]) :
    unitaryQuotientCenterEquivSO3 (QuotientGroup.mk q) = Quaternion.toSO3Hom q :=
  (rfl)

/-- Canonical group isomorphism `SU(2) ⧸ center (SU(2)) ≃* SO(3)`, built directly from
`TauCeti.SU2.quotientKerToSO3` and `TauCeti.SU2.ker_toSO3`. -/
noncomputable def su2QuotientCenterEquivSO3 :
    Matrix.specialUnitaryGroup (Fin 2) ℂ ⧸
      Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) ≃*
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (QuotientGroup.quotientMulEquivOfEq TauCeti.SU2.ker_toSO3.symm).trans
    TauCeti.SU2.quotientKerToSO3.toMulEquiv

@[simp]
theorem su2QuotientCenterEquivSO3_mk (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    su2QuotientCenterEquivSO3 (QuotientGroup.mk g) = TauCeti.SU2.toSO3 g :=
  TauCeti.SU2.quotientKerToSO3_mk g

end Papers.arxiv_2002_12813
