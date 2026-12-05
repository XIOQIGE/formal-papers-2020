module

public import Papers.arxiv_2002_12813.PolyhedralAutomorphisms

/-!
# The Valence Map, the Canonical Formula Calculation, and `Aut(Q)` Equivariance

This module formalizes the valence map `Φ_x(a) = 2⁻¹/² (x - a)` on `ℍ[ℝ]` and on the Lipschitz unit
group `Q = binaryDihedralUnitarySubgroup 2`, its surjectivity onto the `24` special elements
`2·O \ 2·T` of the binary octahedral group `2·O`, the Jordan ratio expansion and verification of
Proposition 1.2 on `(1, i, j, k)` (on `ℍ[ℝ]` and bundled in `2·O`), the classification of fixed-`λ`
solutions at `x = 1`, and the `Aut(Q)`-equivariance reconciling the cyclic `C₃ ⊂ Σ₃ ⊂ Aut(Q)`
variants `(1, i, j, k)`, `(1, j, k, i)`, `(1, k, i, j)` fixing `x = 1`.

## Main declarations

* `Papers.arxiv_2002_12813.valence`, `normSq_valence`,
  `valence_mem_unitary_iff_re_jordanRatio_eq_zero`, `valence_mem_unitary_iff`, `valenceUnitary`,
  `isSpecialBinaryOctahedral_valenceUnitary`, `valenceOct`,
  `isSpecialBinaryOctahedral_iff_exists_valenceUnitary`: `Φ_x(a) = 2⁻¹/² (x - a)`, the exact unit
  criterion `a ≠ x ∧ a ≠ -x` (`(jordanRatio x a).re = 0`), and surjectivity onto all `24` special
  elements of `2·O`.
* `Papers.arxiv_2002_12813.jordanRatio_valence`, `lambdaMap_jordanProd`, `lambdaMap_jordanRatio`,
  `jordanRatio_valence_lambdaMap`, `jordanRatio_valence_one_i_j_k`,
  `jordanRatio_valence_one_k_inv_i_j`, `lambdaMap_basisJ_sub_basisK`, `canonicalFormula_basis`,
  `canonicalFormula_basis_oct`: §4.1 Jordan ratio identities and Proposition 1.2 on `(1, i, j, k)`.
* `Papers.arxiv_2002_12813.CanonicalFormulaHolds`, `canonicalFormulaHolds_lambdaMap_basis`,
  `canonicalFormulaHolds_lambdaMap_negOneQ_pow`, `canonicalFormulaHolds_lambdaMap_one_iff`,
  `not_canonicalFormulaHolds_lambdaMap_cyclic`: solution predicate, central sign invariance, and
  exact fixed-`λ` classification at `x = 1`.
* `Papers.arxiv_2002_12813.mulAutQToUnitary_valenceUnitary`, `mulAutQBinaryOct_valenceOct`,
  `conjLambdaMap`, `conjLambdaAntiEquivBinaryOct`, `canonicalFormulaHolds_conj_mulAutQ_iff`,
  `canonicalFormulaHolds_mulAutQ_orbit`, `canonicalFormulaHolds_c3ActionQ`,
  `canonicalFormulaHolds_cyclic_variants`: §4.2.1 `Aut(Q)`-equivariance and `C₃` cyclic variants.

## Source correspondence

Formalizes `main.tex` (`arXiv:2002.12813v1`):
* §1.2 (lines 91–107) & §3.4.2 (lines 468–475): `valence`, `valenceUnitary`, `valenceOct`,
  `isSpecialBinaryOctahedral_iff_exists_valenceUnitary`, `canonicalFormula_basis`,
  `canonicalFormula_basis_oct`.
* §4.1 (lines 519–553): `jordanRatio_valence`, `lambdaMap_jordanRatio`,
  `jordanRatio_valence_one_i_j_k`, `jordanRatio_valence_one_k_inv_i_j`,
  `lambdaMap_basisJ_sub_basisK`.
* §4.2.1 (lines 557–566): `CanonicalFormulaHolds`, `canonicalFormulaHolds_lambdaMap_one_iff`,
  `conjLambdaMap`, `conjLambdaAntiEquivBinaryOct`, `canonicalFormulaHolds_mulAutQ_orbit`,
  `canonicalFormulaHolds_cyclic_variants`.

## Formalization Notes

* §1.2 (lines 91–102): for `x, a ∈ Q`, `Φ_x(a) ∈ 2·O` holds iff `a ≠ x ∧ a ≠ -x`
  (`valence_mem_unitary_iff`), which is satisfied by all four pairs on `(1, i, j, k)`.
* §4.1 (lines 536–547): under `{u : v} = {u, v^*}`, `{1 : q} = -q` for `q ∈ {i, j, k}`, negating
  both intermediate ratios to `-(1 / 2) • (j - k)` and `(1 / 2) • (i + j)` while leaving
  Proposition 1.2 invariant by `ℝ`-linearity of `λ`.
-/

public section

namespace Papers.arxiv_2002_12813

open scoped Quaternion

/-! ### 1. The valence map `Φ_x(a) = 2⁻¹/² (x - a)` and the `24` special elements of `2·O` -/

/-- The valence map `Φ_x(a) = 2⁻¹/² (x - a)` on real Hamilton quaternions `ℍ[ℝ]`. -/
noncomputable def valence (x a : ℍ[ℝ]) : ℍ[ℝ] := (Real.sqrt 2)⁻¹ • (x - a)

theorem valence_def (x a : ℍ[ℝ]) : valence x a = (Real.sqrt 2)⁻¹ • (x - a) := (rfl)

@[simp] theorem valence_self (x : ℍ[ℝ]) : valence x x = 0 := by
  rw [valence_def, sub_self, smul_zero]

@[simp] theorem valence_neg_both (x a : ℍ[ℝ]) : valence (-x) (-a) = -valence x a := by
  rw [valence_def, valence_def, ← smul_neg, neg_sub_neg, neg_sub]

theorem valence_swap (x a : ℍ[ℝ]) : valence a x = -valence x a := by
  rw [valence_def, valence_def, ← smul_neg, neg_sub]

@[simp] theorem star_valence (x a : ℍ[ℝ]) : star (valence x a) = valence (star x) (star a) := by
  ext <;> simp [valence_def]

@[simp] theorem lambdaMap_valence (x a : ℍ[ℝ]) :
    lambdaMap (valence x a) = valence (lambdaMap x) (lambdaMap a) := by
  rw [valence_def, valence_def, lambdaMap_smul, lambdaMap_sub]

@[simp] theorem mulAutQToAlgEquiv_valence
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) (x a : ℍ[ℝ]) :
    mulAutQToAlgEquiv α (valence x a) =
      valence (mulAutQToAlgEquiv α x) (mulAutQToAlgEquiv α a) := by
  rw [valence_def, valence_def, map_smul, map_sub]

private theorem inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

private theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-- Exact norm-squared identity `|Φ_u(v)|² = (1 / 2) (|u|² + |v|²) - Re {u : v}`. -/
theorem normSq_valence (u v : ℍ[ℝ]) :
    Quaternion.normSq (valence u v) =
      (1 / 2 : ℝ) * (Quaternion.normSq u + Quaternion.normSq v) - (jordanRatio u v).re := by
  rw [valence_def, Quaternion.normSq_smul, inv_sqrt_two_sq, jordanRatio_def, jordanProd_mk]
  simp only [Quaternion.normSq_def', QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
    QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

/-- For `u, v ∈ unitary ℍ[ℝ]`, `valence u v ∈ unitary ℍ[ℝ] ↔ (jordanRatio u v).re = 0`. -/
theorem valence_mem_unitary_iff_re_jordanRatio_eq_zero (u v : unitary ℍ[ℝ]) :
    valence (u : ℍ[ℝ]) (v : ℍ[ℝ]) ∈ unitary ℍ[ℝ] ↔
      (jordanRatio (u : ℍ[ℝ]) (v : ℍ[ℝ])).re = 0 := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one, normSq_valence,
    (Quaternion.mem_unitary_iff_normSq_eq_one (u : ℍ[ℝ])).mp u.2,
    (Quaternion.mem_unitary_iff_normSq_eq_one (v : ℍ[ℝ])).mp v.2]
  constructor <;> intro h <;> linarith

private theorem coe_oneQ_hm :
    (((1 : Quaternion.binaryDihedralUnitarySubgroup 2) : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 := (rfl)
private theorem coe_negOneQ_hm : ((negOneQ : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := by
  rw [coe_negOneQ, Unitary.coe_neg, OneMemClass.coe_one]
private theorem coe_unitIQ_hm : ((unitIQ : unitary ℍ[ℝ]) : ℍ[ℝ]) = Quaternion.basisI ℝ := by
  ext <;> simp
private theorem coe_unitJQ_hm : ((unitJQ : unitary ℍ[ℝ]) : ℍ[ℝ]) = Quaternion.basisJ ℝ := by
  ext <;> simp
private theorem coe_unitKQ_hm : ((unitKQ : unitary ℍ[ℝ]) : ℍ[ℝ]) = Quaternion.basisK ℝ := by
  ext <;> simp
private theorem coe_negOneQ_mul_hm (x : Quaternion.binaryDihedralUnitarySubgroup 2) :
    (((negOneQ * x : Quaternion.binaryDihedralUnitarySubgroup 2) : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      -(x.1 : ℍ[ℝ]) := by rw [Subgroup.coe_mul, Submonoid.coe_mul, coe_negOneQ_hm, neg_one_mul]
private theorem negOneQ_mul_negOneQ : negOneQ * negOneQ = 1 :=
  Subtype.ext (Subtype.ext (by rw [coe_negOneQ_mul_hm, coe_negOneQ_hm, neg_neg, coe_oneQ_hm]))

private theorem re_zero_of_ne_one_negOneQ {q : Quaternion.binaryDihedralUnitarySubgroup 2}
    (h1 : q ≠ 1) (hn1 : q ≠ negOneQ) : (q.1 : ℍ[ℝ]).re = 0 := by
  rcases eq_cases_of_mem_Q q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [absurd rfl h1, absurd rfl hn1, by simp, by rw [coe_negOneQ_mul_hm]; simp, by simp,
    by rw [coe_negOneQ_mul_hm]; simp, by simp, by rw [coe_negOneQ_mul_hm]; simp]

/-- On `Q = binaryDihedralUnitarySubgroup 2`, `(jordanRatio x a).re = 0 ↔ a ≠ x ∧ a ≠ negOneQ * x`.
-/
theorem re_jordanRatio_coe_Q_eq_zero_iff (x a : Quaternion.binaryDihedralUnitarySubgroup 2) :
    (jordanRatio (x.1 : ℍ[ℝ]) (a.1 : ℍ[ℝ])).re = 0 ↔ a ≠ x ∧ a ≠ negOneQ * x := by
  constructor
  · intro hre
    refine ⟨fun hax ↦ ?_, fun haneg ↦ ?_⟩
    · rw [hax] at hre
      have hn := normSq_valence (x.1 : ℍ[ℝ]) (x.1 : ℍ[ℝ])
      rw [valence_self, map_zero, (Quaternion.mem_unitary_iff_normSq_eq_one (x.1 : ℍ[ℝ])).mp x.1.2,
        hre] at hn; linarith
    · rw [haneg, coe_negOneQ_mul_hm, jordanRatio_neg_right, QuaternionAlgebra.re_neg] at hre
      have hn := normSq_valence (x.1 : ℍ[ℝ]) (x.1 : ℍ[ℝ])
      rw [valence_self, map_zero,
        (Quaternion.mem_unitary_iff_normSq_eq_one (x.1 : ℍ[ℝ])).mp x.1.2] at hn; linarith
  · rintro ⟨hne, hneg⟩
    have hxa_ne1 : x * a⁻¹ ≠ 1 := fun h ↦ hne (eq_of_mul_inv_eq_one h).symm
    have hxa_nen1 : x * a⁻¹ ≠ negOneQ := fun h ↦ hneg <| by
      have hx : x = negOneQ * a := by rw [← h, inv_mul_cancel_right]
      rw [hx, ← mul_assoc, negOneQ_mul_negOneQ, one_mul]
    have hre_mul : (((x * a⁻¹ : Quaternion.binaryDihedralUnitarySubgroup 2).1 : ℍ[ℝ])).re =
        (jordanRatio (x.1 : ℍ[ℝ]) (a.1 : ℍ[ℝ])).re := by
      rw [Subgroup.coe_mul, Submonoid.coe_mul, Subgroup.coe_inv, ← Unitary.star_eq_inv,
        Unitary.coe_star, jordanRatio_def, jordanProd_mk]; simp
    rw [← hre_mul]; exact re_zero_of_ne_one_negOneQ hxa_ne1 hxa_nen1

/-- For `x, a ∈ Q`, `valence x a ∈ unitary ℍ[ℝ]` holds if and only if `a ≠ x ∧ a ≠ negOneQ * x`. -/
theorem valence_mem_unitary_iff (x a : Quaternion.binaryDihedralUnitarySubgroup 2) :
    valence (x.1 : ℍ[ℝ]) (a.1 : ℍ[ℝ]) ∈ unitary ℍ[ℝ] ↔ a ≠ x ∧ a ≠ negOneQ * x :=
  (valence_mem_unitary_iff_re_jordanRatio_eq_zero x.1 a.1).trans
    (re_jordanRatio_coe_Q_eq_zero_iff x a)

/-- On pure imaginary elements `x, a ∈ Q \ {1, -1}`, `jordanProd x a = 0 ↔ a ≠ x ∧ a ≠ negOneQ * x`
(whereas `jordanProd 1 i = i ≠ 0`). -/
theorem jordanProd_coe_Q_eq_zero_iff_of_ne_one
    {x a : Quaternion.binaryDihedralUnitarySubgroup 2}
    (hx1 : x ≠ 1) (hxn1 : x ≠ negOneQ) (ha1 : a ≠ 1) (han1 : a ≠ negOneQ) :
    jordanProd (x.1 : ℍ[ℝ]) (a.1 : ℍ[ℝ]) = 0 ↔ a ≠ x ∧ a ≠ negOneQ * x := by
  have hxre := re_zero_of_ne_one_negOneQ hx1 hxn1
  have hare := re_zero_of_ne_one_negOneQ ha1 han1
  have hjr : jordanProd (x.1 : ℍ[ℝ]) (a.1 : ℍ[ℝ]) =
      ⟨-(jordanRatio (x.1 : ℍ[ℝ]) (a.1 : ℍ[ℝ])).re, 0, 0, 0⟩ := by
    ext <;> simp [jordanRatio_def, jordanProd_mk, hxre, hare]; ring
  rw [hjr, ← re_jordanRatio_coe_Q_eq_zero_iff]
  exact ⟨fun h ↦ by simpa using congrArg QuaternionAlgebra.re h,
    fun h ↦ by rw [h, neg_zero]; ext <;> simp⟩

/-- Bundled unit quaternion `Φ_x(a) ∈ unitary ℍ[ℝ]` for non-antipodal `x, a ∈ Q`. -/
noncomputable def valenceUnitary (x a : Quaternion.binaryDihedralUnitarySubgroup 2)
    (hne : a ≠ x) (hneg : a ≠ negOneQ * x) : unitary ℍ[ℝ] :=
  ⟨valence (x.1 : ℍ[ℝ]) (a.1 : ℍ[ℝ]), (valence_mem_unitary_iff x a).mpr ⟨hne, hneg⟩⟩

@[simp] theorem coe_valenceUnitary (x a : Quaternion.binaryDihedralUnitarySubgroup 2)
    (hne : a ≠ x) (hneg : a ≠ negOneQ * x) :
    (valenceUnitary x a hne hneg : ℍ[ℝ]) = valence (x.1 : ℍ[ℝ]) (a.1 : ℍ[ℝ]) := (rfl)

/-- Every non-antipodal valence `valenceUnitary x a` (`x, a ∈ Q`) is one of the `24` special
elements of `2·O`. -/
theorem isSpecialBinaryOctahedral_valenceUnitary
    (x a : Quaternion.binaryDihedralUnitarySubgroup 2) (hne : a ≠ x) (hneg : a ≠ negOneQ * x) :
    IsSpecialBinaryOctahedral (valenceUnitary x a hne hneg) := by
  have hx_lip := (mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz x.1).mp x.2
  have ha_lip := (mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz a.1).mp a.2
  obtain ⟨⟨b₀, hb0⟩, ⟨b₁, hb1⟩, ⟨b₂, hb2⟩, ⟨b₃, hb3⟩⟩ :=
    (mem_lipschitzSubring_real_iff_coords ((x.1 : ℍ[ℝ]) - (a.1 : ℍ[ℝ]))).mp (sub_mem hx_lip ha_lip)
  have hns_val := (Quaternion.mem_unitary_iff_normSq_eq_one _).mp (valenceUnitary x a hne hneg).2
  rw [coe_valenceUnitary, valence_def, Quaternion.normSq_smul, inv_sqrt_two_sq,
    Quaternion.normSq_def', hb0, hb1, hb2, hb3] at hns_val
  have hsum : b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = 2 := by
    exact_mod_cast (show ((b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 : ℤ) : ℝ) = 2 by push_cast; linarith)
  have htri : ∀ c : ℤ, c ^ 2 ≤ 2 → c = -1 ∨ c = 0 ∨ c = 1 := fun c _ ↦ by
    have hbd : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
  rw [isSpecialBinaryOctahedral_def]
  refine ⟨b₀, b₁, b₂, b₃,
    htri b₀ (by nlinarith [sq_nonneg b₁, sq_nonneg b₂, sq_nonneg b₃]),
    htri b₁ (by nlinarith [sq_nonneg b₀, sq_nonneg b₂, sq_nonneg b₃]),
    htri b₂ (by nlinarith [sq_nonneg b₀, sq_nonneg b₁, sq_nonneg b₃]),
    htri b₃ (by nlinarith [sq_nonneg b₀, sq_nonneg b₁, sq_nonneg b₂]), hsum, ?_⟩
  rw [coe_valenceUnitary, valence_def]; congr 1; ext <;> assumption

/-- Bundled valence `Φ_x(a) ∈ 2·O` inside `Quaternion.binaryOctahedralSubgroup`. -/
noncomputable def valenceOct (x a : Quaternion.binaryDihedralUnitarySubgroup 2)
    (hne : a ≠ x) (hneg : a ≠ negOneQ * x) : Quaternion.binaryOctahedralSubgroup :=
  ⟨valenceUnitary x a hne hneg,
    (isSpecialBinaryOctahedral_iff_mem_octahedral_notMem_tetrahedral _).mp
      (isSpecialBinaryOctahedral_valenceUnitary x a hne hneg) |>.1⟩

@[simp] theorem coe_valenceOct (x a : Quaternion.binaryDihedralUnitarySubgroup 2)
    (hne : a ≠ x) (hneg : a ≠ negOneQ * x) :
    (valenceOct x a hne hneg : unitary ℍ[ℝ]) = valenceUnitary x a hne hneg := (rfl)

/-- Surjectivity of `valenceUnitary`: the `24` special elements of `2·O` are precisely the possible
values of `Φ_x(a)` on non-antipodal pairs `(x, a) ∈ Q × Q`. -/
theorem isSpecialBinaryOctahedral_iff_exists_valenceUnitary (q : unitary ℍ[ℝ]) :
    IsSpecialBinaryOctahedral q ↔
      ∃ (x a : Quaternion.binaryDihedralUnitarySubgroup 2)
        (hne : a ≠ x) (hneg : a ≠ negOneQ * x), valenceUnitary x a hne hneg = q := by
  constructor
  · intro hq
    obtain ⟨a₀, a₁, a₂, a₃, h0, h1, h2, h3, hsum, hval⟩ := (isSpecialBinaryOctahedral_def q).mp hq
    set w : ℍ[ℝ] := ⟨(a₀ : ℝ), (a₁ : ℝ), (a₂ : ℝ), (a₃ : ℝ)⟩
    have hw_lip : w ∈ Quaternion.lipschitzSubring ℝ :=
      (mem_lipschitzSubring_real_iff_coords w).mpr ⟨⟨a₀, rfl⟩, ⟨a₁, rfl⟩, ⟨a₂, rfl⟩, ⟨a₃, rfl⟩⟩
    have hsum_r : (a₀ : ℝ) ^ 2 + (a₁ : ℝ) ^ 2 + (a₂ : ℝ) ^ 2 + (a₃ : ℝ) ^ 2 = 2 := by
      exact_mod_cast hsum
    have hex_x : ∃ x : Quaternion.binaryDihedralUnitarySubgroup 2,
        Quaternion.normSq ((x.1 : ℍ[ℝ]) - w) = 1 := by
      rcases h0 with rfl | rfl | rfl
      · exact ⟨negOneQ, by
          rw [coe_negOneQ_hm, Quaternion.normSq_def']; simp [w]; simp at hsum_r; linarith⟩
      · rcases h1 with rfl | rfl | rfl
        · exact ⟨negOneQ * unitIQ, by
            rw [coe_negOneQ_mul_hm, Quaternion.normSq_def']; simp [w]; simp at hsum_r; linarith⟩
        · rcases h2 with rfl | rfl | rfl
          · refine ⟨negOneQ * unitJQ, ?_⟩
            rcases h3 with rfl | rfl | rfl <;>
              first | (norm_num at hsum; done) |
                (rw [coe_negOneQ_mul_hm, Quaternion.normSq_def']; simp [w])
          · exfalso; rcases h3 with rfl | rfl | rfl <;> norm_num at hsum
          · refine ⟨unitJQ, ?_⟩
            rcases h3 with rfl | rfl | rfl <;>
              first | (norm_num at hsum; done) | (rw [Quaternion.normSq_def']; simp [w])
        · exact ⟨unitIQ, by rw [Quaternion.normSq_def']; simp [w]; simp at hsum_r; linarith⟩
      · exact ⟨1, by rw [Quaternion.normSq_def']; simp [w]; simp at hsum_r; linarith⟩
    obtain ⟨x, hns_xw⟩ := hex_x
    have hx_lip := (mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz x.1).mp x.2
    let au : unitary ℍ[ℝ] :=
      ⟨(x.1 : ℍ[ℝ]) - w, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr hns_xw⟩
    let a : Quaternion.binaryDihedralUnitarySubgroup 2 :=
      ⟨au, (mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz au).mpr (sub_mem hx_lip hw_lip)⟩
    have hval_eq : valence (x.1 : ℍ[ℝ]) (a.1 : ℍ[ℝ]) = (q : ℍ[ℝ]) := by
      rw [valence_def, show (x.1 : ℍ[ℝ]) - (a.1 : ℍ[ℝ]) = w from sub_sub_cancel _ _, hval]
    obtain ⟨hne, hneg⟩ := (valence_mem_unitary_iff x a).mp (hval_eq ▸ q.2)
    exact ⟨x, a, hne, hneg, Subtype.ext hval_eq⟩
  · rintro ⟨x, a, hne, hneg, rfl⟩
    exact isSpecialBinaryOctahedral_valenceUnitary x a hne hneg

/-! ### 2. Jordan ratio expansion, `λ` compatibility, and Proposition 1.2 (§4.1) -/

/-- Bilinear expansion `{Φ_x(a) : Φ_y(b)} = (1 / 2) • (({x : y} + {a : b}) - ({a : y} + {x : b}))`.
-/
theorem jordanRatio_valence (x a y b : ℍ[ℝ]) :
    jordanRatio (valence x a) (valence y b) =
      (1 / 2 : ℝ) •
        ((jordanRatio x y + jordanRatio a b) - (jordanRatio a y + jordanRatio x b)) := by
  rw [valence_def, valence_def, jordanRatio_smul_left, jordanRatio_smul_right, smul_smul,
    inv_sqrt_two_mul_self, jordanRatio_sub_left, jordanRatio_sub_right, jordanRatio_sub_right]
  congr 1; abel

/-- The anti-automorphism `lambdaMap` preserves the commutative Jordan product `{u, v}`. -/
@[simp] theorem lambdaMap_jordanProd (u v : ℍ[ℝ]) :
    lambdaMap (jordanProd u v) = jordanProd (lambdaMap u) (lambdaMap v) := by
  rw [jordanProd_def, jordanProd_def, lambdaMap_smul, lambdaMap_add, lambdaMap_mul, lambdaMap_mul,
    add_comm]

/-- The anti-automorphism `lambdaMap` preserves the noncommutative Jordan ratio `{u : v}`. -/
@[simp] theorem lambdaMap_jordanRatio (u v : ℍ[ℝ]) :
    lambdaMap (jordanRatio u v) = jordanRatio (lambdaMap u) (lambdaMap v) := by
  rw [jordanRatio_def, jordanRatio_def, lambdaMap_jordanProd, lambdaMap_star]

/-- `{Φ_{λ(x)}(λ(a)) : Φ_{λ(y)}(λ(b))} = λ({Φ_x(a) : Φ_y(b)})`. -/
theorem jordanRatio_valence_lambdaMap (x a y b : ℍ[ℝ]) :
    jordanRatio (valence (lambdaMap x) (lambdaMap a)) (valence (lambdaMap y) (lambdaMap b)) =
      lambdaMap (jordanRatio (valence x a) (valence y b)) := by
  rw [← lambdaMap_valence, ← lambdaMap_valence, lambdaMap_jordanRatio]

/-- Basis evaluations of `jordanRatio` on `{1, i, j, k}`. -/
theorem jordanRatio_basis_table :
    jordanRatio 1 (Quaternion.basisI ℝ) = -Quaternion.basisI ℝ ∧
      jordanRatio 1 (Quaternion.basisJ ℝ) = -Quaternion.basisJ ℝ ∧
      jordanRatio 1 (Quaternion.basisK ℝ) = -Quaternion.basisK ℝ ∧
      jordanRatio (Quaternion.basisI ℝ) (Quaternion.basisJ ℝ) = 0 ∧
      jordanRatio (Quaternion.basisI ℝ) (Quaternion.basisK ℝ) = 0 ∧
      jordanRatio (Quaternion.basisJ ℝ) (Quaternion.basisK ℝ) = 0 ∧
      jordanRatio (Quaternion.basisK ℝ) (Quaternion.basisI ℝ) = 0 ∧
      jordanRatio (Quaternion.basisK ℝ) (Quaternion.basisJ ℝ) = 0 := by
  obtain ⟨_, _, _, _, hij, hjk, hki⟩ := jordanProd_basis_table
  have hik : jordanProd (Quaternion.basisI ℝ) (Quaternion.basisK ℝ) = 0 :=
    (jordanProd_comm _ _).trans hki
  have hkj : jordanProd (Quaternion.basisK ℝ) (Quaternion.basisJ ℝ) = 0 :=
    (jordanProd_comm _ _).trans hjk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [jordanRatio_def, hij, hjk, hki, hik, hkj]

/-- First intermediate valence Jordan-ratio evaluation: `{Φ_1(i) : Φ_j(k)} = -(1 / 2) • (j - k)`. -/
theorem jordanRatio_valence_one_i_j_k :
    jordanRatio (valence 1 (Quaternion.basisI ℝ))
        (valence (Quaternion.basisJ ℝ) (Quaternion.basisK ℝ)) =
      -(1 / 2 : ℝ) • (Quaternion.basisJ ℝ - Quaternion.basisK ℝ) := by
  obtain ⟨_, h1j, h1k, hij, hik, _, _, _⟩ := jordanRatio_basis_table
  rw [jordanRatio_valence, h1j, hik, hij, h1k, add_zero, zero_add, neg_smul, ← smul_neg]
  congr 1; abel

/-- Second intermediate valence Jordan-ratio evaluation:
`{Φ_1(k) : Φ_{i⁻¹}(j)} = (1 / 2) • (i + j)`. -/
theorem jordanRatio_valence_one_k_inv_i_j :
    jordanRatio (valence 1 (Quaternion.basisK ℝ))
        (valence (Quaternion.basisI ℝ)⁻¹ (Quaternion.basisJ ℝ)) =
      (1 / 2 : ℝ) • (Quaternion.basisI ℝ + Quaternion.basisJ ℝ) := by
  obtain ⟨h1i, h1j, _, _, _, _, hki, hkj⟩ := jordanRatio_basis_table
  have hi_inv : (Quaternion.basisI ℝ)⁻¹ = -Quaternion.basisI ℝ := by
    rw [inv_eq_normSq_inv_smul_star, Quaternion.normSq_basisI, inv_one, one_smul,
      Quaternion.star_basisI]
  rw [hi_inv, jordanRatio_valence, jordanRatio_neg_right, jordanRatio_neg_right, h1i, hkj, hki,
    h1j, neg_neg, add_zero, neg_zero, zero_add, sub_neg_eq_add]

/-- Third intermediate evaluation: `λ(j - k) = -(i + j)`. -/
theorem lambdaMap_basisJ_sub_basisK :
    lambdaMap (Quaternion.basisJ ℝ - Quaternion.basisK ℝ) =
      -(Quaternion.basisI ℝ + Quaternion.basisJ ℝ) := by
  obtain ⟨_, hj, hk⟩ := lambdaMap_basis; rw [lambdaMap_sub, hj, hk]; abel

/-- Canonical formula verification on `(1, i, j, k)`:
`{Φ_{λ(1)}(λ(i)) : Φ_{λ(j)}(λ(k))} = {Φ_1(k) : Φ_{i⁻¹}(j)}`. -/
theorem canonicalFormula_basis :
    jordanRatio (valence (lambdaMap 1) (lambdaMap (Quaternion.basisI ℝ)))
        (valence (lambdaMap (Quaternion.basisJ ℝ)) (lambdaMap (Quaternion.basisK ℝ))) =
      jordanRatio (valence 1 (Quaternion.basisK ℝ))
        (valence (Quaternion.basisI ℝ)⁻¹ (Quaternion.basisJ ℝ)) := by
  rw [jordanRatio_valence_lambdaMap, jordanRatio_valence_one_i_j_k, lambdaMap_smul,
    lambdaMap_basisJ_sub_basisK, smul_neg, neg_smul, neg_neg, ← jordanRatio_valence_one_k_inv_i_j]

private theorem basis_Q_nonantipodal :
    (unitIQ ≠ 1 ∧ unitIQ ≠ negOneQ * 1) ∧
      (unitKQ ≠ unitJQ ∧ unitKQ ≠ negOneQ * unitJQ) ∧
      (unitKQ ≠ 1 ∧ unitKQ ≠ negOneQ * 1) ∧
      (unitJQ ≠ unitIQ⁻¹ ∧ unitJQ ≠ negOneQ * unitIQ⁻¹) := by
  rw [← re_jordanRatio_coe_Q_eq_zero_iff, ← re_jordanRatio_coe_Q_eq_zero_iff,
    ← re_jordanRatio_coe_Q_eq_zero_iff, ← re_jordanRatio_coe_Q_eq_zero_iff]
  have hi_inv : ((unitIQ⁻¹ : Quaternion.binaryDihedralUnitarySubgroup 2).1 : ℍ[ℝ]) =
      -Quaternion.basisI ℝ := by
    rw [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star, coe_unitIQ_hm,
      Quaternion.star_basisI]
  exact ⟨by simp [jordanRatio_def, jordanProd_mk], by simp [jordanRatio_def, jordanProd_mk],
    by simp [jordanRatio_def, jordanProd_mk], by rw [hi_inv]; simp [jordanRatio_def, jordanProd_mk]⟩

/-! ### 3. Fixed-`λ` solutions, `Aut(Q)`-equivariance, and cyclic variants (§4.2.1) -/

/-- Predicate asserting that `(x, a, y, b) ∈ Q⁴` has all four valences non-antipodal (hence special
elements in `2·O`) and satisfies `{Φ_{μ(x)}(μ(a)) : Φ_{μ(y)}(μ(b))} = {Φ_x(b) : Φ_{a⁻¹}(y)}`. -/
def CanonicalFormulaHolds (μ : ℍ[ℝ] → ℍ[ℝ])
    (x a y b : Quaternion.binaryDihedralUnitarySubgroup 2) : Prop :=
  (a ≠ x ∧ a ≠ negOneQ * x) ∧
    (b ≠ y ∧ b ≠ negOneQ * y) ∧
    (b ≠ x ∧ b ≠ negOneQ * x) ∧
    (y ≠ a⁻¹ ∧ y ≠ negOneQ * a⁻¹) ∧
    jordanRatio (valence (μ (x.1 : ℍ[ℝ])) (μ (a.1 : ℍ[ℝ])))
        (valence (μ (y.1 : ℍ[ℝ])) (μ (b.1 : ℍ[ℝ]))) =
      jordanRatio (valence (x.1 : ℍ[ℝ]) (b.1 : ℍ[ℝ]))
        (valence (((a⁻¹ : Quaternion.binaryDihedralUnitarySubgroup 2).1 : ℍ[ℝ])) (y.1 : ℍ[ℝ]))

theorem canonicalFormulaHolds_def (μ : ℍ[ℝ] → ℍ[ℝ])
    (x a y b : Quaternion.binaryDihedralUnitarySubgroup 2) :
    CanonicalFormulaHolds μ x a y b ↔
      (a ≠ x ∧ a ≠ negOneQ * x) ∧ (b ≠ y ∧ b ≠ negOneQ * y) ∧
        (b ≠ x ∧ b ≠ negOneQ * x) ∧ (y ≠ a⁻¹ ∧ y ≠ negOneQ * a⁻¹) ∧
        jordanRatio (valence (μ (x.1 : ℍ[ℝ])) (μ (a.1 : ℍ[ℝ])))
            (valence (μ (y.1 : ℍ[ℝ])) (μ (b.1 : ℍ[ℝ]))) =
          jordanRatio (valence (x.1 : ℍ[ℝ]) (b.1 : ℍ[ℝ]))
            (valence (((a⁻¹ : Quaternion.binaryDihedralUnitarySubgroup 2).1 : ℍ[ℝ]))
              (y.1 : ℍ[ℝ])) := (Iff.rfl)

@[simp] theorem canonicalFormulaHolds_iff (μ : ℍ[ℝ] → ℍ[ℝ])
    (x a y b : Quaternion.binaryDihedralUnitarySubgroup 2) :
    CanonicalFormulaHolds μ x a y b ↔
      (a ≠ x ∧ a ≠ negOneQ * x) ∧ (b ≠ y ∧ b ≠ negOneQ * y) ∧
        (b ≠ x ∧ b ≠ negOneQ * x) ∧ (y ≠ a⁻¹ ∧ y ≠ negOneQ * a⁻¹) ∧
        jordanRatio (valence (μ (x.1 : ℍ[ℝ])) (μ (a.1 : ℍ[ℝ])))
            (valence (μ (y.1 : ℍ[ℝ])) (μ (b.1 : ℍ[ℝ]))) =
          jordanRatio (valence (x.1 : ℍ[ℝ]) (b.1 : ℍ[ℝ]))
            (valence (star (a.1 : ℍ[ℝ])) (y.1 : ℍ[ℝ])) := by
  rw [canonicalFormulaHolds_def, Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- `(1, unitIQ, unitJQ, unitKQ)` satisfies `CanonicalFormulaHolds lambdaMap`. -/
theorem canonicalFormulaHolds_lambdaMap_basis :
    CanonicalFormulaHolds lambdaMap 1 unitIQ unitJQ unitKQ := by
  obtain ⟨h1, h2, h3, h4⟩ := basis_Q_nonantipodal
  refine ⟨h1, h2, h3, h4, ?_⟩
  have hi_inv : ((unitIQ⁻¹ : Quaternion.binaryDihedralUnitarySubgroup 2).1 : ℍ[ℝ]) =
      (Quaternion.basisI ℝ)⁻¹ := by
    rw [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star, coe_unitIQ_hm,
      inv_eq_normSq_inv_smul_star, Quaternion.normSq_basisI, inv_one, one_smul]
  rw [coe_oneQ_hm, coe_unitIQ_hm, coe_unitJQ_hm, coe_unitKQ_hm, hi_inv]
  exact canonicalFormula_basis

/-- Simultaneous multiplication by `negOneQ = -1` preserves `CanonicalFormulaHolds` for odd `μ`. -/
theorem canonicalFormulaHolds_negOneQ_mul_iff {μ : ℍ[ℝ] → ℍ[ℝ]}
    (hodd : ∀ q : ℍ[ℝ], μ (-q) = -μ q)
    (x a y b : Quaternion.binaryDihedralUnitarySubgroup 2) :
    CanonicalFormulaHolds μ (negOneQ * x) (negOneQ * a) (negOneQ * y) (negOneQ * b) ↔
      CanonicalFormulaHolds μ x a y b := by
  have hmul_ne : ∀ u v : Quaternion.binaryDihedralUnitarySubgroup 2,
      (negOneQ * v ≠ negOneQ * u ∧ negOneQ * v ≠ negOneQ * (negOneQ * u)) ↔
        (v ≠ u ∧ v ≠ negOneQ * u) := fun u v ↦ by
    rw [(mul_right_inj negOneQ).ne, (mul_right_inj negOneQ).ne]
  have hinv_neg : (negOneQ * a)⁻¹ = negOneQ * a⁻¹ := by
    apply Subtype.ext; apply Subtype.ext
    rw [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star, coe_negOneQ_mul_hm,
      coe_negOneQ_mul_hm, Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star, star_neg]
  rw [canonicalFormulaHolds_iff, canonicalFormulaHolds_iff, hinv_neg, hmul_ne, hmul_ne, hmul_ne,
    hmul_ne]
  simp only [coe_negOneQ_mul_hm, hodd, star_neg, valence_neg_both, jordanRatio_neg_left,
    jordanRatio_neg_right, neg_neg]

/-- `(negOneQ ^ e, negOneQ ^ e * i, negOneQ ^ e * j, negOneQ ^ e * k)` satisfies
`CanonicalFormulaHolds lambdaMap` for every `e : ℕ`. -/
theorem canonicalFormulaHolds_lambdaMap_negOneQ_pow (e : ℕ) :
    CanonicalFormulaHolds lambdaMap (negOneQ ^ e) (negOneQ ^ e * unitIQ)
      (negOneQ ^ e * unitJQ) (negOneQ ^ e * unitKQ) := by
  induction e with
  | zero => simpa using canonicalFormulaHolds_lambdaMap_basis
  | succ _ ih =>
    rwa [pow_succ', mul_assoc, mul_assoc, mul_assoc,
      canonicalFormulaHolds_negOneQ_mul_iff lambdaMap_neg]

private theorem re_lambdaMap_jordanRatio_self_eq_zero
    {q : Quaternion.binaryDihedralUnitarySubgroup 2} (hre : (q.1 : ℍ[ℝ]).re = 0) :
    (jordanRatio (lambdaMap (q.1 : ℍ[ℝ])) (q.1 : ℍ[ℝ])).re = 0 := by
  rcases eq_cases_of_mem_Q q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [by simp at hre, by rw [coe_negOneQ_hm] at hre; norm_num at hre,
    by simp [jordanRatio_def, jordanProd_mk, lambdaMap_mk],
    by rw [coe_negOneQ_mul_hm]; simp [jordanRatio_def, jordanProd_mk, lambdaMap_mk],
    by simp [jordanRatio_def, jordanProd_mk, lambdaMap_mk],
    by rw [coe_negOneQ_mul_hm]; simp [jordanRatio_def, jordanProd_mk, lambdaMap_mk],
    by simp [jordanRatio_def, jordanProd_mk, lambdaMap_mk],
    by rw [coe_negOneQ_mul_hm]; simp [jordanRatio_def, jordanProd_mk, lambdaMap_mk]]

private theorem re_jordanRatio_symm (u v : ℍ[ℝ]) :
    (jordanRatio u v).re = (jordanRatio v u).re := by
  simp only [jordanRatio_def, jordanProd_mk, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]; ring

/-- Exact classification of all solutions `(1, a, y, b) ∈ Q⁴` to `CanonicalFormulaHolds lambdaMap`
fixing `x = 1`: `b ∈ Q \ {1, -1}`, `y = λ(b)`, and `a = -λ(y)`. -/
theorem canonicalFormulaHolds_lambdaMap_one_iff
    (a y b : Quaternion.binaryDihedralUnitarySubgroup 2) :
    CanonicalFormulaHolds lambdaMap 1 a y b ↔
      b ≠ 1 ∧ b ≠ negOneQ ∧
        (y.1 : ℍ[ℝ]) = lambdaMap (b.1 : ℍ[ℝ]) ∧ (a.1 : ℍ[ℝ]) = -lambdaMap (y.1 : ℍ[ℝ]) := by
  constructor
  · rw [canonicalFormulaHolds_iff]
    rintro ⟨⟨ha1, han1⟩, ⟨hby, hnby⟩, ⟨hb1, hbn1⟩, ⟨hya, hnya⟩, heq⟩
    have hare : (a.1 : ℍ[ℝ]).re = 0 := re_zero_of_ne_one_negOneQ ha1 (by simpa using han1)
    have hbre : (b.1 : ℍ[ℝ]).re = 0 := re_zero_of_ne_one_negOneQ hb1 (by simpa using hbn1)
    have hstar_a : star (a.1 : ℍ[ℝ]) = -(a.1 : ℍ[ℝ]) := by ext <;> simp [hare]
    have hay_re0 : (jordanRatio (a.1 : ℍ[ℝ]) (y.1 : ℍ[ℝ])).re = 0 := by
      have h0 := (re_jordanRatio_coe_Q_eq_zero_iff a⁻¹ y).mpr ⟨hya, hnya⟩
      rwa [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star, hstar_a,
        jordanRatio_neg_left, QuaternionAlgebra.re_neg, neg_eq_zero] at h0
    have hby_re0 : (jordanRatio (b.1 : ℍ[ℝ]) (y.1 : ℍ[ℝ])).re = 0 :=
      (re_jordanRatio_symm _ _).trans ((re_jordanRatio_coe_Q_eq_zero_iff y b).mpr ⟨hby, hnby⟩)
    rw [coe_oneQ_hm, hstar_a, jordanRatio_valence_lambdaMap, jordanRatio_valence,
      jordanRatio_valence, lambdaMap_smul] at heq
    have heq2 := (smul_right_inj (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp heq
    have hyre : (y.1 : ℍ[ℝ]).re = 0 := by
      have hre := congrArg QuaternionAlgebra.re heq2
      have hab_symm := re_jordanRatio_symm (b.1 : ℍ[ℝ]) (a.1 : ℍ[ℝ])
      simp only [lambdaMap_mk, jordanRatio_neg_right, QuaternionAlgebra.re_sub,
        QuaternionAlgebra.re_add, QuaternionAlgebra.re_neg, hay_re0, hby_re0, hab_symm] at hre
      simp only [jordanRatio_def, jordanProd_mk, QuaternionAlgebra.re_star,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, hare,
        hbre] at hre; linarith
    have him_eq : lambdaMap (b.1 : ℍ[ℝ]) - lambdaMap (y.1 : ℍ[ℝ]) =
        (a.1 : ℍ[ℝ]) + (y.1 : ℍ[ℝ]) := by
      have hI : -(b.1 : ℍ[ℝ]).imJ + (y.1 : ℍ[ℝ]).imJ = (a.1 : ℍ[ℝ]).imI + (y.1 : ℍ[ℝ]).imI := by
        have h := congrArg QuaternionAlgebra.imI heq2
        simp [jordanRatio_def, jordanProd_mk, lambdaMap_mk, hare, hyre, hbre] at h; linarith
      have hJ : (b.1 : ℍ[ℝ]).imK - (y.1 : ℍ[ℝ]).imK = (a.1 : ℍ[ℝ]).imJ + (y.1 : ℍ[ℝ]).imJ := by
        have h := congrArg QuaternionAlgebra.imJ heq2
        simp [jordanRatio_def, jordanProd_mk, lambdaMap_mk, hare, hyre, hbre] at h; linarith
      have hK : (b.1 : ℍ[ℝ]).imI - (y.1 : ℍ[ℝ]).imI = (a.1 : ℍ[ℝ]).imK + (y.1 : ℍ[ℝ]).imK := by
        have h := congrArg QuaternionAlgebra.imK heq2
        simp [jordanRatio_def, jordanProd_mk, lambdaMap_mk, hare, hyre, hbre] at h; linarith
      ext <;> simp [lambdaMap_mk, hare, hyre, hbre] <;> linarith
    have hre_uy : (jordanRatio (lambdaMap (b.1 : ℍ[ℝ])) (y.1 : ℍ[ℝ])).re = 1 := by
      have hdot := congrArg (fun z : ℍ[ℝ] ↦ (jordanRatio z (y.1 : ℍ[ℝ])).re) him_eq
      rw [jordanRatio_sub_left, jordanRatio_add_left, QuaternionAlgebra.re_sub,
        QuaternionAlgebra.re_add, re_lambdaMap_jordanRatio_self_eq_zero hyre, hay_re0] at hdot
      have hn := normSq_valence (y.1 : ℍ[ℝ]) (y.1 : ℍ[ℝ])
      rw [valence_self, map_zero,
        (Quaternion.mem_unitary_iff_normSq_eq_one (y.1 : ℍ[ℝ])).mp y.1.2] at hn; linarith
    have hy_eq : (y.1 : ℍ[ℝ]) = lambdaMap (b.1 : ℍ[ℝ]) := by
      have hn := normSq_valence (lambdaMap (b.1 : ℍ[ℝ])) (y.1 : ℍ[ℝ])
      rw [normSq_lambdaMap, (Quaternion.mem_unitary_iff_normSq_eq_one (b.1 : ℍ[ℝ])).mp b.1.2,
        (Quaternion.mem_unitary_iff_normSq_eq_one (y.1 : ℍ[ℝ])).mp y.1.2, hre_uy] at hn
      have hv0 : valence (lambdaMap (b.1 : ℍ[ℝ])) (y.1 : ℍ[ℝ]) = 0 :=
        Quaternion.normSq_eq_zero.mp (by linarith)
      rw [valence_def, smul_eq_zero, sub_eq_zero] at hv0
      exact (hv0.resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')).symm
    refine ⟨hb1, by simpa using hbn1, hy_eq, ?_⟩
    calc (a.1 : ℍ[ℝ]) = ((a.1 : ℍ[ℝ]) + (y.1 : ℍ[ℝ])) - (y.1 : ℍ[ℝ]) := by abel
      _ = (lambdaMap (b.1 : ℍ[ℝ]) - lambdaMap (y.1 : ℍ[ℝ])) - lambdaMap (b.1 : ℍ[ℝ]) := by
          rw [← him_eq, hy_eq]
      _ = -lambdaMap (y.1 : ℍ[ℝ]) := by abel
  · rintro ⟨hb1, hbn1, hy_eq, ha_eq⟩
    have hbre : (b.1 : ℍ[ℝ]).re = 0 := re_zero_of_ne_one_negOneQ hb1 hbn1
    have hyre : (y.1 : ℍ[ℝ]).re = 0 := by rw [hy_eq, lambdaMap_mk]; exact hbre
    have hare : (a.1 : ℍ[ℝ]).re = 0 := by rw [ha_eq, lambdaMap_mk]; simp [hyre]
    have h1a : a ≠ 1 ∧ a ≠ negOneQ * 1 := by
      rw [← re_jordanRatio_coe_Q_eq_zero_iff, coe_oneQ_hm]
      simp [jordanRatio_def, jordanProd_mk, hare]
    have hyb : b ≠ y ∧ b ≠ negOneQ * y := by
      rw [← re_jordanRatio_coe_Q_eq_zero_iff, hy_eq]
      exact re_lambdaMap_jordanRatio_self_eq_zero hbre
    have hst : star (a.1 : ℍ[ℝ]) = lambdaMap (y.1 : ℍ[ℝ]) := by
      rw [ha_eq]; ext <;> simp [lambdaMap_mk, hyre]
    have hainv_y : y ≠ a⁻¹ ∧ y ≠ negOneQ * a⁻¹ := by
      rw [← re_jordanRatio_coe_Q_eq_zero_iff, Subgroup.coe_inv, ← Unitary.star_eq_inv,
        Unitary.coe_star, hst]
      exact re_lambdaMap_jordanRatio_self_eq_zero hyre
    rw [canonicalFormulaHolds_iff]
    refine ⟨h1a, hyb, ⟨hb1, by simpa using hbn1⟩, hainv_y, ?_⟩
    have hay_re0 := (re_jordanRatio_coe_Q_eq_zero_iff a⁻¹ y).mpr hainv_y
    have hby_re0 := (re_jordanRatio_coe_Q_eq_zero_iff y b).mpr hyb
    rw [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star] at hay_re0
    simp only [jordanRatio_def, jordanProd_mk, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      hare] at hay_re0 hby_re0
    rw [coe_oneQ_hm, jordanRatio_valence_lambdaMap, jordanRatio_valence, jordanRatio_valence,
      lambdaMap_smul]
    congr 1; ext <;> simp [jordanRatio_def, jordanProd_mk, lambdaMap_mk, hy_eq, ha_eq, hbre] <;>
      linarith

/-- Unmodified `lambdaMap` fails on `(1, j, k, i)` and `(1, k, i, j)` without `C₃` conjugation. -/
theorem not_canonicalFormulaHolds_lambdaMap_cyclic :
    ¬ CanonicalFormulaHolds lambdaMap 1 unitJQ unitKQ unitIQ ∧
      ¬ CanonicalFormulaHolds lambdaMap 1 unitKQ unitIQ unitJQ :=
  ⟨fun h ↦ by
    have hJ := congrArg QuaternionAlgebra.imJ ((canonicalFormulaHolds_lambdaMap_one_iff _ _ _).mp
      h).2.2.2; simp [lambdaMap_mk] at hJ; linarith,
   fun h ↦ by
    have hI := congrArg QuaternionAlgebra.imI ((canonicalFormulaHolds_lambdaMap_one_iff _ _ _).mp
      h).2.2.1; simp [lambdaMap_mk] at hI; linarith⟩

/-- Every `α ∈ MulAut Q` preserves the non-antipodal valence domain condition. -/
theorem mulAutQ_nonantipodal_iff (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (x a : Quaternion.binaryDihedralUnitarySubgroup 2) :
    (α a ≠ α x ∧ α a ≠ negOneQ * α x) ↔ (a ≠ x ∧ a ≠ negOneQ * x) := by
  rw [show negOneQ * α x = α (negOneQ * x) by rw [map_mul, mulAutQ_negOneQ],
    α.injective.ne_iff, α.injective.ne_iff]

/-- Every `α ∈ MulAut Q` maps `valenceUnitary x a` to `valenceUnitary (α x) (α a)`. -/
theorem mulAutQToUnitary_valenceUnitary (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (x a : Quaternion.binaryDihedralUnitarySubgroup 2) (hne : a ≠ x) (hneg : a ≠ negOneQ * x) :
    mulAutQToUnitary α (valenceUnitary x a hne hneg) =
      valenceUnitary (α x) (α a) ((mulAutQ_nonantipodal_iff α x a).mpr ⟨hne, hneg⟩).1
        ((mulAutQ_nonantipodal_iff α x a).mpr ⟨hne, hneg⟩).2 :=
  Subtype.ext (by rw [coe_mulAutQToUnitary, coe_valenceUnitary, coe_valenceUnitary,
    mulAutQToAlgEquiv_valence, mulAutQToAlgEquiv_coe_Q, mulAutQToAlgEquiv_coe_Q])

/-- Every `α ∈ MulAut Q` preserves `valenceOct` inside `Quaternion.binaryOctahedralSubgroup`. -/
theorem mulAutQBinaryOct_valenceOct (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (x a : Quaternion.binaryDihedralUnitarySubgroup 2) (hne : a ≠ x) (hneg : a ≠ negOneQ * x) :
    mulAutQBinaryOct α (valenceOct x a hne hneg) =
      valenceOct (α x) (α a) ((mulAutQ_nonantipodal_iff α x a).mpr ⟨hne, hneg⟩).1
        ((mulAutQ_nonantipodal_iff α x a).mpr ⟨hne, hneg⟩).2 :=
  Subtype.ext (by
    rw [coe_mulAutQBinaryOct, coe_valenceOct, coe_valenceOct]
    exact mulAutQToUnitary_valenceUnitary α x a hne hneg)

/-- The `α`-conjugated anti-automorphism `α ∘ λ ∘ α⁻¹` of `ℍ[ℝ]` associated to `α ∈ MulAut Q`. -/
noncomputable def conjLambdaMap (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (q : ℍ[ℝ]) : ℍ[ℝ] := mulAutQToAlgEquiv α (lambdaMap (mulAutQToAlgEquiv α⁻¹ q))

theorem conjLambdaMap_def (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) (q : ℍ[ℝ]) :
    conjLambdaMap α q = mulAutQToAlgEquiv α (lambdaMap (mulAutQToAlgEquiv α⁻¹ q)) := (rfl)

@[simp] theorem conjLambdaMap_one : conjLambdaMap 1 = lambdaMap := by
  ext q : 1; simp [conjLambdaMap_def]

@[simp] theorem conjLambdaMap_mul (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (u v : ℍ[ℝ]) : conjLambdaMap α (u * v) = conjLambdaMap α v * conjLambdaMap α u := by
  rw [conjLambdaMap_def, map_mul, lambdaMap_mul, map_mul]; rfl

@[simp] theorem conjLambdaMap_jordanProd (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (u v : ℍ[ℝ]) :
    conjLambdaMap α (jordanProd u v) = jordanProd (conjLambdaMap α u) (conjLambdaMap α v) := by
  rw [conjLambdaMap_def, mulAutQToAlgEquiv_jordanProd, lambdaMap_jordanProd,
    mulAutQToAlgEquiv_jordanProd]; rfl

@[simp] theorem conjLambdaMap_jordanRatio (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (u v : ℍ[ℝ]) :
    conjLambdaMap α (jordanRatio u v) = jordanRatio (conjLambdaMap α u) (conjLambdaMap α v) := by
  rw [conjLambdaMap_def, mulAutQToAlgEquiv_jordanRatio, lambdaMap_jordanRatio,
    mulAutQToAlgEquiv_jordanRatio]; rfl

private theorem mulAutQToAlgEquiv_inv_apply
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) (q : ℍ[ℝ]) :
    mulAutQToAlgEquiv α⁻¹ (mulAutQToAlgEquiv α q) = q := by
  change (mulAutQToAlgEquiv α⁻¹ * mulAutQToAlgEquiv α) q = q
  rw [← map_mul, inv_mul_cancel, map_one]; rfl

@[simp] theorem conjLambdaMap_apply_mulAutQToAlgEquiv
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) (q : ℍ[ℝ]) :
    conjLambdaMap α (mulAutQToAlgEquiv α q) = mulAutQToAlgEquiv α (lambdaMap q) := by
  rw [conjLambdaMap_def, mulAutQToAlgEquiv_inv_apply]

private theorem lambdaMap_iter6 (u : ℍ[ℝ]) :
    lambdaMap (lambdaMap (lambdaMap (lambdaMap (lambdaMap (lambdaMap u))))) = u := by
  ext <;> simp [lambdaMap_mk]

/-- Restriction of `conjLambdaMap α` to an anti-automorphism `2·O ≃* (2·O)ᵐᵒᵖ` of the binary
octahedral group (`α = 1` recovers the anti-automorphism `λ` on `2·O`). -/
noncomputable def conjLambdaAntiEquivBinaryOct
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) :
    Quaternion.binaryOctahedralSubgroup ≃* (Quaternion.binaryOctahedralSubgroup)ᵐᵒᵖ where
  toFun q := MulOpposite.op
    (mulAutQBinaryOct α ⟨lambdaUnitary (mulAutQBinaryOct α⁻¹ q).1,
      lambdaUnitary_mem_binaryOct (mulAutQBinaryOct α⁻¹ q).2⟩)
  invFun q := mulAutQBinaryOct α
    ⟨lambdaUnitary (lambdaUnitary (lambdaUnitary (lambdaUnitary (lambdaUnitary
        (mulAutQBinaryOct α⁻¹ q.unop).1)))),
      lambdaUnitary_mem_binaryOct (lambdaUnitary_mem_binaryOct (lambdaUnitary_mem_binaryOct
        (lambdaUnitary_mem_binaryOct (lambdaUnitary_mem_binaryOct
          (mulAutQBinaryOct α⁻¹ q.unop).2))))⟩
  left_inv q := Subtype.ext (Subtype.ext (by
    simp only [MulOpposite.unop_op, coe_mulAutQBinaryOct, coe_mulAutQToUnitary, coe_lambdaUnitary,
      mulAutQToAlgEquiv_inv_apply, lambdaMap_iter6]
    exact inv_inv α ▸ mulAutQToAlgEquiv_inv_apply α⁻¹ (q.1 : ℍ[ℝ])))
  right_inv q := MulOpposite.unop_injective (Subtype.ext (Subtype.ext (by
    simp only [MulOpposite.unop_op, coe_mulAutQBinaryOct, coe_mulAutQToUnitary, coe_lambdaUnitary,
      mulAutQToAlgEquiv_inv_apply, lambdaMap_iter6]
    exact inv_inv α ▸ mulAutQToAlgEquiv_inv_apply α⁻¹ (q.unop.1 : ℍ[ℝ]))))
  map_mul' p q := MulOpposite.unop_injective (Subtype.ext (by simp [Subgroup.coe_mul, map_mul]))

@[simp] theorem coe_unop_conjLambdaAntiEquivBinaryOct
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (q : Quaternion.binaryOctahedralSubgroup) :
    (((conjLambdaAntiEquivBinaryOct α q).unop : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      conjLambdaMap α (q.1 : ℍ[ℝ]) := by
  change (mulAutQBinaryOct α ⟨lambdaUnitary (mulAutQBinaryOct α⁻¹ q).1, _⟩ : ℍ[ℝ]) = _
  rw [coe_mulAutQBinaryOct, coe_mulAutQToUnitary, coe_lambdaUnitary, coe_mulAutQBinaryOct,
    coe_mulAutQToUnitary, conjLambdaMap_def]

/-- Bundled `2·O` form of the canonical formula on `(1, unitIQ, unitJQ, unitKQ)` in `Q`: all four
valences `Φ_1(i), Φ_j(k), Φ_1(k), Φ_{i⁻¹}(j)` belong to `Quaternion.binaryOctahedralSubgroup` as
special elements (`IsSpecialBinaryOctahedral`), and applying the `2·O` anti-automorphism
`conjLambdaAntiEquivBinaryOct 1` (`= λ` on `2·O`) satisfies the canonical formula. -/
theorem canonicalFormula_basis_oct :
    ∃ (h1i : unitIQ ≠ 1) (h1ni : unitIQ ≠ negOneQ * 1)
      (hjk : unitKQ ≠ unitJQ) (hnjk : unitKQ ≠ negOneQ * unitJQ)
      (h1k : unitKQ ≠ 1) (h1nk : unitKQ ≠ negOneQ * 1)
      (hiij : unitJQ ≠ unitIQ⁻¹) (hniij : unitJQ ≠ negOneQ * unitIQ⁻¹),
      let φ₁ᵢ := valenceOct 1 unitIQ h1i h1ni
      let φⱼₖ := valenceOct unitJQ unitKQ hjk hnjk
      let φ₁ₖ := valenceOct 1 unitKQ h1k h1nk
      let φᵢⱼ := valenceOct unitIQ⁻¹ unitJQ hiij hniij
      IsSpecialBinaryOctahedral φ₁ᵢ.1 ∧ IsSpecialBinaryOctahedral φⱼₖ.1 ∧
        IsSpecialBinaryOctahedral φ₁ₖ.1 ∧ IsSpecialBinaryOctahedral φᵢⱼ.1 ∧
        jordanRatio (((conjLambdaAntiEquivBinaryOct 1 φ₁ᵢ).unop : unitary ℍ[ℝ]) : ℍ[ℝ])
          (((conjLambdaAntiEquivBinaryOct 1 φⱼₖ).unop : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          jordanRatio ((φ₁ₖ : unitary ℍ[ℝ]) : ℍ[ℝ]) ((φᵢⱼ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
  obtain ⟨⟨h1i, h1ni⟩, ⟨hjk, hnjk⟩, ⟨h1k, h1nk⟩, ⟨hiij, hniij⟩⟩ := basis_Q_nonantipodal
  refine ⟨h1i, h1ni, hjk, hnjk, h1k, h1nk, hiij, hniij,
    isSpecialBinaryOctahedral_valenceUnitary 1 unitIQ h1i h1ni,
    isSpecialBinaryOctahedral_valenceUnitary unitJQ unitKQ hjk hnjk,
    isSpecialBinaryOctahedral_valenceUnitary 1 unitKQ h1k h1nk,
    isSpecialBinaryOctahedral_valenceUnitary unitIQ⁻¹ unitJQ hiij hniij, ?_⟩
  have hi_inv : ((unitIQ⁻¹ : Quaternion.binaryDihedralUnitarySubgroup 2).1 : ℍ[ℝ]) =
      (Quaternion.basisI ℝ)⁻¹ := by
    rw [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star, coe_unitIQ_hm,
      inv_eq_normSq_inv_smul_star, Quaternion.normSq_basisI, inv_one, one_smul]
  simp only [coe_unop_conjLambdaAntiEquivBinaryOct, conjLambdaMap_one, coe_valenceOct,
    coe_valenceUnitary, lambdaMap_valence, coe_oneQ_hm, coe_unitIQ_hm, coe_unitJQ_hm,
    coe_unitKQ_hm, hi_inv]
  exact canonicalFormula_basis

/-- General `Aut(Q)`-equivariance of `CanonicalFormulaHolds`: applying `α ∈ MulAut Q` to
`(x, a, y, b)` conjugates `μ` by `mulAutQToAlgEquiv α`. -/
theorem canonicalFormulaHolds_conj_mulAutQ_iff (μ : ℍ[ℝ] → ℍ[ℝ])
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (x a y b : Quaternion.binaryDihedralUnitarySubgroup 2) :
    CanonicalFormulaHolds (fun q ↦ mulAutQToAlgEquiv α (μ (mulAutQToAlgEquiv α⁻¹ q)))
        (α x) (α a) (α y) (α b) ↔
      CanonicalFormulaHolds μ x a y b := by
  rw [canonicalFormulaHolds_iff, canonicalFormulaHolds_iff, ← map_inv, mulAutQ_nonantipodal_iff,
    mulAutQ_nonantipodal_iff, mulAutQ_nonantipodal_iff, mulAutQ_nonantipodal_iff]
  simp only [← mulAutQToAlgEquiv_coe_Q, mulAutQToAlgEquiv_inv_apply, ← mulAutQToAlgEquiv_valence,
    ← mulAutQToAlgEquiv_star, ← mulAutQToAlgEquiv_jordanRatio,
    (mulAutQToAlgEquiv α).injective.eq_iff]

/-- Orbit theorem for `Aut(Q)`: every `α ∈ MulAut Q` fixes `1 ∈ Q` (`map_one α`) and sends
`(1, i, j, k)` to `(1, α i, α j, α k)` satisfying `CanonicalFormulaHolds (conjLambdaMap α)`. -/
theorem canonicalFormulaHolds_mulAutQ_orbit
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) :
    CanonicalFormulaHolds (conjLambdaMap α) 1 (α unitIQ) (α unitJQ) (α unitKQ) := by
  rw [show (1 : Quaternion.binaryDihedralUnitarySubgroup 2) = α 1 from (map_one α).symm]
  exact (canonicalFormulaHolds_conj_mulAutQ_iff lambdaMap α 1 unitIQ unitJQ unitKQ).mpr
    canonicalFormulaHolds_lambdaMap_basis

/-- Action of `c3ActionQ (ofAdd 1)` (`σ = (ijk)`) on `(unitIQ, unitJQ, unitKQ)`. -/
theorem c3ActionQ_one_basis :
    c3ActionQ (Multiplicative.ofAdd 1) unitIQ = unitJQ ∧
      c3ActionQ (Multiplicative.ofAdd 1) unitJQ = unitKQ ∧
      c3ActionQ (Multiplicative.ofAdd 1) unitKQ = unitIQ := by
  obtain ⟨_, _, _, _, _, _, hi, hj, hk⟩ := conjIHom_conjJHom_sigmaIJK_basis
  exact ⟨Subtype.ext (Subtype.ext (by rw [coe_c3ActionQ_one, coe_unitIQ_hm, coe_unitJQ_hm, hi])),
    Subtype.ext (Subtype.ext (by rw [coe_c3ActionQ_one, coe_unitJQ_hm, coe_unitKQ_hm, hj])),
    Subtype.ext (Subtype.ext (by rw [coe_c3ActionQ_one, coe_unitKQ_hm, coe_unitIQ_hm, hk]))⟩

/-- Action of `c3ActionQ (ofAdd 2)` (`σ² = (ikj)`) on `(unitIQ, unitJQ, unitKQ)`. -/
theorem c3ActionQ_two_basis :
    c3ActionQ (Multiplicative.ofAdd 2) unitIQ = unitKQ ∧
      c3ActionQ (Multiplicative.ofAdd 2) unitJQ = unitIQ ∧
      c3ActionQ (Multiplicative.ofAdd 2) unitKQ = unitJQ := by
  obtain ⟨hi, hj, hk⟩ := c3ActionQ_one_basis
  rw [show (Multiplicative.ofAdd (2 : ZMod 3)) =
    Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 by rw [← ofAdd_add]; norm_num, map_mul]
  exact ⟨by simp [MulAut.mul_apply, hi, hj], by simp [MulAut.mul_apply, hj, hk],
    by simp [MulAut.mul_apply, hk, hi]⟩

/-- Specialization of `canonicalFormulaHolds_mulAutQ_orbit` to `c3ActionQ r` (`r ∈ C₃`). -/
theorem canonicalFormulaHolds_c3ActionQ (r : Multiplicative (ZMod 3)) :
    CanonicalFormulaHolds (conjLambdaMap (c3ActionQ r))
      1 (c3ActionQ r unitIQ) (c3ActionQ r unitJQ) (c3ActionQ r unitKQ) :=
  canonicalFormulaHolds_mulAutQ_orbit (c3ActionQ r)

/-- Reconciliation of cyclic variants fixing `x = 1`: the three cyclic permutations in
`C₃ ⊂ Σ₃ ⊂ Aut(Q)` reconcile `(1, i, j, k)`, `(1, j, k, i)`, and `(1, k, i, j)`. -/
theorem canonicalFormulaHolds_cyclic_variants :
    CanonicalFormulaHolds (conjLambdaMap (c3ActionQ (Multiplicative.ofAdd 0)))
        1 unitIQ unitJQ unitKQ ∧
      CanonicalFormulaHolds (conjLambdaMap (c3ActionQ (Multiplicative.ofAdd 1)))
        1 unitJQ unitKQ unitIQ ∧
      CanonicalFormulaHolds (conjLambdaMap (c3ActionQ (Multiplicative.ofAdd 2)))
        1 unitKQ unitIQ unitJQ := by
  obtain ⟨h1i, h1j, h1k⟩ := c3ActionQ_one_basis
  obtain ⟨h2i, h2j, h2k⟩ := c3ActionQ_two_basis
  exact ⟨by simpa using canonicalFormulaHolds_c3ActionQ (Multiplicative.ofAdd 0),
    by simpa [h1i, h1j, h1k] using canonicalFormulaHolds_c3ActionQ (Multiplicative.ofAdd 1),
    by simpa [h2i, h2j, h2k] using canonicalFormulaHolds_c3ActionQ (Multiplicative.ofAdd 2)⟩

end Papers.arxiv_2002_12813
