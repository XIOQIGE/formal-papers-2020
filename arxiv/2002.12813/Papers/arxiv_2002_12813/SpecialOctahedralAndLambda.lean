module

public import Papers.arxiv_2002_12813.BinaryPolyhedralUnits
public import Papers.arxiv_2002_12813.JordanAndRotations
public import Papers.arxiv_2002_12813.SmallGroupExtensions

/-!
# Special Elements of `2·O`, Algebra Extensions of `Aut(Q)`, and the Anti-Automorphism `λ`

This module formalizes the twenty-four special elements `2⁻¹/² (q₀ + q₁ i + q₂ j + q₃ k)` of the
binary octahedral group `2·O = A₂₄ ⊔ special24`, the inner conjugations `I, J`, the `C₃` cycle
`σ = (ijk)`, the anti-automorphism `λ = * I σ²` preserving `Q`, `2·T`, `IsSpecialBinaryOctahedral`,
and `2·O`, and the canonical extension of `MulAut Q` to `ℝ`-algebra automorphisms of `ℍ[ℝ]`.

## Main declarations

* `Papers.arxiv_2002_12813.IsSpecialBinaryOctahedral`,
  `isSpecialBinaryOctahedral_iff_card_two`,
  `isSpecialBinaryOctahedral_iff_mem_octahedral_notMem_tetrahedral`,
  `binaryOctahedralSubgroup_disjoint_union`, `natCard_isSpecialBinaryOctahedral`:
  the `24` special elements `2·O \ 2·T`.
* `Papers.arxiv_2002_12813.conjIHom`, `conjJHom`, `sigmaIJK`, `c3ActionQ`,
  `conjI_sigmaIJK_sq_sq`: inner conjugations `I, J` and `C₃` action `σ = (ijk)` with
  `(I σ²)² = J σ`.
* `Papers.arxiv_2002_12813.lambdaMap`, `lambdaMap_mul`, `lambdaMap_basis`, `lambdaUnitary`,
  `lambdaAntiEquivQ`, `lambdaAntiEquivBinaryOct`: the anti-automorphism `λ = * I σ²` on `ℍ[ℝ]`,
  `unitary ℍ[ℝ]`, `Q`, and `2·O`.
* `Papers.arxiv_2002_12813.mulAutQToAlgEquiv`, `mulAutQToAlgEquiv_coe_Q`,
  `mulAutQToAlgEquiv_star`, `mulAutQToAlgEquiv_jordanProd`, `mulAutQToAlgEquiv_jordanRatio`,
  `mulAutQToUnitary`, `mulAutQToUnitary_mem_special`: extension of `MulAut Q` to `ℍ[ℝ] ≃ₐ[ℝ] ℍ[ℝ]`
  preserving `star`, `jordanProd`, `jordanRatio`, and `IsSpecialBinaryOctahedral`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2002.12813v1`):
* §3.3 (lines 382–407): Exercise (i), (iii), and `λ = * I σ²`.
* §3.4.2 (lines 468–475): `IsSpecialBinaryOctahedral` and `2·O = A₂₄ ⊔ special24`.
* §4.2.1 (lines 557–559): preservation of special elements and Jordan ratios by `Aut(Q)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_12813

open scoped Quaternion

/-! ### 1. The 24 special elements of `2·O` -/

/-- A unit quaternion `q : unitary ℍ[ℝ]` is one of the 24 special elements of `2·O` if
`q = 2⁻¹/² (a₀ + a₁ i + a₂ j + a₃ k)` with `a₀, a₁, a₂, a₃ ∈ {-1, 0, 1}` and
`a₀² + a₁² + a₂² + a₃² = 2` (equivalently, exactly two coordinates are nonzero and equal `±1`). -/
def IsSpecialBinaryOctahedral (q : unitary ℍ[ℝ]) : Prop :=
  ∃ a₀ a₁ a₂ a₃ : ℤ,
    (a₀ = -1 ∨ a₀ = 0 ∨ a₀ = 1) ∧ (a₁ = -1 ∨ a₁ = 0 ∨ a₁ = 1) ∧
    (a₂ = -1 ∨ a₂ = 0 ∨ a₂ = 1) ∧ (a₃ = -1 ∨ a₃ = 0 ∨ a₃ = 1) ∧
    a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 2 ∧
    (q : ℍ[ℝ]) =
      (Real.sqrt 2)⁻¹ • ⟨(a₀ : ℝ), (a₁ : ℝ), (a₂ : ℝ), (a₃ : ℝ)⟩

theorem isSpecialBinaryOctahedral_def (q : unitary ℍ[ℝ]) :
    IsSpecialBinaryOctahedral q ↔
      ∃ a₀ a₁ a₂ a₃ : ℤ,
        (a₀ = -1 ∨ a₀ = 0 ∨ a₀ = 1) ∧ (a₁ = -1 ∨ a₁ = 0 ∨ a₁ = 1) ∧
        (a₂ = -1 ∨ a₂ = 0 ∨ a₂ = 1) ∧ (a₃ = -1 ∨ a₃ = 0 ∨ a₃ = 1) ∧
        a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 2 ∧
        (q : ℍ[ℝ]) =
          (Real.sqrt 2)⁻¹ • ⟨(a₀ : ℝ), (a₁ : ℝ), (a₂ : ℝ), (a₃ : ℝ)⟩ :=
  (Iff.rfl)

/-- Equivalent cardinality characterization of `IsSpecialBinaryOctahedral`:
`q = 2⁻¹/² (v 0 + v 1 · i + v 2 · j + v 3 · k)` with `v m ∈ {-1, 0, 1}` and exactly two
nonzero coordinates. -/
theorem isSpecialBinaryOctahedral_iff_card_two (q : unitary ℍ[ℝ]) :
    IsSpecialBinaryOctahedral q ↔
      ∃ v : Fin 4 → ℤ, (∀ m : Fin 4, v m = -1 ∨ v m = 0 ∨ v m = 1) ∧
        (Finset.univ.filter fun m : Fin 4 ↦ v m ≠ 0).card = 2 ∧
        (q : ℍ[ℝ]) =
          (Real.sqrt 2)⁻¹ • ⟨(v 0 : ℝ), (v 1 : ℝ), (v 2 : ℝ), (v 3 : ℝ)⟩ := by
  constructor
  · rintro ⟨a₀, a₁, a₂, a₃, h0, h1, h2, h3, hsum, hq⟩
    refine ⟨![a₀, a₁, a₂, a₃], fun m ↦ by fin_cases m <;> assumption, ?_, hq⟩
    rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
      rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
      first | decide | (exfalso; norm_num at hsum)
  · rintro ⟨v, hv, hcard, hq⟩
    have hind : ∀ m : Fin 4, v m ^ 2 = if v m ≠ 0 then (1 : ℤ) else 0 := fun m ↦ by
      rcases hv m with h | h | h <;> simp [h]
    have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 2 := by
      have hc : (∑ m : Fin 4, if v m ≠ 0 then (1 : ℤ) else 0) = 2 := by
        rw [Finset.card_filter] at hcard; exact_mod_cast hcard
      rw [Fin.sum_univ_four] at hc; rw [hind 0, hind 1, hind 2, hind 3]; exact hc
    exact ⟨v 0, v 1, v 2, v 3, hv 0, hv 1, hv 2, hv 3, hsum, hq⟩

private theorem inv_sqrt_two_eq_half_sqrt_two :
    (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [h2]
  linarith

private theorem unitary_neg_one_coe' : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := by
  rw [Unitary.coe_neg, OneMemClass.coe_one]

private theorem special_mul_octahedralGen_inv_mem_tet {q : unitary ℍ[ℝ]}
    (hq : IsSpecialBinaryOctahedral q) :
    q * Quaternion.octahedralGen⁻¹ ∈ Quaternion.binaryTetrahedralSubgroup := by
  obtain ⟨a₀, a₁, a₂, a₃, h0, h1, h2, h3, hsum, hval⟩ := hq
  rw [mem_binaryTetrahedralSubgroup_iff_hurwitz]
  have hprod : ((q * Quaternion.octahedralGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      ⟨((a₀ + a₁ : ℤ) : ℝ) / 2, ((a₁ - a₀ : ℤ) : ℝ) / 2,
        ((a₂ - a₃ : ℤ) : ℝ) / 2, ((a₃ + a₂ : ℤ) : ℝ) / 2⟩ := by
    rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, hval,
      Quaternion.coe_octahedralGen, inv_sqrt_two_eq_half_sqrt_two]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext <;> simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      smul_eq_mul] <;> push_cast <;> ring_nf <;> rw [hsq] <;> ring
  rw [hprod, mem_hurwitzSubring_iff_coords]
  by_cases hev : (a₀ + a₁) % 2 = 0
  · left
    refine ⟨⟨(a₀ + a₁) / 2, ?_⟩, ⟨(a₁ - a₀) / 2, ?_⟩, ⟨(a₂ - a₃) / 2, ?_⟩, ⟨(a₃ + a₂) / 2, ?_⟩⟩
    all_goals
      rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
        rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
        first | (norm_num; done) | omega
  · right
    refine ⟨⟨(a₀ + a₁ - 1) / 2, ?_⟩, ⟨(a₁ - a₀ - 1) / 2, ?_⟩, ⟨(a₂ - a₃ - 1) / 2, ?_⟩,
      ⟨(a₃ + a₂ - 1) / 2, ?_⟩⟩
    all_goals
      rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
        rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
        first | (norm_num; done) | omega

private theorem special_of_mem_tet_mul_octahedralGen {t : unitary ℍ[ℝ]}
    (ht : t ∈ Quaternion.binaryTetrahedralSubgroup) :
    IsSpecialBinaryOctahedral (t * Quaternion.octahedralGen) := by
  have hmul_eq : ∀ b₀ b₁ b₂ b₃ : ℤ,
      (t : ℍ[ℝ]) = ⟨(b₀ : ℝ) / 2, (b₁ : ℝ) / 2, (b₂ : ℝ) / 2, (b₃ : ℝ) / 2⟩ →
      ((t * Quaternion.octahedralGen : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        (Real.sqrt 2)⁻¹ •
          ⟨((b₀ - b₁ : ℤ) : ℝ) / 2, ((b₀ + b₁ : ℤ) : ℝ) / 2,
            ((b₂ + b₃ : ℤ) : ℝ) / 2, ((b₃ - b₂ : ℤ) : ℝ) / 2⟩ := by
    intro b₀ b₁ b₂ b₃ hteq
    rw [Submonoid.coe_mul, hteq, Quaternion.coe_octahedralGen]
    ext <;> simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, smul_eq_mul] <;>
      push_cast <;> ring_nf <;> simp only [inv_sqrt_two_eq_half_sqrt_two] <;> ring
  rcases (mem_binaryTetrahedralSubgroup_iff_coords t).mp ht with htQ | ⟨h0, h1, h2, h3⟩
  · rcases (mem_binaryDihedralUnitarySubgroup_two_iff_cases t).mp htQ with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 1, 0, 0, by decide, by decide, by decide, by decide, by decide,
        by simpa using hmul_eq 2 0 0 0 (by ext <;> simp)⟩
    · exact ⟨-1, -1, 0, 0, by decide, by decide, by decide, by decide, by decide,
        by simpa using hmul_eq (-2) 0 0 0 (by ext <;> simp [unitary_neg_one_coe'])⟩
    · exact ⟨-1, 1, 0, 0, by decide, by decide, by decide, by decide, by decide,
        by simpa using hmul_eq 0 2 0 0 (by ext <;> simp)⟩
    · exact ⟨1, -1, 0, 0, by decide, by decide, by decide, by decide, by decide,
        by simpa using hmul_eq 0 (-2) 0 0 (by ext <;> simp [Unitary.coe_neg])⟩
    · exact ⟨0, 0, 1, -1, by decide, by decide, by decide, by decide, by decide,
        by simpa using hmul_eq 0 0 2 0 (by ext <;> simp)⟩
    · exact ⟨0, 0, -1, 1, by decide, by decide, by decide, by decide, by decide,
        by simpa using hmul_eq 0 0 (-2) 0 (by ext <;> simp [Unitary.coe_neg])⟩
    · exact ⟨0, 0, 1, 1, by decide, by decide, by decide, by decide, by decide,
        by simpa using hmul_eq 0 0 0 2 (by ext <;> simp)⟩
    · exact ⟨0, 0, -1, -1, by decide, by decide, by decide, by decide, by decide,
        by simpa using hmul_eq 0 0 0 (-2) (by ext <;> simp [Unitary.coe_neg])⟩
  · have hcase : ∀ x : ℝ, |x| = 1 / 2 → ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ x = (s : ℝ) / 2 := by
      intro x hx
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hx with h | h
      exacts [⟨1, Or.inl rfl, by norm_num [h]⟩, ⟨-1, Or.inr rfl, by norm_num [h]⟩]
    obtain ⟨s₀, hs0, hx0⟩ := hcase _ h0
    obtain ⟨s₁, hs1, hx1⟩ := hcase _ h1
    obtain ⟨s₂, hs2, hx2⟩ := hcase _ h2
    obtain ⟨s₃, hs3, hx3⟩ := hcase _ h3
    have hmul' := hmul_eq s₀ s₁ s₂ s₃ (by ext <;> assumption)
    refine ⟨(s₀ - s₁) / 2, (s₀ + s₁) / 2, (s₂ + s₃) / 2, (s₃ - s₂) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> decide
    · rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> decide
    · rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> decide
    · rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> decide
    · rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> decide
    · rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
        (rw [hmul']; congr 1; ext <;> norm_num)

private theorem coord_sq_eq_half_impossible (x : ℝ) (a : ℤ)
    (ha : a = -1 ∨ a = 1) (hx : x = (Real.sqrt 2)⁻¹ * (a : ℝ))
    (hmem : (∃ m : ℤ, x = m) ∨ (∃ m : ℤ, x = (2 * (m : ℝ) + 1) / 2)) : False := by
  have hxsq : x ^ 2 = 1 / 2 := by
    rw [hx, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    rcases ha with rfl | rfl <;> norm_num
  rcases hmem with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 2 * m ^ 2 = 1 := by exact_mod_cast (by linarith : (2 * m ^ 2 : ℝ) = 1)
    omega
  · have hmr : ((2 * m + 1 : ℤ) : ℝ) ^ 2 = 2 := by push_cast; linarith
    have hm : (2 * m + 1) ^ 2 = 2 := by exact_mod_cast hmr
    have hb : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ 1 ≤ m := by omega
    rcases hb with h | rfl | rfl | h <;> nlinarith

/-- Characterization of the 24 special elements of `2·O`: `IsSpecialBinaryOctahedral q` holds if
and only if `q ∈ 2·O` and `q ∉ 2·T`. -/
theorem isSpecialBinaryOctahedral_iff_mem_octahedral_notMem_tetrahedral (q : unitary ℍ[ℝ]) :
    IsSpecialBinaryOctahedral q ↔
      q ∈ Quaternion.binaryOctahedralSubgroup ∧ q ∉ Quaternion.binaryTetrahedralSubgroup := by
  constructor
  · intro hq
    refine ⟨Quaternion.mem_binaryOctahedralSubgroup_iff.mpr
      (Or.inr (special_mul_octahedralGen_inv_mem_tet hq)), fun htet ↦ ?_⟩
    obtain ⟨a₀, a₁, a₂, a₃, h0, h1, h2, h3, hsum, hval⟩ := hq
    have hhur := (mem_binaryTetrahedralSubgroup_iff_hurwitz q).mp htet
    rw [mem_hurwitzSubring_iff_coords] at hhur
    have h0' := congrArg QuaternionAlgebra.re hval
    have h1' := congrArg QuaternionAlgebra.imI hval
    have h2' := congrArg QuaternionAlgebra.imJ hval
    have h3' := congrArg QuaternionAlgebra.imK hval
    simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul] at h0' h1' h2' h3'
    have hcoords : ((∃ n : ℤ, (q : ℍ[ℝ]).re = n) ∨
          (∃ n : ℤ, (q : ℍ[ℝ]).re = (2 * (n : ℝ) + 1) / 2)) ∧
        ((∃ n : ℤ, (q : ℍ[ℝ]).imI = n) ∨
          (∃ n : ℤ, (q : ℍ[ℝ]).imI = (2 * (n : ℝ) + 1) / 2)) ∧
        ((∃ n : ℤ, (q : ℍ[ℝ]).imJ = n) ∨
          (∃ n : ℤ, (q : ℍ[ℝ]).imJ = (2 * (n : ℝ) + 1) / 2)) ∧
        ((∃ n : ℤ, (q : ℍ[ℝ]).imK = n) ∨
          (∃ n : ℤ, (q : ℍ[ℝ]).imK = (2 * (n : ℝ) + 1) / 2)) := by
      rcases hhur with ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩
      · exact ⟨Or.inl r0, Or.inl r1, Or.inl r2, Or.inl r3⟩
      · exact ⟨Or.inr r0, Or.inr r1, Or.inr r2, Or.inr r3⟩
    rcases h0 with rfl | rfl | rfl
    · exact coord_sq_eq_half_impossible _ (-1) (Or.inl rfl) h0' hcoords.1
    · rcases h1 with rfl | rfl | rfl
      · exact coord_sq_eq_half_impossible _ (-1) (Or.inl rfl) h1' hcoords.2.1
      · rcases h2 with rfl | rfl | rfl
        · exact coord_sq_eq_half_impossible _ (-1) (Or.inl rfl) h2' hcoords.2.2.1
        · rcases h3 with rfl | rfl | rfl <;> norm_num at hsum
        · exact coord_sq_eq_half_impossible _ 1 (Or.inr rfl) h2' hcoords.2.2.1
      · exact coord_sq_eq_half_impossible _ 1 (Or.inr rfl) h1' hcoords.2.1
    · exact coord_sq_eq_half_impossible _ 1 (Or.inr rfl) h0' hcoords.1
  · rintro ⟨hqO, hqnot⟩
    have htet : q * Quaternion.octahedralGen⁻¹ ∈ Quaternion.binaryTetrahedralSubgroup :=
      (Quaternion.mem_binaryOctahedralSubgroup_iff.mp hqO).resolve_left hqnot
    simpa [mul_assoc] using special_of_mem_tet_mul_octahedralGen htet

/-- Disjoint decomposition `2·O = 2·T ⊔ special24`. -/
theorem binaryOctahedralSubgroup_disjoint_union (q : unitary ℍ[ℝ]) :
    q ∈ Quaternion.binaryOctahedralSubgroup ↔
      Xor (q ∈ Quaternion.binaryTetrahedralSubgroup) (IsSpecialBinaryOctahedral q) := by
  rw [Xor, isSpecialBinaryOctahedral_iff_mem_octahedral_notMem_tetrahedral]
  constructor
  · intro hqO
    by_cases ht : q ∈ Quaternion.binaryTetrahedralSubgroup
    · exact Or.inl ⟨ht, fun h ↦ h.2 ht⟩
    · exact Or.inr ⟨⟨hqO, ht⟩, ht⟩
  · rintro (⟨ht, _⟩ | ⟨⟨hqO, _⟩, _⟩)
    · exact Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup ht
    · exact hqO

/-- There are exactly `24` special elements in `2·O`. -/
theorem natCard_isSpecialBinaryOctahedral :
    Nat.card {q : unitary ℍ[ℝ] // IsSpecialBinaryOctahedral q} = 24 := by
  let e : {q : unitary ℍ[ℝ] // IsSpecialBinaryOctahedral q} ≃
      Quaternion.binaryTetrahedralSubgroup :=
    { toFun := fun q ↦ ⟨q.1 * Quaternion.octahedralGen⁻¹,
        special_mul_octahedralGen_inv_mem_tet q.2⟩
      invFun := fun t ↦ ⟨t.1 * Quaternion.octahedralGen,
        special_of_mem_tet_mul_octahedralGen t.2⟩
      left_inv := fun q ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun t ↦ Subtype.ext (by simp [mul_assoc]) }
  rw [Nat.card_congr e, Quaternion.natCard_binaryTetrahedralSubgroup]

/-! ### 2. Automorphisms `I, J`, `C₃` cycle `σ = (ijk)`, and anti-automorphism `λ = * I σ²` -/

/-- The inner conjugation algebra automorphism `I : q ↦ i * q * i⁻¹` fixing `i` and negating
`j, k`. -/
noncomputable def conjIHom : ℍ[ℝ] ≃ₐ[ℝ] ℍ[ℝ] where
  toFun q := ⟨q.re, q.imI, -q.imJ, -q.imK⟩
  invFun q := ⟨q.re, q.imI, -q.imJ, -q.imK⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' u v := by ext <;> simp <;> ring
  map_add' u v := by ext <;> simp <;> ring
  commutes' r := by ext <;> simp

/-- The inner conjugation algebra automorphism `J : q ↦ j * q * j⁻¹` fixing `j` and negating
`i, k`. -/
noncomputable def conjJHom : ℍ[ℝ] ≃ₐ[ℝ] ℍ[ℝ] where
  toFun q := ⟨q.re, -q.imI, q.imJ, -q.imK⟩
  invFun q := ⟨q.re, -q.imI, q.imJ, -q.imK⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' u v := by ext <;> simp <;> ring
  map_add' u v := by ext <;> simp <;> ring
  commutes' r := by ext <;> simp

/-- The cyclic `C₃` algebra automorphism `σ = (ijk)` sending `i ↦ j ↦ k ↦ i`. -/
noncomputable def sigmaIJK : ℍ[ℝ] ≃ₐ[ℝ] ℍ[ℝ] where
  toFun q := ⟨q.re, q.imK, q.imI, q.imJ⟩
  invFun q := ⟨q.re, q.imJ, q.imK, q.imI⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' u v := by ext <;> simp <;> ring
  map_add' u v := by ext <;> simp
  commutes' r := by ext <;> simp

@[simp] theorem sigmaIJK_apply (q : ℍ[ℝ]) : sigmaIJK q = ⟨q.re, q.imK, q.imI, q.imJ⟩ := (rfl)
@[simp] theorem conjIHom_apply (q : ℍ[ℝ]) : conjIHom q = ⟨q.re, q.imI, -q.imJ, -q.imK⟩ := (rfl)
@[simp] theorem conjJHom_apply (q : ℍ[ℝ]) : conjJHom q = ⟨q.re, -q.imI, q.imJ, -q.imK⟩ := (rfl)

/-- `I` fixes `i` and negates `j, k`, `J` fixes `j` and negates `i, k`, and `σ = (ijk)` cycles
`i ↦ j ↦ k ↦ i`. -/
theorem conjIHom_conjJHom_sigmaIJK_basis :
    conjIHom (Quaternion.basisI ℝ) = Quaternion.basisI ℝ ∧
      conjIHom (Quaternion.basisJ ℝ) = -Quaternion.basisJ ℝ ∧
      conjIHom (Quaternion.basisK ℝ) = -Quaternion.basisK ℝ ∧
      conjJHom (Quaternion.basisI ℝ) = -Quaternion.basisI ℝ ∧
      conjJHom (Quaternion.basisJ ℝ) = Quaternion.basisJ ℝ ∧
      conjJHom (Quaternion.basisK ℝ) = -Quaternion.basisK ℝ ∧
      sigmaIJK (Quaternion.basisI ℝ) = Quaternion.basisJ ℝ ∧
      sigmaIJK (Quaternion.basisJ ℝ) = Quaternion.basisK ℝ ∧
      sigmaIJK (Quaternion.basisK ℝ) = Quaternion.basisI ℝ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- `σ³ = id` on `ℍ[ℝ]`. -/
theorem sigmaIJK_cube (q : ℍ[ℝ]) : sigmaIJK (sigmaIJK (sigmaIJK q)) = q := by
  ext <;> simp

private theorem sigmaIJK_mem_unitary {q : ℍ[ℝ]} (hq : q ∈ unitary ℍ[ℝ]) :
    sigmaIJK q ∈ unitary ℍ[ℝ] := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one] at hq ⊢
  rw [Quaternion.normSq_def'] at hq ⊢
  simp only [sigmaIJK_apply]; linarith

private noncomputable def sigmaUnitary : MulAut (unitary ℍ[ℝ]) where
  toFun q := ⟨sigmaIJK q.1, sigmaIJK_mem_unitary q.2⟩
  invFun q := ⟨sigmaIJK.symm q.1, by
    rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']
    have hq := (Quaternion.mem_unitary_iff_normSq_eq_one q.1).mp q.2
    rw [Quaternion.normSq_def'] at hq
    change q.1.re ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 + q.1.imI ^ 2 = 1; linarith⟩
  left_inv q := Subtype.ext (sigmaIJK.symm_apply_apply q.1)
  right_inv q := Subtype.ext (sigmaIJK.apply_symm_apply q.1)
  map_mul' p q := Subtype.ext (sigmaIJK.map_mul p.1 q.1)

private theorem sigmaUnitary_mem_Q {q : unitary ℍ[ℝ]}
    (hq : q ∈ Quaternion.binaryDihedralUnitarySubgroup 2) :
    sigmaUnitary q ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := by
  rw [mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz,
    mem_lipschitzSubring_real_iff_coords] at hq ⊢
  obtain ⟨h0, h1, h2, h3⟩ := hq; exact ⟨h0, h3, h1, h2⟩

private theorem sigmaUnitary_pow_three : sigmaUnitary ^ 3 = 1 := by
  ext x
  exacts [congrArg QuaternionAlgebra.re (sigmaIJK_cube x.1),
    congrArg QuaternionAlgebra.imI (sigmaIJK_cube x.1),
    congrArg QuaternionAlgebra.imJ (sigmaIJK_cube x.1),
    congrArg QuaternionAlgebra.imK (sigmaIJK_cube x.1)]

private noncomputable def sigmaQ : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2) where
  toFun q := ⟨sigmaUnitary q.1, sigmaUnitary_mem_Q q.2⟩
  invFun q := ⟨(sigmaUnitary ^ 2) q.1, sigmaUnitary_mem_Q (sigmaUnitary_mem_Q q.2)⟩
  left_inv q := Subtype.ext <| by
    change (sigmaUnitary ^ 3) q.1 = q.1; rw [sigmaUnitary_pow_three]; rfl
  right_inv q := Subtype.ext <| by
    change (sigmaUnitary ^ 3) q.1 = q.1; rw [sigmaUnitary_pow_three]; rfl
  map_mul' p q := Subtype.ext (map_mul sigmaUnitary p.1 q.1)

private theorem sigmaQ_pow_three : sigmaQ ^ 3 = 1 := by
  ext q
  exacts [congrArg QuaternionAlgebra.re (sigmaIJK_cube q.1.1),
    congrArg QuaternionAlgebra.imI (sigmaIJK_cube q.1.1),
    congrArg QuaternionAlgebra.imJ (sigmaIJK_cube q.1.1),
    congrArg QuaternionAlgebra.imK (sigmaIJK_cube q.1.1)]

/-- The `C₃` automorphism action on `Q` sending `ofAdd 1 ↦ σ = (ijk)`. -/
noncomputable def c3ActionQ :
    Multiplicative (ZMod 3) →* MulAut (Quaternion.binaryDihedralUnitarySubgroup 2) where
  toFun r := sigmaQ ^ (Multiplicative.toAdd r).val
  map_one' := by simp
  map_mul' a b := by
    have hmod : ∀ n : ℕ, sigmaQ ^ n = sigmaQ ^ (n % 3) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, sigmaQ_pow_three,
        one_pow, one_mul]
    rw [toAdd_mul, ZMod.val_add, ← pow_add, ← hmod]

@[simp]
theorem coe_c3ActionQ_one (q : Quaternion.binaryDihedralUnitarySubgroup 2) :
    ((c3ActionQ (Multiplicative.ofAdd 1) q : unitary ℍ[ℝ]) : ℍ[ℝ]) = sigmaIJK (q.1 : ℍ[ℝ]) := by
  change (((sigmaQ ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))).val) q :
    unitary ℍ[ℝ]) : ℍ[ℝ]) = sigmaIJK (q.1 : ℍ[ℝ])
  rw [toAdd_ofAdd, show (1 : ZMod 3).val = 1 from rfl, pow_one]
  rfl

/-- `(I σ²) · (I σ²) = J σ` as algebra automorphisms of `ℍ[ℝ]`. -/
theorem conjI_sigmaIJK_sq_sq (q : ℍ[ℝ]) :
    conjIHom (sigmaIJK (sigmaIJK (conjIHom (sigmaIJK (sigmaIJK q))))) =
      conjJHom (sigmaIJK q) := by
  ext <;> simp

/-- The canonical anti-automorphism `λ = * I σ²` of `ℍ[ℝ]` (`λ(q₀, q₁, q₂, q₃) =
(q₀, -q₂, q₃, q₁)`). -/
noncomputable def lambdaMap (q : ℍ[ℝ]) : ℍ[ℝ] :=
  star (conjIHom (sigmaIJK (sigmaIJK q)))

theorem lambdaMap_def (q : ℍ[ℝ]) : lambdaMap q = star (conjIHom (sigmaIJK (sigmaIJK q))) :=
  (rfl)

/-- Coordinate formula for `λ = * I σ²` on `ℍ[ℝ]`: `λ(q) = (q.re, -q.imJ, q.imK, q.imI)`. -/
theorem lambdaMap_mk (q : ℍ[ℝ]) : lambdaMap q = ⟨q.re, -q.imJ, q.imK, q.imI⟩ := by
  ext <;> simp [lambdaMap]

@[simp] theorem lambdaMap_zero : lambdaMap 0 = 0 := by ext <;> simp [lambdaMap_mk]
@[simp] theorem lambdaMap_one : lambdaMap 1 = 1 := by ext <;> simp [lambdaMap_mk]
@[simp] theorem lambdaMap_add (u v : ℍ[ℝ]) : lambdaMap (u + v) = lambdaMap u + lambdaMap v := by
  ext <;> simp [lambdaMap_mk]; ring
@[simp] theorem lambdaMap_neg (q : ℍ[ℝ]) : lambdaMap (-q) = -lambdaMap q := by
  ext <;> simp [lambdaMap_mk]
@[simp] theorem lambdaMap_sub (u v : ℍ[ℝ]) : lambdaMap (u - v) = lambdaMap u - lambdaMap v := by
  ext <;> simp [lambdaMap_mk, sub_eq_add_neg]; ring
@[simp] theorem lambdaMap_smul (r : ℝ) (q : ℍ[ℝ]) : lambdaMap (r • q) = r • lambdaMap q := by
  ext <;> simp [lambdaMap_mk]
@[simp] theorem lambdaMap_star (q : ℍ[ℝ]) : lambdaMap (star q) = star (lambdaMap q) := by
  ext <;> simp [lambdaMap_mk]

/-- `lambdaMap` is an anti-multiplicative homomorphism: `λ(u * v) = λ(v) * λ(u)`. -/
@[simp] theorem lambdaMap_mul (u v : ℍ[ℝ]) : lambdaMap (u * v) = lambdaMap v * lambdaMap u := by
  rw [lambdaMap_def, map_mul, map_mul, map_mul, star_mul]; rfl

@[simp] theorem normSq_lambdaMap (q : ℍ[ℝ]) :
    Quaternion.normSq (lambdaMap q) = Quaternion.normSq q := by
  rw [Quaternion.normSq_def', Quaternion.normSq_def', lambdaMap_mk]; ring

/-- On the quaternion imaginary units, `λ(i) = k`, `λ(j) = -i`, and `λ(k) = j`. -/
theorem lambdaMap_basis :
    lambdaMap (Quaternion.basisI ℝ) = Quaternion.basisK ℝ ∧
      lambdaMap (Quaternion.basisJ ℝ) = -Quaternion.basisI ℝ ∧
      lambdaMap (Quaternion.basisK ℝ) = Quaternion.basisJ ℝ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [lambdaMap_mk]

/-- `λ` restricts to a map on unit quaternions `unitary ℍ[ℝ]`. -/
noncomputable def lambdaUnitary (q : unitary ℍ[ℝ]) : unitary ℍ[ℝ] :=
  ⟨lambdaMap q.1, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr <| by
    rw [normSq_lambdaMap, (Quaternion.mem_unitary_iff_normSq_eq_one q.1).mp q.2]⟩

@[simp] theorem coe_lambdaUnitary (q : unitary ℍ[ℝ]) : (lambdaUnitary q : ℍ[ℝ]) = lambdaMap q.1 :=
  (rfl)
@[simp] theorem lambdaUnitary_mul (p q : unitary ℍ[ℝ]) :
    lambdaUnitary (p * q) = lambdaUnitary q * lambdaUnitary p :=
  Subtype.ext (lambdaMap_mul p.1 q.1)

/-- `lambdaUnitary` preserves the Lipschitz unit group `Q`. -/
theorem lambdaUnitary_mem_Q {q : unitary ℍ[ℝ]}
    (hq : q ∈ Quaternion.binaryDihedralUnitarySubgroup 2) :
    lambdaUnitary q ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := by
  rw [mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz,
    mem_lipschitzSubring_real_iff_coords] at hq ⊢
  obtain ⟨⟨a₀, h0⟩, ⟨a₁, h1⟩, ⟨a₂, h2⟩, ⟨a₃, h3⟩⟩ := hq
  rw [coe_lambdaUnitary, lambdaMap_mk]
  exact ⟨⟨a₀, h0⟩, ⟨-a₂, by simp [h2]⟩, ⟨a₃, h3⟩, ⟨a₁, h1⟩⟩

/-- `lambdaUnitary` preserves the binary tetrahedral group `2·T`. -/
theorem lambdaUnitary_mem_binaryTet {q : unitary ℍ[ℝ]}
    (hq : q ∈ Quaternion.binaryTetrahedralSubgroup) :
    lambdaUnitary q ∈ Quaternion.binaryTetrahedralSubgroup := by
  rw [mem_binaryTetrahedralSubgroup_iff_coords] at hq ⊢
  rcases hq with hQ | ⟨h0, h1, h2, h3⟩
  · exact Or.inl (lambdaUnitary_mem_Q hQ)
  · right; simp only [coe_lambdaUnitary, lambdaMap_mk, abs_neg]; exact ⟨h0, h2, h3, h1⟩

/-- `lambdaUnitary` preserves the `24` special elements of `2·O`. -/
theorem lambdaUnitary_mem_special {q : unitary ℍ[ℝ]} (hq : IsSpecialBinaryOctahedral q) :
    IsSpecialBinaryOctahedral (lambdaUnitary q) := by
  obtain ⟨a₀, a₁, a₂, a₃, h0, h1, h2, h3, hsum, hval⟩ := hq
  have ha2 : -a₂ = -1 ∨ -a₂ = 0 ∨ -a₂ = 1 := by rcases h2 with rfl | rfl | rfl <;> simp
  refine ⟨a₀, -a₂, a₃, a₁, h0, ha2, h3, h1, by linarith, ?_⟩
  rw [coe_lambdaUnitary, hval, lambdaMap_smul, lambdaMap_mk]
  congr 1; ext <;> simp

/-- `lambdaUnitary` preserves the binary octahedral group `2·O`. -/
theorem lambdaUnitary_mem_binaryOct {q : unitary ℍ[ℝ]}
    (hq : q ∈ Quaternion.binaryOctahedralSubgroup) :
    lambdaUnitary q ∈ Quaternion.binaryOctahedralSubgroup := by
  rcases (binaryOctahedralSubgroup_disjoint_union q).mp hq with ⟨hT, _⟩ | ⟨hS, _⟩
  · exact Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup
      (lambdaUnitary_mem_binaryTet hT)
  · exact (isSpecialBinaryOctahedral_iff_mem_octahedral_notMem_tetrahedral _).mp
      (lambdaUnitary_mem_special hS) |>.1

/-- `λ` as an anti-automorphism `Q ≃* Qᵐᵒᵖ`. -/
noncomputable def lambdaAntiEquivQ :
    Quaternion.binaryDihedralUnitarySubgroup 2 ≃*
      (Quaternion.binaryDihedralUnitarySubgroup 2)ᵐᵒᵖ where
  toFun q := MulOpposite.op ⟨lambdaUnitary q.1, lambdaUnitary_mem_Q q.2⟩
  invFun q :=
    ⟨lambdaUnitary (lambdaUnitary (lambdaUnitary (lambdaUnitary (lambdaUnitary q.unop.1)))),
      lambdaUnitary_mem_Q (lambdaUnitary_mem_Q
        (lambdaUnitary_mem_Q (lambdaUnitary_mem_Q
          (lambdaUnitary_mem_Q q.unop.2))))⟩
  left_inv q := Subtype.ext (Subtype.ext (by ext <;> simp [lambdaMap_mk]))
  right_inv q := MulOpposite.unop_injective
    (Subtype.ext (Subtype.ext (by ext <;> simp [lambdaMap_mk])))
  map_mul' p q := MulOpposite.unop_injective (Subtype.ext (lambdaUnitary_mul p.1 q.1))

/-- `λ` as an anti-automorphism `2·O ≃* (2·O)ᵐᵒᵖ`. -/
noncomputable def lambdaAntiEquivBinaryOct :
    Quaternion.binaryOctahedralSubgroup ≃* (Quaternion.binaryOctahedralSubgroup)ᵐᵒᵖ where
  toFun q := MulOpposite.op ⟨lambdaUnitary q.1, lambdaUnitary_mem_binaryOct q.2⟩
  invFun q :=
    ⟨lambdaUnitary (lambdaUnitary (lambdaUnitary (lambdaUnitary (lambdaUnitary q.unop.1)))),
      lambdaUnitary_mem_binaryOct (lambdaUnitary_mem_binaryOct
        (lambdaUnitary_mem_binaryOct (lambdaUnitary_mem_binaryOct
          (lambdaUnitary_mem_binaryOct q.unop.2))))⟩
  left_inv q := Subtype.ext (Subtype.ext (by ext <;> simp [lambdaMap_mk]))
  right_inv q := MulOpposite.unop_injective
    (Subtype.ext (Subtype.ext (by ext <;> simp [lambdaMap_mk])))
  map_mul' p q := MulOpposite.unop_injective (Subtype.ext (lambdaUnitary_mul p.1 q.1))

/-! ### 3. Extension of `MulAut Q` to `ℝ`-algebra automorphisms of `ℍ[ℝ]` -/

private noncomputable def mulAutQLinearFun
    (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  q.re • (1 : ℍ[ℝ]) +
    q.imI • ((α unitIQ : unitary ℍ[ℝ]) : ℍ[ℝ]) +
    q.imJ • ((α unitJQ : unitary ℍ[ℝ]) : ℍ[ℝ]) +
    q.imK • ((α unitKQ : unitary ℍ[ℝ]) : ℍ[ℝ])

private theorem mulAutQ_im_relations (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) :
    let u : ℍ[ℝ] := ((α unitIQ : unitary ℍ[ℝ]) : ℍ[ℝ])
    let v : ℍ[ℝ] := ((α unitJQ : unitary ℍ[ℝ]) : ℍ[ℝ])
    let w : ℍ[ℝ] := ((α unitKQ : unitary ℍ[ℝ]) : ℍ[ℝ])
    u * u = -1 ∧ v * v = -1 ∧ w * w = -1 ∧
      u * v = w ∧ v * u = -w ∧
      v * w = u ∧ w * v = -u ∧
      w * u = v ∧ u * w = -v := by
  have hval : ∀ (x y : Quaternion.binaryDihedralUnitarySubgroup 2), x = y →
      ((x : unitary ℍ[ℝ]) : ℍ[ℝ]) = ((y : unitary ℍ[ℝ]) : ℍ[ℝ]) := fun _ _ h ↦ by rw [h]
  have hneg : ∀ x : Quaternion.binaryDihedralUnitarySubgroup 2,
      ((α (negOneQ * x) : unitary ℍ[ℝ]) : ℍ[ℝ]) = -((α x : unitary ℍ[ℝ]) : ℍ[ℝ]) := fun x ↦ by
    rw [map_mul, mulAutQ_negOneQ]
    simp [Subgroup.coe_mul, Unitary.coe_neg]
  have hmk : ∀ {x y : Quaternion.binaryDihedralUnitarySubgroup 2},
      ((x : unitary ℍ[ℝ]) : ℍ[ℝ]) = ((y : unitary ℍ[ℝ]) : ℍ[ℝ]) → x = y :=
    fun h ↦ Subtype.ext (Subtype.ext h)
  have hi2 : unitIQ * unitIQ = negOneQ := hmk (by ext <;> simp [unitary_neg_one_coe'])
  have hj2 : unitJQ * unitJQ = negOneQ := hmk (by ext <;> simp [unitary_neg_one_coe'])
  have hk2 : unitKQ * unitKQ = negOneQ := hmk (by ext <;> simp [unitary_neg_one_coe'])
  have hij : unitIQ * unitJQ = unitKQ := hmk (by ext <;> simp)
  have hji : unitJQ * unitIQ = negOneQ * unitKQ :=
    hmk (by ext <;> simp [Subgroup.coe_mul, Unitary.coe_neg])
  have hjk : unitJQ * unitKQ = unitIQ := hmk (by ext <;> simp)
  have hkj : unitKQ * unitJQ = negOneQ * unitIQ :=
    hmk (by ext <;> simp [Subgroup.coe_mul, Unitary.coe_neg])
  have hki : unitKQ * unitIQ = unitJQ := hmk (by ext <;> simp)
  have hik : unitIQ * unitKQ = negOneQ * unitJQ :=
    hmk (by ext <;> simp [Subgroup.coe_mul, Unitary.coe_neg])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Subgroup.coe_mul, unitary_neg_one_coe'] using
      hval (α unitIQ * α unitIQ) negOneQ (by rw [← map_mul, hi2, mulAutQ_negOneQ])
  · simpa [Subgroup.coe_mul, unitary_neg_one_coe'] using
      hval (α unitJQ * α unitJQ) negOneQ (by rw [← map_mul, hj2, mulAutQ_negOneQ])
  · simpa [Subgroup.coe_mul, unitary_neg_one_coe'] using
      hval (α unitKQ * α unitKQ) negOneQ (by rw [← map_mul, hk2, mulAutQ_negOneQ])
  · simpa [Subgroup.coe_mul] using hval (α unitIQ * α unitJQ) (α unitKQ) (by rw [← map_mul, hij])
  · simpa [Subgroup.coe_mul] using
      (hval (α unitJQ * α unitIQ) (α (negOneQ * unitKQ)) (by rw [← map_mul, hji])).trans
        (hneg unitKQ)
  · simpa [Subgroup.coe_mul] using hval (α unitJQ * α unitKQ) (α unitIQ) (by rw [← map_mul, hjk])
  · simpa [Subgroup.coe_mul] using
      (hval (α unitKQ * α unitJQ) (α (negOneQ * unitIQ)) (by rw [← map_mul, hkj])).trans
        (hneg unitIQ)
  · simpa [Subgroup.coe_mul] using hval (α unitKQ * α unitIQ) (α unitJQ) (by rw [← map_mul, hki])
  · simpa [Subgroup.coe_mul] using
      (hval (α unitIQ * α unitKQ) (α (negOneQ * unitJQ)) (by rw [← map_mul, hik])).trans
        (hneg unitJQ)

private theorem mulAutQLinearFun_coe_Q (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (q : Quaternion.binaryDihedralUnitarySubgroup 2) :
    mulAutQLinearFun α (q.1 : ℍ[ℝ]) = ((α q : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
  have hneg : ∀ x : Quaternion.binaryDihedralUnitarySubgroup 2,
      ((α (negOneQ * x) : unitary ℍ[ℝ]) : ℍ[ℝ]) = -((α x : unitary ℍ[ℝ]) : ℍ[ℝ]) := fun x ↦ by
    rw [map_mul, mulAutQ_negOneQ]; simp [Subgroup.coe_mul, Unitary.coe_neg]
  rcases eq_cases_of_mem_Q q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [mulAutQLinearFun]
  · rw [mulAutQ_negOneQ]; simp [mulAutQLinearFun, unitary_neg_one_coe']
  · simp [mulAutQLinearFun]
  · rw [hneg]; simp [mulAutQLinearFun, Subgroup.coe_mul, Unitary.coe_neg]
  · simp [mulAutQLinearFun]
  · rw [hneg]; simp [mulAutQLinearFun, Subgroup.coe_mul, Unitary.coe_neg]
  · simp [mulAutQLinearFun]
  · rw [hneg]; simp [mulAutQLinearFun, Subgroup.coe_mul, Unitary.coe_neg]

private theorem mulAutQLinearFun_mul_hom (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (p q : ℍ[ℝ]) :
    mulAutQLinearFun α (p * q) = mulAutQLinearFun α p * mulAutQLinearFun α q := by
  obtain ⟨hu2, hv2, hw2, huv, hvu, hvw, hwv, hwu, huw⟩ := mulAutQ_im_relations α
  simp only [mulAutQLinearFun, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add,
    smul_smul, one_mul, mul_one, hu2, hv2, hw2, huv, hvu, hvw, hwv, hwu, huw, smul_neg]
  ext <;> simp <;> ring

private theorem mulAutQLinearFun_comp
    (α β : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2)) (q : ℍ[ℝ]) :
    mulAutQLinearFun α (mulAutQLinearFun β q) = mulAutQLinearFun (α * β) q := by
  have hadd : ∀ γ x y, mulAutQLinearFun γ (x + y) = mulAutQLinearFun γ x + mulAutQLinearFun γ y :=
    fun γ x y ↦ by simp only [mulAutQLinearFun]; ext <;> simp <;> ring
  have hsmul : ∀ γ (r : ℝ) x, mulAutQLinearFun γ (r • x) = r • mulAutQLinearFun γ x :=
    fun γ r x ↦ by simp only [mulAutQLinearFun]; ext <;> simp <;> ring
  have hq : q = q.re • (1 : ℍ[ℝ]) + q.imI • (unitIQ.1 : ℍ[ℝ]) +
      q.imJ • (unitJQ.1 : ℍ[ℝ]) + q.imK • (unitKQ.1 : ℍ[ℝ]) := by ext <;> simp
  conv_lhs => rw [hq]
  conv_rhs => rw [hq]
  simp only [hadd, hsmul]
  have h1 : (1 : ℍ[ℝ]) = ((1 : Quaternion.binaryDihedralUnitarySubgroup 2).1 : ℍ[ℝ]) := rfl
  rw [h1, mulAutQLinearFun_coe_Q, mulAutQLinearFun_coe_Q, mulAutQLinearFun_coe_Q,
    mulAutQLinearFun_coe_Q, mulAutQLinearFun_coe_Q, mulAutQLinearFun_coe_Q,
    mulAutQLinearFun_coe_Q, mulAutQLinearFun_coe_Q, mulAutQLinearFun_coe_Q,
    mulAutQLinearFun_coe_Q, mulAutQLinearFun_coe_Q, mulAutQLinearFun_coe_Q]
  rfl

/-- Canonical group homomorphism extending each `α : MulAut Q` to an `ℝ`-algebra automorphism of
`ℍ[ℝ]`. -/
noncomputable def mulAutQToAlgEquiv :
    MulAut (Quaternion.binaryDihedralUnitarySubgroup 2) →* (ℍ[ℝ] ≃ₐ[ℝ] ℍ[ℝ]) where
  toFun α :=
    { toFun := mulAutQLinearFun α
      invFun := mulAutQLinearFun α⁻¹
      left_inv := fun q ↦ by
        rw [mulAutQLinearFun_comp, inv_mul_cancel]; ext <;> simp [mulAutQLinearFun]
      right_inv := fun q ↦ by
        rw [mulAutQLinearFun_comp, mul_inv_cancel]; ext <;> simp [mulAutQLinearFun]
      map_mul' := mulAutQLinearFun_mul_hom α
      map_add' := fun p q ↦ by simp only [mulAutQLinearFun]; ext <;> simp <;> ring
      commutes' := fun r ↦ by ext <;> simp [mulAutQLinearFun] }
  map_one' := by ext q <;> simp [mulAutQLinearFun]
  map_mul' α β := AlgEquiv.ext fun q ↦ (mulAutQLinearFun_comp α β q).symm

@[simp]
theorem mulAutQToAlgEquiv_coe_Q (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (q : Quaternion.binaryDihedralUnitarySubgroup 2) :
    mulAutQToAlgEquiv α (q.1 : ℍ[ℝ]) = ((α q : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
  mulAutQLinearFun_coe_Q α q

/-- Every extended automorphism `mulAutQToAlgEquiv α` commutes with quaternion conjugation `star`.
-/
@[simp]
theorem mulAutQToAlgEquiv_star (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (q : ℍ[ℝ]) :
    mulAutQToAlgEquiv α (star q) = star (mulAutQToAlgEquiv α q) := by
  have hstar_smul : ∀ (r : ℝ) (x : ℍ[ℝ]), star (r • x) = r • star x := fun r x ↦ by ext <;> simp
  have hstarQ : ∀ x : Quaternion.binaryDihedralUnitarySubgroup 2,
      mulAutQToAlgEquiv α (star (x.1 : ℍ[ℝ])) = star (((α x : unitary ℍ[ℝ]) : ℍ[ℝ])) := fun x ↦ by
    have hs1 : star (x.1 : ℍ[ℝ]) = (((x⁻¹ : Quaternion.binaryDihedralUnitarySubgroup 2) :
        unitary ℍ[ℝ]) : ℍ[ℝ]) := by
      rw [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star]
    have hs2 : star (((α x : unitary ℍ[ℝ]) : ℍ[ℝ])) =
        (((α x⁻¹ : Quaternion.binaryDihedralUnitarySubgroup 2) : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
      rw [map_inv, Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star]
    rw [hs1, mulAutQToAlgEquiv_coe_Q, hs2]
  have hq : q = q.re • (1 : ℍ[ℝ]) + q.imI • (unitIQ.1 : ℍ[ℝ]) +
      q.imJ • (unitJQ.1 : ℍ[ℝ]) + q.imK • (unitKQ.1 : ℍ[ℝ]) := by ext <;> simp
  conv_lhs => rw [hq]
  conv_rhs => rw [hq]
  simp only [star_add, hstar_smul, star_one, map_add, map_smul, map_one,
    mulAutQToAlgEquiv_coe_Q, hstarQ unitIQ, hstarQ unitJQ, hstarQ unitKQ]

@[simp]
theorem normSq_mulAutQToAlgEquiv (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (q : ℍ[ℝ]) :
    Quaternion.normSq (mulAutQToAlgEquiv α q) = Quaternion.normSq q := by
  have hcoe : ∀ r : ℝ, ((r : ℍ[ℝ]) : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := fun r ↦ by ext <;> simp
  have h : ((Quaternion.normSq (mulAutQToAlgEquiv α q) : ℝ) : ℍ[ℝ]) =
      ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) := by
    rw [← Quaternion.star_mul_self, ← mulAutQToAlgEquiv_star, ← map_mul,
      Quaternion.star_mul_self, hcoe (Quaternion.normSq q), map_smul, map_one, ← hcoe]
  exact_mod_cast congrArg QuaternionAlgebra.re h

/-- Every extended automorphism `mulAutQToAlgEquiv α` preserves the Jordan product `jordanProd`. -/
@[simp]
theorem mulAutQToAlgEquiv_jordanProd (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (u v : ℍ[ℝ]) :
    mulAutQToAlgEquiv α (jordanProd u v) =
      jordanProd (mulAutQToAlgEquiv α u) (mulAutQToAlgEquiv α v) := by
  rw [jordanProd_def, jordanProd_def, map_smul, map_add, map_mul, map_mul]

/-- Every extended automorphism `mulAutQToAlgEquiv α` preserves the Jordan ratio `jordanRatio`. -/
@[simp]
theorem mulAutQToAlgEquiv_jordanRatio (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (u v : ℍ[ℝ]) :
    mulAutQToAlgEquiv α (jordanRatio u v) =
      jordanRatio (mulAutQToAlgEquiv α u) (mulAutQToAlgEquiv α v) := by
  rw [jordanRatio_def, jordanRatio_def, mulAutQToAlgEquiv_jordanProd, mulAutQToAlgEquiv_star]

/-- Restriction of `mulAutQToAlgEquiv` to `MulAut (unitary ℍ[ℝ])`. -/
noncomputable def mulAutQToUnitary :
    MulAut (Quaternion.binaryDihedralUnitarySubgroup 2) →* MulAut (unitary ℍ[ℝ]) where
  toFun α :=
    { toFun := fun q ↦ ⟨mulAutQToAlgEquiv α q.1,
        (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr <| by
          rw [normSq_mulAutQToAlgEquiv, (Quaternion.mem_unitary_iff_normSq_eq_one q.1).mp q.2]⟩
      invFun := fun q ↦ ⟨mulAutQToAlgEquiv α⁻¹ q.1,
        (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr <| by
          rw [normSq_mulAutQToAlgEquiv, (Quaternion.mem_unitary_iff_normSq_eq_one q.1).mp q.2]⟩
      left_inv := fun q ↦ Subtype.ext <| by
        change (mulAutQToAlgEquiv α⁻¹ * mulAutQToAlgEquiv α) q.1 = q.1
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun q ↦ Subtype.ext <| by
        change (mulAutQToAlgEquiv α * mulAutQToAlgEquiv α⁻¹) q.1 = q.1
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      map_mul' := fun p q ↦ Subtype.ext (map_mul (mulAutQToAlgEquiv α) p.1 q.1) }
  map_one' := by ext q <;> simp
  map_mul' α β := by ext q <;> simp [map_mul]

@[simp]
theorem coe_mulAutQToUnitary (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    (q : unitary ℍ[ℝ]) :
    (mulAutQToUnitary α q : ℍ[ℝ]) = mulAutQToAlgEquiv α q.1 :=
  (rfl)

/-- Every `α ∈ MulAut Q` preserves the `24` special elements `IsSpecialBinaryOctahedral` of `2·O`.
-/
theorem mulAutQToUnitary_mem_special (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    {q : unitary ℍ[ℝ]} (hq : IsSpecialBinaryOctahedral q) :
    IsSpecialBinaryOctahedral (mulAutQToUnitary α q) := by
  obtain ⟨a₀, a₁, a₂, a₃, _, _, _, _, hsum, hval⟩ := hq
  let w : ℍ[ℝ] := ⟨(a₀ : ℝ), (a₁ : ℝ), (a₂ : ℝ), (a₃ : ℝ)⟩
  have hw_eq : mulAutQToAlgEquiv α w =
      a₀ • (1 : ℍ[ℝ]) + a₁ • ((α unitIQ : unitary ℍ[ℝ]) : ℍ[ℝ]) +
      a₂ • ((α unitJQ : unitary ℍ[ℝ]) : ℍ[ℝ]) +
      a₃ • ((α unitKQ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
    change mulAutQLinearFun α w = _
    ext <;> simp [mulAutQLinearFun, w, zsmul_eq_mul]
  have hlip_mem : ∀ x : Quaternion.binaryDihedralUnitarySubgroup 2,
      ((x : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈ Quaternion.lipschitzSubring ℝ := fun x ↦
    (mem_binaryDihedralUnitarySubgroup_two_iff_lipschitz x.1).mp x.2
  have hw_lip : mulAutQToAlgEquiv α w ∈ Quaternion.lipschitzSubring ℝ := by
    rw [hw_eq]
    exact add_mem (add_mem (add_mem (zsmul_mem (one_mem _) a₀)
      (zsmul_mem (hlip_mem _) a₁)) (zsmul_mem (hlip_mem _) a₂)) (zsmul_mem (hlip_mem _) a₃)
  obtain ⟨⟨b₀, hb0⟩, ⟨b₁, hb1⟩, ⟨b₂, hb2⟩, ⟨b₃, hb3⟩⟩ :=
    (mem_lipschitzSubring_real_iff_coords _).mp hw_lip
  have hns : b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = 2 := by
    have hn : Quaternion.normSq (mulAutQToAlgEquiv α w) = 2 := by
      rw [normSq_mulAutQToAlgEquiv, Quaternion.normSq_def']
      dsimp only [w]
      exact_mod_cast hsum
    rw [Quaternion.normSq_def', hb0, hb1, hb2, hb3] at hn
    exact_mod_cast hn
  have htri : ∀ b : ℤ, b ^ 2 ≤ 2 → b = -1 ∨ b = 0 ∨ b = 1 := fun b hb ↦ by
    have hbd : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  refine ⟨b₀, b₁, b₂, b₃,
    htri b₀ (by nlinarith [sq_nonneg b₁, sq_nonneg b₂, sq_nonneg b₃]),
    htri b₁ (by nlinarith [sq_nonneg b₀, sq_nonneg b₂, sq_nonneg b₃]),
    htri b₂ (by nlinarith [sq_nonneg b₀, sq_nonneg b₁, sq_nonneg b₃]),
    htri b₃ (by nlinarith [sq_nonneg b₀, sq_nonneg b₁, sq_nonneg b₂]),
    hns, ?_⟩
  rw [coe_mulAutQToUnitary, hval, map_smul]
  congr 1
  ext <;> assumption

/-- Every `α ∈ MulAut Q` preserves the binary octahedral group `2·O`. -/
theorem mulAutQToUnitary_mem_binaryOct (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    {q : unitary ℍ[ℝ]} (hq : q ∈ Quaternion.binaryOctahedralSubgroup) :
    mulAutQToUnitary α q ∈ Quaternion.binaryOctahedralSubgroup := by
  have hmem : ∀ {u : unitary ℍ[ℝ]}, IsSpecialBinaryOctahedral u →
      mulAutQToUnitary α u ∈ Quaternion.binaryOctahedralSubgroup := fun hu ↦
    (isSpecialBinaryOctahedral_iff_mem_octahedral_notMem_tetrahedral _).mp
      (mulAutQToUnitary_mem_special α hu) |>.1
  rcases (binaryOctahedralSubgroup_disjoint_union q).mp hq with ⟨hT, _⟩ | ⟨hS, _⟩
  · have hm1 := hmem (special_of_mem_tet_mul_octahedralGen hT)
    have hm2 := hmem (by simpa using special_of_mem_tet_mul_octahedralGen (one_mem _))
    rw [show mulAutQToUnitary α q = mulAutQToUnitary α (q * Quaternion.octahedralGen) *
      (mulAutQToUnitary α Quaternion.octahedralGen)⁻¹ by rw [map_mul, mul_inv_cancel_right]]
    exact mul_mem hm1 (inv_mem hm2)
  · exact hmem hS

/-- Every `α ∈ MulAut Q` preserves the binary tetrahedral group `2·T`. -/
theorem mulAutQToUnitary_mem_binaryTet (α : MulAut (Quaternion.binaryDihedralUnitarySubgroup 2))
    {q : unitary ℍ[ℝ]} (hq : q ∈ Quaternion.binaryTetrahedralSubgroup) :
    mulAutQToUnitary α q ∈ Quaternion.binaryTetrahedralSubgroup := by
  have hOct := mulAutQToUnitary_mem_binaryOct α
    (Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup hq)
  rcases (binaryOctahedralSubgroup_disjoint_union _).mp hOct with ⟨hT, _⟩ | ⟨hS, _⟩
  · exact hT
  · have hS' : IsSpecialBinaryOctahedral q := by
      simpa [← MulAut.mul_apply, ← map_mul] using mulAutQToUnitary_mem_special α⁻¹ hS
    exact absurd hq ((isSpecialBinaryOctahedral_iff_mem_octahedral_notMem_tetrahedral q).mp hS').2

end Papers.arxiv_2002_12813
