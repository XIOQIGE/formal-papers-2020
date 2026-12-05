module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Vladimir Belavin, Gleb
   Koshevoy, "Periods of the multiple Berglund–Hübsch–Krawitz mirrors", arXiv:2012.03320
   (arXiv:2012.03320v2), https://arxiv.org/abs/2012.03320, DOI:
   https://doi.org/10.1007/s11005-021-01439-5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03320.Defs

import TauCeti.Algebra.Module.CharacterModule

/-!
# Berglund–Hübsch–Krawitz Mirror Construction: Krawitz Duality and Mirror Monomials

Krawitz dual symmetry subgroups, the rational Belavin–Eremin exponent pairing, dual monomial
invariance criteria, finiteness of mirror deformation exponents, and the $5 \times 5$ Fermat
quintic mirror witness, formalized from `arXiv:2012.03320v2`
(`revised_version.tex`, Section 2) under standard Lean axioms.

## Main declarations

- **Krawitz dual subgroup $G_0^{\mathsf{T}}$ and boundary duality**:
  - `krawitzDualSubgroup`, `krawitzDualSubgroupEquivQuotientChar`,
    `card_mul_card_krawitzDualSubgroup`, `krawitzDualSubgroup_krawitzDualSubgroup`,
    `krawitzDualSubgroup_jSymmetrySubgroup`, `krawitzDualSubgroup_slSymmetrySubgroup`,
    `isAdmissibleSymmetrySubgroup_krawitzDualSubgroup_iff`.
- **Belavin–Eremin rational pairing and $\mathbb{Z}$-bilinearity**:
  - `bhkPairing`, `bhkPairing_transpose`, `bhkPairing_add_left`, `bhkPairing_add_right`,
    `bhkPairing_zsmul_left`, `bhkPairing_zsmul_right`, `bhkPairing_eq_sum_mul_invTranspose`,
    `krawitzPairing_mk_eq_bhkPairing`.
- **Dual symmetry generators, monomial invariance, and $\mathbb{Z}$-submodule span integrality**:
  - `expSymmetryMk_transpose_ofNat_eq_sum_phaseSymmetryGen`,
    `coe_complexPhaseFactor_transpose_ofNat`,
    `forall_mem_expSymmetryPolyAut_monomialProd_iff_mem_krawitzDualSubgroup`,
    `forall_mem_krawitzDualSubgroup_monomialProd_iff_exists_int_bhkPairing`,
    `exists_int_bhkPairing_of_mem_span`, `forall_exists_int_bhkPairing_iff_of_span_eq`.
- **Mirror deformation exponent finiteness and Fermat quintic witness**:
  - `mirrorExponentFinsetOfSubgroup`, `mirrorExponentFinset`,
    `mirrorExponentFinset_eq_of_closure_eq`, `finite_setOf_mirrorExponents`,
    `one_mem_mirrorExponentFinsetOfSubgroup`, `quinticFermat_mirror_witness`.

## Source correspondence

Specification file: `revised_version.tex`, Section 2.

- `\label{eq:HTaction}` (dual symmetry group $G_0^{\mathsf{T}}$ and coordinate phase action of
  $\rho_l^{\mathsf{T}} = \prod_i q_i(M^{\mathsf{T}})^{S_{l, i}}$):
  `krawitzDualSubgroup`, `card_mul_card_krawitzDualSubgroup`,
  `krawitzDualSubgroup_krawitzDualSubgroup`, `krawitzDualSubgroup_jSymmetrySubgroup`,
  `krawitzDualSubgroup_slSymmetrySubgroup`, `isAdmissibleSymmetrySubgroup_krawitzDualSubgroup_iff`,
  `expSymmetryMk_transpose_ofNat_eq_sum_phaseSymmetryGen`,
  `coe_complexPhaseFactor_transpose_ofNat`.
- `\label{eq:CalabiYauMirror}`, `\label{eq:invcond}` ($G_0^{\mathsf{T}}$-invariance of mirror
  deformation monomials $\bar{e}_r = \prod_j z_j^{T_{r, j}}$):
  `forall_mem_expSymmetryPolyAut_monomialProd_iff_mem_krawitzDualSubgroup`,
  `expSymmetryPolyAut_transpose_ofNat_monomialProd`.
- `\label{eq:homogmirror}`, `\label{eq:pairing}` (Belavin–Eremin pairing integrality
  $(\vec{S}_l, \vec{T}_r) = \sum_{i, j} B_{i, j} S_{l, i} T_{r, j} \in \mathbb{Z}$ and finiteness
  of solutions for $\vec{T}_r$):
  `bhkPairing`, `krawitzPairing_mk_eq_bhkPairing`,
  `forall_mem_krawitzDualSubgroup_monomialProd_iff_exists_int_bhkPairing`,
  `exists_int_bhkPairing_of_mem_span`, `mirrorExponentFinset`, `finite_setOf_mirrorExponents`,
  `quinticFermat_mirror_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03320

open AlgebraicGeometry Matrix MvPolynomial

section KrawitzDualSubgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Krawitz dual symmetry subgroup
$G_0^{\mathsf{T}} = \{ \gamma \in G_{M^{\mathsf{T}}} \mid \forall g \in G_0,\;
\langle g, \gamma \rangle_M = 0 \}$. -/
noncomputable def krawitzDualSubgroup (M : Matrix ι ι ℕ) (G₀ : AddSubgroup M.expSymmetryGroup) :
    AddSubgroup (Mᵀ).expSymmetryGroup where
  carrier := {γ | ∀ g ∈ G₀, M.krawitzPairing g γ = 0}
  zero_mem' g _ := map_zero (M.krawitzPairing g)
  add_mem' {γ₁ γ₂} h₁ h₂ g hg := by rw [map_add, h₁ g hg, h₂ g hg, add_zero]
  neg_mem' {γ} h g hg := by rw [map_neg, h g hg, neg_zero]

@[simp, grind =]
theorem mem_krawitzDualSubgroup_iff (M : Matrix ι ι ℕ) (G₀ : AddSubgroup M.expSymmetryGroup)
    (γ : (Mᵀ).expSymmetryGroup) :
    γ ∈ krawitzDualSubgroup M G₀ ↔ ∀ g ∈ G₀, M.krawitzPairing g γ = 0 := by
  rfl

/-- Inclusion-reversing monotonicity of `krawitzDualSubgroup`. -/
theorem krawitzDualSubgroup_antitone (M : Matrix ι ι ℕ) :
    Antitone (krawitzDualSubgroup M) :=
  fun _ _ hle _ hγ g hg ↦ hγ g (hle hg)

/-- Canonical Galois inflation $G_0 \le (G_0^{\mathsf{T}})^{\mathsf{T}}$ for any subgroup
$G_0 \le G_M$. -/
theorem le_krawitzDualSubgroup_krawitzDualSubgroup (M : Matrix ι ι ℕ)
    (G₀ : AddSubgroup M.expSymmetryGroup) :
    G₀ ≤ krawitzDualSubgroup Mᵀ (krawitzDualSubgroup M G₀) := by
  intro g hg γ hγ
  rw [krawitzPairing_transpose]
  exact hγ g hg

/-- Additive isomorphism identifying the Krawitz dual subgroup $G_0^{\mathsf{T}}$ with the
character group $\mathrm{Hom}_{\mathbb{Z}}(G_M / G_0, \mathbb{Q}/\mathbb{Z})$ for non-singular
$M$. -/
noncomputable def krawitzDualSubgroupEquivQuotientChar {M : Matrix ι ι ℕ}
    (hM : M.IsNonsingularExponent) (G₀ : AddSubgroup M.expSymmetryGroup) :
    krawitzDualSubgroup M G₀ ≃+ (M.expSymmetryGroup ⧸ G₀ →+ AddCircle (1 : ℚ)) where
  toFun γ := QuotientAddGroup.lift G₀ (M.krawitzDualEquiv hM γ.1) fun g hg ↦ by
    rw [AddMonoidHom.mem_ker, krawitzDualEquiv_apply]
    exact γ.2 g hg
  invFun χ := ⟨(M.krawitzDualEquiv hM).symm (χ.comp (QuotientAddGroup.mk' G₀)), fun g hg ↦ by
    rw [krawitzPairing_krawitzDualEquiv_symm, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff g).mpr hg, map_zero]⟩
  left_inv γ := by
    apply Subtype.ext
    apply (M.krawitzDualEquiv hM).injective
    rw [AddEquiv.apply_symm_apply]
    ext g
    rfl
  right_inv χ := by
    ext g
    change M.krawitzDualEquiv hM
      ((M.krawitzDualEquiv hM).symm (χ.comp (QuotientAddGroup.mk' G₀))) g =
      χ (QuotientAddGroup.mk' G₀ g)
    rw [AddEquiv.apply_symm_apply, AddMonoidHom.comp_apply]
  map_add' γ₁ γ₂ := by
    ext g
    change M.krawitzDualEquiv hM (γ₁.1 + γ₂.1) g =
      M.krawitzDualEquiv hM γ₁.1 g + M.krawitzDualEquiv hM γ₂.1 g
    rw [map_add, AddMonoidHom.add_apply]

@[simp, grind =]
theorem krawitzDualSubgroupEquivQuotientChar_apply_mk {M : Matrix ι ι ℕ}
    (hM : M.IsNonsingularExponent) (G₀ : AddSubgroup M.expSymmetryGroup)
    (γ : krawitzDualSubgroup M G₀) (g : M.expSymmetryGroup) :
    krawitzDualSubgroupEquivQuotientChar hM G₀ γ (g : M.expSymmetryGroup ⧸ G₀) =
      M.krawitzPairing g γ.1 := by
  change M.krawitzDualEquiv hM γ.1 g = M.krawitzPairing g γ.1
  rw [krawitzDualEquiv_apply]

/-- **Krawitz dual subgroup order formula**: for non-singular $M$,
$|G_0| \cdot |G_0^{\mathsf{T}}| = |G_M|$. -/
theorem card_mul_card_krawitzDualSubgroup {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    (G₀ : AddSubgroup M.expSymmetryGroup) :
    Nat.card G₀ * Nat.card (krawitzDualSubgroup M G₀) = Nat.card M.expSymmetryGroup := by
  have hchar : Nat.card (krawitzDualSubgroup M G₀) = G₀.index := by
    rw [Nat.card_congr (krawitzDualSubgroupEquivQuotientChar hM G₀).toEquiv,
      show Nat.card (M.expSymmetryGroup ⧸ G₀ →+ AddCircle (1 : ℚ)) =
        Nat.card (CharacterModule (M.expSymmetryGroup ⧸ G₀)) from rfl,
      TauCeti.natCard_characterModule, AddSubgroup.index_eq_card]
  rw [hchar, AddSubgroup.card_mul_index]

/-- **Krawitz double duality**: $(G_0^{\mathsf{T}})^{\mathsf{T}} = G_0$ for every subgroup
$G_0 \le G_M$ of a non-singular exponent matrix $M$. -/
@[grind =]
theorem krawitzDualSubgroup_krawitzDualSubgroup {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    (G₀ : AddSubgroup M.expSymmetryGroup) :
    krawitzDualSubgroup Mᵀ (krawitzDualSubgroup M G₀) = G₀ := by
  have hMt : (Mᵀ).IsNonsingularExponent := (isNonsingularExponent_transpose_iff M).mpr hM
  have : Finite M.expSymmetryGroup := hM.finite_expSymmetryGroup
  have : Finite (Mᵀ).expSymmetryGroup := hMt.finite_expSymmetryGroup
  have hcard_exp : Nat.card (Mᵀ).expSymmetryGroup = Nat.card M.expSymmetryGroup := by
    have hm : Mᵀ.map (Nat.cast : ℕ → ℤ) = (M.map (Nat.cast : ℕ → ℤ))ᵀ := rfl
    rw [hMt.card_expSymmetryGroup, hm, det_transpose, hM.card_expSymmetryGroup]
  have hmul₁ := card_mul_card_krawitzDualSubgroup hM G₀
  have hmul₂ := card_mul_card_krawitzDualSubgroup hMt (krawitzDualSubgroup M G₀)
  rw [hcard_exp, ← hmul₁, mul_comm (Nat.card G₀)] at hmul₂
  have hcard_eq : Nat.card G₀ =
      Nat.card (krawitzDualSubgroup Mᵀ (krawitzDualSubgroup M G₀)) :=
    (Nat.mul_left_cancel Nat.card_pos hmul₂).symm
  have hle := le_krawitzDualSubgroup_krawitzDualSubgroup M G₀
  have hbij : Function.Bijective (AddSubgroup.inclusion hle) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨AddSubgroup.inclusion_injective hle, hcard_eq⟩
  refine le_antisymm (fun g hg ↦ ?_) hle
  obtain ⟨⟨g', hg'⟩, hgg'⟩ := hbij.2 ⟨g, hg⟩
  have heq : g' = g := congrArg Subtype.val hgg'
  exact heq ▸ hg'

/-- Pairing against the Gorenstein grading element $\hat{J} \in G_M$ evaluates the dual total
phase character $\sum_k \chi_{M^{\mathsf{T}}, k}$ on $G_{M^{\mathsf{T}}}$. -/
theorem krawitzPairing_gorensteinGradingElem_left (M : Matrix ι ι ℕ)
    (γ : (Mᵀ).expSymmetryGroup) :
    M.krawitzPairing M.gorensteinGradingElem γ = ∑ k : ι, (Mᵀ).expPhaseChar k γ := by
  obtain ⟨w, rfl⟩ := expSymmetryMk_surjective Mᵀ γ
  rw [gorensteinGradingElem_def, krawitzPairing_mk]
  simp_rw [expPhaseChar_mk, ← QuotientAddGroup.mk_sum]
  congr 1
  simp_rw [rationalPhase_eq_sum_invExponentMatrix, Pi.one_apply, Int.cast_one, mul_one,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [invExponentMatrix_transpose, transpose_apply, mul_comm]

/-- Boundary Krawitz dual of $J_M$: $J_M^{\mathsf{T}} = \mathrm{SL}(M^{\mathsf{T}})$. -/
@[simp, grind =]
theorem krawitzDualSubgroup_jSymmetrySubgroup (M : Matrix ι ι ℕ) :
    krawitzDualSubgroup M (jSymmetrySubgroup M) = slSymmetrySubgroup Mᵀ := by
  ext γ
  rw [mem_krawitzDualSubgroup_iff, mem_slSymmetrySubgroup_iff,
    ← krawitzPairing_gorensteinGradingElem_left]
  refine ⟨fun h ↦ h _ (gorensteinGradingElem_mem_jSymmetrySubgroup M), fun h g hg ↦ ?_⟩
  rw [mem_jSymmetrySubgroup_iff] at hg
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
  rw [map_zsmul, AddMonoidHom.zsmul_apply, h, zsmul_zero]

/-- Boundary Krawitz dual of $\mathrm{SL}(M)$ for non-singular $M$:
$\mathrm{SL}(M)^{\mathsf{T}} = J_{M^{\mathsf{T}}}$. -/
@[grind =]
theorem krawitzDualSubgroup_slSymmetrySubgroup {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent) :
    krawitzDualSubgroup M (slSymmetrySubgroup M) = jSymmetrySubgroup Mᵀ := by
  have hMt : (Mᵀ).IsNonsingularExponent := (isNonsingularExponent_transpose_iff M).mpr hM
  have hJ : krawitzDualSubgroup Mᵀ (jSymmetrySubgroup Mᵀ) = slSymmetrySubgroup M :=
    krawitzDualSubgroup_jSymmetrySubgroup Mᵀ
  exact hJ ▸ krawitzDualSubgroup_krawitzDualSubgroup hMt (jSymmetrySubgroup Mᵀ)

/-- For non-singular $M$, Krawitz duality preserves subgroup admissibility: $G_0$ is admissible for
$M$ iff $G_0^{\mathsf{T}}$ is admissible for $M^{\mathsf{T}}$. -/
theorem isAdmissibleSymmetrySubgroup_krawitzDualSubgroup_iff {M : Matrix ι ι ℕ}
    (hM : M.IsNonsingularExponent) (G₀ : AddSubgroup M.expSymmetryGroup) :
    IsAdmissibleSymmetrySubgroup M G₀ ↔
      IsAdmissibleSymmetrySubgroup Mᵀ (krawitzDualSubgroup M G₀) := by
  have hMt : (Mᵀ).IsNonsingularExponent := (isNonsingularExponent_transpose_iff M).mpr hM
  have fwd : ∀ {A : Matrix ι ι ℕ} (hA : A.IsNonsingularExponent)
      {H : AddSubgroup A.expSymmetryGroup},
      IsAdmissibleSymmetrySubgroup A H →
        IsAdmissibleSymmetrySubgroup Aᵀ (krawitzDualSubgroup A H) := by
    intro A hA H hAdm
    rcases (isAdmissibleSymmetrySubgroup_iff A H).mp hAdm with ⟨hJ, hSL⟩
    rw [isAdmissibleSymmetrySubgroup_iff]
    refine ⟨?_, ?_⟩
    · rw [← krawitzDualSubgroup_slSymmetrySubgroup hA]
      exact krawitzDualSubgroup_antitone A hSL
    · rw [← krawitzDualSubgroup_jSymmetrySubgroup A]
      exact krawitzDualSubgroup_antitone A hJ
  refine ⟨fwd hM, fun hdual ↦ ?_⟩
  exact krawitzDualSubgroup_krawitzDualSubgroup hM G₀ ▸ fwd hMt hdual

end KrawitzDualSubgroup

section BHKPairing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rational Belavin–Eremin exponent pairing
$(S, T)_M = \sum_{i, j \in \iota} B_{i, j} S_i T_j \in \mathbb{Q}$. -/
noncomputable def bhkPairing (M : Matrix ι ι ℕ) (S T : ι → ℤ) : ℚ :=
  ∑ i : ι, ∑ j : ι, invExponentMatrix M i j * (S i : ℚ) * (T j : ℚ)

/-- Definitional formula for `bhkPairing`. -/
theorem bhkPairing_def (M : Matrix ι ι ℕ) (S T : ι → ℤ) :
    bhkPairing M S T = ∑ i : ι, ∑ j : ι, invExponentMatrix M i j * (S i : ℚ) * (T j : ℚ) := by
  rfl

/-- Transpose symmetry of `bhkPairing`: $(T, S)_{M^{\mathsf{T}}} = (S, T)_M$. -/
@[simp, grind =]
theorem bhkPairing_transpose (M : Matrix ι ι ℕ) (S T : ι → ℤ) :
    bhkPairing Mᵀ T S = bhkPairing M S T := by
  rw [bhkPairing_def, bhkPairing_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [invExponentMatrix_transpose, transpose_apply]
  ring

@[simp, grind =]
theorem bhkPairing_zero_left (M : Matrix ι ι ℕ) (T : ι → ℤ) :
    bhkPairing M 0 T = 0 := by
  simp [bhkPairing_def]

@[simp, grind =]
theorem bhkPairing_zero_right (M : Matrix ι ι ℕ) (S : ι → ℤ) :
    bhkPairing M S 0 = 0 := by
  simp [bhkPairing_def]

/-- Left additivity of `bhkPairing` in $S \in \mathbb{Z}^\iota$. -/
theorem bhkPairing_add_left (M : Matrix ι ι ℕ) (S₁ S₂ T : ι → ℤ) :
    bhkPairing M (S₁ + S₂) T = bhkPairing M S₁ T + bhkPairing M S₂ T := by
  simp_rw [bhkPairing_def, ← Finset.sum_add_distrib, Pi.add_apply, Int.cast_add]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Right additivity of `bhkPairing` in $T \in \mathbb{Z}^\iota$. -/
theorem bhkPairing_add_right (M : Matrix ι ι ℕ) (S T₁ T₂ : ι → ℤ) :
    bhkPairing M S (T₁ + T₂) = bhkPairing M S T₁ + bhkPairing M S T₂ := by
  simp_rw [bhkPairing_def, ← Finset.sum_add_distrib, Pi.add_apply, Int.cast_add]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Left $\mathbb{Z}$-linearity of `bhkPairing`. -/
theorem bhkPairing_zsmul_left (M : Matrix ι ι ℕ) (c : ℤ) (S T : ι → ℤ) :
    bhkPairing M (c • S) T = (c : ℚ) * bhkPairing M S T := by
  simp_rw [bhkPairing_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Right $\mathbb{Z}$-linearity of `bhkPairing`. -/
theorem bhkPairing_zsmul_right (M : Matrix ι ι ℕ) (c : ℤ) (S T : ι → ℤ) :
    bhkPairing M S (c • T) = (c : ℚ) * bhkPairing M S T := by
  simp_rw [bhkPairing_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem bhkPairing_neg_left (M : Matrix ι ι ℕ) (S T : ι → ℤ) :
    bhkPairing M (-S) T = -bhkPairing M S T := by
  simpa using bhkPairing_zsmul_left M (-1) S T

@[simp]
theorem bhkPairing_neg_right (M : Matrix ι ι ℕ) (S T : ι → ℤ) :
    bhkPairing M S (-T) = -bhkPairing M S T := by
  simpa using bhkPairing_zsmul_right M (-1) S T

theorem bhkPairing_sub_left (M : Matrix ι ι ℕ) (S₁ S₂ T : ι → ℤ) :
    bhkPairing M (S₁ - S₂) T = bhkPairing M S₁ T - bhkPairing M S₂ T := by
  rw [sub_eq_add_neg, bhkPairing_add_left, bhkPairing_neg_left, sub_eq_add_neg]

theorem bhkPairing_sub_right (M : Matrix ι ι ℕ) (S T₁ T₂ : ι → ℤ) :
    bhkPairing M S (T₁ - T₂) = bhkPairing M S T₁ - bhkPairing M S T₂ := by
  rw [sub_eq_add_neg, bhkPairing_add_right, bhkPairing_neg_right, sub_eq_add_neg]

/-- Dot-product factorization of `bhkPairing` via $B^{\mathsf{T}} T$:
$(S, T)_M = \sum_i S_i \sum_j T_j (B^{\mathsf{T}})_{j, i}$. -/
theorem bhkPairing_eq_sum_mul_invTranspose (M : Matrix ι ι ℕ) (S T : ι → ℤ) :
    bhkPairing M S T = ∑ i : ι, (S i : ℚ) * ∑ j : ι, (T j : ℚ) * (invExponentMatrix M)ᵀ j i := by
  rw [bhkPairing_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transpose_apply]
  ring

/-- Reduction of `bhkPairing` modulo $\mathbb{Z}$ recovers `Matrix.krawitzPairing`:
$\langle [T], [S] \rangle_M = ((S, T)_M \bmod \mathbb{Z})$. -/
theorem krawitzPairing_mk_eq_bhkPairing (M : Matrix ι ι ℕ) (S T : ι → ℤ) :
    M.krawitzPairing (M.expSymmetryMk T) ((Mᵀ).expSymmetryMk S) =
      (bhkPairing M S T : AddCircle (1 : ℚ)) := by
  rw [krawitzPairing_mk, bhkPairing_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rationalPhase_eq_sum_invExponentMatrix, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end BHKPairing

section DualGeneratorsAndInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Decomposition of the dual symmetry element $\rho_S^{\mathsf{T}} = [S] \in G_{M^{\mathsf{T}}}$
into the generator combination $\sum_{i \in \iota} S_i q_i(M^{\mathsf{T}})$. -/
theorem expSymmetryMk_transpose_ofNat_eq_sum_phaseSymmetryGen (M : Matrix ι ι ℕ) (S : ι → ℕ) :
    (Mᵀ).expSymmetryMk (Int.ofNat ∘ S) = ∑ i : ι, S i • phaseSymmetryGen Mᵀ i := by
  simp_rw [phaseSymmetryGen_def, ← LinearMap.map_smul_of_tower, ← map_sum]
  congr 1
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp

/-- Coordinate phase factor of the dual symmetry $\rho_S^{\mathsf{T}} = [S] \in G_{M^{\mathsf{T}}}$
on coordinate $Z_j$: $\exp(2\pi i \sum_i S_i B_{i, j})$. -/
theorem coe_complexPhaseFactor_transpose_ofNat (M : Matrix ι ι ℕ) (S : ι → ℕ) (j : ι) :
    (complexPhaseFactor Mᵀ ((Mᵀ).expSymmetryMk (Int.ofNat ∘ S)) j : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : ι, (S i : ℂ) * (invExponentMatrix M i j : ℂ)) := by
  rw [coe_complexPhaseFactor_mk, rationalPhase_eq_sum_invExponentMatrix]
  congr 2
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [invExponentMatrix_transpose, transpose_apply, Function.comp_apply,
    Int.ofNat_eq_natCast, Int.cast_natCast]
  ring

/-- Pairing any $g \in G_M$ with $\rho_S^{\mathsf{T}} = [S] \in G_{M^{\mathsf{T}}}$ evaluates the
weighted sum of coordinate phase characters $\sum_j S_j \chi_{M, j}(g)$. -/
theorem krawitzPairing_transpose_ofNat_right (M : Matrix ι ι ℕ) (g : M.expSymmetryGroup)
    (S : ι → ℕ) :
    M.krawitzPairing g ((Mᵀ).expSymmetryMk (Int.ofNat ∘ S)) =
      ∑ j : ι, S j • M.expPhaseChar j g := by
  obtain ⟨v, rfl⟩ := expSymmetryMk_surjective M g
  rw [krawitzPairing_mk, QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast, expPhaseChar_mk,
    ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]

/-- A pure monomial `monomialProd ℂ S` is fixed by $g \in G_M$ iff
$\sum_j S_j \chi_{M, j}(g) = 0$ in $\mathbb{Q}/\mathbb{Z}$. -/
theorem expSymmetryPolyAut_monomialProd_eq_self_iff (M : Matrix ι ι ℕ) (g : M.expSymmetryGroup)
    (S : ι → ℕ) :
    expSymmetryPolyAut M g (monomialProd ℂ S) = monomialProd ℂ S ↔
      ∑ j : ι, S j • M.expPhaseChar j g = 0 := by
  have hmS_ne : monomialProd ℂ S ≠ 0 := monomialProd_ne_zero ℂ S
  rw [expSymmetryPolyAut_monomialProd]
  have hsmul : ∀ c : ℂ, c • monomialProd ℂ S = monomialProd ℂ S ↔ c = 1 := fun c ↦
    ⟨fun h ↦ sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, h, one_smul, sub_self])).resolve_right hmS_ne),
      fun h ↦ by rw [h, one_smul]⟩
  rw [hsmul]
  have hprod : (∏ j : ι, (complexPhaseFactor M g j : ℂ) ^ S j) =
      (toComplexUnit (∑ j : ι, S j • M.expPhaseChar j g) : ℂ) := by
    rw [toComplexUnit_sum]
    have hcoe := (map_prod (Units.coeHom ℂ)
      (fun j : ι ↦ toComplexUnit (S j • M.expPhaseChar j g)) Finset.univ).symm
    refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans hcoe
    rw [AddChar.map_nsmul_eq_pow, Units.coeHom_apply, Units.val_pow_eq_pow_val,
      complexPhaseFactor_def]
  rw [hprod, coe_toComplexUnit, TauCeti.expCircle_eq_one_iff]

/-- Character-sum criterion for $G_0$-invariance of `monomialProd ℂ S`. -/
theorem forall_mem_expSymmetryPolyAut_monomialProd_iff_sum_expPhaseChar (M : Matrix ι ι ℕ)
    (G₀ : AddSubgroup M.expSymmetryGroup) (S : ι → ℕ) :
    (∀ g ∈ G₀, expSymmetryPolyAut M g (monomialProd ℂ S) = monomialProd ℂ S) ↔
      ∀ g ∈ G₀, ∑ j : ι, S j • M.expPhaseChar j g = 0 :=
  forall₂_congr fun g _ ↦ expSymmetryPolyAut_monomialProd_eq_self_iff M g S

/-- **Krawitz monomial–dual-group correspondence**: `monomialProd ℂ S` is $G_0$-invariant iff the
dual symmetry $\rho_S^{\mathsf{T}} = [S] \in G_{M^{\mathsf{T}}}$ belongs to $G_0^{\mathsf{T}}$. -/
theorem forall_mem_expSymmetryPolyAut_monomialProd_iff_mem_krawitzDualSubgroup (M : Matrix ι ι ℕ)
    (G₀ : AddSubgroup M.expSymmetryGroup) (S : ι → ℕ) :
    (∀ g ∈ G₀, expSymmetryPolyAut M g (monomialProd ℂ S) = monomialProd ℂ S) ↔
      (Mᵀ).expSymmetryMk (Int.ofNat ∘ S) ∈ krawitzDualSubgroup M G₀ := by
  rw [forall_mem_expSymmetryPolyAut_monomialProd_iff_sum_expPhaseChar, mem_krawitzDualSubgroup_iff]
  exact forall₂_congr fun g _ ↦ by rw [krawitzPairing_transpose_ofNat_right]

/-- Explicit phase action of the dual generator $\rho_S^{\mathsf{T}}$ on a mirror monomial
$\bar{e}_T = \prod_j Z_j^{T_j}$: multiplication by $\exp(2\pi i (S, T)_M)$. -/
theorem expSymmetryPolyAut_transpose_ofNat_monomialProd (M : Matrix ι ι ℕ) (S T : ι → ℕ) :
    expSymmetryPolyAut Mᵀ ((Mᵀ).expSymmetryMk (Int.ofNat ∘ S)) (monomialProd ℂ T) =
      Complex.exp (2 * Real.pi * Complex.I *
        (bhkPairing M (Int.ofNat ∘ S) (Int.ofNat ∘ T) : ℂ)) • monomialProd ℂ T := by
  rw [expSymmetryPolyAut_monomialProd]
  congr 1
  simp_rw [coe_complexPhaseFactor_transpose_ofNat, ← Complex.exp_nat_mul, ← Complex.exp_sum]
  congr 1
  rw [bhkPairing_def]
  push_cast
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast]
  ring

/-- **Belavin–Eremin pairing integrality criterion**: when the symmetry classes
$\rho_{S_l}^{\mathsf{T}}$ generate $G_0^{\mathsf{T}}$, a mirror monomial `monomialProd ℂ T` is
$G_0^{\mathsf{T}}$-invariant iff $(S_l, T)_M \in \mathbb{Z}$ for every index $l$. -/
theorem forall_mem_krawitzDualSubgroup_monomialProd_iff_exists_int_bhkPairing {κ : Type*}
    (M : Matrix ι ι ℕ) (G₀ : AddSubgroup M.expSymmetryGroup) (S : κ → ι → ℕ)
    (hgen : AddSubgroup.closure (Set.range fun l : κ ↦ (Mᵀ).expSymmetryMk (Int.ofNat ∘ S l)) =
      krawitzDualSubgroup M G₀)
    (T : ι → ℕ) :
    (∀ γ ∈ krawitzDualSubgroup M G₀,
        expSymmetryPolyAut Mᵀ γ (monomialProd ℂ T) = monomialProd ℂ T) ↔
      ∀ l : κ, ∃ m : ℤ, bhkPairing M (Int.ofNat ∘ S l) (Int.ofNat ∘ T) = m := by
  rw [forall_mem_expSymmetryPolyAut_monomialProd_iff_mem_krawitzDualSubgroup,
    mem_krawitzDualSubgroup_iff, ← hgen]
  let φ : (Mᵀ).expSymmetryGroup →+ AddCircle (1 : ℚ) :=
    ((Mᵀ).krawitzPairing).flip (M.expSymmetryMk (Int.ofNat ∘ T))
  have hker : (∀ γ ∈ AddSubgroup.closure
        (Set.range fun l : κ ↦ (Mᵀ).expSymmetryMk (Int.ofNat ∘ S l)), φ γ = 0) ↔
      ∀ l : κ, φ ((Mᵀ).expSymmetryMk (Int.ofNat ∘ S l)) = 0 := by
    change AddSubgroup.closure _ ≤ φ.ker ↔ _
    rw [AddSubgroup.closure_le, Set.range_subset_iff]
    rfl
  refine hker.trans (forall_congr' fun l ↦ ?_)
  change (Mᵀ).krawitzPairing ((Mᵀ).expSymmetryMk (Int.ofNat ∘ S l))
    (M.expSymmetryMk (Int.ofNat ∘ T)) = 0 ↔ _
  rw [krawitzPairing_transpose, krawitzPairing_mk_eq_bhkPairing, AddCircle.coe_eq_zero_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, by simpa using hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, by simpa using hm.symm⟩⟩

/-- Integrality of `bhkPairing M · T` extends from any generating family $S : \kappa \to
\mathbb{Z}^\iota$ to its entire $\mathbb{Z}$-submodule span. -/
theorem exists_int_bhkPairing_of_mem_span {κ : Type*} (M : Matrix ι ι ℕ) (S : κ → ι → ℤ)
    (T : ι → ℤ) (hS : ∀ l : κ, ∃ m : ℤ, bhkPairing M (S l) T = m) {v : ι → ℤ}
    (hv : v ∈ Submodule.span ℤ (Set.range S)) :
    ∃ m : ℤ, bhkPairing M v T = m := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨l, rfl⟩
    exact hS l
  | zero =>
    exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨m₁, hm₁⟩
    rcases hy with ⟨m₂, hm₂⟩
    exact ⟨m₁ + m₂, by rw [bhkPairing_add_left, hm₁, hm₂, Int.cast_add]⟩
  | smul c x _ hx =>
    rcases hx with ⟨m, hm⟩
    exact ⟨c * m, by rw [bhkPairing_zsmul_left, hm, Int.cast_mul]⟩

/-- Two families $S_1, S_2$ with the same $\mathbb{Z}$-submodule span define identical
Belavin–Eremin pairing integrality conditions on $T \in \mathbb{Z}^\iota$. -/
theorem forall_exists_int_bhkPairing_iff_of_span_eq {κ₁ κ₂ : Type*} (M : Matrix ι ι ℕ)
    (S₁ : κ₁ → ι → ℤ) (S₂ : κ₂ → ι → ℤ)
    (hspan : Submodule.span ℤ (Set.range S₁) = Submodule.span ℤ (Set.range S₂)) (T : ι → ℤ) :
    (∀ l₁ : κ₁, ∃ m : ℤ, bhkPairing M (S₁ l₁) T = m) ↔
      ∀ l₂ : κ₂, ∃ m : ℤ, bhkPairing M (S₂ l₂) T = m := by
  refine ⟨fun h₁ l₂ ↦ exists_int_bhkPairing_of_mem_span M S₁ T h₁ ?_,
    fun h₂ l₁ ↦ exists_int_bhkPairing_of_mem_span M S₂ T h₂ ?_⟩
  · rw [hspan]
    exact Submodule.subset_span ⟨l₂, rfl⟩
  · rw [← hspan]
    exact Submodule.subset_span ⟨l₁, rfl⟩

end DualGeneratorsAndInvariance

section MirrorExponentFiniteness

/-- Finite set of non-negative exponent vectors $T \in \mathbb{N}^n$ of dual weighted degree
$\bar{d} = d_{M^{\mathsf{T}}}$ whose mirror monomials `monomialProd ℂ T` are invariant under a
subgroup $H \le G_{M^{\mathsf{T}}}$. -/
noncomputable def mirrorExponentFinsetOfSubgroup {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (H : AddSubgroup (Mᵀ).expSymmetryGroup) : Finset (Fin n → ℕ) := by
  classical
  exact (weightedMonomialFinsetOfWeights
    (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree).filter fun T ↦
      ∀ γ ∈ H, expSymmetryPolyAut Mᵀ γ (monomialProd ℂ T) = monomialProd ℂ T

/-- When $M^{\mathsf{T}}$ has positive rational weights, `mirrorExponentFinsetOfSubgroup M H`
consists precisely of all $T \in \mathbb{N}^n$ of dual weighted degree $\bar{d}$ with $H$-invariant
monomials. -/
theorem mem_mirrorExponentFinsetOfSubgroup_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hMt : (Mᵀ).HasPositiveRationalWeights) (H : AddSubgroup (Mᵀ).expSymmetryGroup)
    (T : Fin n → ℕ) :
    T ∈ mirrorExponentFinsetOfSubgroup M H ↔
      (∑ i : Fin n, T i * (Mᵀ).clearedWeight i = (Mᵀ).clearedWeightDegree) ∧
        ∀ γ ∈ H, expSymmetryPolyAut Mᵀ γ (monomialProd ℂ T) = monomialProd ℂ T := by
  classical
  simp only [mirrorExponentFinsetOfSubgroup, Finset.mem_filter,
    mem_weightedMonomialFinsetOfWeights_iff fun i ↦ hMt.clearedWeight_pos i,
    weightedDegree_apply]

/-- Finite set of mirror deformation exponent vectors $T \in \mathbb{N}^n$ satisfying the dual
quasi-homogeneity equation $\sum_i T_i \bar{k}_i = \bar{d}$ and the Belavin–Eremin integrality
conditions $(S_l, T)_M \in \mathbb{Z}$. -/
noncomputable def mirrorExponentFinset {n : ℕ} {κ : Type*} (M : Matrix (Fin n) (Fin n) ℕ)
    (S : κ → Fin n → ℕ) : Finset (Fin n → ℕ) := by
  classical
  exact (weightedMonomialFinsetOfWeights
    (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree).filter fun T ↦
      ∀ l : κ, ∃ m : ℤ, bhkPairing M (Int.ofNat ∘ S l) (Int.ofNat ∘ T) = m

/-- Exact membership characterization of `mirrorExponentFinset` when $M^{\mathsf{T}}$ has positive
rational weights. -/
theorem mem_mirrorExponentFinset_iff {n : ℕ} {κ : Type*} {M : Matrix (Fin n) (Fin n) ℕ}
    (hMt : (Mᵀ).HasPositiveRationalWeights) (S : κ → Fin n → ℕ) (T : Fin n → ℕ) :
    T ∈ mirrorExponentFinset M S ↔
      (∑ i : Fin n, T i * (Mᵀ).clearedWeight i = (Mᵀ).clearedWeightDegree) ∧
        ∀ l : κ, ∃ m : ℤ, bhkPairing M (Int.ofNat ∘ S l) (Int.ofNat ∘ T) = m := by
  classical
  simp only [mirrorExponentFinset, Finset.mem_filter,
    mem_weightedMonomialFinsetOfWeights_iff fun i ↦ hMt.clearedWeight_pos i,
    weightedDegree_apply]

/-- When the dual classes $\rho_{S_l}^{\mathsf{T}}$ generate $G_0^{\mathsf{T}}$,
`mirrorExponentFinset M S` coincides with
`mirrorExponentFinsetOfSubgroup M (krawitzDualSubgroup M G₀)`. -/
theorem mirrorExponentFinset_eq_of_closure_eq {n : ℕ} {κ : Type*} {M : Matrix (Fin n) (Fin n) ℕ}
    (hMt : (Mᵀ).HasPositiveRationalWeights) (G₀ : AddSubgroup M.expSymmetryGroup)
    (S : κ → Fin n → ℕ)
    (hgen : AddSubgroup.closure (Set.range fun l : κ ↦ (Mᵀ).expSymmetryMk (Int.ofNat ∘ S l)) =
      krawitzDualSubgroup M G₀) :
    mirrorExponentFinset M S = mirrorExponentFinsetOfSubgroup M (krawitzDualSubgroup M G₀) := by
  ext T
  rw [mem_mirrorExponentFinset_iff hMt, mem_mirrorExponentFinsetOfSubgroup_iff hMt,
    forall_mem_krawitzDualSubgroup_monomialProd_iff_exists_int_bhkPairing M G₀ S hgen T]

/-- **Finiteness of BHK mirror deformation exponents**: when $M^{\mathsf{T}}$ has positive rational
weights, the set of non-negative integer exponent vectors $T \in \mathbb{N}^n$ satisfying
$\sum_i T_i \bar{k}_i = \bar{d}$ and $(S_l, T)_M \in \mathbb{Z}$ for all $l$ is finite. -/
theorem finite_setOf_mirrorExponents {n : ℕ} {κ : Type*} {M : Matrix (Fin n) (Fin n) ℕ}
    (hMt : (Mᵀ).HasPositiveRationalWeights) (S : κ → Fin n → ℕ) :
    {T : Fin n → ℕ |
      (∑ i : Fin n, T i * (Mᵀ).clearedWeight i = (Mᵀ).clearedWeightDegree) ∧
        ∀ l : κ, ∃ m : ℤ, bhkPairing M (Int.ofNat ∘ S l) (Int.ofNat ∘ T) = m}.Finite := by
  have heq : {T : Fin n → ℕ |
      (∑ i : Fin n, T i * (Mᵀ).clearedWeight i = (Mᵀ).clearedWeightDegree) ∧
        ∀ l : κ, ∃ m : ℤ, bhkPairing M (Int.ofNat ∘ S l) (Int.ofNat ∘ T) = m} =
      (mirrorExponentFinset M S : Set (Fin n → ℕ)) := by
    ext T
    rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_mirrorExponentFinset_iff hMt]
  rw [heq]
  exact (mirrorExponentFinset M S).finite_toSet

/-- Under `IsStrictCalabiYauExponent` and `(Mᵀ).HasPositiveRationalWeights`, the unit exponent
vector $\mathbf{1}$ (corresponding to $e_h = \prod_j Z_j$) belongs to
`mirrorExponentFinsetOfSubgroup M H` for every subgroup $H \le \mathrm{SL}(M^{\mathsf{T}})$. -/
theorem one_mem_mirrorExponentFinsetOfSubgroup {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hcy : M.IsStrictCalabiYauExponent) (hMt : (Mᵀ).HasPositiveRationalWeights)
    {H : AddSubgroup (Mᵀ).expSymmetryGroup} (hH : H ≤ slSymmetrySubgroup Mᵀ) :
    (1 : Fin n → ℕ) ∈ mirrorExponentFinsetOfSubgroup M H := by
  rw [mem_mirrorExponentFinsetOfSubgroup_iff hMt]
  refine ⟨by simpa only [Pi.one_apply, one_mul] using
    sum_clearedWeight_transpose_eq_clearedWeightDegree hcy hMt, fun γ hγ ↦ ?_⟩
  rw [expSymmetryPolyAut_monomialProd_eq_self_iff]
  simpa only [Pi.one_apply, one_smul] using (mem_slSymmetrySubgroup_iff Mᵀ γ).mp (hH hγ)

end MirrorExponentFiniteness

section QuinticFermatWitness

/-- Non-vacuity witness under standard Lean axioms on the $5 \times 5$ Fermat quintic matrix
$5 I_5 \in M_5(\mathbb{N})$: strict Calabi–Yau weights $k = (1, 1, 1, 1, 1)$ of degree $d = 5$,
$|J_{5 I_5}| = 5$, $|\mathrm{SL}(5 I_5)| = 625$, and Krawitz boundary duality
$(J_{5 I_5})^{\mathsf{T}} = \mathrm{SL}((5 I_5)^{\mathsf{T}})$. -/
theorem quinticFermat_mirror_witness :
    let M : Matrix (Fin 5) (Fin 5) ℕ := 5 • 1
    M.IsStrictCalabiYauExponent ∧
      M.HasPositiveRationalWeights ∧
      M.clearedWeight = ![1, 1, 1, 1, 1] ∧
      M.clearedWeightDegree = 5 ∧
      Nat.card (jSymmetrySubgroup M) = 5 ∧
      Nat.card (slSymmetrySubgroup M) = 625 ∧
      krawitzDualSubgroup M (jSymmetrySubgroup M) = slSymmetrySubgroup Mᵀ := by
  intro M
  have hM_diag : M = diagonal fun _ : Fin 5 ↦ 5 := by decide
  have ha : ∀ _ : Fin 5, (5 : ℕ) ≠ 0 := fun _ ↦ by decide
  have hns : M.IsNonsingularExponent := by
    rw [hM_diag]
    exact (isNonsingularExponent_diagonal_iff _).mpr ha
  have hrat : ∀ j : Fin 5, M.rationalWeight j = 1 / 5 := fun j ↦ by
    rw [hM_diag, rationalWeight_diagonal ha]
    norm_num
  have hpos : M.HasPositiveRationalWeights :=
    (hasPositiveRationalWeights_iff M).mpr ⟨hns, fun j ↦ by rw [hrat j]; norm_num⟩
  have hcy : M.IsStrictCalabiYauExponent :=
    (isStrictCalabiYauExponent_iff M).mpr ⟨hns, by simp_rw [hrat]; norm_num⟩
  have hd : M.clearedWeightDegree = 5 := by
    rw [clearedWeightDegree_def]
    have hden : (fun j : Fin 5 ↦ (M.rationalWeight j).den) = fun _ ↦ 5 := by
      ext j
      rw [hrat j]
      norm_num
    rw [hden]
    decide
  have hw_all : ∀ j : Fin 5, M.clearedWeight j = 1 := fun j ↦ by
    have hc := clearedWeight_cast_eq (by rw [hrat j]; norm_num : 0 ≤ M.rationalWeight j)
    rw [hd, hrat j] at hc
    norm_num at hc
    exact hc
  have hw : M.clearedWeight = ![1, 1, 1, 1, 1] := by
    ext j
    fin_cases j <;> simp [hw_all]
  have hM_symm : Mᵀ = M := by
    rw [hM_diag, diagonal_transpose]
  have hcard_exp : Nat.card M.expSymmetryGroup = 3125 := by
    rw [hns.card_expSymmetryGroup, hM_diag]
    have hm : (diagonal fun _ : Fin 5 ↦ (5 : ℕ)).map (Nat.cast : ℕ → ℤ) =
        diagonal fun _ : Fin 5 ↦ (5 : ℤ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hm, det_diagonal]
    norm_num
  have hJ_card : Nat.card (jSymmetrySubgroup M) = 5 := by
    rw [jSymmetrySubgroup_def, Nat.card_zmultiples]
    have h5zero : 5 • M.gorensteinGradingElem = 0 := by
      rw [gorensteinGradingElem_def, ← LinearMap.map_smul_of_tower, expSymmetryMk_eq_zero_iff]
      refine ⟨1, ?_⟩
      ext i
      simp [hM_diag]
    have hdvd : addOrderOf M.gorensteinGradingElem ∣ 5 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr h5zero
    have hne0 : M.gorensteinGradingElem ≠ 0 := by
      intro h0
      have hc := congrArg (M.expPhaseChar 0) h0
      rw [map_zero, expPhaseChar_gorensteinGradingElem, hrat 0, AddCircle.coe_eq_zero_iff] at hc
      obtain ⟨m, hm⟩ := hc
      have hm5 : (5 : ℤ) * m = 1 := by
        exact_mod_cast (by rw [zsmul_one] at hm; linarith : (5 : ℚ) * m = 1)
      omega
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5
    · exfalso
      exact hne0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
    · exact h5
  have hSL_card : Nat.card (slSymmetrySubgroup M) = 625 := by
    have hmul := card_mul_card_krawitzDualSubgroup hns (jSymmetrySubgroup M)
    rw [krawitzDualSubgroup_jSymmetrySubgroup, hM_symm, hJ_card, hcard_exp] at hmul
    omega
  exact ⟨hcy, hpos, hw, hd, hJ_card, hSL_card, krawitzDualSubgroup_jSymmetrySubgroup M⟩

end QuinticFermatWitness

end Papers.arxiv_2012_03320
