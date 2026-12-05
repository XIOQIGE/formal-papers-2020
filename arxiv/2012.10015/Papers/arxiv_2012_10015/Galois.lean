module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Eischen and Stephan Ramon Garcia,
   "A Gallery of Gaussian Periods", arXiv:2012.10015 (v1), https://arxiv.org/abs/2012.10015v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import Papers.arxiv_2012_10015.Defs

/-!
# Galois Theory of Cyclotomic Fields and Gaussian Periods

This module formalizes the cyclotomic Galois-theoretic framework for Gaussian periods
$\eta_{n, \omega, k}$ inside $\mathbb{Q}(\zeta_n) \subseteq \mathbb{C}$, including:

1. **Primitive root and Galois group identification**: defines $\zeta_n = e^{2\pi i / n}$ inside
   `Complex.cyclotomicIntermediateField n`, establishes the isomorphism
   `Complex.cyclotomicGalGroupIso n : (ZMod n)ˣ ≃* Gal(cyclotomicIntermediateField n / ℚ)`, and
   computes its action on $\mathbb{Q}$-linear combinations $\sum_j a_j \zeta_n^j$.
2. **Cyclotomic Galois correspondence and fixed fields**: specializes the Fundamental Theorem of
   Galois Theory to `Complex.cyclotomicIntermediateField n`, supplying the subgroup-to-fixed-field
   bijection, the relative Galois group isomorphism `Complex.cyclotomicFixingSubgroupEquiv`, and
   the quotient isomorphism `Complex.cyclotomicFixedFieldGalEquivQuotient` via abelianness.
3. **Gaussian periods as subgroup traces**: expresses $\eta_{n, \omega, k}$ as
   $\sum_{\psi \in H} \psi(\zeta_n^k) = \sum_{\psi \in H} \psi(\zeta_n)^k$ over the cyclic
   subgroup $H = \langle \psi_\omega \rangle$, proving membership in $\mathbb{Q}(\zeta_n)$ and
   in the fixed field $\mathbb{Q}(\zeta_n)^H$.
4. **Restriction to $\mathbb{Q}(\zeta_c)$, coloring invariance, and conjugation orbits**: constructs
   the surjective restriction homomorphism `Complex.cyclotomicRestrictHom` for $c \mid n$, proves
   that two units restrict to the same element of $\mathrm{Gal}(\mathbb{Q}(\zeta_c)/\mathbb{Q})$ iff
   they are congruent modulo $c$, deduces Lutz's coloring invariance across all extensions $\Psi$ of
   a given $\psi \in \mathrm{Gal}(\mathbb{Q}(\zeta_c)/\mathbb{Q})$, and identifies $\psi_{-1}$
   with complex conjugation on $\mathbb{Q}(\zeta_n)$.

## Main declarations

- **Primitive root $\zeta_n$**:
  - `Complex.cyclotomicZeta`, `Complex.cyclotomicZeta_def`, `Complex.coe_cyclotomicZeta`,
    `Complex.isPrimitiveRoot_cyclotomicZeta`, `Complex.cyclotomicSubfieldAut_cyclotomicZeta`,
    `Complex.cyclotomicSubfieldAut_cyclotomicZeta_zpow`.
- **Cyclotomic Galois correspondence**:
  - `Complex.instFiniteDimensionalCyclotomicIntermediateField`,
    `Complex.instIsAbelianGaloisCyclotomicIntermediateField`,
    `Complex.cyclotomicGalGroupIso`, `Complex.cyclotomicGalGroupIso_def`,
    `Complex.cyclotomicGalGroupIso_apply`, `Complex.cyclotomicGalGroupIso_symm_apply`,
    `Complex.cyclotomicGalGroupIso_apply_pow_sum`, `Complex.cyclotomicGalGroupIso_apply_zpow_sum`,
    `Complex.cyclotomic_galois_correspondence_fixedField`,
    `Complex.cyclotomic_galois_correspondence_fixingSubgroup`,
    `Complex.cyclotomicFixedFieldGalEquivQuotient`,
    `Complex.cyclotomicFixedFieldGalEquivQuotient_def`,
    `Complex.cyclotomicFixedFieldGalEquivQuotient_mk`,
    `Complex.cyclotomicFixingSubgroupEquiv`, `Complex.cyclotomicFixingSubgroupEquiv_def`,
    `Complex.coe_cyclotomicFixingSubgroupEquiv_apply`,
    `Complex.coe_cyclotomicFixingSubgroupEquiv_symm_apply`.
- **Gaussian periods over $H = \langle \psi_\omega \rangle$**:
  - `Complex.gaussianPeriodSubgroup`, `Complex.gaussianPeriodSubgroup_def`,
    `Complex.instFintypeGaussianPeriodSubgroup`, `Complex.gaussianPeriod_eq_sum_subgroup`,
    `Complex.gaussianPeriod_eq_sum_subgroup_pow`,
    `Complex.gaussianPeriod_mem_cyclotomicIntermediateField`,
    `Complex.gaussianPeriodAlg`, `Complex.gaussianPeriodAlg_def`,
    `Complex.coe_gaussianPeriodAlg`, `Complex.gaussianPeriodAlg_mem_fixedField`.
- **Galois action, restriction, coloring invariance, and complex conjugation**:
  - `Complex.cyclotomicSubfieldAut_gaussianPeriodAlg`, `Complex.cyclotomicSubfieldOfDvd`,
    `Complex.cyclotomicSubfieldOfDvd_def`, `Complex.cyclotomicSubfieldOfDvdEquiv`,
    `Complex.cyclotomicSubfieldOfDvdEquiv_def`, `Complex.coe_cyclotomicSubfieldOfDvdEquiv`,
    `Complex.cyclotomicRestrictHom`, `Complex.cyclotomicRestrictHom_def`,
    `Complex.coe_cyclotomicRestrictHom_apply`,
    `Complex.cyclotomicRestrictHom_cyclotomicSubfieldAut`,
    `Complex.cyclotomicRestrictHom_surjective`, `Complex.cyclotomicRestrictHom_eq_iff_unitsMap`,
    `Complex.cyclotomicRestrictHom_eq_iff_modEq`, `Complex.color_eq_of_cyclotomicRestrictHom_eq`,
    `Complex.cyclotomicSubfieldAut_neg_one_eq_conj`,
    `Complex.cyclotomicSubfieldAut_neg_one_gaussianPeriodAlg_eq_neg`,
    `Complex.cyclotomicSubfieldAut_neg_one_gaussianPeriodAlg_eq_star`,
    `Complex.color_eq_neg_of_conj_orbit`.

## Source correspondence

Formalizes the section "Algebraic structures" of
`GaussianFinal.tex` (`arXiv:2012.10015v1`, lines 220–244):
- Cyclotomic Galois correspondence, $(\mathbb{Z}/n\mathbb{Z})^\times \simeq^* G$, and action on
  $\sum_j a_j \zeta_n^j$ (lines 222–229): `Complex.cyclotomicZeta`,
  `Complex.cyclotomicGalGroupIso`, `Complex.cyclotomicGalGroupIso_apply_pow_sum`,
  `Complex.cyclotomic_galois_correspondence_fixedField`,
  `Complex.cyclotomic_galois_correspondence_fixingSubgroup`,
  `Complex.cyclotomicFixedFieldGalEquivQuotient`, `Complex.cyclotomicFixingSubgroupEquiv`.
- Gaussian periods as subgroup sums $\sum_{\psi \in H} \psi(\zeta_n)^k =
  \sum_{\psi \in H} \psi(\zeta_n^k) \in \mathbb{Q}(\zeta_n)^H$ (lines 230–233):
  `Complex.gaussianPeriodSubgroup`, `Complex.gaussianPeriod_eq_sum_subgroup`,
  `Complex.gaussianPeriod_eq_sum_subgroup_pow`, `Complex.gaussianPeriodAlg`,
  `Complex.gaussianPeriodAlg_mem_fixedField`.
- Galois restriction to $\mathbb{Q}(\zeta_c)$, congruence criterion, extension-invariant coloring,
  and complex conjugation orbit (lines 243–244):
  `Complex.cyclotomicSubfieldAut_gaussianPeriodAlg`, `Complex.cyclotomicSubfieldOfDvd`,
  `Complex.cyclotomicRestrictHom`, `Complex.cyclotomicRestrictHom_surjective`,
  `Complex.cyclotomicRestrictHom_eq_iff_modEq`, `Complex.color_eq_of_cyclotomicRestrictHom_eq`,
  `Complex.cyclotomicSubfieldAut_neg_one_eq_conj`,
  `Complex.cyclotomicSubfieldAut_neg_one_gaussianPeriodAlg_eq_neg`,
  `Complex.cyclotomicSubfieldAut_neg_one_gaussianPeriodAlg_eq_star`,
  `Complex.color_eq_neg_of_conj_orbit`.
-/

public section

namespace Papers.arxiv_2012_10015

namespace Complex

open _root_.Complex (isCyclotomicExtension_cyclotomicIntermediateField
  cyclotomicIntermediateField mem_cyclotomicIntermediateField_of_pow_eq_one
  cyclotomicSubfieldAut cyclotomicSubfieldAut_def cyclotomicSubfieldAut_apply_of_pow_eq_one
  cyclotomicGalEquivUnitsZMod cyclotomicIntermediateField_le_of_dvd
  cyclotomicSubfieldAut_cyclotomicGalEquivUnitsZMod)

attribute [local instance] isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Cyclotomic field instances and primitive root $\zeta_n$ -/

/-- `Complex.cyclotomicIntermediateField n` is finite-dimensional over $\mathbb{Q}$. -/
scoped instance instFiniteDimensionalCyclotomicIntermediateField (n : ℕ) :
    FiniteDimensional ℚ (cyclotomicIntermediateField n) :=
  IsCyclotomicExtension.finiteDimensional {n} ℚ (cyclotomicIntermediateField n)

/-- `Complex.cyclotomicIntermediateField n` is an abelian Galois extension of $\mathbb{Q}$. -/
scoped instance instIsAbelianGaloisCyclotomicIntermediateField (n : ℕ) :
    IsAbelianGalois ℚ (cyclotomicIntermediateField n) :=
  IsCyclotomicExtension.isAbelianGalois {n} ℚ (cyclotomicIntermediateField n)

/-- The canonical primitive $n$-th root of unity $\zeta_n = e^{2\pi i / n}$ viewed as an element
of `Complex.cyclotomicIntermediateField n`. -/
noncomputable def cyclotomicZeta (n : ℕ) [NeZero n] : cyclotomicIntermediateField n :=
  ⟨Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)),
    mem_cyclotomicIntermediateField_of_pow_eq_one
      (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one⟩

/-- Definitional unfolding of `Complex.cyclotomicZeta`. -/
theorem cyclotomicZeta_def (n : ℕ) [NeZero n] :
    cyclotomicZeta n =
      ⟨Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)),
        mem_cyclotomicIntermediateField_of_pow_eq_one
          (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one⟩ := by rfl

/-- Coercing `Complex.cyclotomicZeta n` to `ℂ` yields $e^{2\pi i / n}$. -/
@[simp, grind =]
theorem coe_cyclotomicZeta (n : ℕ) [NeZero n] :
    (cyclotomicZeta n : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by rfl

/-- `Complex.cyclotomicZeta n` is a primitive $n$-th root of unity inside
`Complex.cyclotomicIntermediateField n`. -/
theorem isPrimitiveRoot_cyclotomicZeta (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (cyclotomicZeta n) n := by
  rw [← IsPrimitiveRoot.coe_submonoidClass_iff, coe_cyclotomicZeta]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- `Complex.cyclotomicSubfieldAut n u` sends `cyclotomicZeta n` to
`(cyclotomicZeta n) ^ (u : ZMod n).val`. -/
theorem cyclotomicSubfieldAut_cyclotomicZeta (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    cyclotomicSubfieldAut n u (cyclotomicZeta n) = (cyclotomicZeta n) ^ (u : ZMod n).val :=
  cyclotomicSubfieldAut_apply_of_pow_eq_one u (isPrimitiveRoot_cyclotomicZeta n).pow_eq_one

/-- `Complex.cyclotomicSubfieldAut n u` sends `(cyclotomicZeta n) ^ k` to
`(cyclotomicZeta n) ^ (((u : ZMod n).val : ℤ) * k)`. -/
theorem cyclotomicSubfieldAut_cyclotomicZeta_zpow (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) (k : ℤ) :
    cyclotomicSubfieldAut n u ((cyclotomicZeta n) ^ k) =
      (cyclotomicZeta n) ^ (((u : ZMod n).val : ℤ) * k) := by
  rw [map_zpow₀, cyclotomicSubfieldAut_cyclotomicZeta, ← zpow_natCast, ← zpow_mul]

private theorem cyclotomic_algHom_ext {n : ℕ} [NeZero n] {K : Type*} [Field K] [Algebra ℚ K]
    {f g : cyclotomicIntermediateField n →ₐ[ℚ] K}
    (h : f (cyclotomicZeta n) = g (cyclotomicZeta n)) : f = g := by
  have hgen : ((isPrimitiveRoot_cyclotomicZeta n).powerBasis ℚ).gen = cyclotomicZeta n :=
    IsPrimitiveRoot.powerBasis_gen _ _
  exact ((isPrimitiveRoot_cyclotomicZeta n).powerBasis ℚ).algHom_ext (by rwa [hgen])

/-! ### Cyclotomic Galois correspondence and fixed fields -/

/-- Canonical group isomorphism $(\mathbb{Z}/n\mathbb{Z})^\times \simeq^*
\mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$. -/
noncomputable def cyclotomicGalGroupIso (n : ℕ) [NeZero n] :
    (ZMod n)ˣ ≃* Gal(cyclotomicIntermediateField n/ℚ) :=
  (cyclotomicGalEquivUnitsZMod n).symm

/-- Definitional unfolding of `Complex.cyclotomicGalGroupIso`. -/
theorem cyclotomicGalGroupIso_def (n : ℕ) [NeZero n] :
    cyclotomicGalGroupIso n = (cyclotomicGalEquivUnitsZMod n).symm := by rfl

/-- Evaluating `Complex.cyclotomicGalGroupIso n` at `u` gives
`Complex.cyclotomicSubfieldAut n u`. -/
@[simp, grind =]
theorem cyclotomicGalGroupIso_apply (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    cyclotomicGalGroupIso n u = cyclotomicSubfieldAut n u := by
  rw [cyclotomicGalGroupIso_def, cyclotomicSubfieldAut_def]

/-- Applying `(Complex.cyclotomicGalGroupIso n).symm` to `τ` gives
`Complex.cyclotomicGalEquivUnitsZMod n τ`. -/
@[simp, grind =]
theorem cyclotomicGalGroupIso_symm_apply (n : ℕ) [NeZero n]
    (τ : Gal(cyclotomicIntermediateField n/ℚ)) :
    (cyclotomicGalGroupIso n).symm τ = cyclotomicGalEquivUnitsZMod n τ := by
  rw [cyclotomicGalGroupIso_def, MulEquiv.symm_symm]

/-- The Galois automorphism $\psi_u$ acts on any finite $\mathbb{Q}$-linear combination
$\sum_{j \in s} a_j \zeta_n^j$ by replacing $\zeta_n$ with $\zeta_n^{\widetilde{u}}$. -/
theorem cyclotomicGalGroupIso_apply_pow_sum (n : ℕ) [NeZero n] (u : (ZMod n)ˣ)
    (s : Finset ℕ) (a : ℕ → ℚ) :
    cyclotomicGalGroupIso n u
        (∑ j ∈ s, algebraMap ℚ (cyclotomicIntermediateField n) (a j) * (cyclotomicZeta n) ^ j) =
      ∑ j ∈ s, algebraMap ℚ (cyclotomicIntermediateField n) (a j) *
        ((cyclotomicZeta n) ^ (u : ZMod n).val) ^ j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, AlgEquiv.commutes, map_pow, cyclotomicGalGroupIso_apply,
    cyclotomicSubfieldAut_cyclotomicZeta]

/-- The Galois automorphism $\psi_u$ acts on any finite $\mathbb{Q}$-linear combination of integer
powers $\sum_{j \in s} a_j \zeta_n^j$ by replacing $\zeta_n$ with $\zeta_n^{\widetilde{u}}$. -/
theorem cyclotomicGalGroupIso_apply_zpow_sum (n : ℕ) [NeZero n] (u : (ZMod n)ˣ)
    (s : Finset ℤ) (a : ℤ → ℚ) :
    cyclotomicGalGroupIso n u
        (∑ j ∈ s, algebraMap ℚ (cyclotomicIntermediateField n) (a j) * (cyclotomicZeta n) ^ j) =
      ∑ j ∈ s, algebraMap ℚ (cyclotomicIntermediateField n) (a j) *
        ((cyclotomicZeta n) ^ (u : ZMod n).val) ^ j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, AlgEquiv.commutes, map_zpow₀, cyclotomicGalGroupIso_apply,
    cyclotomicSubfieldAut_cyclotomicZeta]

/-- Every subgroup $H \le \mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$ equals the fixing
subgroup of its fixed field $\mathbb{Q}(\zeta_n)^H$. -/
theorem cyclotomic_galois_correspondence_fixedField (n : ℕ)
    (H : Subgroup Gal(cyclotomicIntermediateField n/ℚ)) :
    (IntermediateField.fixedField H).fixingSubgroup = H :=
  IntermediateField.fixingSubgroup_fixedField H

/-- Every intermediate field $E$ between $\mathbb{Q}$ and $\mathbb{Q}(\zeta_n)$ equals the
fixed field of its fixing subgroup. -/
theorem cyclotomic_galois_correspondence_fixingSubgroup (n : ℕ)
    (E : IntermediateField ℚ (cyclotomicIntermediateField n)) :
    IntermediateField.fixedField E.fixingSubgroup = E :=
  IsGalois.fixedField_fixingSubgroup E

/-- For any subgroup $H \le \mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$, the quotient
$\mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q}) / H$ is canonically isomorphic to
$\mathrm{Gal}(\mathbb{Q}(\zeta_n)^H / \mathbb{Q})$. -/
noncomputable def cyclotomicFixedFieldGalEquivQuotient (n : ℕ)
    (H : Subgroup Gal(cyclotomicIntermediateField n/ℚ)) :
    Gal(cyclotomicIntermediateField n/ℚ) ⧸ H ≃* Gal(IntermediateField.fixedField H/ℚ) :=
  IsGalois.normalAutEquivQuotient H

/-- Definitional unfolding of `Complex.cyclotomicFixedFieldGalEquivQuotient`. -/
theorem cyclotomicFixedFieldGalEquivQuotient_def (n : ℕ)
    (H : Subgroup Gal(cyclotomicIntermediateField n/ℚ)) :
    cyclotomicFixedFieldGalEquivQuotient n H = IsGalois.normalAutEquivQuotient H := by rfl

/-- Evaluating `Complex.cyclotomicFixedFieldGalEquivQuotient n H` on a coset `σ : G ⧸ H` agrees
with restriction to `IntermediateField.fixedField H`. -/
@[simp, grind =]
theorem cyclotomicFixedFieldGalEquivQuotient_mk (n : ℕ)
    (H : Subgroup Gal(cyclotomicIntermediateField n/ℚ))
    (σ : Gal(cyclotomicIntermediateField n/ℚ)) :
    cyclotomicFixedFieldGalEquivQuotient n H (σ : Gal(cyclotomicIntermediateField n/ℚ) ⧸ H) =
      AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) σ := by
  rw [cyclotomicFixedFieldGalEquivQuotient_def, IsGalois.normalAutEquivQuotient_apply]

/-- Every subgroup $H \le \mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$ is canonically isomorphic
to $\mathrm{Gal}(\mathbb{Q}(\zeta_n) / \mathbb{Q}(\zeta_n)^H)$. -/
noncomputable def cyclotomicFixingSubgroupEquiv (n : ℕ)
    (H : Subgroup Gal(cyclotomicIntermediateField n/ℚ)) :
    H ≃* Gal(cyclotomicIntermediateField n/IntermediateField.fixedField H) :=
  IntermediateField.subgroupEquivAlgEquiv H

/-- Definitional unfolding of `Complex.cyclotomicFixingSubgroupEquiv`. -/
theorem cyclotomicFixingSubgroupEquiv_def (n : ℕ)
    (H : Subgroup Gal(cyclotomicIntermediateField n/ℚ)) :
    cyclotomicFixingSubgroupEquiv n H = IntermediateField.subgroupEquivAlgEquiv H := by rfl

/-- Coercion of `Complex.cyclotomicFixingSubgroupEquiv n H σ` to a function agrees with `σ.1`. -/
@[simp, grind =]
theorem coe_cyclotomicFixingSubgroupEquiv_apply (n : ℕ)
    (H : Subgroup Gal(cyclotomicIntermediateField n/ℚ)) (σ : H) :
    ⇑(cyclotomicFixingSubgroupEquiv n H σ) = ⇑σ.1 := by
  rw [cyclotomicFixingSubgroupEquiv_def, IntermediateField.coe_subgroupEquivAlgEquiv_apply]

/-- Coercion of `(Complex.cyclotomicFixingSubgroupEquiv n H).symm σ` to a function agrees with
`σ`. -/
@[simp, grind =]
theorem coe_cyclotomicFixingSubgroupEquiv_symm_apply (n : ℕ)
    (H : Subgroup Gal(cyclotomicIntermediateField n/ℚ))
    (σ : Gal(cyclotomicIntermediateField n/IntermediateField.fixedField H)) :
    ⇑((cyclotomicFixingSubgroupEquiv n H).symm σ).1 = ⇑σ := by
  rw [cyclotomicFixingSubgroupEquiv_def, IntermediateField.coe_subgroupEquivAlgEquiv_symm_apply]

/-! ### Gaussian periods as subgroup sums and fixed-field membership -/

/-- The cyclic subgroup $H = \langle \psi_\omega \rangle \le
\mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$ generated by the automorphism corresponding to
$\omega \in (\mathbb{Z}/n\mathbb{Z})^\times$. -/
noncomputable def gaussianPeriodSubgroup (n : ℕ) [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) : Subgroup Gal(cyclotomicIntermediateField n/ℚ) :=
  Subgroup.zpowers (cyclotomicSubfieldAut n (isUnit_intCast_zmod (NeZero.pos n) hω).unit)

/-- Definitional unfolding of `Complex.gaussianPeriodSubgroup`. -/
theorem gaussianPeriodSubgroup_def (n : ℕ) [NeZero n] {ω : ℤ} (hω : IsCoprime ω (n : ℤ)) :
    gaussianPeriodSubgroup n hω =
      Subgroup.zpowers
        (cyclotomicSubfieldAut n (isUnit_intCast_zmod (NeZero.pos n) hω).unit) := by rfl

/-- Fintype instance on `Complex.gaussianPeriodSubgroup n hω`. -/
noncomputable scoped instance instFintypeGaussianPeriodSubgroup {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) : Fintype (gaussianPeriodSubgroup n hω) :=
  Fintype.ofFinite _

private theorem exp_two_pi_I_div_congr_mod' {n : ℕ} (hn : 0 < n) {a b : ℤ}
    (hab : a ≡ b [ZMOD (n : ℤ)]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ)) := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hab.symm
  have ha : (a : ℂ) = (b : ℂ) + (t : ℂ) * (n : ℂ) := by
    have h1 : a = b + (n : ℤ) * t := by linarith
    push_cast [h1]
    ring
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ha]
  have harg :
      2 * Real.pi * Complex.I * ((b : ℂ) + (t : ℂ) * (n : ℂ)) / (n : ℂ) =
        2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ) + (t : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem gaussianPeriod_sum_subgroup_aux {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    ((∑ ψ : gaussianPeriodSubgroup n hω, ψ.1 ((cyclotomicZeta n) ^ k) :
        cyclotomicIntermediateField n) : ℂ) = gaussianPeriod n ω k := by
  let u : (ZMod n)ˣ := (isUnit_intCast_zmod (NeZero.pos n) hω).unit
  let ψω : Gal(cyclotomicIntermediateField n/ℚ) := cyclotomicSubfieldAut n u
  have hu_spec : (u : ZMod n) = (ω : ZMod n) := (isUnit_intCast_zmod (NeZero.pos n) hω).unit_spec
  have hord_u : orderOf u = orderOf (ω : ZMod n) := by
    rw [← orderOf_units, hu_spec]
  have hord_ψ : orderOf ψω = orderOf (ω : ZMod n) := by
    dsimp only [ψω]
    rw [← hord_u, ← cyclotomicGalGroupIso_apply, MulEquiv.orderOf_eq]
  have hfin_ψ : IsOfFinOrder ψω := isOfFinOrder_of_finite ψω
  let e : Fin (orderOf (ω : ZMod n)) ≃ gaussianPeriodSubgroup n hω :=
    (finCongr hord_ψ.symm).trans (finEquivZPowers hfin_ψ)
  have he_apply : ∀ j : Fin (orderOf (ω : ZMod n)),
      (e j).1 = ψω ^ (j : ℕ) := fun j ↦ rfl
  rw [IntermediateField.coe_sum]
  symm
  calc
    gaussianPeriod n ω k
      = ∑ j ∈ Finset.range (orderOf (ω : ZMod n)),
          Complex.exp (2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (n : ℂ)) :=
        gaussianPeriod_def n ω k
    _ = ∑ j : Fin (orderOf (ω : ZMod n)),
          Complex.exp (2 * Real.pi * Complex.I * ((ω ^ (j : ℕ) * k : ℤ) : ℂ) / (n : ℂ)) :=
        (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ j : Fin (orderOf (ω : ZMod n)),
          (((e j).1 ((cyclotomicZeta n) ^ k) : cyclotomicIntermediateField n) : ℂ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [he_apply]
        have hψ_pow : ψω ^ (j : ℕ) = cyclotomicSubfieldAut n (u ^ (j : ℕ)) := by
          dsimp only [ψω]
          rw [← cyclotomicGalGroupIso_apply, ← map_pow, cyclotomicGalGroupIso_apply]
        rw [hψ_pow, cyclotomicSubfieldAut_cyclotomicZeta_zpow]
        have hzpow :
            ((cyclotomicZeta n ^ (((u ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n).val * k : ℤ) :
              cyclotomicIntermediateField n) : ℂ) =
              (cyclotomicZeta n : ℂ) ^
                (((u ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n).val * k : ℤ) :=
          map_zpow₀ (cyclotomicIntermediateField n).val _ _
        rw [hzpow, coe_cyclotomicZeta, ← Complex.exp_int_mul]
        have hmod : (((u ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n).val : ℤ) * k ≡ ω ^ (j : ℕ) * k
            [ZMOD (n : ℤ)] := by
          apply Int.ModEq.mul_right k
          rw [← ZMod.intCast_eq_intCast_iff]
          push_cast
          rw [ZMod.natCast_zmod_val, hu_spec]
        symm
        convert exp_two_pi_I_div_congr_mod' (NeZero.pos n) hmod using 2
        push_cast
        ring
    _ = ∑ ψ : gaussianPeriodSubgroup n hω,
          ((ψ.1 ((cyclotomicZeta n) ^ k) : cyclotomicIntermediateField n) : ℂ) :=
        Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- The Gaussian period $\eta_{n, \omega, k}$ equals the sum of $\psi(\zeta_n^k)$ over
$\psi \in \langle \psi_\omega \rangle$. -/
theorem gaussianPeriod_eq_sum_subgroup {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    gaussianPeriod n ω k =
      ∑ ψ : gaussianPeriodSubgroup n hω,
        ((ψ.1 ((cyclotomicZeta n) ^ k) : cyclotomicIntermediateField n) : ℂ) := by
  rw [← gaussianPeriod_sum_subgroup_aux hω k, IntermediateField.coe_sum]

/-- The Gaussian period $\eta_{n, \omega, k}$ equals the sum of $\psi(\zeta_n)^k$ over
$\psi \in \langle \psi_\omega \rangle$. -/
theorem gaussianPeriod_eq_sum_subgroup_pow {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    gaussianPeriod n ω k =
      ∑ ψ : gaussianPeriodSubgroup n hω,
        (((ψ.1 (cyclotomicZeta n)) ^ k : cyclotomicIntermediateField n) : ℂ) := by
  rw [gaussianPeriod_eq_sum_subgroup hω k]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [map_zpow₀]

/-- Every Gaussian period $\eta_{n, \omega, k}$ lies in $\mathbb{Q}(\zeta_n)$. -/
theorem gaussianPeriod_mem_cyclotomicIntermediateField {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    gaussianPeriod n ω k ∈ cyclotomicIntermediateField n := by
  rw [← gaussianPeriod_sum_subgroup_aux hω k]
  exact SetLike.coe_mem _

/-- The Gaussian period $\eta_{n, \omega, k}$ viewed as an element of
`Complex.cyclotomicIntermediateField n`. -/
noncomputable def gaussianPeriodAlg {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) : cyclotomicIntermediateField n :=
  ⟨gaussianPeriod n ω k, gaussianPeriod_mem_cyclotomicIntermediateField hω k⟩

/-- Definitional unfolding of `Complex.gaussianPeriodAlg`. -/
theorem gaussianPeriodAlg_def {n : ℕ} [NeZero n] {ω : ℤ} (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    gaussianPeriodAlg hω k =
      ⟨gaussianPeriod n ω k, gaussianPeriod_mem_cyclotomicIntermediateField hω k⟩ := by rfl

/-- Coercing `Complex.gaussianPeriodAlg hω k` to `ℂ` recovers `Complex.gaussianPeriod n ω k`. -/
@[simp, grind =]
theorem coe_gaussianPeriodAlg {n : ℕ} [NeZero n] {ω : ℤ} (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    (gaussianPeriodAlg hω k : ℂ) = gaussianPeriod n ω k := by rfl

private theorem gaussianPeriodAlg_eq_sum_subgroup {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    gaussianPeriodAlg hω k =
      ∑ ψ : gaussianPeriodSubgroup n hω, ψ.1 ((cyclotomicZeta n) ^ k) :=
  Subtype.ext (gaussianPeriod_sum_subgroup_aux hω k).symm

/-- Every Gaussian period $\eta_{n, \omega, k}$ belongs to the fixed field
$\mathbb{Q}(\zeta_n)^{\langle \psi_\omega \rangle}$. -/
theorem gaussianPeriodAlg_mem_fixedField {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    gaussianPeriodAlg hω k ∈ IntermediateField.fixedField (gaussianPeriodSubgroup n hω) := by
  rw [IntermediateField.mem_fixedField_iff]
  intro φ hφ
  rw [gaussianPeriodAlg_eq_sum_subgroup hω k, map_sum]
  let φ' : gaussianPeriodSubgroup n hω := ⟨φ, hφ⟩
  have hcomp :
      ∑ ψ : gaussianPeriodSubgroup n hω, φ (ψ.1 ((cyclotomicZeta n) ^ k)) =
        ∑ ψ : gaussianPeriodSubgroup n hω, (φ' * ψ).1 ((cyclotomicZeta n) ^ k) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hcomp]
  exact Fintype.sum_equiv (Equiv.mulLeft φ')
    (fun ψ : gaussianPeriodSubgroup n hω ↦ (φ' * ψ).1 ((cyclotomicZeta n) ^ k))
    (fun ψ : gaussianPeriodSubgroup n hω ↦ ψ.1 ((cyclotomicZeta n) ^ k))
    (fun _ ↦ rfl)

/-! ### Galois action, restriction to $\mathbb{Q}(\zeta_c)$, coloring, and conjugation -/

/-- The Galois automorphism `cyclotomicSubfieldAut n u` maps $\eta_{n, \omega, k}$ to
$\eta_{n, \omega, \widetilde{u} k}$. -/
theorem cyclotomicSubfieldAut_gaussianPeriodAlg {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (u : (ZMod n)ˣ) (k : ℤ) :
    (cyclotomicSubfieldAut n u (gaussianPeriodAlg hω k) : ℂ) =
      gaussianPeriod n ω ((u : ZMod n).val * k) := by
  have hact : cyclotomicSubfieldAut n u (gaussianPeriodAlg hω k) =
      gaussianPeriodAlg hω (((u : ZMod n).val : ℤ) * k) := by
    rw [gaussianPeriodAlg_eq_sum_subgroup hω k,
      gaussianPeriodAlg_eq_sum_subgroup hω (((u : ZMod n).val : ℤ) * k), map_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    change (cyclotomicSubfieldAut n u * ψ.1) ((cyclotomicZeta n) ^ k) =
      ψ.1 ((cyclotomicZeta n) ^ (((u : ZMod n).val : ℤ) * k))
    rw [mul_comm' (cyclotomicSubfieldAut n u) ψ.1]
    change ψ.1 (cyclotomicSubfieldAut n u ((cyclotomicZeta n) ^ k)) = _
    rw [cyclotomicSubfieldAut_cyclotomicZeta_zpow]
  rw [hact, coe_gaussianPeriodAlg]

/-- The image of $\mathbb{Q}(\zeta_c)$ inside $\mathbb{Q}(\zeta_n)$ when $c \mid n$. -/
noncomputable def cyclotomicSubfieldOfDvd {c n : ℕ} [NeZero n] (hcn : c ∣ n) :
    IntermediateField ℚ (cyclotomicIntermediateField n) :=
  (IntermediateField.inclusion
    (cyclotomicIntermediateField_le_of_dvd (NeZero.ne n) hcn)).fieldRange

/-- Definitional unfolding of `Complex.cyclotomicSubfieldOfDvd`. -/
theorem cyclotomicSubfieldOfDvd_def {c n : ℕ} [NeZero n] (hcn : c ∣ n) :
    cyclotomicSubfieldOfDvd hcn =
      (IntermediateField.inclusion
        (cyclotomicIntermediateField_le_of_dvd (NeZero.ne n) hcn)).fieldRange := by rfl

/-- The canonical $\mathbb{Q}$-algebra isomorphism between $\mathbb{Q}(\zeta_c)$ and its copy
`Complex.cyclotomicSubfieldOfDvd hcn` inside $\mathbb{Q}(\zeta_n)$. -/
noncomputable def cyclotomicSubfieldOfDvdEquiv {c n : ℕ} [NeZero n] (hcn : c ∣ n) :
    cyclotomicIntermediateField c ≃ₐ[ℚ] cyclotomicSubfieldOfDvd hcn :=
  (IntermediateField.inclusion
    (cyclotomicIntermediateField_le_of_dvd (NeZero.ne n) hcn)).equivFieldRange.trans
    (IntermediateField.equivOfEq (cyclotomicSubfieldOfDvd_def hcn).symm)

/-- Definitional unfolding of `Complex.cyclotomicSubfieldOfDvdEquiv`. -/
theorem cyclotomicSubfieldOfDvdEquiv_def {c n : ℕ} [NeZero n] (hcn : c ∣ n) :
    cyclotomicSubfieldOfDvdEquiv hcn =
      (IntermediateField.inclusion
        (cyclotomicIntermediateField_le_of_dvd (NeZero.ne n) hcn)).equivFieldRange.trans
        (IntermediateField.equivOfEq (cyclotomicSubfieldOfDvd_def hcn).symm) := by rfl

/-- Coercing `cyclotomicSubfieldOfDvdEquiv hcn x` to `ℂ` leaves `x` unchanged. -/
@[simp, grind =]
theorem coe_cyclotomicSubfieldOfDvdEquiv {c n : ℕ} [NeZero n] (hcn : c ∣ n)
    (x : cyclotomicIntermediateField c) :
    ((cyclotomicSubfieldOfDvdEquiv hcn x : cyclotomicIntermediateField n) : ℂ) = (x : ℂ) := by
  rw [cyclotomicSubfieldOfDvdEquiv_def, AlgEquiv.trans_apply]
  rfl

/-- The restriction homomorphism
$\mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q}) \to^* \mathrm{Gal}(\mathbb{Q}(\zeta_c)/\mathbb{Q})$
for $c \mid n$. -/
noncomputable def cyclotomicRestrictHom {c n : ℕ} [NeZero n] (hcn : c ∣ n) :
    Gal(cyclotomicIntermediateField n/ℚ) →* Gal(cyclotomicIntermediateField c/ℚ) :=
  (AlgEquiv.autCongr (cyclotomicSubfieldOfDvdEquiv hcn).symm).toMonoidHom.comp
    (AlgEquiv.restrictNormalHom (cyclotomicSubfieldOfDvd hcn))

/-- Definitional unfolding of `Complex.cyclotomicRestrictHom`. -/
theorem cyclotomicRestrictHom_def {c n : ℕ} [NeZero n] (hcn : c ∣ n) :
    cyclotomicRestrictHom hcn =
      (AlgEquiv.autCongr (cyclotomicSubfieldOfDvdEquiv hcn).symm).toMonoidHom.comp
        (AlgEquiv.restrictNormalHom (cyclotomicSubfieldOfDvd hcn)) := by rfl

/-- Coercing `(cyclotomicRestrictHom hcn Ψ x)` to `ℂ` agrees with applying `Ψ` to `x` inside
`Complex.cyclotomicIntermediateField n`. -/
@[simp, grind =]
theorem coe_cyclotomicRestrictHom_apply {c n : ℕ} [NeZero n] (hcn : c ∣ n)
    (Ψ : Gal(cyclotomicIntermediateField n/ℚ)) (x : cyclotomicIntermediateField c) :
    ((cyclotomicRestrictHom hcn Ψ x : cyclotomicIntermediateField c) : ℂ) =
      (Ψ ⟨(x : ℂ), cyclotomicIntermediateField_le_of_dvd (NeZero.ne n) hcn x.2⟩ : ℂ) := by
  have hsymm : ∀ y : cyclotomicSubfieldOfDvd hcn,
      (((cyclotomicSubfieldOfDvdEquiv hcn).symm y : cyclotomicIntermediateField c) : ℂ) =
        ((y : cyclotomicIntermediateField n) : ℂ) := by
    intro y
    have hy := coe_cyclotomicSubfieldOfDvdEquiv hcn ((cyclotomicSubfieldOfDvdEquiv hcn).symm y)
    rw [AlgEquiv.apply_symm_apply] at hy
    exact hy.symm
  change (((cyclotomicSubfieldOfDvdEquiv hcn).symm
      (AlgEquiv.restrictNormalHom (cyclotomicSubfieldOfDvd hcn) Ψ
        ((cyclotomicSubfieldOfDvdEquiv hcn).symm.symm x)) :
      cyclotomicIntermediateField c) : ℂ) = _
  rw [hsymm, AlgEquiv.symm_symm, AlgEquiv.restrictNormalHom_apply]
  rfl

/-- Restricting `cyclotomicSubfieldAut n u` along `c ∣ n` yields
`cyclotomicSubfieldAut c (ZMod.unitsMap hcn u)`. -/
theorem cyclotomicRestrictHom_cyclotomicSubfieldAut {c n : ℕ} [NeZero c] [NeZero n] (hcn : c ∣ n)
    (u : (ZMod n)ˣ) :
    cyclotomicRestrictHom hcn (cyclotomicSubfieldAut n u) =
      cyclotomicSubfieldAut c (ZMod.unitsMap hcn u) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply cyclotomic_algHom_ext
  apply Subtype.ext
  change ((cyclotomicRestrictHom hcn (cyclotomicSubfieldAut n u)
      (cyclotomicZeta c) : cyclotomicIntermediateField c) : ℂ) =
    ((cyclotomicSubfieldAut c (ZMod.unitsMap hcn u) (cyclotomicZeta c) :
      cyclotomicIntermediateField c) : ℂ)
  rw [coe_cyclotomicRestrictHom_apply, cyclotomicSubfieldAut_cyclotomicZeta]
  let ζc_n : cyclotomicIntermediateField n :=
    ⟨(cyclotomicZeta c : ℂ),
      cyclotomicIntermediateField_le_of_dvd (NeZero.ne n) hcn (cyclotomicZeta c).2⟩
  have hpow_c : (cyclotomicZeta c : ℂ) ^ c = 1 := by
    exact_mod_cast (isPrimitiveRoot_cyclotomicZeta c).pow_eq_one
  have hpow_n : ζc_n ^ n = 1 := by
    apply Subtype.ext
    obtain ⟨q, hq⟩ := hcn
    change (cyclotomicZeta c : ℂ) ^ n = 1
    rw [hq, pow_mul, hpow_c, one_pow]
  change (cyclotomicSubfieldAut n u ζc_n : ℂ) = _
  rw [cyclotomicSubfieldAut_apply_of_pow_eq_one u hpow_n, IntermediateField.coe_pow,
    IntermediateField.coe_pow]
  have hmod : (u : ZMod n).val ≡ (ZMod.unitsMap hcn u : ZMod c).val [MOD c] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    change ((u : ZMod n).val : ZMod c) = ZMod.castHom hcn (ZMod c) (u : ZMod n)
    rw [← map_natCast (ZMod.castHom hcn (ZMod c)), ZMod.natCast_zmod_val]
  exact pow_eq_pow_of_modEq hmod hpow_c

/-- Every automorphism in $\mathrm{Gal}(\mathbb{Q}(\zeta_c)/\mathbb{Q})$ extends to an
automorphism in $\mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$ when $c \mid n$. -/
theorem cyclotomicRestrictHom_surjective {c n : ℕ} [NeZero n] (hcn : c ∣ n) :
    Function.Surjective (cyclotomicRestrictHom hcn) := by
  rw [cyclotomicRestrictHom_def, MonoidHom.coe_comp]
  exact (AlgEquiv.autCongr (cyclotomicSubfieldOfDvdEquiv hcn).symm).surjective.comp
    (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := cyclotomicSubfieldOfDvd hcn)
      (E := cyclotomicIntermediateField n))

/-- Two automorphisms `cyclotomicSubfieldAut n u₁` and `cyclotomicSubfieldAut n u₂` restrict to
the same automorphism of $\mathbb{Q}(\zeta_c)$ iff `u₁` and `u₂` have the same image under
`Units.map (ZMod.castHom hcn (ZMod c)).toMonoidHom`. -/
theorem cyclotomicRestrictHom_eq_iff_unitsMap {c n : ℕ} [NeZero c] [NeZero n] (hcn : c ∣ n)
    (u₁ u₂ : (ZMod n)ˣ) :
    cyclotomicRestrictHom hcn (cyclotomicSubfieldAut n u₁) =
        cyclotomicRestrictHom hcn (cyclotomicSubfieldAut n u₂) ↔
      Units.map (ZMod.castHom hcn (ZMod c)).toMonoidHom u₁ =
        Units.map (ZMod.castHom hcn (ZMod c)).toMonoidHom u₂ := by
  rw [cyclotomicRestrictHom_cyclotomicSubfieldAut, cyclotomicRestrictHom_cyclotomicSubfieldAut,
    ← cyclotomicGalGroupIso_apply, ← cyclotomicGalGroupIso_apply, MulEquiv.apply_eq_iff_eq]
  rfl

/-- Two automorphisms `cyclotomicSubfieldAut n u₁` and `cyclotomicSubfieldAut n u₂` restrict to
the same automorphism of $\mathbb{Q}(\zeta_c)$ iff their unit representatives are congruent
modulo $c$. -/
theorem cyclotomicRestrictHom_eq_iff_modEq {c n : ℕ} [NeZero c] [NeZero n] (hcn : c ∣ n)
    (u₁ u₂ : (ZMod n)ˣ) :
    cyclotomicRestrictHom hcn (cyclotomicSubfieldAut n u₁) =
        cyclotomicRestrictHom hcn (cyclotomicSubfieldAut n u₂) ↔
      ((u₁ : ZMod n).val : ℤ) ≡ ((u₂ : ZMod n).val : ℤ) [ZMOD (c : ℤ)] := by
  rw [cyclotomicRestrictHom_eq_iff_unitsMap, Units.ext_iff]
  change (ZMod.castHom hcn (ZMod c) (u₁ : ZMod n) : ZMod c) =
      ZMod.castHom hcn (ZMod c) (u₂ : ZMod n) ↔ _
  rw [← ZMod.intCast_eq_intCast_iff]
  have hcast : ∀ u : (ZMod n)ˣ,
      ZMod.castHom hcn (ZMod c) (u : ZMod n) = (((u : ZMod n).val : ℤ) : ZMod c) := by
    intro u
    rw [Int.cast_natCast, ← map_natCast (ZMod.castHom hcn (ZMod c)), ZMod.natCast_zmod_val]
  rw [hcast u₁, hcast u₂]

/-- If `κ` is a compatible coloring of modulus `c ∣ n`, then for any $\psi \in
\mathrm{Gal}(\mathbb{Q}(\zeta_c)/\mathbb{Q})$ and any integer $a$, all extensions $\Psi \in
\mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$ of $\psi$ assign the same color to
$\Psi(\eta_{n, \omega, a})$. -/
theorem color_eq_of_cyclotomicRestrictHom_eq {c n : ℕ} [NeZero c] [NeZero n] (hcn : c ∣ n)
    {ω : ℤ} (hω : IsCoprime ω (n : ℤ)) (a : ℤ) {α : Type*} {κ : ℂ → α}
    (hκ : IsColoringCompatible n ω c κ) (ψ : Gal(cyclotomicIntermediateField c/ℚ))
    {Ψ₁ Ψ₂ : Gal(cyclotomicIntermediateField n/ℚ)} (h₁ : cyclotomicRestrictHom hcn Ψ₁ = ψ)
    (h₂ : cyclotomicRestrictHom hcn Ψ₂ = ψ) :
    κ (Ψ₁ (gaussianPeriodAlg hω a) : ℂ) = κ (Ψ₂ (gaussianPeriodAlg hω a) : ℂ) := by
  let u₁ := cyclotomicGalEquivUnitsZMod n Ψ₁
  let u₂ := cyclotomicGalEquivUnitsZMod n Ψ₂
  have hΨ₁ : cyclotomicSubfieldAut n u₁ = Ψ₁ :=
    cyclotomicSubfieldAut_cyclotomicGalEquivUnitsZMod n Ψ₁
  have hΨ₂ : cyclotomicSubfieldAut n u₂ = Ψ₂ :=
    cyclotomicSubfieldAut_cyclotomicGalEquivUnitsZMod n Ψ₂
  have hmod : ((u₁ : ZMod n).val : ℤ) ≡ ((u₂ : ZMod n).val : ℤ) [ZMOD (c : ℤ)] := by
    rw [← cyclotomicRestrictHom_eq_iff_modEq hcn u₁ u₂, hΨ₁, hΨ₂, h₁, h₂]
  rw [← hΨ₁, ← hΨ₂, cyclotomicSubfieldAut_gaussianPeriodAlg,
    cyclotomicSubfieldAut_gaussianPeriodAlg]
  exact (isColoringCompatible_iff (NeZero.pos c) ω κ).mp hκ _ _ (hmod.mul_right a)

/-- The Galois automorphism `cyclotomicSubfieldAut n (-1)` acts on
`Complex.cyclotomicIntermediateField n` as complex conjugation. -/
theorem cyclotomicSubfieldAut_neg_one_eq_conj (n : ℕ) [NeZero n]
    (x : cyclotomicIntermediateField n) :
    (cyclotomicSubfieldAut n (-1) x : ℂ) = starRingEnd ℂ (x : ℂ) := by
  let conjℚ : ℂ →ₐ[ℚ] ℂ :=
    { starRingEnd ℂ with
      commutes' := fun q ↦ by
        rw [RingHom.toFun_eq_coe, eq_ratCast, map_ratCast] }
  let f₁ : cyclotomicIntermediateField n →ₐ[ℚ] ℂ :=
    (cyclotomicIntermediateField n).val.comp (cyclotomicSubfieldAut n (-1)).toAlgHom
  let f₂ : cyclotomicIntermediateField n →ₐ[ℚ] ℂ :=
    conjℚ.comp (cyclotomicIntermediateField n).val
  change f₁ x = f₂ x
  have hζ : f₁ (cyclotomicZeta n) = f₂ (cyclotomicZeta n) := by
    change (cyclotomicSubfieldAut n (-1) (cyclotomicZeta n) : ℂ) =
      starRingEnd ℂ (cyclotomicZeta n : ℂ)
    rw [cyclotomicSubfieldAut_cyclotomicZeta, IntermediateField.coe_pow]
    set m : ℕ := ((-1 : (ZMod n)ˣ) : ZMod n).val
    have hm_dvd : n ∣ m + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
        ZMod.natCast_zmod_val, Units.val_neg, Units.val_one, neg_add_cancel]
    have hpow_eq : (cyclotomicZeta n : ℂ) ^ n = 1 := by
      exact_mod_cast (isPrimitiveRoot_cyclotomicZeta n).pow_eq_one
    have hmul : (cyclotomicZeta n : ℂ) ^ m * (cyclotomicZeta n : ℂ) = 1 := by
      rw [← pow_succ]
      obtain ⟨q, hq⟩ := hm_dvd
      rw [hq, pow_mul, hpow_eq, one_pow]
    have hinv : (cyclotomicZeta n : ℂ) ^ m = (cyclotomicZeta n : ℂ)⁻¹ :=
      eq_inv_of_mul_eq_one_left hmul
    rw [hinv, coe_cyclotomicZeta, ← Complex.exp_neg, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  exact congrArg (fun f : cyclotomicIntermediateField n →ₐ[ℚ] ℂ ↦ f x)
    (cyclotomic_algHom_ext hζ)

/-- Applying `cyclotomicSubfieldAut n (-1)` to `gaussianPeriodAlg hω k` yields
`gaussianPeriod n ω (-k)`. -/
theorem cyclotomicSubfieldAut_neg_one_gaussianPeriodAlg_eq_neg {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    (cyclotomicSubfieldAut n (-1) (gaussianPeriodAlg hω k) : ℂ) = gaussianPeriod n ω (-k) := by
  rw [cyclotomicSubfieldAut_neg_one_eq_conj, coe_gaussianPeriodAlg, star_gaussianPeriod]

/-- Applying `cyclotomicSubfieldAut n (-1)` to `gaussianPeriodAlg hω k` yields the complex
conjugate of `gaussianPeriod n ω k`. -/
theorem cyclotomicSubfieldAut_neg_one_gaussianPeriodAlg_eq_star {n : ℕ} [NeZero n] {ω : ℤ}
    (hω : IsCoprime ω (n : ℤ)) (k : ℤ) :
    (cyclotomicSubfieldAut n (-1) (gaussianPeriodAlg hω k) : ℂ) =
      starRingEnd ℂ (gaussianPeriod n ω k) := by
  rw [cyclotomicSubfieldAut_neg_one_eq_conj, coe_gaussianPeriodAlg]

/-- Every element in the Galois orbit of $\eta_{n, \omega, k}$ under complex conjugation
$\langle \psi_{-1} \rangle$ equals either $\eta_{n, \omega, k}$ or $\eta_{n, \omega, -k}$; hence
any conjugation-invariant coloring assigns the same color to the entire orbit. -/
theorem color_eq_neg_of_conj_orbit {n : ℕ} [NeZero n] {ω : ℤ} (hω : IsCoprime ω (n : ℤ))
    (k : ℤ) {α : Type*} (κ : ℂ → α)
    (hconj : ∀ z : ℂ, κ (starRingEnd ℂ z) = κ z)
    (ψ : Subgroup.zpowers (cyclotomicSubfieldAut n (-1))) :
    κ (ψ.1 (gaussianPeriodAlg hω k) : ℂ) = κ (gaussianPeriod n ω k) ∧
      κ (gaussianPeriod n ω (-k)) = κ (gaussianPeriod n ω k) := by
  have hsq : cyclotomicSubfieldAut n (-1) ^ 2 = 1 := by
    rw [← cyclotomicGalGroupIso_apply, ← map_pow, neg_one_sq, map_one]
  obtain ⟨m, hm⟩ := ψ.2
  have hm' : cyclotomicSubfieldAut n (-1) ^ m = ψ.1 := hm
  have hψ_pow : ψ.1 = (1 : Gal(cyclotomicIntermediateField n/ℚ)) ∨
      ψ.1 = cyclotomicSubfieldAut n (-1) := by
    have h2 : (m % 2).toNat < 2 := by
      have h0 : 0 ≤ m % 2 := Int.emod_nonneg m (by decide)
      have hlt : m % 2 < 2 := Int.emod_lt_of_pos m (by decide)
      omega
    have hmod : ψ.1 = cyclotomicSubfieldAut n (-1) ^ (m % 2).toNat := by
      rw [← hm', ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by decide))]
      have hdiv : m = 2 * (m / 2) + m % 2 := by omega
      conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul]
    interval_cases hval : (m % 2).toNat
    · left; simpa [hval] using hmod
    · right; simpa [hval] using hmod
  refine ⟨?_, ?_⟩
  · rcases hψ_pow with h1 | h1
    · rw [h1, AlgEquiv.one_apply, coe_gaussianPeriodAlg]
    · rw [h1, cyclotomicSubfieldAut_neg_one_gaussianPeriodAlg_eq_star]
      exact hconj _
  · rw [← star_gaussianPeriod]
    exact hconj _

end Complex

end Papers.arxiv_2012_10015

end
