module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrej Zarikian, "A Generalization of
   Whyburn's Theorem, and Aperiodicity for Abelian C*-Inclusions", arXiv:2011.13460,
   https://arxiv.org/abs/2011.13460v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import PaperLib.Analysis.CStarAlgebra.StoneNakano
public import TauCeti.Analysis.CStarAlgebra.Quotient

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.UrysohnsLemma

/-!
# Aperiodic Normed Bimodules and Aperiodic $C^*$-Inclusions

This module formalizes normed bimodule aperiodicity, aperiodic unital $C^*$-inclusions, the
ideal-and-quotient exact-sequence criterion, hereditary sub-inclusion inheritance, and the
aperiodicity of the Gleason-cover $C^*$-inclusion
$C(X) \hookrightarrow C(\mathrm{GleasonCover}(X))$ under standard Lean axioms:

1. **Positive norm-one elements and nonzero hereditary $C^*$-subalgebras**: the subset
   $\mathcal{A}_1^+ = \{a \in \mathcal{A} : 0 \le a \text{ and } \|a\| = 1\}$ (`posNormOneSet`),
   nonzero hereditary $C^*$-subalgebras $\mathbb{H}(\mathcal{A})$ (`IsNonzeroHereditary`), and
   existence of positive norm-one elements in every $D \in \mathbb{H}(\mathcal{A})$
   (`IsNonzeroHereditary.exists_mem_posNormOneSet`).
2. **Aperiodic normed $\mathcal{A}$-bimodules and $C^*$-inclusions**: aperiodicity of a
   seminormed $\mathcal{A}$-bimodule (`IsAperiodicBimodule`), invariance under equivariant
   isometries (`IsAperiodicBimodule.of_isometry`), the quotient normed $\mathcal{A}$-bimodule
   $\mathcal{B} / \iota(\mathcal{A})$ (`InclusionQuotient`), aperiodicity of a unital
   $C^*$-inclusion (`IsAperiodicInclusion`), and its elementwise approximation characterization
   (`isAperiodicInclusion_iff`).
3. **Exact-sequence and sub-inclusion permanence**: the ideal normed $\mathcal{A}$-bimodule
   (`IdealBimodule`, `isAperiodicBimodule_idealBimodule_iff`), the Kwaśniewski–Meyer short
   exact sequence criterion via continuous functional calculus (`isAperiodicBimodule_of_exact`,
   `isAperiodicInclusion_of_ideal_and_quotient`), and passage to sub-inclusions under
   $*$-monomorphisms (`isAperiodicInclusion_of_comp_injective`).
4. **Aperiodicity of the Gleason cover embedding**: for every compact Hausdorff space $X$, the
   canonical embedding `ContinuousMap.gleasonCoverStarAlgHom X` is an aperiodic $C^*$-inclusion
   (`isAperiodicInclusion_gleasonCoverStarAlgHom`), accompanied by positive and negative concrete
   witnesses (`isAperiodicInclusion_gleasonCover_unitInterval`,
   `not_isAperiodicInclusion_diagComplex`).

## Main declarations

- `Papers.arxiv_2011_13460.posNormOneSet`
- `Papers.arxiv_2011_13460.IsNonzeroHereditary`
- `Papers.arxiv_2011_13460.IsNonzeroHereditary.exists_mem_posNormOneSet`
- `Papers.arxiv_2011_13460.IsAperiodicBimodule`
- `Papers.arxiv_2011_13460.InclusionQuotient`
- `Papers.arxiv_2011_13460.IsAperiodicInclusion`
- `Papers.arxiv_2011_13460.isAperiodicInclusion_iff`
- `Papers.arxiv_2011_13460.IdealBimodule`
- `Papers.arxiv_2011_13460.isAperiodicBimodule_idealBimodule_iff`
- `Papers.arxiv_2011_13460.isAperiodicBimodule_of_exact`
- `Papers.arxiv_2011_13460.isAperiodicInclusion_of_ideal_and_quotient`
- `Papers.arxiv_2011_13460.isAperiodicInclusion_of_comp_injective`
- `Papers.arxiv_2011_13460.isAperiodicInclusion_gleasonCoverStarAlgHom`

## Source correspondence

In `main.tex`:

- Section 6 (`main.tex:315`): `posNormOneSet`, `IsNonzeroHereditary`,
  `IsNonzeroHereditary.exists_mem_posNormOneSet`.
- Definition 6.1 (`main.tex:317–329`): `IsAperiodicBimodule`, `InclusionQuotient`,
  `IsAperiodicInclusion`, `isAperiodicInclusion_iff`.
- Proof of Theorem 6.2, exact-sequence reduction (`main.tex:337–340`, Kwaśniewski–Meyer
  Lemma 5.12): `IdealBimodule`, `isAperiodicBimodule_idealBimodule_iff`,
  `isAperiodicBimodule_of_exact`, `isAperiodicInclusion_of_ideal_and_quotient`.
- Proof of Theorem 6.2, injective-envelope step (`main.tex:342`, Kwaśniewski–Meyer Remark 3.17):
  `isAperiodicInclusion_of_comp_injective`, `isAperiodicInclusion_gleasonCoverStarAlgHom`.
-/

public section

namespace Papers.arxiv_2011_13460

open scoped ComplexOrder CStarAlgebra

/-! ### Positive norm-one elements and nonzero hereditary $C^*$-subalgebras -/

/-- The set $\mathcal{A}_1^+ = \{a \in \mathcal{A} : 0 \le a \text{ and } \|a\| = 1\}$ of
positive norm-one elements of a $C^*$-algebra $\mathcal{A}$. -/
def posNormOneSet (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] : Set A :=
  {a : A | 0 ≤ a ∧ ‖a‖ = 1}

/-- Equational unfolding of `posNormOneSet`. -/
theorem posNormOneSet_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] :
    posNormOneSet A = {a : A | 0 ≤ a ∧ ‖a‖ = 1} := by rfl

/-- Membership characterization of `posNormOneSet`. -/
@[simp, grind =]
theorem mem_posNormOneSet_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] {a : A} :
    a ∈ posNormOneSet A ↔ 0 ≤ a ∧ ‖a‖ = 1 := by rfl

/-- Every element of `posNormOneSet A` is nonnegative. -/
theorem nonneg_of_mem_posNormOneSet {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {a : A} (ha : a ∈ posNormOneSet A) : 0 ≤ a :=
  (mem_posNormOneSet_iff.mp ha).1

/-- Every element of `posNormOneSet A` has norm one. -/
theorem norm_eq_one_of_mem_posNormOneSet {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {a : A} (ha : a ∈ posNormOneSet A) : ‖a‖ = 1 :=
  (mem_posNormOneSet_iff.mp ha).2

/-- Every element of `posNormOneSet A` is nonzero. -/
theorem ne_zero_of_mem_posNormOneSet {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {a : A} (ha : a ∈ posNormOneSet A) : a ≠ 0 := by
  intro h0
  have hnorm := norm_eq_one_of_mem_posNormOneSet ha
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- A non-unital $*$-subalgebra $D \subseteq \mathcal{A}$ belongs to $\mathbb{H}(\mathcal{A})$
(`IsNonzeroHereditary D`) when $D$ is norm-closed, hereditary, and nonzero. -/
def IsNonzeroHereditary {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    (D : NonUnitalStarSubalgebra ℂ A) : Prop :=
  IsClosed (D : Set A) ∧ D.IsHereditary ∧ D ≠ ⊥

/-- Equational unfolding of `IsNonzeroHereditary`. -/
theorem isNonzeroHereditary_def {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    (D : NonUnitalStarSubalgebra ℂ A) :
    IsNonzeroHereditary D = (IsClosed (D : Set A) ∧ D.IsHereditary ∧ D ≠ ⊥) := by rfl

/-- Characterization of `IsNonzeroHereditary`. -/
@[simp, grind =]
theorem isNonzeroHereditary_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {D : NonUnitalStarSubalgebra ℂ A} :
    IsNonzeroHereditary D ↔ IsClosed (D : Set A) ∧ D.IsHereditary ∧ D ≠ ⊥ := by rfl

/-- Norm-closedness of a nonzero hereditary $C^*$-subalgebra. -/
theorem IsNonzeroHereditary.isClosed {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {D : NonUnitalStarSubalgebra ℂ A} (hD : IsNonzeroHereditary D) : IsClosed (D : Set A) :=
  (isNonzeroHereditary_iff.mp hD).1

/-- Hereditary property of a nonzero hereditary $C^*$-subalgebra. -/
theorem IsNonzeroHereditary.isHereditary {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {D : NonUnitalStarSubalgebra ℂ A} (hD : IsNonzeroHereditary D) : D.IsHereditary :=
  (isNonzeroHereditary_iff.mp hD).2.1

/-- Non-triviality (`D ≠ ⊥`) of a nonzero hereditary $C^*$-subalgebra. -/
theorem IsNonzeroHereditary.ne_bot {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {D : NonUnitalStarSubalgebra ℂ A} (hD : IsNonzeroHereditary D) : D ≠ ⊥ :=
  (isNonzeroHereditary_iff.mp hD).2.2

/-- Constructor for `IsNonzeroHereditary` from `D.IsHereditary` and `D ≠ ⊥`. -/
theorem IsNonzeroHereditary.of_isHereditary {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] {D : NonUnitalStarSubalgebra ℂ A} (hD : D.IsHereditary) (hne : D ≠ ⊥) :
    IsNonzeroHereditary D :=
  isNonzeroHereditary_iff.mpr ⟨hD.isClosed, hD, hne⟩

/-- Every nonzero hereditary $C^*$-subalgebra $D \in \mathbb{H}(\mathcal{A})$ of a
$*$-ordered $C^*$-algebra contains a positive norm-one element $d \in D_1^+$. -/
theorem IsNonzeroHereditary.exists_mem_posNormOneSet {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {D : NonUnitalStarSubalgebra ℂ A}
    (hD : IsNonzeroHereditary D) : ∃ d ∈ D, d ∈ posNormOneSet A := by
  have hx : ∃ x ∈ D, x ≠ 0 := by
    by_contra! hzero
    exact hD.ne_bot (eq_bot_iff.mpr fun x hxD ↦ by rw [hzero x hxD]; exact zero_mem ⊥)
  obtain ⟨x, hxD, hx0⟩ := hx
  let c : A := star x * x
  have hcD : c ∈ D := mul_mem (star_mem hxD) hxD
  have hc_nonneg : 0 ≤ c := star_mul_self_nonneg x
  have hc_norm : ‖c‖ = ‖x‖ * ‖x‖ := CStarRing.norm_star_mul_self
  have hc_pos : 0 < ‖c‖ := by
    rw [hc_norm]
    exact mul_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hx0)
  refine ⟨(‖c‖⁻¹ : ℝ) • c, ?_, mem_posNormOneSet_iff.mpr ⟨?_, ?_⟩⟩
  · rw [show (‖c‖⁻¹ : ℝ) • c = ((‖c‖⁻¹ : ℝ) : ℂ) • c from (Complex.coe_smul ‖c‖⁻¹ c).symm]
    exact SMulMemClass.smul_mem ((‖c‖⁻¹ : ℝ) : ℂ) hcD
  · exact smul_nonneg (inv_nonneg.mpr hc_pos.le) hc_nonneg
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']

/-! ### Aperiodic normed $\mathcal{A}$-bimodules and $C^*$-inclusions -/

/-- A seminormed $\mathcal{A}$-bimodule $X$ over a unital $C^*$-algebra $\mathcal{A}$ is
*aperiodic* if for all $x \in X$, $\varepsilon > 0$, and $D \in \mathbb{H}(\mathcal{A})$, there
exists $d \in D_1^+$ such that $\|d \cdot x \cdot d\| < \varepsilon$. -/
def IsAperiodicBimodule (A X : Type*) [CStarAlgebra A] [PartialOrder A]
    [SeminormedAddCommGroup X] [Module A X] [Module Aᵐᵒᵖ X] : Prop :=
  ∀ (x : X) (ε : ℝ), 0 < ε → ∀ D : NonUnitalStarSubalgebra ℂ A, IsNonzeroHereditary D →
    ∃ d ∈ D, d ∈ posNormOneSet A ∧ ‖MulOpposite.op d • (d • x)‖ < ε

/-- Equational unfolding of `IsAperiodicBimodule`. -/
theorem isAperiodicBimodule_def (A X : Type*) [CStarAlgebra A] [PartialOrder A]
    [SeminormedAddCommGroup X] [Module A X] [Module Aᵐᵒᵖ X] :
    IsAperiodicBimodule A X =
      (∀ (x : X) (ε : ℝ), 0 < ε → ∀ D : NonUnitalStarSubalgebra ℂ A, IsNonzeroHereditary D →
        ∃ d ∈ D, d ∈ posNormOneSet A ∧ ‖MulOpposite.op d • (d • x)‖ < ε) := by rfl

/-- Characterization of `IsAperiodicBimodule`. -/
@[simp, grind =]
theorem isAperiodicBimodule_iff {A X : Type*} [CStarAlgebra A] [PartialOrder A]
    [SeminormedAddCommGroup X] [Module A X] [Module Aᵐᵒᵖ X] :
    IsAperiodicBimodule A X ↔
      ∀ (x : X) (ε : ℝ), 0 < ε → ∀ D : NonUnitalStarSubalgebra ℂ A, IsNonzeroHereditary D →
        ∃ d ∈ D, d ∈ posNormOneSet A ∧ ‖MulOpposite.op d • (d • x)‖ < ε := by rfl

/-- Aperiodicity pulls back along any zero-preserving isometric map between seminormed
$\mathcal{A}$-bimodules that intertwines symmetric compressions $x \mapsto d \cdot x \cdot d$. -/
theorem IsAperiodicBimodule.of_isometry {A X Y : Type*} [CStarAlgebra A] [PartialOrder A]
    [SeminormedAddCommGroup X] [Module A X] [Module Aᵐᵒᵖ X]
    [SeminormedAddCommGroup Y] [Module A Y] [Module Aᵐᵒᵖ Y]
    {f : X → Y} (hf_iso : Isometry f) (hf0 : f 0 = 0)
    (hf_eqv : ∀ (d : A) (x : X),
      f (MulOpposite.op d • (d • x)) = MulOpposite.op d • (d • f x))
    (hY : IsAperiodicBimodule A Y) : IsAperiodicBimodule A X := by
  rw [isAperiodicBimodule_iff] at hY ⊢
  intro x ε hε D hD
  obtain ⟨d, hdD, hd1, hlt⟩ := hY (f x) ε hε D hD
  refine ⟨d, hdD, hd1, ?_⟩
  rwa [← hf_iso.norm_map_of_map_zero hf0 (MulOpposite.op d • (d • x)), hf_eqv]

/-- Two seminormed $\mathcal{A}$-bimodules related by a surjective $\mathbb{C}$-linear isometry
intertwining the left and right $\mathcal{A}$-actions have equivalent aperiodicity. -/
theorem isAperiodicBimodule_congr {A X Y : Type*} [CStarAlgebra A] [PartialOrder A]
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] [Module A X] [Module Aᵐᵒᵖ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] [Module A Y] [Module Aᵐᵒᵖ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (hleft : ∀ (a : A) (x : X), e (a • x) = a • e x)
    (hright : ∀ (a : Aᵐᵒᵖ) (x : X), e (a • x) = a • e x) :
    IsAperiodicBimodule A X ↔ IsAperiodicBimodule A Y := by
  refine ⟨fun hX ↦ IsAperiodicBimodule.of_isometry e.symm.isometry (map_zero _) (fun d y ↦ ?_) hX,
    IsAperiodicBimodule.of_isometry e.isometry (map_zero _) fun d x ↦ by rw [hright, hleft]⟩
  apply e.injective
  rw [e.apply_symm_apply, hright, hleft, e.apply_symm_apply]

private theorem norm_starAlgHom_le {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  let ψ := φ.toNonUnitalStarAlgHom
  have hmk : ψ.quotientKerHom (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker ψ) a) = φ a :=
    ψ.quotientKerHom_mk a
  rw [← hmk, ψ.isometry_quotientKerHom.norm_map_of_map_zero (map_zero _)]
  exact TwoSidedIdeal.Quotient.norm_mk_le (TwoSidedIdeal.ker ψ) a

/-- The quotient normed $\mathcal{A}$-bimodule $\mathcal{B} / \iota(\mathcal{A})$ associated to a
unital $*$-homomorphism $\iota : \mathcal{A} \to \mathcal{B}$ of $C^*$-algebras. -/
@[expose] def InclusionQuotient {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) : Type _ :=
  B ⧸ LinearMap.range ι.toLinearMap

noncomputable instance instNormedAddCommGroupInclusionQuotient {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B) : NormedAddCommGroup (InclusionQuotient ι) :=
  have : IsClosed (LinearMap.range ι.toLinearMap : Set B) := StarAlgHom.isClosed_setRange ι
  Submodule.Quotient.normedAddCommGroup (LinearMap.range ι.toLinearMap)

noncomputable instance instNormedSpaceInclusionQuotient {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B) : NormedSpace ℂ (InclusionQuotient ι) :=
  Submodule.Quotient.normedSpace (LinearMap.range ι.toLinearMap) ℂ

/-- Canonical $\mathbb{C}$-linear quotient projection
$\mathcal{B} \to \mathcal{B} / \iota(\mathcal{A})$. -/
noncomputable def InclusionQuotient.mk {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) : B →ₗ[ℂ] InclusionQuotient ι :=
  (LinearMap.range ι.toLinearMap).mkQ

/-- Surjectivity of the quotient projection `InclusionQuotient.mk ι`. -/
theorem InclusionQuotient.mk_surjective {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) : Function.Surjective (InclusionQuotient.mk ι) :=
  Submodule.Quotient.mk_surjective (LinearMap.range ι.toLinearMap)

/-- Every element in the image of $\iota$ maps to zero in `InclusionQuotient ι`. -/
@[simp]
theorem InclusionQuotient.mk_iota {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (a : A) : InclusionQuotient.mk ι (ι a) = 0 :=
  (Submodule.Quotient.mk_eq_zero (LinearMap.range ι.toLinearMap)).mpr ⟨a, rfl⟩

/-- The quotient projection `InclusionQuotient.mk ι` is norm-contractive. -/
theorem InclusionQuotient.norm_mk_le {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (b : B) : ‖InclusionQuotient.mk ι b‖ ≤ ‖b‖ :=
  Submodule.Quotient.norm_mk_le (LinearMap.range ι.toLinearMap) b

/-- Strict quotient-norm bound characterization on `InclusionQuotient ι`. -/
theorem InclusionQuotient.norm_mk_lt_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} {b : B} {ε : ℝ} :
    ‖InclusionQuotient.mk ι b‖ < ε ↔ ∃ a : A, ‖b - ι a‖ < ε := by
  constructor
  · intro hlt
    have hlt' : ‖(Submodule.Quotient.mk b : B ⧸ LinearMap.range ι.toLinearMap)‖ < ε := hlt
    obtain ⟨m, hm_eq, hm_norm⟩ :=
      Submodule.Quotient.norm_mk_lt
        (Submodule.Quotient.mk b : B ⧸ LinearMap.range ι.toLinearMap) (sub_pos.mpr hlt')
    rw [add_sub_cancel] at hm_norm
    have hmem : b - m ∈ LinearMap.range ι.toLinearMap :=
      (Submodule.Quotient.eq (LinearMap.range ι.toLinearMap)).mp hm_eq.symm
    obtain ⟨a, ha⟩ := hmem
    refine ⟨a, ?_⟩
    have hbm : b - ι a = m := by
      have ha' : ι a = b - m := ha
      rw [ha', sub_sub_cancel]
    rwa [hbm]
  · rintro ⟨a, ha⟩
    have hmk : InclusionQuotient.mk ι b = InclusionQuotient.mk ι (b - ι a) := by
      rw [map_sub, InclusionQuotient.mk_iota, sub_zero]
    rw [hmk]
    exact (InclusionQuotient.norm_mk_le ι (b - ι a)).trans_lt ha

noncomputable instance instModuleInclusionQuotient {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B) : Module A (InclusionQuotient ι) where
  smul a x :=
    Submodule.liftQ (LinearMap.range ι.toLinearMap)
      ((LinearMap.range ι.toLinearMap).mkQ.comp (LinearMap.mulLeft ℂ (ι a)))
      (by
        rintro _ ⟨c, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a * c, map_mul ι a c⟩) x
  one_smul x := by
    obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
    change InclusionQuotient.mk ι (ι 1 * b) = InclusionQuotient.mk ι b
    rw [map_one, one_mul]
  mul_smul a₁ a₂ x := by
    obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
    change InclusionQuotient.mk ι (ι (a₁ * a₂) * b) = InclusionQuotient.mk ι (ι a₁ * (ι a₂ * b))
    rw [map_mul ι, mul_assoc]
  smul_zero a := map_zero _
  smul_add a x y := map_add _ x y
  add_smul a₁ a₂ x := by
    obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
    change InclusionQuotient.mk ι (ι (a₁ + a₂) * b) =
      InclusionQuotient.mk ι (ι a₁ * b) + InclusionQuotient.mk ι (ι a₂ * b)
    rw [map_add ι, add_mul, map_add]
  zero_smul x := by
    obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
    change InclusionQuotient.mk ι (ι 0 * b) = 0
    rw [map_zero, zero_mul, map_zero]

noncomputable instance instModuleOpInclusionQuotient {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B) : Module Aᵐᵒᵖ (InclusionQuotient ι) where
  smul u x :=
    Submodule.liftQ (LinearMap.range ι.toLinearMap)
      ((LinearMap.range ι.toLinearMap).mkQ.comp (LinearMap.mulRight ℂ (ι u.unop)))
      (by
        rintro _ ⟨c, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨c * u.unop, map_mul ι c u.unop⟩) x
  one_smul x := by
    obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
    change InclusionQuotient.mk ι (b * ι 1) = InclusionQuotient.mk ι b
    rw [map_one, mul_one]
  mul_smul u₁ u₂ x := by
    obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
    change InclusionQuotient.mk ι (b * ι (u₂.unop * u₁.unop)) =
      InclusionQuotient.mk ι ((b * ι u₂.unop) * ι u₁.unop)
    rw [map_mul ι, mul_assoc]
  smul_zero u := map_zero _
  smul_add u x y := map_add _ x y
  add_smul u₁ u₂ x := by
    obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
    change InclusionQuotient.mk ι (b * ι (u₁.unop + u₂.unop)) =
      InclusionQuotient.mk ι (b * ι u₁.unop) + InclusionQuotient.mk ι (b * ι u₂.unop)
    rw [map_add ι, mul_add, map_add]
  zero_smul x := by
    obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
    change InclusionQuotient.mk ι (b * ι 0) = 0
    rw [map_zero, mul_zero, map_zero]

/-- Left $\mathcal{A}$-action formula on `InclusionQuotient.mk ι b`. -/
@[simp, grind =]
theorem InclusionQuotient.smul_mk {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (a : A) (b : B) :
    a • InclusionQuotient.mk ι b = InclusionQuotient.mk ι (ι a * b) := by rfl

/-- Right $\mathcal{A}$-action formula on `InclusionQuotient.mk ι b`. -/
@[simp, grind =]
theorem InclusionQuotient.op_smul_mk {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (a : A) (b : B) :
    MulOpposite.op a • InclusionQuotient.mk ι b = InclusionQuotient.mk ι (b * ι a) := by rfl

instance instSMulCommClassInclusionQuotient {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) : SMulCommClass A Aᵐᵒᵖ (InclusionQuotient ι) where
  smul_comm a u x := by
    obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
    rw [← MulOpposite.op_unop u, InclusionQuotient.op_smul_mk, InclusionQuotient.smul_mk,
      InclusionQuotient.smul_mk, InclusionQuotient.op_smul_mk, mul_assoc]

instance instIsBoundedSMulInclusionQuotient {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) : IsBoundedSMul A (InclusionQuotient ι) :=
  IsBoundedSMul.of_norm_smul_le fun a x ↦ by
    by_cases ha : a = 0
    · simp [ha]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨b, hb_eq, hb_norm⟩ :=
        Submodule.Quotient.norm_mk_lt x (div_pos hε ha_pos)
      have hxb : InclusionQuotient.mk ι b = x := hb_eq
      conv_lhs => rw [← hxb, InclusionQuotient.smul_mk]
      calc ‖InclusionQuotient.mk ι (ι a * b)‖
          ≤ ‖ι a * b‖ := InclusionQuotient.norm_mk_le ι (ι a * b)
        _ ≤ ‖ι a‖ * ‖b‖ := norm_mul_le _ _
        _ ≤ ‖a‖ * ‖b‖ := mul_le_mul_of_nonneg_right (norm_starAlgHom_le ι a) (norm_nonneg b)
        _ ≤ ‖a‖ * (‖x‖ + ε / ‖a‖) := mul_le_mul_of_nonneg_left hb_norm.le ha_pos.le
        _ = ‖a‖ * ‖x‖ + ε := by field_simp

instance instIsBoundedSMulOpInclusionQuotient {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) : IsBoundedSMul Aᵐᵒᵖ (InclusionQuotient ι) :=
  IsBoundedSMul.of_norm_smul_le fun u x ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨b, hb_eq, hb_norm⟩ :=
        Submodule.Quotient.norm_mk_lt x (div_pos hε hu_pos)
      have hxb : InclusionQuotient.mk ι b = x := hb_eq
      conv_lhs => rw [← hxb, ← MulOpposite.op_unop u, InclusionQuotient.op_smul_mk]
      calc ‖InclusionQuotient.mk ι (b * ι u.unop)‖
          ≤ ‖b * ι u.unop‖ := InclusionQuotient.norm_mk_le ι (b * ι u.unop)
        _ ≤ ‖b‖ * ‖ι u.unop‖ := norm_mul_le _ _
        _ ≤ ‖b‖ * ‖u.unop‖ :=
            mul_le_mul_of_nonneg_left (norm_starAlgHom_le ι u.unop) (norm_nonneg b)
        _ = ‖u‖ * ‖b‖ := by rw [MulOpposite.norm_unop, mul_comm]
        _ ≤ ‖u‖ * (‖x‖ + ε / ‖u‖) := mul_le_mul_of_nonneg_left hb_norm.le hu_pos.le
        _ = ‖u‖ * ‖x‖ + ε := by field_simp

/-- A unital $*$-homomorphism $\iota : \mathcal{A} \to \mathcal{B}$ of $C^*$-algebras is an
*aperiodic $C^*$-inclusion* if the quotient normed $\mathcal{A}$-bimodule
$\mathcal{B} / \iota(\mathcal{A})$ is aperiodic. -/
def IsAperiodicInclusion {A B : Type*} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) : Prop :=
  IsAperiodicBimodule A (InclusionQuotient ι)

/-- Equational unfolding of `IsAperiodicInclusion`. -/
theorem isAperiodicInclusion_def {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B) :
    IsAperiodicInclusion ι = IsAperiodicBimodule A (InclusionQuotient ι) := by rfl

/-- Elementwise characterization of an aperiodic $C^*$-inclusion: $\iota : \mathcal{A} \to
\mathcal{B}$ is aperiodic if and only if for all $b \in \mathcal{B}$, $\varepsilon > 0$, and
$D \in \mathbb{H}(\mathcal{A})$, there exist $d \in D_1^+$ and $a \in \mathcal{A}$ with
$\|\iota(d) b \iota(d) - \iota(a)\| < \varepsilon$. -/
@[simp, grind =]
theorem isAperiodicInclusion_iff {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B} :
    IsAperiodicInclusion ι ↔
      ∀ (b : B) (ε : ℝ), 0 < ε →
        ∀ D : NonUnitalStarSubalgebra ℂ A, IsNonzeroHereditary D →
          ∃ d ∈ D, d ∈ posNormOneSet A ∧ ∃ a : A, ‖ι d * b * ι d - ι a‖ < ε := by
  rw [isAperiodicInclusion_def, isAperiodicBimodule_iff]
  constructor
  · intro h b ε hε D hD
    obtain ⟨d, hdD, hd1, hlt⟩ := h (InclusionQuotient.mk ι b) ε hε D hD
    rw [InclusionQuotient.smul_mk, InclusionQuotient.op_smul_mk,
      InclusionQuotient.norm_mk_lt_iff] at hlt
    exact ⟨d, hdD, hd1, hlt⟩
  · intro h x ε hε D hD
    obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
    obtain ⟨d, hdD, hd1, ha⟩ := h b ε hε D hD
    refine ⟨d, hdD, hd1, ?_⟩
    rw [InclusionQuotient.smul_mk, InclusionQuotient.op_smul_mk,
      InclusionQuotient.norm_mk_lt_iff]
    exact ha

/-! ### Ideal bimodule, exact-sequence criterion, and sub-inclusion inheritance -/

/-- A closed two-sided ideal $\mathcal{J} \subseteq \mathcal{B}$ viewed as a normed
$\mathcal{A}$-bimodule along $\iota : \mathcal{A} \to \mathcal{B}$. -/
@[expose] def IdealBimodule {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (_ι : A →⋆ₐ[ℂ] B) (J : TwoSidedIdeal B) : Type _ :=
  J

noncomputable instance instNormedAddCommGroupIdealBimodule {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B) (J : TwoSidedIdeal B) [IsClosed (J : Set B)] :
    NormedAddCommGroup (IdealBimodule ι J) :=
  inferInstanceAs (NormedAddCommGroup J)

noncomputable instance instNormedSpaceIdealBimodule {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B) (J : TwoSidedIdeal B) [IsClosed (J : Set B)] :
    NormedSpace ℂ (IdealBimodule ι J) :=
  inferInstanceAs (NormedSpace ℂ J)

/-- Constructor placing an element $j \in \mathcal{J}$ into `IdealBimodule ι J`. -/
def IdealBimodule.mk {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (J : TwoSidedIdeal B) (j : B) (hj : j ∈ J) : IdealBimodule ι J :=
  ⟨j, hj⟩

/-- Underlying element in $\mathcal{B}$ of a vector in `IdealBimodule ι J`. -/
def IdealBimodule.val {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} {J : TwoSidedIdeal B} (x : IdealBimodule ι J) : B :=
  Subtype.val (p := (· ∈ J)) x

/-- Every vector in `IdealBimodule ι J` belongs to the ideal $J$. -/
theorem IdealBimodule.val_mem {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} {J : TwoSidedIdeal B} (x : IdealBimodule ι J) : x.val ∈ J :=
  Subtype.prop x

/-- Evaluation of `IdealBimodule.val` on `IdealBimodule.mk`. -/
@[simp]
theorem IdealBimodule.val_mk {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (J : TwoSidedIdeal B) (j : B) (hj : j ∈ J) :
    (IdealBimodule.mk ι J j hj).val = j := by rfl

/-- Norm preservation of `IdealBimodule.val`. -/
@[simp]
theorem IdealBimodule.norm_val {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} {J : TwoSidedIdeal B} [IsClosed (J : Set B)] (x : IdealBimodule ι J) :
    ‖x.val‖ = ‖x‖ := by rfl

instance instModuleIdealBimodule {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (J : TwoSidedIdeal B) [IsClosed (J : Set B)] :
    Module A (IdealBimodule ι J) where
  smul a j := ⟨ι a * j.1, J.mul_mem_left (ι a) j.1 j.2⟩
  one_smul j := Subtype.ext <| by change ι 1 * j.1 = j.1; rw [map_one, one_mul]
  mul_smul a₁ a₂ j := Subtype.ext <| by
    change ι (a₁ * a₂) * j.1 = ι a₁ * (ι a₂ * j.1); rw [map_mul, mul_assoc]
  smul_zero a := Subtype.ext <| by change ι a * 0 = 0; rw [mul_zero]
  smul_add a j₁ j₂ := Subtype.ext <| by
    change ι a * (j₁.1 + j₂.1) = ι a * j₁.1 + ι a * j₂.1; rw [mul_add]
  add_smul a₁ a₂ j := Subtype.ext <| by
    change ι (a₁ + a₂) * j.1 = ι a₁ * j.1 + ι a₂ * j.1; rw [map_add, add_mul]
  zero_smul j := Subtype.ext <| by change ι 0 * j.1 = 0; rw [map_zero, zero_mul]

instance instModuleOpIdealBimodule {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (J : TwoSidedIdeal B) [IsClosed (J : Set B)] :
    Module Aᵐᵒᵖ (IdealBimodule ι J) where
  smul u j := ⟨j.1 * ι u.unop, J.mul_mem_right j.1 (ι u.unop) j.2⟩
  one_smul j := Subtype.ext <| by change j.1 * ι 1 = j.1; rw [map_one, mul_one]
  mul_smul u₁ u₂ j := Subtype.ext <| by
    change j.1 * ι (u₂.unop * u₁.unop) = (j.1 * ι u₂.unop) * ι u₁.unop; rw [map_mul, mul_assoc]
  smul_zero u := Subtype.ext <| by change 0 * ι u.unop = 0; rw [zero_mul]
  smul_add u j₁ j₂ := Subtype.ext <| by
    change (j₁.1 + j₂.1) * ι u.unop = j₁.1 * ι u.unop + j₂.1 * ι u.unop; rw [add_mul]
  add_smul u₁ u₂ j := Subtype.ext <| by
    change j.1 * ι (u₁.unop + u₂.unop) = j.1 * ι u₁.unop + j.1 * ι u₂.unop; rw [map_add, mul_add]
  zero_smul j := Subtype.ext <| by change j.1 * ι 0 = 0; rw [map_zero, mul_zero]

/-- Left $\mathcal{A}$-action formula on `IdealBimodule.val`. -/
@[simp, grind =]
theorem IdealBimodule.val_smul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} {J : TwoSidedIdeal B} [IsClosed (J : Set B)]
    (a : A) (x : IdealBimodule ι J) : (a • x).val = ι a * x.val := by rfl

/-- Right $\mathcal{A}$-action formula on `IdealBimodule.val`. -/
@[simp, grind =]
theorem IdealBimodule.val_op_smul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} {J : TwoSidedIdeal B} [IsClosed (J : Set B)]
    (a : A) (x : IdealBimodule ι J) : (MulOpposite.op a • x).val = x.val * ι a := by rfl

instance instSMulCommClassIdealBimodule {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (J : TwoSidedIdeal B) [IsClosed (J : Set B)] :
    SMulCommClass A Aᵐᵒᵖ (IdealBimodule ι J) where
  smul_comm a u j := Subtype.ext <| by
    change ι a * (j.1 * ι u.unop) = (ι a * j.1) * ι u.unop
    rw [mul_assoc]

instance instIsBoundedSMulIdealBimodule {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (J : TwoSidedIdeal B) [IsClosed (J : Set B)] :
    IsBoundedSMul A (IdealBimodule ι J) :=
  IsBoundedSMul.of_norm_smul_le fun a j ↦ by
    rw [← IdealBimodule.norm_val (a • j), IdealBimodule.val_smul, ← IdealBimodule.norm_val j]
    exact (norm_mul_le (ι a) j.val).trans
      (mul_le_mul_of_nonneg_right (norm_starAlgHom_le ι a) (norm_nonneg j.val))

instance instIsBoundedSMulOpIdealBimodule {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (J : TwoSidedIdeal B) [IsClosed (J : Set B)] :
    IsBoundedSMul Aᵐᵒᵖ (IdealBimodule ι J) :=
  IsBoundedSMul.of_norm_smul_le fun u j ↦ by
    rw [← MulOpposite.op_unop u, ← IdealBimodule.norm_val (MulOpposite.op u.unop • j),
      IdealBimodule.val_op_smul, ← IdealBimodule.norm_val j]
    calc ‖j.val * ι u.unop‖
        ≤ ‖j.val‖ * ‖ι u.unop‖ := norm_mul_le j.val (ι u.unop)
      _ ≤ ‖j.val‖ * ‖u.unop‖ :=
          mul_le_mul_of_nonneg_left (norm_starAlgHom_le ι u.unop) (norm_nonneg j.val)
      _ = ‖MulOpposite.op u.unop‖ * ‖j.val‖ := by rw [MulOpposite.norm_op, mul_comm]

/-- Elementwise characterization of aperiodicity for `IdealBimodule ι J`. -/
theorem isAperiodicBimodule_idealBimodule_iff {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B} {J : TwoSidedIdeal B} [IsClosed (J : Set B)] :
    IsAperiodicBimodule A (IdealBimodule ι J) ↔
      ∀ (j : B), j ∈ J → ∀ (ε : ℝ), 0 < ε →
        ∀ D : NonUnitalStarSubalgebra ℂ A, IsNonzeroHereditary D →
          ∃ d ∈ D, d ∈ posNormOneSet A ∧ ‖ι d * j * ι d‖ < ε := by
  rw [isAperiodicBimodule_iff]
  constructor
  · intro h j hj ε hε D hD
    obtain ⟨d, hdD, hd1, hlt⟩ := h (IdealBimodule.mk ι J j hj) ε hε D hD
    refine ⟨d, hdD, hd1, ?_⟩
    simpa [← IdealBimodule.norm_val, mul_assoc] using hlt
  · intro h x ε hε D hD
    obtain ⟨d, hdD, hd1, hlt⟩ := h x.val x.val_mem ε hε D hD
    refine ⟨d, hdD, hd1, ?_⟩
    simpa [← IdealBimodule.norm_val, mul_assoc] using hlt

private theorem eq_zero_of_mem_bot_nonUnitalStarSubalgebra {B : Type*} [NonUnitalCStarAlgebra B]
    {x : B} (hx : x ∈ (⊥ : NonUnitalStarSubalgebra ℂ B)) : x = 0 := by
  let Z : NonUnitalStarSubalgebra ℂ B :=
    { carrier := {0}
      mul_mem' := by rintro _ _ rfl rfl; exact mul_zero 0
      add_mem' := by rintro _ _ rfl rfl; exact add_zero 0
      zero_mem' := rfl
      smul_mem' := by rintro c _ rfl; exact smul_zero c
      star_mem' := by rintro _ rfl; exact star_zero B }
  exact (bot_le : (⊥ : NonUnitalStarSubalgebra ℂ B) ≤ Z) hx

/-- Continuous functional calculus unit-cutoff lemma: for any positive norm-one element
$d_1 \in D_1^+$ of a nonzero hereditary $C^*$-subalgebra $D$ and any $\delta \in (0, 1/2)$,
there exist $u \in D$ and a nonzero hereditary $C^*$-subalgebra $D' \le D$ such that
$0 \le u$, $\|u\| \le 1$, $\|u - d_1\| \le \delta$, and $u x = x = x u$ for all $x \in D'$. -/
private theorem exists_local_unit_hereditary {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {D : NonUnitalStarSubalgebra ℂ A} (hD : IsNonzeroHereditary D)
    {d₁ : A} (hd₁D : d₁ ∈ D) (hd₁_pos : d₁ ∈ posNormOneSet A) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ∃ (u : A) (D' : NonUnitalStarSubalgebra ℂ A),
      u ∈ D ∧ ‖u‖ ≤ 1 ∧ ‖u - d₁‖ ≤ δ ∧ IsNonzeroHereditary D' ∧ D' ≤ D ∧
        ∀ x ∈ D', u * x = x ∧ x * u = x := by
  have hd₁_nonneg : 0 ≤ d₁ := nonneg_of_mem_posNormOneSet hd₁_pos
  have hd₁_norm : ‖d₁‖ = 1 := norm_eq_one_of_mem_posNormOneSet hd₁_pos
  have hd₁_sa : IsSelfAdjoint d₁ := hd₁_nonneg.isSelfAdjoint
  have h1mδ : 0 < 1 - δ := by linarith
  have : Nontrivial A := nontrivial_of_ne d₁ 0 (ne_zero_of_mem_posNormOneSet hd₁_pos)
  have hspec_Icc : ∀ t ∈ spectrum ℝ d₁, t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    refine ⟨spectrum_nonneg_of_nonneg hd₁_nonneg ht, ?_⟩
    have hle :=
      norm_apply_le_norm_cfc (fun x : ℝ ↦ x) d₁ ht continuous_id.continuousOn hd₁_sa
    rw [cfc_id' ℝ d₁, hd₁_norm, Real.norm_of_nonneg (spectrum_nonneg_of_nonneg hd₁_nonneg ht)]
      at hle
    exact hle
  have h1_mem_spec : (1 : ℝ) ∈ spectrum ℝ d₁ := by
    have hgreat :=
      IsGreatest.norm_cfc (fun x : ℝ ↦ x) d₁ continuous_id.continuousOn hd₁_sa
    rw [cfc_id' ℝ d₁, hd₁_norm] at hgreat
    obtain ⟨t, ht, htnorm⟩ := hgreat.1
    dsimp only at htnorm
    rw [Real.norm_of_nonneg (spectrum_nonneg_of_nonneg hd₁_nonneg ht)] at htnorm
    rwa [← htnorm]
  let uFun : ℝ → ℝ := fun t ↦ min (max t 0 / (1 - δ)) 1
  let cFun : ℝ → ℝ := fun t ↦ max 0 ((t - (1 - δ)) / δ)
  have hu_cont : Continuous uFun :=
    ((continuous_id.max continuous_const).div_const (1 - δ)).min continuous_const
  have hc_cont : Continuous cFun :=
    continuous_const.max ((continuous_id.sub continuous_const).div_const δ)
  let u : A := cfc uFun d₁
  let c : A := cfc cFun d₁
  have hu_nonneg : 0 ≤ u := cfc_nonneg fun t _ ↦ by
    dsimp only [uFun]
    exact le_min (div_nonneg (le_max_right t 0) h1mδ.le) zero_le_one
  have hc_nonneg : 0 ≤ c := cfc_nonneg fun t _ ↦ le_max_left 0 _
  have hu_le : u ≤ (1 / (1 - δ) : ℝ) • d₁ := by
    have hlin : (1 / (1 - δ) : ℝ) • d₁ = cfc (fun t : ℝ ↦ (1 / (1 - δ)) * t) d₁ := by
      rw [cfc_const_mul (1 / (1 - δ)) (fun t : ℝ ↦ t) d₁ continuous_id.continuousOn,
        cfc_id' ℝ d₁]
    rw [hlin]
    refine cfc_mono (hf := hu_cont.continuousOn)
      (hg := (continuous_const.mul continuous_id).continuousOn) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (hspec_Icc t ht).1
    dsimp only [uFun]
    rw [max_eq_left ht0, one_div_mul_eq_div]
    exact min_le_left _ _
  have hc_le : c ≤ (1 / δ : ℝ) • d₁ := by
    have hlin : (1 / δ : ℝ) • d₁ = cfc (fun t : ℝ ↦ (1 / δ) * t) d₁ := by
      rw [cfc_const_mul (1 / δ) (fun t : ℝ ↦ t) d₁ continuous_id.continuousOn,
        cfc_id' ℝ d₁]
    rw [hlin]
    refine cfc_mono (hf := hc_cont.continuousOn)
      (hg := (continuous_const.mul continuous_id).continuousOn) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (hspec_Icc t ht).1
    dsimp only [cFun]
    rw [one_div_mul_eq_div]
    refine max_le (div_nonneg ht0 hδ0.le) ?_
    exact div_le_div_of_nonneg_right (by linarith) hδ0.le
  have hsmul_mem : ∀ r : ℝ, r • d₁ ∈ D := fun r ↦ by
    rw [show r • d₁ = (r : ℂ) • d₁ from (Complex.coe_smul r d₁).symm]
    exact SMulMemClass.smul_mem (r : ℂ) hd₁D
  have huD : u ∈ D := hD.isHereditary.mem_of_nonneg_of_le (hsmul_mem _) hu_nonneg hu_le
  have hcD : c ∈ D := hD.isHereditary.mem_of_nonneg_of_le (hsmul_mem _) hc_nonneg hc_le
  have hu_norm : ‖u‖ ≤ 1 := norm_cfc_le zero_le_one fun t _ ↦ by
    dsimp only [uFun]
    rw [Real.norm_of_nonneg (le_min (div_nonneg (le_max_right t 0) h1mδ.le) zero_le_one)]
    exact min_le_right _ _
  have hu_diff : ‖u - d₁‖ ≤ δ := by
    have hsub : u - d₁ = cfc (fun t : ℝ ↦ uFun t - t) d₁ := by
      dsimp only [u]
      conv_lhs => rhs; rw [← cfc_id' ℝ d₁]
      rw [← cfc_sub uFun (fun t : ℝ ↦ t) d₁ hu_cont.continuousOn continuous_id.continuousOn]
    rw [hsub]
    refine norm_cfc_le hδ0.le fun t ht ↦ ?_
    obtain ⟨ht0, ht1⟩ := hspec_Icc t ht
    dsimp only [uFun]
    rw [max_eq_left ht0, Real.norm_eq_abs]
    by_cases hcase : t ≤ 1 - δ
    · have hle1 : t / (1 - δ) ≤ 1 := (div_le_one h1mδ).mpr hcase
      rw [min_eq_left hle1]
      have hge : t ≤ t / (1 - δ) := by
        rw [le_div_iff₀ h1mδ]
        nlinarith
      rw [abs_of_nonneg (sub_nonneg.mpr hge), div_sub' h1mδ.ne', div_le_iff₀ h1mδ]
      nlinarith
    · push Not at hcase
      have hge1 : 1 ≤ t / (1 - δ) := (one_le_div h1mδ).mpr hcase.le
      rw [min_eq_right hge1, abs_of_nonneg (sub_nonneg.mpr ht1)]
      linarith
  have hc_ne_zero : c ≠ 0 := by
    intro hc0
    have h1 : ‖cFun 1‖ ≤ ‖c‖ :=
      norm_apply_le_norm_cfc cFun d₁ h1_mem_spec hc_cont.continuousOn hd₁_sa
    have hc1 : cFun 1 = 1 := by
      dsimp only [cFun]
      rw [sub_sub_cancel, div_self hδ0.ne', max_eq_right zero_le_one]
    rw [hc0, norm_zero, hc1, norm_one] at h1
    linarith
  have huc : u * c = c := by
    dsimp only [u, c]
    rw [← cfc_mul uFun cFun d₁ hu_cont.continuousOn hc_cont.continuousOn]
    refine cfc_congr fun t _ ↦ ?_
    dsimp only [uFun, cFun]
    by_cases ht : t ≤ 1 - δ
    · have hle : (t - (1 - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      rw [max_eq_left hle, mul_zero]
    · push Not at ht
      have ht0 : 0 ≤ t := by linarith
      have hge1 : 1 ≤ max t 0 / (1 - δ) := by
        rw [max_eq_left ht0, one_le_div h1mδ]
        exact ht.le
      rw [min_eq_right hge1, one_mul]
  have hcu : c * u = c := by
    dsimp only [u, c]
    rw [← cfc_mul cFun uFun d₁ hc_cont.continuousOn hu_cont.continuousOn,
      show (fun t : ℝ ↦ cFun t * uFun t) = (fun t : ℝ ↦ uFun t * cFun t) by funext t; ring,
      cfc_mul uFun cFun d₁ hu_cont.continuousOn hc_cont.continuousOn]
    exact huc
  let D' : NonUnitalStarSubalgebra ℂ A := CStarAlgebra.hereditaryGen hc_nonneg
  have hD'_le : D' ≤ D := (CStarAlgebra.hereditaryGen_le_iff hc_nonneg hD.isHereditary).mpr hcD
  have hD'_ne_bot : D' ≠ ⊥ := by
    intro hbot
    have hc_mem : c ∈ D' := CStarAlgebra.self_mem_hereditaryGen hc_nonneg
    rw [hbot] at hc_mem
    exact hc_ne_zero (eq_zero_of_mem_bot_nonUnitalStarSubalgebra hc_mem)
  have hD'_nz : IsNonzeroHereditary D' :=
    IsNonzeroHereditary.of_isHereditary (CStarAlgebra.isHereditary_hereditaryGen hc_nonneg)
      hD'_ne_bot
  refine ⟨u, D', huD, hu_norm, hu_diff, hD'_nz, hD'_le, ?_⟩
  intro x hx
  rw [CStarAlgebra.mem_hereditaryGen_iff] at hx
  have hclosed : IsClosed {z : A | u * z = z ∧ z * u = z} :=
    (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id)
  refine closure_minimal ?_ hclosed hx
  rintro _ ⟨y, rfl⟩
  exact ⟨by rw [← mul_assoc, ← mul_assoc, huc], by rw [mul_assoc, hcu]⟩

private theorem isAperiodicBimodule_of_sub_approx {A Y X : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] [Module A Y] [Module Aᵐᵒᵖ Y]
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] [Module A X] [Module Aᵐᵒᵖ X]
    [SMulCommClass A Aᵐᵒᵖ X] [IsBoundedSMul A X] [IsBoundedSMul Aᵐᵒᵖ X]
    (i : Y →ₗ[ℂ] X) (hi_norm : ∀ y : Y, ‖i y‖ ≤ ‖y‖)
    (hi_eqv : ∀ (a : A) (y : Y),
      i (MulOpposite.op a • (a • y)) = MulOpposite.op a • (a • i y))
    (happrox : ∀ (x : X) (η : ℝ), 0 < η → ∀ D : NonUnitalStarSubalgebra ℂ A,
      IsNonzeroHereditary D →
        ∃ d₁ ∈ D, d₁ ∈ posNormOneSet A ∧ ∃ y : Y, ‖MulOpposite.op d₁ • (d₁ • x) - i y‖ < η)
    (hY : IsAperiodicBimodule A Y) : IsAperiodicBimodule A X := by
  rw [isAperiodicBimodule_iff] at hY ⊢
  intro x ε hε D hD
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨d₁, hd₁D, hd₁_pos, y, hy_lt⟩ := happrox x (ε / 3) hε3 D hD
  have hdenom : 0 < 6 * (‖x‖ + 1) := by positivity
  let δ : ℝ := min (1 / 4) (ε / (6 * (‖x‖ + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε hdenom)
  have hδ_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨u, D', _, hu_norm, hu_diff, hD'_nz, hD'_le, hu_unit⟩ :=
    exists_local_unit_hereditary hD hd₁D hd₁_pos hδ0 hδ_half
  obtain ⟨d₂, hd₂D', hd₂_pos, hy_d₂_lt⟩ := hY y (ε / 3) hε3 D' hD'_nz
  obtain ⟨hud₂, hd₂u⟩ := hu_unit d₂ hd₂D'
  have hd₁_norm : ‖d₁‖ = 1 := norm_eq_one_of_mem_posNormOneSet hd₁_pos
  have hd₂_norm : ‖d₂‖ = 1 := norm_eq_one_of_mem_posNormOneSet hd₂_pos
  refine ⟨d₂, hD'_le hd₂D', hd₂_pos, ?_⟩
  have habsorb :
      MulOpposite.op d₂ • (d₂ • x) =
        MulOpposite.op d₂ • (d₂ • (MulOpposite.op u • (u • x))) := by
    have hleft : d₂ • x = d₂ • (u • x) := by rw [← mul_smul, hd₂u]
    calc MulOpposite.op d₂ • (d₂ • x)
        = MulOpposite.op (u * d₂) • (d₂ • (u • x)) := by rw [hud₂, hleft]
      _ = MulOpposite.op d₂ • (MulOpposite.op u • (d₂ • (u • x))) := mul_smul _ _ _
      _ = MulOpposite.op d₂ • (d₂ • (MulOpposite.op u • (u • x))) := by
          rw [← smul_comm d₂ (MulOpposite.op u) (u • x)]
  let x_u : X := MulOpposite.op u • (u • x)
  let x₁ : X := MulOpposite.op d₁ • (d₁ • x)
  have hdiff_ux : ‖x_u - x₁‖ ≤ 2 * δ * ‖x‖ := by
    have hsplit :
        x_u - x₁ =
          MulOpposite.op u • ((u - d₁) • x) + MulOpposite.op (u - d₁) • (d₁ • x) := by
      dsimp only [x_u, x₁]
      rw [MulOpposite.op_sub, sub_smul, sub_smul, smul_sub, sub_add_sub_cancel]
    rw [hsplit]
    have h1 : ‖MulOpposite.op u • ((u - d₁) • x)‖ ≤ δ * ‖x‖ := by
      calc ‖MulOpposite.op u • ((u - d₁) • x)‖
          ≤ ‖MulOpposite.op u‖ * ‖(u - d₁) • x‖ := norm_smul_le _ _
        _ ≤ 1 * (δ * ‖x‖) := by
            rw [MulOpposite.norm_op]
            exact mul_le_mul hu_norm
              ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hu_diff (norm_nonneg x)))
              (norm_nonneg _) zero_le_one
        _ = δ * ‖x‖ := one_mul _
    have h2 : ‖MulOpposite.op (u - d₁) • (d₁ • x)‖ ≤ δ * ‖x‖ := by
      calc ‖MulOpposite.op (u - d₁) • (d₁ • x)‖
          ≤ ‖MulOpposite.op (u - d₁)‖ * ‖d₁ • x‖ := norm_smul_le _ _
        _ ≤ δ * (‖d₁‖ * ‖x‖) := by
            rw [MulOpposite.norm_op]
            exact mul_le_mul hu_diff (norm_smul_le _ _) (norm_nonneg _) hδ0.le
        _ = δ * ‖x‖ := by rw [hd₁_norm, one_mul]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hcomp_le : ∀ z : X, ‖MulOpposite.op d₂ • (d₂ • z)‖ ≤ ‖z‖ := fun z ↦ by
    calc ‖MulOpposite.op d₂ • (d₂ • z)‖
        ≤ ‖MulOpposite.op d₂‖ * ‖d₂ • z‖ := norm_smul_le _ _
      _ ≤ ‖d₂‖ * (‖d₂‖ * ‖z‖) := by
          rw [MulOpposite.norm_op]
          exact mul_le_mul_of_nonneg_left (norm_smul_le _ _) (norm_nonneg d₂)
      _ = ‖z‖ := by rw [hd₂_norm, one_mul, one_mul]
  have hterm1 : ‖MulOpposite.op d₂ • (d₂ • (x_u - x₁))‖ < ε / 3 := by
    have hδ_le : δ ≤ ε / (6 * (‖x‖ + 1)) := min_le_right _ _
    have hbound : 2 * δ * ‖x‖ < ε / 3 := by
      calc 2 * δ * ‖x‖
          ≤ 2 * (ε / (6 * (‖x‖ + 1))) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le zero_le_two)
              (norm_nonneg x)
        _ < 2 * (ε / (6 * (‖x‖ + 1))) * (‖x‖ + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one ‖x‖) (mul_pos zero_lt_two (div_pos hε hdenom))
        _ = ε / 3 := by field_simp; ring
    exact ((hcomp_le (x_u - x₁)).trans hdiff_ux).trans_lt hbound
  have hterm2 : ‖MulOpposite.op d₂ • (d₂ • (x₁ - i y))‖ < ε / 3 :=
    (hcomp_le (x₁ - i y)).trans_lt hy_lt
  have hterm3 : ‖MulOpposite.op d₂ • (d₂ • i y)‖ < ε / 3 := by
    rw [← hi_eqv d₂ y]
    exact (hi_norm _).trans_lt hy_d₂_lt
  rw [habsorb]
  have hdecomp :
      MulOpposite.op d₂ • (d₂ • x_u) =
        MulOpposite.op d₂ • (d₂ • (x_u - x₁)) +
          MulOpposite.op d₂ • (d₂ • (x₁ - i y)) +
          MulOpposite.op d₂ • (d₂ • i y) := by
    simp only [smul_sub]
    abel
  rw [hdecomp]
  calc ‖MulOpposite.op d₂ • (d₂ • (x_u - x₁)) +
          MulOpposite.op d₂ • (d₂ • (x₁ - i y)) +
          MulOpposite.op d₂ • (d₂ • i y)‖
      ≤ ‖MulOpposite.op d₂ • (d₂ • (x_u - x₁))‖ +
          ‖MulOpposite.op d₂ • (d₂ • (x₁ - i y))‖ +
          ‖MulOpposite.op d₂ • (d₂ • i y)‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hterm1 hterm2) hterm3
    _ = ε := by ring

/-- **Exact-sequence permanence of bimodule aperiodicity** (Kwaśniewski–Meyer): if
$Y \xrightarrow{i} X \xrightarrow{p} Z$ are maps of seminormed $\mathcal{A}$-bimodules over a
$*$-ordered unital $C^*$-algebra $\mathcal{A}$ such that $i$ is contractive and intertwines
symmetric compressions, $p$ intertwines symmetric compressions, $\|p(x)\| < \eta \implies
\exists y \in Y, \|x - i(y)\| < \eta$, and both $Y$ and $Z$ are aperiodic, then $X$ is
aperiodic. -/
theorem isAperiodicBimodule_of_exact {A Y X Z : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] [Module A Y] [Module Aᵐᵒᵖ Y]
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] [Module A X] [Module Aᵐᵒᵖ X]
    [SMulCommClass A Aᵐᵒᵖ X] [IsBoundedSMul A X] [IsBoundedSMul Aᵐᵒᵖ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℂ Z] [Module A Z] [Module Aᵐᵒᵖ Z]
    (i : Y →ₗ[ℂ] X) (p : X →ₗ[ℂ] Z)
    (hi_norm : ∀ y : Y, ‖i y‖ ≤ ‖y‖)
    (hi_eqv : ∀ (a : A) (y : Y),
      i (MulOpposite.op a • (a • y)) = MulOpposite.op a • (a • i y))
    (hp_eqv : ∀ (a : A) (x : X),
      p (MulOpposite.op a • (a • x)) = MulOpposite.op a • (a • p x))
    (hexact : ∀ (x : X) (η : ℝ), 0 < η → ‖p x‖ < η → ∃ y : Y, ‖x - i y‖ < η)
    (hY : IsAperiodicBimodule A Y) (hZ : IsAperiodicBimodule A Z) :
    IsAperiodicBimodule A X :=
  isAperiodicBimodule_of_sub_approx i hi_norm hi_eqv (fun x η hη D hD ↦ by
    obtain ⟨d₁, hd₁D, hd₁_pos, hp_lt⟩ := isAperiodicBimodule_iff.mp hZ (p x) η hη D hD
    rw [← hp_eqv d₁ x] at hp_lt
    exact ⟨d₁, hd₁D, hd₁_pos, hexact _ η hη hp_lt⟩) hY

/-- **Ideal-and-quotient criterion for aperiodic $C^*$-inclusions**: given a unital
$C^*$-inclusion $\iota : \mathcal{A} \to \mathcal{B}$ and a closed two-sided ideal
$\mathcal{J} \subseteq \mathcal{B}$, if $\mathcal{J}$ is aperiodic as a normed
$\mathcal{A}$-bimodule and the quotient $C^*$-inclusion
$\mathcal{A} \to \mathcal{B} / \mathcal{J}$ is aperiodic, then $\iota$ is aperiodic. -/
theorem isAperiodicInclusion_of_ideal_and_quotient {A B : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B}
    (J : TwoSidedIdeal B) [IsClosed (J : Set B)]
    (hJ : IsAperiodicBimodule A (IdealBimodule ι J))
    (hquot : IsAperiodicInclusion ((TwoSidedIdeal.Quotient.mkUnitalStarAlgHom J).comp ι)) :
    IsAperiodicInclusion ι := by
  have hquot' := isAperiodicInclusion_iff.mp hquot
  let iMap : IdealBimodule ι J →ₗ[ℂ] InclusionQuotient ι :=
    (InclusionQuotient.mk ι).comp J.toSubmodule.subtype
  refine isAperiodicBimodule_of_sub_approx iMap
    (fun y ↦ InclusionQuotient.norm_mk_le ι y.val)
    (fun a y ↦ by
      change InclusionQuotient.mk ι ((ι a * y.val) * ι a) =
        MulOpposite.op a • (a • InclusionQuotient.mk ι y.val)
      rw [InclusionQuotient.smul_mk, InclusionQuotient.op_smul_mk])
    (fun x η hη D hD ↦ ?_) hJ
  obtain ⟨b, rfl⟩ := InclusionQuotient.mk_surjective ι x
  obtain ⟨d₁, hd₁D, hd₁_pos, a₁, ha₁_lt⟩ :=
    hquot' (TwoSidedIdeal.Quotient.mk J b) η hη D hD
  have ha₁_lt' : ‖TwoSidedIdeal.Quotient.mk J (ι d₁ * b * ι d₁ - ι a₁)‖ < η := by
    have hcomp (a : A) : ((TwoSidedIdeal.Quotient.mkUnitalStarAlgHom J).comp ι) a =
        TwoSidedIdeal.Quotient.mk J (ι a) :=
      TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply J (ι a)
    rw [map_sub, map_mul, map_mul]
    convert ha₁_lt using 2
    exact congrArg₂ (· - ·)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hcomp d₁).symm rfl) (hcomp d₁).symm)
      (hcomp a₁).symm
  rw [TwoSidedIdeal.Quotient.norm_mk_eq] at ha₁_lt'
  have hne : ((‖(ι d₁ * b * ι d₁ - ι a₁) + ·‖) '' (J : Set B)).Nonempty :=
    ⟨‖(ι d₁ * b * ι d₁ - ι a₁) + 0‖, 0, J.zero_mem, rfl⟩
  obtain ⟨_, ⟨j₀, hj₀, rfl⟩, hj₀_lt⟩ :=
    (csInf_lt_iff ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ hne).mp ha₁_lt'
  refine ⟨d₁, hd₁D, hd₁_pos, IdealBimodule.mk ι J (-j₀) (J.neg_mem hj₀), ?_⟩
  have hmk :
      MulOpposite.op d₁ • (d₁ • InclusionQuotient.mk ι b) -
          iMap (IdealBimodule.mk ι J (-j₀) (J.neg_mem hj₀)) =
        InclusionQuotient.mk ι ((ι d₁ * b * ι d₁ - ι a₁) + j₀) := by
    rw [InclusionQuotient.smul_mk, InclusionQuotient.op_smul_mk]
    change InclusionQuotient.mk ι (ι d₁ * b * ι d₁) - InclusionQuotient.mk ι (-j₀) =
      InclusionQuotient.mk ι ((ι d₁ * b * ι d₁ - ι a₁) + j₀)
    rw [map_neg, sub_neg_eq_add, map_add, map_sub, InclusionQuotient.mk_iota, sub_zero]
  rw [hmk]
  exact (InclusionQuotient.norm_mk_le ι _).trans_lt hj₀_lt

/-- **Sub-inclusion permanence under $*$-monomorphisms**: if $\iota : \mathcal{A} \to \mathcal{C}$
is an aperiodic unital $C^*$-inclusion factoring as $\iota = \mathrm{mono} \circ \iota_0$ for an
injective unital $*$-homomorphism $\mathrm{mono} : \mathcal{B} \to \mathcal{C}$, then
$\iota_0 : \mathcal{A} \to \mathcal{B}$ is an aperiodic $C^*$-inclusion. -/
theorem isAperiodicInclusion_of_comp_injective {A B C : Type*} [CStarAlgebra A]
    [PartialOrder A] [CStarAlgebra B] [CStarAlgebra C] {ι₀ : A →⋆ₐ[ℂ] B}
    {mono : B →⋆ₐ[ℂ] C} {ι : A →⋆ₐ[ℂ] C} (hmono : Function.Injective mono)
    (hcomp : mono.comp ι₀ = ι) (hι : IsAperiodicInclusion ι) :
    IsAperiodicInclusion ι₀ := by
  rw [isAperiodicInclusion_iff] at hι ⊢
  have hiso : Isometry mono := NonUnitalStarAlgHom.isometry mono hmono
  intro b ε hε D hD
  obtain ⟨d, hdD, hd1, a, hlt⟩ := hι (mono b) ε hε D hD
  refine ⟨d, hdD, hd1, a, ?_⟩
  have hmap : mono (ι₀ d * b * ι₀ d - ι₀ a) = ι d * mono b * ι d - ι a := by
    subst hcomp
    simp [map_sub, map_mul]
  rwa [← hiso.norm_map_of_map_zero (map_zero mono), hmap]

/-! ### Aperiodicity of the Gleason-cover $C^*$-inclusion -/

/-- For every compact Hausdorff space $X$, the canonical Gleason-cover embedding
`ContinuousMap.gleasonCoverStarAlgHom X` is an aperiodic $C^*$-inclusion. -/
theorem isAperiodicInclusion_gleasonCoverStarAlgHom (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    IsAperiodicInclusion (ContinuousMap.gleasonCoverStarAlgHom X) := by
  rw [isAperiodicInclusion_iff]
  intro b ε hε D hD
  obtain ⟨h₀, hh₀D, hh₀_pos⟩ := hD.exists_mem_posNormOneSet
  have hh₀_nonneg : 0 ≤ h₀ := nonneg_of_mem_posNormOneSet hh₀_pos
  have hh₀_norm : ‖h₀‖ = 1 := norm_eq_one_of_mem_posNormOneSet hh₀_pos
  have hh₀_pt : ∀ x : X, 0 ≤ (h₀ x).re ∧ (h₀ x).im = 0 := fun x ↦ by
    have hx : 0 ≤ h₀ x := ContinuousMap.le_def.mp hh₀_nonneg x
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hx
    exact ⟨hre, him.symm⟩
  have hex_gt : ∃ x₁ : X, 1 / 2 < (h₀ x₁).re := by
    by_contra! hle
    have hnorm_le : ‖h₀‖ ≤ 1 / 2 :=
      (ContinuousMap.norm_le h₀ (by positivity)).mpr fun x ↦ by
        obtain ⟨hre, him⟩ := hh₀_pt x
        have heq : h₀ x = ((h₀ x).re : ℂ) := Complex.ext rfl him
        rw [heq, Complex.norm_real, Real.norm_of_nonneg hre]
        exact hle x
    linarith
  obtain ⟨x₁, hx₁⟩ := hex_gt
  let V : Set X := {x : X | 1 / 2 < (h₀ x).re}
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (Complex.continuous_re.comp h₀.continuous)
  obtain ⟨p₀, hp₀⟩ := TopologicalSpace.surjective_gleasonCoverMap (X := X) x₁
  let z₀ : ℂ := b p₀
  let π : TopologicalSpace.GleasonCover X → X := TopologicalSpace.gleasonCoverMap X
  let O : Set (TopologicalSpace.GleasonCover X) :=
    {p | ‖b p - z₀‖ < ε / 2} ∩ π ⁻¹' V
  have hO_open : IsOpen O :=
    (isOpen_lt (b.continuous.sub continuous_const).norm continuous_const).inter
      (hV_open.preimage TopologicalSpace.continuous_gleasonCoverMap)
  have hp₀O : p₀ ∈ O := ⟨by simp [z₀, half_pos hε], by simpa [π, V, hp₀] using hx₁⟩
  have hπ_irr : TopologicalSpace.IsIrreducibleMap π :=
    TopologicalSpace.isIrreducibleMap_gleasonCoverMap (X := X)
  let W : Set X := TopologicalSpace.smallImage π O
  have hW_open : IsOpen W := hπ_irr.isOpen_smallImage hO_open
  obtain ⟨x₀, hx₀W⟩ := hπ_irr.nonempty_smallImage hO_open ⟨p₀, hp₀O⟩
  have hW_sub : W ⊆ V := by
    intro x hxW
    obtain ⟨p, hp⟩ := TopologicalSpace.surjective_gleasonCoverMap (X := X) x
    have hpO : p ∈ O := (TopologicalSpace.mem_smallImage_iff.mp hxW) p hp
    simpa [π, hp] using hpO.2
  obtain ⟨f, hf_zero, hf_one, hf_Icc⟩ :=
    exists_continuous_zero_one_of_isClosed hW_open.isClosed_compl isClosed_singleton
      (Set.disjoint_singleton_right.mpr fun hx₀c ↦ hx₀c hx₀W)
  let d : C(X, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hd_nonneg : 0 ≤ d :=
    ContinuousMap.le_def.mpr fun x ↦ Complex.nonneg_iff.mpr ⟨(hf_Icc x).1, rfl⟩
  have hd_le : d ≤ (2 : ℝ) • h₀ := by
    refine ContinuousMap.le_def.mpr fun x ↦ ?_
    obtain ⟨hre, him⟩ := hh₀_pt x
    have h2 : ((2 : ℝ) • h₀) x = ((2 * (h₀ x).re : ℝ) : ℂ) := by
      change (2 : ℝ) • h₀ x = ((2 * (h₀ x).re : ℝ) : ℂ)
      exact Complex.ext (by simp) (by simp [him])
    rw [h2, ← sub_nonneg]
    change 0 ≤ ((2 * (h₀ x).re : ℝ) : ℂ) - (f x : ℂ)
    rw [← Complex.ofReal_sub]
    refine Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ?_, rfl⟩
    by_cases hxW : x ∈ W
    · have hxV : 1 / 2 < (h₀ x).re := hW_sub hxW
      linarith [(hf_Icc x).2]
    · have hfx0 : f x = 0 := hf_zero hxW
      rw [hfx0]
      linarith
  have h2h₀_mem : (2 : ℝ) • h₀ ∈ D := by
    rw [show (2 : ℝ) • h₀ = ((2 : ℝ) : ℂ) • h₀ from (Complex.coe_smul 2 h₀).symm]
    exact SMulMemClass.smul_mem ((2 : ℝ) : ℂ) hh₀D
  have hdD : d ∈ D := hD.isHereditary.mem_of_nonneg_of_le h2h₀_mem hd_nonneg hd_le
  have hd_norm : ‖d‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le d zero_le_one).mpr fun x ↦ ?_
      change ‖(f x : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (hf_Icc x).1]
      exact (hf_Icc x).2
    · have hx₀1 : d x₀ = 1 := by
        change (f x₀ : ℂ) = 1
        have hf1 : f x₀ = 1 := hf_one rfl
        rw [hf1, Complex.ofReal_one]
      have hle := ContinuousMap.norm_coe_le_norm d x₀
      rwa [hx₀1, norm_one] at hle
  let a : C(X, ℂ) := z₀ • (d * d)
  refine ⟨d, hdD, mem_posNormOneSet_iff.mpr ⟨hd_nonneg, hd_norm⟩, a, ?_⟩
  let ι := ContinuousMap.gleasonCoverStarAlgHom X
  have hle_half : ‖ι d * b * ι d - ι a‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun p ↦ ?_
    have heval :
        (ι d * b * ι d - ι a) p = (f (π p) : ℂ) * (b p - z₀) * (f (π p) : ℂ) := by
      dsimp only [ι, a]
      rw [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
        ContinuousMap.gleasonCoverStarAlgHom_apply, ContinuousMap.gleasonCoverStarAlgHom_apply]
      change (f (π p) : ℂ) * b p * (f (π p) : ℂ) - z₀ * ((f (π p) : ℂ) * (f (π p) : ℂ)) =
        (f (π p) : ℂ) * (b p - z₀) * (f (π p) : ℂ)
      ring
    rw [heval]
    by_cases hpO : p ∈ O
    · have hfp_le : ‖(f (π p) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hf_Icc (π p)).1]
        exact (hf_Icc (π p)).2
      calc ‖(f (π p) : ℂ) * (b p - z₀) * (f (π p) : ℂ)‖
          ≤ ‖(f (π p) : ℂ)‖ * ‖b p - z₀‖ * ‖(f (π p) : ℂ)‖ :=
            le_trans (norm_mul_le _ _)
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * (ε / 2) * 1 :=
            mul_le_mul (mul_le_mul hfp_le hpO.1.le (norm_nonneg _) zero_le_one)
              hfp_le (norm_nonneg _) (by positivity)
        _ = ε / 2 := by ring
    · have hnotW : π p ∉ W := fun hW ↦ hpO ((TopologicalSpace.mem_smallImage_iff.mp hW) p rfl)
      have hfp0 : f (π p) = 0 := hf_zero hnotW
      rw [hfp0, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
      exact (half_pos hε).le
  exact hle_half.trans_lt (half_lt_self hε)

/-! ### Non-vacuity and separating witnesses -/

/-- Non-degenerate positive witness: the Gleason-cover embedding over the unit interval
$[0, 1]$ is a non-surjective aperiodic $C^*$-inclusion. -/
theorem isAperiodicInclusion_gleasonCover_unitInterval :
    IsAperiodicInclusion (ContinuousMap.gleasonCoverStarAlgHom (Set.Icc (0 : ℝ) 1)) ∧
      ¬ Function.Surjective (ContinuousMap.gleasonCoverStarAlgHom (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨isAperiodicInclusion_gleasonCoverStarAlgHom (Set.Icc (0 : ℝ) 1), fun hsurj ↦ ?_⟩
  let I := Set.Icc (0 : ℝ) 1
  have hinj_π : Function.Injective (TopologicalSpace.gleasonCoverMap I) := by
    intro p₁ p₂ hp
    by_contra hne
    obtain ⟨g, hg0, hg1, _⟩ :=
      exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := p₁)) (isClosed_singleton (x := p₂))
        (Set.disjoint_singleton.mpr hne)
    let gC : C(TopologicalSpace.GleasonCover I, ℂ) :=
      ⟨fun p ↦ (g p : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    obtain ⟨f, hf⟩ := hsurj gC
    have hp₁ : f (TopologicalSpace.gleasonCoverMap I p₁) = 0 := by
      have h := congrArg (fun h : C(TopologicalSpace.GleasonCover I, ℂ) ↦ h p₁) hf
      have hg0' : g p₁ = 0 := hg0 rfl
      simpa [gC, hg0'] using h
    have hp₂ : f (TopologicalSpace.gleasonCoverMap I p₂) = 1 := by
      have h := congrArg (fun h : C(TopologicalSpace.GleasonCover I, ℂ) ↦ h p₂) hf
      have hg1' : g p₂ = 1 := hg1 rfl
      simpa [gC, hg1'] using h
    rw [hp] at hp₁
    exact zero_ne_one (hp₁.symm.trans hp₂)
  have hbij_π : Function.Bijective (TopologicalSpace.gleasonCoverMap I) :=
    ⟨hinj_π, TopologicalSpace.surjective_gleasonCoverMap (X := I)⟩
  let eqv : TopologicalSpace.GleasonCover I ≃ I := Equiv.ofBijective _ hbij_π
  have heqv_cont : Continuous eqv := TopologicalSpace.continuous_gleasonCoverMap (X := I)
  let e : TopologicalSpace.GleasonCover I ≃ₜ I := heqv_cont.homeoOfEquivCompactToT2
  have hext : ExtremallyDisconnected I := by
    refine ⟨fun U hU ↦ ?_⟩
    have hpre : IsOpen (closure (e ⁻¹' U)) :=
      ExtremallyDisconnected.open_closure (e ⁻¹' U) (hU.preimage e.continuous)
    have himg : e.symm ⁻¹' closure (e ⁻¹' U) = closure U := by
      rw [← e.image_eq_preimage_symm, e.image_closure, e.image_preimage]
    rw [← himg]
    exact hpre.preimage e.symm.continuous
  exact ContinuousMap.not_extremallyDisconnected_unitInterval hext

/-- Diagonal unital $*$-inclusion $\mathbb{C} \hookrightarrow \mathbb{C} \times \mathbb{C}$. -/
def diagComplexStarAlgHom : ℂ →⋆ₐ[ℂ] ℂ × ℂ where
  toFun z := (z, z)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Separating negative witness: the diagonal inclusion
$\mathbb{C} \hookrightarrow \mathbb{C} \times \mathbb{C}$ is not aperiodic. -/
theorem not_isAperiodicInclusion_diagComplex :
    ¬ IsAperiodicInclusion diagComplexStarAlgHom := by
  rw [isAperiodicInclusion_iff]
  push Not
  have htop : IsNonzeroHereditary (⊤ : NonUnitalStarSubalgebra ℂ ℂ) := by
    refine IsNonzeroHereditary.of_isHereditary NonUnitalStarSubalgebra.isHereditary_top ?_
    intro hbot
    have hmem : (1 : ℂ) ∈ (⊤ : NonUnitalStarSubalgebra ℂ ℂ) := trivial
    rw [hbot] at hmem
    exact one_ne_zero (eq_zero_of_mem_bot_nonUnitalStarSubalgebra hmem)
  refine ⟨((1 : ℂ), (0 : ℂ)), 1 / 2, by norm_num, ⊤, htop, ?_⟩
  intro d _ hd_pos a
  have hd_nonneg : 0 ≤ d := nonneg_of_mem_posNormOneSet hd_pos
  have hd_norm : ‖d‖ = 1 := norm_eq_one_of_mem_posNormOneSet hd_pos
  obtain ⟨hd_re, hd_im⟩ := Complex.nonneg_iff.mp hd_nonneg
  have hd1 : d = 1 := by
    have heq : d = (d.re : ℂ) := Complex.ext rfl hd_im.symm
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hd_re] at hd_norm
    rw [heq, hd_norm, Complex.ofReal_one]
  rw [hd1, Prod.norm_def]
  have hfst : (diagComplexStarAlgHom 1 * ((1 : ℂ), (0 : ℂ)) * diagComplexStarAlgHom 1 -
      diagComplexStarAlgHom a).1 = 1 - a := by
    change (1 : ℂ) * 1 * 1 - a = 1 - a
    ring
  have hsnd : (diagComplexStarAlgHom 1 * ((1 : ℂ), (0 : ℂ)) * diagComplexStarAlgHom 1 -
      diagComplexStarAlgHom a).2 = -a := by
    change (1 : ℂ) * 0 * 1 - a = -a
    ring
  rw [hfst, hsnd]
  have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - a‖ + ‖-a‖ := by
    calc (1 : ℝ) = ‖((1 : ℂ) - a) + a‖ := by simp
      _ ≤ ‖(1 : ℂ) - a‖ + ‖a‖ := norm_add_le _ _
      _ = ‖(1 : ℂ) - a‖ + ‖-a‖ := by rw [norm_neg]
  linarith [le_max_left ‖(1 : ℂ) - a‖ ‖-a‖, le_max_right ‖(1 : ℂ) - a‖ ‖-a‖]

end Papers.arxiv_2011_13460
