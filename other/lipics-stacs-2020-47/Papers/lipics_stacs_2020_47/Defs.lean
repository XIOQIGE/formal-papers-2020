module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, "On Computing
   Multilinear Polynomials Using Multi-r-ic Depth Four Circuits", lipics-stacs-2020-47, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multi-r-ic Depth Four Circuit Lower Bounds

This module defines the algebraic objects, circuit model, complexity measure, and explicit
polynomial families used in the formalization of Suryajith Chillara, *On Computing Multilinear
Polynomials Using Multi-r-ic Depth Four Circuits* (LIPIcs STACS 2020,
`doi:10.4230/LIPIcs.STACS.2020.47`).

## Main definitions

* `monomialSupportCard`, `polyMonomialSupport`: support cardinality of monomials and polynomials
  (`|MonSupp(m)|` and `|MonSupp(f)|`, Section 2).
* `DepthFourCircuit`, `DepthFourCircuit.HasBottomSupport`, `DepthFourCircuit.IsMultiRicVec`,
  `DepthFourCircuit.IsMultiRic`: syntactic `ΣΠΣΠ` depth-four arithmetic circuits, bottom support
  bounds (`ΣΠΣΠ^{t}`), and syntactically multi-`r`-ic circuits (Definition 2).
* `evalYZero`, `multProj`, `pderivY`, `projShiftedSkewSpace`, `gammaMeasure`: the evaluation map
  `σ_Y`, multilinear projection `mult`, `Y`-partial derivatives, and the Dimension of Projected
  Shifted Skew Partial Derivatives `Γ_{k, ℓ}(f)` (Section 2).
* `monomialDist`: distance between two monomials viewed as variable multisets (Definition 4).

## Main results

* `gammaMeasure_add_le`: sub-additivity of `Γ_{k, ℓ}` (Proposition 3).
* `monomialDist_worked_example`: verification of the worked example following Definition 4.
* `DepthFourCircuit.restrict`, `DepthFourCircuit.project`: restriction and injective-variable
  projection on depth-four circuits preserving size, bottom support, and multi-`r`-icness.
-/

public section

namespace Papers.lipics_stacs_2020_47

open MvPolynomial

/-! ### Monomial Support, Multilinearity, and Multilinear Projection -/

section MonomialSupport

variable {F σ : Type*} [CommSemiring F]

/-- The number of distinct variables appearing in a monomial `m`, denoted `|MonSupp(m)|`. -/
@[expose] def monomialSupportCard (m : σ →₀ ℕ) : ℕ :=
  m.support.card

/-- The maximum monomial support size over all monomials appearing in `f`, denoted
`|MonSupp(f)|`. -/
@[expose] noncomputable def polyMonomialSupport (f : MvPolynomial σ F) : ℕ :=
  f.support.sup monomialSupportCard

/-- A monomial `m` is multilinear if every variable has exponent at most `1`. -/
@[expose] def isMultilinearMonom (m : σ →₀ ℕ) : Prop :=
  ∀ v, m v ≤ 1

/-- A polynomial `f` is multilinear if every monomial in its support is multilinear. -/
@[expose] def isMultilinearPoly (f : MvPolynomial σ F) : Prop :=
  ∀ m ∈ f.support, isMultilinearMonom m

/-- Total degree of a monomial `m : σ →₀ ℕ`. -/
@[expose] def monomialDegree (m : σ →₀ ℕ) : ℕ :=
  m.sum fun _ e ↦ e

@[simp] theorem monomialSupportCard_zero : monomialSupportCard (0 : σ →₀ ℕ) = 0 := by
  simp [monomialSupportCard]

theorem monomialSupportCard_eq_card_support (m : σ →₀ ℕ) :
    monomialSupportCard m = m.support.card := rfl

theorem monomialSupportCard_single_le_one (v : σ) (e : ℕ) :
    monomialSupportCard (Finsupp.single v e) ≤ 1 := by
  simp only [monomialSupportCard]
  exact le_trans (Finset.card_le_card Finsupp.support_single_subset) (by simp)

theorem monomialSupportCard_add_le (m₁ m₂ : σ →₀ ℕ) :
    monomialSupportCard (m₁ + m₂) ≤ monomialSupportCard m₁ + monomialSupportCard m₂ := by
  classical
  calc
    (m₁ + m₂).support.card ≤ (m₁.support ∪ m₂.support).card :=
      Finset.card_le_card Finsupp.support_add
    _ ≤ m₁.support.card + m₂.support.card := Finset.card_union_le _ _

@[simp] theorem monomialDegree_zero : monomialDegree (0 : σ →₀ ℕ) = 0 := by
  simp [monomialDegree]

theorem monomialDegree_add (m₁ m₂ : σ →₀ ℕ) :
    monomialDegree (m₁ + m₂) = monomialDegree m₁ + monomialDegree m₂ := by
  classical
  simp only [monomialDegree]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp] theorem monomialDegree_single (v : σ) (e : ℕ) :
    monomialDegree (Finsupp.single v e) = e := by
  simp [monomialDegree]

theorem monomialDegree_mapDomain {τ : Type*} (f : σ → τ) (m : σ →₀ ℕ) :
    monomialDegree (m.mapDomain f) = monomialDegree m := by
  classical
  simp only [monomialDegree]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

theorem le_totalDegree_of_mem_support {f : MvPolynomial σ F} {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    monomialDegree m ≤ f.totalDegree := by
  exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm

/-- For a multilinear monomial, its total degree equals the cardinality of its variable support. -/
theorem monomialDegree_eq_supportCard_of_isMultilinear {m : σ →₀ ℕ} (hm : isMultilinearMonom m) :
    monomialDegree m = monomialSupportCard m := by
  classical
  simp only [monomialDegree, monomialSupportCard, Finsupp.sum]
  calc
    ∑ v ∈ m.support, m v = ∑ _v ∈ m.support, 1 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hpos : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      exact le_antisymm (hm v) hpos
    _ = m.support.card := by simp

theorem isMultilinearMonom_zero : isMultilinearMonom (0 : σ →₀ ℕ) := by
  intro v
  simp

theorem isMultilinearMonom_add_left {m₁ m₂ : σ →₀ ℕ} (h : isMultilinearMonom (m₁ + m₂)) :
    isMultilinearMonom m₁ := fun v ↦ le_trans (Nat.le_add_right _ _) (h v)

theorem isMultilinearMonom_add_right {m₁ m₂ : σ →₀ ℕ} (h : isMultilinearMonom (m₁ + m₂)) :
    isMultilinearMonom m₂ := fun v ↦ le_trans (Nat.le_add_left _ _) (h v)

theorem isMultilinearMonom_add_iff {m₁ m₂ : σ →₀ ℕ} :
    isMultilinearMonom (m₁ + m₂) ↔
      isMultilinearMonom m₁ ∧ isMultilinearMonom m₂ ∧ Disjoint m₁.support m₂.support := by
  constructor
  · intro h
    refine ⟨isMultilinearMonom_add_left h, isMultilinearMonom_add_right h, ?_⟩
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 : 1 ≤ m₁ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv1)
    have h2 : 1 ≤ m₂ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv2)
    have hsum : m₁ v + m₂ v ≤ 1 := h v
    omega
  · rintro ⟨h1, h2, hdisj⟩ v
    by_cases hv1 : v ∈ m₁.support
    · have hv2 : v ∉ m₂.support := Finset.disjoint_left.mp hdisj hv1
      rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hv2, add_zero]
      exact h1 v
    · rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hv1, zero_add]
      exact h2 v

theorem polyMonomialSupport_le_iff {f : MvPolynomial σ F} {μ : ℕ} :
    polyMonomialSupport f ≤ μ ↔ ∀ m ∈ f.support, monomialSupportCard m ≤ μ :=
  Finset.sup_le_iff

theorem polyMonomialSupport_zero : polyMonomialSupport (0 : MvPolynomial σ F) = 0 := by
  simp [polyMonomialSupport]

theorem polyMonomialSupport_add_le (f g : MvPolynomial σ F) :
    polyMonomialSupport (f + g) ≤ max (polyMonomialSupport f) (polyMonomialSupport g) := by
  classical
  rw [polyMonomialSupport_le_iff]
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmf | hmg
  · exact le_trans (Finset.le_sup (f := monomialSupportCard) hmf) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := monomialSupportCard) hmg) (le_max_right _ _)

theorem polyMonomialSupport_smul_le (c : F) (f : MvPolynomial σ F) :
    polyMonomialSupport (c • f) ≤ polyMonomialSupport f := by
  rw [polyMonomialSupport_le_iff]
  intro m hm
  have hmf : m ∈ f.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [MvPolynomial.coeff_smul, h0, smul_zero]
  exact Finset.le_sup (f := monomialSupportCard) hmf

theorem polyMonomialSupport_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ F) {μ : ℕ}
    (hf : ∀ i ∈ s, polyMonomialSupport (f i) ≤ μ) :
    polyMonomialSupport (∑ i ∈ s, f i) ≤ μ := by
  classical
  rw [polyMonomialSupport_le_iff]
  intro m hm
  have hmem := MvPolynomial.support_sum hm
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨i, hi, hmi⟩
  exact le_trans (Finset.le_sup (f := monomialSupportCard) hmi) (hf i hi)

theorem polyMonomialSupport_mul_le (f g : MvPolynomial σ F) :
    polyMonomialSupport (f * g) ≤ polyMonomialSupport f + polyMonomialSupport g := by
  classical
  rw [polyMonomialSupport_le_iff]
  intro m hm
  have hmem := MvPolynomial.support_mul f g hm
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  exact le_trans (monomialSupportCard_add_le m₁ m₂)
    (Nat.add_le_add (Finset.le_sup (f := monomialSupportCard) hm₁)
      (Finset.le_sup (f := monomialSupportCard) hm₂))

theorem isMultilinearPoly_iff_degreeOf {f : MvPolynomial σ F} :
    isMultilinearPoly f ↔ ∀ v, f.degreeOf v ≤ 1 := by
  constructor
  · intro hf v
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
    intro m hm
    exact hf m hm v
  · intro h m hm v
    exact le_trans (MvPolynomial.le_degreeOf_of_mem_support v hm) (h v)

private lemma coeff_sum_filter_monomial (p : MvPolynomial σ F) (P : (σ →₀ ℕ) → Prop)
    [DecidablePred P] (m : σ →₀ ℕ) :
    (∑ m' ∈ p.support, if P m' then monomial m' (p.coeff m') else 0).coeff m =
      if P m then p.coeff m else 0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ m' ∈ p.support,
      (if P m' then monomial m' (p.coeff m') else 0).coeff m =
        if m' = m then (if P m then p.coeff m else 0) else 0 := by
    intro m' _
    by_cases hEq : m' = m
    · subst hEq
      by_cases hP : P m' <;> simp [hP]
    · by_cases hP : P m'
      · simp [hP, MvPolynomial.coeff_monomial, hEq]
      · simp [hP, hEq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hm : m ∈ p.support
  · simp [hm]
  · simp [hm, MvPolynomial.notMem_support_iff.mp hm]

end MonomialSupport

section MultProj

private lemma isMultilinearMonom_iff_support {σ : Type*} (m : σ →₀ ℕ) :
    isMultilinearMonom m ↔ ∀ v ∈ m.support, m v ≤ 1 := by
  constructor
  · intro h v _; exact h v
  · intro h v
    by_cases hv : v ∈ m.support
    · exact h v hv
    · simp [Finsupp.notMem_support_iff.mp hv]

/-- The `F`-linear map `mult : F[σ] → F[σ]` that zeroes out all non-multilinear monomials and
leaves every multilinear monomial unchanged. -/
noncomputable def multProj (F : Type*) [CommSemiring F] {σ : Type*} :
    MvPolynomial σ F →ₗ[F] MvPolynomial σ F where
  toFun f :=
    ∑ m ∈ f.support, if ∀ v ∈ m.support, m v ≤ 1 then monomial m (f.coeff m) else 0
  map_add' f g := by
    classical
    ext m
    change (∑ m' ∈ (f + g).support,
        if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' ((f + g).coeff m') else 0).coeff m =
      (∑ m' ∈ f.support,
        if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' (f.coeff m') else 0).coeff m +
      (∑ m' ∈ g.support,
        if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' (g.coeff m') else 0).coeff m
    rw [coeff_sum_filter_monomial, coeff_sum_filter_monomial, coeff_sum_filter_monomial]
    split_ifs <;> simp
  map_smul' c f := by
    classical
    ext m
    change (∑ m' ∈ (c • f).support,
        if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' ((c • f).coeff m') else 0).coeff m =
      c • (∑ m' ∈ f.support,
        if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' (f.coeff m') else 0).coeff m
    rw [coeff_sum_filter_monomial, coeff_sum_filter_monomial]
    split_ifs <;> simp

variable {F σ : Type*} [CommSemiring F]

theorem coeff_multProj (f : MvPolynomial σ F) (m : σ →₀ ℕ) [Decidable (isMultilinearMonom m)] :
    (multProj F f).coeff m = if isMultilinearMonom m then f.coeff m else 0 := by
  classical
  have h := coeff_sum_filter_monomial f (fun m' : σ →₀ ℕ ↦ ∀ v ∈ m'.support, m' v ≤ 1) m
  change (∑ m' ∈ f.support,
    if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' (f.coeff m') else 0).coeff m = _
  rw [h]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((isMultilinearMonom_iff_support m).mpr h1) h2
  · exact absurd ((isMultilinearMonom_iff_support m).mp h2) h1
  · rfl

theorem multProj_monomial_of_isMultilinear {m : σ →₀ ℕ} (hm : isMultilinearMonom m) (c : F) :
    multProj F (monomial m c) = monomial m c := by
  classical
  ext m'
  rw [coeff_multProj, MvPolynomial.coeff_monomial]
  by_cases hEq : m = m'
  · subst hEq; simp [hm]
  · simp [hEq]

theorem multProj_monomial_of_not_isMultilinear {m : σ →₀ ℕ} (hm : ¬ isMultilinearMonom m) (c : F) :
    multProj F (monomial m c) = 0 := by
  classical
  ext m'
  rw [coeff_multProj, MvPolynomial.coeff_monomial]
  by_cases hEq : m = m'
  · subst hEq; simp [hm]
  · simp [hEq]

theorem multProj_mul_monomial_of_not_isMultilinear (g : MvPolynomial σ F) {m : σ →₀ ℕ}
    (hm : ¬ isMultilinearMonom m) (c : F) :
    multProj F (g * monomial m c) = 0 := by
  classical
  ext m'
  rw [coeff_multProj]
  by_cases h1 : isMultilinearMonom m'
  · simp only [h1, ↓reduceIte, MvPolynomial.coeff_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = m
    · exfalso
      apply hm
      have hadd : x.1 + m = m' := by rw [← hx2, hx]
      exact isMultilinearMonom_add_right (hadd ▸ h1)
    · rw [MvPolynomial.coeff_monomial]
      simp [Ne.symm hx2]
  · simp [h1]

theorem multProj_eq_self_of_isMultilinear {f : MvPolynomial σ F} (hf : isMultilinearPoly f) :
    multProj F f = f := by
  classical
  ext m
  rw [coeff_multProj]
  by_cases hm : isMultilinearMonom m
  · simp [hm]
  · simp [hm, (MvPolynomial.notMem_support_iff.mp fun hmem ↦ hm (hf m hmem)).symm]

end MultProj

/-! ### Evaluation Map `σ_Y`, `Y`-Derivatives, and Complexity Measure `Γ_{k, ℓ}` -/

section ComplexityMeasure

variable (F : Type*) [CommSemiring F] {Y Z : Type*}

/-- The algebra homomorphism `σ_Y : F[Y ⊔ Z] → F[Z]` setting every `Y`-variable to `0` and leaving
every `Z`-variable untouched. -/
noncomputable def evalYZero : MvPolynomial (Y ⊕ Z) F →ₐ[F] MvPolynomial Z F :=
  MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) MvPolynomial.X)

@[simp] theorem evalYZero_X_inl (y : Y) :
    evalYZero F (X (Sum.inl y) : MvPolynomial (Y ⊕ Z) F) = 0 := by
  simp [evalYZero]

@[simp] theorem evalYZero_X_inr (z : Z) :
    evalYZero F (X (Sum.inr z) : MvPolynomial (Y ⊕ Z) F) = X z := by
  simp [evalYZero]

theorem evalYZero_C (c : F) :
    evalYZero F (C c : MvPolynomial (Y ⊕ Z) F) = C c := by
  simp [evalYZero]

@[simp] theorem evalYZero_rename_inr (g : MvPolynomial Z F) :
    evalYZero F (rename (Sum.inr : Z → Y ⊕ Z) g) = g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p z hp => simp [hp]

theorem evalYZero_rename_inl (h : MvPolynomial Y F) :
    evalYZero F (rename (Sum.inl : Y → Y ⊕ Z) h) = C (MvPolynomial.eval 0 h) := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p y hp => simp [hp]

/-- Iterated partial derivative of order `k` with respect to a `k`-tuple of `Y`-variables. -/
@[expose] noncomputable def pderivY {k : ℕ} (α : Fin k → Y) :
    Module.End F (MvPolynomial (Y ⊕ Z) F) :=
  MvPolynomial.iteratedPDeriv (Sum.inl ∘ α)

@[simp] theorem pderivY_zero (α : Fin 0 → Y) (f : MvPolynomial (Y ⊕ Z) F) :
    pderivY F α f = f := rfl

theorem pderivY_succ {k : ℕ} (α : Fin (k + 1) → Y) (f : MvPolynomial (Y ⊕ Z) F) :
    pderivY F α f = pderiv (Sum.inl (α 0)) (pderivY F (Fin.tail α) f) := rfl

theorem pderivY_apply {k : ℕ} (α : Fin k → Y) (f : MvPolynomial (Y ⊕ Z) F) :
    pderivY F α f = MvPolynomial.iteratedPDeriv (Sum.inl ∘ α) f := rfl

/-- The `F`-subspace of Projected Shifted Skew Partial Derivatives
`span_F { mult(z^{≤ ℓ} · σ_Y(∂_Y^{=k} f)) }`. -/
noncomputable def projShiftedSkewSpace (k ℓ : ℕ) (f : MvPolynomial (Y ⊕ Z) F) :
    Submodule F (MvPolynomial Z F) :=
  Submodule.span F
    { g : MvPolynomial Z F |
      ∃ (α : Fin k → Y) (m : Z →₀ ℕ),
        monomialDegree m ≤ ℓ ∧
        g = multProj F (monomial m 1 * evalYZero F (pderivY F α f)) }

theorem mem_projShiftedSkewSpace_of_pderiv {k ℓ : ℕ} (f : MvPolynomial (Y ⊕ Z) F)
    (α : Fin k → Y) (m : Z →₀ ℕ) (hm : monomialDegree m ≤ ℓ) :
    multProj F (monomial m 1 * evalYZero F (pderivY F α f)) ∈ projShiftedSkewSpace F k ℓ f :=
  Submodule.subset_span ⟨α, m, hm, rfl⟩

theorem projShiftedSkewSpace_le_iff {k ℓ : ℕ} {f : MvPolynomial (Y ⊕ Z) F}
    {W : Submodule F (MvPolynomial Z F)} :
    projShiftedSkewSpace F k ℓ f ≤ W ↔
      ∀ (α : Fin k → Y) (m : Z →₀ ℕ), monomialDegree m ≤ ℓ →
        multProj F (monomial m 1 * evalYZero F (pderivY F α f)) ∈ W := by
  rw [projShiftedSkewSpace, Submodule.span_le]
  constructor
  · intro h α m hm
    exact h ⟨α, m, hm, rfl⟩
  · rintro h g ⟨α, m, hm, rfl⟩
    exact h α m hm

/-- The complexity measure `Γ_{k, ℓ}(f) = dim_F span_F { mult(z^{≤ ℓ} · σ_Y(∂_Y^{=k} f)) }`. -/
@[expose] noncomputable def gammaMeasure {F : Type*} [Field F] {Y Z : Type*} (k ℓ : ℕ)
    (f : MvPolynomial (Y ⊕ Z) F) : ℕ :=
  Module.finrank F (projShiftedSkewSpace F k ℓ f)

theorem projShiftedSkewSpace_finiteDimensional {F : Type*} [Field F] {Y Z : Type*}
    [Finite Y] [Finite Z] (k ℓ : ℕ) (f : MvPolynomial (Y ⊕ Z) F) :
    Module.Finite F (projShiftedSkewSpace F k ℓ f) := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  have : Fintype Z := Fintype.ofFinite Z
  let S_mon : Finset (Z →₀ ℕ) :=
    (Fintype.piFinset fun _ : Z ↦ Finset.range (ℓ + 1)).image Finsupp.equivFunOnFinite.symm
  have hsub :
      { g : MvPolynomial Z F |
        ∃ (α : Fin k → Y) (m : Z →₀ ℕ),
          monomialDegree m ≤ ℓ ∧
          g = multProj F (monomial m 1 * evalYZero F (pderivY F α f)) } ⊆
      (((Finset.univ : Finset (Fin k → Y)) ×ˢ S_mon).image fun p ↦
        multProj F (monomial p.2 1 * evalYZero F (pderivY F p.1 f)) : Set (MvPolynomial Z F)) := by
    rintro g ⟨α, m, hm, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(α, m), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [Finset.mem_image]
    refine ⟨fun z ↦ m z, ?_, by ext z; simp⟩
    rw [Fintype.mem_piFinset]
    intro z
    rw [Finset.mem_range]
    have hz : m z ≤ monomialDegree m := by
      by_cases hmz : z ∈ m.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmz
      · simp [Finsupp.notMem_support_iff.mp hmz]
    omega
  have hle : projShiftedSkewSpace F k ℓ f ≤
      Submodule.span F (((Finset.univ : Finset (Fin k → Y)) ×ˢ S_mon).image fun p ↦
        multProj F (monomial p.2 1 * evalYZero F (pderivY F p.1 f)) : Set (MvPolynomial Z F)) :=
    Submodule.span_mono hsub
  have hfg : (Submodule.span F (((Finset.univ : Finset (Fin k → Y)) ×ˢ S_mon).image fun p ↦
        multProj F (monomial p.2 1 * evalYZero F (pderivY F p.1 f)) : Set (MvPolynomial Z F))).FG :=
    Submodule.fg_span (Finset.finite_toSet _)
  have : Module.Finite F (Submodule.span F
      (((Finset.univ : Finset (Fin k → Y)) ×ˢ S_mon).image fun p ↦
        multProj F (monomial p.2 1 * evalYZero F (pderivY F p.1 f)) : Set (MvPolynomial Z F))) :=
    Module.Finite.of_fg hfg
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem card_le_gammaMeasure_of_linearIndependent {F : Type*} [Field F] {Y Z ι : Type*}
    [Finite Y] [Finite Z] [Fintype ι] {k ℓ : ℕ} {f : MvPolynomial (Y ⊕ Z) F}
    {v : ι → projShiftedSkewSpace F k ℓ f} (hv : LinearIndependent F v) :
    Fintype.card ι ≤ gammaMeasure k ℓ f := by
  have := projShiftedSkewSpace_finiteDimensional (F := F) k ℓ f
  exact hv.fintype_card_le_finrank

theorem projShiftedSkewSpace_add_le {F : Type*} [Field F] {Y Z : Type*} (k ℓ : ℕ)
    (f₁ f₂ : MvPolynomial (Y ⊕ Z) F) :
    projShiftedSkewSpace F k ℓ (f₁ + f₂) ≤
      projShiftedSkewSpace F k ℓ f₁ ⊔ projShiftedSkewSpace F k ℓ f₂ := by
  refine Submodule.span_le.mpr ?_
  rintro g ⟨α, m, hm, rfl⟩
  rw [map_add, map_add, mul_add, map_add]
  exact Submodule.add_mem_sup
    (Submodule.subset_span ⟨α, m, hm, rfl⟩)
    (Submodule.subset_span ⟨α, m, hm, rfl⟩)

/-- **Proposition 3 (Sub-additivity).** For any integers `k, ℓ` and polynomials `f₁, f₂`,
`Γ_{k, ℓ}(f₁ + f₂) ≤ Γ_{k, ℓ}(f₁) + Γ_{k, ℓ}(f₂)`. -/
theorem gammaMeasure_add_le {F : Type*} [Field F] {Y Z : Type*} [Finite Y] [Finite Z]
    (k ℓ : ℕ) (f₁ f₂ : MvPolynomial (Y ⊕ Z) F) :
    gammaMeasure k ℓ (f₁ + f₂) ≤ gammaMeasure k ℓ f₁ + gammaMeasure k ℓ f₂ := by
  have := projShiftedSkewSpace_finiteDimensional (F := F) k ℓ f₁
  have := projShiftedSkewSpace_finiteDimensional (F := F) k ℓ f₂
  have h1 : Module.finrank F (projShiftedSkewSpace F k ℓ (f₁ + f₂)) ≤
      Module.finrank F ↥(projShiftedSkewSpace F k ℓ f₁ ⊔ projShiftedSkewSpace F k ℓ f₂) :=
    Submodule.finrank_mono (projShiftedSkewSpace_add_le k ℓ f₁ f₂)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (projShiftedSkewSpace F k ℓ f₁) (projShiftedSkewSpace F k ℓ f₂)
  simp only [gammaMeasure]
  omega

theorem gammaMeasure_zero {F : Type*} [Field F] {Y Z : Type*} (k ℓ : ℕ) :
    gammaMeasure (F := F) (Y := Y) (Z := Z) k ℓ 0 = 0 := by
  have hbot : projShiftedSkewSpace F (Y := Y) (Z := Z) k ℓ 0 = ⊥ := by
    rw [eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro g ⟨α, m, _, rfl⟩
    simp
  rw [gammaMeasure, hbot]
  exact finrank_bot F (MvPolynomial Z F)

theorem gammaMeasure_smul_le {F : Type*} [Field F] {Y Z : Type*} [Finite Y] [Finite Z]
    (k ℓ : ℕ) (c : F) (f : MvPolynomial (Y ⊕ Z) F) :
    gammaMeasure k ℓ (c • f) ≤ gammaMeasure k ℓ f := by
  have := projShiftedSkewSpace_finiteDimensional (F := F) k ℓ f
  refine Submodule.finrank_mono ?_
  refine Submodule.span_le.mpr ?_
  rintro g ⟨α, m, hm, rfl⟩
  rw [map_smul, map_smul, mul_smul_comm, map_smul]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨α, m, hm, rfl⟩)

theorem gammaMeasure_sum_le {F : Type*} [Field F] {Y Z ι : Type*} [Finite Y] [Finite Z]
    (k ℓ : ℕ) (s : Finset ι) (f : ι → MvPolynomial (Y ⊕ Z) F) :
    gammaMeasure k ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gammaMeasure k ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gammaMeasure_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (gammaMeasure_add_le k ℓ _ _) (Nat.add_le_add_left ih _)

end ComplexityMeasure

/-! ### Monomial Distance (Definition 4) -/

section MonomialDistance

variable {σ : Type*}

/-- **Definition 4 (Monomial Distance).** Given two monomials `m₁, m₂` represented as exponent
vectors `σ →₀ ℕ`, their multiset-intersection order is `∑ v, min (m₁ v) (m₂ v)`, and their
distance is `min (deg m₁ - |m₁ ∩ m₂|, deg m₂ - |m₁ ∩ m₂|)`. -/
@[expose] noncomputable def monomialDist (m₁ m₂ : σ →₀ ℕ) : ℕ :=
  let inter := (m₁ ⊓ m₂).sum fun _ e ↦ e
  min (monomialDegree m₁ - inter) (monomialDegree m₂ - inter)

theorem monomialDist_comm (m₁ m₂ : σ →₀ ℕ) :
    monomialDist m₁ m₂ = monomialDist m₂ m₁ := by
  dsimp only [monomialDist]
  rw [min_comm]
  congr 2 <;> rw [inf_comm]

theorem monomialDist_self (m : σ →₀ ℕ) : monomialDist m m = 0 := by
  simp [monomialDist, monomialDegree]

/-- For multilinear monomials `m₁, m₂` with supports `S₁, S₂`,
`monomialDist m₁ m₂ = min #(S₁ \ S₂) #(S₂ \ S₁)`. -/
theorem monomialDist_of_isMultilinear [DecidableEq σ] {m₁ m₂ : σ →₀ ℕ}
    (h₁ : isMultilinearMonom m₁) (h₂ : isMultilinearMonom m₂) :
    monomialDist m₁ m₂ = min (m₁.support \ m₂.support).card (m₂.support \ m₁.support).card := by
  have hinf : isMultilinearMonom (m₁ ⊓ m₂) := fun v ↦ le_trans (min_le_left _ _) (h₁ v)
  have hsupp_inf : (m₁ ⊓ m₂).support = m₁.support ∩ m₂.support := by
    ext v
    simp only [Finsupp.mem_support_iff, Finsupp.inf_apply, Finset.mem_inter, ne_eq]
    constructor
    · intro h
      constructor
      · intro h0; apply h; rw [h0, Nat.zero_min]
      · intro h0; apply h; rw [h0, Nat.min_zero]
    · rintro ⟨h1, h2⟩
      exact Nat.ne_of_gt (lt_min (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h2))
  have hinter : ((m₁ ⊓ m₂).sum fun _ e ↦ e) = (m₁.support ∩ m₂.support).card := by
    have := monomialDegree_eq_supportCard_of_isMultilinear hinf
    simpa [monomialDegree, monomialSupportCard, hsupp_inf] using this
  have hd1 : monomialDegree m₁ = m₁.support.card :=
    monomialDegree_eq_supportCard_of_isMultilinear h₁
  have hd2 : monomialDegree m₂ = m₂.support.card :=
    monomialDegree_eq_supportCard_of_isMultilinear h₂
  have hc1 := Finset.card_sdiff_add_card_inter m₁.support m₂.support
  have hc2 := Finset.card_sdiff_add_card_inter m₂.support m₁.support
  rw [Finset.inter_comm] at hc2
  simp only [monomialDist, hinter, hd1, hd2]
  have hs1 : m₁.support.card - (m₁.support ∩ m₂.support).card = (m₁.support \ m₂.support).card := by
    omega
  have hs2 : m₂.support.card - (m₁.support ∩ m₂.support).card = (m₂.support \ m₁.support).card := by
    omega
  rw [hs1, hs2]

/-- Verification of the worked example after Definition 4: for
`m₁ = x₁² x₂ x₃² x₄` and `m₂ = x₁ x₂² x₃ x₅ x₆`, `monomialDist m₁ m₂ = 3`. -/
theorem monomialDist_worked_example :
    let m₁ : Fin 6 →₀ ℕ :=
      Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 2 + Finsupp.single 3 1
    let m₂ : Fin 6 →₀ ℕ :=
      Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1 + Finsupp.single 4 1 +
        Finsupp.single 5 1
    monomialDist m₁ m₂ = 3 := by
  intro m₁ m₂
  have h1 : monomialDegree m₁ = 6 := by
    simp [m₁, monomialDegree_add]
  have h2 : monomialDegree m₂ = 6 := by
    simp [m₂, monomialDegree_add]
  have hinf : ((m₁ ⊓ m₂).sum fun _ e ↦ e) = 3 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [m₁, m₂, Fin.sum_univ_six]
  simp [monomialDist, h1, h2, hinf]

end MonomialDistance

/-! ### Depth-Four Arithmetic Circuits and Syntactic Multi-r-ic Circuits (Definition 2) -/

section DepthFourCircuit

/-- A syntactic depth-four (`ΣΠΣΠ`) arithmetic circuit over field/ring `F` and variable type `σ`.
It consists of `botCount` bottom product gates (each computing a monomial), `midCount` middle sum
gates (linear combinations of bottom gates), `topCount` top product gates (products of middle
gates scaled by a constant), and one output sum gate. -/
@[ext] structure DepthFourCircuit (F σ : Type*) [CommSemiring F] where
  /-- Number of bottom `Π` gates. -/
  botCount : ℕ
  /-- Exponent vector computed by each bottom `Π` gate. -/
  botMonom : Fin botCount → (σ →₀ ℕ)
  /-- Number of middle `Σ` gates. -/
  midCount : ℕ
  /-- Coefficient of each bottom `Π` gate in each middle `Σ` gate. -/
  midWeight : Fin midCount → Fin botCount → F
  /-- Number of top `Π` gates feeding into the output `Σ` gate. -/
  topCount : ℕ
  /-- Scalar coefficient of each top `Π` gate. -/
  topCoeff : Fin topCount → F
  /-- Fan-in (number of middle `Σ` factors) of each top `Π` gate. -/
  topFanin : Fin topCount → ℕ
  /-- Middle `Σ` gates feeding into each top `Π` gate. -/
  topInputs : (i : Fin topCount) → Fin (topFanin i) → Fin midCount

namespace DepthFourCircuit

variable {F σ τ : Type*} [CommSemiring F]

/-- Total gate count of a depth-four circuit: `1` output `Σ` gate plus top, middle, and bottom
gates. -/
@[expose] def size (c : DepthFourCircuit F σ) : ℕ :=
  1 + c.topCount + c.midCount + c.botCount

theorem topCount_le_size (c : DepthFourCircuit F σ) : c.topCount ≤ c.size := by
  change c.topCount ≤ 1 + c.topCount + c.midCount + c.botCount
  omega

theorem botCount_le_size (c : DepthFourCircuit F σ) : c.botCount ≤ c.size := by
  change c.botCount ≤ 1 + c.topCount + c.midCount + c.botCount
  omega

theorem size_pos (c : DepthFourCircuit F σ) : 0 < c.size := by
  change 0 < 1 + c.topCount + c.midCount + c.botCount
  omega

/-- Polynomial computed by the `j`-th middle `Σ` gate. -/
@[expose] noncomputable def midPoly (c : DepthFourCircuit F σ) (j : Fin c.midCount) :
    MvPolynomial σ F :=
  ∑ b : Fin c.botCount, monomial (c.botMonom b) (c.midWeight j b)

/-- Polynomial computed by the `i`-th top `Π` gate. -/
@[expose] noncomputable def topPoly (c : DepthFourCircuit F σ) (i : Fin c.topCount) :
    MvPolynomial σ F :=
  C (c.topCoeff i) * ∏ u : Fin (c.topFanin i), c.midPoly (c.topInputs i u)

/-- Output polynomial computed by the depth-four circuit. -/
@[expose] noncomputable def eval (c : DepthFourCircuit F σ) : MvPolynomial σ F :=
  ∑ i : Fin c.topCount, c.topPoly i

/-- A depth-four circuit has bottom support at most `μ` (`ΣΠΣΠ^{μ}`) if every bottom product gate
is supported on at most `μ` variables. -/
@[expose] def HasBottomSupport (c : DepthFourCircuit F σ) (μ : ℕ) : Prop :=
  ∀ b : Fin c.botCount, monomialSupportCard (c.botMonom b) ≤ μ

/-- **Definition 2 (Syntactically multi-`r`-ic circuit, vector form).** Every bottom product gate
has degree at most `r v` in each variable `v`, and at every top product gate `i`, each variable `v`
appears in at most `r v` operands and the sum of individual degrees in `v` across the operands is
at most `r v`. -/
@[expose] def IsMultiRicVec (c : DepthFourCircuit F σ) (r : σ → ℕ) : Prop :=
  (∀ (b : Fin c.botCount) (v : σ), c.botMonom b v ≤ r v) ∧
  (∀ (i : Fin c.topCount) (v : σ),
    (Finset.univ.filter fun u : Fin (c.topFanin i) ↦
      0 < (c.midPoly (c.topInputs i u)).degreeOf v).card ≤ r v ∧
    ∑ u : Fin (c.topFanin i), (c.midPoly (c.topInputs i u)).degreeOf v ≤ r v)

/-- **Definition 2 (Syntactically multi-`r`-ic circuit, uniform form).** Specialization of
`IsMultiRicVec` to `r = (r, …, r)`. -/
@[expose] def IsMultiRic (c : DepthFourCircuit F σ) (r : ℕ) : Prop :=
  c.IsMultiRicVec (fun _ ↦ r)

/-- Predicate expressing that `c` computes the polynomial `f`. -/
@[expose] def Computes (c : DepthFourCircuit F σ) (f : MvPolynomial σ F) : Prop :=
  c.eval = f

theorem computes_iff (c : DepthFourCircuit F σ) (f : MvPolynomial σ F) :
    c.Computes f ↔ c.eval = f := by
  change (c.eval = f) ↔ (c.eval = f)
  exact Iff.rfl

theorem midPoly_eq_sum (c : DepthFourCircuit F σ) (j : Fin c.midCount) :
    c.midPoly j = ∑ b : Fin c.botCount, monomial (c.botMonom b) (c.midWeight j b) := rfl

theorem topPoly_eq_smul_prod (c : DepthFourCircuit F σ) (i : Fin c.topCount) :
    c.topPoly i = c.topCoeff i • ∏ u : Fin (c.topFanin i), c.midPoly (c.topInputs i u) := by
  change C (c.topCoeff i) * ∏ u : Fin (c.topFanin i), c.midPoly (c.topInputs i u) = _
  simp [MvPolynomial.C_mul']

theorem eval_eq_sum_topPoly (c : DepthFourCircuit F σ) :
    c.eval = ∑ i : Fin c.topCount, c.topPoly i := rfl

theorem polyMonomialSupport_midPoly_le {c : DepthFourCircuit F σ} {μ : ℕ}
    (hμ : c.HasBottomSupport μ) (j : Fin c.midCount) :
    polyMonomialSupport (c.midPoly j) ≤ μ := by
  refine polyMonomialSupport_sum_le Finset.univ _ fun b _ ↦ ?_
  rw [polyMonomialSupport_le_iff]
  intro m hm
  have hmb : m = c.botMonom b := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  rw [hmb]
  exact hμ b

end DepthFourCircuit

namespace DepthFourCircuit

/-- Restricting variables via `ρ : σ → Bool` (`true` keeps `X v`, `false` sets `X v ↦ 0`) as an
algebra homomorphism on `MvPolynomial σ F`. -/
noncomputable def restrictAlgHom (F : Type*) [CommSemiring F] {σ : Type*} (ρ : σ → Bool) :
    MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  MvPolynomial.aeval fun v ↦ if ρ v then X v else 0

section Restrict

variable {F σ : Type*} [CommSemiring F]

theorem restrictAlgHom_monomial (ρ : σ → Bool) (m : σ →₀ ℕ) (a : F) :
    restrictAlgHom F ρ (monomial m a) =
      if ∀ v ∈ m.support, ρ v = true then monomial m a else 0 := by
  classical
  simp only [restrictAlgHom, MvPolynomial.aeval_monomial]
  split_ifs with h
  · have hprod : (m.prod fun v e ↦ (if ρ v then (X v : MvPolynomial σ F) else 0) ^ e) =
        m.prod fun v e ↦ (X v : MvPolynomial σ F) ^ e := by
      refine Finsupp.prod_congr fun v hv ↦ ?_
      simp [h v hv]
    rw [hprod, MvPolynomial.monomial_eq, MvPolynomial.C_eq_algebraMap]
  · push Not at h
    rcases h with ⟨v, hv, hfv⟩
    have hv' : ρ v = false := Bool.eq_false_iff.mpr hfv
    have hzero : (m.prod fun w e ↦ (if ρ w then (X w : MvPolynomial σ F) else 0) ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hv ?_
      rw [hv']
      simp [zero_pow (Finsupp.mem_support_iff.mp hv)]
    rw [hzero, mul_zero]

theorem degreeOf_restrictAlgHom_le (ρ : σ → Bool) (f : MvPolynomial σ F) (v : σ) :
    (restrictAlgHom F ρ f).degreeOf v ≤ f.degreeOf v := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  have hsupp : (restrictAlgHom F ρ f).support ⊆ f.support := by
    intro m' hm'
    rw [MvPolynomial.mem_support_iff] at hm' ⊢
    intro h0
    apply hm'
    have hcoeff : (restrictAlgHom F ρ f).coeff m' =
        if ∀ w ∈ m'.support, ρ w = true then f.coeff m' else 0 := by
      conv_lhs => rw [f.as_sum]
      rw [map_sum]
      have hsum_eq : (∑ x ∈ f.support, restrictAlgHom F ρ (monomial x (f.coeff x))) =
          ∑ x ∈ f.support,
            if ∀ w ∈ x.support, ρ w = true then monomial x (f.coeff x) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ restrictAlgHom_monomial ρ x (f.coeff x)
      rw [hsum_eq]
      exact coeff_sum_filter_monomial f (fun x ↦ ∀ w ∈ x.support, ρ w = true) m'
    rw [hcoeff, h0]
    split_ifs <;> rfl
  exact MvPolynomial.le_degreeOf_of_mem_support v (hsupp hm)

/-- Syntactically apply a zero-restriction `ρ : σ → Bool` to a depth-four circuit, zeroing out any
bottom product gate killed by `ρ` (replacing its monomial with `0` and its weights with `0`). -/
@[expose] noncomputable def restrict (c : DepthFourCircuit F σ) (ρ : σ → Bool) :
    DepthFourCircuit F σ :=
  { botCount := c.botCount
    botMonom := fun b ↦ if ∀ v ∈ (c.botMonom b).support, ρ v = true then c.botMonom b else 0
    midCount := c.midCount
    midWeight := fun j b ↦ if ∀ v ∈ (c.botMonom b).support, ρ v = true then c.midWeight j b else 0
    topCount := c.topCount
    topCoeff := c.topCoeff
    topFanin := c.topFanin
    topInputs := c.topInputs }

@[simp] theorem size_restrict (c : DepthFourCircuit F σ) (ρ : σ → Bool) :
    (c.restrict ρ).size = c.size := rfl

theorem midPoly_restrict (c : DepthFourCircuit F σ) (ρ : σ → Bool) (j : Fin c.midCount) :
    (c.restrict ρ).midPoly j = restrictAlgHom F ρ (c.midPoly j) := by
  classical
  simp only [midPoly, restrict, map_sum]
  refine Finset.sum_congr rfl fun (b : Fin c.botCount) _ ↦ ?_
  rw [restrictAlgHom_monomial]
  split_ifs <;> simp

theorem eval_restrict (c : DepthFourCircuit F σ) (ρ : σ → Bool) :
    (c.restrict ρ).eval = restrictAlgHom F ρ c.eval := by
  simp only [eval, topPoly, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : restrictAlgHom F ρ (C (c.topCoeff i)) = C (c.topCoeff i) := by
    simp [restrictAlgHom]
  rw [hc]
  congr 1
  refine Finset.prod_congr rfl fun u _ ↦ midPoly_restrict c ρ (c.topInputs i u)

theorem isMultiRicVec_restrict {c : DepthFourCircuit F σ} {r : σ → ℕ}
    (hc : c.IsMultiRicVec r) (ρ : σ → Bool) :
    (c.restrict ρ).IsMultiRicVec r := by
  classical
  refine ⟨fun b v ↦ ?_, fun i v ↦ ?_⟩
  · simp only [restrict]
    split_ifs
    · exact hc.1 b v
    · simp
  · have hdeg : ∀ u : Fin (c.topFanin i),
        ((c.restrict ρ).midPoly (c.topInputs i u)).degreeOf v ≤
          (c.midPoly (c.topInputs i u)).degreeOf v := by
      intro u
      rw [midPoly_restrict]
      exact degreeOf_restrictAlgHom_le ρ _ v
    constructor
    · change (Finset.univ.filter fun u : Fin (c.topFanin i) ↦
          0 < ((c.restrict ρ).midPoly (c.topInputs i u)).degreeOf v).card ≤ r v
      refine le_trans (Finset.card_le_card fun u hu ↦ ?_) (hc.2 i v).1
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, lt_of_lt_of_le hu.2 (hdeg u)⟩
    · exact le_trans (Finset.sum_le_sum fun u _ ↦ hdeg u) (hc.2 i v).2

theorem isMultiRic_restrict {c : DepthFourCircuit F σ} {r : ℕ}
    (hc : c.IsMultiRic r) (ρ : σ → Bool) :
    (c.restrict ρ).IsMultiRic r :=
  isMultiRicVec_restrict hc ρ

theorem hasBottomSupport_restrict_of_killed {c : DepthFourCircuit F σ} {ρ : σ → Bool} {μ : ℕ}
    (hkill : ∀ b : Fin c.botCount, μ < monomialSupportCard (c.botMonom b) →
      ∃ v ∈ (c.botMonom b).support, ρ v = false) :
    (c.restrict ρ).HasBottomSupport μ := by
  classical
  intro b
  simp only [restrict]
  split_ifs with h
  · by_contra hgt
    push Not at hgt
    rcases hkill b hgt with ⟨v, hv, hfv⟩
    have := h v hv
    rw [hfv] at this
    exact Bool.false_ne_true this
  · simp

end Restrict

/-- Variable-to-(variable-or-zero) projection `π : σ → Option τ` as an algebra homomorphism
`MvPolynomial σ F →ₐ[F] MvPolynomial τ F`. -/
noncomputable def projectAlgHom (F : Type*) [CommSemiring F] {σ τ : Type*} (π : σ → Option τ) :
    MvPolynomial σ F →ₐ[F] MvPolynomial τ F :=
  MvPolynomial.aeval fun v ↦ match π v with
    | some w => X w
    | none => 0

section Project

variable {F σ τ : Type*} [CommSemiring F]

@[simp] theorem projectAlgHom_X (π : σ → Option τ) (v : σ) :
    projectAlgHom F π (X v : MvPolynomial σ F) =
      match π v with
      | some w => X w
      | none => 0 := by
  simp only [projectAlgHom, MvPolynomial.aeval_X]
  cases π v <;> rfl

theorem projectAlgHom_C (π : σ → Option τ) (c : F) :
    projectAlgHom F π (C c : MvPolynomial σ F) = C c := by
  simp [projectAlgHom]

/-- Map a monomial `m : σ →₀ ℕ` through `π : σ → Option τ` when every variable in `m.support`
maps to `some _`. -/
noncomputable def mapMonomOption (π : σ → Option τ) (m : σ →₀ ℕ) : τ →₀ ℕ :=
  m.sum fun v e ↦ match π v with
    | some w => Finsupp.single w e
    | none => 0

theorem projectAlgHom_monomial (π : σ → Option τ) (m : σ →₀ ℕ) (a : F) :
    projectAlgHom F π (monomial m a) =
      if ∀ v ∈ m.support, (π v).isSome then monomial (mapMonomOption π m) a else 0 := by
  classical
  simp only [projectAlgHom, MvPolynomial.aeval_monomial]
  split_ifs with h
  · rw [MvPolynomial.monomial_eq, MvPolynomial.C_eq_algebraMap]
    congr 1
    unfold mapMonomOption
    rw [Finsupp.prod_sum_index (by simp) (by intros; rw [pow_add])]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hsome := h v hv
    cases hπ : π v with
    | none => simp [hπ] at hsome
    | some w =>
      dsimp only
      rw [hπ]
      simp [Finsupp.prod_single_index]
  · push Not at h
    rcases h with ⟨v, hv, hnone⟩
    have hπ : π v = none := by
      cases hp : π v with
      | none => rfl
      | some w => simp [hp] at hnone
    have hzero : (m.prod fun u e ↦
        (match π u with | some w => (X w : MvPolynomial τ F) | none => 0) ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hv ?_
      rw [hπ]
      exact zero_pow (Finsupp.mem_support_iff.mp hv)
    rw [hzero, mul_zero]

theorem monomialSupportCard_mapMonomOption_le (π : σ → Option τ) (m : σ →₀ ℕ) :
    monomialSupportCard (mapMonomOption π m) ≤ monomialSupportCard m := by
  classical
  simp only [monomialSupportCard, mapMonomOption]
  have hsub : (m.sum fun v e ↦ match π v with
      | some w => Finsupp.single w e
      | none => 0).support ⊆
      m.support.biUnion fun v ↦ match π v with
        | some w => {w}
        | none => ∅ := by
    refine Finset.Subset.trans Finsupp.support_sum ?_
    refine Finset.biUnion_mono fun v _ ↦ ?_
    cases π v with
    | none => simp
    | some w => exact Finsupp.support_single_subset
  calc
    (m.sum fun v e ↦ match π v with
        | some w => Finsupp.single w e
        | none => 0).support.card
      ≤ (m.support.biUnion fun v ↦ match π v with | some w => {w} | none => ∅).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ m.support, (match π v with | some w => ({w} : Finset τ) | none => ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ m.support, 1 := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        cases π v <;> simp
    _ = m.support.card := by simp

private lemma mapMonomOption_apply_of_inj {π : σ → Option τ}
    (hinj : ∀ v₁ v₂ w, π v₁ = some w → π v₂ = some w → v₁ = v₂)
    (m : σ →₀ ℕ) {v : σ} {w : τ} (hv : π v = some w) :
    mapMonomOption π m w = m v := by
  classical
  simp only [mapMonomOption, Finsupp.sum, Finsupp.finsetSum_apply]
  have hterm : ∀ u ∈ m.support,
      (match π u with | some w' => Finsupp.single w' (m u) | none => (0 : τ →₀ ℕ)) w =
        if u = v then m v else 0 := by
    intro u _
    cases hπ : π u with
    | none =>
      by_cases huv : u = v
      · subst huv; rw [hπ] at hv; cases hv
      · simp [huv]
    | some w' =>
      by_cases hw : w' = w
      · subst hw
        have huv : u = v := hinj u v w' hπ hv
        subst huv; simp
      · have huv : u ≠ v := fun heq ↦ hw (Option.some.inj (by rw [← hπ, heq, hv]))
        simp [hw, huv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : v ∈ m.support
  · simp [hmem]
  · simp [hmem, Finsupp.notMem_support_iff.mp hmem]

private lemma mapMonomOption_apply_eq_zero {π : σ → Option τ}
    (m : σ →₀ ℕ) {w : τ} (hw : ∀ v, π v ≠ some w) :
    mapMonomOption π m w = 0 := by
  classical
  simp only [mapMonomOption, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  cases hπ : π u with
  | none => rfl
  | some w' =>
    have hne : w' ≠ w := fun heq ↦ hw u (heq ▸ hπ)
    simp [hne]

theorem mem_support_projectAlgHom_exists (π : σ → Option τ) (f : MvPolynomial σ F)
    {m : τ →₀ ℕ} (hm : m ∈ (projectAlgHom F π f).support) :
    ∃ x ∈ f.support, mapMonomOption π x = m := by
  classical
  by_contra hnot
  push Not at hnot
  rw [MvPolynomial.mem_support_iff] at hm
  apply hm
  conv_lhs => rw [f.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [projectAlgHom_monomial]
  split_ifs
  · rw [MvPolynomial.coeff_monomial]
    simp [hnot x hx]
  · simp

theorem degreeOf_projectAlgHom_le_of_eq {π : σ → Option τ}
    (hinj : ∀ v₁ v₂ w, π v₁ = some w → π v₂ = some w → v₁ = v₂)
    (f : MvPolynomial σ F) {v : σ} {w : τ} (hv : π v = some w) :
    (projectAlgHom F π f).degreeOf w ≤ f.degreeOf v := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  rcases mem_support_projectAlgHom_exists π f hm with ⟨x, hx, rfl⟩
  rw [mapMonomOption_apply_of_inj hinj x hv]
  exact MvPolynomial.le_degreeOf_of_mem_support v hx

theorem degreeOf_projectAlgHom_eq_zero {π : σ → Option τ}
    (f : MvPolynomial σ F) {w : τ} (hw : ∀ v, π v ≠ some w) :
    (projectAlgHom F π f).degreeOf w = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero ?_
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  rcases mem_support_projectAlgHom_exists π f hm with ⟨x, _, rfl⟩
  rw [mapMonomOption_apply_eq_zero x hw]

theorem totalDegree_projectAlgHom_le (π : σ → Option τ) (f : MvPolynomial σ F) :
    (projectAlgHom F π f).totalDegree ≤ f.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  rcases mem_support_projectAlgHom_exists π f hm with ⟨x, hx, rfl⟩
  have hle_deg : (mapMonomOption π x).sum (fun _ e ↦ e) ≤ x.sum (fun _ e ↦ e) := by
    unfold mapMonomOption
    rw [Finsupp.sum_sum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    cases hπ : π v <;> simp [hπ]
  exact le_trans hle_deg (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hx)

/-- Syntactically apply a variable-to-(variable-or-zero) projection `π : σ → Option τ` to a
depth-four circuit. -/
@[expose] noncomputable def project (c : DepthFourCircuit F σ) (π : σ → Option τ) :
    DepthFourCircuit F τ :=
  { botCount := c.botCount
    botMonom := fun b ↦
      if ∀ v ∈ (c.botMonom b).support, (π v).isSome then mapMonomOption π (c.botMonom b) else 0
    midCount := c.midCount
    midWeight := fun j b ↦
      if ∀ v ∈ (c.botMonom b).support, (π v).isSome then c.midWeight j b else 0
    topCount := c.topCount
    topCoeff := c.topCoeff
    topFanin := c.topFanin
    topInputs := c.topInputs }

@[simp] theorem size_project (c : DepthFourCircuit F σ) (π : σ → Option τ) :
    (c.project π).size = c.size := rfl

theorem midPoly_project (c : DepthFourCircuit F σ) (π : σ → Option τ) (j : Fin c.midCount) :
    (c.project π).midPoly j = projectAlgHom F π (c.midPoly j) := by
  classical
  simp only [midPoly, project, map_sum]
  refine Finset.sum_congr rfl fun (b : Fin c.botCount) _ ↦ ?_
  rw [projectAlgHom_monomial]
  split_ifs <;> simp

theorem eval_project (c : DepthFourCircuit F σ) (π : σ → Option τ) :
    (c.project π).eval = projectAlgHom F π c.eval := by
  simp only [eval, topPoly, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : projectAlgHom F π (C (c.topCoeff i)) = C (c.topCoeff i) := by
    simp [projectAlgHom]
  rw [hc]
  congr 1
  refine Finset.prod_congr rfl fun u _ ↦ midPoly_project c π (c.topInputs i u)

theorem hasBottomSupport_project {c : DepthFourCircuit F σ} {μ : ℕ}
    (hμ : c.HasBottomSupport μ) (π : σ → Option τ) :
    (c.project π).HasBottomSupport μ := by
  classical
  intro b
  simp only [project]
  split_ifs
  · exact le_trans (monomialSupportCard_mapMonomOption_le π _) (hμ b)
  · simp

theorem isMultiRic_project {c : DepthFourCircuit F σ} {r : ℕ} (hc : c.IsMultiRic r)
    {π : σ → Option τ} (hinj : ∀ v₁ v₂ w, π v₁ = some w → π v₂ = some w → v₁ = v₂) :
    (c.project π).IsMultiRic r := by
  classical
  refine ⟨fun b w ↦ ?_, fun i w ↦ ?_⟩
  · simp only [project]
    split_ifs
    · by_cases hw : ∃ v, π v = some w
      · obtain ⟨v, hv⟩ := hw
        rw [mapMonomOption_apply_of_inj hinj (c.botMonom b) hv]
        exact hc.1 b v
      · push Not at hw
        rw [mapMonomOption_apply_eq_zero (c.botMonom b) hw]
        exact Nat.zero_le _
    · simp
  · by_cases hw : ∃ v, π v = some w
    · obtain ⟨v, hv⟩ := hw
      have hdeg : ∀ u : Fin (c.topFanin i),
          ((c.project π).midPoly (c.topInputs i u)).degreeOf w ≤
            (c.midPoly (c.topInputs i u)).degreeOf v := by
        intro u
        rw [midPoly_project]
        exact degreeOf_projectAlgHom_le_of_eq hinj _ hv
      constructor
      · change (Finset.univ.filter fun u : Fin (c.topFanin i) ↦
            0 < ((c.project π).midPoly (c.topInputs i u)).degreeOf w).card ≤ r
        refine le_trans (Finset.card_le_card fun u hu ↦ ?_) (hc.2 i v).1
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, lt_of_lt_of_le hu.2 (hdeg u)⟩
      · exact le_trans (Finset.sum_le_sum fun u _ ↦ hdeg u) (hc.2 i v).2
    · push Not at hw
      have hdeg0 : ∀ u : Fin (c.topFanin i),
          ((c.project π).midPoly (c.topInputs i u)).degreeOf w = 0 := by
        intro u
        rw [midPoly_project]
        exact degreeOf_projectAlgHom_eq_zero _ hw
      constructor
      · have hempty : (Finset.univ.filter fun u : Fin (c.topFanin i) ↦
            0 < ((c.project π).midPoly (c.topInputs i u)).degreeOf w) = ∅ := by
          ext u
          simp [hdeg0 u]
        change (Finset.univ.filter fun u : Fin (c.topFanin i) ↦
            0 < ((c.project π).midPoly (c.topInputs i u)).degreeOf w).card ≤ r
        rw [hempty]
        simp
      · change ∑ u : Fin (c.topFanin i),
            ((c.project π).midPoly (c.topInputs i u)).degreeOf w ≤ r
        simp [hdeg0]

end Project

end DepthFourCircuit

end DepthFourCircuit


end Papers.lipics_stacs_2020_47
