module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "P-canonical forms and
   Drazin inverses", arXiv:2007.10199 (v5), https://arxiv.org/abs/2007.10199. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_10199.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Projection

/-!
# Canonical Forms for Linear Recurrence Sequences

This module formalizes Sections 1 and 2 of Mohammed Mouçouf,
*$\mathcal{P}$-canonical forms and Drazin inverses* (`arXiv:2007.10199v5`), establishing the
canonical decomposition of linear recurrence sequences with split characteristic polynomials over
an arbitrary field $F$ under standard Lean axioms.

## Main results

* **Shift operator, bases, and group algebra (Section 1)**:
  `shiftOp`, `linearIndependent_deltaSeq_sum_geomBinom`, `linearIndependent_geomBinomBasisFun`,
  `linearIndependent_geomSeq`, `linearIndependent_deltaSeq`, `linearIndependent_binomSeq`,
  `geomSubalgebra_toSubmodule_eq`, `nonGeomNonUnitalSubalgebra_toSubmodule_eq`,
  `totalBaseSubalgebra_toSubmodule_eq`, `disjoint_nonGeomSubspace_geomSubspace`,
  `isCompl_nonGeomSubspace_geomSubspace`, `nonGeomSubspace_basis`, `totalBaseSubalgebra_basis`,
  `geomSubalgebraEquivMonoidAlgebra`.
* **Combinatorial identities**:
  Riordan's product formula (`int_choose_mul_choose`, `int_choose_mul_choose_Icc_max`,
  `binomSeq_mul_binomSeq`, `dualBinomSeq_mul_dualBinomSeq`) and Vandermonde dual inversion
  (`dualBinomSeq_eq_sum_binomSeq`, `binomSeq_eq_sum_dualBinomSeq`).
* **Proposition 2.1**:
  `binomSubalgebra_toSubmodule_eq`, `binomBasis`, `dualBinomBasis`, `chiAlgEquiv`,
  `chiAlgEquiv_involutive`, `geomSubalgebra_basis`,
  `linearDisjoint_binomSubalgebra_geomSubalgebra`, `geomBinomSubalgebra_toSubmodule_eq`,
  `adjoin_gammaSeq_eq_binomSubalgebra`, `linearDisjoint_adjoin_gammaSeq_geomSubalgebra`,
  `transcendental_gammaSeq_geomSubalgebra`, `deltaSeq_mul_binomSeq`,
  `disjoint_nonGeomSubspace_geomBinomSubspace`, `isCompl_nonGeomSubspace_geomBinomSubspace`,
  `recSubalgebra_toSubmodule_eq`, `existsUnique_recSubspace_decomp`.
* **Characteristic polynomial characterizations (Sections 1–2)**:
  `mem_nonGeomSubspace_iff_exists_shiftOp_pow`, `mem_geomSubspace_iff_exists_poly`,
  `mem_totalBaseSubspace_iff_exists_poly`, `mem_binomSubspace_iff_exists_shiftOp_sub_one_pow`,
  `mem_binomSubspace_iff_exists_poly`, `mem_recSubspace_iff_exists_monic_splits`.
* **Remark 2.2**:
  `linearDisjoint_iff_forall_basis_mul`, `linearDisjoint_iff_exists_basis_mul`.
* **Canonical form projections, Definition 2.3, Lemma 2.4, and Remark 2.5**:
  `seqNonGeomPart`, `seqGeomPart`, `isPurelyGeometric_iff_seqNonGeomPart_eq_zero`,
  `mem_recSubspace_of_eventually_eq_purelyGeometric`,
  `seqGeomPart_of_eventually_eq_purelyGeometric`,
  `seqNonGeomPart_of_eventually_eq_purelyGeometric`,
  `isShiftEquivalent_iff_seqGeomPart_eq`.
-/

public section

namespace Papers.arxiv_2007_10199

open Polynomial

/-! ### Private closure and direct-sum helpers -/

private lemma span_mul_closed {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S : Set A} (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ Submodule.span R S)
    {x y : A} (hx : x ∈ Submodule.span R S) (hy : y ∈ Submodule.span R S) :
    x * y ∈ Submodule.span R S := by
  refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ Submodule.span R S) ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h) hx
  intro u hu
  exact Submodule.span_induction (p := fun v _ ↦ u * v ∈ Submodule.span R S) (hmul u hu) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h) hy

private lemma adjoin_toSubmodule_eq_span {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S : Set A} (h1 : (1 : A) ∈ Submodule.span R S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ Submodule.span R S) :
    (Algebra.adjoin R S).toSubmodule = Submodule.span R S := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hx ↦ Algebra.subset_adjoin hx)
  let B : Subalgebra R A :=
    { Submodule.span R S with
      one_mem' := h1
      mul_mem' := fun hx hy ↦ span_mul_closed hmul hx hy
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r h1 }
  have hle : Algebra.adjoin R S ≤ B := Algebra.adjoin_le fun _ hs ↦ Submodule.subset_span hs
  exact hle

private lemma nonUnitalAdjoin_toSubmodule_eq_span {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {S : Set A} (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ Submodule.span R S) :
    (NonUnitalAlgebra.adjoin R S).toSubmodule = Submodule.span R S := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hx ↦ NonUnitalAlgebra.subset_adjoin R hx)
  let B : NonUnitalSubalgebra R A :=
    { Submodule.span R S with mul_mem' := fun hx hy ↦ span_mul_closed hmul hx hy }
  have hle : NonUnitalAlgebra.adjoin R S ≤ B :=
    NonUnitalAlgebra.adjoin_le fun _ hs ↦ Submodule.subset_span hs
  exact hle

private lemma isCompl_comap_sup {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {p q s : Submodule R M} (hdisj : Disjoint p q) (hsup : p ⊔ q = s) :
    IsCompl (p.comap s.subtype) (q.comap s.subtype) := by
  refine ⟨Submodule.disjoint_def.mpr fun x h1 h2 ↦
    Subtype.ext (Submodule.disjoint_def.mp hdisj x.1 h1 h2),
    codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : x.1 ∈ p ⊔ q := by rw [hsup]; exact x.2
  obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp hx
  have hv' : v ∈ s := by rw [← hsup]; exact Submodule.mem_sup_left hv
  have hw' : w ∈ s := by rw [← hsup]; exact Submodule.mem_sup_right hw
  exact Submodule.mem_sup.mpr ⟨⟨v, hv'⟩, hv, ⟨w, hw'⟩, hw, Subtype.ext hvw⟩

/-! ### Section 1: Shift operator and linear independence of sequence bases -/

section ShiftOperator

variable {F : Type*}

/-- The left shift endomorphism $S : \mathcal{C}_F \to \mathcal{C}_F$, $(S u)_k = u_{k+1}$. -/
def shiftOp (F : Type*) [Semiring F] : Module.End F (ℕ → F) where
  toFun u k := u (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem shiftOp_apply [Semiring F] (u : ℕ → F) (k : ℕ) : shiftOp F u k = u (k + 1) := by rfl

@[simp]
theorem shiftOp_pow_apply [Semiring F] (n : ℕ) (u : ℕ → F) (k : ℕ) :
    (shiftOp F ^ n) u k = u (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, shiftOp_apply, ih]; ring_nf

/-- Every geometric sequence $\pmb{a}$ is an eigenvector of the shift operator with eigenvalue
$a$. -/
theorem shiftOp_sub_smul_geomSeq [CommRing F] (a : F) :
    (shiftOp F - a • (1 : Module.End F (ℕ → F))) (geomSeq a) = 0 := by
  ext k; simp [pow_succ']

/-- The shifted difference operator $(S - a I)$ lowers the degree of $\Lambda_{i+1} \pmb{a}$ to
$a \Lambda_i \pmb{a}$ in arbitrary characteristic. -/
theorem shiftOp_sub_smul_binomSeq_mul_geomSeq [CommRing F] (a : F) (i : ℕ) :
    (shiftOp F - a • (1 : Module.End F (ℕ → F))) (binomSeq F (i + 1) * geomSeq a) =
      a • (binomSeq F i * geomSeq a) := by
  ext k
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.sub_apply,
    Pi.smul_apply, Pi.mul_apply, shiftOp_apply, binomSeq_apply, geomSeq_apply, smul_eq_mul,
    Nat.choose_succ_succ, Nat.cast_add, pow_succ']
  ring

/-- Applying $(S - a I)^i$ to $\Lambda_i \pmb{a}$ yields $a^i \pmb{a}$. -/
theorem shiftOp_sub_smul_pow_binomSeq_mul_geomSeq [CommRing F] (a : F) (i : ℕ) :
    ((shiftOp F - a • (1 : Module.End F (ℕ → F))) ^ i) (binomSeq F i * geomSeq a) =
      a ^ i • geomSeq a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp, shiftOp_sub_smul_binomSeq_mul_geomSeq, map_smul, ih,
      smul_smul, pow_succ']

/-- Applying $(S - a I)^n$ to $\Lambda_i \pmb{a}$ vanishes for all $n > i$. -/
theorem shiftOp_sub_smul_pow_of_lt_binomSeq_mul_geomSeq [CommRing F] (a : F) {i n : ℕ}
    (h : i < n) :
    ((shiftOp F - a • (1 : Module.End F (ℕ → F))) ^ n) (binomSeq F i * geomSeq a) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [add_comm, pow_add, mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
    shiftOp_sub_smul_pow_binomSeq_mul_geomSeq, map_smul, shiftOp_sub_smul_geomSeq, smul_zero,
    map_zero]

/-- Shifting $\pmb{0}_i$ left $i$ times yields $\pmb{0}_0$. -/
theorem shiftOp_pow_deltaSeq [Semiring F] (i : ℕ) :
    (shiftOp F ^ i) (deltaSeq F i) = deltaSeq F 0 := by
  ext k; simp

/-- Shifting $\pmb{0}_i$ left $n$ times vanishes for all $n > i$. -/
theorem shiftOp_pow_of_lt_deltaSeq [Semiring F] {i n : ℕ} (h : i < n) :
    (shiftOp F ^ n) (deltaSeq F i) = 0 := by
  ext k
  have hne : k + n ≠ i := by omega
  simp [hne]

/-- Shifting $\pmb{0}_i$ left $i + 1$ times yields $0$. -/
theorem shiftOp_pow_succ_deltaSeq [Semiring F] (i : ℕ) :
    (shiftOp F ^ (i + 1)) (deltaSeq F i) = 0 :=
  shiftOp_pow_of_lt_deltaSeq (Nat.lt_succ_self i)

/-- The Kronecker delta sequences $\pmb{0}_i$ are linearly independent over any field $F$. -/
theorem linearIndependent_deltaSeq (F : Type*) [Field F] :
    LinearIndependent F (deltaSeq F) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h := congr_fun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, deltaSeq_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji.symm]) (fun hni ↦ (hni hi).elim)] at h
  simpa using h

/-- For any nonzero $a \in F^\times$, the sequences $(\Lambda_i \pmb{a})_{i \in \mathbb{N}}$ are
linearly independent over $F$ in every characteristic. -/
theorem linearIndependent_binomSeq_mul_geomSeq (F : Type*) [Field F] (a : Fˣ) :
    LinearIndependent F (fun i : ℕ ↦ binomSeq F i * geomSeq (a : F)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀, hci₀⟩ := hne
  let t : Finset ℕ := s.filter (fun i ↦ c i ≠ 0)
  have ht : t.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hci₀⟩⟩
  let m : ℕ := t.max' ht
  have hm : m ∈ t := Finset.max'_mem t ht
  have hsum_t : ∑ i ∈ t, c i • (binomSeq F i * geomSeq (a : F)) = 0 := by
    rw [← hc]
    refine Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ ?_
    have : c i = 0 := by by_contra hci; exact hni (Finset.mem_filter.mpr ⟨hi, hci⟩)
    simp [this]
  let T : Module.End F (ℕ → F) := shiftOp F - (a : F) • (1 : Module.End F (ℕ → F))
  have hTm : ∑ i ∈ t, (T ^ m) (c i • (binomSeq F i * geomSeq (a : F))) = 0 := by
    rw [← map_sum, hsum_t, map_zero]
  rw [Finset.sum_eq_single m] at hTm
  · rw [map_smul, shiftOp_sub_smul_pow_binomSeq_mul_geomSeq, smul_smul] at hTm
    have h0 := congr_fun hTm 0
    simp only [Pi.smul_apply, geomSeq_apply, pow_zero, smul_eq_mul, mul_one, Pi.zero_apply] at h0
    exact (Finset.mem_filter.mp hm).2 ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero m a.ne_zero))
  · intro i hi him
    rw [map_smul, shiftOp_sub_smul_pow_of_lt_binomSeq_mul_geomSeq (a : F)
      (lt_of_le_of_ne (Finset.le_max' t i hi) him), smul_zero]
  · exact fun hnm ↦ (hnm hm).elim

private lemma iSupIndep_linearIndependent_sigma {R ι M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {ℳ : ι → Submodule R M} {η : ι → Type*} {v : ∀ i, η i → M}
    (hℳ : iSupIndep ℳ) (hv : ∀ i k, v i k ∈ ℳ i) (hli : ∀ i, LinearIndependent R (v i)) :
    LinearIndependent R (fun p : Σ i, η i ↦ v p.1 p.2) := by
  classical
  let w : ∀ i, η i → ℳ i := fun i k ↦ ⟨v i k, hv i k⟩
  have hcoe : (fun p : Σ i, η i ↦ v p.1 p.2) =
      DirectSum.coeLinearMap ℳ ∘
        fun p : Σ i, η i ↦ DirectSum.lof R ι (fun i ↦ ℳ i) p.1 (w p.1 p.2) :=
    funext fun p ↦ (DirectSum.coeLinearMap_lof ℳ p.1 (w p.1 p.2)).symm
  rw [hcoe, (DirectSum.coeLinearMap ℳ).linearIndependent_iff_of_injOn
    hℳ.dfinsupp_lsum_injective.injOn, linearIndependent_iff']
  intro s c hc ⟨i, k⟩ hik
  have hwi : LinearIndependent R (w i) :=
    ((ℳ i).subtype.linearIndependent_iff_of_injOn Subtype.val_injective.injOn).mp (hli i)
  have hcomp : ∑ p ∈ s, (DirectSum.component R ι (fun j ↦ ℳ j) i)
      (c p • DirectSum.lof R ι (fun j ↦ ℳ j) p.1 (w p.1 p.2)) = 0 := by
    rw [← map_sum, hc, map_zero]
  let si : Finset (η i) := s.preimage (Sigma.mk i) (fun _ _ _ _ h ↦ by cases h; rfl)
  have hsum : ∑ x ∈ si, c ⟨i, x⟩ • w i x = 0 := by
    rw [← hcomp, ← Finset.sum_subset (Finset.filter_subset (fun p ↦ p.1 = i) s) fun p hp hnp ↦ by
      have hne : p.1 ≠ i := fun h ↦ hnp (Finset.mem_filter.mpr ⟨hp, h⟩)
      simp [map_smul, DirectSum.component.of, hne]]
    refine Finset.sum_nbij (Sigma.mk i)
      (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hx, rfl⟩)
      (fun _ _ _ _ h ↦ by cases h; rfl) (fun p hp ↦ ?_) (fun _ _ ↦ by simp [map_smul])
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    rcases p with ⟨j, x⟩; dsimp at hp2; subst hp2
    exact ⟨x, Finset.mem_coe.mpr (Finset.mem_preimage.mpr hp1), rfl⟩
  exact (linearIndependent_iff'.mp hwi) si (fun x ↦ c ⟨i, x⟩) hsum k (Finset.mem_preimage.mpr hik)

/-- The combined family $\mathcal{S}^\circ \sqcup \{\Lambda_i \pmb{\lambda}\}_{i, \lambda}$ is
linearly independent over any field $F$ (valid in every characteristic). -/
theorem linearIndependent_deltaSeq_sum_geomBinom (F : Type*) [Field F] :
    LinearIndependent F (Sum.elim (deltaSeq F) (geomBinomBasisFun F)) := by
  classical
  let v : ∀ _ : F, ℕ → (ℕ → F) := fun μ i ↦
    if μ = 0 then deltaSeq F i else binomSeq F i * geomSeq μ
  have hv_mem : ∀ μ i, v μ i ∈ (shiftOp F).maxGenEigenspace μ := fun μ i ↦ by
    rw [Module.End.mem_maxGenEigenspace]
    by_cases hμ : μ = 0
    · subst hμ; exact ⟨i + 1, by simpa [v] using shiftOp_pow_succ_deltaSeq (F := F) i⟩
    · exact ⟨i + 1, by simp only [v, hμ, ↓reduceIte]
                       exact shiftOp_sub_smul_pow_of_lt_binomSeq_mul_geomSeq μ (Nat.lt_succ_self i)⟩
  have hv_li : ∀ μ : F, LinearIndependent F (v μ) := fun μ ↦ by
    by_cases hμ : μ = 0
    · subst hμ; simpa [v] using linearIndependent_deltaSeq F
    · convert linearIndependent_binomSeq_mul_geomSeq F (Units.mk0 μ hμ) using 1
      ext i k; simp [v, hμ]
  have hsigma := iSupIndep_linearIndependent_sigma
    (Module.End.independent_maxGenEigenspace (shiftOp F)) hv_mem hv_li
  let e : ℕ ⊕ ℕ × Fˣ → Σ _ : F, ℕ := Sum.elim (fun i ↦ ⟨0, i⟩) (fun p ↦ ⟨(p.2 : F), p.1⟩)
  have he_inj : Function.Injective e := by
    rintro (i₁ | ⟨i₁, a₁⟩) (i₂ | ⟨i₂, a₂⟩) h
    · simp only [e, Sum.elim_inl, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h; rw [h]
    · exact (a₂.ne_zero (Sigma.mk.inj_iff.mp h).1.symm).elim
    · exact (a₁.ne_zero (Sigma.mk.inj_iff.mp h).1).elim
    · simp only [e, Sum.elim_inr, Sigma.mk.inj_iff] at h
      have ha : a₁ = a₂ := Units.ext h.1; subst ha; simp only [heq_eq_eq] at h; rw [h.2]
  convert hsigma.comp e he_inj using 1
  funext x
  rcases x with i | ⟨i, a⟩
  · simp [e, v]
  · simp [e, v, a.ne_zero, geomBinomBasisFun_def]

/-- The product family $(\Lambda_i \pmb{\lambda})_{(i, \lambda) \in \mathbb{N} \times F^\times}$
is linearly independent over any field $F$. -/
theorem linearIndependent_geomBinomBasisFun (F : Type*) [Field F] :
    LinearIndependent F (geomBinomBasisFun F) :=
  (linearIndependent_deltaSeq_sum_geomBinom F).comp Sum.inr Sum.inr_injective

/-- The nonzero geometric sequences $(\pmb{\lambda})_{\lambda \in F^\times}$ are linearly
independent over any field $F$. -/
theorem linearIndependent_geomSeq (F : Type*) [Field F] :
    LinearIndependent F (fun a : Fˣ ↦ geomSeq (a : F)) := by
  convert (linearIndependent_geomBinomBasisFun F).comp (fun a : Fˣ ↦ ((0 : ℕ), a))
    (fun _ _ h ↦ (Prod.mk.inj h).2) using 1
  ext a k; simp

/-- The binomial sequences $(\Lambda_i)_{i \in \mathbb{N}}$ are linearly independent over any
field $F$. -/
theorem linearIndependent_binomSeq (F : Type*) [Field F] :
    LinearIndependent F (binomSeq F) := by
  convert (linearIndependent_geomBinomBasisFun F).comp (fun i : ℕ ↦ (i, (1 : Fˣ)))
    (fun _ _ h ↦ (Prod.mk.inj h).1) using 1
  ext i k; simp

/-- Products of Kronecker delta sequences: $\pmb{0}_i \pmb{0}_j = \delta_{ij} \pmb{0}_i$. -/
theorem deltaSeq_mul_deltaSeq (F : Type*) [Semiring F] (i j : ℕ) :
    deltaSeq F i * deltaSeq F j = if i = j then deltaSeq F i else 0 := by
  ext k
  by_cases hij : i = j
  · subst hij; by_cases hki : k = i <;> simp [hki]
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki, hij]

/-- Product of a Kronecker delta sequence and a geometric sequence:
$\pmb{0}_i \pmb{a} = a^i \pmb{0}_i$. -/
theorem deltaSeq_mul_geomSeq (F : Type*) [CommSemiring F] (i : ℕ) (a : F) :
    deltaSeq F i * geomSeq a = a ^ i • deltaSeq F i := by
  ext k; by_cases hki : k = i
  · subst hki; simp
  · simp [hki]

/-- The subalgebra $F_{\mathcal{S}^*}$ has underlying vector space $F_{\mathcal{S}^*}$. -/
theorem geomSubalgebra_toSubmodule_eq (F : Type*) [Field F] :
    (geomSubalgebra F).toSubmodule = geomSubspace F := by
  rw [geomSubalgebra_def, geomSubspace_def]
  refine adjoin_toSubmodule_eq_span
    (Submodule.subset_span (mem_nonzeroGeomSet_iff.mpr ⟨1, one_ne_zero, geomSeq_one⟩))
    fun x hx y hy ↦ ?_
  obtain ⟨a, ha, rfl⟩ := mem_nonzeroGeomSet_iff.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_nonzeroGeomSet_iff.mp hy
  rw [← geomSeq_mul]
  exact Submodule.subset_span (mem_nonzeroGeomSet_iff.mpr ⟨a * b, mul_ne_zero ha hb, rfl⟩)

/-- The non-unital subalgebra $F_{\mathcal{S}^\circ}$ has underlying vector space
$F_{\mathcal{S}^\circ}$. -/
theorem nonGeomNonUnitalSubalgebra_toSubmodule_eq (F : Type*) [CommSemiring F] :
    (nonGeomNonUnitalSubalgebra F).toSubmodule = nonGeomSubspace F := by
  rw [nonGeomNonUnitalSubalgebra_def, nonGeomSubspace_def]
  refine nonUnitalAdjoin_toSubmodule_eq_span fun x hx y hy ↦ ?_
  obtain ⟨i, rfl⟩ := mem_deltaSeqSet_iff.mp hx
  obtain ⟨j, rfl⟩ := mem_deltaSeqSet_iff.mp hy
  rw [deltaSeq_mul_deltaSeq]
  split_ifs
  · exact Submodule.subset_span (mem_deltaSeqSet_iff.mpr ⟨i, rfl⟩)
  · exact Submodule.zero_mem _

/-- $F_{\mathcal{S}} = F_{\mathcal{S}^\circ} + F_{\mathcal{S}^*}$ as submodules of
$\mathcal{C}_F$. -/
theorem nonGeomSubspace_sup_geomSubspace (F : Type*) [CommSemiring F] :
    nonGeomSubspace F ⊔ geomSubspace F = totalBaseSubspace F := by
  rw [nonGeomSubspace_def, geomSubspace_def, totalBaseSubspace_def, ← Submodule.span_union]
  congr 1; ext s; simp [mem_basisSeqSet_iff, or_comm]

/-- $F_{\mathcal{S}^\circ}$ and $F_{\mathcal{S}^*}$ have trivial intersection. -/
theorem disjoint_nonGeomSubspace_geomSubspace (F : Type*) [Field F] :
    Disjoint (nonGeomSubspace F) (geomSubspace F) := by
  refine ((linearIndependent_deltaSeq_sum_geomBinom F).disjoint_span_image
    (s := Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ × Fˣ))
    (t := Set.range (fun a : Fˣ ↦ Sum.inr ((0 : ℕ), a)))
    (Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ by cases h1.trans h2.symm)).mono ?_ ?_
  · rw [nonGeomSubspace_def]; refine Submodule.span_mono fun s hs ↦ ?_
    obtain ⟨i, rfl⟩ := mem_deltaSeqSet_iff.mp hs; exact ⟨Sum.inl i, ⟨i, rfl⟩, rfl⟩
  · rw [geomSubspace_def]; refine Submodule.span_mono fun s hs ↦ ?_
    obtain ⟨a, ha, rfl⟩ := mem_nonzeroGeomSet_iff.mp hs
    exact ⟨Sum.inr (0, Units.mk0 a ha), ⟨Units.mk0 a ha, rfl⟩, by simp [geomBinomBasisFun_def]⟩

/-- Inside $F_{\mathcal{S}}$, the subspaces $F_{\mathcal{S}^\circ}$ and $F_{\mathcal{S}^*}$ are
complementary: $F_{\mathcal{S}} = F_{\mathcal{S}^\circ} \oplus F_{\mathcal{S}^*}$. -/
theorem isCompl_nonGeomSubspace_geomSubspace (F : Type*) [Field F] :
    IsCompl ((nonGeomSubspace F).comap (totalBaseSubspace F).subtype)
      ((geomSubspace F).comap (totalBaseSubspace F).subtype) :=
  isCompl_comap_sup (disjoint_nonGeomSubspace_geomSubspace F) (nonGeomSubspace_sup_geomSubspace F)

/-- The subalgebra $F_{\mathcal{S}}$ has underlying vector space $F_{\mathcal{S}}$. -/
theorem totalBaseSubalgebra_toSubmodule_eq (F : Type*) [Field F] :
    (totalBaseSubalgebra F).toSubmodule = totalBaseSubspace F := by
  rw [totalBaseSubalgebra_def, totalBaseSubspace_def]
  refine adjoin_toSubmodule_eq_span (Submodule.subset_span (mem_basisSeqSet_iff.mpr
    (Or.inl (mem_nonzeroGeomSet_iff.mpr ⟨1, one_ne_zero, geomSeq_one⟩)))) fun x hx y hy ↦ ?_
  rcases mem_basisSeqSet_iff.mp hx with hx' | hx'
  · obtain ⟨a, ha, rfl⟩ := mem_nonzeroGeomSet_iff.mp hx'
    rcases mem_basisSeqSet_iff.mp hy with hy' | hy'
    · obtain ⟨b, hb, rfl⟩ := mem_nonzeroGeomSet_iff.mp hy'
      rw [← geomSeq_mul]
      exact Submodule.subset_span (mem_basisSeqSet_iff.mpr
        (Or.inl (mem_nonzeroGeomSet_iff.mpr ⟨a * b, mul_ne_zero ha hb, rfl⟩)))
    · obtain ⟨j, rfl⟩ := mem_deltaSeqSet_iff.mp hy'
      rw [mul_comm, deltaSeq_mul_geomSeq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (mem_basisSeqSet_iff.mpr (Or.inr (mem_deltaSeqSet_iff.mpr ⟨j, rfl⟩))))
  · obtain ⟨i, rfl⟩ := mem_deltaSeqSet_iff.mp hx'
    rcases mem_basisSeqSet_iff.mp hy with hy' | hy'
    · obtain ⟨b, _, rfl⟩ := mem_nonzeroGeomSet_iff.mp hy'
      rw [deltaSeq_mul_geomSeq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (mem_basisSeqSet_iff.mpr (Or.inr (mem_deltaSeqSet_iff.mpr ⟨i, rfl⟩))))
    · obtain ⟨j, rfl⟩ := mem_deltaSeqSet_iff.mp hy'
      rw [deltaSeq_mul_deltaSeq]
      split_ifs
      · exact Submodule.subset_span
          (mem_basisSeqSet_iff.mpr (Or.inr (mem_deltaSeqSet_iff.mpr ⟨i, rfl⟩)))
      · exact Submodule.zero_mem _

end ShiftOperator

/-! ### Combinatorial identities: Riordan's product formula and Vandermonde inversion -/

section CombinatorialIdentities

/-- Riordan's product formula for generalized binomial coefficients $\binom{k}{i}\binom{k}{j}$
over all $k \in \mathbb{Z}$ (positive, zero, and negative), indexed over $i \le m \le i + j$ with
the non-truncated upper index $i + j - m$. -/
theorem int_choose_mul_choose (k : ℤ) (i j : ℕ) :
    Ring.choose k i * Ring.choose k j =
      ∑ m ∈ Finset.Icc i (i + j),
        (Nat.choose m i * Nat.choose i (i + j - m) : ℤ) * Ring.choose k m := by
  have hk : k = (k - (i : ℤ)) + (i : ℤ) := by ring
  conv_lhs => arg 2; rw [hk]
  rw [Ring.add_choose_eq j (Commute.all _ _), Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Ring.choose k i * (Ring.choose (k - (i : ℤ)) a * Ring.choose (i : ℤ) b))]
  refine Finset.sum_nbij (fun r ↦ i + r)
    (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by dsimp at h; omega)
    (fun m hm ↦ by
      have hm' := Finset.mem_Icc.mp (Finset.mem_coe.mp hm)
      exact ⟨m - i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
    (fun r hr ↦ ?_)
  rw [Finset.mem_range] at hr
  have hsub : i + j - (i + r) = j - r := by omega
  have hsmul := Ring.choose_smul_choose k (Nat.le_add_right i r)
  rw [Nat.add_sub_cancel_left] at hsmul
  rw [hsub, ← mul_assoc, ← hsmul, Ring.choose_natCast, nsmul_eq_mul]; ring

/-- Riordan's product formula indexed over $\max(i, j) \le m \le i + j$, where $m - j \ge 0$
avoids natural-number truncation and $\binom{i}{m - j} = \binom{i}{i + j - m}$. -/
theorem int_choose_mul_choose_Icc_max (k : ℤ) (i j : ℕ) :
    Ring.choose k i * Ring.choose k j =
      ∑ m ∈ Finset.Icc (max i j) (i + j),
        (Nat.choose m i * Nat.choose i (m - j) : ℤ) * Ring.choose k m := by
  rw [int_choose_mul_choose]
  have hsub : Finset.Icc (max i j) (i + j) ⊆ Finset.Icc i (i + j) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm ⊢; exact ⟨le_trans (le_max_left i j) hm.1, hm.2⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hjm : j ≤ m := le_trans (le_max_right i j) hm.1
    have hsymm : i - (m - j) = i + j - m := by omega
    rw [← hsymm, Nat.choose_symm (by omega)]
  · intro m hm hnm
    rw [Finset.mem_Icc] at hm hnm
    simp [Nat.choose_eq_zero_of_lt (show i < i + j - m by omega)]

/-- Product of two binomial sequences $\Lambda_i \Lambda_j$ as a linear combination of
$(\Lambda_m)_{i \le m \le i + j}$. -/
theorem binomSeq_mul_binomSeq (F : Type*) [CommRing F] (i j : ℕ) :
    binomSeq F i * binomSeq F j =
      ∑ m ∈ Finset.Icc i (i + j),
        ((Nat.choose m i * Nat.choose i (i + j - m) : ℕ) : F) • binomSeq F m := by
  ext k
  have h := congr_arg (Int.castRingHom F) (int_choose_mul_choose (k : ℤ) i j)
  simp only [map_mul, map_sum, Ring.choose_natCast, eq_intCast, Int.cast_natCast, Pi.mul_apply,
    Finset.sum_apply, Pi.smul_apply, binomSeq_apply, smul_eq_mul, Nat.cast_mul] at h ⊢
  exact h

/-- Product of two dual binomial sequences $\widetilde{\Lambda}_i \widetilde{\Lambda}_j$ with the
exact same structure constants as $\Lambda_i \Lambda_j$. -/
theorem dualBinomSeq_mul_dualBinomSeq (F : Type*) [CommRing F] (i j : ℕ) :
    dualBinomSeq F i * dualBinomSeq F j =
      ∑ m ∈ Finset.Icc i (i + j),
        ((Nat.choose m i * Nat.choose i (i + j - m) : ℕ) : F) • dualBinomSeq F m := by
  ext k
  have h := congr_arg (Int.castRingHom F) (int_choose_mul_choose (-(k : ℤ)) i j)
  simp only [map_mul, map_sum, eq_intCast, Int.cast_natCast, Pi.mul_apply, Finset.sum_apply,
    Pi.smul_apply, dualBinomSeq_apply, smul_eq_mul, Nat.cast_mul] at h ⊢
  exact h

private lemma int_choose_neg_eq_sum (r : ℤ) {i : ℕ} (hi : 1 ≤ i) :
    Ring.choose (-r) i =
      ∑ j ∈ Finset.Icc 1 i,
        ((-1 : ℤ) ^ i * (Nat.choose (i - 1) (i - j) : ℤ)) * Ring.choose r j := by
  rw [Ring.choose_neg]
  have harg : r + (i : ℤ) - 1 = r + ((i - 1 : ℕ) : ℤ) := by
    have := Int.ofNat_sub hi; omega
  rw [harg, Ring.add_choose_eq i (Commute.all _ _),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Ring.choose r a * Ring.choose ((i - 1 : ℕ) : ℤ) b)]
  have hneg : ∀ (n : ℕ) (x : ℤ), Int.negOnePow n • x = (-1 : ℤ) ^ n * x := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.smul_def, Units.val_neg,
        neg_smul, ← Units.smul_def, ih, pow_succ]; ring
  rw [hneg, Finset.mul_sum]
  have hsub : Finset.Icc 1 i ⊆ Finset.range (i + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j _ ↦ by rw [Ring.choose_natCast]; ring
  · intro j hj hnj
    rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [Ring.choose_natCast, Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Vandermonde expansion of $\widetilde{\Lambda}_i$ in terms of $\Lambda_1, \dots, \Lambda_i$
for $i \ge 1$. -/
theorem dualBinomSeq_eq_sum_binomSeq (F : Type*) [CommRing F] {i : ℕ} (hi : 1 ≤ i) :
    dualBinomSeq F i =
      ∑ j ∈ Finset.Icc 1 i,
        ((-1 : F) ^ i * (Nat.choose (i - 1) (i - j) : F)) • binomSeq F j := by
  ext k
  have h := congr_arg (Int.castRingHom F) (int_choose_neg_eq_sum (k : ℤ) hi)
  simp only [map_sum, map_mul, map_pow, Ring.choose_natCast, eq_intCast, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, Finset.sum_apply, Pi.smul_apply, dualBinomSeq_apply,
    binomSeq_apply, smul_eq_mul] at h ⊢
  exact h

/-- Inverse Vandermonde expansion of $\Lambda_i$ in terms of
$\widetilde{\Lambda}_1, \dots, \widetilde{\Lambda}_i$ for $i \ge 1$. -/
theorem binomSeq_eq_sum_dualBinomSeq (F : Type*) [CommRing F] {i : ℕ} (hi : 1 ≤ i) :
    binomSeq F i =
      ∑ j ∈ Finset.Icc 1 i,
        ((-1 : F) ^ i * (Nat.choose (i - 1) (i - j) : F)) • dualBinomSeq F j := by
  ext k
  have h := congr_arg (Int.castRingHom F) (int_choose_neg_eq_sum (-(k : ℤ)) hi)
  rw [neg_neg, Ring.choose_natCast] at h
  simp only [map_sum, map_mul, map_pow, eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    Finset.sum_apply, Pi.smul_apply, dualBinomSeq_apply, binomSeq_apply, smul_eq_mul] at h ⊢
  exact h

end CombinatorialIdentities

/-! ### Section 2: Structure of $F\langle\mathcal{T}\rangle$, linear disjointness, and
$F_{\mathcal{S}}[\mathcal{T}]$ -/

section Proposition21

variable {F : Type*}

/-- The subalgebra $F\langle\mathcal{T}\rangle$ has underlying submodule equal to the span of
$\mathcal{T}$. -/
theorem binomSubalgebra_toSubmodule_eq (F : Type*) [CommRing F] :
    (binomSubalgebra F).toSubmodule = binomSubspace F := by
  rw [binomSubalgebra_def, binomSubspace_def]
  refine adjoin_toSubmodule_eq_span
    (Submodule.subset_span (mem_binomSeqSet_iff.mpr ⟨0, binomSeq_zero⟩)) fun x hx y hy ↦ ?_
  obtain ⟨i, rfl⟩ := mem_binomSeqSet_iff.mp hx
  obtain ⟨j, rfl⟩ := mem_binomSeqSet_iff.mp hy
  rw [binomSeq_mul_binomSeq]
  exact Submodule.sum_mem _ fun m _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_binomSeqSet_iff.mpr ⟨m, rfl⟩))

/-- Every binomial sequence $\Lambda_i$ belongs to $F\langle\mathcal{T}\rangle$. -/
theorem binomSeq_mem_binomSubalgebra (F : Type*) [CommSemiring F] (i : ℕ) :
    binomSeq F i ∈ binomSubalgebra F :=
  binomSubalgebra_def F ▸ Algebra.subset_adjoin (mem_binomSeqSet_iff.mpr ⟨i, rfl⟩)

/-- Every dual binomial sequence $\widetilde{\Lambda}_i$ belongs to $F\langle\mathcal{T}\rangle$. -/
theorem dualBinomSeq_mem_binomSubalgebra (F : Type*) [CommRing F] (i : ℕ) :
    dualBinomSeq F i ∈ binomSubalgebra F := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [dualBinomSeq_zero]; exact one_mem _
  · rw [dualBinomSeq_eq_sum_binomSeq F hi]
    exact sum_mem fun j _ ↦ Subalgebra.smul_mem _ (binomSeq_mem_binomSubalgebra F j) _

/-- The basis $\mathcal{T} = (\Lambda_i)_{i \in \mathbb{N}}$ of $F\langle\mathcal{T}\rangle$. -/
noncomputable def binomBasis (F : Type*) [Field F] :
    Module.Basis ℕ F (binomSubalgebra F) :=
  (Module.Basis.span (linearIndependent_binomSeq F)).map <|
    LinearEquiv.ofEq _ (binomSubalgebra F).toSubmodule <| by
      rw [binomSubalgebra_toSubmodule_eq, binomSubspace_def]
      congr 1; ext s; simp [mem_binomSeqSet_iff]

@[simp]
theorem binomBasis_apply (F : Type*) [Field F] (i : ℕ) :
    (binomBasis F i : ℕ → F) = binomSeq F i := by
  simp only [binomBasis, Module.Basis.map_apply, Module.Basis.span_apply]; rfl

private noncomputable def chiLinearMap (F : Type*) [Field F] :
    binomSubalgebra F →ₗ[F] binomSubalgebra F :=
  (binomBasis F).constr F fun i ↦ ⟨dualBinomSeq F i, dualBinomSeq_mem_binomSubalgebra F i⟩

private lemma chiLinearMap_binomBasis (F : Type*) [Field F] (i : ℕ) :
    (chiLinearMap F (binomBasis F i) : ℕ → F) = dualBinomSeq F i := by simp [chiLinearMap]

private lemma binomSubalgebra_val_sum {F ι : Type*} [CommSemiring F] (s : Finset ι)
    (g : ι → binomSubalgebra F) :
    ((∑ i ∈ s, g i : binomSubalgebra F) : ℕ → F) = ∑ i ∈ s, (g i : ℕ → F) :=
  map_sum (binomSubalgebra F).val g s

/-- The involutory $F$-algebra automorphism $\chi$ of $F\langle\mathcal{T}\rangle$ mapping
$\Lambda_i \mapsto \widetilde{\Lambda}_i$. -/
noncomputable def chiAlgEquiv (F : Type*) [Field F] :
    binomSubalgebra F ≃ₐ[F] binomSubalgebra F := by
  have hf_inv : ∀ x : binomSubalgebra F, chiLinearMap F (chiLinearMap F x) = x := fun x ↦ by
    have hcomp : (chiLinearMap F).comp (chiLinearMap F) = LinearMap.id := by
      refine (binomBasis F).ext fun i ↦ Subtype.ext ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h0 : chiLinearMap F (binomBasis F 0) = binomBasis F 0 := Subtype.ext
          (by rw [chiLinearMap_binomBasis, binomBasis_apply, dualBinomSeq_zero, binomSeq_zero])
        simp [h0]
      · have hexp : chiLinearMap F (binomBasis F i) =
            ∑ j ∈ Finset.Icc 1 i,
              ((-1 : F) ^ i * (Nat.choose (i - 1) (i - j) : F)) • binomBasis F j := Subtype.ext
          (by rw [chiLinearMap_binomBasis, dualBinomSeq_eq_sum_binomSeq F hi,
                  binomSubalgebra_val_sum]; simp)
        rw [LinearMap.comp_apply, hexp, map_sum, LinearMap.id_apply, binomBasis_apply,
          binomSubalgebra_val_sum, Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul, SetLike.val_smul, chiLinearMap_binomBasis]]
        exact (binomSeq_eq_sum_dualBinomSeq F hi).symm
    exact LinearMap.congr_fun hcomp x
  have hf_one : chiLinearMap F 1 = 1 := by
    have h1 : (1 : binomSubalgebra F) = binomBasis F 0 := Subtype.ext (by simp)
    rw [h1]
    exact Subtype.ext
      (by rw [chiLinearMap_binomBasis, dualBinomSeq_zero, binomBasis_apply, binomSeq_zero])
  have hf_mul : ∀ x y : binomSubalgebra F,
      chiLinearMap F (x * y) = chiLinearMap F x * chiLinearMap F y := by
    have hbasis : ∀ i j : ℕ, chiLinearMap F (binomBasis F i * binomBasis F j) =
        chiLinearMap F (binomBasis F i) * chiLinearMap F (binomBasis F j) := fun i j ↦ by
      have hprod : binomBasis F i * binomBasis F j =
          ∑ m ∈ Finset.Icc i (i + j),
            ((Nat.choose m i * Nat.choose i (i + j - m) : ℕ) : F) • binomBasis F m :=
        Subtype.ext (by rw [binomSubalgebra_val_sum]; simpa using binomSeq_mul_binomSeq F i j)
      rw [hprod, map_sum]
      apply Subtype.ext
      rw [binomSubalgebra_val_sum, Subalgebra.coe_mul, chiLinearMap_binomBasis,
        chiLinearMap_binomBasis, Finset.sum_congr rfl fun m _ ↦ by
          rw [map_smul, SetLike.val_smul, chiLinearMap_binomBasis]]
      exact (dualBinomSeq_mul_dualBinomSeq F i j).symm
    intro x y
    have h1 : ∀ j : ℕ, chiLinearMap F (x * binomBasis F j) =
        chiLinearMap F x * chiLinearMap F (binomBasis F j) := fun j ↦
      LinearMap.congr_fun ((binomBasis F).ext
        (f₁ := chiLinearMap F ∘ₗ LinearMap.mulRight F (binomBasis F j))
        (f₂ := LinearMap.mulRight F (chiLinearMap F (binomBasis F j)) ∘ₗ chiLinearMap F)
        fun i ↦ hbasis i j) x
    exact LinearMap.congr_fun ((binomBasis F).ext
      (f₁ := chiLinearMap F ∘ₗ LinearMap.mulLeft F x)
      (f₂ := LinearMap.mulLeft F (chiLinearMap F x) ∘ₗ chiLinearMap F) h1) y
  exact
    { toFun := chiLinearMap F, invFun := chiLinearMap F, left_inv := hf_inv, right_inv := hf_inv,
      map_mul' := hf_mul, map_add' := (chiLinearMap F).map_add,
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hf_one, ← Algebra.algebraMap_eq_smul_one] }

@[simp]
theorem chiAlgEquiv_binomSeq (F : Type*) [Field F] (i : ℕ) :
    (chiAlgEquiv F (binomBasis F i) : ℕ → F) = dualBinomSeq F i :=
  chiLinearMap_binomBasis F i

/-- The algebra automorphism $\chi$ is an involution ($\chi \circ \chi = \mathrm{id}$). -/
theorem chiAlgEquiv_involutive (F : Type*) [Field F] :
    Function.Involutive (chiAlgEquiv F) := fun x ↦ (chiAlgEquiv F).left_inv x

/-- The dual binomial basis $\widetilde{\mathcal{T}} = (\widetilde{\Lambda}_i)_{i \in \mathbb{N}}$
of $F\langle\mathcal{T}\rangle$. -/
noncomputable def dualBinomBasis (F : Type*) [Field F] :
    Module.Basis ℕ F (binomSubalgebra F) :=
  (binomBasis F).map (chiAlgEquiv F).toLinearEquiv

@[simp]
theorem dualBinomBasis_apply (F : Type*) [Field F] (i : ℕ) :
    (dualBinomBasis F i : ℕ → F) = dualBinomSeq F i := by simp [dualBinomBasis]

@[simp]
theorem chiAlgEquiv_dualBinomSeq (F : Type*) [Field F] (i : ℕ) :
    (chiAlgEquiv F (dualBinomBasis F i) : ℕ → F) = binomSeq F i := by
  have h : dualBinomBasis F i = chiAlgEquiv F (binomBasis F i) := by simp [dualBinomBasis]
  rw [h, chiAlgEquiv_involutive F (binomBasis F i), binomBasis_apply]

/-- Every nonzero geometric sequence $\pmb{a}$ belongs to $F_{\mathcal{S}^*}$. -/
theorem geomSeq_mem_geomSubalgebra (F : Type*) [CommSemiring F] [Nontrivial F] (a : Fˣ) :
    geomSeq (a : F) ∈ geomSubalgebra F :=
  geomSubalgebra_def F ▸ Algebra.subset_adjoin (mem_nonzeroGeomSet_iff.mpr ⟨a, a.ne_zero, rfl⟩)

/-- The basis $\mathcal{S}^* = (\pmb{\lambda})_{\lambda \in F^\times}$ of $F_{\mathcal{S}^*}$. -/
noncomputable def geomSubalgebra_basis (F : Type*) [Field F] :
    Module.Basis Fˣ F (geomSubalgebra F) :=
  (Module.Basis.span (linearIndependent_geomSeq F)).map <|
    LinearEquiv.ofEq _ (geomSubalgebra F).toSubmodule <| by
      rw [geomSubalgebra_toSubmodule_eq, geomSubspace_def]
      congr 1; ext s
      exact ⟨fun ⟨a, ha⟩ ↦ mem_nonzeroGeomSet_iff.mpr ⟨a, a.ne_zero, ha⟩,
        fun hs ↦ let ⟨a, ha, h⟩ := mem_nonzeroGeomSet_iff.mp hs; ⟨Units.mk0 a ha, h⟩⟩

@[simp]
theorem geomSubalgebra_basis_apply (F : Type*) [Field F] (a : Fˣ) :
    (geomSubalgebra_basis F a : ℕ → F) = geomSeq (a : F) := by
  simp only [geomSubalgebra_basis, Module.Basis.map_apply, Module.Basis.span_apply]; rfl

/-- The basis $\mathcal{S}^\circ = (\pmb{0}_i)_{i \in \mathbb{N}}$ of $F_{\mathcal{S}^\circ}$. -/
noncomputable def nonGeomSubspace_basis (F : Type*) [Field F] :
    Module.Basis ℕ F (nonGeomSubspace F) :=
  (Module.Basis.span (linearIndependent_deltaSeq F)).map <|
    LinearEquiv.ofEq _ (nonGeomSubspace F) <| by
      rw [nonGeomSubspace_def]; congr 1; ext s; exact mem_deltaSeqSet_iff.symm

@[simp]
theorem nonGeomSubspace_basis_apply (F : Type*) [Field F] (i : ℕ) :
    (nonGeomSubspace_basis F i : ℕ → F) = deltaSeq F i := by
  simp only [nonGeomSubspace_basis, Module.Basis.map_apply, Module.Basis.span_apply]; rfl

/-- The basis $\mathcal{S} = \mathcal{S}^\circ \sqcup \mathcal{S}^*$ of $F_{\mathcal{S}}$. -/
noncomputable def totalBaseSubalgebra_basis (F : Type*) [Field F] :
    Module.Basis (ℕ ⊕ Fˣ) F (totalBaseSubalgebra F) :=
  let v : ℕ ⊕ Fˣ → ℕ → F := Sum.elim (deltaSeq F) (fun a : Fˣ ↦ geomSeq (a : F))
  have hli : LinearIndependent F v := by
    convert (linearIndependent_deltaSeq_sum_geomBinom F).comp
      (Sum.elim Sum.inl (fun a : Fˣ ↦ Sum.inr ((0 : ℕ), a)))
      (fun x y h ↦ by
        rcases x with i | a <;> rcases y with j | b
        · rw [Sum.elim_inl, Sum.elim_inl, Sum.inl.injEq] at h; rw [h]
        · cases h
        · cases h
        · rw [Sum.elim_inr, Sum.elim_inr, Sum.inr.injEq] at h
          rw [(Prod.mk.inj h).2]) using 1
    ext x k; rcases x with i | a <;> simp [v]
  (Module.Basis.span hli).map <|
    LinearEquiv.ofEq _ (totalBaseSubalgebra F).toSubmodule <| by
      rw [totalBaseSubalgebra_toSubmodule_eq, totalBaseSubspace_def]
      congr 1; ext s
      simp only [Set.mem_range, Sum.exists, mem_basisSeqSet_iff, mem_deltaSeqSet_iff,
        mem_nonzeroGeomSet_iff, v, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨a, rfl⟩)
        · exact Or.inr ⟨i, rfl⟩
        · exact Or.inl ⟨a, a.ne_zero, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
        · exact Or.inr ⟨Units.mk0 a ha, rfl⟩
        · exact Or.inl ⟨i, rfl⟩

@[simp]
theorem totalBaseSubalgebra_basis_inl (F : Type*) [Field F] (i : ℕ) :
    (totalBaseSubalgebra_basis F (Sum.inl i) : ℕ → F) = deltaSeq F i := by
  simp only [totalBaseSubalgebra_basis, Module.Basis.map_apply, Module.Basis.span_apply]; rfl

@[simp]
theorem totalBaseSubalgebra_basis_inr (F : Type*) [Field F] (a : Fˣ) :
    (totalBaseSubalgebra_basis F (Sum.inr a) : ℕ → F) = geomSeq (a : F) := by
  simp only [totalBaseSubalgebra_basis, Module.Basis.map_apply, Module.Basis.span_apply]; rfl

/-- The $F$-subalgebra $F_{\mathcal{S}^*}$ is isomorphic as an $F$-algebra to the group algebra
$F[F^\times]$ of the multiplicative group $\mathcal{S}^* \cong F^\times$ over $F$. -/
noncomputable def geomSubalgebraEquivMonoidAlgebra (F : Type*) [Field F] :
    MonoidAlgebra F Fˣ ≃ₐ[F] geomSubalgebra F :=
  let φ : Fˣ →* geomSubalgebra F :=
    { toFun := geomSubalgebra_basis F, map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [geomSeq_mul]) }
  let toAlg : MonoidAlgebra F Fˣ →ₐ[F] geomSubalgebra F :=
    MonoidAlgebra.lift F (geomSubalgebra F) Fˣ φ
  let invLin : geomSubalgebra F →ₗ[F] MonoidAlgebra F Fˣ :=
    (geomSubalgebra_basis F).constr F fun a ↦ MonoidAlgebra.single a 1
  have hsingle1 : ∀ a : Fˣ, toAlg (MonoidAlgebra.single a (1 : F)) = geomSubalgebra_basis F a :=
    fun a ↦ by dsimp [toAlg]; rw [MonoidAlgebra.lift_single, one_smul]; rfl
  { toFun := toAlg, invFun := invLin
    left_inv := fun x ↦ by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | single a c =>
        have hsingle : MonoidAlgebra.single a c = c • MonoidAlgebra.single a (1 : F) := by
          ext b; by_cases h : a = b <;> simp [h]
        rw [hsingle, map_smul, map_smul, hsingle1 a]; simp [invLin]
    right_inv := fun y ↦ LinearMap.congr_fun ((geomSubalgebra_basis F).ext
      (f₁ := toAlg.toLinearMap.comp invLin) (f₂ := LinearMap.id) fun a ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, invLin,
          Module.Basis.constr_basis, hsingle1 a]) y
    map_mul' := toAlg.map_mul, map_add' := toAlg.map_add, commutes' := toAlg.commutes }

/-- The subalgebras $F\langle\mathcal{T}\rangle$ and $F_{\mathcal{S}^*}$ are linearly disjoint
over $F$. -/
theorem linearDisjoint_binomSubalgebra_geomSubalgebra (F : Type*) [Field F] :
    (binomSubalgebra F).LinearDisjoint (geomSubalgebra F) := by
  refine Subalgebra.LinearDisjoint.of_basis_mul (binomSubalgebra F) (geomSubalgebra F)
    (binomBasis F) (geomSubalgebra_basis F) ?_
  convert linearIndependent_geomBinomBasisFun F using 1; ext p k; simp

/-- The subalgebra $F_{\mathcal{S}^*}[\mathcal{T}]$ has underlying submodule equal to
$F_{\mathcal{S}^*}[\mathcal{T}]$. -/
theorem geomBinomSubalgebra_toSubmodule_eq (F : Type*) [Field F] :
    (geomBinomSubalgebra F).toSubmodule = geomBinomSubspace F := by
  apply le_antisymm
  · have hmul : ∀ x ∈ Set.range (geomBinomBasisFun F), ∀ y ∈ Set.range (geomBinomBasisFun F),
        x * y ∈ Submodule.span F (Set.range (geomBinomBasisFun F)) := by
      rintro _ ⟨⟨i, a⟩, rfl⟩ _ ⟨⟨j, b⟩, rfl⟩
      have hprod : geomBinomBasisFun F (i, a) * geomBinomBasisFun F (j, b) =
          (binomSeq F i * binomSeq F j) * geomSeq ((a * b : Fˣ) : F) := by
        simp only [geomBinomBasisFun_def, Units.val_mul, geomSeq_mul]; ring
      rw [hprod, binomSeq_mul_binomSeq, Finset.sum_mul]
      refine Submodule.sum_mem _ fun m _ ↦ ?_; rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(m, a * b), geomBinomBasisFun_def (m, a * b)⟩)
    have h1 : (1 : ℕ → F) ∈ Submodule.span F (Set.range (geomBinomBasisFun F)) :=
      Submodule.subset_span ⟨(0, 1), by simp [geomBinomBasisFun_def]⟩
    let A : Subalgebra F (ℕ → F) :=
      { Submodule.span F (Set.range (geomBinomBasisFun F)) with
        one_mem' := h1, mul_mem' := fun hx hy ↦ span_mul_closed hmul hx hy
        algebraMap_mem' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r h1 }
    have hle : geomBinomSubalgebra F ≤ A := by
      rw [geomBinomSubalgebra_def, sup_le_iff, geomSubalgebra_def, binomSubalgebra_def,
        Algebra.adjoin_le_iff, Algebra.adjoin_le_iff]
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · obtain ⟨a, ha, rfl⟩ := mem_nonzeroGeomSet_iff.mp hs
        exact Submodule.subset_span ⟨(0, Units.mk0 a ha), by simp [geomBinomBasisFun_def]⟩
      · obtain ⟨i, rfl⟩ := mem_binomSeqSet_iff.mp hs
        exact Submodule.subset_span ⟨(i, 1), by simp [geomBinomBasisFun_def]⟩
    rw [geomBinomSubspace_def]; exact hle
  · rw [geomBinomSubspace_def, Submodule.span_le]
    rintro _ ⟨⟨i, a⟩, rfl⟩
    change geomBinomBasisFun F (i, a) ∈ geomBinomSubalgebra F
    rw [geomBinomBasisFun_def, geomBinomSubalgebra_def]
    exact mul_mem ((le_sup_right : binomSubalgebra F ≤ _) (binomSeq_mem_binomSubalgebra F i))
      ((le_sup_left : geomSubalgebra F ≤ _) (geomSeq_mem_geomSubalgebra F a))

/-- In characteristic $0$, the $F$-subalgebra generated by $\Gamma = (0, 1, 2, \dots)$ equals
$F\langle\mathcal{T}\rangle$. -/
theorem adjoin_gammaSeq_eq_binomSubalgebra (F : Type*) [Field F] [CharZero F] :
    Algebra.adjoin F ({gammaSeq F} : Set (ℕ → F)) = binomSubalgebra F := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact (show gammaSeq F = binomSeq F 1 by ext k; simp) ▸ binomSeq_mem_binomSubalgebra F 1
  · rw [binomSubalgebra_def, Algebra.adjoin_le_iff]
    intro s hs; obtain ⟨i, rfl⟩ := mem_binomSeqSet_iff.mp hs
    have hbin : binomSeq F i =
        (i.factorial : F)⁻¹ • Polynomial.aeval (gammaSeq F) (descPochhammer F i) := by
      ext k; have hfac : (i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have h1 : Polynomial.aeval (gammaSeq F) (descPochhammer F i) k =
          Polynomial.eval (k : F) (descPochhammer F i) := by
        have h2 := (Polynomial.aeval_algHom_apply
          (Pi.evalAlgHom F (fun _ : ℕ ↦ F) k) (gammaSeq F) (descPochhammer F i)).symm
        simp only [Pi.evalAlgHom_apply, gammaSeq_apply] at h2
        rw [h2, Polynomial.aeval_def]; exact Polynomial.eval₂_id
      rw [Pi.smul_apply, smul_eq_mul, h1, descPochhammer_eval_eq_descFactorial, binomSeq_apply,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hfac,
        one_mul]
    rw [hbin]; exact Subalgebra.smul_mem _ (Polynomial.aeval_mem_adjoin_singleton F (gammaSeq F)) _

/-- In characteristic $0$, $F[\Gamma]$ and $F_{\mathcal{S}^*}$ are linearly disjoint over $F$. -/
theorem linearDisjoint_adjoin_gammaSeq_geomSubalgebra (F : Type*) [Field F] [CharZero F] :
    (Algebra.adjoin F ({gammaSeq F} : Set (ℕ → F))).LinearDisjoint (geomSubalgebra F) := by
  rw [adjoin_gammaSeq_eq_binomSubalgebra]; exact linearDisjoint_binomSubalgebra_geomSubalgebra F

/-- In characteristic $0$, the sequence $\Gamma = (0, 1, 2, \dots)$ is transcendental over the
ring $F_{\mathcal{S}^*}$. -/
theorem transcendental_gammaSeq_geomSubalgebra (F : Type*) [Field F] [CharZero F] :
    Transcendental (geomSubalgebra F) (gammaSeq F) := by
  have hpow : ∀ i : ℕ, (gammaSeq F) ^ i ∈ binomSubalgebra F := fun i ↦
    pow_mem (adjoin_gammaSeq_eq_binomSubalgebra F ▸ Algebra.subset_adjoin (Set.mem_singleton _)) i
  have hli_F : LinearIndependent F (fun i : ℕ ↦
      (⟨(gammaSeq F) ^ i, hpow i⟩ : binomSubalgebra F)) := by
    rw [linearIndependent_iff']; intro s c hc
    let p : F[X] := ∑ i ∈ s, Polynomial.C (c i) * X ^ i
    have hp_zero : ∀ k : ℕ, p.eval (k : F) = 0 := fun k ↦ by
      have hk : ((binomSubalgebra F).val
          (∑ i ∈ s, c i • (⟨(gammaSeq F) ^ i, hpow i⟩ : binomSubalgebra F))) k = 0 := by
        rw [hc, map_zero]; rfl
      rw [map_sum] at hk
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Subalgebra.coe_val, Pi.pow_apply,
        gammaSeq_apply, smul_eq_mul] at hk
      change (Polynomial.evalRingHom (k : F)) p = 0
      rw [map_sum]; simpa [Polynomial.coe_evalRingHom] using hk
    have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p <|
      (Set.infinite_range_of_injective Nat.cast_injective).mono
        (by rintro _ ⟨k, rfl⟩; simp [Polynomial.IsRoot, hp_zero k])
    intro i hi; have hcoeff : (Polynomial.lcoeff F i) p = 0 := by rw [hp, map_zero]
    simpa [p, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hi]
      using hcoeff
  have hli_geom : LinearIndependent (geomSubalgebra F) (fun i : ℕ ↦ (gammaSeq F) ^ i) :=
    (linearDisjoint_binomSubalgebra_geomSubalgebra F).linearIndependent_left_of_flat_of_commute
      hli_F (fun a b ↦ mul_comm a.1 b.1)
  rw [transcendental_iff]; intro p hp
  have hsum : ∑ i ∈ p.support, p.coeff i • (gammaSeq F) ^ i = 0 := by
    have haeval : Polynomial.aeval (gammaSeq F) p =
        ∑ i ∈ p.support, p.coeff i • (gammaSeq F) ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]; rfl
    rw [← haeval, hp]
  refine AddMonoidAlgebra.ext (DFunLike.coe_injective (_root_.funext fun i ↦ ?_))
  change p.coeff i = AddMonoidAlgebra.coeff 0 i
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hi : i ∈ p.support
  · exact (linearIndependent_iff'.mp hli_geom) p.support p.coeff hsum i hi
  · exact Polynomial.notMem_support_iff.mp hi

/-- Product of a Kronecker delta sequence and a binomial sequence:
$\pmb{0}_i \Lambda_j = \binom{i}{j} \pmb{0}_i$. -/
theorem deltaSeq_mul_binomSeq (F : Type*) [CommRing F] (i j : ℕ) :
    deltaSeq F i * binomSeq F j = (Nat.choose i j : F) • deltaSeq F i := by
  ext k; by_cases hki : k = i
  · subst hki; simp
  · simp [hki]

/-- $F_{\mathcal{S}^\circ}$ and $F_{\mathcal{S}^*}[\mathcal{T}]$ have trivial intersection. -/
theorem disjoint_nonGeomSubspace_geomBinomSubspace (F : Type*) [Field F] :
    Disjoint (nonGeomSubspace F) (geomBinomSubspace F) := by
  refine ((linearIndependent_deltaSeq_sum_geomBinom F).disjoint_span_image
    (s := Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ × Fˣ))
    (t := Set.range (Sum.inr : ℕ × Fˣ → ℕ ⊕ ℕ × Fˣ))
    (Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ by cases h1.trans h2.symm)).mono ?_ ?_
  · rw [nonGeomSubspace_def]; refine Submodule.span_mono fun s hs ↦ ?_
    obtain ⟨i, rfl⟩ := mem_deltaSeqSet_iff.mp hs; exact ⟨Sum.inl i, ⟨i, rfl⟩, rfl⟩
  · rw [geomBinomSubspace_def]; refine Submodule.span_mono ?_
    rintro s ⟨p, rfl⟩; exact ⟨Sum.inr p, ⟨p, rfl⟩, rfl⟩

/-- Inside $F_{\mathcal{S}}[\mathcal{T}]$, the subspaces $F_{\mathcal{S}^\circ}$ and
$F_{\mathcal{S}^*}[\mathcal{T}]$ are complementary:
$F_{\mathcal{S}}[\mathcal{T}] = F_{\mathcal{S}^\circ} \oplus F_{\mathcal{S}^*}[\mathcal{T}]$. -/
theorem isCompl_nonGeomSubspace_geomBinomSubspace (F : Type*) [Field F] :
    IsCompl ((nonGeomSubspace F).comap (recSubspace F).subtype)
      ((geomBinomSubspace F).comap (recSubspace F).subtype) :=
  isCompl_comap_sup (disjoint_nonGeomSubspace_geomBinomSubspace F) (recSubspace_def F).symm

/-- The subalgebra $F_{\mathcal{S}}[\mathcal{T}]$ has underlying submodule equal to
$F_{\mathcal{S}^\circ} \oplus F_{\mathcal{S}^*}[\mathcal{T}]$. -/
theorem recSubalgebra_toSubmodule_eq (F : Type*) [Field F] :
    (recSubalgebra F).toSubmodule = recSubspace F := by
  apply le_antisymm
  · have hmul_nonGeom : ∀ u ∈ nonGeomSubspace F, ∀ z : ℕ → F, u * z ∈ nonGeomSubspace F := by
      intro u hu z; rw [nonGeomSubspace_def] at hu ⊢
      refine Submodule.span_induction (p := fun s _ ↦ s * z ∈ Submodule.span F _) ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
        (fun r _ _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h) hu
      intro s hs; obtain ⟨i, rfl⟩ := mem_deltaSeqSet_iff.mp hs
      have hdz : deltaSeq F i * z = z i • deltaSeq F i := by
        ext k; by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      exact hdz ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_deltaSeqSet_iff.mpr ⟨i, rfl⟩))
    have h1 : (1 : ℕ → F) ∈ recSubspace F := by
      rw [recSubspace_def, ← geomBinomSubalgebra_toSubmodule_eq]
      exact Submodule.mem_sup_right (one_mem (geomBinomSubalgebra F))
    let A : Subalgebra F (ℕ → F) :=
      { recSubspace F with
        one_mem' := h1
        mul_mem' := fun hx hy ↦ by
          rw [recSubspace_def] at hx hy ⊢
          obtain ⟨v₁, hv₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨v₂, hv₂, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hy
          have hw₁₂ : w₁ * w₂ ∈ geomBinomSubspace F := by
            rw [← geomBinomSubalgebra_toSubmodule_eq] at hw₁ hw₂ ⊢
            exact Subalgebra.mul_mem _ hw₁ hw₂
          have hexp : (v₁ + w₁) * (v₂ + w₂) = (v₁ * (v₂ + w₂) + v₂ * w₁) + w₁ * w₂ := by ring
          exact hexp ▸ Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.add_mem _ (hmul_nonGeom v₁ hv₁ _)
              (hmul_nonGeom v₂ hv₂ _)))
            (Submodule.mem_sup_right hw₁₂)
        algebraMap_mem' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r h1 }
    have hle : recSubalgebra F ≤ A := by
      rw [recSubalgebra_def, sup_le_iff, totalBaseSubalgebra_def, binomSubalgebra_def,
        Algebra.adjoin_le_iff, Algebra.adjoin_le_iff]
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · change s ∈ recSubspace F; rw [recSubspace_def]
        rcases mem_basisSeqSet_iff.mp hs with hs' | hs'
        · obtain ⟨a, ha, rfl⟩ := mem_nonzeroGeomSet_iff.mp hs'
          exact Submodule.mem_sup_right (geomBinomSubspace_def F ▸
            Submodule.subset_span ⟨(0, Units.mk0 a ha), by simp [geomBinomBasisFun_def]⟩)
        · obtain ⟨i, rfl⟩ := mem_deltaSeqSet_iff.mp hs'
          exact Submodule.mem_sup_left (nonGeomSubspace_def F ▸
            Submodule.subset_span (mem_deltaSeqSet_iff.mpr ⟨i, rfl⟩))
      · obtain ⟨i, rfl⟩ := mem_binomSeqSet_iff.mp hs
        change binomSeq F i ∈ recSubspace F; rw [recSubspace_def]
        exact Submodule.mem_sup_right (geomBinomSubspace_def F ▸
          Submodule.subset_span ⟨(i, 1), by simp [geomBinomBasisFun_def]⟩)
    exact hle
  · rw [recSubspace_def, sup_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 : nonGeomSubspace F ≤ (totalBaseSubalgebra F).toSubmodule := by
        rw [totalBaseSubalgebra_toSubmodule_eq, ← nonGeomSubspace_sup_geomSubspace]
        exact le_sup_left
      exact le_trans h1 (recSubalgebra_def F ▸ (le_sup_left : totalBaseSubalgebra F ≤ _))
    · rw [← geomBinomSubalgebra_toSubmodule_eq]
      exact (show geomBinomSubalgebra F ≤ recSubalgebra F by
        rw [geomBinomSubalgebra_def, recSubalgebra_def]
        refine sup_le_sup_right ?_ _
        rw [geomSubalgebra_def, totalBaseSubalgebra_def]
        exact Algebra.adjoin_mono fun _ h ↦ mem_basisSeqSet_iff.mpr (Or.inl h))

/-- Every sequence $u \in F_{\mathcal{S}}[\mathcal{T}]$ decomposes uniquely as $u = v + w$ with
$v \in F_{\mathcal{S}^\circ}$ and $w \in F_{\mathcal{S}^*}[\mathcal{T}]$. -/
theorem existsUnique_recSubspace_decomp (F : Type*) [Field F] {u : ℕ → F}
    (hu : u ∈ recSubspace F) :
    ∃! vw : (ℕ → F) × (ℕ → F),
      vw.1 ∈ nonGeomSubspace F ∧ vw.2 ∈ geomBinomSubspace F ∧ u = vw.1 + vw.2 := by
  obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp (recSubspace_def F ▸ hu)
  refine ⟨(v, w), ⟨hv, hw, hvw.symm⟩, fun ⟨v', w'⟩ ⟨hv', hw', hvw'⟩ ↦ ?_⟩
  have hdiff : v - v' = w' - w :=
    sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hvw.trans hvw')
  have hzero : v - v' = 0 :=
    (Submodule.disjoint_def.mp (disjoint_nonGeomSubspace_geomBinomSubspace F)) _
      (Submodule.sub_mem _ hv hv') (hdiff ▸ Submodule.sub_mem _ hw' hw)
  exact Prod.ext (sub_eq_zero.mp hzero).symm (sub_eq_zero.mp (hdiff ▸ hzero))

end Proposition21

/-! ### Linear disjointness criteria in terms of bases -/

section LinearDisjointnessCriteria

universe u v

/-- Two $F$-subalgebras $A, B \subseteq \Omega$ over a field $F$ are linearly disjoint if and only
if for every $F$-basis $\{u_i\}$ of $A$ and every $F$-basis $\{v_j\}$ of $B$, the product family
$\{u_i v_j\}_{i, j}$ is $F$-linearly independent in $\Omega$. -/
theorem linearDisjoint_iff_forall_basis_mul {F : Type u} {Ω : Type v} [Field F] [Ring Ω]
    [Algebra F Ω] (A B : Subalgebra F Ω) :
    A.LinearDisjoint B ↔
      ∀ (κ ι : Type v) (u : Module.Basis κ F A) (v : Module.Basis ι F B),
        LinearIndependent F fun p : κ × ι ↦ (u p.1 : Ω) * (v p.2 : Ω) :=
  ⟨fun h _ _ u v ↦ h.linearIndependent_mul_of_flat_left u.linearIndependent v.linearIndependent,
    fun h ↦ Subalgebra.LinearDisjoint.of_basis_mul A B (Module.Basis.ofVectorSpace F A)
      (Module.Basis.ofVectorSpace F B) (h _ _ _ _)⟩

/-- Two $F$-subalgebras $A, B \subseteq \Omega$ over a field $F$ are linearly disjoint if and only
if there exist an $F$-basis $\{u_i\}$ of $A$ and an $F$-basis $\{v_j\}$ of $B$ such that
$\{u_i v_j\}_{i, j}$ is $F$-linearly independent in $\Omega$. -/
theorem linearDisjoint_iff_exists_basis_mul {F : Type u} {Ω : Type v} [Field F] [Ring Ω]
    [Algebra F Ω] (A B : Subalgebra F Ω) :
    A.LinearDisjoint B ↔
      ∃ (κ ι : Type v) (u : Module.Basis κ F A) (v : Module.Basis ι F B),
        LinearIndependent F fun p : κ × ι ↦ (u p.1 : Ω) * (v p.2 : Ω) :=
  ⟨fun h ↦ ⟨_, _, Module.Basis.ofVectorSpace F A, Module.Basis.ofVectorSpace F B,
      h.linearIndependent_mul_of_flat_left (Module.Basis.ofVectorSpace F A).linearIndependent
        (Module.Basis.ofVectorSpace F B).linearIndependent⟩,
    fun ⟨_, _, u, v, h⟩ ↦ Subalgebra.LinearDisjoint.of_basis_mul A B u v h⟩

end LinearDisjointnessCriteria

/-! ### Canonical form projections, purely geometric sequences, and shift equivalence -/

section CanonicalFormProjections

variable {F : Type*}

/-- The linear projection sending a sequence $u \in F_{\mathcal{S}}[\mathcal{T}]$ to its
non-geometric part in $F_{\mathcal{S}^\circ}$. -/
noncomputable def seqNonGeomPart (F : Type*) [Field F] :
    recSubspace F →ₗ[F] nonGeomSubspace F :=
  (Submodule.comapSubtypeEquivOfLe
    (show nonGeomSubspace F ≤ recSubspace F by
      rw [recSubspace_def]; exact le_sup_left)).toLinearMap
    ∘ₗ Submodule.projectionOnto _ _ (isCompl_nonGeomSubspace_geomBinomSubspace F)

/-- The linear projection sending a sequence $u \in F_{\mathcal{S}}[\mathcal{T}]$ to its
geometric part in $F_{\mathcal{S}^*}[\mathcal{T}]$. -/
noncomputable def seqGeomPart (F : Type*) [Field F] :
    recSubspace F →ₗ[F] geomBinomSubspace F :=
  (Submodule.comapSubtypeEquivOfLe
    (show geomBinomSubspace F ≤ recSubspace F by
      rw [recSubspace_def]; exact le_sup_right)).toLinearMap
    ∘ₗ Submodule.projectionOnto _ _ (isCompl_nonGeomSubspace_geomBinomSubspace F).symm

/-- Every sequence in $F_{\mathcal{S}}[\mathcal{T}]$ is the sum of its non-geometric and geometric
parts. -/
theorem seqNonGeomPart_add_seqGeomPart (F : Type*) [Field F] (u : recSubspace F) :
    (seqNonGeomPart F u : ℕ → F) + (seqGeomPart F u : ℕ → F) = u :=
  congr_arg Subtype.val
    (Submodule.projection_add_projection_eq_self (isCompl_nonGeomSubspace_geomBinomSubspace F) u)

/-- Uniqueness characterization of the non-geometric part of
$u \in F_{\mathcal{S}}[\mathcal{T}]$. -/
theorem seqNonGeomPart_eq_of_decomp (F : Type*) [Field F] {u : recSubspace F} {v w : ℕ → F}
    (hv : v ∈ nonGeomSubspace F) (hw : w ∈ geomBinomSubspace F) (h : (u : ℕ → F) = v + w) :
    (seqNonGeomPart F u : ℕ → F) = v :=
  congr_arg Prod.fst <| (existsUnique_recSubspace_decomp F u.2).unique
    (y₁ := ((seqNonGeomPart F u : ℕ → F), (seqGeomPart F u : ℕ → F))) (y₂ := (v, w))
    ⟨(seqNonGeomPart F u).2, (seqGeomPart F u).2, (seqNonGeomPart_add_seqGeomPart F u).symm⟩
    ⟨hv, hw, h⟩

/-- Uniqueness characterization of the geometric part of $u \in F_{\mathcal{S}}[\mathcal{T}]$. -/
theorem seqGeomPart_eq_of_decomp (F : Type*) [Field F] {u : recSubspace F} {v w : ℕ → F}
    (hv : v ∈ nonGeomSubspace F) (hw : w ∈ geomBinomSubspace F) (h : (u : ℕ → F) = v + w) :
    (seqGeomPart F u : ℕ → F) = w :=
  congr_arg Prod.snd <| (existsUnique_recSubspace_decomp F u.2).unique
    (y₁ := ((seqNonGeomPart F u : ℕ → F), (seqGeomPart F u : ℕ → F))) (y₂ := (v, w))
    ⟨(seqNonGeomPart F u).2, (seqGeomPart F u).2, (seqNonGeomPart_add_seqGeomPart F u).symm⟩
    ⟨hv, hw, h⟩

/-- A sequence $u \in F_{\mathcal{S}}[\mathcal{T}]$ is purely geometric if and only if its
non-geometric part vanishes. -/
theorem isPurelyGeometric_iff_seqNonGeomPart_eq_zero (F : Type*) [Field F] (u : recSubspace F) :
    IsPurelyGeometric (u : ℕ → F) ↔ seqNonGeomPart F u = 0 := by
  rw [isPurelyGeometric_iff]
  refine ⟨fun hu ↦ Subtype.ext (seqNonGeomPart_eq_of_decomp F (Submodule.zero_mem _) hu
    (zero_add _).symm), fun h0 ↦ ?_⟩
  have hsum := seqNonGeomPart_add_seqGeomPart F u
  rw [h0, ZeroMemClass.coe_zero, zero_add] at hsum
  exact hsum ▸ (seqGeomPart F u).2

private lemma eq_finset_sum_deltaSeq_add {F : Type*} [Ring F] {u w : ℕ → F} {τ : ℕ}
    (h : ∀ k ≥ τ, u k = w k) :
    u = (∑ i ∈ Finset.range τ, (u i - w i) • deltaSeq F i) + w := by
  ext k; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, deltaSeq_apply, smul_eq_mul]
  by_cases hk : k < τ
  · rw [Finset.sum_eq_single k (fun _ _ hik ↦ by simp [hik.symm])
      (fun hnk ↦ (hnk (Finset.mem_range.mpr hk)).elim)]; simp
  · have hsum0 : ∑ i ∈ Finset.range τ, (u i - w i) * (if k = i then (1 : F) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hik : k ≠ i := by rw [Finset.mem_range] at hi; omega
        simp [hik]
    rw [hsum0, zero_add, h k (Nat.le_of_not_lt hk)]

private lemma finset_sum_deltaSeq_mem_nonGeom {F : Type*} [CommSemiring F] (c : ℕ → F) (τ : ℕ) :
    ∑ i ∈ Finset.range τ, c i • deltaSeq F i ∈ nonGeomSubspace F := by
  rw [nonGeomSubspace_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_deltaSeqSet_iff.mpr ⟨i, rfl⟩))

/-- If $u$ eventually agrees with a purely geometric sequence $w$, then
$u \in F_{\mathcal{S}}[\mathcal{T}]$. -/
theorem mem_recSubspace_of_eventually_eq_purelyGeometric {F : Type*} [Field F] {u w : ℕ → F}
    (hw : IsPurelyGeometric w) {τ : ℕ} (h : ∀ k ≥ τ, u k = w k) : u ∈ recSubspace F := by
  rw [eq_finset_sum_deltaSeq_add h, recSubspace_def]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (finset_sum_deltaSeq_mem_nonGeom _ τ))
    (Submodule.mem_sup_right (isPurelyGeometric_iff.mp hw))

/-- If $u$ eventually agrees with a purely geometric sequence $w$, then the geometric part of $u$
is $w$. -/
theorem seqGeomPart_of_eventually_eq_purelyGeometric {F : Type*} [Field F] {u w : ℕ → F}
    (hw : IsPurelyGeometric w) {τ : ℕ} (h : ∀ k ≥ τ, u k = w k) :
    (seqGeomPart F ⟨u, mem_recSubspace_of_eventually_eq_purelyGeometric hw h⟩ : ℕ → F) = w :=
  seqGeomPart_eq_of_decomp F (finset_sum_deltaSeq_mem_nonGeom _ τ)
    (isPurelyGeometric_iff.mp hw) (eq_finset_sum_deltaSeq_add h)

/-- If $u$ agrees with a purely geometric sequence $w$ for all $k \ge \tau$, then the non-geometric
part of $u$ is $\sum_{i=0}^{\tau - 1} (u_i - w_i) \pmb{0}_i$. -/
theorem seqNonGeomPart_of_eventually_eq_purelyGeometric {F : Type*} [Field F] {u w : ℕ → F}
    (hw : IsPurelyGeometric w) {τ : ℕ} (h : ∀ k ≥ τ, u k = w k) :
    (seqNonGeomPart F ⟨u, mem_recSubspace_of_eventually_eq_purelyGeometric hw h⟩ : ℕ → F) =
      ∑ i ∈ Finset.range τ, (u i - w i) • deltaSeq F i :=
  seqNonGeomPart_eq_of_decomp F (finset_sum_deltaSeq_mem_nonGeom _ τ)
    (isPurelyGeometric_iff.mp hw) (eq_finset_sum_deltaSeq_add h)

/-- Characterization of $F_{\mathcal{S}^\circ}$ as the sequences that vanish eventually. -/
theorem mem_nonGeomSubspace_iff_eventually_zero {F : Type*} [CommRing F] {s : ℕ → F} :
    s ∈ nonGeomSubspace F ↔ ∃ τ : ℕ, ∀ k ≥ τ, s k = 0 := by
  constructor
  · intro hs; rw [nonGeomSubspace_def] at hs
    refine Submodule.span_induction (p := fun u _ ↦ ∃ τ : ℕ, ∀ k ≥ τ, u k = 0) ?_
      ⟨0, fun _ _ ↦ rfl⟩
      (fun _ _ _ _ ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ ↦ ⟨max τ₁ τ₂, fun k hk ↦ by
        simp [h₁ k (le_trans (le_max_left _ _) hk), h₂ k (le_trans (le_max_right _ _) hk)]⟩)
      (fun _ _ _ ⟨τ, hu⟩ ↦ ⟨τ, fun k hk ↦ by simp [hu k hk]⟩) hs
    intro u hu; obtain ⟨i, rfl⟩ := mem_deltaSeqSet_iff.mp hu
    exact ⟨i + 1, fun k hk ↦ deltaSeq_of_ne (by omega)⟩
  · rintro ⟨τ, hτ⟩
    have hs : s = ∑ i ∈ Finset.range τ, s i • deltaSeq F i := by
      simpa using eq_finset_sum_deltaSeq_add (w := (0 : ℕ → F)) hτ
    exact hs ▸ finset_sum_deltaSeq_mem_nonGeom s τ

/-- Two sequences $u, v \in F_{\mathcal{S}}[\mathcal{T}]$ are shift equivalent if and only if they
have the same geometric part. -/
theorem isShiftEquivalent_iff_seqGeomPart_eq (F : Type*) [Field F] (u v : recSubspace F) :
    IsShiftEquivalent (u : ℕ → F) (v : ℕ → F) ↔ seqGeomPart F u = seqGeomPart F v := by
  rw [isShiftEquivalent_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    have hdiff : (u : ℕ → F) - (v : ℕ → F) ∈ nonGeomSubspace F :=
      mem_nonGeomSubspace_iff_eventually_zero.mpr ⟨τ, fun k hk ↦ sub_eq_zero.mpr (hτ k hk)⟩
    have hg0 : (seqGeomPart F (u - v) : ℕ → F) = 0 :=
      seqGeomPart_eq_of_decomp F hdiff (Submodule.zero_mem _) (by simp)
    exact sub_eq_zero.mp (by rw [← map_sub]; exact Subtype.ext hg0)
  · intro hgeom
    have hdiff : (u : ℕ → F) - (v : ℕ → F) =
        (seqNonGeomPart F u : ℕ → F) - (seqNonGeomPart F v : ℕ → F) := by
      rw [← seqNonGeomPart_add_seqGeomPart F u, ← seqNonGeomPart_add_seqGeomPart F v,
        congr_arg Subtype.val hgeom]; abel
    obtain ⟨τ, hτ⟩ := mem_nonGeomSubspace_iff_eventually_zero.mp
      (hdiff ▸ Submodule.sub_mem _ (seqNonGeomPart F u).2 (seqNonGeomPart F v).2)
    exact ⟨τ, fun k hk ↦ sub_eq_zero.mp (hτ k hk)⟩

end CanonicalFormProjections

/-! ### Characteristic polynomial characterizations of sequence subspaces -/

section CharacteristicPolynomials

private lemma mem_ker_shiftOp_pow_iff {F : Type*} [Field F] (m : ℕ) (u : ℕ → F) :
    u ∈ LinearMap.ker (shiftOp F ^ m) ↔ u ∈ Submodule.span F (deltaSeq F '' Finset.range m) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hu
    have hzero : ∀ k ≥ m, u k = 0 := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simpa [shiftOp_pow_apply] using congrFun hu d
    have hu_eq : u = ∑ i ∈ Finset.range m, u i • deltaSeq F i := by
      simpa using eq_finset_sum_deltaSeq_add (w := (0 : ℕ → F)) hzero
    rw [hu_eq]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro hu
    refine Submodule.span_induction (p := fun w _ ↦ (shiftOp F ^ m) w = 0) ?_ (map_zero _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
      (fun c _ _ h ↦ by rw [map_smul, h, smul_zero]) hu
    rintro _ ⟨i, hi, rfl⟩
    exact shiftOp_pow_of_lt_deltaSeq (Finset.mem_range.mp hi)

private lemma shiftOp_sub_smul_eq_zero_iff {F : Type*} [Field F] (a : F) (u : ℕ → F) :
    (shiftOp F - a • (1 : Module.End F (ℕ → F))) u = 0 ↔ u = u 0 • geomSeq a := by
  constructor
  · intro hu; ext k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := congrFun hu k
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.sub_apply,
        Pi.smul_apply, shiftOp_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hk
      simp only [Pi.smul_apply, geomSeq_apply, smul_eq_mul] at ih ⊢
      rw [hk, ih, pow_succ']; ring
  · rintro hu; rw [hu, map_smul, shiftOp_sub_smul_geomSeq, smul_zero]

private lemma mem_ker_shiftOp_sub_smul_pow_iff {F : Type*} [Field F] {a : F} (ha : a ≠ 0)
    (t : ℕ) (u : ℕ → F) :
    u ∈ LinearMap.ker ((shiftOp F - a • (1 : Module.End F (ℕ → F))) ^ t) ↔
      u ∈ Submodule.span F ((fun i ↦ binomSeq F i * geomSeq a) '' Finset.range t) := by
  rw [LinearMap.mem_ker]
  constructor
  · induction t generalizing u with
    | zero => intro hu; simpa using hu
    | succ t ih =>
      intro hu
      let T : Module.End F (ℕ → F) := shiftOp F - a • (1 : Module.End F (ℕ → F))
      have hTu : (T ^ t) (T u) = 0 := by rw [← mul_apply_eq_comp, ← pow_succ]; exact hu
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp (ih (T u) hTu)
      let c : Fin n → F := fun j ↦ a⁻¹ * f j
      have hg : ∀ j, ∃ i < t, g j = binomSeq F i * geomSeq a := fun j ↦ by
        obtain ⟨i, hi, hij⟩ := (g j).2; exact ⟨i, Finset.mem_range.mp hi, hij.symm⟩
      choose idx hidx hgeq using hg
      let w : ℕ → F := u - ∑ j : Fin n, c j • (binomSeq F (idx j + 1) * geomSeq a)
      have hTw : T w = 0 := by
        rw [map_sub, map_sum, ← hfg, sub_eq_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, shiftOp_sub_smul_binomSeq_mul_geomSeq, smul_smul, hgeq j,
          show c j * a = f j by dsimp [c]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]]
      have hw0 : w = w 0 • (binomSeq F 0 * geomSeq a) := by
        simpa [binomSeq_zero, one_mul] using (shiftOp_sub_smul_eq_zero_iff a w).mp hTw
      rw [eq_add_of_sub_eq hw0]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩))
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨idx j + 1, Finset.mem_range.mpr (by have := hidx j; omega), rfl⟩))
  · intro hu
    refine Submodule.span_induction
      (p := fun w _ ↦ ((shiftOp F - a • (1 : Module.End F (ℕ → F))) ^ t) w = 0)
      ?_ (map_zero _) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
      (fun c _ _ h ↦ by rw [map_smul, h, smul_zero]) hu
    rintro _ ⟨i, hi, rfl⟩
    exact shiftOp_sub_smul_pow_of_lt_binomSeq_mul_geomSeq a (Finset.mem_range.mp hi)

/-- Characterization of $F_{\mathcal{S}^\circ}$ (Section 1): a sequence belongs to
$F_{\mathcal{S}^\circ}$ if and only if it is annihilated by a split polynomial whose only root
is $0$ (equivalently $S^m u = 0$ for some $m \in \mathbb{N}$). -/
theorem mem_nonGeomSubspace_iff_exists_shiftOp_pow {F : Type*} [Field F] (u : ℕ → F) :
    u ∈ nonGeomSubspace F ↔ ∃ m : ℕ, (shiftOp F ^ m) u = 0 := by
  constructor
  · intro hu; obtain ⟨τ, hτ⟩ := mem_nonGeomSubspace_iff_eventually_zero.mp hu
    exact ⟨τ, (mem_ker_shiftOp_pow_iff τ u).mpr
      ((show u = ∑ i ∈ Finset.range τ, u i • deltaSeq F i from
        by simpa using eq_finset_sum_deltaSeq_add (w := (0 : ℕ → F)) hτ) ▸
        Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))⟩
  · rintro ⟨m, hm⟩
    exact mem_nonGeomSubspace_iff_eventually_zero.mpr ⟨m, fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; simpa [shiftOp_pow_apply] using congrFun hm d⟩

/-- Characterization of $F_{\mathcal{S}^*}$ (Section 1): a sequence belongs to
$F_{\mathcal{S}^*}$ if and only if it is annihilated in the shift operator by a squarefree split
polynomial with nonzero constant term. -/
theorem mem_geomSubspace_iff_exists_poly {F : Type*} [Field F] (u : ℕ → F) :
    u ∈ geomSubspace F ↔
      ∃ P : F[X], P.Monic ∧ Squarefree P ∧ P.Splits ∧ P.coeff 0 ≠ 0 ∧
        Polynomial.aeval (shiftOp F) P u = 0 := by
  classical
  constructor
  · intro hu; rw [← geomSubalgebra_toSubmodule_eq, Subalgebra.mem_toSubmodule] at hu
    set c := (geomSubalgebra_basis F).repr ⟨u, hu⟩; let s : Finset Fˣ := c.support
    let P : F[X] := ∏ a ∈ s, (X - C (a : F))
    refine ⟨P, Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C _, ?_,
      Polynomial.Splits.prod fun a _ ↦ Polynomial.Splits.X_sub_C _, ?_, ?_⟩
    · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a _ b _ hab ↦ ?_)
        (fun a _ ↦ (Polynomial.irreducible_X_sub_C (a : F)).squarefree)
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hab (Units.ext h)))).isRelPrime
    · have heval : P.eval 0 = ∏ a ∈ s, -(a : F) := by
        dsimp [P]; rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun a _ ↦ by simp
      rw [← Polynomial.coeff_zero_eq_eval_zero] at heval
      rw [heval, Finset.prod_ne_zero_iff]; exact fun a _ ↦ neg_ne_zero.mpr a.ne_zero
    · have hu_eq : u = ∑ a ∈ s, c a • geomSeq (a : F) := by
        have h := congrArg (geomSubalgebra F).val
          ((geomSubalgebra_basis F).linearCombination_repr ⟨u, hu⟩)
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h; simpa [c, s] using h.symm
      rw [hu_eq, map_sum]; refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [map_smul]; obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun b : Fˣ ↦ X - C (b : F)) ha
      change c a • Polynomial.aeval (shiftOp F) P (geomSeq (a : F)) = 0
      rw [show P = (X - C (a : F)) * Q from hQ, mul_comm, map_mul, mul_apply_eq_comp, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        shiftOp_sub_smul_geomSeq, map_zero, smul_zero]
  · rintro ⟨P, hP_mon, hP_sq, hP_splits, hP_c0, hP_u⟩
    let s : Finset F := P.roots.toFinset
    have hP_eq : P = ∏ μ ∈ s, (X - C μ) ^ 1 := by
      rw [hP_splits.eq_prod_roots_of_monic hP_mon, Finset.prod_multiset_map_count]
      refine Finset.prod_congr (by ext μ; simp [s]) fun μ hμ ↦ ?_
      have hle : P.roots.count μ ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ P.rootMultiplicity μ := by rw [← Polynomial.count_roots]; omega
        have hdvd : (X - C μ) * (X - C μ) ∣ P :=
          sq (X - C μ) ▸ dvd_trans (pow_dvd_pow _ h2) (Polynomial.pow_rootMultiplicity_dvd P μ)
        have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (hP_sq _ hdvd)
        rw [Polynomial.natDegree_X_sub_C] at hdeg; omega
      have hpos : 0 < P.roots.count μ := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hμ)
      rw [show P.roots.count μ = 1 by omega]
    have hker : u ∈ LinearMap.ker (Polynomial.aeval (shiftOp F) (∏ μ ∈ s, (X - C μ) ^ 1)) := by
      rw [← hP_eq, LinearMap.mem_ker]; exact hP_u
    rw [Module.End.ker_aeval_prod_X_sub_C_pow_eq_biSup (shiftOp F) s
      (fun _ _ _ _ hne ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)) (fun _ ↦ 1)] at hker
    obtain ⟨f, hfu⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ u).mp hker
    rw [← hfu]; refine Submodule.sum_mem _ fun μ hμ ↦ ?_
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      have hroot : P.IsRoot 0 := Polynomial.isRoot_of_mem_roots (by simpa [s] using hμ)
      rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hroot; exact hP_c0 hroot
    have hmem : (f μ : ℕ → F) ∈ (shiftOp F).genEigenspace μ ((1 : ℕ) : ℕ∞) := (f μ).2
    rw [Module.End.mem_genEigenspace_nat, pow_one] at hmem
    rw [(shiftOp_sub_smul_eq_zero_iff μ (f μ : ℕ → F)).mp hmem, geomSubspace_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_nonzeroGeomSet_iff.mpr ⟨μ, hμ0, rfl⟩))

/-- Characterization of $F_{\mathcal{S}}$ (Section 1): a sequence belongs to $F_{\mathcal{S}}$
if and only if it is annihilated in the shift operator by a polynomial of the form
$X^m Q(X)$ where $Q$ is monic, squarefree, split, and has nonzero constant term. -/
theorem mem_totalBaseSubspace_iff_exists_poly {F : Type*} [Field F] (u : ℕ → F) :
    u ∈ totalBaseSubspace F ↔
      ∃ (m : ℕ) (Q : F[X]), Q.Monic ∧ Squarefree Q ∧ Q.Splits ∧ Q.coeff 0 ≠ 0 ∧
        Polynomial.aeval (shiftOp F) (X ^ m * Q) u = 0 := by
  rw [← nonGeomSubspace_sup_geomSubspace]
  constructor
  · intro hu; obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨m, hm⟩ := (mem_nonGeomSubspace_iff_exists_shiftOp_pow v).mp hv
    obtain ⟨Q, hQm, hQsq, hQs, hQc0, hQw⟩ := (mem_geomSubspace_iff_exists_poly w).mp hw
    refine ⟨m, Q, hQm, hQsq, hQs, hQc0, ?_⟩
    have hv0 : Polynomial.aeval (shiftOp F) (X ^ m * Q) v = 0 := by
      rw [mul_comm, map_mul, mul_apply_eq_comp, map_pow, Polynomial.aeval_X, hm, map_zero]
    have hw0 : Polynomial.aeval (shiftOp F) (X ^ m * Q) w = 0 := by
      rw [map_mul, mul_apply_eq_comp, hQw, map_zero]
    rw [map_add, hv0, hw0, add_zero]
  · rintro ⟨m, Q, hQm, hQsq, hQs, hQc0, hu⟩
    have hcop : IsCoprime (X ^ m : F[X]) Q := by
      refine IsCoprime.pow_left ?_; rw [show (X : F[X]) = X - C 0 by simp]
      refine (Polynomial.irreducible_X_sub_C (0 : F)).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hroot : Q.IsRoot 0 := Polynomial.dvd_iff_isRoot.mp hdvd
      rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hroot; exact hQc0 hroot
    have hker : u ∈ LinearMap.ker (Polynomial.aeval (shiftOp F) (X ^ m * Q)) := by
      rw [LinearMap.mem_ker]; exact hu
    rw [Module.End.ker_aeval_mul_of_isCoprime (shiftOp F) hcop] at hker
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hker
    rw [LinearMap.mem_ker, map_pow, Polynomial.aeval_X] at hv; rw [LinearMap.mem_ker] at hw
    exact Submodule.add_mem _
      (Submodule.mem_sup_left <| (mem_nonGeomSubspace_iff_exists_shiftOp_pow v).mpr ⟨m, hv⟩)
      (Submodule.mem_sup_right <|
        (mem_geomSubspace_iff_exists_poly w).mpr ⟨Q, hQm, hQsq, hQs, hQc0, hw⟩)

/-- Characterization of $F\langle\mathcal{T}\rangle$ (Proposition 2.1(1)): a sequence belongs to
$F\langle\mathcal{T}\rangle$ if and only if $(S - I)^m u = 0$ for some $m \in \mathbb{N}$. -/
theorem mem_binomSubspace_iff_exists_shiftOp_sub_one_pow {F : Type*} [Field F] (u : ℕ → F) :
    u ∈ binomSubspace F ↔
      ∃ m : ℕ, ((shiftOp F - (1 : Module.End F (ℕ → F))) ^ m) u = 0 := by
  constructor
  · intro hu; rw [binomSubspace_def] at hu
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hu
    have hg : ∀ j, ∃ i : ℕ, (g j : ℕ → F) = binomSeq F i := fun j ↦
      let ⟨i, hi⟩ := mem_binomSeqSet_iff.mp (g j).2; ⟨i, hi.symm⟩
    choose idx hidx using hg
    let m : ℕ := Finset.univ.sup idx + 1; refine ⟨m, ?_⟩
    have hker := (mem_ker_shiftOp_sub_smul_pow_iff (a := (1 : F)) one_ne_zero m u).mpr <| by
      rw [← hfg]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨idx j, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))), by simp [hidx j]⟩)
    simpa [LinearMap.mem_ker] using hker
  · rintro ⟨m, hm⟩
    have hmem := (mem_ker_shiftOp_sub_smul_pow_iff (a := (1 : F)) one_ne_zero m u).mp
      (by simpa [LinearMap.mem_ker] using hm)
    rw [binomSubspace_def]
    exact Submodule.span_mono (by rintro _ ⟨i, _, rfl⟩; exact mem_binomSeqSet_iff.mpr ⟨i, by simp⟩)
      hmem

/-- Characterization of $F\langle\mathcal{T}\rangle$ (Proposition 2.1(1)): a sequence belongs to
$F\langle\mathcal{T}\rangle$ if and only if it is annihilated in the shift operator by a monic
split polynomial whose only root is $1$. -/
theorem mem_binomSubspace_iff_exists_poly {F : Type*} [Field F] (u : ℕ → F) :
    u ∈ binomSubspace F ↔
      ∃ P : F[X], P.Monic ∧ P.Splits ∧ (∀ μ : F, P.IsRoot μ → μ = 1) ∧
        Polynomial.aeval (shiftOp F) P u = 0 := by
  rw [mem_binomSubspace_iff_exists_shiftOp_sub_one_pow]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨(X - 1) ^ m, (Polynomial.monic_X_sub_C 1).pow m, (Polynomial.Splits.X_sub_C 1).pow m,
      fun μ hμ ↦ ?_, by simpa [Algebra.algebraMap_eq_smul_one] using hm⟩
    simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one] at hμ
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hμ)
  · rintro ⟨P, hPm, hPs, hP1, hPu⟩; refine ⟨P.natDegree, ?_⟩
    have hP_eq : P = (X - C 1) ^ P.natDegree := by
      have hroots : P.roots = Multiset.replicate P.natDegree (1 : F) :=
        Multiset.eq_replicate.mpr ⟨hPs.natDegree_eq_card_roots.symm, fun μ hμ ↦
          hP1 μ (Polynomial.isRoot_of_mem_roots hμ)⟩
      have h := hPs.eq_prod_roots_of_monic hPm
      rwa [hroots, Multiset.map_replicate, Multiset.prod_replicate] at h
    rw [hP_eq, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, one_smul] at hPu; exact hPu

/-- Characterization of $F_{\mathcal{S}}[\mathcal{T}]$: a sequence $u \in \mathcal{C}_F$ belongs to
$F_{\mathcal{S}}[\mathcal{T}]$ if and only if it is annihilated in the shift operator by a monic
polynomial that splits over $F$. -/
theorem mem_recSubspace_iff_exists_monic_splits {F : Type*} [Field F] (u : ℕ → F) :
    u ∈ recSubspace F ↔
      ∃ P : F[X], P.Monic ∧ P.Splits ∧ Polynomial.aeval (shiftOp F) P u = 0 := by
  classical
  constructor
  · intro hu; obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (recSubspace_def F ▸ hu)
    obtain ⟨m, hm⟩ := (mem_nonGeomSubspace_iff_exists_shiftOp_pow v).mp hv
    rw [geomBinomSubspace_def] at hw
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hw
    have hg : ∀ j, ∃ p : ℕ × Fˣ, (g j : ℕ → F) = geomBinomBasisFun F p := fun j ↦
      let ⟨p, hp⟩ := (g j).2; ⟨p, hp.symm⟩
    choose idx hidx using hg
    let Q : F[X] := ∏ j : Fin n, (X - C ((idx j).2 : F)) ^ ((idx j).1 + 1)
    have hQm : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C _).pow _
    have hQs : Q.Splits := Polynomial.Splits.prod fun j _ ↦ (Polynomial.Splits.X_sub_C _).pow _
    have hQw : Polynomial.aeval (shiftOp F) Q w = 0 := by
      rw [← hfg, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_smul, hidx j]
      obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem
        (fun r : Fin n ↦ (X - C ((idx r).2 : F)) ^ ((idx r).1 + 1)) (Finset.mem_univ j)
      change f j • Polynomial.aeval (shiftOp F) Q (geomBinomBasisFun F (idx j)) = 0
      rw [show Q = (X - C ((idx j).2 : F)) ^ ((idx j).1 + 1) * R from hR, mul_comm, map_mul,
        mul_apply_eq_comp, geomBinomBasisFun_def, map_pow, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        shiftOp_sub_smul_pow_of_lt_binomSeq_mul_geomSeq ((idx j).2 : F)
          (Nat.lt_succ_self (idx j).1), map_zero, smul_zero]
    refine ⟨X ^ m * Q, (Polynomial.monic_X_pow m).mul hQm, (Polynomial.Splits.X_pow m).mul hQs, ?_⟩
    have hv0 : Polynomial.aeval (shiftOp F) (X ^ m * Q) v = 0 := by
      rw [mul_comm, map_mul, mul_apply_eq_comp, map_pow, Polynomial.aeval_X, hm, map_zero]
    have hw0 : Polynomial.aeval (shiftOp F) (X ^ m * Q) w = 0 := by
      rw [map_mul, mul_apply_eq_comp, hQw, map_zero]
    rw [map_add, hv0, hw0, add_zero]
  · rintro ⟨P, hPm, hPs, hPu⟩
    let s : Finset F := P.roots.toFinset; let k : F → ℕ := fun μ ↦ P.rootMultiplicity μ
    have hP_eq : P = ∏ μ ∈ s, (X - C μ) ^ k μ := by
      rw [hPs.eq_prod_roots_of_monic hPm, Finset.prod_multiset_map_count]
      exact Finset.prod_congr (by ext μ; simp [s]) fun μ _ ↦ by rw [Polynomial.count_roots]
    have hker : u ∈ LinearMap.ker (Polynomial.aeval (shiftOp F) (∏ μ ∈ s, (X - C μ) ^ k μ)) := by
      rw [← hP_eq, LinearMap.mem_ker]; exact hPu
    rw [Module.End.ker_aeval_prod_X_sub_C_pow_eq_biSup (shiftOp F) s
      (fun _ _ _ _ hne ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)) k] at hker
    obtain ⟨f, hfu⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ u).mp hker
    rw [← hfu, recSubspace_def]; refine Submodule.sum_mem _ fun μ _ ↦ ?_
    have hmem := (f μ).2; rw [Module.End.mem_genEigenspace_nat] at hmem
    by_cases hμ0 : μ = 0
    · subst hμ0; rw [zero_smul, sub_zero] at hmem
      exact Submodule.mem_sup_left
        ((mem_nonGeomSubspace_iff_exists_shiftOp_pow (f 0 : ℕ → F)).mpr ⟨k 0, hmem⟩)
    · have hspan := (mem_ker_shiftOp_sub_smul_pow_iff hμ0 (k μ) (f μ : ℕ → F)).mp
        (by simpa [LinearMap.mem_ker] using hmem)
      exact Submodule.mem_sup_right <| geomBinomSubspace_def F ▸ Submodule.span_mono
        (by rintro _ ⟨i, _, rfl⟩; exact ⟨(i, Units.mk0 μ hμ0), by simp [geomBinomBasisFun_def]⟩)
        hspan

end CharacteristicPolynomials

end Papers.arxiv_2007_10199

end
