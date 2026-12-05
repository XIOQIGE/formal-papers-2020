module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Hyde, "Euler characteristic of the
   space of real multivariate irreducible polynomials", Proc. Amer. Math. Soc. (2022-03-07),
   arXiv:2011.05572v1, https://arxiv.org/abs/2011.05572, https://doi.org/10.1090/proc/15849.
   Original paper copyright (c) 2020 Trevor Hyde, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.Sym.Basic

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Spaces of Monic Multivariate Polynomials

This module formalizes the topological and algebraic spaces of Sections 2 and 3 of Trevor Hyde,
*Euler characteristic of the space of real multivariate irreducible polynomials*
(`arXiv:2011.05572v1`, `main.tex`): bounded-degree monomials `FinMonomLe`, bounded-degree
polynomials `MvPolyLe`, projective polynomial spaces `PolyLe`, monic degree-`d` polynomials `Poly`,
irreducible monic polynomials `Irr`, Lemma 3.2 (`lem poly dec`), and symmetric-power polynomial
multiplication `partitionPolyMul`, together with helper lemmas such as
`multiset_prod_ne_zero_of_isDomain` and `one_le_totalDegree_of_not_isUnit`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2011_05572

/-! ### 1. Monomials of bounded total degree and stars-and-bars cardinality -/

/-- Monomial exponent vectors in `n` variables of total degree at most `d`. -/
abbrev FinMonomLe (d n : ℕ) : Type :=
  {m : Fin n →₀ ℕ // m.sum (fun _ k ↦ k) ≤ d}

theorem sum_count_sym_eq {n d : ℕ} (s : Sym (Fin (n + 1)) d) :
    (∑ i : Fin (n + 1), s.1.count i) = d := by
  have hsub : s.1.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hsum : (∑ i : Fin (n + 1), s.1.count i) = s.1.card := by
    rw [← Multiset.toFinset_sum_count_eq s.1]
    exact (Finset.sum_subset hsub fun i _ hi ↦
      Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)).symm
  exact hsum.trans s.2

/-- Stars-and-bars bijection between monomial exponent vectors in `n` variables of total degree at
most `d` and unordered `d`-tuples from `Fin (n + 1)`, where `Fin.last n` records the slack degree
`d - ∑ i, m i`. -/
def finMonomLeEquivSym (d n : ℕ) : FinMonomLe d n ≃ Sym (Fin (n + 1)) d where
  toFun m :=
    ⟨(∑ i : Fin n, Multiset.replicate (m.1 i) i.castSucc) +
        Multiset.replicate (d - m.1.sum (fun _ k ↦ k)) (Fin.last n), by
      have hsum : (∑ i : Fin n, m.1 i) = m.1.sum (fun _ k ↦ k) :=
        (Finsupp.sum_fintype m.1 (fun _ k ↦ k) fun _ ↦ rfl).symm
      rw [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
      simp only [Multiset.card_replicate, hsum]
      exact Nat.add_sub_of_le m.2⟩
  invFun s :=
    ⟨{ toFun := fun i : Fin n ↦ s.1.count i.castSucc
       support := Finset.univ.filter fun i : Fin n ↦ s.1.count i.castSucc ≠ 0
       mem_support_toFun := by simp }, by
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
      have hcard := sum_count_sym_eq s
      rw [Fin.sum_univ_castSucc] at hcard
      linarith⟩
  left_inv m := by
    ext i
    change Multiset.count i.castSucc
      ((∑ j : Fin n, Multiset.replicate (m.1 j) j.castSucc) +
        Multiset.replicate (d - m.1.sum (fun _ k ↦ k)) (Fin.last n)) = m.1 i
    rw [Multiset.count_add, Multiset.count_sum']
    simp only [Multiset.count_replicate, Fin.castSucc_inj, (Fin.castSucc_ne_last i).symm,
      ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  right_inv s := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro x
    let m : Fin n →₀ ℕ :=
      { toFun := fun i : Fin n ↦ s.1.count i.castSucc
        support := Finset.univ.filter fun i : Fin n ↦ s.1.count i.castSucc ≠ 0
        mem_support_toFun := by simp }
    change Multiset.count x
      ((∑ j : Fin n, Multiset.replicate (m j) j.castSucc) +
        Multiset.replicate (d - m.sum (fun _ k ↦ k)) (Fin.last n)) = Multiset.count x s.1
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · rw [Multiset.count_add, Multiset.count_sum']
      simp only [Multiset.count_replicate, Fin.castSucc_ne_last, ↓reduceIte,
        Finset.sum_const_zero, zero_add]
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
      have hcard := sum_count_sym_eq s
      rw [Fin.sum_univ_castSucc] at hcard
      change d - ∑ j : Fin n, s.1.count j.castSucc = s.1.count (Fin.last n)
      omega
    · rw [Multiset.count_add, Multiset.count_sum']
      simp only [Multiset.count_replicate, Fin.castSucc_inj, (Fin.castSucc_ne_last i).symm,
        ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single i]
      · simp [m]
      · intro j _ hji
        simp [hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi

/-- Constructive `Fintype` instance on `FinMonomLe d n` transported from `Sym (Fin (n + 1)) d`. -/
instance instFintypeFinMonomLe (d n : ℕ) : Fintype (FinMonomLe d n) :=
  Fintype.ofEquiv (Sym (Fin (n + 1)) d) (finMonomLeEquivSym d n).symm

/-- The number of monomials in `n` variables of total degree at most `d` is
`Nat.choose (d + n) n`. -/
theorem card_finMonomLe (d n : ℕ) :
    Fintype.card (FinMonomLe d n) = Nat.choose (d + n) n := by
  rw [Fintype.card_congr (finMonomLeEquivSym d n), Sym.card_sym_eq_choose, Fintype.card_fin]
  have h1 : n + 1 + d - 1 = d + n := by omega
  rw [h1, Nat.choose_symm_add]

/-! ### 2. Multivariate polynomials of bounded total degree -/

/-- The `K`-submodule of `MvPolynomial (Fin n) K` consisting of polynomials of total degree at most
`d`. -/
def MvPolyLe (d n : ℕ) (K : Type*) [CommSemiring K] : Submodule K (MvPolynomial (Fin n) K) where
  carrier := {f | f.totalDegree ≤ d}
  add_mem' {f g} hf hg := (MvPolynomial.totalDegree_add f g).trans (max_le hf hg)
  zero_mem' := by simp
  smul_mem' c {f} hf := (MvPolynomial.totalDegree_smul_le c f).trans hf

/-- Membership in `MvPolyLe d n K` unfolds to `f.totalDegree ≤ d`. -/
@[simp, grind =]
theorem mem_mvPolyLe_iff {d n : ℕ} {K : Type*} [CommSemiring K] {f : MvPolynomial (Fin n) K} :
    f ∈ MvPolyLe d n K ↔ f.totalDegree ≤ d :=
  Iff.rfl

/-- Over a commutative semiring, `MvPolyLe d n K` coincides with Mathlib's
`MvPolynomial.restrictTotalDegree (Fin n) K d`. -/
theorem mvPolyLe_eq_restrictTotalDegree (d n : ℕ) (K : Type*) [CommSemiring K] :
    MvPolyLe d n K = MvPolynomial.restrictTotalDegree (Fin n) K d := by
  ext f
  exact (MvPolynomial.mem_restrictTotalDegree (Fin n) d f).symm

/-- Coefficient extraction gives a `K`-linear equivalence between `MvPolyLe d n K` and
`FinMonomLe d n → K`. -/
noncomputable def mvPolyLeLinearEquiv (d n : ℕ) (K : Type*) [CommRing K] :
    MvPolyLe d n K ≃ₗ[K] (FinMonomLe d n → K) where
  toFun f m := f.1.coeff m.1
  map_add' f g := by ext m; simp
  map_smul' c f := by ext m; simp
  invFun c :=
    ⟨∑ m : FinMonomLe d n, MvPolynomial.monomial m.1 (c m), by
      rw [mem_mvPolyLe_iff]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ ?_)
      exact (MvPolynomial.totalDegree_monomial_le m.1 (c m)).trans m.2⟩
  left_inv f := by
    ext s
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hs : s.sum (fun _ k ↦ k) ≤ d
    · have hiff : ∀ m : FinMonomLe d n, (m.1 = s ↔ m = ⟨s, hs⟩) :=
        fun _ ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      simp [hiff]
    · have hnot : s ∉ f.1.support := fun hmem ↦
        hs ((MvPolynomial.le_totalDegree hmem).trans f.2)
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : m.1 ≠ s := fun h ↦ hs (h ▸ m.2)
      simp [hne]
  right_inv c := by
    ext m
    dsimp only
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    have hiff : ∀ m' : FinMonomLe d n, (m'.1 = m.1 ↔ m' = m) :=
      fun _ ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simp [hiff]

@[simp]
theorem mvPolyLeLinearEquiv_apply {d n : ℕ} {K : Type*} [CommRing K]
    (f : MvPolyLe d n K) (m : FinMonomLe d n) :
    mvPolyLeLinearEquiv d n K f m = f.1.coeff m.1 :=
  rfl

theorem coe_mvPolyLeLinearEquiv_symm_apply {d n : ℕ} {K : Type*} [CommRing K]
    (c : FinMonomLe d n → K) :
    ((mvPolyLeLinearEquiv d n K).symm c : MvPolynomial (Fin n) K) =
      ∑ m : FinMonomLe d n, MvPolynomial.monomial m.1 (c m) :=
  rfl

/-- Over a field `K`, `MvPolyLe d n K` has dimension `Nat.choose (d + n) n`. -/
theorem finrank_mvPolyLe (d n : ℕ) (K : Type*) [Field K] :
    Module.finrank K (MvPolyLe d n K) = Nat.choose (d + n) n := by
  rw [(mvPolyLeLinearEquiv d n K).finrank_eq, Module.finrank_pi, card_finMonomLe]

instance instNontrivialMvPolyLe (d n : ℕ) (K : Type*) [CommSemiring K] [Nontrivial K] :
    Nontrivial (MvPolyLe d n K) := by
  refine ⟨⟨1, by simp⟩, 0, fun h ↦ ?_⟩
  have h1 : (1 : MvPolynomial (Fin n) K) = 0 := congrArg Subtype.val h
  exact one_ne_zero h1

/-- Canonical finite-dimensional product topology on `MvPolyLe d n K` induced via its coordinate
identification with `FinMonomLe d n → K`. -/
noncomputable instance instTopologicalSpaceMvPolyLe (d n : ℕ) (K : Type*) [CommRing K]
    [TopologicalSpace K] :
    TopologicalSpace (MvPolyLe d n K) :=
  TopologicalSpace.induced (mvPolyLeLinearEquiv d n K) inferInstance

/-- Homeomorphism between `MvPolyLe d n K` and `FinMonomLe d n → K`. -/
noncomputable def mvPolyLeHomeomorph (d n : ℕ) (K : Type*) [CommRing K] [TopologicalSpace K] :
    MvPolyLe d n K ≃ₜ (FinMonomLe d n → K) where
  toEquiv := (mvPolyLeLinearEquiv d n K).toEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    rw [continuous_induced_rng (f := mvPolyLeLinearEquiv d n K)]
    convert continuous_id
    ext c m
    exact congr_fun ((mvPolyLeLinearEquiv d n K).apply_symm_apply c) m

instance instContinuousAddMvPolyLe (d n : ℕ) (K : Type*) [CommRing K] [TopologicalSpace K]
    [ContinuousAdd K] : ContinuousAdd (MvPolyLe d n K) where
  continuous_add := by
    rw [continuous_induced_rng]
    change Continuous fun p : MvPolyLe d n K × MvPolyLe d n K ↦
      mvPolyLeLinearEquiv d n K (p.1 + p.2)
    have hcomp : (fun p : MvPolyLe d n K × MvPolyLe d n K ↦
        mvPolyLeLinearEquiv d n K (p.1 + p.2)) =
        fun p ↦ mvPolyLeLinearEquiv d n K p.1 + mvPolyLeLinearEquiv d n K p.2 := by
      ext p m; simp
    rw [hcomp]
    exact ((mvPolyLeHomeomorph d n K).continuous.comp continuous_fst).add
      ((mvPolyLeHomeomorph d n K).continuous.comp continuous_snd)

instance instContinuousSMulMvPolyLe (d n : ℕ) (K : Type*) [CommRing K] [TopologicalSpace K]
    [ContinuousMul K] : ContinuousSMul K (MvPolyLe d n K) where
  continuous_smul := by
    rw [continuous_induced_rng]
    change Continuous fun p : K × MvPolyLe d n K ↦ mvPolyLeLinearEquiv d n K (p.1 • p.2)
    have hcomp : (fun p : K × MvPolyLe d n K ↦ mvPolyLeLinearEquiv d n K (p.1 • p.2)) =
        fun p ↦ p.1 • mvPolyLeLinearEquiv d n K p.2 := by
      ext p m; simp
    rw [hcomp]
    exact continuous_fst.smul ((mvPolyLeHomeomorph d n K).continuous.comp continuous_snd)

instance instContinuousConstSMulUnitsMvPolyLe (d n : ℕ) (K : Type*) [CommRing K]
    [TopologicalSpace K] [ContinuousMul K] : ContinuousConstSMul Kˣ (MvPolyLe d n K) where
  continuous_const_smul _ := continuous_const.smul continuous_id

instance instT2SpaceMvPolyLe (d n : ℕ) (K : Type*) [CommRing K] [TopologicalSpace K] [T2Space K] :
    T2Space (MvPolyLe d n K) :=
  (mvPolyLeHomeomorph d n K).symm.t2Space

/-! ### 3. Projectivized space `PolyLe d n K` and Lemma 3.2 (first part) -/

/-- The projective space of nonzero `Kˣ`-orbits of polynomials in `n` variables of total degree
at most `d`. -/
abbrev PolyLe (d n : ℕ) (K : Type*) [Field K] : Type _ :=
  Projectivization K (MvPolyLe d n K)

/-- Bijection between `PolyLe d n K` and `ℙ K (FinMonomLe d n → K)` induced by monomial
coordinates. -/
noncomputable def polyLeEquivProjectivization (d n : ℕ) (K : Type*) [Field K] :
    PolyLe d n K ≃ ℙ K (FinMonomLe d n → K) where
  toFun := Projectivization.map (mvPolyLeLinearEquiv d n K).toLinearMap
    (mvPolyLeLinearEquiv d n K).injective
  invFun := Projectivization.map (mvPolyLeLinearEquiv d n K).symm.toLinearMap
    (mvPolyLeLinearEquiv d n K).symm.injective
  left_inv p := by
    change (Projectivization.map _ _ ∘ Projectivization.map _ _) p = p
    rw [← Projectivization.map_comp]
    have hcomp : (mvPolyLeLinearEquiv d n K).symm.toLinearMap.comp
        (mvPolyLeLinearEquiv d n K).toLinearMap = LinearMap.id := by
      ext f m; simp
    simp [hcomp]
  right_inv p := by
    change (Projectivization.map _ _ ∘ Projectivization.map _ _) p = p
    rw [← Projectivization.map_comp]
    have hcomp : (mvPolyLeLinearEquiv d n K).toLinearMap.comp
        (mvPolyLeLinearEquiv d n K).symm.toLinearMap = LinearMap.id := by
      ext c m; simp
    simp [hcomp]

@[simp]
theorem polyLeEquivProjectivization_mk {d n : ℕ} {K : Type*} [Field K]
    (f : MvPolyLe d n K) (hf : f ≠ 0) :
    polyLeEquivProjectivization d n K (Projectivization.mk K f hf) =
      Projectivization.mk K (mvPolyLeLinearEquiv d n K f)
        ((map_ne_zero_iff _ (mvPolyLeLinearEquiv d n K).injective).mpr hf) := by
  simp [polyLeEquivProjectivization, Projectivization.map_mk]

@[simp]
theorem polyLeEquivProjectivization_symm_mk {d n : ℕ} {K : Type*} [Field K]
    (c : FinMonomLe d n → K) (hc : c ≠ 0) :
    (polyLeEquivProjectivization d n K).symm (Projectivization.mk K c hc) =
      Projectivization.mk K ((mvPolyLeLinearEquiv d n K).symm c)
        ((map_ne_zero_iff _ (mvPolyLeLinearEquiv d n K).symm.injective).mpr hc) := by
  simp [polyLeEquivProjectivization, Projectivization.map_mk]

/-- **Lemma 3.2** (`lem poly dec`, first part): for any field `K` equipped with a topology,
`PolyLe d n K` is homeomorphic to `ℙ K (FinMonomLe d n → K)`. -/
noncomputable def polyLeHomeomorphProjectivization (d n : ℕ) (K : Type*) [Field K]
    [TopologicalSpace K] :
    PolyLe d n K ≃ₜ ℙ K (FinMonomLe d n → K) where
  toEquiv := polyLeEquivProjectivization d n K
  continuous_toFun := by
    refine (Projectivization.isQuotientMap_mk'
      (K := K) (V := MvPolyLe d n K)).continuous_iff.mpr ?_
    convert Projectivization.continuous_mk
      ((mvPolyLeHomeomorph d n K).continuous.comp continuous_subtype_val)
      (fun f : {f : MvPolyLe d n K // f ≠ 0} ↦
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv d n K).injective).mpr f.2) using 1
    ext f
    simp [Projectivization.mk'_eq_mk, mvPolyLeHomeomorph]
  continuous_invFun := by
    refine (Projectivization.isQuotientMap_mk'
      (K := K) (V := FinMonomLe d n → K)).continuous_iff.mpr ?_
    convert Projectivization.continuous_mk
      ((mvPolyLeHomeomorph d n K).symm.continuous.comp continuous_subtype_val)
      (fun c : {c : FinMonomLe d n → K // c ≠ 0} ↦
        (map_ne_zero_iff _ (mvPolyLeLinearEquiv d n K).symm.injective).mpr c.2) using 1
    ext c
    simp [Projectivization.mk'_eq_mk, mvPolyLeHomeomorph]

@[simp]
theorem polyLeHomeomorphProjectivization_apply (d n : ℕ) (K : Type*) [Field K]
    [TopologicalSpace K]
    (p : PolyLe d n K) :
    polyLeHomeomorphProjectivization d n K p = polyLeEquivProjectivization d n K p :=
  rfl

private theorem separatingDual_pi_of_t2Space (ι K : Type*) [Field K] [TopologicalSpace K] :
    SeparatingDual K (ι → K) where
  exists_ne_zero' {x} hx := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨{
      toFun := fun v ↦ v i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_apply i
    }, hi⟩

instance instT2SpacePolyLe (d n : ℕ) (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] :
    T2Space (PolyLe d n K) := by
  have := separatingDual_pi_of_t2Space (FinMonomLe d n) K
  exact (polyLeHomeomorphProjectivization d n K).symm.t2Space

instance instCompactSpacePolyLe (d n : ℕ) (K : Type*) [Field K] [TopologicalSpace K]
    [CompactSpace (ℙ K (FinMonomLe d n → K))] :
    CompactSpace (PolyLe d n K) :=
  (polyLeHomeomorphProjectivization d n K).symm.compactSpace

/-! ### 4. Monic degree-`d` polynomials `Poly d n K`, irreducibles `Irr d n K`, and Lemma 3.2 -/

private theorem totalDegree_units_smul {n : ℕ} {K : Type*} [Field K] (u : Kˣ)
    (f : MvPolynomial (Fin n) K) :
    (u • f).totalDegree = f.totalDegree := by
  rw [Units.smul_def]
  apply le_antisymm (MvPolynomial.totalDegree_smul_le (u : K) f)
  calc
    f.totalDegree = (((u⁻¹ : Kˣ) : K) • ((u : K) • f)).totalDegree := by
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    _ ≤ ((u : K) • f).totalDegree := MvPolynomial.totalDegree_smul_le _ _

private theorem irreducible_units_smul_iff {n : ℕ} {K : Type*} [Field K] (u : Kˣ)
    (f : MvPolynomial (Fin n) K) :
    Irreducible ((u : K) • f) ↔ Irreducible f := by
  have hsmul : (u : K) • f = MvPolynomial.C (u : K) * f := by
    rw [MvPolynomial.smul_eq_C_mul]
  have hunit : IsUnit (MvPolynomial.C (u : K) : MvPolynomial (Fin n) K) :=
    u.isUnit.map MvPolynomial.C
  rw [hsmul]
  exact ⟨fun h ↦ (irreducible_isUnit_mul hunit).mp h, fun h ↦ (irreducible_isUnit_mul hunit).mpr h⟩

/-- The set `Poly d n K` of monic polynomials of total degree `d` in `n` variables over `K`,
realized as the subset of `PolyLe d n K` whose representatives have total degree `d`. -/
def Poly (d n : ℕ) (K : Type*) [Field K] : Set (PolyLe d n K) :=
  {p | p.rep.1.totalDegree = d}

/-- The set `Irr d n K` of irreducible monic polynomials of total degree `d` in `n` variables over
`K`. -/
def Irr (d n : ℕ) (K : Type*) [Field K] : Set (PolyLe d n K) :=
  {p ∈ Poly d n K | Irreducible p.rep.1}

/-- Characterization of membership in `Poly d n K`. -/
theorem mem_poly_iff {d n : ℕ} {K : Type*} [Field K] {p : PolyLe d n K} :
    p ∈ Poly d n K ↔ p.rep.1.totalDegree = d :=
  Iff.rfl

/-- Membership of `Projectivization.mk K f hf` in `Poly d n K`. -/
@[simp]
theorem mk_mem_poly_iff {d n : ℕ} {K : Type*} [Field K] {f : MvPolyLe d n K} (hf : f ≠ 0) :
    Projectivization.mk K f hf ∈ Poly d n K ↔ f.1.totalDegree = d := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K f hf
  rw [mem_poly_iff, ← hu]
  change (u • f.1).totalDegree = d ↔ f.1.totalDegree = d
  rw [totalDegree_units_smul]

/-- Characterization of membership in `Irr d n K`. -/
theorem mem_irr_iff {d n : ℕ} {K : Type*} [Field K] {p : PolyLe d n K} :
    p ∈ Irr d n K ↔ p.rep.1.totalDegree = d ∧ Irreducible p.rep.1 :=
  Iff.rfl

/-- Membership of `Projectivization.mk K f hf` in `Irr d n K`. -/
@[simp]
theorem mk_mem_irr_iff {d n : ℕ} {K : Type*} [Field K] {f : MvPolyLe d n K} (hf : f ≠ 0) :
    Projectivization.mk K f hf ∈ Irr d n K ↔ f.1.totalDegree = d ∧ Irreducible f.1 := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K f hf
  rw [mem_irr_iff, ← hu]
  change (u • f.1).totalDegree = d ∧ Irreducible (u • f.1) ↔ _
  rw [totalDegree_units_smul, Units.smul_def, irreducible_units_smul_iff]

/-- Every irreducible monic polynomial belongs to `Poly d n K`. -/
theorem irr_subset_poly (d n : ℕ) (K : Type*) [Field K] :
    Irr d n K ⊆ Poly d n K :=
  fun _ hp ↦ hp.1

/-- In degree `0`, every element of `PolyLe 0 n K` has total degree `0`, so
`Poly 0 n K = Set.univ`. -/
theorem poly_zero_eq_univ (n : ℕ) (K : Type*) [Field K] :
    Poly 0 n K = Set.univ := by
  ext p
  simp only [mem_poly_iff, Set.mem_univ, iff_true]
  exact Nat.eq_zero_of_le_zero p.rep.2

/-- In degree `0`, there are no irreducible polynomials since nonzero constants are units. -/
theorem irr_zero_eq_empty (n : ℕ) (K : Type*) [Field K] :
    Irr 0 n K = ∅ := by
  ext p
  simp only [mem_irr_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hdeg hirr
  have hne : p.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr p.rep_ne_zero
  have hc : p.rep.1 = MvPolynomial.C (p.rep.1.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc0 : p.rep.1.coeff 0 ≠ 0 := by
    intro h0
    apply hne
    rw [hc, h0, map_zero]
  exact hirr.not_isUnit (hc ▸ (IsUnit.mk0 _ hc0).map MvPolynomial.C)

/-- Submodule inclusion `MvPolyLe a n K →ₗ[K] MvPolyLe b n K` for `a ≤ b`. -/
def mvPolyLeInclusion {a b : ℕ} (hab : a ≤ b) (n : ℕ) (K : Type*) [CommSemiring K] :
    MvPolyLe a n K →ₗ[K] MvPolyLe b n K where
  toFun f := ⟨f.1, f.2.trans hab⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mvPolyLeInclusion_injective {a b : ℕ} (hab : a ≤ b) (n : ℕ) (K : Type*)
    [CommSemiring K] :
    Function.Injective (mvPolyLeInclusion hab n K) :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : MvPolyLe b n K → MvPolynomial (Fin n) K) h)

/-- Projective linear inclusion `PolyLe a n K → PolyLe b n K` for `a ≤ b`. -/
noncomputable def polyLeInclusion {a b : ℕ} (hab : a ≤ b) {n : ℕ} {K : Type*} [Field K] :
    PolyLe a n K → PolyLe b n K :=
  Projectivization.map (mvPolyLeInclusion hab n K) (mvPolyLeInclusion_injective hab n K)

@[simp]
theorem polyLeInclusion_mk {a b : ℕ} (hab : a ≤ b) {n : ℕ} {K : Type*} [Field K]
    (f : MvPolyLe a n K) (hf : f ≠ 0) :
    polyLeInclusion hab (Projectivization.mk K f hf) =
      Projectivization.mk K (mvPolyLeInclusion hab n K f)
        ((map_ne_zero_iff _ (mvPolyLeInclusion_injective hab n K)).mpr hf) := by
  simp [polyLeInclusion, Projectivization.map_mk]

theorem polyLeInclusion_injective {a b : ℕ} (hab : a ≤ b) {n : ℕ} {K : Type*} [Field K] :
    Function.Injective (polyLeInclusion hab (n := n) (K := K)) :=
  Projectivization.map_injective _ (mvPolyLeInclusion_injective hab n K)

@[simp]
theorem polyLeInclusion_self_eq_id {a : ℕ} (haa : a ≤ a) {n : ℕ} {K : Type*} [Field K] :
    polyLeInclusion haa (n := n) (K := K) = id := by
  ext p
  induction p using Projectivization.ind with
  | h f hf =>
    rw [polyLeInclusion_mk]
    rfl

theorem continuous_polyLeInclusion {a b : ℕ} (hab : a ≤ b) {n : ℕ} {K : Type*} [Field K]
    [TopologicalSpace K] :
    Continuous (polyLeInclusion hab (n := n) (K := K)) := by
  have hincl : Continuous (mvPolyLeInclusion hab n K) := by
    rw [continuous_induced_rng]
    refine continuous_pi fun m ↦ ?_
    change Continuous fun f : MvPolyLe a n K ↦
      mvPolyLeLinearEquiv b n K (mvPolyLeInclusion hab n K f) m
    by_cases hm : m.1.sum (fun _ k ↦ k) ≤ a
    · have hcoord : (fun f : MvPolyLe a n K ↦
          mvPolyLeLinearEquiv b n K (mvPolyLeInclusion hab n K f) m) =
          fun f ↦ mvPolyLeLinearEquiv a n K f ⟨m.1, hm⟩ := by
        ext f
        simp [mvPolyLeLinearEquiv_apply, mvPolyLeInclusion]
      rw [hcoord]
      exact (continuous_apply ⟨m.1, hm⟩).comp (mvPolyLeHomeomorph a n K).continuous
    · have hcoord : (fun f : MvPolyLe a n K ↦
          mvPolyLeLinearEquiv b n K (mvPolyLeInclusion hab n K f) m) = fun _ ↦ 0 := by
        ext f
        rw [mvPolyLeLinearEquiv_apply]
        exact MvPolynomial.notMem_support_iff.mp fun hmem ↦
          hm ((MvPolynomial.le_totalDegree hmem).trans f.2)
      rw [hcoord]
      exact continuous_const
  refine (Projectivization.isQuotientMap_mk'
    (K := K) (V := MvPolyLe a n K)).continuous_iff.mpr ?_
  convert Projectivization.continuous_mk (hincl.comp continuous_subtype_val)
    (fun f : {f : MvPolyLe a n K // f ≠ 0} ↦
      (map_ne_zero_iff _ (mvPolyLeInclusion_injective hab n K)).mpr f.2) using 1
  ext f
  simp [Projectivization.mk'_eq_mk]

theorem mem_range_polyLeInclusion_iff {a b : ℕ} (hab : a ≤ b) {n : ℕ} {K : Type*} [Field K]
    {f : MvPolyLe b n K} (hf : f ≠ 0) :
    Projectivization.mk K f hf ∈ Set.range (polyLeInclusion hab (n := n) (K := K)) ↔
      f.1.totalDegree ≤ a := by
  constructor
  · rintro ⟨p, hp⟩
    induction p using Projectivization.ind with
    | h g hg =>
      rw [polyLeInclusion_mk, Projectivization.mk_eq_mk_iff] at hp
      obtain ⟨u, hu⟩ := hp
      have hval : u • f.1 = g.1 := congrArg Subtype.val hu
      rw [← totalDegree_units_smul u f.1, hval]
      exact g.2
  · intro hdeg
    let g : MvPolyLe a n K := ⟨f.1, hdeg⟩
    have hg : g ≠ 0 := fun h0 ↦
      hf (Subtype.ext (congrArg (Subtype.val : MvPolyLe a n K → MvPolynomial (Fin n) K) h0))
    refine ⟨Projectivization.mk K g hg, ?_⟩
    rw [polyLeInclusion_mk]
    rfl

/-- The image of `PolyLe a n K` inside `PolyLe b n K` (`a ≤ b`) is closed for any Hausdorff
topological field `K`. -/
theorem isClosed_range_polyLeInclusion {a b : ℕ} (hab : a ≤ b) {n : ℕ} {K : Type*} [Field K]
    [TopologicalSpace K] [T2Space K] :
    IsClosed (Set.range (polyLeInclusion hab (n := n) (K := K))) := by
  rw [← (polyLeHomeomorphProjectivization b n K).isClosed_image,
    ← Projectivization.isQuotientMap_mk'.isClosed_preimage]
  have hpre : Projectivization.mk' K ⁻¹'
      (polyLeHomeomorphProjectivization b n K '' Set.range (polyLeInclusion hab)) =
      ⋂ m : FinMonomLe b n, ⋂ (_ : a < m.1.sum (fun _ k ↦ k)),
        {c : {c : FinMonomLe b n → K // c ≠ 0} | c.1 m = 0} := by
    ext ⟨c, hc⟩
    simp only [Set.mem_preimage, Projectivization.mk'_eq_mk, Set.mem_image,
      Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, hpeq⟩ m hm
      have hsymm : p = (polyLeEquivProjectivization b n K).symm (Projectivization.mk K c hc) :=
        (polyLeEquivProjectivization b n K).injective
          (by simpa [polyLeHomeomorphProjectivization] using hpeq)
      rw [hsymm, polyLeEquivProjectivization_symm_mk, mem_range_polyLeInclusion_iff hab] at hp
      have hnot : m.1 ∉ ((mvPolyLeLinearEquiv b n K).symm c).1.support := fun hmem ↦
        (not_lt_of_ge ((MvPolynomial.le_totalDegree hmem).trans hp)) hm
      have hcoeff := MvPolynomial.notMem_support_iff.mp hnot
      rw [coe_mvPolyLeLinearEquiv_symm_apply, MvPolynomial.coeff_sum] at hcoeff
      simp only [MvPolynomial.coeff_monomial] at hcoeff
      rw [Finset.sum_eq_single m] at hcoeff
      · simpa using hcoeff
      · intro m' _ hm'
        have hne : m'.1 ≠ m.1 := fun h ↦ hm' (Subtype.ext h)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ m) hmem
    · intro hzero
      refine ⟨(polyLeEquivProjectivization b n K).symm (Projectivization.mk K c hc), ?_,
        (polyLeEquivProjectivization b n K).apply_symm_apply _⟩
      rw [polyLeEquivProjectivization_symm_mk, mem_range_polyLeInclusion_iff hab,
        coe_mvPolyLeLinearEquiv_symm_apply]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ ?_)
      by_cases hm : a < m.1.sum (fun _ k ↦ k)
      · simp [hzero m hm]
      · exact (MvPolynomial.totalDegree_monomial_le m.1 (c m)).trans (not_lt.mp hm)
  rw [hpre]
  exact isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply m).comp continuous_subtype_val) continuous_const

theorem isEmbedding_polyLeInclusion {a b : ℕ} (hab : a ≤ b) {n : ℕ} {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] :
    Topology.IsEmbedding (polyLeInclusion hab (n := n) (K := K)) := by
  let f : {g : MvPolyLe a n K // g ≠ 0} → {g : MvPolyLe b n K // g ≠ 0} :=
    fun g ↦ ⟨mvPolyLeInclusion hab n K g.1,
      (map_ne_zero_iff _ (mvPolyLeInclusion_injective hab n K)).mpr g.2⟩
  have hf_ind : Topology.IsInducing f := by
    let emb : (FinMonomLe a n → K) → (FinMonomLe b n → K) :=
      fun c m ↦ if hm : m.1.sum (fun _ k ↦ k) ≤ a then c ⟨m.1, hm⟩ else 0
    have hemb_ind : Topology.IsInducing emb := by
      refine Topology.IsInducing.of_comp
        (continuous_pi fun m : FinMonomLe b n ↦ ?_)
        (continuous_pi fun m : FinMonomLe a n ↦ continuous_apply ⟨m.1, m.2.trans hab⟩) ?_
      · by_cases hm : m.1.sum (fun _ k ↦ k) ≤ a
        · simp only [emb, hm, ↓reduceDIte]
          exact continuous_apply _
        · simp only [emb, hm, ↓reduceDIte]
          exact continuous_const
      · have hid : ((fun c : FinMonomLe b n → K ↦ fun m : FinMonomLe a n ↦
            c ⟨m.1, m.2.trans hab⟩) ∘ emb) = id := by
          ext c m
          simp [emb, m.2]
        rw [hid]
        exact Topology.IsInducing.id
    have hcomm : (mvPolyLeLinearEquiv b n K ∘ Subtype.val) ∘ f =
        emb ∘ (mvPolyLeLinearEquiv a n K ∘ Subtype.val) := by
      ext g m
      simp only [Function.comp_apply, mvPolyLeLinearEquiv_apply, mvPolyLeInclusion, f, emb]
      split_ifs with hm
      · rfl
      · exact MvPolynomial.notMem_support_iff.mp fun hmem ↦
          hm ((MvPolynomial.le_totalDegree hmem).trans g.1.2)
    have hgoal : (instTopologicalSpaceSubtype :
        TopologicalSpace {g : MvPolyLe a n K // g ≠ 0}) =
        TopologicalSpace.induced f instTopologicalSpaceSubtype := by
      rw [instTopologicalSpaceSubtype, instTopologicalSpaceSubtype,
        instTopologicalSpaceMvPolyLe, instTopologicalSpaceMvPolyLe,
        induced_compose, induced_compose,
        induced_compose (g := mvPolyLeLinearEquiv b n K) (f := Subtype.val ∘ f),
        ← Function.comp_assoc, hcomm,
        ← induced_compose (g := emb) (f := mvPolyLeLinearEquiv a n K ∘ Subtype.val),
        ← hemb_ind.eq_induced]
    exact ⟨hgoal⟩
  refine isEmbedding_of_isOpenQuotientMap_of_isInducing
    (f := f) (g := polyLeInclusion hab) (p := Projectivization.mk' K) (q := Projectivization.mk' K)
    (funext fun g ↦ by simp [polyLeInclusion, f, Projectivization.map_mk]) hf_ind
    Projectivization.isQuotientMap_mk'
    Projectivization.isOpenQuotientMap_mk' (polyLeInclusion_injective hab) fun g hg ↦ ?_
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_range, Projectivization.mk'_eq_mk] at hg ⊢
  obtain ⟨y, ⟨x, rfl⟩, hxy⟩ := hg
  rw [Projectivization.mk_eq_mk_iff] at hxy
  obtain ⟨u, hu⟩ := hxy
  refine ⟨⟨u⁻¹ • x.1, smul_ne_zero u⁻¹.ne_zero x.2⟩, Subtype.ext (Subtype.ext ?_)⟩
  have hval : x.1.1 = u • g.1.1 :=
    (congrArg (Subtype.val : MvPolyLe b n K → MvPolynomial (Fin n) K) hu).symm
  exact inv_smul_eq_iff.mpr hval

theorem compactSpace_polyLe_of_le {a b : ℕ} (hab : a ≤ b) (n : ℕ) (K : Type*) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [CompactSpace (PolyLe b n K)] :
    CompactSpace (PolyLe a n K) := by
  have hcomp : IsCompact (Set.range (polyLeInclusion hab (n := n) (K := K))) :=
    (isClosed_range_polyLeInclusion hab).isCompact
  rw [← Set.image_univ] at hcomp
  exact isCompact_univ_iff.mp
    (((isEmbedding_polyLeInclusion hab).isCompact_iff (s := Set.univ)).mpr hcomp)

/-- **Lemma 3.2** (`lem poly dec`, second part): for `1 ≤ d`, `Poly d n K` is the complement of
the image of `PolyLe (d - 1) n K` under the natural inclusion
`PolyLe (d - 1) n K ↪ PolyLe d n K`. -/
theorem poly_eq_compl_range_polyLeInclusion {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (K : Type*) [Field K] :
    Poly d n K = (Set.range (polyLeInclusion (Nat.sub_le d 1) (n := n) (K := K)))ᶜ := by
  ext p
  induction p using Projectivization.ind with
  | h f hf =>
    rw [Set.mem_compl_iff, mk_mem_poly_iff, mem_range_polyLeInclusion_iff (Nat.sub_le d 1) hf]
    have hle : f.1.totalDegree ≤ d := f.2
    omega

/-- `Poly d n K` is an open subset of `PolyLe d n K` over any Hausdorff topological field `K`. -/
theorem isOpen_poly (d n : ℕ) (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] :
    IsOpen (Poly d n K) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [poly_zero_eq_univ]
    exact isOpen_univ
  · rw [poly_eq_compl_range_polyLeInclusion hd n K]
    exact (isClosed_range_polyLeInclusion (Nat.sub_le d 1)).isOpen_compl

/-! ### 5. Projective polynomial multiplication and UFD stratification -/

/-- Binary projective multiplication `PolyLe a n K × PolyLe b n K → PolyLe (a + b) n K`. -/
noncomputable def polyLeMul {a b n : ℕ} {K : Type*} [Field K]
    (p : PolyLe a n K) (q : PolyLe b n K) : PolyLe (a + b) n K :=
  Projectivization.mk K
    ⟨p.rep.1 * q.rep.1,
      (MvPolynomial.totalDegree_mul p.rep.1 q.rep.1).trans (Nat.add_le_add p.rep.2 q.rep.2)⟩
    (Subtype.coe_ne_coe.mp (mul_ne_zero (Subtype.coe_ne_coe.mpr p.rep_ne_zero)
      (Subtype.coe_ne_coe.mpr q.rep_ne_zero)))

@[simp]
theorem polyLeMul_mk {a b n : ℕ} {K : Type*} [Field K]
    (f : MvPolyLe a n K) (hf : f ≠ 0) (g : MvPolyLe b n K) (hg : g ≠ 0) :
    polyLeMul (Projectivization.mk K f hf) (Projectivization.mk K g hg) =
      Projectivization.mk K
        ⟨f.1 * g.1, (MvPolynomial.totalDegree_mul f.1 g.1).trans (Nat.add_le_add f.2 g.2)⟩
        (Subtype.coe_ne_coe.mp (mul_ne_zero (Subtype.coe_ne_coe.mpr hf)
          (Subtype.coe_ne_coe.mpr hg))) := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K f hf
  obtain ⟨v, hv⟩ := Projectivization.exists_smul_eq_mk_rep K g hg
  rw [polyLeMul, Projectivization.mk_eq_mk_iff']
  refine ⟨u * v, Subtype.ext ?_⟩
  have hu' : (Projectivization.mk K f hf).rep.1 = (u : K) • f.1 := by
    have h1 := congrArg Subtype.val hu
    simpa [Units.smul_def] using h1.symm
  have hv' : (Projectivization.mk K g hg).rep.1 = (v : K) • g.1 := by
    have h1 := congrArg Subtype.val hv
    simpa [Units.smul_def] using h1.symm
  change ((u * v) • (f.1 * g.1)) =
    (Projectivization.mk K f hf).rep.1 * (Projectivization.mk K g hg).rep.1
  rw [hu', hv', Units.smul_def, Units.val_mul, mul_smul, smul_mul_assoc, mul_smul_comm]

private theorem continuous_finset_sum {ι α M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem coeff_mul_eq_sum_finMonomLe {a b n : ℕ} {K : Type*} [CommRing K]
    (f : MvPolyLe a n K) (g : MvPolyLe b n K) (m : Fin n →₀ ℕ) :
    (f.1 * g.1).coeff m =
      ∑ pq ∈ Finset.univ (α := FinMonomLe a n) ×ˢ Finset.univ (α := FinMonomLe b n),
        if pq.1.1 + pq.2.1 = m then f.1.coeff pq.1.1 * g.1.coeff pq.2.1 else 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun pq _ _ ↦ (pq.1.1, pq.2.1))
    (fun pq _ hne ↦ ?_)
    (fun pq₁ _ _ pq₂ _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1)
      (Subtype.ext (Prod.mk.inj h).2))
    (fun rs hrs hne ↦ ?_)
    (fun pq _ hne ↦ ?_)
  · simp only [ne_eq, ite_eq_right_iff, not_forall] at hne
    exact Finset.mem_antidiagonal.mpr hne.1
  · rw [Finset.mem_antidiagonal] at hrs
    have hmul : f.1.coeff rs.1 * g.1.coeff rs.2 ≠ 0 := hne
    have ha : rs.1.sum (fun _ k ↦ k) ≤ a :=
      (MvPolynomial.le_totalDegree
        (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul))).trans f.2
    have hb : rs.2.sum (fun _ k ↦ k) ≤ b :=
      (MvPolynomial.le_totalDegree
        (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul))).trans g.2
    refine ⟨(⟨rs.1, ha⟩, ⟨rs.2, hb⟩), Finset.mem_univ _, ?_, rfl⟩
    simp [hrs, hmul]
  · simp only [ne_eq, ite_eq_right_iff, not_forall] at hne
    simp [hne.1]

theorem continuous_polyLeMul (a b n : ℕ) (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] :
    Continuous fun pq : PolyLe a n K × PolyLe b n K ↦ polyLeMul pq.1 pq.2 := by
  have hq : IsOpenQuotientMap
      (Prod.map (Projectivization.mk' K : {f : MvPolyLe a n K // f ≠ 0} → PolyLe a n K)
        (Projectivization.mk' K : {g : MvPolyLe b n K // g ≠ 0} → PolyLe b n K)) :=
    Projectivization.isOpenQuotientMap_mk'.prodMap Projectivization.isOpenQuotientMap_mk'
  rw [← hq.continuous_comp_iff]
  have hcomp : ((fun pq : PolyLe a n K × PolyLe b n K ↦ polyLeMul pq.1 pq.2) ∘
      Prod.map (Projectivization.mk' K) (Projectivization.mk' K)) =
      fun fg : {f : MvPolyLe a n K // f ≠ 0} × {g : MvPolyLe b n K // g ≠ 0} ↦
        Projectivization.mk K
          ⟨fg.1.1.1 * fg.2.1.1,
            (MvPolynomial.totalDegree_mul fg.1.1.1 fg.2.1.1).trans
              (Nat.add_le_add fg.1.1.2 fg.2.1.2)⟩
          (Subtype.coe_ne_coe.mp (mul_ne_zero (Subtype.coe_ne_coe.mpr fg.1.2)
            (Subtype.coe_ne_coe.mpr fg.2.2))) := by
    ext ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    simp [Projectivization.mk'_eq_mk]
  rw [hcomp]
  refine Projectivization.continuous_mk ?_ _
  rw [continuous_induced_rng]
  refine continuous_pi fun m ↦ ?_
  change Continuous fun fg : {f : MvPolyLe a n K // f ≠ 0} × {g : MvPolyLe b n K // g ≠ 0} ↦
    mvPolyLeLinearEquiv (a + b) n K
      ⟨fg.1.1.1 * fg.2.1.1,
        (MvPolynomial.totalDegree_mul fg.1.1.1 fg.2.1.1).trans
          (Nat.add_le_add fg.1.1.2 fg.2.1.2)⟩ m
  have hcoeff : (fun fg : {f : MvPolyLe a n K // f ≠ 0} × {g : MvPolyLe b n K // g ≠ 0} ↦
      mvPolyLeLinearEquiv (a + b) n K
        ⟨fg.1.1.1 * fg.2.1.1,
          (MvPolynomial.totalDegree_mul fg.1.1.1 fg.2.1.1).trans
            (Nat.add_le_add fg.1.1.2 fg.2.1.2)⟩ m) =
      fun fg ↦ ∑ pq ∈ Finset.univ (α := FinMonomLe a n) ×ˢ Finset.univ (α := FinMonomLe b n),
        if pq.1.1 + pq.2.1 = m.1 then
          mvPolyLeLinearEquiv a n K fg.1.1 pq.1 * mvPolyLeLinearEquiv b n K fg.2.1 pq.2
        else 0 := by
    ext ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    simp only [mvPolyLeLinearEquiv_apply, coeff_mul_eq_sum_finMonomLe]
  rw [hcoeff]
  refine continuous_finset_sum _ fun pq _ ↦ ?_
  by_cases hpq : pq.1.1 + pq.2.1 = m.1
  · simp only [hpq, ↓reduceIte]
    exact ((continuous_apply pq.1).comp ((mvPolyLeHomeomorph a n K).continuous.comp
      (continuous_subtype_val.comp continuous_fst))).mul
      ((continuous_apply pq.2).comp ((mvPolyLeHomeomorph b n K).continuous.comp
      (continuous_subtype_val.comp continuous_snd)))
  · simp only [hpq, ↓reduceIte]
    exact continuous_const

theorem totalDegree_multiset_prod_le {n : ℕ} {K : Type*} [CommSemiring K]
    (M : Multiset (MvPolynomial (Fin n) K)) :
    M.prod.totalDegree ≤ (M.map MvPolynomial.totalDegree).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (MvPolynomial.totalDegree_mul a M.prod).trans (Nat.add_le_add_left ih _)

theorem totalDegree_multiset_prod_of_isDomain {n : ℕ} {K : Type*} [Field K]
    {M : Multiset (MvPolynomial (Fin n) K)} (hM : ∀ f ∈ M, f ≠ 0) :
    M.prod.totalDegree = (M.map MvPolynomial.totalDegree).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : a ≠ 0 := hM a (Multiset.mem_cons_self a M)
    have hM' : ∀ f ∈ M, f ≠ 0 := fun f hf ↦ hM f (Multiset.mem_cons_of_mem hf)
    have hprod : M.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ hM' 0 h0 rfl
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      MvPolynomial.totalDegree_mul_of_isDomain ha hprod, ih hM']

theorem totalDegree_finset_prod_of_isDomain {ι : Type*} (s : Finset ι) {n : ℕ} {K : Type*}
    [Field K] {f : ι → MvPolynomial (Fin n) K} (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      MvPolynomial.totalDegree_mul_of_isDomain ha0 hprod0, ih hs0]

theorem multiset_prod_ne_zero_of_isDomain {n : ℕ} {K : Type*} [Field K]
    {M : Multiset (MvPolynomial (Fin n) K)} (hM : ∀ f ∈ M, f ≠ 0) :
    M.prod ≠ 0 :=
  Multiset.prod_ne_zero fun h0 ↦ hM 0 h0 rfl

theorem isUnit_of_totalDegree_eq_zero {n : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin n) K} (hf0 : f ≠ 0) (hfdeg : f.totalDegree = 0) :
    IsUnit f := by
  have hc : f = MvPolynomial.C (f.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hfdeg
  have hc0 : f.coeff 0 ≠ 0 := by
    intro h0
    apply hf0
    rw [hc, h0, map_zero]
  exact hc ▸ (IsUnit.mk0 _ hc0).map MvPolynomial.C

theorem totalDegree_eq_zero_of_isUnit {n : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin n) K} (hu : IsUnit f) :
    f.totalDegree = 0 :=
  (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2

theorem totalDegree_units_smul_eq {n : ℕ} {K : Type*} [Field K] (u : Kˣ)
    (f : MvPolynomial (Fin n) K) :
    ((u : K) • f).totalDegree = f.totalDegree :=
  totalDegree_units_smul u f

theorem irreducible_units_smul_iff_eq {n : ℕ} {K : Type*} [Field K] (u : Kˣ)
    (f : MvPolynomial (Fin n) K) :
    Irreducible ((u : K) • f) ↔ Irreducible f :=
  irreducible_units_smul_iff u f

theorem one_le_totalDegree_of_not_isUnit {n : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin n) K} (hf0 : f ≠ 0) (hunit : ¬ IsUnit f) :
    1 ≤ f.totalDegree :=
  Nat.pos_of_ne_zero fun h0 ↦ hunit (isUnit_of_totalDegree_eq_zero hf0 h0)

theorem associated_iff_exists_units_smul {n : ℕ} {K : Type*} [Field K]
    {f g : MvPolynomial (Fin n) K} :
    Associated f g ↔ ∃ u : Kˣ, (u : K) • f = g := by
  constructor
  · rintro ⟨w, rfl⟩
    have hw0 : (w : MvPolynomial (Fin n) K) ≠ 0 := w.ne_zero
    have hwdeg : (w : MvPolynomial (Fin n) K).totalDegree = 0 :=
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp w.isUnit).2
    have hc : (w : MvPolynomial (Fin n) K) =
        MvPolynomial.C ((w : MvPolynomial (Fin n) K).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hwdeg
    have hc0 : (w : MvPolynomial (Fin n) K).coeff 0 ≠ 0 := by
      intro h0
      apply hw0
      rw [hc, h0, map_zero]
    refine ⟨Units.mk0 _ hc0, ?_⟩
    rw [Units.val_mk0, MvPolynomial.smul_eq_C_mul, ← hc, mul_comm]
  · rintro ⟨u, rfl⟩
    refine ⟨(u.map MvPolynomial.C.toMonoidHom), ?_⟩
    simp [Units.coe_map, MvPolynomial.smul_eq_C_mul, mul_comm]

theorem totalDegree_eq_of_associated {n : ℕ} {K : Type*} [Field K]
    {f g : MvPolynomial (Fin n) K} (h : Associated f g) :
    f.totalDegree = g.totalDegree := by
  obtain ⟨u, rfl⟩ := associated_iff_exists_units_smul.mp h
  exact (totalDegree_units_smul u f).symm

/-- Multiset of total degrees of irreducible factors of `f : MvPolynomial (Fin n) K`. -/
noncomputable def factorDegrees {n : ℕ} {K : Type*} [Field K]
    (f : MvPolynomial (Fin n) K) : Multiset ℕ :=
  (UniqueFactorizationMonoid.factors f).map MvPolynomial.totalDegree

/-- Definitional expansion of `factorDegrees`. -/
theorem factorDegrees_def {n : ℕ} {K : Type*} [Field K] (f : MvPolynomial (Fin n) K) :
    factorDegrees f = (UniqueFactorizationMonoid.factors f).map MvPolynomial.totalDegree :=
  rfl

theorem factorDegrees_eq_of_associated {n : ℕ} {K : Type*} [Field K]
    {f g : MvPolynomial (Fin n) K} (h : Associated f g) :
    factorDegrees f = factorDegrees g := by
  have hrel : Multiset.Rel (fun a b : MvPolynomial (Fin n) K ↦ a.totalDegree = b.totalDegree)
      (UniqueFactorizationMonoid.factors f) (UniqueFactorizationMonoid.factors g) := by
    refine (UniqueFactorizationMonoid.factors_rel_of_associated h).mono ?_
    intro a _ b _ hab
    exact totalDegree_eq_of_associated hab
  exact Multiset.rel_eq.mp (Multiset.rel_map.mpr hrel)

theorem factorDegrees_mul {n : ℕ} {K : Type*} [Field K]
    {f g : MvPolynomial (Fin n) K} (hf : f ≠ 0) (hg : g ≠ 0) :
    factorDegrees (f * g) = factorDegrees f + factorDegrees g := by
  rw [factorDegrees, factorDegrees, factorDegrees, ← Multiset.map_add]
  have hrel : Multiset.Rel (fun a b : MvPolynomial (Fin n) K ↦ a.totalDegree = b.totalDegree)
      (UniqueFactorizationMonoid.factors (f * g))
      (UniqueFactorizationMonoid.factors f + UniqueFactorizationMonoid.factors g) := by
    refine (UniqueFactorizationMonoid.factors_mul hf hg).mono ?_
    intro a _ b _ hab
    exact totalDegree_eq_of_associated hab
  exact Multiset.rel_eq.mp (Multiset.rel_map.mpr hrel)

theorem factorDegrees_finset_prod {ι : Type*} (s : Finset ι) {n : ℕ} {K : Type*} [Field K]
    {f : ι → MvPolynomial (Fin n) K} (hf : ∀ i ∈ s, f i ≠ 0) :
    factorDegrees (∏ i ∈ s, f i) = ∑ i ∈ s, factorDegrees (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [factorDegrees]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      factorDegrees_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem factorDegrees_multiset_prod {n : ℕ} {K : Type*} [Field K]
    {M : Multiset (MvPolynomial (Fin n) K)} (hM : ∀ f ∈ M, f ≠ 0) :
    factorDegrees M.prod = (M.map factorDegrees).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [factorDegrees]
  | cons a M ih =>
    have ha : a ≠ 0 := hM a (Multiset.mem_cons_self a M)
    have hM' : ∀ f ∈ M, f ≠ 0 := fun f hf ↦ hM f (Multiset.mem_cons_of_mem hf)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      factorDegrees_mul ha (multiset_prod_ne_zero_of_isDomain hM'), ih hM']

theorem factorDegrees_irreducible {n : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin n) K} (hf : Irreducible f) :
    factorDegrees f = {f.totalDegree} := by
  obtain ⟨g, hfg, hfac⟩ := UniqueFactorizationMonoid.factors_eq_singleton_of_irreducible hf
  rw [factorDegrees, hfac, Multiset.map_singleton, totalDegree_eq_of_associated hfg]

/-- Projective `m`-fold product map `Sym (PolyLe k n K) m → PolyLe (m * k) n K`. -/
noncomputable def polyLeSymProd {k m n : ℕ} {K : Type*} [Field K]
    (s : Sym (PolyLe k n K) m) : PolyLe (m * k) n K :=
  Projectivization.mk K
    ⟨(s.1.map fun p : PolyLe k n K ↦ p.rep.1).prod, by
      refine (totalDegree_multiset_prod_le _).trans ?_
      rw [Multiset.map_map]
      have hle : ((s.1.map (MvPolynomial.totalDegree ∘ fun p : PolyLe k n K ↦ p.rep.1)).sum) ≤
          (s.1.map fun _ : PolyLe k n K ↦ k).sum :=
        Multiset.sum_map_le_sum_map _ _ fun p _ ↦ p.rep.2
      simpa [s.2] using hle⟩
    (fun h0 ↦ (Multiset.prod_ne_zero fun hmem ↦ by
      obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp hmem
      exact Subtype.coe_ne_coe.mpr p.rep_ne_zero hp)
      (congrArg (Subtype.val : MvPolyLe (m * k) n K → MvPolynomial (Fin n) K) h0))

theorem polyLeSymProd_ofFn {k m n : ℕ} {K : Type*} [Field K] (f : Fin m → PolyLe k n K) :
    polyLeSymProd (Sym.ofFn f) =
      Projectivization.mk K
        ⟨∏ i : Fin m, (f i).rep.1, by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc
            (∑ i : Fin m, (f i).rep.1.totalDegree) ≤ ∑ _i : Fin m, k :=
              Finset.sum_le_sum fun i _ ↦ (f i).rep.2
            _ = m * k := by simp⟩
        (fun h0 ↦ (Finset.prod_ne_zero_iff (s := Finset.univ)).mpr (fun i _ ↦
          Subtype.coe_ne_coe.mpr (f i).rep_ne_zero)
          (congrArg (Subtype.val : MvPolyLe (m * k) n K → MvPolynomial (Fin n) K) h0)) := by
  rw [polyLeSymProd, Projectivization.mk_eq_mk_iff]
  refine ⟨1, Subtype.ext ?_⟩
  rw [one_smul]
  symm
  dsimp only
  rw [show (Sym.ofFn f).1 = ↑(List.ofFn f) from Sym.coe_ofFn f]
  simp only [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn, List.map_ofFn,
    Function.comp_def]

private def piFinSuccHomeomorph {d : ℕ} (Y : Fin (d + 1) → Type*)
    [∀ j, TopologicalSpace (Y j)] :
    (∀ j : Fin (d + 1), Y j) ≃ₜ Y 0 × (∀ j : Fin d, Y j.succ) where
  toFun a := (a 0, fun j ↦ a j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv a := by
    ext j
    exact Fin.cases rfl (fun _ ↦ rfl) j
  right_inv p := by
    ext <;> rfl
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ)
  continuous_invFun := by
    refine continuous_pi fun j ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact continuous_fst
    · exact (continuous_apply i).comp continuous_snd

private theorem isOpenQuotientMap_pi_fin {d : ℕ} {A B : Fin d → Type*}
    [∀ j, TopologicalSpace (A j)] [∀ j, TopologicalSpace (B j)]
    (f : ∀ j : Fin d, A j → B j) (hf : ∀ j : Fin d, IsOpenQuotientMap (f j)) :
    IsOpenQuotientMap (fun (a : ∀ j : Fin d, A j) (j : Fin d) ↦ f j (a j)) := by
  induction d with
  | zero =>
    exact IsOpenQuotientMap.of_isOpenMap_isQuotientMap (fun _ _ ↦ isOpen_discrete _)
      ⟨⟨Subsingleton.elim _ _⟩, fun y ↦ ⟨isEmptyElim, funext isEmptyElim⟩⟩
  | succ d ih =>
    let eDom : (∀ j : Fin (d + 1), A j) ≃ₜ A 0 × (∀ j : Fin d, A j.succ) :=
      piFinSuccHomeomorph A
    let eCod : (∀ j : Fin (d + 1), B j) ≃ₜ B 0 × (∀ j : Fin d, B j.succ) :=
      piFinSuccHomeomorph B
    have hcomm : (eCod ∘ fun (a : ∀ j : Fin (d + 1), A j) j ↦ f j (a j)) =
        Prod.map (f 0) (fun (a : ∀ j : Fin d, A j.succ) j ↦ f j.succ (a j)) ∘ eDom := rfl
    have hprod : IsOpenQuotientMap
        (Prod.map (f 0) (fun (a : ∀ j : Fin d, A j.succ) j ↦ f j.succ (a j))) :=
      (hf 0).prodMap (ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ))
    have hcomp : IsOpenQuotientMap (eCod ∘ fun (a : ∀ j : Fin (d + 1), A j) j ↦ f j (a j)) := by
      rw [hcomm]
      exact hprod.comp eDom.isOpenQuotientMap
    have hgoal : (fun (a : ∀ j : Fin (d + 1), A j) j ↦ f j (a j)) =
        eCod.symm ∘ (eCod ∘ fun a j ↦ f j (a j)) := by
      ext a
      simp
    rw [hgoal]
    exact eCod.symm.isOpenQuotientMap.comp hcomp

theorem continuous_polyLeSymProd (k m n : ℕ) (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] :
    Continuous (polyLeSymProd (k := k) (m := m) (n := n) (K := K)) := by
  let q1 : (Fin m → {f : MvPolyLe k n K // f ≠ 0}) → (Fin m → PolyLe k n K) :=
    fun v i ↦ Projectivization.mk' K (v i)
  have hq1 : IsOpenQuotientMap q1 := isOpenQuotientMap_pi_fin _ fun _ ↦
    Projectivization.isOpenQuotientMap_mk'
  let q : (Fin m → {f : MvPolyLe k n K // f ≠ 0}) → Sym (PolyLe k n K) m := Sym.ofFn ∘ q1
  have hq : IsOpenQuotientMap q := Sym.isOpenQuotientMap_ofFn.comp hq1
  refine hq.isQuotientMap.continuous_iff.mpr ?_
  have hcomp : (polyLeSymProd ∘ q) = fun v : Fin m → {f : MvPolyLe k n K // f ≠ 0} ↦
      Projectivization.mk K
        ⟨∏ i : Fin m, (v i).1.1, by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc
            (∑ i : Fin m, (v i).1.1.totalDegree) ≤ ∑ _i : Fin m, k :=
              Finset.sum_le_sum fun i _ ↦ (v i).1.2
            _ = m * k := by simp⟩
        (fun h0 ↦ (Finset.prod_ne_zero_iff (s := Finset.univ)).mpr (fun i _ ↦
          Subtype.coe_ne_coe.mpr (v i).2)
          (congrArg (Subtype.val : MvPolyLe (m * k) n K → MvPolynomial (Fin n) K) h0)) := by
    ext v
    change polyLeSymProd (Sym.ofFn (q1 v)) = _
    rw [polyLeSymProd_ofFn, Projectivization.mk_eq_mk_iff']
    choose u hu using fun i : Fin m ↦
      Projectivization.exists_smul_eq_mk_rep K (v i).1 (v i).2
    have hprod_smul : (∏ i : Fin m, (Projectivization.mk K (v i).1 (v i).2).rep.1) =
        (∏ i : Fin m, (u i : K)) • (∏ i : Fin m, (v i).1.1) := by
      calc
        (∏ i : Fin m, (Projectivization.mk K (v i).1 (v i).2).rep.1) =
            ∏ i : Fin m, ((u i : K) • (v i).1.1) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← hu i]
          rfl
        _ = (∏ i : Fin m, (u i : K)) • (∏ i : Fin m, (v i).1.1) := by
          simp_rw [MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    refine ⟨∏ i : Fin m, u i, Subtype.ext ?_⟩
    dsimp only [q1]
    simpa [Projectivization.mk'_eq_mk, Units.smul_def, Units.coe_prod] using hprod_smul.symm
  rw [hcomp]
  refine Projectivization.continuous_mk ?_ _
  rw [continuous_induced_rng]
  refine continuous_pi fun mon ↦ ?_
  clear q1 hq1 q hq hcomp
  induction m with
  | zero =>
    simpa using continuous_const
  | succ m ih =>
    let e : (Fin (m + 1) → {f : MvPolyLe k n K // f ≠ 0}) ≃ₜ
        {f : MvPolyLe k n K // f ≠ 0} × (Fin m → {f : MvPolyLe k n K // f ≠ 0}) :=
      piFinSuccHomeomorph (fun _ ↦ {f : MvPolyLe k n K // f ≠ 0})
    change Continuous fun v : Fin (m + 1) → {f : MvPolyLe k n K // f ≠ 0} ↦
      mvPolyLeLinearEquiv ((m + 1) * k) n K
        ⟨∏ i : Fin (m + 1), (v i).1.1, by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc
            (∑ i : Fin (m + 1), (v i).1.1.totalDegree) ≤ ∑ _i : Fin (m + 1), k :=
              Finset.sum_le_sum fun i _ ↦ (v i).1.2
            _ = (m + 1) * k := by simp⟩ mon
    have hsplit : (fun v : Fin (m + 1) → {f : MvPolyLe k n K // f ≠ 0} ↦
        mvPolyLeLinearEquiv ((m + 1) * k) n K
          ⟨∏ i : Fin (m + 1), (v i).1.1, by
            refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
            calc
              (∑ i : Fin (m + 1), (v i).1.1.totalDegree) ≤ ∑ _i : Fin (m + 1), k :=
                Finset.sum_le_sum fun i _ ↦ (v i).1.2
              _ = (m + 1) * k := by simp⟩ mon) =
        (fun fg : {f : MvPolyLe k n K // f ≠ 0} × (Fin m → {f : MvPolyLe k n K // f ≠ 0}) ↦
          ∑ pq ∈ Finset.univ (α := FinMonomLe k n) ×ˢ Finset.univ (α := FinMonomLe (m * k) n),
            if pq.1.1 + pq.2.1 = mon.1 then
              mvPolyLeLinearEquiv k n K fg.1.1 pq.1 *
                mvPolyLeLinearEquiv (m * k) n K ⟨∏ i : Fin m, (fg.2 i).1.1, by
                  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
                  calc
                    (∑ i : Fin m, (fg.2 i).1.1.totalDegree) ≤ ∑ _i : Fin m, k :=
                      Finset.sum_le_sum fun i _ ↦ (fg.2 i).1.2
                    _ = m * k := by simp⟩ pq.2
            else 0) ∘ (fun v : Fin (m + 1) → {f : MvPolyLe k n K // f ≠ 0} ↦
              (v 0, fun j ↦ v j.succ)) := by
      ext v
      dsimp only [Function.comp_apply]
      simp only [Fin.prod_univ_succ, mvPolyLeLinearEquiv_apply]
      exact coeff_mul_eq_sum_finMonomLe (v 0).1 ⟨∏ i : Fin m, (v i.succ).1.1, by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc
          (∑ i : Fin m, (v i.succ).1.1.totalDegree) ≤ ∑ _i : Fin m, k :=
            Finset.sum_le_sum fun i _ ↦ (v i.succ).1.2
          _ = m * k := by simp⟩ mon.1
    rw [hsplit]
    refine Continuous.comp ?_ e.continuous
    refine continuous_finset_sum _ fun pq _ ↦ ?_
    by_cases hpq : pq.1.1 + pq.2.1 = mon.1
    · simp only [hpq, ↓reduceIte]
      exact ((continuous_apply pq.1).comp ((mvPolyLeHomeomorph k n K).continuous.comp
        (continuous_subtype_val.comp continuous_fst))).mul ((ih pq.2).comp continuous_snd)
    · simp only [hpq, ↓reduceIte]
      exact continuous_const

theorem partition_sum_count_mul_succ {d : ℕ} (μ : Nat.Partition d) :
    (∑ j : Fin d, μ.parts.count (j.1 + 1) * (j.1 + 1)) = d := by
  let S : Finset ℕ := (Finset.univ : Finset (Fin d)).image (fun j : Fin d ↦ j.1 + 1)
  have hmem : μ.parts.toFinset ⊆ S := by
    intro k hk
    have hk' : k ∈ μ.parts := Multiset.mem_toFinset.mp hk
    have hpos : 0 < k := μ.parts_pos hk'
    have hle : k ≤ d := μ.le_of_mem_parts hk'
    exact Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  have hinj : Set.InjOn (fun j : Fin d ↦ j.1 + 1) (Finset.univ : Finset (Fin d)) := by
    intro j₁ _ j₂ _ h
    dsimp at h
    exact Fin.ext (by omega)
  calc
    (∑ j : Fin d, μ.parts.count (j.1 + 1) * (j.1 + 1))
      = ∑ k ∈ S, μ.parts.count k * k := by
          dsimp only [S]
          exact (Finset.sum_image (f := fun k : ℕ ↦ μ.parts.count k * k) hinj).symm
    _ = ∑ k ∈ μ.parts.toFinset, μ.parts.count k * k := by
        refine (Finset.sum_subset hmem fun k _ hk ↦ ?_).symm
        rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hk), zero_mul]
    _ = (Multiset.map (id : ℕ → ℕ) μ.parts).sum :=
        (Finset.sum_multiset_map_count μ.parts (id : ℕ → ℕ)).symm
    _ = d := by
        rw [Multiset.map_id]
        exact μ.parts_sum

theorem partition_sum_count {d : ℕ} (μ : Nat.Partition d) :
    (∑ j : Fin d, μ.parts.count (j.1 + 1)) = μ.parts.card := by
  let S : Finset ℕ := (Finset.univ : Finset (Fin d)).image (fun j : Fin d ↦ j.1 + 1)
  have hmem : μ.parts.toFinset ⊆ S := by
    intro k hk
    have hk' : k ∈ μ.parts := Multiset.mem_toFinset.mp hk
    have hpos : 0 < k := μ.parts_pos hk'
    have hle : k ≤ d := μ.le_of_mem_parts hk'
    exact Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  have hinj : Set.InjOn (fun j : Fin d ↦ j.1 + 1) (Finset.univ : Finset (Fin d)) := by
    intro j₁ _ j₂ _ h
    dsimp at h
    exact Fin.ext (by omega)
  calc
    (∑ j : Fin d, μ.parts.count (j.1 + 1))
      = ∑ k ∈ S, μ.parts.count k := by
          dsimp only [S]
          exact (Finset.sum_image (f := fun k : ℕ ↦ μ.parts.count k) hinj).symm
    _ = ∑ k ∈ μ.parts.toFinset, μ.parts.count k := by
        refine (Finset.sum_subset hmem fun k _ hk ↦ ?_).symm
        exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hk)
    _ = (Multiset.map (fun _ : ℕ ↦ (1 : ℕ)) μ.parts).sum := by
        simp
    _ = μ.parts.card := by simp

/-- The ambient compact product space `∏_{j=1}^d Sym^{m_j(μ)}(PolyLe j n K)` attached to a
partition `μ` of `d`. -/
abbrev PartitionPolySpace (d n : ℕ) (K : Type*) [Field K] (μ : Nat.Partition d) : Type _ :=
  ∀ j : Fin d, Sym (PolyLe (j.1 + 1) n K) (μ.parts.count (j.1 + 1))

/-- The product of symmetric powers of irreducibles `∏_{j=1}^d Sym^{m_j(μ)}(Irr j n K)` attached
to a partition `μ` of `d`. -/
abbrev PartitionIrrSpace (d n : ℕ) (K : Type*) [Field K] (μ : Nat.Partition d) : Type _ :=
  ∀ j : Fin d, Sym (Irr (j.1 + 1) n K) (μ.parts.count (j.1 + 1))

/-- Natural embedding of `PartitionIrrSpace d n K μ` into `PartitionPolySpace d n K μ`. -/
def partitionIrrToPoly {d n : ℕ} {K : Type*} [Field K] {μ : Nat.Partition d}
    (tuple : PartitionIrrSpace d n K μ) : PartitionPolySpace d n K μ :=
  fun j ↦ (tuple j).map Subtype.val

@[simp]
theorem partitionIrrToPoly_apply {d n : ℕ} {K : Type*} [Field K] {μ : Nat.Partition d}
    (tuple : PartitionIrrSpace d n K μ) (j : Fin d) :
    partitionIrrToPoly tuple j = (tuple j).map Subtype.val :=
  rfl

theorem partitionIrrToPoly_injective {d n : ℕ} {K : Type*} [Field K] {μ : Nat.Partition d} :
    Function.Injective (partitionIrrToPoly (d := d) (n := n) (K := K) (μ := μ)) := by
  intro t₁ t₂ h
  ext1 j
  exact Sym.map_injective Subtype.val_injective _ (congr_fun h j)

theorem isEmbedding_partitionIrrToPoly {d n : ℕ} {K : Type*} [Field K] [TopologicalSpace K]
    (μ : Nat.Partition d) :
    Topology.IsEmbedding (partitionIrrToPoly (d := d) (n := n) (K := K) (μ := μ)) := by
  refine Topology.IsEmbedding.piMap fun j ↦ ?_
  refine isEmbedding_of_isOpenQuotientMap_of_isInducing
    (f := fun g : Fin (μ.parts.count (j.1 + 1)) → Irr (j.1 + 1) n K ↦ fun i ↦ (g i).1)
    (g := Sym.map Subtype.val) (p := Sym.ofFn) (q := Sym.ofFn) (Sym.map_comp_ofFn Subtype.val)
    (Topology.IsEmbedding.piMap fun _ ↦ Topology.IsEmbedding.subtypeVal).isInducing
    Sym.isQuotientMap_ofFn Sym.isOpenQuotientMap_ofFn
    (Sym.map_injective Subtype.val_injective _) fun g hg ↦ ?_
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_range] at hg ⊢
  obtain ⟨s, ⟨u, rfl⟩, hgs⟩ := hg
  obtain ⟨σ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.mp hgs
  exact ⟨u ∘ σ, rfl⟩

/-- Projective polynomial multiplication on `PartitionPolySpace d n K μ → PolyLe d n K`. -/
noncomputable def partitionPolyMul {d n : ℕ} {K : Type*} [Field K] {μ : Nat.Partition d}
    (tuple : PartitionPolySpace d n K μ) : PolyLe d n K :=
  Projectivization.mk K
    ⟨∏ j : Fin d, (polyLeSymProd (tuple j)).rep.1, by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc
        (∑ j : Fin d, (polyLeSymProd (tuple j)).rep.1.totalDegree)
          ≤ ∑ j : Fin d, μ.parts.count (j.1 + 1) * (j.1 + 1) :=
            Finset.sum_le_sum fun j _ ↦ (polyLeSymProd (tuple j)).rep.2
        _ = d := partition_sum_count_mul_succ μ⟩
    (fun h0 ↦ (Finset.prod_ne_zero_iff (s := Finset.univ)).mpr (fun j _ ↦
      Subtype.coe_ne_coe.mpr (polyLeSymProd (tuple j)).rep_ne_zero)
      (congrArg (Subtype.val : MvPolyLe d n K → MvPolynomial (Fin n) K) h0))

private theorem continuous_fin_projectivization_prod {d n : ℕ} {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (deg : Fin d → ℕ) (D : ℕ) (hD : ∑ j : Fin d, deg j = D) :
    Continuous fun w : ∀ j : Fin d, PolyLe (deg j) n K ↦
      Projectivization.mk K
        ⟨∏ j : Fin d, (w j).rep.1, by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc
            (∑ j : Fin d, (w j).rep.1.totalDegree) ≤ ∑ j : Fin d, deg j :=
              Finset.sum_le_sum fun j _ ↦ (w j).rep.2
            _ = D := hD⟩
        (fun h0 ↦ (Finset.prod_ne_zero_iff (s := Finset.univ)).mpr (fun j _ ↦
          Subtype.coe_ne_coe.mpr (w j).rep_ne_zero)
          (congrArg (Subtype.val : MvPolyLe D n K → MvPolynomial (Fin n) K) h0)) := by
  let q : (∀ j : Fin d, {f : MvPolyLe (deg j) n K // f ≠ 0}) →
      (∀ j : Fin d, PolyLe (deg j) n K) :=
    fun v j ↦ Projectivization.mk' K (v j)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_pi_fin _ fun _ ↦
    Projectivization.isOpenQuotientMap_mk'
  refine hq.isQuotientMap.continuous_iff.mpr ?_
  have hcomp : ((fun w : ∀ j : Fin d, PolyLe (deg j) n K ↦
      Projectivization.mk K
        ⟨∏ j : Fin d, (w j).rep.1, by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc
            (∑ j : Fin d, (w j).rep.1.totalDegree) ≤ ∑ j : Fin d, deg j :=
              Finset.sum_le_sum fun j _ ↦ (w j).rep.2
            _ = D := hD⟩
        (fun h0 ↦ (Finset.prod_ne_zero_iff (s := Finset.univ)).mpr (fun j _ ↦
          Subtype.coe_ne_coe.mpr (w j).rep_ne_zero)
          (congrArg (Subtype.val : MvPolyLe D n K → MvPolynomial (Fin n) K) h0))) ∘ q) =
      fun v : ∀ j : Fin d, {f : MvPolyLe (deg j) n K // f ≠ 0} ↦
        Projectivization.mk K
          ⟨∏ j : Fin d, (v j).1.1, by
            refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
            calc
              (∑ j : Fin d, (v j).1.1.totalDegree) ≤ ∑ j : Fin d, deg j :=
                Finset.sum_le_sum fun j _ ↦ (v j).1.2
              _ = D := hD⟩
          (fun h0 ↦ (Finset.prod_ne_zero_iff (s := Finset.univ)).mpr (fun j _ ↦
            Subtype.coe_ne_coe.mpr (v j).2)
            (congrArg (Subtype.val : MvPolyLe D n K → MvPolynomial (Fin n) K) h0)) := by
    ext v
    simp only [Function.comp_apply, Projectivization.mk_eq_mk_iff']
    choose u hu using fun j : Fin d ↦
      Projectivization.exists_smul_eq_mk_rep K (v j).1 (v j).2
    have hprod_smul : (∏ j : Fin d, (Projectivization.mk K (v j).1 (v j).2).rep.1) =
        (∏ j : Fin d, (u j : K)) • (∏ j : Fin d, (v j).1.1) := by
      calc
        (∏ j : Fin d, (Projectivization.mk K (v j).1 (v j).2).rep.1) =
            ∏ j : Fin d, ((u j : K) • (v j).1.1) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← hu j]
          rfl
        _ = (∏ j : Fin d, (u j : K)) • (∏ j : Fin d, (v j).1.1) := by
          simp_rw [MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    refine ⟨∏ j : Fin d, u j, Subtype.ext ?_⟩
    dsimp only [q]
    simpa [Projectivization.mk'_eq_mk, Units.smul_def, Units.coe_prod] using hprod_smul.symm
  rw [hcomp]
  refine Projectivization.continuous_mk ?_ _
  rw [continuous_induced_rng]
  refine continuous_pi fun mon ↦ ?_
  clear q hq hcomp
  induction d generalizing D with
  | zero =>
    simpa using continuous_const
  | succ d ih =>
    let D' : ℕ := ∑ j : Fin d, deg j.succ
    have hD' : deg 0 + D' = D := by
      simpa [D', Fin.sum_univ_succ] using hD
    let e : (∀ j : Fin (d + 1), {f : MvPolyLe (deg j) n K // f ≠ 0}) ≃ₜ
        {f : MvPolyLe (deg 0) n K // f ≠ 0} ×
          (∀ j : Fin d, {f : MvPolyLe (deg j.succ) n K // f ≠ 0}) :=
      piFinSuccHomeomorph (fun j ↦ {f : MvPolyLe (deg j) n K // f ≠ 0})
    change Continuous fun v : ∀ j : Fin (d + 1), {f : MvPolyLe (deg j) n K // f ≠ 0} ↦
      mvPolyLeLinearEquiv D n K
        ⟨∏ j : Fin (d + 1), (v j).1.1, by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc
            (∑ j : Fin (d + 1), (v j).1.1.totalDegree) ≤ ∑ j : Fin (d + 1), deg j :=
              Finset.sum_le_sum fun j _ ↦ (v j).1.2
            _ = D := hD⟩ mon
    have hsplit : (fun v : ∀ j : Fin (d + 1), {f : MvPolyLe (deg j) n K // f ≠ 0} ↦
        mvPolyLeLinearEquiv D n K
          ⟨∏ j : Fin (d + 1), (v j).1.1, by
            refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
            calc
              (∑ j : Fin (d + 1), (v j).1.1.totalDegree) ≤ ∑ j : Fin (d + 1), deg j :=
                Finset.sum_le_sum fun j _ ↦ (v j).1.2
              _ = D := hD⟩ mon) =
        (fun fg : {f : MvPolyLe (deg 0) n K // f ≠ 0} ×
            (∀ j : Fin d, {f : MvPolyLe (deg j.succ) n K // f ≠ 0}) ↦
          ∑ pq ∈ Finset.univ (α := FinMonomLe (deg 0) n) ×ˢ Finset.univ (α := FinMonomLe D' n),
            if pq.1.1 + pq.2.1 = mon.1 then
              mvPolyLeLinearEquiv (deg 0) n K fg.1.1 pq.1 *
                mvPolyLeLinearEquiv D' n K ⟨∏ j : Fin d, (fg.2 j).1.1, by
                  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
                  exact Finset.sum_le_sum fun j _ ↦ (fg.2 j).1.2⟩ pq.2
            else 0) ∘ (fun v : ∀ j : Fin (d + 1), {f : MvPolyLe (deg j) n K // f ≠ 0} ↦
              (v 0, fun j ↦ v j.succ)) := by
      ext v
      dsimp only [Function.comp_apply]
      simp only [Fin.prod_univ_succ, mvPolyLeLinearEquiv_apply]
      exact coeff_mul_eq_sum_finMonomLe (v 0).1 ⟨∏ j : Fin d, (v j.succ).1.1, by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        exact Finset.sum_le_sum fun j _ ↦ (v j.succ).1.2⟩ mon.1
    rw [hsplit]
    refine Continuous.comp ?_ e.continuous
    refine continuous_finset_sum _ fun pq _ ↦ ?_
    by_cases hpq : pq.1.1 + pq.2.1 = mon.1
    · simp only [hpq, ↓reduceIte]
      exact ((continuous_apply pq.1).comp ((mvPolyLeHomeomorph (deg 0) n K).continuous.comp
        (continuous_subtype_val.comp continuous_fst))).mul
        ((ih (fun j ↦ deg j.succ) D' rfl pq.2).comp continuous_snd)
    · simp only [hpq, ↓reduceIte]
      exact continuous_const

theorem continuous_partitionPolyMul (d n : ℕ) (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] (μ : Nat.Partition d) :
    Continuous (partitionPolyMul (d := d) (n := n) (K := K) (μ := μ)) := by
  have h1 := continuous_fin_projectivization_prod (n := n) (K := K)
    (fun j : Fin d ↦ μ.parts.count (j.1 + 1) * (j.1 + 1)) d (partition_sum_count_mul_succ μ)
  have h2 : Continuous fun tuple : PartitionPolySpace d n K μ ↦
      fun j : Fin d ↦ polyLeSymProd (tuple j) :=
    continuous_pi fun j ↦ (continuous_polyLeSymProd _ _ _ _).comp (continuous_apply j)
  exact h1.comp h2

end Papers.arxiv_2011_05572
