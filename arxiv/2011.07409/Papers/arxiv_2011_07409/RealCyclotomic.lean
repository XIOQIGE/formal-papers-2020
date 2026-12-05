module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Mishra, Rene Schoof, Lawrence C.
   Washington, "Class groups of real cyclotomic fields", arXiv:2011.07409v1,
   https://arxiv.org/abs/2011.07409, DOI: https://doi.org/10.1007/s00605-020-01499-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.ClassGroup.Basic
public import TauCeti.FieldTheory.Galois.Abelian.Basic
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RamifiedPrimes
public import TauCeti.RingTheory.ClassGroup.RelNorm

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Maximal Real Cyclotomic Fields

This module defines the maximal real subfield $\mathbb{Q}(\zeta_n)^+ = \mathbb{Q}(\zeta_n +
\zeta_n^{-1})$ of `CyclotomicField n ℚ` for an arbitrary positive integer $n \ge 1$ (`[NeZero n]`)
and establishes its Galois-theoretic, ramification, and class-group norm properties needed for
Mishra–Schoof–Washington (*Class groups of real cyclotomic fields*, `arXiv:2011.07409v1`).

## Main declarations

* `Papers.arxiv_2011_07409.realCyclotomicField`: the maximal real subfield $\mathbb{Q}(\zeta_n)^+$
  of `CyclotomicField n ℚ`, defined as the fixed field of complex conjugation $\zeta_n \mapsto
  \zeta_n^{-1}$.
* `Papers.arxiv_2011_07409.realCyclotomicField_eq_adjoin_zeta_add_inv`: proves that
  `realCyclotomicField n` equals $\mathbb{Q}(\zeta_n + \zeta_n^{-1})$.
* `Papers.arxiv_2011_07409.galRealCyclotomicEquivQuotNegOne`: identifies
  $\mathrm{Gal}(\mathbb{Q}(\zeta_n)^+ / \mathbb{Q})$ with $(\mathbb{Z}/n\mathbb{Z})^\times /
  \{\pm 1\}$.
* `Papers.arxiv_2011_07409.finrank_realCyclotomicField`: computes $[\mathbb{Q}(\zeta_n)^+ :
  \mathbb{Q}] = \varphi(n) / 2$ for $n \ge 3$.
* `Papers.arxiv_2011_07409.isUnramifiedAt_realCyclotomicField_of_not_dvd`: proves that
  $\mathbb{Q}(\zeta_n)^+ / \mathbb{Q}$ is unramified at every prime $p \nmid n$.
* `Papers.arxiv_2011_07409.surjective_relNorm_oddPart_realCyclotomic`: transfers any
  odd-order element of $\mathrm{Cl}(\mathbb{Q}(\zeta_n)^+)$ to an odd-order preimage in
  $\mathrm{Cl}(\mathbb{Q}(\zeta_n))$ via the relative norm map.

## Source correspondence

* `main.tex`:
  * Section 1 (`lines 75–77`): unramifiedness of $\mathbb{Q}(\zeta_n)^+ / \mathbb{Q}$ at primes
    outside $n$.
  * Section 3 (`lines 166–168`): norm transfer of odd-order subgroups from
    $\mathrm{Cl}(\mathbb{Q}(\zeta_n))$ to $\mathrm{Cl}(\mathbb{Q}(\zeta_n)^+)$.
  * Section 6, Corollary 9 (`lines 333–340`): Galois group
    $\mathrm{Gal}(\mathbb{Q}(\zeta_f + \zeta_f^{-1}) / \mathbb{Q}) \simeq
    (\mathbb{Z}/f\mathbb{Z})^\times / \{\pm 1\}$.
-/

public section

open IntermediateField IsDedekindDomain NumberField
open IsCyclotomicExtension.Rat TauCeti TauCeti.IsCyclotomicExtension.Rat
open scoped NumberField

namespace Papers.arxiv_2011_07409

/-- The complex conjugation automorphism $\zeta_n \mapsto \zeta_n^{-1}$ of `CyclotomicField n ℚ`,
corresponding to $-1 \in (\mathbb{Z}/n\mathbb{Z})^\times$. -/
noncomputable def cyclotomicConjAut (n : ℕ) [NeZero n] : Gal(CyclotomicField n ℚ/ℚ) :=
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  (galEquivZMod n (CyclotomicField n ℚ)).symm (-1)

/-- The maximal real subfield $\mathbb{Q}(\zeta_n)^+$ of `CyclotomicField n ℚ`, defined as the
fixed field of `cyclotomicConjAut n`. -/
noncomputable def realCyclotomicField (n : ℕ) [NeZero n] :
    IntermediateField ℚ (CyclotomicField n ℚ) :=
  IntermediateField.fixedField (Subgroup.zpowers (cyclotomicConjAut n))

/-- Membership in `realCyclotomicField n` is invariance under complex conjugation. -/
@[simp]
theorem mem_realCyclotomicField_iff (n : ℕ) [NeZero n] (x : CyclotomicField n ℚ) :
    x ∈ realCyclotomicField n ↔ cyclotomicConjAut n x = x := by
  rw [realCyclotomicField, IntermediateField.mem_fixedField_zpowers_iff]

/-- Complex embeddings intertwine `cyclotomicConjAut n` with complex conjugation on `ℂ`. -/
@[simp]
theorem complexEmbedding_cyclotomicConjAut (n : ℕ) [NeZero n]
    (φ : CyclotomicField n ℚ →+* ℂ) (x : CyclotomicField n ℚ) :
    φ (cyclotomicConjAut n x) = starRingEnd ℂ (φ x) := by
  let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  exact complexEmbedding_galEquivZMod_symm_neg_one_apply n φ x

section Basic

variable (n : ℕ) [NeZero n]

private lemma cyclotomicConjAut_zeta :
    let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
      CyclotomicField.isCyclotomicExtension n ℚ
    cyclotomicConjAut n (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) =
      (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ))⁻¹ := by
  intro hInst
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := hInst
  let z := IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)
  let φ : CyclotomicField n ℚ →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  rw [cyclotomicConjAut, map_inv₀]
  have hlem := complexEmbedding_galEquivZMod_symm_neg_one_apply (n := n)
    (K := CyclotomicField n ℚ) φ z
  have hz : (φ z) ^ n = 1 := by
    rw [← map_pow, (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)).pow_eq_one,
      map_one]
  exact hlem.trans (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz (NeZero.ne n))).symm

private lemma orderOf_cyclotomicConjAut_eq_two (hn : 3 ≤ n) :
    orderOf (cyclotomicConjAut n) = 2 := by
  let K := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have hord : orderOf (cyclotomicConjAut n) = orderOf (-1 : (ZMod n)ˣ) := by
    rw [cyclotomicConjAut]
    exact MulEquiv.orderOf_eq _ _
  rw [hord]
  have hsq : (-1 : (ZMod n)ˣ) ^ 2 = 1 := by simp
  have hne : (-1 : (ZMod n)ˣ) ≠ 1 := by
    intro h
    have hval := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at hval
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      push_cast
      linear_combination -hval
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  exact orderOf_eq_prime hsq hne

private lemma cyclotomicConjAut_eq_one_of_le_two (hn : n ≤ 2) : cyclotomicConjAut n = 1 := by
  have h2_dvd : n ∣ 2 := by
    have : 0 < n := NeZero.pos n
    interval_cases n <;> decide
  let K := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  rw [cyclotomicConjAut, MulEquiv.symm_apply_eq, map_one]
  ext
  simp only [Units.val_neg, Units.val_one]
  have h2 : ((2 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff 2 n).mpr h2_dvd
  push_cast at h2
  linear_combination -h2

/-- The maximal real cyclotomic field `realCyclotomicField n` is a number field. -/
instance instNumberField_realCyclotomicField : NumberField (realCyclotomicField n) :=
  NumberField.of_module_finite ℚ (realCyclotomicField n)

/-- The maximal real cyclotomic field `realCyclotomicField n` is abelian Galois over `ℚ`. -/
instance instIsAbelianGalois_realCyclotomicField : IsAbelianGalois ℚ (realCyclotomicField n) := by
  let K := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have _ : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {n} ℚ K
  exact IsAbelianGalois.tower_bot ℚ (realCyclotomicField n) K

/-- The maximal real cyclotomic field `realCyclotomicField n` is Galois over `ℚ`. -/
instance instIsGalois_realCyclotomicField : IsGalois ℚ (realCyclotomicField n) :=
  inferInstance

/-- The maximal real cyclotomic field `realCyclotomicField n` is totally real. -/
instance instIsTotallyReal_realCyclotomicField : IsTotallyReal (realCyclotomicField n) := by
  let K := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have hsub : (realCyclotomicField n).toSubfield = maximalRealSubfield K :=
    toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one n K
  let e : (realCyclotomicField n : Type) ≃+* (maximalRealSubfield K : Type) :=
    RingEquiv.subfieldCongr hsub
  exact IsTotallyReal.ofRingEquiv e.symm

/-- The relative degree `[ℚ(ζ_n) : ℚ(ζ_n)⁺]` divides `2`. -/
theorem finrank_over_realCyclotomicField_dvd_two :
    Module.finrank (realCyclotomicField n) (CyclotomicField n ℚ) ∣ 2 := by
  let K := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  rw [realCyclotomicField, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
  by_cases hn : 3 ≤ n
  · rw [orderOf_cyclotomicConjAut_eq_two n hn]
  · have hle : n ≤ 2 := by omega
    rw [cyclotomicConjAut_eq_one_of_le_two n hle, orderOf_one]
    exact one_dvd 2

/-- For $n \ge 3$, $[\mathbb{Q}(\zeta_n) : \mathbb{Q}(\zeta_n)^+] = 2$. -/
theorem finrank_over_realCyclotomicField (hn : 3 ≤ n) :
    Module.finrank (realCyclotomicField n) (CyclotomicField n ℚ) = 2 := by
  let K := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  rw [realCyclotomicField, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
    orderOf_cyclotomicConjAut_eq_two n hn]

/-- For $n \ge 3$, $[\mathbb{Q}(\zeta_n)^+ : \mathbb{Q}] = \varphi(n) / 2$. -/
theorem finrank_realCyclotomicField (hn : 3 ≤ n) :
    Module.finrank ℚ (realCyclotomicField n) = n.totient / 2 := by
  let K := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have hmul := Module.finrank_mul_finrank ℚ (realCyclotomicField n) K
  have hK : Module.finrank ℚ K = n.totient :=
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  rw [finrank_over_realCyclotomicField n hn, hK] at hmul
  omega

/-- The maximal real subfield $\mathbb{Q}(\zeta_n)^+$ coincides with the simple extension
$\mathbb{Q}(\zeta_n + \zeta_n^{-1})$. -/
theorem realCyclotomicField_eq_adjoin_zeta_add_inv :
    let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
      CyclotomicField.isCyclotomicExtension n ℚ
    realCyclotomicField n =
      IntermediateField.adjoin ℚ
        {IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ) +
          (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ))⁻¹} := by
  intro _
  let K := CyclotomicField n ℚ
  let ζ : K := IsCyclotomicExtension.zeta n ℚ K
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ {ζ + ζ⁻¹}
  have hle : L ≤ realCyclotomicField n := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    rw [realCyclotomicField, SetLike.mem_coe, IntermediateField.mem_fixedField_zpowers_iff]
    have hconj : cyclotomicConjAut n ζ = ζ⁻¹ := cyclotomicConjAut_zeta n
    rw [map_add, map_inv₀, hconj, inv_inv, add_comm]
  have htop : IntermediateField.adjoin L ({ζ} : Set K) = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.top_toSubalgebra]
    have h1 := IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := n) (A := ℚ) (B := K)
      (IsCyclotomicExtension.zeta_spec n ℚ K)
    rw [← top_le_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ ({ζ} : Set K) := h1 ▸ Algebra.mem_top
    refine Algebra.adjoin_induction
      (fun y hy ↦ IntermediateField.subset_adjoin L ({ζ} : Set K) hy)
      (fun r ↦ Subalgebra.algebraMap_mem _ (algebraMap ℚ L r))
      (fun a b _ _ ha hb ↦ Subalgebra.add_mem _ ha hb)
      (fun a b _ _ ha hb ↦ Subalgebra.mul_mem _ ha hb) hx
  have hζ_ne : ζ ≠ 0 := (IsCyclotomicExtension.zeta_spec n ℚ K).ne_zero (NeZero.ne n)
  let α : L := ⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin ℚ {ζ + ζ⁻¹} (Set.mem_singleton _)⟩
  let p : Polynomial L := Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X + 1
  have hp_monic : p.Monic := by
    dsimp only [p]
    monicity!
  have hp_eval : Polynomial.aeval ζ p = 0 := by
    simp only [p, α, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, IntermediateField.algebraMap_apply, map_one]
    have hmul : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hζ_ne
    linear_combination -hmul
  have hfin_L_K : Module.finrank L K ≤ 2 := by
    have hdeg : (minpoly L ζ).natDegree ≤ 2 := by
      have hdvd := minpoly.dvd L ζ hp_eval
      have hle_deg := Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero
      have hp_deg : p.natDegree ≤ 2 := by
        dsimp only [p]
        compute_degree!
      omega
    have hζ_int : IsIntegral L ζ := ⟨p, hp_monic, hp_eval⟩
    let hpb := IntermediateField.adjoin.powerBasis hζ_int
    have hdim : Module.finrank L (IntermediateField.adjoin L ({ζ} : Set K)) =
        (minpoly L ζ).natDegree := by
      rw [hpb.finrank]
      exact IntermediateField.adjoin.powerBasis_dim hζ_int
    have heq_top : Module.finrank L (IntermediateField.adjoin L ({ζ} : Set K)) =
        Module.finrank L K :=
      LinearEquiv.finrank_eq
        ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
    omega
  let _ : Algebra L (realCyclotomicField n) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower L (realCyclotomicField n) K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hmul_rank := Module.finrank_mul_finrank L (realCyclotomicField n) K
  have hpos1 : 0 < Module.finrank L (realCyclotomicField n) := Module.finrank_pos
  have hpos2 : 0 < Module.finrank (realCyclotomicField n) K := Module.finrank_pos
  have hrank_eq_one : Module.finrank L (realCyclotomicField n) = 1 := by
    by_cases hn3 : 3 ≤ n
    · have h2 := finrank_over_realCyclotomicField n hn3
      rw [h2] at hmul_rank
      omega
    · have hn12 : n = 1 ∨ n = 2 := by
        have := NeZero.pos n
        omega
      have htot1 : n.totient = 1 := by
        rcases hn12 with rfl | rfl <;> decide
      have hK1 : Module.finrank ℚ K = 1 := by
        rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)),
          htot1]
      have hLK1 : Module.finrank L K = 1 := by
        have hq := Module.finrank_mul_finrank ℚ L K
        exact Nat.eq_one_of_mul_eq_one_left (hq.trans hK1)
      exact Nat.eq_one_of_mul_eq_one_right (hmul_rank.trans hLK1)
  have htop_sub : (⊤ : IntermediateField L (realCyclotomicField n)) = ⊥ :=
    (IntermediateField.eq_of_le_of_finrank_eq le_top
      (by rw [IntermediateField.finrank_bot, IntermediateField.finrank_top', hrank_eq_one])).symm
  refine le_antisymm (fun x hx ↦ ?_) hle
  have hx' : (⟨x, hx⟩ : realCyclotomicField n) ∈
      (⊥ : IntermediateField L (realCyclotomicField n)) := by
    rw [← htop_sub]
    exact IntermediateField.mem_top
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx'
  have hy_val : ((y : K)) = x := congrArg Subtype.val hy
  rw [← hy_val]
  exact y.2

/-- The Galois group of $\mathbb{Q}(\zeta_n)^+ / \mathbb{Q}$ is isomorphic to
$(\mathbb{Z}/n\mathbb{Z})^\times / \{\pm 1\}$. -/
noncomputable def galRealCyclotomicEquivQuotNegOne :
    Gal(realCyclotomicField n/ℚ) ≃*
      (ZMod n)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod n)ˣ) := by
  let K := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have _ : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {n} ℚ K
  let N : Subgroup Gal(K/ℚ) := Subgroup.zpowers (cyclotomicConjAut n)
  have _ : N.Normal := inferInstance
  have hfix : (realCyclotomicField n).fixingSubgroup = N :=
    IntermediateField.fixingSubgroup_fixedField N
  let res : Gal(K/ℚ) →* Gal(realCyclotomicField n/ℚ) :=
    AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) (realCyclotomicField n)
  have hker : res.ker = N := by
    ext σ
    simp only [res, MonoidHom.mem_ker, AlgEquiv.ext_iff, AlgEquiv.restrictNormalHom_apply,
      AlgEquiv.one_apply, Subtype.ext_iff]
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h ⟨x, hx⟩ ↦ h x hx⟩
  let e1 : Gal(K/ℚ) ⧸ res.ker ≃* Gal(realCyclotomicField n/ℚ) :=
    QuotientGroup.quotientKerEquivOfSurjective res (AlgEquiv.restrictNormalHom_surjective K)
  let e2 : Gal(K/ℚ) ⧸ N ≃* Gal(K/ℚ) ⧸ res.ker :=
    QuotientGroup.quotientMulEquivOfEq hker.symm
  let φ : (ZMod n)ˣ →* Gal(K/ℚ) ⧸ N :=
    (QuotientGroup.mk' N).comp (galEquivZMod n K).symm.toMonoidHom
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective N).comp (galEquivZMod n K).symm.surjective
  have hφ_ker : φ.ker = Subgroup.zpowers (-1 : (ZMod n)ˣ) := by
    ext u
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk ((galEquivZMod n K).symm u) = 1 ↔ u ∈ Subgroup.zpowers (-1 : (ZMod n)ˣ)
    rw [QuotientGroup.eq_one_iff]
    change (galEquivZMod n K).symm u ∈ Subgroup.zpowers (cyclotomicConjAut n) ↔
      u ∈ Subgroup.zpowers (-1 : (ZMod n)ˣ)
    rw [Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply (galEquivZMod n K).symm.injective
      rw [map_zpow]
      exact hk
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← hk, map_zpow]
      rfl
  let e3 : (ZMod n)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod n)ˣ) ≃* Gal(K/ℚ) ⧸ N :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  exact (e3.trans (e2.trans e1)).symm

/-- Every prime $p \nmid n$ is unramified in $\mathbb{Q}(\zeta_n)^+ / \mathbb{Q}$. -/
theorem isUnramifiedAt_realCyclotomicField_of_not_dvd {p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n)
    (w : HeightOneSpectrum (𝓞 (realCyclotomicField n)))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Algebra.IsUnramifiedAt ℤ w.asIdeal := by
  let K := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  obtain ⟨Q, hQ_prime, hQ_over⟩ := w.asIdeal.nonempty_primesOver (S := 𝓞 K)
  have _ : Q.IsPrime := hQ_prime
  have hQ_over_p : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.trans Q w.asIdeal (Ideal.span {(p : ℤ)})
  have hp_not_ram : p ∉ ramifiedPrimes K := by
    rw [IsCyclotomicExtension.Rat.mem_ramifiedPrimes_iff (n := n)]
    tauto
  rw [NumberField.mem_ramifiedPrimes_iff] at hp_not_ram
  push Not at hp_not_ram
  have hK_unram : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := hp_not_ram hp
  have hQ_unram : Algebra.IsUnramifiedAt ℤ Q := hK_unram Q hQ_prime hQ_over_p
  exact Algebra.IsUnramifiedAt.of_liesOver ℤ w.asIdeal Q

/-- Every element of odd order in $\mathrm{Cl}(\mathbb{Q}(\zeta_n)^+)$ is the relative norm of an
element of odd order in $\mathrm{Cl}(\mathbb{Q}(\zeta_n))$. -/
theorem surjective_relNorm_oddPart_realCyclotomic (y : ClassGroup (𝓞 (realCyclotomicField n)))
    (hy : Odd (orderOf y)) :
    ∃ x : ClassGroup (𝓞 (CyclotomicField n ℚ)),
      Odd (orderOf x) ∧ ClassGroup.relNorm (𝓞 (realCyclotomicField n)) x = y := by
  let K := CyclotomicField n ℚ
  let Kplus := realCyclotomicField n
  let normHom : ClassGroup (𝓞 K) →* ClassGroup (𝓞 Kplus) := ClassGroup.relNorm (𝓞 Kplus)
  let extHom : ClassGroup (𝓞 Kplus) →* ClassGroup (𝓞 K) :=
    ClassGroup.extendedHom (𝓞 Kplus) (𝓞 K)
  set d := Module.finrank Kplus K
  have hdvd2 : d ∣ 2 := finrank_over_realCyclotomicField_dvd_two n
  have hcomp : ∀ c : ClassGroup (𝓞 Kplus), normHom (extHom c) = c ^ d := by
    intro c
    have h := ClassGroup.relNorm_extendedHom (R := 𝓞 Kplus) (S := 𝓞 K) c
    have hfr : Module.finrank (𝓞 Kplus) (𝓞 K) = d :=
      (IsFractionRing.finrank_eq (𝓞 Kplus) Kplus (𝓞 K) K).symm
    rwa [hfr] at h
  have hcop : Nat.Coprime d (orderOf y) := by
    have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    interval_cases d
    · contradiction
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_two_left.mpr hy
  have hord_pos : 0 < orderOf y := orderOf_pos y
  let k : ℤ := d.gcdA (orderOf y) % (orderOf y : ℤ)
  have hk_nonneg : 0 ≤ k := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hord_pos.ne')
  let u : ℕ := k.toNat
  have hu_cast : (u : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have hu_bezout : (d : ℤ) * d.gcdA (orderOf y) + (orderOf y : ℤ) * d.gcdB (orderOf y) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  have hpow : y ^ (d * u) = y := by
    have h1 : (y ^ d) ^ d.gcdA (orderOf y) = y := by
      have h2 := congrArg (fun m : ℤ ↦ y ^ m) hu_bezout
      simp only [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one,
        zpow_one] at h2
      exact h2
    have h2 : (y ^ d) ^ k = y := by
      have hmod : d.gcdA (orderOf y) =
          (orderOf y : ℤ) * (d.gcdA (orderOf y) / (orderOf y : ℤ)) + k :=
        (Int.mul_ediv_add_emod _ _).symm
      calc (y ^ d) ^ k
          = (y ^ d) ^ ((orderOf y : ℤ) * (d.gcdA (orderOf y) / (orderOf y : ℤ)) + k) := by
              rw [zpow_add, zpow_mul, zpow_natCast, ← pow_mul, mul_comm d (orderOf y), pow_mul,
                pow_orderOf_eq_one, one_pow, one_zpow, one_mul]
        _ = (y ^ d) ^ d.gcdA (orderOf y) := by rw [← hmod]
        _ = y := h1
    have hcast : ((d * u : ℕ) : ℤ) = (d : ℤ) * k := by
      push_cast
      rw [hu_cast]
    rw [← zpow_natCast, hcast, zpow_mul, zpow_natCast]
    exact h2
  refine ⟨extHom (y ^ u), ?_, ?_⟩
  · have hord_div : orderOf (extHom (y ^ u)) ∣ orderOf y := by
      rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← pow_mul, pow_mul', pow_orderOf_eq_one, one_pow,
        map_one]
    exact hy.of_dvd_nat hord_div
  · rw [hcomp, ← pow_mul, mul_comm u d, hpow]

end Basic

end Papers.arxiv_2011_07409
