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

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.RingTheory.ClassGroup.ExtendedRelNorm

import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Ideal Class Groups under Disjoint Galois Field Extensions

This module formalizes the finite abelian subquotient-to-subgroup embedding principle, the
class-group compositum embedding lemma for disjoint Galois extensions of $\mathbb{Q}$, and its
inductive generalization to finite families of linearly disjoint Galois extensions from
Mishra–Schoof–Washington (*Class groups of real cyclotomic fields*, `arXiv:2011.07409v1`).

## Main declarations

* `Papers.arxiv_2011_07409.exists_subgroup_equiv_of_surjective`: any surjective group
  homomorphism out of a subgroup of a finite abelian group realizes its target up to isomorphism
  as a subgroup of the ambient finite abelian group.
* `Papers.arxiv_2011_07409.exists_subgroup_equiv_of_subquotient`: every subquotient $H / N$ of a
  finite abelian group $A$ is isomorphic to a subgroup of $A$.
* `Papers.arxiv_2011_07409.lemma2_classGroup_compositum_contains`: for Galois number fields
  $K, L$ with $K \cap L = \mathbb{Q}$, $m = [K : \mathbb{Q}]$, and $n = [L : \mathbb{Q}]$,
  $\mathrm{Cl}(\mathcal{O}_{KL})$ contains a subgroup isomorphic to
  $\mathrm{Cl}(\mathcal{O}_K)^n \times \mathrm{Cl}(\mathcal{O}_L)^m$.
* `Papers.arxiv_2011_07409.exists_compositum_subgroup_pi_zmod`: for a finite family
  $(K_i)_{i \in \mathrm{Fin}\,s}$ of pairwise linearly disjoint Galois number fields over
  $\mathbb{Q}$ and ideal classes $c_i \in \mathrm{Cl}(\mathcal{O}_{K_i})$ whose
  $(\prod_{j \ne i} [K_j : \mathbb{Q}])$-th powers have orders $r_i$, the class group of the
  compositum $\bigsqcup_i K_i$ contains a subgroup isomorphic to $\prod_i \mathbb{Z}/r_i\mathbb{Z}$.

## Source correspondence

* `main.tex`:
  * Section 2, Lemma 2 (`lines 81–98`):
    `exists_subgroup_equiv_of_surjective`, `exists_subgroup_equiv_of_subquotient`,
    `lemma2_classGroup_compositum_contains`.
  * Section 3 (`lines 154–162`): inductive compositum embedding
    `exists_compositum_subgroup_pi_zmod`.
-/

public section

open IntermediateField IsDedekindDomain NumberField
open scoped NumberField Pointwise

namespace Papers.arxiv_2011_07409

/-! ### Part 1: Finite Abelian Subquotient-to-Subgroup Embedding -/

section FiniteAbelianSubquotient

/-- Every quotient `Q` of a subgroup `H` of a finite commutative group `A` is isomorphic to a
subgroup of `A`. -/
theorem exists_subgroup_equiv_of_surjective {A Q : Type*} [CommGroup A] [Finite A] [Group Q]
    (H : Subgroup A) (f : H →* Q) (hf : Function.Surjective f) :
    ∃ S : Subgroup A, Nonempty (S ≃* Q) := by
  let instCommQ : CommGroup Q :=
    { ‹Group Q› with
      mul_comm := fun q₁ q₂ ↦ by
        obtain ⟨h₁, rfl⟩ := hf q₁
        obtain ⟨h₂, rfl⟩ := hf q₂
        rw [← map_mul, ← map_mul, mul_comm] }
  have hFinQ : Finite Q := Finite.of_surjective f hf
  let n : ℕ := Monoid.exponent H
  have hn : NeZero n := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let M := AlgebraicClosure ℚ
  have hdvdH : Monoid.exponent H ∣ n := dvd_rfl
  have hdvdQ : Monoid.exponent Q ∣ n := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun q ↦ ?_
    obtain ⟨h, rfl⟩ := hf q
    rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
  have hRootsH : HasEnoughRootsOfUnity M (Monoid.exponent H) :=
    HasEnoughRootsOfUnity.of_dvd M hdvdH
  have hRootsQ : HasEnoughRootsOfUnity M (Monoid.exponent Q) :=
    HasEnoughRootsOfUnity.of_dvd M hdvdQ
  obtain ⟨eH⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H M
  obtain ⟨eQ⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Q M
  let ι : (Q →* Mˣ) →* (H →* Mˣ) :=
    { toFun := fun ψ ↦ ψ.comp f
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp }
  have hι_inj : Function.Injective ι := by
    intro ψ₁ ψ₂ hψ
    ext1 q
    obtain ⟨h, rfl⟩ := hf q
    exact DFunLike.congr_fun hψ h
  let S₁ : Subgroup (H →* Mˣ) := ι.range
  let S₂ : Subgroup H := S₁.map eH.toMonoidHom
  let eι : (Q →* Mˣ) ≃* S₁ :=
    MulEquiv.ofBijective (ι.rangeRestrict)
      ⟨fun ψ₁ ψ₂ hab ↦ hι_inj (congrArg Subtype.val hab),
       fun ⟨_, ψ, rfl⟩ ↦ ⟨ψ, rfl⟩⟩
  refine ⟨S₂.map H.subtype, ⟨?_⟩⟩
  exact (S₂.equivMapOfInjective H.subtype H.subtype_injective).symm.trans
    ((S₁.equivMapOfInjective eH.toMonoidHom eH.injective).symm.trans
      (eι.symm.trans eQ))

/-- Every subquotient `H ⧸ N` of a finite commutative group `A` is isomorphic to a subgroup of
`A`. -/
theorem exists_subgroup_equiv_of_subquotient {A : Type*} [CommGroup A] [Finite A]
    (H : Subgroup A) (N : Subgroup H) :
    ∃ S : Subgroup A, Nonempty (S ≃* (H ⧸ N)) :=
  exists_subgroup_equiv_of_surjective H (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

end FiniteAbelianSubquotient

/-! ### Part 2: Lemma 2 — Class Group of a Disjoint Galois Compositum -/

section DisjointCompositum

private lemma ideal_pow_left_inj {R : Type*} [CommRing R] [IsDedekindDomain R]
    {k : ℕ} (hk : k ≠ 0) {I J : Ideal R} (h : I ^ k = J ^ k) : I = J := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [← Ideal.zero_eq_bot, zero_pow hk] at h
    exact ((pow_eq_zero_iff hk).mp h.symm).symm
  rcases eq_or_ne J ⊥ with rfl | hJ
  · rw [← Ideal.zero_eq_bot, zero_pow hk] at h
    exact (pow_eq_zero_iff hk).mp h
  have hnf := congrArg UniqueFactorizationMonoid.normalizedFactors h
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow] at hnf
  have heq_fac : UniqueFactorizationMonoid.normalizedFactors I =
      UniqueFactorizationMonoid.normalizedFactors J := nsmul_right_injective hk hnf
  have hI_prod := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)
  have hJ_prod := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hJ)
  rw [← hI_prod, ← hJ_prod, heq_fac]

private lemma relNorm_map_smul_eq_of_disjoint {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) [NumberField K] [NumberField L]
    [IsGalois ℚ K] (hKL : K ⊓ L = ⊥) (p : Ideal (𝓞 K)) (σ : Gal(K/ℚ)) :
    let _ : Algebra K ↥(K ⊔ L) := (IntermediateField.inclusion le_sup_left).toAlgebra
    let _ : Algebra L ↥(K ⊔ L) := (IntermediateField.inclusion le_sup_right).toAlgebra
    have _ : FiniteDimensional ℚ ↥(K ⊔ L) := IntermediateField.finiteDimensional_sup K L
    have _ : NumberField ↥(K ⊔ L) := {}
    have _ : IsScalarTower ℤ (𝓞 K) (𝓞 ↥(K ⊔ L)) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have _ : IsScalarTower ℤ (𝓞 L) (𝓞 ↥(K ⊔ L)) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have _ : Module.Finite (𝓞 K) (𝓞 ↥(K ⊔ L)) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 ↥(K ⊔ L))
    have _ : Module.Finite (𝓞 L) (𝓞 ↥(K ⊔ L)) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 ↥(K ⊔ L))
    Ideal.relNorm (𝓞 L) ((σ • p).map (algebraMap (𝓞 K) (𝓞 ↥(K ⊔ L)))) =
      Ideal.relNorm (𝓞 L) (p.map (algebraMap (𝓞 K) (𝓞 ↥(K ⊔ L)))) := by
  intro algK algL hFinKL hNumKL towerOK towerOL hFinOK hFinOL
  let KL : IntermediateField ℚ Ω := K ⊔ L
  let K' : IntermediateField ℚ ↥KL := K.restrict le_sup_left
  let L' : IntermediateField ℚ ↥KL := L.restrict le_sup_right
  have hK'_map : K'.map (IntermediateField.val KL) = K := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (IntermediateField.mem_restrict le_sup_left y).mp hy,
      fun hx ↦ ⟨⟨x, (le_sup_left : K ≤ KL) hx⟩,
        (IntermediateField.mem_restrict le_sup_left _).mpr hx, rfl⟩⟩
  have hL'_map : L'.map (IntermediateField.val KL) = L := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (IntermediateField.mem_restrict le_sup_right y).mp hy,
      fun hx ↦ ⟨⟨x, (le_sup_right : L ≤ KL) hx⟩,
        (IntermediateField.mem_restrict le_sup_right _).mpr hx, rfl⟩⟩
  have hsup : K' ⊔ L' = ⊤ := IntermediateField.map_injective (IntermediateField.val KL) <| by
    rw [IntermediateField.map_sup, hK'_map, hL'_map]
    ext x
    simp [KL]
  have hinf : K' ⊓ L' = ⊥ := IntermediateField.map_injective (IntermediateField.val KL) <| by
    rw [IntermediateField.map_inf, IntermediateField.map_bot, hK'_map, hL'_map, hKL]
  let fK : K ≃ₐ[ℚ] K' := IntermediateField.restrictAlgEquiv le_sup_left
  let fL : L ≃ₐ[ℚ] L' := IntermediateField.restrictAlgEquiv le_sup_right
  have hCoeFL : ∀ y : L, ((fL y : L') : Ω) = (y : Ω) := fun y ↦
    congrArg Subtype.val
      (AlgEquiv.ofInjective_apply (IsScalarTower.toAlgHom ℚ L ↥KL)
        (IsScalarTower.toAlgHom ℚ L ↥KL).injective y)
  have hCoeFK : ∀ y : K, ((fK y : K') : Ω) = (y : Ω) := fun y ↦
    congrArg Subtype.val
      (AlgEquiv.ofInjective_apply (IsScalarTower.toAlgHom ℚ K ↥KL)
        (IsScalarTower.toAlgHom ℚ K ↥KL).injective y)
  have hGalK' : IsGalois ℚ K' := IsGalois.of_algEquiv fK
  have hGalKL_L' : IsGalois L' ↥KL := IsGalois.sup_right K' L' hsup
  have hSurj : Function.Surjective
      (IntermediateField.restrictRestrictAlgEquivMapHom ℚ K' L' ↥KL) :=
    IntermediateField.restrictRestrictAlgEquivMapHom_surjective K' L' hinf
  have hCommL' : SMulCommClass Gal(↥KL / L') (𝓞 L) (𝓞 ↥KL) :=
    ⟨fun τ z w ↦ by
      apply NumberField.RingOfIntegers.ext
      change τ (algebraMap L ↥KL (z : L) * (w : ↥KL)) =
        algebraMap L ↥KL (z : L) * τ (w : ↥KL)
      rw [map_mul]
      congr 1
      have hL_eq : algebraMap L ↥KL (z : L) = algebraMap L' ↥KL (fL (z : L)) :=
        Subtype.ext (hCoeFL (z : L)).symm
      rw [hL_eq, τ.commutes]⟩
  let σ' : Gal(K' / ℚ) := fK.symm.trans (σ.trans fK)
  obtain ⟨τ, hτ⟩ := hSurj σ'
  have hMapEq :
      (σ • p).map (algebraMap (𝓞 K) (𝓞 ↥KL)) =
        τ • (p.map (algebraMap (𝓞 K) (𝓞 ↥KL))) := by
    change (p.map (MulSemiringAction.toRingHom Gal(K / ℚ) (𝓞 K) σ)).map
        (algebraMap (𝓞 K) (𝓞 ↥KL)) =
      (p.map (algebraMap (𝓞 K) (𝓞 ↥KL))).map
        (MulSemiringAction.toRingHom Gal(↥KL / L') (𝓞 ↥KL) τ)
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    ext x
    have hx1 :
        (((algebraMap (𝓞 K) (𝓞 ↥KL)) (σ • x) : 𝓞 ↥KL) : ↥KL) =
          algebraMap K ↥KL (σ (x : K)) := rfl
    have hx2 :
        ((τ • (algebraMap (𝓞 K) (𝓞 ↥KL) x) : 𝓞 ↥KL) : ↥KL) =
          τ (algebraMap K ↥KL (x : K)) := rfl
    rw [RingHom.comp_apply, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
      MulSemiringAction.toRingHom_apply, hx1, hx2]
    have hK_eq : ∀ y : K,
        algebraMap K ↥KL y = algebraMap K' ↥KL (fK y) := fun y ↦
      Subtype.ext (hCoeFK y).symm
    have hσ_eq : σ' (fK (x : K)) = fK (σ (x : K)) := by
      dsimp only [σ']
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, fK.symm_apply_apply]
    have h1 : algebraMap K' ↥KL (σ' (fK (x : K))) =
        τ (algebraMap K' ↥KL (fK (x : K))) :=
      ((IntermediateField.restrictRestrictAlgEquivMapHom_apply K' L' τ (fK (x : K))).symm.trans
        (congrArg (fun g : Gal(K' / ℚ) ↦ ((g (fK (x : K)) : K') : ↥KL)) hτ)).symm
    rw [hK_eq (x : K), hK_eq (σ (x : K)), ← hσ_eq, h1]
  rw [hMapEq, Ideal.relNorm_smul (𝓞 L) τ]

private lemma relNorm_map_prime_eq_of_disjoint {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) [NumberField K] [NumberField L]
    [IsGalois ℚ K] (hKL : K ⊓ L = ⊥) (p : Ideal (𝓞 K)) [p.IsMaximal] :
    let _ : Algebra K ↥(K ⊔ L) := (IntermediateField.inclusion le_sup_left).toAlgebra
    let _ : Algebra L ↥(K ⊔ L) := (IntermediateField.inclusion le_sup_right).toAlgebra
    have _ : FiniteDimensional ℚ ↥(K ⊔ L) := IntermediateField.finiteDimensional_sup K L
    have _ : NumberField ↥(K ⊔ L) := {}
    have _ : IsScalarTower ℤ (𝓞 K) (𝓞 ↥(K ⊔ L)) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have _ : IsScalarTower ℤ (𝓞 L) (𝓞 ↥(K ⊔ L)) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have _ : Module.Finite (𝓞 K) (𝓞 ↥(K ⊔ L)) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 ↥(K ⊔ L))
    have _ : Module.Finite (𝓞 L) (𝓞 ↥(K ⊔ L)) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 ↥(K ⊔ L))
    Ideal.relNorm (𝓞 L) (p.map (algebraMap (𝓞 K) (𝓞 ↥(K ⊔ L)))) =
      (Ideal.relNorm ℤ p).map (algebraMap ℤ (𝓞 L)) := by
  intro algK algL hFinKL hNumKL towerOK towerOL hFinOK hFinOL
  let KL : IntermediateField ℚ Ω := K ⊔ L
  have towerK : IsScalarTower ℚ K ↥KL := .of_algebraMap_eq' rfl
  have towerL : IsScalarTower ℚ L ↥KL := .of_algebraMap_eq' rfl
  have hIsGalOK : IsGaloisGroup Gal(K / ℚ) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K / ℚ) ℤ (𝓞 K) ℚ K
  let p₀ : Ideal ℤ := p.under ℤ
  have hp₀_prime : p₀.IsPrime := Ideal.comap_isPrime (algebraMap ℤ (𝓞 K)) p
  have hp₀_max : p₀.IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ (𝓞 K))
      (fun x ↦ Algebra.IsIntegral.isIntegral (R := ℤ) x) p
  have hp₀ : p₀ ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp₀_max Int.not_isField
  have hp_lies : p.LiesOver p₀ := ⟨rfl⟩
  let S_K := (p₀.primesOver (𝓞 K)).toFinset
  let g := S_K.card
  let e := p.ramificationIdx ℤ
  let f := p.inertiaDeg ℤ
  have hg_pos : 0 < g :=
    Finset.card_pos.mpr ⟨p, Set.mem_toFinset.mpr ⟨inferInstance, inferInstance⟩⟩
  have he_pos : 0 < e := p.ramificationIdx_pos ℤ
  have hge_ne : g * e ≠ 0 := (Nat.mul_pos hg_pos he_pos).ne'
  let N_p : Ideal (𝓞 L) := Ideal.relNorm (𝓞 L) (p.map (algebraMap (𝓞 K) (𝓞 ↥KL)))
  have hInv : ∀ Q ∈ S_K,
      Ideal.relNorm (𝓞 L) (Q.map (algebraMap (𝓞 K) (𝓞 ↥KL))) = N_p := by
    intro Q hQ
    obtain ⟨hQ_prime, hQ_lies⟩ := Set.mem_toFinset.mp hQ
    obtain ⟨σ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p₀ p Q Gal(K / ℚ)
    exact relNorm_map_smul_eq_of_disjoint K L hKL p σ
  have hmap_prod : ∀ (s : Finset (Ideal (𝓞 K))) (g_fn : Ideal (𝓞 K) → Ideal (𝓞 K)),
      (∏ Q ∈ s, g_fn Q).map (algebraMap (𝓞 K) (𝓞 ↥KL)) =
        ∏ Q ∈ s, (g_fn Q).map (algebraMap (𝓞 K) (𝓞 ↥KL)) := by
    intro s g_fn
    induction s using Finset.induction with
    | empty => simp [Ideal.map_top]
    | @insert a s ha ihs =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ihs]
  have hWay2 :
      Ideal.relNorm (𝓞 L) (p₀.map (algebraMap ℤ (𝓞 ↥KL))) = N_p ^ (g * e) := by
    rw [IsScalarTower.algebraMap_eq ℤ (𝓞 K) (𝓞 ↥KL), ← Ideal.map_map,
      Ideal.map_algebraMap_eq_finsetProd_pow hp₀, hmap_prod, map_prod]
    have hprod :
        ∏ Q ∈ S_K,
          Ideal.relNorm (𝓞 L) ((Q ^ Q.ramificationIdx ℤ).map (algebraMap (𝓞 K) (𝓞 ↥KL))) =
        ∏ _Q ∈ S_K, N_p ^ e := by
      refine Finset.prod_congr rfl fun Q hQ ↦ ?_
      obtain ⟨hQ_prime, hQ_lies⟩ := Set.mem_toFinset.mp hQ
      rw [Ideal.map_pow, map_pow, hInv Q hQ,
        Ideal.ramificationIdx_eq_of_isGaloisGroup p₀ Q p Gal(K / ℚ)]
    rw [hprod, Finset.prod_const, ← pow_mul, mul_comm]
  have _ : Module.Free L ↥KL := Module.Free.of_divisionRing (K := L) (V := ↥KL)
  have _ : IsScalarTower (𝓞 L) L ↥KL := IsScalarTower.of_algebraMap_eq' rfl
  have hfin_L : Module.finrank (𝓞 L) (𝓞 ↥KL) = g * (e * f) := by
    rw [← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 ↥KL) ↥KL]
    have hdisj_lin : K.LinearDisjoint L :=
      IntermediateField.LinearDisjoint.of_inf_eq_bot hKL
    have hfin_sup : Module.finrank ℚ ↥KL = Module.finrank ℚ K * Module.finrank ℚ L :=
      hdisj_lin.finrank_sup
    have hfin_eq : Module.finrank L ↥KL = Module.finrank ℚ K := by
      have hmul := Module.finrank_mul_finrank ℚ L ↥KL
      rw [hfin_sup, mul_comm] at hmul
      exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos hmul
    have hfrK : Module.finrank ℚ K = Module.finrank ℤ (𝓞 K) :=
      IsFractionRing.finrank_eq ℤ ℚ (𝓞 K) K
    rw [hfin_eq, hfrK, ← Ideal.sum_ramification_inertia_eq_finrank p₀ (𝓞 K)]
    have hsum :
        ∑ q : p₀.primesOver (𝓞 K), (q : Ideal (𝓞 K)).ramificationIdx ℤ *
          (q : Ideal (𝓞 K)).inertiaDeg ℤ = ∑ _q : p₀.primesOver (𝓞 K), e * f := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hq_prime : (q : Ideal (𝓞 K)).IsPrime := q.2.1
      have hq_lies : (q : Ideal (𝓞 K)).LiesOver p₀ := q.2.2
      rw [Ideal.ramificationIdx_eq_of_isGaloisGroup p₀ (q : Ideal (𝓞 K)) p Gal(K/ℚ),
        Ideal.inertiaDeg_eq_of_isGaloisGroup p₀ (q : Ideal (𝓞 K)) p Gal(K/ℚ)]
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Set.toFinset_card, smul_eq_mul]
  have hWay1 :
      Ideal.relNorm (𝓞 L) (p₀.map (algebraMap ℤ (𝓞 ↥KL))) =
        ((Ideal.relNorm ℤ p).map (algebraMap ℤ (𝓞 L))) ^ (g * e) := by
    rw [IsScalarTower.algebraMap_eq ℤ (𝓞 L) (𝓞 ↥KL), ← Ideal.map_map,
      Ideal.relNorm_algebraMap (𝓞 ↥KL) _, hfin_L,
      show g * (e * f) = f * (g * e) by ring, pow_mul, ← Ideal.map_pow,
      ← Ideal.relNorm_eq_pow_of_isMaximal p p₀]
  exact ideal_pow_left_inj hge_ne (hWay2.symm.trans hWay1)

private lemma relNorm_extendedHom_eq_one_of_disjoint {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) [NumberField K] [NumberField L]
    [IsGalois ℚ K] (hKL : K ⊓ L = ⊥) (c : ClassGroup (𝓞 K)) :
    let _ : Algebra K ↥(K ⊔ L) := (IntermediateField.inclusion le_sup_left).toAlgebra
    let _ : Algebra L ↥(K ⊔ L) := (IntermediateField.inclusion le_sup_right).toAlgebra
    have _ : FiniteDimensional ℚ ↥(K ⊔ L) := IntermediateField.finiteDimensional_sup K L
    have _ : NumberField ↥(K ⊔ L) := {}
    ClassGroup.relNorm (𝓞 L) (ClassGroup.extendedHom (𝓞 K) (𝓞 ↥(K ⊔ L)) c) = 1 := by
  intro algK algL hFinKL hNumKL
  let KL : IntermediateField ℚ Ω := K ⊔ L
  have towerK : IsScalarTower ℚ K ↥KL := .of_algebraMap_eq' rfl
  have towerL : IsScalarTower ℚ L ↥KL := .of_algebraMap_eq' rfl
  have towerOK : IsScalarTower ℤ (𝓞 K) (𝓞 ↥KL) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have towerOL : IsScalarTower ℤ (𝓞 L) (𝓞 ↥KL) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hFinOK : Module.Finite (𝓞 K) (𝓞 ↥KL) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 ↥KL)
  have hFinOL : Module.Finite (𝓞 L) (𝓞 ↥KL) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 ↥KL)
  have hIdeal : ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ →
      Ideal.relNorm (𝓞 L) (I.map (algebraMap (𝓞 K) (𝓞 ↥KL))) =
        (Ideal.relNorm ℤ I).map (algebraMap ℤ (𝓞 L)) := by
    intro I hI
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ u hu =>
      rw [Ideal.isUnit_iff.mp hu, Ideal.map_top, Ideal.relNorm_top, Ideal.relNorm_top,
        Ideal.map_top]
    | h₃ J P hJ hP ih =>
      have hP0 : P ≠ ⊥ := hP.ne_zero
      have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
      have hPmax : P.IsMaximal := hPprime.isMaximal hP0
      rw [Ideal.map_mul, map_mul, map_mul, Ideal.map_mul,
        relNorm_map_prime_eq_of_disjoint K L hKL P, ih hJ]
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [ClassGroup.extendedHom_mk0, ClassGroup.relNorm_mk0, ClassGroup.mk0_eq_one_iff,
    Ideal.coe_relNorm0]
  change (Ideal.relNorm (𝓞 L) ((I : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 ↥KL)))).IsPrincipal
  rw [hIdeal (I : Ideal (𝓞 K)) (nonZeroDivisors.ne_zero I.2)]
  exact (IsPrincipalIdealRing.principal (Ideal.relNorm ℤ (I : Ideal (𝓞 K)))).map_ringHom
    (algebraMap ℤ (𝓞 L))

private lemma relNorm_extendedHom_right_eq_one_of_disjoint {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) [NumberField K] [NumberField L]
    [IsGalois ℚ L] (hKL : K ⊓ L = ⊥) (d : ClassGroup (𝓞 L)) :
    let _ : Algebra K ↥(K ⊔ L) := (IntermediateField.inclusion le_sup_left).toAlgebra
    let _ : Algebra L ↥(K ⊔ L) := (IntermediateField.inclusion le_sup_right).toAlgebra
    have _ : FiniteDimensional ℚ ↥(K ⊔ L) := IntermediateField.finiteDimensional_sup K L
    have _ : NumberField ↥(K ⊔ L) := {}
    ClassGroup.relNorm (𝓞 K) (ClassGroup.extendedHom (𝓞 L) (𝓞 ↥(K ⊔ L)) d) = 1 := by
  intro algK algL hFinKL hNumKL
  let KL : IntermediateField ℚ Ω := K ⊔ L
  have hLK : L ⊓ K = ⊥ := by rw [inf_comm, hKL]
  let LK : IntermediateField ℚ Ω := L ⊔ K
  let algL' : Algebra L ↥LK := (IntermediateField.inclusion le_sup_left).toAlgebra
  let algK' : Algebra K ↥LK := (IntermediateField.inclusion le_sup_right).toAlgebra
  have hFinLK : FiniteDimensional ℚ ↥LK := IntermediateField.finiteDimensional_sup L K
  have hNumLK : NumberField ↥LK := {}
  have hFinOK_KL : Module.Finite (𝓞 K) (𝓞 ↥KL) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 ↥KL)
  have hFinOK_LK : Module.Finite (𝓞 K) (𝓞 ↥LK) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 ↥LK)
  have hKL_eq : LK = KL := sup_comm L K
  let eField : ↥LK ≃ₐ[ℚ] ↥KL := IntermediateField.equivOfEq hKL_eq
  let eRing : 𝓞 ↥LK ≃+* 𝓞 ↥KL := (RingOfIntegers.mapAlgEquiv eField).toRingEquiv
  let eAlg : 𝓞 ↥LK ≃ₐ[𝓞 K] 𝓞 ↥KL :=
    { eRing with
      commutes' := fun x ↦ by
        apply NumberField.RingOfIntegers.ext
        rfl }
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective d
  rw [ClassGroup.extendedHom_mk0, ClassGroup.relNorm_mk0]
  have hExt :
      ((I : Ideal (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 ↥KL))) =
        ((I : Ideal (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 ↥LK))).map (eAlg : 𝓞 ↥LK →+* 𝓞 ↥KL) := by
    rw [Ideal.map_map]
    congr 1
  have hNorm0Eq :
      Ideal.relNorm0 (𝓞 K) (ClassGroup.extendedIdeal (𝓞 L) (𝓞 ↥KL) I) =
        Ideal.relNorm0 (𝓞 K) (ClassGroup.extendedIdeal (𝓞 L) (𝓞 ↥LK) I) := by
    ext1
    rw [Ideal.coe_relNorm0, Ideal.coe_relNorm0]
    have hExtNorm :
        Ideal.relNorm (𝓞 K) ((ClassGroup.extendedIdeal (𝓞 L) (𝓞 ↥KL) I : Ideal (𝓞 ↥KL))) =
          Ideal.relNorm (𝓞 K) ((ClassGroup.extendedIdeal (𝓞 L) (𝓞 ↥LK) I : Ideal (𝓞 ↥LK))) := by
      change Ideal.relNorm (𝓞 K) ((I : Ideal (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 ↥KL))) =
        Ideal.relNorm (𝓞 K) ((I : Ideal (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 ↥LK)))
      rw [hExt]
      exact Ideal.relNorm_map_algEquiv eAlg _
    exact hExtNorm
  rw [hNorm0Eq]
  have h1 := relNorm_extendedHom_eq_one_of_disjoint L K hLK (ClassGroup.mk0 I)
  dsimp only at h1
  rw [ClassGroup.extendedHom_mk0, ClassGroup.relNorm_mk0] at h1
  exact h1

/-- **Lemma 2**: if `K` and `L` are Galois number fields in `Ω` with
`K ⊓ L = ⊥`, `m = Module.finrank ℚ K`, and `n = Module.finrank ℚ L`, then
`ClassGroup (𝓞 ↥(K ⊔ L))` contains a subgroup isomorphic to
`(powMonoidHom n).range × (powMonoidHom m).range`. -/
theorem lemma2_classGroup_compositum_contains {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) [NumberField K] [NumberField L]
    [IsGalois ℚ K] [IsGalois ℚ L] (hKL : K ⊓ L = ⊥) :
    let m := Module.finrank ℚ K
    let n := Module.finrank ℚ L
    have _ : FiniteDimensional ℚ ↥(K ⊔ L) := IntermediateField.finiteDimensional_sup K L
    have _ : NumberField ↥(K ⊔ L) := {}
    ∃ H : Subgroup (ClassGroup (𝓞 ↥(K ⊔ L))),
      Nonempty (H ≃*
        (powMonoidHom n : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range ×
        (powMonoidHom m : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).range) := by
  intro m n hFinKL hNumKL
  let KL : IntermediateField ℚ Ω := K ⊔ L
  let algK : Algebra K ↥KL := (IntermediateField.inclusion le_sup_left).toAlgebra
  let algL : Algebra L ↥KL := (IntermediateField.inclusion le_sup_right).toAlgebra
  have towerK : IsScalarTower ℚ K ↥KL := .of_algebraMap_eq' rfl
  have towerL : IsScalarTower ℚ L ↥KL := .of_algebraMap_eq' rfl
  have hFinOK : Module.Finite (𝓞 K) (𝓞 ↥KL) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 ↥KL)
  have hFinOL : Module.Finite (𝓞 L) (𝓞 ↥KL) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 ↥KL)
  have _ : FiniteDimensional K ↥KL := FiniteDimensional.right ℚ K ↥KL
  have _ : FiniteDimensional L ↥KL := FiniteDimensional.right ℚ L ↥KL
  have _ : Module.Free K ↥KL := Module.Free.of_divisionRing (K := K) (V := ↥KL)
  have _ : Module.Free L ↥KL := Module.Free.of_divisionRing (K := L) (V := ↥KL)
  have hdisj_lin : K.LinearDisjoint L := IntermediateField.LinearDisjoint.of_inf_eq_bot hKL
  have hfin_sup : Module.finrank ℚ ↥KL = m * n := hdisj_lin.finrank_sup
  have hfin_OK : Module.finrank (𝓞 K) (𝓞 ↥KL) = n := by
    rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 ↥KL) ↥KL]
    have hmul := Module.finrank_mul_finrank ℚ K ↥KL
    rw [hfin_sup] at hmul
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
  have hfin_OL : Module.finrank (𝓞 L) (𝓞 ↥KL) = m := by
    rw [← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 ↥KL) ↥KL]
    have hmul := Module.finrank_mul_finrank ℚ L ↥KL
    rw [hfin_sup, mul_comm m n] at hmul
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
  let φ : ClassGroup (𝓞 ↥KL) →* ClassGroup (𝓞 K) × ClassGroup (𝓞 L) :=
    (ClassGroup.relNorm (𝓞 K)).prod (ClassGroup.relNorm (𝓞 L))
  have hLeft : ∀ c : ClassGroup (𝓞 K),
      φ (ClassGroup.extendedHom (𝓞 K) (𝓞 ↥KL) c) = (c ^ n, 1) := by
    intro c
    ext
    · change ClassGroup.relNorm (𝓞 K) (ClassGroup.extendedHom (𝓞 K) (𝓞 ↥KL) c) = c ^ n
      rw [ClassGroup.relNorm_extendedHom, hfin_OK]
    · exact relNorm_extendedHom_eq_one_of_disjoint K L hKL c
  have hRight : ∀ d : ClassGroup (𝓞 L),
      φ (ClassGroup.extendedHom (𝓞 L) (𝓞 ↥KL) d) = (1, d ^ m) := by
    intro d
    ext
    · exact relNorm_extendedHom_right_eq_one_of_disjoint K L hKL d
    · change ClassGroup.relNorm (𝓞 L) (ClassGroup.extendedHom (𝓞 L) (𝓞 ↥KL) d) = d ^ m
      rw [ClassGroup.relNorm_extendedHom, hfin_OL]
  let R : Subgroup (ClassGroup (𝓞 K) × ClassGroup (𝓞 L)) :=
    (powMonoidHom n : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range.prod
      (powMonoidHom m : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).range
  have hR_le : R ≤ φ.range := by
    rintro ⟨x, y⟩ ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
    refine ⟨ClassGroup.extendedHom (𝓞 K) (𝓞 ↥KL) c *
      ClassGroup.extendedHom (𝓞 L) (𝓞 ↥KL) d, ?_⟩
    rw [map_mul, hLeft c, hRight d, Prod.mk_mul_mk, mul_one, one_mul]
    rfl
  let H' : Subgroup (ClassGroup (𝓞 ↥KL)) := R.comap φ
  let f : H' →* R :=
    { toFun := fun x ↦ ⟨φ x.1, x.2⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp }
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hR_le hy
    exact ⟨⟨x, hy⟩, rfl⟩
  obtain ⟨H, ⟨eH⟩⟩ := exists_subgroup_equiv_of_surjective H' f hf_surj
  exact ⟨H, ⟨eH.trans (Subgroup.prodEquiv _ _)⟩⟩

end DisjointCompositum

/-! ### Part 3: Inductive Compositum Class-Group Embedding -/

section InductiveCompositum

private lemma finrank_iSup_eq_prod {Ω : Type*} [Field Ω] [CharZero Ω]
    (s : ℕ) (K : Fin s → IntermediateField ℚ Ω)
    [∀ i, FiniteDimensional ℚ (K i)] [∀ i, IsGalois ℚ (K i)]
    (hdisj : ∀ i, K i ⊓ (⨆ j ∈ Finset.univ.erase i, K j) = ⊥) :
    Module.finrank ℚ ↥(⨆ i, K i) = ∏ i, Module.finrank ℚ (K i) := by
  induction s with
  | zero =>
    have hbot : (⨆ i : Fin 0, K i) = ⊥ := iSup_of_empty K
    let e : ↥(⨆ i : Fin 0, K i) ≃ₐ[ℚ] ↥(⊥ : IntermediateField ℚ Ω) :=
      IntermediateField.equivOfEq hbot
    rw [e.toLinearEquiv.finrank_eq, IntermediateField.finrank_bot, Fintype.prod_empty]
  | succ k ih =>
    let K' : Fin k → IntermediateField ℚ Ω := fun j ↦ K j.castSucc
    let L : IntermediateField ℚ Ω := K (Fin.last k)
    let M : IntermediateField ℚ Ω := ⨆ j : Fin k, K' j
    have hdisj' : ∀ i : Fin k, K' i ⊓ (⨆ j ∈ Finset.univ.erase i, K' j) = ⊥ := by
      intro i
      rw [eq_bot_iff, ← hdisj i.castSucc]
      refine inf_le_inf_left _ (iSup₂_le fun j hj ↦ ?_)
      have hj' : j.castSucc ∈ Finset.univ.erase i.castSucc :=
        Finset.mem_erase.mpr
          ⟨Fin.castSucc_inj.ne.mpr (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
      exact le_iSup₂ (f := fun l _ ↦ K l) j.castSucc hj'
    have hFinM : Module.finrank ℚ ↥M = ∏ j : Fin k, Module.finrank ℚ (K' j) := ih K' hdisj'
    have hFinM_fd : FiniteDimensional ℚ ↥M := by
      have hpos : 0 < Module.finrank ℚ ↥M := by
        rw [hFinM]
        exact Finset.prod_pos fun j _ ↦ Module.finrank_pos
      exact Module.finite_of_finrank_pos hpos
    have _ : ∀ j : Fin k, Normal ℚ (K' j) := fun j ↦ (inferInstance : IsGalois ℚ (K' j)).to_normal
    have _ : Normal ℚ ↥M := inferInstance
    have _ : IsGalois ℚ ↥M := {}
    have hSupEq : (⨆ i : Fin (k + 1), K i) = M ⊔ L := by
      refine le_antisymm (iSup_le fun i ↦ ?_) ?_
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact le_sup_right
        · exact (le_iSup K' j).trans le_sup_left
      · exact sup_le (iSup_le fun j ↦ le_iSup K j.castSucc) (le_iSup K (Fin.last k))
    have hML : M ⊓ L = ⊥ := by
      rw [inf_comm, eq_bot_iff, ← hdisj (Fin.last k)]
      refine inf_le_inf_left _ (iSup_le fun j ↦ ?_)
      have hj' : j.castSucc ∈ Finset.univ.erase (Fin.last k) :=
        Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩
      exact le_iSup₂ (f := fun l _ ↦ K l) j.castSucc hj'
    let eSup : ↥(⨆ i : Fin (k + 1), K i) ≃ₐ[ℚ] ↥(M ⊔ L) :=
      IntermediateField.equivOfEq hSupEq
    rw [eSup.toLinearEquiv.finrank_eq,
      (IntermediateField.LinearDisjoint.of_inf_eq_bot hML).finrank_sup,
      hFinM, Fin.prod_univ_castSucc]

private noncomputable def zpowersMulEquivMultiplicativeZMod {G : Type*} [Group G] (g : G) (r : ℕ)
    (hr_pos : 0 < r) (hr : orderOf g = r) : Subgroup.zpowers g ≃* Multiplicative (ZMod r) :=
  have : NeZero r := ⟨hr_pos.ne'⟩
  let z1 : Multiplicative (ZMod r) := Multiplicative.ofAdd (1 : ZMod r)
  have hz1 : orderOf z1 = r := by
    change addOrderOf (1 : ZMod r) = r
    exact ZMod.addOrderOf_one r
  have htop : Subgroup.zpowers z1 = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x.toAdd : ZMod r) ∈ AddSubgroup.zmultiples (1 : ZMod r) := by
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨(x.toAdd).val, ?_⟩
      simp [zsmul_eq_mul]
    rw [AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨m, hm⟩ := hx
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨m, ?_⟩
    change Multiplicative.ofAdd (m • (1 : ZMod r)) = x
    rw [hm]
    rfl
  let toZMod : Subgroup.zpowers g →* Multiplicative (ZMod r) :=
    { toFun := fun x ↦ z1 ^ (Classical.choose (Subgroup.mem_zpowers_iff.mp x.2))
      map_one' := by
        have hk := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (1 : Subgroup.zpowers g).2)
        have hdvd : (r : ℤ) ∣
            Classical.choose (Subgroup.mem_zpowers_iff.mp (1 : Subgroup.zpowers g).2) := by
          rw [← hr, orderOf_dvd_iff_zpow_eq_one]
          exact hk
        rw [← hz1, orderOf_dvd_iff_zpow_eq_one] at hdvd
        exact hdvd
      map_mul' := fun x y ↦ by
        have hx := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp x.2)
        have hy := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp y.2)
        have hxy := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (x * y).2)
        set a := Classical.choose (Subgroup.mem_zpowers_iff.mp x.2)
        set b := Classical.choose (Subgroup.mem_zpowers_iff.mp y.2)
        set c := Classical.choose (Subgroup.mem_zpowers_iff.mp (x * y).2)
        have hpow : g ^ (c - (a + b)) = 1 := by
          rw [zpow_sub, zpow_add, hxy, hx, hy, Subgroup.coe_mul, mul_inv_cancel]
        have hdvd : (r : ℤ) ∣ c - (a + b) := by
          rw [← hr, orderOf_dvd_iff_zpow_eq_one]
          exact hpow
        rw [← hz1, orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_add, mul_inv_eq_one] at hdvd
        exact hdvd }
  have hbij : Function.Bijective toZMod := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · set a := Classical.choose (Subgroup.mem_zpowers_iff.mp x.2)
      set b := Classical.choose (Subgroup.mem_zpowers_iff.mp y.2)
      have ha := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp x.2)
      have hb := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp y.2)
      have hxy' : z1 ^ a = z1 ^ b := hxy
      have hpow1 : z1 ^ (a - b) = 1 := by
        rw [zpow_sub, hxy', mul_inv_cancel]
      have hdvd : (r : ℤ) ∣ a - b := by
        rw [← hz1, orderOf_dvd_iff_zpow_eq_one]
        exact hpow1
      rw [← hr, orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one, ha, hb] at hdvd
      exact Subtype.ext hdvd
    · have hy_mem : y ∈ Subgroup.zpowers z1 := htop ▸ Subgroup.mem_top y
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
      refine ⟨⟨g ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
      set a := Classical.choose (Subgroup.mem_zpowers_iff.mp
        (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩ : g ^ k ∈ Subgroup.zpowers g))
      have ha : g ^ a = g ^ k := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp
        (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩ : g ^ k ∈ Subgroup.zpowers g))
      have hpow1 : g ^ (a - k) = 1 := by
        rw [zpow_sub, ha, mul_inv_cancel]
      have hdvd : (r : ℤ) ∣ a - k := by
        rw [← hr, orderOf_dvd_iff_zpow_eq_one]
        exact hpow1
      rw [← hz1, orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one] at hdvd
      exact hdvd
  MulEquiv.ofBijective toZMod hbij

/-- **Inductive compositum class-group embedding (Section 3)**: given `s` Galois number fields
`K : Fin s → IntermediateField ℚ Ω` that are pairwise linearly disjoint over `ℚ` and classes
`c i : ClassGroup (𝓞 (K i))` such that `(c i) ^ (∏ j ≠ i, Module.finrank ℚ (K j))` has order
`r i`, the class group of the compositum `⨆ i, K i` contains a subgroup isomorphic to
`∀ i, Multiplicative (ZMod (r i))`. -/
theorem exists_compositum_subgroup_pi_zmod {Ω : Type*} [Field Ω] [CharZero Ω]
    (s : ℕ) (K : Fin s → IntermediateField ℚ Ω)
    [∀ i, NumberField (K i)] [∀ i, IsGalois ℚ (K i)]
    (hdisj : ∀ i, K i ⊓ (⨆ j ∈ Finset.univ.erase i, K j) = ⊥)
    (c : ∀ i, ClassGroup (𝓞 (K i))) (r : Fin s → ℕ)
    (hord : ∀ i,
      orderOf ((c i) ^ (∏ j ∈ Finset.univ.erase i, Module.finrank ℚ (K j))) = r i) :
    have _ : FiniteDimensional ℚ ↥(⨆ i, K i) := by
      have hFinE_eq := finrank_iSup_eq_prod s K hdisj
      refine Module.finite_of_finrank_pos ?_
      rw [hFinE_eq]
      exact Finset.prod_pos fun i _ ↦ Module.finrank_pos
    have _ : NumberField ↥(⨆ i, K i) := {}
    ∃ H : Subgroup (ClassGroup (𝓞 ↥(⨆ i, K i))),
      Nonempty (H ≃* ∀ i, Multiplicative (ZMod (r i))) := by
  intro hFinE hNumE
  classical
  cases s with
  | zero =>
    refine ⟨⊥, ⟨?_⟩⟩
    exact
      { toFun := fun _ ↦ 1
        invFun := fun _ ↦ 1
        left_inv := fun x ↦ Subsingleton.elim _ x
        right_inv := fun y ↦ Subsingleton.elim _ y
        map_mul' := fun _ _ ↦ by simp }
  | succ k =>
    let E : IntermediateField ℚ Ω := ⨆ i : Fin (k + 1), K i
    have hFinE_eq := finrank_iSup_eq_prod (k + 1) K hdisj
    have _ : ∀ i, Normal ℚ (K i) := fun i ↦ (inferInstance : IsGalois ℚ (K i)).to_normal
    have _ : Normal ℚ ↥E := inferInstance
    have hGalE : IsGalois ℚ ↥E := {}
    let algE : ∀ i : Fin (k + 1), Algebra (K i) ↥E :=
      fun i ↦ (IntermediateField.inclusion (le_iSup K i)).toAlgebra
    have towerE : ∀ i : Fin (k + 1), IsScalarTower ℚ (K i) ↥E :=
      fun _ ↦ .of_algebraMap_eq' rfl
    have hFinOE : ∀ i : Fin (k + 1), Module.Finite (𝓞 (K i)) (𝓞 ↥E) :=
      fun i ↦ Module.Finite.of_restrictScalars_finite ℤ (𝓞 (K i)) (𝓞 ↥E)
    let Φ : ClassGroup (𝓞 ↥E) →* ∀ i : Fin (k + 1), ClassGroup (𝓞 (K i)) :=
      MonoidHom.pi fun i ↦ ClassGroup.relNorm (𝓞 (K i))
    let d : ∀ i : Fin (k + 1), ClassGroup (𝓞 (K i)) :=
      fun i ↦ (c i) ^ (∏ j ∈ Finset.univ.erase i, Module.finrank ℚ (K j))
    have hSingle : ∀ i : Fin (k + 1),
        Φ (ClassGroup.extendedHom (𝓞 (K i)) (𝓞 ↥E) (c i)) = Pi.mulSingle i (d i) := by
      intro i
      let M_i : IntermediateField ℚ Ω := ⨆ j ∈ Finset.univ.erase i, K j
      let K_i : Fin k → IntermediateField ℚ Ω := fun l ↦ K (i.succAbove l)
      have hMi_eq : M_i = ⨆ l : Fin k, K_i l := by
        refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup_le fun l ↦ ?_)
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
          exact le_iSup K_i l
        · exact le_iSup₂ (f := fun j _ ↦ K j) (i.succAbove l)
            (Finset.mem_erase.mpr ⟨Fin.succAbove_ne i l, Finset.mem_univ _⟩)
      have hdisj_i : ∀ l : Fin k, K_i l ⊓ (⨆ m ∈ Finset.univ.erase l, K_i m) = ⊥ := by
        intro l
        rw [eq_bot_iff, ← hdisj (i.succAbove l)]
        refine inf_le_inf_left _ (iSup₂_le fun m hm ↦ ?_)
        have hm' : i.succAbove m ∈ Finset.univ.erase (i.succAbove l) :=
          Finset.mem_erase.mpr
            ⟨(Fin.succAbove_right_injective).ne (Finset.mem_erase.mp hm).1, Finset.mem_univ _⟩
        exact le_iSup₂ (f := fun j _ ↦ K j) (i.succAbove m) hm'
      have hFinKi := finrank_iSup_eq_prod k K_i hdisj_i
      let eMi : ↥M_i ≃ₐ[ℚ] ↥(⨆ l : Fin k, K_i l) := IntermediateField.equivOfEq hMi_eq
      have _ : Normal ℚ ↥(⨆ l : Fin k, K_i l) := inferInstance
      have hGalKi : IsGalois ℚ ↥(⨆ l : Fin k, K_i l) := {}
      have hGalMi : IsGalois ℚ ↥M_i := IsGalois.of_algEquiv eMi.symm
      have hFinMi_eq :
          Module.finrank ℚ ↥M_i = ∏ j ∈ Finset.univ.erase i, Module.finrank ℚ (K j) := by
        rw [eMi.toLinearEquiv.finrank_eq, hFinKi]
        have h1 : ∏ j : Fin (k + 1), Module.finrank ℚ (K j) =
            Module.finrank ℚ (K i) * ∏ l : Fin k, Module.finrank ℚ (K_i l) :=
          Fin.prod_univ_succAbove (fun j ↦ Module.finrank ℚ (K j)) i
        have h2 : ∏ j : Fin (k + 1), Module.finrank ℚ (K j) =
            Module.finrank ℚ (K i) * ∏ j ∈ Finset.univ.erase i, Module.finrank ℚ (K j) := by
          rw [mul_comm]
          exact (Finset.prod_erase_mul Finset.univ (fun j ↦ Module.finrank ℚ (K j))
            (Finset.mem_univ i)).symm
        exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h1.symm.trans h2)
      have hFinMi : FiniteDimensional ℚ ↥M_i := by
        refine Module.finite_of_finrank_pos ?_
        rw [hFinMi_eq]
        exact Finset.prod_pos fun j _ ↦ Module.finrank_pos
      have hNumMi : NumberField ↥M_i := {}
      have hKiMi_sup : K i ⊔ M_i = E := by
        refine le_antisymm
          (sup_le (le_iSup K i) (iSup₂_le fun j _ ↦ le_iSup K j)) (iSup_le fun j ↦ ?_)
        by_cases hji : j = i
        · subst hji
          exact le_sup_left
        · exact (le_iSup₂ (f := fun l _ ↦ K l) j
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)).trans le_sup_right
      ext j
      change ClassGroup.relNorm (𝓞 (K j)) (ClassGroup.extendedHom (𝓞 (K i)) (𝓞 ↥E) (c i)) =
        (Pi.mulSingle i (d i) : ∀ l, ClassGroup (𝓞 (K l))) j
      by_cases hji : j = i
      · subst hji
        rw [Pi.mulSingle_eq_same]
        rw [ClassGroup.relNorm_extendedHom]
        have _ : FiniteDimensional (K j) ↥E := FiniteDimensional.right ℚ (K j) ↥E
        have _ : Module.Free (K j) ↥E := Module.Free.of_divisionRing (K := K j) (V := ↥E)
        have _ : IsScalarTower (𝓞 (K j)) (K j) ↥E := IsScalarTower.of_algebraMap_eq' rfl
        have hfin_j :
            Module.finrank (𝓞 (K j)) (𝓞 ↥E) =
              ∏ l ∈ Finset.univ.erase j, Module.finrank ℚ (K l) := by
          rw [← IsFractionRing.finrank_eq (𝓞 (K j)) (K j) (𝓞 ↥E) ↥E]
          have hdisj_lin : (K j).LinearDisjoint M_i :=
            IntermediateField.LinearDisjoint.of_inf_eq_bot (hdisj j)
          have hfin_sup : Module.finrank ℚ ↥(K j ⊔ M_i) =
              Module.finrank ℚ (K j) * Module.finrank ℚ ↥M_i := hdisj_lin.finrank_sup
          let eSup : ↥(K j ⊔ M_i) ≃ₐ[ℚ] ↥E := IntermediateField.equivOfEq hKiMi_sup
          rw [eSup.toLinearEquiv.finrank_eq] at hfin_sup
          have hmul := Module.finrank_mul_finrank ℚ (K j) ↥E
          rw [hfin_sup] at hmul
          rw [Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul, hFinMi_eq]
        rw [hfin_j]
      · rw [Pi.mulSingle_eq_of_ne hji]
        have hjMi : K j ≤ M_i :=
          le_iSup₂ (f := fun l _ ↦ K l) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
        let alg_j_Mi : Algebra (K j) ↥M_i := (IntermediateField.inclusion hjMi).toAlgebra
        let alg_Mi_E : Algebra ↥M_i ↥E :=
          (IntermediateField.inclusion (le_sup_right.trans_eq hKiMi_sup)).toAlgebra
        have tower_j_Mi_E : IsScalarTower (K j) ↥M_i ↥E := .of_algebraMap_eq' rfl
        have tower_O : IsScalarTower (𝓞 (K j)) (𝓞 ↥M_i) (𝓞 ↥E) :=
          IsScalarTower.of_algebraMap_eq' rfl
        have hFin_j_Mi : Module.Finite (𝓞 (K j)) (𝓞 ↥M_i) :=
          Module.Finite.of_restrictScalars_finite ℤ (𝓞 (K j)) (𝓞 ↥M_i)
        have hFin_Mi_E : Module.Finite (𝓞 ↥M_i) (𝓞 ↥E) :=
          Module.Finite.of_restrictScalars_finite ℤ (𝓞 ↥M_i) (𝓞 ↥E)
        have hTowerNorm : ∀ x : ClassGroup (𝓞 ↥E),
            ClassGroup.relNorm (𝓞 (K j)) (ClassGroup.relNorm (𝓞 ↥M_i) x) =
              ClassGroup.relNorm (𝓞 (K j)) x := by
          intro x
          obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective x
          rw [ClassGroup.relNorm_mk0, ClassGroup.relNorm_mk0, ClassGroup.relNorm_mk0]
          congr 1
          ext1
          rw [Ideal.coe_relNorm0, Ideal.coe_relNorm0, Ideal.coe_relNorm0]
          exact Ideal.relNorm_relNorm (𝓞 (K j)) (𝓞 ↥M_i) (J : Ideal (𝓞 ↥E))
        rw [← hTowerNorm]
        suffices hzero :
            ClassGroup.relNorm (𝓞 ↥M_i) (ClassGroup.extendedHom (𝓞 (K i)) (𝓞 ↥E) (c i)) = 1 by
          rw [hzero, map_one]
        let algKi' : Algebra (K i) ↥(K i ⊔ M_i) :=
          (IntermediateField.inclusion le_sup_left).toAlgebra
        let algMi' : Algebra ↥M_i ↥(K i ⊔ M_i) :=
          (IntermediateField.inclusion le_sup_right).toAlgebra
        have hFinKiMi : FiniteDimensional ℚ ↥(K i ⊔ M_i) :=
          IntermediateField.finiteDimensional_sup (K i) M_i
        have hNumKiMi : NumberField ↥(K i ⊔ M_i) := {}
        have hFin_Mi_KiMi : Module.Finite (𝓞 ↥M_i) (𝓞 ↥(K i ⊔ M_i)) :=
          Module.Finite.of_restrictScalars_finite ℤ (𝓞 ↥M_i) (𝓞 ↥(K i ⊔ M_i))
        let eField : ↥(K i ⊔ M_i) ≃ₐ[ℚ] ↥E := IntermediateField.equivOfEq hKiMi_sup
        let eRing : 𝓞 ↥(K i ⊔ M_i) ≃+* 𝓞 ↥E := (RingOfIntegers.mapAlgEquiv eField).toRingEquiv
        let eAlg : 𝓞 ↥(K i ⊔ M_i) ≃ₐ[𝓞 ↥M_i] 𝓞 ↥E :=
          { eRing with
            commutes' := fun x ↦ by
              apply NumberField.RingOfIntegers.ext
              rfl }
        obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (c i)
        rw [← hI, ClassGroup.extendedHom_mk0, ClassGroup.relNorm_mk0]
        have hExt :
            ((I : Ideal (𝓞 (K i))).map (algebraMap (𝓞 (K i)) (𝓞 ↥E))) =
              ((I : Ideal (𝓞 (K i))).map (algebraMap (𝓞 (K i)) (𝓞 ↥(K i ⊔ M_i)))).map
                (eAlg : 𝓞 ↥(K i ⊔ M_i) →+* 𝓞 ↥E) := by
          rw [Ideal.map_map]
          congr 1
        have hNorm0Eq :
            Ideal.relNorm0 (𝓞 ↥M_i) (ClassGroup.extendedIdeal (𝓞 (K i)) (𝓞 ↥E) I) =
              Ideal.relNorm0 (𝓞 ↥M_i) (ClassGroup.extendedIdeal (𝓞 (K i)) (𝓞 ↥(K i ⊔ M_i)) I) := by
          ext1
          rw [Ideal.coe_relNorm0, Ideal.coe_relNorm0]
          have hExtNorm :
              Ideal.relNorm (𝓞 ↥M_i)
                  ((ClassGroup.extendedIdeal (𝓞 (K i)) (𝓞 ↥E) I : Ideal (𝓞 ↥E))) =
                Ideal.relNorm (𝓞 ↥M_i)
                  ((ClassGroup.extendedIdeal (𝓞 (K i)) (𝓞 ↥(K i ⊔ M_i)) I :
                    Ideal (𝓞 ↥(K i ⊔ M_i)))) := by
            change Ideal.relNorm (𝓞 ↥M_i)
                ((I : Ideal (𝓞 (K i))).map (algebraMap (𝓞 (K i)) (𝓞 ↥E))) =
              Ideal.relNorm (𝓞 ↥M_i)
                ((I : Ideal (𝓞 (K i))).map (algebraMap (𝓞 (K i)) (𝓞 ↥(K i ⊔ M_i))))
            rw [hExt]
            exact Ideal.relNorm_map_algEquiv eAlg _
          exact hExtNorm
        rw [hNorm0Eq]
        have h1 := relNorm_extendedHom_eq_one_of_disjoint (K i) M_i (hdisj i) (ClassGroup.mk0 I)
        dsimp only at h1
        rw [ClassGroup.extendedHom_mk0, ClassGroup.relNorm_mk0] at h1
        exact h1
    let R : Subgroup (∀ i : Fin (k + 1), ClassGroup (𝓞 (K i))) :=
      Subgroup.pi Set.univ fun i ↦ Subgroup.zpowers (d i)
    have hR_le : R ≤ Φ.range := by
      intro x hx
      rw [Subgroup.mem_pi] at hx
      have hprod_eq : ∏ i : Fin (k + 1), Pi.mulSingle i (x i) = x :=
        Finset.univ_prod_mulSingle x
      rw [← hprod_eq]
      refine prod_mem fun i _ ↦ ?_
      obtain ⟨m_i, hm_i⟩ := Subgroup.mem_zpowers_iff.mp (hx i (Set.mem_univ i))
      refine ⟨(ClassGroup.extendedHom (𝓞 (K i)) (𝓞 ↥E) (c i)) ^ m_i, ?_⟩
      rw [map_zpow, hSingle i, ← Pi.mulSingle_zpow, hm_i]
    let H' : Subgroup (ClassGroup (𝓞 ↥E)) := R.comap Φ
    let f : H' →* R :=
      { toFun := fun x ↦ ⟨Φ x.1, x.2⟩
        map_one' := by ext; simp
        map_mul' := fun x y ↦ by ext; simp }
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hR_le hy
      exact ⟨⟨x, hy⟩, rfl⟩
    obtain ⟨H, ⟨eH⟩⟩ := exists_subgroup_equiv_of_surjective H' f hf_surj
    let toPi : R →* ∀ i : Fin (k + 1), Subgroup.zpowers (d i) :=
      { toFun := fun x i ↦ ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
        map_one' := by ext; rfl
        map_mul' := fun _ _ ↦ by ext; rfl }
    let ePi : R ≃* ∀ i : Fin (k + 1), Subgroup.zpowers (d i) :=
      MulEquiv.ofBijective toPi
        ⟨fun x y hxy ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun hxy i)),
         fun y ↦ ⟨⟨fun i ↦ (y i).1, fun i _ ↦ (y i).2⟩, funext fun i ↦ Subtype.ext rfl⟩⟩
    have hr_pos : ∀ i : Fin (k + 1), 0 < r i := fun i ↦ (hord i) ▸ orderOf_pos (d i)
    let eZMod :
        (∀ i : Fin (k + 1), Subgroup.zpowers (d i)) ≃*
          ∀ i : Fin (k + 1), Multiplicative (ZMod (r i)) :=
      MulEquiv.piCongrRight fun i ↦
        zpowersMulEquivMultiplicativeZMod (d i) (r i) (hr_pos i) (hord i)
    exact ⟨H, ⟨eH.trans (ePi.trans eZMod)⟩⟩

end InductiveCompositum

end Papers.arxiv_2011_07409
