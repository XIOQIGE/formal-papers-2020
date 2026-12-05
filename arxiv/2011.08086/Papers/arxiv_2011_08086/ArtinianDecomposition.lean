module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Faridian, "A Note on Projective
   Modules", arXiv:2011.08086 (v1), https://arxiv.org/abs/2011.08086v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2011_08086.Preliminaries

import PaperLib.RingTheory.FinitisticDimension.Perfect
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Projective Module Decomposition over Commutative Artinian Rings

Formalization of Corollary 3.6 of Hossein Faridian, *A Note on Projective Modules*
(`main.tex`, `arXiv:2011.08086v1`), grounded in canonical carriers
from `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Artinian rings are perfect (`instIsLeftPerfectOfIsArtinianRing`)**: any commutative Artinian
   ring `R` has nilpotent (hence left T-nilpotent) Jacobson radical and semisimple quotient
   `R ⧸ Ring.jacobson R`, so `Ring.IsLeftPerfect R` holds by `lemma_2_5`.
2. **Zeroth dual Bass number (`dualBassNumberZero`)**: for a prime
   $\mathfrak{p} \in \mathrm{Spec}(R)$ and an $R$-module $P$, `dualBassNumberZero R P p` is the
   vector-space rank over $R_{\mathfrak{p}} / \mathfrak{p} R_{\mathfrak{p}}$ of
   $(R_{\mathfrak{p}} / \mathfrak{p} R_{\mathfrak{p}}) \otimes_{R_{\mathfrak{p}}}
   \mathrm{Hom}_R(R_{\mathfrak{p}}, P)$.
3. **Freeness of projective modules over local rings with T-nilpotent maximal ideal**: lifting a
   residue-field basis of $(A / \mathfrak{m}) \otimes_A M$ to `(ι →₀ A) →ₗ[A] M`, T-nilpotent
   Nakayama (`Ideal.IsTNilpotent.nakayama`) yields surjectivity, projectivity splits the map, and
   Bass's local projective Nakayama lemma
   (`Module.Projective.subsingleton_of_maximalIdeal_smul_eq_top`) forces the kernel to vanish
   without finite generation hypotheses.
4. **Artinian ring and projective module decomposition (`corollary_3_6`, `corollary_3_6_finite`)**:
   decomposing $R \simeq_R \prod_{\mathfrak{p} \in \mathrm{Spec}(R)} R_{\mathfrak{p}}$ via
   `IsArtinianRing.quotNilradicalPowEquivPi` and `IsArtinianRing.isNilpotent_nilradical`,
   identifying $\mathrm{Hom}_R(R_{\mathfrak{p}}, P) \simeq_{R_{\mathfrak{p}}} P_{\mathfrak{p}}$
   and $R_{\mathfrak{p}} \simeq_R P_R(R/\mathfrak{p})$, and establishing the product
   decomposition of any projective $R$-module $P$ into free summands of $P_R(R/\mathfrak{p})$
   indexed by `(dualBassNumberZero R P p).out` (and its function-space form when `P` is finitely
   generated), together with a concrete non-reduced multi-prime infinite-rank non-vacuity witness.

## Main declarations

- `Papers.arxiv_2011_08086.instIsLeftPerfectOfIsArtinianRing`
- `Papers.arxiv_2011_08086.dualBassNumberZero`,
  `Papers.arxiv_2011_08086.dualBassNumberZero_def`
- `Papers.arxiv_2011_08086.exists_finsupp_linearEquiv_of_isLocalRing_of_isTNilpotent`,
  `Papers.arxiv_2011_08086.isTNilpotent_maximalIdeal_atPrime`
- `Papers.arxiv_2011_08086.artinianRingEquivPiAtPrime`,
  `Papers.arxiv_2011_08086.moduleEquivPiHomAtPrime`,
  `Papers.arxiv_2011_08086.projective_homAtPrime`,
  `Papers.arxiv_2011_08086.homAtPrimeEquivLocalizedModule`,
  `Papers.arxiv_2011_08086.atPrimeEquivProjCoverObj`
- `Papers.arxiv_2011_08086.corollary_3_6`,
  `Papers.arxiv_2011_08086.corollary_3_6_finite`,
  `Papers.arxiv_2011_08086.exists_nonreduced_artinian_and_infinite_projective_witness`

## Source correspondence

Informal source `main.tex` (`arXiv:2011.08086v1`), Section 3
(lines 484–496):
- Corollary 3.6: `instIsLeftPerfectOfIsArtinianRing`, `dualBassNumberZero`,
  `corollary_3_6`, `corollary_3_6_finite`, and
  `exists_nonreduced_artinian_and_infinite_projective_witness`.

## Formalization notes

In `main.tex` (`arXiv:2011.08086v1`), Corollary 3.6 writes an inner power
$P_R(R/\mathfrak{p})^{\pi_0(\mathfrak{p}, P)}$ while its proof identifies each factor
$T_{\mathfrak{p}}$ as a free $R_{\mathfrak{p}}$-module of rank $\pi_0(\mathfrak{p}, P)$ (a direct
sum). Accordingly, `corollary_3_6` uses a direct sum (`Finsupp`, `→₀`) for arbitrary projective
modules $P$, and `corollary_3_6_finite` proves the function-space product (`→`) under
`[Module.Finite R P]`; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08086

open Cardinal TensorProduct

/-! ### 1. Commutative Artinian rings are left perfect and zeroth dual Bass numbers -/

section ArtinianPerfectAndDualBass

universe u v

/-- Scalar action of $R_{\mathfrak{p}}$ on $\mathrm{Hom}_R(R_{\mathfrak{p}}, P)$ given by
precomposition with multiplication in $R_{\mathfrak{p}}$: $(a \cdot f)(x) = f(ax)$. -/
noncomputable def smulAtPrimeHom {R : Type u} [CommRing R]
    {P : Type v} [AddCommGroup P] [Module R P] {I : Ideal R} [I.IsPrime]
    (a : Localization.AtPrime I) (f : Localization.AtPrime I →ₗ[R] P) :
    Localization.AtPrime I →ₗ[R] P where
  toFun x := f (a * x)
  map_add' x y := by rw [mul_add, map_add]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [mul_smul_comm]
    exact f.map_smul r (a * x)

/-- Canonical $R_{\mathfrak{p}}$-module structure on $\mathrm{Hom}_R(R_{\mathfrak{p}}, P)$ given
by precomposition with multiplication in $R_{\mathfrak{p}}$: $(a \cdot f)(x) = f(ax)$. -/
noncomputable scoped instance instModuleAtPrimeHom {R : Type u} [CommRing R]
    {P : Type v} [AddCommGroup P] [Module R P] {I : Ideal R} [I.IsPrime] :
    Module (Localization.AtPrime I) (Localization.AtPrime I →ₗ[R] P) where
  smul := smulAtPrimeHom
  one_smul f := LinearMap.ext fun x ↦ congrArg f (one_mul x)
  mul_smul a b f := LinearMap.ext fun x ↦
    congrArg f ((mul_assoc a b x).trans (mul_left_comm a b x))
  smul_zero _ := LinearMap.ext fun _ ↦ rfl
  smul_add _ _ _ := LinearMap.ext fun _ ↦ rfl
  add_smul a b f := LinearMap.ext fun x ↦
    (congrArg f (add_mul a b x)).trans (map_add f (a * x) (b * x))
  zero_smul f := LinearMap.ext fun x ↦ (congrArg f (zero_mul x)).trans (map_zero f)

scoped instance instIsScalarTowerAtPrimeHom {R : Type u} [CommRing R]
    {P : Type v} [AddCommGroup P] [Module R P] {I : Ideal R} [I.IsPrime] :
    IsScalarTower R (Localization.AtPrime I) (Localization.AtPrime I →ₗ[R] P) where
  smul_assoc r a f := LinearMap.ext fun x ↦
    (congrArg f (smul_mul_assoc r a x)).trans (f.map_smul r (a * x))

/-- Every commutative Artinian ring `R` is left perfect, since `R ⧸ Ring.jacobson R` is
semisimple and `Ring.jacobson R` is nilpotent (hence left T-nilpotent). -/
noncomputable scoped instance instIsLeftPerfectOfIsArtinianRing
    (R : Type u) [CommRing R] [IsArtinianRing R] : Ring.IsLeftPerfect R :=
  ((lemma_2_5 R).out 1 4).mpr
    (⟨inferInstance,
      Ideal.IsLeftTNilpotent.of_isNilpotent (IsArtinianRing.isNilpotent_jacobson R)⟩ :
      IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ (Ring.jacobson R).IsLeftTNilpotent)

/-- The zeroth dual Bass number $\pi_0(\mathfrak{p}, P)$ of an $R$-module $P$ at a prime
$\mathfrak{p} \in \mathrm{Spec}(R)$, defined as the rank over
$R_{\mathfrak{p}} / \mathfrak{p} R_{\mathfrak{p}}$ of
$(R_{\mathfrak{p}} / \mathfrak{p} R_{\mathfrak{p}}) \otimes_{R_{\mathfrak{p}}}
\mathrm{Hom}_R(R_{\mathfrak{p}}, P)$. -/
noncomputable def dualBassNumberZero (R : Type u) (P : Type v)
    [CommRing R] [AddCommGroup P] [Module R P] (p : PrimeSpectrum R) : Cardinal :=
  Module.rank (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal))
    (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)
      ⊗[Localization.AtPrime p.asIdeal] (Localization.AtPrime p.asIdeal →ₗ[R] P))

/-- Definitional expansion of `dualBassNumberZero`. -/
theorem dualBassNumberZero_def (R : Type u) (P : Type v)
    [CommRing R] [AddCommGroup P] [Module R P] (p : PrimeSpectrum R) :
    dualBassNumberZero R P p =
      Module.rank (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal))
        (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)
          ⊗[Localization.AtPrime p.asIdeal] (Localization.AtPrime p.asIdeal →ₗ[R] P)) :=
  rfl

end ArtinianPerfectAndDualBass

/-! ### 2. Projective modules over local rings with T-nilpotent maximal ideal are free -/

section LocalTNilpotentFree

universe u w

/-- Over a commutative local ring `A` whose maximal ideal is T-nilpotent, every projective
`A`-module `M` (without finite generation assumptions) is free of rank equal to the dimension of
`(A ⧸ maximalIdeal A) ⊗[A] M` over the residue field `IsLocalRing.ResidueField A`. -/
theorem exists_finsupp_linearEquiv_of_isLocalRing_of_isTNilpotent
    {A : Type u} [CommRing A] [IsLocalRing A]
    (hm : (IsLocalRing.maximalIdeal A).IsTNilpotent)
    (M : Type w) [AddCommGroup M] [Module A M] [Module.Projective A M] :
    Nonempty (((Module.rank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M)).out →₀ A) ≃ₗ[A] M) := by
  classical
  let m := IsLocalRing.maximalIdeal A
  let k := IsLocalRing.ResidueField A
  let V := k ⊗[A] M
  let ι := (Module.rank k V).out
  let B₀ := Module.Free.chooseBasis k V
  have hcard : #(Module.Free.ChooseBasisIndex k V) = Module.rank k V :=
    (Module.Free.rank_eq_card_chooseBasisIndex k V).symm
  obtain ⟨eι⟩ : Nonempty (ι ≃ Module.Free.ChooseBasisIndex k V) :=
    Cardinal.eq.mp ((Cardinal.mk_out _).trans hcard.symm)
  let B : Module.Basis ι k V := B₀.reindex eι.symm
  let eQuot : V ≃ₗ[A] M ⧸ m • (⊤ : Submodule A M) :=
    TensorProduct.quotTensorEquivQuotSMul M m
  choose v hv using fun i : ι ↦ Submodule.Quotient.mk_surjective _ (eQuot (B i))
  let f : (ι →₀ A) →ₗ[A] M := Finsupp.linearCombination A v
  have hf_surj : Function.Surjective f := LinearMap.range_eq_top.mp <|
    (hm.isSuperfluous M).eq_top_of_sup_eq_top <| eq_top_iff.mpr fun x _ ↦ by
      let c := B.repr (eQuot.symm (Submodule.Quotient.mk x))
      choose r hr using fun i : ι ↦ IsLocalRing.residue_surjective (c i)
      let y : M := ∑ i ∈ c.support, r i • v i
      refine Submodule.mem_sup.mpr ⟨x - y, ?_, y,
        ⟨∑ i ∈ c.support, Finsupp.single i (r i), by simp [f, y, map_sum]⟩, sub_add_cancel x y⟩
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      have hsum_V : eQuot.symm (Submodule.Quotient.mk x) =
          ∑ i ∈ c.support, IsLocalRing.residue A (r i) • B i := by
        calc eQuot.symm (Submodule.Quotient.mk x)
            = ∑ i ∈ c.support, c i • B i := by
              simpa [c, Finsupp.linearCombination_apply, Finsupp.sum] using
                (B.linearCombination_repr (eQuot.symm (Submodule.Quotient.mk x))).symm
          _ = ∑ i ∈ c.support, IsLocalRing.residue A (r i) • B i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hr i]
      have hterm (i : ι) :
          (Submodule.Quotient.mk (r i • v i) : M ⧸ m • (⊤ : Submodule A M)) =
            eQuot (IsLocalRing.residue A (r i) • B i) := by
        have hsmul : IsLocalRing.residue A (r i) • B i = r i • B i := rfl
        rw [hsmul, eQuot.map_smul, ← hv i, Submodule.Quotient.mk_smul]
      calc (Submodule.Quotient.mk x : M ⧸ m • (⊤ : Submodule A M))
          = eQuot (eQuot.symm (Submodule.Quotient.mk x)) := (eQuot.apply_symm_apply _).symm
        _ = eQuot (∑ i ∈ c.support, IsLocalRing.residue A (r i) • B i) := by rw [hsum_V]
        _ = ∑ i ∈ c.support, eQuot (IsLocalRing.residue A (r i) • B i) :=
              map_sum eQuot.toLinearMap _ _
        _ = ∑ i ∈ c.support, Submodule.Quotient.mk (r i • v i) :=
              Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
        _ = Submodule.Quotient.mk y := (map_sum (m • (⊤ : Submodule A M)).mkQ _ _).symm
  have hf_ker : LinearMap.ker f ≤ m • (⊤ : Submodule A (ι →₀ A)) := fun g hg ↦ by
    have hsum_zero : ∑ i ∈ g.support, g i • v i = 0 := by
      simpa [f, LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum] using hg
    have hlin : (Finsupp.linearCombination k B)
        (Finsupp.mapRange (IsLocalRing.residue A) (map_zero _) g) = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_subset Finsupp.support_mapRange
        (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
      have hterm (i : ι) :
          IsLocalRing.residue A (g i) • B i =
            eQuot.symm (Submodule.Quotient.mk (g i • v i)) := by
        calc IsLocalRing.residue A (g i) • B i
            = g i • B i := rfl
          _ = g i • eQuot.symm (Submodule.Quotient.mk (v i)) := by
                rw [hv i, eQuot.symm_apply_apply]
          _ = eQuot.symm (g i • Submodule.Quotient.mk (v i)) := (eQuot.symm.map_smul _ _).symm
          _ = eQuot.symm (Submodule.Quotient.mk (g i • v i)) := rfl
      calc ∑ i ∈ g.support, IsLocalRing.residue A (g i) • B i
          = ∑ i ∈ g.support, eQuot.symm (Submodule.Quotient.mk (g i • v i)) :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = eQuot.symm (∑ i ∈ g.support, Submodule.Quotient.mk (g i • v i)) :=
              (map_sum eQuot.symm.toLinearMap _ _).symm
        _ = eQuot.symm (Submodule.Quotient.mk (∑ i ∈ g.support, g i • v i)) :=
              congrArg eQuot.symm (map_sum (m • (⊤ : Submodule A M)).mkQ _ _).symm
        _ = 0 := by rw [hsum_zero, Submodule.Quotient.mk_zero, map_zero]
    have hmap_zero := (linearIndependent_iff.mp B.linearIndependent) _ hlin
    rw [← g.sum_single]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hgi : g i ∈ m :=
      (IsLocalRing.residue_eq_zero_iff (g i)).mp (DFunLike.congr_fun hmap_zero i)
    rw [show Finsupp.single i (g i) = g i • Finsupp.single i (1 : A) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem_smul hgi Submodule.mem_top
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf_surj
  let projKer : (ι →₀ A) →ₗ[A] LinearMap.ker f :=
    { toFun := fun z ↦ ⟨z - s (f z), by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply f s, hs, LinearMap.id_apply,
          sub_self]⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun a z ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
  have hprojKer_sec (y : LinearMap.ker f) : projKer y.1 = y := Subtype.ext <| by
    change y.1 - s (f y.1) = y.1
    rw [LinearMap.mem_ker.mp y.2, map_zero, sub_zero]
  have hproj_ker : Module.Projective A (LinearMap.ker f) :=
    Module.Projective.of_split (Submodule.subtype (LinearMap.ker f)) projKer
      (LinearMap.ext hprojKer_sec)
  have hker_top : m • (⊤ : Submodule A (LinearMap.ker f)) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    have hy_mem : y ∈ Submodule.map projKer (m • (⊤ : Submodule A (ι →₀ A))) :=
      ⟨y.1, hf_ker y.2, hprojKer_sec y⟩
    rw [Submodule.map_smul'', Submodule.map_top] at hy_mem
    exact smul_mono_right m (le_top : LinearMap.range projKer ≤ ⊤) hy_mem
  have hsub : Subsingleton (LinearMap.ker f) :=
    Module.Projective.subsingleton_of_maximalIdeal_smul_eq_top hker_top
  have hf_inj : Function.Injective f := LinearMap.ker_eq_bot.mp <|
    eq_bot_iff.mpr fun z hz ↦ (Submodule.mem_bot _).mpr <|
      congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : LinearMap.ker f) 0)
  exact ⟨LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩⟩

/-- For any prime `p` of a commutative Artinian ring `R`, the maximal ideal of the local ring
`Localization.AtPrime p.asIdeal` is T-nilpotent. -/
theorem isTNilpotent_maximalIdeal_atPrime (R : Type u) [CommRing R] [IsArtinianRing R]
    (p : PrimeSpectrum R) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).IsTNilpotent := by
  have hnil : IsNilpotent (Ring.jacobson (Localization.AtPrime p.asIdeal)) :=
    IsArtinianRing.isNilpotent_jacobson (Localization.AtPrime p.asIdeal)
  rw [← Ideal.jacobson_bot,
    IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal (Localization.AtPrime p.asIdeal))
      top_ne_bot.symm] at hnil
  exact Ideal.IsTNilpotent.of_isNilpotent hnil

end LocalTNilpotentFree

/-! ### 3. Product decomposition of Artinian rings, Hom-localization, and projective covers -/

section ArtinianStructure

universe u v

private noncomputable def artinianRingEquivPiQuotPow (R : Type u) [CommRing R] [IsArtinianRing R] :
    Σ n : ℕ, R ≃ₐ[R] ∀ p : PrimeSpectrum R, R ⧸ p.asIdeal ^ n := by
  let hnil := IsArtinianRing.isNilpotent_nilradical R
  let n : ℕ := hnil.choose
  have hn : nilradical R ^ n = ⊥ := hnil.choose_spec
  let eBot : R ≃ₐ[R] R ⧸ nilradical R ^ n :=
    { toFun := Ideal.Quotient.mk (nilradical R ^ n)
      invFun := Quotient.lift id fun a b hab ↦
        sub_eq_zero.mp (Ideal.mem_bot.mp (hn ▸ (Submodule.quotientRel_def _).mp hab))
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let eMax := IsArtinianRing.quotNilradicalPowEquivPi R n
  let eSpec : (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ n) ≃ₐ[R]
      ∀ p : PrimeSpectrum R, R ⧸ p.asIdeal ^ n :=
    { toFun := fun f p ↦ f (IsArtinianRing.primeSpectrumEquivMaximalSpectrum p)
      invFun := fun g I ↦ g (IsArtinianRing.primeSpectrumEquivMaximalSpectrum.symm I)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  exact ⟨n, (eBot.trans eMax).trans eSpec⟩

private theorem isLocalization_atPrime_quotient_pow
    (R : Type u) [CommRing R] [IsArtinianRing R] {n : ℕ}
    (eProd : R ≃ₐ[R] ∀ p : PrimeSpectrum R, R ⧸ p.asIdeal ^ n)
    (heProd : ∀ (r : R) (p : PrimeSpectrum R), eProd r p = Ideal.Quotient.mk (p.asIdeal ^ n) r)
    (p : PrimeSpectrum R) :
    IsLocalization.AtPrime (R ⧸ p.asIdeal ^ n) p.asIdeal where
  map_units s := by
    have hmax : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
    have hsup1 : (1 : R) ∈ p.asIdeal ⊔ Ideal.span {(s : R)} :=
      (Ideal.isMaximal_iff.mp hmax).2 (p.asIdeal ⊔ Ideal.span {(s : R)}) (s : R)
        le_sup_left s.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hcop : IsCoprime (p.asIdeal ^ n) (Ideal.span {(s : R)}) :=
      IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.mpr
        (Ideal.eq_top_of_isUnit_mem _ hsup1 isUnit_one))
    have h1_mem : (1 : R) ∈ p.asIdeal ^ n ⊔ Ideal.span {(s : R)} :=
      (Ideal.isCoprime_iff_sup_eq.mp hcop) ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1_mem
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (p.asIdeal ^ n) c, ?_⟩
    change Ideal.Quotient.mk (p.asIdeal ^ n) (s : R) * Ideal.Quotient.mk (p.asIdeal ^ n) c = 1
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (p.asIdeal ^ n)), Ideal.Quotient.eq]
    have hdiff : (s : R) * c - 1 = -a := by linear_combination hab
    rw [hdiff]
    exact neg_mem ha
  surj z := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨(r, 1), by simp⟩
  exists_of_eq {x y} hxy := by
    classical
    have : Fintype (PrimeSpectrum R) := Fintype.ofFinite (PrimeSpectrum R)
    have hnotle (q : PrimeSpectrum R) (hqp : q ≠ p) : ¬ q.asIdeal ≤ p.asIdeal := by
      intro hle
      have hmax : q.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q.asIdeal
      exact hqp (PrimeSpectrum.ext (hmax.eq_of_le p.isPrime.ne_top hle))
    choose a haq hap using fun q : {q : PrimeSpectrum R // q ≠ p} ↦
      IsConcreteLE.not_le_iff_exists.mp (hnotle q.1 q.2)
    let c : R := (∏ q ∈ (Finset.univ.erase p).attach, a ⟨q.1, (Finset.mem_erase.mp q.2).1⟩) ^ n
    have hc_mem : c ∈ p.asIdeal.primeCompl := by
      refine Submonoid.pow_mem _ (Submonoid.prod_mem _ fun q _ ↦ ?_) n
      exact hap ⟨q.1, (Finset.mem_erase.mp q.2).1⟩
    refine ⟨⟨c, hc_mem⟩, ?_⟩
    apply eProd.injective
    ext q
    rw [map_mul, map_mul]
    change (eProd c * eProd x) q = (eProd c * eProd y) q
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [heProd x q, heProd y q]
      exact congrArg (eProd c q * ·) hxy
    · have hprod_mem : (∏ r ∈ (Finset.univ.erase p).attach,
          a ⟨r.1, (Finset.mem_erase.mp r.2).1⟩) ∈ q.asIdeal := by
        have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach _ ⟨q, hq_mem⟩)]
        exact q.asIdeal.mul_mem_right _ (haq ⟨q, hqp⟩)
      have hmem_q : c ∈ q.asIdeal ^ n := Ideal.pow_mem_pow hprod_mem n
      have hcq : eProd c q = 0 := by
        rw [heProd c q, Ideal.Quotient.eq_zero_iff_mem]
        exact hmem_q
      rw [hcq, zero_mul, zero_mul]

/-- Any commutative Artinian ring `R` is `R`-algebra isomorphic to the finite product of its
localizations `Localization.AtPrime p.asIdeal` over `p : PrimeSpectrum R`. -/
theorem artinianRingEquivPiAtPrime (R : Type u) [CommRing R] [IsArtinianRing R] :
    Nonempty (R ≃ₐ[R] ∀ p : PrimeSpectrum R, Localization.AtPrime p.asIdeal) := by
  obtain ⟨n, eProd⟩ := artinianRingEquivPiQuotPow R
  have heProd (r : R) (p : PrimeSpectrum R) :
      eProd r p = Ideal.Quotient.mk (p.asIdeal ^ n) r := by
    have hcomm := congr_fun (eProd.commutes r) p
    simpa [Algebra.algebraMap_eq_smul_one] using hcomm
  have (p : PrimeSpectrum R) : IsLocalization.AtPrime (R ⧸ p.asIdeal ^ n) p.asIdeal :=
    isLocalization_atPrime_quotient_pow R eProd heProd p
  let eLoc (p : PrimeSpectrum R) : (R ⧸ p.asIdeal ^ n) ≃ₐ[R] Localization.AtPrime p.asIdeal :=
    IsLocalization.algEquiv p.asIdeal.primeCompl
      (R ⧸ p.asIdeal ^ n) (Localization.AtPrime p.asIdeal)
  exact ⟨eProd.trans (AlgEquiv.piCongrRight eLoc)⟩

/-- Any module `P` over a commutative Artinian ring `R` decomposes `R`-linearly as the product of
$\mathrm{Hom}_R(R_{\mathfrak{p}}, P)$ over $\mathfrak{p} \in \mathrm{Spec}(R)$. -/
theorem moduleEquivPiHomAtPrime (R : Type u) [CommRing R] [IsArtinianRing R]
    (P : Type v) [AddCommGroup P] [Module R P] :
    Nonempty (P ≃ₗ[R] ∀ p : PrimeSpectrum R, (Localization.AtPrime p.asIdeal →ₗ[R] P)) := by
  classical
  have : Fintype (PrimeSpectrum R) := Fintype.ofFinite (PrimeSpectrum R)
  obtain ⟨eLoc⟩ := artinianRingEquivPiAtPrime R
  let L := fun p : PrimeSpectrum R ↦ Localization.AtPrime p.asIdeal
  let eHom : ((∀ p, L p) →ₗ[R] P) ≃ₗ[R] ∀ p, (L p →ₗ[R] P) :=
    { toFun := fun φ p ↦ φ ∘ₗ LinearMap.single R L p
      invFun := fun ψ ↦ ∑ p : PrimeSpectrum R, ψ p ∘ₗ LinearMap.proj p
      left_inv := fun φ ↦ LinearMap.ext fun g ↦ by
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.single_apply]
        rw [← map_sum, Finset.univ_sum_single g]
      right_inv := fun ψ ↦ funext fun p ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.sum_apply,
          LinearMap.proj_apply]
        rw [Finset.sum_eq_single p]
        · change ψ p (Pi.single p x p) = ψ p x
          rw [Pi.single_eq_same]
        · intro q _ hqp
          rw [Pi.single_eq_of_ne hqp, map_zero]
        · intro hp
          exact absurd (Finset.mem_univ p) hp
      map_add' := fun _ _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  exact ⟨(LinearMap.ringLmapEquivSelf R R P).symm.trans
    ((eLoc.toLinearEquiv.arrowCongr (LinearEquiv.refl R P)).trans eHom)⟩

/-- If `P` is a projective module over a commutative Artinian ring `R`, then
$\mathrm{Hom}_R(R_{\mathfrak{p}}, P)$ is a projective $R_{\mathfrak{p}}$-module for every
$\mathfrak{p} \in \mathrm{Spec}(R)$. -/
theorem projective_homAtPrime {R : Type u} [CommRing R] [IsArtinianRing R]
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P]
    (p : PrimeSpectrum R) :
    Module.Projective (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal →ₗ[R] P) := by
  classical
  obtain ⟨eLoc⟩ := artinianRingEquivPiAtPrime R
  let A := Localization.AtPrime p.asIdeal
  have hsurj : Function.Surjective (algebraMap R A) :=
    IsArtinianRing.localization_surjective p.asIdeal.primeCompl A
  let σ : A →ₗ[R] R := eLoc.symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.single R (fun q : PrimeSpectrum R ↦ Localization.AtPrime q.asIdeal) p
  have hσ_sec (a : A) : algebraMap R A (σ a) = a := by
    have hcomm := congr_fun (eLoc.commutes (σ a)) p
    have hsingle : eLoc (σ a) = Pi.single p a := eLoc.apply_symm_apply _
    simpa [Algebra.algebraMap_eq_smul_one, hsingle] using hcomm.symm
  let ret : P →ₗ[R] (A →ₗ[R] P) :=
    { toFun := fun m ↦
        { toFun := fun a ↦ σ a • m
          map_add' := fun a b ↦ by rw [map_add, add_smul]
          map_smul' := fun r a ↦ by
            simp only [RingHom.id_apply, map_smul, smul_eq_mul, mul_smul] }
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun a ↦ smul_add _ _ _
      map_smul' := fun r m ↦ LinearMap.ext fun a ↦ smul_comm _ _ _ }
  let sec : (A →ₗ[R] P) →ₗ[R] P :=
    { toFun := fun f ↦ f 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hret_sec : ret ∘ₗ sec = LinearMap.id := LinearMap.ext fun f ↦ LinearMap.ext fun a ↦ by
    change σ a • f 1 = f a
    rw [← f.map_smul, ← Algebra.algebraMap_eq_smul_one, hσ_sec]
  have hprojR : Module.Projective R (A →ₗ[R] P) := Module.Projective.of_split sec ret hret_sec
  refine Module.Projective.of_lifting_property' fun {E F} _ _ _ _ g h hg ↦ ?_
  let _ : Module R E := Module.compHom E (algebraMap R A)
  let _ : Module R F := Module.compHom F (algebraMap R A)
  let gR : E →ₗ[R] F :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r x ↦ g.map_smul (algebraMap R A r) x }
  let hR : (A →ₗ[R] P) →ₗ[R] F :=
    { toFun := h
      map_add' := h.map_add
      map_smul' := fun r f ↦ by
        change h (r • f) = algebraMap R A r • h f
        rw [← algebraMap_smul A r f]
        exact h.map_smul (algebraMap R A r) f }
  obtain ⟨u, hu⟩ := Module.projective_lifting_property gR hR hg
  refine ⟨{ toFun := u, map_add' := u.map_add, map_smul' := fun a x ↦ ?_ },
    LinearMap.ext fun x ↦ LinearMap.congr_fun hu x⟩
  obtain ⟨r, rfl⟩ := hsurj a
  change u (algebraMap R (Localization.AtPrime p.asIdeal) r • x) =
    algebraMap R (Localization.AtPrime p.asIdeal) r • u x
  rw [algebraMap_smul (Localization.AtPrime p.asIdeal) r x]
  exact u.map_smul r x

/-- For any module `P` over a commutative Artinian ring `R` and any prime
$\mathfrak{p} \in \mathrm{Spec}(R)$, there is a canonical $R_{\mathfrak{p}}$-linear isomorphism
$\mathrm{Hom}_R(R_{\mathfrak{p}}, P) \simeq_{R_{\mathfrak{p}}} P_{\mathfrak{p}}$. -/
theorem homAtPrimeEquivLocalizedModule (R : Type u) [CommRing R] [IsArtinianRing R]
    (P : Type v) [AddCommGroup P] [Module R P] (p : PrimeSpectrum R) :
    Nonempty ((Localization.AtPrime p.asIdeal →ₗ[R] P) ≃ₗ[Localization.AtPrime p.asIdeal]
      LocalizedModule p.asIdeal.primeCompl P) := by
  classical
  obtain ⟨eLoc⟩ := artinianRingEquivPiAtPrime R
  have hsurj : Function.Surjective (algebraMap R (Localization.AtPrime p.asIdeal)) :=
    IsArtinianRing.localization_surjective p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
  let σ : Localization.AtPrime p.asIdeal →ₗ[R] R := eLoc.symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.single R (fun q : PrimeSpectrum R ↦ Localization.AtPrime q.asIdeal) p
  have hσ_sec (a : Localization.AtPrime p.asIdeal) :
      algebraMap R (Localization.AtPrime p.asIdeal) (σ a) = a := by
    have hcomm := congr_fun (eLoc.commutes (σ a)) p
    have hsingle : eLoc (σ a) = Pi.single p a := eLoc.apply_symm_apply _
    simpa [Algebra.algebraMap_eq_smul_one, hsingle] using hcomm.symm
  let ep : R := σ 1
  have hep_mem : ep ∈ p.asIdeal.primeCompl :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal) p.asIdeal ep).mp
      (by rw [hσ_sec]; exact isUnit_one)
  have hep_mul_σ (a : Localization.AtPrime p.asIdeal) : ep * σ a = σ a := by
    apply eLoc.injective
    ext q
    rw [map_mul]
    have h1 : eLoc ep = Pi.single p (1 : Localization.AtPrime p.asIdeal) := eLoc.apply_symm_apply _
    have ha : eLoc (σ a) = Pi.single p a := eLoc.apply_symm_apply _
    rw [h1, ha]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [Pi.single_eq_of_ne hqp]
  have hs_mul_σ (s : p.asIdeal.primeCompl) (a : Localization.AtPrime p.asIdeal) :
      (s : R) * σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s) = σ a := by
    apply eLoc.injective
    ext q
    rw [map_mul]
    have h1 : eLoc (σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s)) =
        Pi.single p (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s) :=
      eLoc.apply_symm_apply _
    have h2 : eLoc (σ a) = Pi.single p a := eLoc.apply_symm_apply _
    rw [h1, h2]
    by_cases hqp : q = p
    · have hcomm := congr_fun (eLoc.commutes (s : R)) p
      have hsq : eLoc (s : R) p = algebraMap R (Localization.AtPrime p.asIdeal) (s : R) := by
        simpa [Algebra.algebraMap_eq_smul_one] using hcomm
      have hmul : eLoc (s : R) p *
          (Pi.single p (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s) :
            ∀ q : PrimeSpectrum R, Localization.AtPrime q.asIdeal) p = a := by
        rw [hsq, Pi.single_eq_same, ← mul_assoc,
          mul_comm (algebraMap R (Localization.AtPrime p.asIdeal) (s : R)) a, mul_assoc,
          IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self, mul_one]
      rw [Pi.mul_apply, hqp]
      exact hmul.trans
        (Pi.single_eq_same (M := fun q : PrimeSpectrum R ↦ Localization.AtPrime q.asIdeal) p a).symm
    · simp [Pi.single_eq_of_ne hqp]
  let toFun : (Localization.AtPrime p.asIdeal →ₗ[R] P) →ₗ[Localization.AtPrime p.asIdeal]
      LocalizedModule p.asIdeal.primeCompl P :=
    { toFun := fun f ↦ LocalizedModule.mk (f 1) 1
      map_add' := fun f g ↦ by
        change LocalizedModule.mk (f 1 + g 1) 1 =
          LocalizedModule.mk (f 1) 1 + LocalizedModule.mk (g 1) 1
        rw [LocalizedModule.mk_add_mk, one_smul, one_smul, one_mul]
      map_smul' := fun a f ↦ by
        obtain ⟨r, rfl⟩ := hsurj a
        change LocalizedModule.mk (f (algebraMap R (Localization.AtPrime p.asIdeal) r * 1)) 1 =
          algebraMap R (Localization.AtPrime p.asIdeal) r • LocalizedModule.mk (f 1) 1
        rw [mul_one, Algebra.algebraMap_eq_smul_one, f.map_smul, ← Algebra.algebraMap_eq_smul_one,
          algebraMap_smul, LocalizedModule.smul'_mk] }
  let invFun : LocalizedModule p.asIdeal.primeCompl P →
      (Localization.AtPrime p.asIdeal →ₗ[R] P) := fun z ↦
    LocalizedModule.liftOn z
      (fun p' ↦
        { toFun := fun a ↦
            σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 p'.2) • p'.1
          map_add' := fun a b ↦ by rw [add_mul, map_add, add_smul]
          map_smul' := fun r a ↦ by
            change σ ((r • a) * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 p'.2) • p'.1 =
              r • (σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 p'.2) • p'.1)
            rw [smul_mul_assoc, map_smul, smul_assoc] })
      (by
        rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ ⟨t, ht⟩
        ext a
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        let u : R := σ (IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 (t * s₁ * s₂))
        have hep_eq : ((t : R) * (s₁ : R) * (s₂ : R)) * u = ep := by
          simpa [u, ep] using hs_mul_σ (t * s₁ * s₂) 1
        have hstep (s : p.asIdeal.primeCompl) (s' : p.asIdeal.primeCompl) (m : P)
            (hss : (t : R) * (s₁ : R) * (s₂ : R) = (t : R) * (s : R) * (s' : R)) :
            σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s) • m =
              (u * σ a) • ((t : R) • ((s' : R) • m)) := by
          have hs_eq : (s : R) *
              σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s) = σ a :=
            hs_mul_σ s a
          calc σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s) • m
              = (ep * σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s)) • m := by
                  rw [hep_mul_σ]
            _ = (((t : R) * (s₁ : R) * (s₂ : R)) * u *
                  σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s)) • m := by
                  rw [hep_eq]
            _ = ((u * ((s : R) *
                  σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s))) *
                  ((t : R) * (s' : R))) • m := by
                  rw [hss]; congr 1; ring
            _ = (u * σ a) • ((t : R) • ((s' : R) • m)) := by
                  rw [hs_eq, ← mul_smul, ← mul_smul, ← mul_assoc]
        have h1 := hstep s₁ s₂ m₁ rfl
        have h2 := hstep s₂ s₁ m₂ (by ring)
        have hrel : (t : R) • ((s₂ : R) • m₁) = (t : R) • ((s₁ : R) • m₂) := by
          simpa [Submonoid.smul_def] using ht
        rw [h1, h2, hrel])
  refine ⟨LinearEquiv.ofBijective toFun ⟨fun f₁ f₂ hfeq ↦ ?_, fun z ↦ ?_⟩⟩
  · have h1 : invFun (toFun f₁) = invFun (toFun f₂) := congrArg invFun hfeq
    have hid (f : Localization.AtPrime p.asIdeal →ₗ[R] P) : invFun (toFun f) = f :=
      LinearMap.ext fun a ↦ by
        change σ (a * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 1) • f 1 = f a
        rw [IsLocalization.mk'_one, map_one, mul_one, ← f.map_smul,
          ← Algebra.algebraMap_eq_smul_one, hσ_sec]
    rwa [hid f₁, hid f₂] at h1
  · refine ⟨invFun z, ?_⟩
    induction z using LocalizedModule.induction_on with
    | h m s =>
      change LocalizedModule.mk
        (σ (1 * IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s) • m) 1 =
          LocalizedModule.mk m s
      rw [one_mul]
      refine LocalizedModule.mk_eq.mpr ⟨⟨ep, hep_mem⟩, ?_⟩
      change (⟨ep, hep_mem⟩ : p.asIdeal.primeCompl) •
          (s • (σ (IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s) • m)) =
        (⟨ep, hep_mem⟩ : p.asIdeal.primeCompl) • ((1 : p.asIdeal.primeCompl) • m)
      have hsmul : ep * ((s : R) *
          σ (IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s)) = ep := by
        have hs1 : (s : R) *
            σ (IsLocalization.mk' (Localization.AtPrime p.asIdeal) 1 s) = ep := by
          simpa using hs_mul_σ s 1
        rw [hs1, show ep * ep = ep from by simpa [ep] using hep_mul_σ 1]
      rw [one_smul, Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def,
        ← mul_smul, ← mul_smul, mul_assoc, hsmul]

/-- For any commutative Artinian ring `R` and prime $\mathfrak{p} \in \mathrm{Spec}(R)$, the
localization $R_{\mathfrak{p}}$ is $R$-linearly isomorphic to the projective cover
$P_R(R/\mathfrak{p})$. -/
theorem atPrimeEquivProjCoverObj (R : Type u) [CommRing R] [IsArtinianRing R]
    (p : PrimeSpectrum R) :
    Nonempty (Localization.AtPrime p.asIdeal ≃ₗ[R] projCoverObj R (R ⧸ p.asIdeal)) := by
  classical
  obtain ⟨eLoc⟩ := artinianRingEquivPiAtPrime R
  let A := Localization.AtPrime p.asIdeal
  let ret : A →ₗ[R] R := eLoc.symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.single R (fun q : PrimeSpectrum R ↦ Localization.AtPrime q.asIdeal) p
  let sec : R →ₗ[R] A := Algebra.linearMap R A
  have hsec_ret : sec ∘ₗ ret = LinearMap.id := LinearMap.ext fun a ↦ by
    have hcomm := congr_fun (eLoc.commutes (ret a)) p
    have hsingle : eLoc (ret a) = Pi.single p a := eLoc.apply_symm_apply _
    simpa [sec, Algebra.algebraMap_eq_smul_one, hsingle] using hcomm.symm
  have hprojA : Module.Projective R A := Module.Projective.of_split ret sec hsec_ret
  let eQuot := (IsLocalization.AtPrime.equivQuotMaximalIdeal p.asIdeal A).symm.toLinearEquiv
  let π : A →ₗ[R] (R ⧸ p.asIdeal) :=
    eQuot.toLinearMap ∘ₗ (IsLocalRing.maximalIdeal A).mkQ.restrictScalars R
  have hπ_surj : Function.Surjective π :=
    eQuot.surjective.comp (Submodule.Quotient.mk_surjective _)
  have hsurjR : Function.Surjective (algebraMap R A) :=
    IsArtinianRing.localization_surjective p.asIdeal.primeCompl A
  have hsupA : TauCeti.IsSuperfluous (IsLocalRing.maximalIdeal A • (⊤ : Submodule A A)) :=
    (isTNilpotent_maximalIdeal_atPrime R p).isSuperfluous A
  have hπ_sup : TauCeti.IsSuperfluous (LinearMap.ker π) :=
    TauCeti.isSuperfluous_iff.mpr fun K hK ↦ by
      let K' : Submodule A A :=
        { carrier := K
          add_mem' := K.add_mem
          zero_mem' := K.zero_mem
          smul_mem' := fun a x hx ↦ by
            obtain ⟨r, rfl⟩ := hsurjR a
            simpa [Algebra.algebraMap_eq_smul_one] using K.smul_mem r hx }
      have hker_sub : ∀ x ∈ LinearMap.ker π,
          x ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A A) := fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx
        have hmk0 : (IsLocalRing.maximalIdeal A).mkQ x = 0 :=
          eQuot.injective (by simpa [π] using hx)
        have hxm : x ∈ IsLocalRing.maximalIdeal A := (Submodule.Quotient.mk_eq_zero _).mp hmk0
        rw [Ideal.smul_eq_mul, Ideal.mul_top]
        exact hxm
      have hK' : (IsLocalRing.maximalIdeal A • (⊤ : Submodule A A)) ⊔ K' = ⊤ :=
        eq_top_iff.mpr fun x _ ↦ by
          obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hK ▸ Submodule.mem_top (x := x))
          exact Submodule.mem_sup.mpr ⟨y, hker_sub y hy, z, hz, rfl⟩
      exact eq_top_iff.mpr fun x _ ↦ show x ∈ K' from
        (TauCeti.isSuperfluous_iff.mp hsupA K' hK') ▸ Submodule.mem_top
  obtain ⟨e, _⟩ :=
    exists_linearEquiv_projCoverObj_of_isProjectiveCover ⟨hprojA, hπ_surj, hπ_sup⟩
  exact ⟨e⟩

end ArtinianStructure

/-! ### 4. Projective decomposition over commutative Artinian rings and non-vacuity witness -/

section Corollary36

universe u v

/-- Over a commutative Artinian ring `R`, every projective `R`-module `P` decomposes `R`-linearly
as the product over `p : PrimeSpectrum R` of the free direct sum of `(dualBassNumberZero R P p).out`
copies of `projCoverObj R (R ⧸ p.asIdeal)`. -/
theorem corollary_3_6 {R : Type u} [CommRing R] [IsArtinianRing R]
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P] :
    Nonempty (P ≃ₗ[R] ∀ p : PrimeSpectrum R,
      (dualBassNumberZero R P p).out →₀ projCoverObj R (R ⧸ p.asIdeal)) := by
  obtain ⟨eP⟩ := moduleEquivPiHomAtPrime R P
  have hcomp (p : PrimeSpectrum R) :
      Nonempty ((Localization.AtPrime p.asIdeal →ₗ[R] P) ≃ₗ[R]
        ((dualBassNumberZero R P p).out →₀ projCoverObj R (R ⧸ p.asIdeal))) := by
    have : Module.Projective (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal →ₗ[R] P) := projective_homAtPrime p
    obtain ⟨eFree⟩ := exists_finsupp_linearEquiv_of_isLocalRing_of_isTNilpotent
      (isTNilpotent_maximalIdeal_atPrime R p) (Localization.AtPrime p.asIdeal →ₗ[R] P)
    obtain ⟨eCov⟩ := atPrimeEquivProjCoverObj R p
    exact ⟨(eFree.restrictScalars R).symm.trans (Finsupp.mapRange.linearEquiv eCov)⟩
  let eComp (p : PrimeSpectrum R) := Classical.choice (hcomp p)
  exact ⟨eP.trans (LinearEquiv.piCongrRight eComp)⟩

/-- When `R` is a commutative Artinian ring and `P` is a finitely generated projective `R`-module,
each zeroth dual Bass number `(dualBassNumberZero R P p).out` is finite and `P` is `R`-linearly
isomorphic to the product over `p : PrimeSpectrum R` of the function space
`(dualBassNumberZero R P p).out → projCoverObj R (R ⧸ p.asIdeal)`. -/
theorem corollary_3_6_finite {R : Type u} [CommRing R] [IsArtinianRing R]
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P] [Module.Finite R P] :
    Nonempty (P ≃ₗ[R] ∀ p : PrimeSpectrum R,
      (dualBassNumberZero R P p).out → projCoverObj R (R ⧸ p.asIdeal)) := by
  obtain ⟨eMain⟩ := corollary_3_6 (R := R) (P := P)
  obtain ⟨eP⟩ := moduleEquivPiHomAtPrime R P
  have hfin (p : PrimeSpectrum R) : Finite ((dualBassNumberZero R P p).out) := by
    have hsurj_proj : Function.Surjective
        ((LinearMap.proj (R := R) (φ := fun q : PrimeSpectrum R ↦
          Localization.AtPrime q.asIdeal →ₗ[R] P) p) ∘ₗ eP.toLinearMap) :=
      (LinearMap.proj_surjective (R := R) p).comp eP.surjective
    have hfinR : Module.Finite R (Localization.AtPrime p.asIdeal →ₗ[R] P) :=
      Module.Finite.of_surjective _ hsurj_proj
    have hfinA : Module.Finite (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal →ₗ[R] P) :=
      Module.Finite.of_restrictScalars_finite R (Localization.AtPrime p.asIdeal) _
    have hfink : Module.Finite (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal))
        (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)
          ⊗[Localization.AtPrime p.asIdeal] (Localization.AtPrime p.asIdeal →ₗ[R] P)) :=
      inferInstance
    have hlt : dualBassNumberZero R P p < Cardinal.aleph0 :=
      Module.rank_lt_aleph0 (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) _
    exact Cardinal.lt_aleph0_iff_finite.mp (by simpa [Cardinal.mk_out] using hlt)
  let eFun (p : PrimeSpectrum R) :
      ((dualBassNumberZero R P p).out →₀ projCoverObj R (R ⧸ p.asIdeal)) ≃ₗ[R]
        ((dualBassNumberZero R P p).out → projCoverObj R (R ⧸ p.asIdeal)) :=
    @Finsupp.linearEquivFunOnFinite R (projCoverObj R (R ⧸ p.asIdeal))
      ((dualBassNumberZero R P p).out) (hfin p) _ _ _
  exact ⟨eMain.trans (LinearEquiv.piCongrRight eFun)⟩

/-- Concrete intended-domain non-vacuity witness: `ZMod 4 × ZMod 4` is a commutative Artinian
(hence left perfect) ring with nonzero nilpotent elements and at least two distinct prime ideals,
and `ℕ →₀ (ZMod 4 × ZMod 4)` is a projective module over it that is not finitely generated. -/
theorem exists_nonreduced_artinian_and_infinite_projective_witness :
    ∃ (R : Type) (_ : CommRing R) (_ : IsArtinianRing R)
      (P : Type) (_ : AddCommGroup P) (_ : Module R P),
      Ring.IsLeftPerfect R ∧
        (∃ r : R, r ≠ 0 ∧ r ^ 2 = 0) ∧
        Nontrivial (PrimeSpectrum R) ∧
        Module.Projective R P ∧
        ¬ Module.Finite R P := by
  let R := ZMod 4 × ZMod 4
  have hArt : IsArtinianRing R := isArtinian_of_finite
  refine ⟨R, inferInstance, hArt, ℕ →₀ R, inferInstance, inferInstance,
    instIsLeftPerfectOfIsArtinianRing R, ?_, ?_, inferInstance, ?_⟩
  · refine ⟨((2 : ZMod 4), (0 : ZMod 4)), ?_, ?_⟩
    · intro h
      have h2 : (2 : ZMod 4) = 0 := congrArg Prod.fst h
      revert h2
      decide
    · exact Prod.ext (by decide) (by decide)
  · have _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
    obtain ⟨m₀, hm₀⟩ := Ideal.exists_maximal (ZMod 4)
    have hm₀_prime : m₀.IsPrime := Ideal.IsMaximal.isPrime hm₀
    let p₁ : PrimeSpectrum R := ⟨Ideal.comap (RingHom.fst (ZMod 4) (ZMod 4)) m₀,
      Ideal.IsPrime.comap (RingHom.fst (ZMod 4) (ZMod 4))⟩
    let p₂ : PrimeSpectrum R := ⟨Ideal.comap (RingHom.snd (ZMod 4) (ZMod 4)) m₀,
      Ideal.IsPrime.comap (RingHom.snd (ZMod 4) (ZMod 4))⟩
    refine ⟨⟨p₁, p₂, fun hp ↦ ?_⟩⟩
    have hx₁ : ((0 : ZMod 4), (1 : ZMod 4)) ∈ p₁.asIdeal := m₀.zero_mem
    have hx₂ : ((0 : ZMod 4), (1 : ZMod 4)) ∈ p₂.asIdeal := by
      have hId : p₁.asIdeal = p₂.asIdeal := congrArg PrimeSpectrum.asIdeal hp
      rwa [← hId]
    exact hm₀_prime.ne_top ((Ideal.eq_top_iff_one m₀).mpr hx₂)
  · intro hfin
    obtain ⟨S, hS⟩ := hfin.fg_top
    let U : Finset ℕ := S.biUnion Finsupp.support
    let W : Submodule R (ℕ →₀ R) :=
      { carrier := {g | ∀ k ∉ U, g k = 0}
        add_mem' := fun hx hy k hk ↦ by rw [Finsupp.add_apply, hx k hk, hy k hk, add_zero]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun r x hx k hk ↦ by rw [Finsupp.smul_apply, hx k hk, smul_zero] }
    have hSW : Submodule.span R (S : Set (ℕ →₀ R)) ≤ W :=
      Submodule.span_le.mpr fun g hg k hk ↦
        Finsupp.notMem_support_iff.mp fun hgk ↦ hk (Finset.mem_biUnion.mpr ⟨g, hg, hgk⟩)
    let n₀ : ℕ := U.sup id + 1
    have hn₀ : n₀ ∉ U := fun hmem ↦
      Nat.not_succ_le_self (U.sup id) (Finset.le_sup (f := id) hmem)
    have hmem_top : (Finsupp.single n₀ (1 : R) : ℕ →₀ R) ∈
        Submodule.span R (S : Set (ℕ →₀ R)) := by
      rw [hS]
      exact Submodule.mem_top
    have h10 : (1 : R) = 0 := by
      have h0 : (Finsupp.single n₀ (1 : R) : ℕ →₀ R) n₀ = 0 := hSW hmem_top n₀ hn₀
      rwa [Finsupp.single_eq_same] at h0
    have h1 : (1 : ZMod 4) = 0 := congrArg Prod.fst h10
    revert h1
    decide

end Corollary36

end Papers.arxiv_2011_08086
