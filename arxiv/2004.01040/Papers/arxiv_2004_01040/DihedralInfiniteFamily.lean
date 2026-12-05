module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Acciaro, Diana Savin, Mohammed
   Taous, Abdelkader Zekhnini, "On quaternion algebras over some extensions of quadratic number
   fields", arXiv:2004.01040, https://arxiv.org/abs/2004.01040v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_01040.DihedralExistence
import PaperLib.FieldTheory.KummerExtension.Capelli
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CyclicLocalCharacters
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.IdelicPigeonhole
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.ShafarevichSplitting
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree

/-!
# Infinitely Many Dihedral Extensions of Degree `2ℓ` Containing Any Quadratic Number Field

This file formalizes the existence of infinitely many dihedral extensions of `ℚ` of degree `2ℓ`
containing any quadratic field `F = ℚ(√d)` for every prime `ℓ` (both `ℓ = 2` and odd primes `ℓ`,
with no unramifiedness restriction on `F` at `ℓ`), from Section 3 of Vincenzo Acciaro, Diana Savin,
Mohammed Taous, and Abdelkader Zekhnini, *"On quaternion algebras over some extensions of quadratic
number fields"* (`arXiv:2004.01040v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2004_01040.infinite_dihedral_extensions_sepClosure`: inside
  `SeparableClosure ℚ`, any quadratic field `F` is contained in infinitely many Galois extensions
  `K / ℚ` of degree `2 * ℓ` with `Gal(K / ℚ) ≃* DihedralGroup ℓ`.
* `Papers.arxiv_2004_01040.infinite_dihedral_extensions_containing_quadratic`: the ambient
  formulation over any algebraically closed characteristic-zero field `E`.
* `Papers.arxiv_2004_01040.infinite_dihedral_extensions_of_radicand`: explicit squarefree
  radicand specialization `F = ℚ(√d)` (`d ≠ 1`) yielding infinitely many extensions satisfying
  `IsDihedralPrimeExtension ℓ F K`.

## Source correspondence

* Section 3, Theorem 3.5 (, `arXiv:2004.01040v1`):
  `infinite_dihedral_extensions_sepClosure`, `infinite_dihedral_extensions_containing_quadratic`,
  and `infinite_dihedral_extensions_of_radicand`.

## Formalization Notes

None.
-/

public section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
open TauCeti.Algebra.SchacherSonnProof TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField AdeleGaloisAction AdicCompletionExtension Pointwise ValuativeRel

namespace Papers.arxiv_2004_01040

/-! ### 1. Inversion action of an order-`2` group and `DihedralGroup ℓ` recognition -/

@[instance_reducible]
private def mulDistribMulActionOfMulAutLocal {G M : Type*} [Group G] [CommGroup M]
    (ψ : G →* MulAut M) : MulDistribMulAction G M where
  smul g m := ψ g m
  one_smul m := by change ψ 1 m = m; rw [map_one, MulAut.one_apply]
  mul_smul g₁ g₂ m := by change ψ (g₁ * g₂) m = ψ g₁ (ψ g₂ m); rw [map_mul, MulAut.mul_apply]
  smul_mul g m₁ m₂ := map_mul (ψ g) m₁ m₂
  smul_one g := map_one (ψ g)

private theorem exists_involution_of_card_eq_two {H : Type*} [Group H] (hH : Nat.card H = 2) :
    ∃ τ : H, τ ≠ 1 ∧ τ * τ = 1 ∧ ∀ g : H, g ≠ 1 → g = τ := by
  obtain ⟨τ, hτ1, hτ_uniq⟩ := (Nat.card_eq_two_iff' (1 : H)).mp hH
  refine ⟨τ, hτ1, ?_, hτ_uniq⟩
  by_contra hne
  exact hτ1 (mul_left_cancel ((hτ_uniq (τ * τ) hne).trans (mul_one τ).symm))

private noncomputable def orderTwoInversionAction {H M : Type*} [Group H] [CommGroup M]
    (hH : Nat.card H = 2) : H →* MulAut M := by
  classical
  refine { toFun := fun g ↦ if g = 1 then 1 else MulEquiv.inv M, map_one' := by simp,
           map_mul' := fun g₁ g₂ ↦ ?_ }
  obtain ⟨τ, hτ1, hτ_sq, hτ_uniq⟩ := exists_involution_of_card_eq_two hH
  have hinv_sq : MulEquiv.inv M * MulEquiv.inv M = 1 := MulEquiv.ext fun x ↦ inv_inv x
  by_cases hg₁ : g₁ = 1
  · simp [hg₁]
  · by_cases hg₂ : g₂ = 1
    · simp [hg₂]
    · rw [hτ_uniq g₁ hg₁, hτ_uniq g₂ hg₂]; simp [hτ1, hτ_sq, hinv_sq]

private theorem orderTwoInversionAction_apply_of_ne_one {H M : Type*} [Group H] [CommGroup M]
    (hH : Nat.card H = 2) {g : H} (hg : g ≠ 1) (m : M) :
    orderTwoInversionAction hH g m = m⁻¹ := by
  classical
  simp [orderTwoInversionAction, hg]

private theorem nonempty_semidirectZModMulEquivDihedral {ℓ : ℕ} (hℓ : ℓ.Prime)
    {H : Type*} [Group H] (hH : Nat.card H = 2) :
    Nonempty ((Multiplicative (ZMod ℓ) ⋊[orderTwoInversionAction hH] H) ≃* DihedralGroup ℓ) := by
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have _ : Finite H := Nat.finite_of_card_ne_zero (by omega)
  let M := Multiplicative (ZMod ℓ)
  let ψ := orderTwoInversionAction (M := M) hH
  let G := M ⋊[ψ] H
  obtain ⟨τ, hτ1, hτ_sq, -⟩ := exists_involution_of_card_eq_two hH
  let m₁ : M := Multiplicative.ofAdd (1 : ZMod ℓ)
  let s : G := ⟨1, τ⟩
  let t : G := ⟨m₁, τ⟩
  have hs : s * s = 1 := by
    ext
    · change (1 : M) * ψ τ 1 = 1; rw [map_one, mul_one]
    · exact hτ_sq
  have ht : t * t = 1 := by
    ext
    · change m₁ * ψ τ m₁ = 1; rw [orderTwoInversionAction_apply_of_ne_one hH hτ1, mul_inv_cancel]
    · exact hτ_sq
  have hs1 : s ≠ 1 := fun h ↦ hτ1 (congrArg SemidirectProduct.right h)
  have ht1 : t ≠ 1 := fun h ↦ hτ1 (congrArg SemidirectProduct.right h)
  have hst_eq : s * t = SemidirectProduct.inl m₁⁻¹ := by
    ext
    · change (1 : M) * ψ τ m₁ = m₁⁻¹; rw [one_mul, orderTwoInversionAction_apply_of_ne_one hH hτ1]
    · exact hτ_sq
  have hord : orderOf (s * t) = ℓ := by
    rw [hst_eq, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
      orderOf_inv, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  let eProd : G ≃ M × H :=
    ⟨fun g ↦ (g.left, g.right), fun g ↦ ⟨g.1, g.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have _ : Finite G := Finite.of_equiv (M × H) eProd.symm
  have hcard_G : Nat.card G = 2 * ℓ := by
    rw [Nat.card_congr eProd, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      hH, mul_comm]
  have hgen : Subgroup.closure ({s, t} : Set G) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hinj := TauCeti.dihedralHom_injective hs ht hs1 ht1 hord
    have hcard_rng :
        Nat.card (TauCeti.dihedralHom hs ht (hord ▸ pow_orderOf_eq_one (s * t))).range =
          Nat.card (DihedralGroup ℓ) :=
      Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm
    rw [TauCeti.range_dihedralHom, DihedralGroup.nat_card] at hcard_rng
    exact hcard_rng.trans hcard_G.symm
  exact ⟨(TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hord hgen).symm⟩

/-! ### 2. Totally split Chebotarev prime sequences in `F ⊔ ℚ(ζ_ℓ)` -/

private theorem exists_totallySplit_chebotarev_prime_seq
    (F : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (B : Finset ℕ) (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    let _ : NumberField F := NumberField.of_module_finite ℚ F
    ∃ (q : ℕ → ℕ) (hq : ∀ n, (q n).Prime),
      StrictMono q ∧ (∀ n, q n ∉ B) ∧ (∀ n, ratPrimePlace (q n) (hq n) ∉ S) ∧
      (∀ n, ((q n : ℕ) : ZMod ℓ) = 1) ∧ (∀ n, IsUnramifiedAtPrime F (q n)) ∧
      (∀ n, ∃ w : HeightOneSpectrum (𝓞 F),
        w.asIdeal.LiesOver (ratPrimePlace (q n) (hq n)).asIdeal ∧
        IsArithFrobAt (𝓞 ℚ) (1 : F ≃ₐ[ℚ] F) w.asIdeal) := by
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have _ : NeZero ((ℓ : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hℓ.ne_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) ℓ
  set Z : IntermediateField ℚ (SeparableClosure ℚ) :=
    IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ ℓ = 1}
  have _ : IsCyclotomicExtension {ℓ} ℚ Z := hζ₀.isCyclotomicExtension_adjoin_nth_roots
  have _ : FiniteDimensional ℚ Z := IsCyclotomicExtension.finiteDimensional {ℓ} ℚ Z
  have _ : IsGalois ℚ Z := IsCyclotomicExtension.isGalois {ℓ} ℚ Z
  set E : IntermediateField ℚ (SeparableClosure ℚ) := F ⊔ Z
  have _ : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup F Z
  have _ : IsGalois ℚ E := isGalois_sup F Z
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  let _ : Algebra F E := (IntermediateField.inclusion (le_sup_left : F ≤ E)).toAlgebra
  have _ : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 F) (𝓞 E) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  let ζE : E := ⟨ζ₀, (le_sup_right : Z ≤ E) (IntermediateField.subset_adjoin ℚ _ hζ₀.pow_eq_one)⟩
  have hζE : IsPrimitiveRoot ζE ℓ :=
    (IsPrimitiveRoot.map_iff_of_injective (f := E.val.toRingHom) Subtype.val_injective).mp hζ₀
  obtain ⟨q, hq, hq_mono, hq_not_B, hq_not_S, -, hq_unrE, hq_frobE⟩ :=
    exists_chebotarev_prime_seq_of_unramified E (1 : E ≃ₐ[ℚ] E) (le_refl 1)
      (fun p hp hdvd ↦ absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one) 1 (insert ℓ B) S
  refine ⟨q, hq, hq_mono, fun n hnB ↦ hq_not_B n (Finset.mem_insert_of_mem hnB), hq_not_S,
    fun n ↦ ?_, fun n ↦ isUnramifiedAtPrime_of_le (le_sup_left : F ≤ E) (hq_unrE n), fun n ↦ ?_⟩
  · obtain ⟨wE, hwE_over, hfrobE⟩ := hq_frobE n
    have _ : wE.asIdeal.LiesOver (ratPrimePlace (q n) (hq n)).asIdeal := hwE_over
    have hnot_dvd : ¬ Ideal.absNorm (ratPrimePlace (q n) (hq n)).asIdeal ∣ ℓ := by
      rw [absNorm_ratPrimePlace]; intro hdvd
      have heq : q n = ℓ := (hℓ.eq_one_or_self_of_dvd _ hdvd).resolve_left (hq n).ne_one
      exact hq_not_B n (heq ▸ Finset.mem_insert_self ℓ B)
    have hm_not_v : (ℓ : 𝓞 ℚ) ∉ (ratPrimePlace (q n) (hq n)).asIdeal := by
      rwa [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]
    have hpow := hfrobE.autToPow_eq_absNorm hζE (ratPrimePlace (q n) (hq n)) hm_not_v wE.asIdeal
    rw [map_one, Units.val_one, absNorm_ratPrimePlace] at hpow
    exact hpow.symm
  · obtain ⟨wE, hwE_over, hfrobE⟩ := hq_frobE n
    have _ : wE.asIdeal.LiesOver (ratPrimePlace (q n) (hq n)).asIdeal := hwE_over
    let wF : HeightOneSpectrum (𝓞 F) := wE.under (𝓞 F)
    have hwF_over : wF.asIdeal.LiesOver (ratPrimePlace (q n) (hq n)).asIdeal := ⟨by
      change (ratPrimePlace (q n) (hq n)).asIdeal = (wE.asIdeal.under (𝓞 F)).under (𝓞 ℚ)
      rw [Ideal.under_under]; exact hwE_over.over⟩
    have hfrob_F : IsArithFrobAt (𝓞 ℚ) ((1 : E ≃ₐ[ℚ] E).restrictNormal F) wF.asIdeal :=
      hfrobE.restrictNormal (M := F)
    rw [show (1 : E ≃ₐ[ℚ] E).restrictNormal F = 1 from map_one (AlgEquiv.restrictNormalHom F)]
      at hfrob_F
    exact ⟨wF, hwF_over, hfrob_F⟩

/-! ### 3. Local tame character coinduction at split primes and ramification detection -/

private theorem exists_coinduced_localUnits_at_split_prime
    (F : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    (ψ : (F ≃ₐ[ℚ] F) →* MulAut (Multiplicative (ZMod ℓ)))
    {q : ℕ} (hq : q.Prime) (hq_unr : IsUnramifiedAtPrime F q)
    (hq_mod : ((q : ℕ) : ZMod ℓ) = 1)
    (hq_frob : ∃ w : HeightOneSpectrum (𝓞 F),
      w.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal ∧
      IsArithFrobAt (𝓞 ℚ) (1 : F ≃ₐ[ℚ] F) w.asIdeal) :
    let _ : MulDistribMulAction (F ≃ₐ[ℚ] F) (Multiplicative (ZMod ℓ)) :=
      mulDistribMulActionOfMulAutLocal ψ
    ∃ (w₀ : HeightOneSpectrum (𝓞 F))
      (ψ_q : EquivariantLocalUnitsHom F {ratPrimePlace q hq} (Multiplicative (ZMod ℓ))),
      w₀.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal ∧
      ∀ (hw₀_mem : w₀ ∈ primesAbove (𝓞 ℚ) (𝓞 F)
        (({ratPrimePlace q hq} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))),
        Function.Surjective (ψ_q.toLocalHom w₀ hw₀_mem) := by
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let _ : MulDistribMulAction (F ≃ₐ[ℚ] F) (Multiplicative (ZMod ℓ)) :=
    mulDistribMulActionOfMulAutLocal ψ
  obtain ⟨w₀, hw₀_over, hfrob₀⟩ := hq_frob
  have _ : w₀.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal := hw₀_over
  have _ : w₀.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hq w₀.asIdeal).mpr hw₀_over
  have hw₀_under : w₀.under (𝓞 ℚ) = ratPrimePlace q hq := under_eq_iff_liesOver.mpr hw₀_over
  have heZ : w₀.asIdeal.ramificationIdx ℤ = 1 :=
    Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ)
      ((isUnramifiedAtPrime_iff F q).mp hq_unr) ‹_›
  have heQ : w₀.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    (Ideal.ramificationIdx_ringOfIntegers_rat_eq_int w₀.asIdeal).trans heZ
  have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) w₀.asIdeal :=
    (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := w₀.asIdeal)).mp heQ
  have hinert : w₀.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
    rw [← Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt w₀.asIdeal hfrob₀, orderOf_one]
  have _ : Finite (𝓞 F ⧸ w₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w₀.ne_bot
  have _ : Finite (𝓞 ℚ ⧸ (ratPrimePlace q hq).asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPrimePlace q hq).ne_bot
  have hcard_res : Nat.card 𝓀[w₀.adicCompletion F] = q := by
    rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_pow_inertiaDeg (K := ℚ) (L := F)
      (ratPrimePlace q hq) w₀, HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm,
      absNorm_ratPrimePlace q hq, hinert, pow_one]
  have hdvd_card : ℓ ∣ Nat.card 𝓀[w₀.adicCompletion F] - 1 := by
    rw [hcard_res, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq.pos, hq_mod, Nat.cast_one, sub_self]
  obtain ⟨χ₀, hχ₀_surj, hχ₀_open⟩ :=
    exists_surjective_local_tame_character w₀ hℓ.pos hdvd_card
  let φ₀ := χ₀.comp (adicCompletionIntegersUnitsToResidueUnits w₀)
  have hstab_bot : MulAction.stabilizer (F ≃ₐ[ℚ] F) w₀.asIdeal = ⊥ :=
    Subgroup.card_eq_one.mp <| by
      rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) w₀.asIdeal,
        heQ, hinert, mul_one]
  have hstab_equiv : ∀ (d : MulAction.stabilizer (F ≃ₐ[ℚ] F) w₀.asIdeal)
      (u : (w₀.adicCompletionIntegers F)ˣ),
      φ₀ (adicCompletionIntegersUnitsCongr (d : F ≃ₐ[ℚ] F)
        (MulAction.mem_stabilizer_iff.mp d.2).symm u) = (d : F ≃ₐ[ℚ] F) • φ₀ u := by
    rintro ⟨d, hd⟩ u
    obtain rfl : d = 1 := Subgroup.mem_bot.mp (hstab_bot ▸ hd)
    have h1 : adicCompletionIntegersUnitsCongr (1 : F ≃ₐ[ℚ] F)
        (MulAction.mem_stabilizer_iff.mp hd).symm u =
        adicCompletionIntegersUnitsCongr (1 : F ≃ₐ[ℚ] F) (by simp) u := rfl
    rw [h1, MulEquiv.congr_fun adicCompletionIntegersUnitsCongr_one u, MulEquiv.refl_apply,
      one_smul]
  let ψ_q := EquivariantLocalUnitsHom.coindOfStabilizer w₀ hw₀_under φ₀ hχ₀_open hstab_equiv
  refine ⟨w₀, ψ_q, hw₀_over, fun hw₀_mem z ↦ ?_⟩
  obtain ⟨u, hu⟩ := hχ₀_surj z
  exact ⟨u, (EquivariantLocalUnitsHom.coindOfStabilizer_apply_self w₀ hw₀_under φ₀ hχ₀_open
    hstab_equiv hw₀_mem u).trans hu⟩

private theorem mem_ramifiedSupport_of_surjective_localUnits
    {F L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ F] [FiniteDimensional ℚ L]
    (hFL : F ≤ L) {M : Type} [CommGroup M] [MulDistribMulAction (F ≃ₐ[ℚ] F) M]
    (hM_nontriv : ∃ z : M, z ≠ 1)
    (Φ : EquivariantIdeleClassHom F M)
    (hloc_norm : let _ : Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
      ∀ (w : HeightOneSpectrum (𝓞 F)) (w' : HeightOneSpectrum (𝓞 L))
        [w'.asIdeal.LiesOver w.asIdeal] (u : (w.adicCompletion F)ˣ),
        u ∈ TauCeti.normGroup (w.adicCompletion F) (w'.adicCompletion L) ↔
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 F) F w u) = 1)
    (hFL_ab : let _ : Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
      IsAbelianGalois F L)
    {q : ℕ} (hq : q.Prime) (w₁ : HeightOneSpectrum (𝓞 F))
    (hw₁_over : w₁.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal)
    (hsurj_loc : Function.Surjective (fun u : (w₁.adicCompletionIntegers F)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 F) F w₁
        (adicCompletionIntegersUnitToUnit w₁ u)))) :
    let _ : NumberField L := NumberField.of_module_finite ℚ L
    ratPrimePlace q hq ∈ TauCeti.NumberField.ramifiedSupport ℚ L := by
  let _ : Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
  have _ : IsAbelianGalois F L := hFL_ab
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have _ : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 F) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower (𝓞 F) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FaithfulSMul (𝓞 F) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 L) F L
  have _ : Finite (𝓞 F ⧸ w₁.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w₁.ne_bot
  have _ : w₁.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal := hw₁_over
  obtain ⟨w'₁, hw'₁⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) w₁
  have _ : Finite (𝓞 L ⧸ w'₁.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w'₁.ne_bot
  have _ : w'₁.asIdeal.LiesOver w₁.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw'₁.symm⟩
  have _ : w'₁.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal :=
    Ideal.LiesOver.trans w'₁.asIdeal w₁.asIdeal (ratPrimePlace q hq).asIdeal
  have _ : IsAbelianGalois (w₁.adicCompletion F) (w'₁.adicCompletion L) :=
    HeightOneSpectrum.isAbelianGalois_adicCompletion w₁ w'₁
  by_contra hnot_mem
  have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) w'₁.asIdeal :=
    TauCeti.NumberField.isUnramifiedAway_ramifiedSupport (ratPrimePlace q hq) hnot_mem w'₁.asIdeal
  have heQ : w'₁.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := w'₁.asIdeal)).mpr inferInstance
  have heF : w'₁.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    have htow := Ideal.ramificationIdx_tower (R := 𝓞 ℚ) w₁.asIdeal w'₁.asIdeal
    rw [heQ] at htow; exact Nat.eq_one_of_mul_eq_one_left htow.symm
  have hc0 : conductorExponent (w₁.adicCompletion F) (w'₁.adicCompletion L) = 0 := by
    rw [conductorExponent_eq_zero_iff, TauCeti.isUnramified_iff_ramificationIndex_eq_one,
      HeightOneSpectrum.ramificationIndex_adicCompletion]
    exact heF
  have hle_norm :=
    (conductorExponent_le_iff (w₁.adicCompletion F) (w'₁.adicCompletion L)).mp hc0.le
  obtain ⟨z, hz1⟩ := hM_nontriv
  obtain ⟨u, hu⟩ := hsurj_loc z
  have hu_fil := (HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff w₁).mpr
    (valued_adicCompletionIntegersUnitToUnit w₁ u)
  exact hz1 (hu.symm.trans
    ((hloc_norm w₁ w'₁ (adicCompletionIntegersUnitToUnit w₁ u)).mp (hle_norm hu_fil)))

/-! ### 4. Dihedral realization step and infinitude over `SeparableClosure ℚ` -/

private theorem exists_dihedral_extension_ramified_outside
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    (F : IntermediateField ℚ (SeparableClosure ℚ)) (hF : Module.finrank ℚ F = 2)
    (B : Finset ℕ) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hfinL : FiniteDimensional ℚ L),
      F ≤ L ∧ IsGalois ℚ L ∧ Module.finrank ℚ L = 2 * ℓ ∧
        Nonempty ((L ≃ₐ[ℚ] L) ≃* DihedralGroup ℓ) ∧
        let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
        ∃ (q : ℕ) (hq : q.Prime), q ∉ B ∧
          ratPrimePlace q hq ∈ TauCeti.NumberField.ramifiedSupport ℚ L := by
  classical
  have hQuad : Algebra.IsQuadraticExtension ℚ F := ⟨hF⟩
  obtain ⟨hfinF, hgalF, hcard_autF⟩ :=
    (PaperLib.Algebra.isQuadraticExtension_iff_isGalois_and_card_aut_eq_two
      (K := ℚ) (L := F)).mp hQuad
  have _ : FiniteDimensional ℚ F := hfinF
  have _ : IsGalois ℚ F := hgalF
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let M := Multiplicative (ZMod ℓ)
  let ψ : (F ≃ₐ[ℚ] F) →* MulAut M := orderTwoInversionAction hcard_autF
  let _ : MulDistribMulAction (F ≃ₐ[ℚ] F) M := mulDistribMulActionOfMulAutLocal ψ
  obtain ⟨S, -, hS_gen⟩ := exists_finset_primes_generate_classGroup F ∅
  obtain ⟨q_seq, hq_prime, hq_mono, hq_not_B, hq_not_S, hq_mod, hq_unr, hq_frob⟩ :=
    exists_totallySplit_chebotarev_prime_seq F hℓ B S
  let v_seq : ℕ → HeightOneSpectrum (𝓞 ℚ) := fun n ↦ ratPrimePlace (q_seq n) (hq_prime n)
  have hv_inj : Function.Injective v_seq := fun a b hab ↦ by
    have hgen := congrArg Rat.HeightOneSpectrum.natGenerator hab
    rw [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hgen
    exact hq_mono.injective hgen
  have hlocal_seq := fun n ↦ exists_coinduced_localUnits_at_split_prime F hℓ ψ
    (hq_prime n) (hq_unr n) (hq_mod n) (hq_frob n)
  let w₀_fn : ℕ → HeightOneSpectrum (𝓞 F) := fun n ↦ (hlocal_seq n).choose
  let ψ_seq : ∀ n : ℕ, EquivariantLocalUnitsHom F {v_seq n} M :=
    fun n ↦ (hlocal_seq n).choose_spec.choose
  obtain ⟨i₁, -, -, -, Φ, -, -, -, hpush0, -, -, -, hΦ_i₁, -, -, -⟩ :=
    exists_split_hom_from_localUnits_sequence hS_gen hv_inj hq_not_S ψ_seq
  let w₁ : HeightOneSpectrum (𝓞 F) := w₀_fn i₁
  have hw₁_mem : w₁ ∈ primesAbove (𝓞 ℚ) (𝓞 F)
      (({v_seq i₁} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    rw [mem_primesAbove_iff, under_eq_iff_liesOver.mpr (hlocal_seq i₁).choose_spec.choose_spec.1]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  have hΦ_surj_i₁ : Function.Surjective (fun u : (w₁.adicCompletionIntegers F)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 F) F w₁
        (adicCompletionIntegersUnitToUnit w₁ u))) := fun z ↦ by
    obtain ⟨u, hu⟩ := (hlocal_seq i₁).choose_spec.choose_spec.2 hw₁_mem z
    exact ⟨u, (hΦ_i₁ w₁ hw₁_mem u).trans hu⟩
  have hΦ_surj : Function.Surjective Φ.toMonoidHom :=
    Function.Surjective.of_comp
      (g := fun u : (w₁.adicCompletionIntegers F)ˣ ↦
        (IdeleGroup.ofAdicCompletion (𝓞 F) F w₁ (adicCompletionIntegersUnitToUnit w₁ u) :
          IdeleClassGroup (𝓞 F) F))
      hΦ_surj_i₁
  obtain ⟨L, hFL, hfinL, hgalL, habFL, e₀, -, hloc_norm, -, -, -, -⟩ :=
    exists_split_extension_of_fundamentalClassPushforward_eq_zero Φ hΦ_surj hpush0
  have _ : FiniteDimensional ℚ L := hfinL
  have _ : IsGalois ℚ L := hgalL
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have hact_eq : MulDistribMulAction.toMulAut (F ≃ₐ[ℚ] F) M = ψ := by ext σ m; rfl
  let eSemi : (M ⋊[ψ] (F ≃ₐ[ℚ] F)) ≃* (L ≃ₐ[ℚ] L) :=
    (SemidirectProduct.congr (MulEquiv.refl M) (MulEquiv.refl (F ≃ₐ[ℚ] F))
      (fun σ ↦ by rw [hact_eq]; rfl)).symm.trans e₀
  obtain ⟨eSemiDih⟩ := nonempty_semidirectZModMulEquivDihedral hℓ hcard_autF
  let eDih : (L ≃ₐ[ℚ] L) ≃* DihedralGroup ℓ := eSemi.symm.trans eSemiDih
  have hdeg_L : Module.finrank ℚ L = 2 * ℓ := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_congr eDih.toEquiv, DihedralGroup.nat_card]
  have hM_nontriv : ∃ z : M, z ≠ 1 := by
    have _ : Fact (1 < ℓ) := ⟨hℓ.one_lt⟩
    refine ⟨Multiplicative.ofAdd (1 : ZMod ℓ), fun h1 ↦ ?_⟩
    exact one_ne_zero (by simpa using congrArg Multiplicative.toAdd h1 : (1 : ZMod ℓ) = 0)
  have hram : ratPrimePlace (q_seq i₁) (hq_prime i₁) ∈ TauCeti.NumberField.ramifiedSupport ℚ L :=
    mem_ramifiedSupport_of_surjective_localUnits hFL hM_nontriv Φ hloc_norm habFL
      (hq_prime i₁) w₁ (hlocal_seq i₁).choose_spec.choose_spec.1 hΦ_surj_i₁
  exact ⟨L, hfinL, hFL, hgalL, hdeg_L, ⟨eDih⟩, q_seq i₁, hq_prime i₁, hq_not_B i₁, hram⟩

/-- For any prime `ℓ` and any quadratic field `F : IntermediateField ℚ (SeparableClosure ℚ)`
(`Module.finrank ℚ F = 2`), the set of Galois extensions
`K : IntermediateField ℚ (SeparableClosure ℚ)` containing `F` of degree `2 * ℓ` over `ℚ` with
`Gal(K / ℚ) ≃* DihedralGroup ℓ` is infinite. -/
theorem infinite_dihedral_extensions_sepClosure {ℓ : ℕ} (hℓ : ℓ.Prime)
    (F : IntermediateField ℚ (SeparableClosure ℚ)) (hF : Module.finrank ℚ F = 2) :
    {K : IntermediateField ℚ (SeparableClosure ℚ) |
      F ≤ K ∧ FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Module.finrank ℚ K = 2 * ℓ ∧
        Nonempty ((K ≃ₐ[ℚ] K) ≃* DihedralGroup ℓ)}.Infinite := by
  classical
  set S_ext : Set (IntermediateField ℚ (SeparableClosure ℚ)) :=
    {K | F ≤ K ∧ FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Module.finrank ℚ K = 2 * ℓ ∧
      Nonempty ((K ≃ₐ[ℚ] K) ≃* DihedralGroup ℓ)}
  by_contra hnot_inf
  have hfin : S_ext.Finite := Set.not_infinite.mp hnot_inf
  let ramSet (K : hfin.toFinset) : Finset ℕ :=
    let hFD : FiniteDimensional ℚ K.1 := ((hfin.mem_toFinset).mp K.2).2.1
    let _ : NumberField K.1 := @NumberField.of_module_finite ℚ K.1 _ _ _ _ hFD
    (TauCeti.NumberField.ramifiedSupport ℚ K.1).image fun v ↦ Ideal.absNorm v.asIdeal
  let B : Finset ℕ := Finset.univ.biUnion ramSet
  obtain ⟨L, hfinL, hFL, hgalL, hdegL, hDih, q, hq_prime, hq_notB, hram⟩ :=
    exists_dihedral_extension_ramified_outside hℓ F hF B
  let L_elem : hfin.toFinset := ⟨L, hfin.mem_toFinset.mpr ⟨hFL, hfinL, hgalL, hdegL, hDih⟩⟩
  let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
  have hq_pf : q ∈ ramSet L_elem := by
    have hNF_eq : (@NumberField.of_module_finite ℚ L _ _ _ _
        (((hfin.mem_toFinset).mp L_elem.2).2.1)) = ‹NumberField L› := Subsingleton.elim _ _
    dsimp only [ramSet]
    rw [hNF_eq]
    exact Finset.mem_image.mpr ⟨ratPrimePlace q hq_prime, hram, absNorm_ratPrimePlace q hq_prime⟩
  exact hq_notB (Finset.mem_biUnion.mpr ⟨L_elem, Finset.mem_univ _, hq_pf⟩)

/-! ### 5. Transport to any algebraically closed characteristic-zero field and `ℚ(√d)` -/

private theorem exists_sepClosure_embedding_extending_subfield
    (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]
    (F : IntermediateField ℚ E) [FiniteDimensional ℚ F] :
    ∃ (F₀ : IntermediateField ℚ (SeparableClosure ℚ)) (ι : SeparableClosure ℚ →ₐ[ℚ] E),
      Nonempty (F ≃ₐ[ℚ] F₀) ∧ F₀.map ι = F := by
  let j : F →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let F₀ : IntermediateField ℚ (SeparableClosure ℚ) := j.fieldRange
  let eF : F ≃ₐ[ℚ] F₀ := AlgEquiv.ofInjectiveField j
  let f₀ : F₀ →ₐ[ℚ] E := F.val.comp eF.symm.toAlgHom
  have _ : Algebra.IsAlgebraic F₀ (SeparableClosure ℚ) :=
    ⟨fun x ↦ ((Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top).isAlgebraic⟩
  obtain ⟨ι, hι⟩ :=
    IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (L := F₀) (M := E)
      (E := SeparableClosure ℚ) f₀
  refine ⟨F₀, ι, ⟨eF⟩, ?_⟩
  ext x
  simp only [IntermediateField.mem_map]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    rw [show ι y = f₀ ⟨y, hy⟩ from DFunLike.congr_fun hι ⟨y, hy⟩]
    exact (eF.symm ⟨y, hy⟩).2
  · let y : F₀ := eF ⟨x, hx⟩
    refine ⟨y.1, y.2, ?_⟩
    rw [show ι y.1 = f₀ y from DFunLike.congr_fun hι y]
    exact congrArg Subtype.val (eF.symm_apply_apply ⟨x, hx⟩)

private theorem intermediateField_map_injective {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [Algebra ℚ E₁] [Algebra ℚ E₂] (ι : E₁ →ₐ[ℚ] E₂) :
    Function.Injective (fun K : IntermediateField ℚ E₁ ↦ K.map ι) := by
  have hsub : ∀ {K₁ K₂ : IntermediateField ℚ E₁}, K₁.map ι ≤ K₂.map ι → K₁ ≤ K₂ := by
    intro K₁ K₂ hle x hx
    rcases hle ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
    exact ι.injective hyx ▸ hy
  exact fun K₁ K₂ hmap ↦ le_antisymm (hsub hmap.le) (hsub hmap.ge)

/-- For any prime `ℓ`, any algebraically closed characteristic-zero field `E`, and any quadratic
subfield `F : IntermediateField ℚ E` (`Module.finrank ℚ F = 2`), there exist infinitely many Galois
extensions `K : IntermediateField ℚ E` containing `F` of degree `2 * ℓ` over `ℚ` with
`Gal(K / ℚ) ≃* DihedralGroup ℓ`. -/
theorem infinite_dihedral_extensions_containing_quadratic
    (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (F : IntermediateField ℚ E) (hF : Module.finrank ℚ F = 2) :
    {K : IntermediateField ℚ E |
      F ≤ K ∧ FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Module.finrank ℚ K = 2 * ℓ ∧
        Nonempty ((K ≃ₐ[ℚ] K) ≃* DihedralGroup ℓ)}.Infinite := by
  have _ : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by omega)
  obtain ⟨F₀, ι, ⟨eF⟩, hF₀_map⟩ := exists_sepClosure_embedding_extending_subfield E F
  have hinf₀ := infinite_dihedral_extensions_sepClosure hℓ F₀
    (eF.toLinearEquiv.finrank_eq.symm.trans hF)
  refine (hinf₀.image (intermediateField_map_injective ι).injOn).mono ?_
  rintro _ ⟨K₀, ⟨hF₀K, hFD₀, hGal₀, hdeg₀, ⟨eD₀⟩⟩, rfl⟩
  have _ : FiniteDimensional ℚ K₀ := hFD₀
  have _ : IsGalois ℚ K₀ := hGal₀
  let eK : K₀ ≃ₐ[ℚ] K₀.map ι := K₀.equivMap ι
  have hFK : F ≤ K₀.map ι := by
    rw [← hF₀_map]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hF₀K hx, rfl⟩
  have hFD : FiniteDimensional ℚ (K₀.map ι) := eK.toLinearEquiv.finiteDimensional
  have _ : FiniteDimensional ℚ (K₀.map ι) := hFD
  have _ : Normal ℚ (K₀.map ι) := Normal.of_algEquiv eK
  exact ⟨hFK, hFD, ⟨⟩, eK.toLinearEquiv.finrank_eq.symm.trans hdeg₀,
    ⟨(AlgEquiv.autCongr eK).symm.trans eD₀⟩⟩

/-- For any prime `ℓ`, any squarefree integer `d ≠ 1`, and any algebraically closed
characteristic-zero field `E`, there exists `F : IntermediateField ℚ E` satisfying
`IsQuadraticFieldWithRadicand d F` together with infinitely many extensions
`K : IntermediateField ℚ E` containing `F` of degree `2 * ℓ` over `ℚ` satisfying
`IsDihedralPrimeExtension ℓ F K`. -/
theorem infinite_dihedral_extensions_of_radicand
    (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    ∃ (F : IntermediateField ℚ E), IsQuadraticFieldWithRadicand d F ∧
      {K : IntermediateField ℚ E |
        ∃ hFK : F ≤ K,
          let _ : Algebra F K := (IntermediateField.inclusion hFK).toAlgebra
          FiniteDimensional ℚ K ∧ Module.finrank ℚ K = 2 * ℓ ∧
            IsDihedralPrimeExtension ℓ F K}.Infinite := by
  let _ : Fact (¬ IsSquare (d : ℚ)) :=
    ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_of_squarefree_ne_one hd hd1)⟩
  let Q_d := QuadraticAlgebra ℚ (d : ℚ) 0
  have hQd_deg : Module.finrank ℚ Q_d = 2 := QuadraticAlgebra.finrank_eq_two (d : ℚ) 0
  have _ : FiniteDimensional ℚ Q_d := Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, θ₀, hθ₀⟩ := (isQuadraticFieldWithRadicand_iff (d := d) (F := Q_d)).mp
    (isQuadraticFieldWithRadicand_quadraticAlgebra hd hd1)
  let emb : Q_d →ₐ[ℚ] E := IsAlgClosed.lift
  let F : IntermediateField ℚ E := emb.fieldRange
  let eQ : Q_d ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField emb
  have hF_deg : Module.finrank ℚ F = 2 := eQ.toLinearEquiv.finrank_eq.symm.trans hQd_deg
  have hF_rad : IsQuadraticFieldWithRadicand d F := by
    have hMod : (@Algebra.toModule ℚ F _ _ DivisionRing.toRatAlgebra) =
        (@Algebra.toModule ℚ F _ _ F.toSubalgebra.algebra) :=
      congrArg (@Algebra.toModule ℚ F _ _) (Subsingleton.elim _ _)
    exact isQuadraticFieldWithRadicand_iff.mpr
      ⟨hMod ▸ hF_deg, eQ θ₀, by rw [← map_pow, hθ₀, map_intCast]⟩
  refine ⟨F, hF_rad, (infinite_dihedral_extensions_containing_quadratic E hℓ F hF_deg).mono ?_⟩
  rintro K ⟨hFK, hFD, hGal, hdeg, hDih⟩
  let _ : Algebra F K := (IntermediateField.inclusion hFK).toAlgebra
  have _ : IsScalarTower ℚ F K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional ℚ K := hFD
  have _ : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hmul := Module.finrank_mul_finrank ℚ F K
  rw [hF_deg, hdeg] at hmul
  exact ⟨hFK, hFD, hdeg, isDihedralPrimeExtension_iff.mpr ⟨hGal, hDih, by omega⟩⟩

end Papers.arxiv_2004_01040
