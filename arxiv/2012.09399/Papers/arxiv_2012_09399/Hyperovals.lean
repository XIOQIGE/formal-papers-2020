module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, "Extended
   cyclic codes, maximal arcs and ovoids", arXiv:2012.09399, https://arxiv.org/abs/2012.09399.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09399.CyclicStructure
public import Papers.arxiv_2012_09399.ProjectiveCodes

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.AdjoinRoot

/-!
# Extended Cyclic Codes and Hyperovals in `PG(2, 2^m)`

Formalizes Section 3 (`sec-hyperovals`) of `arXiv:2012.09399v2` (`main.tex`) under standard
Lean axioms:

1. **Ding Theorems 12.25–12.26 forward code sequence**: `ding_exists_unitCircle_generator`,
   `ding_minpoly_unitCircle_generator`, `ding_subfield_subcode_iff`, `ding_forward_sequence`,
   `ding_dual_parityExtension_isExtendedCyclicCode`.
2. **Characterization of extended cyclic `[q + 2, 3, q]` codes (Theorem 1)**:
   `ext_mds_regular_hyperoval`.
3. **Hyperoval–MDS characterization (Problem 12.2) and `q = 4` witnesses**:
   `isArc_of_isHyperoval`, `isMDS_of_isPointSetCode_isHyperoval`,
   `isPointSetCode_pointSetCode_of_isHyperoval`, `isRegularHyperoval_of_isPointSetCode_eq`,
   `not_isExtendedCyclicCode_of_isHyperoval_not_isRegularHyperoval`, `exists_ext_mds_witness`,
   `exists_ext_mds_witness_q4`, `exists_not_isMDS_fin_six_q4`.
-/

public section

namespace Papers.arxiv_2012_09399

open Matrix Polynomial Set TauCeti
open scoped LinearAlgebra.Projectivization

/-! ### 1. Unit Circle Generators and Characteristic-`2` Helpers -/

section UnitCircleHelpers

private lemma finite_ext_of_finrank {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (hKF : Module.finrank F K = 2) : Finite K :=
  let _ : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  Module.finite_of_finite F

private lemma odd_card_add_one {F : Type*} [Field F] [Fintype F] [CharP F 2] :
    Odd (Fintype.card F + 1) := by
  obtain ⟨n, hn⟩ := FiniteField.card F 2
  rw [hn.2]; exact ((even_two).pow_of_ne_zero n.ne_zero).add_one

private lemma pow_mem_unitCircle {F K : Type*} [Field F] [Field K] [Algebra F K] {u : K}
    (hu : u ∈ unitCircle F K) (k : ℕ) : u ^ k ∈ unitCircle F K := by
  rw [mem_unitCircle, map_pow, mem_unitCircle.mp hu, one_pow]

private lemma card_unitCircle_subtype {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (hKF : Module.finrank F K = 2) [Fintype (unitCircle F K)] :
    Fintype.card (Fin (Fintype.card F + 1)) = Fintype.card (unitCircle F K) := by
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  let e : unitCircleSubgroup F K ≃ unitCircle F K :=
    { toFun := fun u ↦ ⟨((u : Kˣ) : K), mem_unitCircleSubgroup_iff_mem_unitCircle.mp u.2⟩
      invFun := fun w ↦ ⟨Units.mk0 w.1 (ne_zero_of_mem_unitCircle w.2),
        mem_unitCircleSubgroup_iff_mem_unitCircle.mpr w.2⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Fintype.card_fin, Fintype.card_eq_nat_card (α := unitCircle F K),
    ← Nat.card_congr e, natCard_unitCircleSubgroup hKF]

private lemma bijOn_unitCircle_of_surjOn {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (hKF : Module.finrank F K = 2) {z : K} (hz : z ∈ unitCircle F K)
    (hsurj : Set.SurjOn (fun i : Fin (Fintype.card F + 1) ↦ z ^ (i : ℕ)) Set.univ
      (unitCircle F K)) :
    Set.BijOn (fun i : Fin (Fintype.card F + 1) ↦ z ^ (i : ℕ)) Set.univ (unitCircle F K) := by
  have : Finite K := finite_ext_of_finrank hKF
  classical
  let _ := Fintype.ofFinite (unitCircle F K)
  let g : Fin (Fintype.card F + 1) → unitCircle F K :=
    fun i ↦ ⟨z ^ (i : ℕ), pow_mem_unitCircle hz (i : ℕ)⟩
  have hbij := (Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨fun ⟨w, hw⟩ ↦ let ⟨i, _, hi⟩ := hsurj hw; ⟨i, Subtype.ext hi⟩, card_unitCircle_subtype hKF⟩
  exact ⟨fun i _ ↦ pow_mem_unitCircle hz (i : ℕ), fun _ _ _ _ h ↦ hbij.1 (Subtype.ext h), hsurj⟩

private lemma bijOn_unitCircle_of_injOn {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (hKF : Module.finrank F K = 2) {z : K} (hz : z ∈ unitCircle F K)
    (hinj : Function.Injective fun i : Fin (Fintype.card F + 1) ↦ z ^ (i : ℕ)) :
    Set.BijOn (fun i : Fin (Fintype.card F + 1) ↦ z ^ (i : ℕ)) Set.univ (unitCircle F K) := by
  have : Finite K := finite_ext_of_finrank hKF
  classical
  let _ := Fintype.ofFinite (unitCircle F K)
  let g : Fin (Fintype.card F + 1) → unitCircle F K :=
    fun i ↦ ⟨z ^ (i : ℕ), pow_mem_unitCircle hz (i : ℕ)⟩
  have hbij := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), card_unitCircle_subtype hKF⟩
  refine ⟨fun i _ ↦ pow_mem_unitCircle hz (i : ℕ), fun _ _ _ _ h ↦ hinj h, fun w hw ↦ ?_⟩
  obtain ⟨i, hi⟩ := hbij.2 ⟨w, hw⟩; exact ⟨i, Set.mem_univ i, congrArg Subtype.val hi⟩

private lemma bijOn_extPolarEvalMatrix {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2) {z : K}
    (hz_bij : Set.BijOn (fun i : Fin (Fintype.card F + 1) ↦ z ^ (i : ℕ)) Set.univ
      (unitCircle F K)) :
    Set.BijOn (fun j : Option (Fin (Fintype.card F + 1)) ↦
        Projectivization.mk F ((extPolarEvalMatrix hξ hKF (Fintype.card F + 1) z).col j)
          (extPolarEvalMatrix_col_ne_zero hξ hKF (Fintype.card F + 1) z j))
      Set.univ (affineToProj3 hξ hKF '' insert (0 : K) (unitCircle F K)) := by
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  have h0_not : (0 : K) ∉ unitCircle F K := fun h0 ↦ ne_zero_of_mem_unitCircle h0 rfl
  let φ : Option (Fin (Fintype.card F + 1)) → ℙ F (Fin 3 → F) := fun j ↦
    Projectivization.mk F ((extPolarEvalMatrix hξ hKF (Fintype.card F + 1) z).col j)
      (extPolarEvalMatrix_col_ne_zero hξ hKF (Fintype.card F + 1) z j)
  change Set.BijOn φ Set.univ _
  have hnone : φ none = affineToProj3 hξ hKF 0 := mk_extPolarEvalMatrix_col_none _ _ _ _
  have hsome (i) : φ (some i) = affineToProj3 hξ hKF (z ^ (i : ℕ)) :=
    mk_extPolarEvalMatrix_col_some _ _ _ _ i
  refine ⟨fun j _ ↦ ?_, fun j₁ _ j₂ _ h ↦ ?_, fun P hP ↦ ?_⟩
  · cases j with
    | none => exact ⟨0, Or.inl rfl, hnone.symm⟩
    | some i => exact ⟨z ^ (i : ℕ), Or.inr (hz_bij.mapsTo (Set.mem_univ i)), (hsome i).symm⟩
  · rcases j₁ with _ | i₁ <;> rcases j₂ with _ | i₂
    · rfl
    · rw [hnone, hsome] at h
      exact absurd (affineToProj3_injective hξ hKF h ▸ hz_bij.mapsTo (Set.mem_univ i₂)) h0_not
    · rw [hsome, hnone] at h
      exact absurd (affineToProj3_injective hξ hKF h.symm ▸ hz_bij.mapsTo (Set.mem_univ i₁)) h0_not
    · rw [hsome, hsome] at h
      exact congrArg some (hz_bij.injOn (Set.mem_univ i₁) (Set.mem_univ i₂)
        (affineToProj3_injective hξ hKF h))
  · obtain ⟨w, rfl | hwS, rfl⟩ := hP
    · exact ⟨none, Set.mem_univ _, hnone⟩
    · obtain ⟨i, -, rfl⟩ := hz_bij.surjOn hwS; exact ⟨some i, Set.mem_univ _, hsome i⟩

/-- In a quadratic extension `K / F` of finite fields, there exists a generator `β ∈ unitCircle F K`
whose first `q + 1` powers biject `Fin (q + 1)` onto `unitCircle F K`. -/
theorem ding_exists_unitCircle_generator {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (hKF : Module.finrank F K = 2) :
    ∃ β : K, β ∈ unitCircle F K ∧
      Set.BijOn (fun i : Fin (Fintype.card F + 1) ↦ β ^ (i : ℕ)) Set.univ (unitCircle F K) := by
  have : Finite K := finite_ext_of_finrank hKF
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have : IsCyclic (unitCircleSubgroup F K) := isCyclic_unitCircleSubgroup
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := unitCircleSubgroup F K)
  let β : K := ((u : Kˣ) : K)
  have hβ_mem : β ∈ unitCircle F K := mem_unitCircleSubgroup_iff_mem_unitCircle.mp u.2
  have hu_pow : u ^ (Fintype.card F + 1) = 1 :=
    Subtype.ext <| Units.ext ((mem_unitCircle_iff_pow hKF).mp hβ_mem)
  refine ⟨β, hβ_mem, bijOn_unitCircle_of_surjOn hKF hβ_mem fun w hw ↦ ?_⟩
  obtain ⟨k, hk⟩ := hu ⟨Units.mk0 w (ne_zero_of_mem_unitCircle hw),
    mem_unitCircleSubgroup_iff_mem_unitCircle.mpr hw⟩
  let q1 : ℕ := Fintype.card F + 1
  have hq1_pos : 0 < (q1 : ℤ) := Int.natCast_pos.mpr (Nat.succ_pos _)
  let r : ℕ := (k % (q1 : ℤ)).toNat
  have hr_lt : r < q1 := by
    have := Int.emod_lt_of_pos k hq1_pos; have := Int.emod_nonneg k hq1_pos.ne'; omega
  have hpow_eq : u ^ r = ⟨Units.mk0 w (ne_zero_of_mem_unitCircle hw),
      mem_unitCircleSubgroup_iff_mem_unitCircle.mpr hw⟩ := by
    have hrem : (r : ℤ) = k % (q1 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hq1_pos.ne')
    rw [← hk, ← zpow_natCast, hrem]
    change u ^ (k % (q1 : ℤ)) = u ^ k
    conv_rhs => rw [← Int.emod_add_mul_ediv k (q1 : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, hu_pow, one_zpow, mul_one]
  exact ⟨⟨r, hr_lt⟩, Set.mem_univ _,
    congrArg (fun x : unitCircleSubgroup F K ↦ ((x : Kˣ) : K)) hpow_eq⟩

end UnitCircleHelpers

/-! ### 2. Ding Theorems 12.25–12.26 Forward Code Sequence -/

section DingSequence

private lemma not_mem_range_algebraMap_of_range_unitCircle {F K : Type*} [Field F] [Fintype F]
    [CharP F 2] [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {β : K}
    (hβ_range : Set.range (fun i : Fin (Fintype.card F + 1) ↦ β ^ (i : ℕ)) = unitCircle F K) :
    β ∉ Set.range (algebraMap F K) := fun hβF ↦ by
  have hβ_mem : β ∈ unitCircle F K := by
    rw [← hβ_range]; exact ⟨⟨1, by have := Fintype.one_lt_card (α := F); omega⟩, by simp⟩
  have hβ1 : β = 1 := (inter_range_algebraMap_unitCircle hKF β).mp ⟨hβF, hβ_mem⟩
  have hle : (unitCircle F K).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard (fun w hw ↦ by
      rw [← hβ_range] at hw; obtain ⟨i, rfl⟩ := hw; simp [hβ1]) (Set.finite_singleton 1)
  rw [ncard_unitCircle hKF] at hle; have := Fintype.one_lt_card (α := F); omega

/-- For a unit-circle generator `β`, `minpoly F β = X ^ 2 + C (Algebra.trace F K β) * X + 1` and
splits over `K` as `(X - C β) * (X - C (β ^ q))`. -/
theorem ding_minpoly_unitCircle_generator {F K : Type*} [Field F] [Fintype F] [CharP F 2]
    [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {β : K}
    (hβ_mem : β ∈ unitCircle F K)
    (hβ_range : Set.range (fun i : Fin (Fintype.card F + 1) ↦ β ^ (i : ℕ)) = unitCircle F K) :
    minpoly F β = X ^ 2 + C (Algebra.trace F K β) * X + 1 ∧
      (minpoly F β).map (algebraMap F K) = (X - C β) * (X - C (β ^ Fintype.card F)) := by
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have : Finite K := finite_ext_of_finrank hKF
  let p : F[X] := X ^ 2 + C (Algebra.trace F K β) * X + 1
  have hp_map : p.map (algebraMap F K) = (X - C β) * (X - C (β ^ Fintype.card F)) := by
    simp only [p, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_one, trace_kf_eq_add_frobenius hKF β, CharTwo.sub_eq_add,
      map_add]
    have hprod : β * β ^ Fintype.card F = 1 := by
      rw [← norm_kf_eq_mul_frobenius hKF, mem_unitCircle.mp hβ_mem, map_one]
    calc X ^ 2 + (C β + C (β ^ Fintype.card F)) * X + 1
        = X ^ 2 + C β * X + C (β ^ Fintype.card F) * X + C (β * β ^ Fintype.card F) := by
          rw [hprod, map_one]; ring
      _ = (X + C β) * (X + C (β ^ Fintype.card F)) := by rw [map_mul]; ring
  have hβ_root : aeval β p = 0 := by rw [aeval_def, ← eval_map, hp_map]; simp
  have hp_mon : p.Monic := Polynomial.monic_map_iff.mp
    (hp_map ▸ (monic_X_sub_C _).mul (monic_X_sub_C _))
  have hp_deg : p.natDegree = 2 := by
    rw [← natDegree_map_eq_of_injective (algebraMap F K).injective, hp_map,
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]
  have hint : IsIntegral F β := ⟨X ^ (Fintype.card F + 1) - 1,
    monic_X_pow_sub_C 1 (Nat.succ_ne_zero _), by simp [(mem_unitCircle_iff_pow hKF).mp hβ_mem]⟩
  have hβ_notF := not_mem_range_algebraMap_of_range_unitCircle hKF hβ_range
  have hmin_deg : (minpoly F β).natDegree = 2 := by
    have hle := hp_deg ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd F β hβ_root) hp_mon.ne_zero
    have hpos := minpoly.natDegree_pos hint
    have hne1 : (minpoly F β).natDegree ≠ 1 := fun h1 ↦ by
      have h0 := minpoly.aeval F β
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one h1.le,
        show (minpoly F β).coeff 1 = 1 from h1 ▸ (minpoly.monic hint).leadingCoeff,
        map_one, one_mul, map_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h0
      exact hβ_notF ⟨-((minpoly F β).coeff 0), by simpa [map_neg] using h0.symm⟩
    omega
  obtain ⟨r, hr⟩ := minpoly.dvd F β hβ_root
  have hr0 : r ≠ 0 := fun h0 ↦ hp_mon.ne_zero (by rw [hr, h0, mul_zero])
  have hr_deg : r.natDegree = 0 := by
    have := natDegree_mul (minpoly.ne_zero hint) hr0; rw [← hr, hp_deg, hmin_deg] at this; omega
  have hr_eq := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
  have hlc := congrArg Polynomial.leadingCoeff hr
  rw [hp_mon.leadingCoeff, leadingCoeff_mul, (minpoly.monic hint).leadingCoeff, one_mul, hr_eq,
    leadingCoeff_C] at hlc
  have hmin_eq : minpoly F β = p := by rw [hr, hr_eq, ← hlc, map_one, mul_one]
  exact ⟨hmin_eq, hmin_eq ▸ hp_map⟩

/-- Subfield-subcode characterization: `c ∈ cyclicCodeOfGenPoly n (minpoly F β)` iff its image
in `K` lies in `cyclicCodeOfGenPoly n (X - C β)`. -/
theorem ding_subfield_subcode_iff {F K : Type*} [Field F] [Field K] [Algebra F K] (n : ℕ)
    (β : K) (c : Fin n → F) :
    c ∈ cyclicCodeOfGenPoly n (minpoly F β) ↔
      (fun i ↦ algebraMap F K (c i)) ∈ cyclicCodeOfGenPoly n (X - C β) := by
  rw [mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly, Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot.def, minpoly.dvd_iff, eval_codewordToPoly, aeval_codewordToPoly]

private lemma checkedBy_basisEvalMatrix_eq_cyclicCode {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) {β : K} (hβ_mem : β ∈ unitCircle F K) :
    cyclicCodeOfGenPoly (Fintype.card F + 1) (minpoly F β) =
      (basisEvalMatrix (Fintype.card F + 1) (polarBasis hξ hKF) β).checkedBy := by
  have hβ_pow : β ^ (Fintype.card F + 1) = 1 := (mem_unitCircle_iff_pow hKF).mp hβ_mem
  have hint : IsIntegral F β :=
    ⟨X ^ (Fintype.card F + 1) - 1, monic_X_pow_sub_C 1 (Nat.succ_ne_zero _), by simp [hβ_pow]⟩
  have hgen := generatedBy_basisEvalMatrix_eq_recursiveCode_reverse (Nat.succ_ne_zero _)
    (polarBasis hξ hKF) hβ_pow (minpoly.monic hint) (minpoly.irreducible hint) (minpoly.aeval F β)
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, hgen.1,
    recursiveCode_reverse_eq_euclideanDual (minpoly.dvd F β (by simp [hβ_pow])),
    Submodule.euclideanDual_euclideanDual]

private lemma parityExtension_checkedBy_basisEvalMatrix {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) (β : K) :
    parityExtension (basisEvalMatrix (Fintype.card F + 1) (polarBasis hξ hKF) β).checkedBy =
      (extPolarEvalMatrix hξ hKF (Fintype.card F + 1) β).checkedBy := by
  ext x; rw [mem_parityExtension, Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
  have hrow01 (c : Fin 2) : (extPolarEvalMatrix hξ hKF (Fintype.card F + 1) β *ᵥ x) c.castSucc =
      (basisEvalMatrix (Fintype.card F + 1) (polarBasis hξ hKF) β *ᵥ (x ∘ some)) c := by
    simp only [Matrix.mulVec_apply, dotProduct, Fintype.sum_option]; fin_cases c <;> simp
  have hrow2 : (extPolarEvalMatrix hξ hKF (Fintype.card F + 1) β *ᵥ x) 2 = ∑ j, x j := by
    simp [Matrix.mulVec_apply, dotProduct, Fintype.sum_option]
  refine ⟨fun ⟨hx, hs⟩ ↦ funext fun r ↦ ?_, fun hx ↦ ⟨funext fun c ↦ ?_,
    hrow2.symm.trans (congrFun hx 2)⟩⟩
  · fin_cases r <;> [exact (hrow01 0).trans (congrFun hx 0);
      exact (hrow01 1).trans (congrFun hx 1); exact hrow2.trans hs]
  · fin_cases c <;> [exact (hrow01 0).symm.trans (congrFun hx 0);
      exact (hrow01 1).symm.trans (congrFun hx 1)]

private lemma polarEvalMatrix_generatedBy_of_unitCircle {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) {β : K} (hβ_mem : β ∈ unitCircle F K)
    (hβ_notF : β ∉ Set.range (algebraMap F K)) :
    (polarEvalMatrix hξ hKF (Fintype.card F + 1) β).generatedBy =
        recursiveCode (Fintype.card F + 1) ((X - 1) * minpoly F β⁻¹) ∧
      LinearIndependent F (polarEvalMatrix hξ hKF (Fintype.card F + 1) β).row := by
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have hinv_pow : (β⁻¹) ^ (Fintype.card F + 1) = 1 := by
    rw [inv_pow, (mem_unitCircle_iff_pow hKF).mp hβ_mem, inv_one]
  have hinv_notF : β⁻¹ ∉ Set.range (algebraMap F K) := fun ⟨a, ha⟩ ↦
    hβ_notF ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩
  have hint : IsIntegral F β⁻¹ :=
    ⟨X ^ (Fintype.card F + 1) - 1, monic_X_pow_sub_C 1 (Nat.succ_ne_zero _), by simp [hinv_pow]⟩
  have hbr := generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_one_mul_irred hξ hKF
    (Nat.succ_ne_zero _) hinv_pow hinv_notF (minpoly.monic hint) (minpoly.irreducible hint)
    (minpoly.aeval F β⁻¹)
  rw [inv_inv] at hbr; exact ⟨hbr.1, hbr.2.2⟩

/-- Every hyperoval `H ⊆ PG(2, q)` is a `{q + 2; 2}`-arc. -/
theorem isArc_of_isHyperoval {F : Type*} [Field F] [Fintype F]
    {H : Set (ℙ F (Fin 3 → F))} (hH : IsHyperoval F H) :
    IsArc F (Fintype.card F + 2) 2 H := by
  rw [isHyperoval_iff] at hH; rw [isArc_iff]; refine ⟨hH.1, hH.2, ?_⟩
  let hs_fin := Set.toFinite H
  have hs_card : 1 < hs_fin.toFinset.card := by
    have := Fintype.one_lt_card (α := F); rw [← Set.ncard_eq_toFinset_card H hs_fin, hH.1]; omega
  obtain ⟨P₁, hP₁s, P₂, hP₂s, hne⟩ := Finset.one_lt_card.mp hs_card
  obtain ⟨L, ⟨hL2, hP₁L, hP₂L⟩, -⟩ := exists_unique_line_of_ne hne
  refine ⟨L, hL2, le_antisymm (hH.2 L hL2) ?_⟩
  have hsub : {P₁, P₂} ⊆ {P : ℙ F (Fin 3 → F) | P ∈ H ∧ P.submodule ≤ L} := fun P hP ↦ by
    rcases hP with rfl | rfl <;>
      [exact ⟨(Set.Finite.mem_toFinset _).mp hP₁s, hP₁L⟩;
       exact ⟨(Set.Finite.mem_toFinset _).mp hP₂s, hP₂L⟩]
  exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- **Ding Theorems 12.25–12.26 forward code sequence (Section 3)**:
for a generator `β` of `unitCircle F K` and `ξ ∉ F`, `C_F`, `parityExtension C_F`, and
`(parityExtension C_F).euclideanDual` are MDS `[q + 1, q - 1, 3]`, `[q + 2, q - 1, 4]`, and
`[q + 2, 3, q]` codes, with dual obtained from `affineToProj3 '' insert 0 (unitCircle F K)`. -/
theorem ding_forward_sequence {F K : Type*} [Field F] [Fintype F] [CharP F 2] [DecidableEq F]
    [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) {β : K} (hβ_mem : β ∈ unitCircle F K)
    (hβ_range : Set.range (fun i : Fin (Fintype.card F + 1) ↦ β ^ (i : ℕ)) = unitCircle F K) :
    let q := Fintype.card F
    let C_K : LinearCode K (Fin (q + 1)) := cyclicCodeOfGenPoly (q + 1) (X - C β)
    let C_F : LinearCode F (Fin (q + 1)) := cyclicCodeOfGenPoly (q + 1) (minpoly F β)
    let H_reg : Set (ℙ F (Fin 3 → F)) := affineToProj3 hξ hKF '' insert (0 : K) (unitCircle F K)
    (minpoly F β = X ^ 2 + C (Algebra.trace F K β) * X + 1 ∧
      (minpoly F β).map (algebraMap F K) = (X - C β) * (X - C (β ^ q))) ∧
    (∀ c : Fin (q + 1) → F, c ∈ C_F ↔ (fun i ↦ algebraMap F K (c i)) ∈ C_K) ∧
    C_F = (basisEvalMatrix (q + 1) (polarBasis hξ hKF) β).checkedBy ∧
    parityExtension C_F = (extPolarEvalMatrix hξ hKF (q + 1) β).checkedBy ∧
    (parityExtension C_F).euclideanDual =
      (extPolarEvalMatrix hξ hKF (q + 1) β).generatedBy ∧
    IsRegularHyperoval F H_reg ∧
    IsPointSetCode (parityExtension C_F).euclideanDual H_reg ∧
    (IsMDS (parityExtension C_F).euclideanDual ∧
      Module.finrank F (parityExtension C_F).euclideanDual = 3 ∧
      ((parityExtension C_F).euclideanDual :
        Set (Option (Fin (q + 1)) → F)).hammingMinDist = q) ∧
    (IsMDS (parityExtension C_F) ∧
      Module.finrank F (parityExtension C_F) = q - 1 ∧
      (parityExtension C_F : Set (Option (Fin (q + 1)) → F)).hammingMinDist = 4) ∧
    (IsMDS C_F ∧
      Module.finrank F C_F = q - 1 ∧
      (C_F : Set (Fin (q + 1) → F)).hammingMinDist = 3) := by
  intro q C_K C_F H_reg
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have : Finite K := finite_ext_of_finrank hKF
  have hβ_notF := not_mem_range_algebraMap_of_range_unitCircle hKF hβ_range
  have hβ_pow : β ^ (q + 1) = 1 := (mem_unitCircle_iff_pow hKF).mp hβ_mem
  have hβ_ne1 : β ≠ 1 := fun h1 ↦ hβ_notF ⟨1, by rw [map_one, h1]⟩
  have hmin := ding_minpoly_unitCircle_generator hKF hβ_mem hβ_range
  have hCF_chk := checkedBy_basisEvalMatrix_eq_cyclicCode hKF hξ hβ_mem
  have hExt_chk : parityExtension C_F = (extPolarEvalMatrix hξ hKF (q + 1) β).checkedBy := by
    rw [show C_F = cyclicCodeOfGenPoly (q + 1) (minpoly F β) from rfl, hCF_chk]
    exact parityExtension_checkedBy_basisEvalMatrix hKF hξ β
  have hDual_gen : (parityExtension C_F).euclideanDual =
      (extPolarEvalMatrix hξ hKF (q + 1) β).generatedBy := by
    rw [hExt_chk, Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Submodule.euclideanDual_euclideanDual]
  have hext_li := linearIndependent_extPolarEvalMatrix_row hξ hKF odd_card_add_one hβ_ne1 hβ_pow
    (polarEvalMatrix_generatedBy_of_unitCircle hKF hξ hβ_mem hβ_notF).2
  have hβ_bij := bijOn_unitCircle_of_surjOn hKF hβ_mem
    (by rw [Set.SurjOn, Set.image_univ, hβ_range])
  have hPtDual : IsPointSetCode (parityExtension C_F).euclideanDual H_reg :=
    isPointSetCode_iff.mpr ⟨extPolarEvalMatrix hξ hKF (q + 1) β,
      (LinearCode.isGeneratorMatrix_def _ _).mpr hDual_gen.symm, hext_li,
      extPolarEvalMatrix_col_ne_zero hξ hKF (q + 1) β, bijOn_extPolarEvalMatrix hξ hKF hβ_bij⟩
  obtain ⟨-, hDual_dim, hDual_dist⟩ := hammingMinDist_pointSetCode_of_isArc hPtDual
    (isArc_of_isHyperoval (isHyperoval_affineToProj3_unitCircle_insert_zero hξ hKF))
  have hDual_mds : IsMDS (parityExtension C_F).euclideanDual :=
    (isMDS_iff_of_ne_bot fun hbot ↦ by rw [hbot, finrank_bot] at hDual_dim; omega).mpr <| by
      rw [hDual_dim, hDual_dist, Fintype.card_option, Fintype.card_fin]; omega
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hDual_ne_top : (parityExtension C_F).euclideanDual ≠ ⊤ := fun htop ↦ by
    have hfr := congrArg (fun S : LinearCode F (Option (Fin (q + 1))) ↦ Module.finrank F S) htop
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin,
      hDual_dim] at hfr; omega
  have hExt_mds : IsMDS (parityExtension C_F) :=
    Submodule.euclideanDual_euclideanDual (parityExtension C_F) ▸
      hDual_mds.euclideanDual hDual_ne_top
  have hExt_dim : Module.finrank F (parityExtension C_F) = q - 1 := by
    have := Submodule.finrank_add_finrank_euclideanDual (parityExtension C_F)
    rw [Fintype.card_option, Fintype.card_fin, hDual_dim] at this; omega
  have hExt_dist : (parityExtension C_F : Set (Option (Fin (q + 1)) → F)).hammingMinDist = 4 := by
    rw [hExt_mds.hammingMinDist_eq, hExt_dim, Fintype.card_option, Fintype.card_fin]; omega
  have hmin_dvd : minpoly F β ∣ X ^ (q + 1) - 1 := minpoly.dvd F β (by simp [hβ_pow])
  have hmin_deg : (minpoly F β).natDegree = 2 := by
    rw [← natDegree_map_eq_of_injective (algebraMap F K).injective, hmin.2,
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]
  have hCF_dim : Module.finrank F C_F = q - 1 := by
    rw [show C_F = cyclicCodeOfGenPoly (q + 1) (minpoly F β) from rfl,
      finrank_cyclicCodeOfGenPoly hmin_dvd, hmin_deg]; omega
  have hCF_ne : C_F ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hCF_dim; omega
  have hCF_dist_le : (C_F : Set (Fin (q + 1) → F)).hammingMinDist ≤ 3 := by
    have := finrank_add_hammingMinDist_le_card_add_one hCF_ne
    rw [hCF_dim, Fintype.card_fin] at this; omega
  have hCF_dist_ge : 3 ≤ (C_F : Set (Fin (q + 1) → F)).hammingMinDist := by
    have hH : C_F.IsParityCheckMatrix (basisEvalMatrix (q + 1) (polarBasis hξ hKF) β) :=
      (LinearCode.isParityCheckMatrix_def _ _).mpr hCF_chk.symm
    rw [LinearCode.three_le_hammingMinDist_iff_col_ne_zero_and_not_smul hCF_ne hH]
    refine ⟨fun i hi ↦ pow_ne_zero (i : ℕ) (ne_zero_of_mem_unitCircle hβ_mem)
        ((polarBasis hξ hKF).repr.map_eq_zero_iff.mp <| Finsupp.ext fun r ↦ by
          simpa using congrFun hi r),
      fun i j hij ⟨a, ha⟩ ↦ ?_⟩
    have hsmul : algebraMap F K a * β ^ (i : ℕ) = β ^ (j : ℕ) := by
      rw [← Algebra.smul_def]
      exact (polarBasis hξ hKF).repr.injective (Finsupp.ext fun r ↦ by
        simpa [Matrix.col_apply, basisEvalMatrix_apply, map_smul] using congrFun ha r)
    have hratio : β ^ (j : ℕ) * (β ^ (i : ℕ))⁻¹ = algebraMap F K a := by
      rw [← hsmul, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (ne_zero_of_mem_unitCircle hβ_mem)), mul_one]
    have hum : β ^ (j : ℕ) * (β ^ (i : ℕ))⁻¹ ∈ unitCircle F K := by
      rw [mem_unitCircle, map_mul, Algebra.norm_inv,
        mem_unitCircle.mp (pow_mem_unitCircle hβ_mem (j : ℕ)),
        mem_unitCircle.mp (pow_mem_unitCircle hβ_mem (i : ℕ)), inv_one, mul_one]
    exact hij (hβ_bij.injOn (Set.mem_univ j) (Set.mem_univ i)
      (eq_of_mul_inv_eq_one ((inter_range_algebraMap_unitCircle hKF _).mp
        ⟨⟨a, hratio.symm⟩, hum⟩))).symm
  have hCF_dist := le_antisymm hCF_dist_le hCF_dist_ge
  exact ⟨hmin, fun c ↦ ding_subfield_subcode_iff (q + 1) β c, hCF_chk, hExt_chk, hDual_gen,
    isRegularHyperoval_affineToProj3_unitCircle_insert_zero hξ hKF, hPtDual,
    ⟨hDual_mds, hDual_dim, hDual_dist⟩, ⟨hExt_mds, hExt_dim, hExt_dist⟩,
    ⟨(isMDS_iff_of_ne_bot hCF_ne).mpr (by rw [hCF_dim, hCF_dist, Fintype.card_fin]; omega),
      hCF_dim, hCF_dist⟩⟩

/-- In the Ding forward sequence, `(parityExtension C_F).euclideanDual` is itself an extended
cyclic code. -/
theorem ding_dual_parityExtension_isExtendedCyclicCode {F K : Type*} [Field F] [Fintype F]
    [CharP F 2] [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) {β : K} (hβ_mem : β ∈ unitCircle F K)
    (hβ_range : Set.range (fun i : Fin (Fintype.card F + 1) ↦ β ^ (i : ℕ)) = unitCircle F K) :
    IsExtendedCyclicCode (parityExtension
      (cyclicCodeOfGenPoly (Fintype.card F + 1) (minpoly F β))).euclideanDual := by
  have hβ_notF := not_mem_range_algebraMap_of_range_unitCircle hKF hβ_range
  have hβ_pow : β ^ (Fintype.card F + 1) = 1 := (mem_unitCircle_iff_pow hKF).mp hβ_mem
  have hβ_ne1 : β ≠ 1 := fun h1 ↦ hβ_notF ⟨1, by rw [map_one, h1]⟩
  have hpol := polarEvalMatrix_generatedBy_of_unitCircle hKF hξ hβ_mem hβ_notF
  have hDual_gen : (parityExtension
      (cyclicCodeOfGenPoly (Fintype.card F + 1) (minpoly F β))).euclideanDual =
      (extPolarEvalMatrix hξ hKF (Fintype.card F + 1) β).generatedBy := by
    rw [checkedBy_basisEvalMatrix_eq_cyclicCode hKF hξ hβ_mem,
      parityExtension_checkedBy_basisEvalMatrix hKF hξ β,
      Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  rw [isExtendedCyclicCode_iff]
  refine ⟨Fintype.card F + 1, (polarEvalMatrix hξ hKF (Fintype.card F + 1) β).generatedBy,
    by rw [Fintype.card_option, Fintype.card_fin],
    by rw [hpol.1]; exact isCyclicCode_recursiveCode _, ?_⟩
  rw [hDual_gen, parityExtension_generatedBy_polarEvalMatrix hξ hKF odd_card_add_one hβ_ne1 hβ_pow]

end DingSequence

/-! ### 3. Theorem 1: Extended Cyclic `[q + 2, 3, q]` Codes -/

section ExtMDSTheorem

private lemma monic_deg_one_dvd_X_pow_sub_one_eq {F K : Type*} [Field F] [Fintype F]
    [CharP F 2] [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {p : F[X]}
    (hp_mon : p.Monic) (hp_deg : p.natDegree = 1)
    (hp_dvd : p ∣ X ^ (Fintype.card F + 1) - 1) : p = X - 1 := by
  have hp_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hp_deg.le
  rw [show p.coeff 1 = 1 from hp_deg ▸ hp_mon.leadingCoeff, map_one, one_mul] at hp_eq
  have hroot : p.IsRoot (-p.coeff 0) := by rw [Polynomial.IsRoot.def, hp_eq]; simp
  have hpow : (-p.coeff 0) ^ (Fintype.card F + 1) = 1 := by
    obtain ⟨r, hr⟩ := hp_dvd; have hev := congrArg (eval (-p.coeff 0)) hr
    simp only [eval_mul, hroot.eq_zero, zero_mul, eval_sub, eval_pow, eval_X, eval_one] at hev
    exact sub_eq_zero.mp hev
  have h1 := (inter_range_algebraMap_unitCircle hKF _).mp ⟨⟨-p.coeff 0, rfl⟩,
    (mem_unitCircle_iff_pow hKF).mpr (by rw [← map_pow, hpow, map_one])⟩
  exact X_sub_one_factor_eq_of_isRoot hp_mon hp_deg
    ((algebraMap F K).injective (h1.trans (map_one _).symm) ▸ hroot)

private lemma coprime_add_one_pow_three_sub_one {q : ℕ} (hq1 : 1 < q) (hodd : Odd (q + 1)) :
    Nat.Coprime (q + 1) (q ^ 3 - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (q + 1) (q ^ 3 - 1)
  have hd1 := Nat.gcd_dvd_left (q + 1) (q ^ 3 - 1)
  have hdz2 : (d : ℤ) ∣ (q : ℤ) ^ 3 - 1 := by
    have hcast : ((q ^ 3 - 1 : ℕ) : ℤ) = (q : ℤ) ^ 3 - 1 := by zify [Nat.one_le_pow 3 q (by omega)]
    rw [← hcast]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hdz : (d : ℤ) ∣ 2 := by
    rw [show (2 : ℤ) = ((q : ℤ) + 1) * ((q : ℤ) ^ 2 - q + 1) - ((q : ℤ) ^ 3 - 1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hd1) _) hdz2
  have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp hdz)
  obtain ⟨m, hm⟩ := hodd.of_dvd_nat hd1; omega

private lemma not_irreducible_cubic_dvd_X_pow_sub_one {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {h : F[X]} (hh_mon : h.Monic) (hh_deg : h.natDegree = 3)
    (hh_dvd : h ∣ X ^ (Fintype.card F + 1) - 1) : ¬ Irreducible h := by
  intro hh_irred
  let _ : Fact (Irreducible h) := ⟨hh_irred⟩
  let α : AdjoinRoot h := AdjoinRoot.root h
  have hEF : Module.finrank F (AdjoinRoot h) = 3 := by
    have hdim := (AdjoinRoot.powerBasis hh_mon.ne_zero).finrank
    rwa [AdjoinRoot.powerBasis_dim, hh_deg] at hdim
  have : Finite (AdjoinRoot h) :=
    let _ : Module.Finite F (AdjoinRoot h) := Module.finite_of_finrank_pos (by omega)
    Module.finite_of_finite F
  let _ := Fintype.ofFinite (AdjoinRoot h)
  have hα_root : aeval α h = 0 := AdjoinRoot.eval₂_root h
  have hα_pow1 : α ^ (Fintype.card F + 1) = 1 := by
    obtain ⟨g, hg⟩ := hh_dvd; have hev := congrArg (aeval α) hg
    rw [map_mul, hα_root, zero_mul, map_sub, map_pow, aeval_X, map_one] at hev
    exact sub_eq_zero.mp hev
  have hα0 : α ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, zero_pow (Nat.succ_ne_zero _)] at hα_pow1)
  have hα_pow2 : α ^ (Fintype.card F ^ 3 - 1) = 1 := by
    rw [← hEF, ← Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot h)]
    exact FiniteField.pow_card_sub_one_eq_one α hα0
  have hcop := coprime_add_one_pow_three_sub_one (Fintype.one_lt_card (α := F)) odd_card_add_one
  let u : (AdjoinRoot h)ˣ := Units.mk0 α hα0
  have hu1 : u ^ (Fintype.card F + 1) = 1 := Units.ext (by simp [u, hα_pow1])
  have hu2 : u ^ (Fintype.card F ^ 3 - 1) = 1 := Units.ext (by simp [u, hα_pow2])
  have hα1 : α = 1 := congrArg Units.val <| orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu1) (orderOf_dvd_of_pow_eq_one hu2)
  have h1_root : h.IsRoot 1 := by
    rw [Polynomial.IsRoot.def]; apply (algebraMap F (AdjoinRoot h)).injective
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← aeval_def, map_one, ← hα1, hα_root]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h1_root
  rcases hh_irred.isUnit_or_isUnit hq with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at this; omega
  · have hq0 : q ≠ 0 := fun h0 ↦ hh_mon.ne_zero (by rw [hq, h0, mul_zero])
    have := natDegree_mul (X_sub_C_ne_zero (1 : F)) hq0
    rw [← hq, hh_deg, natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu] at this; omega

private lemma monic_factor_of_not_irreducible {F : Type*} [Field F] {f : F[X]}
    (hf_mon : f.Monic) (hf_deg : 2 ≤ f.natDegree) (hf_not : ¬ Irreducible f) :
    ∃ a b : F[X], a.Monic ∧ b.Monic ∧ 1 ≤ a.natDegree ∧ 1 ≤ b.natDegree ∧ a * b = f := by
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff] at hf_not; push Not at hf_not
  obtain ⟨a₀, b₀, hfab, ha₀_nu, hb₀_nu⟩ := hf_not hf_nu
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hf_mon.ne_zero (by rw [hfab, h0, zero_mul])
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ hf_mon.ne_zero (by rw [hfab, h0, mul_zero])
  have deg_pos : ∀ {p : F[X]}, p ≠ 0 → ¬ IsUnit p → 1 ≤ p.natDegree := fun {p} hp0 hpnu ↦ by
    by_contra hlt; have h0 : p.natDegree = 0 := by omega
    have hc : p.coeff 0 ≠ 0 := fun hc0 ↦
      hp0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero])
    exact hpnu (Polynomial.eq_C_of_natDegree_eq_zero h0 ▸ isUnit_C.mpr hc.isUnit)
  have hlc : a₀.leadingCoeff * b₀.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hfab
    rw [hf_mon.leadingCoeff, leadingCoeff_mul] at this; exact this.symm
  refine ⟨C a₀.leadingCoeff⁻¹ * a₀, C b₀.leadingCoeff⁻¹ * b₀,
    by simpa only [mul_comm] using Polynomial.monic_mul_leadingCoeff_inv ha₀_ne,
    by simpa only [mul_comm] using Polynomial.monic_mul_leadingCoeff_inv hb₀_ne,
    by rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr ha₀_ne))]
       exact deg_pos ha₀_ne ha₀_nu,
    by rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hb₀_ne))]
       exact deg_pos hb₀_ne hb₀_nu, ?_⟩
  calc C a₀.leadingCoeff⁻¹ * a₀ * (C b₀.leadingCoeff⁻¹ * b₀)
      = C (a₀.leadingCoeff * b₀.leadingCoeff)⁻¹ * (a₀ * b₀) := by
        rw [_root_.mul_inv_rev, map_mul]; ring
    _ = f := by rw [← hfab, hlc, inv_one, map_one, one_mul]

private lemma factor_cubic_squarefree_dvd_X_pow_sub_one {F K : Type*} [Field F] [Fintype F]
    [CharP F 2] [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) {h : F[X]}
    (hh_mon : h.Monic) (hh_deg : h.natDegree = 3) (hh_sq : Squarefree h)
    (hh_dvd : h ∣ X ^ (Fintype.card F + 1) - 1) :
    ∃ q_poly : F[X], q_poly.Monic ∧ Irreducible q_poly ∧ q_poly.natDegree = 2 ∧
      h = (X - 1) * q_poly := by
  obtain ⟨a, b, ha_mon, hb_mon, ha_deg, hb_deg, hab⟩ := monic_factor_of_not_irreducible hh_mon
    (by omega) (not_irreducible_cubic_dvd_X_pow_sub_one hh_mon hh_deg hh_dvd)
  have hdeg_sum : a.natDegree + b.natDegree = 3 := by
    rw [← natDegree_mul ha_mon.ne_zero hb_mon.ne_zero, hab, hh_deg]
  have hsplit : ∃ p q_poly : F[X], p.Monic ∧ q_poly.Monic ∧ p.natDegree = 1 ∧
      q_poly.natDegree = 2 ∧ h = p * q_poly := by
    by_cases ha1 : a.natDegree = 1
    · exact ⟨a, b, ha_mon, hb_mon, ha1, by omega, hab.symm⟩
    · exact ⟨b, a, hb_mon, ha_mon, by omega, by omega, (mul_comm a b ▸ hab).symm⟩
  obtain ⟨p, q_poly, hp_mon, hq_mon, hp_deg, hq_deg, rfl⟩ := hsplit
  have hp_eq := monic_deg_one_dvd_X_pow_sub_one_eq hKF hp_mon hp_deg
    (dvd_trans (dvd_mul_right p q_poly) hh_dvd)
  subst hp_eq
  refine ⟨q_poly, hq_mon, ?_, hq_deg, rfl⟩
  by_contra hq_not
  obtain ⟨u, v, hu_mon, hv_mon, hu_deg, hv_deg, huv⟩ :=
    monic_factor_of_not_irreducible hq_mon (by omega) hq_not
  have huv_sum : u.natDegree + v.natDegree = 2 := by
    rw [← natDegree_mul hu_mon.ne_zero hv_mon.ne_zero, huv, hq_deg]
  have hu_eq := monic_deg_one_dvd_X_pow_sub_one_eq hKF hu_mon (by omega)
    (dvd_trans (huv ▸ dvd_mul_right u v) (dvd_trans (dvd_mul_left q_poly (X - 1)) hh_dvd))
  have hv_eq := monic_deg_one_dvd_X_pow_sub_one_eq hKF hv_mon (by omega)
    (dvd_trans (huv ▸ dvd_mul_left v u) (dvd_trans (dvd_mul_left q_poly (X - 1)) hh_dvd))
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit
    (hh_sq (X - 1) (by rw [← huv, hu_eq, hv_eq]; exact dvd_mul_left _ _))
  rw [← C_1, natDegree_X_sub_C] at hdeg; omega

/-- **Theorem 1 (Section 3)**:
every extended cyclic code `C` over `F` (`char F = 2`) with parameters `[q + 2, 3, q]` is MDS,
obtained from a regular hyperoval `H ⊆ PG(2, q)`, and monomially equivalent to `pointSetCode H`.
-/
theorem ext_mds_regular_hyperoval {F ι : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    (hExt : IsExtendedCyclicCode C) (hLen : Fintype.card ι = Fintype.card F + 2)
    (hDim : Module.finrank F C = 3)
    (hDist : (C : Set (ι → F)).hammingMinDist = Fintype.card F) :
    ∃ H : Set (ℙ F (Fin 3 → F)),
      IsRegularHyperoval F H ∧ IsMDS C ∧ IsPointSetCode C H ∧
        IsMonomialEquivalent C (pointSetCode H) := by
  obtain ⟨n, C', hn_card, hC'_cyc, hperm⟩ := isExtendedCyclicCode_iff.mp hExt
  have hn_eq : n = Fintype.card F + 1 := by omega
  subst hn_eq
  have hC'_dim : Module.finrank F C' = 3 := by
    rw [← finrank_parityExtension, ← hperm.finrank_eq, hDim]
  obtain ⟨g, h, _, hh_mon, hgh, _, hC'_rec, _, _, hh_deg⟩ :=
    exists_checkPoly_of_isCyclicCode hC'_cyc
  rw [hC'_dim] at hh_deg
  have hh_dvd : h ∣ X ^ (Fintype.card F + 1) - 1 := ⟨g, by rw [mul_comm, hgh]⟩
  obtain ⟨K, _, _, _, ξ, hKF, hξ, hsplit2⟩ := exists_quadratic_extension_char_two F
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have hh_sq : Squarefree h :=
    (squarefree_X_pow_sub_one_of_odd_char_two odd_card_add_one).squarefree_of_dvd hh_dvd
  obtain ⟨q_poly, hq_mon, hq_irred, hq_deg, rfl⟩ :=
    factor_cubic_squarefree_dvd_X_pow_sub_one hKF hh_mon hh_deg hh_sq hh_dvd
  obtain ⟨γ, hγ_root⟩ := hsplit2 q_poly hq_irred hq_deg
  have hγ_pow : γ ^ (Fintype.card F + 1) = 1 := by
    obtain ⟨r, hr⟩ := dvd_trans (dvd_mul_left q_poly (X - 1)) hh_dvd
    have hev := congrArg (aeval γ) hr
    rw [map_mul, hγ_root, zero_mul, map_sub, map_pow, aeval_X, map_one] at hev
    exact sub_eq_zero.mp hev
  have hγ_mem : γ ∈ unitCircle F K := (mem_unitCircle_iff_pow hKF).mpr hγ_pow
  have hγ_notF : γ ∉ Set.range (algebraMap F K) := by
    rintro ⟨a, rfl⟩
    have hroot : q_poly.IsRoot a := by
      rw [Polynomial.IsRoot.def]; apply (algebraMap F K).injective
      rw [map_zero, ← Polynomial.eval₂_at_apply, ← aeval_def, hγ_root]
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hq_irred.isUnit_or_isUnit hr with hu | hu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at this; omega
    · have hr0 : r ≠ 0 := fun h0 ↦ hq_mon.ne_zero (by rw [hr, h0, mul_zero])
      have := natDegree_mul (X_sub_C_ne_zero a) hr0
      rw [← hr, hq_deg, natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu] at this; omega
  have hγ_ne1 : γ ≠ 1 := fun h1 ↦ hγ_notF ⟨1, by rw [map_one, h1]⟩
  obtain ⟨hpol_rec, _, hpol_li⟩ :=
    generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_one_mul_irred hξ hKF (Nat.succ_ne_zero _)
      hγ_pow hγ_notF hq_mon hq_irred hγ_root
  have hext_gen : parityExtension C' =
      (extPolarEvalMatrix hξ hKF (Fintype.card F + 1) γ⁻¹).generatedBy := by
    rw [hC'_rec, ← hpol_rec]
    exact parityExtension_generatedBy_evalMatrix hξ hKF odd_card_add_one hγ_ne1 hγ_pow
  have hext_li := linearIndependent_extPolarEvalMatrix_row hξ hKF odd_card_add_one
    (inv_ne_one.mpr hγ_ne1) (by rw [inv_pow, hγ_pow, inv_one]) hpol_li
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hDim; omega
  have hC_mds : IsMDS C := (isMDS_iff_of_ne_bot hC_ne).mpr (by rw [hDim, hDist, hLen]; omega)
  have hq_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ by
    have hfr := congrArg (fun S : LinearCode F ι ↦ Module.finrank F S) htop
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, hLen, hDim] at hfr; omega
  have hC_dual_dim : Module.finrank F C.euclideanDual = Fintype.card F - 1 := by
    have := Submodule.finrank_add_finrank_euclideanDual C; rw [hDim, hLen] at this; omega
  have h3_le_dual : 3 ≤ ((parityExtension C').euclideanDual :
      Set (Option (Fin (Fintype.card F + 1)) → F)).hammingMinDist := by
    rw [← hperm.euclideanDual.hammingMinDist_eq,
      (hC_mds.euclideanDual hC_ne_top).hammingMinDist_eq, hC_dual_dim, hLen]; omega
  have hExt_ne_top : parityExtension C' ≠ ⊤ := fun htop ↦ by
    have hfr := congrArg
      (fun S : LinearCode F (Option (Fin (Fintype.card F + 1))) ↦ Module.finrank F S) htop
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin,
      finrank_parityExtension, hC'_dim] at hfr; omega
  let G := extPolarEvalMatrix hξ hKF (Fintype.card F + 1) γ⁻¹
  have hG_gen : LinearCode.IsGeneratorMatrix (parityExtension C') G :=
    (LinearCode.isGeneratorMatrix_def _ _).mpr hext_gen.symm
  obtain ⟨hcol', hinj'⟩ :=
    (isProjective_iff_three_le_hammingMinDist_euclideanDual hExt_ne_top hG_gen).mpr h3_le_dual
  have hinj_pow : Function.Injective fun i : Fin (Fintype.card F + 1) ↦ γ⁻¹ ^ (i : ℕ) := by
    intro i₁ i₂ hpow
    have hmk1 : Projectivization.mk F (G.col (some i₁)) (hcol' (some i₁)) =
        affineToProj3 hξ hKF (γ⁻¹ ^ (i₁ : ℕ)) :=
      mk_extPolarEvalMatrix_col_some hξ hKF (Fintype.card F + 1) γ⁻¹ i₁
    have hmk2 : Projectivization.mk F (G.col (some i₂)) (hcol' (some i₂)) =
        affineToProj3 hξ hKF (γ⁻¹ ^ (i₂ : ℕ)) :=
      mk_extPolarEvalMatrix_col_some hξ hKF (Fintype.card F + 1) γ⁻¹ i₂
    exact Option.some.inj (hinj' (hmk1.trans (congrArg _ hpow |>.trans hmk2.symm)))
  have hbij_pow := bijOn_unitCircle_of_injOn hKF
    (by rw [mem_unitCircle, Algebra.norm_inv, mem_unitCircle.mp hγ_mem, inv_one]) hinj_pow
  let H : Set (ℙ F (Fin 3 → F)) := affineToProj3 hξ hKF '' insert (0 : K) (unitCircle F K)
  have hPtC : IsPointSetCode C H := isPointSetCode_of_isMonomialEquivalent
    hperm.isMonomialEquivalent
    (isPointSetCode_iff.mpr ⟨G, hG_gen, hext_li, extPolarEvalMatrix_col_ne_zero _ _ _ _,
      bijOn_extPolarEvalMatrix hξ hKF hbij_pow⟩)
  exact ⟨H, isRegularHyperoval_affineToProj3_unitCircle_insert_zero hξ hKF, hC_mds, hPtC,
    isMonomialEquivalent_pointSetCode_of_isPointSetCode hPtC⟩

end ExtMDSTheorem

/-! ### 4. Hyperoval–MDS Characterization (Problem 12.2) and `q = 4` Witness -/

section HyperovalMDSAndWitness

/-- Any linear code obtained from a hyperoval `H ⊆ PG(2, q)` is an MDS `[q + 2, 3, q]` code. -/
theorem isMDS_of_isPointSetCode_isHyperoval {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {H : Set (ℙ F (Fin 3 → F))}
    (hH : IsHyperoval F H) (hC : IsPointSetCode C H) :
    Fintype.card ι = Fintype.card F + 2 ∧ Module.finrank F C = 3 ∧
      (C : Set (ι → F)).hammingMinDist = Fintype.card F ∧ IsMDS C := by
  obtain ⟨hLen, hDim, hDist⟩ := hammingMinDist_pointSetCode_of_isArc hC (isArc_of_isHyperoval hH)
  have hDist' : (C : Set (ι → F)).hammingMinDist = Fintype.card F := by omega
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hDim; omega
  exact ⟨hLen, hDim, hDist', (isMDS_iff_of_ne_bot hC_ne).mpr (by rw [hDim, hDist', hLen]; omega)⟩

/-- Every hyperoval `H ⊆ PG(2, q)` defines a spanning point multiset, so `pointSetCode H` is
obtained from `H`. -/
theorem isPointSetCode_pointSetCode_of_isHyperoval {F : Type*} [Field F] [Fintype F]
    {H : Set (ℙ F (Fin 3 → F))} (hH : IsHyperoval F H) :
    IsPointSetCode (pointSetCode H) H := by
  refine isPointSetCode_pointSetCode fun L hL ↦ ?_
  rw [(isHyperoval_iff.mp hH).1]
  have hle := (isHyperoval_iff.mp hH).2 L (by omega)
  have := Fintype.one_lt_card (α := F); omega

private lemma isRegularHyperoval_image_projEquiv {F : Type*} [Field F]
    (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) {H : Set (ℙ F (Fin 3 → F))}
    (hH : IsRegularHyperoval F H) :
    IsRegularHyperoval F (Projectivization.map T.toLinearMap T.injective '' H) := by
  rw [isRegularHyperoval_iff] at hH ⊢
  obtain ⟨Q, ⟨hQ_rad, hQ_ker⟩, N, hN, rfl⟩ := hH
  let Q' : QuadraticForm F (Fin 3 → F) := Q.comp T.symm.toLinearMap
  have hQ'_polar (v w : Fin 3 → F) : Q'.polarBilin v w = Q.polarBilin (T.symm v) (T.symm w) := by
    simp [Q', QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, map_add]
  have hker_map : Q'.polarBilin.ker = Q.polarBilin.ker.map T.toLinearMap := by
    ext v; rw [LinearMap.mem_ker, Submodule.mem_map]; constructor
    · intro hv; refine ⟨T.symm v, LinearMap.mem_ker.mpr (LinearMap.ext fun w ↦ ?_),
        T.apply_symm_apply v⟩
      simpa [hQ'_polar] using LinearMap.congr_fun hv (T w)
    · rintro ⟨u, hu, rfl⟩; apply LinearMap.ext; intro w
      simpa [hQ'_polar] using LinearMap.congr_fun (LinearMap.mem_ker.mp hu) (T.symm w)
  have hQ'_rad : Q'.radical = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv ↦ by
    obtain ⟨hv1, hv2⟩ := QuadraticMap.mem_radical_iff'.mp hv
    have hv' : T.symm v ∈ Q.radical := QuadraticMap.mem_radical_iff'.mpr
      ⟨hv1, fun w ↦ by simpa [Q', map_add] using hv2 (T w)⟩
    rw [hQ_rad, Submodule.mem_bot] at hv'
    exact T.symm.injective (hv'.trans (map_zero T.symm).symm)
  have hQ'_rk : Module.rank F Q'.polarBilin.ker ≤ 1 := by
    rw [hker_map, (Submodule.equivMapOfInjective T.toLinearMap T.injective _).symm.rank_eq]
    exact hQ_ker
  let N' := Projectivization.map T.toLinearMap T.injective N
  have hN'_sub : N'.submodule = Q'.polarBilin.ker := by
    rw [hker_map, ← hN]
    induction N using Projectivization.ind with | h v hv =>
    change (Projectivization.map T.toLinearMap T.injective
      (Projectivization.mk F v hv)).submodule = _
    rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
      Submodule.map_span, Set.image_singleton]
  refine ⟨Q', ⟨hQ'_rad, hQ'_rk⟩, N', hN'_sub, Set.ext fun P' ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨P, hP | rfl, rfl⟩
    · refine Or.inl ?_
      rw [Set.mem_ofPred_eq, ← Projectivization.mk_rep P, Projectivization.map_mk,
        quadraticForm_rep_eq_zero_iff F Q']
      simpa [Q'] using hP
    · exact Or.inr rfl
  · rintro (hQ0 | rfl)
    · refine ⟨Projectivization.map T.symm.toLinearMap T.symm.injective P', Or.inl ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, ← Projectivization.mk_rep P', Projectivization.map_mk,
          quadraticForm_rep_eq_zero_iff F Q]
        exact hQ0
      · rw [← Projectivization.mk_rep P', Projectivization.map_mk, Projectivization.map_mk]
        congr 1; exact T.apply_symm_apply _
    · exact ⟨N, Or.inr rfl, rfl⟩

/-- If the same `[n, 3]` code `C` is obtained from both `H₁` and `H₂`, and `H₂` is a regular
hyperoval, then `H₁` is also a regular hyperoval. -/
theorem isRegularHyperoval_of_isPointSetCode_eq {F ι : Type*} [Field F] {C : LinearCode F ι}
    {H₁ H₂ : Set (ℙ F (Fin 3 → F))} (hC₁ : IsPointSetCode C H₁) (hC₂ : IsPointSetCode C H₂)
    (hReg : IsRegularHyperoval F H₂) : IsRegularHyperoval F H₁ := by
  obtain ⟨G₁, hG₁, hli₁, hcol₁, hbij₁⟩ := isPointSetCode_iff.mp hC₁
  obtain ⟨G₂, hG₂, hli₂, hcol₂, hbij₂⟩ := isPointSetCode_iff.mp hC₂
  let φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
    (hG₁.encodingEquiv hli₁).trans (hG₂.encodingEquiv hli₂).symm
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun r s ↦ φ (Pi.single r 1) s
  let N : Matrix (Fin 3) (Fin 3) F := Matrix.of fun r s ↦ φ.symm (Pi.single r 1) s
  have vec_eq (K : Matrix (Fin 3) (Fin 3) F) (g : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
      (hg : ∀ r s, K r s = g (Pi.single r 1) s) (a : Fin 3 → F) : a ᵥ* K = g a := by
    have ha : a = ∑ r : Fin 3, a r • Pi.single r (1 : F) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha]
    conv_rhs => rw [ha]
    simp only [Matrix.sum_vecMul, Matrix.smul_vecMul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (a r • ·) (funext fun s ↦ ?_)
    simp [Matrix.vecMul_apply, dotProduct, Pi.single_apply, hg r s]
  have hφ_vec : ∀ a, a ᵥ* M = φ a := vec_eq M φ.toLinearMap (fun _ _ ↦ rfl)
  have hφs_vec : ∀ a, a ᵥ* N = φ.symm a := vec_eq N φ.symm.toLinearMap (fun _ _ ↦ rfl)
  have hMN : M * N = 1 := by
    ext r s
    have h := congrFun (by rw [← Matrix.vecMul_vecMul, hφ_vec, hφs_vec]; simp :
      Pi.single r (1 : F) ᵥ* (M * N) = Pi.single r 1) s
    simpa [Matrix.vecMul_apply, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hNM : N * M = 1 := by
    ext r s
    have h := congrFun (by rw [← Matrix.vecMul_vecMul, hφs_vec, hφ_vec]; simp :
      Pi.single r (1 : F) ᵥ* (N * M) = Pi.single r 1) s
    simpa [Matrix.vecMul_apply, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hG₁_eq : M * G₂ = G₁ := by
    ext r j
    have heq : φ (Pi.single r 1) ᵥ* G₂ = Pi.single r (1 : F) ᵥ* G₁ := by
      rw [← LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply hG₂ hli₂,
        ← LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply hG₁ hli₁]
      exact congrArg Subtype.val ((hG₂.encodingEquiv hli₂).apply_symm_apply _)
    rw [← hφ_vec, Matrix.vecMul_vecMul] at heq
    simpa [Matrix.vecMul_apply, dotProduct, Pi.single_apply] using congrFun heq j
  let T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
    { toFun := (M *ᵥ ·), invFun := (N *ᵥ ·)
      left_inv := fun v ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
      right_inv := fun v ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
      map_add' := Matrix.mulVec_add M, map_smul' := fun a v ↦ Matrix.mulVec_smul M a v }
  have hcol_eq (j : ι) : T (G₂.col j) = G₁.col j := funext fun r ↦ congrFun (congrFun hG₁_eq r) j
  have hT_img : Projectivization.map T.toLinearMap T.injective '' H₂ = H₁ := by
    ext P; constructor
    · rintro ⟨Q, hQ, rfl⟩; obtain ⟨j, -, rfl⟩ := hbij₂.surjOn hQ
      rw [Projectivization.map_mk]
      exact (congrArg (· ∈ H₁) (show Projectivization.mk F (T.toLinearMap (G₂.col j)) _ =
        Projectivization.mk F (G₁.col j) (hcol₁ j) from by congr 1; exact hcol_eq j)).mpr
        (hbij₁.mapsTo (Set.mem_univ j))
    · intro hP; obtain ⟨j, -, rfl⟩ := hbij₁.surjOn hP
      refine ⟨Projectivization.mk F (G₂.col j) (hcol₂ j), hbij₂.mapsTo (Set.mem_univ j), ?_⟩
      rw [Projectivization.map_mk]; congr 1; exact hcol_eq j
  exact hT_img ▸ isRegularHyperoval_image_projEquiv T hReg

/-- **Problem 12.2 (Section 3)**: if `H ⊆ PG(2, q)` (`char F = 2`) is a hyperoval that
is not a regular hyperoval, then any point-set code `C` obtained from `H` is an MDS `[q + 2, 3, q]`
code that is **not** an extended cyclic code. -/
theorem not_isExtendedCyclicCode_of_isHyperoval_not_isRegularHyperoval {F ι : Type*}
    [Field F] [Fintype F] [CharP F 2] [Fintype ι] {C : LinearCode F ι}
    {H : Set (ℙ F (Fin 3 → F))} (hH : IsHyperoval F H) (hNotReg : ¬ IsRegularHyperoval F H)
    (hC : IsPointSetCode C H) : ¬ IsExtendedCyclicCode C := by
  classical
  let _ := Fintype.ofFinite (ℙ F (Fin 3 → F))
  intro hExt
  obtain ⟨hLen, hDim, hDist, _⟩ := isMDS_of_isPointSetCode_isHyperoval hH hC
  obtain ⟨H_reg, hReg, _, hC_reg, _⟩ := ext_mds_regular_hyperoval hExt hLen hDim hDist
  exact hNotReg (isRegularHyperoval_of_isPointSetCode_eq hC hC_reg hReg)

/-- General existence witness: over every finite field `F` of characteristic `2`, there exists an
extended cyclic `[q + 2, 3, q]` code satisfying all hypotheses of `ext_mds_regular_hyperoval`. -/
theorem exists_ext_mds_witness (F : Type*) [Field F] [Fintype F] [CharP F 2] [DecidableEq F] :
    ∃ C : LinearCode F (Fin (Fintype.card F + 2)),
      IsExtendedCyclicCode C ∧
      Fintype.card (Fin (Fintype.card F + 2)) = Fintype.card F + 2 ∧
      Module.finrank F C = 3 ∧
      (C : Set (Fin (Fintype.card F + 2) → F)).hammingMinDist = Fintype.card F := by
  obtain ⟨K, _, _, _, ξ, hKF, hξ, _⟩ := exists_quadratic_extension_char_two F
  obtain ⟨β, hβ_mem, hβ_bij⟩ := ding_exists_unitCircle_generator (F := F) hKF
  have hβ_range : Set.range (fun i : Fin (Fintype.card F + 1) ↦ β ^ (i : ℕ)) =
      unitCircle F K := by rw [← Set.image_univ]; exact hβ_bij.image_eq
  have hseq := ding_forward_sequence hKF hξ hβ_mem hβ_range
  have hext_dual := ding_dual_parityExtension_isExtendedCyclicCode hKF hξ hβ_mem hβ_range
  let D := (parityExtension
    (cyclicCodeOfGenPoly (Fintype.card F + 1) (minpoly F β))).euclideanDual
  have hcard_opt : Fintype.card (Option (Fin (Fintype.card F + 1))) = Fintype.card F + 2 := by
    rw [Fintype.card_option, Fintype.card_fin]
  let e : Fin (Fintype.card F + 2) ≃ Option (Fin (Fintype.card F + 1)) :=
    (Fintype.equivFinOfCardEq hcard_opt).symm
  let C : LinearCode F (Fin (Fintype.card F + 2)) := reindex D e
  have hperm : IsPermutationEquivalent C D := isPermutationEquivalent_reindex D e
  obtain ⟨n, C', hn_len, hC'_cyc, hD_perm⟩ := isExtendedCyclicCode_iff.mp hext_dual
  refine ⟨C, isExtendedCyclicCode_iff.mpr
    ⟨n, C', by rw [Fintype.card_fin, ← hcard_opt, hn_len], hC'_cyc, hperm.trans hD_perm⟩,
    Fintype.card_fin _, ?_, ?_⟩
  · rw [hperm.finrank_eq]; exact hseq.2.2.2.2.2.2.2.1.2.1
  · rw [hperm.hammingMinDist_eq]; exact hseq.2.2.2.2.2.2.2.1.2.2

/-- Non-vacuity witness at `q = 4` (`GaloisField 2 2`): constructs a concrete `[6, 3, 4]` extended
cyclic code over a field of order `4` satisfying all hypotheses of `ext_mds_regular_hyperoval`. -/
theorem exists_ext_mds_witness_q4 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (_ : DecidableEq F),
      Fintype.card F = 4 ∧
      ∃ C : LinearCode F (Fin 6),
        IsExtendedCyclicCode C ∧
        Fintype.card (Fin 6) = Fintype.card F + 2 ∧
        Module.finrank F C = 3 ∧
        (C : Set (Fin 6 → F)).hammingMinDist = Fintype.card F := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcardF : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]; norm_num
  obtain ⟨C, hExt, hLen, hDim, hDist⟩ := exists_ext_mds_witness (GaloisField 2 2)
  let e : Fin 6 ≃ Fin (Fintype.card (GaloisField 2 2) + 2) := finCongr (by rw [hcardF])
  let C' : LinearCode (GaloisField 2 2) (Fin 6) := reindex C e
  have hperm : IsPermutationEquivalent C' C := isPermutationEquivalent_reindex C e
  obtain ⟨n, D, hn_len, hD_cyc, hC_perm⟩ := isExtendedCyclicCode_iff.mp hExt
  refine ⟨GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance, hcardF,
    C', isExtendedCyclicCode_iff.mpr
      ⟨n, D, by rw [Fintype.card_fin]; omega, hD_cyc, hperm.trans hC_perm⟩,
    by rw [Fintype.card_fin, hcardF], ?_, ?_⟩
  · rw [hperm.finrank_eq, hDim]
  · rw [hperm.hammingMinDist_eq, hDist]

/-- Non-tautology witness at `q = 4`: there exists a `[6, 3]` linear code over `GaloisField 2 2`
that has minimum distance `1 ≠ 4` and is not MDS. -/
theorem exists_not_isMDS_fin_six_q4 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (_ : DecidableEq F),
      Fintype.card F = 4 ∧
      ∃ C : LinearCode F (Fin 6),
        Module.finrank F C = 3 ∧
        (C : Set (Fin 6 → F)).hammingMinDist ≠ Fintype.card F ∧
        ¬ IsMDS C := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let F := GaloisField 2 2
  have hcardF : Fintype.card F = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]; norm_num
  let v : Fin 3 → (Fin 6 → F) := fun r ↦ Pi.single (Fin.castAdd 3 r) (1 : F)
  let C : LinearCode F (Fin 6) := Submodule.span F (Set.range v)
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hr := congrFun hc (Fin.castAdd 3 r)
    rw [Finset.sum_apply, Finset.sum_eq_single r] at hr
    · simpa [v] using hr
    · intro x _ hx
      have hne : Fin.castAdd 3 r ≠ Fin.castAdd 3 x :=
        fun h ↦ hx (Fin.ext (congrArg Fin.val h).symm)
      simp [v, hne]
    · intro hr'; exact absurd (Finset.mem_univ r) hr'
  have hdim : Module.finrank F C = 3 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hv0_mem : v 0 ∈ C := Submodule.subset_span ⟨0, rfl⟩
  have hv0_ne : v 0 ≠ 0 :=
    fun h0 ↦ (one_ne_zero (α := F)) (by simpa [v] using congrFun h0 0)
  have hv0_wt : hammingNorm (v 0) = 1 := by
    rw [hammingNorm]
    have hflt : (Finset.univ.filter fun j : Fin 6 ↦ v 0 j ≠ 0) = {0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hj : j = 0
      · subst hj; simp [v]
      · simp [v, hj]
    rw [hflt, Finset.card_singleton]
  have hd_le := hv0_wt ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hv0_mem hv0_ne
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, hcardF, C, hdim, ?_, ?_⟩
  · rw [hcardF]; omega
  · rw [isMDS_iff_of_ne_bot hC_ne, hdim, Fintype.card_fin]; omega

end HyperovalMDSAndWitness

end Papers.arxiv_2012_09399

end
