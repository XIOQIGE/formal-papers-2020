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

public import Papers.arxiv_2012_09399.MaximalArcPolar

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Characterization of Extended Cyclic Maximal-Arc Codes (`arXiv:2012.09399`)

Formalizes the remainder of Section 4 (`sec-arcs`) of `main.tex` (`arXiv:2012.09399v2`) under
standard Lean axioms, building directly on `Papers.«arxiv-2012.09399».MaximalArcPolar`:

1. `ext_max_arc`: any extended cyclic `[(q + 1)(t - 1) + 1, 3, (q + 1)(t - 1) + 1 - t]` code
   (`1 < t < q`, `char F = 2`) with dual minimum distance `d^⊥ ≥ 3` is obtained from and
   monomially equivalent to a cyclic Denniston maximal arc of line parameter `t`.
2. `codenonprojective` and `three_le_hammingMinDist_euclideanDual_of_max_arc_params`: no extended
   cyclic code with these parameters has `d^⊥ = 2`, hence `d^⊥ ≥ 3` holds unconditionally
   (proved by factoring `M = orderOf γ⁻¹` as `M₁ * M₂` with `M₁ = gcd M (q + 1)` and
   `M₂ = M / M₁`).
3. `max_arc` (generalizing Theorem 3, `main.tex` L443–448): every extended cyclic
   `[qt - q + t, 3, qt - q]` code (`1 < t < q`, `char F = 2`) is obtained from and monomially
   equivalent to a cyclic Denniston maximal arc (without assuming `$q$ is a power of $t$`).
4. Concrete witnesses: `exists_max_arc_witness_q16_t4` (extended cyclic `[52, 3, 48]` code over
   `𝔽_16` with `d^⊥ = 3`) and `exists_not_isMaximalArc_fin52_q16` (non-maximal-arc `[52, 3]` code
   over `𝔽_16`).

## Main declarations

* `Papers.«arxiv-2012.09399».ext_max_arc`
* `Papers.«arxiv-2012.09399».codenonprojective`
* `Papers.«arxiv-2012.09399».three_le_hammingMinDist_euclideanDual_of_max_arc_params`
* `Papers.«arxiv-2012.09399».max_arc`
* `Papers.«arxiv-2012.09399».exists_max_arc_witness_q16_t4`
* `Papers.«arxiv-2012.09399».exists_not_isMaximalArc_fin52_q16`

## Source correspondence

* `main.tex` (`arXiv:2012.09399v2`): Section 4 (`sec-arcs`), Theorem 3 (`L443–448`).
  `max_arc` strictly generalizes Theorem 3 of `arXiv:2012.09399v2` by deriving that `$q$ is a
  power of $t$` rather than assuming it.
-/

public section

namespace Papers.arxiv_2012_09399

open Matrix Polynomial Set TauCeti
open scoped LinearAlgebra.Projectivization

/-! ### 1. Shared Arithmetic, Cyclic Roots, and Plane-Counting Helpers -/

section Helpers

private lemma odd_card_add_one' {F : Type*} [Field F] [Fintype F] [CharP F 2] :
    Odd (Fintype.card F + 1) := by
  obtain ⟨n, -, hcard⟩ := FiniteField.card F 2
  rw [hcard]
  exact (even_two.pow_of_ne_zero n.ne_zero).add_one

private lemma coprime_card_add_sub_one' {F : Type*} [Field F] [Fintype F] [CharP F 2] :
    Nat.Coprime (Fintype.card F + 1) (Fintype.card F - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (Fintype.card F + 1) (Fintype.card F - 1)
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hd1 := Nat.gcd_dvd_left (Fintype.card F + 1) (Fintype.card F - 1)
  have hd2 : (d : ℤ) ∣ 2 := by
    have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by zify [hq1]
    rw [show (2 : ℤ) = ((Fintype.card F : ℤ) + 1) - ((Fintype.card F : ℤ) - 1) by ring]
    exact dvd_sub (Int.natCast_dvd.mpr hd1) (hcast ▸ Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp hd2)
  obtain ⟨m, hm⟩ := (odd_card_add_one' (F := F)).of_dvd_nat hd1
  omega

private lemma parityExtension_ne_top_of_max_arc_params {F ι : Type*} [Field F] [Fintype F]
    {t : ℕ} (ht1 : 1 < t) (htq : t < Fintype.card F) {C : LinearCode F ι}
    (hDim : Module.finrank F C = 3) {N : ℕ} (hN : N = (Fintype.card F + 1) * (t - 1))
    {C' : LinearCode F (Fin N)} (hperm : IsPermutationEquivalent C (parityExtension C')) :
    parityExtension C' ≠ (⊤ : LinearCode F (Option (Fin N))) := by
  intro htop
  have hfr := congrArg (fun S : LinearCode F (Option (Fin N)) ↦ Module.finrank F S) htop
  rw [← hperm.finrank_eq, hDim, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_option, Fintype.card_fin, hN] at hfr
  have hq4 : 4 ≤ Fintype.card F + 1 := by omega
  have ht1' : 1 ≤ t - 1 := by omega
  have hN4 : 4 ≤ (Fintype.card F + 1) * (t - 1) := by nlinarith
  omega

private lemma orderOf_and_rootsOfUnity_eq_range {K : Type*} [Field K] [Finite K] {N : ℕ}
    (hN : 0 < N) {u₀ : Kˣ} (hu₀N : u₀ ^ N = 1)
    (hinj : Function.Injective fun i : Fin N ↦ (u₀ : K) ^ (i : ℕ)) :
    orderOf u₀ = N ∧
      {w : K | w ^ N = 1} = Set.range fun i : Fin N ↦ (u₀ : K) ^ (i : ℕ) := by
  have : NeZero N := ⟨hN.ne'⟩
  have : Finite (rootsOfUnity N K) := Subtype.finite
  have hord_le : orderOf u₀ ≤ N := Nat.le_of_dvd hN (orderOf_dvd_of_pow_eq_one hu₀N)
  have hord : orderOf u₀ = N := by
    by_contra hne
    have hlt : orderOf u₀ < N := lt_of_le_of_ne hord_le hne
    have hpow : (u₀ : K) ^ ((⟨orderOf u₀, hlt⟩ : Fin N) : ℕ) =
        (u₀ : K) ^ ((⟨0, hN⟩ : Fin N) : ℕ) := by
      dsimp only
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one u₀, Units.val_one, pow_zero]
    have heq := hinj (a₁ := ⟨orderOf u₀, hlt⟩) (a₂ := ⟨0, hN⟩) hpow
    have h0 : orderOf u₀ = 0 := congrArg Fin.val heq
    exact (orderOf_pos u₀).ne' h0
  have hsub : Subgroup.zpowers u₀ = rootsOfUnity N K :=
    Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr ((mem_rootsOfUnity N u₀).mpr hu₀N))
      ((card_rootsOfUnity K N).trans (by rw [Nat.card_zpowers, hord]))
  refine ⟨hord, ?_⟩
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hwN
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hN.ne'] at hwN; exact zero_ne_one hwN
    have hmem : Units.mk0 w hw0 ∈ Subgroup.zpowers u₀ := by
      rw [hsub, mem_rootsOfUnity]; exact Units.ext hwN
    obtain ⟨k, hk⟩ := hmem
    let r : ℕ := (k % (N : ℤ)).toNat
    have hr_lt : r < N := by
      have hNp : (0 : ℤ) < N := Int.natCast_pos.mpr hN
      have := Int.emod_lt_of_pos k hNp
      have := Int.emod_nonneg k hNp.ne'
      omega
    have hrem : (r : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
    have hpow_r : u₀ ^ r = Units.mk0 w hw0 := by
      rw [← hk, ← zpow_natCast, hrem]
      conv_rhs =>
        dsimp only
        rw [← Int.emod_add_mul_ediv k N, zpow_add, zpow_mul, zpow_natCast, hu₀N, one_zpow,
          mul_one]
    exact ⟨⟨r, hr_lt⟩, by simpa using congrArg Units.val hpow_r⟩
  · rintro ⟨i, rfl⟩
    rw [← pow_mul, mul_comm (i : ℕ) N, pow_mul,
      show (u₀ : K) ^ N = 1 from congrArg Units.val hu₀N, one_pow]

private lemma linesThrough_finite {F : Type*} [Field F] [Finite F] (P : ℙ F (Fin 3 → F)) :
    {L : Submodule F (Fin 3 → F) | Module.finrank F L = 2 ∧ P.submodule ≤ L}.Finite := by
  let _ := Fintype.ofFinite F
  exact Set.finite_of_ncard_ne_zero (by rw [ncard_lines_through_point]; positivity)

private lemma ncard_sdiff_singleton_eq_sum_lines {F : Type*} [Field F] [Finite F]
    (P : ℙ F (Fin 3 → F)) (S : Set (ℙ F (Fin 3 → F))) :
    (S \ {P}).ncard = ∑ L ∈ (linesThrough_finite P).toFinset,
      ({Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ L} \ {P}).ncard := by
  let _ := Fintype.ofFinite F
  classical
  let sP := (linesThrough_finite P).toFinset
  let f : Submodule F (Fin 3 → F) → Finset (ℙ F (Fin 3 → F)) := fun L ↦
    ({Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ L} \ {P}).toFinite.toFinset
  have hpart : (S \ {P}).toFinite.toFinset = sP.biUnion f := by
    ext Q
    simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_biUnion, sP, f]
    exact ⟨fun ⟨hQS, hQP⟩ ↦ let ⟨L, hL, _⟩ := exists_unique_line_of_ne (Ne.symm hQP)
      ⟨L, ⟨hL.1, hL.2.1⟩, ⟨hQS, hL.2.2⟩, hQP⟩, fun ⟨_, _, ⟨hQS, _⟩, hQP⟩ ↦ ⟨hQS, hQP⟩⟩
  have hdisj : (sP : Set (Submodule F (Fin 3 → F))).PairwiseDisjoint f := by
    intro L₁ hL₁ L₂ hL₂ hne
    refine Finset.disjoint_left.mpr fun Q hQ₁ hQ₂ ↦ ?_
    simp only [f, Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff] at hQ₁ hQ₂
    simp only [Finset.mem_coe, sP, Set.Finite.mem_toFinset] at hL₁ hL₂
    obtain ⟨_, _, huniq⟩ := exists_unique_line_of_ne (Ne.symm hQ₁.2)
    exact hne ((huniq L₁ ⟨hL₁.1, hL₁.2, hQ₁.1.2⟩).trans (huniq L₂ ⟨hL₂.1, hL₂.2, hQ₂.1.2⟩).symm)
  rw [Set.ncard_eq_toFinset_card (S \ {P}) (Set.toFinite _), hpart, Finset.card_biUnion hdisj]
  simp_rw [f, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  exact Finset.sum_congr (by ext; simp [sP]) fun _ _ ↦ rfl

private lemma multisetOfCols_apply_eq' {F ι : Type*} [Field F] [Fintype ι] {k : ℕ}
    [DecidableEq (ℙ F (Fin k → F))] {G : Matrix (Fin k) ι F}
    (hcol : ∀ j : ι, G.col j ≠ 0) (P : ℙ F (Fin k → F)) :
    multisetOfCols G P =
      (Finset.univ.filter fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j) = P).card := by
  rw [multisetOfCols_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hcol j, h⟩⟩

end Helpers

/-! ### 2. Projective Maximal-Arc Codes (`d^⊥ ≥ 3`) -/

section ExtMaxArc

/-- Over `𝔽_q` (`char F = 2`, `1 < t < q`), any extended cyclic `[N + 1, 3, N + 1 - t]` code `C`
(`N = (q + 1)(t - 1)`) with Euclidean dual minimum distance `d^⊥ ≥ 3` is obtained from and
monomially equivalent to a cyclic Denniston maximal arc of line parameter `t`. -/
theorem ext_max_arc {F ι : Type*} [Field F] [Fintype F] [CharP F 2] [DecidableEq F]
    [Fintype ι] {t : ℕ} (ht1 : 1 < t)
    (htq : t < Fintype.card F) {C : LinearCode F ι} (hExt : IsExtendedCyclicCode C)
    (hLen : Fintype.card ι = (Fintype.card F + 1) * (t - 1) + 1)
    (hDim : Module.finrank F C = 3)
    (hDist : (C : Set (ι → F)).hammingMinDist =
      (Fintype.card F + 1) * (t - 1) + 1 - t)
    (hDual3 : 3 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    ∃ H : Set (ℙ F (Fin 3 → F)),
      IsCyclicDennistonMaximalArc F t H ∧
        IsMaximalArc F ((Fintype.card F + 1) * (t - 1) + 1) t H ∧
        IsPointSetCode C H ∧
        IsMonomialEquivalent C (pointSetCode H) := by
  let N := (Fintype.card F + 1) * (t - 1)
  have hN_pos : 0 < N := mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt ht1)
  obtain ⟨hodd_N, K, _, _, _, ξ, hKF, hξ, γ, C', hγ_pow, _, hperm, hext_gen, hext_li⟩ :=
    polar_rep_of_max_arc_params ht1 htq hExt hLen hDim hDist
  have hExt_ne_top : parityExtension C' ≠ (⊤ : LinearCode F (Option (Fin N))) :=
    parityExtension_ne_top_of_max_arc_params ht1 htq hDim rfl hperm
  let G : Matrix (Fin 3) (Option (Fin N)) F := extPolarEvalMatrix hξ hKF N γ⁻¹
  have hG_gen : LinearCode.IsGeneratorMatrix (parityExtension C') G :=
    (LinearCode.isGeneratorMatrix_def (parityExtension C') G).mpr hext_gen.symm
  have hExtDual3 :
      3 ≤ ((parityExtension C').euclideanDual : Set (Option (Fin N) → F)).hammingMinDist := by
    rwa [← hperm.euclideanDual.hammingMinDist_eq]
  obtain ⟨hcol, hinj_mk⟩ :=
    (isProjective_iff_three_le_hammingMinDist_euclideanDual hExt_ne_top hG_gen).mpr hExtDual3
  have hinj_pow : Function.Injective fun i : Fin N ↦ γ⁻¹ ^ (i : ℕ) := by
    intro i₁ i₂ h
    have hmk : Projectivization.mk F (G.col (some i₁)) (hcol (some i₁)) =
        Projectivization.mk F (G.col (some i₂)) (hcol (some i₂)) := by
      rw [mk_extPolarEvalMatrix_col_some hξ hKF N γ⁻¹ i₁,
        mk_extPolarEvalMatrix_col_some hξ hKF N γ⁻¹ i₂]
      exact congrArg (affineToProj3 hξ hKF) h
    have hsome := hinj_mk hmk
    injection hsome
  have hγ0 : γ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow hN_pos.ne'] at hγ_pow)
  let u₀ : Kˣ := Units.mk0 γ⁻¹ (inv_ne_zero hγ0)
  have hu₀N : u₀ ^ N = 1 := Units.ext <| by
    dsimp [u₀]
    rw [inv_pow, show γ ^ N = 1 from hγ_pow, inv_one]
  obtain ⟨hord, hset_pow⟩ := orderOf_and_rootsOfUnity_eq_range hN_pos hu₀N
    (by simpa [u₀] using hinj_pow)
  let H : Set (ℙ F (Fin 3 → F)) := affineToProj3 hξ hKF '' insert (0 : K) {w : K | w ^ N = 1}
  have hnone := mk_extPolarEvalMatrix_col_none hξ hKF N γ⁻¹
  have hsome (i : Fin N) := mk_extPolarEvalMatrix_col_some hξ hKF N γ⁻¹ i
  have hbij : Set.BijOn (fun j : Option (Fin N) ↦ Projectivization.mk F (G.col j) (hcol j))
      Set.univ H := by
    refine ⟨fun j _ ↦ ?_, fun j₁ _ j₂ _ h ↦ hinj_mk h, fun P hP ↦ ?_⟩
    · cases j with
      | none =>
        refine ⟨0, Or.inl rfl, ?_⟩
        change _ = Projectivization.mk F (G.col none) (hcol none)
        exact hnone.symm
      | some i =>
        refine ⟨γ⁻¹ ^ (i : ℕ), Or.inr ?_, ?_⟩
        · change (γ⁻¹ ^ (i : ℕ)) ^ N = 1
          rw [← pow_mul, mul_comm (i : ℕ) N, pow_mul, inv_pow, hγ_pow, inv_one, one_pow]
        · change _ = Projectivization.mk F (G.col (some i)) (hcol (some i))
          exact (hsome i).symm
    · obtain ⟨w, hw, rfl⟩ := hP
      rcases hw with rfl | hwN
      · exact ⟨none, Set.mem_univ _, hnone⟩
      · have hw_rng : w ∈ Set.range fun i : Fin N ↦ (u₀ : K) ^ (i : ℕ) := hset_pow ▸ hwN
        obtain ⟨i, rfl⟩ := hw_rng
        exact ⟨some i, Set.mem_univ _, by simpa [u₀] using hsome i⟩
  have hPtExt : IsPointSetCode (parityExtension C') H :=
    isPointSetCode_iff.mpr ⟨G, hG_gen, hext_li, hcol, hbij⟩
  have hPtC : IsPointSetCode C H := isPointSetCode_of_isMonomialEquivalent
    hperm.isMonomialEquivalent hPtExt
  have ht_lt_len : t < Fintype.card ι := by
    rw [hLen]
    have hmul : 2 * (t - 1) ≤ (Fintype.card F + 1) * (t - 1) :=
      Nat.mul_le_mul_right _ (by have := Fintype.one_lt_card (α := F); omega)
    omega
  have hArc : IsArc F (N + 1) t H := by
    have hA := isArc_of_isPointSetCode hPtC ht_lt_len (by rw [hLen, hDist])
    rwa [hLen] at hA
  have hMax : IsMaximalArc F (N + 1) t H := isMaximalArc_iff.mpr ⟨hArc, rfl⟩
  have ht_dvd_q : t ∣ Fintype.card F := dvd_card_of_isMaximalArc hMax ht1.le htq
  have ht1_dvd_q1 : (t - 1) ∣ (Fintype.card F - 1) := by
    let _ := Classical.decEq K
    have hdvd_Ku : orderOf u₀ ∣ Fintype.card Kˣ := orderOf_dvd_card
    have hKu : Fintype.card Kˣ = (Fintype.card F + 1) * (Fintype.card F - 1) := by
      have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [Fintype.card_units, card_eq_sq_of_finrank_two hKF]
      zify [hq1, Nat.one_le_pow 2 (Fintype.card F) hq1]
      ring
    rw [hord, hKu] at hdvd_Ku
    exact (Nat.mul_dvd_mul_iff_left (Nat.succ_pos (Fintype.card F))).mp hdvd_Ku
  obtain ⟨F₀, hF₀_card⟩ := exists_subfield_of_card_dvd_of_sub_one_dvd ht1 ht_dvd_q ht1_dvd_q1
  have hCycArc : IsCyclicDennistonMaximalArc F t H := by
    have hpol := isCyclicDennistonMaximalArc_polar hKF hξ F₀
    rwa [hF₀_card] at hpol
  exact ⟨H, hCycArc, hMax, hPtC, isMonomialEquivalent_pointSetCode_of_isPointSetCode hPtC⟩

end ExtMaxArc

/-! ### 3. Unconditional `d^⊥ ≥ 3` and Generalized Theorem 3 -/

section CodeNonprojectiveAndMaxArc

private lemma fiber_zpowers_card {K : Type*} [Field K] [DecidableEq K] {M d N : ℕ} (hM : 0 < M)
    (hMd : M * d = N) {u₀ : Kˣ} (hord : orderOf u₀ = M) {u : Kˣ}
    (hu : u ∈ Subgroup.zpowers u₀) :
    (Finset.univ.filter fun i : Fin N ↦ (u₀ : K) ^ (i : ℕ) = (u : K)).card = d := by
  obtain ⟨k, hk⟩ := hu
  let r : ℕ := (k % (M : ℤ)).toNat
  have hr_lt : r < M := by
    have hMp : (0 : ℤ) < M := Int.natCast_pos.mpr hM
    have := Int.emod_lt_of_pos k hMp
    have := Int.emod_nonneg k hMp.ne'
    omega
  have hrem : (r : ℤ) = k % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
  have hu₀M : u₀ ^ M = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hur : u₀ ^ r = u := by
    rw [← hk, ← zpow_natCast, hrem]
    conv_rhs =>
      dsimp only
      rw [← Int.emod_add_mul_ediv k M, zpow_add, zpow_mul, zpow_natCast, hu₀M, one_zpow, mul_one]
  have hmod_iff (i : Fin N) : (u₀ : K) ^ (i : ℕ) = (u : K) ↔ (i : ℕ) % M = r := by
    rw [← hur, ← Units.val_pow_eq_pow_val, Units.val_inj]
    constructor
    · intro hi
      have hi_mod : u₀ ^ ((i : ℕ) % M) = u₀ ^ r := by
        have hdiv := Nat.div_add_mod (i : ℕ) M
        calc u₀ ^ ((i : ℕ) % M)
            = (u₀ ^ M) ^ ((i : ℕ) / M) * u₀ ^ ((i : ℕ) % M) := by
              rw [hu₀M, one_pow, one_mul]
          _ = u₀ ^ (i : ℕ) := by rw [← pow_mul, ← pow_add, hdiv]
          _ = u₀ ^ r := hi
      have hinj_le : ∀ a b : ℕ, a ≤ b → b < M → u₀ ^ a = u₀ ^ b → a = b := by
        intro a b hle hb hab
        have hmul : u₀ ^ a * u₀ ^ (b - a) = u₀ ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact hab.symm
        have hdvd := hord ▸ orderOf_dvd_of_pow_eq_one (mul_left_cancel hmul)
        have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega : b - a < M)
        omega
      rcases le_total ((i : ℕ) % M) r with hle | hle
      · exact hinj_le _ _ hle hr_lt hi_mod
      · exact (hinj_le _ _ hle (Nat.mod_lt _ hM) hi_mod.symm).symm
    · intro hmod
      have hdiv := Nat.div_add_mod (i : ℕ) M
      calc u₀ ^ (i : ℕ) = (u₀ ^ M) ^ ((i : ℕ) / M) * u₀ ^ ((i : ℕ) % M) := by
            rw [← pow_mul, ← pow_add, hdiv]
        _ = u₀ ^ r := by rw [hu₀M, one_pow, one_mul, hmod]
  rw [Finset.card_bij (t := (Finset.univ : Finset (Fin d)))
      (fun (i : Fin N) _ ↦ ⟨(i : ℕ) / M, by
        have hiN : (i : ℕ) < M * d := hMd.symm ▸ i.2
        have hmul_le : M * ((i : ℕ) / M) ≤ (i : ℕ) := Nat.mul_div_le (i : ℕ) M
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul_le hiN)⟩)]
  · exact Fintype.card_fin d
  · intro i _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ heq
    have hm₁ := (hmod_iff i₁).mp (Finset.mem_filter.mp hi₁).2
    have hm₂ := (hmod_iff i₂).mp (Finset.mem_filter.mp hi₂).2
    have hdiv_eq : (i₁ : ℕ) / M = (i₂ : ℕ) / M := congrArg Fin.val heq
    exact Fin.ext (by
      rw [← Nat.div_add_mod (i₁ : ℕ) M, ← Nat.div_add_mod (i₂ : ℕ) M, hdiv_eq, hm₁, hm₂])
  · intro k _
    have hltN : M * (k : ℕ) + r < N := by
      have hk1 : (k : ℕ) + 1 ≤ d := k.2
      calc M * (k : ℕ) + r < M * (k : ℕ) + M := Nat.add_lt_add_left hr_lt _
        _ = M * ((k : ℕ) + 1) := by ring
        _ ≤ M * d := Nat.mul_le_mul_left M hk1
        _ = N := hMd
    refine ⟨⟨M * (k : ℕ) + r, hltN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hmod_iff]
      dsimp only
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr_lt]
    · ext
      dsimp only
      rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hr_lt, add_zero]

private lemma affineToProj3_submodule_le_joinLine_zero_one_iff {F K : Type*} [Field F] [Field K]
    [Algebra F K] {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2)
    (w : K) :
    (affineToProj3 hξ hKF w).submodule ≤
        (Projectivization.joinLine (affineToProj3 hξ hKF 0) (affineToProj3 hξ hKF 1)).submodule ↔
      w ∈ Set.range (algebraMap F K) := by
  have hL_eq : (Projectivization.joinLine (affineToProj3 hξ hKF 0)
      (affineToProj3 hξ hKF 1)).submodule =
      (affineToProj3 hξ hKF 0).submodule ⊔ (affineToProj3 hξ hKF 1).submodule :=
    Projectivization.submodule_joinLine (affineToProj3 hξ hKF 0) (affineToProj3 hξ hKF 1)
  have hsub (z : K) :
      (affineToProj3 hξ hKF z).submodule = F ∙ kfLinearEquiv hξ hKF (z, 1) := by
    rw [affineToProj3_def, affineFieldPoint_def, kfProjEquiv_mk, Projectivization.submodule_mk]
  rw [hL_eq, hsub w, hsub 0, hsub 1, Submodule.span_singleton_le_iff_mem]
  constructor
  · intro hw
    obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have hpair : a • ((0 : K), (1 : F)) + b • ((1 : K), (1 : F)) = (w, (1 : F)) :=
      (kfLinearEquiv hξ hKF).injective (by rw [map_add, map_smul, map_smul]; exact hsum)
    have hfst : algebraMap F K b = w := by
      have h1 := congrArg Prod.fst hpair
      change a • (0 : K) + b • (1 : K) = w at h1
      rwa [smul_zero, zero_add, Algebra.smul_def, mul_one] at h1
    exact ⟨b, hfst⟩
  · rintro ⟨c, rfl⟩
    have hpair : (1 - c) • ((0 : K), (1 : F)) + c • ((1 : K), (1 : F)) =
        (algebraMap F K c, (1 : F)) := by
      ext <;> simp [Algebra.smul_def]
    have heq := congrArg (kfLinearEquiv hξ hKF) hpair
    rw [map_add, map_smul, map_smul] at heq
    rw [← heq]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ (1 - c)
      (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))

/-- There is no extended cyclic `[(q + 1)(t - 1) + 1, 3, (q + 1)(t - 1) + 1 - t]` code over
`𝔽_q` (`char F = 2`, `1 < t < q`) with Euclidean dual minimum distance `d^⊥ = 2`. -/
theorem codenonprojective {F ι : Type*} [Field F] [Fintype F] [CharP F 2] [DecidableEq F]
    [Fintype ι] {t : ℕ} (ht1 : 1 < t) (htq : t < Fintype.card F) {C : LinearCode F ι}
    (hExt : IsExtendedCyclicCode C)
    (hLen : Fintype.card ι = (Fintype.card F + 1) * (t - 1) + 1)
    (hDim : Module.finrank F C = 3)
    (hDist : (C : Set (ι → F)).hammingMinDist =
      (Fintype.card F + 1) * (t - 1) + 1 - t)
    (hDual2 : (C.euclideanDual : Set (ι → F)).hammingMinDist = 2) : False := by
  classical
  let q := Fintype.card F
  let N := (q + 1) * (t - 1)
  have hN_pos : 0 < N := mul_pos (Nat.succ_pos q) (Nat.sub_pos_of_lt ht1)
  have hq1 : 1 < q := Fintype.one_lt_card
  obtain ⟨_, K, _, _, _, ξ, hKF, hξ, γ, C', hγ_pow, hγ_notF, hperm, hext_gen, hext_li⟩ :=
    polar_rep_of_max_arc_params ht1 htq hExt hLen hDim hDist
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have hExt_ne_top : parityExtension C' ≠ (⊤ : LinearCode F (Option (Fin N))) :=
    parityExtension_ne_top_of_max_arc_params ht1 htq hDim rfl hperm
  let G : Matrix (Fin 3) (Option (Fin N)) F := extPolarEvalMatrix hξ hKF N γ⁻¹
  have hG_gen : LinearCode.IsGeneratorMatrix (parityExtension C') G :=
    (LinearCode.isGeneratorMatrix_def (parityExtension C') G).mpr hext_gen.symm
  have hExtDual2 :
      ((parityExtension C').euclideanDual : Set (Option (Fin N) → F)).hammingMinDist = 2 := by
    rw [← hperm.euclideanDual.hammingMinDist_eq, hDual2]
  have hcol : ∀ j : Option (Fin N), G.col j ≠ 0 := extPolarEvalMatrix_col_ne_zero hξ hKF N γ⁻¹
  have hnot_inj :
      ¬ Function.Injective (fun j : Option (Fin N) ↦ Projectivization.mk F (G.col j) (hcol j)) :=
    fun hinj ↦ by
      have h3 := (isProjective_iff_three_le_hammingMinDist_euclideanDual hExt_ne_top hG_gen).mp
        ⟨hcol, hinj⟩
      rw [hExtDual2] at h3
      omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨j₁, j₂, hj_eq, hj_ne⟩ := hnot_inj
  have hnone := mk_extPolarEvalMatrix_col_none hξ hKF N γ⁻¹
  have hsome (i : Fin N) := mk_extPolarEvalMatrix_col_some hξ hKF N γ⁻¹ i
  have hγ0 : γ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow hN_pos.ne'] at hγ_pow)
  have hex_dup : ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ γ⁻¹ ^ (i₁ : ℕ) = γ⁻¹ ^ (i₂ : ℕ) := by
    rcases j₁ with _ | i₁ <;> rcases j₂ with _ | i₂
    · exact absurd rfl hj_ne
    · change Projectivization.mk F (G.col none) _ =
        Projectivization.mk F (G.col (some i₂)) _ at hj_eq
      rw [hnone, hsome] at hj_eq
      exact absurd (affineToProj3_injective hξ hKF hj_eq).symm
        (pow_ne_zero _ (inv_ne_zero hγ0))
    · change Projectivization.mk F (G.col (some i₁)) _ =
        Projectivization.mk F (G.col none) _ at hj_eq
      rw [hsome, hnone] at hj_eq
      exact absurd (affineToProj3_injective hξ hKF hj_eq)
        (pow_ne_zero _ (inv_ne_zero hγ0))
    · change Projectivization.mk F (G.col (some i₁)) _ =
        Projectivization.mk F (G.col (some i₂)) _ at hj_eq
      rw [hsome, hsome] at hj_eq
      exact ⟨i₁, i₂, fun h ↦ hj_ne (congrArg some h), affineToProj3_injective hξ hKF hj_eq⟩
  obtain ⟨i₁, i₂, hi_ne, hi_eq⟩ := hex_dup
  let u₀ : Kˣ := Units.mk0 γ⁻¹ (inv_ne_zero hγ0)
  let M : ℕ := orderOf u₀
  have hM_pos : 0 < M := orderOf_pos u₀
  have hu₀N : u₀ ^ N = 1 := Units.ext <| by
    dsimp [u₀]
    rw [inv_pow, show γ ^ N = 1 from hγ_pow, inv_one]
  have hM_dvd_N : M ∣ N := orderOf_dvd_of_pow_eq_one hu₀N
  have hM_gt1 : 1 < M := by
    refine Nat.lt_of_le_of_ne hM_pos fun h1 ↦ ?_
    have hu1 : u₀ = 1 := orderOf_eq_one_iff.mp h1.symm
    have hγ1 : γ = 1 := by
      have hinv1 : γ⁻¹ = 1 := by simpa [u₀] using congrArg Units.val hu1
      simpa using inv_eq_one.mp hinv1
    exact hγ_notF ⟨1, by rw [map_one, hγ1]⟩
  have hM_lt_N : M < N := by
    have hval : (i₁ : ℕ) ≠ (i₂ : ℕ) := fun h ↦ hi_ne (Fin.ext h)
    have hu_eq : u₀ ^ (i₁ : ℕ) = u₀ ^ (i₂ : ℕ) := Units.ext (by simpa [u₀] using hi_eq)
    have hstep : ∀ a b : ℕ, a < b → b < N → u₀ ^ a = u₀ ^ b → M < N := fun a b hab hb heq ↦ by
      have hmul : u₀ ^ a * u₀ ^ (b - a) = u₀ ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hab.le, mul_one]; exact heq.symm
      exact lt_of_le_of_lt (Nat.le_of_dvd (by omega)
        (orderOf_dvd_of_pow_eq_one (mul_left_cancel hmul))) (by omega)
    rcases lt_or_gt_of_ne hval with h12 | h21
    · exact hstep i₁ i₂ h12 i₂.2 hu_eq
    · exact hstep i₂ i₁ h21 i₁.2 hu_eq.symm
  let d : ℕ := N / M
  have hMd : M * d = N := Nat.mul_div_cancel' hM_dvd_N
  have hd_ge2 : 2 ≤ d := by
    by_contra hd1
    have : d ≤ 1 := by omega
    have : M * d ≤ M := by nlinarith
    omega
  have hM_dvd_q2 : M ∣ (q + 1) * (q - 1) := by
    have hKu : u₀ ^ (Fintype.card K - 1) = 1 :=
      Units.ext (by simp [FiniteField.pow_card_sub_one_eq_one (u₀ : K) u₀.ne_zero])
    have hprod : Fintype.card K - 1 = (q + 1) * (q - 1) := by
      rw [card_eq_sq_of_finrank_two hKF]
      change q ^ 2 - 1 = (q + 1) * (q - 1)
      zify [hq1.le, Nat.one_le_pow 2 q hq1.le]
      ring
    rw [hprod] at hKu
    exact orderOf_dvd_of_pow_eq_one hKu
  let M₁ : ℕ := Nat.gcd M (q + 1)
  let M₂ : ℕ := M / M₁
  have hM₁_dvd_M : M₁ ∣ M := Nat.gcd_dvd_left M (q + 1)
  have hM₁_dvd_q1 : M₁ ∣ q + 1 := Nat.gcd_dvd_right M (q + 1)
  have hM₁_pos : 0 < M₁ := Nat.gcd_pos_of_pos_left (q + 1) hM_pos
  have hM_fac : M₁ * M₂ = M := Nat.mul_div_cancel' hM₁_dvd_M
  have hM₂_pos : 0 < M₂ := Nat.div_pos (Nat.le_of_dvd hM_pos hM₁_dvd_M) hM₁_pos
  have hM₂_dvd_q1' : M₂ ∣ q - 1 := by
    have hcop_div : Nat.Coprime M₂ ((q + 1) / M₁) :=
      Nat.coprime_div_gcd_div_gcd hM₁_pos
    have hmul_dvd : M₁ * M₂ ∣ M₁ * (((q + 1) / M₁) * (q - 1)) := by
      rw [hM_fac, ← mul_assoc, Nat.mul_div_cancel' hM₁_dvd_q1]
      exact hM_dvd_q2
    have hdiv_dvd : M₂ ∣ ((q + 1) / M₁) * (q - 1) :=
      (Nat.mul_dvd_mul_iff_left hM₁_pos).mp hmul_dvd
    exact hcop_div.dvd_of_dvd_mul_left hdiv_dvd
  have hcop_M₁₂ : Nat.Coprime M₁ M₂ :=
    (coprime_card_add_sub_one' (F := F)).coprime_dvd_left hM₁_dvd_q1 |>.coprime_dvd_right
      hM₂_dvd_q1'
  let H₁ : Subgroup Kˣ := Subgroup.zpowers (u₀ ^ M₂)
  let H₂ : Subgroup Kˣ := Subgroup.zpowers (u₀ ^ M₁)
  have hM₂_dvd_M : M₂ ∣ orderOf u₀ := show M₂ ∣ M from hM_fac ▸ dvd_mul_left M₂ M₁
  have hM₁_dvd_M' : M₁ ∣ orderOf u₀ := hM₁_dvd_M
  have hord_H₁ : orderOf (u₀ ^ M₂) = M₁ := by
    rw [orderOf_pow_of_dvd hM₂_pos.ne' hM₂_dvd_M]
    exact show M / M₂ = M₁ by rw [← hM_fac, Nat.mul_div_cancel _ hM₂_pos]
  have hord_H₂ : orderOf (u₀ ^ M₁) = M₂ := by
    rw [orderOf_pow_of_dvd hM₁_pos.ne' hM₁_dvd_M']
  have hcard_H₁ : Nat.card H₁ = M₁ := by rw [Nat.card_zpowers, hord_H₁]
  have hcard_H₂ : Nat.card H₂ = M₂ := by rw [Nat.card_zpowers, hord_H₂]
  have hH₁_uc : ∀ s ∈ H₁, ((s : Kˣ) : K) ∈ unitCircle F K := by
    rintro s ⟨k, rfl⟩
    rw [mem_unitCircle_iff_pow hKF]
    have hpowM₁ : (u₀ ^ M₂) ^ M₁ = 1 := by
      rw [← pow_mul, mul_comm M₂ M₁, hM_fac, ← show orderOf u₀ = M from rfl, pow_orderOf_eq_one]
    have hsM₁ : ((u₀ ^ M₂) ^ k) ^ M₁ = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm k M₁,
      zpow_mul, zpow_natCast, hpowM₁, one_zpow]
    obtain ⟨c, hc⟩ := hM₁_dvd_q1
    have hs_q1 : ((u₀ ^ M₂) ^ k) ^ (q + 1) = 1 := by
      rw [hc, pow_mul, hsM₁, one_pow]
    simpa using congrArg Units.val hs_q1
  have hH₂_base : ∀ h ∈ H₂, ((h : Kˣ) : K) ∈ Set.range (algebraMap F K) := by
    rintro h ⟨k, rfl⟩
    have hpowM₂ : (u₀ ^ M₁) ^ M₂ = 1 := by
      rw [← pow_mul, hM_fac, ← show orderOf u₀ = M from rfl, pow_orderOf_eq_one]
    have hhM₂ : ((u₀ ^ M₁) ^ k) ^ M₂ = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm k M₂,
      zpow_mul, zpow_natCast, hpowM₂, one_zpow]
    obtain ⟨c, hc⟩ := hM₂_dvd_q1'
    have hh_q1 : ((u₀ ^ M₁) ^ k) ^ (q - 1) = 1 := by
      rw [hc, pow_mul, hhM₂, one_pow]
    have hh_q : ((u₀ ^ M₁) ^ k) ^ q = (u₀ ^ M₁) ^ k := by
      rw [← Nat.sub_add_cancel hq1.le, pow_succ, hh_q1, one_mul]
    refine (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp ?_
    have hval := congrArg Units.val hh_q
    rw [Units.val_pow_eq_pow_val] at hval
    exact hval
  have hH₁_le : H₁ ≤ Subgroup.zpowers u₀ :=
    Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers u₀) M₂)
  have hH₂_le : H₂ ≤ Subgroup.zpowers u₀ :=
    Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers u₀) M₁)
  let φ : H₁ × H₂ → Subgroup.zpowers u₀ := fun ⟨s, h⟩ ↦
    ⟨(s : Kˣ) * (h : Kˣ), Subgroup.mul_mem _ (hH₁_le s.2) (hH₂_le h.2)⟩
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨?_, ?_⟩
    · rintro ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ heq
      have hmul : (s₁ : Kˣ) * (h₁ : Kˣ) = (s₂ : Kˣ) * (h₂ : Kˣ) := congrArg Subtype.val heq
      let z : Kˣ := (s₂ : Kˣ)⁻¹ * (s₁ : Kˣ)
      have hz_eq : z = (h₂ : Kˣ) * (h₁ : Kˣ)⁻¹ := by
        dsimp [z]
        rw [← inv_mul_cancel_left (s₂ : Kˣ) ((h₂ : Kˣ) * (h₁ : Kˣ)⁻¹), ← mul_assoc (s₂ : Kˣ),
          ← hmul, mul_assoc (s₁ : Kˣ), mul_inv_cancel, mul_one]
      have hz₁ : z ∈ H₁ := H₁.mul_mem (H₁.inv_mem s₂.2) s₁.2
      have hz₂ : z ∈ H₂ := hz_eq ▸ H₂.mul_mem h₂.2 (H₂.inv_mem h₁.2)
      have hzM₁ : z ^ M₁ = 1 := by
        obtain ⟨k, hk⟩ := hz₁
        have hpowM₁ : (u₀ ^ M₂) ^ M₁ = 1 := by
          rw [← pow_mul, mul_comm M₂ M₁, hM_fac, ← show orderOf u₀ = M from rfl,
            pow_orderOf_eq_one]
        rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm k M₁, zpow_mul, zpow_natCast, hpowM₁,
          one_zpow]
      have hzM₂ : z ^ M₂ = 1 := by
        obtain ⟨k, hk⟩ := hz₂
        have hpowM₂ : (u₀ ^ M₁) ^ M₂ = 1 := by
          rw [← pow_mul, hM_fac, ← show orderOf u₀ = M from rfl, pow_orderOf_eq_one]
        rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm k M₂, zpow_mul, zpow_natCast, hpowM₂,
          one_zpow]
      have hz1 : orderOf z = 1 := Nat.dvd_one.mp (hcop_M₁₂.gcd_eq_one ▸
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hzM₁) (orderOf_dvd_of_pow_eq_one hzM₂))
      have hz_one : z = 1 := orderOf_eq_one_iff.mp hz1
      exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp hz_one).symm)
        (Subtype.ext (mul_inv_eq_one.mp (hz_eq ▸ hz_one)).symm)
    · rw [Fintype.card_prod, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
        Fintype.card_eq_nat_card, hcard_H₁, hcard_H₂, Nat.card_zpowers, hM_fac]
  let ℋ_K : Set K := {w : K | ∃ u ∈ Subgroup.zpowers u₀, (u : K) = w}
  let ℋ : Set (ℙ F (Fin 3 → F)) := affineToProj3 hξ hKF '' insert (0 : K) ℋ_K
  let P₀ : ℙ F (Fin 3 → F) := affineToProj3 hξ hKF 0
  have h0_not_ℋK : (0 : K) ∉ ℋ_K := by
    rintro ⟨u, _, hu0⟩
    exact u.ne_zero hu0
  have hℋK_card : ℋ_K.ncard = M := by
    have hrng : Set.range (fun u : Subgroup.zpowers u₀ ↦ ((u : Kˣ) : K)) = ℋ_K := by
      ext w
      exact ⟨fun ⟨⟨u, hu⟩, hw⟩ ↦ ⟨u, hu, hw⟩, fun ⟨u, hu, hw⟩ ↦ ⟨⟨u, hu⟩, hw⟩⟩
    rw [← hrng, ← Set.image_univ,
      Set.ncard_image_of_injective _ (fun a b h ↦ Subtype.ext (Units.ext h)), Set.ncard_univ,
      Nat.card_zpowers]
  have hℋ_card : ℋ.ncard = M₁ * M₂ + 1 := by
    rw [Set.ncard_image_of_injective _ (affineToProj3_injective hξ hKF),
      Set.ncard_insert_of_notMem h0_not_ℋK (Set.toFinite _), hℋK_card, hM_fac]
  have hP₀_mem : P₀ ∈ ℋ := ⟨0, Or.inl rfl, rfl⟩
  let _ := Fintype.ofFinite (ℙ F (Fin 3 → F))
  have hmult_P₀ : (multisetOfCols G) P₀ = 1 := by
    rw [multisetOfCols_apply_eq' hcol, Finset.card_eq_one]
    refine ⟨none, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hnone⟩, fun j hj ↦ ?_⟩⟩
    rcases j with _ | i
    · rfl
    · have hmk := (Finset.mem_filter.mp hj).2
      change Projectivization.mk F (G.col (some i)) _ = P₀ at hmk
      rw [hsome] at hmk
      exact absurd (affineToProj3_injective hξ hKF hmk) (pow_ne_zero _ (inv_ne_zero hγ0))
  have hmult_mem : ∀ P ∈ ℋ \ {P₀}, (multisetOfCols G) P = d := by
    rintro P ⟨⟨w, hw_ins, rfl⟩, hne⟩
    rcases hw_ins with rfl | ⟨u, hu, rfl⟩
    · exact absurd rfl hne
    · rw [multisetOfCols_apply_eq' hcol, ← fiber_zpowers_card hM_pos hMd rfl hu,
        ← Finset.card_image_of_injective _ (Option.some_injective (α := Fin N))]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      cases j with
      | none =>
        refine ⟨fun h ↦ ?_, fun ⟨i, _, hi⟩ ↦ False.elim (Option.some_ne_none i hi)⟩
        change Projectivization.mk F (G.col none) _ = affineToProj3 hξ hKF (u : K) at h
        rw [hnone] at h
        exact absurd (affineToProj3_injective hξ hKF h).symm u.ne_zero
      | some i =>
        constructor
        · intro h
          change Projectivization.mk F (G.col (some i)) _ =
            affineToProj3 hξ hKF (u : K) at h
          rw [hsome] at h
          exact ⟨i, by simpa [u₀] using affineToProj3_injective hξ hKF h, rfl⟩
        · rintro ⟨i', hi', hEq⟩
          injection hEq with hEq'
          subst hEq'
          rw [hsome]
          exact congrArg (affineToProj3 hξ hKF) (by simpa [u₀] using hi')
  have hmult_notMem : ∀ P ∉ ℋ, (multisetOfCols G) P = 0 := by
    intro P hP
    rw [multisetOfCols_apply_eq' hcol, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro j hj
    have hmk := (Finset.mem_filter.mp hj).2
    apply hP
    cases j with
    | none =>
      change Projectivization.mk F (G.col none) _ = P at hmk
      rw [hnone] at hmk
      exact hmk ▸ hP₀_mem
    | some i =>
      change Projectivization.mk F (G.col (some i)) _ = P at hmk
      rw [hsome] at hmk
      refine hmk ▸ ⟨(u₀ ^ (i : ℕ) : Kˣ), Or.inr ⟨u₀ ^ (i : ℕ),
        Subgroup.pow_mem _ (Subgroup.mem_zpowers u₀) _, rfl⟩, ?_⟩
      simp [u₀]
  have heval_eq : ∀ L : Submodule F (Fin 3 → F),
      (multisetOfCols G).evalSubspace L =
        (if P₀.submodule ≤ L then 1 else 0) +
          d * ({P ∈ ℋ \ {P₀} | P.submodule ≤ L}).ncard := by
    intro L
    rw [PointMultiset.evalSubspace_def]
    let sℋ : Finset (ℙ F (Fin 3 → F)) := ℋ.toFinite.toFinset
    have hP₀s : P₀ ∈ sℋ := (Set.Finite.mem_toFinset _).mpr hP₀_mem
    have hsub_sum : ∑ P : ℙ F (Fin 3 → F), (if P.submodule ≤ L then (multisetOfCols G) P else 0) =
        ∑ P ∈ sℋ, if P.submodule ≤ L then (multisetOfCols G) P else 0 := by
      refine (Finset.sum_subset (Finset.subset_univ sℋ) fun P _ hPs ↦ ?_).symm
      have hPℋ : P ∉ ℋ := fun h ↦ hPs ((Set.Finite.mem_toFinset _).mpr h)
      simp [hmult_notMem P hPℋ]
    rw [hsub_sum, ← Finset.add_sum_erase sℋ _ hP₀s, hmult_P₀]
    congr 1
    have hs_eq : sℋ.erase P₀ = (ℋ \ {P₀}).toFinite.toFinset := by
      ext P
      simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff,
        sℋ, and_comm]
    have hterm : ∑ P ∈ sℋ.erase P₀, (if P.submodule ≤ L then (multisetOfCols G) P else 0) =
        ∑ P ∈ (ℋ \ {P₀}).toFinite.toFinset, if P.submodule ≤ L then d else 0 := by
      rw [hs_eq]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      have hPsdiff : P ∈ ℋ \ {P₀} := (Set.Finite.mem_toFinset _).mp hP
      simp [hmult_mem P hPsdiff]
    rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext P
    simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  let P : ℙ F (Fin 3 → F) := affineToProj3 hξ hKF 1
  have hP_ne_P₀ : P ≠ P₀ := (affineToProj3_injective hξ hKF).ne one_ne_zero
  have hP_mem : P ∈ ℋ := ⟨(1 : K), Or.inr ⟨1, (Subgroup.zpowers u₀).one_mem, rfl⟩, rfl⟩
  let L₀ : Submodule F (Fin 3 → F) := (Projectivization.joinLine P₀ P).submodule
  have hL₀_dim : Module.finrank F L₀ = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hP_ne_P₀.symm
  have hP₀L₀ : P₀.submodule ≤ L₀ := by
    rw [← Submodule.mem_projectivization_iff_submodule_le,
      Projectivization.Subspace.submodule.symm_apply_apply]
    exact Projectivization.mem_joinLine_left P₀ P
  have hPL₀ : P.submodule ≤ L₀ := by
    rw [← Submodule.mem_projectivization_iff_submodule_le,
      Projectivization.Subspace.submodule.symm_apply_apply]
    exact Projectivization.mem_joinLine_right P₀ P
  have hL₀_inter_sdiff :
      {Q ∈ ℋ \ {P₀} | Q.submodule ≤ L₀} =
        (fun h : H₂ ↦ affineToProj3 hξ hKF ((h : Kˣ) : K)) '' Set.univ := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨⟨⟨w, hw, rfl⟩, hQP₀⟩, hQL₀⟩
      rcases hw with rfl | ⟨u, hu, rfl⟩
      · exact absurd rfl hQP₀
      · obtain ⟨⟨s, h⟩, hsh⟩ := hφ_bij.surjective ⟨u, hu⟩
        have hu_eq : u = (s : Kˣ) * (h : Kˣ) := (congrArg Subtype.val hsh).symm
        have hu_base : (u : K) ∈ Set.range (algebraMap F K) :=
          (affineToProj3_submodule_le_joinLine_zero_one_iff hξ hKF (u : K)).mp hQL₀
        obtain ⟨c, hc⟩ := hu_base
        obtain ⟨d₀, hd₀⟩ := hH₂_base h h.2
        have hd₀0 : d₀ ≠ 0 := fun h0 ↦ h.1.ne_zero (by rw [← hd₀, h0, map_zero])
        have hs_base : ((s : Kˣ) : K) ∈ Set.range (algebraMap F K) := by
          refine ⟨c * d₀⁻¹, ?_⟩
          have hmul_eq : ((s : Kˣ) : K) * ((h : Kˣ) : K) = algebraMap F K c := by
            rw [← Units.val_mul, ← hu_eq]; exact hc.symm
          rw [← hd₀] at hmul_eq
          have hd₀K : algebraMap F K d₀ ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hd₀0
          rw [map_mul, map_inv₀, ← hmul_eq, mul_assoc, mul_inv_cancel₀ hd₀K, mul_one]
        have hs1 : ((s : Kˣ) : K) = 1 :=
          (inter_range_algebraMap_unitCircle hKF _).mp ⟨hs_base, hH₁_uc s s.2⟩
        have hs_one : s = 1 := Subtype.ext (Units.ext hs1)
        refine ⟨h.1, h.2, ?_⟩
        rw [hu_eq, hs_one, OneMemClass.coe_one, one_mul]
    · rintro ⟨h, hhH₂, rfl⟩
      refine ⟨⟨⟨(h : K), Or.inr ⟨h, hH₂_le hhH₂, rfl⟩, rfl⟩, fun heq ↦
        h.ne_zero (affineToProj3_injective hξ hKF heq)⟩, ?_⟩
      rw [affineToProj3_submodule_le_joinLine_zero_one_iff]
      exact hH₂_base h hhH₂
  have hL₀_sdiff_card : {Q ∈ ℋ \ {P₀} | Q.submodule ≤ L₀}.ncard = M₂ := by
    rw [hL₀_inter_sdiff, Set.ncard_image_of_injective _ (fun a b hab ↦
      Subtype.ext (Units.ext (affineToProj3_injective hξ hKF hab))), Set.ncard_univ, hcard_H₂]
  have hL₀_inter_card : {Q ∈ ℋ | Q.submodule ≤ L₀}.ncard = M₂ + 1 := by
    have hset : {Q ∈ ℋ | Q.submodule ≤ L₀} = insert P₀ {Q ∈ ℋ \ {P₀} | Q.submodule ≤ L₀} := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro ⟨hQℋ, hQL₀⟩
        by_cases hQP₀ : Q = P₀
        · exact Or.inl hQP₀
        · exact Or.inr ⟨⟨hQℋ, hQP₀⟩, hQL₀⟩
      · rintro (rfl | ⟨⟨hQℋ, _⟩, hQL₀⟩)
        · exact ⟨hP₀_mem, hP₀L₀⟩
        · exact ⟨hQℋ, hQL₀⟩
    have hnot_mem : P₀ ∉ {Q ∈ ℋ \ {P₀} | Q.submodule ≤ L₀} := fun ⟨⟨_, hne⟩, _⟩ ↦ hne rfl
    rw [hset, Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _), hL₀_sdiff_card]
  have ht_lt_opt : t < Fintype.card (Option (Fin N)) := by
    rw [Fintype.card_option, Fintype.card_fin]
    have hmul : 2 * (t - 1) ≤ N := Nat.mul_le_mul_right _ (by dsimp [q]; omega)
    omega
  have hExt_dist : (parityExtension C' : Set (Option (Fin N) → F)).hammingMinDist =
      Fintype.card (Option (Fin N)) - t := by
    rw [← hperm.hammingMinDist_eq, hDist, Fintype.card_option, Fintype.card_fin]
  have hmain := lemma_main_multiset hG_gen hext_li hcol ht_lt_opt hExt_dist
  have hL₀_le_t : (multisetOfCols G).evalSubspace L₀ ≤ t := hmain.2.1 L₀ hL₀_dim
  rw [heval_eq L₀, ite_eq_left_iff.mpr (fun h ↦ absurd hP₀L₀ h), hL₀_sdiff_card] at hL₀_le_t
  have hdM₂_le : d * M₂ ≤ t - 1 := by omega
  have hM₁_le : M₁ ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) hM₁_dvd_q1
  have hprod_eq : M₁ * (d * M₂) = (q + 1) * (t - 1) := by
    rw [← mul_assoc, mul_comm M₁ d, mul_assoc d M₁ M₂, hM_fac, mul_comm d M, hMd]
  have hM₁_eq : M₁ = q + 1 := by
    by_contra hne
    have hM₁_lt : M₁ < q + 1 := lt_of_le_of_ne hM₁_le hne
    have hmul_lt : M₁ * (d * M₂) < (q + 1) * (t - 1) :=
      calc M₁ * (d * M₂) ≤ M₁ * (t - 1) := Nat.mul_le_mul_left M₁ hdM₂_le
        _ < (q + 1) * (t - 1) := Nat.mul_lt_mul_of_pos_right hM₁_lt (Nat.sub_pos_of_lt ht1)
    omega
  have hdM₂_eq : d * M₂ = t - 1 :=
    Nat.mul_left_cancel (Nat.succ_pos q)
      (show (q + 1) * (d * M₂) = (q + 1) * (t - 1) from hM₁_eq ▸ hprod_eq)
  have hother_le : ∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 → P.submodule ≤ L →
      L ≠ L₀ → ({Q ∈ ℋ | Q.submodule ≤ L} \ {P}).ncard ≤ M₂ - 1 := by
    intro L hL2 hPL hLne
    have hnot_P₀ : ¬ P₀.submodule ≤ L := fun hP₀L ↦ by
      obtain ⟨_, _, huniq⟩ := exists_unique_line_of_ne hP_ne_P₀.symm
      exact hLne ((huniq L ⟨hL2, hP₀L, hPL⟩).trans (huniq L₀ ⟨hL₀_dim, hP₀L₀, hPL₀⟩).symm)
    have hevalL : (multisetOfCols G).evalSubspace L ≤ t := hmain.2.1 L hL2
    rw [heval_eq L, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_P₀), zero_add] at hevalL
    have hsdiff_eq : {Q ∈ ℋ \ {P₀} | Q.submodule ≤ L} = {Q ∈ ℋ | Q.submodule ≤ L} := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun heq ↦ hnot_P₀ (heq ▸ h2)⟩, h2⟩⟩
    rw [hsdiff_eq] at hevalL
    have hlt_mul : d * {Q ∈ ℋ | Q.submodule ≤ L}.ncard < d * (M₂ + 1) := by
      rw [mul_add, mul_one, hdM₂_eq]
      omega
    have hle_M₂ : {Q ∈ ℋ | Q.submodule ≤ L}.ncard ≤ M₂ :=
      Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt_mul)
    rw [Set.ncard_sdiff_singleton_of_mem (show P ∈ {Q ∈ ℋ | Q.submodule ≤ L} from ⟨hP_mem, hPL⟩)]
    omega
  let sP := (linesThrough_finite P).toFinset
  have hsP_card : sP.card = q + 1 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_lines_through_point]
  have hL₀_mem : L₀ ∈ sP := (Set.Finite.mem_toFinset _).mpr ⟨hL₀_dim, hPL₀⟩
  have her_card : (sP.erase L₀).card = q := by
    rw [Finset.card_erase_of_mem hL₀_mem, hsP_card, Nat.add_sub_cancel]
  have hsum_eq := ncard_sdiff_singleton_eq_sum_lines P ℋ
  rw [Set.ncard_sdiff_singleton_of_mem hP_mem, hℋ_card, hM₁_eq, Nat.add_sub_cancel, add_mul,
    one_mul] at hsum_eq
  have hsplit : ∑ L ∈ sP, ({Q ∈ ℋ | Q.submodule ≤ L} \ {P}).ncard =
      ({Q ∈ ℋ | Q.submodule ≤ L₀} \ {P}).ncard +
        ∑ L ∈ sP.erase L₀, ({Q ∈ ℋ | Q.submodule ≤ L} \ {P}).ncard :=
    (Finset.add_sum_erase sP _ hL₀_mem).symm
  have hL₀_sdiff_P : ({Q ∈ ℋ | Q.submodule ≤ L₀} \ {P}).ncard = M₂ := by
    rw [Set.ncard_sdiff_singleton_of_mem (show P ∈ {Q ∈ ℋ | Q.submodule ≤ L₀}
      from ⟨hP_mem, hPL₀⟩), hL₀_inter_card, Nat.add_sub_cancel]
  have hsum_er_le : ∑ L ∈ sP.erase L₀, ({Q ∈ ℋ | Q.submodule ≤ L} \ {P}).ncard ≤
      q * (M₂ - 1) := by
    have hle := Finset.sum_le_card_nsmul (sP.erase L₀)
      (fun L ↦ ({Q ∈ ℋ | Q.submodule ≤ L} \ {P}).ncard) (M₂ - 1) fun L hL ↦ by
        have hLmem := (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hL)
        exact hother_le L hLmem.1 hLmem.2 (Finset.ne_of_mem_erase hL)
    rwa [her_card, smul_eq_mul] at hle
  have hcontr : q * M₂ + M₂ ≤ M₂ + q * (M₂ - 1) := by
    rw [hsum_eq, hsplit, hL₀_sdiff_P]
    exact Nat.add_le_add_left hsum_er_le M₂
  have hmul_sub : q * (M₂ - 1) + q = q * M₂ := by zify [hM₂_pos]; ring
  omega

/-- Every extended cyclic `[(q + 1)(t - 1) + 1, 3, (q + 1)(t - 1) + 1 - t]` code over `𝔽_q`
(`char F = 2`, `1 < t < q`) has Euclidean dual minimum distance at least `3`. -/
theorem three_le_hammingMinDist_euclideanDual_of_max_arc_params {F ι : Type*} [Field F]
    [Fintype F] [CharP F 2] [DecidableEq F] [Fintype ι] {t : ℕ} (ht1 : 1 < t)
    (htq : t < Fintype.card F) {C : LinearCode F ι} (hExt : IsExtendedCyclicCode C)
    (hLen : Fintype.card ι = (Fintype.card F + 1) * (t - 1) + 1)
    (hDim : Module.finrank F C = 3)
    (hDist : (C : Set (ι → F)).hammingMinDist =
      (Fintype.card F + 1) * (t - 1) + 1 - t) :
    3 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist := by
  by_contra hlt
  have h2 := two_le_hammingMinDist_euclideanDual_of_max_arc_params ht1 htq hLen hDim hDist
  exact codenonprojective ht1 htq hExt hLen hDim hDist (by omega)

/-- **Theorem 3 (`main.tex` L443–448, generalized)**: every extended cyclic
`[qt - q + t, 3, qt - q]` code over `𝔽_q` (`char F = 2`, `1 < t < q`) is obtained from and
monomially equivalent to a cyclic Denniston maximal arc of line parameter `t` (without assuming
`$q$ is a power of $t$`). -/
theorem max_arc {F ι : Type*} [Field F] [Fintype F] [CharP F 2] [DecidableEq F]
    [Fintype ι] {t : ℕ} (ht1 : 1 < t)
    (htq : t < Fintype.card F) {C : LinearCode F ι}
    (hExt : IsExtendedCyclicCode C)
    (hLen : Fintype.card ι = Fintype.card F * t - Fintype.card F + t)
    (hDim : Module.finrank F C = 3)
    (hDist : (C : Set (ι → F)).hammingMinDist =
      Fintype.card F * t - Fintype.card F) :
    ∃ H : Set (ℙ F (Fin 3 → F)),
      IsCyclicDennistonMaximalArc F t H ∧
        IsMaximalArc F (Fintype.card F * t - Fintype.card F + t) t H ∧
        IsPointSetCode C H ∧
        IsMonomialEquivalent C (pointSetCode H) := by
  have ht1' : 1 ≤ t := ht1.le
  have hqt : Fintype.card F ≤ Fintype.card F * t := Nat.le_mul_of_pos_right _ ht1'
  have hLen_eq : Fintype.card F * t - Fintype.card F + t =
      (Fintype.card F + 1) * (t - 1) + 1 := by
    zify [ht1', hqt]
    ring
  have hDist_eq : Fintype.card F * t - Fintype.card F =
      (Fintype.card F + 1) * (t - 1) + 1 - t := by
    rw [← hLen_eq, Nat.add_sub_cancel]
  have hDual3 := three_le_hammingMinDist_euclideanDual_of_max_arc_params ht1 htq hExt
    (hLen.trans hLen_eq) hDim (hDist.trans hDist_eq)
  obtain ⟨H, hCyc, hMax, hPt, hMon⟩ := ext_max_arc ht1 htq hExt (hLen.trans hLen_eq) hDim
    (hDist.trans hDist_eq) hDual3
  rw [← hLen_eq] at hMax
  exact ⟨H, hCyc, hMax, hPt, hMon⟩

end CodeNonprojectiveAndMaxArc

/-! ### 4. Concrete Non-Vacuity, Non-Tautology, and Erratum Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness at `q = 16`, `t = 4` (`GaloisField 2 4`): constructs an
extended cyclic `[52, 3, 48]` code `C : LinearCode F (Fin 52)` with `d(C^\perp) = 3` satisfying
all hypotheses of `max_arc` and `ext_max_arc`. -/
theorem exists_max_arc_witness_q16_t4 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (_ : DecidableEq F),
      Fintype.card F = 16 ∧
      ∃ C : LinearCode F (Fin 52),
        IsExtendedCyclicCode C ∧
        Fintype.card (Fin 52) = Fintype.card F * 4 - Fintype.card F + 4 ∧
        Module.finrank F C = 3 ∧
        (C : Set (Fin 52 → F)).hammingMinDist = Fintype.card F * 4 - Fintype.card F ∧
        (C.euclideanDual : Set (Fin 52 → F)).hammingMinDist = 3 := by
  classical
  let F : Type := GaloisField 2 4
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by decide)]
    norm_num
  obtain ⟨F₀, hF₀_card⟩ := exists_subfield_of_card_dvd_of_sub_one_dvd (F := F) (t := 4)
    (by decide) (by rw [hcardF]; decide) (by rw [hcardF]; decide)
  obtain ⟨K, _, _, _, ξ, hKF, hξ, _⟩ := exists_quadratic_extension_char_two F
  obtain ⟨θ, hθ⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
  have hpolar := polarDennistonSet_subfield_eq_insert_zero hKF F₀
  let α : Kˣ := θ ^ ((Fintype.card F - 1) / (Nat.card F₀ - 1))
  have hα : ∀ u : Kˣ,
      u ^ ((Fintype.card F + 1) * (Nat.card F₀ - 1)) = 1 ↔ u ∈ Subgroup.zpowers α :=
    (hpolar.2.2.1 θ hθ).1
  have hfwd := cyclic_denniston_forward_code hKF hξ F₀ hα
  let N := (Fintype.card F + 1) * (Nat.card F₀ - 1)
  let D : LinearCode F (Option (Fin N)) := (extPolarEvalMatrix hξ hKF N (α : K)).generatedBy
  have hN51 : N = 51 := by dsimp [N]; rw [hcardF, hF₀_card]
  have hcard_opt : Fintype.card (Option (Fin N)) = 52 := by
    rw [Fintype.card_option, Fintype.card_fin, hN51]
  let e : Fin 52 ≃ Option (Fin N) := (Fintype.equivFinOfCardEq hcard_opt).symm
  let C : LinearCode F (Fin 52) := reindex D e
  have hperm : IsPermutationEquivalent C D := isPermutationEquivalent_reindex D e
  obtain ⟨n, D', hn_len, hD'_cyc, hD_perm⟩ := isExtendedCyclicCode_iff.mp hfwd.1
  have hC_ext : IsExtendedCyclicCode C := isExtendedCyclicCode_iff.mpr
    ⟨n, D', by rw [Fintype.card_fin, ← hcard_opt, hn_len], hD'_cyc, hperm.trans hD_perm⟩
  have hC_dim : Module.finrank F C = 3 := by rw [hperm.finrank_eq]; exact hfwd.2.1
  have hC_dist : (C : Set (Fin 52 → F)).hammingMinDist = Fintype.card F * 4 - Fintype.card F := by
    rw [hperm.hammingMinDist_eq, hfwd.2.2.1, hF₀_card, hcardF]
  have hC_dual3 : (C.euclideanDual : Set (Fin 52 → F)).hammingMinDist = 3 := by
    rw [hperm.euclideanDual.hammingMinDist_eq]
    exact hfwd.2.2.2.2.2.2.2 (by rw [hF₀_card]; decide)
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, hcardF, C, hC_ext,
    by rw [Fintype.card_fin, hcardF], hC_dim, hC_dist, hC_dual3⟩

/-- Non-tautology witness at `q = 16`, `t = 4`: there exists a `[52, 3]` linear code over
`GaloisField 2 4` with minimum distance `≤ 1 ≠ Fintype.card F * 4 - Fintype.card F`, hence not
obtained from any maximal `{52; 4}`-arc. -/
theorem exists_not_isMaximalArc_fin52_q16 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (_ : DecidableEq F),
      Fintype.card F = 16 ∧
      ∃ C : LinearCode F (Fin 52),
        Module.finrank F C = 3 ∧
        (C : Set (Fin 52 → F)).hammingMinDist ≠ Fintype.card F * 4 - Fintype.card F ∧
        (C : Set (Fin 52 → F)).hammingMinDist ≤ 1 ∧
        ∀ H : Set (ℙ F (Fin 3 → F)), IsMaximalArc F 52 4 H → ¬ IsPointSetCode C H := by
  classical
  let F : Type := GaloisField 2 4
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by decide)]
    norm_num
  let v : Fin 3 → (Fin 52 → F) := fun r ↦ Pi.single (Fin.castAdd 49 r) (1 : F)
  let C : LinearCode F (Fin 52) := Submodule.span F (Set.range v)
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hr := congrFun hc (Fin.castAdd 49 r)
    rw [Finset.sum_apply, Finset.sum_eq_single r] at hr
    · simpa [v] using hr
    · intro x _ hx
      have hne : Fin.castAdd 49 r ≠ Fin.castAdd 49 x :=
        fun h ↦ hx (Fin.ext (congrArg Fin.val h).symm)
      simp [v, hne]
    · intro hr'; exact absurd (Finset.mem_univ r) hr'
  have hdim : Module.finrank F C = 3 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hv0_mem : v 0 ∈ C := Submodule.subset_span ⟨0, rfl⟩
  have hv0_ne : v 0 ≠ 0 := fun h0 ↦ (one_ne_zero (α := F)) (by simpa [v] using congrFun h0 0)
  have hv0_wt : hammingNorm (v 0) = 1 := by
    rw [hammingNorm]
    have hflt : (Finset.univ.filter fun j : Fin 52 ↦ v 0 j ≠ 0) = {0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hj : j = 0
      · subst hj; simp [v]
      · simp [v, hj]
    rw [hflt, Finset.card_singleton]
  have hd_le := hv0_wt ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hv0_mem hv0_ne
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, hcardF, C, hdim,
    by rw [hcardF]; omega, hd_le, fun H hMax hPt ↦ ?_⟩
  have hmin := (hammingMinDist_pointSetCode_of_isArc hPt (isMaximalArc_iff.mp hMax).1).2.2
  omega

/-- Arithmetic boundary check at `q = 8`, `t = 4` (`GaloisField 2 3`): confirms that `1 < 4 < 8`
and `4 ∣ 8` do not imply `Nat.Coprime (q + 1) (t - 1)`, `(t - 1) ∣ (q - 1)`, or `𝔽_t ≤ 𝔽_q`. -/
private theorem erratum_codenonprojective_proof_step_q8_t4 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (_ : DecidableEq F),
      Fintype.card F = 8 ∧ 1 < 4 ∧ 4 < Fintype.card F ∧ 4 ∣ Fintype.card F ∧
      ¬ Nat.Coprime (Fintype.card F + 1) (4 - 1) ∧
      ¬ ((4 - 1) ∣ (Fintype.card F - 1)) ∧
      (∀ F₀ : Subfield F, Nat.card F₀ ≠ 4) ∧
      (∃ (K : Type) (_ : Field K) (_ : Algebra F K), Module.finrank F K = 2) ∧
      (∀ (K : Type) [Field K] [Algebra F K], Module.finrank F K = 2 →
        Nat.card {u : Kˣ | u ^ ((Fintype.card F + 1) * (4 - 1)) = 1} ≠
          (Fintype.card F + 1) * (4 - 1)) := by
  classical
  let F : Type := GaloisField 2 3
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 8 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by decide)]
    norm_num
  obtain ⟨K₀, _, _, _, _, hK₀F, _, _⟩ := exists_quadratic_extension_char_two F
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, hcardF,
    by decide, by rw [hcardF]; decide, by rw [hcardF]; decide,
    by rw [hcardF]; decide, by rw [hcardF]; decide, ?_, ⟨K₀, inferInstance, inferInstance, hK₀F⟩,
    fun K _ _ hKF hcard_eq ↦ ?_⟩
  · intro F₀ hF₀
    have hdvd1 := (subfield_card_dvd_and_sub_one_dvd F₀).2.1
    rw [hF₀, hcardF] at hdvd1
    revert hdvd1
    decide
  · have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
    have : Finite K := Module.finite_of_finite F
    let _ := Fintype.ofFinite K
    have : NeZero ((Fintype.card F + 1) * (4 - 1)) := ⟨by rw [hcardF]; decide⟩
    have hcardKu : Nat.card Kˣ = 63 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, card_eq_sq_of_finrank_two hKF, hcardF]
      norm_num
    have hsub_dvd := Subgroup.card_subgroup_dvd_card
      (rootsOfUnity ((Fintype.card F + 1) * (4 - 1)) K)
    have hset_eq : (rootsOfUnity ((Fintype.card F + 1) * (4 - 1)) K : Set Kˣ) =
        {u : Kˣ | u ^ ((Fintype.card F + 1) * (4 - 1)) = 1} := by
      ext u
      simp [mem_rootsOfUnity]
    have hsub_dvd' :
        Nat.card (rootsOfUnity ((Fintype.card F + 1) * (4 - 1)) K : Set Kˣ) ∣ Nat.card Kˣ :=
      hsub_dvd
    rw [hset_eq, hcard_eq, hcardKu, hcardF] at hsub_dvd'
    revert hsub_dvd'
    decide

end Witnesses

end Papers.arxiv_2012_09399

end
