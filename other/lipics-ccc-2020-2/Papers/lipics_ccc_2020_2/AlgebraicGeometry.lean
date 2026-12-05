module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prerona Chatterjee, Mrinal Kumar, Adrian
   She, Ben Lee Volk, "A Quadratic Lower Bound for Algebraic Branching Programs",
   lipics-ccc-2020-2, DOI: https://doi.org/10.4230/LIPIcs.CCC.2020.2. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_2.Defs
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Variety Dimension Bounds for Algebraic Branching Program Lower Bounds

This module formalizes the algebraic geometry bounds used in Section 2.2 and Section 3.1 of
Chatterjee, Kumar, She, and Volk (*A Quadratic Lower Bound for Algebraic Branching Programs*,
LIPIcs CCC 2020, `doi:10.4230/LIPIcs.CCC.2020.2`):

* `Papers.lipics_ccc_2020_2.lemma_6`: monotonicity of affine dimension
  (`V₁ ⊆ V₂ → dim V₁ ≤ dim V₂`).
* `Papers.lipics_ccc_2020_2.lemma_5`: Krull dimension lower bound `n - |S| ≤ dim V(S)` for
  nonempty affine varieties over an algebraically closed field.
* `Papers.lipics_ccc_2020_2.claim_12`: zero-dimensionality of `V(x₁^D - g₁, …, xₙ^D - gₙ)` when
  `deg(gᵢ) ≤ D - 1` (Kumar's Lemma 3.2).
* `Papers.lipics_ccc_2020_2.lemma_11` and `Papers.lipics_ccc_2020_2.lemma_11_rat`: robust
  lower bound `n ≤ 2 * m + 2 * r` from polynomial identity `∑ xᵢ^n + ∑ Aⱼ Bⱼ = R + ∑ Pᵢ Qᵢ`.
-/

public section

namespace Papers.lipics_ccc_2020_2

/-! ### 1. Radical invariance and monotonicity of affine dimension (Lemma 6) -/

private theorem ringKrullDim_quotient_radical {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I.radical) = ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

/-- **Lemma 6** (`paper.md:196`): affine dimension is monotone with respect to inclusion of
varieties, i.e., `V₁ ⊆ V₂` implies `affineDim K V₁ ≤ affineDim K V₂`. -/
theorem lemma_6 (K : Type*) [Field K] {n : ℕ} {V₁ V₂ : Set (Fin n → K)} (h : V₁ ⊆ V₂) :
    affineDim K V₁ ≤ affineDim K V₂ := by
  rw [affineDim_eq, affineDim_eq]
  have hle : MvPolynomial.vanishingIdeal K V₂ ≤ MvPolynomial.vanishingIdeal K V₁ :=
    MvPolynomial.vanishingIdeal_anti_mono h
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle)

/-! ### 2. Krull dimension lower bound for affine varieties (Lemma 5) -/

private noncomputable def partialEvalRingHom (K : Type*) [Field K] {n : ℕ} (a : Fin n → K)
    (k : ℕ) : MvPolynomial (Fin n) K →+* MvPolynomial {i : Fin n // k ≤ i.val} K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if h : k ≤ i.val then MvPolynomial.X ⟨i, h⟩ else MvPolynomial.C (a i))

private lemma partialEvalRingHom_succ_factors (K : Type*) [Field K] {n : ℕ} (a : Fin n → K)
    (k : ℕ) :
    let step : MvPolynomial {i : Fin n // k ≤ i.val} K →+*
        MvPolynomial {i : Fin n // k + 1 ≤ i.val} K :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j => if h : k + 1 ≤ j.1.val then MvPolynomial.X ⟨j.1, h⟩ else MvPolynomial.C (a j.1))
    step.comp (partialEvalRingHom K a k) = partialEvalRingHom K a (k + 1) := by
  intro step
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [partialEvalRingHom, step]
  · intro i
    dsimp only [RingHom.coe_comp, Function.comp_apply, partialEvalRingHom]
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    by_cases h1 : k ≤ i.val
    · simp only [h1, ↓reduceDIte, step, MvPolynomial.eval₂Hom_X']
    · have h2 : ¬ k + 1 ≤ i.val := fun h => h1 (Nat.le_of_succ_le h)
      simp only [h1, h2, ↓reduceDIte, step, MvPolynomial.eval₂Hom_C]

private lemma partialEvalRingHom_n_eq (K : Type*) [Field K] {n : ℕ} (a : Fin n → K)
    (p : MvPolynomial (Fin n) K) :
    partialEvalRingHom K a n p = MvPolynomial.C (MvPolynomial.eval a p) := by
  have hhom : partialEvalRingHom K a n =
      MvPolynomial.C.comp (MvPolynomial.eval a : MvPolynomial (Fin n) K →+* K) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [partialEvalRingHom]
    · intro i
      have hlt : ¬ n ≤ i.val := Nat.not_le_of_lt i.isLt
      simp [partialEvalRingHom, hlt]
  exact RingHom.congr_fun hhom p

private lemma le_height_vanishingIdeal_singleton (K : Type*) [Field K] {n : ℕ} (a : Fin n → K) :
    (n : ℕ∞) ≤ (MvPolynomial.vanishingIdeal K ({a} : Set (Fin n → K))).height := by
  let m : Ideal (MvPolynomial (Fin n) K) := MvPolynomial.vanishingIdeal K ({a} : Set (Fin n → K))
  have hm : m.IsPrime := inferInstance
  let P : Fin (n + 1) → PrimeSpectrum (MvPolynomial (Fin n) K) :=
    fun k => ⟨RingHom.ker (partialEvalRingHom K a k.val), RingHom.ker_isPrime _⟩
  have hstep : ∀ i : Fin n, P i.castSucc < P i.succ := by
    intro i
    rw [lt_iff_le_and_ne]
    constructor
    · change RingHom.ker (partialEvalRingHom K a i.val) ≤
        RingHom.ker (partialEvalRingHom K a (i.val + 1))
      intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      have hfac := congrArg (fun f => f p) (partialEvalRingHom_succ_factors K a i.val)
      dsimp only [RingHom.coe_comp, Function.comp_apply] at hfac
      rw [← hfac, hp, map_zero]
    · intro heq
      have hmem : MvPolynomial.X i - MvPolynomial.C (a i) ∈ (P i.succ).asIdeal := by
        change partialEvalRingHom K a (i.val + 1) (MvPolynomial.X i - MvPolynomial.C (a i)) = 0
        simp [partialEvalRingHom]
      rw [← heq] at hmem
      have hval : partialEvalRingHom K a i.val (MvPolynomial.X i - MvPolynomial.C (a i)) = 0 :=
        hmem
      have hcoeff := congrArg
        (fun q : MvPolynomial {j : Fin n // i.val ≤ j.val} K =>
          q.coeff (Finsupp.single ⟨i, le_rfl⟩ 1)) hval
      have hle : i.val ≤ i.val := le_rfl
      simp only [map_sub, partialEvalRingHom, MvPolynomial.eval₂Hom_X', hle, ↓reduceDIte,
        MvPolynomial.eval₂Hom_C] at hcoeff
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C] at hcoeff
      have hne : Finsupp.single (⟨i, le_rfl⟩ : {j : Fin n // i.val ≤ j.val}) 1 ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      simp [Ne.symm hne] at hcoeff
  have hP : StrictMono P := Fin.strictMono_iff_lt_succ.mpr hstep
  have hlast : P (Fin.last n) = ⟨m, hm⟩ := by
    ext p
    simp only [P, Fin.val_last, RingHom.mem_ker, partialEvalRingHom_n_eq]
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    change MvPolynomial.C (MvPolynomial.eval a p) = 0 ↔ MvPolynomial.eval a p = 0
    exact ⟨fun h => by simpa using congrArg MvPolynomial.constantCoeff h, fun h => by simp [h]⟩
  let mSpec : PrimeSpectrum (MvPolynomial (Fin n) K) := ⟨m, hm⟩
  have hleSpec : ∀ k : Fin (n + 1), P k ≤ mSpec := fun k => by
    change P k ≤ ⟨m, hm⟩
    rw [← hlast]
    exact hP.monotone (Fin.le_last k)
  let L : LTSeries (Set.Iic mSpec) :=
    ⟨n, fun k => ⟨P k, hleSpec k⟩, fun _ => hP Fin.castSucc_lt_succ⟩
  have hlen : ((n : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (Set.Iic mSpec) := by
    simpa [L] using Order.LTSeries.length_le_krullDim L
  rw [← Order.height_eq_krullDim_Iic, ← PrimeSpectrum.height_eq_orderHeight] at hlen
  exact WithBot.coe_le_coe.mp hlen

private lemma ringKrullDim_quotient_map_localization_le {R : Type*} [CommRing R] (m : Ideal R)
    [m.IsPrime] (I : Ideal R) :
    ringKrullDim (Localization.AtPrime m ⧸ I.map (algebraMap R (Localization.AtPrime m))) ≤
      ringKrullDim (R ⧸ I) := by
  let Rₘ := Localization.AtPrime m
  let f : R →+* Rₘ := algebraMap R Rₘ
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  let φ : PrimeSpectrum.zeroLocus ((I.map f : Ideal Rₘ) : Set Rₘ) →
      PrimeSpectrum.zeroLocus ((I : Ideal R) : Set R) :=
    fun q => ⟨PrimeSpectrum.comap f q.1, by
      have hq := q.2
      rw [PrimeSpectrum.mem_zeroLocus] at hq ⊢
      exact Ideal.map_le_iff_le_comap.mp hq⟩
  have hmap_comap : ∀ J : Ideal Rₘ, (J.comap f).map f = J := by
    intro J
    apply le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl)
    intro x hx
    obtain ⟨⟨r, s⟩, hxs⟩ := IsLocalization.mk'_surjective m.primeCompl x
    have hmul : f s * x = f r := by
      rw [← hxs, mul_comm]
      exact IsLocalization.mk'_spec Rₘ r s
    have hr : r ∈ J.comap f := by
      rw [Ideal.mem_comap, ← hmul]
      exact Ideal.mul_mem_left J (f s) hx
    obtain ⟨u, hu⟩ := IsLocalization.map_units Rₘ s
    have hxu : x = ↑u⁻¹ * f r := by
      symm
      rw [Units.inv_mul_eq_iff_eq_mul]
      change f r = (u : Rₘ) * x
      rw [hu, hmul]
    rw [hxu]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f hr)
  have hφ : StrictMono φ := by
    intro q₁ q₂ hlt
    change q₁.1.asIdeal.comap f < q₂.1.asIdeal.comap f
    refine lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hlt)) ?_
    intro heq
    have hmap : (q₁.1.asIdeal.comap f).map f = (q₂.1.asIdeal.comap f).map f :=
      congrArg (Ideal.map f) heq
    rw [hmap_comap q₁.1.asIdeal, hmap_comap q₂.1.asIdeal] at hmap
    exact ne_of_lt hlt (Subtype.ext (PrimeSpectrum.ext hmap))
  exact Order.krullDim_le_of_strictMono φ hφ

private lemma nat_sub_le_of_le_add_withBot {n c : ℕ} {d : WithBot ℕ∞}
    (hd0 : 0 ≤ d) (h : (n : WithBot ℕ∞) ≤ d + (c : WithBot ℕ∞)) :
    ((n - c : ℕ) : WithBot ℕ∞) ≤ d := by
  cases d with
  | bot => exact absurd hd0 (by simp)
  | coe e =>
    cases e with
    | top => exact WithBot.coe_le_coe.mpr le_top
    | coe k =>
      have hnat : n ≤ k + c := by
        have h' : ((n : ℕ∞) : WithBot ℕ∞) ≤ (((k + c : ℕ) : ℕ∞) : WithBot ℕ∞) := by
          simpa [Nat.cast_add] using h
        exact Nat.cast_le.mp (WithBot.coe_le_coe.mp h')
      exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.sub_le_iff_le_add.mpr hnat))

/-- **Lemma 5** (`paper.md:195`): for any finite system `S` of `n`-variate polynomials over an
algebraically closed field `K` with `|S| ≤ n` and nonempty zero locus `V(S)`,
`n - |S| ≤ affineDim K (V(S))`. -/
theorem lemma_5 (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Finset (MvPolynomial (Fin n) K)) (_hcard : S.card ≤ n)
    (hne : (affineVariety K (S : Set (MvPolynomial (Fin n) K))).Nonempty) :
    ((n - S.card : ℕ) : WithBot ℕ∞) ≤
      affineDim K (affineVariety K (S : Set (MvPolynomial (Fin n) K))) := by
  classical
  rcases hne with ⟨a, ha⟩
  let R := MvPolynomial (Fin n) K
  let I : Ideal R := Ideal.span (S : Set R)
  have haV : a ∈ MvPolynomial.zeroLocus K I := by simpa [affineVariety_eq] using ha
  let m : Ideal R := MvPolynomial.vanishingIdeal K ({a} : Set (Fin n → K))
  have hm_prime : m.IsPrime := inferInstance
  have hIm : I ≤ m := by
    intro p hp
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact (MvPolynomial.mem_zeroLocus_iff.mp haV) p hp
  let Rₘ := Localization.AtPrime m
  let f : R →+* Rₘ := algebraMap R Rₘ
  let sₘ : Finset Rₘ := S.image f
  have hsₘ : (sₘ : Set Rₘ) ⊆ (Ring.jacobson Rₘ : Set Rₘ) := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨g, hgS, rfl⟩
    have hg_max : f g ∈ IsLocalRing.maximalIdeal Rₘ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m Rₘ]
      exact Ideal.mem_map_of_mem f (hIm (Ideal.subset_span hgS))
    rw [SetLike.mem_coe, Ring.mem_jacobson_iff]
    intro y
    have hxy : f g * y ∈ IsLocalRing.maximalIdeal Rₘ := Ideal.mul_mem_right y _ hg_max
    have hnot : f g * y + 1 ∉ IsLocalRing.maximalIdeal Rₘ := by
      intro hmem
      have h1 : (1 : Rₘ) ∈ IsLocalRing.maximalIdeal Rₘ := by simpa using Ideal.sub_mem _ hmem hxy
      exact (IsLocalRing.maximalIdeal.isMaximal Rₘ).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact IsLocalRing.notMem_maximalIdeal.mp hnot
  have hkrull := ringKrullDim_le_ringKrullDim_quotient_add_card sₘ hsₘ
  have hspan : Ideal.span (sₘ : Set Rₘ) = I.map f := by
    rw [Ideal.map_span]
    simp [sₘ]
  rw [hspan, IsLocalization.AtPrime.ringKrullDim_eq_height m Rₘ] at hkrull
  have hn_le : (n : WithBot ℕ∞) ≤ ((m.height : ℕ∞) : WithBot ℕ∞) :=
    WithBot.coe_le_coe.mpr (le_height_vanishingIdeal_singleton K a)
  have hquot_le : ringKrullDim (Rₘ ⧸ I.map f) ≤ ringKrullDim (R ⧸ I) :=
    ringKrullDim_quotient_map_localization_le m I
  have hcard_le : (sₘ.card : WithBot ℕ∞) ≤ (S.card : WithBot ℕ∞) :=
    WithBot.coe_le_coe.mpr (Nat.cast_le.mpr Finset.card_image_le)
  have hdim_eq : affineDim K (affineVariety K (S : Set R)) = ringKrullDim (R ⧸ I) := by
    rw [affineDim_eq, affineVariety_eq, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
      ringKrullDim_quotient_radical]
  have hbound : (n : WithBot ℕ∞) ≤
      affineDim K (affineVariety K (S : Set R)) + (S.card : WithBot ℕ∞) := by
    rw [hdim_eq]
    calc
      (n : WithBot ℕ∞) ≤ ((m.height : ℕ∞) : WithBot ℕ∞) := hn_le
      _ ≤ ringKrullDim (Rₘ ⧸ I.map f) + (sₘ.card : WithBot ℕ∞) := hkrull
      _ ≤ ringKrullDim (R ⧸ I) + (S.card : WithBot ℕ∞) := add_le_add hquot_le hcard_le
  have hdim_nonneg : 0 ≤ affineDim K (affineVariety K (S : Set R)) := by
    rw [hdim_eq]
    have hI_ne : I ≠ ⊤ := fun htop => hm_prime.ne_top (top_le_iff.mp (htop ▸ hIm))
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
    exact ringKrullDim_nonneg_of_nontrivial
  exact nat_sub_le_of_le_add_withBot hdim_nonneg hbound

/-- Variant of **Lemma 5** without the redundant `S.card ≤ n` hypothesis (since `n - S.card = 0`
when `n < S.card` and nonempty varieties have nonnegative dimension). -/
theorem lemma_5_general (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Finset (MvPolynomial (Fin n) K))
    (hne : (affineVariety K (S : Set (MvPolynomial (Fin n) K))).Nonempty) :
    ((n - S.card : ℕ) : WithBot ℕ∞) ≤
      affineDim K (affineVariety K (S : Set (MvPolynomial (Fin n) K))) := by
  by_cases hcard : S.card ≤ n
  · exact lemma_5 K S hcard hne
  · have hzero : n - S.card = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hcard)
    rw [hzero, Nat.cast_zero]
    rcases hne with ⟨a, ha⟩
    rw [affineDim_eq]
    have hvan_ne : MvPolynomial.vanishingIdeal K
        (affineVariety K (S : Set (MvPolynomial (Fin n) K))) ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin n) K) ∈
          MvPolynomial.vanishingIdeal K (affineVariety K (S : Set (MvPolynomial (Fin n) K))) := by
        rw [htop]; trivial
      have := (MvPolynomial.mem_vanishingIdeal_iff.mp h1) a ha
      simp at this
    have : Nontrivial (MvPolynomial (Fin n) K ⧸
        MvPolynomial.vanishingIdeal K (affineVariety K (S : Set (MvPolynomial (Fin n) K)))) :=
      Ideal.Quotient.nontrivial_iff.mpr hvan_ne
    exact ringKrullDim_nonneg_of_nontrivial

/-! ### 3. Zero-dimensionality of `V(x₁^D - g₁, …, xₙ^D - gₙ)` (Claim 12 / Kumar Lemma 3.2) -/

private lemma finite_quotient_of_leading_pows (K : Type*) [Field K] {n D : ℕ} (hD : 1 ≤ D)
    (g : Fin n → MvPolynomial (Fin n) K) (hg : ∀ i, (g i).totalDegree ≤ D - 1) :
    Module.Finite K (MvPolynomial (Fin n) K ⧸
      Ideal.span (Set.range fun i : Fin n => MvPolynomial.X i ^ D - g i)) := by
  classical
  let I : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span (Set.range fun i : Fin n => MvPolynomial.X i ^ D - g i)
  let mk : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I := Ideal.Quotient.mkₐ K I
  let B : Finset (MvPolynomial (Fin n) K ⧸ I) :=
    (Finset.univ : Finset (Fin n → Fin D)).image fun e =>
      mk (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (e i).val) 1)
  have hmon : ∀ (d : ℕ) (m : Fin n →₀ ℕ), m.sum (fun _ k => k) ≤ d →
      mk (MvPolynomial.monomial m 1) ∈ Submodule.span K (B : Set (MvPolynomial (Fin n) K ⧸ I)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro m hm
      by_cases hlt : ∀ i : Fin n, m i < D
      · apply Submodule.subset_span
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨fun i => ⟨m i, hlt i⟩, Finset.mem_univ _, ?_⟩
        congr 2; ext i; simp
      · push Not at hlt
        rcases hlt with ⟨i, hi⟩
        let m' : Fin n →₀ ℕ := m - Finsupp.single i D
        have hm_eq : m = m' + Finsupp.single i D := by
          ext j; by_cases hj : j = i <;> simp [m', hj, hi]
        have hmon_mul : MvPolynomial.monomial m (1 : K) =
            MvPolynomial.monomial m' 1 * MvPolynomial.X i ^ D := by
          rw [hm_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        have hrel : mk (MvPolynomial.X i ^ D) = mk (g i) := by
          have h0 : mk (MvPolynomial.X i ^ D - g i) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
          rwa [map_sub, sub_eq_zero] at h0
        have hrewrite : mk (MvPolynomial.monomial m 1) =
            mk (MvPolynomial.monomial m' 1) * mk (g i) := by rw [hmon_mul, map_mul, hrel]
        have hg_exp : g i = ∑ c ∈ (g i).support,
            (g i).coeff c • MvPolynomial.monomial c 1 := by
          conv_lhs => rw [(g i).as_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hrewrite, hg_exp, map_sum, Finset.mul_sum]
        apply Submodule.sum_mem
        intro c hc
        rw [map_smul, mul_smul_comm]
        apply Submodule.smul_mem
        rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
        have hsum_m : m.sum (fun _ k => k) = m'.sum (fun _ k => k) + D := by
          rw [hm_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        have hsum_c : c.sum (fun _ k => k) ≤ D - 1 :=
          le_trans (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ k => k) hc) (hg i)
        have hsum_mc : (m' + c).sum (fun _ k => k) ≤ d - 1 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          omega
        exact ih (d - 1) (Nat.sub_lt (by omega) one_pos) (m' + c) hsum_mc
  rw [Module.finite_def]
  refine ⟨B, eq_top_iff.mpr fun x _ => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change mk p ∈ Submodule.span K (B : Set _)
  have hp_exp : p = ∑ m ∈ p.support, p.coeff m • MvPolynomial.monomial m 1 := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hp_exp, map_sum]
  apply Submodule.sum_mem
  intro m hm
  rw [map_smul]
  exact Submodule.smul_mem _ _
    (hmon p.totalDegree m (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ k => k) hm))

private lemma ringKrullDim_le_zero_of_moduleFinite (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] : ringKrullDim A ≤ 0 := by
  have hle0 : Ring.KrullDimLE 0 A := by
    rw [Ring.krullDimLE_zero_iff]
    intro P _
    have hfin : Module.Finite K (A ⧸ P) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K P).toLinearMap Ideal.Quotient.mk_surjective
    have hint : Algebra.IsIntegral K (A ⧸ P) := Algebra.IsIntegral.of_finite K (A ⧸ P)
    have hinj : Function.Injective (algebraMap K (A ⧸ P)) :=
      RingHom.injective (algebraMap K (A ⧸ P))
    have hfield : IsField (A ⧸ P) :=
      (Algebra.IsIntegral.isField_iff_isField hinj).mp (Field.toIsField K)
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hfield
  exact Order.KrullDimLE.krullDim_le

private lemma homogeneousComponent_eq_zero_of_lt {K : Type*} [CommRing K] {σ : Type*}
    {d : ℕ} {p : MvPolynomial σ K} (hlt : p.totalDegree < d) :
    MvPolynomial.homogeneousComponent d p = 0 := by
  ext α
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hdeg
  · have hdeg' : ∑ i ∈ α.support, α i = d := hdeg
    exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hdeg' ▸ hlt)
  · rfl

private lemma homogeneousComponent_mul_X_pow {K : Type*} [CommRing K] {n : ℕ}
    (M D : ℕ) (i : Fin n) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.homogeneousComponent (M + D) (p * MvPolynomial.X i ^ D) =
      MvPolynomial.homogeneousComponent M p * MvPolynomial.X i ^ D := by
  ext α
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.X_pow_eq_monomial]
  by_cases hD : D ≤ α i
  · have hle : Finsupp.single i D ≤ α := fun j => by
      by_cases hj : j = i
      · subst hj; simp [hD]
      · simp [hj]
    have hmul : ∀ q : MvPolynomial (Fin n) K,
        (q * MvPolynomial.monomial (Finsupp.single i D) (1 : K)).coeff α =
          q.coeff (α - Finsupp.single i D) := fun q => by
      rw [mul_comm, MvPolynomial.coeff_monomial_mul', ite_eq_left_iff.mpr (fun h => absurd hle h),
        one_mul]
    rw [hmul, hmul, MvPolynomial.coeff_homogeneousComponent]
    have hα : α = (α - Finsupp.single i D) + Finsupp.single i D := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hD]
      · simp [hj]
    have hsum : α.sum (fun _ k => k) = (α - Finsupp.single i D).sum (fun _ k => k) + D := by
      conv_lhs => rw [hα]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    split_ifs with hdeg1 hdeg2 hdeg3
    · rfl
    · have h1 : α.sum (fun _ k => k) = M + D := hdeg1
      have h2 : (α - Finsupp.single i D).sum (fun _ k => k) ≠ M := hdeg2
      omega
    · have h1 : α.sum (fun _ k => k) ≠ M + D := hdeg1
      have h3 : (α - Finsupp.single i D).sum (fun _ k => k) = M := hdeg3
      omega
    · rfl
  · have hnot : ¬ Finsupp.single i D ≤ α := fun hle => hD (by simpa using hle i)
    have hmul : ∀ q : MvPolynomial (Fin n) K,
        (q * MvPolynomial.monomial (Finsupp.single i D) (1 : K)).coeff α = 0 := fun q => by
      rw [mul_comm, MvPolynomial.coeff_monomial_mul',
        ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    rw [hmul, hmul]
    simp

private lemma one_notMem_span_pow_sub (K : Type*) [Field K] {n D : ℕ} (hD : 1 ≤ D)
    (g : Fin n → MvPolynomial (Fin n) K) (hg : ∀ i, (g i).totalDegree ≤ D - 1) :
    (1 : MvPolynomial (Fin n) K) ∉
      Ideal.span (Set.range fun i : Fin n => MvPolynomial.X i ^ D - g i) := by
  classical
  let u : Fin n → MvPolynomial (Fin n) K := fun i => MvPolynomial.X i ^ D - g i
  intro h1
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  let maxDeg : (Fin n → MvPolynomial (Fin n) K) → ℕ :=
    fun h => Finset.univ.sup fun i => (h i).totalDegree
  have hex : ∃ M : ℕ, ∃ h : Fin n → MvPolynomial (Fin n) K,
      (∑ i : Fin n, h i * u i = 1) ∧ maxDeg h = M := by
    rcases h1 with ⟨h, hh⟩
    exact ⟨maxDeg h, h, by simpa [smul_eq_mul] using hh, rfl⟩
  let M : ℕ := Nat.find hex
  obtain ⟨h, hh_sum, hh_deg⟩ := Nat.find_spec hex
  have hh_le : ∀ i : Fin n, (h i).totalDegree ≤ M := fun i => by
    change (h i).totalDegree ≤ Nat.find hex
    rw [← hh_deg]
    exact Finset.le_sup (f := fun j => (h j).totalDegree) (Finset.mem_univ i)
  let f : Fin n → MvPolynomial (Fin n) K := fun i => MvPolynomial.homogeneousComponent M (h i)
  have hf_sum : ∑ i : Fin n, f i * MvPolynomial.X i ^ D = 0 := by
    have hcomp := congrArg (MvPolynomial.homogeneousComponent (M + D)) hh_sum
    have h1_zero : MvPolynomial.homogeneousComponent (M + D) (1 : MvPolynomial (Fin n) K) = 0 :=
      homogeneousComponent_eq_zero_of_lt (by rw [MvPolynomial.totalDegree_one]; omega)
    rw [h1_zero, map_sum] at hcomp
    have hterm : ∀ i : Fin n,
        MvPolynomial.homogeneousComponent (M + D) (h i * u i) = f i * MvPolynomial.X i ^ D := by
      intro i
      have hsplit : h i * u i = h i * MvPolynomial.X i ^ D - h i * g i := by simp [u, mul_sub]
      rw [hsplit, map_sub, homogeneousComponent_mul_X_pow]
      have hhg : (h i * g i).totalDegree < M + D := by
        have := MvPolynomial.totalDegree_mul (h i) (g i)
        have := hh_le i; have := hg i; omega
      rw [homogeneousComponent_eq_zero_of_lt hhg, sub_zero]
    simp_rw [hterm] at hcomp
    exact hcomp
  by_cases hMD : M < D
  · have hf_zero : ∀ i : Fin n, f i = 0 := by
      intro i; ext β
      simp only [AddMonoidAlgebra.coeff_zero]
      by_cases hβ : β.sum (fun _ k => k) = M
      · have hα := congrArg (fun q : MvPolynomial (Fin n) K =>
            q.coeff (β + Finsupp.single i D)) hf_sum
        rw [MvPolynomial.coeff_sum] at hα
        simp only [AddMonoidAlgebra.coeff_zero] at hα
        have hterm : ∀ j : Fin n, (f j * MvPolynomial.X j ^ D).coeff (β + Finsupp.single i D) =
              if j = i then (f i).coeff β else 0 := by
          intro j
          rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
          by_cases hji : j = i
          · subst hji
            rw [ite_eq_left_iff.mpr (fun h => absurd le_add_self h), one_mul]
            simp
          · have hβj : β j ≤ β.sum (fun _ k => k) := by
              by_cases hj : j ∈ β.support
              · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
              · simp [Finsupp.notMem_support_iff.mp hj]
            have hnot : ¬ Finsupp.single j D ≤ β + Finsupp.single i D := fun hle => by
              have hle_j : D ≤ (β + Finsupp.single i D) j := by simpa using hle j
              simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
                Ne.symm hji, ↓reduceIte, add_zero] at hle_j
              omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
              ite_eq_right_iff.mpr (fun h => absurd h hji)]
        simp_rw [hterm] at hα
        simpa using hα
      · have hβ' : Finsupp.degree β ≠ M := hβ
        rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right_iff.mpr (fun h => absurd h hβ')]
        simp
    by_cases hM0 : M = 0
    · have hh0 : ∀ i : Fin n, h i = 0 := fun i => by
        have hdeg0 : (h i).totalDegree ≤ 0 := hM0 ▸ hh_le i
        have heq : h i = f i := by
          ext α; rw [MvPolynomial.coeff_homogeneousComponent]
          by_cases hα : α ∈ (h i).support
          · have hle : α.sum (fun _ k => k) ≤ (h i).totalDegree :=
              Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ k => k) hα
            have hdegM : Finsupp.degree α = M := by
              change α.sum (fun _ k => k) = M
              omega
            rw [ite_eq_left_iff.mpr (fun h => absurd hdegM h)]
          · simp [Finsupp.notMem_support_iff.mp hα]
        rw [heq, hf_zero i]
      simp only [hh0, zero_mul, Finset.sum_const_zero] at hh_sum
      exact zero_ne_one hh_sum
    · have hMpos : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hless : maxDeg h ≤ M - 1 := Finset.sup_le fun i _ => by
        rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro α hα
        have hle : α.sum (fun _ k => k) ≤ M :=
          le_trans (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ k => k) hα) (hh_le i)
        have hne : α.sum (fun _ k => k) ≠ M := fun heq => by
          have hc0 := congrArg (fun q : MvPolynomial (Fin n) K => q.coeff α) (hf_zero i)
          have hdegM : Finsupp.degree α = M := heq
          rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero,
            ite_eq_left_iff.mpr (fun h => absurd hdegM h)] at hc0
          exact Finsupp.mem_support_iff.mp hα hc0
        exact Nat.le_pred_of_lt (lt_of_le_of_ne hle hne)
      exact Nat.find_min hex (lt_of_le_of_lt hless (Nat.sub_lt hMpos one_pos)) ⟨h, hh_sum, rfl⟩
  · have hDM : D ≤ M := not_lt.mp hMD
    have hMpos : 1 ≤ M := le_trans hD hDM
    let cPos : Fin n → Fin n → MvPolynomial (Fin n) K := fun i j =>
      if i < j then ∑ γ ∈ (f j).support.filter
          (fun γ => D ≤ γ i ∧ ∀ l : Fin n, l < i → γ l < D),
        MvPolynomial.monomial (γ - Finsupp.single i D) (- (f j).coeff γ) else 0
    have hcPos_coeff : ∀ {i j : Fin n}, i < j → ∀ β : Fin n →₀ ℕ,
        (cPos i j).coeff β =
          if ∀ l : Fin n, l < i → β l < D then - (f j).coeff (β + Finsupp.single i D) else 0 := by
      intro i j hij β
      simp only [cPos, hij, ↓reduceIte, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      have hmem_iff : ∀ γ ∈ (f j).support.filter
          (fun γ => D ≤ γ i ∧ ∀ l : Fin n, l < i → γ l < D),
          (γ - Finsupp.single i D = β ↔ γ = β + Finsupp.single i D) := fun γ hγ =>
        ⟨fun hsub => by rw [← hsub]; ext l; by_cases hl : l = i <;>
            simp [hl, (Finset.mem_filter.mp hγ).2.1],
         fun hadd => by rw [hadd]; ext l; by_cases hl : l = i <;> simp [hl]⟩
      by_cases hlt : ∀ l : Fin n, l < i → β l < D
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
        by_cases hsupp : β + Finsupp.single i D ∈ (f j).support
        · have hmem : β + Finsupp.single i D ∈ (f j).support.filter
              (fun γ => D ≤ γ i ∧ ∀ l : Fin n, l < i → γ l < D) :=
            Finset.mem_filter.mpr ⟨hsupp, by simp, fun l hl => by
              simpa [ne_of_lt hl] using hlt l hl⟩
          rw [Finset.sum_eq_single (β + Finsupp.single i D)]
          · have hsub : β + Finsupp.single i D - Finsupp.single i D = β := by
              ext l; by_cases hl : l = i <;> simp [hl]
            simp [hsub]
          · intro γ hγ hne
            exact ite_eq_right_iff.mpr (fun hsub => absurd ((hmem_iff γ hγ).mp hsub) hne)
          · exact fun hnot => absurd hmem hnot
        · rw [Finsupp.notMem_support_iff.mp hsupp, neg_zero]
          refine Finset.sum_eq_zero fun γ hγ => ?_
          have hne : γ ≠ β + Finsupp.single i D := fun heq =>
            hsupp (heq ▸ (Finset.mem_filter.mp hγ).1)
          exact ite_eq_right_iff.mpr (fun hsub => absurd ((hmem_iff γ hγ).mp hsub) hne)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
        refine Finset.sum_eq_zero fun γ hγ => ?_
        have hnot : γ - Finsupp.single i D ≠ β := fun hsub => hlt fun l hl => by
          rw [← hsub]; simpa [ne_of_lt hl] using (Finset.mem_filter.mp hγ).2.2 l hl
        exact ite_eq_right_iff.mpr (fun hsub => absurd hsub hnot)
    let c : Fin n → Fin n → MvPolynomial (Fin n) K := fun i j => cPos i j - cPos j i
    have hc_deg : ∀ i j : Fin n, (c i j).totalDegree ≤ M - D := by
      have hcPos_deg : ∀ a b : Fin n, (cPos a b).totalDegree ≤ M - D := fun a b => by
        by_cases hab : a < b
        · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
          intro β hβ
          have hc0 : (cPos a b).coeff β ≠ 0 := Finsupp.mem_support_iff.mp hβ
          rw [hcPos_coeff hab] at hc0
          split_ifs at hc0 with hlt
          · have hne0 : (f b).coeff (β + Finsupp.single a D) ≠ 0 := by simpa using hc0
            have hdeg := (MvPolynomial.homogeneousComponent_isHomogeneous M (h b)) hne0
            rw [Finsupp.weight_apply] at hdeg
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl] at hdeg
            omega
          · exact absurd rfl hc0
        · simp [cPos, hab]
      intro i j
      rw [show c i j = cPos i j + -cPos j i from sub_eq_add_neg _ _]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (by simpa [MvPolynomial.totalDegree_neg] using max_le (hcPos_deg i j) (hcPos_deg j i))
    have hc_mul : ∀ i : Fin n, ∑ j : Fin n, c i j * MvPolynomial.X j ^ D = f i := by
      intro i; ext α; rw [MvPolynomial.coeff_sum]
      let m : Fin n →₀ ℕ := α + Finsupp.single i D
      let S : Finset (Fin n) := Finset.univ.filter fun l => D ≤ m l
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [m]⟩
      let k : Fin n := S.min' ⟨i, hiS⟩
      have hk_mem : k ∈ S := Finset.min'_mem S ⟨i, hiS⟩
      have hk_le : k ≤ i := Finset.min'_le S i hiS
      have hk_lt_not : ∀ l : Fin n, l < k → ¬ D ≤ m l := fun l hl hm_l =>
        absurd (Finset.min'_le S l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hm_l⟩))
          (not_le_of_gt hl)
      have hterm : ∀ j : Fin n, (c i j * MvPolynomial.X j ^ D).coeff α =
          if i < j then if j ∈ S ∧ k = i then -(f j).coeff (m - Finsupp.single j D) else 0
          else if j < i then if j = k then (f i).coeff α else 0 else 0 := by
        intro j
        rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
        by_cases hij : i < j
        · have hc_eq : c i j = cPos i j := by simp [c, cPos, not_lt_of_gt hij]
          rw [hc_eq]
          by_cases hDj : D ≤ α j
          · have hle : Finsupp.single j D ≤ α := fun l => by
              by_cases hl : l = j
              · subst hl; simp [hDj]
              · simp [hl]
            rw [ite_eq_left_iff.mpr (fun h => absurd hle h), one_mul, hcPos_coeff hij]
            have hm_j : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
              simp [m, ne_of_gt hij, hDj]⟩
            have hcond : (∀ l : Fin n, l < i → (α - Finsupp.single j D) l < D) ↔ k = i := by
              constructor
              · intro hl_lt
                apply le_antisymm hk_le
                by_contra hki
                have hlt_k : k < i := lt_of_not_ge hki
                have h1 : (α - Finsupp.single j D) k < D := hl_lt k hlt_k
                have h2 : m k = (α - Finsupp.single j D) k := by
                  simp [m, ne_of_lt hlt_k, ne_of_lt (lt_trans hlt_k hij)]
                have := (Finset.mem_filter.mp hk_mem).2
                omega
              · intro hki l hl
                have hnot := hk_lt_not l (hki.symm ▸ hl)
                have hml : m l = (α - Finsupp.single j D) l := by
                  simp [m, ne_of_lt hl, ne_of_lt (lt_trans hl hij)]
                omega
            have hsub_eq : (α - Finsupp.single j D) + Finsupp.single i D =
                m - Finsupp.single j D := by
              ext l
              by_cases hlj : l = j
              · subst hlj; simp [m, ne_of_gt hij]
              · by_cases hli : l = i
                · subst hli; simp [m, hij.ne']
                · simp [m, hlj, hli]
            simp only [hij, ↓reduceIte, hm_j, true_and]
            by_cases hki : k = i
            · have h1 := hcond.mpr hki
              rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
                ite_eq_left_iff.mpr (fun h => absurd hki h), hsub_eq]
            · rw [ite_eq_right_iff.mpr (fun h => absurd (hcond.mp h) hki),
                ite_eq_right_iff.mpr (fun h => absurd h hki)]
          · have hnot : ¬ Finsupp.single j D ≤ α := fun hle => hDj (by simpa using hle j)
            have hj_not : j ∉ S := fun hjS => hDj (by
              have := (Finset.mem_filter.mp hjS).2; simpa [m, ne_of_gt hij] using this)
            simp [hij, hnot, hj_not]
        · by_cases hji : j < i
          · have hc_eq : c i j = - cPos j i := by simp [c, cPos, hij]
            rw [hc_eq]
            by_cases hDj : D ≤ α j
            · have hle : Finsupp.single j D ≤ α := fun l => by
                by_cases hl : l = j
                · subst hl; simp [hDj]
                · simp [hl]
              rw [ite_eq_left_iff.mpr (fun h => absurd hle h), one_mul, MvPolynomial.coeff_neg,
                hcPos_coeff hji]
              have hm_j : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
                simp [m, ne_of_lt hji, hDj]⟩
              have hcond : (∀ l : Fin n, l < j → (α - Finsupp.single j D) l < D) ↔ j = k := by
                constructor
                · intro hl_lt
                  apply le_antisymm _ (Finset.min'_le S j hm_j)
                  by_contra hkj
                  have hlt : k < j := lt_of_not_ge hkj
                  have h1 : (α - Finsupp.single j D) k < D := hl_lt k hlt
                  have h2 : D ≤ (α - Finsupp.single j D) k := by
                    have := (Finset.mem_filter.mp hk_mem).2
                    simpa [m, ne_of_lt (lt_trans hlt hji), ne_of_lt hlt] using this
                  omega
                · intro hjk l hl
                  have hnot := hk_lt_not l (hjk ▸ hl)
                  simpa [m, ne_of_lt (lt_trans hl hji), ne_of_lt hl] using hnot
              have hsub_eq : (α - Finsupp.single j D) + Finsupp.single j D = α := by
                ext l
                by_cases hl : l = j
                · subst hl; simp [hDj]
                · simp [hl]
              simp only [hij, ↓reduceIte, hji]
              by_cases hjk : j = k
              · have h1 := hcond.mpr hjk
                rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
                  ite_eq_left_iff.mpr (fun h => absurd hjk h), hsub_eq, neg_neg]
              · rw [ite_eq_right_iff.mpr (fun h => absurd (hcond.mp h) hjk),
                  ite_eq_right_iff.mpr (fun h => absurd h hjk), neg_zero]
            · have hnot : ¬ Finsupp.single j D ≤ α := fun hle => hDj (by simpa using hle j)
              have hjk : j ≠ k := fun heq => hDj (by
                have := (Finset.mem_filter.mp hk_mem).2
                rw [← heq] at this; simpa [m, ne_of_lt hji] using this)
              simp [hij, hji, hnot, hjk]
          · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
            subst heq; simp [c]
      simp_rw [hterm]
      by_cases hki : k = i
      · have hm_coeff : ∑ j ∈ S, (f j).coeff (m - Finsupp.single j D) = 0 := by
          have hm0 := congrArg (fun q : MvPolynomial (Fin n) K => q.coeff m) hf_sum
          rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hm0
          have hm_term : ∀ j : Fin n, (f j * MvPolynomial.X j ^ D).coeff m =
              if j ∈ S then (f j).coeff (m - Finsupp.single j D) else 0 := fun j => by
            rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
            by_cases hjS : j ∈ S
            · have hle : Finsupp.single j D ≤ m := fun l => by
                by_cases hl : l = j
                · subst hl; simp [(Finset.mem_filter.mp hjS).2]
                · simp [hl]
              simp [hjS, hle]
            · have hnot : ¬ Finsupp.single j D ≤ m := fun hle =>
                hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa using hle j⟩)
              simp [hjS, hnot]
          simp_rw [hm_term, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            at hm0
          exact hm0
        have hi_split : ∑ j ∈ S, (f j).coeff (m - Finsupp.single j D) =
            (f i).coeff α + ∑ j ∈ S.filter (fun j => i < j),
              (f j).coeff (m - Finsupp.single j D) := by
          have hS_eq : S = insert i (S.filter (fun j => i < j)) := by
            ext j; simp only [Finset.mem_insert, Finset.mem_filter]
            constructor
            · intro hjS
              have hij_le : i ≤ j := hki ▸ Finset.min'_le S j hjS
              rcases eq_or_lt_of_le hij_le with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨hjS, hlt⟩
            · rintro (rfl | ⟨hjS, _⟩)
              · exact hiS
              · exact hjS
          conv_lhs => rw [hS_eq, Finset.sum_insert (by simp)]
          have hm_sub : m - Finsupp.single i D = α := by
            ext l; by_cases hl : l = i <;> simp [m, hl]
          rw [hm_sub]
        have hterm_eq : ∀ j : Fin n,
            (if i < j then if j ∈ S ∧ k = i then -(f j).coeff (m - Finsupp.single j D) else 0
              else if j < i then if j = k then (f i).coeff α else 0 else 0) =
            if j ∈ S.filter (fun j => i < j) then -(f j).coeff (m - Finsupp.single j D) else 0 := by
          intro j
          by_cases hij : i < j
          · simp [hij, hki]
          · rcases eq_or_lt_of_le (not_lt.mp hij) with rfl | hji
            · simp
            · have hjk : j ≠ k := hki ▸ ne_of_lt hji
              simp [hij, hji, hjk]
        simp_rw [hterm_eq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_neg_distrib]
        have hsum0 := hm_coeff
        rw [hi_split] at hsum0
        exact (eq_neg_of_add_eq_zero_left hsum0).symm
      · have hk_lt : k < i := lt_of_le_of_ne hk_le hki
        have hterm_eq : ∀ j : Fin n,
            (if i < j then if j ∈ S ∧ k = i then -(f j).coeff (m - Finsupp.single j D) else 0
              else if j < i then if j = k then (f i).coeff α else 0 else 0) =
            if j = k then (f i).coeff α else 0 := fun j => by
          by_cases hij : i < j
          · simp [hij, hki, ne_of_gt (lt_trans hk_lt hij)]
          · by_cases hji : j < i
            · simp [hij, hji]
            · have hji_eq : j = i := le_antisymm (not_lt.mp hij) (not_lt.mp hji)
              subst hji_eq; simp [Ne.symm hki]
        simp_rw [hterm_eq]
        simp
    let h' : Fin n → MvPolynomial (Fin n) K := fun i => h i - ∑ j : Fin n, c i j * u j
    have hskew_sum : ∑ i : Fin n, ∑ j : Fin n, c i j * u j * u i = 0 := by
      have hsplit : ∀ i j : Fin n, c i j * u j * u i =
          cPos i j * (u j * u i) - cPos j i * (u i * u j) := fun i j => by
        simp only [c, sub_mul]; ring
      simp_rw [hsplit, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j => cPos j i * (u i * u j)), sub_self]
    have hh'_sum : ∑ i : Fin n, h' i * u i = 1 := by
      have hsub : ∀ i : Fin n, h' i * u i = h i * u i - ∑ j : Fin n, c i j * u j * u i :=
        fun i => by
        simp only [h', sub_mul, Finset.sum_mul]
      simp_rw [hsub, Finset.sum_sub_distrib, hh_sum, hskew_sum, sub_zero]
    have hh'_deg : maxDeg h' ≤ M - 1 := Finset.sup_le fun i _ => by
      have hrewrite : h' i = (h i - f i) + ∑ j : Fin n, c i j * g j := by
        have hsum_u : ∑ j : Fin n, c i j * u j =
            (∑ j : Fin n, c i j * MvPolynomial.X j ^ D) - ∑ j : Fin n, c i j * g j := by
          simp only [u, mul_sub, Finset.sum_sub_distrib]
        dsimp only [h']
        rw [hsum_u, hc_mul i]; ring
      rw [hrewrite]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro α hα
        have hsupp : α ∈ (h i).support := by
          by_contra hnot
          have h1c : (h i).coeff α = 0 := Finsupp.notMem_support_iff.mp hnot
          have h2c : (f i).coeff α = 0 := by
            rw [MvPolynomial.coeff_homogeneousComponent]; split_ifs <;> simp [h1c]
          exact Finsupp.mem_support_iff.mp hα (by simp [h1c, h2c])
        have hle_M : α.sum (fun _ k => k) ≤ M :=
          le_trans (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ k => k) hsupp) (hh_le i)
        have hne_M : α.sum (fun _ k => k) ≠ M := fun heq => by
          have hdegM : Finsupp.degree α = M := heq
          refine Finsupp.mem_support_iff.mp hα ?_
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent,
            ite_eq_left_iff.mpr (fun h => absurd hdegM h), sub_self]
        exact Nat.le_pred_of_lt (lt_of_le_of_ne hle_M hne_M)
      · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have := hc_deg i j; have := hg j; omega
    exact Nat.find_min hex (lt_of_le_of_lt hh'_deg (Nat.sub_lt hMpos one_pos)) ⟨h', hh'_sum, rfl⟩

/-- **Claim 12** (Kumar's Lemma 3.2, `paper.md:265-271`): for `D ≥ 1` and polynomials `g₁, …, gₙ`
of total degree at most `D - 1`, the variety `V(x₁^D - g₁, …, xₙ^D - gₙ)` over an algebraically
closed field is nonempty and zero-dimensional. -/
theorem claim_12 (K : Type*) [Field K] [IsAlgClosed K] {n D : ℕ} (hD : 1 ≤ D)
    (g : Fin n → MvPolynomial (Fin n) K) (hg : ∀ i, (g i).totalDegree ≤ D - 1) :
    affineDim K (affineVariety K (Set.range fun i : Fin n => MvPolynomial.X i ^ D - g i)) = 0 := by
  let S : Set (MvPolynomial (Fin n) K) := Set.range fun i : Fin n => MvPolynomial.X i ^ D - g i
  let I : Ideal (MvPolynomial (Fin n) K) := Ideal.span S
  have hfin : Module.Finite K (MvPolynomial (Fin n) K ⧸ I) :=
    finite_quotient_of_leading_pows K hD g hg
  have hle0 : affineDim K (affineVariety K S) ≤ 0 := by
    rw [affineDim_eq, affineVariety_eq, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
      ringKrullDim_quotient_radical]
    exact ringKrullDim_le_zero_of_moduleFinite K (MvPolynomial (Fin n) K ⧸ I)
  have h1 : (1 : MvPolynomial (Fin n) K) ∉ I := one_notMem_span_pow_sub K hD g hg
  have hne : (affineVariety K S).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, affineVariety_eq] at hempty
    have hrad : I.radical = ⊤ := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := K) (K := K) I, hempty,
        MvPolynomial.vanishingIdeal_empty]
    have h1rad : (1 : MvPolynomial (Fin n) K) ∈ I.radical := by rw [hrad]; trivial
    rcases Ideal.mem_radical_iff.mp h1rad with ⟨k, hk⟩
    rw [one_pow] at hk
    exact h1 hk
  have h0le : 0 ≤ affineDim K (affineVariety K S) := by
    rcases hne with ⟨a, ha⟩
    rw [affineDim_eq]
    have hvan_ne : MvPolynomial.vanishingIdeal K (affineVariety K S) ≠ ⊤ := by
      intro htop
      have h1mem : (1 : MvPolynomial (Fin n) K) ∈
          MvPolynomial.vanishingIdeal K (affineVariety K S) := by rw [htop]; trivial
      have := (MvPolynomial.mem_vanishingIdeal_iff.mp h1mem) a ha
      simp at this
    have : Nontrivial (MvPolynomial (Fin n) K ⧸
        MvPolynomial.vanishingIdeal K (affineVariety K S)) :=
      Ideal.Quotient.nontrivial_iff.mpr hvan_ne
    exact ringKrullDim_nonneg_of_nontrivial
  exact le_antisymm hle0 h0le

/-! ### 4. Lower bound from quadratic polynomial identities (Lemma 11) -/

/-- Casting a natural number `n` to a field `K` is nonzero if and only if `ringChar K ∤ n`. -/
theorem natCast_ne_zero_of_not_dvd_char (K : Type*) [Field K] {n : ℕ}
    (hdvd : ¬ ringChar K ∣ n) : (n : K) ≠ 0 := by
  intro h0
  exact hdvd ((CharP.cast_eq_zero_iff K (ringChar K) n).mp h0)

private lemma totalDegree_pderiv_le {K : Type*} [CommSemiring K] {n : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) K) : (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hcoeff : (MvPolynomial.pderiv i p).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hp_supp : m + Finsupp.single i 1 ∈ p.support :=
    Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
  have hle : (m + Finsupp.single i 1).sum (fun _ k => k) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ k => k) hp_supp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hle
  omega

private lemma pderiv_powerSumPoly {K : Type*} [CommRing K] (n : ℕ) (k : Fin n) :
    MvPolynomial.pderiv k (powerSumPoly K n) =
      MvPolynomial.C (n : K) * MvPolynomial.X k ^ (n - 1) := by
  classical
  rw [powerSumPoly_eq, map_sum]
  have hterm : ∀ i : Fin n, MvPolynomial.pderiv k (MvPolynomial.X i ^ n : MvPolynomial (Fin n) K) =
      if i = k then MvPolynomial.C (n : K) * MvPolynomial.X k ^ (n - 1) else 0 := by
    intro i
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp_rw [hterm]
  simp

/-- **Lemma 11** (`paper.md:238-272`): if
`∑_{i=1}^n x_i^n + ∑_{j=1}^r A_j B_j = R + ∑_{i=1}^m P_i Q_i`
with `deg(R) ≤ n - 1`, `char(K) ∤ n`, and `V(P, Q, A, B)` nonempty over an algebraically closed
field `K`, then `n ≤ 2 * m + 2 * r`. -/
theorem lemma_11 (K : Type*) [Field K] [IsAlgClosed K] {n m r : ℕ}
    (hchar : (n : K) ≠ 0)
    (P Q : Fin m → MvPolynomial (Fin n) K)
    (A B : Fin r → MvPolynomial (Fin n) K)
    (R : MvPolynomial (Fin n) K) (hR : R.totalDegree ≤ n - 1)
    (hne : (affineVariety K (Set.range P ∪ Set.range Q ∪ Set.range A ∪ Set.range B)).Nonempty)
    (hid : powerSumPoly K n + ∑ j : Fin r, A j * B j = R + ∑ i : Fin m, P i * Q i) :
    n ≤ 2 * m + 2 * r := by
  have hn_ne : n ≠ 0 := by
    intro h0; subst h0; exact hchar Nat.cast_zero
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn_ne
  rcases Nat.eq_or_lt_of_le hn_pos with rfl | hn2
  · exfalso
    rcases hne with ⟨a, ha⟩
    have h0 := congrArg (MvPolynomial.pderiv (0 : Fin 1)) hid
    simp only [map_add, map_sum, pderiv_powerSumPoly, MvPolynomial.pderiv_mul, Nat.sub_self,
      pow_zero, mul_one, Nat.cast_one, map_one] at h0
    have hR0 : MvPolynomial.pderiv (0 : Fin 1) R = 0 := by
      ext α
      rw [MvPolynomial.coeff_pderiv]
      have hlt : R.totalDegree < (α + Finsupp.single 0 1).sum (fun _ k => k) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
        omega
      rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt, zero_mul]
      simp
    rw [hR0, zero_add] at h0
    have hev := congrArg (MvPolynomial.eval a) h0
    have haP : ∀ i : Fin m, MvPolynomial.eval a (P i) = 0 := fun i =>
      (mem_affineVariety_iff.mp ha) (P i) (Or.inl (Or.inl (Or.inl (Set.mem_range_self i))))
    have haQ : ∀ i : Fin m, MvPolynomial.eval a (Q i) = 0 := fun i =>
      (mem_affineVariety_iff.mp ha) (Q i) (Or.inl (Or.inl (Or.inr (Set.mem_range_self i))))
    have haA : ∀ j : Fin r, MvPolynomial.eval a (A j) = 0 := fun j =>
      (mem_affineVariety_iff.mp ha) (A j) (Or.inl (Or.inr (Set.mem_range_self j)))
    have haB : ∀ j : Fin r, MvPolynomial.eval a (B j) = 0 := fun j =>
      (mem_affineVariety_iff.mp ha) (B j) (Or.inr (Set.mem_range_self j))
    simp only [map_add, map_sum, map_mul, map_one, haP, haQ, haA, haB, mul_zero, zero_mul,
      add_zero, Finset.sum_const_zero] at hev
    exact one_ne_zero hev
  · let D : ℕ := n - 1
    have hD : 1 ≤ D := by omega
    let g : Fin n → MvPolynomial (Fin n) K := fun k =>
      MvPolynomial.C (n : K)⁻¹ * MvPolynomial.pderiv k R
    have hg : ∀ k : Fin n, (g k).totalDegree ≤ D - 1 := fun k =>
      le_trans (le_trans (MvPolynomial.totalDegree_mul _ _)
        (by rw [MvPolynomial.totalDegree_C, zero_add]))
        (le_trans (totalDegree_pderiv_le k R) (by omega))
    let V : Set (Fin n → K) :=
      affineVariety K (Set.range P ∪ Set.range Q ∪ Set.range A ∪ Set.range B)
    let W : Set (Fin n → K) :=
      affineVariety K (Set.range fun k : Fin n => MvPolynomial.X k ^ D - g k)
    have hVW : V ⊆ W := by
      intro a ha
      rw [mem_affineVariety_iff]
      rintro _ ⟨k, rfl⟩
      dsimp only
      have hid_k := congrArg (MvPolynomial.pderiv k) hid
      simp only [map_add, map_sum, pderiv_powerSumPoly, MvPolynomial.pderiv_mul] at hid_k
      have hid_sub : MvPolynomial.C (n : K) * MvPolynomial.X k ^ D - MvPolynomial.pderiv k R =
          (∑ i : Fin m, (MvPolynomial.pderiv k (P i) * Q i + P i * MvPolynomial.pderiv k (Q i))) -
          (∑ j : Fin r, (MvPolynomial.pderiv k (A j) * B j +
            A j * MvPolynomial.pderiv k (B j))) :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [hid_k, add_comm])
      have hid_mul : MvPolynomial.X k ^ D - g k = MvPolynomial.C (n : K)⁻¹ *
          ((∑ i : Fin m, (MvPolynomial.pderiv k (P i) * Q i + P i * MvPolynomial.pderiv k (Q i))) -
          (∑ j : Fin r, (MvPolynomial.pderiv k (A j) * B j +
            A j * MvPolynomial.pderiv k (B j)))) := by
        rw [← hid_sub, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hchar, map_one, one_mul]
      rw [hid_mul, map_mul]
      have haP : ∀ i : Fin m, MvPolynomial.eval a (P i) = 0 := fun i =>
        (mem_affineVariety_iff.mp ha) (P i) (Or.inl (Or.inl (Or.inl (Set.mem_range_self i))))
      have haQ : ∀ i : Fin m, MvPolynomial.eval a (Q i) = 0 := fun i =>
        (mem_affineVariety_iff.mp ha) (Q i) (Or.inl (Or.inl (Or.inr (Set.mem_range_self i))))
      have haA : ∀ j : Fin r, MvPolynomial.eval a (A j) = 0 := fun j =>
        (mem_affineVariety_iff.mp ha) (A j) (Or.inl (Or.inr (Set.mem_range_self j)))
      have haB : ∀ j : Fin r, MvPolynomial.eval a (B j) = 0 := fun j =>
        (mem_affineVariety_iff.mp ha) (B j) (Or.inr (Set.mem_range_self j))
      simp only [map_sub, map_sum, map_add, map_mul, haP, haQ, haA, haB, mul_zero, zero_mul,
        add_zero, sub_zero, Finset.sum_const_zero]
    have hdim_le : affineDim K V ≤ 0 := by
      calc
        affineDim K V ≤ affineDim K W := lemma_6 K hVW
        _ = 0 := claim_12 K hD g hg
    by_contra hlt
    push Not at hlt
    classical
    let S : Finset (MvPolynomial (Fin n) K) :=
      Finset.univ.image P ∪ Finset.univ.image Q ∪ Finset.univ.image A ∪ Finset.univ.image B
    have hS_set : (S : Set (MvPolynomial (Fin n) K)) =
        Set.range P ∪ Set.range Q ∪ Set.range A ∪ Set.range B := by
      simp [S, Finset.coe_union, Finset.coe_image, Set.union_assoc]
    have hS_card : S.card ≤ 2 * m + 2 * r := by
      have h1 : S.card ≤ (Finset.univ.image P ∪ Finset.univ.image Q ∪ Finset.univ.image A).card +
          (Finset.univ.image B).card := Finset.card_union_le _ _
      have h2 := Finset.card_union_le
        (Finset.univ.image P ∪ Finset.univ.image Q) (Finset.univ.image A)
      have h3 := Finset.card_union_le (Finset.univ.image P) (Finset.univ.image Q)
      have hP : (Finset.univ.image P).card ≤ m := by
        simpa using Finset.card_image_le (f := P) (s := Finset.univ)
      have hQ : (Finset.univ.image Q).card ≤ m := by
        simpa using Finset.card_image_le (f := Q) (s := Finset.univ)
      have hA : (Finset.univ.image A).card ≤ r := by
        simpa using Finset.card_image_le (f := A) (s := Finset.univ)
      have hB : (Finset.univ.image B).card ≤ r := by
        simpa using Finset.card_image_le (f := B) (s := Finset.univ)
      linarith
    have hcard_le : S.card ≤ n := le_trans hS_card (le_of_lt hlt)
    have hneS : (affineVariety K (S : Set (MvPolynomial (Fin n) K))).Nonempty := by
      simpa [hS_set] using hne
    have hdim_ge : ((n - S.card : ℕ) : WithBot ℕ∞) ≤ affineDim K V := by
      simpa [V, hS_set] using lemma_5 K S hcard_le hneS
    have hsub0 : ((n - S.card : ℕ) : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) :=
      le_trans hdim_ge hdim_le
    have hsub_nat : n - S.card ≤ 0 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hsub0)
    omega

/-- Rational-arithmetic form of **Lemma 11** (`paper.md:238-272`):
`(n : ℚ) / 2 - r ≤ m`. -/
theorem lemma_11_rat (K : Type*) [Field K] [IsAlgClosed K] {n m r : ℕ}
    (hchar : (n : K) ≠ 0)
    (P Q : Fin m → MvPolynomial (Fin n) K)
    (A B : Fin r → MvPolynomial (Fin n) K)
    (R : MvPolynomial (Fin n) K) (hR : R.totalDegree ≤ n - 1)
    (hne : (affineVariety K (Set.range P ∪ Set.range Q ∪ Set.range A ∪ Set.range B)).Nonempty)
    (hid : powerSumPoly K n + ∑ j : Fin r, A j * B j = R + ∑ i : Fin m, P i * Q i) :
    (n : ℚ) / 2 - (r : ℚ) ≤ (m : ℚ) := by
  have h := lemma_11 K hchar P Q A B R hR hne hid
  have hq : (n : ℚ) ≤ 2 * (m : ℚ) + 2 * (r : ℚ) := by exact_mod_cast h
  linarith

end Papers.lipics_ccc_2020_2
