module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08544.SU2ClassKernel

import PaperLib.RepresentationTheory.SU2.ClebschGordan
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.RepresentationTheory.Compact.Character.Basic
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.RepresentationTheory.Continuous.Schur
import TauCeti.RepresentationTheory.SU2.Completeness

/-!
# `SU(2)` Isotypic Projectors, Casimir Bounds, and Schur Scalar Action

This module builds on `Papers.arxiv_2005_08544.SU2ClassKernel` to develop the `SU(2)` isotypic
decomposition and uniform-in-`d` bounds needed for Lemma 23 (`lma:est-T`) in Section 3.3 of
Walter D. van Suijlekom, *Gromov--Hausdorff convergence of state spaces for spectral truncations*
(`arXiv:2005.08544v1`):

- Isotypic projectors `fuzzyIsoProj d k` on `L(V_{d+1})`, their `SU(2)`-equivariance, and the
  scalar identity for `k = 0`;
- The class-function kernel average `fuzzyClassAvg d m T` and its expansion in terms of
  `fuzzyIsoProj d k T`;
- The `su(2)` Casimir operator `fuzzyCasimir`, its eigenvalue `k(k + 1)` on the spin-`k`
  representation, integration by parts on `SU(2)`, and uniform-in-`d` norm bounds
  `‖P_k(T)‖ ≤ C_k · L_d(T)` for `k > 0`;
- Multiplicity-free decomposition of the conjugation representation on `L(V_{d+1})` and Schur
  scalar action `exists_scalar_on_fuzzyIsoProj` for any `SU(2)`-equivariant endomorphism.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2005_08544

noncomputable section

section IsotypicProjectors

private lemma clm_neg_one_smul {d : ℕ} (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (-1 : ℂ) • T = -T :=
  ContinuousLinearMap.ext fun v ↦ neg_one_smul ℂ (T v)

private lemma clm_zero_smul {d : ℕ} (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (0 : ℂ) • T = 0 :=
  ContinuousLinearMap.ext fun v ↦ zero_smul ℂ (T v)

private lemma clm_smul_zero {d : ℕ} (c : ℂ) :
    c • (0 : FuzzyV d →L[ℂ] FuzzyV d) = 0 :=
  ContinuousLinearMap.ext fun _ ↦ smul_zero c

private lemma clm_neg_smul {d : ℕ} (c : ℂ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (-c) • T = -(c • T) :=
  ContinuousLinearMap.ext fun v ↦ neg_smul c (T v)

private lemma clm_add_smul {d : ℕ} (c₁ c₂ : ℂ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (c₁ + c₂) • T = c₁ • T + c₂ • T :=
  ContinuousLinearMap.ext fun v ↦ add_smul c₁ c₂ (T v)

private lemma clm_smul_add {d : ℕ} (c : ℂ) (T₁ T₂ : FuzzyV d →L[ℂ] FuzzyV d) :
    c • (T₁ + T₂) = c • T₁ + c • T₂ :=
  ContinuousLinearMap.ext fun v ↦ smul_add c (T₁ v) (T₂ v)

private lemma clm_smul_neg {d : ℕ} (c : ℂ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    c • (-T) = -(c • T) :=
  ContinuousLinearMap.ext fun v ↦ smul_neg c (T v)

private lemma clm_sum_smul {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (∑ i ∈ s, f i) • T = ∑ i ∈ s, f i • T :=
  ContinuousLinearMap.ext fun v ↦ by
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, Finset.sum_smul]

private lemma clm_real_smul {d : ℕ} (r : ℝ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    r • T = (r : ℂ) • T :=
  ContinuousLinearMap.ext fun _ ↦ rfl

private lemma clm_neg_mul {d : ℕ} (A B : FuzzyV d →L[ℂ] FuzzyV d) :
    (-A) * B = -(A * B) := neg_mul A B

private lemma clm_mul_neg {d : ℕ} (A B : FuzzyV d →L[ℂ] FuzzyV d) :
    A * (-B) = -(A * B) := mul_neg A B

private lemma continuous_finset_sum_aux {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ j ∈ t, Integrable (f j) μ) →
      Integrable (fun a ↦ ∑ j ∈ t, f j a) μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert j t hjt ih =>
      intro ht
      have hfun : (fun a ↦ ∑ k ∈ insert j t, f k a) = fun a ↦ f j a + ∑ k ∈ t, f k a :=
        funext fun a ↦ Finset.sum_insert hjt
      rw [hfun]
      exact (ht j (Finset.mem_insert_self j t)).add
        (ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a :=
      funext fun a ↦ Finset.sum_insert hi
    rw [hfun, MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s))
        (hsum_int s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

/-- The `k`-th isotypic projector on `L(V_{d+1})` for the conjugation action of `SU(2)`:
`P_k(T) = (2k + 1) ∫_{SU(2)} χ_{2k}(g) α_g(T) dg`. -/
def fuzzyIsoProj (d k : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →L[ℂ] FuzzyV d :=
  ((2 * k + 1 : ℂ)) •
    ∫ g, evenChar k g • fuzzyConjugation d g T ∂TauCeti.haarProb TauCeti.SU2

theorem fuzzyIsoProj_def (d k : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyIsoProj d k T =
      ((2 * k + 1 : ℂ)) •
        ∫ g, evenChar k g • fuzzyConjugation d g T ∂TauCeti.haarProb TauCeti.SU2 := by rfl

private lemma integrable_evenChar_smul_fuzzyConjugation (d k : ℕ)
    (T : FuzzyV d →L[ℂ] FuzzyV d) :
    Integrable (fun g : TauCeti.SU2 ↦ evenChar k g • fuzzyConjugation d g T)
      (TauCeti.haarProb TauCeti.SU2) :=
  ((continuous_evenChar k).smul (continuous_fuzzyConjugation d T)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem fuzzyIsoProj_add (d k : ℕ) (S T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyIsoProj d k (S + T) = fuzzyIsoProj d k S + fuzzyIsoProj d k T := by
  simp only [fuzzyIsoProj_def, fuzzyConjugation_add, smul_add]
  rw [MeasureTheory.integral_add (integrable_evenChar_smul_fuzzyConjugation d k S)
    (integrable_evenChar_smul_fuzzyConjugation d k T), smul_add]

theorem fuzzyIsoProj_smul (d k : ℕ) (c : ℂ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyIsoProj d k (c • T) = c • fuzzyIsoProj d k T := by
  simp only [fuzzyIsoProj_def, fuzzyConjugation_smul]
  have hfn : (fun g : TauCeti.SU2 ↦ evenChar k g • (c • fuzzyConjugation d g T)) =
      fun g ↦ c • (evenChar k g • fuzzyConjugation d g T) := funext fun g ↦ smul_comm _ _ _
  rw [hfn, MeasureTheory.integral_smul, smul_comm]

theorem fuzzyIsoProj_comm_fuzzyConjugation (d k : ℕ) (h : TauCeti.SU2)
    (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyConjugation d h (fuzzyIsoProj d k T) =
      fuzzyIsoProj d k (fuzzyConjugation d h T) := by
  simp only [fuzzyIsoProj_def, fuzzyConjugation_smul]
  congr 1
  let L : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] (FuzzyV d →L[ℂ] FuzzyV d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ fuzzyConjugation d h X
        map_add' := fun X Y ↦ fuzzyConjugation_add d h X Y
        map_smul' := fun c X ↦ fuzzyConjugation_smul d h c X }
  have hcomm := ContinuousLinearMap.integral_comp_comm L
    (integrable_evenChar_smul_fuzzyConjugation d k T)
  change L (∫ g, evenChar k g • fuzzyConjugation d g T ∂TauCeti.haarProb TauCeti.SU2) = _
  rw [← hcomm]
  have h1 : (fun g : TauCeti.SU2 ↦ L (evenChar k g • fuzzyConjugation d g T)) =
      fun g ↦ evenChar k g • fuzzyConjugation d (h * g) T := by
    funext g
    change fuzzyConjugation d h (evenChar k g • fuzzyConjugation d g T) = _
    rw [fuzzyConjugation_smul, fuzzyConjugation_mul]
  rw [h1]
  have hleft := MeasureTheory.integral_mul_left_eq_self (μ := TauCeti.haarProb TauCeti.SU2)
    (fun g : TauCeti.SU2 ↦ evenChar k g • fuzzyConjugation d (h * g) T) h⁻¹
  have hright := MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.haarProb TauCeti.SU2)
    (fun g : TauCeti.SU2 ↦ evenChar k (h⁻¹ * g) • fuzzyConjugation d (h * (h⁻¹ * g)) T) h
  rw [← hleft, ← hright]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  have hconj : evenChar k (h⁻¹ * (g * h)) = evenChar k g := by
    have hmul : h⁻¹ * (g * h) = h⁻¹ * g * (h⁻¹)⁻¹ := by group
    rw [hmul, evenChar_conj]
  have hmul2 : h * (h⁻¹ * (g * h)) = g * h := by group
  rw [hconj, hmul2, fuzzyConjugation_mul]

theorem fuzzyIsoProj_zero_eq_smul_one (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ∃ c : ℂ, fuzzyIsoProj d 0 T = c • (1 : FuzzyV d →L[ℂ] FuzzyV d) := by
  have hinv : ∀ h : TauCeti.SU2, fuzzyConjugation d h (fuzzyIsoProj d 0 T) =
      fuzzyIsoProj d 0 T := fun h ↦ by
    simp only [fuzzyIsoProj_def, Nat.cast_zero, mul_zero, zero_add, one_smul, evenChar_zero]
    let L : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] (FuzzyV d →L[ℂ] FuzzyV d) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ fuzzyConjugation d h X
          map_add' := fun X Y ↦ fuzzyConjugation_add d h X Y
          map_smul' := fun c X ↦ fuzzyConjugation_smul d h c X }
    have hint : Integrable (fun g : TauCeti.SU2 ↦ fuzzyConjugation d g T)
        (TauCeti.haarProb TauCeti.SU2) :=
      (continuous_fuzzyConjugation d T).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomm := ContinuousLinearMap.integral_comp_comm L hint
    change L (∫ g, fuzzyConjugation d g T ∂TauCeti.haarProb TauCeti.SU2) = _
    rw [← hcomm]
    have hfun : (fun g : TauCeti.SU2 ↦ L (fuzzyConjugation d g T)) =
        fun g ↦ fuzzyConjugation d (h * g) T := by
      funext g; exact (fuzzyConjugation_mul d h g T).symm
    rw [hfun]
    exact MeasureTheory.integral_mul_left_eq_self (μ := TauCeti.haarProb TauCeti.SU2)
      (fun g ↦ fuzzyConjugation d g T) h
  have hcomm : ∀ j k : Fin 3,
      fuzzyGen d j k * fuzzyIsoProj d 0 T - fuzzyIsoProj d 0 T * fuzzyGen d j k = 0 := by
    intro j k
    have hd1 := hasDerivAt_fuzzyConjugation d j k (fuzzyIsoProj d 0 T)
    have hfn : (fun t : ℝ ↦ fuzzyConjugation d (su2RotSubgroup j k t) (fuzzyIsoProj d 0 T)) =
        fun _ ↦ fuzzyIsoProj d 0 T := funext fun t ↦ hinv (su2RotSubgroup j k t)
    rw [hfn] at hd1
    exact hd1.unique (hasDerivAt_const 0 (fuzzyIsoProj d 0 T))
  exact eq_smul_one_of_commute_fuzzyGen d (hcomm 0 1) (hcomm 0 2)

/-- The `SU(2)` class-function kernel average of `T ∈ L(V_{d+1})`:
`∫_{SU(2)} K_m(g) α_g(T) dg`. -/
def fuzzyClassAvg (d m : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →L[ℂ] FuzzyV d :=
  ∫ g, (su2ClassKernel m g : ℂ) • fuzzyConjugation d g T ∂TauCeti.haarProb TauCeti.SU2

theorem fuzzyClassAvg_def (d m : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyClassAvg d m T =
      ∫ g, (su2ClassKernel m g : ℂ) • fuzzyConjugation d g T ∂TauCeti.haarProb TauCeti.SU2 := by
  rfl

/-- Expansion of the class-function kernel average `fuzzyClassAvg d m T` into a finite linear
combination of the isotypic projectors `fuzzyIsoProj d k T` (`0 ≤ k ≤ m`), with real coefficients
independent of `d` and `T`. -/
theorem exists_fuzzyClassAvg_eq_sum_fuzzyIsoProj (m : ℕ) :
    ∃ b : Fin (m + 1) → ℝ, ∀ (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d),
      fuzzyClassAvg d m T =
        ∑ k : Fin (m + 1),
          (b k : ℂ) • (((2 * k.1 + 1 : ℂ)⁻¹) • fuzzyIsoProj d k.1 T) := by
  obtain ⟨b, hb⟩ := exists_su2ClassKernel_character_expansion m
  refine ⟨b, fun d T ↦ ?_⟩
  rw [fuzzyClassAvg_def]
  have hpt : (fun g : TauCeti.SU2 ↦ (su2ClassKernel m g : ℂ) • fuzzyConjugation d g T) =
      fun g ↦ ∑ k : Fin (m + 1),
        (b k : ℂ) • (evenChar k.1 g • fuzzyConjugation d g T) := by
    funext g
    rw [hb g, clm_sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul]
  rw [hpt, integral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_smul]
    congr 1
    have hne : (2 * k.1 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k.1)
    rw [fuzzyIsoProj_def, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · intro k _
    exact (integrable_evenChar_smul_fuzzyConjugation d k.1 T).smul (b k : ℂ)

/-- The `su(2)` Casimir element `-(L_{01}^2 + L_{02}^2 + L_{12}^2)` acts as the scalar
`k(k + 1)` on the irreducible spin-`k` representation `FuzzyV (2 * k)`. -/
theorem fuzzyCasimir_on_evenRep (k : ℕ) :
    -(fuzzyGen (2 * k) 0 1 ^ 2 + fuzzyGen (2 * k) 0 2 ^ 2 + fuzzyGen (2 * k) 1 2 ^ 2) =
      ((k * (k + 1) : ℕ) : ℂ) • (1 : FuzzyV (2 * k) →L[ℂ] FuzzyV (2 * k)) := by
  set d : ℕ := 2 * k
  set L01 := fuzzyGen d 0 1
  set L02 := fuzzyGen d 0 2
  set L12 := fuzzyGen d 1 2
  set C := -(L01 ^ 2 + L02 ^ 2 + L12 ^ 2)
  have hcomm01_02 : L01 * L02 - L02 * L01 = -L12 := by
    simpa [L01, L02, L12] using fuzzyGen_comm d 0 1 0 2
  have hcomm01_12 : L01 * L12 - L12 * L01 = L02 := by
    simpa [L01, L02, L12] using fuzzyGen_comm d 0 1 1 2
  have hcomm02_12 : L02 * L12 - L12 * L02 = -L01 := by
    simpa [L01, L02, L12] using fuzzyGen_comm d 0 2 1 2
  have hcomm_sq : ∀ A B : FuzzyV d →L[ℂ] FuzzyV d,
      A * B ^ 2 - B ^ 2 * A = (A * B - B * A) * B + B * (A * B - B * A) := fun A B ↦ by
    rw [sq, mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]
    abel
  have hC01 : L01 * C - C * L01 = 0 := by
    have h1 : L01 * (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) - (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) * L01 =
        (L01 * L01 ^ 2 - L01 ^ 2 * L01) + (L01 * L02 ^ 2 - L02 ^ 2 * L01) +
        (L01 * L12 ^ 2 - L12 ^ 2 * L01) := by
      simp only [mul_add, add_mul]; abel
    have h2 : L01 * (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) - (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) * L01 = 0 := by
      rw [h1, hcomm_sq L01 L01, hcomm_sq L01 L02, hcomm_sq L01 L12,
        sub_self, hcomm01_02, hcomm01_12]
      simp only [zero_mul, mul_zero, add_zero, zero_add, clm_neg_mul, clm_mul_neg]
      abel
    calc L01 * C - C * L01
        = -(L01 * (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) - (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) * L01) := by
          simp only [C, clm_mul_neg, clm_neg_mul]; abel
      _ = 0 := by rw [h2, neg_zero]
  have hC02 : L02 * C - C * L02 = 0 := by
    have hcomm02_01 : L02 * L01 - L01 * L02 = L12 := by
      rw [← neg_sub, hcomm01_02, neg_neg]
    have h1 : L02 * (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) - (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) * L02 =
        (L02 * L01 ^ 2 - L01 ^ 2 * L02) + (L02 * L02 ^ 2 - L02 ^ 2 * L02) +
        (L02 * L12 ^ 2 - L12 ^ 2 * L02) := by
      simp only [mul_add, add_mul]; abel
    have h2 : L02 * (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) - (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) * L02 = 0 := by
      rw [h1, hcomm_sq L02 L01, hcomm_sq L02 L02, hcomm_sq L02 L12,
        sub_self, hcomm02_01, hcomm02_12]
      simp only [zero_mul, mul_zero, add_zero, clm_neg_mul, clm_mul_neg]
      abel
    calc L02 * C - C * L02
        = -(L02 * (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) - (L01 ^ 2 + L02 ^ 2 + L12 ^ 2) * L02) := by
          simp only [C, clm_mul_neg, clm_neg_mul]; abel
      _ = 0 := by rw [h2, neg_zero]
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute_fuzzyGen d hC01 hC02
  suffices hce : c = ((k * (k + 1) : ℕ) : ℂ) by rw [hc, hce]
  let e_top : FuzzyV d := EuclideanSpace.single (Fin.last d) 1
  have heval := congrArg (fun X : FuzzyV d →L[ℂ] FuzzyV d ↦ X e_top (Fin.last d)) hc
  have hrhs : (c • (1 : FuzzyV d →L[ℂ] FuzzyV d)) e_top (Fin.last d) = c := by
    simp [e_top, EuclideanSpace.single]
  rw [hrhs] at heval
  rw [← heval]
  have hL01_top : L01 e_top = ((k : ℂ) * Complex.I) • e_top := by
    ext i
    rw [show L01 = fuzzyGen d 0 1 from rfl, fuzzyGen_def, derivedRepMat_apply]
    simp only [su2GenMat_01, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, PiLp.smul_apply,
      smul_eq_mul, e_top, EuclideanSpace.single]
    by_cases hi : i = Fin.last d
    · subst hi
      simp [d]; ring
    · simp [hi]
  have hL01_sq : (L01 ^ 2) e_top (Fin.last d) = -((k : ℂ) ^ 2) := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hL01_top, map_smul,
      hL01_top, smul_smul]
    simp only [PiLp.smul_apply, smul_eq_mul, e_top, EuclideanSpace.single]
    have h1 : (PiLp.single 2 (Fin.last d) (1 : ℂ) : FuzzyV d) (Fin.last d) = 1 := by simp
    rw [h1, mul_one]
    calc ((k : ℂ) * Complex.I) * ((k : ℂ) * Complex.I)
        = (k : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = -((k : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  cases k with
  | zero =>
    have hzero_gen : ∀ j l : Fin 3, fuzzyGen 0 j l e_top 0 = 0 := fun j l ↦ by
      rw [fuzzyGen_def, derivedRepMat_apply]
      simp [e_top]
    have h02_0 : (L02 ^ 2) e_top (Fin.last d) = 0 := by
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have : L02 e_top = 0 := by ext i; fin_cases i; exact hzero_gen 0 2
      rw [this, map_zero]; rfl
    have h12_0 : (L12 ^ 2) e_top (Fin.last d) = 0 := by
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have : L12 e_top = 0 := by ext i; fin_cases i; exact hzero_gen 1 2
      rw [this, map_zero]; rfl
    simp [C, hL01_sq, h02_0, h12_0]
  | succ k' =>
    let idx_sub : Fin (d + 1) := ⟨d - 1, by omega⟩
    have hL_top_off : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A 0 0 = 0 → A 1 1 = 0 →
        derivedRepMat d A e_top =
          (A 1 0 * (Real.sqrt (d : ℝ) : ℂ)) • EuclideanSpace.single idx_sub 1 := fun A h00 h11 ↦ by
      ext i
      rw [derivedRepMat_apply]
      simp only [h00, h11, mul_zero, zero_mul, zero_add, PiLp.smul_apply, smul_eq_mul]
      have hterm1 : (if h : 0 < (i : ℕ) then
          A 0 1 * (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) *
            e_top ⟨(i : ℕ) - 1, by omega⟩ else 0) = 0 := by
        split_ifs with h
        · have hne : (⟨(i : ℕ) - 1, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := fun heq ↦ by
            have := congrArg Fin.val heq; simp at this; omega
          simp [e_top, EuclideanSpace.single, hne]
        · rfl
      rw [hterm1, zero_add]
      by_cases hi : i = idx_sub
      · subst hi
        have hlt : (idx_sub : ℕ) < d := by dsimp [idx_sub, d]; omega
        have hlast : (⟨(idx_sub : ℕ) + 1, by omega⟩ : Fin (d + 1)) = Fin.last d :=
          Fin.ext (by dsimp [idx_sub, d]; omega)
        have hprod : ((idx_sub : ℕ) + 1) * (d - (idx_sub : ℕ)) = d := by
          have h1 : (idx_sub : ℕ) + 1 = d := by dsimp [idx_sub, d]; omega
          have h2 : d - (idx_sub : ℕ) = 1 := by dsimp [idx_sub, d]; omega
          rw [h1, h2, mul_one]
        simp [hlt, hlast, hprod, e_top, EuclideanSpace.single]
      · have hzero : (if h : (i : ℕ) < d then
            A 1 0 * (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) *
              e_top ⟨(i : ℕ) + 1, by omega⟩ else 0) = 0 := by
          split_ifs with hlt
          · have hne : (⟨(i : ℕ) + 1, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := fun heq ↦ by
              have := congrArg Fin.val heq; simp at this
              exact hi (Fin.ext (by dsimp [idx_sub]; omega))
            simp [e_top, EuclideanSpace.single, hne]
          · rfl
        rw [hzero]
        simp [EuclideanSpace.single, hi]
    have hL_sub_top : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A 0 0 = 0 → A 1 1 = 0 →
        derivedRepMat d A (EuclideanSpace.single idx_sub 1) (Fin.last d) =
          A 0 1 * (Real.sqrt (d : ℝ) : ℂ) := fun A h00 h11 ↦ by
      rw [derivedRepMat_apply]
      have hpos : 0 < d := by dsimp [d]; omega
      have hidx : (⟨d - 1, by omega⟩ : Fin (d + 1)) = idx_sub := rfl
      simp [h00, h11, hpos, hidx, EuclideanSpace.single]
    have hsqrt_sq : (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
    have hL02_sq : (L02 ^ 2) e_top (Fin.last d) = -((d : ℂ) / 4) := by
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        show L02 = derivedRepMat d (su2GenMat 0 2) from fuzzyGen_def d 0 2,
        hL_top_off (su2GenMat 0 2) (by simp [su2GenMat_02]) (by simp [su2GenMat_02]),
        map_smul, PiLp.smul_apply, smul_eq_mul,
        hL_sub_top (su2GenMat 0 2) (by simp [su2GenMat_02]) (by simp [su2GenMat_02])]
      simp only [su2GenMat_02, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination -(1 / 4 : ℂ) * hsqrt_sq
    have hL12_sq : (L12 ^ 2) e_top (Fin.last d) = -((d : ℂ) / 4) := by
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        show L12 = derivedRepMat d (su2GenMat 1 2) from fuzzyGen_def d 1 2,
        hL_top_off (su2GenMat 1 2) (by simp [su2GenMat_12]) (by simp [su2GenMat_12]),
        map_smul, PiLp.smul_apply, smul_eq_mul,
        hL_sub_top (su2GenMat 1 2) (by simp [su2GenMat_12]) (by simp [su2GenMat_12])]
      simp only [su2GenMat_12, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hI : (Complex.I / 2) * (Complex.I / 2) = -(1 / 4 : ℂ) := by
        ring_nf; simp [Complex.I_sq]; ring
      calc (Complex.I / 2) * (Real.sqrt (d : ℝ) : ℂ) *
            ((Complex.I / 2) * (Real.sqrt (d : ℝ) : ℂ))
          = ((Complex.I / 2) * (Complex.I / 2)) *
              ((Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ)) := by ring
        _ = -(1 / 4 : ℂ) * (d : ℂ) := by rw [hI, hsqrt_sq]
        _ = -((d : ℂ) / 4) := by ring
    simp only [C, neg_apply, add_apply, PiLp.neg_apply, PiLp.add_apply, hL01_sq, hL02_sq, hL12_sq]
    simp only [d]
    push_cast
    ring

/-- The adjoint Casimir operator `-∑_{j < l} [L_{jl}, [L_{jl}, T]]` on `L(V_{d+1})`. -/
def fuzzyCasimir (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →L[ℂ] FuzzyV d :=
  let ad (j l : Fin 3) (A : FuzzyV d →L[ℂ] FuzzyV d) :=
    fuzzyGen d j l * A - A * fuzzyGen d j l;
  -(ad 0 1 (ad 0 1 T) + ad 0 2 (ad 0 2 T) + ad 1 2 (ad 1 2 T))

theorem fuzzyCasimir_def (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyCasimir d T =
      -((fuzzyGen d 0 1 * (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1) -
          (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1) * fuzzyGen d 0 1) +
        (fuzzyGen d 0 2 * (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) -
          (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) * fuzzyGen d 0 2) +
        (fuzzyGen d 1 2 * (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) -
          (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) * fuzzyGen d 1 2)) := by rfl

private lemma continuous_trace_fuzzyRep_mul (k : ℕ)
    (B : FuzzyV (2 * k) →L[ℂ] FuzzyV (2 * k)) :
    Continuous fun h : TauCeti.SU2 ↦
      LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * B).toLinearMap := by
  have hfn : (fun h : TauCeti.SU2 ↦
      LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * B).toLinearMap) =
      fun h ↦ ∑ i : Fin (2 * k + 1),
        (fuzzyRep (2 * k) h * B) (EuclideanSpace.single i 1) i := by
    funext h
    rw [trace_fuzzyCLM_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ fuzzyMatEquiv_apply _ _ (i, i)
  rw [hfn]
  exact continuous_finset_sum_aux _ fun i _ ↦
    (EuclideanSpace.proj i).continuous.comp
      (((continuous_fuzzyRep (2 * k)).mul continuous_const).clm_apply continuous_const)

private lemma integrable_trace_fuzzyRep_mul_smul_fuzzyConjugation (d k : ℕ)
    (B : FuzzyV (2 * k) →L[ℂ] FuzzyV (2 * k)) (A : FuzzyV d →L[ℂ] FuzzyV d) :
    Integrable (fun h : TauCeti.SU2 ↦
        LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * B).toLinearMap •
          fuzzyConjugation d h A)
      (TauCeti.haarProb TauCeti.SU2) :=
  ((continuous_trace_fuzzyRep_mul k B).smul
    (continuous_fuzzyConjugation d A)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma norm_trace_fuzzyCLM_le (m : ℕ) (X : FuzzyV m →L[ℂ] FuzzyV m) :
    ‖LinearMap.trace ℂ (FuzzyV m) X.toLinearMap‖ ≤ (m + 1 : ℝ) * ‖X‖ := by
  rw [trace_fuzzyCLM_eq_sum]
  calc ‖∑ i : Fin (m + 1), fuzzyMatEquiv m X (i, i)‖
      ≤ ∑ i : Fin (m + 1), ‖fuzzyMatEquiv m X (i, i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (m + 1), ‖X‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [fuzzyMatEquiv_apply]
        calc ‖X (EuclideanSpace.single i 1) i‖
            ≤ ‖X (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ i
          _ ≤ ‖X‖ * ‖(EuclideanSpace.single i (1 : ℂ) : FuzzyV m)‖ := X.le_opNorm _
          _ = ‖X‖ := by simp
    _ = (m + 1 : ℝ) * ‖X‖ := by simp

private lemma integral_trace_fuzzyRep_mul_smul_comm_fuzzyGen (d k : ℕ) (j l : Fin 3)
    (B : FuzzyV (2 * k) →L[ℂ] FuzzyV (2 * k)) (A : FuzzyV d →L[ℂ] FuzzyV d) :
    ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * B).toLinearMap •
        fuzzyConjugation d h (fuzzyGen d j l * A - A * fuzzyGen d j l)
        ∂TauCeti.haarProb TauCeti.SU2 =
      - ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k))
          (fuzzyRep (2 * k) h * (fuzzyGen (2 * k) j l * B)).toLinearMap •
          fuzzyConjugation d h A ∂TauCeti.haarProb TauCeti.SU2 := by
  let Ψlin : (FuzzyV (2 * k) →L[ℂ] FuzzyV (2 * k)) →ₗ[ℝ]
      (FuzzyV d →L[ℂ] FuzzyV d) →ₗ[ℝ] (FuzzyV d →L[ℂ] FuzzyV d) :=
    { toFun := fun X ↦
        { toFun := fun Y ↦
            ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * X).toLinearMap •
              fuzzyConjugation d h Y ∂TauCeti.haarProb TauCeti.SU2
          map_add' := fun Y₁ Y₂ ↦ by
            simp only [fuzzyConjugation_add, clm_smul_add]
            exact MeasureTheory.integral_add
              (integrable_trace_fuzzyRep_mul_smul_fuzzyConjugation d k X Y₁)
              (integrable_trace_fuzzyRep_mul_smul_fuzzyConjugation d k X Y₂)
          map_smul' := fun r Y ↦ by
            simp only [RingHom.id_apply]
            have hsm : ∀ h : TauCeti.SU2,
                LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * X).toLinearMap •
                  fuzzyConjugation d h (r • Y) =
                r • (LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * X).toLinearMap •
                  fuzzyConjugation d h Y) := fun h ↦ by
              rw [clm_real_smul, fuzzyConjugation_smul, smul_comm, ← clm_real_smul]
            simp_rw [hsm]
            exact MeasureTheory.integral_smul r _ }
      map_add' := fun X₁ X₂ ↦ by
        apply LinearMap.ext; intro Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have hadd : ∀ h : TauCeti.SU2,
            LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * (X₁ + X₂)).toLinearMap •
              fuzzyConjugation d h Y =
            LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * X₁).toLinearMap •
              fuzzyConjugation d h Y +
            LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * X₂).toLinearMap •
              fuzzyConjugation d h Y := fun h ↦ by
          rw [mul_add, ContinuousLinearMap.toLinearMap_add, map_add, clm_add_smul]
        simp_rw [hadd]
        exact MeasureTheory.integral_add
          (integrable_trace_fuzzyRep_mul_smul_fuzzyConjugation d k X₁ Y)
          (integrable_trace_fuzzyRep_mul_smul_fuzzyConjugation d k X₂ Y)
      map_smul' := fun r X ↦ by
        apply LinearMap.ext; intro Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        have hsm : ∀ h : TauCeti.SU2,
            LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * (r • X)).toLinearMap •
              fuzzyConjugation d h Y =
            r • (LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * X).toLinearMap •
              fuzzyConjugation d h Y) := fun h ↦ by
          rw [clm_real_smul, mul_smul_comm, ContinuousLinearMap.toLinearMap_smul, map_smul,
            smul_assoc, ← clm_real_smul]
        simp_rw [hsm]
        exact MeasureTheory.integral_smul r _ }
  let Ψ : (FuzzyV (2 * k) →L[ℂ] FuzzyV (2 * k)) →L[ℝ]
      (FuzzyV d →L[ℂ] FuzzyV d) →L[ℝ] (FuzzyV d →L[ℂ] FuzzyV d) :=
    LinearMap.mkContinuous₂ Ψlin (2 * (k : ℝ) + 1) fun X Y ↦ by
      have hpt : ∀ h : TauCeti.SU2,
          ‖LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * X).toLinearMap •
            fuzzyConjugation d h Y‖ ≤ (2 * (k : ℝ) + 1) * ‖X‖ * ‖Y‖ := fun h ↦ by
        rw [norm_smul, norm_fuzzyConjugation]
        have h1 := norm_trace_fuzzyCLM_le (2 * k) (fuzzyRep (2 * k) h * X)
        have hrep_le : ‖fuzzyRep (2 * k) h‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            rw [one_mul, (isUnitary_fuzzyRep (2 * k)).norm_map]
        have hmul : ‖fuzzyRep (2 * k) h * X‖ ≤ ‖X‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg X])
        push_cast at h1
        have htr : ‖LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * X).toLinearMap‖ ≤
            (2 * (k : ℝ) + 1) * ‖X‖ :=
          h1.trans (mul_le_mul_of_nonneg_left hmul (by positivity))
        exact mul_le_mul_of_nonneg_right htr (norm_nonneg Y)
      calc ‖Ψlin X Y‖
          ≤ ∫ h, ‖LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * X).toLinearMap •
              fuzzyConjugation d h Y‖ ∂TauCeti.haarProb TauCeti.SU2 :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _h, (2 * (k : ℝ) + 1) * ‖X‖ * ‖Y‖ ∂TauCeti.haarProb TauCeti.SU2 :=
            MeasureTheory.integral_mono
              (integrable_trace_fuzzyRep_mul_smul_fuzzyConjugation d k X Y).norm
              (integrable_const _) hpt
        _ = (2 * (k : ℝ) + 1) * ‖X‖ * ‖Y‖ := by simp
  have hX : HasDerivAt (fun t : ℝ ↦ fuzzyRep (2 * k) (su2RotSubgroup j l t) * B)
      (fuzzyGen (2 * k) j l * B) 0 :=
    (hasDerivAt_fuzzyRep_su2RotSubgroup (2 * k) j l).mul_const B
  have hY : HasDerivAt (fun t : ℝ ↦ fuzzyConjugation d (su2RotSubgroup j l t) A)
      (fuzzyGen d j l * A - A * fuzzyGen d j l) 0 :=
    hasDerivAt_fuzzyConjugation d j l A
  have hderiv : HasDerivAt
      (fun t : ℝ ↦ Ψ (fuzzyRep (2 * k) (su2RotSubgroup j l t) * B)
        (fuzzyConjugation d (su2RotSubgroup j l t) A))
      (Ψ (fuzzyGen (2 * k) j l * B) (fuzzyConjugation d (su2RotSubgroup j l 0) A) +
        Ψ (fuzzyRep (2 * k) (su2RotSubgroup j l 0) * B)
          (fuzzyGen d j l * A - A * fuzzyGen d j l)) 0 :=
    (Ψ.hasFDerivAt.comp_hasDerivAt 0 hX).clm_apply hY
  have hconst : (fun t : ℝ ↦ Ψ (fuzzyRep (2 * k) (su2RotSubgroup j l t) * B)
      (fuzzyConjugation d (su2RotSubgroup j l t) A)) =
      fun _ ↦ Ψ B A := by
    funext t
    change ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k))
        (fuzzyRep (2 * k) h * (fuzzyRep (2 * k) (su2RotSubgroup j l t) * B)).toLinearMap •
        fuzzyConjugation d h (fuzzyConjugation d (su2RotSubgroup j l t) A)
        ∂TauCeti.haarProb TauCeti.SU2 =
      ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * B).toLinearMap •
        fuzzyConjugation d h A ∂TauCeti.haarProb TauCeti.SU2
    have hfun : (fun h : TauCeti.SU2 ↦
        LinearMap.trace ℂ (FuzzyV (2 * k))
          (fuzzyRep (2 * k) h * (fuzzyRep (2 * k) (su2RotSubgroup j l t) * B)).toLinearMap •
          fuzzyConjugation d h (fuzzyConjugation d (su2RotSubgroup j l t) A)) =
        fun h ↦ LinearMap.trace ℂ (FuzzyV (2 * k))
          (fuzzyRep (2 * k) (h * su2RotSubgroup j l t) * B).toLinearMap •
          fuzzyConjugation d (h * su2RotSubgroup j l t) A := by
      funext h
      rw [← mul_assoc, ← map_mul, ← fuzzyConjugation_mul]
    rw [hfun]
    exact MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.haarProb TauCeti.SU2)
      (fun h ↦ LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) h * B).toLinearMap •
        fuzzyConjugation d h A) (su2RotSubgroup j l t)
  rw [hconst, su2RotSubgroup_zero, map_one, one_mul, fuzzyConjugation_one] at hderiv
  have hzero : Ψ (fuzzyGen (2 * k) j l * B) A + Ψ B (fuzzyGen d j l * A - A * fuzzyGen d j l) =
      0 := hderiv.unique (hasDerivAt_const 0 (Ψ B A))
  exact eq_neg_of_add_eq_zero_right hzero

/-- Integration by parts on `SU(2)`: moving `[L_{jl}, ·]` from `fuzzyConjugation` onto
`evenChar`. -/
theorem integral_evenChar_smul_comm_fuzzyGen (d k : ℕ) (j l : Fin 3)
    (A : FuzzyV d →L[ℂ] FuzzyV d) :
    ∫ h, evenChar k h • fuzzyConjugation d h (fuzzyGen d j l * A - A * fuzzyGen d j l)
        ∂TauCeti.haarProb TauCeti.SU2 =
      - ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k))
          (fuzzyRep (2 * k) h * fuzzyGen (2 * k) j l).toLinearMap •
          fuzzyConjugation d h A ∂TauCeti.haarProb TauCeti.SU2 := by
  simpa [evenChar_def] using integral_trace_fuzzyRep_mul_smul_comm_fuzzyGen d k j l 1 A

/-- Double integration by parts yields the Casimir eigenvalue identity on each isotypic
component: `P_k(C(T)) = k(k + 1) P_k(T)`. -/
theorem fuzzyIsoProj_fuzzyCasimir (d k : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyIsoProj d k (fuzzyCasimir d T) = ((k * (k + 1) : ℕ) : ℂ) • fuzzyIsoProj d k T := by
  have hpair : ∀ j l : Fin 3,
      ∫ h, evenChar k h •
          fuzzyConjugation d h
            (fuzzyGen d j l * (fuzzyGen d j l * T - T * fuzzyGen d j l) -
              (fuzzyGen d j l * T - T * fuzzyGen d j l) * fuzzyGen d j l)
          ∂TauCeti.haarProb TauCeti.SU2 =
        ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k))
            (fuzzyRep (2 * k) h * (fuzzyGen (2 * k) j l ^ 2)).toLinearMap •
            fuzzyConjugation d h T ∂TauCeti.haarProb TauCeti.SU2 := fun j l ↦ by
    rw [integral_evenChar_smul_comm_fuzzyGen d k j l (fuzzyGen d j l * T - T * fuzzyGen d j l),
      integral_trace_fuzzyRep_mul_smul_comm_fuzzyGen d k j l (fuzzyGen (2 * k) j l) T,
      neg_neg, sq]
  rw [fuzzyCasimir_def]
  have hneg : ∀ X : FuzzyV d →L[ℂ] FuzzyV d, fuzzyIsoProj d k (-X) = -fuzzyIsoProj d k X :=
    fun X ↦ by
      rw [← clm_neg_one_smul X, fuzzyIsoProj_smul, clm_neg_one_smul]
  rw [hneg, fuzzyIsoProj_add, fuzzyIsoProj_add]
  simp only [fuzzyIsoProj_def, hpair]
  have hsum :
      -(((2 * k + 1 : ℂ)) •
          ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k))
              (fuzzyRep (2 * k) h * fuzzyGen (2 * k) 0 1 ^ 2).toLinearMap •
              fuzzyConjugation d h T ∂TauCeti.haarProb TauCeti.SU2 +
        ((2 * k + 1 : ℂ)) •
          ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k))
              (fuzzyRep (2 * k) h * fuzzyGen (2 * k) 0 2 ^ 2).toLinearMap •
              fuzzyConjugation d h T ∂TauCeti.haarProb TauCeti.SU2 +
        ((2 * k + 1 : ℂ)) •
          ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k))
              (fuzzyRep (2 * k) h * fuzzyGen (2 * k) 1 2 ^ 2).toLinearMap •
              fuzzyConjugation d h T ∂TauCeti.haarProb TauCeti.SU2) =
      ((2 * k + 1 : ℂ)) •
        ∫ h, LinearMap.trace ℂ (FuzzyV (2 * k))
            (fuzzyRep (2 * k) h *
              -(fuzzyGen (2 * k) 0 1 ^ 2 + fuzzyGen (2 * k) 0 2 ^ 2 +
                fuzzyGen (2 * k) 1 2 ^ 2)).toLinearMap •
            fuzzyConjugation d h T ∂TauCeti.haarProb TauCeti.SU2 := by
    rw [← clm_smul_add, ← clm_smul_add, ← clm_smul_neg]
    congr 1
    let f01 : TauCeti.SU2 → (FuzzyV d →L[ℂ] FuzzyV d) := fun h ↦
      LinearMap.trace ℂ (FuzzyV (2 * k))
        (fuzzyRep (2 * k) h * fuzzyGen (2 * k) 0 1 ^ 2).toLinearMap • fuzzyConjugation d h T
    let f02 : TauCeti.SU2 → (FuzzyV d →L[ℂ] FuzzyV d) := fun h ↦
      LinearMap.trace ℂ (FuzzyV (2 * k))
        (fuzzyRep (2 * k) h * fuzzyGen (2 * k) 0 2 ^ 2).toLinearMap • fuzzyConjugation d h T
    let f12 : TauCeti.SU2 → (FuzzyV d →L[ℂ] FuzzyV d) := fun h ↦
      LinearMap.trace ℂ (FuzzyV (2 * k))
        (fuzzyRep (2 * k) h * fuzzyGen (2 * k) 1 2 ^ 2).toLinearMap • fuzzyConjugation d h T
    have hf01 : Integrable f01 (TauCeti.haarProb TauCeti.SU2) :=
      integrable_trace_fuzzyRep_mul_smul_fuzzyConjugation d k (fuzzyGen (2 * k) 0 1 ^ 2) T
    have hf02 : Integrable f02 (TauCeti.haarProb TauCeti.SU2) :=
      integrable_trace_fuzzyRep_mul_smul_fuzzyConjugation d k (fuzzyGen (2 * k) 0 2 ^ 2) T
    have hf12 : Integrable f12 (TauCeti.haarProb TauCeti.SU2) :=
      integrable_trace_fuzzyRep_mul_smul_fuzzyConjugation d k (fuzzyGen (2 * k) 1 2 ^ 2) T
    have hadd12 : (∫ h, f01 h ∂TauCeti.haarProb TauCeti.SU2) +
        (∫ h, f02 h ∂TauCeti.haarProb TauCeti.SU2) =
        ∫ h, (f01 h + f02 h) ∂TauCeti.haarProb TauCeti.SU2 :=
      (MeasureTheory.integral_add hf01 hf02).symm
    have hadd3 : (∫ h, (f01 h + f02 h) ∂TauCeti.haarProb TauCeti.SU2) +
        (∫ h, f12 h ∂TauCeti.haarProb TauCeti.SU2) =
        ∫ h, (f01 h + f02 h + f12 h) ∂TauCeti.haarProb TauCeti.SU2 :=
      (MeasureTheory.integral_add (hf01.add hf02) hf12).symm
    change -((∫ h, f01 h ∂TauCeti.haarProb TauCeti.SU2) +
      (∫ h, f02 h ∂TauCeti.haarProb TauCeti.SU2) +
      (∫ h, f12 h ∂TauCeti.haarProb TauCeti.SU2)) = _
    rw [hadd12, hadd3, ← MeasureTheory.integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only [f01, f02, f12]
    rw [clm_mul_neg, mul_add, mul_add, ContinuousLinearMap.toLinearMap_neg,
      ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_add,
      map_neg, map_add, map_add, clm_neg_smul, clm_add_smul, clm_add_smul]
  rw [hsum, fuzzyCasimir_on_evenRep k]
  have hfn : (fun h : TauCeti.SU2 ↦
      LinearMap.trace ℂ (FuzzyV (2 * k))
          (fuzzyRep (2 * k) h * (((k * (k + 1) : ℕ) : ℂ) •
            (1 : FuzzyV (2 * k) →L[ℂ] FuzzyV (2 * k)))).toLinearMap •
          fuzzyConjugation d h T) =
      fun h ↦ ((k * (k + 1) : ℕ) : ℂ) • (evenChar k h • fuzzyConjugation d h T) := by
    funext h
    rw [mul_smul_comm, mul_one, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_assoc,
      evenChar_def]
  rw [hfn, MeasureTheory.integral_smul, smul_comm]

/-- **Uniform-in-`d` isotypic projector bound**: for every `k > 0`, there is a constant `C ≥ 0`
independent of `d` such that `‖P_k(T)‖ ≤ C · L_d(T)` for all `d` and `T ∈ L(V_{d+1})`. -/
theorem exists_norm_fuzzyIsoProj_le (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d),
      ‖fuzzyIsoProj d k T‖ ≤ C * (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
  let C : ℝ := ((2 * (k : ℝ) + 1) ^ 2 / ((k * (k + 1) : ℕ) : ℝ)) *
    (‖fuzzyGen (2 * k) 0 1‖ + ‖fuzzyGen (2 * k) 0 2‖ + ‖fuzzyGen (2 * k) 1 2‖)
  have hkk_pos : (0 : ℝ) < ((k * (k + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hk (Nat.succ_pos k))
  refine ⟨C, by positivity, fun d T ↦ ?_⟩
  have hcas := fuzzyIsoProj_fuzzyCasimir d k T
  have hstep : ∀ j l : Fin 3,
      ‖∫ h, evenChar k h •
          fuzzyConjugation d h
            (fuzzyGen d j l * (fuzzyGen d j l * T - T * fuzzyGen d j l) -
              (fuzzyGen d j l * T - T * fuzzyGen d j l) * fuzzyGen d j l)
          ∂TauCeti.haarProb TauCeti.SU2‖ ≤
        (2 * (k : ℝ) + 1) * ‖fuzzyGen (2 * k) j l‖ *
          (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := fun j l ↦ by
    rw [integral_evenChar_smul_comm_fuzzyGen d k j l (fuzzyGen d j l * T - T * fuzzyGen d j l),
      norm_neg]
    have hpt : ∀ h : TauCeti.SU2,
        ‖LinearMap.trace ℂ (FuzzyV (2 * k))
            (fuzzyRep (2 * k) h * fuzzyGen (2 * k) j l).toLinearMap •
          fuzzyConjugation d h (fuzzyGen d j l * T - T * fuzzyGen d j l)‖ ≤
        (2 * (k : ℝ) + 1) * ‖fuzzyGen (2 * k) j l‖ *
          (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := fun h ↦ by
      rw [norm_smul, norm_fuzzyConjugation]
      have htr : ‖LinearMap.trace ℂ (FuzzyV (2 * k))
            (fuzzyRep (2 * k) h * fuzzyGen (2 * k) j l).toLinearMap‖ ≤
          (2 * (k : ℝ) + 1) * ‖fuzzyGen (2 * k) j l‖ := by
        have h1 := norm_trace_fuzzyCLM_le (2 * k) (fuzzyRep (2 * k) h * fuzzyGen (2 * k) j l)
        have hrep_le : ‖fuzzyRep (2 * k) h‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            rw [one_mul, (isUnitary_fuzzyRep (2 * k)).norm_map]
        have hmul : ‖fuzzyRep (2 * k) h * fuzzyGen (2 * k) j l‖ ≤ ‖fuzzyGen (2 * k) j l‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            nlinarith [norm_nonneg (fuzzyGen (2 * k) j l)])
        push_cast at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hmul (by positivity))
      exact mul_le_mul htr (norm_comm_fuzzyGen_le_lipSeminorm d j l T) (norm_nonneg _)
        (by positivity)
    calc ‖∫ h, LinearMap.trace ℂ (FuzzyV (2 * k))
            (fuzzyRep (2 * k) h * fuzzyGen (2 * k) j l).toLinearMap •
            fuzzyConjugation d h (fuzzyGen d j l * T - T * fuzzyGen d j l)
            ∂TauCeti.haarProb TauCeti.SU2‖
        ≤ ∫ h, ‖LinearMap.trace ℂ (FuzzyV (2 * k))
            (fuzzyRep (2 * k) h * fuzzyGen (2 * k) j l).toLinearMap •
            fuzzyConjugation d h (fuzzyGen d j l * T - T * fuzzyGen d j l)‖
            ∂TauCeti.haarProb TauCeti.SU2 := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _h, (2 * (k : ℝ) + 1) * ‖fuzzyGen (2 * k) j l‖ *
            (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T)
            ∂TauCeti.haarProb TauCeti.SU2 := by
          refine MeasureTheory.integral_mono
            (integrable_trace_fuzzyRep_mul_smul_fuzzyConjugation d k (fuzzyGen (2 * k) j l) _).norm
            (integrable_const _) hpt
      _ = (2 * (k : ℝ) + 1) * ‖fuzzyGen (2 * k) j l‖ *
            (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by simp
  have hcas_norm :
      ‖fuzzyIsoProj d k (fuzzyCasimir d T)‖ ≤
        (2 * (k : ℝ) + 1) ^ 2 *
          (‖fuzzyGen (2 * k) 0 1‖ + ‖fuzzyGen (2 * k) 0 2‖ + ‖fuzzyGen (2 * k) 1 2‖) *
          (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
    rw [fuzzyCasimir_def]
    have hneg : ∀ X : FuzzyV d →L[ℂ] FuzzyV d, fuzzyIsoProj d k (-X) = -fuzzyIsoProj d k X :=
      fun X ↦ by rw [← clm_neg_one_smul X, fuzzyIsoProj_smul, clm_neg_one_smul]
    rw [hneg, norm_neg, fuzzyIsoProj_add, fuzzyIsoProj_add]
    have h2k1 : ‖(2 * k + 1 : ℂ)‖ = 2 * (k : ℝ) + 1 := by
      have hcast : (2 * k + 1 : ℂ) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    set A01 := fuzzyGen d 0 1 * (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1) -
      (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1) * fuzzyGen d 0 1
    set A02 := fuzzyGen d 0 2 * (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) -
      (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) * fuzzyGen d 0 2
    set A12 := fuzzyGen d 1 2 * (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) -
      (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) * fuzzyGen d 1 2
    have h1 := hstep 0 1
    have h2 := hstep 0 2
    have h3 := hstep 1 2
    calc ‖fuzzyIsoProj d k A01 + fuzzyIsoProj d k A02 + fuzzyIsoProj d k A12‖
        ≤ ‖fuzzyIsoProj d k A01 + fuzzyIsoProj d k A02‖ + ‖fuzzyIsoProj d k A12‖ := norm_add_le _ _
      _ ≤ ‖fuzzyIsoProj d k A01‖ + ‖fuzzyIsoProj d k A02‖ + ‖fuzzyIsoProj d k A12‖ := by
          gcongr; exact norm_add_le _ _
      _ = (2 * (k : ℝ) + 1) * ‖∫ h, evenChar k h • fuzzyConjugation d h A01
              ∂TauCeti.haarProb TauCeti.SU2‖ +
          (2 * (k : ℝ) + 1) * ‖∫ h, evenChar k h • fuzzyConjugation d h A02
              ∂TauCeti.haarProb TauCeti.SU2‖ +
          (2 * (k : ℝ) + 1) * ‖∫ h, evenChar k h • fuzzyConjugation d h A12
              ∂TauCeti.haarProb TauCeti.SU2‖ := by
          simp only [fuzzyIsoProj_def, norm_smul, h2k1]
      _ ≤ (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) * ‖fuzzyGen (2 * k) 0 1‖ *
              (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T)) +
          (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) * ‖fuzzyGen (2 * k) 0 2‖ *
              (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T)) +
          (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) * ‖fuzzyGen (2 * k) 1 2‖ *
              (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T)) := by
          gcongr
      _ = (2 * (k : ℝ) + 1) ^ 2 *
            (‖fuzzyGen (2 * k) 0 1‖ + ‖fuzzyGen (2 * k) 0 2‖ + ‖fuzzyGen (2 * k) 1 2‖) *
            (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by ring
  have hnorm_cas : ‖fuzzyIsoProj d k (fuzzyCasimir d T)‖ =
      ((k * (k + 1) : ℕ) : ℝ) * ‖fuzzyIsoProj d k T‖ := by
    rw [hcas, norm_smul, Complex.norm_natCast]
  rw [hnorm_cas] at hcas_norm
  have hdiv := (le_div_iff₀' hkk_pos).mpr hcas_norm
  calc ‖fuzzyIsoProj d k T‖
      ≤ ((2 * (k : ℝ) + 1) ^ 2 *
            (‖fuzzyGen (2 * k) 0 1‖ + ‖fuzzyGen (2 * k) 0 2‖ + ‖fuzzyGen (2 * k) 1 2‖) *
            (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T)) /
          ((k * (k + 1) : ℕ) : ℝ) := hdiv
    _ = C * (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
        dsimp only [C]; ring

/-! #### Irreducibility of Each Isotypic Component and Schur's Lemma -/

private def fuzzyConjRep (d : ℕ) :
    ContRepresentation ℂ TauCeti.SU2 (FuzzyV d →L[ℂ] FuzzyV d) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ LinearMap.toContinuousLinearMap
        { toFun := fun T ↦ fuzzyConjugation d g T
          map_add' := fun S T ↦ fuzzyConjugation_add d g S T
          map_smul' := fun c T ↦ fuzzyConjugation_smul d g c T }
      map_one' := by ext T v; simp
      map_mul' := fun g h ↦ by ext T v; simp [fuzzyConjugation_mul] }

private lemma fuzzyConjRep_apply (d : ℕ) (g : TauCeti.SU2) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyConjRep d g T = fuzzyConjugation d g T := rfl

private lemma continuous_fuzzyConjRep (d : ℕ) : Continuous (fuzzyConjRep d) := by
  let compL := ContinuousLinearMap.compL ℂ (FuzzyV d) (FuzzyV d) (FuzzyV d)
  have hfun : (fuzzyConjRep d : TauCeti.SU2 → _) =
      fun g ↦ (compL (fuzzyRep d g)).comp (compL.flip (fuzzyRep d g⁻¹)) := by
    funext g
    apply ContinuousLinearMap.ext; intro T
    rw [fuzzyConjRep_apply, fuzzyConjugation_def, mul_assoc]
    rfl
  rw [hfun]
  exact (compL.continuous.comp (continuous_fuzzyRep d)).clm_comp
    (compL.flip.continuous.comp ((continuous_fuzzyRep d).comp continuous_inv))

private lemma character_fuzzyConjRep (d : ℕ) (g : TauCeti.SU2) :
    ContRepresentation.character (fuzzyConjRep d) (continuous_fuzzyConjRep d) g =
      ∑ j : Fin (d + 1), evenChar j.1 g := by
  rw [ContRepresentation.character_apply]
  let b := (EuclideanSpace.basisFun (Fin (d + 1) × Fin (d + 1)) ℂ).toBasis.map
    (fuzzyMatEquiv d).symm
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply]
  have hdiag : ∀ p : Fin (d + 1) × Fin (d + 1),
      LinearMap.toMatrix b b (fuzzyConjRep d g).toLinearMap p p =
        fuzzyRep d g (EuclideanSpace.single p.1 1) p.1 *
          fuzzyRep d g⁻¹ (EuclideanSpace.single p.2 1) p.2 := fun ⟨i, j⟩ ↦ by
    rw [LinearMap.toMatrix_apply]
    change b.repr (fuzzyConjRep d g (b (i, j))) (i, j) = _
    have hrepr : b.repr (fuzzyConjRep d g (b (i, j))) (i, j) =
        fuzzyMatEquiv d (fuzzyConjugation d g ((fuzzyMatEquiv d).symm
          (EuclideanSpace.single (i, j) 1))) (i, j) := by
      simp [b, Module.Basis.map, LinearEquiv.trans_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, fuzzyConjRep_apply]
    rw [hrepr, fuzzyMatEquiv_apply, fuzzyConjugation_apply]
    have hE : ∀ w : FuzzyV d,
        (fuzzyMatEquiv d).symm (EuclideanSpace.single (i, j) 1) w =
          w j • EuclideanSpace.single i 1 := fun w ↦ by
      ext r
      rw [fuzzyMatEquiv_symm_apply]
      by_cases hri : r = i
      · subst hri
        rw [Finset.sum_eq_single j
          (fun c _ hcj ↦ by simp [EuclideanSpace.single, hcj])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, hri]
    rw [hE, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have htr_g : (∑ i : Fin (d + 1), fuzzyRep d g (EuclideanSpace.single i 1) i) =
      (TauCeti.SU2.symPower d).character g := by
    rw [← trace_fuzzyRep_eq_character_symPower d g, trace_fuzzyCLM_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (fuzzyMatEquiv_apply _ _ (i, i)).symm
  have htr_ginv : (∑ j : Fin (d + 1), fuzzyRep d g⁻¹ (EuclideanSpace.single j 1) j) =
      (TauCeti.SU2.symPower d).character g := by
    have h1 : (∑ j : Fin (d + 1), fuzzyRep d g⁻¹ (EuclideanSpace.single j 1) j) =
        (TauCeti.SU2.symPower d).character g⁻¹ := by
      rw [← trace_fuzzyRep_eq_character_symPower d g⁻¹, trace_fuzzyCLM_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (fuzzyMatEquiv_apply _ _ (j, j)).symm
    rw [h1]
    have hconj : IsConj g g⁻¹ := by
      obtain ⟨u, hu⟩ := TauCeti.SU2.exists_conj_mem_torus g
      have hinv := TauCeti.SU2.isConj_inv_of_mem_torus hu
      have h1 : IsConj g (u * g * u⁻¹) := by rw [isConj_iff]; exact ⟨u, rfl⟩
      have h2 : IsConj (u * g * u⁻¹)⁻¹ g⁻¹ := by
        rw [isConj_iff]; refine ⟨u⁻¹, ?_⟩; group
      exact h1.trans (hinv.trans h2)
    rw [isConj_iff] at hconj
    obtain ⟨w, hw⟩ := hconj
    rw [← trace_fuzzyRep_eq_character_symPower d g⁻¹, ← trace_fuzzyRep_eq_character_symPower d g,
      ← hw, map_mul, map_mul]
    have hmul : (fuzzyRep d w * fuzzyRep d g * fuzzyRep d w⁻¹).toLinearMap =
        (fuzzyRep d w * fuzzyRep d g).toLinearMap * (fuzzyRep d w⁻¹).toLinearMap := rfl
    rw [hmul, LinearMap.trace_mul_comm]
    have hmul2 : (fuzzyRep d w⁻¹).toLinearMap * (fuzzyRep d w * fuzzyRep d g).toLinearMap =
        (fuzzyRep d w⁻¹ * (fuzzyRep d w * fuzzyRep d g)).toLinearMap := rfl
    rw [hmul2, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [htr_g, htr_ginv, TauCeti.SU2.character_symPower_mul d d g, min_self]
  refine Finset.sum_bij (fun r _ ↦ ⟨d - r, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ h
    have hr1 : r₁ < d + 1 := Finset.mem_range.mp hr₁
    have hr2 : r₂ < d + 1 := Finset.mem_range.mp hr₂
    have hv := congrArg Fin.val h; dsimp at hv; omega
  · intro j _
    refine ⟨d - j.1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
  · intro r hr
    have hrl : r < d + 1 := Finset.mem_range.mp hr
    rw [evenChar_eq_character_symPower]
    dsimp only
    have hdeg : d + d - 2 * r = 2 * (d - r) := by omega
    rw [hdeg]

private def fuzzyBlockRep (d : ℕ) :
    ContRepresentation ℂ TauCeti.SU2 (∀ j : Fin (d + 1), FuzzyV (2 * j.1)) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ LinearMap.toContinuousLinearMap
        { toFun := fun x j ↦ fuzzyRep (2 * j.1) g (x j)
          map_add' := fun x y ↦ by ext j; simp
          map_smul' := fun c x ↦ by ext j; simp }
      map_one' := by ext x j; simp
      map_mul' := fun g h ↦ by ext x j; simp [map_mul] }

private lemma fuzzyBlockRep_apply (d : ℕ) (g : TauCeti.SU2)
    (x : ∀ j : Fin (d + 1), FuzzyV (2 * j.1)) (j : Fin (d + 1)) :
    fuzzyBlockRep d g x j = fuzzyRep (2 * j.1) g (x j) := rfl

private lemma continuous_fuzzyBlockRep (d : ℕ) : Continuous (fuzzyBlockRep d) := by
  let proj : ∀ j : Fin (d + 1),
      (∀ i : Fin (d + 1), FuzzyV (2 * i.1)) →L[ℂ] FuzzyV (2 * j.1) :=
    fun j ↦ ContinuousLinearMap.proj (R := ℂ) j
  let incl : ∀ j : Fin (d + 1),
      FuzzyV (2 * j.1) →L[ℂ] (∀ i : Fin (d + 1), FuzzyV (2 * i.1)) :=
    fun j ↦ ContinuousLinearMap.single ℂ (fun i : Fin (d + 1) ↦ FuzzyV (2 * i.1)) j
  have hsum : (fuzzyBlockRep d : TauCeti.SU2 → _) =
      fun g ↦ ∑ j : Fin (d + 1), (incl j).comp ((fuzzyRep (2 * j.1) g).comp (proj j)) := by
    funext g
    apply ContinuousLinearMap.ext; intro x
    ext i
    simp only [fuzzyBlockRep_apply, sum_apply, ContinuousLinearMap.comp_apply,
      incl, proj, ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply,
      Finset.sum_apply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  rw [hsum]
  refine continuous_finset_sum_aux _ fun j _ ↦ ?_
  let compR : (FuzzyV (2 * j.1) →L[ℂ] FuzzyV (2 * j.1)) →L[ℂ]
      ((∀ i : Fin (d + 1), FuzzyV (2 * i.1)) →L[ℂ] FuzzyV (2 * j.1)) :=
    (ContinuousLinearMap.compL ℂ (∀ i : Fin (d + 1), FuzzyV (2 * i.1))
      (FuzzyV (2 * j.1)) (FuzzyV (2 * j.1))).flip (proj j)
  let compL : ((∀ i : Fin (d + 1), FuzzyV (2 * i.1)) →L[ℂ] FuzzyV (2 * j.1)) →L[ℂ]
      ((∀ i : Fin (d + 1), FuzzyV (2 * i.1)) →L[ℂ] (∀ i : Fin (d + 1), FuzzyV (2 * i.1))) :=
    ContinuousLinearMap.compL ℂ (∀ i : Fin (d + 1), FuzzyV (2 * i.1))
      (FuzzyV (2 * j.1)) (∀ i : Fin (d + 1), FuzzyV (2 * i.1)) (incl j)
  exact compL.continuous.comp (compR.continuous.comp (continuous_fuzzyRep (2 * j.1)))

private lemma character_fuzzyBlockRep (d : ℕ) (g : TauCeti.SU2) :
    ContRepresentation.character (fuzzyBlockRep d) (continuous_fuzzyBlockRep d) g =
      ∑ j : Fin (d + 1), evenChar j.1 g := by
  rw [ContRepresentation.character_apply]
  let b := Pi.basis (fun j : Fin (d + 1) ↦
    (EuclideanSpace.basisFun (Fin (2 * j.1 + 1)) ℂ).toBasis)
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evenChar_def, trace_fuzzyCLM_eq_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.toMatrix_apply, fuzzyMatEquiv_apply]
  simp [b, Pi.basis_apply, Pi.basis_repr, fuzzyBlockRep_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

private lemma isoProj_on_fuzzyRep_even (j k : ℕ) :
    ((2 * k + 1 : ℂ)) •
        ∫ g, evenChar k g • fuzzyRep (2 * j) g ∂TauCeti.haarProb TauCeti.SU2 =
      if j = k then (1 : FuzzyV (2 * j) →L[ℂ] FuzzyV (2 * j)) else 0 := by
  let P : FuzzyV (2 * j) →L[ℂ] FuzzyV (2 * j) :=
    ((2 * k + 1 : ℂ)) • ∫ g, evenChar k g • fuzzyRep (2 * j) g ∂TauCeti.haarProb TauCeti.SU2
  have hint : Integrable (fun g : TauCeti.SU2 ↦ evenChar k g • fuzzyRep (2 * j) g)
      (TauCeti.haarProb TauCeti.SU2) :=
    ((continuous_evenChar k).smul (continuous_fuzzyRep (2 * j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomm : ∀ h : TauCeti.SU2, (fuzzyRep (2 * j) h).comp P = P.comp (fuzzyRep (2 * j) h) := by
    intro h
    change fuzzyRep (2 * j) h * P = P * fuzzyRep (2 * j) h
    have hmul_left : fuzzyRep (2 * j) h * P =
        ((2 * k + 1 : ℂ)) • ∫ g, evenChar k g • (fuzzyRep (2 * j) h * fuzzyRep (2 * j) g)
          ∂TauCeti.haarProb TauCeti.SU2 := by
      dsimp only [P]
      rw [mul_smul_comm]
      congr 1
      let L : (FuzzyV (2 * j) →L[ℂ] FuzzyV (2 * j)) →L[ℂ]
          (FuzzyV (2 * j) →L[ℂ] FuzzyV (2 * j)) :=
        ContinuousLinearMap.compL ℂ _ _ _ (fuzzyRep (2 * j) h)
      have hc := ContinuousLinearMap.integral_comp_comm L hint
      simpa [L, ContinuousLinearMap.mul_def] using hc.symm
    have hmul_right : P * fuzzyRep (2 * j) h =
        ((2 * k + 1 : ℂ)) • ∫ g, evenChar k g • (fuzzyRep (2 * j) g * fuzzyRep (2 * j) h)
          ∂TauCeti.haarProb TauCeti.SU2 := by
      dsimp only [P]
      rw [smul_mul_assoc]
      congr 1
      let R : (FuzzyV (2 * j) →L[ℂ] FuzzyV (2 * j)) →L[ℂ]
          (FuzzyV (2 * j) →L[ℂ] FuzzyV (2 * j)) :=
        (ContinuousLinearMap.compL ℂ _ _ _).flip (fuzzyRep (2 * j) h)
      have hc := ContinuousLinearMap.integral_comp_comm R hint
      simpa [R, ContinuousLinearMap.mul_def] using hc.symm
    rw [hmul_left, hmul_right]
    congr 1
    simp_rw [← map_mul]
    have hleft := MeasureTheory.integral_mul_left_eq_self (μ := TauCeti.haarProb TauCeti.SU2)
      (fun g : TauCeti.SU2 ↦ evenChar k g • fuzzyRep (2 * j) (h * g)) h⁻¹
    have hright := MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.haarProb TauCeti.SU2)
      (fun g : TauCeti.SU2 ↦ evenChar k (h⁻¹ * g) • fuzzyRep (2 * j) (h * (h⁻¹ * g))) h
    rw [← hleft, ← hright]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    have hconj : evenChar k (h⁻¹ * (g * h)) = evenChar k g := by
      have h1 : h⁻¹ * (g * h) = h⁻¹ * g * (h⁻¹)⁻¹ := by group
      rw [h1, evenChar_conj]
    have h2 : h * (h⁻¹ * (g * h)) = g * h := by group
    rw [hconj, h2]
  let Pint : ContIntertwiningMap (fuzzyRep (2 * j)) (fuzzyRep (2 * j)) :=
    ⟨P, fun h ↦ ContinuousLinearMap.ext fun v ↦ congrArg (fun L ↦ L v) (hcomm h).symm⟩
  have hdim : (Module.finrank ℂ (FuzzyV (2 * j)) : ℂ) = (2 * j + 1 : ℂ) := by
    rw [finrank_euclideanSpace_fin]; push_cast; ring
  have hdim_ne : (Module.finrank ℂ (FuzzyV (2 * j)) : ℂ) ≠ 0 := by
    rw [hdim]; exact_mod_cast Nat.succ_ne_zero (2 * j)
  have hschur := ContRepresentation.eq_finrank_inv_mul_trace_smul_id_of_isIrreducible
    (fuzzyRep (2 * j)) hdim_ne (isIrreducible_fuzzyRep (2 * j)) Pint
  have htr : LinearMap.trace ℂ (FuzzyV (2 * j)) P.toLinearMap =
      ((2 * k + 1 : ℂ)) * (if k = j then 1 else 0) := by
    let trCLM : (FuzzyV (2 * j) →L[ℂ] FuzzyV (2 * j)) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ LinearMap.trace ℂ (FuzzyV (2 * j)) X.toLinearMap
          map_add' := fun X Y ↦ by rw [ContinuousLinearMap.toLinearMap_add, map_add]
          map_smul' := fun c X ↦ by rw [ContinuousLinearMap.toLinearMap_smul, map_smul]; rfl }
    have hc := ContinuousLinearMap.integral_comp_comm trCLM hint
    change trCLM P = _
    dsimp only [P]
    rw [map_smul, ← hc]
    simp only [trCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      map_smul, smul_eq_mul, ← evenChar_def, integral_evenChar_mul]
  have hP_eq : P = ((Module.finrank ℂ (FuzzyV (2 * j)) : ℂ)⁻¹ *
      LinearMap.trace ℂ (FuzzyV (2 * j)) P.toLinearMap) •
        (1 : FuzzyV (2 * j) →L[ℂ] FuzzyV (2 * j)) :=
    hschur
  change P = _
  rw [hP_eq, hdim, htr]
  by_cases hjk : j = k
  · subst hjk
    have hne : (2 * j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * j)
    simp [hne]
  · have hkj : k ≠ j := Ne.symm hjk
    simp only [hjk, hkj, ↓reduceIte, mul_zero]
    exact clm_zero_smul 1

private lemma exists_fuzzyConjRep_equiv (d : ℕ) :
    ∃ e : (FuzzyV d →L[ℂ] FuzzyV d) ≃ₗ[ℂ] (∀ j : Fin (d + 1), FuzzyV (2 * j.1)),
      (∀ g T, e (fuzzyConjugation d g T) = fuzzyBlockRep d g (e T)) ∧
      (∀ k T j, e (fuzzyIsoProj d k T) j = if j.1 = k then e T j else 0) := by
  have hchar : ∀ g : TauCeti.SU2,
      ContRepresentation.character (fuzzyConjRep d) (continuous_fuzzyConjRep d) g =
        ContRepresentation.character (fuzzyBlockRep d) (continuous_fuzzyBlockRep d) g := fun g ↦ by
    rw [character_fuzzyConjRep, character_fuzzyBlockRep]
  obtain ⟨e⟩ := (TauCeti.SU2.nonempty_equiv_iff_character_eq (fuzzyConjRep d)
    (continuous_fuzzyConjRep d) (fuzzyBlockRep d) (continuous_fuzzyBlockRep d)).mpr hchar
  let eCLM : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] (∀ j : Fin (d + 1), FuzzyV (2 * j.1)) :=
    LinearMap.toContinuousLinearMap e.toLinearEquiv.toLinearMap
  have he_comm : ∀ g T, e.toLinearEquiv (fuzzyConjugation d g T) =
      fuzzyBlockRep d g (e.toLinearEquiv T) := fun g T ↦
    LinearMap.congr_fun (e.isIntertwining' g) T
  refine ⟨e.toLinearEquiv, he_comm, fun k T j ↦ ?_⟩
  let φ : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] FuzzyV (2 * j.1) :=
    (ContinuousLinearMap.proj (R := ℂ) j).comp eCLM
  have hcomm := ContinuousLinearMap.integral_comp_comm φ
    (integrable_evenChar_smul_fuzzyConjugation d k T)
  change φ (fuzzyIsoProj d k T) = _
  rw [fuzzyIsoProj_def, map_smul, ← hcomm]
  have hfun : (fun g : TauCeti.SU2 ↦ φ (evenChar k g • fuzzyConjugation d g T)) =
      fun g ↦ (evenChar k g • fuzzyRep (2 * j.1) g) (e.toLinearEquiv T j) := by
    funext g
    change e.toLinearEquiv (evenChar k g • fuzzyConjugation d g T) j = _
    rw [map_smul, he_comm g T]
    rfl
  rw [hfun]
  have hint : Integrable (fun g : TauCeti.SU2 ↦ evenChar k g • fuzzyRep (2 * j.1) g)
      (TauCeti.haarProb TauCeti.SU2) :=
    ((continuous_evenChar k).smul (continuous_fuzzyRep (2 * j.1))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ContinuousLinearMap.integral_apply hint (e.toLinearEquiv T j), ← smul_apply,
    isoProj_on_fuzzyRep_even j.1 k]
  split_ifs <;> simp

/-- Any `SU(2)`-equivariant linear endomorphism of `L(V_{d+1})` acts by a scalar on the image
of each isotypic projector `fuzzyIsoProj d k`. -/
theorem exists_scalar_on_fuzzyIsoProj (d k : ℕ)
    (A : (FuzzyV d →L[ℂ] FuzzyV d) →ₗ[ℂ] (FuzzyV d →L[ℂ] FuzzyV d))
    (hA : ∀ g T, A (fuzzyConjugation d g T) = fuzzyConjugation d g (A T)) :
    ∃ c : ℂ, ∀ T : FuzzyV d →L[ℂ] FuzzyV d,
      A (fuzzyIsoProj d k T) = c • fuzzyIsoProj d k T := by
  obtain ⟨e, he_comm, he_proj⟩ := exists_fuzzyConjRep_equiv d
  by_cases hkd : k ≤ d
  · let kFin : Fin (d + 1) := ⟨k, by omega⟩
    let incl : FuzzyV (2 * k) →ₗ[ℂ] (∀ j : Fin (d + 1), FuzzyV (2 * j.1)) :=
      LinearMap.single ℂ (fun j : Fin (d + 1) ↦ FuzzyV (2 * j.1)) kFin
    let proj : (∀ j : Fin (d + 1), FuzzyV (2 * j.1)) →ₗ[ℂ] FuzzyV (2 * k) :=
      LinearMap.proj kFin
    let B : FuzzyV (2 * k) →L[ℂ] FuzzyV (2 * k) :=
      LinearMap.toContinuousLinearMap
        (proj.comp (e.toLinearMap.comp (A.comp (e.symm.toLinearMap.comp incl))))
    have hB_comm : ∀ g v, B (fuzzyRep (2 * k) g v) = fuzzyRep (2 * k) g (B v) := fun g v ↦ by
      have hincl : incl (fuzzyRep (2 * k) g v) = fuzzyBlockRep d g (incl v) := by
        apply funext; intro j
        by_cases hj : j = kFin
        · subst hj; simp [incl, fuzzyBlockRep_apply]; rfl
        · simp [incl, fuzzyBlockRep_apply, hj]
      have hsymm : ∀ x, e.symm (fuzzyBlockRep d g x) =
          fuzzyConjugation d g (e.symm x) := fun x ↦ by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply, he_comm, LinearEquiv.apply_symm_apply]
      change (e (A (e.symm (incl (fuzzyRep (2 * k) g v))))) kFin =
        fuzzyRep (2 * k) g ((e (A (e.symm (incl v)))) kFin)
      rw [hincl, hsymm, hA g, he_comm g]
      rfl
    let Bint : ContIntertwiningMap (fuzzyRep (2 * k)) (fuzzyRep (2 * k)) :=
      ⟨B, fun g ↦ ContinuousLinearMap.ext fun v ↦ hB_comm g v⟩
    obtain ⟨c, hc⟩ := ContRepresentation.exists_eq_smul_one_of_isIrreducible
      (fuzzyRep (2 * k)) (isIrreducible_fuzzyRep (2 * k)) Bint
    have hB_eq : ∀ v : FuzzyV (2 * k), B v = c • v := fun v ↦ by
      have h := congrArg (fun f : ContIntertwiningMap (fuzzyRep (2 * k)) (fuzzyRep (2 * k)) ↦
        f.toContinuousLinearMap v) hc
      exact h
    have hA_comm_proj : ∀ T, A (fuzzyIsoProj d k T) = fuzzyIsoProj d k (A T) := fun T ↦ by
      let ACLM : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] (FuzzyV d →L[ℂ] FuzzyV d) :=
        LinearMap.toContinuousLinearMap A
      have hcomm := ContinuousLinearMap.integral_comp_comm ACLM
        (integrable_evenChar_smul_fuzzyConjugation d k T)
      change ACLM (fuzzyIsoProj d k T) = _
      rw [fuzzyIsoProj_def, fuzzyIsoProj_def, map_smul, ← hcomm]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      change A (evenChar k g • fuzzyConjugation d g T) = _
      rw [map_smul, hA g T]
    refine ⟨c, fun T ↦ ?_⟩
    apply e.injective
    apply funext; intro j
    rw [hA_comm_proj T, map_smul, Pi.smul_apply, he_proj k (A T) j, he_proj k T j]
    by_cases hjk : j.1 = k
    · have hj_eq : j = kFin := Fin.ext hjk
      subst hj_eq
      simp only [kFin, ↓reduceIte]
      have hP_eq : fuzzyIsoProj d k T = e.symm (incl (e T kFin)) := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        apply funext; intro i
        rw [he_proj k T i]
        by_cases hik : i = kFin
        · subst hik; simp [incl, kFin]
        · have hne : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
          simp [incl, hne, hik]
      have hAT : e (A (fuzzyIsoProj d k T)) kFin = c • e T kFin := by
        rw [hP_eq]
        exact hB_eq (e T kFin)
      rw [hA_comm_proj T, he_proj k (A T) kFin] at hAT
      simpa [kFin] using hAT
    · simp [hjk]
  · refine ⟨0, fun T ↦ ?_⟩
    have hzero : fuzzyIsoProj d k T = 0 := by
      apply e.injective
      apply funext; intro j
      rw [he_proj k T j, map_zero, Pi.zero_apply]
      have hne : j.1 ≠ k := by omega
      simp [hne]
    rw [hzero, map_zero, clm_smul_zero]

/-- Each isotypic projector `fuzzyIsoProj d k` is idempotent. -/
theorem fuzzyIsoProj_idemp (d k : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyIsoProj d k (fuzzyIsoProj d k T) = fuzzyIsoProj d k T := by
  obtain ⟨e, _, he_proj⟩ := exists_fuzzyConjRep_equiv d
  apply e.injective
  funext j
  rw [he_proj k (fuzzyIsoProj d k T) j, he_proj k T j]
  split_ifs <;> rfl

/-- If `T ∈ L(V_{k+1})` transforms under the maximal torus `torusHom z` with weight `m`
satisfying `2k ≤ |m|`, then `T` lies in the top isotypic component `P_k(T) = T`. -/
theorem fuzzyIsoProj_eq_self_of_torusHom (k : ℕ) (T : FuzzyV k →L[ℂ] FuzzyV k) (m : ℤ)
    (hm : 2 * (k : ℤ) ≤ |m|)
    (hT : ∀ z : Circle,
      fuzzyConjugation k (TauCeti.SU2.torusHom z) T = ((z : ℂ) ^ m) • T) :
    fuzzyIsoProj k k T = T := by
  obtain ⟨e, he_comm, he_proj⟩ := exists_fuzzyConjRep_equiv k
  apply e.injective
  funext j
  rw [he_proj k T j]
  by_cases hjk : j.1 = k
  · simp [hjk]
  · simp only [hjk, ↓reduceIte]
    symm
    ext r
    have hjlt : j.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjk
    set w : ℤ := TauCeti.SU2.weight (2 * j.1) r
    have hw_abs : |w| ≤ 2 * (j.1 : ℤ) := by
      rw [show w = 2 * (r.1 : ℤ) - ((2 * j.1 : ℕ) : ℤ) from TauCeti.SU2.weight_def (2 * j.1) r]
      have hr : (r.1 : ℤ) ≤ 2 * (j.1 : ℤ) := by
        have := Nat.lt_succ_iff.mp r.isLt; omega
      rw [abs_le]; constructor <;> push_cast <;> omega
    have hmw_ne : m - w ≠ 0 := by
      intro h0
      have hmw : m = w := sub_eq_zero.mp h0
      rw [hmw] at hm
      omega
    have hact : ∀ z : Circle, (z : ℂ) ^ m * e T j r = (z : ℂ) ^ w * e T j r := fun z ↦ by
      have h1 := congrArg (fun x : ∀ i : Fin (k + 1), FuzzyV (2 * i.1) ↦ x j r)
        (he_comm (TauCeti.SU2.torusHom z) T)
      rw [hT z, map_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, fuzzyBlockRep_apply] at h1
      have hv : e T j = ∑ i : Fin (2 * j.1 + 1), (e T j i) • EuclideanSpace.single i 1 := by
        ext s
        change (e T j).ofLp s =
          (∑ i : Fin (2 * j.1 + 1), (e T j i) • EuclideanSpace.single i 1).ofLp s
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single s
          (fun i _ his ↦ by simp [EuclideanSpace.single, his.symm])
          (fun h ↦ absurd (Finset.mem_univ s) h)]
        simp [EuclideanSpace.single]
      have hrep : fuzzyRep (2 * j.1) (TauCeti.SU2.torusHom z) (e T j) r =
          (z : ℂ) ^ w * e T j r := by
        conv_lhs => rw [hv]
        rw [map_sum]
        change (∑ i : Fin (2 * j.1 + 1),
            fuzzyRep (2 * j.1) (TauCeti.SU2.torusHom z)
              ((e T j i) • EuclideanSpace.single i 1)).ofLp r = _
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp_rw [map_smul, fuzzyRep_torusHom_single, smul_smul, PiLp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r
          (fun i _ hir ↦ by simp [EuclideanSpace.single, hir.symm])
          (fun h ↦ absurd (Finset.mem_univ r) h)]
        simp [EuclideanSpace.single, w, mul_comm]
      exact h1.trans hrep
    let z : Circle := Circle.exp (Real.pi / ((m - w : ℤ) : ℝ))
    have hz_ne : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
    have hzmw : (z : ℂ) ^ (m - w) = -1 := by
      dsimp only [z]
      rw [Circle.coe_exp, ← Complex.exp_int_mul]
      have hmw_c : ((m : ℂ) - (w : ℂ)) ≠ 0 := by
        exact_mod_cast hmw_ne
      have hexp : ((m - w : ℤ) : ℂ) * (↑(Real.pi / ((m - w : ℤ) : ℝ)) * Complex.I) =
          (Real.pi : ℂ) * Complex.I := by
        push_cast
        field_simp [hmw_c]
      rw [hexp, Complex.exp_pi_mul_I]
    have hmul := hact z
    have hzm : (z : ℂ) ^ m = (z : ℂ) ^ (m - w) * (z : ℂ) ^ w := by
      rw [← zpow_add₀ hz_ne, sub_add_cancel]
    rw [hzm, hzmw] at hmul
    have hzw_ne : (z : ℂ) ^ w ≠ 0 := zpow_ne_zero w hz_ne
    have htwo : (-2 : ℂ) * ((z : ℂ) ^ w * e T j r) = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp htwo with h2 | hrest
    · norm_num at h2
    · exact (mul_eq_zero.mp hrest).resolve_left hzw_ne

end IsotypicProjectors

end

end Papers.arxiv_2005_08544
