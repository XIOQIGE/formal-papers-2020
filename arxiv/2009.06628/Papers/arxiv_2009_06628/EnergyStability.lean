module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrand A Khanwale, Kumar Saurabh, Milinda
   Fernando, Victor M. Calo, James A. Rossmanith, Hari Sundar, Baskar Ganapathysubramanian, "A
   fully-coupled framework for solving Cahn-Hilliard Navier-Stokes equations: Second-order,
   energy-stable numerical methods on adaptive octree based meshes", arXiv:2009.06628,
   https://arxiv.org/abs/2009.06628, DOI: https://doi.org/10.1016/j.cpc.2022.108501. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2009_06628.Conservation
public import Papers.arxiv_2009_06628.Estimates
public import Papers.arxiv_2009_06628.Forcing

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy Stability for the Semi-Discrete CHNS Scheme

Formalizes the main energy-stability analysis under standard Lean axioms:

* `advection_estimate`: the Cahn--Hilliard momentum advection-coupling identity
  (`lem:advection_estimate`, with the repaired viscous dissipation `viscousDissipation`).
* `energy_law_quartic`, `energy_stability_poly`, `energy_stability_sqrt`, and
  `energy_stability_quartic_sqrt`: the discrete energy dissipation law and conditional time-step
  energy-stability bounds (`thrm:energy_stability`, repaired with `Lv ^ 2` and `|alpha|`).
-/

public section

noncomputable section

namespace Papers.arxiv_2009_06628

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ENNReal

/-! ### Private `MemLp`, integrability, and plain-function `l2Inner` helpers -/

private lemma isFiniteMeasure_restrict_bdd {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using hΩ.measure_lt_top⟩

private lemma isBoundedW1p_timeAvg_loc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : W1p volume Ω 2} (hu : IsBoundedW1p u) (hv : IsBoundedW1p v) :
    IsBoundedW1p (timeAvg u v) := by
  rw [isBoundedW1p_iff] at hu hv ⊢
  have hval : W1p.value (timeAvg u v) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (1 / 2 : ℝ) • (W1p.value u x + W1p.value v x) := by
    rw [timeAvg_def]
    filter_upwards [W1p.value_smul_ae (1 / 2 : ℝ) (u + v), W1p.value_add_ae u v] with x hs ha
    rw [hs, Pi.smul_apply, ha, Pi.add_apply]
  exact ((hu.add hv).const_smul (1 / 2 : ℝ)).ae_eq hval.symm

private lemma memLp_top_affine_loc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (a b : ℝ) {φ : W1p volume Ω 2} (hφ : IsBoundedW1p φ) :
    MemLp (fun x ↦ a * W1p.value φ x + b) ∞ (volume.restrict (Ω : Set _)) :=
  (((isBoundedW1p_iff φ).mp hφ).const_mul a).add (memLp_top_const b)

private lemma integrable_sq_loc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict (Ω : Set _))) :
    Integrable (fun x ↦ f x ^ 2) (volume.restrict (Ω : Set _)) :=
  (hf.integrable_mul hf).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

private lemma integrable_top_mul_sq_loc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {a b : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : MemLp a ∞ (volume.restrict (Ω : Set _)))
    (hb : MemLp b 2 (volume.restrict (Ω : Set _))) :
    Integrable (fun x ↦ a x * b x ^ 2) (volume.restrict (Ω : Set _)) :=
  ((ha.mul (r := 2) hb).integrable_mul hb).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

private lemma integrable_density_velSqNorm_loc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg : ℝ) {φ : W1p volume Ω 2} (hφ : IsBoundedW1p φ) (v : SobolevH10Vec Ω) :
    Integrable (fun x ↦ density ρPos ρNeg (W1p.value φ x) * velSqNorm v x)
      (volume.restrict (Ω : Set _)) := by
  have hρ : MemLp (fun x ↦ density ρPos ρNeg (W1p.value φ x)) ∞ (volume.restrict (Ω : Set _)) :=
    (memLp_top_affine_loc (alpha ρPos ρNeg) (beta ρPos ρNeg) hφ).ae_eq
      (Eventually.of_forall fun _ ↦ (density_def _ _ _).symm)
  have hsum : (fun x ↦ density ρPos ρNeg (W1p.value φ x) * velSqNorm v x) =
      fun x ↦ ∑ i : Fin d, density ρPos ρNeg (W1p.value φ x) *
        (W1p.value (v i : W1p volume Ω 2) x) ^ 2 := by
    ext x; rw [velSqNorm_def, Finset.mul_sum]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_top_mul_sq_loc hρ (Lp.memLp (W1p.value (v i : W1p volume Ω 2)))

private lemma integrable_freeEnergy_loc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : W1p volume Ω 2} (hφ : IsBoundedW1p φ) :
    Integrable (fun x ↦ freeEnergy (W1p.value φ x)) (volume.restrict (Ω : Set _)) := by
  have := isFiniteMeasure_restrict_bdd hΩ
  have htop := (isBoundedW1p_iff φ).mp hφ
  have hsq : MemLp (fun x ↦ (W1p.value φ x) ^ 2 - 1) ∞ (volume.restrict (Ω : Set _)) :=
    ((htop.mul (r := ∞) htop).ae_eq (Eventually.of_forall fun _ ↦ by
      simp only [Pi.mul_apply]; ring)).sub (memLp_top_const (1 : ℝ))
  have hfe : MemLp (fun x ↦ freeEnergy (W1p.value φ x)) ∞ (volume.restrict (Ω : Set _)) :=
    ((hsq.mul (r := ∞) hsq).const_mul (1 / 4 : ℝ)).ae_eq
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, freeEnergy_def]; ring)
  exact hfe.integrable le_top

private lemma integrable_phiGradSqNorm_loc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : W1p volume Ω 2) :
    Integrable (fun x ↦ phiGradSqNorm φ x) (volume.restrict (Ω : Set _)) := by
  have hsum : (fun x ↦ phiGradSqNorm φ x) = fun x ↦ ∑ i : Fin d, (w1pPartialDerivL i φ x) ^ 2 :=
    funext (phiGradSqNorm_def φ)
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_sq_loc (Lp.memLp (w1pPartialDerivL i φ))

private lemma integrable_density_yCoord_loc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 1 < d) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ρPos ρNeg : ℝ) {φ : W1p volume Ω 2} (hφ : IsBoundedW1p φ) :
    Integrable (fun x ↦ density ρPos ρNeg (W1p.value φ x) * yCoord hd x)
      (volume.restrict (Ω : Set _)) := by
  have := isFiniteMeasure_restrict_bdd hΩ
  obtain ⟨yW, hy_val, _⟩ := exists_w1p_yCoord hd hΩ
  have hρ : MemLp (fun x ↦ density ρPos ρNeg (W1p.value φ x)) ∞ (volume.restrict (Ω : Set _)) :=
    (memLp_top_affine_loc (alpha ρPos ρNeg) (beta ρPos ρNeg) hφ).ae_eq
      (Eventually.of_forall fun _ ↦ (density_def _ _ _).symm)
  exact (hρ.mul (r := 2) ((Lp.memLp (W1p.value yW)).ae_eq hy_val)).integrable one_le_two

private lemma integrable_thirdDeriv_cube_loc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ_k φ_k1 : W1p volume Ω 2} (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1) :
    Integrable (fun x ↦ iteratedDeriv 3 freeEnergy (W1p.value (timeAvg φ_k φ_k1) x) *
      (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3) (volume.restrict (Ω : Set _)) := by
  have := isFiniteMeasure_restrict_bdd hΩ
  have h3 : MemLp (fun x ↦ iteratedDeriv 3 freeEnergy (W1p.value (timeAvg φ_k φ_k1) x)) ∞
      (volume.restrict (Ω : Set _)) := by
    simpa only [iteratedDeriv_three_freeEnergy, freeEnergyThirdDeriv_def] using
      ((isBoundedW1p_iff _).mp (isBoundedW1p_timeAvg_loc hφk hφk1)).const_mul (6 : ℝ)
  have hd : MemLp (fun x ↦ W1p.value φ_k1 x - W1p.value φ_k x) ∞ (volume.restrict (Ω : Set _)) :=
    ((isBoundedW1p_iff φ_k1).mp hφk1).sub ((isBoundedW1p_iff φ_k).mp hφk)
  have hd3 : MemLp (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3) ∞
      (volume.restrict (Ω : Set _)) :=
    ((hd.mul (r := ∞) hd).mul (r := ∞) hd).ae_eq
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  exact (h3.mul (r := ∞) hd3).integrable le_top

private lemma l2Inner_smul_left_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {c : ℝ} {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ c * f₂ x) :
    l2Inner Ω f₁ g = c * l2Inner Ω f₂ g := by
  rw [l2Inner_def, l2Inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx; rw [hx]; ring

private lemma l2Inner_zero_right_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (0 : ℝ)) :
    l2Inner Ω f g = 0 := by
  rw [l2Inner_def]
  have h0 : (fun x ↦ f x * g x) =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hg] with x hx; rw [hx, mul_zero]
  rw [integral_congr_ae h0, integral_zero]

private lemma l2Inner_congr_left_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Ω : Set _)] f₂) :
    l2Inner Ω f₁ g = l2Inner Ω f₂ g := by
  rw [l2Inner_def, l2Inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx; rw [hx]

private lemma neg_l2Inner_eq_mul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    {f₁ f₂ g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Ω : Set _), -(f₁ x * g₁ x) = c * (f₂ x * g₂ x)) :
    -l2Inner Ω f₁ g₁ = c * l2Inner Ω f₂ g₂ := by
  rw [l2Inner_def, l2Inner_def, ← integral_neg, ← integral_const_mul]
  exact integral_congr_ae h

private lemma sum2_l2Inner_smul_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    {f₁ f₂ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, f₁ i =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ c * f₂ i x)
    (g : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, l2Inner Ω (f₁ i) (g i j) =
      c * ∑ i : Fin d, ∑ j : Fin d, l2Inner Ω (f₂ i) (g i j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ l2Inner_smul_left_ae (hf i)

private lemma sum_l2Inner_sq_scaled {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    {g₁ g₂ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i, g₁ i =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ c * g₂ i x)
    (h2 : ∀ i, MemLp (g₂ i) 2 (volume.restrict (Ω : Set _))) :
    ∑ i : Fin d, l2Inner Ω (g₁ i) (g₂ i) =
      c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ i : Fin d, (g₂ i x) ^ 2 := by
  have hterm : ∀ i : Fin d,
      l2Inner Ω (g₁ i) (g₂ i) =
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (g₂ i x) ^ 2 := fun i ↦ by
    rw [l2Inner_smul_left_ae (hg i), l2Inner_def]
    exact congrArg (c * ·) (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
  simp_rw [hterm, ← Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_sq_loc (h2 i)]

private lemma sum2_l2Inner_weighted_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : MemLp a ∞ (volume.restrict (Ω : Set _)))
    (hg : ∀ i j, g₁ i j =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ c * g₂ i j x)
    (h2 : ∀ i j, MemLp (g₂ i j) 2 (volume.restrict (Ω : Set _))) :
    ∑ i : Fin d, ∑ j : Fin d, l2Inner Ω (g₁ i j) (fun x ↦ a x * g₂ i j x) =
      c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        a x * ∑ i : Fin d, ∑ j : Fin d, (g₂ i j x) ^ 2 := by
  have hint : ∀ i j, Integrable (fun x ↦ a x * (g₂ i j x) ^ 2) (volume.restrict (Ω : Set _)) :=
    fun i j ↦ integrable_top_mul_sq_loc ha (h2 i j)
  have hterm : ∀ i j,
      l2Inner Ω (g₁ i j) (fun x ↦ a x * g₂ i j x) =
        c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), a x * (g₂ i j x) ^ 2 := fun i j ↦ by
    rw [l2Inner_smul_left_ae (hg i j), l2Inner_def]
    exact congrArg (c * ·) (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hinner : ∀ i : Fin d,
      ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), a x * (g₂ i j x) ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ j : Fin d, a x * (g₂ i j x) ^ 2 :=
    fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_l2Inner_diff_mid_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c : ℝ)
    {g0 g1 gDiff gMid : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (h0 : ∀ i, MemLp (g0 i) 2 (volume.restrict (Ω : Set _)))
    (h1 : ∀ i, MemLp (g1 i) 2 (volume.restrict (Ω : Set _)))
    (hDiff : ∀ i, gDiff i =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ g1 i x - g0 i x)
    (hMid : ∀ i, gMid i =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (g0 i x + g1 i x) / 2) :
    c * ∑ i : Fin d, l2Inner Ω (gDiff i) (gMid i) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (c / 2) * ∑ i : Fin d, (g1 i x) ^ 2) -
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (c / 2) * ∑ i : Fin d, (g0 i x) ^ 2) := by
  have hterm : ∀ i : Fin d,
      l2Inner Ω (gDiff i) (gMid i) =
        (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((g1 i x) ^ 2 - (g0 i x) ^ 2) := fun i ↦ by
    rw [l2Inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hDiff i, hMid i] with x hd hm; rw [hd, hm]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hint0 := integrable_finsetSum Finset.univ fun i _ ↦ integrable_sq_loc (h0 i)
  have hint1 := integrable_finsetSum Finset.univ fun i _ ↦ integrable_sq_loc (h1 i)
  have hsub : ∀ i : Fin d,
      Integrable (fun x ↦ g1 i x ^ 2 - g0 i x ^ 2) (volume.restrict (Ω : Set _)) := fun i ↦
    (integrable_sq_loc (h1 i)).sub (integrable_sq_loc (h0 i))
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hsub i,
    ← mul_assoc, ← integral_const_mul,
    ← integral_sub (hint1.const_mul (c / 2)) (hint0.const_mul (c / 2))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Finset.sum_sub_distrib]
  ring

private lemma value_smul_vec_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (v : SobolevH10Vec Ω) (i : Fin d) :
    W1p.value ((c • v) i : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ c * W1p.value (v i : W1p volume Ω 2) x := by
  have hcoe : (((c • v) i : W1p0 volume Ω 2) : W1p volume Ω 2) = c • (v i : W1p volume Ω 2) := rfl
  rw [hcoe]
  filter_upwards [W1p.value_smul_ae c (v i : W1p volume Ω 2)] with x hx
  simpa only [Pi.smul_apply, smul_eq_mul] using hx

private lemma deriv_smul_vec_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (v : SobolevH10Vec Ω) (i j : Fin d) :
    w1pPartialDerivL j ((c • v) i : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ c * w1pPartialDerivL j (v i : W1p volume Ω 2) x := by
  have hcoe : (((c • v) i : W1p0 volume Ω 2) : W1p volume Ω 2) = c • (v i : W1p volume Ω 2) := rfl
  rw [hcoe, map_smul]
  filter_upwards [Lp.coeFn_smul c (w1pPartialDerivL j (v i : W1p volume Ω 2))] with x hx
  simpa only [Pi.smul_apply, smul_eq_mul] using hx

/-! ### Private plain-`ℝ` algebraic combination helpers -/

private lemma real_advection_comb {s1 s2 s3 t1 t2 t3 t4 t5 t6 t7 a ke corr adv visc grav : ℝ}
    (hmom : s1 + s2 + s3 - t4 - t5 + t6 - t7 = 0)
    (h1 : s1 = t1) (h2 : s2 = t2) (h3 : s3 = t3)
    (hcont : a - t2 - t3 = 0) (hevol : t1 + a = (1 / 2 : ℝ) * ke - corr)
    (hforc : -t4 = adv) (hpres : t5 = 0) (hvisc : t6 = visc) (hgrav : -t7 = grav) :
    adv = -(1 / 2 : ℝ) * ke + corr - visc - grav := by linarith

private lemma real_chemPot_comb {a b c a' b1 b2 c' r : ℝ}
    (hcp : -a + b + c = 0) (h1 : a = a') (h2 : b = b1 - r) (h3 : c = c') (hc : b2 = b1 + c') :
    -a' + b2 - r = 0 := by linarith

private lemma real_energy_law_comb
    {e0 e1 keDiff chDiff gDiff muphi adv rPsi corr visc muDiss We Cn Fr δt Pe Re : ℝ}
    (hWe : We ≠ 0) (hCn : Cn ≠ 0)
    (he : e1 - e0 = (1 / 2 : ℝ) * keDiff + (1 / (Cn * We)) * chDiff + (1 / Fr) * gDiff)
    (hch : muphi - δt * adv + (δt / (Pe * Cn)) * muDiss = 0)
    (hcp : -muphi + chDiff - (1 / 24 : ℝ) * rPsi = 0)
    (hadv : (δt / (We * Cn)) * adv =
      -(1 / 2 : ℝ) * keDiff + (1 / 8 : ℝ) * corr - (δt / Re) * visc - (1 / Fr) * gDiff) :
    e1 - e0 = -(δt / Re) * visc - (δt / (Pe * Cn ^ 2 * We)) * muDiss +
      (1 / (24 * We * Cn)) * rPsi + (1 / 8 : ℝ) * corr := by
  have h1 : chDiff - (1 / 24 : ℝ) * rPsi = δt * adv - (δt / (Pe * Cn)) * muDiss := by linarith
  have h2 := congrArg ((1 / (We * Cn)) * ·) h1
  have h3 : (1 / (Cn * We)) * chDiff - (1 / (24 * We * Cn)) * rPsi =
      (δt / (We * Cn)) * adv - (δt / (Pe * Cn ^ 2 * We)) * muDiss := by
    calc (1 / (Cn * We)) * chDiff - (1 / (24 * We * Cn)) * rPsi
        = (1 / (We * Cn)) * (chDiff - (1 / 24 : ℝ) * rPsi) := by field_simp
      _ = (1 / (We * Cn)) * (δt * adv - (δt / (Pe * Cn)) * muDiss) := h2
      _ = (δt / (We * Cn)) * adv - (δt / (Pe * Cn ^ 2 * We)) * muDiss := by field_simp
  linarith

private lemma real_energy_stab_poly
    {e0 e1 δt Re Pe Cn We visc muDiss rPsi corr vol Lφ Lv Pmax αAbs : ℝ}
    (hδt : 0 < δt) (hWe : 0 < We) (hCn : 0 < Cn)
    (hlaw : e1 - e0 = -(δt / Re) * visc - (δt / (Pe * Cn ^ 2 * We)) * muDiss +
      (1 / (24 * We * Cn)) * rPsi + (1 / 8 : ℝ) * corr)
    (hr1 : (1 / 24 : ℝ) * |rPsi| ≤ vol * Lφ ^ 3 * Pmax * δt ^ 3)
    (hr2 : |(1 / 8 : ℝ) * corr| ≤ (1 / 8 : ℝ) * vol * αAbs * Lφ * Lv ^ 2 * δt ^ 3)
    (hcond : δt ^ 2 * ((vol * Lφ ^ 3 * Pmax) / (We * Cn) + vol * αAbs * Lφ * Lv ^ 2 / 8) ≤
      (1 / Re) * visc + (1 / (Pe * Cn ^ 2 * We)) * muDiss) :
    e1 ≤ e0 := by
  have hWC : 0 < We * Cn := mul_pos hWe hCn
  have hb1 : (1 / (24 * We * Cn)) * rPsi ≤ ((vol * Lφ ^ 3 * Pmax) / (We * Cn)) * δt ^ 3 := by
    have hle : (1 / 24 : ℝ) * rPsi ≤ vol * Lφ ^ 3 * Pmax * δt ^ 3 :=
      (mul_le_mul_of_nonneg_left (le_abs_self rPsi) (by norm_num)).trans hr1
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hWC)
    have hlhs : ((1 / 24 : ℝ) * rPsi) / (We * Cn) = (1 / (24 * We * Cn)) * rPsi := by ring
    have hrhs : (vol * Lφ ^ 3 * Pmax * δt ^ 3) / (We * Cn) =
        ((vol * Lφ ^ 3 * Pmax) / (We * Cn)) * δt ^ 3 := by ring
    rwa [hlhs, hrhs] at hdiv
  have hb2 : (1 / 8 : ℝ) * corr ≤ (vol * αAbs * Lφ * Lv ^ 2 / 8) * δt ^ 3 := by
    linarith [(le_abs_self ((1 / 8 : ℝ) * corr)).trans hr2]
  have hmul := mul_le_mul_of_nonneg_left hcond (le_of_lt hδt)
  have hstep1 :
      δt * (δt ^ 2 * ((vol * Lφ ^ 3 * Pmax) / (We * Cn) + vol * αAbs * Lφ * Lv ^ 2 / 8)) =
        ((vol * Lφ ^ 3 * Pmax) / (We * Cn)) * δt ^ 3 +
          (vol * αAbs * Lφ * Lv ^ 2 / 8) * δt ^ 3 := by ring
  have hstep2 :
      δt * ((1 / Re) * visc + (1 / (Pe * Cn ^ 2 * We)) * muDiss) =
        (δt / Re) * visc + (δt / (Pe * Cn ^ 2 * We)) * muDiss := by ring
  linarith

private lemma real_sq_mul_le_of_le_sqrt {δt numer denom : ℝ}
    (hδt : 0 < δt) (hden : 0 < denom) (hle : δt ≤ Real.sqrt (numer / denom)) :
    δt ^ 2 * denom ≤ numer := by
  have hnn : 0 ≤ numer / denom := by
    by_contra hlt; push Not at hlt
    linarith [Real.sqrt_eq_zero_of_nonpos (le_of_lt hlt)]
  have hsq : δt ^ 2 ≤ numer / denom :=
    (sq_le_sq' (by linarith) hle).trans_eq (Real.sq_sqrt hnn)
  have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt hden)
  rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at hmul

/-! ### 1. Lemma 6 (`lem:advection_estimate`, repaired viscous dissipation) -/

private lemma momentum_gravity_term {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ} (hδt : δt ≠ 0)
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hμ_grav : l2Inner Ω (fun _ ↦ 1) (w1pPartialDerivL ⟨1, hd⟩ (timeAvg μ_k μ_k1)) = 0) :
    -(∑ i : Fin d,
        l2Inner Ω (W1p.value ((δt • timeAvg v_k v_k1) i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value (timeAvg φ_k φ_k1) x) *
            gravityVec hd i / Fr)) =
      (1 / Fr) * l2Inner Ω (yCoord hd)
        (fun x ↦ density ρPos ρNeg (W1p.value φ_k1 x) -
          density ρPos ρNeg (W1p.value φ_k x)) := by
  let φTilde := timeAvg φ_k φ_k1
  let vTilde := timeAvg v_k v_k1
  obtain ⟨yW, hy_val, hy_grad⟩ := exists_w1p_yCoord hd hΩ
  have hwc := weak_continuity hsol hφk hφk1 yW
  have hflux_zero :
      ∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i yW)
        (thermoFlux ρPos ρNeg Cn (timeAvg μ_k μ_k1) i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = ⟨1, hd⟩
    · subst hi
      rw [l2Inner_def]
      have hcongr :
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              w1pPartialDerivL ⟨1, hd⟩ yW x *
                thermoFlux ρPos ρNeg Cn (timeAvg μ_k μ_k1) ⟨1, hd⟩ x) =
            thermoCoeff ρPos ρNeg Cn *
              l2Inner Ω (fun _ ↦ 1) (w1pPartialDerivL ⟨1, hd⟩ (timeAvg μ_k μ_k1)) := by
        rw [l2Inner_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hy_grad ⟨1, hd⟩] with x hx
        simp only [hx, gravityVec_def, ↓reduceIte, thermoFlux_def]; ring
      rw [hcongr, hμ_grav, mul_zero]
    · rw [l2Inner_comm]
      exact l2Inner_zero_right_ae ((hy_grad i).mono fun x hx ↦ by
        simp only [hx, gravityVec_def, hi, ↓reduceIte, neg_zero])
  have hconv_eq :
      ∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i yW)
          (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
            W1p.value (vTilde i : W1p volume Ω 2) x) =
        l2Inner Ω (W1p.value yW) (fun x ↦ (density ρPos ρNeg (W1p.value φ_k1 x) -
          density ρPos ρNeg (W1p.value φ_k x)) / δt) := by
    dsimp only at hwc; rw [hflux_zero, mul_zero, sub_zero] at hwc; linarith
  have hneg :
      -(∑ i : Fin d, l2Inner Ω (W1p.value ((δt • vTilde) i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) * gravityVec hd i / Fr)) =
        (δt / Fr) * ∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i yW)
          (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
            W1p.value (vTilde i : W1p volume Ω 2) x) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ neg_l2Inner_eq_mul ?_
    filter_upwards [value_smul_vec_ae δt vTilde i, hy_grad i] with x hxv hxy
    rw [hxv, hxy]; ring
  rw [hneg, hconv_eq, l2Inner_def, l2Inner_def, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hy_val] with x hx; rw [hx]; field_simp

private lemma pressure_term_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v : SobolevH10Vec Ω} (hv : sobolevDivH10L v = 0) (p : W1p volume Ω 2) (c δt : ℝ) :
    c * (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i ((δt • v) i : W1p volume Ω 2)) (W1p.value p)) = 0 := by
  have hterm : ∀ i : Fin d,
      l2Inner Ω (w1pPartialDerivL i ((δt • v) i : W1p volume Ω 2)) (W1p.value p) =
        (-δt) * l2Inner Ω (W1p.value (v i : W1p volume Ω 2)) (w1pPartialDerivL i p) := fun i ↦ by
    have h1 := l2Inner_smul_left_ae (g := W1p.value p) (deriv_smul_vec_ae δt v i i)
    have h2 := congrArg (δt * ·) (w1p0_ibp (u := v i) (f := p) i)
    dsimp only at h2
    rw [mul_neg] at h2
    linarith
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sobolevH10Vec_div_zero_ibp hv p, mul_zero, mul_zero]

private lemma viscous_term_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ηPos ηNeg Re δt : ℝ) {φ : W1p volume Ω 2} (hφ : IsBoundedW1p φ) (v : SobolevH10Vec Ω) :
    (1 / Re) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j ((δt • v) i : W1p volume Ω 2))
          (fun x ↦ viscosity ηPos ηNeg (W1p.value φ x) *
            w1pPartialDerivL j (v i : W1p volume Ω 2) x)) =
      (δt / Re) * viscousDissipation ηPos ηNeg φ v := by
  have hη : MemLp (fun x ↦ viscosity ηPos ηNeg (W1p.value φ x)) ∞
      (volume.restrict (Ω : Set _)) :=
    (memLp_top_affine_loc (gamma ηPos ηNeg) (xi ηPos ηNeg) hφ).ae_eq
      (Eventually.of_forall fun _ ↦ (viscosity_def _ _ _).symm)
  rw [sum2_l2Inner_weighted_sq hη (deriv_smul_vec_ae δt v)
      (fun i j ↦ Lp.memLp (w1pPartialDerivL j (v i : W1p volume Ω 2))),
    viscousDissipation_def]
  have hcongr :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          viscosity ηPos ηNeg (W1p.value φ x) *
            ∑ i : Fin d, ∑ j : Fin d, (w1pPartialDerivL j (v i : W1p volume Ω 2) x) ^ 2) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          viscosity ηPos ηNeg (W1p.value φ x) * gradFrobSqNorm v x :=
    integral_congr_ae (Eventually.of_forall fun x ↦
      congrArg (viscosity ηPos ηNeg (W1p.value φ x) * ·) (gradFrobSqNorm_def v x).symm)
  rw [hcongr]; ring

/-- Advection-coupling identity with the repaired viscous dissipation `viscousDissipation`:
expresses the Cahn--Hilliard advection coupling `(δt / (We Cn)) ∑ᵢ (φ̃ ṽᵢ, ∂ᵢ μ̃)` via the
kinetic energy increment, temporal density-change correction, viscous dissipation, and
gravitational potential increment. -/
theorem advection_estimate {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hCn : Cn ≠ 0) (hWe : We ≠ 0) (hδt : δt ≠ 0)
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hμk : IsBoundedW1p μ_k) (hμk1 : IsBoundedW1p μ_k1)
    (hvk : ∀ i : Fin d, IsBoundedW1p (v_k i : W1p volume Ω 2))
    (hvk1 : ∀ i : Fin d, IsBoundedW1p (v_k1 i : W1p volume Ω 2))
    (dφ : Fin d → W1p volume Ω 2)
    (hdφ_val : ∀ i : Fin d, W1p.value (dφ i) = w1pPartialDerivL i (timeAvg φ_k φ_k1))
    (hdφ_bdd : ∀ i : Fin d, IsBoundedW1p (dφ i))
    (hμ_grav : l2Inner Ω (fun _ ↦ 1) (w1pPartialDerivL ⟨1, hd⟩ (timeAvg μ_k μ_k1)) = 0) :
    let φTilde := timeAvg φ_k φ_k1
    let vTilde := timeAvg v_k v_k1
    let μTilde := timeAvg μ_k μ_k1
    (δt / (We * Cn)) * (∑ i : Fin d,
        l2Inner Ω (fun x ↦ W1p.value φTilde x * W1p.value (vTilde i : W1p volume Ω 2) x)
          (w1pPartialDerivL i μTilde)) =
      -(1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (density ρPos ρNeg (W1p.value φ_k1 x) * velSqNorm v_k1 x -
           density ρPos ρNeg (W1p.value φ_k x) * velSqNorm v_k x)) +
      (1 / 8 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
            velDiffSqNorm v_k v_k1 x) -
      (δt / Re) * viscousDissipation ηPos ηNeg φTilde vTilde -
      (1 / Fr) * l2Inner Ω (yCoord hd)
        (fun x ↦ density ρPos ρNeg (W1p.value φ_k1 x) -
          density ρPos ρNeg (W1p.value φ_k x)) := by
  intro φTilde vTilde μTilde
  have hmom := hsol.momentum (δt • vTilde)
  have hcont := continuity_tested_velSqNorm hsol hδt hφk hφk1 hvk hvk1
  have hevol := evolution_term_estimate (ρPos := ρPos) (ρNeg := ρNeg)
    (v_k := v_k) (v_k1 := v_k1) hφk hφk1
  have hdiv : sobolevDivH10L vTilde = 0 :=
    sobolevDivH10L_timeAvg_eq_zero hsol.solenoidal_k hsol.solenoidal_k1
  have ht1 :
      (∑ i : Fin d, l2Inner Ω (W1p.value ((δt • vTilde) i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
            ((W1p.value (v_k1 i : W1p volume Ω 2) x -
              W1p.value (v_k i : W1p volume Ω 2) x) / δt))) =
        ∑ i : Fin d, l2Inner Ω
          (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
            (W1p.value (v_k1 i : W1p volume Ω 2) x - W1p.value (v_k i : W1p volume Ω 2) x))
          (W1p.value (vTilde i : W1p volume Ω 2)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [l2Inner_def, l2Inner_def]
      refine integral_congr_ae ?_
      filter_upwards [value_smul_vec_ae δt vTilde i] with x hx; rw [hx]; field_simp
  have ht2 := sum2_l2Inner_smul_left (value_smul_vec_ae δt vTilde)
    (fun i j x ↦ density ρPos ρNeg (W1p.value φTilde x) *
      W1p.value (vTilde j : W1p volume Ω 2) x * w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)
  have ht3 :
      (1 / Pe) * (∑ i : Fin d, ∑ j : Fin d,
          l2Inner Ω (W1p.value ((δt • vTilde) i : W1p volume Ω 2))
            (fun x ↦ thermoFlux ρPos ρNeg Cn μTilde j x *
              w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)) =
        (δt / Pe) * (∑ i : Fin d, ∑ j : Fin d,
          l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2))
            (fun x ↦ thermoFlux ρPos ρNeg Cn μTilde j x *
              w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)) := by
    rw [sum2_l2Inner_smul_left (value_smul_vec_ae δt vTilde)]; ring
  have ht4 :
      -((Cn / We) * (∑ i : Fin d, ∑ j : Fin d,
          l2Inner Ω (w1pPartialDerivL j ((δt • vTilde) i : W1p volume Ω 2))
            (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x))) =
        (δt / (We * Cn)) * (∑ i : Fin d,
          l2Inner Ω (fun x ↦ W1p.value φTilde x * W1p.value (vTilde i : W1p volume Ω 2) x)
            (w1pPartialDerivL i μTilde)) := by
    have hl :
        -((Cn / We) * (∑ i : Fin d, ∑ j : Fin d,
            l2Inner Ω (w1pPartialDerivL j ((δt • vTilde) i : W1p volume Ω 2))
              (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x))) =
          (-(Cn / We)) * (∑ i : Fin d, ∑ j : Fin d,
            l2Inner Ω (fun x ↦ δt * w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)
              (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x)) := by
      rw [← neg_mul]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        l2Inner_congr_left_ae (deriv_smul_vec_ae δt vTilde i j)
    have hr :
        (δt / (We * Cn)) * (∑ i : Fin d,
            l2Inner Ω (fun x ↦ W1p.value φTilde x * w1pPartialDerivL i μTilde x)
              (W1p.value (vTilde i : W1p volume Ω 2))) =
          (δt / (We * Cn)) * (∑ i : Fin d,
            l2Inner Ω (fun x ↦ W1p.value φTilde x * W1p.value (vTilde i : W1p volume Ω 2) x)
              (w1pPartialDerivL i μTilde)) := by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [l2Inner_def, l2Inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    exact (hl.trans (weak_forcing_equivalence hΩ hCn hWe hsol hφk hφk1 hμk hμk1 hvk hvk1
      dφ hdφ_val hdφ_bdd)).trans hr
  have ht5 := pressure_term_zero hdiv (timeAvg p_k p_k1) (1 / We) δt
  have ht6 := viscous_term_eq ηPos ηNeg Re δt (isBoundedW1p_timeAvg_loc hφk hφk1) vTilde
  have ht7 := momentum_gravity_term hΩ hδt hsol hφk hφk1 hμ_grav
  dsimp only at hmom hcont hevol
  exact real_advection_comb hmom ht1 ht2 ht3 hcont hevol ht4 ht5 ht6 ht7

/-! ### 2. Theorem 1 (`thrm:energy_stability`, repaired) -/

private lemma cahnHilliard_tested_muTilde {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hd : 1 < d} {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ} (hδt : δt ≠ 0)
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1) :
    l2Inner Ω (W1p.value (timeAvg μ_k μ_k1)) (fun x ↦ W1p.value φ_k1 x - W1p.value φ_k x) -
      δt * (∑ i : Fin d,
        l2Inner Ω (fun x ↦ W1p.value (timeAvg φ_k φ_k1) x *
            W1p.value ((timeAvg v_k v_k1) i : W1p volume Ω 2) x)
          (w1pPartialDerivL i (timeAvg μ_k μ_k1))) +
      (δt / (Pe * Cn)) * chemPotDissipation (timeAvg μ_k μ_k1) = 0 := by
  let φTilde := timeAvg φ_k φ_k1
  let vTilde := timeAvg v_k v_k1
  let μTilde := timeAvg μ_k μ_k1
  have hch := hsol.cahnHilliard (δt • μTilde)
  dsimp only at hch
  have hdm : ∀ i : Fin d,
      w1pPartialDerivL i (δt • μTilde) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ δt * w1pPartialDerivL i μTilde x := fun i ↦ by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul δt (w1pPartialDerivL i μTilde)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have h1 :
      l2Inner Ω (W1p.value (δt • μTilde)) (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) / δt) =
        l2Inner Ω (W1p.value μTilde) (fun x ↦ W1p.value φ_k1 x - W1p.value φ_k x) := by
    rw [l2Inner_def, l2Inner_def]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_smul_ae δt μTilde] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; field_simp
  have h2 :
      (∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i (δt • μTilde))
          (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x * W1p.value φTilde x)) =
        δt * (∑ i : Fin d, l2Inner Ω
          (fun x ↦ W1p.value φTilde x * W1p.value (vTilde i : W1p volume Ω 2) x)
          (w1pPartialDerivL i μTilde)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [l2Inner_smul_left_ae (hdm i), l2Inner_def, l2Inner_def]
    exact congrArg (δt * ·) (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
  have h3 :
      (1 / (Pe * Cn)) * (∑ i : Fin d,
          l2Inner Ω (w1pPartialDerivL i (δt • μTilde)) (w1pPartialDerivL i μTilde)) =
        (δt / (Pe * Cn)) * chemPotDissipation μTilde := by
    rw [sum_l2Inner_sq_scaled hdm (fun i ↦ Lp.memLp (w1pPartialDerivL i μTilde)),
      chemPotDissipation_def]
    have hcongr :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ∑ i : Fin d, (w1pPartialDerivL i μTilde x) ^ 2) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), phiGradSqNorm μTilde x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ (phiGradSqNorm_def μTilde x).symm)
    rw [hcongr]; ring
  rw [h1, h2, h3] at hch
  exact hch

private lemma chemPot_tested_phiDiff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hd : 1 < d} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1) :
    -l2Inner Ω (W1p.value (timeAvg μ_k μ_k1)) (fun x ↦ W1p.value φ_k1 x - W1p.value φ_k x) +
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          freeEnergy (W1p.value φ_k1 x) + (Cn ^ 2 / 2) * phiGradSqNorm φ_k1 x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          freeEnergy (W1p.value φ_k x) + (Cn ^ 2 / 2) * phiGradSqNorm φ_k x)) -
      (1 / 24 : ℝ) * l2Inner Ω (fun x ↦ freeEnergyThirdDeriv (W1p.value (timeAvg φ_k φ_k1) x))
        (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3) = 0 := by
  let φTilde := timeAvg φ_k φ_k1
  let μTilde := timeAvg μ_k μ_k1
  have hcp := hsol.chemPot (φ_k1 - φ_k)
  have h1 : l2Inner Ω (W1p.value (φ_k1 - φ_k)) (W1p.value μTilde) =
      l2Inner Ω (W1p.value μTilde) (fun x ↦ W1p.value φ_k1 x - W1p.value φ_k x) := by
    rw [l2Inner_def, l2Inner_def]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_sub_ae φ_k1 φ_k] with x hx; rw [hx, Pi.sub_apply]; ring
  have h2 :
      l2Inner Ω (W1p.value (φ_k1 - φ_k)) (fun x ↦ freeEnergyDeriv (W1p.value φTilde x)) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), freeEnergy (W1p.value φ_k1 x)) -
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), freeEnergy (W1p.value φ_k x)) -
          (1 / 24 : ℝ) * l2Inner Ω (fun x ↦ freeEnergyThirdDeriv (W1p.value φTilde x))
            (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3) := by
    have hcomm :
        l2Inner Ω (W1p.value (φ_k1 - φ_k)) (fun x ↦ freeEnergyDeriv (W1p.value φTilde x)) =
          l2Inner Ω (fun x ↦ freeEnergyDeriv (W1p.value φTilde x))
            (fun x ↦ W1p.value φ_k1 x - W1p.value φ_k x) := by
      rw [l2Inner_def, l2Inner_def]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_sub_ae φ_k1 φ_k] with x hx; rw [hx, Pi.sub_apply]; ring
    rw [hcomm, free_energy_taylor_quartic hΩ hφk hφk1]
    congr 1; rw [l2Inner_def]
    rw [integral_congr_ae (Eventually.of_forall fun _ ↦ mul_one _),
      integral_sub (integrable_freeEnergy_loc hΩ hφk1) (integrable_freeEnergy_loc hΩ hφk)]
  have h3 :
      Cn ^ 2 * (∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i (φ_k1 - φ_k))
          (w1pPartialDerivL i φTilde)) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (Cn ^ 2 / 2) * phiGradSqNorm φ_k1 x) -
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (Cn ^ 2 / 2) * phiGradSqNorm φ_k x) := by
    have hdiff_ae : ∀ i : Fin d,
        w1pPartialDerivL i (φ_k1 - φ_k) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ w1pPartialDerivL i φ_k1 x - w1pPartialDerivL i φ_k x := fun i ↦ by
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (w1pPartialDerivL i φ_k1) (w1pPartialDerivL i φ_k)]
        with x hx; rw [hx, Pi.sub_apply]
    have hmid_ae : ∀ i : Fin d,
        w1pPartialDerivL i φTilde =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ (w1pPartialDerivL i φ_k x + w1pPartialDerivL i φ_k1 x) / 2 := fun i ↦ by
      dsimp only [φTilde]; rw [timeAvg_def, map_smul, map_add]
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (w1pPartialDerivL i φ_k + w1pPartialDerivL i φ_k1),
        Lp.coeFn_add (w1pPartialDerivL i φ_k) (w1pPartialDerivL i φ_k1)] with x hs ha
      rw [hs, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply]; ring
    rw [sum_l2Inner_diff_mid_sq (Cn ^ 2) (fun i ↦ Lp.memLp (w1pPartialDerivL i φ_k))
      (fun i ↦ Lp.memLp (w1pPartialDerivL i φ_k1)) hdiff_ae hmid_ae]
    exact congrArg₂ (· - ·)
      (integral_congr_ae (Eventually.of_forall fun x ↦
        congrArg ((Cn ^ 2 / 2) * ·) (phiGradSqNorm_def φ_k1 x).symm))
      (integral_congr_ae (Eventually.of_forall fun x ↦
        congrArg ((Cn ^ 2 / 2) * ·) (phiGradSqNorm_def φ_k x).symm))
  have hcombine :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          freeEnergy (W1p.value φ_k1 x) + (Cn ^ 2 / 2) * phiGradSqNorm φ_k1 x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          freeEnergy (W1p.value φ_k x) + (Cn ^ 2 / 2) * phiGradSqNorm φ_k x) =
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), freeEnergy (W1p.value φ_k1 x)) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), freeEnergy (W1p.value φ_k x))) +
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (Cn ^ 2 / 2) * phiGradSqNorm φ_k1 x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (Cn ^ 2 / 2) * phiGradSqNorm φ_k x)) := by
    rw [integral_add (integrable_freeEnergy_loc hΩ hφk1)
          ((integrable_phiGradSqNorm_loc φ_k1).const_mul (Cn ^ 2 / 2)),
      integral_add (integrable_freeEnergy_loc hΩ hφk)
          ((integrable_phiGradSqNorm_loc φ_k).const_mul (Cn ^ 2 / 2))]
    ring
  exact real_chemPot_comb hcp h1 h2 h3 hcombine

private lemma totalEnergy_sub_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ρPos ρNeg We Cn Fr : ℝ) {v_k v_k1 : SobolevH10Vec Ω} {φ_k φ_k1 : W1p volume Ω 2}
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1) :
    totalEnergy hd ρPos ρNeg We Cn Fr v_k1 φ_k1 - totalEnergy hd ρPos ρNeg We Cn Fr v_k φ_k =
      (1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (density ρPos ρNeg (W1p.value φ_k1 x) * velSqNorm v_k1 x -
           density ρPos ρNeg (W1p.value φ_k x) * velSqNorm v_k x)) +
      (1 / (Cn * We)) *
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            freeEnergy (W1p.value φ_k1 x) + (Cn ^ 2 / 2) * phiGradSqNorm φ_k1 x) -
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            freeEnergy (W1p.value φ_k x) + (Cn ^ 2 / 2) * phiGradSqNorm φ_k x)) +
      (1 / Fr) * l2Inner Ω (yCoord hd)
        (fun x ↦ density ρPos ρNeg (W1p.value φ_k1 x) -
          density ρPos ρNeg (W1p.value φ_k x)) := by
  rw [totalEnergy_def, totalEnergy_def]
  have hke := integral_sub (integrable_density_velSqNorm_loc ρPos ρNeg hφk1 v_k1)
    (integrable_density_velSqNorm_loc ρPos ρNeg hφk v_k)
  have hgrav :
      l2Inner Ω (yCoord hd)
          (fun x ↦ density ρPos ρNeg (W1p.value φ_k1 x) -
            density ρPos ρNeg (W1p.value φ_k x)) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          density ρPos ρNeg (W1p.value φ_k1 x) * yCoord hd x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          density ρPos ρNeg (W1p.value φ_k x) * yCoord hd x) := by
    rw [l2Inner_def, ← integral_sub (integrable_density_yCoord_loc hd hΩ ρPos ρNeg hφk1)
      (integrable_density_yCoord_loc hd hΩ ρPos ρNeg hφk)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hke, hgrav]; ring

/-- Discrete energy balance between consecutive time levels for the Crank--Nicolson CHNS scheme
with quartic double-well free energy, using the repaired `totalEnergy` and
`viscousDissipation`. -/
theorem energy_law_quartic {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hCn : Cn ≠ 0) (hWe : We ≠ 0) (hδt : δt ≠ 0)
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hμk : IsBoundedW1p μ_k) (hμk1 : IsBoundedW1p μ_k1)
    (hvk : ∀ i : Fin d, IsBoundedW1p (v_k i : W1p volume Ω 2))
    (hvk1 : ∀ i : Fin d, IsBoundedW1p (v_k1 i : W1p volume Ω 2))
    (dφ : Fin d → W1p volume Ω 2)
    (hdφ_val : ∀ i : Fin d, W1p.value (dφ i) = w1pPartialDerivL i (timeAvg φ_k φ_k1))
    (hdφ_bdd : ∀ i : Fin d, IsBoundedW1p (dφ i))
    (hμ_grav : l2Inner Ω (fun _ ↦ 1) (w1pPartialDerivL ⟨1, hd⟩ (timeAvg μ_k μ_k1)) = 0) :
    let φTilde := timeAvg φ_k φ_k1
    let vTilde := timeAvg v_k v_k1
    let μTilde := timeAvg μ_k μ_k1
    totalEnergy hd ρPos ρNeg We Cn Fr v_k1 φ_k1 - totalEnergy hd ρPos ρNeg We Cn Fr v_k φ_k =
      -(δt / Re) * viscousDissipation ηPos ηNeg φTilde vTilde -
      (δt / (Pe * Cn ^ 2 * We)) * chemPotDissipation μTilde +
      (1 / (24 * We * Cn)) * l2Inner Ω (fun x ↦ freeEnergyThirdDeriv (W1p.value φTilde x))
        (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3) +
      (1 / 8 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
          velDiffSqNorm v_k v_k1 x := by
  intro φTilde vTilde μTilde
  have he := totalEnergy_sub_eq (hd := hd) hΩ ρPos ρNeg We Cn Fr
    (v_k := v_k) (v_k1 := v_k1) hφk hφk1
  have hch := cahnHilliard_tested_muTilde hδt hsol
  have hcp := chemPot_tested_phiDiff hΩ hsol hφk hφk1
  have hadv := advection_estimate hΩ hCn hWe hδt hsol hφk hφk1 hμk hμk1 hvk hvk1
    dφ hdφ_val hdφ_bdd hμ_grav
  dsimp only at hadv
  exact real_energy_law_comb hWe hCn he hch hcp hadv

/-- Conditional polynomial time-step energy stability (repaired with `Lv ^ 2` and
`|alpha ρPos ρNeg|`): if `δt ^ 2` times the repaired stability denominator does not exceed the
total viscous and chemical-potential dissipation rate, then total energy is non-increasing. -/
theorem energy_stability_poly {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt Lφ Lv Pmax : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hδt : 0 < δt) (hWe : 0 < We) (hCn : 0 < Cn)
    (hLφ : 0 ≤ Lφ) (hLv : 0 ≤ Lv) (hPmax_nn : 0 ≤ Pmax)
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hμk : IsBoundedW1p μ_k) (hμk1 : IsBoundedW1p μ_k1)
    (hvk : ∀ i : Fin d, IsBoundedW1p (v_k i : W1p volume Ω 2))
    (hvk1 : ∀ i : Fin d, IsBoundedW1p (v_k1 i : W1p volume Ω 2))
    (dφ : Fin d → W1p volume Ω 2)
    (hdφ_val : ∀ i : Fin d, W1p.value (dφ i) = w1pPartialDerivL i (timeAvg φ_k φ_k1))
    (hdφ_bdd : ∀ i : Fin d, IsBoundedW1p (dφ i))
    (hμ_grav : l2Inner Ω (fun _ ↦ 1) (w1pPartialDerivL ⟨1, hd⟩ (timeAvg μ_k μ_k1)) = 0)
    (hφ_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k1 x - W1p.value φ_k x| ≤ Lφ * δt)
    (hv_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      velDiffSqNorm v_k v_k1 x ≤ (Lv * δt) ^ 2)
    (hPmax : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 / 24 : ℝ) * |freeEnergyThirdDeriv (W1p.value (timeAvg φ_k φ_k1) x)| ≤ Pmax)
    (hstep :
      δt ^ 2 * (((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * Lφ ^ 3 * Pmax) /
          (We * Cn) +
        (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * |alpha ρPos ρNeg| *
          Lφ * Lv ^ 2 / 8) ≤
      (1 / Re) * viscousDissipation ηPos ηNeg (timeAvg φ_k φ_k1) (timeAvg v_k v_k1) +
        (1 / (Pe * Cn ^ 2 * We)) * chemPotDissipation (timeAvg μ_k μ_k1)) :
    totalEnergy hd ρPos ρNeg We Cn Fr v_k1 φ_k1 ≤ totalEnergy hd ρPos ρNeg We Cn Fr v_k φ_k := by
  have hlaw := energy_law_quartic hΩ (ne_of_gt hCn) (ne_of_gt hWe) (ne_of_gt hδt) hsol
    hφk hφk1 hμk hμk1 hvk hvk1 dφ hdφ_val hdφ_bdd hμ_grav
  dsimp only at hlaw
  have hψ3 : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      (1 / 24 : ℝ) * |iteratedDeriv 3 freeEnergy (W1p.value (timeAvg φ_k φ_k1) x)| ≤ Pmax := by
    filter_upwards [hPmax] with x hx; rwa [iteratedDeriv_three_freeEnergy]
  have hr1 :
      (1 / 24 : ℝ) * |l2Inner Ω (fun x ↦ freeEnergyThirdDeriv (W1p.value (timeAvg φ_k φ_k1) x))
          (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3)| ≤
        (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * Lφ ^ 3 * Pmax * δt ^ 3 := by
    simpa only [iteratedDeriv_three_freeEnergy] using
      correction_estimate hΩ (le_of_lt hδt) hLφ hPmax_nn hφ_lip hψ3
        (integrable_thirdDeriv_cube_loc hΩ hφk hφk1)
  have hr2 := temporal_correction_estimate_abs (ρPos := ρPos) (ρNeg := ρNeg)
    hΩ (le_of_lt hδt) hLφ hLv hφk hφk1 hφ_lip hv_lip
  exact real_energy_stab_poly hδt hWe hCn hlaw hr1 hr2 hstep

/-- Conditional square-root time-step energy stability (repaired with `Lv ^ 2` and
`|alpha ρPos ρNeg|`): if `δt ≤ √(numer / denom)` with `0 < denom`, then total energy is
non-increasing. -/
theorem energy_stability_sqrt {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt Lφ Lv Pmax : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hδt : 0 < δt) (hWe : 0 < We) (hCn : 0 < Cn)
    (hLφ : 0 ≤ Lφ) (hLv : 0 ≤ Lv) (hPmax_nn : 0 ≤ Pmax)
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hμk : IsBoundedW1p μ_k) (hμk1 : IsBoundedW1p μ_k1)
    (hvk : ∀ i : Fin d, IsBoundedW1p (v_k i : W1p volume Ω 2))
    (hvk1 : ∀ i : Fin d, IsBoundedW1p (v_k1 i : W1p volume Ω 2))
    (dφ : Fin d → W1p volume Ω 2)
    (hdφ_val : ∀ i : Fin d, W1p.value (dφ i) = w1pPartialDerivL i (timeAvg φ_k φ_k1))
    (hdφ_bdd : ∀ i : Fin d, IsBoundedW1p (dφ i))
    (hμ_grav : l2Inner Ω (fun _ ↦ 1) (w1pPartialDerivL ⟨1, hd⟩ (timeAvg μ_k μ_k1)) = 0)
    (hφ_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k1 x - W1p.value φ_k x| ≤ Lφ * δt)
    (hv_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      velDiffSqNorm v_k v_k1 x ≤ (Lv * δt) ^ 2)
    (hPmax : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 / 24 : ℝ) * |freeEnergyThirdDeriv (W1p.value (timeAvg φ_k φ_k1) x)| ≤ Pmax)
    (hden :
      0 < ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * Lφ ^ 3 * Pmax) / (We * Cn) +
        (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * |alpha ρPos ρNeg| *
          Lφ * Lv ^ 2 / 8)
    (hstep :
      δt ≤ Real.sqrt
        (((1 / Re) * viscousDissipation ηPos ηNeg (timeAvg φ_k φ_k1) (timeAvg v_k v_k1) +
            (1 / (Pe * Cn ^ 2 * We)) * chemPotDissipation (timeAvg μ_k μ_k1)) /
          (((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * Lφ ^ 3 * Pmax) / (We * Cn) +
            (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * |alpha ρPos ρNeg| *
              Lφ * Lv ^ 2 / 8))) :
    totalEnergy hd ρPos ρNeg We Cn Fr v_k1 φ_k1 ≤ totalEnergy hd ρPos ρNeg We Cn Fr v_k φ_k :=
  energy_stability_poly hΩ hδt hWe hCn hLφ hLv hPmax_nn hsol hφk hφk1 hμk hμk1 hvk hvk1
    dφ hdφ_val hdφ_bdd hμ_grav hφ_lip hv_lip hPmax
    (real_sq_mul_le_of_le_sqrt hδt hden hstep)

/-- Quartic specialization of `energy_stability_sqrt` with `Pmax = (1 / 4) * M` when
`|φ^k|, |φ^{k+1}| ≤ M` almost everywhere on `Ω`. -/
theorem energy_stability_quartic_sqrt {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt Lφ Lv M : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hδt : 0 < δt) (hWe : 0 < We) (hCn : 0 < Cn)
    (hLφ : 0 ≤ Lφ) (hLv : 0 ≤ Lv) (hM : 0 ≤ M)
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k x| ≤ M)
    (hφk1_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k1 x| ≤ M)
    (hμk : IsBoundedW1p μ_k) (hμk1 : IsBoundedW1p μ_k1)
    (hvk : ∀ i : Fin d, IsBoundedW1p (v_k i : W1p volume Ω 2))
    (hvk1 : ∀ i : Fin d, IsBoundedW1p (v_k1 i : W1p volume Ω 2))
    (dφ : Fin d → W1p volume Ω 2)
    (hdφ_val : ∀ i : Fin d, W1p.value (dφ i) = w1pPartialDerivL i (timeAvg φ_k φ_k1))
    (hdφ_bdd : ∀ i : Fin d, IsBoundedW1p (dφ i))
    (hμ_grav : l2Inner Ω (fun _ ↦ 1) (w1pPartialDerivL ⟨1, hd⟩ (timeAvg μ_k μ_k1)) = 0)
    (hφ_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k1 x - W1p.value φ_k x| ≤ Lφ * δt)
    (hv_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      velDiffSqNorm v_k v_k1 x ≤ (Lv * δt) ^ 2)
    (hden :
      0 < ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * Lφ ^ 3 *
            ((1 / 4 : ℝ) * M)) / (We * Cn) +
        (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * |alpha ρPos ρNeg| *
          Lφ * Lv ^ 2 / 8)
    (hstep :
      δt ≤ Real.sqrt
        (((1 / Re) * viscousDissipation ηPos ηNeg (timeAvg φ_k φ_k1) (timeAvg v_k v_k1) +
            (1 / (Pe * Cn ^ 2 * We)) * chemPotDissipation (timeAvg μ_k μ_k1)) /
          (((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * Lφ ^ 3 *
              ((1 / 4 : ℝ) * M)) / (We * Cn) +
            (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * |alpha ρPos ρNeg| *
              Lφ * Lv ^ 2 / 8))) :
    totalEnergy hd ρPos ρNeg We Cn Fr v_k1 φ_k1 ≤ totalEnergy hd ρPos ρNeg We Cn Fr v_k φ_k := by
  have mkBdd : ∀ {φ : W1p volume Ω 2},
      (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value φ x| ≤ M) → IsBoundedW1p φ := fun hbd ↦ by
    rw [isBoundedW1p_iff]
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) M ?_
    filter_upwards [hbd] with x hx; simpa [Real.norm_eq_abs] using hx
  have hPmax : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      (1 / 24 : ℝ) * |freeEnergyThirdDeriv (W1p.value (timeAvg φ_k φ_k1) x)| ≤ (1 / 4 : ℝ) * M := by
    have havg : W1p.value (timeAvg φ_k φ_k1) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ (W1p.value φ_k x + W1p.value φ_k1 x) / 2 := by
      rw [timeAvg_def]
      filter_upwards [W1p.value_smul_ae (1 / 2 : ℝ) (φ_k + φ_k1), W1p.value_add_ae φ_k φ_k1]
        with x hs ha
      rw [hs, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply]; ring
    filter_upwards [havg, hφk_bound, hφk1_bound] with x hx hbk hbk1
    rw [hx, freeEnergyThirdDeriv_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hmid : |(W1p.value φ_k x + W1p.value φ_k1 x) / 2| ≤ M := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (W1p.value φ_k x) (W1p.value φ_k1 x)]
    linarith
  exact energy_stability_sqrt hΩ hδt hWe hCn hLφ hLv (by positivity) hsol
    (mkBdd hφk_bound) (mkBdd hφk1_bound) hμk hμk1 hvk hvk1 dφ hdφ_val hdφ_bdd hμ_grav
    hφ_lip hv_lip hPmax hden hstep

end Papers.arxiv_2009_06628
