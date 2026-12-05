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

public import Papers.arxiv_2009_06628.SobolevCalculus

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pullback Realizability, Mass Conservation, and Weak Continuity

Establishes the realizability, mass-conservation, and continuity identities for the
Crank--Nicolson Cahn--Hilliard Navier--Stokes scheme under standard Lean axioms:

* Realizability bounds and strict positivity of density and viscosity under the saturation
  pullback `pullbackPhi` (`rmk:phi_pullback`).
* Global mass conservation (`prop:mass_conservation`).
* Weak continuity (`eqn:cont_consv_var_semi_disc`), its `‖ṽ‖²`-tested cancellation identity,
  the convective divergence-form variational continuity equation, and the Remark `rem:consv_add`
  divergence-form vanishing identity (`eqn:consv_added`).
-/

public section

noncomputable section

namespace Papers.arxiv_2009_06628

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ENNReal

/-! ### Private `MemLp`, `l2Inner`, and plain-function integral helpers -/

private lemma memLp_two_mul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ f x * g x) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  hf.mul (r := 2) hg

private lemma memLp_top_mul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ f x * g x) ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  hf.mul (r := ∞) hg

private lemma integrable_mul2 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ f x * g x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  hf.integrable_mul hg

private lemma integrable_mul3 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hh : MemLp h 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ f x * g x * h x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  integrable_mul2 (memLp_two_mul hf hg) hh

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finsetSum s hs_int
    have hcongr :
        (∫ x, ∑ i ∈ insert a s, f i x ∂μ) = ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ Finset.sum_insert ha)
    rw [hcongr, integral_add ha_int hsum_int, ih hs_int, Finset.sum_insert ha]

private lemma l2Inner_congr_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : f₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f₂) :
    l2Inner Ω f₁ g = l2Inner Ω f₂ g := by
  rw [l2Inner_def, l2Inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private lemma l2Inner_congr_right {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : g₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₂) :
    l2Inner Ω f g₁ = l2Inner Ω f g₂ := by
  rw [l2Inner_def, l2Inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private lemma l2Inner_zero_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2Inner Ω (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) g = 0 := by
  rw [l2Inner_def]
  have h0 :
      (fun x ↦ (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x * g x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae h0, integral_zero]

private lemma real_ibp_cancel {a b c d : ℝ} (h1 : a + b = -c) (h2 : d = a + c) : -d = b := by
  linarith

private lemma real_ibp_neg_left {a b c d : ℝ} (h1 : a + b = -c) (h2 : d = c + b) : d = -a := by
  linarith

private lemma real_weak_cont_comb {c a b d e a' b' d' : ℝ}
    (hch : c * (a - b + d) = c * 0) (he : e = 0)
    (ha : c * a = a') (hb : c * b + e = b') (hd : c * d = -d') :
    a' - b' - d' = 0 := by
  linarith

private lemma real_scaled_sub_sub {c a b d a' b' d' : ℝ}
    (h : c * (a - b - d) = c * 0) (ha : c * a = a') (hb : c * b = b') (hd : c * d = d') :
    a' - b' - d' = 0 := by
  linarith

private lemma real_div_form_comb {a b c d a' b' d' : ℝ}
    (h : a - b - c * d = 0) (ha : a = a') (hb : -b = b') (hd : -d = d') :
    a' + b' + c * d' = 0 := by
  calc a' + b' + c * d' = a - b - c * d := by rw [← ha, ← hb, ← hd]; ring
    _ = 0 := h

private lemma l2Inner_density_diff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg δt : ℝ) (fq fφ₀ fφ₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    alpha ρPos ρNeg * l2Inner Ω fq (fun x ↦ (fφ₁ x - fφ₀ x) / δt) =
      l2Inner Ω fq
        (fun x ↦ (density ρPos ρNeg (fφ₁ x) - density ρPos ρNeg (fφ₀ x)) / δt) := by
  rw [l2Inner_def, l2Inner_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [density_sub]; ring)

private lemma l2Inner_affine_density {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg : ℝ) {dq fv fφ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfφ : MemLp fφ ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hfv : MemLp fv 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdq : MemLp dq 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    alpha ρPos ρNeg * l2Inner Ω dq (fun x ↦ fv x * fφ x) +
        beta ρPos ρNeg * l2Inner Ω dq fv =
      l2Inner Ω dq (fun x ↦ density ρPos ρNeg (fφ x) * fv x) := by
  rw [l2Inner_def, l2Inner_def, l2Inner_def, ← integral_const_mul, ← integral_const_mul]
  have ha :
      Integrable (fun x ↦ alpha ρPos ρNeg * (dq x * (fv x * fφ x)))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((integrable_mul3 hfφ hfv hdq).const_mul (alpha ρPos ρNeg)).congr
      (Eventually.of_forall fun _ ↦ by ring)
  have hb :
      Integrable (fun x ↦ beta ρPos ρNeg * (dq x * fv x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (integrable_mul2 hdq hfv).const_mul (beta ρPos ρNeg)
  rw [← integral_add ha hb]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [density_def]; ring)

private lemma l2Inner_thermo_scale {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg Pe Cn : ℝ) (dq dμ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (alpha ρPos ρNeg * (1 / (Pe * Cn))) * l2Inner Ω dq dμ =
      (-(1 / Pe)) * l2Inner Ω dq (fun x ↦ thermoCoeff ρPos ρNeg Cn * dμ x) := by
  rw [l2Inner_def, l2Inner_def, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    rw [thermoCoeff_eq_neg_alpha_div]; ring)

private lemma scaled_velSq_time_kernel {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {δt : ℝ} (hδt : δt ≠ 0)
    {nv dρ : EuclideanSpace ℝ (Fin d) → ℝ} {v : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdρ : MemLp dρ ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv : ∀ i : Fin d, MemLp (v i) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hnv : nv =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d, (v i x) ^ 2) :
    (δt / 2 : ℝ) * l2Inner Ω nv (fun x ↦ dρ x / δt) =
      (1 / 2 : ℝ) * ∑ i : Fin d, l2Inner Ω (fun x ↦ dρ x * v i x) (v i) := by
  rw [l2Inner_def, ← integral_const_mul]
  have hcongr :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (δt / 2 : ℝ) * (nv x * (dρ x / δt))) =
        (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ i : Fin d, (dρ x * v i x) * v i x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hnv] with x hx
    rw [hx, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  rw [hcongr, integral_finset_sum_fun]
  · simp only [l2Inner_def]
  · intro i _
    exact integrable_mul3 hdρ (hv i) (hv i)

private lemma scaled_velSq_grad_kernel {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {c₁ c₂ : ℝ} (hc : 2 * c₁ = c₂)
    {dnv g : EuclideanSpace ℝ (Fin d) → ℝ}
    {v dv : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv : ∀ i : Fin d, MemLp (v i) ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdv : ∀ i : Fin d, MemLp (dv i) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdnv : dnv =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ 2 * ∑ i : Fin d, v i x * dv i x) :
    c₁ * l2Inner Ω dnv g =
      c₂ * ∑ i : Fin d, l2Inner Ω (v i) (fun x ↦ g x * dv i x) := by
  rw [l2Inner_def, ← integral_const_mul]
  have hcongr :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), c₁ * (dnv x * g x)) =
        c₂ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ i : Fin d, v i x * (g x * dv i x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hdnv] with x hx
    rw [hx, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hc]; ring
  rw [hcongr, integral_finset_sum_fun]
  · simp only [l2Inner_def]
  · intro i _
    exact (integrable_mul3 (hv i) hg (hdv i)).congr (Eventually.of_forall fun _ ↦ by ring)

private lemma ibp_mul_kernel {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {fu fw fg du dw dg duw dgw fgw : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfu : MemLp fu ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hfw : MemLp fw ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hfg2 : MemLp fg 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hfw2 : MemLp fw 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdu2 : MemLp du 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdw2 : MemLp dw 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdg2 : MemLp dg 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hibp : l2Inner Ω fu dgw = -l2Inner Ω du fgw)
    (hfgw : fgw =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ fg x * fw x)
    (hdgw : dgw =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ fg x * dw x + fw x * dg x)
    (hduw : duw =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ fu x * dw x + fw x * du x) :
    -l2Inner Ω duw fg = l2Inner Ω (fun x ↦ dg x * fu x) fw := by
  have hint1 := integrable_mul3 hfu hfg2 hdw2
  have hint2 := integrable_mul3 hfu hfw2 hdg2
  have hint3 := integrable_mul3 hfw hfg2 hdu2
  have hlhs :
      l2Inner Ω fu dgw =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fu x * fg x * dw x) +
        l2Inner Ω (fun x ↦ dg x * fu x) fw := by
    rw [l2Inner_def, l2Inner_def]
    have hcongr :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fu x * dgw x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (fu x * fg x * dw x + fu x * fw x * dg x) := by
      refine integral_congr_ae ?_
      filter_upwards [hdgw] with x hx; rw [hx]; ring
    rw [hcongr, integral_add hint1 hint2]
    exact congrArg (_ + ·) (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
  have hrhs :
      l2Inner Ω du fgw =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fw x * fg x * du x := by
    rw [l2Inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfgw] with x hx; rw [hx]; ring
  have huw :
      l2Inner Ω duw fg =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fu x * fg x * dw x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fw x * fg x * du x := by
    rw [l2Inner_def]
    have hcongr :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), duw x * fg x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (fu x * fg x * dw x + fw x * fg x * du x) := by
      refine integral_congr_ae ?_
      filter_upwards [hduw] with x hx; rw [hx]; ring
    rw [hcongr, integral_add hint1 hint3]
  rw [hlhs, hrhs] at hibp
  exact real_ibp_cancel hibp huw

private lemma ibp_density_conv_kernel {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg : ℝ)
    {fq fv fφ dq dv dφ fqρ dqρ dρv : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : MemLp (fun x ↦ density ρPos ρNeg (fφ x)) ∞
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hfv : MemLp fv ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hfv2 : MemLp fv 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hfq2 : MemLp fq 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdq2 : MemLp dq 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdv2 : MemLp dv 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdφ2 : MemLp dφ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hibp : l2Inner Ω fv dqρ = -l2Inner Ω dv fqρ)
    (hfqρ : fqρ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ density ρPos ρNeg (fφ x) * fq x)
    (hdqρ : dqρ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ density ρPos ρNeg (fφ x) * dq x + alpha ρPos ρNeg * fq x * dφ x)
    (hdρv : dρv =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ density ρPos ρNeg (fφ x) * dv x + alpha ρPos ρNeg * fv x * dφ x) :
    l2Inner Ω dρv fq = -l2Inner Ω dq (fun x ↦ density ρPos ρNeg (fφ x) * fv x) := by
  have hintA := integrable_mul3 hρ hfv2 hdq2
  have hintB := (integrable_mul3 hfv hfq2 hdφ2).const_mul (alpha ρPos ρNeg)
  have hintC := integrable_mul3 hρ hfq2 hdv2
  have h1 :
      l2Inner Ω fv dqρ =
        l2Inner Ω dq (fun x ↦ density ρPos ρNeg (fφ x) * fv x) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            alpha ρPos ρNeg * (fv x * fq x * dφ x) := by
    rw [l2Inner_def, l2Inner_def]
    have hcongr :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fv x * dqρ x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (density ρPos ρNeg (fφ x) * fv x * dq x +
              alpha ρPos ρNeg * (fv x * fq x * dφ x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hdqρ] with x hx; rw [hx]; ring
    rw [hcongr, integral_add hintA hintB]
    exact congrArg (· + _) (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
  have h2 :
      l2Inner Ω dv fqρ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          density ρPos ρNeg (fφ x) * fq x * dv x := by
    rw [l2Inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfqρ] with x hx; rw [hx]; ring
  have h3 :
      l2Inner Ω dρv fq =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          density ρPos ρNeg (fφ x) * fq x * dv x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          alpha ρPos ρNeg * (fv x * fq x * dφ x) := by
    rw [l2Inner_def]
    have hcongr :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), dρv x * fq x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (density ρPos ρNeg (fφ x) * fq x * dv x +
              alpha ρPos ρNeg * (fv x * fq x * dφ x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hdρv] with x hx; rw [hx]; ring
    rw [hcongr, integral_add hintC hintB]
  rw [h1, h2] at hibp
  exact real_ibp_neg_left hibp h3

/-! ### Private `W1p` boundedness and product helpers -/

private lemma isBoundedW1p_timeAvg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : W1p volume Ω 2} (hu : IsBoundedW1p u) (hv : IsBoundedW1p v) :
    IsBoundedW1p (timeAvg u v) := by
  rw [isBoundedW1p_iff] at hu hv ⊢
  have hval :
      W1p.value (timeAvg u v) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ (1 / 2 : ℝ) • (W1p.value u x + W1p.value v x) := by
    rw [timeAvg_def]
    filter_upwards [W1p.value_smul_ae (1 / 2 : ℝ) (u + v), W1p.value_add_ae u v] with x hs ha
    rw [hs, Pi.smul_apply, ha, Pi.add_apply]
  exact ((hu.add hv).const_smul (1 / 2 : ℝ)).ae_eq hval.symm

private lemma isBoundedW1p_timeAvg_vec {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v_k v_k1 : SobolevH10Vec Ω}
    (hvk : ∀ i : Fin d, IsBoundedW1p (v_k i : W1p volume Ω 2))
    (hvk1 : ∀ i : Fin d, IsBoundedW1p (v_k1 i : W1p volume Ω 2)) (i : Fin d) :
    IsBoundedW1p ((timeAvg v_k v_k1) i : W1p volume Ω 2) := by
  have hcomp :
      ((timeAvg v_k v_k1) i : W1p volume Ω 2) =
        timeAvg (v_k i : W1p volume Ω 2) (v_k1 i : W1p volume Ω 2) := by
    rw [timeAvg_def, timeAvg_def]; rfl
  rw [hcomp]
  exact isBoundedW1p_timeAvg (hvk i) (hvk1 i)

private lemma memLp_top_density {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg : ℝ) {φ : W1p volume Ω 2} (hφ : IsBoundedW1p φ) :
    MemLp (fun x ↦ density ρPos ρNeg (W1p.value φ x)) ∞
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have h1 :
      MemLp (fun x ↦ alpha ρPos ρNeg * W1p.value φ x + beta ρPos ρNeg) ∞
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (((isBoundedW1p_iff φ).mp hφ).const_mul (alpha ρPos ρNeg)).add (memLp_top_const _)
  exact h1.ae_eq (Eventually.of_forall fun _ ↦ (density_def _ _ _).symm)

private lemma exists_w1p_density_mul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg : ℝ) {φ u : W1p volume Ω 2} (hφ : IsBoundedW1p φ) (hu : IsBoundedW1p u) :
    ∃ w : W1p volume Ω 2,
      (W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ density ρPos ρNeg (W1p.value φ x) * W1p.value u x) ∧
      ∀ j : Fin d,
        w1pPartialDerivL j w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ density ρPos ρNeg (W1p.value φ x) * w1pPartialDerivL j u x +
            alpha ρPos ρNeg * W1p.value u x * w1pPartialDerivL j φ x := by
  obtain ⟨φu, hφu_val, hφu_grad⟩ := exists_w1p_mul hφ hu
  let a := alpha ρPos ρNeg
  let b := beta ρPos ρNeg
  refine ⟨a • φu + b • u, ?_, fun j ↦ ?_⟩
  · filter_upwards [W1p.value_add_ae (a • φu) (b • u),
      W1p.value_smul_ae a φu, W1p.value_smul_ae b u, hφu_val]
      with x hadd hs1 hs2 hmul
    simp only [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, smul_eq_mul, hmul,
      density_def, a, b]
    ring
  · rw [map_add, map_smul, map_smul]
    let g1 := w1pPartialDerivL j φu
    let g2 := w1pPartialDerivL j u
    filter_upwards [Lp.coeFn_add (a • g1) (b • g2),
      Lp.coeFn_smul a g1, Lp.coeFn_smul b g2, hφu_grad j] with x hadd hs1 hs2 hmul
    simp only [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, smul_eq_mul, hmul,
      density_def, a, b, g1, g2]
    ring

private lemma w1p0_mul_ibp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {g : W1p volume Ω 2} {u w : W1p0 volume Ω 2} (j : Fin d)
    (hg : IsBoundedW1p g) (hu : IsBoundedW1p (u : W1p volume Ω 2))
    (hw : IsBoundedW1p (w : W1p volume Ω 2)) {uw : W1p volume Ω 2}
    (huw_grad :
      w1pPartialDerivL j uw =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ W1p.value (u : W1p volume Ω 2) x * w1pPartialDerivL j (w : W1p volume Ω 2) x +
          W1p.value (w : W1p volume Ω 2) x * w1pPartialDerivL j (u : W1p volume Ω 2) x) :
    -l2Inner Ω (w1pPartialDerivL j uw) (W1p.value g) =
      l2Inner Ω (fun x ↦ w1pPartialDerivL j g x * W1p.value (u : W1p volume Ω 2) x)
        (W1p.value (w : W1p volume Ω 2)) := by
  obtain ⟨gw, hgw_val, hgw_grad⟩ := exists_w1p_mul hg hw
  exact ibp_mul_kernel ((isBoundedW1p_iff _).mp hu) ((isBoundedW1p_iff _).mp hw)
    (Lp.memLp (W1p.value g)) (Lp.memLp (W1p.value (w : W1p volume Ω 2)))
    (Lp.memLp (w1pPartialDerivL j (u : W1p volume Ω 2)))
    (Lp.memLp (w1pPartialDerivL j (w : W1p volume Ω 2)))
    (Lp.memLp (w1pPartialDerivL j g))
    (w1p0_ibp (u := u) (f := gw) j) hgw_val (hgw_grad j) huw_grad

/-! ### 1. Pullback realizability -/

private lemma affine_bounds_of_mem_Icc {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    min 1 (b / a) ≤ ((a - b) / (2 * a)) * x + (a + b) / (2 * a) ∧
      ((a - b) / (2 * a)) * x + (a + b) / (2 * a) ≤ max 1 (b / a) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hconv :
      ((a - b) / (2 * a)) * x + (a + b) / (2 * a) =
        ((1 + x) / 2) * 1 + ((1 - x) / 2) * (b / a) := by
    field_simp; ring
  rw [hconv]
  have ht1 : 0 ≤ (1 + x) / 2 := by linarith [hx.1]
  have ht2 : 0 ≤ (1 - x) / 2 := by linarith [hx.2]
  exact ⟨by
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (b / a)) ht1
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (b / a)) ht2
      linarith,
    by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (b / a)) ht1
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (b / a)) ht2
      linarith⟩

/-- The saturation pullback `pullbackPhi φ` always lies in `[-1, 1]`. -/
theorem pullbackPhi_mem_Icc (φ : ℝ) : pullbackPhi φ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [pullbackPhi_eq_clamp, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Mixture density evaluated at `pullbackPhi φ` stays between the two phase density ratios `1`
and `ρ_- / ρ_+`. -/
theorem density_pullbackPhi_bounds {ρPos ρNeg : ℝ} (hpos : 0 < ρPos) (φ : ℝ) :
    min 1 (ρNeg / ρPos) ≤ density ρPos ρNeg (pullbackPhi φ) ∧
      density ρPos ρNeg (pullbackPhi φ) ≤ max 1 (ρNeg / ρPos) := by
  rw [density_def, alpha_def, beta_def]
  exact affine_bounds_of_mem_Icc hpos (pullbackPhi_mem_Icc φ)

/-- Mixture density evaluated at `pullbackPhi φ` is strictly positive whenever both bulk phase
densities are positive. -/
theorem density_pullbackPhi_pos {ρPos ρNeg : ℝ} (hpos : 0 < ρPos) (hneg : 0 < ρNeg) (φ : ℝ) :
    0 < density ρPos ρNeg (pullbackPhi φ) :=
  lt_of_lt_of_le (lt_min one_pos (div_pos hneg hpos)) (density_pullbackPhi_bounds hpos φ).1

/-- Mixture viscosity evaluated at `pullbackPhi φ` stays between the two phase viscosity ratios `1`
and `η_- / η_+`. -/
theorem viscosity_pullbackPhi_bounds {ηPos ηNeg : ℝ} (hpos : 0 < ηPos) (φ : ℝ) :
    min 1 (ηNeg / ηPos) ≤ viscosity ηPos ηNeg (pullbackPhi φ) ∧
      viscosity ηPos ηNeg (pullbackPhi φ) ≤ max 1 (ηNeg / ηPos) := by
  rw [viscosity_def, gamma_def, xi_def]
  exact affine_bounds_of_mem_Icc hpos (pullbackPhi_mem_Icc φ)

/-- Mixture viscosity evaluated at `pullbackPhi φ` is strictly positive whenever both bulk phase
viscosities are positive. -/
theorem viscosity_pullbackPhi_pos {ηPos ηNeg : ℝ} (hpos : 0 < ηPos) (hneg : 0 < ηNeg) (φ : ℝ) :
    0 < viscosity ηPos ηNeg (pullbackPhi φ) :=
  lt_of_lt_of_le (lt_min one_pos (div_pos hneg hpos)) (viscosity_pullbackPhi_bounds hpos φ).1

/-! ### 2. Global mass conservation -/

/-- Global mass conservation: testing the semi-discrete Cahn--Hilliard equation with the constant
function `1 ∈ H¹(Ω)` gives `∫_Ω φ^{k+1} = ∫_Ω φ^k`. -/
theorem mass_conservation {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hδt : δt ≠ 0)
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value φ_k1 x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value φ_k x := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := hΩ.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  have hch := hsol.cahnHilliard (constW1p hfin 1)
  have hgrad0 : ∀ i : Fin d, w1pPartialDerivL i (constW1p hfin 1) = 0 :=
    fun i ↦ w1pPartialDerivL_constW1p hfin i 1
  simp only [hgrad0, l2Inner_zero_left, Finset.sum_const_zero, sub_zero, mul_zero, add_zero] at hch
  have h1 :
      l2Inner Ω (W1p.value (constW1p hfin 1))
          (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) / δt) =
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value φ_k1 x) -
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value φ_k x) / δt := by
    rw [l2Inner_congr_left (value_constW1p_ae hfin 1), l2Inner_def]
    have hcongr :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (1 : ℝ) * ((W1p.value φ_k1 x - W1p.value φ_k x) / δt)) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (W1p.value φ_k1 x - W1p.value φ_k x) / δt :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ one_mul _)
    rw [hcongr, integral_div,
      integral_sub ((Lp.memLp (W1p.value φ_k1)).integrable one_le_two)
        ((Lp.memLp (W1p.value φ_k)).integrable one_le_two)]
  rw [h1, div_eq_zero_iff] at hch
  exact sub_eq_zero.mp (hch.resolve_right hδt)

/-! ### 3. Weak continuity and divergence-form identities -/

/-- Weak continuity equation derived from the semi-discrete Cahn--Hilliard equation, affine density
relation `ρ(φ) = α φ + β`, thermodynamic consistency flux `J̃`, and velocity solenoidality. -/
theorem weak_continuity {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (q : W1p volume Ω 2) :
    let φTilde := timeAvg φ_k φ_k1
    let vTilde := timeAvg v_k v_k1
    let μTilde := timeAvg μ_k μ_k1
    l2Inner Ω (W1p.value q)
        (fun x ↦ (density ρPos ρNeg (W1p.value φ_k1 x) -
          density ρPos ρNeg (W1p.value φ_k x)) / δt) -
      (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i q)
          (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
            W1p.value (vTilde i : W1p volume Ω 2) x)) -
      (1 / Pe) * (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i q) (thermoFlux ρPos ρNeg Cn μTilde i)) = 0 := by
  intro φTilde vTilde μTilde
  have hch := congrArg (alpha ρPos ρNeg * ·) (hsol.cahnHilliard q)
  have hdiv : sobolevDivH10L vTilde = 0 :=
    sobolevDivH10L_timeAvg_eq_zero hsol.solenoidal_k hsol.solenoidal_k1
  have hβ_zero :
      beta ρPos ρNeg *
        (∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i q) (W1p.value (vTilde i : W1p volume Ω 2))) =
        0 := by
    have hcomm :
        ∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i q) (W1p.value (vTilde i : W1p volume Ω 2)) =
          ∑ i : Fin d, l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2)) (w1pPartialDerivL i q) :=
      Finset.sum_congr rfl fun i _ ↦ l2Inner_comm Ω _ _
    rw [hcomm, sobolevH10Vec_div_zero_ibp hdiv q, mul_zero]
  have hφTilde_top := (isBoundedW1p_iff φTilde).mp (isBoundedW1p_timeAvg hφk hφk1)
  have ht1 := l2Inner_density_diff (Ω := Ω) ρPos ρNeg δt (W1p.value q)
    (W1p.value φ_k) (W1p.value φ_k1)
  have ht2 :
      alpha ρPos ρNeg * (∑ i : Fin d,
          l2Inner Ω (w1pPartialDerivL i q)
            (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x * W1p.value φTilde x)) +
        beta ρPos ρNeg * (∑ i : Fin d,
          l2Inner Ω (w1pPartialDerivL i q) (W1p.value (vTilde i : W1p volume Ω 2))) =
        ∑ i : Fin d,
          l2Inner Ω (w1pPartialDerivL i q)
            (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
              W1p.value (vTilde i : W1p volume Ω 2) x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      l2Inner_affine_density ρPos ρNeg hφTilde_top
        (Lp.memLp (W1p.value (vTilde i : W1p volume Ω 2)))
        (Lp.memLp (w1pPartialDerivL i q))
  have ht3 :
      alpha ρPos ρNeg * ((1 / (Pe * Cn)) *
          (∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i q) (w1pPartialDerivL i μTilde))) =
        -((1 / Pe) * (∑ i : Fin d,
          l2Inner Ω (w1pPartialDerivL i q) (thermoFlux ρPos ρNeg Cn μTilde i))) := by
    rw [← neg_mul, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htf :
        thermoFlux ρPos ρNeg Cn μTilde i =
          fun x ↦ thermoCoeff ρPos ρNeg Cn * w1pPartialDerivL i μTilde x :=
      funext (thermoFlux_def ρPos ρNeg Cn μTilde i)
    rw [htf]
    exact l2Inner_thermo_scale ρPos ρNeg Pe Cn (w1pPartialDerivL i q) (w1pPartialDerivL i μTilde)
  exact real_weak_cont_comb hch hβ_zero ht1 ht2 ht3

/-- Testing `weak_continuity` with `q = ‖ṽ‖² ∈ H¹(Ω)` produces the continuity cancellation
identity directly without requiring `H²` regularity on `μ̃`. -/
theorem continuity_tested_velSqNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hδt : δt ≠ 0)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hvk : ∀ i : Fin d, IsBoundedW1p (v_k i : W1p volume Ω 2))
    (hvk1 : ∀ i : Fin d, IsBoundedW1p (v_k1 i : W1p volume Ω 2)) :
    let φTilde := timeAvg φ_k φ_k1
    let vTilde := timeAvg v_k v_k1
    let μTilde := timeAvg μ_k μ_k1
    (1 / 2 : ℝ) * (∑ i : Fin d,
        l2Inner Ω
          (fun x ↦ (density ρPos ρNeg (W1p.value φ_k1 x) -
              density ρPos ρNeg (W1p.value φ_k x)) *
            W1p.value (vTilde i : W1p volume Ω 2) x)
          (W1p.value (vTilde i : W1p volume Ω 2))) -
      δt * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
            W1p.value (vTilde j : W1p volume Ω 2) x *
            w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)) -
      (δt / Pe) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2))
          (fun x ↦ thermoFlux ρPos ρNeg Cn μTilde j x *
            w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)) = 0 := by
  intro φTilde vTilde μTilde
  have hvTilde : ∀ i : Fin d, IsBoundedW1p (vTilde i : W1p volume Ω 2) :=
    isBoundedW1p_timeAvg_vec hvk hvk1
  obtain ⟨nv, hnv_val, hnv_grad⟩ := exists_w1p_velSqNorm hvTilde
  have hwc := congrArg ((δt / 2 : ℝ) * ·) (weak_continuity hsol hφk hφk1 nv)
  have hρdiff_top :
      MemLp (fun x ↦ density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) ∞
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_top_density ρPos ρNeg hφk1).sub (memLp_top_density ρPos ρNeg hφk)
  have hρTilde_top := memLp_top_density ρPos ρNeg (isBoundedW1p_timeAvg hφk hφk1)
  have ht1 :
      (δt / 2 : ℝ) * l2Inner Ω (W1p.value nv)
          (fun x ↦ (density ρPos ρNeg (W1p.value φ_k1 x) -
            density ρPos ρNeg (W1p.value φ_k x)) / δt) =
        (1 / 2 : ℝ) * (∑ i : Fin d,
          l2Inner Ω
            (fun x ↦ (density ρPos ρNeg (W1p.value φ_k1 x) -
                density ρPos ρNeg (W1p.value φ_k x)) *
              W1p.value (vTilde i : W1p volume Ω 2) x)
            (W1p.value (vTilde i : W1p volume Ω 2))) :=
    scaled_velSq_time_kernel hδt hρdiff_top
      (fun i ↦ Lp.memLp (W1p.value (vTilde i : W1p volume Ω 2)))
      (hnv_val.trans (Eventually.of_forall fun _ ↦ velSqNorm_def _ _))
  have ht2 :
      (δt / 2 : ℝ) * (∑ j : Fin d,
          l2Inner Ω (w1pPartialDerivL j nv)
            (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
              W1p.value (vTilde j : W1p volume Ω 2) x)) =
        δt * (∑ i : Fin d, ∑ j : Fin d,
          l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2))
            (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
              W1p.value (vTilde j : W1p volume Ω 2) x *
              w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact scaled_velSq_grad_kernel (by ring)
      (memLp_two_mul hρTilde_top (Lp.memLp (W1p.value (vTilde j : W1p volume Ω 2))))
      (fun i ↦ (isBoundedW1p_iff _).mp (hvTilde i))
      (fun i ↦ Lp.memLp (w1pPartialDerivL j (vTilde i : W1p volume Ω 2)))
      (hnv_grad j)
  have ht3 :
      (δt / 2 : ℝ) * ((1 / Pe) * (∑ j : Fin d,
          l2Inner Ω (w1pPartialDerivL j nv) (thermoFlux ρPos ρNeg Cn μTilde j))) =
        (δt / Pe) * (∑ i : Fin d, ∑ j : Fin d,
          l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2))
            (fun x ↦ thermoFlux ρPos ρNeg Cn μTilde j x *
              w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)) := by
    rw [← mul_assoc, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hJ : MemLp (thermoFlux ρPos ρNeg Cn μTilde j) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp (w1pPartialDerivL j μTilde)).const_mul (thermoCoeff ρPos ρNeg Cn)).ae_eq
        (Eventually.of_forall fun _ ↦ (thermoFlux_def _ _ _ _ _ _).symm)
    exact scaled_velSq_grad_kernel (by ring) hJ
      (fun i ↦ (isBoundedW1p_iff _).mp (hvTilde i))
      (fun i ↦ Lp.memLp (w1pPartialDerivL j (vTilde i : W1p volume Ω 2)))
      (hnv_grad j)
  exact real_scaled_sub_sub hwc ht1 ht2 ht3

/-- Variational continuity equation with the convective flux integrated into divergence form for
any bounded test function `q ∈ H¹(Ω)`. -/
theorem continuity_eq_var_semi_disc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hvk : ∀ i : Fin d, IsBoundedW1p (v_k i : W1p volume Ω 2))
    (hvk1 : ∀ i : Fin d, IsBoundedW1p (v_k1 i : W1p volume Ω 2))
    (ρv : Fin d → W1p volume Ω 2)
    (hρv : ∀ j : Fin d,
      W1p.value (ρv j) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ density ρPos ρNeg (W1p.value (timeAvg φ_k φ_k1) x) *
          W1p.value ((timeAvg v_k v_k1) j : W1p volume Ω 2) x)
    (q : W1p volume Ω 2) (hq : IsBoundedW1p q) :
    let μTilde := timeAvg μ_k μ_k1
    l2Inner Ω (W1p.value q)
        (fun x ↦ (density ρPos ρNeg (W1p.value φ_k1 x) -
          density ρPos ρNeg (W1p.value φ_k x)) / δt) +
      (∑ j : Fin d, l2Inner Ω (w1pPartialDerivL j (ρv j)) (W1p.value q)) -
      (1 / Pe) * (∑ j : Fin d,
        l2Inner Ω (thermoFlux ρPos ρNeg Cn μTilde j) (w1pPartialDerivL j q)) = 0 := by
  intro μTilde
  let φTilde := timeAvg φ_k φ_k1
  let vTilde := timeAvg v_k v_k1
  have hφTilde := isBoundedW1p_timeAvg hφk hφk1
  have hvTilde : ∀ i : Fin d, IsBoundedW1p (vTilde i : W1p volume Ω 2) :=
    isBoundedW1p_timeAvg_vec hvk hvk1
  have hwc := weak_continuity hsol hφk hφk1 q
  obtain ⟨qρ, hqρ_val, hqρ_grad⟩ := exists_w1p_density_mul ρPos ρNeg hφTilde hq
  have hρ_top := memLp_top_density ρPos ρNeg hφTilde
  have hconv :
      ∑ j : Fin d, l2Inner Ω (w1pPartialDerivL j (ρv j)) (W1p.value q) =
        -(∑ j : Fin d,
          l2Inner Ω (w1pPartialDerivL j q)
            (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
              W1p.value (vTilde j : W1p volume Ω 2) x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨ρv', hρv'_val, hρv'_grad⟩ := exists_w1p_density_mul ρPos ρNeg hφTilde (hvTilde j)
    have hρv_eq : ρv j = ρv' := W1p.ext_value (Lp.ext ((hρv j).trans hρv'_val.symm))
    rw [hρv_eq]
    exact ibp_density_conv_kernel ρPos ρNeg hρ_top
      ((isBoundedW1p_iff _).mp (hvTilde j))
      (Lp.memLp (W1p.value (vTilde j : W1p volume Ω 2)))
      (Lp.memLp (W1p.value q))
      (Lp.memLp (w1pPartialDerivL j q))
      (Lp.memLp (w1pPartialDerivL j (vTilde j : W1p volume Ω 2)))
      (Lp.memLp (w1pPartialDerivL j φTilde))
      (w1p0_ibp (u := vTilde j) (f := qρ) j)
      hqρ_val (hqρ_grad j) (hρv'_grad j)
  have hflux :
      ∑ j : Fin d, l2Inner Ω (thermoFlux ρPos ρNeg Cn μTilde j) (w1pPartialDerivL j q) =
        ∑ j : Fin d, l2Inner Ω (w1pPartialDerivL j q) (thermoFlux ρPos ρNeg Cn μTilde j) :=
    Finset.sum_congr rfl fun j _ ↦ l2Inner_comm Ω _ _
  rw [hconv, hflux, ← sub_eq_add_neg]
  exact hwc

/-- Under weak `H¹` regularity of the convective mass flux `ρ̃ ṽ` and diffusive flux `J̃`, the
divergence-form continuity pairing against `ṽᵢ wᵢ` vanishes for every bounded `w ∈ H₀¹(Ω)^d`. -/
theorem continuity_divergence_form {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hvk : ∀ i : Fin d, IsBoundedW1p (v_k i : W1p volume Ω 2))
    (hvk1 : ∀ i : Fin d, IsBoundedW1p (v_k1 i : W1p volume Ω 2))
    (ρv : Fin d → W1p volume Ω 2)
    (hρv : ∀ j : Fin d,
      W1p.value (ρv j) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ density ρPos ρNeg (W1p.value (timeAvg φ_k φ_k1) x) *
          W1p.value ((timeAvg v_k v_k1) j : W1p volume Ω 2) x)
    (J : Fin d → W1p volume Ω 2)
    (hJ_val : ∀ j : Fin d,
      W1p.value (J j) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        thermoFlux ρPos ρNeg Cn (timeAvg μ_k μ_k1) j)
    (hJ_bdd : ∀ j : Fin d, IsBoundedW1p (J j))
    (w : SobolevH10Vec Ω) (hw : ∀ i : Fin d, IsBoundedW1p (w i : W1p volume Ω 2)) :
    let vTilde := timeAvg v_k v_k1
    (1 / 2 : ℝ) * (∑ i : Fin d,
        l2Inner Ω
          (fun x ↦ ((density ρPos ρNeg (W1p.value φ_k1 x) -
              density ρPos ρNeg (W1p.value φ_k x)) / δt) *
            W1p.value (vTilde i : W1p volume Ω 2) x)
          (W1p.value (w i : W1p volume Ω 2))) +
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ w1pPartialDerivL j (ρv j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
          (W1p.value (w i : W1p volume Ω 2))) +
      (1 / 2 : ℝ) * (1 / Pe) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ w1pPartialDerivL j (J j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
          (W1p.value (w i : W1p volume Ω 2))) = 0 := by
  intro vTilde
  let φTilde := timeAvg φ_k φ_k1
  let μTilde := timeAvg μ_k μ_k1
  have hvTilde : ∀ i : Fin d, IsBoundedW1p (vTilde i : W1p volume Ω 2) :=
    isBoundedW1p_timeAvg_vec hvk hvk1
  have hρv_bdd : ∀ j : Fin d, IsBoundedW1p (ρv j) := fun j ↦
    (isBoundedW1p_iff _).mpr ((memLp_top_mul
      (memLp_top_density ρPos ρNeg (isBoundedW1p_timeAvg hφk hφk1))
      ((isBoundedW1p_iff _).mp (hvTilde j))).ae_eq (hρv j).symm)
  have hterm : ∀ i : Fin d,
      l2Inner Ω
          (fun x ↦ ((density ρPos ρNeg (W1p.value φ_k1 x) -
              density ρPos ρNeg (W1p.value φ_k x)) / δt) *
            W1p.value (vTilde i : W1p volume Ω 2) x)
          (W1p.value (w i : W1p volume Ω 2)) +
        (∑ j : Fin d,
          l2Inner Ω
            (fun x ↦ w1pPartialDerivL j (ρv j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
            (W1p.value (w i : W1p volume Ω 2))) +
        (1 / Pe) * (∑ j : Fin d,
          l2Inner Ω
            (fun x ↦ w1pPartialDerivL j (J j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
            (W1p.value (w i : W1p volume Ω 2))) = 0 := fun i ↦ by
    obtain ⟨vw, hvw_val, hvw_grad⟩ := exists_w1p_mul (hvTilde i) (hw i)
    have hwc := weak_continuity hsol hφk hφk1 vw
    have h1 :
        l2Inner Ω (W1p.value vw)
            (fun x ↦ (density ρPos ρNeg (W1p.value φ_k1 x) -
              density ρPos ρNeg (W1p.value φ_k x)) / δt) =
          l2Inner Ω
            (fun x ↦ ((density ρPos ρNeg (W1p.value φ_k1 x) -
                density ρPos ρNeg (W1p.value φ_k x)) / δt) *
              W1p.value (vTilde i : W1p volume Ω 2) x)
            (W1p.value (w i : W1p volume Ω 2)) := by
      rw [l2Inner_def, l2Inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hvw_val] with x hx; rw [hx]; ring
    have h2 :
        -(∑ j : Fin d,
            l2Inner Ω (w1pPartialDerivL j vw)
              (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
                W1p.value (vTilde j : W1p volume Ω 2) x)) =
          ∑ j : Fin d,
            l2Inner Ω
              (fun x ↦ w1pPartialDerivL j (ρv j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
              (W1p.value (w i : W1p volume Ω 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← l2Inner_congr_right (hρv j)]
      exact w1p0_mul_ibp j (hρv_bdd j) (hvTilde i) (hw i) (hvw_grad j)
    have h3 :
        -(∑ j : Fin d,
            l2Inner Ω (w1pPartialDerivL j vw) (thermoFlux ρPos ρNeg Cn μTilde j)) =
          ∑ j : Fin d,
            l2Inner Ω
              (fun x ↦ w1pPartialDerivL j (J j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
              (W1p.value (w i : W1p volume Ω 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← l2Inner_congr_right (hJ_val j)]
      exact w1p0_mul_ibp j (hJ_bdd j) (hvTilde i) (hw i) (hvw_grad j)
    exact real_div_form_comb hwc h1 h2 h3
  have hsum :
      (∑ i : Fin d,
          l2Inner Ω
            (fun x ↦ ((density ρPos ρNeg (W1p.value φ_k1 x) -
                density ρPos ρNeg (W1p.value φ_k x)) / δt) *
              W1p.value (vTilde i : W1p volume Ω 2) x)
            (W1p.value (w i : W1p volume Ω 2))) +
        (∑ i : Fin d, ∑ j : Fin d,
          l2Inner Ω
            (fun x ↦ w1pPartialDerivL j (ρv j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
            (W1p.value (w i : W1p volume Ω 2))) +
        (1 / Pe) * (∑ i : Fin d, ∑ j : Fin d,
          l2Inner Ω
            (fun x ↦ w1pPartialDerivL j (J j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
            (W1p.value (w i : W1p volume Ω 2))) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ hterm i
  calc
    (1 / 2 : ℝ) * (∑ i : Fin d,
        l2Inner Ω
          (fun x ↦ ((density ρPos ρNeg (W1p.value φ_k1 x) -
              density ρPos ρNeg (W1p.value φ_k x)) / δt) *
            W1p.value (vTilde i : W1p volume Ω 2) x)
          (W1p.value (w i : W1p volume Ω 2))) +
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ w1pPartialDerivL j (ρv j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
          (W1p.value (w i : W1p volume Ω 2))) +
      (1 / 2 : ℝ) * (1 / Pe) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ w1pPartialDerivL j (J j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
          (W1p.value (w i : W1p volume Ω 2)))
      = (1 / 2 : ℝ) * ((∑ i : Fin d,
            l2Inner Ω
              (fun x ↦ ((density ρPos ρNeg (W1p.value φ_k1 x) -
                  density ρPos ρNeg (W1p.value φ_k x)) / δt) *
                W1p.value (vTilde i : W1p volume Ω 2) x)
              (W1p.value (w i : W1p volume Ω 2))) +
          (∑ i : Fin d, ∑ j : Fin d,
            l2Inner Ω
              (fun x ↦ w1pPartialDerivL j (ρv j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
              (W1p.value (w i : W1p volume Ω 2))) +
          (1 / Pe) * (∑ i : Fin d, ∑ j : Fin d,
            l2Inner Ω
              (fun x ↦ w1pPartialDerivL j (J j) x * W1p.value (vTilde i : W1p volume Ω 2) x)
              (W1p.value (w i : W1p volume Ω 2)))) := by ring
    _ = (1 / 2 : ℝ) * 0 := by rw [hsum]
    _ = 0 := mul_zero _

end Papers.arxiv_2009_06628
