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

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak and Strong Equivalence of Capillary Stress and Chemical Potential Forcing

Establishes the forcing-equivalence identities for the Crank--Nicolson Cahn--Hilliard
Navier--Stokes scheme under standard Lean axioms:

* Weak equivalence of the capillary stress and chemical potential forcing forms
  (`weak_forcing_equivalence`).
* Repaired strong equivalence of forcing modulo an explicit gradient
  (`strong_forcing_equivalence_mod_grad`).
-/

public section

noncomputable section

namespace Papers.arxiv_2009_06628

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ENNReal

/-! ### Private `MemLp`, integrability, and `W1p` algebra helpers -/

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

private lemma memLp_top_freeEnergyDeriv {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {φ : W1p volume Ω 2} (hφ : IsBoundedW1p φ) :
    MemLp (fun x ↦ freeEnergyDeriv (W1p.value φ x)) ∞
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have htop := (isBoundedW1p_iff φ).mp hφ
  have hcube :
      MemLp (fun x ↦ (W1p.value φ x) ^ 3) ∞
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_top_mul htop (memLp_top_mul htop htop)).ae_eq (Eventually.of_forall fun _ ↦ by ring)
  exact (hcube.sub htop).ae_eq (Eventually.of_forall fun _ ↦ by
    simp only [freeEnergyDeriv_def, Pi.sub_apply])

private lemma lp_coeFn_finset_sum_loc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (∑ i ∈ s, f i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x =
        ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsum]

/-! ### Private forcing-term identities for `q = ṽ · ∇φ̃` -/

private lemma exists_forcing_test_fn {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (vTilde : SobolevH10Vec Ω) (φTilde : W1p volume Ω 2) (dφ : Fin d → W1p volume Ω 2)
    (hvTilde : ∀ i : Fin d, IsBoundedW1p (vTilde i : W1p volume Ω 2))
    (hdφ_val : ∀ i : Fin d, W1p.value (dφ i) = w1pPartialDerivL i φTilde)
    (hdφ_bdd : ∀ i : Fin d, IsBoundedW1p (dφ i)) :
    ∃ q : W1p volume Ω 2,
      (W1p.value q =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin d,
          W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL i φTilde x) ∧
      ∀ j : Fin d,
        w1pPartialDerivL j q =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ ∑ i : Fin d,
            (W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL j (dφ i) x +
              w1pPartialDerivL i φTilde x *
                w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x) := by
  choose qW hqW_val hqW_grad using fun i : Fin d ↦ exists_w1p_mul (hvTilde i) (hdφ_bdd i)
  refine ⟨∑ i : Fin d, qW i, ?_, fun j ↦ ?_⟩
  · filter_upwards [W1p.value_finsetSum_ae Finset.univ qW, ae_all_iff.mpr hqW_val] with x hs hv
    rw [hs]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hv i, hdφ_val i]
  · rw [show w1pPartialDerivL j (∑ i : Fin d, qW i) = ∑ i : Fin d, w1pPartialDerivL j (qW i)
      from map_sum _ _ _]
    filter_upwards [lp_coeFn_finset_sum_loc Finset.univ (fun i ↦ w1pPartialDerivL j (qW i)),
      ae_all_iff.mpr (fun i ↦ hqW_grad i j)] with x hs hg
    rw [hs]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hg i, hdφ_val i]

private lemma l2Inner_sum_mul_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {q g : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ∑ i : Fin d, f i x)
    (hint : ∀ i : Fin d,
      Integrable (fun x ↦ f i x * g x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    l2Inner Ω q g = ∑ i : Fin d, l2Inner Ω (f i) g := by
  rw [l2Inner_def]
  have hcongr :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), q x * g x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ i : Fin d, f i x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [hq] with x hx; rw [hx, Finset.sum_mul]
  rw [hcongr, integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  simp only [l2Inner_def]

private lemma l2Inner_add_ae_right {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u g a b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ a x + b x)
    (ha : Integrable (fun x ↦ u x * a x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hb : Integrable (fun x ↦ u x * b x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    l2Inner Ω u g = l2Inner Ω u a + l2Inner Ω u b := by
  rw [l2Inner_def, l2Inner_def, l2Inner_def]
  have hcongr :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u x * g x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (u x * a x + u x * b x) := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx; rw [hx]; ring
  rw [hcongr, integral_add ha hb]

private lemma l2Inner_sum_two_split {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {q g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {a b : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ∀ j : Fin d,
      q j =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin d, (a i j x + b i j x))
    (ha : ∀ i j : Fin d,
      Integrable (fun x ↦ a i j x * g j x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hb : ∀ i j : Fin d,
      Integrable (fun x ↦ b i j x * g j x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∑ j : Fin d, l2Inner Ω (q j) (g j) =
      (∑ i : Fin d, ∑ j : Fin d, l2Inner Ω (a i j) (g j)) +
      ∑ i : Fin d, ∑ j : Fin d, l2Inner Ω (b i j) (g j) := by
  rw [Finset.sum_comm (f := fun i j ↦ l2Inner Ω (a i j) (g j)),
    Finset.sum_comm (f := fun i j ↦ l2Inner Ω (b i j) (g j)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [l2Inner_def, ← Finset.sum_add_distrib]
  have hcongr :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), q j x * g j x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ i : Fin d, (a i j x * g j x + b i j x * g j x) := by
    refine integral_congr_ae ?_
    filter_upwards [hq j] with x hx
    rw [hx, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hadd : ∀ i : Fin d,
      Integrable (fun x ↦ a i j x * g j x + b i j x * g j x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i ↦
    ((ha i j).add (hb i j)).congr (Eventually.of_forall fun _ ↦ rfl)
  rw [hcongr, integral_finsetSum Finset.univ (fun i _ ↦ hadd i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [l2Inner_def, l2Inner_def]
  exact integral_add (ha i j) (hb i j)

private lemma l2Inner_sum_eq_half_right {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u g : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ j : Fin d,
      Integrable (fun x ↦ u x * f j x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : g =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ 2 * ∑ j : Fin d, f j x) :
    ∑ j : Fin d, l2Inner Ω u (f j) = (1 / 2 : ℝ) * l2Inner Ω u g := by
  simp only [l2Inner_def]
  rw [← integral_const_mul, ← integral_finsetSum Finset.univ (fun j _ ↦ hf j)]
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [← Finset.mul_sum, hx]; ring

private lemma l2Inner_comm_mul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (a b c : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2Inner Ω a (fun x ↦ b x * c x) = l2Inner Ω (fun x ↦ b x * c x) a := by
  rw [l2Inner_def, l2Inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma l2Inner_assoc_mul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (a b c : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2Inner Ω a (fun x ↦ b x * c x) = l2Inner Ω (fun x ↦ a x * c x) b := by
  rw [l2Inner_def, l2Inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma forcing_chemPot_mu_term {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {vTilde : SobolevH10Vec Ω} {φTilde μTilde q : W1p volume Ω 2}
    (hdiv : sobolevDivH10L vTilde = 0)
    (hφTilde : IsBoundedW1p φTilde) (hμTilde : IsBoundedW1p μTilde)
    (hvTilde : ∀ i : Fin d, IsBoundedW1p (vTilde i : W1p volume Ω 2))
    (hq_val :
      W1p.value q =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin d,
          W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL i φTilde x) :
    -l2Inner Ω (W1p.value q) (W1p.value μTilde) =
      ∑ i : Fin d,
        l2Inner Ω (fun x ↦ W1p.value φTilde x * w1pPartialDerivL i μTilde x)
          (W1p.value (vTilde i : W1p volume Ω 2)) := by
  obtain ⟨φμ, _, hφμ_grad⟩ := exists_w1p_mul hφTilde hμTilde
  have hibp := sobolevH10Vec_div_zero_ibp hdiv φμ
  have hterm : ∀ i : Fin d,
      l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2)) (w1pPartialDerivL i φμ) =
        l2Inner Ω (fun x ↦ W1p.value φTilde x * w1pPartialDerivL i μTilde x)
          (W1p.value (vTilde i : W1p volume Ω 2)) +
        l2Inner Ω
          (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL i φTilde x)
          (W1p.value μTilde) := fun i ↦ by
    have h1 :
        Integrable
          (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x *
            (W1p.value φTilde x * w1pPartialDerivL i μTilde x))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (integrable_mul3 ((isBoundedW1p_iff _).mp (hvTilde i))
        (Lp.memLp (W1p.value φTilde)) (Lp.memLp (w1pPartialDerivL i μTilde))).congr
        (Eventually.of_forall fun _ ↦ by ring)
    have h2 :
        Integrable
          (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x *
            (W1p.value μTilde x * w1pPartialDerivL i φTilde x))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (integrable_mul3 ((isBoundedW1p_iff _).mp (hvTilde i))
        (Lp.memLp (W1p.value μTilde)) (Lp.memLp (w1pPartialDerivL i φTilde))).congr
        (Eventually.of_forall fun _ ↦ by ring)
    rw [l2Inner_add_ae_right (hφμ_grad i) h1 h2, l2Inner_comm_mul, l2Inner_assoc_mul]
  have hexp :
      ∑ i : Fin d, l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2)) (w1pPartialDerivL i φμ) =
        (∑ i : Fin d,
          l2Inner Ω (fun x ↦ W1p.value φTilde x * w1pPartialDerivL i μTilde x)
            (W1p.value (vTilde i : W1p volume Ω 2))) +
        ∑ i : Fin d,
          l2Inner Ω
            (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL i φTilde x)
            (W1p.value μTilde) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have hqμ :
      l2Inner Ω (W1p.value q) (W1p.value μTilde) =
        ∑ i : Fin d,
          l2Inner Ω
            (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL i φTilde x)
            (W1p.value μTilde) :=
    l2Inner_sum_mul_left hq_val fun i ↦
      (integrable_mul3 ((isBoundedW1p_iff _).mp (hvTilde i)) (Lp.memLp (W1p.value μTilde))
        (Lp.memLp (w1pPartialDerivL i φTilde))).congr (Eventually.of_forall fun _ ↦ by ring)
  linarith

private lemma forcing_chemPot_freeEnergy_term {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {vTilde : SobolevH10Vec Ω} {φTilde q : W1p volume Ω 2}
    (hdiv : sobolevDivH10L vTilde = 0)
    (hφTilde : IsBoundedW1p φTilde)
    (hq_val :
      W1p.value q =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin d,
          W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL i φTilde x) :
    l2Inner Ω (W1p.value q) (fun x ↦ freeEnergyDeriv (W1p.value φTilde x)) = 0 := by
  obtain ⟨ψφ, _, hψφ_grad⟩ := exists_w1p_freeEnergy hΩ hφTilde
  have hibp := sobolevH10Vec_div_zero_ibp hdiv ψφ
  have hqψ := l2Inner_sum_mul_left (g := fun x ↦ freeEnergyDeriv (W1p.value φTilde x)) hq_val
    fun i ↦
      (integrable_mul3 (memLp_top_freeEnergyDeriv hφTilde)
        (Lp.memLp (W1p.value (vTilde i : W1p volume Ω 2)))
        (Lp.memLp (w1pPartialDerivL i φTilde))).congr (Eventually.of_forall fun _ ↦ by ring)
  have heq :
      l2Inner Ω (W1p.value q) (fun x ↦ freeEnergyDeriv (W1p.value φTilde x)) =
        ∑ i : Fin d, l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2)) (w1pPartialDerivL i ψφ) := by
    rw [hqψ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [l2Inner_def, l2Inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψφ_grad i] with x hx; rw [hx]; ring
  rw [heq, hibp]

private lemma forcing_chemPot_grad_term {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {vTilde : SobolevH10Vec Ω} {φTilde q : W1p volume Ω 2}
    (hdiv : sobolevDivH10L vTilde = 0)
    (dφ : Fin d → W1p volume Ω 2)
    (hdφ_val : ∀ i : Fin d, W1p.value (dφ i) = w1pPartialDerivL i φTilde)
    (hdφ_bdd : ∀ i : Fin d, IsBoundedW1p (dφ i))
    (hq_grad : ∀ j : Fin d,
      w1pPartialDerivL j q =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin d,
          (W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL j (dφ i) x +
            w1pPartialDerivL i φTilde x * w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)) :
    ∑ j : Fin d, l2Inner Ω (w1pPartialDerivL j q) (w1pPartialDerivL j φTilde) =
      ∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (vTilde i : W1p volume Ω 2))
          (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x) := by
  have hdφ_top : ∀ k : Fin d,
      MemLp (w1pPartialDerivL k φTilde) ∞
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun k ↦ by
    rw [← hdφ_val k]; exact (isBoundedW1p_iff (dφ k)).mp (hdφ_bdd k)
  obtain ⟨gSq, _, hgSq_grad⟩ := forcing_aside_sobolev φTilde dφ hdφ_val hdφ_bdd
  have hint_a : ∀ i j : Fin d,
      Integrable
        (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL j (dφ i) x *
          w1pPartialDerivL j φTilde x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i j ↦
    (integrable_mul3 (hdφ_top j) (Lp.memLp (W1p.value (vTilde i : W1p volume Ω 2)))
      (Lp.memLp (w1pPartialDerivL j (dφ i)))).congr (Eventually.of_forall fun _ ↦ by ring)
  have hint_b : ∀ i j : Fin d,
      Integrable
        (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x *
          w1pPartialDerivL j φTilde x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i j ↦
    (integrable_mul3 (hdφ_top i) (Lp.memLp (w1pPartialDerivL j φTilde))
      (Lp.memLp (w1pPartialDerivL j (vTilde i : W1p volume Ω 2)))).congr
      (Eventually.of_forall fun _ ↦ by ring)
  have hsplit := l2Inner_sum_two_split (g := fun j ↦ w1pPartialDerivL j φTilde) hq_grad hint_a
    hint_b
  have hvanish :
      ∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω
          (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL j (dφ i) x)
          (w1pPartialDerivL j φTilde) = 0 := by
    have heq :
        ∑ i : Fin d, ∑ j : Fin d,
            l2Inner Ω
              (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL j (dφ i) x)
              (w1pPartialDerivL j φTilde) =
          (1 / 2 : ℝ) * ∑ i : Fin d,
            l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2)) (w1pPartialDerivL i gSq) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre :
          ∑ j : Fin d,
              l2Inner Ω
                (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x * w1pPartialDerivL j (dφ i) x)
                (w1pPartialDerivL j φTilde) =
            ∑ j : Fin d,
              l2Inner Ω (W1p.value (vTilde i : W1p volume Ω 2))
                (fun x ↦ w1pPartialDerivL j φTilde x * w1pPartialDerivL j (dφ i) x) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [l2Inner_def, l2Inner_def]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [hre]
      have hint_j : ∀ j : Fin d,
          Integrable
            (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x *
              (w1pPartialDerivL j φTilde x * w1pPartialDerivL j (dφ i) x))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun j ↦
        (hint_a i j).congr (Eventually.of_forall fun _ ↦ by ring)
      have hgSq_2 :
          w1pPartialDerivL i gSq =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ 2 * ∑ j : Fin d, w1pPartialDerivL j φTilde x * w1pPartialDerivL j (dφ i) x := by
        filter_upwards [hgSq_grad i] with x hx
        linarith
      exact l2Inner_sum_eq_half_right hint_j hgSq_2
    exact heq.trans ((congrArg ((1 / 2 : ℝ) * ·) (sobolevH10Vec_div_zero_ibp hdiv gSq)).trans
      (mul_zero _))
  have hsecond :
      ∑ i : Fin d, ∑ j : Fin d,
          l2Inner Ω
            (fun x ↦ w1pPartialDerivL i φTilde x *
              w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)
            (w1pPartialDerivL j φTilde) =
        ∑ i : Fin d, ∑ j : Fin d,
          l2Inner Ω (w1pPartialDerivL j (vTilde i : W1p volume Ω 2))
            (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [l2Inner_def, l2Inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  exact hsplit.trans ((congrArg₂ (· + ·) hvanish hsecond).trans (zero_add _))

private lemma forcing_pull_dt {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (vTilde : SobolevH10Vec Ω) (φTilde : W1p volume Ω 2) (δt : ℝ) :
    ∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (fun x ↦ δt * w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)
          (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x) =
      δt * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (vTilde i : W1p volume Ω 2))
          (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [l2Inner_def, l2Inner_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma weak_forcing_equivalence_aux {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {We Cn δt : ℝ} (hCn : Cn ≠ 0) (hWe : We ≠ 0)
    (vTilde : SobolevH10Vec Ω) (φTilde μTilde : W1p volume Ω 2)
    (hdiv : sobolevDivH10L vTilde = 0)
    (hchem : ∀ q : W1p volume Ω 2,
      -l2Inner Ω (W1p.value q) (W1p.value μTilde) +
      l2Inner Ω (W1p.value q) (fun x ↦ freeEnergyDeriv (W1p.value φTilde x)) +
      Cn ^ 2 * (∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i q) (w1pPartialDerivL i φTilde)) = 0)
    (hφTilde : IsBoundedW1p φTilde) (hμTilde : IsBoundedW1p μTilde)
    (hvTilde : ∀ i : Fin d, IsBoundedW1p (vTilde i : W1p volume Ω 2))
    (dφ : Fin d → W1p volume Ω 2)
    (hdφ_val : ∀ i : Fin d, W1p.value (dφ i) = w1pPartialDerivL i φTilde)
    (hdφ_bdd : ∀ i : Fin d, IsBoundedW1p (dφ i)) :
    (-(Cn / We)) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (fun x ↦ δt * w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)
          (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x)) =
      (δt / (We * Cn)) * (∑ i : Fin d,
        l2Inner Ω (fun x ↦ W1p.value φTilde x * w1pPartialDerivL i μTilde x)
          (W1p.value (vTilde i : W1p volume Ω 2))) := by
  obtain ⟨q, hq_val, hq_grad⟩ :=
    exists_forcing_test_fn vTilde φTilde dφ hvTilde hdφ_val hdφ_bdd
  have hcp := hchem q
  have hterm1 := forcing_chemPot_mu_term hdiv hφTilde hμTilde hvTilde hq_val
  have hterm2 := forcing_chemPot_freeEnergy_term hΩ hdiv hφTilde hq_val
  have hterm3 := forcing_chemPot_grad_term hdiv dφ hdφ_val hdφ_bdd hq_grad
  have hS :
      ∑ i : Fin d,
          l2Inner Ω (fun x ↦ W1p.value φTilde x * w1pPartialDerivL i μTilde x)
            (W1p.value (vTilde i : W1p volume Ω 2)) =
        -(Cn ^ 2 * (∑ i : Fin d, ∑ j : Fin d,
          l2Inner Ω (w1pPartialDerivL j (vTilde i : W1p volume Ω 2))
            (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x))) := by
    rw [← hterm1, ← hterm3]; linarith
  rw [forcing_pull_dt, hS]
  field_simp

/-! ### Weak equivalence of forcing (`lem:forcing_equivalent`) -/

/-- Weak equivalence of forcing: for a semi-discrete CHNS solution whose midpoint phase field `φ̃`
has `H²` weak derivatives `dφ`, the capillary stress forcing tested against `δt ṽ` equals the
chemical potential forcing `(δt / (We Cn)) ∑ᵢ (φ̃ ∂ᵢ μ̃, ṽᵢ)`. -/
theorem weak_forcing_equivalence {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {hd : 1 < d}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ}
    {v_k v_k1 : SobolevH10Vec Ω} {p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2}
    (hCn : Cn ≠ 0) (hWe : We ≠ 0)
    (hsol : IsSemiDiscreteCHNSSolution hd Ω ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt
      v_k v_k1 p_k p_k1 φ_k φ_k1 μ_k μ_k1)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hμk : IsBoundedW1p μ_k) (hμk1 : IsBoundedW1p μ_k1)
    (hvk : ∀ i : Fin d, IsBoundedW1p (v_k i : W1p volume Ω 2))
    (hvk1 : ∀ i : Fin d, IsBoundedW1p (v_k1 i : W1p volume Ω 2))
    (dφ : Fin d → W1p volume Ω 2)
    (hdφ_val : ∀ i : Fin d, W1p.value (dφ i) = w1pPartialDerivL i (timeAvg φ_k φ_k1))
    (hdφ_bdd : ∀ i : Fin d, IsBoundedW1p (dφ i)) :
    let φTilde := timeAvg φ_k φ_k1
    let vTilde := timeAvg v_k v_k1
    let μTilde := timeAvg μ_k μ_k1
    (-(Cn / We)) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (fun x ↦ δt * w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)
          (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x)) =
      (δt / (We * Cn)) * (∑ i : Fin d,
        l2Inner Ω (fun x ↦ W1p.value φTilde x * w1pPartialDerivL i μTilde x)
          (W1p.value (vTilde i : W1p volume Ω 2))) :=
  weak_forcing_equivalence_aux hΩ hCn hWe (timeAvg v_k v_k1) (timeAvg φ_k φ_k1) (timeAvg μ_k μ_k1)
    (sobolevDivH10L_timeAvg_eq_zero hsol.solenoidal_k hsol.solenoidal_k1)
    hsol.chemPot
    (isBoundedW1p_timeAvg hφk hφk1)
    (isBoundedW1p_timeAvg hμk hμk1)
    (isBoundedW1p_timeAvg_vec hvk hvk1)
    dφ hdφ_val hdφ_bdd

/-! ### Repaired strong equivalence of forcing modulo a gradient -/

/-- Repaired strong equivalence of forcing: for a `C²` phase field `φ` and `C¹` chemical potential
`μ` satisfying the strong chemical potential equation `μ = ψ'(φ) - Cn² Δφ` at `x ∈ Ω`, the
capillary stress divergence `(Cn / We) ∑ⱼ ∂ⱼ(∂ᵢ φ ∂ⱼ φ)` equals the chemical potential force
`(1 / (We Cn)) φ ∂ᵢ μ` modulo the explicit gradient
`-(Cn / We) ∂ᵢ((μ φ - ψ(φ)) / Cn² - (1/2) ‖∇φ‖²)`. -/
theorem strong_forcing_equivalence_mod_grad {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {We Cn : ℝ} (hCn : Cn ≠ 0)
    {φ μ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hμ : ContDiffOn ℝ 1 μ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hchem : μ x = freeEnergyDeriv (φ x) - Cn ^ 2 *
      ∑ j : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) x
          (EuclideanSpace.single j (1 : ℝ)))
    (i : Fin d) :
    (Cn / We) * (∑ j : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) x
          (EuclideanSpace.single j (1 : ℝ))) =
      (1 / (We * Cn)) * (φ x * fderiv ℝ μ x (EuclideanSpace.single i (1 : ℝ))) -
      (Cn / We) * fderiv ℝ
        (fun y ↦ (μ y * φ y - freeEnergy (φ y)) / Cn ^ 2 -
          (1 / 2 : ℝ) * ∑ j : Fin d,
            (fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) ^ 2) x
        (EuclideanSpace.single i (1 : ℝ)) := by
  have hφx : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (Ω.isOpen.mem_nhds hx)
  have hμx : ContDiffAt ℝ 1 μ x := hμ.contDiffAt (Ω.isOpen.mem_nhds hx)
  have hφ_diff : DifferentiableAt ℝ φ x := hφx.differentiableAt (by simp)
  have hμ_diff : DifferentiableAt ℝ μ x := hμx.differentiableAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφx.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  have hpartial : ∀ k : Fin d,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single k (1 : ℝ))) x := fun k ↦
    (hdf.hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single k (1 : ℝ)) x)).differentiableAt
  have hprod_lhs : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) x
          (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) *
            fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ))) x
              (EuclideanSpace.single j (1 : ℝ)) +
          fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) *
            fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) x
              (EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
    have hmul := ((hpartial i).hasFDerivAt.fun_mul (hpartial j).hasFDerivAt).fderiv
    rw [hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hlhs_sum :
      ∑ j : Fin d,
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ)) *
            fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) x
            (EuclideanSpace.single j (1 : ℝ)) =
        (1 / 2 : ℝ) *
            fderiv ℝ (fun y ↦ ∑ j : Fin d, (fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) ^ 2) x
              (EuclideanSpace.single i (1 : ℝ)) +
          fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) *
            ∑ j : Fin d,
              fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) x
                (EuclideanSpace.single j (1 : ℝ)) := by
    simp_rw [hprod_lhs]
    rw [Finset.sum_add_distrib, forcing_aside_contDiff hφ hx i, ← Finset.mul_sum]
  have hμφ : HasFDerivAt (fun y ↦ μ y * φ y)
      (μ x • fderiv ℝ φ x + φ x • fderiv ℝ μ x) x :=
    hμ_diff.hasFDerivAt.fun_mul hφ_diff.hasFDerivAt
  have hψφ : HasFDerivAt (fun y ↦ freeEnergy (φ y))
      (freeEnergyDeriv (φ x) • fderiv ℝ φ x) x :=
    (hasDerivAt_freeEnergy (φ x)).comp_hasFDerivAt x hφ_diff.hasFDerivAt
  have hgradsq_diff :
      DifferentiableAt ℝ
        (fun y ↦ ∑ j : Fin d, (fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) ^ 2) x :=
    (HasFDerivAt.fun_sum fun j _ ↦ ((hpartial j).hasFDerivAt.pow 2)).differentiableAt
  have hrhs_fderiv :
      HasFDerivAt
        (fun y ↦ (μ y * φ y - freeEnergy (φ y)) / Cn ^ 2 -
          (1 / 2 : ℝ) * ∑ j : Fin d, (fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) ^ 2)
        ((Cn ^ 2)⁻¹ • (μ x • fderiv ℝ φ x + φ x • fderiv ℝ μ x -
            freeEnergyDeriv (φ x) • fderiv ℝ φ x) -
          (1 / 2 : ℝ) • fderiv ℝ
            (fun y ↦ ∑ j : Fin d, (fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) ^ 2) x) x := by
    have h1 : HasFDerivAt (fun y ↦ (μ y * φ y - freeEnergy (φ y)) / Cn ^ 2)
        ((Cn ^ 2)⁻¹ • (μ x • fderiv ℝ φ x + φ x • fderiv ℝ μ x -
          freeEnergyDeriv (φ x) • fderiv ℝ φ x)) x := by
      have hm := (hμφ.fun_sub hψφ).const_mul (Cn ^ 2)⁻¹
      exact hm.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
    exact h1.fun_sub (hgradsq_diff.hasFDerivAt.const_mul (1 / 2 : ℝ))
  rw [hlhs_sum, hrhs_fderiv.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  have hlap :
      ∑ j : Fin d,
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ))) x
            (EuclideanSpace.single j (1 : ℝ)) =
        (freeEnergyDeriv (φ x) - μ x) / Cn ^ 2 := by
    have hCn2 : Cn ^ 2 ≠ 0 := pow_ne_zero 2 hCn
    field_simp; linarith
  rw [hlap]
  field_simp
  ring

end Papers.arxiv_2009_06628
