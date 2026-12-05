module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hanson, Maxim Raginsky, Eduardo
   Sontag, "Learning Recurrent Neural Net Models of Nonlinear Systems", arXiv:2011.09573 (v4),
   https://arxiv.org/abs/2011.09573. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09573.ODEFlow
public import Papers.arxiv_2011_09573.InputClasses

import Mathlib.Analysis.ODE.Gronwall

/-!
# Affine-in-Control State-Space Example (Section 2)

Formalizes the Section 2 affine-in-control state-space example
$\dot{x}(t) = f(x(t)) + g(x(t)) u(t)$, $y(t) = h(x(t))$, $x(0) = \xi \in \mathbb{R}^n$
from Hanson, Raginsky, and Sontag (`arXiv:2011.09573v4`) under standard Lean axioms: global
existence and uniqueness for globally Lipschitz $f, g$, uniform Grönwall bounds, and Assumptions
2.3 (BIBO) and 2.2 (output equicontinuity) for globally Lipschitz $f, g, h$.
-/

public section

namespace Papers.arxiv_2011_09573

open Filter Set Topology
open scoped NNReal

section StateSpace

variable {n : ℕ} {T : ℝ}

/-- $x : \mathbb{R} \to \mathbb{R}^n$ solves $\dot{x}(t) = f(x(t)) + g(x(t)) u(t)$,
$x(0) = \xi$ on $[0, T]$. -/
def IsStateSpaceSol (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : C(Icc (0 : ℝ) T, ℝ)) (ξ : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ x 0 = ξ ∧
    ∀ t, ∀ ht : t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt x (f (x t) + u ⟨t, ht⟩ • g (x t)) (Icc 0 T) t

lemma isStateSpaceSol_def (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : C(Icc (0 : ℝ) T, ℝ)) (ξ : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsStateSpaceSol f g u ξ x = (ContinuousOn x (Icc 0 T) ∧ x 0 = ξ ∧
      ∀ t, ∀ ht : t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt x (f (x t) + u ⟨t, ht⟩ • g (x t)) (Icc 0 T) t) := by rfl

private theorem stateField_sub_norm_le
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (v : ℝ) {R : ℝ} (hv : |v| ≤ R) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖(f x₁ + v • g x₁) - (f x₂ + v • g x₂)‖ ≤ ((Lf : ℝ) + R * (Lg : ℝ)) * ‖x₁ - x₂‖ := by
  have hR : 0 ≤ R := (abs_nonneg v).trans hv
  have hfx : ‖f x₁ - f x₂‖ ≤ (Lf : ℝ) * ‖x₁ - x₂‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul x₁ x₂
  have hgx : ‖g x₁ - g x₂‖ ≤ (Lg : ℝ) * ‖x₁ - x₂‖ := by
    simpa [dist_eq_norm] using hg.dist_le_mul x₁ x₂
  have htri : ‖(f x₁ - f x₂) + v • (g x₁ - g x₂)‖ ≤ ‖f x₁ - f x₂‖ + |v| * ‖g x₁ - g x₂‖ := by
    simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (f x₁ - f x₂) (v • (g x₁ - g x₂))
  have hmul : ‖f x₁ - f x₂‖ + |v| * ‖g x₁ - g x₂‖ ≤
      (Lf : ℝ) * ‖x₁ - x₂‖ + R * ((Lg : ℝ) * ‖x₁ - x₂‖) := by gcongr
  rw [show (f x₁ + v • g x₁) - (f x₂ + v • g x₂) = (f x₁ - f x₂) + v • (g x₁ - g x₂) by
    rw [smul_sub]; abel_nf]
  exact htri.trans (hmul.trans_eq (by ring))

private theorem stateField_norm_le
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (v : ℝ) {R : ℝ} (hv : |v| ≤ R) (x ξ : EuclideanSpace ℝ (Fin n)) :
    ‖f x + v • g x‖ ≤ ((Lf : ℝ) + R * (Lg : ℝ)) * ‖x - ξ‖ + (‖f ξ‖ + R * ‖g ξ‖) := by
  have htri : ‖f ξ + v • g ξ‖ ≤ ‖f ξ‖ + |v| * ‖g ξ‖ := by
    simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (f ξ) (v • g ξ)
  have hbase : ‖f ξ + v • g ξ‖ ≤ ‖f ξ‖ + R * ‖g ξ‖ := htri.trans (by gcongr)
  rw [show f x + v • g x = ((f x + v • g x) - (f ξ + v • g ξ)) + (f ξ + v • g ξ) by abel_nf]
  exact (norm_add_le _ _).trans (add_le_add (stateField_sub_norm_le hf hg v hv x ξ) hbase)

/-- Global existence on $[0, T]$ for $\dot{x}(t) = f(x(t)) + g(x(t)) u(t)$, $x(0) = \xi$. -/
theorem exists_isStateSpaceSol (hT : 0 ≤ T)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (u : C(Icc (0 : ℝ) T, ℝ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ x, IsStateSpaceSol f g u ξ x := by
  let V : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun τ x ↦ f x + u (projIcc 0 T hT τ) • g x
  have hV_cont : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ univ) :=
    ((hf.continuous.comp continuous_snd).add
      (((u.continuous.comp continuous_projIcc).comp continuous_fst).smul
        (hg.continuous.comp continuous_snd))).continuousOn
  have hV_lip : ∀ τ ∈ Icc (0 : ℝ) T, LipschitzWith (Lf + ‖u‖₊ * Lg) (V τ) := fun τ _ ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have huτ : |u (projIcc 0 T hT τ)| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u (projIcc 0 T hT τ)
      simpa [V, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm] using
        stateField_sub_norm_le hf hg (u (projIcc 0 T hT τ)) huτ x₁ x₂
  obtain ⟨x, hxC, hx0, hxd⟩ := exists_global_ode_sol (tmin := 0) (tmax := T) (t₀ := 0)
    ⟨le_rfl, hT⟩ ξ hV_cont hV_lip
  exact ⟨x, hxC, hx0, fun t ht ↦ by simpa [V, projIcc_of_mem hT ht] using hxd t ht⟩

/-- State trajectory $x(t)$ solving $\dot{x}(t) = f(x(t)) + g(x(t)) u(t)$, $x(0) = \xi$ on
$[0, T]$. -/
noncomputable def stateSpaceFlow (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : C(Icc (0 : ℝ) T, ℝ)) (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  have := Classical.propDecidable (∃ x, IsStateSpaceSol f g u ξ x)
  if h : ∃ x, IsStateSpaceSol f g u ξ x then Classical.choose h t else ξ

@[simp] theorem stateSpaceFlow_zero (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : C(Icc (0 : ℝ) T, ℝ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    stateSpaceFlow f g u ξ 0 = ξ := by
  unfold stateSpaceFlow; split_ifs with h <;> [exact (Classical.choose_spec h).2.1; rfl]

/-- Continuity of `stateSpaceFlow f g u ξ` on $[0, T]$. -/
theorem stateSpaceFlow_continuousOn (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : C(Icc (0 : ℝ) T, ℝ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (stateSpaceFlow f g u ξ) (Icc 0 T) := by
  unfold stateSpaceFlow
  split_ifs with h <;> [exact (Classical.choose_spec h).1; exact continuousOn_const]

/-- For globally Lipschitz $f, g$ and $T \ge 0$, `stateSpaceFlow f g u ξ` solves the ODE on
$[0, T]$. -/
theorem stateSpaceFlow_isStateSpaceSol (hT : 0 ≤ T)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (u : C(Icc (0 : ℝ) T, ℝ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    IsStateSpaceSol f g u ξ (stateSpaceFlow f g u ξ) := by
  have hex := exists_isStateSpaceSol hT hf hg u ξ
  have heq : stateSpaceFlow f g u ξ = Classical.choose hex := by ext t; simp [stateSpaceFlow, hex]
  rw [heq]; exact Classical.choose_spec hex

/-- Uniqueness of solutions on $[0, T]$ via Grönwall's inequality. -/
theorem stateSpaceFlow_unique
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    {u : C(Icc (0 : ℝ) T, ℝ)} {ξ : EuclideanSpace ℝ (Fin n)} {x y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsStateSpaceSol f g u ξ x) (hy : IsStateSpaceSol f g u ξ y) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  classical
  have hdiff := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun t ↦ x t - y t)
    (f' := fun t ↦ if ht : t ∈ Icc (0 : ℝ) T
      then (f (x t) + u ⟨t, ht⟩ • g (x t)) - (f (y t) + u ⟨t, ht⟩ • g (y t)) else 0)
    (K := (Lf : ℝ) + ‖u‖ * (Lg : ℝ)) (hx.1.fun_sub hy.1)
    (fun t ht ↦ by
      have ht0 : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
      have hnhds := mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
      simpa [ht0] using ((hx.2.2 t ht0).fun_sub (hy.2.2 t ht0)).mono_of_mem_nhdsWithin hnhds)
    (by simp [hx.2.1, hy.2.1])
    (fun t ht ↦ by
      have ht0 : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
      simp only [ht0, ↓reduceDIte]
      have huτ : |u ⟨t, ht0⟩| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u ⟨t, ht0⟩
      exact stateField_sub_norm_le hf hg (u ⟨t, ht0⟩) huτ (x t) (y t))
  exact fun t ht ↦ sub_eq_zero.mp (hdiff t ht)

/-- Any solution of `IsStateSpaceSol f g u ξ` agrees with `stateSpaceFlow f g u ξ` on $[0, T]$. -/
theorem eq_stateSpaceFlow_of_isStateSpaceSol (hT : 0 ≤ T)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    {u : C(Icc (0 : ℝ) T, ℝ)} {ξ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsStateSpaceSol f g u ξ x) : ∀ t ∈ Icc 0 T, x t = stateSpaceFlow f g u ξ t :=
  stateSpaceFlow_unique hf hg hx (stateSpaceFlow_isStateSpaceSol hT hf hg u ξ)

/-- The induced input/output map $u \mapsto (t \mapsto h(x(t)))$ of the state-space model. -/
noncomputable def stateSpaceIOMap (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : Continuous h)
    (ξ : EuclideanSpace ℝ (Fin n)) (u : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ h (stateSpaceFlow f g u ξ t.1),
    hh.comp ((stateSpaceFlow_continuousOn f g u ξ).comp_continuous
      continuous_subtype_val fun t ↦ t.2)⟩

@[simp] theorem stateSpaceIOMap_apply (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : Continuous h)
    (ξ : EuclideanSpace ℝ (Fin n)) (u : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    stateSpaceIOMap f g h hh ξ u t = h (stateSpaceFlow f g u ξ t.1) := by rfl

private theorem stateSpaceFlow_norm_sub_gronwallBound (hT : 0 ≤ T)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    {R : ℝ} {u : C(Icc (0 : ℝ) T, ℝ)} (hu : ‖u‖ ≤ R) (ξ : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖stateSpaceFlow f g u ξ t - ξ‖ ≤
      gronwallBound 0 ((Lf : ℝ) + R * (Lg : ℝ)) (‖f ξ‖ + R * ‖g ξ‖) t := by
  classical
  have hsol := stateSpaceFlow_isStateSpaceSol hT hf hg u ξ
  simpa using norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun τ ↦ stateSpaceFlow f g u ξ τ - ξ)
    (f' := fun τ ↦ if hτ : τ ∈ Icc (0 : ℝ) T
      then f (stateSpaceFlow f g u ξ τ) + u ⟨τ, hτ⟩ • g (stateSpaceFlow f g u ξ τ) else 0)
    (δ := 0) (K := (Lf : ℝ) + R * (Lg : ℝ)) (ε := ‖f ξ‖ + R * ‖g ξ‖) (a := 0) (b := T)
    (hsol.1.sub continuousOn_const)
    (fun τ hτ ↦ by
      have hτ0 : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.le⟩
      have hnhds := mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc_left hτ.1)
      simpa [hτ0] using ((hsol.2.2 τ hτ0).sub_const ξ).mono_of_mem_nhdsWithin hnhds)
    (by simp)
    (fun τ hτ ↦ by
      have hτ0 : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.le⟩
      simp only [hτ0, ↓reduceDIte]
      have huτ : |u ⟨τ, hτ0⟩| ≤ R :=
        le_trans (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u ⟨τ, hτ0⟩) hu
      exact stateField_norm_le hf hg (u ⟨τ, hτ0⟩) huτ (stateSpaceFlow f g u ξ τ) ξ)
    t ht

private lemma gronwallBound_zero_le_mul_exp {K ε t : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε t ≤ ε * t * Real.exp (K * t) := by
  rcases hK.eq_or_lt with rfl | hpos
  · simp [gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 hpos.ne', zero_mul, zero_add]
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * t)))
      (Real.exp_pos (K * t)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    calc ε / K * (Real.exp (K * t) - 1) ≤ ε / K * (K * t * Real.exp (K * t)) := by
          gcongr; linarith
      _ = ε * t * Real.exp (K * t) := by field_simp [hpos.ne']

private lemma mul_gronwallBound_add_eq {K ε t : ℝ} (hK : 0 ≤ K) :
    K * gronwallBound 0 K ε t + ε = ε * Real.exp (K * t) := by
  rcases hK.eq_or_lt with rfl | hpos
  · simp
  · simp only [gronwallBound_of_K_ne_0 hpos.ne', zero_mul, zero_add]
    field_simp [hpos.ne']; ring

/-- Uniform Grönwall bound on $\|x(t) - \xi\|$ over all inputs $u$ with $\|u\|_\infty \le R$. -/
theorem stateSpaceFlow_norm_sub_le (hT : 0 ≤ T)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    {R : ℝ} {u : C(Icc (0 : ℝ) T, ℝ)} (hu : ‖u‖ ≤ R) (ξ : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖stateSpaceFlow f g u ξ t - ξ‖ ≤
      (‖f ξ‖ + R * ‖g ξ‖) * t * Real.exp (((Lf : ℝ) + R * (Lg : ℝ)) * t) :=
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  (stateSpaceFlow_norm_sub_gronwallBound hT hf hg hu ξ ht).trans
    (gronwallBound_zero_le_mul_exp (by positivity) (by positivity))

/-- Uniform sup-norm bound on `stateSpaceIOMap` for inputs with $\|u\|_\infty \le R$. -/
theorem stateSpaceIOMap_norm_le (hT : 0 ≤ T)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {Lf Lg Lh : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) (hh : LipschitzWith Lh h)
    (ξ : EuclideanSpace ℝ (Fin n)) {R : ℝ} {u : C(Icc (0 : ℝ) T, ℝ)} (hu : ‖u‖ ≤ R) :
    ‖stateSpaceIOMap f g h hh.continuous ξ u‖ ≤
      |h ξ| + (Lh : ℝ) * ((‖f ξ‖ + R * ‖g ξ‖) * T *
        Real.exp (((Lf : ℝ) + R * (Lg : ℝ)) * T)) := by
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t; rw [stateSpaceIOMap_apply, Real.norm_eq_abs]
  have hlip : |h (stateSpaceFlow f g u ξ t.1) - h ξ| ≤
      (Lh : ℝ) * ‖stateSpaceFlow f g u ξ t.1 - ξ‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hh.dist_le_mul (stateSpaceFlow f g u ξ t.1) ξ
  have hflow : ‖stateSpaceFlow f g u ξ t.1 - ξ‖ ≤
      (‖f ξ‖ + R * ‖g ξ‖) * T * Real.exp (((Lf : ℝ) + R * (Lg : ℝ)) * T) :=
    (stateSpaceFlow_norm_sub_le hT hf hg hu ξ t.2).trans (by gcongr <;> exact t.2.2)
  have habs : |h (stateSpaceFlow f g u ξ t.1)| ≤
      |h ξ| + |h (stateSpaceFlow f g u ξ t.1) - h ξ| := by
    simpa using abs_add_le (h ξ) (h (stateSpaceFlow f g u ξ t.1) - h ξ)
  exact habs.trans (by gcongr; exact hlip.trans (by gcongr))

/-- Verification of Assumption 2.3 (`as:bibo`) for the affine-in-control state-space i/o map. -/
theorem stateSpaceIOMap_assumption23 (hT : 0 ≤ T)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {Lf Lg Lh : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) (hh : LipschitzWith Lh h)
    (ξ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Assumption23 (stateSpaceIOMap (T := T) f g h hh.continuous ξ) R
      (sSup ((fun u ↦ ‖stateSpaceIOMap (T := T) f g h hh.continuous ξ u‖) ''
        {u : C(Icc (0 : ℝ) T, ℝ) | ‖u‖ ≤ R})) := by
  rw [assumption23_def]
  refine ⟨⟨|h ξ| + (Lh : ℝ) * ((‖f ξ‖ + R * ‖g ξ‖) * T *
      Real.exp (((Lf : ℝ) + R * (Lg : ℝ)) * T)), ?_⟩, rfl⟩
  rintro _ ⟨u, hu, rfl⟩; exact stateSpaceIOMap_norm_le hT hf hg hh ξ hu

/-- Uniform linear modulus of continuity bound for `stateSpaceIOMap` on $\|u\|_\infty \le R$. -/
theorem stateSpaceIOMap_modulus_le (hT : 0 ≤ T)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {Lf Lg Lh : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) (hh : LipschitzWith Lh h)
    (ξ : EuclideanSpace ℝ (Fin n)) {R : ℝ} {u : C(Icc (0 : ℝ) T, ℝ)} (hu : ‖u‖ ≤ R)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.modulusOfContinuity (stateSpaceIOMap f g h hh.continuous ξ u) δ ≤
      (Lh : ℝ) * ((‖f ξ‖ + R * ‖g ξ‖) * Real.exp (((Lf : ℝ) + R * (Lg : ℝ)) * T)) * δ := by
  classical
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  have hsol := stateSpaceFlow_isStateSpaceSol hT hf hg u ξ
  let Mv : ℝ := (‖f ξ‖ + R * ‖g ξ‖) * Real.exp (((Lf : ℝ) + R * (Lg : ℝ)) * T)
  let f' : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ if hτ : τ ∈ Icc (0 : ℝ) T
    then f (stateSpaceFlow f g u ξ τ) + u ⟨τ, hτ⟩ • g (stateSpaceFlow f g u ξ τ) else 0
  have hd : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivWithinAt (stateSpaceFlow f g u ξ) (f' τ) (Icc 0 T) τ :=
    fun τ hτ ↦ by simp only [f', hτ, ↓reduceDIte]; exact hsol.2.2 τ hτ
  have hb : ∀ τ ∈ Icc (0 : ℝ) T, ‖f' τ‖ ≤ Mv := fun τ hτ ↦ by
    simp only [f', hτ, ↓reduceDIte]
    have huτ : |u ⟨τ, hτ⟩| ≤ R :=
      le_trans (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u ⟨τ, hτ⟩) hu
    calc ‖f (stateSpaceFlow f g u ξ τ) + u ⟨τ, hτ⟩ • g (stateSpaceFlow f g u ξ τ)‖
        ≤ ((Lf : ℝ) + R * (Lg : ℝ)) * ‖stateSpaceFlow f g u ξ τ - ξ‖ + (‖f ξ‖ + R * ‖g ξ‖) :=
          stateField_norm_le hf hg (u ⟨τ, hτ⟩) huτ (stateSpaceFlow f g u ξ τ) ξ
      _ ≤ ((Lf : ℝ) + R * (Lg : ℝ)) * gronwallBound 0 ((Lf : ℝ) + R * (Lg : ℝ))
            (‖f ξ‖ + R * ‖g ξ‖) τ + (‖f ξ‖ + R * ‖g ξ‖) := by
          gcongr; exact stateSpaceFlow_norm_sub_gronwallBound hT hf hg hu ξ hτ
      _ = (‖f ξ‖ + R * ‖g ξ‖) * Real.exp (((Lf : ℝ) + R * (Lg : ℝ)) * τ) :=
          mul_gronwallBound_add_eq (by positivity)
      _ ≤ Mv := by dsimp only [Mv]; gcongr; exact hτ.2
  rw [Metric.modulusOfContinuity_apply]
  simpa [Real.rpow_one] using Metric.modulusOfContinuityOn_le_of_holder_nonneg
    (f := stateSpaceIOMap f g h hh.continuous ξ u) (S := univ)
    (K := (Lh : ℝ) * Mv) (α := 1) (by positivity) zero_le_one
    (fun t₁ _ t₂ _ ↦ by
      rw [Real.rpow_one, Real.norm_eq_abs, stateSpaceIOMap_apply, stateSpaceIOMap_apply]
      have hhl : |h (stateSpaceFlow f g u ξ t₁.1) - h (stateSpaceFlow f g u ξ t₂.1)| ≤
          (Lh : ℝ) * ‖stateSpaceFlow f g u ξ t₁.1 - stateSpaceFlow f g u ξ t₂.1‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using
          hh.dist_le_mul (stateSpaceFlow f g u ξ t₁.1) (stateSpaceFlow f g u ξ t₂.1)
      have hflow : ‖stateSpaceFlow f g u ξ t₁.1 - stateSpaceFlow f g u ξ t₂.1‖ ≤ Mv * dist t₁ t₂ :=
        by simpa [Subtype.dist_eq, Real.dist_eq] using
          (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb t₂.2 t₁.2
      exact hhl.trans ((mul_le_mul_of_nonneg_left hflow (NNReal.coe_nonneg Lh)).trans_eq
        (mul_assoc _ _ _).symm))
    hδ

/-- Verification of Assumption 2.2 (`as:outputs`) for `stateSpaceIOMap` on any input class
$\mathcal{U}$ satisfying Assumption 2.1 when $f, g, h$ are globally Lipschitz. -/
theorem stateSpaceIOMap_assumption22 (hT : 0 ≤ T)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {Lf Lg Lh : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) (hh : LipschitzWith Lh h)
    (ξ : EuclideanSpace ℝ (Fin n))
    {U : Set C(Icc (0 : ℝ) T, ℝ)} {R : ℝ} {ωU : ℝ → ℝ} (h21 : Assumption21 U R ωU) :
    Assumption22 (stateSpaceIOMap (T := T) f g h hh.continuous ξ) U
      (fun δ ↦ (Lh : ℝ) * ((‖f ξ‖ + R * ‖g ξ‖) *
        Real.exp (((Lf : ℝ) + R * (Lg : ℝ)) * T)) * δ) := by
  obtain ⟨u₀, hu₀⟩ := ((assumption21_def U R ωU).mp h21).1
  have hR : 0 ≤ R := (norm_nonneg u₀).trans (h21.norm_le hu₀)
  rw [assumption22_def]
  exact ⟨isModulusOfContinuity_mul (by positivity),
    fun u hu δ hδ ↦ stateSpaceIOMap_modulus_le hT hf hg hh ξ (h21.norm_le hu) hδ⟩

end StateSpace

/-- Joint non-vacuity witness for the Section 2 state-space example: for every $T > 0$,
$\dot{x} = x + x u$, $y = x_0$ ($n = 1$, $\xi = e_0$) with $\mathcal{U} =
\mathrm{fourierInputClass}(1, 1/T)$ satisfies Assumptions 2.1–2.3 jointly, with distinct inputs
producing distinct outputs. -/
theorem stateSpace_nontrivial_witness {T : ℝ} (hT : 0 < T) :
    ∃ (f g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 1) → ℝ) (hh : Continuous h) (ξ : EuclideanSpace ℝ (Fin 1))
      (U : Set C(Icc (0 : ℝ) T, ℝ)) (R : ℝ) (ωU ωY : ℝ → ℝ) (γ : ℝ),
      f ≠ 0 ∧ g ≠ 0 ∧ h ≠ 0 ∧ 0 < R ∧ Assumption21 U R ωU ∧
        Assumption22 (stateSpaceIOMap (T := T) f g h hh ξ) U ωY ∧
        Assumption23 (stateSpaceIOMap (T := T) f g h hh ξ) R γ ∧
        (∃ u₁ ∈ U, ∃ u₂ ∈ U,
          stateSpaceIOMap (T := T) f g h hh ξ u₁ ≠ stateSpaceIOMap (T := T) f g h hh ξ u₂) ∧
        (∃ u ∈ U, stateSpaceIOMap (T := T) f g h hh ξ u ≠ 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hf : LipschitzWith 1 f := LipschitzWith.id
  have hh : LipschitzWith 1 h := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [h, Real.dist_eq, dist_eq_norm, one_mul] using PiLp.norm_apply_le (x - y) 0
  let U : Set C(Icc (0 : ℝ) T, ℝ) := fourierInputClass (T := T) 1 (1 / T)
  have h21 : Assumption21 U 1 (fun δ ↦ (1 / T) * δ) :=
    fourierInputClass_equicontinuous hT.le zero_le_one (by positivity)
  let u₀ : C(Icc (0 : ℝ) T, ℝ) := 0
  let u₁ : C(Icc (0 : ℝ) T, ℝ) := ContinuousMap.const _ 1
  have hu₀ : u₀ ∈ U := (mem_fourierInputClass_iff).mpr ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0, by simp, by positivity, fun _ ↦ by simp [u₀]⟩
  have hu₁ : u₁ ∈ U := (mem_fourierInputClass_iff).mpr ⟨1, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ Real.pi / 2, by simp, by simp only [Fin.sum_univ_one, mul_zero, abs_zero]; positivity,
    fun _ ↦ by simp [u₁, Real.sin_pi_div_two]⟩
  have hsol_const : ∀ c : ℝ, IsStateSpaceSol f f (ContinuousMap.const (Icc (0 : ℝ) T) c) e₀
      (fun t ↦ Real.exp ((1 + c) * t) • e₀) := fun c ↦ by
    refine ⟨by fun_prop, by simp, fun t ht ↦ ?_⟩
    have hlin : HasDerivAt (fun τ : ℝ ↦ (1 + c) * τ) (1 + c) t := by
      simpa using (hasDerivAt_id t).const_mul (1 + c)
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp ((1 + c) * τ) • e₀)
        ((Real.exp ((1 + c) * t) * (1 + c)) • e₀) t :=
      ((Real.hasDerivAt_exp ((1 + c) * t)).comp t hlin).smul_const e₀
    have hval : (Real.exp ((1 + c) * t) * (1 + c)) • e₀ = f (Real.exp ((1 + c) * t) • e₀) +
        (ContinuousMap.const (Icc (0 : ℝ) T) c) ⟨t, ht⟩ • f (Real.exp ((1 + c) * t) • e₀) := by
      simp only [f, id_eq, ContinuousMap.const_apply]; module
    exact (hval ▸ hexp).hasDerivWithinAt
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (congrFun h0 e₀)
    simp [f, e₀] at h00
  have hh_ne : h ≠ 0 := fun h0 ↦ by have := congrFun h0 e₀; simp [h, e₀] at this
  have hdiff : stateSpaceIOMap f f h hh.continuous e₀ u₁ ≠
      stateSpaceIOMap f f h hh.continuous e₀ u₀ := fun heq ↦ by
    have hT_eq := congrArg (fun y : C(Icc (0 : ℝ) T, ℝ) ↦ y ⟨T, hT.le, le_rfl⟩) heq
    simp only [stateSpaceIOMap_apply] at hT_eq
    have hx₁ := eq_stateSpaceFlow_of_isStateSpaceSol hT.le hf hf (hsol_const 1) T ⟨hT.le, le_rfl⟩
    have hx₀ := eq_stateSpaceFlow_of_isStateSpaceSol hT.le hf hf (hsol_const 0) T ⟨hT.le, le_rfl⟩
    have hu₀_eq : u₀ = ContinuousMap.const _ 0 := rfl
    rw [← hx₁, hu₀_eq, ← hx₀] at hT_eq
    simp only [h, PiLp.smul_apply, smul_eq_mul, e₀, mul_one, add_zero, one_add_one_eq_two] at hT_eq
    linarith [Real.exp_lt_exp.mpr (show 1 * T < 2 * T by linarith)]
  have hnz : stateSpaceIOMap f f h hh.continuous e₀ u₀ ≠ 0 := fun heq ↦ by
    have h0_eq := congrArg (fun y : C(Icc (0 : ℝ) T, ℝ) ↦ y ⟨0, le_rfl, hT.le⟩) heq
    simp [stateSpaceIOMap_apply, h, e₀] at h0_eq
  exact ⟨f, f, h, hh.continuous, e₀, U, 1, _, _, _, hf_ne, hf_ne, hh_ne, zero_lt_one,
    h21, stateSpaceIOMap_assumption22 hT.le hf hf hh e₀ h21,
    stateSpaceIOMap_assumption23 hT.le hf hf hh e₀ 1, ⟨u₁, hu₁, u₀, hu₀, hdiff⟩,
    ⟨u₀, hu₀, hnz⟩⟩

end Papers.arxiv_2011_09573

end
