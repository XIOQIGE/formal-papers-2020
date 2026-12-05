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

public import Papers.arxiv_2011_09573.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Input Class Examples: Fourier Sums and Polynomials

This module defines the finite trigonometric Fourier sum input class (`fourierInputClass`) and
the bounded polynomial input class (`polyInputClass`) on $[0, T]$, and verifies their uniform
boundedness and equicontinuity properties (Assumption 2.1) from Hanson, Raginsky, and Sontag
(`arXiv:2011.09573v4`), using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2011_09573

open Filter Topology

/-! ### Input Class Examples: Fourier Sums and Polynomials -/

/-- A linear function $\delta \mapsto L \delta$ with $L \ge 0$ is a valid modulus of continuity. -/
theorem isModulusOfContinuity_mul {L : ℝ} (hL : 0 ≤ L) :
    IsModulusOfContinuity (fun δ ↦ L * δ) := by
  rw [isModulusOfContinuity_def]
  refine ⟨fun a _ b _ hab ↦ mul_le_mul_of_nonneg_left hab hL, mul_zero L, ?_⟩
  have hcont : Continuous (fun δ : ℝ ↦ L * δ) := continuous_const.mul continuous_id
  have h0 : Tendsto (fun δ : ℝ ↦ L * δ) (𝓝 0) (𝓝 0) := by
    simpa [mul_zero] using hcont.tendsto 0
  exact h0.mono_left nhdsWithin_le_nhds

/-- Helper turning a Lipschitz bound on $u \in C([0, T])$ into a linear modulus bound. -/
private theorem modulusOfContinuity_le_mul_of_lipschitz {T L : ℝ} (hL : 0 ≤ L)
    (u : C(Set.Icc (0 : ℝ) T, ℝ))
    (hlip : ∀ t s : Set.Icc (0 : ℝ) T, |u t - u s| ≤ L * |(t : ℝ) - (s : ℝ)|)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.modulusOfContinuity u δ ≤ L * δ := by
  rw [Metric.modulusOfContinuity_apply]
  have h := Metric.modulusOfContinuityOn_le_of_holder_nonneg (f := u) (S := Set.univ)
    (K := L) (α := 1) hL zero_le_one (fun t _ s _ ↦ by
      simpa [Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq, Real.rpow_one] using hlip t s) hδ
  simpa [Real.rpow_one] using h

/-- Finite trigonometric Fourier sum input class
$u(t) = \sum_{i=1}^m c_i \sin(\omega_i t + \alpha_i)$ with $\sum |c_i| \le R$ and
$\sum |c_i \omega_i| \le L$. -/
def fourierInputClass {T : ℝ} (R L : ℝ) : Set C(Set.Icc (0 : ℝ) T, ℝ) :=
  {u | ∃ (m : ℕ) (c ω α : Fin m → ℝ),
    (∑ i : Fin m, |c i|) ≤ R ∧
    (∑ i : Fin m, |c i * ω i|) ≤ L ∧
    ∀ t : Set.Icc (0 : ℝ) T, u t = ∑ i : Fin m, c i * Real.sin (ω i * (t : ℝ) + α i)}

lemma fourierInputClass_def {T : ℝ} (R L : ℝ) :
    fourierInputClass (T := T) R L =
      {u | ∃ (m : ℕ) (c ω α : Fin m → ℝ),
        (∑ i : Fin m, |c i|) ≤ R ∧
        (∑ i : Fin m, |c i * ω i|) ≤ L ∧
        ∀ t : Set.Icc (0 : ℝ) T, u t = ∑ i : Fin m, c i * Real.sin (ω i * (t : ℝ) + α i)} := by
  rfl

@[simp] theorem mem_fourierInputClass_iff {T R L : ℝ} {u : C(Set.Icc (0 : ℝ) T, ℝ)} :
    u ∈ fourierInputClass (T := T) R L ↔
      ∃ (m : ℕ) (c ω α : Fin m → ℝ),
        (∑ i : Fin m, |c i|) ≤ R ∧
        (∑ i : Fin m, |c i * ω i|) ≤ L ∧
        ∀ t : Set.Icc (0 : ℝ) T, u t = ∑ i : Fin m, c i * Real.sin (ω i * (t : ℝ) + α i) := by
  rfl

/-- Every Fourier input satisfies $\|u\|_\infty \le R$. -/
theorem fourierInputClass_norm_le {T R L : ℝ} (hR : 0 ≤ R) {u : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hu : u ∈ fourierInputClass (T := T) R L) : ‖u‖ ≤ R := by
  obtain ⟨m, c, ω, α, hcR, _, hu_eq⟩ := mem_fourierInputClass_iff.mp hu
  rw [ContinuousMap.norm_le _ hR]
  intro t
  rw [Real.norm_eq_abs, hu_eq t]
  calc
    |∑ i : Fin m, c i * Real.sin (ω i * (t : ℝ) + α i)|
        ≤ ∑ i : Fin m, |c i * Real.sin (ω i * (t : ℝ) + α i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |c i| * |Real.sin (ω i * (t : ℝ) + α i)| := by
        simp [abs_mul]
    _ ≤ ∑ i : Fin m, |c i| * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = ∑ i : Fin m, |c i| := by simp
    _ ≤ R := hcR

/-- Every Fourier input has modulus of continuity bounded by $\delta \mapsto L \delta$. -/
theorem fourierInputClass_modulus_le {T R L : ℝ} (hL : 0 ≤ L) {u : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hu : u ∈ fourierInputClass (T := T) R L) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.modulusOfContinuity u δ ≤ L * δ := by
  obtain ⟨m, c, ω, α, _, hcL, hu_eq⟩ := mem_fourierInputClass_iff.mp hu
  refine modulusOfContinuity_le_mul_of_lipschitz hL u (fun t s ↦ ?_) hδ
  rw [hu_eq t, hu_eq s, ← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin m, (c i * Real.sin (ω i * (t : ℝ) + α i) -
          c i * Real.sin (ω i * (s : ℝ) + α i))|
        ≤ ∑ i : Fin m, |c i * Real.sin (ω i * (t : ℝ) + α i) -
            c i * Real.sin (ω i * (s : ℝ) + α i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |c i| * |Real.sin (ω i * (t : ℝ) + α i) -
            Real.sin (ω i * (s : ℝ) + α i)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sub, abs_mul]
    _ ≤ ∑ i : Fin m, |c i| * |(ω i * (t : ℝ) + α i) - (ω i * (s : ℝ) + α i)| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)
    _ = (∑ i : Fin m, |c i * ω i|) * |(t : ℝ) - (s : ℝ)| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have harg : (ω i * (t : ℝ) + α i) - (ω i * (s : ℝ) + α i) =
            ω i * ((t : ℝ) - (s : ℝ)) := by ring
        rw [harg, abs_mul, abs_mul, mul_assoc]
    _ ≤ L * |(t : ℝ) - (s : ℝ)| := mul_le_mul_of_nonneg_right hcL (abs_nonneg _)

/-- The Fourier input class satisfies Assumption 2.1 with radius $R$ and linear modulus
$\omega_{\mathcal{U}}(\delta) = L \delta$. -/
theorem fourierInputClass_equicontinuous {T R L : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hL : 0 ≤ L) :
    Assumption21 (fourierInputClass (T := T) R L) R (fun δ ↦ L * δ) := by
  let u₀ : C(Set.Icc (0 : ℝ) T, ℝ) := ContinuousMap.const _ R
  have hu₀_mem : u₀ ∈ fourierInputClass (T := T) R L := by
    rw [mem_fourierInputClass_iff]
    refine ⟨1, fun _ ↦ R, fun _ ↦ 0, fun _ ↦ Real.pi / 2, ?_, ?_, ?_⟩
    · simp [abs_of_nonneg hR]
    · simp [hL]
    · intro t
      simp [u₀, Real.sin_pi_div_two]
  have hu₀_norm : ‖u₀‖ = R := by
    exact le_antisymm (fourierInputClass_norm_le hR hu₀_mem)
      (by
        have h := ContinuousMap.norm_coe_le_norm u₀ ⟨0, le_rfl, hT⟩
        simpa [u₀, Real.norm_eq_abs, abs_of_nonneg hR] using h)
  have hbdd :
      BddAbove ((norm : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) '' fourierInputClass (T := T) R L) :=
    ⟨R, by rintro _ ⟨u, hu, rfl⟩; exact fourierInputClass_norm_le hR hu⟩
  rw [assumption21_def]
  refine ⟨⟨u₀, hu₀_mem⟩, hbdd, ?_, isModulusOfContinuity_mul hL,
    fun u hu δ hδ ↦ fourierInputClass_modulus_le hL hu hδ⟩
  refine le_antisymm ?_ ?_
  · exact hu₀_norm.symm.le.trans (le_csSup hbdd ⟨u₀, hu₀_mem, rfl⟩)
  · exact csSup_le ⟨‖u₀‖, u₀, hu₀_mem, rfl⟩ (by
      rintro _ ⟨u, hu, rfl⟩
      exact fourierInputClass_norm_le hR hu)

/-- Algebraic difference bound $|t^k - s^k| \le k T^{k-1} |t - s|$ for $t, s \in [0, T]$. -/
private theorem abs_pow_sub_pow_le {T t s : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (k : ℕ) :
    |t ^ k - s ^ k| ≤ (k : ℝ) * T ^ (k - 1) * |t - s| := by
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hT : 0 ≤ T := ht0.trans htT
      have ih' : |t ^ (m + 1) - s ^ (m + 1)| ≤ ((m + 1 : ℕ) : ℝ) * T ^ m * |t - s| := by
        simpa using ih
      have hdecomp : t ^ (m + 2) - s ^ (m + 2) =
          t ^ (m + 1) * (t - s) + (t ^ (m + 1) - s ^ (m + 1)) * s := by ring
      calc
        |t ^ (m + 2) - s ^ (m + 2)|
            = |t ^ (m + 1) * (t - s) + (t ^ (m + 1) - s ^ (m + 1)) * s| := by rw [hdecomp]
        _ ≤ |t ^ (m + 1) * (t - s)| + |(t ^ (m + 1) - s ^ (m + 1)) * s| := abs_add_le _ _
        _ = t ^ (m + 1) * |t - s| + |t ^ (m + 1) - s ^ (m + 1)| * s := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0 _), abs_of_nonneg hs0]
        _ ≤ T ^ (m + 1) * |t - s| + (((m + 1 : ℕ) : ℝ) * T ^ m * |t - s|) * T := by
            gcongr
        _ = ((m + 2 : ℕ) : ℝ) * T ^ (m + 1) * |t - s| := by
            push_cast
            ring

/-- Polynomial input class $u(t) = \sum_{i=0}^m c_i t^i$ with $\sum |c_i| T^i \le R$ and
$\sum i |c_i| T^{i-1} \le L$. -/
def polyInputClass {T : ℝ} (R L : ℝ) : Set C(Set.Icc (0 : ℝ) T, ℝ) :=
  {u | ∃ (m : ℕ) (c : Fin (m + 1) → ℝ),
    (∑ i : Fin (m + 1), |c i| * T ^ (i : ℕ)) ≤ R ∧
    (∑ i : Fin (m + 1), (i : ℝ) * |c i| * T ^ ((i : ℕ) - 1)) ≤ L ∧
    ∀ t : Set.Icc (0 : ℝ) T, u t = ∑ i : Fin (m + 1), c i * (t : ℝ) ^ (i : ℕ)}

lemma polyInputClass_def {T : ℝ} (R L : ℝ) :
    polyInputClass (T := T) R L =
      {u | ∃ (m : ℕ) (c : Fin (m + 1) → ℝ),
        (∑ i : Fin (m + 1), |c i| * T ^ (i : ℕ)) ≤ R ∧
        (∑ i : Fin (m + 1), (i : ℝ) * |c i| * T ^ ((i : ℕ) - 1)) ≤ L ∧
        ∀ t : Set.Icc (0 : ℝ) T, u t = ∑ i : Fin (m + 1), c i * (t : ℝ) ^ (i : ℕ)} := by
  rfl

@[simp] theorem mem_polyInputClass_iff {T R L : ℝ} {u : C(Set.Icc (0 : ℝ) T, ℝ)} :
    u ∈ polyInputClass (T := T) R L ↔
      ∃ (m : ℕ) (c : Fin (m + 1) → ℝ),
        (∑ i : Fin (m + 1), |c i| * T ^ (i : ℕ)) ≤ R ∧
        (∑ i : Fin (m + 1), (i : ℝ) * |c i| * T ^ ((i : ℕ) - 1)) ≤ L ∧
        ∀ t : Set.Icc (0 : ℝ) T, u t = ∑ i : Fin (m + 1), c i * (t : ℝ) ^ (i : ℕ) := by
  rfl

/-- Every polynomial input satisfies $\|u\|_\infty \le R$. -/
theorem polyInputClass_norm_le {T R L : ℝ} (hR : 0 ≤ R) {u : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hu : u ∈ polyInputClass (T := T) R L) : ‖u‖ ≤ R := by
  obtain ⟨m, c, hcR, _, hu_eq⟩ := mem_polyInputClass_iff.mp hu
  rw [ContinuousMap.norm_le _ hR]
  intro t
  rw [Real.norm_eq_abs, hu_eq t]
  calc
    |∑ i : Fin (m + 1), c i * (t : ℝ) ^ (i : ℕ)|
        ≤ ∑ i : Fin (m + 1), |c i * (t : ℝ) ^ (i : ℕ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (m + 1), |c i| * (t : ℝ) ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg t.2.1 _)]
    _ ≤ ∑ i : Fin (m + 1), |c i| * T ^ (i : ℕ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.2.1 t.2.2 _) (abs_nonneg _)
    _ ≤ R := hcR

/-- Every polynomial input has modulus of continuity bounded by $\delta \mapsto L \delta$. -/
theorem polyInputClass_modulus_le {T R L : ℝ} (hL : 0 ≤ L) {u : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hu : u ∈ polyInputClass (T := T) R L) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.modulusOfContinuity u δ ≤ L * δ := by
  obtain ⟨m, c, _, hcL, hu_eq⟩ := mem_polyInputClass_iff.mp hu
  refine modulusOfContinuity_le_mul_of_lipschitz hL u (fun t s ↦ ?_) hδ
  rw [hu_eq t, hu_eq s, ← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin (m + 1), (c i * (t : ℝ) ^ (i : ℕ) - c i * (s : ℝ) ^ (i : ℕ))|
        ≤ ∑ i : Fin (m + 1), |c i * (t : ℝ) ^ (i : ℕ) - c i * (s : ℝ) ^ (i : ℕ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (m + 1), |c i| * |(t : ℝ) ^ (i : ℕ) - (s : ℝ) ^ (i : ℕ)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sub, abs_mul]
    _ ≤ ∑ i : Fin (m + 1), |c i| * ((i : ℝ) * T ^ ((i : ℕ) - 1) * |(t : ℝ) - (s : ℝ)|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (abs_pow_sub_pow_le t.2.1 t.2.2 s.2.1 s.2.2 (i : ℕ)) (abs_nonneg _)
    _ = (∑ i : Fin (m + 1), (i : ℝ) * |c i| * T ^ ((i : ℕ) - 1)) * |(t : ℝ) - (s : ℝ)| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ L * |(t : ℝ) - (s : ℝ)| := mul_le_mul_of_nonneg_right hcL (abs_nonneg _)

/-- The polynomial input class satisfies Assumption 2.1 with radius $R$ and linear modulus
$\omega_{\mathcal{U}}(\delta) = L \delta$. -/
theorem polyInputClass_equicontinuous {T R L : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hL : 0 ≤ L) :
    Assumption21 (polyInputClass (T := T) R L) R (fun δ ↦ L * δ) := by
  let u₀ : C(Set.Icc (0 : ℝ) T, ℝ) := ContinuousMap.const _ R
  have hu₀_mem : u₀ ∈ polyInputClass (T := T) R L := by
    rw [mem_polyInputClass_iff]
    refine ⟨0, fun _ ↦ R, ?_, ?_, ?_⟩
    · simp [abs_of_nonneg hR]
    · simp [hL]
    · intro t
      simp [u₀]
  have hu₀_norm : ‖u₀‖ = R := by
    exact le_antisymm (polyInputClass_norm_le hR hu₀_mem)
      (by
        have h := ContinuousMap.norm_coe_le_norm u₀ ⟨0, le_rfl, hT⟩
        simpa [u₀, Real.norm_eq_abs, abs_of_nonneg hR] using h)
  have hbdd :
      BddAbove ((norm : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) '' polyInputClass (T := T) R L) :=
    ⟨R, by rintro _ ⟨u, hu, rfl⟩; exact polyInputClass_norm_le hR hu⟩
  rw [assumption21_def]
  refine ⟨⟨u₀, hu₀_mem⟩, hbdd, ?_, isModulusOfContinuity_mul hL,
    fun u hu δ hδ ↦ polyInputClass_modulus_le hL hu hδ⟩
  refine le_antisymm ?_ ?_
  · exact hu₀_norm.symm.le.trans (le_csSup hbdd ⟨u₀, hu₀_mem, rfl⟩)
  · exact csSup_le ⟨‖u₀‖, u₀, hu₀_mem, rfl⟩ (by
      rintro _ ⟨u, hu, rfl⟩
      exact polyInputClass_norm_le hR hu)

end Papers.arxiv_2011_09573

end
